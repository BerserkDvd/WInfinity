module

public import W1Infinity.BRST.Basis

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Operator products that are realized by linearly independent vectors

Let `D` be a list of linear operator products, and let `φ a` be vectors with these operator products in a vertex
superalgebra.

* `HasOPE.isLie`: if the vectors `φ a` and the vacuum are linearly independent, then `D` satisfies skew-symmetry and the
  Jacobi identity (`IsLie D`). So the vertex superalgebra `Voa D` has a basis of ordered words.
* `IsLie.linearIndependent_gen`: conversely, if `D` satisfies these identities, then the generators of `Voa D` and the
  vacuum are linearly independent.

*Proof of the first statement.* In a vertex superalgebra the products of the vectors `φ a` satisfy the skew-symmetry
`y₍₀₎x = ∓x₍₀₎y + T(…)`, where the last term vanishes, because it is the derivative of a multiple of the vacuum. The
zero mode of `φ a` is a derivation of the products `φ b₍₀₎φ c` and `φ b₍₁₎φ c`. One compares the coefficients of the
vectors `φ x` and of the vacuum in these identities.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.LinearOPE

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra

variable {R G W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W]
  {D : LinearOPE R G} {φ : G → W}

namespace HasOPE

/-- The combination `∑ l_x φ x + r|0⟩`. -/
private def comb (φ : G → W) (l : G →₀ R) (r : R) : W := Finsupp.linearCombination R φ l + r • vac (𝕜 := R)

private theorem comb_smul (s : R) (l : G →₀ R) (r : R) : s • comb φ l r = comb φ (s • l) (s * r) := by
  rw [comb, comb, smul_add, map_smul, smul_smul]

private theorem comb_add (l l' : G →₀ R) (r r' : R) : comb φ l r + comb φ l' r' = comb φ (l + l') (r + r') := by
  rw [comb, comb, comb, map_add, add_smul]; abel

private theorem linComb_comb (f : G → G →₀ R) (u : G → R) (l : G →₀ R) :
    Finsupp.linearCombination R (fun x => comb φ (f x) (u x)) l =
      comb φ (Finsupp.linearCombination R f l) (Finsupp.linearCombination R u l) := by
  have h1 : Finsupp.linearCombination R (fun x => u x • vac (𝕜 := R) (V := W)) l =
      Finsupp.linearCombination R u l • vac (𝕜 := R) :=
    (map_linComb (LinearMap.toSpanSingleton R W (vac (𝕜 := R))) u l).symm
  rw [comb, map_linComb (Finsupp.linearCombination R φ), ← h1, ← linComb_add]
  rfl

private theorem prod_comb_left {n : ℤ} (hn : 0 ≤ n) (l : G →₀ R) (r : R) (w : W) :
    prod (𝕜 := R) n (comb φ l r) w = Finsupp.linearCombination R (fun x => prod (𝕜 := R) n (φ x) w) l := by
  rw [comb, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, vac_prod_ne _ _ (by omega), smul_zero,
    add_zero]
  exact map_linComb ((prod (𝕜 := R) (V := W) n).flip w) φ l

/-- The coefficients of a combination are determined by its value. -/
private theorem comb_inj (hφ : LinearIndependent R fun o : Option G => o.elim (vac (𝕜 := R)) φ) {l l' : G →₀ R}
    {r r' : R} (e : comb φ l r = comb φ l' r') : l = l' ∧ r = r' := by
  have h1 : ∀ (l : G →₀ R) (r : R), Finsupp.linearCombination R (fun o : Option G => o.elim (vac (𝕜 := R)) φ)
      (Finsupp.mapDomain some l + Finsupp.single none r) = comb φ l r := fun l r => by
    rw [map_add, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_single]
    rfl
  have h2 := hφ ((h1 l r).trans (e.trans (h1 l' r').symm))
  have h3 : ∀ (l : G →₀ R) (r : R), (Finsupp.mapDomain some l + Finsupp.single none r : Option G →₀ R) none = r :=
    fun l r => by
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.mapDomain_of_notMem_range _ _ (by simp), zero_add]
  have h4 : ∀ (l : G →₀ R) (r : R) (x : G),
      (Finsupp.mapDomain some l + Finsupp.single none r : Option G →₀ R) (some x) = l x := fun l r x => by
    rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective (Option.some_injective G), Finsupp.single_apply,
      ite_eq_right (by simp), add_zero]
  refine ⟨Finsupp.ext fun x => ?_, ?_⟩
  · rw [← h4 l r x, h2, h4]
  · rw [← h3 l r, h2, h3]

/-- Skew-symmetry of the simple pole, if the double pole is a multiple of the vacuum. -/
private theorem skew_zero {p q : Parity} {u v : W} (hu : proj (𝕜 := R) p u = u) (hv : proj (𝕜 := R) q v = v) {r : R}
    (h1 : prod (𝕜 := R) 1 u v = r • vac (𝕜 := R)) (h2 : ∀ j : ℕ, 2 ≤ j → prod (𝕜 := R) (j : ℤ) u v = 0) :
    prod (𝕜 := R) 0 v u = -Parity.koszulSign R p q • prod (𝕜 := R) 0 u v := by
  rw [skew_symmetry (𝕜 := R) 0 hv hu, finiteSum_eq_single 0, Parity.koszulSign_comm R q p]
  · simp
  · intro j hj
    rcases Nat.lt_or_ge j 2 with h3 | h3
    · obtain rfl : j = 1 := by omega
      rw [Nat.cast_one, zero_add, h1, Function.iterate_one, map_smul, T_vac, smul_zero, smul_zero]
    · rw [show (0 : ℤ) + j = j from zero_add _, h2 j h3, Function.iterate_fixed (map_zero _), smul_zero]

/-- Symmetry of the double pole, if there are no poles of higher order. -/
private theorem skew_one {p q : Parity} {u v : W} (hu : proj (𝕜 := R) p u = u) (hv : proj (𝕜 := R) q v = v)
    (h2 : ∀ j : ℕ, 2 ≤ j → prod (𝕜 := R) (j : ℤ) u v = 0) :
    prod (𝕜 := R) 1 v u = Parity.koszulSign R p q • prod (𝕜 := R) 1 u v := by
  have h3 : intSign R 2 = 1 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, intSign_natCast]; norm_num
  rw [skew_symmetry (𝕜 := R) 1 hv hu, finiteSum_eq_single 0, Parity.koszulSign_comm R q p]
  · simp [h3]
  · intro j hj
    rw [show (1 : ℤ) + j = ((1 + j : ℕ) : ℤ) by push_cast; ring, h2 (1 + j) (by omega),
      Function.iterate_fixed (map_zero _), smul_zero]

omit [Algebra ℚ R] in
private theorem sign (a b c : G) : Parity.koszulSign R (D.par b + D.par c) (D.par a) = D.sg a b * D.sg a c := by
  rw [Parity.koszulSign_add_left, Parity.koszulSign_comm R (D.par b), Parity.koszulSign_comm R (D.par c)]
  rfl

variable (h : HasOPE D φ)

include h

private theorem ge_two' (a b : G) (j : ℕ) (hj : 2 ≤ j) : prod (𝕜 := R) (j : ℤ) (φ a) (φ b) = 0 :=
  h.ge_two a b j (by exact_mod_cast hj)

/-- The products of `φ a₍₀₎φ b` with a vector. -/
private theorem prod_zero_left {n : ℤ} (hn : 0 ≤ n) (a b : G) (w : W) :
    prod (𝕜 := R) n (prod (𝕜 := R) 0 (φ a) (φ b)) w =
      Finsupp.linearCombination R (fun x => prod (𝕜 := R) n (φ x) w) (D.lin a b) := by
  rw [show prod (𝕜 := R) 0 (φ a) (φ b) = comb φ (D.lin a b) (D.simple a b) from h.zero a b, prod_comb_left hn]

private theorem triple_zero (a b c : G) : prod (𝕜 := R) 0 (prod (𝕜 := R) 0 (φ a) (φ b)) (φ c) =
    comb φ (Finsupp.linearCombination R (fun x => D.lin x c) (D.lin a b))
      (Finsupp.linearCombination R (fun x => D.simple x c) (D.lin a b)) := by
  rw [h.prod_zero_left le_rfl, ← linComb_comb]
  exact congrArg (fun v => Finsupp.linearCombination R v (D.lin a b)) (funext fun x => h.zero x c)

private theorem triple_one (a b c : G) : prod (𝕜 := R) 1 (prod (𝕜 := R) 0 (φ a) (φ b)) (φ c) =
    Finsupp.linearCombination R (fun x => D.double x c) (D.lin a b) • vac (𝕜 := R) := by
  rw [h.prod_zero_left zero_le_one]
  exact (congrArg (fun v => Finsupp.linearCombination R v (D.lin a b)) (funext fun x => h.one x c)).trans
    (map_linComb (LinearMap.toSpanSingleton R W (vac (𝕜 := R))) _ _).symm

private theorem triple_high (a b c : G) (j : ℕ) (hj : 2 ≤ j) :
    prod (𝕜 := R) (j : ℤ) (prod (𝕜 := R) 0 (φ a) (φ b)) (φ c) = 0 := by
  rw [h.prod_zero_left (Int.natCast_nonneg j), linComb_eq_zero fun x => h.ge_two' x c j hj]

/-- The Jacobi identity for the simple poles. -/
private theorem jacobi_zero (a b c : G) : prod (𝕜 := R) 0 (prod (𝕜 := R) 0 (φ a) (φ b)) (φ c) +
    (D.sg a b * D.sg a c) • prod (𝕜 := R) 0 (prod (𝕜 := R) 0 (φ b) (φ c)) (φ a) =
      D.sg b c • prod (𝕜 := R) 0 (prod (𝕜 := R) 0 (φ a) (φ c)) (φ b) := by
  have h1 := prod_zero_deriv (𝕜 := R) (φ c) 0 (h.homog a) (h.homog b)
  rw [skew_zero (isHomog_prod 0 (h.homog b) (h.homog c)) (h.homog a) (h.triple_one b c a) (h.triple_high b c a),
    skew_zero (isHomog_prod 0 (h.homog a) (h.homog c)) (h.homog b) (h.triple_one a c b) (h.triple_high a c b),
    sign a b c, sign b a c, smul_smul] at h1
  have h2 : Parity.koszulSign R (D.par a) (D.par b) * -(D.sg b a * D.sg b c) = -D.sg b c := by
    have h3 : Parity.koszulSign R (D.par a) (D.par b) * D.sg b a = 1 := by
      rw [sg, Parity.koszulSign_comm R (D.par b), Parity.koszulSign_mul_self]
    linear_combination -(D.sg b c) * h3
  rw [h2] at h1
  linear_combination (norm := module) -h1

/-- The invariance of the double poles. -/
private theorem invariance (a b c : G) : prod (𝕜 := R) 1 (prod (𝕜 := R) 0 (φ a) (φ b)) (φ c) =
    -D.sg b c • prod (𝕜 := R) 1 (prod (𝕜 := R) 0 (φ a) (φ c)) (φ b) := by
  have h1 := prod_zero_deriv (𝕜 := R) (φ c) 1 (h.homog a) (h.homog b)
  rw [h.one, map_smul, prod_vac_nonneg _ _ le_rfl, smul_zero,
    skew_one (isHomog_prod 0 (h.homog a) (h.homog c)) (h.homog b) (h.triple_high a c b), sign b a c, smul_smul] at h1
  have h2 : Parity.koszulSign R (D.par a) (D.par b) * (D.sg b a * D.sg b c) = D.sg b c := by
    have h3 : Parity.koszulSign R (D.par a) (D.par b) * D.sg b a = 1 := by
      rw [sg, Parity.koszulSign_comm R (D.par b), Parity.koszulSign_mul_self]
    linear_combination (D.sg b c) * h3
  rw [h2] at h1
  linear_combination (norm := module) -h1

/-- **Operator products that are realized by linearly independent vectors satisfy the Jacobi identity.** If the vectors
`φ a` have the operator products `D`, and if they are linearly independent together with the vacuum, then `D` satisfies
skew-symmetry, the Jacobi identity, and the forms in `D` are invariant. -/
theorem isLie (hφ : LinearIndependent R fun o : Option G => o.elim (vac (𝕜 := R)) φ) : IsLie D := by
  have hvac : ∀ {r r' : R}, r • vac (𝕜 := R) (V := W) = r' • vac (𝕜 := R) → r = r' := fun {r r'} e =>
    (comb_inj hφ (l := 0) (l' := 0) (by rw [comb, comb, e])).2
  have hskew : ∀ a b, comb φ (D.lin b a) (D.simple b a) = comb φ (-D.sg a b • D.lin a b) (-D.sg a b * D.simple a b) :=
    fun a b => by
      rw [← comb_smul]
      exact (h.zero b a).symm.trans ((skew_zero (h.homog a) (h.homog b) (h.one a b) (h.ge_two' a b)).trans
        (congrArg _ (h.zero a b)))
  have hjac := fun a b c => by
    have h1 := h.jacobi_zero a b c
    rw [h.triple_zero, h.triple_zero, h.triple_zero, comb_smul, comb_smul, comb_add] at h1
    exact comb_inj hφ h1
  have hinv : ∀ a b c, Finsupp.linearCombination R (fun x => D.double x c) (D.lin a b) =
      -D.sg b c * Finsupp.linearCombination R (fun x => D.double x b) (D.lin a c) := fun a b c => hvac <| by
    have h1 := h.invariance a b c
    rwa [h.triple_one, h.triple_one, smul_smul] at h1
  refine ⟨fun a b => (comb_inj hφ (hskew a b)).1, fun a b => (comb_inj hφ (hskew a b)).2, fun a b => hvac ?_,
    fun a b c => (hjac a b c).1, fun a b c => (hjac a b c).2, fun a b c => ?_⟩
  · rw [← smul_smul, ← h.one, ← h.one]
    exact skew_one (h.homog a) (h.homog b) (h.ge_two' a b)
  · rw [(comb_inj hφ (hskew b a)).1, map_smul, smul_eq_mul, hinv b a c, sg, Parity.koszulSign_comm R (D.par b)]
    change -D.sg a b * _ = _
    ring

end HasOPE

/-! ### The generators of the universal vertex superalgebra -/

/-- **The generators of `Voa D` and the vacuum are linearly independent**, if `D` satisfies the Jacobi identity. -/
theorem IsLie.linearIndependent_gen (h : IsLie D) :
    LinearIndependent R fun o : Option G => o.elim (vac (𝕜 := R)) (Voa.gen D) := by
  let : LinearOrder G := WellOrderingRel.isWellOrder.linearOrder
  let f : Option G → NormalWord h := fun o => ⟨o.elim [] fun a => [letter a (-1)], by cases o <;> simp, by
    rw [isNormal_iff]; cases o <;> simp⟩
  have hf : Function.Injective f := by
    rintro (_ | a) (_ | b) e
    · rfl
    · exact absurd (congrArg Subtype.val e) (by simp [f])
    · exact absurd (congrArg Subtype.val e) (by simp [f])
    · have e1 : [letter a (-1)] = [letter b (-1)] := congrArg Subtype.val e
      exact congrArg some (congrArg (fun x : Letter G => (ofLex x).2) (List.singleton_injective e1))
  convert (linearIndependent_normalWord h).comp f hf using 1
  funext o
  cases o <;> rfl

end W1Infinity.BRST.LinearOPE
