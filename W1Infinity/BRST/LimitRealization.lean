module

public import W1Infinity.BRST.BosonFields
public import W1Infinity.BRST.LineGenerators

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The realization of `W_{1+∞}` in lines and bosons, and its limit

Let `p` be the parities of a finite set of indices, `M` of them even and `L` odd. The *line* of an index `a` consists of
a current `h_a` of the level `∓ε₁ε₂` and a pair `y_a`, `x_a`. The coproduct of the realizations of `W_{1+∞}` in these
lines and in `n` bosons of the third kind is a homomorphism `ρ` from `W_{1+∞}` to the algebra of all these fields. For
linearly independent `ε₁`, `ε₂` its kernel contains the ideal of the box `(L, M, M + n)` (`exists_lines_bosons_hom`).

Now take the parameters `ε₁ = s³`, `ε₂ = -1`, `ε₃ = 1 - s³`, and let `c_0, …, c_{n-1}` be commuting currents of the
level `s` (`bosonLinesOPE`). Then `c_i/s²` is a current of the level `1/s³ = -1/(ε₁ε₂)`, that is, a boson of the third
kind. For `s → 0` all singular products of the currents `h_a` and `c_i` go to zero, and one may replace the `h_a` by
zero in the limit. The theorem `Parameters.exists_limit_realization` gives the limits of the images of the generators
`u_{m+1}`:

* for `m < n` the limit of `s² ρ(u_{m+1})` is `(-1)^m ∑_i C(i,m) ∂^m c_i`,
* for `m ≥ n` the limit of `ρ(u_{m+1})` is `∑_a ∂^m y_a x_a`.

*Proof.* Let `L_m` be the image of `u_{m+1}` in the lines, and let `U_m/s²` be its image in the bosons `c_i/s²`. The
formula for the coproduct says that

    `ρ(u_{m+1}) = L_m + ∑_{r ≤ m} (-ε₃)^r C(λ,r) ∂^r U_{m-r}/s²`
    `               + ε₁ε₂ ∑_{i+r < m} (-ε₃)^r C(λ-i-1,r) L_i ∂^r U_{m-1-i-r}/s²`,

where `λ = -ε₁ε₂ψ` and `ψ` is the level of the lines. The number `λ` is a multiple of `s³`, so `C(λ,r)/s²` goes to zero
for `r ≥ 1`. In the same way `ε₁ε₂/s² = -s` goes to zero. The field `U_m` has a limit, and it is zero for `m ≥ n`. So
only `U_m/s²` contributes to the limit of `s² ρ(u_{m+1})`, and only `L_m` to the limit of `ρ(u_{m+1})` if `m ≥ n`. The
limit of `L_m` is given by `Parameters.hasLimit_gen`, and the limit of `U_m` by `bosonFields_zero_one`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.LevelLimit

open W1Infinity.VOA VertexSuperAlgebra LinearOPE InvariantBilinears W1Inf W1Infinity.Fock
open W1Infinity.Algebra hiding invFact

/-! ### The homomorphism -/

/-- The iterated derivatives of an even vector are the same in the even part and in the whole algebra. -/
private theorem val_iter_T {F W : Type*} [Field F] [Algebra ℚ F] [AddCommGroup W] [Module F W] [VertexSuperAlgebra F W]
    (r : ℕ) (x : (evenPart F W).carrier) : ((T (𝕜 := F))^[r] x).1 = (T (𝕜 := F))^[r] x.1 :=
  Function.Semiconj.iterate_right (f := Subtype.val) (fun _ => rfl) r x

/-- **The realization of `W_{1+∞}` in lines and bosons.** Let the fields `φ (inr a)` be the fields `h_a`, `x_a`, `y_a`
of `k` lines, and let `j_i = φ (inl i)` be `n` bosons of the third kind that commute with them. Let `f` be the
realization of `W_{1+∞}` in the lines. There is a homomorphism `ρ` from `W_{1+∞}` to the even part of the algebra, the
sum of `f` and of the realization in the bosons in the sense of the coproduct. Its kernel contains the ideal of the
box `(L, M, M) + (0, 0, n)`, and the images of the generators are given by the formula for the coproduct. -/
private theorem exists_lines_bosons_hom {F W : Type*} [Field F] [Algebra ℚ F] [AddCommGroup W] [Module F W]
    [VertexSuperAlgebra F W] {ε₁ ε₂ ε₃ : Fˣ} (h : (ε₁ : F) + ε₂ + ε₃ = 0) (hε : LinearIndependent ℚ ![(ε₁ : F), ε₂])
    (hv : vac (𝕜 := F) (V := W) ≠ 0) {n k : ℕ} (p : Fin k → Parity) {φ : Fin n ⊕ (Fin k ⊕ (Fin k ⊕ Fin k)) → W}
    (hφ : HasOPE ((heisOPE fun _ => (level₃ ε₁ ε₂ : F)).sum (linesOPE p (-((ε₁ : F) * ε₂)))) φ) :
    ∃ (f : VertexAlgHom F (W1Inf F ε₁ ε₂ (sdim F p / ((ε₂ : F) * ε₃))) W) (ψ : F)
      (ρ : VertexAlgHom F (W1Inf F ε₁ ε₂ ψ) (evenPart F W).carrier),
      (∀ i, f (W1Inf.lowSpin (ε₁ : F) ε₂ _ i) = lines (ε₁ : F) ε₂ ((ε₂ : F) * ε₃)⁻¹ k p (fun a => φ (.inr a)) i) ∧
      boxIdeal hε ψ (cosetBox p + ![0, 0, n]) ≤ LinearMap.ker ρ.toLinearMap ∧
      ∀ m, (ρ (gen (ε₁ : F) ε₂ ψ m)).1 = f (gen (ε₁ : F) ε₂ _ m) +
        ∑ r ∈ Finset.range (m + 1), ((-eps₃ (ε₁ : F) ε₂) ^ r *
          genChoose (lamOf (ε₁ : F) ε₂ (sdim F p / ((ε₂ : F) * ε₃))) r) • (T (𝕜 := F))^[r]
            (bosonFields ((ε₁ : F) * ε₂) (eps₃ (ε₁ : F) ε₂) n (fun i => φ (.inl i)) (m - r)) +
        ∑ i ∈ Finset.range m, ∑ r ∈ Finset.range (m - i), (((ε₁ : F) * ε₂) * ((-eps₃ (ε₁ : F) ε₂) ^ r *
          genChoose (lamOf (ε₁ : F) ε₂ (sdim F p / ((ε₂ : F) * ε₃)) - (i + 1)) r)) •
            prod (𝕜 := F) (-1) (f (gen (ε₁ : F) ε₂ _ i)) ((T (𝕜 := F))^[r]
              (bosonFields ((ε₁ : F) * ε₂) (eps₃ (ε₁ : F) ε₂) n (fun i => φ (.inl i)) (m - 1 - i - r))) := by
  obtain ⟨hb, f, hf, kf⟩ := isRealization_lines h hε hv k p hφ.inr
  obtain ⟨f', hf', kf'⟩ := exists_bosonFields_hom hε n hφ.inl rfl
  -- the images of the two homomorphisms commute
  have hc := hom_comm (vertexClosure_gen _ _ _) (vertexClosure_lowSpin _ _ _) f' f fun m i j => Subtype.ext (by
    have h1 := map_bosonFields (isSemilinearHom_of_hom hφ.inl.lift) ((ε₁ : F) * ε₂) (eps₃ (ε₁ : F) ε₂) n (Voa.gen _) m
    have h2 : ∀ i, hφ.inl.lift.toLinearMap (Voa.gen _ i) = φ (.inl i) := hφ.inl.lift_gen
    simp only [h2, RingHom.id_apply] at h1
    change prod (𝕜 := F) (j : ℤ) (f' _).1 (f _).1 = 0
    rw [hf, hf', ← lift_lines hφ.inr, ← h1]
    exact lift_comm hφ.inl hφ.inr hφ.inl_inr _ _ j)
  replace hc := fun x y => W1Infinity.prod_nonneg_symm (hc y x)
  refine ⟨(evenPart F W).valHom.comp f, _, (mulHom f f' hc).comp (coprod (ε₁ : F) ε₂ _ _), hf,
    boxIdeal_le_ker_mulHom_coprod _ hb (sigma₃_mul_add_bosonBox ε₁ ε₂ n) f f' kf kf' hc, fun m => ?_⟩
  rw [hom_comp_apply, coprod_gen, deltaGen]
  simp only [map_add, map_sum, map_smul, mulHom_tmul, VertexAlgHom.map_vac, prod_neg_one_vac, vac_neg_one, hom_iter_T,
    ← hf', ← val_iter_T]
  rw [← (evenPart F W).carrier.subtype_apply]
  simp only [map_add, map_sum, map_smul]
  rfl

/-! ### The limit -/

variable {R K F : Type*} [CommRing R] [Algebra ℚ R] [Field K] [Algebra ℚ K] [Field F] [Algebra ℚ F] {f : R →+* K}
  {g : R →+* F} {s e : R} {ε₁ ε₂ ε₃ : Fˣ}

/-- The free fields: `n` commuting currents `c_i` of the level `s`, and for every index `a` a current `h_a` of the level
`±κ` (`+` for even indices) and a pair `y_a`, `x_a`. -/
def bosonLinesOPE (n : ℕ) {k : ℕ} (p : Fin k → Parity) (s κ : R) : LinearOPE R (Fin n ⊕ (Fin k ⊕ (Fin k ⊕ Fin k))) :=
  (heisOPE fun _ => s).sum (linesOPE p κ)

omit [Algebra ℚ R] in
/-- The list of the free fields satisfies skew-symmetry and the Jacobi identity. -/
theorem bosonLinesOPE_isLie (n : ℕ) {k : ℕ} (p : Fin k → Parity) (s κ : R) : IsLie (bosonLinesOPE n p s κ) :=
  (heisOPE_isLie _).sum (linesOPE_isLie p _)

omit [Algebra ℚ R] [Algebra ℚ K] in
/-- The free fields over `F` for the parameters `ε₁ = s³`, `ε₂ = -1` are the base change of the free fields over `R`. -/
theorem Parameters.bosonLinesOPE_baseChange (P : Parameters f g (s ^ 3) e ε₁ ε₂ ε₃) (n : ℕ) {k : ℕ}
    (p : Fin k → Parity) :
    IsBaseChangeOf g (bosonLinesOPE n p s (s ^ 3)) (bosonLinesOPE n p (g s) (-((ε₁ : F) * ε₂))) :=
  (heisOPE_baseChange g fun _ => rfl).sum (P.lines_baseChange p)

omit [Algebra ℚ K] in
/-- The number `C(λ,r+1)/s²` for a multiple `λ = s³a` of `s³` belongs to `R`, and it goes to zero with `s`. -/
private theorem scalarLimit_choose (hs : f s = 0) (hs' : g s ≠ 0) (a : R) (r : ℕ) :
    ScalarLimit f g (genChoose (g (s ^ 3 * a)) (r + 1) * (g s ^ 2)⁻¹) 0 := by
  refine ⟨invFact R (r + 1) * (s * a * descPoch (s ^ 3 * a - 1) r), ?_, by simp [hs]⟩
  rw [← invFact_mul_descPoch, descPoch_succ_left]
  simp only [map_mul, map_invFact, map_descPoch, map_sub, map_one, map_pow]
  field_simp

/-- **The limit of the realization in lines and bosons.** Let the parameters be `ε₁ = s³`, `ε₂ = -1`, `ε₃ = 1 - s³`,
where `s` goes to zero. Let `Φ` be a homomorphism from the algebra of the free fields `c_i`, `h_a`, `y_a`, `x_a` over
`R` to an algebra over `K` that maps `h_a` to zero, `c_i` to vectors `c i`, and `x_a`, `y_a` to free pairs `χ`. Then
there is a homomorphism `ρ` from `W_{1+∞}` to the even part of the algebra of the free fields over `F` whose kernel
contains the ideal of the box `(L, M, M) + (0, 0, n)` and that has the following properties.

* The limit of `s² ρ(u_{m+1})` is `bosonFields 0 1 n c m = (-1)^m ∑_i C(i,m) ∂^m c_i`, for all `m`. For `m ≥ n` this is
  zero.
* For `m ≥ n` the limit of `ρ(u_{m+1})` is `m! ∑_a y_a₍₋₁₋ₘ₎x_a₍₋₁₎|0⟩ = ∑_a ∂^m y_a x_a`. -/
theorem Parameters.exists_limit_realization (P : Parameters f g (s ^ 3) e ε₁ ε₂ ε₃) (n : ℕ) {k : ℕ} (p : Fin k → Parity)
    {V : Type*} [AddCommGroup V] [Module K V] [VertexSuperAlgebra K V]
    {Φ : (bosonLinesOPE n p s (s ^ 3)).Voa →ₛₗ[f] V} (hΦ : IsSemilinearHom Φ) {c : Fin n → V} {χ : Fin k ⊕ Fin k → V}
    (hχ : HasOPE (pairOPE K p) χ) (hφ : ∀ a, Φ (Voa.gen _ a) = Sum.elim c (Sum.elim (fun _ => 0) χ) a) :
    ∃ (ψ : F) (ρ : VertexAlgHom F (W1Inf F ε₁ ε₂ ψ)
        (evenPart F (bosonLinesOPE n p (g s) (-((ε₁ : F) * ε₂))).Voa).carrier),
      boxIdeal P.linearIndependent ψ (cosetBox p + ![0, 0, n]) ≤ LinearMap.ker ρ.toLinearMap ∧
      (∀ m, HasLimit (P.bosonLinesOPE_baseChange n p) Φ (g s ^ 2 • (ρ (gen (ε₁ : F) ε₂ ψ m)).1)
        (bosonFields (0 : K) 1 n c m)) ∧
      ∀ m, n ≤ m → HasLimit (P.bosonLinesOPE_baseChange n p) Φ (ρ (gen (ε₁ : F) ε₂ ψ m)).1
        ((m.factorial : K) • biModes K χ (-1 - m) (-1) (vac (𝕜 := K))) := by
  have hs : f s = 0 := by simpa using P.f_r
  have hσ : g s ^ 3 = ε₁ := by rw [← map_pow, P.g_r]
  have hσ' : g s ≠ 0 := fun h => ε₁.ne_zero (by rw [← hσ, h]; simp)
  have hε₂ : (ε₂ : F) = -1 := by rw [← P.g_neg_one, map_neg, map_one]
  let D' := bosonLinesOPE n p (g s) (-((ε₁ : F) * ε₂))
  have hD := gen_hasOPE D'
  -- the bosons `c_i/s²`
  have hj : HasOPE (heisOPE fun _ => (level₃ ε₁ ε₂ : F)) fun i : Fin n => (g s ^ 2)⁻¹ • Voa.gen D' (.inl i) := by
    refine heisOPE_smul hD.inl ?_
    rw [← inv_inj, inv_level₃, ← hσ, hε₂]
    field_simp
  obtain ⟨f₁, ψ, ρ, hf₁, hρ, hgen⟩ := exists_lines_bosons_hom P.sum P.linearIndependent
    (bosonLinesOPE_isLie n p (g s) (-((ε₁ : F) * ε₂))).vac_ne_zero p
    (hj.sum hD.inr fun a b j => by rw [map_smul, LinearMap.smul_apply, hD.inl_inr, smul_zero])
  -- the images of the generators in the lines and in the bosons, and their limits
  let L : ℕ → D'.Voa := fun m => f₁ (gen (ε₁ : F) ε₂ _ m)
  let U : ℕ → D'.Voa := bosonFields (g (-s)) (g (1 - s ^ 3)) n fun i => Voa.gen D' (.inl i)
  have hU₂ : ∀ m, bosonFields ((ε₁ : F) * ε₂) (g (1 - s ^ 3)) n (fun i => (g s ^ 2)⁻¹ • Voa.gen D' (.inl i)) m =
      (g s ^ 2)⁻¹ • U m := fun m => by
    rw [bosonFields_smul, show (ε₁ : F) * ε₂ * (g s ^ 2)⁻¹ = g (-s) by rw [← hσ, hε₂, map_neg]; field_simp]
  have hU : ∀ m, HasLimit (P.bosonLinesOPE_baseChange n p) Φ (U m) (bosonFields (0 : K) 1 n c m) := fun m =>
    ⟨bosonFields (-s) (1 - s ^ 3) n (fun i => Voa.gen _ (.inl i)) m, by
      rw [map_bosonFields (Voa.baseChange_isSemilinearHom _)]; simp only [Voa.baseChange_gen]; rfl, by
      rw [map_bosonFields hΦ]; simp only [hφ, Sum.elim_inl]; simp [hs]⟩
  have hL : ∀ m, HasLimit (P.bosonLinesOPE_baseChange n p) Φ (L m)
      ((m.factorial : K) • biModes K χ (-1 - m) (-1) (vac (𝕜 := K))) :=
    P.hasLimit_gen p _ hΦ (φ := fun a => Voa.gen _ (.inr a)) hχ (fun a => hφ (.inr a)) f₁ fun i => by
      simp only [Voa.baseChange_gen]
      exact hf₁ i
  -- the coefficients in the formula for the coproduct, with `λ = s³a` and `-ε₃ = q`
  let a : R := sdim R p * e
  let q : F := -g (1 - s ^ 3)
  have hq : ∀ r : ℕ, ∃ y, ScalarLimit f g (q ^ r) y := fun r => ⟨_, (-(1 - s ^ 3)) ^ r, by
    simp only [q, map_pow, map_neg], rfl⟩
  have hq' : ∀ i r : ℕ, ∃ y, ScalarLimit f g (genChoose (g (s ^ 3 * a) - (i + 1)) r) y := fun i r =>
    ⟨_, genChoose (s ^ 3 * a - (i + 1)) r, by simp only [map_genChoose, map_sub, map_add, map_natCast, map_one], rfl⟩
  have hT : ∀ (r : ℕ) (b : F) (x : D'.Voa), (T (𝕜 := F))^[r] (b • x) = b • (T (𝕜 := F))^[r] x := fun r b x =>
    (Function.Semiconj.iterate_right (f := (b • · : D'.Voa → D'.Voa)) (fun x => (map_smul _ b x).symm) r x).symm
  -- the limit of a multiple `b ρ(u_{m+1})`
  have key : ∀ (b : F) (m : ℕ) {z z' : V}, HasLimit (P.bosonLinesOPE_baseChange n p) Φ (b • L m) z →
      HasLimit (P.bosonLinesOPE_baseChange n p) Φ ((b * (g s ^ 2)⁻¹) • U m) z' →
      (∀ r, ScalarLimit f g (b * (genChoose (g (s ^ 3 * a)) (r + 1) * (g s ^ 2)⁻¹)) 0) →
      ScalarLimit f g (b * ((ε₁ : F) * ε₂ * (g s ^ 2)⁻¹)) 0 →
      HasLimit (P.bosonLinesOPE_baseChange n p) Φ (b • (ρ (gen (ε₁ : F) ε₂ _ m)).1) (z + z') := by
    intro b m z z' h₁ h₂ h₃ h₄
    have h₅ := HasLimit.sum_zero (s := Finset.range m) fun r _ => ((hU (m - (r + 1))).iter_T hΦ (r + 1)).smul_zero
      ((hq (r + 1)).choose_spec.mul_zero (h₃ r))
    have h₆ := HasLimit.sum_zero (s := Finset.range m) fun i _ => HasLimit.sum_zero (s := Finset.range (m - i))
      fun r _ => ((hL i).prod hΦ (-1) ((hU (m - 1 - i - r)).iter_T hΦ r)).smul_zero (ScalarLimit.mul_zero
        ((hq r).choose_spec.mul (hq' i r).choose_spec) h₄)
    have h₇ := (h₁.add (h₅.add h₂)).add h₆
    rw [zero_add, add_zero] at h₇
    refine Eq.subst (motive := fun x => HasLimit (P.bosonLinesOPE_baseChange n p) Φ x (z + z')) ?_ h₇
    simp only [hgen, Sum.elim_inl, P.lam_eq, P.eps₃_eq, hU₂]
    rw [Finset.sum_range_succ', smul_add, smul_add, smul_add]
    simp only [Finset.smul_sum, hT, map_smul, smul_smul, pow_zero, genChoose_zero_right, one_mul,
      Function.iterate_zero, id_eq, Nat.sub_zero]
    refine congrArg₂ (· + ·) (congrArg (_ + ·) (congrArg (· + _) ?_)) ?_
    · exact Finset.sum_congr rfl fun r _ => congrArg (· • _) (by ring)
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => congrArg (· • _) (by ring)
  refine ⟨ψ, ρ, hρ, fun m => ?_, fun m hm => ?_⟩
  · -- `m` arbitrary, the factor `s²`
    have h₁ := key (g s ^ 2) m ((hL m).smul_zero ⟨s ^ 2, map_pow g s 2, by simp [hs]⟩)
      (by rw [mul_inv_cancel₀ (pow_ne_zero 2 hσ'), one_smul]; exact hU m) (fun r => ?_) ?_
    · rwa [zero_add] at h₁
    · refine ⟨genChoose (s ^ 3 * a) (r + 1), ?_, by simp [map_genChoose, hs]⟩
      rw [map_genChoose]
      field_simp
    · refine ⟨-s ^ 3, ?_, by simp [hs]⟩
      rw [map_neg, map_pow, ← hσ, hε₂]
      field_simp
  · -- `m ≥ n`, no factor
    have h₁ := key 1 m (by rw [one_smul]; exact hL m) (z' := 0)
      (by rw [show U m = 0 from bosonFields_eq_zero _ _ hm _, smul_zero]; exact HasLimit.zero)
      (fun r => by rw [one_mul]; exact scalarLimit_choose hs hσ' a r) ?_
    · rwa [one_smul, add_zero] at h₁
    · refine ⟨-s, ?_, by simp [hs]⟩
      rw [map_neg, ← hσ, hε₂]
      field_simp

end W1Infinity.BRST.LevelLimit
