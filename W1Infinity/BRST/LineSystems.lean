module

public import W1Infinity.BRST.BaseChange
public import W1Infinity.BRST.Lines

import Mathlib.Tactic.Ring

/-!
# The free field algebras of the limit: Jacobi identity, base change, subsets of the indices

Properties of the lists of operator products `heisOPE`, `heisPairOPE`, `linesOPE` of `W1Infinity.BRST.Lines`.

* They satisfy skew-symmetry and the Jacobi identity (`heisOPE_isLie`, `heisPairOPE_isLie`, `linesOPE_isLie`), so the
  ordered words are a basis of the vertex superalgebras. More generally the sum of two lists with this property has it
  (`LinearOPE.IsLie.sum`).
* They are compatible with a change of the base ring (`heisOPE_baseChange`, `pairOPE_baseChange`,
  `linesOPE_baseChange`, `LinearOPE.IsBaseChangeOf.sum`).
* The fields that belong to a subset of the indices have the operator products of the smaller list
  (`linesOPE_restrict`), and the fields that belong to different indices commute (`linesOPE_comm`).
* A multiple of a current is a current (`heisOPE_smul`). If the currents have the level zero, they can be replaced by
  zero (`linesOPE_zero`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE

namespace LinearOPE

/-! ### Sums of lists -/

section Sum

variable {R S G₁ G₂ M : Type*} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M] {D₁ : LinearOPE R G₁}
  {D₂ : LinearOPE R G₂}

private theorem linComb_inl (v : G₁ ⊕ G₂ → M) (a b : G₁) :
    Finsupp.linearCombination R v ((D₁.sum D₂).lin (.inl a) (.inl b)) =
      Finsupp.linearCombination R (fun x => v (.inl x)) (D₁.lin a b) := Finsupp.linearCombination_mapDomain ..

private theorem linComb_inr (v : G₁ ⊕ G₂ → M) (a b : G₂) :
    Finsupp.linearCombination R v ((D₁.sum D₂).lin (.inr a) (.inr b)) =
      Finsupp.linearCombination R (fun x => v (.inr x)) (D₂.lin a b) := Finsupp.linearCombination_mapDomain ..

private theorem linComb_mapDomain {ι G G' : Type*} (g : G → G') (v : ι → G →₀ R) (l : ι →₀ R) :
    Finsupp.linearCombination R (fun x => (v x).mapDomain g) l = (Finsupp.linearCombination R v l).mapDomain g :=
  (map_linComb (Finsupp.lmapDomain R R g) v l).symm

private theorem linComb_zero {ι : Type*} (l : ι →₀ R) : Finsupp.linearCombination R (fun _ => (0 : M)) l = 0 :=
  linComb_eq_zero (fun _ => rfl) l

private theorem lin_lr (a : G₁) (b : G₂) : (D₁.sum D₂).lin (.inl a) (.inr b) = 0 := rfl
private theorem lin_rl (a : G₂) (b : G₁) : (D₁.sum D₂).lin (.inr a) (.inl b) = 0 := rfl
private theorem lin_ll (a b : G₁) : (D₁.sum D₂).lin (.inl a) (.inl b) = (D₁.lin a b).mapDomain .inl := rfl
private theorem lin_rr (a b : G₂) : (D₁.sum D₂).lin (.inr a) (.inr b) = (D₂.lin a b).mapDomain .inr := rfl
private theorem simple_lr (a : G₁) (b : G₂) : (D₁.sum D₂).simple (.inl a) (.inr b) = 0 := rfl
private theorem simple_rl (a : G₂) (b : G₁) : (D₁.sum D₂).simple (.inr a) (.inl b) = 0 := rfl
private theorem double_lr (a : G₁) (b : G₂) : (D₁.sum D₂).double (.inl a) (.inr b) = 0 := rfl
private theorem double_rl (a : G₂) (b : G₁) : (D₁.sum D₂).double (.inr a) (.inl b) = 0 := rfl

/-- The sum of two lists that satisfy skew-symmetry and the Jacobi identity has the same property. -/
theorem IsLie.sum (h₁ : IsLie D₁) (h₂ : IsLie D₂) : IsLie (D₁.sum D₂) where
  lin_skew := by
    rintro (a | a) (b | b)
    · rw [lin_ll, lin_ll, h₁.lin_skew, Finsupp.mapDomain_smul]; rfl
    · exact (smul_zero _).symm
    · exact (smul_zero _).symm
    · rw [lin_rr, lin_rr, h₂.lin_skew, Finsupp.mapDomain_smul]; rfl
  simple_skew := by
    rintro (a | a) (b | b)
    · exact h₁.simple_skew a b
    · exact (mul_zero _).symm
    · exact (mul_zero _).symm
    · exact h₂.simple_skew a b
  double_symm := by
    rintro (a | a) (b | b)
    · exact h₁.double_symm a b
    · exact (mul_zero _).symm
    · exact (mul_zero _).symm
    · exact h₂.double_symm a b
  lin_jacobi := by
    rintro (a | a) (b | b) (c | c) <;>
      simp only [linComb_inl, linComb_inr, lin_lr, lin_rl, map_zero, smul_zero, add_zero, linComb_zero]
    · simp only [lin_ll, linComb_mapDomain, ← Finsupp.mapDomain_smul, ← Finsupp.mapDomain_add]
      exact congrArg _ (h₁.lin_jacobi a b c)
    · simp only [lin_rr, linComb_mapDomain, ← Finsupp.mapDomain_smul, ← Finsupp.mapDomain_add]
      exact congrArg _ (h₂.lin_jacobi a b c)
  simple_jacobi := by
    rintro (a | a) (b | b) (c | c) <;>
      simp only [linComb_inl, linComb_inr, lin_lr, lin_rl, simple_lr, simple_rl, map_zero, mul_zero, add_zero,
        linComb_zero]
    · exact h₁.simple_jacobi a b c
    · exact h₂.simple_jacobi a b c
  double_inv := by
    rintro (a | a) (b | b) (c | c) <;>
      simp only [linComb_inl, linComb_inr, lin_lr, lin_rl, double_lr, double_rl, map_zero, mul_zero, linComb_zero]
    · exact h₁.double_inv a b c
    · exact h₂.double_inv a b c

/-- The base change of a sum is the sum of the base changes. -/
theorem IsBaseChangeOf.sum {f : R →+* S} {D₁' : LinearOPE S G₁} {D₂' : LinearOPE S G₂} (h₁ : IsBaseChangeOf f D₁ D₁')
    (h₂ : IsBaseChangeOf f D₂ D₂') : IsBaseChangeOf f (D₁.sum D₂) (D₁'.sum D₂') where
  par := by
    change Sum.elim D₁'.par D₂'.par = Sum.elim D₁.par D₂.par
    rw [h₁.par, h₂.par]
  lin := by
    rintro (a | a) (b | b)
    · rw [lin_ll, lin_ll, h₁.lin, Finsupp.mapDomain_mapRange _ _ _ _ (map_add f)]
    · exact Finsupp.mapRange_zero.symm
    · exact Finsupp.mapRange_zero.symm
    · rw [lin_rr, lin_rr, h₂.lin, Finsupp.mapDomain_mapRange _ _ _ _ (map_add f)]
  simple := by
    rintro (a | a) (b | b)
    · exact h₁.simple a b
    · exact (map_zero f).symm
    · exact (map_zero f).symm
    · exact h₂.simple a b
  double := by
    rintro (a | a) (b | b)
    · exact h₁.double a b
    · exact (map_zero f).symm
    · exact (map_zero f).symm
    · exact h₂.double a b

end Sum

end LinearOPE

/-! ### The lists for free fields -/

section Lists

variable {R S J I I' : Type*} [CommRing R] [CommRing S] [DecidableEq J] [DecidableEq I] [DecidableEq I']

/-- Commuting currents satisfy skew-symmetry and the Jacobi identity. -/
theorem heisOPE_isLie (κ : J → R) : IsLie (heisOPE κ) where
  lin_skew _ _ := (smul_zero _).symm
  simple_skew _ _ := (mul_zero _).symm
  double_symm a b := by
    change (if b = a then κ b else 0) = Parity.koszulSign R Parity.even Parity.even * if a = b then κ a else 0
    rw [Parity.koszulSign_even_left, one_mul]
    by_cases h : a = b
    · rw [h]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  lin_jacobi _ _ _ := by simp [heisOPE]
  simple_jacobi _ _ _ := by simp [heisOPE]
  double_inv _ _ _ := by simp [heisOPE]

/-- Commuting currents together with free pairs satisfy skew-symmetry and the Jacobi identity. -/
theorem heisPairOPE_isLie (κ : J → R) (p : I → Parity) : IsLie (heisPairOPE κ p) :=
  (heisOPE_isLie κ).sum (pairOPE_isLie p)

/-- The list `linesOPE` satisfies skew-symmetry and the Jacobi identity. -/
theorem linesOPE_isLie (p : I → Parity) (κ : R) : IsLie (linesOPE p κ) := heisPairOPE_isLie _ p

/-- The products `a₍₀₎b` of the free fields are multiples of the vacuum. -/
theorem heisPairOPE_lin (κ : J → R) (p : I → Parity) (a b : J ⊕ (I ⊕ I)) : (heisPairOPE κ p).lin a b = 0 := by
  rcases a with a | a <;> rcases b with b | b <;> simp [LinearOPE.sum, heisOPE, pairOPE]

/-- The creation operators of the free fields supercommute. -/
theorem heisPairOPE_op_op (κ : J → R) (p : I → Parity) (a b : J ⊕ (I ⊕ I)) {l m : ℤ} (hl : l < 0) (hm : m < 0)
    (v : (heisPairOPE κ p).Voa) : Voa.op (heisPairOPE κ p) a l (Voa.op (heisPairOPE κ p) b m v) =
      (heisPairOPE κ p).sg a b • Voa.op (heisPairOPE κ p) b m (Voa.op (heisPairOPE κ p) a l v) := by
  rw [Voa.op_op, heisPairOPE_lin, map_zero, add_zero, const_eq_zero_of_neg _ _ _ hl hm, zero_smul, add_zero]
  rfl

/-- The base change of commuting currents. -/
theorem heisOPE_baseChange (f : R →+* S) {κ : J → R} {κ' : J → S} (h : ∀ a, κ' a = f (κ a)) :
    IsBaseChangeOf f (heisOPE κ) (heisOPE κ') where
  par := rfl
  lin _ _ := Finsupp.mapRange_zero.symm
  simple _ _ := (map_zero f).symm
  double a b := by
    change (if a = b then κ' a else 0) = f (if a = b then κ a else 0)
    rw [apply_ite f, map_zero, h]

/-- The base change of the pairs. -/
theorem pairOPE_baseChange (f : R →+* S) (p : I → Parity) : IsBaseChangeOf f (pairOPE R p) (pairOPE S p) where
  par := rfl
  lin _ _ := Finsupp.mapRange_zero.symm
  simple := by
    rintro (a | a) (b | b)
    · exact (map_zero f).symm
    · change (if a = b then (1 : S) else 0) = f (if a = b then (1 : R) else 0)
      rw [apply_ite f, map_zero, map_one]
    · change (if a = b then -sgn S (p a) else 0) = f (if a = b then -sgn R (p a) else 0)
      rw [apply_ite f, map_zero, map_neg, map_sgn]
    · exact (map_zero f).symm
  double _ _ := (map_zero f).symm

/-- The base change of the list `linesOPE`. -/
theorem linesOPE_baseChange (f : R →+* S) (p : I → Parity) {κ : R} {κ' : S} (h : f κ = κ') :
    IsBaseChangeOf f (linesOPE p κ) (linesOPE p κ') :=
  (heisOPE_baseChange f fun a => by rw [map_mul, map_sgn, h]).sum (pairOPE_baseChange f p)

variable [Algebra ℚ R] {W : Type*} [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W] {p : I → Parity} {κ : R}
  {φ : I ⊕ (I ⊕ I) → W}

/-- A multiple `r h` of a current `h` of level `κ` is a current of level `r²κ`. -/
theorem heisOPE_smul {κ κ' r : R} {h : J → W} (hh : HasOPE (heisOPE fun _ => κ) h) (hr : κ' = r ^ 2 * κ) :
    HasOPE (heisOPE fun _ : J => κ') fun a => r • h a where
  homog a := (map_smul _ _ _).trans (congrArg (r • ·) (hh.homog a))
  zero a b := by
    rw [map_smul, map_smul, LinearMap.smul_apply, hh.zero]
    simp [heisOPE]
  one a b := by
    rw [map_smul, map_smul, LinearMap.smul_apply, hh.one, hr]
    by_cases hab : a = b
    · simp only [heisOPE, hab, ite_true, smul_smul]
      ring_nf
    · simp [heisOPE, hab]
  ge_two a b n hn := by rw [map_smul, map_smul, LinearMap.smul_apply, hh.ge_two a b n hn, smul_zero, smul_zero]

/-- Pairs together with the currents `0` have the operator products of the lines of level zero. -/
theorem linesOPE_zero {ψ : I ⊕ I → W} (h : HasOPE (pairOPE R p) ψ) :
    HasOPE (linesOPE p (0 : R)) (Sum.elim (fun _ => 0) ψ) := by
  refine HasOPE.sum ⟨fun _ => map_zero _, fun a b => ?_, fun a b => ?_, fun a b n _ => ?_⟩ h fun a b n => ?_
  · simp [heisOPE]
  · simp [heisOPE]
  · simp
  · simp

/-- The fields that belong to a subset of the indices have the operator products of the smaller list. -/
theorem linesOPE_restrict (h : HasOPE (linesOPE p κ) φ) {e : I' → I} (he : Function.Injective e) :
    HasOPE (linesOPE (fun i => p (e i)) κ) fun a => φ (Sum.map e (Sum.map e e) a) := by
  have e1 : ∀ (i j : I') (c : R), (if i = j then c else 0) = if e i = e j then c else 0 := fun i j c =>
    if_congr he.eq_iff.symm rfl rfl
  refine h.restrict_of _ ?_ (fun a b => ?_) ?_ ?_
  · rintro (a | a | a) <;> rfl
  · rw [linesOPE, linesOPE, heisPairOPE_lin, heisPairOPE_lin, Finsupp.mapDomain_zero]
  · rintro (a | a | a) (b | b | b) <;> first | rfl | exact e1 a b _
  · rintro (a | a | a) (b | b | b) <;> first | rfl | exact e1 a b _

/-- The fields that belong to different indices commute. -/
theorem linesOPE_comm (h : HasOPE (linesOPE p κ) φ) {a b : I ⊕ (I ⊕ I)}
    (hab : Sum.elim id (Sum.elim id id) a ≠ Sum.elim id (Sum.elim id id) b) (n : ℕ) :
    prod (𝕜 := R) (n : ℤ) (φ a) (φ b) = 0 := by
  refine h.comm_of_eq_zero (heisPairOPE_lin _ p a b) ?_ ?_ n <;> rcases a with a | a | a <;> rcases b with b | b | b <;>
    first | rfl | exact ite_eq_right hab

end Lists

end W1Infinity.BRST
