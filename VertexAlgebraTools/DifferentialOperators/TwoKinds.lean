module

public import VertexAlgebraTools.DifferentialOperators.FirstOrderUniqueness

import VertexAlgebraTools.DifferentialOperators.CalogeroUniqueness
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The spin Calogero Hamiltonian for particles of two kinds, and first-order operators

Consider `n` particles on a line with the coordinates `x₀, …, x_{n-1}`. The spin of a particle is the fundamental
representation of `𝔤𝔩(I)` (`s i = true`) or its dual (`s i = false`), with the matrices `e_ab^{(i)}` (`spinUnit`), and
the masses are `mᵢ`. For numbers `ε` and `w_{ij}` let

* `Q^{ab} = ∑ᵢ mᵢ e_ab^{(i)} ∂ᵢ + ε ∑_{i≠j} (xᵢ - xⱼ)⁻¹ ∑_c e_ac^{(i)} e_cb^{(j)}` (`twoKindCharge`),
* `H = ∑ᵢ mᵢ ∂ᵢ² - ∑_{i≠j} (xᵢ - xⱼ)⁻² (w_{ij} + ε ω_{ij})` (`twoKindCalogero`), where
  `ω_{ij} = ∑_{a,b} e_ab^{(i)} e_ba^{(j)}`.

Let `K` be the number of elements of `I`. Suppose that particles of the same kind have the same mass, with
`mᵢ w_{ij} = ε²`, and that `mᵢ + mⱼ + Kε = 0` and `w_{ij} = 0` for particles of different kinds (`IsTwoKinds`). Then `H`
commutes with `Q^{ab}` for `a ≠ b` (`commute_twoKindCalogero_twoKindCharge`).

**Theorem** (`MatrixCommutesWith.twoKindCalogero`). Let `I` have at least two elements, and let the masses be units. If
a normalized matrix of operators `A ∂^λ` commutes with `Q^{ab}` for all `a ≠ b`, then it commutes with `H`.

**Theorem** (`eq_of_twoKindCharge`). If `I` has at least two elements and the masses are units, there is at most one
normalized matrix `A` such that `A ∂^λ` commutes with `Q^{ab}` for all `a ≠ b`.

*Proof.* Let `U` be the commutator of `H` with `A ∂^λ`, or the difference of two such matrices. In both cases `U`
commutes with all `Q^{ab}`, `a ≠ b`, and its coefficients are homogeneous polynomials of positive degree in the inverse
differences. So `U = 0` (`eq_zero_of_firstOrder`).

*Sources.* For particles of one kind the Hamiltonian with exchange of the spins is in J. A. Minahan and A. P.
Polychronakos, arXiv:hep-th/9206046v1, (11), and, with a trigonometric potential, in Z. N. C. Ha and F. D. M. Haldane,
arXiv:cond-mat/9204017v1, (2.1). The operators `Q^{ab}` are the operators `J₁^{ab}` of D. Bernard, K. Hikami and M.
Wadati, arXiv:hep-th/9412194v1, (5), which commute with the Hamiltonian by (10) there. They are the rational limit of
operators of D. Bernard, M. Gaudin, F. D. M. Haldane and V. Pasquier, arXiv:hep-th/9301084, (2.6). See also K. Hikami
and M. Wadati, J. Phys. Soc. Jpn. 62 (1993) 4203. Hamiltonians for two types of particles with spin, at the couplings
`1/k`, are in M. Feigin, M. Vasilev and M. Vrabec, arXiv:2509.14099v2, (3.12). For all masses with `μ + ν + Kε = 0` the
operators `H` and `Q^{ab}` can be obtained from the coproduct in Proposition 5.0.2 of D. Gaiotto, M. Rapčák and Y. Zhou,
arXiv:2309.16929v3, and the representations (2.23) and (2.33) there.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open Calogero
open PsiDS

variable {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

variable (R n) in
/-- The derivatives `∂ᵢ` and the functions `1/(xᵢ - xⱼ)`, as pseudo-differential operators, have the relations of
`IsInverseDifferences`. -/
theorem isInverseDifferences_psi :
    IsInverseDifferences (A := MultivarPsiDO n R) (fun i => xi i) fun i j => ofCoeff (ConfigRing.invDiff0 i j) where
  self i := by rw [ConfigRing.invDiff0_self, ofCoeff_zero]
  swap i j := by rw [ConfigRing.invDiff0_swap]; exact map_neg ofCoeffAlgHom _
  comm i j k l := by rw [commute_iff_eq, ← ofCoeff_mul, ← ofCoeff_mul, mul_comm]
  cyclic {i j k} hij hjk hki := by
    have h := ConfigRing.invDiff0_arnold_common (𝕜 := R) hij hjk hki
    rw [ConfigRing.invDiff0_swap k i, ConfigRing.invDiff0_swap i j, ConfigRing.invDiff0_swap j k] at h
    rw [← ofCoeff_mul, ← ofCoeff_mul, ← ofCoeff_mul, ← ofCoeff_add, ← ofCoeff_add, ← ofCoeff_zero]
    exact congrArg ofCoeff (by linear_combination -h)
  deriv_comm i j := by
    rw [commute_iff_eq, xi, xi, xiPow_mul_xiPow, xiPow_mul_xiPow, add_comm]
  deriv i j := by
    have h : (xi i * ofCoeff (ConfigRing.invDiff0 i j) : MultivarPsiDO n R) = ofCoeff (ConfigRing.invDiff0 i j) * xi i +
        ofCoeff (ConfigRing.pderiv i (ConfigRing.invDiff0 i j)) := xi_mul_ofCoeff i _
    rw [h, ConfigRing.pderiv_invDiff0, ite_eq_left rfl, sub_eq_add_neg, pow_two, pow_two, ← ofCoeff_mul]
    exact congrArg (_ + ·) (map_neg ofCoeffAlgHom _)
  deriv_of_ne {i j k} hj hk := by
    have h : (xi i * ofCoeff (ConfigRing.invDiff0 j k) : MultivarPsiDO n R) = ofCoeff (ConfigRing.invDiff0 j k) * xi i +
        ofCoeff (ConfigRing.pderiv i (ConfigRing.invDiff0 j k)) := xi_mul_ofCoeff i _
    rw [commute_iff_eq, h, ConfigRing.pderiv_invDiff0, ite_eq_right hj, ite_eq_right hk, ofCoeff_zero, add_zero]

/-! ### The operators -/

/-- The potential of `Q^{ab}`: the matrix of functions `ε ∑_{i≠j} (xᵢ - xⱼ)⁻¹ ∑_c e_ac^{(i)} e_cb^{(j)}`. -/
def chargePotential (ε : R) (s : Fin n → Bool) (a b : I) : Matrix (Fin n → I) (Fin n → I) (ConfigRing n R) :=
  ε • ∑ i, ∑ j, Matrix.scalar (Fin n → I) (ConfigRing.invDiff0 i j) * spinPairProd (spinUnit (ConfigRing n R) s) a b i j

/-- The potential of `H`: the matrix of functions `∑_{i≠j} (xᵢ - xⱼ)⁻² (w_{ij} + ε ω_{ij})`. -/
def twoKindPotential (ε : R) (w : Fin n → Fin n → R) (s : Fin n → Bool) :
    Matrix (Fin n → I) (Fin n → I) (ConfigRing n R) :=
  ∑ i, ∑ j, Matrix.scalar (Fin n → I) (ConfigRing.invDiff0 i j) ^ 2 *
    (w i j • 1 + ε • casimir (spinUnit (ConfigRing n R) s) i j)

/-- **The first-order operator** `Q^{ab} = ∑ᵢ mᵢ e_ab^{(i)} ∂ᵢ + ε ∑_{i≠j} (xᵢ - xⱼ)⁻¹ ∑_c e_ac^{(i)} e_cb^{(j)}` for
particles of two kinds. -/
def twoKindCharge (m : Fin n → R) (ε : R) (s : Fin n → Bool) (a b : I) :
    Matrix (Fin n → I) (Fin n → I) (MultivarPsiDO n R) :=
  spinFirstOrder m s (chargePotential ε s a b) a b

/-- **The spin Calogero Hamiltonian** `H = ∑ᵢ mᵢ ∂ᵢ² - ∑_{i≠j} (xᵢ - xⱼ)⁻² (w_{ij} + ε ω_{ij})` for particles of two
kinds, where `ω_{ij} = ∑_{a,b} e_ab^{(i)} e_ba^{(j)}`. -/
def twoKindCalogero (m : Fin n → R) (ε : R) (w : Fin n → Fin n → R) (s : Fin n → Bool) :
    Matrix (Fin n → I) (Fin n → I) (MultivarPsiDO n R) :=
  matrixSecondOrder m (twoKindPotential ε w s)

/-- **The couplings for given masses**: the number `ε²/mᵢ` for two particles of the same kind, and zero for particles of
different kinds. -/
def kindCoupling (m : Fin n → Rˣ) (ε : R) (s : Fin n → Bool) (i j : Fin n) : R :=
  if s i = s j then ((m i)⁻¹ : Rˣ) * ε ^ 2 else 0

omit [Algebra ℚ R] in
/-- If the masses satisfy the conditions of `IsTwoKinds`, the couplings `kindCoupling` do as well. -/
theorem isTwoKinds_kindCoupling {K : R} {m : Fin n → Rˣ} {ε : R} {s : Fin n → Bool} (h : ∀ i j, s i = s j → m i = m j)
    (h' : ∀ i j, s i ≠ s j → (m i : R) + m j + K * ε = 0) :
    IsTwoKinds K s (fun i => (m i : R)) ε (kindCoupling m ε s) where
  mass_eq i j hs := by rw [h i j hs]
  coupling i j hs := by rw [kindCoupling, ite_eq_left hs, Units.mul_inv_cancel_left]
  mass_add := h'
  coupling_of_ne _ _ hs := ite_eq_right hs

/-- **The spin Calogero Hamiltonian for given masses** `mᵢ`: the operator `twoKindCalogero` with the couplings
`kindCoupling`. So the potential of two particles is `(xᵢ - xⱼ)⁻² (ε²/mᵢ + εω_{ij})` for the same kind and
`ε(xᵢ - xⱼ)⁻² ω_{ij}` for different kinds. -/
def kindCalogero (m : Fin n → Rˣ) (ε : R) (s : Fin n → Bool) : Matrix (Fin n → I) (Fin n → I) (MultivarPsiDO n R) :=
  twoKindCalogero (fun i => (m i : R)) ε (kindCoupling m ε s) s

omit [Algebra ℚ R] in
/-- **The potential for given masses**, explicitly: `ε²/mᵢ + εP_{ij}` for two particles of the same kind and
`-εP_{ij}^t` for particles of different kinds, times `(xᵢ - xⱼ)⁻²`. -/
theorem twoKindPotential_kindCoupling (m : Fin n → Rˣ) (ε : R) (s : Fin n → Bool) :
    twoKindPotential (I := I) ε (kindCoupling m ε s) s = ∑ i, ∑ j, (ConfigRing.invDiff0 i j ^ 2 : ConfigRing n R) •
      if s i = s j then (((m i)⁻¹ : Rˣ) * ε ^ 2) • 1 + ε • exchangeAt (ConfigRing n R) i j else
        -(ε • contractionAt (ConfigRing n R) i j) := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← map_pow, Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul]
  by_cases hij : i = j
  · subst hij; rw [ConfigRing.invDiff0_self, zero_pow two_ne_zero, zero_smul, zero_smul]
  · by_cases hs : s i = s j
    · rw [ite_eq_left hs, casimir_spinUnit_same hij hs, kindCoupling, ite_eq_left hs]
    · rw [ite_eq_right hs, casimir_spinUnit_of_ne hs, kindCoupling, ite_eq_right hs, zero_smul, zero_add, smul_neg]

omit [Algebra ℚ R] in
/-- If the two kinds of spins are exchanged, the invariant `ω_{ij} = ∑_{a,b} e_ab^{(i)} e_ba^{(j)}` does not change. -/
theorem casimir_spinUnit_not (E : Type*) [Ring E] (s : Fin n → Bool) (i j : Fin n) :
    casimir (spinUnit (I := I) E fun k => !s k) i j = casimir (spinUnit E s) i j := by
  have h (l : Fin n) (a b : I) : spinUnit E (fun k => !s k) l a b = -spinUnit E s l b a := by
    unfold spinUnit
    cases hl : s l <;> simp [hl]
  simp only [casimir, h, neg_mul_neg]
  exact Finset.sum_comm

/-- **The Hamiltonian does not distinguish the two kinds**: it does not change if all fundamental spins are replaced by
dual ones and vice versa. -/
theorem twoKindCalogero_not (m : Fin n → R) (ε : R) (w : Fin n → Fin n → R) (s : Fin n → Bool) :
    twoKindCalogero (I := I) m ε w (fun k => !s k) = twoKindCalogero m ε w s := by
  simp only [twoKindCalogero, twoKindPotential, casimir_spinUnit_not]

/-- The Hamiltonian for given masses does not distinguish the two kinds. -/
theorem kindCalogero_not (m : Fin n → Rˣ) (ε : R) (s : Fin n → Bool) :
    kindCalogero (I := I) m ε (fun k => !s k) = kindCalogero m ε s := by
  have h : kindCoupling m ε (fun k => !s k) = kindCoupling m ε s := by
    funext i j
    simp only [kindCoupling, Bool.not_inj_iff]
  rw [kindCalogero, h, twoKindCalogero_not, kindCalogero]

/-- Functions as operators: multiples of the identity matrix. -/
private theorem map_scalar_ofCoeff (f : ConfigRing n R) :
    (ofCoeffAlgHom (𝕜 := R) (D := CommDerivFamily.configRing n R)).mapMatrix (Matrix.scalar (Fin n → I) f) =
      Matrix.scalar (Fin n → I) (ofCoeff f) := by
  ext x y
  rw [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.scalar_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    Matrix.diagonal_apply, apply_ite (ofCoeffAlgHom (𝕜 := R) (D := CommDerivFamily.configRing n R)), map_zero]
  rfl

/-- The spins as operators. -/
private theorem map_spinUnit (s : Fin n → Bool) (i : Fin n) (a b : I) :
    (ofCoeffAlgHom (𝕜 := R) (D := CommDerivFamily.configRing n R)).mapMatrix (spinUnit (ConfigRing n R) s i a b) =
      spinUnit (MultivarPsiDO n R) s i a b :=
  spinUnit_map (ofCoeffAlgHom (𝕜 := R) (D := CommDerivFamily.configRing n R)).toRingHom s i a b

/-- `Q^{ab}` as the operator of `VertexAlgebraTools.DifferentialOperators.SpinHamiltonians`. -/
theorem twoKindCharge_eq (m : Fin n → R) (ε : R) (s : Fin n → Bool) (a b : I) : twoKindCharge m ε s a b =
    spinCharge m ε (fun i => Matrix.scalar (Fin n → I) (xi i : MultivarPsiDO n R))
      (fun i j => Matrix.scalar (Fin n → I) (ofCoeff (ConfigRing.invDiff0 i j))) (spinUnit _ s) a b := by
  rw [twoKindCharge, spinFirstOrder, matrixFirstOrder, spinCharge]
  refine congrArg₂ _ (Finset.sum_congr rfl fun i _ => by rw [smul_spinUnit_map, smul_mul_assoc]) ?_
  change (ofCoeffAlgHom (𝕜 := R)).mapMatrix (chargePotential ε s a b) = _
  simp only [chargePotential, spinPairProd, map_smul, map_sum, map_mul, map_scalar_ofCoeff, map_spinUnit]

/-- `H` as the operator of `VertexAlgebraTools.DifferentialOperators.SpinHamiltonians`. -/
theorem twoKindCalogero_eq (m : Fin n → R) (ε : R) (w : Fin n → Fin n → R) (s : Fin n → Bool) :
    twoKindCalogero (I := I) m ε w s =
      spinHamiltonianOf m ε w (fun i => Matrix.scalar (Fin n → I) (xi i : MultivarPsiDO n R))
        (fun i j => Matrix.scalar (Fin n → I) (ofCoeff (ConfigRing.invDiff0 i j))) (spinUnit _ s) := by
  rw [twoKindCalogero, spinHamiltonianOf]
  refine congrArg₂ (· - ·) ?_ ?_
  · rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => Matrix.ext fun x y => ?_
    rw [← map_pow, Matrix.smul_apply, Matrix.scalar_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      Matrix.diagonal_apply, smul_ite, smul_zero]
  · change (ofCoeffAlgHom (𝕜 := R)).mapMatrix (twoKindPotential ε w s) = _
    simp only [twoKindPotential, casimir, map_smul, map_sum, map_add, map_mul, map_pow, map_one, map_scalar_ofCoeff,
      map_spinUnit]

variable {m : Fin n → R} {ε : R} {w : Fin n → Fin n → R} {s : Fin n → Bool}

/-- **The spin Calogero Hamiltonian commutes with the first-order operators** `Q^{ab}`, `a ≠ b`. -/
theorem commute_twoKindCalogero_twoKindCharge (H : IsTwoKinds (Fintype.card I : R) s m ε w) {a b : I} (hab : a ≠ b) :
    Commute (twoKindCalogero (I := I) m ε w s) (twoKindCharge m ε s a b) := by
  rw [twoKindCalogero_eq, twoKindCharge_eq]
  exact (isSpinSystem_spinUnit _ _ s).commute_spinHamiltonianOf_of_kinds
    ((isInverseDifferences_psi R n).map (Matrix.scalar (Fin n → I))) (fun _ => isFundamental_spinUnit)
      (fun _ => isDual_spinUnit) H hab

/-! ### Homogeneity -/

omit [Algebra ℚ R] in
/-- The coefficients of an operator without positive powers of the derivatives. -/
private theorem coeffMono_mem {F : MultivarPsiDO n R} (h : NonPos F) {e : ℕ}
    (h' : ∀ t, coeffFam F t ∈ invSpan R n ^ (natWeight t + e)) (β : Fin n → ℤ) {d : ℕ} (hd : -totalDegZ β = d) :
    F.coeffMono β ∈ invSpan R n ^ (d + e) := by
  by_cases hp : ∃ k, 0 < β k
  · obtain ⟨k, hk⟩ := hp
    rw [h β k hk]; exact zero_mem _
  · push Not at hp
    have h1 : negExp (fun i => (-β i).toNat) = β := funext fun i => by
      change -(((-β i).toNat : ℕ) : ℤ) = _
      rw [Int.toNat_of_nonneg (neg_nonneg.mpr (hp i)), neg_neg]
    have h2 := totalDegZ_negExp fun i => (-β i).toNat
    rw [h1] at h2
    have h3 := h' fun i => (-β i).toNat
    rw [← h1, show d = natWeight fun i => (-β i).toNat by omega]
    exact h3

omit [Algebra ℚ R] in
/-- The coefficients of positive degree vanish. -/
private theorem coeffMono_eq_zero {F : MultivarPsiDO n R} (h : NonPos F) {β : Fin n → ℤ} (hβ : 0 < totalDegZ β) :
    F.coeffMono β = 0 := by
  obtain ⟨k, -, hk⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℤ)) (g := β)
    (by rw [Finset.sum_const_zero]; exact hβ)
  exact h β k hk

/-- **The commutator of a normalized operator with a Hamiltonian.** Let the matrix elements of `W` be homogeneous of
degree two. The coefficients of the commutator of `∑ᵢ mᵢ ∂ᵢ² - W` with a normalized matrix are homogeneous of positive
degree. -/
theorem commutator_mem {W : Matrix (Fin n → I) (Fin n → I) (ConfigRing n R)} (hW : ∀ x y, W x y ∈ invSpan R n ^ 2)
    {A : Matrix (Fin n → I) (Fin n → I) (MultivarPsiDO n R)} (hA : IsNormalizedMatrix A) (lam : Fin n → R)
    (x y : Fin n → I) (α : Fin n → ℤ) :
    ∃ k : ℕ, ((matrixSecondOrder m W * A - A * (matrixSecondOrder m W).map (tauVec lam)) x y).coeffMono α ∈
      invSpan R n ^ (k + 1) := by
  have h3 (z : Fin n → I) : NonPos (A x z * tauVec lam (ofCoeff (W z y))) :=
    NonPos.mul (hA.nonPos x z) (NonPos.tauVec (nonPos_ofCoeff _) lam)
  rw [matrixSecondOrder_commutator_apply, coeffMono_add, coeffMono_sub, coeffMono_kinetic_commutator, coeffMono_sum,
    coeffMono_sum]
  simp only [coeffMono_ofCoeff_mul]
  have hs (i : Fin n) : totalDegZ (α - Pi.single i 1) = totalDegZ α - 1 := by rw [totalDegZ_sub, totalDegZ_single]
  rcases lt_trichotomy (totalDegZ α) 1 with hα | hα | hα
  · -- the degree is at most zero
    obtain ⟨d, hd⟩ : ∃ d : ℕ, -totalDegZ α = d := Int.eq_ofNat_of_zero_le (by omega)
    have hA' (β : Fin n → ℤ) {d : ℕ} (hd : -totalDegZ β = d) (x y : Fin n → I) :
      (A x y).coeffMono β ∈ invSpan R n ^ d :=
      coeffMono_mem (e := 0) (hA.nonPos x y) (hA.mem x y) β hd
    refine ⟨d + 1, add_mem (sub_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (add_mem ?_ ?_))
      (sum_mem fun z _ => ?_)) (sum_mem fun z _ => ?_)⟩
    · rw [two_mul]
      exact add_mem (pderiv_mem_invSpan i (hA' _ (by rw [hs]; push_cast; omega) x y))
        (pderiv_mem_invSpan i (hA' _ (by rw [hs]; push_cast; omega) x y))
    · exact pderiv_mem_invSpan i (pderiv_mem_invSpan i (hA' α hd x y))
    · rw [show d + 1 + 1 = 2 + d by omega, pow_add]
      exact Submodule.mul_mem_mul (hW x z) (hA' α hd z y)
    · refine coeffMono_mem (e := 2) (h3 z) (fun t => ?_) α (d := d) hd
      rw [coeffFam_mul_tauVec_ofCoeff (hA.nonPos x z)]
      refine sum_mem fun r hr => Submodule.smul_mem _ _ ?_
      have h6 := natWeight_sub (mem_multiIdxLeCoord.mp hr)
      rw [show natWeight t + 2 = natWeight (t - r) + (2 + natWeight r) by omega, pow_add]
      exact Submodule.mul_mem_mul (hA.mem x z _) (iterMulti_mem_invSpan r (hW z y))
  · -- the degree is one: only the first derivatives of the leading coefficient occur
    have h4 (x y : Fin n → I) : (A x y).coeffMono α = 0 := coeffMono_eq_zero (hA.nonPos x y) (by omega)
    have h5 (z : Fin n → I) : (A x z * tauVec lam (ofCoeff (W z y))).coeffMono α = 0 :=
      coeffMono_eq_zero (h3 z) (by omega)
    refine ⟨0, ?_⟩
    simp only [h4, h5, map_zero, mul_zero, Finset.sum_const_zero, sub_zero, add_zero, two_mul]
    refine sum_mem fun i _ => Submodule.smul_mem _ _ ?_
    have h6 := pderiv_mem_invSpan i (coeffMono_mem (e := 0) (hA.nonPos x y) (hA.mem x y) (α - Pi.single i 1) (d := 0)
      (by rw [hs, hα]; rfl))
    exact add_mem h6 h6
  · -- the coefficients of higher degree vanish
    have h4 (x y : Fin n → I) : (A x y).coeffMono α = 0 := coeffMono_eq_zero (hA.nonPos x y) (by omega)
    have h5 (z : Fin n → I) : (A x z * tauVec lam (ofCoeff (W z y))).coeffMono α = 0 :=
      coeffMono_eq_zero (h3 z) (by omega)
    have h6 (i : Fin n) : (A x y).coeffMono (α - Pi.single i 1) = 0 :=
      coeffMono_eq_zero (hA.nonPos x y) (by rw [hs]; omega)
    refine ⟨0, ?_⟩
    simp only [h4, h5, h6, map_zero, mul_zero, Finset.sum_const_zero, sub_zero, add_zero, smul_zero]
    exact zero_mem _

omit [Algebra ℚ R] in
/-- The matrix elements of the potential of `H` are homogeneous of degree two. -/
theorem twoKindPotential_mem (x y : Fin n → I) : twoKindPotential (I := I) ε w s x y ∈ invSpan R n ^ 2 := by
  -- the matrices of the spins have elements in the base ring
  have h1 (i j : Fin n) : (w i j • 1 + ε • casimir (spinUnit (ConfigRing n R) (I := I) s) i j) =
      (algebraMap R (ConfigRing n R)).mapMatrix (w i j • 1 + ε • casimir (spinUnit R s) i j) := by
    have h2 (i : Fin n) (a b : I) : (algebraMap R (ConfigRing n R)).mapMatrix (spinUnit R s i a b) =
        spinUnit (ConfigRing n R) s i a b := spinUnit_map (algebraMap R (ConfigRing n R)) s i a b
    have h3 (c : R) (M : Matrix (Fin n → I) (Fin n → I) R) : (algebraMap R (ConfigRing n R)).mapMatrix (c • M) =
        c • (algebraMap R (ConfigRing n R)).mapMatrix M := Matrix.ext fun x y => by
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
        Algebra.smul_def]
      rfl
    simp only [map_add, h3, map_one, casimir, map_sum, map_mul, h2]
  rw [twoKindPotential, Matrix.sum_apply]
  refine sum_mem fun i _ => ?_
  rw [Matrix.sum_apply]
  refine sum_mem fun j _ => ?_
  rw [h1, ← map_pow, Matrix.scalar_apply, Matrix.diagonal_mul, RingHom.mapMatrix_apply, Matrix.map_apply, mul_comm,
    ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.pow_mem_pow _ (invDiff_mem_invSpan i j) 2)

/-! ### The theorems -/

/-- **First-order equations imply the equation with the Hamiltonian.** Let `I` have at least two elements, and let the
masses be units. If a normalized matrix of operators `A ∂^λ` commutes with `Q^{ab}` for all `a ≠ b`, then it commutes
with the spin Calogero Hamiltonian. -/
theorem MatrixCommutesWith.twoKindCalogero [Nontrivial I] (H : IsTwoKinds (Fintype.card I : R) s m ε w)
    (hm : ∀ i, IsUnit (m i)) {lam : Fin n → R} {A : Matrix (Fin n → I) (Fin n → I) (MultivarPsiDO n R)}
    (hA : IsNormalizedMatrix A) (h : ∀ a b, a ≠ b → MatrixCommutesWith (twoKindCharge m ε s a b) lam A) :
    MatrixCommutesWith (VertexAlgebraTools.twoKindCalogero m ε w s) lam A := by
  refine sub_eq_zero.mp (eq_zero_of_firstOrder (s := s) (V := chargePotential ε s) (lam := lam) hm (fun a b hab => ?_)
    fun x y α =>
    commutator_mem twoKindPotential_mem hA lam x y α)
  -- the commutator with `H` commutes with the first-order operators
  set P := VertexAlgebraTools.twoKindCalogero (I := I) m ε w s
  have h1 : twoKindCharge m ε s a b * P = P * twoKindCharge m ε s a b :=
    (commute_twoKindCalogero_twoKindCharge H hab).eq.symm
  have h2 : (twoKindCharge m ε s a b).map (tauVec lam) * P.map (tauVec lam) =
      P.map (tauVec lam) * (twoKindCharge m ε s a b).map (tauVec lam) := by
    have h3 := congrArg (tauVec lam).mapMatrix h1
    rwa [map_mul, map_mul] at h3
  have h4 : twoKindCharge m ε s a b * A = A * (twoKindCharge m ε s a b).map (tauVec lam) := h a b hab
  change twoKindCharge m ε s a b * (P * A - A * P.map (tauVec lam)) =
    (P * A - A * P.map (tauVec lam)) * (twoKindCharge m ε s a b).map (tauVec lam)
  rw [mul_sub, sub_mul, ← mul_assoc, h1, mul_assoc, h4, ← mul_assoc, ← mul_assoc, h4, mul_assoc A, h2, ← mul_assoc]

/-- **Uniqueness for the first-order operators.** Let `I` have at least two elements, and let the masses be units. At
most one normalized matrix with given exponents commutes with `Q^{ab}` for all `a ≠ b`. -/
theorem eq_of_twoKindCharge [Nontrivial I] (hm : ∀ i, IsUnit (m i)) {lam : Fin n → R}
    {A B : Matrix (Fin n → I) (Fin n → I) (MultivarPsiDO n R)} (hA : IsNormalizedMatrix A) (hB : IsNormalizedMatrix B)
    (h : ∀ a b, a ≠ b → MatrixCommutesWith (twoKindCharge m ε s a b) lam A)
    (h' : ∀ a b, a ≠ b → MatrixCommutesWith (twoKindCharge m ε s a b) lam B) : A = B := by
  refine sub_eq_zero.mp (eq_zero_of_firstOrder (s := s) (V := chargePotential ε s) (lam := lam) hm (fun a b hab => ?_)
    fun x y α => ?_)
  · have h1 : twoKindCharge m ε s a b * A = _ := h a b hab
    have h2 : twoKindCharge m ε s a b * B = _ := h' a b hab
    change twoKindCharge m ε s a b * (A - B) = (A - B) * (twoKindCharge m ε s a b).map (tauVec lam)
    rw [mul_sub, sub_mul, h1, h2]
  · rw [Matrix.sub_apply, coeffMono_sub]
    rcases lt_trichotomy (totalDegZ α) 0 with hα | hα | hα
    · -- negative degree
      obtain ⟨d, hd⟩ : ∃ d : ℕ, -totalDegZ α = (d + 1 : ℕ) := ⟨(-totalDegZ α - 1).toNat, by omega⟩
      exact ⟨d, sub_mem (coeffMono_mem (e := 0) (hA.nonPos x y) (hA.mem x y) α hd)
        (coeffMono_mem (e := 0) (hB.nonPos x y) (hB.mem x y) α hd)⟩
    · -- the leading coefficients are equal
      refine ⟨0, ?_⟩
      by_cases hp : ∃ k, 0 < α k
      · obtain ⟨k, hk⟩ := hp
        rw [hA.nonPos x y α k hk, hB.nonPos x y α k hk, sub_zero]; exact zero_mem _
      · push Not at hp
        obtain rfl : α = negExp 0 := funext fun k => by
          rw [(Finset.sum_eq_zero_iff_of_nonpos fun k _ => hp k).mp hα k (Finset.mem_univ k)]; simp
        have h1 : (A x y).coeffMono (negExp 0) = (B x y).coeffMono (negExp 0) :=
          (hA.leading x y).trans (hB.leading x y).symm
        rw [h1, sub_self]; exact zero_mem _
    · refine ⟨0, ?_⟩
      rw [coeffMono_eq_zero (hA.nonPos x y) hα, coeffMono_eq_zero (hB.nonPos x y) hα, sub_zero]; exact zero_mem _

/-- **Uniqueness for the Hamiltonian.** Let the masses be units. At most one normalized matrix with given exponents
commutes with the spin Calogero Hamiltonian. Here `I` can have any number of elements. -/
theorem eq_of_twoKindCalogero (hm : ∀ i, IsUnit (m i)) {lam : Fin n → R}
    {A B : Matrix (Fin n → I) (Fin n → I) (MultivarPsiDO n R)} (hA : IsNormalizedMatrix A) (hB : IsNormalizedMatrix B)
    (h : MatrixCommutesWith (twoKindCalogero m ε w s) lam A) (h' : MatrixCommutesWith (twoKindCalogero m ε w s) lam B) :
    A = B :=
  eq_of_matrixCommutesWith hm (twoKindPotential ε w s) hA hB h h'

end VertexAlgebraTools
