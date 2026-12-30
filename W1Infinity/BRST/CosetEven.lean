module

public import VertexAlgebraTools.GeneralLinear.ChargeParity
public import W1Infinity.BRST.TotalCurrents

/-!
# The coset for `N = M` is even

Let `Matter p Ψ` be the vertex superalgebra `V^Ψ(𝔤𝔩(N|L)) ⊗ Sb` with the total currents of `𝔤𝔩(N|L)` (`matterCurrents`).
The parity of every vector is the parity of its charge (`matter_charged`), so the general theorem of
`VertexAlgebraTools.GeneralLinear.ChargeParity` applies: the commutant of the currents, which is the coset
`cornerCoset p Ψ`, contains only even vectors, and it is a vertex algebra in the sense of `VertexAlgebra`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open VertexAlgebraTools VertexSuperAlgebra LinearOPE
open GeneralLinear (gl glForm glCurrents diagWt f_diag)
open scoped TensorProduct

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-! ### The coset for `N = M` -/

section Coset

variable {I : Type*} [DecidableEq I] [Fintype I] (p : I → Parity) (Ψ : R)

/-- **The total currents in `V^Ψ(𝔤𝔩(N|L)) ⊗ Sb`**, for the BRST complex. Their level is `Ψ - 1`. -/
def matterCurrents : AffineCurrents (glForm R p (Ψ - 1 - sdim R p) 1) (Matter p Ψ) :=
    glCurrents (totalCurrent_hasOPE p Ψ)

/-- The integers by which the zero mode of the total current of `E_ii` multiplies the generators `E_kl`, `x_k`, `y_k` of
`V^Ψ(𝔤𝔩(N|L)) ⊗ Sb`. -/
def matterDiag (i : I) : (I × I) ⊕ (I ⊕ I) → ℤ
  | .inl y => diagWt i y
  | .inr (.inl k) => if i = k then -1 else 0
  | .inr (.inr k) => if i = k then 1 else 0

/-- The zero mode of the total current of `E_ii` multiplies the generators by integers. -/
theorem totalCurrent_diag (i : I) (a : (I × I) ⊕ (I ⊕ I)) :
    prod (𝕜 := R) 0 (totalCurrent p Ψ (i, i)) (toTensor (glOPE p (Ψ - sdim R p) 1) (pairOPE R p) (Voa.gen _ a)) =
      (matterDiag i a : R) • toTensor (glOPE p (Ψ - sdim R p) 1) (pairOPE R p) (Voa.gen _ a) := by
  have hB := bilinear_homog (gen_hasOPE (pairOPE R p)) (i, i)
  rcases a with y | b
  · have h := (glCurrents (gen_hasOPE (glOPE p (Ψ - sdim R p) 1))).diag i y
    rw [toTensor_inl, totalCurrent, map_add, LinearMap.add_apply, VertexAlgebraTools.tensor_prod_vac_right_tmul,
      VertexAlgebraTools.tensor_prod_vac_left_homog_tmul _ hB (Voa.gen_homog _ y), prod_vac_nonneg _ _ le_rfl,
      TensorProduct.tmul_zero, smul_zero, add_zero]
    exact (congrArg (· ⊗ₜ[R] _) h).trans (TensorProduct.smul_tmul' _ _ _).symm
  · have hb : prod (𝕜 := R) 0 (bilinear R (Voa.gen (pairOPE R p)) (i, i)) (Voa.gen (pairOPE R p) b) =
        (matterDiag i (.inr b) : R) • Voa.gen (pairOPE R p) b := by
      rcases b with k | k
      · have h := bilinear_x (gen_hasOPE (pairOPE R p)) (i, i) k 0
        rw [Nat.cast_zero, Parity.add_self, Parity.koszulSign_even_left] at h
        refine h.trans ?_
        by_cases e : i = k
        · subst e; simp [matterDiag]
        · simp [matterDiag, e]
      · have h := bilinear_y (gen_hasOPE (pairOPE R p)) (i, i) k 0
        rw [Nat.cast_zero] at h
        refine h.trans ?_
        by_cases e : i = k
        · subst e; simp [matterDiag]
        · simp [matterDiag, e]
    rw [toTensor_inr, totalCurrent, map_add, LinearMap.add_apply, VertexAlgebraTools.tensor_prod_vac_right_tmul,
      prod_vac_nonneg _ _ le_rfl, TensorProduct.zero_tmul, zero_add,
      VertexAlgebraTools.tensor_prod_vac_left_homog_tmul _ hB proj_vac, Parity.koszulSign_even_right, one_smul, hb,
      TensorProduct.tmul_smul]

/-- In `V^Ψ(𝔤𝔩(N|L)) ⊗ Sb` the parity of a vector is the parity of its charge. -/
theorem matter_charged (w : Matter p Ψ) : w ∈ Submodule.span R (chargedSet R (oddCharge (matterCurrents p Ψ))) := by
  refine charged_of_generators (tensorEquiv _ _).surjective matterDiag (totalCurrent_diag p Ψ) ?_ w
  rintro (y | k | k)
  · exact (congrArg intPar (sum_oddDeg_diagWt p y)).trans (intPar_oddWt p y)
  · have h : ∑ i, oddDeg (p i) * matterDiag i (.inr (.inl k)) = -oddDeg (p k) := by simp [matterDiag]
    exact (congrArg intPar h).trans (show intPar (-oddDeg (p k)) = p k by cases p k <;> decide)
  · have h : ∑ i, oddDeg (p i) * matterDiag i (.inr (.inr k)) = oddDeg (p k) := by simp [matterDiag]
    exact (congrArg intPar h).trans (show intPar (oddDeg (p k)) = p k by cases p k <;> decide)

/-- **The coset for `N = M` is a vertex algebra**: it is even. -/
instance : VertexAlgebra R (cornerCoset p Ψ).carrier where
  odd_eq_zero a := Subtype.ext (commutant_even (matter_charged p Ψ a.1) a.2)

end Coset

end W1Infinity.BRST
