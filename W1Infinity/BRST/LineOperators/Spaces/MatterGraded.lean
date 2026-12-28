module

public import W1Infinity.BRST.GradedCurrents
public import W1Infinity.BRST.LineOperators.Spaces.MatterSpaces

/-!
# The matter algebra with letters is graded

Let `ρ` be a representation of `𝔤𝔩(M|L)` with a weight basis. The matter algebra with letters
`MatterExt Ψ ρ = V^Ψ(𝔤𝔩(M|L))[ρ] ⊗ Sb` contains the matter module `V^Ψ_ρ ⊗ Sb`. This file shows that the action of the
total currents of `𝔤𝔩(M|L)` on it is graded in the sense of `Cohomology.GlSuper.Graded`, if the basis of `ρ` is finite.

* `matterExtCurrents_letter`: the zero mode of the total current of `E_ii` multiplies the vector `m_j ⊗ 1` by the weight
  `wt_j(i)`.
* `matterExtWeight`: the conformal weights of the generators, in units of `1/2`: the currents and the letters have the
  weight one, and the pairs `y_a`, `x_a` the weight `1/2`.
* `matterExtGraded`: **the grading of the matter algebra with letters**: the weight spaces are finite dimensional, the
  total currents have the weight one, and the zero modes of the total currents of `E_ii` are diagonalizable with
  integral eigenvalues.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.VOA.CosetInvariants VertexSuperAlgebra LinearOPE
open W1Infinity.Algebra hiding invFact
open Cohomology.GlSuper (Graded)
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K] {I J : Type*} [Fintype I] [DecidableEq I] {p : I → Parity} (Ψ : K)
  (ρ : GlRep K p J)

/-- The zero mode of the total current of `E_ii` multiplies the vector `m_j ⊗ 1` by the weight of the basis vector
`j`. -/
theorem matterExtCurrents_letter (i : I) (j : J) : prod (𝕜 := K) 0 ((matterExtCurrents Ψ ρ).X (i, i))
    (letterVec (ρ.letters (Ψ - sdim K p) 1) j ⊗ₜ[K] vac (𝕜 := K)) =
      (ρ.wt j i : K) • letterVec (ρ.letters (Ψ - sdim K p) 1) j ⊗ₜ[K] vac (𝕜 := K) := by
  have h2 := bilinear_homog (gen_hasOPE (pairOPE K p)) (i, i)
  change prod (𝕜 := K) 0 (matterIncl Ψ ρ (totalCurrent p Ψ (i, i))) _ = _
  rw [totalCurrent, map_add, matterIncl_tmul, matterIncl_tmul, VertexAlgHom.map_vac, map_add, LinearMap.add_apply,
    tensor_prod_vac_right_tmul, tensor_prod_vac_left_homog_tmul _ h2
      (letterVec_homog (ρ.letters (Ψ - sdim K p) 1) j), prod_vac_nonneg _ _ le_rfl, TensorProduct.tmul_zero,
    smul_zero, add_zero, extendHom_gen_letterVec (ρ.letters (Ψ - sdim K p) 1) (ρ.act_diag i j),
    TensorProduct.smul_tmul']

/-- The list of the operator products of the matter algebra with letters: the currents with the letters, and the free
pairs. -/
abbrev matterExtOPE : LinearOPE K (((I × I) ⊕ J) ⊕ (I ⊕ I)) :=
  ((glOPE p (Ψ - sdim K p) 1).extend (ρ.letters (Ψ - sdim K p) 1)).sum (pairOPE K p)

/-- **The conformal weights of the generators** of the matter algebra with letters, in units of `1/2`: the currents and
the letters have the weight one, and the pairs the weight `1/2`. -/
def matterExtWeight : Weight (matterExtOPE Ψ ρ) := (ρ.weight (Ψ - sdim K p) 1).sum (pairWeight p) rfl

/-- The vectors of the conformal weight `n/2` in the matter algebra with letters. -/
def matterExtWt (n : ℕ) : Submodule K (MatterExt Ψ ρ) :=
  ((matterExtWeight Ψ ρ).wtSpace n).map (toTensor ((glOPE p (Ψ - sdim K p) 1).extend (ρ.letters (Ψ - sdim K p) 1))
    (pairOPE K p)).toLinearMap

/-- The total current as the image of a vector in the algebra of the list of the operator products. -/
private theorem toTensor_totalCurrent (x : I × I) :
    toTensor ((glOPE p (Ψ - sdim K p) 1).extend (ρ.letters (Ψ - sdim K p) 1)) (pairOPE K p)
      (Voa.gen _ (.inl (.inl x)) + prod (𝕜 := K) (-1) (Voa.gen _ (.inr (.inr x.1))) (Voa.gen _ (.inr (.inl x.2)))) =
        (matterExtCurrents Ψ ρ).X x := by
  change _ = matterIncl Ψ ρ (totalCurrent p Ψ x)
  rw [map_add, VertexAlgHom.map_prod, toTensor_inl, toTensor_inr, toTensor_inr, totalCurrent, map_add, matterIncl_tmul,
    matterIncl_tmul, extendHom_gen, VertexAlgHom.map_vac]
  exact congrArg (_ + ·) ((tensorInrHom (𝕜 := K) (V := ρ.Ext (Ψ - sdim K p) 1) (W := Pairs K p)).map_prod (-1) _ _).symm

/-- The total currents have the weight one. -/
theorem matterExtCurrents_mem (x : I × I) : (matterExtCurrents Ψ ρ).X x ∈ matterExtWt Ψ ρ 2 := by
  have hg : ∀ a, Voa.gen (matterExtOPE Ψ ρ) a ∈ (matterExtWeight Ψ ρ).wtSpace ((matterExtWeight Ψ ρ).wt a) := fun a =>
    (Weight.mem_wtSpace _).mpr (Weight.energy_gen _ a)
  have h : prod (𝕜 := K) (-1) (Voa.gen (matterExtOPE Ψ ρ) (.inr (.inr x.1)))
      (Voa.gen (matterExtOPE Ψ ρ) (.inr (.inl x.2))) ∈ (matterExtWeight Ψ ρ).wtSpace 2 :=
    (matterExtWeight Ψ ρ).prod_mem_wtSpace (hg (.inr (.inr x.1))) (hg (.inr (.inl x.2))) (by
      change ((2 : ℕ) : ℤ) = ((1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) * (-1 + 1)
      norm_num)
  exact ⟨_, add_mem (hg (.inl (.inl x))) h, toTensor_totalCurrent Ψ ρ x⟩

/-- The integers by which the zero mode of the total current of `E_ii` multiplies the generators of the matter algebra
with letters. -/
def matterExtDiag (i : I) : ((I × I) ⊕ J) ⊕ (I ⊕ I) → ℤ :=
  Sum.elim (Sum.elim (fun y => matterDiag i (.inl y)) fun j => ρ.wt j i) fun b => matterDiag i (.inr b)

/-- The zero mode of the total current of `E_ii` multiplies the generators by integers. -/
theorem matterExtCurrents_diag (i : I) (a : ((I × I) ⊕ J) ⊕ (I ⊕ I)) :
    prod (𝕜 := K) 0 ((matterExtCurrents Ψ ρ).X (i, i)) (toTensor ((glOPE p (Ψ - sdim K p) 1).extend
      (ρ.letters (Ψ - sdim K p) 1)) (pairOPE K p) (Voa.gen _ a)) =
        (matterExtDiag ρ i a : K) • toTensor ((glOPE p (Ψ - sdim K p) 1).extend (ρ.letters (Ψ - sdim K p) 1))
          (pairOPE K p) (Voa.gen _ a) := by
  -- the generators of the matter algebra are images under the homomorphism from the matter algebra
  have h : ∀ (b : (I × I) ⊕ (I ⊕ I)) (v : MatterExt Ψ ρ),
      matterIncl Ψ ρ (toTensor (glOPE p (Ψ - sdim K p) 1) (pairOPE K p) (Voa.gen _ b)) = v →
        prod (𝕜 := K) 0 ((matterExtCurrents Ψ ρ).X (i, i)) v = (matterDiag i b : K) • v := fun b v hv => by
    rw [← hv]
    exact ((matterIncl Ψ ρ).map_prod 0 _ _).symm.trans ((congrArg _ (totalCurrent_diag p Ψ i b)).trans (map_smul _ _ _))
  rcases a with (y | j) | b
  · exact h (.inl y) _ (by rw [toTensor_inl, toTensor_inl, matterIncl_tmul, extendHom_gen])
  · rw [toTensor_inl]
    exact matterExtCurrents_letter Ψ ρ i j
  · exact h (.inr b) _ (by rw [toTensor_inr, toTensor_inr, matterIncl_tmul, VertexAlgHom.map_vac])

/-- **The matter algebra with letters is graded** by the conformal weights, with respect to the total currents of
`𝔤𝔩(M|L)`, if the basis of the representation is finite. -/
def matterExtGraded [Finite J] : Graded (matterExtCurrents Ψ ρ) :=
  gradedOfHom (matterExtWeight Ψ ρ) rfl
    (by rintro ((a | a) | a); exacts [Nat.zero_lt_two, Nat.zero_lt_two, Nat.one_pos])
    (toTensor _ _) (tensorEquiv _ _).surjective (matterExtWt Ψ ρ) (fun _ => rfl) _ (matterExtCurrents_mem Ψ ρ)
    (matterExtDiag ρ) (matterExtCurrents_diag Ψ ρ)

end W1Infinity.BRST
