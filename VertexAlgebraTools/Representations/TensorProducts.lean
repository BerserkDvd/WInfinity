module

public import VertexAlgebraTools.Representations.Morphisms

import Mathlib.RingTheory.Flat.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Tensor products of representations of `𝔤𝔩(M|L)`

Let `ρ` and `σ` be representations of `𝔤𝔩(I)` with the bases `J` and `J'`.

* `coordTensor u v`: the vector `u ⊗ v` in the space with the basis `J × J'`. `mapPair f g`: the linear map
  `u ⊗ v ↦ f u ⊗ g v`. `sliceL η`, `sliceR ξ`: the partial evaluations `u ⊗ v ↦ η(v) u` and `u ⊗ v ↦ ξ(u) v` for linear
  functionals `η`, `ξ`.
* `GlRep.tensor ρ σ`: the tensor product, with the basis `J × J'`. A matrix unit acts by
  `E (u ⊗ v) = E u ⊗ v + (-1)^(|E||u|) u ⊗ E v` (`GlRep.tensor_op`).
* `IsHighest.coordTensor`: the tensor product of two highest vectors for the same order is a highest vector.
* `IsHighest.eq_zero_of_sliceR`: let `v` be a highest vector of an irreducible representation `ρ` with a finite basis,
  and `ξ` the coordinate of a basis vector `j` that occurs in `v`. A vector `u` of `ρ ⊗ σ` that satisfies the equations
  of a highest vector is zero if `(ξ ⊗ 1) u = 0`. So `u` is determined by the *leading component* `(ξ ⊗ 1) u`.
* `HasWeight.sliceR`, `sliceR_tensor_op`: the weight of the leading component, and the action on it of the operators
  `E_ab` for which `j` does not occur in the image of `E_ab` on `ρ`. By `IsHighest.op_apply_eq_zero` this condition
  holds for all `E_ab` with `a` after `b`.

*Proof that the leading component determines `u`.* The vectors `(1 ⊗ η) u`, for all linear functionals `η` on the second
factor, and their images under the parity operator span a subspace of `ρ` that is mapped to itself by the `E_ab` with
`a` before `b` and by the diagonal matrix units, because `E_ab u = 0` expresses `E_ab (1 ⊗ η) u` by another vector of
this form. The basis vector `j` does not occur in these vectors. So the subspace is zero (`IsHighest.eq_bot`), and
`u = 0`. Here the field has characteristic zero.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open LinearOPE
open scoped TensorProduct

/-! ### Tensors with coordinates -/

section Pairs

variable {K : Type*} [CommRing K] {J J' L L' : Type*}

/-- The vector `u ⊗ v` in the space with the basis `J × J'`. -/
def coordTensor (u : J →₀ K) (v : J' →₀ K) : J × J' →₀ K := finsuppTensorFinsupp' K J J' (u ⊗ₜ[K] v)

/-- The tensor product of multiples of basis vectors is a multiple of a basis vector. -/
theorem coordTensor_single (j : J) (j' : J') (a b : K) :
    coordTensor (Finsupp.single j a) (Finsupp.single j' b) = Finsupp.single (j, j') (a * b) :=
  finsuppTensorFinsupp'_single_tmul_single ..

/-- The tensor product is additive in the first factor. -/
theorem coordTensor_add_left (u u' : J →₀ K) (v : J' →₀ K) :
    coordTensor (u + u') v = coordTensor u v + coordTensor u' v := by
  rw [coordTensor, TensorProduct.add_tmul, map_add]; rfl

/-- The tensor product is additive in the second factor. -/
theorem coordTensor_add_right (u : J →₀ K) (v v' : J' →₀ K) :
    coordTensor u (v + v') = coordTensor u v + coordTensor u v' := by
  rw [coordTensor, TensorProduct.tmul_add, map_add]; rfl

/-- The tensor product is linear in the first factor. -/
theorem coordTensor_smul_left (c : K) (u : J →₀ K) (v : J' →₀ K) : coordTensor (c • u) v = c • coordTensor u v := by
  rw [coordTensor, ← TensorProduct.smul_tmul', map_smul]; rfl

/-- The tensor product is linear in the second factor. -/
theorem coordTensor_smul_right (c : K) (u : J →₀ K) (v : J' →₀ K) : coordTensor u (c • v) = c • coordTensor u v := by
  rw [coordTensor, TensorProduct.tmul_smul, map_smul]; rfl

/-- The tensor product `0 ⊗ v` is zero. -/
theorem coordTensor_zero_left (v : J' →₀ K) : coordTensor (0 : J →₀ K) v = 0 := by
    rw [coordTensor, TensorProduct.zero_tmul, map_zero]

/-- The tensor product `u ⊗ 0` is zero. -/
theorem coordTensor_zero_right (u : J →₀ K) : coordTensor u (0 : J' →₀ K) = 0 := by
    rw [coordTensor, TensorProduct.tmul_zero, map_zero]

/-- The coordinates of `u ⊗ v` are the products of the coordinates of `u` and `v`. -/
theorem coordTensor_apply (u : J →₀ K) (v : J' →₀ K) (j : J) (j' : J') : coordTensor u v (j, j') = u j * v j' :=
  finsuppTensorFinsupp'_apply_apply ..

/-- Two linear maps on the space with the basis `J × J'` are equal if they are equal on the vectors `u ⊗ v`. -/
theorem linearMap_ext_coordTensor {M : Type*} [AddCommGroup M] [Module K M] {f g : (J × J' →₀ K) →ₗ[K] M}
    (h : ∀ u v, f (coordTensor u v) = g (coordTensor u v)) : f = g := by
  refine Finsupp.lhom_ext fun ⟨j, j'⟩ c => ?_
  have h1 := h (Finsupp.single j c) (Finsupp.single j' 1)
  rwa [coordTensor_single, mul_one] at h1

/-- The linear map `u ⊗ v ↦ B(u, v)` for a bilinear map `B`. -/
def liftPair {M : Type*} [AddCommGroup M] [Module K M] (B : (J →₀ K) →ₗ[K] (J' →₀ K) →ₗ[K] M) :
    (J × J' →₀ K) →ₗ[K] M := TensorProduct.lift B ∘ₗ (finsuppTensorFinsupp' K J J').symm.toLinearMap

/-- The value of the linear map for the bilinear map `B` on `u ⊗ v` is `B(u, v)`. -/
theorem liftPair_coordTensor {M : Type*} [AddCommGroup M] [Module K M] (B : (J →₀ K) →ₗ[K] (J' →₀ K) →ₗ[K] M)
    (u : J →₀ K)
    (v : J' →₀ K) : liftPair B (coordTensor u v) = B u v := by
  rw [liftPair, LinearMap.comp_apply, coordTensor, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    TensorProduct.lift.tmul]

/-- The tensor product of two linear maps: `u ⊗ v ↦ f u ⊗ g v`. -/
def mapPair (f : (J →₀ K) →ₗ[K] (L →₀ K)) (g : (J' →₀ K) →ₗ[K] (L' →₀ K)) : (J × J' →₀ K) →ₗ[K] (L × L' →₀ K) :=
  (finsuppTensorFinsupp' K L L').toLinearMap ∘ₗ TensorProduct.map f g ∘ₗ (finsuppTensorFinsupp' K J J').symm.toLinearMap

/-- The value of the tensor product of two linear maps on `u ⊗ v` is `f u ⊗ g v`. -/
theorem mapPair_coordTensor (f : (J →₀ K) →ₗ[K] (L →₀ K)) (g : (J' →₀ K) →ₗ[K] (L' →₀ K)) (u : J →₀ K) (v : J' →₀ K) :
    mapPair f g (coordTensor u v) = coordTensor (f u) (g v) := by
  change finsuppTensorFinsupp' K L L' (TensorProduct.map f g ((finsuppTensorFinsupp' K J J').symm
    (finsuppTensorFinsupp' K J J' (u ⊗ₜ[K] v)))) = _
  rw [LinearEquiv.symm_apply_apply, TensorProduct.map_tmul]
  rfl

/-- The tensor product of two injective linear maps over a field is injective. -/
theorem mapPair_injective {K : Type*} [Field K] {f : (J →₀ K) →ₗ[K] (L →₀ K)} {g : (J' →₀ K) →ₗ[K] (L' →₀ K)}
    (hf : Function.Injective f) (hg : Function.Injective g) : Function.Injective (mapPair f g) := by
  have h := TensorProduct.map_injective_of_flat_flat f g hf hg
  rw [mapPair, LinearMap.coe_comp, LinearMap.coe_comp]
  exact (LinearEquiv.injective _).comp (h.comp (LinearEquiv.injective _))

/-- **Partial evaluation** of the second factor: the map `u ⊗ v ↦ η(v) u` for a linear functional `η`. -/
def sliceL (η : (J' →₀ K) →ₗ[K] K) : (J × J' →₀ K) →ₗ[K] (J →₀ K) :=
  liftPair ((LinearMap.lsmul K (J →₀ K)).flip.compl₂ η)

/-- **Partial evaluation** of the first factor: the map `u ⊗ v ↦ ξ(u) v` for a linear functional `ξ`. -/
def sliceR (ξ : (J →₀ K) →ₗ[K] K) : (J × J' →₀ K) →ₗ[K] (J' →₀ K) := liftPair ((LinearMap.lsmul K (J' →₀ K)).comp ξ)

/-- The value of `sliceL η` on `u ⊗ v` is `η(v) u`. -/
theorem sliceL_coordTensor (η : (J' →₀ K) →ₗ[K] K) (u : J →₀ K) (v : J' →₀ K) : sliceL η (coordTensor u v) = η v • u :=
  liftPair_coordTensor ..

/-- The value of `sliceR ξ` on `u ⊗ v` is `ξ(u) v`. -/
theorem sliceR_coordTensor (ξ : (J →₀ K) →ₗ[K] K) (u : J →₀ K) (v : J' →₀ K) : sliceR ξ (coordTensor u v) = ξ u • v :=
  liftPair_coordTensor ..

/-- The two partial evaluations are compatible: both sides are the value of `ξ ⊗ η` on `u`. -/
theorem sliceR_sliceL (ξ : (J →₀ K) →ₗ[K] K) (η : (J' →₀ K) →ₗ[K] K) (u : J × J' →₀ K) :
    η (sliceR ξ u) = ξ (sliceL η u) := by
  refine LinearMap.congr_fun (linearMap_ext_coordTensor (f := η ∘ₗ sliceR ξ) (g := ξ ∘ₗ sliceL η) fun u v => ?_) u
  rw [LinearMap.comp_apply, LinearMap.comp_apply, sliceR_coordTensor, sliceL_coordTensor, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, mul_comm]

/-- The partial evaluation of `(f ⊗ g) u` with a functional `η` on the second factor is `f` applied to the partial
evaluation of `u` with `η ∘ g`. -/
theorem sliceL_mapPair (η : (L' →₀ K) →ₗ[K] K) (f : (J →₀ K) →ₗ[K] (L →₀ K)) (g : (J' →₀ K) →ₗ[K] (L' →₀ K))
    (u : J × J' →₀ K) : sliceL η (mapPair f g u) = f (sliceL (η ∘ₗ g) u) := by
  refine LinearMap.congr_fun (linearMap_ext_coordTensor (f := sliceL η ∘ₗ mapPair f g) (g := f ∘ₗ sliceL (η ∘ₗ g))
    fun u v => ?_) u
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mapPair_coordTensor, sliceL_coordTensor, sliceL_coordTensor, map_smul]
  rfl

/-- The partial evaluation of `(f ⊗ g) u` with a functional `ξ` on the first factor is `g` applied to the partial
evaluation of `u` with `ξ ∘ f`. -/
theorem sliceR_mapPair (ξ : (L →₀ K) →ₗ[K] K) (f : (J →₀ K) →ₗ[K] (L →₀ K)) (g : (J' →₀ K) →ₗ[K] (L' →₀ K))
    (u : J × J' →₀ K) : sliceR ξ (mapPair f g u) = g (sliceR (ξ ∘ₗ f) u) := by
  refine LinearMap.congr_fun (linearMap_ext_coordTensor (f := sliceR ξ ∘ₗ mapPair f g) (g := g ∘ₗ sliceR (ξ ∘ₗ f))
    fun u v => ?_) u
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mapPair_coordTensor, sliceR_coordTensor, sliceR_coordTensor, map_smul]
  rfl

/-- The coordinates of the partial evaluation with the coordinate function of the basis vector `j'` of the second
factor. -/
theorem sliceL_lapply (j' : J') (u : J × J' →₀ K) (j : J) : sliceL (Finsupp.lapply j') u j = u (j, j') := by
  refine LinearMap.congr_fun (linearMap_ext_coordTensor (f := Finsupp.lapply j ∘ₗ sliceL (Finsupp.lapply j'))
    (g := Finsupp.lapply (j, j')) fun u v => ?_) u
  rw [LinearMap.comp_apply, sliceL_coordTensor, Finsupp.lapply_apply, Finsupp.lapply_apply, Finsupp.lapply_apply,
    coordTensor_apply, Finsupp.smul_apply, smul_eq_mul, mul_comm]

/-- A vector is zero if all its partial evaluations vanish. -/
private theorem eq_zero_of_sliceL {u : J × J' →₀ K} (h : ∀ η, sliceL η u = 0) : u = 0 := by
  ext ⟨j, j'⟩
  rw [← sliceL_lapply, h]
  rfl

/-- The partial evaluation is linear in the functional. -/
private theorem sliceR_smul (c : K) (ξ : (J →₀ K) →ₗ[K] K) (u : J × J' →₀ K) : sliceR (c • ξ) u = c • sliceR ξ u :=
  LinearMap.congr_fun (linearMap_ext_coordTensor (f := sliceR (c • ξ)) (g := c • sliceR ξ) fun u v => by
    rw [sliceR_coordTensor, LinearMap.smul_apply, LinearMap.smul_apply, sliceR_coordTensor, smul_smul, smul_eq_mul]) u

end Pairs

namespace GlRep

variable {K : Type*} [CommRing K] {I : Type*} [DecidableEq I] {p : I → Parity} {J J' : Type*}

/-! ### The tensor product -/

section Tensor

variable (ρ : GlRep K p J) (σ : GlRep K p J')

/-- The action of a matrix unit `E` on the basis vectors `j ⊗ j'` of the tensor product:
`E j ⊗ j' + (-1)^(|E||j|) j ⊗ E j'`. -/
def tensorAct (x : I × I) (j : J × J') : J × J' →₀ K :=
  coordTensor (ρ.act x j.1) (Finsupp.single j.2 1) +
    coordTensor (ρ.signOp (p x.1 + p x.2) (Finsupp.single j.1 1)) (σ.act x j.2)

/-- The linear extension of the action on the basis vectors, applied to `u ⊗ v`. -/
private theorem tensorAct_pair (x : I × I) (u : J →₀ K) (v : J' →₀ K) :
    Finsupp.linearCombination K (tensorAct ρ σ x) (coordTensor u v) =
      coordTensor (ρ.op x u) v + coordTensor (ρ.signOp (p x.1 + p x.2) u) (σ.op x v) := by
  induction u using Finsupp.induction_linear with
  | zero => simp [coordTensor_zero_left]
  | add u u' hu hu' => simp only [coordTensor_add_left, map_add, hu, hu']; abel
  | single j a =>
    induction v using Finsupp.induction_linear with
    | zero => simp [coordTensor_zero_right]
    | add v v' hv hv' => simp only [coordTensor_add_right, map_add, hv, hv']; abel
    | single j' b =>
      have h1 : Finsupp.single j a = a • Finsupp.single j (1 : K) := by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      have h2 : Finsupp.single j' b = b • Finsupp.single j' (1 : K) := by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [coordTensor_single, Finsupp.linearCombination_single, tensorAct, op_single, op_single, h1, h2, map_smul]
      simp only [coordTensor_smul_left, coordTensor_smul_right]
      module

/-- The matrix units that occur in the bracket of `E_x` and `E_y` have the parity `|E_x| + |E_y|`. -/
theorem parity_of_mem {x y c : I × I} (h : c ∈ (glBracket (R := K) p x y).support) :
    p c.1 + p c.2 = p x.1 + p x.2 + (p y.1 + p y.2) := by
  rcases mem_support_glBracket h with ⟨h', rfl⟩ | ⟨h', rfl⟩
  · dsimp only
    rw [← h', parity_cancel]
  · dsimp only
    rw [h', Parity.add_comm (p x.1 + p x.2), parity_cancel]

omit [DecidableEq I] in
/-- Linear combinations in the first factor of a tensor product. -/
private theorem linComb_pair_left (l : I × I →₀ K) (f : I × I → J →₀ K) (v : J' →₀ K) :
    Finsupp.linearCombination K (fun c => coordTensor (f c) v) l = coordTensor (Finsupp.linearCombination K f l) v := by
  induction l using Finsupp.induction_linear with
  | zero => simp [coordTensor_zero_left]
  | add l l' h h' => simp only [map_add, coordTensor_add_left, h, h']
  | single c a => rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, coordTensor_smul_left]

omit [DecidableEq I] in
/-- Linear combinations in the second factor of a tensor product. -/
private theorem linComb_pair_right (l : I × I →₀ K) (u : J →₀ K) (f : I × I → J' →₀ K) :
    Finsupp.linearCombination K (fun c => coordTensor u (f c)) l = coordTensor u (Finsupp.linearCombination K f l) := by
  induction l using Finsupp.induction_linear with
  | zero => simp [coordTensor_zero_right]
  | add l l' h h' => simp only [map_add, coordTensor_add_right, h, h']
  | single c a => rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, coordTensor_smul_right]

/-- **The tensor product of two representations.** A matrix unit acts by
`E (u ⊗ v) = E u ⊗ v + (-1)^(|E||u|) u ⊗ E v`. -/
def tensor : GlRep K p (J × J') where
  par j := ρ.par j.1 + σ.par j.2
  act := tensorAct ρ σ
  act_par x j i hi := by
    -- one of the two terms of the matrix entry is not zero
    obtain ⟨j, j'⟩ := j
    obtain ⟨i, i'⟩ := i
    have h1 : coordTensor (ρ.act x j) (Finsupp.single j' 1) (i, i') +
        coordTensor (ρ.signOp (p x.1 + p x.2) (Finsupp.single j 1)) (σ.act x j') (i, i') ≠ 0 :=
          Finsupp.mem_support_iff.mp hi
    rw [coordTensor_apply, coordTensor_apply, signOp_apply] at h1
    dsimp only
    by_cases h2 : ρ.act x j i * (Finsupp.single j' (1 : K)) i' = 0
    · rw [h2, zero_add] at h1
      have h3 := right_ne_zero_of_mul h1
      have h4 : j = i := by
        by_contra h
        rw [Finsupp.single_eq_of_ne (Ne.symm h), mul_zero, zero_mul] at h1
        exact h1 rfl
      rw [σ.act_par x j' i' (Finsupp.mem_support_iff.mpr h3), h4]
      generalize p x.1 + p x.2 = a
      generalize ρ.par i = b
      generalize σ.par j' = c
      cases a <;> cases b <;> cases c <;> rfl
    · have h3 := left_ne_zero_of_mul h2
      have h4 : j' = i' := by
        by_contra h
        rw [Finsupp.single_eq_of_ne (Ne.symm h), mul_zero] at h2
        exact h2 rfl
      rw [ρ.act_par x j i (Finsupp.mem_support_iff.mpr h3), h4, Parity.add_assoc]
  act_lin x y j := by
    -- the basis vectors `j`, `j'` can be replaced by arbitrary vectors `u`, `v`
    obtain ⟨j, j'⟩ := j
    have h0 : ∀ z, tensorAct ρ σ z (j, j') = coordTensor (ρ.op z (Finsupp.single j 1)) (Finsupp.single j' 1) +
        coordTensor (ρ.signOp (p z.1 + p z.2) (Finsupp.single j 1)) (σ.op z (Finsupp.single j' 1)) := fun z => by
      rw [← tensorAct_pair, coordTensor_single, mul_one, Finsupp.linearCombination_single, one_smul]
    generalize Finsupp.single j (1 : K) = u at h0
    generalize Finsupp.single j' (1 : K) = v at h0
    -- the action of the bracket on `u ⊗ v`
    have h1 : Finsupp.linearCombination K (fun c => tensorAct ρ σ c (j, j')) (glBracket p x y) =
        coordTensor (Finsupp.linearCombination K (fun c => ρ.op c u) (glBracket p x y)) v +
          coordTensor (ρ.signOp (p x.1 + p x.2 + (p y.1 + p y.2)) u)
            (Finsupp.linearCombination K (fun c => σ.op c v) (glBracket p x y)) := by
      rw [← linComb_pair_left, ← linComb_pair_right]
      simp only [h0]
      rw [linComb_add]
      congr 1
      rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
      exact Finsupp.sum_congr fun c hc => by rw [parity_of_mem hc]
    have h2 := ρ.op_op' x y u
    have h3 := σ.op_op' x y v
    rw [h1, ← sub_eq_iff_eq_add'.mpr h2, ← sub_eq_iff_eq_add'.mpr h3, h0, h0]
    -- in the supercommutator the terms in which `E_x` and `E_y` act on different factors cancel
    simp only [map_add, tensorAct_pair, op_signOp, signOp_signOp]
    have h4 : glSign K p x y = Parity.koszulSign K (p x.1 + p x.2) (p y.1 + p y.2) := rfl
    have h5 : Parity.koszulSign K (p y.1 + p y.2) (p x.1 + p x.2) =
      Parity.koszulSign K (p x.1 + p x.2) (p y.1 + p y.2) := Parity.koszulSign_comm K _ _
    have h6 := Parity.koszulSign_mul_self K (p x.1 + p x.2) (p y.1 + p y.2)
    rw [h4, h5, Parity.add_comm (p y.1 + p y.2) (p x.1 + p x.2)]
    simp only [sub_eq_add_neg, ← neg_smul, coordTensor_add_left, coordTensor_add_right, coordTensor_smul_left,
      coordTensor_smul_right, smul_add]
    linear_combination (norm := module) h6 •
      coordTensor (ρ.signOp (p x.1 + p x.2) (ρ.op y u)) (σ.op x v)
  wt j i := ρ.wt j.1 i + σ.wt j.2 i
  act_diag i j := by
    obtain ⟨j, j'⟩ := j
    rw [tensorAct, Parity.add_self, signOp_even, act_diag, act_diag, coordTensor_single, coordTensor_single,
      ← Finsupp.single_add]
    push_cast
    rw [mul_one, one_mul]

/-- **A matrix unit on the tensor product**: `E (u ⊗ v) = E u ⊗ v + (-1)^(|E||u|) u ⊗ E v`. -/
theorem tensor_op (x : I × I) (u : J →₀ K) (v : J' →₀ K) : (ρ.tensor σ).op x (coordTensor u v) =
    coordTensor (ρ.op x u) v + coordTensor (ρ.signOp (p x.1 + p x.2) u) (σ.op x v) := tensorAct_pair ρ σ x u v

/-- The operator of a matrix unit `E` on the tensor product is the sum of the operators `E ⊗ 1` and `s ⊗ E`, where `s`
is the sign operator for the parity of `E`. -/
theorem tensor_op_eq (x : I × I) : (ρ.tensor σ).op x =
    mapPair (ρ.op x) LinearMap.id + mapPair (ρ.signOp (p x.1 + p x.2)) (σ.op x) :=
  linearMap_ext_coordTensor fun u v => by
    rw [tensor_op, LinearMap.add_apply, mapPair_coordTensor, mapPair_coordTensor, LinearMap.id_apply]

/-- The sign operators on the tensor product are the tensor products of the sign operators. -/
theorem tensor_signOp (q : Parity) (u : J →₀ K) (v : J' →₀ K) :
    (ρ.tensor σ).signOp q (coordTensor u v) = coordTensor (ρ.signOp q u) (σ.signOp q v) := by
  ext ⟨j, j'⟩
  have h1 : (ρ.tensor σ).par (j, j') = ρ.par j + σ.par j' := rfl
  rw [signOp_apply, coordTensor_apply, coordTensor_apply, signOp_apply, signOp_apply, h1, Parity.koszulSign_add_right]
  ring

variable {ρ σ} {L L' : Type*} {ρ' : GlRep K p L} {σ' : GlRep K p L'}

/-- **The tensor product of two homomorphisms** is a homomorphism. -/
theorem IsHom.tensor {f : (J →₀ K) →ₗ[K] (L →₀ K)} {g : (J' →₀ K) →ₗ[K] (L' →₀ K)} (hf : ρ.IsHom ρ' f)
    (hg : σ.IsHom σ' g) : (ρ.tensor σ).IsHom (ρ'.tensor σ') (mapPair f g) := by
  constructor
  · intro x
    refine LinearMap.congr_fun (linearMap_ext_coordTensor (f := mapPair f g ∘ₗ (ρ.tensor σ).op x)
      (g := (ρ'.tensor σ').op x ∘ₗ mapPair f g) fun u v => ?_)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, tensor_op, map_add, mapPair_coordTensor, mapPair_coordTensor,
      mapPair_coordTensor, tensor_op, hf.map_op, hf.map_signOp, hg.map_op]
  · refine LinearMap.congr_fun (linearMap_ext_coordTensor (f := mapPair f g ∘ₗ (ρ.tensor σ).signOp .odd)
      (g := (ρ'.tensor σ').signOp .odd ∘ₗ mapPair f g) fun u v => ?_)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, tensor_signOp, mapPair_coordTensor, mapPair_coordTensor,
      tensor_signOp, hf.map_sign, hg.map_sign]

/-- Tensor products of equivalent representations are equivalent. -/
theorem Equivalent.tensor (hρ : ρ.Equivalent ρ') (hσ : σ.Equivalent σ') :
    (ρ.tensor σ).Equivalent (ρ'.tensor σ') := by
  obtain ⟨f, hf⟩ := hρ
  obtain ⟨g, hg⟩ := hσ
  have h1 : ∀ v, mapPair f.symm.toLinearMap g.symm.toLinearMap (mapPair f.toLinearMap g.toLinearMap v) = v :=
    LinearMap.congr_fun (linearMap_ext_coordTensor (f := mapPair f.symm.toLinearMap g.symm.toLinearMap ∘ₗ
      mapPair f.toLinearMap g.toLinearMap) (g := LinearMap.id) fun u v => by
        simp [mapPair_coordTensor])
  have h2 : ∀ v, mapPair f.toLinearMap g.toLinearMap (mapPair f.symm.toLinearMap g.symm.toLinearMap v) = v :=
    LinearMap.congr_fun (linearMap_ext_coordTensor (f := mapPair f.toLinearMap g.toLinearMap ∘ₗ
      mapPair f.symm.toLinearMap g.symm.toLinearMap) (g := LinearMap.id) fun u v => by
        simp [mapPair_coordTensor])
  exact ⟨LinearEquiv.ofLinearMap _ _ (LinearMap.ext h2) (LinearMap.ext h1), hf.tensor hg⟩

end Tensor

/-! ### The leading component of a highest vector -/

section Leading

variable {K : Type*} [Field K] {I : Type*} [DecidableEq I] {p : I → Parity} {J J' : Type*} {ρ : GlRep K p J}
  {σ : GlRep K p J'}

/-- If a matrix unit `E` annihilates the vector `u` of the tensor product, then it maps the partial evaluation of `u`
with `η` to a multiple of the partial evaluation with `η ∘ E`, up to signs. -/
private theorem op_sliceL {x : I × I} {u : J × J' →₀ K} (h : (ρ.tensor σ).op x u = 0) (η : (J' →₀ K) →ₗ[K] K) :
    ρ.op x (sliceL η u) = -ρ.signOp (p x.1 + p x.2) (sliceL (η ∘ₗ σ.op x) u) := by
  rw [tensor_op_eq, LinearMap.add_apply] at h
  have h1 := congrArg (sliceL η) h
  rw [map_add, sliceL_mapPair, sliceL_mapPair, map_zero] at h1
  exact eq_neg_of_add_eq_zero_left h1

/-- The diagonal matrix units on the partial evaluations of a weight vector. -/
private theorem op_diag_sliceL {w : I → ℤ} {u : J × J' →₀ K} (h : (ρ.tensor σ).HasWeight w u) (i : I)
    (η : (J' →₀ K) →ₗ[K] K) :
    ρ.op (i, i) (sliceL η u) = (w i : K) • sliceL η u - sliceL (η ∘ₗ σ.op (i, i)) u := by
  have h1 := h i
  rw [tensor_op_eq, LinearMap.add_apply] at h1
  have h2 := congrArg (sliceL η) h1
  rw [map_add, sliceL_mapPair, sliceL_mapPair, map_smul, Parity.add_self, signOp_even] at h2
  exact eq_sub_of_add_eq h2

/-- **The leading component determines a highest vector of a tensor product.** Let `v` be a highest vector of an
irreducible representation `ρ` with a finite basis, and `j` a basis vector that occurs in `v`. Let `u` be a weight
vector of `ρ ⊗ σ` that is annihilated by all `E_ab` with `a` before `b`. If the component of `u` with the first factor
`j` vanishes, then `u = 0`. -/
theorem IsHighest.eq_zero_of_sliceR [CharZero K] [Finite J] {o : List I} {w w' : I → ℤ} {v : J →₀ K}
    (hv : ρ.IsHighest o w v) (hρ : ρ.IsIrreducible) (ho : IsOrder o) {j : J} (hj : v j ≠ 0) {u : J × J' →₀ K}
    (hw : (ρ.tensor σ).HasWeight w' u) (hu : o.Pairwise fun a b => (ρ.tensor σ).op (a, b) u = 0)
    (h : sliceR (Finsupp.lapply j) u = 0) : u = 0 := by
  -- the span of all partial evaluations of `u` and of their images under the parity operator is mapped to itself by the
  -- `E_ab` with `a` before `b` and by the diagonal matrix units
  let S : Submodule K (J →₀ K) :=
    Submodule.span K {x | ∃ (q : Parity) (η : (J' →₀ K) →ₗ[K] K), x = ρ.signOp q (sliceL η u)}
  have hS : ∀ q η, ρ.signOp q (sliceL η u) ∈ S := fun q η => Submodule.subset_span ⟨q, η, rfl⟩
  have h1 : S = ⊥ := by
    refine hv.eq_bot hρ ho hj (fun i x hx => ?_) (fun a b hab x hx => ?_) fun x hx => ?_
    · induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨q, η, rfl⟩ := hx
        rw [op_signOp, op_diag_sliceL hw, map_sub, map_smul]
        exact S.smul_mem _ (sub_mem (S.smul_mem _ (hS q η)) (hS q _))
      | zero => rw [map_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul c x _ hx => rw [map_smul]; exact S.smul_mem c hx
    · induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨q, η, rfl⟩ := hx
        rw [op_signOp, op_sliceL (ho.pairwise_iff.mp hu a b hab), map_neg, signOp_signOp]
        exact S.smul_mem _ (neg_mem (hS _ _))
      | zero => rw [map_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul c x _ hx => rw [map_smul]; exact S.smul_mem c hx
    · induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨q, η, rfl⟩ := hx
        have h2 : sliceL η u j = η (sliceR (Finsupp.lapply j) u) := by rw [sliceR_sliceL]; rfl
        rw [signOp_apply, h2, h, map_zero, mul_zero]
      | zero => rfl
      | add x y _ _ hx hy => rw [Finsupp.add_apply, hx, hy, add_zero]
      | smul c x _ hx => rw [Finsupp.smul_apply, hx, smul_zero]
  refine eq_zero_of_sliceL fun η => ?_
  have h2 := hS .even η
  rwa [h1, Submodule.mem_bot, signOp_even] at h2

/-- **The leading component commutes with the lowering operators.** If the basis vector `j` does not occur in the image
of `E_x` on `ρ`, the component with the first factor `j` of `E_x u` is `±E_x` applied to this component of `u`. -/
theorem sliceR_tensor_op {x : I × I} {j : J} (hx : ∀ v, ρ.op x v j = 0) (u : J × J' →₀ K) :
    sliceR (Finsupp.lapply j) ((ρ.tensor σ).op x u) =
      Parity.koszulSign K (p x.1 + p x.2) (ρ.par j) • σ.op x (sliceR (Finsupp.lapply j) u) := by
  rw [tensor_op_eq, LinearMap.add_apply, map_add, sliceR_mapPair, sliceR_mapPair]
  have h1 : (Finsupp.lapply j : (J →₀ K) →ₗ[K] K) ∘ₗ ρ.op x = 0 := LinearMap.ext hx
  have h2 : (Finsupp.lapply j : (J →₀ K) →ₗ[K] K) ∘ₗ ρ.signOp (p x.1 + p x.2) =
      Parity.koszulSign K (p x.1 + p x.2) (ρ.par j) • Finsupp.lapply j := LinearMap.ext fun v => ρ.signOp_apply _ v j
  have h3 : ∀ u : J × J' →₀ K, sliceR (0 : (J →₀ K) →ₗ[K] K) u = 0 := fun u => by
    rw [← zero_smul K (0 : (J →₀ K) →ₗ[K] K), sliceR_smul, zero_smul]
  rw [h1, h3, map_zero, zero_add, h2, sliceR_smul, map_smul]

/-- **The weight of the leading component**: if `u` has the weight `w`, then the component of `u` with the first factor
`j` has the weight `w` minus the weight of `j`. -/
theorem HasWeight.sliceR {w : I → ℤ} {u : J × J' →₀ K} (h : (ρ.tensor σ).HasWeight w u) (j : J) :
    σ.HasWeight (fun i => w i - ρ.wt j i) (sliceR (Finsupp.lapply j) u) := fun i => by
  have h1 := congrArg (VertexAlgebraTools.sliceR (Finsupp.lapply j)) (h i)
  have h3 : (Finsupp.lapply j : (J →₀ K) →ₗ[K] K) ∘ₗ ρ.op (i, i) = (ρ.wt j i : K) • Finsupp.lapply j :=
    LinearMap.ext fun v => ρ.op_diag_apply i v j
  have h4 : ρ.signOp .even = LinearMap.id := LinearMap.ext ρ.signOp_even
  rw [tensor_op_eq, LinearMap.add_apply, map_add, sliceR_mapPair, sliceR_mapPair, Parity.add_self, h3, sliceR_smul, h4,
    LinearMap.comp_id, LinearMap.id_apply, map_smul] at h1
  rw [eq_sub_of_add_eq' h1, ← sub_smul]
  push_cast
  rfl

/-- **The tensor product of two highest vectors** for the same order is a highest vector, and its weight is the sum of
the weights. -/
theorem IsHighest.coordTensor {o : List I} {w w' : I → ℤ} {v : J →₀ K} {v' : J' →₀ K} (hv : ρ.IsHighest o w v)
    (hv' : σ.IsHighest o w' v') : (ρ.tensor σ).IsHighest o (fun i => w i + w' i) (coordTensor v v') := by
  refine ⟨fun h => ?_, fun i => ?_, ?_⟩
  · obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hv.ne_zero
    obtain ⟨j', hj'⟩ := Finsupp.ne_iff.mp hv'.ne_zero
    have h1 := DFunLike.congr_fun h (j, j')
    rw [coordTensor_apply] at h1
    exact mul_ne_zero hj hj' h1
  · rw [tensor_op, hv.weight i, hv'.weight i, coordTensor_smul_left, coordTensor_smul_right, Parity.add_self,
      signOp_even, ← add_smul]
    push_cast
    rfl
  · refine (hv.raise.and hv'.raise).imp fun {a b} h => ?_
    rw [tensor_op, h.1, h.2, coordTensor_zero_left, coordTensor_zero_right, add_zero]

end Leading

end GlRep

end VertexAlgebraTools
