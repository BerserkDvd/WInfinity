module

public import RectangularW.Degenerate.Lines
public import RectangularW.Vacuum
public import VertexAlgebraTools.Modules.InsertionProducts

import RectangularW.Sphere.MiuraOperators
import RectangularW.VacuumWeights
import Mathlib.Tactic.Ring

/-!
# Correlators of lines, and lines on tensor products

This file is about lines with matrix indices of any of the three sorts of `RectangularW.Degenerate.Lines`, that is,
operators between modules of `W_{1+∞}` with matrix coefficients and at least two matrix indices that satisfy the
commutation relations with the modes `J^{ab}_n`, with `P₍₀₎` and with the operators `𝓔^{ab}`, `a ≠ b`. The matrices
`X^{ab}` and the masses are arbitrary.

**The equations of first order** (`MatW1Inf.correlator_charge`). Let `O₀, …, O_{n-1}` be lines, `Oᵢ : M_{i+1} → M_i`.
Let `v ∈ M_n` be a vector that the operators `J^{ab}_m`, `m ≥ 0`, and `𝓔^{ab}` annihilate, and let `w` be a functional
on `M₀` that vanishes on the images of the `J^{ab}_{-1-m}`, `m ≥ 0`, and `𝓔^{ab}`. Then the correlator
`G = w(O₀(z₀) ⋯ O_{n-1}(z_{n-1}) v)`, expanded for `|z₀| > ⋯ > |z_{n-1}|`, satisfies for all `a ≠ b`

`Q_L^{ab} G = G Q_R^{ab}`,   `Q^{ab} = -∑ᵢ eᵢ Xᵢ^{ab} ∂ᵢ + ε₁ ∑_{i≠j} (zᵢ - zⱼ)⁻¹ ∑_h Xᵢ^{ah} Xⱼ^{hb}`.

Here `Q_L` contains the points at which there is an action from the left, that is, the lines that end from the left and
those that cross the surface. `Q_R` contains the lines that end from the right and those that cross. The equation is
stated for the integrals of `G` against test functions. The operators `Q^{ab}` do not contain the parameter `c`. For
Miura operators see also `RectangularW.Calogero.FamilyOperators`, where `Q^{ab}` is a matrix of differential operators.

* `MatW1Inf.isInvariantVector_vac`, `MatW1Inf.isInvariantFunctional_vacExp`: the vacuum and the vacuum expectation value
  of `W_{1+∞}` satisfy the hypotheses.
* `MatW1Inf.correlator_translation`: the correlators are invariant under translations, if `P₍₀₎` annihilates `v` and `w`
  vanishes on its image.
* `MatW1Inf.correlator_current`: the Ward identities of the modes `J^{ab}_r`. For `r = 0` they say that the correlators
  are invariant under constant matrices.

**Lines at every level.** Let `φ⁻` be a line that ends from the left, between modules with the parameter `c₁`. For every
module `S` with the parameter `c₂` the fields `φ⁻ ⊗ 1` are such a line between the tensor products with `S`, which are
modules with the parameter `c₁ + c₂` (`MatW1Inf.isInsertion_leftEnd_rTensor`). For a line `φ⁺` that ends from the right
the same holds for `1 ⊗ φ⁺` (`MatW1Inf.isInsertion_rightEnd_lTensor`). The composition of a line with homomorphisms of
modules is also a line with the same data. This is `MatW1Inf.isModeHom_of_isHom` together with `IsInsertion.compRight`
and `IsInsertion.lcomp`.

*Proofs.* The product of the lines is an insertion (`IsInsertion.family`): the derivatives and the actions of the
matrices at the points are added, and for every pair of points `i < j` there is the additional potential with
`∑_{m ≥ 0} zᵢ^{-1-m} zⱼ^m = (zᵢ - zⱼ)⁻¹`. Between `w` and `v` all terms with modes of the currents vanish.

The statement on tensor products is `IsInsertion.rTensor` for the coproduct `MatW1Inf.actsByCoproduct`.

## Sources

For points of one kind the operators `Q^{ab}` are, up to a constant factor and the order of the indices, the generators
`J₁^{ab}` of D. Bernard, K. Hikami and M. Wadati, arXiv:hep-th/9412194, (5), for the rational spin Calogero model. With
trigonometric functions they are in D. Bernard, M. Gaudin, F. D. M. Haldane and V. Pasquier, arXiv:hep-th/9301084,
(2.6). For products of primary fields of `𝔰𝔲(2)` at level one such equations are in D. Bernard, V. Pasquier and D.
Serban, arXiv:hep-th/9404050, (4.6) and (4.8), with trigonometric functions. For matrices of size one the corresponding
equation is of second order, see `W1Infinity.Degenerate.InsertionProducts`. There the product of several lines on one
surface is the junction (2.39)–(2.40) of D. Gaiotto and M. Rapčák, arXiv:2012.04118.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra Filter
open scoped TensorProduct
open Finset (range)
open Function (update)

universe u v

namespace MatW1Inf

/-! ### Invariant vectors and functionals -/

section Invariant

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I]
  {ε₁ ε₃ c : R} {M : Type*} [AddCommGroup M] [Module R M] [VertexModule R (MatW1Inf I R ε₁ ε₃ c) M]

variable (I ε₁ ε₃ c) in
/-- **Invariant vectors**: vectors that the modes `J^{ab}_m`, `m ≥ 0`, and the operators `𝓔^{ab}`, `a ≠ b`, annihilate.
The vacuum is an example (`isInvariantVector_vac`). -/
structure IsInvariantVector (v : M) : Prop where
  /-- The modes `J^{ab}_m`, `m ≥ 0`, annihilate the vector. -/
  current : ∀ (a b : I) (m : ℕ), modeJ ε₁ ε₃ c M a b m v = 0
  /-- The operators `𝓔^{ab}`, `a ≠ b`, annihilate the vector. -/
  charge : ∀ a b : I, a ≠ b → chargeOp ε₁ ε₃ c M a b v = 0

variable (I ε₁ ε₃ c) in
/-- **Invariant functionals**: linear functionals that vanish on the images of the modes `J^{ab}_{-1-m}`, `m ≥ 0`, and
of the operators `𝓔^{ab}`, `a ≠ b`. The vacuum expectation value is an example (`isInvariantFunctional_vacExp`). -/
structure IsInvariantFunctional (w : M →ₗ[R] R) : Prop where
  /-- The functional vanishes on the images of the modes `J^{ab}_{-1-m}`, `m ≥ 0`. -/
  current : ∀ (a b : I) (m : ℕ) (x : M), w (modeJ ε₁ ε₃ c M a b (-1 - m) x) = 0
  /-- The functional vanishes on the images of the operators `𝓔^{ab}`, `a ≠ b`. -/
  charge : ∀ a b : I, a ≠ b → ∀ x, w (chargeOp ε₁ ε₃ c M a b x) = 0

/-- For a functional that vanishes on the images of the modes `J^{ab}_{-1-m}`, `m ≥ 0`, the operator `𝓔^{ab}` can be
replaced by the zero mode of `u₁^{ab}`. -/
theorem map_chargeOp {w : M →ₗ[R] R} (h : ∀ (a b : I) (m : ℕ) (x : M), w (modeJ ε₁ ε₃ c M a b (-1 - m) x) = 0)
    (a b : I) (x : M) : w (chargeOp ε₁ ε₃ c M a b x) = w (VertexModule.act (R := R) 0 (gen ε₁ ε₃ c 1 a b) x) := by
  obtain ⟨k, hk⟩ := (eventually_chargeOp (ε₁ := ε₁) (ε₃ := ε₃) (c := c) a b x).exists
  rw [hk, map_sub, map_smul, map_sum]
  simp only [map_sum, h, Finset.sum_const_zero, smul_zero, sub_zero]

variable (I ε₁ ε₃ c)

attribute [local instance] VertexModule.adjoint in
/-- **The vacuum is an invariant vector.** -/
theorem isInvariantVector_vac :
    IsInvariantVector I ε₁ ε₃ c (vac (𝕜 := R) : MatW1Inf I R ε₁ ε₃ c) :=
  ⟨fun a b m => modeJ_vac a b m (Int.natCast_nonneg m), fun a b _ => chargeOp_vac a b⟩

attribute [local instance] VertexModule.adjoint in
/-- **The vacuum expectation value is an invariant functional.** -/
theorem isInvariantFunctional_vacExp : IsInvariantFunctional I ε₁ ε₃ c (vacExp I ε₁ ε₃ c) := by
  have h : ∀ (a b : I) (m : ℕ) (x : MatW1Inf I R ε₁ ε₃ c),
      vacExp I ε₁ ε₃ c (modeJ ε₁ ε₃ c (MatW1Inf I R ε₁ ε₃ c) a b (-1 - m) x) = 0 := fun a b =>
    killsCreation_gen_zero ε₁ ε₃ c a b
  exact ⟨h, fun a b _ x => (map_chargeOp h a b x).trans (vacExp_zero_mode 1 a b x)⟩

/-- The vacuum expectation value vanishes on the image of `P₍₀₎`. -/
theorem vacExp_preStress (x : MatW1Inf I R ε₁ ε₃ c) :
    vacExp I ε₁ ε₃ c (prod (𝕜 := R) 0 (preStress ε₁ ε₃ c) x) = 0 := by
  rw [preStress_prod_zero, map_smul, vacExp_T, smul_zero]

end Invariant

/-! ### The equations of first order -/

section Equations

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I]
  {ε₁ ε₃ c : R} {n : ℕ} {P : Fin n → Type v} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]

omit [Algebra ℚ R] [DecidableEq I] [Nontrivial I] in
/-- **The potential between `n` lines**, on a function `G` of `n` test functions: the term with the index `m` in the
expansion of `∑_{i≠j} (zᵢ - zⱼ)⁻¹ ∑_h Xᵢ^{ah} Xⱼ^{hb} G` for `|z₀| > ⋯ > |z_{n-1}|`. Here `A i (a, b) r` stands for the
multiplication by `zᵢ^r Xᵢ^{ab}`. -/
def linePotential (A : ∀ i, I × I → ℤ → Module.End R (P i)) (a b : I) (m : ℕ) (G : (∀ i, P i) → R) (f : ∀ i, P i) : R :=
  ∑ h, (pairSum G (fun i => A i (a, h) (-1 - m)) (fun j => A j (h, b) m) f -
    pairSum G (fun i => A i (h, b) (-1 - m)) (fun j => A j (a, h) m) f)

variable {M : Fin (n + 1) → Type u} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
  [∀ i, VertexModule R (MatW1Inf I R ε₁ ε₃ c) (M i)] {d : ∀ i, LineData R (I × I) (ChargeIndex I) (P i)}
  {O : ∀ i : Fin n, P i →ₗ[R] M i.succ →ₗ[R] M i.castSucc} {v : M (Fin.last n)} {w : M 0 →ₗ[R] R}

/-- **The equations of first order for correlators of lines**: `Q_L^{ab} G - G Q_R^{ab} = 0` for `a ≠ b`. The lines are
of any sorts, with any data without a potential, `v` is an invariant vector and `w` an invariant functional. The first
sum contains the derivatives, with the action of `X^{ab}` from the left minus the one from the right. The partial sums
of the second one become constant. -/
theorem correlator_charge (hd : ∀ i, (d i).potential = 0)
    (h : ∀ i, IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c (M i.succ))
      (modeOperators ε₁ ε₃ c (M i.castSucc)) (d i) (O i))
    (hv : IsInvariantVector I ε₁ ε₃ c v) (hw : IsInvariantFunctional I ε₁ ε₃ c w) {a b : I} (hab : a ≠ b)
    (f : ∀ i, P i) :
    letI G : (∀ i, P i) → R := fun f => w (chainOp n O f v)
    ∀ᶠ k : ℕ in atTop, ∑ i, G (update f i ((d i).kinetic (.charge a b hab) (f i))) + ε₁ * ∑ m ∈ range k,
      (linePotential (fun i => (d i).left) a b m G f - linePotential (fun i => (d i).right) a b m G f) = 0 := by
  have e (m : ℕ) : -(m : ℤ) - ((1 : ℕ) : ℤ) = -1 - m := by push_cast; ring
  have h1 := correlator_chainOp (ρ := fun i => modeOperators (I := I) ε₁ ε₃ c (M i)) h (b := .charge a b hab)
    (v := v) (w := w) (hv.charge a b hab) (fun s m => hv.current _ _ m) (hw.charge a b hab) (fun s m x => by
      change w (modeJ ε₁ ε₃ c (M 0) _ _ (-(m : ℤ) - ((1 : ℕ) : ℤ)) x) = 0
      rw [e]
      exact hw.current _ _ m x) f
  filter_upwards [h1] with k hk
  let G : (∀ i, P i) → R := fun f => w (chainOp n O f v)
  have h2 (m : ℕ) : ∑ i, G (update f i ((d i).potential (.charge a b hab) m (f i))) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      simp only [G]
      rw [chainOp_eq_zero O i (by rw [Function.update_self, hd]; rfl), LinearMap.zero_apply, map_zero]
  have h3 (m : ℕ) := sum_chargeCoproduct (R := R) (ε₁ := ε₁) hab m fun p q : I × I =>
    pairSum G (fun i => (d i).left q (-1 - m)) (fun j => (d j).left p m) f -
      pairSum G (fun i => (d i).right q (-1 - m)) (fun j => (d j).right p m) f
  refine Eq.trans ?_ hk
  refine congrArg _ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  refine Eq.trans ?_ (congrArg₂ (· - ·) (h2 m).symm ((h3 m).symm.trans (Finset.sum_congr rfl fun s _ => ?_)))
  · simp only [linePotential, smul_eq_mul, Finset.sum_sub_distrib]
    ring
  · rw [smul_eq_mul, ← e]
    rfl

/-- **Correlators of lines are invariant under translations**, if the operator `P₍₀₎` annihilates `v` and if `w`
vanishes on its image: the sum of the derivatives vanishes. For the vacuum and the vacuum expectation value see
`act_preStress_vac` and `vacExp_preStress`. -/
theorem correlator_translation (hd : ∀ i, (d i).potential = 0)
    (h : ∀ i, IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c (M i.succ))
      (modeOperators ε₁ ε₃ c (M i.castSucc)) (d i) (O i))
    (hv : VertexModule.act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) v = 0)
    (hw : ∀ x, w (VertexModule.act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) x) = 0) (f : ∀ i, P i) :
    ∑ i, w (chainOp n O (update f i ((d i).kinetic .translation (f i))) v) = 0 := by
  obtain ⟨k, hk⟩ := ((IsInsertion.family (ρ := fun i => modeOperators (I := I) ε₁ ε₃ c (M i)) h).charge .translation
    (tuple f) v).exists
  have h2 (m : ℕ) : onTuples (R := R) (chainOp n O) ((LineData.family (chargeCoproduct ε₁) d).potential .translation m
      (tuple f)) v = 0 := by
    have h0 : ∀ s, (chargeCoproduct (I := I) ε₁).coeff .translation m s = 0 := fun _ => rfl
    simp only [LineData.family, LinearMap.sub_apply, h0, zero_smul, Finset.sum_const_zero, LinearMap.zero_apply,
      sub_zero, onePoint_tuple, map_sum, LinearMap.sum_apply, onTuples_tuple]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [chainOp_eq_zero O i (by rw [Function.update_self, hd]; rfl), LinearMap.zero_apply]
  have h3 := congrArg w hk
  have h4 : (modeOperators (I := I) ε₁ ε₃ c (M (Fin.last n))).charge .translation v = 0 := hv
  have h5 : ∀ x, w ((modeOperators (I := I) ε₁ ε₃ c (M 0)).charge .translation x) = 0 := hw
  simp only [h2, sum_chargeCoproduct_translation, add_zero, Finset.sum_const_zero, h4, h5, map_zero, zero_add] at h3
  simpa only [LineData.family, onePoint_tuple, map_sum, onTuples_tuple, LinearMap.sum_apply] using h3.symm

/-- **The Ward identity of the modes** `J^{ab}_r`, if the mode annihilates `v` and if `w` vanishes on its image. For
`r = 0` this is the invariance of the correlators under constant matrices; the vacuum expectation value vanishes on the
images of the modes `J^{ab}_0` by `vacExp_zero_mode`. -/
theorem correlator_current (h : ∀ i, IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c (M i.succ))
      (modeOperators ε₁ ε₃ c (M i.castSucc)) (d i) (O i)) {a b : I} {r : ℤ}
    (hv : modeJ ε₁ ε₃ c (M (Fin.last n)) a b r v = 0) (hw : ∀ x, w (modeJ ε₁ ε₃ c (M 0) a b r x) = 0) (f : ∀ i, P i) :
    ∑ i, w (chainOp n O (update f i ((d i).left (a, b) r (f i))) v) =
      ∑ i, w (chainOp n O (update f i ((d i).right (a, b) r (f i))) v) := by
  have h1 := congrArg w ((IsInsertion.family (ρ := fun i => modeOperators (I := I) ε₁ ε₃ c (M i)) h).current (a, b) r
    (tuple f) v)
  have h3 : (modeOperators (I := I) ε₁ ε₃ c (M (Fin.last n))).current (a, b) r v = 0 := hv
  have h4 : ∀ x, w ((modeOperators (I := I) ε₁ ε₃ c (M 0)).current (a, b) r x) = 0 := hw
  rw [h3, h4, map_zero, zero_add, map_sub, eq_comm, sub_eq_zero] at h1
  simpa only [LineData.family, onePoint_tuple, map_sum, onTuples_tuple, LinearMap.sum_apply] using h1

end Equations

/-! ### Lines on tensor products -/

section Tensor

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I]
  {ε₁ ε₂ ε₃ c₁ c₂ e s : R} {F : Type*} [Fintype F] {X : I → I → Matrix F F R}
  {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (S : Type*) [AddCommGroup S] [Module R S]

attribute [local instance] tensorModule

/-- **Lines without an action from the right, at every level.** Let `O` be an insertion between modules with the
parameter `c₁`, whose data contain no action from the right. For every module `S` with the parameter `c₂` the operator
`O ⊗ 1` is an insertion with the same data between the tensor products with `S`, which are modules with the parameter
`c₁ + c₂`. -/
theorem isInsertion_rTensor [VertexModule R (MatW1Inf I R ε₁ ε₃ c₁) M] [VertexModule R (MatW1Inf I R ε₁ ε₃ c₁) N]
    [VertexModule R (MatW1Inf I R ε₁ ε₃ c₂) S] {P : Type*} [AddCommGroup P] [Module R P]
    {d : LineData R (I × I) (ChargeIndex I) P} (hd : d.right = 0) {O : P →ₗ[R] M →ₗ[R] N}
    (h : IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c₁ M) (modeOperators ε₁ ε₃ c₁ N) d O) :
    IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ (c₁ + c₂) (M ⊗[R] S))
      (modeOperators ε₁ ε₃ (c₁ + c₂) (N ⊗[R] S)) d (rTensorOp O S) :=
  h.rTensor hd (actsByCoproduct ε₁ ε₃ c₁ c₂) (actsByCoproduct ε₁ ε₃ c₁ c₂)

/-- **Lines without an action from the left, at every level.** Let `O` be an insertion between modules with the
parameter `c₂`, whose data contain no action from the left. For every module `S` with the parameter `c₁` the operator
`1 ⊗ O` is an insertion with the same data between the tensor products with `S`, which are modules with the parameter
`c₁ + c₂`. -/
theorem isInsertion_lTensor [VertexModule R (MatW1Inf I R ε₁ ε₃ c₂) M] [VertexModule R (MatW1Inf I R ε₁ ε₃ c₂) N]
    [VertexModule R (MatW1Inf I R ε₁ ε₃ c₁) S] {P : Type*} [AddCommGroup P] [Module R P]
    {d : LineData R (I × I) (ChargeIndex I) P} (hd : d.left = 0) {O : P →ₗ[R] M →ₗ[R] N}
    (h : IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c₂ M) (modeOperators ε₁ ε₃ c₂ N) d O) :
    IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ (c₁ + c₂) (S ⊗[R] M))
      (modeOperators ε₁ ε₃ (c₁ + c₂) (S ⊗[R] N)) d (lTensorOp O S) :=
  h.lTensor hd (actsByCoproduct ε₁ ε₃ c₁ c₂) (actsByCoproduct ε₁ ε₃ c₁ c₂)

/-- **A line that ends from the left, at every level**: if `φ⁻` is one between modules with the parameter `c₁`, then so
is the column of the fields `φ⁻_f ⊗ 1` on the tensor products with a module `S` with the parameter `c₂`. -/
theorem isInsertion_leftEnd_rTensor [VertexModule R (MatW1Inf I R ε₁ ε₃ c₁) M]
    [VertexModule R (MatW1Inf I R ε₁ ε₃ c₁) N] [VertexModule R (MatW1Inf I R ε₁ ε₃ c₂) S] {φ : F × ℤ → M →ₗ[R] N}
    (h : IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c₁ M) (modeOperators ε₁ ε₃ c₁ N)
      (leftEnd ε₂ e s X) (fieldOp φ)) :
    IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ (c₁ + c₂) (M ⊗[R] S))
      (modeOperators ε₁ ε₃ (c₁ + c₂) (N ⊗[R] S)) (leftEnd ε₂ e s X) (fieldOp fun x => (φ x).rTensor S) := by
  have h1 : fieldOp (fun x => (φ x).rTensor S) = rTensorOp (fieldOp φ) S :=
    Finsupp.lhom_ext' fun x => LinearMap.ext_ring (by simp [rTensorOp])
  rw [h1]
  exact isInsertion_rTensor S rfl h

/-- **A line that ends from the right, at every level**: if `φ⁺` is one between modules with the parameter `c₂`, then so
is the row of the fields `1 ⊗ φ⁺_f` on the tensor products with a module `S` with the parameter `c₁`. The order of the
factors matters. -/
theorem isInsertion_rightEnd_lTensor [VertexModule R (MatW1Inf I R ε₁ ε₃ c₂) M]
    [VertexModule R (MatW1Inf I R ε₁ ε₃ c₂) N] [VertexModule R (MatW1Inf I R ε₁ ε₃ c₁) S] {φ : F × ℤ → M →ₗ[R] N}
    (h : IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c₂ M) (modeOperators ε₁ ε₃ c₂ N)
      (rightEnd ε₂ e s X) (fieldOp φ)) :
    IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ (c₁ + c₂) (S ⊗[R] M))
      (modeOperators ε₁ ε₃ (c₁ + c₂) (S ⊗[R] N)) (rightEnd ε₂ e s X) (fieldOp fun x => (φ x).lTensor S) := by
  have h1 : fieldOp (fun x => (φ x).lTensor S) = lTensorOp (fieldOp φ) S :=
    Finsupp.lhom_ext' fun x => LinearMap.ext_ring (by simp [lTensorOp])
  rw [h1]
  exact isInsertion_lTensor S rfl h

end Tensor

end MatW1Inf

end RectangularW
