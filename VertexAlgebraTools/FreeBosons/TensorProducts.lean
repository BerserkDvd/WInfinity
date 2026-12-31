module

public import VertexAlgebraTools.FreeBosons.UniversalProperty
public import VertexAlgebraTools.Constructions.TensorProducts

import VertexAlgebraTools.Constructions.Commutants

/-!
# Splitting a family of free bosons

The vertex algebra of `L + M` free bosons of the level `κ` is the tensor product of the algebras of the first `L` and of
the last `M` bosons. The level is arbitrary, and `κ`, `L` and `M` can be zero.

* `bosonSplit L M κ`: the homomorphism to the tensor product that maps the first `L` currents to `Jᵢ ⊗ 1` and the other
  currents to `1 ⊗ Jⱼ`.
* `bosonTensorEquiv L M κ`: the inverse isomorphism. On polynomials it renames the two sets of variables and multiplies
  (`joinLinear`). As a homomorphism it is called `bosonJoin`.
* `IsBosonFamily.append`: let `a` and `b` be families of free bosons of the same level in a vertex algebra with
  `aᵢ₍ₙ₎bⱼ = 0` for all `n ≥ 0`. Then the two families together are a family of free bosons.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra
open scoped TensorProduct
open FreeBosons hiding vac

variable {R : Type*} [CommRing R] [Algebra ℚ R] {V : Type*} [AddCommGroup V] [Module R V]
  [VertexAlgebra R V] {L M : ℕ} {κ : R}

/-- Concatenation of two families with regular mixed products. -/
theorem IsBosonFamily.append {a : Fin L → V} {b : Fin M → V}
    (ha : IsBosonFamily a κ) (hb : IsBosonFamily b κ)
    (h : ∀ i j (n : ℕ), prod (𝕜 := R) n (a i) (b j) = 0) :
    IsBosonFamily (Fin.append a b) κ where
  current i := by
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact ha.current i
    | right i => rw [Fin.append_right]; exact hb.current i
  regular i j hij n := by
    induction i using Fin.addCases <;> induction j using Fin.addCases
    · rw [Fin.append_left, Fin.append_left]
      exact ha.regular _ _ (fun e => hij (congrArg _ e)) n
    · rw [Fin.append_left, Fin.append_right]
      exact h _ _ n
    · rw [Fin.append_right, Fin.append_left]
      exact prod_nonneg_symm (h _ _) n
    · rw [Fin.append_right, Fin.append_right]
      exact hb.regular _ _ (fun e => hij (congrArg _ e)) n

variable (L M) (κ)

/-- Send each coordinate current to the corresponding factor of the tensor product. -/
def bosonSplit :
    VertexAlgHom R (FreeBosons R (L + M) κ)
      (FreeBosons R L κ ⊗[R] FreeBosons R M κ) :=
  bosonHom (((bosonFamily L κ).map (tensorInl R _ _)).append
    ((bosonFamily M κ).map (tensorInr R _ _)) (by
      intro i j n
      rw [tensorInl_apply, tensorInr_apply, prod_tmul_vac_left, prod_vac_nonneg _ _ (Int.natCast_nonneg n),
        TensorProduct.zero_tmul]))

/-- The first block of currents maps to the left factor. -/
@[simp] theorem bosonSplit_left (i : Fin L) :
    bosonSplit L M κ (J (Fin.castAdd M i)) = J i ⊗ₜ[R] vac (𝕜 := R) := by
  rw [bosonSplit, bosonHom_J, Fin.append_left, tensorInl_apply]

/-- The second block of currents maps to the right factor. -/
@[simp] theorem bosonSplit_right (j : Fin M) :
    bosonSplit L M κ (J (Fin.natAdd L j)) = vac (𝕜 := R) ⊗ₜ[R] J j := by
  rw [bosonSplit, bosonHom_J, Fin.append_right, tensorInr_apply]

/-- The map to the tensor product is surjective: its image contains both factors, and `x ⊗ y = (x ⊗ 1)₍₋₁₎(1 ⊗ y)`. -/
theorem bosonSplit_surjective : Function.Surjective (bosonSplit L M κ) := by
  let f := renameBosonsHom (𝕜 := R) (κ := κ) (Fin.castAdd M) (Fin.castAdd_injective L M)
  let g := renameBosonsHom (𝕜 := R) (κ := κ) (Fin.natAdd L) (Fin.natAdd_injective M L)
  have hl : (bosonSplit L M κ).comp f = tensorInl R _ _ := by
    apply bosonHom_ext
    intro i
    rw [hom_comp_apply, show f _ = _ from renameBosonsHom_apply _ _ _, renameBosons_J,
      bosonSplit_left, tensorInl_apply]
  have hr : (bosonSplit L M κ).comp g = tensorInr R _ _ := by
    apply bosonHom_ext
    intro j
    rw [hom_comp_apply, show g _ = _ from renameBosonsHom_apply _ _ _, renameBosons_J,
      bosonSplit_right, tensorInr_apply]
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨u + v, map_add _ _ _⟩
  | tmul x y =>
    refine ⟨prod (𝕜 := R) (-1) (f x) (g y), ?_⟩
    rw [VertexAlgHom.map_prod, ← hom_comp_apply, ← hom_comp_apply, hl, hr,
      tensorInl_apply, tensorInr_apply, ← tmul_eq_prod]

private theorem join_creation (i : Fin (L + M)) (r : ℕ)
    (z : FreeBosons R L κ ⊗[R] FreeBosons R M κ) :
    joinLinear L M (prod (𝕜 := R) (-1 - r) (bosonSplit L M κ (J i)) z) =
      prod (𝕜 := R) (-1 - r) (J i) (joinLinear L M z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul x y =>
    apply FreeBosons.ext
    induction i using Fin.addCases with
    | left i =>
      rw [bosonSplit_left, prod_tmul_vac_left, joinLinear_tmul, prod_J, renameBosons_val, aMode_neg_val,
        map_mul, MvPolynomial.rename_X, prod_J, aMode_neg_val, joinLinear_tmul, renameBosons_val]
      exact mul_assoc _ _ _
    | right j =>
      rw [bosonSplit_right, prod_vac_tmul_right, joinLinear_tmul, prod_J, renameBosons_val,
        renameBosons_val, aMode_neg_val, map_mul, MvPolynomial.rename_X, prod_J, aMode_neg_val,
        joinLinear_tmul, renameBosons_val, renameBosons_val]
      exact mul_left_comm _ _ _

/-- Joining the two sets of polynomial variables undoes the splitting. -/
@[simp] theorem joinLinear_bosonSplit (x : FreeBosons R (L + M) κ) :
    joinLinear L M (bosonSplit L M κ x) = x := by
  let K := LinearMap.ker ((joinLinear L M).comp (bosonSplit L M κ).toLinearMap - LinearMap.id)
  have mem (y : FreeBosons R (L + M) κ) :
      y ∈ K ↔ joinLinear L M (bosonSplit L M κ y) = y :=
    LinearMap.mem_ker.trans sub_eq_zero
  have le : allWords R (fun i : Fin (L + M) => J (κ := κ) i) ≤ K := by
    apply allWords_le
    · rw [mem, VertexAlgHom.map_vac, vac_tensor]
      apply FreeBosons.ext
      simp [joinLinear_tmul, vac_eq, renameBosons_vac]
    · intro i r y hy
      rw [mem, VertexAlgHom.map_prod, join_creation, (mem y).mp hy]
  rw [allWords_J] at le
  exact (mem x).mp (le Submodule.mem_top)

/-- Tensor factorization at arbitrary level over a commutative rational algebra. -/
def bosonTensorEquiv :
    VertexAlgEquiv R (FreeBosons R L κ ⊗[R] FreeBosons R M κ)
      (FreeBosons R (L + M) κ) :=
  VertexAlgEquiv.symm {
    toLinearEquiv := {
      toLinearMap := (bosonSplit L M κ).toLinearMap
      invFun := joinLinear L M
      left_inv := joinLinear_bosonSplit L M κ
      right_inv := by
        intro z
        obtain ⟨x, rfl⟩ := bosonSplit_surjective L M κ z
        change bosonSplit L M κ (joinLinear L M (bosonSplit L M κ x)) = _
        rw [joinLinear_bosonSplit] }
    map_vac' := VertexAlgHom.map_vac (bosonSplit L M κ)
    map_prod' := VertexAlgHom.map_prod (bosonSplit L M κ) }

/-- The equivalence is the polynomial joining map on all tensors. -/
@[simp] theorem bosonTensorEquiv_apply
    (z : FreeBosons R L κ ⊗[R] FreeBosons R M κ) :
    bosonTensorEquiv L M κ z = joinLinear L M z := rfl

/-- Joining bosons as a homomorphism, with polynomial multiplication on pure tensors. -/
def bosonJoin :
    VertexAlgHom R (FreeBosons R L κ ⊗[R] FreeBosons R M κ)
      (FreeBosons R (L + M) κ) :=
  (bosonTensorEquiv L M κ).hom

/-- Splitting after joining recovers the original tensor. -/
@[simp] theorem bosonSplit_joinLinear
    (z : FreeBosons R L κ ⊗[R] FreeBosons R M κ) :
    bosonSplit L M κ (joinLinear L M z) = z :=
  (bosonTensorEquiv L M κ).toLinearEquiv.symm_apply_apply z

/-- The polynomial joining map is injective, including over rings with zero divisors. -/
theorem bosonJoin_injective : Function.Injective (joinLinear (𝕜 := R) (κ := κ) L M) :=
  (bosonTensorEquiv L M κ).toLinearEquiv.injective

end VertexAlgebraTools
