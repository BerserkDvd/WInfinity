module

public import W1Infinity.Construction.FiniteMiura
public import VertexAlgebraTools.FreeBosons.Coassociativity

import Mathlib.RingTheory.Flat.Basic

/-!
# Splitting a finite Miura operator

`FiniteMiura.coproduct` embeds the rank `L + M` algebra in the tensor product of the rank
`L` and rank `M` algebras at the same parameter `α`. Its value on a coefficient is given by
the Leibniz rule for the product of the two Miura operators (`coproduct_coeff`).

The PBW basis extends the formula on coefficients to a linear map. Joining the two sets of
bosons recovers the original free-field realization (`join_coproduct`). Joining is injective
on the tensor product of the finite algebras by freeness, so the linear map preserves every
product. Splitting into three blocks agrees in both orders by the corresponding identity
for the bosons (`coproduct_coassoc`). This proof works over a commutative ℚ-algebra, even when `α + 1` vanishes.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.FiniteMiura

open VertexAlgebraTools W1Infinity.Fock VertexSuperAlgebra
open scoped TensorProduct

variable {R : Type*} [CommRing R] [Algebra ℚ R] (α : R) (L M : ℕ)

/-- The homomorphism from `W_L ⊗ W_M` to `L + M` free bosons that puts the bosons of the two factors side by side. -/
def join : VertexAlgHom R (FiniteMiura α L ⊗[R] FiniteMiura α M)
    (FreeBosons R (L + M) (α + 1)) :=
  (bosonJoin L M (α + 1)).comp (tensorHom (inclusion α L) (inclusion α M))

/-- The homomorphism `join` is injective. -/
theorem join_injective : Function.Injective (join α L M) := by
  let := Module.Free.of_basis (bosonBasis L (α + 1))
  let := Module.Free.of_basis (basis α M)
  exact (bosonJoin_injective L M (α + 1)).comp (TensorProduct.map_injective_of_flat_flat
    (inclusion α L).toLinearMap (inclusion α M).toLinearMap Subtype.val_injective Subtype.val_injective)

/-- The element `∑ (-1)^r C(L-a, r) α^r U_a ⊗ Tʳ U_b`, `a + b + r = s`, of `W_L ⊗ W_M`: the coefficient of spin `s` in
the product of the two Miura operators. -/
def productCoeff (s : ℕ) : FiniteMiura α L ⊗[R] FiniteMiura α M :=
  ∑ a ∈ Finset.range (s + 1), ∑ r ∈ Finset.range (s - a + 1),
    ((-1 : R) ^ r * genChoose ((L : R) - (a : R)) r * α ^ r) •
      (coeff α L a ⊗ₜ[R] ((T (𝕜 := R))^[r]) (coeff α M (s - a - r)))

/-- The image of `productCoeff` in `L + M` free bosons is their Miura field `U_s`. -/
theorem join_productCoeff (s : ℕ) :
    join α L M (productCoeff α L M s) = inclusion α (L + M) (coeff α (L + M) s) := by
  rw [inclusion_coeff, FreeBosons.miuraU_coproduct_eq]
  simp only [productCoeff, map_sum, map_smul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => ?_
  congr 1
  change FreeBosons.joinLinear L M
    (inclusion α L (coeff α L a) ⊗ₜ[R]
      (inclusion α M).toLinearMap (((T (𝕜 := R))^[r]) (coeff α M (s - a - r)))) = _
  rw [(isVertexHom_of_hom (inclusion α M)).map_iter_T]
  rfl

/-- Extend the product formula linearly from ordered PBW words. -/
def splitLinearMap :
    FiniteMiura α (L + M) →ₗ[R] (FiniteMiura α L ⊗[R] FiniteMiura α M) :=
  (basis α (L + M)).constr R fun μ =>
    derivWord R (fun i => productCoeff α L M (i + 1)) (wMonList (indexEquiv (L + M) μ).val)

private theorem join_splitLinearMap (x : FiniteMiura α (L + M)) :
    join α L M (splitLinearMap α L M x) = inclusion α (L + M) x := by
  have he : (join α L M).toLinearMap.comp (splitLinearMap α L M) = (inclusion α (L + M)).toLinearMap := by
    apply (basis α (L + M)).ext
    intro μ
    rw [LinearMap.comp_apply, splitLinearMap, Module.Basis.constr_basis, basis_word,
      (isVertexHom_of_hom (join α L M)).map_derivWord, (isVertexHom_of_hom (inclusion α (L + M))).map_derivWord]
    exact congrArg (fun b => derivWord R b (wMonList (indexEquiv (L + M) μ).val))
      (funext fun i : ℕ => join_productCoeff α L M (i + 1))
  exact DFunLike.congr_fun he x

/-- The linear map `splitLinearMap` is a homomorphism of vertex algebras. -/
theorem isHom_splitLinearMap : IsVertexHom (splitLinearMap α L M) where
  map_vac := by
    apply join_injective α L M
    rw [join_splitLinearMap, VertexAlgHom.map_vac, VertexAlgHom.map_vac]
  map_prod n x y := by
    apply join_injective α L M
    rw [join_splitLinearMap, VertexAlgHom.map_prod, VertexAlgHom.map_prod,
      join_splitLinearMap, join_splitLinearMap]

/-- Split the ordered Miura operator after its first `L` factors. -/
def coproduct :
    VertexAlgHom R (FiniteMiura α (L + M)) (FiniteMiura α L ⊗[R] FiniteMiura α M) :=
  (isHom_splitLinearMap α L M).toHom

/-- The coproduct, followed by `join`, is the inclusion of `W_{L+M}` into the algebra of `L + M` free bosons. -/
theorem join_coproduct (x : FiniteMiura α (L + M)) :
    join α L M (coproduct α L M x) = inclusion α (L + M) x :=
  join_splitLinearMap α L M x

/-- The coproduct is injective in all ranks, including empty blocks. -/
theorem coproduct_injective : Function.Injective (coproduct α L M) := by
  intro x y h
  have he := congrArg (join α L M) h
  rw [join_coproduct, join_coproduct] at he
  exact Subtype.ext he

/-- The coproduct of the Miura field: `Δ(U_s) = ∑ (-1)^r C(L-a, r) α^r U_a ⊗ Tʳ U_b`, `a + b + r = s`. -/
theorem coproduct_coeff (s : ℕ) :
    coproduct α L M (coeff α (L + M) s) = productCoeff α L M s :=
  join_injective α L M ((join_coproduct α L M _).trans (join_productCoeff α L M s).symm)

/-- The coproduct is the restriction of the isomorphism between `L + M` free bosons and the tensor product of `L` and
`M` free bosons (`bosonSplit`). -/
theorem inclusion_coproduct (x : FiniteMiura α (L + M)) :
    tensorHom (inclusion α L) (inclusion α M) (coproduct α L M x) =
      bosonSplit L M (α + 1) (inclusion α (L + M) x) := by
  apply bosonJoin_injective L M (α + 1)
  rw [joinLinear_bosonSplit]
  exact join_coproduct α L M x

/-- The identity as a homomorphism from `W_A` to `W_B` for equal numbers `A = B`. -/
def castRank {A B : ℕ} (h : A = B) : VertexAlgHom R (FiniteMiura α A) (FiniteMiura α B) :=
  h ▸ VertexAlgHom.id (𝕜 := R) (FiniteMiura α A)

private theorem inclusion_castRank {A B : ℕ} (h : A = B) (x : FiniteMiura α A) :
    inclusion α B (castRank α h x) = bosonCast (α + 1) h (inclusion α A x) := by
  subst B
  rfl

variable (N : ℕ)

private theorem inclusion_left (x : FiniteMiura α (L + M) ⊗[R] FiniteMiura α N) :
    tensorHom (tensorHom (inclusion α L) (inclusion α M)) (inclusion α N)
      (tensorHom (coproduct α L M) (VertexAlgHom.id (𝕜 := R) _) x) =
    tensorHom (bosonSplit L M (α + 1)) (VertexAlgHom.id (𝕜 := R) _)
      (tensorHom (inclusion α (L + M)) (inclusion α N) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul u v => simp only [tensorHom_tmul, hom_id_apply, inclusion_coproduct]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem inclusion_right (x : FiniteMiura α L ⊗[R] FiniteMiura α (M + N)) :
    tensorHom (inclusion α L) (tensorHom (inclusion α M) (inclusion α N))
      (tensorHom (VertexAlgHom.id (𝕜 := R) _) (coproduct α M N) x) =
    tensorHom (VertexAlgHom.id (𝕜 := R) _) (bosonSplit M N (α + 1))
      (tensorHom (inclusion α L) (inclusion α (M + N)) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul u v => simp only [tensorHom_tmul, hom_id_apply, inclusion_coproduct]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem inclusion_assoc (x : (FiniteMiura α L ⊗[R] FiniteMiura α M) ⊗[R] FiniteMiura α N) :
    tensorHom (inclusion α L) (tensorHom (inclusion α M) (inclusion α N)) (tensorAssoc R _ _ _ x) =
      tensorAssoc R _ _ _ (tensorHom (tensorHom (inclusion α L) (inclusion α M)) (inclusion α N) x) :=
  TensorProduct.map_map_assoc (inclusion α L).toLinearMap (inclusion α M).toLinearMap (inclusion α N).toLinearMap x

/-- The coproduct is coassociative: the two ways to divide `L + M + N` bosons into three groups give the same
homomorphism to `W_L ⊗ W_M ⊗ W_N`. -/
theorem coproduct_coassoc :
    (tensorAssoc R _ _ _).comp ((tensorHom (coproduct α L M)
      (VertexAlgHom.id (𝕜 := R) (FiniteMiura α N))).comp (coproduct α (L + M) N)) =
    (tensorHom (VertexAlgHom.id (𝕜 := R) (FiniteMiura α L)) (coproduct α M N)).comp
      ((coproduct α L (M + N)).comp (castRank α (Nat.add_assoc L M N))) := by
  let := Module.Free.of_basis (bosonBasis L (α + 1))
  let := Module.Free.of_basis (bosonBasis M (α + 1))
  let := Module.Free.of_basis (basis α M)
  let := Module.Free.of_basis (basis α N)
  have hi : Function.Injective (tensorHom (inclusion α L) (tensorHom (inclusion α M) (inclusion α N))) :=
    TensorProduct.map_injective_of_flat_flat (inclusion α L).toLinearMap
      (tensorHom (inclusion α M) (inclusion α N)).toLinearMap Subtype.val_injective
      (TensorProduct.map_injective_of_flat_flat (inclusion α M).toLinearMap (inclusion α N).toLinearMap
        Subtype.val_injective Subtype.val_injective)
  refine VertexAlgHom.ext fun x => hi ?_
  change tensorHom (inclusion α L) (tensorHom (inclusion α M) (inclusion α N))
    (tensorAssoc R _ _ _ (tensorHom (coproduct α L M) (VertexAlgHom.id (𝕜 := R) _)
      (coproduct α (L + M) N x))) =
    tensorHom (inclusion α L) (tensorHom (inclusion α M) (inclusion α N))
      (tensorHom (VertexAlgHom.id (𝕜 := R) _) (coproduct α M N)
        (coproduct α L (M + N) (castRank α (Nat.add_assoc L M N) x)))
  rw [inclusion_assoc, inclusion_left, inclusion_right, inclusion_coproduct, inclusion_coproduct, inclusion_castRank]
  exact congrArg (fun f => f (inclusion α (L + M + N) x)) (bosonSplit_coassoc (α + 1) L M N)

end W1Infinity.FiniteMiura
