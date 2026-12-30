module

public import VertexAlgebraTools.Constructions.TensorProducts
public import VertexAlgebraTools.Constructions.SuperTensorInclusions

/-!
# Tensor products of homomorphisms of vertex superalgebras

The tensor product `f ⊗ g : V ⊗ W → V' ⊗ W'` of two homomorphisms of vertex superalgebras is a homomorphism
(`superTensorHom`). For even vertex algebras this is `tensorHom`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra
open scoped TensorProduct

section Hom

variable {R V W V' W' : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]
  [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W] [AddCommGroup V'] [Module R V'] [VertexSuperAlgebra R V']
  [AddCommGroup W'] [Module R W'] [VertexSuperAlgebra R W']

/-- The tensor product of two homomorphisms of vertex superalgebras. -/
def superTensorHom (f : VertexAlgHom R V V') (g : VertexAlgHom R W W') : VertexAlgHom R (V ⊗[R] W) (V' ⊗[R] W') where
  toLinearMap := TensorProduct.map f.toLinearMap g.toLinearMap
  map_proj' p x := by
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      change TensorProduct.map f.toLinearMap g.toLinearMap (tensorProj p (a ⊗ₜ b)) =
        tensorProj p (f.toLinearMap a ⊗ₜ[R] g.toLinearMap b)
      have hf : ∀ q a, f.toLinearMap (proj (𝕜 := R) q a) = proj (𝕜 := R) q (f.toLinearMap a) := f.map_proj'
      have hg : ∀ q a, g.toLinearMap (proj (𝕜 := R) q a) = proj (𝕜 := R) q (g.toLinearMap a) := g.map_proj'
      cases p <;> simp only [tensorProj_even_tmul, tensorProj_odd_tmul, map_add, TensorProduct.map_tmul, hf, hg]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  map_vac' := by
    change f.toLinearMap (vac (𝕜 := R)) ⊗ₜ[R] g.toLinearMap (vac (𝕜 := R)) = _
    rw [f.map_vac', g.map_vac']; rfl
  map_T' x := by
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      change TensorProduct.map f.toLinearMap g.toLinearMap (tensorT (a ⊗ₜ b)) =
        tensorT (f.toLinearMap a ⊗ₜ[R] g.toLinearMap b)
      rw [tensorT_tmul, tensorT_tmul, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul, f.map_T', g.map_T']
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  map_prod' n x y := by
    have hf : ∀ q a, f.toLinearMap (proj (𝕜 := R) q a) = proj (𝕜 := R) q (f.toLinearMap a) := f.map_proj'
    have hg : ∀ q a, g.toLinearMap (proj (𝕜 := R) q a) = proj (𝕜 := R) q (g.toLinearMap a) := g.map_proj'
    induction x using TensorProduct.inductionOn with
    | add x x' hx hx' => rw [map_add, LinearMap.add_apply, map_add, hx, hx', map_add, map_add, LinearMap.add_apply]
    | tmul a b =>
      induction y using TensorProduct.inductionOn with
      | add y y' hy hy' => rw [map_add, map_add, hy, hy', map_add, map_add]
      | tmul c d =>
        have key : ∀ r, TensorProduct.map f.toLinearMap g.toLinearMap (tensorProdTerm n r a b c d) =
            tensorProdTerm n r (f.toLinearMap a) (g.toLinearMap b) (f.toLinearMap c) (g.toLinearMap d) := fun r => by
          have h1 : g.toLinearMap (prod (𝕜 := R) (n - 1 - r) (proj (𝕜 := R) Parity.even b - proj (𝕜 :=
              R) Parity.odd b) d) =
              prod (𝕜 := R) (n - 1 - r) (proj (𝕜 := R) Parity.even (g.toLinearMap b) -
                proj (𝕜 := R) Parity.odd (g.toLinearMap b)) (g.toLinearMap d) := by
            rw [g.map_prod', map_sub, hg, hg]
          rw [tensorProdTerm, tensorProdTerm, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul, h1,
            f.map_prod', f.map_prod', g.map_prod', hf, hf]
        obtain ⟨A₁, B₁, hA₁, hB₁⟩ := tensorProdPure_exists_bounds (𝕜 := R) n a b c d
        change TensorProduct.map f.toLinearMap g.toLinearMap (tensorProd n (a ⊗ₜ b) (c ⊗ₜ d)) =
          tensorProd n (f.toLinearMap a ⊗ₜ g.toLinearMap b) (f.toLinearMap c ⊗ₜ g.toLinearMap d)
        rw [tensorProd_tmul, tensorProd_tmul, tensorProdPure_eq_sum_Icc n a b c d hA₁ hB₁,
          tensorProdPure_eq_sum_Icc n _ _ _ _ (fun r hr => by rw [← key, hA₁ r hr, map_zero])
            (fun r hr => by rw [← key, hB₁ r hr, map_zero]), map_sum]
        exact Finset.sum_congr rfl fun r _ => key r

/-- The value of `f ⊗ g` on `a ⊗ b`. -/
@[simp] theorem superTensorHom_tmul (f : VertexAlgHom R V V') (g : VertexAlgHom R W W') (a : V) (b : W) :
    superTensorHom f g (a ⊗ₜ b) = f a ⊗ₜ g b := rfl

end Hom

end VertexAlgebraTools
