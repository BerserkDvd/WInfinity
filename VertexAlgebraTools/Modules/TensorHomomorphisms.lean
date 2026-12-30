module

public import VertexAlgebraTools.Modules.TensorProducts
public import VertexAlgebraTools.Modules.Submodules

import Mathlib.Tactic.Ring

/-!
# Homomorphisms between tensor products of modules

Let `V` and `W` be vertex algebras over a commutative ring that contains `ℚ`.

* `VertexModule.isHom_tensorMap`: let `f : M → M'` be a homomorphism of modules over `V`, and `g : N → N'` a
  homomorphism of modules over `W`. Then `f ⊗ g : M ⊗ N → M' ⊗ N'` is a homomorphism of modules over `V ⊗ W`.

* `VertexModule.comm_tensor_act`: the map `m ⊗ x ↦ x ⊗ m` from `M ⊗ N` to `N ⊗ M` commutes with the action of `V ⊗ W`
  and `W ⊗ V`.

*Proof.* On pure tensors the action of `V ⊗ W` is `(a ⊗ b)₍ₙ₎(m ⊗ x) = ∑ᵢ a₍ᵢ₎m ⊗ b₍ₙ₋ᵢ₋₁₎x`, a finite sum, and `f`
and `g` commute with the modes.
-/

@[expose] public section

namespace VertexAlgebraTools.VertexModule

open TensorAux
open scoped TensorProduct

variable {R V W M M' N N' : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]
  [AddCommGroup W] [Module R W] [VertexAlgebra R W] [AddCommGroup M] [Module R M] [VertexModule R V M]
  [AddCommGroup M'] [Module R M'] [VertexModule R V M'] [AddCommGroup N] [Module R N] [VertexModule R W N]
  [AddCommGroup N'] [Module R N'] [VertexModule R W N'] {f : M →ₗ[R] M'} {g : N →ₗ[R] N'}

/-- **The tensor product of two homomorphisms.** Let `f : M → M'` be a homomorphism of modules over `V`, and
`g : N → N'` a homomorphism of modules over `W`. Then `f ⊗ g` is a homomorphism of modules over `V ⊗ W`. -/
theorem isHom_tensorMap (hf : IsHom R V f) (hg : IsHom R W g) :
    letI : VertexModule R (V ⊗[R] W) (M ⊗[R] N) := tensor
    letI : VertexModule R (V ⊗[R] W) (M' ⊗[R] N') := tensor
    IsHom R (V ⊗[R] W) (TensorProduct.map f g) := by
  intro n u v
  change TensorProduct.map f g (tensorAct R V W M N n u v) = tensorAct R V W M' N' n u (TensorProduct.map f g v)
  induction u using TensorProduct.inductionOn with
  | add u u' hu hu' => simp only [map_add, LinearMap.add_apply, hu, hu']
  | tmul a b =>
    induction v using TensorProduct.inductionOn with
    | add v v' hv hv' => simp only [map_add, hv, hv']
    | tmul m x =>
      rw [TensorProduct.map_tmul]
      refine (map_finsum (TensorProduct.map f g) (tensorAct_support n a b (m ⊗ₜ[R] x))).trans (finsum_congr fun i => ?_)
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul, hf, hg]
      rfl

/-- **Exchange of the factors.** Let `u ∈ V ⊗ W` and `z ∈ M ⊗ N`, and let `c` denote the maps that exchange the
factors of a tensor product. Then `c(u₍ₙ₎z) = c(u)₍ₙ₎c(z)`. -/
theorem comm_tensor_act (n : ℤ) (u : V ⊗[R] W) (z : M ⊗[R] N) :
    TensorProduct.comm R M N ((tensor : VertexModule R (V ⊗[R] W) (M ⊗[R] N)).act n u z) =
      (tensor : VertexModule R (W ⊗[R] V) (N ⊗[R] M)).act n (TensorProduct.comm R V W u)
        (TensorProduct.comm R M N z) := by
  change TensorProduct.comm R M N (tensorAct R V W M N n u z) =
    tensorAct R W V N M n (TensorProduct.comm R V W u) (TensorProduct.comm R M N z)
  induction u using TensorProduct.inductionOn with
  | add u u' hu hu' => simp only [map_add, LinearMap.add_apply, hu, hu']
  | tmul a b =>
    induction z using TensorProduct.inductionOn with
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | tmul m x =>
      rw [TensorProduct.comm_tmul, TensorProduct.comm_tmul]
      refine (map_finsum (TensorProduct.comm R M N) (tensorAct_support n a b (m ⊗ₜ[R] x))).trans ?_
      refine Eq.trans ?_ (ModeFamily.finsum_tmul (fun i => act (R := R) i b x) (fun i => act (R := R) i a m) n).symm
      refine finsum_congr fun i => ?_
      have e : n - i - 1 = n - 1 - i := by ring
      rw [TensorProduct.map_tmul, TensorProduct.comm_tmul, e]

end VertexAlgebraTools.VertexModule
