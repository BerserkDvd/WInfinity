module

public import VertexAlgebraTools.Constructions.SuperTensorProducts
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Images, intersections and tensor products of vertex subalgebras

A vertex subalgebra of a vertex superalgebra over a commutative `ℚ`-algebra (`VertexSubalgebra`,
`VertexAlgebraTools.Basic.Homomorphisms`) is a submodule that contains the vacuum and is closed under the translation
`T`, under the projections to the even and to the odd part, and under all products `a₍ₙ₎b`, `n ∈ ℤ`. This file contains
four constructions of vertex subalgebras.

* `VertexSubalgebra.top V`: the whole algebra `V`.
* `VertexSubalgebra.map f S`: the image of a vertex subalgebra `S` under a homomorphism `f` of vertex superalgebras.
* `VertexSubalgebra.iInf S`: the intersection of a family `S i` of vertex subalgebras, for an arbitrary index set.
* `VertexSubalgebra.tensorEven S₁ S₂`: the span of the tensors `u ⊗ v` with `u ∈ S₁` and `v ∈ S₂` in the tensor product
  `V ⊗ W`, for vertex subalgebras `S₁` of `V` and `S₂` of `W`. Here `V` and `W` are purely even.

The span in the last construction is closed under products, because `(u ⊗ v)₍ₙ₎(u' ⊗ v')` is a finite sum of the tensors
`(u₍ᵣ₎u') ⊗ (v₍ₙ₋₁₋ᵣ₎v')`, `r ∈ ℤ`. For odd fields these terms have signs. This case is not treated here.

The span is a submodule of `V ⊗ W`. No statement is made about the map from the tensor product of the modules `S₁` and
`S₂` to it, for example that it is injective.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open scoped TensorProduct

section SubalgebraAndTensor

variable {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜]

/-- The whole vertex superalgebra `V`, regarded as a vertex subalgebra of itself. -/
def VertexSubalgebra.top (V : Type*) [AddCommGroup V] [Module 𝕜 V] [VertexSuperAlgebra 𝕜 V] :
    VertexSubalgebra 𝕜 V where
  carrier := ⊤
  proj_mem' _ _ _ := trivial
  vac_mem' := trivial
  T_mem' _ := trivial
  prod_mem' _ _ _ _ _ := trivial

/-- The image `f(S)` of a vertex subalgebra `S` of `V` under a homomorphism `f : V → W` of vertex superalgebras, as a
vertex subalgebra of `W`. -/
def VertexSubalgebra.map {V W : Type*} [AddCommGroup V] [Module 𝕜 V] [VertexSuperAlgebra 𝕜 V]
    [AddCommGroup W] [Module 𝕜 W] [VertexSuperAlgebra 𝕜 W]
    (f : VertexAlgHom 𝕜 V W) (S : VertexSubalgebra 𝕜 V) : VertexSubalgebra 𝕜 W where
  carrier := S.carrier.map f.toLinearMap
  proj_mem' p _ ha := by
    rcases Submodule.mem_map.mp ha with ⟨x, hx, rfl⟩
    exact Submodule.mem_map.mpr ⟨VertexSuperAlgebra.proj (𝕜 := 𝕜) p x, S.proj_mem' p hx,
      f.map_proj p x⟩
  vac_mem' := Submodule.mem_map.mpr ⟨VertexSuperAlgebra.vac (𝕜 := 𝕜), S.vac_mem', f.map_vac⟩
  T_mem' ha := by
    rcases Submodule.mem_map.mp ha with ⟨x, hx, rfl⟩
    exact Submodule.mem_map.mpr ⟨VertexSuperAlgebra.T (𝕜 := 𝕜) x, S.T_mem' hx, f.map_T x⟩
  prod_mem' n _ _ ha hb := by
    rcases Submodule.mem_map.mp ha with ⟨x, hx, rfl⟩
    rcases Submodule.mem_map.mp hb with ⟨y, hy, rfl⟩
    exact Submodule.mem_map.mpr ⟨VertexSuperAlgebra.prod (𝕜 := 𝕜) n x y, S.prod_mem' n hx hy,
      f.map_prod n x y⟩

/-- The intersection of a family `S i` of vertex subalgebras of a vertex superalgebra `V`. The index set can be
arbitrary. -/
def VertexSubalgebra.iInf {ι V : Type*} [AddCommGroup V] [Module 𝕜 V] [VertexSuperAlgebra 𝕜 V]
    (S : ι → VertexSubalgebra 𝕜 V) : VertexSubalgebra 𝕜 V where
  carrier := ⨅ i, (S i).carrier
  proj_mem' p _ ha := by
    simp only [Submodule.mem_iInf] at ha ⊢
    exact fun i => (S i).proj_mem' p (ha i)
  vac_mem' := by
    simp only [Submodule.mem_iInf]
    exact fun i => (S i).vac_mem'
  T_mem' ha := by
    simp only [Submodule.mem_iInf] at ha ⊢
    exact fun i => (S i).T_mem' (ha i)
  prod_mem' n _ _ ha hb := by
    simp only [Submodule.mem_iInf] at ha hb ⊢
    exact fun i => (S i).prod_mem' n (ha i) (hb i)

/-- The span of the tensors `u ⊗ v` with `u ∈ S₁` and `v ∈ S₂`, as a vertex subalgebra of `V ⊗ W`. Here `S₁` and `S₂`
are vertex subalgebras of two vertex algebras `V` and `W` without odd part. -/
def VertexSubalgebra.tensorEven {V W : Type*} [AddCommGroup V] [Module 𝕜 V] [VertexAlgebra 𝕜 V]
    [AddCommGroup W] [Module 𝕜 W] [VertexAlgebra 𝕜 W]
    (S₁ : VertexSubalgebra 𝕜 V) (S₂ : VertexSubalgebra 𝕜 W) :
    VertexSubalgebra 𝕜 (V ⊗[𝕜] W) where
  carrier := Submodule.span 𝕜 { x : V ⊗[𝕜] W | ∃ u ∈ S₁.carrier, ∃ v ∈ S₂.carrier, x = u ⊗ₜ[𝕜] v }
  proj_mem' p a ha := by
    let : VertexSuperAlgebra 𝕜 (V ⊗[𝕜] W) := instVertexSuperAlgebraTensor
    induction ha using Submodule.span_induction with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
    | mem x hx =>
      rcases hx with ⟨u, hu, v, hv, rfl⟩
      cases p with
      | even =>
        change tensorProj Parity.even (u ⊗ₜ[𝕜] v) ∈ _
        rw [tensorProj_even_tmul, VertexAlgebra.proj_even_eq, VertexAlgebra.proj_even_eq,
          VertexAlgebra.odd_eq_zero, TensorProduct.zero_tmul, add_zero]
        exact Submodule.subset_span ⟨u, hu, v, hv, rfl⟩
      | odd =>
        change tensorProj Parity.odd (u ⊗ₜ[𝕜] v) ∈ _
        rw [tensorProj_odd_tmul, VertexAlgebra.odd_eq_zero, VertexAlgebra.odd_eq_zero,
          TensorProduct.tmul_zero, TensorProduct.zero_tmul, add_zero]
        exact Submodule.zero_mem _
  vac_mem' := by
    exact Submodule.subset_span ⟨VertexSuperAlgebra.vac (𝕜 := 𝕜), S₁.vac_mem',
      VertexSuperAlgebra.vac (𝕜 := 𝕜), S₂.vac_mem', rfl⟩
  T_mem' ha := by
    let : VertexSuperAlgebra 𝕜 (V ⊗[𝕜] W) := instVertexSuperAlgebraTensor
    induction ha using Submodule.span_induction with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
    | mem x hx =>
      rcases hx with ⟨u, hu, v, hv, rfl⟩
      change tensorT (u ⊗ₜ[𝕜] v) ∈ _
      rw [tensorT_tmul]
      exact Submodule.add_mem _
        (Submodule.subset_span ⟨VertexSuperAlgebra.T (𝕜 := 𝕜) u, S₁.T_mem' hu, v, hv, rfl⟩)
        (Submodule.subset_span ⟨u, hu, VertexSuperAlgebra.T (𝕜 := 𝕜) v, S₂.T_mem' hv, rfl⟩)
  prod_mem' n a b ha hb := by
    let : VertexSuperAlgebra 𝕜 (V ⊗[𝕜] W) := instVertexSuperAlgebraTensor
    induction ha using Submodule.span_induction with
    | zero => rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c hx
    | mem x hx =>
      rcases hx with ⟨u, hu, v, hv, rfl⟩
      induction hb using Submodule.span_induction with
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
      | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ c hy
      | mem y hy =>
        rcases hy with ⟨u', hu', v', hv', rfl⟩
        change tensorProd (𝕜 := 𝕜) n (u ⊗ₜ[𝕜] v) (u' ⊗ₜ[𝕜] v') ∈ _
        rw [tensorProd_tmul]
        obtain ⟨A, B, hA, hB⟩ := tensorProdPure_exists_bounds (𝕜 := 𝕜) n u v u' v'
        rw [tensorProdPure_eq_sum_Icc n u v u' v' hA hB]
        refine Submodule.sum_mem _ fun r _ => ?_
        rw [tensorProdTerm_homog n r (VertexAlgebra.proj_even_eq v) (VertexAlgebra.proj_even_eq u'),
          Parity.koszulSign_even_left, one_smul]
        exact Submodule.subset_span
          ⟨VertexSuperAlgebra.prod (𝕜 := 𝕜) r u u', S₁.prod_mem' r hu hu',
           VertexSuperAlgebra.prod (𝕜 := 𝕜) (n - 1 - r) v v', S₂.prod_mem' (n - 1 - r) hv hv', rfl⟩

end SubalgebraAndTensor

end VertexAlgebraTools
