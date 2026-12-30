module

public import VertexAlgebraTools.BRST.RelativeCohomology
public import VertexAlgebraTools.Constructions.StableSubspaces

import Mathlib.Tactic.Module

/-!
# BRST cohomology with coefficients in a stable subspace

Let `W` be the vertex superalgebra of a BRST complex, with ghosts and with matter currents `K_a` (`MatterCurrents`). Let
`N ⊆ W` be a subspace that is stable under all modes of the ghosts and of the matter currents. Then `N` is stable under
the BRST operator `Q`, and one can take the cohomology of `N` instead of that of `W`. For example, let `W = A ⊗ ghosts`,
and let `A` contain a module `M` of a smaller vertex superalgebra, such as a Weyl module. For `N = M ⊗ ghosts` this is
the BRST cohomology with coefficients in the module `M`.

* `stab N` is the space of the vectors `u` such that all modes `u₍ₙ₎` preserve `N`. It contains the vacuum, the
  derivatives and the products of its homogeneous elements (`vac_mem_stab`, `T_mem_stab`, `prod_mem_stab`). If `N`
  contains the even and the odd parts of its elements (`IsSuperSubspace`), then `stab N` is a vertex subalgebra
  (`stabSubalgebra`). These statements are in `VertexAlgebraTools.Constructions.StableSubspaces`.
* If `stab N` contains the ghosts and the matter currents, then it contains the total currents and the BRST vector
  (`MatterCurrents.tot_mem_stab`, `MatterCurrents.q_mem_stab`).
* `MatterCurrents.coeffH N J n` is **the cohomology with coefficients in `N`** relative to the set `J` of zero modes, in
  the ghost number `n`: the cocycles that belong to `N` (`coeffCocycles`), modulo the vectors `Qy`, where `y ∈ N`
  belongs to the complex relative to `J` and has the ghost number `n - 1` (`coeffCoboundaries`). `coeffClass` maps a
  cocycle to its class. `coeffToH` is the natural map to the cohomology `H J n` of the whole complex
  (`BRST.RelativeCohomology`). For `N = W` the two spaces are the same (`coeffHTopEquiv`).

`coeffH` is defined for every `N`. If `N` is stable under `Q` and the energy of the ghosts is diagonalizable with the
eigenvalues `0, 1, 2, …` (`GhostFields.Positive`), the coboundaries are cocycles (`coeffCoboundaries_le_coeffCocycles`).
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra
open Module.End (eigenspace mem_eigenspace_iff)

variable {I 𝕜 W : Type*} [Fintype I] [DecidableEq I]

/-! ### The operators of the BRST complex -/

section Operators

variable [CommRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup W] [Module 𝕜 W] [VertexSuperAlgebra 𝕜 W] {g : SuperLie I 𝕜}
  {F : GhostFields g W} {N : Submodule 𝕜 W} (hb : ∀ a, F.b a ∈ stab N) (hc : ∀ a, F.c a ∈ stab N)
include hb hc

/-- If the modes of the ghosts preserve `N`, then so do the modes of the bilinears `b_j₍₋₁₎c^i`. -/
theorem GhostFields.E_mem_stab (j i : I) : F.E j i ∈ stab N := prod_mem_stab (F.b_par j) (F.c_par i) (hb j) (hc i) _

/-- If the modes of the ghosts preserve `N`, then so do the modes of the ghost currents. -/
theorem GhostFields.J_mem_stab (a : I) : F.J a ∈ stab N :=
  Submodule.smul_mem _ _ (sum_mem fun i _ => sum_mem fun j _ => Submodule.smul_mem _ _ (E_mem_stab hb hc j i))

/-- If the modes of the ghosts preserve `N`, then so does the operator of the ghost number. -/
theorem GhostFields.num_mem {x : W} (hx : x ∈ N) : F.num x ∈ N :=
  neg_mem ((sum_mem fun a _ => E_mem_stab hb hc a a : F.numState ∈ stab N) 0 x hx)

variable {M : MatterCurrents F} (hK : ∀ a, M.K a ∈ stab N)
include hK

/-- If the modes of the ghosts and of the matter currents preserve `N`, then so do the modes of the total currents. -/
theorem MatterCurrents.tot_mem_stab (a : I) : M.tot a ∈ stab N := add_mem (hK a) (F.J_mem_stab hb hc a)

/-- **If the modes of the ghosts and of the matter currents preserve `N`, then so do the modes of the BRST vector.** In
particular the BRST operator preserves `N`. -/
theorem MatterCurrents.q_mem_stab : M.q ∈ stab N :=
  Submodule.smul_mem _ _ (sum_mem fun a _ => prod_mem_stab (F.c_par a) (q := g.par a)
    (by rw [map_add, M.par, M.tot_par]) (hc a) (add_mem (hK a) (M.tot_mem_stab hb hc hK a)) _)

end Operators

/-! ### The cohomology -/

namespace MatterCurrents

section Ring

variable [CommRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup W] [Module 𝕜 W] [VertexSuperAlgebra 𝕜 W] {g : SuperLie I 𝕜}
  {F : GhostFields g W} (M : MatterCurrents F) (N : Submodule 𝕜 W) (J : Set I)

/-- The cocycles of the ghost number `n` that belong to `N`. -/
def coeffCocycles (n : ℤ) : Submodule 𝕜 W := N ⊓ M.cocycles J n

/-- The coboundaries of the ghost number `n` with coefficients in `N`: the vectors `Qy`, where `y ∈ N` is in the complex
relative to `J` and has the ghost number `n - 1`. -/
def coeffCoboundaries (n : ℤ) : Submodule 𝕜 W :=
  (N ⊓ ((M.Rel J).carrier ⊓ eigenspace F.num ((n - 1 : ℤ) : 𝕜))).map M.Q

variable {N J}

/-- The cocycles with coefficients in `N`. -/
theorem mem_coeffCocycles {n : ℤ} {x : W} : x ∈ M.coeffCocycles N J n ↔ x ∈ N ∧ x ∈ M.cocycles J n := Iff.rfl

/-- The coboundaries with coefficients in `N`. -/
theorem mem_coeffCoboundaries {n : ℤ} {x : W} : x ∈ M.coeffCoboundaries N J n ↔
    ∃ y ∈ N, y ∈ (M.Rel J).carrier ∧ F.num y = ((n - 1 : ℤ) : 𝕜) • y ∧ M.Q y = x := by
  simp only [coeffCoboundaries, Submodule.mem_map, Submodule.mem_inf, mem_eigenspace_iff, and_assoc]

variable (N J)

/-- The coboundaries with coefficients in `N` are coboundaries of the whole complex. -/
theorem coeffCoboundaries_le (n : ℤ) : M.coeffCoboundaries N J n ≤ M.coboundaries J n :=
  Submodule.map_mono inf_le_right

/-- **The BRST cohomology with coefficients in `N`**, relative to `J`, in the ghost number `n`. -/
def coeffH (n : ℤ) : Type _ := M.coeffCocycles N J n ⧸ (M.coeffCoboundaries N J n).comap (M.coeffCocycles N J n).subtype

/-- The cohomology with coefficients is an additive group. -/
instance (n : ℤ) : AddCommGroup (M.coeffH N J n) := inferInstanceAs
  (AddCommGroup (M.coeffCocycles N J n ⧸ (M.coeffCoboundaries N J n).comap (M.coeffCocycles N J n).subtype))

/-- The cohomology with coefficients is a vector space. -/
instance (n : ℤ) : Module 𝕜 (M.coeffH N J n) := inferInstanceAs
  (Module 𝕜 (M.coeffCocycles N J n ⧸ (M.coeffCoboundaries N J n).comap (M.coeffCocycles N J n).subtype))

/-- The linear map that maps a cocycle in `N` to its class. -/
def coeffClass (n : ℤ) : M.coeffCocycles N J n →ₗ[𝕜] M.coeffH N J n :=
  ((M.coeffCoboundaries N J n).comap (M.coeffCocycles N J n).subtype).mkQ

/-- Every class has a representative. -/
theorem coeffClass_surjective (n : ℤ) : Function.Surjective (M.coeffClass N J n) := Submodule.mkQ_surjective _

/-- **The natural map from the cohomology with coefficients** in a subspace `N` of the complex to the cohomology of the
whole complex. It maps the class of a cocycle in `N` to its class. -/
def coeffToH (n : ℤ) : M.coeffH N J n →ₗ[𝕜] M.H J n :=
  Submodule.mapQ ((M.coeffCoboundaries N J n).comap (M.coeffCocycles N J n).subtype)
    ((M.coboundaries J n).comap (M.cocycles J n).subtype) (Submodule.inclusion inf_le_right) fun _ hx =>
      M.coeffCoboundaries_le N J n hx

/-- In ghost number zero the class of a cocycle in `N` is mapped to its class in the cohomology of the whole complex. -/
theorem coeffToH_coeffClass (x : M.coeffCocycles N J 0) :
    M.coeffToH N J 0 (M.coeffClass N J 0 x) = M.cohomologyClass J ⟨x.1, x.2.2⟩ := rfl

variable {N J}

/-- The class of a cocycle is zero if and only if the cocycle is a coboundary with coefficients in `N`. -/
theorem coeffClass_eq_zero {n : ℤ} {x : M.coeffCocycles N J n} :
    M.coeffClass N J n x = 0 ↔ x.1 ∈ M.coeffCoboundaries N J n := Submodule.Quotient.mk_eq_zero _

/-- The classes of two cocycles agree if and only if the difference of the cocycles is a coboundary with coefficients in
`N`. -/
theorem coeffClass_eq_iff {n : ℤ} {x y : M.coeffCocycles N J n} :
    M.coeffClass N J n x = M.coeffClass N J n y ↔ x.1 - y.1 ∈ M.coeffCoboundaries N J n := by
  rw [← sub_eq_zero, ← map_sub, coeffClass_eq_zero]; rfl

/-- **For `N = W` the cohomology with coefficients is the cohomology of the whole complex.** -/
def coeffHTopEquiv (J : Set I) (n : ℤ) : M.coeffH ⊤ J n ≃ₗ[𝕜] M.H J n :=
  Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ (top_inf_eq (M.cocycles J n))) <| by
    refine Submodule.ext fun x => ⟨?_, fun hx => ⟨⟨x.1, trivial, x.2⟩, ?_, rfl⟩⟩
    · rintro ⟨y, hy, rfl⟩
      exact M.coeffCoboundaries_le ⊤ J n hy
    · obtain ⟨y, h1, h2, h3⟩ := M.mem_coboundaries.mp hx
      exact M.mem_coeffCoboundaries.mpr ⟨y, trivial, h1, h2, h3⟩

/-- The cohomology with coefficients vanishes if every cocycle is a coboundary. -/
theorem subsingleton_coeffH {n : ℤ} (h : M.coeffCocycles N J n ≤ M.coeffCoboundaries N J n) :
    Subsingleton (M.coeffH N J n) :=
  Submodule.Quotient.subsingleton_iff.mpr (eq_top_iff.mpr fun x _ => h x.2)

end Ring

section Field

variable [Field 𝕜] [Algebra ℚ 𝕜] [AddCommGroup W] [Module 𝕜 W] [VertexSuperAlgebra 𝕜 W] {g : SuperLie I 𝕜}
  {F : GhostFields g W} (M : MatterCurrents F) (hF : F.Positive) {N : Submodule 𝕜 W} {J : Set I}

include hF

/-- If `Q` preserves `N` and `GhostFields.Positive` holds, the coboundaries with coefficients in `N` are cocycles. -/
theorem coeffCoboundaries_le_coeffCocycles (hQ : ∀ x ∈ N, M.Q x ∈ N) (n : ℤ) :
    M.coeffCoboundaries N J n ≤ M.coeffCocycles N J n := fun x hx => by
  refine ⟨?_, M.coboundaries_le_cocycles hF n (M.coeffCoboundaries_le N J n hx)⟩
  obtain ⟨y, hy, -, -, rfl⟩ := M.mem_coeffCoboundaries.mp hx
  exact hQ y hy

end Field

end MatterCurrents

end VertexAlgebraTools
