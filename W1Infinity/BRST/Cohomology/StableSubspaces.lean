module

public import W1Infinity.BRST.Cohomology.Relative
public import W1Infinity.VertexAlgebra.Basic

import Mathlib.Tactic.Module

/-!
# BRST cohomology with coefficients in a stable subspace

Let `W` be the vertex superalgebra of a BRST complex, with ghosts and with matter currents `K_a` (`MatterCurrents`). Let
`N ⊆ W` be a subspace that is stable under all modes of the ghosts and of the matter currents. Then `N` is stable under
the BRST operator `Q`, and one can take the cohomology of `N` instead of that of `W`. In the applications `W` is a
tensor product `A ⊗ ghosts`, the vertex superalgebra `A` contains a module `M` of a smaller vertex superalgebra, for
example a Weyl module, and `N = M ⊗ ghosts`. So this is the BRST cohomology with coefficients in the module `M`.

* `stab N` is the space of the vectors `u` such that all modes `u₍ₙ₎` preserve `N`. It contains the vacuum, the
  derivatives and the products of its homogeneous elements (`vac_mem_stab`, `T_mem_stab`, `prod_mem_stab`). If `N`
  contains the even and the odd parts of its elements (`IsGradedSubspace`), then `stab N` is a vertex subalgebra
  (`stabSubalgebra`).
* If `stab N` contains the ghosts and the matter currents, then it contains the total currents and the BRST vector
  (`MatterCurrents.tot_mem_stab`, `MatterCurrents.q_mem_stab`).
* `MatterCurrents.coeffH N J n` is **the cohomology with coefficients in `N`** relative to the set `J` of zero modes, in
  the ghost number `n`: the cocycles that belong to `N` (`coeffCocycles`), modulo the vectors `Qy`, where `y ∈ N`
  belongs to the complex relative to `J` and has the ghost number `n - 1` (`coeffCoboundaries`). `coeffClass` maps a
  cocycle to its class. `coeffToH` is the natural map to the cohomology `H J n` of the whole complex (`Relative`). For
  `N = W` the two spaces are the same (`coeffHTopEquiv`).

`coeffH` is defined for every `N`. If `N` is stable under `Q` and the energy of the ghosts is diagonalizable with the
eigenvalues `0, 1, 2, …` (`GhostFields.Positive`), the coboundaries are cocycles (`coeffCoboundaries_le_coeffCocycles`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Cohomology

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra
open Module.End (eigenspace mem_eigenspace_iff)

/-! ### The vectors whose modes preserve a subspace -/

section Stab

variable {𝕜 W : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup W] [Module 𝕜 W] [VertexSuperAlgebra 𝕜 W]

/-- **The stabilizer of a subspace** `N`: the vectors `u` such that all modes `u₍ₙ₎` preserve `N`. -/
def stab (N : Submodule 𝕜 W) : Submodule 𝕜 W where
  carrier := {u | ∀ (n : ℤ), ∀ x ∈ N, prod (𝕜 := 𝕜) n u x ∈ N}
  zero_mem' n x _ := by rw [map_zero]; exact zero_mem _
  add_mem' hu hv n x hx := by rw [map_add]; exact add_mem (hu n x hx) (hv n x hx)
  smul_mem' c u hu n x hx := by rw [map_smul]; exact N.smul_mem c (hu n x hx)

/-- The subspace `N` contains the even and the odd parts of its elements. -/
def IsGradedSubspace (N : Submodule 𝕜 W) : Prop := ∀ (q : Parity), ∀ v ∈ N, proj (𝕜 := 𝕜) q v ∈ N

variable {N : Submodule 𝕜 W}

/-- The whole space contains the even and the odd parts of its elements. -/
theorem isGradedSubspace_top : IsGradedSubspace (⊤ : Submodule 𝕜 W) := fun _ _ _ => Submodule.mem_top

/-- The space of the multiples of the vacuum contains the even and the odd parts of its elements. -/
theorem isGradedSubspace_vac : IsGradedSubspace (Submodule.span 𝕜 {vac (𝕜 := 𝕜) (V := W)}) := fun q x hx => by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [map_smul]
  refine Submodule.smul_mem _ c ?_
  cases q
  · rw [proj_vac]; exact Submodule.mem_span_singleton_self _
  · rw [proj_odd_vac]; exact zero_mem _

/-- The elements of the stabilizer. -/
theorem mem_stab {u : W} : u ∈ stab N ↔ ∀ (n : ℤ), ∀ x ∈ N, prod (𝕜 := 𝕜) n u x ∈ N := Iff.rfl

/-- The modes of the vacuum preserve every subspace. -/
theorem vac_mem_stab : vac (𝕜 := 𝕜) ∈ stab N := fun n x hx => by
  by_cases hn : n = -1
  · rw [hn, vac_neg_one]; exact hx
  · rw [vac_prod_ne n x hn]; exact zero_mem _

/-- If the modes of `u` preserve `N`, then so do the modes of the derivative `∂u`. -/
theorem T_mem_stab {u : W} (hu : u ∈ stab N) : T (𝕜 := 𝕜) u ∈ stab N := fun n x hx => by
  rw [prod_T_left]; exact N.smul_mem _ (hu _ x hx)

/-- If the modes of two homogeneous vectors `u` and `v` preserve `N`, then so do the modes of their products `u₍ₖ₎v`. -/
theorem prod_mem_stab {p q : Parity} {u v : W} (hu : proj (𝕜 := 𝕜) p u = u) (hv : proj (𝕜 := 𝕜) q v = v)
    (h : u ∈ stab N) (h' : v ∈ stab N) (k : ℤ) : prod (𝕜 := 𝕜) k u v ∈ stab N := fun n x hx => by
  rw [borcherds_iterate (𝕜 := 𝕜) x k n hu hv]
  exact finiteSum_mem _ fun j => N.smul_mem _ (sub_mem (h _ _ (h' _ _ hx)) (N.smul_mem _ (h' _ _ (h _ _ hx))))

/-- If `N` contains the even and the odd parts of its elements, then so does its stabilizer. -/
theorem IsGradedSubspace.stab (hN : IsGradedSubspace N) : IsGradedSubspace (stab N) := fun p u hu n x hx => by
  -- for homogeneous `x` the vector `(u_p)₍ₙ₎x` is the even or the odd part of `u₍ₙ₎x`
  have h : ∀ q, prod (𝕜 := 𝕜) n (proj (𝕜 := 𝕜) p u) (proj (𝕜 := 𝕜) q x) =
      proj (𝕜 := 𝕜) (p + q) (prod (𝕜 := 𝕜) n u (proj (𝕜 := 𝕜) q x)) := fun q => by
    conv_rhs => rw [← proj_add (𝕜 := 𝕜) u, map_add, LinearMap.add_apply, map_add]
    cases p with
    | even => rw [proj_prod, proj_eq_zero_of_homog (by cases q <;> decide) (proj_prod n Parity.odd q u x), add_zero]
    | odd => rw [proj_prod, proj_eq_zero_of_homog (by cases q <;> decide) (proj_prod n Parity.even q u x), zero_add]
  rw [← proj_add (𝕜 := 𝕜) x, map_add, h, h]
  exact add_mem (hN _ _ (hu n _ (hN _ x hx))) (hN _ _ (hu n _ (hN _ x hx)))

/-- **The stabilizer is a vertex subalgebra**, if `N` contains the even and the odd parts of its elements. It is the
largest vertex subalgebra whose modes preserve `N`. -/
def stabSubalgebra (hN : IsGradedSubspace N) : VertexSubalgebra 𝕜 W where
  carrier := stab N
  proj_mem' p _ hu := hN.stab p _ hu
  vac_mem' := vac_mem_stab
  T_mem' := T_mem_stab
  prod_mem' k u v hu hv := by
    rw [← proj_add (𝕜 := 𝕜) u, ← proj_add (𝕜 := 𝕜) v]
    simp only [map_add, LinearMap.add_apply]
    have h : ∀ p q, prod (𝕜 := 𝕜) k (proj (𝕜 := 𝕜) p u) (proj (𝕜 := 𝕜) q v) ∈ stab N := fun p q =>
      prod_mem_stab (proj_self p u) (proj_self q v) (hN.stab p u hu) (hN.stab q v hv) k
    exact add_mem (add_mem (h _ _) (h _ _)) (add_mem (h _ _) (h _ _))

end Stab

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

end W1Infinity.BRST.Cohomology
