module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import VertexAlgebraTools.Basic.EvenAlgebras

import Mathlib.Tactic.Module

/-!
# The vectors whose modes preserve a subspace

Let `N` be a subspace of a vertex superalgebra `W`. The vectors `u` of `W` such that all modes `u₍ₙ₎`, `n ∈ ℤ`, map `N`
to itself form a subspace `stab N`.

* It contains the vacuum (`vac_mem_stab`), and with `u` also the derivative of `u` (`T_mem_stab`).
* It is closed under all products of even or odd vectors (`prod_mem_stab`).
* If `N` contains the even and the odd part of each of its elements (`IsSuperSubspace`), then so does `stab N`, and it
  is a vertex subalgebra (`stabSubalgebra`).

*Proof of the closure.* By the Borcherds identity the modes of `u₍ₖ₎v` are sums of products of modes of `u` and `v`, and
the sums are finite on every vector.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

section Stab

variable {𝕜 W : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup W] [Module 𝕜 W] [VertexSuperAlgebra 𝕜 W]

/-- **The stabilizer of a subspace** `N`: the vectors `u` such that all modes `u₍ₙ₎` preserve `N`. -/
def stab (N : Submodule 𝕜 W) : Submodule 𝕜 W where
  carrier := {u | ∀ (n : ℤ), ∀ x ∈ N, prod (𝕜 := 𝕜) n u x ∈ N}
  zero_mem' n x _ := by rw [map_zero]; exact zero_mem _
  add_mem' hu hv n x hx := by rw [map_add]; exact add_mem (hu n x hx) (hv n x hx)
  smul_mem' c u hu n x hx := by rw [map_smul]; exact N.smul_mem c (hu n x hx)

/-- The subspace `N` contains the even and the odd parts of its elements. -/
def IsSuperSubspace (N : Submodule 𝕜 W) : Prop := ∀ (q : Parity), ∀ v ∈ N, proj (𝕜 := 𝕜) q v ∈ N

variable {N : Submodule 𝕜 W}

/-- The whole space contains the even and the odd parts of its elements. -/
theorem isSuperSubspace_top : IsSuperSubspace (⊤ : Submodule 𝕜 W) := fun _ _ _ => Submodule.mem_top

/-- The space of the multiples of the vacuum contains the even and the odd parts of its elements. -/
theorem isSuperSubspace_vac : IsSuperSubspace (Submodule.span 𝕜 {vac (𝕜 := 𝕜) (V := W)}) := fun q x hx => by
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
theorem IsSuperSubspace.stab (hN : IsSuperSubspace N) : IsSuperSubspace (stab N) := fun p u hu n x hx => by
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
def stabSubalgebra (hN : IsSuperSubspace N) : VertexSubalgebra 𝕜 W where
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

end VertexAlgebraTools
