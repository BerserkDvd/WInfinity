module

public import W1Infinity.BRST.Cohomology.ComplexIsomorphisms

/-!
# Isomorphisms between two modules over a BRST complex

Let `W` be the vertex superalgebra of a BRST complex with the ghosts `b_a`, `c^a` and the matter currents `K_a`, and let
`C` and `C'` be two modules over this complex (`ComplexModule`). A linear map `T` from the space of `C` to the space of
`C'` does not have to commute with all elements of `W`. This file shows that the cohomologies of `C` and `C'` are
isomorphic if `T` is a bijection from the complex in `C` to the complex in `C'` that commutes with the operators of the
ghost number and with the modes of the ghosts and of the matter currents. In the application the other elements of the
matter algebra act on the two modules in different ways, see `GaugeShift`.

* `ComplexModule.IsModuleIso C C' T`: **the assumptions.** The map `T` maps the complex in `C` bijectively to the
  complex in `C'`, it commutes with the operators of the ghost number, and it commutes with the modes of the ghosts and
  of the matter currents.
* `ComplexModule.IsModuleIso.equivH`: **then `[x] ↦ [T(x)]` is an isomorphism from the cohomology of `C` to the
  cohomology of `C'`**, in every ghost number and relative to every set `J` of zero modes.
* `ComplexModule.IsModuleIso.equivH_act`: suppose that `T(u₍ₙ₎x) = ∑_k (u_k)₍ₙ₋ₖ₎T(x)` for a cocycle `u` and cocycles
  `u_k` of the ghost number zero. Then the isomorphism has the same property for the classes `[u]` and `[u_k]`.

This is the statement of `ComplexIsomorphisms` for two modules, and the proof is the same: the total currents and the
BRST vector are sums of products of the ghosts and of the matter currents, so `T` also commutes with their modes, and it
maps cocycles to cocycles and coboundaries to coboundaries.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Cohomology.ComplexModule

open W1Infinity.VOA VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

variable {I 𝕜 W X X' : Type*} [Fintype I] [DecidableEq I] [CommRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup W] [Module 𝕜 W]
  [VertexSuperAlgebra 𝕜 W] {g : SuperLie I 𝕜} {F : GhostFields g W} {M : MatterCurrents F} [AddCommGroup X]
  [Module 𝕜 X] [AddCommGroup X'] [Module 𝕜 X']

/-- **Isomorphisms of two modules over a BRST complex.** The linear map `T` maps the complex `C.carrier` bijectively to
the complex `C'.carrier`. On the complex it commutes with the operators of the ghost number, with the modes of the
ghosts and with the modes of the matter currents. It is not assumed that it commutes with the modes of other elements.
-/
structure IsModuleIso (C : ComplexModule M X) (C' : ComplexModule M X') (T : X →ₗ[𝕜] X') : Prop where
  /-- The modes of the ghosts `b`. -/
  b : ∀ a, Intertwines C.mod C'.mod C.carrier T (F.b a) (F.b a)
  /-- The modes of the ghosts `c`. -/
  c : ∀ a, Intertwines C.mod C'.mod C.carrier T (F.c a) (F.c a)
  /-- The modes of the matter currents. -/
  K : ∀ a, Intertwines C.mod C'.mod C.carrier T (M.K a) (M.K a)
  /-- The operator of the ghost number preserves the complex. -/
  num_mem : ∀ x ∈ C.carrier, C.num x ∈ C.carrier
  /-- The map commutes with the operators of the ghost number. -/
  num : ∀ x ∈ C.carrier, T (C.num x) = C'.num (T x)
  /-- The image of the complex is contained in the second complex. -/
  mem : ∀ x ∈ C.carrier, T x ∈ C'.carrier
  /-- The map is injective on the complex. -/
  inj : ∀ x ∈ C.carrier, T x = 0 → x = 0
  /-- The image of the complex is the second complex. -/
  surj : ∀ y ∈ C'.carrier, ∃ x ∈ C.carrier, T x = y

namespace IsModuleIso

variable {C : ComplexModule M X} {C' : ComplexModule M X'} {T : X →ₗ[𝕜] X'}

section Ghosts

variable (hb : ∀ a, Intertwines C.mod C'.mod C.carrier T (F.b a) (F.b a))
  (hc : ∀ a, Intertwines C.mod C'.mod C.carrier T (F.c a) (F.c a))
include hb hc

/-- If a map commutes with the modes of the ghosts, then it commutes with the modes of the bilinears `b_j₍₋₁₎c^i`. -/
private theorem intertwines_E (j i : I) : Intertwines C.mod C'.mod C.carrier T (F.E j i) (F.E j i) :=
  (hb j).prod (hc i) (F.b_par j) (F.c_par i) (F.b_par j) (F.c_par i) (fun n => C.act_mem n _)
    (fun n => C.act_mem n _) (-1)

/-- If a map commutes with the modes of the ghosts, then it commutes with the modes of the vector `∑ b_a₍₋₁₎c^a`, whose
zero mode counts the ghosts. -/
theorem intertwines_numState : Intertwines C.mod C'.mod C.carrier T F.numState F.numState :=
  Intertwines.sum _ fun a => intertwines_E hb hc a a

end Ghosts

variable (h : IsModuleIso C C' T)
include h

/-- The map commutes with the modes of the total currents. -/
private theorem tot (a : I) : Intertwines C.mod C'.mod C.carrier T (M.tot a) (M.tot a) :=
  (h.K a).add ((Intertwines.sum _ fun i => Intertwines.sum _ fun j => (intertwines_E h.b h.c j i).smul _).smul _)

/-- The map commutes with the BRST operators. -/
theorem map_Q {x : X} (hx : x ∈ C.carrier) : T (C.Q x) = C'.Q (T x) :=
  ((Intertwines.sum _ fun a => (h.c a).prod ((h.K a).add (h.tot a)) (F.c_par a) (q := g.par a)
    (by rw [map_add, M.par, M.tot_par]) (F.c_par a) (by rw [map_add, M.par, M.tot_par]) (fun n => C.act_mem n _)
    (fun n => C.act_mem n _) (-1)).smul _ : Intertwines C.mod C'.mod C.carrier T M.q M.q) 0 x hx

variable {J : Set I} {n : ℤ}

/-- An element `x` of the complex is zero if and only if `T(x)` is zero. -/
private theorem eq_zero_iff {x : X} (hx : x ∈ C.carrier) {y : X'} (hy : T x = y) : x = 0 ↔ y = 0 :=
  ⟨fun e => by rw [← hy, e, map_zero], fun e => h.inj x hx (hy.trans e)⟩

/-- An element `x` of the complex belongs to the complex relative to `J` if and only if `T(x)` does. -/
private theorem mem_Rel_iff {x : X} (hx : x ∈ C.carrier) : x ∈ C.Rel J ↔ T x ∈ C'.Rel J := by
  rw [mem_Rel, mem_Rel, and_iff_right hx, and_iff_right (h.mem x hx)]
  exact forall₂_congr fun a _ => and_congr (h.eq_zero_iff (C.act_mem 0 _ x hx) (h.b a 0 x hx))
    (h.eq_zero_iff (C.act_mem 0 _ x hx) (h.tot a 0 x hx))

/-- An element `x` of the complex has the ghost number `m` if and only if `T(x)` has the ghost number `m`. -/
private theorem num_iff {x : X} (hx : x ∈ C.carrier) (m : 𝕜) : C.num x = m • x ↔ C'.num (T x) = m • T x := by
  rw [← sub_eq_zero, h.eq_zero_iff (sub_mem (h.num_mem x hx) (C.carrier.smul_mem m hx))
    (y := C'.num (T x) - m • T x) (by rw [map_sub, h.num x hx, map_smul]), sub_eq_zero]

/-- **An element `x` of the complex is a cocycle if and only if `T(x)` is a cocycle.** -/
theorem mem_cocycles_iff {x : X} (hx : x ∈ C.carrier) : x ∈ C.cocycles J n ↔ T x ∈ C'.cocycles J n := by
  rw [mem_cocycles, mem_cocycles, h.mem_Rel_iff hx, h.num_iff hx]
  exact and_congr_right fun _ => and_congr_right fun _ => h.eq_zero_iff (C.act_mem 0 _ x hx) (h.map_Q hx)

/-- **An element `x` of the complex is a coboundary if and only if `T(x)` is a coboundary.** -/
theorem mem_coboundaries_iff {x : X} (hx : x ∈ C.carrier) : x ∈ C.coboundaries J n ↔ T x ∈ C'.coboundaries J n := by
  rw [mem_coboundaries, mem_coboundaries]
  constructor
  · rintro ⟨y, hy, hn, rfl⟩
    have hy' := (C.mem_Rel.mp hy).1
    exact ⟨T y, (h.mem_Rel_iff hy').mp hy, (h.num_iff hy' _).mp hn, (h.map_Q hy').symm⟩
  · rintro ⟨y', h1, h2, h3⟩
    obtain ⟨y, hy, rfl⟩ := h.surj _ (C'.mem_Rel.mp h1).1
    refine ⟨y, (h.mem_Rel_iff hy).mpr h1, (h.num_iff hy _).mpr h2, sub_eq_zero.mp
      (h.inj _ (sub_mem (C.Q_mem hy) hx) ?_)⟩
    rw [map_sub, sub_eq_zero, h.map_Q hy, h3]

omit h in
/-- The cocycles belong to the complex. -/
private theorem mem_of_mem_cocycles {C : ComplexModule M X} {x : X} (hx : x ∈ C.cocycles J n) : x ∈ C.carrier :=
  (C.mem_Rel.mp (C.mem_cocycles.mp hx).1).1

/-- The map `T` maps cocycles to cocycles. -/
theorem map_mem_cocycles {x : X} (hx : x ∈ C.cocycles J n) : T x ∈ C'.cocycles J n :=
  (h.mem_cocycles_iff (mem_of_mem_cocycles hx)).mp hx

variable (J n)

/-- **The isomorphism of the cohomologies.** Let `T` be an isomorphism between two modules over a BRST complex in the
sense of `IsModuleIso`. Then `[x] ↦ [T(x)]` is an isomorphism of the cohomologies, in every ghost number and relative to
every set `J` of zero modes. -/
def equivH : C.H J n ≃ₗ[𝕜] C'.H J n :=
  subquotientEquiv T (fun _ hx => h.map_mem_cocycles hx)
    (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := h.surj y (mem_of_mem_cocycles hy)
      exact ⟨x, (h.mem_cocycles_iff hx).mpr hy, rfl⟩)
    (by exact fun x hx => h.mem_coboundaries_iff (mem_of_mem_cocycles hx))

/-- The class of a cocycle `x` is mapped to the class of `T(x)`. -/
theorem equivH_cls (x : C.cocycles J n) : h.equivH J n (C.cls J n x) = C'.cls J n ⟨T x.1, h.map_mem_cocycles x.2⟩ :=
  rfl

/-- **The actions of the cohomology algebra.** Let `u` and `u_0, …, u_{A-1}` be cocycles of the ghost number zero with
`T(u₍ₘ₎x) = ∑_{k < A} (u_k)₍ₘ₋ₖ₎T(x)` for all `x` in the complex and all `m`. Then the isomorphism `e` of the
cohomologies has the property `e([u]₍ₘ₎c) = ∑_{k < A} [u_k]₍ₘ₋ₖ₎e(c)`. -/
theorem equivH_act {u : (M.cocycleSubalgebra J).carrier} {v : ℕ → (M.cocycleSubalgebra J).carrier} {A : ℕ}
    (hu : ∀ (m : ℤ), ∀ x ∈ C.carrier, T (C.mod.act m u.1 x) = ∑ k ∈ Finset.range A, C'.mod.act (m - k) (v k).1 (T x))
    (m : ℤ) (c : C.H J n) : h.equivH J n ((C.moduleH J n).act m (M.cohomologyClass J u) c) =
      ∑ k ∈ Finset.range A, (C'.moduleH J n).act (m - k) (M.cohomologyClass J (v k)) (h.equivH J n c) := by
  obtain ⟨x, rfl⟩ := C.cls_surjective J n c
  let y : ℕ → C'.cocycles J n := fun k =>
    ⟨C'.mod.act (m - k) (v k).1 (T x.1), C'.act_mem_cocycles (v k).2 (h.map_mem_cocycles x.2) _⟩
  refine Eq.trans ?_ (map_sum (C'.cls J n) y _)
  refine congrArg (C'.cls J n) (Subtype.ext ((hu m x.1 (mem_of_mem_cocycles x.2)).trans ?_))
  exact (map_sum (C'.cocycles J n).subtype y _).symm

end IsModuleIso

end W1Infinity.BRST.Cohomology.ComplexModule
