module

public import VertexAlgebraTools.BRST.ModuleStructure
public import VertexAlgebraTools.BRST.ModuleCohomology

/-!
# Isomorphisms from a complex of modules to a complex in a vertex superalgebra

Let `W` and `W'` be the vertex superalgebras of two BRST complexes for the same Lie superalgebra, with the ghosts `b_a`,
`c^a` and the matter currents `K_a`. There does not have to be a homomorphism between `W` and `W'`. The cohomology of a
module `X` over `W` is defined in `ModuleCohomology`. The cohomology of a subspace `N'` of `W'`, on which the elements
of `W'` act by their products, is the cohomology with coefficients `coeffH` of `BRST.SubspaceCohomology`. This file
compares the two cohomologies, if there is an isomorphism `T` from the complex in `X` to `N'`.

* `Intertwines S S' N T u u'`: **the map `T` transforms the modes of `u ∈ W` into the modes of `u' ∈ W'`** on a subspace
  `N`, that is `T(u₍ₙ₎x) = u'₍ₙ₎T(x)` for all `x ∈ N` and all `n`. The pairs `(u, u')` with this property are closed
  under linear combinations and under the products `u₍ₖ₎v` of homogeneous elements (`Intertwines.prod`), if the modes
  preserve `N`.
* `ComplexModule.IsIso C M' N' T`: **the assumptions on an isomorphism of complexes.** The linear map `T : X → W'` maps
  the complex in `X` bijectively to `N'`, it commutes with the operators of the ghost number, and it transforms the
  modes of the ghosts and of the matter currents into each other. Then the same is true for the total currents and for
  the BRST vector (`IsIso.tot`, `IsIso.q`). The last statement holds for maps to every module over `W'`
  (`ComplexModule.intertwines_tot`, `ComplexModule.intertwines_q`).
* `ComplexModule.IsIso.coeffHEquiv`: **then `[x] ↦ [T(x)]` is an isomorphism of the cohomologies**, in every ghost
  number and relative to every set `J` of zero modes.
* `ComplexModule.IsIso.coeffHEquiv_act`: **the compatibility with the actions.** Let `W₀` be the vertex superalgebra of
  a third BRST complex with a homomorphism `φ : W₀ → W'` whose image preserves `N'`. Then the cohomology algebra of `W₀`
  acts on the cohomology with coefficients in `N'`. If `T` transforms the modes of a cocycle `u` of `W` into those of
  `φ(v)` for a cocycle `v` of `W₀`, then the isomorphism transforms the action of the class `[u]` into the action of
  `[v]`.

*Proof.* The formula for the modes of a product `u₍ₖ₎v` contains only products of the modes of `u` and `v`, and it is
the same for all modules. This gives the first statement. The total currents and the BRST vector are sums of products of
the ghosts and the matter currents. The cocycles and the coboundaries are defined by these operators, so `T` maps
cocycles bijectively to cocycles and coboundaries bijectively to coboundaries.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

/-! ### Maps that transform modes into modes -/

section Intertwines

variable {R V V' M M' : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]
  [AddCommGroup V'] [Module R V'] [VertexSuperAlgebra R V'] [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M']

/-- **The map `T` transforms the modes of `u` into the modes of `u'`** on the subspace `N`: `T(u₍ₙ₎x) = u'₍ₙ₎T(x)` for
all `x ∈ N` and all integers `n`. Here `S` and `S'` are modules over two vertex superalgebras, `u` belongs to the first
and `u'` to the second one. -/
def Intertwines (S : VertexSuperModule R V M) (S' : VertexSuperModule R V' M') (N : Submodule R M) (T : M →ₗ[R] M')
    (u : V) (u' : V') : Prop := ∀ (n : ℤ), ∀ x ∈ N, T (S.act n u x) = S'.act n u' (T x)

variable {S : VertexSuperModule R V M} {S' : VertexSuperModule R V' M'} {N : Submodule R M} {T : M →ₗ[R] M'}

/-- The pairs `(u, u')` are closed under sums. -/
theorem Intertwines.add {u v : V} {u' v' : V'} (hu : Intertwines S S' N T u u') (hv : Intertwines S S' N T v v') :
    Intertwines S S' N T (u + v) (u' + v') := fun n x hx => by
  rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hu n x hx, hv n x hx]

/-- The pairs `(u, u')` are closed under multiples. -/
theorem Intertwines.smul {u : V} {u' : V'} (hu : Intertwines S S' N T u u') (c : R) :
    Intertwines S S' N T (c • u) (c • u') := fun n x hx => by
  rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hu n x hx]

/-- The pairs `(u, u')` are closed under finite sums. -/
theorem Intertwines.sum {ι : Type*} (s : Finset ι) {u : ι → V} {u' : ι → V'}
    (h : ∀ i, Intertwines S S' N T (u i) (u' i)) : Intertwines S S' N T (∑ i ∈ s, u i) (∑ i ∈ s, u' i) :=
  fun n x hx => by
  simp only [map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => h i n x hx

/-- **The pairs `(u, u')` are closed under products.** Let `u`, `u'` have the parity `p` and `v`, `v'` the parity `q`,
and let the modes of `u` and `v` preserve `N`. If `T` transforms the modes of `u` into those of `u'` and the modes of
`v` into those of `v'`, then it transforms the modes of `u₍ₖ₎v` into those of `u'₍ₖ₎v'`. -/
theorem Intertwines.prod {p q : Parity} {u v : V} {u' v' : V'} (hu : Intertwines S S' N T u u')
    (hv : Intertwines S S' N T v v') (hp : proj (𝕜 := R) p u = u) (hq : proj (𝕜 := R) q v = v)
    (hp' : proj (𝕜 := R) p u' = u') (hq' : proj (𝕜 := R) q v' = v') (hNu : ∀ (n : ℤ), ∀ x ∈ N, S.act n u x ∈ N)
    (hNv : ∀ (n : ℤ), ∀ x ∈ N, S.act n v x ∈ N) (k : ℤ) :
    Intertwines S S' N T (VertexSuperAlgebra.prod (𝕜 := R) k u v) (VertexSuperAlgebra.prod (𝕜 := R) k u' v') :=
  fun n x hx => by
  obtain ⟨N₁, h₁⟩ := S.truncation_nat v x n
  obtain ⟨N₂, h₂⟩ := S.truncation u x
  rw [S.iterate_formula hp hq, S'.iterate_formula hp' hq', map_finiteSum T ⟨N₁ + N₂, fun j hj => ?_⟩]
  · refine finiteSum_congr fun j => ?_
    rw [map_smul, map_sub, map_smul, hu _ _ (hNv _ x hx), hv _ x hx, hv _ _ (hNu _ x hx), hu _ x hx]
  · rw [h₁ j (by omega), h₂ j (by omega), map_zero, map_zero, smul_zero, sub_zero, smul_zero]

end Intertwines

/-! ### Subquotients -/

/-- **Isomorphisms of subquotients.** Let `T : X → X'` be a linear map that maps a subspace `Z` onto a subspace `Z'`,
and let `B` and `B'` be subspaces such that an element `x` of `Z` belongs to `B` if and only if `T(x)` belongs to `B'`.
Then `[x] ↦ [T(x)]` is an isomorphism from `Z/(Z ∩ B)` to `Z'/(Z' ∩ B')`. -/
def subquotientEquiv {R X X' : Type*} [Ring R] [AddCommGroup X] [Module R X] [AddCommGroup X'] [Module R X']
    (T : X →ₗ[R] X') {Z B : Submodule R X} {Z' B' : Submodule R X'} (hZ : ∀ x ∈ Z, T x ∈ Z')
    (hT : ∀ y ∈ Z', ∃ x ∈ Z, T x = y) (hB : ∀ x ∈ Z, x ∈ B ↔ T x ∈ B') :
    (Z ⧸ B.comap Z.subtype) ≃ₗ[R] (Z' ⧸ B'.comap Z'.subtype) :=
  LinearEquiv.ofBijective (Submodule.mapQ (B.comap Z.subtype) (B'.comap Z'.subtype) (T.restrict hZ)
      fun x hx => (hB x.1 x.2).mp hx) <| by
    constructor
    · refine (injective_iff_map_eq_zero _).mpr fun c hc => ?_
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ c
      exact (Submodule.Quotient.mk_eq_zero _).mpr
        ((hB x.1 x.2).mpr ((Submodule.Quotient.mk_eq_zero (B'.comap Z'.subtype)).mp hc))
    · intro c
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ c
      obtain ⟨x, hx, hxy⟩ := hT y.1 y.2
      exact ⟨Submodule.mkQ _ ⟨x, hx⟩, congrArg (Submodule.mkQ _) (Subtype.ext hxy)⟩

/-! ### Isomorphisms of complexes -/

namespace ComplexModule

variable {I 𝕜 W W' X : Type*} [Fintype I] [DecidableEq I] [CommRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup W] [Module 𝕜 W]
  [VertexSuperAlgebra 𝕜 W] [AddCommGroup W'] [Module 𝕜 W'] [VertexSuperAlgebra 𝕜 W'] {g : SuperLie I 𝕜}
  {F : GhostFields g W} {F' : GhostFields g W'} {M : MatterCurrents F} [AddCommGroup X] [Module 𝕜 X]

section Ghosts

variable {X' : Type*} [AddCommGroup X'] [Module 𝕜 X'] {C : ComplexModule M X} {S' : VertexSuperModule 𝕜 W' X'}
  {M' : MatterCurrents F'} {T : X →ₗ[𝕜] X'} (hb : ∀ a, Intertwines C.mod S' C.carrier T (F.b a) (F'.b a))
  (hc : ∀ a, Intertwines C.mod S' C.carrier T (F.c a) (F'.c a))
include hb hc

/-- If a map transforms the modes of the ghosts into each other, then the same is true for the bilinears `b_j₍₋₁₎c^i`.
-/
private theorem intertwines_E (j i : I) : Intertwines C.mod S' C.carrier T (F.E j i) (F'.E j i) :=
  (hb j).prod (hc i) (F.b_par j) (F.c_par i) (F'.b_par j) (F'.c_par i) (fun n => C.act_mem n _)
    (fun n => C.act_mem n _) (-1)

/-- If a map transforms the modes of the ghosts into each other, then the same is true for the vector `∑ b_a₍₋₁₎c^a`,
whose zero mode counts the ghosts. -/
theorem intertwines_numState : Intertwines C.mod S' C.carrier T F.numState F'.numState :=
  Intertwines.sum _ fun a => intertwines_E hb hc a a

variable (hK : ∀ a, Intertwines C.mod S' C.carrier T (M.K a) (M'.K a))
include hK

/-- If a map transforms the modes of the ghosts and of the matter currents into each other, then the same is true for
the total currents. -/
theorem intertwines_tot (a : I) : Intertwines C.mod S' C.carrier T (M.tot a) (M'.tot a) :=
  (hK a).add ((Intertwines.sum _ fun i => Intertwines.sum _ fun j => (intertwines_E hb hc j i).smul _).smul _)

/-- **If a map transforms the modes of the ghosts and of the matter currents into each other, then the same is true for
the BRST vector.** -/
theorem intertwines_q : Intertwines C.mod S' C.carrier T M.q M'.q :=
  (Intertwines.sum _ fun a => (hc a).prod ((hK a).add (intertwines_tot hb hc hK a)) (F.c_par a) (q := g.par a)
    (by rw [map_add, M.par, M.tot_par]) (F'.c_par a) (by rw [map_add, M'.par, M'.tot_par]) (fun n => C.act_mem n _)
    (fun n => C.act_mem n _) (-1)).smul _

end Ghosts

/-- **Isomorphisms of complexes.** Let `C` be a module over a BRST complex, and let `N'` be a subspace of the vertex
superalgebra `W'` of a second BRST complex for the same Lie superalgebra. The linear map `T` maps the complex
`C.carrier` bijectively to `N'`. On the complex it commutes with the operators of the ghost number, and it transforms
the modes of the ghosts and of the matter currents into each other. -/
structure IsIso (C : ComplexModule M X) (M' : MatterCurrents F') (N' : Submodule 𝕜 W') (T : X →ₗ[𝕜] W') : Prop where
  /-- The modes of the ghosts `b`. -/
  b : ∀ a, Intertwines C.mod (.adjoint 𝕜 W') C.carrier T (F.b a) (F'.b a)
  /-- The modes of the ghosts `c`. -/
  c : ∀ a, Intertwines C.mod (.adjoint 𝕜 W') C.carrier T (F.c a) (F'.c a)
  /-- The modes of the matter currents. -/
  K : ∀ a, Intertwines C.mod (.adjoint 𝕜 W') C.carrier T (M.K a) (M'.K a)
  /-- The operator of the ghost number preserves the complex. -/
  num_mem : ∀ x ∈ C.carrier, C.num x ∈ C.carrier
  /-- The map commutes with the operators of the ghost number. -/
  num : ∀ x ∈ C.carrier, T (C.num x) = F'.num (T x)
  /-- The image of the complex is contained in `N'`. -/
  mem : ∀ x ∈ C.carrier, T x ∈ N'
  /-- The map is injective on the complex. -/
  inj : ∀ x ∈ C.carrier, T x = 0 → x = 0
  /-- The image of the complex is `N'`. -/
  surj : ∀ y ∈ N', ∃ x ∈ C.carrier, T x = y

namespace IsIso

variable {C : ComplexModule M X} {M' : MatterCurrents F'} {N' : Submodule 𝕜 W'} {T : X →ₗ[𝕜] W'} (h : IsIso C M' N' T)
include h

/-- The map transforms the modes of the total currents into each other. -/
theorem tot (a : I) : Intertwines C.mod (.adjoint 𝕜 W') C.carrier T (M.tot a) (M'.tot a) :=
  intertwines_tot h.b h.c h.K a

/-- **The map transforms the modes of the BRST vector into each other.** -/
theorem q : Intertwines C.mod (.adjoint 𝕜 W') C.carrier T M.q M'.q := intertwines_q h.b h.c h.K

/-- The map commutes with the BRST operators. -/
theorem map_Q {x : X} (hx : x ∈ C.carrier) : T (C.Q x) = M'.Q (T x) := h.q 0 x hx

variable {J : Set I} {n : ℤ}

/-- An element `x` of the complex is zero if and only if `T(x)` is zero. -/
private theorem eq_zero_iff {x : X} (hx : x ∈ C.carrier) {y : W'} (hy : T x = y) : x = 0 ↔ y = 0 :=
  ⟨fun e => by rw [← hy, e, map_zero], fun e => h.inj x hx (hy.trans e)⟩

/-- An element `x` of the complex belongs to the complex relative to `J` if and only if `T(x)` does. -/
private theorem mem_Rel_iff {x : X} (hx : x ∈ C.carrier) : x ∈ C.Rel J ↔ T x ∈ (M'.Rel J).carrier := by
  rw [mem_Rel, and_iff_right hx, M'.mem_Rel]
  exact forall₂_congr fun a _ => and_congr (h.eq_zero_iff (C.act_mem 0 _ x hx) (h.b a 0 x hx))
    (h.eq_zero_iff (C.act_mem 0 _ x hx) (h.tot a 0 x hx))

/-- An element `x` of the complex has the ghost number `m` if and only if `T(x)` has the ghost number `m`. -/
private theorem num_iff {x : X} (hx : x ∈ C.carrier) (m : 𝕜) : C.num x = m • x ↔ F'.num (T x) = m • T x := by
  rw [← sub_eq_zero, h.eq_zero_iff (sub_mem (h.num_mem x hx) (C.carrier.smul_mem m hx))
    (y := F'.num (T x) - m • T x) (by rw [map_sub, h.num x hx, map_smul]), sub_eq_zero]

/-- **An element `x` of the complex is a cocycle if and only if `T(x)` is a cocycle.** -/
theorem mem_cocycles_iff {x : X} (hx : x ∈ C.carrier) : x ∈ C.cocycles J n ↔ T x ∈ M'.coeffCocycles N' J n := by
  rw [mem_cocycles, M'.mem_coeffCocycles, and_iff_right (h.mem x hx), M'.mem_cocycles, h.mem_Rel_iff hx, h.num_iff hx]
  exact and_congr_right fun _ => and_congr_right fun _ => h.eq_zero_iff (C.act_mem 0 _ x hx) (h.map_Q hx)

/-- **An element `x` of the complex is a coboundary if and only if `T(x)` is a coboundary** with coefficients in `N'`.
-/
theorem mem_coboundaries_iff {x : X} (hx : x ∈ C.carrier) :
    x ∈ C.coboundaries J n ↔ T x ∈ M'.coeffCoboundaries N' J n := by
  rw [mem_coboundaries, M'.mem_coeffCoboundaries]
  constructor
  · rintro ⟨y, hy, hn, rfl⟩
    have hy' := (C.mem_Rel.mp hy).1
    exact ⟨T y, h.mem y hy', (h.mem_Rel_iff hy').mp hy, (h.num_iff hy' _).mp hn, (h.map_Q hy').symm⟩
  · rintro ⟨_, hy', h1, h2, h3⟩
    obtain ⟨y, hy, rfl⟩ := h.surj _ hy'
    refine ⟨y, (h.mem_Rel_iff hy).mpr h1, (h.num_iff hy _).mpr h2, sub_eq_zero.mp
      (h.inj _ (sub_mem (C.Q_mem hy) hx) ?_)⟩
    rw [map_sub, sub_eq_zero, h.map_Q hy, h3]

omit h in
/-- The cocycles belong to the complex. -/
private theorem mem_of_mem_cocycles {x : X} (hx : x ∈ C.cocycles J n) : x ∈ C.carrier :=
  (C.mem_Rel.mp (C.mem_cocycles.mp hx).1).1

/-- The map `T` maps cocycles to cocycles with coefficients in `N'`. -/
theorem map_mem_coeffCocycles {x : X} (hx : x ∈ C.cocycles J n) : T x ∈ M'.coeffCocycles N' J n :=
  (h.mem_cocycles_iff (mem_of_mem_cocycles hx)).mp hx

variable (J n)

/-- **The isomorphism of the cohomologies.** Let `T` be an isomorphism from a module over a BRST complex to a subspace
`N'` of the vertex superalgebra of a second BRST complex, on which the elements of this algebra act by their products.
Then `[x] ↦ [T(x)]` is an isomorphism from the cohomology of the module to the cohomology with coefficients in `N'`, in
every ghost number and relative to every set `J` of zero modes. -/
def coeffHEquiv : C.H J n ≃ₗ[𝕜] M'.coeffH N' J n :=
  subquotientEquiv T (fun _ hx => h.map_mem_coeffCocycles hx)
    (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := h.surj y hy.1
      exact ⟨x, (h.mem_cocycles_iff hx).mpr hy, rfl⟩)
    (by exact fun x hx => h.mem_coboundaries_iff (mem_of_mem_cocycles hx))

/-- The class of a cocycle `x` is mapped to the class of `T(x)`. -/
theorem coeffHEquiv_cls (x : C.cocycles J n) :
    h.coeffHEquiv J n (C.cls J n x) = M'.coeffClass N' J n ⟨T x.1, h.map_mem_coeffCocycles x.2⟩ := rfl

/-- **The isomorphism is compatible with the actions of the cohomology algebras.** Let the cohomology algebra of a third
BRST complex act on the cohomology with coefficients in `N'` through a homomorphism `φ` of BRST complexes
(`MatterCurrents.coeffModule`). Let `u` and `v` be cocycles of the ghost number zero such that `T` transforms the modes
of `u` into the modes of `φ(v)`. Then the isomorphism transforms the modes of the class `[u]` into those of the class
`[v]`. -/
theorem coeffHEquiv_act {W₀ : Type*} [AddCommGroup W₀] [Module 𝕜 W₀] [VertexSuperAlgebra 𝕜 W₀] {F₀ : GhostFields g W₀}
    {M₀ : MatterCurrents F₀} {φ : VertexAlgHom 𝕜 W₀ W'} (hφ : MatterCurrents.IsComplexHom φ M₀ M')
    (hN : ∀ u, φ u ∈ stab N') {u : (M.cocycleSubalgebra J).carrier} {v : (M₀.cocycleSubalgebra J).carrier}
    (hu : Intertwines C.mod (.adjoint 𝕜 W') C.carrier T u.1 (φ v.1)) (m : ℤ) (x : C.H J n) :
    h.coeffHEquiv J n ((C.moduleH J n).act m (M.cohomologyClass J u) x) =
      (M'.coeffModule J n hφ hN).act m (M₀.cohomologyClass J v) (h.coeffHEquiv J n x) := by
  obtain ⟨x, rfl⟩ := C.cls_surjective J n x
  exact congrArg (M'.coeffClass N' J n) (Subtype.ext (hu m x.1 (mem_of_mem_cocycles x.2)))

end IsIso

end ComplexModule

end VertexAlgebraTools
