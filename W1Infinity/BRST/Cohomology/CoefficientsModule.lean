module

public import W1Infinity.BRST.Cohomology.Coefficients
public import W1Infinity.BRST.Cohomology.SuperModule

/-!
# The cohomology with coefficients as a module over the cohomology algebra

Let `W` be the vertex superalgebra of a BRST complex, and let `N ⊆ W` be a subspace. The cohomology with coefficients
`M.coeffH N J n` (see `StableSubspaces`) is a module over cohomology algebras in the ghost number zero.

**The algebra that acts.** Let `W₀` be the vertex superalgebra of another BRST complex for the same Lie superalgebra,
and let `φ : W₀ → W` be a homomorphism that maps the ghosts to the ghosts and the matter currents to the matter currents
(`MatterCurrents.IsComplexHom`). Then `φ` maps the BRST vector to the BRST vector, and it induces a homomorphism of the
cohomology algebras in the ghost number zero (`IsComplexHom.mapH`). If all modes of the vectors `φ(u)` preserve `N`,
then the cohomology algebra `H₀` of `W₀` in the ghost number zero acts on the cohomology with coefficients in `N`, for
every ghost number `n`:

    [u]₍ₘ₎[x] = [φ(u)₍ₘ₎x]        (`MatterCurrents.coeffModule`, `coeffModule_act`).

In the application `W₀ = A₀ ⊗ V₀ ⊗ ghosts` is the complex of the matter algebra `A₀` and of the auxiliary affine
algebra, the vertex superalgebra `W` is the complex of larger algebras, and `N` is the complex of modules of `A₀` and of
the affine algebra (see `complexMap` in `TensorCoefficients`). If only the complex in `W₀` and the homomorphism `φ` are
given, then the images of the ghosts and of the matter currents define a BRST complex in `W` (`MatterCurrents.map`).

* `MatterCurrents.coeffModuleOfHom`: more generally every vertex superalgebra acts that is mapped by a homomorphism to
  the cocycles of the ghost number zero whose modes preserve `N`.
* The module structures are of the type `VertexSuperModule`, so the vacuum acts by the identity, and the Borcherds
  identity holds with the signs of a vertex superalgebra.

*Proof.* Let `u` be a cocycle of the ghost number zero. Because the BRST operator `Q` is an odd derivation of all
products, the modes `φ(u)₍ₘ₎` map cocycles in `N` to cocycles in `N` (`prod_mem_coeffCocycles`), and
`φ(u)₍ₘ₎Qy = Q(φ(u')₍ₘ₎y)`, where `u' = u₀ - u₁` is the difference of the even and the odd part of `u`
(`prod_mem_coeffCoboundaries`). If `u = Qy` is a coboundary, then `φ(u)₍ₘ₎x = Q(φ(y)₍ₘ₎x)` for every cocycle `x`, so `u`
acts by zero (`Q_prod_mem_coeffCoboundaries`). The Borcherds identity holds in `W`, so it holds for the classes.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Cohomology

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE

variable {I 𝕜 W W₀ V : Type*} [Fintype I] [DecidableEq I]

namespace MatterCurrents

variable [CommRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup W] [Module 𝕜 W] [VertexSuperAlgebra 𝕜 W] {g : SuperLie I 𝕜}
  {F : GhostFields g W} (M : MatterCurrents F) {N : Submodule 𝕜 W} {J : Set I} {n : ℤ}

/-! ### Products of cocycles and of coboundaries -/

/-- Let `u` be a cocycle of the ghost number zero whose modes preserve `N`. Then its modes map cocycles in `N` to
cocycles in `N`. -/
theorem prod_mem_coeffCocycles {u x : W} (hu : u ∈ M.cocycles J 0) (hN : u ∈ stab N) (hx : x ∈ M.coeffCocycles N J n)
    (m : ℤ) : prod (𝕜 := 𝕜) m u x ∈ M.coeffCocycles N J n := by
  obtain ⟨h1, h2, h3⟩ := M.mem_cocycles.mp hu
  obtain ⟨k1, k2, k3⟩ := M.mem_cocycles.mp hx.2
  refine ⟨hN m x hx.1, M.mem_cocycles.mpr ⟨(M.Rel J).prod_mem' m h1 k1, ?_, ?_⟩⟩
  · rw [F.num_prod, h2, k2, Int.cast_zero, zero_smul, map_zero, LinearMap.zero_apply, zero_add, map_smul]
  · rw [Q, odd_deriv M.q_par, show prod (𝕜 := 𝕜) 0 M.q u = 0 from h3, show prod (𝕜 := 𝕜) 0 M.q x = 0 from k3, map_zero,
      map_zero, LinearMap.zero_apply, add_zero]

/-- Let `u` be a cocycle of the ghost number zero such that the modes of its even and of its odd part preserve `N`. Then
its modes map coboundaries with coefficients in `N` to coboundaries with coefficients in `N`. -/
theorem prod_mem_coeffCoboundaries {u x : W} (hu : u ∈ M.cocycles J 0) (hN : ∀ q, proj (𝕜 := 𝕜) q u ∈ stab N)
    (hx : x ∈ M.coeffCoboundaries N J n) (m : ℤ) : prod (𝕜 := 𝕜) m u x ∈ M.coeffCoboundaries N J n := by
  obtain ⟨y, hyN, hy, hyn, rfl⟩ := M.mem_coeffCoboundaries.mp hx
  -- `Q(u'₍ₘ₎y) = u₍ₘ₎Qy` for `u' = u₀ - u₁`
  have h : ∀ q, proj (𝕜 := 𝕜) q u ∈ M.cocycles J 0 := fun q => (M.cocycleSubalgebra J).proj_mem' q hu
  have hu' := M.mem_cocycles.mp (sub_mem (h Parity.even) (h Parity.odd))
  refine M.mem_coeffCoboundaries.mpr ⟨prod (𝕜 := 𝕜) m (proj (𝕜 := 𝕜) Parity.even u - proj (𝕜 := 𝕜) Parity.odd u) y,
    sub_mem (hN Parity.even) (hN Parity.odd) m y hyN, (M.Rel J).prod_mem' m hu'.1 hy, ?_, ?_⟩
  · rw [F.num_prod, hu'.2.1, hyn, Int.cast_zero, zero_smul, map_zero, LinearMap.zero_apply, zero_add, map_smul]
  · have h1 : prod (𝕜 := 𝕜) 0 M.q (proj (𝕜 := 𝕜) Parity.even u - proj (𝕜 := 𝕜) Parity.odd u) = 0 := hu'.2.2
    rw [Q, odd_deriv M.q_par, h1, map_zero, LinearMap.zero_apply, zero_add]
    simp only [map_sub, proj_self, proj_ne Parity.even Parity.odd (by decide),
      proj_ne Parity.odd Parity.even (by decide), sub_zero, zero_sub, sub_neg_eq_add]
    rw [proj_add]

/-- Let `y` be a vector of the complex relative to `J` with the ghost number `-1` whose modes preserve `N`. Then the
modes of the coboundary `Qy` map cocycles in `N` to coboundaries with coefficients in `N`. -/
theorem Q_prod_mem_coeffCoboundaries {y x : W} (hy : y ∈ (M.Rel J).carrier) (hyn : F.num y = ((0 - 1 : ℤ) : 𝕜) • y)
    (hN : y ∈ stab N) (hx : x ∈ M.coeffCocycles N J n) (m : ℤ) :
    prod (𝕜 := 𝕜) m (M.Q y) x ∈ M.coeffCoboundaries N J n := by
  obtain ⟨k1, k2, k3⟩ := M.mem_cocycles.mp hx.2
  refine M.mem_coeffCoboundaries.mpr ⟨prod (𝕜 := 𝕜) m y x, hN m x hx.1, (M.Rel J).prod_mem' m hy k1, ?_, ?_⟩
  · rw [F.num_prod, hyn, k2, map_smul, LinearMap.smul_apply, map_smul, ← add_smul, ← Int.cast_add]
    congr 2
    omega
  · rw [Q, odd_deriv M.q_par, show prod (𝕜 := 𝕜) 0 M.q x = 0 from k3, map_zero, add_zero]

/-! ### Homomorphisms of BRST complexes -/

section Hom

variable [AddCommGroup W₀] [Module 𝕜 W₀] [VertexSuperAlgebra 𝕜 W₀] {F₀ : GhostFields g W₀}

/-- **Homomorphisms of BRST complexes**: a homomorphism `φ : W₀ → W` of vertex superalgebras that maps the ghosts to the
ghosts and the matter currents to the matter currents. -/
structure IsComplexHom (φ : VertexAlgHom 𝕜 W₀ W) (M₀ : MatterCurrents F₀) (M : MatterCurrents F) : Prop where
  /-- The ghosts `b` are mapped to the ghosts `b`. -/
  b : ∀ a, φ (F₀.b a) = F.b a
  /-- The ghosts `c` are mapped to the ghosts `c`. -/
  c : ∀ a, φ (F₀.c a) = F.c a
  /-- The matter currents are mapped to the matter currents. -/
  K : ∀ a, φ (M₀.K a) = M.K a

/-- **The image of the matter currents** under a homomorphism of vertex superalgebras. So every homomorphism from the
vertex superalgebra of a BRST complex to a vertex superalgebra `W` defines a BRST complex in `W`. -/
def map (M₀ : MatterCurrents F₀) (φ : VertexAlgHom 𝕜 W₀ W) : MatterCurrents (F₀.map φ) where
  K a := φ (M₀.K a)
  par a := by rw [← φ.map_proj, M₀.par]
  bK a e n := (φ.map_prod _ _ _).symm.trans ((congrArg φ (M₀.bK a e n)).trans (map_zero φ))
  cK a e n := (φ.map_prod _ _ _).symm.trans ((congrArg φ (M₀.cK a e n)).trans (map_zero φ))
  zero a e := by rw [← φ.map_prod, M₀.zero, map_sum]; exact Finset.sum_congr rfl fun l _ => map_smul φ _ _
  one a e := by rw [← φ.map_prod, M₀.one, map_smul, φ.map_vac]
  high a e n hn := by rw [← φ.map_prod, M₀.high a e n hn, map_zero]

/-- A homomorphism is a homomorphism of BRST complexes to the image of the matter currents. -/
theorem isComplexHom_map (M₀ : MatterCurrents F₀) (φ : VertexAlgHom 𝕜 W₀ W) : IsComplexHom φ M₀ (M₀.map φ) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

namespace IsComplexHom

variable {M} {M₀ : MatterCurrents F₀} {φ : VertexAlgHom 𝕜 W₀ W} (hφ : IsComplexHom φ M₀ M)
include hφ

/-- The bilinears of the ghosts are mapped to the bilinears of the ghosts. -/
private theorem map_E (j i : I) : φ (F₀.E j i) = F.E j i := by
  rw [GhostFields.E, φ.map_prod, hφ.b, hφ.c]; rfl

/-- The total currents are mapped to the total currents. -/
theorem map_tot (a : I) : φ (M₀.tot a) = M.tot a := by
  simp only [tot, GhostFields.J, GhostFields.matrixCurrent, map_add, map_smul, map_sum, hφ.K, hφ.map_E]

/-- **The BRST vector is mapped to the BRST vector.** -/
theorem map_q : φ M₀.q = M.q := by
  simp only [q, map_smul, map_sum, φ.map_prod, map_add, hφ.c, hφ.K, hφ.map_tot]

/-- The homomorphism commutes with the BRST operators. -/
theorem map_Q (x : W₀) : φ (M₀.Q x) = M.Q (φ x) := by
  rw [Q, φ.map_prod, hφ.map_q]; rfl

/-- The homomorphism preserves the ghost number. -/
theorem map_num (x : W₀) : φ (F₀.num x) = F.num (φ x) := by
  have h : φ F₀.numState = F.numState := by simp only [GhostFields.numState, map_sum, hφ.map_E]
  rw [GhostFields.num, LinearMap.neg_apply, map_neg, φ.map_prod, h]; rfl

/-- The complex relative to `J` is mapped to the complex relative to `J`. -/
theorem map_mem_Rel {x : W₀} (hx : x ∈ (M₀.Rel J).carrier) : φ x ∈ (M.Rel J).carrier := by
  refine M.mem_Rel.mpr fun a ha => ?_
  obtain ⟨h1, h2⟩ := M₀.mem_Rel.mp hx a ha
  rw [← hφ.b, ← hφ.map_tot, ← φ.map_prod, ← φ.map_prod, h1, h2, map_zero]
  exact ⟨rfl, rfl⟩

/-- Cocycles are mapped to cocycles. -/
theorem map_mem_cocycles {x : W₀} (hx : x ∈ M₀.cocycles J n) : φ x ∈ M.cocycles J n := by
  obtain ⟨h1, h2, h3⟩ := M₀.mem_cocycles.mp hx
  exact M.mem_cocycles.mpr ⟨hφ.map_mem_Rel h1, by rw [← hφ.map_num, h2, map_smul], by rw [← hφ.map_Q, h3, map_zero]⟩

/-- Coboundaries are mapped to coboundaries. -/
theorem map_mem_coboundaries {x : W₀} (hx : x ∈ M₀.coboundaries J n) : φ x ∈ M.coboundaries J n := by
  obtain ⟨y, h1, h2, rfl⟩ := M₀.mem_coboundaries.mp hx
  exact M.mem_coboundaries.mpr
    ⟨φ y, hφ.map_mem_Rel h1, by rw [← hφ.map_num, h2, map_smul], (hφ.map_Q y).symm⟩

variable (J)

/-- **The induced homomorphism** of the cohomology algebras in the ghost number zero. -/
def mapH : VertexAlgHom 𝕜 (M₀.H J 0) (M.H J 0) where
  toLinearMap := Submodule.mapQ _ _ (φ.toLinearMap.restrict fun _ hx => hφ.map_mem_cocycles hx)
    fun _ hx => hφ.map_mem_coboundaries hx
  map_proj' q := by rintro ⟨x⟩; exact congrArg (M.cohomologyClass J) (Subtype.ext (φ.map_proj q x.1))
  map_vac' := congrArg (M.cohomologyClass J) (Subtype.ext φ.map_vac)
  map_T' := by rintro ⟨x⟩; exact congrArg (M.cohomologyClass J) (Subtype.ext (φ.map_T x.1))
  map_prod' m := by rintro ⟨x⟩ ⟨y⟩; exact congrArg (M.cohomologyClass J) (Subtype.ext (φ.map_prod m x.1 y.1))

/-- The class of `x` is mapped to the class of `φ(x)`. -/
theorem mapH_cohomologyClass (x : (M₀.cocycleSubalgebra J).carrier) :
    hφ.mapH J (M₀.cohomologyClass J x) = M.cohomologyClass J ⟨φ x.1, hφ.map_mem_cocycles x.2⟩ := rfl

end IsComplexHom

end Hom

/-! ### The module structures -/

section Modules

variable (J n)

section Cocycles

variable [AddCommGroup V] [Module 𝕜 V] [VertexSuperAlgebra 𝕜 V] (ψ : VertexAlgHom 𝕜 V W)
  (hψ : ∀ u, ψ u ∈ M.cocycles J 0) (hN : ∀ u, ψ u ∈ stab N)

/-- **Cocycles act on the cohomology with coefficients.** Let `ψ : V → W` be a homomorphism of vertex superalgebras such
that every vector `ψ(u)` is a cocycle of the ghost number zero relative to `J` whose modes preserve `N`. Then the
cohomology with coefficients in `N` is a module over `V`, with `u₍ₘ₎[x] = [ψ(u)₍ₘ₎x]`. -/
def coeffModuleOfHom : VertexSuperModule 𝕜 V (M.coeffH N J n) :=
  ((VertexSuperModule.ofHom ψ).ofSubmodule (N := M.coeffCocycles N J n) fun m u _ hx =>
    M.prod_mem_coeffCocycles (hψ u) (hN u) hx m).quotient
      (N := (M.coeffCoboundaries N J n).comap (M.coeffCocycles N J n).subtype) fun m u _ hx =>
        M.prod_mem_coeffCoboundaries (hψ u) (fun q => by rw [← ψ.map_proj]; exact hN _) hx m

/-- The formula `u₍ₘ₎[x] = [ψ(u)₍ₘ₎x]`. -/
theorem coeffModuleOfHom_act (m : ℤ) (u : V) (x : M.coeffCocycles N J n) :
    (M.coeffModuleOfHom J n ψ hψ hN).act m u (M.coeffClass N J n x) =
      M.coeffClass N J n ⟨prod (𝕜 := 𝕜) m (ψ u) x.1, M.prod_mem_coeffCocycles (hψ u) (hN u) x.2 m⟩ := rfl

end Cocycles

variable [AddCommGroup W₀] [Module 𝕜 W₀] [VertexSuperAlgebra 𝕜 W₀] {F₀ : GhostFields g W₀} {M₀ : MatterCurrents F₀}
  {φ : VertexAlgHom 𝕜 W₀ W} (hφ : IsComplexHom φ M₀ M) (hN : ∀ u, φ u ∈ stab N)

/-- **The cohomology with coefficients is a module over the cohomology algebra.** Let `φ : W₀ → W` be a homomorphism of
BRST complexes such that all modes of the vectors `φ(u)` preserve `N`. Then the cohomology of `W₀` in the ghost number
zero, which is a vertex superalgebra, acts on the cohomology with coefficients in `N` in every ghost number `n` by
`[u]₍ₘ₎[x] = [φ(u)₍ₘ₎x]`. -/
def coeffModule : VertexSuperModule 𝕜 (M₀.H J 0) (M.coeffH N J n) :=
  (M.coeffModuleOfHom J n (φ.comp (M₀.cocycleSubalgebra J).valHom) (fun u => hφ.map_mem_cocycles u.2)
    fun u => hN u.1).descend (M₀.coboundaryIdeal J) fun m u hu => LinearMap.ext fun c => by
      -- a coboundary `u = Qy` acts by zero
      obtain ⟨x, rfl⟩ := M.coeffClass_surjective N J n c
      obtain ⟨y, hy, hyn, hyu⟩ := M₀.mem_coboundaries.mp hu
      refine M.coeffClass_eq_zero.mpr ?_
      change prod (𝕜 := 𝕜) m (φ u.1) x.1 ∈ _
      rw [show u.1 = M₀.Q y from hyu.symm, hφ.map_Q]
      exact M.Q_prod_mem_coeffCoboundaries (hφ.map_mem_Rel hy) (by rw [← hφ.map_num, hyn, map_smul]) (hN y) x.2 m

/-- **The formula** `[u]₍ₘ₎[x] = [φ(u)₍ₘ₎x]` for the action of the cohomology algebra. -/
theorem coeffModule_act (m : ℤ) (u : (M₀.cocycleSubalgebra J).carrier) (x : M.coeffCocycles N J n) :
    (M.coeffModule J n hφ hN).act m (M₀.cohomologyClass J u) (M.coeffClass N J n x) =
      M.coeffClass N J n ⟨prod (𝕜 := 𝕜) m (φ u.1) x.1,
        M.prod_mem_coeffCocycles (hφ.map_mem_cocycles u.2) (hN u.1) x.2 m⟩ := rfl

end Modules

end MatterCurrents

end W1Infinity.BRST.Cohomology
