module

public import W1Infinity.BRST.Hook.ReductionCurrents
public import W1Infinity.BRST.LineOperators.Spaces.HookWeyl

import W1Infinity.BRST.Cohomology.Quotient

/-!
# The Drinfeld–Sokolov reduction of a Weyl module as a subspace of a vertex superalgebra

Let `ρ` be a representation of `𝔤𝔩(M+n|L)` with a weight basis. In the second step of the BRST reduction, the reduction
by `𝔤𝔩(M|L)`, the coefficients are subspaces of a vertex superalgebra with currents of `𝔤𝔩(M|L)`. This file realizes the
Drinfeld–Sokolov reduction of the Weyl module `V^Ψ_ρ` in this form. All statements hold for every level `Ψ`. The
statements that certain maps are bijective are proved for representations with a finite basis.

* `HookReductionExt q Ψ ρ`: the cohomology in the ghost number zero of the BRST complex of the algebra `V^Ψ(𝔤𝔩(M+n|L))`
  with the letters of `ρ`. It is a vertex superalgebra. `reductionIncl` is the homomorphism from the Drinfeld–Sokolov
  reduction `HookReduction p q Ψ`, and `reductionExtCurrents` are the currents of `𝔤𝔩(M|L)`.
* `reductionWeyl q Ψ ρ`: **the reduction of the Weyl module**, the space of the classes of the cocycles in
  `V^Ψ_ρ ⊗ ghosts(𝔪)`. It is stable under the modes of the reduction (`reductionIncl_mem_stab`). By
  `hookWeylCohomologyMap_injective` and `range_hookWeylCohomologyMap` it is isomorphic to the cohomology with
  coefficients `hookWeylCohomology q Ψ ρ 0`.
* `closedExt q Ψ ρ`: the vertex subalgebra of the closed vectors in the affine algebra of `𝔭` with letters, with the
  currents `closedExtCurrents`. It contains the space `closedWeyl q Ψ ρ` (`closedExtWeyl`).
* `closedExtClass`: the homomorphism `v ↦ [v]` from `closedExt q Ψ ρ` to `HookReductionExt q Ψ ρ`. **It maps the closed
  vectors of the Weyl module of `𝔭` bijectively to the reduction of the Weyl module** (`closedExtClass_mem`,
  `eq_zero_of_closedExtClass`, `exists_closedExtClass_eq`), and the currents to the currents.
* `hookLineReduction`: **the line space `hookLine q Ψ ρ σ` is the space of the homomorphisms from `σ` to the reduction
  of the Weyl module**, by `Φ ↦ ([Φ_j])_j`. If the basis of `σ` is finite, this is an isomorphism of modules over the
  coset (`isHom_hookLineReduction`).

*Proof.* The statement on `v ↦ [v]` is the structure theorem for the reduction of a Weyl module (`HookWeyl`): every
element of the cohomology in the ghost number zero has a unique representative in `closedWeyl q Ψ ρ`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open Cohomology (Currents MatterCurrents stab IsGradedSubspace)
open Cohomology.GlSuper (glForm)

variable {K : Type*} [Field K] [Algebra ℚ K] {I J : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  (q : Fin n) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J)

/-! ### The reduction of the algebra with letters -/

/-- **The Drinfeld–Sokolov reduction of the affine algebra with letters**: the cohomology in the ghost number zero of
the BRST complex of `𝔪` for the algebra `V^Ψ(𝔤𝔩(M+n|L))` with the letters of `ρ`. It is a vertex superalgebra. -/
abbrev HookReductionExt : Type _ := (complexExtMatter q Ψ ρ).H ∅ 0

/-- The homomorphism from the complex to the complex with letters is a homomorphism of BRST complexes. -/
theorem isComplexHom_complexIncl :
    MatterCurrents.IsComplexHom (complexIncl q Ψ ρ) (hookMatter p q Ψ) (complexExtMatter q Ψ ρ) :=
  (hookMatter p q Ψ).isComplexHom_map (complexIncl q Ψ ρ)

/-- **The homomorphism from the Drinfeld–Sokolov reduction** of the affine algebra to the reduction of the algebra with
letters. -/
def reductionIncl : VertexAlgHom K (HookReduction p q Ψ) (HookReductionExt q Ψ ρ) :=
  (isComplexHom_complexIncl q Ψ ρ).mapH ∅

/-- **The currents of `𝔤𝔩(M|L)`** in the reduction of the algebra with letters. Their level is `Ψ - 1`. -/
def reductionExtCurrents : Currents (glForm K p (Ψ - 1 - sdim K p) 1) (HookReductionExt q Ψ ρ) :=
  (reductionCurrents p q Ψ).map (reductionIncl q Ψ ρ)

/-- **The Drinfeld–Sokolov reduction of the Weyl module `V^Ψ_ρ`** as a subspace of the reduction of the algebra with
letters: the space of the classes of the cocycles of the ghost number zero in `V^Ψ_ρ ⊗ ghosts(𝔪)`. -/
def reductionWeyl : Submodule K (HookReductionExt q Ψ ρ) :=
  ((weyl (complexRep q Ψ ρ)).comap ((complexExtMatter q Ψ ρ).cocycleSubalgebra ∅).carrier.subtype).map
    ((complexExtMatter q Ψ ρ).cohomologyClass ∅).toLinearMap

/-- The reduction of the Weyl module contains with a vector its even and its odd part. -/
theorem reductionWeyl_graded : IsGradedSubspace (reductionWeyl q Ψ ρ) := by
  rintro r _ ⟨x, hx, rfl⟩
  refine ⟨proj (𝕜 := K) r x, ?_, (VertexAlgHom.map_proj _ r x)⟩
  exact proj_mem_weyl _ r hx

/-- The homomorphism from the reduction of the affine algebra maps the class of a cocycle `u` to the class of its image
in the complex with letters. -/
private theorem reductionIncl_class (u : ((hookMatter p q Ψ).cocycleSubalgebra ∅).carrier) :
    reductionIncl q Ψ ρ ((hookMatter p q Ψ).cohomologyClass ∅ u) = (complexExtMatter q Ψ ρ).cohomologyClass ∅
      ⟨complexIncl q Ψ ρ u.1, (isComplexHom_complexIncl q Ψ ρ).map_mem_cocycles u.2⟩ := rfl

/-- **The Drinfeld–Sokolov reduction of the affine algebra acts on the reduction of the Weyl module**: the modes of the
elements of `HookReduction p q Ψ` preserve it. -/
theorem reductionIncl_mem_stab (u : HookReduction p q Ψ) : reductionIncl q Ψ ρ u ∈ stab (reductionWeyl q Ψ ρ) := by
  obtain ⟨u, rfl⟩ := (hookMatter p q Ψ).cohomologyClass_surjective ∅ u
  rw [reductionIncl_class]
  set u' : ((complexExtMatter q Ψ ρ).cocycleSubalgebra ∅).carrier :=
    ⟨complexIncl q Ψ ρ u.1, (isComplexHom_complexIncl q Ψ ρ).map_mem_cocycles u.2⟩ with hu'
  rintro m _ ⟨x, hx, rfl⟩
  refine ⟨prod (𝕜 := K) m u' x, ?_, VertexAlgHom.map_prod _ m u' x⟩
  exact complexIncl_mem_stab q Ψ ρ u.1 m x.1 hx

/-! ### Comparison with the cohomology with coefficients -/

/-- The natural map from the cohomology with coefficients in `V^Ψ_ρ` in the ghost number zero to the reduction of the
algebra with letters. It maps the class of a cocycle to its class. -/
def hookWeylCohomologyMap : hookWeylCohomology q Ψ ρ 0 →ₗ[K] HookReductionExt q Ψ ρ :=
  (complexExtMatter q Ψ ρ).coeffToH (weyl (complexRep q Ψ ρ)) ∅ 0

/-- The image of the cohomology with coefficients in `V^Ψ_ρ` is the subspace `reductionWeyl q Ψ ρ`. -/
theorem range_hookWeylCohomologyMap : LinearMap.range (hookWeylCohomologyMap q Ψ ρ) = reductionWeyl q Ψ ρ := by
  ext c
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨x, rfl⟩ := (complexExtMatter q Ψ ρ).coeffClass_surjective _ ∅ 0 x
    exact ⟨⟨x.1, x.2.2⟩, x.2.1, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(complexExtMatter q Ψ ρ).coeffClass _ ∅ 0 ⟨x.1, hx, x.2⟩, rfl⟩

/-- **The reduction of the Weyl module is the cohomology with coefficients**: if the basis of `ρ` is finite, then the
natural map from the cohomology with coefficients in `V^Ψ_ρ` to the reduction of the algebra with letters is
injective. -/
theorem hookWeylCohomologyMap_injective [Finite J] : Function.Injective (hookWeylCohomologyMap q Ψ ρ) := by
  refine (injective_iff_map_eq_zero _).mpr fun c hc => ?_
  obtain ⟨v, rfl⟩ := (closedWeylClass_bijective q Ψ ρ).2 c
  obtain ⟨y, -, -, hy⟩ := (complexExtMatter q Ψ ρ).mem_coboundaries.mp
    (((complexExtMatter q Ψ ρ).cohomologyClass_eq_zero ∅).mp hc)
  rw [complexExtMatter_Q] at hy
  have h : v = 0 := Subtype.ext (eq_zero_of_toComplexExt_eq q Ψ ρ v.2.1 hy.symm)
  rw [h, map_zero]

/-! ### The closed vectors -/

/-- **The closed vectors in the affine algebra of `𝔭` with letters**: the vectors `v` with `Qv = 0` in the complex with
letters. They form a vertex subalgebra. -/
def closedExt : VertexSubalgebra K (NegExt q Ψ ρ) :=
  Cohomology.comapSubalgebra (toComplexExt q Ψ ρ)
    (Cohomology.zeroKer {complexIncl q Ψ ρ (hookMatter p q Ψ).q} <| by
      rintro _ rfl
      exact ⟨Parity.odd, by rw [← VertexAlgHom.map_proj, (hookMatter p q Ψ).q_par]⟩)

/-- The elements of `closedExt`. -/
theorem mem_closedExt {v : NegExt q Ψ ρ} :
    v ∈ (closedExt q Ψ ρ).carrier ↔ complexExtQ q Ψ ρ (toComplexExt q Ψ ρ v) = 0 := by
  rw [closedExt, Cohomology.comapSubalgebra, Submodule.mem_comap, Cohomology.mem_zeroKer, Set.forall_mem_singleton]
  rfl

/-- The closed vectors of the affine algebra of `𝔭` are closed vectors in the algebra with letters. -/
theorem negIncl_mem_closedExt {c : NegAlgebra p q Ψ} (hc : c ∈ (hookClosed p q Ψ).carrier) :
    negIncl q Ψ ρ c ∈ (closedExt q Ψ ρ).carrier := by
  rw [mem_closedExt, toComplexExt_negIncl, complexExtQ_complexIncl, (mem_hookClosed p q Ψ).mp hc, map_zero]

/-- The homomorphism from the closed vectors of the affine algebra of `𝔭` to the closed vectors in the algebra with
letters. -/
def closedIncl : VertexAlgHom K (hookClosed p q Ψ).carrier (closedExt q Ψ ρ).carrier :=
  Cohomology.subalgebraHom (negIncl q Ψ ρ) fun _ => negIncl_mem_closedExt q Ψ ρ

/-- The currents of `𝔤𝔩(M|L)` in the algebra of the closed vectors of the affine algebra of `𝔭`. Their level is
`Ψ - 1`. -/
def closedCurrents (p : I → Parity) (q : Fin n) (Ψ : K) :
    Currents (glForm K p (Ψ - 1 - sdim K p) 1) (hookClosed p q Ψ).carrier :=
  Cohomology.GlSuper.glCurrents (φ := fun x : I × I =>
      (⟨innerCurr p q Ψ x, innerCurr_mem p q Ψ x⟩ : (hookClosed p q Ψ).carrier))
    (HasOPE.of_injective (f := (hookClosed p q Ψ).valHom) Subtype.val_injective (innerCurr_hasOPE p q Ψ))

/-- The currents of `𝔤𝔩(M|L)` in the algebra of the closed vectors of the affine algebra of `𝔭` with letters. -/
def closedExtCurrents : Currents (glForm K p (Ψ - 1 - sdim K p) 1) (closedExt q Ψ ρ).carrier :=
  (closedCurrents p q Ψ).map (closedIncl q Ψ ρ)

/-- The inclusion in the affine algebra of `𝔭` with letters maps the currents to the currents. -/
theorem valHom_closedExtCurrents (x : I × I) :
    (closedExt q Ψ ρ).valHom ((closedExtCurrents q Ψ ρ).X x) = (hookExtCurrents q Ψ ρ).X x := rfl

/-- The closed vectors of the Weyl module of `𝔭` as a subspace of the algebra `closedExt q Ψ ρ`. -/
def closedExtWeyl : Submodule K (closedExt q Ψ ρ).carrier :=
  (weyl (negRep q Ψ ρ)).comap (closedExt q Ψ ρ).carrier.subtype

/-- An element of `closedExt q Ψ ρ` belongs to `closedExtWeyl q Ψ ρ` if and only if it belongs to `closedWeyl q Ψ ρ`. -/
theorem mem_closedExtWeyl {v : (closedExt q Ψ ρ).carrier} : v ∈ closedExtWeyl q Ψ ρ ↔ v.1 ∈ closedWeyl q Ψ ρ :=
  ⟨fun h => ⟨h, (mem_closedExt q Ψ ρ).mp v.2⟩, fun h => h.1⟩

/-- The space of the closed vectors of the Weyl module contains with a vector its even and its odd part. -/
theorem closedExtWeyl_graded : IsGradedSubspace (closedExtWeyl q Ψ ρ) := fun r _ hv => proj_mem_weyl _ r hv

/-- The modes of the closed vectors of the affine algebra of `𝔭` preserve the closed vectors of the Weyl module. -/
theorem closedIncl_mem_stab (c : (hookClosed p q Ψ).carrier) : closedIncl q Ψ ρ c ∈ stab (closedExtWeyl q Ψ ρ) :=
  fun m _ hv => prod_mem_weyl _ c.1 m hv

/-! ### The class of a closed vector -/

/-- The images of the vectors of the affine algebra of `𝔭` with letters in the complex have the ghost number zero. -/
theorem num_toComplexExt (v : NegExt q Ψ ρ) : (complexExtGhosts q Ψ ρ).num (toComplexExt q Ψ ρ v) = 0 := by
  set F := complexExtGhosts q Ψ ρ
  -- the generators have the ghost number zero
  have hg : ∀ x, F.num (toComplexExt q Ψ ρ (Voa.gen _ x)) = 0 := by
    rintro (x | j)
    · have h : toComplexExt q Ψ ρ (Voa.gen _ (.inl x)) = complexIncl q Ψ ρ (hat p q Ψ x.1) := by
        rw [← extendHom_gen]
        exact (toComplexExt_negIncl q Ψ ρ _).trans (congrArg _ ((hat_hasOPE p q Ψ).lift_gen x))
      rw [h, ← (isComplexHom_complexIncl q Ψ ρ).map_num]
      exact (congrArg _ ((hookData p q Ψ).num_hat x.1)).trans (map_zero _)
    · have h : toComplexExt q Ψ ρ (Voa.gen _ (.inr j)) = letterMap (complexRep q Ψ ρ) (Finsupp.single j 1) :=
        (letterLift_letterVec (toComplexExt_hasOPE q Ψ ρ) j).trans (letterMap_single _ j).symm
      rw [h]
      exact F.num_eq_zero (fun a m => ghosts_letterMap q Ψ ρ (.inr a) _ m) fun a m =>
        ghosts_letterMap q Ψ ρ (.inl a) _ m
  have h : LinearMap.ker (F.num ∘ₗ (toComplexExt q Ψ ρ).toLinearMap) = ⊤ := by
    refine Voa.eq_top_of_mem _ ?_ fun x m v hv => ?_
    · change F.num (toComplexExt q Ψ ρ (vac (𝕜 := K))) = 0
      rw [VertexAlgHom.map_vac, F.num_vac]
    · have hv' : F.num (toComplexExt q Ψ ρ v) = 0 := hv
      change F.num (toComplexExt q Ψ ρ (Voa.op _ x m v)) = 0
      rw [← Voa.prod_gen, VertexAlgHom.map_prod, F.num_prod, hg, hv', map_zero, map_zero, LinearMap.zero_apply,
        add_zero]
  exact LinearMap.mem_ker.mp (h ▸ Submodule.mem_top : v ∈ LinearMap.ker (F.num ∘ₗ (toComplexExt q Ψ ρ).toLinearMap))

/-- The image of a closed vector in the complex is a cocycle of the ghost number zero. -/
private theorem toComplexExt_mem {v : NegExt q Ψ ρ} (hv : v ∈ (closedExt q Ψ ρ).carrier) :
    toComplexExt q Ψ ρ v ∈ ((complexExtMatter q Ψ ρ).cocycleSubalgebra ∅).carrier := by
  refine (complexExtMatter q Ψ ρ).mem_cocycles.mpr
    ⟨(complexExtMatter q Ψ ρ).mem_Rel.mpr fun _ h => absurd h (Set.notMem_empty _), ?_, ?_⟩
  · rw [num_toComplexExt, Int.cast_zero, zero_smul]
  · rw [complexExtMatter_Q]; exact (mem_closedExt q Ψ ρ).mp hv

/-- **The class `[v]` of a closed vector** of the affine algebra of `𝔭` with letters in the reduction of the algebra
with letters. -/
def closedExtClass : VertexAlgHom K (closedExt q Ψ ρ).carrier (HookReductionExt q Ψ ρ) :=
  ((complexExtMatter q Ψ ρ).cohomologyClass ∅).comp
    (Cohomology.subalgebraHom (toComplexExt q Ψ ρ) fun _ hv => by exact toComplexExt_mem q Ψ ρ hv)

/-- The map `v ↦ [v]` is compatible with the homomorphisms from the algebras without letters. -/
theorem closedExtClass_closedIncl (c : (hookClosed p q Ψ).carrier) :
    closedExtClass q Ψ ρ (closedIncl q Ψ ρ c) = reductionIncl q Ψ ρ (hookClass p q Ψ c) :=
  congrArg ((complexExtMatter q Ψ ρ).cohomologyClass ∅) (Subtype.ext (toComplexExt_negIncl q Ψ ρ c.1))

/-- The map `v ↦ [v]` maps the currents of `𝔤𝔩(M|L)` to the currents of `𝔤𝔩(M|L)`. -/
theorem closedExtClass_currents (x : I × I) :
    closedExtClass q Ψ ρ ((closedExtCurrents q Ψ ρ).X x) = (reductionExtCurrents q Ψ ρ).X x :=
  closedExtClass_closedIncl q Ψ ρ _

/-- The classes of the closed vectors of the Weyl module of `𝔭` belong to the reduction of the Weyl module. -/
theorem closedExtClass_mem {v : (closedExt q Ψ ρ).carrier} (hv : v ∈ closedExtWeyl q Ψ ρ) :
    closedExtClass q Ψ ρ v ∈ reductionWeyl q Ψ ρ := ⟨_, toComplexExt_mem_weyl q Ψ ρ hv, rfl⟩

variable [Finite J]

/-- **The map `v ↦ [v]` is injective on the closed vectors of the Weyl module**, if the basis of `ρ` is finite. -/
theorem eq_zero_of_closedExtClass {v : (closedExt q Ψ ρ).carrier} (hv : v ∈ closedExtWeyl q Ψ ρ)
    (h : closedExtClass q Ψ ρ v = 0) : v = 0 := by
  obtain ⟨y, -, -, hy⟩ := (complexExtMatter q Ψ ρ).mem_coboundaries.mp
    (((complexExtMatter q Ψ ρ).cohomologyClass_eq_zero ∅).mp h)
  rw [complexExtMatter_Q] at hy
  exact Subtype.ext (eq_zero_of_toComplexExt_eq q Ψ ρ hv hy.symm)

/-- **Every element of the reduction of the Weyl module has a representative** in the space of the closed vectors of the
Weyl module of `𝔭`, if the basis of `ρ` is finite. -/
theorem exists_closedExtClass_eq {c : HookReductionExt q Ψ ρ} (hc : c ∈ reductionWeyl q Ψ ρ) :
    ∃ v ∈ closedExtWeyl q Ψ ρ, closedExtClass q Ψ ρ v = c := by
  rw [← range_hookWeylCohomologyMap] at hc
  obtain ⟨c, rfl⟩ := hc
  obtain ⟨v, rfl⟩ := (closedWeylClass_bijective q Ψ ρ).2 c
  exact ⟨⟨v.1, (mem_closedExt q Ψ ρ).mpr v.2.2⟩, v.2.1, rfl⟩

/-! ### The line space -/

section Line

variable {J' : Type*} (σ : GlRep K p J')

omit [Finite J] in
/-- The homomorphisms from a representation `σ` to the space `closedExtWeyl q Ψ ρ` are the elements of the line
space. -/
def closedExtLine :
    homSpace (closedExtCurrents q Ψ ρ) (closedExtWeyl q Ψ ρ) σ ≃ₗ[K] hookLine q Ψ ρ σ :=
  LinearEquiv.ofBijective (homMap σ (closedExt q Ψ ρ).valHom (valHom_closedExtCurrents q Ψ ρ)
      fun _ => (mem_closedExtWeyl q Ψ ρ).mp)
    (homMap_bijective σ _ _ _ (fun _ _ h => Subtype.ext h)
      (fun v hv => ⟨⟨v, (mem_closedExt q Ψ ρ).mpr hv.2⟩, hv.1, rfl⟩) fun _ => closedIncl_mem_stab q Ψ ρ _)

/-- **The line space is the space of the homomorphisms from `σ` to the reduction of the Weyl module**, for every level
`Ψ` and every `ρ` with a finite basis. The isomorphism maps a family `Φ` of closed vectors to the family of the classes
`[Φ_j]`. -/
def hookLineReduction :
    hookLine q Ψ ρ σ ≃ₗ[K] homSpace (reductionExtCurrents q Ψ ρ) (reductionWeyl q Ψ ρ) σ :=
  (closedExtLine q Ψ ρ σ).symm.trans (LinearEquiv.ofBijective
    (homMap σ (closedExtClass q Ψ ρ) (closedExtClass_currents q Ψ ρ) fun _ => closedExtClass_mem q Ψ ρ)
    (homMap_bijective σ _ _ _ (fun _ hv h => eq_zero_of_closedExtClass q Ψ ρ hv h)
      (fun _ hc => exists_closedExtClass_eq q Ψ ρ hc) fun _ => closedIncl_mem_stab q Ψ ρ _))

/-- The components of the image of an element of the line space are the classes of its components. -/
theorem hookLineReduction_apply (Φ : hookLine q Ψ ρ σ) (j : J') : (hookLineReduction q Ψ ρ σ Φ).1 j =
    closedExtClass q Ψ ρ ⟨Φ.1 j, (mem_closedExt q Ψ ρ).mpr (Φ.2.1 j).2⟩ := by
  obtain ⟨Φ, rfl⟩ := (closedExtLine q Ψ ρ σ).surjective Φ
  exact congrArg (fun Φ' => (homMap σ (closedExtClass q Ψ ρ) (closedExtClass_currents q Ψ ρ)
    (fun _ => closedExtClass_mem q Ψ ρ) Φ').1 j) ((closedExtLine q Ψ ρ σ).symm_apply_apply Φ)

variable {q Ψ} {C : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C]
  (f : VertexAlgHom K C (hookCoset p q Ψ).carrier)

omit [Finite J] in
/-- The images of the elements of the coset in the reduction of the algebra with letters commute with the currents of
`𝔤𝔩(M|L)`. -/
theorem reductionIncl_commute (c : C) (x : I × I) (m : ℕ) : prod (𝕜 := K) (m : ℤ) ((reductionExtCurrents q Ψ ρ).X x)
    (((reductionIncl q Ψ ρ).comp ((reductionCoset p q Ψ).valHom.comp ((cosetClass p q Ψ).comp f))) c) = 0 := by
  change prod (𝕜 := K) (m : ℤ) (reductionIncl q Ψ ρ ((reductionCurrents p q Ψ).X x))
    (reductionIncl q Ψ ρ (cosetClass p q Ψ (f c)).1) = 0
  rw [← VertexAlgHom.map_prod, mem_commutant.mp (cosetClass p q Ψ (f c)).2 x m, map_zero]

/-- **The isomorphism of the line spaces is an isomorphism of modules** over every even vertex algebra `C` with a
homomorphism to the coset, if the basis of `σ` is finite. On the homomorphisms to the reduction of the Weyl module, `C`
acts by the modes of the images of its elements in the reduction. -/
theorem isHom_hookLineReduction [Finite J'] :
    letI := hookLineAct ρ f σ
    letI := homModule σ ((reductionIncl q Ψ ρ).comp ((reductionCoset p q Ψ).valHom.comp ((cosetClass p q Ψ).comp f)))
      (reductionIncl_commute ρ f) fun c => reductionIncl_mem_stab q Ψ ρ (cosetClass p q Ψ (f c)).1
    VertexModule.IsHom K C (hookLineReduction q Ψ ρ σ).toLinearMap := by
  intro m c Φ
  refine Subtype.ext (funext fun j => ?_)
  change (hookLineReduction q Ψ ρ σ ((hookLineAct ρ f σ).act m c Φ)).1 j =
    prod (𝕜 := K) m (reductionIncl q Ψ ρ (cosetClass p q Ψ (f c)).1) ((hookLineReduction q Ψ ρ σ Φ).1 j)
  rw [hookLineReduction_apply, hookLineReduction_apply, show reductionIncl q Ψ ρ (cosetClass p q Ψ (f c)).1 =
    closedExtClass q Ψ ρ (closedIncl q Ψ ρ ⟨(f c).1, (f c).2.1⟩) from (closedExtClass_closedIncl q Ψ ρ _).symm,
    ← VertexAlgHom.map_prod]
  rfl

end Line

end W1Infinity.BRST.Hook
