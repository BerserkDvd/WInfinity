module

public import W1Infinity.BRST.Cohomology.CoefficientsMap
public import W1Infinity.BRST.LineOperators.Spaces.GaugeCoefficients

/-!
# Functoriality of the BRST reduction by `𝔤𝔩(M|L)` with coefficients

Let `f : A → A'` be a homomorphism of vertex superalgebras that maps the currents `X` of `𝔤𝔩(M|L)` to the currents `X'`,
and let `NA ⊆ A`, `NA' ⊆ A'` be subspaces with `f(NA) ⊆ NA'`. Let `μ` be a representation of `𝔤𝔩(M|L)`.

* `gaugeCoeffMap`: the induced map from the cohomology of `NA ⊗ V^{1-Ψ}_μ ⊗ ghosts` to the cohomology for `NA'`.
* `gaugeCoeffMap_bijective`, `gaugeCoeffMapEquiv`: let `NA` be stable under the modes of the currents and contain the
  even and odd parts of its elements. **If `f` maps `NA` bijectively to `NA'`, then the induced map is an isomorphism**,
  in every ghost number. So the cohomology depends only on the matter module and not on the algebra that contains it.
* `isHom_gaugeCoeffMap`: the induced map is a homomorphism of modules over every even vertex algebra `C` that acts on
  `NA` and on `NA'` through homomorphisms `F : C → A` and `F' = f F`.
* `gaugeCoeffMap_lineVec`: the class of the vector `lineVec Ψ μ Φ` of a family `Φ` is mapped to the class for `f ∘ Φ`.
* `subsingleton_gaugeCoeffH_of_maps`, `gaugeCoeffEquivOfMaps`, `isHom_gaugeCoeffEquivOfMaps`: **the theorem on the
  cohomology for a matter module that is given by two homomorphisms** `A ← A₁ → A'`. Let both map the currents to the
  currents and a subspace `N₁ ⊆ A₁` bijectively to `NA` and to `NA'`. Let `N₁` be stable under the modes of the currents
  and contain the even and odd parts of its elements. If the action of the currents on `A` is graded, `Ψ` is irrational
  and the Casimir operator of `μ` is an integer, the cohomology for `NA'` vanishes in all ghost numbers except zero. If
  also the basis of `μ` is finite, it is `homSpace X NA μ.dual` in the ghost number zero, as a module over every even
  vertex algebra that acts through `A₁`. In the application `A'` is the Drinfeld–Sokolov reduction of an algebra with
  letters, `A` is the affine algebra of `𝔭` with letters, and `A₁ ⊆ A` consists of the closed vectors.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA VertexSuperAlgebra LinearOPE
open W1Infinity.Algebra hiding invFact
open Cohomology (Currents IsGradedSubspace MatterCurrents complexMap complexMap_bijOn complexMap_isComplexHom
  complexMap_mem inl_mem_stab inr_mem_stab signTwist stab)
open Cohomology.GlSuper (Graded gl glForm level)
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {p : I → Parity} {Ψ : K}
  {A A' : Type*} [AddCommGroup A] [Module K A] [VertexSuperAlgebra K A] [AddCommGroup A'] [Module K A']
  [VertexSuperAlgebra K A'] {X : Currents (glForm K p (Ψ - 1 - sdim K p) 1) A}
  {X' : Currents (glForm K p (Ψ - 1 - sdim K p) 1) A'} {NA : Submodule K A} {NA' : Submodule K A'} {J : Type*}
  (μ : GlRep K p J)

/-! ### The induced map -/

section Map

variable {f : VertexAlgHom K A A'} (hf : ∀ x, f (X.X x) = X'.X x) (hN : ∀ v ∈ NA, f v ∈ NA') (i : ℤ)

/-- **The induced map of the cohomology with coefficients** for a homomorphism `f : A → A'` that maps the currents to
the currents and `NA` to `NA'`. -/
def gaugeCoeffMap : gaugeCoeffH X NA μ i →ₗ[K] gaugeCoeffH X' NA' μ i :=
  MatterCurrents.coeffMap (φ := complexMap (gl K p) f (VertexAlgHom.id (AuxExt Ψ μ))) Set.univ i
    (complexMap_isComplexHom (X₀ := X) (X := X') (X₀' := auxExtCurrents Ψ μ) (X' := auxExtCurrents Ψ μ)
      (level K p (Ψ - 1)) hf fun _ => rfl)
    (complexMap_mem (gl K p) hN fun _ h => h)

/-- The class of a cocycle `x` is mapped to the class of `(f ⊗ 1 ⊗ 1)(x)`. -/
theorem gaugeCoeffMap_coeffClass (x : (gaugeCoeffData X μ).matter.coeffCocycles (gaugeCoeffSpace Ψ NA μ) Set.univ i) :
    ∃ h, gaugeCoeffMap μ hf hN i ((gaugeCoeffData X μ).matter.coeffClass (gaugeCoeffSpace Ψ NA μ) Set.univ i x) =
      (gaugeCoeffData X' μ).matter.coeffClass (gaugeCoeffSpace Ψ NA' μ) Set.univ i
        ⟨complexMap (gl K p) f (VertexAlgHom.id (AuxExt Ψ μ)) x.1, h⟩ := ⟨_, rfl⟩

/-- Let `NA` be stable under the modes of the currents and contain the even and odd parts of its elements. **If `f` maps
`NA` bijectively to `NA'`, the induced map of the cohomology with coefficients is bijective**, in every ghost number. -/
theorem gaugeCoeffMap_bijective (hNA : IsGradedSubspace NA) (hX : ∀ x, X.X x ∈ stab NA)
    (hi : ∀ v ∈ NA, f v = 0 → v = 0) (hs : ∀ v ∈ NA', ∃ u ∈ NA, f u = v) :
    Function.Bijective (gaugeCoeffMap μ hf hN i) := by
  have h := complexMap_bijOn (gl K p) (f₁ := f) (f₂ := VertexAlgHom.id (AuxExt Ψ μ)) (NU := μ.weylModule (1 - Ψ))
    (NU' := μ.weylModule (1 - Ψ)) hi hs (fun _ _ h => h) fun u hu => ⟨u, hu, rfl⟩
  have hNU : IsGradedSubspace (μ.weylModule (1 - Ψ)) := isGradedSubspace_weylModule _ μ
  -- the modes of the ghosts and of the currents preserve the complex with coefficients
  refine MatterCurrents.coeffMap_bijective _ _ h.1 (fun a => ?_) (fun a => ?_) (fun a => ?_) h.2 _ _
  · exact inr_mem_stab (((Cohomology.ghostFields (gl K p)).map CosetInvariants.tensorInrHom).b_par a) hNA
      (inr_mem_stab ((Cohomology.ghostFields (gl K p)).b_par a) hNU fun _ _ _ => Submodule.mem_top)
  · exact inr_mem_stab (((Cohomology.ghostFields (gl K p)).map CosetInvariants.tensorInrHom).c_par a) hNA
      (inr_mem_stab ((Cohomology.ghostFields (gl K p)).c_par a) hNU fun _ _ _ => Submodule.mem_top)
  · exact add_mem (inl_mem_stab (hX a)) (inr_mem_stab
      (((auxExtCurrents Ψ μ).map CosetInvariants.tensorInlHom).par a) hNA (inl_mem_stab (auxIncl_mem_stab Ψ μ _)))

/-- **The isomorphism of the cohomology with coefficients** for a homomorphism `f : A → A'` that maps the currents to
the currents and `NA` bijectively to `NA'`. The assumptions on `NA` are those of `gaugeCoeffMap_bijective`. -/
def gaugeCoeffMapEquiv (hNA : IsGradedSubspace NA) (hX : ∀ x, X.X x ∈ stab NA) (hi : ∀ v ∈ NA, f v = 0 → v = 0)
    (hs : ∀ v ∈ NA', ∃ u ∈ NA, f u = v) : gaugeCoeffH X NA μ i ≃ₗ[K] gaugeCoeffH X' NA' μ i :=
  LinearEquiv.ofBijective _ (gaugeCoeffMap_bijective μ hf hN i hNA hX hi hs)

/-- **The vector of a family**: the class of `lineVec Ψ μ Φ` is mapped to the class of `lineVec Ψ μ (f ∘ Φ)`. -/
theorem gaugeCoeffMap_lineVec [Fintype J] {Φ : J → A}
    (h : lineVec Ψ μ Φ ∈ (gaugeCoeffData X μ).matter.coeffCocycles (gaugeCoeffSpace Ψ NA μ) Set.univ 0) :
    ∃ h', gaugeCoeffMap μ hf hN 0
      ((gaugeCoeffData X μ).matter.coeffClass (gaugeCoeffSpace Ψ NA μ) Set.univ 0 ⟨lineVec Ψ μ Φ, h⟩) =
        (gaugeCoeffData X' μ).matter.coeffClass (gaugeCoeffSpace Ψ NA' μ) Set.univ 0
          ⟨lineVec Ψ μ fun j => f (Φ j), h'⟩ := by
  have h1 : complexMap (gl K p) f (VertexAlgHom.id (AuxExt Ψ μ)) (lineVec Ψ μ Φ) = lineVec Ψ μ fun j => f (Φ j) := by
    have h2 : ∀ (q : Parity) (v : A), f (signTwist (𝕜 := K) q v) = signTwist (𝕜 := K) q (f v) := fun q v => by
      simp only [signTwist, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, f.map_proj]
    refine (map_sum (complexMap (gl K p) f (VertexAlgHom.id (AuxExt Ψ μ))) _ _).trans ?_
    exact Finset.sum_congr rfl fun j _ => congrArg (· ⊗ₜ[K] _) (h2 _ _)
  obtain ⟨h', e⟩ := gaugeCoeffMap_coeffClass μ hf hN 0 ⟨lineVec Ψ μ Φ, h⟩
  exact ⟨h1 ▸ h', e.trans (congrArg _ (Subtype.ext h1))⟩

/-- **The induced map is a homomorphism of modules** over every even vertex algebra `C` that acts on `NA` through
`F : C → A` and on `NA'` through `F' : C → A'` with `F' = f F`. -/
theorem isHom_gaugeCoeffMap {C : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C] (F : VertexAlgHom K C A)
    (hF : ∀ (c : C) (x : I × I) (n : ℕ), prod (𝕜 := K) (n : ℤ) (X.X x) (F c) = 0) (hs : ∀ c, F c ∈ stab NA)
    (F' : VertexAlgHom K C A') (hF' : ∀ (c : C) (x : I × I) (n : ℕ), prod (𝕜 := K) (n : ℤ) (X'.X x) (F' c) = 0)
    (hs' : ∀ c, F' c ∈ stab NA') (h : ∀ c, f (F c) = F' c) :
    letI := gaugeCoeffHomAct μ F hF hs i
    letI := gaugeCoeffHomAct μ F' hF' hs' i
    VertexModule.IsHom K C (gaugeCoeffMap μ hf hN i) := by
  intro n a y
  obtain ⟨x, rfl⟩ := (gaugeCoeffData X μ).matter.coeffClass_surjective (gaugeCoeffSpace Ψ NA μ) Set.univ i y
  refine congrArg ((gaugeCoeffData X' μ).matter.coeffClass (gaugeCoeffSpace Ψ NA' μ) Set.univ i) (Subtype.ext ?_)
  refine (VertexAlgHom.map_prod (complexMap (gl K p) f (VertexAlgHom.id (AuxExt Ψ μ))) n
    (F a ⊗ₜ[K] vac (𝕜 := K) (V := AuxExt Ψ μ ⊗[K] Ghosts K p)) x.1).trans ?_
  exact congrArg (fun z : A' => prod (𝕜 := K) n (z ⊗ₜ[K] vac (𝕜 := K) (V := AuxExt Ψ μ ⊗[K] Ghosts K p))
    (complexMap (gl K p) f (VertexAlgHom.id (AuxExt Ψ μ)) x.1)) (h a)

end Map

/-! ### Matter modules that are given by two homomorphisms -/

section Maps

variable {A₁ : Type*} [AddCommGroup A₁] [Module K A₁] [VertexSuperAlgebra K A₁]
  {X₁ : Currents (glForm K p (Ψ - 1 - sdim K p) 1) A₁} {N₁ : Submodule K A₁} {g : VertexAlgHom K A₁ A}

/-- If a homomorphism maps a subspace that contains the even and the odd parts of its elements onto a second subspace,
then the second subspace has the same property. -/
theorem isGradedSubspace_of_map (hN₁ : IsGradedSubspace N₁) (hgN : ∀ v ∈ N₁, g v ∈ NA)
    (hgs : ∀ v ∈ NA, ∃ u ∈ N₁, g u = v) : IsGradedSubspace NA := fun q v hv => by
  obtain ⟨u, hu, rfl⟩ := hgs v hv
  rw [← g.map_proj]
  exact hgN _ (hN₁ q u hu)

/-- If a homomorphism maps a subspace `N₁` onto a second subspace, and if the modes of a vector preserve `N₁`, then the
modes of its image preserve the second subspace. -/
theorem mem_stab_of_map (hgN : ∀ v ∈ N₁, g v ∈ NA) (hgs : ∀ v ∈ NA, ∃ u ∈ N₁, g u = v) {a : A₁} (ha : a ∈ stab N₁) :
    g a ∈ stab NA := fun n v hv => by
  obtain ⟨u, hu, rfl⟩ := hgs v hv
  rw [← g.map_prod]
  exact hgN _ (ha n u hu)

variable (hg : ∀ x, g (X₁.X x) = X.X x) (hgN : ∀ v ∈ N₁, g v ∈ NA) (hgi : ∀ v ∈ N₁, g v = 0 → v = 0)
  (hgs : ∀ v ∈ NA, ∃ u ∈ N₁, g u = v) {g' : VertexAlgHom K A₁ A'} (hg' : ∀ x, g' (X₁.X x) = X'.X x)
  (hgN' : ∀ v ∈ N₁, g' v ∈ NA') (hgi' : ∀ v ∈ N₁, g' v = 0 → v = 0) (hgs' : ∀ v ∈ NA', ∃ u ∈ N₁, g' u = v)
  (hN₁ : IsGradedSubspace N₁) (hX₁ : ∀ x, X₁.X x ∈ stab N₁) (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ) (G : Graded X)
  {μ} {c : ℤ} (hc : ∀ v, μ.casimir v = (c : K) • v)

include hg hgN hgi hgs hg' hgN' hgi' hgs' hN₁ hX₁ hΨ G hc in
/-- **Vanishing for a matter module given by two homomorphisms.** Let `g : A₁ → A` and `g' : A₁ → A'` map the currents
to the currents, and a subspace `N₁` bijectively to `NA` and `NA'`. Let `N₁` be stable under the modes of the currents
and contain the even and odd parts of its elements. If `Ψ` is irrational, the action of the currents on `A` is graded
and the Casimir operator of `μ` is an integer, then the cohomology for `NA'` vanishes in all ghost numbers `i ≠ 0`. -/
theorem subsingleton_gaugeCoeffH_of_maps {i : ℤ} (hi : i ≠ 0) : Subsingleton (gaugeCoeffH X' NA' μ i) := by
  have h := subsingleton_gaugeCoeffH hΨ G (isGradedSubspace_of_map hN₁ hgN hgs)
    (fun x => hg x ▸ mem_stab_of_map hgN hgs (hX₁ x)) hc hi
  exact ((gaugeCoeffMapEquiv μ hg' hgN' i hN₁ hX₁ hgi' hgs').symm.trans
    (gaugeCoeffMapEquiv μ hg hgN i hN₁ hX₁ hgi hgs)).injective.subsingleton

variable [Fintype J]

/-- **The cohomology in the ghost number zero for a matter module that is given by two homomorphisms**: under the
assumptions of `subsingleton_gaugeCoeffH_of_maps`, and if the basis of `μ` is finite, the cohomology with coefficients
in `NA'` is the space `homSpace X NA μ.dual` of the homomorphisms from the dual representation to `NA`. -/
def gaugeCoeffEquivOfMaps : homSpace X NA μ.dual ≃ₗ[K] gaugeCoeffH X' NA' μ 0 :=
  (gaugeCoeffEquiv hΨ G (isGradedSubspace_of_map hN₁ hgN hgs)
    (fun x => hg x ▸ mem_stab_of_map hgN hgs (hX₁ x)) hc).trans
    ((gaugeCoeffMapEquiv μ hg hgN 0 hN₁ hX₁ hgi hgs).symm.trans (gaugeCoeffMapEquiv μ hg' hgN' 0 hN₁ hX₁ hgi' hgs'))

/-- **The formula for the isomorphism**: let `Φ` be a homomorphism from the dual representation to `N₁`. The
homomorphism `g ∘ Φ` is mapped to the class of the vector `∑_j ± g'(Φ_j) ⊗ m_j ⊗ 1`. -/
theorem gaugeCoeffEquivOfMaps_apply {Φ : J → A₁} (hΦ : Φ ∈ homSpace X₁ N₁ μ.dual) :
    ∃ h, gaugeCoeffEquivOfMaps hg hgN hgi hgs hg' hgN' hgi' hgs' hN₁ hX₁ hΨ G hc (homMap μ.dual g hg hgN ⟨Φ, hΦ⟩) =
      (gaugeCoeffData X' μ).matter.coeffClass (gaugeCoeffSpace Ψ NA' μ) Set.univ 0
        ⟨lineVec Ψ μ fun j => g' (Φ j), h⟩ := by
  have hx := lineVec_mem_cocycles hΨ hN₁ hX₁ hc ⟨Φ, hΦ⟩
  -- the class `y` of the vector of `Φ` in the cohomology with coefficients in `N₁`
  set y := (gaugeCoeffData X₁ μ).matter.coeffClass (gaugeCoeffSpace Ψ N₁ μ) Set.univ 0 ⟨lineVec Ψ μ Φ, hx⟩ with hy
  have h1 : gaugeCoeffMapEquiv μ hg hgN 0 hN₁ hX₁ hgi hgs y = gaugeCoeffEquiv hΨ G (isGradedSubspace_of_map hN₁ hgN hgs)
      (fun x => hg x ▸ mem_stab_of_map hgN hgs (hX₁ x)) hc (homMap μ.dual g hg hgN ⟨Φ, hΦ⟩) := by
    rw [gaugeCoeffEquiv_apply]
    exact (gaugeCoeffMap_lineVec μ hg hgN hx).choose_spec
  obtain ⟨h2, h3⟩ := gaugeCoeffMap_lineVec μ hg' hgN' hx
  exact ⟨h2, (congrArg (gaugeCoeffMapEquiv μ hg' hgN' 0 hN₁ hX₁ hgi' hgs') ((LinearEquiv.symm_apply_eq
    (gaugeCoeffMapEquiv μ hg hgN 0 hN₁ hX₁ hgi hgs)).mpr h1.symm)).trans h3⟩

/-- **The isomorphism is an isomorphism of modules** over every even vertex algebra `C` that acts on the three matter
modules through homomorphisms `F₁ : C → A₁`, `F = g F₁` and `F' = g' F₁`. -/
theorem isHom_gaugeCoeffEquivOfMaps {C : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C]
    (F₁ : VertexAlgHom K C A₁) (hF₁ : ∀ (c : C) (x : I × I) (n : ℕ), prod (𝕜 := K) (n : ℤ) (X₁.X x) (F₁ c) = 0)
    (hs₁ : ∀ c, F₁ c ∈ stab N₁) (F : VertexAlgHom K C A)
    (hF : ∀ (c : C) (x : I × I) (n : ℕ), prod (𝕜 := K) (n : ℤ) (X.X x) (F c) = 0) (hs : ∀ c, F c ∈ stab NA)
    (F' : VertexAlgHom K C A') (hF' : ∀ (c : C) (x : I × I) (n : ℕ), prod (𝕜 := K) (n : ℤ) (X'.X x) (F' c) = 0)
    (hs' : ∀ c, F' c ∈ stab NA') (h : ∀ c, g (F₁ c) = F c) (h' : ∀ c, g' (F₁ c) = F' c) :
    letI := homModule μ.dual F hF hs
    letI := gaugeCoeffHomAct μ F' hF' hs' 0
    VertexModule.IsHom K C
      (gaugeCoeffEquivOfMaps hg hgN hgi hgs hg' hgN' hgi' hgs' hN₁ hX₁ hΨ G hc).toLinearMap := by
  let := homModule μ.dual F hF hs
  let := gaugeCoeffHomAct μ F' hF' hs' 0
  let := gaugeCoeffHomAct μ F hF hs 0
  let := gaugeCoeffHomAct μ F₁ hF₁ hs₁ 0
  have e₀ := isHom_gaugeCoeffEquiv hΨ G (isGradedSubspace_of_map hN₁ hgN hgs)
    (fun x => hg x ▸ mem_stab_of_map hgN hgs (hX₁ x)) hc F hF hs
  have e₁ : VertexModule.IsHom K C (gaugeCoeffMapEquiv μ hg hgN 0 hN₁ hX₁ hgi hgs).toLinearMap :=
    isHom_gaugeCoeffMap μ hg hgN 0 F₁ hF₁ hs₁ F hF hs h
  have e₂ : VertexModule.IsHom K C (gaugeCoeffMapEquiv μ hg' hgN' 0 hN₁ hX₁ hgi' hgs').toLinearMap :=
    isHom_gaugeCoeffMap μ hg' hgN' 0 F₁ hF₁ hs₁ F' hF' hs' h'
  exact (e₂.comp e₁.symm).comp e₀

end Maps

end W1Infinity.BRST
