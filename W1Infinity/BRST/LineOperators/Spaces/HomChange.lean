module

public import W1Infinity.BRST.LineOperators.Spaces.HomSpace

/-!
# Homomorphisms and maps of representations

Let `X` be currents of `𝔤𝔩(M|L)` in a vertex superalgebra `A`, and let `N ⊆ A` be a subspace. An element `Φ` of
`homSpace X N σ` is a family `(Φ_j)` of vectors of `N`, labelled by the basis of the representation `σ`. It extends to a
linear map from the space of `σ` to `N`, `∑ c_j j ↦ ∑ c_j Φ_j`.

* `mem_homSpace_iff_linear`: the condition on `Φ` in terms of this linear map. The zero modes of the currents act on the
  image as the matrix units on `σ`, and the positive modes annihilate the image.
* `homPull`: a linear map `g` from the space of `σ` to the space of `σ'` that commutes with the matrix units defines the
  linear map `Φ ↦ Φ ∘ g` from `homSpace X N σ'` to `homSpace X N σ`. If the bases of `σ` and `σ'` are finite, it is a
  homomorphism of modules over every even vertex algebra that acts on these spaces as in `homModule` (`isHom_homPull`).
* `homPullEquiv`: **isomorphic representations have isomorphic spaces of homomorphisms.** For finite bases this is an
  isomorphism of modules (`isHom_homPullEquiv`). The parities of the representations do not occur in the statement.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact
open Cohomology (Currents Form stab)
open Cohomology.GlSuper (gl)

variable {K : Type*} [Field K] [Algebra ℚ K] {I J J' : Type*} [Fintype I] [DecidableEq I] {p : I → Parity}
  {κ : Form (gl K p)} {A : Type*} [AddCommGroup A] [Module K A] [VertexSuperAlgebra K A] {X : Currents κ A}
  {N : Submodule K A} {σ : GlRep K p J} {σ' : GlRep K p J'}

omit [Fintype I] [Algebra ℚ K] [VertexSuperAlgebra K A] in
/-- The action of a matrix unit, in terms of the linear extension of a family. -/
private theorem lift_op (Φ : J → A) (x : I × I) (v : J →₀ K) : Finsupp.linearCombination K Φ (σ.op x v) =
    Finsupp.linearCombination K (fun j => Finsupp.linearCombination K Φ (σ.act x j)) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | single j c => rw [σ.op_single, map_smul, Finsupp.linearCombination_single]

omit [Fintype I] in
/-- The mode of a vector on the linear extension of a family. -/
private theorem prod_lift (a : A) (n : ℤ) (Φ : J → A) (v : J →₀ K) :
    prod (𝕜 := K) n a (Finsupp.linearCombination K Φ v) =
      Finsupp.linearCombination K (fun j => prod (𝕜 := K) n a (Φ j)) v := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, map_finsuppSum]
  exact Finsupp.sum_congr fun j _ => map_smul _ _ _

/-- **Homomorphisms as linear maps.** A family `Φ` belongs to `homSpace X N σ` if and only if its linear extension maps
the space of `σ` to `N`, the zero modes of the currents act on the image as the matrix units on `σ`, and the positive
modes annihilate the image. -/
theorem mem_homSpace_iff_linear {Φ : J → A} : Φ ∈ homSpace X N σ ↔
    (∀ v, Finsupp.linearCombination K Φ v ∈ N) ∧
      (∀ (x : I × I) (v : J →₀ K), prod (𝕜 := K) 0 (X.X x) (Finsupp.linearCombination K Φ v) =
        Finsupp.linearCombination K Φ (σ.op x v)) ∧
      ∀ (x : I × I) (n : ℕ) (v : J →₀ K),
        prod (𝕜 := K) ((n : ℤ) + 1) (X.X x) (Finsupp.linearCombination K Φ v) = 0 := by
  constructor
  · intro h
    refine ⟨fun v => ?_, fun x v => ?_, fun x n v => ?_⟩
    · rw [Finsupp.linearCombination_apply]
      exact Submodule.finsuppSum_mem _ _ _ _ fun j _ => N.smul_mem _ (h.1 j)
    · rw [prod_lift, lift_op]
      exact congrArg (fun F => Finsupp.linearCombination K F v) (funext fun j => homSpace_zero h x j)
    · rw [prod_lift, Finsupp.linearCombination_apply]
      exact Finset.sum_eq_zero fun j _ => by dsimp only; rw [homSpace_pos h x n j, smul_zero]
  · rintro ⟨h1, h2, h3⟩
    have h4 : ∀ j, Finsupp.linearCombination K Φ (Finsupp.single j 1) = Φ j := fun j => by
      rw [Finsupp.linearCombination_single, one_smul]
    refine ⟨fun j => h4 j ▸ h1 _, fun x n j => ?_⟩
    rcases n with _ | n
    · have h5 := h2 x (Finsupp.single j 1)
      rwa [h4, σ.op_single, one_smul] at h5
    · have h5 := h3 x n (Finsupp.single j 1)
      rwa [h4] at h5

/-! ### Composition with maps of representations -/

variable (X N) in
/-- **The composition with a map of representations**: let `g` be a linear map from the space of `σ` to the space of
`σ'` that commutes with the matrix units. A homomorphism `Φ` from `σ'` to `N` defines the homomorphism `Φ ∘ g` from `σ`
to `N`. -/
def homPull (g : (J →₀ K) →ₗ[K] (J' →₀ K)) (hg : ∀ x v, g (σ.op x v) = σ'.op x (g v)) :
    homSpace X N σ' →ₗ[K] homSpace X N σ where
  toFun Φ := ⟨fun j => Finsupp.linearCombination K Φ.1 (g (Finsupp.single j 1)), by
    have h : ∀ v, Finsupp.linearCombination K
        (fun j => Finsupp.linearCombination K Φ.1 (g (Finsupp.single j 1))) v =
          Finsupp.linearCombination K Φ.1 (g v) := fun v => by
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | single j c =>
        rw [Finsupp.linearCombination_single, ← map_smul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    obtain ⟨h1, h2, h3⟩ := mem_homSpace_iff_linear.mp Φ.2
    refine mem_homSpace_iff_linear.mpr ⟨fun v => ?_, fun x v => ?_, fun x n v => ?_⟩
    · rw [h]; exact h1 _
    · rw [h, h, h2, hg]
    · rw [h, h3]⟩
  map_add' Φ Ψ := Subtype.ext (funext fun j => by
    change Finsupp.linearCombination K (Φ.1 + Ψ.1) _ = _
    rw [Finsupp.linearCombination_apply]
    simp only [Pi.add_apply, smul_add, Finsupp.sum_add]
    rfl)
  map_smul' c Φ := Subtype.ext (funext fun j => by
    change Finsupp.linearCombination K (c • Φ.1) _ = c • Finsupp.linearCombination K Φ.1 _
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.smul_sum]
    exact Finsupp.sum_congr fun i _ => smul_comm _ _ _)

variable {g : (J →₀ K) →ₗ[K] (J' →₀ K)} (hg : ∀ x v, g (σ.op x v) = σ'.op x (g v))

/-- The vectors of the composition. -/
theorem homPull_apply (Φ : homSpace X N σ') (j : J) :
    (homPull X N g hg Φ).1 j = Finsupp.linearCombination K Φ.1 (g (Finsupp.single j 1)) := rfl

/-- The linear extension of the composition. -/
theorem linearCombination_homPull (Φ : homSpace X N σ') (v : J →₀ K) :
    Finsupp.linearCombination K (homPull X N g hg Φ).1 v = Finsupp.linearCombination K Φ.1 (g v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | single j c =>
    rw [Finsupp.linearCombination_single, homPull_apply, ← map_smul, ← map_smul, Finsupp.smul_single, smul_eq_mul,
      mul_one]

variable (X N) in
/-- **Isomorphic representations have isomorphic spaces of homomorphisms**: a linear isomorphism `e` from the space of
`σ` to the space of `σ'` that commutes with the matrix units defines the isomorphism `Φ ↦ Φ ∘ e` from `homSpace X N σ'`
to `homSpace X N σ`. -/
def homPullEquiv (e : (J →₀ K) ≃ₗ[K] (J' →₀ K)) (he : ∀ x v, e (σ.op x v) = σ'.op x (e v)) :
    homSpace X N σ' ≃ₗ[K] homSpace X N σ :=
  have he' : ∀ x v, e.symm (σ'.op x v) = σ.op x (e.symm v) := fun x v => e.injective (by
    rw [e.apply_symm_apply, he, e.apply_symm_apply])
  LinearEquiv.ofLinearMap (homPull X N e.toLinearMap he) (homPull X N e.symm.toLinearMap he')
    (LinearMap.ext fun Φ => Subtype.ext (funext fun j => by
      refine (linearCombination_homPull he' Φ _).trans ?_
      change Finsupp.linearCombination K Φ.1 (e.symm (e _)) = _
      rw [e.symm_apply_apply, Finsupp.linearCombination_single, one_smul]
      rfl))
    (LinearMap.ext fun Φ => Subtype.ext (funext fun j => by
      refine (linearCombination_homPull he Φ _).trans ?_
      change Finsupp.linearCombination K Φ.1 (e (e.symm _)) = _
      rw [e.apply_symm_apply, Finsupp.linearCombination_single, one_smul]
      rfl))

/-- The vectors of the image of a homomorphism under the isomorphism. -/
theorem homPullEquiv_apply (e : (J →₀ K) ≃ₗ[K] (J' →₀ K)) (he : ∀ x v, e (σ.op x v) = σ'.op x (e v))
    (Φ : homSpace X N σ') (j : J) :
    (homPullEquiv X N e he Φ).1 j = Finsupp.linearCombination K Φ.1 (e (Finsupp.single j 1)) := rfl

/-! ### The module structures -/

variable {C : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C] (f : VertexAlgHom K C A)
  (h₁ : ∀ (c : C) (x : I × I) (n : ℕ), prod (𝕜 := K) (n : ℤ) (X.X x) (f c) = 0) (h₂ : ∀ c, f c ∈ stab N)
  [Finite J] [Finite J']

/-- **The composition with a map of representations is a homomorphism of modules** over every even vertex algebra that
acts on the spaces of the homomorphisms. -/
theorem isHom_homPull : letI := homModule σ' f h₁ h₂; letI := homModule σ f h₁ h₂
    VertexModule.IsHom K C (homPull X N g hg) := fun n c Φ => Subtype.ext (funext fun j =>
  (prod_lift (f c) n Φ.1 (g (Finsupp.single j 1))).symm)

/-- The isomorphism for isomorphic representations is a homomorphism of modules. -/
theorem isHom_homPullEquiv (e : (J →₀ K) ≃ₗ[K] (J' →₀ K)) (he : ∀ x v, e (σ.op x v) = σ'.op x (e v)) :
    letI := homModule σ' f h₁ h₂; letI := homModule σ f h₁ h₂
    VertexModule.IsHom K C (homPullEquiv X N e he).toLinearMap := isHom_homPull (g := e.toLinearMap) he f h₁ h₂

end W1Infinity.BRST
