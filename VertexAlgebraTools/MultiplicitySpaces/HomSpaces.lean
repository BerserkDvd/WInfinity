module

public import VertexAlgebraTools.GeneralLinear.Definition
public import VertexAlgebraTools.BRST.SubspaceCohomology
public import VertexAlgebraTools.Modules.SuperModules
public import VertexAlgebraTools.Representations.Definition
public import VertexAlgebraTools.Modules.FinitePowers

/-!
# Homomorphisms from a representation of `𝔤𝔩(M|L)` to a module of the currents

Let `A` be a vertex superalgebra with currents `X_x` of `𝔤 = 𝔤𝔩(M|L)`, let `N ⊆ A` be a subspace, and let `σ` be a
representation of `𝔤` with the basis `J`. The space `homSpace X N σ = Hom_{𝔤[t]}(σ, N)` consists of the families
`Φ = (Φ_j)_{j ∈ J}` of vectors of `N` with

    X_x₍ₙ₎Φ_j = δ_{n,0} ∑_i σ(x)_{ij} Φ_i      for all matrix units `x` and all `n ≥ 0`.

So the zero modes of the currents act on the vectors `Φ_j` as on the basis vectors of `σ`, and the positive modes
annihilate them. If `N` is stable under all modes of the currents, then such a family is the same as a homomorphism from
the Weyl module that is induced from `σ` to `N`, and `homSpace X N σ` plays the role of the multiplicity space of this
Weyl module in `N`. Let `C` be a subalgebra of the commutant of the currents that contains only even vectors and whose
modes preserve `N`. If `J` is finite, then `homSpace X N σ` is a module over `C`.

The condition contains no sign, also if `Φ` is odd, that is, if the parities of `Φ_j` and of `j` are different. The
other convention for an odd homomorphism has the sign `(-1)^{|x|}` on the right side. It gives an isomorphic space: one
multiplies the vectors `Φ_j` by `(-1)^{|j|}`.

* `mem_homSpace`: the definition.
* `homActModule`: let an even vertex algebra `C` act on the space `A`, such that its modes commute with the nonnegative
  modes of the currents and preserve `N`. If the basis `J` is finite, then `homSpace X N σ` is a module over `C`, with
  `(c₍ₙ₎Φ)_j = c₍ₙ₎Φ_j`.
* `homModule`: the special case in which the action is given by a homomorphism `f : C → A`, such that the vectors `f(c)`
  commute with the currents and their modes preserve `N`. Then `(c₍ₙ₎Φ)_j = f(c)₍ₙ₎Φ_j`.
* `homTransport`: let `θ : A' → A` be a linear map that maps a subspace `N'` to `N` and that transforms the nonnegative
  modes of currents `X'_x` in `A'` into those of the currents `X_x` on `N'`. Then `Φ ↦ θ ∘ Φ` maps `homSpace X' N' σ` to
  `homSpace X N σ`. More generally the indices of the two Lie superalgebras can differ by a bijection. The map is
  bijective if `θ` is a bijection from `N'` to `N` and the modes of the currents `X'_x` preserve `N'`
  (`homTransport_bijective`, `homTransportEquiv`), and a homomorphism of modules if `θ` commutes with the action of `C`
  (`isHom_homTransport`). The map `θ` does not have to be a homomorphism of vertex superalgebras or preserve the parity.
* `homMap`: the special case of a homomorphism `g : A → A'` of vertex superalgebras that maps the currents to the
  currents and `N` to `N'` (`homMap_injective`, `homMap_bijective`, `isHom_homMap`).

*Source.* For a simple Lie algebra and `N = V_k(μ) ⊗ L_1(ν)` these spaces are the modules `B_λ^{μ,ν}` of T. Arakawa,
T. Creutzig and A. R. Linshaw, arXiv:1801.03822, §11.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra
open GeneralLinear (gl)

variable {K : Type*} [Field K] [Algebra ℚ K] {I J : Type*} [Fintype I] [DecidableEq I] {p : I → Parity}
  {κ : InvariantForm (gl K p)} {A : Type*} [AddCommGroup A] [Module K A] [VertexSuperAlgebra K A]

/-- **The homomorphisms from a representation `σ` of `𝔤𝔩(M|L)` to the space `N`**: the families `Φ` of vectors of `N`
on which the zero modes of the currents act as on the basis vectors of `σ`, and which are annihilated by the positive
modes. The space of the homomorphisms between two representations is `GlRep.homSubmodule`. -/
def homSpace (X : AffineCurrents κ A) (N : Submodule K A) (σ : GlRep K p J) : Submodule K (J → A) where
  carrier := {Φ | (∀ j, Φ j ∈ N) ∧ ∀ (x : I × I) (n : ℕ) (j : J),
    prod (𝕜 := K) (n : ℤ) (X.X x) (Φ j) = if n = 0 then Finsupp.linearCombination K Φ (σ.act x j) else 0}
  zero_mem' := ⟨fun _ => zero_mem _, fun x n j => by simp⟩
  add_mem' := by
    rintro Φ Φ' ⟨h1, h2⟩ ⟨h1', h2'⟩
    refine ⟨fun j => add_mem (h1 j) (h1' j), fun x n j => ?_⟩
    rw [Pi.add_apply, map_add, h2, h2']
    split_ifs with h
    · simp [Finsupp.linearCombination_apply, Finsupp.sum_add]
    · rw [add_zero]
  smul_mem' := by
    rintro c Φ ⟨h1, h2⟩
    refine ⟨fun j => Submodule.smul_mem _ c (h1 j), fun x n j => ?_⟩
    rw [Pi.smul_apply, map_smul, h2]
    split_ifs with h
    · simp [Finsupp.linearCombination_apply, Finsupp.smul_sum, smul_comm c]
    · rw [smul_zero]

variable {X : AffineCurrents κ A} {N : Submodule K A} {σ : GlRep K p J}

/-- The elements of `homSpace`. -/
theorem mem_homSpace {Φ : J → A} : Φ ∈ homSpace X N σ ↔ (∀ j, Φ j ∈ N) ∧ ∀ (x : I × I) (n : ℕ) (j : J),
    prod (𝕜 := K) (n : ℤ) (X.X x) (Φ j) = if n = 0 then Finsupp.linearCombination K Φ (σ.act x j) else 0 := Iff.rfl

/-- The zero modes of the currents act on the vectors of a homomorphism by the representation. -/
theorem homSpace_zero {Φ : J → A} (h : Φ ∈ homSpace X N σ) (x : I × I) (j : J) :
    prod (𝕜 := K) 0 (X.X x) (Φ j) = Finsupp.linearCombination K Φ (σ.act x j) :=
  (h.2 x 0 j).trans (ite_eq_left rfl)

/-- The positive modes of the currents annihilate the vectors of a homomorphism. -/
theorem homSpace_pos {Φ : J → A} (h : Φ ∈ homSpace X N σ) (x : I × I) (n : ℕ) (j : J) :
    prod (𝕜 := K) ((n : ℤ) + 1) (X.X x) (Φ j) = 0 := by
  have h1 := h.2 x (n + 1) j
  rwa [ite_eq_right (Nat.succ_ne_zero n), Nat.cast_succ] at h1

/-! ### The module structure -/

/-- The image of an even vertex algebra in a vertex superalgebra is even. -/
theorem proj_even_hom {R C A : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup C] [Module R C] [VertexAlgebra R C]
    [AddCommGroup A] [Module R A] [VertexSuperAlgebra R A] (f : VertexAlgHom R C A) (c : C) :
    proj (𝕜 := R) Parity.even (f c) = f c := by rw [← f.map_proj, VertexAlgebra.proj_even_eq]

section Action

variable {C : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C] (σ) (S : VertexModule K C A)
  (h₁ : ∀ c x (m : ℤ) (n : ℕ) v,
    prod (𝕜 := K) (n : ℤ) (X.X x) (S.act m c v) = S.act m c (prod (𝕜 := K) (n : ℤ) (X.X x) v))
  (h₂ : ∀ c (m : ℤ), ∀ v ∈ N, S.act m c v ∈ N)

include h₁ h₂ in
/-- The modes of a module structure on `A` that commute with the currents and preserve `N` preserve `homSpace`. -/
theorem isSubmodule_homSpace_of_act [Finite J] : letI := S; letI := VertexModule.pi K C A J
    VertexModule.IsSubmodule K C (homSpace X N σ) := by
  intro m c Φ hΦ
  refine ⟨fun j => h₂ c m _ (hΦ.1 j), fun x n j => ?_⟩
  change prod (𝕜 := K) (n : ℤ) (X.X x) (S.act m c (Φ j)) = _
  rw [h₁, hΦ.2]
  split_ifs with h
  · rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, map_finsuppSum]
    exact Finsupp.sum_congr fun i _ => map_smul _ _ _
  · rw [map_zero]

/-- **The space of the homomorphisms as a module for a given action.** Let the even vertex algebra `C` act on the space
`A` such that its modes commute with the nonnegative modes of the currents and preserve `N`. This action does not have
to come from a homomorphism `C → A`. If the basis of `σ` is finite, then `C` acts on the homomorphisms from `σ` to `N`
by its modes on every component. The module structure is a definition and not an instance. -/
@[reducible] def homActModule [Finite J] : VertexModule K C (homSpace X N σ) :=
  letI := S
  letI := VertexModule.pi K C A J
  VertexModule.ofSubmodule (isSubmodule_homSpace_of_act σ S h₁ h₂)

/-- The action of a mode on the components of a homomorphism. -/
theorem homActModule_act [Finite J] (m : ℤ) (c : C) (Φ : homSpace X N σ) (j : J) :
    ((homActModule σ S h₁ h₂).act m c Φ).1 j = S.act m c (Φ.1 j) := rfl

end Action

section Module

variable {C : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C] (f : VertexAlgHom K C A)
  (h₁ : ∀ (c : C) (x : I × I) (n : ℕ), prod (𝕜 := K) (n : ℤ) (X.X x) (f c) = 0) (h₂ : ∀ c, f c ∈ stab N)

/-- **A vertex superalgebra is a module** over every even vertex algebra that maps to it. -/
@[reducible] def algebraModule : VertexModule K C A := (VertexSuperModule.ofHom f).toVertexModule

/-- The modes of `c` act on `A` by the modes of `f(c)`. -/
theorem algebraModule_act (n : ℤ) (c : C) (v : A) : (algebraModule f).act n c v = prod (𝕜 := K) n (f c) v := rfl

include h₁ in
/-- The modes of the vectors `f(c)` commute with the modes of the currents. -/
theorem algebraModule_commute (c : C) (x : I × I) (m n : ℤ) (v : A) : prod (𝕜 := K) n (X.X x)
    ((algebraModule f).act m c v) = (algebraModule f).act m c (prod (𝕜 := K) n (X.X x) v) := by
  rw [algebraModule_act, algebraModule_act, super_modes_comm (X.par x) (proj_even_hom f c) (h₁ c x) n m v,
    Parity.koszulSign_even_right, one_smul]

variable (σ)

include h₁ h₂ in
/-- The modes of the vectors `f(c)` preserve `homSpace`. -/
theorem isSubmodule_homSpace [Finite J] : letI := algebraModule f; letI := VertexModule.pi K C A J
    VertexModule.IsSubmodule K C (homSpace X N σ) :=
  isSubmodule_homSpace_of_act σ (algebraModule f) (fun c x m n v => algebraModule_commute f h₁ c x m n v) h₂

/-- **The space of the homomorphisms is a module** over an even vertex algebra `C` with a homomorphism `f : C → A`, if
the `f(c)` commute with the currents, their modes preserve `N` and `J` is finite. The modes act on every component. -/
@[reducible] def homModule [Finite J] : VertexModule K C (homSpace X N σ) :=
  homActModule σ (algebraModule f) (fun c x m n v => algebraModule_commute f h₁ c x m n v) h₂

/-- The action of a mode on the components of a homomorphism. -/
theorem homModule_act [Finite J] (n : ℤ) (c : C) (Φ : homSpace X N σ) (j : J) :
    ((homModule σ f h₁ h₂).act n c Φ).1 j = prod (𝕜 := K) n (f c) (Φ.1 j) := rfl

end Module

/-! ### Linear maps that are compatible with the currents -/

section Transport

variable {I' : Type*} [Fintype I'] [DecidableEq I'] {p' : I' → Parity} {κ' : InvariantForm (gl K p')} {A' : Type*}
  [AddCommGroup A'] [Module K A'] [VertexSuperAlgebra K A'] {X' : AffineCurrents κ' A'} {N' : Submodule K A'}
  {σ' : GlRep K p' J} (e : I' ≃ I) (θ : A' →ₗ[K] A) (hN : ∀ v ∈ N', θ v ∈ N)
  (hX : ∀ x (n : ℕ), ∀ v ∈ N', θ (prod (𝕜 := K) (n : ℤ) (X'.X x) v) =
    prod (𝕜 := K) (n : ℤ) (X.X (e x.1, e x.2)) (θ v))
  (hσ : ∀ x j, σ'.act x j = σ.act (e x.1, e x.2) j)

omit [Fintype I] [Fintype I'] [Algebra ℚ K] in
include hσ in
/-- The matrix units of `𝔤𝔩(I)` in terms of those of `𝔤𝔩(I')`. -/
private theorem act_symm (x : I × I) (j : J) : σ.act x j = σ'.act (e.symm x.1, e.symm x.2) j := by
  rw [hσ, e.apply_symm_apply, e.apply_symm_apply]

/-- **Transport of homomorphisms.** Let `θ : A' → A` be a linear map that maps `N'` to `N` and transforms the
nonnegative modes of the currents `X'_ab` into those of the currents `X_{e(a) e(b)}` on `N'`, for a bijection `e` of the
indices, and let the representations `σ'` and `σ` correspond to each other under `e`. Then `Φ ↦ θ ∘ Φ` maps the
homomorphisms from `σ'` to `N'` to homomorphisms from `σ` to `N`. -/
def homTransport : homSpace X' N' σ' →ₗ[K] homSpace X N σ :=
  LinearMap.restrict (θ.compLeft J) fun Φ hΦ => ⟨fun j => hN _ (hΦ.1 j), fun x n j => by
    have h := hX (e.symm x.1, e.symm x.2) n _ (hΦ.1 j)
    rw [e.apply_symm_apply, e.apply_symm_apply, hΦ.2] at h
    change prod (𝕜 := K) (n : ℤ) (X.X x) (θ (Φ j)) = _
    rw [← h, act_symm e hσ]
    split_ifs
    · rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, map_finsuppSum]
      exact Finsupp.sum_congr fun i _ => map_smul _ _ _
    · exact map_zero θ⟩

/-- The vectors of the image of a homomorphism. -/
theorem homTransport_apply (Φ : homSpace X' N' σ') (j : J) : (homTransport e θ hN hX hσ Φ).1 j = θ (Φ.1 j) := rfl

/-- If `θ` is injective on `N'`, then the map of the homomorphisms is injective. -/
theorem homTransport_injective (hθ : ∀ v ∈ N', θ v = 0 → v = 0) : Function.Injective (homTransport e θ hN hX hσ) :=
  (injective_iff_map_eq_zero _).mpr fun Φ hΦ => Subtype.ext (funext fun j =>
    hθ _ (Φ.2.1 j) (congrFun (congrArg Subtype.val hΦ) j))

variable (hθ : ∀ v ∈ N', θ v = 0 → v = 0) (hs : ∀ w ∈ N, ∃ v ∈ N', θ v = w) (hst : ∀ x, X'.X x ∈ stab N')

include hθ hs hst in
/-- **If `θ` is a bijection from `N'` to `N`**, and if the modes of the currents preserve `N'`, then the map of the
homomorphisms is bijective. -/
theorem homTransport_bijective : Function.Bijective (homTransport e θ hN hX hσ) := by
  refine ⟨homTransport_injective e θ hN hX hσ hθ, fun Ψ => ?_⟩
  choose Φ hΦ hΨ using fun j => hs _ (Ψ.2.1 j)
  refine ⟨⟨Φ, hΦ, fun x n j => sub_eq_zero.mp (hθ _ (sub_mem (hst x n _ (hΦ j)) ?_) ?_)⟩, Subtype.ext (funext hΨ)⟩
  · split_ifs
    · exact Submodule.sum_mem _ fun i _ => N'.smul_mem _ (hΦ i)
    · exact zero_mem _
  · rw [map_sub, hX x n _ (hΦ j), hΨ, Ψ.2.2, sub_eq_zero, hσ]
    split_ifs
    · rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, map_finsuppSum]
      refine Finsupp.sum_congr fun i _ => ?_
      rw [map_smul, hΨ]
    · exact (map_zero θ).symm

/-- **The isomorphism of the spaces of homomorphisms** for a linear map `θ` that is a bijection from `N'` to `N` and is
compatible with the currents, if the modes of the currents preserve `N'`. -/
def homTransportEquiv : homSpace X' N' σ' ≃ₗ[K] homSpace X N σ :=
  LinearEquiv.ofBijective _ (homTransport_bijective e θ hN hX hσ hθ hs hst)

/-- The vectors of the image of a homomorphism under the isomorphism. -/
theorem homTransportEquiv_apply (Φ : homSpace X' N' σ') (j : J) :
    (homTransportEquiv e θ hN hX hσ hθ hs hst Φ).1 j = θ (Φ.1 j) := rfl

variable {C : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C] [Finite J] (f' : VertexAlgHom K C A')
  (h₁' : ∀ (c : C) (x : I' × I') (n : ℕ), prod (𝕜 := K) (n : ℤ) (X'.X x) (f' c) = 0) (h₂' : ∀ c, f' c ∈ stab N')
  (f : VertexAlgHom K C A) (h₁ : ∀ (c : C) (x : I × I) (n : ℕ), prod (𝕜 := K) (n : ℤ) (X.X x) (f c) = 0)
  (h₂ : ∀ c, f c ∈ stab N)

/-- If `θ` commutes with the modes of the elements of an even vertex algebra `C`, then the map of the homomorphisms is a
homomorphism of modules over `C`. -/
theorem isHom_homTransport (hf : ∀ c (n : ℤ), ∀ v ∈ N', θ (prod (𝕜 := K) n (f' c) v) = prod (𝕜 := K) n (f c) (θ v)) :
    letI := homModule σ' f' h₁' h₂'
    letI := homModule σ f h₁ h₂
    VertexModule.IsHom K C (homTransport e θ hN hX hσ) := fun n c Φ =>
  Subtype.ext (funext fun j => hf c n _ (Φ.2.1 j))

end Transport

/-- **Linear maps that commute with the currents** map homomorphisms to homomorphisms. -/
theorem comp_mem_homSpace {A' : Type*} [AddCommGroup A'] [Module K A'] [VertexSuperAlgebra K A']
    {κ' : InvariantForm (gl K p)}
    {X' : AffineCurrents κ' A'} {N' : Submodule K A'} {Φ : J → A} (hΦ : Φ ∈ homSpace X N σ) (L : A →ₗ[K] A')
    (hL : ∀ (x : I × I) (n : ℕ) (v : A), prod (𝕜 := K) (n : ℤ) (X'.X x) (L v) = L (prod (𝕜 := K) (n : ℤ) (X.X x) v))
    (hN : ∀ v ∈ N, L v ∈ N') : (fun j => L (Φ j)) ∈ homSpace X' N' σ :=
  (homTransport (Equiv.refl I) L hN (fun x n v _ => (hL x n v).symm) (fun _ _ => rfl) ⟨Φ, hΦ⟩).2

/-! ### Homomorphisms of vertex superalgebras -/

section Map

variable {A' : Type*} [AddCommGroup A'] [Module K A'] [VertexSuperAlgebra K A'] {X' : AffineCurrents κ A'}
  {N' : Submodule K A'} (g : VertexAlgHom K A A') (hX : ∀ x, g (X.X x) = X'.X x) (hN : ∀ v ∈ N, g v ∈ N')

include hX in
/-- The homomorphism transforms the modes of the currents into the modes of the currents. -/
private theorem map_mode (x : I × I) (n : ℕ) (v : A) : g.toLinearMap (prod (𝕜 := K) (n : ℤ) (X.X x) v) =
    prod (𝕜 := K) (n : ℤ) (X'.X (Equiv.refl I x.1, Equiv.refl I x.2)) (g.toLinearMap v) :=
  (g.map_prod _ _ _).trans (by rw [hX]; rfl)

variable (σ)

/-- **The map of the spaces of homomorphisms** that is induced by a homomorphism of vertex superalgebras. -/
def homMap : homSpace X N σ →ₗ[K] homSpace X' N' σ :=
  homTransport (Equiv.refl I) g.toLinearMap hN (by exact fun x n v _ => map_mode g hX x n v) fun _ _ => rfl

/-- The components of the image of a homomorphism. -/
theorem homMap_apply (Φ : homSpace X N σ) (j : J) : (homMap σ g hX hN Φ).1 j = g (Φ.1 j) := rfl

/-- If `g` is injective on `N`, then `homMap` is injective. -/
theorem homMap_injective (hg : ∀ v ∈ N, g v = 0 → v = 0) : Function.Injective (homMap σ g hX hN) :=
  homTransport_injective _ _ _ _ _ hg

/-- If `g` maps `N` bijectively to `N'`, and if the modes of the currents preserve `N`, then `homMap` is bijective. -/
theorem homMap_bijective (hg : ∀ v ∈ N, g v = 0 → v = 0) (hs : ∀ w ∈ N', ∃ v ∈ N, g v = w)
    (hst : ∀ x, X.X x ∈ stab N) : Function.Bijective (homMap σ g hX hN) :=
  homTransport_bijective _ _ _ _ _ hg hs hst

/-- If `g` is compatible with homomorphisms `f` and `f'` from an even vertex algebra `C`, then `homMap` is a
homomorphism of modules over `C`. -/
theorem isHom_homMap [Finite J] {C : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C] (f : VertexAlgHom K C A)
    (h₁ : ∀ (c : C) (x : I × I) (n : ℕ), prod (𝕜 := K) (n : ℤ) (X.X x) (f c) = 0) (h₂ : ∀ c, f c ∈ stab N)
    (f' : VertexAlgHom K C A') (h₁' : ∀ (c : C) (x : I × I) (n : ℕ), prod (𝕜 := K) (n : ℤ) (X'.X x) (f' c) = 0)
    (h₂' : ∀ c, f' c ∈ stab N') (h : ∀ c, g (f c) = f' c) :
    letI := homModule σ f h₁ h₂
    letI := homModule σ f' h₁' h₂'
    VertexModule.IsHom K C (homMap σ g hX hN) :=
  isHom_homTransport _ _ _ _ _ f h₁ h₂ f' h₁' h₂' fun c n v _ => (g.map_prod n (f c) v).trans (by rw [h]; rfl)

end Map

end VertexAlgebraTools
