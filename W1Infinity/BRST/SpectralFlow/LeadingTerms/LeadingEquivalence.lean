module

public import W1Infinity.BRST.LineOperators.LeadingTerms.LineLift
public import W1Infinity.BRST.LineOperators.Count.EquivariantMaps

/-!
# Homomorphisms of a given weight and equivariant maps

Let `X` be currents of `𝔤𝔩(M|L)` in a vertex superalgebra `A`, let `N` be a subspace that is stable under their modes,
and let `E` be a weight operator for `N` (`HomWeights`). Let `θ` be a linear map from `A` to a space `T` with operators
`O_x` for the matrix units `x` and with an operator `E'`, and let `P` be a subspace of `T`.

* `nonempty_homWeight_equiv`: suppose that `θ` maps `N` to `P`, that it commutes with the matrix units and with the
  operators `E` and `E'` on `N`, and that it maps the singular vectors of `N` bijectively onto `P`. **Then the
  homomorphisms of the weight `w` from a representation `σ` to `N` correspond to the equivariant maps of the weight `w`
  from `σ` to `P`.** A homomorphism `Φ` corresponds to the linear map `u ↦ ∑_j u_j θ(Φ_j)`.

*Proof.* The vectors `Φ_j` of a homomorphism are singular, so the map is injective. Let `f` be an equivariant map of the
weight `w`. Let `Φ_j` be the singular vector of `N` with `θ(Φ_j) = f(j)`. The zero modes of the currents and the
operator `E` map singular vectors to singular vectors. So the vectors `X_x₍₀₎Φ_j - ∑_i σ(x)_{ij} Φ_i` and `EΦ_j - wΦ_j`
are singular vectors of `N`, and `θ` maps them to zero. Therefore they are zero.

The files `HomWeights` and `LineLift` contain this statement for the space `P = ρ ⊗ F` of all polynomials in the letters
`t_k₍₋ᵢ₎`, `x_a₍₋ᵢ₎`, `y_a₍₋ᵢ₎` with the weights `lineWeight`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open Cohomology (Currents Form stab)
open Cohomology.GlSuper (gl)

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {p : I → Parity} {J' : Type*}
  {A : Type*} [AddCommGroup A] [Module K A] [VertexSuperAlgebra K A] {κ : Form (gl K p)} {X : Currents κ A}
  {N : Submodule K A} {E : Module.End K A} {T : Type*} [AddCommGroup T] [Module K T] {O : I × I → Module.End K T}
  {E' : Module.End K T} {P : Submodule K T}

/-- **The homomorphisms of the weight `w` correspond to the equivariant maps of the weight `w`.** Let `N` be a subspace
of `A` that is stable under the modes of the currents of `𝔤𝔩(M|L)`, with a weight operator `E`. Let `T` be a space with
operators `O_x` for the matrix units and with an operator `E'` for the weight, and let `θ : A → T` be a linear map that
maps `N` to the subspace `P` of `T`. If `θ` is compatible with these operators on `N`, and if it maps the singular
vectors of `N` bijectively onto `P`, then the homomorphisms `Φ` of the weight `w` from a representation `σ` to `N`
correspond to the equivariant maps of the weight `w` from `σ` to `P`, by the map `Φ ↦ θ ∘ Φ`. -/
theorem nonempty_homWeight_equiv (hE : IsWeightOperator X N E) (hN : ∀ x, X.X x ∈ stab N) {θ : A →ₗ[K] T}
    (hP : ∀ v ∈ N, θ v ∈ P) (hO : ∀ x, ∀ v ∈ N, θ (prod (𝕜 := K) 0 (X.X x) v) = O x (θ v))
    (hE' : ∀ v ∈ N, θ (E v) = E' (θ v)) (h0 : ∀ v ∈ N, v ∈ singularVectors X → θ v = 0 → v = 0)
    (h1 : ∀ z ∈ P, ∃ v ∈ N, v ∈ singularVectors X ∧ θ v = z) (σ : GlRep K p J') (w : ℤ) :
    Nonempty (homWeight X N σ E w ≃ₗ[K] weightMaps O E' P σ w) := by
  -- the map `Φ ↦ θ ∘ Φ`
  have hmem : ∀ Φ : homWeight X N σ E w,
      Finsupp.linearCombination K (fun j => θ (Φ.1.1 j)) ∈ weightMaps O E' P σ w := fun Φ => by
    have h2 : (fun j => θ (Φ.1.1 j)) ∈ weightFamilies O E' σ w := by
      refine ⟨fun x j => ?_, fun j => ?_⟩
      · rw [← hO x _ (Φ.1.2.1 j), homSpace_zero Φ.1.2, map_linComb]
      · rw [← hE' _ (Φ.1.2.1 j), Φ.2 j, map_smul]
    obtain ⟨h3, h4, -⟩ := mem_weightFamilies_iff.mp h2
    refine ⟨h3, h4, fun u => ?_⟩
    rw [Finsupp.linearCombination_apply]
    exact Submodule.finsuppSum_mem _ _ _ _ fun j _ => Submodule.smul_mem _ _ (hP _ (Φ.1.2.1 j))
  let G : homWeight X N σ E w →ₗ[K] weightMaps O E' P σ w := LinearMap.codRestrict _
    ((Finsupp.llift T K K J').toLinearMap ∘ₗ θ.compLeft J' ∘ₗ (homSpace X N σ).subtype ∘ₗ
      (homWeight X N σ E w).subtype) hmem
  have hG : ∀ Φ j, (G Φ).1 (Finsupp.single j 1) = θ (Φ.1.1 j) := fun Φ j => by
    change Finsupp.linearCombination K (fun j => θ (Φ.1.1 j)) (Finsupp.single j 1) = _
    rw [Finsupp.linearCombination_single, one_smul]
  refine ⟨LinearEquiv.ofBijective G ⟨fun Φ Φ' hΦ => ?_, fun f => ?_⟩⟩
  · -- the map is injective
    have hs := (Φ.1 - Φ'.1).2
    refine Subtype.ext (Subtype.ext (funext fun j => sub_eq_zero.mp (h0 _ (hs.1 j)
      (mem_singularVectors.mpr fun a n => homSpace_pos hs a n j) ?_)))
    refine (map_sub θ _ _).trans (sub_eq_zero.mpr ?_)
    rw [← hG, ← hG, hΦ]
  · -- the map is surjective: choose singular vectors with the given images
    obtain ⟨h2, h3, h4⟩ := f.2
    obtain ⟨Φ, h10, h7⟩ := exists_mem_homSpace_of_singular hN hO h0 (σ := σ) (Φ₀ := fun j => f.1 (Finsupp.single j 1))
      (fun x j => by
        rw [← h2, GlRep.op_single, one_smul]
        refine (LinearMap.congr_fun (f := Finsupp.linearCombination K fun j => f.1 (Finsupp.single j 1)) (g := f.1)
          (Finsupp.lhom_ext' fun j => LinearMap.ext_ring ?_) (σ.act x j)).symm
        rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single,
          one_smul]) fun j => h1 _ (h4 _)
    have h5 := h10.1
    have h6 : ∀ j, Φ j ∈ singularVectors X := fun j => mem_singularVectors.mpr fun a n => homSpace_pos h10 a n j
    have h11 : (⟨Φ, h10⟩ : homSpace X N σ) ∈ homWeight X N σ E w := fun j => by
      refine sub_eq_zero.mp (h0 _ (sub_mem (hE.mem _ (h5 j)) (Submodule.smul_mem _ _ (h5 j)))
        (mem_singularVectors.mpr fun a n => ?_) ?_)
      · have h12 := hE.comm a ((n : ℤ) + 1) (Φ j)
        rw [mem_singularVectors.mp (h6 j), map_zero, smul_zero, sub_zero] at h12
        rw [map_sub, map_smul, ← h12, mem_singularVectors.mp (h6 j), smul_zero, sub_zero]
      · rw [map_sub, hE' _ (h5 j), map_smul]
        change E' (θ (Φ j)) - _ • θ (Φ j) = 0
        rw [h7, h3, sub_self]
    refine ⟨⟨⟨Φ, h10⟩, h11⟩, Subtype.ext (Finsupp.lhom_ext' fun j => LinearMap.ext_ring ?_)⟩
    change (G ⟨⟨Φ, h10⟩, h11⟩).1 (Finsupp.single j 1) = f.1 (Finsupp.single j 1)
    rw [hG]
    exact h7 j

end W1Infinity.BRST
