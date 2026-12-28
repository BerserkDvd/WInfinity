module

public import W1Infinity.BRST.LineOperators.LeadingTerms.HomWeights

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# Leading maps onto all equivariant maps

Let `X` be currents of `𝔤𝔩(M|L)` in a vertex superalgebra, let `N` be a subspace, and let `σ` be a representation of
`𝔤𝔩(M|L)`. A leading map `θ` from `N` to `τ ⊗ F` (`HomWeights`) embeds the space `homSpace X N σ` of the homomorphisms
from `σ` to `N` in the space of the equivariant maps from `σ` to `τ ⊗ F`. This file contains two criteria for this
embedding to be bijective.

* `lineFamilies n τ σ`: the space of the equivariant maps from `σ` to `τ ⊗ F`. The equivariant maps of the weight `w`
  form the subspace `lineInv n τ k σ w`. If the basis of `σ` is finite and the action on `τ` preserves the weights
  `k j`, then the sum of these subspaces is the whole space (`iSup_lineInv`).
* `exists_mem_homSpace_of_singular`: let `θ` be an equivariant linear map from `N` to an arbitrary space that is
  injective on the singular vectors of `N`. Every equivariant family of values of `θ` on singular vectors belongs to a
  homomorphism.
* `IsLeadingMap.homMap`: the map `Φ ↦ θ ∘ Φ` from the homomorphisms to the equivariant maps. It is injective
  (`IsLeadingMap.homMap_injective`).
* `IsLeadingMap.homMap_bijective`: **if every element of `τ ⊗ F` is the value of `θ` on a singular vector of `N`, then
  this map is bijective.** Here and in the next statement `N` is supposed to be stable under the modes of the currents.
* `IsLeadingMap.homLeading_bijective`: **a criterion that uses dimensions.** Let the action of the currents be graded
  and of an irrational level, let `E` be a weight operator on `N` (`IsWeightOperator`), and let the bases of `τ` and `σ`
  be finite. Let `ι` be an equivariant linear map from `τ ⊗ F` to `N` that preserves the weights, such that no vector
  `ι(z)` with `z ≠ 0` is a combination of vectors `X_x₍ₘ₎u` with `m < 0`. Then the map `Φ ↦ θ ∘ Φ` is a bijection from
  the homomorphisms of the weight `w` to the equivariant maps of the weight `w`.
* `IsLeadingMap.homLeading_bijective_of_homMap`, `IsLeadingMap.homMap_bijective_of_homLeading`: the relation between
  the statements with and without weights. `IsLeadingMap.exists_mem_homSpace`: if the map `Φ ↦ θ ∘ Φ` is surjective,
  then every equivariant map `Φ₀` has the form `(Φ₀)_j = θ(Φ_j)`.

*Proofs.* For the first criterion let `Φ₀` be an equivariant map from `σ` to `τ ⊗ F`. Choose singular vectors `Φ_j` of
`N` with `θ(Φ_j) = (Φ₀)_j`. The zero modes of the currents map singular vectors to singular vectors, and `θ` is
equivariant and injective on the singular vectors. So the vectors `Φ_j` transform as the basis vectors of `σ`. It is
not necessary to choose the vectors `Φ_j` in an equivariant way. For the second criterion let `P` be the projection to
the singular vectors along the images of the creation modes (`singularProj`). The map `Φ₀ ↦ P ∘ ι ∘ Φ₀` is an injective
linear map from the equivariant maps of the weight `w` to the homomorphisms of the weight `w`. There is also an
injective map in the other direction, and the spaces have finite dimensions, so both maps are bijective.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open Cohomology (Currents Form IsShift stab)
open Cohomology.GlSuper (gl glForm Graded)
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [DecidableEq I] {p : I → Parity} {J J' : Type*} {n : ℕ}

/-! ### Equivariant maps -/

section Families

variable {T : Type*} [AddCommGroup T] [Module K T]

omit [Algebra ℚ K] in
/-- **Equivariant families.** Let `O x` be operators on a space `T` for the matrix units `x` of `𝔤𝔩(M|L)`. An element of
this space is a family `Φ` of vectors of `T`, indexed by the basis of a representation `σ`, with
`O_x Φ_j = ∑_i σ(x)_{ij} Φ_i` for all `x`. -/
def equivariantFamilies (O : I × I → Module.End K T) (σ : GlRep K p J') : Submodule K (J' → T) where
  carrier := {Φ | ∀ x j, O x (Φ j) = Finsupp.linearCombination K Φ (σ.act x j)}
  zero_mem' x j := by simp
  add_mem' {Φ Φ'} h h' x j := by
    rw [Pi.add_apply, map_add, h, h']
    simp [Finsupp.linearCombination_apply, Finsupp.sum_add]
  smul_mem' c Φ h x j := by
    rw [Pi.smul_apply, map_smul, h]
    simp [Finsupp.linearCombination_apply, Finsupp.smul_sum, smul_comm c]

omit [Algebra ℚ K] in
/-- The space of the equivariant families is an additive group. -/
instance (O : I × I → Module.End K T) (σ : GlRep K p J') : AddCommGroup (equivariantFamilies O σ) :=
  Submodule.addCommGroup _

variable (n) (τ : GlRep K p J) (σ : GlRep K p J')

/-- **The equivariant maps from a representation `σ` of `𝔤𝔩(M|L)` to `τ ⊗ F`**, where `F` is the algebra of the
letters `t_k₍₋ᵢ₎`, `x_a₍₋ᵢ₎`, `y_a₍₋ᵢ₎`. An element is a family `Φ` of vectors in `τ ⊗ F`, indexed by the basis of
`σ`, with `E_x Φ_j = ∑_i σ(x)_{ij} Φ_i` for all matrix units `x`. The spaces `lineInv n τ k σ w` consist of the
equivariant maps of the weight `w`. -/
abbrev lineFamilies := equivariantFamilies (T := (J →₀ K) ⊗[K] LineFree K n p) (lineOp n τ) σ

variable {n τ σ}

/-- The equivariant maps of the weight `w` are equivariant maps. -/
theorem lineInv_le {k : J → ℤ} (w : ℤ) : lineInv n τ k σ w ≤ lineFamilies n τ σ := fun _ h => h.1

end Families

/-! ### The weights of the equivariant maps -/

section Weights

/-- The action of `𝔤𝔩(M|L)` on the algebra of the letters preserves the weights. -/
theorem lineDer_energy (x : I × I) (v : LineFree K n p) :
    lineDer K n p x ((lineWeight K n p).energy v) = (lineWeight K n p).energy (lineDer K n p x v) := by
  have hdeg : ∀ (g : Fin n ⊕ (I ⊕ I)) (m : ℤ), ∀ c ∈ (lineAct K n p x g).support,
      (lineWeight K n p).deg c m = (lineWeight K n p).deg g m := by
    classical
    intro g m c hc
    rcases g with i | a | a
    · exact absurd hc (Finset.notMem_empty _)
    · change c ∈ (if x.1 = a then _ else (0 : (Fin n ⊕ (I ⊕ I)) →₀ K)).support at hc
      split_ifs at hc
      · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul hc))]; rfl
      · exact absurd hc (Finset.notMem_empty _)
    · change c ∈ (if x.2 = a then _ else (0 : (Fin n ⊕ (I ⊕ I)) →₀ K)).support at hc
      split_ifs at hc
      · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hc)]; rfl
      · exact absurd hc (Finset.notMem_empty _)
  refine Voa.linearMap_ext (f := lineDer K n p x ∘ₗ (lineWeight K n p).energy)
    (g := (lineWeight K n p).energy ∘ₗ lineDer K n p x) ?_ (fun g m v _ hv => ?_) v
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, Weight.energy_vac, lineDer_vac, map_zero, map_zero]
  · have hv' : lineDer K n p x ((lineWeight K n p).energy v) = (lineWeight K n p).energy (lineDer K n p x v) := hv
    have h1 : (lineWeight K n p).energy (Finsupp.linearCombination K (fun c => Voa.op _ c m v) (lineAct K n p x g)) =
        ((lineWeight K n p).deg g m : K) • Finsupp.linearCombination K (fun c => Voa.op _ c m v) (lineAct K n p x g) +
          Finsupp.linearCombination K (fun c => Voa.op _ c m ((lineWeight K n p).energy v)) (lineAct K n p x g) := by
      rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, map_finsuppSum, Finsupp.smul_sum,
        ← Finsupp.sum_add]
      refine Finsupp.sum_congr fun c hc => ?_
      rw [map_smul, Weight.energy_op, hdeg g m c hc, smul_add, smul_comm]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Weight.energy_op, map_add, map_smul, lineDer_op, lineDer_op,
      map_add, map_smul, Weight.energy_op, h1, hv']
    module

omit [Algebra ℚ K] [DecidableEq I] in
/-- The operator that multiplies the basis vectors by integers commutes with a linear map that preserves these
integers. -/
private theorem wtOp_comm {k : J → ℤ} {f : Module.End K (J →₀ K)}
    (hf : ∀ j, ∀ i ∈ (f (Finsupp.single j 1)).support, k i = k j) (u : J →₀ K) :
    wtOp K k (f u) = f (wtOp K k u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add u v hu hv => simp only [map_add, hu, hv]
  | single j c =>
    have h1 : (Finsupp.single j c : J →₀ K) = c • Finsupp.single j 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have h2 : wtOp K k (Finsupp.single j 1) = (k j : K) • Finsupp.single j 1 := by
      rw [wtOp, Finsupp.linearCombination_single, one_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1, map_smul, map_smul, map_smul, map_smul, h2, map_smul]
    congr 1
    ext i
    rw [wtOp_apply, Finsupp.smul_apply, smul_eq_mul]
    by_cases hi : f (Finsupp.single j 1) i = 0
    · rw [hi, mul_zero, mul_zero]
    · rw [hf j i (Finsupp.mem_support_iff.mpr hi)]

variable {τ : GlRep K p J} {k : J → ℤ} (hk : ∀ x j, ∀ i ∈ (τ.act x j).support, k i = k j)
include hk

/-- **The action of `𝔤𝔩(M|L)` on `τ ⊗ F` preserves the weights**, if the action on `τ` preserves the weights `k j`. -/
theorem lineEnergy_lineOp (x : I × I) (z : (J →₀ K) ⊗[K] LineFree K n p) :
    lineEnergy n p k (lineOp n τ x z) = lineOp n τ x (lineEnergy n p k z) := by
  induction z using TensorProduct.inductionOn with
  | add z z' h h' => rw [map_add, map_add, map_add, map_add, h, h']
  | tmul u f =>
    have h1 : wtOp K k (τ.op x u) = τ.op x (wtOp K k u) := wtOp_comm (fun j i hi => hk x j i (by
      rwa [τ.op_single, one_smul] at hi)) u
    have h2 : ∀ q, wtOp K k (τ.signOp q u) = τ.signOp q (wtOp K k u) := fun q => wtOp_comm (fun j i hi => by
      rw [τ.signOp_single] at hi
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hi)]) u
    rw [lineOp_tmul, map_add, lineEnergy_tmul, lineEnergy_tmul, lineEnergy_tmul, map_add, lineOp_tmul, lineOp_tmul,
      h1, h2, lineDer_energy]
    abel

/-- **Every equivariant map is a sum of equivariant maps of definite weights**, if the basis of `σ` is finite. -/
theorem iSup_lineInv [Finite J'] (σ : GlRep K p J') : ⨆ w : ℤ, lineInv n τ k σ w = lineFamilies n τ σ := by
  have : CharZero K := algebraRat.charZero K
  refine le_antisymm (iSup_le fun w => lineInv_le w) ?_
  have hE : ⨆ w : ℤ, Module.End.eigenspace (M := (J →₀ K) ⊗[K] LineFree K n p) (lineEnergy n p k) (w : K) = ⊤ := by
    refine eq_top_iff.mpr fun z _ => ?_
    induction z using TensorProduct.inductionOn with
    | add z z' h h' => exact add_mem (h Submodule.mem_top) (h' Submodule.mem_top)
    | tmul u f =>
      induction u using Finsupp.induction_linear with
      | zero => rw [TensorProduct.zero_tmul]; exact zero_mem _
      | add u v hu hv => rw [TensorProduct.add_tmul]; exact add_mem (hu Submodule.mem_top) (hv Submodule.mem_top)
      | single j c =>
        have hf : f ∈ ⨆ m, (lineWeight K n p).wtSpace m := (lineWeight K n p).iSup_wtSpace ▸ Submodule.mem_top
        refine (iSup_le fun m f hf => ?_ : ⨆ m, (lineWeight K n p).wtSpace m ≤ (⨆ w : ℤ, Module.End.eigenspace
          (M := (J →₀ K) ⊗[K] LineFree K n p) (lineEnergy n p k) (w : K)).comap
            (TensorProduct.mk K _ (LineFree K n p) (Finsupp.single j c))) hf
        refine Submodule.mem_iSup_of_mem (k j + m) (Module.End.mem_eigenspace_iff.mpr ?_)
        change lineEnergy n p k (Finsupp.single j c ⊗ₜ f) = _ • (Finsupp.single j c ⊗ₜ[K] f)
        have h0 : wtOp K k (Finsupp.single j c) = (k j : K) • Finsupp.single j c := by
          rw [wtOp, Finsupp.linearCombination_single, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul,
            smul_eq_mul, mul_comm]
        rw [lineEnergy_tmul, (Weight.mem_wtSpace _).mp hf, h0, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
          ← add_smul]
        push_cast
        rfl
  refine (le_iSup_eigenfamilies (S := lineFamilies n τ σ) (fun _ _ _ => hE ▸ Submodule.mem_top)
    fun Φ hΦ x j => ?_).trans (iSup_mono fun w Φ hΦ =>
      ⟨hΦ.1, fun j => Module.End.mem_eigenspace_iff.mp (hΦ.2 j trivial)⟩)
  change lineOp n τ x (lineEnergy n p k (Φ j)) = Finsupp.linearCombination K (fun j => lineEnergy n p k (Φ j)) _
  rw [← lineEnergy_lineOp hk, hΦ x j, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, map_finsuppSum]
  exact Finsupp.sum_congr fun i _ => map_smul _ _ _

end Weights

/-! ### Homomorphisms with given leading terms -/

section Lift

variable [Fintype I] {A : Type*} [AddCommGroup A] [Module K A] [VertexSuperAlgebra K A] {κ : Form (gl K p)}
  {X : Currents κ A} {N : Submodule K A} {T : Type*} [AddCommGroup T] [Module K T] {O : I × I → Module.End K T}

/-- **Homomorphisms with given leading terms.** Let `N` be a subspace that is stable under the modes of the currents of
`𝔤𝔩(M|L)`, and let `θ` be a linear map from `N` to a space `T` with operators `O_x` for the matrix units. Suppose that
`θ` commutes with the matrix units and that it is injective on the singular vectors of `N`. Let `Φ₀` be an equivariant
family of vectors of `T` that are the values of `θ` on singular vectors of `N`. Then there is a homomorphism `Φ` from
`σ` to `N` with `θ(Φ_j) = (Φ₀)_j`. -/
theorem exists_mem_homSpace_of_singular (hN : ∀ x, X.X x ∈ stab N) {θ : A →ₗ[K] T}
    (hO : ∀ x, ∀ v ∈ N, θ (prod (𝕜 := K) 0 (X.X x) v) = O x (θ v))
    (h0 : ∀ v ∈ N, v ∈ singularVectors X → θ v = 0 → v = 0) {σ : GlRep K p J'} {Φ₀ : J' → T}
    (hΦ₀ : Φ₀ ∈ equivariantFamilies O σ) (hv : ∀ j, ∃ v ∈ N, v ∈ singularVectors X ∧ θ v = Φ₀ j) :
    ∃ Φ ∈ homSpace X N σ, ∀ j, θ (Φ j) = Φ₀ j := by
  choose Φ h1 h2 h3 using hv
  have h4 := fun j => mem_singularVectors.mp (h2 j)
  refine ⟨Φ, ⟨h1, fun x m j => ?_⟩, h3⟩
  rcases m with _ | m
  · -- the difference of the two sides is a singular vector in the kernel of `θ`
    have h5 : Finsupp.linearCombination K Φ (σ.act x j) ∈ N ⊓ singularVectors X := Submodule.finsuppSum_mem _ _ _ _
      fun i _ => Submodule.smul_mem _ _ ⟨h1 i, h2 i⟩
    rw [ite_eq_left rfl, Nat.cast_zero]
    refine sub_eq_zero.mp (h0 _ (sub_mem (hN x 0 _ (h1 j)) h5.1) (sub_mem (mem_singularVectors.mpr
      (zero_singular x (h4 j))) h5.2) ?_)
    rw [map_sub, hO _ _ (h1 j), h3, hΦ₀ x j, map_linComb, sub_eq_zero]
    simp only [h3]
  · rw [ite_eq_right (Nat.succ_ne_zero m), Nat.cast_succ]
    exact h4 j x m

end Lift

/-! ### Leading maps that are bijective on the homomorphisms -/

section Leading

variable [Fintype I] {A : Type*} [AddCommGroup A] [Module K A] [VertexSuperAlgebra K A] {κ : Form (gl K p)}
  {X : Currents κ A} {N : Submodule K A} {E : Module.End K A} {τ : GlRep K p J} {k : J → ℤ}
  {θ : A →ₗ[K] (J →₀ K) ⊗[K] LineFree K n p} (h : IsLeadingMap X N E τ k θ) (σ : GlRep K p J')
include h

/-- **The map of the homomorphisms to the equivariant maps** that is given by a leading map `θ`. The components of the
image of `Φ` are the vectors `θ(Φ_j)`. -/
def IsLeadingMap.homMap : homSpace X N σ →ₗ[K] lineFamilies n τ σ where
  toFun Φ := ⟨fun j => θ (Φ.1 j), fun x j => by
    rw [← h.zeroMode _ (Φ.2.1 j), homSpace_zero Φ.2, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
      map_finsuppSum]
    exact Finsupp.sum_congr fun i _ => map_smul _ _ _⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add θ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => map_smul θ _ _)

/-- The components of the image of a homomorphism. -/
theorem IsLeadingMap.homMap_apply (Φ : homSpace X N σ) (j : J') : (h.homMap σ Φ).1 j = θ (Φ.1 j) := rfl

/-- **The map of the homomorphisms to the equivariant maps is injective.** -/
theorem IsLeadingMap.homMap_injective : Function.Injective (h.homMap σ) :=
  (injective_iff_map_eq_zero _).mpr fun Φ hΦ => Subtype.ext (funext fun j => h.eq_zero _ (Φ.2.1 j)
    (mem_singularVectors.mpr fun a n => homSpace_pos Φ.2 a n j) (congrFun (congrArg Subtype.val hΦ) j))

/-- An equivariant map whose values are values of the leading map on singular vectors of `N` belongs to the image. -/
private theorem exists_of_forall (hN : ∀ x, X.X x ∈ stab N) {Φ₀ : J' → (J →₀ K) ⊗[K] LineFree K n p}
    (hΦ₀ : Φ₀ ∈ lineFamilies n τ σ) (hv : ∀ j, ∃ v ∈ N, v ∈ singularVectors X ∧ θ v = Φ₀ j) :
    ∃ Φ : homSpace X N σ, ∀ j, θ (Φ.1 j) = Φ₀ j := by
  obtain ⟨Φ, h1, h2⟩ := exists_mem_homSpace_of_singular hN (fun x v hv => h.zeroMode v hv x) h.eq_zero hΦ₀ hv
  exact ⟨⟨Φ, h1⟩, h2⟩

/-- **Leading maps onto `τ ⊗ F`.** Let the subspace `N` be stable under the modes of the currents, and let every element
of `τ ⊗ F` be the value of the leading map `θ` on a singular vector of `N`. Then the map `Φ ↦ θ ∘ Φ` from the
homomorphisms to the equivariant maps is bijective. -/
theorem IsLeadingMap.homMap_bijective (hN : ∀ x, X.X x ∈ stab N) (hθ : ∀ z, ∃ v ∈ N, v ∈ singularVectors X ∧ θ v = z) :
    Function.Bijective (h.homMap σ) := by
  refine ⟨h.homMap_injective σ, fun Φ₀ => ?_⟩
  obtain ⟨Φ, hΦ⟩ := exists_of_forall h σ hN Φ₀.2 fun j => hθ _
  exact ⟨Φ, Subtype.ext (funext hΦ)⟩

/-- If the map from the homomorphisms to the equivariant maps is surjective, then for every equivariant map `Φ₀` there
is a homomorphism `Φ` with `θ(Φ_j) = (Φ₀)_j`. -/
theorem IsLeadingMap.exists_mem_homSpace (hs : Function.Surjective (h.homMap σ))
    {Φ₀ : J' → (J →₀ K) ⊗[K] LineFree K n p} (hΦ₀ : Φ₀ ∈ lineFamilies n τ σ) :
    ∃ Φ ∈ homSpace X N σ, ∀ j, θ (Φ j) = Φ₀ j := by
  obtain ⟨Φ, hΦ⟩ := hs ⟨Φ₀, hΦ₀⟩
  exact ⟨Φ.1, Φ.2, fun j => congrFun (congrArg Subtype.val hΦ) j⟩

/-- If the map from the homomorphisms to the equivariant maps is bijective, then the maps of the spaces of the weight
`w` are bijective. Here `E` is a weight operator on `N` in the sense of `IsWeightOperator`. -/
theorem IsLeadingMap.homLeading_bijective_of_homMap (hE : IsWeightOperator X N E) (hb : Function.Bijective (h.homMap σ))
    (w : ℤ) : Function.Bijective (h.homLeading σ w) := by
  refine ⟨h.homLeading_injective σ w, fun Φ₀ => ?_⟩
  obtain ⟨Φ, hΦ⟩ := hb.2 ⟨Φ₀.1, Φ₀.2.1⟩
  have h1 : ∀ j, θ (Φ.1 j) = Φ₀.1 j := fun j => congrFun (congrArg Subtype.val hΦ) j
  -- the vectors `E Φ_j - w Φ_j` are singular vectors in the kernel of the leading map
  refine ⟨⟨Φ, fun j => sub_eq_zero.mp (h.eq_zero _ (sub_mem (hE.mem _ (Φ.2.1 j)) (N.smul_mem _ (Φ.2.1 j)))
    (sub_mem (mem_singularVectors.mpr fun a m => ?_) (Submodule.smul_mem _ _ (mem_singularVectors.mpr fun a m =>
      homSpace_pos Φ.2 a m j))) ?_)⟩, Subtype.ext (funext h1)⟩
  · have h2 := hE.comm a ((m : ℤ) + 1) (Φ.1 j)
    rwa [homSpace_pos Φ.2, map_zero, smul_zero, sub_zero, eq_comm] at h2
  · rw [map_sub, map_smul, h.energy _ (Φ.2.1 j), h1, Φ₀.2.2 j, sub_self]

/-- If the maps of the spaces of the weight `w` are bijective for all `w`, then the map from the homomorphisms to the
equivariant maps is bijective. It is assumed that the basis of `σ` is finite and that the action on `τ` preserves the
weights `k j`. -/
theorem IsLeadingMap.homMap_bijective_of_homLeading [Finite J'] (hk : ∀ x j, ∀ i ∈ (τ.act x j).support, k i = k j)
    (hb : ∀ w, Function.Bijective (h.homLeading σ w)) : Function.Bijective (h.homMap σ) := by
  refine ⟨h.homMap_injective σ, fun Φ₀ => ?_⟩
  have h1 : lineFamilies n τ σ ≤ (LinearMap.range (h.homMap σ)).map (lineFamilies n τ σ).subtype := by
    refine (iSup_lineInv hk σ).ge.trans (iSup_le fun w Φ₀ hΦ₀ => ?_)
    obtain ⟨Φ, hΦ⟩ := (hb w).2 ⟨Φ₀, hΦ₀⟩
    exact ⟨h.homMap σ Φ.1, ⟨Φ.1, rfl⟩, congrArg Subtype.val hΦ⟩
  obtain ⟨_, ⟨Φ, rfl⟩, hΦ⟩ := h1 Φ₀.2
  exact ⟨Φ, Subtype.ext hΦ⟩

omit h [Algebra ℚ K] [Fintype I] in
/-- If there are injective linear maps in both directions between two subspaces of finite dimension, then these maps are
bijective. -/
private theorem bijective_of_injective {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {P : Submodule K V} {Q : Submodule K W} [Module.Finite K P] [Module.Finite K Q] {f : P →ₗ[K] Q} {g : Q →ₗ[K] P}
    (hf : Function.Injective f) (hg : Function.Injective g) : Function.Bijective f :=
  ⟨hf, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm
    (LinearMap.finrank_le_finrank_of_injective hf) (LinearMap.finrank_le_finrank_of_injective hg))).mp hf⟩

/-- **A criterion for bijectivity.** Let `ι` be an equivariant linear map from `τ ⊗ F` to `N` that preserves the
weights, such that no element `ι(z)` with `z ≠ 0` is a combination of vectors `X_x₍ₘ₎u` with `m < 0`. Let the level of
the currents be irrational, let the algebra be graded with respect to the currents (`Graded`), let `N` be stable under
the modes of the currents, let `E` be a weight operator on `N` in the sense of `IsWeightOperator`, and let the bases of
`τ` and `σ` be finite. If there is a leading map, then it gives bijective maps of the spaces of the weight `w`.

*Proof.* The projection to the singular vectors gives an injective map in the other direction, so the two spaces have
the same finite dimension. -/
theorem IsLeadingMap.homLeading_bijective [Finite J] [Finite J'] {Ψ : K} (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ)
    (hs : IsShift κ (glForm K p (2 * Ψ) 0)) (G : Graded X) (hN : ∀ x, X.X x ∈ stab N) (hE : IsWeightOperator X N E)
    {ι : (J →₀ K) ⊗[K] LineFree K n p →ₗ[K] A} (h1 : ∀ z, ι z ∈ N)
    (h2 : ∀ x z, prod (𝕜 := K) 0 (X.X x) (ι z) = ι (lineOp n τ x z)) (h3 : ∀ z, E (ι z) = ι (lineEnergy n p k z))
    (h4 : ∀ z, ι z ∈ creationImage X → z = 0) (w : ℤ) : Function.Bijective (h.homLeading σ w) := by
  have hc := isCompl_singularVectors hΨ hs G
  have := h.finite_homWeight σ w
  -- the map in the other direction
  let R : lineInv n τ k σ w →ₗ[K] homWeight X N σ E w :=
    { toFun := fun Φ => ⟨⟨fun j => singularProj X (ι (Φ.1 j)), singularProj_mem_homSpace hΨ hs G hN (fun j => h1 _)
        fun x j => by
          rw [h2, Φ.2.1 x j, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, map_finsuppSum]
          exact Finsupp.sum_congr fun i _ => map_smul _ _ _⟩, fun j => by
        change E (singularProj X (ι (Φ.1 j))) = _ • singularProj X (ι (Φ.1 j))
        rw [singularProj_energy hc (c := fun _ m => -(m : K)) (fun a m v => by
          rw [hE.comm]; module), h3, Φ.2.2 j, map_smul, map_smul]⟩
      map_add' := fun Φ Φ' => Subtype.ext (Subtype.ext (funext fun j => by
        change singularProj X (ι (Φ.1 j + Φ'.1 j)) = singularProj X (ι (Φ.1 j)) + singularProj X (ι (Φ'.1 j))
        rw [map_add, map_add]))
      map_smul' := fun c Φ => Subtype.ext (Subtype.ext (funext fun j => by
        change singularProj X (ι (c • Φ.1 j)) = c • singularProj X (ι (Φ.1 j))
        rw [map_smul, map_smul])) }
  have hR : Function.Injective R := (injective_iff_map_eq_zero R).mpr fun Φ hΦ => Subtype.ext (funext fun j =>
    h4 _ ((singularProj_eq_zero_iff hc).mp (congrFun (congrArg (fun Φ => Φ.1.1) hΦ) j)))
  exact bijective_of_injective (V := homSpace X N σ) (W := J' → (J →₀ K) ⊗[K] LineFree K n p)
    (P := homWeight X N σ E w) (Q := lineInv n τ k σ w) (f := h.homLeading σ w) (g := R)
    (h.homLeading_injective σ w) hR

end Leading

end W1Infinity.BRST
