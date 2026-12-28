module

public import W1Infinity.BRST.SpectralFlow.Count.BlockSeparation
public import W1Infinity.BRST.SpectralFlow.Count.LetterShifts

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin

/-!
# Bounds for the dimensions of spaces of equivariant maps

The dimensions of the spaces of equivariant maps are bounded by the numbers of the elements of certain sets, for example
of sets of chains of horizontal strips. This file contains the general steps of such proofs. Except for
`DimLE.of_finrank_le_sum` they do not use that the spaces have finite dimensions. The sets need not be finite.

* `DimLE W A`: **the dimension of `W` is bounded by the set `A`.** This means that for every subspace of `W` of a finite
  dimension `d` the set `A` contains at least `d` elements. If `W` has a finite dimension, then `A` has a finite subset
  with at least `dim W` elements (`DimLE.exists_finset`).
* `DimLE.of_family`: let linear maps `G_k` map `W` to `W_k` such that only the zero vector is mapped to zero by all of
  them. If the dimension of `W_k` is bounded by the set `A_k`, for every `k`, and if the disjoint union of the sets
  `A_k` can be mapped injectively to `A`, then the dimension of `W` is bounded by `A`.

In the following statements we say that the space `W` *is bounded by the spaces* `W_k` if this conclusion holds: bounds
for the dimensions of the spaces `W_k` by sets `A_k` give a bound for the dimension of `W` by every set to which the
disjoint union of the sets `A_k` can be mapped injectively.

* `DimLE.of_isSeparation`: **the separation of a block of letters.** The equivariant maps from `σ` to `τ ⊗ F` with
  letters in `P` are bounded by the equivariant maps from `σ` to `(τ ⊗ S_b) ⊗ F` with letters in `Q`, for all `b ≥ 0`,
  where `S_b` are the polynomials of the degree `b` in the letters of the block (`IsSeparation`).
* `DimLE.of_sum`: **decomposition of the first factor.** Let `τ` be a direct sum of representations `X_ν`. The
  equivariant maps from `σ` to `τ ⊗ F` are bounded by the equivariant maps from `σ` to `X_ν ⊗ F`, for all `ν`.
* `DimLE.of_lineShift`, `DimLE.of_target`, `DimLE.of_source`: the bounds that are given by a change of the modes of the
  letters, by an isomorphism of the first factor `τ`, and by an isomorphism of the source `σ`.

*Proof of `DimLE.of_family`.* Let `U` be a subspace of `W` of finite dimension. Then finitely many of the maps `G_k` are
jointly injective on `U`. So the dimension of `U` is at most the sum of the dimensions of the images `G_k(U)` for these
`k`, and these images are subspaces of finite dimension of the spaces `W_k`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE GlRep
open scoped TensorProduct

/-! ### Bounds by sets -/

section Bounds

variable {K T : Type*} [Field K] [AddCommMonoid T] [Module K T] {W : Submodule K T} {A : Type*}

/-- **A bound for the dimension of `W` by a set `A`**: for every subspace of `W` of a finite dimension `d` the set `A`
contains at least `d` elements. -/
def DimLE (W : Submodule K T) (A : Type*) : Prop :=
  ∀ U ≤ W, Module.Finite K U → Nonempty (Fin (Module.finrank K U) ↪ A)

/-- If the space has a finite dimension `d`, then there is a finite subset of `A` with at least `d` elements. -/
theorem DimLE.exists_finset [Module.Finite K W] (h : DimLE W A) : ∃ s : Finset A, Module.finrank K W ≤ s.card := by
  obtain ⟨e⟩ := h W le_rfl inferInstance
  exact ⟨Finset.univ.map e, by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]⟩

/-- The bound for a subspace. -/
theorem DimLE.mono {W' : Submodule K T} (h : DimLE W A) (hW : W' ≤ W) : DimLE W' A :=
  fun U hU hf => h U (hU.trans hW) hf

/-- A number that is at most a finite sum of numbers which are bounded by sets is bounded by the disjoint union of these
sets. -/
private theorem nonempty_embedding {κ : Type*} [Fintype κ] {A' : κ → Type*} {d : ℕ} {d' : κ → ℕ}
    (hd : d ≤ ∑ k, d' k) (h : ∀ k, Nonempty (Fin (d' k) ↪ A' k)) {e : (Σ k, A' k) → A} (he : Function.Injective e) :
    Nonempty (Fin d ↪ A) := by
  obtain ⟨g⟩ : Nonempty (Fin d ↪ Σ k, Fin (d' k)) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, Fintype.card_sigma, Finset.sum_congr rfl fun k _ => Fintype.card_fin (d' k)]
    exact hd)
  exact ⟨(g.trans ((Function.Embedding.refl κ).sigmaMap fun k => (h k).some)).trans ⟨e, he⟩⟩

variable {κ : Type*} {T' : κ → Type*} [∀ k, AddCommMonoid (T' k)] [∀ k, Module K (T' k)]
  {W' : ∀ k, Submodule K (T' k)} {A' : κ → Type*}

/-- **A bound by jointly injective linear maps.** Let the linear maps `G k` map `W` to `W' k`, and let only the zero
vector of `W` be mapped to zero by all of them. If the dimensions of the spaces `W' k` are bounded by the sets `A' k`,
and if there is an injective map of the disjoint union of these sets to `A`, then the dimension of `W` is bounded by the
set `A`. -/
theorem DimLE.of_family (G : ∀ k, T →ₗ[K] T' k) (hG : ∀ k, ∀ f ∈ W, G k f ∈ W' k)
    (h0 : ∀ f ∈ W, (∀ k, G k f = 0) → f = 0) (h : ∀ k, DimLE (W' k) (A' k))
    (he : ∃ e : (Σ k, A' k) → A, Function.Injective e) : DimLE W A := by
  intro U hU hf
  obtain ⟨e, he⟩ := he
  -- finitely many of the maps are jointly injective on `U`
  obtain ⟨s, hs⟩ := exists_finset_injective (W := U) G fun f hf => h0 f (hU hf)
  have h1 := finrank_le_sum (W := U) (W' := fun k : s => U.map (G k)) (fun k => G k)
    (fun k f hf => Submodule.mem_map_of_mem hf) fun f hf h => hs f hf fun k hk => h ⟨k, hk⟩
  refine nonempty_embedding h1 (fun k => h k _ (Submodule.map_le_iff_le_comap.mpr fun f hf => hG k f (hU hf))
    inferInstance) (e := fun x => e ⟨x.1, x.2⟩) (he.comp ?_)
  rintro ⟨k, x⟩ ⟨k', x'⟩ h2
  obtain ⟨h3, h4⟩ := Sigma.mk.inj_iff.mp h2
  obtain rfl : k = k' := Subtype.ext h3
  exact Sigma.ext rfl h4

/-- **A bound by one injective linear map.** -/
theorem DimLE.of_map {T₁ : Type*} [AddCommMonoid T₁] [Module K T₁] {W₁ : Submodule K T₁} (G : T →ₗ[K] T₁)
    (hG : ∀ f ∈ W, G f ∈ W₁) (h0 : ∀ f ∈ W, G f = 0 → f = 0) (h : DimLE W₁ A) : DimLE W A :=
  .of_family (κ := Unit) (fun _ => G) (fun _ => hG) (fun f hf h => h0 f hf (h ())) (fun _ => h)
    ⟨fun x => x.2, fun _ _ h => Sigma.ext rfl (heq_of_eq h)⟩

/-- **A bound by an inequality for the dimensions.** Let `W` and the finitely many spaces `W' k` have finite dimensions,
and let the dimension of `W` be at most the sum of the dimensions of the `W' k`. If the dimensions of the `W' k` are
bounded by the sets `A' k`, and if there is an injective map of the disjoint union of these sets to `A`, then the
dimension of `W` is bounded by the set `A`. -/
theorem DimLE.of_finrank_le_sum [Fintype κ] [Module.Finite K W] [∀ k, Module.Finite K (W' k)]
    (hd : Module.finrank K W ≤ ∑ k, Module.finrank K (W' k)) (h : ∀ k, DimLE (W' k) (A' k))
    (he : ∃ e : (Σ k, A' k) → A, Function.Injective e) : DimLE W A := by
  intro U hU _
  obtain ⟨e, he⟩ := he
  let := Module.addCommMonoidToAddCommGroup K (M := T)
  exact nonempty_embedding ((Submodule.finrank_mono hU).trans hd) (fun k => h k _ le_rfl inferInstance) he

end Bounds

/-! ### Steps for equivariant maps -/

section Steps

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [DecidableEq I] {n : ℕ} {p : I → Parity} {J J' : Type*}
  {δ : Fin n ⊕ (I ⊕ I) → ℤ → ℤ} {P Q : Set ((Fin n ⊕ (I ⊕ I)) × ℤ)} {τ : GlRep K p J} {k : J → ℤ} {σ : GlRep K p J'}
  {w : ℤ} {A : Type*}

/-- With more letters there are more equivariant maps. -/
theorem weightMaps_mono {O : I × I → Module.End K ((J →₀ K) ⊗[K] LineFree K n p)}
    {E : Module.End K ((J →₀ K) ⊗[K] LineFree K n p)} (h : P ⊆ Q) :
    weightMaps O E (tensorIn _ (letterSpan _ P)) σ w ≤ weightMaps O E (tensorIn _ (letterSpan _ Q)) σ w := by
  rintro f ⟨h1, h2, h3⟩
  refine ⟨h1, h2, fun u => tensorIn_le (fun v z hz => tmul_mem_tensorIn v ?_) (h3 u)⟩
  refine Submodule.span_mono ?_ hz
  rintro _ ⟨l, hl, rfl⟩
  exact ⟨l, fun x hx => h (hl x hx), rfl⟩

/-- **The separation of a block of letters.** Let the maps `C b : F → S b ⊗ F` separate a block of letters from the
others (`IsSeparation`). The equivariant maps of the weight `w` from `σ` to `τ ⊗ F` with letters in `P` are bounded by
those from `σ` to `(τ ⊗ S b) ⊗ F` with letters in `Q`, for all `b`. -/
theorem DimLE.of_isSeparation {β : Type*} {B : β → Type*} {S : ∀ b, GlRep K p (B b)} {κ : ∀ b, B b → ℤ}
    {C : ∀ b, LineFree K n p →ₗ[K] (B b →₀ K) ⊗[K] LineFree K n p} (hC : IsSeparation δ P Q S κ C) {A' : β → Type*}
    (h : ∀ b, DimLE (weightMaps (lineOp n (τ.tensor (S b))) (modeEnergy n p δ fun x : J × B b => k x.1 + κ b x.2)
      (tensorIn _ (letterSpan _ Q)) σ w) (A' b)) (he : ∃ e : (Σ b, A' b) → A, Function.Injective e) :
    DimLE (weightMaps (lineOp n τ) (modeEnergy n p δ k) (tensorIn _ (letterSpan _ P)) σ w) A := by
  refine .of_family (fun b => LinearMap.compRight K (stepMap (C b))) (fun b f hf => ?_) (fun f _ hf => ?_) h he
  · have h1 := comp_mem_weightMaps (g := stepMap (C b)) (c := 0) (O' := lineOp n (τ.tensor (S b)))
      (E' := modeEnergy n p δ fun x : J × B b => k x.1 + κ b x.2) (P' := tensorIn _ (letterSpan _ Q))
      (fun x t _ => stepMap_lineOp τ (hC.lineDer b x) t) (fun t _ => by
        rw [Int.cast_zero, zero_smul, add_zero]
        exact stepMap_modeEnergy (hC.degOp b) t) (fun t ht => stepMap_mem (hC.mem b) ht) hf
    rwa [sub_zero] at h1
  · exact LinearMap.ext fun u => (eq_zero_of_stepMap hC.eq_zero fun b => LinearMap.congr_fun (hf b) u : f u = 0)

/-- **Decomposition of the first factor.** Let the representation `τ` be isomorphic to the direct sum of the
representations `X ν`, and let the operator of the weights `k` of the basis vectors of `τ` be the operator of the
weights `k' ν` plus the number `c ν` on the summand `X ν`. The equivariant maps of the weight `w` from `σ` to `τ ⊗ F`
are bounded by those of the weights `w - c ν` from `σ` to `X ν ⊗ F`, for all `ν`. -/
theorem DimLE.of_sum {N : Type*} {L : N → Type*} {X : ∀ ν, GlRep K p (L ν)} (g : (J →₀ K) ≃ₗ[K] ((Σ ν, L ν) →₀ K))
    (hg : τ.IsHom (sigma X) g) {k' : ∀ ν, L ν → ℤ} {c : N → ℤ}
    (hk : ∀ u s, g (wtOp K k u) s = (k' s.1 s.2 + c s.1 : ℤ) * g u s) {A' : N → Type*}
    (h : ∀ ν, DimLE (weightMaps (lineOp n (X ν)) (modeEnergy n p δ (k' ν)) (tensorIn _ (letterSpan _ P)) σ (w - c ν))
      (A' ν)) (he : ∃ e : (Σ ν, A' ν) → A, Function.Injective e) :
    DimLE (weightMaps (lineOp n τ) (modeEnergy n p δ k) (tensorIn _ (letterSpan _ P)) σ w) A := by
  let π : ∀ ν, (J →₀ K) →ₗ[K] (L ν →₀ K) := fun ν => sigmaProj K L ν ∘ₗ g.toLinearMap
  refine .of_family (fun ν => LinearMap.compRight K (TensorProduct.map (π ν) LinearMap.id)) (fun ν f hf => ?_)
    (fun f _ hf => LinearMap.ext fun u => ?_) h he
  · refine comp_mem_weightMaps (fun x t _ => map_lineOp ((isHom_sigmaProj X ν).comp hg) x t)
      (fun t _ => map_modeEnergy (fun u => ?_) t) (fun t ht => map_mem_tensorIn _ (fun f hf => hf) ht) hf
    ext j
    rw [Finsupp.add_apply, Finsupp.smul_apply, wtOp_apply, smul_eq_mul, ← add_mul, ← Int.cast_add]
    exact hk u ⟨ν, j⟩
  · -- a vector is zero if its projections to all summands are zero
    have h1 : TensorProduct.map g.toLinearMap LinearMap.id (f u) = 0 := eq_zero_of_tensorCoord fun ⟨ν, j⟩ => by
      have h2 : ∀ y : (J →₀ K) ⊗[K] LineFree K n p,
          tensorCoord ⟨ν, j⟩ (TensorProduct.map g.toLinearMap LinearMap.id y) =
            tensorCoord j (TensorProduct.map (π ν) LinearMap.id y) := fun y => by
        induction y using TensorProduct.inductionOn with
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul u f => rfl
      rw [h2]
      exact (congrArg (tensorCoord j) (LinearMap.congr_fun (hf ν) u)).trans (map_zero _)
    have h3 : ∀ y : (J →₀ K) ⊗[K] LineFree K n p, TensorProduct.map g.symm.toLinearMap LinearMap.id
        (TensorProduct.map g.toLinearMap LinearMap.id y) = y := fun y => by
      induction y using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul u f => simp
    rw [← h3 (f u), h1, map_zero]
    rfl

/-- **A change of the modes of the letters.** Let the change of the modes replace different letters of `P` by different
letters of `Q`, and let it preserve the weights of the letters. Then the equivariant maps with letters in `P` are
bounded by those with letters in `Q`. -/
theorem DimLE.of_lineShift {n' : ℕ} {ψ : Fin n → Fin n'} {φt : Fin n → ℤ → ℤ} {φx φy : ℤ → ℤ}
    {δ' : Fin n' ⊕ (I ⊕ I) → ℤ → ℤ} {Q : Set ((Fin n' ⊕ (I ⊕ I)) × ℤ)} (hP : ∀ x ∈ P, x.2 < 0)
    (hφ : ∀ x ∈ P, lineMode φt φx φy x.1 x.2 < 0)
    (hi : Set.InjOn (fun x : (Fin n ⊕ (I ⊕ I)) × ℤ => (lineLetter ψ x.1, lineMode φt φx φy x.1 x.2)) P)
    (hδ : ∀ a m, m < 0 → lineMode φt φx φy a m < 0 → δ' (lineLetter ψ a) (lineMode φt φx φy a m) = δ a m)
    (hPQ : ∀ x ∈ P, (lineLetter ψ x.1, lineMode φt φx φy x.1 x.2) ∈ Q)
    (h : DimLE (weightMaps (lineOp n' τ) (modeEnergy n' p δ' k) (tensorIn _ (letterSpan _ Q)) σ w) A) :
    DimLE (weightMaps (lineOp n τ) (modeEnergy n p δ k) (tensorIn _ (letterSpan _ P)) σ w) A :=
  .of_map (LinearMap.compRight K (TensorProduct.map LinearMap.id (lineShift K p ψ φt φx φy)))
    (fun _ hf => lineShift_mem_weightMaps hP hδ (fun x hx _ => hPQ x hx) hf)
    (fun _ hf h0 => eq_zero_of_lineShift hP hφ hi hf.2.2 h0) h

/-- **An isomorphism of the first factor of the target.** Let `g` be an isomorphism from the representation `τ` to `τ'`
that preserves the weights of the vectors. The equivariant maps to `τ ⊗ F` are bounded by the equivariant maps to
`τ' ⊗ F`. -/
theorem DimLE.of_target {J₁ : Type*} {τ' : GlRep K p J₁} {k' : J₁ → ℤ} (g : (J →₀ K) ≃ₗ[K] (J₁ →₀ K))
    (hg : τ.IsHom τ' g) (hk : ∀ u, g (wtOp K k u) = wtOp K k' (g u))
    (h : DimLE (weightMaps (lineOp n τ') (modeEnergy n p δ k') (tensorIn _ (letterSpan _ P)) σ w) A) :
    DimLE (weightMaps (lineOp n τ) (modeEnergy n p δ k) (tensorIn _ (letterSpan _ P)) σ w) A := by
  refine .of_map (LinearMap.compRight K (TensorProduct.map g.toLinearMap LinearMap.id)) (fun f hf => ?_)
    (fun f _ h0 => LinearMap.ext fun u => ?_) h
  · have h1 := comp_mem_weightMaps (c := 0) (E' := modeEnergy n p δ k') (P' := tensorIn _ (letterSpan _ P))
      (fun x t _ => map_lineOp hg x t) (fun t _ => map_modeEnergy (fun u => by
        rw [Int.cast_zero, zero_smul, add_zero]; exact hk u) t) (fun t ht => map_mem_tensorIn _ (fun f hf => hf) ht) hf
    rwa [sub_zero] at h1
  · have h1 : ∀ y : (J →₀ K) ⊗[K] LineFree K n p, TensorProduct.map g.symm.toLinearMap LinearMap.id
        (TensorProduct.map g.toLinearMap LinearMap.id y) = y := fun y => by
      induction y using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul u f => simp
    have h2 : TensorProduct.map g.toLinearMap LinearMap.id (f u) = 0 := LinearMap.congr_fun h0 u
    rw [← h1 (f u), h2, map_zero]
    rfl

omit [Algebra ℚ K] in
/-- **An isomorphism of the source.** Let `g` be an isomorphism from a representation `σ'` to `σ`. The equivariant maps
from `σ` are bounded by the equivariant maps from `σ'`. -/
theorem DimLE.of_source {T : Type*} [AddCommGroup T] [Module K T] {O : I × I → Module.End K T} {E : Module.End K T}
    {S : Submodule K T} {J'' : Type*} {σ' : GlRep K p J''} (g : (J'' →₀ K) ≃ₗ[K] (J' →₀ K))
    (hg : ∀ x u, g (σ'.op x u) = σ.op x (g u)) (h : DimLE (weightMaps O E S σ' w) A) :
    DimLE (weightMaps O E S σ w) A := by
  refine .of_map (LinearMap.lcomp K _ g.toLinearMap) (fun f hf => comp_mem_weightMaps' hg hf) (fun f _ hf => ?_) h
  refine LinearMap.ext fun u => ?_
  have h1 : f (g (g.symm u)) = 0 := LinearMap.congr_fun hf (g.symm u)
  rwa [g.apply_symm_apply] at h1

end Steps

end W1Infinity.BRST
