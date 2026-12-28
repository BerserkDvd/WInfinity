module

public import W1Infinity.BRST.LineOperators.LeadingTerms.HookLift
public import W1Infinity.BRST.LineOperators.LeadingTerms.InvariantHoms
public import W1Infinity.BRST.LineOperators.LeadingTerms.MatterLift

import W1Infinity.BRST.LineOperators.Weights.LineLevels
import Mathlib.Algebra.CharP.Algebra

/-!
# The line spaces are not zero

Let `Ψ` be irrational. Let `σ` be a representation of `𝔤𝔩(M|L)` of contravariant type `m`, and let `ρ` be a
representation of contravariant type `l` of `𝔤𝔩(M|L)`, if `N = M`, or of `𝔤𝔩(M+n|L)`, if `N = M + n`. This file shows
that the line spaces with these labels are not zero.

* `matterLine_ne_bot`, `hookLine_ne_bot`: **the line spaces are not zero.**

For the comparison of the line spaces for different numbers of indices one needs a more precise statement. Let
`e : I₀ → I` be an injective map to the index set of `𝔤𝔩(M|L)`, and let `f : J₀ → J` be the inclusion of the basis
vectors of `ρ` whose weights vanish for all indices `a ∉ e(I₀)`. The linear map `lineRestr` from `ρ ⊗ F` to the
corresponding space for `I₀` and `J₀` sets the other basis vectors and the letters `x_a`, `y_a` with `a ∉ e(I₀)` equal
to zero.

* `exists_matter_family`, `exists_hook_family`: suppose that the diagrams `l` and `m` belong to the hooks for the
  smaller index set `I₀`. There is an equivariant map `Φ` from `σ` to `ρ ⊗ F` such that the restriction of `Φ_j` is
  not zero for every basis vector `j` of `σ` whose weights vanish for all indices `a ∉ e(I₀)`. There are such basis
  vectors.
* `exists_matterLine_lineRestr_ne_zero`, `exists_hookLine_lineRestr_ne_zero`: **there is an element `Φ` of the line
  space for which the leading parts `θ(Φ_j)` have this property.**

*Proof.* The statements on equivariant maps are the theorem `exists_equivariant_family`. For `N = M + n` the
restriction of `ρ` to `𝔤𝔩(M|L)` contains a representation of contravariant type `l'`, where `l'` is the diagram `l`
without the first `n` rows (`IsContravariant.exists_subrep_restrict`), and `l'` belongs to the hook for `I₀`. Every
equivariant map is the leading part of an element of the line space (`MatterLift`, `HookLift`). For the first
statement take `I₀ = I`. The hook conditions are satisfied for all representations of contravariant type.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA LinearOPE
open Hook (Row rowParity innerRep hookLine hookLeading exists_hookLine_hookLeading_eq)
open scoped TensorProduct

universe u

variable {K : Type*} [Field K] [Algebra ℚ K] {I I₀ : Type u} [Fintype I] [DecidableEq I] [Fintype I₀] {p : I → Parity}
  {p₀ : I₀ → Parity} {J J₀ J' : Type*} {e : I₀ → I} {f : J₀ → J} (he : Function.Injective e) (hf : Function.Injective f)
  (hp : ∀ a, p (e a) = p₀ a) {l m : YoungDiagram}

/-! ### The case `N = M` -/

section Matter

variable {ρ : GlRep K p J} (hfr : ∀ j, j ∈ Set.range f ↔ ∀ a, a ∉ Set.range e → ρ.wt j a = 0)
  (hρ : ρ.IsContravariant l) {σ : GlRep K p J'} (hσ : σ.IsContravariant m) (hl : InHook p₀ l) (hm : InHook p₀ m)
include hfr hρ hσ hl hm

/-- **Equivariant maps with a nonzero restriction, `N = M`.** Let `ρ` and `σ` be representations of `𝔤𝔩(M|L)` of
contravariant types `l` and `m`, where the diagrams `l` and `m` belong to the hook for the index set `I₀`. Let the image
of `f : J₀ → J` consist of the basis vectors of `ρ` whose weights vanish for all indices outside of `e(I₀)`. Then there
is an equivariant map `Φ` from `σ` to `ρ ⊗ F` with the following property. For every basis vector `j` of `σ` whose
weights vanish for all indices outside of `e(I₀)` the restriction of `Φ_j` to `I₀` and `J₀` is not zero, and there are
such basis vectors. -/
theorem exists_matter_family : ∃ Φ ∈ lineFamilies 0 ρ σ, (∃ j, ∀ a, a ∉ Set.range e → σ.wt j a = 0) ∧
    ∀ j, (∀ a, a ∉ Set.range e → σ.wt j a = 0) → lineRestr he hf hp (Φ j) ≠ 0 :=
  exists_equivariant_family he hf hp hfr hρ (ι := LinearMap.id) (fun _ _ => rfl) Function.injective_id hσ hl hm 0

variable {Ψ : K} (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ)
include hΨ

/-- **Elements of the line space whose leading part has a nonzero restriction, `N = M`.** Let `Ψ` be irrational. Under
the assumptions of `exists_matter_family` there is an element `Φ` of the line space with the labels `ρ` and `σ` with
the following property. For every basis vector `j` of `σ` whose weights vanish for all indices outside of `e(I₀)` the
restriction of the leading part `θ(Φ_j)` to `I₀` and `J₀` is not zero, and there are such basis vectors. -/
theorem exists_matterLine_lineRestr_ne_zero : ∃ Φ ∈ matterLine Ψ ρ σ,
    (∃ j, ∀ a, a ∉ Set.range e → σ.wt j a = 0) ∧ ∀ j, (∀ a, a ∉ Set.range e → σ.wt j a = 0) →
      lineRestr he hf hp (matterLeading Ψ ρ (Φ j)) ≠ 0 := by
  have : CharZero K := algebraRat.charZero K
  have := hρ.finite
  have := hσ.finite
  obtain ⟨Φ₀, h1, h2, h3⟩ := exists_matter_family he hf hp hfr hρ hσ hl hm
  obtain ⟨Φ, hΦ, h4⟩ := exists_matterLine_matterLeading_eq ρ σ hΨ h1
  exact ⟨Φ, hΦ, h2, fun j hj => by rw [h4]; exact h3 j hj⟩

end Matter

/-- **The line spaces for `N = M` are not zero.** Let `Ψ` be irrational, and let `ρ` and `σ` be representations of
`𝔤𝔩(M|L)` of contravariant type. Then there is a nonzero homomorphism from `σ` to the matter module `V^Ψ_ρ ⊗ Sb`. -/
theorem matterLine_ne_bot {Ψ : K} (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ) {ρ : GlRep K p J} (hρ : ρ.IsContravariant l)
    {σ : GlRep K p J'} (hσ : σ.IsContravariant m) : matterLine Ψ ρ σ ≠ ⊥ := by
  obtain ⟨Φ, hΦ, ⟨j, hj⟩, h⟩ := exists_matterLine_lineRestr_ne_zero (e := id) (f := id) Function.injective_id
    Function.injective_id (fun _ => rfl) (fun j => ⟨fun _ a ha => absurd ⟨a, rfl⟩ ha, fun _ => ⟨j, rfl⟩⟩) hρ hσ
    hρ.inHook hσ.inHook hΨ
  intro h0
  rw [h0, Submodule.mem_bot] at hΦ
  refine h j hj ?_
  rw [hΦ, Pi.zero_apply, map_zero, map_zero]

/-! ### The case `N = M + n` -/

section Hook

variable {n : ℕ}

omit [Field K] [Algebra ℚ K] [Fintype I] [DecidableEq I] in
/-- If the diagram `l` belongs to the hook for `𝔤𝔩(M+n|L)`, then the diagram without the first `n` rows belongs to the
hook for `𝔤𝔩(M|L)`. -/
private theorem inHook_innerPart_rowParity (h : InHook (rowParity (n := n) p₀) l) :
    InHook p₀ (innerPart l n 0) := fun h' => by
  rw [InHook, (count_rowParity p₀ n).1, (count_rowParity p₀ n).2] at h
  exact h (mem_innerPart.mp h')

variable {ρ : GlRep K (rowParity (n := n) p) J}
  (hfr : ∀ j, j ∈ Set.range f ↔ ∀ a, a ∉ Set.range e → ρ.wt j (.inr a) = 0) (hρ : ρ.IsContravariant l)
  {σ : GlRep K p J'} (hσ : σ.IsContravariant m) (hl : InHook (rowParity (n := n) p₀) l) (hm : InHook p₀ m)
include hfr hρ hσ hl hm

/-- **Equivariant maps with a nonzero restriction, `N = M + n`.** Let `ρ` be a representation of `𝔤𝔩(M+n|L)` of
contravariant type `l`, and let `σ` be a representation of `𝔤𝔩(M|L)` of contravariant type `m`. Let `e : I₀ → I` be an
injective map to the index set of `𝔤𝔩(M|L)` such that `l` belongs to the hook for the `n` rows of the block together
with `I₀`, and `m` belongs to the hook for `I₀`. Let the image of `f : J₀ → J` consist of the basis vectors of `ρ`
whose weights vanish for all indices of `I` outside of `e(I₀)`. Then there is an equivariant map `Φ` from `σ` to
`ρ ⊗ F` with the following property. For every basis vector `j` of `σ` whose weights vanish for all indices outside of
`e(I₀)` the restriction of `Φ_j` to `I₀` and `J₀` is not zero, and there are such basis vectors. -/
theorem exists_hook_family : ∃ Φ ∈ lineFamilies n (innerRep ρ) σ, (∃ j, ∀ a, a ∉ Set.range e → σ.wt j a = 0) ∧
    ∀ j, (∀ a, a ∉ Set.range e → σ.wt j a = 0) → lineRestr he hf hp (Φ j) ≠ 0 := by
  have : CharZero K := algebraRat.charZero K
  -- the restriction of `ρ` contains a representation whose diagram is `l` without the first `n` rows
  obtain ⟨d, ρ₀, ι, h1, h2, h3⟩ := hρ.exists_subrep_restrict (e := (Sum.inr : I → Row n I)) Sum.inr_injective
    fun r hr => by
      rcases r with i | a
      · exact absurd (show Parity.even = Parity.odd from hr) (by decide)
      · exact ⟨a, rfl⟩
  have h4 : Fintype.card (Row n I) - Fintype.card I = n := by rw [Fintype.card_sum, Fintype.card_fin]; omega
  rw [h4] at h1
  exact exists_equivariant_family he hf hp (τ := innerRep ρ) hfr h1 h2.map_op h3 hσ (inHook_innerPart_rowParity hl)
    hm n

variable (q : Fin n) {Ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ)
include hΨ

/-- **Elements of the line space whose leading part has a nonzero restriction, `N = M + n`.** Let `Ψ` be irrational.
Under the assumptions of `exists_hook_family` there is an element `Φ` of the line space with the labels `ρ` and `σ`
with the following property. For every basis vector `j` of `σ` whose weights vanish for all indices outside of `e(I₀)`
the restriction of the leading part `θ(Φ_j)` to `I₀` and `J₀` is not zero, and there are such basis vectors. -/
theorem exists_hookLine_lineRestr_ne_zero : ∃ Φ ∈ hookLine q Ψ ρ σ, (∃ j, ∀ a, a ∉ Set.range e → σ.wt j a = 0) ∧
    ∀ j, (∀ a, a ∉ Set.range e → σ.wt j a = 0) → lineRestr he hf hp (hookLeading q Ψ ρ (Φ j)) ≠ 0 := by
  have : CharZero K := algebraRat.charZero K
  have := hρ.finite
  obtain ⟨Φ₀, h1, h2, h3⟩ := exists_hook_family he hf hp hfr hρ hσ hl hm
  obtain ⟨Φ, hΦ, h4⟩ := exists_hookLine_hookLeading_eq q ρ σ hΨ h1
  exact ⟨Φ, hΦ, h2, fun j hj => by rw [h4]; exact h3 j hj⟩

end Hook

/-- **The line spaces for `N = M + n` are not zero.** Let `Ψ` be irrational, and let `ρ` and `σ` be representations of
`𝔤𝔩(M+n|L)` and of `𝔤𝔩(M|L)` of contravariant type. Then there is a nonzero homomorphism from `σ` to the space of the
closed vectors of the Weyl module of `ρ`. -/
theorem hookLine_ne_bot {n : ℕ} (q : Fin n) {Ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ)
    {ρ : GlRep K (rowParity (n := n) p) J} (hρ : ρ.IsContravariant l) {σ : GlRep K p J'} (hσ : σ.IsContravariant m) :
    hookLine q Ψ ρ σ ≠ ⊥ := by
  obtain ⟨Φ, hΦ, ⟨j, hj⟩, h⟩ := exists_hookLine_lineRestr_ne_zero (e := id) (f := id) Function.injective_id
    Function.injective_id (fun _ => rfl) (fun j => ⟨fun _ a ha => absurd ⟨a, rfl⟩ ha, fun _ => ⟨j, rfl⟩⟩) hρ hσ
    hρ.inHook hσ.inHook q hΨ
  intro h0
  rw [h0, Submodule.mem_bot] at hΦ
  refine h j hj ?_
  rw [hΦ, Pi.zero_apply, map_zero, map_zero]

end W1Infinity.BRST
