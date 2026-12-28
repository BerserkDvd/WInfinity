module

public import W1Infinity.BRST.LineOperators.OddElement.OddNonvanishing
public import W1Infinity.BRST.SpectralFlow.Count.FlowNonvanishing
public import W1Infinity.BRST.SpectralFlow.OddElement.FlowOddLeading

/-!
# Homomorphisms between line spaces with a flow for different numbers of indices

Let `n ≥ 1`, let `Ψ` be irrational, and let `g` be a flow of the Drinfeld–Sokolov reduction that vanishes on the column
`q` of the rows of `I`. Let `U(M, L)` be the line space `flowLine q g Ψ ρ σ` for representations `ρ` of `𝔤𝔩(M+n|L)` and
`σ` of `𝔤𝔩(M|L)` of the contravariant types `l` and `m`. The algebra `W_{1+∞}` acts on it by a homomorphism to the coset
that maps `J`, `T`, `V` to the explicit fields `hookField`. This file contains the following result.

* `exists_flowLine_hom_ne_zero`: **there is a homomorphism `F ≠ 0` of modules of `W_{1+∞}` from `U(M+k, L+k)` to
  `U(M, L)`** for all `k ≥ 0`, all sets of indices, and all representations of the contravariant types `l` and `m`.

For the zero flow this is `exists_hookLine_hom_ne_zero`. The condition on the flow is natural: for `k ≥ 1` the larger
set of indices contains even indices, and then the flows that are considered here vanish on the column `q` (`IsFlow`).
The steps of the proof are the following statements.

* `exists_flow_family`: let `F'` consist of the polynomials in the letters `flowModes`. There is an equivariant map `Φ₀`
  from `σ` to `ρ ⊗ F'` for which the vectors `(Φ₀)_s` are different from zero after the restriction to a smaller index
  set, for all basis vectors `s` of `σ` whose weights are zero for all other indices.
* `exists_flowLine_flowLeading_eq`: every such map `Φ₀` consists of the leading terms of an element of the line space.
  This is a case of the general statement `exists_mem_homSpace_of_singular`.
* `flowOddReduction_ne_zero_of_isContravariant`: so the reduction of the line spaces by the odd nilpotent element
  `∑_t E_{i_t o_t}` is not zero.

*Proof.* The result on equivariant maps is known for the letters `t_s₍₋ᵢ₎`, `x_a₍₋ᵢ₎`, `y_a₍₋ᵢ₎` with all `i ≥ 1`
(`exists_hook_family`). Let `γ_s = g(s) + s`, and let `N` be a number with `γ_s ≤ N` for all `s`. The replacement of
`t_s₍₋ᵢ₎` by `t_s₍₋₍N-γ_s+i₎₎` and of `x_a₍₋ᵢ₎` by `x_a₍₋₍N+i+1₎₎` maps these letters injectively to letters in
`flowModes`. For `g(q) = 0` this is the map `fillMap` of `FlowNonvanishing`. It changes only the modes, so it commutes
with the matrix units and with the restriction to a smaller index set (`freeRestr_lineShift`). The leading map for the
line spaces with a flow is a bijection from the closed singular vectors to `ρ ⊗ F'`, so `Φ₀` belongs to an element `Φ`
of the line space. Let `κ` be the restriction to the index set `I`. As `κ(θ(Φ_s)) ≠ 0` for the leading map `θ`, the
image of `Φ` under the reduction is not zero (`flowOddReduction_ne_zero`). For the main result one takes the index set
`WithPairs I T`, where `T` has `k` elements, and uses that the line spaces depend up to isomorphisms only on the numbers
of the indices and on the diagrams (`flowLine_change_indices`, `exists_flowLine_equiv`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open scoped TensorProduct

/-! ### The restriction of the index set and changes of the modes -/

section Shift

/-- The names of the letters do not change, if the names of the letters `t_s` do not change. -/
private theorem lineLetter_id {I : Type*} {n : ℕ} (a : Fin n ⊕ (I ⊕ I)) : lineLetter id a = a := by
  rcases a with s | a | a <;> rfl

variable {K : Type*} [Field K] [Algebra ℚ K] {I I₀ : Type*} {n : ℕ} {p : I → Parity} {p₀ : I₀ → Parity} {e : I₀ → I}
  (he : Function.Injective e) (hp : ∀ a, p (e a) = p₀ a)

/-- **The restriction of the letters commutes with changes of the modes.** The restriction to the index set `I₀` sets
the letters `x_a`, `y_a` with `a ∉ e(I₀)` equal to zero. -/
private theorem freeRestr_lineShift (φt : Fin n → ℤ → ℤ) (φx φy : ℤ → ℤ) (f : LineFree K n p) :
    freeRestr he hp (lineShift K p id φt φx φy f) = lineShift K p₀ id φt φx φy (freeRestr he hp f) := by
  refine Voa.linearMap_ext (f := freeRestr he hp ∘ₗ lineShift K p id φt φx φy)
    (g := lineShift K p₀ id φt φx φy ∘ₗ freeRestr he hp) ?_ (fun a m v hm hv => ?_) f
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, lineShift, lineShift, letterShift_vac, freeRestr_vac,
      letterShift_vac]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply] at hv ⊢
    rw [lineShift, letterShift_op _ _ _ a hm, lineLetter_id]
    by_cases ha : a ∈ Set.range (letterIncl n e)
    · obtain ⟨c, rfl⟩ := ha
      rw [freeRestr_op, freeRestr_op, lineShift, letterShift_op _ _ _ c hm, lineLetter_id]
      have h2 : lineMode φt φx φy (letterIncl n e c) m = lineMode φt φx φy c m := by rcases c with s | c | c <;> rfl
      rw [h2]
      exact congrArg _ hv
    · rw [freeRestr_op_eq_zero he hp ha, freeRestr_op_eq_zero he hp ha, map_zero]

end Shift

namespace Hook

universe u

/-! ### Equivariant maps with a nonzero restriction -/

section Families

variable {K : Type*} [Field K] [Algebra ℚ K] {I I₀ : Type u} [Fintype I] [DecidableEq I] [Fintype I₀] {n : ℕ}
  {p : I → Parity} {p₀ : I₀ → Parity} {J J₀ J' : Type*} {q : Fin n} {g : Fin n → ℕ} (hgq : g q = 0) {e : I₀ → I}
  {f : J₀ → J} (he : Function.Injective e) (hf : Function.Injective f) (hp : ∀ a, p (e a) = p₀ a) {l m : YoungDiagram}
  {ρ : GlRep K (rowParity (n := n) p) J}
  (hfr : ∀ j, j ∈ Set.range f ↔ ∀ a, a ∉ Set.range e → ρ.wt j (.inr a) = 0) (hρ : ρ.IsContravariant l)
  {σ : GlRep K p J'} (hσ : σ.IsContravariant m) (hl : InHook (rowParity (n := n) p₀) l) (hm : InHook p₀ m)
include hgq hfr hρ hσ hl hm

/-- **Equivariant maps with a nonzero restriction, for the letters of a flow.** Let `g(0), …, g(n-1)` be natural numbers
with `g(q) = 0`. Let `ρ` and `σ` be representations of `𝔤𝔩(M+n|L)` and of `𝔤𝔩(M|L)` of the contravariant types `l` and
`m`, and let `e : I₀ → I` be an injective map such that these diagrams belong to the hooks for the index set `I₀`. Let
the image of `f : J₀ → J` consist of the basis vectors of `ρ` whose weights vanish for all indices of `I` outside of
`e(I₀)`. Then there is an equivariant map `Φ` from `σ` to `ρ ⊗ F'`, where `F'` consists of the polynomials in the
letters `flowModes`, with the following property. For every basis vector `j` of `σ` whose weights vanish for all indices
outside of `e(I₀)` the restriction of `Φ_j` to `I₀` and `J₀` is not zero, and there are such basis vectors. -/
theorem exists_flow_family : ∃ Φ ∈ lineFamilies n (innerRep ρ) σ,
    (∀ j, Φ j ∈ tensorIn (J →₀ K) (letterSpan (commOPE K (linePar n p)) (flowModes I g q))) ∧
      (∃ j, ∀ a, a ∉ Set.range e → σ.wt j a = 0) ∧
        ∀ j, (∀ a, a ∉ Set.range e → σ.wt j a = 0) → lineRestr he hf hp (Φ j) ≠ 0 := by
  -- an equivariant map for the letters without a flow
  obtain ⟨Φ, hΦ, h1, h2⟩ := exists_hook_family he hf hp hfr hρ hσ hl hm
  let N := ∑ s, gap g s
  have hN : ∀ s, gap g s ≤ N := fun s => Finset.single_le_sum (fun r _ => Nat.zero_le (gap g r)) (Finset.mem_univ s)
  -- the embedding of the letters into the letters for the flow is a change of the modes of `t_s` and `x_a`
  let φt : Fin n → ℤ → ℤ := fun s m => m - (N - gap g s)
  let φx : ℤ → ℤ := fun m => m - (N + 1)
  let φy : ℤ → ℤ := fun m => m - (0 : ℕ)
  have h3 : ∀ {I : Type u} [Fintype I] (p : I → Parity), fillMap K p g N 0 = lineShift K p id φt φx φy :=
    fun p => LinearMap.ext fun v => by
      rw [fillMap, filledLetters, Finset.range_zero, Finset.product_empty, Finset.toList_empty, List.map_nil]
      rfl
  refine ⟨fun j => TensorProduct.map LinearMap.id (lineShift K p id φt φx φy) (Φ j), fun x j => ?_, fun j => ?_, h1,
    fun j hj h0 => h2 j hj ?_⟩
  · rw [← map_lineShift_lineOp, hΦ x j]
    exact Finsupp.apply_linearCombination K (TensorProduct.map LinearMap.id (lineShift K p id φt φx φy)) Φ _
  · refine map_mem_tensorIn _ (Q := ⊤) (fun v _ => ?_) ?_
    · rw [← h3, ← hgq]
      exact fillMap_mem hN v
    · refine (?_ : (⊤ : Submodule K ((J →₀ K) ⊗[K] LineFree K n p)) ≤ _) Submodule.mem_top
      intro z _
      induction z using TensorProduct.inductionOn with
      | add y z hy hz => exact add_mem (hy Submodule.mem_top) (hz Submodule.mem_top)
      | tmul u v => exact tmul_mem_tensorIn u Submodule.mem_top
  · -- the restriction commutes with the embedding, and the embedding for `I₀` is injective
    have h4 : ∀ z, lineRestr he hf hp (TensorProduct.map LinearMap.id (lineShift K p id φt φx φy) z) =
        (lineShift K p₀ id φt φx φy).lTensor (J₀ →₀ K) (lineRestr he hf hp z) := fun z => by
      induction z using TensorProduct.inductionOn with
      | add y z hy hz => simp only [map_add, hy, hz]
      | tmul u v =>
        rw [TensorProduct.map_tmul, lineRestr_tmul, freeRestr_lineShift, lineRestr_tmul, LinearMap.lTensor_tmul]
        rfl
    rw [h4] at h0
    refine Module.Flat.lTensor_preserves_injective_linearMap (M := J₀ →₀ K) _ ?_ (h0.trans (map_zero _).symm)
    rw [← h3]
    exact fillMap_injective hN 0

end Families

/-! ### The reduction is not zero -/

/-- **Elements of the line space with given leading terms.** Let `Ψ` be irrational, and let the basis of `ρ` be finite.
For every equivariant map `Φ₀` from `σ` to `ρ ⊗ F'`, where `F'` consists of the polynomials in the letters `flowModes`,
there is an element `Φ` of the line space with the flow `g` whose leading terms are `θ(Φ_j) = (Φ₀)_j`. -/
theorem exists_flowLine_flowLeading_eq {K : Type*} [Field K] [Algebra ℚ K] {I J J' : Type*} [Fintype I]
    [DecidableEq I] {n : ℕ} {p : I → Parity} {q : Fin n} {g : Fin n → ℕ} (hg : IsFlow p q g) {Ψ : K}
    (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) {ρ : GlRep K (rowParity (n := n) p) J} [Finite J] {σ : GlRep K p J'}
    {Φ₀ : J' → (J →₀ K) ⊗[K] LineFree K n p} (h : Φ₀ ∈ lineFamilies n (innerRep ρ) σ)
    (h' : ∀ j, Φ₀ j ∈ tensorIn (J →₀ K) (letterSpan (commOPE K (linePar n p)) (flowModes I g q))) :
    ∃ Φ ∈ flowLine q g Ψ ρ σ, ∀ j, flowLeading q g Ψ ρ (Φ j) = Φ₀ j :=
  exists_mem_homSpace_of_singular (hookExtCurrents_mem_stab_closedFlow q Ψ ρ)
    (fun x v _ => flowLeading_zeroMode q g Ψ ρ x v) (fun _ => eq_zero_of_flowLeading q Ψ ρ hg hΨ) h
      fun j => exists_singular_flowLeading_eq q ρ hg hΨ (h' j)

section Reduction

variable {K : Type*} [Field K] [Algebra ℚ K] {I T : Type u} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]
  {n : ℕ} {p : I → Parity} {q : Fin n} {g : Fin n → ℕ} {Ψ : K} {J J' : Type*} [Finite J]
  {ρ : GlRep K (rowParity (n := n) (pairsParity (T := T) p)) J} {σ : GlRep K (pairsParity (T := T) p) J'}
  {l m : YoungDiagram}

/-- **The reduction of the line spaces with a flow by the odd nilpotent element is not zero.** Let `Ψ` be irrational,
let the flow `g` vanish on the column `q` of the rows of `I`, let `ρ` and `σ` be representations of the contravariant
types `l` and `m`, and let these diagrams belong to the hooks for the index set without the additional pairs. Then the
linear map `F` from `flowLine q g Ψ ρ σ` to the line space for the zero parts of `ρ` and `σ` is not zero. -/
theorem flowOddReduction_ne_zero_of_isContravariant (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) (hg : IsFlow p q g)
    (hgq : g q = 0) (hρ : ρ.IsContravariant l) (hσ : σ.IsContravariant m) (hl : InHook (rowParity (n := n) p) l)
    (hm : InHook p m) : flowOddReduction (q := q) (g := g) (Ψ := Ψ) hρ.wt_nonpos hσ.wt_nonpos ≠ 0 := by
  -- the condition on the weights for the indices that do not belong to `I`
  have h1 : ∀ w : WithPairs I T → ℤ,
      (∀ a, a ∉ Set.range (Sum.inl : I → WithPairs I T) → w a = 0) ↔ ∀ t, w (.inr t) = 0 := fun w =>
    ⟨fun h t => h _ fun ⟨a, ha⟩ => Sum.inl_ne_inr ha, fun h a ha => by
      rcases a with a | t
      · exact absurd ⟨a, rfl⟩ ha
      · exact h t⟩
  obtain ⟨Φ₀, hΦ₀, h2, ⟨j, hj⟩, h3⟩ := exists_flow_family hgq (e := (Sum.inl : I → WithPairs I T))
    (f := (Subtype.val : {j // ρ.IsZeroAt (rowEquiv I T n) j} → J)) Sum.inl_injective Subtype.val_injective
    (pairsParity_inl p) (fun j => ⟨fun ⟨i, hi⟩ => (h1 fun a => ρ.wt j (.inr a)).mpr (hi ▸ i.2), fun h =>
      ⟨⟨j, (h1 fun a => ρ.wt j (.inr a)).mp h⟩, rfl⟩⟩) hρ hσ hl hm
  obtain ⟨Φ, hΦ, h4⟩ := exists_flowLine_flowLeading_eq (p := pairsParity (T := T) p) ⟨hg.mono, hg.const, .inl hgq⟩ hΨ
    hΦ₀ h2
  intro h0
  refine flowOddReduction_ne_zero (Φ := ⟨Φ, hΦ⟩) hρ.wt_nonpos hσ.wt_nonpos ⟨j, (h1 (σ.wt j)).mp hj⟩ ?_ ?_
  · exact (congrArg (oddRestr ρ) (h4 j)).trans_ne (h3 j hj)
  · rw [h0, LinearMap.zero_apply]

end Reduction

/-! ### Arbitrary index sets -/

section Independence

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type u} {I' J J' J₁ J₁' : Type*} [Fintype I] [DecidableEq I]
  [Fintype I'] [DecidableEq I'] {n : ℕ} {p : I → Parity} {p' : I' → Parity} {q : Fin n} {Ψ : K}
  {ρ : GlRep K (rowParity (n := n) p) J} {σ : GlRep K p J₁} {ρ' : GlRep K (rowParity (n := n) p') J'}
  {σ' : GlRep K p' J₁'} [Finite J₁] [Finite J₁']

/-- **Homomorphisms between line spaces with a flow for different numbers of indices.** Let `Ψ` be irrational. Let `I`
be a set of `M` even and `L` odd indices, and let `I'` be a set of `M + k` even and `L + k` odd indices. Let `g` be a
flow that vanishes on the column `q` of the rows of `I`. Let `ρ` and `ρ'` be representations of `𝔤𝔩(M+n|L)` and
`𝔤𝔩(M+k+n|L+k)` of the same contravariant type `l`, and let `σ` and `σ'` be representations of `𝔤𝔩(M|L)` and
`𝔤𝔩(M+k|L+k)` of the same contravariant type `m`. Then there is a homomorphism `F ≠ 0` of modules of `W_{1+∞}` from the
line space of `ρ'` and `σ'` to the line space of `ρ` and `σ`, for the flow `g` on both sides. Here `W_{1+∞}` acts by
homomorphisms `φ'` and `φ` to the two cosets that map `J`, `T`, `V` to the explicit fields `hookField`. -/
theorem exists_flowLine_hom_ne_zero (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) {g : Fin n → ℕ} (hg : IsFlow p q g)
    (hgq : g q = 0) {k : ℕ} (h0 : evenCount p' = evenCount p + k) (h1 : oddCount p' = oddCount p + k)
    {l m : YoungDiagram} (hρ' : ρ'.IsContravariant l) (hρ : ρ.IsContravariant l) (hσ' : σ'.IsContravariant m)
    (hσ : σ.IsContravariant m) {ψ : K} {φ' : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p' q Ψ).carrier}
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p q Ψ).carrier}
    (hφ' : ∀ i, (φ' (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p' q Ψ i)
    (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p q Ψ i) :
    letI := flowLineAct q g ρ' φ' σ'; letI := flowLineAct q g ρ φ σ
    ∃ F : flowLine q g Ψ ρ' σ' →ₗ[K] flowLine q g Ψ ρ σ, VertexModule.IsHom K (W1Inf K 1 (-Ψ) ψ) F ∧ F ≠ 0 := by
  have : CharZero K := algebraRat.charZero K
  have := hρ'.finite
  -- replace the index set `I'` by the index set `I` with `k` additional pairs
  let T : Type u := ULift (Fin k)
  have hT : Fintype.card T = k := (Fintype.card_ulift _).trans (Fintype.card_fin k)
  obtain ⟨ρ₁, σ₁, φ₁, hρ₁, hσ₁, hφ₁, E₁, hE₁⟩ := flowLine_change_indices (g := g) (p' := pairsParity (T := T) p)
    ((evenCount_pairsParity p).trans ((congrArg _ hT).trans h0.symm))
    ((oddCount_pairsParity p).trans ((congrArg _ hT).trans h1.symm)) hρ' hσ' hφ'
  let := flowLineAct q g ρ' φ' σ'
  let := flowLineAct q g ρ φ σ
  let := flowLineAct q g ρ₁ φ₁ σ₁
  let := flowLineAct q g (hookZeroPart ρ₁) φ (innerZeroPart σ₁)
  -- the line spaces for the zero parts and for `ρ`, `σ` are isomorphic
  obtain ⟨E₂, hE₂⟩ := exists_flowLine_equiv (Ψ := Ψ) (q := q) (g := g) rfl rfl
    (hookZeroPart_isContravariant hρ₁ hρ.inHook) hρ (innerZeroPart_isContravariant hσ₁ hσ.inHook) hσ hφ hφ
  refine ⟨E₂.toLinearMap ∘ₗ flowOddReduction hρ₁.wt_nonpos hσ₁.wt_nonpos ∘ₗ E₁.symm.toLinearMap,
    hE₂.comp ((isHom_flowOddReduction_of_hookField hρ₁.wt_nonpos hσ₁.wt_nonpos hφ₁ hφ).comp hE₁.symm), fun h => ?_⟩
  refine flowOddReduction_ne_zero_of_isContravariant hΨ hg hgq hρ₁ hσ₁ hρ.inHook hσ.inHook (LinearMap.ext fun Φ => ?_)
  have h2 := LinearMap.congr_fun h (E₁ Φ)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, LinearMap.zero_apply, LinearEquiv.map_eq_zero_iff] at h2
  rw [h2, LinearMap.zero_apply]

end Independence

end Hook

end W1Infinity.BRST
