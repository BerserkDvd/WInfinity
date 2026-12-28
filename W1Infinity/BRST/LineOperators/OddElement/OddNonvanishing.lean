module

public import W1Infinity.BRST.LineOperators.Relabel.LineIndependence
public import W1Infinity.BRST.LineOperators.LeadingTerms.LineNonvanishing
public import W1Infinity.BRST.LineOperators.OddElement.OddLeading

/-!
# Homomorphisms between line spaces for different numbers of indices

Let `n ≥ 1` and let `Ψ` be irrational. Let `U(M, L)` be the line space `hookLine q Ψ ρ σ` for representations `ρ` of
`𝔤𝔩(M+n|L)` and `σ` of `𝔤𝔩(M|L)` of the contravariant types `l` and `m`, both with finite bases. The algebra `W_{1+∞}`
acts on `U(M, L)` by a homomorphism to the coset that maps `J`, `T`, `V` to the explicit fields `hookField`. The level
depends only on `Ψ`, `n` and `M - L` (`hookLevel_eq_of_count`). This file contains the following result. Let `k ≥ 0`,
and suppose that the diagram `l` belongs to the hook of `𝔤𝔩(M+n|L)`, and `m` to the hook of `𝔤𝔩(M|L)`. Then **there is a
homomorphism `F ≠ 0` of modules of `W_{1+∞}` from `U(M+k, L+k)` to `U(M, L)`.**

* `oddReduction_ne_zero_of_isContravariant`: the reduction by the odd nilpotent element `∑_t E_{i_t o_t}` is not zero,
  if `ρ` and `σ` have the contravariant types `l` and `m`, and if these diagrams belong to the hooks for the smaller set
  of indices.
* `exists_hookLine_hom_ne_zero`: **the result for arbitrary sets of indices and arbitrary representations** of the
  contravariant types `l` and `m`.

*Proof.* Let `θ` be the leading map and `κ` the projection `oddRestr`. There is an element `Φ` of the line space such
that `κ(θ(Φ_s)) ≠ 0` for all basis vectors `s` of `σ` whose weights are zero for all additional indices, and there are
such basis vectors (`exists_hookLine_lineRestr_ne_zero`). So `F(Φ) ≠ 0` (`oddReduction_ne_zero`). For the second
statement one takes the index set `WithPairs I T`, where `T` has `k` elements, and uses that the line spaces depend up
to isomorphisms only on the numbers of the indices and on the diagrams (`hookLine_change_indices`,
`exists_hookLine_equiv`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE

universe u

section Reduction

variable {K : Type*} [Field K] [Algebra ℚ K] {I T : Type u} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]
  {n : ℕ} {p : I → Parity} {q : Fin n} {Ψ : K} {J J' : Type*} [Finite J]
  {ρ : GlRep K (rowParity (n := n) (pairsParity (T := T) p)) J} {σ : GlRep K (pairsParity (T := T) p) J'}
  {l m : YoungDiagram}

/-- **The reduction of the line spaces by the odd nilpotent element is not zero.** Let `Ψ` be irrational, let `ρ` and
`σ` be representations of the contravariant types `l` and `m`, and let these diagrams belong to the hooks for the index
set without the additional pairs. Then the linear map `F` from `hookLine q Ψ ρ σ` to the line space for the zero parts
of `ρ` and `σ` is not zero. -/
theorem oddReduction_ne_zero_of_isContravariant (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) (hρ : ρ.IsContravariant l)
    (hσ : σ.IsContravariant m) (hl : InHook (rowParity (n := n) p) l) (hm : InHook p m) :
    oddReduction (q := q) (Ψ := Ψ) hρ.wt_nonpos hσ.wt_nonpos ≠ 0 := by
  -- the condition on the weights for the indices that do not belong to `I`
  have h1 : ∀ w : WithPairs I T → ℤ,
      (∀ a, a ∉ Set.range (Sum.inl : I → WithPairs I T) → w a = 0) ↔ ∀ t, w (.inr t) = 0 := fun w =>
     ⟨fun h t => h _ fun ⟨a, ha⟩ => Sum.inl_ne_inr ha, fun h a ha => by
      rcases a with a | t
      · exact absurd ⟨a, rfl⟩ ha
      · exact h t⟩
  obtain ⟨Φ, hΦ, ⟨j, hj⟩, h2⟩ := exists_hookLine_lineRestr_ne_zero (e := (Sum.inl : I → WithPairs I T))
    (f := (Subtype.val : {j // ρ.IsZeroAt (rowEquiv I T n) j} → J)) Sum.inl_injective Subtype.val_injective
    (pairsParity_inl p) (fun j => ⟨fun ⟨i, hi⟩ => (h1 fun a => ρ.wt j (.inr a)).mpr (hi ▸ i.2), fun h =>
      ⟨⟨j, (h1 fun a => ρ.wt j (.inr a)).mp h⟩, rfl⟩⟩) hρ hσ hl hm q hΨ
  intro h0
  refine oddReduction_ne_zero (Φ := ⟨Φ, hΦ⟩) hρ.wt_nonpos hσ.wt_nonpos ⟨j, (h1 (σ.wt j)).mp hj⟩ (h2 j hj) ?_
  rw [h0, LinearMap.zero_apply]

end Reduction

section Independence

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type u} {I' J J' J₁ J₁' : Type*} [Fintype I] [DecidableEq I]
  [Fintype I'] [DecidableEq I'] {n : ℕ} {p : I → Parity} {p' : I' → Parity} {q : Fin n} {Ψ : K}
  {ρ : GlRep K (rowParity (n := n) p) J} {σ : GlRep K p J₁} {ρ' : GlRep K (rowParity (n := n) p') J'}
  {σ' : GlRep K p' J₁'} [Finite J₁] [Finite J₁']

omit [Algebra ℚ K] [DecidableEq I] [DecidableEq I'] in
/-- **The level of the coset does not change** if one adds the same number of even and odd indices. -/
theorem hookLevel_eq_of_count {k : ℕ} (h0 : evenCount p' = evenCount p + k) (h1 : oddCount p' = oddCount p + k)
    (Ψ : K) : hookLevel p' n Ψ = hookLevel p n Ψ := by
  rw [hookLevel, hookLevel, sdim_eq, sdim_eq, h0, h1, Nat.cast_add, Nat.cast_add, add_sub_add_right_eq_sub]

/-- **Homomorphisms between line spaces for different numbers of indices.** Let `Ψ` be irrational. Let `I` be a set of
`M` even and `L` odd indices, and let `I'` be a set of `M + k` even and `L + k` odd indices. Let `ρ` and `ρ'` be
representations of `𝔤𝔩(M+n|L)` and `𝔤𝔩(M+k+n|L+k)` of the same contravariant type `l`, and let `σ` and `σ'` be
representations of `𝔤𝔩(M|L)` and `𝔤𝔩(M+k|L+k)` of the same contravariant type `m`. Then there is a homomorphism `F ≠ 0`
of modules of `W_{1+∞}` from the line space of `ρ'` and `σ'` to the line space of `ρ` and `σ`. Here `W_{1+∞}` acts by
homomorphisms `φ'` and `φ` to the two cosets that map `J`, `T`, `V` to the explicit fields `hookField`. -/
theorem exists_hookLine_hom_ne_zero (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) {k : ℕ}
    (h0 : evenCount p' = evenCount p + k) (h1 : oddCount p' = oddCount p + k) {l m : YoungDiagram}
    (hρ' : ρ'.IsContravariant l) (hρ : ρ.IsContravariant l) (hσ' : σ'.IsContravariant m) (hσ : σ.IsContravariant m)
    {ψ : K} {φ' : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p' q Ψ).carrier}
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p q Ψ).carrier}
    (hφ' : ∀ i, (φ' (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p' q Ψ i)
    (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p q Ψ i) :
    letI := hookLineAct ρ' φ' σ'; letI := hookLineAct ρ φ σ
    ∃ F : hookLine q Ψ ρ' σ' →ₗ[K] hookLine q Ψ ρ σ, VertexModule.IsHom K (W1Inf K 1 (-Ψ) ψ) F ∧ F ≠ 0 := by
  have : CharZero K := algebraRat.charZero K
  have := hρ'.finite
  -- replace the index set `I'` by the index set `I` with `k` additional pairs
  let T : Type u := ULift (Fin k)
  have hT : Fintype.card T = k := (Fintype.card_ulift _).trans (Fintype.card_fin k)
  obtain ⟨ρ₁, σ₁, φ₁, hρ₁, hσ₁, hφ₁, E₁, hE₁⟩ := hookLine_change_indices (p' := pairsParity (T := T) p)
    ((evenCount_pairsParity p).trans ((congrArg _ hT).trans h0.symm))
    ((oddCount_pairsParity p).trans ((congrArg _ hT).trans h1.symm)) hρ' hσ' hφ'
  let := hookLineAct ρ' φ' σ'
  let := hookLineAct ρ φ σ
  let := hookLineAct ρ₁ φ₁ σ₁
  let := hookLineAct (hookZeroPart ρ₁) φ (innerZeroPart σ₁)
  -- the line spaces for the zero parts and for `ρ`, `σ` are isomorphic
  obtain ⟨E₂, hE₂⟩ := exists_hookLine_equiv (Ψ := Ψ) (q := q) rfl rfl (hookZeroPart_isContravariant hρ₁ hρ.inHook) hρ
    (innerZeroPart_isContravariant hσ₁ hσ.inHook) hσ hφ hφ
  refine ⟨E₂.toLinearMap ∘ₗ oddReduction hρ₁.wt_nonpos hσ₁.wt_nonpos ∘ₗ E₁.symm.toLinearMap,
    hE₂.comp ((isHom_oddReduction_of_hookField hρ₁.wt_nonpos hσ₁.wt_nonpos hφ₁ hφ).comp hE₁.symm), fun h => ?_⟩
  refine oddReduction_ne_zero_of_isContravariant (q := q) hΨ hρ₁ hσ₁ hρ.inHook hσ.inHook (LinearMap.ext fun Φ => ?_)
  have h2 := LinearMap.congr_fun h (E₁ Φ)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, LinearMap.zero_apply, LinearEquiv.map_eq_zero_iff] at h2
  rw [h2, LinearMap.zero_apply]

end Independence

end W1Infinity.BRST.Hook
