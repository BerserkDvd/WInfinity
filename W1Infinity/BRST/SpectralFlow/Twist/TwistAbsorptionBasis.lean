module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistAbsorptionTriangular

import W1Infinity.BRST.SpectralFlow.Twist.TwistAbsorptionLeading

/-!
# The basis property of the leading map of the twist of the affine algebra of `𝔭`

Let `q = 0`, `g` a flow with `IsFlowShape q g`, `α = g q`, and `ρ` finite dimensional. `Θ = absorptionMap` is the
leading map of the twist `T(V)` of the affine algebra of `𝔭` with the letters (`TwistAbsorption`), with values in
`ρ ⊗ F`, `F` the polynomials in the letters `biModes` of the two-sided table with `k = 0`.

* `absorptionMap_basis`: **the basis property of `Θ`.** For an order by blocks, every decomposition `g = g' + c`, every
  injective map `g₁` of the letters to a linear order, and every family of vectors `v_ω` with the eigenvalues and the
  leading words of the words `s m_j₍₋₁₎|0⟩`, the vectors `Θ(e^{-(K+1)} a v_ω)` form a basis of `ρ ⊗ F`.
* `exists_twistAbsorption`: **the leading map of `T(V)`.** There is a linear map `Θ : T(V) → ρ ⊗ F` that vanishes on
  `𝔤̂T(V)`, transforms the zero modes of the currents into `lineOp` and the energy `E_T` into the energy `modeEnergy`
  of the table plus `c₀'`, and has the basis property: for vectors `v_ω` of `V`, one for every word `ω = (s, j)` in the
  free letters outside `𝔟` (`freeWords`), that are eigenvectors of the energy and of the charge with the eigenvalues of
  the word `s m_j₍₋₁₎|0⟩` and differ from it by a vector of smaller rank, the vectors `Θ(e^{-(K+1)} a v_ω)` form a
  basis of `ρ ⊗ F`, where `K` runs over the exponents of the inverted letters and `a` over the words in PBW order in
  the letters of `𝔞` that are not inverted (`TwistIndex`).

*Proof of the basis property.* By `exists_absorptionMap_leading` the vectors `Θ(e^{-(K+1)} a v_ω)` are unitriangular
against a basis `b` of `ρ ⊗ F` by joint eigenvectors of the energy and the charge. They are joint eigenvectors
themselves (`absorptionMap_towerDiv_eigen`, since the vectors `v_ω` are), and the joint eigenspaces of `ρ ⊗ F` are
finite dimensional (`finite_absorptionEigen`). So they form a basis of the span of `b`, which is `ρ ⊗ F`
(`linearIndependent_of_leading`). The unitriangularity is proved in `TwistAbsorptionLeading`, the other three
statements in `TwistAbsorptionTriangular`.

*Proof of `exists_twistAbsorption`.* `Θ` is `absorptionMap`; its properties are `absorptionMap_mem`,
`absorptionMap_of_mem`, `absorptionMap_act_zero`, `absorptionMap_energy` and `absorptionMap_basis`. For the PBW order of
the letters of `𝔞` it takes the order of an injection into `ℕ`, and for the order of all letters the blocks
`lettersKind` first and then an injection into `ℕ` (`IsBlockOrder`).
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools VertexSuperAlgebra LinearOPE
open scoped TensorProduct

variable {K : Type u} [Field K] [Algebra ℚ K] {I J : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {q : Fin n}

section Map

variable (hq : (q : ℕ) = 0) (Ψ : K) (g : Fin n → ℕ) (ρ : GlRep K (rowParity (n := n) p) J)
  (lt : Neg I q × ℤ → Neg I q × ℤ → Prop) [IsStrictTotalOrder (Neg I q × ℤ) lt]
  {γ : Type} [LinearOrder γ] (g₀ : Letter (Neg I q ⊕ J) → γ) (hg₀ : Function.Injective g₀)

/-- **The basis property of the leading map.** For the leading map `Θ = absorptionMap` with an order by blocks `g₀`,
every decomposition `g = g' + c`, every injective map `g₁` of the letters to a linear order, and every family of
vectors `v_ω` with the eigenvalues and the leading words of the words `s m_j₍₋₁₎|0⟩`, the vectors
`Θ(e^{-(K+1)} a v_ω)` form a basis of `ρ ⊗ F`: they are unitriangular against a basis of joint eigenvectors of the
energy and the charge (`exists_absorptionMap_leading`), they are joint eigenvectors (`absorptionMap_towerDiv_eigen`),
and the joint eigenspaces are finite dimensional (`finite_absorptionEigen`). -/
theorem absorptionMap_basis (hb : IsBlockOrder (I := I) J q g₀) (hg : IsFlowShape q g) [Finite J] :
    ∀ (g' : Fin n → ℕ) (c : ℕ), g = (fun i => g' i + c) →
      ∀ {γ' : Type} [LinearOrder γ'] (g₁ : Letter (Neg I q ⊕ J) → γ'), Function.Injective g₁ →
      ∀ v : freeWords K J p q Ψ g' g₁ → NegExt q Ψ ρ,
        (∀ ω, flowLineEnergy q g Ψ ρ (v ω) = (wordDeg (flowLineDeg q g ρ) (weylList ω.1.1 ω.1.2) : K) • v ω) →
        (∀ ω, chargeExt q Ψ ρ (v ω) =
          ((((weylList ω.1.1 ω.1.2).map fun y => letterCharge K q ρ y.1).sum : ℤ) : K) • v ω) →
        (∀ ω, v ω - Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (weylList ω.1.1 ω.1.2) ∈
          rankLT ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (negFlowRank q ρ)
            (wordRank (fun x => flowRank I q (.inl x)) ω.1.1 + flowLetterRank q ρ ω.1.2)) →
        ∀ (lt' : Neg I q × ℤ → Neg I q × ℤ → Prop) [IsStrictTotalOrder (Neg I q × ℤ) lt'],
          LinearIndependent K (fun i : TwistIndex (p := p) g hq Ψ lt' (freeWords K J p q Ψ g' g₁) =>
            absorptionMap hq Ψ g ρ lt g₀ hg₀ (ModeLocalization.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ)
              ((i.1 + 1) ∘ Fin.cast (length_negTwistData q Ψ hq g)) (negWordOp q Ψ ρ i.2.1.1 (v i.2.2)))) ∧
          Submodule.span K (Set.range fun i : TwistIndex (p := p) g hq Ψ lt' (freeWords K J p q Ψ g' g₁) =>
            absorptionMap hq Ψ g ρ lt g₀ hg₀ (ModeLocalization.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ)
              ((i.1 + 1) ∘ Fin.cast (length_negTwistData q Ψ hq g)) (negWordOp q Ψ ρ i.2.1.1 (v i.2.2)))) =
            tensorIn (J →₀ K) (letterSpan (commOPE K (linePar n p))
              (biModes (k := 0) I g (rightFlow (flowDiagram g) n 0))) := by
  intro g' c hgc γ' _ g₁ hg₁ v hv₁ hv₂ hv₃ lt' _
  obtain ⟨M, b, eE, eC, r, σ, u, hli, hspan, he, hu, hlead⟩ :=
    exists_absorptionMap_leading hq Ψ g ρ lt g₀ hg₀ hb hg g' c hgc g₁ hg₁ v hv₃ lt'
  -- the joint eigenspaces in the span of the basis are finite dimensional
  have hfd : ∀ x y : K, Module.Finite K ↥(Submodule.span K (Set.range b) ⊓
      LinearMap.eqLocus (modeEnergy n p (dualTargetDeg I n) (flowBlockWeight g ρ)) (x • LinearMap.id) ⊓
        LinearMap.eqLocus (lineCharge n (innerRep ρ)) (y • LinearMap.id)) := fun x y => by
    rw [hspan]
    exact finite_absorptionEigen g ρ x y
  -- the vectors of the family are joint eigenvectors, since the vectors `v_ω` are
  have hwe : ∀ i : TwistIndex (p := p) g hq Ψ lt' (freeWords K J p q Ψ g' g₁), ∃ x y : K,
      modeEnergy n p (dualTargetDeg I n) (flowBlockWeight g ρ) (absorptionFamily hq Ψ g ρ lt g₀ hg₀ v lt' i) =
        x • absorptionFamily hq Ψ g ρ lt g₀ hg₀ v lt' i ∧
      lineCharge n (innerRep ρ) (absorptionFamily hq Ψ g ρ lt g₀ hg₀ v lt' i) =
        y • absorptionFamily hq Ψ g ρ lt g₀ hg₀ v lt' i := fun i =>
    absorptionMap_towerDiv_eigen hq Ψ g ρ lt g₀ hg₀ hb hg (i.1 ∘ Fin.cast (length_negTwistData q Ψ hq g)) i.2.1.1
      ⟨_, hv₁ i.2.2⟩ ⟨_, hv₂ i.2.2⟩
  obtain ⟨h1, h2⟩ := linearIndependent_of_leading hli he hfd hwe r σ u hu hlead
  exact ⟨h1, h2.trans hspan⟩

end Map

variable (hq : (q : ℕ) = 0) {Ψ : K} {g : Fin n → ℕ} (ρ : GlRep K (rowParity (n := n) p) J) [Finite J]
  (hg : IsFlowShape q g)

include hg in
/-- **The leading map of `T(V)`.** Let `q = 0`, `g` a flow with `IsFlowShape`, and `ρ` finite dimensional. There is
a linear map `Θ` from the twist `T(V)` of the affine algebra of `𝔭` with the letters to `ρ ⊗ F`, where `F` consists of
the polynomials in the letters `biModes` of the two-sided table with `k = 0`, such that

* its values are in `ρ ⊗ F`, and it vanishes on the span `𝔤̂T(V)` of the vectors `X₍ₘ₎v`, `m < 0`;
* it transforms the zero modes of the currents of `𝔤𝔩(M|L)` into the action `lineOp` on `ρ ⊗ F`;
* it transforms the energy `E_T` into the energy `modeEnergy` of the table plus `c₀' = (M - L) α(α - 1)/2`;
* for every decomposition `g = g' + c`, every injective map `g₀` of the letters to a linear order, and every family of
  vectors `v_ω`, `ω = (s, j)` a word in the free letters outside `𝔟` (`freeWords`), that are
  eigenvectors of the energy and the charge with the eigenvalues of the word `s m_j₍₋₁₎|0⟩` and differ from the word by
  a vector of smaller rank, the vectors `Θ(e^{-(K+1)} a v_ω)` form a basis of `ρ ⊗ F`. Here `K` runs over the exponents
  of the inverted letters and `a` over the words in PBW order in the letters of `𝔞` that are not inverted, for every
  strict linear order `lt` of the letters.

*Proof.* `Θ` is `absorptionMap`; its properties are `absorptionMap_mem`, `absorptionMap_of_mem`,
`absorptionMap_act_zero` and `absorptionMap_energy`, and the basis property is `absorptionMap_basis`. -/
theorem exists_twistAbsorption :
    ∃ Θ : (twistNegModule q g Ψ ρ).carrier →ₗ[K] (J →₀ K) ⊗[K] LineFree K (n + 0) p,
      (∀ v, Θ v ∈ tensorIn (J →₀ K) (letterSpan (commOPE K (linePar (n + 0) p))
        (biModes I (leftFlow (flowDiagram g) n 0) (rightFlow (flowDiagram g) n 0)))) ∧
      (∀ v ∈ twistNegCreationSpan q g Ψ ρ, Θ v = 0) ∧
      (∀ (x : I × I) v, Θ ((twistNegModule q g Ψ ρ).mod.act 0 (innerCurr p q Ψ x) v) =
        lineOp (n + 0) (innerRep ρ) x (Θ v)) ∧
      (∀ v, Θ (twistNegEnergy g Ψ ρ hq v) =
        modeEnergy (n + 0) p (biFreeDeg I) (flowBlockWeight (leftFlow (flowDiagram g) n 0) ρ) (Θ v) +
          (twistShift p (g q) : K) • Θ v) ∧
      ∀ (g' : Fin n → ℕ) (c : ℕ), g = (fun i => g' i + c) →
        ∀ {γ : Type} [LinearOrder γ] (g₀ : Letter (Neg I q ⊕ J) → γ), Function.Injective g₀ →
        ∀ v : freeWords K J p q Ψ g' g₀ → NegExt q Ψ ρ,
          (∀ ω, flowLineEnergy q g Ψ ρ (v ω) = (wordDeg (flowLineDeg q g ρ) (weylList ω.1.1 ω.1.2) : K) • v ω) →
          (∀ ω, chargeExt q Ψ ρ (v ω) =
            ((((weylList ω.1.1 ω.1.2).map fun y => letterCharge K q ρ y.1).sum : ℤ) : K) • v ω) →
          (∀ ω, v ω - Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (weylList ω.1.1 ω.1.2) ∈
            rankLT ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (negFlowRank q ρ)
              (wordRank (fun x => flowRank I q (.inl x)) ω.1.1 + flowLetterRank q ρ ω.1.2)) →
          ∀ (lt : Neg I q × ℤ → Neg I q × ℤ → Prop) [IsStrictTotalOrder (Neg I q × ℤ) lt],
            LinearIndependent K (fun i : TwistIndex (p := p) g hq Ψ lt (freeWords K J p q Ψ g' g₀) =>
              Θ (ModeLocalization.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ)
                ((i.1 + 1) ∘ Fin.cast (length_negTwistData q Ψ hq g)) (negWordOp q Ψ ρ i.2.1.1 (v i.2.2)))) ∧
            Submodule.span K (Set.range fun i : TwistIndex (p := p) g hq Ψ lt (freeWords K J p q Ψ g' g₀) =>
              Θ (ModeLocalization.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ)
                ((i.1 + 1) ∘ Fin.cast (length_negTwistData q Ψ hq g)) (negWordOp q Ψ ρ i.2.1.1 (v i.2.2)))) =
              tensorIn (J →₀ K) (letterSpan (commOPE K (linePar (n + 0) p))
                (biModes I (leftFlow (flowDiagram g) n 0) (rightFlow (flowDiagram g) n 0))) := by
  classical
  -- a strict total order of the letters of `𝔞`, for the basis of the coinvariants
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (Neg I q × ℤ)
  have : IsStrictTotalOrder (Neg I q × ℤ) (InvImage (· < ·) f) := InvImage.isStrictTotalOrder hf
  -- an order of all letters by blocks
  obtain ⟨e, he⟩ := Countable.exists_injective_nat (ℤ × (Neg I q ⊕ J))
  let g₀ : Letter (Neg I q ⊕ J) → ℕ ×ₗ ℕ := fun x => toLex (lettersKind q (ofLex x).2, e (ofLex x))
  have hg₀ : Function.Injective g₀ := fun x y h => ofLex.injective (he (congrArg (fun z => (ofLex z).2) h))
  have hb : IsBlockOrder (I := I) J q g₀ := fun x y h => Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)
  have hl : leftFlow (flowDiagram g) n 0 = g := leftFlow_flowDiagram hg.mono
  refine ⟨absorptionMap hq Ψ g ρ (InvImage (· < ·) f) g₀ hg₀, fun v => ?_, fun v hv => ?_, fun x v => ?_,
    fun v => ?_, ?_⟩
  · rw [hl]
    exact absorptionMap_mem hq Ψ g ρ _ g₀ hg₀ hg _ v
  · rw [twistNegCreationSpan_eq] at hv
    exact absorptionMap_of_mem hq Ψ g ρ _ g₀ hg₀ hv
  · exact absorptionMap_act_zero hq Ψ g ρ _ g₀ hg₀ hb x v
  · rw [hl, biFreeDeg_eq_dualTargetDeg]
    exact absorptionMap_energy hq Ψ g ρ _ g₀ hg₀ hb hg v
  · intro g' c hgc γ' _ g₁ hg₁ v hv1 hv2 hv3 lt' _
    rw [hl]
    exact absorptionMap_basis hq Ψ g ρ _ g₀ hg₀ hb hg g' c hgc g₁ hg₁ v hv1 hv2 hv3 lt'

