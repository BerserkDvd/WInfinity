module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistLeading
public import W1Infinity.BRST.SpectralFlow.Twist.TwistAbsorptionBasis

/-!
# The twisted leading map

Let `Ψ` be irrational, `q = 0`, `g` a flow with `IsFlowShape q g`, `α = g q`, and `ρ` finite dimensional. Let `T(A)` be
the module with the twist (`twistFlowModule`), `T(V)` the twist of the affine algebra of `𝔭` with the letters
(`twistNegModule`), and `F` the polynomials in the letters `biModes` of the two-sided table with `k = 0`.

* `exists_twistLeadingMap`: **the twisted leading map.** There is a linear map `θ_T` from `T(A)` onto `ρ ⊗ F` whose
  kernel is `𝔤̂T(A)`, that commutes with the zero modes of the currents of `𝔤𝔩(M|L)` (for the module with the flow) and
  maps the energy `E_T` to the energy of the table plus `c₀' = (M - L) α(α - 1)/2`. So `T(A)/𝔤̂T(A) ≅ ρ ⊗ F`.
* `exists_twistFlowLeading`: **the twisted form of `exists_flowLeading`.** The same map is injective on the singular
  vectors and maps them
  onto `ρ ⊗ F`.

*Proof.* `θ_T = Θ ∘ τ`, where `τ : T(A) → T(V)` is the twist of the inclusion of the closed vectors
(`exists_twistInclusion`) and `Θ : T(V) → ρ ⊗ F` the leading map of `T(V)` (`exists_twistAbsorption`). Both commute with
the zero modes and the energies, and `τ` maps `𝔤̂T(A)` into `𝔤̂T(V)`, on which `Θ` vanishes; so `θ_T` induces a map
`θ̄` from `T(A)/𝔤̂T(A)` to `ρ ⊗ F`. Take a basis of the closed vectors indexed by the free words
(`exists_closedFlow_basis_freeWords`). The classes of the vectors `e^{-(K+1)} [a v_ω]` span `T(A)/𝔤̂T(A)`
(`twistCoinv_basis`), and `τ` maps them to the vectors `e^{-(K+1)} a v_ω` of `T(V)`, whose images under `Θ` form a basis
of `ρ ⊗ F`. So `θ̄` is injective (`LinearMap.injective_of_linearIndependent`), its range is `ρ ⊗ F`, and the kernel of
`θ_T` is `𝔤̂T(A)`.

`exists_twistFlowLeading`: the kernel of `θ_T` is `𝔤̂T(A)`, so `θ_T` is injective on the complement `T(A)^sing`
(`isCompl_twistSingular`), and every value `θ_T(v)` is the value at the singular part of `v`.
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open scoped TensorProduct

variable {K : Type u} [Field K] [Algebra ℚ K] {I J : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {q : Fin n} (hq : (q : ℕ) = 0) {Ψ : K} {g : Fin n → ℕ} (ρ : GlRep K (rowParity (n := n) p) J) [Finite J]
  (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) (hg : IsFlowShape q g)

include hΨ hg

/-- **The twisted leading map.** There is a linear map `θ` from `T(A)` onto `ρ ⊗ F`, where `F` consists of the
polynomials in the letters `biModes` of the two-sided table (`biMaps`) with `k = 0`, such that

* its kernel is the span `𝔤̂T(A)` of the vectors `X₍ₘ₎v`, `m < 0`, so that it identifies the coinvariants
  `T(A)/𝔤̂T(A)` with `ρ ⊗ F`;
* it transforms the zero modes of the currents of `𝔤𝔩(M|L)` (for the module with the flow) into the action `lineOp` on
  `ρ ⊗ F`;
* it transforms the energy `E_T` into the energy `modeEnergy` of the table plus `c₀' = (M - L) α(α - 1)/2`.

The map is `Θ ∘ τ`, the leading map of `T(V)` (`exists_twistAbsorption`) after the twist of the inclusion
(`exists_twistInclusion`). -/
theorem exists_twistLeadingMap :
    ∃ θ : (twistFlowModule q hq Ψ g ρ).carrier →ₗ[K] (J →₀ K) ⊗[K] LineFree K (n + 0) p,
      LinearMap.ker θ = twistCreationSpan hq Ψ g ρ ∧
      LinearMap.range θ = tensorIn (J →₀ K) (letterSpan (commOPE K (linePar (n + 0) p))
        (biModes I (leftFlow (flowDiagram g) n 0) (rightFlow (flowDiagram g) n 0))) ∧
      (∀ (x : I × I) v, θ ((twistFlowModule q hq Ψ g ρ).mod.act 0 (reductionCurr p q Ψ x) v) =
        lineOp (n + 0) (innerRep ρ) x (θ v)) ∧
      ∀ v, θ (twistEnergy hq Ψ ρ hg v) =
        modeEnergy (n + 0) p (biFreeDeg I) (flowBlockWeight (leftFlow (flowDiagram g) n 0) ρ) (θ v) +
          (twistShift p (g q) : K) • θ v := by
  obtain ⟨Θ, -, hΘc, hΘ0, hΘE, hΘb⟩ := exists_twistAbsorption hq ρ hg
  obtain ⟨τ, hτa, hτE, hτv⟩ := exists_twistInclusion hq ρ hg
  obtain ⟨g', c, -, hgc, γ, _, g₀, hg₀, v, hvc, hvE, hvC, hvr, hvb⟩ :=
    exists_closedFlow_basis_freeWords hq ρ hΨ hg
  -- the classes `[e^{-(K+1)} a v_ω]` span the coinvariants, and their images form a basis of `ρ ⊗ F`
  obtain ⟨-, hsp⟩ := twistCoinv_basis hq ρ hg _ v hvc hvb WellOrderingRel
  obtain ⟨hli, hsp'⟩ := hΘb g' c hgc g₀ hg₀ v hvE hvC hvr WellOrderingRel
  -- `Θ ∘ τ` vanishes on `𝔤̂T(A)`, since `τ` maps it into `𝔤̂T(V)`
  let θ : (twistFlowModule q hq Ψ g ρ).carrier →ₗ[K] (J →₀ K) ⊗[K] LineFree K (n + 0) p := Θ ∘ₗ τ
  have hθ : ∀ v, θ v = Θ (τ v) := fun _ => rfl
  have hker : twistCreationSpan hq Ψ g ρ ≤ LinearMap.ker θ := by
    rw [twistCreationSpan, Submodule.span_le]
    rintro _ ⟨a, m, u, hm, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hθ, hτa]
    exact hΘc _ (Submodule.subset_span ⟨a, m, τ u, hm, rfl⟩)
  -- the map of the coinvariants maps the classes to the basis of `ρ ⊗ F`
  let θbar := (twistCreationSpan hq Ψ g ρ).liftQ (M₂ := (J →₀ K) ⊗[K] LineFree K (n + 0) p) θ hker
  have hθbar : ∀ x, θbar (Submodule.Quotient.mk x) = θ x := fun x => Submodule.liftQ_apply _ _ x
  have hinj : Function.Injective θbar := by
    refine LinearMap.injective_of_linearIndependent (N := (J →₀ K) ⊗[K] LineFree K (n + 0) p) (f := θbar) hsp ?_
    convert hli using 1
    funext i
    rw [Function.comp_apply, hθbar, hθ, hτv]
  refine ⟨θ, le_antisymm (fun x hx => ?_) hker, ?_, fun x v => ?_, fun v => ?_⟩
  · -- a vector of the kernel has the class zero
    have h1 : θbar (Submodule.Quotient.mk x) = θbar 0 := by
      rw [hθbar, map_zero]
      exact hx
    exact (Submodule.Quotient.mk_eq_zero _).mp (hinj h1)
  · -- the range is spanned by the images of the classes
    have h2 : LinearMap.range θ = LinearMap.range θbar :=
      (Submodule.range_liftQ (twistCreationSpan hq Ψ g ρ) (M₂ := (J →₀ K) ⊗[K] LineFree K (n + 0) p) θ hker).symm
    rw [h2, LinearMap.range_eq_map, ← hsp, Submodule.map_span, ← Set.range_comp, ← hsp']
    congr 2
    funext i
    rw [Function.comp_apply, hθbar, hθ, hτv]
  · rw [hθ, hθ, hτa, hΘ0]
  · rw [hθ, hθ, hτE, hΘE]

/-- **The twisted form of `exists_flowLeading`.** There is a linear map `θ` from `T(A)` to `ρ ⊗ F`, where `F`
consists of the
polynomials in the letters `biModes` of the two-sided table (`biMaps`) with `k = 0`, such that

* its values are in `ρ ⊗ F`;
* it transforms the zero modes of the currents of `𝔤𝔩(M|L)` (for the module with the flow) into the action `lineOp` on
  `ρ ⊗ F`;
* it transforms the energy `E_T` into the energy `modeEnergy` of the table plus `c₀' = (M - L) α(α - 1)/2`;
* it is injective on the singular vectors, and every element of `ρ ⊗ F` is the image of a singular vector. -/
theorem exists_twistFlowLeading :
    ∃ θ : (twistFlowModule q hq Ψ g ρ).carrier →ₗ[K] (J →₀ K) ⊗[K] LineFree K (n + 0) p,
      (∀ v, θ v ∈ tensorIn (J →₀ K) (letterSpan (commOPE K (linePar (n + 0) p))
        (biModes I (leftFlow (flowDiagram g) n 0) (rightFlow (flowDiagram g) n 0)))) ∧
      (∀ (x : I × I) v, θ ((twistFlowModule q hq Ψ g ρ).mod.act 0 (reductionCurr p q Ψ x) v) =
        lineOp (n + 0) (innerRep ρ) x (θ v)) ∧
      (∀ v, θ (twistEnergy hq Ψ ρ hg v) =
        modeEnergy (n + 0) p (biFreeDeg I) (flowBlockWeight (leftFlow (flowDiagram g) n 0) ρ) (θ v) +
          (twistShift p (g q) : K) • θ v) ∧
      (∀ v ∈ twistSingular hq Ψ g ρ, θ v = 0 → v = 0) ∧
      ∀ z ∈ tensorIn (J →₀ K) (letterSpan (commOPE K (linePar (n + 0) p))
        (biModes I (leftFlow (flowDiagram g) n 0) (rightFlow (flowDiagram g) n 0))),
          ∃ v ∈ twistSingular hq Ψ g ρ, θ v = z := by
  obtain ⟨θ, hker, hrange, hzero, hE⟩ := exists_twistLeadingMap hq ρ hΨ hg
  have hc := isCompl_twistSingular hq ρ hΨ hg
  refine ⟨θ, fun v => hrange ▸ LinearMap.mem_range_self θ v, hzero, hE, fun v hv h0 => ?_, fun z hz => ?_⟩
  · -- a singular vector in the kernel `𝔤̂T(A)` is zero
    have h1 : v ∈ twistCreationSpan hq Ψ g ρ := hker ▸ LinearMap.mem_ker.mpr h0
    exact Submodule.disjoint_def.mp hc.disjoint v hv h1
  · -- the value at a vector is the value at its singular part
    rw [← hrange] at hz
    obtain ⟨w, rfl⟩ := hz
    obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp (hc.sup_eq_top ▸ Submodule.mem_top :
      w ∈ twistSingular hq Ψ g ρ ⊔ twistCreationSpan hq Ψ g ρ)
    have ht' : θ t = 0 := LinearMap.mem_ker.mp (hker ▸ ht)
    exact ⟨s, hs, ((map_add θ s t).trans ((congrArg (θ s + ·) ht').trans (add_zero (θ s)))).symm⟩

end W1Infinity.BRST.Hook
