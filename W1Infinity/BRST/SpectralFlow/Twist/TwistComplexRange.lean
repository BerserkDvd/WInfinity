module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistBasis

/-!
# The letters of the twist in the BRST complex

Let `q = 0`, so that the indices `I` of `𝔤𝔩(M|L)` lie in the first column with the block row `r₀`, let `g` be a flow
with `α = g q`, and `ρ` a representation of `𝔤𝔩(M+n|L)`. The letters of the twist are the modes
`e_{u,m} = Ê_{u,r₀}(-m)`, `u ∈ I` even, `1 ≤ m ≤ α`, of the currents of the affine algebra `V` of `𝔭` with the letters
of `ρ`; their images span the subspace `R₊V` (`twistLetterRange`). The algebra `V` maps into the BRST complex
`ComplexExt` (`toComplexExt`).

* `twistComplexRange`: **the subspace `R₊C` of the complex**: the span of the images of the modes `(-m)` of the images
  of the currents `Ê_{u,r₀}` in the complex, for the letters `(u, m)` of the twist. The map `toComplexExt` maps `R₊V`
  into `R₊C`, since it is a homomorphism of vertex algebras.
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE

variable {K : Type u} [Field K] [Algebra ℚ K] {I J : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {q : Fin n} (hq : (q : ℕ) = 0) (Ψ : K) {g : Fin n → ℕ} (ρ : GlRep K (rowParity (n := n) p) J)

/-- **The span `R₊C` of the images of the letters of the twist in the BRST complex**: the images of the modes `(-m)`
of the images `toComplexExt Ê_{u,r₀}` of the currents, for the letters `e_{u,m}` of the twist, `u ∈ I` even and
`1 ≤ m ≤ g q`. -/
def twistComplexRange : Submodule K (ComplexExt q Ψ ρ) :=
  ⨆ j, LinearMap.range (prod (𝕜 := K) (twistLetter (p := p) hq Ψ (g := g) j).2
    (toComplexExt q Ψ ρ (Voa.gen ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (twistLetter hq Ψ j).1))))

end W1Infinity.BRST.Hook
