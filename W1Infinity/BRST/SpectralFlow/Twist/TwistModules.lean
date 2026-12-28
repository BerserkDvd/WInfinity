module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistData
public import W1Infinity.BRST.SpectralFlow.Reduction.FlowShape
public import W1Infinity.BRST.SpectralFlow.CornerFlowLines

/-!
# The modules with the twist

Let `p` be the parities of the indices of `𝔤𝔩(M|L)`, in the first column `q = 0` of the Drinfeld–Sokolov reduction
from `𝔤𝔩(M+n|L)`, let `ρ` be a representation of `𝔤𝔩(M+n|L)` and `g` a flow with the value `α = g_0`. Let
`A = flowCohomology q g Ψ ρ 0` be the Drinfeld–Sokolov reduction of the Weyl module of `ρ` with the flow, a module
over the reduction `HookReduction p q Ψ` with its sign operator (`flowBundled`).

* `twistFlowModule`: **the module `T(A)`**, the tower of twists of `A` for the data `twistData`: the unflowed modes
  `e_{u,m} = Ê_{u,r₀}(-m)`, `u ∈ I` even, `1 ≤ m ≤ α`, are inverted. For `α = 0` or `M = 0` the list is empty and
  `T(A) = A` (`twistFlowModule_of_eq_zero`, `twistFlowModule_of_odd`).
* `twistFlowLineCohomology`: **the line cohomology with the twist**, the BRST cohomology of
  `T(A) ⊗ V^{1-Ψ}_μ ⊗ ghosts` relative to `𝔤𝔩(M|L)`, in every ghost number, a module over the corner algebra
  `hookBRSTH0 p q Ψ` (`twistFlowLineCohomologyAct`, `twistFlowLineModule`). It is defined exactly as
  `flowLineCohomology`, with `T(A)` in place of `A`.
* `twistLine`: **the line space**, the homomorphisms from a representation `σ` of `𝔤𝔩(M|L)` to `T(A)` for the currents
  of `𝔤𝔩(M|L)` of the reduction. These are the currents for the module with the flow. With the currents without the
  flow this is the space of homomorphisms from `σ ⊗ (-α str)`, as in `flowLine q g Ψ ρ (σ.addStr (-α))`.
  If the basis of `σ` is finite, every even vertex algebra that maps to the coset acts on this space (`twistLineAct`).
* `twistFlowLine`: **the module of `Y_{L,M,N}[Ψ]` with the twist** for irrational `Ψ`. For `N ≤ M` it is `brstFlowLine`,
  and for `M < N` the third label `ν` gives the flow `columnFlow (N - M) ν`. For `ν` with fewer than `N - M` columns and
  for `M = 0` it is `brstFlowLine` as well (`twistFlowLine_eq_brstFlowLine`, `twistFlowLine_zero_eq_brstFlowLine`).
* `isFlowShape_columnFlow`: the flow of a Young diagram satisfies the conditions `IsFlowShape` for the first column.

The twist is a twisting functor, applied once for each of the commuting operators `e_{u,m}`: the localization at the
operator, modulo the image of the module, as in Futorny and Křižka for affine Lie algebras (arXiv:2002.05586,
section 4.3). Together the steps give the top local cohomology along `{e_{u,m} = 0}`. For `α = 0`, or for `M = 0`,
nothing is inverted (`twistTower` of the empty list), and the modules defined here are the modules without the twist.
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE W1Inf
open Cohomology (VertexSuperModule ModuleSign)
open Twisting (BundledSignedModule twistTower)

namespace Hook

variable {K : Type u} [Field K] [Algebra ℚ K] {I J J' : Type} [Fintype I] [DecidableEq I] {p : I → Parity} {n : ℕ}

/-- The Drinfeld–Sokolov reduction with the flow, in the ghost number zero, as a module over the reduction with its
sign operator. -/
def flowBundled (q : Fin n) (g : Fin n → ℕ) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J) :
    BundledSignedModule K (HookReduction p q Ψ) :=
  ⟨flowCohomology q g Ψ ρ 0, flowModule q g Ψ ρ 0, flowSign q g Ψ ρ 0⟩

variable (q : Fin n) (hq : (q : ℕ) = 0) (Ψ : K) (g : Fin n → ℕ) (ρ : GlRep K (rowParity (n := n) p) J)

/-- **The module `T(A)`**: the reduction `A = flowCohomology q g Ψ ρ 0` with the flow, twisted at the modes
`Ê_{u,r₀}(-m)` for the even `u ∈ I` and `1 ≤ m ≤ g q`. -/
def twistFlowModule : BundledSignedModule K (HookReduction p q Ψ) :=
  twistTower (twistData p q Ψ hq g) (flowBundled q g Ψ ρ)

/-- For the flow zero on the column `q` the module with the twist is the reduction itself. -/
theorem twistFlowModule_of_eq_zero (h0 : g q = 0) : twistFlowModule q hq Ψ g ρ = flowBundled q g Ψ ρ := by
  rw [twistFlowModule, twistData_eq_nil p q Ψ hq h0, Twisting.twistTower_nil]

/-- **Without even indices the module with the twist is the reduction itself**: if all indices of `𝔤𝔩(M|L)` are odd,
as for `M = 0`, the list of the twist data is empty. -/
theorem twistFlowModule_of_odd (hp : ∀ a, p a ≠ Parity.even) : twistFlowModule q hq Ψ g ρ = flowBundled q g Ψ ρ := by
  have h : twistData p q Ψ hq g = [] := by simp [twistData, evenIndices, hp]
  rw [twistFlowModule, h, Twisting.twistTower_nil]

variable (μ : GlRep K p J')

/-- **The line cohomology with the twist**: `H^i(T(A) ⊗ V^{1-Ψ}_μ ⊗ ghosts)` relative to `𝔤𝔩(M|L)`. -/
abbrev twistFlowLineCohomology (i : ℤ) : Type u :=
  gaugeModuleH (reductionCurrents p q Ψ) (twistFlowModule q hq Ψ g ρ).sign μ i

/-- **The line cohomology with the twist is a module over every even vertex algebra `C` with a homomorphism to the
corner algebra** `hookBRSTH0 p q Ψ`. -/
@[reducible] def twistFlowLineCohomologyAct {C : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C]
    (f : VertexAlgHom K C (hookBRSTH0 p q Ψ)) (i : ℤ) :
    VertexModule K C (twistFlowLineCohomology q hq Ψ g ρ μ i) :=
  gaugeModuleAct (reductionCurrents p q Ψ) (twistFlowModule q hq Ψ g ρ).sign μ f i

/-- The line cohomology with the twist as a module over the corner algebra `hookBRSTH0 p q Ψ`. -/
@[reducible] def twistFlowLineCohomologyModule (i : ℤ) :
    VertexModule K (hookBRSTH0 p q Ψ) (twistFlowLineCohomology q hq Ψ g ρ μ i) :=
  twistFlowLineCohomologyAct q hq Ψ g ρ μ (VertexAlgHom.id _) i

/-- The line cohomology with the twist, bundled with its vector space. -/
def twistFlowLineModule (i : ℤ) : BundledVertexModule (⟨hookBRSTH0 p q Ψ⟩ : BundledVertexAlgebra K) :=
  letI := twistFlowLineCohomologyModule q hq Ψ g ρ μ i
  ⟨twistFlowLineCohomology q hq Ψ g ρ μ i⟩

/-! ### The line space -/

/-- **The line space with the twist**: the homomorphisms from the representation `σ` of `𝔤𝔩(M|L)` to the module
`T(A)`, for the currents of `𝔤𝔩(M|L)` of the reduction, that is for the currents of the module with the flow. -/
abbrev twistLine (σ : GlRep K p J') : Submodule K (J' → (twistFlowModule q hq Ψ g ρ).carrier) :=
  moduleHoms (twistFlowModule q hq Ψ g ρ).mod (reductionCurrents p q Ψ).X σ

/-- **If the basis of `σ` is finite, the line space with the twist is a module over every even vertex algebra that maps
to the coset** `hookCoset p q Ψ`: an element acts on every component by the modes of its image in the reduction. -/
@[reducible] def twistLineAct {C : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C]
    (f : VertexAlgHom K C (hookCoset p q Ψ).carrier) (σ : GlRep K p J') [Finite J'] :
    VertexModule K C (twistLine q hq Ψ g ρ σ) :=
  moduleHomsAct (twistFlowModule q hq Ψ g ρ).mod (reductionCurrents p q Ψ).X σ (reductionCurrents p q Ψ).par
    ((reductionCoset p q Ψ).valHom.comp ((cosetClass p q Ψ).comp f))
    fun c x m => mem_commutant.mp ((cosetClass p q Ψ).comp f c).2 x m

/-- The components of the image of a homomorphism under the action. -/
theorem twistLineAct_act {C : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C]
    (f : VertexAlgHom K C (hookCoset p q Ψ).carrier) (σ : GlRep K p J') [Finite J'] (m : ℤ) (c : C)
    (Φ : twistLine q hq Ψ g ρ σ) (j : J') :
    ((twistLineAct q hq Ψ g ρ f σ).act m c Φ).1 j =
      (twistFlowModule q hq Ψ g ρ).mod.act m (cosetClass p q Ψ (f c)).1 (Φ.1 j) :=
  moduleHomsAct_act _ _ _ _ _ _ m c Φ j

end Hook

/-! ### The flows of Young diagrams -/

/-- **The flow of a Young diagram has the conditions `IsFlowShape`** for the first column, for every diagram. -/
theorem isFlowShape_columnFlow {n : ℕ} (hn : 0 < n) (ν : YoungDiagram) :
    Hook.IsFlowShape (firstColumn hn) (columnFlow n ν) where
  mono := monotone_columnFlow n ν
  const _ hi := congrArg _ (Fin.ext (Nat.le_zero.mp (Fin.le_def.mp hi)))

/-! ### The corner algebra -/

section Corner

open Hook

variable {K : Type u} [Field K] [Algebra ℚ K] {Ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ)

/-- **The module of `Y_{L,M,N}[Ψ]` with the twist**, in the ghost number `i`. For `M < N` it is the line cohomology
with the twist for the first column of the reduction from `𝔤𝔩(N|L)`, the flow of `ν` and the representations of the
types `l` and `m`, pulled back along the isomorphism of the corner algebras; for `N ≤ M` it is `brstFlowLine`. -/
def twistFlowLine (L M N : ℕ) (ν l m : YoungDiagram) (i : ℤ) : BundledVertexModule (brstCorner L M N Ψ) :=
  if h : M < N then
    (twistFlowLineModule (firstColumn (Nat.sub_pos_of_lt h)) rfl Ψ (columnFlow (N - M) ν)
      (contraRep K (rowParity (blockParity M L)) l) (coRep K (blockParity M L) m) i).comap
        (hookBRSTEquivOfLt hΨ L h _).symm.hom
  else brstFlowLine hΨ L M N ν l m i

/-- For `M < N` the module with the twist is the line cohomology with the twist. -/
theorem twistFlowLine_of_lt (L : ℕ) {M N : ℕ} (ν l m : YoungDiagram) (i : ℤ) (h : M < N) :
    twistFlowLine hΨ L M N ν l m i =
      (twistFlowLineModule (firstColumn (Nat.sub_pos_of_lt h)) rfl Ψ (columnFlow (N - M) ν)
        (contraRep K (rowParity (blockParity M L)) l) (coRep K (blockParity M L) m) i).comap
          (hookBRSTEquivOfLt hΨ L h _).symm.hom :=
  dite_eq_left h

/-- For `N ≤ M` the module with the twist is `brstFlowLine`. -/
theorem twistFlowLine_of_le (L : ℕ) {M N : ℕ} (ν l m : YoungDiagram) (i : ℤ) (h : N ≤ M) :
    twistFlowLine hΨ L M N ν l m i = brstFlowLine hΨ L M N ν l m i :=
  dite_eq_right (not_lt.mpr h)

/-- **For `ν` with fewer than `N - M` columns the module with the twist is the module with three labels**: then
`α = 0`, and nothing is inverted. -/
theorem twistFlowLine_eq_brstFlowLine (L : ℕ) {M N : ℕ} (ν l m : YoungDiagram) (i : ℤ) (h : M < N)
    (hν : (0, N - M - 1) ∉ ν) : twistFlowLine hΨ L M N ν l m i = brstFlowLine hΨ L M N ν l m i := by
  rw [twistFlowLine_of_lt hΨ L ν l m i h, brstFlowLine_of_lt hΨ L ν l m i h]
  -- the value of the flow on the first column is the length of the column `N - M - 1` of `ν`, which is zero
  have h0 : columnFlow (N - M) ν (firstColumn (Nat.sub_pos_of_lt h)) = 0 := by
    simp only [columnFlow, firstColumn, Nat.sub_zero]
    exact Nat.eq_zero_of_not_pos fun h' => hν (YoungDiagram.mem_iff_lt_colLen.mpr h')
  unfold twistFlowLineModule twistFlowLineCohomologyModule twistFlowLineCohomologyAct twistFlowLineCohomology
  rw [twistFlowModule_of_eq_zero _ rfl Ψ _ _ h0]
  rfl

/-- **For `M = 0` the module with the twist is the module with three labels**: all indices of `𝔤𝔩(0|L)` are odd, so
nothing is inverted. -/
theorem twistFlowLine_zero_eq_brstFlowLine (L N : ℕ) (ν l m : YoungDiagram) (i : ℤ) (h : 0 < N) :
    twistFlowLine hΨ L 0 N ν l m i = brstFlowLine hΨ L 0 N ν l m i := by
  rw [twistFlowLine_of_lt hΨ L ν l m i h, brstFlowLine_of_lt hΨ L ν l m i h]
  -- the indices of `𝔤𝔩(0|L)` are odd
  have hodd : ∀ a : Fin (0 + L), blockParity 0 L a ≠ Parity.even := fun a h => by
    obtain ⟨j, rfl⟩ : ∃ j : Fin L, a = Fin.natAdd 0 j := ⟨a.cast (Nat.zero_add L), Fin.ext (by simp)⟩
    rw [blockParity, Fin.append_right] at h
    exact absurd h (by decide)
  unfold twistFlowLineModule twistFlowLineCohomologyModule twistFlowLineCohomologyAct twistFlowLineCohomology
  rw [twistFlowModule_of_odd _ rfl Ψ _ _ hodd]
  rfl

end Corner

end W1Infinity.BRST
