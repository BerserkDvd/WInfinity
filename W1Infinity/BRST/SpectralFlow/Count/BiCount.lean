module

public import W1Infinity.Boxes.BiLegs
public import W1Infinity.BRST.SpectralFlow.Count.BiModes
public import W1Infinity.BRST.SpectralFlow.Count.FlowCount
public import W1Infinity.BRST.SpectralFlow.Count.SourceCount

/-!
# The table of free letters for every third label: equivariant maps and plane partitions

Let `N ≥ M`, `n = N - M`, and let `ν` be a Young diagram with `(M, N) ∉ ν`. Let `k` be the number of the cells
`(t, n + t)` of `ν` on the diagonal `n` (`k = exitRow ν n`), so `k ≤ M`. Choose `k` of the even indices of `𝔤𝔩(M|L)`,
the *right block*. The other indices form the index set `I` of `𝔤𝔩(M - k|L)`. In `𝔤𝔩(N|L)` there are the indices of `I`
and `n + k` even ones, the *left block*. Let `g = leftFlow ν n k` with the `n + k` gaps `γ_j`, and let `g'` be the flow
`rightFlow ν n k` with the `k` gaps `γ'_r` (`W1Infinity.Boxes.BiGaps`).

**The table.** `F` is the algebra of the supercommuting letters (`LineFree K (n + k + k) p`)

| letter | under `𝔤𝔩(M - k|L)` | weight | condition |
|---|---|---|---|
| `t_j₍₋ᵢ₎`, `j < n + k` | even, invariant | `i` | `i ≥ 1`, `γ_j + i` is not a gap of `g` |
| `t̄_r₍₋ᵢ₎ = t_{n+k+r}₍₋ᵢ₎`, `r < k` | even, invariant | `i` | `i ≥ 1`, `γ'_r + i` is not a gap of `g'` |
| `x_a₍₋w₋₁₎`, `a ∈ I` | dual of the defining representation | `w` | `w ≥ 0` is not a gap of `g` |
| `y_a₍₋ᵢ₎`, `a ∈ I` | defining representation | `i` | `i ≥ 1`, `i - 1` is not a gap of `g'` |

(`biModes`, `biFreeDeg`; the conditions for the letters `t_j` and `t̄_r` are `mem_biModes_castAdd`,
`mem_biModes_natAdd`). Let `ρ` be a representation of `𝔤𝔩(N|L)` of contravariant type `λ`, with the rows of the left
block and of `I`, and let a basis vector of `ρ` have the weight `∑_j γ_j wt(j)` (`flowBlockWeight`). Let `σ` be a
representation of `𝔤𝔩(M|L)` of contravariant type `μ`, with the rows of the right block and of `I`, and let a basis
vector of `σ` have the weight `-∑_r (γ'_r + 1) wt(r)` (`srcBlockWeight`). `biMaps` is the space of the maps from `σ` to
`ρ ⊗ F` that commute with `𝔤𝔩(M - k|L)` and raise the weight by `w` (`srcWeightMaps`).

When `k = 0` and `ν` has at most `n - 1` columns, compare the letters in
`W1Infinity.BRST.SpectralFlow.LeadingTerms.FlowLetters`. The bound below concerns `biMaps`.
It does not require a Lean identification with `flowMaps`.

For `ν` with `n` columns, the letters `x_a` of weight `w < g_0` replace letters `y_a` by duality: the
holes (`HoleSteps`) for odd `a`, and for even `a` the letters that are inverted in the modules with the
twist (`twistFlowModule`, `InverseHoles`). For `M = 0` all indices are odd.

* `dimLE_biMaps`: **the bound by two-sided chains** for the maps that contain only letters with modes `≥ -N`, with `D`
  and `E` steps, `D, E` large. This holds for every two flows `g` and `g'`, if `g` has at least as many gaps as `g'`.
* `dimLE_biMaps_states`: **the equivariant maps of the weight `w_Λ + d` are not more numerous than the plane partitions
  with the asymptotic Young diagrams `ν`, `λ`, `μᵗ` that do not contain the box `(L, M, N)` and have `d` boxes outside
  of the legs.** Here `w_Λ` is the weight of the legs (`biLegsWeight`), `M = k + (M - k)` and `N = M + n`.
* `finite_biMaps`, `finrank_biMaps_le`, `biMaps_eq_bot`: the spaces have finite dimensions, the dimension for the weight
  `w_Λ + d` is at most the number of these plane partitions, and the space is zero for the weights `w < w_Λ`.

The upper bound applies to every `ν` with `(M, N) ∉ ν`. It plays the role of
`finrank_flowMaps_le` and `card_flowChain_le` for the two flows together.

*Proof.* As for `dimLE_flowMaps`: the letters are renamed into the letters with the modes adapted to the two flows
(`DimLE.of_srcLineShift`): `t_j₍₋ᵢ₎` becomes `t_j₍₋(γ_j + i) - 1₎`, and `t̄_r₍₋ᵢ₎` becomes `t̄_r₍₋(γ'_r + 1 + i)₎`. Then
`dimLE_cols` gives the bound by two-sided chains. A space of finite dimension contains only letters with modes `≥ -N`
for some `N` (`exists_modes_ge`), and the chains of the weight `w_Λ + d` with `(M - k, L) ∉ r_0` embed into the plane
partitions (`biChainStates`, with `isBiGaps_flows`).
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE GlRep
open scoped TensorProduct

section Maps

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type u} [Fintype I] [DecidableEq I] {n k : ℕ} {p : I → Parity}
  {J J' : Type*}

variable (g' : Fin k → ℕ) in
/-- **The weight of a basis vector of the source**: `-∑_r (γ'_r + 1) wt_j(r)`, where the sum runs over the `k` rows
of the right block. For a representation of contravariant type the weights `wt_j(r)` are not positive. -/
def srcBlockWeight (σ : GlRep K (rowParity (n := k) p) J') (j : J') : ℤ :=
  -∑ r : Fin k, ((gap g' r : ℤ) + 1) * σ.wt j (.inl r)

variable (g : Fin n → ℕ) (g' : Fin k → ℕ) in
/-- **The equivariant maps of the weight `w` of the two-sided table**: the maps from the representation `σ` of `𝔤𝔩(M|L)`
to `ρ ⊗ F`, where `ρ` is a representation of `𝔤𝔩(N|L)` and `F` consists of the polynomials in the letters `biModes`,
that commute with the matrix units of `𝔤𝔩(I)` and raise the weight by `w`. A basis vector of `ρ` has the weight
`∑_j γ_j wt(j)`, and a basis vector of `σ` the weight `-∑_r (γ'_r + 1) wt(r)`. -/
abbrev biMaps (ρ : GlRep K (rowParity (n := n) p) J) (σ : GlRep K (rowParity (n := k) p) J') (w : ℤ) :
    Submodule K ((J' →₀ K) →ₗ[K] (J →₀ K) ⊗[K] LineFree K (n + k) p) :=
  srcWeightMaps (lineOp (n + k) (innerRep ρ)) (modeEnergy (n + k) p (biFreeDeg I) (flowBlockWeight g ρ))
    (tensorIn _ (letterSpan _ (biModes I g g'))) (innerRep σ) (srcBlockWeight g' σ) w

variable {g : Fin n → ℕ} {g' : Fin k → ℕ} {ρ : GlRep K (rowParity (n := n) p) J} {l : YoungDiagram}
  {σ : GlRep K (rowParity (n := k) p) J'} {m : YoungDiagram}

omit [Algebra ℚ K] in
/-- The weights of the basis vectors of the target as a combination of the diagonal matrix units. -/
private theorem flowBlockWeight_eq_gapWeight {J'' : Type*} (ρ : GlRep K (rowParity (n := n) p) J'') :
    flowBlockWeight g ρ = gapWeight (rowGap I g) ρ :=
  funext (flowBlockWeight_eq_sum g ρ)

omit [Algebra ℚ K] in
/-- The weights of the basis vectors of the source as a combination of the diagonal matrix units: the numbers
`colGap g'` are `-(γ'_r + 1)` for the rows of the right block and zero for the rows of `I`. -/
private theorem srcBlockWeight_eq_gapWeight {J'' : Type*} (σ : GlRep K (rowParity (n := k) p) J'') :
    srcBlockWeight g' σ = gapWeight (colGap I g') σ := by
  funext j
  rw [srcBlockWeight, gapWeight, Fintype.sum_sum_type, ← Finset.sum_neg_distrib]
  simp only [colGap, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero, neg_mul]

/-- **The bound by two-sided chains for finitely many letters.** Let `g` and `g'` be two flows with `n` and `k` gaps,
where `k ≤ n`, and let `ρ` and `σ` be of the contravariant types `l` and `m`. The equivariant maps of the two-sided
table of the weight `w` that contain only letters with modes `≥ -N` are bounded by the two-sided chains
`l = r_D, …, r_0 = s_0, …, s_E = m` of the weight `w` for the gaps of `g` and `g'` such that the cell `(M - k, L)` does
not belong to `r_0`, where `D > N + γ_s` for all `s`, `D ≥ N`, `E > N + γ'_r` for all `r`, and `E ≥ N`. -/
theorem dimLE_biMaps (hg : Monotone g) (hg' : Monotone g') (hkn : k ≤ n) (hρ : ρ.IsContravariant l)
    (hσ : σ.IsContravariant m) (w : ℤ) {N D E : ℕ} (hD : ∀ s, N + gap g s < D) (hND : N ≤ D)
    (hE : ∀ r, N + gap g' r < E) (hNE : N ≤ E) :
    DimLE (srcWeightMaps (lineOp (n + k) (innerRep ρ)) (modeEnergy (n + k) p (biFreeDeg I) (flowBlockWeight g ρ))
      (tensorIn _ (letterSpan _ {x | x ∈ biModes I g g' ∧ -(N : ℤ) ≤ x.2})) (innerRep σ) (srcBlockWeight g' σ) w)
        (BiChains (gaps g) (gaps g') l m D E w (evenCount p, oddCount p)) := by
  have : CharZero K := algebraRat.charZero K
  obtain ⟨d, ρ', e, he, hρ'⟩ := hρ.exists_fin_basis
  obtain ⟨d', σ', e', he', hσ'⟩ := hσ.exists_fin_basis
  -- the representation of the general linear algebra of all rows of the source
  let Y : GlRep K (setPar p (Finset.univ : Finset (Row k I))) (Fin d') := σ'.restrict Subtype.val_injective
  have hY : Y.IsContravariant m := hσ'.relabel (Equiv.subtypeUnivEquiv Finset.mem_univ) fun _ => rfl
  have hκ : gapWeight (fun i => colGap I g' i.1) Y = srcBlockWeight g' σ' := by
    rw [srcBlockWeight_eq_gapWeight]
    exact funext fun j => Finset.sum_coe_sort Finset.univ fun i => colGap I g' i * σ'.wt j i
  have h1 := dimLE_cols hg hg' hkn hρ' (D := D) (fun s => by have := hD s; omega) (E := E) (S' := Finset.univ)
    (fun a => Finset.mem_univ _) (fun r => iff_of_true (Finset.mem_univ _) (by have := hE r; omega)) hY w
  rw [hκ] at h1
  -- the letters `t_j₍₋ᵢ₎` and `t̄_r₍₋ᵢ₎` are replaced by `t_j₍₋(γ_j+i)-1₎` and `t̄_r₍₋(γ'_r+1+i)₎`
  let c : Fin (n + k) → ℕ := Fin.addCases (motive := fun _ => ℕ) (gap g) (gap g')
  have hc : ∀ j, c (Fin.castAdd k j) = gap g j := fun j => by simp only [c, Fin.addCases_left]
  have hc' : ∀ r, c (Fin.natAdd n r) = gap g' r := fun r => by simp only [c, Fin.addCases_right]
  refine DimLE.of_srcSource (σ' := innerRep σ') (κ' := srcBlockWeight g' σ') e' (fun x u => he'.map_op _ u)
    (fun u => ?_) (DimLE.of_srcTarget (τ' := innerRep ρ') (k' := flowBlockWeight g ρ') e.symm
      (he.symm.restrict Sum.inr_injective) (fun u => ?_)
        (DimLE.of_srcLineShift (n' := n + k) (ψ := id) (φt := fun s i => i - c s - 1) (φx := id) (φy := id)
          (δ' := biAligned I g g') (Q := biAlignedModes I g g' D E) (fun x hx => hx.1.1) ?_ ?_ ?_ ?_ h1))
  · -- the weights of the source
    rw [srcBlockWeight_eq_gapWeight, srcBlockWeight_eq_gapWeight]
    have h2 := map_wtOp_gapWeight (colGap I g') he'.map_op u
    rwa [LinearEquiv.coe_coe] at h2
  · -- the weights of the target
    rw [flowBlockWeight_eq_gapWeight, flowBlockWeight_eq_gapWeight]
    exact map_wtOp_gapWeight _ he.symm.map_op u
  · -- the new modes are negative
    rintro ⟨s | a | a, i⟩ ⟨⟨h2, -⟩, -⟩
    · change i - c s - 1 < 0
      omega
    · exact h2
    · exact h2
  · -- different letters are replaced by different letters
    rintro ⟨s | a | a, i⟩ - ⟨s' | a' | a', i'⟩ - h
    all_goals obtain ⟨h2, h3⟩ := Prod.ext_iff.mp h
    · obtain rfl : s = s' := Sum.inl_injective h2
      have h4 : i - c s - 1 = i' - c s - 1 := h3
      rw [show i = i' by omega]
    · exact absurd h2 Sum.inl_ne_inr
    · exact absurd h2 Sum.inl_ne_inr
    · exact absurd h2 Sum.inr_ne_inl
    · exact Prod.ext h2 h3
    · exact absurd (Sum.inr_injective h2) Sum.inl_ne_inr
    · exact absurd h2 Sum.inr_ne_inl
    · exact absurd (Sum.inr_injective h2) Sum.inr_ne_inl
    · exact Prod.ext h2 h3
  · -- the weights of the letters do not change
    rintro (s | a | a) i - -
    · induction s using Fin.addCases with
      | left j =>
        change biAligned I g g' (.inl (Fin.castAdd k j)) (i - c (Fin.castAdd k j) - 1) = -i
        rw [hc, biAligned_castAdd]
        ring
      | right r =>
        change biAligned I g g' (.inl (Fin.natAdd n r)) (i - c (Fin.natAdd n r) - 1) = -i
        rw [hc', biAligned_natAdd]
        ring
    · rfl
    · rfl
  · -- the new letters are those of `biAlignedModes`
    rintro ⟨s | a | a, i⟩ ⟨h2, h3⟩
    · induction s using Fin.addCases with
      | left j =>
        obtain ⟨h4, h5⟩ := mem_biModes_castAdd.mp h2
        change (Sum.inl (Fin.castAdd k j), i - c (Fin.castAdd k j) - 1) ∈ biAlignedModes I g g' D E
        rw [hc]
        have h6 := hD j
        refine mem_biAlignedModes_castAdd.mpr ⟨by omega, by omega, by omega, fun r h7 => h5 r (by omega)⟩
      | right r =>
        obtain ⟨h4, h5⟩ := mem_biModes_natAdd.mp h2
        change (Sum.inl (Fin.natAdd n r), i - c (Fin.natAdd n r) - 1) ∈ biAlignedModes I g g' D E
        rw [hc']
        have h6 := hE r
        refine mem_biAlignedModes_natAdd.mpr ⟨by omega, by omega, by omega, fun r' h7 => h5 r' (by omega)⟩
    · obtain ⟨h4, h5⟩ := h2
      change (Sum.inr (Sum.inl a), i) ∈ biAlignedModes I g g' D E
      exact ⟨h4, by omega, h5⟩
    · obtain ⟨h4, h5⟩ := h2
      change (Sum.inr (Sum.inr a), i) ∈ biAlignedModes I g g' D E
      exact ⟨h4, by omega, h5⟩

end Maps

/-! ### Plane partitions -/

section States

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type u} [Fintype I] [DecidableEq I] {p : I → Parity} {J J' : Type*}
  {ν : YoungDiagram} {n k : ℕ} (hk : exitRow ν n = k) {ρ : GlRep K (rowParity (n := n + k) p) J} {l : YoungDiagram}
  (hρ : ρ.IsContravariant l) {σ : GlRep K (rowParity (n := k) p) J'} {m : YoungDiagram} (hσ : σ.IsContravariant m)
include hk hρ hσ

omit hk in
/-- **A space of finite dimension of equivariant maps** contains only finitely many letters, so it is bounded by the
two-sided chains with `D` and `E` steps for some numbers `D` and `E`. -/
private theorem exists_dimLE_biMaps {w : ℤ}
    {U : Submodule K ((J' →₀ K) →ₗ[K] (J →₀ K) ⊗[K] LineFree K (n + k + k) p)}
    (hU : U ≤ biMaps (leftFlow ν n k) (rightFlow ν n k) ρ σ w) (hf : Module.Finite K U) : ∃ D E : ℕ,
      DimLE U (BiChains (gaps (leftFlow ν n k)) (gaps (rightFlow ν n k)) l m D E w (evenCount p, oddCount p)) := by
  have : CharZero K := algebraRat.charZero K
  have := hσ.finite
  obtain ⟨N, hN⟩ := exists_modes_ge hf fun f hf u => (hU hf).2.2 u
  refine ⟨N + ∑ s, gap (leftFlow ν n k) s + 1, N + ∑ r, gap (rightFlow ν n k) r + 1,
    (dimLE_biMaps (monotone_leftFlow ν n k) (monotone_rightFlow ν n k) (Nat.le_add_left k n) hρ hσ w
      (fun s => ?_) (by omega) (fun r => ?_) (by omega)).mono fun f hf => ⟨(hU hf).1, (hU hf).2.1, hN f hf⟩⟩
  · have := Finset.single_le_sum (fun r _ => Nat.zero_le (gap (leftFlow ν n k) r)) (Finset.mem_univ s)
    omega
  · have := Finset.single_le_sum (fun r' _ => Nat.zero_le (gap (rightFlow ν n k) r')) (Finset.mem_univ r)
    omega

/-- **The equivariant maps of the two-sided table are not more numerous than the plane partitions with three legs.** Let
`k` be the number of the cells of `ν` on the diagonal `n`, let `ρ` be a representation of `𝔤𝔩(N|L)` of contravariant
type `l`, and `σ` a representation of `𝔤𝔩(M|L)` of contravariant type `m`, where `M = k + (M - k)`, `M - k` and `L` are
the numbers of the even and of the odd indices of `I`, and `N = M + n`. The dimension of the space of the equivariant
maps of the weight `w_Λ + d` is bounded by the plane partitions with the asymptotic Young diagrams `ν`, `l`, `mᵗ` that
do not contain the box `(L, M, N)` and have `d` boxes outside of the legs. Here `w_Λ` is the weight of the legs. -/
theorem dimLE_biMaps_states (d : ℕ) :
    DimLE (biMaps (leftFlow ν n k) (rightFlow ν n k) ρ σ (biLegsWeight ν n l m + d))
      {T : AvoidStates (legs ![ν, l, m.transpose]) ![oddCount p, k + evenCount p, k + evenCount p + n] //
        T.1.size = d} := fun U hU hf => by
  obtain ⟨D, E, h⟩ := exists_dimLE_biMaps hρ hσ hU hf
  exact (h.of_embedding (biChainStates (isBiGaps_flows hk) hk (oddCount p) (evenCount p) d)) U le_rfl hf

/-- There are no equivariant maps of a weight smaller than the weight of the legs, because there are no two-sided
chains of such a weight. -/
private theorem biMaps_eq_bot_of_lt {w : ℤ} (hw : w < biLegsWeight ν n l m) :
    biMaps (leftFlow ν n k) (rightFlow ν n k) ρ σ w = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun f hf => ?_
  obtain ⟨D, E, h⟩ := exists_dimLE_biMaps hρ hσ ((Submodule.span_singleton_le_iff_mem f _).mpr hf)
    (Module.Finite.span_singleton K f)
  have : IsEmpty (BiChains (gaps (leftFlow ν n k)) (gaps (rightFlow ν n k)) l m D E w (evenCount p, oddCount p)) :=
    ⟨fun F => absurd (F.1.biLegsWeight_le (isBiGaps_flows hk)) (by rw [F.2.1]; omega)⟩
  exact Submodule.span_singleton_eq_bot.mp h.eq_bot

/-- **The spaces of the equivariant maps of the two-sided table have finite dimensions.** -/
theorem finite_biMaps (w : ℤ) : Module.Finite K (biMaps (leftFlow ν n k) (rightFlow ν n k) ρ σ w) := by
  by_cases hw : w < biLegsWeight ν n l m
  · rw [biMaps_eq_bot_of_lt hk hρ hσ hw]
    exact Module.Finite.bot K _
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, w = biLegsWeight ν n l m + d := ⟨(w - biLegsWeight ν n l m).toNat, by omega⟩
    exact (dimLE_biMaps_states hk hρ hσ d).finite

/-- **The upper bound.** The dimension of the space of the equivariant maps of the two-sided table of the weight
`w_Λ + d` is at most the number of the plane partitions with the asymptotic Young diagrams `ν`, `l`, `mᵗ` that do not
contain the box `(L, M, N)` and have `d` boxes outside of the legs. -/
theorem finrank_biMaps_le (d : ℕ) :
    Module.finrank K (biMaps (leftFlow ν n k) (rightFlow ν n k) ρ σ (biLegsWeight ν n l m + d)) ≤
      Nat.card {T : AvoidStates (legs ![ν, l, m.transpose]) ![oddCount p, k + evenCount p, k + evenCount p + n] //
        T.1.size = d} :=
  (dimLE_biMaps_states hk hρ hσ d).finrank_le

/-- **There are no equivariant maps of a weight smaller than the weight of the legs.** -/
theorem biMaps_eq_bot {w : ℤ} (hw : w < biLegsWeight ν n l m) :
    biMaps (leftFlow ν n k) (rightFlow ν n k) ρ σ w = ⊥ :=
  biMaps_eq_bot_of_lt hk hρ hσ hw

end States

end W1Infinity.BRST.Hook
