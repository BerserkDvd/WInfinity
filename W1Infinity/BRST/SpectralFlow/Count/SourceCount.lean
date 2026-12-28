module

public import W1Infinity.BRST.SpectralFlow.Count.LeftRows
public import W1Infinity.BRST.SpectralFlow.Count.SourceSteps

/-!
# Counting equivariant maps with two blocks of rows by two-sided chains

Let `g_0 ≤ ⋯ ≤ g_{n-1}` and `g'_0 ≤ ⋯ ≤ g'_{k-1}` be two flows, with the gaps `γ_s = g_s + s` and `γ'_r = g'_r + r`. The
first factor `𝔤𝔩(N|L)` has the rows `Row n I`: the `n` rows of the left block and the rows of `I`. The second factor
`𝔤𝔩(M|L)` has the rows `Row k I`: the `k` rows of the right block and the rows of `I`. In `BiCount`, for a third label
`ν` with `k` cells on the diagonal `N - M`, the left block consists of the `N - M` rows of the Jordan block and of `k`
further rows, the right block has `k` rows, `g` and `g'` are the flows `leftFlow` and `rightFlow` of `ν`, and
`I` is the index set of `𝔤𝔩(M - k|L)`. In this file the letters have the modes adapted to the two flows (`biAligned`):

* `t_s₍₋w₋₁₎`, `s < n`, of the weight `w - γ_s`, and `x_a₍₋w₋₁₎` of the weight `w`, for `w < D` not a gap of `g`, where
  `γ_s < w` for `t_s`;
* `t̄_r₍₋ᵢ₎ = t_{n+r}₍₋ᵢ₎`, `r < k`, of the weight `i - γ'_r - 1`, and `y_a₍₋ᵢ₎` of the weight `i`, for `1 ≤ i ≤ E` such
  that `i - 1` is not a gap of `g'`, where `γ'_r + 1 < i` for `t̄_r`.

The basis vectors of the source carry the weights `-∑_r (γ'_r + 1) wt_j(r)` of the rows of the right block (`colGap`).

* `biAlignedModes`, `biAligned`, `colGap`: the letters, their weights, and the numbers `-(γ'_r + 1)`.
* `biAligned_castAdd`, `biAligned_natAdd`, `mem_biAlignedModes_castAdd`, `mem_biAlignedModes_natAdd`: the weights and
  the conditions for the letters `t_s` of the left block and `t̄_r` of the right block.
* `dimLE_cols`: **the bound by two-sided chains.** Let `k ≤ n`, let `ρ` be a representation of `𝔤𝔩(N|L)` of
  contravariant type `l` with the weights `∑_s γ_s wt_j(s)`, and let `D` be larger than all gaps of `g`. Let `Y` be a
  representation of `𝔤𝔩(S')` of contravariant type `m`, where `S'` consists of `I` and, in the right block, of the rows
  `r` with `γ'_r < E`. The equivariant maps of the weight `w` from `Y` to `ρ ⊗ F` with letters in `biAlignedModes D E`
  are bounded by the two-sided chains

      l = r_D, …, r_1, r_0 = s_0, s_1, …, s_E = m

  of the weight `w` for the gaps of `g` and `g'` such that the cell `(M - k, L)` does not belong to `r_0`.

*Proof.* Induction on `E`. If `E` is a gap of `g'`, say `E = γ'_r`, then there are no letters with the mode `-(E + 1)`,
and the row `r` is removed from `S'` (`dimLE_srcBranchStep`). The weight changes by `(E + 1)(|m| - |ν|)`, and the
chains grow by a step `s_E ⊆ s_{E+1}` (`BiChain.exists_snocLeft_injective`). If `E` is not a gap of `g'`, then the
letters `y_a` and `t̄_r`, `r ∈ S'`, with the mode `-(E + 1)` have the weights `(E + 1) + Γ'(r)`, and they are absorbed
by `Y` (`dimLE_colStep`); the chains grow by a step `s_{E+1} ⊆ s_E`. For `E = 0` one has `S' = I`, the weights
of the source vanish, and the letters are those of `leftModes g D`. The letters `t̄_r` do not occur, so the letters can
be renamed into those of `LineFree K n p` (`DimLE.of_lineShift`, here the hypothesis `k ≤ n` is used), and
`dimLE_leftRows` gives the chains without steps on the side of `m`.
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE GlRep
open scoped TensorProduct

section Letters

variable (I : Type u) {n k : ℕ} (g : Fin n → ℕ) (g' : Fin k → ℕ)

/-- **The weights of the letters with the modes adapted to the two flows**: `t_s₍ₘ₎` has the weight `-m - 1 - γ_s` for
the rows `s < n` of the left block and `-m - 1 - γ'_r` for the rows `r < k` of the right block (the letters `t_{n+r}`),
`x_a₍ₘ₎` has the weight `-m - 1`, and `y_a₍ₘ₎` the weight `-m`. -/
def biAligned : Fin (n + k) ⊕ (I ⊕ I) → ℤ → ℤ
  | .inl s, m => Fin.addCases (motive := fun _ => ℤ) (fun j => -m - 1 - gap g j) (fun r => -m - 1 - gap g' r) s
  | .inr (.inl _), m => -m - 1
  | .inr (.inr _), m => -m

/-- **The letters with the modes adapted to the two flows**: `t_s₍₋w₋₁₎` with `γ_s < w < D` and `x_a₍₋w₋₁₎` with
`w < D`, where `w` is not a gap of `g`; `t_{n+r}₍₋ᵢ₎` with `γ'_r + 1 < i ≤ E` and `y_a₍₋ᵢ₎` with `1 ≤ i ≤ E`, where
`i - 1` is not a gap of `g'`. -/
def biAlignedModes (D E : ℕ) : Set ((Fin (n + k) ⊕ (I ⊕ I)) × ℤ) := {x | x.2 < 0 ∧
  Sum.elim (fun s => Fin.addCases (motive := fun _ => Prop)
      (fun j => (gap g j : ℤ) < -x.2 - 1 ∧ -x.2 - 1 < D ∧ ∀ r, -x.2 - 1 ≠ gap g r)
      (fun r => (gap g' r : ℤ) + 1 < -x.2 ∧ -x.2 ≤ E ∧ ∀ r', -x.2 - 1 ≠ gap g' r') s)
    (Sum.elim (fun _ => -x.2 - 1 < D ∧ ∀ r, -x.2 - 1 ≠ gap g r) fun _ => -x.2 ≤ E ∧ ∀ r, -x.2 - 1 ≠ gap g' r) x.1}

/-- The numbers `Γ'(r) = -(γ'_r + 1)` for the rows `r` of the right block, and zero for the rows of `I`. The weight of a
basis vector `j` of the source is `∑_r Γ'(r) wt_j(r)`. -/
def colGap : Row k I → ℤ := Sum.elim (fun r => -((gap g' r : ℤ) + 1)) fun _ => 0

variable {I g g'}

/-- The letter `t_s₍ₘ₎` of the left block has the weight `-m - 1 - γ_s`. -/
theorem biAligned_castAdd (j : Fin n) (m : ℤ) : biAligned I g g' (.inl (Fin.castAdd k j)) m = -m - 1 - gap g j := by
  simp only [biAligned, Fin.addCases_left]

/-- The letter `t̄_r₍ₘ₎ = t_{n+r}₍ₘ₎` of the right block has the weight `-m - 1 - γ'_r`. -/
theorem biAligned_natAdd (r : Fin k) (m : ℤ) : biAligned I g g' (.inl (Fin.natAdd n r)) m = -m - 1 - gap g' r := by
  simp only [biAligned, Fin.addCases_right]

/-- The letters `t_s₍ᵢ₎` of the left block in `biAlignedModes`: `i = -w - 1` with `γ_s < w < D`, `w` not a gap. -/
theorem mem_biAlignedModes_castAdd {D E : ℕ} {j : Fin n} {i : ℤ} :
    (.inl (Fin.castAdd k j), i) ∈ biAlignedModes I g g' D E ↔
      i < 0 ∧ (gap g j : ℤ) < -i - 1 ∧ -i - 1 < D ∧ ∀ r, -i - 1 ≠ gap g r := by
  simp only [biAlignedModes, Set.mem_ofPred_eq, Sum.elim_inl, Fin.addCases_left]

/-- The letters `t̄_r₍ᵢ₎` of the right block in `biAlignedModes`: `γ'_r + 1 < -i ≤ E`, `-i - 1` not a gap of `g'`. -/
theorem mem_biAlignedModes_natAdd {D E : ℕ} {r : Fin k} {i : ℤ} :
    (.inl (Fin.natAdd n r), i) ∈ biAlignedModes I g g' D E ↔
      i < 0 ∧ (gap g' r : ℤ) + 1 < -i ∧ -i ≤ E ∧ ∀ r', -i - 1 ≠ gap g' r' := by
  simp only [biAlignedModes, Set.mem_ofPred_eq, Sum.elim_inl, Fin.addCases_right]

end Letters

/-- With more letters there are more polynomials. -/
private theorem tensorIn_letterSpan_mono {K J I : Type*} [Field K] [Algebra ℚ K] {n : ℕ} {p : I → Parity}
    {P Q : Set ((Fin n ⊕ (I ⊕ I)) × ℤ)} (h : P ⊆ Q) :
    tensorIn (J →₀ K) (letterSpan (commOPE K (linePar n p)) P) ≤
      tensorIn (J →₀ K) (letterSpan (commOPE K (linePar n p)) Q) := by
  refine tensorIn_le fun v z hz => tmul_mem_tensorIn v ?_
  refine Submodule.span_mono ?_ hz
  rintro _ ⟨l, hl, rfl⟩
  exact ⟨l, fun x hx => h (hl x hx), rfl⟩

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type u} [DecidableEq I] [Fintype I] {n k : ℕ} {p : I → Parity}
  {g : Fin n → ℕ} {g' : Fin k → ℕ} (hg : Monotone g) (hg' : Monotone g') (hkn : k ≤ n) {d : ℕ}
  {ρ : GlRep K (rowParity (n := n) p) (Fin d)} {l : YoungDiagram} (hρ : ρ.IsContravariant l)
include hg hg' hkn hρ

/-- **The bound by two-sided chains.** Let `k ≤ n`, let `ρ` be a representation of `𝔤𝔩(N|L)` of contravariant type `l`,
where `D` is larger than all gaps of `g`, and let `Y` be a representation of `𝔤𝔩(S')` of contravariant type `m`, where
`S'` consists of the rows of `I` and of the rows `r` of the right block with `γ'_r < E`. The equivariant maps of the
weight `w` from `Y` with the weights `∑_r -(γ'_r + 1) wt_j(r)` to `ρ ⊗ F` with letters in `biAlignedModes D E` are
bounded by the two-sided chains `l = r_D, …, r_0 = s_0, …, s_E = m` of the weight `w` for the gaps of `g` and `g'` such
that the cell `(M - k, L)` does not belong to `r_0`. Here `M - k` and `L` are the numbers of the even and of the odd
indices of `I`. -/
theorem dimLE_cols {D : ℕ} (hD : ∀ s, gap g s < D) {E : ℕ} {S' : Finset (Row k I)}
    (hS : ∀ a, (.inr a : Row k I) ∈ S') (hSE : ∀ r, (.inl r : Row k I) ∈ S' ↔ gap g' r < E) {d' : ℕ}
    {Y : GlRep K (setPar p S') (Fin d')} {m : YoungDiagram} (hY : Y.IsContravariant m) (w : ℤ) :
    DimLE (srcWeightMaps (lineOp (n + k) (innerRep ρ))
      (modeEnergy (n + k) p (biAligned I g g') (flowBlockWeight g ρ))
      (tensorIn _ (letterSpan _ (biAlignedModes I g g' D E))) (setInner hS Y) (gapWeight (fun i => colGap I g' i.1) Y)
        w)
      (BiChains (gaps g) (gaps g') l m D E w (evenCount p, oddCount p)) := by
  induction E generalizing S' d' Y m w with
  | zero =>
    -- `S'` contains no rows of the right block, and the weights of the source vanish
    have h1 : ∀ r, (.inl r : Row k I) ∉ S' := fun r h => absurd ((hSE r).mp h) (Nat.not_lt_zero _)
    have hb : Function.Bijective (innerRow hS) := by
      refine ⟨innerRow_injective hS, ?_⟩
      rintro ⟨r | a, hi⟩
      · exact absurd hi (h1 r)
      · exact ⟨a, rfl⟩
    have hY' : (setInner hS Y).IsContravariant m := hY.relabel (Equiv.ofBijective (innerRow hS) hb) fun _ => rfl
    have h2 : gapWeight (fun i : S' => colGap I g' i.1) Y = fun _ => 0 := funext fun j =>
      Finset.sum_eq_zero fun i _ => by
        obtain ⟨r | a, hi⟩ := i
        · exact absurd hi (h1 r)
        · exact zero_mul _
    rw [h2, srcWeightMaps_const, add_zero]
    -- the representation `ρ` of the general linear algebra of all rows
    let X : GlRep K (setPar p (Finset.univ : Finset (Row n I))) (Fin d) := ρ.restrict Subtype.val_injective
    have hX : X.IsContravariant l := hρ.relabel (Equiv.subtypeUnivEquiv Finset.mem_univ) fun _ => rfl
    have hk : gapWeight (fun i => rowGap I g i.1) X = flowBlockWeight g ρ := funext fun j =>
      (Finset.sum_coe_sort Finset.univ fun i => rowGap I g i * ρ.wt j i).trans (flowBlockWeight_eq_sum g ρ j).symm
    have h3 := dimLE_leftRows hg hY' (gaps g') (fun a => Finset.mem_univ _)
      (fun s => iff_of_true (Finset.mem_univ _) (hD s)) hX w
    rw [hk] at h3
    -- the letters `t_s` of the left block keep their names and modes; there are no letters `t̄_r` and `y_a`
    let ψ : Fin (n + k) → Fin n := Fin.addCases (motive := fun _ => Fin n) id fun r => ⟨r, lt_of_lt_of_le r.2 hkn⟩
    let φt : Fin (n + k) → ℤ → ℤ := Fin.addCases (motive := fun _ => ℤ → ℤ) (fun _ m => m) fun _ _ => 0
    have hψ : ∀ j, ψ (Fin.castAdd k j) = j := fun j => by simp only [ψ, Fin.addCases_left, id]
    have hφt : ∀ j i, φt (Fin.castAdd k j) i = i := fun j i => by simp only [φt, Fin.addCases_left]
    have hφt' : ∀ r i, φt (Fin.natAdd n r) i = 0 := fun r i => by simp only [φt, Fin.addCases_right]
    have hP0 : ∀ a i, (a, i) ∈ biAlignedModes I g g' D 0 →
        (∃ j, a = .inl (Fin.castAdd k j)) ∨ ∃ b, a = .inr (.inl b) := by
      rintro (s | b | b) i hx
      · induction s using Fin.addCases with
        | left j => exact .inl ⟨j, rfl⟩
        | right r =>
          have h4 := (mem_biAlignedModes_natAdd.mp hx).2.2.1
          have h5 := hx.1
          push_cast at h4
          omega
      · exact .inr ⟨b, rfl⟩
      · have h4 := hx.2.1
        have h5 := hx.1
        push_cast at h4
        omega
    refine .of_lineShift (n' := n) (ψ := ψ) (φt := φt) (φx := id) (φy := id) (δ' := flowAligned g 0)
      (Q := leftModes I g D) (fun x hx => hx.1) ?_ ?_ ?_ ?_ h3
    · -- the new modes are negative
      rintro ⟨a, i⟩ hx
      rcases hP0 a i hx with ⟨j, rfl⟩ | ⟨b, rfl⟩
      · change φt (Fin.castAdd k j) i < 0
        rw [hφt]
        exact hx.1
      · exact hx.1
    · -- different letters are replaced by different letters
      rintro ⟨a, i⟩ hx ⟨a', i'⟩ hx' h
      obtain ⟨h4, h5⟩ := Prod.ext_iff.mp h
      rcases hP0 a i hx with ⟨j, rfl⟩ | ⟨b, rfl⟩ <;> rcases hP0 a' i' hx' with ⟨j', rfl⟩ | ⟨b', rfl⟩
      · change Sum.inl (ψ (Fin.castAdd k j)) = Sum.inl (ψ (Fin.castAdd k j')) at h4
        change φt (Fin.castAdd k j) i = φt (Fin.castAdd k j') i' at h5
        rw [hψ, hψ] at h4
        rw [hφt, hφt] at h5
        rw [Sum.inl_injective h4, h5]
      · exact absurd h4 Sum.inl_ne_inr
      · exact absurd h4 Sum.inr_ne_inl
      · change (Sum.inr (Sum.inl b) : Fin n ⊕ (I ⊕ I)) = Sum.inr (Sum.inl b') at h4
        change i = i' at h5
        rw [Sum.inl_injective (Sum.inr_injective h4), h5]
    · -- the weights do not change
      rintro (s | b | b) i - hi
      · induction s using Fin.addCases with
        | left j =>
          change flowAligned g 0 (.inl (ψ (Fin.castAdd k j))) (φt (Fin.castAdd k j) i) =
            biAligned I g g' (.inl (Fin.castAdd k j)) i
          rw [hψ, hφt, biAligned_castAdd]
          rfl
        | right r =>
          change φt (Fin.natAdd n r) i < 0 at hi
          rw [hφt'] at hi
          exact absurd hi (lt_irrefl 0)
      · rfl
      · change -i - ((0 : ℕ) : ℤ) = -i
        rw [Nat.cast_zero, sub_zero]
    · -- the new letters are those of `leftModes`
      rintro ⟨a, i⟩ hx
      rcases hP0 a i hx with ⟨j, rfl⟩ | ⟨b, rfl⟩
      · change (Sum.inl (ψ (Fin.castAdd k j)), φt (Fin.castAdd k j) i) ∈ leftModes I g D
        rw [hψ, hφt]
        exact mem_biAlignedModes_castAdd.mp hx
      · exact hx
  | succ E ih =>
    by_cases hEG : E ∈ gaps g'
    · -- the number `E` is a gap of `g'`: the corresponding row is removed from the source
      obtain ⟨r, hr⟩ := mem_gaps.mp hEG
      have hrS : (.inl r : Row k I) ∈ S' := (hSE r).mpr (by omega)
      have hS'' : ∀ a, (.inr a : Row k I) ∈ S'.erase (.inl r) := fun a =>
        Finset.mem_erase.mpr ⟨Sum.inr_ne_inl, hS a⟩
      refine dimLE_srcBranchStep hS hY (colGap I g') hS'' hrS (fun i => Finset.mem_erase)
        (A' := fun ν => BiChains (gaps g) (gaps g') l ν D E (w - colGap I g' (.inl r) * ((m.card : ℤ) - ν.card))
          (evenCount p, oddCount p)) (fun ν hν d'' Y' hY' => ?_) ?_
      · refine .mono (ih hS'' (fun r' => ?_) hY' _) (srcWeightMaps_mono (tensorIn_letterSpan_mono ?_))
        · rw [Finset.mem_erase, hSE, Nat.lt_succ_iff, lt_iff_le_and_ne, and_comm]
          refine and_congr_right fun _ => not_congr ⟨fun h => ?_, fun h => ?_⟩
          · rw [Sum.inl_injective h, hr]
          · rw [(gap_strictMono hg').injective (h.trans hr.symm)]
        · -- at a gap there are no letters with the mode `-(E + 1)`
          rintro ⟨s | b | b, i⟩ hx
          · induction s using Fin.addCases with
            | left j => exact mem_biAlignedModes_castAdd.mpr (mem_biAlignedModes_castAdd.mp hx)
            | right r' =>
              obtain ⟨h4, h5, h6, h7⟩ := mem_biAlignedModes_natAdd.mp hx
              refine mem_biAlignedModes_natAdd.mpr ⟨h4, h5, ?_, h7⟩
              have h8 := h7 r
              rw [hr] at h8
              push_cast at h6
              omega
          · exact hx
          · obtain ⟨h4, h5, h6⟩ := hx
            refine ⟨h4, ?_, h6⟩
            have h8 := h6 r
            rw [hr] at h8
            push_cast at h5
            omega
      · refine BiChain.exists_snocLeft_injective Subtype.val_injective (fun _ ν => ν.2) (fun h => absurd hEG h)
          fun ν => ?_
        have h1 : colGap I g' (.inl r) = -((E : ℤ) + 1) := by
          change -((gap g' r : ℤ) + 1) = _
          rw [hr]
        rw [h1]
        ring
    · -- the number `E` is not a gap of `g'`: the letters `y_a`, `t̄_r` with the mode `-(E + 1)` are absorbed
      have hSE' : ∀ r, (.inl r : Row k I) ∈ S' ↔ gap g' r < E := fun r => by
        rw [hSE, Nat.lt_succ_iff, lt_iff_le_and_ne]
        exact ⟨fun h => ⟨h, fun h' => hEG (mem_gaps.mpr ⟨r, h'⟩)⟩, fun h => h.1⟩
      refine dimLE_colStep hS hY (colGap I g') (innerRep ρ) (flowBlockWeight g ρ) (D := (E : ℤ) + 1)
        (m₀ := -((E : ℤ) + 1)) (Q := biAlignedModes I g g' D E)
        (A' := fun ν => BiChains (gaps g) (gaps g') l ν D E (w - ((E : ℤ) + 1) * ((ν.card : ℤ) - m.card))
          (evenCount p, oddCount p)) (fun i _ => ?_) (fun x hx => hx.1) ?_
          (fun ν _ d'' Y' hY' => ih hS hSE' hY' _) ?_
      · -- the weights of the letters of the block
        obtain r | a := i
        · change biAligned I g g' (.inl (Fin.natAdd n r)) _ = _ + -((gap g' r : ℤ) + 1)
          rw [biAligned_natAdd]
          ring
        · change -(-((E : ℤ) + 1)) = (E : ℤ) + 1 + 0
          ring
      · -- the other letters have modes `≥ -E`
        rintro ⟨s | b | b, i⟩ hx h
        · induction s using Fin.addCases with
          | left j => exact mem_biAlignedModes_castAdd.mpr (mem_biAlignedModes_castAdd.mp hx)
          | right r =>
            obtain ⟨h4, h5, h6, h7⟩ := mem_biAlignedModes_natAdd.mp hx
            refine mem_biAlignedModes_natAdd.mpr ⟨h4, h5, ?_, h7⟩
            -- with the mode `-(E + 1)` the letter would belong to the block
            have h8 : i ≠ -((E : ℤ) + 1) := fun h9 => h (.inl r) ((hSE r).mpr (by
              rw [h9] at h5
              omega)) (by rw [h9]; rfl)
            push_cast at h6
            omega
        · exact hx
        · obtain ⟨h4, h5, h6⟩ := hx
          have h8 : i ≠ -((E : ℤ) + 1) := fun h9 => h (.inr b) (hS b) (by rw [h9]; rfl)
          refine ⟨h4, ?_, h6⟩
          push_cast at h5
          omega
      · exact BiChain.exists_snocLeft_injective Subtype.val_injective (fun h => absurd h hEG) (fun _ ν => ν.2)
          fun ν => by ring

end W1Infinity.BRST.Hook
