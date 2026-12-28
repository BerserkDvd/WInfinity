module

public import W1Infinity.BRST.SpectralFlow.Count.FlowFinite

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The number of the equivariant maps for the line spaces with a flow

Let `ρ` be a representation of `𝔤𝔩(M+n|L)` of contravariant type `l`, and let `σ` be a representation of `𝔤𝔩(M|L)` of
contravariant type `m`. Let `g_0 ≤ ⋯ ≤ g_{n-1}` be a flow (`IsFlow p q g`), and let `γ_s = g_s + s`. By the theorem on
the leading map the elements of the line weight `w` of the line space with a flow correspond to the equivariant maps of
the weight `w` from `σ ⊗ (-g_q · str)` to `ρ ⊗ F` (`flowMaps`). Here `F` consists of the polynomials in the letters
`t_s₍₋ᵢ₎` of the weight `i`, `x_a₍₋w₋₁₎` of the weight `w`, and `y_a₍₋ᵢ₎` of the weight `i - g_q` (`flowModes`), and the
basis vector `m_j` of `ρ` has the weight `∑_s γ_s wt_j(s)`. This file contains the upper bound for the number of these
maps.

* `finite_flowMaps`: the spaces of these maps have finite dimensions.
* `finrank_flowMaps_le`: **the dimension is at most the number of the chains of horizontal strips**

      l = r_D, r_{D-1}, …, r_1, r_0 = s_0 ⊇ s_1 ⊇ ⋯ ⊇ s_E = m

  of the weight `∑_w w (|r_w| - |r_{w+1}|) + ∑_i (i + 1)(|s_i| - |s_{i+1}|) = w + L g_q (g_q - 1)/2` such that the cell
  in the row `M` and the column `L` does not belong to `r_0`. The step from `r_{w+1}` to `r_w` makes the diagram smaller
  if `w` is one of the gaps `γ_s`, and otherwise it makes the diagram larger. The statement holds for some numbers `D`
  and `E`, and it is formulated with a finite set of such chains.
* `exists_modes_ge`: a space of maps of finite dimension contains only finitely many letters.
* `dimLE_flowMaps`: the bound for the maps that contain only letters with modes `≥ -N`, for all large `D` and `E`. It
  does not use that the spaces have finite dimensions.

*Proof.* By the first statement and `exists_modes_ge` only finitely many letters occur. The letters `t_s₍₋ᵢ₎` are
replaced by `t_s₍₋w₋₁₎` with `w = γ_s + i`. Then all letters `x_a`, `t_s` with the mode `-(w + 1)` belong to the index
`w`, and one can remove them one index after the other, beginning with the largest one (`RowCount`):

1. If `w` is not a gap, then the letters of the index `w` together span the dual of the defining representation of
   `𝔤𝔩(R)`, where `R` consists of the rows of `𝔤𝔩(M|L)` and of the rows `s` with `γ_s < w`. By the Pieri rule they are
   absorbed by the representation of `𝔤𝔩(R)`, and its diagram `r_{w+1}` is replaced by the diagrams `r_w` with a
   horizontal strip `r_w/r_{w+1}`. The weight is `w` for every box of the strip.
2. If `w = γ_s`, then there are no letters of the index `w`, and the row `s` is removed. By the branching rule `r_{w+1}`
   is replaced by the diagrams `r_w` with a horizontal strip `r_{w+1}/r_w`, and the weight changes by `-γ_s` for every
   box.
3. For `w < g_q` there are no letters `x_a`, `t_s`. In this case all indices of `𝔤𝔩(M|L)` are odd. The letters
   `y_a₍₋ₖ₎`, `a ∈ I`, with `k = g_q - w` have the weight `-w`. The polynomials of degree `b` in these letters are the
   exterior power `Λ^b(V)`, and up to a power of the determinant this is the dual of `Λ^(L-b)(V)`. So the Pieri rule
   adds a horizontal strip with `L - b` boxes, and the weight `-w b = w (L - b) - w L` is `w` for every box, up to the
   constant `w L`. The sum of these constants is `L g_q (g_q - 1)/2`, and the powers of the determinant remove the
   factor `-g_q · str` of `σ` (`ColumnCount`, `HoleSteps`).
4. The remaining letters `y_a₍₋ₖ₎` with `k = g_q + i + 1`, `i ≥ 0`, are absorbed by `σ`. The diagram `s_{i+1}` is
   replaced by the diagrams `s_i` with a horizontal strip `s_i/s_{i+1}`, and the weight is `i + 1` for every box.
5. At the end there are no letters. By Schur's lemma the diagrams `r_0` and `s_0` agree, and this diagram belongs to the
   hook of `𝔤𝔩(M|L)`, that is, it does not contain the cell `(M, L)`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE GlRep
open scoped TensorProduct

universe u

/-! ### Finitely many letters -/

section Letters

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} {n : ℕ} {p : I → Parity} {J J' : Type*}
  {P : Set ((Fin n ⊕ (I ⊕ I)) × ℤ)}

omit [Algebra ℚ K] in
/-- The polynomials in the letters with modes `≥ -N` are polynomials in the letters with modes `≥ -M`, for `N ≤ M`. -/
private theorem tensorIn_modes_mono {N M : ℕ} (h : N ≤ M) :
    tensorIn (J →₀ K) (letterSpan (commOPE K (linePar n p)) {x | x ∈ P ∧ -(N : ℤ) ≤ x.2}) ≤
      tensorIn (J →₀ K) (letterSpan (commOPE K (linePar n p)) {x | x ∈ P ∧ -(M : ℤ) ≤ x.2}) := by
  refine tensorIn_le fun v f hf => tmul_mem_tensorIn v (Submodule.span_mono ?_ hf)
  rintro _ ⟨l, hl, rfl⟩
  exact ⟨l, fun x hx => ⟨(hl x hx).1, by have := (hl x hx).2; omega⟩, rfl⟩

/-- A vector of `V ⊗ F` with letters in `P` contains only letters with modes that are at least `-N`, for some `N`. -/
private theorem exists_modes_ge_of_mem {z : (J →₀ K) ⊗[K] LineFree K n p}
    (hz : z ∈ tensorIn (J →₀ K) (letterSpan (commOPE K (linePar n p)) P)) :
    ∃ N : ℕ, z ∈ tensorIn (J →₀ K) (letterSpan (commOPE K (linePar n p)) {x | x ∈ P ∧ -(N : ℤ) ≤ x.2}) := by
  let T : ℕ → Submodule K ((J →₀ K) ⊗[K] LineFree K n p) := fun N =>
    tensorIn (J →₀ K) (letterSpan (commOPE K (linePar n p)) {x | x ∈ P ∧ -(N : ℤ) ≤ x.2})
  have hT : Directed (· ≤ ·) T := directed_of_isDirected_le fun N M h => tensorIn_modes_mono h
  refine (Submodule.mem_iSup_of_directed T hT).mp (tensorIn_le (S := ⨆ N, T N) (fun v f hf => ?_) hz)
  refine (Submodule.span_le (p := (⨆ N, T N).comap (TensorProduct.mk K _ _ v))).mpr ?_ hf
  rintro _ ⟨l, hl, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ x ∈ l, -(N : ℤ) ≤ x.2 := by
    clear hl
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons x l ih =>
      obtain ⟨N, hN⟩ := ih
      refine ⟨N + x.2.natAbs, List.forall_mem_cons.mpr ⟨by omega, fun y hy => ?_⟩⟩
      have := hN y hy
      omega
  exact Submodule.mem_iSup_of_mem N
    (tmul_mem_tensorIn v (Submodule.subset_span ⟨l, fun x hx => ⟨hl x hx, hN x hx⟩, rfl⟩))

/-- **A space of finite dimension contains only finitely many letters.** Let the values of the linear maps in a space
`U` of finite dimension be polynomials in the letters of `P`, and let the basis of the source be finite. Then there is a
number `N` such that only letters with modes `≥ -N` occur. -/
theorem exists_modes_ge [Finite J'] {U : Submodule K ((J' →₀ K) →ₗ[K] (J →₀ K) ⊗[K] LineFree K n p)}
    (hf : Module.Finite K U) (hU : ∀ f ∈ U, ∀ u, f u ∈ tensorIn (J →₀ K) (letterSpan (commOPE K (linePar n p)) P)) :
    ∃ N : ℕ, ∀ f ∈ U, ∀ u,
      f u ∈ tensorIn (J →₀ K) (letterSpan (commOPE K (linePar n p)) {x | x ∈ P ∧ -(N : ℤ) ≤ x.2}) := by
  -- the statement for one linear map
  have h1 : ∀ f ∈ U, ∃ N : ℕ, ∀ u,
      f u ∈ tensorIn (J →₀ K) (letterSpan (commOPE K (linePar n p)) {x | x ∈ P ∧ -(N : ℤ) ≤ x.2}) := fun f hf => by
    choose N hN using fun j => exists_modes_ge_of_mem (hU f hf (Finsupp.single j 1))
    obtain ⟨M, hM⟩ := Finite.exists_le N
    refine ⟨M, fun u => ?_⟩
    induction u using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact zero_mem _
    | add u v hu hv => rw [map_add]; exact add_mem hu hv
    | single j c =>
      have h2 : Finsupp.single j c = c • Finsupp.single j (1 : K) := by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [h2, map_smul]
      exact Submodule.smul_mem _ c (tensorIn_modes_mono (hM j) (hN j))
  obtain ⟨s, hs⟩ := Module.Finite.iff_fg.mp hf
  have hsU : ∀ f : s, f.1 ∈ U := fun f => hs ▸ Submodule.subset_span f.2
  choose N hN using fun f : s => h1 f.1 (hsU f)
  obtain ⟨M, hM⟩ := Finite.exists_le N
  refine ⟨M, fun f hf u => ?_⟩
  rw [← hs] at hf
  induction hf using Submodule.span_induction with
  | mem f hf => exact tensorIn_modes_mono (hM ⟨f, hf⟩) (hN ⟨f, hf⟩ u)
  | zero => exact zero_mem _
  | add f g _ _ hf hg => exact add_mem hf hg
  | smul c f _ hf => exact Submodule.smul_mem _ c hf

end Letters

/-! ### The bound -/

section Bound

variable {K : Type*} [Field K] [Algebra ℚ K] {I J J' : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {q : Fin n} {g : Fin n → ℕ}

omit [Algebra ℚ K] in
/-- The weights of the basis vectors in terms of all rows. -/
private theorem flowBlockWeight_eq (ρ : GlRep K (rowParity (n := n) p) J) :
    flowBlockWeight g ρ = gapWeight (rowGap I g) ρ := funext (flowBlockWeight_eq_sum g ρ)

omit [DecidableEq I] in
/-- The number `L (0 + 1 + ⋯ + (g_q - 1))`, where `L` is the number of the odd indices. -/
private theorem card_mul_sum (hg : IsFlow p q g) : (Fintype.card I : ℤ) * ∑ i ∈ Finset.range (g q), (i : ℤ) =
    ((oddCount p * (g q * (g q - 1) / 2) : ℕ) : ℤ) := by
  rw [← Finset.sum_range_id, Nat.cast_mul, Nat.cast_sum]
  obtain h | h := Nat.eq_zero_or_pos (g q)
  · rw [h, Finset.range_zero, Finset.sum_empty, mul_zero, mul_zero]
  · have h1 : oddCount p = Fintype.card I := congrArg Finset.card (Finset.filter_true_of_mem fun a _ => hg.odd h a)
    rw [h1]

variable (hg : IsFlow p q g) {ρ : GlRep K (rowParity (n := n) p) J} {l m : YoungDiagram} (hρ : ρ.IsContravariant l)
  {σ : GlRep K p J'} (hσ : σ.IsContravariant m)
include hg hρ hσ

/-- **The bound for finitely many letters.** The equivariant maps that contain only letters with modes `≥ -N` are
bounded by the chains of horizontal strips with `D` and `E` steps, where `D > N + γ_r` for all `r` and `E ≥ N`. -/
theorem dimLE_flowMaps (w : ℤ) {N D E : ℕ} (hD : ∀ r, N + gap g r < D) (hE : N ≤ E) :
    DimLE (weightMaps (lineOp n (innerRep ρ)) (flowFreeEnergy p g q (flowBlockWeight g ρ))
      (tensorIn _ (letterSpan _ {x | x ∈ flowModes I g q ∧ -(N : ℤ) ≤ x.2})) (σ.addStr (-(g q : ℤ))) w)
        (FlowChains (gaps g) l m D E (w + ((oddCount p * (g q * (g q - 1) / 2) : ℕ) : ℤ))
          (evenCount p, oddCount p)) := by
  have : CharZero K := algebraRat.charZero K
  obtain ⟨d, ρ', e, he, hρ'⟩ := hρ.exists_fin_basis
  obtain ⟨d', σ', e', he', hσ'⟩ := hσ.exists_fin_basis
  -- the representation of the general linear algebra of all rows
  let X : GlRep K (setPar p (Finset.univ : Finset (Row n I))) (Fin d) := ρ'.restrict Subtype.val_injective
  have hX : X.IsContravariant l := hρ'.relabel (Equiv.subtypeUnivEquiv Finset.mem_univ) fun _ => rfl
  have hk : gapWeight (fun i => rowGap I g i.1) X = flowBlockWeight g ρ' := by
    rw [flowBlockWeight_eq]
    exact funext fun j => Finset.sum_coe_sort Finset.univ fun i => rowGap I g i * ρ'.wt j i
  have h1 := dimLE_rows (D := D) (S := Finset.univ) E hg hσ' (by have := hD q; have := hg.le_gap q; omega)
    (fun a => Finset.mem_univ _) (fun s => iff_of_true (Finset.mem_univ _) (by have := hD s; omega)) hX w
  rw [hk, card_mul_sum hg] at h1
  -- the letters `t_s₍ᵢ₎` are replaced by `t_s₍i-γ_s-1₎`, and the other letters do not change
  refine .of_source (σ' := σ'.addStr (-(g q : ℤ))) e' (he'.addStr _).map_op (.of_target (τ' := innerRep ρ')
    (k' := flowBlockWeight g ρ') e.symm (he.symm.restrict Sum.inr_injective) (fun u => ?_)
      (.of_lineShift (n' := n) (ψ := id) (φt := fun s m => m - gap g s - 1) (φx := id) (φy := id)
        (δ' := flowAligned g (g q)) (Q := rowModes g q E D) (fun x hx => hx.1.1) ?_ ?_ ?_ ?_ h1))
  · rw [flowBlockWeight_eq, flowBlockWeight_eq]
    exact map_wtOp_gapWeight _ he.symm.map_op u
  · -- the new modes are negative
    rintro ⟨s | a | a, i⟩ ⟨⟨h2, -⟩, -⟩
    · change i - gap g s - 1 < 0
      dsimp only at h2
      omega
    · exact h2
    · exact h2
  · -- different letters are replaced by different letters
    rintro ⟨s | a | a, i⟩ - ⟨s' | a' | a', i'⟩ - h
    all_goals obtain ⟨h2, h3⟩ := Prod.ext_iff.mp h
    · obtain rfl : s = s' := Sum.inl_injective h2
      have h4 : i - gap g s - 1 = i' - gap g s - 1 := h3
      rw [show i = i' by omega]
    · exact absurd h2 Sum.inl_ne_inr
    · exact absurd h2 Sum.inl_ne_inr
    · exact absurd h2 Sum.inr_ne_inl
    · exact Prod.ext h2 h3
    · exact absurd (Sum.inr_injective h2) Sum.inl_ne_inr
    · exact absurd h2 Sum.inr_ne_inl
    · exact absurd (Sum.inr_injective h2) Sum.inr_ne_inl
    · exact Prod.ext h2 h3
  · -- the weights do not change
    rintro (s | a | a) i - -
    · change -(i - gap g s - 1) - 1 - (gap g s : ℤ) = -i
      ring
    · rfl
    · rfl
  · -- the new letters are those of `RowCount`
    rintro ⟨s | a | a, i⟩ ⟨⟨h2, h3⟩, h4⟩
    · change i - gap g s - 1 < 0 ∧ (gap g s : ℤ) < -(i - gap g s - 1) - 1 ∧ -(i - gap g s - 1) - 1 < D ∧
        ∀ r, -(i - gap g s - 1) - 1 ≠ gap g r
      have h5 := hD s
      dsimp only at h2 h4
      refine ⟨by omega, by omega, by omega, fun r hr => h3 r ?_⟩
      change (g s + s : ℤ) - i = g r + r
      rw [gap, gap] at hr
      push_cast at hr
      linarith
    · obtain ⟨h5, h6⟩ := h3
      have h7 := hD q
      dsimp only at h2 h4 h5 h6
      refine ⟨h2, ?_, ?_, fun r hr => h6 r ?_⟩
      · change ((g q + q : ℕ) : ℤ) < -i - 1
        push_cast
        exact h5
      · change -i - 1 < (D : ℤ)
        omega
      · refine hr.trans ?_
        rw [gap]
        push_cast
        rfl
    · refine ⟨h2, ?_⟩
      change -i ≤ (g q : ℤ) + E
      dsimp only at h4
      omega

/-- **The number of the equivariant maps.** Let `U` be a space of finite dimension of equivariant maps of the weight
`w`. Then there are numbers `D` and `E` such that `U` is bounded by the chains of horizontal strips with `D` and `E`
steps. -/
private theorem exists_dimLE_flowMaps {w : ℤ} {U : Submodule K ((J' →₀ K) →ₗ[K] (J →₀ K) ⊗[K] LineFree K n p)}
    (hU : U ≤ flowMaps q g ρ (σ.addStr (-(g q : ℤ))) w) (hf : Module.Finite K U) : ∃ D E : ℕ,
      DimLE U (FlowChains (gaps g) l m D E (w + ((oddCount p * (g q * (g q - 1) / 2) : ℕ) : ℤ))
        (evenCount p, oddCount p)) := by
  have : CharZero K := algebraRat.charZero K
  have := hσ.finite
  obtain ⟨N, hN⟩ := exists_modes_ge hf fun f hf u => (hU hf).2.2 u
  refine ⟨N + ∑ r, gap g r + 1, N, (dimLE_flowMaps hg hρ hσ w (fun r => ?_) le_rfl).mono fun f hf =>
    ⟨(hU hf).1, (hU hf).2.1, hN f hf⟩⟩
  have := Finset.single_le_sum (fun r _ => Nat.zero_le (gap g r)) (Finset.mem_univ r)
  omega

/-- **The spaces of the equivariant maps for a flow have finite dimensions.** -/
theorem finite_flowMaps (w : ℤ) : Module.Finite K (flowMaps q g ρ (σ.addStr (-(g q : ℤ))) w) := by
  have : CharZero K := algebraRat.charZero K
  have := hρ.finite
  have := hσ.finite
  exact finite_flowMaps_of_finite hg ρ _ w

/-- **The upper bound for the number of the equivariant maps for a flow.** Let `ρ` be a representation of `𝔤𝔩(M+n|L)` of
contravariant type `l`, let `σ` be a representation of `𝔤𝔩(M|L)` of contravariant type `m`, and let `g` be a flow. The
dimension of the space of the equivariant maps of the weight `w` from `σ ⊗ (-g_q · str)` to `ρ ⊗ F`, where `F` consists
of the polynomials in the letters `flowModes`, is at most the number of the elements of a finite set of chains

      l = r_D, r_{D-1}, …, r_1, r_0 = s_0 ⊇ s_1 ⊇ ⋯ ⊇ s_E = m

of horizontal strips of the weight `w + L g_q (g_q - 1)/2`, for some `D` and `E`, such that the cell in the row `M` and
the column `L` does not belong to `r_0`. -/
theorem finrank_flowMaps_le (w : ℤ) : ∃ (D E : ℕ) (s : Finset {F : FlowChain (gaps g) l m D E //
      F.weight = w + ((oddCount p * (g q * (g q - 1) / 2) : ℕ) : ℤ) ∧ (evenCount p, oddCount p) ∉ F.right 0}),
    Module.finrank K (flowMaps q g ρ (σ.addStr (-(g q : ℤ))) w) ≤ s.card := by
  have := finite_flowMaps hg hρ hσ w
  obtain ⟨D, E, h⟩ := exists_dimLE_flowMaps hg hρ hσ le_rfl this
  obtain ⟨s, hs⟩ := h.exists_finset
  exact ⟨D, E, s, hs⟩

end Bound

end W1Infinity.BRST.Hook
