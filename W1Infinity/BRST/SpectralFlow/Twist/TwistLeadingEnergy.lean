module

public import W1Infinity.BRST.SpectralFlow.Count.BiCount
public import W1Infinity.BRST.SpectralFlow.LeadingTerms.FlowLeading
public import W1Infinity.BRST.SpectralFlow.Reduction.FlowShape
public import W1Infinity.BRST.SpectralFlow.Twist.TwistDualLetters
public import W1Infinity.BRST.SpectralFlow.Twist.TwistEnergy
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The weights and the letters of the leading map of the twist

The leading map `θ = flowLeading` of the affine algebra `V` of `𝔭` with the letters, and the substitution `Λ_K` of the
dual letters (`TwistDualLetters`), shift the weights by known amounts and map the letters of the flow into the
two-sided table, for every flow with the conditions `IsFlowShape` (monotone, constant on the columns `0, …, q`). For
`θ` these are `flowLeading_energy` (`θ` maps the weight `E` of `V` to the weight `flowFreeEnergy` of `ρ ⊗ F`, where the
letter `y_a₍ₘ₎` has the weight `-m - α`, `α = g q`) and `flowLeading_mem` (`θ` has values in the polynomials in the
letters `flowModes`) of `FlowLeading`. This file treats `Λ_K`.

* `modeEnergy_dualTensor`: **the substitution `Λ_K` raises the weight by the degree `dualBaseDeg K` of `B_K`**, from the
  weights `dualSourceDeg` of the letters before the substitution to the weights `dualTargetDeg` after it.
* `sum_rootPairs_succ_mul`: **the weights of the inverted letters**: `∑_j (K_j + 1)(α - m_j) = dualBaseDeg K + c₀'`,
  where `c₀' = (M - L) α(α - 1)/2` is the number `twistShift`. The left side is the shift of the weight of the twist on
  `e^{-(K+1)} v`, since the flowed mode of `e_j` is `α - m_j`.
* `dualTensor_mem_tensorIn`: **`Λ_K` maps the polynomials in the letters `flowModes` into the polynomials in the
  letters of the two-sided table `biModes` with `k = 0`.**

*Proofs.* The weight of `Λ_K` is `degOp_dualSubst` on each pure tensor. For the sum, `α - m` summed over the modes
`1 ≤ m ≤ α` is `α(α - 1)/2` for each even index, and the degree of the odd dual letters is `α(α - 1)/2` for each odd
index (`wordDeg_oddDualWord`). For the letters: the substitution keeps the letters `t_s` and the letters `x_a₍ₘ₎` with
`-m - 1 > α`, renames `y_a₍ₘ₎` to `y_a₍ₘ₊α₎` or replaces it by a derivative, and the dual letters `x_a₍ₘ₋α₋₁₎` of
`B_K`, `1 ≤ m ≤ α`, lie in the table because `α - m < α ≤ γ_r` for every row `r`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE CosetBound
open scoped TensorProduct

/-! ### The weights of the substitution -/

section Substitution

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type} {J : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
  {p : I → Parity} {α : ℕ}

/-- **The substitution `Λ_K` raises the weight by the degree of `B_K`**: on `ρ ⊗ F`, with the weights `dualSourceDeg`
before and `dualTargetDeg` after the substitution, `E Λ_K = Λ_K E + dualBaseDeg K · Λ_K`. -/
theorem modeEnergy_dualTensor (w : J → ℤ) (k : Fin (rootPairs p α).length → ℕ) (z : (J →₀ K) ⊗[K] LineFree K n p) :
    modeEnergy n p (dualTargetDeg I n) w (dualTensor K n p α k z) =
      dualTensor K n p α k (modeEnergy n p (dualSourceDeg n α) w z) +
        ((dualBaseDeg (n := n) p α k : ℤ) : K) • dualTensor K n p α k z := by
  induction z using TensorProduct.inductionOn with
  | add z z' h h' => simp only [map_add, h, h', smul_add]; abel
  | tmul u f =>
    have hB := degOp_dualBase (K := K) (n := n) k
    rw [dualTensor_tmul, modeEnergy_tmul, modeEnergy_tmul, degOp_dualSubst hB, map_add, dualTensor_tmul,
      dualTensor_tmul, TensorProduct.tmul_add, TensorProduct.tmul_smul]
    abel

omit [Algebra ℚ K] [DecidableEq I] in
/-- The number of the even indices is the length of the list `evenIndices`. -/
theorem length_evenIndices : (evenIndices p).length = evenCount p := by
  rw [evenIndices, Finset.length_toList, Finset.card_univ, evenCount, Fintype.card_subtype]

omit [Algebra ℚ K] [DecidableEq I] in
/-- The sum `∑_{1 ≤ m ≤ α} (α - m) = α(α - 1)/2`. -/
theorem sum_range_sub_succ (α : ℕ) :
    ∑ i ∈ Finset.range α, ((α : ℤ) - (i + 1)) = ((α * (α - 1) / 2 : ℕ) : ℤ) := by
  rw [← Finset.sum_range_id, Nat.cast_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  ring

omit [Algebra ℚ K] [DecidableEq I] in
/-- **The sum of the numbers `α - m_j` over the inverted letters** is `α(α - 1)/2` for each even index. -/
theorem sum_rootPairs_sub :
    ∑ j : Fin (rootPairs p α).length, ((α : ℤ) - ((rootPairs p α).get j).2) =
      (evenCount p : ℤ) * ((α * (α - 1) / 2 : ℕ) : ℤ) := by
  have h1 : ∑ j : Fin (rootPairs p α).length, ((α : ℤ) - ((rootPairs p α).get j).2) =
      ((rootPairs p α).map fun x => (α : ℤ) - x.2).sum :=
    Fin.sum_univ_fun_getElem (rootPairs p α) fun x => (α : ℤ) - x.2
  rw [h1, rootPairs, sum_map_flatMap]
  simp only [List.map_map, Function.comp_def, sum_map_range_eq, Nat.cast_add, Nat.cast_one, sum_range_sub_succ]
  rw [List.map_const', List.sum_replicate, length_evenIndices, nsmul_eq_mul]

omit [Algebra ℚ K] [DecidableEq I] in
/-- **The shift of the weight by the inverted letters**: `∑_j (K_j + 1)(α - m_j) = dualBaseDeg K + c₀'`, where `c₀'`
is the number `twistShift`. -/
theorem sum_rootPairs_succ_mul (k : Fin (rootPairs p α).length → ℕ) :
    ∑ j, ((k j : ℤ) + 1) * ((α : ℤ) - ((rootPairs p α).get j).2) =
      dualBaseDeg (n := n) p α k + twistShift p α := by
  simp only [add_mul, one_mul, Finset.sum_add_distrib, dualBaseDeg, wordDeg_oddDualWord, sum_rootPairs_sub,
    twistShift, sum_range_sub_succ]
  rw [Fintype.card_subtype, ← oddCount]
  ring

end Substitution

/-! ### The letters of the substitution -/

section Support

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type} {J : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
  {p : I → Parity} {q : Fin n} {g : Fin n → ℕ}

omit [Fintype I] in
/-- **The derivatives preserve the polynomials in a set of letters** of negative modes. -/
theorem freeDeriv_mem_letterSpan {P : Set ((Fin n ⊕ (I ⊕ I)) × ℤ)} (hP : ∀ x ∈ P, x.2 < 0)
    (c : Fin n ⊕ (I ⊕ I)) (k : ℤ) {f : LineFree K n p} (hf : f ∈ letterSpan (commOPE K (linePar n p)) P) :
    freeDeriv K n p c k f ∈ letterSpan (commOPE K (linePar n p)) P := by
  have hf' : f ∈ Submodule.span K {v | ∃ l : List ((Fin n ⊕ (I ⊕ I)) × ℤ), (∀ x ∈ l, x ∈ P) ∧
      v = Voa.word (commOPE K (linePar n p)) l} := hf
  refine (Submodule.span_le (p := (letterSpan (commOPE K (linePar n p)) P).comap (freeDeriv K n p c k))).mpr ?_ hf'
  rintro _ ⟨l, hl, rfl⟩
  change freeDeriv K n p c k (Voa.word _ l) ∈ letterSpan (commOPE K (linePar n p)) P
  induction l with
  | nil => rw [Voa.word_nil, freeDeriv_vac]; exact zero_mem _
  | cons x l ih =>
    obtain ⟨hx, hl'⟩ := List.forall_mem_cons.mp hl
    rw [Voa.word_cons, freeDeriv_op c k x.1 (hP x hx)]
    refine add_mem ?_ (Submodule.smul_mem _ _ (op_mem_letterSpan hx (ih hl')))
    split_ifs
    · exact Submodule.subset_span ⟨l, hl', rfl⟩
    · exact zero_mem _

omit [Fintype I] [DecidableEq I] in
/-- The letters `flowModes` have negative modes. -/
theorem neg_of_mem_flowModes {x : (Fin n ⊕ (I ⊕ I)) × ℤ} (hx : x ∈ flowModes I g q) : x.2 < 0 := hx.1

omit [Fintype I] [DecidableEq I] in
/-- The letters of the table `biModes` have negative modes. -/
theorem neg_of_mem_biModes {g' : Fin 0 → ℕ} {x : (Fin (n + 0) ⊕ (I ⊕ I)) × ℤ} (hx : x ∈ biModes (k := 0) I g g') :
    x.2 < 0 := hx.1

omit [Fintype I] [DecidableEq I] in
/-- The letters `x_a₍ₘ₎` of the table `biModes` with `k = 0`: `m < 0`, and `-m - 1` is not a gap of `g`. -/
theorem mem_biModes_inr_inl {g' : Fin 0 → ℕ} {a : I} {m : ℤ} :
    ((.inr (.inl a) : Fin (n + 0) ⊕ (I ⊕ I)), m) ∈ biModes (k := 0) I g g' ↔ m < 0 ∧ ∀ r, -m - 1 ≠ (gap g r : ℤ) := by
  simp only [biModes, Set.mem_ofPred_eq, Sum.elim_inr, Sum.elim_inl]

omit [Fintype I] [DecidableEq I] in
/-- The letters `y_a₍ₘ₎` of the table `biModes` with `k = 0`: all `m < 0`. -/
theorem mem_biModes_inr_inr {g' : Fin 0 → ℕ} {a : I} {m : ℤ} :
    ((.inr (.inr a) : Fin (n + 0) ⊕ (I ⊕ I)), m) ∈ biModes (k := 0) I g g' ↔ m < 0 := by
  simp only [biModes, Set.mem_ofPred_eq, Sum.elim_inr, IsEmpty.forall_iff, and_true]

omit [Fintype I] in
/-- **The operators of the substitution map the letters `flowModes` into the table `biModes` with `k = 0`.** -/
theorem dualOp_mem_letterSpan (g' : Fin 0 → ℕ)
    {x : (Fin n ⊕ (I ⊕ I)) × ℤ} (hx : x ∈ flowModes I g q) {f : LineFree K n p}
    (hf : f ∈ letterSpan (commOPE K (linePar n p)) (biModes (k := 0) I g g')) :
    dualOp K n p (g q) x.1 x.2 f ∈ letterSpan (commOPE K (linePar n p)) (biModes (k := 0) I g g') := by
  obtain ⟨s | a | a, m⟩ := x
  · -- a letter `t_s`
    rw [dualOp_inl]
    refine op_mem_letterSpan ?_ hf
    have h := mem_biModes_castAdd (I := I) (g := g) (g' := g') (j := s) (i := m)
    exact h.mpr ⟨hx.1, fun r => hx.2 r⟩
  · -- a letter `x_a`
    rw [dualOp_inr_inl]
    split_ifs
    · refine op_mem_letterSpan (P := biModes (k := 0) I g g') ?_ hf
      exact mem_biModes_inr_inl.mpr ⟨hx.1, fun r => hx.2.2 r⟩
    · exact zero_mem _
  · -- a letter `y_a`
    rw [dualOp_inr_inr]
    split_ifs with h
    · refine op_mem_letterSpan (P := biModes (k := 0) I g g') ?_ hf
      exact mem_biModes_inr_inr.mpr (by omega)
    · exact Submodule.smul_mem _ _ (freeDeriv_mem_letterSpan (P := biModes (k := 0) I g g')
        (fun _ hx => neg_of_mem_biModes hx) _ _ hf)

omit [Fintype I] in
/-- **The substitution maps the letters `flowModes` into the table `biModes` with `k = 0`**, if its value on `1` lies
there. -/
theorem dualSubst_mem_letterSpan (g' : Fin 0 → ℕ) {B : LineFree K n p}
    (hB : B ∈ letterSpan (commOPE K (linePar n p)) (biModes (k := 0) I g g')) {f : LineFree K n p}
    (hf : f ∈ letterSpan (commOPE K (linePar n p)) (flowModes I g q)) :
    dualSubst K n p (g q) B f ∈ letterSpan (commOPE K (linePar n p)) (biModes (k := 0) I g g') := by
  have hf' : f ∈ Submodule.span K {v | ∃ l : List ((Fin n ⊕ (I ⊕ I)) × ℤ), (∀ x ∈ l, x ∈ flowModes I g q) ∧
      v = Voa.word (commOPE K (linePar n p)) l} := hf
  refine (Submodule.span_le (p := (letterSpan (commOPE K (linePar n p)) (biModes (k := 0) I g g')).comap
    (dualSubst K n p (g q) B))).mpr ?_ hf'
  rintro _ ⟨l, hl, rfl⟩
  change dualSubst K n p (g q) B (Voa.word _ l) ∈ letterSpan (commOPE K (linePar n p)) (biModes (k := 0) I g g')
  induction l with
  | nil => rw [Voa.word_nil, dualSubst_vac]; exact hB
  | cons x l ih =>
    obtain ⟨hx, hl'⟩ := List.forall_mem_cons.mp hl
    rw [Voa.word_cons, dualSubst_op _ _ (neg_of_mem_flowModes hx)]
    exact dualOp_mem_letterSpan g' hx (ih hl')

omit [Fintype I] [DecidableEq I] in
/-- **The dual letters lie in the table `biModes` with `k = 0`**: `x_a₍ₘ₋α₋₁₎` for `1 ≤ m ≤ α`, since
`α - m < α ≤ γ_r`. -/
theorem dualLetter_mem_biModes (hg : IsFlowShape q g) (g' : Fin 0 → ℕ) (a : I) {m : ℕ}
    (hm : 1 ≤ m) (hm' : m ≤ g q) : ((.inr (.inl a) : Fin (n + 0) ⊕ (I ⊕ I)), dualMode (g q) m) ∈
      biModes (k := 0) I g g' := by
  refine mem_biModes_inr_inl.mpr ⟨by simp only [dualMode]; omega, fun r => ?_⟩
  have h1 := hg.le r
  simp only [dualMode, gap]
  omega

omit [DecidableEq I] in
/-- **The vector `B_K` lies in the polynomials in the letters of the table `biModes` with `k = 0`.** -/
theorem dualBase_mem_letterSpan (hg : IsFlowShape q g) (g' : Fin 0 → ℕ)
    (k : Fin (rootPairs p (g q)).length → ℕ) :
    dualBase K n p (g q) k ∈ letterSpan (commOPE K (linePar n p)) (biModes (k := 0) I g g') := by
  rw [dualBase, dualWord_eq_word]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun z hz => ?_, rfl⟩)
  obtain ⟨c, m, hm, hm', rfl⟩ := mem_dualWord_letters (g q) hz
  exact dualLetter_mem_biModes hg g' c hm hm'

/-- **The substitution `Λ_K` maps `ρ ⊗ F` with the letters `flowModes` into `ρ ⊗ F` with the letters of the table
`biModes` with `k = 0`.** -/
theorem dualTensor_mem_tensorIn (hg : IsFlowShape q g) (g' : Fin 0 → ℕ)
    (k : Fin (rootPairs p (g q)).length → ℕ) {z : (J →₀ K) ⊗[K] LineFree K n p}
    (hz : z ∈ tensorIn (J →₀ K) (letterSpan (commOPE K (linePar n p)) (flowModes I g q))) :
    dualTensor K n p (g q) k z ∈ tensorIn (J →₀ K) (letterSpan (commOPE K (linePar n p))
      (biModes (k := 0) I g g')) :=
  map_mem_tensorIn _ (fun _ hf => dualSubst_mem_letterSpan g' (dualBase_mem_letterSpan hg g' k) hf) hz

end Support

end W1Infinity.BRST.Hook
