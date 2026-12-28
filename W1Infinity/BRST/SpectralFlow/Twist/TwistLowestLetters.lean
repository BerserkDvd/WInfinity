module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistLowestVector

import W1Infinity.BRST.Representations.GlCut
import W1Infinity.BRST.Twisting.BosonFlow

/-!
# The letters of the odd word of the lowest vector, and the weight of the diagonal legs

The lowest vector `w₀[t] = ∏_{a ∈ I odd} ∏_{d=1}^{α} Ê_{a,r₀}(-d) · ∏_{u, m} e_{u,m}^{-1} · t` of the modules with the
twist (`lowestTwist`, `TwistLowestVector`) is built from a word in the letters `Ê_{c,r_q}` of `𝔞` (`rootNeg`) applied
to a top vector `t`. This file collects the commutation relations of these letters with each other and with the
currents `Ê_ab` of `𝔤𝔩(M|L)` (`innerNeg`), which the modes of the currents on `w₀[t]` in `TwistLowest` use, and the
weight of the legs for the diagonal labels.

* `op_rootNeg_comm`, `op_rootNeg_sq`: **the letters of `𝔞` supercommute**, and an odd letter squares to zero.
* `op_innerNeg_op_rootNeg`: **`[Ê_ab(k), Ê_{c,r_q}(m)] = δ_bc Ê_{a,r_q}(k + m)`**.
* `op_rootNeg_negWordOp_eq_zero`, `op_rootNeg_negWordOp_letterMap`: an odd letter of `𝔞` annihilates a word of
  letters of `𝔞` that contains it, and the nonnegative modes of the letters of `𝔞` annihilate the words on a top vector.
* `op_innerNeg_diag_negWordOp`, `op_innerNeg_negWordOp_sub_mem`: **the zero mode of `Ê_aa` and the commutator of
  `Ê_ab(k)` with a word of letters of `𝔞`**, up to the terms `innerRest`.
* `flowLegsWeight_innerPart`: **the weight of the diagonal legs**:
  `w_Λ = flowLegsWeight g l (innerPart l n 0) = -∑_c (g_c + c) l_{n-1-c}`.

*Proof of `flowLegsWeight_innerPart`.* The rows `r ≥ n` of `l` cancel against `innerPart l n 0` column by column
(`sum_cells_two_mul_add_one_sub_colLen`), and the first `n` rows give the sum row by row (`sum_cells_outerPart`).
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE Hook

/-! ### The letters of the odd word -/

namespace Hook

variable {K : Type u} [Field K] [Algebra ℚ K] {I J : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {q : Fin n} (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J)

variable (q) in
/-- The letter `Ê_{c,r_q}` of `𝔭`. -/
def rootNeg (c : I) : Neg I q := ⟨((.inr c : Row n I), (.inl q : Row n I)), (sub_self _).le⟩

variable (q) in
/-- The letter `Ê_{ab}` of `𝔤𝔩(M|L)` in `𝔭`. -/
def innerNeg (a b : I) : Neg I q := ⟨((.inr a : Row n I), (.inr b : Row n I)), (sub_self _).le⟩

omit [Algebra ℚ K] in
/-- **The letters of `𝔞` supercommute**: `[Ê_{c,r_q}(m), Ê_{c',r_q}(m')] = 0`, since the bracket and the invariant form
vanish on two matrix units `E_{c r_q}`, `E_{c' r_q}`. -/
theorem op_rootNeg_comm (c c' : I) (m m' : ℤ) (v : NegExt q Ψ ρ) :
    Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (rootNeg q c)) m
      (Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (rootNeg q c')) m' v) =
    Parity.koszulSign K (p c) (p c') • Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (rootNeg q c')) m'
      (Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (rootNeg q c)) m v) := by
  rw [Voa.op_op]
  have hlin : (negOPE p q Ψ).lin (rootNeg q c) (rootNeg q c') = 0 := by
    change (glBracket (rowParity (n := n) p) _ _).subtypeDomain _ = 0
    simp [glBracket, rootNeg]
  have hconst : ((negOPE p q Ψ).extend (negRep q Ψ ρ)).const (.inl (rootNeg q c)) (.inl (rootNeg q c')) m m' =
      0 := by
    change (if m + m' = -1 then (0 : K) else 0) + (if m + m' = 0 then (m : K) * columnForm p q Ψ _ _ else 0) = 0
    simp [columnForm, strForm, strace, rootNeg]
  rw [extend_lin_inl_inl, hlin, Finsupp.mapDomain_zero, map_zero, add_zero, hconst, zero_smul, add_zero]
  change Parity.koszulSign K (p c + Parity.even) (p c' + Parity.even) • _ = _
  rw [Parity.add_even, Parity.add_even]

omit [Algebra ℚ K] in
/-- **The currents of `𝔤𝔩(M|L)` and the letters of `𝔞`**: `[Ê_ab(k), Ê_{c,r_q}(m)] = δ_bc Ê_{a,r_q}(k + m)`, where the
bracket is the supercommutator. The invariant form vanishes on the pair. -/
theorem op_innerNeg_op_rootNeg (a b c : I) (k m : ℤ) (v : NegExt q Ψ ρ) :
    Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (innerNeg q a b)) k
      (Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (rootNeg q c)) m v) =
    Parity.koszulSign K (p a + p b) (p c) • Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (rootNeg q c)) m
      (Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (innerNeg q a b)) k v) +
      if b = c then Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (rootNeg q a)) (k + m) v else 0 := by
  rw [Voa.op_op]
  have hconst : ((negOPE p q Ψ).extend (negRep q Ψ ρ)).const (.inl (innerNeg q a b)) (.inl (rootNeg q c)) k m =
      0 := by
    change (if k + m = -1 then (0 : K) else 0) + (if k + m = 0 then (k : K) * columnForm p q Ψ _ _ else 0) = 0
    simp [columnForm, strForm, strace, rootNeg, innerNeg, deg, col]
  have hlin := linComb_negOPE p q Ψ (innerNeg q a b) (rootNeg q c) fun z =>
    if h : deg q z ≤ 0 then Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl ⟨z, h⟩) (k + m) v else 0
  have e : ∀ z : Neg I q, (if h : deg q z.1 ≤ 0 then Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl ⟨z.1, h⟩)
      (k + m) v else 0) = Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl z) (k + m) v := fun z => dite_eq_left z.2
  simp only [e] at hlin
  rw [hconst, zero_smul, add_zero, extend_lin_inl_inl, Finsupp.linearCombination_mapDomain]
  change _ + Finsupp.linearCombination K (fun z : Neg I q => Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ))
    (.inl z) (k + m) v) _ = _
  rw [hlin, ite_eq_right (show ¬ ((rootNeg q c).1.2 = (innerNeg q a b).1.1) from Sum.inl_ne_inr), smul_zero,
    sub_zero]
  change Parity.koszulSign K (p a + p b) (p c + Parity.even) • _ + _ = _
  rw [Parity.add_even]
  congr 1
  by_cases hbc : b = c
  · subst hbc
    rw [ite_eq_left (show (innerNeg q a b).1.2 = (rootNeg q b).1.1 from rfl), ite_eq_left rfl,
      dite_eq_left (show deg q ((innerNeg q a b).1.1, (rootNeg q b).1.2) ≤ 0 from (sub_self _).le)]
    rfl
  · rw [ite_eq_right (show ¬ ((innerNeg q a b).1.2 = (rootNeg q c).1.1) from fun h => hbc (Sum.inr.inj h)),
      ite_eq_right hbc]

/-- An odd letter `Ê_{c,r_q}(m)` squares to zero. -/
theorem op_rootNeg_sq {c : I} (hc : p c = Parity.odd) (m : ℤ) (v : NegExt q Ψ ρ) :
    Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (rootNeg q c)) m
      (Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (rootNeg q c)) m v) = 0 := by
  have : CharZero K := algebraRat.charZero K
  have h := op_rootNeg_comm Ψ ρ c c m m v
  rw [hc, Parity.koszulSign_odd_odd, neg_one_smul] at h
  have h2 : (2 : K) • Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (rootNeg q c)) m
      (Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (rootNeg q c)) m v) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **An odd letter `Ê_{c,r_q}(m)` of a word of the letters of `𝔞` annihilates the word**: the letters of `𝔞`
supercommute, and the odd letter squares to zero. -/
theorem op_rootNeg_negWordOp_eq_zero {c : I} (hc : p c = Parity.odd) {m : ℤ} :
    ∀ (L : List (Neg I q × ℤ)), (∀ y ∈ L, ∃ c', y.1 = rootNeg q c') → (rootNeg q c, m) ∈ L →
      ∀ v, Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (rootNeg q c)) m (negWordOp q Ψ ρ L v) = 0
  | [], _, h, _ => absurd h List.not_mem_nil
  | y :: L, hL, h, v => by
    obtain ⟨c', hc'⟩ := hL y List.mem_cons_self
    rw [negWordOp_cons]
    by_cases hy : y = (rootNeg q c, m)
    · subst hy
      exact op_rootNeg_sq Ψ ρ hc m _
    · have h1 := (List.mem_cons.mp h).resolve_left (Ne.symm hy)
      obtain ⟨y1, y2⟩ := y
      simp only at hc'
      subst hc'
      rw [op_rootNeg_comm, op_rootNeg_negWordOp_eq_zero hc L (fun z hz => hL z (List.mem_cons_of_mem _ hz)) h1,
        map_zero, smul_zero]

/-- **The nonnegative modes of the letters of `𝔞` annihilate the words on a top vector**: they supercommute with the
letters of `𝔞`, the positive modes annihilate the letters of `ρ`, and `E_{c,r_q}` annihilates a top vector. -/
theorem op_rootNeg_negWordOp_letterMap {t : J →₀ K} (ht : IsTwistTop ρ t) (c : I) {m : ℤ} (hm : 0 ≤ m) :
    ∀ (L : List (Neg I q × ℤ)), (∀ y ∈ L, ∃ c', y.1 = rootNeg q c') →
      Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (rootNeg q c)) m
        (negWordOp q Ψ ρ L (letterMap (negRep q Ψ ρ) t)) = 0
  | [], _ => by
    change Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (rootNeg q c)) m (letterMap (negRep q Ψ ρ) t) = 0
    rcases eq_or_lt_of_le hm with rfl | hm
    · rw [op_letterMap_zero]
      have h : Finsupp.linearCombination K ((negRep q Ψ ρ).act (rootNeg q c)) t = 0 := ht.1 c q
      rw [h, map_zero]
    · exact op_letterMap_pos _ _ hm _
  | y :: L, hL => by
    obtain ⟨c', hc'⟩ := hL y List.mem_cons_self
    rw [negWordOp_cons]
    obtain ⟨y1, y2⟩ := y
    simp only at hc'
    subst hc'
    rw [op_rootNeg_comm, op_rootNeg_negWordOp_letterMap ht c hm L (fun z hz => hL z (List.mem_cons_of_mem _ hz)),
      map_zero, smul_zero]

omit [Algebra ℚ K] in
/-- **The zero mode of `Ê_aa` on a word of the letters of `𝔞`**: it passes the word and adds the number of the letters
`Ê_{a,r_q}`. -/
theorem op_innerNeg_diag_negWordOp (a : I) :
    ∀ (L : List (Neg I q × ℤ)), (∀ y ∈ L, ∃ c', y.1 = rootNeg q c') → ∀ v,
      Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (innerNeg q a a)) 0 (negWordOp q Ψ ρ L v) =
        negWordOp q Ψ ρ L (Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (innerNeg q a a)) 0 v) +
          (L.countP fun y => y.1 = rootNeg q a : K) • negWordOp q Ψ ρ L v
  | [], _, v => by
    rw [negWordOp_nil, negWordOp_nil, List.countP_nil, Nat.cast_zero, zero_smul, add_zero]
  | y :: L, hL, v => by
    obtain ⟨c', hc'⟩ := hL y List.mem_cons_self
    simp only [negWordOp_cons]
    obtain ⟨y1, y2⟩ := y
    simp only at hc'
    subst hc'
    rw [op_innerNeg_op_rootNeg, Parity.add_self, Parity.koszulSign_even_left, one_smul,
      op_innerNeg_diag_negWordOp a L (fun z hz => hL z (List.mem_cons_of_mem _ hz)) v, map_add, map_smul,
      List.countP_cons]
    by_cases hac : a = c'
    · subst hac
      rw [ite_eq_left rfl, zero_add]
      simp only [decide_true, ite_true, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      abel
    · have h1 : ¬ (rootNeg q c' = rootNeg q a) := fun h => hac (Sum.inr.inj (congrArg (fun z => z.1.1) h)).symm
      simp only [ite_eq_right hac, h1, decide_false, add_zero, Bool.false_eq_true, ite_false]

variable (p) in
/-- The parity of a word of letters of `𝔭`: the sum of the parities of its letters. -/
def wordPar : List (Neg I q × ℤ) → Parity
  | [] => .even
  | y :: L => (rowParity p y.1.1.1 + rowParity p y.1.1.2) + wordPar L

/-- **The terms of the commutator of `Ê_ab(k)` with a word of the letters of `𝔞`**: the span of the vectors
`Ê_{a,r_q}(k + m) · (the word without its letter Ê_{b,r_q}(m)) · v`, one for every letter `Ê_{b,r_q}(m)` of the
word. -/
noncomputable def innerRest (a b : I) (k : ℤ) (L : List (Neg I q × ℤ)) (v : NegExt q Ψ ρ) :
    Submodule K (NegExt q Ψ ρ) :=
  Submodule.span K {w | ∃ (i : ℕ) (hi : i < L.length), L[i].1 = rootNeg q b ∧
    w = Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (rootNeg q a)) (k + L[i].2)
      (negWordOp q Ψ ρ (L.eraseIdx i) v)}

omit [Algebra ℚ K] in
/-- **The commutator of `Ê_ab(k)` with a word of the letters of `𝔞`**: up to the sign of the parities,
`Ê_ab(k)` passes the word, and the rest lies in `innerRest`, since `[Ê_ab(k), Ê_{c,r_q}(m)] = δ_bc Ê_{a,r_q}(k + m)`. -/
theorem op_innerNeg_negWordOp_sub_mem (a b : I) (k : ℤ) :
    ∀ (L : List (Neg I q × ℤ)), (∀ y ∈ L, ∃ c', y.1 = rootNeg q c') → ∀ v,
      Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (innerNeg q a b)) k (negWordOp q Ψ ρ L v) -
        Parity.koszulSign K (p a + p b) (wordPar p L) •
          negWordOp q Ψ ρ L (Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (innerNeg q a b)) k v) ∈
        innerRest Ψ ρ a b k L v
  | [], _, v => by
    rw [negWordOp_nil, negWordOp_nil, wordPar, Parity.koszulSign_even_right, one_smul, sub_self]
    exact zero_mem _
  | y :: L, hL, v => by
    obtain ⟨c', hc'⟩ := hL y List.mem_cons_self
    obtain ⟨y1, y2⟩ := y
    simp only at hc'
    subst hc'
    have ih := op_innerNeg_negWordOp_sub_mem a b k L (fun z hz => hL z (List.mem_cons_of_mem _ hz)) v
    set r := Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (innerNeg q a b)) k (negWordOp q Ψ ρ L v) -
      Parity.koszulSign K (p a + p b) (wordPar p L) •
        negWordOp q Ψ ρ L (Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (innerNeg q a b)) k v) with hr
    have e1 : Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (innerNeg q a b)) k (negWordOp q Ψ ρ L v) =
        Parity.koszulSign K (p a + p b) (wordPar p L) •
          negWordOp q Ψ ρ L (Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (innerNeg q a b)) k v) + r := by
      rw [hr, add_sub_cancel]
    have e2 : wordPar p ((rootNeg q c', y2) :: L) = p c' + wordPar p L := by
      change (p c' + Parity.even) + wordPar p L = _
      rw [Parity.add_even]
    rw [negWordOp_cons, negWordOp_cons, op_innerNeg_op_rootNeg, e1, map_add, map_smul, smul_add, smul_smul, e2,
      Parity.koszulSign_add_right]
    -- the generators of the rest of the shorter word give generators of the rest of the word
    have h3 : ∀ w ∈ innerRest Ψ ρ a b k L v, Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (rootNeg q c')) y2 w ∈
        innerRest Ψ ρ a b k ((rootNeg q c', y2) :: L) v := by
      intro w hw
      refine Submodule.span_induction (p := fun w _ => Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ))
        (.inl (rootNeg q c')) y2 w ∈ innerRest Ψ ρ a b k ((rootNeg q c', y2) :: L) v) ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨i, hi, hb, rfl⟩
        rw [op_rootNeg_comm]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨i + 1, Nat.succ_lt_succ hi, hb, ?_⟩)
        rw [List.eraseIdx_cons_succ, negWordOp_cons]
        rfl
      · rw [map_zero]
        exact zero_mem _
      · intro x y _ _ hx hy
        rw [map_add]
        exact add_mem hx hy
      · intro c x _ hx
        rw [map_smul]
        exact Submodule.smul_mem _ _ hx
    have h4 : (if b = c' then Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (rootNeg q a)) (k + y2)
        (negWordOp q Ψ ρ L v) else 0) ∈ innerRest Ψ ρ a b k ((rootNeg q c', y2) :: L) v := by
      split_ifs with hb
      · subst hb
        exact Submodule.subset_span ⟨0, Nat.succ_pos _, rfl, rfl⟩
      · exact zero_mem _
    have h5 := add_mem (Submodule.smul_mem _ (Parity.koszulSign K (p a + p b) (p c')) (h3 r ih)) h4
    convert h5 using 1
    abel

/-- **The columns of a Young diagram cancel**: `∑_{(i,j) ∈ m} (2i + 1 - m'_j) = 0`, where `m'_j` is the length of the
column `j`. The reflection `i ↦ m'_j - 1 - i` in every column changes the sign of the terms. -/
theorem sum_cells_two_mul_add_one_sub_colLen (m : YoungDiagram) :
    ∑ x ∈ m.cells, (2 * (x.1 : ℤ) + 1 - m.colLen x.2) = 0 := by
  have hlt : ∀ x ∈ m.cells, x.1 < m.colLen x.2 := fun x hx => YoungDiagram.mem_iff_lt_colLen.mp hx
  refine Finset.sum_involution (fun x _ => (m.colLen x.2 - 1 - x.1, x.2)) (fun x hx => ?_) (fun x hx h e => ?_)
    (fun x hx => ?_) (fun x hx => ?_)
  · have := hlt x hx
    have e : ((m.colLen x.2 - 1 - x.1 : ℕ) : ℤ) = m.colLen x.2 - 1 - x.1 := by omega
    simp only
    rw [e]
    ring
  · have := hlt x hx
    have e1 := congrArg Prod.fst e
    simp only at e1
    apply h
    have : (m.colLen x.2 : ℤ) = 2 * x.1 + 1 := by omega
    rw [this]
    ring
  · have := hlt x hx
    exact YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
  · have := hlt x hx
    simp only
    exact Prod.ext (by omega) rfl

/-- **A sum over the first `n` rows of a Young diagram**, row by row: the row `n - 1 - c` for `c = 0, …, n - 1`. -/
theorem sum_cells_outerPart {A : Type*} [AddCommMonoid A] (n : ℕ) (l : YoungDiagram) (f : ℕ × ℕ → A) :
    ∑ x ∈ (outerPart l n 0).cells, f x =
      ∑ c : Fin n, ∑ s ∈ Finset.range (l.rowLen (n - 1 - c)), f (n - 1 - c, s) := by
  rw [Finset.sum_finset_product' _ (Finset.univ.image fun c : Fin n => n - 1 - (c : ℕ))
    (fun r => Finset.range (l.rowLen r)) (fun x => ?_) (f := fun r s => f (r, s)),
    Finset.sum_image fun c _ c' _ h => Fin.ext (by have := c.2; have := c'.2; omega)]
  rw [YoungDiagram.mem_cells, mem_outerPart, Finset.mem_image, Finset.mem_range, ← YoungDiagram.mem_iff_lt_rowLen]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨⟨n - 1 - x.1, by omega⟩, Finset.mem_univ _, by simp only; omega⟩, h1⟩
  · rintro ⟨⟨c, -, hc⟩, h1⟩
    exact ⟨h1, fun h => by have := c.2; omega⟩

/-- **The weight of the diagonal legs**: for the flow `g_0 ≤ ⋯ ≤ g_{n-1}` and `m = innerPart l n 0`, the diagram `l`
without its first `n` rows, `w_Λ = -∑_c (g_c + c) l_{n-1-c}`, where `l_r` is the length of the row `r` of `l`. The
rows `r ≥ n` of `l` cancel against `m` column by column. -/
theorem flowLegsWeight_innerPart {n : ℕ} {g : Fin n → ℕ} (hg : Monotone g) (l : YoungDiagram) :
    flowLegsWeight g l (innerPart l n 0) = -∑ c : Fin n, ((g c : ℤ) + c) * l.rowLen (n - 1 - c) := by
  set m := innerPart l n 0 with hm
  set ν := flowDiagram g with hν
  -- the columns of `l` through the cells of `m` have more than `n` cells
  have hcol : ∀ x ∈ m.cells, l.colLen x.2 = m.colLen x.2 + n := fun x hx => by
    have h1 : x.1 + n < l.colLen x.2 := YoungDiagram.mem_iff_lt_colLen.mp (mem_innerPart.mp hx)
    rw [hm, colLen_innerPart, Nat.add_zero]
    omega
  have hmax : ∀ x ∈ m.cells, max (ν.rowLen x.1) (l.colLen x.2) = m.colLen x.2 + n := fun x hx => by
    rw [max_eq_right ((rowLen_flowDiagram_le g x.1).trans (by rw [hcol x hx]; omega)), hcol x hx]
  rw [flowLegsWeight, legsOverlap_eq_sum, Finset.sum_congr rfl hmax]
  push_cast
  -- the sums over `l` as sums over the first `n` rows and over `m`
  have hA := sum_outerPart_add_sum_innerPart l n 0 fun x => ((x.1 : ℤ) + 1 - n)
  have hC := sum_outerPart_add_sum_innerPart l n 0 fun x => (ν.colLen x.1 : ℤ)
  have hC0 : ∑ x ∈ m.cells, (ν.colLen (x + (n, 0)).1 : ℤ) = 0 := Finset.sum_eq_zero fun x _ => by
    rw [Prod.fst_add, colLen_flowDiagram_of_le g (Nat.le_add_left n x.1), Nat.cast_zero]
  have hA1 : ∑ x ∈ m.cells, (((x + (n, 0)).1 : ℕ) + 1 - n : ℤ) = ∑ x ∈ m.cells, ((x.1 : ℤ) + 1) :=
    Finset.sum_congr rfl fun x _ => by rw [Prod.fst_add]; push_cast; ring
  have hinv := sum_cells_two_mul_add_one_sub_colLen m
  -- the first `n` rows
  have hout : ∑ x ∈ (outerPart l n 0).cells, ((x.1 : ℤ) + 1 - n) - ∑ x ∈ (outerPart l n 0).cells, (ν.colLen x.1 : ℤ) =
      -∑ c : Fin n, ((g c : ℤ) + c) * l.rowLen (n - 1 - c) := by
    rw [← Finset.sum_sub_distrib, sum_cells_outerPart, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    dsimp only
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hν, colLen_flowDiagram hg c]
    have := c.2
    have e : ((n - 1 - c : ℕ) : ℤ) = n - 1 - c := by omega
    rw [e]
    ring
  have hB : ∑ x ∈ m.cells, ((x.1 : ℤ) + 1) + ∑ x ∈ m.cells, ((x.1 : ℤ) + n) -
      ∑ x ∈ m.cells, ((m.colLen x.2 : ℤ) + n) = ∑ x ∈ m.cells, (2 * (x.1 : ℤ) + 1 - m.colLen x.2) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hA1] at hA
  rw [hC0, add_zero] at hC
  linarith

end Hook

end W1Infinity.BRST
