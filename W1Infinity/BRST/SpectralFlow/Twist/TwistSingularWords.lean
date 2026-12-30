module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistSingularBasis

import Mathlib.Tactic.LinearCombination

/-!
# Words of odd letters and the singular vectors of the module with the twist for one column

Let `n = 1`, `α` a natural number, `ρ` a finite dimensional representation of `𝔤𝔩(1+M|L)` over a field that contains
`ℚ`, and `X = T(A)` the module with the twist for the flow `α`. This file proves the steps of the description of the
singular vectors of `X` (`TwistSingular`), with the basis `e^{-(k+1)} [b w m_j]` of `TwistSingularBasis`; here `b` runs
over the words in PBW order in the letters of `𝔟` other than the letters `e_{u,m}` of the twist (`OtherWord`), and the
order puts the letters `θ_{c,d} = Ê_{c,r₀}(-d)` of the odd word first.

* `insWord`, `insSign`, `pairwise_insWord`, `insWord_inj`: **the insertion of a letter in an ordered word**, its sign,
  and its injectivity.
* `negWordOp_cons_insWord`, `negWordOp_cons_eq_zero`: **an odd letter of `𝔞` on an ordered word**: it moves to its
  place up to a sign, and it annihilates the word if it occurs in it.
* `Twisting.coord_comp_act_towerE`: **the operators of the twist on a basis `e^{-(k+1)} y_b` of a tower**: the
  coordinate at `(k, b)` of `e_j v` is the coordinate of `v` at `(k + δ_j, b)`.
* `repr_eq_zero_of_act_oddRoot`: **if a letter `θ` of the odd word annihilates `z`, the coordinates of `z` vanish at
  the words without `θ`.**
* `lowestTwistLin`, `lowestTwistLin_injective`: **the vectors `e^{-1} [Θ s]`** for all vectors `s` of `ρ`, which are
  the lowest vectors `w₀[t]` for top vectors `t` (`lowestTwistLin_eq`); the map `s ↦ e^{-1} [Θ s]` is injective for
  irrational `Ψ`.
* `eq_smul_of_pairwise_op_eq_zero`: **in an irreducible representation, the vectors annihilated by all raising
  operators for an order are proportional.**
* `sum_neg_mode_eq`: **the modes of a basis vector with the energy and the charge of a singular vector**: the sum of
  the modes of its letters is the sum of the modes of the odd word.
* `exponent_eq_zero_of_repr_ne_zero`, `mem_word_of_repr_ne_zero`, `eq_oneOdd_of_repr_ne_zero`,
  `exists_eq_lowestTwistLin`: **a vector annihilated by the nonnegative flowed modes of the roots `Ê_{a,r₀}`, with the
  energy and the charge of a singular vector, is a vector `e^{-1} [Θ t]`.**
* `exists_act_reductionRoot_lowestTwistLin`, `act_zero_oneCurr_lowestTwist`, `isTwistTop_op`: the zero modes of
  `Ê_{a,r₀}` and of the raising currents of `𝔤𝔩(M|L)` on these vectors act on `t`, up to a nonzero factor.

*Proofs.* The letters of `𝔞` supercommute (`op_rootNeg_comm`), and an odd letter squares to zero (`op_rootNeg_sq`); all
letters of an ordered word before a letter of the odd word are letters of the odd word, by the choice of the order. So
`θ` maps the basis vector of `b` to the basis vector of the word with `θ` inserted, up to a sign, or to zero; the
insertion is injective, and the coordinate at the inserted word of `θ z` is the coordinate of `z` at `b` up to the sign.
The operators `e_j` commute, and `e_j e^{-(k+1)} y = e^{-(k+1-δ_j)} y`, which is zero if `k_j = 0`
(`ModeLocalization.towerDiv_add_single_towerE`, `ModeLocalization.towerDiv_towerE`). The energy plus `α` times the
charge of a letter is minus its mode (`flowLineDeg_add_letterCharge`), of a letter `m_j` it is `α` times its total
charge, the flow adds `α²(M - L)`, and the twist adds `-∑ m` (`sum_neg_mode_eq`); comparing with the relation
`d + αc = -α|l| + (M - L)α(α - 1)/2` of the singular vectors (`energy_add_charge_of_singular`), the letters other than
the odd word have the modes summing to zero, but all modes are negative. The injectivity of `s ↦ e^{-1} [Θ s]` is the
argument of `lowestClosed_mem_of_lowestTwist_eq_zero` for all closed vectors: `A` is free over the polynomials in the
`e_j`, and `Θ s` does not lie in the span of the images of the letters of the twist (`lowestClosed_not_mem`). For the
uniqueness, the space of the vectors annihilated by the raising operators is stable under the diagonal matrix units, so
it contains a highest vector `v₁`, and the vectors of this space whose coordinate at a basis vector of `v₁` vanishes
form a space of the same kind without highest vectors (`GlRep.IsHighest.eq_bot`).
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

/-! ### Insertion of a letter in an ordered word -/

section Insert

variable {G : Type*} (lt : G → G → Prop) [DecidableRel lt]

/-- **The insertion of a letter `c` in a word ordered by `lt`**: before the first letter that is not smaller than
`c`. -/
def insWord (c : G) : List G → List G
  | [] => [c]
  | y :: l => if lt y c then y :: insWord c l else c :: y :: l

/-- **The sign of the insertion of an odd letter**: `(-1)^s`, where `s` is the number of the letters of the word before
the insertion point. -/
def insSign {R : Type*} [Ring R] (c : G) : List G → R
  | [] => 1
  | y :: l => if lt y c then -insSign c l else 1

/-- The inserted word is a permutation of `c :: l`. -/
theorem insWord_perm (c : G) : ∀ l : List G, (insWord lt c l).Perm (c :: l)
  | [] => List.Perm.refl _
  | y :: l => by
    unfold insWord
    split_ifs
    · exact ((insWord_perm c l).cons y).trans (List.Perm.swap c y l)
    · exact List.Perm.refl _

/-- The sign of an insertion is `±1`. -/
theorem insSign_mul_self {R : Type*} [Ring R] (c : G) : ∀ l : List G, insSign lt c l * insSign lt c l = (1 : R)
  | [] => by rw [insSign, mul_one]
  | y :: l => by
    unfold insSign
    split_ifs
    · rw [neg_mul_neg, insSign_mul_self c l]
    · rw [mul_one]

variable [IsStrictTotalOrder G lt] (P : G → Prop)

/-- **The insertion keeps the order**: if `l` is ordered (weakly, with repetitions only of letters with the property
`P`) and does not contain `c`, then so is the inserted word. -/
theorem pairwise_insWord (c : G) : ∀ l : List G, l.Pairwise (fun x y => lt x y ∨ (x = y ∧ P x)) → c ∉ l →
    (insWord lt c l).Pairwise (fun x y => lt x y ∨ (x = y ∧ P x))
  | [], _, _ => List.pairwise_singleton _ _
  | y :: l, hl, hc => by
    obtain ⟨hy, hl'⟩ := List.pairwise_cons.mp hl
    have hcy : c ≠ y := fun h => hc (h ▸ List.mem_cons_self)
    have hcl : c ∉ l := fun h => hc (List.mem_cons_of_mem _ h)
    unfold insWord
    split_ifs with h
    · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, pairwise_insWord c l hl' hcl⟩
      rcases List.mem_cons.mp ((insWord_perm lt c l).subset hz) with rfl | hz'
      · exact Or.inl h
      · exact hy z hz'
    · have hcy' : lt c y := by
        rcases trichotomous_of lt c y with h1 | h1 | h1
        · exact h1
        · exact absurd h1 hcy
        · exact absurd h1 h
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, hl⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact Or.inl hcy'
      · rcases hy z hz' with h2 | ⟨rfl, -⟩
        · exact Or.inl (_root_.trans hcy' h2)
        · exact Or.inl hcy'

/-- **The insertion is injective** on ordered words. -/
theorem insWord_inj (c : G) {l l' : List G} (hl : l.Pairwise (fun x y => lt x y ∨ (x = y ∧ P x)))
    (hl' : l'.Pairwise (fun x y => lt x y ∨ (x = y ∧ P x))) (h : insWord lt c l = insWord lt c l') : l = l' := by
  have h1 : (c :: l).Perm (c :: l') := ((insWord_perm lt c l).symm.trans (h ▸ List.Perm.refl _)).trans
    (insWord_perm lt c l')
  refine List.Perm.eq_of_pairwise (fun a b _ _ h2 h3 => ?_) hl hl' (List.Perm.cons_inv h1)
  rcases h2 with h2 | ⟨h2, -⟩
  · rcases h3 with h3 | ⟨h3, -⟩
    · exact absurd (_root_.trans h2 h3) (irrefl _)
    · exact h3.symm
  · exact h2

end Insert

/-! ### Odd letters of `𝔞` in words -/

section OddWords

variable {K : Type u} [Field K] [Algebra ℚ K] {I J : Type} [Fintype I] [DecidableEq I] {p : I → Parity} (Ψ : K)
  (ρ : GlRep K (rowParity (n := 1) p) J)

variable (p) in
/-- **The odd letters of `𝔞`**: the letters `Ê_{c,r₀}(m)` with `c` odd. -/
def IsOddRootLetter (y : Neg I (0 : Fin 1) × ℤ) : Prop := ∃ c, p c = Parity.odd ∧ y.1 = rootNeg (0 : Fin 1) c

variable (lt : Neg I (0 : Fin 1) × ℤ → Neg I (0 : Fin 1) × ℤ → Prop) [DecidableRel lt]

omit [Algebra ℚ K] in
/-- **An odd letter of `𝔞` moved to its place in an ordered word**: if all letters of the word before the insertion
point are odd letters of `𝔞`, then `c · w = ±(w with c inserted)` as operators, since these letters anticommute with
`c`. -/
theorem negWordOp_cons_insWord {c : Neg I (0 : Fin 1) × ℤ} (hc : IsOddRootLetter p c) :
    ∀ (l : List (Neg I (0 : Fin 1) × ℤ)), (∀ y ∈ l, lt y c → IsOddRootLetter p y) → ∀ v,
      negWordOp (0 : Fin 1) Ψ ρ (c :: l) v = (insSign lt c l : K) • negWordOp (0 : Fin 1) Ψ ρ (insWord lt c l) v
  | [], _, v => by rw [insSign, one_smul, insWord]
  | y :: l, hl, v => by
    unfold insWord insSign
    split_ifs with h
    · obtain ⟨c₀, hc₀, hc1⟩ := hc
      obtain ⟨y₀, hy₀, hy1⟩ := hl y List.mem_cons_self h
      have ih := negWordOp_cons_insWord ⟨c₀, hc₀, hc1⟩ l (fun z hz => hl z (List.mem_cons_of_mem _ hz)) v
      rw [negWordOp_cons] at ih
      rw [negWordOp_cons, negWordOp_cons, negWordOp_cons]
      obtain ⟨c1, c2⟩ := c
      obtain ⟨y1, y2⟩ := y
      simp only at hc1 hy1 ih ⊢
      subst hc1 hy1
      rw [op_rootNeg_comm, hc₀, hy₀, Parity.koszulSign_odd_odd, neg_one_smul, ih, map_smul, neg_smul]
    · rw [one_smul]

omit [DecidableRel lt] in
/-- **An odd letter of `𝔞` that occurs in an ordered word annihilates it**, if the letters before it are odd letters of
`𝔞`: it anticommutes with them, and its square is zero. -/
theorem negWordOp_cons_eq_zero {c : Neg I (0 : Fin 1) × ℤ} (hc : IsOddRootLetter p c) :
    ∀ (l : List (Neg I (0 : Fin 1) × ℤ)), IsPBWWord (negOPE p (0 : Fin 1) Ψ) lt l →
      (∀ y ∈ l, lt y c → IsOddRootLetter p y) → c ∈ l → ∀ v, negWordOp (0 : Fin 1) Ψ ρ (c :: l) v = 0
  | [], _, _, h, _ => absurd h List.not_mem_nil
  | y :: l, hl, hlt, h, v => by
    obtain ⟨hy, hl'⟩ := List.pairwise_cons.mp hl
    obtain ⟨c₀, hc₀, hc1⟩ := hc
    by_cases hyc : y = c
    · subst hyc
      rw [negWordOp_cons, negWordOp_cons]
      obtain ⟨y1, y2⟩ := y
      simp only at hc1
      subst hc1
      exact op_rootNeg_sq Ψ ρ hc₀ y2 _
    · have hcl : c ∈ l := (List.mem_cons.mp h).resolve_left (Ne.symm hyc)
      have hyc' : lt y c := (hy c hcl).resolve_right fun h' => hyc h'.1
      obtain ⟨y₀, hy₀, hy1⟩ := hlt y List.mem_cons_self hyc'
      have ih := negWordOp_cons_eq_zero ⟨c₀, hc₀, hc1⟩ l hl' (fun z hz => hlt z (List.mem_cons_of_mem _ hz)) hcl v
      rw [negWordOp_cons] at ih
      rw [negWordOp_cons, negWordOp_cons]
      obtain ⟨c1, c2⟩ := c
      obtain ⟨y1, y2⟩ := y
      simp only at hc1 hy1 ih ⊢
      subst hc1 hy1
      rw [op_rootNeg_comm, ih, map_zero, smul_zero]

end OddWords

end W1Infinity.BRST.Hook


namespace W1Infinity.BRST.Twisting

open VertexAlgebraTools ModeLocalization VertexSuperAlgebra

variable {K V : Type*} [Field K] [Algebra ℚ K] [AddCommGroup V] [Module K V] [VertexSuperAlgebra K V]

/-- **The operators of the twist on a basis `e^{-(k+1)} y_b` of a tower**: the coordinate at `(k, b)` of `e_j v` is the
coordinate of `v` at `(k + δ_j, b)`, since `e_j e^{-(k+1)} y_b = e^{-(k+1-δ_j)} y_b` if `k_j ≥ 1` and zero otherwise. -/
theorem coord_comp_act_towerE (Ds : List (TwistDatum K V)) (X : BundledSignedModule K V)
    (hcomm : ∀ i j, Commute (towerE Ds X i) (towerE Ds X j)) {β : Type*}
    (B : Module.Basis ((Fin Ds.length → ℕ) × β) K (twistTower Ds X).carrier) (y : β → X.carrier)
    (hB : ∀ kb, B kb = towerDiv Ds X (kb.1 + 1) (y kb.2)) (j : Fin Ds.length) (k : Fin Ds.length → ℕ) (b : β) :
    (B.coord (k, b)).comp ((twistTower Ds X).mod.act (Ds.get j).P (Ds.get j).u) = B.coord (k + Pi.single j 1, b) := by
  classical
  refine B.ext fun kb => ?_
  obtain ⟨k', b'⟩ := kb
  rw [LinearMap.comp_apply, hB, twistTower_act_towerDiv_of_commute Ds X (fun i => hcomm i j) _ _]
  change B.coord (k, b) (towerDiv Ds X (k' + 1) (towerE Ds X j (y b'))) =
    B.coord (k + Pi.single j 1, b) (towerDiv Ds X (k' + 1) (y b'))
  rw [← hB (k', b'), Module.Basis.coord_apply, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases hj : k' j = 0
  · -- the exponent of `e_j` is one: the vector vanishes
    rw [towerDiv_towerE Ds X hcomm _ _ j (by simp [hj]), map_zero, Finsupp.zero_apply, ite_eq_right]
    intro e
    simp only [Prod.mk.injEq] at e
    have := congrFun e.1 j
    simp [hj] at this
  · have e2 : k' + 1 = ((k' - Pi.single j 1) + 1) + Pi.single j 1 := funext fun i => by
      simp only [Pi.add_apply, Pi.sub_apply, Pi.one_apply, Pi.single_apply]
      split_ifs with hi
      · subst hi
        omega
      · omega
    rw [e2, towerDiv_add_single_towerE Ds X hcomm, ← hB (k' - Pi.single j 1, b'), Module.Basis.repr_self,
      Finsupp.single_apply]
    refine if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl
    · simp only [Prod.mk.injEq] at e ⊢
      obtain ⟨rfl, rfl⟩ := e
      refine ⟨funext fun i => ?_, rfl⟩
      simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply]
      split_ifs with hi
      · subst hi
        omega
      · omega
    · simp only [Prod.mk.injEq] at e ⊢
      obtain ⟨e1, rfl⟩ := e
      refine ⟨funext fun i => ?_, rfl⟩
      have := congrFun e1 i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply] at this ⊢
      split_ifs at this ⊢ <;> omega

end W1Infinity.BRST.Twisting

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

/-! ### The vectors `e^{-1} [Θ s]` -/

section LowestLin

variable {K : Type u} [Field K] [Algebra ℚ K] {I J : Type} [Fintype I] [DecidableEq I] {p : I → Parity} (Ψ : K)
  (α : ℕ) (ρ : GlRep K (rowParity (n := 1) p) J)

/-- **The closed vectors `Θ · s`** for all vectors `s` of `ρ`, for one column: `∏ Ê_{c,r₀}(-d) · s`. For one column all
vectors of the Weyl module are closed. -/
def lowestClosedLin : (J →₀ K) →ₗ[K] closedFlow (0 : Fin 1) ![α] Ψ ρ :=
  (negWordOp (0 : Fin 1) Ψ ρ (oneOdd p α) ∘ₗ letterMap (negRep (0 : Fin 1) Ψ ρ)).codRestrict _ fun s => by
    rw [closedFlow_one]
    exact negWordOp_mem_weyl Ψ ρ _ (letterMap_mem_weyl _ s)

/-- The closed vectors `Θ · s` are the vectors `lowestClosed s`. -/
theorem coe_lowestClosedLin (s : J →₀ K) :
    (lowestClosedLin Ψ α ρ s : NegExt (0 : Fin 1) Ψ ρ) = lowestClosed rfl Ψ ρ α s := rfl

variable [Finite J]

/-- **The vectors `e^{-1} [Θ s]` of `T(A)`** for all vectors `s` of `ρ`; for a top vector `t` this is `w₀[t]`. -/
def lowestTwistLin : (J →₀ K) →ₗ[K] (oneTwist Ψ α ρ).carrier :=
  ModeLocalization.towerDivLin (twistData p (0 : Fin 1) Ψ rfl ![α]) (flowBundled (0 : Fin 1) ![α] Ψ ρ) 1 ∘ₗ
    closedFlowClass (0 : Fin 1) ![α] Ψ ρ ∘ₗ lowestClosedLin Ψ α ρ

omit [Finite J] in
/-- For a top vector `t` the vector `e^{-1} [Θ t]` is the lowest vector `w₀[t]`. -/
theorem lowestTwistLin_eq {t : J →₀ K} (ht : IsTwistTop ρ t) :
    lowestTwistLin Ψ α ρ t = lowestTwist rfl Ψ ρ (isFlowShape_one α) ht := rfl

/-- **For irrational `Ψ`, if `e^{-1} [x] = 0` for a closed vector `x`, then `x` lies in the span of the images of the
letters of the twist**: `A` is free over the polynomials in the `e_j`, and `T(A)` has the basis `e^{-(k+1)} b_i`. -/
theorem mem_twistLetterRange_of_twistVector_eq_zero (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ)
    (x : closedFlow (0 : Fin 1) ![α] Ψ ρ) (h : twistVector rfl Ψ ρ 1 x = 0) :
    x.1 ∈ twistLetterRange rfl Ψ (g := ![α]) ρ := by
  classical
  obtain ⟨ι, b, -, -, hb, hs, -⟩ := exists_flowBasis_towerPow rfl Ψ ρ (isFlowShape_one α) hΨ
  have hcomm : ∀ i j, Commute
      (ModeLocalization.towerE (twistData p (0 : Fin 1) Ψ rfl ![α]) (flowBundled (0 : Fin 1) ![α] Ψ ρ) i)
      (ModeLocalization.towerE (twistData p (0 : Fin 1) Ψ rfl ![α]) (flowBundled (0 : Fin 1) ![α] Ψ ρ) j) := fun i j =>
        by
    rw [towerE_twistData, towerE_twistData]
    exact commute_act_reductionRoot p Ψ rfl (flowModule (0 : Fin 1) ![α] Ψ ρ 0) (twistPair rfl Ψ i).1.2 _ _
  -- the basis `e^k b_i` of `A`, the basis `e^{-(k+1)} b_i` of `T(A)`, and closed representatives of the `e^k b_i`
  let Bx := Module.Basis.mk hb hs.ge
  let TB := ModeLocalization.twistTowerBasis hcomm hb hs
  choose y hy using fun i => ((isFlowShape_one α).closedFlowClass_bijective (0 : Fin 1) Ψ ρ).2 (b i)
  let Θ : (Fin (twistData p (0 : Fin 1) Ψ rfl ![α]).length → ℕ) × ι → closedFlow (0 : Fin 1) ![α] Ψ ρ := fun kb =>
    ⟨negWordOp (0 : Fin 1) Ψ ρ (rootWord rfl Ψ kb.1) (y kb.2).1, negWordOp_mem_closedFlow (0 : Fin 1) Ψ ρ rfl
      (fun z hz => by
        obtain ⟨j, rfl⟩ := mem_rootWord rfl Ψ hz
        exact twistLetter_mem rfl Ψ j) (y kb.2).2⟩
  have hΘ : ∀ kb, closedFlowClass (0 : Fin 1) ![α] Ψ ρ (Θ kb) = Bx kb := fun kb => by
    rw [Module.Basis.mk_apply, ← hy, towerPow_closedFlowClass]
  let τ := ModeLocalization.towerDivLin (twistData p (0 : Fin 1) Ψ rfl ![α]) (flowBundled (0 : Fin 1) ![α] Ψ ρ) 1
  set c := Bx.repr (closedFlowClass (0 : Fin 1) ![α] Ψ ρ x) with hc
  -- `τ` maps `e^k b_i` to zero for `k ≠ 0` and to the basis vector `e^{-(1,…,1)} b_i` of `T(A)` for `k = 0`
  have hτ : ∀ kb, τ (Bx kb) = if kb.1 = 0 then TB kb else 0 := fun kb => by
    rw [Module.Basis.mk_apply]
    split_ifs with hk
    · rw [ModeLocalization.twistTowerBasis_apply, hk]
      change ModeLocalization.towerDiv _ _ 1
        ((List.ofFn fun j => ModeLocalization.towerE (twistData p (0 : Fin 1) Ψ rfl ![α])
        (flowBundled (0 : Fin 1) ![α] Ψ ρ) j ^ (0 : Fin (twistData p (0 : Fin 1) Ψ rfl ![α]).length → ℕ) j).prod
          (b kb.2)) = _
      simp
    · exact ModeLocalization.towerDiv_one_towerPow_eq_zero _ _ hcomm kb.1 hk (b kb.2)
  -- so the coordinates of `x` at `k = 0` vanish
  have hc0 : ∀ i, c (0, i) = 0 := fun i => by
    have h1 : TB.coord (0, i) ∘ₗ τ = Bx.coord (0, i) := Bx.ext fun kb => by
      rw [LinearMap.comp_apply, hτ, Module.Basis.coord_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply]
      by_cases hk : kb.1 = 0
      · rw [ite_eq_left hk, Module.Basis.repr_self, Finsupp.single_apply]
      · rw [ite_eq_right hk, map_zero, Finsupp.zero_apply, ite_eq_right fun e => hk (by rw [e])]
    have h2 : c (0, i) = TB.coord (0, i) (τ (closedFlowClass (0 : Fin 1) ![α] Ψ ρ x)) :=
      (LinearMap.congr_fun h1 _).symm
    have h3 : τ (closedFlowClass (0 : Fin 1) ![α] Ψ ρ x) = 0 := h
    rw [h2, h3, map_zero]
  -- `x` is the combination of the closed vectors `Θ_kb` with the coordinates `c`
  have hx : x = Finsupp.linearCombination K Θ c := by
    refine ((isFlowShape_one α).closedFlowClass_bijective (0 : Fin 1) Ψ ρ).1 ?_
    rw [Finsupp.apply_linearCombination]
    simp only [Function.comp_def, hΘ]
    exact (Bx.linearCombination_repr _).symm
  have hx' := congrArg Subtype.val hx
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum] at hx'
  rw [hx']
  refine Submodule.sum_mem _ fun kb hkb => ?_
  rw [Submodule.coe_smul]
  refine Submodule.smul_mem _ _ (negWordOp_rootWord_mem rfl Ψ ρ (fun hk => ?_) _)
  exact Finsupp.mem_support_iff.mp hkb (by rw [show kb = (0, kb.2) from Prod.ext hk rfl]; exact hc0 kb.2)

/-- **The map `s ↦ e^{-1} [Θ s]` is injective**, for irrational `Ψ`. -/
theorem lowestTwistLin_injective (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) :
    Function.Injective (lowestTwistLin Ψ α ρ) := by
  refine (injective_iff_map_eq_zero _).mpr fun s hs => ?_
  by_contra h0
  exact lowestClosed_not_mem rfl Ψ ρ (g := ![α]) h0
    (mem_twistLetterRange_of_twistVector_eq_zero Ψ α ρ hΨ (lowestClosedLin Ψ α ρ s) hs)

end LowestLin

end W1Infinity.BRST.Hook

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

/-! ### The odd letters on the basis -/

section OddBasis

variable {K : Type u} [Field K] [Algebra ℚ K] {I J : Type} [Fintype I] [DecidableEq I] {p : I → Parity} (Ψ : K)
  (α : ℕ) (ρ : GlRep K (rowParity (n := 1) p) J) (lt : Neg I (0 : Fin 1) × ℤ → Neg I (0 : Fin 1) × ℤ → Prop)

variable (p) in
/-- **The words in PBW order in the letters of `𝔟` other than the letters of the twist.** -/
abbrev OtherWord : Type :=
  {b : List (Neg I (0 : Fin 1) × ℤ) // (∀ y ∈ b, y ∈ borelLetters (0 : Fin 1) ∧ y ∉ Set.range (oneTwistLetter p Ψ α)) ∧
    IsPBWWord (negOPE p (0 : Fin 1) Ψ) lt b}

variable [IsStrictTotalOrder (Neg I (0 : Fin 1) × ℤ) lt] [DecidableRel lt]

/-- **The insertion of an odd letter `θ` of the odd word** in a word of `OtherWord` that does not contain it. -/
def insOther {c : Neg I (0 : Fin 1) × ℤ} (hc : c ∈ oneOdd p α) (b : OtherWord p Ψ α lt) (hb : c ∉ b.1) :
    OtherWord p Ψ α lt :=
  ⟨insWord lt c b.1, fun y hy => by
    rcases List.mem_cons.mp ((insWord_perm lt c b.1).subset hy) with rfl | hy'
    · exact ⟨mem_borelLetters_of_mem_oddRootWord rfl hc, notMem_range_oneLetter Ψ α hc⟩
    · exact b.2.1 y hy', pairwise_insWord lt _ c b.1 b.2.2 hb⟩

omit [IsStrictTotalOrder (Neg I (0 : Fin 1) × ℤ) lt] [DecidableRel lt] [DecidableEq I] in
/-- The letters of the odd word are odd letters of `𝔞`. -/
theorem isOddRootLetter_of_mem {y : Neg I (0 : Fin 1) × ℤ} (hy : y ∈ oneOdd p α) : IsOddRootLetter p y := by
  obtain ⟨c, hc, h1, -⟩ := (mem_oddRootWord rfl).mp hy
  exact ⟨c, hc, h1⟩

variable {Ψ α ρ lt}
variable (horder : ∀ y ∈ oneOdd p α, ∀ y', lt y' y → y' ∈ oneOdd p α ∨ y' ∈ Set.range (oneTwistLetter p Ψ α))
include horder

omit [IsStrictTotalOrder (Neg I (0 : Fin 1) × ℤ) lt] [DecidableRel lt] in
/-- The letters of a word of `OtherWord` before a letter of the odd word are odd letters of `𝔞`. -/
theorem isOddRootLetter_of_lt {c : Neg I (0 : Fin 1) × ℤ} (hc : c ∈ oneOdd p α) (b : OtherWord p Ψ α lt) :
    ∀ y ∈ b.1, lt y c → IsOddRootLetter p y := fun y hy hlt =>
  isOddRootLetter_of_mem α ((horder c hc y hlt).resolve_right (b.2.1 y hy).2)

/-- **An odd letter of the odd word on the closed vectors `[b w m_j]`**: zero if the letter occurs in `b`, and the
vector of the word with the letter inserted, up to the sign of the insertion, otherwise. -/
theorem wordClosed_cons_oddRoot {c : Neg I (0 : Fin 1) × ℤ} (hc : c ∈ oneOdd p α) (b : OtherWord p Ψ α lt)
    (w : List (Neg I (0 : Fin 1) × ℤ)) (j : J) :
    wordClosed Ψ α ρ (c :: (b.1 ++ w)) j = if h : c ∈ b.1 then 0 else
      (insSign lt c b.1 : K) • wordClosed Ψ α ρ ((insOther Ψ α lt hc b h).1 ++ w) j := by
  split_ifs with h
  · refine Subtype.ext ?_
    change negWordOp (0 : Fin 1) Ψ ρ (c :: b.1 ++ w) _ = 0
    rw [negWordOp_append]
    exact negWordOp_cons_eq_zero Ψ ρ lt (isOddRootLetter_of_mem α hc) b.1 b.2.2
      (isOddRootLetter_of_lt horder hc b) h _
  · refine Subtype.ext ?_
    change negWordOp (0 : Fin 1) Ψ ρ (c :: b.1 ++ w) _ = (insSign lt c b.1 : K) • negWordOp (0 : Fin 1) Ψ ρ
      (insWord lt c b.1 ++ w) _
    rw [negWordOp_append, negWordOp_append,
      negWordOp_cons_insWord Ψ ρ lt (isOddRootLetter_of_mem α hc) b.1 (isOddRootLetter_of_lt horder hc b)]

omit horder in
/-- **The modes of `Ê_{a,r₀}` on the vectors `e^{-k} [w m_j]`**: the flowed mode `α + m` is the unflowed mode `m`; it
commutes with the operators of the twist and adds the letter `Ê_{a,r₀}(m)` to the word. -/
theorem act_reductionRoot_towerDiv (a : I) (m : ℤ) (k : Fin (twistData p (0 : Fin 1) Ψ rfl ![α]).length → ℕ)
    (l : List (Neg I (0 : Fin 1) × ℤ)) (j : J) :
    (oneTwist Ψ α ρ).mod.act ((α : ℤ) + m) (reductionRoot p (0 : Fin 1) Ψ rfl a)
      (ModeLocalization.towerDiv (twistData p (0 : Fin 1) Ψ rfl ![α]) (flowBundled (0 : Fin 1) ![α] Ψ ρ) k
        (closedFlowClass (0 : Fin 1) ![α] Ψ ρ (wordClosed Ψ α ρ l j))) =
    ModeLocalization.towerDiv (twistData p (0 : Fin 1) Ψ rfl ![α]) (flowBundled (0 : Fin 1) ![α] Ψ ρ) k
      (closedFlowClass (0 : Fin 1) ![α] Ψ ρ (wordClosed Ψ α ρ ((rootNeg (0 : Fin 1) a, m) :: l) j)) := by
  refine (ModeLocalization.twistTower_act_towerDiv_of_commute _ _ (fun j' => ?_) k _).trans ?_
  · rw [towerE_twistData]
    exact commute_act_reductionRoot p Ψ rfl (flowModule (0 : Fin 1) ![α] Ψ ρ 0) (twistPair rfl Ψ j').1.2 _ _
  · congr 1
    refine (closedFlowClass_act (0 : Fin 1) ![α] Ψ ρ _
      ⟨rootCurr p (0 : Fin 1) Ψ a, rootCurr_mem p (0 : Fin 1) Ψ rfl a⟩ _).symm.trans ?_
    congr 1
    refine Subtype.ext ?_
    rw [coe_closedFlowModule_act_rootCurr Ψ ρ rfl]
    change Voa.op _ _ _ (negWordOp (0 : Fin 1) Ψ ρ l _) = negWordOp (0 : Fin 1) Ψ ρ (_ :: l) _
    rw [negWordOp_cons]
    congr 1
    simp

/-- **A singular vector has no coordinates at the words without an odd letter `θ`**: in the basis
`e^{-(k+1)} [b w m_j]` of `T(A)`, if `θ z = 0` for a letter `θ` of the odd word, then the coordinates of `z` vanish at
the words `b` that do not contain `θ`. The letter `θ` maps the basis vector of `b` to the basis vector of the word with
`θ` inserted, up to a sign, and this insertion is injective. -/
theorem repr_eq_zero_of_act_oddRoot {W : Set (List (Neg I (0 : Fin 1) × ℤ) × J)}
    (B : Module.Basis ((Fin (twistData p (0 : Fin 1) Ψ rfl ![α]).length → ℕ) × (OtherWord p Ψ α lt × W)) K
      (oneTwist Ψ α ρ).carrier)
    (hB : ∀ kb, B kb = ModeLocalization.towerDiv (twistData p (0 : Fin 1) Ψ rfl ![α]) (flowBundled (0 : Fin 1) ![α] Ψ ρ)
      (kb.1 + 1) (closedFlowClass (0 : Fin 1) ![α] Ψ ρ (wordClosed Ψ α ρ (kb.2.1.1 ++ kb.2.2.1.1) kb.2.2.1.2)))
    {c₀ : I} {d : ℤ} (hc : (rootNeg (0 : Fin 1) c₀, d) ∈ oneOdd p α) {z : (oneTwist Ψ α ρ).carrier}
    (hz : (oneTwist Ψ α ρ).mod.act ((α : ℤ) + d) (reductionRoot p (0 : Fin 1) Ψ rfl c₀) z = 0)
    (kb : (Fin (twistData p (0 : Fin 1) Ψ rfl ![α]).length → ℕ) × (OtherWord p Ψ α lt × W))
    (hkb : (rootNeg (0 : Fin 1) c₀, d) ∉ kb.2.1.1) : B.repr z kb = 0 := by
  classical
  obtain ⟨θ, hθdef⟩ : ∃ θ, θ = (oneTwist Ψ α ρ).mod.act ((α : ℤ) + d) (reductionRoot p (0 : Fin 1) Ψ rfl c₀) :=
    ⟨_, rfl⟩
  rw [← hθdef] at hz
  -- the letter on the basis vectors
  have hθ : ∀ kb' : (Fin (twistData p (0 : Fin 1) Ψ rfl ![α]).length → ℕ) × (OtherWord p Ψ α lt × W),
      θ (B kb') = if h : (rootNeg (0 : Fin 1) c₀, d) ∈ kb'.2.1.1 then 0 else
        (insSign lt (rootNeg (0 : Fin 1) c₀, d) kb'.2.1.1 : K) • B (kb'.1, insOther Ψ α lt hc kb'.2.1 h, kb'.2.2) :=
    fun kb' => by
      rw [hθdef, hB, act_reductionRoot_towerDiv, wordClosed_cons_oddRoot horder hc kb'.2.1]
      split_ifs with h
      · rw [map_zero]
        exact (ModeLocalization.towerDivLin _ _ _).map_zero
      · rw [map_smul, hB]
        exact ModeLocalization.towerDiv_smul _ _ _ _ _
  -- the coordinate at the inserted word
  have key : (B.coord (kb.1, insOther Ψ α lt hc kb.2.1 hkb, kb.2.2)).comp θ =
      (insSign lt (rootNeg (0 : Fin 1) c₀, d) kb.2.1.1 : K) • B.coord kb := B.ext fun kb' => by
    rw [LinearMap.comp_apply, hθ, LinearMap.smul_apply, Module.Basis.coord_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
    by_cases h1 : (rootNeg (0 : Fin 1) c₀, d) ∈ kb'.2.1.1
    · rw [dite_eq_left h1, map_zero, Finsupp.zero_apply, ite_eq_right fun (e : kb' = kb) => hkb (e ▸ h1), smul_zero]
    · rw [dite_eq_right h1, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
      by_cases e : kb' = kb
      · subst e
        rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right e, ite_eq_right, smul_zero, smul_zero]
        intro e'
        apply e
        simp only [Prod.mk.injEq] at e'
        obtain ⟨e1, e2, e3⟩ := e'
        have e4 : kb'.2.1.1 = kb.2.1.1 := insWord_inj lt _ _ kb'.2.1.2.2 kb.2.1.2.2 (congrArg Subtype.val e2)
        exact Prod.ext e1 (Prod.ext (Subtype.ext e4) e3)
  have h1 := LinearMap.congr_fun key z
  rw [LinearMap.comp_apply, hz, map_zero, LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul] at h1
  have h2 : (insSign lt (rootNeg (0 : Fin 1) c₀, d) kb.2.1.1 : K) ≠ 0 := fun h0 => by
    have := insSign_mul_self (R := K) lt (rootNeg (0 : Fin 1) c₀, d) kb.2.1.1
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  exact (mul_eq_zero.mp h1.symm).resolve_left h2

end OddBasis

end W1Infinity.BRST.Hook

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

/-! ### Uniqueness of the vectors annihilated by the raising operators -/

section Unique

variable {K : Type*} [Field K] [CharZero K] {I' J : Type*} [DecidableEq I'] {p' : I' → Parity} [Finite J]
  {ρ : GlRep K p' J}

/-- **The vectors annihilated by the raising operators of an irreducible finite dimensional representation are
proportional**: if `t₀ ≠ 0` and `t` are annihilated by all `E_xy` with `x` before `y` in an order, then `t` is a
multiple of `t₀`. The space of these vectors is stable under the diagonal matrix units, so it contains a highest vector
`v₁`; the vectors of this space whose coordinate at a basis vector of `v₁` vanishes form a space of the same kind
without highest vectors, so it is zero. -/
theorem eq_smul_of_pairwise_op_eq_zero (hρ : ρ.IsIrreducible) {o : List I'} (ho : IsOrder o) {t t₀ : J →₀ K}
    (h0 : t₀ ≠ 0) (ht : o.Pairwise fun x y => ρ.op (x, y) t = 0) (ht₀ : o.Pairwise fun x y => ρ.op (x, y) t₀ = 0) :
    ∃ c : K, t = c • t₀ := by
  classical
  -- the space of the vectors annihilated by the raising operators
  let S : Submodule K (J →₀ K) :=
    ⨅ (x : I' × I') (_ : o.idxOf x.1 < o.idxOf x.2), LinearMap.ker (ρ.op x)
  have hmem : ∀ v, v ∈ S ↔ o.Pairwise fun x y => ρ.op (x, y) v = 0 := fun v => by
    simp only [S, Submodule.mem_iInf, LinearMap.mem_ker]
    rw [ho.pairwise_iff]
    exact ⟨fun h a b hab => h (a, b) hab, fun h x hx => h x.1 x.2 hx⟩
  have hdiag : ∀ i, ∀ v ∈ S, ρ.op (i, i) v ∈ S := fun i v hv => by
    rw [hmem, ho.pairwise_iff] at hv ⊢
    intro a b hab
    have hv' := hv a b hab
    have e1 : (if b = i then ρ.op (a, i) v else 0) = 0 := by
      split_ifs with h
      · subst h
        exact hv'
      · rfl
    have e2 : (if i = a then ρ.op (i, b) v else 0) = 0 := by
      split_ifs with h
      · subst h
        exact hv'
      · rfl
    rw [GlRep.op_op]
    dsimp only
    rw [hv', map_zero, smul_zero, zero_add, e1, e2, smul_zero, sub_zero]
  have hraise : ∀ a b, o.idxOf a < o.idxOf b → ∀ v ∈ S, ρ.op (a, b) v ∈ S := fun a b hab v hv => by
    rw [(hmem v).mp hv |> ho.pairwise_iff.mp |> fun h => h a b hab]
    exact zero_mem _
  have hS0 : S ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨t₀, (hmem t₀).mpr ht₀, h0⟩
  obtain ⟨w, v₁, hv₁S, hv₁⟩ := ρ.exists_isHighest ho hS0 hdiag hraise
  obtain ⟨j₁, hj₁⟩ := Finsupp.ne_iff.mp hv₁.ne_zero
  -- every vector of `S` is a multiple of `v₁`
  have key : ∀ v ∈ S, v = (v j₁ / v₁ j₁) • v₁ := fun v hv => by
    let S' : Submodule K (J →₀ K) := S ⊓ LinearMap.ker (Finsupp.lapply j₁)
    have hS' : S' = ⊥ := hv₁.eq_bot hρ ho hj₁ (S := S')
      (fun i u hu => Submodule.mem_inf.mpr ⟨hdiag i u (Submodule.mem_inf.mp hu).1, by
        have := (Submodule.mem_inf.mp hu).2
        rw [LinearMap.mem_ker, Finsupp.lapply_apply] at this ⊢
        rw [GlRep.op_diag_apply, this, mul_zero]⟩)
      (fun a b hab u hu => Submodule.mem_inf.mpr ⟨hraise a b hab u (Submodule.mem_inf.mp hu).1, by
        rw [LinearMap.mem_ker, (hmem u).mp (Submodule.mem_inf.mp hu).1 |> ho.pairwise_iff.mp |> fun h => h a b hab]
        rfl⟩)
      (fun u hu => by
        have := (Submodule.mem_inf.mp hu).2
        rwa [LinearMap.mem_ker, Finsupp.lapply_apply] at this)
    have h1 : v - (v j₁ / v₁ j₁) • v₁ ∈ S' := Submodule.mem_inf.mpr ⟨sub_mem hv (Submodule.smul_mem _ _ hv₁S), by
      rw [LinearMap.mem_ker, Finsupp.lapply_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul,
        div_mul_cancel₀ _ hj₁, sub_self]⟩
    rw [hS', Submodule.mem_bot, sub_eq_zero] at h1
    exact h1
  obtain ⟨a, ha⟩ : ∃ a : K, t = a • v₁ := ⟨_, key t ((hmem t).mpr ht)⟩
  obtain ⟨b, hb⟩ : ∃ b : K, t₀ = b • v₁ := ⟨_, key t₀ ((hmem t₀).mpr ht₀)⟩
  have hb0 : b ≠ 0 := fun h => h0 (by rw [hb, h, zero_smul])
  exact ⟨a / b, by rw [ha, hb, smul_smul, div_mul_cancel₀ _ hb0]⟩

end Unique

end W1Infinity.BRST.Hook

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

/-! ### Top vectors, roots and the line weights of the letters -/

section Letters

variable {K : Type u} [Field K] [Algebra ℚ K] {I J : Type} [Fintype I] [DecidableEq I] {p : I → Parity} (Ψ : K)
  (α : ℕ) {ρ : GlRep K (rowParity (n := 1) p) J}

omit [Algebra ℚ K] [Fintype I] in
/-- **The matrix units of `𝔤𝔩(M|L)` map top vectors to top vectors**: `[E_{c r₀}, E_ab] = ∓δ_bc E_{a r₀}`. -/
theorem isTwistTop_op {t : J →₀ K} (ht : IsTwistTop ρ t) (a b : I) : IsTwistTop ρ (ρ.op (.inr a, .inr b) t) := by
  refine ⟨fun c i => ?_, fun c d hcd => absurd hcd (by omega)⟩
  rw [GlRep.op_op]
  dsimp only
  rw [ht.1 c i, map_zero, smul_zero, zero_add, ite_eq_right (fun h => Sum.inl_ne_inr h)]
  split_ifs with h
  · rw [ht.1 a i, smul_zero, sub_zero]
  · rw [smul_zero, sub_zero]

omit [Algebra ℚ K] in
/-- **A letter of `𝔞` moved through a word of letters of `𝔞`**: `x w = ε w x` with a number `ε ≠ 0`, a product of signs,
since the letters of `𝔞` supercommute. -/
theorem exists_op_rootNeg_negWordOp (c : I) (m : ℤ) :
    ∀ L : List (Neg I (0 : Fin 1) × ℤ), (∀ y ∈ L, ∃ c', y.1 = rootNeg (0 : Fin 1) c') → ∃ ε : K, ε ≠ 0 ∧ ∀ v,
      Voa.op ((negOPE p (0 : Fin 1) Ψ).extend (negRep (0 : Fin 1) Ψ ρ)) (.inl (rootNeg (0 : Fin 1) c)) m
        (negWordOp (0 : Fin 1) Ψ ρ L v) = ε • negWordOp (0 : Fin 1) Ψ ρ L
          (Voa.op ((negOPE p (0 : Fin 1) Ψ).extend (negRep (0 : Fin 1) Ψ ρ)) (.inl (rootNeg (0 : Fin 1) c)) m v)
  | [], _ => ⟨1, one_ne_zero, fun v => (one_smul K _).symm⟩
  | y :: L, hL => by
    obtain ⟨ε, hε, h⟩ := exists_op_rootNeg_negWordOp c m L fun z hz => hL z (List.mem_cons_of_mem _ hz)
    obtain ⟨c', hc'⟩ := hL y List.mem_cons_self
    refine ⟨Parity.koszulSign K (p c) (p c') * ε, mul_ne_zero ?_ hε, fun v => ?_⟩
    · rcases p c <;> rcases p c' <;> simp [Parity.koszulSign]
    · obtain ⟨y1, y2⟩ := y
      simp only at hc'
      subst hc'
      rw [negWordOp_cons, negWordOp_cons, op_rootNeg_comm, h, map_smul, smul_smul]

omit [Algebra ℚ K] in
/-- **The line weight plus `α` times the charge of a letter is minus its mode**: for `Ê_rs(m)` the gaps of the rows are
`α` for `r₀` and `0` for the rows of `I`, and the charge is `[r ∈ I] - [s ∈ I]`. -/
theorem flowLineDeg_add_letterCharge (y : Neg I (0 : Fin 1) × ℤ) :
    flowLineDeg (0 : Fin 1) ![α] ρ (.inl y.1) y.2 + α * letterCharge K (0 : Fin 1) ρ (.inl y.1) = -y.2 := by
  obtain ⟨⟨⟨r, s⟩, h⟩, m⟩ := y
  simp only [flowLineDeg, letterCharge, genRowWt, Sum.elim_inl, GeneralLinear.diagWt]
  rcases r with i | a <;> rcases s with i' | b
  · simp [rowGap]
  · simp [rowGap]
    ring
  · simp [rowGap]
    ring
  · simp [rowGap, Finset.sum_sub_distrib]

omit [Algebra ℚ K] in
/-- The weight of a letter `m_j` plus `α` times its charge is `α` times its total charge. -/
theorem flowBlockWeight_add_letterCharge (j : J) :
    flowBlockWeight ![α] ρ j + α * letterCharge K (0 : Fin 1) ρ (.inr j) = α * ∑ r, ρ.wt j r := by
  simp only [flowBlockWeight, letterCharge, genRowWt, Sum.elim_inr, Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fin.isValue, Matrix.cons_val_zero, Fin.val_zero, CharP.cast_eq_zero, add_zero]
  ring

omit [Algebra ℚ K] in
/-- The charge of the odd word is `L α`: every letter `Ê_{c,r₀}` has the charge one. -/
theorem sum_letterCharge_oddRootWord :
    ((oneOdd p α).map fun y => letterCharge K (0 : Fin 1) ρ (.inl y.1)).sum = (oddCount p * α : ℕ) := by
  rw [oneOdd, oddRootWord, sum_map_flatMap, Finset.sum_map_toList]
  have h1 : ∀ a : {a : I // p a = Parity.odd}, (((List.range α).map fun d =>
      ((⟨((.inr a.1 : Row 1 I), (.inl (0 : Fin 1) : Row 1 I)), deg_root (0 : Fin 1) rfl a.1⟩ : Neg I (0 : Fin 1)),
        -((d + 1 : ℕ) : ℤ))).map fun y => letterCharge K (0 : Fin 1) ρ (.inl y.1)).sum = (α : ℤ) := fun a => by
    rw [List.map_map]
    simp [Function.comp_def, letterCharge, genRowWt, GeneralLinear.diagWt, Finset.filter_eq']
  rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_const, Finset.card_univ, Fintype.card_subtype, nsmul_eq_mul]
  push_cast
  rw [oddCount]

end Letters

end W1Infinity.BRST.Hook

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

/-! ### Eigenvalues on a basis -/

/-- **The basis vectors in the support of an eigenvector of a diagonal operator have its eigenvalue.** -/
theorem eq_of_repr_ne_zero {K : Type*} [Field K] {ι V : Type*} [AddCommGroup V] [Module K V] (B : Module.Basis ι K V)
    {T : Module.End K V} {μ : ι → K} (hT : ∀ i, T (B i) = μ i • B i) {z : V} {c : K} (hz : T z = c • z) {i : ι}
    (hi : B.repr z i ≠ 0) : μ i = c := by
  classical
  have h1 : (B.coord i).comp T = μ i • B.coord i := B.ext fun k => by
    rw [LinearMap.comp_apply, hT, map_smul, LinearMap.smul_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul, smul_eq_mul]
    split_ifs with hk
    · rw [hk]
    · rw [mul_zero, mul_zero]
  have h2 := LinearMap.congr_fun h1 z
  rw [LinearMap.comp_apply, hz, map_smul, LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul,
    smul_eq_mul] at h2
  exact (mul_right_cancel₀ hi h2).symm

section Roots

variable {K : Type u} [Field K] [Algebra ℚ K] {I J : Type} [Fintype I] [DecidableEq I] {p : I → Parity} (Ψ : K)
  (α : ℕ) (ρ : GlRep K (rowParity (n := 1) p) J)

omit [Fintype I] [DecidableEq I] in
/-- The rows of one column in the order `o` of `I` followed by `r₀` are an order. -/
theorem isOrder_rowOrder {o : List I} (ho : IsOrder o) : IsOrder (o.map (Sum.inr : I → Row 1 I) ++ [Sum.inl 0]) := by
  refine ⟨List.nodup_append.mpr ⟨ho.nodup.map Sum.inr_injective, List.nodup_singleton _, ?_⟩, fun x => ?_⟩
  · intro x hx y hy
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_singleton.mp hy]
    exact Sum.inr_ne_inl
  · rcases x with c | a
    · rw [Fin.fin_one_eq_zero c]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    · exact List.mem_append_left _ (List.mem_map_of_mem (ho.mem a))

/-- **The modes of `Ê_{a,r₀}` on the vectors `e^{-k} [x]`**: the flowed mode `α + m` is the unflowed mode `m`, which
commutes with the operators of the twist. -/
theorem act_reductionRoot_twistVector (a : I) (m : ℤ) (k : Fin (twistData p (0 : Fin 1) Ψ rfl ![α]).length → ℕ)
    (x : closedFlow (0 : Fin 1) ![α] Ψ ρ) :
    (oneTwist Ψ α ρ).mod.act ((α : ℤ) + m) (reductionRoot p (0 : Fin 1) Ψ rfl a) (twistVector rfl Ψ ρ k x) =
      twistVector rfl Ψ ρ k ⟨Voa.op ((negOPE p (0 : Fin 1) Ψ).extend (negRep (0 : Fin 1) Ψ ρ))
        (.inl (rootNeg (0 : Fin 1) a)) m x.1,
          (closedFlow_one (0 : Fin 1) ![α] Ψ ρ).ge
            (op_mem_weyl _ _ _ ((closedFlow_one (0 : Fin 1) ![α] Ψ ρ).le x.2))⟩ :=
    by
  refine (ModeLocalization.twistTower_act_towerDiv_of_commute _ _ (fun j' => ?_) k _).trans ?_
  · rw [towerE_twistData]
    exact commute_act_reductionRoot p Ψ rfl (flowModule (0 : Fin 1) ![α] Ψ ρ 0) (twistPair rfl Ψ j').1.2 _ _
  · congr 1
    refine (closedFlowClass_act (0 : Fin 1) ![α] Ψ ρ _
      ⟨rootCurr p (0 : Fin 1) Ψ a, rootCurr_mem p (0 : Fin 1) Ψ rfl a⟩ _).symm.trans ?_
    congr 1
    refine Subtype.ext ?_
    rw [coe_closedFlowModule_act_rootCurr Ψ ρ rfl]
    congr 1
    simp

variable [Finite J]

omit [Finite J] in
/-- **The zero mode of `Ê_{a,r₀}` on the vectors `e^{-1} [Θ s]`**: the flowed mode `α` is the unflowed zero mode,
which passes the odd word up to a factor `ε ≠ 0` that does not depend on `s`, and acts on `s` by `E_{a,r₀}`. -/
theorem exists_act_reductionRoot_lowestTwistLin (a : I) : ∃ ε : K, ε ≠ 0 ∧ ∀ s,
    (oneTwist Ψ α ρ).mod.act (α : ℤ) (reductionRoot p (0 : Fin 1) Ψ rfl a) (lowestTwistLin Ψ α ρ s) =
      ε • lowestTwistLin Ψ α ρ (ρ.op (.inr a, .inl 0) s) := by
  have hL : ∀ y ∈ oneOdd p α, ∃ c', y.1 = rootNeg (0 : Fin 1) c' := fun y hy => by
    obtain ⟨c', -, h, -⟩ := (mem_oddRootWord rfl).mp hy
    exact ⟨c', h⟩
  obtain ⟨ε, hε, h⟩ := exists_op_rootNeg_negWordOp Ψ (ρ := ρ) a 0 (oneOdd p α) hL
  refine ⟨ε, hε, fun s => ?_⟩
  have e := act_reductionRoot_twistVector Ψ α ρ a 0 1 (lowestClosedLin Ψ α ρ s)
  rw [add_zero] at e
  refine e.trans ?_
  change _ = ε • twistVector rfl Ψ ρ 1 (lowestClosedLin Ψ α ρ (ρ.op (.inr a, .inl 0) s))
  refine Eq.trans ?_ (ModeLocalization.towerDiv_smul _ _ _ ε _)
  refine congrArg _ ((congrArg _ ?_).trans (map_smul _ ε _))
  refine Subtype.ext ?_
  rw [Submodule.coe_smul]
  change Voa.op _ _ 0 (negWordOp (0 : Fin 1) Ψ ρ (oneOdd p α) _) = ε • negWordOp (0 : Fin 1) Ψ ρ (oneOdd p α) _
  rw [h, op_letterMap_zero]
  rfl

end Roots

end W1Infinity.BRST.Hook

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

section Arith

variable {K : Type u} [Field K] [Algebra ℚ K] {I J : Type} [Fintype I] [DecidableEq I] {p : I → Parity} (Ψ : K)
  (α : ℕ) {ρ : GlRep K (rowParity (n := 1) p) J}

omit [Algebra ℚ K] [DecidableEq I] in
/-- The sum of the signs of the indices is `M - L`. -/
theorem sum_parSign (p : I → Parity) : ∑ a, parSign (p a) = (evenCount p : ℤ) - oddCount p := by
  have h := sdim_eq ℤ p
  rw [sdim] at h
  rw [← h]
  exact Finset.sum_congr rfl fun a _ => by cases p a <;> rfl

omit [Algebra ℚ K] in
/-- The line weight plus `α` times the charge of a word is minus the sum of its modes. -/
theorem sum_flowLineDeg_add_letterCharge (l : List (Neg I (0 : Fin 1) × ℤ)) :
    (l.map fun y => flowLineDeg (0 : Fin 1) ![α] ρ (.inl y.1) y.2).sum +
      α * (l.map fun y => letterCharge K (0 : Fin 1) ρ (.inl y.1)).sum = (l.map fun y => -y.2).sum := by
  induction l with
  | nil => simp
  | cons y l ih =>
    simp only [List.map_cons, List.sum_cons]
    linear_combination ih + flowLineDeg_add_letterCharge α (ρ := ρ) y

/-- **The modes of a basis vector with the energy and the charge of a singular vector.** Let the class `[l m_j]` of a
word `l`, divided by all `e_i` once, have the energy `d` and the charge `c` with `d + αc = α e + (M - L)α(α - 1)/2`,
where `e` is the total charge of `m_j`. Then the sum of the modes of the letters of `l` is the sum of the modes of the
odd word: both are `-L α(α + 1)/2`. -/
theorem sum_neg_mode_eq (l : List (Neg I (0 : Fin 1) × ℤ)) (j : J) {d c e : ℤ}
    (hE : flowBlockWeight ![α] ρ j + (l.map fun y => flowLineDeg (0 : Fin 1) ![α] ρ (.inl y.1) y.2).sum +
      ∑ i, (((1 : Fin (twistData p (0 : Fin 1) Ψ rfl ![α]).length → ℕ) i : ℕ) : ℤ) *
        ((twistData p (0 : Fin 1) Ψ rfl ![α]).get i).P = d)
    (hC : letterCharge K (0 : Fin 1) ρ (.inr j) + (l.map fun y => letterCharge K (0 : Fin 1) ρ (.inl y.1)).sum +
      (![α] (0 : Fin 1) : ℤ) * ∑ a, parSign (p a) -
        ∑ i, (((1 : Fin (twistData p (0 : Fin 1) Ψ rfl ![α]).length → ℕ) i : ℕ) : ℤ) = c)
    (hdc : d + α * c = α * e + twistShift p α) (hwt : ∑ r, ρ.wt j r = e) :
    (l.map fun y => -y.2).sum = ((oneOdd p α).map fun y => -y.2).sum := by
  have h1 := sum_flowLineDeg_add_letterCharge α (ρ := ρ) l
  have h2 := sum_flowLineDeg_add_letterCharge α (ρ := ρ) (oneOdd p α)
  have h3 := flowBlockWeight_add_letterCharge α (ρ := ρ) j
  have h4 := sum_twistData_P (p := p) (q := (0 : Fin 1)) (hq := rfl) (Ψ := Ψ) (g := ![α])
  have h5 := length_twistData (p := p) (q := (0 : Fin 1)) (Ψ := Ψ) rfl ![α]
  have h6 := sum_flowLineDeg_oddRootWord (p := p) (q := (0 : Fin 1)) (hq := rfl) (g := ![α]) (ρ := ρ)
  have h7 := sum_letterCharge_oddRootWord α (ρ := ρ) (p := p)
  have h8 := sum_parSign p
  simp only [Pi.one_apply, Nat.cast_one, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Matrix.cons_val_zero] at hE hC h4 h5 h6
  rw [h5] at hC
  rw [hwt] at h3
  simp only [twistShift] at hdc
  change ((oneOdd p α).map fun y => flowLineDeg (0 : Fin 1) ![α] ρ (.inl y.1) y.2).sum = _ at h6
  push_cast at hC h4 h6 h7 hdc
  rw [h4] at hE
  rw [h6, h7] at h2
  rw [h8] at hC
  linear_combination hE + (α : ℤ) * hC + hdc - h3 - h1 + h2

end Arith

section ZeroModes

variable {K : Type u} [Field K] [Algebra ℚ K] {I J : Type} [Fintype I] [DecidableEq I] {p : I → Parity} (Ψ : K)
  (α : ℕ) {ρ : GlRep K (rowParity (n := 1) p) J} [Finite J]

/-- **The raising zero modes of `𝔤𝔩(M|L)` on the lowest vector for one column**: `E_ab(0) w₀[t] = ε w₀[E_ab t]` for
`a ≠ b`, with a number `ε ≠ 0`, the sign in `act_zero_reductionCurr_lowestTwist_of_ne`. -/
theorem act_zero_oneCurr_lowestTwist {t : J →₀ K} (ht : IsTwistTop ρ t) {a b : I} (hab : a ≠ b) :
    ∃ ε : K, ε ≠ 0 ∧ (oneTwist Ψ α ρ).mod.act 0 (oneCurr p Ψ (.inr a, .inr b))
      (lowestTwist rfl Ψ ρ (isFlowShape_one α) ht) =
        ε • lowestTwist rfl Ψ ρ (isFlowShape_one α) (isTwistTop_op ht a b) := by
  refine ⟨Parity.koszulSign K (p a + p b) (wordPar p (oddRootWord rfl p (![α] (0 : Fin 1)))), ?_,
    act_zero_reductionCurr_lowestTwist_of_ne Ψ ρ rfl (isFlowShape_one α) ht (isTwistTop_op ht a b) hab rfl⟩
  rcases p a + p b <;> rcases wordPar p (oddRootWord rfl p (![α] (0 : Fin 1))) <;> simp [Parity.koszulSign]

omit [Algebra ℚ K] [Fintype I] [Finite J] in
/-- **Top vectors that are highest for `o` are highest for `o` followed by `r₀`.** -/
theorem pairwise_rowOrder_of_isTwistTop {o : List I} {t : J →₀ K} (ht : IsTwistTop ρ t)
    (hh : o.Pairwise fun a b => ρ.op (.inr a, .inr b) t = 0) :
    (o.map (Sum.inr : I → Row 1 I) ++ [Sum.inl 0]).Pairwise fun x y => ρ.op (x, y) t = 0 :=
  List.pairwise_append.mpr ⟨List.pairwise_map.mpr hh, List.pairwise_singleton _ _, fun x hx y hy => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_singleton.mp hy]
    exact ht.1 a 0⟩

end ZeroModes

section Support

variable {K : Type u} [Field K] [Algebra ℚ K] {I J : Type} [Fintype I] [DecidableEq I] {p : I → Parity} {Ψ : K}
  {α : ℕ} {ρ : GlRep K (rowParity (n := 1) p) J} [Finite J]
  {lt : Neg I (0 : Fin 1) × ℤ → Neg I (0 : Fin 1) × ℤ → Prop} [IsStrictTotalOrder (Neg I (0 : Fin 1) × ℤ) lt]
  {W : Set (List (Neg I (0 : Fin 1) × ℤ) × J)}
  (B : Module.Basis ((Fin (twistData p (0 : Fin 1) Ψ rfl ![α]).length → ℕ) × (OtherWord p Ψ α lt × W)) K
    (oneTwist Ψ α ρ).carrier)
  (hB : ∀ kb, B kb = ModeLocalization.towerDiv (twistData p (0 : Fin 1) Ψ rfl ![α]) (flowBundled (0 : Fin 1) ![α] Ψ ρ)
    (kb.1 + 1) (closedFlowClass (0 : Fin 1) ![α] Ψ ρ (wordClosed Ψ α ρ (kb.2.1.1 ++ kb.2.2.1.1) kb.2.2.1.2)))
  {z : (oneTwist Ψ α ρ).carrier}
  (hroot : ∀ (a : I) (n : ℤ), 0 ≤ n → (oneTwist Ψ α ρ).mod.act n (reductionRoot p (0 : Fin 1) Ψ rfl a) z = 0)
include hB hroot

omit [Finite J] [IsStrictTotalOrder (Neg I (0 : Fin 1) × ℤ) lt] in
/-- **A vector annihilated by the nonnegative flowed modes of the roots has only the exponents `(1, …, 1)`** in the
basis `e^{-(k+1)} [b w m_j]`: if `k_j ≥ 1`, the coordinate at `k` is the coordinate of `e_j z = 0` at `k - δ_j`. -/
theorem exponent_eq_zero_of_repr_ne_zero
    (kb : (Fin (twistData p (0 : Fin 1) Ψ rfl ![α]).length → ℕ) × (OtherWord p Ψ α lt × W))
    (hkb : B.repr z kb ≠ 0) : kb.1 = 0 := by
  classical
  by_contra hne
  obtain ⟨j, hj⟩ : ∃ j, kb.1 j ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  have e : B.coord (kb.1 - Pi.single j 1, kb.2) ((oneTwist Ψ α ρ).mod.act
        ((twistData p (0 : Fin 1) Ψ rfl ![α]).get j).P ((twistData p (0 : Fin 1) Ψ rfl ![α]).get j).u z) =
      B.coord (kb.1 - Pi.single j 1 + Pi.single j 1, kb.2) z :=
    LinearMap.congr_fun (Twisting.coord_comp_act_towerE (twistData p (0 : Fin 1) Ψ rfl ![α])
      (flowBundled (0 : Fin 1) ![α] Ψ ρ) (commute_towerE_twistData Ψ ρ rfl) B
      (fun b => closedFlowClass (0 : Fin 1) ![α] Ψ ρ (wordClosed Ψ α ρ (b.1.1 ++ b.2.1.1) b.2.1.2)) hB j
      (kb.1 - Pi.single j 1) kb.2) z
  have hej : (oneTwist Ψ α ρ).mod.act
      ((twistData p (0 : Fin 1) Ψ rfl ![α]).get j).P ((twistData p (0 : Fin 1) Ψ rfl ![α]).get j).u z = 0 := by
    rw [twistData_get]
    exact hroot _ _ (by have := (twistPair_bounds rfl Ψ j).2; simp only [rootDatum]; omega)
  rw [hej, map_zero, Module.Basis.coord_apply,
    show kb.1 - Pi.single j 1 + Pi.single j 1 = kb.1 from funext fun i => by
      simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply]
      split_ifs with hi
      · subst hi
        omega
      · omega] at e
  exact hkb e.symm

variable (horder : ∀ y ∈ oneOdd p α, ∀ y', lt y' y → y' ∈ oneOdd p α ∨ y' ∈ Set.range (oneTwistLetter p Ψ α))
include horder

omit [Finite J] in
/-- **A vector annihilated by the nonnegative flowed modes of the roots contains all letters of the odd word** in every
word of its support (`repr_eq_zero_of_act_oddRoot`). -/
theorem mem_word_of_repr_ne_zero
    (kb : (Fin (twistData p (0 : Fin 1) Ψ rfl ![α]).length → ℕ) × (OtherWord p Ψ α lt × W))
    (hkb : B.repr z kb ≠ 0) : ∀ y ∈ oneOdd p α, y ∈ kb.2.1.1 := fun y hy => by
  classical
  by_contra hy'
  obtain ⟨c₀, -, hy1, hy2, -⟩ := (mem_oddRootWord rfl).mp hy
  obtain ⟨y1, y2⟩ := y
  simp only at hy1 hy2
  subst hy1
  exact hkb (repr_eq_zero_of_act_oddRoot horder B hB hy (hroot c₀ _ (by omega)) kb hy')

/-- **The support of a singular vector**: if moreover `z` is an eigenvector of the energy and of the charge with
`d + αc = α e + (M - L)α(α - 1)/2`, where all basis vectors of `ρ` have the total charge `e`, then every word of its
support is the odd word, with no letters outside of `𝔟`. The sum of the modes of the letters of a word of the support
is that of the odd word (`sum_neg_mode_eq`), the word contains the odd word, and all letters have negative modes. -/
theorem eq_oneOdd_of_repr_ne_zero (hW : ∀ x ∈ W, ∀ y ∈ x.1, y.2 < 0 ∧ y ∉ borelLetters (0 : Fin 1))
    (hpw : (oneOdd p α).Pairwise lt) {d c e : ℤ} (hd : twistEnergy rfl Ψ ρ (isFlowShape_one α) z = (d : K) • z)
    (hc : twistCharge (q := (0 : Fin 1)) (g := ![α]) rfl Ψ ρ z = (c : K) • z)
    (hdc : d + α * c = α * e + twistShift p α) (hwt : ∀ j, ∑ r, ρ.wt j r = e)
    (kb : (Fin (twistData p (0 : Fin 1) Ψ rfl ![α]).length → ℕ) × (OtherWord p Ψ α lt × W))
    (hkb : B.repr z kb ≠ 0) : kb.2.1.1 = oneOdd p α ∧ kb.2.2.1.1 = [] := by
  have : CharZero K := algebraRat.charZero K
  have hk0 := exponent_eq_zero_of_repr_ne_zero B hB hroot kb hkb
  have hE : ∀ kb' : (Fin (twistData p (0 : Fin 1) Ψ rfl ![α]).length → ℕ) × (OtherWord p Ψ α lt × W),
      twistEnergy rfl Ψ ρ (isFlowShape_one α) (B kb') = (((flowBlockWeight ![α] ρ kb'.2.2.1.2 +
        ((kb'.2.1.1 ++ kb'.2.2.1.1).map fun y => flowLineDeg (0 : Fin 1) ![α] ρ (.inl y.1) y.2).sum +
          ∑ i, (((kb'.1 + 1) i : ℕ) : ℤ) * ((twistData p (0 : Fin 1) Ψ rfl ![α]).get i).P : ℤ) : K)) • B kb' :=
    fun kb' => by rw [hB]; exact twistEnergy_towerDiv_wordClosed Ψ α ρ _ _ _
  have hC : ∀ kb' : (Fin (twistData p (0 : Fin 1) Ψ rfl ![α]).length → ℕ) × (OtherWord p Ψ α lt × W),
      twistCharge (q := (0 : Fin 1)) (g := ![α]) rfl Ψ ρ (B kb') =
        (((letterCharge K (0 : Fin 1) ρ (.inr kb'.2.2.1.2) +
          ((kb'.2.1.1 ++ kb'.2.2.1.1).map fun y => letterCharge K (0 : Fin 1) ρ (.inl y.1)).sum +
            (![α] (0 : Fin 1) : ℤ) * ∑ a, parSign (p a) - ∑ i, (((kb'.1 + 1) i : ℕ) : ℤ) : ℤ) : K)) • B kb' :=
    fun kb' => by rw [hB]; exact twistCharge_towerDiv_wordClosed Ψ α ρ _ _ _
  have e1 := Int.cast_injective (eq_of_repr_ne_zero B hE hd hkb)
  have e2 := Int.cast_injective (eq_of_repr_ne_zero B hC hc hkb)
  rw [hk0, zero_add] at e1 e2
  have hA := sum_neg_mode_eq Ψ α (kb.2.1.1 ++ kb.2.2.1.1) kb.2.2.1.2 e1 e2 hdc (hwt _)
  -- the letters of the odd word occur in the word, and the other letters have negative modes
  have hsub : (oneOdd p α).Subperm (kb.2.1.1 ++ kb.2.2.1.1) :=
    (nodup_oddRootWord rfl α).subperm fun y hy =>
      List.mem_append_left _ (mem_word_of_repr_ne_zero B hB hroot horder kb hkb y hy)
  obtain ⟨l₁, hl₁, hl₁s⟩ := hsub
  obtain ⟨rest, hrest⟩ := hl₁s.exists_perm_append
  have hneg : ∀ y ∈ kb.2.1.1 ++ kb.2.2.1.1, y.2 < 0 := fun y hy => by
    rcases List.mem_append.mp hy with hy | hy
    · exact (kb.2.1.2.1 y hy).1.1
    · exact (hW _ kb.2.2.2 y hy).1
  have hrest0 : rest = [] := by
    by_contra hne
    have h1 : ((kb.2.1.1 ++ kb.2.2.1.1).map fun y => -y.2).sum =
        ((l₁.map fun y => -y.2).sum + (rest.map fun y => -y.2).sum) := by
      rw [(hrest.map fun y => -y.2).sum_eq, List.map_append, List.sum_append]
    rw [(hl₁.map fun y => -y.2).sum_eq, hA] at h1
    have h2 : 0 < (rest.map fun y => -y.2).sum := List.sum_pos _ (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have := hneg y (hrest.symm.subset (List.mem_append_right _ hy))
      omega) (by simpa using hne)
    omega
  rw [hrest0, List.append_nil] at hrest
  have hperm : (kb.2.1.1 ++ kb.2.2.1.1).Perm (oneOdd p α) := hrest.trans hl₁
  -- the words outside of `𝔟` are empty, and the word in `𝔟` is the odd word
  have hw0 : kb.2.2.1.1 = [] := List.eq_nil_iff_forall_not_mem.mpr fun y hy =>
    (hW _ kb.2.2.2 y hy).2 (mem_borelLetters_of_mem_oddRootWord rfl
      (hperm.subset (List.mem_append_right _ hy)))
  refine ⟨?_, hw0⟩
  rw [hw0, List.append_nil] at hperm
  refine List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => ?_) kb.2.1.2.2 (hpw.imp Or.inl) hperm
  rcases h1 with h1 | ⟨h1, -⟩
  · rcases h2 with h2 | ⟨h2, -⟩
    · exact absurd (_root_.trans h1 h2) (irrefl _)
    · exact h2.symm
  · exact h1

omit hroot horder [Finite J] [IsStrictTotalOrder (Neg I (0 : Fin 1) × ℤ) lt] in
/-- **A vector whose support consists of the words `Θ m_j` is a vector `e^{-1} [Θ t]`.** -/
theorem exists_eq_lowestTwistLin (h : ∀ kb, B.repr z kb ≠ 0 → kb.1 = 0 ∧ kb.2.1.1 = oneOdd p α ∧ kb.2.2.1.1 = []) :
    ∃ t : J →₀ K, z = lowestTwistLin Ψ α ρ t := by
  have hBkb : ∀ kb, B.repr z kb ≠ 0 → B kb = lowestTwistLin Ψ α ρ (Finsupp.single kb.2.2.1.2 1) := fun kb hkb' => by
    obtain ⟨h1, h2, h3⟩ := h kb hkb'
    rw [hB, h1, h2, h3, zero_add, List.append_nil]
    change twistVector rfl Ψ ρ 1 _ = twistVector rfl Ψ ρ 1 _
    congr 1
    refine Subtype.ext ?_
    change negWordOp (0 : Fin 1) Ψ ρ (oneOdd p α) _ = negWordOp (0 : Fin 1) Ψ ρ (oneOdd p α) _
    rw [letterMap_single]
  refine ⟨(B.repr z).sum fun kb r => r • Finsupp.single kb.2.2.1.2 1, ?_⟩
  have h1 : z = (B.repr z).sum fun kb r => r • B kb := by
    conv_lhs => rw [← B.linearCombination_repr z]
    rfl
  have h2 : ((B.repr z).sum fun kb r => r • B kb) =
      (B.repr z).sum fun kb r => r • lowestTwistLin Ψ α ρ (Finsupp.single kb.2.2.1.2 1) :=
    Finsupp.sum_congr fun kb hkb => by rw [hBkb kb (Finsupp.mem_support_iff.mp hkb)]
  refine h1.trans (h2.trans ?_)
  rw [map_finsuppSum]
  exact Finsupp.sum_congr fun kb _ => (map_smul _ _ _).symm

end Support



end W1Infinity.BRST.Hook
