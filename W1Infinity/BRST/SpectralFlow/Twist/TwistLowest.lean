module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistLowestLetters

/-!
# The modes of the currents on the lowest vector of the modules with the twist, and its line weight

Let `q = 0`, `g` a flow with `IsFlowShape q g`, `α = g q`, and `ρ` of contravariant type `l` with a finite basis. For a
top vector `t` of `ρ` (`IsTwistTop`) the lowest vector `w₀[t]` of `T(A)` is `lowestTwist` (`TwistLowestVector`).

* `exists_lowestTwist_mem_twistLine`: **the lowest vector for the diagonal labels**: for irrational `Ψ` the vectors
  `w₀[f(±e_j)]`, where `f` is the map of `exists_twistTopMap_weight`, are the components of a nonzero element of the
  line space with the twist, of the line weight `w_Λ + c₀'`, so of the conformal weight `h_Λ` of the legs. The sign `±`
  is the sign of the basis vector `e_j` for the parity of the odd word.
* `act_pos_reductionCurr_lowestTwist`, `act_zero_reductionCurr_lowestTwist_of_ne`,
  `act_zero_reductionCurr_lowestTwist_diag`: **the positive modes of the currents `E_ab` of `𝔤𝔩(M|L)` annihilate
  `w₀[t]`, and the zero modes act as on `t`**, up to the sign of the passage of `E_ab` through the odd word.
* `twistEnergy_lowestTwist`: **the line weight**: `E_T w₀[t] = (μ + c₀') w₀[t]` if the basis vectors in the support of
  `t` have the block weight `μ`. For the diagonal labels the values of the map of `exists_twistTopMap_weight` have the
  block weight `w_Λ` of the legs (`flowLegsWeight_innerPart` of `TwistLowestLetters`).

*Proof.* The modes: the double commutators `[e_i, [e_j, E_ab₍ₖ₎]]` vanish, so the Ore formula along the tower has only
terms of the first order (`ModeLocalization.twistTower_act_towerDiv_of_adOp`). Thus `E_ab₍ₖ₎ w₀[t]` is the class of
`E_ab₍ₖ₎ x`, divided by `e^{(1,…,1)}`, minus the classes of `Ê_{a,r₀}(k - m) x` divided by `e^{(1,…,1) + δ_j}` for the
data `j = (b, m)` (`act_reductionCurr_lowestTwist`); here `x` is the closed vector. On the word,
`[Ê_ab(k), Ê_{c,r₀}(m)] = δ_bc Ê_{a,r₀}(k + m)` (`op_innerNeg_negWordOp_sub_mem`). The letter `Ê_{a,r₀}(k + m)` of such
a term annihilates the word on `t` for `k + m ≥ 0`; for odd `a` it is another letter of the odd word, and the odd
letters square to zero; for even `a` it is a letter of the twist, and its class has the exponent zero after the division
(`innerRest_le_twistNull`, `towerDiv_act_reductionRoot_lowestClosed`). For `a = b` and `k = 0` the letters `Ê_{a,r₀}` of
the word add `α` for odd `a`, the flow adds `(-1)^{|a|} α`, and the denominators `e_{a,m}` add `-α` for even `a`: the
sum is zero.

The line weight: the odd word has the line weight `-L α(α - 1)/2` (`sum_flowLineDeg_oddRootWord`), the division by the
operators `e_j = Ê_{u,r₀}₍α - m₎` adds `∑_j (α - m) = M α(α - 1)/2` (`sum_twistData_P`), and the weights `-l_{n-1-c}`
of `t` give `w_Λ`.
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST

open VertexAlgebraTools VertexSuperAlgebra LinearOPE Hook

/-! ### The modes of the currents on the lowest vector, and its line weight -/

namespace Hook

section

variable {K : Type u} [Field K] [Algebra ℚ K] {I J : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {q : Fin n} (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J)

section Reduction

variable {g : Fin n → ℕ} (hq : (q : ℕ) = 0)

/-- **The products of `Ê_{u,r₀}` with the currents of `𝔤𝔩(M|L)`** in the reduction, for an even index `u`:
`Ê_{u,r₀}₍₀₎ E_ab = -δ_bu Ê_{a,r₀}`, and the higher products vanish. -/
theorem prod_reductionRoot_reductionCurr {u : I} (hu : p u = Parity.even) (a b : I) (j : ℕ) :
    prod (𝕜 := K) (j : ℤ) (reductionRoot p q Ψ hq u) (reductionCurr p q Ψ (a, b)) =
      if j = 0 ∧ b = u then -reductionRoot p q Ψ hq a else 0 := by
  have hx : deg q ((.inr u : Row n I), (.inl q : Row n I)) ≤ 0 := (sub_self _).le
  have hy : deg q ((.inr a : Row n I), (.inr b : Row n I)) ≤ 0 := (sub_self _).le
  rw [reductionRoot, reductionCurr, ← VertexAlgHom.map_prod]
  rcases j with _ | _ | j
  · by_cases hb : b = u
    · rw [ite_eq_left ⟨rfl, hb⟩, reductionRoot, ← map_neg]
      congr 1
      apply Subtype.ext
      change prod (𝕜 := K) 0 (neg p q Ψ (.inr u) (.inl q)) (neg p q Ψ (.inr a) (.inr b)) =
        -neg p q Ψ (.inr a) (.inl q)
      rw [neg_zero p q Ψ hx hy, ite_eq_right (show ¬ ((Sum.inl q : Row n I) = Sum.inr a) from Sum.inl_ne_inr),
        zero_sub, ite_eq_left (congrArg Sum.inr hb)]
      change -(Parity.koszulSign K (p u + Parity.even) _ • _) = _
      rw [hu, Parity.even_add, Parity.koszulSign_even_left, one_smul]
    · rw [ite_eq_right (fun h => hb h.2), ← map_zero (hookClass p q Ψ)]
      congr 1
      apply Subtype.ext
      change prod (𝕜 := K) 0 (neg p q Ψ (.inr u) (.inl q)) (neg p q Ψ (.inr a) (.inr b)) = 0
      rw [neg_zero p q Ψ hx hy, ite_eq_right (show ¬ ((Sum.inl q : Row n I) = Sum.inr a) from Sum.inl_ne_inr),
        ite_eq_right (fun h => hb (Sum.inr.inj h)), smul_zero, sub_zero]
  · rw [ite_eq_right (fun h => Nat.succ_ne_zero 0 h.1), ← map_zero (hookClass p q Ψ)]
    congr 1
    apply Subtype.ext
    change prod (𝕜 := K) 1 (neg p q Ψ (.inr u) (.inl q)) (neg p q Ψ (.inr a) (.inr b)) = 0
    rw [neg_one p q Ψ hx hy]
    simp [columnForm, strForm, strace]
  · rw [ite_eq_right (fun h => Nat.succ_ne_zero _ h.1), ← map_zero (hookClass p q Ψ)]
    congr 1
    apply Subtype.ext
    exact neg_ge_two p q Ψ hx hy (by omega)

/-- **The operators of the twist data commute** on the reduction with the flow. -/
theorem commute_towerE_twistData (i j : Fin (twistData p q Ψ hq g).length) :
    Commute (ModeLocalization.towerE (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) i)
      (ModeLocalization.towerE (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) j) := by
  rw [towerE_twistData, towerE_twistData]
  exact commute_act_reductionRoot p Ψ hq (flowModule q g Ψ ρ 0) (twistPair hq Ψ i).1.2 _ _

/-- **The commutator of an operator of the twist with a mode of a current of `𝔤𝔩(M|L)`**:
`[Ê_{u,r₀}₍P₎, E_ab₍ₖ₎] = -δ_{b u} Ê_{a,r₀}₍P + k₎` for an even index `u`. -/
theorem adOp_act_reductionRoot_reductionCurr {u : I} (hu : p u = Parity.even) (P : ℤ) (a b : I) (k : ℤ) :
    ModeLocalization.adOp ((flowModule q g Ψ ρ 0).act P (reductionRoot p q Ψ hq u))
      ((flowModule q g Ψ ρ 0).act k (reductionCurr p q Ψ (a, b))) =
      if b = u then -(flowModule q g Ψ ρ 0).act (P + k) (reductionRoot p q Ψ hq a) else 0 := by
  refine LinearMap.ext fun v => ?_
  rw [ModeLocalization.adOp_act_apply (flowModule q g Ψ ρ 0) (proj_reductionRoot p Ψ hq hu),
    finiteSum_eq_single 0 fun i hi => by
      rw [prod_reductionRoot_reductionCurr Ψ hq hu, ite_eq_right fun h => hi h.1, map_zero,
        LinearMap.zero_apply, smul_zero],
    prod_reductionRoot_reductionCurr Ψ hq hu, genChoose_zero_right, one_smul, Nat.cast_zero, sub_zero]
  by_cases hb : b = u
  · rw [ite_eq_left ⟨rfl, hb⟩, ite_eq_left hb, map_neg, LinearMap.neg_apply]
  · rw [ite_eq_right fun h => hb h.2, ite_eq_right hb, map_zero, LinearMap.zero_apply]

/-- The double commutators of the modes of the classes `Ê_{u,r₀}`, `u` even, with the modes of the currents vanish,
since the modes of the classes `Ê_{u,r₀}` commute. -/
theorem adOp_adOp_act_reductionCurr {u u' : I} (hu : p u = Parity.even) (hu' : p u' = Parity.even) (P P' : ℤ)
    (a b : I) (k : ℤ) :
    ModeLocalization.adOp ((flowModule q g Ψ ρ 0).act P' (reductionRoot p q Ψ hq u'))
      (ModeLocalization.adOp ((flowModule q g Ψ ρ 0).act P (reductionRoot p q Ψ hq u))
        ((flowModule q g Ψ ρ 0).act k (reductionCurr p q Ψ (a, b)))) = 0 := by
  rw [adOp_act_reductionRoot_reductionCurr Ψ ρ hq hu]
  split_ifs
  · rw [map_neg, ModeLocalization.adOp_apply, (commute_act_reductionRoot p Ψ hq (flowModule q g Ψ ρ 0) hu' _ _).eq,
      sub_self, _root_.neg_zero]
  · exact map_zero _

/-- The class `Ê_{a,r₀}` acts on the closed vectors by the unflowed mode: its flowed mode `m` is the mode `m - g q`. -/
theorem coe_closedFlowModule_act_rootCurr (a : I) (m : ℤ) (x : closedFlow q g Ψ ρ) :
    ((closedFlowModule q g Ψ ρ).act m ⟨rootCurr p q Ψ a, rootCurr_mem p q Ψ hq a⟩ x : NegExt q Ψ ρ) =
      Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (rootNeg q a)) (m - g q) x.1 := by
  have hd : deg q ((.inr a : Row n I), (.inl q : Row n I)) ≤ 0 := (sub_self _).le
  rw [coe_closedFlowModule_act]
  change (flowAct q g Ψ ρ).act _ (neg p q Ψ (.inr a) (.inl q)) x.1 = _
  rw [flowAct_neg q g Ψ ρ hd, negIncl_neg q Ψ ρ hd, Voa.prod_gen]
  have hrs : (Sum.inr a : Row n I) ≠ Sum.inl q := Sum.inr_ne_inl
  simp only [hrs, ite_false, ite_self, add_zero]
  congr 2
  simp only [rowFlow, Sum.elim_inr, Sum.elim_inl]
  ring

/-- The currents of `𝔤𝔩(M|L)` act on the closed vectors by their modes and the constant of the flow. -/
theorem coe_closedFlowModule_act_innerCurr (a b : I) (k : ℤ) (x : closedFlow q g Ψ ρ) :
    ((closedFlowModule q g Ψ ρ).act k ⟨innerCurr p q Ψ (a, b), innerCurr_mem p q Ψ (a, b)⟩ x : NegExt q Ψ ρ) =
      Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (innerNeg q a b)) k x.1 +
        if k = 0 ∧ a = b then ((g q : K) * sgn K (p a)) • x.1 else 0 := by
  rw [coe_closedFlowModule_act, flowAct_innerCurr, hookExtCurrents_prod]
  rfl

variable (g) in
/-- **The closed vectors whose class vanishes in `T(A)`** after the division by all operators of the twist. -/
def twistNull : Submodule K (NegExt q Ψ ρ) where
  carrier := {r | ∃ h : r ∈ closedFlow q g Ψ ρ,
    ModeLocalization.towerDiv (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) 1 (closedFlowClass q g Ψ ρ ⟨r, h⟩) = 0}
  add_mem' := by
    rintro x y ⟨hx, h1⟩ ⟨hy, h2⟩
    refine ⟨add_mem hx hy, ?_⟩
    have e : closedFlowClass q g Ψ ρ ⟨x + y, add_mem hx hy⟩ =
        closedFlowClass q g Ψ ρ ⟨x, hx⟩ + closedFlowClass q g Ψ ρ ⟨y, hy⟩ :=
      (closedFlowClass q g Ψ ρ).map_add ⟨x, hx⟩ ⟨y, hy⟩
    calc ModeLocalization.towerDiv (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) 1
          (closedFlowClass q g Ψ ρ ⟨x + y, add_mem hx hy⟩) =
        ModeLocalization.towerDiv (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) 1
          (closedFlowClass q g Ψ ρ ⟨x, hx⟩ + closedFlowClass q g Ψ ρ ⟨y, hy⟩) := congrArg _ e
      _ = ModeLocalization.towerDiv (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) 1 (closedFlowClass q g Ψ ρ ⟨x, hx⟩) +
          ModeLocalization.towerDiv (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) 1 (closedFlowClass q g Ψ ρ ⟨y, hy⟩) :=
        ModeLocalization.towerDiv_add _ _ _ _ _
      _ = 0 := by rw [h1, h2, add_zero]
  zero_mem' := ⟨zero_mem _, by
    rw [show (⟨0, zero_mem _⟩ : closedFlow q g Ψ ρ) = 0 from rfl, map_zero]
    exact (ModeLocalization.towerDivLin _ _ 1).map_zero⟩
  smul_mem' := by
    rintro c x ⟨hx, h1⟩
    refine ⟨Submodule.smul_mem _ c hx, ?_⟩
    have e : closedFlowClass q g Ψ ρ ⟨c • x, Submodule.smul_mem _ c hx⟩ = c • closedFlowClass q g Ψ ρ ⟨x, hx⟩ :=
      (closedFlowClass q g Ψ ρ).map_smul c ⟨x, hx⟩
    calc ModeLocalization.towerDiv (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) 1
          (closedFlowClass q g Ψ ρ ⟨c • x, Submodule.smul_mem _ c hx⟩) =
        ModeLocalization.towerDiv (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) 1
          (c • closedFlowClass q g Ψ ρ ⟨x, hx⟩) := congrArg _ e
      _ = c • ModeLocalization.towerDiv (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) 1
          (closedFlowClass q g Ψ ρ ⟨x, hx⟩) := ModeLocalization.towerDiv_smul _ _ _ _ _
      _ = 0 := by rw [h1, smul_zero]

/-- **The letters of the twist map the closed vectors into `twistNull`**: `e_j [w]` has the exponent zero at `j`
after the division by all operators of the twist. -/
theorem op_twistLetter_mem_twistNull (j : Fin (twistData p q Ψ hq g).length) {w : NegExt q Ψ ρ}
    (hw : w ∈ closedFlow q g Ψ ρ) :
    Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (twistLetter hq Ψ j).1) (twistLetter hq Ψ j).2 w ∈
      twistNull Ψ ρ g hq := by
  refine ⟨op_mem_closedFlow hq Ψ ρ (twistLetter_mem hq Ψ j) hw, ?_⟩
  rw [← towerE_closedFlowClass hq Ψ ρ j ⟨w, hw⟩]
  exact ModeLocalization.towerDiv_towerE _ _ (commute_towerE_twistData Ψ ρ hq) 1 _ j rfl

omit [Algebra ℚ K] [DecidableEq I] in
/-- **The letters of the word `∏_{c odd} ∏_{d ≤ α} Ê_{c,r₀}(-d)`**: the letters `Ê_{c,r₀}(m)` with `c` odd and
`-α ≤ m ≤ -1`. -/
theorem mem_oddRootWord {α : ℕ} {y : Neg I q × ℤ} : y ∈ oddRootWord hq p α ↔
    ∃ c, p c = Parity.odd ∧ y.1 = rootNeg q c ∧ -(α : ℤ) ≤ y.2 ∧ y.2 ≤ -1 := by
  constructor
  · intro hy
    obtain ⟨a, -, ha⟩ := List.mem_flatMap.mp hy
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
    have := List.mem_range.mp hd
    exact ⟨a.1, a.2, rfl, by push_cast; omega, by push_cast; omega⟩
  · rintro ⟨c, hc, h1, h2, h3⟩
    refine List.mem_flatMap.mpr ⟨⟨c, hc⟩, Finset.mem_toList.mpr (Finset.mem_univ _),
      List.mem_map.mpr ⟨(-y.2 - 1).toNat, List.mem_range.mpr (by omega), ?_⟩⟩
    obtain ⟨y1, y2⟩ := y
    simp only at h1 h2 h3
    subst h1
    refine Prod.ext rfl ?_
    simp only
    omega

/-- **The terms of the commutator of `Ê_ab(k)`, `k ≥ 0`, with the odd word on a top vector vanish in `T(A)`**, unless
`a = b` and `k = 0`: a term `Ê_{a,r₀}(k + m) · (the word without Ê_{b,r₀}(m)) · t` vanishes for `k + m ≥ 0`, it vanishes
for odd `a` because the odd letter `Ê_{a,r₀}(k + m)` is another letter of the word, and for even `a` the letter is a
letter of the twist. -/
theorem innerRest_le_twistNull (hg : IsFlowShape q g) {t : J →₀ K} (ht : IsTwistTop ρ t) {a b : I} {k : ℤ}
    (hk : 0 ≤ k) (hab : a ≠ b ∨ k ≠ 0) :
    innerRest Ψ ρ a b k (oddRootWord hq p (g q)) (letterMap (negRep q Ψ ρ) t) ≤ twistNull Ψ ρ g hq := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, hi, hb, rfl⟩
  obtain ⟨c, hc, h1, h2, h3⟩ := (mem_oddRootWord hq).mp (List.getElem_mem hi)
  have hcb : c = b := by
    rw [h1] at hb
    exact Sum.inr.inj (congrArg (fun z : Neg I q => z.1.1) hb)
  have hsub : ∀ y ∈ (oddRootWord hq p (g q)).eraseIdx i, y ∈ oddRootWord hq p (g q) := fun y hy =>
    (List.eraseIdx_sublist _ _).subset hy
  have hL : ∀ y ∈ (oddRootWord hq p (g q)).eraseIdx i, ∃ c', y.1 = rootNeg q c' := fun y hy => by
    obtain ⟨c', -, h, -⟩ := (mem_oddRootWord hq).mp (hsub y hy)
    exact ⟨c', h⟩
  by_cases h0 : 0 ≤ k + (oddRootWord hq p (g q))[i].2
  · rw [op_rootNeg_negWordOp_letterMap Ψ ρ ht a h0 _ hL]
    exact zero_mem _
  · have h0' := not_le.mp h0
    rcases hpa : p a with _ | _
    · -- for even `a` the letter is a letter of the twist
      obtain ⟨j', hj'⟩ := exists_twistLetter_eq hq Ψ (g := g) hpa
        (m := (-(k + (oddRootWord hq p (g q))[i].2)).toNat) (by omega) (by omega)
      have e : twistLetter hq Ψ j' = (rootNeg q a, k + (oddRootWord hq p (g q))[i].2) := by
        rw [hj']
        refine Prod.ext rfl ?_
        simp only
        omega
      have hw := negWordOp_mem_closedFlow q Ψ ρ hq (fun y hy => mem_borelLetters_of_mem_oddRootWord hq (hsub y hy))
        (letterMap_mem_closedFlow hq Ψ ρ hg ht)
      have h5 := op_twistLetter_mem_twistNull Ψ ρ hq j' hw
      rw [e] at h5
      exact h5
    · -- for odd `a` the letter is another letter of the word
      have hmem : (rootNeg q a, k + (oddRootWord hq p (g q))[i].2) ∈ (oddRootWord hq p (g q)).eraseIdx i := by
        obtain ⟨i', hi', e⟩ := List.mem_iff_getElem.mp
          ((mem_oddRootWord hq).mpr ⟨a, hpa, rfl, by simp only; omega, by simp only; omega⟩ :
            (rootNeg q a, k + (oddRootWord hq p (g q))[i].2) ∈ oddRootWord hq p (g q))
        refine List.mem_eraseIdx_iff_getElem.mpr ⟨i', hi', fun hii => ?_, e⟩
        subst hii
        have e1 := congrArg Prod.fst e
        have e2 := congrArg Prod.snd e
        rw [h1] at e1
        have hac : c = a := Sum.inr.inj (congrArg (fun z : Neg I q => z.1.1) e1)
        simp only at e2
        rcases hab with hab | hab
        · exact hab (hac.symm.trans hcb)
        · omega
      rw [op_rootNeg_negWordOp_eq_zero Ψ ρ hpa _ hL hmem]
      exact zero_mem _

/-- **The terms of the Ore formula for the lowest vector vanish for `k ≥ 0`**, except for `k = 0` and the index of the
datum: for the pair `(u, m)` of the datum `j`, the class of `Ê_{a,r₀}(k - m) · ∏ Ê_{c,r₀}(-d) · t` divided by
`e^{(1,…,1) + δ_j}` vanishes, unless `k = 0` and `a = u`. -/
theorem towerDiv_act_reductionRoot_lowestClosed (hg : IsFlowShape q g) {t : J →₀ K} (ht : IsTwistTop ρ t)
    (j : Fin (twistData p q Ψ hq g).length) (a : I) {k : ℤ} (hk : 0 ≤ k)
    (hne : ¬ (k = 0 ∧ a = (twistPair hq Ψ j).1.1)) :
    ModeLocalization.towerDiv (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) (1 + Pi.single j 1)
      ((flowModule q g Ψ ρ 0).act ((g q : ℤ) - (twistPair hq Ψ j).2 + k) (reductionRoot p q Ψ hq a)
        (closedFlowClass q g Ψ ρ ⟨lowestClosed hq Ψ ρ (g q) t, lowestClosed_mem hq Ψ ρ hg ht⟩)) = 0 := by
  have hm := twistPair_bounds hq Ψ j
  have hL : ∀ y ∈ oddRootWord hq p (g q), ∃ c', y.1 = rootNeg q c' := fun y hy => by
    obtain ⟨c', -, h, -⟩ := (mem_oddRootWord hq).mp hy
    exact ⟨c', h⟩
  set z := (closedFlowModule q g Ψ ρ).act ((g q : ℤ) - (twistPair hq Ψ j).2 + k)
    ⟨rootCurr p q Ψ a, rootCurr_mem p q Ψ hq a⟩ ⟨lowestClosed hq Ψ ρ (g q) t, lowestClosed_mem hq Ψ ρ hg ht⟩ with hz
  have e0 := (closedFlowClass_act q g Ψ ρ ((g q : ℤ) - (twistPair hq Ψ j).2 + k)
    ⟨rootCurr p q Ψ a, rootCurr_mem p q Ψ hq a⟩ ⟨lowestClosed hq Ψ ρ (g q) t, lowestClosed_mem hq Ψ ρ hg ht⟩).symm
  rw [← hz] at e0
  refine (congrArg (ModeLocalization.towerDiv (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) (1 + Pi.single j 1))
    e0).trans ?_
  have hz' : (z : NegExt q Ψ ρ) = Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (rootNeg q a))
      (k - (twistPair hq Ψ j).2) (lowestClosed hq Ψ ρ (g q) t) := by
    rw [hz, coe_closedFlowModule_act_rootCurr Ψ ρ hq,
      show (g q : ℤ) - (twistPair hq Ψ j).2 + k - g q = k - (twistPair hq Ψ j).2 by ring]
  -- the class of the zero vector
  have hzero : z = 0 → ModeLocalization.towerDiv (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) (1 + Pi.single j 1)
      (closedFlowClass q g Ψ ρ z) = 0 := fun h => by
    rw [h, map_zero]
    exact (ModeLocalization.towerDivLin _ _ _).map_zero
  by_cases h0 : 0 ≤ k - (twistPair hq Ψ j).2
  · exact hzero (Subtype.ext (hz'.trans (op_rootNeg_negWordOp_letterMap Ψ ρ ht a h0 _ hL)))
  · have h0' := not_le.mp h0
    rcases hpa : p a with _ | _
    · -- for even `a` the letter is a letter of the twist, of another datum
      obtain ⟨j', hj'⟩ := exists_twistLetter_eq hq Ψ (g := g) hpa (m := ((twistPair hq Ψ j).2 - k).toNat)
        (by omega) (by omega)
      have e : twistLetter hq Ψ j' = (rootNeg q a, k - (twistPair hq Ψ j).2) := by
        rw [hj']
        refine Prod.ext rfl ?_
        simp only
        omega
      have hjj : j' ≠ j := fun h => by
        subst h
        have e1 := congrArg (fun y : Neg I q × ℤ => y.1.1.1) e
        have e2 := congrArg Prod.snd e
        simp only [twistLetter, rootNeg] at e1 e2
        exact hne ⟨by omega, (Sum.inr.inj e1).symm⟩
      have h3 : z = ⟨Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (twistLetter hq Ψ j').1)
          (twistLetter hq Ψ j').2 (lowestClosed hq Ψ ρ (g q) t),
          op_mem_closedFlow hq Ψ ρ (twistLetter_mem hq Ψ j') (lowestClosed_mem hq Ψ ρ hg ht)⟩ :=
        Subtype.ext (hz'.trans (congrArg (fun y : Neg I q × ℤ => Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ))
          (.inl y.1) y.2 (lowestClosed hq Ψ ρ (g q) t)) e.symm))
      have h4 := (congrArg (closedFlowClass q g Ψ ρ) h3).trans (towerE_closedFlowClass hq Ψ ρ j'
        ⟨lowestClosed hq Ψ ρ (g q) t, lowestClosed_mem hq Ψ ρ hg ht⟩).symm
      refine (congrArg (ModeLocalization.towerDiv (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) (1 + Pi.single j 1))
        h4).trans
        (ModeLocalization.towerDiv_towerE _ _ (commute_towerE_twistData Ψ ρ hq) _ _ j' ?_)
      rw [Pi.add_apply, Pi.one_apply, Pi.single_eq_of_ne hjj, add_zero]
    · -- for odd `a` the letter is a letter of the word
      refine hzero (Subtype.ext (hz'.trans (op_rootNeg_negWordOp_eq_zero Ψ ρ hpa _ hL ?_ _)))
      exact (mem_oddRootWord hq).mpr ⟨a, hpa, rfl, by simp only; omega, by simp only; omega⟩

/-- **The term of the Ore formula for `k = 0` and the index of the datum**: `e_j` cancels one denominator `e_j`. -/
theorem towerDiv_act_reductionRoot_self (j : Fin (twistData p q Ψ hq g).length)
    (X : flowCohomology q g Ψ ρ 0) :
    ModeLocalization.towerDiv (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) (1 + Pi.single j 1)
      ((flowModule q g Ψ ρ 0).act ((g q : ℤ) - (twistPair hq Ψ j).2 + 0)
        (reductionRoot p q Ψ hq (twistPair hq Ψ j).1.1) X) =
      ModeLocalization.towerDiv (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) 1 X := by
  have h := ModeLocalization.towerDiv_add_single_towerE _ _ (commute_towerE_twistData Ψ ρ hq) 1 j X
  rw [towerE_twistData] at h
  rw [add_zero]
  exact h

omit [Algebra ℚ K] in
/-- **The number of the letters `Ê_{a,r₀}` of the odd word** is `α` for odd `a` and zero for even `a`. -/
theorem countP_oddRootWord (α : ℕ) (a : I) :
    (oddRootWord hq p α).countP (fun y => y.1 = rootNeg q a) = if p a = Parity.odd then α else 0 := by
  rw [oddRootWord, List.countP_flatMap, Finset.sum_map_toList]
  have h1 : ∀ a' : {a' : I // p a' = Parity.odd}, List.countP (fun y : Neg I q × ℤ => decide (y.1 = rootNeg q a))
      ((List.range α).map fun d => ((⟨((.inr a'.1 : Row n I), (.inl q : Row n I)), deg_root q hq a'.1⟩ : Neg I q),
        -((d + 1 : ℕ) : ℤ))) = if a'.1 = a then α else 0 := by
    intro a'
    rw [List.countP_map]
    split_ifs with h
    · rw [List.countP_eq_length.mpr fun d _ => ?_, List.length_range]
      simp [rootNeg, h]
    · refine List.countP_eq_zero.mpr fun d _ => ?_
      simp only [Function.comp_apply, decide_eq_true_eq]
      exact fun e => h (Sum.inr.inj (congrArg (fun z : Neg I q => z.1.1) e))
  simp only [Function.comp_def, h1]
  split_ifs with hpa
  · rw [Finset.sum_congr rfl fun a' _ => if_congr (show a'.1 = a ↔ a' = ⟨a, hpa⟩ from
      ⟨fun h => Subtype.ext h, fun h => by rw [h]⟩) rfl rfl,
      Finset.sum_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ _)]
  · exact Finset.sum_eq_zero fun a' _ => ite_eq_right fun (h : a'.1 = a) => hpa (h ▸ a'.2)

/-- **The number of the twist data `(u, m)` with `u = a`** is `α` for even `a` and zero for odd `a`. -/
theorem card_twistPair_eq (a : I) :
    (Finset.univ.filter fun j : Fin (twistData p q Ψ hq g).length => a = (twistPair hq Ψ j).1.1).card =
      if p a = Parity.even then g q else 0 := by
  split_ifs with hpa
  · rw [show g q = (Finset.Icc 1 (g q)).card by rw [Nat.card_Icc, Nat.add_sub_cancel]]
    refine Finset.card_bij (fun j _ => (twistPair hq Ψ j).2) (fun j _ => Finset.mem_Icc.mpr (twistPair_bounds hq Ψ j))
      (fun j hj j' hj' h => twistLetter_injective hq Ψ ?_) fun m hm => ?_
    · have h1 := (Finset.mem_filter.mp hj).2
      have h2 := (Finset.mem_filter.mp hj').2
      simp only [twistLetter]
      rw [← h1, ← h2, h]
    · obtain ⟨j, hj⟩ := exists_twistLetter_eq hq Ψ (g := g) hpa (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2
      have e1 := congrArg (fun y : Neg I q × ℤ => y.1.1.1) hj
      have e2 := congrArg Prod.snd hj
      simp only [twistLetter] at e1 e2
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Sum.inr.inj e1).symm⟩, by omega⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ h
    exact hpa (h ▸ (twistPair hq Ψ j).1.2)

/-- **The modes of the currents of `𝔤𝔩(M|L)` on the lowest vector**, by the Ore formula along the tower: `E_ab₍ₖ₎ w₀[t]`
is the class of `E_ab₍ₖ₎[x]` divided by `e^{(1,…,1)}`, minus the classes of `Ê_{a,r₀}₍P_j + k₎[x]` divided by
`e^{(1,…,1) + δ_j}` for the data `e_j = Ê_{u,r₀}₍P_j₎` with `u = b`. Here `x = ∏ Ê_{c,r₀}(-d) · t`. -/
theorem act_reductionCurr_lowestTwist (hg : IsFlowShape q g) {t : J →₀ K} (ht : IsTwistTop ρ t)
    (a b : I) (k : ℤ) :
    (twistFlowModule q hq Ψ g ρ).mod.act k (reductionCurr p q Ψ (a, b)) (lowestTwist hq Ψ ρ hg ht) =
      ModeLocalization.towerDiv (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) 1 ((flowModule q g Ψ ρ 0).act k
        (reductionCurr p q Ψ (a, b))
          (closedFlowClass q g Ψ ρ ⟨lowestClosed hq Ψ ρ (g q) t, lowestClosed_mem hq Ψ ρ hg ht⟩)) +
      ∑ j, if b = (twistPair hq Ψ j).1.1 then
        -ModeLocalization.towerDiv (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) (1 + Pi.single j 1)
          ((flowModule q g Ψ ρ 0).act ((g q : ℤ) - (twistPair hq Ψ j).2 + k) (reductionRoot p q Ψ hq a)
            (closedFlowClass q g Ψ ρ ⟨lowestClosed hq Ψ ρ (g q) t, lowestClosed_mem hq Ψ ρ hg ht⟩)) else 0 := by
  have hA : ∀ j, ModeLocalization.adOp (ModeLocalization.towerE (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) j)
      ((flowBundled q g Ψ ρ).mod.act k (reductionCurr p q Ψ (a, b))) =
      if b = (twistPair hq Ψ j).1.1 then
        -(flowModule q g Ψ ρ 0).act ((g q : ℤ) - (twistPair hq Ψ j).2 + k) (reductionRoot p q Ψ hq a) else 0 :=
    fun j => by
      rw [towerE_twistData]
      exact adOp_act_reductionRoot_reductionCurr Ψ ρ hq (twistPair hq Ψ j).1.2 _ a b k
  have h := ModeLocalization.twistTower_act_towerDiv_of_adOp (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) k
    (reductionCurr p q Ψ (a, b)) (fun i j => by
      rw [towerE_twistData, towerE_twistData]
      exact adOp_adOp_act_reductionCurr Ψ ρ hq (twistPair hq Ψ j).1.2 (twistPair hq Ψ i).1.2 _ _ a b k) 1
    (closedFlowClass q g Ψ ρ ⟨lowestClosed hq Ψ ρ (g q) t, lowestClosed_mem hq Ψ ρ hg ht⟩)
  refine h.trans (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_))
  rw [Pi.one_apply, Nat.cast_one, one_smul]
  have h2 := LinearMap.congr_fun (hA j)
    (closedFlowClass q g Ψ ρ ⟨lowestClosed hq Ψ ρ (g q) t, lowestClosed_mem hq Ψ ρ hg ht⟩)
  refine (congrArg (ModeLocalization.towerDiv (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) (1 + Pi.single j 1))
    h2).trans ?_
  split_ifs with hb
  · have e : (-(flowModule q g Ψ ρ 0).act ((g q : ℤ) - (twistPair hq Ψ j).2 + k) (reductionRoot p q Ψ hq a))
        (closedFlowClass q g Ψ ρ ⟨lowestClosed hq Ψ ρ (g q) t, lowestClosed_mem hq Ψ ρ hg ht⟩) =
        -(flowModule q g Ψ ρ 0).act ((g q : ℤ) - (twistPair hq Ψ j).2 + k) (reductionRoot p q Ψ hq a)
          (closedFlowClass q g Ψ ρ ⟨lowestClosed hq Ψ ρ (g q) t, lowestClosed_mem hq Ψ ρ hg ht⟩) :=
      LinearMap.neg_apply _ _
    exact (congrArg (ModeLocalization.towerDiv (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) (1 + Pi.single j 1))
      e).trans
      ((ModeLocalization.towerDivLin _ _ _).map_neg _)
  · exact (ModeLocalization.towerDivLin _ _ _).map_zero

/-- **The positive modes of the currents of `𝔤𝔩(M|L)` annihilate the lowest vector.** -/
theorem act_pos_reductionCurr_lowestTwist [Finite J] (hg : IsFlowShape q g) {t : J →₀ K} (ht : IsTwistTop ρ t) (a b : I)
    {k : ℤ} (hk : 0 < k) :
    (twistFlowModule q hq Ψ g ρ).mod.act k (reductionCurr p q Ψ (a, b)) (lowestTwist hq Ψ ρ hg ht) = 0 := by
  have hL : ∀ y ∈ oddRootWord hq p (g q), ∃ c', y.1 = rootNeg q c' := fun y hy => by
    obtain ⟨c', -, h, -⟩ := (mem_oddRootWord hq).mp hy
    exact ⟨c', h⟩
  rw [act_reductionCurr_lowestTwist Ψ ρ hq hg ht a b k, Finset.sum_eq_zero fun j _ => by
    split_ifs
    · rw [towerDiv_act_reductionRoot_lowestClosed Ψ ρ hq hg ht j a hk.le fun h => hk.ne' h.1, _root_.neg_zero]
    · rfl, add_zero]
  set x : closedFlow q g Ψ ρ := ⟨lowestClosed hq Ψ ρ (g q) t, lowestClosed_mem hq Ψ ρ hg ht⟩ with hx
  have e0 := (closedFlowClass_act q g Ψ ρ k ⟨innerCurr p q Ψ (a, b), innerCurr_mem p q Ψ (a, b)⟩ x).symm
  have hz : ((closedFlowModule q g Ψ ρ).act k ⟨innerCurr p q Ψ (a, b), innerCurr_mem p q Ψ (a, b)⟩ x :
      NegExt q Ψ ρ) = Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (innerNeg q a b)) k
        (lowestClosed hq Ψ ρ (g q) t) := by
    rw [coe_closedFlowModule_act_innerCurr, ite_eq_right fun h => hk.ne' h.1, add_zero]
  have h1 := op_innerNeg_negWordOp_sub_mem Ψ ρ a b k (oddRootWord hq p (g q)) hL (letterMap (negRep q Ψ ρ) t)
  rw [op_letterMap_pos _ _ hk, map_zero, smul_zero, sub_zero] at h1
  obtain ⟨h3, h4⟩ := innerRest_le_twistNull Ψ ρ hq hg ht hk.le (Or.inr hk.ne') h1
  exact (congrArg (ModeLocalization.towerDiv (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) 1)
    (e0.trans (congrArg (closedFlowClass q g Ψ ρ) (Subtype.ext hz : _ = ⟨_, h3⟩)))).trans h4

/-- **The zero modes of the currents `E_ab`, `a ≠ b`, on the lowest vector**: `E_ab₍₀₎ w₀[t] = ± w₀[E_ab t]`, with the
sign of the passage of `E_ab` through the odd word. -/
theorem act_zero_reductionCurr_lowestTwist_of_ne [Finite J] (hg : IsFlowShape q g) {t t' : J →₀ K} (ht : IsTwistTop ρ t)
    (ht' : IsTwistTop ρ t') {a b : I} (hab : a ≠ b) (h : ρ.op (.inr a, .inr b) t = t') :
    (twistFlowModule q hq Ψ g ρ).mod.act 0 (reductionCurr p q Ψ (a, b)) (lowestTwist hq Ψ ρ hg ht) =
      Parity.koszulSign K (p a + p b) (wordPar p (oddRootWord hq p (g q))) • lowestTwist hq Ψ ρ hg ht' := by
  have hL : ∀ y ∈ oddRootWord hq p (g q), ∃ c', y.1 = rootNeg q c' := fun y hy => by
    obtain ⟨c', -, h, -⟩ := (mem_oddRootWord hq).mp hy
    exact ⟨c', h⟩
  rw [act_reductionCurr_lowestTwist Ψ ρ hq hg ht a b 0, Finset.sum_eq_zero fun j _ => by
    split_ifs with hb
    · rw [towerDiv_act_reductionRoot_lowestClosed Ψ ρ hq hg ht j a le_rfl fun h => hab (h.2.trans hb.symm),
        _root_.neg_zero]
    · rfl, add_zero]
  set x : closedFlow q g Ψ ρ := ⟨lowestClosed hq Ψ ρ (g q) t, lowestClosed_mem hq Ψ ρ hg ht⟩ with hx
  have e0 := (closedFlowClass_act q g Ψ ρ 0 ⟨innerCurr p q Ψ (a, b), innerCurr_mem p q Ψ (a, b)⟩ x).symm
  have h1 := op_innerNeg_negWordOp_sub_mem Ψ ρ a b 0 (oddRootWord hq p (g q)) hL (letterMap (negRep q Ψ ρ) t)
  have h5 : Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (innerNeg q a b)) 0 (letterMap (negRep q Ψ ρ) t) =
      letterMap (negRep q Ψ ρ) t' := by
    rw [op_letterMap_zero, ← h]
    rfl
  rw [h5] at h1
  obtain ⟨h3, h4⟩ := innerRest_le_twistNull Ψ ρ hq hg ht le_rfl (Or.inl hab) h1
  -- the class of `E_ab(0) x` is `ε [x'] + [r]`, with `[r]` vanishing in `T(A)`
  have hz : (closedFlowModule q g Ψ ρ).act 0 ⟨innerCurr p q Ψ (a, b), innerCurr_mem p q Ψ (a, b)⟩ x =
      Parity.koszulSign K (p a + p b) (wordPar p (oddRootWord hq p (g q))) •
        (⟨lowestClosed hq Ψ ρ (g q) t', lowestClosed_mem hq Ψ ρ hg ht'⟩ : closedFlow q g Ψ ρ) + ⟨_, h3⟩ := by
    refine Subtype.ext ?_
    rw [coe_closedFlowModule_act_innerCurr, ite_eq_right fun h => hab h.2, add_zero, Submodule.coe_add,
      Submodule.coe_smul]
    change Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (innerNeg q a b)) 0
      (negWordOp q Ψ ρ (oddRootWord hq p (g q)) (letterMap (negRep q Ψ ρ) t)) =
        Parity.koszulSign K (p a + p b) (wordPar p (oddRootWord hq p (g q))) •
          negWordOp q Ψ ρ (oddRootWord hq p (g q)) (letterMap (negRep q Ψ ρ) t') +
        (Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (innerNeg q a b)) 0
          (negWordOp q Ψ ρ (oddRootWord hq p (g q)) (letterMap (negRep q Ψ ρ) t)) -
            Parity.koszulSign K (p a + p b) (wordPar p (oddRootWord hq p (g q))) •
              negWordOp q Ψ ρ (oddRootWord hq p (g q)) (letterMap (negRep q Ψ ρ) t'))
    abel
  have e1 := e0.trans (congrArg (closedFlowClass q g Ψ ρ) hz)
  rw [map_add, map_smul] at e1
  refine (congrArg (ModeLocalization.towerDiv (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) 1) e1).trans ?_
  refine (ModeLocalization.towerDiv_add _ _ _ _ _).trans ?_
  rw [h4, add_zero]
  exact ModeLocalization.towerDiv_smul _ _ _ _ _

/-- **The zero modes of the currents `E_aa` on the lowest vector**: `E_aa₍₀₎ w₀[t] = w₀[E_aa t]`. The letters `Ê_{a,r₀}`
of the odd word add `α` for odd `a`, the flow adds `(-1)^{|a|} α`, and the denominators `e_{a,m}` subtract `α` for even
`a`. -/
theorem act_zero_reductionCurr_lowestTwist_diag [Finite J] (hg : IsFlowShape q g) {t t' : J →₀ K} (ht : IsTwistTop ρ t)
    (ht' : IsTwistTop ρ t') (a : I) (h : ρ.op (.inr a, .inr a) t = t') :
    (twistFlowModule q hq Ψ g ρ).mod.act 0 (reductionCurr p q Ψ (a, a)) (lowestTwist hq Ψ ρ hg ht) =
      lowestTwist hq Ψ ρ hg ht' := by
  have : CharZero K := algebraRat.charZero K
  have hL : ∀ y ∈ oddRootWord hq p (g q), ∃ c', y.1 = rootNeg q c' := fun y hy => by
    obtain ⟨c', -, h, -⟩ := (mem_oddRootWord hq).mp hy
    exact ⟨c', h⟩
  set x : closedFlow q g Ψ ρ := ⟨lowestClosed hq Ψ ρ (g q) t, lowestClosed_mem hq Ψ ρ hg ht⟩ with hx
  -- the terms of the Ore formula: `-w₀` for every datum `(a, m)`
  have hsum : (∑ j, if a = (twistPair hq Ψ j).1.1 then
      -ModeLocalization.towerDiv (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) (1 + Pi.single j 1)
        ((flowModule q g Ψ ρ 0).act ((g q : ℤ) - (twistPair hq Ψ j).2 + 0) (reductionRoot p q Ψ hq a)
          (closedFlowClass q g Ψ ρ x)) else 0) =
      -(((if p a = Parity.even then g q else 0 : ℕ) : K) •
        ModeLocalization.towerDiv (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) 1 (closedFlowClass q g Ψ ρ x)) := by
    have e : ∀ j, (if a = (twistPair hq Ψ j).1.1 then
        -ModeLocalization.towerDiv (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) (1 + Pi.single j 1)
          ((flowModule q g Ψ ρ 0).act ((g q : ℤ) - (twistPair hq Ψ j).2 + 0) (reductionRoot p q Ψ hq a)
            (closedFlowClass q g Ψ ρ x)) else 0) =
        if a = (twistPair hq Ψ j).1.1 then
          -ModeLocalization.towerDiv (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) 1 (closedFlowClass q g Ψ ρ x)
            else 0 :=
      fun j => by
        split_ifs with hb
        · rw [hb, towerDiv_act_reductionRoot_self Ψ ρ hq j]
        · rfl
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      card_twistPair_eq Ψ hq a, ← Nat.cast_smul_eq_nsmul K, smul_neg]
  rw [act_reductionCurr_lowestTwist Ψ ρ hq hg ht a a 0, hsum]
  -- the first term: `E_aa(0) x = x' + (c + (-1)^{|a|} α) x`
  have e0 := (closedFlowClass_act q g Ψ ρ 0 ⟨innerCurr p q Ψ (a, a), innerCurr_mem p q Ψ (a, a)⟩ x).symm
  have h5 : Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (innerNeg q a a)) 0 (letterMap (negRep q Ψ ρ) t) =
      letterMap (negRep q Ψ ρ) t' := by
    rw [op_letterMap_zero, ← h]
    rfl
  have h1 := op_innerNeg_diag_negWordOp Ψ ρ a (oddRootWord hq p (g q)) hL (letterMap (negRep q Ψ ρ) t)
  rw [h5, countP_oddRootWord hq] at h1
  set c : K := ((if p a = Parity.odd then g q else 0 : ℕ) : K) + (g q : K) * sgn K (p a) with hc
  have hz : (closedFlowModule q g Ψ ρ).act 0 ⟨innerCurr p q Ψ (a, a), innerCurr_mem p q Ψ (a, a)⟩ x =
      (⟨lowestClosed hq Ψ ρ (g q) t', lowestClosed_mem hq Ψ ρ hg ht'⟩ : closedFlow q g Ψ ρ) + c • x := by
    refine Subtype.ext ?_
    rw [coe_closedFlowModule_act_innerCurr, ite_eq_left ⟨rfl, rfl⟩, Submodule.coe_add, Submodule.coe_smul]
    change Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (innerNeg q a a)) 0
      (negWordOp q Ψ ρ (oddRootWord hq p (g q)) (letterMap (negRep q Ψ ρ) t)) + _ = _
    rw [h1, hc, add_smul, add_assoc]
    rfl
  have e1 := e0.trans (congrArg (closedFlowClass q g Ψ ρ) hz)
  rw [map_add, map_smul] at e1
  refine (congrArg₂ (· + ·) ((congrArg (ModeLocalization.towerDiv (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) 1)
    e1).trans
      ((ModeLocalization.towerDiv_add _ _ _ _ _).trans
        (congrArg₂ (· + ·) rfl (ModeLocalization.towerDiv_smul _ _ _ _ _))))
      rfl).trans ?_
  change lowestTwist hq Ψ ρ hg ht' + c • lowestTwist hq Ψ ρ hg ht +
    -(((if p a = Parity.even then g q else 0 : ℕ) : K) • lowestTwist hq Ψ ρ hg ht) = _
  have hc0 : c = ((if p a = Parity.even then g q else 0 : ℕ) : K) := by
    rw [hc]
    cases p a <;> simp [sgn_even, sgn_odd]
  rw [hc0, add_neg_cancel_right]

omit [Fintype I] [DecidableEq I] [Algebra ℚ K] in
/-- The sums `∑_{d < α} (d + 1 - α) = -α(α - 1)/2` and `∑_{d < α} (α - d - 1) = α(α - 1)/2`. -/
theorem sum_range_sub_one_sub (α : ℕ) :
    ∑ d ∈ Finset.range α, ((d : ℤ) + 1 - α) = -((α * (α - 1) / 2 : ℕ) : ℤ) ∧
      ∑ d ∈ Finset.range α, ((α : ℤ) - ((d + 1 : ℕ) : ℤ)) = ((α * (α - 1) / 2 : ℕ) : ℤ) := by
  have h2 : ((∑ d ∈ Finset.range α, d : ℕ) : ℤ) * 2 = (α : ℤ) * ((α : ℤ) - 1) := by
    have h := congrArg (Nat.cast : ℕ → ℤ) (Finset.sum_range_id_mul_two α)
    rcases Nat.eq_zero_or_pos α with h0 | h0
    · subst h0
      simp
    · push_cast [Nat.cast_sub h0] at h ⊢
      exact h
  have h3 : ((α * (α - 1) / 2 : ℕ) : ℤ) * 2 = (α : ℤ) * ((α : ℤ) - 1) := by
    have h := Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_pred_self α))
    rcases Nat.eq_zero_or_pos α with h0 | h0
    · subst h0
      simp
    · have h' := congrArg (Nat.cast : ℕ → ℤ) h
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h0, Nat.cast_one, Nat.cast_two] at h'
      exact h'
  have h4 : ∑ d ∈ Finset.range α, ((d : ℤ) + 1 - α) = ((∑ d ∈ Finset.range α, d : ℕ) : ℤ) + α - α * α := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp
  have h5 : ∑ d ∈ Finset.range α, ((α : ℤ) - ((d + 1 : ℕ) : ℤ)) =
      α * α - ((∑ d ∈ Finset.range α, d : ℕ) : ℤ) - α := by
    rw [Finset.sum_sub_distrib]
    push_cast
    rw [Finset.sum_add_distrib]
    simp
    ring
  constructor
  · rw [h4]
    linarith
  · rw [h5]
    linarith

omit [Algebra ℚ K] in
/-- **The line weights of the letters of the odd word**: `∑ (d - α) = -L α(α - 1)/2` over the letters
`Ê_{c,r₀}(-d)`, `c` odd, `1 ≤ d ≤ α`. -/
theorem sum_flowLineDeg_oddRootWord :
    ((oddRootWord hq p (g q)).map fun y => flowLineDeg q g ρ (.inl y.1) y.2).sum =
      -((oddCount p * (g q * (g q - 1) / 2) : ℕ) : ℤ) := by
  rw [oddRootWord, sum_map_flatMap, Finset.sum_map_toList]
  have h1 : ∀ a : {a : I // p a = Parity.odd}, (((List.range (g q)).map fun d =>
      ((⟨((.inr a.1 : Row n I), (.inl q : Row n I)), deg_root q hq a.1⟩ : Neg I q), -((d + 1 : ℕ) : ℤ))).map
        fun y => flowLineDeg q g ρ (.inl y.1) y.2).sum = -((g q * (g q - 1) / 2 : ℕ) : ℤ) := fun a => by
    rw [List.map_map]
    refine Eq.trans ?_ (sum_range_sub_one_sub (g q)).1
    change ∑ d ∈ Finset.range (g q), _ = _
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Function.comp_apply, flowLineDeg, rowGap, Sum.elim_inr, Sum.elim_inl, hq]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_const, Finset.card_univ, Fintype.card_subtype, nsmul_eq_mul]
  push_cast
  rw [oddCount]
  ring

/-- **The modes of the twist data**: `∑_j P_j = M α(α - 1)/2`, since `P = α - m` for the data `(u, m)`,
`1 ≤ m ≤ α`. -/
theorem sum_twistData_P :
    ∑ j : Fin (twistData p q Ψ hq g).length, ((twistData p q Ψ hq g).get j).P =
      ((evenCount p * (g q * (g q - 1) / 2) : ℕ) : ℤ) := by
  rw [show ∑ j : Fin (twistData p q Ψ hq g).length, ((twistData p q Ψ hq g).get j).P =
      ((twistData p q Ψ hq g).map fun D => D.P).sum from Fin.sum_univ_fun_getElem _ _]
  rw [twistData, sum_map_flatMap, evenIndices, Finset.sum_map_toList]
  have h1 : ∀ u : {u : I // p u = Parity.even}, (((List.range (g q)).map fun i => rootDatum p q Ψ hq g u (i + 1)).map
      fun D => D.P).sum = ((g q * (g q - 1) / 2 : ℕ) : ℤ) := fun u => by
    rw [List.map_map]
    exact (sum_range_sub_one_sub (g q)).2
  rw [Finset.sum_congr rfl fun u _ => h1 u, Finset.sum_const, Finset.card_univ, Fintype.card_subtype, nsmul_eq_mul]
  push_cast
  rw [evenCount]

/-- **The line weight of the lowest vector**: if all basis vectors in the support of `t` have the weight
`flowBlockWeight = μ`, then `E_T w₀[t] = (μ + c₀') w₀[t]`, `c₀' = (M - L) α(α - 1)/2`. The odd word has the line weight
`-L α(α - 1)/2`, and the division by the operators `e_j` adds `∑_j P_j = M α(α - 1)/2`. -/
theorem twistEnergy_lowestTwist [Finite J] (hg : IsFlowShape q g) {t : J →₀ K} (ht : IsTwistTop ρ t) {μ : ℤ}
    (hμ : ∀ i ∈ t.support, flowBlockWeight g ρ i = μ) :
    twistEnergy hq Ψ ρ hg (lowestTwist hq Ψ ρ hg ht) =
      ((μ + twistShift p (g q) : ℤ) : K) • lowestTwist hq Ψ ρ hg ht := by
  -- the letter `t` has the line weight `μ`
  have hv : flowLineEnergy q g Ψ ρ (letterMap (negRep q Ψ ρ) t) = (μ : K) • letterMap (negRep q Ψ ρ) t := by
    rw [letterMap, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_smul, flowLineEnergy_letterVec, hμ i hi, smul_comm]
  have hy := flowLineEnergy_negWordOp Ψ ρ hv (oddRootWord hq p (g q))
  rw [sum_flowLineDeg_oddRootWord ρ hq] at hy
  set x : closedFlow q g Ψ ρ := ⟨lowestClosed hq Ψ ρ (g q) t, lowestClosed_mem hq Ψ ρ hg ht⟩ with hx
  have hE : closedFlowEnergy q g Ψ ρ x = ((μ + -((oddCount p * (g q * (g q - 1) / 2) : ℕ) : ℤ) : ℤ) : K) • x :=
    Subtype.ext hy
  have h1 := ModeLocalization.towerOp_towerDiv (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) (flowEnergy Ψ ρ hg)
    (fun D => -(D.P : K)) (fun _ hD => flowEnergy_mul_twistDatum Ψ ρ hg hq hD) 1 (closedFlowClass q g Ψ ρ x)
  have h2 : flowEnergy Ψ ρ hg (closedFlowClass q g Ψ ρ x) =
      ((μ + -((oddCount p * (g q * (g q - 1) / 2) : ℕ) : ℤ) : ℤ) : K) • closedFlowClass q g Ψ ρ x := by
    rw [flowEnergy_closedFlowClass, hE, map_smul]
  have h3 : ∑ j : Fin (twistData p q Ψ hq g).length, (((1 : Fin (twistData p q Ψ hq g).length → ℕ) j : ℕ) : K) *
      -(((twistData p q Ψ hq g).get j).P : K) = -(((evenCount p * (g q * (g q - 1) / 2) : ℕ) : ℤ) : K) := by
    simp only [Pi.one_apply, Nat.cast_one, one_mul, Finset.sum_neg_distrib]
    rw [← sum_twistData_P Ψ hq, Int.cast_sum]
  change ModeLocalization.towerOp (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) (flowEnergy Ψ ρ hg) (fun D => -(D.P : K))
    _
    (ModeLocalization.towerDiv (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) 1 (closedFlowClass q g Ψ ρ x)) = _
  rw [h1, h3]
  refine (congrArg₂ (· - ·)
    ((congrArg (ModeLocalization.towerDiv (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) 1) h2).trans
    (ModeLocalization.towerDiv_smul _ _ _ _ _)) rfl).trans ?_
  change _ - _ • ModeLocalization.towerDiv (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) 1 (closedFlowClass q g Ψ ρ x) =
    _ • ModeLocalization.towerDiv (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) 1 (closedFlowClass q g Ψ ρ x)
  rw [← sub_smul, twistShift]
  congr 1
  push_cast
  ring

/-- The lowest vector depends linearly on the top vector. -/
theorem lowestTwist_add_smul (hg : IsFlowShape q g) {t t₁ t₂ : J →₀ K} (ht : IsTwistTop ρ t)
    (ht₁ : IsTwistTop ρ t₁) (ht₂ : IsTwistTop ρ t₂) (c : K) (h : t = t₁ + c • t₂) :
    lowestTwist hq Ψ ρ hg ht = lowestTwist hq Ψ ρ hg ht₁ + c • lowestTwist hq Ψ ρ hg ht₂ := by
  have e : (⟨lowestClosed hq Ψ ρ (g q) t, lowestClosed_mem hq Ψ ρ hg ht⟩ : closedFlow q g Ψ ρ) =
      ⟨lowestClosed hq Ψ ρ (g q) t₁, lowestClosed_mem hq Ψ ρ hg ht₁⟩ +
        c • ⟨lowestClosed hq Ψ ρ (g q) t₂, lowestClosed_mem hq Ψ ρ hg ht₂⟩ := by
    refine Subtype.ext ?_
    rw [Submodule.coe_add, Submodule.coe_smul]
    change negWordOp q Ψ ρ _ (letterMap _ t) = negWordOp q Ψ ρ _ (letterMap _ t₁) +
      c • negWordOp q Ψ ρ _ (letterMap _ t₂)
    rw [h, map_add, map_smul, map_add, map_smul]
  have e1 := congrArg (closedFlowClass q g Ψ ρ) e
  rw [map_add, map_smul] at e1
  exact (congrArg (ModeLocalization.towerDiv (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) 1) e1).trans
    ((ModeLocalization.towerDiv_add _ _ _ _ _).trans (congrArg₂ (· + ·) rfl (ModeLocalization.towerDiv_smul _ _ _ _ _)))

end Reduction

end

section

variable {K : Type u} [Field K] [Algebra ℚ K] {I J J' : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {q : Fin n} (hq : (q : ℕ) = 0) (Ψ : K) {g : Fin n → ℕ} (ρ : GlRep K (rowParity (n := n) p) J) [Finite J]
  (hg : IsFlowShape q g)

/-- **The lowest vector for the diagonal labels.** Let `Ψ` be irrational, `ρ` of contravariant type `l` and `σ` of
contravariant type `innerPart l n 0`. Then there is a nonzero element of the line space with the twist of the line
weight `w_Λ + c₀'`, whose components are lowest vectors `w₀[t]` of top vectors `t`. -/
theorem exists_lowestTwist_mem_twistLine (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) {l : YoungDiagram}
    (hρ : ρ.IsContravariant l) {σ : GlRep K p J'} (hσ : σ.IsContravariant (innerPart l n 0)) :
    ∃ Φ : twistLine q hq Ψ g ρ σ, Φ ≠ 0 ∧
      Φ ∈ twistLineWeight hq Ψ ρ hg σ (flowLegsWeight g l (innerPart l n 0) + twistShift p (g q)) ∧
        ∀ j, ∃ (t : J →₀ K) (ht : IsTwistTop ρ t), Φ.1 j = lowestTwist hq Ψ ρ hg ht := by
  have : CharZero K := algebraRat.charZero K
  obtain ⟨f, hf0, hfe, hft, hfw⟩ := exists_twistTopMap_weight hρ hσ
  -- the lowest vectors of the values of `f`, as a linear map
  have hzero : lowestTwist hq Ψ ρ hg (hft 0) = 0 := by
    have h := lowestTwist_add_smul Ψ ρ hq hg (hft 0) (hft 0) (hft 0) 1 (by rw [one_smul, map_zero, add_zero])
    rw [one_smul] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  let LT : (J' →₀ K) →ₗ[K] (twistFlowModule q hq Ψ g ρ).carrier :=
    { toFun := fun v => lowestTwist hq Ψ ρ hg (hft v)
      map_add' := fun v w => by
        have h := lowestTwist_add_smul Ψ ρ hq hg (hft (v + w)) (hft v) (hft w) 1 (by rw [one_smul, map_add])
        rwa [one_smul] at h
      map_smul' := fun c v => by
        have h := lowestTwist_add_smul Ψ ρ hq hg (hft (c • v)) (hft 0) (hft v) c
          (by rw [map_zero, zero_add, map_smul])
        rwa [hzero, zero_add] at h }
  have hLT : ∀ v, LT v = lowestTwist hq Ψ ρ hg (hft v) := fun _ => rfl
  set π := wordPar p (oddRootWord hq p (g q)) with hπ
  let Φf : J' → (twistFlowModule q hq Ψ g ρ).carrier := fun j => LT (σ.signOp π (Finsupp.single j 1))
  -- the combinations of the components are the lowest vectors of the combinations
  have hlin : ∀ w, Finsupp.linearCombination K Φf w = LT (σ.signOp π w) := fun w => by
    induction w using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, map_zero]
    | add u v hu hv => rw [map_add, hu, hv, map_add, map_add]
    | single j c =>
      rw [Finsupp.linearCombination_single, ← Finsupp.smul_single_one, map_smul, map_smul]
  have hmem : Φf ∈ twistLine q hq Ψ g ρ σ := fun x k j => by
    obtain ⟨a, b⟩ := x
    change (twistFlowModule q hq Ψ g ρ).mod.act k (reductionCurr p q Ψ (a, b))
      (lowestTwist hq Ψ ρ hg (hft (σ.signOp π (Finsupp.single j 1)))) = _
    split_ifs with hk
    · subst hk
      have e : σ.act (a, b) j = σ.op (a, b) (Finsupp.single j 1) := by rw [σ.op_single, one_smul]
      rw [hlin, e, Nat.cast_zero]
      by_cases hab : a = b
      · subst hab
        refine (act_zero_reductionCurr_lowestTwist_diag Ψ ρ hq hg (hft _) (hft (σ.op (a, a)
          (σ.signOp π (Finsupp.single j 1)))) a (hfe (a, a) _).symm).trans ?_
        rw [← hLT]
        congr 1
        rw [σ.op_signOp, Parity.add_self, Parity.koszulSign_even_right, one_smul]
      · refine (act_zero_reductionCurr_lowestTwist_of_ne Ψ ρ hq hg (hft _) (hft (σ.op (a, b)
          (σ.signOp π (Finsupp.single j 1)))) hab (hfe (a, b) _).symm).trans ?_
        rw [← hLT, σ.op_signOp, map_smul, smul_smul, Parity.koszulSign_comm K π, Parity.koszulSign_mul_self,
          one_smul]
    · exact act_pos_reductionCurr_lowestTwist Ψ ρ hq hg (hft _) a b (k := (k : ℤ)) (by omega)
  refine ⟨⟨Φf, hmem⟩, fun h => ?_, fun j => ?_, fun j => ⟨_, hft _, rfl⟩⟩
  · -- a basis vector of `σ` with a nonzero image
    obtain ⟨j, hj⟩ : ∃ j, f (Finsupp.single j 1) ≠ 0 := by
      by_contra hc
      refine hf0 (Finsupp.lhom_ext' fun j => LinearMap.ext_ring ?_)
      exact not_not.mp fun hj => hc ⟨j, hj⟩
    have hs : f (σ.signOp π (Finsupp.single j 1)) ≠ 0 := by
      rw [σ.signOp_single, mul_one, ← Finsupp.smul_single_one, map_smul]
      refine smul_ne_zero (fun h0 => ?_) hj
      have h1 := Parity.koszulSign_mul_self K π (σ.par j)
      rw [h0, zero_mul] at h1
      exact zero_ne_one h1
    exact lowestTwist_ne_zero hq Ψ ρ hg hΨ (hft _) hs (congrFun (congrArg Subtype.val h) j)
  · -- the line weight
    rw [flowLegsWeight_innerPart hg.mono]
    refine twistEnergy_lowestTwist Ψ ρ hq hg (hft _) fun i hi => ?_
    rw [flowBlockWeight, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h1 := congrArg (fun v : J →₀ K => v i) (hfw (σ.signOp π (Finsupp.single j 1)) c)
    simp only [GlRep.op_diag_apply, Finsupp.smul_apply, smul_eq_mul] at h1
    have h2 := mul_right_cancel₀ (Finsupp.mem_support_iff.mp hi) h1
    rw [← Int.cast_neg] at h2
    rw [Int.cast_injective h2, mul_neg]

end

end Hook

end W1Infinity.BRST
