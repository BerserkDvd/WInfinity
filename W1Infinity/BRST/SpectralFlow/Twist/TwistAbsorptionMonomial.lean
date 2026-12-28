module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistDualLetters

import Mathlib.Tactic.LinearCombination

/-!
# The substitution of the dual letters on a monomial

Let `α ≥ 0`, `F` the algebra of the letters `t_s₍₋ᵢ₎`, `x_a₍₋ᵢ₎`, `y_a₍₋ᵢ₎` (`LineFree K n p`), and `Λ_K` the
substitution of the dual letters with the value `B_K` on `1` (`dualSubst`, `dualBase`). This file computes `Λ_K` on a
monomial `y^Y s^S`, where `Y` consists of letters `y_a₍ₘ₎` (with `a` odd if `-m ≤ α`, pairwise different for
`-m ≤ α`) and `S` of letters `t_s` and `x_a₍₋w₋₁₎` with `w > α`: up to a nonzero factor it is the monomial of the list
`leadList α K Y S`, which consists of

* the renamed letters `y_a₍ₘ₊α₎` of the letters of `Y` with `-m > α` (`bigRename`),
* the letters of `S`,
* the even dual letters `x_j`, each `K_j` times (`dualList`),
* the odd dual letters `x_c₍ₘ₋α₋₁₎` that are not the dual letter of a letter `y_c₍₋ₘ₎` of `Y` (`smallDual`).

* `word_perm`: a permutation of the letters changes a monomial by a sign.
* `freeDeriv_word_of_count_eq_one`: the derivative with respect to a letter that occurs once in a word removes it, up
  to a sign.
* `dualWord_eq_word` (in `TwistDualLetters`): `W_K` is the monomial of the dual letters.
* `dualSubst_word_eq`: **the value of `Λ_K` on the monomial `y^Y s^S`.**

*Proof of `dualSubst_word_eq`.* By induction on `Y`. Without letters `y`, the letters of `S` act by multiplication, and
`B_K = W_K / K!`. A letter `y_a₍ₘ₎` with `-m > α` multiplies by `y_a₍ₘ₊α₎`. A letter `y_a₍ₘ₎` with `-m ≤ α` is the
derivative with respect to the odd dual letter `x_a₍₋α₋ₘ₋₁₎`, which occurs exactly once in the monomial of the smaller
list (it lies in the odd dual word, and it is not the dual letter of another letter of `Y`), so it removes this letter
up to a sign.
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open scoped TensorProduct

variable {K : Type u} [Field K] [Algebra ℚ K] {I : Type} {n : ℕ} {p : I → Parity}

/-! ### Words in the free algebra -/

section Words

omit [Algebra ℚ K] in
/-- **A permutation of the letters changes a monomial by a sign.** -/
theorem word_perm {L L' : List ((Fin n ⊕ (I ⊕ I)) × ℤ)} (h : L.Perm L') :
    ∃ ε : K, ε * ε = 1 ∧ Voa.word (commOPE K (linePar n p)) L = ε • Voa.word (commOPE K (linePar n p)) L' := by
  induction h with
  | nil => exact ⟨1, one_mul 1, (one_smul _ _).symm⟩
  | cons x _ ih =>
    obtain ⟨ε, hε, e⟩ := ih
    exact ⟨ε, hε, by rw [Voa.word_cons, Voa.word_cons, e, map_smul]⟩
  | swap x y l =>
    refine ⟨Parity.koszulSign K (linePar n p y.1) (linePar n p x.1), Parity.koszulSign_mul_self K _ _, ?_⟩
    rw [Voa.word_cons, Voa.word_cons, Voa.word_cons, Voa.word_cons, comm_op_op]
  | trans _ _ ih1 ih2 =>
    obtain ⟨ε₁, h₁, e₁⟩ := ih1
    obtain ⟨ε₂, h₂, e₂⟩ := ih2
    exact ⟨ε₁ * ε₂, by linear_combination ε₂ * ε₂ * h₁ + h₂, by rw [e₁, e₂, smul_smul]⟩

variable [DecidableEq I]

/-- **The derivative with respect to a letter that occurs exactly once** in a word of creation operators removes this
letter, up to a sign. -/
theorem freeDeriv_word_of_count_eq_one (d : (Fin n ⊕ (I ⊕ I)) × ℤ) :
    ∀ {L : List ((Fin n ⊕ (I ⊕ I)) × ℤ)}, (∀ z ∈ L, z.2 < 0) → L.count d = 1 → ∃ ε : K, ε * ε = 1 ∧
      freeDeriv K n p d.1 d.2 (Voa.word (commOPE K (linePar n p)) L) =
        ε • Voa.word (commOPE K (linePar n p)) (L.erase d)
  | [], _, h => by simp at h
  | z :: L, hL, h => by
    obtain ⟨hz, hL'⟩ := List.forall_mem_cons.mp hL
    rw [Voa.word_cons, freeDeriv_op _ _ _ hz]
    by_cases hzd : z = d
    · subst hzd
      have h0 : L.count z = 0 := by rw [List.count_cons_self] at h; omega
      rw [ite_eq_left ⟨rfl, rfl⟩, freeDeriv_word_eq_zero z.1 z.2 fun y hy => ⟨hL' y hy, fun e => by
        rw [e] at hy; exact (List.count_pos_iff.mpr hy).ne' h0⟩, map_zero, smul_zero, add_zero, List.erase_cons_head]
      exact ⟨1, one_mul 1, (one_smul _ _).symm⟩
    · have h1 : L.count d = 1 := by rwa [List.count_cons_of_ne hzd] at h
      obtain ⟨ε, hε, e⟩ := freeDeriv_word_of_count_eq_one d hL' h1
      rw [ite_eq_right fun h' => hzd (Prod.ext h'.1 h'.2), zero_add, e, map_smul, smul_smul,
        List.erase_cons_tail (by simpa using hzd), Voa.word_cons]
      exact ⟨Parity.koszulSign K (linePar n p d.1) (linePar n p z.1) * ε, by
        linear_combination (Parity.koszulSign K (linePar n p d.1) (linePar n p z.1)) ^ 2 * hε +
          Parity.koszulSign_mul_self K _ _, rfl⟩

end Words

/-! ### The list of the leading monomial -/

section Lists

variable (α : ℕ)

/-- **The renamed letter** `y_a₍ₘ₊α₎` of a letter with `-m > α`, and nothing for the other letters. -/
def bigRename (z : (Fin n ⊕ (I ⊕ I)) × ℤ) : Option ((Fin n ⊕ (I ⊕ I)) × ℤ) :=
  if (α : ℤ) < -z.2 then some (z.1, z.2 + α) else none

/-- **The dual letter** `x_a₍₋α₋ₘ₋₁₎` of a letter `y_a₍ₘ₎` with `-m ≤ α`, and nothing for the other letters. -/
def smallDual (z : (Fin n ⊕ (I ⊕ I)) × ℤ) : Option ((Fin n ⊕ (I ⊕ I)) × ℤ) :=
  match z.1 with
  | .inr (.inr a) => if -z.2 ≤ (α : ℤ) then some (.inr (.inl a), -(α : ℤ) - z.2 - 1) else none
  | _ => none

variable [Fintype I] (p)

variable [DecidableEq I]

/-- **The list of the leading monomial**: the renamed letters of `Y`, the letters of `S`, the even dual letters with
the multiplicities `K`, and the odd dual letters that are not the dual letter of a letter of `Y`. -/
def leadList (k : Fin (rootPairs p α).length → ℕ) (Y S : List ((Fin n ⊕ (I ⊕ I)) × ℤ)) :
    List ((Fin n ⊕ (I ⊕ I)) × ℤ) :=
  Y.filterMap (bigRename α) ++ S ++ dualList p α k ++
    (oddDualWord n p α).filter fun z => decide (z ∉ Y.filterMap (smallDual α))

end Lists

/-! ### The substitution on a monomial -/

section Subst

variable [Fintype I] [DecidableEq I] (α : ℕ)

omit [Algebra ℚ K] [DecidableEq I] in
/-- The odd dual word has no repeated letters. -/
theorem nodup_oddDualWord : (oddDualWord n p α).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun c _ => (List.nodup_range).map fun i j h => by
    simpa [dualMode] using h, ?_⟩
  refine (Finset.nodup_toList _).imp fun {c c'} hcc' => ?_
  refine List.disjoint_left.mpr fun x hx hx' => hcc' ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  obtain ⟨i', -, e⟩ := List.mem_map.mp hx'
  exact Subtype.ext (by simpa using (congrArg Prod.fst e).symm)

/-- **The value of `Λ_K` on a monomial `y^Y s^S`**: up to a nonzero factor, the monomial of a permutation of
`leadList α K Y S`. Here `Y` consists of letters `y_a₍ₘ₎` with `m < 0`, `a` odd if `-m ≤ α`, whose dual letters are
pairwise different, and `S` of letters `t_s` and `x_a₍ₘ₎` with `-m - 1 > α`. -/
theorem dualSubst_word_eq (k : Fin (rootPairs p α).length → ℕ) :
    ∀ (Y S : List ((Fin n ⊕ (I ⊕ I)) × ℤ)),
      (∀ z ∈ Y, ∃ a, z.1 = .inr (.inr a) ∧ z.2 < 0 ∧ (-z.2 ≤ α → p a = Parity.odd)) →
      (Y.filterMap (smallDual α)).Nodup →
      (∀ z ∈ S, z.2 < 0 ∧ ((∃ s, z.1 = .inl s) ∨ ∃ a, z.1 = .inr (.inl a) ∧ (α : ℤ) < -z.2 - 1)) →
      ∃ c : K, c ≠ 0 ∧ ∃ L, L.Perm (leadList p α k Y S) ∧
        dualSubst K n p α (dualBase K n p α k) (Voa.word (commOPE K (linePar n p)) (Y ++ S)) =
          c • Voa.word (commOPE K (linePar n p)) L
  | [], S, _, _, hS => by
    -- the letters of `S` multiply
    have key : ∀ S' : List ((Fin n ⊕ (I ⊕ I)) × ℤ), (∀ z ∈ S', z.2 < 0 ∧ ((∃ s, z.1 = .inl s) ∨
        ∃ a, z.1 = .inr (.inl a) ∧ (α : ℤ) < -z.2 - 1)) →
        dualSubst K n p α (dualBase K n p α k) (Voa.word (commOPE K (linePar n p)) S') =
          (∏ j, ((k j).factorial : K)⁻¹) •
            Voa.word (commOPE K (linePar n p)) (S' ++ dualList p α k ++ oddDualWord n p α) := by
      intro S'
      induction S' with
      | nil =>
        intro _
        rw [Voa.word_nil, dualSubst_vac, dualBase, dualWord_eq_word, List.nil_append]
      | cons z S' ih =>
        intro h
        obtain ⟨⟨hz, hz'⟩, h'⟩ := List.forall_mem_cons.mp h
        rw [Voa.word_cons, dualSubst_op _ _ hz, ih h', map_smul, List.cons_append, List.cons_append, Voa.word_cons]
        congr 1
        obtain ⟨z1, z2⟩ := z
        rcases hz' with ⟨s, rfl⟩ | ⟨a, rfl, ha⟩
        · rfl
        · rw [dualOp_inr_inl, ite_eq_left ha]
    refine ⟨_, prod_factorial_ne_zero k, S ++ dualList p α k ++ oddDualWord n p α, ?_, ?_⟩
    · simp [leadList]
    · rw [List.nil_append, key S hS, List.append_assoc]
  | z :: Y, S, hY, hnd, hS => by
    obtain ⟨⟨a, hza, hz0, hzodd⟩, hY'⟩ := List.forall_mem_cons.mp hY
    obtain ⟨z1, m⟩ := z
    simp only at hza hz0 hzodd
    subst hza
    have hsd : (Y.filterMap (smallDual α)).Nodup := by
      rw [List.filterMap_cons] at hnd
      split at hnd
      · exact hnd
      · exact (List.nodup_cons.mp hnd).2
    obtain ⟨c, hc, L, hL, e⟩ := dualSubst_word_eq k Y S hY' hsd hS
    rw [List.cons_append, Voa.word_cons, dualSubst_op _ _ hz0, e, map_smul]
    by_cases hbig : (α : ℤ) < -m
    · -- the letter is renamed
      refine ⟨c, hc, (.inr (.inr a), m + α) :: L, ?_, ?_⟩
      · have h1 : leadList p α k ((.inr (.inr a), m) :: Y) S = (.inr (.inr a), m + α) :: leadList p α k Y S := by
          have h2 : smallDual α ((.inr (.inr a), m) : (Fin n ⊕ (I ⊕ I)) × ℤ) = none := by
            simp only [smallDual]
            rw [ite_eq_right (by omega)]
          simp only [leadList, List.filterMap_cons, bigRename, ite_eq_left hbig, h2, List.cons_append]
        rw [h1]
        exact hL.cons _
      · rw [dualOp_inr_inr, ite_eq_left hbig, Voa.word_cons]
    · -- the letter is the derivative with respect to its dual letter
      push Not at hbig
      have hodd := hzodd hbig
      have hsd' : smallDual α ((.inr (.inr a), m) : (Fin n ⊕ (I ⊕ I)) × ℤ) =
          some (.inr (.inl a), -(α : ℤ) - m - 1) := by
        simp only [smallDual]
        rw [ite_eq_left hbig]
      have hbr : bigRename α ((.inr (.inr a), m) : (Fin n ⊕ (I ⊕ I)) × ℤ) = none := by
        simp only [bigRename]
        rw [ite_eq_right (by omega)]
      have hdY : ((.inr (.inl a), -(α : ℤ) - m - 1) : (Fin n ⊕ (I ⊕ I)) × ℤ) ∉ Y.filterMap (smallDual α) := by
        rw [List.filterMap_cons, hsd'] at hnd
        exact (List.nodup_cons.mp hnd).1
      -- the dual letter is not one of the other letters
      have hdA : ((.inr (.inl a), -(α : ℤ) - m - 1) : (Fin n ⊕ (I ⊕ I)) × ℤ) ∉ Y.filterMap (bigRename α) := by
        intro hd
        obtain ⟨z', hz', e'⟩ := List.mem_filterMap.mp hd
        obtain ⟨a', hz'a, -, -⟩ := hY' z' hz'
        simp only [bigRename] at e'
        split_ifs at e' with h
        have h5 := congrArg Prod.fst (Option.some_injective _ e')
        simp [hz'a] at h5
      have hdS : ((.inr (.inl a), -(α : ℤ) - m - 1) : (Fin n ⊕ (I ⊕ I)) × ℤ) ∉ S := by
        intro hd
        obtain ⟨-, h3⟩ := hS _ hd
        rcases h3 with ⟨s, hs⟩ | ⟨a', ha', h4⟩
        · simp at hs
        · simp only at h4
          omega
      have hdE : ((.inr (.inl a), -(α : ℤ) - m - 1) : (Fin n ⊕ (I ⊕ I)) × ℤ) ∉ dualList p α k := by
        intro hd
        obtain ⟨j, hj⟩ := mem_dualList α hd
        have h5 := congrArg Prod.fst hj
        simp only [Sum.inr.injEq, Sum.inl.injEq] at h5
        have h6 := ((rootPairs p α).get j).1.2
        rw [← h5, hodd] at h6
        exact absurd h6 (by decide)
      have hdodd : ((.inr (.inl a), -(α : ℤ) - m - 1) : (Fin n ⊕ (I ⊕ I)) × ℤ) ∈ oddDualWord n p α := by
        refine List.mem_flatMap.mpr ⟨⟨a, hodd⟩, Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
        refine List.mem_map.mpr ⟨(-m - 1).toNat, List.mem_range.mpr (by omega), ?_⟩
        simp only [dualMode]
        congr 1
        omega
      have hcount : (leadList p α k Y S).count ((.inr (.inl a), -(α : ℤ) - m - 1) : (Fin n ⊕ (I ⊕ I)) × ℤ) = 1 := by
        simp only [leadList, List.count_append, List.count_eq_zero.mpr hdA, List.count_eq_zero.mpr hdS,
          List.count_eq_zero.mpr hdE, zero_add]
        exact List.count_eq_one_of_mem ((nodup_oddDualWord α).filter _)
          (List.mem_filter.mpr ⟨hdodd, by simpa using hdY⟩)
      have hLneg : ∀ z ∈ L, z.2 < 0 := by
        intro z hz
        rcases List.mem_append.mp (hL.mem_iff.mp hz) with hz | hz
        · rcases List.mem_append.mp hz with hz | hz
          · rcases List.mem_append.mp hz with hz | hz
            · obtain ⟨z', hz', e'⟩ := List.mem_filterMap.mp hz
              simp only [bigRename] at e'
              split_ifs at e' with h
              obtain rfl := Option.some_injective _ e'
              dsimp only
              omega
            · exact (hS z hz).1
          · obtain ⟨j, rfl⟩ := mem_dualList α hz
            exact dualMode_neg (mem_rootPairs.mp (List.get_mem _ j)).2
        · obtain ⟨c', -, i, hi, rfl⟩ := mem_oddDualWord (List.mem_of_mem_filter hz)
          exact dualMode_neg (by omega)
      obtain ⟨ε, hε, e'⟩ := freeDeriv_word_of_count_eq_one (K := K) (p := p)
        ((.inr (.inl a), -(α : ℤ) - m - 1) : (Fin n ⊕ (I ⊕ I)) × ℤ) hLneg (by rw [hL.count_eq]; exact hcount)
      refine ⟨c * (sgn K (p a) * ε), ?_, L.erase (.inr (.inl a), -(α : ℤ) - m - 1), ?_, ?_⟩
      · refine mul_ne_zero hc (mul_ne_zero ?_ (left_ne_zero_of_mul_eq_one hε))
        rw [hodd]
        exact neg_ne_zero.mpr one_ne_zero
      · -- the list without the dual letter
        refine (hL.erase _).trans (List.Perm.of_eq ?_)
        simp only [leadList, List.filterMap_cons, hbr, hsd']
        rw [List.erase_append_right _ (by simp [hdA, hdS, hdE]),
          ((nodup_oddDualWord α).filter _).erase_eq_filter, List.filter_filter]
        congr 1
        refine List.filter_congr fun z _ => ?_
        by_cases h1 : z = (.inr (.inl a), -(α : ℤ) - m - 1) <;> by_cases h2 : z ∈ Y.filterMap (smallDual α) <;>
          simp [h1, h2]
      · rw [dualOp_inr_inr, ite_eq_right (by omega), LinearMap.smul_apply, e', smul_smul, smul_smul, mul_assoc]

end Subst

end W1Infinity.BRST.Hook
