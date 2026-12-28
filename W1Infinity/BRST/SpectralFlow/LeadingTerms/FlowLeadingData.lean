module

public import W1Infinity.BRST.SpectralFlow.LeadingTerms.ClosedLeadingModes
public import W1Infinity.BRST.SpectralFlow.Reduction.FlowRanks
public import W1Infinity.BRST.LineOperators.LeadingTerms.HookLettersLeading
public import W1Infinity.BRST.LineOperators.LeadingTerms.RelabelGenerators

/-!
# The pairs of creation operators for the differential with a flow

Let `ρ` be a representation of `𝔤𝔩(M+n|L)` with a finite weight basis `m_j`. The affine algebra of `𝔭` with the letters
`m_j` is contained in the algebra of the hatted currents, the ghosts `c` and the letters. The file `FlowDifferential`
contains the differential `extFlowQ` for the BRST operator with a flow on this algebra. The file `FlowRanks` contains
the leading terms of its commutators, for the ranks of the file `FlowRankNumbers`. This file shows that one can apply
the theorem on the leading parts of closed vectors (`ClosedLeadingModes`).

* `modePartner J q g a m`: **the partner of a creation operator.** For `Ê_x₍ₘ₎` it is the ghost `partner x` in the mode
  `m + pairShift x`, if this mode is negative. The other operators `Ê_x₍ₘ₎` and the letters `m_j` do not have a partner.
  A hatted current and its ghost have opposite parities and the same rank, and different hatted currents have different
  ghosts.
* `flow_leadingModes`: **all assumptions of the theorem on the leading parts of closed vectors are satisfied.** The
  block `0` consists of the currents of `𝔤𝔩(M|L)`. The other blocks are those of `HookLettersLeading`, up to the order
  of the generators (`IsReindexing.blocks`).
* `extFlowQ_op_of_modePartner`: the commutator of the differential with a creation operator without a partner has a
  lower rank than this operator.

*Proof.* The leading term of the commutator with `Ê_x₍ₘ₎` is given by `extFlowQ_creation_inl`.
The properties of the pairs
are contained in `FlowPairs` and `FlowRankNumbers`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE

namespace Hook

open CosetBound

variable {K : Type*} [Field K] [Algebra ℚ K] {I J : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}

/-! ### The pairs -/

section Pairs

variable (J) in
omit [Fintype I] [DecidableEq I] in
/-- **The partner of a creation operator** of the affine algebra of `𝔭` with letters, for the differential with a flow.
For
`Ê_x₍ₘ₎` it is the ghost `creationPartner I q g x m`. The letters `m_j` do not have partners. -/
def modePartner (q : Fin n) (g : Fin n → ℕ) (a : Neg I q ⊕ J) (m : ℤ) : Option (Pos I q × ℤ) :=
  a.elim (fun x => creationPartner I q g x m) fun _ => none

variable {q : Fin n} {g : Fin n → ℕ}

omit [Fintype I] [DecidableEq I] in
/-- The creation operators with a partner. -/
private theorem modePartner_eq_some {a : Neg I q ⊕ J} {m : ℤ} {c : Pos I q × ℤ} (h : modePartner J q g a m = some c) :
    ∃ x, a = .inl x ∧ partner I q x = some c.1 ∧ c.2 = m + pairShift I q g x ∧ c.2 < 0 := by
  rcases a with x | j
  · exact ⟨x, rfl, creationPartner_eq_some_iff.mp h⟩
  · exact absurd h (Option.some_ne_none _).symm

end Pairs

/-! ### The assumptions of the theorem on leading parts -/

section Data

variable (q : Fin n) {g : Fin n → ℕ} (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J) [Finite J]

/-- **The assumptions of the theorem on the leading parts of closed vectors** hold for the differential with a flow on
the algebra of the hatted currents, the ghosts and the letters. -/
theorem flow_leadingModes (hg : IsFlow p q g) :
    LeadingModes ((negOPE p q Ψ).extend (negRep q Ψ ρ)) ((extOPE p q Ψ).extend (extRep q Ψ ρ)) (ghostsLast I J q)
      (lettersKind q) (fun a => lettersExtKind q ((ghostsLast I J q).symm a)) (extFlowRank q ρ) (extFlowQ q g Ψ ρ)
      (modePartner J q g) (Sum.elim (pairSign p q K) fun _ => 1) where
  par := by rintro (x | j) <;> rfl
  lie := (extOPE_isLie p q Ψ).extend _
  rank := isRank_extFlowRank q Ψ ρ
  blocks := (isReindexing_lettersOPE q Ψ ρ).symm.blocks (lettersOPE_blocks q Ψ ρ)
  kind_zero x h := by
    rw [Equiv.symm_apply_apply]
    exact congrArg (2 * ·) h
  kind_ne x h := by
    rw [Equiv.symm_apply_apply]
    exact mul_ne_zero two_ne_zero h
  kind_le x y h := by
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact Nat.mul_le_mul_left 2 h
  kind_ghost c := by
    rw [Equiv.symm_apply_apply]
    exact one_ne_zero
  d_vac := extFlowQ_vac q g Ψ ρ hg
  d_zero x m v hx _ := by
    obtain ⟨y, rfl, hy⟩ := lettersKind_eq_zero q hx
    obtain ⟨⟨r, s⟩, h⟩ := y
    obtain ⟨h1, h2⟩ := (negKind_eq_zero q).mp hy
    rcases r with i | a
    · exact absurd h1 (Nat.succ_ne_zero _)
    · rcases s with j | b
      · exact absurd h2 (Nat.succ_ne_zero _)
      · exact extFlowQ_op_inner q Ψ ρ a b m v
  d_lead x m k v _ hm hv := by
    rcases x with x | j
    · exact extFlowQ_creation_inl q Ψ ρ hg x m hv
    · have h1 := extFlowQ_op_letter q g Ψ ρ j m hv
      change extFlowQ q g Ψ ρ (Voa.op _ (.inr j) m v) - 0 - _ ∈ _
      rw [sub_zero]
      exact h1
  partner a m c _ hc := by
    obtain ⟨x, rfl, h1, h2, h3⟩ := modePartner_eq_some hc
    refine ⟨h3, ?_, partner_rank h1⟩
    change rowParity p x.1.1 + rowParity p x.1.2 = .odd + (rowParity p c.1.1.1 + rowParity p c.1.1.2 + .odd)
    rw [partner_par p h1, Parity.add_comm (rowParity p x.1.1 + _) .odd, ← Parity.add_assoc, Parity.add_self,
      Parity.even_add]
  inj a b l m c hl hm h h' := by
    obtain ⟨x, rfl, h1, h2, -⟩ := modePartner_eq_some h
    obtain ⟨y, rfl, h1', h2', -⟩ := modePartner_eq_some h'
    obtain rfl := partner_injective h1 h1'
    exact ⟨rfl, by omega⟩
  ne_zero := by
    rintro (⟨⟨i | a, s⟩, h⟩ | j)
    · change sgn K (rowParity p s) ≠ 0
      exact fun h0 => one_ne_zero (α := K) (by rw [← sgn_mul_self (R := K) (rowParity p s), h0, mul_zero])
    · exact neg_ne_zero.mpr one_ne_zero
    · exact one_ne_zero

/-- **The differential and the creation operators without a partner**: let `Ê_x₍ₘ₎` be such an operator, where `x` does
not belong to `𝔤𝔩(M|L)`. The supercommutator of the differential with this operator has a lower rank than `Ê_x`. -/
theorem extFlowQ_op_of_modePartner (hg : IsFlow p q g) {x : Neg I q} (hx : negKind q x ≠ 0) {m : ℤ} (hm : m < 0)
    (h : modePartner J q g (.inl x) m = none) {k : ℕ} {v : ExtExt q Ψ ρ}
    (hv : v ∈ rankLT ((extOPE p q Ψ).extend (extRep q Ψ ρ)) (extFlowRank q ρ) (k + 1)) :
    extFlowQ q g Ψ ρ (Voa.op _ (.inl (.inl x)) m v) - sgn K (rowParity (n := n) p x.1.1 + rowParity p x.1.2) •
        Voa.op _ (.inl (.inl x)) m (extFlowQ q g Ψ ρ v) ∈
      rankLT ((extOPE p q Ψ).extend (extRep q Ψ ρ)) (extFlowRank q ρ) (flowRank I q (.inl x) + k) := by
  have h1 := (flow_leadingModes q Ψ ρ hg).d_lead (.inl x) m k v hx hm hv
  rw [h, Option.elim_none, sub_zero] at h1
  exact h1

end Data

end Hook

end W1Infinity.BRST
