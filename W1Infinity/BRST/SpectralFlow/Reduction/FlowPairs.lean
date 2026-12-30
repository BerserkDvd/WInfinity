module

public import W1Infinity.BRST.SpectralFlow.Reduction.FlowOperators

/-!
# The pairs of hatted currents and ghosts for the differential with a flow

The Drinfeld–Sokolov reduction with a flow has a differential on the algebra of the hatted currents `Ê_rs`,
`col s ≤ col r`, and of the ghosts `c^{rs}`, `col r < col s`. The differential of `Ê_rs` contains the ghosts
`(-1)^{|s|} c^{s,r+1}` and `-c^{s-1,r}`. The first one is present if `r` is a row of the block and not the last one, and
the second one if `s` is a row of the block and not the first one. For a row `r` of the block the ghost that belongs to
`Ê_rs` is `c^{s,r+1}`, and for a row `r ∈ I` it is `c^{s-1,r}`. The file `FlowRanks` shows that for suitable ranks the
other terms in the differential have a lower rank. The flow shifts the modes: the ghost that belongs to `Ê_rs₍ₘ₎` has
the mode `m + g(r+1) - g(r)` for a row `r` of the block. This file contains the definition of the pairs and their
elementary properties.

* `partner`: **the ghost that belongs to a hatted current** `Ê_x`. It is not defined for the currents `Ê_{n-1,s}`,
  `Ê_{a,0}` and `Ê_{ab}`, `a, b ∈ I`. `pairShift` is the shift of the modes, and `pairSign` is the sign in the
  differential.
* `partner_par`: a hatted current and the matrix unit of its ghost have the same parity. `partner_injective`,
  `exists_partner`: **every ghost belongs to exactly one hatted current.**
* `creationPartner`: **the partner of a creation operator** `Ê_x₍ₘ₎`, `m < 0`: the ghost `partner x` in the mode
  `m + pairShift x`, if this mode is negative. Otherwise the operator does not have a partner.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools LinearOPE

variable {I : Type*} {n : ℕ} {p : I → Parity} (q : Fin n) (g : Fin n → ℕ)

/-! ### Pairs of generators -/

variable (I) in
/-- **The ghost that belongs to a hatted current** `Ê_rs`, `col s ≤ col r`. It is `c^{s,i+1}` for a row `r = i` of the
block with `i + 1 < n`, and `c^{j-1,a}` for `r = a ∈ I` and a row `s = j ≥ 1` of the block. The other hatted currents,
that is `Ê_{n-1,s}`, `Ê_{a,0}` and `Ê_{ab}`, do not have such a ghost. -/
def partner : Neg I q → Option (Pos I q)
  | ⟨(.inl i, s), h⟩ => if hi : (i : ℕ) + 1 < n then some ⟨(s, .inl ⟨i + 1, hi⟩), by
      change (col q s : ℤ) - (i : ℕ) ≤ 0 at h
      change 0 < (((i : ℕ) + 1 : ℕ) : ℤ) - (col q s : ℤ)
      push_cast; omega⟩ else none
  | ⟨(.inr a, .inl j), h⟩ => if hj : 0 < (j : ℕ) then some ⟨(.inl ⟨j - 1, by omega⟩, .inr a), by
      change ((j : ℕ) : ℤ) - (q : ℕ) ≤ 0 at h
      change 0 < ((q : ℕ) : ℤ) - (((j : ℕ) - 1 : ℕ) : ℤ)
      omega⟩ else none
  | ⟨(.inr _, .inr _), _⟩ => none

variable (I) in
/-- **The shift of the modes in the leading term of the differential**: `g(i+1) - g(i)` for the hatted currents `Ê_rs`
with a row `r = i` of the block, `i + 1 < n`, and zero otherwise. -/
def pairShift : Neg I q → ℤ
  | ⟨(.inl i, _), _⟩ => if hi : (i : ℕ) + 1 < n then (g ⟨i + 1, hi⟩ : ℤ) - g i else 0
  | ⟨(.inr _, _), _⟩ => 0

variable (p) in
/-- **The sign in the leading term of the differential**: `(-1)^{|s|}` for `Ê_rs` with a row `r` of the block, and `-1`
for the rows `r ∈ I`. -/
def pairSign (K : Type*) [Field K] : Neg I q → K
  | ⟨(.inl _, s), _⟩ => sgn K (rowParity (n := n) p s)
  | ⟨(.inr _, _), _⟩ => -1

variable {q g}

/-- **The hatted currents that belong to a ghost**: `Ê_{i,s}` belongs to the ghost `c^{s,i+1}`, and `Ê_{a,i+1}` belongs
to `c^{i,a}` for `a ∈ I`. -/
theorem partner_eq_some_iff {x : Neg I q} {c : Pos I q} : partner I q x = some c ↔
    (∃ (i : Fin n) (hi : (i : ℕ) + 1 < n), x.1.1 = .inl i ∧ c.1 = (x.1.2, .inl ⟨i + 1, hi⟩)) ∨
      ∃ (a : I) (i : Fin n) (hi : (i : ℕ) + 1 < n), x.1 = (.inr a, .inl ⟨i + 1, hi⟩) ∧ c.1 = (.inl i, .inr a) := by
  constructor
  · intro h
    obtain ⟨⟨i | a, s⟩, hx⟩ := x
    · by_cases hi : (i : ℕ) + 1 < n
      · have h1 := Option.some_injective _ ((dite_eq_left hi).symm.trans h)
        exact Or.inl ⟨i, hi, rfl, (congrArg Subtype.val h1).symm⟩
      · exact absurd (h.symm.trans (dite_eq_right hi)) (Option.some_ne_none _)
    · rcases s with j | b
      · by_cases hj : 0 < (j : ℕ)
        · have h1 := Option.some_injective _ ((dite_eq_left hj).symm.trans h)
          have h2 : (j : ℕ) - 1 + 1 = j := Nat.sub_add_cancel hj
          exact Or.inr ⟨a, ⟨j - 1, by omega⟩, by dsimp only; omega,
            congrArg (fun z : Fin n => ((.inr a, .inl z) : Row n I × Row n I)) (Fin.ext h2.symm),
            (congrArg Subtype.val h1).symm⟩
        · exact absurd (h.symm.trans (dite_eq_right hj)) (Option.some_ne_none _)
      · exact absurd h (Option.some_ne_none _).symm
  · obtain ⟨⟨r, s⟩, hx⟩ := x
    obtain ⟨c, hc⟩ := c
    rintro (⟨i, hi, h1, h2⟩ | ⟨a, i, hi, h1, h2⟩)
    · dsimp only at h1 h2
      subst h1 h2
      exact dite_eq_left hi
    · dsimp only at h1 h2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      subst h2
      have key : ∀ (j : Fin n) (hj : 0 < (j : ℕ)) (h : deg q ((.inr a : Row n I), (.inl j : Row n I)) ≤ 0)
          (h' : 0 < deg q ((.inl ⟨j - 1, by omega⟩ : Row n I), (.inr a : Row n I))),
          partner I q ⟨(.inr a, .inl j), h⟩ = some ⟨(.inl ⟨j - 1, by omega⟩, .inr a), h'⟩ :=
        fun j hj _ _ => dite_eq_left hj
      exact key ⟨i + 1, hi⟩ (Nat.succ_pos _) hx hc

variable (p) in
/-- A hatted current `Ê_x` and its ghost `c^y` belong to matrix units `E_x`, `E_y` of the same parity. So `Ê_x` and
`c^y` have opposite parities. -/
theorem partner_par {x : Neg I q} {c : Pos I q} (h : partner I q x = some c) :
    rowParity p c.1.1 + rowParity p c.1.2 = rowParity p x.1.1 + rowParity p x.1.2 := by
  obtain ⟨⟨r, s⟩, hx⟩ := x
  obtain ⟨c, hc⟩ := c
  rcases partner_eq_some_iff.mp h with ⟨i, hi, h1, h2⟩ | ⟨a, i, hi, h1, h2⟩
  · dsimp only at h1 h2
    subst h1 h2
    exact Parity.add_comm _ _
  · dsimp only at h1 h2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    subst h2
    exact Parity.add_comm _ _

/-- Different hatted currents belong to different ghosts. -/
theorem partner_injective {x y : Neg I q} {c : Pos I q} (h : partner I q x = some c) (h' : partner I q y = some c) :
    x = y := by
  obtain ⟨⟨r, s⟩, hx⟩ := x
  obtain ⟨⟨r', s'⟩, hy⟩ := y
  rcases partner_eq_some_iff.mp h with ⟨i, hi, h1, h2⟩ | ⟨a, i, hi, h1, h2⟩ <;>
    rcases partner_eq_some_iff.mp h' with ⟨i', hi', h1', h2'⟩ | ⟨a', i', hi', h1', h2'⟩ <;>
    have e := h2.symm.trans h2' <;> dsimp only at h1 h1' e
  · simp only [Prod.mk.injEq, Sum.inl.injEq, Fin.mk.injEq, Nat.add_right_cancel_iff] at e
    obtain ⟨rfl, e⟩ := e
    subst h1 h1'
    obtain rfl : i = i' := Fin.ext e
    rfl
  · simp at e
  · simp at e
  · simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact Subtype.ext (h1.trans h1'.symm)

/-- Every ghost belongs to a hatted current. -/
theorem exists_partner (c : Pos I q) : ∃ x, partner I q x = some c := by
  obtain ⟨⟨r, l | a⟩, hc⟩ := c
  · -- the ghost `c^{r,l}` for a row `l` of the block
    have h1 : (col q r : ℕ) < l := by change 0 < ((l : ℕ) : ℤ) - (col q r : ℕ) at hc; omega
    have h2 : (⟨(l : ℕ) - 1 + 1, by omega⟩ : Fin n) = l := Fin.ext (by dsimp only; omega)
    refine ⟨⟨(.inl ⟨l - 1, by omega⟩, r), ?_⟩, partner_eq_some_iff.mpr (Or.inl ⟨⟨l - 1, by omega⟩, by
      dsimp only; omega, rfl, by dsimp only; rw [h2]⟩)⟩
    change ((col q r : ℕ) : ℤ) - (((l : ℕ) - 1 : ℕ) : ℤ) ≤ 0
    omega
  · -- the ghost `c^{i,a}` for `a ∈ I`
    rcases r with i | b
    · have h1 : (i : ℕ) < q := by change 0 < ((q : ℕ) : ℤ) - (i : ℕ) at hc; omega
      have h2 : (i : ℕ) + 1 < n := by omega
      refine ⟨⟨(.inr a, .inl ⟨i + 1, h2⟩), ?_⟩, partner_eq_some_iff.mpr (Or.inr ⟨a, i, h2, rfl, rfl⟩)⟩
      change (((i : ℕ) + 1 : ℕ) : ℤ) - (q : ℕ) ≤ 0
      omega
    · exact absurd hc (lt_irrefl _ ∘ fun h => (sub_self ((q : ℕ) : ℤ)) ▸ h)

/-- The shifts of the modes are not negative, because the flow is weakly increasing. -/
theorem pairShift_nonneg (hg : IsFlow p q g) (x : Neg I q) : 0 ≤ pairShift I q g x := by
  obtain ⟨⟨i | a, s⟩, hx⟩ := x
  · by_cases hi : (i : ℕ) + 1 < n
    · have h1 := hg.mono (show i ≤ ⟨i + 1, hi⟩ from Fin.le_def.mpr (Nat.le_succ _))
      rw [show pairShift I q g ⟨(.inl i, s), hx⟩ = (g ⟨i + 1, hi⟩ : ℤ) - g i from dite_eq_left hi]
      omega
    · exact (dite_eq_right hi : pairShift I q g ⟨(.inl i, s), hx⟩ = 0).ge
  · exact le_rfl

/-! ### Pairs of creation operators -/

variable (I q g) in
/-- **The partner of a creation operator** `Ê_x₍ₘ₎` for the differential with a flow: the ghost `partner x` in the mode
`m + pairShift x`, if this mode is negative. If it is not negative, or if the hatted current `Ê_x` does not belong to a
ghost, then `Ê_x₍ₘ₎` does not have a partner. -/
def creationPartner (x : Neg I q) (m : ℤ) : Option (Pos I q × ℤ) :=
  (partner I q x).bind fun c => if m + pairShift I q g x < 0 then some (c, m + pairShift I q g x) else none

/-- The creation operators with a partner. -/
theorem creationPartner_eq_some_iff {x : Neg I q} {m : ℤ} {c : Pos I q × ℤ} : creationPartner I q g x m = some c ↔
    partner I q x = some c.1 ∧ c.2 = m + pairShift I q g x ∧ c.2 < 0 := by
  obtain ⟨c, k⟩ := c
  refine Option.bind_eq_some_iff.trans ⟨?_, ?_⟩
  · rintro ⟨c', h1, h2⟩
    split_ifs at h2 with h3
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some_injective _ h2)
    exact ⟨h1, rfl, h3⟩
  · rintro ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    subst h2
    exact ⟨c, h1, ite_eq_left h3⟩

end W1Infinity.BRST.Hook
