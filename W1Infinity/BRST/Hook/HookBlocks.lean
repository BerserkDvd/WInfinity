module

public import W1Infinity.BRST.Hook.ExtRank

/-!
# Blocks of the hatted currents

The theorem on leading parts (`exists_leading`) needs a division of the generators into blocks. The block `0` consists
of the currents `Ê_ab`, `a, b ∈ I`, of `𝔤𝔩(M|L)`. Every other block of hatted currents consists of the currents
`Ê_ai`, `a ∈ I`, for a fixed row `i` of the block `𝔤𝔩(n)`, or of the currents `Ê_ia` for a fixed `i`, or of one
current `Ê_ij`. The ghosts are one more block.

* `negKind q`, `extKind q`: the numbers of the blocks for the algebra of the hatted currents, and for the algebra of the
  hatted currents and the ghosts.
* `negOPE_blocks`, `extOPE_blocks`: the brackets with the currents of `𝔤𝔩(M|L)` preserve the blocks, and the brackets
  between two generators of one of the other blocks vanish.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook.CosetBound

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE

variable {K : Type*} [Field K] {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (p : I → Parity) (q : Fin n) (Ψ : K)

/-! ### The numbers of the blocks -/

section Kind

omit [Fintype I] [DecidableEq I]

/-- The number `i + 1` for the row `i` of the block, and `0` for the rows of `I`. -/
def rowCode : Row n I → ℕ := Sum.elim (fun i => i + 1) fun _ => 0

/-- Two rows with the same number different from `0` are equal. -/
private theorem rowCode_inj {r s : Row n I} (h : rowCode r = rowCode s) (h0 : rowCode r ≠ 0) : r = s := by
  rcases r with i | a <;> rcases s with j | b
  · exact congrArg _ (Fin.ext (Nat.succ_injective h))
  · exact absurd h (Nat.succ_ne_zero _)
  · exact absurd rfl h0
  · exact absurd rfl h0

/-- The number of the block of a hatted current. The currents of `𝔤𝔩(M|L)` form the block `0`. -/
def negKind (x : Neg I q) : ℕ := Nat.pair (rowCode x.1.1) (rowCode x.1.2)

/-- The number of the block of a hatted current or of a ghost. The ghosts form the block `1`. -/
def extKind : Neg I q ⊕ Pos I q → ℕ := Sum.elim (fun x => 2 * negKind q x) fun _ => 1

/-- The block `0` consists of the currents of `𝔤𝔩(M|L)`. -/
theorem negKind_eq_zero {x : Neg I q} : negKind q x = 0 ↔ rowCode x.1.1 = 0 ∧ rowCode x.1.2 = 0 :=
  (Nat.pair_eq_pair (a := rowCode x.1.1) (b := rowCode x.1.2) (c := 0) (d := 0))

end Kind

/-! ### The brackets -/

/-- The brackets with the currents of `𝔤𝔩(M|L)` preserve the blocks. -/
private theorem negKind_of_mem {a b c : Neg I q} (ha : negKind q a = 0) (hc : c ∈ ((negOPE p q Ψ).lin a b).support) :
    negKind q c = negKind q b := by
  obtain ⟨h1, h2⟩ := (negKind_eq_zero q).mp ha
  have h := Finsupp.mem_support_iff.mp hc
  have hc' : c.1 ∈ (glBracket (R := K) (rowParity (n := n) p) a.1 b.1).support := Finsupp.mem_support_iff.mpr h
  unfold negKind
  rcases mem_support_glBracket hc' with ⟨e, hc⟩ | ⟨e, hc⟩
  · rw [hc, ← e, h2]
    exact congrArg (Nat.pair · _) h1
  · rw [hc, e, h1]
    exact congrArg (Nat.pair _) h2

/-- The brackets between two hatted currents of the same block vanish, except for the block `0`. -/
private theorem negOPE_lin_eq_zero {a b : Neg I q} (hab : negKind q a = negKind q b) (ha : negKind q a ≠ 0) :
    (negOPE p q Ψ).lin a b = 0 := by
  obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp hab
  have h0 : ¬(rowCode a.1.1 = 0 ∧ rowCode a.1.2 = 0) := fun h => ha ((negKind_eq_zero q).mpr h)
  suffices h : glBracket (R := K) (rowParity (n := n) p) a.1 b.1 = 0 by
    change (glBracket (rowParity (n := n) p) a.1 b.1).subtypeDomain _ = 0
    rw [h, Finsupp.subtypeDomain_zero]
  by_cases e1 : a.1.2 = b.1.1
  · -- all rows are equal
    have h3 : rowCode a.1.1 = rowCode a.1.2 := by rw [h1, e1]
    have h4 : rowCode a.1.1 ≠ 0 := fun h => h0 ⟨h, h3 ▸ h⟩
    have e2 : a.1.1 = a.1.2 := rowCode_inj h3 h4
    have e3 : a.1.2 = b.1.2 := rowCode_inj h2 (h3 ▸ h4)
    rw [glBracket, ← e1, ← e3, e2, Parity.add_self, Parity.koszulSign_even_left, one_smul, sub_self]
  · have e2 : ¬b.1.2 = a.1.1 := fun e => by
      have h3 : rowCode a.1.2 = rowCode b.1.1 := by rw [h2, e, h1]
      exact e1 (rowCode_inj h3 fun h => h0 ⟨by rw [h1, ← h3, h], h⟩)
    rw [glBracket, ite_eq_right e1, ite_eq_right e2, smul_zero, sub_zero]

/-- **The blocks of the hatted currents.** -/
theorem negOPE_blocks : Blocks (negOPE p q Ψ) (commOPE K (negOPE p q Ψ).par) (negKind q) id where
  bracket _ _ ha _ hc := negKind_of_mem p q Ψ ha hc
  abelian _ _ hab ha := negOPE_lin_eq_zero p q Ψ hab ha
  free _ _ := rfl
  par _ _ := rfl
  neg _ h _ := h
  inj := Function.injective_id.injOn

/-- **The blocks of the hatted currents and the ghosts.** -/
theorem extOPE_blocks : Blocks (extOPE p q Ψ) (commOPE K (extOPE p q Ψ).par) (extKind q) id where
  bracket a b ha c hc := by
    classical
    rcases a with x | a
    · have hx : negKind q x = 0 := by
        have h : 2 * negKind q x = 0 := ha
        omega
      rcases b with y | b
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
        exact congrArg (2 * ·) (negKind_of_mem p q Ψ hx hz)
      · obtain ⟨_, _, _, _, h, _⟩ | ⟨_, _, i, _, rfl, _⟩ := ext_lin_support p q Ψ hc
        · exact absurd h (by simp)
        · rfl
    · exact absurd ha one_ne_zero
  abelian a b hab ha := by
    rcases a with x | a <;> rcases b with y | b
    · have h1 : 2 * negKind q x = 2 * negKind q y := hab
      have h2 : 2 * negKind q x ≠ 0 := ha
      exact (congrArg (Finsupp.mapDomain Sum.inl) (negOPE_lin_eq_zero p q Ψ (a := x) (b := y) (by omega)
        (by omega))).trans Finsupp.mapDomain_zero
    · have h : 2 * negKind q x = 1 := hab
      omega
    · have h : 1 = 2 * negKind q y := hab
      omega
    · rfl
  free _ _ := rfl
  par _ _ := rfl
  neg _ h _ := h
  inj := Function.injective_id.injOn

/-! ### The currents of `𝔤𝔩(M|L)` are closed -/

/-- The differential annihilates the generators of the block `0`. -/
theorem extDiff_zero [Algebra ℚ K] {x : Neg I q} (hx : negKind q x = 0) :
    extDiff p q Ψ (Voa.gen (extOPE p q Ψ) (.inl x)) = 0 := by
  obtain ⟨⟨i | a, j | b⟩, h⟩ := x
  · exact absurd ((negKind_eq_zero q).mp hx).1 (Nat.succ_ne_zero _)
  · exact absurd ((negKind_eq_zero q).mp hx).1 (Nat.succ_ne_zero _)
  · exact absurd ((negKind_eq_zero q).mp hx).2 (Nat.succ_ne_zero _)
  · exact extDiff_inner p q Ψ h

end W1Infinity.BRST.Hook.CosetBound
