module

public import W1Infinity.BRST.Hook.Reduction
public import W1Infinity.BRST.LineOperators.Columns.ColumnSplit
public import W1Infinity.BRST.LineOperators.Columns.CurrentFields

import W1Infinity.BRST.LineOperators.Relabel.HookRelabel
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The fields `J`, `T`, `V` and the decomposition of the columns into two groups

The fields `J`, `T`, `V` in the Drinfeld–Sokolov reduction are explicit elements `hookField p q Ψ i` of the affine
algebra of `𝔭`. This file determines their images under the projection to two groups of columns, for `Ψ ≠ 0, 1`.

* `Hook.ColumnSplit.fieldOf_eq`: **let `G r s = 0` for all rows `r` of the first group and `s` of the second group of
  columns. Then the fields for `G` are the sum, in the sense of the coproduct formula, of the fields for the two
  groups.** Here `fieldOf` denotes the fields `J`, `T`, `V` for arbitrary vectors `G r s` in place of the hatted
  currents `Ê_rs`. The vectors `G r s` with `r` in the second and `s` in the first group do not occur in these fields.
* `Hook.ColumnSplit.map_hookField_eq_join`: the consequence for homomorphisms from the affine algebra of `𝔭`.
* `Hook.ColumnSplit.hookLevel_add`: the level for all columns is the sum of the levels for the two groups.

*Proof.* The sum of the triples of all columns is the sum for the two groups, because the coproduct formula is
associative (`Hook.joinAll_add`). In the additional term `-(1/Ψ) ∑_i Ê_{i+1,i}` of `T` only the currents with `i` and
`i + 1` in the same group contribute, and it is additive. The same holds for the additional terms of `V`, except that
the coefficients of `∂Ê_{i+1,i}` depend on the number of all columns. They differ from the coefficients for the two
groups by constants. These constants give the derivatives of the additional terms of `T` in the coproduct formula.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE LevelLimit
open Finset (range)

variable {K : Type*} [Field K] [Algebra ℚ K] {W : Type*} [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W]

namespace ColumnSplit

variable {I I₁ I₂ : Type*} [Fintype I] [Fintype I₁] [Fintype I₂] {n n₁ n₂ : ℕ} {p : I → Parity} {q : Fin n}
  {p₁ : I₁ → Parity} {q₁ : Fin n₁} {p₂ : I₂ → Parity} {q₂ : Fin n₂} (S : ColumnSplit p q p₁ q₁ p₂ q₂)

include S in
omit [Algebra ℚ K] in
/-- **The levels are additive**: the level for all columns is the sum of the levels for the two groups. -/
theorem hookLevel_add (Ψ : K) : hookLevel p n Ψ = hookLevel p₁ n₁ Ψ + hookLevel p₂ n₂ Ψ := by
  have hn : (n : K) = n₂ + n₁ := by rw [← Nat.cast_add, S.add]
  rw [hookLevel, hookLevel, hookLevel, hn, S.sdim_add]
  ring

include S in
omit [Algebra ℚ K] [Fintype I] [Fintype I₂] in
/-- The superdimension of `I₁` vanishes, or `q` is the column `q₁` of the first group. -/
private theorem sdim₁_or : sdim K p₁ = 0 ∨ (q : ℕ) = n₂ + q₁ := by
  rcases isEmpty_or_nonempty I₁ with h | ⟨⟨a⟩⟩
  · exact Or.inl (by rw [sdim, Finset.univ_eq_empty, Finset.sum_empty])
  · exact Or.inr (S.col₁ a)

include S in
omit [Algebra ℚ K] [Fintype I] [Fintype I₁] in
/-- The superdimension of `I₂` vanishes, or `q` is the column `q₂` of the second group. -/
private theorem sdim₂_or : sdim K p₂ = 0 ∨ (q : ℕ) = q₂ := by
  rcases isEmpty_or_nonempty I₂ with h | ⟨⟨a⟩⟩
  · exact Or.inl (by rw [sdim, Finset.univ_eq_empty, Finset.sum_empty])
  · exact Or.inr (S.col₂ a)

include S in
omit [Algebra ℚ K] in
/-- The levels of the columns of the first group. -/
private theorem columnLevel_inl (Ψ : K) (i : ℕ) : columnLevel p q Ψ (n₂ + i) = columnLevel p₁ q₁ Ψ i := by
  have h2 := q₂.2
  unfold columnLevel
  rw [S.sdim_add (K := K)]
  rcases S.sdim₁_or (K := K) with h | h <;> rcases S.sdim₂_or (K := K) with h' | h'
  · rw [h, h', add_zero, zero_div, sub_zero, ite_self, ite_self]
  · rw [h, zero_div, sub_zero, ite_self, ite_eq_right (by omega)]
  · rw [h', add_zero, h]
    simp only [Nat.add_left_cancel_iff]
  · omega

include S in
omit [Algebra ℚ K] in
/-- The levels of the columns of the second group. -/
private theorem columnLevel_inr (Ψ : K) {i : ℕ} (hi : i < n₂) : columnLevel p q Ψ i = columnLevel p₂ q₂ Ψ i := by
  unfold columnLevel
  rw [S.sdim_add (K := K)]
  rcases S.sdim₁_or (K := K) with h | h <;> rcases S.sdim₂_or (K := K) with h' | h'
  · rw [h, h', add_zero, zero_div, sub_zero, ite_self, ite_self]
  · rw [h, zero_add, h']
  · rw [h', zero_div, sub_zero, ite_self, ite_eq_right (by omega)]
  · have := q₂.2
    omega

section Triples

variable {Ψ : K} (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1) (G : Row n I → Row n I → W)
include h0 h1

omit [Fintype I₂] in
/-- The triples of the columns of the first group. -/
private theorem tripleOf_inl {i : ℕ} (hi : i < n₁) : tripleOf p q Ψ G (n₂ + i) =
    tripleOf p₁ q₁ Ψ (fun a b => G (S.rows (.inl a)) (S.rows (.inl b))) i := by
  have hi' : n₂ + i < n := by have := S.add; omega
  have hq₂ := q₂.2
  rcases isEmpty_or_nonempty I₁ with h | ⟨⟨a₀⟩⟩
  · rw [tripleOf_of_isEmpty p₁ q₁ _ h0 h1 hi]
    rcases isEmpty_or_nonempty I₂ with h' | ⟨⟨b₀⟩⟩
    · have : IsEmpty I := S.inner.symm.isEmpty
      exact tripleOf_of_isEmpty p q _ h0 h1 hi'
    · exact tripleOf_of_ne p q _ hi' (by have := S.col₂ b₀; omega)
  · have hq := S.col₁ a₀
    have : IsEmpty I₂ := ⟨fun b => by have := S.col₂ b; omega⟩
    by_cases h : i = q₁
    · subst h
      rw [tripleOf, ite_eq_left hq.symm, tripleOf, ite_eq_left rfl]
      refine (blockTriple_comp_equiv ((Equiv.sumEmpty I₁ I₂).symm.trans S.inner) (fun a => (S.par₁ a).symm) Ψ
        _).symm.trans ?_
      have e : ∀ o : Option I₁, blockRow q (o.map ((Equiv.sumEmpty I₁ I₂).symm.trans S.inner)) =
          S.rows (.inl (blockRow q₁ o)) := fun o => by
        rcases o with _ | a
        · exact congrArg Sum.inl (Fin.ext hq)
        · rfl
      simp only [e]
    · rw [tripleOf_of_ne p q _ hi' (by omega), tripleOf_of_ne p₁ q₁ _ hi h]
      rfl

omit [Fintype I₁] in
/-- The triples of the columns of the second group. -/
private theorem tripleOf_inr {i : ℕ} (hi : i < n₂) : tripleOf p q Ψ G i =
    tripleOf p₂ q₂ Ψ (fun a b => G (S.rows (.inr a)) (S.rows (.inr b))) i := by
  have hi' : i < n := by have := S.add; omega
  have hq₂ := q₂.2
  rcases isEmpty_or_nonempty I₂ with h | ⟨⟨b₀⟩⟩
  · rw [tripleOf_of_isEmpty p₂ q₂ _ h0 h1 hi]
    rcases isEmpty_or_nonempty I₁ with h' | ⟨⟨a₀⟩⟩
    · have : IsEmpty I := S.inner.symm.isEmpty
      exact tripleOf_of_isEmpty p q _ h0 h1 hi'
    · exact tripleOf_of_ne p q _ hi' (by have := S.col₁ a₀; omega)
  · have hq := S.col₂ b₀
    have : IsEmpty I₁ := ⟨fun a => by have := S.col₁ a; omega⟩
    by_cases h : i = q₂
    · subst h
      rw [tripleOf, ite_eq_left hq.symm, tripleOf, ite_eq_left rfl]
      refine (blockTriple_comp_equiv ((Equiv.emptySum I₁ I₂).symm.trans S.inner) (fun a => (S.par₂ a).symm) Ψ
        _).symm.trans ?_
      have e : ∀ o : Option I₂, blockRow q (o.map ((Equiv.emptySum I₁ I₂).symm.trans S.inner)) =
          S.rows (.inr (blockRow q₂ o)) := fun o => by
        rcases o with _ | a
        · exact congrArg Sum.inl (Fin.ext hq)
        · rfl
      simp only [e]
    · rw [tripleOf_of_ne p q _ hi' (by omega), tripleOf_of_ne p₂ q₂ _ hi h]
      rfl

/-- **The sum of the triples of all columns** is the sum of the triples of the two groups. -/
private theorem joinAll_eq : joinAll (-(Ψ * (Ψ - 1))) (columnLevel p q Ψ) (tripleOf p q Ψ G) n =
    join (-(Ψ * (Ψ - 1))) (hookLevel p₁ n₁ Ψ) (hookLevel p₂ n₂ Ψ)
      (joinAll (-(Ψ * (Ψ - 1))) (columnLevel p₁ q₁ Ψ)
        (tripleOf p₁ q₁ Ψ fun a b => G (S.rows (.inl a)) (S.rows (.inl b))) n₁)
      (joinAll (-(Ψ * (Ψ - 1))) (columnLevel p₂ q₂ Ψ)
        (tripleOf p₂ q₂ Ψ fun a b => G (S.rows (.inr a)) (S.rows (.inr b))) n₂) := by
  have e₁ : ∑ i ∈ range n₁, columnLevel p q Ψ (n₂ + i) = hookLevel p₁ n₁ Ψ := by
    simp only [S.columnLevel_inl]
    rw [sum_columnLevel, ite_eq_left q₁.2]
    rfl
  have e₂ : ∑ i ∈ range n₂, columnLevel p q Ψ i = hookLevel p₂ n₂ Ψ := by
    rw [Finset.sum_congr rfl fun i hi => S.columnLevel_inr Ψ (Finset.mem_range.mp hi), sum_columnLevel,
      ite_eq_left q₂.2]
    rfl
  have e := joinAll_add (-(Ψ * (Ψ - 1))) (columnLevel p q Ψ) (tripleOf p q Ψ G) n₂ n₁
  rw [S.add, e₁, e₂] at e
  rw [e]
  refine congrArg₂ (join _ _ _)
    (joinAll_congr₂ (fun i _ => S.columnLevel_inl Ψ i) fun i hi => S.tripleOf_inl h0 h1 G hi)
    (joinAll_congr₂ (fun i hi => S.columnLevel_inr Ψ hi) fun i hi => S.tripleOf_inr h0 h1 G hi)

end Triples

section Lift

variable {G : Row n I → Row n I → W} (hG₁ : ∀ a b, G (S.rows (.inl a)) (S.rows (.inr b)) = 0)

include S in
omit [Fintype I] [Fintype I₁] [Fintype I₂] [Field K] [Algebra ℚ K] in
/-- A sum over all columns is the sum over the two groups. -/
private theorem sum_columns_eq {M : Type*} [AddCommMonoid M] (F : ℕ → M) :
    ∑ i ∈ range n, F i = ∑ i ∈ range n₁, F (n₂ + i) + ∑ i ∈ range n₂, F i := by
  rw [← S.add, Finset.sum_range_add, add_comm]

omit [Fintype I] [Fintype I₁] [Fintype I₂] in
/-- The currents of two rows of the first group. -/
private theorem rowC_inl (i j : ℕ) :
    rowC G (n₂ + i) (n₂ + j) = rowC (fun a b => G (S.rows (.inl a)) (S.rows (.inl b))) i j := by
  have := S.add
  unfold rowC
  by_cases h : i < n₁ ∧ j < n₁
  · rw [dite_eq_left h, dite_eq_left ⟨by omega, by omega⟩]
    rfl
  · rw [dite_eq_right h, dite_eq_right (by omega)]

omit [Fintype I] [Fintype I₁] [Fintype I₂] in
include hG₁ in
/-- The currents with the second row in the second group. -/
private theorem rowC_inr (i : ℕ) {j : ℕ} (hj : j < n₂) :
    rowC G i j = rowC (fun a b => G (S.rows (.inr a)) (S.rows (.inr b))) i j := by
  have hn := S.add
  unfold rowC
  by_cases hi : i < n₂
  · have h1 : i < n ∧ j < n := ⟨by omega, by omega⟩
    have h2 : i < n₂ ∧ j < n₂ := ⟨hi, hj⟩
    rw [dite_eq_left h1, dite_eq_left h2]
    rfl
  · have h2 : ¬ (i < n₂ ∧ j < n₂) := fun h => hi h.1
    rw [dite_eq_right h2]
    by_cases hi' : i < n
    · have h1 : i < n ∧ j < n := ⟨hi', by omega⟩
      rw [dite_eq_left h1]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hi)
      exact hG₁ (.inl ⟨k, by omega⟩) (.inl ⟨j, hj⟩)
    · have h1 : ¬ (i < n ∧ j < n) := fun h => hi' h.1
      rw [dite_eq_right h1]

omit [Fintype I] [Fintype I₁] [Fintype I₂] in
/-- The currents of a row of the block and a row of `I₁`. -/
private theorem rowR_inl (i : ℕ) (a : I₁) : rowR G (n₂ + i) (S.inner (.inl a)) =
    rowR (fun a b => G (S.rows (.inl a)) (S.rows (.inl b))) i a := by
  have := S.add
  unfold rowR
  by_cases h : i < n₁
  · rw [dite_eq_left h, dite_eq_left (by omega)]
    rfl
  · rw [dite_eq_right h, dite_eq_right (by omega)]

omit [Fintype I] [Fintype I₁] [Fintype I₂] in
include hG₁ in
/-- The currents of a row of the block and a row of `I₂`. -/
private theorem rowR_inr (i : ℕ) (a : I₂) : rowR G i (S.inner (.inr a)) =
    rowR (fun a b => G (S.rows (.inr a)) (S.rows (.inr b))) i a := by
  have hn := S.add
  unfold rowR
  by_cases hi : i < n₂
  · rw [dite_eq_left hi, dite_eq_left (by omega)]
    rfl
  · rw [dite_eq_right hi]
    by_cases hi' : i < n
    · rw [dite_eq_left hi']
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hi)
      exact hG₁ (.inl ⟨k, by omega⟩) (.inr a)
    · rw [dite_eq_right hi']

omit [Fintype I] [Fintype I₁] [Fintype I₂] in
/-- The currents of a row of `I₁` and a row of the block in the first group. -/
private theorem rowL_inl (a : I₁) (i : ℕ) : rowL G (S.inner (.inl a)) (n₂ + i) =
    rowL (fun a b => G (S.rows (.inl a)) (S.rows (.inl b))) a i := by
  have := S.add
  unfold rowL
  by_cases h : i < n₁
  · rw [dite_eq_left h, dite_eq_left (by omega)]
    rfl
  · rw [dite_eq_right h, dite_eq_right (by omega)]

omit [Fintype I] [Fintype I₁] [Fintype I₂] in
include hG₁ in
/-- The currents of a row of `I₁` and a row of the block in the second group. -/
private theorem rowL_inl_eq_zero (a : I₁) {i : ℕ} (hi : i < n₂) : rowL G (S.inner (.inl a)) i = 0 := by
  have := S.add
  rw [rowL, dite_eq_left (by omega)]
  exact hG₁ (.inr a) (.inl ⟨i, hi⟩)

omit [Fintype I] [Fintype I₁] [Fintype I₂] in
/-- The currents of a row of `I₂` and a row of the block in the second group. -/
private theorem rowL_inr (a : I₂) {i : ℕ} (hi : i < n₂) : rowL G (S.inner (.inr a)) i =
    rowL (fun a b => G (S.rows (.inr a)) (S.rows (.inr b))) a i := by
  have := S.add
  unfold rowL
  rw [dite_eq_left hi, dite_eq_left (by omega)]
  rfl

include hG₁ in
omit [Algebra ℚ K] [VertexSuperAlgebra K W] [Fintype I] [Fintype I₁] [Fintype I₂] in
/-- The additional term in `T` is additive. -/
private theorem liftTOf_eq (Ψ : K) : liftTOf Ψ G =
    liftTOf Ψ (fun a b => G (S.rows (.inl a)) (S.rows (.inl b))) +
      liftTOf Ψ fun a b => G (S.rows (.inr a)) (S.rows (.inr b)) := by
  simp only [liftTOf]
  rw [S.sum_columns_eq, smul_add, Finset.sum_congr rfl fun i hi => S.rowC_inr hG₁ (i + 1) (Finset.mem_range.mp hi)]
  simp only [Nat.add_assoc, S.rowC_inl]

include S in
/-- The coefficients in `-ΨV` for the columns of the first group. -/
private theorem liftCoeff_inl (Ψ : K) (i : ℕ) : liftCoeff p q Ψ (n₂ + i) =
    liftCoeff p₁ q₁ Ψ i + 1 / 2 * ((Ψ - 1) * n₂ - sdim K p₂) := by
  have : CharZero K := algebraRat.charZero K
  have h2 := q₂.2
  have hn : (n : K) = n₂ + n₁ := by exact_mod_cast S.add.symm
  unfold liftCoeff
  rw [S.sdim_add (K := K), hn]
  push_cast
  rcases S.sdim₁_or (K := K) with h | h <;> rcases S.sdim₂_or (K := K) with h' | h'
  · rw [h, h']; ring
  · rw [h, ite_eq_left (by omega : (q : ℕ) < n₂ + i)]; ring
  · rw [h', h]
    simp only [Nat.add_lt_add_iff_left]
    ring
  · omega

include S in
/-- The coefficients in `-ΨV` for the columns of the second group. -/
private theorem liftCoeff_inr (Ψ : K) {i : ℕ} (hi : i < n₂) : liftCoeff p q Ψ i =
    liftCoeff p₂ q₂ Ψ i - 1 / 2 * ((Ψ - 1) * n₁ - sdim K p₁) := by
  have : CharZero K := algebraRat.charZero K
  have h2 := q₂.2
  have hn : (n : K) = n₂ + n₁ := by exact_mod_cast S.add.symm
  unfold liftCoeff
  rw [S.sdim_add (K := K), hn]
  rcases S.sdim₁_or (K := K) with h | h <;> rcases S.sdim₂_or (K := K) with h' | h'
  · rw [h, h']; ring
  · rw [h, h']; ring
  · rw [h', ite_eq_right (by omega : ¬ (q : ℕ) < i)]; ring
  · omega

include hG₁ in
/-- **The additional terms in `V`.** They are additive up to derivatives of the additional terms in `T`. -/
private theorem liftVOf_eq (Ψ : K) : liftVOf p q Ψ G =
    liftVOf p₁ q₁ Ψ (fun a b => G (S.rows (.inl a)) (S.rows (.inl b))) +
      liftVOf p₂ q₂ Ψ (fun a b => G (S.rows (.inr a)) (S.rows (.inr b))) +
      (1 / 2 * ((Ψ - 1) * n₂ - sdim K p₂)) •
        T (𝕜 := K) (liftTOf Ψ fun a b => G (S.rows (.inl a)) (S.rows (.inl b))) -
      (1 / 2 * ((Ψ - 1) * n₁ - sdim K p₁)) •
        T (𝕜 := K) (liftTOf Ψ fun a b => G (S.rows (.inr a)) (S.rows (.inr b))) := by
  have hq₂ := q₂.2
  set G₁ : Row n₁ I₁ → Row n₁ I₁ → W := fun a b => G (S.rows (.inl a)) (S.rows (.inl b)) with hG1
  set G₂ : Row n₂ I₂ → Row n₂ I₂ → W := fun a b => G (S.rows (.inr a)) (S.rows (.inr b)) with hG2
  have hC₁ : ∀ i j, rowC G (n₂ + i) (n₂ + j) = rowC G₁ i j := S.rowC_inl
  have hC₂ : ∀ i j, j < n₂ → rowC G i j = rowC G₂ i j := fun i j hj => S.rowC_inr hG₁ i hj
  have e1 : ∑ i ∈ range n, rowC G (i + 2) i =
      ∑ i ∈ range n₁, rowC G₁ (i + 2) i + ∑ i ∈ range n₂, rowC G₂ (i + 2) i := by
    rw [S.sum_columns_eq]
    simp only [Nat.add_assoc, hC₁]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun i hi => hC₂ _ _ (Finset.mem_range.mp hi))
  have e2 : ∑ i ∈ range n, prod (𝕜 := K) (-1) (rowC G (i + 1) i) (rowC G i i + rowC G (i + 1) (i + 1)) =
      ∑ i ∈ range n₁, prod (𝕜 := K) (-1) (rowC G₁ (i + 1) i) (rowC G₁ i i + rowC G₁ (i + 1) (i + 1)) +
        ∑ i ∈ range n₂, prod (𝕜 := K) (-1) (rowC G₂ (i + 1) i) (rowC G₂ i i + rowC G₂ (i + 1) (i + 1)) := by
    rw [S.sum_columns_eq]
    simp only [Nat.add_assoc, hC₁]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun i hi => ?_)
    have hi := Finset.mem_range.mp hi
    rw [hC₂ _ _ hi, hC₂ _ _ hi]
    by_cases h : i + 1 < n₂
    · rw [hC₂ _ _ h]
    · have h1 : rowC G₂ (i + 1) i = 0 := dite_eq_right fun h2 => h h2.1
      rw [h1, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
  have e3 : ∑ a, sgn K (p a) • ((if (q : ℕ) = 0 then 0 else prod (𝕜 := K) (-1) (rowR G q a) (rowL G a (q - 1))) +
      prod (𝕜 := K) (-1) (rowR G (q + 1) a) (rowL G a q)) =
      ∑ a, sgn K (p₁ a) • ((if (q₁ : ℕ) = 0 then 0 else
        prod (𝕜 := K) (-1) (rowR G₁ q₁ a) (rowL G₁ a (q₁ - 1))) +
          prod (𝕜 := K) (-1) (rowR G₁ (q₁ + 1) a) (rowL G₁ a q₁)) +
      ∑ a, sgn K (p₂ a) • ((if (q₂ : ℕ) = 0 then 0 else
        prod (𝕜 := K) (-1) (rowR G₂ q₂ a) (rowL G₂ a (q₂ - 1))) +
          prod (𝕜 := K) (-1) (rowR G₂ (q₂ + 1) a) (rowL G₂ a q₂)) := by
    rw [← S.inner.sum_comp, Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ => ?_) (Finset.sum_congr rfl fun a _ => ?_)
    · have hq := S.col₁ a
      rw [S.par₁, hq, Nat.add_assoc, S.rowR_inl, S.rowR_inl, S.rowL_inl]
      refine congrArg (fun v => sgn K (p₁ a) • (v + _)) ?_
      by_cases h : (q₁ : ℕ) = 0
      · rw [ite_eq_left h, S.rowL_inl_eq_zero hG₁ a (by omega), map_zero, ite_self]
      · rw [ite_eq_right h, ite_eq_right (by omega), Nat.add_sub_assoc (by omega), S.rowL_inl]
    · have hq := S.col₂ a
      rw [S.par₂, hq, S.rowR_inr hG₁, S.rowR_inr hG₁, S.rowL_inr a hq₂, S.rowL_inr a (by omega)]
  have e4 : ∑ i ∈ range n, liftCoeff p q Ψ i • T (𝕜 := K) (rowC G (i + 1) i) =
      (∑ i ∈ range n₁, liftCoeff p₁ q₁ Ψ i • T (𝕜 := K) (rowC G₁ (i + 1) i) +
        (1 / 2 * ((Ψ - 1) * n₂ - sdim K p₂)) • ∑ i ∈ range n₁, T (𝕜 := K) (rowC G₁ (i + 1) i)) +
      (∑ i ∈ range n₂, liftCoeff p₂ q₂ Ψ i • T (𝕜 := K) (rowC G₂ (i + 1) i) -
        (1 / 2 * ((Ψ - 1) * n₁ - sdim K p₁)) • ∑ i ∈ range n₂, T (𝕜 := K) (rowC G₂ (i + 1) i)) := by
    rw [S.sum_columns_eq, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun i hi => ?_)
    · rw [S.liftCoeff_inl Ψ i, Nat.add_assoc, hC₁, add_smul]
    · rw [S.liftCoeff_inr Ψ (Finset.mem_range.mp hi), hC₂ _ _ (Finset.mem_range.mp hi), sub_smul]
  rw [liftVOf, e1, e2, e3, e4, liftVOf, liftVOf, liftTOf, liftTOf, map_smul, map_smul, map_sum, map_sum]
  module

end Lift

/-! ### The fields -/

section Result

variable {Ψ : K} (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1)
include h0 h1

/-- **The fields `J`, `T`, `V` for block diagonal currents.** Let `Ψ ≠ 0, 1`, and let `G r s = 0` for all rows `r` of
the first group and `s` of the second group of columns. Then the fields for the currents `G` are the sum, in the sense
of the coproduct formula, of the fields for the currents of the two groups. -/
theorem fieldOf_eq {G : Row n I → Row n I → W} (hG₁ : ∀ a b, G (S.rows (.inl a)) (S.rows (.inr b)) = 0) :
    fieldOf p q Ψ G = join (-(Ψ * (Ψ - 1))) (hookLevel p₁ n₁ Ψ) (hookLevel p₂ n₂ Ψ)
      (fieldOf p₁ q₁ Ψ fun a b => G (S.rows (.inl a)) (S.rows (.inl b)))
      (fieldOf p₂ q₂ Ψ fun a b => G (S.rows (.inr a)) (S.rows (.inr b))) := by
  have : CharZero K := algebraRat.charZero K
  have h2 : Ψ - 1 ≠ 0 := sub_ne_zero.mpr h1
  -- the levels of the two groups in the coproduct formula
  have hl : ∀ d m : K, oneHalf K * -(Ψ * (Ψ - 1)) * (m * Ψ⁻¹ - d / (Ψ * (Ψ - 1))) =
      -(1 / 2 * ((Ψ - 1) * m - d)) := fun d m => by
    rw [oneHalf, map_div₀, map_one, map_ofNat]
    field_simp
  rw [fieldOf, fieldOf, fieldOf, join_add_vec, S.joinAll_eq h0 h1, S.liftTOf_eq hG₁, S.liftVOf_eq hG₁, hookLevel,
    hookLevel, hl, hl]
  refine congrArg₂ (· + ·) rfl (funext fun i => ?_)
  fin_cases i
  · rfl
  · rfl
  · simp only [Fin.reduceFinMk, Matrix.cons_val]
    module

variable [DecidableEq I] [DecidableEq I₁] [DecidableEq I₂]

/-- **The images of `J`, `T`, `V` under a projection to two groups of columns.** Let `Ψ ≠ 0, 1`. Let `f` be a
homomorphism from the affine algebra of `𝔭` that maps the hatted currents of the two groups to their images under
homomorphisms `f₁`, `f₂` from the affine algebras of `𝔭₁` and `𝔭₂`, and the other hatted currents to zero. Then the
images of `J`, `T`, `V` under `f` are the sum, in the sense of the coproduct formula, of the images under `f₁` and `f₂`
of the fields `J`, `T`, `V` for the two groups. -/
theorem map_hookField_eq_join {f : VertexAlgHom K (NegAlgebra p q Ψ) W} {f₁ : VertexAlgHom K (NegAlgebra p₁ q₁ Ψ) W}
    {f₂ : VertexAlgHom K (NegAlgebra p₂ q₂ Ψ) W}
    (hf₁ : ∀ a b, f (neg p q Ψ (S.rows (.inl a)) (S.rows (.inl b))) = f₁ (neg p₁ q₁ Ψ a b))
    (hf₂ : ∀ a b, f (neg p q Ψ (S.rows (.inr a)) (S.rows (.inr b))) = f₂ (neg p₂ q₂ Ψ a b))
    (hf : ∀ a b, f (neg p q Ψ (S.rows (.inl a)) (S.rows (.inr b))) = 0) (i : Fin 3) :
    f (hookField p q Ψ i) = join (-(Ψ * (Ψ - 1))) (hookLevel p₁ n₁ Ψ) (hookLevel p₂ n₂ Ψ)
      (fun j => f₁ (hookField p₁ q₁ Ψ j)) (fun j => f₂ (hookField p₂ q₂ Ψ j)) i := by
  rw [map_hookField_eq_fieldOf, S.fieldOf_eq h0 h1 hf]
  simp only [hf₁, hf₂]
  exact congrArg₂ (fun t t' => join _ _ _ t t' i) (funext fun j => (map_hookField_eq_fieldOf p₁ q₁ Ψ f₁ j).symm)
    (funext fun j => (map_hookField_eq_fieldOf p₂ q₂ Ψ f₂ j).symm)

end Result

end ColumnSplit

end W1Infinity.BRST.Hook
