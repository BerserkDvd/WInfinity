module

public import Mathlib.Combinatorics.Young.YoungDiagram
public import W1Infinity.Boxes.SkewPartition

import Mathlib.Order.WellQuasiOrder
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Box divisors and three asymptotic Young diagrams

The orders of the poles on the diagonals of a box set can be represented by two finite multisets
of boxes (`BoxSet.exists_hasBoxDivisor`). The proof uses the additivity of the orders under union
and intersection (`BoxSet.pole_inf_add_pole_sup`), which follows by taking the maximum and minimum
of the depths. This describes the three asymptotic Young diagrams before assigning weights to boxes.
The rational function of a box set is treated in `W1Infinity.Boxes.Legs`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

namespace BoxSet

variable {S S' : BoxSet} {a b c : Box}

/-! ### The three directions in cyclic order -/

/-- A statement about all directions, with the directions in the order `i`, `i + 1`, `i + 2`. -/
theorem forall_fin_three (i : Fin 3) {p : Fin 3 → Prop} : (∀ l, p l) ↔ p i ∧ p (i + 1) ∧ p (i + 2) := by
  fin_cases i <;> simp [Fin.forall_fin_succ] <;> tauto

/-- A statement about one of the directions, with the directions in the order `i`, `i + 1`, `i + 2`. -/
theorem exists_fin_three (i : Fin 3) {p : Fin 3 → Prop} : (∃ l, p l) ↔ p i ∨ p (i + 1) ∨ p (i + 2) := by
  fin_cases i <;> simp [Fin.exists_fin_succ] <;> tauto

/-- Sums of the numbers `i`, `1`, `2` modulo three. -/
theorem fin_three_add (i : Fin 3) : i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i ∧ i + 2 + 1 = i ∧ i + 2 + 2 = i + 1 ∧
    i + 1 ≠ i ∧ i + 2 ≠ i ∧ i + 2 ≠ i + 1 := by decide +revert

/-! ### Unions and intersections -/

/-- The depth of `b` is at least `-min(b₁, b₂, b₃)`. -/
theorem neg_minCoord_le_depth (S : BoxSet) (b : Box) : -(b.minCoord : ℤ) ≤ S.depth b := by
  obtain ⟨i, hi⟩ := b.exists_eq_minCoord
  exact hi ▸ S.neg_le_depth b i

/-- The depth is determined by `mem_iff_lt_depth`: let `d ≥ -min(b₁, b₂, b₃)`. If a box `b + k·(1,1,1)` belongs to `S`
if and only if `k < d`, then `d` is the depth of `b`. -/
theorem depth_eq_of_mem_iff {d : ℤ} (hd : -(b.minCoord : ℤ) ≤ d)
    (h : ∀ (c : Box) (k : ℤ), (∀ i, (c i : ℤ) = b i + k) → (c ∈ S.boxes ↔ k < d)) : S.depth b = d := by
  have key : ∀ k : ℤ, -(b.minCoord : ℤ) ≤ k → (k < S.depth b ↔ k < d) := fun k hk => by
    have hc : ∀ i, (((b i + k).toNat : ℕ) : ℤ) = b i + k := fun i =>
      Int.toNat_of_nonneg (by have := b.minCoord_le i; omega)
    rw [← S.mem_iff_lt_depth hc, h _ k hc]
  have h1 := key d hd
  have h2 := key (S.depth b) (S.neg_minCoord_le_depth b)
  omega

/-- The union `S ∪ S'`. -/
instance : Max BoxSet := ⟨fun S S' => ⟨S.boxes ∪ S'.boxes, S.isLowerSet.union S'.isLowerSet, fun b => by
  obtain ⟨k, hk⟩ := S.exists_notMem b
  obtain ⟨k', hk'⟩ := S'.exists_notMem b
  refine ⟨k + k', fun h => ?_⟩
  rcases h with h | h
  exacts [hk (S.isLowerSet (fun i => by simp) h), hk' (S'.isLowerSet (fun i => by simp) h)]⟩⟩

/-- The intersection `S ∩ S'`. -/
instance : Min BoxSet := ⟨fun S S' => ⟨S.boxes ∩ S'.boxes, S.isLowerSet.inter S'.isLowerSet, fun b =>
  (S.exists_notMem b).imp fun _ h h' => h h'.1⟩⟩

/-- The sets of boxes form a distributive lattice. -/
instance : DistribLattice BoxSet :=
  Function.Injective.distribLattice boxes (fun _ _ => BoxSet.ext) .rfl .rfl (fun _ _ => rfl) fun _ _ => rfl

/-- The depth with respect to the intersection is the smaller one of the two depths. -/
theorem depth_inf (S S' : BoxSet) (b : Box) : (S ⊓ S').depth b = min (S.depth b) (S'.depth b) :=
  depth_eq_of_mem_iff (le_min (S.neg_minCoord_le_depth b) (S'.neg_minCoord_le_depth b)) fun c k hc => by
    rw [lt_min_iff, ← S.mem_iff_lt_depth hc, ← S'.mem_iff_lt_depth hc]
    rfl

/-- The depth with respect to the union is the larger one of the two depths. -/
theorem depth_sup (S S' : BoxSet) (b : Box) : (S ⊔ S').depth b = max (S.depth b) (S'.depth b) :=
  depth_eq_of_mem_iff ((S.neg_minCoord_le_depth b).trans (le_max_left _ _)) fun c k hc => by
    rw [lt_max_iff, ← S.mem_iff_lt_depth hc, ← S'.mem_iff_lt_depth hc]
    rfl

/-- **The order of the pole is additive**: `pole(S ∩ S') + pole(S ∪ S') = pole(S) + pole(S')`. -/
theorem pole_inf_add_pole_sup (S S' : BoxSet) (b : Box) :
    (S ⊓ S').pole b + (S ⊔ S').pole b = S.pole b + S'.pole b := by
  have h : ∀ c, (S ⊓ S').depth c = S.depth c + S'.depth c - (S ⊔ S').depth c := fun c => by
    rw [depth_inf, depth_sup, ← min_add_max, add_sub_cancel_right]
  simp only [pole, h, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- The largest set of boxes that does not contain the box `a`: all boxes `b` except those with `b ≥ a`. -/
def avoiding (a : Box) : BoxSet where
  boxes := {b | ¬a ≤ b}
  isLowerSet := fun _ _ h hb ha => hb (ha.trans h)
  exists_notMem b := ⟨∑ i, a i, not_not.mpr fun i =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_left _ (b i))⟩

/-- A box `b` belongs to `avoiding a` if and only if `b ≥ a` does not hold. -/
theorem mem_avoiding : b ∈ (avoiding a).boxes ↔ ¬a ≤ b := Iff.rfl

/-- A set does not contain the box `a` if and only if it is contained in `avoiding a`. -/
theorem le_avoiding_iff : S ≤ avoiding a ↔ a ∉ S.boxes :=
  ⟨fun h ha => h ha le_rfl, fun ha _ hb hab => ha (S.isLowerSet hab hb)⟩

/-- `avoiding a ∪ avoiding c = avoiding (max a c)`, with the maximum of every coordinate. -/
theorem avoiding_sup_avoiding (a c : Box) : avoiding a ⊔ avoiding c = avoiding (a ⊔ c) := by
  refine BoxSet.ext (Set.ext fun b => ?_)
  change ¬a ≤ b ∨ ¬c ≤ b ↔ ¬a ⊔ c ≤ b
  rw [sup_le_iff, not_and_or]

/-- The depth with respect to `avoiding a` is `max(a₁ - b₁, a₂ - b₂, a₃ - b₃)`. -/
theorem depth_avoiding (a b : Box) :
    (avoiding a).depth b = max (a 0 - b 0 : ℤ) (max (a 1 - b 1) (a 2 - b 2)) := by
  refine depth_eq_of_mem_iff (by simp only [Box.minCoord]; omega) fun c k hc => ?_
  have := hc 0; have := hc 1; have := hc 2
  rw [mem_avoiding, Pi.le_def, forall_fin_three 0]
  simp only [zero_add]
  omega

/-- The function of `avoiding a` is `(u + σ₃ψ)/(u - h_a)`. -/
theorem pole_avoiding (a b : Box) : (avoiding a).pole b = if SameLine b a then 1 else 0 := by
  simp only [pole, depth_avoiding, Fin.sum_univ_three, SameLine]
  simp
  split_ifs <;> omega

/-! ### The function of a set of boxes -/

/-- The multisets `Z` and `P` of boxes describe the zeros and the poles of the function `ψ(u)/(u + σ₃ψ)` that belongs to
`S`: there is one pole more than zeros, and the order of the pole at the weight of a box `b` is the number of the
elements of `P` on the line of `b` minus the number of the elements of `Z` on this line. This does not depend on the
parameters `ε₁`, `ε₂`. For the weights of the boxes in `Z` and `P` see `BoxSet.HasBoxDivisor.hasDivisor`. -/
structure HasBoxDivisor (S : BoxSet) (Z P : Multiset Box) : Prop where
  /-- There is one pole more than zeros. -/
  card_eq : Multiset.card P = Multiset.card Z + 1
  /-- The order of the pole at the weight of a box. -/
  pole_eq : ∀ b, S.pole b = P.countP (SameLine b) - Z.countP (SameLine b)

/-- The function of `avoiding a`, without the factor `u + σ₃ψ`, has a pole at the weight of `a` and no zeros. -/
theorem hasBoxDivisor_avoiding (a : Box) : (avoiding a).HasBoxDivisor 0 {a} :=
  ⟨rfl, fun b => by simp [pole_avoiding, Multiset.countP_cons, ← Multiset.cons_zero]⟩

/-- A function belongs to every finite intersection of sets `avoiding a`. The proof is an induction on the number of the
sets, simultaneously for all intersections with this number of sets, by the additivity of the order of the pole. -/
theorem exists_hasBoxDivisor_inf' {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → Box) :
    ∃ Z P, (s.inf' hs fun i => avoiding (f i)).HasBoxDivisor Z P := by
  induction hs using Finset.Nonempty.cons_induction generalizing f with
  | singleton i => exact ⟨0, {f i}, by simpa using hasBoxDivisor_avoiding (f i)⟩
  | cons i s h hs ih =>
    obtain ⟨Z, P, h1, h2⟩ := ih f
    obtain ⟨Z', P', h1', h2'⟩ := ih fun j => f i ⊔ f j
    refine ⟨Z + P', f i ::ₘ (P + Z'), by simp [h1, h1']; ring, fun b => ?_⟩
    have h3 := pole_inf_add_pole_sup (avoiding (f i)) (s.inf' hs fun i => avoiding (f i)) b
    rw [Finset.inf'_sup_distrib_left] at h3
    simp only [avoiding_sup_avoiding] at h3
    rw [h2, h2', pole_avoiding] at h3
    rw [Finset.inf'_cons hs, Multiset.countP_cons, Multiset.countP_add, Multiset.countP_add]
    push_cast
    linear_combination h3

/-- There are finitely many boxes that can be added to `S`, because none of them is smaller than another one. -/
theorem finite_isAddable (S : BoxSet) : {a | S.IsAddable a}.Finite :=
  WellQuasiOrderedLE.finite_of_isAntichain fun _ ha _ hc hne hle => ha.1 (hc.2 _ (lt_of_le_of_ne hle hne))

/-- Every box `b` outside of `S` is larger than or equal to a box that can be added to `S`. -/
theorem exists_isAddable_le (hb : b ∉ S.boxes) : ∃ a ≤ b, S.IsAddable a := by
  obtain ⟨a, hab, ha⟩ := exists_minimal_le_of_wellFoundedLT (· ∉ S.boxes) b hb
  exact ⟨a, hab, ha.prop, fun c hc => not_not.mp fun h => ha.not_lt h hc⟩

/-- **Every set of boxes has a function.** The set `S` is the intersection of the sets `avoiding a` for the boxes `a`
that can be added to `S`. -/
theorem exists_hasBoxDivisor (S : BoxSet) : ∃ Z P, S.HasBoxDivisor Z P := by
  have hmem : ∀ a, a ∈ S.finite_isAddable.toFinset ↔ S.IsAddable a := fun a => S.finite_isAddable.mem_toFinset
  obtain ⟨k, hk⟩ := S.exists_notMem 0
  obtain ⟨a, -, ha⟩ := exists_isAddable_le hk
  have h : S = S.finite_isAddable.toFinset.inf' ⟨a, (hmem a).mpr ha⟩ avoiding := by
    refine le_antisymm (Finset.le_inf' _ _ fun a ha => le_avoiding_iff.mpr ((hmem a).mp ha).1) fun b hb => ?_
    by_contra hbS
    obtain ⟨a, hab, ha⟩ := exists_isAddable_le hbS
    exact Finset.inf'_le avoiding ((hmem a).mpr ha) hb hab
  exact h ▸ exists_hasBoxDivisor_inf' _ id

end BoxSet

/-! ### Unions of rows -/

namespace BoxSet

variable {S : BoxSet} {r : Multiset (Fin 3 × Box)}

/-- The row of the boxes `c, c + eᵢ, c + 2eᵢ, …`. -/
def row (i : Fin 3) (c : Box) : Set Box := {b | c i ≤ b i ∧ b (i + 1) = c (i + 1) ∧ b (i + 2) = c (i + 2)}

open Classical in
/-- `S` is the disjoint union of the rows in `r`, which are given by the direction and the first box: every box of `S`
belongs to exactly one of the rows, and the other boxes belong to none of them. -/
def IsUnionOfRows (S : BoxSet) (r : Multiset (Fin 3 × Box)) : Prop :=
  ∀ b, r.countP (fun s => b ∈ row s.1 s.2) = if b ∈ S.boxes then 1 else 0

/-- The line of `b` in the direction `(1,1,1)` meets the row with the direction `s.1` and the first box `s.2`. -/
def MeetsRow (b : Box) (s : Fin 3 × Box) : Prop :=
  (b (s.1 + 1) : ℤ) - s.2 (s.1 + 1) = b (s.1 + 2) - s.2 (s.1 + 2) ∧ (b (s.1 + 1) : ℤ) - s.2 (s.1 + 1) ≤ b s.1 - s.2 s.1

/-- It can be decided whether a line meets a row. -/
instance (b : Box) (s : Fin 3 × Box) : Decidable (MeetsRow b s) := inferInstanceAs (Decidable (_ ∧ _))

/-- **The depth with respect to a union of rows** is the number of the rows that meet the line of `b`, minus
`min(b₁, b₂, b₃)`. -/
theorem IsUnionOfRows.depth_eq (h : S.IsUnionOfRows r) (b : Box) :
    S.depth b = r.countP (MeetsRow b) - b.minCoord := by
  classical
  -- the boxes `x 0`, `x 1`, … of the line; the first `N` of them belong to `S`
  let x : ℕ → Box := fun n i => b i - b.minCoord + n
  have hx : ∀ n i, (x n i : ℤ) = b i + (n - b.minCoord : ℤ) := fun n i => by
    have := b.minCoord_le i
    simp only [x]
    omega
  obtain ⟨N, hN⟩ : ∃ N : ℕ, S.depth b = N - b.minCoord :=
    ⟨(S.depth b + b.minCoord).toNat, by have := S.neg_minCoord_le_depth b; omega⟩
  have hmem : ∀ n, x n ∈ S.boxes ↔ n < N := fun n => by
    rw [S.mem_iff_lt_depth (hx n), hN]
    omega
  -- a row that meets the line contains exactly one box of it
  have hrow : ∀ s n, x n ∈ row s.1 s.2 ↔
      MeetsRow b s ∧ (s.2 (s.1 + 1) - b (s.1 + 1) + b.minCoord : ℤ).toNat = n := by
    rintro ⟨i, c⟩ n
    have := hx n i; have := hx n (i + 1); have := hx n (i + 2)
    have := (exists_fin_three i).mp (b.exists_eq_minCoord)
    simp only [row, MeetsRow, Set.mem_ofPred_eq]
    omega
  -- so the rows that meet the line are counted by the boxes of the line
  have key : ∀ r : Multiset (Fin 3 × Box), (∀ s ∈ r, ∀ n, x n ∈ row s.1 s.2 → n < N) →
      ∑ n ∈ Finset.range N, r.countP (fun s => x n ∈ row s.1 s.2) = r.countP (MeetsRow b) := fun r hr => by
    induction r using Multiset.induction_on with
    | empty => simp
    | cons s r ih =>
      simp only [Multiset.countP_cons, Finset.sum_add_distrib, ih fun s hs => hr s (Multiset.mem_cons_of_mem hs)]
      congr 1
      by_cases hb : MeetsRow b s
      · simp [hrow, hb, hr s (Multiset.mem_cons_self s r) _ ((hrow s _).mpr ⟨hb, rfl⟩)]
      · simp [hrow, hb]
  rw [hN, ← key r fun s hs n hn => ?_, Finset.sum_congr rfl fun n hn =>
    (h (x n)).trans (ite_eq_left ((hmem n).mpr (Finset.mem_range.mp hn)))]
  · simp
  · by_contra h1
    have h2 := h (x n)
    rw [ite_eq_right (mt (hmem n).mp h1), Multiset.countP_eq_zero] at h2
    exact h2 s hs hn

/-- The zeros of the function of a union of rows: every row contributes `h_c` and `h_c - εᵢ`, the weights of the boxes
`c` and `c + eⱼ + eₖ`. -/
def rowZeros (r : Multiset (Fin 3 × Box)) : Multiset Box := r.bind fun s => {s.2, s.2 + (1 - Pi.single s.1 1)}

/-- The poles of the function of a union of rows: the point `0`, and for every row `h_c + εⱼ` and `h_c + εₖ`. -/
def rowPoles (r : Multiset (Fin 3 × Box)) : Multiset Box :=
  0 ::ₘ r.bind fun s => {s.2 + Pi.single (s.1 + 1) 1, s.2 + Pi.single (s.1 + 2) 1}

/-- The sum of the boxes in `rowPoles r` is the sum of the boxes in `rowZeros r`. So the sum of the poles is the sum of
the zeros. -/
theorem sum_rowPoles (r : Multiset (Fin 3 × Box)) : (rowPoles r).sum = (rowZeros r).sum := by
  rw [rowPoles, rowZeros, Multiset.sum_cons, zero_add, Multiset.sum_bind, Multiset.sum_bind]
  refine congrArg _ (Multiset.map_congr rfl fun ⟨i, c⟩ _ => funext fun l => ?_)
  fin_cases i <;> fin_cases l <;> simp <;> ring

/-- **The function of a union of rows**, in terms of boxes. The number of the boxes of a row on the line of `b`, that is
zero or one, is a combination of the depths of `b` with respect to four sets `avoiding a`, and these have the functions
`1/(u - h_a)`. -/
theorem IsUnionOfRows.hasBoxDivisor (h : S.IsUnionOfRows r) : S.HasBoxDivisor (rowZeros r) (rowPoles r) := by
  refine ⟨by simp [rowZeros, rowPoles], fun b => ?_⟩
  -- the contribution of one row
  have key : ∀ (s : Fin 3 × Box) (b : Box), (∑ l, if MeetsRow (b + (1 - Pi.single l 1)) s then 1 else 0 : ℤ) -
      ∑ l, (if MeetsRow (b + Pi.single l 1) s then 1 else 0) =
        (if SameLine b (s.2 + Pi.single (s.1 + 1) 1) then 1 else 0) +
          (if SameLine b (s.2 + Pi.single (s.1 + 2) 1) then 1 else 0) - (if SameLine b s.2 then 1 else 0) -
            if SameLine b (s.2 + (1 - Pi.single s.1 1)) then 1 else 0 := by
    rintro ⟨i, c⟩ b
    have hm : ∀ b, (if MeetsRow b (i, c) then 1 else 0 : ℤ) = (avoiding (c + Pi.single (i + 1) 1)).depth b +
        (avoiding (c + Pi.single (i + 2) 1)).depth b - (avoiding c).depth b -
          (avoiding (c + (1 - Pi.single i 1))).depth b := fun b => by
      simp only [depth_avoiding, MeetsRow]
      fin_cases i <;> simp <;> split_ifs <;> omega
    simp only [← pole_avoiding, pole, hm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  have h1 : S.pole b = (∅ : BoxSet).pole b + (∑ i, (r.countP (MeetsRow (b + (1 - Pi.single i 1))) : ℤ) -
      ∑ i, (r.countP (MeetsRow (b + Pi.single i 1)) : ℤ)) := by
    simp only [pole, h.depth_eq, depth_empty, sub_eq_add_neg, Finset.sum_add_distrib]
    ring
  rw [h1, pole_empty]
  clear h h1
  induction r using Multiset.induction_on with
  | empty => simp [rowZeros, rowPoles, Multiset.countP_cons, ← Multiset.cons_zero]
  | cons s r ih =>
    have h2 := key s b
    simp only [rowZeros, rowPoles, Multiset.countP_cons, Multiset.cons_bind, Multiset.countP_add,
      Finset.sum_add_distrib, Multiset.insert_eq_cons, ← Multiset.cons_zero, Multiset.countP_zero, Nat.cast_add,
      Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at ih h2 ⊢
    linear_combination ih + h2

end BoxSet

/-! ### Asymptotic Young diagrams -/

open BoxSet

/-- The set of boxes with three legs in the three directions, whose cross sections are the Young diagrams `Λ 0`, `Λ 1`,
`Λ 2`: a box `b` belongs to it if `(b (i+1), b (i+2))` belongs to `Λ i` for some `i`. It is the smallest set of boxes
with these asymptotic Young diagrams (`hasAsymptotics_iff`). -/
def legs (Λ : Fin 3 → YoungDiagram) : BoxSet where
  boxes := {b | ∃ i, (b (i + 1), b (i + 2)) ∈ Λ i}
  isLowerSet := fun _ _ h ⟨i, hi⟩ => ⟨i, (Λ i).up_left_mem (h _) (h _) hi⟩
  exists_notMem _ := ⟨∑ i, (Λ i).colLen 0, fun ⟨i, hi⟩ =>
    (YoungDiagram.mem_iff_lt_colLen.mp ((Λ i).up_left_mem le_rfl (Nat.zero_le _) hi)).not_ge
      ((Finset.single_le_sum (f := fun i => (Λ i).colLen 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
        (Nat.le_add_left _ _))⟩

variable {Λ : Fin 3 → YoungDiagram} {b : Box}

/-- The boxes of the three legs. -/
theorem mem_legs : b ∈ (legs Λ).boxes ↔ ∃ i, (b (i + 1), b (i + 2)) ∈ Λ i := Iff.rfl

/-- The boxes of the three legs, with the three conditions written out. -/
theorem mem_legs_iff : b ∈ (legs Λ).boxes ↔ (b 1, b 2) ∈ Λ 0 ∨ (b 2, b 0) ∈ Λ 1 ∨ (b 0, b 1) ∈ Λ 2 := by
  simp [mem_legs, Fin.exists_fin_succ]

/-- No box can be removed from the legs. -/
theorem not_isRemovable_legs (Λ : Fin 3 → YoungDiagram) (b : Box) : ¬(legs Λ).IsRemovable b := by
  rintro ⟨⟨i, hi⟩, h⟩
  obtain ⟨-, -, -, -, h1, h2, -⟩ := fin_three_add i
  exact h (b + Pi.single i 1) (Box.lt_iff.mpr ⟨i, le_rfl⟩) ⟨i, by simpa [h1, h2] using hi⟩

/-- The set `S` has the asymptotic Young diagrams `Λ 0`, `Λ 1`, `Λ 2` in the three directions: a box `b` whose
coordinate `bᵢ` is large belongs to `S` if and only if `(b (i+1), b (i+2))` belongs to `Λ i`. -/
def BoxSet.HasAsymptotics (S : BoxSet) (Λ : Fin 3 → YoungDiagram) : Prop :=
  ∀ i, ∃ n, ∀ b : Box, n ≤ b i → (b ∈ S.boxes ↔ (b (i + 1), b (i + 2)) ∈ Λ i)

/-- **The sets of boxes with given asymptotic Young diagrams** are the finite extensions of the three legs. In
particular `legs Λ` is the smallest one. -/
theorem hasAsymptotics_iff {S : BoxSet} : S.HasAsymptotics Λ ↔ ∃ T : SkewPartition (legs Λ), T.toBoxSet = S := by
  constructor
  · intro h
    choose n hn using h
    have hle : ∀ b ∈ (legs Λ).boxes, b ∈ S.boxes := fun b ⟨i, hi⟩ => by
      obtain ⟨-, -, -, -, h1, h2, -⟩ := fin_three_add i
      exact S.isLowerSet (le_add_of_nonneg_right zero_le) ((hn i (b + Pi.single i (n i)) (by simp)).mpr
        (by simpa [h1, h2] using hi))
    have hfin : (S.boxes \ (legs Λ).boxes).Finite := (Set.finite_Iic n).subset fun b hb i =>
      (not_le.mp fun h => hb.2 ⟨i, (hn i b h).mp hb.1⟩).le
    have e : (legs Λ).boxes ∪ hfin.toFinset = S.boxes := by
      rw [hfin.coe_toFinset, Set.union_sdiff_cancel hle]
    exact ⟨⟨hfin.toFinset, by rw [e]; exact S.isLowerSet, fun b hb => (hfin.mem_toFinset.mp hb).2⟩, BoxSet.ext e⟩
  · rintro ⟨T, rfl⟩ i
    refine ⟨(Λ (i + 1)).rowLen 0 + (Λ (i + 2)).colLen 0 + ∑ c ∈ T.added, (c i + 1), fun b hb => ?_⟩
    obtain ⟨v1, v2, v3, v4, -⟩ := fin_three_add i
    rw [SkewPartition.mem_toBoxSet, mem_legs, exists_fin_three i, v1, v2, v3, v4]
    refine ⟨?_, fun h => .inl (.inl h)⟩
    -- the coordinate `bᵢ` is bounded on the other two legs and on the finite set
    rintro ((h | h | h) | h)
    · exact h
    · have := YoungDiagram.mem_iff_lt_rowLen.mp ((Λ (i + 1)).up_left_mem (Nat.zero_le _) le_rfl h)
      omega
    · have := YoungDiagram.mem_iff_lt_colLen.mp ((Λ (i + 2)).up_left_mem le_rfl (Nat.zero_le _) h)
      omega
    · have := Finset.single_le_sum (f := fun c : Box => c i + 1) (fun _ _ => Nat.zero_le _) h
      omega

/-- The set `legs Λ` has the asymptotic Young diagrams `Λ`. -/
theorem hasAsymptotics_legs (Λ : Fin 3 → YoungDiagram) : (legs Λ).HasAsymptotics Λ :=
  hasAsymptotics_iff.mpr ⟨∅, BoxSet.ext (Set.ext fun b => ⟨fun h => h.resolve_right (Finset.notMem_empty b), .inl⟩)⟩

/-- The triple of Young diagrams with `D` in the direction `i` and no boxes in the other two directions. -/
def oneLeg (i : Fin 3) (D : YoungDiagram) : Fin 3 → YoungDiagram := fun l => if l = i then D else ⊥

/-- A box `x` belongs to the leg in the direction `i` over `D` if and only if `(x (i+1), x (i+2)) ∈ D`. -/
theorem mem_legs_oneLeg {i : Fin 3} {D : YoungDiagram} {x : Box} :
    x ∈ (legs (oneLeg i D)).boxes ↔ (x (i + 1), x (i + 2)) ∈ D := by
  refine ⟨fun ⟨l, hl⟩ => ?_, fun h => ⟨i, by simpa [oneLeg] using h⟩⟩
  obtain rfl | h := eq_or_ne l i
  · simpa [oneLeg] using hl
  · simp [oneLeg, h] at hl

/-- **The rows of the three legs.** The legs are filled one after the other. The row over the cell `(m, l)` of `Λ 0`
starts at the box `(0, m, l)`. The row over the cell `(l, a)` of `Λ 1` starts at the first box `(a, m, l)`,
`m = 0, 1, …`, that does not belong to the first leg, and the row over the cell `(a, m)` of `Λ 2` starts at the first
box `(a, m, l)`, `l = 0, 1, …`, that does not belong to the first two legs. The numbers `m` and `l` of these boxes are
given by the lengths of the columns and rows of the Young diagrams. -/
def legsRows (Λ : Fin 3 → YoungDiagram) : Multiset (Fin 3 × Box) :=
  (Λ 0).cells.val.map (fun x => (0, ![0, x.1, x.2])) +
    (Λ 1).cells.val.map (fun x => (1, ![x.2, (Λ 0).colLen x.1, x.1])) +
      (Λ 2).cells.val.map fun x => (2, ![x.1, x.2, max ((Λ 0).rowLen x.2) ((Λ 1).colLen x.1)])

/-- **The legs are the disjoint union of the rows** `legsRows Λ`. -/
theorem isUnionOfRows_legs (Λ : Fin 3 → YoungDiagram) : (legs Λ).IsUnionOfRows (legsRows Λ) := fun b => by
  classical
  -- the box `b` belongs to at most one of the rows over the cells of one Young diagram
  have key : ∀ (μ : YoungDiagram) (f : ℕ × ℕ → Fin 3 × Box) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ) (m : ℕ),
      (∀ y, b ∈ row (f y).1 (f y).2 ↔ g y ≤ m ∧ x = y) →
        (μ.cells.val.map f).countP (fun s => b ∈ row s.1 s.2) = if x ∈ μ ∧ g x ≤ m then 1 else 0 :=
    fun μ f x g m h => by
      rw [Multiset.countP_map]
      change (μ.cells.filter _).card = _
      split_ifs with hx
      · refine Finset.card_eq_one.mpr ⟨x, Finset.ext fun y => ?_⟩
        rw [Finset.mem_filter, h, Finset.mem_singleton]
        exact ⟨fun h => h.2.2.symm, by rintro rfl; exact ⟨hx.1, hx.2, rfl⟩⟩
      · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun y hy hb => hx ?_)
        obtain ⟨h1, rfl⟩ := (h y).mp hb
        exact ⟨hy, h1⟩
  rw [legsRows, Multiset.countP_add, Multiset.countP_add,
    key _ _ (b 1, b 2) (fun _ => 0) (b 0) fun y => by simp [row, Prod.ext_iff],
    key _ _ (b 2, b 0) (fun y => (Λ 0).colLen y.1) (b 1) fun y => by simp [row, Prod.ext_iff],
    key _ _ (b 0, b 1) (fun y => max ((Λ 0).rowLen y.2) ((Λ 1).colLen y.1)) (b 2) fun y => by simp [row, Prod.ext_iff]]
  have h1 := YoungDiagram.mem_iff_lt_colLen (μ := Λ 0) (i := b 1) (j := b 2)
  have h2 := YoungDiagram.mem_iff_lt_rowLen (μ := Λ 0) (i := b 1) (j := b 2)
  have h3 := YoungDiagram.mem_iff_lt_colLen (μ := Λ 1) (i := b 2) (j := b 0)
  have h4 := mem_legs_iff (Λ := Λ) (b := b)
  split_ifs <;> grind

/-- The number of the rows is the number of the cells of the three Young diagrams. -/
theorem card_legsRows (Λ : Fin 3 → YoungDiagram) : Multiset.card (legsRows Λ) = ∑ i, (Λ i).card := by
  simp [legsRows, Fin.sum_univ_three]

end W1Infinity
