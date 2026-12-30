module

public import VertexAlgebraTools.OperatorProducts.Commutants
public import VertexAlgebraTools.Representations.Morphisms
public import VertexAlgebraTools.Representations.Casimir

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Casimir operator on representations labelled by Young diagrams

Let `ρ` be an irreducible representation of `𝔤𝔩(M|L)` of covariant or of contravariant type `l`, where `l` is a Young
diagram with `|l|` cells `(r, s)` (row, column). The Casimir operator is `C = ∑_{i,j} (-1)^{|j|} E_ij E_ji`
(`GlRep.casimir`). In both cases it is the number

    C = (M - L)|l| + 2 ∑_{(r,s) ∈ l} (s - r)

(`GlRep.IsCovariant.casimir_apply`, `GlRep.IsContravariant.casimir_apply`). The sum of the contents `s - r` of the cells
is `contentSum l`. In characteristic zero the sum of the weights of a basis vector for all indices, the total charge, is
`|l|` for all basis vectors of a representation of covariant type and `-|l|` for contravariant type
(`GlRep.IsCovariant.sum_wt`, `GlRep.IsContravariant.sum_wt`).

*Proof.* Let `v` be a highest vector of the weight `w` for an order of the indices. Then `Cv = cv` with

    c = ∑_i (-1)^{|i|} w_i² + ∑_{i before j} ((-1)^{|j|} w_i - (-1)^{|i|} w_j)

(`casimirNumber`, `GlRep.IsHighest.casimir_apply`). If `w` is the reading of `l` along the order, then `w` for the first
index `i` is the length of the first row or column of `l`, and the other values are the reading of the diagram without
this row or column. If the first row is removed, the contents of all other cells become larger by one, and if the first
column is removed, they become smaller by one. So the formula follows by induction on the number of the indices
(`casimirNumber_diagramReading`). It holds for every order. For a representation of contravariant type `l` one takes a
lowest vector, whose weight is minus the reading. It is a highest vector for the reversed order, and the number `c` is
the same (`casimirNumber_reverse`). By irreducibility the eigenspace of `C` is the whole space.

*Sources.* The value of the Casimir operator for a highest weight and any order of the indices is in E. Mukhin,
B. Vicedo and C. A. S. Young, arXiv:1404.3526, §2.8. For `L = 0` the formula with the contents is equivalent to (2.56)
and (2.57) of M. Mariño, arXiv:hep-th/0406005. For diagrams with at most two rows or at most two columns see (4.8) and
(4.16) of G. W. Delius, M. D. Gould, J. R. Links and Y.-Z. Zhang, arXiv:hep-th/9408006.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open LinearOPE

/-! ### Contents -/

/-- **The sum of the contents** `s - r` of the cells `(r, s)` (row, column) of a Young diagram. -/
def contentSum (l : YoungDiagram) : ℤ := ∑ x ∈ l.cells, ((x.2 : ℤ) - x.1)

/-- The sum of the numbers `0, …, n - 1` is `n(n - 1)/2`. -/
private theorem two_mul_sum_range (n : ℕ) : 2 * ∑ s ∈ Finset.range n, (s : ℤ) = (n : ℤ) * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- **The recursion for the sum of the contents.** Let `k` be the length of the first row, for an even index, or of the
first column, for an odd index, and let `l'` be the diagram without this row or column. Twice the sum of the contents of
`l` is twice the one of `l'` plus `±(k(k - 1) - 2|l'|)`, with the positive sign for an even index. -/
private theorem two_mul_contentSum (q : Parity) (l : YoungDiagram) :
    2 * contentSum l = 2 * contentSum (diagramStrip q l) +
    sgn ℤ q * ((firstLen q l : ℤ) * (firstLen q l - 1) - 2 * (diagramStrip q l).card) := by
  have hc : ∀ l' : YoungDiagram, (l'.card : ℤ) = ∑ _x ∈ l'.cells, (1 : ℤ) := fun l' => by simp [YoungDiagram.card]
  cases q
  · have h1 := sum_cells_row l fun x => ((x.2 : ℤ) - x.1)
    have h2 := two_mul_sum_range (l.rowLen 0)
    have h3 : ∑ x ∈ (innerPart l 1 0).cells, ((x.2 : ℤ) - ((x.1 + 1 : ℕ) : ℤ)) =
        contentSum (innerPart l 1 0) - (innerPart l 1 0).card := by
      rw [hc, contentSum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by push_cast; ring
    simp only [Nat.cast_zero, sub_zero] at h1
    rw [show contentSum l = _ from h1, h3, sgn_even]
    simp only [diagramStrip, firstLen]
    linear_combination h2
  · have h1 := sum_cells_col l fun x => ((x.2 : ℤ) - x.1)
    have h2 := two_mul_sum_range (l.colLen 0)
    have h3 : ∑ x ∈ (innerPart l 0 1).cells, (((x.2 + 1 : ℕ) : ℤ) - (x.1 : ℤ)) =
        contentSum (innerPart l 0 1) + (innerPart l 0 1).card := by
      rw [hc, contentSum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by push_cast; ring
    simp only [Nat.cast_zero, zero_sub, Finset.sum_neg_distrib] at h1
    rw [show contentSum l = _ from h1, h3, sgn_odd]
    simp only [diagramStrip, firstLen]
    linear_combination -h2

/-! ### The Casimir number of a weight -/

section Number

variable {I : Type*} (p : I → Parity)

/-- The sum of the numbers `a_j c - d b_j` over a list `o` is `(∑ a_j) c - d (∑ b_j)`. -/
private theorem sum_map_mul_sub (o : List I) (a b : I → ℤ) (c d : ℤ) :
    (o.map fun j => a j * c - d * b j).sum = (o.map a).sum * c - d * (o.map b).sum := by
  induction o with
  | nil => simp
  | cons k o ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    ring

/-- The Casimir number depends only on the values of the weight for the indices in the list. -/
private theorem casimirNumber_congr {o : List I} {w w' : I → ℤ} (h : ∀ i ∈ o, w i = w' i) :
    casimirNumber p o w = casimirNumber p o w' := by
  induction o with
  | nil => rfl
  | cons i o ih =>
    rw [casimirNumber, casimirNumber, h i List.mem_cons_self, ih fun j hj => h j (List.mem_cons_of_mem _ hj),
      List.map_congr_left fun j hj => by rw [h j (List.mem_cons_of_mem _ hj)]]

/-- **The Casimir number of the reading of a Young diagram** `l` along a list of different indices, after which nothing
of the diagram is left, is `d |l| + 2 ∑ (s - r)`. Here `d` is the number of the even minus the number of the odd
indices, and the sum runs over the cells `(r, s)` of `l`. -/
theorem casimirNumber_diagramReading [DecidableEq I] {o : List I} (ho : o.Nodup) {l : YoungDiagram}
    (h : diagramRest p l o = ⊥) :
    casimirNumber p o (fun i => diagramReading p l o i) = (o.map fun i => sgn ℤ (p i)).sum * l.card + 2 *
      contentSum l := by
  induction o generalizing l with
  | nil =>
    obtain rfl : l = ⊥ := h
    simp [casimirNumber, contentSum]
  | cons i o ih =>
    have hi : i ∉ o := (List.nodup_cons.mp ho).1
    have h1 : ∀ j ∈ o, diagramReading p l (i :: o) j = diagramReading p (diagramStrip (p i) l) o j := fun j hj =>
      diagramReading_cons_of_ne p (fun e => hi (by rwa [← e])) _ _
    have h2 := ih ho.of_cons (l := diagramStrip (p i) l) h
    -- the sum of the reading over the other indices is the number of the other cells
    have h3 : (o.map fun j => ((diagramReading p (diagramStrip (p i) l) o j : ℕ) : ℤ)).sum =
      (diagramStrip (p i) l).card := by
      have h4 := sum_diagramReading p ho.of_cons (diagramStrip (p i) l)
      rw [show diagramRest p (diagramStrip (p i) l) o = ⊥ from h, show (⊥ : YoungDiagram).card = 0 from rfl, add_zero]
        at h4
      rw [← h4, Nat.cast_sum, ← List.sum_toFinset _ ho.of_cons]
    have h5 : (o.map fun j => sgn ℤ (p j) * (diagramReading p l (i :: o) i : ℤ) -
          sgn ℤ (p i) * (diagramReading p l (i :: o) j : ℤ)).sum =
        (o.map fun j => sgn ℤ (p j)).sum * firstLen (p i) l - sgn ℤ (p i) * (diagramStrip (p i) l).card := by
      rw [← h3, ← sum_map_mul_sub, diagramReading_cons_self]
      exact congrArg List.sum (List.map_congr_left fun j hj => by rw [h1 j hj])
    have h6 := two_mul_contentSum (p i) l
    have h7 : (l.card : ℤ) = firstLen (p i) l + (diagramStrip (p i) l).card := by
      exact_mod_cast (firstLen_add_card (p i) l).symm
    rw [casimirNumber, casimirNumber_congr p fun j hj => congrArg Nat.cast (h1 j hj), h2, h5, List.map_cons,
      List.sum_cons, h6, h7, diagramReading_cons_self]
    ring

/-- The Casimir number for a list with one more index `i` at the end. -/
private theorem casimirNumber_concat (o : List I) (i : I) (w : I → ℤ) : casimirNumber p (o ++ [i]) w =
    casimirNumber p o w + (o.map fun j => sgn ℤ (p i) * w j - sgn ℤ (p j) * w i).sum + sgn ℤ (p i) * w i ^ 2 := by
  induction o with
  | nil => simp [casimirNumber]
  | cons k o ih =>
    rw [List.cons_append, casimirNumber, ih, casimirNumber, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil]
    ring

/-- The Casimir number does not change if the order is reversed and the weight `w` is replaced by `-w`. -/
theorem casimirNumber_reverse (o : List I) (w : I → ℤ) :
    casimirNumber p o.reverse (fun i => -w i) = casimirNumber p o w := by
  induction o with
  | nil => rfl
  | cons i o ih =>
    have h1 : (o.reverse.map fun j => sgn ℤ (p i) * -w j - sgn ℤ (p j) * -w i).sum =
        (o.map fun j => sgn ℤ (p j) * w i - sgn ℤ (p i) * w j).sum := by
      rw [List.map_reverse, List.sum_reverse]
      exact congrArg List.sum (List.map_congr_left fun j _ => by ring)
    rw [List.reverse_cons, casimirNumber_concat, ih, h1, casimirNumber]
    ring

end Number

/-! ### The value of the Casimir operator -/

namespace GlRep

variable {K : Type*} [Field K] {I : Type*} [Fintype I] [DecidableEq I] {p : I → Parity} {J : Type*}
  {ρ : GlRep K p J} {o : List I} {w : I → ℤ} {v : J →₀ K}

/-- The Casimir number of the reading of a Young diagram along an order of all indices, as an element of the field. -/
private theorem casimirNumber_order (ho : IsOrder o) {l : YoungDiagram} (h : diagramRest p l o = ⊥) :
    (casimirNumber p o (fun i => diagramReading p l o i) : K) = sdim K p * l.card + 2 * contentSum l := by
  have h1 : ((o.map fun i => sgn ℤ (p i)).sum : K) = sdim K p := by
    rw [sdim, ← List.sum_toFinset _ ho.nodup, Int.cast_sum]
    refine Finset.sum_congr (Finset.eq_univ_iff_forall.mpr fun i => List.mem_toFinset.mpr (ho.mem i)) fun i _ => ?_
    generalize p i = x
    cases x <;> simp [sgn]
  rw [casimirNumber_diagramReading p ho.nodup h, ← h1]
  push_cast
  ring

/-- **The Casimir operator on a representation of covariant type `l`** is multiplication by the number
`(M - L)|l| + 2 ∑ (s - r)`, where the sum runs over the cells `(r, s)` (row, column) of `l`. Here `M - L = sdim K p` is
the number of the even minus the number of the odd indices. -/
theorem IsCovariant.casimir_apply {l : YoungDiagram} (h : ρ.IsCovariant l) (u : J →₀ K) :
    ρ.casimir u = (sdim K p * l.card + 2 * contentSum l) • u := by
  obtain ⟨hρ, o, ho, h0, v, hv⟩ := h
  exact hρ.casimir_eq_smul hv.ne_zero (by rw [hv.casimir_apply ho, casimirNumber_order ho h0]) u

/-- **The Casimir operator on a representation of contravariant type `l`** is multiplication by the number
`(M - L)|l| + 2 ∑ (s - r)`, where the sum runs over the cells `(r, s)` (row, column) of `l`. This is the same number as
for the representations of covariant type `l`. -/
theorem IsContravariant.casimir_apply {l : YoungDiagram} (h : ρ.IsContravariant l) (u : J →₀ K) :
    ρ.casimir u = (sdim K p * l.card + 2 * contentSum l) • u := by
  obtain ⟨hρ, o, ho, h0, v, hv⟩ := h
  refine hρ.casimir_eq_smul hv.ne_zero ?_ u
  rw [(isLowest_iff.mp hv).casimir_apply ho.reverse, casimirNumber_reverse, casimirNumber_order ho h0]

/-! ### The total charge -/

variable [CharZero K]

/-- **The total charge of an irreducible representation**: the sum of the weights `∑_a wt_a` is the same number for all
basis vectors, and it can be computed with any vector `v ≠ 0` that has a weight `w`. -/
theorem IsIrreducible.sum_wt (hρ : ρ.IsIrreducible) (hv0 : v ≠ 0) (hv : ρ.HasWeight w v) (j : J) :
    ∑ a, ρ.wt j a = ∑ a, w a := by
  -- the span of the basis vectors with the total charge of `v` is invariant
  let S : Submodule K (J →₀ K) := Finsupp.supported K K {j | ∑ a, ρ.wt j a = ∑ a, w a}
  have hS : ∀ u, u ∈ S ↔ ∀ j, u j ≠ 0 → ∑ a, ρ.wt j a = ∑ a, w a := fun u => by
    rw [Finsupp.mem_supported]
    exact ⟨fun h j hj => h (Finsupp.mem_support_iff.mpr hj), fun h j hj => h j (Finsupp.mem_support_iff.mp hj)⟩
  have h1 : S = ⊤ := by
    refine (hρ.2 S fun x u hu => (hS _).mpr fun i hi => ?_).resolve_left fun h => hv0 ?_
    · obtain ⟨k, hk, h2⟩ := ρ.exists_of_op_apply_ne_zero hi
      rw [← (hS u).mp hu k hk, Finset.sum_congr rfl fun c _ => ρ.wt_eq (a := x.1) (b := x.2) h2 c,
        Finset.sum_sub_distrib, Finset.sum_add_distrib]
      simp
    · rw [← Submodule.mem_bot K, ← h]
      exact (hS v).mpr fun j hj => by rw [hasWeight_iff.mp hv j hj]
  exact (hS _).mp (h1 ▸ Submodule.mem_top : Finsupp.single j 1 ∈ S) j (by simp)

/-- If nothing is left of `l`, the values of its reading along an order of all indices add up to the number of cells. -/
private theorem sum_reading_order (ho : IsOrder o) {l : YoungDiagram} (h : diagramRest p l o = ⊥) :
    ∑ a, (diagramReading p l o a : ℤ) = l.card := by
  have h1 := sum_diagramReading p ho.nodup l
  rw [h, show (⊥ : YoungDiagram).card = 0 from rfl, add_zero] at h1
  rw [← h1, Nat.cast_sum]
  exact Finset.sum_congr (Finset.eq_univ_iff_forall.mpr fun i => List.mem_toFinset.mpr (ho.mem i)).symm fun _ _ => rfl

/-- In a representation of covariant type `l` all basis vectors have the total charge `|l|`. -/
theorem IsCovariant.sum_wt {l : YoungDiagram} (h : ρ.IsCovariant l) (j : J) : ∑ a, ρ.wt j a = l.card := by
  obtain ⟨hρ, o, ho, h0, v, hv⟩ := h
  rw [hρ.sum_wt hv.ne_zero hv.weight, sum_reading_order ho h0]

/-- In a representation of contravariant type `l` all basis vectors have the total charge `-|l|`. -/
theorem IsContravariant.sum_wt {l : YoungDiagram} (h : ρ.IsContravariant l) (j : J) : ∑ a, ρ.wt j a = -l.card := by
  obtain ⟨hρ, o, ho, h0, v, hv⟩ := h
  rw [hρ.sum_wt hv.ne_zero hv.weight, Finset.sum_neg_distrib, sum_reading_order ho h0]

end GlRep

end VertexAlgebraTools
