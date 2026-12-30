module

public import W1Infinity.Boxes.FockModules
public import W1Infinity.Boxes.HeightFunction

import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Tactic.LinearCombination

/-!
# Bosons between poles and zeros

Let `K` be a field that contains `ℚ`, let `ε₁`, `ε₂` be linearly independent over `ℚ`, and let `ε₃ = -ε₁ - ε₂`. Let `Z`
and `Q` be finite multisets of elements of `K` with the same number of elements. This file is about the ways to write
`ψ(u) = ∏_{z ∈ Z} (u - z)/∏_{q ∈ Q} (u - q)` as a product of functions `(u - x - εᵢ)/(u - x)` of bosons. The function
of a boson of the kind `i` with the position `x` has the pole `x` and the zero `x + εᵢ`. So a path from `q` to `q + h_d`
with the steps `x → x + εᵢ` gives `d₁`, `d₂`, `d₃` bosons of the three kinds. The product of their functions is
`(u - q - h_d)/(u - q)`.

For a height function `f` let `⟨f, Z - Q⟩ = ∑_{z ∈ Z} f(z) - ∑_{q ∈ Q} f(q)`, and for a box `d` let
`|d| = d₁ + d₂ + d₃`.

* `exists_matching`: let the numbers `⟨f, Z - Q⟩` for all height functions `f` be bounded from above. Then there are a
  height function `f` and a bijection between `Q` and `Z`, such that `z = q + h_d` and `f(z) = f(q) + |d|` with a box
  `d` for every pair `(q, z)`. So `⟨f, Z - Q⟩ = ∑ |d|` (`heightPairing_eq_of_matching`), and `ψ(u)` is a function of
  `∑ |d|` bosons (`exists_bosons_of_paths`).
* `exists_bosons_of_heightPairing_le`: let `b` be a box with `∑ Z - ∑ Q = h_b`, and let `⟨f, Z - Q⟩ ≤ |b|` for all
  height functions `f`. Then `ψ(u)` is a function of `b₁`, `b₂`, `b₃` bosons of the three kinds.

If `ψ(u)` is a function of bosons with the positions `x` and the kinds `i`, then `⟨f, Z - Q⟩ = ∑ (f(x + εᵢ) - f(x))`
for every height function `f`, and this is at most the number of the bosons. So by the first statement **the smallest
number of bosons is the largest value of** `⟨f, Z - Q⟩` (`W1Inf.isGreatest_heightPairing` in
`W1Infinity.Boxes.CornerWeights`).

*Proof of the first statement.* This is the duality theorem of linear programming for the assignment problem. There are
height functions (`Corners.isHeightFunction`), and the numbers `⟨f, Z - Q⟩` are integers and bounded from above. So
there is a height function `f` with the largest value of `⟨f, Z - Q⟩`. A pair `(q, z)` is called tight if `z = q + h_d`
and `f(z) = f(q) + |d|` for a box `d`. By Hall's marriage theorem it is enough to show that for every set `C` of zeros
the set `Γ` of the poles that form a tight pair with an element of `C` has at least as many elements as `C`. Suppose
that it has fewer elements. Let `f'` be the largest height function with `f' ≤ f + 3` and `f'(q) ≤ f(q)` for the poles
`q ∉ Γ`. Then `f ≤ f'`. For `z ∈ C` the number `f'(z)` is `f(z) + 3`, or `f(q) + |d|` with `z = q + h_d` and `q ∉ Γ`. In
the second case `f(z) < f(q) + |d|`, because the pair is not tight. Both sides agree modulo three, so
`f(z) + 3 ≤ f(q) + |d| = f'(z)`. It follows that `f'(z) = f(z) + 3` for all `z ∈ C` (`IsHeightFunction.exists_raise`).
So `⟨f', Z - Q⟩` is larger than `⟨f, Z - Q⟩` by at least `3|C| - 3|Γ| > 0`, a contradiction.

*Proof of the second statement.* Let `d` be the sum of the boxes of the first statement. Then `h_d = ∑ Z - ∑ Q = h_b`,
so `b` and `d` lie on a line in the direction `(1,1,1)`, and `|d| = ⟨f, Z - Q⟩ ≤ |b|`. So `b = d + (k,k,k)` with
`k ≥ 0`. For every pair one takes the bosons along a path from `q` to `z`, and in addition the bosons along a closed
path with `k` steps of every kind.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools

open W1Inf (kinds kinds_eq_sum)

variable {K : Type*} [Field K] {ε₁ ε₂ : K}

/-- **Raising a height function.** Let `f` be a height function and `S` a finite set. There is a height function `f'`
with `f ≤ f' ≤ f + 3` and `f' = f` on `S`, such that `f'(x) = f(x) + 3` at all points `x` that are not of the form
`x = s + h_d` with `s ∈ S` and `f(x) = f(s) + |d|`. -/
theorem IsHeightFunction.exists_raise {f : K → ℤ} (hf : IsHeightFunction ε₁ ε₂ f) (S : Finset K) :
    ∃ f', IsHeightFunction ε₁ ε₂ f' ∧ (∀ x, f x ≤ f' x) ∧ (∀ x, f' x ≤ f x + 3) ∧ (∀ s ∈ S, f' s = f s) ∧
      ∀ x, (∀ s ∈ S, ∀ d : Box, s + boxWeight ε₁ ε₂ d = x → f x ≠ f s + (∑ i, d i : ℕ)) → f' x = f x + 3 := by
  have hf3 : IsHeightFunction ε₁ ε₂ fun x => f x + 3 := fun x i => by
    have := hf x i
    dsimp only
    omega
  obtain ⟨f', hf', h1, h2, h3, h4, h5⟩ := hf3.exists_lower S (r := f) fun s _ => Int.add_modEq_right.symm
  replace h5 : ∀ x, f x ≤ f' x := fun x => h5 f hf (fun _ _ => le_rfl) x (by simp)
  refine ⟨f', hf', h5, h1, fun s hs => (h3 s hs).antisymm (h5 s), fun x hx => ?_⟩
  rcases h4 x with h | ⟨s, hs, d, hd, h⟩
  · exact h
  · -- `f'(x) = f(s) + |d| ≠ f(x)`, and `f'(x)` agrees with `f(x)` modulo three
    have h6 := hx s hs d hd.symm
    have h7 := h2 x
    rw [Int.ModEq] at h7
    have := h1 x
    have := h5 x
    omega

/-- **A bijection between the poles and the zeros.** Let `Z` and `Q` have the same number of elements, and let the
numbers `∑_{z ∈ Z} f(z) - ∑_{q ∈ Q} f(q)` for all height functions `f` be bounded from above. Then there are a height
function `f` and a list of pairs `(q, d)` with `q ∈ K` and boxes `d`, such that `Q` consists of the points `q` and `Z`
of the points `q + h_d`, and such that `f(q + h_d) = f(q) + |d|` for all pairs. -/
theorem exists_matching [Algebra ℚ K] (hε : LinearIndependent ℚ ![ε₁, ε₂]) {Z Q : Multiset K}
    (hcard : Multiset.card Z = Multiset.card Q) {m : ℤ}
    (hm : ∀ f, IsHeightFunction ε₁ ε₂ f → heightPairing f Z Q ≤ m) :
    ∃ (f : K → ℤ) (l : List (K × Box)), IsHeightFunction ε₁ ε₂ f ∧ (l.map Prod.fst : Multiset K) = Q ∧
      (l.map fun s => s.1 + boxWeight ε₁ ε₂ s.2 : Multiset K) = Z ∧
        ∀ s ∈ l, f (s.1 + boxWeight ε₁ ε₂ s.2) = f s.1 + (∑ i, s.2 i : ℕ) := by
  classical
  -- a height function with the largest value
  obtain ⟨a⟩ : Nonempty (Corners ε₁ ε₂) := inferInstance
  obtain ⟨_, ⟨f, hf, rfl⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun k => ∃ f, IsHeightFunction ε₁ ε₂ f ∧ heightPairing f Z Q = k)
    ⟨m, fun _ ⟨f, hf, h⟩ => h ▸ hm f hf⟩ ⟨_, _, a.isHeightFunction hε 0, rfl⟩
  -- write the sums over the multisets `Z` and `Q` as sums over the types of their elements
  have hsum : ∀ f : K → ℤ, heightPairing f Z Q = ∑ c : Z, f c - ∑ s : Q, f s := fun f => by
    rw [heightPairing, ← Multiset.map_univ Z, ← Multiset.map_univ Q]
    rfl
  -- the zero `c` and the pole `s` form a tight pair
  let r (c : Z) (s : Q) : Prop := ∃ d : Box, (s : K) + boxWeight ε₁ ε₂ d = c ∧ f c = f s + (∑ i, d i : ℕ)
  obtain ⟨σ, hσ, hσr⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp fun C => by
    -- `Γ` is the set of the poles that form a tight pair with an element of `C`
    set Γ : Finset Q := {s | ∃ c ∈ C, r c s}
    by_contra! hC
    obtain ⟨f', hf', h1, h2, h3, h4⟩ := hf.exists_raise (Γᶜ.image fun s : Q => (s : K))
    have h5 : ∑ s : Q, f' s ≤ ∑ s : Q, (f s + if s ∈ Γ then 3 else 0) := Finset.sum_le_sum fun s _ => by
      split_ifs with hs
      · exact h2 _
      · rw [h3 _ (Finset.mem_image_of_mem _ (Finset.mem_compl.mpr hs)), add_zero]
    have h6 : ∑ c : Z, (f c + if c ∈ C then 3 else 0) ≤ ∑ c : Z, f' c := Finset.sum_le_sum fun c _ => by
      split_ifs with hc
      · refine (h4 _ fun x hx d hd h => ?_).ge
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_compl.mp hs ((Finset.mem_filter_univ s).mpr ⟨c, hc, d, hd, h⟩)
      · rw [add_zero]
        exact h1 _
    have h7 : heightPairing f' Z Q ≤ _ := hmax _ ⟨f', hf', rfl⟩
    rw [hsum, hsum] at h7
    simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul] at h5 h6
    omega
  choose d hd using hσr
  refine ⟨f, (Finset.univ : Finset Z).toList.map fun c => ((σ c : K), d c), hf, ?_, ?_, ?_⟩
  · -- `σ` is an injective map between two sets with the same number of elements, so it is a bijection
    have hσ' : Function.Bijective σ := (Fintype.bijective_iff_injective_and_card σ).mpr ⟨hσ, by simp [hcard]⟩
    have h := congrArg (Multiset.map fun s : Q => (s : K)) (Multiset.map_univ_val_equiv (.ofBijective σ hσ'))
    rw [Multiset.map_map, Multiset.map_univ_coe] at h
    rw [List.map_map, ← Multiset.map_coe, Finset.coe_toList]
    exact h
  · rw [List.map_map, ← Multiset.map_coe, Finset.coe_toList]
    exact (Multiset.map_congr rfl fun c _ => (hd c).1).trans (Multiset.map_univ_coe Z)
  · exact List.forall_mem_map.mpr fun c _ => by rw [(hd c).1, (hd c).2]

/-- Let `f(q + h_d) = f(q) + |d|` for all pairs `(q, d)` of a list. Let `Q` consist of the points `q`, and `Z` of the
points `q + h_d`. Then `∑_{z ∈ Z} f(z) - ∑_{q ∈ Q} f(q)` is the sum of the numbers `|d|`, that is `|∑ d|`. -/
theorem heightPairing_eq_of_matching {f : K → ℤ} {l : List (K × Box)}
    (h : ∀ s ∈ l, f (s.1 + boxWeight ε₁ ε₂ s.2) = f s.1 + (∑ i, s.2 i : ℕ)) :
    heightPairing f (l.map fun s => s.1 + boxWeight ε₁ ε₂ s.2 : Multiset K) (l.map Prod.fst : Multiset K) =
      (∑ i, (l.map Prod.snd).sum i : ℕ) := by
  induction l with
  | nil => simp [heightPairing]
  | cons s l ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp h
    have h3 := ih h2
    simp only [heightPairing, List.map_cons, ← Multiset.cons_coe, Multiset.map_cons, Multiset.sum_cons, List.sum_cons,
      Pi.add_apply, Finset.sum_add_distrib, Nat.cast_add] at h3 ⊢
    linear_combination h1 + h3

/-- **Bosons along paths.** For a list of pairs `(q, d)` there is a list of bosons, with `∑ dᵢ` bosons of the kind `i`,
such that the positions `x` of the bosons and the points `q + h_d` form the same multiset as the points `x + εᵢ` and the
points `q`. So `∏ (u - x - εᵢ)/(u - x) = ∏ (u - q - h_d)/(u - q)`. -/
theorem exists_bosons_of_paths (l : List (K × Box)) : ∃ l' : List (Fin 3 × K), kinds l' = (l.map Prod.snd).sum ∧
    (l.map fun s => s.1 + boxWeight ε₁ ε₂ s.2 : Multiset K) + (l'.map Prod.snd : Multiset K) =
      (l.map Prod.fst : Multiset K) + (l'.map fun s => s.2 + ![ε₁, ε₂, eps₃ ε₁ ε₂] s.1 : Multiset K) := by
  simp only [kinds_eq_sum]
  induction l with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons s l ih =>
    obtain ⟨q, d⟩ := s
    simp only [List.map_cons, List.sum_cons, ← Multiset.cons_coe, Multiset.cons_add] at ih ⊢
    -- the path from `q` to `q + h_d`, by induction on `d`
    induction d using Box.induction_add_single with
    | zero => simpa [boxWeight_zero] using ih
    | add_single d i ih' =>
      obtain ⟨l', h1, h2⟩ := ih'
      -- the last step leads from `q + h_d` to `q + h_d + εᵢ`
      refine ⟨(i, q + boxWeight ε₁ ε₂ d) :: l', ?_, ?_⟩
      · rw [List.map_cons, List.sum_cons, h1, add_right_comm, add_comm]
      · simp only [List.map_cons, ← Multiset.cons_coe, Multiset.add_cons, h2, boxWeight_add_single, ← add_assoc]
        exact Multiset.cons_swap _ _ _

/-- **From height functions to bosons.** Let `Z` and `Q` have the same number of elements, let `b` be a box with
`∑ Z = ∑ Q + h_b`, and let `∑_{z ∈ Z} f(z) - ∑_{q ∈ Q} f(q) ≤ |b|` for all height functions `f`. Then there are `b₁`,
`b₂`, `b₃` bosons of the three kinds, such that their positions `x` and the elements of `Z` form the same multiset as
the points `x + εᵢ` and the elements of `Q`. So their function `∏ (u - x - εᵢ)/(u - x)` is
`∏_{z ∈ Z} (u - z)/∏_{q ∈ Q} (u - q)`. -/
theorem exists_bosons_of_heightPairing_le [Algebra ℚ K] (hε : LinearIndependent ℚ ![ε₁, ε₂]) {Z Q : Multiset K}
    (hcard : Multiset.card Z = Multiset.card Q) {b : Box} (hsum : Z.sum = Q.sum + boxWeight ε₁ ε₂ b)
    (h : ∀ f, IsHeightFunction ε₁ ε₂ f → heightPairing f Z Q ≤ (∑ i, b i : ℕ)) :
    ∃ l : List (Fin 3 × K), kinds l = b ∧ Z + (l.map Prod.snd : Multiset K) =
      Q + (l.map fun s => s.2 + ![ε₁, ε₂, eps₃ ε₁ ε₂] s.1 : Multiset K) := by
  obtain ⟨f, l, hf, rfl, rfl, hl⟩ := exists_matching hε hcard h
  have h1 := h f hf
  rw [heightPairing_eq_of_matching hl, Nat.cast_le] at h1
  -- let `d` be the sum of the boxes of the pairs; then `∑ Z = ∑ Q + h_d`, so `h_d = h_b`
  rw [← Multiset.map_coe, ← Multiset.map_coe, sum_map_add_boxWeight] at hsum
  -- so `b = d + (k,k,k)`, and `k ≥ 0`, because `|d| ≤ |b|`
  obtain ⟨k, hk⟩ := (boxWeight_eq_iff hε).mp (add_left_cancel hsum).symm
  rw [Multiset.map_coe, Multiset.sum_coe] at hk
  lift k to ℕ using by
    have := hk 0
    have := hk 1
    have := hk 2
    simp only [Fin.sum_univ_three] at h1
    omega
  -- add a closed path with `k` steps of every kind
  obtain ⟨l', h2, h3⟩ := exists_bosons_of_paths (ε₁ := ε₁) (ε₂ := ε₂) ((0, fun _ => k) :: l)
  refine ⟨l', h2.trans (funext fun i => ?_), ?_⟩
  · have := hk i
    simp only [List.map_cons, List.sum_cons, Pi.add_apply]
    omega
  · simpa [boxWeight_const, ← Multiset.cons_coe] using h3

end W1Infinity
