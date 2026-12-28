module

public import W1Infinity.Boxes.PlanePartition
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Data.Int.ModEq

import Mathlib.Data.Fintype.Lattice
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Height functions

Let `ε₁`, `ε₂` be elements of a field `K`, and let `ε₃ = -ε₁ - ε₂`. A height function is a function `f : K → ℤ` such
that `f(x + εᵢ)` is `f(x) + 1` or `f(x) - 2` for all `x` and `i = 1, 2, 3` (`IsHeightFunction`).

*Why the name.* Let `ε₁`, `ε₂` be linearly independent over `ℚ`. The points `x + n₁ε₁ + n₂ε₂` form a triangular
lattice, and the functions with this property on the lattice are the height functions of its tilings by lozenges. The
edges with the increment `1` are the edges of the lozenges, and the edges with the increment `-2` are their short
diagonals. Such a tiling is a picture of a stepped surface in `ℤ³`, for example of the surface of a plane partition.
Every line in the direction `(1,1,1)` through a point of `ℤ³` contains one vertex `(n₁, n₂, n₃)` of the surface, and
`f(x + n₁ε₁ + n₂ε₂ + n₃ε₃) = n₁ + n₂ + n₃ + c` with a constant `c`.

For finite multisets `Z` and `Q` let `⟨f, Z - Q⟩ = ∑_{z ∈ Z} f(z) - ∑_{q ∈ Q} f(q)` (`heightPairing`). Common elements
of `Z` and `Q` cancel (`heightPairing_cons_cons`). So for the zeros `Z` and the poles `Q` of a function
`ψ(u) = ∏_{z ∈ Z} (u - z)/∏_{q ∈ Q} (u - q)` this number depends only on `ψ(u)`.

For a box `b` let `|b| = b₁ + b₂ + b₃`, and let `h_b = b₁ε₁ + b₂ε₂ + b₃ε₃` be its weight.

* `IsHeightFunction.apply_add_boxWeight_le`: `f(x + h_b) ≤ f(x) + |b|` for every height function `f` and every box `b`.
  Both sides agree modulo three (`IsHeightFunction.apply_add_boxWeight_modEq`).
* `IsHeightFunction.exists_lower`: let `g` be a height function, `S` a finite set of points, and let `r(s) ≡ g(s)`
  modulo three for `s ∈ S`. For every `x` let `f(x)` be the minimum of `g(x)` and of all numbers `r(s) + |b|` with
  `s ∈ S` and `x = s + h_b`. Then `f` is a height function. It is the largest one with `f ≤ g` and `f(s) ≤ r(s)` for
  `s ∈ S`.
* `Corners`: a choice of a point in every class of `K` modulo the lattice `ℤε₁ + ℤε₂`. We write `x̄` for the chosen
  point of the class of `x`. For every `x` a box `a(x)` with a coordinate zero and `x + h_{a(x)} = x̄` is given. If
  `ε₁`, `ε₂` are linearly independent over `ℚ`, there is only one such box.
* `Corners.isHeightFunction`: let `ε₁`, `ε₂` be linearly independent over `ℚ`. Then `m(x̄) - |a(x)|` is a height
  function for every function `m : K → ℤ`. On every class its surface consists of three quarter planes that meet at the
  chosen point. So it has one corner.

*Proofs.* Let `{i, j, k} = {1, 2, 3}`. Suppose that `f(x + εᵢ) ≤ f(x) + 1` for all `x` and `i`. The steps `εᵢ`, `εⱼ`,
`εₖ` lead from `x` back to `x`, so `f(x) ≤ f(x + εᵢ) + 2`. It follows that `f` is a height function if and only if
`f(x + εᵢ) ≤ f(x) + 1` for all `x` and `i`, and both sides agree modulo three (`IsHeightFunction.iff_le_and_modEq`).
The statements about `f(x + h_b)` follow by induction on the box.

*The minimum.* All the numbers for `x` agree with `g(x)` modulo three. They are bounded below, because `S` is finite
and `r(s) + |b| ≥ r(s) - g(s) + g(x)` for `x = s + h_b`. So the minimum `f(x)` exists. If `f(x) = g(x)`, then
`f(x + εᵢ) ≤ g(x + εᵢ) ≤ f(x) + 1`. If `f(x) = r(s) + |b|` with `x = s + h_b`, then `f(x) + 1` is one of the numbers
for `x + εᵢ = s + h_{b + eᵢ}`, and again `f(x + εᵢ) ≤ f(x) + 1`. So `f` is a height function. If `f'` is a height
function with `f' ≤ g` and `f'(s) ≤ r(s)` for `s ∈ S`, then `f'(s + h_b) ≤ f'(s) + |b| ≤ r(s) + |b|`, so `f' ≤ f`.

*The corners.* The weights of the boxes are the elements of the lattice, and every element is the weight of a box with
a coordinate zero (`exists_boxWeight_eq_sub`). So there are choices as in `Corners`. Let `x + h_b = x̄`. Two boxes with
the same weight lie on a line in the direction `(1,1,1)`, so `b = a(x) + (n,n,n)`. Here `n ≥ 0`, because a coordinate
of `a(x)` is zero (`Corners.exists_eq_box_add`). This applies to the box `b = a(x + εᵢ) + eᵢ`. So
`|a(x + εᵢ)| + 1 = |a(x)| + 3n`, and the function `f(x) = m(x̄) - |a(x)|` satisfies `f(x + εᵢ) = f(x) + 1 - 3n`. By the
criterion above it is a height function.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

/-! ### Boxes -/

/-- **Induction on a box.** A statement holds for all boxes if it holds for the box `0`, and if it holds for `b + eᵢ`
whenever it holds for `b`. -/
theorem Box.induction_add_single {p : Box → Prop} (zero : p 0) (add_single : ∀ b i, p b → p (b + Pi.single i 1))
    (b : Box) : p b := by
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    obtain rfl | hb := eq_or_ne b 0
    · exact zero
    · obtain ⟨i, hi⟩ := Box.lt_iff.mp (pos_iff_ne_zero.mpr hb)
      obtain ⟨c, rfl⟩ := exists_add_of_le hi
      rw [zero_add, add_comm] at ih ⊢
      exact add_single c i (ih c (Box.lt_iff.mpr ⟨i, le_rfl⟩))

/-- `|b + eᵢ| = |b| + 1`, where `|b| = b₁ + b₂ + b₃`. -/
theorem Box.sum_add_single (b : Box) (i : Fin 3) : ∑ j, (b + Pi.single i 1 : Box) j = ∑ j, b j + 1 := by
  simp [Finset.sum_add_distrib]

variable {K : Type*} [Field K] (ε₁ ε₂ : K)

/-- The boxes `(n,n,n)` have the weight zero. -/
theorem boxWeight_const (n : ℕ) : boxWeight ε₁ ε₂ (fun _ => n) = 0 := by
  rw [boxWeight, eps₃]
  ring

/-- For all boxes `b` and `d` there is a box with a coordinate zero and the weight `h_b - h_d`. -/
theorem exists_boxWeight_eq_sub (b d : Box) :
    ∃ c : Box, (∃ i, c i = 0) ∧ boxWeight ε₁ ε₂ c = boxWeight ε₁ ε₂ b - boxWeight ε₁ ε₂ d := by
  -- subtract the smallest of the numbers `bⱼ - dⱼ` from all of them
  obtain ⟨i, hi⟩ := Finite.exists_min fun j => (b j - d j : ℤ)
  choose c hc using fun j => Int.eq_ofNat_of_zero_le (sub_nonneg.mpr (hi j))
  have h : ∀ j, (c j : K) = b j - d j - (b i - d i) := fun j => by
    exact_mod_cast (congrArg (Int.cast : ℤ → K) (hc j)).symm
  refine ⟨c, ⟨i, by simpa using (hc i).symm⟩, ?_⟩
  simp only [boxWeight, h, eps₃]
  ring

/-- `∑ (g(x) + h_{b(x)}) = ∑ g(x) + h_d` for `d = ∑ b(x)`. -/
theorem sum_map_add_boxWeight {α : Type*} (S : Multiset α) (g : α → K) (b : α → Box) :
    (S.map fun x => g x + boxWeight ε₁ ε₂ (b x)).sum = (S.map g).sum + boxWeight ε₁ ε₂ (S.map b).sum := by
  rw [Multiset.sum_map_add]
  exact congrArg _ (Multiset.sum_hom' S (AddMonoidHom.mk' _ (boxWeight_add ε₁ ε₂)) b)

/-! ### Height functions -/

variable {ε₁ ε₂}

/-- **Height functions**: functions `f : K → ℤ` such that `f(x + εᵢ)` is `f(x) + 1` or `f(x) - 2` for all `x` and
`i = 1, 2, 3`, where `ε₃ = -ε₁ - ε₂`. -/
def IsHeightFunction (ε₁ ε₂ : K) (f : K → ℤ) : Prop :=
  ∀ x i, f (x + ![ε₁, ε₂, eps₃ ε₁ ε₂] i) = f x + 1 ∨ f (x + ![ε₁, ε₂, eps₃ ε₁ ε₂] i) = f x - 2

/-- The number `∑_{z ∈ Z} f(z) - ∑_{q ∈ Q} f(q)`. -/
def heightPairing (f : K → ℤ) (Z Q : Multiset K) : ℤ := (Z.map f).sum - (Q.map f).sum

omit [Field K] in
/-- A common element of `Z` and `Q` does not contribute. -/
theorem heightPairing_cons_cons (f : K → ℤ) (Z Q : Multiset K) (x : K) :
    heightPairing f (x ::ₘ Z) (x ::ₘ Q) = heightPairing f Z Q := by
  simp [heightPairing]

namespace IsHeightFunction

variable {f g : K → ℤ}

/-- **The definition by an inequality and a congruence.** A function `f` is a height function if and only if
`f(x + εᵢ) ≤ f(x) + 1` for all `x` and `i`, and both sides agree modulo three. -/
theorem iff_le_and_modEq : IsHeightFunction ε₁ ε₂ f ↔ ∀ x i, f (x + ![ε₁, ε₂, eps₃ ε₁ ε₂] i) ≤ f x + 1 ∧
    f (x + ![ε₁, ε₂, eps₃ ε₁ ε₂] i) ≡ f x + 1 [ZMOD 3] := by
  refine ⟨fun hf x i => ?_, fun hf x i => ?_⟩
  · have := hf x i
    rw [Int.ModEq]
    omega
  · -- `f(x) ≤ f(x + εᵢ) + 2`, because `x = (x + εᵢ) + εⱼ + εₖ`
    have h1 := (hf (x + ![ε₁, ε₂, eps₃ ε₁ ε₂] i) (i + 1)).1
    have h2 := (hf (x + ![ε₁, ε₂, eps₃ ε₁ ε₂] i + ![ε₁, ε₂, eps₃ ε₁ ε₂] (i + 1)) (i + 2)).1
    rw [show x + ![ε₁, ε₂, eps₃ ε₁ ε₂] i + ![ε₁, ε₂, eps₃ ε₁ ε₂] (i + 1) + ![ε₁, ε₂, eps₃ ε₁ ε₂] (i + 2) = x by
      fin_cases i <;> simp [eps₃]; ring] at h2
    have h3 := hf x i
    rw [Int.ModEq] at h3
    omega

/-- `f(x + h_b) ≤ f(x) + |b|` for every box `b`. -/
theorem apply_add_boxWeight_le (hf : IsHeightFunction ε₁ ε₂ f) (x : K) (b : Box) :
    f (x + boxWeight ε₁ ε₂ b) ≤ f x + (∑ i, b i : ℕ) := by
  induction b using Box.induction_add_single with
  | zero => simp [boxWeight_zero]
  | add_single b i ih =>
    have h := (iff_le_and_modEq.mp hf (x + boxWeight ε₁ ε₂ b) i).1
    rw [boxWeight_add_single, ← add_assoc, Box.sum_add_single, Nat.cast_succ]
    omega

/-- `f(x + h_b) ≡ f(x) + |b|` modulo three, for every box `b`. -/
theorem apply_add_boxWeight_modEq (hf : IsHeightFunction ε₁ ε₂ f) (x : K) (b : Box) :
    f (x + boxWeight ε₁ ε₂ b) ≡ f x + (∑ i, b i : ℕ) [ZMOD 3] := by
  induction b using Box.induction_add_single with
  | zero => simp [boxWeight_zero, Int.ModEq.refl]
  | add_single b i ih =>
    rw [boxWeight_add_single, ← add_assoc, Box.sum_add_single, Nat.cast_succ, ← add_assoc]
    exact (iff_le_and_modEq.mp hf _ i).2.trans (ih.add_right 1)

/-- **Lowering a height function.** Let `g` be a height function, `S` a finite set, and let `r(s) ≡ g(s)` modulo three
for `s ∈ S`. There is a height function `f ≡ g` modulo three with `f ≤ g` and `f(s) ≤ r(s)` for `s ∈ S`, such that for
every `x` one has `f(x) = g(x)`, or `f(x) = r(s) + |b|` with `s ∈ S` and a box `b` with `x = s + h_b`. It is the largest
height function with these bounds: if `f'` is a height function with `f'(s) ≤ r(s)` for `s ∈ S`, then `f'(x) ≤ f(x)` for
all `x` with `f'(x) ≤ g(x)`. -/
theorem exists_lower (hg : IsHeightFunction ε₁ ε₂ g) (S : Finset K) {r : K → ℤ} (hr : ∀ s ∈ S, r s ≡ g s [ZMOD 3]) :
    ∃ f, IsHeightFunction ε₁ ε₂ f ∧ (∀ x, f x ≤ g x) ∧ (∀ x, f x ≡ g x [ZMOD 3]) ∧ (∀ s ∈ S, f s ≤ r s) ∧
      (∀ x, f x = g x ∨ ∃ s ∈ S, ∃ b : Box, x = s + boxWeight ε₁ ε₂ b ∧ f x = r s + (∑ i, b i : ℕ)) ∧
        ∀ f', IsHeightFunction ε₁ ε₂ f' → (∀ s ∈ S, f' s ≤ r s) → ∀ x, f' x ≤ g x → f' x ≤ f x := by
  have hg' := iff_le_and_modEq.mp hg
  -- the numbers of which `f(x)` is the minimum
  let A (x : K) (n : ℤ) : Prop := n = g x ∨ ∃ s ∈ S, ∃ b : Box, x = s + boxWeight ε₁ ε₂ b ∧ n = r s + (∑ i, b i : ℕ)
  -- they are bounded below, because `S` is finite, and they agree with `g(x)` modulo three
  obtain ⟨m, hm⟩ := (insert 0 (S.image fun s => r s - g s)).exists_ge
  simp only [Finset.forall_mem_insert, Finset.forall_mem_image] at hm
  have hA : ∀ x n, A x n → g x + m ≤ n ∧ n ≡ g x [ZMOD 3] := by
    rintro x n (rfl | ⟨s, hs, b, rfl, rfl⟩)
    · exact ⟨by omega, rfl⟩
    · have h1 := hg.apply_add_boxWeight_le s b
      have h2 := hm.2 hs
      exact ⟨by omega, ((hr s hs).add_right _).trans (hg.apply_add_boxWeight_modEq s b).symm⟩
  choose f hf hmin using fun x =>
    Int.exists_least_of_bdd (P := A x) ⟨g x + m, fun n hn => (hA x n hn).1⟩ ⟨g x, .inl rfl⟩
  refine ⟨f, iff_le_and_modEq.mpr fun x i => ⟨?_, ?_⟩, fun x => hmin x _ (.inl rfl), fun x => (hA x _ (hf x)).2,
    fun s hs => ?_, hf, fun f' hf' hr' x hx => ?_⟩
  · obtain h | ⟨s, hs, b, hx, h⟩ := hf x
    · exact h ▸ (hmin _ _ (.inl rfl)).trans (hg' x i).1
    · -- if `x = s + h_b`, then `x + εᵢ = s + h_{b + eᵢ}`
      have h1 := hmin (x + ![ε₁, ε₂, eps₃ ε₁ ε₂] i) _
        (.inr ⟨s, hs, b + Pi.single i 1, by rw [hx, boxWeight_add_single, add_assoc], rfl⟩)
      rw [Box.sum_add_single, Nat.cast_succ] at h1
      omega
  · exact (hA _ _ (hf _)).2.trans ((hg' x i).2.trans ((hA _ _ (hf x)).2.symm.add_right 1))
  · simpa using hmin s _ (.inr ⟨s, hs, 0, by rw [boxWeight_zero, add_zero], rfl⟩)
  · obtain h | ⟨s, hs, b, rfl, h⟩ := hf x
    · exact hx.trans_eq h.symm
    · exact ((hf'.apply_add_boxWeight_le s b).trans (add_le_add_left (hr' s hs) _)).trans_eq h.symm

end IsHeightFunction

/-! ### Corners -/

variable (ε₁ ε₂) in
/-- A choice of a point in every class of `K` modulo the lattice `ℤε₁ + ℤε₂`. For every `x` the box `a(x)` has a
coordinate zero, and `x + h_{a(x)}` is the chosen point of the class of `x`. The chosen points are the corners of the
surfaces of the height functions in `Corners.isHeightFunction`. -/
structure Corners where
  /-- The box `a(x)`. -/
  box : K → Box
  /-- One of the coordinates of `a(x)` is zero. -/
  exists_eq_zero : ∀ x, ∃ i, box x i = 0
  /-- The points `x` and `x + h_b` belong to the same class. So they have the same chosen point. -/
  add_boxWeight : ∀ x b, x + boxWeight ε₁ ε₂ b + boxWeight ε₁ ε₂ (box (x + boxWeight ε₁ ε₂ b)) =
    x + boxWeight ε₁ ε₂ (box x)

namespace Corners

/-- Such choices exist, because every element of the lattice is the weight of a box with a coordinate zero. -/
instance : Nonempty (Corners ε₁ ε₂) := by
  -- the lattice consists of the weights of the boxes
  let L : AddSubgroup K :=
    { carrier := Set.range (boxWeight ε₁ ε₂)
      zero_mem' := ⟨0, boxWeight_zero ε₁ ε₂⟩
      add_mem' := by
        rintro _ _ ⟨b, rfl⟩ ⟨d, rfl⟩
        exact ⟨b + d, boxWeight_add ε₁ ε₂ b d⟩
      neg_mem' := by
        rintro _ ⟨b, rfl⟩
        obtain ⟨c, -, hc⟩ := exists_boxWeight_eq_sub ε₁ ε₂ 0 b
        exact ⟨c, by rw [hc, boxWeight_zero, zero_sub]⟩ }
  have hL (b : Box) : boxWeight ε₁ ε₂ b ∈ L := ⟨b, rfl⟩
  have h (x : K) : ∃ b : Box, (∃ i, b i = 0) ∧ x + boxWeight ε₁ ε₂ b = (x : K ⧸ L).out := by
    obtain ⟨b, hb⟩ := QuotientAddGroup.eq.mp (QuotientAddGroup.out_eq' (x : K ⧸ L)).symm
    obtain ⟨c, hc, h⟩ := exists_boxWeight_eq_sub ε₁ ε₂ b 0
    exact ⟨c, hc, by rw [h, hb, boxWeight_zero, sub_zero, add_neg_cancel_left]⟩
  choose a h0 h1 using h
  exact ⟨⟨a, h0, fun x b => by rw [h1, h1, QuotientAddGroup.mk_add_of_mem x (hL b)]⟩⟩

variable (a : Corners ε₁ ε₂)

/-- The chosen point `x + h_{a(x)}` of the class of `x`. -/
def point (x : K) : K := x + boxWeight ε₁ ε₂ (a.box x)

/-- The chosen point depends only on the class of `x`. -/
theorem point_add_boxWeight (x : K) (b : Box) : a.point (x + boxWeight ε₁ ε₂ b) = a.point x := a.add_boxWeight x b

/-- The chosen point of the class of a chosen point is the point itself. -/
theorem point_point (x : K) : a.point (a.point x) = a.point x := a.add_boxWeight x (a.box x)

variable [Algebra ℚ K] (hε : LinearIndependent ℚ ![ε₁, ε₂])

include hε

/-- **The boxes that lead to the chosen point.** Let `ε₁`, `ε₂` be linearly independent over `ℚ`. If `x + h_b` is the
chosen point of the class of `x`, then `b = a(x) + (n,n,n)` with `n ≥ 0`. -/
theorem exists_eq_box_add {x : K} {b : Box} (h : x + boxWeight ε₁ ε₂ b = a.point x) :
    ∃ n : ℕ, b = a.box x + fun _ => n := by
  obtain ⟨n, hn⟩ := (boxWeight_eq_iff hε).mp (add_left_cancel h)
  obtain ⟨i, hi⟩ := a.exists_eq_zero x
  lift n to ℕ using by
    have := hn i
    omega
  exact ⟨n, funext fun j => by exact_mod_cast hn j⟩

/-- **Height functions with one corner in every class.** Let `ε₁`, `ε₂` be linearly independent over `ℚ`, and let `x̄`
be the chosen point of the class of `x`. For every function `m : K → ℤ` the function `m(x̄) - |a(x)|` is a height
function. -/
theorem isHeightFunction (m : K → ℤ) : IsHeightFunction ε₁ ε₂ fun x => m (a.point x) - (∑ i, a.box x i : ℕ) :=
  IsHeightFunction.iff_le_and_modEq.mpr fun x i => by
    rw [← boxWeight_single, a.point_add_boxWeight]
    -- the box `a(x + εᵢ) + eᵢ` leads from `x` to the chosen point, so it is `a(x) + (n,n,n)` with `n ≥ 0`
    obtain ⟨n, hn⟩ := a.exists_eq_box_add hε (x := x)
      (b := a.box (x + boxWeight ε₁ ε₂ (Pi.single i 1)) + Pi.single i 1) (by
        rw [← a.point_add_boxWeight x (Pi.single i 1), point, boxWeight_add]
        ring)
    have h := Box.sum_add_single (a.box (x + boxWeight ε₁ ε₂ (Pi.single i 1))) i
    rw [hn] at h
    simp only [Pi.add_apply, Finset.sum_add_distrib, Fin.sum_const, smul_eq_mul] at h
    rw [Int.ModEq]
    omega

end Corners

end W1Infinity
