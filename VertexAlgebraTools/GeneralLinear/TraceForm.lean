module

public import VertexAlgebraTools.GeneralLinear.Definition
public import VertexAlgebraTools.BRST.DrinfeldSokolovCurrents

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The trace form on the matrix units of positive degree

Let `c` be a function from the indices of `𝔤𝔩(M|L)` to the integers. We think of `c r` as the column of the index `r`.
It defines the grading `deg E_rs = c s - c r`. The matrix units of positive degree are a basis of the quotient of the
Lie superalgebra by the subalgebra of the matrix units of degree `≤ 0`. Let `ad x` denote the matrix `posMatrix` on it.

`posTrace_gl` is the formula for the supertrace of `ad x ad y` on this space: for matrix units `x = E_rs` and `y`

    str(ad x ad y) = N str(xy) - str(x) str(y),

where `N` is the superdimension of the space of all indices whose column lies to the right of the columns of `r` and `s`
or to the left of both. The second term is missing if `x` and `y` are matrix units in the same column.

*Proof.* The operator `ad x ad y` is the sum of four operators: the left multiplication with `xy`, the right
multiplication with `yx`, and two operators that multiply with one matrix unit from each side. The supertraces of the
first two operators are multiples of `str(xy)`, and those of the last two are multiples of `str(x) str(y)`.

*Source.* For `x` and `y` of degree zero this is one half of the difference of the Killing forms of `𝔤` and of its
subalgebra of degree zero, see V. Kac and M. Wakimoto, arXiv:math-ph/0304011, (2.5).
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.DrinfeldSokolov

open GeneralLinear

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [CommRing 𝕜] {p : ι → Parity}

/-- The sign `(-1)^{|i|}` of an index. -/
local notation "σ" i:max => sgn 𝕜 (p i)

/-- A sum over the basis vectors of positive degree as a sum over the whole basis. -/
private theorem sum_pos_eq {X M : Type*} [Fintype X] {deg : X → ℤ} [Fintype {x // 0 < deg x}] [AddCommMonoid M]
    (u : X → M) : ∑ l : {x // 0 < deg x}, u l.1 = ∑ l, if 0 < deg l then u l else 0 :=
  (Finset.sum_congr rfl fun l _ => (ite_eq_left l.2).symm).trans
    (sum_pos (fun l => if 0 < deg l then u l else 0) fun _ hx => ite_eq_right hx)

variable (c : ι → ℤ) [Fintype {x : ι × ι // 0 < c x.2 - c x.1}]

/-- The supertrace as a sum over one matrix unit. -/
private theorem posTrace_eq_sum (x y : ι × ι) : posTrace (gl 𝕜 p) (fun x : ι × ι => c x.2 - c x.1) x y =
    ∑ j : ι × ι, if 0 < c j.2 - c j.1 then (gl 𝕜 p).s j *
      ((if y.2 = j.1 then (if 0 < c j.2 - c y.1 then (gl 𝕜 p).f x (y.1, j.2) j else 0) else 0) -
        glSign 𝕜 p y j * (if j.2 = y.1 then (if 0 < c y.2 - c j.1 then (gl 𝕜 p).f x (j.1, y.2) j else 0) else 0))
      else 0 := by
  rw [posTrace, Finset.sum_comm, sum_pos_eq (deg := fun x : ι × ι => c x.2 - c x.1) fun j =>
    ∑ i : {x : ι × ι // 0 < c x.2 - c x.1}, (gl 𝕜 p).s j * ((gl 𝕜 p).f y j i.1 * (gl 𝕜 p).f x i.1 j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [← Finset.mul_sum, sum_pos_eq (deg := fun x : ι × ι => c x.2 - c x.1) fun i =>
    (gl 𝕜 p).f y j i * (gl 𝕜 p).f x i j]
  have h := sum_bracket 𝕜 p y j fun i => if 0 < c i.2 - c i.1 then (gl 𝕜 p).f x i j else 0
  simp only [smul_eq_mul, mul_ite, mul_zero] at h ⊢
  rw [h]

omit [Fintype ι] [DecidableEq ι] in
/-- Two conditional terms with equivalent conditions. -/
private theorem ite_of_iff {P Q : Prop} [Decidable P] [Decidable Q] {x y : 𝕜} (h : P ↔ Q) (h' : Q → x = y) :
    (if P then x else 0) = if Q then y else 0 := by
  by_cases hQ : Q
  · rw [ite_eq_left (h.mpr hQ), ite_eq_left hQ, h' hQ]
  · rw [ite_eq_right fun hP => hQ (h.mp hP), ite_eq_right hQ]

omit [Fintype ι] [DecidableEq ι] in
/-- A product of sums of conditional terms as a sum of conditional terms. -/
private theorem expand (A B C D D' B' C' G G' : Prop) [Decidable A] [Decidable B] [Decidable C] [Decidable D]
    [Decidable D'] [Decidable B'] [Decidable C'] [Decidable G] [Decidable G'] (x e₁ e₂ e₃ : 𝕜) :
    (if A then x * ((if B then (if C then (if D then 1 else 0) - e₁ * (if D' then 1 else 0) else 0) else 0) -
      e₂ * (if B' then (if C' then (if G then 1 else 0) - e₃ * (if G' then 1 else 0) else 0) else 0)) else 0) =
    (if A ∧ B ∧ C ∧ D then x else 0) - (if A ∧ B ∧ C ∧ D' then x * e₁ else 0) -
      (if A ∧ B' ∧ C' ∧ G then x * e₂ else 0) + (if A ∧ B' ∧ C' ∧ G' then x * (e₂ * e₃) else 0) := by
  have h : ∀ (B C D D' : Prop) [Decidable B] [Decidable C] [Decidable D] [Decidable D'] (e : 𝕜),
      (if B then (if C then (if D then 1 else 0) - e * (if D' then 1 else 0) else 0) else 0) =
        (if B ∧ C ∧ D then 1 else 0) - e * (if B ∧ C ∧ D' then 1 else 0) := by
    intro B C D D' _ _ _ _ e
    by_cases h1 : B <;> by_cases h2 : C <;> simp [h1, h2]
  have k : ∀ (P : Prop) [Decidable P] (z : 𝕜), (if P then z else 0) = z * (if P then 1 else 0) := by
    intro P _ z; split_ifs <;> simp
  rw [h, h]
  by_cases hA : A
  · simp only [hA, true_and, ite_true]
    rw [k _ x, k _ (x * e₁), k _ (x * e₂), k _ (x * (e₂ * e₃))]
    ring
  · simp [hA]

omit [Fintype {x : ι × ι // 0 < c x.2 - c x.1}] in
/-- **The contribution of the matrix unit `E_ab` to the supertrace** of `ad x ad y` for `x = E_rs`, `y = E_tu`. The
first and the last part come from the left multiplication with `xy` and from the right multiplication with `yx`. The
other two parts come from the operators that multiply with one matrix unit from each side. -/
private theorem summand (r s t u a b : ι) :
    (if 0 < c b - c a then (gl 𝕜 p).s (a, b) *
      ((if u = a then (if 0 < c b - c t then (gl 𝕜 p).f (r, s) (t, b) (a, b) else 0) else 0) -
        glSign 𝕜 p (t, u) (a, b) *
          (if b = t then (if 0 < c u - c a then (gl 𝕜 p).f (r, s) (a, u) (a, b) else 0) else 0)) else 0) =
    (if a = r then (if (s = t ∧ r = u) ∧ (c r < c b ∧ c s < c b) then σ r * σ b else 0) else 0) -
      (if a = t then (if b = r then (if (r = s ∧ t = u) ∧ c t < c r then σ r * σ t else 0) else 0) else 0) -
      (if a = r then (if b = t then (if (r = s ∧ t = u) ∧ c r < c t then σ r * σ t else 0) else 0) else 0) +
      (if b = s then (if (s = t ∧ r = u) ∧ (c a < c r ∧ c a < c s) then σ r * σ a else 0) else 0) := by
  have h1 : (gl 𝕜 p).f (r, s) (t, b) (a, b) = (if s = t ∧ r = a then 1 else 0) -
      glSign 𝕜 p (r, s) (t, b) * if b = r ∧ t = a ∧ s = b then 1 else 0 := by
    change matrixUnitMul 𝕜 (r, s) (t, b) (a, b) - _ * matrixUnitMul 𝕜 (t, b) (r, s) (a, b) = _
    simp only [matrixUnitMul, and_true]
  have h2 : (gl 𝕜 p).f (r, s) (a, u) (a, b) = (if s = a ∧ r = a ∧ u = b then 1 else 0) -
      glSign 𝕜 p (r, s) (a, u) * if u = r ∧ s = b then 1 else 0 := by
    change matrixUnitMul 𝕜 (r, s) (a, u) (a, b) - _ * matrixUnitMul 𝕜 (a, u) (r, s) (a, b) = _
    simp only [matrixUnitMul, true_and]
  rw [h1, h2, gl_s, expand]
  simp only [← ite_and]
  -- in each part the conditions on the two sides are equivalent, and the signs agree if they hold
  refine congrArg₂ _ (congrArg₂ _ (congrArg₂ _ (ite_of_iff ⟨?_, ?_⟩ ?_) (ite_of_iff ⟨?_, ?_⟩ ?_))
    (ite_of_iff ⟨?_, ?_⟩ ?_)) (ite_of_iff ⟨?_, ?_⟩ ?_)
  · rintro ⟨h1, rfl, h2, rfl, rfl⟩
    exact ⟨rfl, ⟨rfl, rfl⟩, by omega, by omega⟩
  · rintro ⟨rfl, ⟨rfl, rfl⟩, h1, h2⟩
    exact ⟨by omega, rfl, by omega, rfl, rfl⟩
  · rintro ⟨rfl, -⟩
    rfl
  · rintro ⟨h1, rfl, h2, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, ⟨rfl, rfl⟩, by omega⟩
  · rintro ⟨rfl, rfl, ⟨rfl, rfl⟩, h1⟩
    exact ⟨by omega, rfl, by omega, rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, ⟨rfl, rfl⟩, h1⟩
    rw [glSign_of_eq p rfl]; ring
  · rintro ⟨h1, rfl, h2, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, ⟨rfl, rfl⟩, by omega⟩
  · rintro ⟨rfl, rfl, ⟨rfl, rfl⟩, h1⟩
    exact ⟨by omega, rfl, by omega, rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, ⟨rfl, rfl⟩, h1⟩
    rw [glSign_of_eq p rfl, mul_one]
  · rintro ⟨h1, rfl, h2, rfl, rfl⟩
    exact ⟨rfl, ⟨rfl, rfl⟩, by omega, by omega⟩
  · rintro ⟨rfl, ⟨rfl, rfl⟩, h1, h2⟩
    exact ⟨by omega, rfl, by omega, rfl, rfl⟩
  · rintro ⟨rfl, ⟨rfl, rfl⟩, h1, h2⟩
    unfold glSign sgn
    cases p a <;> cases p b <;> cases p r <;> simp

/-- **The trace form of `𝔤𝔩(M|L)` on the matrix units of positive degree.** For matrix units `x`, `y` the supertrace of
the product of the matrices `posMatrix` of `ad x` and `ad y` is `N str(xy) - str(x) str(y)`, where `N` is the
superdimension of the space of the indices whose column lies on one side of both columns of `x`. The second term is
missing if the first indices of `x` and `y` belong to the same column. -/
theorem posTrace_gl (x y : ι × ι) : posTrace (gl 𝕜 p) (fun x : ι × ι => c x.2 - c x.1) x y =
    strForm p x y * (∑ b, if (c x.1 < c b ∧ c x.2 < c b) ∨ (c b < c x.1 ∧ c b < c x.2) then σ b else 0) -
      if c x.1 = c y.1 then 0 else strace p x * strace p y := by
  obtain ⟨r, s⟩ := x
  obtain ⟨t, u⟩ := y
  rw [posTrace_eq_sum, Fintype.sum_prod_type]
  simp only [summand, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  -- the multiplications from the left and from the right
  have h1 : (∑ b, if (s = t ∧ r = u) ∧ c r < c b ∧ c s < c b then σ r * σ b else 0) +
      (∑ a, if (s = t ∧ r = u) ∧ c a < c r ∧ c a < c s then σ r * σ a else 0) = strForm p (r, s) (t, u) *
        ∑ b, if (c r < c b ∧ c s < c b) ∨ (c b < c r ∧ c b < c s) then σ b else 0 := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : s = t ∧ r = u
    · simp only [strForm, h, and_self, true_and, ite_true]
      by_cases h2 : c u < c b ∧ c t < c b
      · rw [ite_eq_left h2, ite_eq_right (by omega), ite_eq_left (Or.inl h2), add_zero]
      · by_cases h3 : c b < c u ∧ c b < c t
        · rw [ite_eq_right h2, ite_eq_left h3, ite_eq_left (Or.inr h3), zero_add]
        · rw [ite_eq_right h2, ite_eq_right h3, ite_eq_right (not_or.mpr ⟨h2, h3⟩), mul_zero, add_zero]
    · simp only [strForm, h, false_and, ite_false, add_zero, zero_mul]
  -- the operators that multiply with one matrix unit from each side
  have h2 : (if (r = s ∧ t = u) ∧ c t < c r then σ r * σ t else 0) +
      (if (r = s ∧ t = u) ∧ c r < c t then σ r * σ t else 0) =
        if c r = c t then 0 else strace p (r, s) * strace p (t, u) := by
    by_cases h : r = s ∧ t = u
    · simp only [strace, h, true_and, ite_true]
      split_ifs <;> first | omega | simp
    · rw [ite_eq_right fun h' => h h'.1, ite_eq_right fun h' => h h'.1, add_zero]
      have h3 : (strace p (r, s) * strace p (t, u) : 𝕜) = 0 := by
        by_cases h4 : r = s
        · rw [strace, strace, ite_eq_right fun h5 => h ⟨h4, h5⟩, mul_zero]
        · rw [strace, ite_eq_right h4, zero_mul]
      rw [h3, ite_self]
  linear_combination h1 - h2

end VertexAlgebraTools.DrinfeldSokolov
