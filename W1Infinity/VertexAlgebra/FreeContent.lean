module

public import W1Infinity.VertexAlgebra.SymbolIdentity
public import Mathlib.LinearAlgebra.Basis.Defs

import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Freely generated algebras of type `W_∞`

Let `τ` be a conformal vector and `w` a primary field of weight three. Suppose that the ordered
monomials in the derivatives of

`T = τ`, `W = w`, `W⁴ = W₍₁₎W/4`, `W⁵ = W₍₁₎W⁴/5`, …

form a basis of the vertex algebra, and that there is an automorphism (charge conjugation) with
`T ↦ T`, `W ↦ -W`. Then the operator products belong to the universal two-parameter family
(`exists_ope_of_free`): the weights and the parity leave no room for other terms.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

/-- The orderings of a list of two letters. -/
theorem eq_of_perm_pair {α : Type*} {l : List α} {x y : α} (h : l.Perm [x, y]) :
    l = [x, y] ∨ l = [y, x] := by
  obtain ⟨p, q, rfl⟩ := List.length_eq_two.mp h.length_eq
  have hp : p = x ∨ p = y := by simpa using h.mem_iff.mp (List.mem_cons_self (a := p) (l := [q]))
  rcases hp with rfl | rfl
  · left; rw [List.perm_singleton.mp ((List.perm_cons p).mp h)]
  · right; rw [List.perm_singleton.mp ((List.perm_cons p).mp (h.trans (List.Perm.swap _ _ _)))]

/-! ### Weight and parity of words -/

/-- The conformal weight of a word in `T, W, W⁴, …`. -/
def wordWt (l : List (ℕ × ℕ)) : ℕ := (l.map fun x => x.1 + x.2 + 2).sum

/-- The parity of a word: the sum of the indices of its letters. -/
def wordPar (l : List (ℕ × ℕ)) : ℕ := (l.map fun x => x.1).sum

@[simp] theorem wordWt_nil : wordWt [] = 0 := rfl

@[simp] theorem wordPar_nil : wordPar [] = 0 := rfl

@[simp] theorem wordWt_cons (x : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    wordWt (x :: l) = x.1 + x.2 + 2 + wordWt l := by simp [wordWt]

@[simp] theorem wordPar_cons (x : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    wordPar (x :: l) = x.1 + wordPar l := by simp [wordPar]

theorem wordWt_perm {l l' : List (ℕ × ℕ)} (h : l.Perm l') : wordWt l = wordWt l' :=
  (h.map _).sum_eq

theorem wordWt_eq_zero {l : List (ℕ × ℕ)} (h : wordWt l = 0) : l = [] := by
  rcases l with _ | ⟨x, l⟩
  · rfl
  · rw [wordWt_cons] at h; omega

theorem wordWt_ne_one (l : List (ℕ × ℕ)) : wordWt l ≠ 1 := by
  rcases l with _ | ⟨x, l⟩
  · simp
  · rw [wordWt_cons]; omega

/-- The only word of weight two is `T`. -/
theorem words_two {l : List (ℕ × ℕ)} (h : wordWt l = 2) : l = [(0, 0)] := by
  rcases l with _ | ⟨⟨s, r⟩, _ | ⟨⟨s', r'⟩, l⟩⟩
  · simp at h
  · have h1 : s = 0 ∧ r = 0 := by simp at h; exact h
    rw [h1.1, h1.2]
  · rw [wordWt_cons, wordWt_cons] at h; omega

/-- The words of weight three are `W` and `∂T`. -/
theorem words_three {l : List (ℕ × ℕ)} (h : wordWt l = 3) : l = [(1, 0)] ∨ l = [(0, 1)] := by
  rcases l with _ | ⟨⟨s, r⟩, _ | ⟨⟨s', r'⟩, l⟩⟩
  · simp at h
  · have h1 : s + r = 1 := by simp at h; omega
    have hs : s ≤ 1 := by omega
    interval_cases s
    · right; simp; omega
    · left; simp; omega
  · rw [wordWt_cons, wordWt_cons] at h; omega

/-- The odd words of weight six. -/
theorem words_six {l : List (ℕ × ℕ)} (h : wordWt l = 6) (h' : Odd (wordPar l)) :
    l = [(3, 1)] ∨ l = [(1, 3)] ∨ l = [(0, 0), (1, 1)] ∨ l = [(1, 1), (0, 0)] ∨
      l = [(0, 1), (1, 0)] ∨ l = [(1, 0), (0, 1)] := by
  rw [Nat.odd_iff] at h'
  rcases l with _ | ⟨⟨s, r⟩, _ | ⟨⟨s', r'⟩, _ | ⟨⟨s'', r''⟩, l⟩⟩⟩
  · simp at h
  · have h1 : s + r = 4 := by simp at h; omega
    have h2 : s % 2 = 1 := by simpa using h'
    have hs : s ≤ 4 := by omega
    interval_cases s
    · omega
    · right; left; simp; omega
    · omega
    · left; simp; omega
    · omega
  · have h1 : s + r + (s' + r') = 2 := by simp at h; omega
    have h2 : (s + s') % 2 = 1 := by simpa using h'
    have hs : s ≤ 1 := by omega
    have hs' : s' ≤ 1 := by omega
    have hr : r ≤ 1 := by omega
    interval_cases s <;> interval_cases s' <;> interval_cases r <;> simp <;> omega
  · rw [wordWt_cons, wordWt_cons, wordWt_cons] at h
    have h1 : s = 0 ∧ s' = 0 ∧ s'' = 0 ∧ wordWt l = 0 := by dsimp only at h; omega
    obtain ⟨rfl, rfl, rfl, h2⟩ := h1
    rw [wordWt_eq_zero h2] at h'
    simp at h'

section

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]

section Eigen

variable {c : R} {τ w : V}

/-- The zero mode of the conformal vector adds weights. -/
theorem weight_prod (h0 : ∀ x : V, prod (𝕜 := R) 0 τ x = T (𝕜 := R) x) {a b : V} {p q : R}
    (ha : prod (𝕜 := R) 1 τ a = p • a) (hb : prod (𝕜 := R) 1 τ b = q • b) (n : ℤ) :
    prod (𝕜 := R) 1 τ (prod (𝕜 := R) n a b) = (p + q - n - 1) • prod (𝕜 := R) n a b := by
  have h := comm_formula_nat (R := R) τ a b 1 n
  rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.cast_one, Nat.cast_zero, h0, ha, hb,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_smul, one_smul, map_smul, map_smul,
    LinearMap.smul_apply, prod_T_left] at h
  have e1 : (1 : ℤ) + n - 0 - 1 = n := by ring
  have e2 : (1 : ℤ) + n - 1 = n := by ring
  rw [e1, e2] at h
  rw [h]
  push_cast
  module

theorem spinGen_weight (h : PrimaryThree R c τ w) (s : ℕ) :
    prod (𝕜 := R) 1 τ (spinGen R τ w s) = ((s : R) + 2) • spinGen R τ w s := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    rcases s with _ | _ | s
    · rw [Nat.cast_zero, zero_add]; exact h.TT_one
    · have e : (((0 + 1 : ℕ) : R) + 2) = 3 := by push_cast; ring
      rw [e]; exact h.TW_one
    · change prod (𝕜 := R) 1 τ (ratInv R (s + 4) • prod (𝕜 := R) 1 w (spinGen R τ w (s + 1))) =
        _ • (ratInv R (s + 4) • prod (𝕜 := R) 1 w (spinGen R τ w (s + 1)))
      rw [map_smul, weight_prod h.T_zero h.TW_one (ih (s + 1) (by omega)), smul_comm]
      congr 2
      push_cast
      ring

/-- Words are eigenvectors of the zero mode of `T`. -/
theorem word_weight (h : PrimaryThree R c τ w) (l : List (ℕ × ℕ)) :
    prod (𝕜 := R) 1 τ (modeWord R (spinGen R τ w) l) =
      (wordWt l : R) • modeWord R (spinGen R τ w) l := by
  induction l with
  | nil => rw [modeWord_nil, wordWt_nil, Nat.cast_zero, zero_smul]; exact prod_vac_nonneg 1 τ (by omega)
  | cons x l ih =>
    rw [modeWord_cons, weight_prod h.T_zero (spinGen_weight h x.1) ih, wordWt_cons]
    congr 1
    push_cast
    ring

theorem spinGen_parity {θ : VertexAlgHom R V V} (h1 : θ τ = τ) (h2 : θ w = -w) (s : ℕ) :
    θ (spinGen R τ w s) = ((-1 : R) ^ s) • spinGen R τ w s := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    rcases s with _ | _ | s
    · rw [pow_zero, one_smul]; exact h1
    · rw [zero_add, pow_one, neg_one_smul]; exact h2
    · change θ (ratInv R (s + 4) • prod (𝕜 := R) 1 w (spinGen R τ w (s + 1))) = _ •
        (ratInv R (s + 4) • prod (𝕜 := R) 1 w (spinGen R τ w (s + 1)))
      rw [map_smul, VertexAlgHom.map_prod, h2, ih (s + 1) (by omega), map_smul, map_neg,
        LinearMap.neg_apply, pow_succ (-1 : R) (s + 1)]
      module

theorem word_parity {θ : VertexAlgHom R V V} (h1 : θ τ = τ) (h2 : θ w = -w) (l : List (ℕ × ℕ)) :
    θ (modeWord R (spinGen R τ w) l) = ((-1 : R) ^ wordPar l) • modeWord R (spinGen R τ w) l := by
  induction l with
  | nil => rw [modeWord_nil, wordPar_nil, pow_zero, one_smul, VertexAlgHom.map_vac]
  | cons x l ih =>
    rw [modeWord_cons, VertexAlgHom.map_prod, spinGen_parity h1 h2, ih, wordPar_cons, map_smul,
      map_smul, LinearMap.smul_apply, smul_smul, pow_add, mul_comm]

end Eigen

/-! ### Eigenvectors in a basis -/

section Basis

variable {β : Type*} (B : Module.Basis β R V)

omit [Algebra ℚ R] [VertexAlgebra R V] in
/-- Coefficients of an eigenvector vanish on basis vectors whose eigenvalue differs from its own by a unit. -/
theorem repr_eq_zero_of_eigen {F : V →ₗ[R] V} {e : β → R} (hF : ∀ b, F (B b) = e b • B b) {ν : R}
    {x : V} (hx : F x = ν • x) {b : β} (hu : IsUnit (e b - ν)) : B.repr x b = 0 := by
  classical
  have h1 : B.repr (F x) b = e b * B.repr x b := by
    conv_lhs => rw [← B.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum,
      map_sum, map_sum]
    rw [Finsupp.finsetSum_apply]
    have h2 : ∀ i ∈ (B.repr x).support, (B.repr (F (B.repr x i • B i))) b =
        if i = b then e b * B.repr x b else 0 := by
      intro i _
      rw [map_smul, hF, smul_smul, map_smul, B.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
      split
      · rename_i h; rw [h, smul_eq_mul, mul_one, mul_comm]
      · rw [smul_zero]
    rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq']
    split
    · rfl
    · rename_i h; rw [Finsupp.notMem_support_iff.mp h, mul_zero]
  rw [hx, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
  have h3 : (e b - ν) * B.repr x b = 0 := by rw [sub_mul, ← h1, sub_self]
  exact (hu.mul_right_eq_zero).mp h3

omit [Algebra ℚ R] [VertexAlgebra R V] in
theorem mem_of_repr {S : Submodule R V} {x : V} (h : ∀ b, B.repr x b ≠ 0 → B b ∈ S) : x ∈ S := by
  rw [← B.linearCombination_repr x, Finsupp.linearCombination_apply]
  exact Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _ (h b (Finsupp.mem_support_iff.mp hb))

omit [AddCommGroup V] [Module R V] [VertexAlgebra R V] in
variable (R) in
theorem isUnit_intCast {n : ℤ} (hn : n ≠ 0) : IsUnit (n : R) := by
  have h : IsUnit (algebraMap ℚ R n) := (IsUnit.mk0 (n : ℚ) (by exact_mod_cast hn)).map _
  rwa [map_intCast] at h

end Basis

/-! ### Spin content of a freely generated algebra -/

section Free

variable {c : R} {τ w : V}

theorem modeWord_single (g : ℕ → V) (s r : ℕ) : modeWord R g [(s, r)] =
    invFact R r • ((T (𝕜 := R))^[r]) (g s) := by
  rw [modeWord_cons, modeWord_nil]; exact prod_neg_succ_vac _ _

theorem spinGen_three_eq : spinGen R τ w 3 = (ratInv R 5 * ratInv R 4) •
    prod (𝕜 := R) 1 w (prod (𝕜 := R) 1 w w) := by
  change ratInv R 5 • prod (𝕜 := R) 1 w (ratInv R 4 • prod (𝕜 := R) 1 w w) = _
  rw [map_smul, smul_smul]

/-- The word `∂^r W ∂^{r'} T / (r! r'!)` in the opposite order, up to a multiple of `∂^{r+r'+2} W`. -/
theorem word_swap (h : PrimaryThree R c τ w) (r r' : ℕ) :
    modeWord R (spinGen R τ w) [(1, r), (0, r')] = modeWord R (spinGen R τ w) [(0, r'), (1, r)] +
      ((1 + 2 * (r' : R) - r) * invFact R (r + r' + 2)) •
        ((T (𝕜 := R))^[r + r' + 2]) w := by
  simp only [modeWord_cons, modeWord_nil]
  change prod (𝕜 := R) (-1 - (r : ℤ)) w (prod (𝕜 := R) (-1 - (r' : ℤ)) τ (vac (𝕜 := R))) =
    prod (𝕜 := R) (-1 - (r' : ℤ)) τ (prod (𝕜 := R) (-1 - (r : ℤ)) w (vac (𝕜 := R))) + _
  have e : -1 - (r : ℤ) + (-1 - (r' : ℤ)) - 1 = -1 - ((r + r' + 2 : ℕ) : ℤ) := by push_cast; ring
  rw [h.mode_int, e, prod_neg_succ_vac (r + r' + 2), smul_smul]
  congr 3
  push_cast
  ring

/-- The span of the four odd fields of weight six. -/
def oddSix (R : Type*) {V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]
    [VertexAlgebra R V] (τ w : V) : Submodule R V := Submodule.span R
  {T (𝕜 := R) (prod (𝕜 := R) 1 w (prod (𝕜 := R) 1 w w)),
    prod (𝕜 := R) (-1) τ (T (𝕜 := R) w), prod (𝕜 := R) (-1) (T (𝕜 := R) τ) w,
    T (𝕜 := R) (T (𝕜 := R) (T (𝕜 := R) w))}

/-- The odd words of weight six lie in the span of the four expected fields. -/
theorem words_six_mem (h : PrimaryThree R c τ w) {l : List (ℕ × ℕ)} (hl : wordWt l = 6)
    (hl' : Odd (wordPar l)) : modeWord R (spinGen R τ w) l ∈ oddSix R τ w := by
  have m1 : T (𝕜 := R) (prod (𝕜 := R) 1 w (prod (𝕜 := R) 1 w w)) ∈ oddSix R τ w :=
    Submodule.subset_span (Or.inl rfl)
  have m2 : prod (𝕜 := R) (-1) τ (T (𝕜 := R) w) ∈ oddSix R τ w :=
    Submodule.subset_span (Or.inr (Or.inl rfl))
  have m3 : prod (𝕜 := R) (-1) (T (𝕜 := R) τ) w ∈ oddSix R τ w :=
    Submodule.subset_span (Or.inr (Or.inr (Or.inl rfl)))
  have m4 : T (𝕜 := R) (T (𝕜 := R) (T (𝕜 := R) w)) ∈ oddSix R τ w :=
    Submodule.subset_span (Or.inr (Or.inr (Or.inr rfl)))
  -- the words `T ∂W` and `∂T W`
  have k1 : modeWord R (spinGen R τ w) [(0, 0), (1, 1)] ∈ oddSix R τ w := by
    have e : modeWord R (spinGen R τ w) [(0, 0), (1, 1)] = prod (𝕜 := R) (-1) τ (T (𝕜 := R) w) := by
      rw [modeWord_cons, modeWord_single, invFact_one, one_smul]
      change prod (𝕜 := R) (-1 - ((0 : ℕ) : ℤ)) τ _ = _
      rw [Nat.cast_zero, sub_zero]; rfl
    rw [e]; exact m2
  have k2 : modeWord R (spinGen R τ w) [(0, 1), (1, 0)] ∈ oddSix R τ w := by
    have e : modeWord R (spinGen R τ w) [(0, 1), (1, 0)] = prod (𝕜 := R) (-1) (T (𝕜 := R) τ) w := by
      rw [modeWord_cons, modeWord_single, invFact_zero, one_smul, prod_T_left]
      change prod (𝕜 := R) (-1 - ((1 : ℕ) : ℤ)) τ w = _
      rw [Nat.cast_one]
      norm_num
    rw [e]; exact m3
  rcases words_six hl hl' with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [modeWord_single, invFact_one, one_smul, spinGen_three_eq, Function.iterate_one,
      LinearMap.map_smul (T (𝕜 := R)) (ratInv R 5 * ratInv R 4)]
    exact Submodule.smul_mem _ _ m1
  · rw [modeWord_single]; exact Submodule.smul_mem _ _ m4
  · exact k1
  · rw [word_swap h]; exact add_mem k1 (Submodule.smul_mem _ _ m4)
  · exact k2
  · rw [word_swap h]; exact add_mem k2 (Submodule.smul_mem _ _ m4)

variable {β : Type*} {B : Module.Basis β R V} {L : β → List (ℕ × ℕ)}
  (hB : ∀ b, B b = derivWord R (spinGen R τ w) (L b))

include hB in
theorem basis_weight (h : PrimaryThree R c τ w) (b : β) :
    prod (𝕜 := R) 1 τ (B b) = (wordWt (L b) : R) • B b := by
  rw [hB, derivWord_eq, map_smul, word_weight h, smul_comm]

include hB in
theorem basis_parity {θ : VertexAlgHom R V V} (h1 : θ τ = τ) (h2 : θ w = -w) (b : β) :
    θ (B b) = ((-1 : R) ^ wordPar (L b)) • B b := by
  rw [hB, derivWord_eq, map_smul, word_parity h1 h2, smul_comm]

include hB in
/-- An eigenvector of the zero mode of `T` is a combination of words of its weight. -/
theorem mem_of_weight_free (h : PrimaryThree R c τ w) {n : ℤ} {x : V}
    (hx : prod (𝕜 := R) 1 τ x = (n : R) • x) {S : Submodule R V}
    (hS : ∀ l, (wordWt l : ℤ) = n → modeWord R (spinGen R τ w) l ∈ S) : x ∈ S := by
  refine mem_of_repr B fun b hb => ?_
  have hn : (wordWt (L b) : ℤ) = n := by
    by_contra hne
    refine hb (repr_eq_zero_of_eigen B (F := prod (𝕜 := R) 1 τ) (basis_weight hB h) hx ?_)
    have h1 := isUnit_intCast R (sub_ne_zero.mpr hne)
    push_cast at h1
    exact h1
  rw [hB, derivWord_eq]
  exact Submodule.smul_mem _ _ (hS _ hn)

include hB in
/-- An odd eigenvector is a combination of odd words of its weight. -/
theorem mem_of_weight_odd_free (h : PrimaryThree R c τ w) {θ : VertexAlgHom R V V} (h1 : θ τ = τ)
    (h2 : θ w = -w) {n : ℤ} {x : V} (hx : prod (𝕜 := R) 1 τ x = (n : R) • x) (hodd : θ x = -x)
    {S : Submodule R V}
    (hS : ∀ l, (wordWt l : ℤ) = n → Odd (wordPar l) → modeWord R (spinGen R τ w) l ∈ S) :
    x ∈ S := by
  refine mem_of_repr B fun b hb => ?_
  have hn : (wordWt (L b) : ℤ) = n := by
    by_contra hne
    refine hb (repr_eq_zero_of_eigen B (F := prod (𝕜 := R) 1 τ) (basis_weight hB h) hx ?_)
    have h1 := isUnit_intCast R (sub_ne_zero.mpr hne)
    push_cast at h1
    exact h1
  have hp : Odd (wordPar (L b)) := by
    by_contra hne
    rw [Nat.not_odd_iff_even] at hne
    refine hb (repr_eq_zero_of_eigen B (F := θ.toLinearMap) (basis_parity hB h1 h2) (ν := -1)
      (hodd.trans (neg_one_smul R x).symm) ?_)
    have h3 := isUnit_intCast R (n := 2) (by norm_num)
    rw [hne.neg_one_pow]
    push_cast at h3
    have e : (1 : R) - -1 = 2 := by ring
    rwa [e]
  rw [hB, derivWord_eq]
  exact Submodule.smul_mem _ _ (hS _ hn hp)

include hB in
/-- **Spin content of a freely generated algebra with charge conjugation.** -/
theorem spinContent_of_free (h : PrimaryThree R c τ w) {θ : VertexAlgHom R V V} (h1 : θ τ = τ)
    (h2 : θ w = -w) : SpinContent R c τ w := by
  refine SpinContent.of_weights h (fun d x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
    (fun x hx => ?_) (fun x hx => ?_) ?_
  · have h3 : x ∈ (⊥ : Submodule R V) := by
      refine mem_of_weight_free hB h (n := -((d : ℤ) + 1)) (by rw [hx]; push_cast; rfl)
        fun l hl => ?_
      omega
    exact (Submodule.mem_bot R).mp h3
  · have h3 : x ∈ Submodule.span R {vac (𝕜 := R) (V := V)} := by
      refine mem_of_weight_free hB h (n := 0) (by rw [hx]; simp) fun l hl => ?_
      have hl' : wordWt l = 0 := by exact_mod_cast hl
      rw [wordWt_eq_zero hl']
      exact Submodule.subset_span rfl
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h3
    exact ⟨a, ha.symm⟩
  · have h3 : x ∈ (⊥ : Submodule R V) := by
      refine mem_of_weight_free hB h (n := 1) (by rw [hx]; simp) fun l hl => ?_
      exact absurd (by exact_mod_cast hl) (wordWt_ne_one l)
    exact (Submodule.mem_bot R).mp h3
  · have h3 : x ∈ Submodule.span R {τ} := by
      refine mem_of_weight_free hB h (n := 2) (by rw [hx]; push_cast; rfl) fun l hl => ?_
      have hl' : wordWt l = 2 := by exact_mod_cast hl
      rw [words_two hl', modeWord_single, invFact_zero, one_smul]
      exact Submodule.subset_span rfl
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h3
    exact ⟨a, ha.symm⟩
  · have h3 : x ∈ Submodule.span R {w, T (𝕜 := R) τ} := by
      refine mem_of_weight_free hB h (n := 3) (by rw [hx]; push_cast; rfl) fun l hl => ?_
      rcases words_three (by exact_mod_cast hl) with rfl | rfl
      · rw [modeWord_single, invFact_zero, one_smul]
        exact Submodule.subset_span (Set.mem_insert _ _)
      · rw [modeWord_single, invFact_one, one_smul]
        exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
    obtain ⟨a, b, h4⟩ := Submodule.mem_span_pair.mp h3
    exact ⟨a, b, h4.symm⟩
  · have h3 : prod (𝕜 := R) 0 w (prod (𝕜 := R) 1 w w) ∈ oddSix R τ w := by
      refine mem_of_weight_odd_free hB h h1 h2 (n := 6) ?_ ?_ fun l hl hl' =>
        words_six_mem h (by exact_mod_cast hl) hl'
      · rw [weight_prod h.T_zero h.TW_one (weight_prod h.T_zero h.TW_one h.TW_one 1)]
        congr 1; push_cast; ring
      · rw [VertexAlgHom.map_prod, VertexAlgHom.map_prod, h2]
        simp only [map_neg, LinearMap.neg_apply, neg_neg]
    unfold oddSix at h3
    obtain ⟨a, y, hy, e1⟩ := Submodule.mem_span_insert.mp h3
    obtain ⟨b, z, hz, e2⟩ := Submodule.mem_span_insert.mp hy
    obtain ⟨d, e, e3⟩ := Submodule.mem_span_pair.mp hz
    exact ⟨a, b, d, e, by rw [e1, e2, ← e3]; module⟩

variable (hL : ∀ l, ∃ b, (L b).Perm l)

include hB hL in
/-- `W⁵`, `TW` and `∂²W` are linearly independent in a freely generated algebra. -/
theorem weight_five_free (h : PrimaryThree R c τ w) (a b d : R)
    (h0 : a • prod (𝕜 := R) 1 w (prod (𝕜 := R) 1 w w) + b • prod (𝕜 := R) (-1) τ w +
      d • T (𝕜 := R) (T (𝕜 := R) w) = 0) : a = 0 ∧ b = 0 ∧ d = 0 := by
  obtain ⟨i, hi⟩ := hL [(3, 0)]
  obtain ⟨j, hj⟩ := hL [(0, 0), (1, 0)]
  obtain ⟨k, hk⟩ := hL [(1, 2)]
  have hij : i ≠ j := fun e => by have := (hi.symm.trans (e ▸ hj)).length_eq; simp at this
  have hjk : j ≠ k := fun e => by have := (hj.symm.trans (e ▸ hk)).length_eq; simp at this
  have hik : i ≠ k := fun e => by
    have := (hi.symm.trans (e ▸ hk)).mem_iff (a := (3, 0)); simp at this
  have ei : B i = (ratInv R 5 * ratInv R 4) • prod (𝕜 := R) 1 w (prod (𝕜 := R) 1 w w) := by
    rw [hB, List.perm_singleton.mp hi, derivWord_cons, derivWord_nil, prod_neg_one_vac,
      ← spinGen_three_eq]
    rfl
  have ek : B k = T (𝕜 := R) (T (𝕜 := R) w) := by
    rw [hB, List.perm_singleton.mp hk, derivWord_cons, derivWord_nil, prod_neg_one_vac]; rfl
  -- the monomial `TW`, in either order
  have hTW : modeWord R (spinGen R τ w) [(0, 0), (1, 0)] = prod (𝕜 := R) (-1) τ w := by
    rw [modeWord_cons, modeWord_single, invFact_zero, one_smul]
    change prod (𝕜 := R) (-1 - ((0 : ℕ) : ℤ)) τ _ = _
    rw [Nat.cast_zero, sub_zero]; rfl
  obtain ⟨κ, ej⟩ : ∃ κ : R, B j = prod (𝕜 := R) (-1) τ w + κ • T (𝕜 := R) (T (𝕜 := R) w) := by
    have hf : ∀ l ∈ [[((0, 0) : ℕ × ℕ), (1, 0)], [(1, 0), (0, 0)]],
        derivWord R (spinGen R τ w) l = modeWord R (spinGen R τ w) l := by
      intro l hl
      rw [derivWord_eq]
      have e : wordFactorial l = 1 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> rfl
      rw [e, Nat.cast_one, one_smul]
    rcases eq_of_perm_pair hj with hj' | hj'
    · exact ⟨0, by rw [hB, hj', hf _ (by simp), hTW, zero_smul, add_zero]⟩
    · refine ⟨(1 + 2 * ((0 : ℕ) : R) - ((0 : ℕ) : R)) * invFact R (0 + 0 + 2), ?_⟩
      rw [hB, hj', hf _ (by simp), word_swap h, hTW]
      rfl
  have h5 := mul_ratInv R (n := 5) (by norm_num)
  have h4 := mul_ratInv R (n := 4) (by norm_num)
  have h20 := mul_ratInv R (n := 20) (by norm_num)
  push_cast at h4 h5 h20
  have e1 : prod (𝕜 := R) 1 w (prod (𝕜 := R) 1 w w) = (20 : R) • B i := by
    rw [ei, smul_smul]
    have e : (20 : R) * (ratInv R 5 * ratInv R 4) = 1 := by
      linear_combination (4 * ratInv R 4) * h5 + h4
    rw [e, one_smul]
  have e2 : prod (𝕜 := R) (-1) τ w = B j - κ • B k := by rw [ej, ek, add_sub_cancel_right]
  rw [e1, e2, ← ek] at h0
  have key : ∀ m, a * 20 * (Finsupp.single i (1 : R)) m + b * (Finsupp.single j (1 : R)) m +
      (d - b * κ) * (Finsupp.single k (1 : R)) m = 0 := by
    intro m
    have h1 := congrArg (fun x => B.repr x m) h0
    simp only [map_add, map_sub, map_smul, Module.Basis.repr_self, Finsupp.add_apply,
      Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, map_zero, Finsupp.zero_apply] at h1
    linear_combination h1
  have ki := key i
  have kj := key j
  have kk := key k
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne hik] at ki
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij.symm, Finsupp.single_eq_of_ne hjk] at kj
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hik.symm, Finsupp.single_eq_of_ne hjk.symm]
    at kk
  have hb : b = 0 := by linear_combination kj
  exact ⟨by linear_combination ratInv R 20 * ki - a * h20, hb, by linear_combination kk + κ * hb⟩

include hB hL in
theorem smul_Tw_free (a : R) (h0 : a • T (𝕜 := R) w = 0) : a = 0 := by
  obtain ⟨i, hi⟩ := hL [(1, 1)]
  have ei : B i = T (𝕜 := R) w := by
    rw [hB, List.perm_singleton.mp hi, derivWord_cons, derivWord_nil, prod_neg_one_vac]; rfl
  rw [← ei] at h0
  have h1 := congrArg (fun x => B.repr x i) h0
  simpa only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
    smul_eq_mul, mul_one, map_zero, Finsupp.zero_apply] using h1

include hB hL in
/-- **Operator products of a freely generated algebra.** Let `T` be a conformal vector and `W` a primary
field of weight three such that the ordered monomials in the derivatives of `T, W, W⁴, W⁵, …` form a
basis, and suppose that there is a charge conjugation. Then all operator products belong to the
universal two-parameter family. -/
theorem exists_ope_of_free (h : PrimaryThree R c τ w) {θ : VertexAlgHom R V V} (h1 : θ τ = τ)
    (h2 : θ w = -w) : ∃ μ ρ : R, WInfinityOPE R c μ ρ τ w :=
  (spinContent_of_free hB h h1 h2).exists_ope (weight_five_free hB hL h) (smul_Tw_free hB hL)

include hB hL in
/-- The fields `T∂W`, `∂T W`, `∂³W` of weight six are independent. -/
theorem weight_six_free (h : PrimaryThree R c τ w) (a b d : R)
    (h0 : a • prod (𝕜 := R) (-1) τ (T (𝕜 := R) w) + b • prod (𝕜 := R) (-1) (T (𝕜 := R) τ) w +
      d • T (𝕜 := R) (T (𝕜 := R) (T (𝕜 := R) w)) = 0) : a = 0 ∧ b = 0 ∧ d = 0 := by
  obtain ⟨i, hi⟩ := hL [(0, 0), (1, 1)]
  obtain ⟨j, hj⟩ := hL [(0, 1), (1, 0)]
  obtain ⟨k, hk⟩ := hL [(1, 3)]
  have hij : i ≠ j := fun e => by
    have := (hi.symm.trans (e ▸ hj)).mem_iff (a := (0, 0)); simp at this
  have hjk : j ≠ k := fun e => by have := (hj.symm.trans (e ▸ hk)).length_eq; simp at this
  have hik : i ≠ k := fun e => by have := (hi.symm.trans (e ▸ hk)).length_eq; simp at this
  have ek : B k = T (𝕜 := R) (T (𝕜 := R) (T (𝕜 := R) w)) := by
    rw [hB, List.perm_singleton.mp hk, derivWord_cons, derivWord_nil, prod_neg_one_vac]; rfl
  have hf : ∀ l ∈ [[((0, 0) : ℕ × ℕ), (1, 1)], [(1, 1), (0, 0)], [(0, 1), (1, 0)], [(1, 0), (0, 1)]],
      derivWord R (spinGen R τ w) l = modeWord R (spinGen R τ w) l := by
    intro l hl
    rw [derivWord_eq]
    have e : wordFactorial l = 1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl <;> rfl
    rw [e, Nat.cast_one, one_smul]
  have h1 : modeWord R (spinGen R τ w) [(0, 0), (1, 1)] = prod (𝕜 := R) (-1) τ (T (𝕜 := R) w) := by
    rw [modeWord_cons, modeWord_single, invFact_one, one_smul]
    change prod (𝕜 := R) (-1 - ((0 : ℕ) : ℤ)) τ _ = _
    rw [Nat.cast_zero, sub_zero]; rfl
  have h2 : modeWord R (spinGen R τ w) [(0, 1), (1, 0)] = prod (𝕜 := R) (-1) (T (𝕜 := R) τ) w := by
    rw [modeWord_cons, modeWord_single, invFact_zero, one_smul, prod_T_left]
    change prod (𝕜 := R) (-1 - ((1 : ℕ) : ℤ)) τ w = _
    rw [Nat.cast_one]
    norm_num
  obtain ⟨κ, ei⟩ : ∃ κ : R, B i = prod (𝕜 := R) (-1) τ (T (𝕜 := R) w) +
      κ • T (𝕜 := R) (T (𝕜 := R) (T (𝕜 := R) w)) := by
    rcases eq_of_perm_pair hi with hi' | hi'
    · exact ⟨0, by rw [hB, hi', hf _ (by simp), h1, zero_smul, add_zero]⟩
    · refine ⟨(1 + 2 * ((0 : ℕ) : R) - ((1 : ℕ) : R)) * invFact R (1 + 0 + 2), ?_⟩
      rw [hB, hi', hf _ (by simp), word_swap h, h1]
      rfl
  obtain ⟨κ', ej⟩ : ∃ κ : R, B j = prod (𝕜 := R) (-1) (T (𝕜 := R) τ) w +
      κ • T (𝕜 := R) (T (𝕜 := R) (T (𝕜 := R) w)) := by
    rcases eq_of_perm_pair hj with hj' | hj'
    · exact ⟨0, by rw [hB, hj', hf _ (by simp), h2, zero_smul, add_zero]⟩
    · refine ⟨(1 + 2 * ((1 : ℕ) : R) - ((0 : ℕ) : R)) * invFact R (0 + 1 + 2), ?_⟩
      rw [hB, hj', hf _ (by simp), word_swap h, h2]
      rfl
  have e1 : prod (𝕜 := R) (-1) τ (T (𝕜 := R) w) = B i - κ • B k := by
    rw [ei, ek, add_sub_cancel_right]
  have e2 : prod (𝕜 := R) (-1) (T (𝕜 := R) τ) w = B j - κ' • B k := by
    rw [ej, ek, add_sub_cancel_right]
  rw [e1, e2, ← ek] at h0
  have key : ∀ m, a * (Finsupp.single i (1 : R)) m + b * (Finsupp.single j (1 : R)) m +
      (d - a * κ - b * κ') * (Finsupp.single k (1 : R)) m = 0 := by
    intro m
    have h1 := congrArg (fun x => B.repr x m) h0
    simp only [map_add, map_sub, map_smul, Module.Basis.repr_self, Finsupp.add_apply,
      Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, map_zero, Finsupp.zero_apply] at h1
    linear_combination h1
  have ki := key i
  have kj := key j
  have kk := key k
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne hik] at ki
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij.symm, Finsupp.single_eq_of_ne hjk] at kj
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hik.symm, Finsupp.single_eq_of_ne hjk.symm]
    at kk
  have ha : a = 0 := by linear_combination ki
  have hb : b = 0 := by linear_combination kj
  exact ⟨ha, hb, by linear_combination kk + κ * ha + κ' * hb⟩

include hB hL in
/-- In a freely generated algebra the constants `(c, μ, ρ)` are determined by `T` and `W`. -/
theorem constants_unique {c' μ ρ μ' ρ' : R} (h : WInfinityOPE R c μ ρ τ w)
    (h' : WInfinityOPE R c' μ' ρ' τ w) : c = c' ∧ μ = μ' ∧ ρ = ρ' := by
  have h2 := mul_ratInv R (n := 2) (by norm_num)
  have h5 := mul_ratInv R (n := 5) (by norm_num)
  push_cast at h2 h5
  -- the vacuum and `T` are basis vectors
  have hv : ∀ x : R, x • vac (𝕜 := R) (V := V) = 0 → x = 0 := by
    intro x hx
    obtain ⟨i, hi⟩ := hL []
    have ei : B i = vac (𝕜 := R) := by rw [hB, List.perm_nil.mp hi, derivWord_nil]
    rw [← ei] at hx
    have h1 := congrArg (fun x => B.repr x i) hx
    simpa only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one, map_zero, Finsupp.zero_apply] using h1
  have hτ : ∀ x : R, x • τ = 0 → x = 0 := by
    intro x hx
    obtain ⟨i, hi⟩ := hL [(0, 0)]
    have ei : B i = τ := by
      rw [hB, List.perm_singleton.mp hi, derivWord_cons, derivWord_nil, prod_neg_one_vac]; rfl
    rw [← ei] at hx
    have h1 := congrArg (fun x => B.repr x i) hx
    simpa only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one, map_zero, Finsupp.zero_apply] using h1
  have hc : c = c' := by
    have h3 := hv (ratInv R 2 * c - ratInv R 2 * c') (by
      rw [sub_smul, ← h.TT_three, ← h'.TT_three, sub_self])
    linear_combination 2 * h3 - (c - c') * h2
  have hμ : μ = μ' := by
    have h3 := hτ (2 * μ - 2 * μ') (by rw [sub_smul, ← h.WW_three, ← h'.WW_three, sub_self])
    linear_combination ratInv R 2 * h3 - (μ - μ') * h2
  refine ⟨hc, hμ, ?_⟩
  have h3 := weight_six_free hB hL h.primaryThree (32 * ratInv R 5 * (ρ - ρ'))
    (-(48 * ratInv R 5 * (ρ - ρ')))
    (2 * ratInv R 15 * (2 * ρ * (c - 1) - 5 * μ) - 2 * ratInv R 15 * (2 * ρ' * (c' - 1) - 5 * μ')) (by
      have h4 := h.WW₄_zero.symm.trans h'.WW₄_zero
      rw [← sub_eq_zero] at h4
      rw [← h4]
      module)
  have h32 := mul_ratInv R (n := 32) (by norm_num)
  push_cast at h32
  linear_combination (5 * ratInv R 32) * h3.1 - (32 * ratInv R 32 * (ρ - ρ')) * h5 - (ρ - ρ') * h32

end Free

end

end W1Infinity
