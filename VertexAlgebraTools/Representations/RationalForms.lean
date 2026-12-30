module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import VertexAlgebraTools.Representations.CompleteReducibility
public import VertexAlgebraTools.Representations.SymmetricPowers

import Mathlib.Tactic.LinearCombination

/-!
# Examples of representations with a positive rational form

The representations of `𝔤𝔩(M|L)` with a positive rational form (`GlRep.HasRationalForm`) are completely reducible, if
they have a finite basis (`Representations.CompleteReducibility`). This file shows that the following representations
have such a form:

* the defining representation (`hasRationalForm_vectorRep`) and its symmetric powers (`hasRationalForm_sym`),
* tensor products of representations with a positive rational form (`HasRationalForm.tensor`), their restrictions to a
  smaller index set (`HasRationalForm.restrict`), and the same representations with other parities
  (`HasRationalForm.shift`, `HasRationalForm.changeParity`).

The theorem on the decomposition into irreducible representations (`HasRationalForm.exists_decomposition`) also needs
that the parity of a basis vector is determined by its weight up to a constant (`GlRep.IsBalanced`). This holds for the
symmetric powers (`isBalanced_sym`, `isBalanced_sym_changeParity`), for tensor products (`IsBalanced.tensor`), and for
restrictions to an index set that contains all odd indices (`IsBalanced.restrict`). The field has characteristic zero.

*Proofs.* For the defining representation the basis `e_a` is orthonormal. For the tensor product one takes the product
of the forms. For the symmetric powers the monomials are orthogonal, and `(e^m, e^m) = ∏ (m a)!`, where the product runs
over the even variables. The derivative with respect to `e_a` is adjoint to the multiplication with `e_a`, so
`E_ba = e_b ∂/∂e_a` is adjoint to `E_ab = e_a ∂/∂e_b`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open LinearOPE

namespace GlRep

variable {K : Type*} [Field K] [CharZero K] {I : Type*} [DecidableEq I] {p : I → Parity} {J J' : Type*}
  {ρ : GlRep K p J} {σ : GlRep K p J'}

/-! ### Rational forms -/

section Forms

omit [CharZero K] in
/-- If a representation has a positive rational form, then so does its restriction to a smaller index set. -/
theorem HasRationalForm.restrict (h : ρ.HasRationalForm) {I' : Type*} [DecidableEq I'] {e : I' → I}
    (he : Function.Injective e) : (ρ.restrict he).HasRationalForm := by
  obtain ⟨c, h1, h2, h3⟩ := h
  exact ⟨c, h1, fun x => h2 (e x.1, e x.2), fun a b => h3 (e a) (e b)⟩

omit [CharZero K] in
/-- If a representation has a positive rational form, then so does the representation with shifted parities. -/
theorem HasRationalForm.shift (h : ρ.HasRationalForm) (q : Parity) : (ρ.shift q).HasRationalForm := by
  obtain ⟨c, h1, h2, h3⟩ := h
  exact ⟨c, h1, h2, h3⟩

omit [CharZero K] in
/-- If a representation has a positive rational form, then so does the representation for other parities of the indices.
-/
theorem HasRationalForm.changeParity (h : ρ.HasRationalForm) {p' : I → Parity} (hp : ∀ a b, p a + p b = p' a + p' b) :
    (ρ.changeParity hp).HasRationalForm := by
  obtain ⟨c, h1, h2, h3⟩ := h
  exact ⟨c, h1, h2, h3⟩

omit [CharZero K] in
/-- **The defining representation has a positive rational form**: the basis `e_a` is orthonormal. -/
theorem hasRationalForm_vectorRep : (vectorRep K p).HasRationalForm := by
  have h1 : ∀ (x : I × I) j i, (vectorRep K p).act x j i = if x.2 = j ∧ x.1 = i then 1 else 0 := fun x j i => by
    change (if x.2 = j then Finsupp.single x.1 1 else 0 : I →₀ K) i = _
    by_cases h : x.2 = j
    · rw [ite_eq_left h, Finsupp.single_apply]
      simp only [h, true_and]
    · rw [ite_eq_right h, ite_eq_right fun h' => h h'.1]
      rfl
  refine ⟨fun _ => 1, fun _ => one_pos, fun x j i => ⟨if x.2 = j ∧ x.1 = i then 1 else 0, ?_⟩, fun a b i j => ?_⟩
  · rw [h1]
    split_ifs <;> simp
  · rw [h1, h1]
    simp only [and_comm]

/-- **The tensor product** of two representations with positive rational forms has a positive rational form. -/
theorem HasRationalForm.tensor (hρ : ρ.HasRationalForm) (hσ : σ.HasRationalForm) :
    (ρ.tensor σ).HasRationalForm := by
  classical
  obtain ⟨c, h1, h2, h3⟩ := hρ
  obtain ⟨d, h1', h2', h3'⟩ := hσ
  -- the matrix entries of the tensor product
  have key : ∀ x j j' i i', (ρ.tensor σ).act x (j, j') (i, i') = ρ.act x j i * (if j' = i' then 1 else 0) +
      Parity.koszulSign K (p x.1 + p x.2) (ρ.par i) * (if j = i then 1 else 0) * σ.act x j' i' := fun x j j' i i' => by
    change (coordTensor (ρ.act x j) (Finsupp.single j' 1) +
      coordTensor (ρ.signOp (p x.1 + p x.2) (Finsupp.single j 1)) (σ.act x j')) (i, i') = _
    rw [Finsupp.add_apply, coordTensor_apply, coordTensor_apply, signOp_apply, Finsupp.single_apply,
      Finsupp.single_apply]
  refine ⟨fun j => c j.1 * d j.2, fun j => mul_pos (h1 _) (h1' _), ?_, ?_⟩
  · rintro x ⟨j, j'⟩ ⟨i, i'⟩
    obtain ⟨q, hq⟩ := h2 x j i
    obtain ⟨q', hq'⟩ := h2' x j' i'
    refine ⟨q * (if j' = i' then 1 else 0) + Parity.koszulSign ℚ (p x.1 + p x.2) (ρ.par i) * (if j = i then 1 else 0) *
      q', ?_⟩
    rw [key, hq, hq']
    have h4 : Parity.koszulSign K (p x.1 + p x.2) (ρ.par i) =
        ((Parity.koszulSign ℚ (p x.1 + p x.2) (ρ.par i) : ℚ) : K) := by
      cases p x.1 + p x.2 <;> cases ρ.par i <;> simp [Parity.koszulSign]
    rw [h4]
    split_ifs <;> push_cast <;> ring
  · rintro a b ⟨i, i'⟩ ⟨j, j'⟩
    rw [key, key]
    have h4 := h3 a b i j
    have h5 := h3' a b i' j'
    dsimp only
    rw [Parity.add_comm (p b) (p a)]
    push_cast
    by_cases hj : j = i <;> by_cases hj' : j' = i'
    · subst hj; subst hj'
      simp only [ite_true]
      linear_combination (d j' : K) * h4 + Parity.koszulSign K (p a + p b) (ρ.par j) * (c j : K) * h5
    · subst hj
      simp only [ite_true, ite_eq_right hj', ite_eq_right (Ne.symm hj')]
      linear_combination Parity.koszulSign K (p a + p b) (ρ.par j) * (c j : K) * h5
    · subst hj'
      simp only [ite_true, ite_eq_right hj, ite_eq_right (Ne.symm hj)]
      linear_combination (d j' : K) * h4
    · simp only [ite_eq_right hj, ite_eq_right (Ne.symm hj), ite_eq_right hj', ite_eq_right (Ne.symm hj')]
      ring

end Forms

/-! ### The symmetric powers -/

section Symmetric

variable [Fintype I]

omit [CharZero K] in
/-- The operator `e_a ∂/∂e_b` on the monomial `e^(n + ε_b)`. -/
private theorem symOp_add_single (a b : I) (n : I → ℕ) : symOp K p (a, b) (Finsupp.single (n + Pi.single b 1) 1) =
    Finsupp.single (n + Pi.single a 1) (moveSign K p b n * downCoeff K (p b) (n b + 1) *
      (moveSign K p a n * upCoeff K (p a) (n a))) := by
  have h1 : n + Pi.single b 1 - Pi.single b 1 = n := funext fun i => by
    rw [Pi.sub_apply, Pi.add_apply, Nat.add_sub_cancel]
  rw [symOp_single, h1, moveSign_add_self, one_mul, Pi.add_apply, Pi.single_eq_same]
  have h2 : (n + Pi.single b 1 : I → ℕ) a - (Pi.single b 1 : I → ℕ) a = n a := by rw [Pi.add_apply, Nat.add_sub_cancel]
  rw [h2]

/-- The coefficients of the form on the monomials: `(e^m, e^m) = ∏ (m i)!`, where the product runs over the even
indices. -/
private def symForm (p : I → Parity) (m : I → ℕ) : ℚ := ∏ i, if p i = .even then ((m i).factorial : ℚ) else 1

/-- The recursion for the coefficients of the form: the multiplication with `e_a` is adjoint to the derivative with
respect to `e_a`. -/
private theorem symForm_add (a : I) (n : I → ℕ) : (symForm p (n + Pi.single a 1) : K) * upCoeff K (p a) (n a) =
    symForm p n * downCoeff K (p a) (n a + 1) := by
  have h1 : symForm p (n + Pi.single a 1) = symForm p n * if p a = .even then (n a + 1 : ℚ) else 1 := by
    have h2 : (if p a = .even then (n a + 1 : ℚ) else 1) =
        ∏ i, if i = a then (if p a = .even then (n a + 1 : ℚ) else 1) else 1 := by
      rw [Finset.prod_ite_eq' Finset.univ a, ite_eq_left (Finset.mem_univ a)]
    rw [h2, symForm, symForm, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h3 : i = a
    · subst h3
      rw [Pi.add_apply, Pi.single_eq_same, ite_eq_left rfl]
      split_ifs
      · rw [Nat.factorial_succ]
        push_cast
        ring
      · rw [one_mul]
    · rw [Pi.add_apply, Pi.single_eq_of_ne h3, add_zero, ite_eq_right h3, mul_one]
  rw [h1]
  cases h2 : p a
  · simp [upCoeff, downCoeff]
  · by_cases h3 : Even (n a)
    · have h4 : ¬Even (n a + 1) := by rw [Nat.even_add_one, not_not]; exact h3
      simp [upCoeff, downCoeff, h3, h4]
    · have h4 : Even (n a + 1) := Nat.even_add_one.mpr h3
      simp [upCoeff, downCoeff, h3, h4]

omit [DecidableEq I] in
/-- The signs for moving a variable to its place in a monomial are rational numbers. -/
private theorem exists_rat_moveSign (a : I) (m : I → ℕ) : ∃ q : ℚ, moveSign K p a m = q := by
  refine ⟨moveSign ℚ p a m, ?_⟩
  rw [moveSign, moveSign, Rat.cast_prod]
  refine Finset.prod_congr rfl fun b _ => ?_
  split_ifs
  · have h : Parity.koszulSign K (p a) (p b) = ((Parity.koszulSign ℚ (p a) (p b) : ℚ) : K) := by
      cases p a <;> cases p b <;> simp [Parity.koszulSign]
    rw [h]
    exact (map_pow (Rat.castHom K) _ _).symm
  · simp

/-- **The symmetric powers of the defining representation have a positive rational form.** -/
theorem hasRationalForm_sym (b : ℕ) : (sym K p b).HasRationalForm := by
  refine ⟨fun m => symForm p m.1, fun m => Finset.prod_pos fun i _ => ?_, ?_, ?_⟩
  · split_ifs <;> positivity
  · -- the matrix entries are products of signs and natural numbers
    rintro ⟨x, y⟩ m m'
    change ∃ q : ℚ, symOp K p (x, y) (Finsupp.single m.1 1) m'.1 = q
    rw [symOp_single]
    by_cases h : m.1 - Pi.single y 1 + Pi.single x 1 = m'.1
    · rw [h, Finsupp.single_eq_same]
      obtain ⟨q₁, h₁⟩ := exists_rat_moveSign (K := K) (p := p) y m.1
      obtain ⟨q₂, h₂⟩ := exists_rat_moveSign (K := K) (p := p) x (m.1 - Pi.single y 1)
      obtain ⟨q₃, h₃⟩ : ∃ q : ℚ, downCoeff K (p y) (m.1 y) = q := by
        cases p y
        · exact ⟨m.1 y, by simp [downCoeff]⟩
        · exact ⟨if Even (m.1 y) then 0 else 1, by rw [downCoeff]; split_ifs <;> simp⟩
      obtain ⟨q₄, h₄⟩ : ∃ q : ℚ, upCoeff K (p x) (m.1 x - (Pi.single y 1 : I → ℕ) x) = q := by
        cases p x
        · exact ⟨1, by simp [upCoeff]⟩
        · exact ⟨if Even (m.1 x - (Pi.single y 1 : I → ℕ) x) then 1 else 0, by rw [upCoeff]; split_ifs <;> simp⟩
      refine ⟨q₁ * q₃ * (q₂ * q₄), ?_⟩
      rw [h₁, h₂, h₃, h₄]
      push_cast
      ring
    · rw [Finsupp.single_eq_of_ne (Ne.symm h)]
      exact ⟨0, by simp⟩
  · -- `E_yx` is adjoint to `E_xy`
    intro x y m' m
    change (symForm p m'.1 : K) * symOp K p (x, y) (Finsupp.single m.1 1) m'.1 =
      symForm p m.1 * symOp K p (y, x) (Finsupp.single m'.1 1) m.1
    -- if one of the two entries is not zero, the monomials are `e^(n + ε_y)` and `e^(n + ε_x)`
    have h1 : ∀ {x y : I} {m m' : I → ℕ}, symOp K p (x, y) (Finsupp.single m 1) m' ≠ 0 →
        ∃ n : I → ℕ, m = n + Pi.single y 1 ∧ m' = n + Pi.single x 1 := by
      intro x y m m' h
      rw [symOp_single] at h
      have h2 : m' = m - Pi.single y 1 + Pi.single x 1 := by
        by_contra h2
        exact h (Finsupp.single_eq_of_ne h2)
      refine ⟨m - Pi.single y 1, ?_, h2⟩
      have h3 : m y ≠ 0 := fun h3 => h (by
        have h4 : downCoeff K (p y) 0 = 0 := by cases p y <;> simp [downCoeff]
        rw [h2, Finsupp.single_eq_same, h3, h4, mul_zero, mul_zero, zero_mul])
      funext i
      by_cases hi : i = y
      · subst hi
        rw [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
        omega
      · rw [Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hi]
        omega
    by_cases h2 : ∃ n : I → ℕ, m.1 = n + Pi.single y 1 ∧ m'.1 = n + Pi.single x 1
    · obtain ⟨n, h3, h4⟩ := h2
      rw [h3, h4, symOp_add_single, symOp_add_single, Finsupp.single_eq_same, Finsupp.single_eq_same]
      linear_combination (moveSign K p y n * moveSign K p x n * downCoeff K (p y) (n y + 1)) *
        symForm_add (K := K) (p := p) x n - (moveSign K p y n * moveSign K p x n * downCoeff K (p x) (n x + 1)) *
          symForm_add (K := K) (p := p) y n
    · have h3 : symOp K p (x, y) (Finsupp.single m.1 1) m'.1 = 0 := by
        by_contra h; exact h2 (h1 h)
      have h4 : symOp K p (y, x) (Finsupp.single m'.1 1) m.1 = 0 := by
        by_contra h
        obtain ⟨n, h5, h6⟩ := h1 h
        exact h2 ⟨n, h6, h5⟩
      rw [h3, h4, mul_zero, mul_zero]

end Symmetric

/-! ### Balanced representations -/

section Balanced

variable [Fintype I]

omit [DecidableEq I] in
/-- The parity of the sum of two weights is the sum of the parities. -/
theorem weightParity_add (w w' : I → ℤ) :
    weightParity p (fun i => w i + w' i) = weightParity p w + weightParity p w' := by
  have h1 : (∑ i, if p i = .odd then w i + w' i else 0) =
      (∑ i, if p i = .odd then w i else 0) + ∑ i, if p i = .odd then w' i else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  rw [weightParity, weightParity, weightParity, h1]
  by_cases h2 : Even (∑ i, if p i = .odd then w i else 0) <;>
    by_cases h3 : Even (∑ i, if p i = .odd then w' i else 0) <;> simp [h2, h3, Int.even_add]

omit [CharZero K] in
/-- The tensor product of two balanced representations is balanced. -/
theorem IsBalanced.tensor (hρ : ρ.IsBalanced) (hσ : σ.IsBalanced) : (ρ.tensor σ).IsBalanced := by
  obtain ⟨q, hq⟩ := hρ
  obtain ⟨q', hq'⟩ := hσ
  refine ⟨q + q', fun j => ?_⟩
  change ρ.par j.1 + σ.par j.2 = _ + weightParity p (fun i => ρ.wt j.1 i + σ.wt j.2 i)
  rw [hq, hq', weightParity_add]
  generalize weightParity p (ρ.wt j.1) = x
  generalize weightParity p (σ.wt j.2) = y
  cases q <;> cases q' <;> cases x <;> cases y <;> rfl

omit [CharZero K] in
/-- A balanced representation with shifted parities is balanced. -/
theorem IsBalanced.shift (hρ : ρ.IsBalanced) (q : Parity) : (ρ.shift q).IsBalanced := by
  obtain ⟨q', hq'⟩ := hρ
  refine ⟨q' + q, fun j => ?_⟩
  change ρ.par j + q = _ + weightParity p (ρ.wt j)
  rw [hq']
  generalize weightParity p (ρ.wt j) = x
  cases q <;> cases q' <;> cases x <;> rfl

/-- The symmetric powers of the defining representation are balanced. -/
theorem isBalanced_sym (b : ℕ) : (sym K p b).IsBalanced := ⟨.even, fun m => by rw [sym_par, Parity.even_add]⟩

/-- Let `p'` be the opposite parities of `p`. The symmetric power `Sym^b` in variables with the parities `p` is balanced
as a representation of `𝔤𝔩(I)` for the parities `p'`. (Up to a shift of the parities this is the exterior power `Λ^b` of
the defining representation for `p'`.) -/
theorem isBalanced_sym_changeParity {p' : I → Parity} (hp : ∀ i, p i = p' i + .odd)
    (hp' : ∀ a b, p a + p b = p' a + p' b) (b : ℕ) : ((sym K p b).changeParity hp').IsBalanced := by
  refine ⟨if Even b then .even else .odd, fun m => ?_⟩
  change (sym K p b).par m = _ + weightParity p' ((sym K p b).wt m)
  rw [sym_par]
  have h1 : (∑ i, if p i = .odd then (sym K p b).wt m i else 0) +
      (∑ i, if p' i = .odd then (sym K p b).wt m i else 0) = b := by
    have h0 : ((∑ i, m.1 i : ℕ) : ℤ) = b := congrArg _ m.2.2
    rw [← Finset.sum_add_distrib, ← h0, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sym_wt, hp i]
    cases p' i
    · rw [ite_eq_left (by rfl), ite_eq_right (by simp), add_zero]
    · rw [ite_eq_right (by simp), ite_eq_left rfl, zero_add]
  have h2 := congrArg Even h1
  rw [weightParity, weightParity]
  rw [Int.even_add, Int.even_natCast] at h2
  by_cases h3 : Even (∑ i, if p i = .odd then (sym K p b).wt m i else 0) <;>
    by_cases h4 : Even (∑ i, if p' i = .odd then (sym K p b).wt m i else 0) <;>
      simp only [h3, h4, iff_true, iff_false, not_true_eq_false, eq_iff_iff, true_iff, false_iff] at h2 <;>
        simp [h3, h4, h2]

omit [CharZero K] in
/-- The restriction of a balanced representation to a smaller index set that contains all odd indices is balanced. -/
theorem IsBalanced.restrict (hρ : ρ.IsBalanced) {I' : Type*} [DecidableEq I'] [Fintype I'] {e : I' → I}
    (he : Function.Injective e) (h : ∀ i, p i = .odd → i ∈ Set.range e) : (ρ.restrict he).IsBalanced := by
  obtain ⟨q, hq⟩ := hρ
  refine ⟨q, fun j => (hq j).trans (congrArg _ ?_)⟩
  rw [weightParity, weightParity]
  have h1 : (∑ i, if p i = .odd then ρ.wt j i else 0) = ∑ i, if (p ∘ e) i = .odd then ρ.wt j (e i) else 0 := by
    refine (Finset.sum_of_injOn e he.injOn (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) (fun i _ hi => ?_)
      fun i _ => rfl).symm
    refine ite_eq_right fun h2 => hi ?_
    obtain ⟨i', rfl⟩ := h i h2
    exact ⟨i', Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
  rw [h1]
  rfl

end Balanced

end GlRep

end VertexAlgebraTools
