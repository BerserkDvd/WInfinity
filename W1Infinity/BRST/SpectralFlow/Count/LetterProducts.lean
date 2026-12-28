module

public import W1Infinity.BRST.LineOperators.LeadingTerms.LetterOperators

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Products of odd letters

Let `F` be the algebra of the polynomials in supercommuting letters `a₍ₘ₎`, `m < 0`. This file is about the
multiplication by a product of different odd letters. The field has characteristic zero.

* `mulLetters l`: **the multiplication by the product of the letters of the list `l`**. The word of a list is the
  product applied to the polynomial `1`.
* `op_mulLetters_eq_zero`: the product of an odd letter and of a product that contains this letter is zero.
  `nodup_filter_of_word_ne_zero`: so in a monomial that is not zero every odd letter occurs at most once.
* `derivation_mulLetters`: **let `D` be a derivation that maps every letter `y` of the list to a combination of letters
  of the list. Then the commutator of `D` with the multiplication by the product of the odd letters is the
  multiplication by this product, times the trace of `D` on the span of the letters.** In the applications `D` is the
  action of a matrix unit, and the letters are all `y_a₍₋ₖ₎` with `k ≤ α`.
* `eq_zero_of_mulLetters`: **the multiplication by the product of different odd letters is injective** on the
  polynomials that do not contain these letters. The condition is that the derivatives with respect to these letters
  vanish.

*Proofs.* Two odd letters anticommute, so the square of an odd letter is zero. If `D` replaces a letter of the product
by a different letter of the list, then this letter occurs twice, and the result is zero. So only the diagonal matrix
elements of `D` contribute. For the last statement one applies the derivatives with respect to the letters one after the
other.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE

variable {K : Type*} [Field K] {G : Type*} {par : G → Parity}

/-- **The multiplication by a product of letters.** -/
def mulLetters (K : Type*) [Field K] (par : G → Parity) (l : List (G × ℤ)) : Module.End K (commOPE K par).Voa :=
  (l.map fun x => Voa.op (commOPE K par) x.1 x.2).prod

/-- The product of no letters is the identity. -/
theorem mulLetters_nil (v : (commOPE K par).Voa) : mulLetters K par [] v = v := rfl

/-- The product with one more letter. -/
theorem mulLetters_cons (x : G × ℤ) (l : List (G × ℤ)) (v : (commOPE K par).Voa) :
    mulLetters K par (x :: l) v = Voa.op _ x.1 x.2 (mulLetters K par l v) := by
  rw [mulLetters, List.map_cons, List.prod_cons]
  rfl

/-- The product of the letters of two lists. -/
theorem mulLetters_append (l l' : List (G × ℤ)) (v : (commOPE K par).Voa) :
    mulLetters K par (l ++ l') v = mulLetters K par l (mulLetters K par l' v) := by
  rw [mulLetters, List.map_append, List.prod_append]
  rfl

/-- The word of a list is the product of its letters. -/
theorem mulLetters_vac (l : List (G × ℤ)) : mulLetters K par l (Voa.vac _) = Voa.word _ l := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [mulLetters_cons, ih, Voa.word_cons]

/-- A letter commutes with a product of letters up to a factor. -/
private theorem exists_mulLetters_op (x : G × ℤ) (l : List (G × ℤ)) :
    ∃ c : K, ∀ v, mulLetters K par l (Voa.op _ x.1 x.2 v) = c • Voa.op _ x.1 x.2 (mulLetters K par l v) := by
  induction l with
  | nil => exact ⟨1, fun v => (one_smul K _).symm⟩
  | cons y l ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c * Parity.koszulSign K (par y.1) (par x.1), fun v => ?_⟩
    rw [mulLetters_cons, hc, map_smul, comm_op_op, mulLetters_cons, mul_smul]

variable [CharZero K]

/-- **The square of an odd letter is zero.** -/
theorem op_op_self {x : G × ℤ} (hx : par x.1 = Parity.odd) (v : (commOPE K par).Voa) :
    Voa.op (commOPE K par) x.1 x.2 (Voa.op _ x.1 x.2 v) = 0 := by
  have h1 := comm_op_op (R := K) (par := par) x.1 x.1 x.2 x.2 v
  have h2 : Parity.koszulSign K (par x.1) (par x.1) = -1 := by rw [hx]; rfl
  rw [h2] at h1
  have h3 : (2 : K) • Voa.op (commOPE K par) x.1 x.2 (Voa.op _ x.1 x.2 v) = 0 := by
    linear_combination (norm := module) h1
  exact (smul_eq_zero.mp h3).resolve_left two_ne_zero

/-- **The product of an odd letter and of a product that contains this letter is zero.** -/
theorem op_mulLetters_eq_zero {x : G × ℤ} (hx : par x.1 = Parity.odd) {l : List (G × ℤ)} (h : x ∈ l)
    (v : (commOPE K par).Voa) : Voa.op _ x.1 x.2 (mulLetters K par l v) = 0 := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons y l ih =>
    rw [mulLetters_cons]
    by_cases hy : x ∈ l
    · rw [comm_op_op, ih hy, map_zero, smul_zero]
    · obtain rfl := (List.mem_cons.mp h).resolve_right hy
      exact op_op_self hx _

/-- The product of an odd letter and of a product that contains this letter is zero, also in the other order. -/
private theorem mulLetters_op_eq_zero {x : G × ℤ} (hx : par x.1 = Parity.odd) {l : List (G × ℤ)} (h : x ∈ l)
    (v : (commOPE K par).Voa) : mulLetters K par l (Voa.op _ x.1 x.2 v) = 0 := by
  obtain ⟨c, hc⟩ := exists_mulLetters_op (K := K) (par := par) x l
  rw [hc, op_mulLetters_eq_zero hx h, smul_zero]

/-- **In a monomial that is not zero every odd letter occurs at most once.** -/
theorem nodup_filter_of_word_ne_zero {P : G × ℤ → Prop} [DecidablePred P] (hP : ∀ x, P x → par x.1 = Parity.odd)
    {l : List (G × ℤ)} (h : Voa.word (commOPE K par) l ≠ 0) : (l.filter fun x => P x).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons y l ih =>
    rw [Voa.word_cons] at h
    have h1 := ih fun h' => h (by rw [h', map_zero])
    by_cases hy : P y
    · rw [List.filter_cons_of_pos (by simpa using hy)]
      refine List.nodup_cons.mpr ⟨fun h2 => h ?_, h1⟩
      rw [← mulLetters_vac]
      exact op_mulLetters_eq_zero (hP y hy) (List.mem_of_mem_filter h2) _
    · rw [List.filter_cons_of_neg (by simpa using hy)]
      exact h1

/-- **Derivations and products of odd letters.** Let `D` be an operator on the polynomials whose commutator with the
multiplication by every letter `y = a₍ₘ₎` of the list `l` is the multiplication by the combination `∑_b (A a)_b b₍ₘ₎`.
Let all letters of the list be odd, and let the letters `b₍ₘ₎` in these combinations belong to the list. Then the
commutator of `D` with the multiplication by the product of the letters of the list is this multiplication, times the
trace `∑_y (A a)_a`. -/
theorem derivation_mulLetters {D : Module.End K (commOPE K par).Voa} {A : G → G →₀ K} {l : List (G × ℤ)}
    (hpar : ∀ x ∈ l, par x.1 = Parity.odd)
    (hD : ∀ x ∈ l, ∀ v, D (Voa.op _ x.1 x.2 v) = Voa.op _ x.1 x.2 (D v) +
      Finsupp.linearCombination K (fun b => Voa.op _ b x.2 v) (A x.1))
    (hA : ∀ x ∈ l, ∀ b ∈ (A x.1).support, (b, x.2) ∈ l) (v : (commOPE K par).Voa) :
    D (mulLetters K par l v) = mulLetters K par l (D v) +
      (l.map fun x => A x.1 x.1).sum • mulLetters K par l v := by
  classical
  -- the statement for the operator `D` at an arbitrary place of the product
  have key : ∀ l₂ l₁ : List (G × ℤ), l₁ ++ l₂ = l → mulLetters K par l₁ (D (mulLetters K par l₂ v)) =
      mulLetters K par l (D v) + (l₂.map fun x => A x.1 x.1).sum • mulLetters K par l v := by
    intro l₂
    induction l₂ with
    | nil =>
      rintro l₁ h
      rw [List.append_nil] at h
      rw [mulLetters_nil, h, List.map_nil, List.sum_nil, zero_smul, add_zero]
    | cons x l₂ ih =>
      intro l₁ h
      have hx : x ∈ l := h ▸ List.mem_append_right _ (List.mem_cons_self)
      have h1 := ih (l₁ ++ [x]) (by rw [← h, List.append_assoc, List.singleton_append])
      rw [mulLetters_append, mulLetters_cons, mulLetters_nil] at h1
      rw [mulLetters_cons, hD x hx, map_add, h1, List.map_cons, List.sum_cons, add_smul, add_assoc,
        add_comm (A x.1 x.1 • _)]
      refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) rfl ?_)
      -- only the coefficient of the letter `x` itself contributes
      rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.sum_eq_single x.1]
      · rw [map_smul, ← h, mulLetters_append, mulLetters_cons]
      · intro b hb hbx
        rw [map_smul]
        have h2 : (b, x.2) ∈ l₁ ++ x :: l₂ := h ▸ hA x hx b hb
        rcases List.mem_append.mp h2 with h3 | h3
        · rw [mulLetters_op_eq_zero (x := (b, x.2)) (hpar (b, x.2) (h ▸ h2)) h3, smul_zero]
        · have h4 : (b, x.2) ∈ l₂ := (List.mem_cons.mp h3).resolve_left fun h => hbx (congrArg Prod.fst h)
          rw [op_mulLetters_eq_zero (x := (b, x.2)) (hpar (b, x.2) (h ▸ h2)) h4, map_zero, smul_zero]
      · intro h2
        rw [Finsupp.notMem_support_iff.mp h2, zero_smul, map_zero]
  exact key l [] (List.nil_append l)

omit [CharZero K] in
/-- **The multiplication by the product of different letters is injective** on the polynomials that are annihilated by
the derivatives with respect to these letters. -/
theorem eq_zero_of_mulLetters [DecidableEq G] {l : List (G × ℤ)} (hl : l.Nodup) (hneg : ∀ x ∈ l, x.2 < 0)
    {v : (commOPE K par).Voa}
    (hv : ∀ x ∈ l, (exists_letterDeriv (R := K) (par := par) x.1 x.2).choose v = 0)
    (h : mulLetters K par l v = 0) : v = 0 := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := List.nodup_cons.mp hl
    obtain ⟨hx0, hneg⟩ := List.forall_mem_cons.mp hneg
    obtain ⟨hvx, hv⟩ := List.forall_mem_cons.mp hv
    have hD := (exists_letterDeriv (R := K) (par := par) x.1 x.2).choose_spec.2
    generalize (exists_letterDeriv (R := K) (par := par) x.1 x.2).choose = D at hvx hD
    -- the derivative with respect to `x` annihilates the product of the other letters with `v`
    have h1 : ∀ l' : List (G × ℤ), (∀ y ∈ l', y.2 < 0) → x ∉ l' → D (mulLetters K par l' v) = 0 := fun l' => by
      induction l' with
      | nil => exact fun _ _ => hvx
      | cons y l' ih' =>
        intro h2 h3
        obtain ⟨h4, h5⟩ := List.forall_mem_cons.mp h2
        rw [List.mem_cons, not_or] at h3
        rw [mulLetters_cons, hD _ _ _ h4, ih' h5 h3.2, map_zero, smul_zero, add_zero]
        exact ite_eq_right fun h => h3.1 (Prod.ext h.1.symm h.2.symm)
    refine ih hl hneg hv ?_
    have h2 := congrArg D h
    rw [mulLetters_cons, hD _ _ _ hx0, h1 l hneg hx, map_zero, smul_zero, add_zero, map_zero] at h2
    exact (ite_eq_left ⟨rfl, rfl⟩).symm.trans h2

end W1Infinity.BRST
