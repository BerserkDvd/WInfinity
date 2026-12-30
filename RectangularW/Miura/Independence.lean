module

public import RectangularW.Miura.Operator
public import VertexAlgebraTools.Basic.Words

import RectangularW.Miura.Classical
import VertexAlgebraTools.LeadingTerms.FreeGeneration

/-!
# Linear independence of the words in the Miura fields

Let `Uₛ = miura α L s` be the coefficients of the matrix Miura operator with `L` factors. The ordered words in the
derivatives of the matrix entries of `U₁, …, U_L` are linearly independent, over every commutative `ℚ`-algebra and for
every value of `α` (`linearIndependent_miura`). The order of the letters in the words can be chosen arbitrarily.

*Proof.* Let every current have the rank one. Then the rank of `Uₛ` is at most `s`, and the rank of a word in these
fields is at most the sum of the weights `s` of its letters. Up to vectors of smaller rank the creation operators
commute. So the leading term of a vector, its symbol, is a polynomial in commuting variables: the currents and their
derivatives.

The leading term of `Uₛ` is the elementary symmetric function `eₛ` of matrices of commuting variables, because the terms
with `α` in the recursion for `Uₛ` have a smaller rank. The leading term of a word is the product of the leading terms
of its letters, that is a monomial in the matrix entries of the derivatives of the functions `eₛ`. These monomials are
linearly independent, see `RectangularW.Miura.Classical`. So in a linear relation between words the coefficients of the
words of the largest weight vanish.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I]

/-! ### The leading terms of the fields and of the words -/

section Leading

/-- The list of the operator products of the currents. -/
private abbrev curOPE (I : Type*) [DecidableEq I] (α : R) : LinearOPE R (ℕ × I × I) := copies ℕ (currentOPE I α)

variable (α : R)

omit [Algebra ℚ R] [Fintype I] in
/-- All currents have the rank one. -/
private theorem isRank_one : IsRank (curOPE I α) fun _ => 1 where
  lin _ _ _ _ := Nat.one_lt_two
  const _ _ _ := Nat.two_pos

omit [Algebra ℚ R] [Fintype I] in
/-- The vacuum has the rank zero. -/
private theorem vac_mem : Voa.vac (curOPE I α) ∈ rankLT (curOPE I α) (fun _ => 1) (0 + 1) :=
  word_mem_rankLT (l := []) (by simp) Nat.zero_lt_one

/-- The rank of the field `Uₛ` is at most `s`. -/
private theorem miura_mem (L s : ℕ) (a b : I) : miura α L s a b ∈ rankLT (curOPE I α) (fun _ => 1) (s + 1) := by
  induction L generalizing s a b with
  | zero =>
    cases s with
    | zero => rw [miura_zero]; exact Submodule.smul_mem _ _ (vac_mem α)
    | succ s => rw [miura_zero_succ]; exact zero_mem _
  | succ L ih =>
    cases s with
    | zero => rw [miura_zero]; exact Submodule.smul_mem _ _ (vac_mem α)
    | succ s =>
      rw [miura_succ]
      refine sub_mem (add_mem (ih _ _ _) (sum_mem fun e _ => ?_)) (Submodule.smul_mem _ _ ?_)
      · rw [cur, Voa.prod_gen]
        exact rankLT_mono (by omega) (creation_mem_rankLT _ (by omega) (ih s e b))
      · exact rankLT_mono (Nat.le_succ _) (T_mem_rankLT (isRank_one α) (ih s a b))

variable {α}

/-- **The leading term of `Uₛ`** is the elementary symmetric function `eₛ` of matrices of commuting variables. -/
private theorem symbol_miura {σ : ℕ → AffineCopies I α →ₗ[R] SymbolAlgebra R (curOPE I α).par}
    (hσ : IsSymbol (curOPE I α) (fun _ => 1) σ) (L s : ℕ) (a b : I) :
    toPoly (curOPE I α) (σ s (miura α L s a b)) = classicalMiura R L s a b := by
  have h0 : ∀ L (a b : I), toPoly (curOPE I α) (σ 0 (miura α L 0 a b)) = classicalMiura R L 0 a b := fun L a b => by
    rw [miura_zero, map_smul, Voa.vac_eq, hσ.vac, map_smul, toPoly_vac, classicalMiura_zero, ← MvPolynomial.C_mul',
      mul_one]
  induction L generalizing s a b with
  | zero =>
    cases s with
    | zero => exact h0 _ _ _
    | succ s => rw [miura_zero_succ, map_zero, map_zero, classicalMiura_zero_succ]
  | succ L ih =>
    cases s with
    | zero => exact h0 _ _ _
    | succ s =>
      have h1 : ∀ e, toPoly (curOPE I α) (σ (s + 1) (prod (𝕜 := R) (-1) (cur α L a e) (miura α L s e b))) =
          MvPolynomial.X ((L, a, e), 0) * classicalMiura R L s e b := fun e => by
        rw [cur, Voa.prod_gen, add_comm s, hσ.op _ (by omega) (miura_mem α L s e b), ← ih]
        exact toPoly_op _ _ 0 _
      rw [miura_succ, map_sub, map_add, map_smul, hσ.low _ _ (T_mem_rankLT (isRank_one α) (miura_mem α L s a b)),
        smul_zero, sub_zero,
        map_add, ih, map_sum, map_sum, classicalMiura_succ]
      simp only [h1]

end Leading

/-- **Words in the derivatives of `U₁, …, U_L` with different multisets of letters are linearly independent.** The
letter `((s, a, b), r)` stands for the `r`-th derivative of `Uₛ₊₁^{ab}`, divided by `r!`. -/
theorem linearIndependent_miura_word (α : R) (L : ℕ) {κ : Type*} (l : κ → List ((ℕ × I × I) × ℕ))
    (hl : Function.Injective fun k => (l k : Multiset ((ℕ × I × I) × ℕ))) (hL : ∀ k, ∀ p ∈ l k, p.1.1 < L) :
    LinearIndependent R fun k => modeWord R (miuraGen α L) (l k) := by
  obtain ⟨σ, hσ⟩ := exists_isSymbol (IsLie.copies (currentOPE_isLie α)) (isRank_one (I := I) α)
  refine linearIndependent_modeWord_of_leading (isRank_one α) hσ (u := miuraGen α L) (d := fun x => x.1 + 1)
    (fun x => miura_mem α L (x.1 + 1) x.2.1 x.2.2) ?_
  convert (linearIndependent_classicalLetter (R := R) (I := I) L).comp (fun k => ⟨(l k : Multiset _), hL k⟩)
    fun _ _ h => hl (congrArg Subtype.val h) using 1
  funext k
  conv_rhs => rw [Function.comp_apply, Multiset.map_coe, Multiset.prod_coe]
  exact congrArg List.prod (List.map_congr_left fun x _ => by rw [miuraGen, symbol_miura hσ]; rfl)

/-- **The ordered words in the derivatives of `U₁, …, U_L` are linearly independent.** Here `ord` chooses an order of
the letters for every finite multiset. -/
theorem linearIndependent_miura (α : R) (L : ℕ)
    (ord : Multiset ((ℕ × I × I) × ℕ) → List ((ℕ × I × I) × ℕ)) (hord : ∀ m, (ord m : Multiset _) = m) :
    LinearIndependent R fun m : {m : Multiset ((ℕ × I × I) × ℕ) // ∀ p ∈ m, p.1.1 < L} =>
      modeWord R (miuraGen α L) (ord m.1) :=
  linearIndependent_miura_word α L (fun m : {m : Multiset _ // ∀ p ∈ m, p.1.1 < L} => ord m.1)
    (fun _ _ h => Subtype.ext (by simpa only [hord] using h)) fun m p hp => m.2 p (by rw [← hord m.1]; exact hp)

end RectangularW
