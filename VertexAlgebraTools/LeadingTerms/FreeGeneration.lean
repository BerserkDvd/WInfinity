module

public import VertexAlgebraTools.OperatorProducts.EvenGenerators
public import VertexAlgebraTools.Algebra.PolynomialDerivatives
public import VertexAlgebraTools.LeadingTerms.Symbols
public import VertexAlgebraTools.Basic.Words

import VertexAlgebraTools.LeadingTerms.Products
import VertexAlgebraTools.Algebra.Eigenvectors
import Mathlib.Tactic.Ring

/-!
# Free generation from leading terms

Let `D` be a list of operator products of even generators, for example currents, and let `uᵢ` be vectors of `Voa D`, for
example polynomials in the currents and their derivatives. **When are the ordered words in the `uᵢ` and their
derivatives linearly independent**, so that the `uᵢ` freely generate a subalgebra, if this is closed under the products?

Let `D` satisfy skew-symmetry and the Jacobi identity (`IsLie D`). Give every generator a rank such that the singular
terms of an operator product have a smaller rank than the product (`IsRank`), for example the rank one to every current.
Up to vectors of smaller rank the creation operators commute, and the leading term of a vector is a polynomial in the
generators `a` and their derivatives `a⁽ʳ⁾ = ∂ʳa/r!`. The leading terms are linear maps `σ k`, one for every rank `k`
(`IsSymbol`), and they exist because of the Jacobi identity (`exists_isSymbol`).

* `toPoly`: the leading term as a polynomial. Derivatives go to derivatives (`toPoly_T`), and normally ordered products
  go to products (`toPoly_prod`).
* `toPoly_word`: the leading term of a word is the product of the leading terms of its letters.
* `linearIndependent_modeWord_of_leading`: **words are linearly independent if their leading terms are.**
* `linearIndependent_modeWord_of_algebraicIndependent`: so all ordered words are linearly independent, if the leading
  terms `Pᵢ` of the `uᵢ` and their derivatives are algebraically independent.

The theorem `algebraicIndependent_derivatives_of_point` in `VertexAlgebraTools.Algebra.PolynomialDerivatives` is a
criterion for this.

*Source.* The argument occurs in the proof of Corollary 4.9 of Lian and Linshaw, arXiv:math/0605174.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra LinearOPE

/-! ### Symbols as polynomials -/

/-- The derivative does not raise the rank. -/
theorem T_mem_rankLT {R G : Type*} [CommRing R] [Algebra ℚ R] {D : LinearOPE R G} {ρ : G → ℕ} (hρ : IsRank D ρ) {k : ℕ}
    {v : D.Voa} (hv : v ∈ rankLT D ρ k) : T (𝕜 := R) v ∈ rankLT D ρ k := by
  rw [← prod_neg_two_vac]
  exact prod_mem_rankLT hρ hv (l := 0) (word_mem_rankLT (l := []) (by simp) Nat.zero_lt_one) _

section Symbols

variable {R G : Type*} [CommRing R]

/-- The action of the modes on the polynomials in the variables `a⁽ʳ⁾`: the creation operator `a₍₋₁₋ᵣ₎` acts as the
multiplication by `a⁽ʳ⁾`, and the annihilation operators act by zero. -/
def varOp (a : G) (m : ℤ) : Module.End R (MvPolynomial (G × ℕ) R) :=
  if m < 0 then LinearMap.mulLeft R (MvPolynomial.X (a, (-1 - m).toNat)) else 0

/-- The action of the creation operators. -/
theorem varOp_neg (a : G) (r : ℕ) (p : MvPolynomial (G × ℕ) R) :
    varOp a (-1 - (r : ℤ)) p = MvPolynomial.X (a, r) * p := by
  rw [varOp, ite_eq_left (by omega), show (-1 - (-1 - (r : ℤ))).toNat = r by omega, LinearMap.mulLeft_apply]

/-- The action of the annihilation operators. -/
theorem varOp_nonneg (a : G) {m : ℤ} (hm : 0 ≤ m) :
    (varOp a m : Module.End R (MvPolynomial (G × ℕ) R)) = 0 := ite_eq_right (by omega)

variable (D : LinearOPE R G) [IsEven D]

/-- The algebra of symbols of an even list of operator products is even. -/
instance instIsEvenSymbols : IsEven (commOPE R D.par) := ⟨fun x => IsEven.par_eq (D := D) x⟩

/-- These operators satisfy the relations of the modes in the algebra of symbols. -/
theorem varOp_satisfies : ModeAlg.Satisfies (commOPE R D.par) (varOp (R := R) (G := G)) := by
  intro a b m n
  rw [IsEven.par_eq a, Parity.koszulSign_even_left, one_smul, show (commOPE R D.par).lin a b = 0 from rfl, map_zero,
    show (commOPE R D.par).const a b m n = 0 by simp [LinearOPE.const, commOPE], map_zero, add_zero, add_zero]
  rcases lt_or_ge m 0 with hm | hm
  · rcases lt_or_ge n 0 with hn | hn
    · refine LinearMap.ext fun p => ?_
      obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = -1 - (r : ℤ) := ⟨(-1 - m).toNat, by omega⟩
      obtain ⟨s, rfl⟩ : ∃ s : ℕ, n = -1 - (s : ℤ) := ⟨(-1 - n).toNat, by omega⟩
      rw [mul_apply_eq_comp, mul_apply_eq_comp, varOp_neg, varOp_neg, varOp_neg, varOp_neg, mul_left_comm]
    · rw [varOp_nonneg b hn, mul_zero, zero_mul]
  · rw [varOp_nonneg a hm, mul_zero, zero_mul]

variable [Algebra ℚ R]

/-- The linear map from the algebra of symbols to the polynomials that maps every word in creation operators to the
monomial with the same letters. -/
def toPoly : SymbolAlgebra R D.par →ₗ[R] MvPolynomial (G × ℕ) R :=
  Voa.orbitMap (varOp_satisfies D) (v₀ := 1) fun a m hm => by rw [varOp_nonneg a hm]; rfl

/-- The vacuum corresponds to the polynomial one. -/
theorem toPoly_vac : toPoly D (Voa.vac (commOPE R D.par)) = 1 := Voa.orbitMap_vac _ _

/-- A creation operator corresponds to the multiplication by a variable. -/
theorem toPoly_op (a : G) (r : ℕ) (v : SymbolAlgebra R D.par) :
    toPoly D (Voa.op _ a (-1 - (r : ℤ)) v) = MvPolynomial.X (a, r) * toPoly D v :=
  (Voa.orbitMap_op _ _ a _ v).trans (varOp_neg a r _)

/-- The translation operator corresponds to the derivation of the polynomials. -/
theorem toPoly_T (v : SymbolAlgebra R D.par) :
    toPoly D (T (𝕜 := R) v) = classicalDeriv R G (toPoly D v) := by
  refine Voa.linearMap_ext (f := toPoly D ∘ₗ T (𝕜 := R)) (g := (classicalDeriv R G).toLinearMap ∘ₗ toPoly D) ?_
    (fun a m w hm hw => ?_) v
  · change toPoly D (T (𝕜 := R) (vac (𝕜 := R))) = classicalDeriv R G (toPoly D (Voa.vac _))
    rw [T_vac, map_zero, toPoly_vac, Derivation.map_one_eq_zero]
  · change toPoly D (T (𝕜 := R) w) = classicalDeriv R G (toPoly D w) at hw
    change toPoly D (T (𝕜 := R) (Voa.op _ a m w)) = classicalDeriv R G (toPoly D (Voa.op _ a m w))
    obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = -1 - (r : ℤ) := ⟨(-1 - m).toNat, by omega⟩
    have h1 := Voa.transl_op (commOPE R D.par) a (-1 - (r : ℤ)) w
    rw [sub_eq_iff_eq_add, ← Voa.T_eq] at h1
    rw [h1, map_add, map_smul, show (-1 - (r : ℤ) - 1) = -1 - ((r + 1 : ℕ) : ℤ) by push_cast; ring, toPoly_op,
      toPoly_op, toPoly_op, hw, Derivation.leibniz, classicalDeriv_X]
    push_cast
    simp only [smul_eq_mul, MvPolynomial.smul_eq_C_mul, map_add, map_one, map_neg, map_sub]
    ring

/-- The normally ordered product corresponds to the product of polynomials. -/
theorem toPoly_prod (x y : SymbolAlgebra R D.par) :
    toPoly D (prod (𝕜 := R) (-1) x y) = toPoly D x * toPoly D y := by
  refine Voa.linearMap_ext (f := toPoly D ∘ₗ (prod (𝕜 := R) (V := SymbolAlgebra R D.par) (-1)).flip y)
    (g := LinearMap.mulRight R (toPoly D y) ∘ₗ toPoly D) ?_ (fun a m w hm hw => ?_) x
  · change toPoly D (prod (𝕜 := R) (-1) (vac (𝕜 := R)) y) = toPoly D (Voa.vac _) * toPoly D y
    rw [vac_neg_one, toPoly_vac, one_mul]
  · change toPoly D (prod (𝕜 := R) (-1) w y) = toPoly D w * toPoly D y at hw
    change toPoly D (prod (𝕜 := R) (-1) (Voa.op _ a m w) y) = toPoly D (Voa.op _ a m w) * toPoly D y
    obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = -1 - (r : ℤ) := ⟨(-1 - m).toNat, by omega⟩
    -- in the iterate formula only one term is left, because all products with nonnegative modes vanish
    have h1 : prod (𝕜 := R) (-1) (Voa.op _ a (-1 - (r : ℤ)) w) y =
        Voa.op _ a (-1 - (r : ℤ)) (prod (𝕜 := R) (-1) w y) := by
      rw [← Voa.prod_gen, ← Voa.prod_gen, iterate_formula, finiteSum_eq_sum_range (N := 1) fun j hj => by
        rw [prod_nonneg_eq_zero w y (by omega), prod_nonneg_eq_zero _ y (Int.natCast_nonneg j), map_zero, map_zero,
          smul_zero, sub_zero, smul_zero], Finset.sum_range_one, prod_nonneg_eq_zero _ y (Int.natCast_nonneg 0),
        map_zero, smul_zero, sub_zero]
      simp
    rw [h1, toPoly_op, toPoly_op, hw, mul_assoc]

/-- The products with negative modes correspond to products with derivatives. -/
theorem toPoly_prod_neg (r : ℕ) (x y : SymbolAlgebra R D.par) :
    toPoly D (prod (𝕜 := R) (-1 - (r : ℤ)) x y) =
      invFact R r • (classicalDeriv R G)^[r] (toPoly D x) * toPoly D y := by
  have h1 : toPoly D ((T (𝕜 := R))^[r] x) = (classicalDeriv R G)^[r] (toPoly D x) :=
    Function.Semiconj.iterate_right (f := toPoly D) (toPoly_T D) r x
  have h2 := congrArg (fun z => invFact R r • toPoly D z) (prod_neg_one_iter_T (R := R) r x y)
  rw [map_smul, smul_smul, invFact_mul_fact, one_smul, toPoly_prod, h1] at h2
  rw [← h2, smul_mul_assoc]

/-- **The leading term of a word.** Let the vectors `uᵢ` have the rank at most `dᵢ`. Then the rank of a word in the `uᵢ`
and their derivatives is at most the sum of the numbers `dᵢ` of its letters, and its leading term is the product of the
polynomials `∂ʳPᵢ/r!`, where `Pᵢ` is the leading term of `uᵢ`. -/
theorem toPoly_word {D : LinearOPE R G} [IsEven D] {ρ : G → ℕ} (hρ : IsRank D ρ)
    {σ : ℕ → D.Voa →ₗ[R] SymbolAlgebra R D.par} (hσ : IsSymbol D ρ σ) {ι : Type*} {u : ι → D.Voa} {d : ι → ℕ}
    (hu : ∀ i, u i ∈ rankLT D ρ (d i + 1)) (l : List (ι × ℕ)) :
    modeWord R u l ∈ rankLT D ρ ((l.map fun x => d x.1).sum + 1) ∧
      toPoly D (σ (l.map fun x => d x.1).sum (modeWord R u l)) =
        (l.map fun x => invFact R x.2 • (classicalDeriv R G)^[x.2] (toPoly D (σ (d x.1) (u x.1)))).prod := by
  induction l with
  | nil => exact ⟨word_mem_rankLT (l := []) (by simp) Nat.zero_lt_one, by
      rw [modeWord_nil, Voa.vac_eq, List.map_nil, List.sum_nil, hσ.vac, toPoly_vac, List.map_nil, List.prod_nil]⟩
  | cons x l ih =>
    rw [modeWord_cons, List.map_cons, List.sum_cons, List.map_cons, List.prod_cons]
    refine ⟨rankLT_mono (by omega) (prod_mem_rankLT hρ (hu x.1) ih.1 _), ?_⟩
    rw [hσ.prod hρ (hu x.1) ih.1, toPoly_prod_neg, ih.2]

/-- **Free generation from leading terms.** Let `σ` be the leading terms of the vectors of `Voa D`. They exist if `D`
satisfies skew-symmetry and the Jacobi identity (`exists_isSymbol`). Let the vectors `uᵢ` have the rank at most `dᵢ` and
the leading terms `Pᵢ`. If for some words the products of the polynomials `∂ʳPᵢ/r!` over their letters are linearly
independent, then these words in the `uᵢ` and their derivatives are linearly independent. -/
theorem linearIndependent_modeWord_of_leading {D : LinearOPE R G} [IsEven D] {ρ : G → ℕ} (hρ : IsRank D ρ)
    {σ : ℕ → D.Voa →ₗ[R] SymbolAlgebra R D.par} (hσ : IsSymbol D ρ σ) {ι κ : Type*} {u : ι → D.Voa} {d : ι → ℕ}
    (hu : ∀ i, u i ∈ rankLT D ρ (d i + 1)) {l : κ → List (ι × ℕ)}
    (hl : LinearIndependent R fun k => ((l k).map fun x =>
      invFact R x.2 • (classicalDeriv R G)^[x.2] (toPoly D (σ (d x.1) (u x.1)))).prod) :
    LinearIndependent R fun k => modeWord R u (l k) :=
  linearIndependent_of_leading (fun k => ((l k).map fun x => d x.1).sum) (fun k => toPoly D ∘ₗ σ k)
    (fun k n hn => by rw [LinearMap.comp_apply, hσ.low n _ (rankLT_mono hn (toPoly_word hρ hσ hu _).1), map_zero])
    fun _ => (hl.linearIndepOn _).congr fun k hk => by
      subst hk
      exact (toPoly_word hρ hσ hu _).2.symm

/-- **Free generation from algebraic independence.** Let the vectors `uᵢ` have the rank at most `dᵢ` and the leading
terms `Pᵢ`. If the polynomials `∂ʳPᵢ/r!`, for all `i` and `r ≥ 0`, are algebraically independent, then words in the `uᵢ`
and their derivatives with different multisets of letters are linearly independent. -/
theorem linearIndependent_modeWord_of_algebraicIndependent {D : LinearOPE R G} [IsEven D] {ρ : G → ℕ} (hρ : IsRank D ρ)
    {σ : ℕ → D.Voa →ₗ[R] SymbolAlgebra R D.par} (hσ : IsSymbol D ρ σ) {ι κ : Type*} {u : ι → D.Voa} {d : ι → ℕ}
    (hu : ∀ i, u i ∈ rankLT D ρ (d i + 1)) (h : AlgebraicIndependent R fun x : ι × ℕ =>
      invFact R x.2 • (classicalDeriv R G)^[x.2] (toPoly D (σ (d x.1) (u x.1)))) {l : κ → List (ι × ℕ)}
    (hl : Function.Injective fun k => (l k : Multiset (ι × ℕ))) : LinearIndependent R fun k => modeWord R u (l k) := by
  refine linearIndependent_modeWord_of_leading hρ hσ hu ?_
  convert (linearIndependent_multiset_prod h).comp _ hl using 1
  exact funext fun k => by rw [Function.comp_apply, Multiset.map_coe, Multiset.prod_coe]

end Symbols

end VertexAlgebraTools
