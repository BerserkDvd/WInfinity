module

public import RectangularW.Super.MatrixWords
public import RectangularW.Super.Miura.Operator

import RectangularW.Miura.ElementarySymmetric
import VertexAlgebraTools.LeadingTerms.Products
import VertexAlgebraTools.LeadingTerms.SuperFreeGeneration
import Mathlib.LinearAlgebra.SModEq.Basic
import Mathlib.Tactic.Module

/-!
# Linear independence of the words in the Miura fields for even and odd indices

Let `p` be the parities of the elements of a finite set `I` of matrix indices, and let `Uₛ = miura p α L s` be the
coefficients of the matrix Miura operator with `L` factors. The entry `(a, b)` of `Uₛ` has the parity `|a| + |b|`. The
statements are those of `RectangularW.Miura.Independence` with one additional condition: an odd letter may occur in a
word only once. This condition cannot be omitted, because the square of a mode of an odd field `a` is a combination of
modes of the products `a₍ⱼ₎a`, `j ≥ 0`, which have a lower weight than `a₍₋₁₎a`. The statements hold over every
commutative `ℚ`-algebra, for every `α` and for all numbers of even and odd indices.

* `linearIndependent_miura_word`: words in the derivatives of the matrix entries of `U₁, …, U_L` with different
  multisets of letters are linearly independent, if no odd letter is repeated.
* `linearIndependent_miura`: so the words with a chosen order of the letters and without repeated odd letters are
  linearly independent.

*Proof.* As for even indices let every current have the rank one. Up to vectors of smaller rank the creation operators
supercommute. So the leading term of a vector is a polynomial in supercommuting variables, which are the currents `E_ab`
of the copies and their derivatives. The leading term of `Uₛ` is the elementary symmetric function

`eₛ = ∑ x_{i₁} x_{i₂} ⋯ x_{iₛ}`,   `L > i₁ > i₂ > ⋯ > iₛ ≥ 0`,

of the matrices `xᵢ` with the entries `xᵢ^{ab} = (-1)^{|b|} E_ab`, where `E_ab` is the current of the copy `i`. Now
substitute `xᵢ = i + 1 + yᵢ`. The constants are added only to the entries on the diagonal, which are even. The part of
`eₛ₊₁` that is linear in the `yᵢ` is `∑ᵢ mₛᵢ yᵢ` with the matrix `(mₛᵢ)`, `s, i < L`, of rational numbers from
`RectangularW.Miura.ElementarySymmetric`. This matrix is invertible, so after a linear change of the variables the
linear part of the entry `(a, b)` of `eₛ₊₁` is a variable. This is the hypothesis of the criterion for free generation
in `VertexAlgebraTools.LeadingTerms.SuperFreeGeneration`.
-/

@[expose] public section

noncomputable section

namespace RectangularW.Super

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I]

/-! ### The elementary symmetric functions of matrices -/

section Classical

variable {V : Type*} [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V] (x : ℕ → I → I → V)

variable (R) in
/-- The matrix entry `(a, b)` of the elementary symmetric function `eₛ = ∑ x_{i₁} x_{i₂} ⋯ x_{iₛ}`,
`L > i₁ > ⋯ > iₛ ≥ 0`, of the matrices `x₀, …, x_{L-1}`. The entries of the matrices are vectors of a vertex
superalgebra, for example polynomials in supercommuting variables, and the product of two entries `v` and `w` is
`v₍₋₁₎w`. -/
private def classicalMiura : ℕ → ℕ → I → I → V
  | _, 0, a, b => dl R a b • vac (𝕜 := R)
  | 0, _ + 1, _, _ => 0
  | L + 1, s + 1, a, b =>
    classicalMiura L (s + 1) a b + ∑ e, prod (𝕜 := R) (-1) (x L a e) (classicalMiura L s e b)

/-- The function `e₀` is the identity matrix. -/
private theorem classicalMiura_zero (L : ℕ) (a b : I) : classicalMiura R x L 0 a b = dl R a b • vac (𝕜 := R) := by
  cases L <;> rfl

/-- One more matrix in the elementary symmetric functions. -/
private theorem classicalMiura_succ (L s : ℕ) (a b : I) : classicalMiura R x (L + 1) (s + 1) a b =
    classicalMiura R x L (s + 1) a b + ∑ e, prod (𝕜 := R) (-1) (x L a e) (classicalMiura R x L s e b) := rfl

/-- A homomorphism maps the elementary symmetric functions of matrices to those of the images. -/
private theorem map_classicalMiura {W : Type*} [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W]
    (F : VertexAlgHom R V W) (L s : ℕ) (a b : I) :
    F (classicalMiura R x L s a b) = classicalMiura R (fun i a b => F (x i a b)) L s a b := by
  induction L generalizing s a b with
  | zero => cases s <;> simp [classicalMiura, F.map_vac]
  | succ L ih =>
    cases s with
    | zero => simp [classicalMiura, F.map_vac]
    | succ s => simp only [classicalMiura_succ, map_add, map_sum, F.map_prod, ih]

/-- **The constant and the linear part of the elementary symmetric functions** at the point `xᵢ = i + 1`. Let the
entries of the matrices `yᵢ` be polynomials without constant term. For the matrices `xᵢ = i + 1 + yᵢ` the function `eₛ`
is the elementary symmetric function `eₛ` of the numbers `1, …, L` plus the sum over `i` of `yᵢ` times the elementary
symmetric function `eₛ₋₁` of these numbers without `i + 1`, up to terms of degree at least two. -/
private theorem classicalMiura_modEq {G : Type*} {par : G → Parity} {y : ℕ → I → I → SymbolAlgebra R par}
    (hy : ∀ i a b, y i a b ∈ degGE R par 1) (L s : ℕ) (a b : I) :
    classicalMiura R (fun i a b => (algebraMap ℚ R (i + 1) * dl R a b) • vac (𝕜 := R) + y i a b) L s a b ≡
      (algebraMap ℚ R ((esymmPoly L).coeff s) * dl R a b) • vac (𝕜 := R) +
        ∑ i ∈ Finset.range L, algebraMap ℚ R ((Polynomial.X * esymmPolyOmit L i).coeff s) • y i a b
        [SMOD degGE R par 2] := by
  induction L generalizing s a b with
  | zero => cases s <;> simp [classicalMiura, Polynomial.coeff_one]
  | succ L ih =>
    cases s with
    | zero => simp [classicalMiura]
    | succ s =>
      have h1 : ∀ e, prod (𝕜 := R) (-1) (y L a e) (classicalMiura R _ L s e b) ≡
          (algebraMap ℚ R ((esymmPoly L).coeff s) * dl R e b) • y L a e [SMOD degGE R par 2] := fun e => by
        have h2 := ((ih s e b).mono (degGE_anti one_le_two)).trans (SModEq.rfl.add (SModEq.zero.mpr
          (sum_mem fun i _ => Submodule.smul_mem _ _ (hy i e b))))
        have h3 := prod_mem_degGE (hy L a e) (SModEq.sub_mem.mp h2) (-1)
        rw [SModEq.sub_mem]
        rwa [add_zero, map_sub, map_smul, prod_vac_neg_one] at h3
      have h := (ih (s + 1) a b).add (((ih s a b).smul (algebraMap ℚ R (L + 1))).add
        (SModEq.sum (s := Finset.univ) fun e _ => h1 e))
      convert h using 1
      · rw [classicalMiura_succ]
        simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, vac_neg_one, Finset.sum_add_distrib,
          mul_smul, ← Finset.smul_sum, sum_dl_smul]
      · rw [coeff_esymmPoly_succ, sum_esymmPolyOmit_succ]
        simp only [map_add, map_mul, mul_smul, ← Finset.smul_sum, sum_dl_smul']
        module

end Classical

/-! ### The leading terms of the fields -/

section Leading

variable (p : I → Parity) (α : R)

/-- The list of the operator products of the currents. -/
private abbrev curOPE : LinearOPE R (ℕ × I × I) := copies ℕ (currentOPE p α)

/-- The matrices `xᵢ` of supercommuting variables that are the leading terms of the matrices of currents: the entry
`(a, b)` is `(-1)^{|b|}` times the variable with the index `(i, a, b)`. -/
private abbrev curSymbol (i : ℕ) : I → I → SymbolAlgebra R (curOPE p α).par :=
  signedCurrent R p fun z => Voa.gen _ (i, z)

variable {p α}

/-- **The leading term of `Uₛ`.** The rank of the field `Uₛ` is at most `s`, and its leading term is the elementary
symmetric function `eₛ` of matrices of supercommuting variables. -/
private theorem symbol_miura {σ : ℕ → AffineCopies p α →ₗ[R] SymbolAlgebra R (curOPE p α).par}
    (hσ : IsSymbol (curOPE p α) (fun _ => 1) σ) (L s : ℕ) (a b : I) :
    miura p α L s a b ∈ rankLT (curOPE p α) (fun _ => 1) (s + 1) ∧
      σ s (miura p α L s a b) = classicalMiura R (curSymbol p α) L s a b := by
  have h0 : ∀ L (a b : I), miura p α L 0 a b ∈ rankLT (curOPE p α) (fun _ => 1) (0 + 1) ∧
      σ 0 (miura p α L 0 a b) = classicalMiura R (curSymbol p α) L 0 a b := fun L a b => by
    rw [miura_zero, classicalMiura_zero, map_smul]
    exact ⟨Submodule.smul_mem _ _ (word_mem_rankLT (l := []) (by simp) Nat.zero_lt_one), congrArg _ hσ.vac⟩
  induction L generalizing s a b with
  | zero =>
    cases s with
    | zero => exact h0 _ _ _
    | succ s => rw [miura_zero_succ, map_zero]; exact ⟨zero_mem _, rfl⟩
  | succ L ih =>
    cases s with
    | zero => exact h0 _ _ _
    | succ s =>
      have hT := T_mem_rankLT isRank_one (ih s a b).1
      have hJ : ∀ e, cur p α L a e ∈ rankLT (curOPE p α) (fun _ => 1) (1 + 1) := fun e =>
        Submodule.smul_mem _ _ (word_mem_rankLT (l := [((L, a, e), -1)]) (by simp) Nat.one_lt_two)
      have h1 : ∀ e, σ (s + 1) (prod (𝕜 := R) (-1) (cur p α L a e) (miura p α L s e b)) =
          prod (𝕜 := R) (-1) (curSymbol p α L a e) (classicalMiura R (curSymbol p α) L s e b) := fun e => by
        rw [add_comm s, hσ.prod isRank_one (hJ e) (ih s e b).1, (ih s e b).2, cur, signedCurrent, map_smul]
        exact congrArg (fun v => prod (𝕜 := R) (-1) (sgn R (p e) • v) _) (hσ.word [((L, a, e), -1)] (by simp))
      rw [miura_succ, map_sub, map_add, map_sum, map_smul, hσ.low _ _ hT, smul_zero, sub_zero, (ih _ _ _).2,
        classicalMiura_succ]
      refine ⟨sub_mem (add_mem (ih _ _ _).1 (sum_mem fun e _ => ?_)) ?_, by simp only [h1]⟩
      · exact rankLT_mono (by omega) (prod_mem_rankLT isRank_one (hJ e) (ih s e b).1 _)
      · exact Submodule.smul_mem _ _ (rankLT_mono (Nat.le_succ _) hT)

end Leading

/-! ### Linear independence -/

/-- **Words in the derivatives of `U₁, …, U_L` with different multisets of letters are linearly independent**, if no odd
letter is repeated. The letter `((s, a, b), r)` stands for the `r`-th derivative of `Uₛ₊₁^{ab}`, divided by `r!`, and it
has the parity `|a| + |b|`. -/
theorem linearIndependent_miura_word (p : I → Parity) (α : R) (L : ℕ) {κ : Type*} (l : κ → List (MatLetter I))
    (hl : Function.Injective fun k => (l k : Multiset (MatLetter I))) (hL : ∀ k, ∀ x ∈ l k, x.1.1 < L)
    (hodd : ∀ k, OddNodup (matPar p) (l k : Multiset (MatLetter I))) :
    LinearIndependent R fun k => modeWord R (miuraGen p α L) (l k) := by
  obtain ⟨σ, hσ⟩ := exists_isSymbol (IsLie.copies (J := ℕ) (currentOPE_isLie p α)) isRank_one
  obtain ⟨B, hB⟩ := exists_inverse_esymmPolyOmit L
  -- the substitution `xᵢ = i + 1 + yᵢ`, where the entries of `yᵢ` are linear forms
  let y : ℕ → I → I → SymbolAlgebra R (matPar p) := fun i a b =>
    ∑ t : Fin L, algebraMap ℚ R (B i t) • Voa.gen _ ((t : ℕ), a, b)
  let x : ℕ → I → I → SymbolAlgebra R (matPar p) := fun i a b =>
    (algebraMap ℚ R (i + 1) * dl R a b) • vac (𝕜 := R) + y i a b
  have hx : ∀ i a b, proj (𝕜 := R) (p a + p b) (x i a b) = x i a b := fun i a b => by
    have h1 : ∀ t : Fin L, proj (𝕜 := R) (p a + p b) (Voa.gen (commOPE R (matPar p)) ((t : ℕ), a, b)) = Voa.gen _ _ :=
      fun t => Voa.gen_homog (commOPE R (matPar p)) (t, a, b)
    simp only [x, y, map_add, map_sum, map_smul, h1]
    by_cases h : a = b
    · rw [h, Parity.add_self, proj_vac]
    · rw [dl_ne h, mul_zero, zero_smul, zero_smul]
  -- the homomorphism that maps the matrices of the variables to the matrices `xᵢ`
  have hF : HasOPE (commOPE R (curOPE p α).par) fun z : ℕ × I × I => sgn R (p z.2.2) • x z.1 z.2.1 z.2.2 :=
    hasOPE_commOPE fun z => by rw [map_smul]; exact congrArg _ (hx z.1 z.2.1 z.2.2)
  have hFx : (fun i a b => hF.lift (curSymbol p α i a b)) = x := by
    funext i a b
    rw [curSymbol, signedCurrent, map_smul, hF.lift_gen, smul_smul, sgn_mul_self, one_smul]
  refine linearIndependent_modeWord_of_symbol_linear_part isRank_one hσ (u := miuraGen p α L) (d := fun z => z.1 + 1)
    (q := matPar p) (s := {z | z.1 < L}) (fun z _ => (symbol_miura hσ _ _ _ _).1) (fun z _ => miura_homog p α L _ _ _)
    hF.lift (fun z (hz : z.1 < L) => ⟨algebraMap ℚ R ((esymmPoly L).coeff (z.1 + 1)) * dl R z.2.1 z.2.2, ?_⟩) hL
    (fun k => oddNodup_coe.mp (hodd k)) hl
  -- the linear part of the entry `(a, b)` of `eₛ₊₁` is the variable with the index `(s, a, b)`
  have h := classicalMiura_modEq (R := R) (y := y)
    (fun _ _ _ => sum_mem fun _ _ => Submodule.smul_mem _ _ (gen_mem_degGE _)) L (z.1 + 1) z.2.1 z.2.2
  rw [sum_esymmPolyOmit_smul hB (fun t : Fin L => Voa.gen (commOPE R (matPar p)) ((t : ℕ), z.2)) ⟨z.1, hz⟩,
    SModEq.sub_mem, ← sub_sub] at h
  rw [miuraGen, (symbol_miura hσ _ _ _ _).2, map_classicalMiura, hFx]
  exact h

/-- **The ordered words in the derivatives of `U₁, …, U_L` without repeated odd letters are linearly independent.** Here
`ord` chooses an order of the letters for every finite multiset. -/
theorem linearIndependent_miura (p : I → Parity) (α : R) (L : ℕ) (ord : Multiset (MatLetter I) → List (MatLetter I))
    (hord : ∀ m, (ord m : Multiset (MatLetter I)) = m) :
    LinearIndependent R fun m : {m : MatMonomial p // ∀ x ∈ m.1, x.1.1 < L} =>
      modeWord R (miuraGen p α L) (ord m.1.1) :=
  linearIndependent_miura_word p α L (fun m : {m : MatMonomial p // ∀ x ∈ m.1, x.1.1 < L} => ord m.1.1)
    (fun _ _ h => Subtype.ext (Subtype.ext (by simpa only [hord] using h)))
    (fun m x hx => m.2 x (by rw [← hord m.1.1]; exact hx)) fun m => by rw [hord]; exact m.1.2

end RectangularW.Super
