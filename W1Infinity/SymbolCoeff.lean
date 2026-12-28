module

public import W1Infinity.Invariant

import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The coefficient of a generator in a product

For a vector `x` of `W1Inf R ε₁ ε₂ ψ` let `x_s` be the coefficient of the generator `u_{s+1}` in the basis
of ordered monomials, and `x_∅` the coefficient of the vacuum. Then

* `(a₍₋₁₎b)_s = a_s b_∅ + a_∅ b_s` (`coeff_gen_mul`), and `(a₍ₘ₎b)_s = 0` for the other `m ≤ 0`
  (`coeff_gen_prod`);
* `(V₍₁₎b)_{s+1} = (s+2) b_s` (`coeff_gen_spin3`).

In free bosons these are statements about symbols, which are symmetric polynomials; the elementary
symmetric polynomials are algebraically independent.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

open MvPolynomial (X C pderiv esymm psum rename)

namespace W1Inf

section Units

variable {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₂ : Rˣ) (N : ℕ)

/-- The symbol as a polynomial in the elementary symmetric polynomials. -/
def symPoly (x : W1Inf R ε₁ ε₂ (N * level₃ ε₁ ε₂)) : MvPolynomial (Fin N) R :=
  ∑ m ∈ x.coeff.support, x.coeff m • ((wMonList m).map (letter (ε₁ * ε₂ : R) N)).prod

theorem esymmSubst_symPoly (x : W1Inf R ε₁ ε₂ (N * level₃ ε₁ ε₂)) :
    esymmSubst R N (symPoly ε₁ ε₂ N x) = symbol (toFock ε₁ ε₂ N x) := by
  conv_rhs => rw [eq_sum_basis x]
  unfold symPoly
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, map_smul, map_smul, symbol_toFock_basis]

theorem linCoeff_symPoly (x : W1Inf R ε₁ ε₂ (N * level₃ ε₁ ε₂)) (j : Fin N) :
    linCoeff j (symPoly ε₁ ε₂ N x) = x.coeff (Finsupp.single (j.1, 0) 1) * (ε₁ * ε₂ : R) ^ j.1 :=
  (coeff_gen_of_symbol ε₁ ε₂ N j x _ (esymmSubst_symPoly ε₁ ε₂ N x).symm).symm

theorem constantCoeff_symPoly (x : W1Inf R ε₁ ε₂ (N * level₃ ε₁ ε₂)) :
    MvPolynomial.constantCoeff (symPoly ε₁ ε₂ N x) = x.coeff 0 := by
  classical
  have h : ∀ m ∈ x.coeff.support, MvPolynomial.constantCoeff
      (x.coeff m • ((wMonList m).map (letter (ε₁ * ε₂ : R) N)).prod) =
      if m = 0 then x.coeff 0 else 0 := by
    intro m _
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.constantCoeff_C]
    by_cases hm : m = 0
    · rw [ite_eq_left hm, hm, wMonList_zero, List.map_nil, List.prod_nil, map_one, mul_one]
    · rw [ite_eq_right hm]
      cases hl : wMonList m with
      | nil => exact absurd (wMonList_eq_nil hl) hm
      | cons p l => rw [List.map_cons, List.prod_cons, map_mul, constantCoeff_letter, zero_mul,
          mul_zero]
  unfold symPoly
  rw [map_sum, Finset.sum_congr rfl h, Finset.sum_ite_eq']
  split
  · rfl
  · rename_i h1; rw [Finsupp.notMem_support_iff.mp h1]

theorem symPoly_mul (x y : W1Inf R ε₁ ε₂ (N * level₃ ε₁ ε₂)) :
    symPoly ε₁ ε₂ N (prod (𝕜 := R) (-1) x y) = symPoly ε₁ ε₂ N x * symPoly ε₁ ε₂ N y := by
  apply esymmSubst_injective
  rw [esymmSubst_symPoly, VertexAlgHom.map_prod, symbol_mul, map_mul, esymmSubst_symPoly,
    esymmSubst_symPoly]

theorem symPoly_prod {m : ℤ} (hm : m ≤ 0) (hm' : m ≠ -1)
    (x y : W1Inf R ε₁ ε₂ (N * level₃ ε₁ ε₂)) : symPoly ε₁ ε₂ N (prod (𝕜 := R) m x y) = 0 := by
  apply esymmSubst_injective
  rw [esymmSubst_symPoly, VertexAlgHom.map_prod, (symbol_prod_aux _ _).1 m hm, ite_eq_right hm',
    map_zero]

variable (R) in
/-- `∑ xᵢ² ∂ᵢ` in terms of elementary symmetric polynomials. -/
def symDeriv (N : ℕ) : Derivation R (MvPolynomial (Fin N) R) (MvPolynomial (Fin N) R) :=
  MvPolynomial.mkDerivation R fun i => X ⟨0, i.pos⟩ * X i -
    C ((i.1 : R) + 2) * if h : i.1 + 1 < N then X ⟨i.1 + 1, h⟩ else 0

omit [Algebra ℚ R] in
theorem symDeriv_X (i : Fin N) : symDeriv R N (X i) = X ⟨0, i.pos⟩ * X i -
    C ((i.1 : R) + 2) * if h : i.1 + 1 < N then X ⟨i.1 + 1, h⟩ else 0 :=
  MvPolynomial.mkDerivation_X _ _ _

theorem esymmSubst_symDeriv (f : MvPolynomial (Fin N) R) :
    esymmSubst R N (symDeriv R N f) = sqDeriv R N (esymmSubst R N f) := by
  have hC : ∀ a : R, sqDeriv R N (C a) = 0 := fun a =>
    Finset.sum_eq_zero fun i _ => by rw [MvPolynomial.pderiv_C, mul_zero]
  have hX : ∀ i : Fin N, esymmSubst R N (X i) = esymm (Fin N) R (i.1 + 1) := fun i =>
    MvPolynomial.aeval_X _ i
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.derivation_C, map_zero, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      MvPolynomial.algebraMap_eq, hC]
  | add f g hf hg => rw [map_add, map_add, map_add, sqDeriv_add, hf, hg]
  | mul_X f i hf =>
    rw [Derivation.leibniz, map_add, map_mul (esymmSubst R N) f (X i), sqDeriv_mul, ← hf, smul_eq_mul,
      smul_eq_mul, map_mul, map_mul, symDeriv_X, map_sub, map_mul, map_mul, hX, hX,
      sqDeriv_esymm]
    have e : esymmSubst R N (if h : i.1 + 1 < N then X ⟨i.1 + 1, h⟩ else 0) =
        esymm (Fin N) R (i.1 + 1 + 1) := by
      by_cases h : i.1 + 1 < N
      · rw [dite_eq_left h, hX]
      · rw [dite_eq_right h, map_zero, esymm_eq_zero (by omega)]
    rw [e, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq, map_add,
      map_natCast, map_ofNat]
    push_cast
    ring

omit [Algebra ℚ R] in
theorem linCoeff_symDeriv (f : MvPolynomial (Fin N) R) {j : ℕ} (hj : j + 1 < N) :
    MvPolynomial.constantCoeff (symDeriv R N f) = 0 ∧
      linCoeff ⟨j + 1, hj⟩ (symDeriv R N f) =
        -(((j : R) + 2) * linCoeff ⟨j, by omega⟩ f) := by
  have h0 : ∀ i : Fin N, MvPolynomial.constantCoeff (symDeriv R N (X i)) = 0 := by
    intro i
    rw [symDeriv_X, map_sub, map_mul, map_mul, MvPolynomial.constantCoeff_X, zero_mul, zero_sub]
    split
    · rw [MvPolynomial.constantCoeff_X, mul_zero, neg_zero]
    · rw [map_zero, mul_zero, neg_zero]
  have h1 : ∀ i : Fin N, linCoeff ⟨j + 1, hj⟩ (symDeriv R N (X i)) =
      if i.1 = j then -((j : R) + 2) else 0 := by
    intro i
    rw [symDeriv_X, map_sub, linCoeff_mul, MvPolynomial.constantCoeff_X, MvPolynomial.constantCoeff_X,
      mul_zero, zero_mul, add_zero, zero_sub, linCoeff_C_mul]
    by_cases h : i.1 + 1 < N
    · rw [dite_eq_left h, linCoeff_X]
      by_cases hi : i.1 = j
      · rw [ite_eq_left (by ext; simp [hi]), ite_eq_left hi, hi, mul_one]
      · rw [ite_eq_right (fun h' => hi (by simpa using congrArg Fin.val h')), ite_eq_right hi, mul_zero,
          neg_zero]
    · rw [dite_eq_right h, map_zero, mul_zero, neg_zero, ite_eq_right (by omega)]
  induction f using MvPolynomial.induction_on with
  | C a =>
    refine ⟨by rw [MvPolynomial.derivation_C, map_zero], ?_⟩
    rw [MvPolynomial.derivation_C, map_zero, linCoeff_eq, MvPolynomial.pderiv_C, map_zero, mul_zero,
      neg_zero]
  | add f g hf hg =>
    refine ⟨by rw [map_add, map_add, hf.1, hg.1, add_zero], ?_⟩
    rw [map_add, map_add, map_add, hf.2, hg.2]; ring
  | mul_X f i hf =>
    refine ⟨?_, ?_⟩
    · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, h0, hf.1, mul_zero,
        mul_zero, add_zero]
    · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, linCoeff_mul, linCoeff_mul, h0, hf.1,
        h1, linCoeff_mul, MvPolynomial.constantCoeff_X, linCoeff_X i ⟨j, by omega⟩]
      by_cases hi : i.1 = j
      · rw [ite_eq_left hi, ite_eq_left (by ext; exact hi)]; ring
      · rw [ite_eq_right hi, ite_eq_right (fun h' => hi (congrArg Fin.val h'))]; ring

theorem linCoeff_symPoly_spin3 (x : W1Inf R ε₁ ε₂ (N * level₃ ε₁ ε₂)) {j : ℕ} (hj : j + 1 < N) :
    linCoeff ⟨j + 1, hj⟩ (symPoly ε₁ ε₂ N (prod (𝕜 := R) 1 (spin3 (ε₁ : R) ε₂ _) x)) =
      (ε₁ * ε₂ : R) * (((j : R) + 2) * linCoeff ⟨j, by omega⟩ (symPoly ε₁ ε₂ N x)) := by
  have h : symPoly ε₁ ε₂ N (prod (𝕜 := R) 1 (spin3 (ε₁ : R) ε₂ _) x) =
      (-(ε₁ * ε₂ : R)) • symDeriv R N (symPoly ε₁ ε₂ N x) := by
    apply esymmSubst_injective
    rw [esymmSubst_symPoly, symbol_spin3_mul, map_smul, esymmSubst_symDeriv, esymmSubst_symPoly]
  rw [h, map_smul, (linCoeff_symDeriv N _ hj).2, smul_eq_mul]
  ring

end Units

/-! ### Over any base ring -/

section General

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ : R}

/-- Induction over the basis of ordered monomials. -/
theorem basis_induction {p : W1Inf R ε₁ ε₂ ψ → Prop} (h0 : p 0) (hadd : ∀ x y, p x → p y → p (x + y))
    (hsmul : ∀ (c : R) x, p x → p (c • x)) (hb : ∀ m, p (basis m)) (x : W1Inf R ε₁ ε₂ ψ) : p x := by
  have hx : x ∈ Submodule.span R (Set.range (basis (R := R) (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ))) :=
    basis.mem_span x
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨m, rfl⟩ := hx; exact hb m
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul c x _ hx => exact hsmul c x hx

theorem coeff_prod_basis (n : ℤ) (m₁ m₂ m : WMonomial) :
    (prod (𝕜 := R) n (basis m₁ : W1Inf R ε₁ ε₂ ψ) (basis m₂)).coeff m =
      paramHom ε₁ ε₂ ψ ((prod (𝕜 := Par) n (basis m₁ : Univ) (basis m₂)).coeff m) := by
  have h := congrArg (fun y => y.coeff m)
    ((ofUniv_isVertexHom ε₁ ε₂ ψ).map_prod n (basis m₁ : Univ) (basis m₂))
  rw [show ofUniv ε₁ ε₂ ψ (basis m₁) = basis m₁ from map_basis _ _ _ _ m₁,
    show ofUniv ε₁ ε₂ ψ (basis m₂) = basis m₂ from map_basis _ _ _ _ m₂] at h
  exact h.symm

/-- The products `a₍ₘ₎b`, `m ≤ 0`, `m ≠ -1`, contain no generator without derivatives. -/
theorem coeff_gen_prod {m : ℤ} (hm : m ≤ 0) (hm' : m ≠ -1) (s : ℕ) (x y : W1Inf R ε₁ ε₂ ψ) :
    (prod (𝕜 := R) m x y).coeff (Finsupp.single (s, 0) 1) = 0 := by
  have hU : ∀ m₁ m₂ : WMonomial, (prod (𝕜 := Par) m (basis m₁ : Univ) (basis m₂)).coeff
      (Finsupp.single (s, 0) 1) = 0 := by
    intro m₁ m₂
    refine par_eq_zero (s + 1) fun a b N hN => ?_
    rw [← coeff_prod_basis]
    have h := linCoeff_symPoly a b N (prod (𝕜 := ℚ) m (basis m₁) (basis m₂)) ⟨s, by omega⟩
    rw [symPoly_prod a b N hm hm', map_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_right
      (pow_ne_zero _ (mul_ne_zero a.ne_zero b.ne_zero))
  induction x using basis_induction with
  | h0 => rw [map_zero, LinearMap.zero_apply]; rfl
  | hadd x x' hx hx' =>
    rw [map_add, LinearMap.add_apply, coeff_add, Finsupp.add_apply, hx, hx', add_zero]
  | hsmul c x hx =>
    rw [map_smul, LinearMap.smul_apply, coeff_smul, Finsupp.smul_apply, hx, smul_zero]
  | hb m₁ =>
    induction y using basis_induction with
    | h0 => rw [map_zero]; rfl
    | hadd y y' hy hy' => rw [map_add, coeff_add, Finsupp.add_apply, hy, hy', add_zero]
    | hsmul c y hy => rw [map_smul, coeff_smul, Finsupp.smul_apply, hy, smul_zero]
    | hb m₂ => rw [coeff_prod_basis, hU, map_zero]

/-- The coefficient of a generator in a normally ordered product. -/
theorem coeff_gen_mul (s : ℕ) (x y : W1Inf R ε₁ ε₂ ψ) :
    (prod (𝕜 := R) (-1) x y).coeff (Finsupp.single (s, 0) 1) =
      x.coeff (Finsupp.single (s, 0) 1) * y.coeff 0 +
        x.coeff 0 * y.coeff (Finsupp.single (s, 0) 1) := by
  have hU : ∀ m₁ m₂ : WMonomial, (prod (𝕜 := Par) (-1) (basis m₁ : Univ) (basis m₂)).coeff
      (Finsupp.single (s, 0) 1) - ((basis m₁ : Univ).coeff (Finsupp.single (s, 0) 1) *
        (basis m₂ : Univ).coeff 0 + (basis m₁ : Univ).coeff 0 *
          (basis m₂ : Univ).coeff (Finsupp.single (s, 0) 1)) = 0 := by
    intro m₁ m₂
    refine par_eq_zero (s + 1) fun a b N hN => ?_
    have h := linCoeff_symPoly a b N (prod (𝕜 := ℚ) (-1) (basis m₁) (basis m₂)) ⟨s, by omega⟩
    rw [symPoly_mul, linCoeff_mul, linCoeff_symPoly, linCoeff_symPoly, constantCoeff_symPoly,
      constantCoeff_symPoly] at h
    have hp : ((a * b : ℚ) ^ s) ≠ 0 := pow_ne_zero _ (mul_ne_zero a.ne_zero b.ne_zero)
    have hb : ∀ m' m : WMonomial, paramHom (a : ℚ) b (N * level₃ a b) ((basis m' : Univ).coeff m) =
        (basis m' : W1Inf ℚ a b (N * level₃ a b)).coeff m := fun m' m =>
      congrArg (fun y => y.coeff m) (map_basis (ε₁' := (a : ℚ)) (ε₂' := (b : ℚ))
        (ψ' := (N * level₃ a b : ℚ)) (paramHom (a : ℚ) b (N * level₃ a b)) (paramHom_e₁ _ _ _)
          (paramHom_e₂ _ _ _) (paramHom_ψ _ _ _) m')
    rw [map_sub, ← coeff_prod_basis, map_add, map_mul, map_mul, hb, hb, hb, hb, sub_eq_zero]
    refine mul_right_cancel₀ hp (h.symm.trans ?_)
    ring
  have hU' : ∀ m₁ m₂ : WMonomial, (prod (𝕜 := R) (-1) (basis m₁ : W1Inf R ε₁ ε₂ ψ) (basis m₂)).coeff
      (Finsupp.single (s, 0) 1) = (basis m₁ : W1Inf R ε₁ ε₂ ψ).coeff (Finsupp.single (s, 0) 1) *
        (basis m₂ : W1Inf R ε₁ ε₂ ψ).coeff 0 + (basis m₁ : W1Inf R ε₁ ε₂ ψ).coeff 0 *
          (basis m₂ : W1Inf R ε₁ ε₂ ψ).coeff (Finsupp.single (s, 0) 1) := by
    intro m₁ m₂
    have h := congrArg (paramHom ε₁ ε₂ ψ) (sub_eq_zero.mp (hU m₁ m₂))
    have hb : ∀ m' m : WMonomial, paramHom ε₁ ε₂ ψ ((basis m' : Univ).coeff m) =
        (basis m' : W1Inf R ε₁ ε₂ ψ).coeff m := fun m' m =>
      congrArg (fun y => y.coeff m) (map_basis (paramHom ε₁ ε₂ ψ) (paramHom_e₁ _ _ _)
          (paramHom_e₂ _ _ _) (paramHom_ψ _ _ _) m')
    rwa [← coeff_prod_basis, map_add, map_mul, map_mul, hb, hb, hb, hb] at h
  induction x using basis_induction with
  | h0 => rw [map_zero, LinearMap.zero_apply]; simp
  | hadd x x' hx hx' =>
    simp only [map_add, LinearMap.add_apply, coeff_add, Finsupp.add_apply, hx, hx']; ring
  | hsmul c x hx =>
    simp only [map_smul, LinearMap.smul_apply, coeff_smul, Finsupp.smul_apply, hx, smul_eq_mul]; ring
  | hb m₁ =>
    induction y using basis_induction with
    | h0 => rw [map_zero]; simp
    | hadd y y' hy hy' => simp only [map_add, coeff_add, Finsupp.add_apply, hy, hy']; ring
    | hsmul c y hy =>
      simp only [map_smul, coeff_smul, Finsupp.smul_apply, hy, smul_eq_mul]; ring
    | hb m₂ => exact hU' m₁ m₂

/-- `V₍₁₎` raises the spin: the coefficient of `u_{s+2}` in `V₍₁₎x` is `s + 2` times that of
`u_{s+1}` in `x`. -/
theorem coeff_gen_spin3 (s : ℕ) (x : W1Inf R ε₁ ε₂ ψ) :
    (prod (𝕜 := R) 1 (spin3 ε₁ ε₂ ψ) x).coeff (Finsupp.single (s + 1, 0) 1) =
      ((s : R) + 2) * x.coeff (Finsupp.single (s, 0) 1) := by
  have hU : ∀ m : WMonomial, (prod (𝕜 := Par) 1 (spin3 Par.e₁ Par.e₂ Par.ψ) (basis m : Univ)).coeff
      (Finsupp.single (s + 1, 0) 1) -
        ((s : Par) + 2) * (basis m : Univ).coeff (Finsupp.single (s, 0) 1) = 0 := by
    intro m
    refine par_eq_zero (s + 2) fun a b N hN => ?_
    have h1 := linCoeff_symPoly_spin3 a b N (basis m) (j := s) (by omega)
    rw [linCoeff_symPoly, linCoeff_symPoly] at h1
    have hp : ((a * b : ℚ) ^ (s + 1)) ≠ 0 := pow_ne_zero _ (mul_ne_zero a.ne_zero b.ne_zero)
    have h2 := congrArg (fun y => y.coeff (Finsupp.single (s + 1, 0) 1))
      ((ofUniv_isVertexHom (a : ℚ) b (N * level₃ a b)).map_prod 1 (spin3 Par.e₁ Par.e₂ Par.ψ)
        (basis m : Univ))
    have h3 : ofUniv (a : ℚ) b (N * level₃ a b) (basis m) = basis m := map_basis _ _ _ _ m
    rw [map_spin3, h3] at h2
    have h4 := congrArg (fun y => y.coeff (Finsupp.single (s, 0) 1)) h3
    rw [map_sub, map_mul, map_add, map_natCast, map_ofNat, sub_eq_zero]
    refine (h2.trans ?_).trans (congrArg (((s : ℚ) + 2) * ·) h4).symm
    refine mul_right_cancel₀ hp (h1.trans ?_)
    rw [pow_succ]
    ring
  induction x using basis_induction with
  | h0 => rw [map_zero]; simp
  | hadd x x' hx hx' => simp only [map_add, coeff_add, Finsupp.add_apply, hx, hx']; ring
  | hsmul c x hx => simp only [map_smul, coeff_smul, Finsupp.smul_apply, hx, smul_eq_mul]; ring
  | hb m =>
    have h := congrArg (paramHom ε₁ ε₂ ψ) (sub_eq_zero.mp (hU m))
    have h2 := congrArg (fun y => y.coeff (Finsupp.single (s + 1, 0) 1))
      ((ofUniv_isVertexHom ε₁ ε₂ ψ).map_prod 1 (spin3 Par.e₁ Par.e₂ Par.ψ) (basis m : Univ))
    have h3 : ofUniv ε₁ ε₂ ψ (basis m) = basis m := map_basis _ _ _ _ m
    rw [map_spin3, h3] at h2
    have h4 := congrArg (fun y => y.coeff (Finsupp.single (s, 0) 1)) h3
    rw [map_mul, map_add, map_natCast, map_ofNat] at h
    exact (h2.symm.trans h).trans (congrArg (((s : R) + 2) * ·) h4)

end General

end W1Inf

end W1Infinity
