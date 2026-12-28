module

public import W1Infinity.Spin3
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Symbols of free-boson fields

The symbol of a vector in the Fock space of `N` bosons is obtained by setting all derivatives of
the bosons to zero: `X (i, 0) ↦ xᵢ`, `X (i, r+1) ↦ 0`. For `m ≤ 1` the symbol of a product depends
only on the symbols of the factors:

* `symbol (a₍₋₁₎b) = symbol a * symbol b`, and `symbol (a₍ₘ₎b) = 0` for the other `m ≤ 0`;
* `symbol (a₍₁₎b) = φ ∑ᵢ ∂ᵢ(symbol a) ∂ᵢ(symbol b)`.

The symbol of `u_{s+1}` is `p^s e_{s+1}(x)`, and that of the spin-three field is `(p²/3) ∑ xᵢ³`.
Together they give the symbol of `V₍₁₎u_s` (`symbol_spin3_gen`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

open MvPolynomial (X C pderiv esymm psum rename)

variable {R : Type*} [CommRing R]

/-! ### The symbol map -/

section Symbol

variable (R) in
/-- `X (i, 0) ↦ X i` and `X (i, r+1) ↦ 0`. -/
def symHom (N : ℕ) : MvPolynomial (Fin N × ℕ) R →ₐ[R] MvPolynomial (Fin N) R :=
  MvPolynomial.aeval fun x => if x.2 = 0 then X x.1 else 0

theorem symHom_X {N : ℕ} (i : Fin N) (r : ℕ) :
    symHom R N (X (i, r)) = if r = 0 then X i else 0 := by
  rw [symHom, MvPolynomial.aeval_X]

theorem symHom_pderiv {N : ℕ} (i : Fin N) (f : MvPolynomial (Fin N × ℕ) R) :
    symHom R N (pderiv (i, 0) f) = pderiv i (symHom R N f) := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.pderiv_C, map_zero, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      MvPolynomial.algebraMap_eq, MvPolynomial.pderiv_C]
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
  | mul_X f x hf =>
    obtain ⟨j, r⟩ := x
    rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, map_mul, MvPolynomial.pderiv_mul, hf]
    congr 2
    rw [symHom_X]
    by_cases h : (j, r) = (i, 0)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rw [MvPolynomial.pderiv_X_self, map_one, ite_eq_left rfl, MvPolynomial.pderiv_X_self]
    · rw [MvPolynomial.pderiv_X_of_ne h, map_zero]
      by_cases hr : r = 0
      · rw [ite_eq_left hr, MvPolynomial.pderiv_X_of_ne fun h' => h (by rw [h', hr])]
      · rw [ite_eq_right hr, map_zero]

theorem symHom_T {N : ℕ} (f : MvPolynomial (Fin N × ℕ) R) :
    symHom R N (MultiHeisenbergVOA.T_poly N f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [MultiHeisenbergVOA.T_poly_C, map_zero]
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | mul_X f x hf =>
    obtain ⟨j, r⟩ := x
    rw [MultiHeisenbergVOA.T_poly_mul, map_add, map_mul, map_mul, hf, zero_mul, zero_add,
      MultiHeisenbergVOA.T_poly_X, map_smul, symHom_X, ite_eq_right (Nat.succ_ne_zero r), smul_zero,
      mul_zero]

variable {N : ℕ} {φ : R}

/-- The symbol of a vector in the Fock space of `N` bosons. -/
def symbol : MultiHeisenbergVOA R N φ →ₗ[R] MvPolynomial (Fin N) R :=
  (symHom R N).toLinearMap ∘ₗ MultiHeisenbergVOA.toPolyEquiv.toLinearMap

theorem symbol_apply (v : MultiHeisenbergVOA R N φ) : symbol v = symHom R N v.val := rfl

variable [Algebra ℚ R]

@[simp] theorem symbol_vac : symbol (vac (𝕜 := R) (V := MultiHeisenbergVOA R N φ)) = 1 := by
  rw [symbol_apply, MultiHeisenbergVOA.vac_eq, MultiHeisenbergVOA.vac_val, map_one]

@[simp] theorem symbol_T (v : MultiHeisenbergVOA R N φ) : symbol (T (𝕜 := R) v) = 0 := by
  rw [symbol_apply, MultiHeisenbergVOA.T_eq, MultiHeisenbergVOA.T_val, symHom_T]

omit [Algebra ℚ R] in
@[simp] theorem symbol_J (i : Fin N) : symbol (MultiHeisenbergVOA.J (κ := φ) i) = X i := by
  rw [symbol_apply, MultiHeisenbergVOA.J_val, symHom_X, ite_eq_left rfl]

/-- Creation modes multiply the symbol. -/
theorem symbol_create (i : Fin N) (r : ℕ) (v : MultiHeisenbergVOA R N φ) :
    symbol (prod (𝕜 := R) (-1 - (r : ℤ)) (MultiHeisenbergVOA.J i) v) =
      if r = 0 then X i * symbol v else 0 := by
  rw [MultiHeisenbergVOA.prod_J, symbol_apply, MultiHeisenbergVOA.aMode_neg_val, map_mul, symHom_X,
    ite_mul, zero_mul, ← symbol_apply]

/-- The first annihilation mode differentiates the symbol. -/
theorem symbol_annih (i : Fin N) (v : MultiHeisenbergVOA R N φ) :
    symbol (prod (𝕜 := R) 1 (MultiHeisenbergVOA.J i) v) = φ • pderiv i (symbol v) := by
  have h := MultiHeisenbergVOA.aMode_pos_val (κ := φ) i 0 v
  rw [MultiHeisenbergVOA.prod_J, symbol_apply]
  have e : ((0 : ℕ) : ℤ) + 1 = 1 := by norm_num
  rw [e] at h
  rw [h, map_smul, symHom_pderiv, ← symbol_apply]
  norm_num

/-- The symbols of `a₍ₘ₎b`, `m ≤ 0`, and of `a₍₁₎b`. -/
theorem symbol_prod_aux (a : MultiHeisenbergVOA R N φ) :
    ∀ b : MultiHeisenbergVOA R N φ,
      (∀ m : ℤ, m ≤ 0 → symbol (prod (𝕜 := R) m a b) = if m = -1 then symbol a * symbol b else 0) ∧
      symbol (prod (𝕜 := R) 1 a b) = φ • ∑ i, pderiv i (symbol a) * pderiv i (symbol b) := by
  have ha : a ∈ allWords R (fun i : Fin N => MultiHeisenbergVOA.J (κ := φ) i) :=
    allWords_J φ ▸ Submodule.mem_top
  induction ha using Submodule.span_induction with
  | zero =>
    intro b
    refine ⟨fun m _ => ?_, ?_⟩
    · rw [map_zero, LinearMap.zero_apply, map_zero, zero_mul, ite_self]
    · simp
  | add x y _ _ hx hy =>
    intro b
    refine ⟨fun m hm => ?_, ?_⟩
    · rw [map_add, LinearMap.add_apply, map_add, (hx b).1 m hm, (hy b).1 m hm, map_add]
      split
      · rw [add_mul]
      · rw [add_zero]
    · rw [map_add, LinearMap.add_apply, map_add, (hx b).2, (hy b).2, ← smul_add,
        ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_add, map_add, add_mul]
  | smul c x _ hx =>
    intro b
    refine ⟨fun m hm => ?_, ?_⟩
    · rw [map_smul, LinearMap.smul_apply, map_smul, (hx b).1 m hm, map_smul, smul_ite, smul_zero,
        smul_mul_assoc]
    · rw [map_smul, LinearMap.smul_apply, map_smul, (hx b).2, smul_comm c, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, Derivation.map_smul, smul_mul_assoc]
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    induction l with
    | nil =>
      intro b
      refine ⟨fun m hm => ?_, ?_⟩
      · rw [modeWord_nil, symbol_vac, one_mul]
        by_cases h : m = -1
        · rw [ite_eq_left h, h, vac_neg_one]
        · rw [ite_eq_right h, vac_prod_ne _ _ h, map_zero]
      · rw [modeWord_nil, vac_prod_ne _ _ (by norm_num), map_zero, symbol_vac]
        simp
    | cons x l ih =>
      obtain ⟨i, r⟩ := x
      intro b
      set w := modeWord R (fun i : Fin N => MultiHeisenbergVOA.J (κ := φ) i) l
      -- the iterate formula, term by term
      have hterm : ∀ (m : ℤ), m ≤ 1 → symbol (prod (𝕜 := R) m
          (prod (𝕜 := R) (-1 - (r : ℤ)) (MultiHeisenbergVOA.J i) w) b) =
          (if r = 0 then X i * symbol (prod (𝕜 := R) m w b) else 0) +
            if r = 0 ∧ m = 1 then symbol w * (φ • pderiv i (symbol b)) else 0 := by
        intro m hm
        have hev : ∃ M : ℕ, ∀ j : ℕ, M ≤ j →
            ((-1 : R) ^ j * genChoose ((-1 - (r : ℤ) : ℤ) : R) j) •
            (prod (𝕜 := R) (-1 - (r : ℤ) - j) (MultiHeisenbergVOA.J i) (prod (𝕜 := R) (m + j) w b) -
              intSign R (-1 - (r : ℤ)) • prod (𝕜 := R) (m + (-1 - (r : ℤ)) - j) w
                (prod (𝕜 := R) j (MultiHeisenbergVOA.J i) b)) = 0 := by
          obtain ⟨M, hM⟩ := truncation (𝕜 := R) w b
          obtain ⟨M', hM'⟩ := truncation (𝕜 := R) (MultiHeisenbergVOA.J i) b
          refine ⟨max ((M : ℤ) - m).toNat M', fun j hj => ?_⟩
          rw [hM _ (by omega), hM' _ (by omega), map_zero, map_zero, smul_zero, sub_zero, smul_zero]
        rw [iterate_formula, map_finiteSum_add symbol hev]
        -- the symbols of the individual terms
        have h1 : ∀ j : ℕ, symbol (prod (𝕜 := R) (-1 - (r : ℤ) - j) (MultiHeisenbergVOA.J i)
            (prod (𝕜 := R) (m + j) w b)) =
            if r + j = 0 then X i * symbol (prod (𝕜 := R) (m + j) w b) else 0 := by
          intro j
          have e : -1 - (r : ℤ) - j = -1 - ((r + j : ℕ) : ℤ) := by push_cast; ring
          rw [e, symbol_create]
        have h2 : ∀ j : ℕ, symbol (prod (𝕜 := R) (m + (-1 - (r : ℤ)) - j) w
            (prod (𝕜 := R) j (MultiHeisenbergVOA.J i) b)) =
            if j = 1 ∧ r = 0 ∧ m = 1 then symbol w * (φ • pderiv i (symbol b)) else 0 := by
          intro j
          rw [(ih _).1 _ (by omega)]
          by_cases hj0 : j = 0
          · subst hj0
            have e : prod (𝕜 := R) ((0 : ℕ) : ℤ) (MultiHeisenbergVOA.J i) b = 0 := by
              rw [Nat.cast_zero, MultiHeisenbergVOA.prod_J, MultiHeisenbergVOA.aMode_zero,
                LinearMap.zero_apply]
            rw [e, map_zero, mul_zero, ite_self, ite_eq_right (by omega)]
          · by_cases hj1 : j = 1
            · subst hj1
              by_cases hc : r = 0 ∧ m = 1
              · rw [ite_eq_left (by omega), ite_eq_left ⟨rfl, hc⟩, Nat.cast_one, symbol_annih]
              · rw [ite_eq_right (by omega), ite_eq_right (by tauto)]
            · rw [ite_eq_right (by omega), ite_eq_right (by tauto)]
        have h3 : ∀ j : ℕ, 2 ≤ j → symbol (((-1 : R) ^ j * genChoose ((-1 - (r : ℤ) : ℤ) : R) j) •
            (prod (𝕜 := R) (-1 - (r : ℤ) - j) (MultiHeisenbergVOA.J i) (prod (𝕜 := R) (m + j) w b) -
              intSign R (-1 - (r : ℤ)) • prod (𝕜 := R) (m + (-1 - (r : ℤ)) - j) w
                (prod (𝕜 := R) j (MultiHeisenbergVOA.J i) b))) = 0 := by
          intro j hj
          rw [map_smul, map_sub, map_smul, h1, h2, ite_eq_right (by omega), ite_eq_right (by omega),
            smul_zero, sub_zero, smul_zero]
        rw [finiteSum_eq_sum_range h3, Finset.sum_range_succ, Finset.sum_range_one]
        simp only [map_smul, map_sub, h1, h2]
        by_cases hr : r = 0
        · subst hr
          have e1 : intSign R (-1 - ((0 : ℕ) : ℤ)) = -1 := by simp [intSign]
          have e2 : genChoose ((-1 - ((0 : ℕ) : ℤ) : ℤ) : R) 1 = -1 := by
            rw [genChoose_one_right]; simp
          rw [e1, e2]
          by_cases h : m = 1 <;> simp [h]
        · simp [hr]
      refine ⟨fun m hm => ?_, ?_⟩
      · have hc : ¬(r = 0 ∧ m = 1) := by omega
        rw [modeWord_cons, hterm m (by omega), ite_eq_right hc, add_zero, (ih b).1 m hm,
          symbol_create]
        by_cases hr : r = 0
        · rw [ite_eq_left hr, ite_eq_left hr, mul_ite, mul_zero, mul_assoc]
        · rw [ite_eq_right hr, ite_eq_right hr, zero_mul, ite_self]
      · rw [modeWord_cons, hterm 1 le_rfl, (ih b).2, symbol_create]
        by_cases hr : r = 0
        · rw [ite_eq_left hr, ite_eq_left ⟨hr, rfl⟩, ite_eq_left hr]
          have e : ∀ k : Fin N, pderiv k (X i * symbol w) * pderiv k (symbol b) =
              X i * (pderiv k (symbol w) * pderiv k (symbol b)) +
                if k = i then symbol w * pderiv i (symbol b) else 0 := by
            intro k
            rw [MvPolynomial.pderiv_mul]
            by_cases hk : k = i
            · subst hk
              rw [MvPolynomial.pderiv_X_self, ite_eq_left rfl]
              ring
            · rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hk), ite_eq_right hk]
              ring
          rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i), smul_add,
            mul_smul_comm, mul_smul_comm]
        · rw [ite_eq_right hr, ite_eq_right (by tauto), ite_eq_right hr, add_zero]
          simp

/-- `symbol (a₍₋₁₎b) = symbol a * symbol b`. -/
theorem symbol_mul (a b : MultiHeisenbergVOA R N φ) :
    symbol (prod (𝕜 := R) (-1) a b) = symbol a * symbol b := by
  rw [(symbol_prod_aux a b).1 (-1) (by norm_num), ite_eq_left rfl]

/-- `symbol (a₍₁₎b) = φ ∑ᵢ ∂ᵢ(symbol a) ∂ᵢ(symbol b)`. -/
theorem symbol_one (a b : MultiHeisenbergVOA R N φ) :
    symbol (prod (𝕜 := R) 1 a b) = φ • ∑ i, pderiv i (symbol a) * pderiv i (symbol b) :=
  (symbol_prod_aux a b).2

end Symbol

/-! ### Elementary symmetric polynomials -/

section Esymm

theorem symHom_rename_succ {N : ℕ} (f : MvPolynomial (Fin N × ℕ) R) :
    symHom R (N + 1) (rename (fun x : Fin N × ℕ => (x.1.succ, x.2)) f) =
      rename Fin.succ (symHom R N f) := by
  have h : (symHom R (N + 1)).comp (rename fun x : Fin N × ℕ => (x.1.succ, x.2)) =
      (rename Fin.succ).comp (symHom R N) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, r⟩
    rw [AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.rename_X, symHom_X, symHom_X]
    split
    · rw [MvPolynomial.rename_X]
    · rw [map_zero]
  exact DFunLike.congr_fun h f

theorem symbol_embedSucc {N : ℕ} {φ : R} [Algebra ℚ R] (v : MultiHeisenbergVOA R N φ) :
    symbol (MultiHeisenbergVOA.embedSucc v) = rename Fin.succ (symbol v) := by
  rw [symbol_apply, MultiHeisenbergVOA.embedSucc_apply, MultiHeisenbergVOA.renameBosons_val,
    symHom_rename_succ, ← symbol_apply]

variable [Algebra ℚ R]

theorem symbol_mul_J₀ {N : ℕ} {φ : R} (v : MultiHeisenbergVOA R (N + 1) φ) :
    symbol (prod (𝕜 := R) (-1) (MultiHeisenbergVOA.J 0) v) = X 0 * symbol v := by
  rw [symbol_mul, symbol_J]

theorem symbol_miuraU (N s : ℕ) :
    symbol (MultiHeisenbergVOA.miuraU (0 : R) N s) = esymm (Fin N) R s := by
  rw [symbol_apply, MultiHeisenbergVOA.miuraU_zero_alpha_val]
  have h : (symHom R N).comp (rename fun i : Fin N => (i, 0)) = AlgHom.id R _ := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, MvPolynomial.rename_X, symHom_X, ite_eq_left rfl, AlgHom.id_apply]
  exact DFunLike.congr_fun h _

theorem esymm_rank_zero (s : ℕ) : esymm (Fin 0) R (s + 1) = 0 := by
  rw [← symbol_miuraU, MultiHeisenbergVOA.miuraU_zero_rank, map_zero]

theorem esymm_succ_succ (N s : ℕ) :
    esymm (Fin (N + 1)) R (s + 1) =
      rename Fin.succ (esymm (Fin N) R (s + 1)) + X 0 * rename Fin.succ (esymm (Fin N) R s) := by
  rw [← symbol_miuraU, MultiHeisenbergVOA.miuraU_succ_succ, zero_smul, sub_zero, map_add,
    symbol_mul_J₀, symbol_embedSucc, symbol_embedSucc, symbol_miuraU, symbol_miuraU]

theorem esymm_eq_zero {N s : ℕ} (h : N < s) : esymm (Fin N) R s = 0 := by
  rw [← symbol_miuraU, MultiHeisenbergVOA.miuraU_eq_zero_of_lt _ _ _ h, map_zero]

omit [Algebra ℚ R] in
variable (R) in
/-- The derivation `∑ᵢ xᵢ² ∂ᵢ`. -/
def sqDeriv (N : ℕ) (f : MvPolynomial (Fin N) R) : MvPolynomial (Fin N) R :=
  ∑ i, X i ^ 2 * pderiv i f

omit [Algebra ℚ R] in
theorem sqDeriv_add {N : ℕ} (f g : MvPolynomial (Fin N) R) :
    sqDeriv R N (f + g) = sqDeriv R N f + sqDeriv R N g := by
  unfold sqDeriv
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [map_add, mul_add]

omit [Algebra ℚ R] in
theorem sqDeriv_mul {N : ℕ} (f g : MvPolynomial (Fin N) R) :
    sqDeriv R N (f * g) = sqDeriv R N f * g + f * sqDeriv R N g := by
  unfold sqDeriv
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [MvPolynomial.pderiv_mul]; ring

omit [Algebra ℚ R] in
theorem sqDeriv_X {N : ℕ} (i : Fin N) : sqDeriv R N (X i) = X i ^ 2 := by
  unfold sqDeriv
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => by
    rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hj), mul_zero], MvPolynomial.pderiv_X_self, mul_one]

omit [Algebra ℚ R] in
theorem sqDeriv_rename {N : ℕ} (f : MvPolynomial (Fin N) R) :
    sqDeriv R (N + 1) (rename Fin.succ f) = rename Fin.succ (sqDeriv R N f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    have h : ∀ (M : ℕ) (c : R), sqDeriv R M (C c) = 0 := fun M c =>
      Finset.sum_eq_zero fun i _ => by rw [MvPolynomial.pderiv_C, mul_zero]
    rw [MvPolynomial.rename_C, h, h, map_zero]
  | add f g hf hg => rw [map_add, sqDeriv_add, hf, hg, sqDeriv_add, map_add]
  | mul_X f i hf =>
    rw [map_mul, sqDeriv_mul, hf, MvPolynomial.rename_X, sqDeriv_X, sqDeriv_mul, sqDeriv_X, map_add,
      map_mul, map_mul, map_pow, MvPolynomial.rename_X]

/-- `∑ᵢ xᵢ² ∂ᵢ e_s = e₁ e_s - (s+1) e_{s+1}`. -/
theorem sqDeriv_esymm (N s : ℕ) : sqDeriv R N (esymm (Fin N) R s) =
    esymm (Fin N) R 1 * esymm (Fin N) R s - ((s : MvPolynomial (Fin N) R) + 1) *
      esymm (Fin N) R (s + 1) := by
  induction N generalizing s with
  | zero =>
    have h : ∀ f, sqDeriv R 0 f = 0 := fun f => Finset.sum_eq_zero fun i _ => i.elim0
    rw [h, esymm_rank_zero 0, esymm_rank_zero s]
    ring
  | succ N ih =>
    cases s with
    | zero =>
      rw [MvPolynomial.esymm_zero]
      have h : sqDeriv R (N + 1) 1 = 0 := Finset.sum_eq_zero fun i _ => by
        rw [MvPolynomial.pderiv_one, mul_zero]
      rw [h, Nat.cast_zero]
      ring
    | succ s =>
      have h1 := esymm_succ_succ (R := R) N 0
      rw [MvPolynomial.esymm_zero, map_one, mul_one] at h1
      rw [esymm_succ_succ N s, esymm_succ_succ N (s + 1), h1, sqDeriv_add, sqDeriv_mul, sqDeriv_X,
        sqDeriv_rename, sqDeriv_rename, ih, ih]
      simp only [map_sub, map_mul, map_add, map_one, map_natCast]
      push_cast
      ring

/-- Newton's identity for `∑ xᵢ³`. -/
theorem psum_three (N : ℕ) : psum (Fin N) R 3 = 3 * esymm (Fin N) R 3 -
    3 * (esymm (Fin N) R 1 * esymm (Fin N) R 2) + esymm (Fin N) R 1 ^ 3 := by
  induction N with
  | zero =>
    rw [esymm_rank_zero 0, esymm_rank_zero 1, esymm_rank_zero 2]
    simp [psum]
  | succ N ih =>
    have h1 := esymm_succ_succ (R := R) N 0
    rw [MvPolynomial.esymm_zero, map_one, mul_one] at h1
    have h2 : psum (Fin (N + 1)) R 3 = X 0 ^ 3 + rename Fin.succ (psum (Fin N) R 3) := by
      rw [psum, psum, Fin.sum_univ_succ, map_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [map_pow, MvPolynomial.rename_X]
    rw [h2, ih, esymm_succ_succ N 1, esymm_succ_succ N 2, h1]
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
    ring

omit [Algebra ℚ R] in
theorem pderiv_psum_three {N : ℕ} (i : Fin N) :
    pderiv i (psum (Fin N) R 3) = 3 * X i ^ 2 := by
  rw [psum, map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => by
    rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne hj, mul_zero]]
  rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self]
  norm_num

end Esymm

/-! ### Symbols of the Miura fields -/

section Miura

variable [Algebra ℚ R] {p q φ : R}

/-- The symbol of `u_{s+1}` is `p^s e_{s+1}`. -/
theorem symbol_miura (hp : p * φ = -1) (N s : ℕ) :
    symbol (miura p q φ N (s + 1)) = p ^ s • esymm (Fin N) R (s + 1) := by
  induction N generalizing s with
  | zero => rw [miura_rank_zero, map_zero, esymm_rank_zero, smul_zero]
  | succ N ih =>
    rw [miura_succ_succ, map_sub, map_add, map_smul, map_smul, symbol_T, smul_zero, sub_zero,
      symbol_mul_J₀, symbol_embedSucc, symbol_embedSucc, ih, esymm_succ_succ, smul_add, map_smul]
    congr 1
    cases s with
    | zero =>
      rw [miura_zero, map_neg, map_smul, symbol_vac, MvPolynomial.esymm_zero, map_neg, map_smul,
        map_one, mul_neg, mul_smul_comm, smul_neg, smul_smul, hp, pow_zero, one_smul, neg_one_smul,
        neg_neg]
    | succ s => rw [ih, map_smul, mul_smul_comm, smul_smul, pow_succ, mul_comm p]

end Miura

namespace W1Inf

variable [Algebra ℚ R] (ε₁ ε₂ : Rˣ) (N : ℕ)

theorem symbol_toFock_gen (s : ℕ) :
    symbol (toFock ε₁ ε₂ N (gen (ε₁ : R) ε₂ _ s)) =
      (ε₁ * ε₂ : R) ^ s • esymm (Fin N) R (s + 1) := by
  rw [toFock_gen, symbol_miura (mul_level₃ ε₁ ε₂)]

/-- The symbol of the spin-three field is `(p²/3) ∑ xᵢ³`. -/
theorem symbol_spin3 : symbol (toFock ε₁ ε₂ N (spin3 (ε₁ : R) ε₂ _)) =
    ((ε₁ * ε₂ : R) ^ 2 * third R) • psum (Fin N) R 3 := by
  unfold spin3
  simp only [map_sub, map_add, map_smul, VertexAlgHom.map_prod, VertexAlgHom.map_T, symbol_mul,
    symbol_T, mul_zero, smul_zero, sub_zero, symbol_toFock_gen, psum_three]
  have h3 := three_mul_third (R := R)
  have h3' : (3 : MvPolynomial (Fin N) R) * C (third R) = 1 := by
    rw [← map_ofNat C 3, ← map_mul, h3, map_one]
  simp only [MvPolynomial.smul_eq_C_mul, map_mul, map_pow]
  linear_combination (-(C (ε₁ : R) * C (ε₂ : R)) ^ 2 * (esymm (Fin N) R 3 -
    esymm (Fin N) R 1 * esymm (Fin N) R 2)) * h3'

/-- The symbol of `V₍₁₎u_{s+1}`. -/
theorem symbol_spin3_gen (s : ℕ) :
    symbol (toFock ε₁ ε₂ N (prod (𝕜 := R) 1 (spin3 (ε₁ : R) ε₂ _) (gen (ε₁ : R) ε₂ _ s))) =
      (ε₁ * ε₂ : R) ^ (s + 1) • (((s : MvPolynomial (Fin N) R) + 2) * esymm (Fin N) R (s + 2) -
        esymm (Fin N) R 1 * esymm (Fin N) R (s + 1)) := by
  rw [VertexAlgHom.map_prod, symbol_one, symbol_spin3, symbol_toFock_gen]
  have h3 := three_mul_third (R := R)
  have h3' : (3 : MvPolynomial (Fin N) R) * C (third R) = 1 := by
    rw [← map_ofNat C 3, ← map_mul, h3, map_one]
  have hp : C (ε₁ : R) * C (ε₂ : R) * C (level₃ ε₁ ε₂) = (-1 : MvPolynomial (Fin N) R) := by
    rw [← map_mul, ← map_mul, mul_level₃, map_neg, map_one]
  have h1 : ∀ i : Fin N, pderiv i (((ε₁ * ε₂ : R) ^ 2 * third R) • psum (Fin N) R 3) *
      pderiv i ((ε₁ * ε₂ : R) ^ s • esymm (Fin N) R (s + 1)) =
      C ((ε₁ * ε₂ : R) ^ (s + 2)) * (X i ^ 2 * pderiv i (esymm (Fin N) R (s + 1))) := by
    intro i
    rw [Derivation.map_smul, Derivation.map_smul, pderiv_psum_three]
    simp only [MvPolynomial.smul_eq_C_mul, map_mul, map_pow]
    linear_combination ((C (ε₁ : R) * C (ε₂ : R)) ^ (s + 2) * X i ^ 2 *
      pderiv i (esymm (Fin N) R (s + 1))) * h3'
  rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.mul_sum]
  have h2 := sqDeriv_esymm (R := R) N (s + 1)
  unfold sqDeriv at h2
  rw [h2]
  simp only [MvPolynomial.smul_eq_C_mul, map_mul, map_pow]
  push_cast
  linear_combination ((C (ε₁ : R) * C (ε₂ : R)) ^ (s + 1) * (esymm (Fin N) R 1 *
    esymm (Fin N) R (s + 1) - ((s : MvPolynomial (Fin N) R) + 1 + 1) * esymm (Fin N) R (s + 2))) * hp

end W1Inf

end W1Infinity
