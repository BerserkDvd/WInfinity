module

public import W1Infinity.Correlators.AddBoson
public import W1Infinity.MiuraVacuum

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Miura correlators as iterated Laurent series
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact
open Ser

universe u

/-! ### Free bosons -/

section Fock

variable {R : Type u} [CommRing R] [Algebra ℚ R] {φ : R}

theorem counit_embedSucc {N : ℕ} (v : MultiHeisenbergVOA R N φ) :
    MultiHeisenbergVOA.counit (MultiHeisenbergVOA.embedSucc v) = MultiHeisenbergVOA.counit v := by
  rw [MultiHeisenbergVOA.counit_apply, MultiHeisenbergVOA.counit_apply,
    MultiHeisenbergVOA.embedSucc_apply, MultiHeisenbergVOA.renameBosons_val, MvPolynomial.aeval_rename]
  rfl

variable {p q : R} (hp : p * φ = -1)
include hp

/-- The recursion of the Miura transformation for `p φ = -1`, for all `s` including `s = 0`. -/
theorem fockU_succ (N s : ℕ) : fockU p q φ (N + 1) s =
    prod (𝕜 := R) (-1) (p • MultiHeisenbergVOA.J 0)
      (shiftSeq (fun s => MultiHeisenbergVOA.embedSucc (fockU p q φ N s)) s) +
    (MultiHeisenbergVOA.embedSucc (fockU p q φ N s) -
      q • T (𝕜 := R) (shiftSeq (fun s => MultiHeisenbergVOA.embedSucc (fockU p q φ N s)) s)) := by
  cases s with
  | zero =>
    have h0 : shiftSeq (fun s => MultiHeisenbergVOA.embedSucc (fockU p q φ N s)) 0 = 0 := rfl
    rw [h0, map_zero, map_zero, smul_zero, sub_zero, zero_add, fockU_zero hp, fockU_zero hp,
      VertexAlgHom.map_vac]
  | succ s =>
    have h0 : shiftSeq (fun s => MultiHeisenbergVOA.embedSucc (fockU p q φ N s)) (s + 1) =
      MultiHeisenbergVOA.embedSucc (fockU p q φ N s) := rfl
    rw [h0, fockU_succ_succ, map_smul, LinearMap.smul_apply]
    module

/-- **Correlators of the Miura fields of `N` bosons** for `p φ = -1`: the `N`-th power of the operator of one boson. -/
theorem corFam_fockU (hu : IsUnit p) (N : ℕ) {n : ℕ} :
    corFam MultiHeisenbergVOA.counit (fun _ : Fin n => fockU p q φ N) =
      wickIter D invSq (const R n p) (const R n q) N := by
  induction N with
  | zero =>
    funext s
    change cor _ _ _ = if s = 0 then 1 else 0
    by_cases hs : s = 0
    · subst hs
      have e : (fun i : Fin n => fockU p q φ 0 ((0 : Fin n → ℕ) i)) = fun _ => vac (𝕜 := R) :=
        funext fun i => fockU_zero hp 0
      rw [e, cor_vac, MultiHeisenbergVOA.vac_eq, MultiHeisenbergVOA.counit_vac, map_one,
        ite_eq_left rfl]
    · obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
        by_contra h; push Not at h; exact hs (funext h)
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi
      rw [ite_eq_right hs]
      refine cor_eq_zero _ _ i ?_ _
      change fockU p q φ 0 (s i) = 0
      rw [hk]
      exact fockU_rank_zero k
  | succ N ih =>
    funext s
    let a : MultiHeisenbergVOA R (N + 1) φ := p • MultiHeisenbergVOA.J 0
    have hb := boson_current φ (0 : Fin (N + 1))
    have ha : IsCurrent (R := R) a ((-hu.unit : Rˣ) : R) := by
      have e : ((-hu.unit : Rˣ) : R) = -p := by rw [Units.val_neg, IsUnit.unit_spec]
      refine ⟨?_, ?_, fun k hk => ?_⟩
      · rw [map_smul, map_smul, LinearMap.smul_apply, hb.zero, smul_zero, smul_zero]
      · rw [map_smul, map_smul, LinearMap.smul_apply, hb.one, smul_smul, smul_smul, e]
        congr 1
        linear_combination p * hp
      · rw [map_smul, map_smul, LinearMap.smul_apply, hb.ge_two k hk, smul_zero, smul_zero]
    have hε : ∀ (r : ℕ) (v : MultiHeisenbergVOA R (N + 1) φ),
        MultiHeisenbergVOA.counit (prod (𝕜 := R) (-1 - (r : ℤ)) a v) = 0 := fun r v => by
      rw [map_smul, LinearMap.smul_apply, map_smul, MultiHeisenbergVOA.prod_J,
        MultiHeisenbergVOA.counit_apply, MultiHeisenbergVOA.aMode_neg_val, map_mul,
        MvPolynomial.aeval_X, Pi.zero_apply, zero_mul, smul_zero]
    have hU : ∀ s, MultiHeisenbergVOA.embedSucc (fockU p q φ N s) ∈ (commutantOf R a).carrier :=
      fun s k => by rw [map_smul, LinearMap.smul_apply, boson_embedSucc, smul_zero]
    have key := cor_addBoson ha hε hU (p := p) (by rw [Units.val_neg, IsUnit.unit_spec]) q s
    have e1 : corFam MultiHeisenbergVOA.counit (fun _ : Fin n => fockU p q φ (N + 1)) s =
        corFam MultiHeisenbergVOA.counit (fun (_ : Fin n) s => prod (𝕜 := R) (-1) a
          (shiftSeq (fun s => MultiHeisenbergVOA.embedSucc (fockU p q φ N s)) s) +
          (MultiHeisenbergVOA.embedSucc (fockU p q φ N s) - q • T (𝕜 := R)
            (shiftSeq (fun s => MultiHeisenbergVOA.embedSucc (fockU p q φ N s)) s))) s :=
      congrArg (fun b => cor MultiHeisenbergVOA.counit b (vac (𝕜 := R)))
        (funext fun i => fockU_succ hp N (s i))
    have e2 : corFam MultiHeisenbergVOA.counit
        (fun (_ : Fin n) s => MultiHeisenbergVOA.embedSucc (fockU p q φ N s)) =
        corFam MultiHeisenbergVOA.counit (fun _ : Fin n => fockU p q φ N) := by
      funext s
      have h1 := cor_hom (MultiHeisenbergVOA.embedSucc (𝕜 := R) (L := N) (κ := φ))
        (ε := MultiHeisenbergVOA.counit) (ε' := MultiHeisenbergVOA.counit) counit_embedSucc
        (fun i : Fin n => fockU p q φ N (s i)) (vac (𝕜 := R))
      rw [VertexAlgHom.map_vac] at h1
      exact h1
    rw [e1, key, e2, ih]
    rfl

end Fock

/-! ### The universal algebra -/

namespace W1Inf

section Correlators

variable {R : Type u} [CommRing R] [Algebra ℚ R]

/-- The correlators at `ψ = N κ₃`, `κ₃ = -1/(ε₁ε₂)`. -/
theorem corFam_tgen_nat (ε₁ ε₂ : Rˣ) (N : ℕ) {n : ℕ} :
    corFam (vacCoeff R (ε₁ : R) ε₂ (N * level₃ ε₁ ε₂)) (fun _ : Fin n => tgen (ε₁ : R) ε₂ _) =
      wickIter D invSq (const R n (ε₁ * ε₂)) (const R n (eps₃ (ε₁ : R) ε₂)) N := by
  rw [← corFam_fockU (mul_level₃ ε₁ ε₂) (ε₁.isUnit.mul ε₂.isUnit) N]
  funext s
  have h := cor_hom (toFock ε₁ ε₂ N) (ε := vacCoeff R (ε₁ : R) ε₂ (N * level₃ ε₁ ε₂))
    (ε' := MultiHeisenbergVOA.counit) (counit_toFock ε₁ ε₂ N)
    (fun i : Fin n => tgen (ε₁ : R) ε₂ _ (s i)) (vac (𝕜 := R))
  rw [VertexAlgHom.map_vac] at h
  refine h.symm.trans ?_
  exact congrArg (fun b => cor MultiHeisenbergVOA.counit b (vac (𝕜 := R)))
    (funext fun i => toFock_tgen ε₁ ε₂ N (s i))

/-- Base change of the correlators. -/
theorem map_corFam_tgen {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) {ε₁ ε₂ ψ : R}
    {ε₁' ε₂' ψ' : S} (h₁ : f ε₁ = ε₁') (h₂ : f ε₂ = ε₂') (h₃ : f ψ = ψ') {n : ℕ} (s : Fin n → ℕ) :
    Ser.map f n (corFam (vacCoeff R ε₁ ε₂ ψ) (fun _ => tgen ε₁ ε₂ ψ) s) =
      corFam (vacCoeff S ε₁' ε₂' ψ') (fun _ => tgen ε₁' ε₂' ψ') s := by
  have h := map_isVertexHom f h₁ h₂ h₃
  refine (map_cor h (ε := vacCoeff R ε₁ ε₂ ψ) (ε' := vacCoeff S ε₁' ε₂' ψ') (fun _ => rfl)
    (fun i => tgen ε₁ ε₂ ψ (s i)) (vac (𝕜 := R))).trans ?_
  rw [h.map_vac]
  exact congrArg (fun b => cor (vacCoeff S ε₁' ε₂' ψ') b (vac (𝕜 := S)))
    (funext fun i => map_tgen f h₁ h₂ h₃ (s i))

/-- The coefficients of the power `D^λ`, `λ = -ε₁ε₂ψ`, as series. -/
def serPow (ε₁ ε₂ ψ : R) {n : ℕ} (s : Fin n → ℕ) : Ser R n :=
  wickPow (const R n) D invSq (const R n (ε₁ * ε₂)) (const R n (eps₃ ε₁ ε₂)) (lamOf ε₁ ε₂ ψ) s

theorem map_serPow {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) {ε₁ ε₂ ψ : R}
    {ε₁' ε₂' ψ' : S} (h₁ : f ε₁ = ε₁') (h₂ : f ε₂ = ε₂') (h₃ : f ψ = ψ') {n : ℕ} (s : Fin n → ℕ) :
    Ser.map f n (serPow ε₁ ε₂ ψ s) = serPow ε₁' ε₂' ψ' s := by
  subst h₁ h₂ h₃
  unfold serPow
  rw [map_wickPow (Ser.map f n) (der' := D) (fun i a => map_D f i a) f (const R n) (const S n)
    (fun r => Ser.map_const f n r), Ser.map_const, Ser.map_const, map_mul, map_eps₃, map_lamOf]
  have e : (fun i j : Fin n => Ser.map f n (invSq i j)) = invSq :=
    funext fun i => funext fun j => map_invSq f i j
  rw [e]

/-- The formula over `ℚ[ε₁, ε₂, ψ]`. Both sides are polynomials in the parameters, and they agree in `N` free
bosons for all `N`. -/
theorem corFam_tgen_univ {n : ℕ} (s : Fin n → ℕ) :
    corFam (vacCoeff Par Par.e₁ Par.e₂ Par.ψ) (fun _ => tgen Par.e₁ Par.e₂ Par.ψ) s =
      serPow Par.e₁ Par.e₂ Par.ψ s := by
  refine ext_coeff fun e => sub_eq_zero.mp (par_eq_zero 0 fun a b N _ => ?_)
  let f := paramHom (a : ℚ) b (N * level₃ a b)
  have h1 := map_corFam_tgen f (paramHom_e₁ _ _ _) (paramHom_e₂ _ _ _) (paramHom_ψ _ _ _) s
  have h2 := map_serPow f (paramHom_e₁ _ _ _) (paramHom_e₂ _ _ _) (paramHom_ψ _ _ _) s
  rw [map_sub, sub_eq_zero]
  refine (coeff_map f _ e).symm.trans ((congrArg (fun g => Ser.coeff g e) ?_).trans (coeff_map f _ e))
  rw [h1, h2, corFam_tgen_nat]
  unfold serPow
  rw [lamOf_level₃, wickPow_natCast]

/-- **The correlators of `W_{1+∞}` as series**, over any `ℚ`-algebra and for all parameters. -/
theorem corFam_tgen (ε₁ ε₂ ψ : R) {n : ℕ} (s : Fin n → ℕ) :
    corFam (vacCoeff R ε₁ ε₂ ψ) (fun _ => tgen ε₁ ε₂ ψ) s = serPow ε₁ ε₂ ψ s := by
  let f := paramHom ε₁ ε₂ ψ
  have h1 := map_corFam_tgen f (paramHom_e₁ _ _ _) (paramHom_e₂ _ _ _) (paramHom_ψ _ _ _) s
  have h2 := map_serPow f (paramHom_e₁ _ _ _) (paramHom_e₂ _ _ _) (paramHom_ψ _ _ _) s
  rw [← h1, ← h2, corFam_tgen_univ]

end Correlators

end W1Inf

end W1Infinity
