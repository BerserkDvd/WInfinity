module

public import W1Infinity.Correlators.AddBoson
public import W1Infinity.MiuraVacuum

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Miura correlators as iterated Laurent series

Let `tgen s`, `s ≥ 0`, be the coefficients of the Miura operator `∑ₛ tgen s (-ε₃∂)^{λ-s}` of `W_{1+∞}`, where
`ε₃ = -ε₁ - ε₂` and `λ = -ε₁ε₂ψ` (`W1Infinity.MiuraFields`). This file computes their vacuum correlators, as iterated
Laurent series in the region `|x₀| < |x₁| < ⋯`. The correlator `⟨0| tgen s_{n-1}(x_{n-1}) ⋯ tgen s₀(x₀) |0⟩` is the
coefficient of `∏ᵢ (-ε₃∂ᵢ)^{λ-sᵢ}` in the power `D^λ` of the operator

`D = ∑ ∏_{(i,j)} (-ε₁ε₂)/(xᵢ-xⱼ)² ∏ₖ (-ε₃∂ₖ)`.

The sum is over the sets of disjoint pairs `(i,j)` of points, and `k` runs over the points that belong to no pair. The
coefficient of the power is `serPow ε₁ ε₂ ψ s`. It is a polynomial in `λ`, and `λ` need not be a natural number
(`W1Infinity.Correlators.Family`).

* `corFam_fockU`: the correlators of the Miura fields of `N` free bosons of level `-1/(ε₁ε₂)` are the coefficients of
  `D^N`. The statement has an arbitrary unit `p` in the place of `ε₁ε₂` and an arbitrary `q` in the place of `ε₃`. The
  proof is an induction on `N`: by `cor_addBoson` (`W1Infinity.Correlators.AddBoson`) one more boson multiplies the
  operator by `D`.
* `corFam_tgen_nat`: so the formula holds if `ε₁` and `ε₂` are units and `ψ = -N/(ε₁ε₂)`, that is `λ = N`.
* `corFam_tgen`: the formula holds over every commutative `ℚ`-algebra and for all parameters `ε₁, ε₂, ψ`.

For the last statement it is enough to treat the variables `ε₁, ε₂, ψ` over `ℚ` (`corFam_tgen_univ`). Then each
coefficient of both sides is a polynomial in the parameters, and by the second statement the two polynomials agree at
all points `(a, b, -N/(ab))` with nonzero rational numbers `a`, `b` and natural numbers `N`. So they are equal.

That these series are expansions of rational functions is proved in `W1Infinity.Correlators.Miura`, where the formula is
also compared with the literature.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools W1Infinity.Fock VertexSuperAlgebra
open Ser

universe u

/-! ### Free bosons -/

section Fock

variable {R : Type u} [CommRing R] [Algebra ℚ R] {φ : R}

theorem counit_embedSucc {N : ℕ} (v : FreeBosons R N φ) :
    FreeBosons.counit (FreeBosons.embedSucc v) = FreeBosons.counit v := by
  rw [FreeBosons.counit_apply, FreeBosons.counit_apply,
    FreeBosons.embedSucc_apply, FreeBosons.renameBosons_val, MvPolynomial.aeval_rename]
  rfl

variable {p q : R} (hp : p * φ = -1)
include hp

/-- The recursion of the Miura transformation for `p φ = -1`, for all `s` including `s = 0`. -/
theorem fockU_succ (N s : ℕ) : fockU p q φ (N + 1) s =
    prod (𝕜 := R) (-1) (p • FreeBosons.J 0)
      (prependZero (fun s => FreeBosons.embedSucc (fockU p q φ N s)) s) +
    (FreeBosons.embedSucc (fockU p q φ N s) -
      q • T (𝕜 := R) (prependZero (fun s => FreeBosons.embedSucc (fockU p q φ N s)) s)) := by
  cases s with
  | zero =>
    have h0 : prependZero (fun s => FreeBosons.embedSucc (fockU p q φ N s)) 0 = 0 := rfl
    rw [h0, map_zero, map_zero, smul_zero, sub_zero, zero_add, fockU_zero hp, fockU_zero hp,
      VertexAlgHom.map_vac]
  | succ s =>
    have h0 : prependZero (fun s => FreeBosons.embedSucc (fockU p q φ N s)) (s + 1) =
      FreeBosons.embedSucc (fockU p q φ N s) := rfl
    rw [h0, fockU_succ_succ, map_smul, LinearMap.smul_apply]
    module

/-- **Correlators of the Miura fields of `N` bosons** for `p φ = -1`: the `N`-th power of the operator of one boson. -/
theorem corFam_fockU (hu : IsUnit p) (N : ℕ) {n : ℕ} :
    corFam FreeBosons.counit (fun _ : Fin n => fockU p q φ N) =
      wickIter D invSq (const R n p) (const R n q) N := by
  induction N with
  | zero =>
    funext s
    change cor _ _ _ = if s = 0 then 1 else 0
    by_cases hs : s = 0
    · subst hs
      have e : (fun i : Fin n => fockU p q φ 0 ((0 : Fin n → ℕ) i)) = fun _ => vac (𝕜 := R) :=
        funext fun i => fockU_zero hp 0
      rw [e, cor_vac, FreeBosons.vac_eq, FreeBosons.counit_vac, map_one,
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
    let a : FreeBosons R (N + 1) φ := p • FreeBosons.J 0
    have hb := boson_current φ (0 : Fin (N + 1))
    have ha : IsCurrent (R := R) a ((-hu.unit : Rˣ) : R) := by
      have e : ((-hu.unit : Rˣ) : R) = -p := by rw [Units.val_neg, IsUnit.unit_spec]
      refine ⟨?_, ?_, fun k hk => ?_⟩
      · rw [map_smul, map_smul, LinearMap.smul_apply, hb.zero, smul_zero, smul_zero]
      · rw [map_smul, map_smul, LinearMap.smul_apply, hb.one, smul_smul, smul_smul, e]
        congr 1
        linear_combination p * hp
      · rw [map_smul, map_smul, LinearMap.smul_apply, hb.ge_two k hk, smul_zero, smul_zero]
    have hε : ∀ (r : ℕ) (v : FreeBosons R (N + 1) φ),
        FreeBosons.counit (prod (𝕜 := R) (-1 - (r : ℤ)) a v) = 0 := fun r v => by
      rw [map_smul, LinearMap.smul_apply, map_smul, counit_create, smul_zero]
    have hU : ∀ s, FreeBosons.embedSucc (fockU p q φ N s) ∈ (commutantOf R a).carrier :=
      fun s k => by rw [map_smul, LinearMap.smul_apply, boson_embedSucc, smul_zero]
    have key := cor_addBoson ha hε hU (p := p) (by rw [Units.val_neg, IsUnit.unit_spec]) q s
    have e1 : corFam FreeBosons.counit (fun _ : Fin n => fockU p q φ (N + 1)) s =
        corFam FreeBosons.counit (fun (_ : Fin n) s => prod (𝕜 := R) (-1) a
          (prependZero (fun s => FreeBosons.embedSucc (fockU p q φ N s)) s) +
          (FreeBosons.embedSucc (fockU p q φ N s) - q • T (𝕜 := R)
            (prependZero (fun s => FreeBosons.embedSucc (fockU p q φ N s)) s))) s :=
      congrArg (fun b => cor FreeBosons.counit b (vac (𝕜 := R)))
        (funext fun i => fockU_succ hp N (s i))
    have e2 : corFam FreeBosons.counit
        (fun (_ : Fin n) s => FreeBosons.embedSucc (fockU p q φ N s)) =
        corFam FreeBosons.counit (fun _ : Fin n => fockU p q φ N) := by
      funext s
      have h1 := cor_hom (FreeBosons.embedSucc (𝕜 := R) (L := N) (κ := φ))
        (ε := FreeBosons.counit) (ε' := FreeBosons.counit) counit_embedSucc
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
    (ε' := FreeBosons.counit) (counit_toFock ε₁ ε₂ N)
    (fun i : Fin n => tgen (ε₁ : R) ε₂ _ (s i)) (vac (𝕜 := R))
  rw [VertexAlgHom.map_vac] at h
  refine h.symm.trans ?_
  exact congrArg (fun b => cor FreeBosons.counit b (vac (𝕜 := R)))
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
