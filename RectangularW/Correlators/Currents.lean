module

public import RectangularW.Correlators.Cycles
public import RectangularW.Miura.Vacuum
public import VertexAlgebraTools.Series.RationalExpansions
public import VertexAlgebraTools.Correlators.Definition

import VertexAlgebraTools.Basic.LowPoles
import VertexAlgebraTools.Correlators.WardIdentities
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Wick's theorem for the currents of `𝔤𝔩(I)`

Let `X^{ab}`, `a, b ∈ I`, be fields of a vertex algebra with the operator products

`X^{ab}(x) X^{cd}(y) ~ (κ δ_{ad} δ_{cb} + τ δ_{ab} δ_{cd})/(x - y)² + η (δ_{cb} X^{ad}(y) - δ_{ad} X^{cb}(y))/(x - y)`

(`GlCurrents κ η τ X`). For `η = 1` they are the currents of the affine Lie algebra of `𝔤𝔩(I)` with the invariant form
`κ tr(xy) + τ tr(x) tr(y)`. The parameter `η` rescales the currents. Let `ε` be a functional with `ε(|0⟩) = 1`
that vanishes on the image of the creation modes of all `X^{ab}`.

* `cor_currents`: **Wick's theorem for currents**, a formula of Frenkel and Zhu, Duke Math. J. 66 (1992), 123; see also
  Dolan and Goddard, arXiv:0710.3743, §2.2. The correlator of `n` currents is the sum over all permutations `σ` of the
  points without fixed points,

  `⟨X^{a_{n-1}b_{n-1}}(x_{n-1}) ⋯ X^{a₀b₀}(x₀)⟩ = ∑_σ ∏_{cycles c of σ} w(c)`.

  A transposition has the weight `w(i j) = (κ δ(aᵢ, bⱼ) δ(aⱼ, bᵢ) + τ δ(aᵢ, bᵢ) δ(aⱼ, bⱼ))/(xᵢ - xⱼ)²`, and a cycle `c`
  of length `ℓ ≥ 3` has the weight `w(c) = -κ η^(ℓ-2) ∏_{i ∈ c} δ(aᵢ, b_{c(i)})/(x_{c(i)} - xᵢ)`. The right side is a
  rational function, and the left side is its expansion in the region `|x₀| < |x₁| < ⋯`.
* `cor_insertCurrents`: the same for currents at the points of a set `S`, in the presence of other fields. Let the
  fields `z₀, …, z_{n-1}` commute with the currents. The correlator of the normally ordered products
  `(X^{aᵢbᵢ} zᵢ)(xᵢ)`, `i ∈ S`, and of the fields `zᵢ(xᵢ)`, `i ∉ S`, is the product of the correlator of the `zᵢ(xᵢ)`
  and of the sum over all permutations that move exactly the points of `S` (`currentCor`).
* For the copies of the affine vertex algebra of `𝔤𝔩(I)` the vacuum expectation value `copiesVacExp α` is the only
  functional with the properties of `ε`. The correlators of the currents of one copy are
  `cor_cur`.

*Proof.* Induction on the number of currents. The Ward identity `cor_ward` removes one of the currents. This gives the
terms of the expansion `cycleSum_expand` of the sum over the permutations along the point of this current.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra LinearOPE
open Ser

/-! ### The operator products -/

section OPE

variable {R V I : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V] [DecidableEq I]

/-- **The operator products of the currents of `𝔤𝔩(I)`**, rescaled by `η`: the fields `X^{ab}` have the simple poles
`η (δ_{cb} X^{ad} - δ_{ad} X^{cb})` and the double poles `κ δ_{ad} δ_{cb} + τ δ_{ab} δ_{cd}`. -/
structure GlCurrents (κ η τ : R) (X : I → I → V) : Prop where
  /-- The simple poles. -/
  zero : ∀ a b c d, prod (𝕜 := R) 0 (X a b) (X c d) = η • (dl R c b • X a d - dl R a d • X c b)
  /-- The double poles. -/
  one : ∀ a b c d, prod (𝕜 := R) 1 (X a b) (X c d) =
    (κ * (dl R a d * dl R c b) + τ * (dl R a b * dl R c d)) • vac (𝕜 := R)
  /-- There are no poles of higher order. -/
  ge_two : ∀ a b c d (n : ℕ), 2 ≤ n → prod (𝕜 := R) (n : ℤ) (X a b) (X c d) = 0

namespace GlCurrents

variable {κ η τ : R} {X : I → I → V} (h : GlCurrents κ η τ X) {z : V}
  (hz : ∀ (a b : I) (k : ℕ), prod (𝕜 := R) (k : ℤ) (X a b) z = 0)
include h hz

/-- The simple pole of a current with a normally ordered product `(X^{cd} z)`, if `z` commutes with the currents. -/
theorem zero_normal (a b c d : I) : prod (𝕜 := R) 0 (X a b) (prod (𝕜 := R) (-1) (X c d) z) =
    (η * dl R c b) • prod (𝕜 := R) (-1) (X a d) z - (η * dl R a d) • prod (𝕜 := R) (-1) (X c b) z := by
  have h0 : prod (𝕜 := R) 0 (X a b) z = 0 := hz a b 0
  rw [comm_double_pole (h.ge_two a b c d), h0, map_zero, zero_add, zero_add, Int.cast_zero, zero_smul, add_zero, h.zero]
  simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_sub, smul_smul]

/-- The double pole of a current with a normally ordered product `(X^{cd} z)`, if `z` commutes with the currents. -/
theorem one_normal (a b c d : I) : prod (𝕜 := R) 1 (X a b) (prod (𝕜 := R) (-1) (X c d) z) =
    (κ * (dl R a d * dl R c b) + τ * (dl R a b * dl R c d)) • z := by
  have h0 : ∀ a b, prod (𝕜 := R) 0 (X a b) z = 0 := fun a b => hz a b 0
  have h1 : prod (𝕜 := R) 1 (X a b) z = 0 := hz a b 1
  rw [comm_double_pole (h.ge_two a b c d), h1, map_zero, zero_add, h.zero, h.one, add_neg_cancel, zero_sub]
  simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, h0, vac_neg_one, smul_zero, sub_zero,
    zero_add, Int.cast_one, one_smul]

/-- A current and a normally ordered product `(X^{cd} z)` have no poles of higher order, if `z` commutes with the
currents. -/
theorem ge_two_normal (a b c d : I) {k : ℕ} (hk : 2 ≤ k) :
    prod (𝕜 := R) (k : ℤ) (X a b) (prod (𝕜 := R) (-1) (X c d) z) = 0 := by
  have h1 : ∀ a b, prod (𝕜 := R) ((k : ℤ) + -1) (X a b) z = 0 := fun a b => by
    rw [show (k : ℤ) + -1 = ((k - 1 : ℕ) : ℤ) by omega, hz]
  rw [comm_double_pole (h.ge_two a b c d), hz, map_zero, zero_add, h.zero, h.one]
  simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, h1, vac_prod_ne _ _
    (show (k : ℤ) + -1 - 1 ≠ -1 by omega), smul_zero, sub_zero, add_zero]

end GlCurrents

end OPE

/-! ### Wick's theorem -/

section Wick

variable {R V I : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V] [DecidableEq I]
  {κ η τ : R} {X : I → I → V} {n : ℕ}

variable (R X) in
/-- The normally ordered products `(X^{aᵢbᵢ} zᵢ)` at the points of `S`, and the fields `zᵢ` at the other points. -/
def insertCurrents (S : Finset (Fin n)) (a b : Fin n → I) (z : Fin n → V) (i : Fin n) : V :=
  if i ∈ S then prod (𝕜 := R) (-1) (X (a i) (b i)) (z i) else z i

omit [Algebra ℚ R] in
/-- The sum over all permutations that move exactly the points of `S`, for the propagators `q(i, j) = 1/(xⱼ - xᵢ)`. -/
def currentCor (κ η τ : R) (S : Finset (Fin n)) (a b : Fin n → I) : Ser R n :=
  cycleSum (const R n κ) (const R n η) (const R n τ) (propagator R) a b S

variable (h : GlCurrents κ η τ X) {ε : V →ₗ[R] R}
  (hε : ∀ (a b : I) (r : ℕ) (v : V), ε (prod (𝕜 := R) (-1 - (r : ℤ)) (X a b) v) = 0)
include h hε

/-- **Wick's theorem in the presence of other fields.** Let `ε` vanish on the image of the creation modes of the
currents, and let the fields `zᵢ` and the vector `v` commute with the currents. The correlator of `(X^{aᵢbᵢ} zᵢ)(xᵢ)`,
`i ∈ S`, and `zᵢ(xᵢ)`, `i ∉ S`, is the product of the sum over all permutations that move exactly the points of `S` and
of the correlator of the fields `zᵢ(xᵢ)`. -/
theorem cor_insertCurrents {z : Fin n → V} (hz : ∀ i a b (k : ℕ), prod (𝕜 := R) (k : ℤ) (X a b) (z i) = 0) {v : V}
    (hv : ∀ a b (k : ℕ), prod (𝕜 := R) (k : ℤ) (X a b) v = 0) (S : Finset (Fin n)) (a b : Fin n → I) :
    cor ε (insertCurrents R X S a b z) v = currentCor κ η τ S a b * cor ε z v := by
  induction S using Finset.strongInduction generalizing a b with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · rw [currentCor, cycleSum_empty, one_mul]
      exact congrArg (fun y => cor ε y v) (funext fun i => ite_eq_right (Finset.notMem_empty i))
    -- a point with a current
    obtain ⟨o, ho⟩ := hS
    have hF : ∀ {S : Finset (Fin n)} {a b : Fin n → I} {i : Fin n}, i ∈ S →
        insertCurrents R X S a b z i = prod (𝕜 := R) (-1) (X (a i) (b i)) (z i) := fun hi => ite_eq_left hi
    have hF' : ∀ {S : Finset (Fin n)} {a b : Fin n → I} {i : Fin n}, i ∉ S → insertCurrents R X S a b z i = z i :=
      fun hi => ite_eq_right hi
    -- the fields after the contraction of the current at `o` with the field at `j`
    let F : Fin n → V → Fin n → V := fun j => Function.update (Function.update (insertCurrents R X S a b z) o (z o)) j
    have h1 : cor ε (insertCurrents R X S a b z) v = ∑ j ∈ S.erase o,
        (dInv o j * cor ε (F j (prod (𝕜 := R) 0 (X (a o) (b o)) (insertCurrents R X S a b z j))) v +
          dInv o j ^ 2 * cor ε (F j (prod (𝕜 := R) 1 (X (a o) (b o)) (insertCurrents R X S a b z j))) v) := by
      rw [cor_ward (hε (a o) (b o)) (hF ho) (fun i _ k hk => ?_) (hv _ _)]
      · refine (Finset.sum_subset (Finset.subset_univ (S.erase o)) fun j _ hj => ?_).symm
        by_cases hjo : j = o
        · rw [hjo, dInv_self, zero_pow two_ne_zero, zero_mul, zero_mul, add_zero]
        · rw [hF' fun h => hj (Finset.mem_erase.mpr ⟨hjo, h⟩)]
          have h2 : prod (𝕜 := R) 1 (X (a o) (b o)) (z j) = 0 := hz j _ _ 1
          have h3 : prod (𝕜 := R) 0 (X (a o) (b o)) (z j) = 0 := hz j _ _ 0
          rw [h2, h3, cor_eq_zero ε _ j (Function.update_self _ _ _), mul_zero, mul_zero, add_zero]
      · by_cases hi : i ∈ S
        · rw [hF hi, h.ge_two_normal (hz i) _ _ _ _ hk]
        · rw [hF' hi, hz]
    -- the remaining fields
    have h2 : ∀ j ∈ S.erase o, F j (z j) = insertCurrents R X ((S.erase o).erase j) a b z := fun j hj => by
      funext i
      by_cases hij : i = j
      · subst hij; rw [hF' (Finset.notMem_erase _ _)]; exact Function.update_self _ _ _
      · refine (Function.update_of_ne hij _ _).trans ?_
        by_cases hio : i = o
        · subst hio; rw [Function.update_self, hF' (by simp)]
        · rw [Function.update_of_ne hio]
          simp only [insertCurrents, Finset.mem_erase, ne_eq, hij, hio, not_false_eq_true, true_and]
    have h3 : ∀ j ∈ S.erase o, F j (prod (𝕜 := R) (-1) (X (a o) (b j)) (z j)) =
        insertCurrents R X (S.erase o) (Function.update a j (a o)) b z := fun j hj => by
      funext i
      by_cases hij : i = j
      · subst hij; rw [hF hj, Function.update_self]; exact Function.update_self _ _ _
      · refine (Function.update_of_ne hij _ _).trans ?_
        by_cases hio : i = o
        · subst hio; rw [Function.update_self, hF' (Finset.notMem_erase _ _)]
        · rw [Function.update_of_ne hio]
          simp only [insertCurrents, Finset.mem_erase, ne_eq, hij, hio, not_false_eq_true, true_and,
            Function.update_of_ne]
    have h4 : ∀ j ∈ S.erase o, F j (prod (𝕜 := R) (-1) (X (a j) (b o)) (z j)) =
        insertCurrents R X (S.erase o) a (Function.update b j (b o)) z := fun j hj => by
      funext i
      by_cases hij : i = j
      · subst hij; rw [hF hj, Function.update_self]; exact Function.update_self _ _ _
      · refine (Function.update_of_ne hij _ _).trans ?_
        by_cases hio : i = o
        · subst hio; rw [Function.update_self, hF' (Finset.notMem_erase _ _)]
        · rw [Function.update_of_ne hio]
          simp only [insertCurrents, Finset.mem_erase, ne_eq, hij, hio, not_false_eq_true, true_and,
            Function.update_of_ne]
    -- the correlator is linear in the field at `j`
    have h5 : ∀ (j : Fin n) (r : R) (y : V), cor ε (F j (r • y)) v = const R n r * cor ε (F j y) v :=
      fun j r y => cor_update_smul ε _ j r y v
    have h6 : ∀ (j : Fin n) (r t : R) (y w : V), cor ε (F j (r • y - t • w)) v =
        const R n r * cor ε (F j y) v - const R n t * cor ε (F j w) v := fun j r t y w => by
      rw [sub_eq_add_neg, ← neg_smul, cor_update_add, cor_update_smul, cor_update_smul, map_neg, neg_mul,
        ← sub_eq_add_neg]
    -- the expansion of the sum over the permutations
    have hq : ∀ i j : Fin n, propagator R j i = -propagator R i j := fun i j => dInv_comm i j
    have hq' : ∀ k l : Fin n, k ≠ o → l ≠ o → k ≠ l → propagator R k o * propagator R o l =
        (propagator R k o - propagator R l o) * propagator R k l := fun k l hk hl hkl =>
      dInv_mul_dInv hk.symm hl hkl.symm
    have hS := Finset.erase_ssubset ho
    rw [h1, currentCor, cycleSum_expand _ _ hq hq' ho, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hF (Finset.mem_of_mem_erase hj), h.one_normal (hz j), h.zero_normal (hz j), h5, h6, h2 j hj, h3 j hj, h4 j hj,
      ih _ ((Finset.erase_ssubset hj).trans hS), ih _ hS, ih _ hS]
    simp only [map_add, map_mul, map_dl, currentCor]
    change _ = ((_ + _) * (dInv j o * dInv j o) * _ + const R n η * dInv o j * _) * _
    rw [dInv_comm o j]
    ring

end Wick

/-! ### Rational functions -/

section Rational

variable {R I : Type*} [CommRing R] [DecidableEq I] {n : ℕ}

/-- The sum over all permutations that move exactly the points of `S`, as a rational function: the propagators are
`q(i, j) = 1/(xⱼ - xᵢ)`. -/
def currentRat (κ η τ : R) (S : Finset (Fin n)) (a b : Fin n → I) : ConfigRing n R :=
  cycleSum (algebraMap R _ κ) (algebraMap R _ η) (algebraMap R _ τ) (fun i j => ConfigRing.invDiff0 j i) a b S

/-- The series `currentCor` is the expansion of the rational function `currentRat`. -/
theorem expand_currentRat (κ η τ : R) (S : Finset (Fin n)) (a b : Fin n → I) :
    expand R n (currentRat κ η τ S a b) = currentCor κ η τ S a b := by
  rw [currentRat, map_cycleSum, expand_algebraMap, expand_algebraMap, expand_algebraMap]
  simp only [expand_invDiff0]
  rfl

variable [Algebra ℚ R] {V : Type*} [AddCommGroup V] [Module R V] [VertexAlgebra R V] {κ η τ : R} {X : I → I → V}

/-- **Wick's theorem for the currents of `𝔤𝔩(I)`.** Let `ε(|0⟩) = 1`, and let `ε` vanish on the image of the creation
modes of the currents. The correlator of the currents `X^{aᵢbᵢ}(xᵢ)` is the expansion in the region `|x₀| < |x₁| < ⋯` of
the sum over all permutations without fixed points of the products of the weights of their cycles. -/
theorem cor_currents (h : GlCurrents κ η τ X) {ε : V →ₗ[R] R}
    (hε : ∀ (a b : I) (r : ℕ) (v : V), ε (prod (𝕜 := R) (-1 - (r : ℤ)) (X a b) v) = 0) (h1 : ε (vac (𝕜 := R)) = 1)
    (a b : Fin n → I) :
    cor ε (fun i => X (a i) (b i)) (vac (𝕜 := R)) = expand R n (currentRat κ η τ Finset.univ a b) := by
  have hv : ∀ (a b : I) (k : ℕ), prod (𝕜 := R) (k : ℤ) (X a b) (vac (𝕜 := R)) = 0 := fun a b k =>
    prod_vac_nonneg _ _ (Int.natCast_nonneg k)
  have h2 := cor_insertCurrents h hε (z := fun _ => vac (𝕜 := R)) (fun _ => hv) hv Finset.univ a b
  rw [cor_vac, h1, map_one, mul_one, ← expand_currentRat] at h2
  rw [← h2]
  refine congrArg (fun y => cor ε y (vac (𝕜 := R))) (funext fun i => ?_)
  rw [insertCurrents, ite_eq_left (Finset.mem_univ i), prod_vac_neg_one]

end Rational

/-! ### The copies of the affine vertex algebra -/

section Copies

variable {R I : Type*} [CommRing R] [Algebra ℚ R] [DecidableEq I] (α : R)

/-- The currents of one copy, multiplied by `x`. -/
theorem glCurrents_cur (x : R) (i : ℕ) : GlCurrents (x * (x * α)) x (x ^ 2) fun a b : I => x • cur α i a b where
  zero a b c d := by
    rw [map_smul, map_smul, LinearMap.smul_apply, cur_zero]
    module
  one a b c d := by
    rw [map_smul, map_smul, LinearMap.smul_apply, cur_one]
    module
  ge_two a b c d n hn := by
    rw [map_smul, map_smul, LinearMap.smul_apply, cur_ge_two α i i a b c d (by exact_mod_cast hn), smul_zero,
      smul_zero]

/-- **The correlators of the currents of `𝔤𝔩(I)`** with the form `α tr(xy) + tr(x) tr(y)`: the vacuum expectation value
of `J^{a_{n-1}b_{n-1}}(x_{n-1}) ⋯ J^{a₀b₀}(x₀)` is the expansion of the sum over all permutations without fixed points,
with the weights `(α δ(aᵢ, bⱼ) δ(aⱼ, bᵢ) + δ(aᵢ, bᵢ) δ(aⱼ, bⱼ))/(xᵢ - xⱼ)²` of the transpositions and
`-α ∏_{i ∈ c} δ(aᵢ, b_{c(i)})/(x_{c(i)} - xᵢ)` of the longer cycles. -/
theorem cor_cur (i : ℕ) {n : ℕ} (a b : Fin n → I) :
    cor (copiesVacExp α) (fun k => cur α i (a k) (b k)) (vac (𝕜 := R)) =
      expand R n (currentRat α 1 1 Finset.univ a b) := by
  have h := glCurrents_cur (I := I) α 1 i
  simp only [one_mul, one_pow, one_smul] at h
  exact cor_currents h (copiesVacExp_cur α i) (copiesVacExp_vac α) a b

end Copies

end RectangularW
