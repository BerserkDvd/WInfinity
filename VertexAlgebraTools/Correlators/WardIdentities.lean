module

public import VertexAlgebraTools.Correlators.Insertion
public import VertexAlgebraTools.Conformal.Gradings

import VertexAlgebraTools.Correlators.Rationality
import Mathlib.Tactic.Ring

/-!
# Ward identities for correlators

Let `V` be a vertex algebra, let `ε` be a linear functional on `V`, for example the vacuum expectation value, and let
`y` be a vector such that `ε` vanishes on the image of the creation modes of `y` (`KillsCreation`). The identity
`VertexAlgebraTools.cor_insert` removes `y` from a normally ordered product in a correlator, for operator products with
poles of any order. This file contains special cases.

* `cor_ward`: let the operator products of `y` with the fields at the other points have at most double poles. Then

  `⟨⋯ (y z)(xᵢ) ⋯⟩ = ∑_{j ≠ i} (⟨⋯ z(xᵢ) ⋯ (y₍₀₎bⱼ)(xⱼ) ⋯⟩/(xᵢ - xⱼ) + ⟨⋯ z(xᵢ) ⋯ (y₍₁₎bⱼ)(xⱼ) ⋯⟩/(xᵢ - xⱼ)²)`.
* `cor_cons_of_charges`: let `y(x) bⱼ(w) ~ qⱼ bⱼ(w)/(x - w)`, for example for a current `y` and fields `bⱼ` of the
  charges `qⱼ`. Then `⟨y(x₀) b₁(x₁) ⋯ bₙ(xₙ)⟩ = (∑ⱼ qⱼ/(x₀ - xⱼ)) ⟨b₁(x₁) ⋯ bₙ(xₙ)⟩`.
* `cor_two_fields`: the two-point function `⟨y(x₀) b(x₁)⟩ = ∑_q ε(y₍q₎b)/(x₀ - x₁)^(q+1)`, for poles of any order, if
  `ε` vanishes on derivatives.
* `cor_two_fields_of_wt`: let `V` have a grading of CFT type, and let `ε` vanish on the vectors of nonzero weight. For
  fields `X`, `Y` of the weights `p + 1` and `q + 1` the two-point function has only one term,
  `⟨X(x₀) Y(x₁)⟩ = v (x₀ - x₁)^{-p-q-2}` with the number `v = ε(X₍p+q+1₎Y)`. This number determines all matrix elements
  `ε(X₍ₘ₎Y₍ₙ₎|0⟩)` (`functional_two_modes`).

Correlators are iterated Laurent series in the region `|x₀| < |x₁| < ⋯`. The series `dInv i j` is the expansion of
`1/(xᵢ - xⱼ)` in this region, and zero for `i = j`.

*Sources.* Ward identities for the energy-momentum tensor: A. A. Belavin, A. M. Polyakov and A. B. Zamolodchikov, Nucl.
Phys. B 241 (1984) 333. For the fields of any operator product algebra: K. Thielemans, *An algorithmic approach to
operator product expansions, W-algebras and W-strings*, arXiv:hep-th/9506159, section 2.2.2 and Theorem 2.3.1.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra
open Ser

/-! ### The Ward identities -/

section Ward

variable {R : Type*} [CommRing R] [Algebra ℚ R] {V : Type*} [AddCommGroup V] [Module R V] [VertexAlgebra R V]
  {ε : V →ₗ[R] R} {y : V}

/-- **The Ward identity for a field with at most double poles.** Let `ε` vanish on the image of the creation modes of
`y`, let the operator products of `y` with the fields `bⱼ`, `j ≠ i`, have at most double poles, and let `y` commute with
`v`. If the field at the point `xᵢ` is the normally ordered product `(y z)`, the correlator is the sum over all
contractions of `y` with the other fields. The term with `j = i` is zero. -/
theorem cor_ward (hε : KillsCreation ε y) {n : ℕ} {b : Fin n → V} {i : Fin n} {z v : V}
    (hb : b i = prod (𝕜 := R) (-1) y z) (h2 : ∀ j ≠ i, ∀ k : ℕ, 2 ≤ k → prod (𝕜 := R) (k : ℤ) y (b j) = 0)
    (hv : ∀ k : ℕ, prod (𝕜 := R) (k : ℤ) y v = 0) : cor ε b v = ∑ j,
      (dInv i j * cor ε (Function.update (Function.update b i z) j (prod (𝕜 := R) 0 y (b j))) v +
        dInv i j ^ 2 * cor ε (Function.update (Function.update b i z) j (prod (𝕜 := R) 1 y (b j))) v) := by
  -- the field at `xᵢ` does not occur in the identity `cor_insert`, and it is replaced by zero
  have hb' : b = Function.update (Function.update b i 0) i (prod (𝕜 := R) (-1) y z) := by
    rw [Function.update_idem, ← hb, Function.update_eq_self]
  have h := cor_insert hε z (Function.update b i 0) (Q := 2) (fun j q hq => by
    by_cases hj : j = i
    · rw [hj, Function.update_self, map_zero]
    · rw [Function.update_of_ne hj, h2 j hj q hq]) i v (Q' := 0) fun q _ => hv q
  rw [← hb', Finset.sum_range_zero, add_zero] at h
  refine h.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [Finset.sum_range_succ, Finset.sum_range_one, zero_add, pow_one, Function.update_idem, Nat.cast_zero, Nat.cast_one]
  by_cases hj : j = i
  · rw [hj, dInv_self]; ring
  · rw [Function.update_of_ne hj]

/-- **The Ward identity of a current with charged fields.** Let `ε` vanish on the image of the creation modes of `y`,
and let the operator products with the other fields be `y(x) bⱼ(w) ~ qⱼ bⱼ(w)/(x - w)`. Then
`⟨y(x₀) b₁(x₁) ⋯ bₙ(xₙ)⟩ = (∑ⱼ qⱼ/(x₀ - xⱼ)) ⟨b₁(x₁) ⋯ bₙ(xₙ)⟩`. -/
theorem cor_cons_of_charges (hε : KillsCreation ε y) {n : ℕ} {b : Fin n → V} {q : Fin n → R}
    (h0 : ∀ j, prod (𝕜 := R) 0 y (b j) = q j • b j)
    (h1 : ∀ j, ∀ k : ℕ, 1 ≤ k → prod (𝕜 := R) (k : ℤ) y (b j) = 0) :
    cor ε (Fin.cons y b : Fin (n + 1) → V) (vac (𝕜 := R)) =
      (∑ j : Fin n, const R (n + 1) (q j) * dInv 0 j.succ) * lift n (cor ε b (vac (𝕜 := R))) := by
  have e1 : (Function.update (Fin.cons y b : Fin (n + 1) → V) 0 (vac (𝕜 := R)) : Fin (n + 1) → V) =
      Fin.cons (vac (𝕜 := R)) b := Fin.update_cons_zero _ _ _
  rw [cor_ward hε (i := 0) (z := vac (𝕜 := R)) (prod_vac_neg_one y).symm (fun j hj k hk => ?_) fun k =>
    prod_vac_nonneg _ _ (Int.natCast_nonneg k), Fin.sum_univ_succ, dInv_self, Finset.sum_mul, e1]
  · rw [zero_mul, zero_pow two_ne_zero, zero_mul, add_zero, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 : prod (𝕜 := R) 1 y (b j) = 0 := h1 j 1 le_rfl
    rw [Fin.cons_succ, h0, h2, cor_update_smul,
      cor_eq_zero ε _ j.succ (Function.update_self _ _ _), mul_zero, add_zero]
    have e2 : Function.update (Fin.cons (vac (𝕜 := R)) b : Fin (n + 1) → V) j.succ (b j) = Fin.cons (vac (𝕜 := R)) b :=
      Function.update_eq_self (f := (Fin.cons (vac (𝕜 := R)) b : Fin (n + 1) → V)) j.succ
    rw [e2, cor_vac_zero ε _ rfl, Fin.tail_cons]
    ring
  · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hj
    exact h1 j k (by omega)

/-- The one-point function of a field is a number, if the functional vanishes on derivatives. -/
theorem cor_single (hT : ∀ v, ε (T (𝕜 := R) v) = 0) (b : V) : cor ε ![b] (vac (𝕜 := R)) = const R 1 (ε b) := by
  refine ext_head fun e => ?_
  rw [head_cor, const_succ, head_lift]
  change ε (prod (𝕜 := R) (-1 - e) b (vac (𝕜 := R))) = if e = 0 then ε b else 0
  rcases lt_trichotomy e 0 with he | rfl | he
  · rw [prod_vac_nonneg _ _ (by omega), map_zero, ite_eq_right he.ne]
  · rw [sub_zero, prod_vac_neg_one, ite_eq_left rfl]
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, e = ((r + 1 : ℕ) : ℤ) := ⟨(e - 1).toNat, by omega⟩
    rw [prod_neg_succ_vac, map_smul, Function.iterate_succ_apply', hT, smul_zero, ite_eq_right he.ne']

/-- **The two-point function.** Let `ε` vanish on derivatives and on the image of the creation modes of `y`, and let
`y₍q₎b = 0` for `q ≥ Q`. Then `⟨y(x₀) b(x₁)⟩ = ∑_{q < Q} ε(y₍q₎b)/(x₀ - x₁)^(q+1)`. -/
theorem cor_two_fields (hε : KillsCreation ε y) (hT : ∀ v, ε (T (𝕜 := R) v) = 0) {b : V} {Q : ℕ}
    (hQ : ∀ q : ℕ, Q ≤ q → prod (𝕜 := R) (q : ℤ) y b = 0) : cor ε ![y, b] (vac (𝕜 := R)) =
      ∑ q ∈ Finset.range Q, const R 2 (ε (prod (𝕜 := R) (q : ℤ) y b)) * dInv 0 1 ^ (q + 1) := by
  have h := cor_insert_vac hε (vac (𝕜 := R)) ![0, b] (Q := Q) (fun j q hq => by
    fin_cases j
    · exact map_zero _
    · exact hQ q hq) 0
  have e1 : Function.update ![0, b] 0 (prod (𝕜 := R) (-1) y (vac (𝕜 := R))) = ![y, b] := by
    rw [prod_vac_neg_one]; funext i; fin_cases i <;> rfl
  have e2 : ∀ w : V, cor ε (Function.update (Function.update ![0, b] 0 (vac (𝕜 := R))) 1 w) (vac (𝕜 := R)) =
      const R 2 (ε w) := fun w => by
    have e : Function.update (Function.update ![0, b] 0 (vac (𝕜 := R))) 1 w = Fin.cons (vac (𝕜 := R)) ![w] := by
      funext i; fin_cases i <;> rfl
    rw [e, cor_vac_zero ε _ rfl, Fin.tail_cons, cor_single hT, const_succ 1]
  rw [e1] at h
  rw [h, Fin.sum_univ_two, Finset.sum_eq_zero fun q _ => by rw [dInv_self, pow_succ, mul_zero, zero_mul], zero_add]
  exact Finset.sum_congr rfl fun q _ => by rw [e2, mul_comm]; rfl

/-- **Derivatives of the second field** lower the index of the mode of the first one: if `ε` vanishes on derivatives,
then `ε(a₍ₘ₎∂ʳb) = [m]ᵣ ε(a₍ₘ₋ᵣ₎b)` with `[m]ᵣ = m(m-1)⋯(m-r+1)`. -/
theorem functional_prod_iter_T (hT : ∀ v, ε (T (𝕜 := R) v) = 0) (a b : V) (r : ℕ) (m : ℤ) :
    ε (prod (𝕜 := R) m a ((T (𝕜 := R))^[r] b)) = descPoch (m : R) r * ε (prod (𝕜 := R) (m - r) a b) := by
  induction r generalizing m with
  | zero => rw [descPoch_zero, one_mul, Nat.cast_zero, sub_zero, Function.iterate_zero_apply]
  | succ r ih =>
    rw [Function.iterate_succ_apply', prod_T_right, map_add, hT, zero_add, map_smul, ih, smul_eq_mul, ← mul_assoc,
      descPoch_succ_left, Int.cast_sub, Int.cast_one, Nat.cast_succ, sub_sub, add_comm 1 (r : ℤ)]

end Ward

/-! ### Two fields of given conformal weights -/

section Weights

variable {R : Type*} [CommRing R] [Algebra ℚ R] {V : Type*} [AddCommGroup V] [Module R V] [VertexAlgebra R V]
  {G : WeightGrading R V} {ε : V →ₗ[R] R} (hG : G.CFTType) (hε : ∀ d ≠ 0, ∀ x ∈ G.wt d, ε x = 0)
include hG hε

/-- In a grading of CFT type, a functional that vanishes on the vectors of nonzero weight vanishes on derivatives. -/
theorem functional_T_eq_zero (v : V) : ε (T (𝕜 := R) v) = 0 := by
  induction v using weight_induction (G := G) with
  | h0 => rw [map_zero, map_zero]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | hwt d x hx =>
    by_cases hd : d < 0
    · rw [hG.2 d hd, Submodule.mem_bot] at hx
      rw [hx, map_zero, map_zero]
    · exact hε _ (by omega) _ (G.T_mem hx)

variable {p q : ℕ} {X Y : V} (hX : X ∈ G.wt (p + 1)) (hY : Y ∈ G.wt (q + 1))
include hX hY

/-- **The two-point function of two fields** `X` and `Y` of the conformal weights `p + 1` and `q + 1` has only one term:
`⟨X(x₀) Y(x₁)⟩ = v (x₀ - x₁)^{-p-q-2}` with the number `v = ε(X₍p+q+1₎Y)`. Here the grading is of CFT type, and the
functional `ε` vanishes on the vectors of nonzero weight. -/
theorem cor_two_fields_of_wt : cor ε ![X, Y] (vac (𝕜 := R)) =
    const R 2 (ε (prod (𝕜 := R) (p + q + 1) X Y)) * dInv 0 1 ^ (p + q + 2) := by
  rw [cor_two_fields (killsCreation_of_wt hG hε (by omega) hX) (functional_T_eq_zero hG hε) (Q := p + q + 2)
      fun k hk => WeightGrading.prod_eq_zero_of_cftType hG hX hY (by omega),
    Finset.sum_range_succ, Finset.sum_eq_zero fun k hk => ?_, zero_add]
  · push_cast; rfl
  · have hk := Finset.mem_range.mp hk
    rw [hε _ (by omega) _ (G.prod_mem hX hY k), map_zero, zero_mul]

/-- **The matrix elements of two modes.** Let `X` and `Y` be fields of the conformal weights `p + 1` and `q + 1`, and
let `v = ε(X₍p+q+1₎Y)` be the number in their two-point function. Then `ε(X₍ₘ₎Y₍₋₁₋ᵣ₎|0⟩) = C(m, r) v` for
`m = p + q + 1 + r`, and the matrix elements for all other integers `m` are zero. Here `r ≥ 0`, and `Y₍₋₁₋ᵣ₎|0⟩` is the
vector `∂ʳY/r!`. -/
theorem functional_two_modes (m : ℤ) (r : ℕ) :
    ε (prod (𝕜 := R) m X (prod (𝕜 := R) (-1 - r) Y (vac (𝕜 := R)))) =
      if m = p + q + 1 + r then ((p + q + 1 + r).choose r : R) * ε (prod (𝕜 := R) (p + q + 1) X Y) else 0 := by
  rw [prod_neg_succ_vac, map_smul, map_smul, functional_prod_iter_T (functional_T_eq_zero hG hε), smul_eq_mul,
    ← mul_assoc, invFact_mul_descPoch]
  split_ifs with hm
  · subst hm
    rw [add_sub_cancel_right, ← genChoose_natCast]
    push_cast
    rfl
  · rw [hε _ (by omega) _ (G.prod_mem hX hY _), mul_zero]

end Weights

end VertexAlgebraTools
