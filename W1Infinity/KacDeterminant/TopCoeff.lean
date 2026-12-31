module

public import VertexAlgebraTools.Series.Hahn
public import W1Infinity.KacDeterminant.WickTop

import VertexAlgebraTools.Correlators.Wick

/-!
# The top coefficients of the Wick powers in the series ring

In the ring `Ser K n` of iterated Laurent series (region `|x₀| < |x₁| < ⋯`), with the partial derivatives `Ser.D`,
the expansions `Ser.invSq i j` of `1/(xᵢ - xⱼ)²` and constants `p`, `q`, the families `nilPow k` of
`Correlators/Family` give the vacuum expectation values of composite Miura fields (`corFam_tgen`). This file computes
their coefficients on the top weight `μ(s) = 2k`.

* `Ser.wickAxioms`: the series rings satisfy `WickAxioms` (`Ser.D_comm`, `Ser.D_invSq_of_ne`).
* `Ser.nilPow_eq_zero_of_lt`: **the degree bound**, `nilPow k s = 0` if `μ(s) < 2k`.
* `Ser.coeff_haf_pairs`: the coefficient of a hafnian of derivatives of the functions `1/(xᵢ - xⱼ)²` is the hafnian of
  their coefficients (`pairCoeff`).
* `haf_bipartite`: a hafnian that vanishes on the pairs inside two groups of points is a sum over the bijections
  between the groups.
* `Ser.coeff_topFam`: the coefficients of the top part `topFam` for points of two groups, as sums over bijections.
* `Ser.coeff_nilPow_top`: **the top coefficients.** Let the points `0, …, a - 1` carry exponents `≥ 0`, the points
  `a, …, a + b - 1` exponents `< 0`, let all `sᵢ ≠ 0` and `μ(s) = 2k`. Then the coefficient of `nilPow k s` is `k!`
  times the sum, over the bijections `σ` between the two groups, of `∏ᵢ pairTop`. It is zero if `a ≠ b`.

*Proof.* `nilPow_eq_topFam` writes `nilPow k s` as `k! · topFam s`, a hafnian of pair functions. Each pair function
depends only on its two points, so the coefficient of the product over a matching is the product of the
coefficients (`Ser.coeff_haf_pairs`). This is shown by induction on the number of points, along the expansion of
`haf` at the point `0` and the coefficient `Ser.head` of `x₀ᵉ`. The coefficient of `x₀ᵉ` in
`∂₀^A ∂ⱼ^B (x₀ - xⱼ)⁻²` is `(-1)^B (e+1)(e+2)⋯(e+A+B+1) x_j^{-(e+A+B+2)}` if `e ≥ 0`, and zero otherwise: a monomial
at the partner `j`, which joins the monomials at the points outside `χ`. So the coefficient of `x_i^e x_j^{e'}`,
`i < j`, is `(-1)^B (e+1)(e+2)⋯(e+A+B+1)` if `e ≥ 0` and `e' = -2 - A - B - e`, and zero otherwise (`pairCoeff`).
A pair of points of the same group has the coefficient zero, and `haf_bipartite` applies. For `haf_bipartite`: the
hafnian reads only the entries `M i j` with `i < j`, so it is the sum over the matchings for the symmetrized matrix
(`haf_eq_sum`). A matching with a nonzero product pairs each point of one group with a point of the other group, and
these matchings correspond to the bijections between the groups.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools

/-! ### The axioms in the series rings -/

end W1Infinity

namespace VertexAlgebraTools.Ser

open W1Infinity

variable {R : Type*} [CommRing R]

/-- **The partial derivatives commute.** -/
theorem D_comm : ∀ {n : ℕ} (i j : Fin n) (f : Ser R n), D i (D j f) = D j (D i f)
  | 0, i, _, _ => i.elim0
  | n + 1, i, j, f => by
    refine ext_head fun e => ?_
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        rw [head_D_zero, head_D_succ, head_D_succ, head_D_zero, ← zsmul_eq_mul, ← zsmul_eq_mul, map_zsmul]
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        rw [head_D_zero, head_D_succ, head_D_succ, head_D_zero, ← zsmul_eq_mul, ← zsmul_eq_mul, map_zsmul]
      | succ j => rw [head_D_succ, head_D_succ, head_D_succ, head_D_succ, D_comm i j]

/-- A power of a series annihilated by `∂ᵢ` is annihilated by `∂ᵢ`. -/
theorem D_pow_eq_zero {n : ℕ} (i : Fin n) {y : Ser R n} (hy : D i y = 0) : ∀ m : ℕ, D i (y ^ m) = 0
  | 0 => by rw [pow_zero]; exact (D_isDer i).map_one
  | m + 1 => by rw [pow_succ, D_mul, D_pow_eq_zero i hy m, hy, zero_mul, mul_zero, add_zero]

/-- `∂ᵢ x_j⁻¹ = 0` for `i ≠ j`. -/
theorem D_xinv_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) : D i (xinv j : Ser R n) = 0 := by
  rw [(D_isDer i).map_inv (x_mul_xinv j), D_x, ite_eq_right hij, mul_zero, neg_zero]

/-- The expansion of `1/(x_j - x_k)²` does not depend on the other points. -/
theorem D_invSq_of_ne : ∀ {n : ℕ} {i j k : Fin n}, i ≠ j → i ≠ k → D i (invSq j k : Ser R n) = 0
  | 0, i, _, _, _, _ => i.elim0
  | n + 1, i, j, k, hij, hik => by
    have key : ∀ {i' k' : Fin n}, i' ≠ k' → D i'.succ (invSq 0 k'.succ : Ser R (n + 1)) = 0 := by
      intro i' k' h
      refine ext_head fun e => ?_
      rw [head_D_succ, head_invSq, head_zero]
      split_ifs
      · rw [D_mul, D_pow_eq_zero i' (D_xinv_of_ne h), mul_zero, add_zero,
          show ((e + 1 : ℤ) : Ser R n) = (e + 1 : ℤ) • (1 : Ser R n) by rw [zsmul_eq_mul, mul_one], map_zsmul,
          (D_isDer i').map_one, smul_zero, zero_mul]
      · exact map_zero _
    cases j using Fin.cases with
    | zero =>
      cases k using Fin.cases with
      | zero => exact map_zero _
      | succ k =>
        cases i using Fin.cases with
        | zero => exact absurd rfl hij
        | succ i => exact key fun h => hik (by rw [h])
    | succ j =>
      cases k using Fin.cases with
      | zero =>
        cases i using Fin.cases with
        | zero => exact absurd rfl hik
        | succ i => rw [invSq_comm]; exact key fun h => hij (by rw [h])
      | succ k =>
        rw [invSq_succ_succ]
        cases i using Fin.cases with
        | zero => exact D_zero_lift _
        | succ i =>
          rw [D_succ_lift, D_invSq_of_ne (fun h => hij (by rw [h])) (fun h => hik (by rw [h])), map_zero]

/-- The derivatives `∂_{j+1}` of series that do not depend on `x₀`. -/
private theorem D_succ_iterate_lift {n : ℕ} (j : Fin n) (m : ℕ) (f : Ser R n) :
    (D j.succ)^[m] (lift n f) = lift n ((D j)^[m] f) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, D_succ_lift, Function.iterate_succ_apply']

/-- The coefficient of `x₀ᵉ` commutes with the derivatives in the other variables. -/
private theorem head_D_succ_iterate {n : ℕ} (j : Fin n) (m : ℕ) (f : Ser R (n + 1)) (e : ℤ) :
    head ((D j.succ)^[m] f) e = (D j)^[m] (head f e) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', head_D_succ, ih, Function.iterate_succ_apply']

/-- Derivatives of integer multiples. -/
private theorem D_iterate_intCast_mul {n : ℕ} (i : Fin n) (z : ℤ) (m : ℕ) (f : Ser R n) :
    (D i)^[m] ((z : Ser R n) * f) = (z : Ser R n) * (D i)^[m] f := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, ← zsmul_eq_mul, ← zsmul_eq_mul, map_zsmul,
      Function.iterate_succ_apply']

/-- `∂ⱼ x_j^{-M} = -M x_j^{-M-1}`. -/
private theorem D_xinv_pow {n : ℕ} (j : Fin n) (M : ℕ) :
    D j ((xinv j : Ser R n) ^ M) = ((-(M : ℤ) : ℤ) : Ser R n) * xinv j ^ (M + 1) := by
  have h1 : D j (xinv j : Ser R n) = -(xinv j ^ 2) := by
    rw [(D_isDer j).map_inv (x_mul_xinv j), D_x, ite_eq_left rfl, mul_one]
  induction M with
  | zero => rw [pow_zero, (D_isDer j).map_one]; simp
  | succ M ih => rw [pow_succ, D_mul, ih, h1]; push_cast; ring

/-- `∂ⱼ^B x_j^{-M} = (-1)^B M(M+1)⋯(M+B-1) x_j^{-M-B}`. -/
private theorem D_iterate_xinv_pow {n : ℕ} (j : Fin n) (B M : ℕ) :
    (D j)^[B] ((xinv j : Ser R n) ^ M) =
      (((-1) ^ B * (M.ascFactorial B : ℤ) : ℤ) : Ser R n) * xinv j ^ (M + B) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Function.iterate_succ_apply', ih, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, D_xinv_pow,
      Nat.ascFactorial_succ]
    push_cast
    ring

/-- The rising factorial `m (m + 1) ⋯ (m + k)` is `m` times `(m + 1) ⋯ (m + k)`. -/
private theorem ascFactorial_succ_left (m k : ℕ) : m.ascFactorial (k + 1) = m * (m + 1).ascFactorial k := by
  rw [Nat.ascFactorial_succ, ← Nat.succ_ascFactorial]

/-- The coefficient of `x₀ᵉ` in `∂₀^A ∂_{j+1}^B (x₀ - x_{j+1})⁻²`. -/
private theorem head_iterate_invSq {n : ℕ} (j : Fin n) (A B : ℕ) (e : ℤ) :
    head ((D 0)^[A] ((D j.succ)^[B] (invSq 0 j.succ : Ser R (n + 1)))) e =
      if 0 ≤ e then (((-1) ^ B * ((e.toNat + 1).ascFactorial (A + B + 1) : ℤ) : ℤ) : Ser R n) *
        xinv j ^ (e.toNat + A + B + 2) else 0 := by
  induction A generalizing e with
  | zero =>
    rw [Function.iterate_zero_apply, head_D_succ_iterate, head_invSq]
    by_cases he : 0 ≤ e
    · rw [ite_eq_left he, ite_eq_left he, D_iterate_intCast_mul, D_iterate_xinv_pow, zero_add,
        ascFactorial_succ_left (e.toNat + 1) B, show e + 1 = ((e.toNat + 1 : ℕ) : ℤ) by push_cast; omega]
      push_cast
      ring
    · rw [ite_eq_right he, ite_eq_right he, iterate_map_zero]
  | succ A ih =>
    rw [Function.iterate_succ_apply', head_D_zero, ih]
    by_cases he : 0 ≤ e
    · have he1 : 0 ≤ e + 1 := by omega
      have ht : (e + 1).toNat = e.toNat + 1 := by omega
      rw [ite_eq_left he1, ite_eq_left he, ht, show A + 1 + B + 1 = (A + B + 1) + 1 by ring,
        ascFactorial_succ_left (e.toNat + 1) (A + B + 1), show e + 1 = ((e.toNat + 1 : ℕ) : ℤ) by push_cast; omega]
      push_cast
      ring
    · rw [ite_eq_right he]
      by_cases he1 : 0 ≤ e + 1
      · rw [show e + 1 = 0 by omega]
        simp
      · rw [ite_eq_right he1, mul_zero]

/-- The coefficient of a finite sum of series is the sum of the coefficients. -/
theorem coeff_sum {n : ℕ} {ι : Type*} (S : Finset ι) (f : ι → Ser R n) (e : Fin n → ℤ) :
    coeff (∑ i ∈ S, f i) e = ∑ i ∈ S, coeff (f i) e := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, coeff_zero]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]

end VertexAlgebraTools.Ser

namespace W1Infinity

open VertexAlgebraTools

section Series

variable {K : Type*} [CommRing K]

/-- The series rings satisfy the axioms of the Wick combinatorics: the partial derivatives `Ser.D` are commuting
derivations, `Ser.invSq j k` does not depend on the other points, and the constants are annihilated. -/
theorem _root_.VertexAlgebraTools.Ser.wickAxioms (n : ℕ) (p q : K) :
    WickAxioms (n := n) Ser.D Ser.invSq (Ser.const K n p) (Ser.const K n q) where
  mul := Ser.D_mul
  comm := Ser.D_comm
  pair _ _ _ hij hik := Ser.D_invSq_of_ne hij hik
  const_p i := Ser.D_const i p
  const_q i := Ser.D_const i q

/-- **The degree bound in the series rings**: `nilPow k s = 0` if `μ(s) < 2k`. -/
theorem _root_.VertexAlgebraTools.Ser.nilPow_eq_zero_of_lt {n : ℕ} (p q : K) {k : ℕ} {s : Fin n → ℕ}
    (hs : topWeight s < 2 * k) :
    nilPow Ser.D Ser.invSq (Ser.const K n p) (Ser.const K n q) k s = 0 :=
  W1Infinity.nilPow_eq_zero_of_lt (Ser.wickAxioms n p q) hs

/-- The coefficient of `x_iᵉ x_jᵉ'` (`i < j`) in `∂ᵢᴬ ∂ⱼᴮ (x_i - x_j)⁻²`, expanded for `|x_i| < |x_j|`:
`(-1)^B (e+1)(e+2)⋯(e+A+B+1)` if `e ≥ 0` and `e' = -2 - A - B - e`, and zero otherwise. -/
def pairCoeff (A B : ℕ) (e e' : ℤ) : K :=
  if 0 ≤ e ∧ e' = -2 - (A : ℤ) - B - e then (-1) ^ B * ((e.toNat + 1).ascFactorial (A + B + 1) : K) else 0

/-- The pair functions `w i j · ∂ᵢ^{Aᵢ} ∂ⱼ^{Aⱼ} (xᵢ - xⱼ)⁻²`. -/
private def pairFun {n : ℕ} (w : Fin n → Fin n → K) (A : Fin n → ℕ) (i j : Fin n) : Ser K n :=
  Ser.const K n (w i j) * (Ser.D i)^[A i] ((Ser.D j)^[A j] (Ser.invSq i j))

/-- The monomials `x_i^{-N i}` at the points outside `χ`. -/
private def monoFac {n : ℕ} (χ : Fin n → Bool) (N : Fin n → ℕ) : Ser K n :=
  ∏ i, if χ i then (1 : Ser K n) else Ser.xinv i ^ N i

/-- The coefficients of the monomials at the points outside `χ`. -/
private def monoCoeff {n : ℕ} (χ : Fin n → Bool) (N : Fin n → ℕ) (e : Fin n → ℤ) : K :=
  ∏ i, if χ i then (1 : K) else if e i = -(N i : ℤ) then 1 else 0

/-- The coefficients of the pair functions. -/
private def pairMat {n : ℕ} (w : Fin n → Fin n → K) (A : Fin n → ℕ) (e : Fin n → ℤ) (i j : Fin n) : K :=
  w i j * pairCoeff (A i) (A j) (e i) (e j)

/-- Splitting off the point `0` of the monomials. -/
private theorem monoFac_succ {n : ℕ} (χ : Fin (n + 1) → Bool) (N : Fin (n + 1) → ℕ) :
    (monoFac χ N : Ser K (n + 1)) =
      (if χ 0 then 1 else Ser.xinv 0 ^ N 0) * Ser.lift n (monoFac (Fin.tail χ) fun i => N i.succ) := by
  unfold monoFac
  rw [Fin.prod_univ_succ, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  change _ = Ser.lift n (if χ i.succ then 1 else Ser.xinv i ^ N i.succ)
  split_ifs
  · rw [map_one]
  · rw [map_pow]; rfl

/-- Splitting off the point `0` of their coefficients. -/
private theorem monoCoeff_succ {n : ℕ} (χ : Fin (n + 1) → Bool) (N : Fin (n + 1) → ℕ) (e : Fin (n + 1) → ℤ) :
    (monoCoeff χ N e : K) = (if χ 0 then 1 else if e 0 = -(N 0 : ℤ) then 1 else 0) *
      monoCoeff (Fin.tail χ) (fun i => N i.succ) (Fin.tail e) := by
  unfold monoCoeff
  rw [Fin.prod_univ_succ]
  rfl

/-- A product over the points outside `χ`, if the point `j` is removed from `χ` and gets the number `M`. -/
private theorem prod_update {n : ℕ} {A : Type*} [CommMonoid A] (g : Fin n → ℕ → A) {χ : Fin n → Bool} (N : Fin n → ℕ)
    {j : Fin n} (hj : χ j = true) (M : ℕ) :
    (∏ i, if Function.update χ j false i then 1 else g i (Function.update N j M i)) =
      (∏ i, if χ i then 1 else g i (N i)) * g j M := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun i => if χ i then 1 else g i (N i)) (Finset.mem_univ j),
    Function.update_self, Function.update_self, hj, Finset.prod_congr rfl fun i hi => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi), Function.update_of_ne (Finset.ne_of_mem_erase hi)]]
  simp [mul_comm]

/-- Removing a point from `χ` and giving it a monomial. -/
private theorem monoFac_update {n : ℕ} {χ : Fin n → Bool} (N : Fin n → ℕ) {j : Fin n} (hj : χ j = true)
    (M : ℕ) : (monoFac (Function.update χ j false) (Function.update N j M) : Ser K n) =
      monoFac χ N * Ser.xinv j ^ M :=
  prod_update (fun i m => Ser.xinv i ^ m) N hj M

/-- Removing a point from `χ`, for the coefficients. -/
private theorem monoCoeff_update {n : ℕ} {χ : Fin n → Bool} (N : Fin n → ℕ) {j : Fin n} (hj : χ j = true)
    (M : ℕ) (e : Fin n → ℤ) : (monoCoeff (Function.update χ j false) (Function.update N j M) e : K) =
      monoCoeff χ N e * if e j = -(M : ℤ) then 1 else 0 :=
  prod_update (fun i m => if e i = -(m : ℤ) then 1 else 0) N hj M

/-- The pair functions of the points `1, …, n` do not depend on `x₀`. -/
private theorem haf_pairFun_succ {n : ℕ} (w : Fin (n + 1) → Fin (n + 1) → K) (A : Fin (n + 1) → ℕ)
    (χ : Fin n → Bool) : haf (fun i k => pairFun w A i.succ k.succ) χ =
      Ser.lift n (haf (pairFun (fun i j => w i.succ j.succ) fun i => A i.succ) χ) := by
  rw [map_haf]
  congr 1
  funext i k
  unfold pairFun
  rw [Ser.invSq_succ_succ, Ser.D_succ_iterate_lift, Ser.D_succ_iterate_lift, Ser.const_succ, map_mul]

/-- The coefficient of `x₀ᵉ` in a pair function of the point `0`. -/
private theorem head_pairFun {n : ℕ} (w : Fin (n + 1) → Fin (n + 1) → K) (A : Fin (n + 1) → ℕ) (j : Fin n)
    (e : ℤ) : Ser.head (pairFun w A 0 j.succ) e = if 0 ≤ e then
      Ser.const K n (w 0 j.succ * ((-1) ^ A j.succ * ((e.toNat + 1).ascFactorial (A 0 + A j.succ + 1) : K))) *
        Ser.xinv j ^ (e.toNat + A 0 + A j.succ + 2) else 0 := by
  unfold pairFun
  rw [Ser.const_succ, Ser.head_lift_mul, Ser.head_iterate_invSq]
  split_ifs
  · rw [← map_intCast (Ser.const K n), ← mul_assoc, ← map_mul]
    push_cast
    rfl
  · rw [mul_zero]

/-- **Coefficients of hafnians of pair functions**, with the monomials at the points outside `χ`. -/
private theorem coeff_monoFac_haf : ∀ {n : ℕ} (w : Fin n → Fin n → K) (A : Fin n → ℕ) (χ : Fin n → Bool)
    (N : Fin n → ℕ) (e : Fin n → ℤ),
    Ser.coeff (monoFac χ N * haf (pairFun w A) χ) e = monoCoeff χ N e * haf (pairMat w A e) χ
  | 0, w, A, χ, N, e => by
    unfold monoFac monoCoeff
    rw [Fin.prod_univ_zero, Fin.prod_univ_zero, one_mul, one_mul]
    rfl
  | n + 1, w, A, χ, N, e => by
    have hmat : (fun i k => pairMat w A e i.succ k.succ) =
        pairMat (fun i j => w i.succ j.succ) (fun i => A i.succ) (Fin.tail e) := rfl
    change Ser.coeff (Ser.head (monoFac χ N * haf (pairFun w A) χ) (e 0)) (Fin.tail e) = _
    rw [monoFac_succ, monoCoeff_succ]
    cases h0 : χ 0 with
    | false =>
      -- the point `0` carries a monomial
      rw [haf_succ_false _ h0, haf_succ_false _ h0, haf_pairFun_succ, hmat,
        ite_eq_right (show ¬ (false = true) from Bool.false_ne_true),
        ite_eq_right (show ¬ (false = true) from Bool.false_ne_true), mul_assoc, ← map_mul,
        head_xinv_pow_mul]
      by_cases he : e 0 = -(N 0 : ℤ)
      · rw [ite_eq_left he, ite_eq_left he, one_mul, coeff_monoFac_haf]
      · rw [ite_eq_right he, ite_eq_right he, Ser.coeff_zero, zero_mul, zero_mul]
    | true =>
      -- expansion along the point `0`
      rw [haf_succ_true _ h0, haf_succ_true _ h0, hmat, ite_eq_left (show true = true from rfl),
        ite_eq_left (show true = true from rfl), one_mul, one_mul, Finset.mul_sum, Finset.mul_sum,
        Ser.head_sum, Ser.coeff_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : χ j.succ = true
      · rw [ite_eq_left hj, ite_eq_left hj, haf_pairFun_succ,
          show Ser.lift n (monoFac (Fin.tail χ) fun i => N i.succ) * (pairFun w A 0 j.succ *
              Ser.lift n (haf (pairFun (fun i j => w i.succ j.succ) fun i => A i.succ)
                (Function.update (Fin.tail χ) j false))) =
            Ser.lift n ((monoFac (Fin.tail χ) fun i => N i.succ) *
              haf (pairFun (fun i j => w i.succ j.succ) fun i => A i.succ)
                (Function.update (Fin.tail χ) j false)) * pairFun w A 0 j.succ by rw [map_mul]; ring,
          Ser.head_lift_mul, head_pairFun]
        have hj' : Fin.tail χ j = true := hj
        by_cases he : 0 ≤ e 0
        · have key : ∀ a b c d : Ser K n, a * b * (c * d) = c * (a * d * b) := fun a b c d => by ring
          rw [ite_eq_left he, key (monoFac _ _), Ser.coeff_const_mul, ← monoFac_update _ hj', coeff_monoFac_haf,
            monoCoeff_update _ hj']
          rw [show pairMat w A e 0 j.succ = w 0 j.succ * pairCoeff (A 0) (A j.succ) (e 0) (Fin.tail e j) from rfl]
          unfold pairCoeff
          by_cases hej : Fin.tail e j = -2 - (A 0 : ℤ) - A j.succ - e 0
          · rw [ite_eq_left (show 0 ≤ e 0 ∧ Fin.tail e j = -2 - (A 0 : ℤ) - A j.succ - e 0 from ⟨he, hej⟩),
              ite_eq_left (show Fin.tail e j = -(((e 0).toNat + A 0 + A j.succ + 2 : ℕ) : ℤ) by push_cast; omega)]
            ring
          · rw [ite_eq_right (show ¬ (0 ≤ e 0 ∧ Fin.tail e j = -2 - (A 0 : ℤ) - A j.succ - e 0) from
                fun h' => hej h'.2),
              ite_eq_right (show ¬ Fin.tail e j = -(((e 0).toNat + A 0 + A j.succ + 2 : ℕ) : ℤ) by push_cast; omega)]
            ring
        · rw [ite_eq_right he, mul_zero, Ser.coeff_zero,
            show pairMat w A e 0 j.succ = w 0 j.succ * pairCoeff (A 0) (A j.succ) (e 0) (Fin.tail e j) from rfl]
          unfold pairCoeff
          rw [ite_eq_right (show ¬ (0 ≤ e 0 ∧ Fin.tail e j = -2 - (A 0 : ℤ) - A j.succ - e 0) from
            fun h' => he h'.1)]
          ring
      · rw [ite_eq_right hj, ite_eq_right hj, mul_zero, Ser.head_zero, Ser.coeff_zero, mul_zero]

/-- **Coefficients of a hafnian of pair functions.** The coefficient of a hafnian, over the points of `χ`, of
constant multiples of derivatives of the functions `1/(xᵢ - xⱼ)²` is the hafnian of the coefficients `pairCoeff`. The
points outside `χ` carry monomials `x_i^(-N i)`. -/
theorem _root_.VertexAlgebraTools.Ser.coeff_haf_pairs {n : ℕ} (w : Fin n → Fin n → K) (A : Fin n → ℕ) (χ : Fin n → Bool)
    (N : Fin n → ℕ)
    (e : Fin n → ℤ) :
    Ser.coeff ((∏ i, if χ i then (1 : Ser K n) else Ser.xinv i ^ N i) *
        haf (fun i j => Ser.const K n (w i j) * (Ser.D i)^[A i] ((Ser.D j)^[A j] (Ser.invSq i j))) χ) e =
      (∏ i, if χ i then (1 : K) else if e i = -(N i : ℤ) then 1 else 0) *
        haf (fun i j => w i j * pairCoeff (A i) (A j) (e i) (e j)) χ :=
  coeff_monoFac_haf w A χ N e

/-- The hafnian reads only the entries `M i j` with `i < j`. -/
private theorem haf_congr_lt : ∀ {n : ℕ} {M M' : Fin n → Fin n → K}, (∀ i j, i < j → M i j = M' i j) →
    ∀ χ : Fin n → Bool, haf M χ = haf M' χ
  | 0, _, _, _, _ => rfl
  | n + 1, M, M', h, χ => by
    have h' : ∀ i j : Fin n, i < j → M i.succ j.succ = M' i.succ j.succ :=
      fun i j hij => h _ _ (Fin.succ_lt_succ_iff.mpr hij)
    cases h0 : χ 0 with
    | true =>
      rw [haf_succ_true _ h0, haf_succ_true _ h0]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [h 0 j.succ (Fin.succ_pos j),
        haf_congr_lt (M := fun i k => M i.succ k.succ) (M' := fun i k => M' i.succ k.succ) h']
    | false =>
      rw [haf_succ_false _ h0, haf_succ_false _ h0,
        haf_congr_lt (M := fun i k => M i.succ k.succ) (M' := fun i k => M' i.succ k.succ) h']

/-- The matching that pairs the point `i` of the first group with the point `σ i` of the second group. -/
private def crossPerm {a b : ℕ} (σ : Fin a ≃ Fin b) : Equiv.Perm (Fin (a + b)) where
  toFun := Fin.addCases (motive := fun _ => Fin (a + b)) (fun i => Fin.natAdd a (σ i))
    fun j => Fin.castAdd b (σ.symm j)
  invFun := Fin.addCases (motive := fun _ => Fin (a + b)) (fun i => Fin.natAdd a (σ i))
    fun j => Fin.castAdd b (σ.symm j)
  left_inv x := by
    induction x using Fin.addCases with
    | left i => simp
    | right j => simp
  right_inv x := by
    induction x using Fin.addCases with
    | left i => simp
    | right j => simp

/-- The matching `crossPerm σ` on the first group. -/
private theorem crossPerm_castAdd {a b : ℕ} (σ : Fin a ≃ Fin b) (i : Fin a) :
    crossPerm σ (Fin.castAdd b i) = Fin.natAdd a (σ i) := by simp [crossPerm]

/-- The matching `crossPerm σ` on the second group. -/
private theorem crossPerm_natAdd {a b : ℕ} (σ : Fin a ≃ Fin b) (j : Fin b) :
    crossPerm σ (Fin.natAdd a j) = Fin.castAdd b (σ.symm j) := by simp [crossPerm]

/-- The points of the first group precede those of the second. -/
private theorem castAdd_lt_natAdd {a b : ℕ} (i : Fin a) (j : Fin b) : Fin.castAdd b i < Fin.natAdd a j := by
  rw [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega

/-- `crossPerm σ` is a matching of all points. -/
private theorem crossPerm_mem {a b : ℕ} (σ : Fin a ≃ Fin b) : crossPerm σ ∈ matchings fun _ => true := by
  refine mem_matchings.mpr ⟨fun x => ?_, fun x => ⟨fun _ => rfl, fun _ => ?_⟩⟩
  · induction x using Fin.addCases with
    | left i => rw [crossPerm_castAdd, crossPerm_natAdd, Equiv.symm_apply_apply]
    | right j => rw [crossPerm_natAdd, crossPerm_castAdd, Equiv.apply_symm_apply]
  · induction x using Fin.addCases with
    | left i => rw [crossPerm_castAdd]; exact (castAdd_lt_natAdd i (σ i)).ne'
    | right j => rw [crossPerm_natAdd]; exact (castAdd_lt_natAdd (σ.symm j) j).ne

/-- The product over the pairs of `crossPerm σ`. -/
private theorem matchProd_crossPerm {a b : ℕ} (M : Fin (a + b) → Fin (a + b) → K) (σ : Fin a ≃ Fin b) :
    matchProd M (crossPerm σ) = ∏ i, M (Fin.castAdd b i) (Fin.natAdd a (σ i)) := by
  unfold matchProd
  rw [Fin.prod_univ_add]
  simp only [crossPerm_castAdd, crossPerm_natAdd]
  rw [Finset.prod_congr rfl fun i _ => ite_eq_left (castAdd_lt_natAdd i (σ i)),
    Finset.prod_congr rfl fun j _ => ite_eq_right (not_lt.mpr (castAdd_lt_natAdd (σ.symm j) j).le),
    Finset.prod_const_one, mul_one]

/-- Different bijections give different matchings. -/
private theorem crossPerm_injective {a b : ℕ} : Function.Injective (crossPerm (a := a) (b := b)) := by
  intro σ τ h
  refine Equiv.ext fun i => ?_
  have := congrArg (fun π : Equiv.Perm (Fin (a + b)) => π (Fin.castAdd b i)) h
  simp only [crossPerm_castAdd] at this
  exact Fin.natAdd_injective _ _ this

/-- A matching with a nonzero product pairs the two groups. -/
private theorem exists_crossPerm {a b : ℕ} {M : Fin (a + b) → Fin (a + b) → K}
    (h₁ : ∀ i j : Fin a, M (Fin.castAdd b i) (Fin.castAdd b j) = 0)
    (h₂ : ∀ i j : Fin b, M (Fin.natAdd a i) (Fin.natAdd a j) = 0) {τ : Equiv.Perm (Fin (a + b))}
    (hτ : τ ∈ matchings fun _ => true) (hne : matchProd M τ ≠ 0) : ∃ σ : Fin a ≃ Fin b, crossPerm σ = τ := by
  obtain ⟨h1, h2⟩ := mem_matchings.mp hτ
  have hfix : ∀ x, τ x ≠ x := fun x => (h2 x).mpr rfl
  -- the entries inside one group vanish
  have h₁' : ∀ x y : Fin (a + b), (x : ℕ) < a → (y : ℕ) < a → M x y = 0 := fun x y hx hy => by
    have := h₁ ⟨x, hx⟩ ⟨y, hy⟩
    rwa [show Fin.castAdd b ⟨x, hx⟩ = x from Fin.ext rfl, show Fin.castAdd b ⟨y, hy⟩ = y from Fin.ext rfl] at this
  have h₂' : ∀ x y : Fin (a + b), a ≤ (x : ℕ) → a ≤ (y : ℕ) → M x y = 0 := fun x y hx hy => by
    have := h₂ ⟨x - a, by omega⟩ ⟨y - a, by omega⟩
    rwa [show Fin.natAdd a ⟨x - a, by omega⟩ = x from Fin.ext (by simp; omega),
      show Fin.natAdd a ⟨y - a, by omega⟩ = y from Fin.ext (by simp; omega)] at this
  have hzero : ∀ y, y < τ y → ((y : ℕ) < a ↔ (τ y : ℕ) < a) → False := fun y hy hsame => by
    refine hne (Finset.prod_eq_zero (Finset.mem_univ y) ?_)
    rw [ite_eq_left hy]
    by_cases hya : (y : ℕ) < a
    · exact h₁' _ _ hya (hsame.mp hya)
    · exact h₂' _ _ (by omega) (by have := hsame.not.mp hya; omega)
  have hcross : ∀ x : Fin (a + b), ((x : ℕ) < a ↔ ¬ (τ x : ℕ) < a) := fun x => by
    rcases lt_or_gt_of_ne (hfix x) with hlt | hlt
    · have := hzero (τ x) (by rw [h1]; exact hlt)
      rw [h1] at this
      tauto
    · have := hzero x hlt
      tauto
  have hA : ∀ i : Fin a, a ≤ (τ (Fin.castAdd b i) : ℕ) := fun i => by
    have := (hcross (Fin.castAdd b i)).mp (by rw [Fin.val_castAdd]; exact i.isLt)
    omega
  have hB : ∀ j : Fin b, (τ (Fin.natAdd a j) : ℕ) < a := fun j => by
    by_contra h'
    exact ((hcross (Fin.natAdd a j)).mpr h') |>.not_ge (by rw [Fin.val_natAdd]; omega)
  have hA0 : ∀ i : Fin a, (τ (Fin.castAdd b i) : ℕ) - a < b := fun i => by
    have := hA i; have := (τ (Fin.castAdd b i)).isLt; omega
  have hA' : ∀ i : Fin a, Fin.natAdd a ⟨(τ (Fin.castAdd b i) : ℕ) - a, hA0 i⟩ = τ (Fin.castAdd b i) :=
    fun i => Fin.ext (by rw [Fin.val_natAdd, Fin.val_mk]; have := hA i; omega)
  have hB' : ∀ j : Fin b, Fin.castAdd b ⟨(τ (Fin.natAdd a j) : ℕ), hB j⟩ = τ (Fin.natAdd a j) :=
    fun j => Fin.ext rfl
  let σ : Fin a ≃ Fin b :=
    { toFun := fun i => ⟨(τ (Fin.castAdd b i) : ℕ) - a, hA0 i⟩
      invFun := fun j => ⟨(τ (Fin.natAdd a j) : ℕ), hB j⟩
      left_inv := fun i => Fin.ext (by
        change ((τ (Fin.natAdd a ⟨(τ (Fin.castAdd b i) : ℕ) - a, hA0 i⟩)) : ℕ) = i
        rw [hA', h1, Fin.val_castAdd])
      right_inv := fun j => Fin.ext (by
        change ((τ (Fin.castAdd b ⟨(τ (Fin.natAdd a j) : ℕ), hB j⟩)) : ℕ) - a = j
        rw [hB', h1, Fin.val_natAdd]
        omega) }
  refine ⟨σ, Equiv.ext fun x => ?_⟩
  induction x using Fin.addCases with
  | left i => rw [crossPerm_castAdd]; exact hA' i
  | right j => rw [crossPerm_natAdd]; exact hB' j

/-- **Bipartite hafnians are sums over bijections.** If a matrix vanishes on the pairs of points among the first `a`
points and on the pairs among the last `b` points, its hafnian is the sum, over the bijections `σ` between the two
groups, of `∏ᵢ M(i, a + σ i)`. -/
theorem haf_bipartite {a b : ℕ} (M : Fin (a + b) → Fin (a + b) → K)
    (h₁ : ∀ i j : Fin a, M (Fin.castAdd b i) (Fin.castAdd b j) = 0)
    (h₂ : ∀ i j : Fin b, M (Fin.natAdd a i) (Fin.natAdd a j) = 0) :
    haf M (fun _ => true) = ∑ σ : Fin a ≃ Fin b, ∏ i, M (Fin.castAdd b i) (Fin.natAdd a (σ i)) := by
  -- the hafnian of the symmetrized matrix
  have hsym : ∀ i j, (fun i j => if i < j then M i j else M j i) i j =
      (fun i j => if i < j then M i j else M j i) j i := fun i j => by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, not_lt.mpr h.le]
    · rfl
    · simp [h, not_lt.mpr h.le]
  have hlt : ∀ i j, i < j → M i j = (fun i j => if i < j then M i j else M j i) i j :=
    fun i j h => (ite_eq_left h).symm
  rw [haf_congr_lt hlt, haf_eq_sum hsym]
  have hprod : ∀ τ : Equiv.Perm (Fin (a + b)),
      matchProd (fun i j => if i < j then M i j else M j i) τ = matchProd M τ := fun τ =>
    Finset.prod_congr rfl fun x _ => by
      by_cases h : x < τ x
      · rw [ite_eq_left h, ite_eq_left h]
        exact ite_eq_left h
      · rw [ite_eq_right h, ite_eq_right h]
  rw [Finset.sum_congr rfl fun τ _ => hprod τ]
  refine (Finset.sum_bij_ne_zero (fun σ _ _ => crossPerm σ) (fun σ _ _ => crossPerm_mem σ)
    (fun σ₁ _ _ σ₂ _ _ h => crossPerm_injective h) (fun τ hτ hne => ?_)
    fun σ _ _ => (matchProd_crossPerm M σ).symm).symm
  obtain ⟨σ, rfl⟩ := exists_crossPerm h₁ h₂ hτ hne
  exact ⟨σ, Finset.mem_univ _, by rwa [← matchProd_crossPerm], rfl⟩

variable [Algebra ℚ K]

/-- The coefficient of `x_iᵉ x_jᵉ'` in the top pair function `topPair` of a point `i` with the index `a` and a point
`j > i` with the index `b`. -/
def pairTop (p q : K) (a b : ℕ) (e e' : ℤ) : K :=
  algebraMap ℚ K (((a - 1).factorial * (b - 1).factorial * (a + b - 1) : ℕ) : ℚ)⁻¹ * -p * (-q) ^ (a + b - 2) *
    pairCoeff (a - 1) (b - 1) e e'

/-- The rational structure of the series rings, through the constants. -/
abbrev _root_.VertexAlgebraTools.Ser.algebraRat (n : ℕ) : Algebra ℚ (Ser K n) :=
    ((Ser.const K n).comp (algebraMap ℚ K)).toAlgebra

attribute [local instance] Ser.algebraRat

/-- **The coefficients of the top part.** For points `0, …, a - 1` with exponents `≥ 0` and points `a, …, a + b - 1`
with exponents `< 0`, only the bijections between the two groups contribute to the coefficient of `topFam`. -/
theorem _root_.VertexAlgebraTools.Ser.coeff_topFam {a b : ℕ} (p q : K) (s : Fin (a + b) → ℕ) (hs : ∀ i, s i ≠ 0)
    (e : Fin (a + b) → ℤ)
    (he₁ : ∀ i : Fin a, 0 ≤ e (Fin.castAdd b i)) (he₂ : ∀ i : Fin b, e (Fin.natAdd a i) < 0) :
    Ser.coeff (topFam Ser.D Ser.invSq (Ser.const K _ p) (Ser.const K _ q) s) e =
      ∑ σ : Fin a ≃ Fin b, ∏ i, pairTop p q (s (Fin.castAdd b i)) (s (Fin.natAdd a (σ i)))
        (e (Fin.castAdd b i)) (e (Fin.natAdd a (σ i))) := by
  -- the scalar factors of the top pair functions
  set w : Fin (a + b) → Fin (a + b) → K := fun i j =>
    algebraMap ℚ K (((s i - 1).factorial * (s j - 1).factorial * (s i + s j - 1) : ℕ) : ℚ)⁻¹ * -p *
      (-q) ^ (s i + s j - 2) with hw
  have hχ : (fun i => decide (s i ≠ 0)) = fun _ => true := funext fun i => by simp [hs i]
  have htop : topPair Ser.D Ser.invSq (Ser.const K _ p) (Ser.const K _ q) s = fun i j =>
      Ser.const K (a + b) (w i j) * (Ser.D i)^[s i - 1] ((Ser.D j)^[s j - 1] (Ser.invSq i j)) := by
    funext i j
    simp only [topPair, hw, map_mul, map_neg, map_pow]
    rfl
  have h1 := Ser.coeff_haf_pairs w (fun i => s i - 1) (fun _ => true) (fun _ => 0) e
  simp only [ite_true, Finset.prod_const_one, one_mul] at h1
  unfold topFam
  rw [hχ, htop, h1, haf_bipartite]
  · rfl
  · intro i j
    unfold pairCoeff
    rw [ite_eq_right fun h' => by have := he₁ j; omega, mul_zero]
  · intro i j
    unfold pairCoeff
    rw [ite_eq_right fun h' => by have := he₂ i; omega, mul_zero]

/-- **The top coefficients of the Wick powers.** Let the points `0, …, a - 1` carry exponents `≥ 0` and the points
`a, …, a + b - 1` exponents `< 0`, let all indices `sᵢ` be nonzero and `μ(s) = 2k`. The coefficient of `nilPow k s`
is `k!` times the sum, over the bijections `σ` between the two groups, of the products of the pair coefficients
`pairTop`. -/
theorem _root_.VertexAlgebraTools.Ser.coeff_nilPow_top {a b k : ℕ} (p q : K) (s : Fin (a + b) → ℕ) (hs : ∀ i, s i ≠ 0)
    (hk : topWeight s = 2 * k) (e : Fin (a + b) → ℤ)
    (he₁ : ∀ i : Fin a, 0 ≤ e (Fin.castAdd b i)) (he₂ : ∀ i : Fin b, e (Fin.natAdd a i) < 0) :
    Ser.coeff (nilPow Ser.D Ser.invSq (Ser.const K _ p) (Ser.const K _ q) k s) e =
      (k.factorial : K) * ∑ σ : Fin a ≃ Fin b, ∏ i, pairTop p q (s (Fin.castAdd b i)) (s (Fin.natAdd a (σ i)))
        (e (Fin.castAdd b i)) (e (Fin.natAdd a (σ i))) := by
  rw [nilPow_eq_topFam (Ser.wickAxioms _ p q) Ser.invSq_comm hk, ← map_natCast (Ser.const K (a + b)),
    Ser.coeff_const_mul, Ser.coeff_topFam p q s hs e he₁ he₂]

end Series

end W1Infinity
