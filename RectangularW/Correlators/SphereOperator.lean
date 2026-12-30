module

public import RectangularW.Correlators.MiuraPower
public import VertexAlgebraTools.Series.RationalExpansions

import Mathlib.Tactic.Ring

/-!
# The matrix of differential operators for `n` points on the sphere

Let `ConfigRing n R` be the ring of rational functions of `x₀, …, x_{n-1}` with poles on the diagonals `xᵢ = xⱼ` and
coefficients in a commutative ring `R`, and let `I` be a finite set. For `ε₁, ε₃ ∈ R` the matrix of differential
operators

`𝒟ₙ = ∑_σ ∏_{cycles c of σ} w(c)`,

with rows and columns in `Iⁿ`, is a sum over the permutations `σ` of the `n` points. The weights of the cycles are

* `w(i) = -ε₃ ∂ᵢ` for a fixed point `i`,
* `w(i j) = (ε₁ε₃ P_{ij} + ε₁²)/(xᵢ - xⱼ)²` for the transposition of `i` and `j`,
* `w(c) = -ε₁^(ℓ-1) ε₃ P_c ∏_{i ∈ c} 1/(x_{c(i)} - xᵢ)` for a cycle `c` of length `ℓ ≥ 3`,

where `P_c` has the matrix elements `∏_{i ∈ c} δ(aᵢ, b_{c(i)})` and acts as the identity on the indices of the other
points. This is `sphereOperator ε₁ ε₃`. For example, `𝒟₂ = ε₃² ∂₀∂₁ + (ε₁ε₃ P₀₁ + ε₁²)/(x₀ - x₁)²`
(`sphereOperator_two`).

* `sphereCor ε₁ ε₃ λ s a b`: the coefficient of `∏ᵢ (-ε₃∂ᵢ)^{λ-sᵢ}` in the matrix element `(a, b)` of the power
  `𝒟ₙ^λ`, for every element `λ` of `R`, if `R` is a `ℚ`-algebra. It is a rational function of the `xᵢ` and a
  polynomial in `λ`. The power is defined by a binomial series, see `RectangularW.Correlators.MiuraPower`. Here
  `-ε₃∂ᵢ` is a formal symbol with the rule `(-ε₃∂ᵢ) ∘ g = g ∘ (-ε₃∂ᵢ) - ε₃ ∂ᵢ(g)` for functions `g`. So the
  coefficients are also defined if `ε₃` is zero or a zero divisor, where the operator does not determine them.
* `sphereOperator_pow`: for a natural number `L`, the `L`-th power of the matrix `𝒟ₙ` is

  `(𝒟ₙ^L)_{ab} = ∑_{0 ≤ s₀, …, s_{n-1} ≤ L} sphereCor ε₁ ε₃ L s a b · ∏ᵢ (-ε₃∂ᵢ)^{L-sᵢ}`.

* `expand_sphereCor`: the expansion of `sphereCor` in the region `|x₀| < |x₁| < ⋯` is given by the same formula in the
  ring of iterated Laurent series (`serCor`).

*Proof of `sphereOperator_pow`.* Let `δᵢ = -ε₃∂ᵢ`. The Leibniz rule `δᵢ ∘ g = g ∘ δᵢ + δᵢ(g)` for functions `g` gives
the composition of `δᵢ` with a sum `∑ₛ G_s ∏ⱼ δⱼ^{Mⱼ-sⱼ}`. The result is again such a sum, with `Mᵢ + 1` instead of `Mᵢ`
and with the coefficients `G_s + δᵢ(G_{s-eᵢ})`, where `eᵢ` is the unit vector. This rule defines `miuraOp`.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools Equiv
open Ser

/-! ### Sums of monomials in the derivatives -/

section Sums

variable {n : ℕ} {A E : Type*} [CommRing A] [Ring E]

/-- The exponents `s` with `sᵢ ≤ Mᵢ`. -/
private def box (M : Fin n → ℕ) : Finset (Fin n → ℕ) := Fintype.piFinset fun i => Finset.range (M i + 1)

private theorem mem_box {M s : Fin n → ℕ} : s ∈ box M ↔ ∀ i, s i ≤ M i := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]

/-- The operator `∑ₛ G_s ∂^{M-s}`, where `m` maps functions to multiplication operators and `pw k` stands for `∂ᵏ`. -/
private def opSum (m : A →+* E) (pw : (Fin n → ℕ) → E) (M : Fin n → ℕ) (G : (Fin n → ℕ) → A) : E :=
  ∑ s ∈ box M, m (G s) * pw fun i => M i - s i

/-- The family `G` vanishes outside of the box. -/
private def SuppIn (M : Fin n → ℕ) (G : (Fin n → ℕ) → A) : Prop := ∀ s, s ∉ box M → G s = 0

private theorem le_update_succ (M : Fin n → ℕ) (i j : Fin n) : M j ≤ Function.update M i (M i + 1) j := by
  by_cases hj : j = i
  · subst hj; rw [Function.update_self]; exact Nat.le_succ _
  · rw [Function.update_of_ne hj]

private theorem SuppIn.mono {M M' : Fin n → ℕ} (h : ∀ i, M i ≤ M' i) {G : (Fin n → ℕ) → A} (hG : SuppIn M G) :
    SuppIn M' G := fun s hs => hG s fun h1 => hs (mem_box.mpr fun i => (mem_box.mp h1 i).trans (h i))

private theorem SuppIn.lowerAt {M : Fin n → ℕ} {G : (Fin n → ℕ) → A} (hG : SuppIn M G) (i : Fin n) :
    SuppIn (Function.update M i (M i + 1)) (lowerAt i G) := fun s hs => by
  rw [lowerAt_apply]
  split_ifs with h
  · rfl
  · refine hG _ fun h1 => hs (mem_box.mpr fun j => ?_)
    have h2 := mem_box.mp h1 j
    by_cases hj : j = i
    · subst hj; rw [Function.update_self] at h2 ⊢; omega
    · rw [Function.update_of_ne hj] at h2 ⊢; exact h2

/-- Shift of the index of the point `i` by one. -/
private theorem sum_box_shift {N : Type*} [AddCommMonoid N] (M : Fin n → ℕ) (i : Fin n) {f : (Fin n → ℕ) → N}
    (hf : ∀ s, s i = 0 → f s = 0) : ∑ s ∈ box (Function.update M i (M i + 1)), f s =
      ∑ s ∈ box M, f (Function.update s i (s i + 1)) := by
  symm
  refine Finset.sum_bij_ne_zero (fun s _ _ => Function.update s i (s i + 1)) (fun s hs _ => ?_)
    (fun s _ _ t _ _ h => ?_) (fun s hs h => ?_) fun s _ _ => rfl
  · refine mem_box.mpr fun j => ?_
    by_cases hj : j = i
    · subst hj; rw [Function.update_self, Function.update_self]; exact Nat.succ_le_succ (mem_box.mp hs j)
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]; exact mem_box.mp hs j
  · funext j
    have hj := congrFun h j
    by_cases hij : j = i
    · subst hij; simpa using hj
    · rw [Function.update_of_ne hij, Function.update_of_ne hij] at hj; exact hj
  · have h0 : s i ≠ 0 := fun h0 => h (hf s h0)
    have h1 : Function.update (Function.update s i (s i - 1)) i (Function.update s i (s i - 1) i + 1) = s := by
      rw [Function.update_self, Function.update_idem, Nat.sub_add_cancel (Nat.pos_of_ne_zero h0),
        Function.update_eq_self]
    refine ⟨Function.update s i (s i - 1), mem_box.mpr fun j => ?_, by rw [h1]; exact h, h1⟩
    have h2 := mem_box.mp hs j
    by_cases hj : j = i
    · subst hj; rw [Function.update_self] at h2 ⊢; omega
    · rw [Function.update_of_ne hj] at h2 ⊢; exact h2

/-- Without a derivative the exponent of the point `i` and its bound are raised by one. -/
private theorem opSum_lowerAt (m : A →+* E) (pw : (Fin n → ℕ) → E) (M : Fin n → ℕ) (i : Fin n) (G : (Fin n → ℕ) → A) :
    opSum m pw (Function.update M i (M i + 1)) (lowerAt i G) = opSum m pw M G := by
  rw [opSum, sum_box_shift M i fun s hs => by rw [lowerAt_apply, ite_eq_left hs, map_zero, zero_mul], opSum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [lowerAt_apply, Function.update_self, ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel,
    Function.update_idem, Function.update_eq_self]
  congr 2
  funext j
  by_cases hj : j = i
  · subst hj; rw [Function.update_self, Function.update_self]; omega
  · rw [Function.update_of_ne hj, Function.update_of_ne hj]

variable {m : A →+* E} {pw : (Fin n → ℕ) → E} {der : Fin n → A →+ A} {q : A} {δ : Fin n → E}
  (hm : ∀ i g, δ i * m g = m g * δ i - m (q * der i g))
  (hpw : ∀ i k, pw (Function.update k i (k i + 1)) = δ i * pw k)
include hm hpw

/-- Composition with a derivative on the left. -/
private theorem opSum_derivAt {M : Fin n → ℕ} {G : (Fin n → ℕ) → A} (hG : SuppIn M G) (i : Fin n) :
    opSum m pw (Function.update M i (M i + 1)) (derivAt der q i G) = δ i * opSum m pw M G := by
  have h1 : opSum m pw (Function.update M i (M i + 1)) (derivAt der q i G) =
      opSum m pw (Function.update M i (M i + 1)) G -
        opSum m pw (Function.update M i (M i + 1)) (fun s => q * der i (lowerAt i G s)) := by
    rw [opSum, opSum, opSum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by rw [derivAt_apply, map_sub, sub_mul]
  have h2 : opSum m pw (Function.update M i (M i + 1)) G = ∑ s ∈ box M, m (G s) * (δ i * pw fun j => M j - s j) := by
    have hsub : box M ⊆ box (Function.update M i (M i + 1)) := fun s hs =>
      mem_box.mpr fun j => (mem_box.mp hs j).trans (le_update_succ M i j)
    rw [opSum, ← Finset.sum_subset hsub fun s _ hs => by rw [hG s hs, map_zero, zero_mul]]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [← hpw]
    congr 2
    funext j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, Function.update_self, Nat.succ_sub (mem_box.mp hs j)]
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
  have h3 : (fun s => q * der i (lowerAt i G s)) = lowerAt i fun s => q * der i (G s) := by
    funext s
    rw [lowerAt_apply, lowerAt_apply]
    split_ifs
    · rw [map_zero, mul_zero]
    · rfl
  rw [h1, h2, h3, opSum_lowerAt, opSum, opSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← sub_mul, hm]

/-- The steps at all points of a list. -/
private theorem opSum_steps (χ : Fin n → Bool) {M : Fin n → ℕ} {G : (Fin n → ℕ) → A} (hG : SuppIn M G) :
    ∀ l : List (Fin n), l.Nodup → SuppIn (fun i => if i ∈ l then M i + 1 else M i) (firstOrderSteps der q χ l G) ∧
      opSum m pw (fun i => if i ∈ l then M i + 1 else M i) (firstOrderSteps der q χ l G) =
        (l.map fun i => if χ i then 1 else δ i).prod * opSum m pw M G
  | [], _ => by
    simp only [List.not_mem_nil, ite_false, List.map_nil, List.prod_nil, one_mul]
    exact ⟨hG, rfl⟩
  | i :: l, hl => by
    have hi := (List.nodup_cons.mp hl).1
    obtain ⟨h1, h2⟩ := opSum_steps χ hG l (List.nodup_cons.mp hl).2
    have h3 : (fun j => if j ∈ i :: l then M j + 1 else M j) =
        Function.update (fun j => if j ∈ l then M j + 1 else M j) i ((if i ∈ l then M i + 1 else M i) + 1) := by
      funext j
      by_cases hj : j = i
      · subst hj; rw [Function.update_self, ite_eq_left List.mem_cons_self, ite_eq_right hi]
      · rw [Function.update_of_ne hj]; simp only [List.mem_cons, hj, false_or]
    rw [h3, firstOrderSteps_cons, List.map_cons, List.prod_cons, mul_assoc, ← h2]
    unfold firstOrderStepAt
    cases χ i with
    | true =>
      simp only [ite_true, one_mul]
      exact ⟨h1.lowerAt i, opSum_lowerAt m pw _ i _⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      refine ⟨fun s hs => ?_, opSum_derivAt hm hpw h1 i⟩
      rw [derivAt_apply, h1.lowerAt i s hs, h1.mono (le_update_succ _ i) s hs, map_zero, mul_zero, sub_zero]

end Sums

/-! ### The coefficients of the powers -/

section Coefficients

variable {R I : Type*} [CommRing R] [DecidableEq I] {n : ℕ}

variable [Algebra ℚ R] [Fintype I]

/-- **The coefficients of the power `𝒟ₙ^λ`** as rational functions: `sphereCor ε₁ ε₃ λ s a b` is the coefficient of
`∏ᵢ (-ε₃∂ᵢ)^{λ-sᵢ}` in the matrix element `(a, b)`. -/
def sphereCor (ε₁ ε₃ lam : R) (s : Fin n → ℕ) (a b : Fin n → I) : ConfigRing n R :=
  miuraPow (algebraMap R (ConfigRing n R)) ratDeriv (fun i j => ConfigRing.invDiff0 j i) (algebraMap R _ ε₁)
    (algebraMap R _ ε₃) lam s a b

/-- The coefficients of the power `𝒟ₙ^λ` in the ring of iterated Laurent series. -/
def serCor (ε₁ ε₃ lam : R) (s : Fin n → ℕ) (a b : Fin n → I) : Ser R n :=
  miuraPow (const R n) D (propagator R) (const R n ε₁) (const R n ε₃) lam s a b

/-- The expansion of the coefficients in the region `|x₀| < |x₁| < ⋯`. -/
theorem expand_sphereCor (ε₁ ε₃ lam : R) (s : Fin n → ℕ) (a b : Fin n → I) :
    expand R n (sphereCor ε₁ ε₃ lam s a b) = serCor ε₁ ε₃ lam s a b := by
  rw [sphereCor, map_miuraPow (expand R n) expand_ratDeriv (RingHom.id R) (algebraMap R _) (const R n)
    (fun r => expand_algebraMap r), expand_algebraMap, expand_algebraMap]
  simp only [expand_invDiff0]
  rfl

/-- Change of the base ring. -/
theorem map_serCor {R' : Type*} [CommRing R'] [Algebra ℚ R'] (f : R →+* R') (ε₁ ε₃ lam : R) (s : Fin n → ℕ)
    (a b : Fin n → I) : Ser.map f n (serCor ε₁ ε₃ lam s a b) = serCor (f ε₁) (f ε₃) (f lam) s a b := by
  rw [serCor, map_miuraPow (Ser.map f n) (der' := D) (fun i x => map_D f i x) f (const R n) (const R' n)
    (fun r => Ser.map_const f n r), Ser.map_const, Ser.map_const]
  simp only [propagator, map_dInv]
  rfl

end Coefficients

/-! ### The matrix of differential operators -/

section Operator

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The operator `-ε₃ ∂ᵢ` on rational functions. -/
def scaledDeriv (ε₃ : R) (i : Fin n) : Module.End R (ConfigRing n R) := -(ε₃ • (ConfigRing.pderiv i).toLinearMap)

/-- The operator `∏ᵢ (-ε₃ ∂ᵢ)^{kᵢ}` on rational functions. -/
def derivMonomial (ε₃ : R) (k : Fin n → ℕ) : Module.End R (ConfigRing n R) :=
  ((List.finRange n).map fun i => scaledDeriv ε₃ i ^ k i).prod

/-- The operators `-ε₃ ∂ᵢ` commute. -/
theorem scaledDeriv_comm (ε₃ : R) (i j : Fin n) : Commute (scaledDeriv ε₃ i) (scaledDeriv ε₃ j) :=
  have h : Commute (ConfigRing.pderiv (𝕜 := R) i).toLinearMap (ConfigRing.pderiv (𝕜 := R) j).toLinearMap :=
    LinearMap.ext (ConfigRing.pderiv_comm i j)
  ((h.smul_left ε₃).smul_right ε₃).neg_left.neg_right

/-- One more derivative at the point `i`. -/
theorem derivMonomial_update (ε₃ : R) (i : Fin n) (k : Fin n → ℕ) :
    derivMonomial ε₃ (Function.update k i (k i + 1)) = scaledDeriv ε₃ i * derivMonomial ε₃ k := by
  have key : ∀ l : List (Fin n), l.Nodup →
      (l.map fun j => scaledDeriv ε₃ j ^ Function.update k i (k i + 1) j).prod =
        (if i ∈ l then scaledDeriv ε₃ i else 1) * (l.map fun j => scaledDeriv ε₃ j ^ k j).prod := fun l => by
    induction l with
    | nil => simp
    | cons j l ih =>
      intro hl
      obtain ⟨hj, hl⟩ := List.nodup_cons.mp hl
      rw [List.map_cons, List.prod_cons, ih hl, List.map_cons, List.prod_cons]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_right hj, ite_eq_left List.mem_cons_self, Function.update_self, one_mul, pow_succ', mul_assoc]
      · rw [Function.update_of_ne (Ne.symm hij)]
        by_cases hi : i ∈ l
        · rw [ite_eq_left hi, ite_eq_left (List.mem_cons_of_mem _ hi), ← mul_assoc, ← mul_assoc,
            ((scaledDeriv_comm ε₃ j i).pow_left (k j)).eq]
        · rw [ite_eq_right hi, ite_eq_right (fun h => (List.mem_cons.mp h).elim hij hi), one_mul, one_mul]
  rw [derivMonomial, key _ (List.nodup_finRange n), ite_eq_left (List.mem_finRange i), derivMonomial]

variable {I : Type*} [DecidableEq I]

/-- **The matrix of differential operators `𝒟ₙ`** with rows and columns in `Iⁿ`: the matrix element `(a, b)` is the sum
over the permutations `σ` of the `n` points of the rational function `permMatrix ε₁ ε₃ q a b σ`, with
`q(i, j) = 1/(xⱼ - xᵢ)`, times the product of the operators `-ε₃∂ᵢ` for the fixed points `i` of `σ`. -/
def sphereOperator (ε₁ ε₃ : R) : Matrix (Fin n → I) (Fin n → I) (Module.End R (ConfigRing n R)) := fun a b =>
  ∑ σ : Perm (Fin n), Algebra.lmul R (ConfigRing n R)
    (permMatrix (algebraMap R _ ε₁) (algebraMap R _ ε₃) (fun i j => ConfigRing.invDiff0 j i) a b σ) *
      derivMonomial ε₃ fun i => if σ i = i then 1 else 0

/-- **Two points**: `𝒟₂ = (-ε₃∂₀)(-ε₃∂₁) + (ε₁ε₃ P₀₁ + ε₁²)/(x₀ - x₁)²`. -/
theorem sphereOperator_two (ε₁ ε₃ : R) (a b : Fin 2 → I) : sphereOperator ε₁ ε₃ a b =
    (if a = b then scaledDeriv ε₃ 0 * scaledDeriv ε₃ 1 else 0) + Algebra.lmul R (ConfigRing 2 R)
      ((ε₁ * ε₃ * (dl R (a 0) (b 1) * dl R (a 1) (b 0)) + ε₁ ^ 2 * (dl R (a 0) (b 0) * dl R (a 1) (b 1))) •
        ConfigRing.invDiff0 0 1 ^ 2) := by
  have h1 : (Finset.univ : Finset (Perm (Fin 2))) = {1, swap 0 1} := by decide
  have h2 : (1 : Perm (Fin 2)) ≠ swap 0 1 := by decide
  have h3 : ∀ i : Fin 2, swap 0 1 i ≠ i := by decide
  have h4 : derivMonomial ε₃ (fun i => if (1 : Perm (Fin 2)) i = i then 1 else 0) =
      scaledDeriv ε₃ 0 * scaledDeriv ε₃ 1 := by
    simp [derivMonomial, List.finRange_succ]
  have h5 : derivMonomial ε₃ (fun i => if swap (0 : Fin 2) 1 i = i then 1 else 0) = 1 := by
    simp [derivMonomial, h3]
  rw [sphereOperator, h1, Finset.sum_pair h2, h4, h5, mul_one, permMatrix_one]
  congr 1
  · split_ifs
    · rw [map_one, one_mul]
    · rw [map_zero, zero_mul]
  · congr 1
    rw [permMatrix, permWeight_of_isCycle _ _ _ _ _ _ (Perm.isCycle_swap (by decide)),
      cycleWeight_swap _ _ _ _ _ _ (fun i j => ConfigRing.invDiff0_swap j i) (by decide),
      Finset.prod_eq_one fun i _ => ite_eq_right (h3 i), ConfigRing.invDiff0_swap 0 1, Algebra.smul_def]
    simp only [map_add, map_mul, map_pow, map_dl]
    ring

variable [Fintype I]

/-- The coefficients of the power vanish outside of the box, and they are the coefficients of the power of the
matrix. -/
private theorem sphereOperator_pow_aux (ε₁ ε₃ : R) (L : ℕ) (b : Fin n → I) : ∀ a,
    SuppIn (fun _ => L) (fun s => (miuraOp ratDeriv (fun i j => ConfigRing.invDiff0 j i)
      (algebraMap R (ConfigRing n R) ε₁) (algebraMap R _ ε₃) ^ L) (unitMatrix b) s a) ∧
    (sphereOperator ε₁ ε₃ ^ L) a b = opSum (Algebra.lmul R (ConfigRing n R)).toRingHom (derivMonomial ε₃) (fun _ => L)
      (fun s => (miuraOp ratDeriv (fun i j => ConfigRing.invDiff0 j i) (algebraMap R _ ε₁) (algebraMap R _ ε₃) ^ L)
        (unitMatrix b) s a) := by
  let m := (Algebra.lmul R (ConfigRing n R)).toRingHom
  let W := miuraOp (I := I) ratDeriv (fun i j => ConfigRing.invDiff0 j i) (algebraMap R (ConfigRing n R) ε₁)
    (algebraMap R _ ε₃)
  induction L with
  | zero =>
    intro a
    have hbox : ∀ s : Fin n → ℕ, s ∈ box (fun _ : Fin n => 0) ↔ s = 0 := fun s => by
      rw [mem_box, funext_iff]; exact forall_congr' fun i => Nat.le_zero
    refine ⟨fun s hs => ite_eq_right fun h => hs ((hbox s).mpr h), ?_⟩
    rw [opSum, Finset.sum_eq_single 0 (fun s hs h => absurd ((hbox s).mp hs) h) fun h => absurd ((hbox 0).mpr rfl) h,
      pow_zero, Matrix.one_apply]
    have h1 : derivMonomial ε₃ (fun i => 0 - (0 : Fin n → ℕ) i) = 1 := by
      simp only [derivMonomial, Pi.zero_apply, Nat.sub_self, pow_zero, List.map_const', List.prod_replicate, one_pow]
    have h2 : (W ^ 0) (unitMatrix b) 0 a = if a = b then 1 else 0 := (ite_eq_left rfl).trans (prod_dl a b)
    rw [h1, h2, mul_one]
    split_ifs
    · exact (map_one m).symm
    · exact (map_zero m).symm
  | succ L ih =>
    intro a
    let c : Perm (Fin n) → (Fin n → I) → ConfigRing n R := fun σ e =>
      permMatrix (algebraMap R _ ε₁) (algebraMap R _ ε₃) (fun i j => ConfigRing.invDiff0 j i) a e σ
    let H : Perm (Fin n) → (Fin n → I) → (Fin n → ℕ) → ConfigRing n R := fun σ e =>
      firstOrderSteps ratDeriv (algebraMap R _ ε₃) (movedPoints σ) (List.finRange n) fun s => (W ^ L) (unitMatrix b) s e
    have h0 : (fun s => (W ^ (L + 1)) (unitMatrix b) s a) = fun s => ∑ σ, ∑ e, c σ e * H σ e s := by
      rw [pow_succ']; rfl
    -- the Leibniz rule
    have hm : ∀ i g, scaledDeriv ε₃ i * m g = m g * scaledDeriv ε₃ i - m (algebraMap R _ ε₃ * ratDeriv i g) :=
      fun i g => LinearMap.ext fun x => by
        change -(ε₃ • ConfigRing.pderiv i (g * x)) =
          g * -(ε₃ • ConfigRing.pderiv i x) - algebraMap R _ ε₃ * ConfigRing.pderiv i g * x
        rw [(ConfigRing.pderiv i).leibniz, Algebra.smul_def, Algebra.smul_def]
        ring
    -- the term of one permutation
    have hstep : ∀ σ e, SuppIn (fun _ => L + 1) (H σ e) ∧ opSum m (derivMonomial ε₃) (fun _ => L + 1) (H σ e) =
        derivMonomial ε₃ (fun i => if σ i = i then 1 else 0) * (sphereOperator ε₁ ε₃ ^ L) e b := fun σ e => by
      have h := opSum_steps hm (derivMonomial_update ε₃) (movedPoints σ) (ih e).1 _ (List.nodup_finRange n)
      simp only [List.mem_finRange, ite_true] at h
      rw [(ih e).2]
      refine ⟨h.1, h.2.trans (congrArg (fun l => List.prod l * _) (List.map_congr_left fun i _ => ?_))⟩
      by_cases hi : σ i = i <;> simp [movedPoints, hi]
    refine ⟨h0 ▸ fun s hs => Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun e _ => by
      rw [(hstep σ e).1 s hs, mul_zero], ?_⟩
    rw [h0, pow_succ', Matrix.mul_apply, opSum]
    simp only [map_sum, map_mul, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [sphereOperator, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.mul_sum, mul_assoc]
    exact congrArg (fun F => m (c σ e) * F) (hstep σ e).2.symm

variable [Algebra ℚ R]

/-- **The powers of the matrix of differential operators.** For a natural number `L` the matrix element `(a, b)` of
`𝒟ₙ^L` is the sum over all `s` with `0 ≤ sᵢ ≤ L` of the rational function `sphereCor ε₁ ε₃ L s a b` times
`∏ᵢ (-ε₃∂ᵢ)^{L-sᵢ}`. -/
theorem sphereOperator_pow (ε₁ ε₃ : R) (L : ℕ) (a b : Fin n → I) : (sphereOperator ε₁ ε₃ ^ L) a b =
    ∑ s ∈ Fintype.piFinset fun _ : Fin n => Finset.range (L + 1),
      Algebra.lmul R (ConfigRing n R) (sphereCor ε₁ ε₃ (L : R) s a b) * derivMonomial ε₃ fun i => L - s i := by
  rw [(sphereOperator_pow_aux ε₁ ε₃ L b a).2, opSum, box]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [sphereCor, miuraPow_natCast]
  rfl

/-- The coefficients of `𝒟ₙ^L` with an index `sᵢ > L` vanish: every derivative occurs at most `L` times. -/
theorem sphereCor_natCast_eq_zero (ε₁ ε₃ : R) (L : ℕ) (s : Fin n → ℕ) (a b : Fin n → I) {i : Fin n} (hs : L < s i) :
    sphereCor ε₁ ε₃ (L : R) s a b = 0 := by
  rw [sphereCor, miuraPow_natCast]
  exact (sphereOperator_pow_aux ε₁ ε₃ L b a).1 s fun h => absurd (mem_box.mp h i) (not_le.mpr hs)

end Operator

end RectangularW
