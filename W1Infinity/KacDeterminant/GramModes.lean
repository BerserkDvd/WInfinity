module

public import W1Infinity.KacDeterminant.Gram
public import W1Infinity.Correlators.MiuraSeries

import VertexAlgebraTools.Correlators.Reconstruction
import W1Infinity.KacDeterminant.TopCoeff
import W1Infinity.Yangian.RationalModules

/-!
# The Gram matrix through correlators

The entries of the Gram matrix `gram` are vacuum coefficients `⟨0|(basis m)₍₂d₋₁₎(basis m')⟩` of iterated products.
This file writes them through the coefficients of the correlators of the composite Miura fields, which the library
computes by the Wick powers `nilPow` (`corFam_tgen`), uniformly in `λ = -ε₁ε₂ψ`.

* `modes_smul_fields`, `modes_iterate_T`, `modes_append`, `derivWord_eq_smul_modes`: products of modes are linear in
  the fields, `(Tʳb)₍ₘ₎ = (-1)^r r! C(m, r) b₍ₘ₋ᵣ₎`, two blocks of points act one after the other, and a word is a
  product of creation modes on the vacuum.
* `vacCoeff_prod_neg`: a creation mode of a vector of positive weight has no vacuum coefficient.
* `vacCoeff_prod_derivWord`: **the mode expansion.** The vacuum coefficient of `(Tʳ¹ g₁)₍₋₁₎ ⋯ (Tʳᵏ gₖ)₍₋₁₎|0⟩`, in
  the mode `N`, applied to `x`, is the sum over the annihilation modes `j₁, …, jₖ ≥ 0` with `∑ (jᵢ + 1) = N + 1` of
  the vacuum coefficients of the products of modes of the letters applied to `x`, the first letter acting first.
* `vacCoeff_modes_gen`: Over `K[X]` with `ε₁ = a`, `ε₂ = b`, `ψ = X`, the vacuum coefficient of a
  product of modes of the generators, times `(ab)ⁿ`, is `∑ₖ C(λ, k)` times a coefficient of `nilPow k` in `Ser K n`,
  with `λ = -abX`.
* `natDegree_genChoose_lam`, `coeff_genChoose_lam`: `C(λ, k)` has degree at most `k` in `X`, and the coefficient of
  `X^k` is `(-ab)^k/k!`.
* `vacCoeff_prod_derivWord_mul`: **the pairing of two words** `⟨0|(derivWord l)₍N₎ derivWord l'⟩`, times `(ab)ⁿ`, as a
  sum over the annihilation modes of the letters of `l` of the rational numbers `gramPref` times `∑ₖ C(λ, k)` times
  coefficients of `nilPow k`. The points carry the letters of `l'` in reversed order, with the exponents `r ≥ 0`, and
  then the letters of `l`, with negative exponents (`gramSpin`, `gramExp`).

*Proof.* The mode expansion is the Borcherds identity `(a₍₋₁₎y)₍N₎ = ∑ⱼ a₍₋₁₋ⱼ₎y₍N+j₎ + ∑ⱼ y₍N-1-j₎a₍ⱼ₎`, by induction
on the word; the first sum has no vacuum coefficient. The bridge is `coeff_cor` and `corFam_tgen` (the fields
`tgen = ab · gen`), with the coefficients of `nilPow` over `K[X]` mapped from `Ser K n` (`map_nilPow`). For the
pairing of two words, the word `l'` is `∏ r'!` times creation modes on the vacuum, the derivatives of the letters of
`l` are removed by `(Tʳb)₍ⱼ₎ = (-1)^r r! C(j, r) b₍ⱼ₋ᵣ₎`, and both blocks of modes together are one product of modes
on the vacuum.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools W1Infinity.Fock VertexSuperAlgebra

/-! ### Products of modes -/

section ModesLemmas

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]

/-- Constant multiples of the fields: `modes (cᵢ bᵢ) M v = (∏ cᵢ) modes b M v`. -/
theorem modes_smul_fields : ∀ {n : ℕ} (c : Fin n → R) (b : Fin n → V) (M : Fin n → ℤ) (v : V),
    modes (R := R) (fun i => c i • b i) M v = (∏ i, c i) • modes (R := R) b M v
  | 0, _, _, _, v => by rw [Finset.univ_eq_empty, Finset.prod_empty, one_smul]; rfl
  | n + 1, c, b, M, v => by
    have h := modes_smul_fields (Fin.tail c) (Fin.tail b) (Fin.tail M) (prod (𝕜 := R) (M 0) (b 0) v)
    change modes (R := R) (fun i => Fin.tail c i • Fin.tail b i) (Fin.tail M)
      (prod (𝕜 := R) (M 0) (c 0 • b 0) v) = _
    rw [map_smul, LinearMap.smul_apply, VertexAlgebraTools.modes_smul, h, smul_smul, Fin.prod_univ_succ]
    rfl

/-- Derivatives of the fields: `(Tʳb)₍ₘ₎ = (-1)^r r! C(m, r) b₍ₘ₋ᵣ₎` at every point. -/
theorem modes_iterate_T : ∀ {n : ℕ} (r : Fin n → ℕ) (b : Fin n → V) (M : Fin n → ℤ) (v : V),
    modes (R := R) (fun i => (T (𝕜 := R))^[r i] (b i)) M v =
      (∏ i, ((-1 : R) ^ r i * ((r i).factorial : R) * genChoose ((M i : ℤ) : R) (r i))) •
        modes (R := R) b (fun i => M i - r i) v
  | 0, _, _, _, v => by rw [Finset.univ_eq_empty, Finset.prod_empty, one_smul]; rfl
  | n + 1, r, b, M, v => by
    have h := modes_iterate_T (Fin.tail r) (Fin.tail b) (Fin.tail M)
      (prod (𝕜 := R) (M 0 - r 0) (b 0) v)
    change modes (R := R) (fun i => (T (𝕜 := R))^[Fin.tail r i] (Fin.tail b i)) (Fin.tail M)
      (prod (𝕜 := R) (M 0) ((T (𝕜 := R))^[r 0] (b 0)) v) = _
    rw [prod_iter_T_left, VertexAlgebraTools.modes_smul, h, smul_smul, Fin.prod_univ_succ]
    rfl

/-- `modes` of a tuple with one more point at the beginning: the first point acts first. -/
theorem modes_cons {n : ℕ} (x : V) (q : Fin n → V) (k : ℤ) (M : Fin n → ℤ) (v : V) :
    modes (R := R) (Fin.cons x q : Fin (n + 1) → V) (Fin.cons k M : Fin (n + 1) → ℤ) v =
      modes (R := R) q M (prod (𝕜 := R) k x v) := by
  rw [modes, Fin.tail_cons, Fin.tail_cons, Fin.cons_zero, Fin.cons_zero]

/-- `modes` of a tuple with one more point at the end: the last point acts last. -/
theorem modes_snoc : ∀ {n : ℕ} (b : Fin n → V) (c : V) (M : Fin n → ℤ) (k : ℤ) (v : V),
    modes (R := R) (Fin.snoc b c : Fin (n + 1) → V) (Fin.snoc M k : Fin (n + 1) → ℤ) v =
      prod (𝕜 := R) k c (modes (R := R) b M v)
  | 0, b, c, M, k, v => rfl
  | n + 1, b, c, M, k, v => by
    have hb : (Fin.snoc b c : Fin (n + 2) → V) = Fin.cons (b 0) (Fin.snoc (Fin.tail b) c) := by
      rw [Fin.cons_snoc_eq_snoc_cons, Fin.cons_self_tail]
    have hM : (Fin.snoc M k : Fin (n + 2) → ℤ) = Fin.cons (M 0) (Fin.snoc (Fin.tail M) k) := by
      rw [Fin.cons_snoc_eq_snoc_cons, Fin.cons_self_tail]
    rw [hb, hM, modes_cons, modes_snoc]
    rfl

/-- **`modes` of two blocks of points**: the points of the first block act first. -/
theorem modes_append {n : ℕ} (b : Fin n → V) (M : Fin n → ℤ) : ∀ {n' : ℕ} (b' : Fin n' → V)
    (M' : Fin n' → ℤ) (v : V),
    modes (R := R) (Fin.append b b') (Fin.append M M') v = modes (R := R) b' M' (modes (R := R) b M v)
  | 0, b', M', v => by
    rw [Fin.append_right_nil b b' rfl, Fin.append_right_nil M M' rfl]
    rfl
  | n' + 1, b', M', v => by
    rw [← Fin.snoc_init_self b', ← Fin.snoc_init_self M', Fin.append_snoc, Fin.append_snoc, modes_snoc,
      modes_snoc, modes_append]

variable (R) in
/-- **A word as a product of creation modes on the vacuum**: `derivWord l` is `∏ rᵢ!` times
`g_{s₀}₍₋₁₋ᵣ₀₎ ⋯ g_{s_{k-1}}₍₋₁₋ᵣ_{k-1}₎|0⟩` for the letters `(sᵢ, rᵢ)` of `l`. The last letter acts first, so the
point `i` carries the letter `k - 1 - i`. -/
theorem derivWord_eq_smul_modes (g : ℕ → V) : ∀ l : List (ℕ × ℕ),
    derivWord R g l = (wordFactorial l : R) • modes (R := R) (fun i : Fin l.length => g (l.get i.rev).1)
      (fun i => -1 - ((l.get i.rev).2 : ℤ)) (vac (𝕜 := R))
  | [] => by rw [derivWord_nil, wordFactorial, List.map_nil, List.prod_nil, Nat.cast_one, one_smul]; rfl
  | p :: l => by
    -- the first letter is the last point
    have hb : (fun i : Fin (l.length + 1) => g ((p :: l).get i.rev).1) =
        Fin.snoc (fun i : Fin l.length => g (l.get i.rev).1) (g p.1) := by
      refine _root_.funext fun i => Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last, Fin.rev_last]
        rfl
      · rw [Fin.snoc_castSucc, Fin.rev_castSucc]
        rfl
    have hM : (fun i : Fin (l.length + 1) => -1 - (((p :: l).get i.rev).2 : ℤ)) =
        Fin.snoc (fun i : Fin l.length => -1 - ((l.get i.rev).2 : ℤ)) (-1 - (p.2 : ℤ)) := by
      refine _root_.funext fun i => Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last, Fin.rev_last]
        rfl
      · rw [Fin.snoc_castSucc, Fin.rev_castSucc]
        rfl
    rw [derivWord_cons, prod_neg_one_iter_T, derivWord_eq_smul_modes g l, map_smul, smul_smul, ← modes_snoc,
      ← hb, ← hM]
    congr 1
    simp [wordFactorial]

end ModesLemmas

namespace W1Inf

open GeneratingFunctions Polynomial

/-! ### The mode expansion -/

section Modes

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ : R}

/-- A creation mode of a vector of positive weight has no vacuum coefficient: `⟨0|a₍₋₁₋ⱼ₎y⟩ = 0`. -/
theorem vacCoeff_prod_neg {e : ℕ} {a : W1Inf R ε₁ ε₂ ψ} (ha : a ∈ wt R ε₁ ε₂ ψ e) (he : 1 ≤ e) (j : ℕ)
    (y : W1Inf R ε₁ ε₂ ψ) : vacCoeff R ε₁ ε₂ ψ (prod (𝕜 := R) (-1 - (j : ℤ)) a y) = 0 := by
  induction y using homogeneous_induction with
  | h0 => rw [map_zero, map_zero]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | hhom d y hy =>
    -- `a₍₋₁₋ⱼ₎y` has the positive weight `e + d + j`
    exact vacCoeff_of_wt (d := (e : ℤ) + d - (-1 - (j : ℤ)) - 1) (by omega) (prod_mem_wt ha hy _)

/-- **The mode expansion of the pairing.** For a word `l` and `B > N + 1`, the vacuum coefficient of
`(derivWord l)₍N₎ x` is the sum, over the annihilation modes `jᵢ < B` with `∑ (jᵢ + 1) = N + 1`, of the vacuum
coefficients of the products of the modes `(Tʳⁱ gᵢ)₍ⱼᵢ₎` applied to `x`, the first letter acting first. -/
theorem vacCoeff_prod_derivWord (l : List (ℕ × ℕ)) (N : ℤ) (B : ℕ) (hB : N + 1 < B)
    (x : W1Inf R ε₁ ε₂ ψ) :
    vacCoeff R ε₁ ε₂ ψ (prod (𝕜 := R) N (derivWord R (gen ε₁ ε₂ ψ) l) x) =
      ∑ j : Fin l.length → Fin B,
        if ∑ i, (((j i : ℕ) : ℤ) + 1) = N + 1 then
          vacCoeff R ε₁ ε₂ ψ (modes (R := R) (fun i => (T (𝕜 := R))^[(l.get i).2] (gen ε₁ ε₂ ψ (l.get i).1))
            (fun i => ((j i : ℕ) : ℤ)) x)
        else 0 := by
  induction l generalizing N x with
  | nil =>
    -- the vacuum has only the mode `-1`; the sum has one term
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin ([] : List (ℕ × ℕ)).length → Fin B, ∀ j, j = j₀ :=
      ⟨Fin.elim0, fun j => _root_.funext fun i => Fin.elim0 i⟩
    have he : (Finset.univ : Finset (Fin ([] : List (ℕ × ℕ)).length)) = ∅ :=
      Finset.univ_eq_empty_iff.mpr ⟨fun i => Fin.elim0 i⟩
    rw [derivWord_nil, Fintype.sum_eq_single j₀ fun j hj => absurd (hj₀ j) hj, he, Finset.sum_empty]
    by_cases hN : N = -1
    · subst hN
      rw [vac_neg_one, ite_eq_left (by norm_num)]
      rfl
    · rw [vac_prod_ne N x hN, map_zero, ite_eq_right (by omega)]
  | cons p l ih =>
    rw [derivWord_cons]
    set a := (T (𝕜 := R))^[p.2] (gen ε₁ ε₂ ψ p.1) with ha_def
    set y := derivWord R (gen ε₁ ε₂ ψ) l
    have ha : a ∈ wt R ε₁ ε₂ ψ ((p.1 + 1 + p.2 : ℕ) : ℤ) := by
      have h := RationalModules.iter_T_mem_wt p.2 (gen_mem_wt (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) p.1)
      push_cast
      exact h
    -- the Borcherds identity for the normal ordered product `a₍₋₁₎y`
    have hfin : ∃ M : ℕ, ∀ j : ℕ, M ≤ j → prod (𝕜 := R) (-1 - (j : ℤ)) a (prod (𝕜 := R) (N + j) y x) +
        Parity.koszulSign R Parity.even Parity.even • prod (𝕜 := R) (N - 1 - j) y (prod (𝕜 := R) j a x) = 0 := by
      obtain ⟨M₁, h₁⟩ := truncation_nat (𝕜 := R) y x N
      obtain ⟨M₂, h₂⟩ := truncation_nat (𝕜 := R) a x 0
      refine ⟨max M₁ M₂, fun j hj => ?_⟩
      rw [h₁ j (le_of_max_le_left hj), map_zero, zero_add,
        show ((j : ℕ) : ℤ) = 0 + j by ring, h₂ j (le_of_max_le_right hj), map_zero, smul_zero]
    rw [borcherds_normal_order (𝕜 := R) x N (VertexAlgebra.proj_even_eq a) (VertexAlgebra.proj_even_eq y),
      map_finiteSum (vacCoeff R ε₁ ε₂ ψ) hfin]
    -- the creation part has no vacuum coefficient; the rest is the expansion of the shorter word
    have hterm : ∀ j : ℕ, vacCoeff R ε₁ ε₂ ψ (prod (𝕜 := R) (-1 - (j : ℤ)) a (prod (𝕜 := R) (N + j) y x) +
        Parity.koszulSign R Parity.even Parity.even • prod (𝕜 := R) (N - 1 - j) y (prod (𝕜 := R) j a x)) =
        ∑ j' : Fin l.length → Fin B, if ∑ i, (((j' i : ℕ) : ℤ) + 1) = N - 1 - j + 1 then
          vacCoeff R ε₁ ε₂ ψ (modes (R := R) (fun i => (T (𝕜 := R))^[(l.get i).2] (gen ε₁ ε₂ ψ (l.get i).1))
            (fun i => ((j' i : ℕ) : ℤ)) (prod (𝕜 := R) j a x)) else 0 := fun j => by
      rw [map_add, vacCoeff_prod_neg ha (by omega), zero_add, Parity.koszulSign_even_left, one_smul,
        ih (N - 1 - j) (by omega)]
    rw [finiteSum_congr hterm, finiteSum_eq_sum_range (N := B) fun j hj => Finset.sum_eq_zero fun j' _ =>
      ite_eq_right (fun h => by
        have : 0 ≤ ∑ i, (((j' i : ℕ) : ℤ) + 1) := Finset.sum_nonneg fun i _ => by positivity
        omega), ← Fin.sum_univ_eq_sum_range]
    -- split the annihilation modes into the first one and the others
    refine Eq.trans ?_ (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin B) _ _ fun q => rfl)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
    have hsum : ∑ i : Fin (p :: l).length, ((((Fin.cons j j' : Fin (l.length + 1) → Fin B) i : ℕ) : ℤ) + 1) =
        ((j : ℕ) : ℤ) + 1 + ∑ i, (((j' i : ℕ) : ℤ) + 1) := Fin.sum_univ_succ _
    rw [Fin.consEquiv_apply, hsum]
    by_cases hc : ∑ i, (((j' i : ℕ) : ℤ) + 1) = N - 1 - (j : ℕ) + 1
    · rw [ite_eq_left hc, ite_eq_left (by omega)]
      rfl
    · rw [ite_eq_right hc, ite_eq_right (by omega)]

end Modes

/-! ### Products of modes of the generators -/

section Bridge

variable {K : Type*} [CommRing K] [Algebra ℚ K] (a b : K)

/-- **Products of modes of the generators through the Wick powers.** Over `K[X]` with `ε₁ = a`, `ε₂ = b` and
`ψ = X`, the vacuum coefficient of `gen(sₙ₋₁)₍Mₙ₋₁₎ ⋯ gen(s₀)₍M₀₎|0⟩`, times `(ab)ⁿ`, is
`∑ₖ C(λ, k) · [coefficient of x^(-1-M) in nilPow k (s + 1)]` with `λ = -abX`. -/
theorem vacCoeff_modes_gen {n : ℕ} (s : Fin n → ℕ) (M : Fin n → ℤ) :
    vacCoeff K[X] (C a) (C b) X (modes (R := K[X]) (fun i => gen (C a) (C b) X (s i)) M (vac (𝕜 := K[X]))) *
        C (a * b) ^ n =
      ∑ k ∈ Finset.range (∑ i, (s i + 1) + 1), genChoose (lamOf (C a) (C b) (X : K[X])) k *
        C (Ser.coeff (nilPow Ser.D Ser.invSq (Ser.const K n (a * b)) (Ser.const K n (eps₃ a b)) k
          fun i => s i + 1) fun i => -1 - M i) := by
  -- the fields `tgen (s + 1) = ab · gen s` of the Miura operator
  have h1 : modes (R := K[X]) (fun i => tgen (C a) (C b) X (s i + 1)) M (vac (𝕜 := K[X])) =
      C (a * b) ^ n • modes (R := K[X]) (fun i => gen (C a) (C b) X (s i)) M (vac (𝕜 := K[X])) := by
    rw [show (fun i => tgen (C a) (C b) X (s i + 1)) = fun i => (fun _ => C a * C b) i • gen (C a) (C b) X (s i)
      from rfl, modes_smul_fields, Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_mul]
  rw [mul_comm, ← smul_eq_mul, ← map_smul, ← h1]
  -- the coefficient of the correlator of the fields `tgen`
  have h2 := coeff_cor (vacCoeff K[X] (C a) (C b) X) (fun i => tgen (C a) (C b) X (s i + 1)) (vac (𝕜 := K[X]))
    (fun i => -1 - M i)
  simp only [sub_sub_cancel] at h2
  rw [← h2]
  have h3 : cor (vacCoeff K[X] (C a) (C b) X) (fun i => tgen (C a) (C b) X (s i + 1)) (vac (𝕜 := K[X])) =
      serPow (C a) (C b) X (fun i => s i + 1) :=
    corFam_tgen (C a) (C b) X (fun i => s i + 1)
  rw [h3, serPow, wickPow, Ser.coeff_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  -- the Wick powers over `K[X]` are the images of those over `K`
  have h4 : nilPow Ser.D Ser.invSq (Ser.const K[X] n (C a * C b)) (Ser.const K[X] n (eps₃ (C a) (C b))) k
      (fun i => s i + 1) = Ser.map C n (nilPow Ser.D Ser.invSq (Ser.const K n (a * b))
        (Ser.const K n (eps₃ a b)) k fun i => s i + 1) := by
    rw [map_nilPow (Ser.map C n) (fun i g => Ser.map_D C i g)]
    simp only [Ser.map_invSq, Ser.map_const, map_mul, eps₃, map_sub, map_neg]
  rw [Ser.coeff_const_mul, h4, Ser.coeff_map]

omit [Algebra ℚ K] in
/-- The falling factorial `λ(λ - 1)⋯(λ - k + 1)` at `λ = -abX` has degree at most `k` in `X`, with the coefficient
`(-ab)^k` of `X^k`. -/
private theorem descPochhammer_eval_lam (k : ℕ) :
    ((descPochhammer K[X] k).eval (lamOf (C a) (C b) (X : K[X]))).natDegree ≤ k ∧
      ((descPochhammer K[X] k).eval (lamOf (C a) (C b) (X : K[X]))).coeff k = (-(a * b)) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    -- the factor `λ - k` is linear in `X`
    have hlin : lamOf (C a) (C b) (X : K[X]) - (k : K[X]) = C (-(a * b)) * X + C (-(k : K)) := by
      simp only [lamOf, map_neg, map_mul, map_natCast]
      ring
    have hdeg : (lamOf (C a) (C b) (X : K[X]) - (k : K[X])).natDegree ≤ 1 := by
      rw [hlin]; exact natDegree_linear_le
    rw [descPochhammer_succ_right, eval_mul, eval_sub, eval_X, eval_natCast]
    refine ⟨natDegree_mul_le.trans (add_le_add ih.1 hdeg), ?_⟩
    rw [coeff_mul_add_eq_of_natDegree_le ih.1 hdeg, ih.2, hlin, pow_succ]
    simp

/-- The binomial polynomial `C(λ, k)`, `λ = -abX`, has degree at most `k` in `X`. -/
theorem natDegree_genChoose_lam (k : ℕ) : (genChoose (lamOf (C a) (C b) (X : K[X])) k).natDegree ≤ k := by
  rw [genChoose, VertexAlgebraTools.invFact, Polynomial.algebraMap_apply]
  exact (natDegree_C_mul_le _ _).trans (descPochhammer_eval_lam a b k).1

/-- The coefficient of `X^k` in `C(λ, k)`, `λ = -abX`, is `(-ab)^k/k!`. -/
theorem coeff_genChoose_lam (k : ℕ) :
    (genChoose (lamOf (C a) (C b) (X : K[X])) k).coeff k = algebraMap ℚ K (k.factorial : ℚ)⁻¹ * (-(a * b)) ^ k := by
  rw [genChoose, VertexAlgebraTools.invFact, Polynomial.algebraMap_apply, coeff_C_mul,
    (descPochhammer_eval_lam a b k).2]

end Bridge

/-! ### The pairing of two words -/

/-- The spin indices `s` (the letter `∂^r u_{s+1}`) at the points of the pairing of the words `l` and `l'`: the
letters of `l'` in reversed order, then the letters of `l`. -/
def gramSpin (l l' : List (ℕ × ℕ)) : Fin (l'.length + l.length) → ℕ :=
  Fin.append (fun i => (l'.get i.rev).1) fun i => (l.get i).1

/-- The exponents at the points of the pairing of the words `l` and `l'`, for the annihilation modes `jᵢ` of the
letters of `l`: `r` at a letter `∂^r u` of `l'`, and `-1 - (jᵢ - rᵢ)` at the letter `i` of `l`. -/
def gramExp (l l' : List (ℕ × ℕ)) (j : Fin l.length → ℕ) : Fin (l'.length + l.length) → ℤ :=
  Fin.append (fun i => ((l'.get i.rev).2 : ℤ)) fun i => -1 - ((j i : ℤ) - (l.get i).2)

/-- The numerical factor of the pairing of the words `l` and `l'` for the annihilation modes `jᵢ`:
`∏ r'! · ∏ᵢ (-1)^{rᵢ} rᵢ! C(jᵢ, rᵢ)`. -/
def gramPref (l l' : List (ℕ × ℕ)) (j : Fin l.length → ℕ) : ℚ :=
  (wordFactorial l' : ℚ) * ∏ i, ((-1) ^ (l.get i).2 * ((l.get i).2.factorial : ℚ) * ((j i).choose (l.get i).2 : ℚ))

section Pairing

variable {K : Type*} [CommRing K] [Algebra ℚ K] (a b : K)

/-- **The pairing of two words through the Wick powers.** Over `K[X]` with `ε₁ = a`, `ε₂ = b` and `ψ = X`, the
vacuum coefficient of `(derivWord l)₍N₎(derivWord l')`, times `(ab)ⁿ` (`n` the number of letters), is the sum over
the annihilation modes `jᵢ < B` of the letters of `l` with `∑ (jᵢ + 1) = N + 1` of `gramPref` times
`∑ₖ C(λ, k)` times the coefficients of `nilPow k` at the spins `gramSpin + 1` and the exponents `gramExp`. -/
theorem vacCoeff_prod_derivWord_mul (l l' : List (ℕ × ℕ)) (N : ℤ) (B : ℕ) (hB : N + 1 < B) :
    vacCoeff K[X] (C a) (C b) X (prod (𝕜 := K[X]) N (derivWord K[X] (gen (C a) (C b) X) l)
        (derivWord K[X] (gen (C a) (C b) X) l')) * C (a * b) ^ (l'.length + l.length) =
      ∑ j : Fin l.length → Fin B, if ∑ i, (((j i : ℕ) : ℤ) + 1) = N + 1 then
        C (algebraMap ℚ K (gramPref l l' fun i => j i)) *
          ∑ k ∈ Finset.range (∑ i, (gramSpin l l' i + 1) + 1), genChoose (lamOf (C a) (C b) (X : K[X])) k *
            C (Ser.coeff (nilPow Ser.D Ser.invSq (Ser.const K _ (a * b)) (Ser.const K _ (eps₃ a b)) k
              fun i => gramSpin l l' i + 1) (gramExp l l' fun i => j i))
        else 0 := by
  rw [vacCoeff_prod_derivWord l N B hB, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ite_mul, zero_mul]
  refine if_congr Iff.rfl ?_ rfl
  -- the creation word on the vacuum, the derivatives of the annihilation letters, one product of modes
  have hg : Fin.append (fun i : Fin l'.length => gen (C a) (C b) X (l'.get i.rev).1)
      (fun i : Fin l.length => gen (C a) (C b) X (l.get i).1) = fun i => gen (C a) (C b) X (gramSpin l l' i) :=
    _root_.funext fun i => Fin.addCases (fun i => by simp [gramSpin]) (fun i => by simp [gramSpin]) i
  have he : gramExp l l' (fun i => j i) = fun i => -1 - Fin.append
      (fun i : Fin l'.length => -1 - ((l'.get i.rev).2 : ℤ)) (fun i => ((j i : ℕ) : ℤ) - (l.get i).2) i :=
    _root_.funext fun i => Fin.addCases (fun i => by simp [gramExp]) (fun i => by simp [gramExp]) i
  have hc : (wordFactorial l' : K[X]) * ∏ i, ((-1 : K[X]) ^ (l.get i).2 * ((l.get i).2.factorial : K[X]) *
      genChoose ((((j i : ℕ) : ℤ) : ℤ) : K[X]) (l.get i).2) = C (algebraMap ℚ K (gramPref l l' fun i => j i)) := by
    simp only [gramPref, genChoose_nat, map_mul, map_prod, map_pow, map_neg, map_one, map_natCast]
  rw [derivWord_eq_smul_modes K[X] (gen (C a) (C b) X) l', VertexAlgebraTools.modes_smul, modes_iterate_T,
    ← modes_append, hg, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc, mul_assoc,
    vacCoeff_modes_gen a b, he, ← mul_assoc, hc]

end Pairing

end W1Inf

end W1Infinity
