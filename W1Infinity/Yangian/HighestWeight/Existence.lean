module

public import VertexAlgebraTools.Modules.BoundedSequences
public import W1Infinity.Yangian.HighestWeight.RationalModules

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import W1Infinity.Yangian.HighestWeight.IrreducibleModule

/-!
# Highest weight modules with arbitrary weights

Let `K` be a field that contains `ℚ`. There is no condition on `ε₁`, `ε₂`, `ψ` in `K`.

* `exists_irreducible_of_weights`: for every sequence `ω` in `K` there is an irreducible module of level `ψ` with a
  highest weight vector `w ≠ 0` with the weights `ω`.
* `exists_irreducible_of_psi`: for every sequence `p` in `K` with `p₀ = ψ` there is one on which the generators `ψ_n` of
  the affine Yangian of `gl₁` have the eigenvalues `p_n`. It is unique up to isomorphism
  (`IsHighestWeight.exists_linearEquiv_iff_highestPsi` in `W1Infinity.Yangian.HighestWeight.Classification`).

So every sequence occurs, whether or not the module is quasi-finite.

The proof.

1. For every `m` the numbers `p₀, …, p_{m-1}` can be prescribed in tensor products of shifted vacuum modules
   (`Existence.exists_jet`). It is enough to find, for every `m` and `d`, such a module with `p₀ = ⋯ = p_{m-1} = 0` and
   `p_m = d` (`Existence.exists_single`). For `m = 0` this is the vacuum module of level `d`. Let `P` and `Q` be such
   modules for `m` and `d = 1`, `d = -1`. Then `p₀, …, p_m` vanish for `P.shift c ⊗ Q`, and `p_{m+1}` is `(m+1)c` plus a
   number that does not depend on `c`.
2. So there are modules `P₀, P₁, …` of level `ψ` with highest weight vectors `v_i ≠ 0`, such that the first `i` weights
   of `v_i` are the given ones (`Existence.exists_weights_jet`). The sequence `(v_i)` belongs to
   `VertexModule.boundedSeq`, because the positive modes of all states annihilate every `v_i`. In the quotient by the
   sequences with finitely many nonzero terms its class is not zero, and it is a highest weight vector with the given
   weights (`exists_isHighestWeight_of_weights`).
3. So there is an irreducible module with the same weights (`IsHighestWeight.exists_irreducible`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open VertexAlgebraTools VertexSuperAlgebra PointedModule GeneratingFunctions W1Infinity.W1Inf.RationalModules
open VertexModule (IsIrreducible boundedSeq boundedSeqModule finiteSeq isSubmodule_finiteSeq seq_ext)
open Finset (range)

/-! ### The eigenvalues `p_n` and the weights -/

namespace Existence

section Surjective

variable {K : Type*} [Field K] (ε₁ ε₂ ψ : K)

/-- The weights for which the generators `ψ_n` with `n ≥ 1` have the eigenvalues `p_n`. -/
def weightsOfPsi (p : ℕ → K) (n : ℕ) : K :=
  (p (n + 1) - highestPsi ε₁ ε₂ ψ (fun i => if i < n then weightsOfPsi p i else 0) (n + 1)) / (n + 1)

/-- Every sequence `p` with `p₀ = ψ` consists of the eigenvalues `p_n` for some weights. -/
theorem highestPsi_weightsOfPsi [Algebra ℚ K] {p : ℕ → K} (hp : p 0 = ψ) :
    highestPsi ε₁ ε₂ ψ (weightsOfPsi ε₁ ε₂ ψ p) = p := by
  have _ : CharZero K := algebraRat.charZero K
  funext n
  cases n with
  | zero => rw [highestPsi_zero, hp]
  | succ n =>
    have h := highestPsi_succ_sub ε₁ ε₂ ψ n fun i hi =>
      (ite_eq_left hi : (if i < n then weightsOfPsi ε₁ ε₂ ψ p i else 0) = _).symm
    rw [ite_eq_right (lt_irrefl n), sub_zero] at h
    conv_rhs at h => rw [weightsOfPsi, mul_div_cancel₀ _ (Nat.cast_add_one_ne_zero n)]
    linear_combination h

end Surjective

/-! ### Tensor products of shifted vacuum modules with prescribed `p₀, …, p_{m-1}` -/

section Jets

universe u

variable {K : Type u} [Field K] {ε₁ ε₂ : K}

/-- If `x₀, …, x_{m-1}` vanish, then a shift does not change `x₀, …, x_m`, and it adds `(m+1) c x_m` to `x_{m+1}`. -/
theorem shiftSeq_of_zero {x : ℕ → K} {m : ℕ} (h : ∀ n < m, x n = 0) (c : K) :
    (∀ n ≤ m, GeneratingFunctions.shiftSeq c x n = x n) ∧
      GeneratingFunctions.shiftSeq c x (m + 1) = x (m + 1) + (m + 1) * c * x m := by
  constructor
  · intro n hn
    rw [GeneratingFunctions.shiftSeq, Finset.sum_range_succ, Finset.sum_eq_zero fun k hk => by
      rw [h k (by have := Finset.mem_range.mp hk; omega), smul_zero], zero_add, Nat.choose_self, Nat.sub_self]
    simp
  · rw [GeneratingFunctions.shiftSeq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero fun k hk => by
      rw [h k (Finset.mem_range.mp hk), smul_zero], zero_add, Nat.choose_self, Nat.sub_self]
    simp
    ring

variable [Algebra ℚ K]

/-- For all `m` and `d` there is a module with `p₀ = ⋯ = p_{m-1} = 0` and `p_m = d`. -/
theorem exists_single (m : ℕ) :
    ∀ d : K, ∃ (χ : K) (P : PointedModule ε₁ ε₂ χ), (∀ n < m, P.psi n = 0) ∧ P.psi m = d := by
  have _ : CharZero K := algebraRat.charZero K
  induction m with
  | zero => exact fun d => ⟨d, vacuum ε₁ ε₂ d, fun n hn => absurd hn (Nat.not_lt_zero n), by rw [psi_vacuum]; rfl⟩
  | succ m ih =>
    intro d
    obtain ⟨χ, P, hP, hP1⟩ := ih 1
    obtain ⟨χ', Q, hQ, hQ1⟩ := ih (-1)
    let q := GeneratingFunctions.shiftSeq (-(sigma₃ ε₁ ε₂ * χ)) Q.psi
    have hq : ∀ n ≤ m, q n = Q.psi n := (shiftSeq_of_zero hQ _).1
    -- the part of `p_{m+1}` that does not depend on `c`
    let s := P.psi (m + 1) + q (m + 1) + sigma₃ ε₁ ε₂ * ∑ i ∈ range (m + 1), P.psi i * q (m + 1 - 1 - i)
    let c := (d - s) / (m + 1)
    have hc : ((m : K) + 1) * c = d - s := mul_div_cancel₀ _ (Nat.cast_add_one_ne_zero m)
    obtain ⟨h1, h2⟩ := shiftSeq_of_zero hP c
    have e :
      ((P.shift c).tensor Q).psi = GeneratingFunctions.mulSeq (sigma₃ ε₁ ε₂) (GeneratingFunctions.shiftSeq c P.psi) q :=
        by
      rw [psi_tensor, psi_shift]
    refine ⟨χ + χ', (P.shift c).tensor Q, fun n hn => ?_, ?_⟩
    · have hn' : n ≤ m := Nat.lt_succ_iff.mp hn
      rw [e, GeneratingFunctions.mulSeq, h1 n hn', hq n hn', Finset.sum_eq_zero fun i hi => by
        have := Finset.mem_range.mp hi
        rw [h1 i (by omega), hP i (by omega), zero_mul], mul_zero, add_zero]
      rcases hn'.eq_or_lt with rfl | hn'
      · rw [hP1, hQ1, add_neg_cancel]
      · rw [hP n hn', hQ n hn', add_zero]
    · rw [e, GeneratingFunctions.mulSeq, h2, hP1, Finset.sum_congr rfl fun i hi => by
        rw [h1 i (by have := Finset.mem_range.mp hi; omega)]]
      linear_combination hc

/-- For every sequence `p` and every `m` there is a module with the given numbers `p₀, …, p_{m-1}`. -/
theorem exists_jet (p : ℕ → K) (m : ℕ) : ∃ (χ : K) (P : PointedModule ε₁ ε₂ χ), ∀ n < m, P.psi n = p n := by
  induction m with
  | zero => exact ⟨0, vacuum ε₁ ε₂ 0, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
  | succ m ih =>
    obtain ⟨χ, P, hP⟩ := ih
    obtain ⟨χ', Q, hQ, hQ1⟩ := exists_single (ε₁ := ε₁) (ε₂ := ε₂) m (p m - P.psi m)
    have hq := (shiftSeq_of_zero hQ (-(sigma₃ ε₁ ε₂ * χ))).1
    refine ⟨χ + χ', P.tensor Q, fun n hn => ?_⟩
    have hn' : n ≤ m := Nat.lt_succ_iff.mp hn
    rw [psi_tensor, GeneratingFunctions.mulSeq, hq n hn', Finset.sum_eq_zero fun i hi => by
      have := Finset.mem_range.mp hi
      rw [hq _ (by omega), hQ _ (by omega), mul_zero], mul_zero, add_zero]
    rcases hn'.eq_or_lt with rfl | hn'
    · rw [hQ1]
      ring
    · rw [hQ n hn', add_zero, hP n hn']

/-- For all weights `ω` and every `m` there is a module of level `ψ` whose first `m` weights are the given ones. -/
theorem exists_weights_jet (ψ : K) (ω : ℕ → K) (m : ℕ) :
    ∃ P : PointedModule ε₁ ε₂ ψ, ∀ i < m, P.weights i = ω i := by
  obtain ⟨χ, P, hP⟩ := exists_jet (ε₁ := ε₁) (ε₂ := ε₂) (highestPsi ε₁ ε₂ ψ ω) (m + 1)
  obtain rfl : χ = ψ := by
    have := hP 0 (Nat.succ_pos m)
    rwa [PointedModule.psi, highestPsi_zero, highestPsi_zero] at this
  exact ⟨P, fun i hi => weights_congr (m := m + 1) hP i (by omega)⟩

end Jets

end Existence

open Existence

/-! ### Existence -/

section Modules

universe u

variable {K : Type u} [Field K] [Algebra ℚ K] (ε₁ ε₂ ψ : K) (ω : ℕ → K)

/-- **Every sequence `ω` consists of the weights of a highest weight vector `w ≠ 0`** in a module of level `ψ`. -/
theorem exists_isHighestWeight_of_weights :
    ∃ (Q : Type u) (_ : AddCommGroup Q) (_ : Module K Q) (_ : VertexModule K (W1Inf K ε₁ ε₂ ψ) Q) (w : Q),
      w ≠ 0 ∧ IsHighestWeight ε₁ ε₂ ψ Q ω w := by
  choose P hP using exists_weights_jet (ε₁ := ε₁) (ε₂ := ε₂) ψ ω
  -- the sequence of the highest weight vectors
  have hv : (fun i => (P i).vector) ∈ boundedSeq K (W1Inf K ε₁ ε₂ ψ) fun i => (P i).carrier := fun a => by
    induction a using homogeneous_induction with
    | h0 => exact ⟨0, fun n _ i => by rw [map_zero, LinearMap.zero_apply]⟩
    | hadd a b ha hb =>
      obtain ⟨N, hN⟩ := ha
      obtain ⟨N', hN'⟩ := hb
      exact ⟨N + N', fun n hn i => by
        rw [map_add, LinearMap.add_apply, hN n (by omega), hN' n (by omega), add_zero]⟩
    | hhom d a ha => exact ⟨d, fun n hn i => HighestModule.act_eq_zero (P i).isHighestWeight.raise ha hn⟩
  let v : boundedSeq K (W1Inf K ε₁ ε₂ ψ) fun i => (P i).carrier := ⟨_, hv⟩
  let := boundedSeqModule (R := K) (V := W1Inf K ε₁ ε₂ ψ) (M := fun i => (P i).carrier)
  let N := finiteSeq K (W1Inf K ε₁ ε₂ ψ) fun i => (P i).carrier
  let i := VertexModule.quotient (isSubmodule_finiteSeq (R := K) (V := W1Inf K ε₁ ε₂ ψ) (M := fun i => (P i).carrier))
  refine ⟨_, _, _, i, N.mkQ v, fun h => ?_, fun s n hn => ?_, fun s => ?_⟩
  · obtain ⟨m, hm⟩ := (Submodule.Quotient.mk_eq_zero N).mp h
    exact (P m).vector_ne_zero (hm m le_rfl)
  · have h : modeGen ε₁ ε₂ ψ (boundedSeq K (W1Inf K ε₁ ε₂ ψ) fun i => (P i).carrier) s n v = 0 :=
      seq_ext fun i => ((P i).isHighestWeight.raise s n hn).trans (map_zero _).symm
    exact (congrArg N.mkQ h).trans (map_zero _)
  · -- the difference has at most `s + 1` terms different from zero
    have h : modeGen ε₁ ε₂ ψ (boundedSeq K (W1Inf K ε₁ ε₂ ψ) fun i => (P i).carrier) s 0 v - ω s • v ∈ N :=
      ⟨s + 1, fun i hi => by
        change modeGen ε₁ ε₂ ψ (P i).carrier s 0 (P i).vector - ω s • (P i).vector = 0
        rw [(P i).isHighestWeight.weight, hP i s (by omega), sub_self]⟩
    exact sub_eq_zero.mp ((map_sub N.mkQ _ _).symm.trans ((Submodule.Quotient.mk_eq_zero N).mpr h))

/-- **Every sequence `ω` consists of the weights of an irreducible module of level `ψ`.** By
`IsHighestWeight.exists_linearEquiv_iff` the module is unique up to isomorphism. -/
theorem exists_irreducible_of_weights :
    ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module K L) (_ : VertexModule K (W1Inf K ε₁ ε₂ ψ) L) (w : L),
      IsIrreducible K (W1Inf K ε₁ ε₂ ψ) L ∧ w ≠ 0 ∧ IsHighestWeight ε₁ ε₂ ψ L ω w := by
  obtain ⟨Q, _, _, _, v, hv0, hv⟩ := exists_isHighestWeight_of_weights ε₁ ε₂ ψ ω
  exact hv.exists_irreducible hv0

variable {ε₁ ε₂ ψ}

/-- **Every sequence `p` with `p₀ = ψ` belongs to an irreducible module of level `ψ`** with a highest weight vector
`w ≠ 0`, on which the generators `ψ_n` of the affine Yangian have the eigenvalues `p_n`. By
`IsHighestWeight.exists_linearEquiv_iff_highestPsi` the module is unique up to isomorphism. -/
theorem exists_irreducible_of_psi {p : ℕ → K} (hp : p 0 = ψ) :
    ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module K L) (_ : VertexModule K (W1Inf K ε₁ ε₂ ψ) L) (ω : ℕ → K)
      (w : L), IsIrreducible K (W1Inf K ε₁ ε₂ ψ) L ∧ w ≠ 0 ∧ IsHighestWeight ε₁ ε₂ ψ L ω w ∧
        highestPsi ε₁ ε₂ ψ ω = p := by
  obtain ⟨L, _, _, _, w, hL, hw0, hw⟩ := exists_irreducible_of_weights ε₁ ε₂ ψ (weightsOfPsi ε₁ ε₂ ψ p)
  exact ⟨L, _, _, _, _, w, hL, hw0, hw, highestPsi_weightsOfPsi ε₁ ε₂ ψ hp⟩

end Modules

end W1Infinity.W1Inf
