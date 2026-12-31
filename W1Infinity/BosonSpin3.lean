module

public import W1Infinity.MiuraFields
public import VertexAlgebraTools.Constructions.Commutants

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The field of spin three in free bosons, and its products with the Miura fields

Let `J` be the total current, `W` the field of spin three (`bosonSpin3`) and `t_s` the Miura fields (`fockU`) of `N`
free bosons. This file proves closed formulas for the products `W₍₀₎t_s`, `W₍₁₎t_s`, `W₍₂₎t_s` (`MiuraProducts`,
`miuraProducts_boson`). They contain the bilocal sums `∑_{k ≥ 1} c_k J₍₋ₖ₋ᵣ₎ J₍ₖ₎ t_s` (`bilocalSum`).

The proof is an induction on `N`. A new boson `j` of level `φ`, with `b φ = -1` and `j₍₀₎ = 0`, changes the fields to

* `J + j`,
* `t'_{s+1} = t_{s+1} + a ∂t_s + b j t_s`,
* `W + (b²/3) jjj - ab j∂J + ∂Y` with `Y = (ab/2) jJ + (a/2) S + (abλ/4) jj + (a²/12)(λ(λ-1) ∂j - (λ-1) ∂J)`
  (`addSpin3`), where `S` is the stress tensor and `λ = N`.

The inductive step (`MiuraProducts.step`) holds in every vertex algebra in which the old fields commute with `j`. It is
short because the operators

`W₍₂₎ - ab ∑_{k ≥ 1} k J₍₋ₖ₎J₍ₖ₎`, `2W₍₁₎ - ab ∑_{k ≥ 1} (2k+1) J₍₋ₖ₋₁₎J₍ₖ₎`, `W₍₀₎ - ab ∑_{k ≥ 1} (k+1) J₍₋ₖ₋₂₎J₍ₖ₎`

change by simple terms only: the mixed bilocal sums of `j` and `J` cancel.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.MiuraOPE

open VertexAlgebraTools W1Infinity.Fock VertexSuperAlgebra

/-! ### Bilocal sums -/

section Bilocal

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]

local notation:max x:max "₍" n "₎" => prod (𝕜 := R) n x
local notation "∂" => T (𝕜 := R)

/-- The sum `∑_{k ≥ 1} c_{k-1} x₍₋ₖ₋ᵣ₎ y₍ₖ₎ v`. -/
def bilocalSum (c : ℕ → R) (r : ℕ) (x y v : V) : V :=
  finiteSum fun k : ℕ => c k • x₍-1 - (k : ℤ) - r₎ (y₍(k : ℤ) + 1₎ v)

/-- A bilocal sum as a finite sum. -/
theorem bilocalSum_eq_sum (c : ℕ → R) (r : ℕ) (x : V) {y v : V} {N : ℕ}
    (hN : ∀ k : ℕ, N ≤ k → y₍(k : ℤ) + 1₎ v = 0) : bilocalSum c r x y v =
      ∑ k ∈ Finset.range N, c k • x₍-1 - (k : ℤ) - r₎ (y₍(k : ℤ) + 1₎ v) :=
  finiteSum_eq_sum_range fun k hk => by rw [hN k hk, map_zero, smul_zero]

/-- Only finitely many terms of a bilocal sum are different from zero. -/
theorem bilocalSum_bounded (c : ℕ → R) (r : ℕ) (x y v : V) : ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
    c k • x₍-1 - (k : ℤ) - r₎ (y₍(k : ℤ) + 1₎ v) = 0 := by
  obtain ⟨N, hN⟩ := truncation (𝕜 := R) y v
  exact ⟨N, fun k hk => by rw [hN _ (by omega), map_zero, smul_zero]⟩

theorem bilocalSum_add_left (c : ℕ → R) (r : ℕ) (x x' y v : V) :
    bilocalSum c r (x + x') y v = bilocalSum c r x y v + bilocalSum c r x' y v := by
  unfold bilocalSum
  rw [← finiteSum_add (bilocalSum_bounded c r x y v) (bilocalSum_bounded c r x' y v)]
  exact finiteSum_congr fun k => by rw [map_add, LinearMap.add_apply, smul_add]

theorem bilocalSum_add_right (c : ℕ → R) (r : ℕ) (x y v w : V) :
    bilocalSum c r x y (v + w) = bilocalSum c r x y v + bilocalSum c r x y w := by
  unfold bilocalSum
  rw [← finiteSum_add (bilocalSum_bounded c r x y v) (bilocalSum_bounded c r x y w)]
  exact finiteSum_congr fun k => by rw [map_add, map_add, smul_add]

theorem bilocalSum_smul_right (c : ℕ → R) (r : ℕ) (x y v : V) (e : R) :
    bilocalSum c r x y (e • v) = e • bilocalSum c r x y v := by
  unfold bilocalSum
  rw [← finiteSum_smul e (bilocalSum_bounded c r x y v)]
  exact finiteSum_congr fun k => by rw [map_smul, map_smul, smul_comm]

theorem bilocalSum_sub_coeff (c c' : ℕ → R) (r : ℕ) (x y v : V) :
    bilocalSum (fun k => c k - c' k) r x y v = bilocalSum c r x y v - bilocalSum c' r x y v := by
  unfold bilocalSum
  rw [← finiteSum_sub (bilocalSum_bounded c r x y v) (bilocalSum_bounded c' r x y v)]
  exact finiteSum_congr fun k => sub_smul _ _ _

theorem bilocalSum_smul_coeff (e : R) (c : ℕ → R) (r : ℕ) (x y v : V) :
    bilocalSum (fun k => e * c k) r x y v = e • bilocalSum c r x y v := by
  unfold bilocalSum
  rw [← finiteSum_smul e (bilocalSum_bounded c r x y v)]
  exact finiteSum_congr fun k => mul_smul _ _ _

/-- Only the modes of `y` on `v` matter. -/
theorem bilocalSum_congr_mode (c : ℕ → R) (r : ℕ) (x : V) {y y' v : V}
    (h : ∀ k : ℕ, y₍(k : ℤ) + 1₎ v = y'₍(k : ℤ) + 1₎ v) :
    bilocalSum c r x y v = bilocalSum c r x y' v :=
  finiteSum_congr fun k => by rw [h]

theorem bilocalSum_vac (c : ℕ → R) (r : ℕ) (x y : V) : bilocalSum c r x y (vac (𝕜 := R)) = 0 :=
  finiteSum_eq_zero fun k => by rw [prod_vac_nonneg _ _ (by omega), map_zero, smul_zero]

/-- The commutator of a bilocal sum with the translation operator. -/
theorem bilocalSum_T (c : ℕ → R) (r : ℕ) (x : V) {y v : V} (h0 : y₍0₎ v = 0) :
    bilocalSum c r x y (∂ v) = ∂ (bilocalSum c r x y v) +
      bilocalSum (fun k => c (k + 1) * ((k : R) + 2) - c k * ((k : R) + 1 + r)) (r + 1) x y v := by
  obtain ⟨N, hN⟩ := truncation (𝕜 := R) y v
  have hy : ∀ k : ℕ, N ≤ k → y₍(k : ℤ) + 1₎ v = 0 := fun k hk => hN _ (by omega)
  have hT : ∀ k : ℕ, y₍(k : ℤ) + 1₎ (∂ v) = ∂ (y₍(k : ℤ) + 1₎ v) + ((k : R) + 1) • y₍(k : ℤ)₎ v :=
    fun k => by
      have e : (k : ℤ) + 1 - 1 = k := by ring
      rw [VertexAlgebraTools.prod_T_right, e]; push_cast; rfl
  have hy' : ∀ k : ℕ, N + 1 ≤ k → y₍(k : ℤ) + 1₎ (∂ v) = 0 := fun k hk => by
    rw [hT, hN _ (by omega), hN _ (by omega), map_zero, smul_zero, add_zero]
  rw [bilocalSum_eq_sum c r x hy', bilocalSum_eq_sum c r x (N := N + 1) fun k hk => hy k (by omega),
    bilocalSum_eq_sum _ (r + 1) x (N := N + 1) fun k hk => hy k (by omega), map_sum]
  have h1 : ∀ k : ℕ, c k • x₍-1 - (k : ℤ) - r₎ (y₍(k : ℤ) + 1₎ (∂ v)) =
      ∂ (c k • x₍-1 - (k : ℤ) - r₎ (y₍(k : ℤ) + 1₎ v)) -
        (c k * ((k : R) + 1 + r)) • x₍-1 - (k : ℤ) - ((r + 1 : ℕ) : ℤ)₎ (y₍(k : ℤ) + 1₎ v) +
        (c k * ((k : R) + 1)) • x₍-1 - (k : ℤ) - r₎ (y₍(k : ℤ)₎ v) := fun k => by
    have e : -1 - (k : ℤ) - r - 1 = -1 - (k : ℤ) - ((r + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hT, map_add, VertexAlgebraTools.prod_T_right, e, map_smul, map_smul]
    push_cast
    module
  have h2 : ∑ k ∈ Finset.range (N + 1), (c k * ((k : R) + 1)) • x₍-1 - (k : ℤ) - r₎ (y₍(k : ℤ)₎ v) =
      ∑ k ∈ Finset.range (N + 1), (c (k + 1) * ((k : R) + 2)) •
        x₍-1 - (k : ℤ) - ((r + 1 : ℕ) : ℤ)₎ (y₍(k : ℤ) + 1₎ v) := by
    have h0' : y₍((0 : ℕ) : ℤ)₎ v = 0 := h0
    rw [Finset.sum_range_succ', Finset.sum_range_succ, hy N (le_refl N), map_zero, smul_zero, h0',
      map_zero, smul_zero]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have e : -1 - ((k + 1 : ℕ) : ℤ) - r = -1 - (k : ℤ) - ((r + 1 : ℕ) : ℤ) := by push_cast; ring
    have e' : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
    rw [e, e']
    congr 2
    push_cast; ring
  rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_add_distrib, Finset.sum_sub_distrib, h2]
  simp only [sub_smul, Finset.sum_sub_distrib]
  abel

end Bilocal

/-! ### Adding a boson

Let `j` be a current. The vectors in the commutant of `j` are called old; they are the fields before the boson `j` is
added. -/

section AddBoson

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]

local notation:max x:max "₍" n "₎" => prod (𝕜 := R) n x
local notation "∂" => T (𝕜 := R)

variable {j : V}

/-- The modes of `:jx:` on an old vector. -/
theorem normal_mode_old (x : V) {w : V} (hw : w ∈ (commutantOf R j).carrier) (n : ℤ) :
    (j₍-1₎ x)₍n₎ w = finiteSum fun i : ℕ => j₍-1 - (i : ℤ)₎ (x₍n + i₎ w) := by
  rw [normal_formula]
  exact finiteSum_congr fun i => by rw [hw i, map_zero, add_zero]

/-- Only finitely many terms of the sum in `normal_mode_old` are different from zero. -/
theorem mode_bounded (x y w : V) (n : ℤ) : ∃ N : ℕ, ∀ i : ℕ, N ≤ i →
    x₍-1 - (i : ℤ)₎ (y₍n + i₎ w) = 0 := by
  obtain ⟨N, hN⟩ := truncation_nat (𝕜 := R) y w n
  exact ⟨N, fun i hi => by rw [hN i hi, map_zero]⟩

/-! The modes `(jx)₍ₙ₎`, `n = 1, 0`, and `(j∂x)₍ₙ₎`, `n = 2, 1, 0`, on an old vector are bilocal sums. -/

theorem normal_mode_one_old (x : V) {w : V} (hw : w ∈ (commutantOf R j).carrier) :
    (j₍-1₎ x)₍1₎ w = bilocalSum (fun _ => (1 : R)) 0 j x w := by
  rw [normal_mode_old x hw]
  exact finiteSum_congr fun i => by rw [one_smul, Nat.cast_zero, sub_zero, add_comm (1 : ℤ)]

theorem normal_mode_zero_old (x : V) {w : V} (hw : w ∈ (commutantOf R j).carrier) (h0 : x₍0₎ w = 0) :
    (j₍-1₎ x)₍0₎ w = bilocalSum (fun _ => (1 : R)) 1 j x w := by
  rw [normal_mode_old x hw, finiteSum_shift ?_ (mode_bounded j x w 0)]
  · refine finiteSum_congr fun i => ?_
    have e : -1 - ((i + 1 : ℕ) : ℤ) = -1 - (i : ℤ) - ((1 : ℕ) : ℤ) := by push_cast; ring
    have e' : 0 + ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 := by push_cast; ring
    rw [one_smul, e, e']
  · have e : (0 : ℤ) + ((0 : ℕ) : ℤ) = 0 := by norm_num
    rw [e, h0, map_zero]

theorem normal_T_mode_two_old (x : V) {w : V} (hw : w ∈ (commutantOf R j).carrier) :
    (j₍-1₎ (∂ x))₍2₎ w = -bilocalSum (fun k => (k : R) + 2) 0 j x w := by
  have h := bilocalSum_smul_coeff (-1 : R) (fun k => (k : R) + 2) 0 j x w
  rw [neg_one_smul] at h
  rw [normal_mode_old _ hw, ← h]
  refine finiteSum_congr fun i => ?_
  have e : (2 : ℤ) + i - 1 = i + 1 := by ring
  rw [prod_T_left, e, map_smul, Nat.cast_zero, sub_zero]
  congr 1
  push_cast; ring

theorem normal_T_mode_one_old (x : V) {w : V} (hw : w ∈ (commutantOf R j).carrier) (h0 : x₍0₎ w = 0) :
    (j₍-1₎ (∂ x))₍1₎ w = -bilocalSum (fun k => (k : R) + 2) 1 j x w := by
  have h := bilocalSum_smul_coeff (-1 : R) (fun k => (k : R) + 2) 1 j x w
  rw [neg_one_smul] at h
  rw [normal_mode_old _ hw, ← h, finiteSum_shift ?_ (mode_bounded j (∂ x) w 1)]
  · refine finiteSum_congr fun i => ?_
    have e : (1 : ℤ) + ((i + 1 : ℕ) : ℤ) - 1 = i + 1 := by push_cast; ring
    have e' : -1 - ((i + 1 : ℕ) : ℤ) = -1 - (i : ℤ) - ((1 : ℕ) : ℤ) := by push_cast; ring
    rw [prod_T_left, e, map_smul, e']
    congr 1
    push_cast; ring
  · have e : (1 : ℤ) + ((0 : ℕ) : ℤ) - 1 = 0 := by norm_num
    rw [prod_T_left, e, h0, smul_zero, map_zero]

theorem normal_T_mode_zero_old (x : V) {w : V} (hw : w ∈ (commutantOf R j).carrier) (h0 : x₍0₎ w = 0) :
    (j₍-1₎ (∂ x))₍0₎ w = -bilocalSum (fun k => (k : R) + 2) 2 j x w := by
  have h := bilocalSum_smul_coeff (-1 : R) (fun k => (k : R) + 2) 2 j x w
  rw [neg_one_smul] at h
  obtain ⟨N, hN⟩ := mode_bounded (R := R) j (∂ x) w 0
  rw [normal_mode_old _ hw, ← h, finiteSum_shift ?_ ⟨N, hN⟩,
    finiteSum_shift ?_ ⟨N, fun i hi => hN (i + 1) (by omega)⟩]
  · refine finiteSum_congr fun i => ?_
    have e : (0 : ℤ) + ((i + 1 + 1 : ℕ) : ℤ) - 1 = i + 1 := by push_cast; ring
    have e' : -1 - ((i + 1 + 1 : ℕ) : ℤ) = -1 - (i : ℤ) - ((2 : ℕ) : ℤ) := by push_cast; ring
    rw [prod_T_left, e, map_smul, e']
    congr 1
    push_cast; ring
  · have e : (0 : ℤ) + ((0 + 1 : ℕ) : ℤ) - 1 = 0 := by norm_num
    rw [prod_T_left, e, h0, smul_zero, map_zero]
  · rw [prod_T_left]; simp

/-- The commutator of the translation operator with `x₍₋₁₎`. -/
theorem T_mode_neg_one (x v : V) : ∂ (x₍-1₎ v) = x₍-2₎ v + x₍-1₎ (∂ v) := by
  have e : (-1 : ℤ) - 1 = -2 := by norm_num
  rw [T_prod, prod_T_left, e]; push_cast; rw [neg_neg, one_smul]

/-- The commutator of the translation operator with `x₍₋₂₎`. -/
theorem T_mode_neg_two (x v : V) : ∂ (x₍-2₎ v) = (2 : R) • x₍-3₎ v + x₍-2₎ (∂ v) := by
  have e : (-2 : ℤ) - 1 = -3 := by norm_num
  rw [T_prod, prod_T_left, e]; push_cast; rw [neg_neg]

/-! #### The squares and cubes of the new boson on old vectors -/

/-- The nonnegative modes of `j` annihilate the old vectors. -/
theorem old_mode {w : V} (hw : w ∈ (commutantOf R j).carrier) {n : ℤ} (hn : 0 ≤ n) : j₍n₎ w = 0 := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  exact hw k

theorem sq_old {w : V} (hw : w ∈ (commutantOf R j).carrier) {n : ℤ} (hn : 0 ≤ n) :
    (j₍-1₎ j)₍n₎ w = 0 := by
  rw [normal_mode_old _ hw]
  exact finiteSum_eq_zero fun i => by rw [old_mode hw (by omega), map_zero]

theorem cube_old {w : V} (hw : w ∈ (commutantOf R j).carrier) {n : ℤ} (hn : 0 ≤ n) :
    (j₍-1₎ (j₍-1₎ j))₍n₎ w = 0 := by
  rw [normal_mode_old _ hw]
  exact finiteSum_eq_zero fun i => by rw [sq_old hw (by omega), map_zero]

theorem sq_neg_one_old {w : V} (hw : w ∈ (commutantOf R j).carrier) :
    (j₍-1₎ j)₍-1₎ w = j₍-1₎ (j₍-1₎ w) := by
  rw [normal_mode_old _ hw, finiteSum_eq_single 0 fun i hi => ?_]
  · simp
  · rw [old_mode hw (by omega), map_zero]

theorem sq_neg_two_old {φ : R} (hj : IsCurrent (R := R) j φ) {w : V}
    (hw : w ∈ (commutantOf R j).carrier) :
    (j₍-1₎ j)₍-2₎ w = (2 : R) • j₍-2₎ (j₍-1₎ w) := by
  rw [normal_mode_old _ hw, finiteSum_eq_sum_range (N := 2) fun i hi => ?_, Finset.sum_range_succ,
    Finset.sum_range_one]
  · have e1 : (-1 : ℤ) - ((0 : ℕ) : ℤ) = -1 := by norm_num
    have e2 : (-2 : ℤ) + ((0 : ℕ) : ℤ) = -2 := by norm_num
    have e3 : (-1 : ℤ) - ((1 : ℕ) : ℤ) = -2 := by norm_num
    have e4 : (-2 : ℤ) + ((1 : ℕ) : ℤ) = -1 := by norm_num
    rw [e1, e2, e3, e4, hj.comm_int_ne (m := -1) (n := -2) (by norm_num), two_smul]
  · rw [old_mode hw (by omega), map_zero]

/-! #### The field of spin three after adding a boson -/

/-- The field `Y = (ab/2) jJ + (a/2) S + (abλ/4) jj + (a²/12)(λ(λ-1) ∂j - (λ-1) ∂J)`. Its derivative enters
`addSpin3`. -/
def addSpin3Aux (a b lam : R) (j J S : V) : V :=
  (ratHalf R * (a * b)) • j₍-1₎ J + (ratHalf R * a) • S + (ratHalf R * ratHalf R * (a * b * lam)) • j₍-1₎ j +
    (ratHalf R * ratHalf R * ratThird R * a ^ 2) • ((lam * (lam - 1)) • ∂ j - (lam - 1) • ∂ J)

/-- The field of spin three `W + (b²/3) jjj - ab j∂J + ∂Y` after adding a boson `j` to a system with current `J`, stress
tensor `S` and field of spin three `W`. -/
def addSpin3 (a b lam : R) (j J S W : V) : V :=
  W + (ratThird R * b ^ 2) • j₍-1₎ (j₍-1₎ j) - (a * b) • j₍-1₎ (∂ J) + ∂ (addSpin3Aux a b lam j J S)

section Modes

variable {a b lam φ : R} {J S W w : V}

theorem addSpin3_mode (n : ℤ) (v : V) : (addSpin3 a b lam j J S W)₍n₎ v = W₍n₎ v +
    (ratThird R * b ^ 2) • (j₍-1₎ (j₍-1₎ j))₍n₎ v - (a * b) • (j₍-1₎ (∂ J))₍n₎ v -
      (n : R) • (addSpin3Aux a b lam j J S)₍n - 1₎ v := by
  unfold addSpin3
  rw [map_add, map_sub, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, prod_T_left, neg_smul,
    ← sub_eq_add_neg]

/-- The mode `2` of the new field of spin three on an old vector. -/
theorem addSpin3_two_old (hw : w ∈ (commutantOf R j).carrier) (h0 : J₍0₎ w = 0) :
    (addSpin3 a b lam j J S W)₍2₎ w = W₍2₎ w +
      (a * b) • bilocalSum (fun k => (k : R) + 1) 0 j J w - a • S₍1₎ w := by
  have hb : bilocalSum (fun k => (k : R) + 1) 0 j J w =
      bilocalSum (fun k => (k : R) + 2) 0 j J w - bilocalSum (fun _ => (1 : R)) 0 j J w := by
    rw [← bilocalSum_sub_coeff]
    congr 1; funext k; ring
  have e : (2 : ℤ) - 1 = 1 := by norm_num
  have d : ∀ x : V, (∂ x)₍1₎ w = -x₍0₎ w := fun x => by rw [prod_T_left]; simp
  rw [addSpin3_mode, cube_old hw (by norm_num), normal_T_mode_two_old J hw, hb, e]
  unfold addSpin3Aux
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]
  rw [normal_mode_one_old J hw, sq_old hw (by norm_num), d, d, h0, old_mode hw (le_refl 0)]
  have h2 := two_mul_ratHalf (R := R)
  match_scalars
  · ring
  · ring
  · linear_combination (-(a * b)) * h2
  · linear_combination (-a) * h2

/-- The mode `1` of the new field of spin three on an old vector. -/
theorem addSpin3_one_old (hw : w ∈ (commutantOf R j).carrier) (h0 : J₍0₎ w = 0) :
    (2 : R) • (addSpin3 a b lam j J S W)₍1₎ w = (2 : R) • W₍1₎ w +
      (a * b) • bilocalSum (fun k => 2 * (k : R) + 3) 1 j J w - a • S₍0₎ w := by
  have hb : bilocalSum (fun k => 2 * (k : R) + 3) 1 j J w =
      (2 : R) • bilocalSum (fun k => (k : R) + 2) 1 j J w - bilocalSum (fun _ => (1 : R)) 1 j J w := by
    rw [← bilocalSum_smul_coeff, ← bilocalSum_sub_coeff]
    congr 1; funext k; ring
  have d : ∀ x : V, (∂ x)₍0₎ w = 0 := fun x => by rw [prod_T_left]; simp
  rw [addSpin3_mode, cube_old hw (by norm_num), normal_T_mode_one_old J hw h0, hb, sub_self]
  unfold addSpin3Aux
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]
  rw [normal_mode_zero_old J hw h0, sq_old hw (by norm_num), d, d]
  have h2 := two_mul_ratHalf (R := R)
  match_scalars
  · ring
  · ring
  · linear_combination (-(a * b)) * h2
  · linear_combination (-a) * h2

/-- The mode `0` of the new field of spin three on an old vector. -/
theorem addSpin3_zero_old (hw : w ∈ (commutantOf R j).carrier) (h0 : J₍0₎ w = 0) :
    (addSpin3 a b lam j J S W)₍0₎ w = W₍0₎ w +
      (a * b) • bilocalSum (fun k => (k : R) + 2) 2 j J w := by
  rw [addSpin3_mode, cube_old hw (le_refl 0), normal_T_mode_zero_old J hw h0, Int.cast_zero, zero_smul]
  module

end Modes

/-! #### Products of the new boson with the field of spin three -/

section Current

variable {a b lam φ : R} {J S W : V} (hj : IsCurrent (R := R) j φ) (hb : b * φ = -1)
  (hJ : J ∈ (commutantOf R j).carrier) (hS : S ∈ (commutantOf R j).carrier)
  (hW : W ∈ (commutantOf R j).carrier)

section Aux

include hj hJ hS

theorem current_one_aux : j₍1₎ (addSpin3Aux a b lam j J S) =
    (ratHalf R * (a * b) * φ) • (J + lam • j) := by
  have h2 := two_mul_ratHalf (R := R)
  unfold addSpin3Aux
  simp only [map_add, map_sub, map_smul]
  rw [hj.one_neg_one, old_mode hJ (by norm_num), old_mode hS (by norm_num),
    old_mode ((commutantOf R j).T_mem' hJ) (by norm_num), hj.one_sq, hj.one_T, map_zero]
  match_scalars
  · ring
  · linear_combination (ratHalf R * (a * b * lam) * φ) * h2

theorem current_two_aux : ∃ c : R, j₍2₎ (addSpin3Aux a b lam j J S) = c • vac (𝕜 := R) := by
  refine ⟨(ratHalf R * ratHalf R * ratThird R * a ^ 2) * ((lam * (lam - 1)) * (2 * φ)), ?_⟩
  unfold addSpin3Aux
  simp only [map_add, map_sub, map_smul]
  rw [hj.two_neg_one, old_mode hJ (by norm_num), old_mode hS (by norm_num),
    old_mode ((commutantOf R j).T_mem' hJ) (by norm_num), hj.two_sq, hj.two_T, map_zero]
  module

theorem current_ge_aux {k : ℕ} (hk : 3 ≤ k) : j₍(k : ℤ)₎ (addSpin3Aux a b lam j J S) = 0 := by
  have e4 : j₍(k : ℤ)₎ (∂ j) = 0 := by
    have e5 : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
    rw [VertexAlgebraTools.prod_T_right, hj.ge_two k (by omega), e5, hj.ge_two _ (by omega), map_zero, smul_zero,
      add_zero]
  unfold addSpin3Aux
  simp only [map_add, map_sub, map_smul]
  rw [hj.comm_ne (by omega), hJ k, hS k, (commutantOf R j).T_mem' hJ k, e4, hj.ge_two_sq (by omega),
    map_zero]
  module

end Aux

include hj hb hJ hS hW

/-- The product `j₍₁₎W'` with the new field of spin three. -/
theorem current_one_addSpin3 (h0 : ∀ v : V, j₍0₎ v = 0) : j₍1₎ (addSpin3 a b lam j J S W) =
    (-b) • j₍-1₎ j + (ratHalf R * a) • (∂ J - lam • ∂ j) := by
  have h3 := three_mul_ratThird (R := R)
  unfold addSpin3
  rw [map_add, map_sub, map_add, map_smul, map_smul, old_mode hW (by norm_num), hj.one_cube,
    hj.one_neg_one, old_mode ((commutantOf R j).T_mem' hJ) (by norm_num), VertexAlgebraTools.prod_T_right,
    current_one_aux hj hJ hS, sub_self, h0, map_zero, map_smul, map_add, map_smul]
  match_scalars
  · linear_combination (b ^ 2 * φ) * h3 + b * hb
  · linear_combination (ratHalf R * a - a) * hb - a * two_mul_ratHalf (R := R)
  · linear_combination (ratHalf R * a * lam) * hb

/-- The product `j₍₂₎W'` with the new field of spin three. -/
theorem current_two_addSpin3 : j₍2₎ (addSpin3 a b lam j J S W) = (-a) • (J + lam • j) := by
  obtain ⟨c, hc⟩ := current_two_aux (a := a) (b := b) (lam := lam) hj hJ hS
  have e : (2 : ℤ) - 1 = 1 := by norm_num
  unfold addSpin3
  rw [map_add, map_sub, map_add, map_smul, map_smul, old_mode hW (by norm_num), hj.two_cube,
    hj.two_neg_one, old_mode ((commutantOf R j).T_mem' hJ) (by norm_num), VertexAlgebraTools.prod_T_right, hc, e,
    current_one_aux hj hJ hS, map_zero, map_smul, T_vac]
  have h2 := two_mul_ratHalf (R := R)
  match_scalars
  · linear_combination a * hb + (a * b * φ) * h2
  · linear_combination (a * lam) * hb + (a * b * φ * lam) * h2

omit hb in
theorem current_three_addSpin3 : ∃ c : R, j₍3₎ (addSpin3 a b lam j J S W) = c • vac (𝕜 := R) := by
  obtain ⟨c, hc⟩ := current_two_aux (a := a) (b := b) (lam := lam) hj hJ hS
  refine ⟨3 * c, ?_⟩
  have e : (3 : ℤ) - 1 = 2 := by norm_num
  have e3 : j₍3₎ (addSpin3Aux a b lam j J S) = 0 := current_ge_aux hj hJ hS (le_refl 3)
  unfold addSpin3
  rw [map_add, map_sub, map_add, map_smul, map_smul, old_mode hW (by norm_num), hj.three_cube,
    hj.three_neg_one, old_mode ((commutantOf R j).T_mem' hJ) (by norm_num), VertexAlgebraTools.prod_T_right, e3, e, hc,
    map_zero, map_zero]
  push_cast
  module

omit hb in
theorem current_ge_addSpin3 {k : ℕ} (hk : 4 ≤ k) : j₍(k : ℤ)₎ (addSpin3 a b lam j J S W) = 0 := by
  have e : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
  unfold addSpin3
  rw [map_add, map_sub, map_add, map_smul, map_smul, hW k, hj.ge_two_cube (by omega),
    hj.comm_ne (by omega), (commutantOf R j).T_mem' hJ k, VertexAlgebraTools.prod_T_right,
    current_ge_aux hj hJ hS (by omega), e, current_ge_aux hj hJ hS (by omega), map_zero, map_zero]
  module

/-- The commutator of `j₍₋₁₎` with a mode `n ≠ 3` of the new field of spin three. -/
theorem addSpin3_create (h0 : ∀ v : V, j₍0₎ v = 0) {n : ℤ} (hn : n ≠ 3) (v : V) :
    (addSpin3 a b lam j J S W)₍n₎ (j₍-1₎ v) = j₍-1₎ ((addSpin3 a b lam j J S W)₍n₎ v) +
      ((-b) • j₍-1₎ j + (ratHalf R * a) • (∂ J - lam • ∂ j))₍n - 2₎ v +
        a • (J + lam • j)₍n - 3₎ v := by
  obtain ⟨c, hc⟩ := current_three_addSpin3 (a := a) (b := b) (lam := lam) hj hJ hS hW
  have h := comm_formula (R := R) j (addSpin3 a b lam j J S W) v (-1) n
  rw [finiteSum_eq_sum_range (N := 4) fun k hk => by
    rw [current_ge_addSpin3 hj hJ hS hW hk, map_zero, LinearMap.zero_apply, smul_zero]] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have e0 : j₍((0 : ℕ) : ℤ)₎ (addSpin3 a b lam j J S W) = 0 := h0 _
  have e1 : j₍((1 : ℕ) : ℤ)₎ (addSpin3 a b lam j J S W) = _ :=
    current_one_addSpin3 (a := a) (b := b) (lam := lam) hj hb hJ hS hW h0
  have e2 : j₍((2 : ℕ) : ℤ)₎ (addSpin3 a b lam j J S W) = _ :=
    current_two_addSpin3 (a := a) (b := b) (lam := lam) hj hb hJ hS hW
  have e3 : j₍((3 : ℕ) : ℤ)₎ (addSpin3 a b lam j J S W) = _ := hc
  have i1 : -1 + n - ((1 : ℕ) : ℤ) = n - 2 := by push_cast; ring
  have i2 : -1 + n - ((2 : ℕ) : ℤ) = n - 3 := by push_cast; ring
  rw [e0, e1, e2, e3, i1, i2, Int.cast_neg, Int.cast_one, genChoose_neg_one, genChoose_neg_one,
    genChoose_neg_one, map_zero, LinearMap.zero_apply, smul_zero, zero_add,
    map_smul _ c, LinearMap.smul_apply, vac_prod_ne _ _ (by push_cast; omega), smul_zero, smul_zero,
    add_zero, map_smul (prod (𝕜 := R) (n - 3)) (-a), LinearMap.smul_apply] at h
  rw [h]
  module

/-- The commutator of `j₍₋₁₎` with the mode `2` of the new field of spin three, on old vectors. -/
theorem addSpin3_two_create (h0 : ∀ v : V, j₍0₎ v = 0) {w : V} (hw : w ∈ (commutantOf R j).carrier) :
    (addSpin3 a b lam j J S W)₍2₎ (j₍-1₎ w) =
      j₍-1₎ ((addSpin3 a b lam j J S W)₍2₎ w) + a • J₍-1₎ w + (a * lam) • j₍-1₎ w := by
  have i1 : (2 : ℤ) - 2 = 0 := by norm_num
  have i2 : (2 : ℤ) - 3 = -1 := by norm_num
  have d : ∀ x : V, (∂ x)₍0₎ w = 0 := fun x => by rw [prod_T_left]; simp
  rw [addSpin3_create hj hb hJ hS hW h0 (by norm_num), i1, i2]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]
  rw [sq_old hw (le_refl 0), d, d]
  module

/-- The commutator of `j₍₋₁₎` with the mode `1` of the new field of spin three, on old vectors. -/
theorem addSpin3_one_create (h0 : ∀ v : V, j₍0₎ v = 0) {w : V} (hw : w ∈ (commutantOf R j).carrier) :
    (2 : R) • (addSpin3 a b lam j J S W)₍1₎ (j₍-1₎ w) =
      j₍-1₎ ((2 : R) • (addSpin3 a b lam j J S W)₍1₎ w) - (2 * b) • j₍-1₎ (j₍-1₎ w) +
        (3 * a) • J₍-2₎ w + (a * lam) • j₍-2₎ w := by
  have i1 : (1 : ℤ) - 2 = -1 := by norm_num
  have i2 : (1 : ℤ) - 3 = -2 := by norm_num
  have d : ∀ x : V, (∂ x)₍-1₎ w = x₍-2₎ w := fun x => by
    have e : (-1 : ℤ) - 1 = -2 := by norm_num
    rw [prod_T_left, e]; simp
  have h2 := two_mul_ratHalf (R := R)
  rw [addSpin3_create hj hb hJ hS hW h0 (by norm_num), i1, i2]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]
  rw [sq_neg_one_old hw, d, d]
  match_scalars
  · ring
  · ring
  · linear_combination a * h2
  · linear_combination (-(a * lam)) * h2

/-- The commutator of `j₍₋₁₎` with the mode `0` of the new field of spin three, on old vectors. -/
theorem addSpin3_zero_create (h0 : ∀ v : V, j₍0₎ v = 0) {w : V} (hw : w ∈ (commutantOf R j).carrier) :
    (addSpin3 a b lam j J S W)₍0₎ (j₍-1₎ w) =
      j₍-1₎ ((addSpin3 a b lam j J S W)₍0₎ w) - (2 * b) • j₍-2₎ (j₍-1₎ w) + (2 * a) • J₍-3₎ w := by
  have i1 : (0 : ℤ) - 2 = -2 := by norm_num
  have i2 : (0 : ℤ) - 3 = -3 := by norm_num
  have d : ∀ x : V, (∂ x)₍-2₎ w = (2 : R) • x₍-3₎ w := fun x => by
    have e : (-2 : ℤ) - 1 = -3 := by norm_num
    rw [prod_T_left, e]; push_cast; rw [neg_neg]
  have h2 := two_mul_ratHalf (R := R)
  rw [addSpin3_create hj hb hJ hS hW h0 (by norm_num), i1, i2]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]
  rw [sq_neg_two_old hj hw, d, d]
  match_scalars
  · ring
  · ring
  · linear_combination a * h2
  · linear_combination (-(a * lam)) * h2

end Current

/-! #### Bilocal sums after adding a boson -/

section BilocalStep

variable {J : V}

/-- The bilocal sums of `J + j` on an old vector. -/
theorem bilocalSum_old (c : ℕ → R) (r : ℕ) {w : V} (hw : w ∈ (commutantOf R j).carrier) :
    bilocalSum c r (J + j) (J + j) w = bilocalSum c r J J w + bilocalSum c r j J w := by
  rw [bilocalSum_congr_mode c r (J + j) (y := J + j) (y' := J) fun k => by
    rw [map_add, LinearMap.add_apply, old_mode hw (by omega), add_zero], bilocalSum_add_left]

/-- The commutator of `j₍₋₁₎` with the bilocal sums of `J + j`. -/
theorem bilocalSum_create {b φ : R} (hj : IsCurrent (R := R) j φ) (hb : b * φ = -1)
    (hJ : J ∈ (commutantOf R j).carrier) (c : ℕ → R) (r : ℕ) (w : V) :
    b • bilocalSum c r (J + j) (J + j) (j₍-1₎ w) =
      b • j₍-1₎ (bilocalSum c r (J + j) (J + j) w) - c 0 • (J + j)₍-1 - (r : ℤ)₎ w := by
  obtain ⟨N, hN⟩ := truncation (𝕜 := R) (J + j) w
  obtain ⟨N', hN'⟩ := truncation (𝕜 := R) (J + j) (j₍-1₎ w)
  have h1 : ∀ k : ℕ, (J + j)₍(k : ℤ) + 1₎ (j₍-1₎ w) = j₍-1₎ ((J + j)₍(k : ℤ) + 1₎ w) +
      (if k = 0 then φ else 0) • w := fun k => by
    have e : ∀ v : V, (J + j)₍(k : ℤ) + 1₎ v = J₍(k : ℤ) + 1₎ v + j₍(k : ℤ) + 1₎ v := fun v => by
      rw [map_add, LinearMap.add_apply]
    rw [e, e, ← modes_comm hJ, hj.comm_int, map_add, ← add_assoc]
    congr 1
    rcases eq_or_ne k 0 with rfl | hk
    · rw [ite_eq_left (by norm_num), ite_eq_left rfl]
      congr 1
      push_cast; ring
    · rw [ite_eq_right (by omega), ite_eq_right hk, zero_smul]
  have h2 : ∀ (k : ℕ) (v : V), (J + j)₍-1 - (k : ℤ) - r₎ (j₍-1₎ v) =
      j₍-1₎ ((J + j)₍-1 - (k : ℤ) - r₎ v) := fun k v => by
    rw [map_add, LinearMap.add_apply, LinearMap.add_apply, ← modes_comm hJ,
      hj.comm_int_ne (by omega), map_add]
  rw [bilocalSum_eq_sum c r (J + j) (N := N + N' + 1) fun k hk => hN' _ (by omega),
    bilocalSum_eq_sum c r (J + j) (N := N + N' + 1) fun k hk => hN _ (by omega), map_sum]
  have h3 : ∀ k : ℕ, c k • (J + j)₍-1 - (k : ℤ) - r₎ ((J + j)₍(k : ℤ) + 1₎ (j₍-1₎ w)) =
      j₍-1₎ (c k • (J + j)₍-1 - (k : ℤ) - r₎ ((J + j)₍(k : ℤ) + 1₎ w)) +
        (if k = 0 then (c 0 * φ) • (J + j)₍-1 - (r : ℤ)₎ w else 0) := fun k => by
    rw [h1, map_add, h2, map_smul, map_smul, smul_add]
    congr 1
    rcases eq_or_ne k 0 with rfl | hk
    · rw [ite_eq_left rfl, ite_eq_left rfl, smul_smul, Nat.cast_zero, sub_zero]
    · rw [ite_eq_right hk, ite_eq_right hk, zero_smul, smul_zero]
  rw [Finset.sum_congr rfl fun k _ => h3 k, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left
    (Finset.mem_range.mpr (by omega)), smul_add, smul_smul]
  have e : b * (c 0 * φ) = -c 0 := by linear_combination c 0 * hb
  rw [e, neg_smul, ← sub_eq_add_neg]

/-! The commutators of the translation operator with the three bilocal sums that enter the closed formulas. -/

theorem bilocalSum_T_two {x : V} (h0 : J₍0₎ x = 0) :
    bilocalSum (fun k => (k : R) + 1) 0 J J (∂ x) = ∂ (bilocalSum (fun k => (k : R) + 1) 0 J J x) +
      bilocalSum (fun k => 2 * (k : R) + 3) 1 J J x := by
  rw [bilocalSum_T _ _ _ h0]
  congr 2; funext k; push_cast; ring

theorem bilocalSum_T_one {x : V} (h0 : J₍0₎ x = 0) :
    bilocalSum (fun k => 2 * (k : R) + 3) 1 J J (∂ x) =
      ∂ (bilocalSum (fun k => 2 * (k : R) + 3) 1 J J x) +
        (2 : R) • bilocalSum (fun k => (k : R) + 2) 2 J J x := by
  rw [bilocalSum_T _ _ _ h0, ← bilocalSum_smul_coeff]
  congr 2; funext k; push_cast; ring

theorem bilocalSum_T_zero {x : V} (h0 : J₍0₎ x = 0) :
    bilocalSum (fun k => (k : R) + 2) 2 J J (∂ x) = ∂ (bilocalSum (fun k => (k : R) + 2) 2 J J x) := by
  rw [bilocalSum_T _ _ _ h0]
  have e : (fun k : ℕ => (((k + 1 : ℕ) : R) + 2) * ((k : R) + 2) -
      ((k : R) + 2) * ((k : R) + 1 + ((2 : ℕ) : R))) = fun k : ℕ => 0 * ((k : R) + 2) := by
    funext k; push_cast; ring
  rw [e, bilocalSum_smul_coeff, zero_smul, add_zero]

end BilocalStep

/-! #### The closed formulas and the inductive step -/

/-- The closed formulas for the products `W₍ₙ₎t_s`, `n = 0, 1, 2`, of a field `W` of spin three with a sequence of
fields `t_s`, in terms of a current `J`. -/
structure MiuraProducts (a b lam : R) (J W : V) (t : ℕ → V) : Prop where
  two : ∀ s : ℕ, W₍2₎ (t s) = (a * (s * (lam + 1 - s))) • t s +
    (a * b) • bilocalSum (fun k => (k : R) + 1) 0 J J (t s)
  one : ∀ s : ℕ, (2 : R) • W₍1₎ (t s) = (2 * ((s : R) + 1)) • t (s + 1) + (a * (lam + 2)) • ∂ (t s) -
    (2 * b) • J₍-1₎ (t s) + (a * b) • bilocalSum (fun k => 2 * (k : R) + 3) 1 J J (t s)
  zero : ∀ s : ℕ, W₍0₎ (t s) = (2 : R) • ∂ (t (s + 1)) + a • ∂ (∂ (t s)) - (2 * b) • J₍-2₎ (t s) +
    (a * b) • bilocalSum (fun k => (k : R) + 2) 2 J J (t s)

/-- The zero mode of the current `J` vanishes on the fields `t_s`, and `S` acts on them as a stress tensor for which
`t_s` has weight `s`. -/
structure MiuraWeights (J S : V) (t : ℕ → V) : Prop where
  current : ∀ s : ℕ, J₍0₎ (t s) = 0
  stress_zero : ∀ s : ℕ, S₍0₎ (t s) = ∂ (t s)
  stress_one : ∀ s : ℕ, S₍1₎ (t s) = (s : R) • t s

section Main

variable {a b lam φ : R} {J S W : V} {t : ℕ → V} (hj : IsCurrent (R := R) j φ) (hb : b * φ = -1)
  (h0 : ∀ v : V, prod (𝕜 := R) 0 j v = 0) (hJ : J ∈ (commutantOf R j).carrier)
  (hS : S ∈ (commutantOf R j).carrier) (hW : W ∈ (commutantOf R j).carrier)
  (ht : ∀ s : ℕ, t s ∈ (commutantOf R j).carrier)
  (h : MiuraProducts a b lam J W t) (hw : MiuraWeights (R := R) J S t)

include hj hb h0 hJ hS hW ht h hw

/-- The inductive step for the products `W₍₂₎t_s`. -/
theorem step_two (s : ℕ) :
    (addSpin3 a b lam j J S W)₍2₎ (t (s + 1) + a • ∂ (t s) + b • j₍-1₎ (t s)) =
      (a * (((s + 1 : ℕ) : R) * (lam + 1 + 1 - ((s + 1 : ℕ) : R)))) •
        (t (s + 1) + a • ∂ (t s) + b • j₍-1₎ (t s)) +
      (a * b) • bilocalSum (fun k => (k : R) + 1) 0 (J + j) (J + j)
        (t (s + 1) + a • ∂ (t s) + b • j₍-1₎ (t s)) := by
  have hT : ∂ (t s) ∈ (commutantOf R j).carrier := (commutantOf R j).T_mem' (ht s)
  have hJT : J₍0₎ (∂ (t s)) = 0 := by
    rw [VertexAlgebraTools.prod_T_right, hw.current, map_zero, Int.cast_zero, zero_smul, add_zero]
  have e : (2 : ℤ) - 1 = 1 := by norm_num
  -- the values on the old vectors
  have w1 : W₍2₎ (∂ (t s)) = ∂ (W₍2₎ (t s)) + (2 : R) • W₍1₎ (t s) := by
    rw [VertexAlgebraTools.prod_T_right, e]; push_cast; rfl
  have s1 : S₍1₎ (∂ (t s)) = ((s : R) + 1) • ∂ (t s) := by
    rw [VertexAlgebraTools.prod_T_right, sub_self, hw.stress_one, hw.stress_zero, map_smul]; push_cast; module
  have b1 := bilocalSum_create hj hb hJ (fun k => (k : R) + 1) 0 (t s)
  have i0 : (-1 : ℤ) - ((0 : ℕ) : ℤ) = -1 := by norm_num
  rw [i0] at b1
  simp only [map_add, map_smul, bilocalSum_add_right, bilocalSum_smul_right]
  rw [addSpin3_two_old (ht (s + 1)) (hw.current _), addSpin3_two_old hT hJT,
    addSpin3_two_create hj hb hJ hS hW h0 (ht s), addSpin3_two_old (ht s) (hw.current s), b1,
    bilocalSum_old _ _ (ht (s + 1)), bilocalSum_old _ _ hT, bilocalSum_old _ _ (ht s),
    bilocalSum_T_two (hw.current s), w1, h.two, h.two, h.one, hw.stress_one, hw.stress_one, s1]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, Nat.cast_zero]
  push_cast
  module

/-- The inductive step for the products `W₍₁₎t_s`. -/
theorem step_one (s : ℕ) :
    (2 : R) • (addSpin3 a b lam j J S W)₍1₎ (t (s + 1) + a • ∂ (t s) + b • j₍-1₎ (t s)) =
      (2 * (((s + 1 : ℕ) : R) + 1)) • (t (s + 1 + 1) + a • ∂ (t (s + 1)) + b • j₍-1₎ (t (s + 1))) +
      (a * (lam + 1 + 2)) • ∂ (t (s + 1) + a • ∂ (t s) + b • j₍-1₎ (t s)) -
      (2 * b) • (J + j)₍-1₎ (t (s + 1) + a • ∂ (t s) + b • j₍-1₎ (t s)) +
      (a * b) • bilocalSum (fun k => 2 * (k : R) + 3) 1 (J + j) (J + j)
        (t (s + 1) + a • ∂ (t s) + b • j₍-1₎ (t s)) := by
  have hT : ∂ (t s) ∈ (commutantOf R j).carrier := (commutantOf R j).T_mem' (ht s)
  have hJT : J₍0₎ (∂ (t s)) = 0 := by
    rw [VertexAlgebraTools.prod_T_right, hw.current, map_zero, Int.cast_zero, zero_smul, add_zero]
  have e : (1 : ℤ) - 1 = 0 := by norm_num
  -- the values on the old vectors
  have w1 : (2 : R) • W₍1₎ (∂ (t s)) = ∂ ((2 : R) • W₍1₎ (t s)) + (2 : R) • W₍0₎ (t s) := by
    rw [VertexAlgebraTools.prod_T_right, e, map_smul]; push_cast; module
  have s1 : S₍0₎ (∂ (t s)) = ∂ (∂ (t s)) := by
    rw [VertexAlgebraTools.prod_T_right, hw.stress_zero, Int.cast_zero, zero_smul, add_zero]
  have b1 := bilocalSum_create hj hb hJ (fun k => 2 * (k : R) + 3) 1 (t s)
  have i0 : (-1 : ℤ) - ((1 : ℕ) : ℤ) = -2 := by norm_num
  rw [i0] at b1
  have lin : (2 : R) • (addSpin3 a b lam j J S W)₍1₎ (t (s + 1) + a • ∂ (t s) + b • j₍-1₎ (t s)) =
      (2 : R) • (addSpin3 a b lam j J S W)₍1₎ (t (s + 1)) +
      a • ((2 : R) • (addSpin3 a b lam j J S W)₍1₎ (∂ (t s))) +
      b • ((2 : R) • (addSpin3 a b lam j J S W)₍1₎ (j₍-1₎ (t s))) := by
    simp only [map_add, map_smul]; module
  rw [lin, addSpin3_one_old (ht (s + 1)) (hw.current _), addSpin3_one_old hT hJT,
    addSpin3_one_create hj hb hJ hS hW h0 (ht s), addSpin3_one_old (ht s) (hw.current s)]
  simp only [map_add, map_smul, bilocalSum_add_right, bilocalSum_smul_right, LinearMap.add_apply]
  rw [b1, bilocalSum_old _ _ (ht (s + 1)), bilocalSum_old _ _ hT, bilocalSum_old _ _ (ht s),
    bilocalSum_T_one (hw.current s), w1, h.one, h.one, h.zero, hw.stress_zero, hw.stress_zero, s1,
    ← modes_comm hJ]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, Nat.cast_zero, T_mode_neg_one]
  push_cast
  module

/-- The inductive step for the products `W₍₀₎t_s`. -/
theorem step_zero (s : ℕ) :
    (addSpin3 a b lam j J S W)₍0₎ (t (s + 1) + a • ∂ (t s) + b • j₍-1₎ (t s)) =
      (2 : R) • ∂ (t (s + 1 + 1) + a • ∂ (t (s + 1)) + b • j₍-1₎ (t (s + 1))) +
      a • ∂ (∂ (t (s + 1) + a • ∂ (t s) + b • j₍-1₎ (t s))) -
      (2 * b) • (J + j)₍-2₎ (t (s + 1) + a • ∂ (t s) + b • j₍-1₎ (t s)) +
      (a * b) • bilocalSum (fun k => (k : R) + 2) 2 (J + j) (J + j)
        (t (s + 1) + a • ∂ (t s) + b • j₍-1₎ (t s)) := by
  have hT : ∂ (t s) ∈ (commutantOf R j).carrier := (commutantOf R j).T_mem' (ht s)
  have hJT : J₍0₎ (∂ (t s)) = 0 := by
    rw [VertexAlgebraTools.prod_T_right, hw.current, map_zero, Int.cast_zero, zero_smul, add_zero]
  -- the values on the old vectors
  have w1 : W₍0₎ (∂ (t s)) = ∂ (W₍0₎ (t s)) := by
    rw [VertexAlgebraTools.prod_T_right, Int.cast_zero, zero_smul, add_zero]
  have b1 := bilocalSum_create hj hb hJ (fun k => (k : R) + 2) 2 (t s)
  have i0 : (-1 : ℤ) - ((2 : ℕ) : ℤ) = -3 := by norm_num
  rw [i0] at b1
  simp only [map_add, map_smul, bilocalSum_add_right, bilocalSum_smul_right, LinearMap.add_apply]
  rw [addSpin3_zero_old (ht (s + 1)) (hw.current _), addSpin3_zero_old hT hJT,
    addSpin3_zero_create hj hb hJ hS hW h0 (ht s), addSpin3_zero_old (ht s) (hw.current s), b1,
    bilocalSum_old _ _ (ht (s + 1)), bilocalSum_old _ _ hT, bilocalSum_old _ _ (ht s),
    bilocalSum_T_zero (hw.current s), w1, h.zero, h.zero, ← modes_comm hJ]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, Nat.cast_zero, T_mode_neg_one,
    T_mode_neg_two]
  module

/-- **The inductive step.** If the closed formulas hold for `J`, `W` and the fields `t_s`, they hold after adding a
boson. -/
theorem MiuraProducts.step (ht0 : t 0 = vac (𝕜 := R)) (ht1 : t 1 = b • J) {t' : ℕ → V}
    (h0' : t' 0 = vac (𝕜 := R)) (hs' : ∀ s : ℕ, t' (s + 1) = t (s + 1) + a • ∂ (t s) + b • j₍-1₎ (t s)) :
    MiuraProducts a b (lam + 1) (J + j) (addSpin3 a b lam j J S W) t' where
  two s := by
    cases s with
    | zero => rw [h0', bilocalSum_vac, prod_vac_nonneg _ _ (by norm_num), Nat.cast_zero]; module
    | succ s => rw [hs']; exact step_two hj hb h0 hJ hS hW ht h hw s
  one s := by
    cases s with
    | zero =>
      rw [h0', hs' 0, ht0, ht1, bilocalSum_vac, prod_vac_nonneg _ _ (by norm_num), T_vac,
        prod_vac_neg_one, prod_vac_neg_one, Nat.cast_zero]
      module
    | succ s => rw [hs' s, hs' (s + 1)]; exact step_one hj hb h0 hJ hS hW ht h hw s
  zero s := by
    cases s with
    | zero =>
      rw [h0', hs' 0, ht0, ht1, bilocalSum_vac, prod_vac_nonneg _ _ (by norm_num), T_vac,
        prod_vac_neg_one, prod_neg_two_vac]
      simp only [map_zero, smul_zero, add_zero, map_add, map_smul]
      module
    | succ s => rw [hs' s, hs' (s + 1)]; exact step_zero hj hb h0 hJ hS hW ht h hw s

end Main

end AddBoson

/-! ### The fields of low spin in terms of the Miura fields -/

section LowSpin

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]

local notation:max x:max "₍" n "₎" => prod (𝕜 := R) n x
local notation "∂" => T (𝕜 := R)

/-- The stress tensor in terms of the first two Miura fields. -/
def stressOf (a b lam : R) (J u₂ : V) : V :=
  u₂ - (ratHalf R * b) • J₍-1₎ J - (ratHalf R * (a * (lam - 1))) • ∂ J

/-- The field of spin three in terms of the first three Miura fields. -/
def spin3Of (a b lam : R) (J u₂ u₃ : V) : V :=
  u₃ - b • J₍-1₎ u₂ + (ratThird R * b ^ 2) • J₍-1₎ (J₍-1₎ J) -
    (ratHalf R * (a * (lam - 2))) • ∂ (stressOf a b lam J u₂) + (ratHalf R * (a * b)) • J₍-1₎ (∂ J) -
    (ratHalf R * ratThird R * (a ^ 2 * ((lam - 1) * (lam - 2)))) • ∂ (∂ J)

/-- The field of spin three after one step of the Miura recursion. -/
theorem spin3Of_succ (a b lam : R) {φ κ : R} {j J u₂ : V} (u₃ : V) (hj : IsCurrent (R := R) j φ)
    (hJ : J ∈ (commutantOf R j).carrier) (hJ' : IsCurrent (R := R) J κ) :
    spin3Of a b (lam + 1) (J + j) (u₂ + a • ∂ J + b • j₍-1₎ J) (u₃ + a • ∂ u₂ + b • j₍-1₎ u₂) =
      addSpin3 a b lam j J (stressOf a b lam J u₂) (spin3Of a b lam J u₂ u₃) := by
  have r1 : ∀ v : V, J₍-1₎ (j₍-1₎ v) = j₍-1₎ (J₍-1₎ v) := fun v => (modes_comm hJ _ _ v).symm
  have r2 : J₍-1₎ j = j₍-1₎ J := by
    have h := r1 (vac (𝕜 := R))
    rwa [prod_vac_neg_one, prod_vac_neg_one] at h
  have r3 : J₍-1₎ (∂ j) = j₍-2₎ J := by
    have h := (modes_comm hJ (-2) (-1) (vac (𝕜 := R))).symm
    rwa [prod_neg_two_vac, prod_vac_neg_one] at h
  have r5 := hj.T_sq
  have r6 := hJ'.T_sq
  unfold addSpin3 addSpin3Aux spin3Of stressOf
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, smul_add, smul_sub, T_mode_neg_one, r1, r2,
    r3, r5, r6]
  have h2 := two_mul_ratHalf (R := R)
  have h3 := three_mul_ratThird (R := R)
  match_scalars
  · ring
  · linear_combination (-a) * h2
  · ring
  · ring
  · linear_combination (b * a * (2 * ratHalf R + 1)) * h2
  · linear_combination (b * a * ratHalf R * (lam - 1)) * h2
  · linear_combination (b ^ 2) * h3
  · linear_combination (b ^ 2) * h3
  · ring
  · ring
  · linear_combination (a ^ 2 * (lam - 1) * ratHalf R * (1 + 2 * ratThird R)) * h2 -
      (a ^ 2 * (lam - 1) * ratHalf R ^ 2) * h3
  · linear_combination (ratHalf R * a * b * (lam - 1)) * h2
  · linear_combination (-(ratHalf R * a * b)) * h2
  · linear_combination (a ^ 2 * lam * (lam - 1) * ratHalf R * ratThird R) * h2 -
      (a ^ 2 * lam * (lam - 1) * ratHalf R ^ 2) * h3

end LowSpin

/-! ### Homomorphisms -/

section Hom

variable {R S V W : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] {σ : R →+* S}
  [AddCommGroup V] [Module R V] [VertexAlgebra R V] [AddCommGroup W] [Module S W] [VertexAlgebra S W]
  {f : V →ₛₗ[σ] W} (hf : IsVertexHom f)

include hf

/-- The image of a bilocal sum under a homomorphism. -/
theorem map_bilocalSum (c : ℕ → R) (r : ℕ) (x y v : V) :
    f (bilocalSum c r x y v) = bilocalSum (fun k => σ (c k)) r (f x) (f y) (f v) := by
  unfold bilocalSum
  rw [map_finiteSum_add f (bilocalSum_bounded c r x y v)]
  exact finiteSum_congr fun k => by rw [map_smulₛₗ, hf.map_prod, hf.map_prod]

theorem map_stressOf (a b lam : R) (J u₂ : V) :
    f (stressOf a b lam J u₂) = stressOf (σ a) (σ b) (σ lam) (f J) (f u₂) := by
  unfold stressOf
  simp only [map_sub, map_smulₛₗ, hf.map_prod, hf.map_T, map_mul, map_ratHalf, map_one]

theorem map_spin3Of (a b lam : R) (J u₂ u₃ : V) :
    f (spin3Of a b lam J u₂ u₃) = spin3Of (σ a) (σ b) (σ lam) (f J) (f u₂) (f u₃) := by
  unfold spin3Of
  simp only [map_sub, map_add, map_smulₛₗ, hf.map_prod, hf.map_T, map_mul, map_ratHalf, map_ratThird, map_one,
    map_pow, map_ofNat, map_stressOf hf]

/-- The image of the closed formulas under a homomorphism. -/
theorem MiuraProducts.map {a b lam : R} {J X : V} {t : ℕ → V} (h : MiuraProducts a b lam J X t) :
    MiuraProducts (σ a) (σ b) (σ lam) (f J) (f X) (fun s => f (t s)) where
  two s := by
    have h1 := congrArg f (h.two s)
    simpa only [map_add, map_sub, map_smulₛₗ, hf.map_prod, hf.map_T, map_bilocalSum hf, map_mul, map_natCast,
      map_one, map_ofNat] using h1
  one s := by
    have h1 := congrArg f (h.one s)
    simpa only [map_add, map_sub, map_smulₛₗ, hf.map_prod, hf.map_T, map_bilocalSum hf, map_mul, map_natCast,
      map_one, map_ofNat] using h1
  zero s := by
    have h1 := congrArg f (h.zero s)
    simpa only [map_add, map_sub, map_smulₛₗ, hf.map_prod, hf.map_T, map_bilocalSum hf, map_mul, map_natCast,
      map_one, map_ofNat] using h1

/-- If the closed formulas hold for the images under a homomorphism `f`, then `f` maps the two sides of each formula
to the same vector. -/
theorem MiuraProducts.reflect {a b lam : R} {J X : V} {t : ℕ → V}
    (h : MiuraProducts (σ a) (σ b) (σ lam) (f J) (f X) (fun s => f (t s))) (s : ℕ) :
    f (prod (𝕜 := R) 2 X (t s)) = f ((a * (s * (lam + 1 - s))) • t s +
        (a * b) • bilocalSum (fun k => (k : R) + 1) 0 J J (t s)) ∧
      f ((2 : R) • prod (𝕜 := R) 1 X (t s)) = f ((2 * ((s : R) + 1)) • t (s + 1) +
        (a * (lam + 2)) • T (𝕜 := R) (t s) - (2 * b) • prod (𝕜 := R) (-1) J (t s) +
          (a * b) • bilocalSum (fun k => 2 * (k : R) + 3) 1 J J (t s)) ∧
      f (prod (𝕜 := R) 0 X (t s)) = f ((2 : R) • T (𝕜 := R) (t (s + 1)) +
        a • T (𝕜 := R) (T (𝕜 := R) (t s)) - (2 * b) • prod (𝕜 := R) (-2) J (t s) +
          (a * b) • bilocalSum (fun k => (k : R) + 2) 2 J J (t s)) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [map_add, map_sub, map_smulₛₗ, hf.map_prod, hf.map_T, map_bilocalSum hf, map_mul, map_natCast,
      map_one, map_ofNat]
  · exact h.two s
  · exact h.one s
  · exact h.zero s

end Hom

/-! ### Free bosons -/

section Fock

variable {R : Type*} [CommRing R] [Algebra ℚ R] {p q φ : R}

local notation "u" => miura p q φ
local notation "e" => FreeBosons.embedSucc

variable (p q φ) in
/-- The field of spin three of `N` free bosons. -/
def bosonSpin3 (N : ℕ) : FreeBosons R N φ := spin3Of (-q) p (N : R) (u N 1) (u N 2) (u N 3)

/-- The stress tensor of `N` free bosons. -/
theorem bosonStress_eq (N : ℕ) :
    bosonStress p q φ N = stressOf (-q) p (N : R) (u N 1) (u N 2) := by
  unfold bosonStress stressOf
  module

variable (hp : p * φ = -1)
include hp

/-- The field of spin three of `N + 1` free bosons. -/
theorem bosonSpin3_succ (N : ℕ) : bosonSpin3 p q φ (N + 1) =
    addSpin3 (-q) p (N : R) (FreeBosons.J 0) (e (u N 1)) (e (bosonStress p q φ N))
      (e (bosonSpin3 p q φ N)) := by
  have hC : e (u N 1) ∈ (commutantOf R (FreeBosons.J (κ := φ) (0 : Fin (N + 1)))).carrier :=
    fun k => boson_embedSucc k _
  have hJ' : IsCurrent (R := R) (e (u N 1)) ((N : R) * φ) := by
    have h := isCurrent_miura (q := q) hp N
    refine ⟨?_, ?_, fun k hk => ?_⟩
    · rw [embed_prod, h.zero, map_zero]
    · rw [embed_prod, h.one, map_smul, embed_vac]
    · rw [embed_prod, h.ge_two k hk, map_zero]
  have key := spin3Of_succ (-q) p (N : R) (e (u N 3)) (u₂ := e (u N 2))
    (boson_current φ (0 : Fin (N + 1))) hC hJ'
  have hf := isVertexHom_of_hom (FreeBosons.embedSucc (𝕜 := R) (L := N) (κ := φ))
  have e1 := map_stressOf hf (-q) p (N : R) (u N 1) (u N 2)
  have e2 := map_spin3Of hf (-q) p (N : R) (u N 1) (u N 2) (u N 3)
  rw [← bosonStress_eq] at e1
  have e1' : e (bosonStress p q φ N) = stressOf (-q) p (N : R) (e (u N 1)) (e (u N 2)) := e1
  have e2' : e (bosonSpin3 p q φ N) = spin3Of (-q) p (N : R) (e (u N 1)) (e (u N 2)) (e (u N 3)) := e2
  rw [e1', e2', ← key]
  unfold bosonSpin3
  rw [miura_one_succ hp, miura_succ_succ, miura_succ_succ, Nat.cast_succ]
  congr 1 <;> module

/-- The Miura fields of the old bosons are homogeneous for the old stress tensor. -/
theorem miuraWeights_embed (N : ℕ) : MiuraWeights (R := R)
    (e (u N 1)) (e (bosonStress p q φ N)) (fun s => e (fockU p q φ N s)) where
  current s := by rw [embed_prod, miura_one_zero hp, map_zero]
  stress_zero s := by rw [embed_prod, bosonStress_zero hp, embed_T]
  stress_one s := by
    unfold fockU
    rw [embed_prod, map_smul, bosonStress_one hp, smul_comm, map_smul]

/-- **The closed formulas for `N` free bosons.** -/
theorem miuraProducts_boson (N : ℕ) :
    MiuraProducts (-q) p (N : R) (u N 1) (bosonSpin3 p q φ N) (fockU p q φ N) := by
  induction N with
  | zero =>
    have h0 := fockU_zero (q := q) hp 0
    have hz : ∀ (c : ℕ → R) (r : ℕ) (x y : FreeBosons R 0 φ), bilocalSum c r x y 0 = 0 :=
      fun c r x y => finiteSum_eq_zero fun k => by rw [map_zero, map_zero, smul_zero]
    refine ⟨fun s => ?_, fun s => ?_, fun s => ?_⟩ <;> cases s with
    | zero =>
      rw [h0, miura_rank_zero, bilocalSum_vac, prod_vac_nonneg _ _ (by norm_num)]
      simp [fockU_rank_zero, T_vac]
    | succ s => simp [fockU_rank_zero, hz]
  | succ N ih =>
    have hC : ∀ w : FreeBosons R N φ,
        e w ∈ (commutantOf R (FreeBosons.J (κ := φ) (0 : Fin (N + 1)))).carrier :=
      fun w k => boson_embedSucc k w
    have h1 : MiuraProducts (-q) p (N : R) (e (u N 1)) (e (bosonSpin3 p q φ N))
        (fun s => e (fockU p q φ N s)) :=
      ih.map (isVertexHom_of_hom (FreeBosons.embedSucc (𝕜 := R) (L := N) (κ := φ)))
    have h2 := h1.step (boson_current φ (0 : Fin (N + 1))) hp J₀_zero (hC (u N 1))
      (hC (bosonStress p q φ N)) (hC (bosonSpin3 p q φ N)) (fun s => hC (fockU p q φ N s))
      (miuraWeights_embed hp N) (t' := fockU p q φ (N + 1))
      (by rw [fockU_zero hp, embed_vac]) (by unfold fockU; rw [map_smul]) (fockU_zero hp _)
      (fockU_succ_succ N)
    rw [miura_one_succ hp, bosonSpin3_succ hp, Nat.cast_succ]
    exact h2

end Fock

end W1Infinity.MiuraOPE
