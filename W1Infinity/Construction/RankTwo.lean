module

public import W1Infinity.Construction.Monomials
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Closure under all products at rank two
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Fock

open scoped TensorProduct
open W1Infinity.Algebra W1Infinity.VOA

section L2Closure

variable {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜]

/-- The PBW submodule `PBWSpan α L ⊆ MultiHeisenbergVOA 𝕜 L (α + 1)`:
the `𝕜`-linear span of `{ evalMiuraPBW α L m | inFilt L m }`. -/
def PBWSpan (α : 𝕜) (L : ℕ) : Submodule 𝕜 (MultiHeisenbergVOA 𝕜 L (α + 1)) :=
  Submodule.span 𝕜 { v : MultiHeisenbergVOA 𝕜 L (α + 1) |
    ∃ m : WMonomial, inFilt L m ∧ v = evalMiuraPBW α L m }

theorem evalMiuraPBW_mem_PBWSpan (α : 𝕜) (L : ℕ) {m : WMonomial} (hm : inFilt L m) :
    evalMiuraPBW α L m ∈ PBWSpan α L :=
  Submodule.subset_span ⟨m, hm, rfl⟩

theorem vac_mem_PBWSpan (α : 𝕜) (L : ℕ) :
    MultiHeisenbergVOA.vac (𝕜 := 𝕜) (L := L) (κ := α + 1) ∈ PBWSpan α L := by
  have h0 : inFilt L 0 := fun _ hp => by simp at hp
  have hev : evalMiuraPBW α L 0 = MultiHeisenbergVOA.vac := by
    simp [evalMiuraPBW, wMonList_zero]
  exact hev ▸ evalMiuraPBW_mem_PBWSpan α L h0

/-- Right-translation commutator in any vertex algebra:
`a_{(n)} (T b) = T(a_{(n)} b) + n • a_{(n-1)} b`. -/
theorem prod_T_right {V : Type*} [AddCommGroup V] [Module 𝕜 V] [VertexSuperAlgebra 𝕜 V]
    (n : ℤ) (a b : V) :
    VertexSuperAlgebra.prod (𝕜 := 𝕜) n a (VertexSuperAlgebra.T (𝕜 := 𝕜) b) =
      VertexSuperAlgebra.T (𝕜 := 𝕜) (VertexSuperAlgebra.prod (𝕜 := 𝕜) n a b) +
        (n : 𝕜) • VertexSuperAlgebra.prod (𝕜 := 𝕜) (n - 1) a b := by
  have h := VertexSuperAlgebra.T_prod (𝕜 := 𝕜) n a b
  rw [VertexSuperAlgebra.prod_T_left] at h
  rw [h, neg_smul]; abel

/-- Helper: negative mode `a_{(-1-k)} b = k!⁻¹ • (T^k a)_{(-1)} b`. -/
theorem prod_neg_succ_eq_iter_T {V : Type*} [AddCommGroup V] [Module 𝕜 V] [VertexSuperAlgebra 𝕜 V]
    (k : ℕ) (a b : V) :
    VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1 - (k : ℤ)) a b =
      VOA.invFact 𝕜 k • VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1)
        (((VertexSuperAlgebra.T (𝕜 := 𝕜))^[k]) a) b := by
  rw [VertexSuperAlgebra.prod_iter_T_left, smul_smul, Int.cast_neg, Int.cast_one,
    genChoose_neg_one]
  have hcoeff : VOA.invFact 𝕜 k * ((-1 : 𝕜) ^ k * (k.factorial : 𝕜) * (-1 : 𝕜) ^ k) = 1 := by
    have hsq : (-1 : 𝕜) ^ k * (-1 : 𝕜) ^ k = 1 := by rw [← mul_pow]; norm_num
    calc VOA.invFact 𝕜 k * ((-1 : 𝕜) ^ k * (k.factorial : 𝕜) * (-1 : 𝕜) ^ k)
        = (VOA.invFact 𝕜 k * (k.factorial : 𝕜)) * ((-1 : 𝕜) ^ k * (-1 : 𝕜) ^ k) := by ring
      _ = 1 * 1 := by rw [VOA.invFact_mul_fact, hsq]
      _ = 1 := mul_one 1
  rw [hcoeff, one_smul]

/-- Explicit $L = 2$ spin-1 generator $W_1 = J_0 + J_1$. -/
abbrev W2_1 (α : 𝕜) : MultiHeisenbergVOA 𝕜 2 (α + 1) := MultiHeisenbergVOA.miuraU α 2 1

/-- Explicit $L = 2$ spin-2 generator $W_2 = J_0{}_{(-1)} J_1 - \alpha T J_1$. -/
abbrev W2_2 (α : 𝕜) : MultiHeisenbergVOA 𝕜 2 (α + 1) := MultiHeisenbergVOA.miuraU α 2 2

/-- Helper: explicit polynomial value of `W2_1 α` is `X (0, 0) + X (1, 0)`. -/
theorem W2_1_val (α : 𝕜) :
    (W2_1 α).val = MvPolynomial.X ((0 : Fin 2), 0) + MvPolynomial.X ((1 : Fin 2), 0) := by
  rw [W2_1, MultiHeisenbergVOA.miuraU_two_one, MultiHeisenbergVOA.add_val,
    MultiHeisenbergVOA.J_val, MultiHeisenbergVOA.J_val]

/-- Helper: explicit polynomial value of `W2_2 α` is `X (0, 0) * X (1, 0) - α • X (1, 1)`. -/
theorem W2_2_val (α : 𝕜) :
    (W2_2 α).val = MvPolynomial.X ((0 : Fin 2), 0) * MvPolynomial.X ((1 : Fin 2), 0) -
      α • MvPolynomial.X ((1 : Fin 2), 1) := by
  rw [W2_2, MultiHeisenbergVOA.miuraU_two_two, MultiHeisenbergVOA.sub_val,
    MultiHeisenbergVOA.smul_val, MultiHeisenbergVOA.prod_J,
    show (-1 : ℤ) = -1 - ((0 : ℕ) : ℤ) by omega, MultiHeisenbergVOA.aMode_neg_val,
    MultiHeisenbergVOA.J_val, MultiHeisenbergVOA.T_val, MultiHeisenbergVOA.J_val,
    MultiHeisenbergVOA.T_poly_X]
  simp

/-- Helper: `J i _{(n)} (J 0 _{(-1)} J 1)` for `n ≥ 0`. -/
private theorem J_prod_J0J1 (α : 𝕜) (i : Fin 2) (n : ℕ) :
    VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) (MultiHeisenbergVOA.J (κ := α + 1) i)
      (VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1) (MultiHeisenbergVOA.J 0) (MultiHeisenbergVOA.J 1)) =
    if n = 1 then
      (α + 1) • (if i = 0 then MultiHeisenbergVOA.J 1 else MultiHeisenbergVOA.J 0)
    else 0 := by
  apply MultiHeisenbergVOA.ext
  rw [MultiHeisenbergVOA.prod_J]
  cases n with
  | zero => simp [MultiHeisenbergVOA.aMode_zero]
  | succ n' =>
    rw [show ((n' + 1 : ℕ) : ℤ) = (n' : ℤ) + 1 by omega, MultiHeisenbergVOA.aMode_pos_val,
      MultiHeisenbergVOA.prod_J, show (-1 : ℤ) = -1 - ((0 : ℕ) : ℤ) by omega,
      MultiHeisenbergVOA.aMode_neg_val, MultiHeisenbergVOA.J_val, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_X, MvPolynomial.pderiv_X, Pi.single_apply, Pi.single_apply]
    cases n' with
    | zero =>
      simp only [zero_add, Nat.cast_one, one_mul, ↓reduceIte,
        MultiHeisenbergVOA.smul_val]
      fin_cases i
      · have hne : ((1 : Fin 2), (0 : ℕ)) ≠ ((0 : Fin 2), 0) := by decide
        simp [hne, MultiHeisenbergVOA.J_val]
      · have hne : ((0 : Fin 2), (0 : ℕ)) ≠ ((1 : Fin 2), 0) := by decide
        simp [hne, MultiHeisenbergVOA.J_val]
    | succ m =>
      have hne0 : ((0 : Fin 2), (0 : ℕ)) ≠ (i, m + 1) := fun h => by
        have := (Prod.mk.inj h).2; omega
      have hne1 : ((1 : Fin 2), (0 : ℕ)) ≠ (i, m + 1) := fun h => by
        have := (Prod.mk.inj h).2; omega
      simp [hne0, hne1]

/-- Helper: `J i _{(n)} (T (J 1))` for `n ≥ 0`. -/
private theorem J_prod_TJ1 (α : 𝕜) (i : Fin 2) (n : ℕ) :
    VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) (MultiHeisenbergVOA.J (κ := α + 1) i)
      (MultiHeisenbergVOA.T (MultiHeisenbergVOA.J 1)) =
    if n = 2 ∧ i = 1 then (2 * (α + 1)) • MultiHeisenbergVOA.vac else 0 := by
  apply MultiHeisenbergVOA.ext
  rw [MultiHeisenbergVOA.prod_J]
  cases n with
  | zero => simp [MultiHeisenbergVOA.aMode_zero]
  | succ n' =>
    rw [show ((n' + 1 : ℕ) : ℤ) = (n' : ℤ) + 1 by omega, MultiHeisenbergVOA.aMode_pos_val,
      MultiHeisenbergVOA.T_val, MultiHeisenbergVOA.J_val, MultiHeisenbergVOA.T_poly_X,
      Nat.zero_add, Nat.cast_one, one_smul, MvPolynomial.pderiv_X, Pi.single_apply]
    by_cases h : n' = 1 ∧ i = 1
    · rcases h with ⟨rfl, rfl⟩
      simp [MultiHeisenbergVOA.vac_val]
    · have hne : ((1 : Fin 2), (1 : ℕ)) ≠ (i, n') := fun heq => by
        have h1 := (Prod.mk.inj heq).1
        have h2 := (Prod.mk.inj heq).2
        exact h ⟨h2.symm, h1.symm⟩
      simp [hne, h]

/-- Explicit OPE $W_1 {}_{(n)} W_1$ for all $n \ge 0$. -/
theorem W2_1_prod_W2_1 (α : 𝕜) (n : ℕ) :
    VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) (W2_1 α) (W2_1 α) =
      if n = 1 then (2 * (α + 1)) • MultiHeisenbergVOA.vac else 0 := by
  rw [W2_1, MultiHeisenbergVOA.miuraU_two_one]
  simp only [map_add, LinearMap.add_apply]
  cases n with
  | zero => simp
  | succ n' =>
    cases n' with
    | zero =>
      simp only [Nat.zero_add, Nat.cast_one, MultiHeisenbergVOA.J_prod_one, ↓reduceIte,
        MultiHeisenbergVOA.vac_eq]
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      rw [ite_eq_right h01, ite_eq_right h10, zero_smul, add_zero, zero_add, ← add_smul]
      congr 1; ring
    | succ m =>
      have hge : (2 : ℤ) ≤ ((m + 2 : ℕ) : ℤ) := by omega
      rw [MultiHeisenbergVOA.J_prod_ge_two 0 0 hge, MultiHeisenbergVOA.J_prod_ge_two 1 0 hge,
        MultiHeisenbergVOA.J_prod_ge_two 0 1 hge, MultiHeisenbergVOA.J_prod_ge_two 1 1 hge,
        ite_eq_right (by omega), add_zero, add_zero]

/-- Explicit OPE $W_1 {}_{(n)} W_2$ for all $n \ge 0$. -/
theorem W2_1_prod_W2_2 (α : 𝕜) (n : ℕ) :
    VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) (W2_1 α) (W2_2 α) =
      if n = 1 then (α + 1) • W2_1 α
      else if n = 2 then (-2 * α * (α + 1)) • MultiHeisenbergVOA.vac
      else 0 := by
  rw [W2_1, W2_2, MultiHeisenbergVOA.miuraU_two_one, MultiHeisenbergVOA.miuraU_two_two]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, J_prod_J0J1, J_prod_TJ1]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  by_cases hn1 : n = 1
  · subst hn1
    simp only [↓reduceIte, h01, show (1 : ℕ) ≠ 2 by decide, false_and, smul_zero, sub_zero,
      zero_add, ← smul_add]
    congr 1; exact add_comm _ _
  · by_cases hn2 : n = 2
    · subst hn2
      simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, h01, and_false, and_true,
        zero_sub, zero_add, smul_smul, ← neg_smul]
      congr 1; ring
    · simp [hn1, hn2]

/-- Explicit OPE $W_2 {}_{(n)} W_1$ for all $n \ge 0$ (via `skew_symmetry`). -/
theorem W2_2_prod_W2_1 (α : 𝕜) (n : ℕ) :
    VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) (W2_2 α) (W2_1 α) =
      if n = 0 then (α + 1) • MultiHeisenbergVOA.T (W2_1 α)
      else if n = 1 then (α + 1) • W2_1 α
      else if n = 2 then (2 * α * (α + 1)) • MultiHeisenbergVOA.vac
      else 0 := by
  rw [VertexSuperAlgebra.skew_symmetry (𝕜 := 𝕜) (n : ℤ)
    (VertexAlgebra.proj_even_eq (W2_2 α)) (VertexAlgebra.proj_even_eq (W2_1 α)),
    Parity.koszulSign_even_left, one_smul]
  have hzero : ∀ j : ℕ, 3 ≤ n + j →
      (intSign 𝕜 ((n : ℤ) + 1 + j) * VOA.invFact 𝕜 j) •
        (((VertexSuperAlgebra.T (𝕜 := 𝕜))^[j])
          (VertexSuperAlgebra.prod (𝕜 := 𝕜) ((n : ℤ) + j) (W2_1 α) (W2_2 α))) = 0 := by
    intro j hj
    rw [show (n : ℤ) + (j : ℤ) = ((n + j : ℕ) : ℤ) by push_cast; rfl, W2_1_prod_W2_2,
      ite_eq_right (by omega), ite_eq_right (by omega)]
    have hT0 : ∀ k, ((VertexSuperAlgebra.T (𝕜 := 𝕜))^[k]) (0 : MultiHeisenbergVOA 𝕜 2 (α + 1)) = 0 := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]
    rw [hT0 j, smul_zero]
  rw [finiteSum_eq_sum_range (N := 3) (fun j hj => hzero j (by omega))]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Function.iterate_zero_apply, Function.iterate_succ_apply',
    VOA.invFact_zero, VOA.invFact_one, mul_one,
    show ∀ k : ℕ, (n : ℤ) + (k : ℤ) = ((n + k : ℕ) : ℤ) from fun k => by push_cast; rfl,
    W2_1_prod_W2_2, MultiHeisenbergVOA.T_eq]
  rcases n with _ | _ | _ | n'
  · simp only [show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 2 by decide, show (2 : ℕ) ≠ 1 by decide,
      ↓reduceIte, smul_zero, zero_add, map_smul, MultiHeisenbergVOA.T_vac, add_zero,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    rw [map_zero, smul_zero, add_zero, show intSign 𝕜 (1 + 1) = 1 by simp [intSign], one_smul]
  · simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, show (1 : ℕ) + 0 = 1 by rfl,
      show (1 : ℕ) + 1 = 2 by rfl, show (1 : ℕ) + 2 = 3 by rfl, show (2 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, map_zero, map_smul,
      MultiHeisenbergVOA.T_vac, smul_zero, add_zero, Nat.cast_zero, Nat.cast_one]
    rw [show intSign 𝕜 (1 + 1) = 1 by simp [intSign], one_smul]
  · simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
      show (2 : ℕ) + 0 = 2 by rfl, show (2 : ℕ) + 1 = 3 by rfl, show (2 : ℕ) + 2 = 4 by rfl,
      show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 1 by decide,
      show (4 : ℕ) ≠ 2 by decide, map_zero, smul_zero, add_zero, smul_smul,
      Nat.cast_zero, Nat.cast_ofNat]
    rw [show intSign 𝕜 (2 + 1) = -1 by simp [intSign]]; congr 1; ring
  · simp only [show n' + 3 ≠ 0 by omega, show n' + 3 ≠ 1 by omega, show n' + 3 ≠ 2 by omega,
      show n' + 3 + 1 ≠ 1 by omega, show n' + 3 + 1 ≠ 2 by omega,
      show n' + 3 + 2 ≠ 1 by omega, show n' + 3 + 2 ≠ 2 by omega,
      ↓reduceIte, map_zero, smul_zero, add_zero]

/-- **Explicit OPE $W_2 {}_{(n)} W_2$ for all $n \ge 0$** (the Virasoro + Heisenberg subalgebra):
- $n = 0$: $\frac{\alpha+1}{2} T\bigl(W_1 {}_{(-1)} W_1 - 2 W_2 - 2\alpha T W_1\bigr)$,
- $n = 1$: $(\alpha+1) \bigl(W_1 {}_{(-1)} W_1 - 2 W_2 - 2\alpha T W_1\bigr)$,
- $n = 2$: $0$,
- $n = 3$: $(\alpha+1)(\alpha + 1 - 6\alpha^2) |0\rangle$,
- $n \ge 4$: $0$. -/
theorem W2_2_prod_W2_2 (α : 𝕜) (n : ℕ) :
    VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) (W2_2 α) (W2_2 α) =
      if n = 0 then
        (algebraMap ℚ 𝕜 (2⁻¹) * (α + 1)) •
          MultiHeisenbergVOA.T (VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1) (W2_1 α) (W2_1 α) -
            (2 : 𝕜) • W2_2 α - (2 * α) • MultiHeisenbergVOA.T (W2_1 α))
      else if n = 1 then
        (α + 1) • (VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1) (W2_1 α) (W2_1 α) -
          (2 : 𝕜) • W2_2 α - (2 * α) • MultiHeisenbergVOA.T (W2_1 α))
      else if n = 3 then
        ((α + 1) * (α + 1 - 6 * α ^ 2)) • MultiHeisenbergVOA.vac
      else 0 := by
  let A : MultiHeisenbergVOA 𝕜 2 (α + 1) :=
    VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1) (MultiHeisenbergVOA.J 0) (MultiHeisenbergVOA.J 1)
  let B : MultiHeisenbergVOA 𝕜 2 (α + 1) := MultiHeisenbergVOA.T (MultiHeisenbergVOA.J 1)
  have hW2 : W2_2 α = A - α • B := MultiHeisenbergVOA.miuraU_two_two α
  have hJA : ∀ (i : Fin 2) (k : ℕ), MultiHeisenbergVOA.aMode (κ := α + 1) i (k : ℤ) A =
      if k = 1 then (α + 1) • (if i = 0 then MultiHeisenbergVOA.J 1 else MultiHeisenbergVOA.J 0)
      else 0 := fun i k => by
    rw [← MultiHeisenbergVOA.prod_J]; exact J_prod_J0J1 α i k
  have hJB : ∀ (i : Fin 2) (k : ℕ), MultiHeisenbergVOA.aMode (κ := α + 1) i (k : ℤ) B =
      if k = 2 ∧ i = 1 then (2 * (α + 1)) • MultiHeisenbergVOA.vac else 0 := fun i k => by
    rw [← MultiHeisenbergVOA.prod_J]; exact J_prod_TJ1 α i k
  have hA_prod : ∀ (v : MultiHeisenbergVOA 𝕜 2 (α + 1)),
      VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) A v =
        finiteSum fun j =>
          MultiHeisenbergVOA.aMode 0 (-1 - (j : ℤ))
            (MultiHeisenbergVOA.aMode 1 ((n + j : ℕ) : ℤ) v) +
          MultiHeisenbergVOA.aMode 1 ((n : ℤ) - 1 - (j : ℤ))
            (MultiHeisenbergVOA.aMode 0 (j : ℤ) v) := by
    intro v
    rw [VertexSuperAlgebra.borcherds_normal_order (𝕜 := 𝕜) v (n : ℤ)
      (VertexAlgebra.proj_even_eq _) (VertexAlgebra.proj_even_eq _)]
    refine finiteSum_congr fun j => ?_
    rw [Parity.koszulSign_even_left, one_smul,
      MultiHeisenbergVOA.prod_J, MultiHeisenbergVOA.prod_J,
      MultiHeisenbergVOA.prod_J, MultiHeisenbergVOA.prod_J,
      show (n : ℤ) + (j : ℤ) = ((n + j : ℕ) : ℤ) by push_cast; rfl]
  have hAA : VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) A A =
      if n = 0 then
        (α + 1) • ⟨MvPolynomial.X ((0 : Fin 2), 1) * MvPolynomial.X ((0 : Fin 2), 0) +
          MvPolynomial.X ((1 : Fin 2), 1) * MvPolynomial.X ((1 : Fin 2), 0)⟩
      else if n = 1 then
        (α + 1) • ⟨MvPolynomial.X ((0 : Fin 2), 0) * MvPolynomial.X ((0 : Fin 2), 0) +
          MvPolynomial.X ((1 : Fin 2), 0) * MvPolynomial.X ((1 : Fin 2), 0)⟩
      else if n = 3 then ((α + 1) * (α + 1)) • MultiHeisenbergVOA.vac
      else 0 := by
    rw [hA_prod A]
    have htr : ∀ j : ℕ, 2 ≤ j →
        MultiHeisenbergVOA.aMode 0 (-1 - (j : ℤ)) (MultiHeisenbergVOA.aMode 1 ((n + j : ℕ) : ℤ) A) +
          MultiHeisenbergVOA.aMode 1 ((n : ℤ) - 1 - (j : ℤ)) (MultiHeisenbergVOA.aMode 0 (j : ℤ) A) = 0 := by
      intro j hj
      rw [hJA, hJA, ite_eq_right (by omega), ite_eq_right (by omega), map_zero, map_zero, add_zero]
    rw [finiteSum_eq_sum_range (N := 2) htr]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      hJA, show (0 : ℕ) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      map_zero, add_zero]
    rcases n with _ | _ | _ | _ | n'
    · apply MultiHeisenbergVOA.ext
      simp only [show (0 : ℕ) + 1 = 1 by rfl, show (0 : ℕ) ≠ 1 by decide,
        ↓reduceIte, map_zero, map_smul, zero_add, MultiHeisenbergVOA.add_val,
        MultiHeisenbergVOA.smul_val, Nat.cast_zero,
        show (0 : ℤ) - 1 - ((1 : ℕ) : ℤ) = -1 - ((1 : ℕ) : ℤ) by omega,
        MultiHeisenbergVOA.aMode_neg_val, MultiHeisenbergVOA.J_val, smul_add]
    · apply MultiHeisenbergVOA.ext
      simp only [show (1 : ℕ) + 0 = 1 by rfl, show (1 : ℕ) + 1 = 2 by rfl, show (2 : ℕ) ≠ 1 by decide,
        show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, map_zero, map_smul, zero_add,
        MultiHeisenbergVOA.add_val, MultiHeisenbergVOA.smul_val, Nat.cast_one,
        show (1 : ℤ) - 1 - 1 = -1 - ((0 : ℕ) : ℤ) by omega,
        MultiHeisenbergVOA.aMode_neg_val, MultiHeisenbergVOA.J_val, smul_add]
    · simp only [show (2 : ℕ) + 0 = 2 by rfl, show (2 : ℕ) + 1 = 3 by rfl, show (2 : ℕ) ≠ 1 by decide,
        show (3 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 3 by decide,
        ↓reduceIte, map_zero, zero_add, Nat.cast_ofNat, Nat.cast_one,
        show (2 : ℤ) - 1 - 1 = 0 by omega, MultiHeisenbergVOA.aMode_zero, LinearMap.zero_apply]
    · apply MultiHeisenbergVOA.ext
      simp only [show (3 : ℕ) + 0 = 3 by rfl, show (3 : ℕ) + 1 = 4 by rfl, show (3 : ℕ) ≠ 1 by decide,
        show (4 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 0 by decide, ↓reduceIte, map_zero, zero_add,
        map_smul, Nat.cast_ofNat, Nat.cast_one, show (3 : ℤ) - 1 - 1 = ((0 : ℕ) : ℤ) + 1 by omega,
        MultiHeisenbergVOA.aMode_pos_val, MultiHeisenbergVOA.J_val, MvPolynomial.pderiv_X,
        Pi.single_apply, MultiHeisenbergVOA.smul_val, MultiHeisenbergVOA.vac_val,
        one_mul, smul_smul]
    · apply MultiHeisenbergVOA.ext
      simp only [show n' + 4 + 0 ≠ 1 by omega, show n' + 4 + 1 ≠ 1 by omega,
        show n' + 4 ≠ 0 by omega, show n' + 4 ≠ 3 by omega,
        ↓reduceIte, map_zero, zero_add, map_smul, MultiHeisenbergVOA.smul_val]
      rw [show ((n' + 4 : ℕ) : ℤ) - 1 - (1 : ℕ) = ((n' + 1 : ℕ) : ℤ) + 1 by omega,
        MultiHeisenbergVOA.aMode_pos_val, MultiHeisenbergVOA.J_val,
        MvPolynomial.pderiv_X_of_ne (fun h => by have := (Prod.mk.inj h).2; omega),
        smul_zero, smul_zero, MultiHeisenbergVOA.zero_val]
  have hAB : VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) A B =
      if n = 0 then (2 * (α + 1)) • ⟨MvPolynomial.X ((0 : Fin 2), 2)⟩
      else if n = 1 then (2 * (α + 1)) • ⟨MvPolynomial.X ((0 : Fin 2), 1)⟩
      else if n = 2 then (2 * (α + 1)) • ⟨MvPolynomial.X ((0 : Fin 2), 0)⟩
      else 0 := by
    rw [hA_prod B]
    have htr : ∀ j : ℕ, 3 ≤ j →
        MultiHeisenbergVOA.aMode 0 (-1 - (j : ℤ)) (MultiHeisenbergVOA.aMode 1 ((n + j : ℕ) : ℤ) B) +
          MultiHeisenbergVOA.aMode 1 ((n : ℤ) - 1 - (j : ℤ)) (MultiHeisenbergVOA.aMode 0 (j : ℤ) B) = 0 := by
      intro j hj
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      rw [hJB, hJB, ite_eq_right (fun h => by omega), ite_eq_right (fun h => h01 h.2),
        map_zero, map_zero, add_zero]
    rw [finiteSum_eq_sum_range (N := 3) htr]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      hJB, show (0 : Fin 2) ≠ 1 by decide, and_false, and_true, ↓reduceIte,
      map_zero, add_zero]
    rcases n with _ | _ | _ | n'
    · apply MultiHeisenbergVOA.ext
      simp only [show (0 : ℕ) + 1 = 1 by rfl, show (0 : ℕ) + 2 = 2 by rfl,
        show (0 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, map_zero, zero_add,
        map_smul, MultiHeisenbergVOA.smul_val, MultiHeisenbergVOA.aMode_neg_val,
        MultiHeisenbergVOA.vac_val, mul_one]
    · apply MultiHeisenbergVOA.ext
      simp only [show (1 : ℕ) + 0 = 1 by rfl, show (1 : ℕ) + 1 = 2 by rfl, show (1 : ℕ) + 2 = 3 by rfl,
        show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, show (3 : ℕ) ≠ 2 by decide,
        ↓reduceIte, map_zero, zero_add, add_zero, map_smul, MultiHeisenbergVOA.smul_val,
        MultiHeisenbergVOA.aMode_neg_val, MultiHeisenbergVOA.vac_val, mul_one]
    · apply MultiHeisenbergVOA.ext
      simp only [show (2 : ℕ) + 0 = 2 by rfl, show (2 : ℕ) + 1 = 3 by rfl, show (2 : ℕ) + 2 = 4 by rfl,
        show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
        show (4 : ℕ) ≠ 2 by decide, ↓reduceIte, map_zero, add_zero, map_smul,
        MultiHeisenbergVOA.smul_val, MultiHeisenbergVOA.aMode_neg_val,
        MultiHeisenbergVOA.vac_val, mul_one]
    · simp only [show n' + 3 + 0 ≠ 2 by omega, show n' + 3 + 1 ≠ 2 by omega,
        show n' + 3 + 2 ≠ 2 by omega, show n' + 3 ≠ 0 by omega, show n' + 3 ≠ 1 by omega,
        ↓reduceIte, map_zero, add_zero]
  have hBA : VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) B A =
      if n = 2 then (-2 * (α + 1)) • ⟨MvPolynomial.X ((0 : Fin 2), 0)⟩ else 0 := by
    change VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ)
      (VertexSuperAlgebra.T (𝕜 := 𝕜) (MultiHeisenbergVOA.J 1)) A = _
    rw [VertexSuperAlgebra.prod_T_left]
    cases n with
    | zero => simp
    | succ n' =>
      rw [show ((n' + 1 : ℕ) : ℤ) - 1 = (n' : ℤ) by omega, J_prod_J0J1]
      by_cases h : n' = 1
      · subst h
        apply MultiHeisenbergVOA.ext
        simp only [show (1 : ℕ) + 1 = 2 by rfl, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
          MultiHeisenbergVOA.smul_val, MultiHeisenbergVOA.J_val, smul_smul]
        congr 1; push_cast; ring
      · have hne : n' + 1 ≠ 2 := by omega
        simp [h, hne]
  have hBB : VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) B B =
      if n = 3 then (-6 * (α + 1)) • MultiHeisenbergVOA.vac else 0 := by
    change VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ)
      (VertexSuperAlgebra.T (𝕜 := 𝕜) (MultiHeisenbergVOA.J 1)) B = _
    rw [VertexSuperAlgebra.prod_T_left]
    cases n with
    | zero => simp
    | succ n' =>
      rw [show ((n' + 1 : ℕ) : ℤ) - 1 = (n' : ℤ) by omega, J_prod_TJ1]
      by_cases h : n' = 2
      · subst h
        simp only [show (2 : ℕ) + 1 = 3 by rfl, ↓reduceIte, and_self, smul_smul]
        congr 1; push_cast; ring
      · have hne : n' + 1 ≠ 3 := by omega
        simp [h, hne]
  have hexp : VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) (W2_2 α) (W2_2 α) =
      VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) A A -
        α • VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) A B -
        α • (VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) B A -
          α • VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) B B) := by
    rw [hW2]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_sub]
    abel
  rw [hexp, hAA, hAB, hBA, hBB]
  -- Compute polynomial value of `Q := W1_(-1) W1 - 2 • W2 - 2α • T W1`.
  have hW1W1 : (VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1) (W2_1 α) (W2_1 α)).val =
      (MvPolynomial.X ((0 : Fin 2), 0) + MvPolynomial.X ((1 : Fin 2), 0)) *
        (MvPolynomial.X ((0 : Fin 2), 0) + MvPolynomial.X ((1 : Fin 2), 0)) := by
    simp only [W2_1, MultiHeisenbergVOA.miuraU_two_one, map_add, LinearMap.add_apply,
      MultiHeisenbergVOA.prod_J, MultiHeisenbergVOA.add_val]
    rw [show (-1 : ℤ) = -1 - ((0 : ℕ) : ℤ) by omega]
    simp only [MultiHeisenbergVOA.aMode_neg_val, MultiHeisenbergVOA.J_val]
    ring
  have hTW1 : (MultiHeisenbergVOA.T (W2_1 α)).val =
      MvPolynomial.X ((0 : Fin 2), 1) + MvPolynomial.X ((1 : Fin 2), 1) := by
    rw [MultiHeisenbergVOA.T_val, W2_1_val, map_add, MultiHeisenbergVOA.T_poly_X,
      MultiHeisenbergVOA.T_poly_X]
    simp
  have hQ_val : (VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1) (W2_1 α) (W2_1 α) -
      (2 : 𝕜) • W2_2 α - (2 * α) • MultiHeisenbergVOA.T (W2_1 α)).val =
      MvPolynomial.X ((0 : Fin 2), 0) * MvPolynomial.X ((0 : Fin 2), 0) +
        MvPolynomial.X ((1 : Fin 2), 0) * MvPolynomial.X ((1 : Fin 2), 0) -
        (2 * α) • MvPolynomial.X ((0 : Fin 2), 1) := by
    rw [MultiHeisenbergVOA.sub_val, MultiHeisenbergVOA.sub_val, MultiHeisenbergVOA.smul_val,
      MultiHeisenbergVOA.smul_val, hW1W1, W2_2_val, hTW1]
    simp only [Algebra.smul_def, map_mul, map_ofNat]
    ring
  have hTQ_val : (MultiHeisenbergVOA.T (VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1) (W2_1 α) (W2_1 α) -
      (2 : 𝕜) • W2_2 α - (2 * α) • MultiHeisenbergVOA.T (W2_1 α))).val =
      (2 : 𝕜) • (MvPolynomial.X ((0 : Fin 2), 1) * MvPolynomial.X ((0 : Fin 2), 0) +
        MvPolynomial.X ((1 : Fin 2), 1) * MvPolynomial.X ((1 : Fin 2), 0) -
        (2 * α) • MvPolynomial.X ((0 : Fin 2), 2)) := by
    rw [MultiHeisenbergVOA.T_val, hQ_val, map_sub, map_add, map_smul,
      MultiHeisenbergVOA.T_poly_mul, MultiHeisenbergVOA.T_poly_mul,
      MultiHeisenbergVOA.T_poly_X, MultiHeisenbergVOA.T_poly_X, MultiHeisenbergVOA.T_poly_X]
    simp only [Nat.zero_add, Nat.cast_one, show ((1 + 1 : ℕ) : 𝕜) = 2 by norm_num,
      Algebra.smul_def, map_one, map_mul, map_ofNat]
    ring
  apply MultiHeisenbergVOA.ext
  rcases n with _ | _ | _ | _ | n'
  · -- n = 0
    simp only [↓reduceIte, show (0 : ℕ) ≠ 2 by decide,
      show (0 : ℕ) ≠ 3 by decide, smul_zero, sub_zero, MultiHeisenbergVOA.sub_val,
      MultiHeisenbergVOA.smul_val, hTQ_val, smul_smul]
    have h2inv : algebraMap ℚ 𝕜 (2⁻¹) * (α + 1) * (2 : 𝕜) = α + 1 := by
      rw [show (2 : 𝕜) = algebraMap ℚ 𝕜 2 by rw [map_ofNat]]
      calc algebraMap ℚ 𝕜 (2⁻¹) * (α + 1) * algebraMap ℚ 𝕜 2
          = (algebraMap ℚ 𝕜 (2⁻¹) * algebraMap ℚ 𝕜 2) * (α + 1) := by ring
        _ = algebraMap ℚ 𝕜 (2⁻¹ * 2) * (α + 1) := by rw [← map_mul]
        _ = α + 1 := by norm_num
    rw [h2inv]
    simp only [Algebra.smul_def, map_add, map_mul, map_one, map_ofNat]; ring
  · -- n = 1
    simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide,
      show (1 : ℕ) ≠ 3 by decide, smul_zero, sub_zero, MultiHeisenbergVOA.sub_val,
      MultiHeisenbergVOA.smul_val, hQ_val]
    simp only [Algebra.smul_def, map_add, map_mul, map_one, map_ofNat]; ring
  · -- n = 2
    simp only [↓reduceIte, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
      show (2 : ℕ) ≠ 3 by decide, smul_zero, sub_zero, zero_sub,
      MultiHeisenbergVOA.sub_val, MultiHeisenbergVOA.neg_val, MultiHeisenbergVOA.smul_val,
      MultiHeisenbergVOA.zero_val]
    simp only [Algebra.smul_def, map_add, map_mul, map_neg, map_one, map_ofNat]; ring
  · -- n = 3
    simp only [↓reduceIte, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 2 by decide, smul_zero, sub_zero, zero_sub,
      MultiHeisenbergVOA.sub_val, MultiHeisenbergVOA.neg_val, MultiHeisenbergVOA.smul_val,
      MultiHeisenbergVOA.vac_val]
    simp only [Algebra.smul_def, map_add, map_sub, map_mul, map_neg, map_one, map_ofNat, map_pow]
    ring
  · -- n ≥ 4
    simp [show n' + 4 ≠ 2 by omega, show n' + 4 ≠ 3 by omega]

/-- Helper generator selector for $L = 2$: `0 ↦ W2_1 α`, `1 ↦ W2_2 α`. -/
def W2Gen (α : 𝕜) : Fin 2 → MultiHeisenbergVOA 𝕜 2 (α + 1)
  | ⟨0, _⟩ => W2_1 α
  | ⟨1, _⟩ => W2_2 α

/-- Arbitrary-order normally-ordered product of $T^r W_{a+1}$ over a list `l : List (Fin 2 × ℕ)`. -/
def foldW2 (α : 𝕜) (l : List (Fin 2 × ℕ)) : MultiHeisenbergVOA 𝕜 2 (α + 1) :=
  l.foldr (fun p acc =>
    VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1)
      (((MultiHeisenbergVOA.T (L := 2) (κ := α + 1))^[p.2]) (W2Gen α p.1)) acc)
    MultiHeisenbergVOA.vac

private theorem foldW2_cons (α : 𝕜) (p : Fin 2 × ℕ) (tl : List (Fin 2 × ℕ)) :
    foldW2 α (p :: tl) =
      VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1)
        (((MultiHeisenbergVOA.T (L := 2) (κ := α + 1))^[p.2]) (W2Gen α p.1))
        (foldW2 α tl) := rfl

/-- Spin-degree (`listDegW2 l`) of a list of $L = 2$ generators: `∑ (a + 1)` over `(a, r) ∈ l`. -/
def listDegW2 (l : List (Fin 2 × ℕ)) : ℕ :=
  (l.map fun p => p.1.1 + 1).sum

private theorem listDegW2_cons (p : Fin 2 × ℕ) (tl : List (Fin 2 × ℕ)) :
    listDegW2 (p :: tl) = (p.1.1 + 1) + listDegW2 tl := rfl

/-- Filtered span `UnordW2Le α d`: `𝕜`-span of `{ foldW2 α l | listDegW2 l ≤ d }`. -/
def UnordW2Le (α : 𝕜) (d : ℕ) : Submodule 𝕜 (MultiHeisenbergVOA 𝕜 2 (α + 1)) :=
  Submodule.span 𝕜 { v | ∃ l : List (Fin 2 × ℕ), listDegW2 l ≤ d ∧ v = foldW2 α l }

/-- Full unordered normally-ordered span `UnordW2 α`: `𝕜`-span of `{ foldW2 α l }`. -/
def UnordW2 (α : 𝕜) : Submodule 𝕜 (MultiHeisenbergVOA 𝕜 2 (α + 1)) :=
  Submodule.span 𝕜 { v | ∃ l : List (Fin 2 × ℕ), v = foldW2 α l }

private theorem UnordW2Le_mono (α : 𝕜) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    UnordW2Le α d₁ ≤ UnordW2Le α d₂ :=
  Submodule.span_mono fun _ ⟨l, hl, hv⟩ => ⟨l, le_trans hl h, hv⟩

private theorem UnordW2Le_le_UnordW2 (α : 𝕜) (d : ℕ) : UnordW2Le α d ≤ UnordW2 α :=
  Submodule.span_mono fun _ ⟨l, _, hv⟩ => ⟨l, hv⟩

private theorem vac_mem_UnordW2Le (α : 𝕜) (d : ℕ) :
    MultiHeisenbergVOA.vac (𝕜 := 𝕜) (L := 2) (κ := α + 1) ∈ UnordW2Le α d :=
  Submodule.subset_span ⟨[], Nat.zero_le d, rfl⟩

private theorem T_mem_UnordW2Le (α : 𝕜) (d : ℕ) {v : MultiHeisenbergVOA 𝕜 2 (α + 1)}
    (hv : v ∈ UnordW2Le α d) : MultiHeisenbergVOA.T v ∈ UnordW2Le α d := by
  induction hv using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  | mem x hx =>
    rcases hx with ⟨l, hl, rfl⟩
    induction l generalizing d with
    | nil =>
      change MultiHeisenbergVOA.T MultiHeisenbergVOA.vac ∈ _
      rw [MultiHeisenbergVOA.T_vac]; exact Submodule.zero_mem _
    | cons hd tl ihtl =>
      rw [foldW2_cons, ← MultiHeisenbergVOA.T_eq, VertexSuperAlgebra.T_prod, MultiHeisenbergVOA.T_eq]
      rw [listDegW2_cons] at hl
      refine Submodule.add_mem _ ?_ ?_
      · rw [← Function.iterate_succ_apply' (MultiHeisenbergVOA.T (L := 2) (κ := α + 1)) hd.2]
        exact Submodule.subset_span ⟨(hd.1, hd.2 + 1) :: tl, by rw [listDegW2_cons]; exact hl, rfl⟩
      · have hTtl := ihtl (listDegW2 tl) (le_refl _)
        have hstep : ∀ w ∈ UnordW2Le α (listDegW2 tl),
            VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1)
              (((MultiHeisenbergVOA.T (L := 2) (κ := α + 1))^[hd.2]) (W2Gen α hd.1)) w ∈
              UnordW2Le α d := by
          intro w hw
          induction hw using Submodule.span_induction with
          | zero => rw [map_zero]; exact Submodule.zero_mem _
          | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
          | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
          | mem a ha =>
            rcases ha with ⟨l', hl', rfl⟩
            refine Submodule.subset_span ⟨hd :: l', ?_, rfl⟩
            rw [listDegW2_cons]; omega
        exact hstep _ hTtl

private theorem iter_T_mem_UnordW2Le (α : 𝕜) (d r : ℕ) {v : MultiHeisenbergVOA 𝕜 2 (α + 1)}
    (hv : v ∈ UnordW2Le α d) : ((MultiHeisenbergVOA.T (L := 2) (κ := α + 1))^[r]) v ∈ UnordW2Le α d := by
  induction r with
  | zero => exact hv
  | succ r ih => rw [Function.iterate_succ_apply']; exact T_mem_UnordW2Le α d ih

private theorem prepend_mem_UnordW2Le (α : 𝕜) (a : Fin 2) (r d : ℕ)
    {v : MultiHeisenbergVOA 𝕜 2 (α + 1)} (hv : v ∈ UnordW2Le α d) :
    VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1)
      (((MultiHeisenbergVOA.T (L := 2) (κ := α + 1))^[r]) (W2Gen α a)) v ∈
      UnordW2Le α (d + (a.1 + 1)) := by
  induction hv using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  | mem x hx =>
    rcases hx with ⟨l, hl, rfl⟩
    refine Submodule.subset_span ⟨(a, r) :: l, ?_, rfl⟩
    rw [listDegW2_cons]; dsimp only; omega

/-- Helper: `a_{(n)} (T^s b)` is a linear combination of `T^t (a_{(m)} b)` with `m ≤ n`. -/
private theorem prod_iter_T_right_mem {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    [VertexSuperAlgebra 𝕜 V] (S : Submodule 𝕜 V)
    (hT : ∀ {x}, x ∈ S → VertexSuperAlgebra.T (𝕜 := 𝕜) x ∈ S)
    (a b : V) (s : ℕ) (n : ℤ)
    (hbase : ∀ m : ℤ, 0 ≤ m → m ≤ n → VertexSuperAlgebra.prod (𝕜 := 𝕜) m a b ∈ S)
    (hn : 0 ≤ n) :
    VertexSuperAlgebra.prod (𝕜 := 𝕜) n a (((VertexSuperAlgebra.T (𝕜 := 𝕜))^[s]) b) ∈ S := by
  induction s generalizing n with
  | zero => exact hbase n hn (le_refl n)
  | succ s ih =>
    rw [Function.iterate_succ_apply', prod_T_right]
    refine S.add_mem (hT (ih n hbase hn)) ?_
    by_cases hn0 : n = 0
    · subst hn0; simp
    · exact S.smul_mem _ (ih (n - 1) (fun m hm1 hm2 => hbase m hm1 (by omega)) (by omega))

/-- Step 1 of $L = 2$ closure: every mode `(W2_1 α)_{(n)}` preserves `UnordW2Le` with exact
degree bound (for $n \ge 0$, degree DOES NOT increase). -/
private theorem W2_1_prod_mem_UnordW2Le (α : 𝕜) (n : ℤ) (d : ℕ)
    {v : MultiHeisenbergVOA 𝕜 2 (α + 1)} (hv : v ∈ UnordW2Le α d) :
    VertexSuperAlgebra.prod (𝕜 := 𝕜) n (W2_1 α) v ∈
      UnordW2Le α (if n < 0 then d + 1 else d) := by
  by_cases hneg : n < 0
  · rw [ite_eq_left hneg]
    let k := Int.toNat (-1 - n)
    have hnk : n = -1 - (k : ℤ) := by omega
    rw [hnk, prod_neg_succ_eq_iter_T]
    exact Submodule.smul_mem _ _ (prepend_mem_UnordW2Le α 0 k d hv)
  · rw [ite_eq_right hneg]
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) := ⟨Int.toNat n, by omega⟩
    clear hneg
    induction hv using Submodule.span_induction generalizing m with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ (hx m) (hy m)
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c (hx m)
    | mem x hx =>
      rcases hx with ⟨l, hl, rfl⟩
      induction l generalizing d m with
      | nil =>
        change VertexSuperAlgebra.prod (𝕜 := 𝕜) (m : ℤ) (W2_1 α) (VertexSuperAlgebra.vac (𝕜 := 𝕜)) ∈ _
        rw [VertexSuperAlgebra.prod_vac_nonneg (m : ℤ) _ (Int.natCast_nonneg m)]
        exact Submodule.zero_mem _
      | cons hd tl ihtl =>
        rw [foldW2_cons]
        have hcomm := VertexSuperAlgebra.borcherds_comm (𝕜 := 𝕜) (foldW2 α tl) (m : ℤ) (-1)
          (VertexAlgebra.proj_even_eq (W2_1 α))
          (VertexAlgebra.proj_even_eq (((MultiHeisenbergVOA.T (L := 2) (κ := α + 1))^[hd.2]) (W2Gen α hd.1)))
        rw [Parity.koszulSign_even_left, one_smul] at hcomm
        rw [eq_add_of_sub_eq hcomm]
        rw [listDegW2_cons] at hl
        have htl_deg : listDegW2 tl + (hd.1.1 + 1) ≤ d := by omega
        refine Submodule.add_mem _ ?_ ?_
        · have htr : ∀ j : ℕ, m + 1 ≤ j →
              genChoose ((m : ℤ) : 𝕜) j •
                VertexSuperAlgebra.prod (𝕜 := 𝕜) ((m : ℤ) + (-1) - j)
                  (VertexSuperAlgebra.prod (𝕜 := 𝕜) (j : ℤ) (W2_1 α)
                    (((MultiHeisenbergVOA.T (L := 2) (κ := α + 1))^[hd.2]) (W2Gen α hd.1)))
                  (foldW2 α tl) = 0 := by
            intro j hj
            rw [Int.cast_natCast, genChoose_natCast, Nat.choose_eq_zero_of_lt (by omega),
              Nat.cast_zero, zero_smul]
          rw [finiteSum_eq_sum_range (N := m + 1) htr]
          refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
          let Good : Submodule 𝕜 (MultiHeisenbergVOA 𝕜 2 (α + 1)) :=
            { carrier := { u | ∀ k : ℤ, VertexSuperAlgebra.prod (𝕜 := 𝕜) k u (foldW2 α tl) ∈ UnordW2Le α d }
              add_mem' := fun hx hy k => by
                rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ (hx k) (hy k)
              zero_mem' := fun k => by rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
              smul_mem' := fun c _ hx k => by
                rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c (hx k) }
          have hGood_T : ∀ {u}, u ∈ Good → VertexSuperAlgebra.T (𝕜 := 𝕜) u ∈ Good := fun {u} hu k => by
            rw [VertexSuperAlgebra.prod_T_left]; exact Submodule.smul_mem _ _ (hu (k - 1))
          have hGood_vac : MultiHeisenbergVOA.vac (𝕜 := 𝕜) (L := 2) (κ := α + 1) ∈ Good := fun k => by
            rw [← MultiHeisenbergVOA.vac_eq]
            by_cases hk : k = -1
            · subst hk; rw [VertexSuperAlgebra.vac_neg_one]
              exact Submodule.subset_span ⟨tl, by omega, rfl⟩
            · rw [VertexSuperAlgebra.vac_prod_ne k _ hk]; exact Submodule.zero_mem _
          have hGood_W1 : W2_1 α ∈ Good := fun k => by
            by_cases hk : k < 0
            · let r := Int.toNat (-1 - k)
              have hkr : k = -1 - (r : ℤ) := by omega
              rw [hkr, prod_neg_succ_eq_iter_T]
              refine Submodule.smul_mem _ _ (UnordW2Le_mono α (by omega)
                (prepend_mem_UnordW2Le α 0 r (listDegW2 tl)
                  (Submodule.subset_span ⟨tl, le_refl _, rfl⟩)))
            · let q := Int.toNat k
              have hkq : k = (q : ℤ) := by omega
              rw [hkq]
              exact UnordW2Le_mono α (by omega) (ihtl (listDegW2 tl) q (le_refl _))
          have hbase : ∀ q : ℤ, 0 ≤ q → q ≤ (j : ℤ) →
              VertexSuperAlgebra.prod (𝕜 := 𝕜) q (W2_1 α) (W2Gen α hd.1) ∈ Good := by
            intro q hq _
            let qn := Int.toNat q
            have hqn : q = (qn : ℤ) := by omega
            rw [hqn]
            rcases hd with ⟨⟨a, ha⟩, r⟩
            match a with
            | 0 =>
              change VertexSuperAlgebra.prod (𝕜 := 𝕜) (qn : ℤ) (W2_1 α) (W2_1 α) ∈ Good
              rw [W2_1_prod_W2_1]; split_ifs
              · exact Good.smul_mem _ hGood_vac
              · exact Good.zero_mem
            | 1 =>
              change VertexSuperAlgebra.prod (𝕜 := 𝕜) (qn : ℤ) (W2_1 α) (W2_2 α) ∈ Good
              rw [W2_1_prod_W2_2]; split_ifs
              · exact Good.smul_mem _ hGood_W1
              · exact Good.smul_mem _ hGood_vac
              · exact Good.zero_mem
          have hmemGood := prod_iter_T_right_mem Good hGood_T (W2_1 α) (W2Gen α hd.1) hd.2 (j : ℤ)
            hbase (Int.natCast_nonneg j)
          exact hmemGood ((m : ℤ) + (-1) - j)
        · exact UnordW2Le_mono α htl_deg
            (prepend_mem_UnordW2Le α hd.1 hd.2 (listDegW2 tl) (ihtl (listDegW2 tl) m (le_refl _)))

/-- Step 2 of $L = 2$ closure: every mode `(W2_1 _{(-1)} W2_1)_{(n)}` preserves `UnordW2Le`
(shifting degree by at most `+2`). -/
private theorem W2_1_sq_prod_mem_UnordW2Le (α : 𝕜) (n : ℤ) (d : ℕ)
    {v : MultiHeisenbergVOA 𝕜 2 (α + 1)} (hv : v ∈ UnordW2Le α d) :
    VertexSuperAlgebra.prod (𝕜 := 𝕜) n
      (VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1) (W2_1 α) (W2_1 α)) v ∈
      UnordW2Le α (d + 2) := by
  rw [VertexSuperAlgebra.borcherds_normal_order (𝕜 := 𝕜) v n
    (VertexAlgebra.proj_even_eq _) (VertexAlgebra.proj_even_eq _)]
  obtain ⟨N, hN⟩ := VertexSuperAlgebra.truncation (𝕜 := 𝕜) (W2_1 α) v
  have htr : ∀ j : ℕ, max (Int.toNat (max ((N : ℤ) - n) 0)) N ≤ j →
      VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1 - (j : ℤ)) (W2_1 α)
          (VertexSuperAlgebra.prod (𝕜 := 𝕜) (n + j) (W2_1 α) v) +
        Parity.koszulSign 𝕜 Parity.even Parity.even •
          VertexSuperAlgebra.prod (𝕜 := 𝕜) (n - 1 - (j : ℤ)) (W2_1 α)
            (VertexSuperAlgebra.prod (𝕜 := 𝕜) (j : ℤ) (W2_1 α) v) = 0 := by
    intro j hj
    rw [hN (n + j) (by omega), map_zero, hN (j : ℤ) (by omega), map_zero, smul_zero, add_zero]
  rw [finiteSum_eq_sum_range htr]
  refine Submodule.sum_mem _ fun j _ => Submodule.add_mem _ ?_ ?_
  · have h1 := W2_1_prod_mem_UnordW2Le α (n + j) d hv
    have h1' : VertexSuperAlgebra.prod (𝕜 := 𝕜) (n + j) (W2_1 α) v ∈ UnordW2Le α (d + 1) := by
      split_ifs at h1
      · exact h1
      · exact UnordW2Le_mono α (by omega) h1
    have h2 := W2_1_prod_mem_UnordW2Le α (-1 - (j : ℤ)) (d + 1) h1'
    rw [ite_eq_left (by omega)] at h2
    exact UnordW2Le_mono α (by omega) h2
  · rw [Parity.koszulSign_even_left, one_smul]
    have h1 := W2_1_prod_mem_UnordW2Le α (j : ℤ) d hv
    rw [ite_eq_right (by omega)] at h1
    have h2 := W2_1_prod_mem_UnordW2Le α (n - 1 - (j : ℤ)) d h1
    split_ifs at h2
    · exact UnordW2Le_mono α (by omega) h2
    · exact UnordW2Le_mono α (by omega) h2

/-- Step 3 of $L = 2$ closure: every mode `(W2_2 α)_{(n)}` preserves `UnordW2Le`:
for $n \ge 0$, `(W2_2 α)_{(n)} (UnordW2Le α d) ⊆ UnordW2Le α d`, and for $n < 0$,
`(W2_2 α)_{(n)} (UnordW2Le α d) ⊆ UnordW2Le α (d + 2)`. -/
private theorem W2_2_prod_mem_UnordW2Le (α : 𝕜) (n : ℤ) (d : ℕ)
    {v : MultiHeisenbergVOA 𝕜 2 (α + 1)} (hv : v ∈ UnordW2Le α d) :
    VertexSuperAlgebra.prod (𝕜 := 𝕜) n (W2_2 α) v ∈
      UnordW2Le α (if n < 0 then d + 2 else d) := by
  by_cases hneg : n < 0
  · rw [ite_eq_left hneg]
    let k := Int.toNat (-1 - n)
    have hnk : n = -1 - (k : ℤ) := by omega
    rw [hnk, prod_neg_succ_eq_iter_T]
    exact Submodule.smul_mem _ _ (prepend_mem_UnordW2Le α 1 k d hv)
  · rw [ite_eq_right hneg]
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) := ⟨Int.toNat n, by omega⟩
    clear hneg
    induction hv using Submodule.span_induction generalizing m with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ (hx m) (hy m)
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c (hx m)
    | mem x hx =>
      rcases hx with ⟨l, hl, rfl⟩
      induction l generalizing d m with
      | nil =>
        change VertexSuperAlgebra.prod (𝕜 := 𝕜) (m : ℤ) (W2_2 α) (VertexSuperAlgebra.vac (𝕜 := 𝕜)) ∈ _
        rw [VertexSuperAlgebra.prod_vac_nonneg (m : ℤ) _ (Int.natCast_nonneg m)]
        exact Submodule.zero_mem _
      | cons hd tl ihtl =>
        rw [foldW2_cons]
        have hcomm := VertexSuperAlgebra.borcherds_comm (𝕜 := 𝕜) (foldW2 α tl) (m : ℤ) (-1)
          (VertexAlgebra.proj_even_eq (W2_2 α))
          (VertexAlgebra.proj_even_eq (((MultiHeisenbergVOA.T (L := 2) (κ := α + 1))^[hd.2]) (W2Gen α hd.1)))
        rw [Parity.koszulSign_even_left, one_smul] at hcomm
        rw [eq_add_of_sub_eq hcomm]
        rw [listDegW2_cons] at hl
        have htl_deg : listDegW2 tl + (hd.1.1 + 1) ≤ d := by omega
        refine Submodule.add_mem _ ?_ ?_
        · have htr : ∀ j : ℕ, m + 1 ≤ j →
              genChoose ((m : ℤ) : 𝕜) j •
                VertexSuperAlgebra.prod (𝕜 := 𝕜) ((m : ℤ) + (-1) - j)
                  (VertexSuperAlgebra.prod (𝕜 := 𝕜) (j : ℤ) (W2_2 α)
                    (((MultiHeisenbergVOA.T (L := 2) (κ := α + 1))^[hd.2]) (W2Gen α hd.1)))
                  (foldW2 α tl) = 0 := by
            intro j hj
            rw [Int.cast_natCast, genChoose_natCast, Nat.choose_eq_zero_of_lt (by omega),
              Nat.cast_zero, zero_smul]
          rw [finiteSum_eq_sum_range (N := m + 1) htr]
          refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
          let Good : Submodule 𝕜 (MultiHeisenbergVOA 𝕜 2 (α + 1)) :=
            { carrier := { u | ∀ k : ℤ, VertexSuperAlgebra.prod (𝕜 := 𝕜) k u (foldW2 α tl) ∈ UnordW2Le α d }
              add_mem' := fun hx hy k => by
                rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ (hx k) (hy k)
              zero_mem' := fun k => by rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
              smul_mem' := fun c _ hx k => by
                rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c (hx k) }
          have hGood_T : ∀ {u}, u ∈ Good → VertexSuperAlgebra.T (𝕜 := 𝕜) u ∈ Good := fun {u} hu k => by
            rw [VertexSuperAlgebra.prod_T_left]; exact Submodule.smul_mem _ _ (hu (k - 1))
          have hGood_vac : MultiHeisenbergVOA.vac (𝕜 := 𝕜) (L := 2) (κ := α + 1) ∈ Good := fun k => by
            rw [← MultiHeisenbergVOA.vac_eq]
            by_cases hk : k = -1
            · subst hk; rw [VertexSuperAlgebra.vac_neg_one]
              exact Submodule.subset_span ⟨tl, by omega, rfl⟩
            · rw [VertexSuperAlgebra.vac_prod_ne k _ hk]; exact Submodule.zero_mem _
          have hGood_W1 : W2_1 α ∈ Good := fun k => by
            have h := W2_1_prod_mem_UnordW2Le α k (listDegW2 tl) (Submodule.subset_span ⟨tl, le_refl _, rfl⟩)
            split_ifs at h
            · exact UnordW2Le_mono α (by omega) h
            · exact UnordW2Le_mono α (by omega) h
          have hbase : ∀ q : ℤ, 0 ≤ q → q ≤ (j : ℤ) →
              VertexSuperAlgebra.prod (𝕜 := 𝕜) q (W2_2 α) (W2Gen α hd.1) ∈ Good := by
            intro q hq _
            let qn := Int.toNat q
            have hqn : q = (qn : ℤ) := by omega
            rw [hqn]
            rcases hd with ⟨⟨a, ha⟩, r⟩
            match a with
            | 0 =>
              change VertexSuperAlgebra.prod (𝕜 := 𝕜) (qn : ℤ) (W2_2 α) (W2_1 α) ∈ Good
              rw [W2_2_prod_W2_1]; split_ifs
              · exact Good.smul_mem _ (hGood_T hGood_W1)
              · exact Good.smul_mem _ hGood_W1
              · exact Good.smul_mem _ hGood_vac
              · exact Good.zero_mem
            | 1 =>
              have hGood_W1sq : VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1) (W2_1 α) (W2_1 α) ∈ Good := fun k =>
                UnordW2Le_mono α htl_deg
                  (W2_1_sq_prod_mem_UnordW2Le α k (listDegW2 tl)
                    (Submodule.subset_span ⟨tl, le_refl _, rfl⟩))
              have hGood_W2 : W2_2 α ∈ Good := fun k => by
                by_cases hk : k < 0
                · let t := Int.toNat (-1 - k)
                  have hkt : k = -1 - (t : ℤ) := by omega
                  rw [hkt, prod_neg_succ_eq_iter_T]
                  exact Submodule.smul_mem _ _ (UnordW2Le_mono α htl_deg
                    (prepend_mem_UnordW2Le α 1 t (listDegW2 tl)
                      (Submodule.subset_span ⟨tl, le_refl _, rfl⟩)))
                · let t := Int.toNat k
                  have hkt : k = (t : ℤ) := by omega
                  rw [hkt]
                  exact UnordW2Le_mono α (by omega) (ihtl (listDegW2 tl) t (le_refl _))
              have hGood_Q : VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1) (W2_1 α) (W2_1 α) -
                  (2 : 𝕜) • W2_2 α - (2 * α) • MultiHeisenbergVOA.T (W2_1 α) ∈ Good :=
                Good.sub_mem (Good.sub_mem hGood_W1sq (Good.smul_mem _ hGood_W2))
                  (Good.smul_mem _ (hGood_T hGood_W1))
              change VertexSuperAlgebra.prod (𝕜 := 𝕜) (qn : ℤ) (W2_2 α) (W2_2 α) ∈ Good
              rw [W2_2_prod_W2_2]; split_ifs
              · exact Good.smul_mem _ (hGood_T hGood_Q)
              · exact Good.smul_mem _ hGood_Q
              · exact Good.smul_mem _ hGood_vac
              · exact Good.zero_mem
          have hmemGood := prod_iter_T_right_mem Good hGood_T (W2_2 α) (W2Gen α hd.1) hd.2 (j : ℤ)
            hbase (Int.natCast_nonneg j)
          exact hmemGood ((m : ℤ) + (-1) - j)
        · exact UnordW2Le_mono α htl_deg
            (prepend_mem_UnordW2Le α hd.1 hd.2 (listDegW2 tl) (ihtl (listDegW2 tl) m (le_refl _)))

/-- **Adjacent-Swap Reordering Lemma** for $L = 2$:
swapping two adjacent generators `x, y` in `foldW2 α (x :: y :: tl)` changes the element by a
vector in `UnordW2Le α (listDegW2 tl + x.1.1 + y.1.1 + 1)`, so with a strictly lower `listDegW2`. -/
private theorem foldW2_swap_head (α : 𝕜) (x y : Fin 2 × ℕ) (tl : List (Fin 2 × ℕ)) :
    foldW2 α (x :: y :: tl) - foldW2 α (y :: x :: tl) ∈
      UnordW2Le α (listDegW2 tl + x.1.1 + y.1.1 + 1) := by
  rw [foldW2_cons, foldW2_cons, foldW2_cons, foldW2_cons]
  have hcomm := VertexSuperAlgebra.borcherds_comm (𝕜 := 𝕜) (foldW2 α tl) (-1) (-1)
    (VertexAlgebra.proj_even_eq (((MultiHeisenbergVOA.T (L := 2) (κ := α + 1))^[x.2]) (W2Gen α x.1)))
    (VertexAlgebra.proj_even_eq (((MultiHeisenbergVOA.T (L := 2) (κ := α + 1))^[y.2]) (W2Gen α y.1)))
  rw [Parity.koszulSign_even_left, one_smul] at hcomm
  rw [hcomm]
  have htr : ∃ M : ℕ, ∀ j : ℕ, M ≤ j →
      genChoose ((-1 : ℤ) : 𝕜) j •
        VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1 + -1 - j)
          (VertexSuperAlgebra.prod (𝕜 := 𝕜) (j : ℤ)
            (((MultiHeisenbergVOA.T (L := 2) (κ := α + 1))^[x.2]) (W2Gen α x.1))
            (((MultiHeisenbergVOA.T (L := 2) (κ := α + 1))^[y.2]) (W2Gen α y.1)))
          (foldW2 α tl) = 0 := by
    obtain ⟨N, hN⟩ := VertexSuperAlgebra.truncation (𝕜 := 𝕜)
      (((MultiHeisenbergVOA.T (L := 2) (κ := α + 1))^[x.2]) (W2Gen α x.1))
      (((MultiHeisenbergVOA.T (L := 2) (κ := α + 1))^[y.2]) (W2Gen α y.1))
    exact ⟨N, fun j hj => by rw [hN (j : ℤ) (by omega), map_zero, LinearMap.zero_apply, smul_zero]⟩
  obtain ⟨M, hM⟩ := htr
  rw [finiteSum_eq_sum_range hM]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  rw [← MultiHeisenbergVOA.T_eq, VertexSuperAlgebra.prod_iter_T_left]
  by_cases hneg : (j : ℤ) - (x.2 : ℤ) < 0
  · rw [Int.cast_natCast, genChoose_natCast, Nat.choose_eq_zero_of_lt (by omega),
      Nat.cast_zero, mul_zero, zero_smul, map_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  · rw [map_smul, LinearMap.smul_apply]
    refine Submodule.smul_mem _ _ ?_
    let q := Int.toNat ((j : ℤ) - (x.2 : ℤ))
    have hq : (j : ℤ) - (x.2 : ℤ) = (q : ℤ) := by omega
    rw [hq]
    let D := listDegW2 tl + x.1.1 + y.1.1 + 1
    let Good : Submodule 𝕜 (MultiHeisenbergVOA 𝕜 2 (α + 1)) :=
      { carrier := { u | ∀ k : ℤ, VertexSuperAlgebra.prod (𝕜 := 𝕜) k u (foldW2 α tl) ∈ UnordW2Le α D }
        add_mem' := fun hx hy k => by
          rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ (hx k) (hy k)
        zero_mem' := fun k => by rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
        smul_mem' := fun c _ hx k => by
          rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c (hx k) }
    have hGood_T : ∀ {u}, u ∈ Good → VertexSuperAlgebra.T (𝕜 := 𝕜) u ∈ Good := fun {u} hu k => by
      rw [VertexSuperAlgebra.prod_T_left]; exact Submodule.smul_mem _ _ (hu (k - 1))
    have hGood_vac : MultiHeisenbergVOA.vac (𝕜 := 𝕜) (L := 2) (κ := α + 1) ∈ Good := fun k => by
      rw [← MultiHeisenbergVOA.vac_eq]
      by_cases hk : k = -1
      · subst hk; rw [VertexSuperAlgebra.vac_neg_one]
        exact Submodule.subset_span ⟨tl, by omega, rfl⟩
      · rw [VertexSuperAlgebra.vac_prod_ne k _ hk]; exact Submodule.zero_mem _
    have hGood_W1 : W2_1 α ∈ Good := fun k => by
      have h := W2_1_prod_mem_UnordW2Le α k (listDegW2 tl) (Submodule.subset_span ⟨tl, le_refl _, rfl⟩)
      split_ifs at h
      · exact UnordW2Le_mono α (by omega) h
      · exact UnordW2Le_mono α (by omega) h
    have hbase : ∀ m : ℤ, 0 ≤ m → m ≤ (q : ℤ) →
        VertexSuperAlgebra.prod (𝕜 := 𝕜) m (W2Gen α x.1) (W2Gen α y.1) ∈ Good := by
      intro m hm _
      let mn := Int.toNat m
      have hmn : m = (mn : ℤ) := by omega
      rw [hmn]
      rcases x with ⟨ax, rx⟩
      rcases y with ⟨ay, ry⟩
      fin_cases ax <;> fin_cases ay
      · change VertexSuperAlgebra.prod (𝕜 := 𝕜) (mn : ℤ) (W2_1 α) (W2_1 α) ∈ Good
        rw [W2_1_prod_W2_1]; split_ifs
        · exact Good.smul_mem _ hGood_vac
        · exact Good.zero_mem
      · change VertexSuperAlgebra.prod (𝕜 := 𝕜) (mn : ℤ) (W2_1 α) (W2_2 α) ∈ Good
        rw [W2_1_prod_W2_2]; split_ifs
        · exact Good.smul_mem _ hGood_W1
        · exact Good.smul_mem _ hGood_vac
        · exact Good.zero_mem
      · change VertexSuperAlgebra.prod (𝕜 := 𝕜) (mn : ℤ) (W2_2 α) (W2_1 α) ∈ Good
        rw [W2_2_prod_W2_1]; split_ifs
        · exact Good.smul_mem _ (hGood_T hGood_W1)
        · exact Good.smul_mem _ hGood_W1
        · exact Good.smul_mem _ hGood_vac
        · exact Good.zero_mem
      · have hGood_W1sq : VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1) (W2_1 α) (W2_1 α) ∈ Good := fun k =>
          UnordW2Le_mono α (by dsimp only [D]; omega)
            (W2_1_sq_prod_mem_UnordW2Le α k (listDegW2 tl)
              (Submodule.subset_span ⟨tl, le_refl _, rfl⟩))
        have hGood_W2 : W2_2 α ∈ Good := fun k => by
          have h := W2_2_prod_mem_UnordW2Le α k (listDegW2 tl)
            (Submodule.subset_span ⟨tl, le_refl _, rfl⟩)
          split_ifs at h
          · exact UnordW2Le_mono α (by dsimp only [D]; omega) h
          · exact UnordW2Le_mono α (by dsimp only [D]; omega) h
        have hGood_Q : VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1) (W2_1 α) (W2_1 α) -
            (2 : 𝕜) • W2_2 α - (2 * α) • MultiHeisenbergVOA.T (W2_1 α) ∈ Good :=
          Good.sub_mem (Good.sub_mem hGood_W1sq (Good.smul_mem _ hGood_W2))
            (Good.smul_mem _ (hGood_T hGood_W1))
        change VertexSuperAlgebra.prod (𝕜 := 𝕜) (mn : ℤ) (W2_2 α) (W2_2 α) ∈ Good
        rw [W2_2_prod_W2_2]; split_ifs
        · exact Good.smul_mem _ (hGood_T hGood_Q)
        · exact Good.smul_mem _ hGood_Q
        · exact Good.smul_mem _ hGood_vac
        · exact Good.zero_mem
    have hmemGood := prod_iter_T_right_mem Good hGood_T (W2Gen α x.1) (W2Gen α y.1) y.2 (q : ℤ)
      hbase (Int.natCast_nonneg q)
    exact hmemGood (-1 + -1 - j)

private theorem listDegW2_perm {l₁ l₂ : List (Fin 2 × ℕ)} (hp : l₁.Perm l₂) :
    listDegW2 l₁ = listDegW2 l₂ :=
  (hp.map (fun p : Fin 2 × ℕ => p.1.1 + 1)).sum_eq

/-- Reordering any permutation of `l` changes `foldW2 α l` by a vector of strictly smaller `listDegW2`. -/
private theorem foldW2_perm_sub_mem (α : 𝕜) {l₁ l₂ : List (Fin 2 × ℕ)} (hp : l₁.Perm l₂) :
    foldW2 α l₁ - foldW2 α l₂ ∈ UnordW2Le α (listDegW2 l₁ - 1) := by
  induction hp with
  | nil => simp
  | @cons x l₁ l₂ htl ih =>
    by_cases hl : l₁ = []
    · subst hl
      have hl2 : l₂ = [] := (List.Perm.nil_eq htl).symm
      subst hl2
      simp
    · have hpos : 1 ≤ listDegW2 l₁ := by
        cases l₁ with
        | nil => exact absurd rfl hl
        | cons hd tl => rw [listDegW2_cons]; omega
      rw [foldW2_cons, foldW2_cons, ← map_sub]
      have hpre := prepend_mem_UnordW2Le α x.1 x.2 (listDegW2 l₁ - 1) ih
      refine UnordW2Le_mono α ?_ hpre
      rw [listDegW2_cons]; omega
  | swap x y tl =>
    have hsw := foldW2_swap_head α x y tl
    have hneg : foldW2 α (y :: x :: tl) - foldW2 α (x :: y :: tl) =
        -(foldW2 α (x :: y :: tl) - foldW2 α (y :: x :: tl)) := by abel
    rw [hneg]
    refine Submodule.neg_mem _ (UnordW2Le_mono α ?_ hsw)
    rw [listDegW2_cons, listDegW2_cons]; omega
  | @trans a b c h1 h2 ih1 ih2 =>
    have hdeg := listDegW2_perm h1
    rw [← hdeg] at ih2
    have hadd : foldW2 α a - foldW2 α c = (foldW2 α a - foldW2 α b) + (foldW2 α b - foldW2 α c) := by abel
    rw [hadd]
    exact Submodule.add_mem _ ih1 ih2

/-- Convert a list of $L = 2$ generators into its multiplicity `WMonomial` (`inFilt 2`). -/
private def listToWMon2 (l : List (Fin 2 × ℕ)) : WMonomial :=
  (l.map fun p => Finsupp.single (p.1.1, p.2) 1).sum

private theorem listToWMon2_inFilt (l : List (Fin 2 × ℕ)) : inFilt 2 (listToWMon2 l) := by
  induction l with
  | nil => intro p hp; simp [listToWMon2] at hp
  | cons hd tl ih =>
    intro p hp
    simp only [listToWMon2, List.map_cons, List.sum_cons] at hp
    rcases Finset.mem_union.mp (Finsupp.support_add hp) with h1 | h2
    · have hpe : p = (hd.1.1, hd.2) := by
        by_contra hne
        exact Finsupp.mem_support_iff.mp h1 (Finsupp.single_eq_of_ne hne)
      rw [hpe]; exact hd.1.isLt
    · exact ih p h2

private theorem liftWMonList2_perm (α : 𝕜) (l : List (Fin 2 × ℕ)) :
    let m := listToWMon2 l
    let liftList : List (Fin 2 × ℕ) :=
      (wMonList m).pmap (fun p (hp : p.1 < 2) => (⟨p.1, hp⟩, p.2))
        (fun p hp => by
          have hm : p ∈ m.support := by
            unfold wMonList at hp
            rcases List.mem_flatMap.mp hp with ⟨n, hn, hrep⟩
            have hmem := (Finset.mem_sort (r := (· ≤ ·))).mp hn
            rcases Finset.mem_image.mp hmem with ⟨q, hq, rfl⟩
            have hpeq := List.eq_of_mem_replicate hrep
            rw [Nat.unpair_pair] at hpeq
            rwa [hpeq]
          exact listToWMon2_inFilt l p hm)
    l.Perm liftList ∧ foldW2 α liftList = evalMiuraPBW α 2 m := by
  intro m liftList
  have hmap_lift : liftList.map (fun p : Fin 2 × ℕ => (p.1.1, p.2)) = wMonList m := by
    simp only [liftList, List.map_pmap]
    have hfun : (fun (p : ℕ × ℕ) (hp : p.1 < 2) => ((⟨p.1, hp⟩ : Fin 2).1, p.2)) =
        (fun p _ => p) := by funext ⟨a, b⟩ _; rfl
    rw [hfun, List.pmap_eq_map, List.map_id']
  have hcount : ∀ q : ℕ × ℕ, (wMonList m).count q = m q := by
    intro q
    unfold wMonList
    have hcf : ∀ (xs : List ℕ) (g : ℕ → List (ℕ × ℕ)),
        (xs.flatMap g).count q = (xs.map fun n => (g n).count q).sum := by
      intro xs g
      induction xs with
      | nil => simp
      | cons a t ih => simp [List.flatMap_cons, List.count_append, ih]
    rw [hcf]
    have hrep : ∀ n : ℕ, (List.replicate (m (Nat.unpair n)) (Nat.unpair n)).count q =
        if Nat.unpair n = q then m q else 0 := by
      intro n
      rw [List.count_replicate]
      by_cases h : Nat.unpair n = q
      · subst h; simp
      · simp [h]
    simp only [hrep]
    have hsort : (List.map (fun n => if Nat.unpair n = q then m q else 0)
        ((m.support.image fun p : ℕ × ℕ => Nat.pair p.1 p.2).sort (· ≤ ·))).sum =
        ∑ n ∈ m.support.image (fun p : ℕ × ℕ => Nat.pair p.1 p.2),
          if Nat.unpair n = q then m q else 0 := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq]; rfl
    rw [hsort, Finset.sum_image (fun a _ b _ hab => by
      have h := congrArg Nat.unpair hab; simpa [Nat.unpair_pair] using h)]
    by_cases hq : q ∈ m.support
    · rw [Finset.sum_eq_single q]
      · simp [Nat.unpair_pair]
      · intro b _ hbq; simp [Nat.unpair_pair, hbq]
      · intro hnot; exact absurd hq hnot
    · rw [Finsupp.notMem_support_iff.mp hq]
      exact Finset.sum_eq_zero fun b _ => by simp
  have hcount_l : ∀ x : Fin 2 × ℕ, l.count x = m (x.1.1, x.2) := by
    intro x
    clear liftList hmap_lift hcount
    change l.count x = listToWMon2 l (x.1.1, x.2)
    induction l with
    | nil => simp [listToWMon2]
    | cons hd tl ih =>
      simp only [List.count_cons, listToWMon2, List.map_cons, List.sum_cons, Finsupp.add_apply, ih]
      by_cases h : hd = x
      · subst h; simp [Finsupp.single_eq_same]; omega
      · have hne : (x.1.1, x.2) ≠ (hd.1.1, hd.2) := fun heq =>
          h (Prod.ext (Fin.ext (Prod.mk.inj heq).1.symm) (Prod.mk.inj heq).2.symm)
        have hbeq : (hd == x) = false := beq_false_of_ne h
        simp [hbeq, Finsupp.single_eq_of_ne hne]
  have hcount_lift : ∀ x : Fin 2 × ℕ, liftList.count x = (wMonList m).count (x.1.1, x.2) := by
    intro x
    rw [← hmap_lift]
    have hinj : Function.Injective (fun p : Fin 2 × ℕ => (p.1.1, p.2)) := by
      rintro ⟨⟨a₁, _⟩, r₁⟩ ⟨⟨a₂, _⟩, r₂⟩ h
      exact Prod.ext (Fin.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2
    clear hmap_lift hcount hcount_l
    induction liftList with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.count_cons, ih]
      by_cases h : hd = x
      · subst h; simp
      · have hne : (hd.1.1, hd.2) ≠ (x.1.1, x.2) := fun heq => h (hinj heq)
        simp [beq_false_of_ne h, beq_false_of_ne hne]
  have hperm : l.Perm liftList := List.perm_iff_count.mpr fun x => by
    rw [hcount_l x, hcount_lift x, hcount]
  refine ⟨hperm, ?_⟩
  unfold foldW2 evalMiuraPBW
  have hgen_eq : ∀ (p : Fin 2 × ℕ), W2Gen α p.1 = MultiHeisenbergVOA.miuraU α 2 (p.1.1 + 1) := by
    rintro ⟨⟨a, ha⟩, r⟩
    match a with
    | 0 => rfl
    | 1 => rfl
  have hfold_map : ∀ (xs : List (Fin 2 × ℕ)),
      xs.foldr (fun p acc => VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1)
        (((MultiHeisenbergVOA.T (L := 2) (κ := α + 1))^[p.2]) (W2Gen α p.1)) acc)
        MultiHeisenbergVOA.vac =
      (xs.map fun p => (p.1.1, p.2)).foldr (fun p acc => VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1)
        (((MultiHeisenbergVOA.T (L := 2) (κ := α + 1))^[p.2])
          (MultiHeisenbergVOA.miuraU α 2 (p.1 + 1))) acc)
        MultiHeisenbergVOA.vac := by
    intro xs
    induction xs with
    | nil => rfl
    | cons hd tl ih =>
      rw [List.map_cons, List.foldr_cons, List.foldr_cons, ih, hgen_eq]
  rw [hfold_map liftList, hmap_lift]

/-- **Reordering Theorem (`UnordW2 α = PBWSpan α 2`)**:
for any commutative `ℚ`-algebra `𝕜` and any $\alpha \in \mathbb{K}$, every arbitrarily ordered
product `foldW2 α l` lies in the canonical PBW span `PBWSpan α 2`. -/
theorem UnordW2_eq_PBWSpan (α : 𝕜) : UnordW2 α = PBWSpan α 2 := by
  apply le_antisymm
  · have hle : ∀ d : ℕ, UnordW2Le α d ≤ PBWSpan α 2 := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        rw [UnordW2Le, Submodule.span_le]
        rintro v ⟨l, hl, rfl⟩
        obtain ⟨hperm, hfold⟩ := liftWMonList2_perm α l
        set m := listToWMon2 l
        by_cases hl0 : l = []
        · subst hl0; exact vac_mem_PBWSpan α 2
        · have hpos : 1 ≤ listDegW2 l := by
            cases l with
            | nil => exact absurd rfl hl0
            | cons hd tl => rw [listDegW2_cons]; omega
          have hsub := foldW2_perm_sub_mem α hperm
          rw [hfold] at hsub
          have hsub_pbw : foldW2 α l - evalMiuraPBW α 2 m ∈ PBWSpan α 2 :=
            ih (listDegW2 l - 1) (by omega) hsub
          have hadd : foldW2 α l = (foldW2 α l - evalMiuraPBW α 2 m) + evalMiuraPBW α 2 m := by abel
          rw [hadd]
          exact Submodule.add_mem _ hsub_pbw (evalMiuraPBW_mem_PBWSpan α 2 (listToWMon2_inFilt l))
    rw [UnordW2, Submodule.span_le]
    rintro v ⟨l, rfl⟩
    exact hle (listDegW2 l) (Submodule.subset_span ⟨l, le_refl _, rfl⟩)
  · rw [PBWSpan, Submodule.span_le]
    rintro v ⟨m, hm, rfl⟩
    let liftList : List (Fin 2 × ℕ) :=
      (wMonList m).pmap (fun p (hp : p.1 < 2) => (⟨p.1, hp⟩, p.2))
        (fun p hp => by
          have hmem : p ∈ m.support := by
            unfold wMonList at hp
            rcases List.mem_flatMap.mp hp with ⟨n, hn, hrep⟩
            have hmem' := (Finset.mem_sort (r := (· ≤ ·))).mp hn
            rcases Finset.mem_image.mp hmem' with ⟨q, hq, rfl⟩
            have hpeq := List.eq_of_mem_replicate hrep
            rw [Nat.unpair_pair] at hpeq
            rwa [hpeq]
          exact hm p hmem)
    have hmap : liftList.map (fun p : Fin 2 × ℕ => (p.1.1, p.2)) = wMonList m := by
      simp only [liftList, List.map_pmap]
      have hfun : (fun (p : ℕ × ℕ) (hp : p.1 < 2) => ((⟨p.1, hp⟩ : Fin 2).1, p.2)) =
          (fun p _ => p) := by funext ⟨a, b⟩ _; rfl
      rw [hfun, List.pmap_eq_map, List.map_id']
    have hfold : foldW2 α liftList = evalMiuraPBW α 2 m := by
      unfold foldW2 evalMiuraPBW
      have hgen_eq : ∀ (p : Fin 2 × ℕ), W2Gen α p.1 = MultiHeisenbergVOA.miuraU α 2 (p.1.1 + 1) := by
        rintro ⟨⟨a, ha⟩, r⟩; match a with | 0 => rfl | 1 => rfl
      have hfold_map : ∀ (xs : List (Fin 2 × ℕ)),
          xs.foldr (fun p acc => VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1)
            (((MultiHeisenbergVOA.T (L := 2) (κ := α + 1))^[p.2]) (W2Gen α p.1)) acc)
            MultiHeisenbergVOA.vac =
          (xs.map fun p => (p.1.1, p.2)).foldr (fun p acc => VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1)
            (((MultiHeisenbergVOA.T (L := 2) (κ := α + 1))^[p.2])
              (MultiHeisenbergVOA.miuraU α 2 (p.1 + 1))) acc)
            MultiHeisenbergVOA.vac := by
        intro xs; induction xs with
        | nil => rfl
        | cons hd tl ih => rw [List.map_cons, List.foldr_cons, List.foldr_cons, ih, hgen_eq]
      rw [hfold_map liftList, hmap]
    exact Submodule.subset_span ⟨liftList, hfold.symm⟩

/-- For any commutative `ℚ`-algebra and parameter `α`, the rank-two Miura span
is a vertex subalgebra of the two-boson algebra at level `α + 1`. -/
def w2Subalgebra (α : 𝕜) : VertexSubalgebra 𝕜 (MultiHeisenbergVOA 𝕜 2 (α + 1)) where
  carrier := PBWSpan α 2
  proj_mem' p _ ha := by
    cases p
    · rwa [VertexAlgebra.proj_even_eq]
    · rw [VertexAlgebra.odd_eq_zero]; exact Submodule.zero_mem _
  vac_mem' := vac_mem_PBWSpan α 2
  T_mem' ha := by
    rw [← UnordW2_eq_PBWSpan] at ha ⊢
    induction ha using Submodule.span_induction with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
    | mem x hx =>
      rcases hx with ⟨l, rfl⟩
      exact UnordW2Le_le_UnordW2 α (listDegW2 l)
        (T_mem_UnordW2Le α (listDegW2 l) (Submodule.subset_span ⟨l, le_refl _, rfl⟩))
  prod_mem' n a b ha hb := by
    rw [← UnordW2_eq_PBWSpan] at ha hb ⊢
    have hgen_prod : ∀ (a : Fin 2) (r : ℕ) (k : ℤ) (v : MultiHeisenbergVOA 𝕜 2 (α + 1)),
        v ∈ UnordW2 α →
        VertexSuperAlgebra.prod (𝕜 := 𝕜) k
          (((MultiHeisenbergVOA.T (L := 2) (κ := α + 1))^[r]) (W2Gen α a)) v ∈ UnordW2 α := by
      intro a r k v hv
      rw [← MultiHeisenbergVOA.T_eq, VertexSuperAlgebra.prod_iter_T_left]
      refine Submodule.smul_mem _ _ ?_
      induction hv using Submodule.span_induction with
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
      | mem x hx =>
        rcases hx with ⟨l, rfl⟩
        rcases a with ⟨idx, hidx⟩
        match idx with
        | 0 =>
          exact UnordW2Le_le_UnordW2 α _
            (W2_1_prod_mem_UnordW2Le α (k - r) (listDegW2 l)
              (Submodule.subset_span ⟨l, le_refl _, rfl⟩))
        | 1 =>
          exact UnordW2Le_le_UnordW2 α _
            (W2_2_prod_mem_UnordW2Le α (k - r) (listDegW2 l)
              (Submodule.subset_span ⟨l, le_refl _, rfl⟩))
    induction ha using Submodule.span_induction generalizing n b with
    | zero => rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ (hx n b hb) (hy n b hb)
    | smul c x _ hx =>
      rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c (hx n b hb)
    | mem x hx =>
      rcases hx with ⟨l, rfl⟩
      induction l generalizing n b with
      | nil =>
        change VertexSuperAlgebra.prod (𝕜 := 𝕜) n (VertexSuperAlgebra.vac (𝕜 := 𝕜)) b ∈ _
        by_cases hn1 : n = -1
        · subst hn1; rwa [VertexSuperAlgebra.vac_neg_one]
        · rw [VertexSuperAlgebra.vac_prod_ne n b hn1]; exact Submodule.zero_mem _
      | cons hd tl ihtl =>
        rw [foldW2_cons, VertexSuperAlgebra.borcherds_normal_order (𝕜 := 𝕜) b n
          (VertexAlgebra.proj_even_eq _) (VertexAlgebra.proj_even_eq _)]
        obtain ⟨N₁, hN₁⟩ := VertexSuperAlgebra.truncation (𝕜 := 𝕜) (foldW2 α tl) b
        obtain ⟨N₂, hN₂⟩ := VertexSuperAlgebra.truncation (𝕜 := 𝕜)
          (((MultiHeisenbergVOA.T (L := 2) (κ := α + 1))^[hd.2]) (W2Gen α hd.1)) b
        have htr : ∀ j : ℕ, max (Int.toNat (max ((N₁ : ℤ) - n) 0)) N₂ ≤ j →
            VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1 - j)
                (((MultiHeisenbergVOA.T (L := 2) (κ := α + 1))^[hd.2]) (W2Gen α hd.1))
                (VertexSuperAlgebra.prod (𝕜 := 𝕜) (n + j) (foldW2 α tl) b) +
              Parity.koszulSign 𝕜 Parity.even Parity.even •
                VertexSuperAlgebra.prod (𝕜 := 𝕜) (n - 1 - j) (foldW2 α tl)
                  (VertexSuperAlgebra.prod (𝕜 := 𝕜) j
                    (((MultiHeisenbergVOA.T (L := 2) (κ := α + 1))^[hd.2]) (W2Gen α hd.1)) b) = 0 := by
          intro j hj
          rw [hN₁ (n + j) (by omega), map_zero, hN₂ j (by omega), map_zero, smul_zero, add_zero]
        rw [finiteSum_eq_sum_range htr]
        refine Submodule.sum_mem _ fun j _ => Submodule.add_mem _ ?_ ?_
        · exact hgen_prod hd.1 hd.2 (-1 - j) _ (ihtl (n + j) b hb)
        · rw [Parity.koszulSign_even_left, one_smul]
          exact ihtl (n - 1 - j) _ (hgen_prod hd.1 hd.2 j b hb)

end L2Closure

end W1Infinity.Fock
