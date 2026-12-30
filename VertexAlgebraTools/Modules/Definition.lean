module

public import VertexAlgebraTools.Basic.EvenAlgebras
public import Mathlib.Algebra.Lie.OfAssociative

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Modules over an even vertex algebra

A module over an even vertex algebra `V` is a space `M` with an operator `a₍ₙ₎` for every `a ∈ V` and `n ∈ ℤ`, linear in
`a`, such that `a₍ₙ₎v = 0` for large `n`, the vacuum acts by `|0⟩₍ₙ₎ = δ_{n,-1}`, and the Borcherds identity holds
(`VertexModule`). The operator `a₍ₙ₎` is written `act n a`.

The file derives the consequences of the Borcherds identity that `VertexAlgebraTools.Basic.EvenAlgebras` lists for the
vertex algebra itself: the commutator formula, the iterate formula, normal ordering, and the action of `Ta`. The last
one is not part of the definition: it is the iterate formula for `Ta = a₍₋₂₎|0⟩`.

A vertex algebra is a module over itself (`VertexModule.adjoint`), and a module can be restricted along a homomorphism
of vertex algebras (`VertexModule.comap`). Both are definitions and not instances.

*Source.* This is the notion of a module of De Sole and Kac, *Finite vs. affine W-algebras*,
arXiv:math-ph/0511055v3, Definition 2.19 with `Γ = ℤ`, for an even vertex algebra. The commutator formula is (2.49)
there, and the formula for `Ta` is (2.48), both for modes that are numbered by the conformal weight.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

/-- A module over an even vertex algebra: operators `act n a = a₍ₙ₎` on `M` with truncation, the vacuum axioms and the
Borcherds identity. -/
class VertexModule (R V M : Type*) [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]
    [AddCommGroup M] [Module R M] where
  /-- The mode `a₍ₙ₎` of `a` as an operator on the module. -/
  act : ℤ → V →ₗ[R] Module.End R M
  /-- `a₍ₙ₎v = 0` for large `n`. -/
  truncation : ∀ (a : V) (v : M), ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) ≤ n → act n a v = 0
  /-- `|0⟩₍₋₁₎` is the identity. -/
  vac_neg_one : ∀ v : M, act (-1) (vac (𝕜 := R)) v = v
  /-- `|0⟩₍ₙ₎ = 0` for `n ≠ -1`. -/
  vac_ne : ∀ (n : ℤ) (v : M), n ≠ -1 → act n (vac (𝕜 := R)) v = 0
  /-- The Borcherds identity: `∑ⱼ C(m,j) (a₍ₖ₊ⱼ₎b)₍ₘ₊ₙ₋ⱼ₎v` is equal to
  `∑ⱼ (-1)ʲ C(k,j) (a₍ₘ₊ₖ₋ⱼ₎b₍ₙ₊ⱼ₎v - (-1)ᵏ b₍ₙ₊ₖ₋ⱼ₎a₍ₘ₊ⱼ₎v)`, for all integers `m`, `n`, `k`. The sums are over
  `j ≥ 0`, and only finitely many terms are not zero. -/
  borcherds : ∀ (a b : V) (v : M) (m n k : ℤ),
    finiteSum (fun j => genChoose (m : R) j • act (m + n - j) (prod (𝕜 := R) (k + j) a b) v) =
      finiteSum (fun j => ((-1 : R) ^ j * genChoose (k : R) j) •
        (act (m + k - j) a (act (n + j) b v) - intSign R k • act (n + k - j) b (act (m + j) a v)))

namespace VertexModule

section Formulas

variable {R V M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]
  [AddCommGroup M] [Module R M] [VertexModule R V M]

/-- `a₍ₖ₊ⱼ₎v = 0` for large natural numbers `j`. -/
theorem truncation_nat (a : V) (v : M) (k : ℤ) : ∃ N : ℕ, ∀ j : ℕ, N ≤ j → act (R := R) (k + j) a v = 0 := by
  obtain ⟨N, hN⟩ := truncation (R := R) a v
  exact ⟨(N - k).toNat, fun j hj => hN _ (by omega)⟩

/-- Commutator formula: `a₍ₘ₎(b₍ₙ₎v) = b₍ₙ₎(a₍ₘ₎v) + ∑ⱼ C(m,j) (a₍ⱼ₎b)₍ₘ₊ₙ₋ⱼ₎v`. -/
theorem comm_formula (a b : V) (v : M) (m n : ℤ) :
    act (R := R) m a (act (R := R) n b v) =
      act (R := R) n b (act (R := R) m a v) +
        finiteSum (fun j => genChoose (m : R) j • act (R := R) (m + n - j) (prod (𝕜 := R) j a b) v) := by
  have h := borcherds (R := R) a b v m n 0
  simp only [zero_add, add_zero, intSign_zero, one_smul] at h
  rw [h, finiteSum_eq_single 0 fun j hj => ?_]
  · simp
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [Int.cast_zero, genChoose_zero_succ, mul_zero, zero_smul]

/-- The commutator formula for a nonnegative mode, as a finite sum. -/
theorem comm_formula_nat (a b : V) (v : M) (m : ℕ) (n : ℤ) :
    act (R := R) (m : ℤ) a (act (R := R) n b v) =
      act (R := R) n b (act (R := R) (m : ℤ) a v) +
        ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : R) •
          act (R := R) (m + n - j) (prod (𝕜 := R) (j : ℤ) a b) v := by
  rw [comm_formula]
  congr 1
  rw [finiteSum_eq_sum_range (N := m + 1) fun j hj => by
    rw [genChoose_nat, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_smul]]
  exact Finset.sum_congr rfl fun j _ => by rw [genChoose_nat]

/-- Iterate formula for `(a₍ₖ₎b)₍ₙ₎v`. -/
theorem iterate_formula (a b : V) (v : M) (k n : ℤ) :
    act (R := R) n (prod (𝕜 := R) k a b) v =
      finiteSum (fun j => ((-1 : R) ^ j * genChoose (k : R) j) •
        (act (R := R) (k - j) a (act (R := R) (n + j) b v) -
          intSign R k • act (R := R) (n + k - j) b (act (R := R) j a v))) := by
  have h := borcherds (R := R) a b v 0 n k
  simp only [Int.cast_zero, zero_add] at h
  rw [← h, finiteSum_eq_single 0 fun j hj => ?_]
  · simp
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [genChoose_zero_succ, zero_smul]

/-- Normal ordering: `(a₍₋₁₎b)₍ₙ₎v = ∑ⱼ a₍₋₁₋ⱼ₎(b₍ₙ₊ⱼ₎v) + b₍ₙ₋₁₋ⱼ₎(a₍ⱼ₎v)`. -/
theorem normal_formula (a b : V) (v : M) (n : ℤ) :
    act (R := R) n (prod (𝕜 := R) (-1) a b) v =
      finiteSum (fun j => act (R := R) (-1 - j) a (act (R := R) (n + j) b v) +
        act (R := R) (n - 1 - j) b (act (R := R) j a v)) := by
  rw [iterate_formula]
  refine finiteSum_congr fun j => ?_
  rw [Int.cast_neg, Int.cast_one, genChoose_neg_one, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul,
    intSign_neg_one, neg_smul, one_smul, sub_neg_eq_add, ← sub_eq_add_neg]

/-- Translation: `(Ta)₍ₙ₎v = -n a₍ₙ₋₁₎v`. This is the iterate formula for `Ta = a₍₋₂₎|0⟩`. -/
theorem act_T (n : ℤ) (a : V) (v : M) :
    act (R := R) n (T (𝕜 := R) a) v = -(n : R) • act (R := R) (n - 1) a v := by
  have hc : ∀ j : ℕ, (-1 : R) ^ j * genChoose ((-2 : ℤ) : R) j = (j : R) + 1 := fun j => by
    have e : (j : R) - ((-2 : ℤ) : R) - 1 = ((j + 1 : ℕ) : R) := by push_cast; ring
    rw [genChoose_neg, e, genChoose_natCast, Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one]
  have hs : intSign R (-2) = 1 := by simp [intSign]
  rw [← prod_neg_two_vac, iterate_formula]
  simp only [hc, hs, one_smul]
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · -- only `|0⟩₍ₙ₊ⱼ₎` with `j = -1 - n` contributes
    obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = -1 - (r : ℤ) := ⟨(-1 - n).toNat, by omega⟩
    rw [finiteSum_eq_single r fun j hj => by
      rw [vac_ne _ _ (by omega), vac_ne _ _ (by omega), map_zero, sub_zero, smul_zero]]
    have e1 : (-1 : ℤ) - r + r = -1 := by ring
    have e2 : (-2 : ℤ) - r = -1 - r - 1 := by ring
    rw [e1, vac_neg_one, vac_ne _ _ (by omega), sub_zero, e2]
    congr 1
    push_cast; ring
  · rw [finiteSum_eq_zero fun j => by
      rw [vac_ne _ _ (by omega), vac_ne _ _ (by omega), map_zero, sub_zero, smul_zero]]
    rw [Int.cast_zero, neg_zero, zero_smul]
  · -- only `|0⟩₍ₙ₋₂₋ⱼ₎` with `j = n - 1` contributes
    obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = (r : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
    rw [finiteSum_eq_single r fun j hj => by
      rw [vac_ne _ _ (by omega), vac_ne _ _ (by omega), map_zero, sub_zero, smul_zero]]
    have e1 : (r : ℤ) + 1 + -2 - r = -1 := by ring
    rw [e1, vac_neg_one, vac_ne _ _ (by omega), map_zero, zero_sub, smul_neg, ← neg_smul, add_sub_cancel_right]
    push_cast; rfl

/-- Iterated translation: `(Tʳa)₍ₘ₎v = (-1)ʳ r! C(m,r) a₍ₘ₋ᵣ₎v`. -/
theorem act_iter_T (r : ℕ) (m : ℤ) (a : V) (v : M) :
    act (R := R) m (((T (𝕜 := R))^[r]) a) v =
      ((-1 : R) ^ r * (r.factorial : R) * genChoose (m : R) r) • act (R := R) (m - r) a v := by
  induction r generalizing m with
  | zero => simp
  | succ r ih =>
    have h1 : genChoose (m : R) (r + 1) * ((r + 1 : ℕ) : R) = (m : R) * genChoose ((m - 1 : ℤ) : R) r := by
      have hm := genChoose_mul_choose (𝕜 := R) (m : R) 1 r
      rw [Nat.add_comm 1 r, Nat.choose_one_right, genChoose_one_right, Nat.cast_one] at hm
      rw [Int.cast_sub, Int.cast_one]
      exact hm
    have e : m - 1 - (r : ℤ) = m - ((r + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [Function.iterate_succ_apply', act_T, ih (m - 1), smul_smul, e, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    congr 1
    linear_combination ((-1 : R) ^ r * (r.factorial : R)) * h1

/-- Normal ordering with derivatives of the first factor:
`((Tʳa)₍₋₁₎b)₍ₙ₎v = ∑ⱼ (j+1)⋯(j+r) (a₍₋₁₋ᵣ₋ⱼ₎(b₍ₙ₊ⱼ₎v) + (-1)ʳ b₍ₙ₋₁₋ᵣ₋ⱼ₎(a₍ⱼ₎v))`. -/
theorem normal_iter_T_formula (r : ℕ) (a b : V) (v : M) (n : ℤ) :
    act (R := R) n (prod (𝕜 := R) (-1) (((T (𝕜 := R))^[r]) a) b) v =
      finiteSum (fun j => ((j + r).descFactorial r : R) •
        (act (R := R) (-1 - r - j) a (act (R := R) (n + j) b v) +
          (-1 : R) ^ r • act (R := R) (n - 1 - r - j) b (act (R := R) j a v))) := by
  obtain ⟨N₁, hN₁⟩ := truncation_nat (R := R) b v n
  obtain ⟨N₂, hN₂⟩ := truncation (R := R) a v
  rw [prod_neg_one_iter_T, map_smul, LinearMap.smul_apply, iterate_formula, ← finiteSum_smul _
    ⟨N₁ + N₂, fun j hj => by
      rw [hN₁ j (by omega), hN₂ j (by omega), map_zero, map_zero, smul_zero, sub_zero, smul_zero]⟩]
  refine finiteSum_congr fun j => ?_
  have e1 : (j : R) - ((-1 - (r : ℤ) : ℤ) : R) - 1 = ((j + r : ℕ) : R) := by push_cast; ring
  have e2 : intSign R (-1 - (r : ℤ)) = -(-1 : R) ^ r := by
    rw [intSign_sub, intSign_neg_one, intSign_natCast, neg_one_mul]
  have e3 : n + (-1 - (r : ℤ)) - j = n - 1 - r - j := by ring
  rw [genChoose_neg, e1, genChoose_natCast, e2, e3, neg_smul, sub_neg_eq_add, smul_smul, ← Nat.cast_mul,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_symm_add]

/-- Normal ordering with derivatives of the first factor, sorted by the modes of `a`:
`((Tʳa)₍₋₁₎b)₍ₙ₎v = ∑ᵢ i(i-1)⋯(i-r+1) a₍₋₁₋ᵢ₎(b₍ₙ₋ᵣ₊ᵢ₎v) + (-1)ʳ ∑ᵢ (i+1)⋯(i+r) b₍ₙ₋₁₋ᵣ₋ᵢ₎(a₍ᵢ₎v)`. -/
theorem normal_iter_T_split (r : ℕ) (a b : V) (v : M) (n : ℤ) :
    act (R := R) n (prod (𝕜 := R) (-1) (((T (𝕜 := R))^[r]) a) b) v =
      finiteSum (fun i => (i.descFactorial r : R) • act (R := R) (-1 - i) a (act (R := R) (n - r + i) b v)) +
        (-1 : R) ^ r • finiteSum (fun i => ((i + r).descFactorial r : R) •
          act (R := R) (n - 1 - r - i) b (act (R := R) i a v)) := by
  obtain ⟨N₁, hN₁⟩ := truncation_nat (R := R) b v n
  obtain ⟨N₂, hN₂⟩ := truncation (R := R) a v
  have h1 : ∀ j : ℕ, N₁ ≤ j → ((j + r).descFactorial r : R) •
      act (R := R) (-1 - r - j) a (act (R := R) (n + j) b v) = 0 := fun j hj => by
    rw [hN₁ j hj, map_zero, smul_zero]
  have h2 : ∀ j : ℕ, N₂ ≤ j → ((j + r).descFactorial r : R) •
      act (R := R) (n - 1 - r - j) b (act (R := R) j a v) = 0 := fun j hj => by
    rw [hN₂ j (by omega), map_zero, smul_zero]
  have h3 : ∀ i : ℕ, r + N₁ ≤ i → (i.descFactorial r : R) •
      act (R := R) (-1 - i) a (act (R := R) (n - r + i) b v) = 0 := fun i hi => by
    have e : n - r + i = n + ((i - r : ℕ) : ℤ) := by omega
    rw [e, hN₁ _ (by omega), map_zero, smul_zero]
  rw [normal_iter_T_formula, ← finiteSum_smul _ ⟨N₂, h2⟩, finiteSum_eq_sum_range h3, Finset.sum_range_add,
    Finset.sum_eq_zero (s := Finset.range r) fun i hi => by
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hi), Nat.cast_zero, zero_smul],
    zero_add]
  have h4 : ∑ j ∈ Finset.range N₁, ((r + j).descFactorial r : R) •
      act (R := R) (-1 - ((r + j : ℕ) : ℤ)) a (act (R := R) (n - r + ((r + j : ℕ) : ℤ)) b v) =
        finiteSum fun j => ((j + r).descFactorial r : R) •
          act (R := R) (-1 - r - j) a (act (R := R) (n + j) b v) := by
    rw [finiteSum_eq_sum_range h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e1 : (-1 : ℤ) - ((r + j : ℕ) : ℤ) = -1 - r - j := by push_cast; ring
    have e2 : n - r + ((r + j : ℕ) : ℤ) = n + j := by push_cast; ring
    rw [e1, e2, Nat.add_comm r j]
  rw [h4, ← finiteSum_add ⟨N₁, h1⟩ ⟨N₂, fun j hj => by rw [h2 j hj, smul_zero]⟩]
  exact finiteSum_congr fun j => by rw [smul_add, smul_comm]

end Formulas

/-! ### The formulas as identities of operators -/

section Operators

variable {R V M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]
  [AddCommGroup M] [Module R M] [VertexModule R V M]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- `|0⟩₍ₙ₎ = δ_{n,-1}`. -/
theorem act_vac (n : ℤ) : act (R := R) (M := M) n (vac (𝕜 := R) (V := V)) = if n = -1 then 1 else 0 := by
  ext v
  split_ifs with h
  · rw [h, vac_neg_one]; rfl
  · rw [vac_ne n v h]; rfl

/-- `(Ta)₍ₙ₎ = -n a₍ₙ₋₁₎`. -/
theorem act_T_eq (n : ℤ) (a : V) :
    act (R := R) (M := M) n (T (𝕜 := R) a) = -(n : R) • act (R := R) (M := M) (n - 1) a :=
  LinearMap.ext (act_T n a)

/-- `[a₍ₘ₎, b₍ₙ₎] = ∑ⱼ C(m,j) (a₍ⱼ₎b)₍ₘ₊ₙ₋ⱼ₎`, for all integers `m`, `n`, when `a₍ⱼ₎b = 0` for `j ≥ N`. -/
theorem lie_act {a b : V} {N : ℕ} (hN : ∀ j : ℕ, N ≤ j → prod (𝕜 := R) (j : ℤ) a b = 0) (m n : ℤ) :
    ⁅act (R := R) (M := M) m a, act (R := R) (M := M) n b⁆ =
      ∑ j ∈ Finset.range N, genChoose (m : R) j • act (R := R) (M := M) (m + n - j) (prod (𝕜 := R) (j : ℤ) a b) := by
  ext v
  have h := comm_formula (R := R) a b v m n
  rw [finiteSum_eq_sum_range (N := N) fun j hj => by
    rw [hN j hj, map_zero, LinearMap.zero_apply, smul_zero]] at h
  change act (R := R) m a (act (R := R) n b v) - act (R := R) n b (act (R := R) m a v) = _
  rw [h, add_sub_cancel_left, LinearMap.sum_apply]
  rfl

/-- `[a₍ₘ₎, b₍ₙ₎] = ∑ⱼ C(m,j) (a₍ⱼ₎b)₍ₘ₊ₙ₋ⱼ₎` for `m ≥ 0`. -/
theorem lie_act_nat (a b : V) (m : ℕ) (n : ℤ) :
    ⁅act (R := R) (M := M) (m : ℤ) a, act (R := R) (M := M) n b⁆ =
      ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : R) •
        act (R := R) (M := M) (m + n - j) (prod (𝕜 := R) (j : ℤ) a b) := by
  ext v
  change act (R := R) (m : ℤ) a (act (R := R) n b v) - act (R := R) n b (act (R := R) (m : ℤ) a v) = _
  rw [comm_formula_nat, add_sub_cancel_left, LinearMap.sum_apply]
  rfl

end Operators

/-! ### The adjoint module and restriction -/

section Constructions

variable (R V : Type*) [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]

/-- **The adjoint module**: a vertex algebra as a module over itself, `act n a b = a₍ₙ₎b`. -/
@[reducible] def adjoint : VertexModule R V V where
  act n := prod (𝕜 := R) n
  truncation := VertexSuperAlgebra.truncation (𝕜 := R)
  vac_neg_one := VertexSuperAlgebra.vac_neg_one (𝕜 := R)
  vac_ne := VertexSuperAlgebra.vac_prod_ne (𝕜 := R)
  borcherds a b v m n k := by
    have h := VertexSuperAlgebra.borcherds (𝕜 := R) v m n k (VertexAlgebra.proj_even_eq a)
      (VertexAlgebra.proj_even_eq b)
    simpa only [Parity.koszulSign_even_left, mul_one] using h

variable {R V}

@[simp] theorem adjoint_act (n : ℤ) (a b : V) : (adjoint R V).act n a b = prod (𝕜 := R) n a b := rfl

variable {W M : Type*} [AddCommGroup W] [Module R W] [VertexAlgebra R W] [AddCommGroup M] [Module R M]

/-- **Restriction** of a module along a homomorphism `φ` of vertex algebras: `a₍ₙ₎` acts as `φ(a)₍ₙ₎`. -/
@[reducible] def comap (φ : VertexAlgHom R V W) [VertexModule R W M] : VertexModule R V M where
  act n := (act (R := R) (V := W) (M := M) n).comp φ.toLinearMap
  truncation a v := truncation (R := R) (φ a) v
  vac_neg_one v := by
    change act (R := R) (-1) (φ (vac (𝕜 := R))) v = v
    rw [φ.map_vac, vac_neg_one]
  vac_ne n v hn := by
    change act (R := R) n (φ (vac (𝕜 := R))) v = 0
    rw [φ.map_vac, vac_ne n v hn]
  borcherds a b v m n k := by
    have h := borcherds (R := R) (φ a) (φ b) v m n k
    simp only [← φ.map_prod] at h
    exact h

@[simp] theorem comap_act (φ : VertexAlgHom R V W) [VertexModule R W M] (n : ℤ) (a : V) :
    (comap φ : VertexModule R V M).act n a = act (R := R) n (φ a) := rfl

end Constructions

end VertexModule

end VertexAlgebraTools
