module

public import W1Infinity.Construction.Monomials
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Miura fields of two bosons: closure under all products

Two free bosons `J₀`, `J₁` of level `α + 1`, where `α` is an element of a commutative `ℚ`-algebra, have the Miura fields
`U₁ = J₀ + J₁` and `U₂ = J₀₍₋₁₎J₁ - α T J₁` (`W2_1 α`, `W2_2 α`). This file proves that the ordered products of their
derivatives span a vertex subalgebra. This is the case of rank two. No condition on `α` is needed.

* The operator products of the two fields are given by `a₍ₙ₎b` for `n ≥ 0`. With `Q = U₁₍₋₁₎U₁ - 2U₂ - 2α T U₁`

  `U₁₍₁₎U₁ = 2(α+1)|0⟩`, `U₁₍₁₎U₂ = (α+1)U₁`, `U₁₍₂₎U₂ = -2α(α+1)|0⟩`,

  `U₂₍₀₎U₂ = ½(α+1) T Q`, `U₂₍₁₎U₂ = (α+1)Q`, `U₂₍₃₎U₂ = (α+1)(α+1-6α²)|0⟩`,

  and the other `U₁₍ₙ₎U₁`, `U₁₍ₙ₎U₂`, `U₂₍ₙ₎U₂` with `n ≥ 0` vanish (`W2_1_prod_W2_1`, `W2_1_prod_W2_2`,
  `W2_2_prod_W2_2`). The products `U₂₍ₙ₎U₁` are in `W2_2_prod_W2_1`.
* `PBWSpan α L` is the span of the Miura monomials of `L` bosons with fields of spin at most `L`
  (`W1Infinity.Construction.Monomials`).
* `UnordW2_eq_PBWSpan`: for `L = 2`, products of the derivatives of `U₁` and `U₂` in any order have the same span.
* `w2Subalgebra α`: this span is a vertex subalgebra of the algebra of the two bosons.

Call an ordered product of derivatives of `U₁` and `U₂` a word. Its total spin is the sum of the spins of the fields,
where derivatives do not count (`listDegW2`). The products `a₍ₙ₎b`, `n ≥ 0`, of two of the fields contain only words
whose total spin is less than the sum of the two spins. So by the commutator formula an exchange of two neighbours
changes a word by words of smaller total spin, and an induction on the total spin brings every word into the fixed
order. The closure under products follows from the formula for the modes of `a₍₋₁₎b`.

For more than two bosons no operator products are computed. `W1Infinity.Construction.FixedRank` reduces this case to two
bosons. That the ordered products are linearly independent is proved there as well.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Fock

open VertexAlgebraTools

open scoped TensorProduct

section L2Closure

variable {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜]

/-- The span `W_L` of the Miura monomials `evalMiuraPBW α L m` that contain only fields of spin at most `L`
(`inFilt L m`), a submodule of the space of `L` free bosons of level `α + 1`. Here `α` is an element of a
commutative `ℚ`-algebra. -/
def PBWSpan (α : 𝕜) (L : ℕ) : Submodule 𝕜 (FreeBosons 𝕜 L (α + 1)) :=
  Submodule.span 𝕜 { v : FreeBosons 𝕜 L (α + 1) |
    ∃ m : WMonomial, inFilt L m ∧ v = evalMiuraPBW α L m }

/-- A Miura monomial of `L` bosons that contains only fields of spin at most `L` lies in the span `W_L`
(`PBWSpan α L`). -/
theorem evalMiuraPBW_mem_PBWSpan (α : 𝕜) (L : ℕ) {m : WMonomial} (hm : inFilt L m) :
    evalMiuraPBW α L m ∈ PBWSpan α L :=
  Submodule.subset_span ⟨m, hm, rfl⟩

/-- The vacuum lies in the span `W_L` (`PBWSpan α L`). It is the Miura monomial without letters. -/
theorem vac_mem_PBWSpan (α : 𝕜) (L : ℕ) :
    FreeBosons.vac (𝕜 := 𝕜) (L := L) (κ := α + 1) ∈ PBWSpan α L := by
  have h0 : inFilt L 0 := fun _ hp => by simp at hp
  have hev : evalMiuraPBW α L 0 = FreeBosons.vac := by
    simp [evalMiuraPBW, wMonList_zero]
  exact hev ▸ evalMiuraPBW_mem_PBWSpan α L h0

/-- The products with a derivative in the second place, in an arbitrary vertex superalgebra:
`a₍ₙ₎(Tb) = T(a₍ₙ₎b) + n a₍ₙ₋₁₎b` for all vectors `a` and `b` and all integers `n`. -/
theorem prod_T_right {V : Type*} [AddCommGroup V] [Module 𝕜 V] [VertexSuperAlgebra 𝕜 V]
    (n : ℤ) (a b : V) :
    VertexSuperAlgebra.prod (𝕜 := 𝕜) n a (VertexSuperAlgebra.T (𝕜 := 𝕜) b) =
      VertexSuperAlgebra.T (𝕜 := 𝕜) (VertexSuperAlgebra.prod (𝕜 := 𝕜) n a b) +
        (n : 𝕜) • VertexSuperAlgebra.prod (𝕜 := 𝕜) (n - 1) a b := by
  have h := VertexSuperAlgebra.T_prod (𝕜 := 𝕜) n a b
  rw [VertexSuperAlgebra.prod_T_left] at h
  rw [h, neg_smul]; abel

/-- The products with negative index in an arbitrary vertex superalgebra: `a₍₋₁₋ₖ₎b = (Tᵏa)₍₋₁₎b/k!` for all vectors `a`
and `b` and all `k ≥ 0`. -/
theorem prod_neg_succ_eq_iter_T {V : Type*} [AddCommGroup V] [Module 𝕜 V] [VertexSuperAlgebra 𝕜 V]
    (k : ℕ) (a b : V) :
    VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1 - (k : ℤ)) a b =
      VertexAlgebraTools.invFact 𝕜 k • VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1)
        (((VertexSuperAlgebra.T (𝕜 := 𝕜))^[k]) a) b := by
  rw [VertexSuperAlgebra.prod_iter_T_left, smul_smul, Int.cast_neg, Int.cast_one,
    genChoose_neg_one]
  have hcoeff : VertexAlgebraTools.invFact 𝕜 k * ((-1 : 𝕜) ^ k * (k.factorial : 𝕜) * (-1 : 𝕜) ^ k) = 1 := by
    have hsq : (-1 : 𝕜) ^ k * (-1 : 𝕜) ^ k = 1 := by rw [← mul_pow]; norm_num
    calc VertexAlgebraTools.invFact 𝕜 k * ((-1 : 𝕜) ^ k * (k.factorial : 𝕜) * (-1 : 𝕜) ^ k)
        = (VertexAlgebraTools.invFact 𝕜 k * (k.factorial : 𝕜)) * ((-1 : 𝕜) ^ k * (-1 : 𝕜) ^ k) := by ring
      _ = 1 * 1 := by rw [VertexAlgebraTools.invFact_mul_fact, hsq]
      _ = 1 := mul_one 1
  rw [hcoeff, one_smul]

/-- The first Miura field `U₁ = J₀ + J₁` of two free bosons of level `α + 1`. -/
abbrev W2_1 (α : 𝕜) : FreeBosons 𝕜 2 (α + 1) := FreeBosons.miuraU α 2 1

/-- The second Miura field `U₂ = J₀₍₋₁₎J₁ - α T J₁` of two free bosons of level `α + 1`. -/
abbrev W2_2 (α : 𝕜) : FreeBosons 𝕜 2 (α + 1) := FreeBosons.miuraU α 2 2

/-- The field `U₁` as a polynomial in the creation modes `x_{i,r} = Jᵢ₍₋₁₋ᵣ₎` of the two bosons is
`x_{0,0} + x_{1,0}`. -/
theorem W2_1_val (α : 𝕜) :
    (W2_1 α).val = MvPolynomial.X ((0 : Fin 2), 0) + MvPolynomial.X ((1 : Fin 2), 0) := by
  rw [W2_1, FreeBosons.miuraU_two_one, FreeBosons.add_val,
    FreeBosons.J_val, FreeBosons.J_val]

/-- The field `U₂` as a polynomial in the creation modes `x_{i,r} = Jᵢ₍₋₁₋ᵣ₎` of the two bosons is
`x_{0,0} x_{1,0} - α x_{1,1}`. -/
theorem W2_2_val (α : 𝕜) :
    (W2_2 α).val = MvPolynomial.X ((0 : Fin 2), 0) * MvPolynomial.X ((1 : Fin 2), 0) -
      α • MvPolynomial.X ((1 : Fin 2), 1) := by
  rw [W2_2, FreeBosons.miuraU_two_two, FreeBosons.sub_val,
    FreeBosons.smul_val, FreeBosons.prod_J,
    show (-1 : ℤ) = -1 - ((0 : ℕ) : ℤ) by omega, FreeBosons.aMode_neg_val,
    FreeBosons.J_val, FreeBosons.T_val, FreeBosons.J_val,
    FreeBosons.T_poly_X]
  simp

/-- The products of a current with `J₀₍₋₁₎J₁` for two bosons of level `α + 1`: `J₀₍₁₎(J₀₍₋₁₎J₁) = (α+1)J₁` and
`J₁₍₁₎(J₀₍₋₁₎J₁) = (α+1)J₀`. The products `Jᵢ₍ₙ₎(J₀₍₋₁₎J₁)` for all other `n ≥ 0` are zero. -/
private theorem J_prod_J0J1 (α : 𝕜) (i : Fin 2) (n : ℕ) :
    VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) (FreeBosons.J (κ := α + 1) i)
      (VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1) (FreeBosons.J 0) (FreeBosons.J 1)) =
    if n = 1 then
      (α + 1) • (if i = 0 then FreeBosons.J 1 else FreeBosons.J 0)
    else 0 := by
  apply FreeBosons.ext
  rw [FreeBosons.prod_J]
  cases n with
  | zero => simp [FreeBosons.aMode_zero]
  | succ n' =>
    rw [show ((n' + 1 : ℕ) : ℤ) = (n' : ℤ) + 1 by omega, FreeBosons.aMode_pos_val,
      FreeBosons.prod_J, show (-1 : ℤ) = -1 - ((0 : ℕ) : ℤ) by omega,
      FreeBosons.aMode_neg_val, FreeBosons.J_val, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_X, MvPolynomial.pderiv_X, Pi.single_apply, Pi.single_apply]
    cases n' with
    | zero =>
      simp only [zero_add, Nat.cast_one, one_mul, ↓reduceIte,
        FreeBosons.smul_val]
      fin_cases i
      · have hne : ((1 : Fin 2), (0 : ℕ)) ≠ ((0 : Fin 2), 0) := by decide
        simp [hne, FreeBosons.J_val]
      · have hne : ((0 : Fin 2), (0 : ℕ)) ≠ ((1 : Fin 2), 0) := by decide
        simp [hne, FreeBosons.J_val]
    | succ m =>
      have hne0 : ((0 : Fin 2), (0 : ℕ)) ≠ (i, m + 1) := fun h => by
        have := (Prod.mk.inj h).2; omega
      have hne1 : ((1 : Fin 2), (0 : ℕ)) ≠ (i, m + 1) := fun h => by
        have := (Prod.mk.inj h).2; omega
      simp [hne0, hne1]

/-- The products of a current with `T J₁` for two bosons of level `α + 1`: `J₁₍₂₎(T J₁) = 2(α+1)|0⟩`, and all other
products `Jᵢ₍ₙ₎(T J₁)` with `n ≥ 0` are zero. -/
private theorem J_prod_TJ1 (α : 𝕜) (i : Fin 2) (n : ℕ) :
    VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) (FreeBosons.J (κ := α + 1) i)
      (FreeBosons.T (FreeBosons.J 1)) =
    if n = 2 ∧ i = 1 then (2 * (α + 1)) • FreeBosons.vac else 0 := by
  apply FreeBosons.ext
  rw [FreeBosons.prod_J]
  cases n with
  | zero => simp [FreeBosons.aMode_zero]
  | succ n' =>
    rw [show ((n' + 1 : ℕ) : ℤ) = (n' : ℤ) + 1 by omega, FreeBosons.aMode_pos_val,
      FreeBosons.T_val, FreeBosons.J_val, FreeBosons.T_poly_X,
      Nat.zero_add, Nat.cast_one, one_smul, MvPolynomial.pderiv_X, Pi.single_apply]
    by_cases h : n' = 1 ∧ i = 1
    · rcases h with ⟨rfl, rfl⟩
      simp [FreeBosons.vac_val]
    · have hne : ((1 : Fin 2), (1 : ℕ)) ≠ (i, n') := fun heq => by
        have h1 := (Prod.mk.inj heq).1
        have h2 := (Prod.mk.inj heq).2
        exact h ⟨h2.symm, h1.symm⟩
      simp [hne, h]

/-- The operator product of `U₁` with itself for two bosons of level `α + 1`: `U₁₍₁₎U₁ = 2(α+1)|0⟩`, and `U₁₍ₙ₎U₁ = 0`
for all other `n ≥ 0`. -/
theorem W2_1_prod_W2_1 (α : 𝕜) (n : ℕ) :
    VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) (W2_1 α) (W2_1 α) =
      if n = 1 then (2 * (α + 1)) • FreeBosons.vac else 0 := by
  rw [W2_1, FreeBosons.miuraU_two_one]
  simp only [map_add, LinearMap.add_apply]
  cases n with
  | zero => simp
  | succ n' =>
    cases n' with
    | zero =>
      simp only [Nat.zero_add, Nat.cast_one, FreeBosons.J_prod_one, ↓reduceIte,
        FreeBosons.vac_eq]
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      rw [ite_eq_right h01, ite_eq_right h10, zero_smul, add_zero, zero_add, ← add_smul]
      congr 1; ring
    | succ m =>
      have hge : (2 : ℤ) ≤ ((m + 2 : ℕ) : ℤ) := by omega
      rw [FreeBosons.J_prod_ge_two 0 0 hge, FreeBosons.J_prod_ge_two 1 0 hge,
        FreeBosons.J_prod_ge_two 0 1 hge, FreeBosons.J_prod_ge_two 1 1 hge,
        ite_eq_right (by omega), add_zero, add_zero]

/-- The operator product of `U₁` and `U₂` for two bosons of level `α + 1`: `U₁₍₁₎U₂ = (α+1)U₁`, `U₁₍₂₎U₂ = -2α(α+1)|0⟩`,
and `U₁₍ₙ₎U₂ = 0` for all other `n ≥ 0`. -/
theorem W2_1_prod_W2_2 (α : 𝕜) (n : ℕ) :
    VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) (W2_1 α) (W2_2 α) =
      if n = 1 then (α + 1) • W2_1 α
      else if n = 2 then (-2 * α * (α + 1)) • FreeBosons.vac
      else 0 := by
  rw [W2_1, W2_2, FreeBosons.miuraU_two_one, FreeBosons.miuraU_two_two]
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

/-- The operator product of `U₂` and `U₁` for two bosons of level `α + 1`: `U₂₍₀₎U₁ = (α+1) T U₁`, `U₂₍₁₎U₁ = (α+1)U₁`,
`U₂₍₂₎U₁ = 2α(α+1)|0⟩`, and `U₂₍ₙ₎U₁ = 0` for `n ≥ 3`. It follows from the operator product of `U₁` and `U₂` by skew
symmetry. -/
theorem W2_2_prod_W2_1 (α : 𝕜) (n : ℕ) :
    VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) (W2_2 α) (W2_1 α) =
      if n = 0 then (α + 1) • FreeBosons.T (W2_1 α)
      else if n = 1 then (α + 1) • W2_1 α
      else if n = 2 then (2 * α * (α + 1)) • FreeBosons.vac
      else 0 := by
  rw [VertexSuperAlgebra.skew_symmetry (𝕜 := 𝕜) (n : ℤ)
    (VertexAlgebra.proj_even_eq (W2_2 α)) (VertexAlgebra.proj_even_eq (W2_1 α)),
    Parity.koszulSign_even_left, one_smul]
  have hzero : ∀ j : ℕ, 3 ≤ n + j →
      (intSign 𝕜 ((n : ℤ) + 1 + j) * VertexAlgebraTools.invFact 𝕜 j) •
        (((VertexSuperAlgebra.T (𝕜 := 𝕜))^[j])
          (VertexSuperAlgebra.prod (𝕜 := 𝕜) ((n : ℤ) + j) (W2_1 α) (W2_2 α))) = 0 := by
    intro j hj
    rw [show (n : ℤ) + (j : ℤ) = ((n + j : ℕ) : ℤ) by push_cast; rfl, W2_1_prod_W2_2,
      ite_eq_right (by omega), ite_eq_right (by omega)]
    have hT0 : ∀ k, ((VertexSuperAlgebra.T (𝕜 := 𝕜))^[k]) (0 : FreeBosons 𝕜 2 (α + 1)) = 0 := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]
    rw [hT0 j, smul_zero]
  rw [finiteSum_eq_sum_range (N := 3) (fun j hj => hzero j (by omega))]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Function.iterate_zero_apply, Function.iterate_succ_apply',
    VertexAlgebraTools.invFact_zero, VertexAlgebraTools.invFact_one, mul_one,
    show ∀ k : ℕ, (n : ℤ) + (k : ℤ) = ((n + k : ℕ) : ℤ) from fun k => by push_cast; rfl,
    W2_1_prod_W2_2, FreeBosons.T_eq]
  rcases n with _ | _ | _ | n'
  · simp only [show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 2 by decide, show (2 : ℕ) ≠ 1 by decide,
      ↓reduceIte, smul_zero, zero_add, map_smul, FreeBosons.T_vac, add_zero,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    rw [map_zero, smul_zero, add_zero, show intSign 𝕜 (1 + 1) = 1 by simp [intSign], one_smul]
  · simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, show (1 : ℕ) + 0 = 1 by rfl,
      show (1 : ℕ) + 1 = 2 by rfl, show (1 : ℕ) + 2 = 3 by rfl, show (2 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, map_zero, map_smul,
      FreeBosons.T_vac, smul_zero, add_zero, Nat.cast_zero, Nat.cast_one]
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

/-- The operator product of `U₂` with itself for two bosons of level `α + 1`. Put `Q = U₁₍₋₁₎U₁ - 2U₂ - 2α T U₁`. Then

* `U₂₍₀₎U₂ = ½(α+1) T Q`,
* `U₂₍₁₎U₂ = (α+1) Q`,
* `U₂₍₂₎U₂ = 0`,
* `U₂₍₃₎U₂ = (α+1)(α+1-6α²)|0⟩`,
* `U₂₍ₙ₎U₂ = 0` for `n ≥ 4`. -/
theorem W2_2_prod_W2_2 (α : 𝕜) (n : ℕ) :
    VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) (W2_2 α) (W2_2 α) =
      if n = 0 then
        (algebraMap ℚ 𝕜 (2⁻¹) * (α + 1)) •
          FreeBosons.T (VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1) (W2_1 α) (W2_1 α) -
            (2 : 𝕜) • W2_2 α - (2 * α) • FreeBosons.T (W2_1 α))
      else if n = 1 then
        (α + 1) • (VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1) (W2_1 α) (W2_1 α) -
          (2 : 𝕜) • W2_2 α - (2 * α) • FreeBosons.T (W2_1 α))
      else if n = 3 then
        ((α + 1) * (α + 1 - 6 * α ^ 2)) • FreeBosons.vac
      else 0 := by
  let A : FreeBosons 𝕜 2 (α + 1) :=
    VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1) (FreeBosons.J 0) (FreeBosons.J 1)
  let B : FreeBosons 𝕜 2 (α + 1) := FreeBosons.T (FreeBosons.J 1)
  have hW2 : W2_2 α = A - α • B := FreeBosons.miuraU_two_two α
  have hJA : ∀ (i : Fin 2) (k : ℕ), FreeBosons.aMode (κ := α + 1) i (k : ℤ) A =
      if k = 1 then (α + 1) • (if i = 0 then FreeBosons.J 1 else FreeBosons.J 0)
      else 0 := fun i k => by
    rw [← FreeBosons.prod_J]; exact J_prod_J0J1 α i k
  have hJB : ∀ (i : Fin 2) (k : ℕ), FreeBosons.aMode (κ := α + 1) i (k : ℤ) B =
      if k = 2 ∧ i = 1 then (2 * (α + 1)) • FreeBosons.vac else 0 := fun i k => by
    rw [← FreeBosons.prod_J]; exact J_prod_TJ1 α i k
  have hA_prod : ∀ (v : FreeBosons 𝕜 2 (α + 1)),
      VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) A v =
        finiteSum fun j =>
          FreeBosons.aMode 0 (-1 - (j : ℤ))
            (FreeBosons.aMode 1 ((n + j : ℕ) : ℤ) v) +
          FreeBosons.aMode 1 ((n : ℤ) - 1 - (j : ℤ))
            (FreeBosons.aMode 0 (j : ℤ) v) := by
    intro v
    rw [VertexSuperAlgebra.borcherds_normal_order (𝕜 := 𝕜) v (n : ℤ)
      (VertexAlgebra.proj_even_eq _) (VertexAlgebra.proj_even_eq _)]
    refine finiteSum_congr fun j => ?_
    rw [Parity.koszulSign_even_left, one_smul,
      FreeBosons.prod_J, FreeBosons.prod_J,
      FreeBosons.prod_J, FreeBosons.prod_J,
      show (n : ℤ) + (j : ℤ) = ((n + j : ℕ) : ℤ) by push_cast; rfl]
  have hAA : VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) A A =
      if n = 0 then
        (α + 1) • ⟨MvPolynomial.X ((0 : Fin 2), 1) * MvPolynomial.X ((0 : Fin 2), 0) +
          MvPolynomial.X ((1 : Fin 2), 1) * MvPolynomial.X ((1 : Fin 2), 0)⟩
      else if n = 1 then
        (α + 1) • ⟨MvPolynomial.X ((0 : Fin 2), 0) * MvPolynomial.X ((0 : Fin 2), 0) +
          MvPolynomial.X ((1 : Fin 2), 0) * MvPolynomial.X ((1 : Fin 2), 0)⟩
      else if n = 3 then ((α + 1) * (α + 1)) • FreeBosons.vac
      else 0 := by
    rw [hA_prod A]
    have htr : ∀ j : ℕ, 2 ≤ j →
        FreeBosons.aMode 0 (-1 - (j : ℤ)) (FreeBosons.aMode 1 ((n + j : ℕ) : ℤ) A) +
          FreeBosons.aMode 1 ((n : ℤ) - 1 - (j : ℤ)) (FreeBosons.aMode 0 (j : ℤ) A) = 0 := by
      intro j hj
      rw [hJA, hJA, ite_eq_right (by omega), ite_eq_right (by omega), map_zero, map_zero, add_zero]
    rw [finiteSum_eq_sum_range (N := 2) htr]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      hJA, show (0 : ℕ) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      map_zero, add_zero]
    rcases n with _ | _ | _ | _ | n'
    · apply FreeBosons.ext
      simp only [show (0 : ℕ) + 1 = 1 by rfl, show (0 : ℕ) ≠ 1 by decide,
        ↓reduceIte, map_zero, map_smul, zero_add, FreeBosons.add_val,
        FreeBosons.smul_val, Nat.cast_zero,
        show (0 : ℤ) - 1 - ((1 : ℕ) : ℤ) = -1 - ((1 : ℕ) : ℤ) by omega,
        FreeBosons.aMode_neg_val, FreeBosons.J_val, smul_add]
    · apply FreeBosons.ext
      simp only [show (1 : ℕ) + 0 = 1 by rfl, show (1 : ℕ) + 1 = 2 by rfl, show (2 : ℕ) ≠ 1 by decide,
        show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, map_zero, map_smul, zero_add,
        FreeBosons.add_val, FreeBosons.smul_val, Nat.cast_one,
        show (1 : ℤ) - 1 - 1 = -1 - ((0 : ℕ) : ℤ) by omega,
        FreeBosons.aMode_neg_val, FreeBosons.J_val, smul_add]
    · simp only [show (2 : ℕ) + 0 = 2 by rfl, show (2 : ℕ) + 1 = 3 by rfl, show (2 : ℕ) ≠ 1 by decide,
        show (3 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 3 by decide,
        ↓reduceIte, map_zero, zero_add, Nat.cast_ofNat, Nat.cast_one,
        show (2 : ℤ) - 1 - 1 = 0 by omega, FreeBosons.aMode_zero, LinearMap.zero_apply]
    · apply FreeBosons.ext
      simp only [show (3 : ℕ) + 0 = 3 by rfl, show (3 : ℕ) + 1 = 4 by rfl, show (3 : ℕ) ≠ 1 by decide,
        show (4 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 0 by decide, ↓reduceIte, map_zero, zero_add,
        map_smul, Nat.cast_ofNat, Nat.cast_one, show (3 : ℤ) - 1 - 1 = ((0 : ℕ) : ℤ) + 1 by omega,
        FreeBosons.aMode_pos_val, FreeBosons.J_val, MvPolynomial.pderiv_X,
        Pi.single_apply, FreeBosons.smul_val, FreeBosons.vac_val,
        one_mul, smul_smul]
    · apply FreeBosons.ext
      simp only [show n' + 4 + 0 ≠ 1 by omega, show n' + 4 + 1 ≠ 1 by omega,
        show n' + 4 ≠ 0 by omega, show n' + 4 ≠ 3 by omega,
        ↓reduceIte, map_zero, zero_add, map_smul, FreeBosons.smul_val]
      rw [show ((n' + 4 : ℕ) : ℤ) - 1 - (1 : ℕ) = ((n' + 1 : ℕ) : ℤ) + 1 by omega,
        FreeBosons.aMode_pos_val, FreeBosons.J_val,
        MvPolynomial.pderiv_X_of_ne (fun h => by have := (Prod.mk.inj h).2; omega),
        smul_zero, smul_zero, FreeBosons.zero_val]
  have hAB : VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) A B =
      if n = 0 then (2 * (α + 1)) • ⟨MvPolynomial.X ((0 : Fin 2), 2)⟩
      else if n = 1 then (2 * (α + 1)) • ⟨MvPolynomial.X ((0 : Fin 2), 1)⟩
      else if n = 2 then (2 * (α + 1)) • ⟨MvPolynomial.X ((0 : Fin 2), 0)⟩
      else 0 := by
    rw [hA_prod B]
    have htr : ∀ j : ℕ, 3 ≤ j →
        FreeBosons.aMode 0 (-1 - (j : ℤ)) (FreeBosons.aMode 1 ((n + j : ℕ) : ℤ) B) +
          FreeBosons.aMode 1 ((n : ℤ) - 1 - (j : ℤ)) (FreeBosons.aMode 0 (j : ℤ) B) = 0 := by
      intro j hj
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      rw [hJB, hJB, ite_eq_right (fun h => by omega), ite_eq_right (fun h => h01 h.2),
        map_zero, map_zero, add_zero]
    rw [finiteSum_eq_sum_range (N := 3) htr]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      hJB, show (0 : Fin 2) ≠ 1 by decide, and_false, and_true, ↓reduceIte,
      map_zero, add_zero]
    rcases n with _ | _ | _ | n'
    · apply FreeBosons.ext
      simp only [show (0 : ℕ) + 1 = 1 by rfl, show (0 : ℕ) + 2 = 2 by rfl,
        show (0 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, map_zero, zero_add,
        map_smul, FreeBosons.smul_val, FreeBosons.aMode_neg_val,
        FreeBosons.vac_val, mul_one]
    · apply FreeBosons.ext
      simp only [show (1 : ℕ) + 0 = 1 by rfl, show (1 : ℕ) + 1 = 2 by rfl, show (1 : ℕ) + 2 = 3 by rfl,
        show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, show (3 : ℕ) ≠ 2 by decide,
        ↓reduceIte, map_zero, zero_add, add_zero, map_smul, FreeBosons.smul_val,
        FreeBosons.aMode_neg_val, FreeBosons.vac_val, mul_one]
    · apply FreeBosons.ext
      simp only [show (2 : ℕ) + 0 = 2 by rfl, show (2 : ℕ) + 1 = 3 by rfl, show (2 : ℕ) + 2 = 4 by rfl,
        show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
        show (4 : ℕ) ≠ 2 by decide, ↓reduceIte, map_zero, add_zero, map_smul,
        FreeBosons.smul_val, FreeBosons.aMode_neg_val,
        FreeBosons.vac_val, mul_one]
    · simp only [show n' + 3 + 0 ≠ 2 by omega, show n' + 3 + 1 ≠ 2 by omega,
        show n' + 3 + 2 ≠ 2 by omega, show n' + 3 ≠ 0 by omega, show n' + 3 ≠ 1 by omega,
        ↓reduceIte, map_zero, add_zero]
  have hBA : VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) B A =
      if n = 2 then (-2 * (α + 1)) • ⟨MvPolynomial.X ((0 : Fin 2), 0)⟩ else 0 := by
    change VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ)
      (VertexSuperAlgebra.T (𝕜 := 𝕜) (FreeBosons.J 1)) A = _
    rw [VertexSuperAlgebra.prod_T_left]
    cases n with
    | zero => simp
    | succ n' =>
      rw [show ((n' + 1 : ℕ) : ℤ) - 1 = (n' : ℤ) by omega, J_prod_J0J1]
      by_cases h : n' = 1
      · subst h
        apply FreeBosons.ext
        simp only [show (1 : ℕ) + 1 = 2 by rfl, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
          FreeBosons.smul_val, FreeBosons.J_val, smul_smul]
        congr 1; push_cast; ring
      · have hne : n' + 1 ≠ 2 := by omega
        simp [h, hne]
  have hBB : VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) B B =
      if n = 3 then (-6 * (α + 1)) • FreeBosons.vac else 0 := by
    change VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ)
      (VertexSuperAlgebra.T (𝕜 := 𝕜) (FreeBosons.J 1)) B = _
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
  -- The state `Q = U₁₍₋₁₎U₁ - 2U₂ - 2α T U₁` as a polynomial in the creation modes.
  have hW1W1 : (VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1) (W2_1 α) (W2_1 α)).val =
      (MvPolynomial.X ((0 : Fin 2), 0) + MvPolynomial.X ((1 : Fin 2), 0)) *
        (MvPolynomial.X ((0 : Fin 2), 0) + MvPolynomial.X ((1 : Fin 2), 0)) := by
    simp only [W2_1, FreeBosons.miuraU_two_one, map_add, LinearMap.add_apply,
      FreeBosons.prod_J, FreeBosons.add_val]
    rw [show (-1 : ℤ) = -1 - ((0 : ℕ) : ℤ) by omega]
    simp only [FreeBosons.aMode_neg_val, FreeBosons.J_val]
    ring
  have hTW1 : (FreeBosons.T (W2_1 α)).val =
      MvPolynomial.X ((0 : Fin 2), 1) + MvPolynomial.X ((1 : Fin 2), 1) := by
    rw [FreeBosons.T_val, W2_1_val, map_add, FreeBosons.T_poly_X,
      FreeBosons.T_poly_X]
    simp
  have hQ_val : (VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1) (W2_1 α) (W2_1 α) -
      (2 : 𝕜) • W2_2 α - (2 * α) • FreeBosons.T (W2_1 α)).val =
      MvPolynomial.X ((0 : Fin 2), 0) * MvPolynomial.X ((0 : Fin 2), 0) +
        MvPolynomial.X ((1 : Fin 2), 0) * MvPolynomial.X ((1 : Fin 2), 0) -
        (2 * α) • MvPolynomial.X ((0 : Fin 2), 1) := by
    rw [FreeBosons.sub_val, FreeBosons.sub_val, FreeBosons.smul_val,
      FreeBosons.smul_val, hW1W1, W2_2_val, hTW1]
    simp only [Algebra.smul_def, map_mul, map_ofNat]
    ring
  have hTQ_val : (FreeBosons.T (VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1) (W2_1 α) (W2_1 α) -
      (2 : 𝕜) • W2_2 α - (2 * α) • FreeBosons.T (W2_1 α))).val =
      (2 : 𝕜) • (MvPolynomial.X ((0 : Fin 2), 1) * MvPolynomial.X ((0 : Fin 2), 0) +
        MvPolynomial.X ((1 : Fin 2), 1) * MvPolynomial.X ((1 : Fin 2), 0) -
        (2 * α) • MvPolynomial.X ((0 : Fin 2), 2)) := by
    rw [FreeBosons.T_val, hQ_val, map_sub, map_add, map_smul,
      FreeBosons.T_poly_mul, FreeBosons.T_poly_mul,
      FreeBosons.T_poly_X, FreeBosons.T_poly_X, FreeBosons.T_poly_X]
    simp only [Nat.zero_add, Nat.cast_one, show ((1 + 1 : ℕ) : 𝕜) = 2 by norm_num,
      Algebra.smul_def, map_one, map_mul, map_ofNat]
    ring
  apply FreeBosons.ext
  rcases n with _ | _ | _ | _ | n'
  · -- n = 0
    simp only [↓reduceIte, show (0 : ℕ) ≠ 2 by decide,
      show (0 : ℕ) ≠ 3 by decide, smul_zero, sub_zero, FreeBosons.sub_val,
      FreeBosons.smul_val, hTQ_val, smul_smul]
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
      show (1 : ℕ) ≠ 3 by decide, smul_zero, sub_zero, FreeBosons.sub_val,
      FreeBosons.smul_val, hQ_val]
    simp only [Algebra.smul_def, map_add, map_mul, map_one, map_ofNat]; ring
  · -- n = 2
    simp only [↓reduceIte, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
      show (2 : ℕ) ≠ 3 by decide, smul_zero, sub_zero, zero_sub,
      FreeBosons.sub_val, FreeBosons.neg_val, FreeBosons.smul_val,
      FreeBosons.zero_val]
    simp only [Algebra.smul_def, map_add, map_mul, map_neg, map_one, map_ofNat]; ring
  · -- n = 3
    simp only [↓reduceIte, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 2 by decide, smul_zero, sub_zero, zero_sub,
      FreeBosons.sub_val, FreeBosons.neg_val, FreeBosons.smul_val,
      FreeBosons.vac_val]
    simp only [Algebra.smul_def, map_add, map_sub, map_mul, map_neg, map_one, map_ofNat, map_pow]
    ring
  · -- n ≥ 4
    simp [show n' + 4 ≠ 2 by omega, show n' + 4 ≠ 3 by omega]

/-- The two Miura fields of two bosons: `U₁` for the index `0`, and `U₂` for the index `1`. -/
def W2Gen (α : 𝕜) : Fin 2 → FreeBosons 𝕜 2 (α + 1)
  | ⟨0, _⟩ => W2_1 α
  | ⟨1, _⟩ => W2_2 α

/-- The ordered product `a₁₍₋₁₎(a₂₍₋₁₎(⋯ |0⟩))` for a list of letters `(s, r)`, `s = 0, 1`, `r ≥ 0`, called a word. The
factor `aⱼ` for the `j`-th letter `(s, r)` is the derivative `Tʳ U_{s+1}` of a Miura field of two bosons. The order
of the letters is arbitrary, unlike in the Miura monomials (`evalMiuraPBW`). -/
def foldW2 (α : 𝕜) (l : List (Fin 2 × ℕ)) : FreeBosons 𝕜 2 (α + 1) :=
  l.foldr (fun p acc =>
    VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1)
      (((FreeBosons.T (L := 2) (κ := α + 1))^[p.2]) (W2Gen α p.1)) acc)
    FreeBosons.vac

private theorem foldW2_cons (α : 𝕜) (p : Fin 2 × ℕ) (tl : List (Fin 2 × ℕ)) :
    foldW2 α (p :: tl) =
      VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1)
        (((FreeBosons.T (L := 2) (κ := α + 1))^[p.2]) (W2Gen α p.1))
        (foldW2 α tl) := rfl

/-- The total spin of a word: the sum of the spins `s + 1` of its letters `(s, r)`. Derivatives do not count. -/
def listDegW2 (l : List (Fin 2 × ℕ)) : ℕ :=
  (l.map fun p => p.1.1 + 1).sum

private theorem listDegW2_cons (p : Fin 2 × ℕ) (tl : List (Fin 2 × ℕ)) :
    listDegW2 (p :: tl) = (p.1.1 + 1) + listDegW2 tl := rfl

/-- The span of the words `foldW2 α l` of total spin at most `d` in the derivatives of `U₁` and `U₂`, with the letters
in any order. -/
def UnordW2Le (α : 𝕜) (d : ℕ) : Submodule 𝕜 (FreeBosons 𝕜 2 (α + 1)) :=
  Submodule.span 𝕜 { v | ∃ l : List (Fin 2 × ℕ), listDegW2 l ≤ d ∧ v = foldW2 α l }

/-- The span of all words `foldW2 α l` in the derivatives of `U₁` and `U₂`, with the letters in any order. -/
def UnordW2 (α : 𝕜) : Submodule 𝕜 (FreeBosons 𝕜 2 (α + 1)) :=
  Submodule.span 𝕜 { v | ∃ l : List (Fin 2 × ℕ), v = foldW2 α l }

private theorem UnordW2Le_mono (α : 𝕜) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    UnordW2Le α d₁ ≤ UnordW2Le α d₂ :=
  Submodule.span_mono fun _ ⟨l, hl, hv⟩ => ⟨l, le_trans hl h, hv⟩

private theorem UnordW2Le_le_UnordW2 (α : 𝕜) (d : ℕ) : UnordW2Le α d ≤ UnordW2 α :=
  Submodule.span_mono fun _ ⟨l, _, hv⟩ => ⟨l, hv⟩

private theorem vac_mem_UnordW2Le (α : 𝕜) (d : ℕ) :
    FreeBosons.vac (𝕜 := 𝕜) (L := 2) (κ := α + 1) ∈ UnordW2Le α d :=
  Submodule.subset_span ⟨[], Nat.zero_le d, rfl⟩

private theorem T_mem_UnordW2Le (α : 𝕜) (d : ℕ) {v : FreeBosons 𝕜 2 (α + 1)}
    (hv : v ∈ UnordW2Le α d) : FreeBosons.T v ∈ UnordW2Le α d := by
  induction hv using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  | mem x hx =>
    rcases hx with ⟨l, hl, rfl⟩
    induction l generalizing d with
    | nil =>
      change FreeBosons.T FreeBosons.vac ∈ _
      rw [FreeBosons.T_vac]; exact Submodule.zero_mem _
    | cons hd tl ihtl =>
      rw [foldW2_cons, ← FreeBosons.T_eq, VertexSuperAlgebra.T_prod, FreeBosons.T_eq]
      rw [listDegW2_cons] at hl
      refine Submodule.add_mem _ ?_ ?_
      · rw [← Function.iterate_succ_apply' (FreeBosons.T (L := 2) (κ := α + 1)) hd.2]
        exact Submodule.subset_span ⟨(hd.1, hd.2 + 1) :: tl, by rw [listDegW2_cons]; exact hl, rfl⟩
      · have hTtl := ihtl (listDegW2 tl) (le_refl _)
        have hstep : ∀ w ∈ UnordW2Le α (listDegW2 tl),
            VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1)
              (((FreeBosons.T (L := 2) (κ := α + 1))^[hd.2]) (W2Gen α hd.1)) w ∈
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

private theorem iter_T_mem_UnordW2Le (α : 𝕜) (d r : ℕ) {v : FreeBosons 𝕜 2 (α + 1)}
    (hv : v ∈ UnordW2Le α d) : ((FreeBosons.T (L := 2) (κ := α + 1))^[r]) v ∈ UnordW2Le α d := by
  induction r with
  | zero => exact hv
  | succ r ih => rw [Function.iterate_succ_apply']; exact T_mem_UnordW2Le α d ih

private theorem prepend_mem_UnordW2Le (α : 𝕜) (a : Fin 2) (r d : ℕ)
    {v : FreeBosons 𝕜 2 (α + 1)} (hv : v ∈ UnordW2Le α d) :
    VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1)
      (((FreeBosons.T (L := 2) (κ := α + 1))^[r]) (W2Gen α a)) v ∈
      UnordW2Le α (d + (a.1 + 1)) := by
  induction hv using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  | mem x hx =>
    rcases hx with ⟨l, hl, rfl⟩
    refine Submodule.subset_span ⟨(a, r) :: l, ?_, rfl⟩
    rw [listDegW2_cons]; dsimp only; omega

/-- Let `S` be a submodule of a vertex superalgebra with `T(S) ⊆ S`, and let `n ≥ 0`. If `a₍ₘ₎b` lies in `S` for all
`0 ≤ m ≤ n`, then `a₍ₙ₎(Tˢb)` lies in `S` for all `s ≥ 0`. -/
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

/-- The modes of `U₁` on the words: if `v` is a combination of words of total spin at most `d`, then `U₁₍ₙ₎v` is a
combination of words of total spin at most `d` if `n ≥ 0`, and at most `d + 1` if `n < 0`. -/
private theorem W2_1_prod_mem_UnordW2Le (α : 𝕜) (n : ℤ) (d : ℕ)
    {v : FreeBosons 𝕜 2 (α + 1)} (hv : v ∈ UnordW2Le α d) :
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
          (VertexAlgebra.proj_even_eq (((FreeBosons.T (L := 2) (κ := α + 1))^[hd.2]) (W2Gen α hd.1)))
        rw [Parity.koszulSign_even_left, one_smul] at hcomm
        rw [eq_add_of_sub_eq hcomm]
        rw [listDegW2_cons] at hl
        have htl_deg : listDegW2 tl + (hd.1.1 + 1) ≤ d := by omega
        refine Submodule.add_mem _ ?_ ?_
        · have htr : ∀ j : ℕ, m + 1 ≤ j →
              genChoose ((m : ℤ) : 𝕜) j •
                VertexSuperAlgebra.prod (𝕜 := 𝕜) ((m : ℤ) + (-1) - j)
                  (VertexSuperAlgebra.prod (𝕜 := 𝕜) (j : ℤ) (W2_1 α)
                    (((FreeBosons.T (L := 2) (κ := α + 1))^[hd.2]) (W2Gen α hd.1)))
                  (foldW2 α tl) = 0 := by
            intro j hj
            rw [Int.cast_natCast, genChoose_natCast, Nat.choose_eq_zero_of_lt (by omega),
              Nat.cast_zero, zero_smul]
          rw [finiteSum_eq_sum_range (N := m + 1) htr]
          refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
          let Good : Submodule 𝕜 (FreeBosons 𝕜 2 (α + 1)) :=
            { carrier := { u | ∀ k : ℤ, VertexSuperAlgebra.prod (𝕜 := 𝕜) k u (foldW2 α tl) ∈ UnordW2Le α d }
              add_mem' := fun hx hy k => by
                rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ (hx k) (hy k)
              zero_mem' := fun k => by rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
              smul_mem' := fun c _ hx k => by
                rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c (hx k) }
          have hGood_T : ∀ {u}, u ∈ Good → VertexSuperAlgebra.T (𝕜 := 𝕜) u ∈ Good := fun {u} hu k => by
            rw [VertexSuperAlgebra.prod_T_left]; exact Submodule.smul_mem _ _ (hu (k - 1))
          have hGood_vac : FreeBosons.vac (𝕜 := 𝕜) (L := 2) (κ := α + 1) ∈ Good := fun k => by
            rw [← FreeBosons.vac_eq]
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

/-- The modes of `U₁₍₋₁₎U₁` on the words: if `v` is a combination of words of total spin at most `d`, then
`(U₁₍₋₁₎U₁)₍ₙ₎v` is a combination of words of total spin at most `d + 2`, for every integer `n`. -/
private theorem W2_1_sq_prod_mem_UnordW2Le (α : 𝕜) (n : ℤ) (d : ℕ)
    {v : FreeBosons 𝕜 2 (α + 1)} (hv : v ∈ UnordW2Le α d) :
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

/-- The modes of `U₂` on the words: if `v` is a combination of words of total spin at most `d`, then `U₂₍ₙ₎v` is a
combination of words of total spin at most `d` if `n ≥ 0`, and at most `d + 2` if `n < 0`. -/
private theorem W2_2_prod_mem_UnordW2Le (α : 𝕜) (n : ℤ) (d : ℕ)
    {v : FreeBosons 𝕜 2 (α + 1)} (hv : v ∈ UnordW2Le α d) :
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
          (VertexAlgebra.proj_even_eq (((FreeBosons.T (L := 2) (κ := α + 1))^[hd.2]) (W2Gen α hd.1)))
        rw [Parity.koszulSign_even_left, one_smul] at hcomm
        rw [eq_add_of_sub_eq hcomm]
        rw [listDegW2_cons] at hl
        have htl_deg : listDegW2 tl + (hd.1.1 + 1) ≤ d := by omega
        refine Submodule.add_mem _ ?_ ?_
        · have htr : ∀ j : ℕ, m + 1 ≤ j →
              genChoose ((m : ℤ) : 𝕜) j •
                VertexSuperAlgebra.prod (𝕜 := 𝕜) ((m : ℤ) + (-1) - j)
                  (VertexSuperAlgebra.prod (𝕜 := 𝕜) (j : ℤ) (W2_2 α)
                    (((FreeBosons.T (L := 2) (κ := α + 1))^[hd.2]) (W2Gen α hd.1)))
                  (foldW2 α tl) = 0 := by
            intro j hj
            rw [Int.cast_natCast, genChoose_natCast, Nat.choose_eq_zero_of_lt (by omega),
              Nat.cast_zero, zero_smul]
          rw [finiteSum_eq_sum_range (N := m + 1) htr]
          refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
          let Good : Submodule 𝕜 (FreeBosons 𝕜 2 (α + 1)) :=
            { carrier := { u | ∀ k : ℤ, VertexSuperAlgebra.prod (𝕜 := 𝕜) k u (foldW2 α tl) ∈ UnordW2Le α d }
              add_mem' := fun hx hy k => by
                rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ (hx k) (hy k)
              zero_mem' := fun k => by rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
              smul_mem' := fun c _ hx k => by
                rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c (hx k) }
          have hGood_T : ∀ {u}, u ∈ Good → VertexSuperAlgebra.T (𝕜 := 𝕜) u ∈ Good := fun {u} hu k => by
            rw [VertexSuperAlgebra.prod_T_left]; exact Submodule.smul_mem _ _ (hu (k - 1))
          have hGood_vac : FreeBosons.vac (𝕜 := 𝕜) (L := 2) (κ := α + 1) ∈ Good := fun k => by
            rw [← FreeBosons.vac_eq]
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
                  (2 : 𝕜) • W2_2 α - (2 * α) • FreeBosons.T (W2_1 α) ∈ Good :=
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

/-- The exchange of the first two letters of a word changes it by a combination of words of smaller total spin: if `d`
is the total spin of the word, the difference is a combination of words of total spin at most `d - 1`. -/
private theorem foldW2_swap_head (α : 𝕜) (x y : Fin 2 × ℕ) (tl : List (Fin 2 × ℕ)) :
    foldW2 α (x :: y :: tl) - foldW2 α (y :: x :: tl) ∈
      UnordW2Le α (listDegW2 tl + x.1.1 + y.1.1 + 1) := by
  rw [foldW2_cons, foldW2_cons, foldW2_cons, foldW2_cons]
  have hcomm := VertexSuperAlgebra.borcherds_comm (𝕜 := 𝕜) (foldW2 α tl) (-1) (-1)
    (VertexAlgebra.proj_even_eq (((FreeBosons.T (L := 2) (κ := α + 1))^[x.2]) (W2Gen α x.1)))
    (VertexAlgebra.proj_even_eq (((FreeBosons.T (L := 2) (κ := α + 1))^[y.2]) (W2Gen α y.1)))
  rw [Parity.koszulSign_even_left, one_smul] at hcomm
  rw [hcomm]
  have htr : ∃ M : ℕ, ∀ j : ℕ, M ≤ j →
      genChoose ((-1 : ℤ) : 𝕜) j •
        VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1 + -1 - j)
          (VertexSuperAlgebra.prod (𝕜 := 𝕜) (j : ℤ)
            (((FreeBosons.T (L := 2) (κ := α + 1))^[x.2]) (W2Gen α x.1))
            (((FreeBosons.T (L := 2) (κ := α + 1))^[y.2]) (W2Gen α y.1)))
          (foldW2 α tl) = 0 := by
    obtain ⟨N, hN⟩ := VertexSuperAlgebra.truncation (𝕜 := 𝕜)
      (((FreeBosons.T (L := 2) (κ := α + 1))^[x.2]) (W2Gen α x.1))
      (((FreeBosons.T (L := 2) (κ := α + 1))^[y.2]) (W2Gen α y.1))
    exact ⟨N, fun j hj => by rw [hN (j : ℤ) (by omega), map_zero, LinearMap.zero_apply, smul_zero]⟩
  obtain ⟨M, hM⟩ := htr
  rw [finiteSum_eq_sum_range hM]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  rw [← FreeBosons.T_eq, VertexSuperAlgebra.prod_iter_T_left]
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
    let Good : Submodule 𝕜 (FreeBosons 𝕜 2 (α + 1)) :=
      { carrier := { u | ∀ k : ℤ, VertexSuperAlgebra.prod (𝕜 := 𝕜) k u (foldW2 α tl) ∈ UnordW2Le α D }
        add_mem' := fun hx hy k => by
          rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ (hx k) (hy k)
        zero_mem' := fun k => by rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
        smul_mem' := fun c _ hx k => by
          rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c (hx k) }
    have hGood_T : ∀ {u}, u ∈ Good → VertexSuperAlgebra.T (𝕜 := 𝕜) u ∈ Good := fun {u} hu k => by
      rw [VertexSuperAlgebra.prod_T_left]; exact Submodule.smul_mem _ _ (hu (k - 1))
    have hGood_vac : FreeBosons.vac (𝕜 := 𝕜) (L := 2) (κ := α + 1) ∈ Good := fun k => by
      rw [← FreeBosons.vac_eq]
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
            (2 : 𝕜) • W2_2 α - (2 * α) • FreeBosons.T (W2_1 α) ∈ Good :=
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

/-- A permutation of the letters of a word changes it by a combination of words of smaller total spin: if `d` is the
total spin of the word, the difference is a combination of words of total spin at most `d - 1`. For the empty word
it is zero. -/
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

/-- The monomial that contains every letter `(s, r)` as often as the given word. It is the word up to the order of its
letters. -/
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
  have hgen_eq : ∀ (p : Fin 2 × ℕ), W2Gen α p.1 = FreeBosons.miuraU α 2 (p.1.1 + 1) := by
    rintro ⟨⟨a, ha⟩, r⟩
    match a with
    | 0 => rfl
    | 1 => rfl
  have hfold_map : ∀ (xs : List (Fin 2 × ℕ)),
      xs.foldr (fun p acc => VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1)
        (((FreeBosons.T (L := 2) (κ := α + 1))^[p.2]) (W2Gen α p.1)) acc)
        FreeBosons.vac =
      (xs.map fun p => (p.1.1, p.2)).foldr (fun p acc => VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1)
        (((FreeBosons.T (L := 2) (κ := α + 1))^[p.2])
          (FreeBosons.miuraU α 2 (p.1 + 1))) acc)
        FreeBosons.vac := by
    intro xs
    induction xs with
    | nil => rfl
    | cons hd tl ih =>
      rw [List.map_cons, List.foldr_cons, List.foldr_cons, ih, hgen_eq]
  rw [hfold_map liftList, hmap_lift]

/-- **The order of the letters.** The words in the derivatives of the Miura fields `U₁` and `U₂` of two bosons, with the
letters in any order, have the same span as the Miura monomials, in which the order is fixed. This holds for every
element `α` of a commutative `ℚ`-algebra. -/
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
      have hgen_eq : ∀ (p : Fin 2 × ℕ), W2Gen α p.1 = FreeBosons.miuraU α 2 (p.1.1 + 1) := by
        rintro ⟨⟨a, ha⟩, r⟩; match a with | 0 => rfl | 1 => rfl
      have hfold_map : ∀ (xs : List (Fin 2 × ℕ)),
          xs.foldr (fun p acc => VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1)
            (((FreeBosons.T (L := 2) (κ := α + 1))^[p.2]) (W2Gen α p.1)) acc)
            FreeBosons.vac =
          (xs.map fun p => (p.1.1, p.2)).foldr (fun p acc => VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1)
            (((FreeBosons.T (L := 2) (κ := α + 1))^[p.2])
              (FreeBosons.miuraU α 2 (p.1 + 1))) acc)
            FreeBosons.vac := by
        intro xs; induction xs with
        | nil => rfl
        | cons hd tl ih => rw [List.map_cons, List.foldr_cons, List.foldr_cons, ih, hgen_eq]
      rw [hfold_map liftList, hmap]
    exact Submodule.subset_span ⟨liftList, hfold.symm⟩

/-- The span `W_2` of the Miura monomials of two bosons (`PBWSpan α 2`) is a vertex subalgebra of the algebra of two
free bosons of level `α + 1`, for every element `α` of a commutative `ℚ`-algebra. -/
def w2Subalgebra (α : 𝕜) : VertexSubalgebra 𝕜 (FreeBosons 𝕜 2 (α + 1)) where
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
    have hgen_prod : ∀ (a : Fin 2) (r : ℕ) (k : ℤ) (v : FreeBosons 𝕜 2 (α + 1)),
        v ∈ UnordW2 α →
        VertexSuperAlgebra.prod (𝕜 := 𝕜) k
          (((FreeBosons.T (L := 2) (κ := α + 1))^[r]) (W2Gen α a)) v ∈ UnordW2 α := by
      intro a r k v hv
      rw [← FreeBosons.T_eq, VertexSuperAlgebra.prod_iter_T_left]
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
          (((FreeBosons.T (L := 2) (κ := α + 1))^[hd.2]) (W2Gen α hd.1)) b
        have htr : ∀ j : ℕ, max (Int.toNat (max ((N₁ : ℤ) - n) 0)) N₂ ≤ j →
            VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1 - j)
                (((FreeBosons.T (L := 2) (κ := α + 1))^[hd.2]) (W2Gen α hd.1))
                (VertexSuperAlgebra.prod (𝕜 := 𝕜) (n + j) (foldW2 α tl) b) +
              Parity.koszulSign 𝕜 Parity.even Parity.even •
                VertexSuperAlgebra.prod (𝕜 := 𝕜) (n - 1 - j) (foldW2 α tl)
                  (VertexSuperAlgebra.prod (𝕜 := 𝕜) j
                    (((FreeBosons.T (L := 2) (κ := α + 1))^[hd.2]) (W2Gen α hd.1)) b) = 0 := by
          intro j hj
          rw [hN₁ (n + j) (by omega), map_zero, hN₂ j (by omega), map_zero, smul_zero, add_zero]
        rw [finiteSum_eq_sum_range htr]
        refine Submodule.sum_mem _ fun j _ => Submodule.add_mem _ ?_ ?_
        · exact hgen_prod hd.1 hd.2 (-1 - j) _ (ihtl (n + j) b hb)
        · rw [Parity.koszulSign_even_left, one_smul]
          exact ihtl (n - 1 - j) _ (hgen_prod hd.1 hd.2 j b hb)

end L2Closure

end W1Infinity.Fock
