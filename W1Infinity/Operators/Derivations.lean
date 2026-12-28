module

public import W1Infinity.Operators.Iteration
public import W1Infinity.Operators.MultiIndex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Commuting derivations and the multivariate Leibniz rule
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Algebra

/-- A family of `n` pairwise commuting `𝕜`-derivations on an arbitrary associative
(possibly non-commutative) `𝕜`-algebra `R`. -/
structure CommDerivFamily (𝕜 : Type*) (n : ℕ) (R : Type*)
    [CommRing 𝕜] [Ring R] [Algebra 𝕜 R] where
  deriv : Fin n → AlgDeriv 𝕜 R
  comm : ∀ (r s : Fin n) (a : R), deriv r (deriv s a) = deriv s (deriv r a)

namespace CommDerivFamily

section Basic

variable {𝕜 : Type*} [CommRing 𝕜] {n : ℕ} {R : Type*} [Ring R] [Algebra 𝕜 R]

theorem end_commute (D : CommDerivFamily 𝕜 n R) (r s : Fin n) :
    Commute (D.deriv r).toLinearMap (D.deriv s).toLinearMap := by
  rw [Commute, SemiconjBy]
  ext a
  exact D.comm r s a

/-- Iterated multi-index derivation `D^\gamma = \prod_r (D_r)^{\gamma(r)} : R →ₗ[𝕜] R`. -/
def iterMulti (D : CommDerivFamily 𝕜 n R) (γ : Fin n → ℕ) : R →ₗ[𝕜] R :=
  finProd (fun r : Fin n => (D.deriv r).toLinearMap ^ (γ r))

@[simp]
theorem iterMulti_zero (D : CommDerivFamily 𝕜 n R) (a : R) :
    D.iterMulti 0 a = a := by
  unfold iterMulti
  have h : finProd (fun r : Fin n => (D.deriv r).toLinearMap ^ ((0 : Fin n → ℕ) r)) = 1 := by
    simpa using finProd_one (n := n) (S := Module.End 𝕜 R)
  rw [h]
  rfl

theorem iterMulti_add_end (D : CommDerivFamily 𝕜 n R) (γ δ : Fin n → ℕ) :
    D.iterMulti (γ + δ) = D.iterMulti γ * D.iterMulti δ := by
  unfold iterMulti
  have h1 : finProd (fun r : Fin n => (D.deriv r).toLinearMap ^ ((γ + δ) r)) =
      finProd (fun r : Fin n => (D.deriv r).toLinearMap ^ (γ r) * (D.deriv r).toLinearMap ^ (δ r)) :=
    finProd_congr fun r => by simp [pow_add]
  rw [h1]
  exact finProd_mul_of_commute _ _ fun r s => (D.end_commute r s).pow_pow (γ r) (δ s)

theorem iterMulti_add (D : CommDerivFamily 𝕜 n R) (γ δ : Fin n → ℕ) (a : R) :
    D.iterMulti (γ + δ) a = D.iterMulti γ (D.iterMulti δ a) := by
  rw [iterMulti_add_end]
  rfl

theorem iterMulti_single (D : CommDerivFamily 𝕜 n R) (r : Fin n) (k : ℕ) (a : R) :
    D.iterMulti (Pi.single r k) a = (D.deriv r).iter k a := by
  unfold iterMulti
  have h1 : finProd (fun i : Fin n => (D.deriv i).toLinearMap ^ (Pi.single r k i)) =
      finProd (fun i : Fin n => if i = r then (D.deriv r).toLinearMap ^ k else 1) :=
    finProd_congr fun i => by
      by_cases hi : i = r
      · subst hi; simp
      · simp [hi]
  rw [h1, finProd_ite_eq]
  rfl

@[simp]
theorem iterMulti_single_one (D : CommDerivFamily 𝕜 n R) (r : Fin n) (a : R) :
    D.iterMulti (Pi.single r 1) a = D.deriv r a := by
  rw [iterMulti_single, AlgDeriv.iter_one]

theorem iterMulti_one_ring (D : CommDerivFamily 𝕜 n R) (γ : Fin n → ℕ) :
    D.iterMulti γ (1 : R) = if γ = 0 then 1 else 0 := by
  by_cases hγ : γ = 0
  · subst hγ; simp
  · simp only [hγ, ↓reduceIte]
    have hex : ∃ r : Fin n, γ r ≠ 0 := by
      by_contra hall; push Not at hall; exact hγ (funext hall)
    obtain ⟨r, hr⟩ := hex
    have hsplit : γ = (γ - Pi.single r 1) + Pi.single r 1 := by
      funext s
      by_cases hs : s = r
      · subst hs; simp; omega
      · simp [Pi.single_eq_of_ne hs]
    rw [hsplit, iterMulti_add, iterMulti_single_one, (D.deriv r).map_one, map_zero]

theorem iterMulti_algebraMap (D : CommDerivFamily 𝕜 n R) (γ : Fin n → ℕ) (c : 𝕜) :
    D.iterMulti γ (algebraMap 𝕜 R c) = if γ = 0 then algebraMap 𝕜 R c else 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, iterMulti_one_ring]
  split_ifs <;> simp

/-- Multivariable iterated Leibniz rule for `CommDerivFamily`:
`D^\gamma(a * b) = \sum_{\delta \le \gamma} (\prod_r C(\gamma_r, \delta_r)) \cdot D^\delta(a) D^{\gamma - \delta}(b)`.
-/
theorem iterMulti_leibniz (D : CommDerivFamily 𝕜 n R) (γ : Fin n → ℕ) (a b : R) :
    D.iterMulti γ (a * b) =
      ∑ δ ∈ multiIdxLeCoord γ,
        (∏ r : Fin n, Nat.choose (γ r) (δ r)) • (D.iterMulti δ a * D.iterMulti (γ - δ) b) := by
  -- Induct on a subset `s : Finset (Fin n)` of active coordinates.
  let restr (s : Finset (Fin n)) (α : Fin n → ℕ) : Fin n → ℕ :=
    fun r => if r ∈ s then α r else 0
  have hgen : ∀ (s : Finset (Fin n)) (x y : R),
      D.iterMulti (restr s γ) (x * y) =
        ∑ δ ∈ multiIdxLeCoord (restr s γ),
          (∏ r : Fin n, Nat.choose (restr s γ r) (δ r)) •
            (D.iterMulti δ x * D.iterMulti (restr s γ - δ) y) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro x y
      have h0 : restr ∅ γ = 0 := by funext r; simp [restr]
      rw [h0]
      have hset : multiIdxLeCoord (0 : Fin n → ℕ) = {0} := by
        ext δ; rw [mem_multiIdxLeCoord, Finset.mem_singleton]
        constructor
        · intro h; funext r; exact Nat.eq_zero_of_le_zero (h r)
        · intro h r; simp [h]
      have h0sub : (0 : Fin n → ℕ) - 0 = 0 := rfl
      rw [hset, Finset.sum_singleton, h0sub]
      simp
    | insert i t hit ih =>
      intro x y
      have hsplit : restr (insert i t) γ = Pi.single i (γ i) + restr t γ := by
        funext r
        by_cases hri : r = i
        · subst hri; simp [restr, hit]
        · simp [restr, hri]
      rw [hsplit, iterMulti_add, ih, map_sum]
      have hstep :
          ∑ δ ∈ multiIdxLeCoord (restr t γ),
              D.iterMulti (Pi.single i (γ i))
                ((∏ r : Fin n, Nat.choose (restr t γ r) (δ r)) •
                  (D.iterMulti δ x * D.iterMulti (restr t γ - δ) y)) =
            ∑ δ ∈ multiIdxLeCoord (restr t γ), ∑ j ∈ Finset.range (γ i + 1),
              (Nat.choose (γ i) j * ∏ r : Fin n, Nat.choose (restr t γ r) (δ r)) •
                (D.iterMulti (Pi.single i j + δ) x *
                  D.iterMulti (Pi.single i (γ i - j) + (restr t γ - δ)) y) := by
        refine Finset.sum_congr rfl fun δ _ => ?_
        rw [map_nsmul, iterMulti_single, AlgDeriv.iter_leibniz, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul, mul_comm (∏ r : Fin n, Nat.choose (restr t γ r) (δ r)),
          iterMulti_add, iterMulti_add, iterMulti_single, iterMulti_single]
      rw [hstep, ← Finset.sum_product']
      refine Finset.sum_bij (fun p _ => Pi.single i p.2 + p.1) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_product, mem_multiIdxLeCoord, Finset.mem_range, Nat.lt_succ_iff] at hp ⊢
        intro r
        by_cases hri : r = i
        · subst hri
          have hdi : p.1 r = 0 := Nat.eq_zero_of_le_zero (by simpa [restr, hit] using hp.1 r)
          simp only [Pi.add_apply, Pi.single_eq_same, hdi, add_zero]
          exact le_trans hp.2 (Nat.le_add_right _ _)
        · simp [Pi.single_eq_of_ne hri, hp.1 r]
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_product, mem_multiIdxLeCoord, Finset.mem_range, Nat.lt_succ_iff] at hp₁ hp₂
        have h1i : p₁.1 i = 0 := Nat.eq_zero_of_le_zero (by simpa [restr, hit] using hp₁.1 i)
        have h2i : p₂.1 i = 0 := Nat.eq_zero_of_le_zero (by simpa [restr, hit] using hp₂.1 i)
        have hj : p₁.2 = p₂.2 := by
          have := congrFun heq i
          simpa [h1i, h2i] using this
        have hδ : p₁.1 = p₂.1 := by
          funext r
          by_cases hri : r = i
          · subst hri; rw [h1i, h2i]
          · have := congrFun heq r
            simpa [Pi.single_eq_of_ne hri] using this
        exact Prod.ext hδ hj
      · intro η hη
        rw [mem_multiIdxLeCoord] at hη
        let δ : Fin n → ℕ := fun r => if r = i then 0 else η r
        refine ⟨(δ, η i), ?_, ?_⟩
        · simp only [Finset.mem_product, mem_multiIdxLeCoord, Finset.mem_range, Nat.lt_succ_iff]
          refine ⟨fun r => ?_, ?_⟩
          · by_cases hri : r = i
            · subst hri; simp [δ]
            · have := hη r
              simpa [δ, hri, Pi.single_eq_of_ne hri] using this
          · have := hη i
            simpa [restr, hit] using this
        · funext r
          by_cases hri : r = i
          · subst hri; simp [δ]
          · simp [δ, hri]
      · intro p hp
        simp only [Finset.mem_product, mem_multiIdxLeCoord, Finset.mem_range, Nat.lt_succ_iff] at hp
        have hpi : p.1 i = 0 := Nat.eq_zero_of_le_zero (by simpa [restr, hit] using hp.1 i)
        have hsub : Pi.single i (γ i - p.2) + (restr t γ - p.1) =
            Pi.single i (γ i) + restr t γ - (Pi.single i p.2 + p.1) := by
          funext r
          by_cases hri : r = i
          · subst hri; simp [restr, hit, hpi]
          · simp [Pi.single_eq_of_ne hri]
        rw [hsub]
        congr 1
        rw [← Finset.mul_prod_erase Finset.univ (fun r => Nat.choose (restr t γ r) (p.1 r))
            (Finset.mem_univ i)]
        symm
        conv_lhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [Pi.add_apply, Pi.single_eq_same, restr, hit, ↓reduceIte, hpi, add_zero,
          Nat.choose_zero_right, one_mul]
        congr 1
        refine Finset.prod_congr rfl fun r hr => ?_
        have hri : r ≠ i := Finset.ne_of_mem_erase hr
        simp [Pi.single_eq_of_ne hri]
  have huniv : restr Finset.univ γ = γ := by funext r; simp [restr]
  simpa only [huniv] using hgen Finset.univ a b

/-- Lift a single `AlgDeriv 𝕜 R` to a 1-variable `CommDerivFamily 𝕜 1 R`. -/
def ofSingle (D : AlgDeriv 𝕜 R) : CommDerivFamily 𝕜 1 R where
  deriv _ := D
  comm _ _ _ := rfl

/-- Entrywise extension of a `CommDerivFamily 𝕜 n R` to square matrices `Matrix m m R`. -/
def matrix {m : Type*} [Fintype m] [DecidableEq m] (D : CommDerivFamily 𝕜 n R) :
    CommDerivFamily 𝕜 n (Matrix m m R) where
  deriv r := (D.deriv r).matrix
  comm r s A := by
    ext i j
    simp [AlgDeriv.matrix_apply, D.comm]

end Basic

end CommDerivFamily

end W1Infinity.Algebra
