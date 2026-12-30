module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Module.LinearMap.End

import VertexAlgebraTools.Algebra.FiniteSums
import VertexAlgebraTools.Modules.ShiftByCurrent
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Exponential fields of a current and the cube of the current

Let `J` be a current of level `κ` whose modes `J_n` act on two spaces `M` and `N`, and let `φ(x) = x^p ∑ᵢ φᵢ xⁱ` be a
field with the coefficients `φᵢ : M → N`. It is an *exponential field* of charge `q` (`IsExponential`) if

`[J_n, φ(x)] = q xⁿ φ(x)`,   `κ ∂φ(x) = q :J(x)φ(x):`.

Here `:J(x)φ(x): = J₋(x)φ(x) + φ(x)J₊(x)`, where `J₋` contains the modes `J₋₁, J₋₂, …` and `J₊` the modes `J₀, J₁, …`.
The vertex operators of a free boson have these properties.

Let `S = :JJ:` and `X = :JS:`, so `X` is the cube of the current. This file computes the commutators of their modes with
`φ`:

* `sq_comm`: `[S₍ₙ₎, φ(x)] = 2q xⁿ :J(x)φ(x): + q² n xⁿ⁻¹ φ(x)`.
* `cube_comm`: `[X₍₀₎, φ(x)] = 3q :J(x)²φ(x): + 3q² (∂J₋(x) φ(x) + φ(x) ∂J₊(x))`.
* `second_deriv_eq`, the second derivative: `κ² ∂²φ(x) = q² :J(x)²φ(x): + qκ (∂J₋(x) φ(x) + φ(x) ∂J₊(x))`.

Here `:J²φ: = :J(:Jφ:):`. So the commutator with the zero mode of the cube of the current is a combination of `∂²φ` and
of `∂J₋φ + φ∂J₊`.

*Proof.* The second formula follows from the first one and from `:Sφ: = :J²φ: + 2q (∂J₋φ + φ∂J₊)` (`normal_sq`), where
`:Sφ:` is defined with the modes `S₍₋₁₎, S₍₋₂₎, …` on the left of `φ`. This is a comparison of double sums over
`ℕ × ℕ`, which are cut into the parts `j > k` and `j ≤ k`.

*Source.* Together `cube_comm` and `second_deriv_eq` give, up to normalization, formula (113) of Carey and Langmann,
*Loop groups, anyons and the Calogero-Sutherland model*, arXiv:math-ph/9805010v1. The corresponding formulas for the
zero modes of `J` and of `:JJ:` are (112) there.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.ExponentialFields

open Finset (range)

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-! ### Finite sums over `ℕ` and `ℕ × ℕ` -/

section Sums

variable {G : Type*} [AddCommGroup G]

variable [Module R G]

/-- The sum of `g(j + k)` over all `j` and `k`. -/
theorem finsum_add {g : ℕ → G} {K : ℕ} (hg : ∀ c, K ≤ c → g c = 0) :
    ∑ᶠ x : ℕ × ℕ, g (x.1 + x.2) = ∑ᶠ c : ℕ, ((c : R) + 1) • g c := by
  have h : (fun x : ℕ × ℕ => g (x.1 + x.2)).HasFiniteSupport :=
    hasFiniteSupport_prod K K (fun j k hj => hg _ (by omega)) fun j k _ hk => hg _ (by omega)
  rw [finsum_curry _ h]
  have h1 := ModuleShift.finiteSum_antidiagonal (g := fun i j => g (i + j)) ⟨K, fun i j hij => hg _ hij⟩
  simp only [MathlibComparison.finiteSum_eq_finsum] at h1
  rw [← h1]
  refine finsum_congr fun c => ?_
  rw [Finset.sum_congr rfl fun x hx => by rw [Finset.mem_antidiagonal.mp hx], Finset.sum_const,
    Finset.Nat.card_antidiagonal, ← Nat.cast_smul_eq_nsmul R, Nat.cast_add, Nat.cast_one]

end Sums

/-! ### Exponential fields -/

variable (A : ℤ → Module.End R M) (B : ℤ → Module.End R N) (κ q p : R) (φ : ℤ → M →ₗ[R] N)

/-- The coefficient of `xⁱ` in the normally ordered product `:J(x)φ(x):`, applied to `v`. The modes of `J` are `A n` on
`M` and `B n` on `N`. -/
def normal (φ : ℤ → M → N) (i : ℤ) (v : M) : N :=
  ∑ᶠ j : ℕ, (B (-1 - j) (φ (i - j) v) + φ (i + 1 + j) (A j v))

/-- The coefficient of `xⁱ` in `∂J₋(x) φ(x) + φ(x) ∂J₊(x)`, applied to `v`. -/
def derivTerm (i : ℤ) (v : M) : N :=
  ∑ᶠ m : ℕ, ((m : R) + 1) • B (-2 - m) (φ (i - m) v) - ∑ᶠ m : ℕ, ((m : R) + 1) • φ (i + 2 + m) (A m v)

/-- The mode `S₍ₙ₎` of the square `S = :JJ:` of the current. -/
def sqMode (A : ℤ → Module.End R M) (n : ℤ) (v : M) : M :=
  ∑ᶠ j : ℕ, (A (-1 - j) (A (n + j) v) + A (n - 1 - j) (A j v))

/-- The mode `X₍₀₎` of the cube `X = :JS:` of the current. -/
def cubeMode (A : ℤ → Module.End R M) (v : M) : M :=
  ∑ᶠ j : ℕ, (A (-1 - j) (sqMode A j v) + sqMode A (-1 - j) (A j v))

/-- **An exponential field** `φ(x) = x^p ∑ᵢ φᵢ xⁱ` of charge `q` for a current of level `κ` with the modes `A n` on `M`
and `B n` on `N`: `[J_n, φ(x)] = q xⁿ φ(x)` and `κ ∂φ(x) = q :J(x)φ(x):`. -/
structure IsExponential : Prop where
  /-- The coefficients are bounded below on every vector. -/
  bounded : ∀ v, ∃ b : ℤ, ∀ i < b, φ i v = 0
  /-- The charge is `q`. -/
  current : ∀ (n i : ℤ) (v : M), B n (φ i v) = φ i (A n v) + q • φ (i - n) v
  /-- The differential equation. -/
  deriv : ∀ (i : ℤ) (v : M), (κ * ((i : R) + 1 + p)) • φ (i + 1) v = q • normal A B (fun i => φ i) i v

variable {A B κ q p φ} (hA : ∀ v, ∃ K : ℕ, ∀ n : ℤ, (K : ℤ) ≤ n → A n v = 0)
  (hB : ∀ v, ∃ K : ℕ, ∀ n : ℤ, (K : ℤ) ≤ n → B n v = 0)

/-- A common bound for finitely many vectors. -/
theorem exists_bound {ι : Type*} (s : Finset ι) (f : ι → N) (hB : ∀ v, ∃ K : ℕ, ∀ n : ℤ, (K : ℤ) ≤ n → B n v = 0) :
    ∃ K : ℕ, ∀ x ∈ s, ∀ n : ℤ, (K : ℤ) ≤ n → B n (f x) = 0 := by
  choose K hK using fun x => hB (f x)
  exact ⟨s.sup K, fun x hx n hn => hK x n (by have := Finset.le_sup (f := K) hx; omega)⟩

/-- The modes of `:JJ:` with large index annihilate a given vector. -/
theorem exists_sqMode_eq_zero {A : ℤ → Module.End R M} (hA : ∀ v, ∃ K : ℕ, ∀ n : ℤ, (K : ℤ) ≤ n → A n v = 0)
    (v : M) :
    ∃ K : ℕ, ∀ n : ℤ, (K : ℤ) ≤ n → sqMode A n v = 0 := by
  obtain ⟨K, hK⟩ := hA v
  obtain ⟨L, hL⟩ := exists_bound (range K) (fun j => A j v) hA
  refine ⟨K + L + 1, fun n hn => finsum_eq_zero_of_forall_eq_zero fun j => ?_⟩
  rw [hK (n + j) (by omega), map_zero, zero_add]
  by_cases hj : K ≤ j
  · rw [hK j (by omega), map_zero]
  · exact hL j (Finset.mem_range.mpr (by omega)) _ (by omega)

/-- The sum that defines a mode of `:JJ:` is finite. -/
theorem sqMode_support {A : ℤ → Module.End R M} (hA : ∀ v, ∃ K : ℕ, ∀ n : ℤ, (K : ℤ) ≤ n → A n v = 0) (n : ℤ) (v : M) :
    (fun j : ℕ => A (-1 - j) (A (n + j) v) + A (n - 1 - j) (A j v)).HasFiniteSupport := by
  obtain ⟨K, hK⟩ := hA v
  exact hasFiniteSupport_nat (K + n.natAbs) fun j hj => by
    rw [hK (n + j) (by omega), hK j (by omega), map_zero, map_zero, add_zero]

/-- The modes of `:JJ:` are linear. -/
theorem sqMode_add_smul {A : ℤ → Module.End R M} (hA : ∀ v, ∃ K : ℕ, ∀ n : ℤ, (K : ℤ) ≤ n → A n v = 0) (n : ℤ) (c : R)
    (v w : M) : sqMode A n (v + c • w) = sqMode A n v + c • sqMode A n w := by
  rw [sqMode, sqMode, sqMode, smul_finsum' _ (sqMode_support hA n w),
    ← finsum_add_distrib (sqMode_support hA n v) ((sqMode_support hA n w).fun_comp (smul_zero _))]
  refine finsum_congr fun j => ?_
  simp only [map_add, map_smul, smul_add]
  abel

variable (h : IsExponential A B κ q p φ)
include h

namespace IsExponential

include hA in
/-- A number `K` such that `J_n v = 0` and `φ_{c-n} v = 0` for `n ≥ K`. -/
theorem exists_common (c : ℤ) (v : M) : ∃ K : ℕ, (∀ n : ℤ, (K : ℤ) ≤ n → A n v = 0) ∧
    ∀ n : ℤ, (K : ℤ) ≤ n → φ (c - n) v = 0 := by
  obtain ⟨K, hK⟩ := hA v
  obtain ⟨b, hb⟩ := h.bounded v
  exact ⟨max K (c - b + 1).toNat, fun n hn => hK n (by omega), fun n hn => hb _ (by omega)⟩

include hA in
/-- **The commutator with the square of the current**: `[S₍ₙ₎, φ(x)] = 2q xⁿ :J(x)φ(x): + q² n xⁿ⁻¹ φ(x)`. -/
theorem sq_comm (n i : ℤ) (v : M) : sqMode B n (φ i v) = φ i (sqMode A n v) +
    (2 * q) • normal A B (fun i => φ i) (i - n) v + (q ^ 2 * n) • φ (i - n + 1) v := by
  -- the sum `G n = ∑_{j ≥ n} φ_{s+1+j} J_j v + ∑_{j < n} J_j φ_{s+1+j} v` depends on `n` through one commutator
  have key : ∀ (s n : ℤ), ∑ᶠ j : ℕ, φ (s + 1 + (n + j)) (A (n + j) v) + ∑ᶠ j : ℕ, B (n - 1 - j) (φ (s + (n - j)) v) =
      normal A B (fun i => φ i) s v + (q * n) • φ (s + 1) v := by
    intro s n
    obtain ⟨K, hK, hK'⟩ := h.exists_common hA s v
    have hu : ∀ n : ℤ, ∃ K : ℕ, ∀ j : ℕ, K ≤ j → φ (s + 1 + (n + j)) (A (n + j) v) = 0 := fun n =>
      ⟨K + n.natAbs, fun j hj => by rw [hK _ (by omega), map_zero]⟩
    have hw : ∀ n : ℤ, ∃ K : ℕ, ∀ j : ℕ, K ≤ j → B (n - 1 - j) (φ (s + (n - j)) v) = 0 := fun n =>
      ⟨K + n.natAbs, fun j hj => by
        rw [show s + (n - j) = s - (j - n) by ring, hK' _ (by omega), map_zero]⟩
    have step : ∀ n : ℤ, ∑ᶠ j : ℕ, φ (s + 1 + (n + 1 + j)) (A (n + 1 + j) v) +
        ∑ᶠ j : ℕ, B (n + 1 - 1 - j) (φ (s + (n + 1 - j)) v) =
        ∑ᶠ j : ℕ, φ (s + 1 + (n + j)) (A (n + j) v) + ∑ᶠ j : ℕ, B (n - 1 - j) (φ (s + (n - j)) v) +
          q • φ (s + 1) v := fun n => by
      obtain ⟨K₁, h1⟩ := hu n
      obtain ⟨K₂, h2⟩ := hw (n + 1)
      rw [finsum_shift h1, finsum_shift h2]
      have e1 : ∀ j : ℕ, n + ((j + 1 : ℕ) : ℤ) = n + 1 + j := fun j => by push_cast; ring
      have e2 : ∀ j : ℕ, n + 1 - 1 - ((j + 1 : ℕ) : ℤ) = n - 1 - j := fun j => by push_cast; ring
      have e3 : ∀ j : ℕ, n + 1 - ((j + 1 : ℕ) : ℤ) = n - j := fun j => by push_cast; ring
      have e4 : B (n + 1 - 1 - ((0 : ℕ) : ℤ)) (φ (s + (n + 1 - ((0 : ℕ) : ℤ))) v) =
          φ (s + 1 + (n + ((0 : ℕ) : ℤ))) (A (n + ((0 : ℕ) : ℤ)) v) + q • φ (s + 1) v := by
        rw [h.current]
        simp only [Nat.cast_zero, sub_zero, add_zero, add_sub_cancel_right]
        rw [show s + (n + 1) = s + 1 + n by ring, add_sub_cancel_right]
      simp only [e1, e2, e3, e4]
      abel
    induction n using Int.induction_on with
    | zero =>
      obtain ⟨K₁, h1⟩ := hu 0
      obtain ⟨K₂, h2⟩ := hw 0
      rw [← finsum_add_distrib (hasFiniteSupport_nat K₁ h1) (hasFiniteSupport_nat K₂ h2), Int.cast_zero, mul_zero,
        zero_smul, add_zero, normal]
      refine finsum_congr fun j => ?_
      rw [zero_add, zero_sub, zero_sub, ← sub_eq_add_neg, add_comm]
    | succ n ih =>
      rw [step, ih]
      push_cast
      module
    | pred n ih =>
      have := step (-(n : ℤ) - 1)
      rw [sub_add_cancel, ih] at this
      linear_combination (norm := (push_cast; module)) -this
  obtain ⟨K, hK, hK'⟩ := h.exists_common hA (i - n) v
  have hs : (fun j : ℕ => A (-1 - j) (A (n + j) v) + A (n - 1 - j) (A j v)).HasFiniteSupport :=
    hasFiniteSupport_nat (K + n.natAbs) fun j hj => by
      rw [hK _ (by omega), hK _ (by omega), map_zero, map_zero, add_zero]
  have hn : (fun j : ℕ => B (-1 - j) (φ (i - n - j) v) + φ (i - n + 1 + j) (A j v)).HasFiniteSupport :=
    hasFiniteSupport_nat K fun j hj => by
      rw [hK _ (by omega), hK' _ (by omega), map_zero, map_zero, add_zero]
  have hu : (fun j : ℕ => φ (i - n + 1 + (n + j)) (A (n + j) v)).HasFiniteSupport :=
    hasFiniteSupport_nat (K + n.natAbs) fun j hj => by rw [hK _ (by omega), map_zero]
  have hw : (fun j : ℕ => B (n - 1 - j) (φ (i - n + (n - j)) v)).HasFiniteSupport :=
    hasFiniteSupport_nat (K + n.natAbs) fun j hj => by
      rw [show i - n + (n - j) = i - n - (j - n) by ring, hK' _ (by omega), map_zero]
  have e : sqMode B n (φ i v) = φ i (sqMode A n v) + q • normal A B (fun i => φ i) (i - n) v +
      q • (∑ᶠ j : ℕ, φ (i - n + 1 + (n + j)) (A (n + j) v) + ∑ᶠ j : ℕ, B (n - 1 - j) (φ (i - n + (n - j)) v)) := by
    rw [sqMode, sqMode, normal, ← finsum_add_distrib hu hw, map_finsum _ hs, smul_finsum' _ hn,
      smul_finsum' _ (Function.HasFiniteSupport.fun_add hu hw), ← finsum_add_distrib, ← finsum_add_distrib]
    · refine finsum_congr fun j => ?_
      rw [h.current (n + j) i, h.current j i, map_add, map_add, map_smul, map_smul, h.current (-1 - j) i,
        h.current (n - 1 - j) i,
        show i - (n + (j : ℤ)) = i - n - j by ring, show i - (-1 - (j : ℤ)) = i - n + 1 + (n + j) by ring,
        show i - (n - 1 - (j : ℤ)) = i - n + 1 + j by ring, show i - n + (n - (j : ℤ)) = i - j by ring, map_add]
      module
    · exact Function.HasFiniteSupport.fun_add (hs.fun_comp (map_zero _)) (hn.fun_comp (smul_zero _))
    · exact (Function.HasFiniteSupport.fun_add hu hw).fun_comp (smul_zero _)
    · exact hs.fun_comp (map_zero _)
    · exact hn.fun_comp (smul_zero _)
  rw [e, key]
  module

include hA hB in
/-- **Two normal orderings**: `:Sφ: = :J(:Jφ:): + 2q (∂J₋φ + φ∂J₊)`, where the modes `S₍₋₁₎, S₍₋₂₎, …` of the square
stand on the left of `φ`, and `S₍₀₎, S₍₁₎, …` on the right. -/
theorem normal_sq (i : ℤ) (v : M) :
    ∑ᶠ j : ℕ, (sqMode B (-1 - j) (φ (i - j) v) + φ (i + 1 + j) (sqMode A j v)) =
      normal A B (normal A B fun i => φ i) i v + (2 * q) • derivTerm (R := R) A B φ i v := by
  obtain ⟨K, hK, hK'⟩ := h.exists_common hA i v
  obtain ⟨L, hL⟩ := exists_bound (range K) (fun j => A j v) hA
  obtain ⟨L', hL'⟩ := exists_bound (range K) (fun j => φ (i - (j : ℕ)) v) hB
  -- the families of vectors that occur
  let F1 : ℕ × ℕ → N := fun x => φ (i + 1 + x.1) (A (-1 - x.2) (A (x.1 + x.2) v))
  let F2 : ℕ × ℕ → N := fun x => φ (i + 1 + x.1) (A (x.1 - 1 - x.2) (A x.2 v))
  let F3 : ℕ × ℕ → N := fun x => B (-1 - x.2) (B (-1 - x.1 + x.2) (φ (i - x.1) v))
  let F4 : ℕ × ℕ → N := fun x => B (-1 - x.1 - 1 - x.2) (B x.2 (φ (i - x.1) v))
  let G1 : ℕ × ℕ → N := fun x => B (-1 - x.1) (B (-1 - x.2) (φ (i - x.1 - x.2) v))
  let G2 : ℕ × ℕ → N := fun x => B (-1 - x.1) (φ (i - x.1 + 1 + x.2) (A x.2 v))
  let G3 : ℕ × ℕ → N := fun x => φ (i + 1 + x.1 + 1 + x.2) (A x.2 (A x.1 v))
  let g : ℕ → N := fun c => φ (i + 2 + c) (A c v)
  let g' : ℕ → N := fun m => B (-2 - m) (φ (i - m) v)
  have hg : ∀ c, K ≤ c → g c = 0 := fun c hc => by simp only [g]; rw [hK _ (by omega), map_zero]
  have hg' : ∀ c, K ≤ c → g' c = 0 := fun c hc => by simp only [g']; rw [hK' _ (by omega), map_zero]
  have hφ : ∃ T : ℕ, ∀ k < K, ∀ n : ℤ, (T : ℤ) ≤ n → φ (i - n) (A k v) = 0 := by
    choose T hT using fun k : ℕ => h.exists_common hA i (A k v)
    exact ⟨(range K).sup T, fun k hk n hn => (hT k).2 n (by
      have := Finset.le_sup (f := T) (Finset.mem_range.mpr hk); omega)⟩
  obtain ⟨T, hT⟩ := hφ
  have f1 : F1.HasFiniteSupport := hasFiniteSupport_prod K K
    (fun j k hj => by simp only [F1]; rw [hK _ (by omega), map_zero, map_zero])
    fun j k _ hk => by simp only [F1]; rw [hK _ (by omega), map_zero, map_zero]
  have f2 : F2.HasFiniteSupport := by
    have hk0 : ∀ j k : ℕ, K ≤ k → F2 (j, k) = 0 := fun j k hk => by
      simp only [F2]; rw [hK k (by omega), map_zero, map_zero]
    refine hasFiniteSupport_prod (L + K + 1) K (fun j k hj => ?_) fun j k _ hk => hk0 j k hk
    by_cases hk : K ≤ k
    · exact hk0 j k hk
    · simp only [F2]; rw [hL k (Finset.mem_range.mpr (by omega)) _ (by omega), map_zero]
  have f3 : F3.HasFiniteSupport := hasFiniteSupport_prod K (L' + K + 1)
    (fun j k hj => by simp only [F3]; rw [hK' _ (by omega), map_zero, map_zero])
    fun j k hj hk => by simp only [F3]; rw [hL' j (Finset.mem_range.mpr hj) _ (by omega), map_zero]
  have f4 : F4.HasFiniteSupport := hasFiniteSupport_prod K L'
    (fun j k hj => by simp only [F4]; rw [hK' _ (by omega), map_zero, map_zero])
    fun j k hj hk => by simp only [F4]; rw [hL' j (Finset.mem_range.mpr hj) _ (by omega), map_zero]
  have g1 : G1.HasFiniteSupport := hasFiniteSupport_prod K K
    (fun j k hj => by simp only [G1]; rw [sub_sub, hK' _ (by omega), map_zero, map_zero])
    fun j k _ hk => by simp only [G1]; rw [sub_sub, hK' _ (by omega), map_zero, map_zero]
  have g2 : G2.HasFiniteSupport := by
    have hk0 : ∀ j k : ℕ, K ≤ k → G2 (j, k) = 0 := fun j k hk => by
      simp only [G2]; rw [hK k (by omega), map_zero, map_zero]
    refine hasFiniteSupport_prod (T + K + 1) K (fun j k hj => ?_) fun j k _ hk => hk0 j k hk
    by_cases hk : K ≤ k
    · exact hk0 j k hk
    · simp only [G2]
      rw [show i - (j : ℤ) + 1 + k = i - (j - 1 - k) by ring, hT k (by omega) _ (by omega), map_zero]
  have g3 : G3.HasFiniteSupport := hasFiniteSupport_prod K L
    (fun j k hj => by simp only [G3]; rw [hK j (by omega), map_zero, map_zero])
    fun j k hj hk => by simp only [G3]; rw [hL j (Finset.mem_range.mpr hj) _ (by omega), map_zero]
  -- both sides as sums over `ℕ × ℕ`
  have left : ∑ᶠ j : ℕ, (sqMode B (-1 - j) (φ (i - j) v) + φ (i + 1 + j) (sqMode A j v)) =
      ∑ᶠ x, F3 x + ∑ᶠ x, F4 x + (∑ᶠ x, F1 x + ∑ᶠ x, F2 x) := by
    have f34 := Function.HasFiniteSupport.fun_add f3 f4
    have f12 := Function.HasFiniteSupport.fun_add f1 f2
    rw [← finsum_add_distrib f3 f4, ← finsum_add_distrib f1 f2, ← finsum_add_distrib f34 f12,
      finsum_curry _ (Function.HasFiniteSupport.fun_add f34 f12)]
    refine finsum_congr fun j => ?_
    rw [finsum_add_distrib (hasFiniteSupport_row f34 j) (hasFiniteSupport_row f12 j)]
    congr 1
    rw [sqMode, map_finsum]
    · exact finsum_congr fun k => map_add _ _ _
    · exact hasFiniteSupport_nat (K + L + j) fun k hk => by
        rw [hK _ (by omega), hK k (by omega), map_zero, map_zero, add_zero]
  have right : normal A B (normal A B fun i => φ i) i v =
      ∑ᶠ x, G1 x + ∑ᶠ x, G2 x + (∑ᶠ x : ℕ × ℕ, G2 (x.2, x.1) + ∑ᶠ x, G3 x) := by
    have g2' := hasFiniteSupport_swap g2
    have g12 := Function.HasFiniteSupport.fun_add g1 g2
    have g23 := Function.HasFiniteSupport.fun_add g2' g3
    rw [← finsum_add_distrib g1 g2, ← finsum_add_distrib g2' g3, ← finsum_add_distrib g12 g23,
      finsum_curry _ (Function.HasFiniteSupport.fun_add g12 g23), normal]
    refine finsum_congr fun j => ?_
    rw [finsum_add_distrib (hasFiniteSupport_row g12 j) (hasFiniteSupport_row g23 j)]
    congr 1
    · rw [normal, map_finsum]
      · exact finsum_congr fun k => map_add _ _ _
      · exact hasFiniteSupport_nat K fun k hk => by
          rw [sub_sub, hK' _ (by omega), hK k (by omega), map_zero, map_zero, add_zero]
    · rw [normal]
      refine finsum_congr fun k => ?_
      simp only [G2, G3]
      rw [show i + 1 + (j : ℤ) - k = i - k + 1 + j by ring]
  -- the relations between the parts
  have r2 : ∑ᶠ x, F2 x = ∑ᶠ x, G3 x + ∑ᶠ x, F1 x := by
    rw [finsum_cut f2]
    congr 1
    · rw [← finsum_swap]
      refine finsum_congr fun x => ?_
      simp only [F2, G3]
      push_cast
      rw [show (x.1 : ℤ) + 1 + x.2 - 1 - x.1 = x.2 by ring, show i + 1 + ((x.1 : ℤ) + 1 + x.2) =
          i + 1 + x.1 + 1 + x.2 by ring]
    · refine finsum_congr fun x => ?_
      simp only [F1, F2]
      push_cast
      rw [show (x.1 : ℤ) - 1 - (x.1 + x.2) = -1 - x.2 by ring]
  have r3 : ∑ᶠ x, F3 x = ∑ᶠ x, F4 x + ∑ᶠ x, G1 x := by
    rw [← finsum_swap F3, finsum_cut (hasFiniteSupport_swap f3)]
    congr 1
    · rw [← finsum_swap]
      refine finsum_congr fun x => ?_
      simp only [F3, F4]
      push_cast
      rw [show -1 - ((x.1 : ℤ) + 1 + x.2) = -1 - x.1 - 1 - x.2 by ring,
        show -1 - (x.1 : ℤ) + (x.1 + 1 + x.2) = x.2 by ring]
    · refine finsum_congr fun x => ?_
      simp only [F3, G1]
      push_cast
      rw [show -1 - ((x.1 : ℤ) + x.2) + x.1 = -1 - x.2 by ring, sub_sub]
  have g2a : (fun x : ℕ × ℕ => G2 (x.2 + 1 + x.1, x.2)).HasFiniteSupport :=
    Function.HasFiniteSupport.fun_comp_of_injective injective_above g2
  have g2b : (fun x : ℕ × ℕ => G2 (x.1, x.1 + x.2)).HasFiniteSupport :=
    Function.HasFiniteSupport.fun_comp_of_injective injective_below g2
  have hsum : ∀ {g : ℕ → N}, (∀ c, K ≤ c → g c = 0) → (fun x : ℕ × ℕ => q • g (x.1 + x.2)).HasFiniteSupport := fun hg =>
    hasFiniteSupport_prod K K (fun j k hj => by rw [hg _ (by omega), smul_zero])
      fun j k _ hk => by rw [hg _ (by omega), smul_zero]
  have hsum' : ∀ {g : ℕ → N}, (∀ c, K ≤ c → g c = 0) → ∑ᶠ x : ℕ × ℕ, q • g (x.1 + x.2) =
      q • ∑ᶠ c : ℕ, ((c : R) + 1) • g c := fun hg => by
    rw [← finsum_add hg, smul_finsum' _ (hasFiniteSupport_prod K K (fun j k hj => hg _ (by omega))
      fun j k _ hk => hg _ (by omega))]
  have r1 : ∑ᶠ x, F1 x = ∑ᶠ x : ℕ × ℕ, G2 (x.1, x.1 + x.2) - q • ∑ᶠ c : ℕ, ((c : R) + 1) • g c := by
    rw [← finsum_swap F1, ← hsum' hg, ← finsum_sub_distrib g2b (hsum hg)]
    refine finsum_congr fun x => ?_
    simp only [F1, G2, g]
    push_cast
    rw [show i - (x.1 : ℤ) + 1 + (x.1 + x.2) = i + 1 + x.2 by ring, h.current,
      show i + 1 + (x.2 : ℤ) - (-1 - x.1) = i + 2 + (x.1 + x.2) by ring, add_sub_cancel_right,
      add_comm (x.2 : ℤ) x.1]
  have r4 : ∑ᶠ x, F4 x = ∑ᶠ x : ℕ × ℕ, G2 (x.2 + 1 + x.1, x.2) + q • ∑ᶠ c : ℕ, ((c : R) + 1) • g' c := by
    rw [← hsum' hg', ← finsum_add_distrib g2a (hsum hg')]
    refine finsum_congr fun x => ?_
    simp only [F4, G2, g']
    push_cast
    rw [h.current, map_add, map_smul, show -1 - (x.1 : ℤ) - 1 - x.2 = -2 - (x.1 + x.2) by ring,
      show -1 - ((x.2 : ℤ) + 1 + x.1) = -2 - (x.1 + x.2) by ring,
      show i - ((x.2 : ℤ) + 1 + x.1) + 1 + x.2 = i - x.1 by ring, sub_sub]
  rw [left, right, r2, r3, r1, r4, finsum_swap G2, finsum_cut g2, derivTerm]
  module

/-- The coefficients of `:Jφ:` are bounded below on every vector. -/
theorem exists_normal_eq_zero (hA : ∀ v, ∃ K : ℕ, ∀ n : ℤ, (K : ℤ) ≤ n → A n v = 0) (i : ℤ) (v : M) :
    ∃ K : ℕ, ∀ n : ℤ, (K : ℤ) ≤ n → normal A B (fun i => φ i) (i - n) v = 0 := by
  obtain ⟨K, hK, hK'⟩ := h.exists_common hA i v
  choose T hT using fun k : ℕ => h.exists_common hA i (A k v)
  refine ⟨K + (range K).sup T + 1, fun n hn => finsum_eq_zero_of_forall_eq_zero fun j => ?_⟩
  dsimp only
  rw [sub_sub, hK' (n + j) (by omega), map_zero, zero_add]
  by_cases hj : K ≤ j
  · rw [hK j (by omega), map_zero]
  · have := Finset.le_sup (f := T) (Finset.mem_range.mpr (not_le.mp hj))
    rw [show i - n + 1 + (j : ℤ) = i - (n - 1 - j) by ring]
    exact (hT j).2 _ (by omega)

/-- `∂J₋φ + φ∂J₊` as one sum. -/
theorem derivTerm_eq (hA : ∀ v, ∃ K : ℕ, ∀ n : ℤ, (K : ℤ) ≤ n → A n v = 0) (i : ℤ) (v : M) :
    (fun j : ℕ => (j : R) • B (-1 - j) (φ (i + 1 - j) v) - ((j : R) + 1) • φ (i + 2 + j) (A j v)).HasFiniteSupport ∧
    derivTerm (R := R) A B φ i v =
      ∑ᶠ j : ℕ, ((j : R) • B (-1 - j) (φ (i + 1 - j) v) - ((j : R) + 1) • φ (i + 2 + j) (A j v)) := by
  obtain ⟨K, hK, hK'⟩ := h.exists_common hA (i + 1) v
  have s3 : (fun j : ℕ => ((j : R) + 1) • φ (i + 2 + j) (A j v)).HasFiniteSupport :=
    hasFiniteSupport_nat K fun j hj => by rw [hK _ (by omega), map_zero, smul_zero]
  have s5 : ∀ j : ℕ, K ≤ j → (j : R) • B (-1 - j) (φ (i + 1 - j) v) = 0 := fun j hj => by
    rw [hK' _ (by omega), map_zero, smul_zero]
  -- the index of the first sum is moved by one
  have e : ∑ᶠ j : ℕ, ((j : R) + 1) • B (-2 - j) (φ (i - j) v) = ∑ᶠ j : ℕ, (j : R) • B (-1 - j) (φ (i + 1 - j) v) := by
    rw [finsum_shift s5, Nat.cast_zero, zero_smul, zero_add]
    refine finsum_congr fun j => ?_
    push_cast
    rw [show -1 - ((j : ℤ) + 1) = -2 - j by ring, show i + 1 - ((j : ℤ) + 1) = i - j by ring]
  exact ⟨Function.HasFiniteSupport.fun_sub (hasFiniteSupport_nat K s5) s3, by
    rw [derivTerm, e, finsum_sub_distrib (hasFiniteSupport_nat K s5) s3]⟩

/-- `:Jφ:` with the derivative of `φ`: `∂ :Jφ: = ∂J₋φ + φ∂J₊ + :J∂φ:`, where the derivative of a series `x^p ∑ fᵢ xⁱ`
has the coefficients `(i + 1 + p) f_{i+1}`. -/
theorem deriv_normal (hA : ∀ v, ∃ K : ℕ, ∀ n : ℤ, (K : ℤ) ≤ n → A n v = 0) (i : ℤ) (v : M) :
    ((i : R) + 1 + p) • normal A B (fun i => φ i) (i + 1) v = derivTerm (R := R) A B φ i v +
      normal A B (fun i v => ((i : R) + 1 + p) • φ (i + 1) v) i v := by
  obtain ⟨K, hK, hK'⟩ := h.exists_common hA (i + 1) v
  have s1 : (fun j : ℕ => B (-1 - j) (φ (i + 1 - j) v) + φ (i + 1 + 1 + j) (A j v)).HasFiniteSupport :=
    hasFiniteSupport_nat K fun j hj => by rw [hK' _ (by omega), hK _ (by omega), map_zero, map_zero, add_zero]
  have s4 : (fun j : ℕ => B (-1 - j) (((((i - j : ℤ)) : R) + 1 + p) • φ (i - j + 1) v) +
      ((((i + 1 + j : ℤ)) : R) + 1 + p) • φ (i + 1 + j + 1) (A j v)).HasFiniteSupport :=
    hasFiniteSupport_nat K fun j hj => by
      rw [show i - (j : ℤ) + 1 = i + 1 - j by ring, hK' _ (by omega), hK _ (by omega), map_zero, smul_zero, smul_zero,
        map_zero, add_zero]
  obtain ⟨s5, e⟩ := h.derivTerm_eq hA i v
  rw [e, normal, normal, smul_finsum' _ s1, ← finsum_add_distrib s5 s4]
  refine finsum_congr fun j => ?_
  rw [show i - (j : ℤ) + 1 = i + 1 - j by ring, show i + 1 + 1 + (j : ℤ) = i + 2 + j by ring,
    show i + 1 + (j : ℤ) + 1 = i + 2 + j by ring, map_smul]
  push_cast
  module

/-- The sum that defines `:J(:Jφ:):` is finite. -/
theorem normal_support (hA : ∀ v, ∃ K : ℕ, ∀ n : ℤ, (K : ℤ) ≤ n → A n v = 0) (i : ℤ) (v : M) :
    (fun j : ℕ => B (-1 - j) (normal A B (fun i => φ i) (i - j) v) +
      normal A B (fun i => φ i) (i + 1 + j) (A j v)).HasFiniteSupport := by
  obtain ⟨K, hK⟩ := hA v
  obtain ⟨L, hL⟩ := h.exists_normal_eq_zero hA i v
  refine hasFiniteSupport_nat (K + L) fun j hj => ?_
  rw [hL _ (by omega), hK _ (by omega), map_zero, zero_add]
  exact finsum_eq_zero_of_forall_eq_zero fun k => by simp only [map_zero, add_zero]

/-- **The second derivative**: `κ² ∂²φ = q² :J²φ: + qκ (∂J₋φ + φ∂J₊)`. -/
theorem second_deriv_eq (hA : ∀ v, ∃ K : ℕ, ∀ n : ℤ, (K : ℤ) ≤ n → A n v = 0) (i : ℤ) (v : M) :
    (κ ^ 2 * (((i : R) + 1 + p) * ((i : R) + 2 + p))) • φ (i + 2) v =
      q ^ 2 • normal A B (normal A B fun i => φ i) i v + (q * κ) • derivTerm (R := R) A B φ i v := by
  obtain ⟨K, hK, hK'⟩ := h.exists_common hA (i + 1) v
  have h1 := h.deriv (i + 1) v
  have h2 := h.deriv_normal hA i v
  have h3 : κ • normal A B (fun i v => ((i : R) + 1 + p) • φ (i + 1) v) i v =
      q • normal A B (normal A B fun i => φ i) i v := by
    have s4 : (fun j : ℕ => B (-1 - j) (((((i - j : ℤ)) : R) + 1 + p) • φ (i - j + 1) v) +
        ((((i + 1 + j : ℤ)) : R) + 1 + p) • φ (i + 1 + j + 1) (A j v)).HasFiniteSupport :=
      hasFiniteSupport_nat K fun j hj => by
        rw [show i - (j : ℤ) + 1 = i + 1 - j by ring, hK' _ (by omega), hK _ (by omega), map_zero, smul_zero,
          smul_zero, map_zero, add_zero]
    have s6 : (fun j : ℕ => B (-1 - j) (normal A B (fun i => φ i) (i - j) v) +
        normal A B (fun i => φ i) (i + 1 + j) (A j v)).HasFiniteSupport :=
      h.normal_support hA i v
    rw [normal, normal, smul_finsum' _ s4, smul_finsum' _ s6]
    refine finsum_congr fun j => ?_
    rw [smul_add, smul_add, ← map_smul (B _) κ, ← map_smul (B _) q, smul_smul, smul_smul, h.deriv, h.deriv]
  rw [show i + 1 + 1 = i + 2 by ring] at h1
  push_cast at h1
  linear_combination (norm := module) (κ * ((i : R) + 1 + p)) • h1 + (q * κ) • h2 + q • h3

include hA hB in
/-- **The commutator with the cube of the current**: `[X₍₀₎, φ] = 3q :J²φ: + 3q² (∂J₋φ + φ∂J₊)`. -/
theorem cube_comm (i : ℤ) (v : M) : cubeMode B (φ i v) = φ i (cubeMode A v) +
    (3 * q) • normal A B (normal A B fun i => φ i) i v + (3 * q ^ 2) • derivTerm (R := R) A B φ i v := by
  obtain ⟨K, hK, hK'⟩ := h.exists_common hA i v
  obtain ⟨L, hL⟩ := exists_sqMode_eq_zero hA v
  have z : ∀ n, sqMode A n (0 : M) = 0 := fun n => finsum_eq_zero_of_forall_eq_zero fun k => by
    simp only [map_zero, add_zero]
  have z' : ∀ n, sqMode B n (0 : N) = 0 := fun n => finsum_eq_zero_of_forall_eq_zero fun k => by
    simp only [map_zero, add_zero]
  have s1 : (fun j : ℕ => A (-1 - j) (sqMode A j v) + sqMode A (-1 - j) (A j v)).HasFiniteSupport :=
    hasFiniteSupport_nat (K + L) fun j hj => by
      rw [hL _ (by omega), hK _ (by omega), map_zero, z, add_zero]
  have s2 := h.normal_support hA i v
  have s3 : (fun j : ℕ => sqMode B (-1 - j) (φ (i - j) v) + φ (i + 1 + j) (sqMode A j v)).HasFiniteSupport :=
    hasFiniteSupport_nat (K + L) fun j hj => by
      rw [hL _ (by omega), hK' _ (by omega), map_zero, z', add_zero]
  obtain ⟨s4, e⟩ := h.derivTerm_eq hA i v
  have e0 : cubeMode B (φ i v) = φ i (cubeMode A v) + (2 * q) • normal A B (normal A B fun i => φ i) i v +
      q • ∑ᶠ j : ℕ, (sqMode B (-1 - j) (φ (i - j) v) + φ (i + 1 + j) (sqMode A j v)) +
        q ^ 2 • derivTerm (R := R) A B φ i v := by
    have t1 := s1.fun_comp (g := φ i) (map_zero _)
    have t2 := s2.fun_comp (g := fun x => (2 * q) • x) (smul_zero _)
    have t3 := s3.fun_comp (g := fun x => q • x) (smul_zero _)
    have t4 := s4.fun_comp (g := fun x => q ^ 2 • x) (smul_zero _)
    have t12 := Function.HasFiniteSupport.fun_add t1 t2
    rw [e, cubeMode, cubeMode, normal, map_finsum _ s1, smul_finsum' _ s2, smul_finsum' _ s3, smul_finsum' _ s4,
      ← finsum_add_distrib t1 t2, ← finsum_add_distrib t12 t3,
      ← finsum_add_distrib (Function.HasFiniteSupport.fun_add t12 t3) t4]
    refine finsum_congr fun j => ?_
    have hadd : ∀ n (x y : M), φ n (x + y) = φ n x + φ n y := fun n x y => map_add _ _ _
    rw [h.sq_comm hA, h.current j i, sqMode_add_smul hB, h.sq_comm hA, map_add, map_add, map_smul, map_smul,
        h.current (-1 - j) i, hadd,
      show i - (-1 - (j : ℤ)) = i + 1 + j by ring, show i - (j : ℤ) + 1 = i + 1 - j by ring,
      show i + 1 + (j : ℤ) + 1 = i + 2 + j by ring]
    push_cast
    module
  rw [e0, h.normal_sq hA hB]
  module

end IsExponential

end VertexAlgebraTools.ExponentialFields
