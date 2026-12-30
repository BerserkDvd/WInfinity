module

public import VertexAlgebraTools.DifferentialOperators.CalogeroUniqueness

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import VertexAlgebraTools.Algebra.RationalScalars

/-!
# Kernels of operators and functions of pairs of points

Let `A = ∑ₛ Jₛ(x) ∏ᵢ ∂ᵢ^{λᵢ-sᵢ}` be a pseudo-differential operator in `n` variables with arbitrary exponents `λᵢ`. The
integral kernel of a power `∂^α` is a multiple of `(x' - x)^{-1-α}`. So the kernel of `A` is, up to a constant, the
function

`G(x, x') = ∏ᵢ (x'ᵢ - xᵢ)^{-1-λᵢ} ∑ₛ Kₛ(x) ∏ᵢ (x'ᵢ - xᵢ)^{sᵢ}`,   `Jₛ = ∏ᵢ λᵢ(λᵢ-1)⋯(λᵢ-sᵢ+1) Kₛ`,

of `n` pairs of points `(xᵢ, x'ᵢ)`. This file treats these functions as formal series in the differences `x'ᵢ - xᵢ`
(`PairFunction`), with the derivatives and the multiplication by functions of `x` and of `x'`. A function of `x'` is
expanded in a Taylor series at `x`.

**Theorem** (`commutesWith_ofFam_iff`). Let the numbers `1 + λᵢ` be different from `0, 1, 2, …`. (Over a general base
ring this means that all `1 + λᵢ - m`, `m = 0, 1, 2, …`, are invertible.) The operator `A` commutes with the
Hamiltonian `H = ∑ᵢ eᵢ ∂ᵢ² - ∑_{i≠j} cᵢⱼ (xᵢ - xⱼ)⁻²` if and only if its kernel satisfies

`H_x G = H_{x'} G`,

where `H_x` acts on `x` and `H_{x'}` on `x'`.

A function `G` is *normalized* if `K₀ = 1` and `Kₛ` is a homogeneous polynomial of degree `|s|` in the inverse
differences `1/(xᵢ - xⱼ)` (`IsNormalizedPair`). By the uniqueness theorem for operators, at most one normalized function
solves the equation, if the `eᵢ` are invertible (`eq_of_isPairSolution`).

The excluded values are exceptional. For `1 + λᵢ = 1, 2, 3, …` some of the factors `λᵢ(λᵢ-1)⋯(λᵢ-sᵢ+1)` vanish, and the
operator does not determine the function `G`. For `1 + λᵢ = 0` the equation for `G` contains fewer conditions.

The description of pseudo-differential operators by their kernels is used in Gaiotto and Rapčák,
arXiv:2012.04118v1, Section 3.4, and in Gaiotto and Zeng, arXiv:2603.08783v2, (3.20) and (3.21). Functions that satisfy
an equation of the form `H_x G = H_{x'} G` are called kernel functions, see E. Langmann, arXiv:1003.0857v2, (5), and
Y. Komori, M. Noumi and J. Shiraishi, arXiv:0812.0279v4, Section 1.

*Proof.* Both equations are systems of differential equations for the coefficients. In `H_x G - H_{x'} G` the second
derivatives with respect to `x'` cancel (`hamiltonianUnprimed_sub_apply`). The remaining coefficients agree with those
of the commutator because of `C(λ-s+r, r) [λ]_{s-r} = [λ]ₛ/r!`, `[λ]ₛ = λ(λ-1)⋯(λ-s+1)`
(`multiGenChooseVec_mul_multiDescPoch`). -/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Calogero

open PsiDS

variable {R : Type*} [CommRing R] {n : ℕ}

/-! ### Falling factorials of a list of exponents -/

/-- The product `[λ]ₛ = ∏ᵢ λᵢ(λᵢ-1)⋯(λᵢ-sᵢ+1)`. -/
def multiDescPoch (lam : Fin n → R) (s : Fin n → ℕ) : R := ∏ i, descPoch (lam i) (s i)

/-- `[λ]₀ = 1`. -/
theorem multiDescPoch_zero (lam : Fin n → R) : multiDescPoch lam 0 = 1 :=
  Finset.prod_eq_one fun _ _ => descPoch_zero _

/-- `[λ]_{s+1ᵢ} = [λ]ₛ (λᵢ - sᵢ)`. -/
theorem multiDescPoch_add_single (lam : Fin n → R) (s : Fin n → ℕ) (i : Fin n) :
    multiDescPoch lam (s + Pi.single i 1) = multiDescPoch lam s * (lam i - s i) := by
  unfold multiDescPoch
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    Finset.prod_congr rfl fun j hj => by rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj), add_zero],
    Pi.add_apply, Pi.single_eq_same, descPoch_succ]
  ring

/-- `C(λ-s+r, r) [λ]_{s-r} = [λ]ₛ/r!` for `r ≤ s`. -/
theorem multiGenChooseVec_mul_multiDescPoch [Algebra ℚ R] (lam : Fin n → R) {r s : Fin n → ℕ} (h : ∀ i, r i ≤ s i) :
    multiGenChooseVec (fun i => lam i - s i + r i) r * multiDescPoch lam (s - r) =
      (∏ i, invFact R (r i)) * multiDescPoch lam s := by
  unfold multiGenChooseVec multiDescPoch
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 := descPoch_add_nat (lam i) (s i - r i) (r i)
  rw [Nat.sub_add_cancel (h i), Nat.cast_sub (h i)] at h1
  dsimp only
  rw [Pi.sub_apply, h1, genChoose, ← descPoch_eq_eval_descPochhammer,
    show lam i - s i + r i = lam i - ((s i : R) - r i) by ring]
  ring

/-- If all numbers `1 + λ - m`, `m = 0, 1, 2, …`, are invertible, then so are all `[λ]ₘ`. -/
theorem isUnit_descPoch {lam : R} (h : ∀ m : ℕ, IsUnit (1 + lam - m)) (m : ℕ) : IsUnit (descPoch lam m) := by
  induction m with
  | zero => rw [descPoch_zero]; exact isUnit_one
  | succ m ih =>
    have h1 := h (m + 1)
    rw [Nat.cast_succ, show 1 + lam - ((m : R) + 1) = lam - m by ring] at h1
    rw [descPoch_succ]
    exact ih.mul h1

/-- If the numbers `1 + λᵢ - m`, `m ∈ ℕ`, are invertible, all `[λ]ₛ` are invertible. -/
theorem isUnit_multiDescPoch {lam : Fin n → R} (h : ∀ i (m : ℕ), IsUnit (1 + lam i - m)) (s : Fin n → ℕ) :
    IsUnit (multiDescPoch lam s) :=
  Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun i _ => isUnit_descPoch (h i) _

/-! ### Functions of pairs of points -/

/-- A function `G(x, x') = ∑ₛ Gₛ(x) ∏ᵢ (x'ᵢ - xᵢ)^{sᵢ-1-λᵢ}` of `n` pairs of points, recorded by its coefficients `Gₛ`,
`s ∈ ℤⁿ`. The exponents `λᵢ` are the same for all terms and appear only in the derivatives. -/
abbrev PairFunction (n : ℕ) (R : Type*) [CommRing R] := (Fin n → ℤ) → ConfigRing n R

/-- The derivative `∂/∂x'ᵢ`. -/
def derivPrimed (lam : Fin n → R) (i : Fin n) : Module.End R (PairFunction n R) where
  toFun G s := ((s i : R) - lam i) • G (s + Pi.single i 1)
  map_add' G G' := funext fun s => smul_add _ _ _
  map_smul' c G := funext fun s => by rw [Pi.smul_apply, smul_comm]; rfl

/-- The derivative of the coefficients: `∂/∂xᵢ` for fixed differences `x'ⱼ - xⱼ`. -/
def derivCoeff (i : Fin n) : Module.End R (PairFunction n R) where
  toFun G s := ConfigRing.pderiv i (G s)
  map_add' G G' := funext fun s => map_add _ _ _
  map_smul' c G := funext fun s => by rw [Pi.smul_apply, map_smul]; rfl

/-- The derivative `∂/∂xᵢ` for fixed `x'`. -/
def derivUnprimed (lam : Fin n → R) (i : Fin n) : Module.End R (PairFunction n R) :=
  derivCoeff i - derivPrimed lam i

/-- The multiplication by a function `f(x)`. -/
def mulUnprimed (f : ConfigRing n R) : Module.End R (PairFunction n R) where
  toFun G s := f * G s
  map_add' G G' := funext fun s => mul_add _ _ _
  map_smul' c G := funext fun s => by rw [Pi.smul_apply, mul_smul_comm]; rfl

variable [Algebra ℚ R]

/-- The multiplication by a function `f(x')`, for `G` with `Gₛ = 0` unless all `sᵢ ≥ 0`. It is given by the Taylor
expansion `f(x') = ∑ᵣ ∂ʳf(x)/r! ∏ᵢ (x'ᵢ - xᵢ)^{rᵢ}`. -/
def mulPrimed (f : ConfigRing n R) : Module.End R (PairFunction n R) where
  toFun G s := ∑ r ∈ multiIdxLeCoord fun i => (s i).toNat, (∏ i, invFact R (r i)) •
    ((CommDerivFamily.configRing n R).iterMulti r f * G fun i => s i - r i)
  map_add' G G' := funext fun s => by
    rw [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by rw [Pi.add_apply, mul_add, smul_add]
  map_smul' c G := funext fun s => by
    rw [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [Pi.smul_apply, mul_smul_comm, smul_comm]

/-- The Hamiltonian `∑ᵢ eᵢ ∂ᵢ² - ∑_{i≠j} cᵢⱼ (xᵢ - xⱼ)⁻²` in the variables `x`. -/
def hamiltonianUnprimed (e : Fin n → R) (c : Fin n → Fin n → R) (lam : Fin n → R) : Module.End R (PairFunction n R) :=
  ∑ i, e i • derivUnprimed lam i ^ 2 - mulUnprimed (potential c)

/-- The Hamiltonian `∑ᵢ eᵢ ∂ᵢ² - ∑_{i≠j} cᵢⱼ (x'ᵢ - x'ⱼ)⁻²` in the variables `x'`. -/
def hamiltonianPrimed (e : Fin n → R) (c : Fin n → Fin n → R) (lam : Fin n → R) : Module.End R (PairFunction n R) :=
  ∑ i, e i • derivPrimed lam i ^ 2 - mulPrimed (potential c)

/-- The function `G(x, x') = ∏ᵢ (x'ᵢ - xᵢ)^{-1-λᵢ} ∑_{s ≥ 0} Kₛ(x) ∏ᵢ (x'ᵢ - xᵢ)^{sᵢ}`. -/
def pairFunction (K : (Fin n → ℕ) → ConfigRing n R) : PairFunction n R := fun s =>
  if ∀ i, 0 ≤ s i then K fun i => (s i).toNat else 0

/-- **The Calogero equation for a function of pairs of points**: `H_x G = H_{x'} G` for
`G(x, x') = ∏ᵢ (x'ᵢ - xᵢ)^{-1-λᵢ} ∑_{s ≥ 0} Kₛ(x) ∏ᵢ (x'ᵢ - xᵢ)^{sᵢ}`. -/
def IsPairSolution (e : Fin n → R) (c : Fin n → Fin n → R) (lam : Fin n → R) (K : (Fin n → ℕ) → ConfigRing n R) :
    Prop := hamiltonianUnprimed e c lam (pairFunction K) = hamiltonianPrimed e c lam (pairFunction K)

/-- The coefficients of `(H_x - H_{x'})G`. The second derivatives with respect to `x'` cancel. -/
theorem hamiltonianUnprimed_sub_apply (e : Fin n → R) (c : Fin n → Fin n → R) (lam : Fin n → R)
    (G : PairFunction n R) (s : Fin n → ℤ) : hamiltonianUnprimed e c lam G s - hamiltonianPrimed e c lam G s =
      ∑ i, e i • (ConfigRing.pderiv i (ConfigRing.pderiv i (G s)) +
        (2 * (lam i - s i)) • ConfigRing.pderiv i (G (s + Pi.single i 1))) -
          potential c * G s + mulPrimed (potential c) G s := by
  have h : ∀ i, (derivUnprimed lam i ^ 2) G s - (derivPrimed lam i ^ 2) G s =
      ConfigRing.pderiv i (ConfigRing.pderiv i (G s)) +
        (2 * (lam i - s i)) • ConfigRing.pderiv i (G (s + Pi.single i 1)) := fun i => by
    have h1 : (derivUnprimed lam i ^ 2) G s = ConfigRing.pderiv i (ConfigRing.pderiv i (G s) -
        ((s i : R) - lam i) • G (s + Pi.single i 1)) - ((s i : R) - lam i) •
          (ConfigRing.pderiv i (G (s + Pi.single i 1)) - ((((s + Pi.single i 1 : Fin n → ℤ) i : ℤ) : R) - lam i) •
            G (s + Pi.single i 1 + Pi.single i 1)) := by
      rw [pow_two]; rfl
    have h2 : (derivPrimed lam i ^ 2) G s = ((s i : R) - lam i) • ((((s +
      Pi.single i 1 : Fin n → ℤ) i : ℤ) : R) - lam i) •
        G (s + Pi.single i 1 + Pi.single i 1) := by
      rw [pow_two]; rfl
    rw [h1, h2, map_sub, map_smul]
    module
  have h3 : hamiltonianUnprimed e c lam G s = ∑ i, e i • (derivUnprimed lam i ^ 2) G s - potential c * G s := by
    rw [hamiltonianUnprimed, LinearMap.sub_apply, LinearMap.sum_apply, Pi.sub_apply, Finset.sum_apply]
    exact congrArg (· - _) (Finset.sum_congr rfl fun i _ => by rw [LinearMap.smul_apply, Pi.smul_apply])
  have h4 : hamiltonianPrimed e c lam G s = ∑ i, e i • (derivPrimed lam i ^ 2) G s - mulPrimed (potential c) G s := by
    rw [hamiltonianPrimed, LinearMap.sub_apply, LinearMap.sum_apply, Pi.sub_apply, Finset.sum_apply]
    exact congrArg (· - _) (Finset.sum_congr rfl fun i _ => by rw [LinearMap.smul_apply, Pi.smul_apply])
  rw [h3, h4, ← Finset.sum_congr rfl fun i _ => congrArg (e i • ·) (h i)]
  simp only [smul_sub, Finset.sum_sub_distrib]
  abel

omit [Algebra ℚ R] in
/-- The coefficients of `pairFunction K` at natural numbers. -/
theorem pairFunction_natCast (K : (Fin n → ℕ) → ConfigRing n R) (s : Fin n → ℕ) :
    pairFunction K (fun i => (s i : ℤ)) = K s := by
  rw [pairFunction, ite_eq_left fun i => Int.natCast_nonneg _]
  exact congrArg K (funext fun i => Int.toNat_natCast _)

omit [Algebra ℚ R] in
/-- The coefficients of `pairFunction K` vanish if one index is negative. -/
theorem pairFunction_eq_zero (K : (Fin n → ℕ) → ConfigRing n R) {s : Fin n → ℤ} {i : Fin n} (h : s i < 0) :
    pairFunction K s = 0 := ite_eq_right fun h' => absurd (h' i) (not_le.mpr h)

/-- **The coefficients of the Calogero equation for a function of pairs of points**, if the numbers `1 + λᵢ` are
invertible: a system of differential equations for the coefficients `Kₛ`. -/
theorem isPairSolution_iff {e : Fin n → R} {c : Fin n → Fin n → R} {lam : Fin n → R}
    (hl : ∀ i, IsUnit (1 + lam i)) {K : (Fin n → ℕ) → ConfigRing n R} : IsPairSolution e c lam K ↔
      (∀ s : Fin n → ℕ, ∑ i, e i • (ConfigRing.pderiv i (ConfigRing.pderiv i (K s)) +
          (2 * (lam i - s i)) • ConfigRing.pderiv i (K (s + Pi.single i 1))) +
        ∑ r ∈ (multiIdxLeCoord s).erase 0, (∏ i, invFact R (r i)) •
          ((CommDerivFamily.configRing n R).iterMulti r (potential c) * K (s - r)) = 0) ∧
      ∀ s i, s i = 0 → e i • ConfigRing.pderiv i (K s) = 0 := by
  -- the equation at the indices `s ≥ 0`
  have hnat : ∀ s : Fin n → ℕ, hamiltonianUnprimed e c lam (pairFunction K) (fun i => (s i : ℤ)) -
      hamiltonianPrimed e c lam (pairFunction K) (fun i => (s i : ℤ)) =
        ∑ i, e i • (ConfigRing.pderiv i (ConfigRing.pderiv i (K s)) +
          (2 * (lam i - s i)) • ConfigRing.pderiv i (K (s + Pi.single i 1))) +
        ∑ r ∈ (multiIdxLeCoord s).erase 0, (∏ i, invFact R (r i)) •
          ((CommDerivFamily.configRing n R).iterMulti r (potential c) * K (s - r)) := fun s => by
    have h1 : mulPrimed (potential c) (pairFunction K) (fun i => (s i : ℤ)) =
        ∑ r ∈ multiIdxLeCoord s, (∏ i, invFact R (r i)) •
          ((CommDerivFamily.configRing n R).iterMulti r (potential c) * K (s - r)) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr' := mem_multiIdxLeCoord.mp hr
      rw [← pairFunction_natCast K (s - r)]
      refine congrArg (fun x => _ • (_ * pairFunction K x)) (funext fun i => ?_)
      rw [Pi.sub_apply, Nat.cast_sub (hr' i)]
    have h0 : (0 : Fin n → ℕ) ∈ multiIdxLeCoord s := mem_multiIdxLeCoord.mpr fun i => Nat.zero_le _
    have h2 : ∀ i, pairFunction K ((fun i => (s i : ℤ)) + Pi.single i 1) = K (s + Pi.single i 1) := fun i => by
      rw [← pairFunction_natCast K]
      refine congrArg _ (funext fun j => ?_)
      by_cases hj : j = i
      · subst hj; simp
      · simp [Pi.single_eq_of_ne hj]
    rw [hamiltonianUnprimed_sub_apply, h1, pairFunction_natCast, ← Finset.add_sum_erase _ _ h0,
      CommDerivFamily.iterMulti_zero, show s - 0 = s from rfl,
      show ∏ i : Fin n, invFact R ((0 : Fin n → ℕ) i) = 1 from Finset.prod_eq_one fun i _ => by simp [invFact],
        one_smul,
      ← add_assoc, sub_add_cancel]
    refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)
    rw [h2, Int.cast_natCast]
  -- the equation at an index with `sᵢ = -1`
  have hneg : ∀ (s : Fin n → ℤ) (i : Fin n), s i < 0 → hamiltonianUnprimed e c lam (pairFunction K) s -
      hamiltonianPrimed e c lam (pairFunction K) s =
        e i • (2 * (lam i - s i)) • ConfigRing.pderiv i (pairFunction K (s + Pi.single i 1)) := fun s i hi => by
    have h1 : pairFunction K s = 0 := pairFunction_eq_zero K hi
    have h2 : mulPrimed (potential c) (pairFunction K) s = 0 := Finset.sum_eq_zero fun r _ => by
      rw [pairFunction_eq_zero K (i := i) (by omega), mul_zero, smul_zero]
    rw [hamiltonianUnprimed_sub_apply, h1, h2, mul_zero, sub_zero, add_zero, Finset.sum_eq_single i]
    · rw [map_zero, map_zero, zero_add]
    · intro j _ hj
      rw [pairFunction_eq_zero K (s := s + Pi.single j 1) (i := i) (by simpa [Pi.single_eq_of_ne hj.symm] using hi),
        map_zero, map_zero, smul_zero, add_zero, smul_zero]
    · exact fun h => absurd (Finset.mem_univ i) h
  constructor
  · intro h
    refine ⟨fun s => by rw [← hnat, sub_eq_zero]; exact congrFun h _, fun s i hs => ?_⟩
    -- the index `s - 1ᵢ`
    have h1 := hneg ((fun j => (s j : ℤ)) - Pi.single i 1) i (by simp [hs])
    rw [show hamiltonianUnprimed e c lam (pairFunction K) = hamiltonianPrimed e c lam (pairFunction K) from h, sub_self,
      sub_add_cancel, pairFunction_natCast, Pi.sub_apply, Pi.single_eq_same, hs,
      show (2 * (lam i - (((0 : ℕ) : ℤ) - 1 : ℤ) : R)) = 2 * (1 + lam i) by push_cast; ring, smul_comm] at h1
    have h2 : IsUnit (2 : R) := by exact_mod_cast isUnit_natCast_of_pos (R := R) one_le_two
    exact ((h2.mul (hl i)).smul_eq_zero).mp h1.symm
  · rintro ⟨h1, h2⟩
    refine funext fun s => sub_eq_zero.mp ?_
    by_cases hs : ∀ i, 0 ≤ s i
    · obtain ⟨t, rfl⟩ : ∃ t : Fin n → ℕ, s = fun i => (t i : ℤ) :=
        ⟨fun i => (s i).toNat, funext fun i => (Int.toNat_of_nonneg (hs i)).symm⟩
      rw [hnat, h1]
    · push Not at hs
      obtain ⟨i, hi⟩ := hs
      rw [hneg s i hi]
      by_cases h3 : ∀ j, 0 ≤ (s + Pi.single i 1 : Fin n → ℤ) j
      · obtain ⟨t, ht⟩ : ∃ t : Fin n → ℕ, s + Pi.single i 1 = fun i => (t i : ℤ) :=
          ⟨fun j => ((s + Pi.single i 1 : Fin n → ℤ) j).toNat, funext fun j => (Int.toNat_of_nonneg (h3 j)).symm⟩
        have h4 : t i = 0 := by
          have h5 := congrFun ht i
          rw [Pi.add_apply, Pi.single_eq_same] at h5
          omega
        rw [ht, pairFunction_natCast, smul_comm, h2 t i h4, smul_zero]
      · push Not at h3
        obtain ⟨j, hj⟩ := h3
        rw [pairFunction_eq_zero K hj, map_zero, smul_zero, smul_zero]

/-! ### The operator with a given kernel -/

/-- **Kernels.** Let `G(x, x') = ∏ᵢ (x'ᵢ - xᵢ)^{-1-λᵢ} ∑ₛ Kₛ(x) ∏ᵢ (x'ᵢ - xᵢ)^{sᵢ}`. The integral operator with the
kernel `G` is, up to a constant, the operator `∑ₛ [λ]ₛ Kₛ(x) ∏ᵢ ∂ᵢ^{λᵢ-sᵢ}`, because `∂^{λ-s}` has the kernel
`(x'-x)^{s-1-λ}/[λ]ₛ`, up to a constant that does not depend on `s`. **This operator commutes with the Calogero
Hamiltonian if and only if `H_x G = H_{x'} G`.** The numbers `1 + λᵢ` must be different from `0, 1, 2, …`. -/
theorem commutesWith_ofFam_iff {e : Fin n → R} {c : Fin n → Fin n → R} {lam : Fin n → R}
    (h0 : ∀ i (m : ℕ), IsUnit (1 + lam i - m)) {K : (Fin n → ℕ) → ConfigRing n R} :
    CommutesWith (hamiltonian e c) lam (ofFam fun s => multiDescPoch lam s • K s) ↔ IsPairSolution e c lam K := by
  rw [commutesWith_hamiltonian_iff (nonPos_ofFam _), isPairSolution_iff fun i => by simpa using h0 i 0]
  simp only [coeffFam_ofFam]
  refine and_congr (forall_congr' fun s => ?_) (forall_congr' fun s => forall_congr' fun i =>
    imp_congr_right fun _ => ?_)
  · refine Iff.trans (iff_of_eq (congrArg (· = 0) ?_)) (isUnit_multiDescPoch h0 s).smul_eq_zero
    rw [smul_add, Finset.smul_sum, Finset.smul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun r hr => ?_)
    · rw [multiDescPoch_add_single, map_smul, map_smul, map_smul, two_mul]
      module
    · have hr' := mem_multiIdxLeCoord.mp (Finset.mem_of_mem_erase hr)
      rw [smul_mul_assoc, smul_smul, multiGenChooseVec_mul_multiDescPoch lam hr', smul_smul, mul_comm (K (s - r)),
        mul_comm (∏ i, _)]
  · rw [map_smul, smul_comm, (isUnit_multiDescPoch h0 s).smul_eq_zero]

/-! ### Normalized functions of pairs of points -/

/-- **Normalized functions of pairs of points.** The function `∏ᵢ (x'ᵢ - xᵢ)^{-1-λᵢ} ∑ₛ Kₛ(x) ∏ᵢ (x'ᵢ - xᵢ)^{sᵢ}` is
normalized if `K₀ = 1`, and `Kₛ` is a homogeneous polynomial of degree `s₁ + ⋯ + sₙ` in the inverse differences
`1/(xᵢ - xⱼ)`. -/
structure IsNormalizedPair (K : (Fin n → ℕ) → ConfigRing n R) : Prop where
  /-- The leading coefficient is one. -/
  leading : K 0 = 1
  /-- The coefficients are homogeneous polynomials in the inverse differences. -/
  mem : ∀ s, K s ∈ invSpan R n ^ natWeight s

omit [Algebra ℚ R] in
/-- The operator with a normalized kernel is normalized. -/
theorem IsNormalizedPair.isNormalized {K : (Fin n → ℕ) → ConfigRing n R} (h : IsNormalizedPair K) (lam : Fin n → R) :
    IsNormalized (ofFam fun s => multiDescPoch lam s • K s) where
  nonPos := nonPos_ofFam _
  leading := by rw [coeffFam_ofFam, multiDescPoch_zero, one_smul, h.leading]
  mem s := by rw [coeffFam_ofFam]; exact Submodule.smul_mem _ _ (h.mem s)

/-- **Uniqueness.** At most one normalized function of `n` pairs of points with the exponents `λ₁, …, λₙ` solves the
equation `H_x G = H_{x'} G`, if all `eᵢ` are invertible and the numbers `1 + λᵢ` are different from `0, 1, 2, …`. -/
theorem eq_of_isPairSolution {e lam : Fin n → R} {c : Fin n → Fin n → R} (he : ∀ i, IsUnit (e i))
    (h0 : ∀ i (m : ℕ), IsUnit (1 + lam i - m)) {K K' : (Fin n → ℕ) → ConfigRing n R} (hK : IsNormalizedPair K)
    (hK' : IsNormalizedPair K') (h : IsPairSolution e c lam K) (h' : IsPairSolution e c lam K') : K = K' := by
  have h1 := eq_of_commutesWith he (hK.isNormalized lam) (hK'.isNormalized lam) ((commutesWith_ofFam_iff h0).mpr h)
    ((commutesWith_ofFam_iff h0).mpr h')
  refine funext fun s => (isUnit_multiDescPoch h0 s).smul_left_cancel.mp ?_
  have h2 := congrArg (fun A => coeffFam A s) h1
  simpa only [coeffFam_ofFam] using h2

end VertexAlgebraTools.Calogero
