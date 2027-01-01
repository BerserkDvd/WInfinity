module

public import W1Infinity.Yangian.Basis.Kernels
public import W1Infinity.Yangian.Modes.Action
public import VertexAlgebraTools.Algebra.PolynomialDerivatives
import W1Infinity.Yangian.HighestWeight.Existence
import W1Infinity.Yangian.Level.Levels
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.Algebra

/-!
# One vertex module tests all finite quotients

Choose independent eigenvalues on the normalized diagonal letters.
The resulting simple module detects membership in each lowering ideal
over the two-parameter polynomial ring.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.YangianCharts.FiniteTest

open VertexAlgebraTools W1Infinity.DoubleCurrent W1Infinity.DoubleCurrent.Parameters
open W1Infinity.DoubleCurrent.LoopShift W1Infinity.DoubleCurrent.LoopShift.Central
open GeneratingFunctions W1Infinity.Yangian W1Infinity.Yangian.AffineYangian W1Infinity.Yangian.Shifted
open W1Infinity.Yangian.Shifted.PBW

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "P" => Poly ℚ
local notation "a" => (MvPolynomial.X 0 : P)
local notation "b" => (MvPolynomial.X 1 : P)
local notation "s" => sigma₂ a b
local notation "p" => sigma₃ a b
local notation "Y" => AffineYangian (s) (p)

local notation "R" => Polynomial (P)

local notation "I" => ℕ × ℤ

variable (K : Type) [Field K] [Algebra ℚ K] [Algebra (R) K] [CharZero K]

local notation "g" => RingHom.comp (algebraMap (R) K) (Polynomial.C : P →+* R)
local notation "D" => -algebraMap (R) K Polynomial.X
local notation "F" => AffineYangian.specialize (g) (map_sigma₂ (g) a b) (map_sigma₃ (g) a b)

omit [Algebra (R) K] [CharZero K] in
private theorem normalize (k : ℕ) (w : K) :
    ((-1 : K)^k * ratInv K (k+1)) * ((-1 : K)^k * ((k+1 : ℕ) : K) * w) = w := by
  have h : (-1 : K)^k * (-1)^k = 1 := by rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  calc
    _ = ((-1 : K)^k * (-1)^k) * (((k+1 : ℕ) : K) * ratInv K (k+1)) * w := by ring
    _ = w := by rw [h, mul_ratInv K (Nat.succ_pos k), one_mul, one_mul]

private theorem detector_and_span {z : (I) → K} (hz : AlgebraicIndependent (R) z) :
    (Compatible target ∧ Separates target) ∧
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module K M)
      (_ : VertexModule K (W1Inf K ((g) a) ((g) b) (D)) M),
      ∀ (d : ℕ) (x : Y),
      (∀ v : M, lowerIdeal (sigma₂ ((g) a) ((g) b)) (sigma₃ ((g) a) ((g) b)) d ≤
        vectorIdeal (W1Inf.yangianAction ((g) a) ((g) b) (D) M) v →
        W1Inf.yangianAction ((g) a) ((g) b) (D) M ((F) x) v = 0) → x ∈ lowerIdeal (s) (p) d := by
  let w : ℕ → K
    | 0 => D
    | k+1 => (-1 : K)^k * ((k+1 : ℕ) : K) * z (k, k)
  obtain ⟨M, _, _, _, ω, v, _, hv, hω, hw⟩ :=
    W1Inf.exists_irreducible_of_psi (ε₁ := (g) a) (ε₂ := (g) b) (ψ := D) («p» := w) rfl
  let ρ := W1Inf.yangianAction ((g) a) ((g) b) (D) M
  have hc : ρ (psi _ _ 0) = algebraMap K _ (D) := by
    unfold ρ
    rw [W1Inf.yangianAction_psi, W1Inf.yangianPsi_zero]
    exact (Algebra.algebraMap_eq_smul_one _).symm
  have hf : ∀ j, ρ (f _ _ j) v = 0 := by
    intro j
    simp only [ρ, W1Inf.yangianAction_f, hω.yangianF_apply]
  have hh : ∀ k, ρ (diagonal _ _ k) v = z (k, k) • v := by
    intro k
    simp only [ρ, diagonal, map_smul, LinearMap.smul_apply, W1Inf.yangianAction_psi,
      hω.yangianPsi_apply, hw, smul_smul]
    exact congrArg (· • v) (normalize K k (z (k, k)))
  have hμ : ρ (ratHalf K • psi _ _ 2) v = (ratHalf K * w 2) • v := by
    simp only [ρ, map_smul, LinearMap.smul_apply, W1Inf.yangianAction_psi,
      hω.yangianPsi_apply, hw, smul_smul]
  refine ⟨?_, M, inferInstance, inferInstance, inferInstance, ?_⟩
  · have e := funext (kernel_eq (map_sigma₂ (g) a b) (map_sigma₃ (g) a b) ρ hc
      (linearIndependent_multiset_prod hz) hv hf hh hμ)
    rw [← e]
    exact ⟨compatible_kernel _ _ ρ hc, separates_kernel _ _ ρ hc (linearIndependent_multiset_prod hz) hv hf hh hμ⟩
  intro d x hx
  have h := kernel_eq (map_sigma₂ (g) a b) (map_sigma₃ (g) a b) ρ hc
    (linearIndependent_multiset_prod hz) hv hf hh hμ d
  obtain ⟨y, rfl⟩ := fromGluing_surjective x
  rw [← mem_target, ← h]
  exact hx

/-- A vertex module detecting all lowering ideals at once. -/
theorem exists_detector {z : (I) → K} (hz : AlgebraicIndependent (R) z) :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module K M)
      (_ : VertexModule K (W1Inf K ((g) a) ((g) b) (D)) M),
      ∀ (d : ℕ) (x : Y),
      (∀ v : M, lowerIdeal (sigma₂ ((g) a) ((g) b)) (sigma₃ ((g) a) ((g) b)) d ≤
        vectorIdeal (W1Inf.yangianAction ((g) a) ((g) b) (D) M) v →
        W1Inf.yangianAction ((g) a) ((g) b) (D) M ((F) x) v = 0) → x ∈ lowerIdeal (s) (p) d :=
  (detector_and_span K hz).2

/-- A choice of coefficient field and independent coordinates for the test. -/
theorem detecting_field :
    ∃ (E : Type) (_ : Field E) (_ : Algebra ℚ E) (_ : Algebra (R) E) (_ : CharZero E)
      (z : (I) → E), AlgebraicIndependent (R) z := by
  let B := MvPolynomial (I) (R)
  let E := FractionRing B
  have h := (MvPolynomial.algebraicIndependent_X (I) (R)).map'
    (f := IsScalarTower.toAlgHom (R) B E) (IsFractionRing.injective B E)
  exact ⟨E, inferInstance, inferInstance, inferInstance, algebraRat.charZero E, _, h⟩

/-- Before specialization the lowering ideal is spanned by exactly the words with sufficient depth. -/
theorem target_eq_deepSpan (d : ℕ) : target d = deepSpan d := by
  obtain ⟨E, _, _, _, _, _, h⟩ := detecting_field
  obtain ⟨u, v⟩ := (detector_and_span E h).1
  exact criterion_span target (fun _ => le_rfl) u v d

/-- The tests on the generic highest weight module detect every leading word. -/
theorem detects : Compatible target ∧ Separates target := by
  obtain ⟨E, _, _, _, _, _, h⟩ := detecting_field
  exact (detector_and_span E h).1

end W1Infinity.YangianCharts.FiniteTest
