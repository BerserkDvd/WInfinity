module

public import W1Infinity.Foundation.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gradings and conformal vectors
-/

@[expose] public section

noncomputable section

open scoped Polynomial
open W1Infinity.Algebra

namespace W1Infinity.VOA

section ZGradedAndConformal

variable (𝕜 : Type*) [CommRing 𝕜] [Algebra ℚ 𝕜]

/-- A $\mathbb{Z}$-graded vertex (super)algebra, in the convention of Gaiotto, Rapčák and Zhou, arXiv:2309.16929v3,
Appendix E: `deg |0⟩ = 0`, `deg T = -1`, `deg (a_{(n)} b) = deg a + deg b + n + 1`. The conformal weight is `-deg`. -/
class ZGradedVA (V : Type*) [AddCommGroup V] [Module 𝕜 V] [VertexSuperAlgebra 𝕜 V] where
  /-- Projection onto the degree-`d` homogeneous component `V_d`. -/
  gradeProj : ℤ → (V →ₗ[𝕜] V)
  /-- Idempotence and orthogonality of degree projections. -/
  gradeProj_comp : ∀ (d₁ d₂ : ℤ) (a : V),
    gradeProj d₁ (gradeProj d₂ a) = if d₁ = d₂ then gradeProj d₁ a else 0
  /-- Every vector is a finite sum of its homogeneous components. -/
  grade_decomp : ∀ a : V, ∃ S : Finset ℤ,
    (∀ d : ℤ, d ∉ S → gradeProj d a = 0) ∧ a = ∑ d ∈ S, gradeProj d a
  /-- Degree grading is compatible with parity projections. -/
  gradeProj_proj : ∀ (d : ℤ) (p : Parity) (a : V),
    gradeProj d (VertexSuperAlgebra.proj (𝕜 := 𝕜) p a) =
      VertexSuperAlgebra.proj (𝕜 := 𝕜) p (gradeProj d a)
  /-- `deg |0⟩ = 0`. -/
  grade_vac : gradeProj 0 (VertexSuperAlgebra.vac (𝕜 := 𝕜)) = VertexSuperAlgebra.vac (𝕜 := 𝕜)
  /-- `deg T = -1`: `T` maps `V_d` into `V_{d - 1}`. -/
  grade_T : ∀ (d : ℤ) (a : V),
    gradeProj (d - 1) (VertexSuperAlgebra.T (𝕜 := 𝕜) (gradeProj d a)) =
      VertexSuperAlgebra.T (𝕜 := 𝕜) (gradeProj d a)
  /-- `deg (a_{(n)} b) = deg a + deg b + n + 1`. -/
  grade_prod : ∀ (d₁ d₂ n : ℤ) (a b : V),
    gradeProj (d₁ + d₂ + n + 1)
      (VertexSuperAlgebra.prod (𝕜 := 𝕜) n (gradeProj d₁ a) (gradeProj d₂ b)) =
    VertexSuperAlgebra.prod (𝕜 := 𝕜) n (gradeProj d₁ a) (gradeProj d₂ b)

/-- The conformal weight `Δ = -d` of a vector of degree `d` in the convention of `ZGradedVA`. -/
def conformalWeight (d : ℤ) : ℤ := -d

@[simp]
theorem conformalWeight_T (d : ℤ) : conformalWeight (d - 1) = conformalWeight d + 1 := by
  simp [conformalWeight]; omega

@[simp]
theorem conformalWeight_prod (d₁ d₂ n : ℤ) :
    conformalWeight (d₁ + d₂ + n + 1) = conformalWeight d₁ + conformalWeight d₂ - n - 1 := by
  simp [conformalWeight]; omega

/-- A **conformal vector** `ω ∈ V` of central charge `c : 𝕜`: its modes $L_n := \omega_{(n+1)}$ satisfy $L_{-1} = T$ and
the Virasoro OPE. That $L_0$ is diagonalizable is not required, see `WeightGrading.IsCompatible` for this. -/
structure VirasoroElement (V : Type*) [AddCommGroup V] [Module 𝕜 V] [VertexSuperAlgebra 𝕜 V] where
  /-- Conformal vector `ω` (stress-energy tensor `L(z) = Y(ω, z) = ∑_n L_n z^{-n-2}`). -/
  omega : V
  /-- Central charge `c`. -/
  centralCharge : 𝕜
  /-- `ω` is even. -/
  omega_even : VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even omega = omega
  /-- `L_{-1} = ω_{(0)} = T`. -/
  L_neg_one_eq_T : ∀ a : V, VertexSuperAlgebra.prod (𝕜 := 𝕜) 0 omega a = VertexSuperAlgebra.T (𝕜 := 𝕜) a
  /-- `ω_{(0)} ω = T ω`. -/
  omega_zero : VertexSuperAlgebra.prod (𝕜 := 𝕜) 0 omega omega = VertexSuperAlgebra.T (𝕜 := 𝕜) omega
  /-- `ω_{(1)} ω = 2 ω`. -/
  omega_one : VertexSuperAlgebra.prod (𝕜 := 𝕜) 1 omega omega = (2 : 𝕜) • omega
  /-- `ω_{(2)} ω = 0`. -/
  omega_two : VertexSuperAlgebra.prod (𝕜 := 𝕜) 2 omega omega = 0
  /-- `ω_{(3)} ω = (c / 2) |0⟩`. -/
  omega_three : VertexSuperAlgebra.prod (𝕜 := 𝕜) 3 omega omega =
    (algebraMap ℚ 𝕜 (1 / 2 : ℚ) * centralCharge) • VertexSuperAlgebra.vac (𝕜 := 𝕜)
  /-- `ω_{(n)} ω = 0` for all `n ≥ 4`. -/
  omega_ge_four : ∀ n : ℤ, 4 ≤ n → VertexSuperAlgebra.prod (𝕜 := 𝕜) n omega omega = 0

/-- A **conformal vertex (super)algebra**: a `VertexSuperAlgebra` with a conformal vector as in `VirasoroElement`. -/
class ConformalVA (V : Type*) [AddCommGroup V] [Module 𝕜 V] [VertexSuperAlgebra 𝕜 V] where
  vir : VirasoroElement 𝕜 V

namespace VirasoroElement

variable {𝕜} {V : Type*} [AddCommGroup V] [Module 𝕜 V] [VertexSuperAlgebra 𝕜 V]

/-- The $n$-th Virasoro mode $L_n := \omega_{(n+1)} : V \to V$. -/
def mode (vir : VirasoroElement 𝕜 V) (n : ℤ) : V →ₗ[𝕜] V :=
  VertexSuperAlgebra.prod (𝕜 := 𝕜) (n + 1) vir.omega

/-- **Virasoro Commutation Relations**:
$$[L_m, L_n] = (m - n) L_{m+n} + \frac{m(m^2 - 1)}{12} \delta_{m+n, 0}\, c \cdot \mathrm{id}.$$ -/
theorem virasoro_comm (vir : VirasoroElement 𝕜 V) (m n : ℤ) (v : V) :
    vir.mode m (vir.mode n v) - vir.mode n (vir.mode m v) =
      ((m - n : ℤ) : 𝕜) • vir.mode (m + n) v +
        if m + n = 0 then
          (algebraMap ℚ 𝕜 (1 / 12 : ℚ) * (m : 𝕜) * ((m : 𝕜) ^ 2 - 1) * vir.centralCharge) • v
        else 0 := by
  have hc := VertexSuperAlgebra.borcherds_comm (𝕜 := 𝕜) v (m + 1) (n + 1)
    vir.omega_even vir.omega_even
  simp only [Parity.koszulSign_even_left, one_smul] at hc
  change VertexSuperAlgebra.prod (𝕜 := 𝕜) (m + 1) vir.omega
      (VertexSuperAlgebra.prod (𝕜 := 𝕜) (n + 1) vir.omega v) -
    VertexSuperAlgebra.prod (𝕜 := 𝕜) (n + 1) vir.omega
      (VertexSuperAlgebra.prod (𝕜 := 𝕜) (m + 1) vir.omega v) = _
  rw [hc]
  rw [finiteSum_eq_sum_range (N := 4) (fun j hj => by
    rw [vir.omega_ge_four (j : ℤ) (by omega), map_zero, LinearMap.zero_apply, smul_zero])]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, genChoose_zero_right, genChoose_one_right,
    one_smul, vir.omega_zero, vir.omega_one, vir.omega_two, vir.omega_three,
    map_zero, LinearMap.zero_apply, smul_zero, add_zero, sub_zero]
  rw [VertexSuperAlgebra.prod_T_left, map_smul, LinearMap.smul_apply, smul_smul, map_smul,
    LinearMap.smul_apply, smul_smul]
  have hidx0 : m + 1 + (n + 1) - 1 = m + n + 1 := by omega
  have hidx1 : m + 1 + (n + 1) - 1 = m + n + 1 := by omega
  have hidx3 : m + 1 + (n + 1) - 3 = m + n - 1 := by omega
  rw [hidx0, hidx3]
  -- Combine `j = 0` and `j = 1` terms into `(m - n) L_{m+n} v`.
  have hlin : -((m + 1 + (n + 1) : ℤ) : 𝕜) •
        VertexSuperAlgebra.prod (𝕜 := 𝕜) (m + n + 1) vir.omega v +
      (((m + 1 : ℤ) : 𝕜) * 2) • VertexSuperAlgebra.prod (𝕜 := 𝕜) (m + n + 1) vir.omega v =
      ((m - n : ℤ) : 𝕜) • vir.mode (m + n) v := by
    rw [← add_smul]
    change _ • vir.mode (m + n) v = _
    congr 1
    push_cast; ring
  rw [hlin]
  congr 1
  -- Evaluate the `j = 3` central term.
  have hgc3 : genChoose ((m + 1 : ℤ) : 𝕜) 3 =
      algebraMap ℚ 𝕜 (1 / 6 : ℚ) * (m : 𝕜) * ((m : 𝕜) ^ 2 - 1) := by
    rw [genChoose, ← descPoch_eq_eval_descPochhammer, Algebra.invFact]
    simp only [descPoch_succ, descPoch_zero]
    rw [show ((3 : ℕ).factorial : ℚ)⁻¹ = (1 / 6 : ℚ) by norm_num [Nat.factorial]]
    push_cast; ring
  by_cases hmn : m + n = 0
  · simp only [hmn, ↓reduceIte]
    rw [zero_sub, VertexSuperAlgebra.vac_neg_one, hgc3]
    congr 1
    have h12 : algebraMap ℚ 𝕜 (1 / 6 : ℚ) * algebraMap ℚ 𝕜 (1 / 2 : ℚ) =
        algebraMap ℚ 𝕜 (1 / 12 : ℚ) := by
      rw [← map_mul]; norm_num
    calc algebraMap ℚ 𝕜 (1 / 6 : ℚ) * (m : 𝕜) * ((m : 𝕜) ^ 2 - 1) *
          (algebraMap ℚ 𝕜 (1 / 2 : ℚ) * vir.centralCharge)
        = (algebraMap ℚ 𝕜 (1 / 6 : ℚ) * algebraMap ℚ 𝕜 (1 / 2 : ℚ)) *
            (m : 𝕜) * ((m : 𝕜) ^ 2 - 1) * vir.centralCharge := by ring
      _ = algebraMap ℚ 𝕜 (1 / 12 : ℚ) * (m : 𝕜) * ((m : 𝕜) ^ 2 - 1) * vir.centralCharge := by
          rw [h12]
  · rw [ite_eq_right hmn, VertexSuperAlgebra.vac_prod_ne (m + n - 1) v (by omega), smul_zero]

end VirasoroElement

end ZGradedAndConformal

end W1Infinity.VOA
