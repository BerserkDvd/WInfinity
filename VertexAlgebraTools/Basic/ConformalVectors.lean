module

public import VertexAlgebraTools.Basic.Definition
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gradings and conformal vectors

This file defines two structures on a vertex superalgebra `V` over a commutative `ℚ`-algebra `𝕜`: a conformal vector,
and a grading by integers. Neither of them is part of the definition of a vertex superalgebra in
`VertexAlgebraTools.Basic.Definition`.

* `VirasoroElement 𝕜 V`: a conformal vector `ω` with a central charge `c ∈ 𝕜`. The conditions are that `ω` is even, that
  `ω₍₀₎a = Ta` for all `a ∈ V`, and that the products of `ω` with itself are those of a stress tensor: `ω₍₁₎ω = 2ω`,
  `ω₍₂₎ω = 0`, `ω₍₃₎ω = (c/2)|0⟩`, and `ω₍ₙ₎ω = 0` for `n ≥ 4`.
* `VirasoroElement.mode`: the modes `Lₙ = ω₍ₙ₊₁₎` on `V`. In particular `L₋₁ = T`.
* `VirasoroElement.virasoro_comm`: these modes satisfy the commutation relations of the Virasoro algebra,
  `[Lₘ, Lₙ] = (m - n) L_{m+n} + δ_{m+n,0} (m³ - m)/12 · c`.
* `ConformalVA 𝕜 V`: the class of the vertex superalgebras with a chosen conformal vector.
* `ZGradedVA 𝕜 V`: a grading by integers, given by the projections to the spaces of fixed degree. Every vector is a
  finite sum of its components, and the projections commute with the projections to the even and the odd part. In the
  convention of Gaiotto, Rapčák and Zhou, arXiv:2309.16929v3, Appendix E, the vacuum has degree `0`, the operator `T`
  lowers the degree by one, and `a₍ₙ₎b` has the degree `deg a + deg b + n + 1`. The conformal weight is minus the degree
  (`conformalWeight`).

The commutation relations follow from the commutator formula for modes (`borcherds_comm` in
`VertexAlgebraTools.Basic.Definition`), in which only the products `ω₍ⱼ₎ω` with `0 ≤ j ≤ 3` contribute.

The definition of a conformal vector does not require that `L₀` is diagonalizable, and it assumes no relation to a
grading. Gradings by conformal weight that are compatible with a conformal vector are in
`VertexAlgebraTools.Conformal.Gradings`.

*Source.* The conditions on the products in `VirasoroElement` are (2.2.11) and (2.2.12) of H. Li, arXiv:hep-th/9406185.
-/

@[expose] public section

noncomputable section

open scoped Polynomial

namespace VertexAlgebraTools

section ZGradedAndConformal

variable (𝕜 : Type*) [CommRing 𝕜] [Algebra ℚ 𝕜]

/-- A grading of a vertex superalgebra by integers, in the convention of Gaiotto, Rapčák and Zhou, arXiv:2309.16929v3,
Appendix E: the vacuum has degree `0`, the operator `T` lowers the degree by one, and `a₍ₙ₎b` has the degree
`deg a + deg b + n + 1`. The grading is given by the projections `gradeProj d` to the vectors of degree `d`. They
commute with the projections to the even and the odd part, and every vector is a finite sum of its components. The
conformal weight is minus the degree (`conformalWeight`). The corresponding grading by the conformal weight, in the
form of the structure `WeightGrading`, is `WeightGrading.ofZGraded`. -/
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
  /-- The vacuum has the degree `0`. -/
  grade_vac : gradeProj 0 (VertexSuperAlgebra.vac (𝕜 := 𝕜)) = VertexSuperAlgebra.vac (𝕜 := 𝕜)
  /-- The operator `T` lowers the degree by one: if `a` has the degree `d`, then `Ta` has the degree `d - 1`. -/
  grade_T : ∀ (d : ℤ) (a : V),
    gradeProj (d - 1) (VertexSuperAlgebra.T (𝕜 := 𝕜) (gradeProj d a)) =
      VertexSuperAlgebra.T (𝕜 := 𝕜) (gradeProj d a)
  /-- If `a` has the degree `d₁` and `b` has the degree `d₂`, then `a₍ₙ₎b` has the degree `d₁ + d₂ + n + 1`. -/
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

/-- A conformal vector of a vertex superalgebra: an even vector `ω` with a central charge `c ∈ 𝕜` such that `ω₍₀₎a = Ta`
for all vectors `a`, `ω₍₁₎ω = 2ω`, `ω₍₂₎ω = 0`, `ω₍₃₎ω = (c/2)|0⟩`, and `ω₍ₙ₎ω = 0` for `n ≥ 4`. Its modes
`Lₙ = ω₍ₙ₊₁₎` (`VirasoroElement.mode`) satisfy the relations of the Virasoro algebra
(`VirasoroElement.virasoro_comm`). The definition does not require that `L₀` is diagonalizable; see
`WeightGrading.IsCompatible` for this. -/
structure VirasoroElement (V : Type*) [AddCommGroup V] [Module 𝕜 V] [VertexSuperAlgebra 𝕜 V] where
  /-- The conformal vector `ω`. Its field is the stress tensor `Y(ω,z) = ∑ₙ Lₙ z^{-n-2}`. -/
  omega : V
  /-- Central charge `c`. -/
  centralCharge : 𝕜
  /-- `ω` is even. -/
  omega_even : VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even omega = omega
  /-- The operator `L₋₁ = ω₍₀₎` is the translation operator: `ω₍₀₎a = Ta` for all vectors `a`. -/
  L_neg_one_eq_T : ∀ a : V, VertexSuperAlgebra.prod (𝕜 := 𝕜) 0 omega a = VertexSuperAlgebra.T (𝕜 := 𝕜) a
  /-- The product `ω₍₀₎ω` is `Tω`. This is the case `a = ω` of `L_neg_one_eq_T`. -/
  omega_zero : VertexSuperAlgebra.prod (𝕜 := 𝕜) 0 omega omega = VertexSuperAlgebra.T (𝕜 := 𝕜) omega
  /-- The product `ω₍₁₎ω` is `2ω`. -/
  omega_one : VertexSuperAlgebra.prod (𝕜 := 𝕜) 1 omega omega = (2 : 𝕜) • omega
  /-- The product `ω₍₂₎ω` is zero. -/
  omega_two : VertexSuperAlgebra.prod (𝕜 := 𝕜) 2 omega omega = 0
  /-- The product `ω₍₃₎ω` is `(c/2)|0⟩`, where `c` is the central charge. -/
  omega_three : VertexSuperAlgebra.prod (𝕜 := 𝕜) 3 omega omega =
    (algebraMap ℚ 𝕜 (1 / 2 : ℚ) * centralCharge) • VertexSuperAlgebra.vac (𝕜 := 𝕜)
  /-- The products `ω₍ₙ₎ω` with `n ≥ 4` are zero. -/
  omega_ge_four : ∀ n : ℤ, 4 ≤ n → VertexSuperAlgebra.prod (𝕜 := 𝕜) n omega omega = 0

/-- A conformal vertex superalgebra: a vertex superalgebra with a chosen conformal vector (`VirasoroElement`). -/
class ConformalVA (V : Type*) [AddCommGroup V] [Module 𝕜 V] [VertexSuperAlgebra 𝕜 V] where
  vir : VirasoroElement 𝕜 V

namespace VirasoroElement

variable {𝕜} {V : Type*} [AddCommGroup V] [Module 𝕜 V] [VertexSuperAlgebra 𝕜 V]

/-- The mode `Lₙ = ω₍ₙ₊₁₎` of a conformal vector `ω`, for every integer `n`, as a linear operator on the vertex
superalgebra. -/
def mode (vir : VirasoroElement 𝕜 V) (n : ℤ) : V →ₗ[𝕜] V :=
  VertexSuperAlgebra.prod (𝕜 := 𝕜) (n + 1) vir.omega

/-- The commutation relations of the Virasoro algebra for the modes of a conformal vector with the central charge `c`:
`[Lₘ, Lₙ] = (m-n) L_{m+n} + δ_{m+n,0} (m³-m)/12 · c` for all integers `m` and `n`, as operators on the vertex
superalgebra. -/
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
  -- The terms with `j = 0` and `j = 1` together are `(m - n) L_{m+n} v`.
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
  -- The term with `j = 3` contains the central charge. Its binomial coefficient is `C(m+1, 3) = (m³ - m)/6`.
  have hgc3 : genChoose ((m + 1 : ℤ) : 𝕜) 3 =
      algebraMap ℚ 𝕜 (1 / 6 : ℚ) * (m : 𝕜) * ((m : 𝕜) ^ 2 - 1) := by
    rw [genChoose, ← descPoch_eq_eval_descPochhammer, VertexAlgebraTools.invFact]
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

end VertexAlgebraTools
