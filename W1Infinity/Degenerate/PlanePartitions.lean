module

public import W1Infinity.Boxes.DegenerateModules
public import W1Infinity.Degenerate.HighestWeights

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Degenerate fields and plane partitions with one box at infinity

Let `ε₂/ε₁` be irrational. The irreducible modules of `W_{1+∞}` that belong to three asymptotic Young diagrams have
bases labelled by plane partitions (`W1Infinity.Boxes.DegenerateModules`). This file shows that the modules with one
box at infinity are the irreducible modules of the degenerate fields `φ⁻`.

* `psiSeries_oneCell`: the function of one box at infinity in the direction `k` is
  `ψ(u) = (u + σ₃ψ)(u + εₖ)/((u - εᵢ)(u - εⱼ))`, where `i`, `j` are the two other directions. This is (4.12) of Gaiotto
  and Rapčák, arXiv:2012.04118, and the case of one box of (5.42) in Procházka, arXiv:1512.07178.
* `IsEndVector.highestPsi_eq_legsSeq`: it is the function of the vector `φ⁻(0)|0⟩`, if the degenerate field `φ⁻` has the
  kind `k`.
* `IsEndVector.exists_basis`: so an irreducible module that contains this vector has a basis labelled by the plane
  partitions with one box at infinity in the direction `k` that contain no box `b` outside of the leg with
  `σ₃ψ + h_b = 0`. Here `h_b = b₁ε₁ + b₂ε₂ + b₃ε₃`, and the first box is `(0,0,0)`. At generic levels there is no such
  box, and all plane partitions with this leg occur.

The irreducible module of the field `φ⁺` of the kind `k` is the conjugate one. This is the same space, with the action
composed with the duality automorphism (`IsEndVector.dual`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Degenerate

open W1Inf
open PowerSeries (C X)

/-! ### One cell -/

/-- The Young diagram with one cell. -/
def oneCell : YoungDiagram where
  cells := {(0, 0)}
  isLowerSet a b hab ha := by
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha ⊢
    subst ha
    exact le_antisymm hab bot_le

/-- The leg of one box in the direction `k` is one row. It starts at the box `0`. -/
theorem legsRows_oneCell (k : Fin 3) : legsRows (oneLeg k oneCell) = {(k, 0)} := by
  have h1 : (⊥ : YoungDiagram).colLen 0 = 0 := by
    by_contra h
    exact YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero h))
  have h2 : (⊥ : YoungDiagram).rowLen 0 = 0 := by
    by_contra h
    exact YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h))
  have h3 : oneCell.cells = {(0, 0)} := rfl
  have h4 : (![0, 0, 0] : Box) = 0 := by
    funext i
    fin_cases i <;> rfl
  fin_cases k <;> simp [legsRows, oneLeg, h1, h2, h3, h4]

section Legs

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ : K}

omit [Algebra ℚ K] in
/-- **The function of one box at infinity** in the direction `k`:
`(1 - εᵢy)(1 - εⱼy) ψ(1/y) = (1 + σ₃ψy)(1 + εₖy)`, where `i`, `j` are the two other directions. -/
theorem psiSeries_oneCell (hσ : sigma₃ ε₁ ε₂ ≠ 0) (ψ : K) (k : Fin 3) :
    (1 - C (![ε₁, ε₂, eps₃ ε₁ ε₂] (k + 1)) * X) * (1 - C (![ε₁, ε₂, eps₃ ε₁ ε₂] (k + 2)) * X) *
        Yangian.psiSeries (sigma₃ ε₁ ε₂) (legsSeq ε₁ ε₂ ψ (oneLeg k oneCell)) =
      (1 + C (sigma₃ ε₁ ε₂ * ψ) * X) * (1 + C (![ε₁, ε₂, eps₃ ε₁ ε₂] k) * X) := by
  have h0 : boxWeight ε₁ ε₂ 0 = 0 := boxWeight_zero _ _
  have hz : boxWeight ε₁ ε₂ (0 + (1 - Pi.single k 1)) = -![ε₁, ε₂, eps₃ ε₁ ε₂] k := by
    fin_cases k <;> simp [boxWeight, eps₃] <;> ring
  have hp : ∀ l : Fin 3, boxWeight ε₁ ε₂ (0 + Pi.single l 1) = ![ε₁, ε₂, eps₃ ε₁ ε₂] l := fun l => by
    fin_cases l <;> simp [boxWeight]
  rw [legsSeq, legsRows_oneCell, psiSeries_divisorSeq hσ, BoxSet.rowZeros, BoxSet.rowPoles]
  simp only [Multiset.singleton_bind, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton, h0, hz, hp]
  have e := fun c : K => Yangian.one_sub_mul_invOneSub c
  generalize ![ε₁, ε₂, eps₃ ε₁ ε₂] (k + 1) = a at *
  generalize ![ε₁, ε₂, eps₃ ε₁ ε₂] (k + 2) = b at *
  generalize ![ε₁, ε₂, eps₃ ε₁ ε₂] k = c at *
  rw [map_neg]
  linear_combination ((1 + C (sigma₃ ε₁ ε₂ * ψ) * X) * (1 + C c * X)) *
    (e 0 * (((1 - C a * X) * Yangian.invOneSub a) * ((1 - C b * X) * Yangian.invOneSub b)) +
      e a * ((1 - C b * X) * Yangian.invOneSub b) + e b)

variable {M : Type*} [AddCommGroup M] [Module K M] [VertexModule K (W1Inf K ε₁ ε₂ ψ) M] {ε' : K} {w : M} {ω : ℕ → K}

/-- **Degenerate fields create a leg.** Let `ε₂/ε₁` be irrational. The vector `φ⁻(0)|0⟩` of a degenerate field of the
kind `k`, `w` in the theorem, has the weights of the irreducible module with one box at infinity in the direction `k`.
-/
theorem IsEndVector.highestPsi_eq_legsSeq (hε : LinearIndependent ℚ ![ε₁, ε₂]) {k : Fin 3}
    (hk : ε' * ![ε₁, ε₂, eps₃ ε₁ ε₂] k = 1)
    (h : IsEndVector ε₁ ε₂ ψ (![ε₁, ε₂, eps₃ ε₁ ε₂] k) ε' (-ε') w) (hw : w ≠ 0) (hv : IsHighestWeight ε₁ ε₂ ψ M ω w) :
    highestPsi ε₁ ε₂ ψ ω = legsSeq ε₁ ε₂ ψ (oneLeg k oneCell) := by
  have hσ := sigma₃_ne_zero_of_independent hε
  refine Yangian.psiSeries_injective hσ ?_
  have h1 := h.psiSeries_left hk hw hv
  have h2 := psiSeries_oneCell hσ ψ k
  have e1 : ![ε₁, ε₂, eps₃ ε₁ ε₂] (k + 1) + ![ε₁, ε₂, eps₃ ε₁ ε₂] (k + 2) = -![ε₁, ε₂, eps₃ ε₁ ε₂] k := by
    fin_cases k <;> simp [eps₃] <;> ring
  have e2 : ![ε₁, ε₂, eps₃ ε₁ ε₂] (k + 1) * ![ε₁, ε₂, eps₃ ε₁ ε₂] (k + 2) * ![ε₁, ε₂, eps₃ ε₁ ε₂] k =
      sigma₃ ε₁ ε₂ := by
    fin_cases k <;> simp [sigma₃] <;> ring
  generalize ![ε₁, ε₂, eps₃ ε₁ ε₂] (k + 1) = a at *
  generalize ![ε₁, ε₂, eps₃ ε₁ ε₂] (k + 2) = b at *
  generalize ![ε₁, ε₂, eps₃ ε₁ ε₂] k = c at *
  have h3 : (1 - C a * X) * (1 - C b * X) = 1 + C c * X + C (sigma₃ ε₁ ε₂ * ε') * X ^ 2 := by
    have e3 : sigma₃ ε₁ ε₂ * ε' = a * b := by linear_combination (-ε') * e2 + a * b * hk
    have e4 : c = -(a + b) := by linear_combination e1
    rw [e3, e4, map_neg, map_add, map_mul]
    ring
  rw [h3] at h2
  refine mul_left_cancel₀ (fun h0 => ?_) (h1.trans h2.symm)
  simpa using congrArg PowerSeries.constantCoeff h0

/-- **The basis of plane partitions.** Let `ε₂/ε₁` be irrational, and let `M` be an irreducible module that contains
the vector `w ≠ 0` of a degenerate field `φ⁻` of the kind `k`. Then `M` has a basis `x_T`. The label `T` is a finite
set of boxes outside of the leg of one box in the direction `k`, such that `T` and the leg together are a plane
partition, and that `T` contains no box `b` with `σ₃ψ + h_b = 0`. The vectors `x_T` are joint eigenvectors of the
`ψ_n`, and `x_∅ = w`. By `exists_basis_legs` the operators `e_j` add a box and the `f_j` remove one. -/
theorem IsEndVector.exists_basis (hε : LinearIndependent ℚ ![ε₁, ε₂]) {k : Fin 3}
    (hk : ε' * ![ε₁, ε₂, eps₃ ε₁ ε₂] k = 1) (hM : VertexModule.IsIrreducible K (W1Inf K ε₁ ε₂ ψ) M)
    (h : IsEndVector ε₁ ε₂ ψ (![ε₁, ε₂, eps₃ ε₁ ε₂] k) ε' (-ε') w) (hw : w ≠ 0) :
    ∃ x : Module.Basis (SkewStates (legs (oneLeg k oneCell)) ε₁ ε₂ ψ) K M, (∀ hT, x ⟨∅, hT⟩ = w) ∧
      ∀ T n, yangianPsi ε₁ ε₂ ψ M n (x T) =
        Yangian.boxPsi ε₁ ε₂ (legsSeq ε₁ ε₂ ψ (oneLeg k oneCell)) (T.1.weights ε₁ ε₂) n • x T := by
  obtain ⟨ω, hv⟩ := h.exists_isHighestWeight
  obtain ⟨x, -, -, h1, h2, -⟩ := exists_basis_legs hε hM hv hw (h.highestPsi_eq_legsSeq hε hk hw hv)
  exact ⟨x, h1, h2⟩

end Legs

end W1Infinity.Degenerate
