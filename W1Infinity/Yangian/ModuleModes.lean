module

public import VertexAlgebraTools.Modules.Definition
public import W1Infinity.MiuraFields
public import W1Infinity.Spin3
public import W1Infinity.Yangian.Basic

import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The operators of the affine Yangian on modules of `W_{1+∞}`

For a module `M` of the vertex algebra `W1Inf R ε₁ ε₂ ψ` this file defines the conformal modes `J_n`, `L_n`, `V_n` of
the fields of spins one, two and three (`modeJ`, `modeL`, `modeV`), the modes `(t_s)_n` of the Miura fields
(`modeMiura`), the operator

`t = (V₀ + σ₃ ∑_{m ≥ 1} m J₋ₘJₘ - σ₃ψ L₀ + (σ₃/6) J₀²)/2`

(`yangianT`), and the generators `e_j`, `f_j`, `ψ_j` made from `t`, `e₀ = J₋₁` and `f₀ = -J₁` (`yangianE`, `yangianF`,
`yangianPsi`). The modes `(u_{s+1})_n` of the generators of `W_{1+∞}` are `modeGen s n`.

The operator `J₀` commutes with all modes (`lie_modeJ_zero_act`), and `[L₀, x₍ₘ₎] = (d - 1 - m) x₍ₘ₎` for a state `x` of
weight `d` (`lie_modeL_zero_act`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools VertexSuperAlgebra

/-- The modes of a vector form a smooth sequence of operators, also after a shift of the index. -/
theorem _root_.VertexAlgebraTools.VertexModule.smooth {R V M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V]
    [Module R V]
    [VertexAlgebra R V] [AddCommGroup M] [Module R M] [VertexModule R V M] (a : V) (c : ℤ) :
    VertexAlgebraTools.Smooth fun n => VertexModule.act (R := R) (M := M) (n + c) a := fun v => by
  obtain ⟨N, hN⟩ := VertexModule.truncation (R := R) a v
  exact ⟨(N - c).toNat, fun n hn => hN _ (by omega)⟩

namespace W1Inf

variable {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₂ ψ : R) (M : Type*) [AddCommGroup M] [Module R M]
  [VertexModule R (W1Inf R ε₁ ε₂ ψ) M]

/-- The conformal mode `J_n` of the current. -/
def modeJ (n : ℤ) : Module.End R M := VertexModule.act n (J ε₁ ε₂ ψ)

/-- The conformal mode `L_n` of the stress tensor. -/
def modeL (n : ℤ) : Module.End R M := VertexModule.act (n + 1) (stress ε₁ ε₂ ψ)

/-- The conformal mode `V_n` of the field of spin three. -/
def modeV (n : ℤ) : Module.End R M := VertexModule.act (n + 2) (spin3 ε₁ ε₂ ψ)

/-- The conformal mode `(t_s)_n` of the Miura field `t_s`, where `t₀ = 1` and `t_{s+1} = ε₁ε₂ u_{s+1}`. -/
def modeMiura (s : ℕ) (n : ℤ) : Module.End R M := VertexModule.act (n + s - 1) (tgen ε₁ ε₂ ψ s)

/-- The conformal mode `(u_{s+1})_n` of the generator `u_{s+1}`. -/
def modeGen (s : ℕ) (n : ℤ) : Module.End R M := VertexModule.act (n + s) (gen ε₁ ε₂ ψ s)

/-- The modes of the Miura field `t_{s+1} = ε₁ε₂ u_{s+1}`. -/
theorem modeMiura_succ (s : ℕ) (n : ℤ) :
    modeMiura ε₁ ε₂ ψ M (s + 1) n = (ε₁ * ε₂) • modeGen ε₁ ε₂ ψ M s n := by
  have e : n + ((s + 1 : ℕ) : ℤ) - 1 = n + s := by push_cast; ring
  rw [modeMiura, e, modeGen]
  exact map_smul _ _ _

/-- The modes of the generator `u₁ = J`. -/
theorem modeGen_zero (n : ℤ) : modeGen ε₁ ε₂ ψ M 0 n = modeJ ε₁ ε₂ ψ M n := by
  rw [modeGen, Nat.cast_zero, add_zero]
  rfl

/-- The modes of the current with large index annihilate a given vector. -/
theorem smooth_modeJ : VertexAlgebraTools.Smooth (modeJ ε₁ ε₂ ψ M) := fun v => VertexModule.truncation (J ε₁ ε₂ ψ) v

/-- The modes of a Miura field with large index annihilate a given vector. -/
theorem smooth_modeMiura (s : ℕ) : VertexAlgebraTools.Smooth (modeMiura ε₁ ε₂ ψ M s) := by
  unfold modeMiura
  simpa only [add_sub_assoc] using VertexModule.smooth (R := R) (M := M) (tgen ε₁ ε₂ ψ s) (s - 1)

/-- The operator `t = (V₀ + σ₃ ∑_{m ≥ 1} m J₋ₘJₘ - σ₃ψ L₀ + (σ₃/6) J₀²)/2`. -/
def yangianT : Module.End R M :=
  Yangian.hamiltonian (sigma₃ ε₁ ε₂) ψ (modeJ ε₁ ε₂ ψ M) (modeL ε₁ ε₂ ψ M) (modeV ε₁ ε₂ ψ M) (smooth_modeJ ε₁ ε₂ ψ M)

/-- The generator `e_j` of the affine Yangian; `e₀ = J₋₁`. -/
def yangianE : ℕ → Module.End R M := Yangian.eMode (yangianT ε₁ ε₂ ψ M) (modeJ ε₁ ε₂ ψ M (-1))

/-- The generator `f_j` of the affine Yangian; `f₀ = -J₁`. -/
def yangianF : ℕ → Module.End R M := Yangian.fMode (yangianT ε₁ ε₂ ψ M) (-modeJ ε₁ ε₂ ψ M 1)

/-- The generator `ψ_j` of the affine Yangian. -/
def yangianPsi : ℕ → Module.End R M :=
  Yangian.psiMode (yangianT ε₁ ε₂ ψ M) (modeJ ε₁ ε₂ ψ M (-1)) (-modeJ ε₁ ε₂ ψ M 1)

/-! ### The commutators with `J₀` and `L₀` -/

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ε₁ ε₂ ψ}

/-- `J₀` commutes with the modes of all states. -/
theorem lie_modeJ_zero_act (m : ℤ) (x : W1Inf R ε₁ ε₂ ψ) :
    ⁅modeJ ε₁ ε₂ ψ M 0, VertexModule.act (R := R) (M := M) m x⁆ = 0 := by
  have h := VertexModule.lie_act_nat (R := R) (M := M) (J ε₁ ε₂ ψ) x 0 m
  unfold modeJ
  simpa [current_zero] using h

/-- `[L₀, x₍ₘ₎] = (d - 1 - m) x₍ₘ₎` for a state `x` of weight `d`: `L₀` measures the energy. -/
theorem lie_modeL_zero_act {d : ℤ} {x : W1Inf R ε₁ ε₂ ψ} (hx : x ∈ wt R ε₁ ε₂ ψ d) (m : ℤ) :
    ⁅modeL ε₁ ε₂ ψ M 0, VertexModule.act (R := R) (M := M) m x⁆ =
      ((d : R) - 1 - m) • VertexModule.act (R := R) (M := M) m x := by
  have h1 : prod (𝕜 := R) 1 (stress ε₁ ε₂ ψ) x = (d : R) • x := by
    rcases lt_or_ge d 0 with hd | hd
    · rw [eq_zero_of_wt_neg hd hx, map_zero, smul_zero]
    · obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le hd
      rw [stress_one ε₁ ε₂ ψ hx, Int.cast_natCast]
  have h2 := VertexModule.lie_act_nat (R := R) (M := M) (stress ε₁ ε₂ ψ) x 1 m
  have e1 : (1 : ℤ) + m - 0 - 1 = m := by ring
  have e2 : (1 : ℤ) + m - 1 = m := by ring
  rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.cast_zero, Nat.cast_one, stress_zero, h1, VertexModule.act_T_eq,
    e1, e2, map_smul] at h2
  refine h2.trans ?_
  simp only [Nat.choose_zero_right, Nat.choose_self]
  push_cast
  module

end W1Inf

end W1Infinity
