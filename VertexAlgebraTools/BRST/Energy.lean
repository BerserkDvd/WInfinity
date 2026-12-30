module

public import VertexAlgebraTools.BRST.Homotopy

import Mathlib.Tactic.Module

/-!
# The energy of the BRST complex

The operator `E = QG + GQ` is the sum `E = L₁ + L_osc`, where `L₁` is the Sugawara operator of the currents of the
matter algebra, and `L_osc = L₂ + L_gh` is the energy of the auxiliary currents `X₂` and of the ghosts
(`oscillatorEnergy`).

* `osc_X`, `osc_b`, `osc_c`: the commutators of `L_osc` with the modes `X₂_a₍ₘ₎`, `b_a₍ₘ₎`, `c^a₍ₘ₎` are these modes
  multiplied with `-m`, `-m`, `-m-1`.
* `energy_X`, `energy_b`, `energy_c`: the commutators with `E` are the same, because `L₁` commutes with these modes.
* The operators `E`, `L_osc` and the ghost number commute with each other (`energy_osc`, `num_osc`,
  `BRSTData.num_energy`).
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.BRSTData

open VertexSuperAlgebra

variable {I 𝕜 W : Type*} [Fintype I] [DecidableEq I] [CommRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup W] [Module 𝕜 W]
  [VertexSuperAlgebra 𝕜 W] {g : SuperLie I 𝕜} {κ₁ κ₂ : InvariantForm g} (S : BRSTData κ₁ κ₂ W)
    (Y : InverseForm (κ₁.sub κ₂))

/-- The energy `L_osc = L₂ + L_gh` of the auxiliary currents and of the ghosts. -/
def oscillatorEnergy : Module.End 𝕜 W := S.X₂.L Y.neg + S.F.L

/-- `E = L₁ + L_osc`. -/
theorem energy_eq_add (x : W) : S.energy Y x = S.X₁.L Y x + S.oscillatorEnergy Y x := S.energy_apply Y x

/-! ### Commutators with the modes of the generators -/

/-- `[L_osc, X₂_a₍ₘ₎] = -m X₂_a₍ₘ₎`. -/
theorem osc_X (a : I) (m : ℤ) (x : W) : S.oscillatorEnergy Y (prod (𝕜 := 𝕜) m (S.X₂.X a) x) =
    prod (𝕜 := 𝕜) m (S.X₂.X a) (S.oscillatorEnergy Y x) + ((-m : ℤ) : 𝕜) • prod (𝕜 := 𝕜) m (S.X₂.X a) x := by
  have hs : IsSugawaraForm κ₂ (κ₂.sub κ₁) := isSugawaraForm_sub fun a b => by rw [add_comm, S.level]
  rw [oscillatorEnergy, LinearMap.add_apply, LinearMap.add_apply, S.X₂.L_X Y.neg hs, map_add,
    S.F.L_commute (S.X₂.par a) (fun e => super_prod_nonneg_symm (S.F.b_par e) (S.X₂.par a) (S.b₂ e a))
      (fun e => super_prod_nonneg_symm (S.F.c_par e) (S.X₂.par a) (S.c₂ e a))]
  push_cast
  module

/-- `[L_osc, b_a₍ₘ₎] = -m b_a₍ₘ₎`. -/
theorem osc_b (a : I) (m : ℤ) (x : W) : S.oscillatorEnergy Y (prod (𝕜 := 𝕜) m (S.F.b a) x) =
    prod (𝕜 := 𝕜) m (S.F.b a) (S.oscillatorEnergy Y x) + ((-m : ℤ) : 𝕜) • prod (𝕜 := 𝕜) m (S.F.b a) x := by
  rw [oscillatorEnergy, LinearMap.add_apply, LinearMap.add_apply, S.F.L_b, map_add,
    S.X₂.L_commute Y.neg (S.F.b_par a) (S.b₂ a)]
  push_cast
  module

/-- `[L_osc, c^a₍ₘ₎] = -(m+1) c^a₍ₘ₎`. -/
theorem osc_c (a : I) (m : ℤ) (x : W) : S.oscillatorEnergy Y (prod (𝕜 := 𝕜) m (S.F.c a) x) =
    prod (𝕜 := 𝕜) m (S.F.c a) (S.oscillatorEnergy Y x) + ((-m - 1 : ℤ) : 𝕜) • prod (𝕜 := 𝕜) m (S.F.c a) x := by
  rw [oscillatorEnergy, LinearMap.add_apply, LinearMap.add_apply, S.F.L_c, map_add,
    S.X₂.L_commute Y.neg (S.F.c_par a) (S.c₂ a)]
  push_cast
  module

private theorem energy_mode {r : Parity} {w : W} {k : 𝕜} {m : ℤ} (hw : proj (𝕜 := 𝕜) r w = w)
    (h1 : ∀ (a : I) (n : ℕ), prod (𝕜 := 𝕜) (n : ℤ) w (S.X₁.X a) = 0) (x : W)
    (h2 : S.oscillatorEnergy Y (prod (𝕜 := 𝕜) m w x) =
      prod (𝕜 := 𝕜) m w (S.oscillatorEnergy Y x) + k • prod (𝕜 := 𝕜) m w x) :
    S.energy Y (prod (𝕜 := 𝕜) m w x) = prod (𝕜 := 𝕜) m w (S.energy Y x) + k • prod (𝕜 := 𝕜) m w x := by
  rw [energy_eq_add, energy_eq_add, S.X₁.L_commute Y hw h1, h2, map_add, add_assoc]

/-- `[E, X₂_a₍ₘ₎] = -m X₂_a₍ₘ₎`. -/
theorem energy_X (a : I) (m : ℤ) (x : W) : S.energy Y (prod (𝕜 := 𝕜) m (S.X₂.X a) x) =
    prod (𝕜 := 𝕜) m (S.X₂.X a) (S.energy Y x) + ((-m : ℤ) : 𝕜) • prod (𝕜 := 𝕜) m (S.X₂.X a) x :=
  S.energy_mode Y (S.X₂.par a) (S.h₂₁ a) x (S.osc_X Y a m x)

/-- `[E, b_a₍ₘ₎] = -m b_a₍ₘ₎`. -/
theorem energy_b (a : I) (m : ℤ) (x : W) : S.energy Y (prod (𝕜 := 𝕜) m (S.F.b a) x) =
    prod (𝕜 := 𝕜) m (S.F.b a) (S.energy Y x) + ((-m : ℤ) : 𝕜) • prod (𝕜 := 𝕜) m (S.F.b a) x :=
  S.energy_mode Y (S.F.b_par a) (S.b₁ a) x (S.osc_b Y a m x)

/-- `[E, c^a₍ₘ₎] = -(m+1) c^a₍ₘ₎`. -/
theorem energy_c (a : I) (m : ℤ) (x : W) : S.energy Y (prod (𝕜 := 𝕜) m (S.F.c a) x) =
    prod (𝕜 := 𝕜) m (S.F.c a) (S.energy Y x) + ((-m - 1 : ℤ) : 𝕜) • prod (𝕜 := 𝕜) m (S.F.c a) x :=
  S.energy_mode Y (S.F.c_par a) (S.c₁ a) x (S.osc_c Y a m x)

/-! ### Commuting operators -/

/-- The operators `L₁` and `L_osc` commute. -/
private theorem L₁_osc (x : W) :
    S.X₁.L Y (S.oscillatorEnergy Y x) = S.oscillatorEnergy Y (S.X₁.L Y x) := by
  have hX : ∀ a, ∀ n : ℕ, prod (𝕜 := 𝕜) (n : ℤ) (S.X₁.Ω Y) (S.X₂.X a) = 0 := fun a =>
    super_prod_nonneg_symm (S.X₂.par a) (S.X₁.Ω_even Y) (S.X₁.Ω_regular Y (S.X₂.par a) (S.h₂₁ a))
  have hb : ∀ a, ∀ n : ℕ, prod (𝕜 := 𝕜) (n : ℤ) (S.X₁.Ω Y) (S.F.b a) = 0 := fun a =>
    super_prod_nonneg_symm (S.F.b_par a) (S.X₁.Ω_even Y) (S.X₁.Ω_regular Y (S.F.b_par a) (S.b₁ a))
  have hc : ∀ a, ∀ n : ℕ, prod (𝕜 := 𝕜) (n : ℤ) (S.X₁.Ω Y) (S.F.c a) = 0 := fun a =>
    super_prod_nonneg_symm (S.F.c_par a) (S.X₁.Ω_even Y) (S.X₁.Ω_regular Y (S.F.c_par a) (S.c₁ a))
  rw [oscillatorEnergy, LinearMap.add_apply, LinearMap.add_apply, map_add]
  exact congrArg₂ (· + ·) (S.X₂.L_commute Y.neg (S.X₁.Ω_even Y) hX 1 x).symm
    (S.F.L_commute (S.X₁.Ω_even Y) hb hc 1 x).symm

/-- The operator `L₁` preserves the ghost number. -/
private theorem num_L₁ (x : W) : S.F.num (S.X₁.L Y x) = S.X₁.L Y (S.F.num x) := by
  have h : S.F.num (S.X₁.Ω Y) = 0 := S.F.num_eq_zero (fun e => S.X₁.Ω_regular Y (S.F.b_par e) (S.b₁ e))
    fun e => S.X₁.Ω_regular Y (S.F.c_par e) (S.c₁ e)
  rw [AffineCurrents.L, S.F.num_prod, h, map_zero, LinearMap.zero_apply, zero_add]

/-- The operator `L_osc` preserves the ghost number. -/
theorem num_osc (x : W) : S.F.num (S.oscillatorEnergy Y x) = S.oscillatorEnergy Y (S.F.num x) := by
  have h := S.num_energy Y x
  rwa [energy_eq_add, energy_eq_add, map_add, S.num_L₁, add_right_inj] at h

/-- The operators `E` and `L_osc` commute. -/
theorem energy_osc (x : W) : S.energy Y (S.oscillatorEnergy Y x) = S.oscillatorEnergy Y (S.energy Y x) := by
  rw [energy_eq_add, energy_eq_add, map_add, S.L₁_osc]

end VertexAlgebraTools.BRSTData
