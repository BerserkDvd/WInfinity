module

public import W1Infinity.BRST.Hook.ExtDifferential

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The conformal weights and the differential

In the affine algebra of `𝔭` the hatted current `Ê_rs` has the conformal weight `1 + col r - col s` (`hookWeight`). In
the algebra `ExtAlgebra p q Ψ` of the hatted currents and the ghosts, the ghost `c^{rs}` has the weight `col s - col r`
(`extWeight`). These are the weights one of the currents and zero of the ghosts `c`, shifted by the degree. As
everywhere in this development they are counted in units of `1/2`.

* `energy_extDiff`: the differential `d`, which is the restriction of the BRST operator, preserves the weights.
* `energy_mem_hookClosed`, `hookClosed_le_iSup`: the space of the closed vectors in the affine algebra of `𝔭` is stable
  under the energy operator. So it is the sum of its intersections with the weight spaces.

*Proof.* In the formulas for `dÊ_rs` and `dc^{ru}` (`extDiff_extE`, `extDiff_extC`) all terms have the same weight. For
example, `c^{tr}₍₋₁₎Ê_ts` has the weight `(col r - col t) + (1 + col t - col s) = 1 + col r - col s`. The constants in
the currents of `𝔪` belong to matrix units of the degree one, so the terms with these constants have this weight, too.
The differential is a derivation of all products, and it follows that it commutes with the energy operator.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE

variable {K : Type*} [Field K] {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (p : I → Parity) (q : Fin n) (Ψ : K)

/-- **The conformal weights** of the hatted currents and of the ghosts, in units of `1/2`: `1 + col r - col s` for
`Ê_rs`, and `col s - col r` for `c^{rs}`. -/
def extWeight : Weight (extOPE p q Ψ) where
  scale := 2
  wt := Sum.elim (hookWeight p q Ψ).wt fun a => 2 * ((col q a.1.2 : ℕ) - (col q a.1.1 : ℕ))
  lin a b c hc := by
    rcases ext_lin_support p q Ψ hc with ⟨x, y, z, rfl, rfl, rfl, h⟩ | ⟨x, d, i, h', rfl, h⟩
    · have h1 := hookWeight_wt p q Ψ x
      have h2 := hookWeight_wt p q Ψ y
      have h3 := hookWeight_wt p q Ψ z
      change (hookWeight p q Ψ).wt z + 2 = (hookWeight p q Ψ).wt x + (hookWeight p q Ψ).wt y
      omega
    · have h1 : 2 * ((col q i.1.2 : ℕ) - (col q i.1.1 : ℕ)) + 2 = (hookWeight p q Ψ).wt x +
          2 * ((col q d.1.2 : ℕ) - (col q d.1.1 : ℕ)) := by
        have h1 := hookWeight_wt p q Ψ x
        have h2 := d.2
        have h3 := i.2
        unfold deg at h h1 h2 h3
        omega
      rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h1
      · exact h1.trans (Nat.add_comm _ _)
  simple _ _ _ := rfl
  double a b h := by
    rcases a with x | a <;> rcases b with y | b
    · exact (hookWeight p q Ψ).double x y h
    all_goals rfl

/-! ### The weights of the generators and of products -/

/-- The vectors of the weight `d/2`, for an integer `d`. -/
private abbrev wtS (d : ℤ) : Submodule K (ExtAlgebra p q Ψ) :=
  Module.End.eigenspace (extWeight p q Ψ).energy (d : K)

variable {p q Ψ}

/-- The weight of a ghost, expressed by the degree. -/
private theorem wt_inr (a : Pos I q) : ((extWeight p q Ψ).wt (.inr a) : ℤ) = 2 * deg q a.1 := by
  have h := a.2
  change ((2 * ((col q a.1.2 : ℕ) - (col q a.1.1 : ℕ)) : ℕ) : ℤ) = _
  unfold deg at h ⊢
  omega

private theorem gen_mem {a : Neg I q ⊕ Pos I q} {d : ℤ} (h : ((extWeight p q Ψ).wt a : ℤ) = d) :
    Voa.gen (extOPE p q Ψ) a ∈ wtS p q Ψ d := by
  rw [Module.End.mem_eigenspace_iff, Weight.energy_gen, ← h, Int.cast_natCast]

private theorem extE_mem (r s : Row n I) : extE p q Ψ r s ∈ wtS p q Ψ (2 * (1 - deg q (r, s))) := by
  unfold extE
  split_ifs with h
  · exact gen_mem (hookWeight_wt p q Ψ ⟨(r, s), h⟩)
  · exact zero_mem _

private theorem extC_mem (r s : Row n I) : extC p q Ψ r s ∈ wtS p q Ψ (2 * deg q (r, s)) := by
  unfold extC
  split_ifs with h
  · exact gen_mem (wt_inr ⟨(r, s), h⟩)
  · exact zero_mem _

variable [Algebra ℚ K]

private theorem prod_mem {a b c m : ℤ} {x y : ExtAlgebra p q Ψ} (hx : x ∈ wtS p q Ψ a) (hy : y ∈ wtS p q Ψ b)
    (hc : c = a + b - 2 * (m + 1)) : prod (𝕜 := K) m x y ∈ wtS p q Ψ c := by
  rw [Module.End.mem_eigenspace_iff] at hx hy ⊢
  rw [(extWeight p q Ψ).energy_prod, hx, hy, hc, show (extWeight p q Ψ).scale = 2 from rfl]
  simp only [map_smul, LinearMap.smul_apply]
  push_cast
  module

/-- The differential of a generator has the weight of the generator. -/
private theorem extDiff_gen_mem (a : Neg I q ⊕ Pos I q) :
    extDiff p q Ψ (Voa.gen _ a) ∈ wtS p q Ψ ((extWeight p q Ψ).wt a) := by
  -- the character is different from zero only for matrix units of the degree one
  have hχ : ∀ {r s t u : Row n I} {d : ℤ}, (deg q (t, u) = 1 → d = 2 * deg q (r, s)) →
      character K (t, u) • extC p q Ψ r s ∈ wtS p q Ψ d := fun {r s t u d} h => by
    by_cases h1 : deg q (t, u) = 1
    · exact Submodule.smul_mem _ _ (h h1 ▸ extC_mem r s)
    · rw [character_eq_zero q h1, zero_smul]; exact zero_mem _
  rcases a with ⟨⟨r, s⟩, h⟩ | ⟨⟨r, u⟩, h⟩
  · rw [show (((extWeight p q Ψ).wt (.inl ⟨(r, s), h⟩) : ℕ) : ℤ) = _ from hookWeight_wt p q Ψ ⟨(r, s), h⟩, ← extE_eq,
      extDiff_extE p q Ψ h, ← prod_neg_two_vac]
    have hv : vac (𝕜 := K) ∈ wtS p q Ψ 0 := by
      rw [Module.End.mem_eigenspace_iff, Int.cast_zero, zero_smul]; exact Weight.energy_vac _
    refine sub_mem (add_mem (add_mem (sub_mem (sum_mem fun t _ => ?_) (sum_mem fun u _ => Submodule.smul_mem _ _ ?_))
      (Submodule.smul_mem _ _ ?_)) (Submodule.smul_mem _ _ (sum_mem fun t _ => hχ fun h1 => ?_)))
      (sum_mem fun t _ => hχ fun h1 => ?_)
    · exact prod_mem (extC_mem _ _) (extE_mem _ _) (by unfold deg; ring)
    · exact prod_mem (extC_mem _ _) (extE_mem _ _) (by unfold deg; ring)
    · exact prod_mem (extC_mem _ _) hv (by unfold deg; ring)
    · unfold deg at h1 ⊢; linear_combination -2 * h1
    · unfold deg at h1 ⊢; linear_combination -2 * h1
  · rw [wt_inr, ← extC_eq, extDiff_extC]
    exact neg_mem (sum_mem fun t _ => Submodule.smul_mem _ _
      (prod_mem (extC_mem _ _) (extC_mem _ _) (by unfold deg; ring)))

/-! ### The differential and the closed vectors -/

/-- **The differential preserves the conformal weights.** -/
theorem energy_extDiff (v : ExtAlgebra p q Ψ) :
    (extWeight p q Ψ).energy (extDiff p q Ψ v) = extDiff p q Ψ ((extWeight p q Ψ).energy v) := by
  set w := extWeight p q Ψ
  refine Voa.linearMap_ext (f := w.energy ∘ₗ extDiff p q Ψ) (g := extDiff p q Ψ ∘ₗ w.energy) ?_
    (fun a m v _ hv => ?_) v
  · change w.energy (extDiff p q Ψ (Voa.vac _)) = extDiff p q Ψ (w.energy (Voa.vac _))
    rw [extDiff_vac, w.energy_vac, map_zero, map_zero]
  · change w.energy (extDiff p q Ψ v) = extDiff p q Ψ (w.energy v) at hv
    change w.energy (extDiff p q Ψ (Voa.op _ a m v)) = extDiff p q Ψ (w.energy (Voa.op _ a m v))
    rw [extDiff_op, w.energy_op, map_add, map_add, map_smul, map_smul, extDiff_op, extDiff_op, w.energy_prod,
      w.energy_op, hv, Module.End.mem_eigenspace_iff.mp (extDiff_gen_mem a), map_smul, LinearMap.smul_apply,
      Weight.deg]
    push_cast
    module

/-- **The space of the closed vectors is stable under the energy operator.** -/
theorem energy_mem_hookClosed {v : NegAlgebra p q Ψ} (hv : v ∈ (hookClosed p q Ψ).carrier) :
    (hookWeight p q Ψ).energy v ∈ (hookClosed p q Ψ).carrier := by
  rw [← extDiff_negToExt] at hv ⊢
  rw [← (hookWeight p q Ψ).hom_energy (w' := extWeight p q Ψ) (negToExt p q Ψ) rfl fun x => by
    rw [negToExt_gen]; exact Weight.energy_gen _ _, ← energy_extDiff, hv, map_zero]

/-- **The space of the closed vectors is the sum of its weight spaces.** -/
theorem hookClosed_le_iSup : (hookClosed p q Ψ).carrier ≤
    ⨆ w, (hookClosed p q Ψ).carrier ⊓ (hookWeight p q Ψ).wtSpace w := by
  have : CharZero K := algebraRat.charZero K
  exact (hookWeight p q Ψ).le_iSup_inf_wtSpace fun _ => energy_mem_hookClosed

end W1Infinity.BRST.Hook
