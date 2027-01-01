module

public import W1Infinity.Yangian.Coproduct.Coproduct
public import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Tactic.Abel

/-!
# Coassociativity on weak modules

Let `Q = [e₂, e₁]` be the image of `t_{2,0}`. For each pure triple take a
common current cutoff. Each bracketing of the interaction of `Q` has the
three ordered pairs, once each.
The currents are additive, so generation gives `coassoc` for the
whole Yangian. The associator is therefore a module isomorphism.
Naturality extends the identity to every completed mode
(`mode_coassoc`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Coproduct

open VertexAlgebraTools GeneratingFunctions W1Infinity.W1Inf
open scoped TensorProduct

universe v u

variable {R : Type u} [CommRing R] [Algebra ℚ R] {a b z w t : R}
  (M : Weak.{v} a b z) (N : Weak.{v} a b w) (P : Weak.{v} a b t)

local notation "L" => M.space ⊗[R] N.space
local notation "H" => N.space ⊗[R] P.space
local notation "A" => TensorProduct.assoc R M.space N.space P.space
local notation "s" => sigma₂ a b
local notation "p" => sigma₃ a b
local notation "Y" => AffineYangian (s) (p)

attribute [local instance] tensorModule

private theorem pair_cut {k : ℕ} {x : M.space} {y : N.space} (hx : Cut M x k) (hy : Cut N y k) :
    ∀ m : ℕ, k ≤ m → modeJ a b (z+w) (L) m (x ⊗ₜ y) = 0 := by
  intro m hm
  rw [modeJ_tmul, hx m hm, hy m hm, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]

private theorem current_assoc (n : ℤ) (x : M.space) (y : N.space) (r : P.space) :
    A (modeJ a b (z+w+t) ((L) ⊗[R] P.space) n ((x ⊗ₜ y) ⊗ₜ r)) =
      modeJ a b (z+(w+t)) (M.space ⊗[R] (H)) n (x ⊗ₜ (y ⊗ₜ r)) := by
  simp only [modeJ_tmul, TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, TensorProduct.assoc_tmul, add_assoc]

private theorem energy_assoc_aux {k : ℕ} {x : M.space} {y : N.space} {r : P.space}
    (hx : Cut M x k) (hy : Cut N y k) (hr : Cut P r k) :
    A (energyOp a b (z+w+t) ((L) ⊗[R] P.space) ((x ⊗ₜ y) ⊗ₜ r)) =
      energyOp a b (z+(w+t)) (M.space ⊗[R] (H)) (x ⊗ₜ (y ⊗ₜ r)) := by
  rw [energyOp_tmul a b (z+w) t (pair_cut M N hx hy) hr, energyOp_tmul a b z w hx hy,
    energyOp_tmul a b z (w+t) hx (pair_cut N P hy hr), energyOp_tmul a b w t hy hr]
  simp only [modeJ_tmul, TensorProduct.add_tmul, TensorProduct.tmul_add,
    TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
    map_add, map_smul, map_sum, TensorProduct.assoc_tmul, smul_add, Finset.sum_add_distrib]
  abel

private theorem energy_assoc (x : M.space) (y : N.space) (r : P.space) :
    A (energyOp a b (z+w+t) ((L) ⊗[R] P.space) ((x ⊗ₜ y) ⊗ₜ r)) =
      energyOp a b (z+(w+t)) (M.space ⊗[R] (H)) (x ⊗ₜ (y ⊗ₜ r)) := by
  obtain ⟨i, hi⟩ := cut_exists M x
  obtain ⟨j, hj⟩ := cut_exists N y
  obtain ⟨k, hk⟩ := cut_exists P r
  exact energy_assoc_aux M N P (k := i+j+k)
    (fun n hn => hi n (by omega)) (fun n hn => hj n (by omega)) (fun n hn => hk n (by omega))

private theorem conjugate :
    ((A).conjAlgEquiv R).toAlgHom.comp (yangianAction a b (z+w+t) ((L) ⊗[R] P.space)) =
      yangianAction a b (z+(w+t)) (M.space ⊗[R] (H)) := by
  apply ext_currents
  · intro n _
    rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AffineYangian.conj_eq_iff]
    have hl : yangianAction a b (z+w+t) ((L) ⊗[R] P.space) (current (s) (p) n) =
        modeJ a b (z+w+t) ((L) ⊗[R] P.space) n := current_act (pair (pair M N) P) n
    have hr : yangianAction a b (z+(w+t)) (M.space ⊗[R] (H)) (current (s) (p) n) =
        modeJ a b (z+(w+t)) (M.space ⊗[R] (H)) n := current_act (pair M (pair N P)) n
    rw [hl, hr]
    ext x y r
    exact current_assoc M N P n x y r
  · rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AffineYangian.conj_eq_iff, Shifted.energy,
      yangianAction_e_two_e_one, yangianAction_e_two_e_one]
    ext x y r
    exact energy_assoc M N P x y r

/-- Both iterations of the Yangian coproduct give the same action under the tensor associator. -/
theorem coassoc (d : Y) (v₀ : (L) ⊗[R] P.space) :
    A (paired (pair M N) P d v₀) = paired M (pair N P) d (A v₀) := by
  have he := DFunLike.congr_fun (conjugate M N P) d
  rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AffineYangian.conj_eq_iff] at he
  exact LinearMap.congr_fun he v₀

/-- An intertwiner for all Yangian elements also intertwines the completed modes at equal levels. -/
theorem map_completed {k l : R} (h : k = l) (X : Weak.{v} a b k) (Z : Weak.{v} a b l)
    (g : X.space →ₗ[R] Z.space)
    (hg : ∀ d x, g (yangianAction a b k X.space d x) = yangianAction a b l Z.space d (g x))
    (T : completed.{v} a b k) (x : X.space) :
    g (T.val X x) = (h ▸ T : completed.{v} a b l).val Z (g x) := by
  subst l
  have ht := (completed_eq_natural a b k).le T.property
  exact ht X Z g (isHom_iff_yangian.mpr hg) x

/-- The completed mode coproduct is coassociative. Transport on the right identifies the two sums of levels. -/
theorem mode_coassoc (T : completed.{v} a b (z+w+t)) (v₀ : (L) ⊗[R] P.space) :
    A ((modeDelta a b (z+w) t T).val (pair M N, P) v₀) =
      (modeDelta a b z (w+t) (add_assoc z w t ▸ T)).val (M, pair N P) (A v₀) :=
  map_completed (add_assoc z w t) (pair (pair M N) P) (pair M (pair N P)) (A).toLinearMap
    (coassoc M N P) T v₀

end W1Infinity.Yangian.Coproduct
