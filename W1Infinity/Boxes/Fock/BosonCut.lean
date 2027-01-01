module

public import W1Infinity.Boxes.Fock.FockHooks
public import W1Infinity.Boxes.Fock.BosonStep
import Mathlib.Tactic.Module

/-!
# Truncation at an arbitrary pole of a single boson

Move the pole to the origin, use the common diagram basis, and undo the translation. The cyclic module is proper
exactly at the negatives of the cell weights. There the diagrams without the cell are a basis of it.

Compare Theorem 2 of A. N. Sergeev and A. P. Veselov, arXiv:math-ph/0307036, where the Jack polynomials of the
diagrams that contain a cell span the kernel of a map to functions of finitely many variables.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open VertexAlgebraTools GeneratingFunctions W1Infinity.Yangian RationalModules
open VertexModule (IsIrreducible)

variable {K M : Type*} [Field K] [Algebra ℚ K] [AddCommGroup M] [Module K M]
  {a b z : K} [V : VertexModule K (W1Inf K a b z) M] {ω : ℕ → K} {v : M}

private theorem cancel_raise (x : K) (n : ℕ) (hn : n ≤ 2) :
    (letI := shiftModule a b z M (-x); letI := shiftModule a b z M x; yangianE a b z M n) =
      yangianE a b z M n := by
  refine (letI := shiftModule a b z M (-x); shift_yangianE a b z M x n).trans ?_
  interval_cases n <;>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, shift_yangianE] <;>
    norm_num [Finset.sum_range_succ, Nat.choose] ; module

private theorem orbit_cancel (x : K) (v : M) :
    (letI := shiftModule a b z M (-x); translatedOrbit a b z x v) = m2Orbit a b z v := by
  have h : (letI := shiftModule a b z M (-x); letI := shiftModule a b z M x; m2Action a b z M) =
      m2Action a b z M := by
    apply m2Action_unique
    · intro n
      rw [m2Action_vertical, shift_modeJ, shift_modeJ]
      split <;> module
    · rw [m2Action_energy, ← yangianAction_e_two_e_one, ← yangianAction_e_two_e_one a b z M]
      simp only [Ring.lie_def, map_sub, map_mul, yangianAction_e]
      rw [cancel_raise x 2 (by decide), cancel_raise x 1 (by decide)]
  unfold translatedOrbit m2Orbit
  rw [h]

variable (hab : LinearIndependent ℚ ![a, b])
  (hM : IsIrreducible K (W1Inf K a b z) M) (hv : IsHighestWeight a b z M ω v) (hv0 : v ≠ 0)
  {x : K} {i : Fin 3}
  (hx : HasZerosPoles (sigma₃ a b) (highestPsi a b z ω) [(x + boxWeight a b (Pi.single i 1), x)])

include hab hM hv hv0 hx

/-- The M2 orbit in any simple module with the one-boson function at pole x. -/
theorem boson_cut :
    ∃ w : Module.Basis YoungDiagram K M, m2Orbit a b z v =
      Submodule.span K (w '' allowedDiagrams a b i x) := by
  have hs := sigma₃_ne_zero_of_independent hab
  have hz := level_of_boson hx
  have hω : GeneratingFunctions.shiftSeq (-x) (highestPsi a b z ω) = vacSeq z := by
    apply (hx.hasDivisor.shiftSeq (-x)).unique hs
    simp only [List.map_singleton, Multiset.coe_singleton, Multiset.map_singleton, add_neg_cancel,
      add_neg_cancel_comm, eq_neg_of_add_eq_zero_right hz]
    exact (hasZerosPoles_ite (sigma₃ a b) z).hasDivisor
  have he := orbit_cancel (a := a) (b := b) (z := z) x v
  have hF := isIrreducible_shift hM (-x)
  have hp := shift_yangianPsi_apply a b z (-x) hv.yangianPsi_apply
  obtain ⟨ω', hw⟩ := hv.shift (-x)
  let U := shiftModule a b z M (-x)
  have heq := funext fun n => smul_left_injective K hv0 ((hw.yangianPsi_apply n).symm.trans (hp n))
  obtain ⟨w, hw'⟩ := one_boson_orbits hab hz hF hw hv0 (heq.trans hω)
  exact ⟨w, he.symm.trans (hw' x)⟩

/-- If the pole is minus the weight of the cell `c`, then the basis vectors of the diagrams that do not contain `c`
are a basis of the orbit. (These diagrams fit into a hook with the inner corner `c`.) -/
theorem boson_hook {c : ℕ × ℕ} (hc : x = -boxWeight a b (layerCell i c)) :
    ∃ w : Module.Basis YoungDiagram K M, m2Orbit a b z v =
      Submodule.span K (w '' {D | c ∉ D}) ∧ ∀ D, w D ∈ m2Orbit a b z v ↔ c ∉ D := by
  obtain ⟨w, hw⟩ := boson_cut hab hM hv hv0 hx
  rw [hc, allowedDiagrams_cell hab] at hw
  exact ⟨w, hw, fun D => by rw [hw]; exact w.self_mem_span_image⟩

/-- The one-boson module truncates exactly at negatives of cell weights. -/
theorem boson_truncates_iff :
    m2Orbit a b z v ≠ ⊤ ↔ ∃ c : ℕ × ℕ, x = -boxWeight a b (layerCell i c) := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := boson_cut hab hM hv hv0 hx
    by_contra! hn
    have he : allowedDiagrams a b i x = Set.univ :=
      Set.eq_univ_of_forall fun D c _ he => hn c (eq_neg_of_add_eq_zero_left he)
    rw [he, Set.image_univ, w.span_eq] at hw
    exact h hw
  · rintro ⟨c, hc⟩ he
    obtain ⟨w, -, hm⟩ := boson_hook hab hM hv hv0 hx hc
    let D : YoungDiagram := ⟨Finset.Iic c, by
      rw [Finset.coe_Iic]
      exact IsLowerSet.Iic c⟩
    exact (hm D).mp (he.symm ▸ Submodule.mem_top) (Finset.mem_Iic.mpr le_rfl)

/-- If the pole is at `-nεᵢ` with `n > 0`, that is `n` steps in the direction of the boson itself, then the orbit is the
whole module. -/
theorem boson_own {n : ℕ} (hn : 0 < n) (he : x = -boxWeight a b (Pi.single i n)) :
    m2Orbit a b z v = ⊤ := by
  obtain ⟨w, hw⟩ := boson_cut hab hM hv hv0 hx
  rw [hw, he, allowedDiagrams_own hab i n hn, Set.image_univ, w.span_eq]

end W1Infinity.W1Inf
