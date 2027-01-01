module

public import VertexAlgebraTools.PlanePartitions.DiagonalTrace
public import VertexAlgebraTools.PlanePartitions.HookFillings
import Mathlib.Data.Int.Interval

/-!
# The hook correspondence for reverse plane partitions

Repeat corner removal. On all unchanged diagonals the induction
hypothesis applies directly. On the corner diagonal the two sides
satisfy the same addition formula, so cancellation proves equality.
Summing the traces counts each filling entry once per cell of its hook.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.ReversePlane

variable {D B : YoungDiagram} {i j : ℕ}

private def emptyRPP : RPP ⊥ := ⟨0, fun _ _ _ => rfl, fun _ _ _ => le_rfl⟩

private theorem empty_eq (w : RPP ⊥) : w.val = 0 := by
  funext x y
  exact w.property.outside _ _ fun h => YoungDiagram.notMem_bot _ h.2.2

private def emptyEquiv : RPP ⊥ ≃ Filling ⊥ where
  toFun _ := ⟨0, fun _ _ => rfl⟩
  invFun _ := emptyRPP
  left_inv w := Subtype.ext (empty_eq w).symm
  right_inv w := Subtype.ext (funext fun p => (w.property p (YoungDiagram.notMem_bot p)).symm)

private theorem Corner.extend (c : Corner D B i j) (e : RPP B ≃ Filling B)
    (he : ∀ v k, traceSum v.val k = hookTrace (e v) k) :
    ∃ E : RPP D ≃ Filling D, ∀ v k, traceSum v.val k = hookTrace (E v) k := by
  let E := c.switch.trans ((e.prodCongr (Equiv.refl ℕ)).trans c.separate.symm)
  have eq (v : RPP D) : c.separate (E v) = (e (c.switch v).1, (c.switch v).2) :=
    c.separate.apply_symm_apply _
  refine ⟨E, fun v k => ?_⟩
  let d := (j : ℤ)-i
  have other (s : ℤ) (h : s ≠ d) : traceSum v.val s = hookTrace (E v) s := by
    rw [← c.switch_other v h, c.trace_other (E v) h, eq, he]
  by_cases hk : k = d
  · subst k
    have h := c.switch_trace v
    have g := c.trace_step (E v)
    dsimp only at h g
    rw [eq] at g
    rw [other _ (show d+1 ≠ d by omega), other _ (show d-1 ≠ d by omega), he] at h
    exact Nat.add_right_cancel (h.trans g.symm)
  exact other k hk

/-- An equivalence that records the full diagonal trace, shape by shape. -/
theorem exists_equiv (D : YoungDiagram) :
    ∃ e : RPP D ≃ Filling D, ∀ v k, traceSum v.val k = hookTrace (e v) k := by
  induction hn : D.card generalizing D with
  | zero =>
    have hd : D = ⊥ := by
      apply SetLike.ext
      intro p
      simp [← YoungDiagram.mem_cells, Finset.card_eq_zero.mp (show D.cells.card = 0 from hn)]
    subst D
    refine ⟨emptyEquiv, fun v k => ?_⟩
    rw [empty_eq]
    simp [hookTrace, traceSum]
  | succ n ih =>
    obtain ⟨B, i, j, c⟩ := exists_corner (D := D) (Finset.card_pos.mp (by change 0 < D.card; omega))
    obtain ⟨e, he⟩ := ih B (by have := c.card; omega)
    exact c.extend e he

/-- Volume, summed along diagonals. -/
def volume (v : RPP D) := ∑ᶠ d : ℤ, traceSum v.val d

/-- Each entry contributes its value times the hook length. -/
def hookWeight (w : Filling D) := ∑ p ∈ D.cells, w.val p * hook D p

private theorem sum_hit (w : Filling D) (p : ℕ × ℕ) :
    (∑ᶠ d : ℤ, w.val p * hit D p d) = w.val p * hook D p := by
  rw [finsum_eq_sum_of_support_subset (s := Finset.Icc (first D p.2) (last D p.1))]
  · rw [Finset.sum_congr rfl (g := fun _ => w.val p) (fun d hd => by
      rw [hit, ite_eq_left (Finset.mem_Icc.mp hd), mul_one]), Finset.sum_const, smul_eq_mul, Int.card_Icc, mul_comm]
    rfl
  · intro d hd
    exact Finset.mem_Icc.mpr (by_contra fun h => hd (by simp [hit, h]))

/-- Summing the hook traces gives the hook weight of a filling. -/
theorem sum_hookTrace (w : Filling D) : (∑ᶠ d, hookTrace w d) = hookWeight w := by
  unfold hookTrace hookWeight
  rw [finsum_sum_comm]
  · exact Finset.sum_congr rfl fun p _ => sum_hit w p
  · intro p _
    refine (Set.finite_Icc (first D p.2) (last D p.1)).subset fun d hd => ?_
    exact by_contra fun h => hd (by simp [hit, show ¬(first D p.2 ≤ d ∧ d ≤ last D p.1) from h])

/-- Reverse plane partitions correspond to arbitrary fillings with hook-weighted volume. -/
theorem hook_correspondence (D : YoungDiagram) :
    ∃ e : RPP D ≃ Filling D, ∀ v, volume v = hookWeight (e v) := by
  obtain ⟨e, he⟩ := exists_equiv D
  exact ⟨e, fun v => (finsum_congr (he v)).trans (sum_hookTrace _)⟩

end VertexAlgebraTools.ReversePlane
