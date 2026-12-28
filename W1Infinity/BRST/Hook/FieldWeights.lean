module

public import W1Infinity.BRST.Hook.Reduction

import Mathlib.Tactic.FinCases
import W1Infinity.BRST.Hook.ColumnTriples

/-!
# The conformal weights of the fields `J`, `T`, `V` in the reduction

The elements `hookField p q Ψ i`, `i = 0, 1, 2`, of the affine algebra of `𝔭` are given by explicit formulas in
`W1Infinity.BRST.Hook.Fields`. The current `Ê_rs` has the conformal weight `1 + col r - col s`. This file shows that the
three elements have the weights `1`, `2`, `3` (`hookField_wt`).

*Proof.* The weights of a normal ordered product add up, and a derivative raises the weight by one. The currents inside
of a column have the weight one. So the statement holds for the sum of the triples of the columns in the sense of the
coproduct (`IsWeightFamily.joinAll`). The additional terms contain the currents `Ê_{i+1,i}` of the weight two,
`Ê_{i+2,i}` of the weight three, and the products `Ê_{q+1,c}Ê_{cq}`, `Ê_{qc}Ê_{c,q-1}` of the weight `2 + 1`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE LevelLimit

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (p : I → Parity)
  (q : Fin n) (Ψ : K)

/-! ### Weights of the generators -/

omit [Algebra ℚ K] in
/-- `Ê_rs` has the weight `1 + col r - col s` -/
private theorem neg_wt {r s : Row n I} {w : ℕ} (h : 2 + 2 * (col q r : ℕ) = w + 2 * (col q s : ℕ)) :
    neg p q Ψ r s ∈ (hookWeight p q Ψ).wtSpace w := by
  unfold neg
  split_ifs with h1
  · have h2 := (Weight.mem_wtSpace _).mpr ((hookWeight p q Ψ).energy_gen ⟨(r, s), h1⟩)
    have h3 : (hookWeight p q Ψ).wt ⟨(r, s), h1⟩ = w := by
      change 2 * (1 + ((col q r : ℕ) - (col q s : ℕ))) = w
      unfold deg at h1
      dsimp only at h1
      omega
    rwa [h3] at h2
  · exact zero_mem _

omit [Algebra ℚ K] in
private theorem entC_wt {i j w : ℕ} (h : 2 + 2 * i = w + 2 * j) :
    entC p q Ψ i j ∈ (hookWeight p q Ψ).wtSpace w := by
  unfold entC
  split_ifs
  · exact neg_wt p q Ψ h
  · exact zero_mem _

omit [Algebra ℚ K] in
private theorem entR_wt {i w : ℕ} (a : I) (h : 2 + 2 * i = w + 2 * q) :
    entR p q Ψ i a ∈ (hookWeight p q Ψ).wtSpace w := by
  unfold entR
  split_ifs
  · exact neg_wt p q Ψ h
  · exact zero_mem _

omit [Algebra ℚ K] in
private theorem entL_wt {j w : ℕ} (a : I) (h : 2 + 2 * q = w + 2 * j) :
    entL p q Ψ a j ∈ (hookWeight p q Ψ).wtSpace w := by
  unfold entL
  split_ifs
  · exact neg_wt p q Ψ h
  · exact zero_mem _

/-! ### Weights of the fields -/

omit [Algebra ℚ K] in
private theorem liftT_wt : liftT p q Ψ ∈ (hookWeight p q Ψ).wtSpace 4 :=
  Submodule.smul_mem _ _ (sum_mem fun i _ => entC_wt p q Ψ (by omega))

private theorem liftV_wt : liftV p q Ψ ∈ (hookWeight p q Ψ).wtSpace 6 := by
  have hw := (hookWeight p q Ψ).isWeightFamily rfl
  refine Submodule.smul_mem _ _ (add_mem (sub_mem (sub_mem ?_ ?_) ?_) ?_)
  · exact sum_mem fun i _ => entC_wt p q Ψ (by omega)
  · exact sum_mem fun i _ => hw.prod (entC_wt p q Ψ (w := 4) (by omega))
      (add_mem (entC_wt p q Ψ (w := 2) (by omega)) (entC_wt p q Ψ (by omega))) rfl
  · refine sum_mem fun a _ => Submodule.smul_mem _ _ (add_mem ?_ ?_)
    · split_ifs with h
      · exact zero_mem _
      · exact hw.prod (entR_wt p q Ψ a (w := 2) (by omega)) (entL_wt p q Ψ a (w := 4) (by omega)) rfl
    · exact hw.prod (entR_wt p q Ψ a (w := 4) (by omega)) (entL_wt p q Ψ a (w := 2) (by omega)) rfl
  · exact sum_mem fun i _ => Submodule.smul_mem _ _ (hw.T (entC_wt p q Ψ (w := 4) (by omega)) rfl)

/-- **The fields `J`, `T`, `V` have the conformal weights `1`, `2`, `3`.** (Weights are counted in units of `1/2`.) -/
theorem hookField_wt (i : Fin 3) : hookField p q Ψ i ∈ (hookWeight p q Ψ).wtSpace (2 * (i + 1)) := by
  have hw := (hookWeight p q Ψ).isWeightFamily rfl
  refine add_mem ?_ ?_
  · exact hw.joinAll (fun m _ => hw.tripleOf fun r s hr hs => neg_wt p q Ψ (by rw [hr, hs])) i
  fin_cases i
  exacts [zero_mem _, liftT_wt p q Ψ, liftV_wt p q Ψ]

end W1Infinity.BRST.Hook
