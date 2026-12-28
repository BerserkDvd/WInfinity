module

public import W1Infinity.BRST.LineOperators.Blocks.RowFields
public import W1Infinity.BRST.SpectralFlow.Reduction.FlowSpaces

import Mathlib.Tactic.Ring

/-!
# The reduction with a flow for one column

For one column (`n = 1`) there is no Drinfeld–Sokolov reduction. The affine algebra of `𝔭` is the affine algebra
`V^Ψ(𝔤𝔩(1+M|L))`. A flow of the block is one number `h`. It is the spectral flow by the current `h Ê_oo`, where `o` is
the only row of the block.

* `closedFlow_one`: all vectors of the Weyl module are closed.
* `negFlow_const_one`: the constant of `Ê_rr` in the flow is `h (Ê_rr, Ê_oo)`. So it is `h(Ψ - d)` with `d = M - L` for
  `r = o` (`negFlow_const_one_inl`), and `(-1)^{|a|}h` for a row `a` of `𝔤𝔩(M|L)` (`negFlow_const_one_inr`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE

variable {K : Type*} [Field K] {I J : Type*} [Fintype I] [DecidableEq I] {p : I → Parity} {Ψ : K}

/-! ### Closed vectors -/

/-- **For one column all vectors of the Weyl module are closed**, also for the BRST operator with a flow, because there
are no ghosts. -/
theorem closedFlow_one [Algebra ℚ K] (q : Fin 1) (g : Fin 1 → ℕ) (Ψ : K) (ρ : GlRep K (rowParity (n := 1) p) J) :
    closedFlow q g Ψ ρ = weyl (negRep q Ψ ρ) := by
  have := isEmpty_pos_one_column (I := I) q
  have h : flowQ q g Ψ ρ = 0 := by
    rw [flowQ, flowCharacterQ, Finset.sum_of_isEmpty, add_zero, plainQ, Cohomology.MatterCurrents.Q,
      Cohomology.MatterCurrents.q, Finset.sum_of_isEmpty, smul_zero, map_zero]
  rw [closedFlow, h, LinearMap.zero_comp, LinearMap.ker_zero, inf_top_eq]

/-! ### The constants of the flow -/

omit [DecidableEq I] in
/-- For one column the superdimension of the column is `1 + d`, where `d = M - L` is the superdimension of `I`. -/
private theorem columnDim_one (r : Row 1 I) : columnDim (K := K) p (0 : Fin 1) (col 0 r) = 1 + sdim K p := by
  rw [columnDim, ite_eq_left (Subsingleton.elim _ _)]

/-- **The constants of the flow for one column**: the constant of `Ê_rr` is `h (Ê_rr, Ê_oo)`, where `o` is the row of
the block. -/
theorem negFlow_const_one [Algebra ℚ K] (h : ℕ) (x : Neg I (0 : Fin 1)) : (negFlow p (0 : Fin 1) ![h] Ψ).const x =
    if x.1.1 = x.1.2 then (h : K) * columnForm p (0 : Fin 1) Ψ x.1 (.inl 0, .inl 0) else 0 := by
  change (if x.1.1 = x.1.2 then ∑ s, (rowFlow I ![h] s : K) * columnForm p 0 Ψ x.1 (s, s) else 0) = _
  rw [Fintype.sum_sum_type, Fin.sum_univ_one, Finset.sum_eq_zero fun a _ => by
    rw [show rowFlow I ![h] (.inr a) = 0 from rfl, Int.cast_zero, zero_mul], add_zero,
    show rowFlow I ![h] (.inl 0) = h from rfl, Int.cast_natCast]

/-- The constant of the flow for the current `Ê_oo` is `h(Ψ - d)`, where `d = M - L` is the superdimension of `I`. -/
theorem negFlow_const_one_inl [Algebra ℚ K] (h : ℕ) :
    (negFlow p (0 : Fin 1) ![h] Ψ).const ⟨(.inl 0, .inl 0), (deg_one_column _).le⟩ = h * (Ψ - sdim K p) := by
  rw [negFlow_const_one, ite_eq_left rfl, columnForm, ite_eq_left ⟨deg_one_column _, deg_one_column _, rfl⟩,
    columnDim_one]
  refine congrArg ((h : K) * ·) ?_
  simp only [strForm, strace, rowParity, Sum.elim_inl, sgn_even, and_self, ite_true]
  ring

/-- The constant of the flow for the current `Ê_ab` of `𝔤𝔩(M|L)` is `(-1)^{|a|} h δ_ab`. -/
theorem negFlow_const_one_inr [Algebra ℚ K] (h : ℕ) (a b : I) :
    (negFlow p (0 : Fin 1) ![h] Ψ).const ⟨(.inr a, .inr b), (deg_one_column _).le⟩ =
      if a = b then h * sgn K (p a) else 0 := by
  rw [negFlow_const_one]
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left rfl, ite_eq_left rfl, columnForm, ite_eq_left ⟨deg_one_column _, deg_one_column _,
      Subsingleton.elim _ _⟩, columnDim_one]
    simp [strForm, strace, rowParity, sgn_even]
  · rw [ite_eq_right hab, ite_eq_right fun h => hab (Sum.inr_injective h)]

end W1Infinity.BRST.Hook
