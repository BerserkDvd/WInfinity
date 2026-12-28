module

public import W1Infinity.Character
public import W1Infinity.Foundation.Grading
public import W1Infinity.LowSpin

/-!
# The grading of `W_{1+∞}` by conformal weight

The spaces `W1Inf.wt R ε₁ ε₂ ψ n` of vectors of conformal weight `n` form a grading of `W_{1+∞}` in the sense of
`WeightGrading`, over every base ring and for all parameters (`W1Inf.weightGrading`). It has all the properties that
a vertex operator algebra of CFT type asks of its grading, and it is compatible with the conformal vector:

* `W1Inf.weightGrading_free`: the space of weight `n` is free, with a basis of the monomials of weight `n`;
* `W1Inf.weightGrading_finiteType`: it is finitely generated. Its rank is the number of monomials of weight `n`
  (`W1Inf.finrank_wt`), whose generating function is MacMahon's function `∏ₖ (1 - qᵏ)^(-k)` (`macMahon_mul_prod`);
* `W1Inf.weightGrading_cftType`: there are no vectors of negative weight, and the space of weight `0` is spanned by
  the vacuum;
* `W1Inf.weightGrading_isCompatible`: the conformal vector `T = W1Inf.stress` has weight `2`, and `L₀ = T₍₁₎` acts on
  the space of weight `n` as multiplication by `n`.

So for all `ε₁, ε₂, ψ ∈ ℂ` the algebra `W_{1+∞}` satisfies the axioms on the grading in the definition of a vertex
operator algebra in the library Lean_VOA of F. K. Popov and L. Rastelli (arXiv:2611.06616).

## Proofs

The spaces of weight `n` are spanned by basis vectors, and the projection `W1Inf.wtProj n` keeps the basis vectors of
weight `n` and removes the others; this gives the direct sum. Freeness and finiteness come from the basis
`W1Inf.wtBasis` of the monomials of weight `n`, which form a finite set. The space of weight `0` is spanned by the
vacuum by `W1Inf.eq_smul_vac`, and `W1Inf.stress_one` says that `L₀` is the weight.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA VertexSuperAlgebra
open Foundation

namespace W1Inf

variable (R : Type*) [CommRing R] [Algebra ℚ R] (ε₁ ε₂ ψ : R)

/-- `W_{1+∞}` is the direct sum of its spaces of fixed conformal weight. -/
theorem isInternal_wt : DirectSum.IsInternal (wt R ε₁ ε₂ ψ) := by
  classical
  refine isInternal_of_proj _ wtProj wtProj_mem (fun _ _ hx => wtProj_of_mem hx)
    (fun _ _ _ hde hx => wtProj_of_mem_ne hde hx) fun x => ?_
  obtain ⟨S, -, hS⟩ := wt_decomp x
  exact ⟨S, hS⟩

/-- **The grading of `W_{1+∞}` by conformal weight**, over every base ring and for all parameters. The space of
weight `n` is `wt R ε₁ ε₂ ψ n`, spanned by the basis vectors of the monomials of weight `n`. -/
def weightGrading : WeightGrading R (W1Inf R ε₁ ε₂ ψ) where
  wt := wt R ε₁ ε₂ ψ
  isInternal := isInternal_wt R ε₁ ε₂ ψ
  vac_mem := vac_mem_wt
  prod_mem hx hy n := prod_mem_wt hx hy n

/-- The space of weight `n` of the grading is `wt R ε₁ ε₂ ψ n`. -/
@[simp] theorem weightGrading_wt : (weightGrading R ε₁ ε₂ ψ).wt = wt R ε₁ ε₂ ψ := rfl

/-- There are no nonzero vectors of negative weight. -/
theorem wt_eq_bot {n : ℤ} (hn : n < 0) : wt R ε₁ ε₂ ψ n = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun _ hx => eq_zero_of_wt_neg hn hx

/-- The spaces of fixed weight are free: the monomials of weight `n` are a basis. -/
theorem weightGrading_free : (weightGrading R ε₁ ε₂ ψ).Free := by
  intro n
  rcases lt_or_ge n 0 with hn | hn
  · rw [weightGrading_wt, wt_eq_bot R ε₁ ε₂ ψ hn]
    infer_instance
  · obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    exact Module.Free.of_basis (wtBasis R ε₁ ε₂ ψ d)

/-- The spaces of fixed weight are finitely generated: there are finitely many monomials of weight `n`. -/
theorem weightGrading_finiteType : (weightGrading R ε₁ ε₂ ψ).FiniteType := by
  intro n
  rcases lt_or_ge n 0 with hn | hn
  · rw [weightGrading_wt, wt_eq_bot R ε₁ ε₂ ψ hn]
    infer_instance
  · obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    exact Module.Finite.of_basis (wtBasis R ε₁ ε₂ ψ d)

/-- The grading is of CFT type: the space of weight `0` is spanned by the vacuum, and there are no vectors of
negative weight. -/
theorem weightGrading_cftType : (weightGrading R ε₁ ε₂ ψ).CFTType := by
  refine ⟨le_antisymm (fun x hx => ?_) ?_, fun n hn => wt_eq_bot R ε₁ ε₂ ψ hn⟩
  · rw [eq_smul_vac hx]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact vac_mem_wt

/-- The conformal vector `W1Inf.stress` of `W1Inf.virasoro` is compatible with the grading: it has weight `2`, and
`L₀` acts on the space of weight `n` as multiplication by `n`. -/
theorem weightGrading_isCompatible : (weightGrading R ε₁ ε₂ ψ).IsCompatible (virasoro ε₁ ε₂ ψ) := by
  refine ⟨stress_mem_wt ε₁ ε₂ ψ, fun {n} {v} hv => ?_⟩
  rcases lt_or_ge n 0 with hn | hn
  · rw [eq_zero_of_wt_neg hn hv, map_zero, smul_zero]
  · obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [virasoroElement_mode_apply, zero_add, Int.cast_natCast]
    exact stress_one ε₁ ε₂ ψ hv

end W1Inf

end W1Infinity
