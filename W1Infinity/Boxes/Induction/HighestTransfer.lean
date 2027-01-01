module

public import W1Infinity.Boxes.Induction.LegPrefix
import Mathlib.Tactic.Ring
public import W1Infinity.Yangian.VertexModules.M2Action
import W1Infinity.Boxes.TensorProducts.TensorProjection
import W1Infinity.Yangian.Restriction.HighestGraph
import W1Infinity.Yangian.InducedModules.VacuumPrefix

/-!
# Transferring M2 relations between levels

Tensor on the left by a vacuum to match the target level. This
preserves the M2 action. Equality of highest functions then gives
inclusion of the annihilators when the target is simple.
-/

@[expose] public section

namespace W1Infinity

open VertexAlgebraTools GeneratingFunctions W1Infinity.W1Inf W1Inf.RationalModules Yangian

/-- The effect of a vacuum factor on the reflected divisor. -/
theorem ReflectedDivisor.change {K : Type*} [Field K] {σ z c : K} {Z Q : Multiset K}
    {p q : ℕ → K} (hσ : σ ≠ 0) (hp : ReflectedDivisor σ z Z Q p) (hq : ReflectedDivisor σ (c+z) Z Q q) :
    q = GeneratingFunctions.mulSeq σ (vacSeq c) (GeneratingFunctions.shiftSeq (-(σ*c)) p) := by
  unfold ReflectedDivisor at *
  have hv : GeneratingFunctions.HasDivisor σ (vacSeq c) {-(σ*c)} {0} := (hasZerosPoles_ite σ c).hasDivisor
  have h := hv.mulSeq (hp.shiftSeq (-(σ*c)))
  simp only [Multiset.map_cons, Multiset.map_map, Function.comp_def, sub_self, zero_add, Multiset.singleton_add] at h hq
  have e : (fun y : K => -(σ*z) - y + -(σ*c)) = (fun y : K => -(σ*(c+z)) - y) := by
    ext y
    ring
  rw [e, Multiset.cons_swap] at h
  exact hq.unique hσ (hasDivisor_cons.mp h)

end W1Infinity

namespace W1Infinity.W1Inf

open VertexAlgebraTools GeneratingFunctions VertexSuperAlgebra IrreducibleModule Yangian.Shifted
open VertexModule (IsIrreducible)
open scoped TensorProduct

attribute [local instance] tensorModule VertexModule.adjoint

variable {K M N : Type*} [Field K] [Algebra ℚ K] {a b z t : K}
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  [VertexModule K (W1Inf K a b z) M] [VertexModule K (W1Inf K a b t) N]
  {ω η : ℕ → K} {v : M} {u : N} {P Z : Multiset K}

local notation "σ" => sigma₃ a b

private theorem noHigher_simple {h : K} (hh : modeL a b t N 0 u = h • u) (hu : u ≠ 0)
    (hN : IsIrreducible K (W1Inf K a b t) N) : NoHigherSubmodule a b t N h := by
  intro S hs he
  rcases hN.eq_bot_or_eq_top _ hs with e | e
  · exact e
  · rw [e] at he
    exact (hu (eq_zero_of_mem_iSup (add_succ_ne_self h) hh (he Submodule.mem_top))).elim

/-- Let the functions of two highest weight vectors `v` and `u`, at the levels `z` and `t`, come from the same zeros
and poles by reflection (`ReflectedDivisor`), and let the module of `u` be irreducible. Then every element of the
algebra of M2 branes that annihilates `v` annihilates `u`. -/
theorem IsHighestWeight.transfer (hσ : (σ) ≠ 0)
    (hv : IsHighestWeight a b z M ω v) (hv0 : v ≠ 0) (hp : ReflectedDivisor (σ) z Z P (highestPsi a b z ω))
    (hu : IsHighestWeight a b t N η u) (hu0 : u ≠ 0) (hq : ReflectedDivisor (σ) t Z P (highestPsi a b t η))
    (hN : IsIrreducible K (W1Inf K a b t) N) (d : M2 (sigma₂ a b) (σ))
    (hd : m2Action a b z M d v = 0) : m2Action a b t N d u = 0 := by
  obtain ⟨c, rfl⟩ : ∃ c, t = c+z := ⟨t-z, (sub_add_cancel t z).symm⟩
  have hV := isHighestWeight_vac a b c
  obtain ⟨θ, hw, he⟩ := hV.exists_tensor vac_ne_zero hv hv0
  rw [show highestPsi a b c 0 = Yangian.vacSeq c from funext (highestPsi_vac a b c)] at he
  obtain rfl : θ = η := highestPsi_injective _ _ _ (he.trans (hp.change hσ hq).symm)
  obtain ⟨h, hh⟩ := hu.exists_modeL_zero
  refine hw.relations_of_noHigher (RationalModules.tmul_ne_zero vac_ne_zero hv0) hu hh hu0
    (noHigher_simple hh hu0 hN) (m2ToYangian _ _ d) ?_
  change m2Action a b (c+z) (W1Inf K a b c ⊗[K] M) d (vac (𝕜 := K) ⊗ₜ[K] v) = 0
  rw [m2Action_vac_tmul, hd, TensorProduct.tmul_zero]

end W1Infinity.W1Inf
