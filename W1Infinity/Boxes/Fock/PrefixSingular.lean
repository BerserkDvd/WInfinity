module

public import W1Infinity.Boxes.TensorProducts.TensorHighestVectors
public import W1Infinity.Boxes.TensorProducts.TensorSingular
public import W1Infinity.Yangian.Restriction.HighestGraph
import Mathlib.Algebra.CharP.Algebra
import W1Infinity.Boxes.Recognition.LowestVectors

/-!
# A vacuum tensor factor without higher singular vectors

A nonzero submodule in positive relative degrees would have a highest vector.
Projection to the second highest line detects a plane partition in the vacuum
factor. If the shifted zeros avoid the box weights this partition is empty,
which contradicts positivity of the degree.
-/

@[expose] public section

namespace W1Infinity

open VertexAlgebraTools VertexSuperAlgebra GeneratingFunctions W1Infinity.W1Inf BoxSet
open VertexModule (IsSubmodule IsIrreducible)
open scoped TensorProduct

attribute [local instance] tensorModule VertexModule.adjoint

variable {K P : Type*} [Field K] [Algebra ℚ K] [AddCommGroup P] [Module K P]
  {a b z c : K} [VertexModule K (W1Inf K a b c) P] {η : ℕ → K} {w : P}

local notation "W" => W1Inf K a b z
local notation "U" => (W) ⊗[K] P
local notation "Ω" => (vac (𝕜 := K) : W)
local notation "L" => modeL a b (z+c) (U) 0

variable (hab : LinearIndependent ℚ ![a, b]) (hz : ∀ x : Box, sigma₃ a b * z + boxWeight a b x ≠ 0)
  (hP : IsIrreducible K (W1Inf K a b c) P) (hw : IsHighestWeight a b c P η w) (hw0 : w ≠ 0)

include hab hz hP hw hw0

private theorem highest_in_prefix {S : Submodule K (U)}
    (hS : IsSubmodule K (W1Inf K a b (z+c)) S) (h0 : S ≠ ⊥) {h : K}
    (hsum : S ≤ ⨆ n : ℕ, (L).eigenspace (h + (n+1))) :
    ∃ x ∈ S, x ≠ 0 ∧ ∃ ω, IsHighestWeight a b (z+c) (U) ω x := by
  have _ : CharZero K := algebraRat.charZero K
  have hs : S ≤ ⨆ n : ℕ, (L).eigenspace (h + n) := by
    refine hsum.trans (iSup_le fun n => ?_)
    rw [← Nat.cast_succ]
    exact le_iSup (fun k : ℕ => (L).eigenspace (h + k)) (n+1)
  obtain ⟨φ, hφw, hφ⟩ := hw.exists_functional_eq_one (hP.generated_eq_top hw0) hw0
  obtain ⟨n, hn0, hn⟩ := exists_lowest_eigenspace hS h0 hs
  have h1 : ∀ k, ∀ x ∈ S ⊓ (L).eigenspace (h+n), yangianPsi a b (z+c) (U) k x ∈
      S ⊓ (L).eigenspace (h+n) := fun k x hx => ⟨(hS.yangian_mem k hx.1).2.2,
        Module.End.mem_eigenspace_iff.mpr (modeL_zero_yangianPsi (Module.End.mem_eigenspace_iff.mp hx.2) k)⟩
  let ξ := fun t : PlanePartition => Yangian.boxPsi a b (Yangian.vacSeq z) (t.weights a b)
  have hξ : Function.Injective ξ :=
    (Yangian.boxPsi_injective (sigma₃_ne_zero_of_independent hab) _).comp (PlanePartition.weights_injective hab)
  have hy (t : PlanePartition) (j : ℕ) :
      yangianPsi a b z (W) j (boxBasis hab z t) = ξ t j • boxBasis hab z t := by
    rw [boxBasis_apply, yangianPsi_boxState]
  have hm := (isSimple_of_forall_boxWeight hab z hz).isIrreducible.generated_eq_top vac_ne_zero
  obtain ⟨x, hx, hx0, hx'⟩ := exists_isHighestWeight_mem_of_basis (isHighestWeight_vac a b z)
    hm hw hw0 hP hφw hφ h1 hn (boxBasis hab z) hy hξ hn0
  exact ⟨x, hx.1, hx0, hx'⟩

/-- No submodule in positive degrees when the zeros of the second factor avoid the translated box weights. -/
theorem noHigher_vacuum_prefix {Z Q : Multiset K}
    (hd : GeneratingFunctions.HasDivisor (sigma₃ a b) (highestPsi a b c η) Z Q)
    (hZ : ∀ x : Box, boxWeight a b x + sigma₃ a b * z ∉ Z) {h : K}
    (hh : L ((Ω) ⊗ₜ[K] w) = h • ((Ω) ⊗ₜ[K] w)) : NoHigherSubmodule a b (z+c) (U) h := by
  have _ : CharZero K := algebraRat.charZero K
  intro S hS hsum
  by_contra h0
  obtain ⟨x, hx, hx0, ω, hω⟩ := highest_in_prefix hab hz hP hw hw0 hS h0 hsum
  have hσ := sigma₃_ne_zero_of_independent hab
  have hv := isHighestWeight_vac a b z
  have hM := (isSimple_of_forall_boxWeight hab z hz).isIrreducible
  have hvac : highestPsi a b z 0 = divisorSeq a b z 0 {0} := by
    rw [divisorSeq_empty hσ]; exact funext (highestPsi_vac a b z)
  obtain ⟨T, he, ht⟩ := exists_state_of_highest_tensor hab (hasDivisor_empty hab)
    (fun _ h => h.1.elim) hM hv vac_ne_zero hvac hP hw hw0 hd hx0 hω
  have hT : T.1.added = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr ?_
    intro y hy
    obtain ⟨d, h₁, _, h₂⟩ := SkewPartition.exists_isRemovable_ge hy
    exact hZ d (ht d h₁ h₂)
  have heig := modeL_zero_of_highestPsi_eq_mulSeq hσ hv hw (RationalModules.tmul_ne_zero vac_ne_zero hw0) hh hω he
  simp only [SkewPartition.weights, hT, Multiset.card_map, Finset.card_val, Finset.card_empty, Nat.cast_zero,
    add_zero] at heig
  exact hx0 (VertexAlgebraTools.eq_zero_of_mem_iSup
    (μ := fun n : ℕ => h + (n + 1)) (fun n => add_ne_left.mpr (by exact_mod_cast Nat.succ_ne_zero n))
    heig (hsum hx))

end W1Infinity
