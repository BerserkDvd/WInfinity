module

public import W1Infinity.Yangian.Modes.ModeSteps
public import W1Infinity.Yangian.CurrentSequence
import W1Infinity.WeightGrading
import VertexAlgebraTools.Algebra.Eigenvectors

/-!
# Equivalence of the vertex and lowering bounds on vertex modules

The generator estimate extends to homogeneous states by the iterate
identity. The sum of the good weight spaces is closed under all vertex
products. Independence of the weight spaces then recovers the desired
bound one weight at a time.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open VertexAlgebraTools GeneratingFunctions VertexSuperAlgebra Yangian.AffineYangian

variable {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]
  {a b z : R} [VertexModule R (W1Inf R a b z) M] {F : ℤ → Submodule R M}

local notation "W" => W1Inf R a b z
local notation "act" => VertexModule.act (R := R) (V := W) (M := M)

/-- A filtration compatible with all homogeneous fields. -/
def ModeSteps (a b z : R) {M : Type*} [AddCommGroup M] [Module R M]
    [VertexModule R (W1Inf R a b z) M] (F : ℤ → Submodule R M) : Prop :=
  ∀ d : ℤ, ∀ x ∈ wt R a b z d, ∀ n : ℤ,
    VertexModule.act (R := R) (M := M) n x ∈ energyStep F (n+1-d)

/-- The modes of the generating fields have the prescribed filtration shifts. -/
theorem ModeSteps.generators (h : ModeSteps a b z F) : GeneratorSteps a b z F where
  current n := by simpa only [modeJ, add_sub_cancel_right] using h _ _ J_mem_wt n
  stress n := by simpa only [modeL, show n+1+1-2 = n by omega] using h _ _ (stress_mem_wt a b z) (n+1)
  third n := by simpa only [modeV, show n+2+1-3 = n by omega] using h _ _ (spin3_mem_wt a b z) (n+2)

private def goodStates (F : ℤ → Submodule R M) (d : ℤ) : Submodule R (W) :=
  wt R a b z d ⊓ ⨅ n : ℤ, (energyStep F (n+1-d)).comap (act n)

private theorem good_iff {d : ℤ} {x : W} :
    x ∈ goodStates F d ↔ x ∈ wt R a b z d ∧ ∀ n, act n x ∈ energyStep F (n+1-d) := by
  simp only [goodStates, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap]

private theorem good_prod (k : ℤ) {d e : ℤ} {x y : W} (hx : x ∈ goodStates F d) (hy : y ∈ goodStates F e) :
    prod (𝕜 := R) k x y ∈ goodStates F (d+e-k-1) := by
  obtain ⟨hx, h₁⟩ := good_iff.mp hx
  obtain ⟨hy, h₂⟩ := good_iff.mp hy
  refine good_iff.mpr ⟨prod_mem_wt hx hy k, fun n i v hv => ?_⟩
  rw [VertexModule.iterate_formula]
  apply finiteSum_mem
  intro j
  refine Submodule.smul_mem _ _ (sub_mem ?_ (Submodule.smul_mem _ _ ?_))
  · have h := h₁ (k-j) _ _ (h₂ (n+j) _ _ hv)
    convert h using 2
    omega
  · have h := h₂ (n+k-j) _ _ (h₁ j _ _ hv)
    convert h using 2
    omega

/-- The three fields suffice to test the filtration rule on every homogeneous state. -/
theorem GeneratorSteps.modes (h : GeneratorSteps a b z F) : ModeSteps a b z F := by
  let S : ℤ → Submodule R (W) := goodStates F
  have hS : (⨆ d, S d) = ⊤ := by
    refine eq_top_of_mem (Submodule.mem_iSup_of_mem 0 (good_iff.mpr ⟨vac_mem_wt, ?_⟩)) ?_
      (Submodule.mem_iSup_of_mem 1 (good_iff.mpr ⟨J_mem_wt, ?_⟩))
      (Submodule.mem_iSup_of_mem 2 (good_iff.mpr ⟨stress_mem_wt a b z, ?_⟩))
      (Submodule.mem_iSup_of_mem 3 (good_iff.mpr ⟨spin3_mem_wt a b z, ?_⟩))
    · intro n
      rw [VertexModule.act_vac]
      split
      · rename_i hn
        subst n
        simpa using one_mem_energyStep F
      · exact zero_mem _
    · intro k x y hx hy
      induction hx using Submodule.iSup_induction' with
      | zero => rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
      | add x x' _ _ h₁ h₂ => rw [map_add, LinearMap.add_apply]; exact add_mem h₁ h₂
      | mem d x hx =>
        induction hy using Submodule.iSup_induction' with
        | zero => rw [map_zero]; exact zero_mem _
        | add y y' _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
        | mem e y hy => exact Submodule.mem_iSup_of_mem (d+e-k-1) (good_prod k hx hy)
    · intro n
      simpa [modeJ] using h.current n
    · intro n
      simpa [modeL, show n+1-2 = n-1 by omega] using h.stress (n-1)
    · intro n
      simpa [modeV, show n+1-3 = n-2 by omega] using h.third (n-2)
  intro d x hx
  have hle (i : ℤ) : S i ≤ wt R a b z i := inf_le_left
  have hm := VertexAlgebraTools.mem_of_mem_iSup_of_le (isInternal_wt R a b z).submodule_iSupIndep hle
    (show x ∈ ⨆ i, S i by rw [hS]; exact Submodule.mem_top) hx
  exact (good_iff.mp hm).2

/-- A weak module admits a nonnegative energy filtration if and only if its
Yangian action satisfies the uniform bound on words in the lowering currents. -/
theorem lowerBounded_iff_modeSteps (a b z : R) (M : Type*) [AddCommGroup M] [Module R M]
    [VertexModule R (W1Inf R a b z) M] :
    LowerBounded (yangianAction a b z M) ↔
      ∃ F : ℤ → Submodule R M, EnergyFiltration F ∧ ModeSteps a b z F := by
  constructor
  · intro h
    exact ⟨_, h.filtration _, (generatorSteps_canonical a b z M).modes⟩
  · rintro ⟨G, hG, hs⟩
    refine lowerBounded_of_filtration _ hG fun j => ?_
    rw [yangianAction_f]
    exact hs.generators.lower j

universe u

/-- Over a field and at any nonzero level there are weak modules outside the filtered subcategory. -/
theorem exists_not_lowerBounded {K : Type u} [Field K] [Algebra ℚ K] (a b z : K) (hz : z ≠ 0) :
    ∃ (N : Type u) (_ : AddCommGroup N) (_ : Module K N) (_ : VertexModule K (W1Inf K a b z) N),
      ¬ LowerBounded (yangianAction a b z N) := by
  obtain ⟨N, _, _, _, x, hx⟩ := exists_unbounded_lowering a b z hz
  refine ⟨N, _, _, inferInstance, fun h => ?_⟩
  obtain ⟨d, hd⟩ := h.nilpotent _ x 0
  exact hx d hd

end W1Infinity.W1Inf
