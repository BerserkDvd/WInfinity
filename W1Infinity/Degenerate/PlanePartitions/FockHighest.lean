module

public import W1Infinity.Degenerate.GroundTensor
public import W1Infinity.Yangian.HighestWeight.RationalModules
import W1Infinity.Boxes.Modules.ShiftedModules

/-!
# Highest weights of the concrete Fock modules

The map from the shifted vacuum to the Heisenberg module commutes
with every coefficient defining the shift. The image of the vacuum
therefore has the same highest weights. Keep the pairs of zeros and
poles in tensor order, including cancelling pairs.
-/

@[expose] public section

namespace W1Infinity.Degenerate.GroundTensor

open VertexAlgebraTools W1Infinity.Fock VertexSuperAlgebra GeneratingFunctions W1Infinity.W1Inf RationalModules
open scoped TensorProduct

attribute [local instance] tensorModule

variable {K : Type*} [Field K] [Algebra ℚ K] {a b z t : K}

/-- A nonzero highest vector with the given list of roots. -/
def HasPairs (X : GroundTensor a b z) (l : List (K × K)) : Prop :=
  X.vector ≠ 0 ∧ ∃ ω, IsHighestWeight a b z X.carrier ω X.vector ∧
    HasZerosPoles (sigma₃ a b) (highestPsi a b z ω) l

variable (hz : z ≠ 0) (hc : centralCharge a b z = 1) (p : K)

local notation "φ" => oneBoson hz hc
local notation "q" => (p * z⁻¹)
local notation "U" => W1Inf K a b z
local notation "H" => FreeBosons K 1 z
local notation "j" => (FreeBosons.J (κ := z) (0 : Fin 1))

private theorem coeff (k : ℕ) (x : U) :
    (φ) (shiftCoeff (R := K) ((q) • J a b z) k x) = shiftCoeff (R := K) ((q) • j) k ((φ) x) := by
  have e : (φ) ((q) • J a b z) = (q) • j := by rw [map_smul, oneBoson_J]
  rw [ModuleShift.map_shiftCoeff (φ) (ModuleShift.isCurrent_smul (q) (isCurrent_J a b z))
    (ModuleShift.prod_zero_smul (q) (current_zero a b z)) (κ' := (q)^2 * z), e]
  · rw [e]
    exact ModuleShift.isCurrent_smul (q) boson_isCurrent
  · rw [e]
    exact ModuleShift.prod_zero_smul (q) boson_zero

private theorem fock_map (n : ℤ) (x y : U) :
    (φ) (((PointedModule.vacuum a b z).shift (q)).isVertexModule.act n x y) =
      VertexModule.act (R := K) (M := FockSpace hz hc p) n x ((φ) y) := by
  change (φ).toLinearMap (finiteSum fun k : ℕ => prod (𝕜 := K) (n - k) (shiftCoeff (R := K) ((q) • J a b z) k x) y) =
    finiteSum fun k : ℕ => prod (𝕜 := K) (n - k) (shiftCoeff (R := K) ((q) • j) k ((φ) x)) ((φ) y)
  rw [map_finiteSum (φ).toLinearMap]
  · exact finiteSum_congr fun k => ((φ).map_prod _ _ _).trans (by rw [coeff hz hc p])
  · obtain ⟨N, hN⟩ := ModuleShift.exists_shiftCoeff (ModuleShift.isCurrent_smul (q) (isCurrent_J a b z))
      (ModuleShift.prod_zero_smul (q) (current_zero a b z))
      (ModuleShift.exists_isKilledByModes_smul (q) (exists_isNil a b)) x
    exact ⟨N, fun k hk => by rw [hN k hk, map_zero, LinearMap.zero_apply]⟩

/-- The ground state has the simple pole p/z. -/
theorem pairs_boson : (boson hz hc p).HasPairs [(-(sigma₃ a b*z) + (q), q)] := by
  let P := (PointedModule.vacuum a b z).shift (q)
  let g : P.carrier →ₗ[K] FockSpace hz hc p := (φ).toLinearMap
  have hv : g P.vector = fockVac hz hc p := (φ).map_vac
  have hh := P.isHighestWeight.map (f := g) (fock_map hz hc p)
  rw [hv] at hh
  refine ⟨fun e => ?_, P.weights, hh, ?_⟩
  · have h := fockCovac_vac hz hc p
    rw [show fockVac hz hc p = 0 from e, map_zero] at h
    exact zero_ne_one h
  · change HasZerosPoles (sigma₃ a b) ((PointedModule.vacuum a b z).shift (q)).psi _
    rw [PointedModule.psi_shift, funext PointedModule.psi_vacuum]
    simpa only [List.map_singleton, zero_add] using (hasZerosPoles_ite (sigma₃ a b) z).shiftSeq (q)

/-- A factor to the right shifts by the level of the prefix. -/
theorem HasPairs.tensor {X : GroundTensor a b z} {Y : GroundTensor a b t} {l r : List (K × K)}
    (h : X.HasPairs l) (k : Y.HasPairs r) :
    (X.tensor Y).HasPairs (l ++ r.map fun x => (x.1 + -(sigma₃ a b*z), x.2 + -(sigma₃ a b*z))) := by
  obtain ⟨hx, ω, hω, hl⟩ := h
  obtain ⟨hy, η, hη, hr⟩ := k
  let P : PointedModule a b z :=
    { carrier := X.carrier, vector := X.vector, weights := ω, vector_ne_zero := hx, isHighestWeight := hω }
  let Q : PointedModule a b t :=
    { carrier := Y.carrier, vector := Y.vector, weights := η, vector_ne_zero := hy, isHighestWeight := hη }
  refine ⟨(P.tensor Q).vector_ne_zero, (P.tensor Q).weights, (P.tensor Q).isHighestWeight, ?_⟩
  change HasZerosPoles _ (P.tensor Q).psi _
  rw [PointedModule.psi_tensor]
  exact hl.mulSeq (hr.shiftSeq _)

end W1Infinity.Degenerate.GroundTensor
