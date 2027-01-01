module

public import W1Infinity.FormalCalculus.CrossKinetic
public import W1Infinity.Degenerate.MiuraPairs
import Mathlib.Tactic.Ring

/-!
# Crossing a surface at a fixed incoming exponent

A crossing sends an incoming monomial of index d-k to the coefficient of index d.
The two line ends on the spectator give such a crossing by summing their
regular part over diagonals. The support bound is independent of d.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Degenerate

open VertexAlgebraTools FormalCalculus GeneratingFunctions W1Infinity.W1Inf Filter
open Finset (range)

variable {R : Type*} [Field R] [Algebra ℚ R] {ε₁ ε₂ ψ : R} {M M' N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] [AddCommGroup N] [Module R N]
  {φ : ℤ → N →ₗ[R] M'} {χ : ℤ → M →ₗ[R] N}
  {μ s s' t : R}

/-- The maps on a spectator for a line of parameter ε, input exponent t and output exponent u. -/
structure IsCrossing (a b z : R) [VertexModule R (W1Inf R a b z) M] [VertexModule R (W1Inf R a b z) M']
    (ε ε' t u : R) (D : ℤ → ℤ → M →ₗ[R] M') : Prop where
  bounded : ∀ v, ∃ K : ℤ, ∀ k d : ℤ, k < K → D k d v = 0
  current : ∀ m k d : ℤ, ∀ v, modeJ a b z M' m (D k d v) =
    D k d (modeJ a b z M m v) + ε' • D (k-m) (d-m) v - ε' • D (k-m) d v
  energy : ∀ k d : ℤ, ∀ v, ∀ᶠ l : ℕ in atTop, energyOp a b z M' (D k d v) =
    D k d (energyOp a b z M v) -
      ε • ((((k : R) - d - t) * (k + 1 - d - t)) • D (k+2) d v -
        (((d : R) + u + 1) * (d + u + 2)) • D (k+2) (d+2) v) +
      (2 * sigma₃ a b * ε') • ∑ m ∈ range l, ((m : R) + 1) •
        (D (k+m+2) (d+m+2) (modeJ a b z M m v) - modeJ a b z M' (-(m : ℤ)-2) (D (k-m) d v))

variable (h : IsVacuumChannel φ χ μ) (W : CrossWeights μ s' t)

/-- Weighted fusion with a specified incoming exponent. -/
def weightedCrossing (k d : ℤ) : M →ₗ[R] M' where
  toFun v := antiSum (W.row d) (regularPart φ χ μ v) k
  map_add' v w := by
    have e := antiSum_add_smul (W.row d) (1 : R) (h.isBounded v) (h.isBounded w) k
    rw [one_smul] at e
    refine Eq.trans ?_ e
    exact congrArg (fun f => antiSum (W.row d) f k) (funext fun p => funext fun q => by
      rw [← h.mulPower_add_smul', one_smul]; rfl)
  map_smul' c v := by
    have e := antiSum_map (W.row d) (LinearMap.lsmul R M' c) (h.isBounded v) k
    obtain ⟨K, hK⟩ := h.right v
    refine Eq.trans ?_ e.symm
    apply congrArg (fun f => antiSum (W.row d) f k)
    funext p q
    rw [mulPower_map μ _ (K := -K) (fun i j hj => by rw [hK j hj, map_zero])]
    simp [regularPart]

/-- The weighted crossing evaluates by the coefficient formula. -/
theorem weightedCrossing_apply (k d : ℤ) (v : M) :
    weightedCrossing h W k d v = antiSum (W.row d) (regularPart φ χ μ v) k := rfl

/-- The crossing has a lower bound on each input. -/
theorem weightedCrossing_bounded (v : M) : ∃ K : ℤ, ∀ k d : ℤ, k < K → weightedCrossing h W k d v = 0 := by
  obtain ⟨n, hn⟩ := h.isBounded v
  refine ⟨-n-n, fun k d hk => ?_⟩
  rw [weightedCrossing_apply, antiSum]
  exact finsum_eq_zero_of_forall_eq_zero fun j => by rw [regularPart, hn _ _ (by omega), smul_zero]

omit [Algebra ℚ R] in
private theorem row_shift (F : ℤ → ℤ → M') (k d i j : ℤ) :
    antiSum (W.row d) (fun p q => F (p+i) (q+j)) k = antiSum (W.row (d+j)) F (k+i+j) := by
  rw [antiSum_shift]
  exact congrArg (fun g => antiSum g F (k+i+j)) (funext fun q => by
    rw [CrossWeights.row, CrossWeights.row, show d-(q-j) = d+j-q by omega])

variable [VertexModule R (W1Inf R ε₁ ε₂ ψ) M] [VertexModule R (W1Inf R ε₁ ε₂ ψ) M']
  [VertexModule R (W1Inf R ε₁ ε₂ ψ) N] {ε ε' : R}
  (h1 : IsInsertion ε₁ ε₂ ψ (leftEnd ε ε' s) (fieldOp φ))
  (h2 : IsInsertion ε₁ ε₂ ψ (rightEnd ε ε' s') (fieldOp χ))

include h1 h2

/-- The current commutator with a crossing is the sum of its contributions on the two factors. -/
theorem modeJ_weightedCrossing (m k d : ℤ) (v : M) :
    modeJ ε₁ ε₂ ψ M' m (weightedCrossing h W k d v) =
      weightedCrossing h W k d (modeJ ε₁ ε₂ ψ M m v) +
      ε' • weightedCrossing h W (k-m) (d-m) v - ε' • weightedCrossing h W (k-m) d v := by
  simp only [weightedCrossing_apply]
  unfold regularPart
  let F := mulPower μ fun i j => φ i (χ j v)
  have r := row_shift W F k d 0 (-m)
  have l := row_shift W F k d (-m) 0
  simp only [add_zero, ← sub_eq_add_neg] at r l
  rw [antiSum_map _ _ (h.isBounded v), ← r, ← l]
  have b1 : IsBounded fun p q => F p (q-m) := by
    obtain ⟨K, hK⟩ := h.isBounded v
    exact ⟨K + m.natAbs, fun p q hpq => hK _ _ (by omega)⟩
  have b2 : IsBounded fun p q => F (p-m) q := by
    obtain ⟨K, hK⟩ := h.isBounded v
    exact ⟨K + m.natAbs, fun p q hpq => hK _ _ (by omega)⟩
  have e := antiSum_add_smul (W.row d) (-ε')
    ((h.isBounded (modeJ ε₁ ε₂ ψ M m v)).add_smul b1 ε') b2 k
  rw [antiSum_add_smul _ _ (h.isBounded _) b1, neg_smul, ← sub_eq_add_neg] at e
  rw [← e]
  refine congrArg (fun f => antiSum _ f _) (funext fun p => funext fun q => ?_)
  rw [neg_smul, ← sub_eq_add_neg]
  exact modeJ_regularPart h1 h2 h m p q v

/-- The two line identities for a crossing of arbitrary order μ minus one. -/
theorem isCrossing_pair (hs : s + s' + μ = 0) (hμ : μ ≠ 0) (hε : ε' * ε = 1) :
    IsCrossing ε₁ ε₂ ψ ε ε' t (t + 1 - μ) (weightedCrossing h W) := by
  refine ⟨weightedCrossing_bounded h W, modeJ_weightedCrossing h W h1 h2, ?_⟩
  intro i d v
  have hT := isBounded_kinetic h1 h2 h hε v
  have kin := W.kinetic hμ hT (h.isBounded v) (fun p q => by
    obtain ⟨K, hK⟩ := h.right v
    exact mulPower_kinetic (Φ := fun i j => φ i (χ j v)) hs (K := -K)
      (fun i j hj => by rw [hK j hj, map_zero]) p q) i d
  simp only [weightedCrossing_apply]
  unfold regularPart
  rw [show (d : R) + (t + 1 - μ) + 1 = d + t + 2 - μ by ring,
    show (d : R) + (t + 1 - μ) + 2 = d + t + 3 - μ by ring, ← kin]
  -- a common bound for all arrays
  obtain ⟨K₁, hK₁⟩ := h.exists_bound (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) v
  obtain ⟨K₂, hK₂⟩ := hT
  let K := K₁ + K₂
  let g := W.row d
  filter_upwards [eventually_sum_smul (Finset.Icc (-(K : ℤ)) (i + K)) g fun q _ =>
    energyOp_regularPart h1 h2 h (i - q) q v] with k hk
  have e1 := antiSum_eq_sum g (f := regularPart φ χ μ v) (K := K) (fun p q hpq => (hK₁ p q (by omega)).1) (i)
  have e2 := antiSum_eq_sum g (f := regularPart φ χ μ (energyOp ε₁ ε₂ ψ M v)) (K := K)
    (fun p q hpq => (hK₁ p q (by omega)).2.1) (i)
  have e3 := antiSum_eq_sum g (K := K) (fun p q hpq => hK₂ p q (by omega)) (i)
  change energyOp ε₁ ε₂ ψ M' (antiSum g (regularPart φ χ μ v) (i)) =
    antiSum g (regularPart φ χ μ (energyOp ε₁ ε₂ ψ M v)) (i) - ε • antiSum g _ (i) + _
  rw [e1, e2, e3, hk]
  congr 2
  refine Finset.sum_congr rfl fun m _ => ?_
  have e4 := antiSum_eq_sum g (f := fun p q => regularPart φ χ μ (modeJ ε₁ ε₂ ψ M m v) p (q + m + 2)) (K := K)
    (fun p q hpq => (hK₁ p q (by omega)).2.2 m) (i)
  have e5 := antiSum_eq_sum g (f := fun p q => regularPart φ χ μ v (p - m) q) (K := K)
    (fun p q hpq => (hK₁ (p - m) q (by omega)).1) (i)
  rw [← e4, ← e5]
  congr 2
  · have e := row_shift W (regularPart φ χ μ (modeJ ε₁ ε₂ ψ M m v)) i d 0 (m+2)
    simp only [add_zero, ← add_assoc] at e
    exact e
  · have e := row_shift W (regularPart φ χ μ v) i d (-m) 0
    simp only [add_zero, ← sub_eq_add_neg] at e
    exact congrArg _ e

end W1Infinity.Degenerate
