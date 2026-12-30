module

public import W1Infinity.Boxes.BoxModel
public import W1Infinity.Boxes.PartialFractions
public import W1Infinity.Boxes.SkewPartition

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The box model of the finite extensions of a set of boxes

Let `ε₁`, `ε₂` be linearly independent over `ℚ`, `ε₃ = -ε₁ - ε₂` and `φ(u) = ∏ᵢ (u + εᵢ)/(u - εᵢ)`. Let `h_b` be the
weight of the box `b`, and let `S` be a set of boxes, possibly infinite. The function

    ψ(u) = (u + σ₃ψ) ∏_{z ∈ Z} (u - z)/∏_{p ∈ P} (u - p),

where `P` has one element more than `Z`, belongs to `S` if the order of the pole of `ψ(u)/(u + σ₃ψ)` at the weight `h_b`
of every box `b` is the number `S.pole b = 1 + ∑ᵢ depth(b + eⱼ + eₖ) - ∑ᵢ depth(b + eᵢ)`, and if there are no other
poles (`BoxSet.HasDivisor`).

* `hasDivisor_empty`: the function `(u + σ₃ψ)/u` of the vacuum belongs to the empty set.
* `BoxSet.HasDivisor.divisorSeq_eq_sum`: the partial fractions of a function that belongs to `S`. All poles of the
  quotient by `u + σ₃ψ` are simple, and they are the weights of the boxes that can be added to `S` or removed from it
  (`BoxSet.pole_eq_one_iff`).

Suppose that the function `ψ(u)` belongs to the set `S₀`.

* `SkewPartition.hasDivisor`: then `ψ(u) ∏_{b ∈ T} φ(u - h_b)` belongs to `S₀ ∪ T`, for every finite extension `T`. This
  follows from the formula for the number of the boxes of a given weight (`SkewPartition.count_weights`).
* `skewModel`: the finite extensions of `S₀` are the configurations of a box model (`Yangian.BoxModel`). One may allow
  only the boxes `b` with a property `A`, if the other boxes have the weight `-σ₃ψ`: the factor `u + σ₃ψ` cancels the
  poles at their weights. For the same reason the boxes that can be removed from `S₀` itself must have the weight
  `-σ₃ψ`.

With all boxes allowed, the configurations for `S₀ = ∅` are the plane partitions, and the model describes the vacuum
module (`planePartitionModel`). For `S₀ = legs Λ` it describes the module of all plane partitions with the legs `Λ`
(`legsModel`). For general `S₀`, with the boxes of the weight `-σ₃ψ` forbidden, the residues at boxes that can be added
are not zero, and the model describes the irreducible module with the highest weight `ψ(u)` (`exists_basis_skewStates`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools PartialFractions GeneratingFunctions W1Infinity.Yangian
open PowerSeries (C X)

variable {K : Type*} [Field K]

/-! ### Functions with given zeros and poles -/

/-- The eigenvalues `χ_n` of the `ψ_n` for the function `ψ(u) = (u + σ₃ψ) ∏_{z ∈ Z} (u - z)/∏_{p ∈ P} (u - p)`, where
`P` has one element more than `Z`. -/
def divisorSeq (ε₁ ε₂ ψ : K) (Z P : Multiset K) (n : ℕ) : K :=
  (sigma₃ ε₁ ε₂)⁻¹ * PowerSeries.coeff (n + 1) ((1 + C (sigma₃ ε₁ ε₂ * ψ) * X) *
    ((Z.map fun z => 1 - C z * X).prod * (P.map invOneSub).prod))

/-- The function of the sequence `divisorSeq ε₁ ε₂ ψ Z P` in terms of `y = u⁻¹`:
`(1 + σ₃ψy) ∏_{z ∈ Z} (1 - zy)/∏_{p ∈ P} (1 - py)`. -/
theorem psiSeries_divisorSeq {ε₁ ε₂ : K} (hσ : sigma₃ ε₁ ε₂ ≠ 0) (ψ : K) (Z P : Multiset K) :
    psiSeries (sigma₃ ε₁ ε₂) (divisorSeq ε₁ ε₂ ψ Z P) =
      (1 + C (sigma₃ ε₁ ε₂ * ψ) * X) * ((Z.map fun z => 1 - C z * X).prod * (P.map invOneSub).prod) := by
  ext n
  cases n with
  | zero => simp [psiSeries, map_multiset_prod, invOneSub, Function.comp_def]
  | succ n => rw [coeff_succ_psiSeries, divisorSeq, mul_inv_cancel_left₀ hσ]

/-- `∏_{p ∈ P} (1 - py) ψ(u)` is the product `(1 + σ₃ψy) ∏_{z ∈ Z} (1 - zy)` for the zeros `-σ₃ψ` and `z ∈ Z`, where
`ψ(u)` is the function of the sequence `divisorSeq ε₁ ε₂ ψ Z P`. -/
theorem prod_mul_psiSeries_divisorSeq {ε₁ ε₂ : K} (hσ : sigma₃ ε₁ ε₂ ≠ 0) (ψ : K) (Z P : Multiset K) :
    (P.map fun p => 1 - C p * X).prod * psiSeries (sigma₃ ε₁ ε₂) (divisorSeq ε₁ ε₂ ψ Z P) =
      ((-(sigma₃ ε₁ ε₂ * ψ) ::ₘ Z).map fun z => 1 - C z * X).prod := by
  rw [psiSeries_divisorSeq hσ, Multiset.map_cons, Multiset.prod_cons, map_neg]
  linear_combination (1 + C (sigma₃ ε₁ ε₂ * ψ) * X) * (Z.map fun z => 1 - C z * X).prod *
    prod_one_sub_mul_prod_invOneSub P

/-- The function `(u + σ₃ψ) ∏_{z ∈ Z} (u - z)/∏_{p ∈ P} (u - p)` has the zeros `-σ₃ψ` and `z ∈ Z` and the poles
`p ∈ P`. -/
theorem hasDivisor_divisorSeq {ε₁ ε₂ : K} (hσ : sigma₃ ε₁ ε₂ ≠ 0) (ψ : K) {Z P : Multiset K}
    (hc : Multiset.card P = Multiset.card Z + 1) :
    GeneratingFunctions.HasDivisor (sigma₃ ε₁ ε₂) (divisorSeq ε₁ ε₂ ψ Z P) (-(sigma₃ ε₁ ε₂ * ψ) ::ₘ Z) P :=
  ⟨by rw [Multiset.card_cons, hc], prod_mul_psiSeries_divisorSeq hσ ψ Z P⟩

/-- Boxes of the weights `h ∈ Λ` give the additional zeros `h - εᵢ` and poles `h + εᵢ`. -/
theorem boxPsi_divisorSeq {ε₁ ε₂ : K} (hσ : sigma₃ ε₁ ε₂ ≠ 0) (ψ : K) (Z P Λ : Multiset K) :
    boxPsi ε₁ ε₂ (divisorSeq ε₁ ε₂ ψ Z P) Λ =
      divisorSeq ε₁ ε₂ ψ (Z + boxZeros ε₁ ε₂ Λ) (P + boxPoles ε₁ ε₂ Λ) := by
  refine psiSeries_injective hσ ?_
  rw [psiSeries_boxPsi hσ, psiSeries_divisorSeq hσ, psiSeries_divisorSeq hσ, prod_boxSeries, Multiset.map_add,
    Multiset.map_add, Multiset.prod_add, Multiset.prod_add]
  ring

/-- The multiplicity of `s` among the zeros `h - εᵢ`, `h ∈ Λ`. -/
theorem count_boxZeros [DecidableEq K] (ε₁ ε₂ : K) (Λ : Multiset K) (s : K) :
    (boxZeros ε₁ ε₂ Λ).count s = ∑ i, Λ.count (s + ![ε₁, ε₂, eps₃ ε₁ ε₂] i) := by
  have h : ∀ a, (Λ.map (· - a)).count s = Λ.count (s + a) := fun a => by
    simpa using Multiset.count_map_eq_count' (· - a) Λ sub_left_injective (s + a)
  simp [boxZeros, h, Fin.sum_univ_three]

/-- The multiplicity of `s` among the poles `h + εᵢ`, `h ∈ Λ`. -/
theorem count_boxPoles [DecidableEq K] (ε₁ ε₂ : K) (Λ : Multiset K) (s : K) :
    (boxPoles ε₁ ε₂ Λ).count s = ∑ i, Λ.count (s - ![ε₁, ε₂, eps₃ ε₁ ε₂] i) := by
  have h : ∀ a, (Λ.map (· + a)).count s = Λ.count (s - a) := fun a => by
    simpa using Multiset.count_map_eq_count' (· + a) Λ (add_left_injective a) (s - a)
  simp [boxPoles, h, Fin.sum_univ_three]

/-! ### The function of a set of boxes -/

open Classical in
/-- The function `(u + σ₃ψ) ∏_{z ∈ Z} (u - z)/∏_{p ∈ P} (u - p)` belongs to the set `S`: up to common elements the
multisets `Z` and `P` are the zeros and the poles that are prescribed by the numbers `S.pole b`. -/
structure BoxSet.HasDivisor (S : BoxSet) (ε₁ ε₂ : K) (Z P : Multiset K) : Prop where
  /-- There is one pole more than zeros. -/
  card_eq : Multiset.card P = Multiset.card Z + 1
  /-- The order of the pole at the weight of the box `b` is `S.pole b`. -/
  count_boxWeight : ∀ b, (P.count (boxWeight ε₁ ε₂ b) : ℤ) - Z.count (boxWeight ε₁ ε₂ b) = S.pole b
  /-- There are no poles at points that are not the weight of a box. -/
  count_le : ∀ s, (∀ b, boxWeight ε₁ ε₂ b ≠ s) → P.count s ≤ Z.count s

section HasDivisor

variable {ε₁ ε₂ : K} {S : BoxSet} {Z P : Multiset K} {b : Box}

open Classical in
/-- The weights of the boxes that can be added or removed are simple poles: they occur once more in `P` than in `Z`. -/
theorem BoxSet.HasDivisor.count_eq_add_one (h : S.HasDivisor ε₁ ε₂ Z P) (hb : S.IsAddable b ∨ S.IsRemovable b) :
    P.count (boxWeight ε₁ ε₂ b) = Z.count (boxWeight ε₁ ε₂ b) + 1 := by
  have h1 := h.count_boxWeight b
  rw [S.pole_eq_one_iff.mpr ⟨b, hb, by simp [SameLine]⟩] at h1
  omega

/-- The weights of the boxes that can be added or removed belong to `P`. -/
theorem BoxSet.HasDivisor.boxWeight_mem (h : S.HasDivisor ε₁ ε₂ Z P) (hb : S.IsAddable b ∨ S.IsRemovable b) :
    boxWeight ε₁ ε₂ b ∈ P := by
  classical
  exact Multiset.count_pos.mp (by rw [h.count_eq_add_one hb]; exact Nat.succ_pos _)

variable [Algebra ℚ K] (hε : LinearIndependent ℚ ![ε₁, ε₂])

include hε

/-- The function `(u + σ₃ψ)/u` belongs to the empty set. -/
theorem hasDivisor_empty : (∅ : BoxSet).HasDivisor ε₁ ε₂ 0 {0} := by
  classical
  refine ⟨by simp, fun b => ?_, fun s hs => ?_⟩
  · simp [BoxSet.pole_empty, Multiset.count_singleton, ← boxWeight_eq_iff_sameLine hε, boxWeight_zero, eq_comm]
  · rw [Multiset.count_singleton, ite_eq_right fun h => hs 0 (by rw [h, boxWeight_zero])]
    exact Nat.zero_le _

open Classical in
/-- **Partial fractions of a function that belongs to `S`.** The sum is over the simple poles, the weights of the boxes
that can be added to `S` or removed from it. The factor `s + σ₃ψ` is the value of `u + σ₃ψ` at the pole. -/
theorem BoxSet.HasDivisor.divisorSeq_eq_sum (h : S.HasDivisor ε₁ ε₂ Z P) (ψ : K) (n : ℕ) :
    divisorSeq ε₁ ε₂ ψ Z P n =
      ∑ s ∈ P.toFinset.filter fun s => ∃ b, (S.IsAddable b ∨ S.IsRemovable b) ∧ boxWeight ε₁ ε₂ b = s,
        (sigma₃ ε₁ ε₂)⁻¹ * (s + sigma₃ ε₁ ε₂ * ψ) * (diffProd Z s / diffProd P s) * s ^ n := by
  rw [divisorSeq, prod_mul_prod_invOneSub h.card_eq (fun s hs => ?_) fun s hs => ?_, Finset.mul_sum, map_sum,
    Finset.mul_sum]
  · refine Finset.sum_congr rfl fun s _ => ?_
    simp only [add_mul, one_mul, mul_assoc, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, invOneSub,
      PowerSeries.coeff_mk]
    ring
  · obtain ⟨-, b, hb, rfl⟩ := Finset.mem_filter.mp hs
    exact h.count_eq_add_one hb
  · by_cases hs' : ∃ b, boxWeight ε₁ ε₂ b = s
    · -- the order of the pole is at most one, and it is not one
      obtain ⟨b, rfl⟩ := hs'
      have h1 := h.count_boxWeight b
      have h2 := S.pole_le_one b
      have h3 : S.pole b ≠ 1 := fun h3 => by
        obtain ⟨c, hc, hl⟩ := S.pole_eq_one_iff.mp h3
        have e := (boxWeight_eq_iff_sameLine hε).mpr hl
        exact hs (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (e ▸ h.boxWeight_mem hc), c, hc, e⟩)
      omega
    · exact h.count_le s (not_exists.mp hs')

end HasDivisor

/-! ### Finite extensions -/

namespace SkewPartition

variable {S₀ : BoxSet} {T : SkewPartition S₀} {b : Box}

/-- The residue at `u = s` of the function `∏_{z ∈ Z} (u - z)/∏_{p ∈ P} (u - p) · ∏_{b ∈ T} φ(u - h_b)`, if it has a
simple pole at `s`. -/
def residue (ε₁ ε₂ : K) (Z P : Multiset K) (T : SkewPartition S₀) (s : K) : K :=
  diffProd (Z + boxZeros ε₁ ε₂ (T.weights ε₁ ε₂)) s / diffProd (P + boxPoles ε₁ ε₂ (T.weights ε₁ ε₂)) s

/-- The residues are different from zero. -/
theorem residue_ne_zero (ε₁ ε₂ : K) (Z P : Multiset K) (T : SkewPartition S₀) (s : K) :
    T.residue ε₁ ε₂ Z P s ≠ 0 :=
  div_ne_zero (diffProd_ne_zero _ _) (diffProd_ne_zero _ _)

variable {ε₁ ε₂ : K} {Z P : Multiset K}

/-- The residue at the weight of a box changes its sign when the box is added. -/
theorem residue_insertBox (hσ : sigma₃ ε₁ ε₂ ≠ 0) (h : T.toBoxSet.IsAddable b) :
    (T.insertBox b h).residue ε₁ ε₂ Z P (boxWeight ε₁ ε₂ b) = -T.residue ε₁ ε₂ Z P (boxWeight ε₁ ε₂ b) := by
  obtain ⟨⟨h1, h2⟩, h3⟩ : (ε₁ ≠ 0 ∧ ε₂ ≠ 0) ∧ eps₃ ε₁ ε₂ ≠ 0 := by simpa [sigma₃] using hσ
  set s := boxWeight ε₁ ε₂ b with hs
  -- the additional zeros `s - εᵢ` give the factors `εᵢ`, and the additional poles `s + εᵢ` the factors `-εᵢ`
  have hsub : ∀ {a : K}, a ≠ 0 → diffProd {s - a} s = a := fun ha => by
    rw [diffProd_singleton (by simpa using ha), sub_sub_cancel]
  have hadd : ∀ {a : K}, a ≠ 0 → diffProd {s + a} s = -a := fun ha => by
    rw [diffProd_singleton (by simpa using ha), sub_add_cancel_left]
  simp only [residue, boxZeros, boxPoles, weights_insertBox, ← hs, ← Multiset.singleton_add, Multiset.map_add,
    Multiset.map_singleton, diffProd_add, hsub h1, hsub h2, hsub h3, hadd h1, hadd h2, hadd h3]
  field_simp

/-- The finite extension of `S₀` with a given multiset of weights, if there is one. -/
def ofWeights (S₀ : BoxSet) (ε₁ ε₂ : K) : Multiset K → SkewPartition S₀ := Function.invFun (weights ε₁ ε₂)

variable [Algebra ℚ K] (hε : LinearIndependent ℚ ![ε₁, ε₂])

include hε

/-- An extension is determined by the multiset of its weights. -/
theorem ofWeights_weights (T : SkewPartition S₀) : ofWeights S₀ ε₁ ε₂ (T.weights ε₁ ε₂) = T :=
  Function.leftInverse_invFun (weights_injective hε) T

/-- **The function of a finite extension.** If `ψ(u)` belongs to `S₀`, then `ψ(u) ∏_{b ∈ T} φ(u - h_b)` belongs to
`S₀ ∪ T`. -/
theorem hasDivisor (hS : S₀.HasDivisor ε₁ ε₂ Z P) (T : SkewPartition S₀) : T.toBoxSet.HasDivisor ε₁ ε₂
    (Z + boxZeros ε₁ ε₂ (T.weights ε₁ ε₂)) (P + boxPoles ε₁ ε₂ (T.weights ε₁ ε₂)) := by
  classical
  refine ⟨by simp [boxZeros, boxPoles, hS.card_eq]; ring, fun b => ?_, fun s hs => ?_⟩
  · -- the additional poles at `h_b` come from the boxes of `T` with the weights `h_b - εᵢ = h_{b + eⱼ + eₖ}`, and the
    -- additional zeros from the boxes with the weights `h_b + εᵢ = h_{b + eᵢ}`
    have h := hS.count_boxWeight b
    simp only [BoxSet.pole, Multiset.count_add, count_boxZeros, count_boxPoles, ← boxWeight_add_single,
      ← boxWeight_add_compl, Nat.cast_add, Nat.cast_sum, count_weights hε, Finset.sum_sub_distrib] at h ⊢
    linear_combination h
  · have h0 : (boxPoles ε₁ ε₂ (T.weights ε₁ ε₂)).count s = 0 := by
      rw [count_boxPoles]
      refine Finset.sum_eq_zero fun i _ => Multiset.count_eq_zero.mpr fun h => ?_
      obtain ⟨b, -, hb⟩ := Multiset.mem_map.mp h
      exact hs (b + Pi.single i 1) (by rw [boxWeight_add_single, hb, sub_add_cancel])
    rw [Multiset.count_add, Multiset.count_add, h0, add_zero]
    exact (hS.count_le s hs).trans (Nat.le_add_right _ _)

end SkewPartition

/-! ### The box model -/

section Model

open SkewPartition

variable [Algebra ℚ K] {ε₁ ε₂ : K} (hε : LinearIndependent ℚ ![ε₁, ε₂]) {S₀ : BoxSet} {Z P : Multiset K}

include hε

open Classical in
/-- **The box model of the finite extensions of `S₀`.** The configurations are the finite extensions `T` of `S₀` that
consist of allowed boxes, the boxes `b` with `A b`. The other boxes, and the boxes that can be removed from `S₀`, must
have the weight `-σ₃ψ`. Then the function `ψ(u) ∏_{b ∈ T} φ(u - h_b)` has no other poles than those at the allowed boxes
that can be added to `S₀ ∪ T` and at the boxes of `T` that can be removed. -/
def skewModel (hS : S₀.HasDivisor ε₁ ε₂ Z P) (ψ : K) {A : Box → Prop}
    (hA : ∀ b, ¬A b → sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b = 0)
    (hrem : ∀ b, S₀.IsRemovable b → sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b = 0) :
    BoxModel ε₁ ε₂ (divisorSeq ε₁ ε₂ ψ Z P) where
  mem := {Λ | ∃ T : SkewPartition S₀, (∀ b ∈ T.added, A b) ∧ T.weights ε₁ ε₂ = Λ}
  add Λ := (P + boxPoles ε₁ ε₂ Λ).toFinset.filter fun s =>
    ∃ b, A b ∧ (ofWeights S₀ ε₁ ε₂ Λ).toBoxSet.IsAddable b ∧ boxWeight ε₁ ε₂ b = s
  rem Λ := (P + boxPoles ε₁ ε₂ Λ).toFinset.filter fun s =>
    ∃ b ∈ (ofWeights S₀ ε₁ ε₂ Λ).added, (ofWeights S₀ ε₁ ε₂ Λ).toBoxSet.IsRemovable b ∧ boxWeight ε₁ ε₂ b = s
  res Λ s := (sigma₃ ε₁ ε₂)⁻¹ * (s + sigma₃ ε₁ ε₂ * ψ) * (ofWeights S₀ ε₁ ε₂ Λ).residue ε₁ ε₂ Z P s
  zero_mem := ⟨∅, fun _ h => absurd h (Finset.notMem_empty _), weights_empty ε₁ ε₂⟩
  mem_add := by
    rintro _ ⟨T, hT, rfl⟩ s
    simp only [ofWeights_weights hε, Finset.mem_filter, Multiset.mem_toFinset]
    constructor
    · rintro ⟨-, b, hs, hb, rfl⟩
      exact ⟨T.insertBox b hb, (Finset.forall_mem_insert _ _ _).mpr ⟨hs, hT⟩, weights_insertBox ε₁ ε₂ hb⟩
    · rintro ⟨T', hT', h⟩
      obtain ⟨b, hb, rfl, rfl⟩ := exists_of_weights_eq_cons hε h
      exact ⟨(T.hasDivisor hε hS).boxWeight_mem (.inl hb), b, hT' b (mem_insertBox hb), hb, rfl⟩
  mem_rem := by
    rintro _ ⟨T, hT, rfl⟩ s
    simp only [ofWeights_weights hε, Finset.mem_filter, Multiset.mem_toFinset]
    constructor
    · rintro ⟨-, b, hb, hr, rfl⟩
      exact ⟨_, ⟨T.eraseBox b hr hb, fun c hc => hT c (Finset.mem_of_mem_erase hc), rfl⟩, weights_eraseBox ε₁ ε₂ hr hb⟩
    · rintro ⟨_, ⟨T', -, rfl⟩, h⟩
      obtain ⟨b, hb, rfl, rfl⟩ := exists_of_weights_eq_cons hε h
      have hr := isRemovable_insertBox hb
      exact ⟨(hasDivisor hε hS _).boxWeight_mem (.inr hr), b, mem_insertBox hb, hr, rfl⟩
  disjoint := by
    rintro _ ⟨T, -, rfl⟩
    simp only [ofWeights_weights hε]
    exact Finset.disjoint_filter.mpr fun _ _ ⟨b, _, hb, e⟩ ⟨c, _, hc, e'⟩ =>
      BoxSet.boxWeight_ne hε hb hc (e.trans e'.symm)
  boxPsi_eq := by
    rintro _ ⟨T, -, rfl⟩ n
    simp only [ofWeights_weights hε]
    rw [boxPsi_divisorSeq (sigma₃_ne_zero_of_independent hε), (T.hasDivisor hε hS).divisorSeq_eq_sum hε,
      ← Finset.sum_union]
    · refine (Finset.sum_subset (Finset.union_subset ?_ ?_) fun s hs hs' => ?_).symm
      · exact Finset.monotone_filter_right _ fun s _ ⟨b, _, hb, e⟩ => ⟨b, .inl hb, e⟩
      · exact Finset.monotone_filter_right _ fun s _ ⟨b, _, hb, e⟩ => ⟨b, .inr hb, e⟩
      · -- the other poles have the weight `-σ₃ψ`, and the factor `u + σ₃ψ` cancels them
        obtain ⟨h, b, hb, rfl⟩ := Finset.mem_filter.mp hs
        have h0 : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b = 0 := by
          by_contra h0
          refine hs' (Finset.mem_union.mpr (hb.imp (fun hb => ?_) fun hb => ?_))
          · exact Finset.mem_filter.mpr ⟨h, b, not_not.mp fun hb' => h0 (hA b hb'), hb, rfl⟩
          · refine Finset.mem_filter.mpr ⟨h, b, not_not.mp fun hb' => h0 (hrem b ?_), hb, rfl⟩
            exact ⟨hb.1.resolve_right hb', fun c hc hc' => hb.2 c hc (.inl hc')⟩
        rw [add_comm (boxWeight ε₁ ε₂ b), h0]
        ring
    · exact Finset.disjoint_filter.mpr fun _ _ ⟨b, _, hb, e⟩ ⟨c, _, hc, e'⟩ =>
        BoxSet.boxWeight_ne hε hb hc (e.trans e'.symm)
  res_cons := by
    rintro _ ⟨T, -, rfl⟩ s hs
    simp only [ofWeights_weights hε, Finset.mem_filter] at hs
    obtain ⟨-, b, -, hb, rfl⟩ := hs
    rw [← weights_insertBox ε₁ ε₂ hb, ofWeights_weights hε, ofWeights_weights hε,
      residue_insertBox (sigma₃_ne_zero_of_independent hε) hb, mul_neg]
  exists_rem := by
    rintro _ ⟨T, -, rfl⟩ h
    obtain ⟨b, hb, hr⟩ := T.exists_isRemovable fun h' => h (by rw [h', weights_empty])
    refine ⟨boxWeight ε₁ ε₂ b, ?_⟩
    simp only [ofWeights_weights hε, Finset.mem_filter, Multiset.mem_toFinset]
    exact ⟨(T.hasDivisor hε hS).boxWeight_mem (.inr hr), b, hb, hr, rfl⟩
  diamond := by
    rintro _ ⟨T, -, rfl⟩ s t hst ⟨T₁, hT₁, h₁⟩ ⟨T₂, hT₂, h₂⟩
    obtain ⟨b, hb, rfl, rfl⟩ := exists_of_weights_eq_cons hε h₁
    obtain ⟨b', hb', rfl, rfl⟩ := exists_of_weights_eq_cons hε h₂
    refine ⟨(T.insertBox b' hb').insertBox b (isAddable_insertBox hb' hb fun e => hst (e ▸ rfl)), ?_, ?_⟩
    · exact (Finset.forall_mem_insert _ _ _).mpr ⟨hT₁ b (mem_insertBox hb), hT₂⟩
    · rw [weights_insertBox, weights_insertBox]
  codiamond := by
    rintro _ ⟨T, hT, rfl⟩ s hs t ht hst
    simp only [ofWeights_weights hε, Finset.mem_filter] at hs ht
    obtain ⟨-, b, hb, hr, rfl⟩ := hs
    obtain ⟨-, b', hb', hr', rfl⟩ := ht
    have hmem : b' ∈ (T.eraseBox b hr hb).added := Finset.mem_erase.mpr ⟨fun e => hst (e ▸ rfl), hb'⟩
    have h := isRemovable_eraseBox hr hb hr' hmem
    refine ⟨_, ⟨(T.eraseBox b hr hb).eraseBox b' h hmem, fun c hc => ?_, rfl⟩, ?_⟩
    · exact hT c (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc))
    · rw [weights_eraseBox ε₁ ε₂ hr hb, weights_eraseBox ε₁ ε₂ h hmem]
  rem_sep := by
    rintro _ ⟨T, -, rfl⟩ s hs t ht -
    simp only [ofWeights_weights hε, Finset.mem_filter] at hs ht
    obtain ⟨-, b, -, hb, rfl⟩ := hs
    obtain ⟨-, b', -, hb', rfl⟩ := ht
    exact hb.boxWeight_sub_ne hε hb'

variable (hS : S₀.HasDivisor ε₁ ε₂ Z P) (ψ : K) {A : Box → Prop}
  (hA : ∀ b, ¬A b → sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b = 0)
  (hrem : ∀ b, S₀.IsRemovable b → sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b = 0) (T : SkewPartition S₀) (s : K)

/-- The configurations are the multisets of the weights of the extensions that consist of allowed boxes. -/
theorem skewModel_mem : (skewModel hε hS ψ hA hrem).mem =
    {Λ | ∃ T : SkewPartition S₀, (∀ b ∈ T.added, A b) ∧ T.weights ε₁ ε₂ = Λ} := rfl

/-- The boxes that can be added to the configuration of `T` are the allowed boxes that can be added to `S₀ ∪ T`. -/
theorem skewModel_add : s ∈ (skewModel hε hS ψ hA hrem).add (T.weights ε₁ ε₂) ↔
    ∃ b, A b ∧ T.toBoxSet.IsAddable b ∧ boxWeight ε₁ ε₂ b = s := by
  classical
  change s ∈ Finset.filter _ _ ↔ _
  simp only [ofWeights_weights hε, Finset.mem_filter, Multiset.mem_toFinset, and_iff_right_iff_imp]
  rintro ⟨b, -, hb, rfl⟩
  exact (T.hasDivisor hε hS).boxWeight_mem (.inl hb)

/-- The boxes that can be removed from the configuration of `T` are the boxes of `T` that can be removed from
`S₀ ∪ T`. -/
theorem skewModel_rem : s ∈ (skewModel hε hS ψ hA hrem).rem (T.weights ε₁ ε₂) ↔
    ∃ b ∈ T.added, T.toBoxSet.IsRemovable b ∧ boxWeight ε₁ ε₂ b = s := by
  classical
  change s ∈ Finset.filter _ _ ↔ _
  simp only [ofWeights_weights hε, Finset.mem_filter, Multiset.mem_toFinset, and_iff_right_iff_imp]
  rintro ⟨b, -, hb, rfl⟩
  exact (T.hasDivisor hε hS).boxWeight_mem (.inr hb)

/-- The residue `r_T(s)` is `(s + σ₃ψ)/σ₃` times the number `T.residue ε₁ ε₂ Z P s`, which is different from zero
(`SkewPartition.residue_ne_zero`). -/
theorem skewModel_res : (skewModel hε hS ψ hA hrem).res (T.weights ε₁ ε₂) s =
    (sigma₃ ε₁ ε₂)⁻¹ * (s + sigma₃ ε₁ ε₂ * ψ) * T.residue ε₁ ε₂ Z P s :=
  congrArg (fun T : SkewPartition S₀ => _ * T.residue ε₁ ε₂ Z P s) (ofWeights_weights hε T)

end Model

end W1Infinity
