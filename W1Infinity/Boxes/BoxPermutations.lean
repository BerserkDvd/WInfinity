module

public import W1Infinity.Boxes.DegenerateModules
public import W1Infinity.Boxes.BoxExtension

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import W1Infinity.Boxes.CornerTriality

/-!
# Permutations of the three directions

The three parameters `ε₁, ε₂, ε₃` with `ε₁ + ε₂ + ε₃ = 0` belong to the three directions in the space of the boxes. This
file describes what happens to boxes, legs, plane partitions and their functions if the three directions are permuted
and the parameters are multiplied by a common factor `t ≠ 0`.

Let `π` be a permutation of the three directions, and let `ε'ᵢ = tε_{π(i)}`. The box `b` corresponds to the box `b ∘ π`
with the coordinates `b_{π(1)}, b_{π(2)}, b_{π(3)}` (`permBox`). A set of boxes is permuted in the same way.

* `boxWeight_permute`: the weight of the box `b ∘ π` for the parameters `ε'` is `t` times the weight of `b` for the
  parameters `ε`.
* `permLegs`: the permuted legs. The cross section of the leg in the direction `i` is `Λ_{π(i)}` if `π` is the identity
  or a cyclic permutation, and the transposed diagram of `Λ_{π(i)}` if `π` is a transposition. `comp_mem_legs_iff`: the
  box `b ∘ π` belongs to the permuted legs if and only if `b` belongs to the legs `Λ`. The permuted legs for the three
  transpositions are `permLegs_swap_zero_one`, `permLegs_swap_one_two` and `permLegs_swap_zero_two`.
* `legsSeq_permLegs`: **the function of the legs.** Let `ε₁`, `ε₂` be linearly independent over `ℚ`. The eigenvalues of
  the operators `ψ_n` that belong to the permuted legs, the parameters `ε'` and the level `t⁻²ψ` are the eigenvalues
  that belong to `Λ`, `ε` and `ψ`, multiplied by `t^{n-2}`.
* `boxPsi_permute`: if the eigenvalues for two states are related in this way, then so are the eigenvalues after boxes
  of the weights `h`, respectively `th`, have been added. So the relation holds for all plane partitions with these
  legs.
* `AvoidStates.permEquiv`: the bijection between the plane partitions with the legs `Λ` that do not contain a box `N`
  and the plane partitions with the permuted legs that do not contain the box `N ∘ π`.

*Proofs.* The function that belongs to a set of boxes is determined by its zeros and poles, and the order of the pole at
the weight of a box is a symmetric expression in the three directions (`BoxSet.pole`). So this order does not change
under permutations (`BoxSet.pole_comp`), and the function of the legs does not depend on the way in which the legs are
cut into rows (`legsSeq_eq`). The factor `t` changes a function `f(u)` to `f(u/t)`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open BoxSet W1Inf
open Yangian (invOneSub boxSeries boxPsi psiSeries coeff_succ_psiSeries constantCoeff_psiSeries)
open PowerSeries (rescale coeff coeff_rescale coeff_C coeff_mk rescale_X C X)

/-! ### Boxes and sets of boxes -/

section Boxes

variable {π : Equiv.Perm (Fin 3)} {b c : Box}

/-- The permutation of the three coordinates `b ↦ b ∘ π` as a bijection of the set of the boxes. -/
def permBox (π : Equiv.Perm (Fin 3)) : Box ≃ Box where
  toFun b := b ∘ π
  invFun b := b ∘ π.symm
  left_inv b := funext fun i => congrArg b (π.apply_symm_apply i)
  right_inv b := funext fun i => congrArg b (π.symm_apply_apply i)

/-- Two boxes lie on the same line if and only if this holds after a permutation of the coordinates. -/
theorem BoxSet.sameLine_comp_iff : SameLine (b ∘ π) (c ∘ π) ↔ SameLine b c := by
  rw [sameLine_iff, sameLine_iff]
  exact exists_congr fun k => π.forall_congr_right (q := fun i => (c i : ℤ) = b i + k)

/-- The smallest coordinate does not change under a permutation of the coordinates. -/
theorem Box.minCoord_comp (b : Box) : Box.minCoord (b ∘ π) = b.minCoord := by
  obtain ⟨i, hi⟩ := b.exists_eq_minCoord
  obtain ⟨j, hj⟩ := Box.exists_eq_minCoord (b ∘ π)
  refine le_antisymm ?_ ?_
  · rw [← hi, ← π.apply_symm_apply i]
    exact Box.minCoord_le (b ∘ π) _
  · rw [← hj]
    exact b.minCoord_le (π j)

variable {S S' : BoxSet} (h : ∀ b : Box, b ∘ π ∈ S'.boxes ↔ b ∈ S.boxes)

include h

/-- **The depth.** Let `S'` arise from the set `S` by a permutation of the coordinates. Then the depth of the box
`b ∘ π` with respect to `S'` is the depth of `b` with respect to `S`. -/
theorem BoxSet.depth_comp (b : Box) : S'.depth (b ∘ π) = S.depth b := by
  have e : {c ∈ S'.boxes | SameLine (b ∘ π) c} = permBox π '' {c ∈ S.boxes | SameLine b c} := by
    ext c
    obtain ⟨c, rfl⟩ := (permBox π).surjective c
    exact ⟨fun ⟨h1, h2⟩ => ⟨c, ⟨(h c).mp h1, sameLine_comp_iff.mp h2⟩, rfl⟩, fun ⟨d, ⟨h1, h2⟩, hd⟩ => by
      obtain rfl := (permBox π).injective hd
      exact ⟨(h d).mpr h1, sameLine_comp_iff.mpr h2⟩⟩
  rw [depth, depth, e, Set.ncard_image_of_injective _ (permBox π).injective, Box.minCoord_comp]

/-- **The orders of the poles.** Let `S'` arise from the set `S` by a permutation of the coordinates. Then the order of
the pole of the function of `S'` at the weight of `b ∘ π` is the order of the pole of the function of `S` at the weight
of `b`. -/
theorem BoxSet.pole_comp (b : Box) : S'.pole (b ∘ π) = S.pole b := by
  refine congrArg₂ (fun x y => 1 + x - y) (Fintype.sum_equiv π _ _ fun i => ?_) (Fintype.sum_equiv π _ _ fun i => ?_)
  · rw [← depth_comp h]
    exact congrArg _ (funext fun j => by simp [Pi.single_apply, π.injective.eq_iff])
  · rw [← depth_comp h]
    exact congrArg _ (funext fun j => by simp [Pi.single_apply, π.injective.eq_iff])

/-- **The first box outside of a set.** Let `S'` arise from the set `S` by a permutation of the coordinates. If `N'` is
the first box on the line of `N` that does not belong to `S`, then `N' ∘ π` is the first box on the line of `N ∘ π` that
does not belong to `S'`. -/
theorem BoxSet.firstOutside_comp (N : Box) : S'.firstOutside (N ∘ π) = S.firstOutside N ∘ π :=
  funext fun i => by rw [firstOutside, depth_comp h]; rfl

end Boxes

/-! ### Legs -/

/-- **The permuted legs.** If `π` is the identity or a cyclic permutation, these are the diagrams `Λ (π i)`, and if `π`
is a transposition, the transposed diagrams. -/
def permLegs (π : Equiv.Perm (Fin 3)) (Λ : Fin 3 → YoungDiagram) (i : Fin 3) : YoungDiagram :=
  if π 1 = π 0 + 1 then Λ (π i) else (Λ (π i)).transpose

/-- The identity and the cyclic permutations satisfy `π(i + 1) = π(i) + 1`, and the transpositions satisfy
`π(i + 1) = π(i) - 1`, modulo three. -/
private theorem perm_add : ∀ (π : Equiv.Perm (Fin 3)) (i : Fin 3),
    if π 1 = π 0 + 1 then π (i + 1) = π i + 1 ∧ π (i + 2) = π i + 2 else π (i + 1) = π i + 2 ∧ π (i + 2) = π i + 1 := by
  decide

/-- **The permutation of the legs.** The box `b ∘ π` belongs to the permuted legs if and only if `b` belongs to the
legs. -/
theorem comp_mem_legs_iff (π : Equiv.Perm (Fin 3)) (Λ : Fin 3 → YoungDiagram) (b : Box) :
    b ∘ π ∈ (legs (permLegs π Λ)).boxes ↔ b ∈ (legs Λ).boxes := by
  refine Iff.trans (exists_congr fun i => ?_) (π.exists_congr_right (q := fun j => (b (j + 1), b (j + 2)) ∈ Λ j))
  have h := perm_add π i
  rw [permLegs, Function.comp_apply, Function.comp_apply]
  split_ifs at h ⊢
  · rw [h.1, h.2]
  · rw [h.1, h.2, YoungDiagram.mem_transpose]
    rfl

/-- The permuted legs for the exchange of the first two directions: `(Λ₂ᵗ, Λ₁ᵗ, Λ₃ᵗ)`. -/
theorem permLegs_swap_zero_one (Λ : Fin 3 → YoungDiagram) :
    permLegs (Equiv.swap 0 1) Λ = ![(Λ 1).transpose, (Λ 0).transpose, (Λ 2).transpose] :=
  funext fun i => by fin_cases i <;> rfl

/-- The permuted legs for the exchange of the last two directions: `(Λ₁ᵗ, Λ₃ᵗ, Λ₂ᵗ)`. -/
theorem permLegs_swap_one_two (Λ : Fin 3 → YoungDiagram) :
    permLegs (Equiv.swap 1 2) Λ = ![(Λ 0).transpose, (Λ 2).transpose, (Λ 1).transpose] :=
  funext fun i => by fin_cases i <;> rfl

/-- The permuted legs for the exchange of the first and the last direction: `(Λ₃ᵗ, Λ₂ᵗ, Λ₁ᵗ)`. -/
theorem permLegs_swap_zero_two (Λ : Fin 3 → YoungDiagram) :
    permLegs (Equiv.swap 0 2) Λ = ![(Λ 2).transpose, (Λ 1).transpose, (Λ 0).transpose] :=
  funext fun i => by fin_cases i <;> rfl

/-! ### Functions -/

section Functions

variable {K : Type*} [Field K] {ε₁ ε₂ ε₁' ε₂' t : K} {π : Equiv.Perm (Fin 3)}

/-- The weight of a box in symmetric form: `h_b = ∑ᵢ bᵢεᵢ`. -/
private theorem boxWeight_eq (ε₁ ε₂ : K) (b : Box) : boxWeight ε₁ ε₂ b = ∑ i, b i * ![ε₁, ε₂, eps₃ ε₁ ε₂] i := by
  rw [Fin.sum_univ_three]
  rfl

variable (hπ : ∀ i, ![ε₁', ε₂', eps₃ ε₁' ε₂'] i = t * ![ε₁, ε₂, eps₃ ε₁ ε₂] (π i))

include hπ

/-- The weight of the box `b ∘ π` for the parameters `ε'ᵢ = tε_{π(i)}` is `th_b`. -/
theorem boxWeight_permute (b : Box) : boxWeight ε₁' ε₂' (b ∘ π) = t * boxWeight ε₁ ε₂ b := by
  rw [boxWeight_eq, boxWeight_eq, Finset.mul_sum]
  exact Fintype.sum_equiv π _ _ fun i => by rw [hπ, Function.comp_apply]; ring

/-- The product of the three parameters is multiplied by `t³`. -/
theorem sigma₃_permute : sigma₃ ε₁' ε₂' = t ^ 3 * sigma₃ ε₁ ε₂ := by
  have h : ∀ a b : K, sigma₃ a b = ∏ i, ![a, b, eps₃ a b] i := fun a b => by rw [Fin.prod_univ_three]; rfl
  rw [h, h, Finset.prod_congr rfl fun i _ => hπ i, Finset.prod_mul_distrib, Finset.prod_const,
    Equiv.prod_comp π ![ε₁, ε₂, eps₃ ε₁ ε₂]]
  rfl

/-- If `ε₁` and `ε₂` are linearly independent over `ℚ`, then so are `ε₁'` and `ε₂'`. -/
theorem linearIndependent_permute [Algebra ℚ K] (ht : t ≠ 0) (hε : LinearIndependent ℚ ![ε₁, ε₂]) :
    LinearIndependent ℚ ![ε₁', ε₂'] := by
  have h0 : ∑ i, ![ε₁, ε₂, eps₃ ε₁ ε₂] i = 0 := by
    rw [Fin.sum_univ_three]
    change ε₁ + ε₂ + (-ε₁ - ε₂) = 0
    ring
  have h1 := (linearIndependent_perm (ε := ![ε₁, ε₂, eps₃ ε₁ ε₂]) h0 hε π).map' (LinearMap.mulLeft ℚ t)
    (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ ht))
  convert h1 using 1
  funext i
  fin_cases i
  · exact hπ 0
  · exact hπ 1

omit hπ in
/-- The substitution `y ↦ ty` in a factor `1 - ay`. -/
private theorem rescale_one_sub (t a : K) : rescale t (1 - C a * X) = 1 - C (t * a) * X := by
  have h : rescale t (C a : PowerSeries K) = C a := by
    ext n
    rw [coeff_rescale, coeff_C]
    split <;> simp_all
  rw [map_sub, map_one, map_mul, h, rescale_X, map_mul]
  ring

omit hπ in
/-- The substitution `y ↦ ty` in the series `1/(1 - ay)`. -/
private theorem rescale_invOneSub (t a : K) : rescale t (invOneSub a) = invOneSub (t * a) := by
  ext n
  rw [coeff_rescale, invOneSub, invOneSub, coeff_mk, coeff_mk, mul_pow]

omit hπ in
/-- The function of a box of the weight `h` in symmetric form, in terms of `y = u⁻¹`:
`∏ᵢ (1 - (h - εᵢ)y)/(1 - (h + εᵢ)y)`. -/
private theorem boxSeries_eq (ε₁ ε₂ h : K) : boxSeries ε₁ ε₂ h =
    (∏ i, (1 - C (h - ![ε₁, ε₂, eps₃ ε₁ ε₂] i) * X)) * ∏ i, invOneSub (h + ![ε₁, ε₂, eps₃ ε₁ ε₂] i) := by
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  rfl

/-- The function of a box of the weight `th` for the parameters `ε'ᵢ = tε_{π(i)}` is the function of a box of the weight
`h` for the parameters `εᵢ`, taken at `u/t`. -/
theorem boxSeries_permute (h : K) : boxSeries ε₁' ε₂' (t * h) = rescale t (boxSeries ε₁ ε₂ h) := by
  rw [boxSeries_eq, boxSeries_eq, map_mul, map_prod, map_prod]
  refine congrArg₂ (· * ·) (Fintype.prod_equiv π _ _ fun i => ?_) (Fintype.prod_equiv π _ _ fun i => ?_)
  · rw [hπ, rescale_one_sub, mul_sub]
  · rw [hπ, rescale_invOneSub, mul_add]

/-- **The function of a state.** Let `χ'_n = t^{n-2}χ_n`. For the parameters `εᵢ` let boxes of the weights `h ∈ W` be
added to a state with the eigenvalues `χ_n`, and for the parameters `ε'ᵢ = tε_{π(i)}` let boxes of the weights `th` be
added to a state with the eigenvalues `χ'_n`. Then the resulting eigenvalues are related in the same way. -/
theorem boxPsi_permute (ht : t ≠ 0) {χ χ' : ℕ → K} (hχ : ∀ n, t ^ 2 * χ' n = t ^ n * χ n) (W : Multiset K) (n : ℕ) :
    t ^ 2 * boxPsi ε₁' ε₂' χ' (W.map (t * ·)) n = t ^ n * boxPsi ε₁ ε₂ χ W n := by
  have hσ := sigma₃_permute hπ
  have h1 : psiSeries (sigma₃ ε₁' ε₂') χ' = rescale t (psiSeries (sigma₃ ε₁ ε₂) χ) := by
    ext n
    rw [coeff_rescale]
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        constantCoeff_psiSeries, constantCoeff_psiSeries, pow_zero, one_mul]
    | succ n =>
      rw [coeff_succ_psiSeries, coeff_succ_psiSeries, hσ]
      linear_combination t * sigma₃ ε₁ ε₂ * hχ n
  have h2 : ((W.map (t * ·)).map (boxSeries ε₁' ε₂')).prod = rescale t (W.map (boxSeries ε₁ ε₂)).prod := by
    rw [map_multiset_prod, Multiset.map_map, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun h _ => boxSeries_permute hπ h)
  rw [boxPsi, boxPsi, h1, h2, ← map_mul, coeff_rescale, hσ, mul_inv]
  field_simp
  ring

omit hπ in
/-- The multiplicity of `ta` in the multiset `tM`. -/
private theorem count_map_mul [DecidableEq K] (ht : t ≠ 0) (M : Multiset K) (a : K) :
    (M.map (t * ·)).count (t * a) = M.count a :=
  Multiset.count_map_eq_count' _ _ (mul_right_injective₀ ht) a

/-- **Zeros and poles.** Let the set `S'` arise from the set `S` by the permutation `π` of the coordinates. If the
function of `S` for the parameters `εᵢ`, without the factor `u + σ₃ψ`, has the zeros `Z` and the poles `P`, then the
function of `S'` for the parameters `ε'ᵢ = tε_{π(i)}`, without this factor, has the zeros `tZ` and the poles `tP`. -/
theorem BoxSet.HasDivisor.permute (ht : t ≠ 0) {S S' : BoxSet}
    (h : ∀ b : Box, b ∘ π ∈ S'.boxes ↔ b ∈ S.boxes) {Z P : Multiset K} (hS : S.HasDivisor ε₁ ε₂ Z P) :
    S'.HasDivisor ε₁' ε₂' (Z.map (t * ·)) (P.map (t * ·)) := by
  classical
  refine ⟨by rw [Multiset.card_map, Multiset.card_map, hS.card_eq], fun b => ?_, fun s hs => ?_⟩
  · obtain ⟨b, rfl⟩ := (permBox π).surjective b
    have h1 := hS.count_boxWeight b
    rw [← pole_comp h b, ← count_map_mul ht, ← count_map_mul ht Z, ← boxWeight_permute hπ] at h1
    convert h1 <;> rfl
  · have h1 := hS.count_le (t⁻¹ * s) fun b hb => hs (b ∘ π) (by
      rw [boxWeight_permute hπ, hb, mul_inv_cancel_left₀ ht])
    rw [← count_map_mul ht, ← count_map_mul ht Z, mul_inv_cancel_left₀ ht] at h1
    convert h1

/-- **The function of the permuted legs.** For the parameters `ε'ᵢ = tε_{π(i)}` and the level `ψ' = t⁻²ψ` the
eigenvalues of the `ψ_n` that belong to the permuted legs are `t^{n-2}` times the eigenvalues that belong to the legs
`Λ`. -/
theorem legsSeq_permLegs [Algebra ℚ K] (ht : t ≠ 0) (hε : LinearIndependent ℚ ![ε₁, ε₂]) {ψ ψ' : K}
    (hψ : t ^ 2 * ψ' = ψ) (Λ : Fin 3 → YoungDiagram) (n : ℕ) :
    t ^ 2 * legsSeq ε₁' ε₂' ψ' (permLegs π Λ) n = t ^ n * legsSeq ε₁ ε₂ ψ Λ n := by
  have hσ := sigma₃_permute hπ
  have h1 := (isUnionOfRows_legs Λ).hasDivisor hε
  rw [legsSeq_eq (linearIndependent_permute hπ ht hε) (h1.permute hπ ht (comp_mem_legs_iff π Λ)), legsSeq_eq hε h1,
    divisorSeq, divisorSeq]
  generalize (rowZeros (legsRows Λ)).map (boxWeight ε₁ ε₂) = Z
  generalize (rowPoles (legsRows Λ)).map (boxWeight ε₁ ε₂) = P
  have h2 : 1 + C (sigma₃ ε₁' ε₂' * ψ') * X = rescale t (1 + C (sigma₃ ε₁ ε₂ * ψ) * X) := by
    have h3 := rescale_one_sub t (-(sigma₃ ε₁ ε₂ * ψ))
    rw [map_neg, neg_mul, sub_neg_eq_add] at h3
    rw [h3, hσ, ← hψ, show t ^ 3 * sigma₃ ε₁ ε₂ * ψ' = -(t * -(sigma₃ ε₁ ε₂ * (t ^ 2 * ψ'))) by ring, map_neg]
    ring
  have h4 : ((Z.map (t * ·)).map fun z => 1 - C z * X).prod = rescale t (Z.map fun z => 1 - C z * X).prod := by
    rw [map_multiset_prod, Multiset.map_map, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun z _ => (rescale_one_sub t z).symm)
  have h5 : ((P.map (t * ·)).map invOneSub).prod = rescale t (P.map invOneSub).prod := by
    rw [map_multiset_prod, Multiset.map_map, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun z _ => (rescale_invOneSub t z).symm)
  rw [h2, h4, h5, ← map_mul, ← map_mul, coeff_rescale, hσ, mul_inv]
  field_simp
  ring

end Functions

/-! ### States -/

section States

variable {π : Equiv.Perm (Fin 3)} {S S' : BoxSet} (h : ∀ b : Box, b ∘ π ∈ S'.boxes ↔ b ∈ S.boxes)

/-- Let the set `S'` arise from the set `S` by the permutation `π` of the coordinates, and let `T` be a finite extension
of `S`. The boxes `b ∘ π` for the boxes `b` of `T` form a finite extension of `S'`. -/
def SkewPartition.permute (T : SkewPartition S) : SkewPartition S' where
  added := T.added.map (permBox π).toEmbedding
  isLowerSet b c hcb hb := by
    obtain ⟨b, rfl⟩ := (permBox π).surjective b
    obtain ⟨c, rfl⟩ := (permBox π).surjective c
    have hle : c ≤ b := fun i => by
      have h1 : c (π (π.symm i)) ≤ b (π (π.symm i)) := hcb (π.symm i)
      rwa [π.apply_symm_apply] at h1
    rcases T.isLowerSet hle (hb.imp (h b).mp fun hb => (Finset.mem_map' _).mp hb) with h1 | h1
    · exact .inl ((h c).mpr h1)
    · exact .inr ((Finset.mem_map' _).mpr h1)
  notMem b hb := by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hb
    exact fun h1 => T.notMem c hc ((h c).mp h1)

omit h in
/-- Two bijections that are inverse to each other, applied to a finite set of boxes. -/
private theorem map_map_eq {e e' : Box ≃ Box} (he : ∀ b, e' (e b) = b) (s : Finset Box) :
    (s.map e.toEmbedding).map e'.toEmbedding = s := by
  rw [Finset.map_map]
  exact (congrArg (fun f => s.map f) (Function.Embedding.ext he)).trans Finset.map_refl

/-- **The states.** Let the set `S'` arise from the set `S` by the permutation `π` of the coordinates. The finite
extensions of `S` that do not contain the box `N` correspond to the finite extensions of `S'` that do not contain the
box `N ∘ π`. The bijection permutes the coordinates of the boxes. -/
def AvoidStates.permEquiv (N : Box) : AvoidStates S N ≃ AvoidStates S' (N ∘ π) where
  toFun T := ⟨T.1.permute h, fun b hb e => by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hb
    exact T.2 c hc ((permBox π).injective e)⟩
  invFun T := ⟨T.1.permute (π := π.symm) fun b => by
      rw [← h, show (b ∘ π.symm) ∘ π = b from (permBox π).right_inv b], fun b hb e => by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hb
    refine T.2 c hc ((permBox π.symm).injective (e.trans ?_))
    exact ((permBox π).left_inv N).symm⟩
  left_inv T := by
    exact Subtype.ext (SkewPartition.ext (map_map_eq (e := permBox π) (e' := permBox π.symm) (permBox π).left_inv _))
  right_inv T := by
    exact Subtype.ext (SkewPartition.ext (map_map_eq (e := permBox π.symm) (e' := permBox π) (permBox π).right_inv _))

/-- The weights of the boxes of a state with permuted coordinates: for the parameters `ε'ᵢ = tε_{π(i)}` they are the
numbers `th_b`, where `b` runs through the boxes of the original state. -/
theorem AvoidStates.weights_permEquiv {K : Type*} [Field K] {ε₁ ε₂ ε₁' ε₂' t : K}
    (hπ : ∀ i, ![ε₁', ε₂', eps₃ ε₁' ε₂'] i = t * ![ε₁, ε₂, eps₃ ε₁ ε₂] (π i)) {N : Box} (T : AvoidStates S N) :
    (AvoidStates.permEquiv h N T).1.weights ε₁' ε₂' = (T.1.weights ε₁ ε₂).map (t * ·) := by
  change (T.1.added.val.map (permBox π)).map (boxWeight ε₁' ε₂') = _
  rw [SkewPartition.weights, Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun b _ => boxWeight_permute hπ b

end States

end W1Infinity
