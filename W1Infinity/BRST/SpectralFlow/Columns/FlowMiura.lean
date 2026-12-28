module

public import W1Infinity.BRST.LineOperators.Columns.MiuraInjective
public import W1Infinity.BRST.SpectralFlow.Reduction.FlowSpaces

import W1Infinity.BRST.Representations.GlHighest
import W1Infinity.BRST.SpectralFlow.Weights.FlowClosedStress
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Closed vectors generate the Weyl module of `𝔭`, for the reduction with a flow

Let `ρ` be an irreducible representation of `𝔤𝔩(M+n|L)` with a finite weight basis, let `Ψ` be irrational, and let `g`
be a flow (`IsFlow`). In the Drinfeld–Sokolov reduction with the flow `g` the BRST operator is
`Q₀ + ∑_i c^{i,i+1}₍μ_i₎`, where `Q₀` is the BRST operator without the character and `μ_i = g(i+1) - g(i)`. The space
`closedFlow q g Ψ ρ` consists of the vectors in the Weyl module of the affine algebra of `𝔭` that are closed for this
operator.

* `weyl_le_of_mem_closedFlow`: **every closed vector `v ≠ 0` generates the Weyl module of `𝔭`**: a subspace that is
  stable under the modes of all hatted currents `Ê_x`, `x ∈ 𝔭`, and contains `v` contains the Weyl module.
* `eq_zero_of_map_closedFlow`: **a homomorphism from the affine algebra of `𝔭` with letters to a vertex superalgebra
  that does not annihilate all letters is injective on the closed vectors.** This applies to the projections to groups
  of columns.
* `two_columnL_closedFlow`: the conformal vector on the closed vectors.
* `gradingMode_flowCharacterQ`: the operators `c^{i,i+1}₍μ_i₎` raise the eigenvalues of the zero mode of
  `∑_r col(r) Ê_rr` by one.

*Proof.* Without a flow this is `weyl_le_of_mem_closedWeyl`, and the proof is the same. A closed vector `v` satisfies
the two equations

    2Lv + (1/Ψ) ∑_r s_r Ê_rr₍₀₎v = Ev + (c/Ψ - 2)v + (2/Ψ) ∑_i (Ê_{i+1,i})₍₁₊μ_i₎v,        Q₀v = -∑_i c^{i,i+1}₍μ_i₎v.

Here `L` is the Sugawara operator of the currents of the columns, `E` is the energy that counts the modes, `c` is the
Casimir number of `ρ`, and the `s_r` are integers. The first equation follows from the formula for the conformal vector
of the reduction on the closed vectors (`two_columnStress_one_flow`). The equations differ from those without a flow
only by the modes in the last terms. The degree of `Ê_rs` is `col r - col s`, and the degree of `c^{rs}` is
`col s - col r`. So the last terms raise the degree by one for every flow, and the component of `v` with the lowest
degree satisfies the equations without them. By `weyl_le_of_mem_of_raising` this is enough.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE

variable {K : Type*} [Field K] [Algebra ℚ K] {I J : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  (q : Fin n) {Ψ : K} (ρ : GlRep K (rowParity (n := n) p) J)

/-! ### The conformal vector -/

variable {q} {g : Fin n → ℕ} (hg : IsFlow p q g)

include hg in
/-- **The conformal vector on the closed vectors for the reduction with a flow.** Let `Ψ ≠ 0`, let `ρ` have a finite
basis, let the Casimir operator of `ρ` be the number `c`, and let all basis vectors of `ρ` have the same total weight.
Let `L` be the Sugawara operator of the currents of the columns, and let `E` be the energy that counts the modes of the
currents, with the value `2` on the letters. Then

    2Lv + (1/Ψ) ∑_r s_r Ê_rr₍₀₎v = Ev + (c/Ψ - 2)v + (2/Ψ) ∑_i (Ê_{i+1,i})₍₁₊μ_i₎v,        μ_i = g(i+1) - g(i),

for all vectors `v` of the Weyl module of `𝔭` that are closed for the BRST operator with the flow `g`. The integers
`s_r` are the numbers `sideDim` for the column of `r`. -/
theorem two_columnL_closedFlow [Finite J] (h0 : Ψ ≠ 0) {c : K} (hc : ∀ v, ρ.casimir v = c • v) {e : ℤ}
    (he : ∀ j, ∑ r, ρ.wt j r = e) {v : NegExt q Ψ ρ} (hv : v ∈ closedFlow q g Ψ ρ) :
    (2 : K) • columnL (negIncl q Ψ ρ) v + Ψ⁻¹ • diagOp (negIncl q Ψ ρ) (fun r => sideDim K p q (col q r)) v =
      (loopWeight q Ψ ρ).energy v + (c * Ψ⁻¹ - 2) • v +
        (2 * Ψ⁻¹) • ∑ i : Fin n, if hi : (i : ℕ) + 1 < n then
          prod (𝕜 := K) (1 + ((g ⟨i + 1, hi⟩ : ℤ) - g i)) (negIncl q Ψ ρ (entC p q Ψ (i + 1) i)) v else 0 := by
  have hk : ∀ j, (letterRank q ρ j : ℤ) = (exists_letterCol_bound q ρ).choose + 2 * letterCol q ρ j := fun j =>
    Int.toNat_of_nonneg ((exists_letterCol_bound q ρ).choose_spec j)
  let w := hookExtWeight q Ψ ρ (letterRank q ρ) hk
  exact two_columnL_of_two_columnStress q ρ w rfl (fun _ => rfl) he hk h0 hv.1
    (two_columnStress_one_flow hg.isFlowShape w rfl (fun _ => rfl) hc he hk h0 hv)

/-! ### The grading by the columns -/

variable (q Ψ g) in
/-- **The part `∑_i c^{i,i+1}₍μ_i₎` of the BRST operator with a flow raises the eigenvalues of the grading operator by
one**, because the character is zero on all matrix units whose degree is not one. -/
theorem gradingMode_flowCharacterQ (v : ComplexExt q Ψ ρ) : gradingMode q Ψ ρ (flowCharacterQ q g Ψ ρ v) =
    flowCharacterQ q g Ψ ρ (gradingMode q Ψ ρ v) + flowCharacterQ q g Ψ ρ v := by
  simp only [flowCharacterQ, LinearMap.sum_apply, LinearMap.smul_apply]
  exact gradingMode_character_modes q Ψ ρ (ghostShift g) v

/-! ### The main statements -/

variable [Finite J] (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) (hρ : ρ.IsIrreducible)
include hg hΨ hρ

/-- **Closed vectors generate the Weyl module of `𝔭`**, for the reduction with a flow. Let `Ψ` be irrational, let `ρ` be
irreducible with a finite basis, and let `S` be a subspace that is stable under the modes of all hatted currents `Ê_rs`,
`col r ≥ col s`. If `S` contains a vector `v ≠ 0` of the Weyl module of `𝔭` that is closed for the BRST operator with
the flow `g`, then it contains the Weyl module. -/
theorem weyl_le_of_mem_closedFlow {S : Submodule K (NegExt q Ψ ρ)}
    (hS : ∀ (r s : Row n I) (k : ℤ), ∀ v ∈ S, prod (𝕜 := K) k (negIncl q Ψ ρ (neg p q Ψ r s)) v ∈ S)
    {v : NegExt q Ψ ρ} (hv : v ∈ S) (hc : v ∈ closedFlow q g Ψ ρ) (h0 : v ≠ 0) : weyl (negRep q Ψ ρ) ≤ S := by
  have : CharZero K := algebraRat.charZero K
  have hΨ0 : Ψ ≠ 0 := fun h => hΨ 0 (by rw [map_zero, h])
  obtain ⟨c, hcas⟩ := hρ.exists_casimir
  obtain ⟨e, he⟩ := hρ.exists_sum_wt
  -- the operator `(2/Ψ) ∑_i (Ê_{i+1,i})₍₁₊μ_i₎`
  let B : Module.End K (NegExt q Ψ ρ) := (2 * Ψ⁻¹) • ∑ i : Fin n, if hi : (i : ℕ) + 1 < n then
    prod (𝕜 := K) (1 + ((g ⟨i + 1, hi⟩ : ℤ) - g i)) (negIncl q Ψ ρ (entC p q Ψ (i + 1) i)) else 0
  have hB : ∀ u, B u = (2 * Ψ⁻¹) • ∑ i : Fin n, if hi : (i : ℕ) + 1 < n then
      prod (𝕜 := K) (1 + ((g ⟨i + 1, hi⟩ : ℤ) - g i)) (negIncl q Ψ ρ (entC p q Ψ (i + 1) i)) u else 0 := fun u => by
    rw [LinearMap.smul_apply, LinearMap.sum_apply]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    split_ifs <;> rfl
  refine weyl_le_of_mem_of_raising q ρ hΨ hρ hS (c := c) (B := B) (B' := flowCharacterQ q g Ψ ρ) (fun u => ?_)
    (gradingMode_flowCharacterQ q Ψ ρ g) hv hc.1 h0
    ((two_columnL_closedFlow ρ hg hΨ0 hcas he hc).trans (congrArg _ (hB v).symm)) hc.2
  -- it raises the degree by one
  simp only [hB]
  rw [map_smul, ← smul_add, map_sum, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  split_ifs with hi
  · have h1 : (((i : ℕ) + 1 : ℕ) : K) - ((i : ℕ) : K) = 1 := by push_cast; ring
    have h2 := diagOp_neg (negIncl q Ψ ρ) (fun r => ((col q r : ℕ) : K)) (.inl ⟨i + 1, hi⟩ : Row n I)
      (.inl ⟨i, i.2⟩) (1 + ((g ⟨i + 1, hi⟩ : ℤ) - g i)) u
    rw [entC, dite_eq_left ⟨hi, i.2⟩, h2]
    exact congrArg₂ (· + ·) rfl ((congrArg (· • _) h1).trans (one_smul K _))
  · rw [map_zero, add_zero]

/-- **Homomorphisms are injective on the closed vectors**, for the reduction with a flow. Let `Ψ` be irrational, and let
`ρ` be irreducible with a finite basis. A homomorphism from the affine algebra of `𝔭` with letters to a vertex
superalgebra that does not annihilate all letters is injective on the space of the vectors of the Weyl module that are
closed for the BRST operator with the flow `g`. -/
theorem eq_zero_of_map_closedFlow {W : Type*} [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W]
    (f : VertexAlgHom K (NegExt q Ψ ρ) W) {u : J →₀ K} (hu : f (letterMap (negRep q Ψ ρ) u) ≠ 0) {v : NegExt q Ψ ρ}
    (hv : v ∈ closedFlow q g Ψ ρ) (h : f v = 0) : v = 0 := by
  by_contra h0
  refine hu ?_
  exact weyl_le_of_mem_closedFlow ρ hg hΨ hρ (S := LinearMap.ker f.toLinearMap) (fun r s m v hv => by
    have hv' : f v = 0 := hv
    change f _ = 0
    rw [VertexAlgHom.map_prod, hv', map_zero]) h hv h0 (letterMap_mem_weyl _ u)

end W1Infinity.BRST.Hook
