module

public import W1Infinity.BRST.LineOperators.Spaces.HookDifferential
public import W1Infinity.BRST.LineOperators.Columns.WeylWeights
public import W1Infinity.BRST.LineOperators.Weights.HookWeylStress

import W1Infinity.BRST.Hook.StressWeight
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The conformal vector on the closed vectors and the currents of the columns

Let `ρ` be a representation of `𝔤𝔩(M+n|L)` with a finite weight basis. The conformal vector of the Drinfeld–Sokolov
reduction acts on the closed vectors of the Weyl module of `𝔭` by their conformal weights. This file expresses this
statement by the following operators.

* `L = columnL`: the Sugawara operator of the currents of the columns.
* `E = (loopWeight q Ψ ρ).energy`: the energy that counts the modes of the currents, with the value `2` on the letters.
* `D`: the zero mode of `∑_r col(r) Ê_rr`. The degree of the current `Ê_rs` is `col r - col s`.

The main statements are:

* `letterVec_mem_eigenspace`: a letter is an eigenvector of `D`, and the eigenvalue is `∑_r col(r) wt(r)`, where `wt` is
  its weight.
* `energy_eq_loopWeight`: on the Weyl module the operator of the conformal weights of the reduction, in units of `1/2`,
  is the sum of `E + 2D` and a number.
* `two_columnL_closedWeyl`: **the conformal vector on the closed vectors.** Let `Ψ ≠ 0`, let the Casimir operator of `ρ`
  be a number, and let all basis vectors of `ρ` have the same total weight. Then on the closed vectors of the Weyl
  module the operator `2L + (1/Ψ) ∑_r s_r Ê_rr₍₀₎ - E` is the sum of a number and of `(2/Ψ) ∑_i (Ê_{i+1,i})₍₁₎`. The
  integers `s_r` depend only on the column of `r`.
* `two_columnL_of_two_columnStress`: the general form of this calculation, for every vector of the Weyl module and an
  arbitrary additional term. It is also used for the reduction with a spectral flow.

*Proof.* The formula for the conformal vector (`two_columnStress_one`) contains the zero modes of the diagonal matrix
`x₀` and of `∑_a Ê_aa`, `a ∈ I`. The sum of these terms and of `2D` is a multiple of the zero mode of `∑_r Ê_rr`, which
is a number on the Weyl module.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open Module.End (eigenspace mem_eigenspace_iff)

variable {K : Type*} [Field K] [Algebra ℚ K] {I J : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  (q : Fin n) {Ψ : K} (ρ : GlRep K (rowParity (n := n) p) J)

/-- A letter `m_j` is an eigenvector of the zero mode of `∑_r col(r) Ê_rr`. The eigenvalue is the degree
`letterCol q ρ j = ∑_r col(r) wt_j(r)`, where `wt_j` is the weight of the basis vector. -/
theorem letterVec_mem_eigenspace (j : J) : letterVec (negRep q Ψ ρ) j ∈
    eigenspace (diagOp (negIncl q Ψ ρ) fun r => ((col q r : ℕ) : K)) (letterCol q ρ j : K) := by
  refine mem_eigenspace_iff.mpr ?_
  rw [diagOp_apply, letterCol]
  push_cast
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h1 := prod_neg_letterMap q Ψ ρ (r := r) (s := r) (sub_self _).le 0 (Finsupp.single j 1)
  have h2 : letterMap (negRep q Ψ ρ) (Finsupp.single j ((ρ.wt j r : ℤ) : K)) =
      ((ρ.wt j r : ℤ) : K) • letterVec (negRep q Ψ ρ) j := by
    rw [← letterMap_single, ← map_smul, Finsupp.smul_single_one]
  rw [Nat.cast_zero, ite_eq_left rfl, ρ.op_single, one_smul, ρ.act_diag, letterMap_single, h2] at h1
  rw [h1, smul_smul]

/-- **The conformal weights and the modes.** Let `w` be the conformal weights for which `Ê_rs` has the weight
`1 + col r - col s` and the letter `m_j` the weight `C₀/2 + ∑_r col(r) wt_j(r)`. On the Weyl module their energy
operator, which counts these weights in units of `1/2`, is `E + 2D + C₀ - 2`. Here `E` is the energy operator of
`loopWeight`, which counts the modes, and `D` is the zero mode of `∑_r col(r) Ê_rr`. -/
theorem energy_eq_loopWeight (w : Weight ((negOPE p q Ψ).extend (negRep q Ψ ρ))) (hs : w.scale = 2)
    (hw : ∀ x, w.wt (.inl x) = (hookWeight p q Ψ).wt x) {C₀ : ℤ}
    (hC : ∀ j, (w.wt (.inr j) : ℤ) = C₀ + 2 * letterCol q ρ j) {v : NegExt q Ψ ρ} (hv : v ∈ weyl (negRep q Ψ ρ)) :
    w.energy v = (loopWeight q Ψ ρ).energy v +
      (2 : K) • diagOp (negIncl q Ψ ρ) (fun r => ((col q r : ℕ) : K)) v + ((C₀ : K) - 2) • v := by
  refine LinearMap.mem_eqLocus.mp (weyl_le _ (S := LinearMap.eqLocus w.energy ((loopWeight q Ψ ρ).energy +
    (2 : K) • diagOp (negIncl q Ψ ρ) (fun r => ((col q r : ℕ) : K)) + ((C₀ : K) - 2) • LinearMap.id))
      (fun j => ?_) (fun x m v _ hv => ?_) hv)
  · have h1 : w.energy (letterVec (negRep q Ψ ρ) j) = ((w.wt (.inr j) : ℕ) : K) • letterVec (negRep q Ψ ρ) j :=
      w.energy_gen (.inr j)
    have h2 := loopWeight_letterMap q Ψ ρ (Finsupp.single j 1)
    have h3 := mem_eigenspace_iff.mp (letterVec_mem_eigenspace q ρ (Ψ := Ψ) j)
    have h5 : ((w.wt (.inr j) : ℕ) : K) = C₀ + 2 * ((letterCol q ρ j : ℤ) : K) := by
      rw [← Int.cast_natCast, hC]; push_cast; ring
    rw [letterMap_single] at h2
    change w.energy (letterVec (negRep q Ψ ρ) j) = (loopWeight q Ψ ρ).energy (letterVec (negRep q Ψ ρ) j) +
      (2 : K) • diagOp (negIncl q Ψ ρ) (fun r => ((col q r : ℕ) : K)) (letterVec (negRep q Ψ ρ) j) +
        ((C₀ : K) - 2) • letterVec (negRep q Ψ ρ) j
    rw [h1, h2, h3, h5]
    module
  · have hv' : w.energy v = (loopWeight q Ψ ρ).energy v +
      (2 : K) • diagOp (negIncl q Ψ ρ) (fun r => ((col q r : ℕ) : K)) v + ((C₀ : K) - 2) • v := hv
    have h1 : ((w.deg (.inl x) m : ℤ) : K) = 2 * (((col q x.1.1 : ℕ) : K) - ((col q x.1.2 : ℕ) : K)) - 2 * (m : K) := by
      have h2 := hookWeight_wt p q Ψ x
      have h3 : w.deg (.inl x) m = 2 * ((col q x.1.1 : ℕ) - (col q x.1.2 : ℕ) : ℤ) - 2 * m := by
        change (w.wt (.inl x) : ℤ) - (w.scale : ℤ) * (m + 1) = _
        rw [hs, hw, h2]
        unfold deg
        push_cast
        ring
      rw [h3]
      push_cast
      ring
    have h2 : ∀ v, Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl x) m v =
        prod (𝕜 := K) m (negIncl q Ψ ρ (neg p q Ψ x.1.1 x.1.2)) v := fun v => by rw [← Voa.prod_gen, gen_inl]
    change w.energy (Voa.op _ (.inl x) m v) = (loopWeight q Ψ ρ).energy (Voa.op _ (.inl x) m v) +
      (2 : K) • diagOp (negIncl q Ψ ρ) (fun r => ((col q r : ℕ) : K)) (Voa.op _ (.inl x) m v) +
        ((C₀ : K) - 2) • Voa.op _ (.inl x) m v
    rw [w.energy_op, hv', h1]
    simp only [h2, diagOp_neg, loopWeight_neg, map_add, map_smul]
    module

/-- **Two forms of an equation for the conformal vector.** Let `Ψ ≠ 0`, and let all basis vectors of `ρ` have the same
total weight `e`. Let `E` be the energy operator, in units of `1/2`, of the conformal weights for which `Ê_rs` has the
weight `1 + col r - col s` and the letter `m_j` the weight `C₀/2 + ∑_r col(r) wt_j(r)`. Let `v` be an element of the
Weyl module of `𝔭`, and let `u` be an arbitrary vector. If the operator `2ω₍₁₎` for the vector `ω = columnStress p q Ψ`
maps `v` to `Ev + (n - 1 - 2q) J₍₀₎v + (c/Ψ - C₀ - (n - 1)e) v + u`, where `J = ∑_{a ∈ I} Ê_aa` and `c` is a number,
then `2Lv + (1/Ψ) ∑_r s_r Ê_rr₍₀₎v = E'v + (c/Ψ - 2)v + u`. Here `L` is the Sugawara operator of the currents of the
columns, and `E'` is the energy that counts the modes of the currents, with the value `2` on the letters. -/
theorem two_columnL_of_two_columnStress (w : Weight ((negOPE p q Ψ).extend (negRep q Ψ ρ))) (hs : w.scale = 2)
    (hw : ∀ x, w.wt (.inl x) = (hookWeight p q Ψ).wt x) {c : K} {e C₀ : ℤ} (he : ∀ j, ∑ r, ρ.wt j r = e)
    (hC : ∀ j, (w.wt (.inr j) : ℤ) = C₀ + 2 * letterCol q ρ j) (h0 : Ψ ≠ 0) {v u : NegExt q Ψ ρ}
    (hv : v ∈ weyl (negRep q Ψ ρ))
    (h : (2 : K) • prod (𝕜 := K) 1 (negIncl q Ψ ρ (columnStress p q Ψ)) v = w.energy v +
      ((n : K) - 1 - 2 * (q : ℕ)) • ∑ a : I, prod (𝕜 := K) 0 ((hookExtCurrents q Ψ ρ).X (a, a)) v +
        (c * Ψ⁻¹ - C₀ - ((n : K) - 1) * e) • v + u) :
    (2 : K) • columnL (negIncl q Ψ ρ) v + Ψ⁻¹ • diagOp (negIncl q Ψ ρ) (fun r => sideDim K p q (col q r)) v =
      (loopWeight q Ψ ρ).energy v + (c * Ψ⁻¹ - 2) • v + u := by
  have : CharZero K := algebraRat.charZero K
  rw [columnStress_one, energy_eq_loopWeight q ρ w hs hw hC hv] at h
  have h2 : ∑ r : Row n I, (dynkin K r - (2 * Ψ)⁻¹ * sideDim K p q (col q r)) •
      prod (𝕜 := K) 0 (negIncl q Ψ ρ (neg p q Ψ r r)) v = diagOp (negIncl q Ψ ρ) (dynkin K) v -
        (2 * Ψ)⁻¹ • diagOp (negIncl q Ψ ρ) (fun r => sideDim K p q (col q r)) v := by
    rw [diagOp_apply, diagOp_apply, Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ => by rw [sub_smul, mul_smul]
  have h3 : ∑ a : I, prod (𝕜 := K) 0 ((hookExtCurrents q Ψ ρ).X (a, a)) v =
      diagOp (negIncl q Ψ ρ) (Sum.elim (fun _ => 0) fun _ => 1) v := by
    rw [diagOp_apply, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, zero_smul, Finset.sum_const_zero, zero_add, one_smul]
    rfl
  -- the sum of the diagonal terms is a multiple of the total weight
  have h5 : (2 : K) • diagOp (negIncl q Ψ ρ) (dynkin K) v +
      (2 : K) • diagOp (negIncl q Ψ ρ) (fun r => ((col q r : ℕ) : K)) v +
        ((n : K) - 1 - 2 * (q : ℕ)) • diagOp (negIncl q Ψ ρ) (Sum.elim (fun _ => 0) fun _ => 1) v =
          (((n : K) - 1) * e) • v := by
    rw [mul_smul, ← diagOp_one_of_mem_weyl q Ψ ρ he hv]
    simp only [diagOp_apply, Finset.smul_sum, ← Finset.sum_add_distrib, smul_smul, ← add_smul]
    refine Finset.sum_congr rfl fun r _ => congrArg (· • _) ?_
    linear_combination two_mul_dynkin (K := K) q r
  have h6 : (2 : K) * (2 * Ψ)⁻¹ = Ψ⁻¹ := by field_simp
  rw [h2, h3] at h
  change (2 : K) • (columnL (negIncl q Ψ ρ) v - _) = _ at h
  rw [smul_sub, smul_sub, smul_smul, h6] at h
  linear_combination (norm := module) h + h5

/-- **The conformal vector on the closed vectors.** Let `Ψ ≠ 0`, let the Casimir operator of `ρ` be the number `c`, and
let all basis vectors of `ρ` have the same total weight. Let `L` be the Sugawara operator of the currents of the
columns, and let `E` be the energy that counts the modes of the currents, with the value `2` on the letters. Then

    2Lv + (1/Ψ) ∑_r s_r Ê_rr₍₀₎v = Ev + (c/Ψ - 2)v + (2/Ψ) ∑_i (Ê_{i+1,i})₍₁₎v

for all closed vectors `v` of the Weyl module of `𝔭`. The integers `s_r` are the numbers `sideDim` for the column of
`r`. -/
theorem two_columnL_closedWeyl [Finite J] (h0 : Ψ ≠ 0) {c : K} (hc : ∀ v, ρ.casimir v = c • v) {e : ℤ}
    (he : ∀ j, ∑ r, ρ.wt j r = e) {v : NegExt q Ψ ρ} (hv : v ∈ closedWeyl q Ψ ρ) :
    (2 : K) • columnL (negIncl q Ψ ρ) v +
        Ψ⁻¹ • diagOp (negIncl q Ψ ρ) (fun r => sideDim K p q (col q r)) v =
      (loopWeight q Ψ ρ).energy v + (c * Ψ⁻¹ - 2) • v +
        (2 * Ψ⁻¹) • prod (𝕜 := K) 1 (negIncl q Ψ ρ (∑ i ∈ Finset.range n, entC p q Ψ (i + 1) i)) v := by
  have : CharZero K := algebraRat.charZero K
  have hk : ∀ j, (letterRank q ρ j : ℤ) = (exists_letterCol_bound q ρ).choose + 2 * letterCol q ρ j := fun j =>
    Int.toNat_of_nonneg ((exists_letterCol_bound q ρ).choose_spec j)
  set C₀ : ℤ := (exists_letterCol_bound q ρ).choose
  let w := hookExtWeight q Ψ ρ (letterRank q ρ) hk
  have h1 := two_columnStress_one q ρ w rfl (fun _ => rfl) hc he hk h0 hv
  rw [map_sum (negIncl q Ψ ρ), Cohomology.prod_sum_left]
  exact two_columnL_of_two_columnStress q ρ w rfl (fun _ => rfl) he hk h0 hv.1 h1

end W1Infinity.BRST.Hook
