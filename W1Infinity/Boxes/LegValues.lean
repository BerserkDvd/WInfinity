module

public import W1Infinity.Boxes.BoxValues
public import W1Infinity.Boxes.LegWeights

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import W1Infinity.Boxes.ZeroModeLevels

/-!
# The values of the box states on the modules with asymptotic Young diagrams

Let `ε₁`, `ε₂` be linearly independent over `ℚ`, and let `Λ` be a triple of Young diagrams. For a plane partition `π`
let `Φ(π)` be the number by which the zero mode of the state of `π` acts on the highest weight vector of the module with
the asymptotic Young diagrams `Λ` (`boxValue`). It does not depend on the level of this module (`zeroMode_boxState_eq`).

Indices of coordinates and of the `εᵢ` are taken modulo 3.

* `boxValue_eq_zero`: `Φ(π) = 0` unless `π` is contained in the legs of `Λ`.
* `boxValue_prism_ne_zero`: let there be one leg, in the direction `i` over the Young diagram `D`. If `π` consists of
  the boxes `x` of the leg with `x i < R`, then `Φ(π) ≠ 0`.

*Proof.* For the first statement let `b` be a box of `π` that does not belong to the legs. At the level with
`σ₃ψ = -h_b` the ideal of the box `b` annihilates the module (`boxIdeal_le_annihilator_legs`), and the state of `π`
belongs to this ideal. So `Φ(π) = 0` at this level, and therefore at every level.

For the second statement let `T` be the set of the boxes `x` of the leg with `x i < R`. Let `x` be a box that does not
belong to `T` and that can be added to a plane partition `π ≤ T`. If `x` does not belong to the leg, then `Φ(π + x) = 0`
by the first statement. If `x` belongs to the leg, then `x ≥ R eᵢ`. All boxes smaller than `x` belong to `T`, and
`R eᵢ` does not, so `x = R eᵢ`. Now `exists_size_add_eq_zero` applies to `T` and the box `R eᵢ`: there is a `π ≤ T` with
`Φ(π) ≠ 0` and `|π| + Rεᵢ J₀ = 0`. The charge is `J₀ = -|D|/εᵢ`, so `|π| = R|D| = |T|` and `π = T`.

*Remark, not proved here.* Let `R = 1`, let `D` be the cross section of `π`, and let `D'` be the cross section of the
leg. Then `Φ(π)` is the shifted Jack polynomial of `D`, evaluated at `D'`, up to a factor that does not depend on `D'`.
To see this let `λ_p` be the number of the boxes `(p,0), (p,1), …` in `D'`, and let `λ_p = 0` for `p ≥ n`. The function
of the leg is symmetric in the numbers `x_p = λ_p + pεᵢ₊₁/εᵢ₊₂`, `p < n`:

    ψ(u)/(u + σ₃ψ) = (u - nεᵢ₊₁)⁻¹ ∏_p (u - εᵢ₊₂x_p - εᵢ₊₁)/(u - εᵢ₊₂x_p).

So `Φ(π)` is a symmetric polynomial in the `x_p`, of degree at most `|D|`. It vanishes unless `D ⊆ D'`, and it does not
vanish for `D' = D`. This determines the shifted Jack polynomials up to a factor (Knop and Sahi, arXiv:q-alg/9610017).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Inf

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ : K} (hε : LinearIndependent ℚ ![ε₁, ε₂])

/-- **Vanishing.** Let `ω` be the weights of the module with the asymptotic Young diagrams `Λ`, at any level. The value
of the state of `π` is zero if `π` contains a box `b` that does not belong to the legs of `Λ`. -/
theorem boxValue_eq_zero {Λ : Fin 3 → YoungDiagram} {ψ : K} {ω : ℕ → K}
    (hω : highestPsi ε₁ ε₂ ψ ω = legsSeq ε₁ ε₂ ψ Λ) {π : PlanePartition} {b : Box} (hb : b ∈ π.boxes)
    (hbS : b ∉ (legs Λ).boxes) : boxValue hε ψ ω π = 0 := by
  have hσ := sigma₃_ne_zero_of_independent hε
  -- the level `ψ'` with `σ₃ψ' = -h_b`, where the ideal of `b` annihilates the module
  obtain ⟨ψ', hψ'⟩ : ∃ ψ', sigma₃ ε₁ ε₂ * ψ' + boxWeight ε₁ ε₂ b = 0 :=
    ⟨-boxWeight ε₁ ε₂ b / sigma₃ ε₁ ε₂, by rw [mul_div_cancel₀ _ hσ, neg_add_cancel]⟩
  obtain ⟨M, _, _, _, ω', v, hM, hv0, hv, hω'⟩ := exists_irreducible_legs hε ψ' Λ
  -- the values at the levels `ψ` and `ψ'` are the same
  rw [boxValue, zeroMode_boxState_eq hε (ω' := ω') ?_ π]
  · exact boxValue_eq_zero_of_boxIdeal_le hε hv hv0 (boxIdeal_le_annihilator_legs hε hbS hψ' hM hv hv0 hω') hb
  · rw [hω, hω', legsSeq, legsSeq, psiSeries_divisorSeq hσ, psiSeries_divisorSeq hσ]
    ring

/-! ### One leg -/

/-- A box `x` is given by its coordinate `x i` in the direction `i` and by the pair `(x (i+1), x (i+2))` of the other
two coordinates. -/
def boxEquiv (i : Fin 3) : Box ≃ ℕ × ℕ × ℕ where
  toFun x := (x i, x (i + 1), x (i + 2))
  invFun y l := if l = i then y.1 else if l = i + 1 then y.2.1 else y.2.2
  left_inv x := funext ((BoxSet.forall_fin_three i).mpr (by simp [BoxSet.fin_three_add i]))
  right_inv y := by simp [BoxSet.fin_three_add i]

/-- The plane partition of the boxes `x` with `x i < R` and `(x (i+1), x (i+2)) ∈ D`, for a Young diagram `D`. -/
def prism (i : Fin 3) (R : ℕ) (D : YoungDiagram) : PlanePartition where
  boxes := (Finset.range R ×ˢ D.cells).map (boxEquiv i).symm.toEmbedding
  isLowerSet x y hyx hx := by
    simp only [Finset.mem_coe, Finset.mem_map_equiv, Finset.mem_product, Finset.mem_range] at hx ⊢
    exact ⟨(hyx i).trans_lt hx.1, D.isLowerSet (Prod.mk_le_mk.mpr ⟨hyx _, hyx _⟩) hx.2⟩

/-- A box `x` belongs to `prism i R D` if and only if `x i < R` and `(x (i+1), x (i+2)) ∈ D`. -/
theorem mem_prism {i : Fin 3} {R : ℕ} {D : YoungDiagram} {x : Box} :
    x ∈ (prism i R D).boxes ↔ x i < R ∧ (x (i + 1), x (i + 2)) ∈ D := by
  simp [prism, Finset.mem_map_equiv, boxEquiv]

/-- The prism of height `R` over `D` has `R·|D|` boxes. -/
theorem size_prism (i : Fin 3) (R : ℕ) (D : YoungDiagram) : (prism i R D).size = R * D.card := by
  rw [PlanePartition.size, prism, Finset.card_map, Finset.card_product, Finset.card_range]

/-- The triple of Young diagrams with `D` in the direction `i` and no boxes in the other two directions. -/
def oneLeg (i : Fin 3) (D : YoungDiagram) : Fin 3 → YoungDiagram := fun l => if l = i then D else ⊥

/-- A box `x` belongs to the leg in the direction `i` over `D` if and only if `(x (i+1), x (i+2)) ∈ D`. -/
theorem mem_legs_oneLeg {i : Fin 3} {D : YoungDiagram} {x : Box} :
    x ∈ (legs (oneLeg i D)).boxes ↔ (x (i + 1), x (i + 2)) ∈ D := by
  refine ⟨fun ⟨l, hl⟩ => ?_, fun h => ⟨i, by simpa [oneLeg] using h⟩⟩
  obtain rfl | h := eq_or_ne l i
  · simpa [oneLeg] using hl
  · simp [oneLeg, h] at hl

omit [Algebra ℚ K] in
/-- The charge of the module with one leg is `-|D|/εᵢ`. -/
theorem legsCharge_oneLeg (i : Fin 3) (D : YoungDiagram) :
    legsCharge ε₁ ε₂ (oneLeg i D) = -((D.card : K) / ![ε₁, ε₂, eps₃ ε₁ ε₂] i) := by
  rw [legsCharge, Finset.sum_eq_single i (fun l _ hl => by simp [oneLeg, hl]) fun h => absurd (Finset.mem_univ i) h]
  simp [oneLeg]

/-- **One leg.** Let `ω` be the weights of the module that belongs to one leg in the direction `i` with the cross
section `D`, at any level. The value of the state of the boxes `x` of the leg with `x i < R` is different from zero, for
all `R`. -/
theorem boxValue_prism_ne_zero {ψ : K} {ω : ℕ → K} {i : Fin 3} {D : YoungDiagram}
    (hω : highestPsi ε₁ ε₂ ψ ω = legsSeq ε₁ ε₂ ψ (oneLeg i D)) (R : ℕ) : boxValue hε ψ ω (prism i R D) ≠ 0 := by
  have _ : CharZero K := algebraRat.charZero K
  have hσ := sigma₃_ne_zero_of_independent hε
  obtain ⟨π, hπ, hv, h1⟩ := exists_size_add_eq_zero hε ψ ω (prism i R D) (Pi.single i R) fun π hπ x hx hxT hxe => by
    refine boxValue_eq_zero hε hω (b := x) (Finset.mem_union_right _ (Finset.mem_Iic.mpr le_rfl)) fun hxS => ?_
    -- a box `x ≠ R eᵢ` of the leg outside of the prism is larger than `R eᵢ`, and then `R eᵢ` belongs to `π`
    have hle : Pi.single i R ≤ x := update_le_iff.mpr
      ⟨not_lt.mp fun h => hxT (mem_prism.mpr ⟨h, mem_legs_oneLeg.mp hxS⟩), fun _ _ => Nat.zero_le _⟩
    simpa using (mem_prism.mp (hπ (hx.2 _ (hle.lt_of_ne hxe.symm)))).1
  -- the plane partition `π` has `R |D|` boxes, so it is the prism
  have hε0 : ![ε₁, ε₂, eps₃ ε₁ ε₂] i ≠ 0 := fun h0 => hσ (by rw [← prod_eps_eq ε₁ ε₂ i, h0, zero_mul, zero_mul])
  have hw : boxWeight ε₁ ε₂ (Pi.single i R) = (R : K) * ![ε₁, ε₂, eps₃ ε₁ ε₂] i := by
    fin_cases i <;> simp [boxWeight]
  rw [hw, ← highestPsi_one ε₁ ε₂ ψ ω, hω, legsSeq_one ψ _ hσ, legsCharge_oneLeg, mul_neg, mul_assoc,
    mul_div_cancel₀ _ hε0, add_neg_eq_zero, ← Nat.cast_mul, ← size_prism i] at h1
  obtain rfl : π = prism i R D := PlanePartition.ext (Finset.eq_of_subset_of_card_le hπ (Nat.cast_injective h1).ge)
  exact hv

end W1Infinity
