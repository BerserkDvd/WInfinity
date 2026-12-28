module

public import W1Infinity.Duality
public import W1Infinity.VertexAlgebra.Decoupling

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The algebra `W_∞`

Let `ψ` be invertible. The commutant `wInfty` of the current `J` is the algebra `W_∞` without the
`U(1)` factor:

* `decoupleU1`: `W_{1+∞} ≅ H(ψ) ⊗ W_∞` as vertex algebras;
* `W_∞` contains the conformal vector `T' = T - JJ/(2ψ)` of central charge `c - 1`
  (`virasoroW`) and the field `W = V - (2/ψ) J T' - JJJ/(3ψ²)`, which is primary of weight three
  (`primaryW_two`, `primaryW_three`, `primaryW_four`);
* `T'` and `W` generate `W_∞` (`wInfty_generated`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact
open scoped TensorProduct

namespace W1Inf

variable {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₂ : R)

/-! ### Decoupling -/

section Decouple

variable (ψ : Rˣ)

/-- A word of positive current modes lowers the weight by the sum of its mode numbers. -/
theorem annWord_mem_wt {ψ : R} (l : List ℕ) {d : ℤ} {x : W1Inf R ε₁ ε₂ ψ}
    (hx : x ∈ wt R ε₁ ε₂ ψ d) :
    annWord R (J ε₁ ε₂ ψ) l x ∈ wt R ε₁ ε₂ ψ (d - ((l.map fun n => n + 1).sum : ℕ)) := by
  induction l generalizing d x with
  | nil => change x ∈ _; simpa using hx
  | cons n l ih =>
    rw [annWord_cons, List.map_cons, List.sum_cons]
    have h := ih (prod_mem_wt J_mem_wt hx ((n : ℤ) + 1))
    have e : 1 + d - ((n : ℤ) + 1) - 1 - ((l.map fun n => n + 1).sum : ℕ) =
        d - ((n + 1 + (l.map fun n => n + 1).sum : ℕ) : ℤ) := by push_cast; ring
    rwa [e] at h

/-- The positive modes of `J` are locally nilpotent. -/
theorem exists_isNil {ψ : R} (x : W1Inf R ε₁ ε₂ ψ) : ∃ N, IsNil R (J ε₁ ε₂ ψ) N x := by
  induction x using homogeneous_induction with
  | h0 => exact ⟨0, fun l _ => by
      have := annWord_smul (a := J ε₁ ε₂ ψ) l (0 : R) (0 : W1Inf R ε₁ ε₂ ψ)
      rwa [smul_zero, zero_smul] at this⟩
  | hadd x y hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨M, hM⟩ := hy
    exact ⟨max N M, (hN.mono (le_max_left _ _)).add (hM.mono (le_max_right _ _))⟩
  | hhom d x hx =>
    refine ⟨d + 1, fun l hl => eq_zero_of_wt_neg ?_ (annWord_mem_wt ε₁ ε₂ l hx)⟩
    have h : l.length ≤ (l.map fun n => n + 1).sum := by
      clear hl
      induction l with
      | nil => simp
      | cons n l ih => rw [List.length_cons, List.map_cons, List.sum_cons]; omega
    omega

/-- **The algebra `W_∞`**: the commutant of the current `J`. -/
def wInfty : VertexSubalgebra R (W1Inf R ε₁ ε₂ (ψ : R)) := commutantOf R (J ε₁ ε₂ (ψ : R))

/-- **Decoupling of the `U(1)` current**: `W_{1+∞} ≅ H(ψ) ⊗ W_∞` for invertible `ψ`. -/
def decoupleU1 : VertexAlgEquiv R
    (MultiHeisenbergVOA R 1 (ψ : R) ⊗[R] (wInfty ε₁ ε₂ ψ).carrier) (W1Inf R ε₁ ε₂ (ψ : R)) :=
  decoupling (κ := ψ) (isCurrent_J ε₁ ε₂ (ψ : R)) (current_zero ε₁ ε₂ (ψ : R)) (exists_isNil ε₁ ε₂)

end Decouple

/-! ### Vectors of weight one and two that commute with `J` -/

section LowWeight

variable {ε₁ ε₂}

/-- The space of weight two is spanned by `u₂`, `JJ` and `∂J`. -/
theorem exists_weight_two {ψ : R} {x : W1Inf R ε₁ ε₂ ψ} (hx : x ∈ wt R ε₁ ε₂ ψ 2) :
    ∃ α β γ : R, x = α • gen ε₁ ε₂ ψ 1 + β • prod (𝕜 := R) (-1) (J ε₁ ε₂ ψ) (J ε₁ ε₂ ψ) +
      γ • T (𝕜 := R) (J ε₁ ε₂ ψ) := by
  refine wt_induction (p := fun x => ∃ α β γ : R, x = α • gen ε₁ ε₂ ψ 1 +
    β • prod (𝕜 := R) (-1) (J ε₁ ε₂ ψ) (J ε₁ ε₂ ψ) + γ • T (𝕜 := R) (J ε₁ ε₂ ψ)) ?_ ?_ ?_ ?_ hx
  · exact ⟨0, 0, 0, by module⟩
  · rintro x y ⟨α, β, γ, h⟩ ⟨α', β', γ', h'⟩
    exact ⟨α + α', β + β', γ + γ', by rw [h, h']; module⟩
  · rintro c x ⟨α, β, γ, h⟩
    exact ⟨c * α, c * β, c * γ, by rw [h]; module⟩
  · intro m hm
    have hm2 : wMonWeight m = 2 := by exact_mod_cast hm
    -- the letters of a monomial of weight two
    have hl : ∀ p, m p ≠ 0 → p = (1, 0) ∨ p = (0, 0) ∨ p = (0, 1) := by
      intro p hp
      have h3 := mem_support_wMonWeight_le (Finsupp.mem_support_iff.mpr hp)
      have h4 : 1 * (p.1 + p.2 + 1) ≤ m p * (p.1 + p.2 + 1) :=
        Nat.mul_le_mul_right _ (Nat.pos_of_ne_zero hp)
      have h5 : p.1 + p.2 + 1 ≤ 2 := by omega
      clear h3 h4 hp
      rcases p with ⟨_ | _ | a, _ | _ | b⟩ <;> simp at h5 ⊢
      omega
    have hsplit : ∀ p, m p ≠ 0 → ∃ m', m = m' + Finsupp.single p 1 := fun p hp =>
      ⟨m - Finsupp.single p 1, (Finsupp.sub_add_single_one_cancel hp).symm⟩
    by_cases h10 : m (1, 0) = 0
    · by_cases h01 : m (0, 1) = 0
      · -- two letters `J`
        have h1 : m = Finsupp.single (0, 0) (m (0, 0)) := by
          ext p
          by_cases hp : p = (0, 0)
          · rw [hp, Finsupp.single_eq_same]
          · rw [Finsupp.single_eq_of_ne hp]
            by_contra h
            rcases hl p h with h' | h' | h'
            · exact h (h' ▸ h10)
            · exact hp h'
            · exact h (h' ▸ h01)
        have h2 : m (0, 0) = 2 := by
          rw [h1, wMonWeight_single] at hm2; omega
        refine ⟨0, 1, 0, ?_⟩
        rw [basis_eq_derivWord]
        have h3 : (wMonList m).Perm [(0, 0), (0, 0)] := by
          rw [List.perm_iff_count]
          intro p
          rw [count_wMonList, h1, h2]
          by_cases hp : p = (0, 0)
          · subst hp; simp
          · rw [Finsupp.single_eq_of_ne hp]
            simp [Ne.symm hp]
        have h4 : wMonList m = [(0, 0), (0, 0)] :=
          (List.perm_replicate (n := 2) (a := ((0, 0) : ℕ × ℕ))).mp h3
        rw [h4, derivWord_cons, derivWord_cons, derivWord_nil, prod_neg_one_vac]
        simp
      · obtain ⟨m', hm'⟩ := hsplit _ h01
        have h0 : m' = 0 := by
          rw [hm', wMonWeight_add, wMonWeight_single] at hm2
          exact wMonWeight_eq_zero (by omega)
        refine ⟨0, 0, 1, ?_⟩
        rw [hm', h0, zero_add, basis_eq_derivWord, wMonList_single_one, derivWord_cons, derivWord_nil,
          prod_neg_one_vac]
        simp
    · rw [eq_single_of_weight hm2 h10, ← gen_eq_basis]
      exact ⟨1, 0, 0, by module⟩

/-- The current has trivial scalar annihilator, even at level zero. -/
theorem smul_J_eq_zero {ψ c : R} (h : c • J ε₁ ε₂ ψ = 0) : c = 0 := by
  have h1 := congrArg (fun y => y.coeff (Finsupp.single (0, 0) 1)) h
  change c * (Finsupp.single (Finsupp.single (0, 0) 1) (1 : R)) (Finsupp.single (0, 0) 1) = 0 at h1
  rwa [Finsupp.single_eq_same, mul_one] at h1

/-- The PBW vacuum has trivial scalar annihilator over the base ring. -/
theorem smul_vac_eq_zero {ψ c : R} (h : c • vac (𝕜 := R) (V := W1Inf R ε₁ ε₂ ψ) = 0) : c = 0 := by
  have h1 := congrArg (vacCoeff R ε₁ ε₂ ψ) h
  rwa [map_smul, vacCoeff_vac, smul_eq_mul, mul_one, map_zero] at h1

end LowWeight

/-! ### The fields `T'` and `W` -/

section Fields

variable (ψ : Rˣ)

omit [Algebra ℚ R] in
/-- The underlying scalar of the inverse level cancels the level on the left. -/
theorem inv_mul_unit : ((ψ⁻¹ : Rˣ) : R) * ψ = 1 := Units.inv_mul ψ

/-- `T' = T - JJ/(2ψ)`. -/
def stressW : W1Inf R ε₁ ε₂ (ψ : R) :=
  stress ε₁ ε₂ (ψ : R) - (half R * ((ψ⁻¹ : Rˣ) : R)) •
    prod (𝕜 := R) (-1) (J ε₁ ε₂ (ψ : R)) (J ε₁ ε₂ (ψ : R))

/-- `W = V - (2/ψ) J T' - JJJ/(3ψ²)`. -/
def primaryW : W1Inf R ε₁ ε₂ (ψ : R) :=
  spin3 ε₁ ε₂ (ψ : R) - (2 * ((ψ⁻¹ : Rˣ) : R)) •
    prod (𝕜 := R) (-1) (J ε₁ ε₂ (ψ : R)) (stressW ε₁ ε₂ ψ) -
    (third R * ((ψ⁻¹ : Rˣ) : R) ^ 2) • prod (𝕜 := R) (-1) (J ε₁ ε₂ (ψ : R))
      (prod (𝕜 := R) (-1) (J ε₁ ε₂ (ψ : R)) (J ε₁ ε₂ (ψ : R)))

/-- The stress tensor after subtracting the Heisenberg term has weight two. -/
theorem stressW_mem_wt : stressW ε₁ ε₂ ψ ∈ wt R ε₁ ε₂ (ψ : R) 2 := by
  have h := prod_mem_wt (R := R) (J_mem_wt (ε₁ := ε₁) (ε₂ := ε₂) (ψ := (ψ : R))) J_mem_wt (-1)
  norm_num at h
  exact sub_mem (stress_mem_wt ε₁ ε₂ (ψ : R)) (Submodule.smul_mem _ _ h)

/-- The corrected spin-three field is homogeneous of weight three. -/
theorem primaryW_mem_wt : primaryW ε₁ ε₂ ψ ∈ wt R ε₁ ε₂ (ψ : R) 3 := by
  have hJ := J_mem_wt (R := R) (ε₁ := ε₁) (ε₂ := ε₂) (ψ := (ψ : R))
  have h1 := prod_mem_wt hJ (stressW_mem_wt ε₁ ε₂ ψ) (-1)
  have h2 := prod_mem_wt hJ (prod_mem_wt hJ hJ (-1)) (-1)
  norm_num at h1 h2
  exact sub_mem (sub_mem (spin3_mem_wt ε₁ ε₂ (ψ : R)) (Submodule.smul_mem _ _ h1))
    (Submodule.smul_mem _ _ h2)

/-- `T'` commutes with `J`. -/
theorem current_stressW (k : ℕ) :
    prod (𝕜 := R) (k : ℤ) (J ε₁ ε₂ (ψ : R)) (stressW ε₁ ε₂ ψ) = 0 := by
  have h := isCurrent_J ε₁ ε₂ (ψ : R)
  rcases k with _ | _ | _ | k
  · exact current_zero ε₁ ε₂ (ψ : R) _
  · change prod (𝕜 := R) 1 _ _ = 0
    unfold stressW
    rw [map_sub, map_smul, h.one_sq, current_one_stress, smul_smul]
    have e : half R * ((ψ⁻¹ : Rˣ) : R) * (2 * (ψ : R)) = 1 := by
      linear_combination (2 * half R) * inv_mul_unit ψ + two_mul_half (R := R)
    rw [e, one_smul, sub_self]
  · change prod (𝕜 := R) 2 _ _ = 0
    unfold stressW
    rw [map_sub, map_smul, h.two_sq, current_two_stress, smul_zero, sub_zero]
  · exact current_of_weight ε₁ ε₂ (ψ : R) (d := 2) (by exact_mod_cast stressW_mem_wt ε₁ ε₂ ψ)
      (by push_cast; omega)

/-- `W` commutes with `J`. -/
theorem current_primaryW (k : ℕ) :
    prod (𝕜 := R) (k : ℤ) (J ε₁ ε₂ (ψ : R)) (primaryW ε₁ ε₂ ψ) = 0 := by
  have h := isCurrent_J ε₁ ε₂ (ψ : R)
  have h1 := current_stressW ε₁ ε₂ ψ 1
  have h2 := current_stressW ε₁ ε₂ ψ 2
  have h3 := current_stressW ε₁ ε₂ ψ 3
  norm_num at h1 h2 h3
  rcases k with _ | _ | _ | _ | k
  · exact current_zero ε₁ ε₂ (ψ : R) _
  · change prod (𝕜 := R) 1 _ _ = 0
    unfold primaryW
    rw [map_sub, map_sub, map_smul, map_smul, h.one_cube, current_one_spin3, h.one_neg_one, h1,
      map_zero, zero_add]
    unfold stressW
    have e1 := inv_mul_unit ψ
    have e2 := two_mul_half (R := R)
    have e3 := three_mul_third (R := R)
    match_scalars
    · linear_combination (-2 : R) * e1
    · linear_combination (2 * (half R * ((ψ⁻¹ : Rˣ) : R)) - 3 * third R * ((ψ⁻¹ : Rˣ) : R)) * e1 +
        ((ψ⁻¹ : Rˣ) : R) * e2 - ((ψ⁻¹ : Rˣ) : R) * e3
  · change prod (𝕜 := R) 2 _ _ = 0
    unfold primaryW
    rw [map_sub, map_sub, map_smul, map_smul, h.two_cube, current_two_spin3, h.two_neg_one, h2,
      map_zero, smul_zero, smul_zero, sub_zero, sub_zero]
  · change prod (𝕜 := R) 3 _ _ = 0
    unfold primaryW
    rw [map_sub, map_sub, map_smul, map_smul, h.three_cube, current_three_spin3, h.three_neg_one, h3,
      map_zero, smul_zero, smul_zero, sub_zero, sub_zero]
  · exact current_of_weight ε₁ ε₂ (ψ : R) (d := 3) (by exact_mod_cast primaryW_mem_wt ε₁ ε₂ ψ)
      (by push_cast; omega)

/-- The corrected stress tensor belongs to the commutant of the current. -/
theorem stressW_mem : stressW ε₁ ε₂ ψ ∈ (wInfty ε₁ ε₂ ψ).carrier := current_stressW ε₁ ε₂ ψ

/-- The corrected spin-three field belongs to the commutant of the current. -/
theorem primaryW_mem : primaryW ε₁ ε₂ ψ ∈ (wInfty ε₁ ε₂ ψ).carrier := current_primaryW ε₁ ε₂ ψ

/-- On `W_∞` the nonnegative modes of `T'` and `T` agree. -/
theorem stressW_prod (n : ℕ) {v : W1Inf R ε₁ ε₂ (ψ : R)} (hv : v ∈ (wInfty ε₁ ε₂ ψ).carrier) :
    prod (𝕜 := R) (n : ℤ) (stressW ε₁ ε₂ ψ) v = prod (𝕜 := R) (n : ℤ) (stress ε₁ ε₂ (ψ : R)) v := by
  unfold stressW
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, normal_formula,
    finiteSum_eq_zero fun j => ?_, smul_zero, sub_zero]
  have e : (n : ℤ) + j = ((n + j : ℕ) : ℤ) := by push_cast; rfl
  rw [e, hv (n + j), hv j, map_zero, map_zero, add_zero]

/-- The stress tensor has no third-order pole with the normally ordered square of the current. -/
theorem stress_two_JJ :
    prod (𝕜 := R) 2 (stress ε₁ ε₂ (ψ : R))
      (prod (𝕜 := R) (-1) (J ε₁ ε₂ (ψ : R)) (J ε₁ ε₂ (ψ : R))) = 0 := by
  have h1 : prod (𝕜 := R) 1 (stress ε₁ ε₂ (ψ : R)) (J ε₁ ε₂ (ψ : R)) =
      (1 : R) • J ε₁ ε₂ (ψ : R) := by
    have h := stress_one_gen ε₁ ε₂ (ψ : R) 0
    rwa [Nat.cast_zero, zero_add] at h
  rw [stress_two_mode (stress_zero ε₁ ε₂ (ψ : R) _) h1, stress_current ε₁ ε₂ (ψ : R) (le_refl 2),
    map_zero, map_zero, LinearMap.zero_apply]
  have e : (-1 : ℤ) + 1 = 0 := by norm_num
  rw [e, current_zero, smul_zero, add_zero, add_zero]

/-- The fourth-order pole of the stress tensor with the squared current is the level times the vacuum. -/
theorem stress_three_JJ :
    prod (𝕜 := R) 3 (stress ε₁ ε₂ (ψ : R))
      (prod (𝕜 := R) (-1) (J ε₁ ε₂ (ψ : R)) (J ε₁ ε₂ (ψ : R))) = (ψ : R) • vac (𝕜 := R) := by
  have h1 : prod (𝕜 := R) 1 (stress ε₁ ε₂ (ψ : R)) (J ε₁ ε₂ (ψ : R)) = J ε₁ ε₂ (ψ : R) := by
    have h := stress_one_gen ε₁ ε₂ (ψ : R) 0
    rwa [Nat.cast_zero, zero_add, one_smul] at h
  have h := comm_formula_nat (R := R) (stress ε₁ ε₂ (ψ : R)) (J ε₁ ε₂ (ψ : R)) (J ε₁ ε₂ (ψ : R))
    3 (-1)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  have c1 : Nat.choose 3 1 = 3 := by decide
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, stress_zero, h1,
    stress_current ε₁ ε₂ (ψ : R) (le_refl 2),
    stress_current ε₁ ε₂ (ψ : R) (by norm_num : (2 : ℤ) ≤ 3),
    Nat.choose_zero_right, c1, map_zero, LinearMap.zero_apply, smul_zero, add_zero, zero_add,
    one_smul, prod_T_left] at h
  rw [h]
  have e1 : (3 : ℤ) + -1 - 0 - 1 = 1 := by norm_num
  have e2 : (3 : ℤ) + -1 - 1 = 1 := by norm_num
  rw [e1, e2, current_one, smul_smul, smul_smul, ← add_smul]
  congr 1
  push_cast
  ring

/-- **`T'` is a conformal vector of `W_∞` with central charge `c - 1`.** -/
def virasoroW : VirasoroElement R (wInfty ε₁ ε₂ ψ).carrier where
  omega := ⟨stressW ε₁ ε₂ ψ, stressW_mem ε₁ ε₂ ψ⟩
  centralCharge := centralCharge ε₁ ε₂ (ψ : R) - 1
  omega_even := VertexAlgebra.proj_even_eq _
  L_neg_one_eq_T v := Subtype.ext (by
    have h := stressW_prod ε₁ ε₂ ψ 0 v.2
    exact h.trans (stress_zero ε₁ ε₂ (ψ : R) _))
  omega_zero := Subtype.ext (by
    have h := stressW_prod ε₁ ε₂ ψ 0 (stressW_mem ε₁ ε₂ ψ)
    exact h.trans (stress_zero ε₁ ε₂ (ψ : R) _))
  omega_one := Subtype.ext (by
    have h := stressW_prod ε₁ ε₂ ψ 1 (stressW_mem ε₁ ε₂ ψ)
    have h1 := stress_one ε₁ ε₂ (ψ : R) (d := 2) (x := stressW ε₁ ε₂ ψ)
      (by exact_mod_cast stressW_mem_wt ε₁ ε₂ ψ)
    refine h.trans ?_
    change prod (𝕜 := R) 1 _ _ = (2 : R) • stressW ε₁ ε₂ ψ
    exact_mod_cast h1)
  omega_two := Subtype.ext (by
    have h := stressW_prod ε₁ ε₂ ψ 2 (stressW_mem ε₁ ε₂ ψ)
    refine h.trans ?_
    change prod (𝕜 := R) 2 (stress ε₁ ε₂ (ψ : R)) (stressW ε₁ ε₂ ψ) = 0
    unfold stressW
    rw [map_sub, map_smul, stress_two, stress_two_JJ, smul_zero, sub_zero])
  omega_three := Subtype.ext (by
    have h := stressW_prod ε₁ ε₂ ψ 3 (stressW_mem ε₁ ε₂ ψ)
    refine h.trans ?_
    change prod (𝕜 := R) 3 (stress ε₁ ε₂ (ψ : R)) (stressW ε₁ ε₂ ψ) =
      (half R * (centralCharge ε₁ ε₂ (ψ : R) - 1)) • vac (𝕜 := R)
    unfold stressW
    rw [map_sub, map_smul, stress_three, stress_three_JJ, smul_smul, ← sub_smul]
    congr 1
    linear_combination (-half R) * inv_mul_unit ψ)
  omega_ge_four n hn := Subtype.ext (prod_eq_zero_of_wt (by omega) (stressW_mem_wt ε₁ ε₂ ψ)
    (stressW_mem_wt ε₁ ε₂ ψ))

/-! ### `W` is primary -/

/-- Charge conjugation fixes the corrected stress tensor. -/
theorem dualHom_stressW : dualHom ε₁ ε₂ (ψ : R) (stressW ε₁ ε₂ ψ) = stressW ε₁ ε₂ ψ := by
  unfold stressW
  rw [map_sub, map_smul, VertexAlgHom.map_prod, dualHom_stress, dualHom_J, map_neg, map_neg,
    LinearMap.neg_apply, neg_neg]

/-- Charge conjugation negates the corrected spin-three field. -/
theorem dualHom_primaryW : dualHom ε₁ ε₂ (ψ : R) (primaryW ε₁ ε₂ ψ) = -primaryW ε₁ ε₂ ψ := by
  unfold primaryW
  rw [map_sub, map_sub, map_smul, map_smul, VertexAlgHom.map_prod, VertexAlgHom.map_prod,
    VertexAlgHom.map_prod, dualHom_spin3, dualHom_J, dualHom_stressW]
  simp only [map_neg, LinearMap.neg_apply, neg_neg]
  module

variable {ε₁ ε₂ ψ}

/-- A vector of weight one that commutes with `J` vanishes. -/
theorem eq_zero_of_weight_one {x : W1Inf R ε₁ ε₂ (ψ : R)} (hx : x ∈ wt R ε₁ ε₂ (ψ : R) 1)
    (hc : x ∈ (wInfty ε₁ ε₂ ψ).carrier) : x = 0 := by
  obtain ⟨c, rfl⟩ := exists_smul_J hx
  have h := hc 1
  rw [Nat.cast_one, map_smul, current_one, smul_smul] at h
  have h1 : c = 0 := by
    have h2 := smul_vac_eq_zero h
    linear_combination ((ψ⁻¹ : Rˣ) : R) * h2 - c * inv_mul_unit ψ
  rw [h1, zero_smul]

/-- The vectors of weight two that commute with `J` are the multiples of `T'`. -/
theorem exists_smul_stressW {x : W1Inf R ε₁ ε₂ (ψ : R)} (hx : x ∈ wt R ε₁ ε₂ (ψ : R) 2)
    (hc : x ∈ (wInfty ε₁ ε₂ ψ).carrier) : ∃ α : R, x = α • stressW ε₁ ε₂ ψ := by
  obtain ⟨α, β, γ, rfl⟩ := exists_weight_two hx
  have h := isCurrent_J ε₁ ε₂ (ψ : R)
  -- subtract `α T'`; the rest is a combination of `JJ` and `∂J`
  obtain ⟨β', γ', h1⟩ : ∃ β' γ' : R, α • gen ε₁ ε₂ (ψ : R) 1 +
      β • prod (𝕜 := R) (-1) (J ε₁ ε₂ (ψ : R)) (J ε₁ ε₂ (ψ : R)) +
      γ • T (𝕜 := R) (J ε₁ ε₂ (ψ : R)) = α • stressW ε₁ ε₂ ψ +
      (β' • prod (𝕜 := R) (-1) (J ε₁ ε₂ (ψ : R)) (J ε₁ ε₂ (ψ : R)) +
      γ' • T (𝕜 := R) (J ε₁ ε₂ (ψ : R))) := by
    refine ⟨β + α * (half R * (ε₁ * ε₂)) + α * (half R * ((ψ⁻¹ : Rˣ) : R)),
      γ + α * (half R * (sigma₃ ε₁ ε₂ * ψ + eps₃ ε₁ ε₂)), ?_⟩
    unfold stressW stress
    module
  rw [h1] at hc ⊢
  have h2 : β' • prod (𝕜 := R) (-1) (J ε₁ ε₂ (ψ : R)) (J ε₁ ε₂ (ψ : R)) +
      γ' • T (𝕜 := R) (J ε₁ ε₂ (ψ : R)) ∈ (wInfty ε₁ ε₂ ψ).carrier := by
    have h3 := sub_mem hc (Submodule.smul_mem _ α (stressW_mem ε₁ ε₂ ψ))
    rwa [add_sub_cancel_left] at h3
  have hβ : β' = 0 := by
    have h3 := h2 1
    rw [Nat.cast_one, map_add, map_smul, map_smul, h.one_sq, h.one_T, smul_zero, add_zero,
      smul_smul] at h3
    have h4 := smul_J_eq_zero h3
    have h5 := two_mul_half (R := R)
    linear_combination (half R * ((ψ⁻¹ : Rˣ) : R)) * h4 - (2 * half R * β') * inv_mul_unit ψ -
      β' * h5
  have hγ : γ' = 0 := by
    have h3 := h2 2
    rw [Nat.cast_ofNat, map_add, map_smul, map_smul, h.two_sq, h.two_T, smul_zero, zero_add,
      smul_smul] at h3
    have h4 := smul_vac_eq_zero h3
    have h5 := two_mul_half (R := R)
    linear_combination (half R * ((ψ⁻¹ : Rˣ) : R)) * h4 - (2 * half R * γ') * inv_mul_unit ψ -
      γ' * h5
  exact ⟨α, by rw [hβ, hγ, zero_smul, zero_smul, add_zero, add_zero]⟩

variable (ε₁ ε₂ ψ)

/-- The first product with the corrected stress tensor acts by three on the spin-three primary. -/
theorem primaryW_one : prod (𝕜 := R) 1 (stressW ε₁ ε₂ ψ) (primaryW ε₁ ε₂ ψ) =
    (3 : R) • primaryW ε₁ ε₂ ψ := by
  have h := stressW_prod ε₁ ε₂ ψ 1 (primaryW_mem ε₁ ε₂ ψ)
  have h1 := stress_one ε₁ ε₂ (ψ : R) (d := 3) (x := primaryW ε₁ ε₂ ψ)
    (by exact_mod_cast primaryW_mem_wt ε₁ ε₂ ψ)
  rw [Nat.cast_one] at h
  rw [h]
  exact_mod_cast h1

/-- `L₁W = 0`. -/
theorem primaryW_two : prod (𝕜 := R) 2 (stressW ε₁ ε₂ ψ) (primaryW ε₁ ε₂ ψ) = 0 := by
  have hw := prod_mem_wt (stressW_mem_wt ε₁ ε₂ ψ) (primaryW_mem_wt ε₁ ε₂ ψ) 2
  norm_num at hw
  obtain ⟨α, hα⟩ := exists_smul_stressW hw
    ((wInfty ε₁ ε₂ ψ).prod_mem' 2 (stressW_mem ε₁ ε₂ ψ) (primaryW_mem ε₁ ε₂ ψ))
  -- duality maps the product to its negative, but fixes `T'`
  have h1 : dualHom ε₁ ε₂ (ψ : R) (prod (𝕜 := R) 2 (stressW ε₁ ε₂ ψ) (primaryW ε₁ ε₂ ψ)) =
      -prod (𝕜 := R) 2 (stressW ε₁ ε₂ ψ) (primaryW ε₁ ε₂ ψ) := by
    rw [VertexAlgHom.map_prod, dualHom_stressW, dualHom_primaryW, map_neg]
  refine eq_zero_of_eq_neg (R := R) ?_
  rw [← h1, hα, map_smul, dualHom_stressW]

/-- `L₂W = 0`. -/
theorem primaryW_three : prod (𝕜 := R) 3 (stressW ε₁ ε₂ ψ) (primaryW ε₁ ε₂ ψ) = 0 := by
  have hw := prod_mem_wt (stressW_mem_wt ε₁ ε₂ ψ) (primaryW_mem_wt ε₁ ε₂ ψ) 3
  norm_num at hw
  exact eq_zero_of_weight_one hw
    ((wInfty ε₁ ε₂ ψ).prod_mem' 3 (stressW_mem ε₁ ε₂ ψ) (primaryW_mem ε₁ ε₂ ψ))

/-- `L₃W = 0`. -/
theorem primaryW_four : prod (𝕜 := R) 4 (stressW ε₁ ε₂ ψ) (primaryW ε₁ ε₂ ψ) = 0 := by
  have hw := prod_mem_wt (stressW_mem_wt ε₁ ε₂ ψ) (primaryW_mem_wt ε₁ ε₂ ψ) 4
  norm_num at hw
  have h1 : dualHom ε₁ ε₂ (ψ : R) (prod (𝕜 := R) 4 (stressW ε₁ ε₂ ψ) (primaryW ε₁ ε₂ ψ)) =
      -prod (𝕜 := R) 4 (stressW ε₁ ε₂ ψ) (primaryW ε₁ ε₂ ψ) := by
    rw [VertexAlgHom.map_prod, dualHom_stressW, dualHom_primaryW, map_neg]
  refine eq_zero_of_eq_neg (R := R) ?_
  rw [← h1]
  nth_rewrite 2 [eq_smul_vac hw]
  rw [map_smul, VertexAlgHom.map_vac, ← eq_smul_vac hw]

end Fields

/-! ### Generation of `W_∞` -/

section Generated

variable (ψ : Rˣ)

/-- **`W_∞` is generated by `T'` and the primary field `W` of spin three.** -/
theorem wInfty_generated {A : Submodule R (wInfty ε₁ ε₂ ψ).carrier} (hvac : vac (𝕜 := R) ∈ A)
    (hprod : ∀ (n : ℤ) (x y : (wInfty ε₁ ε₂ ψ).carrier), x ∈ A → y ∈ A →
      prod (𝕜 := R) n x y ∈ A)
    (hT : (⟨stressW ε₁ ε₂ ψ, stressW_mem ε₁ ε₂ ψ⟩ : (wInfty ε₁ ε₂ ψ).carrier) ∈ A)
    (hW : (⟨primaryW ε₁ ε₂ ψ, primaryW_mem ε₁ ε₂ ψ⟩ : (wInfty ε₁ ε₂ ψ).carrier) ∈ A) : A = ⊤ := by
  let H := MultiHeisenbergVOA R 1 (ψ : R)
  -- the subalgebra `H ⊗ A`
  let P : Submodule R (H ⊗[R] (wInfty ε₁ ε₂ ψ).carrier) :=
    LinearMap.range (TensorProduct.map (LinearMap.id : H →ₗ[R] H) A.subtype)
  have hP : ∀ (x : H) (a : (wInfty ε₁ ε₂ ψ).carrier), a ∈ A → x ⊗ₜ[R] a ∈ P := fun x a ha =>
    ⟨x ⊗ₜ (⟨a, ha⟩ : A), rfl⟩
  have hPprod : ∀ (n : ℤ) (s t : H ⊗[R] (wInfty ε₁ ε₂ ψ).carrier), s ∈ P → t ∈ P →
      prod (𝕜 := R) n s t ∈ P := by
    rintro n _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    induction s using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, LinearMap.add_apply]; exact add_mem hx hy
    | tmul x a =>
      induction t using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
      | tmul y b =>
        rw [TensorProduct.map_tmul, TensorProduct.map_tmul]
        obtain ⟨B, C, hB, hC⟩ := exists_bounds (R := R) n x y (a : (wInfty ε₁ ε₂ ψ).carrier)
          (b : (wInfty ε₁ ε₂ ψ).carrier)
        change prod (𝕜 := R) n (x ⊗ₜ[R] (a : (wInfty ε₁ ε₂ ψ).carrier))
          (y ⊗ₜ[R] (b : (wInfty ε₁ ε₂ ψ).carrier)) ∈ P
        rw [prod_tmul n x y _ _ hB hC]
        exact Submodule.sum_mem _ fun r _ => hP _ _ (hprod _ _ _ a.2 b.2)
  let E := decoupleU1 ε₁ ε₂ ψ
  have hEvac : ∀ c : (wInfty ε₁ ε₂ ψ).carrier, E (vac (𝕜 := R) ⊗ₜ c) = c.1 := fun c =>
    decouplingHom_vac_tmul (isCurrent_J ε₁ ε₂ (ψ : R)) c
  have hEl : ∀ (x : H) (c : (wInfty ε₁ ε₂ ψ).carrier), E (x ⊗ₜ c) =
      prod (𝕜 := R) (-1) (heisenbergHom (isCurrent_J ε₁ ε₂ (ψ : R)) x) c.1 := fun _ _ => rfl
  -- its image contains `J`, `T`, `V`
  have htop : P.map E.hom.toLinearMap = ⊤ := by
    have hJJ : heisenbergHom (isCurrent_J ε₁ ε₂ (ψ : R)) (prod (𝕜 := R) (-1)
        (MultiHeisenbergVOA.J 0) (MultiHeisenbergVOA.J 0)) =
        prod (𝕜 := R) (-1) (J ε₁ ε₂ (ψ : R)) (J ε₁ ε₂ (ψ : R)) := by
      rw [VertexAlgHom.map_prod, heisenbergHom_J]
    refine eq_top_of_mem ?_ ?_ ?_ ?_ ?_
    · exact ⟨vac (𝕜 := R) ⊗ₜ vac (𝕜 := R), hP _ _ hvac, (hEvac _)⟩
    · rintro n _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
      exact ⟨_, hPprod n s t hs ht, E.hom.map_prod n s t⟩
    · refine ⟨MultiHeisenbergVOA.J 0 ⊗ₜ vac (𝕜 := R), hP _ _ hvac, ?_⟩
      refine (hEl _ _).trans ?_
      rw [heisenbergHom_J]; exact prod_neg_one_vac _
    · refine ⟨vac (𝕜 := R) ⊗ₜ ⟨stressW ε₁ ε₂ ψ, stressW_mem ε₁ ε₂ ψ⟩ +
        (half R * ((ψ⁻¹ : Rˣ) : R)) • (prod (𝕜 := R) (-1) (MultiHeisenbergVOA.J 0)
          (MultiHeisenbergVOA.J 0) ⊗ₜ vac (𝕜 := R)),
        add_mem (hP _ _ hT) (Submodule.smul_mem _ _ (hP _ _ hvac)), ?_⟩
      refine (map_add E.hom.toLinearMap _ _).trans ?_
      rw [map_smul]
      have h1 : E.hom.toLinearMap (prod (𝕜 := R) (-1) (MultiHeisenbergVOA.J 0)
          (MultiHeisenbergVOA.J 0) ⊗ₜ vac (𝕜 := R)) =
          prod (𝕜 := R) (-1) (J ε₁ ε₂ (ψ : R)) (J ε₁ ε₂ (ψ : R)) := by
        refine (hEl _ _).trans ?_
        rw [hJJ]; exact prod_neg_one_vac _
      rw [h1]
      refine (congrArg (· + _) (hEvac _)).trans ?_
      change stressW ε₁ ε₂ ψ + _ = _
      unfold stressW
      abel
    · refine ⟨vac (𝕜 := R) ⊗ₜ ⟨primaryW ε₁ ε₂ ψ, primaryW_mem ε₁ ε₂ ψ⟩ +
        ((2 * ((ψ⁻¹ : Rˣ) : R)) • (MultiHeisenbergVOA.J 0 ⊗ₜ
          ⟨stressW ε₁ ε₂ ψ, stressW_mem ε₁ ε₂ ψ⟩) +
        (third R * ((ψ⁻¹ : Rˣ) : R) ^ 2) • (prod (𝕜 := R) (-1) (MultiHeisenbergVOA.J 0)
          (prod (𝕜 := R) (-1) (MultiHeisenbergVOA.J 0) (MultiHeisenbergVOA.J 0)) ⊗ₜ
            vac (𝕜 := R))),
        add_mem (hP _ _ hW) (add_mem (Submodule.smul_mem _ _ (hP _ _ hT))
          (Submodule.smul_mem _ _ (hP _ _ hvac))), ?_⟩
      refine (map_add E.hom.toLinearMap _ _).trans ?_
      rw [map_add, map_smul, map_smul]
      have h1 : E.hom.toLinearMap (prod (𝕜 := R) (-1) (MultiHeisenbergVOA.J 0)
          (prod (𝕜 := R) (-1) (MultiHeisenbergVOA.J 0) (MultiHeisenbergVOA.J 0)) ⊗ₜ
            vac (𝕜 := R)) = prod (𝕜 := R) (-1) (J ε₁ ε₂ (ψ : R))
              (prod (𝕜 := R) (-1) (J ε₁ ε₂ (ψ : R)) (J ε₁ ε₂ (ψ : R))) := by
        refine (hEl _ _).trans ?_
        rw [VertexAlgHom.map_prod, hJJ, heisenbergHom_J]; exact prod_neg_one_vac _
      have h2 : E.hom.toLinearMap (MultiHeisenbergVOA.J 0 ⊗ₜ
          ⟨stressW ε₁ ε₂ ψ, stressW_mem ε₁ ε₂ ψ⟩) =
          prod (𝕜 := R) (-1) (J ε₁ ε₂ (ψ : R)) (stressW ε₁ ε₂ ψ) := by
        refine (hEl _ _).trans ?_
        rw [heisenbergHom_J]
      rw [h1, h2]
      refine (congrArg (· + _) (hEvac _)).trans ?_
      change primaryW ε₁ ε₂ ψ + _ = _
      unfold primaryW
      abel
  -- project to the second factor
  refine top_unique fun c _ => ?_
  obtain ⟨t, ht, htc⟩ : c.1 ∈ P.map E.hom.toLinearMap := htop ▸ Submodule.mem_top
  have h1 : t = vac (𝕜 := R) ⊗ₜ c := E.toLinearEquiv.injective (htc.trans (hEvac c).symm)
  obtain ⟨s, rfl⟩ := ht
  let F : H ⊗[R] (wInfty ε₁ ε₂ ψ).carrier →ₗ[R] (wInfty ε₁ ε₂ ψ).carrier :=
    (TensorProduct.lid R _).toLinearMap ∘ₗ TensorProduct.map MultiHeisenbergVOA.counit LinearMap.id
  have h2 : ∀ s : H ⊗[R] A, F (TensorProduct.map LinearMap.id A.subtype s) ∈ A := by
    intro s
    induction s using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
    | tmul x a => exact Submodule.smul_mem _ (MultiHeisenbergVOA.counit x) a.2
  have h3 := h2 s
  rw [h1] at h3
  have h4 : F (vac (𝕜 := R) ⊗ₜ c) = c := by
    change MultiHeisenbergVOA.counit (vac (𝕜 := R) : H) • c = c
    rw [MultiHeisenbergVOA.vac_eq, MultiHeisenbergVOA.counit_vac, one_smul]
  rwa [h4] at h3

end Generated

end W1Inf

end W1Infinity
