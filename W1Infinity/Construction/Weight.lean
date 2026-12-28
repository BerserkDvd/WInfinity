module

public import W1Infinity.Construction.Symbols
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conformal weights of the free bosons and Miura monomials
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Fock

open scoped TensorProduct
open W1Infinity.Algebra W1Infinity.VOA

section ConformalWeight

variable {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] {L : ℕ} {κ : 𝕜}

/-- Homogeneous conformal weight predicate on `MultiHeisenbergVOA 𝕜 L κ`:
every monomial in `v.val.support` has `monoWeight m = w`. -/
def ConformalWtEq (w : ℕ) (v : MultiHeisenbergVOA 𝕜 L κ) : Prop :=
  ∀ m ∈ v.val.support, MultiHeisenbergVOA.monoWeight m = w

omit [Algebra ℚ 𝕜] in
theorem ConformalWtEq_zero (w : ℕ) : ConformalWtEq w (0 : MultiHeisenbergVOA 𝕜 L κ) := by
  intro m hm; simp at hm

omit [Algebra ℚ 𝕜] in
theorem ConformalWtEq_vac : ConformalWtEq 0 (MultiHeisenbergVOA.vac (𝕜 := 𝕜) (L := L) (κ := κ)) := by
  intro m hm
  rw [MultiHeisenbergVOA.vac_val] at hm
  have hm0 : m = 0 := by
    by_contra hne
    have h0 : (1 : MvPolynomial (Fin L × ℕ) 𝕜).coeff m = 0 := by
      rw [MvPolynomial.coeff_one, ite_eq_right (Ne.symm hne)]
    exact MvPolynomial.mem_support_iff.mp hm h0
  subst hm0; exact MultiHeisenbergVOA.monoWeight_zero

omit [Algebra ℚ 𝕜] in
theorem ConformalWtEq_add {w : ℕ} {u v : MultiHeisenbergVOA 𝕜 L κ}
    (hu : ConformalWtEq w u) (hv : ConformalWtEq w v) : ConformalWtEq w (u + v) := by
  intro m hm
  rw [MultiHeisenbergVOA.add_val] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hu m h
  · exact hv m h

omit [Algebra ℚ 𝕜] in
theorem ConformalWtEq_neg {w : ℕ} {u : MultiHeisenbergVOA 𝕜 L κ}
    (hu : ConformalWtEq w u) : ConformalWtEq w (-u) := by
  intro m hm
  rw [MultiHeisenbergVOA.neg_val] at hm
  have hne := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_neg] at hne
  exact hu m (MvPolynomial.mem_support_iff.mpr fun h0 => hne (by rw [h0, neg_zero]))

omit [Algebra ℚ 𝕜] in
theorem ConformalWtEq_sub {w : ℕ} {u v : MultiHeisenbergVOA 𝕜 L κ}
    (hu : ConformalWtEq w u) (hv : ConformalWtEq w v) : ConformalWtEq w (u - v) := by
  rw [sub_eq_add_neg]; exact ConformalWtEq_add hu (ConformalWtEq_neg hv)

omit [Algebra ℚ 𝕜] in
theorem ConformalWtEq_smul {w : ℕ} (c : 𝕜) {u : MultiHeisenbergVOA 𝕜 L κ}
    (hu : ConformalWtEq w u) : ConformalWtEq w (c • u) := by
  intro m hm
  rw [MultiHeisenbergVOA.smul_val] at hm
  exact hu m (MvPolynomial.support_smul hm)

omit [Algebra ℚ 𝕜] in
theorem ConformalWtEq_sum {ι : Type*} {w : ℕ} (s : Finset ι) (f : ι → MultiHeisenbergVOA 𝕜 L κ)
    (hf : ∀ i ∈ s, ConformalWtEq w (f i)) : ConformalWtEq w (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ConformalWtEq_zero w
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact ConformalWtEq_add (hf a (Finset.mem_insert_self a t))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

omit [Algebra ℚ 𝕜] in
theorem ConformalWtEq_J (i : Fin L) : ConformalWtEq 1 (MultiHeisenbergVOA.J (𝕜 := 𝕜) (κ := κ) i) := by
  intro m hm
  rw [MultiHeisenbergVOA.J_val] at hm
  have hmeq : m = Finsupp.single (i, 0) 1 := by
    by_contra hne
    have h0 : (MvPolynomial.X (R := 𝕜) (i, 0)).coeff m = 0 := by
      rw [MvPolynomial.coeff_X, ite_eq_right (Ne.symm hne)]
    exact MvPolynomial.mem_support_iff.mp hm h0
  subst hmeq
  rw [MultiHeisenbergVOA.monoWeight_single]

omit [Algebra ℚ 𝕜] in
theorem ConformalWtEq_mul_poly {w₁ w₂ : ℕ} {p q : MvPolynomial (Fin L × ℕ) 𝕜}
    (hp : ∀ m ∈ p.support, MultiHeisenbergVOA.monoWeight m = w₁)
    (hq : ∀ m ∈ q.support, MultiHeisenbergVOA.monoWeight m = w₂) :
    ∀ m ∈ (p * q).support, MultiHeisenbergVOA.monoWeight m = w₁ + w₂ := by
  intro m hm
  rcases Finset.mem_add.mp (MvPolynomial.support_mul p q hm) with ⟨a, ha, b, hb, rfl⟩
  rw [MultiHeisenbergVOA.monoWeight_add, hp a ha, hq b hb]

omit [Algebra ℚ 𝕜] in
theorem ConformalWtEq_rename {L₁ L₂ w : ℕ} (f : Fin L₁ → Fin L₂)
    {v : MultiHeisenbergVOA 𝕜 L₁ κ} (hv : ConformalWtEq w v) :
    ConformalWtEq w (MultiHeisenbergVOA.renameBosons f v) := by
  intro m hm
  rw [MultiHeisenbergVOA.renameBosons_val] at hm
  have hmap : MvPolynomial.rename (fun p : Fin L₁ × ℕ => (f p.1, p.2)) v.val =
      ∑ μ ∈ v.val.support, MvPolynomial.monomial
        (Finsupp.mapDomain (fun p : Fin L₁ × ℕ => (f p.1, p.2)) μ) (v.val.coeff μ) := by
    conv_lhs => rw [v.val.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun μ _ => by rw [MvPolynomial.rename_monomial]
  rw [hmap] at hm
  rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨μ, hμ, hmμ⟩
  have hmeq : m = Finsupp.mapDomain (fun p : Fin L₁ × ℕ => (f p.1, p.2)) μ := by
    by_contra hne
    have h0 : (MvPolynomial.monomial
        (Finsupp.mapDomain (fun p : Fin L₁ × ℕ => (f p.1, p.2)) μ) (v.val.coeff μ)).coeff m = 0 := by
      rw [MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm hne)]
    exact MvPolynomial.mem_support_iff.mp hmμ h0
  subst hmeq
  unfold MultiHeisenbergVOA.monoWeight
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
  exact hv μ hμ

omit [Algebra ℚ 𝕜] in
theorem ConformalWtEq_T {w : ℕ} {v : MultiHeisenbergVOA 𝕜 L κ}
    (hv : ConformalWtEq w v) : ConformalWtEq (w + 1) (MultiHeisenbergVOA.T v) := by
  have hmon : ∀ (μ : (Fin L × ℕ) →₀ ℕ) (c : 𝕜),
      ∀ m ∈ (MultiHeisenbergVOA.T_poly (𝕜 := 𝕜) L (MvPolynomial.monomial μ c)).support,
        MultiHeisenbergVOA.monoWeight m = MultiHeisenbergVOA.monoWeight μ + 1 := by
    intro μ c
    revert c
    induction μ using Finsupp.induction with
    | zero =>
      intro c m hm
      rw [MvPolynomial.monomial_zero', MultiHeisenbergVOA.T_poly_C] at hm
      simp at hm
    | single_add a k ν ha hk ih =>
      intro c
      have hsplit : MvPolynomial.monomial (Finsupp.single a k + ν) c =
          (MvPolynomial.X a) ^ k * MvPolynomial.monomial ν c := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
      rw [hsplit, MultiHeisenbergVOA.T_poly_mul]
      have hpow_wt : ∀ n : ℕ, ∀ m ∈ ((MvPolynomial.X a : MvPolynomial (Fin L × ℕ) 𝕜) ^ n).support,
          MultiHeisenbergVOA.monoWeight m = n * (a.2 + 1) := by
        intro n m hm
        rw [MvPolynomial.X_pow_eq_monomial] at hm
        have hmeq : m = Finsupp.single a n := by
          by_contra hne
          have h0 : (MvPolynomial.monomial (Finsupp.single a n) (1 : 𝕜)).coeff m = 0 := by
            rw [MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm hne)]
          exact MvPolynomial.mem_support_iff.mp hm h0
        subst hmeq
        exact MultiHeisenbergVOA.monoWeight_single a.1 a.2 n
      have hTpow : ∀ n : ℕ, ∀ m ∈ (MultiHeisenbergVOA.T_poly (𝕜 := 𝕜) L
          ((MvPolynomial.X a : MvPolynomial (Fin L × ℕ) 𝕜) ^ n)).support,
          MultiHeisenbergVOA.monoWeight m = n * (a.2 + 1) + 1 := by
        intro n
        induction n with
        | zero => intro m hm; simp [MultiHeisenbergVOA.T_poly_one] at hm
        | succ n ihn =>
          intro m hm
          rw [pow_succ, MultiHeisenbergVOA.T_poly_mul] at hm
          rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
          · have hX : ∀ x ∈ (MvPolynomial.X a : MvPolynomial (Fin L × ℕ) 𝕜).support,
                MultiHeisenbergVOA.monoWeight x = a.2 + 1 := by
              intro x hx
              have hxe : x = Finsupp.single a 1 := by
                by_contra hne
                have h0 : (MvPolynomial.X (R := 𝕜) a).coeff x = 0 := by
                  rw [MvPolynomial.coeff_X, ite_eq_right (Ne.symm hne)]
                exact MvPolynomial.mem_support_iff.mp hx h0
              subst hxe; simpa using MultiHeisenbergVOA.monoWeight_single a.1 a.2 1
            have := ConformalWtEq_mul_poly ihn hX m h1
            linarith
          · rcases a with ⟨i, r⟩
            rw [MultiHeisenbergVOA.T_poly_X, mul_smul_comm] at h2
            have h2' := MvPolynomial.support_smul h2
            have hX1 : ∀ x ∈ (MvPolynomial.X (i, r + 1) : MvPolynomial (Fin L × ℕ) 𝕜).support,
                MultiHeisenbergVOA.monoWeight x = r + 2 := by
              intro x hx
              have hxe : x = Finsupp.single (i, r + 1) 1 := by
                by_contra hne
                have h0 : (MvPolynomial.X (R := 𝕜) (i, r + 1)).coeff x = 0 := by
                  rw [MvPolynomial.coeff_X, ite_eq_right (Ne.symm hne)]
                exact MvPolynomial.mem_support_iff.mp hx h0
              subst hxe; simpa using MultiHeisenbergVOA.monoWeight_single i (r + 1) 1
            have := ConformalWtEq_mul_poly (hpow_wt n) hX1 m h2'
            linarith
      have hmonν : ∀ x ∈ (MvPolynomial.monomial ν c).support,
          MultiHeisenbergVOA.monoWeight x = MultiHeisenbergVOA.monoWeight ν := by
        intro x hx
        have hxe : x = ν := by
          by_contra hne
          have h0 : (MvPolynomial.monomial ν c).coeff x = 0 := by
            rw [MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm hne)]
          exact MvPolynomial.mem_support_iff.mp hx h0
        subst hxe; rfl
      intro m hm
      rw [MultiHeisenbergVOA.monoWeight_add, MultiHeisenbergVOA.monoWeight_single]
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
      · have := ConformalWtEq_mul_poly (hTpow k) hmonν m h1; omega
      · have := ConformalWtEq_mul_poly (hpow_wt k) (ih c) m h2; omega
  intro m hm
  rw [MultiHeisenbergVOA.T_val] at hm
  conv_lhs at hm => rw [v.val.as_sum]
  rw [map_sum] at hm
  rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨μ, hμ, hmμ⟩
  rw [hmon μ (v.val.coeff μ) m hmμ, hv μ hμ]

omit [Algebra ℚ 𝕜] in
theorem ConformalWtEq_iter_T (r : ℕ) {w : ℕ} {v : MultiHeisenbergVOA 𝕜 L κ}
    (hv : ConformalWtEq w v) : ConformalWtEq (w + r) (((MultiHeisenbergVOA.T (κ := κ))^[r]) v) := by
  induction r with
  | zero => simpa using hv
  | succ r ih =>
    rw [Function.iterate_succ_apply', ← add_assoc]
    exact ConformalWtEq_T ih

omit [Algebra ℚ 𝕜] in
/-- Unified integer conformal weight shift of `aMode i k`:
for any monomial `m` in `(aMode i k v).val.support`, `monoWeight m = w - k`. -/
theorem ConformalWtEq_aMode_int (i : Fin L) (k : ℤ) {w : ℕ} {v : MultiHeisenbergVOA 𝕜 L κ}
    (hv : ConformalWtEq w v) :
    ∀ m ∈ (MultiHeisenbergVOA.aMode (κ := κ) i k v).val.support,
      (MultiHeisenbergVOA.monoWeight m : ℤ) = (w : ℤ) - k := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  by_cases hkn : k < 0
  · let r := Int.toNat (-1 - k)
    have hkr : k = -1 - (r : ℤ) := by omega
    rw [hkr]
    intro m hm
    rw [MultiHeisenbergVOA.aMode_neg_val] at hm
    have hX : ∀ x ∈ (MvPolynomial.X (R := 𝕜) (i, r)).support,
        MultiHeisenbergVOA.monoWeight x = r + 1 := by
      intro x hx
      have hxe : x = Finsupp.single (i, r) 1 := by
        by_contra hne
        have h0 : (MvPolynomial.X (R := 𝕜) (i, r)).coeff x = 0 := by
          rw [MvPolynomial.coeff_X, ite_eq_right (Ne.symm hne)]
        exact MvPolynomial.mem_support_iff.mp hx h0
      subst hxe; simpa using MultiHeisenbergVOA.monoWeight_single i r 1
    have hwt := ConformalWtEq_mul_poly hX hv m hm
    omega
  · let r := Int.toNat (k - 1)
    have hkr : k = (r : ℤ) + 1 := by omega
    rw [hkr]
    intro m hm
    rw [MultiHeisenbergVOA.aMode_pos_val] at hm
    have hm' := MvPolynomial.support_smul hm
    have hne : (MvPolynomial.pderiv (i, r) v.val).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm'
    rw [MvPolynomial.coeff_pderiv] at hne
    have hmem : m + Finsupp.single (i, r) 1 ∈ v.val.support := by
      rw [MvPolynomial.mem_support_iff]
      intro h0
      rw [h0, zero_mul] at hne
      exact hne rfl
    have hwt := hv _ hmem
    rw [MultiHeisenbergVOA.monoWeight_add, MultiHeisenbergVOA.monoWeight_single] at hwt
    omega

/-- **Exact Conformal Weight Shift of All VOA Products `prod n`** in `MultiHeisenbergVOA 𝕜 L κ`:
for homogeneous states of weights `w₁, w₂`, every monomial `m` in `(u_{(n)} v).val.support`
has integer weight `w₁ + w₂ - n - 1`. -/
theorem ConformalWtEq_prod_int {w₁ w₂ : ℕ} {u v : MultiHeisenbergVOA 𝕜 L κ}
    (hu : ConformalWtEq w₁ u) (hv : ConformalWtEq w₂ v) (n : ℤ) :
    ∀ m ∈ (VertexSuperAlgebra.prod (𝕜 := 𝕜) n u v).val.support,
      (MultiHeisenbergVOA.monoWeight m : ℤ) = (w₁ : ℤ) + (w₂ : ℤ) - n - 1 := by
  -- Prove by strong induction on `d₁ := max polyDeg of u`.
  suffices hall : ∀ d₁ : ℕ, ∀ (u : MultiHeisenbergVOA 𝕜 L κ) (w₁ : ℕ),
      PolyDegLe d₁ u.val → ConformalWtEq w₁ u →
      ∀ (w₂ : ℕ) (v : MultiHeisenbergVOA 𝕜 L κ), ConformalWtEq w₂ v →
      ∀ (n : ℤ), ∀ m ∈ (VertexSuperAlgebra.prod (𝕜 := 𝕜) n u v).val.support,
        (MultiHeisenbergVOA.monoWeight m : ℤ) = (w₁ : ℤ) + (w₂ : ℤ) - n - 1 by
    let D := u.val.support.sup monoDeg
    exact hall D u w₁ (fun μ hμ => Finset.le_sup (f := monoDeg) hμ) hu w₂ v hv n
  intro d₁
  induction d₁ using Nat.strong_induction_on with
  | ind d₁ ih =>
    have hmon : ∀ (μ : (Fin L × ℕ) →₀ ℕ) (c : 𝕜) (w₁ : ℕ),
        monoDeg μ ≤ d₁ → MultiHeisenbergVOA.monoWeight μ = w₁ →
        ∀ (w₂ : ℕ) (v : MultiHeisenbergVOA 𝕜 L κ), ConformalWtEq w₂ v →
        ∀ (n : ℤ), ∀ m ∈ (VertexSuperAlgebra.prod (𝕜 := 𝕜) n
            (⟨MvPolynomial.monomial μ c⟩ : MultiHeisenbergVOA 𝕜 L κ) v).val.support,
          (MultiHeisenbergVOA.monoWeight m : ℤ) = (w₁ : ℤ) + (w₂ : ℤ) - n - 1 := by
      intro μ c w₁ hμdeg hμwt w₂ v hv n
      by_cases hμ0 : μ = 0
      · subst hμ0
        have hw0 : w₁ = 0 := hμwt.symm.trans MultiHeisenbergVOA.monoWeight_zero
        subst hw0
        have hC : (⟨MvPolynomial.monomial 0 c⟩ : MultiHeisenbergVOA 𝕜 L κ) =
            c • VertexSuperAlgebra.vac (𝕜 := 𝕜) := by
          apply MultiHeisenbergVOA.ext
          rw [MultiHeisenbergVOA.smul_val, MultiHeisenbergVOA.vac_eq, MultiHeisenbergVOA.vac_val,
            MvPolynomial.monomial_zero', Algebra.smul_def, mul_one]; rfl
        rw [hC, map_smul, LinearMap.smul_apply]
        by_cases hn1 : n = -1
        · subst hn1
          rw [VertexSuperAlgebra.vac_neg_one, MultiHeisenbergVOA.smul_val]
          intro m hm
          have hwt := hv m (MvPolynomial.support_smul hm)
          omega
        · rw [VertexSuperAlgebra.vac_prod_ne n v hn1, smul_zero, MultiHeisenbergVOA.zero_val]
          intro m hm; simp at hm
      · have hne : μ.support.Nonempty := Finsupp.support_nonempty_iff.mpr hμ0
        obtain ⟨ir, hir⟩ := hne
        rcases ir with ⟨i, r⟩
        have hpos : 1 ≤ μ (i, r) := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hir))
        let ν : (Fin L × ℕ) →₀ ℕ := μ - Finsupp.single (i, r) 1
        have hμ_eq : μ = Finsupp.single (i, r) 1 + ν := by
          ext p
          by_cases hp : p = (i, r)
          · subst hp; simp only [ν, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
          · simp only [ν, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hp, zero_add, tsub_zero]
        have hν_deg : monoDeg ν + 1 = monoDeg μ := by
          rw [hμ_eq, monoDeg_add, monoDeg_single]; omega
        have hν_wt : MultiHeisenbergVOA.monoWeight ν + (r + 1) = w₁ := by
          rw [← hμwt, hμ_eq, MultiHeisenbergVOA.monoWeight_add, MultiHeisenbergVOA.monoWeight_single]
          omega
        let f : MultiHeisenbergVOA 𝕜 L κ := ⟨MvPolynomial.monomial ν c⟩
        have hf_deg : PolyDegLe (monoDeg ν) f.val := fun m hm => by
          have hmeq : m = ν := by
            by_contra hne
            have h0 : (MvPolynomial.monomial ν c).coeff m = 0 := by
              rw [MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm hne)]
            exact MvPolynomial.mem_support_iff.mp hm h0
          subst hmeq; exact le_refl _
        have hf_wt : ConformalWtEq (MultiHeisenbergVOA.monoWeight ν) f := fun m hm => by
          have hmeq : m = ν := by
            by_contra hne
            have h0 : (MvPolynomial.monomial ν c).coeff m = 0 := by
              rw [MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm hne)]
            exact MvPolynomial.mem_support_iff.mp hm h0
          subst hmeq; rfl
        have hfac : (⟨MvPolynomial.monomial μ c⟩ : MultiHeisenbergVOA 𝕜 L κ) =
            VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1 - (r : ℤ)) (MultiHeisenbergVOA.J i) f := by
          apply MultiHeisenbergVOA.ext
          rw [MultiHeisenbergVOA.prod_J, MultiHeisenbergVOA.aMode_neg_val, hμ_eq,
            MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
        rw [hfac, VertexSuperAlgebra.borcherds_iterate (𝕜 := 𝕜) v (-1 - (r : ℤ)) n
            (VertexAlgebra.proj_even_eq _) (VertexAlgebra.proj_even_eq _)]
        have hsupp : ∃ M : ℕ, ∀ j : ℕ, M ≤ j →
            ((-1 : 𝕜) ^ j * genChoose ((-1 - (r : ℤ) : ℤ) : 𝕜) j) •
              (VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1 - (r : ℤ) - j) (MultiHeisenbergVOA.J i)
                  (VertexSuperAlgebra.prod (𝕜 := 𝕜) (n + j) f v) -
                (intSign 𝕜 (-1 - (r : ℤ)) * Parity.koszulSign 𝕜 Parity.even Parity.even) •
                  VertexSuperAlgebra.prod (𝕜 := 𝕜) (n + (-1 - (r : ℤ)) - j) f
                    (VertexSuperAlgebra.prod (𝕜 := 𝕜) j (MultiHeisenbergVOA.J i) v)) = 0 := by
          obtain ⟨N₁, hN₁⟩ := VertexSuperAlgebra.truncation (𝕜 := 𝕜) f v
          obtain ⟨N₂, hN₂⟩ := MultiHeisenbergVOA.aMode_trunc (κ := κ) i v
          refine ⟨max (Int.toNat (max ((N₁ : ℤ) - n) 0)) N₂, fun j hj => ?_⟩
          rw [MultiHeisenbergVOA.prod_J, MultiHeisenbergVOA.prod_J,
            hN₁ (n + j) (by omega), map_zero, hN₂ j (by omega), map_zero,
            smul_zero, sub_self, smul_zero]
        obtain ⟨M, hM⟩ := hsupp
        rw [finiteSum_eq_sum_range hM]
        have hval_sum : (∑ j ∈ Finset.range M,
            ((-1 : 𝕜) ^ j * genChoose ((-1 - (r : ℤ) : ℤ) : 𝕜) j) •
              (VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1 - (r : ℤ) - j) (MultiHeisenbergVOA.J i)
                  (VertexSuperAlgebra.prod (𝕜 := 𝕜) (n + j) f v) -
                (intSign 𝕜 (-1 - (r : ℤ)) * Parity.koszulSign 𝕜 Parity.even Parity.even) •
                  VertexSuperAlgebra.prod (𝕜 := 𝕜) (n + (-1 - (r : ℤ)) - j) f
                    (VertexSuperAlgebra.prod (𝕜 := 𝕜) j (MultiHeisenbergVOA.J i) v))).val =
            ∑ j ∈ Finset.range M,
              (((-1 : 𝕜) ^ j * genChoose ((-1 - (r : ℤ) : ℤ) : 𝕜) j) •
                (VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1 - (r : ℤ) - j) (MultiHeisenbergVOA.J i)
                    (VertexSuperAlgebra.prod (𝕜 := 𝕜) (n + j) f v) -
                  (intSign 𝕜 (-1 - (r : ℤ)) * Parity.koszulSign 𝕜 Parity.even Parity.even) •
                    VertexSuperAlgebra.prod (𝕜 := 𝕜) (n + (-1 - (r : ℤ)) - j) f
                      (VertexSuperAlgebra.prod (𝕜 := 𝕜) j (MultiHeisenbergVOA.J i) v))).val :=
          map_sum (MultiHeisenbergVOA.toPolyEquiv (L := L) (κ := κ)) _ _
        rw [hval_sum]
        intro m hm
        rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨j, _, hmj⟩
        rw [MultiHeisenbergVOA.smul_val, MultiHeisenbergVOA.sub_val,
          MultiHeisenbergVOA.smul_val, MultiHeisenbergVOA.prod_J, MultiHeisenbergVOA.prod_J] at hmj
        have hm' := MvPolynomial.support_smul hmj
        rw [sub_eq_add_neg] at hm'
        rcases Finset.mem_union.mp (MvPolynomial.support_add hm') with h1 | h2
        · -- Term 1: `aMode i (-1 - r - j) (prod (n + j) f v)`
          have hwt_fv : ∀ x ∈ (VertexSuperAlgebra.prod (𝕜 := 𝕜) (n + j) f v).val.support,
              (MultiHeisenbergVOA.monoWeight x : ℤ) =
                (MultiHeisenbergVOA.monoWeight ν : ℤ) + (w₂ : ℤ) - (n + j) - 1 :=
            ih (monoDeg ν) (by omega) f (MultiHeisenbergVOA.monoWeight ν) hf_deg hf_wt w₂ v hv (n + j)
          by_cases hneg : (MultiHeisenbergVOA.monoWeight ν : ℤ) + (w₂ : ℤ) - (n + j) - 1 < 0
          · have hfv0 : VertexSuperAlgebra.prod (𝕜 := 𝕜) (n + j) f v = 0 := by
              apply MultiHeisenbergVOA.ext
              rw [MultiHeisenbergVOA.zero_val, ← MvPolynomial.support_eq_empty,
                Finset.eq_empty_iff_forall_notMem]
              intro x hx; have := hwt_fv x hx; omega
            rw [hfv0, map_zero, MultiHeisenbergVOA.zero_val] at h1
            simp at h1
          · let wfv : ℕ := Int.toNat ((MultiHeisenbergVOA.monoWeight ν : ℤ) + (w₂ : ℤ) - (n + j) - 1)
            have hcfv : ConformalWtEq wfv (VertexSuperAlgebra.prod (𝕜 := 𝕜) (n + j) f v) := fun x hx => by
              have := hwt_fv x hx; omega
            have := ConformalWtEq_aMode_int i (-1 - (r : ℤ) - j) hcfv m h1
            omega
        · -- Term 2: `prod (n + (-1 - r) - j) f (aMode i j v)`
          have hneg2 : m ∈ ((intSign 𝕜 (-1 - (r : ℤ)) *
                Parity.koszulSign 𝕜 Parity.even Parity.even) •
                (VertexSuperAlgebra.prod (𝕜 := 𝕜) (n + (-1 - (r : ℤ)) - j) f
                  (MultiHeisenbergVOA.aMode (κ := κ) i (j : ℤ) v)).val).support := by
            have hne := MvPolynomial.mem_support_iff.mp h2
            rw [MvPolynomial.coeff_neg] at hne
            exact MvPolynomial.mem_support_iff.mpr fun h0 => hne (by rw [h0, neg_zero])
          have h2' := MvPolynomial.support_smul hneg2
          have hwt_av := ConformalWtEq_aMode_int i (j : ℤ) hv
          by_cases hjlt : w₂ < j
          · have hav0 : MultiHeisenbergVOA.aMode (κ := κ) i (j : ℤ) v = 0 := by
              apply MultiHeisenbergVOA.ext
              rw [MultiHeisenbergVOA.zero_val, ← MvPolynomial.support_eq_empty,
                Finset.eq_empty_iff_forall_notMem]
              intro x hx; have := hwt_av x hx; omega
            rw [hav0, map_zero, MultiHeisenbergVOA.zero_val] at h2'
            simp at h2'
          · have hcav : ConformalWtEq (w₂ - j) (MultiHeisenbergVOA.aMode (κ := κ) i (j : ℤ) v) := fun x hx => by
              have := hwt_av x hx; omega
            have := ih (monoDeg ν) (by omega) f (MultiHeisenbergVOA.monoWeight ν) hf_deg hf_wt
              (w₂ - j) (MultiHeisenbergVOA.aMode (κ := κ) i (j : ℤ) v) hcav
              (n + (-1 - (r : ℤ)) - j) m h2'
            omega
    intro u w₁ hu_deg hu_wt w₂ v hv n m hm
    have hu_sum : u = ∑ μ ∈ u.val.support,
        (⟨MvPolynomial.monomial μ (u.val.coeff μ)⟩ : MultiHeisenbergVOA 𝕜 L κ) := by
      apply MultiHeisenbergVOA.ext
      rw [show (∑ μ ∈ u.val.support,
            (⟨MvPolynomial.monomial μ (u.val.coeff μ)⟩ : MultiHeisenbergVOA 𝕜 L κ)).val =
          ∑ μ ∈ u.val.support, MvPolynomial.monomial μ (u.val.coeff μ) from
        map_sum (MultiHeisenbergVOA.toPolyEquiv (L := L) (κ := κ)) _ _]
      exact u.val.as_sum
    have hprod_sum : (VertexSuperAlgebra.prod (𝕜 := 𝕜) n u v).val =
        ∑ μ ∈ u.val.support,
          (VertexSuperAlgebra.prod (𝕜 := 𝕜) n ⟨MvPolynomial.monomial μ (u.val.coeff μ)⟩ v).val := by
      conv_lhs => rw [hu_sum]
      rw [map_sum, LinearMap.sum_apply]
      exact map_sum (MultiHeisenbergVOA.toPolyEquiv (L := L) (κ := κ)) _ _
    rw [hprod_sum] at hm
    rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨μ, hμ, hmμ⟩
    exact hmon μ (u.val.coeff μ) w₁ (hu_deg μ hμ) (hu_wt μ hμ) w₂ v hv n m hmμ

theorem prod_eq_zero_of_conformalWt_lt {w₁ w₂ : ℕ} {u v : MultiHeisenbergVOA 𝕜 L κ}
    (hu : ConformalWtEq w₁ u) (hv : ConformalWtEq w₂ v) {n : ℤ}
    (hn : (w₁ : ℤ) + (w₂ : ℤ) < n + 1) :
    VertexSuperAlgebra.prod (𝕜 := 𝕜) n u v = 0 := by
  apply MultiHeisenbergVOA.ext
  rw [MultiHeisenbergVOA.zero_val, ← MvPolynomial.support_eq_empty,
    Finset.eq_empty_iff_forall_notMem]
  intro m hm
  have := ConformalWtEq_prod_int hu hv n m hm
  omega

theorem ConformalWtEq_prod {w₁ w₂ : ℕ} {u v : MultiHeisenbergVOA 𝕜 L κ}
    (hu : ConformalWtEq w₁ u) (hv : ConformalWtEq w₂ v) {n : ℤ}
    (hn : n + 1 ≤ (w₁ : ℤ) + (w₂ : ℤ)) :
    ConformalWtEq (Int.toNat ((w₁ : ℤ) + (w₂ : ℤ) - n - 1))
      (VertexSuperAlgebra.prod (𝕜 := 𝕜) n u v) := by
  intro m hm
  have := ConformalWtEq_prod_int hu hv n m hm
  omega

theorem ConformalWtEq_prod_neg_one {w₁ w₂ : ℕ} {u v : MultiHeisenbergVOA 𝕜 L κ}
    (hu : ConformalWtEq w₁ u) (hv : ConformalWtEq w₂ v) :
    ConformalWtEq (w₁ + w₂) (VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1) u v) := by
  have h := ConformalWtEq_prod hu hv (n := -1) (by omega)
  have hnat : Int.toNat ((w₁ : ℤ) + (w₂ : ℤ) - (-1) - 1) = w₁ + w₂ := by omega
  rwa [hnat] at h

/-- Every quantum Miura generator `miuraU α L s` has exact conformal weight `s`. -/
theorem ConformalWtEq_miuraU (α : 𝕜) (L s : ℕ) :
    ConformalWtEq s (MultiHeisenbergVOA.miuraU α L s) := by
  induction L generalizing s with
  | zero =>
    cases s with
    | zero => exact ConformalWtEq_vac
    | succ s => exact ConformalWtEq_zero (s + 1)
  | succ L ih =>
    cases s with
    | zero => exact ConformalWtEq_vac
    | succ s =>
      rw [MultiHeisenbergVOA.miuraU_succ_succ]
      refine ConformalWtEq_sub (ConformalWtEq_add ?_ ?_) ?_
      · exact ConformalWtEq_rename Fin.succ (ih (s + 1))
      · have h1 := ConformalWtEq_prod_neg_one (ConformalWtEq_J (0 : Fin (L + 1)))
          (ConformalWtEq_rename Fin.succ (ih s))
        rwa [Nat.add_comm 1 s] at h1
      · exact ConformalWtEq_smul α (ConformalWtEq_T (ConformalWtEq_rename Fin.succ (ih s)))

/-- Every quantum Miura PBW monomial `evalMiuraPBW α L m` has exact conformal weight `wMonWeight m`. -/
theorem ConformalWtEq_evalMiuraPBW (α : 𝕜) (L : ℕ) (m : WMonomial) :
    ConformalWtEq (wMonWeight m) (evalMiuraPBW α L m) := by
  have hfold : ∀ l : List (ℕ × ℕ),
      ConformalWtEq ((l.map fun p => p.1 + p.2 + 1).sum)
        (l.foldr (fun p acc =>
          VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1)
            (((MultiHeisenbergVOA.T (L := L) (κ := α + 1))^[p.2])
              (MultiHeisenbergVOA.miuraU α L (p.1 + 1))) acc)
          MultiHeisenbergVOA.vac) := by
    intro l
    induction l with
    | nil => exact ConformalWtEq_vac
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      have hhd : ConformalWtEq (hd.1 + hd.2 + 1)
          (((MultiHeisenbergVOA.T (L := L) (κ := α + 1))^[hd.2])
            (MultiHeisenbergVOA.miuraU α L (hd.1 + 1))) := by
        have h := ConformalWtEq_iter_T hd.2 (ConformalWtEq_miuraU α L (hd.1 + 1))
        rwa [show hd.1 + 1 + hd.2 = hd.1 + hd.2 + 1 by omega] at h
      exact ConformalWtEq_prod_neg_one hhd ih
  have hwt : ((wMonList m).map fun p => p.1 + p.2 + 1).sum = wMonWeight m :=
    sum_map_wMonList m (fun p => p.1 + p.2 + 1)
  rw [← hwt]
  exact hfold (wMonList m)

omit [Algebra ℚ 𝕜] in
/-- **Shapovalov Orthogonality of Distinct Conformal Weights:**
if `u` has weight `w₁` and `v` has weight `w₂ ≠ w₁`, then `shapovalov u v = 0`. -/
theorem shapovalov_eq_zero_of_conformalWt_ne {w₁ w₂ : ℕ} {u v : MultiHeisenbergVOA 𝕜 L κ}
    (hu : ConformalWtEq w₁ u) (hv : ConformalWtEq w₂ v) (hne : w₁ ≠ w₂) :
    MultiHeisenbergVOA.shapovalov u v = 0 := by
  change u.val.support.sum _ = 0
  refine Finset.sum_eq_zero fun m hm => ?_
  have hvm0 : v.val.coeff m = 0 := by
    by_contra hne0
    have h2 := hv m (MvPolynomial.mem_support_iff.mpr hne0)
    exact hne ((hu m hm).symm.trans h2)
  rw [hvm0, mul_zero, zero_mul]

end ConformalWeight

end W1Infinity.Fock
