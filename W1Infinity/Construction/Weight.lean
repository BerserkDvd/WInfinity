module

public import W1Infinity.Construction.Symbols
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conformal weights of the free bosons and Miura monomials

The states of `L` free bosons `J₀, …, J_{L-1}` of level `κ` are polynomials in the variables `x_{i,r}`, which stand for
the creation modes `Jᵢ₍₋₁₋ᵣ₎`. The variable `x_{i,r}` has the conformal weight `r + 1`. A state is *homogeneous* of
weight `w` (`ConformalWtEq w v`) if all monomials that occur in it have the weight `w`. The zero state has every weight.

* `ConformalWtEq_prod_int`: if `u` and `v` are homogeneous of the weights `w₁` and `w₂`, all monomials in `u₍ₙ₎v` have
  the weight `w₁ + w₂ - n - 1`, for every integer `n`.
* `prod_eq_zero_of_conformalWt_lt`: so `u₍ₙ₎v = 0` if `w₁ + w₂ < n + 1`.
* `ConformalWtEq_iter_T`: if `v` has the weight `w`, then `Tʳ v` has the weight `w + r`.
* `ConformalWtEq_miuraU`: the Miura field `U_s` of `L` bosons of level `α + 1` (`W1Infinity.Construction.Miura`) has the
  weight `s`.
* `ConformalWtEq_evalMiuraPBW`: the Miura monomial of `m` has the weight of `m`, the sum of `s + r + 1` over the letters
  `(s, r)` of `m` (`W1Infinity.Construction.Monomials`).
* `shapovalov_eq_zero_of_conformalWt_ne`: homogeneous states of different weights are orthogonal for the bilinear form
  `shapovalov` of `VertexAlgebraTools.FreeBosons.Definition`.

The statements hold over every commutative `ℚ`-algebra and for every level, also for level zero. The weight is read off
from the monomials, so that no conformal vector is needed.

The proof of the first statement is an induction on the polynomial degree of `u`. A monomial is a creation mode of a
current applied to a shorter monomial. The associativity formula, a case of the Borcherds identity, expresses the modes
of such a state by those of the shorter monomial and by the modes of the current, where `Jᵢ₍ₖ₎` lowers the weight by `k`
(`ConformalWtEq_aMode_int`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Fock

open VertexAlgebraTools

open scoped TensorProduct

section ConformalWeight

variable {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] {L : ℕ} {κ : 𝕜}

/-- The condition that the state `v` of `L` free bosons is homogeneous of conformal weight `w`: every monomial that
occurs in `v` has the weight `w`, where the variable `x_{i,r}`, the creation mode `Jᵢ₍₋₁₋ᵣ₎`, has the weight
`r + 1`. The zero state satisfies it for every `w`. -/
def ConformalWtEq (w : ℕ) (v : FreeBosons 𝕜 L κ) : Prop :=
  ∀ m ∈ v.val.support, FreeBosons.monoWeight m = w

omit [Algebra ℚ 𝕜] in
theorem ConformalWtEq_zero (w : ℕ) : ConformalWtEq w (0 : FreeBosons 𝕜 L κ) := by
  intro m hm; simp at hm

omit [Algebra ℚ 𝕜] in
/-- The vacuum has the conformal weight `0`. -/
theorem ConformalWtEq_vac : ConformalWtEq 0 (FreeBosons.vac (𝕜 := 𝕜) (L := L) (κ := κ)) := by
  intro m hm
  rw [FreeBosons.vac_val] at hm
  have hm0 : m = 0 := by
    by_contra hne
    have h0 : (1 : MvPolynomial (Fin L × ℕ) 𝕜).coeff m = 0 := by
      rw [MvPolynomial.coeff_one, ite_eq_right (Ne.symm hne)]
    exact MvPolynomial.mem_support_iff.mp hm h0
  subst hm0; exact FreeBosons.monoWeight_zero

omit [Algebra ℚ 𝕜] in
theorem ConformalWtEq_add {w : ℕ} {u v : FreeBosons 𝕜 L κ}
    (hu : ConformalWtEq w u) (hv : ConformalWtEq w v) : ConformalWtEq w (u + v) := by
  intro m hm
  rw [FreeBosons.add_val] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hu m h
  · exact hv m h

omit [Algebra ℚ 𝕜] in
theorem ConformalWtEq_neg {w : ℕ} {u : FreeBosons 𝕜 L κ}
    (hu : ConformalWtEq w u) : ConformalWtEq w (-u) := by
  intro m hm
  rw [FreeBosons.neg_val] at hm
  have hne := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_neg] at hne
  exact hu m (MvPolynomial.mem_support_iff.mpr fun h0 => hne (by rw [h0, neg_zero]))

omit [Algebra ℚ 𝕜] in
theorem ConformalWtEq_sub {w : ℕ} {u v : FreeBosons 𝕜 L κ}
    (hu : ConformalWtEq w u) (hv : ConformalWtEq w v) : ConformalWtEq w (u - v) := by
  rw [sub_eq_add_neg]; exact ConformalWtEq_add hu (ConformalWtEq_neg hv)

omit [Algebra ℚ 𝕜] in
theorem ConformalWtEq_smul {w : ℕ} (c : 𝕜) {u : FreeBosons 𝕜 L κ}
    (hu : ConformalWtEq w u) : ConformalWtEq w (c • u) := by
  intro m hm
  rw [FreeBosons.smul_val] at hm
  exact hu m (MvPolynomial.support_smul hm)

omit [Algebra ℚ 𝕜] in
theorem ConformalWtEq_sum {ι : Type*} {w : ℕ} (s : Finset ι) (f : ι → FreeBosons 𝕜 L κ)
    (hf : ∀ i ∈ s, ConformalWtEq w (f i)) : ConformalWtEq w (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ConformalWtEq_zero w
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact ConformalWtEq_add (hf a (Finset.mem_insert_self a t))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

omit [Algebra ℚ 𝕜] in
/-- The currents `Jᵢ` have the conformal weight `1`. -/
theorem ConformalWtEq_J (i : Fin L) : ConformalWtEq 1 (FreeBosons.J (𝕜 := 𝕜) (κ := κ) i) := by
  intro m hm
  rw [FreeBosons.J_val] at hm
  have hmeq : m = Finsupp.single (i, 0) 1 := by
    by_contra hne
    have h0 : (MvPolynomial.X (R := 𝕜) (i, 0)).coeff m = 0 := by
      rw [MvPolynomial.coeff_X, ite_eq_right (Ne.symm hne)]
    exact MvPolynomial.mem_support_iff.mp hm h0
  subst hmeq
  rw [FreeBosons.monoWeight_single]

omit [Algebra ℚ 𝕜] in
/-- The conformal weights of the monomials add up in the product of two polynomials: if all monomials of `p` have the
weight `w₁` and all monomials of `q` the weight `w₂`, then all monomials of `p q` have the weight `w₁ + w₂`. -/
theorem ConformalWtEq_mul_poly {w₁ w₂ : ℕ} {p q : MvPolynomial (Fin L × ℕ) 𝕜}
    (hp : ∀ m ∈ p.support, FreeBosons.monoWeight m = w₁)
    (hq : ∀ m ∈ q.support, FreeBosons.monoWeight m = w₂) :
    ∀ m ∈ (p * q).support, FreeBosons.monoWeight m = w₁ + w₂ := by
  intro m hm
  rcases Finset.mem_add.mp (MvPolynomial.support_mul p q hm) with ⟨a, ha, b, hb, rfl⟩
  rw [FreeBosons.monoWeight_add, hp a ha, hq b hb]

omit [Algebra ℚ 𝕜] in
/-- The renaming of the bosons by a map `f` of their indices (`renameBosons f`) preserves the conformal weight. -/
theorem ConformalWtEq_rename {L₁ L₂ w : ℕ} (f : Fin L₁ → Fin L₂)
    {v : FreeBosons 𝕜 L₁ κ} (hv : ConformalWtEq w v) :
    ConformalWtEq w (FreeBosons.renameBosons f v) := by
  intro m hm
  rw [FreeBosons.renameBosons_val] at hm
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
  unfold FreeBosons.monoWeight
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
  exact hv μ hμ

omit [Algebra ℚ 𝕜] in
/-- The translation operator raises the conformal weight by one: if `v` is homogeneous of weight `w`, then `T v` is
homogeneous of weight `w + 1`. -/
theorem ConformalWtEq_T {w : ℕ} {v : FreeBosons 𝕜 L κ}
    (hv : ConformalWtEq w v) : ConformalWtEq (w + 1) (FreeBosons.T v) := by
  have hmon : ∀ (μ : (Fin L × ℕ) →₀ ℕ) (c : 𝕜),
      ∀ m ∈ (FreeBosons.T_poly (𝕜 := 𝕜) L (MvPolynomial.monomial μ c)).support,
        FreeBosons.monoWeight m = FreeBosons.monoWeight μ + 1 := by
    intro μ c
    revert c
    induction μ using Finsupp.induction with
    | zero =>
      intro c m hm
      rw [MvPolynomial.monomial_zero', FreeBosons.T_poly_C] at hm
      simp at hm
    | single_add a k ν ha hk ih =>
      intro c
      have hsplit : MvPolynomial.monomial (Finsupp.single a k + ν) c =
          (MvPolynomial.X a) ^ k * MvPolynomial.monomial ν c := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
      rw [hsplit, FreeBosons.T_poly_mul]
      have hpow_wt : ∀ n : ℕ, ∀ m ∈ ((MvPolynomial.X a : MvPolynomial (Fin L × ℕ) 𝕜) ^ n).support,
          FreeBosons.monoWeight m = n * (a.2 + 1) := by
        intro n m hm
        rw [MvPolynomial.X_pow_eq_monomial] at hm
        have hmeq : m = Finsupp.single a n := by
          by_contra hne
          have h0 : (MvPolynomial.monomial (Finsupp.single a n) (1 : 𝕜)).coeff m = 0 := by
            rw [MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm hne)]
          exact MvPolynomial.mem_support_iff.mp hm h0
        subst hmeq
        exact FreeBosons.monoWeight_single a.1 a.2 n
      have hTpow : ∀ n : ℕ, ∀ m ∈ (FreeBosons.T_poly (𝕜 := 𝕜) L
          ((MvPolynomial.X a : MvPolynomial (Fin L × ℕ) 𝕜) ^ n)).support,
          FreeBosons.monoWeight m = n * (a.2 + 1) + 1 := by
        intro n
        induction n with
        | zero => intro m hm; simp [FreeBosons.T_poly_one] at hm
        | succ n ihn =>
          intro m hm
          rw [pow_succ, FreeBosons.T_poly_mul] at hm
          rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
          · have hX : ∀ x ∈ (MvPolynomial.X a : MvPolynomial (Fin L × ℕ) 𝕜).support,
                FreeBosons.monoWeight x = a.2 + 1 := by
              intro x hx
              have hxe : x = Finsupp.single a 1 := by
                by_contra hne
                have h0 : (MvPolynomial.X (R := 𝕜) a).coeff x = 0 := by
                  rw [MvPolynomial.coeff_X, ite_eq_right (Ne.symm hne)]
                exact MvPolynomial.mem_support_iff.mp hx h0
              subst hxe; simpa using FreeBosons.monoWeight_single a.1 a.2 1
            have := ConformalWtEq_mul_poly ihn hX m h1
            linarith
          · rcases a with ⟨i, r⟩
            rw [FreeBosons.T_poly_X, mul_smul_comm] at h2
            have h2' := MvPolynomial.support_smul h2
            have hX1 : ∀ x ∈ (MvPolynomial.X (i, r + 1) : MvPolynomial (Fin L × ℕ) 𝕜).support,
                FreeBosons.monoWeight x = r + 2 := by
              intro x hx
              have hxe : x = Finsupp.single (i, r + 1) 1 := by
                by_contra hne
                have h0 : (MvPolynomial.X (R := 𝕜) (i, r + 1)).coeff x = 0 := by
                  rw [MvPolynomial.coeff_X, ite_eq_right (Ne.symm hne)]
                exact MvPolynomial.mem_support_iff.mp hx h0
              subst hxe; simpa using FreeBosons.monoWeight_single i (r + 1) 1
            have := ConformalWtEq_mul_poly (hpow_wt n) hX1 m h2'
            linarith
      have hmonν : ∀ x ∈ (MvPolynomial.monomial ν c).support,
          FreeBosons.monoWeight x = FreeBosons.monoWeight ν := by
        intro x hx
        have hxe : x = ν := by
          by_contra hne
          have h0 : (MvPolynomial.monomial ν c).coeff x = 0 := by
            rw [MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm hne)]
          exact MvPolynomial.mem_support_iff.mp hx h0
        subst hxe; rfl
      intro m hm
      rw [FreeBosons.monoWeight_add, FreeBosons.monoWeight_single]
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
      · have := ConformalWtEq_mul_poly (hTpow k) hmonν m h1; omega
      · have := ConformalWtEq_mul_poly (hpow_wt k) (ih c) m h2; omega
  intro m hm
  rw [FreeBosons.T_val] at hm
  conv_lhs at hm => rw [v.val.as_sum]
  rw [map_sum] at hm
  rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨μ, hμ, hmμ⟩
  rw [hmon μ (v.val.coeff μ) m hmμ, hv μ hμ]

omit [Algebra ℚ 𝕜] in
/-- If `v` is homogeneous of conformal weight `w`, then `Tʳ v` is homogeneous of weight `w + r`, for every `r ≥ 0`. -/
theorem ConformalWtEq_iter_T (r : ℕ) {w : ℕ} {v : FreeBosons 𝕜 L κ}
    (hv : ConformalWtEq w v) : ConformalWtEq (w + r) (((FreeBosons.T (κ := κ))^[r]) v) := by
  induction r with
  | zero => simpa using hv
  | succ r ih =>
    rw [Function.iterate_succ_apply', ← add_assoc]
    exact ConformalWtEq_T ih

omit [Algebra ℚ 𝕜] in
/-- The mode `Jᵢ₍ₖ₎` lowers the conformal weight by `k`, for every integer `k`: if `v` is homogeneous of weight `w`,
then every monomial in `Jᵢ₍ₖ₎v` has the weight `w - k`. In particular `Jᵢ₍ₖ₎v = 0` if `k > w`. -/
theorem ConformalWtEq_aMode_int (i : Fin L) (k : ℤ) {w : ℕ} {v : FreeBosons 𝕜 L κ}
    (hv : ConformalWtEq w v) :
    ∀ m ∈ (FreeBosons.aMode (κ := κ) i k v).val.support,
      (FreeBosons.monoWeight m : ℤ) = (w : ℤ) - k := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  by_cases hkn : k < 0
  · let r := Int.toNat (-1 - k)
    have hkr : k = -1 - (r : ℤ) := by omega
    rw [hkr]
    intro m hm
    rw [FreeBosons.aMode_neg_val] at hm
    have hX : ∀ x ∈ (MvPolynomial.X (R := 𝕜) (i, r)).support,
        FreeBosons.monoWeight x = r + 1 := by
      intro x hx
      have hxe : x = Finsupp.single (i, r) 1 := by
        by_contra hne
        have h0 : (MvPolynomial.X (R := 𝕜) (i, r)).coeff x = 0 := by
          rw [MvPolynomial.coeff_X, ite_eq_right (Ne.symm hne)]
        exact MvPolynomial.mem_support_iff.mp hx h0
      subst hxe; simpa using FreeBosons.monoWeight_single i r 1
    have hwt := ConformalWtEq_mul_poly hX hv m hm
    omega
  · let r := Int.toNat (k - 1)
    have hkr : k = (r : ℤ) + 1 := by omega
    rw [hkr]
    intro m hm
    rw [FreeBosons.aMode_pos_val] at hm
    have hm' := MvPolynomial.support_smul hm
    have hne : (MvPolynomial.pderiv (i, r) v.val).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm'
    rw [MvPolynomial.coeff_pderiv] at hne
    have hmem : m + Finsupp.single (i, r) 1 ∈ v.val.support := by
      rw [MvPolynomial.mem_support_iff]
      intro h0
      rw [h0, zero_mul] at hne
      exact hne rfl
    have hwt := hv _ hmem
    rw [FreeBosons.monoWeight_add, FreeBosons.monoWeight_single] at hwt
    omega

/-- **The conformal weight of products.** If `u` and `v` are homogeneous of weights `w₁` and `w₂`, then every monomial
in `u₍ₙ₎v` has the weight `w₁ + w₂ - n - 1`, for every integer `n`. This holds for `L` free bosons of an arbitrary
level over a commutative `ℚ`-algebra. -/
theorem ConformalWtEq_prod_int {w₁ w₂ : ℕ} {u v : FreeBosons 𝕜 L κ}
    (hu : ConformalWtEq w₁ u) (hv : ConformalWtEq w₂ v) (n : ℤ) :
    ∀ m ∈ (VertexSuperAlgebra.prod (𝕜 := 𝕜) n u v).val.support,
      (FreeBosons.monoWeight m : ℤ) = (w₁ : ℤ) + (w₂ : ℤ) - n - 1 := by
  -- The proof is a strong induction on a bound `d₁` for the polynomial degree of `u`.
  suffices hall : ∀ d₁ : ℕ, ∀ (u : FreeBosons 𝕜 L κ) (w₁ : ℕ),
      PolyDegLe d₁ u.val → ConformalWtEq w₁ u →
      ∀ (w₂ : ℕ) (v : FreeBosons 𝕜 L κ), ConformalWtEq w₂ v →
      ∀ (n : ℤ), ∀ m ∈ (VertexSuperAlgebra.prod (𝕜 := 𝕜) n u v).val.support,
        (FreeBosons.monoWeight m : ℤ) = (w₁ : ℤ) + (w₂ : ℤ) - n - 1 by
    let D := u.val.support.sup monoDeg
    exact hall D u w₁ (fun μ hμ => Finset.le_sup (f := monoDeg) hμ) hu w₂ v hv n
  intro d₁
  induction d₁ using Nat.strong_induction_on with
  | ind d₁ ih =>
    have hmon : ∀ (μ : (Fin L × ℕ) →₀ ℕ) (c : 𝕜) (w₁ : ℕ),
        monoDeg μ ≤ d₁ → FreeBosons.monoWeight μ = w₁ →
        ∀ (w₂ : ℕ) (v : FreeBosons 𝕜 L κ), ConformalWtEq w₂ v →
        ∀ (n : ℤ), ∀ m ∈ (VertexSuperAlgebra.prod (𝕜 := 𝕜) n
            (⟨MvPolynomial.monomial μ c⟩ : FreeBosons 𝕜 L κ) v).val.support,
          (FreeBosons.monoWeight m : ℤ) = (w₁ : ℤ) + (w₂ : ℤ) - n - 1 := by
      intro μ c w₁ hμdeg hμwt w₂ v hv n
      by_cases hμ0 : μ = 0
      · subst hμ0
        have hw0 : w₁ = 0 := hμwt.symm.trans FreeBosons.monoWeight_zero
        subst hw0
        have hC : (⟨MvPolynomial.monomial 0 c⟩ : FreeBosons 𝕜 L κ) =
            c • VertexSuperAlgebra.vac (𝕜 := 𝕜) := by
          apply FreeBosons.ext
          rw [FreeBosons.smul_val, FreeBosons.vac_eq, FreeBosons.vac_val,
            MvPolynomial.monomial_zero', Algebra.smul_def, mul_one]; rfl
        rw [hC, map_smul, LinearMap.smul_apply]
        by_cases hn1 : n = -1
        · subst hn1
          rw [VertexSuperAlgebra.vac_neg_one, FreeBosons.smul_val]
          intro m hm
          have hwt := hv m (MvPolynomial.support_smul hm)
          omega
        · rw [VertexSuperAlgebra.vac_prod_ne n v hn1, smul_zero, FreeBosons.zero_val]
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
        have hν_wt : FreeBosons.monoWeight ν + (r + 1) = w₁ := by
          rw [← hμwt, hμ_eq, FreeBosons.monoWeight_add, FreeBosons.monoWeight_single]
          omega
        let f : FreeBosons 𝕜 L κ := ⟨MvPolynomial.monomial ν c⟩
        have hf_deg : PolyDegLe (monoDeg ν) f.val := fun m hm => by
          have hmeq : m = ν := by
            by_contra hne
            have h0 : (MvPolynomial.monomial ν c).coeff m = 0 := by
              rw [MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm hne)]
            exact MvPolynomial.mem_support_iff.mp hm h0
          subst hmeq; exact le_refl _
        have hf_wt : ConformalWtEq (FreeBosons.monoWeight ν) f := fun m hm => by
          have hmeq : m = ν := by
            by_contra hne
            have h0 : (MvPolynomial.monomial ν c).coeff m = 0 := by
              rw [MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm hne)]
            exact MvPolynomial.mem_support_iff.mp hm h0
          subst hmeq; rfl
        have hfac : (⟨MvPolynomial.monomial μ c⟩ : FreeBosons 𝕜 L κ) =
            VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1 - (r : ℤ)) (FreeBosons.J i) f := by
          apply FreeBosons.ext
          rw [FreeBosons.prod_J, FreeBosons.aMode_neg_val, hμ_eq,
            MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
        rw [hfac, VertexSuperAlgebra.borcherds_iterate (𝕜 := 𝕜) v (-1 - (r : ℤ)) n
            (VertexAlgebra.proj_even_eq _) (VertexAlgebra.proj_even_eq _)]
        have hsupp : ∃ M : ℕ, ∀ j : ℕ, M ≤ j →
            ((-1 : 𝕜) ^ j * genChoose ((-1 - (r : ℤ) : ℤ) : 𝕜) j) •
              (VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1 - (r : ℤ) - j) (FreeBosons.J i)
                  (VertexSuperAlgebra.prod (𝕜 := 𝕜) (n + j) f v) -
                (intSign 𝕜 (-1 - (r : ℤ)) * Parity.koszulSign 𝕜 Parity.even Parity.even) •
                  VertexSuperAlgebra.prod (𝕜 := 𝕜) (n + (-1 - (r : ℤ)) - j) f
                    (VertexSuperAlgebra.prod (𝕜 := 𝕜) j (FreeBosons.J i) v)) = 0 := by
          obtain ⟨N₁, hN₁⟩ := VertexSuperAlgebra.truncation (𝕜 := 𝕜) f v
          obtain ⟨N₂, hN₂⟩ := FreeBosons.aMode_trunc (κ := κ) i v
          refine ⟨max (Int.toNat (max ((N₁ : ℤ) - n) 0)) N₂, fun j hj => ?_⟩
          rw [FreeBosons.prod_J, FreeBosons.prod_J,
            hN₁ (n + j) (by omega), map_zero, hN₂ j (by omega), map_zero,
            smul_zero, sub_self, smul_zero]
        obtain ⟨M, hM⟩ := hsupp
        rw [finiteSum_eq_sum_range hM]
        have hval_sum : (∑ j ∈ Finset.range M,
            ((-1 : 𝕜) ^ j * genChoose ((-1 - (r : ℤ) : ℤ) : 𝕜) j) •
              (VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1 - (r : ℤ) - j) (FreeBosons.J i)
                  (VertexSuperAlgebra.prod (𝕜 := 𝕜) (n + j) f v) -
                (intSign 𝕜 (-1 - (r : ℤ)) * Parity.koszulSign 𝕜 Parity.even Parity.even) •
                  VertexSuperAlgebra.prod (𝕜 := 𝕜) (n + (-1 - (r : ℤ)) - j) f
                    (VertexSuperAlgebra.prod (𝕜 := 𝕜) j (FreeBosons.J i) v))).val =
            ∑ j ∈ Finset.range M,
              (((-1 : 𝕜) ^ j * genChoose ((-1 - (r : ℤ) : ℤ) : 𝕜) j) •
                (VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1 - (r : ℤ) - j) (FreeBosons.J i)
                    (VertexSuperAlgebra.prod (𝕜 := 𝕜) (n + j) f v) -
                  (intSign 𝕜 (-1 - (r : ℤ)) * Parity.koszulSign 𝕜 Parity.even Parity.even) •
                    VertexSuperAlgebra.prod (𝕜 := 𝕜) (n + (-1 - (r : ℤ)) - j) f
                      (VertexSuperAlgebra.prod (𝕜 := 𝕜) j (FreeBosons.J i) v))).val :=
          map_sum (FreeBosons.toPolyEquiv (L := L) (κ := κ)) _ _
        rw [hval_sum]
        intro m hm
        rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨j, _, hmj⟩
        rw [FreeBosons.smul_val, FreeBosons.sub_val,
          FreeBosons.smul_val, FreeBosons.prod_J, FreeBosons.prod_J] at hmj
        have hm' := MvPolynomial.support_smul hmj
        rw [sub_eq_add_neg] at hm'
        rcases Finset.mem_union.mp (MvPolynomial.support_add hm') with h1 | h2
        · -- The first term of the associativity formula: the mode `Jᵢ₍₋₁₋ᵣ₋ⱼ₎`, applied to `f₍ₙ₊ⱼ₎v`.
          have hwt_fv : ∀ x ∈ (VertexSuperAlgebra.prod (𝕜 := 𝕜) (n + j) f v).val.support,
              (FreeBosons.monoWeight x : ℤ) =
                (FreeBosons.monoWeight ν : ℤ) + (w₂ : ℤ) - (n + j) - 1 :=
            ih (monoDeg ν) (by omega) f (FreeBosons.monoWeight ν) hf_deg hf_wt w₂ v hv (n + j)
          by_cases hneg : (FreeBosons.monoWeight ν : ℤ) + (w₂ : ℤ) - (n + j) - 1 < 0
          · have hfv0 : VertexSuperAlgebra.prod (𝕜 := 𝕜) (n + j) f v = 0 := by
              apply FreeBosons.ext
              rw [FreeBosons.zero_val, ← MvPolynomial.support_eq_empty,
                Finset.eq_empty_iff_forall_notMem]
              intro x hx; have := hwt_fv x hx; omega
            rw [hfv0, map_zero, FreeBosons.zero_val] at h1
            simp at h1
          · let wfv : ℕ := Int.toNat ((FreeBosons.monoWeight ν : ℤ) + (w₂ : ℤ) - (n + j) - 1)
            have hcfv : ConformalWtEq wfv (VertexSuperAlgebra.prod (𝕜 := 𝕜) (n + j) f v) := fun x hx => by
              have := hwt_fv x hx; omega
            have := ConformalWtEq_aMode_int i (-1 - (r : ℤ) - j) hcfv m h1
            omega
        · -- The second term: the mode with index `n - 1 - r - j` of `f`, applied to `Jᵢ₍ⱼ₎v`.
          have hneg2 : m ∈ ((intSign 𝕜 (-1 - (r : ℤ)) *
                Parity.koszulSign 𝕜 Parity.even Parity.even) •
                (VertexSuperAlgebra.prod (𝕜 := 𝕜) (n + (-1 - (r : ℤ)) - j) f
                  (FreeBosons.aMode (κ := κ) i (j : ℤ) v)).val).support := by
            have hne := MvPolynomial.mem_support_iff.mp h2
            rw [MvPolynomial.coeff_neg] at hne
            exact MvPolynomial.mem_support_iff.mpr fun h0 => hne (by rw [h0, neg_zero])
          have h2' := MvPolynomial.support_smul hneg2
          have hwt_av := ConformalWtEq_aMode_int i (j : ℤ) hv
          by_cases hjlt : w₂ < j
          · have hav0 : FreeBosons.aMode (κ := κ) i (j : ℤ) v = 0 := by
              apply FreeBosons.ext
              rw [FreeBosons.zero_val, ← MvPolynomial.support_eq_empty,
                Finset.eq_empty_iff_forall_notMem]
              intro x hx; have := hwt_av x hx; omega
            rw [hav0, map_zero, FreeBosons.zero_val] at h2'
            simp at h2'
          · have hcav : ConformalWtEq (w₂ - j) (FreeBosons.aMode (κ := κ) i (j : ℤ) v) := fun x hx => by
              have := hwt_av x hx; omega
            have := ih (monoDeg ν) (by omega) f (FreeBosons.monoWeight ν) hf_deg hf_wt
              (w₂ - j) (FreeBosons.aMode (κ := κ) i (j : ℤ) v) hcav
              (n + (-1 - (r : ℤ)) - j) m h2'
            omega
    intro u w₁ hu_deg hu_wt w₂ v hv n m hm
    have hu_sum : u = ∑ μ ∈ u.val.support,
        (⟨MvPolynomial.monomial μ (u.val.coeff μ)⟩ : FreeBosons 𝕜 L κ) := by
      apply FreeBosons.ext
      rw [show (∑ μ ∈ u.val.support,
            (⟨MvPolynomial.monomial μ (u.val.coeff μ)⟩ : FreeBosons 𝕜 L κ)).val =
          ∑ μ ∈ u.val.support, MvPolynomial.monomial μ (u.val.coeff μ) from
        map_sum (FreeBosons.toPolyEquiv (L := L) (κ := κ)) _ _]
      exact u.val.as_sum
    have hprod_sum : (VertexSuperAlgebra.prod (𝕜 := 𝕜) n u v).val =
        ∑ μ ∈ u.val.support,
          (VertexSuperAlgebra.prod (𝕜 := 𝕜) n ⟨MvPolynomial.monomial μ (u.val.coeff μ)⟩ v).val := by
      conv_lhs => rw [hu_sum]
      rw [map_sum, LinearMap.sum_apply]
      exact map_sum (FreeBosons.toPolyEquiv (L := L) (κ := κ)) _ _
    rw [hprod_sum] at hm
    rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨μ, hμ, hmμ⟩
    exact hmon μ (u.val.coeff μ) w₁ (hu_deg μ hμ) (hu_wt μ hμ) w₂ v hv n m hmμ

/-- If `u` and `v` are homogeneous of conformal weights `w₁` and `w₂`, then `u₍ₙ₎v = 0` for all integers `n` with
`w₁ + w₂ < n + 1`. In this case the weight `w₁ + w₂ - n - 1` of the product would be negative. -/
theorem prod_eq_zero_of_conformalWt_lt {w₁ w₂ : ℕ} {u v : FreeBosons 𝕜 L κ}
    (hu : ConformalWtEq w₁ u) (hv : ConformalWtEq w₂ v) {n : ℤ}
    (hn : (w₁ : ℤ) + (w₂ : ℤ) < n + 1) :
    VertexSuperAlgebra.prod (𝕜 := 𝕜) n u v = 0 := by
  apply FreeBosons.ext
  rw [FreeBosons.zero_val, ← MvPolynomial.support_eq_empty,
    Finset.eq_empty_iff_forall_notMem]
  intro m hm
  have := ConformalWtEq_prod_int hu hv n m hm
  omega

/-- If `u` and `v` are homogeneous of conformal weights `w₁` and `w₂`, then `u₍ₙ₎v` is homogeneous of weight
`w₁ + w₂ - n - 1`, for every integer `n` with `n + 1 ≤ w₁ + w₂`. -/
theorem ConformalWtEq_prod {w₁ w₂ : ℕ} {u v : FreeBosons 𝕜 L κ}
    (hu : ConformalWtEq w₁ u) (hv : ConformalWtEq w₂ v) {n : ℤ}
    (hn : n + 1 ≤ (w₁ : ℤ) + (w₂ : ℤ)) :
    ConformalWtEq (Int.toNat ((w₁ : ℤ) + (w₂ : ℤ) - n - 1))
      (VertexSuperAlgebra.prod (𝕜 := 𝕜) n u v) := by
  intro m hm
  have := ConformalWtEq_prod_int hu hv n m hm
  omega

/-- If `u` and `v` are homogeneous of conformal weights `w₁` and `w₂`, then the normally ordered product `u₍₋₁₎v` is
homogeneous of weight `w₁ + w₂`. -/
theorem ConformalWtEq_prod_neg_one {w₁ w₂ : ℕ} {u v : FreeBosons 𝕜 L κ}
    (hu : ConformalWtEq w₁ u) (hv : ConformalWtEq w₂ v) :
    ConformalWtEq (w₁ + w₂) (VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1) u v) := by
  have h := ConformalWtEq_prod hu hv (n := -1) (by omega)
  have hnat : Int.toNat ((w₁ : ℤ) + (w₂ : ℤ) - (-1) - 1) = w₁ + w₂ := by omega
  rwa [hnat] at h

/-- The Miura field `U_s` of `L` bosons of level `α + 1` is homogeneous of conformal weight `s`, for all `L` and `s` and
for every element `α` of a commutative `ℚ`-algebra. -/
theorem ConformalWtEq_miuraU (α : 𝕜) (L s : ℕ) :
    ConformalWtEq s (FreeBosons.miuraU α L s) := by
  induction L generalizing s with
  | zero =>
    cases s with
    | zero => exact ConformalWtEq_vac
    | succ s => exact ConformalWtEq_zero (s + 1)
  | succ L ih =>
    cases s with
    | zero => exact ConformalWtEq_vac
    | succ s =>
      rw [FreeBosons.miuraU_succ_succ]
      refine ConformalWtEq_sub (ConformalWtEq_add ?_ ?_) ?_
      · exact ConformalWtEq_rename Fin.succ (ih (s + 1))
      · have h1 := ConformalWtEq_prod_neg_one (ConformalWtEq_J (0 : Fin (L + 1)))
          (ConformalWtEq_rename Fin.succ (ih s))
        rwa [Nat.add_comm 1 s] at h1
      · exact ConformalWtEq_smul α (ConformalWtEq_T (ConformalWtEq_rename Fin.succ (ih s)))

/-- The Miura monomial of `m` in `L` bosons of level `α + 1` is homogeneous of the conformal weight
`∑ m(s, r) (s + r + 1)` of `m` (`wMonWeight m`). -/
theorem ConformalWtEq_evalMiuraPBW (α : 𝕜) (L : ℕ) (m : WMonomial) :
    ConformalWtEq (wMonWeight m) (evalMiuraPBW α L m) := by
  have hfold : ∀ l : List (ℕ × ℕ),
      ConformalWtEq ((l.map fun p => p.1 + p.2 + 1).sum)
        (l.foldr (fun p acc =>
          VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1)
            (((FreeBosons.T (L := L) (κ := α + 1))^[p.2])
              (FreeBosons.miuraU α L (p.1 + 1))) acc)
          FreeBosons.vac) := by
    intro l
    induction l with
    | nil => exact ConformalWtEq_vac
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      have hhd : ConformalWtEq (hd.1 + hd.2 + 1)
          (((FreeBosons.T (L := L) (κ := α + 1))^[hd.2])
            (FreeBosons.miuraU α L (hd.1 + 1))) := by
        have h := ConformalWtEq_iter_T hd.2 (ConformalWtEq_miuraU α L (hd.1 + 1))
        rwa [show hd.1 + 1 + hd.2 = hd.1 + hd.2 + 1 by omega] at h
      exact ConformalWtEq_prod_neg_one hhd ih
  have hwt : ((wMonList m).map fun p => p.1 + p.2 + 1).sum = wMonWeight m :=
    sum_map_wMonList m (fun p => p.1 + p.2 + 1)
  rw [← hwt]
  exact hfold (wMonList m)

omit [Algebra ℚ 𝕜] in
/-- Homogeneous states of different conformal weights are orthogonal: if `u` has the weight `w₁` and `v` has the weight
`w₂ ≠ w₁`, then `(u, v) = 0` for the bilinear form `shapovalov`. -/
theorem shapovalov_eq_zero_of_conformalWt_ne {w₁ w₂ : ℕ} {u v : FreeBosons 𝕜 L κ}
    (hu : ConformalWtEq w₁ u) (hv : ConformalWtEq w₂ v) (hne : w₁ ≠ w₂) :
    FreeBosons.shapovalov u v = 0 := by
  change u.val.support.sum _ = 0
  refine Finset.sum_eq_zero fun m hm => ?_
  have hvm0 : v.val.coeff m = 0 := by
    by_contra hne0
    have h2 := hv m (MvPolynomial.mem_support_iff.mpr hne0)
    exact hne ((hu m hm).symm.trans h2)
  rw [hvm0, mul_zero, zero_mul]

end ConformalWeight

end W1Infinity.Fock
