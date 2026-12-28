module

public import W1Infinity.Weights
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

import Mathlib.Algebra.Order.Antidiag.Prod
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The character of `W_{1+∞}`

The space of conformal weight `d` is free with basis the monomials of weight `d` (`wtBasis`), over
every base ring and for all parameters. Their number `numMonomials d` has the generating function

`∑ numMonomials d q^d = ∏_{n ≥ 1} (1 - q^n)^{-n}`,

the MacMahon function. The identity is stated modulo `q^(N+1)` with the product over `n ≤ N`
(`macMahon_mul_prod`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

/-! ### Counting monomials -/

section Count

/-- The number of monomials of weight `d` in letters from a finite set `F`. -/
def countIn (F : Finset (ℕ × ℕ)) (d : ℕ) : ℕ :=
  Nat.card {m : WMonomial // wMonWeight m = d ∧ m.support ⊆ F}

/-- The number of monomials of weight `d`. -/
def numMonomials (d : ℕ) : ℕ := Nat.card {m : WMonomial // wMonWeight m = d}

instance finite_ofWeight (d : ℕ) : Finite {m : WMonomial // wMonWeight m = d} :=
  inferInstanceAs (Finite (WMonomialOfWeight d))

instance finite_countIn (F : Finset (ℕ × ℕ)) (d : ℕ) :
    Finite {m : WMonomial // wMonWeight m = d ∧ m.support ⊆ F} :=
  Finite.of_injective (β := {m : WMonomial // wMonWeight m = d}) (fun m => ⟨m.1, m.2.1⟩)
    fun _ _ h => Subtype.ext (congrArg (fun x => x.1) h)

theorem countIn_empty (d : ℕ) : countIn ∅ d = if d = 0 then 1 else 0 := by
  unfold countIn
  by_cases hd : d = 0
  · subst hd
    have h1 : Subsingleton {m : WMonomial // wMonWeight m = 0 ∧ m.support ⊆ ∅} := by
      constructor
      intro a b
      have ha := W1Inf.wMonWeight_eq_zero a.2.1
      have hb := W1Inf.wMonWeight_eq_zero b.2.1
      exact Subtype.ext (ha.trans hb.symm)
    rw [ite_eq_left rfl, Nat.card_eq_one_iff_unique]
    exact ⟨h1, ⟨⟨0, wMonWeight_zero, by simp⟩⟩⟩
  · rw [ite_eq_right hd, Nat.card_eq_zero]
    refine Or.inl ⟨fun a => hd ?_⟩
    have h1 : a.1 = 0 := by simpa using a.2.2
    rw [← a.2.1, h1, wMonWeight_zero]

/-- Removing one letter `p`. -/
theorem countIn_insert {F : Finset (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∉ F) (d : ℕ) :
    countIn (insert p F) d = countIn F d +
      if p.1 + p.2 + 1 ≤ d then countIn (insert p F) (d - (p.1 + p.2 + 1)) else 0 := by
  classical
  -- split according to whether the letter `p` occurs
  have e1 : {m : WMonomial // wMonWeight m = d ∧ m.support ⊆ insert p F} ≃
      {m : {m : WMonomial // wMonWeight m = d ∧ m.support ⊆ insert p F} // m.1 p = 0} ⊕
      {m : {m : WMonomial // wMonWeight m = d ∧ m.support ⊆ insert p F} // ¬ m.1 p = 0} :=
    (Equiv.sumCompl fun m : {m : WMonomial // wMonWeight m = d ∧ m.support ⊆ insert p F} =>
      m.1 p = 0).symm
  have e2 : {m : {m : WMonomial // wMonWeight m = d ∧ m.support ⊆ insert p F} // m.1 p = 0} ≃
      {m : WMonomial // wMonWeight m = d ∧ m.support ⊆ F} :=
    { toFun := fun m => ⟨m.1.1, m.1.2.1, fun q hq => by
        rcases Finset.mem_insert.mp (m.1.2.2 hq) with h | h
        · exact absurd (h ▸ m.2) (Finsupp.mem_support_iff.mp hq)
        · exact h⟩
      invFun := fun m => ⟨⟨m.1, m.2.1, m.2.2.trans (Finset.subset_insert _ _)⟩, by
        by_contra h
        exact hp (m.2.2 (Finsupp.mem_support_iff.mpr h))⟩
      left_inv := fun m => rfl
      right_inv := fun m => rfl }
  have h1 : countIn (insert p F) d = countIn F d + Nat.card
      {m : {m : WMonomial // wMonWeight m = d ∧ m.support ⊆ insert p F} // ¬ m.1 p = 0} := by
    unfold countIn
    rw [Nat.card_congr e1, Nat.card_sum, Nat.card_congr e2]
  rw [h1]
  congr 1
  split
  · rename_i hd
    -- remove one letter
    refine Nat.card_congr
      { toFun := fun m => ⟨m.1.1 - Finsupp.single p 1, ?_, ?_⟩
        invFun := fun m => ⟨⟨m.1 + Finsupp.single p 1, ?_, ?_⟩, ?_⟩
        left_inv := fun m => ?_
        right_inv := fun m => ?_ }
    · have h2 : m.1.1 - Finsupp.single p 1 + Finsupp.single p 1 = m.1.1 :=
        Finsupp.sub_add_single_one_cancel m.2
      have h3 := congrArg wMonWeight h2
      rw [wMonWeight_add, wMonWeight_single, m.1.2.1] at h3
      omega
    · exact fun q hq => m.1.2.2 (Finsupp.support_tsub hq)
    · rw [wMonWeight_add, wMonWeight_single, m.2.1]; omega
    · intro q hq
      rcases Finset.mem_union.mp (Finsupp.support_add hq) with h | h
      · exact m.2.2 h
      · have := Finsupp.support_single_subset h
        rw [Finset.mem_singleton] at this
        rw [this]; exact Finset.mem_insert_self _ _
    · rw [Finsupp.add_apply, Finsupp.single_eq_same]; omega
    · exact Subtype.ext (Subtype.ext (Finsupp.sub_add_single_one_cancel m.2))
    · refine Subtype.ext ?_
      change m.1 + Finsupp.single p 1 - Finsupp.single p 1 = m.1
      rw [add_tsub_cancel_right]
  · rename_i hd
    rw [Nat.card_eq_zero]
    refine Or.inl ⟨fun m => hd ?_⟩
    have h2 := mem_support_wMonWeight_le (Finsupp.mem_support_iff.mpr m.2)
    have h3 : 1 * (p.1 + p.2 + 1) ≤ m.1.1 p * (p.1 + p.2 + 1) :=
      Nat.mul_le_mul_right _ (Nat.pos_of_ne_zero m.2)
    have h4 := m.1.2.1
    omega

end Count

/-! ### Generating functions -/

section Generating

open PowerSeries

/-- The generating function of the monomials in letters from `F`. -/
def genIn (F : Finset (ℕ × ℕ)) : PowerSeries ℤ := PowerSeries.mk fun d => (countIn F d : ℤ)

theorem genIn_mul_prod (F : Finset (ℕ × ℕ)) :
    genIn F * ∏ p ∈ F, (1 - (X : PowerSeries ℤ) ^ (p.1 + p.2 + 1)) = 1 := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, mul_one]
    ext d
    rw [genIn, coeff_mk, countIn_empty, coeff_one]
    split <;> simp
  | insert p F hp ih =>
    rw [Finset.prod_insert hp, ← mul_assoc]
    have h : genIn (insert p F) * (1 - (X : PowerSeries ℤ) ^ (p.1 + p.2 + 1)) = genIn F := by
      ext d
      rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow']
      unfold genIn
      simp only [coeff_mk]
      rw [countIn_insert hp d]
      split
      · push_cast; ring
      · push_cast; ring
    rw [h, ih]

/-- The letters of weight at most `N`. -/
def lettersUpTo (N : ℕ) : Finset (ℕ × ℕ) := (Finset.range N).biUnion Finset.HasAntidiagonal.antidiagonal

theorem mem_lettersUpTo {N : ℕ} {p : ℕ × ℕ} : p ∈ lettersUpTo N ↔ p.1 + p.2 + 1 ≤ N := by
  unfold lettersUpTo
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨k, hk, hp⟩
    have h1 := Finset.mem_range.mp hk
    have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    omega
  · intro h
    exact ⟨p.1 + p.2, Finset.mem_range.mpr (by omega), Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl⟩

theorem prod_lettersUpTo (N : ℕ) :
    ∏ p ∈ lettersUpTo N, (1 - (X : PowerSeries ℤ) ^ (p.1 + p.2 + 1)) =
      ∏ k ∈ Finset.range N, (1 - (X : PowerSeries ℤ) ^ (k + 1)) ^ (k + 1) := by
  classical
  unfold lettersUpTo
  rw [Finset.prod_biUnion]
  · refine Finset.prod_congr rfl fun k _ => ?_
    rw [Finset.prod_congr rfl fun p hp => by rw [Finset.HasAntidiagonal.mem_antidiagonal.mp hp], Finset.prod_const,
      Finset.Nat.card_antidiagonal]
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro p hi hj
    exact hij ((Finset.HasAntidiagonal.mem_antidiagonal.mp hi).symm.trans
      (Finset.HasAntidiagonal.mem_antidiagonal.mp hj))

theorem numMonomials_eq_countIn {N d : ℕ} (hd : d ≤ N) :
    numMonomials d = countIn (lettersUpTo N) d := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun m => ⟨fun h => ⟨h, fun p hp => ?_⟩,
    fun h => h.1⟩)
  rw [mem_lettersUpTo]
  have h1 := mem_support_wMonWeight_le hp
  have h2 : 1 * (p.1 + p.2 + 1) ≤ m p * (p.1 + p.2 + 1) :=
    Nat.mul_le_mul_right _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp))
  omega

/-- The generating function of the dimensions. -/
def macMahon : PowerSeries ℤ := PowerSeries.mk fun d => (numMonomials d : ℤ)

/-- **The character is the MacMahon function**: `(∑ p(d) q^d) ∏_{n=1}^N (1 - q^n)^n = 1` modulo
`q^(N+1)`, for every `N`. -/
theorem macMahon_mul_prod {N d : ℕ} (hd : d ≤ N) :
    coeff d (macMahon * ∏ k ∈ Finset.range N, (1 - (X : PowerSeries ℤ) ^ (k + 1)) ^ (k + 1)) =
      if d = 0 then 1 else 0 := by
  have h := congrArg (coeff d) (genIn_mul_prod (lettersUpTo N))
  rw [prod_lettersUpTo, coeff_one] at h
  rw [← h, coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [macMahon, genIn, coeff_mk, coeff_mk, numMonomials_eq_countIn (N := N) (by omega)]

end Generating

/-! ### The weight spaces -/

namespace W1Inf

variable (R : Type*) [CommRing R] [Algebra ℚ R] (ε₁ ε₂ ψ : R) (d : ℕ)

variable {R ε₁ ε₂ ψ d} in
theorem basis_mem_wt_of_eq {m : WMonomial} (h : wMonWeight m = d) :
    (basis m : W1Inf R ε₁ ε₂ ψ) ∈ wt R ε₁ ε₂ ψ d := h ▸ basis_mem_wt m

/-- The monomials of weight `d` form a basis of the space of weight `d`. -/
def wtBasis : Module.Basis {m : WMonomial // wMonWeight m = d} R (wt R ε₁ ε₂ ψ d) :=
  Module.Basis.mk (v := fun m => ⟨basis m.1, basis_mem_wt_of_eq m.2⟩)
    (LinearIndependent.of_comp (wt R ε₁ ε₂ ψ d).subtype
      ((basis (R := R) (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ)).linearIndependent.comp
        (fun m : {m : WMonomial // wMonWeight m = d} => m.1) Subtype.val_injective))
    (by
      rintro ⟨x, hx⟩ _
      have key : x ∈ (Submodule.span R (Set.range fun m : {m : WMonomial // wMonWeight m = d} =>
          (⟨basis m.1, basis_mem_wt_of_eq m.2⟩ : wt R ε₁ ε₂ ψ d))).map
            (wt R ε₁ ε₂ ψ d).subtype := by
        rw [eq_sum_basis x]
        refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_
        have h1 : wMonWeight m = d := by exact_mod_cast hx m (Finsupp.mem_support_iff.mp hm)
        exact ⟨_, Submodule.subset_span ⟨⟨m, h1⟩, rfl⟩, rfl⟩
      obtain ⟨y, hy, hyx⟩ := key
      have : y = ⟨x, hx⟩ := Subtype.ext hyx
      rwa [← this])

/-- Over a base ring `R ≠ 0` the rank of the space of weight `d` is the number of the monomials of weight `d`. -/
theorem finrank_wt [Nontrivial R] : Module.finrank R (wt R ε₁ ε₂ ψ d) = numMonomials d :=
  Module.finrank_eq_nat_card_basis (wtBasis R ε₁ ε₂ ψ d)

end W1Inf

end W1Infinity
