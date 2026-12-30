module

public import W1Infinity.Construction.Monomials
public import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Polynomial degree and principal symbols of Miura monomials

The states of `L` free bosons `J₀, …, J_{L-1}` are polynomials in the variables `x_{i,r}`, which stand for the creation
modes `Jᵢ₍₋₁₋ᵣ₎`. The *polynomial degree* counts these variables. It is not the conformal weight, and the translation
`T` preserves it. `PolyDegLe d p` says that `p` has degree at most `d`, `PolyDegEq d p` that `p` is homogeneous of
degree `d`, and `homogPart d p` is the component of degree `d`. The component of the largest degree is the *principal
symbol*. It differs from the symbol in `W1Infinity.Symbol`, where all derivatives are set to zero.

* `prod_degLe_and_top`: let `u` and `v` have degrees at most `d₁` and `d₂`. Then `u₍ₙ₎v` has degree at most `d₁ + d₂`
  for every integer `n`, and at most `d₁ + d₂ - 2` for `n ≥ 0`. The state `u₍₋₁₎v` is the product of the polynomials `u`
  and `v` up to terms of degree at most `d₁ + d₂ - 2`, since every contraction removes two variables.
* `miuraU_top_deg`: the Miura field `U_s` is the elementary symmetric polynomial `e_s(x_{0,0}, …, x_{L-1,0})` plus terms
  of degree less than `s`.
* `evalMiuraPBW_top_deg`: the Miura monomial with the multiplicities `m(s, r)` has degree at most
  `d = ∑ m(s, r) (s + 1)`, and its component of degree `d` is the classical monomial
  `classicalPBW L m = ∏ (Tʳ e_{s+1})^{m(s, r)}`.

The first statement holds over every commutative `ℚ`-algebra and for every level of the bosons. In the other two the
level is `α + 1` with an arbitrary `α`. This parameter enters only the terms of lower degree, so the principal symbols
do not depend on it. The first statement is proved by induction on `d₁` with the associativity formula, a case of the
Borcherds identity.

Over `ℚ` the polynomials `classicalPBW L m` with `m(s, r) = 0` for all `s ≥ L` are linearly independent. This is
`classicalPBW_linearIndependent` in `W1Infinity.Construction.Independence`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Fock

open VertexAlgebraTools

open scoped TensorProduct

section PolyDegFiltration

/-- The degree of a monomial in arbitrary variables: the sum of its exponents. In Lean the monomial is given by its
exponents. -/
def monoDeg {σ : Type*} (m : σ →₀ ℕ) : ℕ :=
  m.sum fun _ k => k

theorem monoDeg_zero {σ : Type*} : monoDeg (0 : σ →₀ ℕ) = 0 := by simp [monoDeg]

theorem monoDeg_single {σ : Type*} (x : σ) (k : ℕ) : monoDeg (Finsupp.single x k) = k := by
  simp [monoDeg]

theorem monoDeg_add {σ : Type*} (m₁ m₂ : σ →₀ ℕ) :
    monoDeg (m₁ + m₂) = monoDeg m₁ + monoDeg m₂ := by
  unfold monoDeg
  rw [Finsupp.sum_add_index'] <;> simp

/-- The condition that the polynomial `p` has degree at most `d`: every monomial that occurs in `p` has degree at most
`d`. The zero polynomial satisfies it for every `d`. -/
def PolyDegLe {σ R : Type*} [CommSemiring R] (d : ℕ) (p : MvPolynomial σ R) : Prop :=
  ∀ m ∈ p.support, monoDeg m ≤ d

/-- The condition that the polynomial `p` is homogeneous of degree `d`: every monomial that occurs in `p` has degree
`d`. The zero polynomial satisfies it for every `d`. -/
def PolyDegEq {σ R : Type*} [CommSemiring R] (d : ℕ) (p : MvPolynomial σ R) : Prop :=
  ∀ m ∈ p.support, monoDeg m = d

theorem PolyDegLe_mono {σ R : Type*} [CommSemiring R] {d₁ d₂ : ℕ} (h : d₁ ≤ d₂)
    {p : MvPolynomial σ R} (hp : PolyDegLe d₁ p) : PolyDegLe d₂ p :=
  fun m hm => le_trans (hp m hm) h

theorem PolyDegLe_zero {σ R : Type*} [CommSemiring R] (d : ℕ) :
    PolyDegLe d (0 : MvPolynomial σ R) := fun _ hm => by simp at hm

theorem PolyDegLe_C {σ R : Type*} [CommSemiring R] (d : ℕ) (c : R) :
    PolyDegLe d (MvPolynomial.C (σ := σ) c) := by
  classical
  intro m hm
  have hm0 : m = 0 := by
    by_contra hne
    have h0 : (MvPolynomial.C (σ := σ) c).coeff m = 0 := by
      rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hne)]
    exact MvPolynomial.mem_support_iff.mp hm h0
  subst hm0; simp [monoDeg_zero]

theorem PolyDegLe_one {σ R : Type*} [CommSemiring R] (d : ℕ) :
    PolyDegLe d (1 : MvPolynomial σ R) := by
  simpa using PolyDegLe_C (σ := σ) d (1 : R)

theorem PolyDegLe_X {σ R : Type*} [CommSemiring R] {d : ℕ} (hd : 1 ≤ d) (x : σ) :
    PolyDegLe d (MvPolynomial.X (R := R) x) := by
  classical
  intro m hm
  have hmx : m = Finsupp.single x 1 := by
    by_contra hne
    have h0 : (MvPolynomial.X (R := R) x).coeff m = 0 := by
      rw [MvPolynomial.coeff_X, ite_eq_right (Ne.symm hne)]
    exact MvPolynomial.mem_support_iff.mp hm h0
  subst hmx; simpa [monoDeg_single] using hd

theorem PolyDegLe_add {σ R : Type*} [CommSemiring R] {d : ℕ} {p q : MvPolynomial σ R}
    (hp : PolyDegLe d p) (hq : PolyDegLe d q) : PolyDegLe d (p + q) := by
  classical
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hp m h
  · exact hq m h

theorem PolyDegLe_neg {σ R : Type*} [CommRing R] {d : ℕ} {p : MvPolynomial σ R}
    (hp : PolyDegLe d p) : PolyDegLe d (-p) := by
  intro m hm
  have hne : p.coeff m ≠ 0 := by
    have h := MvPolynomial.mem_support_iff.mp hm
    simpa [MvPolynomial.coeff_neg] using h
  exact hp m (MvPolynomial.mem_support_iff.mpr hne)

theorem PolyDegLe_sub {σ R : Type*} [CommRing R] {d : ℕ} {p q : MvPolynomial σ R}
    (hp : PolyDegLe d p) (hq : PolyDegLe d q) : PolyDegLe d (p - q) := by
  rw [sub_eq_add_neg]
  exact PolyDegLe_add hp (PolyDegLe_neg hq)

theorem PolyDegLe_smul {σ R : Type*} [CommSemiring R] {d : ℕ} (c : R) {p : MvPolynomial σ R}
    (hp : PolyDegLe d p) : PolyDegLe d (c • p) :=
  fun m hm => hp m (MvPolynomial.support_smul hm)

theorem PolyDegLe_sum {σ R ι : Type*} [CommSemiring R] {d : ℕ} (s : Finset ι)
    (f : ι → MvPolynomial σ R) (hf : ∀ i ∈ s, PolyDegLe d (f i)) :
    PolyDegLe d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PolyDegLe_zero d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact PolyDegLe_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem PolyDegLe_mul {σ R : Type*} [CommSemiring R] {d₁ d₂ : ℕ} {p q : MvPolynomial σ R}
    (hp : PolyDegLe d₁ p) (hq : PolyDegLe d₂ q) : PolyDegLe (d₁ + d₂) (p * q) := by
  classical
  intro m hm
  have hmem := MvPolynomial.support_mul p q hm
  rcases Finset.mem_add.mp hmem with ⟨a, ha, b, hb, rfl⟩
  rw [monoDeg_add]
  exact Nat.add_le_add (hp a ha) (hq b hb)

theorem PolyDegLe_X_pow {σ R : Type*} [CommSemiring R] (x : σ) (n : ℕ) :
    PolyDegLe n ((MvPolynomial.X x : MvPolynomial σ R) ^ n) := by
  induction n with
  | zero => simpa using PolyDegLe_one 0
  | succ n ih => rw [pow_succ]; exact PolyDegLe_mul ih (PolyDegLe_X (by omega) x)

theorem PolyDegLe_pderiv {σ R : Type*} [CommRing R] [DecidableEq σ] {d : ℕ}
    {p : MvPolynomial σ R} (hp : PolyDegLe (d + 1) p) (x : σ) :
    PolyDegLe d (MvPolynomial.pderiv x p) := by
  intro m hm
  have hc : (MvPolynomial.pderiv x p).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_pderiv] at hc
  have hp' : p.coeff (m + Finsupp.single x 1) ≠ 0 := by
    intro h0; apply hc; rw [h0, zero_mul]
  have hle := hp (m + Finsupp.single x 1) (MvPolynomial.mem_support_iff.mpr hp')
  rw [monoDeg_add, monoDeg_single] at hle
  omega

theorem pderiv_eq_zero_of_PolyDegLe_zero {σ R : Type*} [CommRing R] [DecidableEq σ]
    {p : MvPolynomial σ R} (hp : PolyDegLe 0 p) (x : σ) :
    MvPolynomial.pderiv x p = 0 := by
  ext m
  have h0 : p.coeff (m + Finsupp.single x 1) = 0 := by
    by_contra hne
    have hle := hp (m + Finsupp.single x 1) (MvPolynomial.mem_support_iff.mpr hne)
    rw [monoDeg_add, monoDeg_single] at hle
    omega
  simp [MvPolynomial.coeff_pderiv, h0]

theorem PolyDegLe_rename {σ τ R : Type*} [CommSemiring R] {d : ℕ} (f : σ → τ)
    {p : MvPolynomial σ R} (hp : PolyDegLe d p) : PolyDegLe d (MvPolynomial.rename f p) := by
  classical
  rw [p.as_sum, map_sum]
  refine PolyDegLe_sum p.support _ fun m hm => ?_
  rw [MvPolynomial.rename_monomial]
  intro μ hμ
  have hμeq : μ = m.mapDomain f := by
    by_contra hne
    have h0 : (MvPolynomial.monomial (m.mapDomain f) (p.coeff m)).coeff μ = 0 := by
      rw [MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm hne)]
    exact MvPolynomial.mem_support_iff.mp hμ h0
  subst hμeq
  have hdeg : monoDeg (m.mapDomain f) = monoDeg m := by
    unfold monoDeg
    rw [Finsupp.sum_mapDomain_index] <;> simp
  rw [hdeg]
  exact hp m hm

private theorem PolyDegLe_T_poly_X_pow {𝕜 : Type*} [CommRing 𝕜] {L : ℕ}
    (a : Fin L × ℕ) (n : ℕ) :
    PolyDegLe n (FreeBosons.T_poly (𝕜 := 𝕜) L
      ((MvPolynomial.X a : MvPolynomial (Fin L × ℕ) 𝕜) ^ n)) := by
  induction n with
  | zero => simp [FreeBosons.T_poly_one, PolyDegLe_zero]
  | succ n ihn =>
    rw [pow_succ, FreeBosons.T_poly_mul]
    refine PolyDegLe_add (PolyDegLe_mul ihn (PolyDegLe_X (by omega) a)) ?_
    rcases a with ⟨i, r⟩
    rw [FreeBosons.T_poly_X]
    exact PolyDegLe_mul (PolyDegLe_X_pow _ n) (PolyDegLe_smul _ (PolyDegLe_X (by omega) _))

/-- The derivation `T` with `T x_{i,r} = (r+1) x_{i,r+1}` does not raise the degree of a polynomial. -/
theorem PolyDegLe_T_poly {𝕜 : Type*} [CommRing 𝕜] {L d : ℕ}
    {p : MvPolynomial (Fin L × ℕ) 𝕜} (hp : PolyDegLe d p) :
    PolyDegLe d (FreeBosons.T_poly (𝕜 := 𝕜) L p) := by
  classical
  rw [p.as_sum, map_sum]
  refine PolyDegLe_sum p.support _ fun m hm => ?_
  have hmono : ∀ (μ : (Fin L × ℕ) →₀ ℕ) (c : 𝕜),
      PolyDegLe (monoDeg μ) (FreeBosons.T_poly (𝕜 := 𝕜) L (MvPolynomial.monomial μ c)) := by
    intro μ c
    induction μ using Finsupp.induction with
    | zero =>
      rw [MvPolynomial.monomial_zero', FreeBosons.T_poly_C]
      exact PolyDegLe_zero _
    | single_add a k μ' ha hk ih =>
      have hsplit : MvPolynomial.monomial (Finsupp.single a k + μ') c =
          (MvPolynomial.X a) ^ k * MvPolynomial.monomial μ' c := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
      rw [hsplit, FreeBosons.T_poly_mul, monoDeg_add, monoDeg_single]
      have hmon' : PolyDegLe (monoDeg μ') (MvPolynomial.monomial μ' c) := by
        intro ν hν
        have hνeq : ν = μ' := by
          by_contra hne
          have h0 : (MvPolynomial.monomial μ' c).coeff ν = 0 := by
            rw [MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm hne)]
          exact MvPolynomial.mem_support_iff.mp hν h0
        subst hνeq; exact le_rfl
      exact PolyDegLe_add (PolyDegLe_mul (PolyDegLe_T_poly_X_pow a k) hmon')
        (PolyDegLe_mul (PolyDegLe_X_pow a k) ih)
  exact PolyDegLe_mono (hp m hm) (hmono m (p.coeff m))

theorem PolyDegLe_T_poly_iter {𝕜 : Type*} [CommRing 𝕜] {L d : ℕ} (r : ℕ)
    {p : MvPolynomial (Fin L × ℕ) 𝕜} (hp : PolyDegLe d p) :
    PolyDegLe d (((FreeBosons.T_poly (𝕜 := 𝕜) L)^[r]) p) := by
  induction r with
  | zero => exact hp
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact PolyDegLe_T_poly ih

/-- The homogeneous component of degree `d` of a polynomial `p`: the sum of the terms of degree `d`. -/
def homogPart {σ R : Type*} [CommSemiring R] (d : ℕ) (p : MvPolynomial σ R) :
    MvPolynomial σ R :=
  ∑ m ∈ p.support.filter (fun m => monoDeg m = d), MvPolynomial.monomial m (p.coeff m)

theorem coeff_homogPart {σ R : Type*} [CommSemiring R] (d : ℕ) (p : MvPolynomial σ R)
    (m : σ →₀ ℕ) :
    (homogPart d p).coeff m = if monoDeg m = d then p.coeff m else 0 := by
  classical
  unfold homogPart
  rw [MvPolynomial.coeff_sum]
  by_cases hmd : monoDeg m = d
  · rw [ite_eq_left hmd]
    by_cases hm : m ∈ p.support
    · rw [Finset.sum_eq_single m]
      · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl]
      · intro b _ hbm
        rw [MvPolynomial.coeff_monomial, ite_eq_right hbm]
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨hm, hmd⟩) hnot
    · rw [MvPolynomial.notMem_support_iff.mp hm]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hbm : b ≠ m := fun h => hm (h ▸ (Finset.mem_filter.mp hb).1)
      rw [MvPolynomial.coeff_monomial, ite_eq_right hbm]
  · rw [ite_eq_right hmd]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbm : b ≠ m := fun h => hmd (h ▸ (Finset.mem_filter.mp hb).2)
    rw [MvPolynomial.coeff_monomial, ite_eq_right hbm]

theorem homogPart_add {σ R : Type*} [CommSemiring R] (d : ℕ) (p q : MvPolynomial σ R) :
    homogPart d (p + q) = homogPart d p + homogPart d q := by
  ext m
  simp only [coeff_homogPart, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  split_ifs <;> simp

theorem homogPart_smul {σ R : Type*} [CommSemiring R] (d : ℕ) (c : R) (p : MvPolynomial σ R) :
    homogPart d (c • p) = c • homogPart d p := by
  ext m
  simp only [coeff_homogPart, MvPolynomial.coeff_smul]
  split_ifs <;> simp

theorem homogPart_sum {σ R ι : Type*} [CommSemiring R] (d : ℕ) (s : Finset ι)
    (f : ι → MvPolynomial σ R) :
    homogPart d (∑ i ∈ s, f i) = ∑ i ∈ s, homogPart d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext m; simp [coeff_homogPart]
  | insert a s ha ih => rw [Finset.sum_insert ha, homogPart_add, ih, Finset.sum_insert ha]

/-- If a polynomial has degree at most `d₁`, its homogeneous components of all degrees `d₂ > d₁` are zero. -/
theorem homogPart_eq_zero_of_lt {σ R : Type*} [CommSemiring R] {d₁ d₂ : ℕ} (h : d₁ < d₂)
    {p : MvPolynomial σ R} (hp : PolyDegLe d₁ p) :
    homogPart d₂ p = 0 := by
  ext m
  rw [coeff_homogPart]
  by_cases hmd : monoDeg m = d₂
  · rw [ite_eq_left hmd]
    have h0 : p.coeff m = 0 := by
      by_contra hne
      have hle := hp m (MvPolynomial.mem_support_iff.mpr hne)
      omega
    simp [h0]
  · rw [ite_eq_right hmd]; simp

/-- A homogeneous polynomial of degree `d` is equal to its component of degree `d`. -/
theorem homogPart_eq_self_of_PolyDegEq {σ R : Type*} [CommSemiring R] {d : ℕ}
    {p : MvPolynomial σ R} (hp : PolyDegEq d p) :
    homogPart d p = p := by
  ext m
  rw [coeff_homogPart]
  by_cases hm : m ∈ p.support
  · rw [ite_eq_left (hp m hm)]
  · have h0 : p.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
    split_ifs <;> simp [h0]

private theorem prod_X_eq_monomial {σ R : Type*} [CommSemiring R] [DecidableEq σ] (u : Finset σ) :
    ∏ i ∈ u, (MvPolynomial.X i : MvPolynomial σ R) =
      MvPolynomial.monomial (∑ i ∈ u, Finsupp.single i 1) 1 := by
  induction u using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

private theorem monoDeg_sum_single_one {σ : Type*} [DecidableEq σ] (u : Finset σ) :
    monoDeg (∑ i ∈ u, Finsupp.single i 1) = u.card := by
  induction u using Finset.induction_on with
  | empty => simp [monoDeg_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, monoDeg_add, monoDeg_single, ih, Finset.card_insert_of_notMem ha]
    omega

/-- The elementary symmetric polynomial `e_s` in `L` variables is homogeneous of degree `s`. -/
theorem PolyDegEq_esymm {R : Type*} [CommSemiring R] (L s : ℕ) :
    PolyDegEq s (MvPolynomial.esymm (Fin L) R s) := by
  intro m hm
  rw [MvPolynomial.esymm] at hm
  classical
  rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨t, ht, hmt⟩
  rw [prod_X_eq_monomial t] at hmt
  have hmeq : m = ∑ i ∈ t, Finsupp.single i 1 := by
    by_contra hne
    have h0 : (MvPolynomial.monomial (∑ i ∈ t, Finsupp.single i 1) (1 : R)).coeff m = 0 := by
      rw [MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm hne)]
    exact MvPolynomial.mem_support_iff.mp hmt h0
  subst hmeq
  rw [monoDeg_sum_single_one t, (Finset.mem_powersetCard.mp ht).2]

theorem PolyDegEq_rename {σ τ R : Type*} [CommSemiring R] {d : ℕ} (f : σ → τ)
    {p : MvPolynomial σ R} (hp : PolyDegEq d p) :
    PolyDegEq d (MvPolynomial.rename f p) := by
  classical
  intro m hm
  rw [p.as_sum, map_sum] at hm
  rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨μ, hμ, hmμ⟩
  rw [MvPolynomial.rename_monomial] at hmμ
  have hmeq : m = μ.mapDomain f := by
    by_contra hne
    have h0 : (MvPolynomial.monomial (μ.mapDomain f) (p.coeff μ)).coeff m = 0 := by
      rw [MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm hne)]
    exact MvPolynomial.mem_support_iff.mp hmμ h0
  subst hmeq
  have hdeg : monoDeg (μ.mapDomain f) = monoDeg μ := by
    unfold monoDeg
    rw [Finsupp.sum_mapDomain_index] <;> simp
  rw [hdeg, hp μ hμ]

theorem PolyDegEq_add {σ R : Type*} [CommSemiring R] {d : ℕ} {f g : MvPolynomial σ R}
    (hf : PolyDegEq d f) (hg : PolyDegEq d g) : PolyDegEq d (f + g) := by
  classical
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hf m h
  · exact hg m h

theorem PolyDegEq_mul {σ R : Type*} [CommSemiring R] {d₁ d₂ : ℕ} {p q : MvPolynomial σ R}
    (hp : PolyDegEq d₁ p) (hq : PolyDegEq d₂ q) : PolyDegEq (d₁ + d₂) (p * q) := by
  classical
  intro m hm
  rcases Finset.mem_add.mp (MvPolynomial.support_mul p q hm) with ⟨a, ha, b, hb, rfl⟩
  rw [monoDeg_add, hp a ha, hq b hb]

theorem PolyDegEq_X {σ R : Type*} [CommSemiring R] (x : σ) :
    PolyDegEq 1 (MvPolynomial.X x : MvPolynomial σ R) := by
  classical
  intro m hm
  have hmx : m = Finsupp.single x 1 := by
    by_contra hne
    have h0 : (MvPolynomial.X (R := R) x).coeff m = 0 := by
      rw [MvPolynomial.coeff_X, ite_eq_right (Ne.symm hne)]
    exact MvPolynomial.mem_support_iff.mp hm h0
  subst hmx; exact monoDeg_single x 1

theorem PolyDegEq_pow {σ R : Type*} [CommSemiring R] {d : ℕ} (k : ℕ) {p : MvPolynomial σ R}
    (hp : PolyDegEq d p) : PolyDegEq (k * d) (p ^ k) := by
  classical
  induction k with
  | zero =>
    simp only [pow_zero, zero_mul]
    intro m hm
    have hm0 : m = 0 := by
      by_contra hne
      have h0 : (1 : MvPolynomial σ R).coeff m = 0 := by
        rw [MvPolynomial.coeff_one, ite_eq_right (Ne.symm hne)]
      exact MvPolynomial.mem_support_iff.mp hm h0
    subst hm0; exact monoDeg_zero
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact PolyDegEq_mul ih hp

private theorem PolyDegEq_T_poly_X_pow {𝕜 : Type*} [CommRing 𝕜] {L : ℕ}
    (a : Fin L × ℕ) (n : ℕ) :
    PolyDegEq n (FreeBosons.T_poly (𝕜 := 𝕜) L
      ((MvPolynomial.X a : MvPolynomial (Fin L × ℕ) 𝕜) ^ n)) := by
  induction n with
  | zero =>
    rw [pow_zero, FreeBosons.T_poly_one]
    intro m hm; simp at hm
  | succ n ihn =>
    rw [pow_succ, FreeBosons.T_poly_mul]
    refine PolyDegEq_add (PolyDegEq_mul ihn (PolyDegEq_X a)) ?_
    rcases a with ⟨i, r⟩
    rw [FreeBosons.T_poly_X]
    have hXpow : PolyDegEq n ((MvPolynomial.X (i, r) : MvPolynomial (Fin L × ℕ) 𝕜) ^ n) := by
      simpa using PolyDegEq_pow n (PolyDegEq_X (R := 𝕜) (i, r))
    exact PolyDegEq_mul hXpow fun m hm =>
      PolyDegEq_X (R := 𝕜) (i, r + 1) m (MvPolynomial.support_smul hm)

/-- If `p` is homogeneous of degree `d`, so is `T p`, where `T` is the derivation with `T x_{i,r} = (r+1) x_{i,r+1}`. -/
theorem PolyDegEq_T_poly {𝕜 : Type*} [CommRing 𝕜] {L d : ℕ}
    {p : MvPolynomial (Fin L × ℕ) 𝕜} (hp : PolyDegEq d p) :
    PolyDegEq d (FreeBosons.T_poly (𝕜 := 𝕜) L p) := by
  classical
  have hmono : ∀ (μ : (Fin L × ℕ) →₀ ℕ) (c : 𝕜),
      PolyDegEq (monoDeg μ) (FreeBosons.T_poly (𝕜 := 𝕜) L (MvPolynomial.monomial μ c)) := by
    intro μ c
    induction μ using Finsupp.induction with
    | zero =>
      rw [MvPolynomial.monomial_zero', FreeBosons.T_poly_C]
      intro m hm; simp at hm
    | single_add a k μ' ha hk ih =>
      have hsplit : MvPolynomial.monomial (Finsupp.single a k + μ') c =
          (MvPolynomial.X a) ^ k * MvPolynomial.monomial μ' c := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
      rw [hsplit, FreeBosons.T_poly_mul, monoDeg_add, monoDeg_single]
      have hpow_eq : PolyDegEq k ((MvPolynomial.X a : MvPolynomial (Fin L × ℕ) 𝕜) ^ k) := by
        simpa using PolyDegEq_pow k (PolyDegEq_X (R := 𝕜) a)
      have hmon' : PolyDegEq (monoDeg μ') (MvPolynomial.monomial μ' c) := by
        intro ν hν
        have hνeq : ν = μ' := by
          by_contra hne
          have h0 : (MvPolynomial.monomial μ' c).coeff ν = 0 := by
            rw [MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm hne)]
          exact MvPolynomial.mem_support_iff.mp hν h0
        subst hνeq; rfl
      exact PolyDegEq_add (PolyDegEq_mul (PolyDegEq_T_poly_X_pow a k) hmon')
        (PolyDegEq_mul hpow_eq ih)
  intro m hm
  rw [p.as_sum, map_sum] at hm
  rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨μ, hμ, hmμ⟩
  rw [← hp μ hμ]
  exact hmono μ (p.coeff μ) m hmμ

theorem PolyDegEq_T_poly_iter {𝕜 : Type*} [CommRing 𝕜] {L d : ℕ} (r : ℕ)
    {p : MvPolynomial (Fin L × ℕ) 𝕜} (hp : PolyDegEq d p) :
    PolyDegEq d (((FreeBosons.T_poly (𝕜 := 𝕜) L)^[r]) p) := by
  induction r with
  | zero => exact hp
  | succ r ih => rw [Function.iterate_succ_apply']; exact PolyDegEq_T_poly ih

/-- **The polynomial degree of products.** Let `u` and `v` be states of `L` free bosons of an arbitrary level over a
commutative `ℚ`-algebra. As polynomials in the creation modes let them have degrees at most `d₁` and `d₂`. Then

* `u₍ₙ₎v` has degree at most `d₁ + d₂` for every integer `n`;
* `u₍ₙ₎v` has degree at most `d₁ + d₂ - 2` for every `n ≥ 0`;
* `u₍₋₁₎v` is the product of the polynomials `u` and `v` plus terms of degree at most `d₁ + d₂ - 2`.

Here a polynomial is zero if the bound for its degree is negative. -/
theorem prod_degLe_and_top {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] {L : ℕ} {κ : 𝕜} :
    ∀ (d₁ : ℕ) (u : FreeBosons 𝕜 L κ), PolyDegLe d₁ u.val →
      ∀ (d₂ : ℕ) (v : FreeBosons 𝕜 L κ), PolyDegLe d₂ v.val →
        (∀ n : ℤ, PolyDegLe (d₁ + d₂) (VertexSuperAlgebra.prod (𝕜 := 𝕜) n u v).val) ∧
        (∀ n : ℤ, 0 ≤ n → ∀ m ∈ (VertexSuperAlgebra.prod (𝕜 := 𝕜) n u v).val.support,
          monoDeg m + 2 ≤ d₁ + d₂) ∧
        (∀ m ∈ ((VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1) u v).val - u.val * v.val).support,
          monoDeg m + 2 ≤ d₁ + d₂) := by
  intro d₁
  induction d₁ with
  | zero =>
    intro u hu d₂ v hv
    have huC : u = (u.val.coeff 0) • VertexSuperAlgebra.vac (𝕜 := 𝕜) := by
      apply FreeBosons.ext
      rw [FreeBosons.smul_val, FreeBosons.vac_eq, FreeBosons.vac_val,
        Algebra.smul_def, mul_one]
      ext m
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have h0 : u.val.coeff m = 0 := by
          by_contra hne
          have hle := hu m (MvPolynomial.mem_support_iff.mpr hne)
          have hpos : 0 < monoDeg m := by
            obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hm0
            have hxpos : 0 < m x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
            have hle' : m x ≤ monoDeg m :=
              Finset.single_le_sum (f := fun y => m y) (fun _ _ => Nat.zero_le _) hx
            omega
          omega
        rw [h0, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C, ite_eq_right (Ne.symm hm0)]
    rw [huC]
    refine ⟨fun n => ?_, fun n hn => ?_, ?_⟩
    · by_cases hn1 : n = -1
      · subst hn1
        rw [map_smul, LinearMap.smul_apply, VertexSuperAlgebra.vac_neg_one,
          FreeBosons.smul_val, zero_add]
        exact PolyDegLe_smul _ hv
      · rw [map_smul, LinearMap.smul_apply, VertexSuperAlgebra.vac_prod_ne n v hn1, smul_zero,
          FreeBosons.zero_val]
        exact PolyDegLe_zero _
    · rw [map_smul, LinearMap.smul_apply, VertexSuperAlgebra.vac_prod_ne n v (by omega),
        smul_zero, FreeBosons.zero_val]
      intro m hm; simp at hm
    · rw [map_smul, LinearMap.smul_apply, VertexSuperAlgebra.vac_neg_one,
        FreeBosons.smul_val, FreeBosons.smul_val, FreeBosons.vac_eq,
        FreeBosons.vac_val, Algebra.smul_def, Algebra.smul_def, mul_one, sub_self]
      intro m hm; simp at hm
  | succ d₁ ih =>
    have hmon : ∀ (μ : (Fin L × ℕ) →₀ ℕ) (c : 𝕜), monoDeg μ ≤ d₁ + 1 →
        ∀ (d₂ : ℕ) (v : FreeBosons 𝕜 L κ), PolyDegLe d₂ v.val →
          (∀ n : ℤ, PolyDegLe (d₁ + 1 + d₂)
            (VertexSuperAlgebra.prod (𝕜 := 𝕜) n ⟨MvPolynomial.monomial μ c⟩ v).val) ∧
          (∀ n : ℤ, 0 ≤ n → ∀ m ∈
            (VertexSuperAlgebra.prod (𝕜 := 𝕜) n ⟨MvPolynomial.monomial μ c⟩ v).val.support,
            monoDeg m + 2 ≤ d₁ + 1 + d₂) ∧
          (∀ m ∈ ((VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1) ⟨MvPolynomial.monomial μ c⟩ v).val -
            MvPolynomial.monomial μ c * v.val).support, monoDeg m + 2 ≤ d₁ + 1 + d₂) := by
      intro μ c hμ d₂ v hv
      by_cases hμ0 : μ = 0
      · subst hμ0
        have hdeg0 : PolyDegLe d₁ (⟨MvPolynomial.monomial 0 c⟩ : FreeBosons 𝕜 L κ).val := by
          rw [MvPolynomial.monomial_zero']; exact PolyDegLe_C d₁ c
        obtain ⟨h1, h2, h3⟩ := ih ⟨MvPolynomial.monomial 0 c⟩ hdeg0 d₂ v hv
        exact ⟨fun n => PolyDegLe_mono (by omega) (h1 n),
          fun n hn m hm => le_trans (h2 n hn m hm) (by omega),
          fun m hm => le_trans (h3 m hm) (by omega)⟩
      · obtain ⟨⟨i, r⟩, hir⟩ := Finsupp.support_nonempty_iff.mpr hμ0
        let μ' : (Fin L × ℕ) →₀ ℕ := μ - Finsupp.single (i, r) 1
        have hμ_eq : μ = Finsupp.single (i, r) 1 + μ' := by
          ext x
          simp only [μ', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hx : (i, r) = x
          · subst hx
            have hpos : 1 ≤ μ (i, r) := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hir)
            rw [ite_eq_left rfl]; omega
          · rw [ite_eq_right hx]; omega
        have hdegμ' : monoDeg μ' ≤ d₁ := by
          have h := congrArg monoDeg hμ_eq
          rw [monoDeg_add, monoDeg_single] at h; omega
        let f : FreeBosons 𝕜 L κ := ⟨MvPolynomial.monomial μ' c⟩
        have hf_deg : PolyDegLe d₁ f.val := by
          intro m hm
          have hmeq : m = μ' := by
            by_contra hne
            have h0 : (MvPolynomial.monomial μ' c).coeff m = 0 := by
              rw [MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm hne)]
            exact MvPolynomial.mem_support_iff.mp hm h0
          subst hmeq; exact hdegμ'
        have hfac : (⟨MvPolynomial.monomial μ c⟩ : FreeBosons 𝕜 L κ) =
            VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1 - (r : ℤ)) (FreeBosons.J i) f := by
          apply FreeBosons.ext
          rw [FreeBosons.prod_J, FreeBosons.aMode_neg_val, hμ_eq,
            MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
        have hfin_deg : ∀ {D : ℕ} (g : ℕ → FreeBosons 𝕜 L κ),
            (∀ j, PolyDegLe D (g j).val) → PolyDegLe D (finiteSum g).val := by
          intro D g hg
          classical
          unfold finiteSum
          split_ifs with h
          · rw [show (∑ j ∈ Finset.range (Classical.choose h), g j).val =
                ∑ j ∈ Finset.range (Classical.choose h), (g j).val from
              map_sum (FreeBosons.toPolyEquiv (L := L) (κ := κ)) g _]
            exact PolyDegLe_sum _ _ fun j _ => hg j
          · rw [FreeBosons.zero_val]; exact PolyDegLe_zero D
        have hfin_deg2 : ∀ {D : ℕ} (g : ℕ → FreeBosons 𝕜 L κ),
            (∀ j m, m ∈ (g j).val.support → monoDeg m + 2 ≤ D) →
            ∀ m ∈ (finiteSum g).val.support, monoDeg m + 2 ≤ D := by
          intro D g hg
          classical
          unfold finiteSum
          split_ifs with h
          · rw [show (∑ j ∈ Finset.range (Classical.choose h), g j).val =
                ∑ j ∈ Finset.range (Classical.choose h), (g j).val from
              map_sum (FreeBosons.toPolyEquiv (L := L) (κ := κ)) g _]
            intro m hm
            rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨j, _, hmj⟩
            exact hg j m hmj
          · intro m hm; simp at hm
        have hterm2 : ∀ (q : ℤ) (j : ℕ) (m : (Fin L × ℕ) →₀ ℕ),
            m ∈ (VertexSuperAlgebra.prod (𝕜 := 𝕜) q f
              (FreeBosons.aMode (κ := κ) i (j : ℤ) v)).val.support →
            monoDeg m + 2 ≤ d₁ + 1 + d₂ := by
          intro q j m hm
          cases j with
          | zero =>
            rw [Nat.cast_zero, FreeBosons.aMode_zero, LinearMap.zero_apply, map_zero,
              FreeBosons.zero_val] at hm
            simp at hm
          | succ j' =>
            cases d₂ with
            | zero =>
              have h0 : FreeBosons.aMode (κ := κ) i ((j' + 1 : ℕ) : ℤ) v = 0 := by
                apply FreeBosons.ext
                rw [Nat.cast_succ, FreeBosons.aMode_pos_val,
                  pderiv_eq_zero_of_PolyDegLe_zero hv (i, j'), smul_zero,
                  FreeBosons.zero_val]
              rw [h0, map_zero, FreeBosons.zero_val] at hm
              simp at hm
            | succ d₂' =>
              have ha_deg : PolyDegLe d₂'
                  (FreeBosons.aMode (κ := κ) i ((j' + 1 : ℕ) : ℤ) v).val := by
                rw [Nat.cast_succ, FreeBosons.aMode_pos_val]
                exact PolyDegLe_smul _ (PolyDegLe_pderiv hv (i, j'))
              have hle := (ih f hf_deg d₂' _ ha_deg).1 q m hm
              omega
        have haNeg_deg : ∀ (k : ℕ) (w : FreeBosons 𝕜 L κ) {D : ℕ},
            PolyDegLe D w.val →
            PolyDegLe (D + 1) (FreeBosons.aMode (κ := κ) i (-1 - (k : ℤ)) w).val := by
          intro k w D hw
          rw [FreeBosons.aMode_neg_val, add_comm D 1]
          exact PolyDegLe_mul (PolyDegLe_X (by omega) (i, k)) hw
        have haNeg_deg2 : ∀ (k : ℕ) (w : FreeBosons 𝕜 L κ) {D : ℕ},
            (∀ m ∈ w.val.support, monoDeg m + 2 ≤ D) →
            ∀ m ∈ (FreeBosons.aMode (κ := κ) i (-1 - (k : ℤ)) w).val.support,
              monoDeg m + 2 ≤ D + 1 := by
          intro k w D hw m hm
          rw [FreeBosons.aMode_neg_val] at hm
          rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm) with ⟨a, ha, b, hb, rfl⟩
          have ha1 : monoDeg a ≤ 1 := PolyDegLe_X (by omega) (i, k) a ha
          have hb2 := hw b hb
          rw [monoDeg_add]; omega
        rw [hfac]
        have hborch : ∀ n : ℤ,
            VertexSuperAlgebra.prod (𝕜 := 𝕜) n
              (VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1 - (r : ℤ)) (FreeBosons.J i) f) v =
            finiteSum fun j =>
              ((-1 : 𝕜) ^ j * genChoose ((-1 - (r : ℤ) : ℤ) : 𝕜) j) •
                (FreeBosons.aMode (κ := κ) i (-1 - ((r + j : ℕ) : ℤ))
                    (VertexSuperAlgebra.prod (𝕜 := 𝕜) (n + j) f v) -
                  (intSign 𝕜 (-1 - (r : ℤ)) * Parity.koszulSign 𝕜 Parity.even Parity.even) •
                    VertexSuperAlgebra.prod (𝕜 := 𝕜) (n + (-1 - (r : ℤ)) - j) f
                      (FreeBosons.aMode (κ := κ) i (j : ℤ) v)) := by
          intro n
          rw [VertexSuperAlgebra.borcherds_iterate (𝕜 := 𝕜) v (-1 - (r : ℤ)) n
            (VertexAlgebra.proj_even_eq _) (VertexAlgebra.proj_even_eq _)]
          refine finiteSum_congr fun j => ?_
          rw [FreeBosons.prod_J, FreeBosons.prod_J,
            show -1 - (r : ℤ) - (j : ℤ) = -1 - ((r + j : ℕ) : ℤ) by push_cast; ring]
        refine ⟨fun n => ?_, fun n hn => ?_, ?_⟩
        · rw [hborch n]
          refine hfin_deg _ fun j => ?_
          rw [FreeBosons.smul_val, FreeBosons.sub_val, FreeBosons.smul_val]
          refine PolyDegLe_smul _ (PolyDegLe_sub ?_ ?_)
          · have h1 := haNeg_deg (r + j) _ ((ih f hf_deg d₂ v hv).1 (n + j))
            exact PolyDegLe_mono (by omega) h1
          · refine PolyDegLe_smul _ fun m hm => ?_
            have h2 := hterm2 (n + (-1 - (r : ℤ)) - j) j m hm; omega
        · rw [hborch n]
          refine hfin_deg2 _ fun j m hm => ?_
          rw [FreeBosons.smul_val, FreeBosons.sub_val,
            FreeBosons.smul_val] at hm
          have hm' := MvPolynomial.support_smul hm
          rw [sub_eq_add_neg] at hm'
          rcases Finset.mem_union.mp (MvPolynomial.support_add hm') with h1 | h2
          · have hdeg1 := haNeg_deg2 (r + j) _ ((ih f hf_deg d₂ v hv).2.1 (n + j) (by omega)) m h1
            omega
          · have hneg : m ∈ ((intSign 𝕜 (-1 - (r : ℤ)) *
                Parity.koszulSign 𝕜 Parity.even Parity.even) •
                (VertexSuperAlgebra.prod (𝕜 := 𝕜) (n + (-1 - (r : ℤ)) - j) f
                  (FreeBosons.aMode (κ := κ) i (j : ℤ) v)).val).support := by
              have hne := MvPolynomial.mem_support_iff.mp h2
              rw [MvPolynomial.coeff_neg] at hne
              exact MvPolynomial.mem_support_iff.mpr (fun h0 => hne (by rw [h0, neg_zero]))
            exact hterm2 (n + (-1 - (r : ℤ)) - j) j m (MvPolynomial.support_smul hneg)
        · rw [hborch (-1)]
          have hlead : MvPolynomial.monomial μ c * v.val =
              MvPolynomial.X (i, r) * (f.val * v.val) := by
            rw [hμ_eq, MvPolynomial.X, ← mul_assoc, MvPolynomial.monomial_mul_monomial, one_mul]
          rw [hlead]
          set g : ℕ → FreeBosons 𝕜 L κ := fun j =>
            ((-1 : 𝕜) ^ j * genChoose ((-1 - (r : ℤ) : ℤ) : 𝕜) j) •
              (FreeBosons.aMode (κ := κ) i (-1 - ((r + j : ℕ) : ℤ))
                  (VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1 + j) f v) -
                (intSign 𝕜 (-1 - (r : ℤ)) * Parity.koszulSign 𝕜 Parity.even Parity.even) •
                  VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1 + (-1 - (r : ℤ)) - j) f
                    (FreeBosons.aMode (κ := κ) i (j : ℤ) v))
          have hsupp : ∃ M : ℕ, ∀ j, M ≤ j → g j = 0 := by
            obtain ⟨N₁, hN₁⟩ := VertexSuperAlgebra.truncation (𝕜 := 𝕜) f v
            obtain ⟨N₂, hN₂⟩ := FreeBosons.aMode_trunc (κ := κ) i v
            refine ⟨max (N₁ + 1) N₂, fun j hj => ?_⟩
            dsimp only [g]
            rw [hN₁ (-1 + j) (by omega), map_zero, hN₂ (j : ℤ) (by omega), map_zero,
              smul_zero, sub_self, smul_zero]
          obtain ⟨M, hM⟩ := hsupp
          have hsplit : finiteSum g = g 0 + ∑ j ∈ Finset.range M, g (j + 1) := by
            rw [finiteSum_eq_sum_range (N := M + 1) (fun j hj => hM j (by omega)),
              Finset.sum_range_succ', add_comm]
          rw [hsplit, FreeBosons.add_val]
          have hg0 : (g 0).val - MvPolynomial.X (i, r) * (f.val * v.val) =
              MvPolynomial.X (i, r) * ((VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1) f v).val -
                f.val * v.val) := by
            dsimp only [g]
            rw [pow_zero, genChoose_zero_right, mul_one, one_smul, Nat.cast_zero, add_zero,
              add_zero, FreeBosons.aMode_zero, LinearMap.zero_apply, map_zero, smul_zero,
              sub_zero, FreeBosons.aMode_neg_val]
            ring
          rw [show (g 0).val + (∑ j ∈ Finset.range M, g (j + 1)).val -
                MvPolynomial.X (i, r) * (f.val * v.val) =
              ((g 0).val - MvPolynomial.X (i, r) * (f.val * v.val)) +
                (∑ j ∈ Finset.range M, g (j + 1)).val by abel, hg0]
          intro m hm
          rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h0 | htail
          · rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ h0) with ⟨a, ha, b, hb, rfl⟩
            have ha1 : monoDeg a ≤ 1 := PolyDegLe_X (d := 1) (by omega) (i, r) a ha
            have hb2 := (ih f hf_deg d₂ v hv).2.2 b hb
            rw [monoDeg_add]; omega
          · rw [show (∑ j ∈ Finset.range M, g (j + 1)).val =
                ∑ j ∈ Finset.range M, (g (j + 1)).val from
              map_sum (FreeBosons.toPolyEquiv (L := L) (κ := κ)) _ _] at htail
            rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum htail) with ⟨j, _, hmj⟩
            dsimp only [g] at hmj
            rw [FreeBosons.smul_val, FreeBosons.sub_val,
              FreeBosons.smul_val] at hmj
            have hm' := MvPolynomial.support_smul hmj
            rw [sub_eq_add_neg] at hm'
            rcases Finset.mem_union.mp (MvPolynomial.support_add hm') with h1 | h2
            · have hdeg1 := haNeg_deg2 (r + (j + 1)) _
                ((ih f hf_deg d₂ v hv).2.1 (-1 + ((j + 1 : ℕ) : ℤ)) (by omega)) m h1
              omega
            · have hneg : m ∈ ((intSign 𝕜 (-1 - (r : ℤ)) *
                  Parity.koszulSign 𝕜 Parity.even Parity.even) •
                  (VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1 + (-1 - (r : ℤ)) - ((j + 1 : ℕ) : ℤ)) f
                    (FreeBosons.aMode (κ := κ) i ((j + 1 : ℕ) : ℤ) v)).val).support := by
                have hne := MvPolynomial.mem_support_iff.mp h2
                rw [MvPolynomial.coeff_neg] at hne
                exact MvPolynomial.mem_support_iff.mpr (fun h0 => hne (by rw [h0, neg_zero]))
              exact hterm2 _ (j + 1) m (MvPolynomial.support_smul hneg)
    intro u hu d₂ v hv
    have hu_sum : u = ∑ μ ∈ u.val.support,
        (⟨MvPolynomial.monomial μ (u.val.coeff μ)⟩ : FreeBosons 𝕜 L κ) := by
      apply FreeBosons.ext
      rw [show (∑ μ ∈ u.val.support,
            (⟨MvPolynomial.monomial μ (u.val.coeff μ)⟩ : FreeBosons 𝕜 L κ)).val =
          ∑ μ ∈ u.val.support, MvPolynomial.monomial μ (u.val.coeff μ) from
        map_sum (FreeBosons.toPolyEquiv (L := L) (κ := κ)) _ _]
      exact u.val.as_sum
    have hprod_sum : ∀ n : ℤ,
        (VertexSuperAlgebra.prod (𝕜 := 𝕜) n u v).val =
          ∑ μ ∈ u.val.support,
            (VertexSuperAlgebra.prod (𝕜 := 𝕜) n ⟨MvPolynomial.monomial μ (u.val.coeff μ)⟩ v).val := by
      intro n
      conv_lhs => rw [hu_sum]
      rw [map_sum, LinearMap.sum_apply]
      exact map_sum (FreeBosons.toPolyEquiv (L := L) (κ := κ)) _ _
    refine ⟨fun n => ?_, fun n hn => ?_, ?_⟩
    · rw [hprod_sum n]
      exact PolyDegLe_sum _ _ fun μ hμ => (hmon μ (u.val.coeff μ) (hu μ hμ) d₂ v hv).1 n
    · rw [hprod_sum n]
      intro m hm
      rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨μ, hμ, hmμ⟩
      exact (hmon μ (u.val.coeff μ) (hu μ hμ) d₂ v hv).2.1 n hn m hmμ
    · have hsub_eq : (VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1) u v).val - u.val * v.val =
          ∑ μ ∈ u.val.support,
            ((VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1) ⟨MvPolynomial.monomial μ (u.val.coeff μ)⟩ v).val -
              MvPolynomial.monomial μ (u.val.coeff μ) * v.val) := by
        rw [hprod_sum (-1), Finset.sum_sub_distrib, ← Finset.sum_mul, ← u.val.as_sum]
      rw [hsub_eq]
      intro m hm
      rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨μ, hμ, hmμ⟩
      exact (hmon μ (u.val.coeff μ) (hu μ hμ) d₂ v hv).2.2 m hmμ

/-- The leading term of the Miura field `U_s` of `L` bosons of level `α + 1` is the elementary symmetric polynomial
`e_s(x_{0,0}, …, x_{L-1,0})` in the creation modes `x_{i,0} = Jᵢ₍₋₁₎`: `U_s` has degree at most `s`, and the
difference `U_s - e_s` contains only terms of degree less than `s`. This holds for all `L` and `s` and for every
element `α` of a commutative `ℚ`-algebra. -/
theorem miuraU_top_deg {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] (α : 𝕜) (L s : ℕ) :
    PolyDegLe s (FreeBosons.miuraU α L s).val ∧
    ∀ m ∈ ((FreeBosons.miuraU α L s).val -
        MvPolynomial.rename (fun i : Fin L => (i, 0)) (MvPolynomial.esymm (Fin L) 𝕜 s)).support,
      monoDeg m + 1 ≤ s := by
  induction L generalizing s with
  | zero =>
    cases s with
    | zero =>
      simp only [FreeBosons.miuraU_zero_spin, FreeBosons.vac_val,
        MvPolynomial.esymm_zero, map_one, sub_self]
      exact ⟨PolyDegLe_one 0, fun m hm => by simp at hm⟩
    | succ s =>
      have h0 : MvPolynomial.esymm (Fin 0) 𝕜 (s + 1) = 0 := by
        rw [MvPolynomial.esymm, Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty]
      simp only [FreeBosons.miuraU_zero_rank, FreeBosons.zero_val, h0, map_zero,
        sub_self]
      exact ⟨PolyDegLe_zero _, fun m hm => by simp at hm⟩
  | succ L ih =>
    cases s with
    | zero =>
      simp only [FreeBosons.miuraU_zero_spin, FreeBosons.vac_val,
        MvPolynomial.esymm_zero, map_one, sub_self]
      exact ⟨PolyDegLe_one 0, fun m hm => by simp at hm⟩
    | succ s =>
      have hesymm_rec :
          MvPolynomial.rename (fun i : Fin (L + 1) => (i, 0)) (MvPolynomial.esymm (Fin (L + 1)) 𝕜 (s + 1)) =
            MvPolynomial.rename (fun p : Fin L × ℕ => (Fin.succ p.1, p.2))
              (MvPolynomial.rename (fun i : Fin L => (i, 0)) (MvPolynomial.esymm (Fin L) 𝕜 (s + 1))) +
            MvPolynomial.X ((0 : Fin (L + 1)), 0) *
              MvPolynomial.rename (fun p : Fin L × ℕ => (Fin.succ p.1, p.2))
                (MvPolynomial.rename (fun i : Fin L => (i, 0)) (MvPolynomial.esymm (Fin L) 𝕜 s)) := by
        rw [← FreeBosons.miuraU_zero_alpha_val (𝕜 := 𝕜) (L + 1) (s + 1),
          ← FreeBosons.miuraU_zero_alpha_val (𝕜 := 𝕜) L (s + 1),
          ← FreeBosons.miuraU_zero_alpha_val (𝕜 := 𝕜) L s,
          FreeBosons.miuraU_succ_succ, zero_smul, sub_zero,
          FreeBosons.add_val, FreeBosons.prod_J,
          show (-1 : ℤ) = -1 - ((0 : ℕ) : ℤ) by omega, FreeBosons.aMode_neg_val,
          FreeBosons.embedSucc_apply, FreeBosons.embedSucc_apply,
          FreeBosons.renameBosons_val, FreeBosons.renameBosons_val]
      rw [FreeBosons.miuraU_succ_succ, FreeBosons.sub_val,
        FreeBosons.add_val, FreeBosons.smul_val, FreeBosons.prod_J,
        show (-1 : ℤ) = -1 - ((0 : ℕ) : ℤ) by omega, FreeBosons.aMode_neg_val,
        FreeBosons.T_val, FreeBosons.embedSucc_apply,
        FreeBosons.embedSucc_apply, FreeBosons.renameBosons_val,
        FreeBosons.renameBosons_val]
      obtain ⟨hdeg1, htop1⟩ := ih (s + 1)
      obtain ⟨hdeg0, htop0⟩ := ih s
      have hdeg_all : PolyDegLe (s + 1)
          (MvPolynomial.rename (fun p : Fin L × ℕ => (Fin.succ p.1, p.2))
              (FreeBosons.miuraU α L (s + 1)).val +
            MvPolynomial.X ((0 : Fin (L + 1)), 0) *
              MvPolynomial.rename (fun p : Fin L × ℕ => (Fin.succ p.1, p.2))
                (FreeBosons.miuraU α L s).val -
            α • FreeBosons.T_poly (L + 1)
              (MvPolynomial.rename (fun p : Fin L × ℕ => (Fin.succ p.1, p.2))
                (FreeBosons.miuraU α L s).val)) := by
        refine PolyDegLe_sub (PolyDegLe_add (PolyDegLe_rename _ hdeg1) ?_) ?_
        · exact PolyDegLe_mono (by omega)
            (PolyDegLe_mul (PolyDegLe_X (d := 1) (by omega) _) (PolyDegLe_rename _ hdeg0))
        · exact PolyDegLe_smul _
            (PolyDegLe_mono (by omega) (PolyDegLe_T_poly (PolyDegLe_rename _ hdeg0)))
      refine ⟨hdeg_all, ?_⟩
      rw [hesymm_rec]
      have hrearr : ∀ A B C A' B' : MvPolynomial (Fin (L + 1) × ℕ) 𝕜,
          (A + B - C) - (A' + B') = (A - A') + (B - B') - C := fun _ _ _ _ _ => by abel
      rw [hrearr, ← map_sub, ← mul_sub, ← map_sub]
      have hle_diff : PolyDegLe s
          (MvPolynomial.rename (fun p : Fin L × ℕ => (Fin.succ p.1, p.2))
              ((FreeBosons.miuraU α L (s + 1)).val -
                MvPolynomial.rename (fun i : Fin L => (i, 0)) (MvPolynomial.esymm (Fin L) 𝕜 (s + 1))) +
            MvPolynomial.X ((0 : Fin (L + 1)), 0) *
              MvPolynomial.rename (fun p : Fin L × ℕ => (Fin.succ p.1, p.2))
                ((FreeBosons.miuraU α L s).val -
                  MvPolynomial.rename (fun i : Fin L => (i, 0)) (MvPolynomial.esymm (Fin L) 𝕜 s)) -
            α • FreeBosons.T_poly (L + 1)
              (MvPolynomial.rename (fun p : Fin L × ℕ => (Fin.succ p.1, p.2))
                (FreeBosons.miuraU α L s).val)) := by
        refine PolyDegLe_sub (PolyDegLe_add ?_ ?_) ?_
        · exact PolyDegLe_rename _ fun m hm => by have := htop1 m hm; omega
        · cases s with
          | zero =>
            have hsub0 : (FreeBosons.miuraU α L 0).val -
                MvPolynomial.rename (fun i : Fin L => (i, 0)) (MvPolynomial.esymm (Fin L) 𝕜 0) = 0 := by
              simp [FreeBosons.miuraU_zero_spin, FreeBosons.vac_val,
                MvPolynomial.esymm_zero]
            rw [hsub0, map_zero, mul_zero]; exact PolyDegLe_zero 0
          | succ s' =>
            exact PolyDegLe_mono (by omega)
              (PolyDegLe_mul (PolyDegLe_X (d := 1) (by omega) _)
                (PolyDegLe_rename (d := s') _ fun m hm => by have := htop0 m hm; omega))
        · exact PolyDegLe_smul _ (PolyDegLe_T_poly (PolyDegLe_rename _ hdeg0))
      intro m hm
      have := hle_diff m hm; omega

/-- The classical monomial `∏ (Tʳ e_{s+1})^{m(s, r)}` for a monomial `m`, a polynomial in the variables `x_{i,r}`,
`0 ≤ i < L`, `r ≥ 0`, over a commutative ring. Here `e_s` is the elementary symmetric polynomial in
`x_{0,0}, …, x_{L-1,0}`, and `T` is the derivation with `T x_{i,r} = (r+1) x_{i,r+1}` (`T_poly`). -/
def classicalPBW {𝕜 : Type*} [CommRing 𝕜] (L : ℕ) (m : WMonomial) :
    MvPolynomial (Fin L × ℕ) 𝕜 :=
  m.prod fun p k =>
    (((FreeBosons.T_poly (𝕜 := 𝕜) L)^[p.2])
      (MvPolynomial.rename (fun i : Fin L => (i, 0))
        (MvPolynomial.esymm (Fin L) 𝕜 (p.1 + 1)))) ^ k

/-- The classical monomial for `m` is homogeneous of degree `∑ m(s, r) (s + 1)` (`wMonPolyDeg m`). -/
theorem PolyDegEq_classicalPBW {𝕜 : Type*} [CommRing 𝕜] (L : ℕ) (m : WMonomial) :
    PolyDegEq (wMonPolyDeg m) (classicalPBW (𝕜 := 𝕜) L m) := by
  classical
  unfold classicalPBW wMonPolyDeg
  rw [Finsupp.prod, Finsupp.sum]
  induction m.support using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    intro μ hμ
    have h0 : μ = 0 := by
      by_contra hne
      have hc : (1 : MvPolynomial (Fin L × ℕ) 𝕜).coeff μ = 0 := by
        rw [MvPolynomial.coeff_one, ite_eq_right (Ne.symm hne)]
      exact MvPolynomial.mem_support_iff.mp hμ hc
    subst h0; exact monoDeg_zero
  | insert p s hp ih =>
    rw [Finset.prod_insert hp, Finset.sum_insert hp]
    refine PolyDegEq_mul ?_ ih
    exact PolyDegEq_pow (m p)
      (PolyDegEq_T_poly_iter p.2 (PolyDegEq_rename _ (PolyDegEq_esymm L (p.1 + 1))))

/-- **The leading term of a Miura monomial.** Let `U_m` be the Miura monomial of `m` in `L` bosons of level `α + 1`
(`evalMiuraPBW α L m`), and let `d = ∑ m(s, r) (s + 1)` (`wMonPolyDeg m`). Then

* `U_m` has degree at most `d`;
* the difference of `U_m` and the classical monomial `∏ (Tʳ e_{s+1})^{m(s, r)}` (`classicalPBW L m`) contains only
  terms of degree less than `d`;
* the homogeneous component of `U_m` of degree `d` is this classical monomial.

This holds for every `L` and every element `α` of a commutative `ℚ`-algebra. So the leading term does not depend on
`α`. -/
theorem evalMiuraPBW_top_deg {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] (α : 𝕜) (L : ℕ)
    (m : WMonomial) :
    PolyDegLe (wMonPolyDeg m) (evalMiuraPBW α L m).val ∧
    (∀ μ ∈ ((evalMiuraPBW α L m).val - classicalPBW (𝕜 := 𝕜) L m).support,
      monoDeg μ + 1 ≤ wMonPolyDeg m) ∧
    homogPart (wMonPolyDeg m) (evalMiuraPBW α L m).val = classicalPBW (𝕜 := 𝕜) L m := by
  have hfold : ∀ (l : List (ℕ × ℕ)),
      let d := (l.map fun p => p.1 + 1).sum
      let q := l.foldr
        (fun p acc =>
          VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1)
            (((FreeBosons.T (L := L) (κ := α + 1))^[p.2])
              (FreeBosons.miuraU α L (p.1 + 1))) acc)
        FreeBosons.vac
      let cl := (l.map fun p =>
        ((FreeBosons.T_poly (𝕜 := 𝕜) L)^[p.2])
          (MvPolynomial.rename (fun i : Fin L => (i, 0))
            (MvPolynomial.esymm (Fin L) 𝕜 (p.1 + 1)))).prod
      PolyDegLe d q.val ∧ ∀ μ ∈ (q.val - cl).support, monoDeg μ + 1 ≤ d := by
    intro l
    induction l with
    | nil =>
      simp only [List.map_nil, List.sum_nil, List.foldr_nil, List.prod_nil,
        FreeBosons.vac_val, sub_self]
      exact ⟨PolyDegLe_one 0, fun μ hμ => by simp at hμ⟩
    | cons p tl ih =>
      obtain ⟨hdeg_tl, htop_tl⟩ := ih
      set d_tl := (tl.map fun q => q.1 + 1).sum
      let acc := tl.foldr
        (fun q acc =>
          VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1)
            (((FreeBosons.T (L := L) (κ := α + 1))^[q.2])
              (FreeBosons.miuraU α L (q.1 + 1))) acc)
        FreeBosons.vac
      let cl_tl := (tl.map fun q =>
        ((FreeBosons.T_poly (𝕜 := 𝕜) L)^[q.2])
          (MvPolynomial.rename (fun i : Fin L => (i, 0))
            (MvPolynomial.esymm (Fin L) 𝕜 (q.1 + 1)))).prod
      let u := ((FreeBosons.T (L := L) (κ := α + 1))^[p.2])
        (FreeBosons.miuraU α L (p.1 + 1))
      let u_cl := ((FreeBosons.T_poly (𝕜 := 𝕜) L)^[p.2])
        (MvPolynomial.rename (fun i : Fin L => (i, 0))
          (MvPolynomial.esymm (Fin L) 𝕜 (p.1 + 1)))
      have hu_val : u.val = ((FreeBosons.T_poly (𝕜 := 𝕜) L)^[p.2])
          (FreeBosons.miuraU α L (p.1 + 1)).val := by
        dsimp only [u]
        induction p.2 with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            FreeBosons.T_val, ihk]
      obtain ⟨hmu_deg, hmu_top⟩ := miuraU_top_deg α L (p.1 + 1)
      have hu_deg : PolyDegLe (p.1 + 1) u.val := by
        rw [hu_val]; exact PolyDegLe_T_poly_iter p.2 hmu_deg
      have hu_cl_deg : PolyDegLe (p.1 + 1) u_cl :=
        fun μ hμ => le_of_eq (PolyDegEq_T_poly_iter p.2
          (PolyDegEq_rename _ (PolyDegEq_esymm L (p.1 + 1))) μ hμ)
      have hu_diff : PolyDegLe p.1 (u.val - u_cl) := by
        rw [hu_val]
        have hlin : ∀ r (A B : MvPolynomial (Fin L × ℕ) 𝕜),
            ((FreeBosons.T_poly (𝕜 := 𝕜) L)^[r]) A -
              ((FreeBosons.T_poly (𝕜 := 𝕜) L)^[r]) B =
            ((FreeBosons.T_poly (𝕜 := 𝕜) L)^[r]) (A - B) := by
          intro r A B
          induction r with
          | zero => rfl
          | succ r ihr =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
              Function.iterate_succ_apply', ← map_sub, ihr]
        rw [hlin]
        exact PolyDegLe_T_poly_iter p.2 fun μ hμ => by have := hmu_top μ hμ; omega
      obtain ⟨hprod_deg, _, hprod_top⟩ := prod_degLe_and_top (p.1 + 1) u hu_deg d_tl acc hdeg_tl
      refine ⟨hprod_deg (-1), ?_⟩
      change ∀ μ ∈ ((VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1) u acc).val - u_cl * cl_tl).support,
        monoDeg μ + 1 ≤ p.1 + 1 + d_tl
      have hdecomp :
          (VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1) u acc).val - u_cl * cl_tl =
            ((VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1) u acc).val - u.val * acc.val) +
            (u.val - u_cl) * acc.val + u_cl * (acc.val - cl_tl) := by ring
      rw [hdecomp]
      intro μ hμ
      rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with h12 | h3
      · rcases Finset.mem_union.mp (MvPolynomial.support_add h12) with h1 | h2
        · have := hprod_top μ h1; omega
        · have := PolyDegLe_mul hu_diff hdeg_tl μ h2; omega
      · cases hd_tl : d_tl with
        | zero =>
          have h0 : acc.val - cl_tl = 0 := by
            ext ν
            by_contra hne
            have hle := htop_tl ν (MvPolynomial.mem_support_iff.mpr hne)
            omega
          rw [h0, mul_zero] at h3; simp at h3
        | succ d' =>
          have hdiff_tl : PolyDegLe d' (acc.val - cl_tl) := fun ν hν => by
            have hle := htop_tl ν hν; omega
          have := PolyDegLe_mul hu_cl_deg hdiff_tl μ h3; omega
  obtain ⟨h1, h2⟩ := hfold (wMonList m)
  have hd : ((wMonList m).map fun p => p.1 + 1).sum = wMonPolyDeg m :=
    sum_map_wMonList m (fun p => p.1 + 1)
  have hcl : ((wMonList m).map fun p =>
      ((FreeBosons.T_poly (𝕜 := 𝕜) L)^[p.2])
        (MvPolynomial.rename (fun i : Fin L => (i, 0))
          (MvPolynomial.esymm (Fin L) 𝕜 (p.1 + 1)))).prod = classicalPBW (𝕜 := 𝕜) L m :=
    prod_map_wMonList m _
  rw [hd] at h1 h2
  rw [hcl] at h2
  refine ⟨h1, h2, ?_⟩
  have hdiff_zero : homogPart (wMonPolyDeg m) ((evalMiuraPBW α L m).val - classicalPBW (𝕜 := 𝕜) L m) = 0 := by
    ext μ
    rw [coeff_homogPart]
    by_cases hmd : monoDeg μ = wMonPolyDeg m
    · rw [ite_eq_left hmd]
      have h0 : ((evalMiuraPBW α L m).val - classicalPBW (𝕜 := 𝕜) L m).coeff μ = 0 := by
        by_contra hne
        have := h2 μ (MvPolynomial.mem_support_iff.mpr hne)
        omega
      simpa using h0
    · rw [ite_eq_right hmd]; simp
  have hadd : (evalMiuraPBW α L m).val =
      ((evalMiuraPBW α L m).val - classicalPBW (𝕜 := 𝕜) L m) + classicalPBW (𝕜 := 𝕜) L m := by abel
  conv_lhs => rw [hadd]
  rw [homogPart_add, hdiff_zero, zero_add, homogPart_eq_self_of_PolyDegEq (PolyDegEq_classicalPBW L m)]

end PolyDegFiltration

end W1Infinity.Fock
