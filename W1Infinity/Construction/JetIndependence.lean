module

public import VertexAlgebraTools.FreeBosons.Definition
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Algebraic independence of the jets of elementary symmetric functions

Let `x_{i,r}`, `0 ≤ i < L`, `r ≥ 0`, be variables over `ℚ` with the derivation `T x_{i,r} = (r+1) x_{i,r+1}`, and write
`x_i` for `x_{i,0}`. The *jets* of a polynomial `q` in `x_0, …, x_{L-1}` are the polynomials `Tʳ q`, `r ≥ 0`.

* `jet_esymm_algIndep`: the jets `Tʳ e_s`, `1 ≤ s ≤ L`, `r ≥ 0`, of the elementary symmetric polynomials `e_s` in the
  `x_i` are algebraically independent over `ℚ`. In other words, the homomorphism of algebras `jetEsymmHom L` with
  `x_{s,r} ↦ Tʳ e_{s+1}` is injective.

The proof uses the *jet order* of a polynomial, the largest `r` of a variable `x_{i,r}` in it. `JetLt N p` says that the
jet order of `p` is less than `N`.

* `T_poly_iter_rename_zero_top`: for `r ≥ 1` the jet `Tʳ q` is `r! ∑ᵢ (∂q/∂x_i) x_{i,r}` plus a polynomial of jet order
  less than `r`.
* `lagrange_inv_jacobian`: the matrix of the derivatives `∂e_s/∂x_i` has an inverse over the field of rational functions
  in the `x_i`. The inverse is found by Lagrange interpolation.

So over this field the jets `T^R e_s` can replace the variables `x_{i,R}`. An algebraic relation between the jets, with
the largest order `R`, is a polynomial in the `T^R e_s`, and its coefficients are relations of smaller order. The
theorem follows by induction on `R`. For `R = 0` it is the algebraic independence of the `e_s`.

The base field is `ℚ`. The consequence for free bosons over a commutative `ℚ`-algebra is in
`W1Infinity.Construction.FixedRank`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Fock

open VertexAlgebraTools

open scoped TensorProduct

section JetAlgIndep

/-- The condition that the jet order of the polynomial `p` is less than `N`: all variables `x_{i,r}` that occur in `p`
have `r < N`. For `N = 0` this means that `p` is constant. -/
def JetLt {L : ℕ} {R : Type*} [CommSemiring R] (N : ℕ) (p : MvPolynomial (Fin L × ℕ) R) : Prop :=
  ∀ v ∈ p.vars, v.2 < N

private theorem mem_vars_X_eq {σ R : Type*} [CommSemiring R] {x v : σ}
    (hv : v ∈ (MvPolynomial.X x : MvPolynomial σ R).vars) : v = x := by
  classical
  rcases (MvPolynomial.mem_vars_iff_mem_support v).mp hv with ⟨d, hd, hvd⟩
  have hdx : d = Finsupp.single x 1 := by
    by_contra hne
    have h0 : (MvPolynomial.X (R := R) x).coeff d = 0 := by
      rw [MvPolynomial.coeff_X, ite_eq_right (Ne.symm hne)]
    exact MvPolynomial.mem_support_iff.mp hd h0
  subst hdx
  have hne : (Finsupp.single x (1 : ℕ)) v ≠ 0 := Finsupp.mem_support_iff.mp hvd
  by_contra hvx
  exact hne (Finsupp.single_eq_of_ne hvx)

private theorem vars_prod_X_subset {σ R : Type*} [CommSemiring R] [DecidableEq σ] (u : Finset σ) :
    (∏ k ∈ u, (MvPolynomial.X k : MvPolynomial σ R)).vars ⊆ u := by
  induction u using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    intro x hx
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hx) with h1 | h2
    · exact (mem_vars_X_eq h1) ▸ Finset.mem_insert_self a s
    · exact Finset.mem_insert_of_mem (ih h2)

theorem JetLt_mono {L : ℕ} {R : Type*} [CommSemiring R] {N₁ N₂ : ℕ} (h : N₁ ≤ N₂)
    {p : MvPolynomial (Fin L × ℕ) R} (hp : JetLt N₁ p) : JetLt N₂ p :=
  fun v hv => lt_of_lt_of_le (hp v hv) h

theorem JetLt_zero {L : ℕ} {R : Type*} [CommSemiring R] (N : ℕ) :
    JetLt (L := L) N (0 : MvPolynomial (Fin L × ℕ) R) := fun _ hv => by simp at hv

theorem JetLt_C {L : ℕ} {R : Type*} [CommSemiring R] (N : ℕ) (c : R) :
    JetLt (L := L) N (MvPolynomial.C c) := fun _ hv => by simp at hv

theorem JetLt_X {L : ℕ} {R : Type*} [CommSemiring R] {N : ℕ} (i : Fin L) {r : ℕ} (hr : r < N) :
    JetLt N (MvPolynomial.X (R := R) (i, r)) := by
  intro v hv
  rw [mem_vars_X_eq hv]; exact hr

theorem JetLt_add {L : ℕ} {R : Type*} [CommSemiring R] {N : ℕ} {p q : MvPolynomial (Fin L × ℕ) R}
    (hp : JetLt N p) (hq : JetLt N q) : JetLt N (p + q) := by
  intro v hv
  rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset p q hv) with h | h
  · exact hp v h
  · exact hq v h

theorem JetLt_smul {L : ℕ} {R : Type*} [CommSemiring R] {N : ℕ} (c : R)
    {p : MvPolynomial (Fin L × ℕ) R} (hp : JetLt N p) : JetLt N (c • p) := by
  intro v hv
  rw [Algebra.smul_def] at hv
  rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hv) with h | h
  · simp at h
  · exact hp v h

theorem JetLt_mul {L : ℕ} {R : Type*} [CommSemiring R] {N : ℕ} {p q : MvPolynomial (Fin L × ℕ) R}
    (hp : JetLt N p) (hq : JetLt N q) : JetLt N (p * q) := by
  intro v hv
  rcases Finset.mem_union.mp (MvPolynomial.vars_mul p q hv) with h | h
  · exact hp v h
  · exact hq v h

theorem JetLt_sum {L : ℕ} {R ι : Type*} [CommSemiring R] {N : ℕ} (s : Finset ι)
    (f : ι → MvPolynomial (Fin L × ℕ) R) (hf : ∀ i ∈ s, JetLt N (f i)) :
    JetLt N (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using JetLt_zero N
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact JetLt_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem JetLt_rename_zero {L : ℕ} {R : Type*} [CommSemiring R] (q : MvPolynomial (Fin L) R) :
    JetLt 1 (MvPolynomial.rename (fun i : Fin L => (i, 0)) q) := by
  intro v hv
  rcases Finset.mem_image.mp (MvPolynomial.vars_rename _ q hv) with ⟨i, _, rfl⟩
  omega

private theorem JetLt_X_pow {L N : ℕ} (a : Fin L × ℕ) (ha : a.2 < N) (n : ℕ) :
    JetLt N ((MvPolynomial.X a : MvPolynomial (Fin L × ℕ) ℚ) ^ n) := by
  induction n with
  | zero => simpa using JetLt_C N (1 : ℚ)
  | succ n ih => rw [pow_succ]; exact JetLt_mul ih (JetLt_X a.1 ha)

private theorem JetLt_T_poly_X_pow {L N : ℕ} (a : Fin L × ℕ) (ha : a.2 < N) (n : ℕ) :
    JetLt (N + 1) (FreeBosons.T_poly (𝕜 := ℚ) L
      ((MvPolynomial.X a : MvPolynomial (Fin L × ℕ) ℚ) ^ n)) := by
  induction n with
  | zero => simp [FreeBosons.T_poly_one, JetLt_zero]
  | succ n ihn =>
    rw [pow_succ, FreeBosons.T_poly_mul]
    refine JetLt_add (JetLt_mul ihn (JetLt_X a.1 (by omega))) ?_
    rcases a with ⟨i, r⟩
    rw [FreeBosons.T_poly_X]
    exact JetLt_mul (JetLt_X_pow (i, r) (by omega) n) (JetLt_smul _ (JetLt_X i (by omega)))

private theorem JetLt_T_poly_monomial {L N : ℕ} (μ : (Fin L × ℕ) →₀ ℕ) (c : ℚ)
    (hμ : ∀ x ∈ μ.support, x.2 < N) :
    JetLt (N + 1) (FreeBosons.T_poly (𝕜 := ℚ) L (MvPolynomial.monomial μ c)) := by
  revert c
  induction μ using Finsupp.induction with
  | zero =>
    intro c
    rw [MvPolynomial.monomial_zero', FreeBosons.T_poly_C]
    exact JetLt_zero _
  | single_add a k ν ha hk ih =>
    intro c
    have ha_lt : a.2 < N := hμ a (by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.notMem_support_iff.mp ha, add_zero]; exact hk)
    have hν_lt : ∀ x ∈ ν.support, x.2 < N := fun x hx => hμ x (by
      have hne : x ≠ a := fun h => ha (h ▸ hx)
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne hne, zero_add]
      exact Finsupp.mem_support_iff.mp hx)
    have hsplit : MvPolynomial.monomial (Finsupp.single a k + ν) c =
        (MvPolynomial.X a) ^ k * MvPolynomial.monomial ν c := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hsplit, FreeBosons.T_poly_mul]
    have hmon_jet : JetLt (N + 1) (MvPolynomial.monomial ν c) := by
      intro v hv
      rcases (MvPolynomial.mem_vars_iff_mem_support v).mp hv with ⟨w, hw, hvw⟩
      have hweq : w = ν := by
        by_contra hne
        have h0 : (MvPolynomial.monomial ν c).coeff w = 0 := by
          rw [MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm hne)]
        exact MvPolynomial.mem_support_iff.mp hw h0
      subst hweq
      exact lt_trans (hν_lt v hvw) (Nat.lt_succ_self N)
    exact JetLt_add (JetLt_mul (JetLt_T_poly_X_pow a ha_lt k) hmon_jet)
      (JetLt_mul (JetLt_X_pow a (by omega) k) (ih hν_lt c))

/-- The derivation `T` with `T x_{i,r} = (r+1) x_{i,r+1}` raises the jet order at most by one: if all variables
`x_{i,r}` in `p` have `r < N`, then all variables `x_{i,r}` in `T p` have `r < N + 1`. -/
theorem JetLt_T_poly {L : ℕ} {N : ℕ} {p : MvPolynomial (Fin L × ℕ) ℚ} (hp : JetLt N p) :
    JetLt (N + 1) (FreeBosons.T_poly (𝕜 := ℚ) L p) := by
  classical
  rw [p.as_sum, map_sum]
  refine JetLt_sum p.support _ fun m hm =>
    JetLt_T_poly_monomial m (p.coeff m) fun x hx =>
      hp x ((MvPolynomial.mem_vars_iff_mem_support x).mpr ⟨m, hm, hx⟩)

/-- The first jet of a polynomial `q` in the variables `x_i = x_{i,0}` over `ℚ`: `T q = ∑ᵢ (∂q/∂x_i) x_{i,1}`, where `T`
is the derivation with `T x_{i,r} = (r+1) x_{i,r+1}`. -/
theorem T_poly_rename_zero {L : ℕ} (q : MvPolynomial (Fin L) ℚ) :
    FreeBosons.T_poly (𝕜 := ℚ) L (MvPolynomial.rename (fun i : Fin L => (i, 0)) q) =
      ∑ i : Fin L, MvPolynomial.rename (fun j : Fin L => (j, 0)) (MvPolynomial.pderiv i q) *
        MvPolynomial.X (i, 1) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [FreeBosons.T_poly_C]
  | add f g hf hg =>
    simp only [map_add, hf, hg, add_mul, Finset.sum_add_distrib]
  | mul_X f k hf =>
    simp only [map_mul, MvPolynomial.rename_X, FreeBosons.T_poly_mul,
      FreeBosons.T_poly_X, hf, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
      Pi.single_apply, map_add, Finset.sum_mul, add_mul, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => by ring
    · rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik
        rw [ite_eq_right (Ne.symm hik), map_zero, mul_zero, zero_mul]
      · intro hk; exact absurd (Finset.mem_univ k) hk

/-- The variables of the highest order in the jets of a polynomial `q` in the variables `x_i = x_{i,0}` over `ℚ`. Let
`T` be the derivation with `T x_{i,r} = (r+1) x_{i,r+1}`. For every `r ≥ 1`

`Tʳ q = r! ∑ᵢ (∂q/∂x_i) x_{i,r} + g`,

where the polynomial `g` contains only variables `x_{i,k}` with `k < r`. -/
theorem T_poly_iter_rename_zero_top {L : ℕ} (q : MvPolynomial (Fin L) ℚ) :
    ∀ r : ℕ, 1 ≤ r →
      ∃ g : MvPolynomial (Fin L × ℕ) ℚ, JetLt r g ∧
        ((FreeBosons.T_poly (𝕜 := ℚ) L)^[r])
          (MvPolynomial.rename (fun i : Fin L => (i, 0)) q) =
        (r.factorial : ℚ) • (∑ i : Fin L,
          MvPolynomial.rename (fun j : Fin L => (j, 0)) (MvPolynomial.pderiv i q) *
            MvPolynomial.X (i, r)) + g := by
  intro r hr
  induction r with
  | zero => omega
  | succ r' ih =>
    cases r' with
    | zero =>
      refine ⟨0, JetLt_zero 1, ?_⟩
      simp [T_poly_rename_zero]
    | succ r'' =>
      obtain ⟨g, hg_jet, hg_eq⟩ := ih (by omega)
      let g' : MvPolynomial (Fin L × ℕ) ℚ :=
        ((r'' + 1).factorial : ℚ) • (∑ i : Fin L,
          FreeBosons.T_poly (𝕜 := ℚ) L
            (MvPolynomial.rename (fun j : Fin L => (j, 0)) (MvPolynomial.pderiv i q)) *
            MvPolynomial.X (i, r'' + 1)) +
        FreeBosons.T_poly (𝕜 := ℚ) L g
      have hg'_jet : JetLt (r'' + 2) g' := by
        refine JetLt_add (JetLt_smul _ (JetLt_sum Finset.univ _ fun i _ => ?_))
          (JetLt_T_poly hg_jet)
        refine JetLt_mul ?_ (JetLt_X i (by omega))
        exact JetLt_mono (by omega) (JetLt_T_poly (JetLt_rename_zero _))
      refine ⟨g', hg'_jet, ?_⟩
      rw [Function.iterate_succ_apply', hg_eq, map_add, map_smul, map_sum]
      have hterm : ∀ i : Fin L,
          FreeBosons.T_poly (𝕜 := ℚ) L
            (MvPolynomial.rename (fun j : Fin L => (j, 0)) (MvPolynomial.pderiv i q) *
              MvPolynomial.X (i, r'' + 1)) =
          FreeBosons.T_poly (𝕜 := ℚ) L
            (MvPolynomial.rename (fun j : Fin L => (j, 0)) (MvPolynomial.pderiv i q)) *
              MvPolynomial.X (i, r'' + 1) +
          ((r'' + 2 : ℕ) : ℚ) •
            (MvPolynomial.rename (fun j : Fin L => (j, 0)) (MvPolynomial.pderiv i q) *
              MvPolynomial.X (i, r'' + 2)) := by
        intro i
        rw [FreeBosons.T_poly_mul, FreeBosons.T_poly_X, mul_smul_comm]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum, smul_add, smul_smul]
      have hfac : ((r'' + 1).factorial : ℚ) * ((r'' + 2 : ℕ) : ℚ) =
          ((r'' + 1 + 1).factorial : ℚ) := by
        rw [Nat.factorial_succ (r'' + 1), Nat.cast_mul, mul_comm]
      rw [hfac]
      dsimp only [g']; abel

/-- The partial derivative of the elementary symmetric polynomial `e_{s+1}` in `x_0, …, x_{L-1}` with respect to `x_i`
is the elementary symmetric polynomial `e_s` in the other variables, that is, the sum of all products of `s`
different variables among them. -/
theorem pderiv_esymm_eq {L : ℕ} (i : Fin L) (s : ℕ) :
    MvPolynomial.pderiv i (MvPolynomial.esymm (Fin L) ℚ (s + 1)) =
      ∑ t ∈ (Finset.univ.erase i).powersetCard s, ∏ k ∈ t, MvPolynomial.X k := by
  rw [MvPolynomial.esymm, map_sum]
  let P := (Finset.univ : Finset (Fin L)).powersetCard (s + 1)
  rw [← Finset.sum_filter_add_sum_filter_not P (fun t => i ∈ t)]
  have hnot : ∑ t ∈ P.filter (fun t => i ∉ t),
      MvPolynomial.pderiv i (∏ k ∈ t, (MvPolynomial.X k : MvPolynomial (Fin L) ℚ)) = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    have hit : i ∉ t := (Finset.mem_filter.mp ht).2
    exact MvPolynomial.pderiv_eq_zero_of_notMem_vars fun hv => hit (vars_prod_X_subset t hv)
  rw [hnot, add_zero]
  refine Finset.sum_nbij (fun t => t.erase i) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [P, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at ht
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.erase_subset_erase i (Finset.subset_univ t), ?_⟩
    rw [Finset.card_erase_of_mem ht.2, ht.1]; omega
  · intro a ha b hb hab
    simp only [P, Finset.mem_coe, Finset.mem_filter] at ha hb
    have h1 := congrArg (insert i) hab
    simpa [Finset.insert_erase ha.2, Finset.insert_erase hb.2] using h1
  · intro u hu
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hu
    have hi_not : i ∉ u := fun h => (Finset.notMem_erase i Finset.univ) (hu.1 h)
    refine ⟨insert i u, ?_, Finset.erase_insert hi_not⟩
    simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      Finset.card_insert_of_notMem hi_not, hu.2, Finset.mem_insert_self, and_self]
  · intro t ht
    have hit : i ∈ t := (Finset.mem_filter.mp ht).2
    rw [← Finset.mul_prod_erase t _ hit, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self,
      one_mul]
    have hzero : MvPolynomial.pderiv i (∏ k ∈ t.erase i, (MvPolynomial.X k : MvPolynomial (Fin L) ℚ)) = 0 :=
      MvPolynomial.pderiv_eq_zero_of_notMem_vars fun hv =>
        Finset.notMem_erase i t (vars_prod_X_subset (t.erase i) hv)
    rw [hzero, mul_zero, add_zero]

/-- The coefficients of a product of linear polynomials over a commutative ring. Let `S` be a finite set and `f(k)` an
element of the ring for every `k ∈ S`. For `j ≤ |S|` the coefficient of `X^{|S|-j}` in `∏_{k ∈ S} (X + f(k))` is the
`j`-th elementary symmetric polynomial in the elements `f(k)`. -/
theorem coeff_prod_X_add_C {ι R : Type*} [CommRing R] [DecidableEq ι]
    (S : Finset ι) (f : ι → R) :
    ∀ j ≤ S.card,
      (∏ k ∈ S, (Polynomial.X + Polynomial.C (f k))).coeff (S.card - j) =
        ∑ t ∈ S.powersetCard j, ∏ k ∈ t, f k := by
  induction S using Finset.induction_on with
  | empty =>
    intro j hj
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0; simp
  | insert a S ha ih =>
    intro j hj
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_mul,
      Polynomial.coeff_add, Polynomial.coeff_C_mul]
    cases j with
    | zero =>
      simp only [Nat.sub_zero, Polynomial.coeff_X_mul, Finset.powersetCard_zero,
        Finset.sum_singleton, Finset.prod_empty]
      have hgt : (∏ k ∈ S, (Polynomial.X + Polynomial.C (f k))).natDegree < S.card + 1 := by
        have hle : (∏ k ∈ S, (Polynomial.X + Polynomial.C (f k))).natDegree ≤ S.card := by
          have hterm : ∀ k ∈ S, (Polynomial.X + Polynomial.C (f k)).natDegree ≤ 1 := fun k _ =>
            le_trans (Polynomial.natDegree_add_le _ _)
              (max_le Polynomial.natDegree_X_le (by simp))
          calc (∏ k ∈ S, (Polynomial.X + Polynomial.C (f k))).natDegree
              ≤ ∑ k ∈ S, (Polynomial.X + Polynomial.C (f k)).natDegree := Polynomial.natDegree_prod_le S _
            _ ≤ ∑ _k ∈ S, (1 : ℕ) :=
                Finset.sum_le_sum (f := fun k => (Polynomial.X + Polynomial.C (f k)).natDegree) hterm
            _ = S.card := by simp
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero, add_zero]
      simpa using ih 0 (Nat.zero_le _)
    | succ j' =>
      rw [Nat.add_sub_add_right]
      rw [← Finset.sum_filter_add_sum_filter_not ((insert a S).powersetCard (j' + 1)) (fun t => a ∉ t)]
      congr 1
      · by_cases hjs : j' + 1 ≤ S.card
        · have hpos : S.card - j' = (S.card - (j' + 1)) + 1 := by omega
          rw [hpos, Polynomial.coeff_X_mul, ih (j' + 1) hjs]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext t
          simp only [Finset.mem_powersetCard, Finset.mem_filter]
          constructor
          · intro ⟨htS, htc⟩
            exact ⟨⟨Finset.Subset.trans htS (Finset.subset_insert a S), htc⟩, fun h => ha (htS h)⟩
          · intro ⟨⟨htS, htc⟩, hna⟩
            exact ⟨fun x hx => (Finset.mem_insert.mp (htS hx)).resolve_left (fun h => hna (h ▸ hx)), htc⟩
        · have hge : S.card = j' := by
            rw [Finset.card_insert_of_notMem ha] at hj; omega
          rw [hge, Nat.sub_self, Polynomial.coeff_X_mul_zero]
          symm
          refine Finset.sum_eq_zero fun t ht => ?_
          simp only [Finset.mem_filter, Finset.mem_powersetCard] at ht
          have hsub : t ⊆ S := fun x hx => (Finset.mem_insert.mp (ht.1.1 hx)).resolve_left (fun h => ht.2 (h ▸ hx))
          have hcard := Finset.card_le_card hsub
          omega
      · rw [ih j' (by rw [Finset.card_insert_of_notMem ha] at hj; omega), Finset.mul_sum]
        refine Finset.sum_nbij (fun t => insert a t) ?_ ?_ ?_ ?_
        · intro t ht
          rw [Finset.mem_powersetCard] at ht
          have hna : a ∉ t := fun h => ha (ht.1 h)
          simp only [Finset.mem_filter, Finset.mem_powersetCard, not_not,
            Finset.insert_subset_insert a ht.1, Finset.card_insert_of_notMem hna, ht.2,
            Finset.mem_insert_self, and_self]
        · intro u hu v hv huv
          rw [Finset.mem_coe, Finset.mem_powersetCard] at hu hv
          have hu' : a ∉ u := fun h => ha (hu.1 h)
          have hv' : a ∉ v := fun h => ha (hv.1 h)
          have he := congrArg (fun s => s.erase a) huv
          simpa [Finset.erase_insert hu', Finset.erase_insert hv'] using he
        · intro t ht
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, not_not] at ht
          refine ⟨t.erase a, ?_, Finset.insert_erase ht.2⟩
          rw [Finset.mem_coe, Finset.mem_powersetCard]
          refine ⟨fun x hx => (Finset.mem_insert.mp (ht.1.1 (Finset.mem_of_mem_erase hx))).resolve_left
              (Finset.ne_of_mem_erase hx), ?_⟩
          rw [Finset.card_erase_of_mem ht.2, ht.1.2]; omega
        · intro t ht
          rw [Finset.mem_powersetCard] at ht
          rw [Finset.prod_insert (fun h => ha (ht.1 h))]

/-- The matrix of the partial derivatives `∂e_{s+1}/∂x_i`, `0 ≤ s, i < L`, of the elementary symmetric polynomials in
`x_0, …, x_{L-1}` has an inverse over the field of the rational functions in these variables over `ℚ`: there is a
matrix `N` with `∑ᵢ (∂e_{s+1}/∂x_i) N_{i,m} = δ_{s,m}`. The proof finds it by Lagrange interpolation. -/
theorem lagrange_inv_jacobian (L : ℕ) :
    ∃ invJ : Fin L → Fin L → FractionRing (MvPolynomial (Fin L) ℚ),
      ∀ s m : Fin L,
        ∑ i : Fin L,
          algebraMap (MvPolynomial (Fin L) ℚ) (FractionRing (MvPolynomial (Fin L) ℚ))
            (MvPolynomial.pderiv i (MvPolynomial.esymm (Fin L) ℚ (s.1 + 1))) *
          invJ i m =
        if s = m then 1 else 0 := by
  let K := FractionRing (MvPolynomial (Fin L) ℚ)
  let ι : MvPolynomial (Fin L) ℚ →+* K := algebraMap _ K
  have hι_inj : Function.Injective ι := IsFractionRing.injective _ _
  let xK : Fin L → K := fun i => ι (MvPolynomial.X i)
  let prodOther (i : Fin L) : Polynomial K :=
    ∏ k ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C (xK k))
  have hdenom_ne : ∀ i : Fin L, (prodOther i).eval (-xK i) ≠ 0 := by
    intro i
    simp only [prodOther, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C]
    rw [Finset.prod_ne_zero_iff]
    intro k hk hzero
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    have heq : xK k = xK i := by
      have h1 : -xK i + xK k = 0 := hzero
      calc xK k = (-xK i + xK k) + xK i := by ring
        _ = xK i := by rw [h1, zero_add]
    exact hki (MvPolynomial.X_injective (hι_inj heq))
  let invJ : Fin L → Fin L → K := fun i m =>
    ((-xK i) ^ (L - 1 - m.1)) * ((prodOther i).eval (-xK i))⁻¹
  refine ⟨invJ, fun s m => ?_⟩
  let H : Polynomial K :=
    (∑ i : Fin L, Polynomial.C (invJ i m) * prodOther i) - Polynomial.X ^ (L - 1 - m.1)
  have hdeg_other : ∀ i : Fin L, (prodOther i).natDegree ≤ L - 1 := by
    intro i
    have hterm : ∀ k ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C (xK k)).natDegree ≤ 1 :=
      fun k _ => le_trans (Polynomial.natDegree_add_le _ _)
        (max_le Polynomial.natDegree_X_le (by simp))
    calc (prodOther i).natDegree
        ≤ ∑ k ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C (xK k)).natDegree :=
          Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _k ∈ Finset.univ.erase i, (1 : ℕ) :=
          Finset.sum_le_sum (f := fun k => (Polynomial.X + Polynomial.C (xK k)).natDegree) hterm
      _ = L - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
  have hdegH : H.natDegree < L := by
    have hsum : (∑ i : Fin L, Polynomial.C (invJ i m) * prodOther i).natDegree ≤ L - 1 := by
      refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun i _ => ?_⟩
      exact le_trans (Polynomial.natDegree_C_mul_le (invJ i m) (prodOther i)) (hdeg_other i)
    have hXpow : (Polynomial.X ^ (L - 1 - m.1) : Polynomial K).natDegree ≤ L - 1 := by
      rw [Polynomial.natDegree_X_pow]; omega
    have hHle : H.natDegree ≤ L - 1 :=
      le_trans (Polynomial.natDegree_sub_le _ _) (max_le hsum hXpow)
    have hLpos : 0 < L := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 s)
    omega
  have hevalH : ∀ j : Fin L, H.eval (-xK j) = 0 := by
    intro j
    change Polynomial.evalRingHom (-xK j) H = 0
    simp only [H, map_sub, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X]
    rw [Finset.sum_eq_single j]
    · dsimp only [invJ]
      rw [mul_assoc, inv_mul_cancel₀ (hdenom_ne j), mul_one, sub_self]
    · intro i _ hij
      have h0 : (prodOther i).eval (-xK j) = 0 := by
        simp only [prodOther, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_C]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩) (by ring)
      rw [h0, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hneg_inj : Function.Injective (fun j : Fin L => -xK j) := fun a b hab =>
    MvPolynomial.X_injective (hι_inj (neg_inj.mp hab))
  have hH0 : H = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero H hneg_inj hevalH
      (by simpa [Fintype.card_fin] using hdegH)
  have hcoeff := congrArg (Polynomial.lcoeff K (L - 1 - s.1)) hH0
  simp only [H, map_zero, map_sub, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow] at hcoeff
  have hcoeff_other : ∀ i : Fin L,
      (prodOther i).coeff (L - 1 - s.1) =
        ι (MvPolynomial.pderiv i (MvPolynomial.esymm (Fin L) ℚ (s.1 + 1))) := by
    intro i
    have hcard : (Finset.univ.erase i).card = L - 1 := by
      simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
    have hc := coeff_prod_X_add_C (Finset.univ.erase i) xK s.1 (by rw [hcard]; omega)
    rw [hcard] at hc
    rw [hc, pderiv_esymm_eq i s.1, map_sum]
    refine Finset.sum_congr rfl fun t _ => by rw [map_prod]
  have hsum_eq :
      ∑ i : Fin L, ι (MvPolynomial.pderiv i (MvPolynomial.esymm (Fin L) ℚ (s.1 + 1))) * invJ i m =
        if L - 1 - s.1 = L - 1 - m.1 then 1 else 0 := by
    have h1 := sub_eq_zero.mp hcoeff
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => by rw [hcoeff_other i, mul_comm]
  rw [hsum_eq]
  have hiff : (L - 1 - s.1 = L - 1 - m.1) ↔ s = m := by
    constructor
    · intro h; exact Fin.ext (by omega)
    · rintro rfl; rfl
  by_cases hsm : s = m
  · rw [ite_eq_left hsm, ite_eq_left (hiff.mpr hsm)]
  · rw [ite_eq_right hsm, ite_eq_right (fun h => hsm (hiff.mp h))]

/-- The homomorphism of `ℚ`-algebras from the polynomials in the variables `x_{s,r}`, `0 ≤ s < L`, `r ≥ 0`, to
polynomials in the same variables that takes `x_{s,r}` to the jet `Tʳ e_{s+1}`. Here `e_{s+1}` is the elementary
symmetric polynomial in `x_{0,0}, …, x_{L-1,0}`, and `T` is the derivation with `T x_{i,r} = (r+1) x_{i,r+1}`. -/
def jetEsymmHom (L : ℕ) : MvPolynomial (Fin L × ℕ) ℚ →ₐ[ℚ] MvPolynomial (Fin L × ℕ) ℚ :=
  MvPolynomial.aeval fun p : Fin L × ℕ =>
    ((FreeBosons.T_poly (𝕜 := ℚ) L)^[p.2])
      (MvPolynomial.rename (fun i : Fin L => (i, 0))
        (MvPolynomial.esymm (Fin L) ℚ (p.1.1 + 1)))

/-- **Algebraic independence of the jets.** Let `e_1, …, e_L` be the elementary symmetric polynomials in the variables
`x_{0,0}, …, x_{L-1,0}`, and let `T` be the derivation with `T x_{i,r} = (r+1) x_{i,r+1}`. The jets `Tʳ e_s`,
`1 ≤ s ≤ L`, `r ≥ 0`, are algebraically independent over `ℚ`. In other words, the homomorphism `jetEsymmHom L` is
injective. -/
theorem jet_esymm_algIndep (L : ℕ) : Function.Injective (jetEsymmHom L) := by
  have hker : ∀ (R : ℕ) (Q : MvPolynomial (Fin L × ℕ) ℚ),
      JetLt R Q → jetEsymmHom L Q = 0 → Q = 0 := by
    intro R
    induction R with
    | zero =>
      intro Q hQ h0
      have hQ_C : Q = MvPolynomial.C (Q.coeff 0) := by
        ext m
        by_cases hm0 : m = 0
        · subst hm0; simp
        · rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hm0)]
          by_contra hne
          obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hm0
          have hvlt := hQ v ((MvPolynomial.mem_vars_iff_mem_support v).mpr
            ⟨m, MvPolynomial.mem_support_iff.mpr hne, hv⟩)
          omega
      rw [hQ_C] at h0 ⊢
      have hc : (MvPolynomial.C (Q.coeff 0) : MvPolynomial (Fin L × ℕ) ℚ) = 0 := by
        simpa [jetEsymmHom] using h0
      exact hc
    | succ R ih =>
      cases R with
      | zero =>
        intro Q hQ h0
        let Q₀ : MvPolynomial (Fin L) ℚ := MvPolynomial.aeval (fun p : Fin L × ℕ => MvPolynomial.X p.1) Q
        have hQ_eq : Q = MvPolynomial.rename (fun i : Fin L => (i, 0)) Q₀ := by
          let f : MvPolynomial (Fin L × ℕ) ℚ →ₐ[ℚ] MvPolynomial (Fin L × ℕ) ℚ :=
            (MvPolynomial.rename (fun i : Fin L => (i, 0))).comp
              (MvPolynomial.aeval fun p : Fin L × ℕ => MvPolynomial.X p.1)
          have hvars : ∀ v ∈ Q.vars, f (MvPolynomial.X v) = MvPolynomial.X v := by
            intro ⟨i, r⟩ hv
            have hr0 : r = 0 := by have := hQ (i, r) hv; omega
            subst hr0; simp [f]
          have hfQ : f Q = Q := by
            classical
            conv_lhs => rw [Q.as_sum]
            rw [map_sum]
            conv_rhs => rw [Q.as_sum]
            refine Finset.sum_congr rfl fun m hm => ?_
            rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
              Finsupp.prod, map_prod]
            congr 1
            refine Finset.prod_congr rfl fun v hv => ?_
            rw [map_pow, hvars v ((MvPolynomial.mem_vars_iff_mem_support v).mpr ⟨m, hm, hv⟩)]
          exact hfQ.symm
        rw [hQ_eq] at h0 ⊢
        have hcomp : jetEsymmHom L (MvPolynomial.rename (fun i : Fin L => (i, 0)) Q₀) =
            MvPolynomial.rename (fun i : Fin L => (i, 0))
              ((MvPolynomial.esymmAlgHom (Fin L) ℚ L Q₀).val) := by
          have h : (jetEsymmHom L).comp (MvPolynomial.rename (fun i : Fin L => (i, 0))) =
              (MvPolynomial.rename (fun i : Fin L => (i, 0))).comp
                ((Subalgebra.val _).comp (MvPolynomial.esymmAlgHom (Fin L) ℚ L)) := by
            apply MvPolynomial.algHom_ext; intro i
            simp [jetEsymmHom, MvPolynomial.esymmAlgHom]
          exact AlgHom.congr_fun h Q₀
        rw [hcomp] at h0
        have hren_inj : Function.Injective
            (MvPolynomial.rename (R := ℚ) (fun i : Fin L => (i, 0))) :=
          MvPolynomial.rename_injective _ (fun a b h => (Prod.mk.inj h).1)
        have hes0 : MvPolynomial.esymmAlgHom (Fin L) ℚ L Q₀ = 0 := by
          apply Subtype.ext
          exact hren_inj (by simpa using h0)
        have hQ0 : Q₀ = 0 :=
          MvPolynomial.esymmAlgHom_injective (σ := Fin L) (n := L) ℚ (by simp)
            (by simpa using hes0)
        rw [hQ0, map_zero]
      | succ R' =>
        intro Q hQ h0
        let R := R' + 1
        let K := FractionRing (MvPolynomial (Fin L) ℚ)
        let ι : MvPolynomial (Fin L) ℚ →+* K := algebraMap _ K
        have hι_inj : Function.Injective ι := IsFractionRing.injective _ _
        let A := MvPolynomial (Fin L × ℕ) K
        let embedK : MvPolynomial (Fin L × ℕ) ℚ →ₐ[ℚ] A :=
          MvPolynomial.aeval fun p : Fin L × ℕ =>
            if p.2 = 0 then MvPolynomial.C (ι (MvPolynomial.X p.1))
            else MvPolynomial.X p
        have hembedK_inj : Function.Injective embedK := by
          let splitEquiv : (Fin L × ℕ) ≃ (Fin L × ℕ) ⊕ Fin L :=
            { toFun := fun p => match p.2 with
                | 0 => Sum.inr p.1
                | r + 1 => Sum.inl (p.1, r)
              invFun := fun s => match s with
                | Sum.inr i => (i, 0)
                | Sum.inl p => (p.1, p.2 + 1)
              left_inv := fun ⟨i, r⟩ => by cases r <;> rfl
              right_inv := fun s => by rcases s with ⟨i, r⟩ | i <;> rfl }
          let e1 : MvPolynomial (Fin L × ℕ) ℚ ≃ₐ[ℚ]
              MvPolynomial (Fin L × ℕ) (MvPolynomial (Fin L) ℚ) :=
            (MvPolynomial.renameEquiv ℚ splitEquiv).trans (MvPolynomial.sumAlgEquiv ℚ _ _)
          let shiftR : MvPolynomial (Fin L × ℕ) K →ₐ[K] A :=
            MvPolynomial.rename (fun p : Fin L × ℕ => (p.1, p.2 + 1))
          have hfact : ∀ p : MvPolynomial (Fin L × ℕ) ℚ,
              embedK p = shiftR (MvPolynomial.map ι (e1 p)) := by
            let mapι : MvPolynomial (Fin L × ℕ) (MvPolynomial (Fin L) ℚ) →ₐ[ℚ]
                MvPolynomial (Fin L × ℕ) K :=
              MvPolynomial.mapAlgHom (R := ℚ) (IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin L) ℚ) K)
            let rhs : MvPolynomial (Fin L × ℕ) ℚ →ₐ[ℚ] A :=
              (shiftR.restrictScalars ℚ).comp (mapι.comp e1.toAlgHom)
            have heq : embedK = rhs := by
              apply MvPolynomial.algHom_ext; rintro ⟨i, r⟩
              cases r with
              | zero =>
                change embedK (MvPolynomial.X (i, 0)) =
                  shiftR (MvPolynomial.map ι (MvPolynomial.sumAlgEquiv ℚ _ _
                    (MvPolynomial.rename splitEquiv (MvPolynomial.X (i, 0)))))
                rw [MvPolynomial.rename_X]
                change embedK (MvPolynomial.X (i, 0)) =
                  shiftR (MvPolynomial.map ι (MvPolynomial.sumAlgEquiv ℚ _ _ (MvPolynomial.X (Sum.inr i))))
                rw [MvPolynomial.sumAlgEquiv_X_inr, MvPolynomial.map_C]
                simp [embedK, shiftR]
              | succ r' =>
                change embedK (MvPolynomial.X (i, r' + 1)) =
                  shiftR (MvPolynomial.map ι (MvPolynomial.sumAlgEquiv ℚ _ _
                    (MvPolynomial.rename splitEquiv (MvPolynomial.X (i, r' + 1)))))
                rw [MvPolynomial.rename_X]
                change embedK (MvPolynomial.X (i, r' + 1)) =
                  shiftR (MvPolynomial.map ι (MvPolynomial.sumAlgEquiv ℚ _ _ (MvPolynomial.X (Sum.inl (i, r')))))
                rw [MvPolynomial.sumAlgEquiv_X_inl, MvPolynomial.map_X]
                have hsh : shiftR (MvPolynomial.X (i, r')) = MvPolynomial.X (i, r' + 1) :=
                  MvPolynomial.rename_X _ _
                rw [hsh]
                simp [embedK]
            exact fun p => AlgHom.congr_fun heq p
          intro p₁ p₂ h
          rw [hfact p₁, hfact p₂] at h
          have hshift_inj : Function.Injective shiftR :=
            MvPolynomial.rename_injective _ (fun a b hab =>
              Prod.ext (Prod.mk.inj hab).1 (Nat.succ.inj (Prod.mk.inj hab).2))
          exact e1.injective (MvPolynomial.map_injective ι hι_inj (hshift_inj h))
        choose lower hlower_jet hlower_eq using fun s : Fin L =>
          T_poly_iter_rename_zero_top (MvPolynomial.esymm (Fin L) ℚ (s.1 + 1)) R (by omega)
        obtain ⟨invJ, hinvJ⟩ := lagrange_inv_jacobian L
        let ψ : MvPolynomial (Fin L × ℕ) ℚ →ₐ[ℚ] MvPolynomial (Fin L) A :=
          MvPolynomial.aeval fun p : Fin L × ℕ =>
            if p.2 < R then MvPolynomial.C (embedK (MvPolynomial.X p))
            else if p.2 = R then
              MvPolynomial.C (MvPolynomial.C (algebraMap ℚ K ((R.factorial : ℚ)⁻¹))) *
                ∑ m : Fin L, MvPolynomial.C (MvPolynomial.C (invJ p.1 m)) *
                  (MvPolynomial.X m - MvPolynomial.C (embedK (lower m)))
            else 0
        have hψ_lt : ∀ p : MvPolynomial (Fin L × ℕ) ℚ, JetLt R p →
            ψ p = MvPolynomial.C (embedK p) := by
          intro p hp
          classical
          conv_lhs => rw [p.as_sum]
          conv_rhs => rw [p.as_sum]
          rw [map_sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [MvPolynomial.monomial_eq, map_mul, map_mul, map_mul,
            ← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes,
            Finsupp.prod, map_prod, map_prod, map_prod]
          have hC : algebraMap ℚ (MvPolynomial (Fin L) A) (p.coeff m) =
              MvPolynomial.C (algebraMap ℚ A (p.coeff m)) := by
            rw [IsScalarTower.algebraMap_apply ℚ A (MvPolynomial (Fin L) A),
              MvPolynomial.algebraMap_eq]
          rw [hC]
          congr 1
          refine Finset.prod_congr rfl fun v hv => ?_
          rw [map_pow, map_pow, map_pow]
          have hvlt : v.2 < R := hp v ((MvPolynomial.mem_vars_iff_mem_support v).mpr ⟨m, hm, hv⟩)
          simp only [ψ, MvPolynomial.aeval_X, ite_eq_left hvlt]
        have hψ_top : ∀ s : Fin L,
            ψ (jetEsymmHom L (MvPolynomial.X (s, R))) = MvPolynomial.X s := by
          intro s
          rw [jetEsymmHom, MvPolynomial.aeval_X]
          rw [hlower_eq s, map_add, map_smul, map_sum, hψ_lt (lower s) (hlower_jet s)]
          have hterm : ∀ i : Fin L,
              ψ (MvPolynomial.rename (fun j : Fin L => (j, 0))
                  (MvPolynomial.pderiv i (MvPolynomial.esymm (Fin L) ℚ (s.1 + 1))) *
                MvPolynomial.X (i, R)) =
              MvPolynomial.C (MvPolynomial.C (algebraMap ℚ K ((R.factorial : ℚ)⁻¹))) *
                ∑ m : Fin L,
                  MvPolynomial.C (MvPolynomial.C
                    (ι (MvPolynomial.pderiv i (MvPolynomial.esymm (Fin L) ℚ (s.1 + 1))) * invJ i m)) *
                    (MvPolynomial.X m - MvPolynomial.C (embedK (lower m))) := by
            intro i
            rw [map_mul, hψ_lt _ (JetLt_mono (by omega) (JetLt_rename_zero _))]
            have hemb_ren : ∀ q : MvPolynomial (Fin L) ℚ,
                embedK (MvPolynomial.rename (fun j : Fin L => (j, 0)) q) = MvPolynomial.C (ι q) := by
              intro q
              induction q using MvPolynomial.induction_on with
              | C a =>
                rw [MvPolynomial.rename_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
                  IsScalarTower.algebraMap_apply ℚ K A, MvPolynomial.algebraMap_eq]
                congr 1
              | add f g hf hg => simp [map_add, hf, hg]
              | mul_X f k hf => simp [map_mul, MvPolynomial.rename_X, hf, embedK]
            rw [hemb_ren]
            simp only [ψ, MvPolynomial.aeval_X, lt_irrefl, ↓reduceIte, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            simp only [map_mul]; ring
          simp_rw [hterm, ← Finset.mul_sum]
          rw [Finset.sum_comm]
          have hcollapse :
              (∑ m : Fin L, ∑ i : Fin L,
                MvPolynomial.C (MvPolynomial.C
                  (ι (MvPolynomial.pderiv i (MvPolynomial.esymm (Fin L) ℚ (s.1 + 1))) * invJ i m)) *
                  (MvPolynomial.X m - MvPolynomial.C (embedK (lower m)))) =
              MvPolynomial.X s - MvPolynomial.C (embedK (lower s)) := by
            rw [Finset.sum_eq_single s]
            · rw [← Finset.sum_mul, ← map_sum, ← map_sum, hinvJ s s, ite_eq_left rfl,
                map_one, map_one, one_mul]
            · intro m _ hms
              rw [← Finset.sum_mul, ← map_sum, ← map_sum, hinvJ s m, ite_eq_right hms.symm,
                map_zero, map_zero, zero_mul]
            · intro hs; exact absurd (Finset.mem_univ s) hs
          have hfact_C : algebraMap ℚ (MvPolynomial (Fin L) A) (R.factorial : ℚ) =
              MvPolynomial.C (MvPolynomial.C (algebraMap ℚ K (R.factorial : ℚ))) := by
            rw [IsScalarTower.algebraMap_apply ℚ A (MvPolynomial (Fin L) A),
              IsScalarTower.algebraMap_apply ℚ K A,
              MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq]
          rw [hcollapse, Algebra.smul_def, hfact_C,
            ← mul_assoc, ← map_mul, ← map_mul, ← map_mul,
            mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero R)),
            map_one, map_one, map_one, one_mul, sub_add_cancel]
        let sepTop : MvPolynomial (Fin L × ℕ) ℚ →ₐ[ℚ]
            MvPolynomial (Fin L) (MvPolynomial (Fin L × ℕ) ℚ) :=
          MvPolynomial.aeval fun p : Fin L × ℕ =>
            if p.2 = R then MvPolynomial.X p.1 else MvPolynomial.C (MvPolynomial.X p)
        let evalTop : MvPolynomial (Fin L) (MvPolynomial (Fin L × ℕ) ℚ) →ₐ[ℚ]
            MvPolynomial (Fin L × ℕ) ℚ :=
          (MvPolynomial.aeval (R := MvPolynomial (Fin L × ℕ) ℚ)
            (fun s : Fin L => MvPolynomial.X (s, R))).restrictScalars ℚ
        have heval_sep : evalTop (sepTop Q) = Q := by
          have h : evalTop.comp sepTop = AlgHom.id ℚ (MvPolynomial (Fin L × ℕ) ℚ) := by
            apply MvPolynomial.algHom_ext; rintro ⟨i, r⟩
            by_cases hr : r = R
            · subst hr; simp [evalTop, sepTop]
            · simp [evalTop, sepTop, hr]
          exact AlgHom.congr_fun h Q
        have hcoeff_jet : ∀ α : Fin L →₀ ℕ, JetLt R ((sepTop Q).coeff α) := by
          classical
          intro α
          have hvars : ∀ p : MvPolynomial (Fin L × ℕ) ℚ, JetLt (R + 1) p →
              ∀ β : Fin L →₀ ℕ, JetLt R ((sepTop p).coeff β) := by
            intro p hp
            rw [p.as_sum, map_sum]
            intro β
            rw [MvPolynomial.coeff_sum]
            refine JetLt_sum p.support _ fun m hm => ?_
            have hm_lt : ∀ v ∈ m.support, v.2 < R + 1 := fun v hv =>
              hp v ((MvPolynomial.mem_vars_iff_mem_support v).mpr ⟨m, hm, hv⟩)
            have hmon : ∀ (μ : (Fin L × ℕ) →₀ ℕ) (c : ℚ), (∀ v ∈ μ.support, v.2 < R + 1) →
                ∀ γ : Fin L →₀ ℕ, JetLt R ((sepTop (MvPolynomial.monomial μ c)).coeff γ) := by
              intro μ c hμ
              induction μ using Finsupp.induction with
              | zero =>
                intro γ
                rw [MvPolynomial.monomial_zero', ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
                  IsScalarTower.algebraMap_apply ℚ (MvPolynomial (Fin L × ℕ) ℚ)
                    (MvPolynomial (Fin L) (MvPolynomial (Fin L × ℕ) ℚ)),
                  MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C]
                split_ifs
                · exact JetLt_C R c
                · exact JetLt_zero R
              | single_add a k ν ha hk ihν =>
                intro γ
                have ha_lt : a.2 < R + 1 := hμ a (by
                  rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
                    Finsupp.notMem_support_iff.mp ha, add_zero]; exact hk)
                have hν_lt : ∀ v ∈ ν.support, v.2 < R + 1 := fun v hv => hμ v (by
                  have hne : v ≠ a := fun h => ha (h ▸ hv)
                  rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne hne,
                    zero_add]
                  exact Finsupp.mem_support_iff.mp hv)
                have hsp : MvPolynomial.monomial (Finsupp.single a k + ν) c =
                    (MvPolynomial.X a) ^ k * MvPolynomial.monomial ν c := by
                  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
                rw [hsp, map_mul, map_pow]
                by_cases haR : a.2 = R
                · simp only [sepTop, MvPolynomial.aeval_X, ite_eq_left haR,
                    MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul']
                  split_ifs with hle
                  · rw [one_mul]; exact ihν hν_lt (γ - Finsupp.single a.1 k)
                  · exact JetLt_zero R
                · simp only [sepTop, MvPolynomial.aeval_X, ite_eq_right haR, ← map_pow,
                    MvPolynomial.coeff_C_mul]
                  exact JetLt_mul (JetLt_X_pow a (by omega) k) (ihν hν_lt γ)
            exact hmon m (p.coeff m) hm_lt β
          exact hvars Q hQ α
        have hmap_eq :
            MvPolynomial.map (embedK.comp (jetEsymmHom L)).toRingHom (sepTop Q) =
              ψ (jetEsymmHom L Q) := by
          classical
          have hterm_eq : ∀ (m : (Fin L × ℕ) →₀ ℕ) (c : ℚ), (∀ v ∈ m.support, v.2 < R + 1) →
              MvPolynomial.map (embedK.comp (jetEsymmHom L)).toRingHom
                (sepTop (MvPolynomial.monomial m c)) =
              ψ (jetEsymmHom L (MvPolynomial.monomial m c)) := by
            intro m c hm
            rw [MvPolynomial.monomial_eq, map_mul, map_mul, map_mul, map_mul,
              ← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
            congr 1
            · rw [IsScalarTower.algebraMap_apply ℚ (MvPolynomial (Fin L × ℕ) ℚ)
                  (MvPolynomial (Fin L) (MvPolynomial (Fin L × ℕ) ℚ)),
                MvPolynomial.algebraMap_eq, MvPolynomial.map_C,
                AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
                IsScalarTower.algebraMap_apply ℚ A (MvPolynomial (Fin L) A),
                MvPolynomial.algebraMap_eq]
            · rw [Finsupp.prod, map_prod, map_prod, map_prod, map_prod]
              refine Finset.prod_congr rfl fun v hv => ?_
              rw [map_pow, map_pow, map_pow, map_pow]
              congr 1
              have hvlt : v.2 < R + 1 := hm v hv
              by_cases hvR : v.2 = R
              · rcases v with ⟨s, r⟩; dsimp only at hvR; subst hvR
                simp only [sepTop, MvPolynomial.aeval_X, ↓reduceIte, MvPolynomial.map_X, hψ_top s]
              · simp only [sepTop, MvPolynomial.aeval_X, ite_eq_right hvR, MvPolynomial.map_C,
                  AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply]
                have hjet_img : JetLt R (jetEsymmHom L (MvPolynomial.X v)) := by
                  rcases v with ⟨s, r⟩
                  simp only [jetEsymmHom, MvPolynomial.aeval_X]
                  have hr : r < R := by omega
                  have hstep : ∀ k, JetLt (k + 1)
                      (((FreeBosons.T_poly (𝕜 := ℚ) L)^[k])
                        (MvPolynomial.rename (fun i : Fin L => (i, 0))
                          (MvPolynomial.esymm (Fin L) ℚ (s.1 + 1)))) := by
                    intro k; induction k with
                    | zero => exact JetLt_rename_zero _
                    | succ k ihk => rw [Function.iterate_succ_apply']; exact JetLt_T_poly ihk
                  exact JetLt_mono (by omega) (hstep r)
                exact (hψ_lt _ hjet_img).symm
          conv_lhs => rw [Q.as_sum]
          conv_rhs => rw [Q.as_sum]
          rw [map_sum, map_sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun m hm =>
            hterm_eq m (Q.coeff m) fun v hv =>
              hQ v ((MvPolynomial.mem_vars_iff_mem_support v).mpr ⟨m, hm, hv⟩)
        rw [h0, map_zero] at hmap_eq
        have hsep0 : sepTop Q = 0 := by
          apply MvPolynomial.ext
          intro α
          have hc := congrArg (fun p : MvPolynomial (Fin L) A => p.coeff α) hmap_eq
          rw [MvPolynomial.coeff_map] at hc
          have hje0 : jetEsymmHom L ((sepTop Q).coeff α) = 0 :=
            hembedK_inj (by simpa using hc)
          have hα0 : (sepTop Q).coeff α = 0 := ih ((sepTop Q).coeff α) (hcoeff_jet α) hje0
          simpa using hα0
        rw [← heval_sep, hsep0, map_zero]
  intro Q₁ Q₂ h
  have hsub : jetEsymmHom L (Q₁ - Q₂) = 0 := by rw [map_sub, h, sub_self]
  let R := (Q₁ - Q₂).vars.sup Prod.snd + 1
  have hjet : JetLt R (Q₁ - Q₂) := fun v hv =>
    Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hv)
  exact sub_eq_zero.mp (hker R (Q₁ - Q₂) hjet hsub)

end JetAlgIndep

end W1Infinity.Fock
