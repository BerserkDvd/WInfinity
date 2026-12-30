module

public import W1Infinity.Construction.Chevalley
public import W1Infinity.Construction.Pairs
public import W1Infinity.Construction.Independence
public import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The fixed-rank Miura vertex subalgebra and its PBW basis

Let `α` be an element of a commutative `ℚ`-algebra `𝕜`, and let `W_L` be the span of the Miura monomials of `L` free
bosons of level `α + 1` with fields of spin at most `L` (`PBWSpan α L`, `W1Infinity.Construction.RankTwo`). This file
proves for every fixed number `L` of bosons, the *rank*, that `W_L` is a vertex algebra with these monomials as a basis.

* `wLSubalgebra α L`: `W_L` is a vertex subalgebra of the algebra of `L` bosons, for every `L ≥ 0`. It contains the
  current `U₁`, and it is the algebra of Gaiotto, Rapčák and Zhou, arXiv:2309.16929, §3, for matrix rank one.
* `wL_pbw_basis α L`: the Miura monomials with fields of spin at most `L` are a basis of `W_L` over `𝕜`. That they are
  linearly independent is `evalMiuraPBW_linearIndependent_general`.
* `PBWSpan_eq_iInf_adjPairSubalg`: for `L ≥ 2`, `W_L` is the intersection of the vertex subalgebras `A_k`,
  `0 ≤ k < L - 1`, which are defined by a condition on the bosons `k` and `k + 1` (`adjPairSubalg`,
  `W1Infinity.Construction.Pairs`).
* `PBWSpan_zero_eq_top`, `PBWSpan_one_eq_top`: for `L = 0` and `L = 1`, `W_L` contains all states.

The last two statements imply that `W_L` is closed under products. For the proof of the first of them let `v` be an
element of all the `A_k`. Its component of the largest polynomial degree satisfies the hypothesis of
`jet_space_chevalley` (`W1Infinity.Construction.Chevalley`). So this component is a polynomial in the derivatives
`Tʳ e_s` of the elementary symmetric polynomials `e_s`, and hence the leading term of a combination of Miura monomials.
Subtract this combination from `v` and use induction on the degree.

The statements on polynomials are statements over `ℚ`. They are applied to the coordinates of the coefficients in a
basis of `𝕜` over `ℚ` (`mvCoord`). No condition on `α` is needed, and the proof uses no screening operators.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Fock

open VertexAlgebraTools

open scoped TensorProduct

section UniversalWSubalg

variable {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜]

/-- The coordinate with the index `i` of a polynomial `p` over a commutative `ℚ`-algebra `𝕜`, with respect to a basis
`B` of `𝕜` over `ℚ`. It is the polynomial over `ℚ` whose coefficients are the coordinates with the index `i` of the
coefficients of `p`. -/
def mvCoord {ι σ : Type*} (B : Module.Basis ι ℚ 𝕜) (i : ι)
    (p : MvPolynomial σ 𝕜) : MvPolynomial σ ℚ :=
  ∑ m ∈ p.support, MvPolynomial.monomial m (B.coord i (p.coeff m))

/-- The coefficients of the coordinate with the index `i` of `p` (`mvCoord B i p`) are the coordinates with the index
`i` of the coefficients of `p`. -/
theorem coeff_mvCoord {ι σ : Type*} (B : Module.Basis ι ℚ 𝕜) (i : ι)
    (p : MvPolynomial σ 𝕜) (m : σ →₀ ℕ) :
    (mvCoord B i p).coeff m = B.coord i (p.coeff m) := by
  classical
  simp only [mvCoord, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hm : m ∈ p.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hbm; simp [hbm]
    · intro hnot; exact absurd hm hnot
  · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero]
    exact Finset.sum_eq_zero fun b hb => by
      have hbm : b ≠ m := fun h => hm (h ▸ hb)
      simp [hbm]

omit [Algebra ℚ 𝕜] in
private theorem val_sum {ι : Type*} {L : ℕ} {κ : 𝕜} (s : Finset ι)
    (f : ι → FreeBosons 𝕜 L κ) :
    (∑ x ∈ s, f x).val = ∑ x ∈ s, (f x).val :=
  map_sum (FreeBosons.toPolyEquiv (L := L) (κ := κ)) f s

theorem mvCoord_zero {ι σ : Type*} (B : Module.Basis ι ℚ 𝕜) (i : ι) :
    mvCoord B i (0 : MvPolynomial σ 𝕜) = 0 := by
  apply MvPolynomial.ext; intro m
  simp [coeff_mvCoord]

theorem mvCoord_add {ι σ : Type*} (B : Module.Basis ι ℚ 𝕜) (i : ι)
    (p q : MvPolynomial σ 𝕜) :
    mvCoord B i (p + q) = mvCoord B i p + mvCoord B i q := by
  apply MvPolynomial.ext; intro m
  have h1 : (p + q).coeff m = p.coeff m + q.coeff m := by simp [AddMonoidAlgebra.coeff_add]
  have h2 : (mvCoord B i p + mvCoord B i q).coeff m = (mvCoord B i p).coeff m + (mvCoord B i q).coeff m := by
    simp [AddMonoidAlgebra.coeff_add]
  rw [coeff_mvCoord, h1, map_add, h2, coeff_mvCoord, coeff_mvCoord]

theorem mvCoord_sum {ι σ α : Type*} (B : Module.Basis ι ℚ 𝕜) (i : ι)
    (s : Finset α) (f : α → MvPolynomial σ 𝕜) :
    mvCoord B i (∑ x ∈ s, f x) = ∑ x ∈ s, mvCoord B i (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvCoord_zero B i
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mvCoord_add, ih]

theorem mvCoord_smul_map {ι σ : Type*} (B : Module.Basis ι ℚ 𝕜) (i : ι)
    (c : 𝕜) (f : MvPolynomial σ ℚ) :
    mvCoord B i (c • MvPolynomial.map (algebraMap ℚ 𝕜) f) = (B.coord i c) • f := by
  apply MvPolynomial.ext; intro m
  rw [coeff_mvCoord, MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, MvPolynomial.coeff_map,
    smul_eq_mul, smul_eq_mul, mul_comm c, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- The coordinates of the homogeneous component of `p` of degree `d` are the components of degree `d` of the
coordinates of `p`. -/
theorem mvCoord_homogPart {ι σ : Type*} (B : Module.Basis ι ℚ 𝕜) (i : ι)
    (d : ℕ) (p : MvPolynomial σ 𝕜) :
    mvCoord B i (homogPart d p) = homogPart d (mvCoord B i p) := by
  apply MvPolynomial.ext; intro m
  rw [coeff_mvCoord, coeff_homogPart, coeff_homogPart, coeff_mvCoord]
  split_ifs
  · rfl
  · exact map_zero _

/-- A polynomial `p` over a commutative `ℚ`-algebra `𝕜` is the finite sum `∑ᵢ bᵢ pᵢ`, where the `bᵢ` are the elements of
a basis of `𝕜` over `ℚ`, and the polynomials `pᵢ` over `ℚ` are the coordinates of `p` (`mvCoord`). -/
theorem mvCoord_reconstruct {ι σ : Type*} [DecidableEq ι] (B : Module.Basis ι ℚ 𝕜)
    (p : MvPolynomial σ 𝕜) :
    ∃ S : Finset ι, p = ∑ i ∈ S, (B i) • MvPolynomial.map (algebraMap ℚ 𝕜) (mvCoord B i p) := by
  classical
  refine ⟨p.support.biUnion (fun m => (B.repr (p.coeff m)).support), ?_⟩
  apply MvPolynomial.ext; intro m
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ i : ι,
      ((B i) • MvPolynomial.map (algebraMap ℚ 𝕜) (mvCoord B i p)).coeff m =
        (B.repr (p.coeff m) i) • B i := fun i => by
    rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_map, coeff_mvCoord, Module.Basis.coord_apply,
      smul_eq_mul, mul_comm, ← Algebra.smul_def]
  simp_rw [hterm]
  by_cases hm : m ∈ p.support
  · have hsub : (B.repr (p.coeff m)).support ⊆ p.support.biUnion (fun m' => (B.repr (p.coeff m')).support) :=
      Finset.subset_biUnion_of_mem (fun m' => (B.repr (p.coeff m')).support) hm
    rw [← Finset.sum_subset hsub (fun i _ hnot => by
      rw [Finsupp.notMem_support_iff.mp hnot, zero_smul])]
    have hlin := B.linearCombination_repr (p.coeff m)
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlin
    exact hlin.symm
  · rw [MvPolynomial.notMem_support_iff.mp hm]
    symm
    exact Finset.sum_eq_zero fun i _ => by simp

/-- The derivation `T` of polynomials commutes with the extension of the coefficients from `ℚ` to a commutative
`ℚ`-algebra `𝕜`. -/
private theorem map_T_poly {L : ℕ} (p : MvPolynomial (Fin L × ℕ) ℚ) :
    MvPolynomial.map (algebraMap ℚ 𝕜) (FreeBosons.T_poly (𝕜 := ℚ) L p) =
      FreeBosons.T_poly (𝕜 := 𝕜) L (MvPolynomial.map (algebraMap ℚ 𝕜) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [FreeBosons.T_poly_C, map_zero, MvPolynomial.map_C, FreeBosons.T_poly_C]
  | add f g hf hg =>
    rw [map_add, map_add, map_add, map_add, hf, hg]
  | mul_X f v hf =>
    rw [FreeBosons.T_poly_mul, map_add, map_mul, map_mul, map_mul,
      FreeBosons.T_poly_mul, MvPolynomial.map_X, hf]
    congr 2
    rcases v with ⟨i, r⟩
    rw [FreeBosons.T_poly_X, FreeBosons.T_poly_X,
      Algebra.smul_def, Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq,
      map_mul, MvPolynomial.map_C, MvPolynomial.map_X, map_natCast]

private theorem map_T_poly_iter {L : ℕ} (r : ℕ) (p : MvPolynomial (Fin L × ℕ) ℚ) :
    MvPolynomial.map (algebraMap ℚ 𝕜) (((FreeBosons.T_poly (𝕜 := ℚ) L)^[r]) p) =
      ((FreeBosons.T_poly (𝕜 := 𝕜) L)^[r]) (MvPolynomial.map (algebraMap ℚ 𝕜) p) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', map_T_poly, ih]

private theorem map_classicalPBW (L : ℕ) (m : WMonomial) :
    MvPolynomial.map (algebraMap ℚ 𝕜) (classicalPBW (𝕜 := ℚ) L m) = classicalPBW (𝕜 := 𝕜) L m := by
  unfold classicalPBW
  rw [Finsupp.prod, Finsupp.prod, map_prod]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [map_pow, map_T_poly_iter, MvPolynomial.map_rename]
  congr 3
  unfold MvPolynomial.esymm
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => by rw [map_prod]; exact Finset.prod_congr rfl fun i _ => MvPolynomial.map_X _ _

/-- The Miura monomials `evalMiuraPBW α L m` of `L` free bosons of level `α + 1` that contain only fields of spin at
most `L` (`inFilt L m`) are linearly independent, for every `L` and every element `α` of a commutative `ℚ`-algebra. -/
theorem evalMiuraPBW_linearIndependent_general (α : 𝕜) (L : ℕ) :
    LinearIndependent 𝕜 (fun x : { m : WMonomial // inFilt L m } => evalMiuraPBW α L x.1) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg
  by_contra hne
  push Not at hne
  let s' := s.filter (fun x => g x ≠ 0)
  have hs'_ne : s'.Nonempty := by
    rcases hne with ⟨x, hx, hgx⟩
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, hgx⟩⟩
  let D : ℕ := s'.sup (fun x => wMonPolyDeg x.1)
  obtain ⟨x₀, hx₀, hx₀D⟩ := Finset.exists_mem_eq_sup s' hs'_ne (fun x => wMonPolyDeg x.1)
  have hval0 : (∑ x ∈ s, g x • evalMiuraPBW α L x.1).val = 0 := by
    rw [hg, FreeBosons.zero_val]
  have hsum_val : (∑ x ∈ s, g x • evalMiuraPBW α L x.1).val =
      ∑ x ∈ s, g x • (evalMiuraPBW α L x.1).val := by
    rw [val_sum]
    exact Finset.sum_congr rfl fun x _ => FreeBosons.smul_val (g x) _
  rw [hsum_val] at hval0
  have hhom := congrArg (homogPart D) hval0
  rw [homogPart_sum, show homogPart D (0 : MvPolynomial (Fin L × ℕ) 𝕜) = 0 from by
    apply MvPolynomial.ext; intro m; simp [coeff_homogPart]] at hhom
  have hfilter : ∑ x ∈ s, homogPart D (g x • (evalMiuraPBW α L x.1).val) =
      ∑ x ∈ s'.filter (fun x => wMonPolyDeg x.1 = D),
        g x • MvPolynomial.map (algebraMap ℚ 𝕜) (classicalPBW (𝕜 := ℚ) L x.1) := by
    have hsub : s'.filter (fun x => wMonPolyDeg x.1 = D) ⊆ s :=
      (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hdeg : wMonPolyDeg x.1 = D := (Finset.mem_filter.mp hx).2
      rw [homogPart_smul, ← hdeg, (evalMiuraPBW_top_deg α L x.1).2.2, map_classicalPBW]
    · intro x hx hnot
      rw [homogPart_smul]
      by_cases hgx : g x = 0
      · rw [hgx, zero_smul]
      · have hx' : x ∈ s' := Finset.mem_filter.mpr ⟨hx, hgx⟩
        have hle : wMonPolyDeg x.1 ≤ D := Finset.le_sup
          (f := fun y : { m : WMonomial // inFilt L m } => wMonPolyDeg y.1) hx'
        have hneD : wMonPolyDeg x.1 ≠ D := fun h => hnot (Finset.mem_filter.mpr ⟨hx', h⟩)
        rw [homogPart_eq_zero_of_lt (by omega) (evalMiuraPBW_top_deg α L x.1).1, smul_zero]
  rw [hfilter] at hhom
  let B := Module.Basis.ofVectorSpace ℚ 𝕜
  have hcoord0 : ∀ i, B.coord i (g x₀) = 0 := by
    intro i
    have hc := congrArg (mvCoord B i) hhom
    rw [mvCoord_sum, mvCoord_zero] at hc
    simp_rw [mvCoord_smul_map] at hc
    have hlin := linearIndependent_iff'.mp (classicalPBW_linearIndependent L)
      (s'.filter (fun x => wMonPolyDeg x.1 = D)) (fun x => B.coord i (g x)) hc
    exact hlin x₀ (Finset.mem_filter.mpr ⟨hx₀, hx₀D.symm⟩)
  have hgx0 : g x₀ = 0 := B.repr.injective (by
    rw [map_zero]
    ext i
    simpa [Module.Basis.coord_apply] using hcoord0 i)
  exact (Finset.mem_filter.mp hx₀).2 hgx0

/-- The monomial (`WMonomial`) with given multiplicities of the letters `(s, r)`, `0 ≤ s < L`, `r ≥ 0`. All other
letters have the multiplicity zero. -/
private def finToWMon (L : ℕ) (μ : (Fin L × ℕ) →₀ ℕ) : WMonomial :=
  μ.mapDomain (finNatEmbed L)

private theorem inFilt_finToWMon (L : ℕ) (μ : (Fin L × ℕ) →₀ ℕ) : inFilt L (finToWMon L μ) := by
  intro p hp
  rcases Finset.mem_image.mp (Finsupp.mapDomain_support hp) with ⟨q, _, rfl⟩
  exact q.1.isLt

private theorem wMonToFin_finToWMon (L : ℕ) (μ : (Fin L × ℕ) →₀ ℕ) :
    wMonToFin L (finToWMon L μ) = μ := by
  ext p
  simp [wMonToFin, finToWMon, Finsupp.mapDomain_apply_of_injective (finNatEmbed_injective L)]

private theorem PolyDegLe_totalDegree {σ R : Type*} [CommSemiring R] (p : MvPolynomial σ R) :
    PolyDegLe p.totalDegree p := fun _ hm =>
  Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum fun _ e => e) hm

private theorem PolyDegLe_pred_of_homogPart_zero {σ R : Type*} [CommSemiring R]
    {d : ℕ} {p : MvPolynomial σ R} (hp : PolyDegLe (d + 1) p) (h0 : homogPart (d + 1) p = 0) :
    PolyDegLe d p := by
  intro m hm
  have hle := hp m hm
  by_contra hgt
  have heq : monoDeg m = d + 1 := by omega
  have hc := congrArg (fun f => f.coeff m) h0
  rw [coeff_homogPart, ite_eq_left heq] at hc
  exact MvPolynomial.mem_support_iff.mp hm (by simpa using hc)

private theorem eq_zero_of_PolyDegLe_zero_homogPart_zero {σ R : Type*} [CommSemiring R]
    {p : MvPolynomial σ R} (hp : PolyDegLe 0 p) (h0 : homogPart 0 p = 0) : p = 0 := by
  apply MvPolynomial.ext; intro m
  by_cases hm : m ∈ p.support
  · have heq : monoDeg m = 0 := Nat.eq_zero_of_le_zero (hp m hm)
    have hc := congrArg (fun f => f.coeff m) h0
    rw [coeff_homogPart, ite_eq_left heq] at hc
    exact hc
  · simp [MvPolynomial.notMem_support_iff.mp hm]

private theorem PolyDegLe_mul_monomial {σ : Type*} [DecidableEq σ] {R : Type*} [CommSemiring R]
    {d : ℕ} {p : MvPolynomial σ R} (hp : PolyDegLe d p) (ν : σ →₀ ℕ) :
    PolyDegLe (d + monoDeg ν) (p * MvPolynomial.monomial ν 1) := by
  have hmon : PolyDegLe (monoDeg ν) (MvPolynomial.monomial ν (1 : R)) := by
    intro m hm
    have hmeq : m = ν := by
      by_contra hne
      exact MvPolynomial.mem_support_iff.mp hm (by rw [MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm hne)])
    subst hmeq; exact le_refl _
  exact PolyDegLe_mul hp hmon

private theorem homogPart_mul_monomial {σ : Type*} [DecidableEq σ] {R : Type*} [CommSemiring R]
    (d : ℕ) (p : MvPolynomial σ R) (ν : σ →₀ ℕ) :
    homogPart (d + monoDeg ν) (p * MvPolynomial.monomial ν 1) =
      homogPart d p * MvPolynomial.monomial ν 1 := by
  classical
  apply MvPolynomial.ext; intro μ
  rw [coeff_homogPart, MvPolynomial.coeff_mul_monomial', MvPolynomial.coeff_mul_monomial']
  by_cases hle : ν ≤ μ
  · rw [ite_eq_left hle, ite_eq_left hle, mul_one, mul_one, coeff_homogPart]
    have hsum : monoDeg (μ - ν) + monoDeg ν = monoDeg μ := by
      rw [← monoDeg_add, tsub_add_cancel_of_le hle]
    by_cases heq : monoDeg μ = d + monoDeg ν
    · rw [ite_eq_left heq, ite_eq_left (by omega)]
    · rw [ite_eq_right heq, ite_eq_right (by omega)]
  · rw [ite_eq_right hle, ite_eq_right hle]; split_ifs <;> rfl

/-- The leading terms of the elements of `A_k` lie in `B_k`. Let `v` be an element of the vertex subalgebra `A_k`
(`adjPairSubalg α L k hk`) of polynomial degree at most `d`, over a commutative `ℚ`-algebra `𝕜`. Then the
coordinates (`mvCoord`) of the homogeneous component of `v` of degree `d`, with respect to any basis of `𝕜` over
`ℚ`, lie in the algebra `B_k` of polynomials over `ℚ` (`adjPairJetSubalg L k hk`). -/
private theorem mvCoord_homogPart_mem_adjPairJetSubalg (α : 𝕜) {L k : ℕ} (hk : k + 1 < L)
    {ι : Type*} (B : Module.Basis ι ℚ 𝕜) {d : ℕ} {v : FreeBosons 𝕜 L (α + 1)}
    (hv : v ∈ (adjPairSubalg α L k hk).carrier) (hdeg : PolyDegLe d v.val) :
    ∀ i : ι, mvCoord B i (homogPart d v.val) ∈ adjPairJetSubalg L k hk := by
  classical
  let k0 : Fin L := ⟨k, by omega⟩
  let k1 : Fin L := ⟨k + 1, hk⟩
  have hk01 : k0 ≠ k1 := fun h => by have := congrArg Fin.val h; dsimp only [k0, k1] at this; omega
  let ren2map : Fin 2 × ℕ → Fin L × ℕ := fun p => (if p.1 = 0 then k0 else k1, p.2)
  have hren2_inj : Function.Injective ren2map := by
    rintro ⟨a₁, r₁⟩ ⟨a₂, r₂⟩ h
    have h1 := (Prod.mk.inj h).1
    have h2 := (Prod.mk.inj h).2
    fin_cases a₁ <;> fin_cases a₂
    · exact Prod.ext rfl h2
    · exfalso; exact hk01 (by simpa using h1)
    · exfalso; exact hk01 (by simpa using h1.symm)
    · exact Prod.ext rfl h2
  -- The states `elem (m, ν)`: Miura monomials `m` of the pair times monomials `ν` in the modes of the other bosons.
  let Valid (x : WMonomial × ((Fin L × ℕ) →₀ ℕ)) : Prop :=
    inFilt 2 x.1 ∧ ∀ p ∈ x.2.support, p.1.1 ≠ k ∧ p.1.1 ≠ k + 1
  let elem (x : WMonomial × ((Fin L × ℕ) →₀ ℕ)) : FreeBosons 𝕜 L (α + 1) :=
    ⟨MvPolynomial.rename ren2map (evalMiuraPBW α 2 x.1).val * MvPolynomial.monomial x.2 1⟩
  let pairMon (x : WMonomial × ((Fin L × ℕ) →₀ ℕ)) : (Fin L × ℕ) →₀ ℕ :=
    (wMonToFin 2 x.1).mapDomain ren2map + x.2
  have hpairMon_img : ∀ x, Valid x →
      adjPairJetHom L k hk (MvPolynomial.monomial (pairMon x) 1) =
        MvPolynomial.rename ren2map (classicalPBW (𝕜 := ℚ) 2 x.1) * MvPolynomial.monomial x.2 1 := by
    intro ⟨m, ν⟩ ⟨hm, hν⟩
    dsimp only [pairMon]
    rw [show MvPolynomial.monomial ((wMonToFin 2 m).mapDomain ren2map + ν) (1 : ℚ) =
        MvPolynomial.monomial ((wMonToFin 2 m).mapDomain ren2map) (1 : ℚ) *
          MvPolynomial.monomial ν (1 : ℚ) by
      rw [MvPolynomial.monomial_mul_monomial, one_mul], map_mul]
    congr 1
    · -- The map `adjPairJetHom L k hk` takes the first factor, a monomial in the variables
      -- of the pair, to the classical monomial of `m` in the bosons `k` and `k + 1`.
      have hcomp : (adjPairJetHom L k hk).comp (MvPolynomial.rename ren2map) =
          (MvPolynomial.rename ren2map).comp (jetEsymmHom 2) := by
        apply MvPolynomial.algHom_ext; rintro ⟨a, r⟩
        simp only [AlgHom.comp_apply, MvPolynomial.rename_X, adjPairJetHom, jetEsymmHom,
          MvPolynomial.aeval_X, ren2map]
        fin_cases a
        · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Nat.zero_add]
          have hes1 : MvPolynomial.esymm (Fin 2) ℚ 1 = MvPolynomial.X 0 + MvPolynomial.X 1 := by
            unfold MvPolynomial.esymm
            have hpc : (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by decide
            rw [hpc, Finset.sum_pair (by decide)]; simp
          rw [hes1, ← T_poly_iter_rename (f := fun i : Fin 2 => if i = 0 then k0 else k1)]
          simp [map_add, MvPolynomial.rename_X, k0, k1]
        · have hne : k + 1 ≠ k := by omega
          simp only [Fin.mk_one, Fin.isValue, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte,
            k1, hne, Nat.reduceAdd]
          have hes2 : MvPolynomial.esymm (Fin 2) ℚ 2 = MvPolynomial.X 0 * MvPolynomial.X 1 := by
            unfold MvPolynomial.esymm
            have hpc : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {{0, 1}} := by decide
            rw [hpc, Finset.sum_singleton, Finset.prod_pair (by decide)]
          rw [hes2, ← T_poly_iter_rename (f := fun i : Fin 2 => if i = 0 then k0 else k1)]
          congr 1
          simp [map_mul, MvPolynomial.rename_X, k0, k1]
      rw [← MvPolynomial.rename_monomial]
      have h1 := AlgHom.congr_fun hcomp (MvPolynomial.monomial (wMonToFin 2 m) (1 : ℚ))
      simp only [AlgHom.comp_apply] at h1
      rw [h1, jetEsymmHom_monomial_wMonToFin 2 hm]
    · -- The second factor contains only modes of the other bosons, and the map does not change them.
      rw [MvPolynomial.monomial_eq, map_mul, map_one, one_mul, map_one, one_mul, Finsupp.prod, map_prod]
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [map_pow]
      have hp' := hν p hp
      simp [adjPairJetHom, hp'.1, hp'.2]
  have hpairMon_inj : ∀ x₁ x₂, Valid x₁ → Valid x₂ → pairMon x₁ = pairMon x₂ → x₁ = x₂ := by
    intro ⟨m₁, ν₁⟩ ⟨m₂, ν₂⟩ ⟨hm₁, hν₁⟩ ⟨hm₂, hν₂⟩ heq
    have hν_eq : ν₁ = ν₂ := by
      ext p
      by_cases hp : p.1.1 = k ∨ p.1.1 = k + 1
      · have h1 : p ∉ ν₁.support := fun h => by
          rcases hp with h0 | h1'
          · exact (hν₁ p h).1 h0
          · exact (hν₁ p h).2 h1'
        have h2 : p ∉ ν₂.support := fun h => by
          rcases hp with h0 | h1'
          · exact (hν₂ p h).1 h0
          · exact (hν₂ p h).2 h1'
        rw [Finsupp.notMem_support_iff.mp h1, Finsupp.notMem_support_iff.mp h2]
      · push Not at hp
        have hnot_dom : ∀ w : (Fin 2 × ℕ) →₀ ℕ, (w.mapDomain ren2map) p = 0 := fun w => by
          by_contra hne
          have hmem := Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hne)
          rcases Finset.mem_image.mp hmem with ⟨⟨a, r⟩, _, haeq⟩
          have hf := (Prod.mk.inj haeq).1
          fin_cases a
          · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte] at hf
            exact hp.1 (congrArg Fin.val hf.symm)
          · simp only [Fin.mk_one, Fin.isValue, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte] at hf
            exact hp.2 (congrArg Fin.val hf.symm)
        have hv := congrArg (fun f : (Fin L × ℕ) →₀ ℕ => f p) heq
        simp only [pairMon, Finsupp.add_apply, hnot_dom, zero_add] at hv
        exact hv
    subst hν_eq
    have hdom : (wMonToFin 2 m₁).mapDomain ren2map = (wMonToFin 2 m₂).mapDomain ren2map :=
      add_right_cancel heq
    have hw : wMonToFin 2 m₁ = wMonToFin 2 m₂ := by
      ext p
      have hv := congrArg (fun f : (Fin L × ℕ) →₀ ℕ => f (ren2map p)) hdom
      simpa [Finsupp.mapDomain_apply_of_injective hren2_inj] using hv
    exact Prod.ext (wMonToFin_injective_on_filt 2 hm₁ hm₂ hw) rfl
  -- Every element `v` of `A_k` is a linear combination of the states `elem x`.
  have hv_span : v ∈ Submodule.span 𝕜 { w | ∃ x, Valid x ∧ w = elem x } := by
    let : VertexSuperAlgebra 𝕜
        (FreeBosons 𝕜 2 (α + 1) ⊗[𝕜] FreeBosons 𝕜 (L - 2) (α + 1)) :=
      instVertexSuperAlgebraTensor
    rcases Submodule.mem_map.mp hv with ⟨t, ht, rfl⟩
    clear hv hdeg
    induction ht using Submodule.span_induction with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
    | mem x hx =>
      rcases hx with ⟨u, hu, w, _, rfl⟩
      induction hu using Submodule.span_induction with
      | zero => rw [TensorProduct.zero_tmul, map_zero]; exact Submodule.zero_mem _
      | add u₁ u₂ _ _ h₁ h₂ => rw [TensorProduct.add_tmul, map_add]; exact Submodule.add_mem _ h₁ h₂
      | smul c u _ hu' => rw [← TensorProduct.smul_tmul', map_smul]; exact Submodule.smul_mem _ c hu'
      | mem u hu =>
        rcases hu with ⟨m, hm, rfl⟩
        -- Write the state `w` of the other bosons as a combination of monomials.
        have hw_sum : w = ∑ μ ∈ w.val.support,
            (w.val.coeff μ) • (⟨MvPolynomial.monomial μ 1⟩ : FreeBosons 𝕜 (L - 2) (α + 1)) := by
          apply FreeBosons.ext
          rw [val_sum]
          conv_lhs => rw [w.val.as_sum]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [FreeBosons.smul_val, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        rw [hw_sum, TensorProduct.tmul_sum, map_sum]
        refine Submodule.sum_mem _ fun μ _ => ?_
        rw [TensorProduct.tmul_smul, map_smul]
        refine Submodule.smul_mem _ _ ?_
        let f2 : Fin (L - 2) × ℕ → Fin L × ℕ :=
          fun p => (adjPairEquiv L k hk (Fin.natAdd 2 p.1), p.2)
        let ν : (Fin L × ℕ) →₀ ℕ := μ.mapDomain f2
        have hν_valid : ∀ p ∈ ν.support, p.1.1 ≠ k ∧ p.1.1 ≠ k + 1 := by
          intro p hp
          rcases Finset.mem_image.mp (Finsupp.mapDomain_support hp) with ⟨⟨j, r⟩, _, rfl⟩
          dsimp only [f2]
          constructor
          · intro h0
            have heq : adjPairEquiv L k hk (Fin.natAdd 2 j) = adjPairEquiv L k hk (Fin.castAdd (L - 2) 0) :=
              Fin.ext (by
                rw [h0]; simp only [adjPairEquiv, Equiv.coe_fn_mk, Fin.val_castAdd, Fin.val_zero, ↓reduceDIte])
            have := congrArg Fin.val ((adjPairEquiv L k hk).injective heq)
            simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero] at this; omega
          · intro h1
            have heq : adjPairEquiv L k hk (Fin.natAdd 2 j) = adjPairEquiv L k hk (Fin.castAdd (L - 2) 1) :=
              Fin.ext (by
                rw [h1]; simp only [adjPairEquiv, Equiv.coe_fn_mk, Fin.val_castAdd, Fin.val_one,
                  show (1 : ℕ) ≠ 0 by decide, ↓reduceDIte])
            have := congrArg Fin.val ((adjPairEquiv L k hk).injective heq)
            simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_one] at this; omega
        refine Submodule.subset_span ⟨(m, ν), ⟨hm, hν_valid⟩, ?_⟩
        apply FreeBosons.ext
        change (FreeBosons.renameBosons (adjPairEquiv L k hk)
          (FreeBosons.joinLinear 2 (L - 2)
            (evalMiuraPBW α 2 m ⊗ₜ[𝕜] ⟨MvPolynomial.monomial μ 1⟩))).val =
          (elem (m, ν)).val
        rw [FreeBosons.renameBosons_val, FreeBosons.joinLinear_tmul, map_mul,
          FreeBosons.renameBosons_val, FreeBosons.renameBosons_val,
          MvPolynomial.rename_rename, MvPolynomial.rename_rename, MvPolynomial.rename_monomial]
        congr 1
        · apply congrArg (fun fn => MvPolynomial.rename fn (evalMiuraPBW α 2 m).val)
          funext ⟨a, r⟩; fin_cases a
          · exact Prod.ext (Fin.ext (by
              simp only [Function.comp_apply, adjPairEquiv, Equiv.coe_fn_mk, Fin.val_castAdd,
                ↓reduceDIte, ren2map, k0]; rfl)) rfl
          · exact Prod.ext (Fin.ext (by
              simp only [Function.comp_apply, adjPairEquiv, Equiv.coe_fn_mk, Fin.val_castAdd,
                show (1 : ℕ) ≠ 0 by decide, ↓reduceDIte, ren2map, k1]; rfl)) rfl
  -- Write this combination as a sum `v = ∑ c_x elem x` over a finite set `J` of different indices `x`.
  rw [Submodule.mem_span_set] at hv_span
  rcases hv_span with ⟨f, hf_supp, hf_eq⟩
  let J : Finset (WMonomial × ((Fin L × ℕ) →₀ ℕ)) :=
    f.support.image fun w =>
      if h : w ∈ { w | ∃ x, Valid x ∧ w = elem x } then Classical.choose h else (0, 0)
  have hJ_valid : ∀ x ∈ J, Valid x := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
    have hmem : w ∈ { w | ∃ x, Valid x ∧ w = elem x } := hf_supp (Finset.mem_coe.mpr hw)
    rw [dite_eq_left hmem]
    exact (Classical.choose_spec hmem).1
  let c (x : WMonomial × ((Fin L × ℕ) →₀ ℕ)) : 𝕜 :=
    ∑ w ∈ f.support.filter (fun w =>
      (if h : w ∈ { w | ∃ y, Valid y ∧ w = elem y } then Classical.choose h else (0, 0)) = x), f w
  have hv_eq : v.val = ∑ x ∈ J, c x • (elem x).val := by
    have hv_sum : v = ∑ x ∈ J, c x • elem x := by
      rw [← hf_eq, Finsupp.sum]
      rw [← Finset.sum_fiberwise_of_maps_to (s := f.support) (t := J) (g := fun w =>
        if h : w ∈ { w | ∃ y, Valid y ∧ w = elem y } then Classical.choose h else (0, 0))
        (fun w hw => Finset.mem_image.mpr ⟨w, hw, rfl⟩)]
      refine Finset.sum_congr rfl fun x hx => ?_
      dsimp only [c]; rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun w hw => ?_
      have hw' := Finset.mem_filter.mp hw
      have hmem : w ∈ { w | ∃ y, Valid y ∧ w = elem y } := hf_supp (Finset.mem_coe.mpr hw'.1)
      have hspec := (Classical.choose_spec hmem).2
      rw [dite_eq_left hmem] at hw'
      rw [hw'.2] at hspec
      rw [hspec]
    rw [hv_sum, val_sum]
    exact Finset.sum_congr rfl fun x _ => FreeBosons.smul_val (c x) (elem x)
  -- Only states `elem x` of degree at most `d` occur in this sum, because their leading terms are linearly independent.
  have helem_deg : ∀ x, PolyDegLe (wMonPolyDeg x.1 + monoDeg x.2) (elem x).val ∧
      homogPart (wMonPolyDeg x.1 + monoDeg x.2) (elem x).val =
        MvPolynomial.rename ren2map (classicalPBW (𝕜 := 𝕜) 2 x.1) * MvPolynomial.monomial x.2 1 := by
    intro ⟨m, ν⟩
    have hren_deg : PolyDegLe (wMonPolyDeg m) (MvPolynomial.rename ren2map (evalMiuraPBW α 2 m).val) :=
      PolyDegLe_rename ren2map (evalMiuraPBW_top_deg α 2 m).1
    refine ⟨PolyDegLe_mul_monomial hren_deg ν, ?_⟩
    rw [homogPart_mul_monomial]
    congr 1
    -- An injective renaming of the variables commutes with the homogeneous components.
    have hren_homog : ∀ p : MvPolynomial (Fin 2 × ℕ) 𝕜,
        homogPart (wMonPolyDeg m) (MvPolynomial.rename ren2map p) =
          MvPolynomial.rename ren2map (homogPart (wMonPolyDeg m) p) := by
      intro p
      apply MvPolynomial.ext; intro μ
      rw [coeff_homogPart]
      have hren_coeff : ∀ q : MvPolynomial (Fin 2 × ℕ) 𝕜,
          (MvPolynomial.rename ren2map q).coeff μ =
            if h : ∃ μ₀ : (Fin 2 × ℕ) →₀ ℕ, μ₀.mapDomain ren2map = μ then q.coeff (Classical.choose h) else 0 := by
        intro q
        conv_lhs => rw [q.as_sum, map_sum]
        rw [MvPolynomial.coeff_sum]
        by_cases h : ∃ μ₀ : (Fin 2 × ℕ) →₀ ℕ, μ₀.mapDomain ren2map = μ
        · rw [dite_eq_left h]
          set μ₀ := Classical.choose h
          have hμ₀ : μ₀.mapDomain ren2map = μ := Classical.choose_spec h
          by_cases hm0 : μ₀ ∈ q.support
          · rw [Finset.sum_eq_single μ₀]
            · rw [MvPolynomial.rename_monomial, hμ₀, MvPolynomial.coeff_monomial, ite_eq_left rfl]
            · intro b _ hb0
              rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial]
              have hne : b.mapDomain ren2map ≠ μ := fun heq => hb0 (by
                rw [← hμ₀] at heq; exact Finsupp.mapDomain_injective hren2_inj heq)
              exact ite_eq_right hne
            · intro hnot; exact absurd hm0 hnot
          · rw [MvPolynomial.notMem_support_iff.mp hm0]
            exact Finset.sum_eq_zero fun b hb => by
              rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial]
              have hne : b.mapDomain ren2map ≠ μ := fun heq => hm0 (by
                rw [← hμ₀] at heq; exact (Finsupp.mapDomain_injective hren2_inj heq) ▸ hb)
              exact ite_eq_right hne
        · rw [dite_eq_right h]
          exact Finset.sum_eq_zero fun b _ => by
            rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial]
            exact ite_eq_right (fun heq => h ⟨b, heq⟩)
      rw [hren_coeff p, hren_coeff (homogPart (wMonPolyDeg m) p)]
      by_cases h : ∃ μ₀ : (Fin 2 × ℕ) →₀ ℕ, μ₀.mapDomain ren2map = μ
      · rw [dite_eq_left h, dite_eq_left h, coeff_homogPart]
        have hdeg_eq : monoDeg μ = monoDeg (Classical.choose h) := by
          conv_lhs => rw [← Classical.choose_spec h]
          rw [monoDeg, monoDeg, Finsupp.sum_mapDomain_index (by simp) (fun _ _ _ => rfl)]
        rw [hdeg_eq]
      · rw [dite_eq_right h, dite_eq_right h]; split_ifs <;> rfl
    rw [hren_homog, (evalMiuraPBW_top_deg α 2 m).2.2]
  have helem_map : ∀ x, Valid x →
      MvPolynomial.rename ren2map (classicalPBW (𝕜 := 𝕜) 2 x.1) * MvPolynomial.monomial x.2 1 =
        MvPolynomial.map (algebraMap ℚ 𝕜) (adjPairJetHom L k hk (MvPolynomial.monomial (pairMon x) 1)) := by
    intro x hx
    rw [hpairMon_img x hx, map_mul, MvPolynomial.map_rename, map_classicalPBW, MvPolynomial.map_monomial,
      map_one (algebraMap ℚ 𝕜)]
  let J' := J.filter (fun x => c x ≠ 0)
  have hle_d : ∀ x ∈ J', wMonPolyDeg x.1 + monoDeg x.2 ≤ d := by
    by_contra hgt
    push Not at hgt
    have hJ'_ne : J'.Nonempty := by rcases hgt with ⟨x, hx, _⟩; exact ⟨x, hx⟩
    let D := J'.sup (fun x => wMonPolyDeg x.1 + monoDeg x.2)
    obtain ⟨x₀, hx₀, hx₀D⟩ := Finset.exists_mem_eq_sup J' hJ'_ne (fun x => wMonPolyDeg x.1 + monoDeg x.2)
    have hD_gt : d < D := by
      rcases hgt with ⟨y, hy, hyd⟩
      exact lt_of_lt_of_le hyd (Finset.le_sup
        (f := fun z : WMonomial × ((Fin L × ℕ) →₀ ℕ) => wMonPolyDeg z.1 + monoDeg z.2) hy)
    have hhom0 : homogPart D v.val = 0 := homogPart_eq_zero_of_lt hD_gt hdeg
    rw [hv_eq, homogPart_sum] at hhom0
    have hfilt : ∑ x ∈ J, homogPart D (c x • (elem x).val) =
        ∑ x ∈ J'.filter (fun x => wMonPolyDeg x.1 + monoDeg x.2 = D),
          c x • MvPolynomial.map (algebraMap ℚ 𝕜) (adjPairJetHom L k hk (MvPolynomial.monomial (pairMon x) 1)) := by
      have hsub : J'.filter (fun x => wMonPolyDeg x.1 + monoDeg x.2 = D) ⊆ J :=
        (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun x hx => ?_
        have hdegx : wMonPolyDeg x.1 + monoDeg x.2 = D := (Finset.mem_filter.mp hx).2
        rw [homogPart_smul, ← hdegx, (helem_deg x).2, helem_map x (hJ_valid x (hsub hx))]
      · intro x hx hnot
        rw [homogPart_smul]
        by_cases hcx : c x = 0
        · rw [hcx, zero_smul]
        · have hx' : x ∈ J' := Finset.mem_filter.mpr ⟨hx, hcx⟩
          have hle : wMonPolyDeg x.1 + monoDeg x.2 ≤ D :=
            Finset.le_sup (f := fun z : WMonomial × ((Fin L × ℕ) →₀ ℕ) => wMonPolyDeg z.1 + monoDeg z.2) hx'
          have hne : wMonPolyDeg x.1 + monoDeg x.2 ≠ D := fun h => hnot (Finset.mem_filter.mpr ⟨hx', h⟩)
          rw [homogPart_eq_zero_of_lt (by omega) (helem_deg x).1, smul_zero]
    rw [hfilt] at hhom0
    have hcx0 : c x₀ = 0 := B.repr.injective (by
      rw [map_zero]; ext i
      have hc := congrArg (mvCoord B i) hhom0
      rw [mvCoord_sum, mvCoord_zero] at hc
      simp_rw [mvCoord_smul_map] at hc
      have hpull : ∑ x ∈ J'.filter (fun x => wMonPolyDeg x.1 + monoDeg x.2 = D),
            B.coord i (c x) • adjPairJetHom L k hk (MvPolynomial.monomial (pairMon x) 1) =
          adjPairJetHom L k hk (∑ x ∈ J'.filter (fun x => wMonPolyDeg x.1 + monoDeg x.2 = D),
            MvPolynomial.monomial (pairMon x) (B.coord i (c x))) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun x _ => by
          rw [← map_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hpull] at hc
      have hpre0 := (adjPairJetHom_inj_and_jetLt hk).1 (hc.trans (map_zero _).symm)
      have hcoeff := congrArg (fun p : MvPolynomial (Fin L × ℕ) ℚ => p.coeff (pairMon x₀)) hpre0
      rw [MvPolynomial.coeff_sum] at hcoeff
      rw [Finset.sum_eq_single x₀] at hcoeff
      · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl] at hcoeff
        simpa [Module.Basis.coord_apply] using hcoeff
      · intro y hy hyx
        rw [MvPolynomial.coeff_monomial]
        have hne : pairMon y ≠ pairMon x₀ := fun h =>
          hyx (hpairMon_inj y x₀ (hJ_valid y (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1)
            (hJ_valid x₀ (Finset.mem_filter.mp hx₀).1) h)
        exact ite_eq_right hne
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hx₀, hx₀D.symm⟩) hnot)
    exact (Finset.mem_filter.mp hx₀).2 hcx0
  -- So the component of `v` of degree `d` is a combination of the leading terms of the `elem x`, which lie in `B_k`.
  intro i
  rw [hv_eq, homogPart_sum, mvCoord_sum]
  refine (adjPairJetSubalg L k hk).sum_mem fun x hx => ?_
  rw [homogPart_smul]
  by_cases hcx : c x = 0
  · rw [hcx, zero_smul, mvCoord_zero]; exact (adjPairJetSubalg L k hk).zero_mem
  · have hx' : x ∈ J' := Finset.mem_filter.mpr ⟨hx, hcx⟩
    have hle := hle_d x hx'
    by_cases heq : wMonPolyDeg x.1 + monoDeg x.2 = d
    · rw [← heq, (helem_deg x).2, helem_map x (hJ_valid x hx), mvCoord_smul_map]
      exact (adjPairJetSubalg L k hk).smul_mem ⟨MvPolynomial.monomial (pairMon x) 1, rfl⟩ _
    · rw [homogPart_eq_zero_of_lt (by omega) (helem_deg x).1, smul_zero, mvCoord_zero]
      exact (adjPairJetSubalg L k hk).zero_mem

/-- For `L ≥ 2` the span `W_L` of the Miura monomials (`PBWSpan α L`) is the intersection of the vertex subalgebras
`A_k` (`adjPairSubalg α L k hk`), `0 ≤ k < L - 1`, each defined by a condition on the bosons `k` and `k + 1`. -/
theorem PBWSpan_eq_iInf_adjPairSubalg (α : 𝕜) {L : ℕ} (hL : 2 ≤ L) :
    PBWSpan α L = ⨅ (k : Fin (L - 1)), (adjPairSubalg α L k.1 (by omega)).carrier := by
  classical
  apply le_antisymm
  · exact le_iInf fun k => PBWSpan_le_adjPairSubalg α (by omega)
  · let B := Module.Basis.ofVectorSpace ℚ 𝕜
    have hind : ∀ (d : ℕ) (v : FreeBosons 𝕜 L (α + 1)),
        v ∈ (⨅ (k : Fin (L - 1)), (adjPairSubalg α L k.1 (by omega)).carrier) →
        PolyDegLe d v.val → v ∈ PBWSpan α L := by
      intro d
      induction d with
      | zero =>
        intro v _ hdeg
        have hvC : v = (v.val.coeff 0) • FreeBosons.vac := by
          apply FreeBosons.ext
          rw [FreeBosons.smul_val, FreeBosons.vac_val]
          apply MvPolynomial.ext; intro m
          rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_one, smul_eq_mul]
          by_cases hm0 : m = 0
          · subst hm0; simp
          · rw [ite_eq_right (Ne.symm hm0), mul_zero]
            by_contra hne
            have h0 := Nat.eq_zero_of_le_zero (hdeg m (MvPolynomial.mem_support_iff.mpr hne))
            obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hm0
            have hpos : 0 < m x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
            have hle : m x ≤ monoDeg m := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx
            omega
        rw [hvC]; exact Submodule.smul_mem _ _ (vac_mem_PBWSpan α L)
      | succ d ih =>
        intro v hv hdeg
        have hv_k : ∀ (k : ℕ) (hk : k + 1 < L), v ∈ (adjPairSubalg α L k hk).carrier := fun k hk =>
          (Submodule.mem_iInf _).mp hv ⟨k, by omega⟩
        -- By `jet_space_chevalley` the coordinates of the leading term of `v` are polynomials in the jets of the `e_s`.
        have hcheval : ∀ i, mvCoord B i (homogPart (d + 1) v.val) ∈ jetEsymmSubalg L := fun i =>
          jet_space_chevalley hL _ fun k hk =>
            mvCoord_homogPart_mem_adjPairJetSubalg α hk B (hv_k k hk) hdeg i
        obtain ⟨S, hrecon⟩ := mvCoord_reconstruct B (homogPart (d + 1) v.val)
        -- `P i` is such a polynomial for the coordinate `i`, and `w` is the corresponding sum of Miura monomials.
        let P (i) : MvPolynomial (Fin L × ℕ) ℚ := Classical.choose (hcheval i)
        have hP : ∀ i, jetEsymmHom L (P i) = mvCoord B i (homogPart (d + 1) v.val) :=
          fun i => Classical.choose_spec (hcheval i)
        let w : FreeBosons 𝕜 L (α + 1) :=
          ∑ i ∈ S, ∑ μ ∈ (P i).support.filter (fun μ => wMonPolyDeg (finToWMon L μ) = d + 1),
            (B i * algebraMap ℚ 𝕜 ((P i).coeff μ)) • evalMiuraPBW α L (finToWMon L μ)
        have hw_pbw : w ∈ PBWSpan α L :=
          Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun μ _ =>
            Submodule.smul_mem _ _ (evalMiuraPBW_mem_PBWSpan α L (inFilt_finToWMon L μ))
        have hw_deg : PolyDegLe (d + 1) w.val := by
          rw [val_sum]
          refine PolyDegLe_sum S _ fun i _ => ?_
          rw [val_sum]
          refine PolyDegLe_sum _ _ fun μ hμ => ?_
          rw [FreeBosons.smul_val]
          have hdegμ : wMonPolyDeg (finToWMon L μ) = d + 1 := (Finset.mem_filter.mp hμ).2
          exact PolyDegLe_smul _ (hdegμ ▸ (evalMiuraPBW_top_deg α L (finToWMon L μ)).1)
        have hw_hom : homogPart (d + 1) w.val = homogPart (d + 1) v.val := by
          rw [hrecon, val_sum, homogPart_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [val_sum, homogPart_sum]
          -- The coordinate `i` is a sum of classical monomials of degree `d + 1` with the coefficients of `P i`.
          have hmv_eq : mvCoord B i (homogPart (d + 1) v.val) =
              ∑ μ ∈ (P i).support.filter (fun μ => wMonPolyDeg (finToWMon L μ) = d + 1),
                ((P i).coeff μ) • classicalPBW (𝕜 := ℚ) L (finToWMon L μ) := by
            have hhom_id : homogPart (d + 1) (mvCoord B i (homogPart (d + 1) v.val)) =
                mvCoord B i (homogPart (d + 1) v.val) := by
              apply MvPolynomial.ext; intro m
              rw [coeff_homogPart, coeff_mvCoord, coeff_homogPart]
              split_ifs <;> simp
            rw [← hhom_id, ← hP i]
            conv_lhs => rw [(P i).as_sum, map_sum, homogPart_sum]
            rw [← Finset.sum_subset (Finset.filter_subset (fun μ => wMonPolyDeg (finToWMon L μ) = d + 1) (P i).support)]
            · refine Finset.sum_congr rfl fun μ hμ => ?_
              have hdegμ : wMonPolyDeg (finToWMon L μ) = d + 1 := (Finset.mem_filter.mp hμ).2
              have hje : jetEsymmHom L (MvPolynomial.monomial μ (1 : ℚ)) =
                  classicalPBW (𝕜 := ℚ) L (finToWMon L μ) := by
                have h := jetEsymmHom_monomial_wMonToFin L (inFilt_finToWMon L μ)
                rwa [wMonToFin_finToWMon] at h
              rw [show MvPolynomial.monomial μ ((P i).coeff μ) =
                    (P i).coeff μ • MvPolynomial.monomial μ (1 : ℚ) by
                  rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one],
                map_smul, hje, homogPart_smul,
                homogPart_eq_self_of_PolyDegEq (hdegμ ▸ PolyDegEq_classicalPBW L (finToWMon L μ))]
            · intro μ hμ hnot
              have hne : wMonPolyDeg (finToWMon L μ) ≠ d + 1 := fun h => hnot (Finset.mem_filter.mpr ⟨hμ, h⟩)
              have hje : jetEsymmHom L (MvPolynomial.monomial μ (1 : ℚ)) =
                  classicalPBW (𝕜 := ℚ) L (finToWMon L μ) := by
                have h := jetEsymmHom_monomial_wMonToFin L (inFilt_finToWMon L μ)
                rwa [wMonToFin_finToWMon] at h
              rw [show MvPolynomial.monomial μ ((P i).coeff μ) =
                    (P i).coeff μ • MvPolynomial.monomial μ (1 : ℚ) by
                  rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one],
                map_smul, hje, homogPart_smul]
              have hzero : homogPart (d + 1) (classicalPBW (𝕜 := ℚ) L (finToWMon L μ)) = 0 := by
                apply MvPolynomial.ext; intro m
                rw [coeff_homogPart]
                split_ifs with hm
                · by_contra hne0
                  have hne0' : (classicalPBW (𝕜 := ℚ) L (finToWMon L μ)).coeff m ≠ 0 := by
                    simpa using hne0
                  have hdegm := PolyDegEq_classicalPBW (𝕜 := ℚ) L (finToWMon L μ) m
                    (MvPolynomial.mem_support_iff.mpr hne0')
                  exact hne (hdegm.symm.trans hm)
                · simp
              rw [hzero, smul_zero]
          rw [hmv_eq, map_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun μ hμ => ?_
          have hdegμ : wMonPolyDeg (finToWMon L μ) = d + 1 := (Finset.mem_filter.mp hμ).2
          rw [FreeBosons.smul_val, homogPart_smul, ← hdegμ,
            (evalMiuraPBW_top_deg α L (finToWMon L μ)).2.2, ← map_classicalPBW,
            show (P i).coeff μ • classicalPBW (𝕜 := ℚ) L (finToWMon L μ) =
              MvPolynomial.C ((P i).coeff μ) * classicalPBW (𝕜 := ℚ) L (finToWMon L μ) by
                rw [MvPolynomial.C_mul'],
            map_mul, MvPolynomial.map_C, MvPolynomial.C_mul', smul_smul]
        have hsub_mem : v - w ∈ (⨅ (k : Fin (L - 1)), (adjPairSubalg α L k.1 (by omega)).carrier) :=
          Submodule.sub_mem _ hv ((le_iInf fun k => PBWSpan_le_adjPairSubalg α (by omega)) hw_pbw)
        have hsub_deg : PolyDegLe d (v - w).val := by
          refine PolyDegLe_pred_of_homogPart_zero
            (by rw [FreeBosons.sub_val]; exact PolyDegLe_sub hdeg hw_deg) ?_
          rw [FreeBosons.sub_val, sub_eq_add_neg, homogPart_add]
          have hneg : homogPart (d + 1) (-w.val) = -homogPart (d + 1) w.val := by
            apply MvPolynomial.ext; intro m
            rw [coeff_homogPart, MvPolynomial.coeff_neg, MvPolynomial.coeff_neg, coeff_homogPart]
            split_ifs <;> simp
          rw [hneg, hw_hom, add_neg_cancel]
        have hsub_pbw := ih (v - w) hsub_mem hsub_deg
        rw [show v = (v - w) + w by abel]
        exact Submodule.add_mem _ hsub_pbw hw_pbw
    intro v hv
    exact hind v.val.totalDegree v hv (PolyDegLe_totalDegree v.val)

/-- Without bosons (`L = 0`) the span of the Miura monomials is the whole space, which consists of the multiples of the
vacuum. -/
theorem PBWSpan_zero_eq_top (α : 𝕜) : PBWSpan α 0 = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hvC : v = (v.val.coeff 0) • FreeBosons.vac := by
    apply FreeBosons.ext
    rw [FreeBosons.smul_val, FreeBosons.vac_val]
    apply MvPolynomial.ext; intro m
    have hm0 : m = 0 := by ext ⟨i, _⟩; exact Fin.elim0 i
    subst hm0; simp
  rw [hvC]; exact Submodule.smul_mem _ _ (vac_mem_PBWSpan α 0)

/-- For one boson (`L = 1`) the span of the Miura monomials that contain only the field `U₁ = J₀` is the whole space of
states. -/
theorem PBWSpan_one_eq_top (α : 𝕜) : PBWSpan α 1 = ⊤ := by
  classical
  rw [eq_top_iff]
  have hind : ∀ (d : ℕ) (v : FreeBosons 𝕜 1 (α + 1)), PolyDegLe d v.val → v ∈ PBWSpan α 1 := by
    intro d
    induction d with
    | zero =>
      intro v hdeg
      have hvC : v = (v.val.coeff 0) • FreeBosons.vac := by
        apply FreeBosons.ext
        rw [FreeBosons.smul_val, FreeBosons.vac_val]
        apply MvPolynomial.ext; intro m
        rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_one, smul_eq_mul]
        by_cases hm0 : m = 0
        · subst hm0; simp
        · rw [ite_eq_right (Ne.symm hm0), mul_zero]
          by_contra hne
          have h0 := Nat.eq_zero_of_le_zero (hdeg m (MvPolynomial.mem_support_iff.mpr hne))
          obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hm0
          have hpos : 0 < m x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
          have hle : m x ≤ monoDeg m := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx
          omega
      rw [hvC]; exact Submodule.smul_mem _ _ (vac_mem_PBWSpan α 1)
    | succ d ih =>
      intro v hdeg
      -- For one boson the classical monomial for the multiplicities `μ` is `∏ (r!)^{μ(r)} x_{0,r}^{μ(r)}`.
      have hcl1 : ∀ μ : (Fin 1 × ℕ) →₀ ℕ,
          classicalPBW (𝕜 := 𝕜) 1 (finToWMon 1 μ) =
            algebraMap ℚ 𝕜 (∏ x ∈ μ.support, ((x.2.factorial : ℚ) ^ μ x)) •
              MvPolynomial.monomial μ (1 : 𝕜) := by
        intro μ
        rw [← map_classicalPBW, ← jetEsymmHom_monomial_wMonToFin 1 (inFilt_finToWMon 1 μ),
          wMonToFin_finToWMon]
        rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
          map_one, one_mul, Finsupp.prod, map_prod, map_prod, MvPolynomial.monomial_eq,
          map_one, one_mul, Finsupp.prod]
        have hstep : ∀ x : Fin 1 × ℕ,
            MvPolynomial.map (algebraMap ℚ 𝕜) (jetEsymmHom 1 (MvPolynomial.X x)) =
              algebraMap ℚ 𝕜 (x.2.factorial : ℚ) • (MvPolynomial.X x : MvPolynomial (Fin 1 × ℕ) 𝕜) := by
          rintro ⟨i, r⟩
          fin_cases i
          simp only [jetEsymmHom, MvPolynomial.aeval_X, Nat.zero_add]
          have hes : MvPolynomial.esymm (Fin 1) ℚ 1 = MvPolynomial.X 0 := by
            unfold MvPolynomial.esymm
            have hpc : (Finset.univ : Finset (Fin 1)).powersetCard 1 = {{0}} := by decide
            rw [hpc, Finset.sum_singleton, Finset.prod_singleton]
          rw [hes, MvPolynomial.rename_X]
          have hiter : ((FreeBosons.T_poly (𝕜 := ℚ) 1)^[r]) (MvPolynomial.X (0, 0)) =
              (r.factorial : ℚ) • MvPolynomial.X (0, r) := by
            have h := FreeBosons.iter_T_J_val (𝕜 := ℚ) (L := 1) (κ := 1) 0 r
            have hT : ∀ t (u : FreeBosons ℚ 1 1),
                (((FreeBosons.T (L := 1) (κ := 1))^[t]) u).val =
                  ((FreeBosons.T_poly (𝕜 := ℚ) 1)^[t]) u.val := fun t u => by
              induction t with
              | zero => rfl
              | succ t iht => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
                  FreeBosons.T_val, iht]
            rw [hT, FreeBosons.J_val] at h
            simpa using h
          rw [hiter, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.map_C,
            MvPolynomial.map_X, MvPolynomial.C_mul']
          rfl
        have hprod_smul : ∀ (s : Finset (Fin 1 × ℕ)),
            (∏ x ∈ s, MvPolynomial.map (algebraMap ℚ 𝕜) (jetEsymmHom 1 (MvPolynomial.X x)) ^ μ x) =
              algebraMap ℚ 𝕜 (∏ x ∈ s, (x.2.factorial : ℚ) ^ μ x)
                • ∏ x ∈ s, (MvPolynomial.X x : MvPolynomial (Fin 1 × ℕ) 𝕜) ^ μ x := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a t ha iht =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, iht,
              hstep a, smul_pow, map_mul, map_pow, smul_mul_smul_comm]
        simp_rw [map_pow]
        exact hprod_smul μ.support
      have hdeg1 : ∀ μ : (Fin 1 × ℕ) →₀ ℕ, wMonPolyDeg (finToWMon 1 μ) = monoDeg μ := by
        intro μ
        unfold wMonPolyDeg finToWMon monoDeg
        rw [Finsupp.sum_mapDomain_index (by simp) (fun _ _ _ => by ring)]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp [finNatEmbed]
      let c_inv (μ : (Fin 1 × ℕ) →₀ ℕ) : 𝕜 :=
        algebraMap ℚ 𝕜 (∏ x ∈ μ.support, ((x.2.factorial : ℚ) ^ μ x))⁻¹
      let w : FreeBosons 𝕜 1 (α + 1) :=
        ∑ μ ∈ (homogPart (d + 1) v.val).support,
          ((homogPart (d + 1) v.val).coeff μ * c_inv μ) • evalMiuraPBW α 1 (finToWMon 1 μ)
      have hw_pbw : w ∈ PBWSpan α 1 :=
        Submodule.sum_mem _ fun μ _ =>
          Submodule.smul_mem _ _ (evalMiuraPBW_mem_PBWSpan α 1 (inFilt_finToWMon 1 μ))
      have hw_deg : PolyDegLe (d + 1) w.val := by
        rw [val_sum]
        refine PolyDegLe_sum _ _ fun μ hμ => ?_
        rw [FreeBosons.smul_val]
        have hμdeg : monoDeg μ = d + 1 := by
          have hc := MvPolynomial.mem_support_iff.mp hμ
          rw [coeff_homogPart] at hc
          by_contra hne; rw [ite_eq_right hne] at hc; exact hc rfl
        exact PolyDegLe_smul _ (by rw [← hμdeg, ← hdeg1 μ]; exact (evalMiuraPBW_top_deg α 1 (finToWMon 1 μ)).1)
      have hw_hom : homogPart (d + 1) w.val = homogPart (d + 1) v.val := by
        rw [val_sum, homogPart_sum]
        conv_rhs => rw [(homogPart (d + 1) v.val).as_sum]
        refine Finset.sum_congr rfl fun μ hμ => ?_
        have hμdeg : monoDeg μ = d + 1 := by
          have hc := MvPolynomial.mem_support_iff.mp hμ
          rw [coeff_homogPart] at hc
          by_contra hne; rw [ite_eq_right hne] at hc; exact hc rfl
        have hev : homogPart (d + 1) (evalMiuraPBW α 1 (finToWMon 1 μ)).val =
            classicalPBW (𝕜 := 𝕜) 1 (finToWMon 1 μ) := by
          rw [← hμdeg, ← hdeg1 μ]
          exact (evalMiuraPBW_top_deg α 1 (finToWMon 1 μ)).2.2
        rw [FreeBosons.smul_val, homogPart_smul, hev, hcl1 μ, smul_smul]
        have hfac_ne : (∏ x ∈ μ.support, (x.2.factorial : ℚ) ^ μ x) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun x _ =>
            pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero x.2))
        have hcancel : (homogPart (d + 1) v.val).coeff μ * c_inv μ *
            algebraMap ℚ 𝕜 (∏ x ∈ μ.support, (x.2.factorial : ℚ) ^ μ x) =
            (homogPart (d + 1) v.val).coeff μ := by
          dsimp only [c_inv]
          rw [mul_assoc, ← map_mul, inv_mul_cancel₀ hfac_ne, map_one, mul_one]
        rw [hcancel, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      have hsub_deg : PolyDegLe d (v - w).val := by
        refine PolyDegLe_pred_of_homogPart_zero (by rw [FreeBosons.sub_val]; exact PolyDegLe_sub hdeg hw_deg) ?_
        rw [FreeBosons.sub_val, sub_eq_add_neg, homogPart_add]
        have hneg : homogPart (d + 1) (-w.val) = -homogPart (d + 1) w.val := by
          apply MvPolynomial.ext; intro m
          rw [coeff_homogPart, MvPolynomial.coeff_neg, MvPolynomial.coeff_neg, coeff_homogPart]
          split_ifs <;> simp
        rw [hneg, hw_hom, add_neg_cancel]
      rw [show v = (v - w) + w by abel]
      exact Submodule.add_mem _ (ih (v - w) hsub_deg) hw_pbw
  intro v _
  exact hind v.val.totalDegree v (PolyDegLe_totalDegree v.val)

/-- **The algebra of the Miura fields of `L` bosons.** The span `W_L` of the Miura monomials with fields of spin at most
`L` (`PBWSpan α L`) is a vertex subalgebra of the algebra of `L` free bosons of level `α + 1`, for every `L ≥ 0` and
every element `α` of a commutative `ℚ`-algebra. It is the rectangular W-algebra at matrix rank one (Gaiotto, Rapčák
and Zhou, arXiv:2309.16929, §3). -/
def wLSubalgebra (α : 𝕜) (L : ℕ) :
    VertexSubalgebra 𝕜 (FreeBosons 𝕜 L (α + 1)) where
  carrier := PBWSpan α L
  proj_mem' p _ ha := by
    cases p
    · rwa [VertexAlgebra.proj_even_eq]
    · rw [VertexAlgebra.odd_eq_zero]; exact Submodule.zero_mem _
  vac_mem' := vac_mem_PBWSpan α L
  T_mem' {a} ha := by
    rcases L with _ | _ | L'
    · rw [PBWSpan_zero_eq_top]; trivial
    · rw [PBWSpan_one_eq_top]; trivial
    · rw [PBWSpan_eq_iInf_adjPairSubalg α (by omega)] at ha ⊢
      exact (Submodule.mem_iInf _).mpr fun k =>
        (adjPairSubalg α (L' + 2) k.1 (by omega)).T_mem' ((Submodule.mem_iInf _).mp ha k)
  prod_mem' n {a b} ha hb := by
    rcases L with _ | _ | L'
    · rw [PBWSpan_zero_eq_top]; trivial
    · rw [PBWSpan_one_eq_top]; trivial
    · rw [PBWSpan_eq_iInf_adjPairSubalg α (by omega)] at ha hb ⊢
      exact (Submodule.mem_iInf _).mpr fun k =>
        (adjPairSubalg α (L' + 2) k.1 (by omega)).prod_mem' n
          ((Submodule.mem_iInf _).mp ha k) ((Submodule.mem_iInf _).mp hb k)

/-- The vertex subalgebra `W_L` (`wLSubalgebra α L`) is a vertex algebra: it has no odd part. -/
instance instVertexAlgebraWLSubalgebra (α : 𝕜) (L : ℕ) :
    VertexAlgebra 𝕜 (wLSubalgebra α L).carrier where
  odd_eq_zero x := Subtype.ext (VertexAlgebra.odd_eq_zero x.1)

/-- The Miura monomial of `m` as an element of the algebra `W_L` (`wLSubalgebra α L`), for a monomial `m` that contains
only fields of spin at most `L`. -/
def wLBasisVec (α : 𝕜) (L : ℕ) (x : { m : WMonomial // inFilt L m }) :
    (wLSubalgebra α L).carrier :=
  ⟨evalMiuraPBW α L x.1, evalMiuraPBW_mem_PBWSpan α L x.2⟩

/-- The basis of the algebra `W_L` (`wLSubalgebra α L`) that consists of the Miura monomials with fields of spin at
most `L` (`inFilt L m`), for every element `α` of a commutative `ℚ`-algebra. -/
def wL_pbw_basis (α : 𝕜) (L : ℕ) :
    Module.Basis { m : WMonomial // inFilt L m } 𝕜 (wLSubalgebra α L).carrier :=
  Module.Basis.mk
    (v := wLBasisVec α L)
    (by
      have hlin := evalMiuraPBW_linearIndependent_general α L
      rw [linearIndependent_iff'] at hlin ⊢
      intro s g hg
      have hval := congrArg Subtype.val hg
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, wLBasisVec, ZeroMemClass.coe_zero] at hval
      exact hlin s g hval)
    (by
      rintro ⟨v, hv⟩ _
      exact Submodule.span_induction
        (p := fun x hx => (⟨x, hx⟩ : (wLSubalgebra α L).carrier) ∈
          Submodule.span 𝕜 (Set.range (wLBasisVec α L)))
        (fun x hx => by
          rcases hx with ⟨m, hm, rfl⟩
          exact Submodule.subset_span ⟨⟨m, hm⟩, rfl⟩)
        (Submodule.zero_mem _)
        (fun _ _ _ _ ihx ihy => Submodule.add_mem _ ihx ihy)
        (fun c _ _ ihx => Submodule.smul_mem _ c ihx)
        hv)

/-- The element of the basis `wL_pbw_basis α L` with the label `m` is the Miura monomial of `m`. -/
theorem wL_pbw_basis_apply (α : 𝕜) (L : ℕ) (x : { m : WMonomial // inFilt L m }) :
    (wL_pbw_basis α L x).val = evalMiuraPBW α L x.1 := by
  simp [wL_pbw_basis, wLBasisVec]

end UniversalWSubalg

end W1Infinity.Fock
