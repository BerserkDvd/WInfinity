module

public import W1Infinity.Corner
public import VertexAlgebraTools.Basic.LinearProducts

import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Tactic.Ring

/-!
# The linear degenerations

In a singular product `u_s₍ₙ₎u_t`, `n ≥ 0`, the coefficient of a monomial with `k ≥ 1` letters is divisible by
`(ε₁ε₂)^(k-1)` (`pow_dvd_coeff`). Hence at `ε₁ = 0` or `ε₂ = 0` the operator products of the generators are linear: the
span of the vacuum and of the fields `∂ʳu_s` is closed under all products `a₍ₙ₎b` with `n ≥ 0` (`linearPart_prod_mem`).
So their modes and the central elements span a Lie algebra. For `ε₁ = 0` and invertible `ε₂` it is the linear `W_{1+∞}`
of Pope, Romans and Shen (Phys. Lett. B 242 (1990) 401), a central extension of the differential operators on the
circle: Gaiotto, Rapčák and Zhou, arXiv:2309.16929v3, Proposition 4.9.1, Procházka, arXiv:1512.07178, §3 (not proved
here). By triality the products are linear also at `ε₃ = 0`, for another set of generators (`exists_linear_generators`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools W1Infinity.Fock VertexSuperAlgebra

/-! ### Divisibility of the normalized structure constants -/

section Constants

variable {R : Type*} [CommRing R] [Algebra ℚ R] (A : Subalgebra ℚ R) {a b : Rˣ} {ψ : R}

/-- Up to powers of `ε₁`, the coefficient of a monomial with `k ≥ 1` letters in a singular product
of generators is `ε₂^(k-1)` times a polynomial. -/
theorem exists_pow_mul_normConst_eq (ha : (a : R) ∈ A) (hb : (b : R) ∈ A) (hψ : ψ ∈ A)
    {n : ℤ} (hn : 0 ≤ n) (s t : ℕ) (m : WMonomial) (hm : 1 ≤ genCount m) :
    ∃ M : ℕ, ∃ x ∈ A, (a : R) ^ M * normConst a b (lamOf (a : R) b ψ) n
      (Finsupp.single (s, 0) 1) (Finsupp.single (t, 0) 1) m = (b : R) ^ (genCount m - 1) * x := by
  have hainv : (a : R) * ((a⁻¹ : Rˣ) : R) = 1 := Units.mul_inv _
  have hbinv : (b : R) * ((b⁻¹ : Rˣ) : R) = 1 := Units.mul_inv _
  obtain ⟨Q, hQ⟩ := alpha_dvd_structConst hn (Finsupp.single (s, 0) 1) (Finsupp.single (t, 0) 1) m
  obtain ⟨M, hM⟩ := exists_pow_mul_eval_mem A ha hb hψ Q
  obtain ⟨g, hg⟩ : ∃ g, genCount m = g + 1 := ⟨genCount m - 1, by omega⟩
  refine ⟨M + 1 + lowSpin m, -((a : R) ^ (s + t) * ((a : R) ^ M *
    eval2Param (alphaOf a b) (lamOf (a : R) b ψ) Q)), neg_mem (mul_mem (pow_mem ha _) hM), ?_⟩
  unfold normConst
  rw [monUnit_single, monUnit_single, monUnit_eq a b m, mul_inv, inv_pow, inv_inv, ← inv_pow, hQ,
    map_mul, map_add, map_one, eval2Param_X0, hg, Nat.add_sub_cancel]
  unfold genUnit
  simp only [Units.val_mul, Units.val_pow_eq_pow_val]
  generalize eval2Param (alphaOf a b) (lamOf (a : R) b ψ) Q = v
  have h1 : (a : R) ^ lowSpin m * ((a⁻¹ : Rˣ) : R) ^ lowSpin m = 1 := by
    rw [← mul_pow, hainv, one_pow]
  unfold alphaOf
  have e1 : (a : R) ^ (M + 1 + lowSpin m) * ((a : R) ^ s * ((b⁻¹ : Rˣ) : R) *
      ((a : R) ^ t * ((b⁻¹ : Rˣ) : R)) * (((a⁻¹ : Rˣ) : R) ^ lowSpin m * (b : R) ^ (g + 1)) *
      ((-1 - (b : R) * ((a⁻¹ : Rˣ) : R) + 1) * v)) =
      -((a : R) ^ lowSpin m * ((a⁻¹ : Rˣ) : R) ^ lowSpin m) * ((a : R) * ((a⁻¹ : Rˣ) : R)) *
        ((b : R) * ((b⁻¹ : Rˣ) : R)) ^ 2 * ((b : R) ^ g * ((a : R) ^ (s + t) * ((a : R) ^ M * v))) := by
    ring
  rw [e1, h1, hainv, hbinv]
  ring

end Constants

section Polynomials

open Par

/-- Each singular structure constant of two generators is a polynomial. For a monomial with `k ≥ 1` letters it is
divisible by `(ε₁ε₂)^(k-1)`. -/
theorem exists_normConst_eq {n : ℤ} (hn : 0 ≤ n) (s t : ℕ) (m : WMonomial) :
    ∃ f : Par, algebraMap Par ParLoc f =
      normConst E₁ E₂ Λ n (Finsupp.single (s, 0) 1) (Finsupp.single (t, 0) 1) m ∧
      (e₁ * e₂) ^ (genCount m - 1) ∣ f := by
  obtain ⟨f, hf⟩ := normConst_mem hn s t m
  change algebraMap Par ParLoc f = _ at hf
  refine ⟨f, hf, ?_⟩
  rcases Nat.eq_zero_or_pos (genCount m) with h0 | hpos
  · rw [h0]; exact one_dvd _
  have h1 : (E₁ : ParLoc) ∈ intRange := mem_intRange.mpr ⟨e₁, coe_E₁.symm⟩
  have h2 : (E₂ : ParLoc) ∈ intRange := mem_intRange.mpr ⟨e₂, coe_E₂.symm⟩
  have h3 : Ψ ∈ intRange := ⟨ψ, rfl⟩
  obtain ⟨M, x, ⟨p, hp⟩, hx⟩ := exists_pow_mul_normConst_eq intRange h1 h2 h3 hn s t m hpos
  obtain ⟨N, y, ⟨q, hq⟩, hy⟩ := exists_pow_mul_normConst_eq intRange h2 h1 h3 hn s t m hpos
  change algebraMap Par ParLoc p = x at hp
  change algebraMap Par ParLoc q = y at hq
  rw [Λ_symm, ← normConst_symm] at hy
  -- the two equations are equations of polynomials
  have e2 : e₁ ^ M * f = e₂ ^ (genCount m - 1) * p := by
    apply parLoc_injective
    rw [map_mul, map_mul, map_pow, map_pow, hf, hp, ← coe_E₁, ← coe_E₂]; exact hx
  have e1 : e₂ ^ N * f = e₁ ^ (genCount m - 1) * q := by
    apply parLoc_injective
    rw [map_mul, map_mul, map_pow, map_pow, hf, hq, ← coe_E₁, ← coe_E₂]; exact hy
  have not21 : ¬ e₂ ∣ e₁ := by
    unfold e₁ e₂; rw [MvPolynomial.X_dvd_X]; decide
  have d2 : e₂ ^ (genCount m - 1) ∣ f :=
    e₂_prime.pow_dvd_of_dvd_mul_left _ (fun h => not21 (e₂_prime.dvd_of_dvd_pow h)) ⟨p, e2⟩
  have d1 : e₁ ^ (genCount m - 1) ∣ f :=
    e₁_prime.pow_dvd_of_dvd_mul_left _ (fun h => not_e₁_dvd_e₂ (e₁_prime.dvd_of_dvd_pow h)) ⟨q, e1⟩
  obtain ⟨g, hg⟩ := d2
  rw [mul_pow, hg, mul_comm (e₁ ^ _)]
  refine mul_dvd_mul_left _ ?_
  rw [hg] at d1
  rcases Nat.eq_zero_or_pos (genCount m - 1) with h0 | _
  · rw [h0]; exact one_dvd _
  exact e₁_prime.pow_dvd_of_dvd_mul_left _
    (fun h => not_e₁_dvd_e₂ (e₁_prime.dvd_of_dvd_pow h)) d1

/-- Divisibility for the products of the lattice. -/
theorem pow_dvd_latticeProd {n : ℤ} (hn : 0 ≤ n) (s t : ℕ) (m : WMonomial) :
    (e₁ * e₂) ^ (genCount m - 1) ∣
      latticeProd n (Finsupp.single (Finsupp.single (s, 0) 1) 1)
        (Finsupp.single (Finsupp.single (t, 0) 1) 1) m := by
  classical
  choose f hf hdvd using exists_normConst_eq hn s t
  have h : latticeProd n (Finsupp.single (Finsupp.single (s, 0) 1) 1)
      (Finsupp.single (Finsupp.single (t, 0) 1) 1) =
      if n + 1 ≤ (wMonWeight (Finsupp.single (s, 0) 1) : ℤ) +
          (wMonWeight (Finsupp.single (t, 0) 1) : ℤ) then
        ∑ m : WMonomialOfWeight (prodWeight n (Finsupp.single (s, 0) 1) (Finsupp.single (t, 0) 1)),
          Finsupp.single m.1 (f m.1) else 0 := by
    apply latticeMap_injective
    rw [latticeMap_prod, latticeMap_single, latticeMap_single, map_one, one_smul, one_smul,
      prod_locBasis]
    split
    · rw [map_sum]
      exact Finset.sum_congr rfl fun m _ => by rw [latticeMap_single, hf]
    · rw [map_zero]
  rw [h]
  split
  · rw [Finsupp.finsetSum_apply]
    refine Finset.dvd_sum fun m' _ => ?_
    by_cases hm : m = m'.1
    · rw [hm, Finsupp.single_eq_same]; exact hdvd _
    · rw [Finsupp.single_eq_of_ne hm]; exact dvd_zero _
  · exact dvd_zero _

end Polynomials

namespace W1Inf

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- **The coefficient of a monomial with `k ≥ 1` letters in `u_s₍ₙ₎u_t`, `n ≥ 0`, is divisible by
`(ε₁ε₂)^(k-1)`.** -/
theorem pow_dvd_coeff (ε₁ ε₂ ψ : R) {n : ℤ} (hn : 0 ≤ n) (s t : ℕ) (m : WMonomial) :
    (ε₁ * ε₂) ^ (genCount m - 1) ∣
      (prod (𝕜 := R) n (gen ε₁ ε₂ ψ s) (gen ε₁ ε₂ ψ t)).coeff m := by
  rw [gen_eq_basis, gen_eq_basis, prod_eq_product, product_basis, spec_coeff]
  have h := map_dvd (paramHom ε₁ ε₂ ψ) (pow_dvd_latticeProd hn s t m)
  rwa [map_pow, map_mul, paramHom_e₁, paramHom_e₂] at h

/-! ### The linear algebra -/

section LinearPart

variable {V : Type*} [AddCommGroup V] [Module R V] [VertexAlgebra R V] {g : ℕ → V}

/-- Generation and linearity are preserved by surjective homomorphisms. -/
theorem linear_transport {V' : Type*} [AddCommGroup V'] [Module R V'] [VertexAlgebra R V']
    (E : VertexAlgHom R V V') (hE : Function.Surjective E) (hgen : allWords R g = ⊤)
    (h : ∀ s t n : ℕ, prod (𝕜 := R) (n : ℤ) (g s) (g t) ∈ linearPart R g) :
    allWords R (fun s => E (g s)) = ⊤ ∧ ∀ s t n : ℕ,
      prod (𝕜 := R) (n : ℤ) (E (g s)) (E (g t)) ∈ linearPart R fun s => E (g s) := by
  have h1 : allWords R g ≤ (allWords R fun s => E (g s)).comap E.toLinearMap := by
    refine allWords_le ?_ fun i r x hx => ?_
    · change E (vac (𝕜 := R)) ∈ allWords R _
      rw [E.map_vac]
      exact vac_mem_allWords _
    · change E (prod (𝕜 := R) (-1 - (r : ℤ)) (g i) x) ∈ allWords R _
      rw [E.map_prod]
      exact creation_mem_allWords (g := fun s => E (g s)) i r hx
  have h2 : linearPart R g ≤ (linearPart R fun s => E (g s)).comap E.toLinearMap := by
    refine Submodule.span_le.mpr (Set.insert_subset ?_ (Set.range_subset_iff.mpr fun p => ?_))
    · change E (vac (𝕜 := R)) ∈ linearPart R fun s => E (g s)
      rw [E.map_vac]
      exact vac_mem_linearPart
    · change E ((T (𝕜 := R))^[p.2] (g p.1)) ∈ linearPart R fun s => E (g s)
      rw [hom_iter_T]
      exact iter_T_mem_linearPart (g := fun s => E (g s)) _ _
  refine ⟨top_unique fun x _ => ?_, fun s t n => ?_⟩
  · obtain ⟨y, rfl⟩ := hE x
    exact h1 (hgen ▸ Submodule.mem_top)
  · rw [← VertexAlgHom.map_prod]
    exact h2 (h s t n)

end LinearPart

theorem eq_single_of_genCount {m : WMonomial} (h : genCount m = 1) :
    ∃ p, m = Finsupp.single p 1 := by
  obtain ⟨p, hp⟩ : ∃ p, m p ≠ 0 := by
    by_contra h'
    push Not at h'
    have : m = 0 := Finsupp.ext h'
    rw [this] at h
    exact absurd h (by simp [genCount])
  refine ⟨p, ?_⟩
  have h1 : m - Finsupp.single p 1 + Finsupp.single p 1 = m := Finsupp.sub_add_single_one_cancel hp
  have h2 : genCount (m - Finsupp.single p 1) + 1 = genCount m := by
    conv_rhs => rw [← h1]
    unfold genCount
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  rw [← h1, genCount_eq_zero (by omega : genCount (m - Finsupp.single p 1) = 0), zero_add]

/-- **Linear degeneration.** If `ε₁ε₂ = 0`, the singular products of the generators are linear. -/
theorem prod_gen_mem_linearPart {ε₁ ε₂ : R} (h : ε₁ * ε₂ = 0) (ψ : R) (s t n : ℕ) :
    prod (𝕜 := R) (n : ℤ) (gen ε₁ ε₂ ψ s) (gen ε₁ ε₂ ψ t) ∈ linearPart R (gen ε₁ ε₂ ψ) := by
  rw [eq_sum_basis (prod (𝕜 := R) (n : ℤ) (gen ε₁ ε₂ ψ s) (gen ε₁ ε₂ ψ t))]
  refine Submodule.sum_mem _ fun m hm => ?_
  rcases Nat.lt_or_ge (genCount m) 2 with hc | hc
  · refine Submodule.smul_mem _ _ ?_
    rcases Nat.eq_zero_or_pos (genCount m) with h0 | h1
    · rw [genCount_eq_zero h0, ← vac_eq_basis]; exact vac_mem_linearPart
    · obtain ⟨p, rfl⟩ := eq_single_of_genCount (by omega : genCount m = 1)
      rw [basis_eq_derivWord, wMonList_single_one, derivWord_cons, derivWord_nil, prod_neg_one_vac]
      exact iter_T_mem_linearPart _ _
  · exfalso
    have h1 := pow_dvd_coeff ε₁ ε₂ ψ (Int.natCast_nonneg n) s t m
    rw [h, zero_pow (by omega), zero_dvd_iff] at h1
    exact Finsupp.mem_support_iff.mp hm h1

/-- At `ε₁ε₂ = 0` the span of the vacuum and of the fields `∂ʳu_s` is closed under the products
`a₍ₙ₎b`, `n ≥ 0`. -/
theorem linearPart_prod_mem {ε₁ ε₂ : R} (h : ε₁ * ε₂ = 0) (ψ : R) {x y : W1Inf R ε₁ ε₂ ψ}
    (hx : x ∈ linearPart R (gen ε₁ ε₂ ψ)) (hy : y ∈ linearPart R (gen ε₁ ε₂ ψ)) (n : ℕ) :
    prod (𝕜 := R) (n : ℤ) x y ∈ linearPart R (gen ε₁ ε₂ ψ) :=
  VertexAlgebraTools.linearPart_prod_mem (prod_gen_mem_linearPart h ψ) hx hy n

/-- If one of the three parameters vanishes, `W_{1+∞}` is generated by a family of fields of spins
`1, 2, 3, …` with linear singular products. -/
theorem exists_linear_generators {ε₁ ε₂ : R} (ψ : R) (h : ε₁ * ε₂ = 0 ∨ eps₃ ε₁ ε₂ = 0) :
    ∃ g : ℕ → W1Inf R ε₁ ε₂ ψ, allWords R g = ⊤ ∧
      (∀ s, prod (𝕜 := R) 1 (stress ε₁ ε₂ ψ) (g s) = ((s : R) + 1) • g s) ∧
      ∀ s t n : ℕ, prod (𝕜 := R) (n : ℤ) (g s) (g t) ∈ linearPart R g := by
  rcases h with h | h
  · exact ⟨gen ε₁ ε₂ ψ, allWords_gen ε₁ ε₂ ψ, stress_one_gen ε₁ ε₂ ψ, prod_gen_mem_linearPart h ψ⟩
  · -- transport from the parameters `(ε₂, ε₃)`, where `ε₂ε₃ = 0`
    have h0 : ε₁ + ε₂ + eps₃ ε₁ ε₂ = 0 := by unfold eps₃; ring
    have h2 : ε₂ * eps₃ ε₁ ε₂ = 0 := by rw [h, mul_zero]
    have hT := rotate₁_lowSpin ε₁ ε₂ (eps₃ ε₁ ε₂) h0 ψ 1
    obtain ⟨h3, h4⟩ := linear_transport (rotate₁ ε₁ ε₂ (eps₃ ε₁ ε₂) h0 ψ).hom
      (rotate₁ ε₁ ε₂ (eps₃ ε₁ ε₂) h0 ψ).toLinearEquiv.surjective
      (allWords_gen ε₂ (eps₃ ε₁ ε₂) ψ) (prod_gen_mem_linearPart h2 ψ)
    refine ⟨_, h3, fun s => ?_, h4⟩
    have h1 := congrArg (rotate₁ ε₁ ε₂ (eps₃ ε₁ ε₂) h0 ψ).hom
      (stress_one_gen ε₂ (eps₃ ε₁ ε₂) ψ s)
    rw [VertexAlgHom.map_prod, map_smul] at h1
    refine Eq.trans ?_ h1
    exact congrArg (fun x => prod (𝕜 := R) 1 x _) hT.symm

end W1Inf

end W1Infinity
