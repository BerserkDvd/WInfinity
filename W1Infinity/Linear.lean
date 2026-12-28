module

public import W1Infinity.Corner

import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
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

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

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

variable (R) in
/-- The span of the vacuum and of the derivatives of a family of fields. -/
def linearPart {V : Type*} [AddCommGroup V] [Module R V] [VertexAlgebra R V] (g : ℕ → V) :
    Submodule R V :=
  Submodule.span R (insert (vac (𝕜 := R)) (Set.range fun p : ℕ × ℕ => ((T (𝕜 := R))^[p.2]) (g p.1)))

variable {V : Type*} [AddCommGroup V] [Module R V] [VertexAlgebra R V] {g : ℕ → V}

theorem vac_mem_linearPart : vac (𝕜 := R) ∈ linearPart R g :=
  Submodule.subset_span (Set.mem_insert _ _)

theorem iter_T_mem_linearPart (s r : ℕ) : ((T (𝕜 := R))^[r]) (g s) ∈ linearPart R g :=
  Submodule.subset_span (Set.mem_insert_of_mem _ ⟨(s, r), rfl⟩)

theorem T_mem_linearPart {x : V} (hx : x ∈ linearPart R g) : T (𝕜 := R) x ∈ linearPart R g := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases Set.mem_insert_iff.mp hx with rfl | ⟨p, rfl⟩
    · rw [T_vac]; exact zero_mem _
    · change T (𝕜 := R) (((T (𝕜 := R))^[p.2]) (g p.1)) ∈ _
      rw [← Function.iterate_succ_apply' (T (𝕜 := R))]
      exact iter_T_mem_linearPart _ _
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- If the singular products of the family are linear, its linear part is closed under all products
`a₍ₙ₎b` with `n ≥ 0`. -/
theorem linearPart_closed (h : ∀ s t n : ℕ, prod (𝕜 := R) (n : ℤ) (g s) (g t) ∈ linearPart R g)
    {x y : V} (hx : x ∈ linearPart R g) (hy : y ∈ linearPart R g) (n : ℕ) :
    prod (𝕜 := R) (n : ℤ) x y ∈ linearPart R g := by
  -- derivatives in the second argument
  have h1 : ∀ (s t r n : ℕ), prod (𝕜 := R) (n : ℤ) (g s) (((T (𝕜 := R))^[r]) (g t)) ∈
      linearPart R g := by
    intro s t r
    induction r with
    | zero => exact h s t
    | succ r ih =>
      intro n
      rw [Function.iterate_succ_apply', prod_T_right]
      refine add_mem (T_mem_linearPart (ih n)) ?_
      cases n with
      | zero => rw [Nat.cast_zero, Int.cast_zero, zero_smul]; exact zero_mem _
      | succ n =>
        have e : ((n + 1 : ℕ) : ℤ) - 1 = n := by push_cast; ring
        rw [e]; exact Submodule.smul_mem _ _ (ih n)
  -- derivatives in the first argument
  have h2 : ∀ (s t r r' n : ℕ), prod (𝕜 := R) (n : ℤ) (((T (𝕜 := R))^[r]) (g s))
      (((T (𝕜 := R))^[r']) (g t)) ∈ linearPart R g := by
    intro s t r r'
    induction r with
    | zero => exact h1 s t r'
    | succ r ih =>
      intro n
      rw [Function.iterate_succ_apply', prod_T_left]
      cases n with
      | zero => rw [Nat.cast_zero, Int.cast_zero, neg_zero, zero_smul]; exact zero_mem _
      | succ n =>
        have e : ((n + 1 : ℕ) : ℤ) - 1 = n := by push_cast; ring
        rw [e]; exact Submodule.smul_mem _ _ (ih n)
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
  | add x x' _ _ hx hx' => rw [map_add, LinearMap.add_apply]; exact add_mem hx hx'
  | smul c x _ hx => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c hx
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | zero => rw [map_zero]; exact zero_mem _
    | add y y' _ _ hy hy' => rw [map_add]; exact add_mem hy hy'
    | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ c hy
    | mem y hy =>
      rcases Set.mem_insert_iff.mp hx with rfl | ⟨p, rfl⟩
      · rw [vac_prod_ne _ _ (by omega)]; exact zero_mem _
      · rcases Set.mem_insert_iff.mp hy with rfl | ⟨q, rfl⟩
        · rw [prod_vac_nonneg _ _ (Int.natCast_nonneg n)]; exact zero_mem _
        · exact h2 _ _ _ _ _

/-- Generation and linearity are preserved by surjective homomorphisms. -/
theorem linear_transport {V' : Type*} [AddCommGroup V'] [Module R V'] [VertexAlgebra R V']
    (E : VertexAlgHom R V V') (hE : Function.Surjective E) (hgen : allWords R g = ⊤)
    (h : ∀ s t n : ℕ, prod (𝕜 := R) (n : ℤ) (g s) (g t) ∈ linearPart R g) :
    allWords R (fun s => E (g s)) = ⊤ ∧ ∀ s t n : ℕ,
      prod (𝕜 := R) (n : ℤ) (E (g s)) (E (g t)) ∈ linearPart R fun s => E (g s) := by
  have hh := isVertexHom_of_hom E
  constructor
  · have key : ∀ y ∈ allWords R g, E y ∈ allWords R fun s => E (g s) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | zero => rw [map_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
      | mem x hx =>
        obtain ⟨l, rfl⟩ := hx
        exact Submodule.subset_span ⟨l, (hh.map_modeWord g l).symm⟩
    refine top_unique fun x _ => ?_
    obtain ⟨y, rfl⟩ := hE x
    exact key y (hgen ▸ Submodule.mem_top)
  · intro s t n
    rw [← VertexAlgHom.map_prod]
    have key : ∀ x ∈ linearPart R g, E x ∈ linearPart R fun s => E (g s) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | zero => rw [map_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
      | mem x hx =>
        rcases Set.mem_insert_iff.mp hx with rfl | ⟨p, rfl⟩
        · rw [VertexAlgHom.map_vac]; exact vac_mem_linearPart
        · change E (((T (𝕜 := R))^[p.2]) (g p.1)) ∈ _
          rw [hom_iter_T]
          exact iter_T_mem_linearPart (g := fun s => E (g s)) _ _
    exact key _ (h s t n)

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
  linearPart_closed (prod_gen_mem_linearPart h ψ) hx hy n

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
