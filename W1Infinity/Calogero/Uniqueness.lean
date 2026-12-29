module

public import W1Infinity.Calogero.Hamiltonian
public import W1Infinity.Correlators.InverseDifferences

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Uniqueness of the operators that commute with a Calogero Hamiltonian

An operator `A ∂^λ` with `A = 1 + ⋯` is *normalized* if the coefficient of `∂^(-s)` in `A` is a homogeneous polynomial
of degree `|s| = s₁ + ⋯ + sₙ` in the inverse differences `1/(xᵢ - xⱼ)` (`IsNormalized`).

`eq_of_commutesWith`: for given exponents `λ₁, …, λₙ` at most one normalized operator commutes with the Hamiltonian
`∑ᵢ eᵢ ∂ᵢ² - ∑_{i≠j} cᵢⱼ (xᵢ - xⱼ)⁻²`, if the `eᵢ` are invertible. The couplings `cᵢⱼ` are arbitrary.

## Proof

Let `U` be the difference of two such operators, and let `σ(x, ξ)` be its leading symbol, of order `-j` with `j ≥ 1`.
The leading part of the equation for `U` is `∑ᵢ eᵢ ξᵢ ∂σ/∂xᵢ = 0`: the symbol is constant along the free motion
`xᵢ → xᵢ + t eᵢξᵢ`. Its coefficients are homogeneous of degree `j` in the `1/(xᵢ - xⱼ)`, so it tends to zero for
`t → ∞`, and it vanishes (`eq_zero_of_flow`). In algebraic terms, let `Δ` be the product of the `M` differences
`xᵢ - xⱼ`, `i < j`. Then `Δʲσ` is a polynomial of degree at most `j(M-1)` in `t`, but `Δʲ` has the degree `jM`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Calogero

open W1Infinity.Algebra W1Infinity.Configuration PsiDS

/-! ### Derivations that are nilpotent on polynomials -/

section Nilpotent

variable {𝕜 S : Type*} [CommRing 𝕜] [CommRing S] [Algebra 𝕜 S] {E : S →ₗ[𝕜] S}

/-- `E^(m+1) f = E (E^m f)`. -/
theorem pow_succ_apply (E : S →ₗ[𝕜] S) (m : ℕ) (f : S) : (E ^ (m + 1)) f = E ((E ^ m) f) := by rw [pow_succ']; rfl

variable (hE : ∀ f g, E (f * g) = E f * g + f * E g)
include hE

/-- The powers of a derivation `E` on a product with an element `y` such that `E² y = 0`. -/
theorem pow_linear_mul {y : S} (hy : E (E y) = 0) (f : S) (m : ℕ) :
    (E ^ (m + 1)) (y * f) = y * (E ^ (m + 1)) f + ((m + 1 : ℕ) : S) * (E y * (E ^ m) f) := by
  have hc (l : ℕ) (g : S) : E ((l : S) * g) = (l : S) * E g := by
    rw [← map_natCast (algebraMap 𝕜 S), ← Algebra.smul_def, map_smul, Algebra.smul_def]
  induction m with
  | zero =>
    rw [zero_add, pow_one, pow_zero, Nat.cast_one, one_mul, add_comm, hE]
    rfl
  | succ m ih =>
    rw [pow_succ_apply, ih, map_add, hc, hE, hE, hy, pow_succ_apply E (m + 1), pow_succ_apply E m]
    push_cast
    ring

/-- The powers of a derivation on a product with a constant. -/
theorem pow_mul_const {g : S} (hg : E g = 0) (f : S) (m : ℕ) : (E ^ m) (f * g) = (E ^ m) f * g := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ_apply, ih, hE, hg, mul_zero, add_zero, pow_succ_apply]

/-- `E^M (y₁ ⋯ y_M) = M! E(y₁) ⋯ E(y_M)`, if `E² yₖ = 0` for all `k`. -/
theorem pow_card_prod {ι : Type*} (s : Finset ι) (y : ι → S) (hy : ∀ i ∈ s, E (E (y i)) = 0) :
    (E ^ s.card) (∏ i ∈ s, y i) = (s.card.factorial : S) * ∏ i ∈ s, E (y i) ∧
      (E ^ (s.card + 1)) (∏ i ∈ s, y i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := hE 1 1
    rw [mul_one, mul_one, one_mul] at h
    refine ⟨by simp, ?_⟩
    rw [Finset.prod_empty, pow_succ_apply]
    exact left_eq_add.mp h
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => hy i (Finset.mem_insert_of_mem hi)
    have h3 := hy a (Finset.mem_insert_self a s)
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, Finset.prod_insert ha]
    refine ⟨?_, ?_⟩
    · rw [pow_linear_mul hE h3, h2, h1, Nat.factorial_succ]
      push_cast
      ring
    · rw [pow_linear_mul hE h3, pow_succ_apply E (s.card + 1), h2, map_zero, mul_zero, mul_zero, mul_zero, add_zero]

end Nilpotent

variable {𝕜 : Type*} [CommRing 𝕜] {n : ℕ}

/-! ### Polynomials in the inverse differences -/

/-- An iterated derivative raises the degree by its order. -/
theorem iterMulti_mem_invSpan (r : Fin n → ℕ) : ∀ {d : ℕ} {f : ConfigRing n 𝕜}, f ∈ invSpan 𝕜 n ^ d →
    (CommDerivFamily.configRing n 𝕜).iterMulti r f ∈ invSpan 𝕜 n ^ (d + natWeight r) := by
  obtain ⟨m, hm⟩ : ∃ m, natWeight r = m := ⟨_, rfl⟩
  induction m generalizing r with
  | zero =>
    intro d f hf
    rw [natWeight_eq_zero_iff] at hm
    subst hm
    rwa [CommDerivFamily.iterMulti_zero, natWeight_zero, add_zero]
  | succ m ih =>
    intro d f hf
    obtain ⟨i, hi⟩ : ∃ i, r i ≠ 0 := by
      by_contra! h
      rw [natWeight_eq_zero_iff.mpr (funext h)] at hm
      omega
    have h1 : r = (r - Pi.single i 1) + Pi.single i 1 := funext fun j => by
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [Pi.single_eq_of_ne hj]
    have h2 : natWeight (r - Pi.single i 1) = m := by
      have := congrArg natWeight h1
      rw [natWeight_add, natWeight_single] at this
      omega
    rw [h1, CommDerivFamily.iterMulti_add, CommDerivFamily.iterMulti_single_one, natWeight_add, natWeight_single, h2,
      show d + (m + 1) = d + 1 + m by omega, ← h2]
    exact ih _ h2 (pderiv_mem_invSpan i hf)

/-! ### Clearing denominators -/

variable (𝕜 n) in
/-- The span of the differences `xᵢ - xⱼ`. -/
def diffSpan : Submodule 𝕜 (ConfigRing n 𝕜) :=
  Submodule.span 𝕜 {a | ∃ i j, a = ConfigRing.z i - ConfigRing.z j}

variable (𝕜 n) in
/-- The product of the differences `xᵢ - xⱼ`, `i < j`. -/
def diffProd : ConfigRing n 𝕜 := ∏ p ∈ orderedPairs n, (ConfigRing.z p.1 - ConfigRing.z p.2)

/-- A product of elements of a subspace `N` lies in the power of `N`. -/
theorem prod_mem_pow {ι A : Type*} [CommRing A] [Algebra 𝕜 A] (N : Submodule 𝕜 A) (s : Finset ι) (f : ι → A)
    (h : ∀ i ∈ s, f i ∈ N) : ∏ i ∈ s, f i ∈ N ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.card_empty, pow_zero]; exact Submodule.one_le.mp le_rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact Submodule.mul_mem_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The product of all differences clears the denominator of an inverse difference. -/
theorem diffProd_mul_mem {f : ConfigRing n 𝕜} (hf : f ∈ invSpan 𝕜 n) :
    diffProd 𝕜 n * f ∈ diffSpan 𝕜 n ^ ((orderedPairs n).card - 1) := by
  have key {i j : Fin n} (h : i < j) :
      diffProd 𝕜 n * ConfigRing.invDiff0 i j ∈ diffSpan 𝕜 n ^ ((orderedPairs n).card - 1) := by
    have hp : (i, j) ∈ orderedPairs n := mem_orderedPairs.mpr h
    have h1 : diffProd 𝕜 n * ConfigRing.invDiff0 i j =
        ∏ p ∈ (orderedPairs n).erase (i, j), (ConfigRing.z p.1 - ConfigRing.z p.2) := by
      have h2 := ConfigRing.z_sub_z_mul_invDiff0 (𝕜 := 𝕜) i j
      rw [ite_eq_right h.ne] at h2
      rw [diffProd, ← Finset.mul_prod_erase _ _ hp]
      linear_combination (∏ p ∈ (orderedPairs n).erase (i, j), (ConfigRing.z (𝕜 := 𝕜) p.1 - ConfigRing.z p.2)) * h2
    rw [h1, ← Finset.card_erase_of_mem hp]
    exact prod_mem_pow _ _ _ fun p _ => Submodule.subset_span ⟨p.1, p.2, rfl⟩
  unfold invSpan at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, j, hij, rfl⟩ := hx
    rcases lt_or_gt_of_ne hij with h | h
    · exact key h
    · rw [ConfigRing.invDiff0_swap, mul_neg]; exact neg_mem (key h)
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

/-- The power `Δʲ` clears the denominators of a homogeneous polynomial of degree `j` in the inverse differences. -/
theorem diffProd_pow_mul_mem {j : ℕ} {f : ConfigRing n 𝕜} (hf : f ∈ invSpan 𝕜 n ^ j) :
    diffProd 𝕜 n ^ j * f ∈ diffSpan 𝕜 n ^ (j * ((orderedPairs n).card - 1)) := by
  induction hf using Submodule.pow_induction_on_left' with
  | algebraMap c => rw [pow_zero, one_mul, Nat.zero_mul, pow_zero]; exact Submodule.algebraMap_mem c
  | add x y i _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | mem_mul g hg i x hx ih =>
    rw [show diffProd 𝕜 n ^ i.succ * (g * x) = diffProd 𝕜 n * g * (diffProd 𝕜 n ^ i * x) by
      rw [Nat.succ_eq_add_one, pow_succ]; ring, Nat.succ_mul, add_comm (i * _), pow_add]
    exact Submodule.mul_mem_mul (diffProd_mul_mem hg) ih

/-! ### The free motion -/

/-- The coefficientwise derivative of a symbol is a derivation. -/
theorem derivZSym_mul (r : Fin n) (S T : RawSymbol n (ConfigRing n 𝕜)) :
    RawSymbol.derivZSym (CommDerivFamily.configRing n 𝕜) r (S * T) =
      RawSymbol.derivZSym (CommDerivFamily.configRing n 𝕜) r S * T +
        S * RawSymbol.derivZSym (CommDerivFamily.configRing n 𝕜) r T := by
  rw [← RawSymbol.sum_single S, ← RawSymbol.sum_single T]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
  rw [AddMonoidAlgebra.single_mul_single, RawSymbol.derivZSym_single, RawSymbol.derivZSym_single,
    RawSymbol.derivZSym_single, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
    AlgDeriv.leibniz, AddMonoidAlgebra.single_add]

/-- The generator `∑ᵢ eᵢ ξᵢ ∂/∂xᵢ` of the free motion, on the algebra of symbols. -/
def flow (e : Fin n → 𝕜) : RawSymbol n (ConfigRing n 𝕜) →ₗ[𝕜] RawSymbol n (ConfigRing n 𝕜) :=
  ∑ i, e i • (LinearMap.mulLeft 𝕜 (RawSymbol.xiSym i)).comp (RawSymbol.derivZSym (CommDerivFamily.configRing n 𝕜) i)

/-- The generator of the free motion, term by term. -/
theorem flow_apply (e : Fin n → 𝕜) (S : RawSymbol n (ConfigRing n 𝕜)) : flow e S =
    ∑ i, e i • (RawSymbol.xiSym i * RawSymbol.derivZSym (CommDerivFamily.configRing n 𝕜) i S) := by
  simp only [flow, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]

/-- The generator of the free motion is a derivation. -/
theorem flow_mul (e : Fin n → 𝕜) (S T : RawSymbol n (ConfigRing n 𝕜)) :
    flow e (S * T) = flow e S * T + S * flow e T := by
  simp only [flow_apply, derivZSym_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_add, smul_add, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_left_comm S]

/-- The momenta are constant along the free motion. -/
theorem flow_single_one (e : Fin n → 𝕜) (α : Fin n → ℤ) : flow e (AddMonoidAlgebra.single α 1) = 0 := by
  rw [flow_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [RawSymbol.derivZSym_single, AlgDeriv.map_one, AddMonoidAlgebra.single_zero, mul_zero, smul_zero]

/-- The velocity of `xᵢ - xⱼ` is `eᵢξᵢ - eⱼξⱼ`. -/
theorem flow_diff (e : Fin n → 𝕜) (i j : Fin n) :
    flow e (AddMonoidAlgebra.single 0 (ConfigRing.z i - ConfigRing.z j)) =
      e i • RawSymbol.xiSym i - e j • RawSymbol.xiSym j := by
  have h (l : Fin n) : flow e (AddMonoidAlgebra.single 0 (ConfigRing.z l)) = e l • RawSymbol.xiSym l := by
    rw [flow_apply, Finset.sum_eq_single l]
    · rw [RawSymbol.derivZSym_single, CommDerivFamily.configRing, ConfigRing.pderiv_z, ite_eq_left rfl,
        ← AddMonoidAlgebra.one_def, mul_one]
    · intro m _ hm
      rw [RawSymbol.derivZSym_single, CommDerivFamily.configRing, ConfigRing.pderiv_z, ite_eq_right hm,
        AddMonoidAlgebra.single_zero, mul_zero, smul_zero]
    · exact fun h => absurd (Finset.mem_univ l) h
  rw [AddMonoidAlgebra.single_sub, map_sub, h, h]

/-- The differences have no acceleration. -/
theorem flow_flow_diff (e : Fin n → 𝕜) (i j : Fin n) :
    flow e (flow e (AddMonoidAlgebra.single 0 (ConfigRing.z i - ConfigRing.z j))) = 0 := by
  have h (l : Fin n) : flow e (RawSymbol.xiSym l) = 0 := flow_single_one e _
  rw [flow_diff, map_sub, map_smul, map_smul, h, h, smul_zero, smul_zero, sub_zero]

/-- A polynomial of degree `m` in the differences has degree at most `m` in the time. -/
theorem pow_flow_eq_zero (e : Fin n → 𝕜) {m : ℕ} {f : ConfigRing n 𝕜} (hf : f ∈ diffSpan 𝕜 n ^ m) :
    (flow e ^ (m + 1)) (AddMonoidAlgebra.single 0 f) = 0 := by
  have hC (a b : ConfigRing n 𝕜) : (AddMonoidAlgebra.single 0 (a * b) : RawSymbol n (ConfigRing n 𝕜)) =
      AddMonoidAlgebra.single 0 a * AddMonoidAlgebra.single 0 b := by
    rw [AddMonoidAlgebra.single_mul_single, add_zero]
  induction hf using Submodule.pow_induction_on_left' with
  | algebraMap c =>
    rw [zero_add, pow_one, flow_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [RawSymbol.derivZSym_single, AlgDeriv.map_algebraMap, AddMonoidAlgebra.single_zero, mul_zero, smul_zero]
  | add x y i _ _ hx hy => rw [AddMonoidAlgebra.single_add, map_add, hx, hy, add_zero]
  | mem_mul g hg i x _ ih =>
    rw [hC]
    unfold diffSpan at hg
    induction hg using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, b, rfl⟩ := hy
      rw [Nat.succ_eq_add_one, pow_linear_mul (flow_mul e) (flow_flow_diff e a b), pow_succ_apply _ (i + 1), ih,
        map_zero, mul_zero, mul_zero, mul_zero, add_zero]
    | zero => rw [AddMonoidAlgebra.single_zero, zero_mul, map_zero]
    | add y z _ _ hy hz => rw [AddMonoidAlgebra.single_add, add_mul, map_add, hy, hz, add_zero]
    | smul c y _ hy => rw [RawSymbol.single_smul, smul_mul_assoc, map_smul, hy, smul_zero]

/-- If `eⱼ` is invertible and `i ≠ j`, the relative velocity `eᵢξᵢ - eⱼξⱼ` is not a zero divisor. -/
theorem eq_zero_of_velocity_mul {i j : Fin n} (hij : i ≠ j) {a b : 𝕜} (hb : IsUnit b)
    {S : RawSymbol n (ConfigRing n 𝕜)} (h : (a • RawSymbol.xiSym i - b • RawSymbol.xiSym j) * S = 0) : S = 0 := by
  by_contra hne
  have hsupp : S.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h0 => hne (AddMonoidAlgebra.coeff_eq_zero.mp h0)
  -- a term with the highest power of `ξⱼ`
  obtain ⟨α, hα, hmax⟩ := Finset.exists_max_image S.coeff.support (fun α => α j) hsupp
  have h1 := congrArg (fun T : RawSymbol n (ConfigRing n 𝕜) => T.coeff (α + Pi.single j 1)) h
  simp only [sub_mul, smul_mul_assoc, RawSymbol.xiSym, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_zero,
    AddMonoidAlgebra.coeff_smul, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.zero_apply,
    RawSymbol.single_one_mul_apply, add_sub_cancel_right] at h1
  have h2 : S.coeff (α + Pi.single j 1 - Pi.single i 1) = 0 := by
    by_contra h2
    have h3 := hmax _ (Finsupp.mem_support_iff.mpr h2)
    have h4 : (α + Pi.single j 1 - Pi.single i 1 : Fin n → ℤ) j = α j + 1 := by
      simp [Pi.single_eq_of_ne hij.symm]
    omega
  rw [h2, smul_zero, zero_sub, neg_eq_zero] at h1
  exact Finsupp.mem_support_iff.mp hα ((hb.smul_eq_zero).mp h1)

variable [Algebra ℚ 𝕜]

/-- **A symbol that is constant along the free motion vanishes**, if all `eᵢ` are invertible and the coefficients of the
symbol are homogeneous polynomials of degree `j ≥ 1` in the inverse differences. -/
theorem eq_zero_of_flow {e : Fin n → 𝕜} (he : ∀ i, IsUnit (e i)) {j : ℕ} (hj : 1 ≤ j)
    {S : RawSymbol n (ConfigRing n 𝕜)} (hS : ∀ α, S.coeff α ∈ invSpan 𝕜 n ^ j) (h : flow e S = 0) : S = 0 := by
  set M := (orderedPairs n).card with hM
  rcases Nat.eq_zero_or_pos M with h0 | h0
  · -- there is at most one point, so there are no inverse differences
    have h1 : invSpan 𝕜 n = ⊥ := by
      unfold invSpan
      rw [Submodule.span_eq_bot]
      rintro _ ⟨a, b, hab, -⟩
      exfalso
      have h2 : orderedPairs n = ∅ := Finset.card_eq_zero.mp (hM.symm.trans h0)
      rcases lt_or_gt_of_ne hab with h3 | h3
      · exact Finset.notMem_empty (a, b) (h2 ▸ mem_orderedPairs.mpr h3)
      · exact Finset.notMem_empty (b, a) (h2 ▸ mem_orderedPairs.mpr h3)
    refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun α => ?_)
    have h2 := hS α
    rw [h1, Submodule.bot_pow (by omega), Submodule.mem_bot] at h2
    exact h2
  let C : ConfigRing n 𝕜 → RawSymbol n (ConfigRing n 𝕜) := AddMonoidAlgebra.single 0
  have hC (a b : ConfigRing n 𝕜) : C (a * b) = C a * C b := by
    change AddMonoidAlgebra.single 0 _ = AddMonoidAlgebra.single 0 a * AddMonoidAlgebra.single 0 b
    rw [AddMonoidAlgebra.single_mul_single, add_zero]
  -- the degree of `Δʲ S` in the time is at most `j (M - 1)`
  have h1 : (flow e ^ (j * (M - 1) + 1)) (C (diffProd 𝕜 n ^ j) * S) = 0 := by
    have h2 (α : Fin n → ℤ) : C (diffProd 𝕜 n ^ j) * AddMonoidAlgebra.single α (S.coeff α) =
        C (diffProd 𝕜 n ^ j * S.coeff α) * AddMonoidAlgebra.single α 1 := by
      change AddMonoidAlgebra.single 0 _ * _ = AddMonoidAlgebra.single 0 _ * _
      rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, mul_one]
    conv_lhs => rw [← RawSymbol.sum_single S, Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [h2, pow_mul_const (flow_mul e) (flow_single_one e α), pow_flow_eq_zero e (diffProd_pow_mul_mem (hS α)),
      zero_mul]
  have h2 : (flow e ^ (j * M)) (C (diffProd 𝕜 n ^ j) * S) = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, j * M = k + (j * (M - 1) + 1) := by
      obtain ⟨M', hM'⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
      refine ⟨j - 1, ?_⟩
      rw [hM', Nat.add_sub_cancel, Nat.mul_succ]
      omega
    rw [hk, pow_add]
    exact (congrArg (flow e ^ k) h1).trans (map_zero (flow e ^ k))
  -- the degree of `Δʲ` in the time is `j M`
  let K : Finset (ℕ × (Fin n × Fin n)) := Finset.range j ×ˢ orderedPairs n
  let y : ℕ × (Fin n × Fin n) → RawSymbol n (ConfigRing n 𝕜) := fun p =>
    AddMonoidAlgebra.single 0 (ConfigRing.z p.2.1 - ConfigRing.z p.2.2)
  have hK : K.card = j * M := by rw [Finset.card_product, Finset.card_range]
  have hy : C (diffProd 𝕜 n ^ j) = ∏ p ∈ K, y p := by
    let C' : ConfigRing n 𝕜 →* RawSymbol n (ConfigRing n 𝕜) :=
      { toFun := C, map_one' := AddMonoidAlgebra.one_def.symm, map_mul' := hC }
    rw [Finset.prod_product]
    simp only [y]
    rw [Finset.prod_const, Finset.card_range]
    change C' _ = _
    rw [map_pow, diffProd, map_prod]
    rfl
  have h3 := (pow_card_prod (flow_mul e) K y fun p _ => flow_flow_diff e _ _).1
  rw [hK, ← hy] at h3
  rw [pow_mul_const (flow_mul e) h, h3, mul_assoc] at h2
  have h4 : (∏ p ∈ K, flow e (y p)) * S = 0 := by
    have h5 : algebraMap ℚ (RawSymbol n (ConfigRing n 𝕜)) (1 / (j * M).factorial) * ((j * M).factorial : ℕ) = 1 := by
      rw [← map_natCast (algebraMap ℚ (RawSymbol n (ConfigRing n 𝕜))) (j * M).factorial, ← map_mul,
        one_div_mul_cancel (by exact_mod_cast Nat.factorial_ne_zero _), map_one]
    have h6 := congrArg (algebraMap ℚ (RawSymbol n (ConfigRing n 𝕜)) (1 / (j * M).factorial) * ·) h2
    simp only [← mul_assoc, h5, one_mul, mul_zero] at h6
    exact h6
  -- the velocities are not zero divisors
  clear h1 h2 h3 hy hK
  have h5 : ∀ L ⊆ K, (∏ p ∈ L, flow e (y p)) * S = 0 → S = 0 := by
    classical
    intro L
    induction L using Finset.induction_on with
    | empty => intro _ h; rwa [Finset.prod_empty, one_mul] at h
    | insert p L hp ih =>
      intro hL h
      rw [Finset.prod_insert hp, mul_assoc] at h
      refine ih ((Finset.subset_insert p L).trans hL) ?_
      have hp' := mem_orderedPairs.mp (Finset.mem_product.mp (hL (Finset.mem_insert_self p L))).2
      simp only [y] at h
      rw [flow_diff] at h
      exact eq_zero_of_velocity_mul hp'.ne (he _) h
  exact h5 K subset_rfl h4

/-! ### Normalized operators -/

/-- **Normalized operators** `A = 1 + ∑_{s≠0} Jₛ ∂₁^(-s₁) ⋯ ∂ₙ^(-sₙ)`: the coefficient `Jₛ` is a homogeneous polynomial
of degree `s₁ + ⋯ + sₙ` in the inverse differences `1/(xᵢ - xⱼ)`. -/
structure IsNormalized (A : MultivarPsiDO n 𝕜) : Prop where
  /-- There are no positive powers of the derivatives. -/
  nonPos : NonPos A
  /-- The leading coefficient is one. -/
  leading : coeffFam A 0 = 1
  /-- The coefficient of `∂^(-s)` is a homogeneous polynomial of degree `|s|` in the inverse differences. -/
  mem : ∀ s, coeffFam A s ∈ invSpan 𝕜 n ^ natWeight s

omit [Algebra ℚ 𝕜] in
/-- The operator `1` is normalized. -/
theorem isNormalized_one : IsNormalized (1 : MultivarPsiDO n 𝕜) := by
  have h (s : Fin n → ℕ) : coeffFam (1 : MultivarPsiDO n 𝕜) s = if s = 0 then 1 else 0 := by
    unfold coeffFam
    rw [coeffMono_one]
    refine if_congr ⟨fun h => funext fun i => ?_, fun h => ?_⟩ rfl rfl
    · have h1 : -(s i : ℤ) = 0 := congrFun h i
      change s i = 0
      omega
    · rw [h]; funext i; simp
  refine ⟨fun β k hk => ?_, by rw [h, ite_eq_left rfl], fun s => ?_⟩
  · rw [coeffMono_one, ite_eq_right]
    rintro rfl
    exact lt_irrefl _ hk
  · rw [h]
    split
    · rename_i hs
      rw [hs, natWeight_zero, pow_zero]
      exact Submodule.one_le.mp le_rfl
    · exact zero_mem _

/-- **The composition of normalized operators is normalized.** -/
theorem IsNormalized.comp {A B : MultivarPsiDO n 𝕜} (hA : IsNormalized A) (hB : IsNormalized B) (lam : Fin n → 𝕜) :
    IsNormalized (A * tauVec lam B) where
  nonPos := NonPos.mul hA.nonPos (NonPos.tauVec hB.nonPos lam)
  leading := by
    have h0 : multiIdxLeCoord (0 : Fin n → ℕ) = {0} := by
      ext a
      rw [mem_multiIdxLeCoord, Finset.mem_singleton]
      exact ⟨fun h => funext fun i => Nat.le_zero.mp (h i), fun h i => by rw [h]⟩
    have h1 : (0 : Fin n → ℕ) - 0 = 0 := rfl
    rw [coeffFam_mul_tauVec hA.nonPos hB.nonPos, h0, Finset.sum_singleton, h1, h0, Finset.sum_singleton,
      multiGenChooseVec_zero, one_smul, CommDerivFamily.iterMulti_zero, h1, hA.leading, hB.leading, one_mul]
  mem s := by
    rw [coeffFam_mul_tauVec hA.nonPos hB.nonPos]
    refine sum_mem fun a ha => sum_mem fun r hr => Submodule.smul_mem _ _ ?_
    rw [mem_multiIdxLeCoord] at ha hr
    have h1 := natWeight_sub ha
    have h2 := natWeight_sub hr
    rw [show natWeight s = natWeight a + (natWeight (s - a - r) + natWeight r) by omega, pow_add]
    exact Submodule.mul_mem_mul (hA.mem a) (iterMulti_mem_invSpan r (hB.mem _))

/-! ### The uniqueness theorem -/

/-- **Uniqueness.** At most one normalized operator with the exponents `λ₁, …, λₙ` commutes with the Hamiltonian
`∑ᵢ eᵢ ∂ᵢ² - ∑_{i≠j} cᵢⱼ (xᵢ - xⱼ)⁻²`, if all `eᵢ` are invertible. -/
theorem eq_of_commutesWith {e lam : Fin n → 𝕜} {c : Fin n → Fin n → 𝕜} (he : ∀ i, IsUnit (e i))
    {A B : MultivarPsiDO n 𝕜} (hA : IsNormalized A) (hB : IsNormalized B)
    (h : CommutesWith (hamiltonian e c) lam A) (h' : CommutesWith (hamiltonian e c) lam B) : A = B := by
  have hU : hamiltonian e c * (A - B) - (A - B) * tauVec lam (hamiltonian e c) = 0 := by
    unfold CommutesWith at h h'
    rw [mul_sub, sub_mul, h, h', sub_self]
  have hNP : NonPos (A - B) := fun β k hk => by
    rw [coeffMono_sub, hA.nonPos β k hk, hB.nonPos β k hk, sub_zero]
  have hτ : ∀ k < 0, (tauVec lam (ofCoeff (potential c)) : MultivarPsiDO n 𝕜).toHahn.coeff k = 0 := fun k hk =>
    toHahn_coeff_eq_zero (NonPos.tauVec (nonPos_ofCoeff _) lam) hk
  rw [← sub_eq_zero]
  refine ext_coeff fun k => ?_
  rcases lt_or_ge k 0 with hk | hk
  · exact toHahn_coeff_eq_zero hNP hk
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  clear hk
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  -- the coefficients of the part of order `-j`
  have hcoeff (α : Fin n → ℤ) : ((A - B).toHahn.coeff (j : ℤ)).coeff α = 0 ∨
      ∃ s : Fin n → ℕ, natWeight s = j ∧ α = negExp s ∧
        ((A - B).toHahn.coeff (j : ℤ)).coeff α = coeffFam A s - coeffFam B s := by
    rw [toHahn_coeff_apply]
    split
    swap
    · exact Or.inl rfl
    rename_i hα
    by_cases hp : ∃ i, 0 < α i
    · obtain ⟨i, hi⟩ := hp
      exact Or.inl (hNP α i hi)
    · push Not at hp
      have h1 : α = negExp fun i => (-α i).toNat := funext fun i => by
        change α i = -(((-α i).toNat : ℕ) : ℤ)
        rw [Int.toNat_of_nonneg (neg_nonneg.mpr (hp i)), neg_neg]
      refine Or.inr ⟨fun i => (-α i).toNat, ?_, h1, ?_⟩
      · have h2 := totalDegZ_negExp fun i => (-α i).toNat
        rw [← h1, hα] at h2
        omega
      · rw [coeffMono_sub]
        conv_lhs => rw [h1]
        rfl
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun α => ?_)
    rcases hcoeff α with h1 | ⟨s, hs, -, h1⟩
    · exact h1
    · rw [natWeight_eq_zero_iff] at hs
      rw [h1, hs, hA.leading, hB.leading, sub_self]; rfl
  refine eq_zero_of_flow he hj (fun α => ?_) (AddMonoidAlgebra.coeff_injective (Finsupp.ext fun α => ?_))
  · rcases hcoeff α with h1 | ⟨s, hs, -, h1⟩
    · rw [h1]; exact zero_mem _
    · rw [h1, ← hs]; exact sub_mem (hA.mem s) (hB.mem s)
  -- the leading part of the equation
  rw [flow_apply, RawSymbol.coeff_sum_apply]
  have h1 (i : Fin n) : (e i • (RawSymbol.xiSym i * RawSymbol.derivZSym (CommDerivFamily.configRing n 𝕜) i
      ((A - B).toHahn.coeff (j : ℤ)))).coeff α =
        e i • ConfigRing.pderiv i (((A - B).toHahn.coeff (j : ℤ)).coeff (α - Pi.single i 1)) := by
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, RawSymbol.xiSym, RawSymbol.single_one_mul_apply,
      RawSymbol.derivZSym_apply]
    rfl
  rw [Finset.sum_congr rfl fun i _ => h1 i]
  by_cases hα : totalDegZ α = 1 - j
  swap
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [toHahn_coeff_apply, ite_eq_right, map_zero, smul_zero]
    rw [totalDegZ_sub, totalDegZ_single]
    omega
  have h2 := coeffMono_commutator e c lam (A - B) α
  have h3 : ((A - B).coeffMono α) = 0 := by
    unfold coeffMono
    rw [show -totalDegZ α = ((j - 1 : ℕ) : ℤ) by omega, ih (j - 1) (by omega)]
    rfl
  have h4 : ((A - B) * tauVec lam (ofCoeff (potential c))).coeffMono α = 0 := by
    unfold coeffMono
    rw [mul_toHahn_coeff_eq_zero_of_lt (a₀ := j) (b₀ := 0) _ _ (fun a ha => ?_) hτ (by omega)]
    · rfl
    · rcases lt_or_ge a 0 with h5 | h5
      · exact toHahn_coeff_eq_zero hNP h5
      · obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le h5
        exact ih l (by exact_mod_cast ha)
  rw [hU, h3, h4, mul_zero, sub_zero, add_zero] at h2
  have h5 : (2 : ConfigRing n 𝕜) * ∑ i, e i • ConfigRing.pderiv i ((A - B).coeffMono (α - Pi.single i 1)) = 0 := by
    rw [Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h2.symm
    rw [map_zero, map_zero, add_zero, mul_smul_comm]
  have h6 : algebraMap ℚ (ConfigRing n 𝕜) (1 / 2) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ (ConfigRing n 𝕜)) 2, ← map_mul]; norm_num
  have h7 : ∑ i, e i • ConfigRing.pderiv i ((A - B).coeffMono (α - Pi.single i 1)) = 0 := by
    have := congrArg (algebraMap ℚ (ConfigRing n 𝕜) (1 / 2) * ·) h5
    simpa only [← mul_assoc, h6, one_mul, mul_zero] using this
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h7
  rw [toHahn_coeff_apply, ite_eq_left]
  rw [totalDegZ_sub, totalDegZ_single]
  omega

end W1Infinity.Calogero
