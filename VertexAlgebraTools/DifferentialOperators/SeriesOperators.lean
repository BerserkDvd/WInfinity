module

public import VertexAlgebraTools.Series.FaithfulExpansion
public import VertexAlgebraTools.Series.InverseDifferences
public import VertexAlgebraTools.DifferentialOperators.CalogeroGenerators

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Operators on iterated Laurent series

The rational functions of `n` points `x₀, …, x_{n-1}` with poles at coincident points are expanded in the region `|x₀|
< |x₁| < ⋯` as elements of the ring `Ser R n` of iterated Laurent series. This file considers operators on these
series: the partial derivatives (`derivSeries`), the multiplication with a series (`mulSeries`), and the Calogero
operator `∑ᵢ eᵢ ∂ᵢ² + ∑_{i,j} cᵢⱼ (xᵢ - xⱼ)⁻²` (`energySeries`).

* `head_invSq_mul`, `potentialSeries_succ`: the coefficients of the powers of `x₀`. They describe one more point in
  terms of the functions of the other points.
* `ActsAs X T`: the operator `T` on the series is the action of the differential operator `X` on the expansions of
  functions. **The differential operator is determined by its action** (`ActsAs.unique`).
* `exists_hom_of_relation`: so a representation on the series, for which the generators of an algebra act by
  differential operators, comes from a homomorphism to the algebra of differential operators.

*Proof of the uniqueness.* Let `F` be a differential operator of the order `N` that annihilates all functions. The
commutator of `F` with a coordinate `xᵢ` has the same property, and its order is lower (`coeffMono_commutator_z`). By
induction on `N` all commutators vanish, so `F` contains no derivatives, and `F = F · 1 = 0`.

The base ring is commutative, and a `ℚ`-algebra for the statements on differential operators.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open Calogero Ser
open PsiDS
open Finset (range)

/-! ### Operators on iterated Laurent series -/

section Series

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The iterated Laurent series over `R` form a module over `R`. -/
instance instModuleSer (n : ℕ) : Module R (Ser R n) := Module.compHom _ (const R n)

/-- The multiplication with a number. -/
theorem ser_smul_def (r : R) (f : Ser R n) : r • f = const R n r * f := rfl

/-- Numbers can be taken out of a product. -/
theorem ser_smul_mul (r : R) (f g : Ser R n) : r • f * g = r • (f * g) := mul_assoc _ _ _

/-- The coefficients of a multiple. -/
theorem head_smul (r : R) (f : Ser R (n + 1)) (e : ℤ) : head (r • f) e = r • head f e := by
  rw [ser_smul_def, const_succ, head_lift_mul, ser_smul_def]

/-- A series as a Laurent series in `x₀`, whose coefficients are series in the other variables. -/
def outLin (R : Type*) [CommRing R] (n : ℕ) : Ser R (n + 1) ≃ₗ[R] HahnSeries ℤ (Ser R n) :=
  { out n with
    map_smul' := fun r f => HahnSeries.ext (funext fun e => by
      rw [HahnSeries.coeff_smul]; exact head_smul r f e) }

/-- The coefficients of `outLin`. -/
theorem coeff_outLin (f : Ser R (n + 1)) (e : ℤ) : (outLin R n f).coeff e = head f e := rfl

/-- Multiplication by a power of `x₀`. -/
theorem head_x_zero_pow_mul (k : ℕ) (F : Ser R (n + 1)) (e : ℤ) :
    head (x 0 ^ k * F) e = head F (e - k) := by
  have h1 : xinv 0 ^ k * (x 0 ^ k * F) = F := by
    rw [← mul_assoc, ← mul_pow, mul_comm (xinv 0), x_mul_xinv, one_pow, one_mul]
  conv_rhs => rw [← h1]
  rw [head_xinv_zero_pow_mul, sub_add_cancel]

/-- The integer powers of the coordinates. -/
def coordPow (i : Fin n) (ℓ : ℤ) : Ser R n := if 0 ≤ ℓ then x i ^ ℓ.toNat else xinv i ^ (-ℓ).toNat

/-- Multiplication with a power of `x₀` shifts the coefficients. -/
theorem head_coordPow_zero_mul (ℓ : ℤ) (F : Ser R (n + 1)) (e : ℤ) :
    head (coordPow 0 ℓ * F) e = head F (e - ℓ) := by
  unfold coordPow
  split_ifs with h
  · rw [head_x_zero_pow_mul, Int.toNat_of_nonneg h]
  · rw [head_xinv_zero_pow_mul, Int.toNat_of_nonneg (by omega), sub_eq_add_neg]

/-- The powers of the other coordinates do not depend on `x₀`. -/
theorem coordPow_succ (i : Fin n) (ℓ : ℤ) : (coordPow i.succ ℓ : Ser R (n + 1)) = lift n (coordPow i ℓ) := by
  unfold coordPow
  split_ifs
  · rw [x_succ, map_pow]
  · rw [xinv_succ, map_pow]

/-- The function `∑ᵢ wᵢ xᵢ^ℓ` with `ℓ ∈ ℤ`. -/
def powerSeries (w : Fin n → R) (ℓ : ℤ) : Ser R n := ∑ i, w i • coordPow i ℓ

/-- The potential `∑_{i,j} cᵢⱼ (xᵢ - xⱼ)⁻²`, expanded in the region `|x₀| < |x₁| < ⋯`. -/
def potentialSeries (c : Fin n → Fin n → R) : Ser R n := ∑ i, ∑ j, c i j • invSq i j

/-- The partial derivatives are linear. -/
def derivSeries (i : Fin n) : Module.End R (Ser R n) where
  toFun := D i
  map_add' := map_add (D i)
  map_smul' r f := D_const_mul i r f

/-- The multiplication with a series. -/
def mulSeries (g : Ser R n) : Module.End R (Ser R n) where
  toFun f := g * f
  map_add' f f' := mul_add g f f'
  map_smul' r f := by rw [ser_smul_def, RingHom.id_apply, ser_smul_def, mul_left_comm]

/-- The operator `∑ᵢ eᵢ ∂ᵢ² + ∑_{i,j} cᵢⱼ (xᵢ - xⱼ)⁻²` on the series. -/
def energySeries (e : Fin n → R) (c : Fin n → Fin n → R) : Module.End R (Ser R n) :=
  ∑ i, e i • (derivSeries i * derivSeries i) + mulSeries (potentialSeries c)

/-- The values of `energySeries`. -/
theorem energySeries_apply (e : Fin n → R) (c : Fin n → Fin n → R) (f : Ser R n) :
    energySeries e c f = ∑ i, e i • D i (D i f) + potentialSeries c * f := by
  rw [energySeries, LinearMap.add_apply, LinearMap.sum_apply]
  rfl

/-- The coefficients of the product with `(x₀ - xⱼ)⁻²`. The sum can be cut off at any large `k`. -/
theorem head_invSq_mul (j : Fin n) (F : Ser R (n + 1)) {K : ℤ} (hK : ∀ i < K, head F i = 0) {i : ℤ} {k : ℕ}
    (hi : i < K + k) : head (invSq 0 j.succ * F) i =
      ∑ m ∈ range k, ((m : R) + 1) • (coordPow j (-(m : ℤ) - 2) * head F (i - m)) := by
  have h1 : (invSq 0 j.succ : Ser R (n + 1)) = dInv j.succ 0 ^ (1 + 1) := by
    rw [invSq_comm, dInv, ← map_pow, expand_invDiff_sq]
  rw [h1, head_dInv_pow_mul j 1 F i (L := k) fun l hl => hK _ (by omega)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Nat.choose_one_right, coordPow, ite_eq_right (by omega), ser_smul_def, mul_assoc]
  have h2 : const R n ((m : R) + 1) = ((1 + m : ℕ) : Ser R n) := by
    rw [map_add, map_one, map_natCast]; push_cast; ring
  rw [h2, show (-(-(m : ℤ) - 2)).toNat = 1 + 1 + m by omega]

/-- The potential for one more point. -/
theorem potentialSeries_succ (c : Fin (n + 1) → Fin (n + 1) → R) : potentialSeries c =
    ∑ j : Fin n, (c 0 j.succ + c j.succ 0) • invSq 0 j.succ + lift n (potentialSeries fun i j => c i.succ j.succ) := by
  have hl (r : R) (f : Ser R n) : lift n (r • f) = r • lift n f := by
    rw [ser_smul_def, map_mul, ← const_succ, ser_smul_def]
  rw [potentialSeries, Fin.sum_univ_succ, Fin.sum_univ_succ, invSq_self, smul_zero, zero_add, potentialSeries, map_sum]
  simp only [Fin.sum_univ_succ, Finset.sum_add_distrib, map_sum, hl, invSq_succ_succ, add_smul,
    fun i : Fin n => invSq_comm (R := R) i.succ 0]
  rw [add_assoc]

end Series

/-! ### Differential operators and their action on functions -/

section Pairs

variable {R : Type*} [CommRing R]

/-- **Homomorphisms from a relation.** Let `r` be a relation between the elements of two algebras `𝒞` and `ℰ` that is
compatible with the operations, and for which the element of `𝒞` is determined by the element of `ℰ`. Let `ρ` be a
homomorphism from an algebra `𝒜` to `ℰ`. If the images of the generators of `𝒜` are related to elements of `𝒞`, then
there is a homomorphism from `𝒜` to `𝒞` that is related to `ρ`. -/
theorem exists_hom_of_relation {𝒜 𝒞 ℰ : Type*} [Ring 𝒜] [Algebra R 𝒜] [Ring 𝒞] [Algebra R 𝒞] [Ring ℰ] [Algebra R ℰ]
    {r : 𝒞 → ℰ → Prop} (halg : ∀ a : R, r (algebraMap R 𝒞 a) (algebraMap R ℰ a))
    (hadd : ∀ c c' e e', r c e → r c' e' → r (c + c') (e + e'))
    (hmul : ∀ c c' e e', r c e → r c' e' → r (c * c') (e * e')) (huniq : ∀ c c' e, r c e → r c' e → c = c')
    (ρ : 𝒜 →ₐ[R] ℰ) {S : Set 𝒜} (hS : Algebra.adjoin R S = ⊤) (h : ∀ x ∈ S, ∃ c, r c (ρ x)) :
    ∃ ρ' : 𝒜 →ₐ[R] 𝒞, ∀ a, r (ρ' a) (ρ a) := by
  have h1 (a : 𝒜) : ∃ c, r c (ρ a) := by
    have ha : a ∈ Algebra.adjoin R S := hS ▸ Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact h x hx
    | algebraMap a => exact ⟨algebraMap R 𝒞 a, by rw [ρ.commutes]; exact halg a⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, hc⟩ := hx
      obtain ⟨c', hc'⟩ := hy
      exact ⟨c + c', by rw [map_add]; exact hadd _ _ _ _ hc hc'⟩
    | mul x y _ _ hx hy =>
      obtain ⟨c, hc⟩ := hx
      obtain ⟨c', hc'⟩ := hy
      exact ⟨c * c', by rw [map_mul]; exact hmul _ _ _ _ hc hc'⟩
  choose f hf using h1
  have h0 : r (0 : 𝒞) (0 : ℰ) := by
    have := halg 0
    rwa [map_zero, map_zero] at this
  have h2 : r (1 : 𝒞) (1 : ℰ) := by
    have := halg 1
    rwa [map_one, map_one] at this
  exact ⟨{ toFun := f
           map_one' := huniq _ _ _ (hf 1) (by rw [map_one]; exact h2)
           map_mul' := fun a b => huniq _ _ _ (hf _) (by rw [map_mul]; exact hmul _ _ _ _ (hf a) (hf b))
           map_zero' := huniq _ _ _ (hf 0) (by rw [map_zero]; exact h0)
           map_add' := fun a b => huniq _ _ _ (hf _) (by rw [map_add]; exact hadd _ _ _ _ (hf a) (hf b))
           commutes' := fun a => huniq _ _ _ (hf _) (by rw [ρ.commutes]; exact halg a) }, hf⟩

variable [Algebra ℚ R] {n : ℕ}

/-- The operator contains no negative powers of the derivatives. -/
def IsDifferential (F : MultivarPsiDO n R) : Prop := ∀ (α : Fin n → ℤ) (i : Fin n), α i < 0 → F.coeffMono α = 0

omit [Algebra ℚ R] in
/-- The identity is a differential operator. -/
theorem isDifferential_one : IsDifferential (1 : MultivarPsiDO n R) := fun α i hi => by
  rw [coeffMono_one, ite_eq_right fun h => by rw [h] at hi; exact lt_irrefl _ hi]

/-- Composition with a derivative from the left. -/
theorem coeffMono_xi_mul_eq (i : Fin n) (F : MultivarPsiDO n R) (α : Fin n → ℤ) :
    (xi i * F).coeffMono α = F.coeffMono (α - Pi.single i 1) + ConfigRing.pderiv i (F.coeffMono α) :=
  coeffMono_xi_mul i F α

/-- The commutator of a product of derivatives with a coordinate. -/
theorem xiPow_mul_z (q : Fin n → ℕ) (i : Fin n) : (xiPow (natToInt q) * ofCoeff (ConfigRing.z i) : MultivarPsiDO n R) =
    ofCoeff (ConfigRing.z i) * xiPow (natToInt q) + (q i : R) • xiPow (natToInt q - Pi.single i 1) := by
  induction q using multiIdx_induction with
  | h0 =>
    have h (β : Fin n → ℤ) (hβ : β = 0) : (xiPow β : MultivarPsiDO n R) = 1 := by rw [hβ]; exact xiPow_zero
    rw [h (natToInt 0) rfl, one_mul, mul_one, Pi.zero_apply, Nat.cast_zero, zero_smul, add_zero]
  | h1 q j ih =>
    have h1 : (xi j * ofCoeff (ConfigRing.z i) : MultivarPsiDO n R) =
        ofCoeff (ConfigRing.z i) * xi j + ofCoeff (ConfigRing.pderiv j (ConfigRing.z i)) := xi_mul_ofCoeff j _
    have h2 (β : Fin n → ℤ) : (xi j * xiPow β : MultivarPsiDO n R) = xiPow (Pi.single j 1 + β) := xiPow_mul_xiPow _ _
    have h3 : natToInt (q + Pi.single j 1) = Pi.single j 1 + natToInt q := by
      rw [natToInt_add, natToInt_single, Nat.cast_one, add_comm]
    rw [xiPow_add_single, mul_assoc, ih, mul_add, ← mul_assoc, h1, add_mul, mul_assoc, mul_smul_comm, h2, h2, h3,
      add_assoc, ConfigRing.pderiv_z, Pi.add_apply, Nat.cast_add]
    congr 1
    by_cases hj : j = i
    · subst hj
      rw [ite_eq_left rfl, Pi.single_eq_same, Nat.cast_one, add_smul, one_smul,
        show (ofCoeff (1 : ConfigRing n R) : MultivarPsiDO n R) = 1 from rfl, one_mul, add_sub_cancel_left,
        add_sub_cancel, add_comm]
    · rw [ite_eq_right hj, Pi.single_eq_of_ne (Ne.symm hj), Nat.cast_zero, add_zero, add_sub_assoc]
      rw [show (ofCoeff (0 : ConfigRing n R) : MultivarPsiDO n R) = 0 from map_zero ofCoeffRingHom, zero_mul, zero_add]

/-- **The commutator with a coordinate** lowers the exponents of the derivatives: for a differential operator `F` of
finite order the coefficient of `∂^γ` in `F xᵢ - xᵢ F` is `(γᵢ + 1) F_{γ+eᵢ}`. -/
theorem coeffMono_commutator_z {F : MultivarPsiDO n R} (hF : IsDifferential F) {N : ℕ}
    (hN : ∀ α, (N : ℤ) ≤ totalDegZ α → F.coeffMono α = 0) (i : Fin n) (γ : Fin n → ℤ) :
    (F * ofCoeff (ConfigRing.z i) - ofCoeff (ConfigRing.z i) * F).coeffMono γ =
      ((γ i + 1 : ℤ) : R) • F.coeffMono (γ + Pi.single i 1) := by
  classical
  let B : Finset (Fin n → ℕ) := Fintype.piFinset fun _ => range N
  have hB {q : Fin n → ℕ} (hq : q ∉ B) : F.coeffMono (natToInt q) = 0 := by
    rw [Fintype.mem_piFinset] at hq
    push Not at hq
    obtain ⟨k, hk⟩ := hq
    rw [Finset.mem_range, not_lt] at hk
    refine hN _ ?_
    have h1 : (q k : ℤ) ≤ ∑ j, (q j : ℤ) :=
      Finset.single_le_sum (f := fun j => (q j : ℤ)) (fun j _ => Int.natCast_nonneg _) (Finset.mem_univ k)
    exact (Int.ofNat_le.mpr hk).trans h1
  -- the coefficient at `β` of a sum over the exponents of the derivatives
  have hsum (β : Fin n → ℤ) (g : (Fin n → ℕ) → ConfigRing n R → ConfigRing n R) (hg : ∀ q, g q 0 = 0) :
      (∑ q ∈ B, if natToInt q = β then g q (F.coeffMono (natToInt q)) else 0) =
        if h : ∀ k, 0 ≤ β k then g (fun k => (β k).toNat) (F.coeffMono β) else 0 := by
    split_ifs with h
    · have h1 : natToInt (fun k => (β k).toNat) = β := funext fun k => Int.toNat_of_nonneg (h k)
      rw [Finset.sum_eq_single fun k => (β k).toNat]
      · rw [ite_eq_left h1, h1]
      · intro q _ hq
        refine ite_eq_right fun h2 => hq (funext fun k => ?_)
        rw [← h2]; exact (Int.toNat_natCast _).symm
      · intro h2
        rw [hB h2, hg, ite_self]
    · push Not at h
      obtain ⟨k, hk⟩ := h
      refine Finset.sum_eq_zero fun q _ => ite_eq_right fun h2 => ?_
      rw [← h2] at hk
      exact absurd hk (not_lt.mpr (Int.natCast_nonneg _))
  have h1 : F = ∑ q ∈ B, ofCoeff (F.coeffMono (natToInt q)) * xiPow (natToInt q) := by
    refine PsiDS.ext_coeffMono fun β => ?_
    rw [coeffMono_sum]
    simp only [ofCoeff_mul_xiPow, coeffMono_singleMon]
    rw [hsum β (fun _ f => f) fun _ => rfl]
    split_ifs with h
    · rfl
    · push Not at h
      obtain ⟨k, hk⟩ := h
      exact hF β k hk
  have h2 : F * ofCoeff (ConfigRing.z i) - ofCoeff (ConfigRing.z i) * F =
      ∑ q ∈ B, (q i : R) • singleMon (natToInt q - Pi.single i 1) (F.coeffMono (natToInt q)) := by
    conv_lhs => rw [h1]
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    have h3 (f g : ConfigRing n R) : (ofCoeff f * ofCoeff g : MultivarPsiDO n R) = ofCoeff g * ofCoeff f := by
      rw [← ofCoeff_mul, ← ofCoeff_mul, mul_comm]
    rw [mul_assoc, xiPow_mul_z, mul_add, ← mul_assoc, h3, ← mul_assoc, add_sub_cancel_left, mul_smul_comm,
      ofCoeff_mul_xiPow]
  rw [h2, coeffMono_sum]
  have h3 (q : Fin n → ℕ) : ((q i : R) • (singleMon (natToInt q - Pi.single i 1) (F.coeffMono (natToInt q)) :
      MultivarPsiDO n R)).coeffMono γ =
        if natToInt q = γ + Pi.single i 1 then (q i : R) • F.coeffMono (natToInt q) else 0 := by
    rw [coeffMono_smul, coeffMono_singleMon, smul_ite, smul_zero]
    exact if_congr sub_eq_iff_eq_add rfl rfl
  simp only [h3]
  rw [hsum (γ + Pi.single i 1) (fun q f => (q i : R) • f) fun q => smul_zero _]
  split_ifs with h
  · have h4 : ((((γ + Pi.single i 1 : Fin n → ℤ) i).toNat : ℕ) : ℤ) = γ i + 1 := by
      rw [Int.toNat_of_nonneg (h i), Pi.add_apply, Pi.single_eq_same]
    rw [← h4, Int.cast_natCast]
  · push Not at h
    obtain ⟨k, hk⟩ := h
    rw [hF _ k hk, smul_zero]

omit [Algebra ℚ R] in
/-- The order of an operator is bounded. -/
theorem exists_order_bound (F : MultivarPsiDO n R) : ∃ N : ℕ, ∀ α, (N : ℤ) ≤ totalDegZ α → F.coeffMono α = 0 := by
  refine ⟨(1 - F.toHahn.order).toNat, fun α hα => ?_⟩
  unfold PsiDS.coeffMono
  rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega)]
  rfl

/-- **A differential operator is determined by its action on functions.** Let `F` be a differential operator such that
for all differential operators `G` the part of `F G` without derivatives vanishes. Then `F = 0`. -/
theorem IsDifferential.eq_zero {F : MultivarPsiDO n R} (hF : IsDifferential F)
    (h : ∀ G : MultivarPsiDO n R, IsDifferential G → (F * G).coeffMono 0 = 0) : F = 0 := by
  obtain ⟨N, hN⟩ := exists_order_bound F
  induction N generalizing F with
  | zero =>
    refine PsiDS.ext_coeffMono fun α => ?_
    rw [coeffMono_zero]
    by_cases hα : ∃ i, α i < 0
    · exact hF α _ hα.choose_spec
    · push Not at hα
      exact hN α (by rw [Nat.cast_zero]; exact Finset.sum_nonneg fun i _ => hα i)
  | succ N ih =>
    have h1 (i : Fin n) : F * ofCoeff (ConfigRing.z i) - ofCoeff (ConfigRing.z i) * F = 0 := by
      refine ih (fun γ k hk => ?_) (fun G hG => ?_) fun γ hγ => ?_
      · rw [coeffMono_commutator_z hF hN]
        by_cases hki : k = i
        · subst hki
          by_cases h2 : γ k + 1 = 0
          · rw [h2, Int.cast_zero, zero_smul]
          · rw [hF _ k (by rw [Pi.add_apply, Pi.single_eq_same]; omega), smul_zero]
        · rw [hF _ k (by rw [Pi.add_apply, Pi.single_eq_of_ne hki]; omega), smul_zero]
      · have h2 : IsDifferential (ofCoeff (ConfigRing.z i) * G) := fun α k hk => by
          rw [coeffMono_ofCoeff_mul, hG α k hk, mul_zero]
        rw [sub_mul, coeffMono_sub, mul_assoc, h _ h2, mul_assoc, coeffMono_ofCoeff_mul, h _ hG, mul_zero, sub_zero]
      · rw [coeffMono_commutator_z hF hN, hN _ ?_, smul_zero]
        rw [totalDegZ_add, totalDegZ_single]
        push_cast
        omega
    refine PsiDS.ext_coeffMono fun β => ?_
    rw [coeffMono_zero]
    by_cases hβ : ∃ i, β i < 0
    · exact hF β _ hβ.choose_spec
    push Not at hβ
    by_cases h0 : β = 0
    · have h2 := h 1 isDifferential_one
      rwa [mul_one, ← h0] at h2
    · obtain ⟨i, hi⟩ : ∃ i, β i ≠ 0 := Function.ne_iff.mp h0
      have h2 := coeffMono_commutator_z hF hN i (β - Pi.single i 1)
      rw [h1, coeffMono_zero, sub_add_cancel, Pi.sub_apply, Pi.single_eq_same, sub_add_cancel] at h2
      have h3 : IsUnit ((β i : ℤ) : R) := by
        have h4 : IsUnit ((β i : ℤ) : ℚ) := (Int.cast_ne_zero.mpr hi).isUnit
        have h5 := h4.map (algebraMap ℚ R)
        rwa [map_intCast] at h5
      exact h3.smul_eq_zero.mp h2.symm

/-- **The action on the expansions of functions.** The operator `T` on the series is the action of the differential
operator `X` on the expansions of functions. The action of `X` on a function `f` is the part of the product `X f`
without derivatives. The condition is imposed for all products of `X` with differential operators. -/
def ActsAs (X : MultivarPsiDO n R) (T : Module.End R (Ser R n)) : Prop := ∀ F : MultivarPsiDO n R, IsDifferential F →
  IsDifferential (X * F) ∧ expand R n ((X * F).coeffMono 0) = T (expand R n (F.coeffMono 0))

variable {X X' : MultivarPsiDO n R} {T T' : Module.End R (Ser R n)}

/-- **The differential operator is determined by its action.** -/
theorem ActsAs.unique (h : ActsAs X T) (h' : ActsAs X' T) : X = X' := by
  have h1 {X : MultivarPsiDO n R} (h : ActsAs X T) : IsDifferential X := by
    have := (h 1 isDifferential_one).1
    rwa [mul_one] at this
  refine sub_eq_zero.mp (IsDifferential.eq_zero (fun α i hi => ?_) fun G hG => ?_)
  · rw [coeffMono_sub, h1 h α i hi, h1 h' α i hi, sub_zero]
  · rw [sub_mul, coeffMono_sub, sub_eq_zero]
    exact expand_injective ((h G hG).2.trans (h' G hG).2.symm)

/-- Sums. -/
theorem ActsAs.add (h : ActsAs X T) (h' : ActsAs X' T') : ActsAs (X + X') (T + T') := fun F hF => by
  refine ⟨fun α i hi => ?_, ?_⟩
  · rw [add_mul, coeffMono_add, (h F hF).1 α i hi, (h' F hF).1 α i hi, add_zero]
  · rw [add_mul, coeffMono_add, map_add, (h F hF).2, (h' F hF).2, LinearMap.add_apply]

/-- Products. -/
theorem ActsAs.mul (h : ActsAs X T) (h' : ActsAs X' T') : ActsAs (X * X') (T * T') := fun F hF => by
  rw [mul_assoc]
  exact ⟨(h _ (h' F hF).1).1, (h _ (h' F hF).1).2.trans (congrArg T (h' F hF).2)⟩

/-- Multiples. -/
theorem ActsAs.smul (r : R) (h : ActsAs X T) : ActsAs (r • X) (r • T) := fun F hF => by
  refine ⟨fun α i hi => ?_, ?_⟩
  · rw [smul_mul_assoc, coeffMono_smul, (h F hF).1 α i hi, smul_zero]
  · rw [smul_mul_assoc, coeffMono_smul, expand_smul, (h F hF).2, LinearMap.smul_apply, ser_smul_def]

/-- Constants. -/
theorem actsAs_algebraMap (r : R) :
    ActsAs (algebraMap R (MultivarPsiDO n R) r) (algebraMap R (Module.End R (Ser R n)) r) := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  exact ActsAs.smul r fun F hF => by rw [one_mul]; exact ⟨hF, rfl⟩

/-- Finite sums. -/
theorem ActsAs.sum {ι : Type*} (S : Finset ι) {X : ι → MultivarPsiDO n R} {T : ι → Module.End R (Ser R n)}
    (h : ∀ k ∈ S, ActsAs (X k) (T k)) : ActsAs (∑ k ∈ S, X k) (∑ k ∈ S, T k) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have := actsAs_algebraMap (n := n) (0 : R)
    rwa [map_zero, map_zero] at this
  | insert k S hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self k S)).add (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

/-- The derivatives act on the expansions of functions. -/
theorem actsAs_xi (i : Fin n) : ActsAs (xi i : MultivarPsiDO n R) (derivSeries i) := fun F hF => by
  refine ⟨fun α k hk => ?_, ?_⟩
  · have h1 : (α - Pi.single i 1 : Fin n → ℤ) k < 0 := by
      rw [Pi.sub_apply]
      by_cases hki : k = i
      · rw [hki, Pi.single_eq_same, ← hki]; omega
      · rw [Pi.single_eq_of_ne hki]; omega
    rw [coeffMono_xi_mul_eq, hF α k hk, hF _ k h1, map_zero, add_zero]
  · rw [coeffMono_xi_mul_eq, hF _ i (by rw [Pi.sub_apply, Pi.single_eq_same, Pi.zero_apply]; omega), zero_add,
      expand_pderiv]
    rfl

/-- The functions act on the expansions of functions. -/
theorem actsAs_ofCoeff (g : ConfigRing n R) :
    ActsAs (ofCoeff g : MultivarPsiDO n R) (mulSeries (expand R n g)) := fun F hF => by
  refine ⟨fun α k hk => ?_, ?_⟩
  · rw [coeffMono_ofCoeff_mul, hF α k hk, mul_zero]
  · rw [coeffMono_ofCoeff_mul, map_mul]
    rfl

variable {e w : Fin n → R} {c : Fin n → Fin n → R}

/-- **Minus the Hamiltonian.** Let `H = -∑ᵢ eᵢ ∂ᵢ² - ∑_{i≠j} cᵢⱼ (xᵢ - xⱼ)⁻²` be the Hamiltonian of `calogeroAlgebra`.
Then `-H` acts on the expansions of functions by `energySeries e c`. -/
theorem actsAs_hamiltonian : ActsAs (-hamiltonian (fun i => -e i) c) (energySeries e c) := by
  have h1 : potentialSeries c = expand R n (potential c) := by
    rw [potential, map_sum, potentialSeries]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [expand_smul, expand_invDiff_sq, ser_smul_def]
  have h2 : (-hamiltonian (fun i => -e i) c : MultivarPsiDO n R) =
      ∑ i, e i • (xi i * xi i) + ofCoeff (potential c) := by
    rw [hamiltonian, neg_sub, sub_eq_neg_add, ← Finset.sum_neg_distrib]
    refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)
    rw [neg_smul, neg_neg, pow_two]
  rw [h2, energySeries, h1]
  exact (ActsAs.sum _ fun i _ => ((actsAs_xi i).mul (actsAs_xi i)).smul _).add (actsAs_ofCoeff _)

/-- **The power sums** act on the expansions of functions by multiplication. -/
theorem actsAs_powerSum (m : ℕ) :
    ActsAs (ofCoeff (weightedPowerSum w m) : MultivarPsiDO n R) (mulSeries (powerSeries w m)) := by
  have h1 : powerSeries w m = expand R n (weightedPowerSum w m) := by
    rw [weightedPowerSum, map_sum, powerSeries]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [expand_smul, map_pow, expand_z, ser_smul_def, coordPow, ite_eq_left (Int.natCast_nonneg m), Int.toNat_natCast]
  rw [h1]
  exact actsAs_ofCoeff _

end Pairs

end VertexAlgebraTools
