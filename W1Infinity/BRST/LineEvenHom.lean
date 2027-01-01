module

public import W1Infinity.BRST.LineEven
public import W1Infinity.Boxes.Fock.BosonModules
public import W1Infinity.VertexAlgebra.WInfinityOPE

import W1Infinity.BRST.CompositeFour
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# One even index: the homomorphism from `W_{1+∞}`

For one even index the free fields are a current `h` of the level `-ε₁ε₂` and a pair `y`, `x` of symplectic bosons.
There is a homomorphism from `W_{1+∞}(ε₁, ε₂, ψ)`, `ψ = 1/(ε₂ε₃)`, to the algebra of these fields that maps `J`, `T`,
`V` to the explicit fields `lineJ`, `lineT`, `lineV`. For linearly independent `ε₁`, `ε₂` its kernel is the ideal of
the box `(0, 1, 1)` (`exists_even_hom`).

*Proof.* The reduced fields `T'` and `W₀` (`W1Infinity.BRST.LineEven`) commute with the current `J`. In the algebra of
the vectors that commute with `J` and on which the zero mode of `T'` is the translation operator, the fields `T'` and
`s W₀` have the operator products of `W_∞` with the central charge `-2`, the constant `μ = 3s²/2` and an arbitrary
constant `ρ` (`wInfinityOPE_reduced`). For `s = ε₃ - ε₂` these are the constants of `W_∞(ε₁, ε₂, ψ)`. So there is a
homomorphism from `W_{1+∞}` that maps `J`, `T - JJ/(2ψ)` and the primary field `W` to `J`, `T'` and `(ε₃ - ε₂) W₀`. It
maps `T` and `V` to the explicit fields by `lineT_even`, `lineV_even`.

The kernel contains the vector `W₍₁₎W - μ ((8/3) T'T' - ∂²T'/2)` of weight four, because the field of weight four is
composite for the free fields. It is not zero in `W_{1+∞}` (`compositeNull_ne_zero`). The ideal of the box `(0, 1, 1)`
is the largest one that does not contain the vacuum, and `4` is the smallest weight in it, so the kernel is this
ideal.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open VertexAlgebraTools VertexSuperAlgebra LinearOPE GeneratingFunctions W1Infinity.W1Inf

/-- Vectors of a vertex subalgebra have the same operator products in the subalgebra. -/
theorem _root_.VertexAlgebraTools.LinearOPE.HasOPE.toSubalgebra {R G W : Type*} [CommRing R] [Algebra ℚ R]
    [AddCommGroup W] [Module R W]
    [VertexSuperAlgebra R W] {D : LinearOPE R G} {φ : G → W} (h : HasOPE D φ) (S : VertexSubalgebra R W)
    (hS : ∀ a, φ a ∈ S.carrier) : HasOPE D fun a => (⟨φ a, hS a⟩ : S.carrier) where
  homog a := Subtype.ext (h.homog a)
  zero a b := by
    refine Subtype.ext ((h.zero a b).trans ?_)
    change _ = S.carrier.subtype _ + _
    rw [map_linComb]
    rfl
  one a b := Subtype.ext (h.one a b)
  ge_two a b n hn := Subtype.ext (h.ge_two a b n hn)

namespace Line

/-! ### The homomorphism for an even vertex algebra -/

section Even

variable {K V : Type*} [Field K] [Algebra ℚ K] [AddCommGroup V] [Module K V] [VertexAlgebra K V]
  {φ : Unit ⊕ (Unit ⊕ Unit) → V}

/-- **The operator products of the reduced fields.** Let `S` be a subalgebra that contains `T'` and `s W₀` and on which
the zero mode of `T'` is the translation operator. In `S` the fields `T'` and `s W₀` have the operator products of `W_∞`
with the central charge `-2`, the constant `μ = 3s²/2` and every constant `ρ`. -/
theorem wInfinityOPE_reduced {ε₂ ε₃ : K} (hφ : HasOPE (linesOPE (fun _ : Unit => Parity.even) (ε₂ * (ε₂ + ε₃))) φ)
    {S : VertexSubalgebra K V} (hS : ∀ v ∈ S.carrier, prod (𝕜 := K) 0 (redT hφ) v = T (𝕜 := K) v)
    (hT : redT hφ ∈ S.carrier) {s : K} (hW : s • redW hφ ∈ S.carrier) (ρ : K) :
    WInfinityOPE K (-2) (3 / 2 * s ^ 2) ρ (⟨redT hφ, hT⟩ : S.carrier) ⟨s • redW hφ, hW⟩ := by
  have _ : CharZero K := algebraRat.charZero K
  have r2 : ratInv K 2 = 1 / 2 := by simp [ratInv]
  have r3 : ratInv K 3 = 1 / 3 := by simp [ratInv]
  have c3 : ratThird K = 1 / 3 := by simp [ratThird]
  obtain ⟨-, t1, t3, t⟩ := redT_redT hφ
  obtain ⟨-, u1, u⟩ := redT_redW hφ
  obtain ⟨w1, w3, w5, w⟩ := redW_redW hφ
  have hr := red_relation hφ
  have hP : PrimaryThree K (-2) (⟨redT hφ, hT⟩ : S.carrier) ⟨s • redW hφ, hW⟩ := by
    refine ⟨fun v => Subtype.ext (hS v v.2), Subtype.ext t1, Subtype.ext (t 2 (by decide)), Subtype.ext (t3.trans ?_),
      fun n hn => Subtype.ext (t n (by simp; omega)), Subtype.ext ?_, fun n hn => Subtype.ext ?_⟩
    · change _ = (ratInv K 2 * -2) • vac (𝕜 := K)
      rw [r2]
      module
    · change prod (𝕜 := K) 1 (redT hφ) (s • redW hφ) = (3 : K) • s • redW hφ
      rw [map_smul, u1, smul_comm]
    · change prod (𝕜 := K) (n : ℤ) (redT hφ) (s • redW hφ) = 0
      rw [map_smul, u n (by simp; omega), smul_zero]
  -- the products of `s W₀` with itself
  have key : ∀ n : ℤ, prod (𝕜 := K) n (s • redW hφ) (s • redW hφ) = s ^ 2 • prod (𝕜 := K) n (redW hφ) (redW hφ) :=
    fun n => by rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, pow_two]
  refine hP.wInfinityOPE_of_composite rfl (Subtype.ext ((key 1).trans ?_)) (Subtype.ext ((key 3).trans ?_))
    (Subtype.ext ((key 4).trans ?_)) (Subtype.ext ((key 5).trans ?_)) (fun n hn => Subtype.ext ((key n).trans ?_))
    (Subtype.ext ?_) ρ
  · change _ = (3 / 2 * s ^ 2) •
      ((8 * ratThird K) • prod (𝕜 := K) (-1) (redT hφ) (redT hφ) - ratHalf K • T (𝕜 := K) (T (𝕜 := K) (redT hφ)))
    rw [w1, half_field, c3]
    module
  · change _ = (2 * (3 / 2 * s ^ 2)) • redT hφ
    rw [w3]
    module
  · exact (congrArg _ (w 4 (by decide))).trans (smul_zero _)
  · change _ = (ratInv K 3 * (3 / 2 * s ^ 2 * -2)) • vac (𝕜 := K)
    rw [w5, r3]
    module
  · exact (congrArg _ (w n (by simp; omega))).trans (smul_zero _)
  · change (8 : K) • prod (𝕜 := K) (-1) (redT hφ) (T (𝕜 := K) (s • redW hφ)) -
      (12 : K) • prod (𝕜 := K) (-1) (T (𝕜 := K) (redT hφ)) (s • redW hφ) =
        T (𝕜 := K) (T (𝕜 := K) (T (𝕜 := K) (s • redW hφ)))
    simp only [map_smul]
    linear_combination (norm := module) s • hr

/-- **The homomorphism** from `W_{1+∞}(ε₁, ε₂, ψ)`, `ψ = 1/(ε₂ε₃)`, to an even vertex algebra with the free fields of
one even index. It maps `J`, the conformal vector `T - JJ/(2ψ)` of `W_∞` and the primary field `W` to `J`, `T'` and
`(ε₃ - ε₂) W₀`. -/
private theorem exists_even_hom_reduced {ε₂ ε₃ : K} {ψ : Kˣ} (hψ : ψ * (ε₂ * ε₃) = 1)
    (hφ : HasOPE (linesOPE (fun _ : Unit => Parity.even) (ε₂ * (ε₂ + ε₃))) φ) :
    ∃ f : VertexAlgHom K (W1Inf K (-ε₂ - ε₃) ε₂ (ψ : K)) V,
      f (J _ _ _) = lineJ ε₂ (ψ : K) (φ (.inl ())) (φ (.inr (.inr ()))) (φ (.inr (.inl ()))) ∧
      f (stressW _ _ ψ) = redT hφ ∧ f (primaryW _ _ ψ) = (ε₃ - ε₂) • redW hφ := by
  have _ : CharZero K := algebraRat.charZero K
  obtain ⟨h2, h3⟩ := mul_ne_zero_iff.mp (right_ne_zero_of_mul_eq_one hψ)
  have hψ' : (ψ : K) = (ε₂ * ε₃)⁻¹ := eq_inv_of_mul_eq_one_left hψ
  have hJ : IsCurrent (R := K) (lineJ ε₂ (ψ : K) (φ (.inl ())) (φ (.inr (.inr ()))) (φ (.inr (.inl ())))) (ψ : K) :=
    isCurrent_of_prod fun n => (lineJ_level hφ hψ n).trans (by rw [sgn_even, one_mul])
  -- the constants of `W_∞(ε₁, ε₂, ψ)`
  have hc : centralCharge (-ε₂ - ε₃) ε₂ (ψ : K) - 1 = -2 := by
    rw [hψ']
    unfold centralCharge sigma₂ sigma₃ eps₃
    field_simp
    ring
  have hμ : muOf (-ε₂ - ε₃) ε₂ ψ = 3 / 2 * (ε₃ - ε₂) ^ 2 := by
    unfold muOf
    rw [Units.val_inv_eq_inv_val, hψ', half_field]
    unfold sigma₂ sigma₃ eps₃
    field_simp
    ring
  -- the subalgebra of the vectors that commute with `J` and on which `T'₍₀₎` is the translation operator
  let S := neutralPart K (lineJ ε₂ (ψ : K) (φ (.inl ())) (φ (.inr (.inr ()))) (φ (.inr (.inl ())))) (redT hφ)
  have hO := wInfinityOPE_reduced hφ (S := S) (fun v hv => hv.2)
    (mem_neutralPart.mpr ⟨fun n => (lineJ_red hφ _ n).1, (redT_redT hφ).1⟩)
    (Submodule.smul_mem _ (ε₃ - ε₂) (mem_neutralPart.mpr ⟨fun n => (lineJ_red hφ _ n).2, (redT_redW hφ).1⟩)) (rhoOf ψ)
  rw [← hc, ← hμ] at hO
  exact exists_hom_of_subalgebra hJ (S := S) inf_le_left hO

end Even

/-! ### A vector of weight four in the kernel -/

section Kernel

variable {K : Type*} [Field K] [Algebra ℚ K] (ε₁ ε₂ : K) (ψ : Kˣ) (μ : K)

/-- The vector `W₍₁₎W - μ ((8/3) T'T' - ∂²T'/2)` of `W_{1+∞}`, where `T' = T - JJ/(2ψ)` and `W` is the primary field of
weight three. -/
private def compositeNull : W1Inf K ε₁ ε₂ (ψ : K) :=
  prod (𝕜 := K) 1 (primaryW ε₁ ε₂ ψ) (primaryW ε₁ ε₂ ψ) -
    μ • ((8 * ratThird K) • prod (𝕜 := K) (-1) (stressW ε₁ ε₂ ψ) (stressW ε₁ ε₂ ψ) -
      ratHalf K • T (𝕜 := K) (T (𝕜 := K) (stressW ε₁ ε₂ ψ)))

/-- This vector has the weight four. -/
private theorem compositeNull_mem_wt : compositeNull ε₁ ε₂ ψ μ ∈ wt K ε₁ ε₂ (ψ : K) 4 := by
  have hT := stressW_mem_wt ε₁ ε₂ ψ
  have hW := primaryW_mem_wt ε₁ ε₂ ψ
  have h1 := prod_mem_wt hW hW 1
  have h2 := prod_mem_wt hT hT (-1)
  have h3 := T_mem_wt (T_mem_wt hT)
  norm_num at h1 h2 h3
  exact sub_mem h1 (Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ _ h2) (Submodule.smul_mem _ _ h3)))

/-- This vector is not zero, because the generator of spin four occurs in `W₍₁₎W` with the coefficient `4`, and it
does not occur in the other terms. -/
private theorem compositeNull_ne_zero : compositeNull ε₁ ε₂ ψ μ ≠ 0 := fun e => by
  have _ : CharZero K := algebraRat.charZero K
  have h1 := genCoeff_primaryW (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) 2 (primaryW_mem ε₁ ε₂ ψ)
  have h2 : genCoeff 2 (primaryW ε₁ ε₂ ψ) = 1 := genCoeff_fullGen (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) 2
  have h3 : genCoeff 3 (prod (𝕜 := K) (-1) (stressW ε₁ ε₂ ψ) (stressW ε₁ ε₂ ψ)) = 0 := by
    have h4 : (stressW ε₁ ε₂ ψ).coeff 0 = 0 := vacCoeff_of_wt (by norm_num) (stressW_mem_wt ε₁ ε₂ ψ)
    rw [genCoeff_apply, coeff_gen_mul, h4, mul_zero, zero_mul, add_zero]
  have h5 : genCoeff 3 (T (𝕜 := K) (T (𝕜 := K) (stressW ε₁ ε₂ ψ))) = 0 := by
    rw [genCoeff_apply, ← prod_neg_two_vac, coeff_gen_prod (by norm_num) (by norm_num)]
  have h6 := congrArg (genCoeff 3) e
  rw [compositeNull, map_sub, map_smul, map_sub, map_smul, map_smul, h1, h2, h3, h5, map_zero] at h6
  norm_num at h6

end Kernel

/-! ### The main statement for one even index -/

/-- **One even index.** Let `h` be a current of the level `-ε₁ε₂` and `y`, `x` a pair of symplectic bosons in a vertex
superalgebra, and let `ε₁ + ε₂ + ε₃ = 0`. There is a homomorphism from `W_{1+∞}(ε₁, ε₂, ψ)`, `ψ = 1/(ε₂ε₃)`, that maps
`J`, `T`, `V` to the explicit fields `lineJ`, `lineT`, `lineV`. If `|0⟩ ≠ 0`, and `ε₁`, `ε₂` are linearly independent
over `ℚ`, its kernel is the ideal of the box `(0, 1, 1)`. -/
theorem exists_even_hom {K W : Type*} [Field K] [Algebra ℚ K] [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W]
    {φ : Unit ⊕ (Unit ⊕ Unit) → W} {ε₁ ε₂ ε₃ ψ : K} (hs : ε₁ + ε₂ + ε₃ = 0) (hψ : ψ * (ε₂ * ε₃) = 1)
    (hφ : HasOPE (linesOPE (fun _ : Unit => Parity.even) (-(ε₁ * ε₂))) φ) :
    ∃ f : VertexAlgHom K (W1Inf K ε₁ ε₂ ψ) (evenPart K W).carrier,
      (f (J ε₁ ε₂ ψ)).1 = lineJ ε₂ ψ (φ (.inl ())) (φ (.inr (.inr ()))) (φ (.inr (.inl ()))) ∧
      (f (stress ε₁ ε₂ ψ)).1 = lineT .even ε₁ ε₂ ψ (φ (.inl ())) (φ (.inr (.inr ()))) (φ (.inr (.inl ()))) ∧
      (f (spin3 ε₁ ε₂ ψ)).1 = lineV .even ε₁ ε₂ ψ (φ (.inl ())) (φ (.inr (.inr ()))) (φ (.inr (.inl ()))) ∧
      (vac (𝕜 := K) (V := W) ≠ 0 → ∀ hε : LinearIndependent ℚ ![ε₁, ε₂],
        LinearMap.ker f.toLinearMap = boxIdeal hε ψ ![0, 1, 1]) := by
  have _ : CharZero K := algebraRat.charZero K
  obtain rfl : ε₁ = -ε₂ - ε₃ := by linear_combination hs
  obtain ⟨ψ, rfl⟩ : ∃ u : Kˣ, (u : K) = ψ := ⟨Units.mk0 ψ (left_ne_zero_of_mul_eq_one hψ), rfl⟩
  rw [show -((-ε₂ - ε₃) * ε₂) = ε₂ * (ε₂ + ε₃) by ring] at hφ
  -- all fields are even
  have hm : ∀ a, φ a ∈ (evenPart K W).carrier := fun a => by
    rw [mem_evenPart]
    refine proj_eq_zero_of_homog (q := Parity.even) (by decide) ?_
    rcases a with a | a | a
    exacts [hφ.homog (.inl a), hφ.homog (.inr (.inl a)), hφ.homog (.inr (.inr a))]
  have hφ' := hφ.toSubalgebra (evenPart K W) hm
  obtain ⟨f, f1, f2, f3⟩ := exists_even_hom_reduced hψ hφ'
  -- `T` and `V` in terms of `J`, `T'` and `W`
  have g2 : stress (-ε₂ - ε₃) ε₂ (ψ : K) = stressW _ _ ψ + (ratHalf K * (ψ : K)⁻¹) • prod (𝕜 := K) (-1) (J _ _ _)
      (J _ _ _) := by
    rw [stressW, Units.val_inv_eq_inv_val]
    module
  have g3 : spin3 (-ε₂ - ε₃) ε₂ (ψ : K) = primaryW _ _ ψ +
      (2 * (ψ : K)⁻¹) • prod (𝕜 := K) (-1) (J _ _ _) (stressW _ _ ψ) +
      (ratThird K * (ψ : K)⁻¹ ^ 2) • prod (𝕜 := K) (-1) (J _ _ _) (prod (𝕜 := K) (-1) (J _ _ _) (J _ _ _)) := by
    rw [primaryW, Units.val_inv_eq_inv_val]
    module
  refine ⟨f, congrArg Subtype.val f1, ?_, ?_, fun hv hε => ?_⟩
  · rw [g2, map_add, map_smul, VertexAlgHom.map_prod, f1, f2]
    exact congrArg Subtype.val (lineT_even hφ' hψ).symm
  · rw [g3, map_add, map_add, map_smul, map_smul, VertexAlgHom.map_prod, VertexAlgHom.map_prod, VertexAlgHom.map_prod,
      f1, f2, f3]
    exact congrArg Subtype.val (lineV_even hφ' hψ).symm
  · have hN : Nontrivial (evenPart K W).carrier := ⟨⟨vac (𝕜 := K), 0, fun e => hv (congrArg Subtype.val e)⟩⟩
    refine ker_eq_boxIdeal f hε ?_ ⟨0, rfl⟩ (x := compositeNull _ _ ψ (3 / 2 * (ε₃ - ε₂) ^ 2)) ?_
      (compositeNull_ne_zero _ _ _ _) ?_
    · simp only [sigma₃, eps₃, boxWeight, Matrix.cons_val, Nat.cast_zero, zero_mul, Nat.cast_one, one_mul]
      linear_combination (-ε₂ - ε₃) * hψ
    · exact_mod_cast compositeNull_mem_wt _ _ _ _
    · have c3 : ratThird K = 1 / 3 := by simp [ratThird]
      rw [compositeNull]
      simp only [map_sub, map_smul, VertexAlgHom.map_prod, VertexAlgHom.map_T, f2, f3, LinearMap.smul_apply,
        (redW_redW hφ').1, half_field, c3]
      module

end Line

end W1Infinity.BRST
