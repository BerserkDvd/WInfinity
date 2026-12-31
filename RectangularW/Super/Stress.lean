module

public import RectangularW.Super.Miura.Stress
public import RectangularW.Super.ParameterChange
public import RectangularW.Super.Truncation

import RectangularW.Super.Points
import VertexAlgebraTools.Basic.MatrixProducts
import VertexAlgebraTools.Constructions.GeneratedImages
import VertexAlgebraTools.Conformal.Modes
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The conformal vector of `W_{1+∞}` with matrix coefficients for even and odd indices

Let `I` be a finite set with at least two elements, let `p` be the parities of its elements, and let `K₁` be the number
of the even indices and `K₂` the number of the odd ones. Let `ε₁`, `ε₃`, `c` be elements of a commutative `ℚ`-algebra,
and put `ε₂ = -((K₁ - K₂) ε₁ + ε₃)` (`eps₂`). Let `u₀, u₁, u₂, …` be the matrices of generators of the algebra
`MatW1Inf p R ε₁ ε₃ c`.

**Theorem** (`MatW1Inf.virasoro`). If `ε₂` is invertible, then

`T = (∑ (-1)^{|a|} u₁^{aa} - (ε₁/2) ∑ (-1)^{|a|} u₀^{ab}₍₋₁₎u₀^{ba} + (ε₃(ε₁c - 1)/2) ∂ ∑ (-1)^{|a|} u₀^{aa})/ε₂`

is a conformal vector with the central charge `-((K₁ - K₂) c/ε₂)(ε₁² - ε₂ε₃ - ε₁²ε₃²c²)`
(`MatW1Inf.virasoro_centralCharge`).

So the formulas are those for even indices (`RectangularW.Stress`) with supertraces in the place of the traces and with
`K₁ - K₂` in the place of `K`. If there are as many even as odd indices, then `ε₂ = -ε₃`, and the central charge is zero
for all parameters.

The products of `T` with the generators contain no signs. With `λ = ε₁c` and `[x]ₖ = x(x-1)⋯(x-k+1)` they are

* `T₍₁₎uₛ = (s + 1) uₛ` (`MatW1Inf.virasoro_prod_one`). The operator `L₀ = T₍₁₎` acts on every basis vector as the
  conformal weight (`MatW1Inf.virasoro_prod_one_basis`).
* `T₍ₘ₊₂₎u_{r+m+1} = ½ (-ε₃)ᵐ⁺¹ [λ - (r + 1)]ₘ₊₁ (m(λ + 1) + 2(r + 1)) u_r` for `m, r ≥ 0`
  (`MatW1Inf.virasoro_prod_succ_succ`).
* `T₍ₛ₊₂₎uₛ^{ab} = ½ (-ε₃)ˢ⁺¹ s(λ + 1) c [λ - 1]ₛ δ_{ab}|0⟩` (`MatW1Inf.virasoro_prod_top`), and `T₍ₙ₎uₛ = 0` for
  `n > s + 2` (`MatW1Inf.virasoro_prod_of_lt`). In particular the currents `u₀` are primary
  (`MatW1Inf.virasoro_prod_current`).

The numerator `P` of `T` (`MatW1Inf.preStress`) is defined for all parameters, also if `ε₂` is not invertible. It is
even (`MatW1Inf.preStress_even`), `P₍₀₎x = ε₂ ∂x` for every vector `x` (`MatW1Inf.preStress_prod_zero`), and all other
products `P₍ₙ₎uₛ` and `P₍ₙ₎P` with `n ≥ 1` are in `MatW1Inf.preStress_stressOPE`.

**The algebras with `L` factors.** If `ε₁` is a unit, `ε₃ = ε₁α`, `ε₁c = L`, and `α + K₁ - K₂` is invertible, then the
truncation from `MatW1Inf p R ε₁ ε₃ c` maps `T` to the conformal vector `miuraVirasoro` of the algebra `miuraW p α L`
(`truncation_virasoro`), and the central charges agree (`truncation_centralCharge`).

*Proof.* The proof is that for even indices: all products are checked for the Miura operators, at the points
`c = L/ε₁`. The operators `P₍₀₎` and `ε₂ ∂` are derivations of all products, because `P` is even.
-/

@[expose] public section

noncomputable section

namespace RectangularW.Super

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

/-! ### The parameter `ε₂` and the central charge -/

section Coeff

variable {R S I : Type*} [CommRing R] [CommRing S] [Fintype I] (f : R →+* S) (p : I → Parity)

/-- The parameter `ε₂ = -((K₁ - K₂) ε₁ + ε₃)`, where `K₁` is the number of the even indices and `K₂` the number of the
odd ones. -/
def eps₂ (ε₁ ε₃ : R) : R := -(sdim R p * ε₁ + ε₃)

/-- A ring homomorphism maps `ε₂` to the parameter `ε₂` of the images of `ε₁` and `ε₃`. -/
theorem map_eps₂ (ε₁ ε₃ : R) : f (eps₂ p ε₁ ε₃) = eps₂ p (f ε₁) (f ε₃) := by
  simp only [eps₂, sdim, map_neg, map_add, map_mul, map_sum, map_sgn]

/-- The number `-(K₁ - K₂) c (ε₁² - ε₂ε₃ - ε₁²ε₃²c²)`. It is `ε₂` times the central charge. -/
def stressCharge (ε₁ ε₃ c : R) : R := -(sdim R p * c * (ε₁ ^ 2 - eps₂ p ε₁ ε₃ * ε₃ - ε₁ ^ 2 * ε₃ ^ 2 * c ^ 2))

/-- A ring homomorphism maps `stressCharge` to the same expression in the images of the parameters. -/
theorem map_stressCharge (ε₁ ε₃ c : R) : f (stressCharge p ε₁ ε₃ c) = stressCharge p (f ε₁) (f ε₃) (f c) := by
  simp only [stressCharge, map_eps₂, sdim, map_neg, map_mul, map_sub, map_pow, map_sum, map_sgn]

end Coeff

/-- **The products for the Miura operator with `L` factors, after normalization**: the vector `-ε₁ P_L` with
`P_L = miuraStress p α L` has the products `StressOPE` with the fields `uₛ = ε₁ˢ Uₛ₊₁`, if `ε₁α = ε₃` and `ε₁c = L`. -/
theorem normMiura_stressOPE {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I]
    {p : I → Parity} {ε₁ ε₃ α c : R} {L : ℕ} (hα : ε₁ * α = ε₃) (hc : ε₁ * c = L) :
    StressOPE ε₁ ε₃ c (eps₂ p ε₁ ε₃) (stressCharge p ε₁ ε₃ c) (-ε₁ • miuraStress p α L) (normMiura p ε₁ α L) := by
  have h := (miuraStress_rows p α L).stressOPE (miura_zero p α L) (miuraStress_self_one p α L)
    (miuraStress_self_three p α L) (fun _ => miuraStress_self_of_ge p α L) hα hc
  rwa [show -ε₁ * (α + sdim R p) = eps₂ p ε₁ ε₃ by rw [eps₂, ← hα]; ring,
    show -ε₁ * (sdim R p * L * (1 + α * sdim R p - ((L : R) ^ 2 - 1) * α ^ 2)) = stressCharge p ε₁ ε₃ c by
      rw [stressCharge, eps₂, ← hα, ← hc]; ring] at h

namespace MatW1Inf

variable {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I] {p : I → Parity} {R : Type*} [CommRing R] [Algebra ℚ R]

/-! ### The vector `P` -/

variable (p) in
/-- The vector `P = ∑ (-1)^{|a|} u₁^{aa} - (ε₁/2) ∑ (-1)^{|a|} u₀^{ab}₍₋₁₎u₀^{ba}
+ (ε₃(ε₁c - 1)/2) ∂ ∑ (-1)^{|a|} u₀^{aa}`. If `ε₂` is invertible, then `P/ε₂` is the conformal vector
`MatW1Inf.virasoro`. -/
def preStress (ε₁ ε₃ c : R) : MatW1Inf p R ε₁ ε₃ c :=
  ∑ a, sgn R (p a) • gen p ε₁ ε₃ c 1 a a - (ratHalf R * ε₁) • ∑ a, sgn R (p a) •
      ∑ b, prod (𝕜 := R) (-1) (gen p ε₁ ε₃ c 0 a b) (gen p ε₁ ε₃ c 0 b a) +
    (ratHalf R * (ε₃ * (ε₁ * c - 1))) • T (𝕜 := R) (∑ a, sgn R (p a) • gen p ε₁ ε₃ c 0 a a)

/-- The vector `P = preStress p ε₁ ε₃ c` is even. -/
theorem preStress_even (ε₁ ε₃ c : R) : proj (𝕜 := R) .even (preStress p ε₁ ε₃ c) = preStress p ε₁ ε₃ c := by
  rw [preStress, map_add, map_sub, map_smul, map_smul, supertrace_even (gen_homog 1),
    supertrace_even (matrix_mul_homog (gen_homog 0) (gen_homog 0) (-1)), isHomog_T (supertrace_even (gen_homog 0))]

section Hom

variable {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) {ε₁ ε₃ c : R}

/-- A change of the parameters preserves the vector `preStress`. -/
theorem map_preStress {ε₁' ε₃' c' : S} (h₁ : f ε₁ = ε₁') (h₃ : f ε₃ = ε₃') (hc : f c = c') :
    map f h₁ h₃ hc (preStress p ε₁ ε₃ c) = preStress p ε₁' ε₃' c' := by
  have h := map_isVertexHom (p := p) f h₁ h₃ hc
  simp only [preStress, map_add, map_sub, map_sum, map_smulₛₗ, h.map_prod, h.map_T, map_gen, map_mul, map_ratHalf,
    map_one, map_sgn, h₁, h₃, hc]

/-- A homomorphism that maps the generators `uₛ` to `ε₁ˢ Uₛ₊₁` maps the vector `preStress` to `-ε₁ P_L`. -/
private theorem hom_preStress {α : S} {L : ℕ} (hα : f ε₁ * α = f ε₃) (hc : f ε₁ * f c = L)
    {φ : MatW1Inf p R ε₁ ε₃ c →ₛₗ[f] AffineCopies p α} (hφ : IsVertexHom φ)
    (h : ∀ s a b, φ (gen p ε₁ ε₃ c s a b) = normMiura p (f ε₁) α L s a b) :
    φ (preStress p ε₁ ε₃ c) = -f ε₁ • miuraStress p α L := by
  simp only [preStress, miuraStress, map_add, map_sub, map_sum, map_smulₛₗ, hφ.map_prod, hφ.map_T, h, map_mul,
    map_ratHalf, map_one, map_sgn, hc, normMiura, zero_add, pow_zero, pow_one, one_smul, ← hα,
      smul_comm (sgn S _) (f ε₁),
    ← Finset.smul_sum, Nat.reduceAdd]
  module

end Hom

section Products

variable (p) (ε₁ ε₃ c : R)

/-- **All products of `P = preStress p ε₁ ε₃ c` with the generators and with itself**, for all parameters: they are
those of `ε₂` times a conformal vector, see `StressOPE`. The next theorems are the single products. -/
theorem preStress_stressOPE : StressOPE ε₁ ε₃ c (eps₂ p ε₁ ε₃) (stressCharge p ε₁ ε₃ c) (preStress p ε₁ ε₃ c)
    (gen p ε₁ ε₃ c) := by
  -- over the polynomial ring the products can be checked for the Miura operators
  have h : StressOPE MatPar.e₁ MatPar.e₃ MatPar.c (eps₂ p MatPar.e₁ MatPar.e₃)
      (stressCharge p MatPar.e₁ MatPar.e₃ MatPar.c) (preStress p MatPar.e₁ MatPar.e₃ MatPar.c)
      (gen p MatPar.e₁ MatPar.e₃ MatPar.c) :=
    .of_family (pointHom_isVertexHom (p := p)) (fun _ _ => ext_of_points) fun L => by
      have h1 : genPt L MatPar.e₁ = GenRing.eps₁ := genPt_X_zero L
      have hα : genPt L MatPar.e₁ * (GenRing.eps₃ * GenRing.inv) = genPt L MatPar.e₃ := by
        rw [h1, show genPt L MatPar.e₃ = _ from genPt_X_one L, GenRing.eps₁_mul_alpha]
      have hc : genPt L MatPar.e₁ * genPt L MatPar.c = L := by
        rw [h1, show genPt L MatPar.c = _ from genPt_X_two L, GenRing.eps₁_mul_charge]
      rw [hom_preStress (genPt L) hα hc (pointHom_isVertexHom L) fun s a b => by rw [pointHom_gen, h1]]
      simp only [pointHom_gen, map_eps₂, map_stressCharge, ← h1]
      exact normMiura_stressOPE hα hc
  simpa only [map_gen, map_preStress, map_eps₂, map_stressCharge, matParHom_e₁, matParHom_e₃, matParHom_c] using
    h.map (map_isVertexHom (matParHom ε₁ ε₃ c) (matParHom_e₁ ε₁ ε₃ c) (matParHom_e₃ ε₁ ε₃ c) (matParHom_c ε₁ ε₃ c))

/-- **The operator `P₍₀₎`** of `P = preStress p ε₁ ε₃ c` is `ε₂ ∂` on the whole algebra. -/
theorem preStress_prod_zero (x : MatW1Inf p R ε₁ ε₃ c) :
    prod (𝕜 := R) 0 (preStress p ε₁ ε₃ c) x = eps₂ p ε₁ ε₃ • T (𝕜 := R) x :=
  prod_zero_eq_smul_T_of_even (preStress_even ε₁ ε₃ c)
    (by rintro _ ⟨i, rfl⟩; exact (preStress_stressOPE p ε₁ ε₃ c).prod_zero _ _ _)
    (vertexClosure_gen p ε₁ ε₃ c ▸ Submodule.mem_top)

/-- `P₍₁₎uₛ = ε₂ (s + 1) uₛ` for `P = preStress p ε₁ ε₃ c`. -/
theorem preStress_prod_one (s : ℕ) (a b : I) : prod (𝕜 := R) 1 (preStress p ε₁ ε₃ c) (gen p ε₁ ε₃ c s a b) =
    (eps₂ p ε₁ ε₃ * ((s + 1 : ℕ) : R)) • gen p ε₁ ε₃ c s a b := (preStress_stressOPE p ε₁ ε₃ c).prod_one s a b

/-- `P₍ₘ₊₂₎u_{r+m+1} = ε₂ ½ (-ε₃)ᵐ⁺¹ [ε₁c - (r + 1)]ₘ₊₁ (m(ε₁c + 1) + 2(r + 1)) u_r` for `P = preStress p ε₁ ε₃ c`. -/
theorem preStress_prod_succ_succ (r m : ℕ) (a b : I) :
    prod (𝕜 := R) ((m + 2 : ℕ) : ℤ) (preStress p ε₁ ε₃ c) (gen p ε₁ ε₃ c (r + m + 1) a b) =
      (eps₂ p ε₁ ε₃ * stressCoeff ε₁ ε₃ c r m) • gen p ε₁ ε₃ c r a b :=
  (preStress_stressOPE p ε₁ ε₃ c).prod_succ_succ r m a b

/-- The highest pole: `P₍ₛ₊₂₎uₛ^{ab} = ε₂ ½ (-ε₃)ˢ⁺¹ s(ε₁c + 1) c [ε₁c - 1]ₛ δ_{ab}|0⟩` for
`P = preStress p ε₁ ε₃ c`. -/
theorem preStress_prod_top (s : ℕ) (a b : I) :
    prod (𝕜 := R) ((s + 2 : ℕ) : ℤ) (preStress p ε₁ ε₃ c) (gen p ε₁ ε₃ c s a b) =
      (eps₂ p ε₁ ε₃ * (stressTop ε₁ ε₃ c s * dl R a b)) • vac (𝕜 := R) :=
  (preStress_stressOPE p ε₁ ε₃ c).prod_top s a b

/-- `P₍ₙ₎uₛ = 0` for `P = preStress p ε₁ ε₃ c` and `n > s + 2`. -/
theorem preStress_prod_of_lt {s n : ℕ} (hn : s + 2 < n) (a b : I) :
    prod (𝕜 := R) (n : ℤ) (preStress p ε₁ ε₃ c) (gen p ε₁ ε₃ c s a b) = 0 :=
  (preStress_stressOPE p ε₁ ε₃ c).prod_of_lt hn a b

/-- `P₍ₙ₎u₀ = 0` for `P = preStress p ε₁ ε₃ c` and `n ≥ 2`. -/
theorem preStress_prod_current {n : ℕ} (hn : 2 ≤ n) (a b : I) :
    prod (𝕜 := R) (n : ℤ) (preStress p ε₁ ε₃ c) (gen p ε₁ ε₃ c 0 a b) = 0 := by
  rcases hn.eq_or_lt with rfl | hn
  · refine (preStress_prod_top p ε₁ ε₃ c 0 a b).trans ?_
    rw [stressTop, Nat.cast_zero, zero_mul, mul_zero, zero_mul, zero_mul, mul_zero, zero_smul]
  · exact preStress_prod_of_lt p ε₁ ε₃ c hn a b

/-- `P₍₁₎P = 2ε₂ P` for `P = preStress p ε₁ ε₃ c`. -/
theorem preStress_self_one : prod (𝕜 := R) 1 (preStress p ε₁ ε₃ c) (preStress p ε₁ ε₃ c) =
    (2 * eps₂ p ε₁ ε₃) • preStress p ε₁ ε₃ c := (preStress_stressOPE p ε₁ ε₃ c).self_one

/-- `P₍₃₎P = -ε₂ ½ (K₁ - K₂) c (ε₁² - ε₂ε₃ - ε₁²ε₃²c²)|0⟩` for `P = preStress p ε₁ ε₃ c`. -/
theorem preStress_self_three : prod (𝕜 := R) 3 (preStress p ε₁ ε₃ c) (preStress p ε₁ ε₃ c) =
    (eps₂ p ε₁ ε₃ * (ratHalf R * stressCharge p ε₁ ε₃ c)) • vac (𝕜 := R) := (preStress_stressOPE p ε₁ ε₃ c).self_three

/-- `P₍ₙ₎P = 0` for `P = preStress p ε₁ ε₃ c` and `n ≥ 4`. -/
theorem preStress_self_of_ge {n : ℕ} (hn : 4 ≤ n) :
    prod (𝕜 := R) (n : ℤ) (preStress p ε₁ ε₃ c) (preStress p ε₁ ε₃ c) = 0 :=
  (preStress_stressOPE p ε₁ ε₃ c).self_of_ge hn

/-- `P₍₂₎P = 0` for `P = preStress p ε₁ ε₃ c`. -/
theorem preStress_self_two : prod (𝕜 := R) 2 (preStress p ε₁ ε₃ c) (preStress p ε₁ ε₃ c) = 0 :=
  prod_two_self_of_even (preStress_even ε₁ ε₃ c) (preStress_self_three p ε₁ ε₃ c)
    fun _ => preStress_self_of_ge p ε₁ ε₃ c

end Products

/-! ### The conformal vector `T = P/ε₂` -/

section Virasoro

variable {ε₁ ε₃ : R} (c : R) {e : R} (he : eps₂ p ε₁ ε₃ * e = 1)

/-- **The conformal vector of `W_{1+∞}` with matrix coefficients** for even and odd indices. Let `ε₂` be invertible with
the inverse `e`. Then `T = (∑ (-1)^{|a|} u₁^{aa} - (ε₁/2) ∑ (-1)^{|a|} u₀^{ab}₍₋₁₎u₀^{ba}
+ (ε₃(ε₁c - 1)/2) ∂ ∑ (-1)^{|a|} u₀^{aa})/ε₂` is a conformal vector with the central charge
`-((K₁ - K₂) c/ε₂)(ε₁² - ε₂ε₃ - ε₁²ε₃²c²)`. -/
def virasoro : VirasoroElement R (MatW1Inf p R ε₁ ε₃ c) :=
  superScaledVirasoro (preStress_even ε₁ ε₃ c) he (preStress_prod_zero p ε₁ ε₃ c) (preStress_self_one p ε₁ ε₃ c)
    (preStress_self_three p ε₁ ε₃ c) fun _ => preStress_self_of_ge p ε₁ ε₃ c

/-- The conformal vector is `T = P/ε₂` with `P = preStress p ε₁ ε₃ c`. -/
theorem virasoro_omega : (virasoro c he).omega = e • preStress p ε₁ ε₃ c := rfl

/-- **The central charge** `-((K₁ - K₂) c/ε₂)(ε₁² - ε₂ε₃ - ε₁²ε₃²c²)`. -/
theorem virasoro_centralCharge : (virasoro c he).centralCharge =
    -(e * (sdim R p * c * (ε₁ ^ 2 - eps₂ p ε₁ ε₃ * ε₃ - ε₁ ^ 2 * ε₃ ^ 2 * c ^ 2))) := mul_neg _ _

private theorem virasoro_prod {n : ℤ} {x y : MatW1Inf p R ε₁ ε₃ c} {k : R}
    (h : prod (𝕜 := R) n (preStress p ε₁ ε₃ c) x = (eps₂ p ε₁ ε₃ * k) • y) :
    prod (𝕜 := R) n (virasoro c he).omega x = k • y := by
  rw [virasoro_omega, map_smul, LinearMap.smul_apply, h, smul_smul, ← mul_assoc, mul_comm e, he, one_mul]

/-- **The generators `uₛ` have the conformal weight `s + 1`**: `T₍₁₎uₛ = (s + 1) uₛ`. -/
theorem virasoro_prod_one (s : ℕ) (a b : I) :
    prod (𝕜 := R) 1 (virasoro c he).omega (gen p ε₁ ε₃ c s a b) = ((s + 1 : ℕ) : R) • gen p ε₁ ε₃ c s a b :=
  virasoro_prod c he (preStress_prod_one p ε₁ ε₃ c s a b)

/-- **`L₀ = T₍₁₎` is the conformal weight.** The basis vector of a monomial is an eigenvector of `L₀`, and the
eigenvalue is the sum of the weights `s + 1 + r` of its letters `((s, a, b), r)`. -/
theorem virasoro_prod_one_basis (m : MatMonomial p) : prod (𝕜 := R) 1 (virasoro c he).omega (basis m) =
    (wordWt matWt (ordered m.1) : R) • (basis m : MatW1Inf p R ε₁ ε₃ c) := by
  rw [basis_eq_modeWord]
  generalize ordered m.1 = l
  induction l with
  | nil => rw [modeWord_nil, prod_vac_nonneg _ _ zero_le_one, wordWt_nil, Nat.cast_zero, zero_smul]
  | cons x l ih =>
    have h : prod (𝕜 := R) 1 (virasoro c he).omega (matGen (gen p ε₁ ε₃ c) x.1) =
        (matWt x.1 : R) • matGen (gen p ε₁ ε₃ c) x.1 := virasoro_prod_one c he _ _ _
    rw [modeWord_cons, stress_one_mode_of_even (virasoro c he).omega_even ((virasoro c he).L_neg_one_eq_T _) h, ih,
      map_smul, wordWt_cons]
    push_cast
    module

/-- **The poles of order at least three** in the products with the generators:
`T₍ₘ₊₂₎u_{r+m+1} = ½ (-ε₃)ᵐ⁺¹ [ε₁c - (r + 1)]ₘ₊₁ (m(ε₁c + 1) + 2(r + 1)) u_r`. -/
theorem virasoro_prod_succ_succ (r m : ℕ) (a b : I) :
    prod (𝕜 := R) ((m + 2 : ℕ) : ℤ) (virasoro c he).omega (gen p ε₁ ε₃ c (r + m + 1) a b) =
      stressCoeff ε₁ ε₃ c r m • gen p ε₁ ε₃ c r a b :=
  virasoro_prod c he (preStress_prod_succ_succ p ε₁ ε₃ c r m a b)

/-- **The highest pole** in the products with the generators:
`T₍ₛ₊₂₎uₛ^{ab} = ½ (-ε₃)ˢ⁺¹ s(ε₁c + 1) c [ε₁c - 1]ₛ δ_{ab}|0⟩`. -/
theorem virasoro_prod_top (s : ℕ) (a b : I) :
    prod (𝕜 := R) ((s + 2 : ℕ) : ℤ) (virasoro c he).omega (gen p ε₁ ε₃ c s a b) =
      (stressTop ε₁ ε₃ c s * dl R a b) • vac (𝕜 := R) :=
  virasoro_prod c he (preStress_prod_top p ε₁ ε₃ c s a b)

/-- `T₍ₙ₎uₛ = 0` for `n > s + 2`. -/
theorem virasoro_prod_of_lt {s n : ℕ} (hn : s + 2 < n) (a b : I) :
    prod (𝕜 := R) (n : ℤ) (virasoro c he).omega (gen p ε₁ ε₃ c s a b) = 0 := by
  rw [virasoro_omega, map_smul, LinearMap.smul_apply, preStress_prod_of_lt p ε₁ ε₃ c hn, smul_zero]

/-- **The currents `u₀` are primary**: `T₍ₙ₎u₀ = 0` for `n ≥ 2`. -/
theorem virasoro_prod_current {n : ℕ} (hn : 2 ≤ n) (a b : I) :
    prod (𝕜 := R) (n : ℤ) (virasoro c he).omega (gen p ε₁ ε₃ c 0 a b) = 0 := by
  rw [virasoro_omega, map_smul, LinearMap.smul_apply, preStress_prod_current p ε₁ ε₃ c hn, smul_zero]

end Virasoro

end MatW1Inf

/-! ### The conformal vector of the algebras with `L` factors -/

section Finite

variable {I : Type*} [DecidableEq I] [Fintype I] {p : I → Parity} {R : Type*} [CommRing R] [Algebra ℚ R] {α : R} {L : ℕ}
  {ε₁ ε₃ c e e' : R} (he : (α + sdim R p) * e = 1)

omit [Algebra ℚ R] [DecidableEq I] in
/-- The relation `ε₂ = -ε₁(α + K₁ - K₂)` for the inverses. -/
private theorem inv_eps₂_mul (he : (α + sdim R p) * e = 1) (hα : ε₁ * α = ε₃) (he' : eps₂ p ε₁ ε₃ * e' = 1) :
    e' * -ε₁ = e := by
  rw [eps₂, ← hα] at he'
  linear_combination e * he' + (e' * ε₁) * he

variable [Nontrivial I]

/-- The truncation to `L` factors maps the vector `preStress p ε₁ ε₃ c` to `-ε₁ miuraStress p α L`. -/
theorem truncation_preStress (hε : IsUnit ε₁) (hα : ε₁ * α = ε₃) (hc : ε₁ * c = L) :
    MatW1Inf.truncation hε hα hc (MatW1Inf.preStress p ε₁ ε₃ c) = -ε₁ • miuraStress p α L :=
  MatW1Inf.hom_preStress (RingHom.id R) hα hc (MatW1Inf.eval_normMiura_isVertexHom hε hα hc)
    fun s a b => MatW1Inf.eval_gen _ s a b

/-- **The truncation maps the conformal vector to the conformal vector** of the algebra with `L` factors. -/
theorem truncation_virasoro (hε : IsUnit ε₁) (hα : ε₁ * α = ε₃) (hc : ε₁ * c = L) (he' : eps₂ p ε₁ ε₃ * e' = 1) :
    MatW1Inf.truncation hε hα hc (MatW1Inf.virasoro c he').omega = (miuraVirasoro p α L he).omega.1 := by
  rw [MatW1Inf.virasoro_omega, map_smul, truncation_preStress, smul_smul, inv_eps₂_mul he hα he', miuraVirasoro_omega]

/-- **The central charges agree** at `c = L/ε₁`. -/
theorem truncation_centralCharge (hα : ε₁ * α = ε₃) (hc : ε₁ * c = L) (he' : eps₂ p ε₁ ε₃ * e' = 1) :
    (MatW1Inf.virasoro c he').centralCharge = (miuraVirasoro p α L he).centralCharge := by
  rw [MatW1Inf.virasoro_centralCharge, miuraVirasoro_centralCharge, ← inv_eps₂_mul he hα he', ← hc, ← hα, eps₂]
  ring

end Finite

end RectangularW.Super
