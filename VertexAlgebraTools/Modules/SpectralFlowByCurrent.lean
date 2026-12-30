module

public import VertexAlgebraTools.Modules.SpectralFlow
public import VertexAlgebraTools.Constructions.LoopCoefficients
public import VertexAlgebraTools.Modules.ShiftByCurrent

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# The spectral flow by a current

Let `D` be a list of linear operator products and `V = Voa D`. A spectral flow (`Modules.SpectralFlow`) replaces the
modes of the generators by `a₍ₙ₊q_a₎ + κ_a δ_{n,0}`. Often it is the flow by a current: there is an even element `h` of
`V` with

    h(z) a(w) ~ κ_a/(z-w)² + q_a a(w)/(z-w)

for all generators `a` (`LinearOPE.SpectralFlow.GeneratedBy`). This file contains the modes of all elements `x` of `V`
with `h₍₀₎x = 0` in the flow of a module. Let

    Δ(z) = exp(∑_{n ≥ 1} ((-1)^{n+1}/n) h₍ₙ₎ z⁻ⁿ) = ∑_k Δ_k z⁻ᵏ          (`superShiftCoeff h k = Δ_k`)

be Li's operator.

* `LinearOPE.SpectralFlow.GeneratedBy.module_act`: **if `h₍₀₎x = 0`, then `x` acts on the module with the flow by**

      x₍ₙ₎' = ∑_{k ≥ 0} (Δ_k x)₍ₙ₋ₖ₎.

* `LinearOPE.SpectralFlow.GeneratedBy.module_act_of_commute`: in particular the elements that commute with `h`, that is
  `h₍ᵢ₎x = 0` for all `i ≥ 0`, act on the module with the flow by the same operators as without a flow.
* `LinearOPE.SpectralFlow.GeneratedBy.module_act_hom`: **the relation to the shift of modules over an even vertex
  algebra.** Let `f : C → V` be a homomorphism from an even vertex algebra, and let `u ∈ C` be a current whose zero mode
  vanishes on `C` and whose positive modes are locally nilpotent on `C`, such that `h₍ᵢ₎f(c) = f(u₍ᵢ₎c)` for all `c ∈ C`
  and `i ≥ 0`. This does not mean that `h = f(u)`: the difference only has to commute with the image of `C`. Then the
  module with the flow, as a module over `C`, is the module without the flow, shifted by the current `u` in the sense of
  `VertexModule.shift`.

For even vertex algebras and charges zero the formula is the definition of the shifted module in
`VertexAlgebraTools.Modules.ShiftByCurrent`. The point here is that `V` can have odd elements and generators with
charges different from zero.

*Proof.* The flow of a module is the restriction of the loop module along the homomorphism `Θ` from `V` to the loop
algebra `V ⊗ K[t, t⁻¹]` with `Θ(a) = a t^{q_a} + κ_a t⁻¹`, and `x tᵏ` acts on the loop module by `x₍ₙ₊ₖ₎`. So one has to
show `Θ(x) = ∑_k (Δ_k x) t⁻ᵏ` for `h₍₀₎x = 0`. There are three steps.

1. *A differential equation* (`GeneratedBy.ddt`). For all `x ∈ V`

       (d/dt) Θ(x) = (h t⁻¹)₍₀₎ Θ(x) = ∑_{i ≥ 0} (-1)ⁱ t⁻ⁱ⁻¹ h₍ᵢ₎Θ(x).

   Both `d/dt` and the zero mode of `h t⁻¹` are derivations of the products of the loop algebra, and `Θ` is a
   homomorphism. So it is enough to check the equation for the generators, where both sides are
   `q_a a t^{q_a-1} - κ_a t⁻²`. In the same way one sees that `h₍ᵢ₎Θ(x) = Θ(h₍ᵢ₎x)`. For the coefficients `Θ_j(x)` of
   `tʲ` this gives the recursion `j Θ_j(x) = ∑_{i ≥ 0} (-1)ⁱ Θ_{j+i}(h₍ᵢ₎x)`.
2. *The leading term* (`GeneratedBy.mem_leading_zero`). If `x` is a product of generators and `c` is the sum of their
   charges, then `Θ(x)` is `x tᶜ`, plus terms with smaller powers of `t`. This follows by induction on the number of
   the generators. The operator `h₍₀₎` multiplies `x` by `c`. So a vector with `h₍₀₎x = 0` is a combination of products
   with `c = 0`, and `Θ(x) = x + O(t⁻¹)`.
3. Therefore `Θ_0(x) = x`, `Θ_j(x) = 0` for `j > 0`, and the recursion for the other coefficients is the recursion
   `k Δ_k = ∑_{i=1}^{k} (-1)^{i+1} Δ_{k-i} h₍ᵢ₎` for the coefficients of the exponential
   (`GeneratedBy.smul_superShiftCoeff`).

*Sources.* The formula with `Δ(z)` is due to H. Li, *Local systems of twisted vertex operators, vertex operator
superalgebras and twisted modules*, arXiv:q-alg/9504022v1, Proposition 5.4; see also his arXiv:q-alg/9504026v1, (2.24)
and Proposition 2.14.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra LinearOPE LaurentVoa
open Finset (range)
open scoped TensorProduct

/-! ### Li's operator -/

/-- **The operator `Δ_k`** for an element `h` of a vertex superalgebra: the coefficient of `z⁻ᵏ` in
`exp(∑_{n ≥ 1} ((-1)^{n+1}/n) h₍ₙ₎ z⁻ⁿ)`. -/
def superShiftCoeff {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]
    (h : V) (k : ℕ) : Module.End R V :=
  ModuleShift.expCoeff R (PowerSeries.X * PowerSeries.mk fun n : ℕ =>
    ((-1 : R) ^ n * ratInv R (n + 1)) • prod (𝕜 := R) ((n : ℤ) + 1) h) k

/-- For an even vertex algebra this is the operator `shiftCoeff h k` of `VertexAlgebraTools.Modules.ShiftByCurrent`. -/
theorem superShiftCoeff_eq {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]
    (h : V) (k : ℕ) : superShiftCoeff (R := R) h k = shiftCoeff (R := R) h k := rfl

/-- `Δ_0 = 1`. -/
theorem superShiftCoeff_zero {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]
    [VertexSuperAlgebra R V] (h : V) : superShiftCoeff (R := R) h 0 = 1 := ModuleShift.expCoeff_zero _

/-- Let `h(z)a(w) ~ κ/(z-w)² + q a(w)/(z-w)` with an even `h`. Then `[h₍ₙ₎, a₍ₘ₎] = q a₍ₘ₊ₙ₎ + nκ δ_{m+n,0}` for
`n ≥ 0`. -/
private theorem comm_of_linear {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]
    [VertexSuperAlgebra R V] {h a : V} {r : Parity} {q κ : R} (hp : proj (𝕜 := R) Parity.even h = h)
    (ha : proj (𝕜 := R) r a = a) (h0 : prod (𝕜 := R) 0 h a = q • a) (h1 : prod (𝕜 := R) 1 h a = κ • vac (𝕜 := R))
    (h2 : ∀ n : ℤ, 2 ≤ n → prod (𝕜 := R) n h a = 0) (n : ℕ) (m : ℤ) (x : V) :
    prod (𝕜 := R) (n : ℤ) h (prod (𝕜 := R) m a x) = prod (𝕜 := R) m a (prod (𝕜 := R) (n : ℤ) h x) +
      (q • prod (𝕜 := R) (m + n) a x + if m + n = 0 then (n * κ) • x else 0) := by
  have e := borcherds_comm (𝕜 := R) x n m hp ha
  rw [Parity.koszulSign_even_left, one_smul, finiteSum_eq_sum_range (N := 2) fun j hj => by
    rw [h2 j (by omega), map_zero, LinearMap.zero_apply, smul_zero], Finset.sum_range_succ,
    Finset.sum_range_one, genChoose_zero_right, genChoose_one_right, one_smul, Nat.cast_zero, Nat.cast_one, h0,
    h1, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, sub_zero, sub_eq_iff_eq_add'] at e
  rw [e, add_comm (n : ℤ) m, smul_smul]
  congr 2
  split_ifs with hm
  · rw [hm, zero_sub, vac_neg_one, Int.cast_natCast]
  · rw [vac_prod_ne _ _ (by omega), smul_zero]

namespace LinearOPE.SpectralFlow

variable {K G : Type*} [Field K] [Algebra ℚ K] {D : LinearOPE K G}

/-! ### The current of a flow -/

/-- **The flow is generated by the current `h`**: `h` is an even element of `Voa D` with the operator products
`h(z)a(w) ~ κ_a/(z-w)² + q_a a(w)/(z-w)` for all generators `a`, where `q_a` are the charges and `κ_a` the constants of
the flow. -/
structure GeneratedBy (F : D.SpectralFlow) (h : D.Voa) : Prop where
  /-- The element `h` is even. -/
  par : proj (𝕜 := K) Parity.even h = h
  /-- The simple poles are given by the charges. -/
  zero : ∀ a, prod (𝕜 := K) 0 h (Voa.gen D a) = (F.charge a : K) • Voa.gen D a
  /-- The double poles are given by the constants. -/
  one : ∀ a, prod (𝕜 := K) 1 h (Voa.gen D a) = F.const a • vac (𝕜 := K)
  /-- There are no poles of higher order. -/
  ge_two : ∀ a (n : ℤ), 2 ≤ n → prod (𝕜 := K) n h (Voa.gen D a) = 0

/-- Two linear maps on `Voa D` agree if they agree on the vacuum and behave in the same way under the modes of the
generators. -/
private theorem eq_of_gen {M : Type*} [AddCommGroup M] [Module K M] {f g : D.Voa →ₗ[K] M}
    (h0 : f (vac (𝕜 := K)) = g (vac (𝕜 := K))) (h : ∀ a (m : ℤ) w, f w = g w →
      f (prod (𝕜 := K) m (Voa.gen D a) w) = g (prod (𝕜 := K) m (Voa.gen D a) w)) (x : D.Voa) : f x = g x :=
  LinearMap.mem_eqLocus.mp (Voa.mem_of_homog (N := LinearMap.eqLocus f g) h0 (fun a m _ w _ hw => h a m w hw) x)

omit [Algebra ℚ K] in
/-- A generator with a constant has the charge zero. -/
private theorem charge_mul_const (F : D.SpectralFlow) (a : G) : (F.charge a : K) * F.const a = 0 := by
  by_cases h : F.charge a = 0
  · rw [h, Int.cast_zero, zero_mul]
  · rw [F.const_charge a h, mul_zero]

/-- The homomorphism `Θ` from `Voa D` to the loop algebra with `Θ(a) = a t^{q_a} + κ_a t⁻¹`. -/
private def loopHom (F : D.SpectralFlow) : VertexAlgHom K D.Voa (D.Voa ⊗[K] LaurentVoa K) := F.hasOPE_loopGen.lift

/-- The image `Θ(a) = a t^{q_a} + κ_a t⁻¹` of a generator. -/
private theorem loopHom_gen (F : D.SpectralFlow) (a : G) : F.loopHom (Voa.gen D a) =
    Voa.gen D a ⊗ₜ mono K (F.charge a) + F.const a • vac (𝕜 := K) ⊗ₜ mono K (-1) := F.hasOPE_loopGen.lift_gen a

/-- The coefficients of the image of a generator. -/
private theorem loopCoeff_loopHom_gen (F : D.SpectralFlow) (a : G) (j : ℤ) : loopCoeff j (F.loopHom (Voa.gen D a)) =
    (if F.charge a = j then Voa.gen D a else 0) + if j = -1 then F.const a • vac (𝕜 := K) else 0 := by
  rw [loopHom_gen, map_add, map_smul, loopCoeff_tmul, loopCoeff_tmul, smul_ite, smul_zero]
  simp only [eq_comm (a := (-1 : ℤ))]

variable {F : D.SpectralFlow} {h : D.Voa} (hF : F.GeneratedBy h)
include hF

/-- The commutators of the modes `h₍ₙ₎`, `n ≥ 0`, with the modes of the generators. -/
private theorem GeneratedBy.comm_gen (n : ℕ) (a : G) (m : ℤ) (x : D.Voa) :
    prod (𝕜 := K) (n : ℤ) h (prod (𝕜 := K) m (Voa.gen D a) x) =
      prod (𝕜 := K) m (Voa.gen D a) (prod (𝕜 := K) (n : ℤ) h x) +
        ((F.charge a : K) • prod (𝕜 := K) (m + n) (Voa.gen D a) x + if m + n = 0 then (n * F.const a) • x else 0) :=
  comm_of_linear hF.par (Voa.gen_homog D a) (hF.zero a) (hF.one a) (hF.ge_two a) n m x

/-- The modes `h₍ᵢ₎`, `i ≥ 0`, commute with each other. -/
private theorem GeneratedBy.comm (i j : ℕ) (x : D.Voa) :
    prod (𝕜 := K) (i : ℤ) h (prod (𝕜 := K) (j : ℤ) h x) = prod (𝕜 := K) (j : ℤ) h (prod (𝕜 := K) (i : ℤ) h x) := by
  refine eq_of_gen (f := prod (𝕜 := K) (i : ℤ) h ∘ₗ prod (𝕜 := K) (j : ℤ) h)
    (g := prod (𝕜 := K) (j : ℤ) h ∘ₗ prod (𝕜 := K) (i : ℤ) h) ?_ (fun a m w hw => ?_) x
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, prod_vac_nonneg _ _ (by omega), prod_vac_nonneg _ _ (by omega),
      map_zero, map_zero]
  · have h0 : ∀ i : ℕ, (F.charge a : K) * (i * F.const a) = 0 := fun i => by
      rw [mul_left_comm, F.charge_mul_const, mul_zero]
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at hw ⊢
    simp only [hF.comm_gen, map_add, map_smul, hw, smul_add, smul_ite, smul_smul, smul_zero, h0, zero_smul, ite_self,
      add_zero, apply_ite (prod (𝕜 := K) _ h), map_zero, add_right_comm m (i : ℤ) j]
    abel

/-! ### The differential equation -/

/-- **The differential equation** `(d/dt) Θ(x) = (h t⁻¹)₍₀₎ Θ(x)`. The operator `d/dt` is the difference of the
translation operator of the loop algebra and of `loopT`. -/
private theorem GeneratedBy.ddt (x : D.Voa) : T (𝕜 := K) (F.loopHom x) - loopT (F.loopHom x) =
    prod (𝕜 := K) 0 (h ⊗ₜ[K] mono K (-1)) (F.loopHom x) := by
  refine eq_of_gen (f := (T (𝕜 := K) - loopT) ∘ₗ F.loopHom.toLinearMap)
    (g := prod (𝕜 := K) 0 (h ⊗ₜ[K] mono K (-1)) ∘ₗ F.loopHom.toLinearMap) ?_ (fun a m w hw => ?_) x
  · change T (𝕜 := K) (F.loopHom (vac (𝕜 := K))) - loopT (F.loopHom (vac (𝕜 := K))) =
      prod (𝕜 := K) 0 (h ⊗ₜ[K] mono K (-1)) (F.loopHom (vac (𝕜 := K)))
    rw [VertexAlgHom.map_vac, T_vac, prod_vac_nonneg _ _ le_rfl, zero_sub, neg_eq_zero]
    change T (𝕜 := K) (vac (𝕜 := K)) ⊗ₜ[K] _ = 0
    rw [T_vac, TensorProduct.zero_tmul]
  · have hw' : T (𝕜 := K) (F.loopHom w) - loopT (F.loopHom w) =
      prod (𝕜 := K) 0 (h ⊗ₜ[K] mono K (-1)) (F.loopHom w) := hw
    change T (𝕜 := K) (F.loopHom _) - loopT (F.loopHom _) = prod (𝕜 := K) 0 (h ⊗ₜ[K] mono K (-1)) (F.loopHom _)
    have hp : proj (𝕜 := K) Parity.even (h ⊗ₜ[K] mono K (-1)) = h ⊗ₜ[K] mono K (-1) :=
      tensorProj_tmul_homog hF.par (proj_even _)
    have hg : proj (𝕜 := K) (D.par a) (F.loopHom (Voa.gen D a)) = F.loopHom (Voa.gen D a) := by
      rw [← VertexAlgHom.map_proj, Voa.gen_homog]
    -- the equation for the generators
    have h1 : T (𝕜 := K) (F.loopHom (Voa.gen D a)) - loopT (F.loopHom (Voa.gen D a)) =
        prod (𝕜 := K) 0 (h ⊗ₜ[K] mono K (-1)) (F.loopHom (Voa.gen D a)) := by
      refine loop_ext fun j => ?_
      have h2 : ∀ (i : ℕ) (j : ℤ), prod (𝕜 := K) (0 + i) h (loopCoeff j (F.loopHom (Voa.gen D a))) =
          if F.charge a = j then prod (𝕜 := K) (i : ℤ) h (Voa.gen D a) else 0 := fun i j => by
        rw [loopCoeff_loopHom_gen, map_add, apply_ite (prod (𝕜 := K) _ h), apply_ite (prod (𝕜 := K) _ h), map_smul,
          prod_vac_nonneg _ _ (by omega), smul_zero, map_zero, ite_self, add_zero, zero_add]
      simp only [loopCoeff_ddt, loopCoeff_prod, h2]
      rw [finiteSum_eq_sum_range (N := 2) fun i hi => by rw [hF.ge_two a i (by omega), ite_self, smul_zero],
        Finset.sum_range_succ, Finset.sum_range_one, genChoose_zero_right, genChoose_one_right, one_smul,
        loopCoeff_loopHom_gen, Nat.cast_zero, Nat.cast_one, hF.zero, hF.one, smul_add]
      refine congrArg₂ (· + ·) ?_ ?_
      · by_cases hj : F.charge a = j + 1
        · rw [ite_eq_left hj, ite_eq_left (by omega), hj]
        · rw [ite_eq_right hj, ite_eq_right (by omega), smul_zero]
      · by_cases hq : F.charge a = 0
        · by_cases hj : j + 1 = -1
          · rw [ite_eq_left hj, ite_eq_left (by omega), hj]
          · rw [ite_eq_right hj, ite_eq_right (by omega), smul_zero, smul_zero]
        · rw [F.const_charge a hq, zero_smul, ite_self, ite_self, smul_zero, smul_zero]
    rw [VertexAlgHom.map_prod, T_prod, loopT_prod, prod_zero_deriv _ _ hp hg, Parity.koszulSign_even_left, one_smul,
      ← h1, ← hw', map_sub, map_sub, LinearMap.sub_apply]
    abel

/-- The homomorphism `Θ` commutes with the modes `h₍ₙ₎`, `n ≥ 0`. -/
private theorem GeneratedBy.prod_loopHom (n : ℕ) (x : D.Voa) :
    prod (𝕜 := K) (n : ℤ) (h ⊗ₜ[K] mono K 0) (F.loopHom x) = F.loopHom (prod (𝕜 := K) (n : ℤ) h x) := by
  refine eq_of_gen (f := prod (𝕜 := K) (n : ℤ) (h ⊗ₜ[K] mono K 0) ∘ₗ F.loopHom.toLinearMap)
    (g := F.loopHom.toLinearMap ∘ₗ prod (𝕜 := K) (n : ℤ) h) ?_ (fun a m w hw => ?_) x
  · change prod (𝕜 := K) (n : ℤ) (h ⊗ₜ[K] mono K 0) (F.loopHom (vac (𝕜 := K))) =
      F.loopHom (prod (𝕜 := K) (n : ℤ) h (vac (𝕜 := K)))
    rw [VertexAlgHom.map_vac, prod_vac_nonneg _ _ (by omega), prod_vac_nonneg _ _ (by omega), map_zero]
  · have hw' : prod (𝕜 := K) (n : ℤ) (h ⊗ₜ[K] mono K 0) (F.loopHom w) = F.loopHom (prod (𝕜 := K) (n : ℤ) h w) := hw
    change prod (𝕜 := K) (n : ℤ) (h ⊗ₜ[K] mono K 0) (F.loopHom _) = F.loopHom (prod (𝕜 := K) (n : ℤ) h _)
    -- the statement for the generators
    have h1 : ∀ i : ℕ, prod (𝕜 := K) (i : ℤ) (h ⊗ₜ[K] mono K 0) (F.loopHom (Voa.gen D a)) =
        F.loopHom (prod (𝕜 := K) (i : ℤ) h (Voa.gen D a)) := fun i => by
      refine loop_ext fun j => ?_
      rw [loopCoeff_prod_one, loopCoeff_loopHom_gen, map_add, apply_ite (prod (𝕜 := K) _ h),
        apply_ite (prod (𝕜 := K) _ h), map_smul, prod_vac_nonneg _ _ (by omega), smul_zero, map_zero, ite_self,
        add_zero]
      by_cases h0 : i = 0
      · subst h0
        rw [Nat.cast_zero, hF.zero, map_smul, map_smul, loopCoeff_loopHom_gen]
        simp only [smul_add, smul_ite, smul_zero, smul_smul, F.charge_mul_const, zero_smul, ite_self, add_zero]
      by_cases h1 : i = 1
      · subst h1
        rw [Nat.cast_one, hF.one, map_smul, map_smul, VertexAlgHom.map_vac, show vac (𝕜 := K) =
          vac (𝕜 := K) (V := D.Voa) ⊗ₜ[K] mono K 0 from rfl, loopCoeff_tmul]
        by_cases hq : F.charge a = 0
        · rw [hq, smul_ite, smul_zero]
        · rw [F.const_charge a hq, zero_smul, zero_smul, ite_self]
      · rw [hF.ge_two a i (by omega), map_zero, map_zero, ite_self]
    rw [VertexAlgHom.map_prod, hF.comm_gen, map_add, map_add, map_smul, VertexAlgHom.map_prod, ← hw',
      VertexAlgHom.map_prod, apply_ite F.loopHom, map_smul, map_zero]
    refine comm_of_linear (r := D.par a) (tensorProj_tmul_homog hF.par (proj_even _))
      (by rw [← VertexAlgHom.map_proj, Voa.gen_homog]) ?_ ?_ (fun i hi => ?_) n m _
    · rw [← map_smul, ← hF.zero]; exact h1 0
    · rw [← VertexAlgHom.map_vac F.loopHom, ← map_smul, ← hF.one]; exact h1 1
    · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i by omega)
      rw [h1, hF.ge_two a _ hi, map_zero]

/-- **The recursion for the coefficients of `Θ(x)`**: `j Θ_j(x) = ∑_{i ≥ 0} (-1)ⁱ Θ_{j+i}(h₍ᵢ₎x)`. -/
private theorem GeneratedBy.smul_loopCoeff (x : D.Voa) (j : ℤ) : (j : K) • loopCoeff j (F.loopHom x) =
    finiteSum fun i : ℕ => (-1 : K) ^ i • loopCoeff (j + i) (F.loopHom (prod (𝕜 := K) (i : ℤ) h x)) := by
  have h1 := loopCoeff_ddt (j - 1) (F.loopHom x)
  rw [hF.ddt, loopCoeff_prod, sub_add_cancel] at h1
  rw [← h1]
  refine finiteSum_congr fun i => ?_
  rw [Int.cast_neg, Int.cast_one, genChoose_neg_one, zero_add, ← hF.prod_loopHom, loopCoeff_prod_one, sub_neg_eq_add,
    sub_add_cancel]

/-! ### The leading term -/

variable (F h) in
omit hF in
/-- The vectors `x` with `h₍₀₎x = c x` for which `Θ(x)` is `x tᶜ`, plus terms with smaller powers of `t`. -/
private def leading (c : ℤ) : Submodule K D.Voa where
  carrier := {x | prod (𝕜 := K) 0 h x = (c : K) • x ∧ loopCoeff c (F.loopHom x) = x ∧
    ∀ j, c < j → loopCoeff j (F.loopHom x) = 0}
  add_mem' := fun {x y} hx hy => ⟨by rw [map_add, hx.1, hy.1, smul_add], by rw [map_add, map_add, hx.2.1, hy.2.1],
    fun j hj => by rw [map_add, map_add, hx.2.2 j hj, hy.2.2 j hj, add_zero]⟩
  zero_mem' := ⟨by rw [map_zero, smul_zero], by rw [map_zero, map_zero], fun j _ => by rw [map_zero, map_zero]⟩
  smul_mem' := fun r x hx => ⟨by rw [map_smul, hx.1, smul_comm], by rw [map_smul, map_smul, hx.2.1],
    fun j hj => by rw [map_smul, map_smul, hx.2.2 j hj, smul_zero]⟩

/-- The modes of a generator add its charge to the exponent of the leading term. -/
private theorem GeneratedBy.prod_mem_leading {c : ℤ} {x : D.Voa} (hx : x ∈ F.leading h c) (a : G) (m : ℤ) :
    prod (𝕜 := K) m (Voa.gen D a) x ∈ F.leading h (c + F.charge a) := by
  obtain ⟨h1, h2, h3⟩ := hx
  -- the term `κ_a t⁻¹` does not contribute to the coefficients with `j ≥ c + q_a`
  have h4 : ∀ j, c + F.charge a ≤ j → loopCoeff j (F.loopHom (prod (𝕜 := K) m (Voa.gen D a) x)) =
      finiteSum fun i => genChoose (F.charge a : K) i •
        prod (𝕜 := K) (m + i) (Voa.gen D a) (loopCoeff (j - F.charge a + i) (F.loopHom x)) := fun j hj => by
    rw [VertexAlgHom.map_prod, loopHom_gen, map_add, LinearMap.add_apply, map_add, loopCoeff_prod, add_eq_left,
      map_smul, LinearMap.smul_apply, map_smul]
    by_cases hq : F.charge a = 0
    · rw [loopCoeff_prod, finiteSum_eq_zero fun i => by rw [h3 _ (by omega), map_zero, smul_zero], smul_zero]
    · rw [F.const_charge a hq, zero_smul]
  refine ⟨?_, ?_, fun j hj => ?_⟩
  · rw [prod_zero_deriv x m hF.par (Voa.gen_homog D a), hF.zero, h1, Parity.koszulSign_even_left, one_smul, map_smul,
      map_smul, LinearMap.smul_apply, ← add_smul, ← Int.cast_add, add_comm c]
  · rw [h4 _ le_rfl, finiteSum_eq_single 0 fun i hi => by rw [h3 _ (by omega), map_zero, smul_zero],
      genChoose_zero_right, one_smul, Nat.cast_zero, add_zero, add_zero, add_sub_cancel_right, h2]
  · rw [h4 j hj.le]
    exact finiteSum_eq_zero fun i => by rw [h3 _ (by omega), map_zero, smul_zero]

/-- Every vector is a sum of vectors with a leading term, because it is a combination of products of generators. -/
private theorem GeneratedBy.mem_iSup_leading (x : D.Voa) : x ∈ ⨆ c, F.leading h c := by
  have h0 : vac (𝕜 := K) ∈ F.leading h 0 := by
    refine ⟨?_, ?_, fun j hj => ?_⟩
    · rw [prod_vac_nonneg _ _ le_rfl, Int.cast_zero, zero_smul]
    · rw [VertexAlgHom.map_vac]; exact (loopCoeff_tmul 0 0 _).trans (ite_eq_left rfl)
    · rw [VertexAlgHom.map_vac]; exact (loopCoeff_tmul j 0 _).trans (ite_eq_right hj.ne)
  refine Voa.mem_of_homog (Submodule.mem_iSup_of_mem 0 h0) (fun a m _ w _ hw => ?_) x
  refine Submodule.iSup_induction _ (motive := fun w => prod (𝕜 := K) m (Voa.gen D a) w ∈ ⨆ c, F.leading h c) hw
    (fun c w hw => Submodule.mem_iSup_of_mem _ (hF.prod_mem_leading hw a m)) ?_ fun v w hv hw => ?_
  · rw [map_zero]; exact zero_mem _
  · rw [map_add]; exact add_mem hv hw

/-- **The leading term of `Θ(x)` for `h₍₀₎x = 0`** is `x`: the coefficient of `t⁰` is `x`, and there are no positive
powers of `t`. The reason is that the eigenspaces of `h₍₀₎` for different numbers `c` are linearly independent. -/
private theorem GeneratedBy.mem_leading_zero {x : D.Voa} (hx : prod (𝕜 := K) 0 h x = 0) : x ∈ F.leading h 0 := by
  let f : Module.End K D.Voa := (VertexSuperModule.adjoint K D.Voa).act 0 h
  let E : ℤ → Submodule K D.Voa := fun c => f.eigenspace (c : K)
  have hE : iSupIndep E := have := algebraRat.charZero K; f.eigenspaces_iSupIndep.comp Int.cast_injective
  have hle : ∀ c, F.leading h c ≤ E c := fun c x hx => Module.End.mem_eigenspace_iff.mpr hx.1
  have h1 := hF.mem_iSup_leading x
  rw [iSup_split_single _ (0 : ℤ)] at h1
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp h1
  have h2 : z ∈ E 0 := by
    refine Module.End.mem_eigenspace_iff.mpr ?_
    rw [map_add, hy.1, Int.cast_zero, zero_smul, zero_add] at hx
    exact hx.trans (by rw [Int.cast_zero, zero_smul])
  have h3 := Submodule.disjoint_def.mp (hE 0) z h2 (iSup₂_mono (fun c _ => hle c) hz)
  rwa [h3, add_zero]

/-! ### The modes in the flow of a module -/

/-- **The recursion for the operators `Δ_k`**: `k Δ_k x = ∑_{i=1}^{k} (-1)^{i+1} Δ_{k-i}(h₍ᵢ₎x)`. The sum is written as
a sum over `i = 0, …, k` in which the term `i = 0` is zero. -/
theorem GeneratedBy.smul_superShiftCoeff (k : ℕ) (x : D.Voa) : (k : K) • superShiftCoeff (R := K) h k x =
    ∑ i ∈ range (k + 1), if i = 0 then 0 else
      (-1 : K) ^ (i + 1) • superShiftCoeff (R := K) h (k - i) (prod (𝕜 := K) (i : ℤ) h x) := by
  set E : PowerSeries (Module.End K D.Voa) := PowerSeries.X * PowerSeries.mk fun n : ℕ =>
      ((-1 : K) ^ n * ratInv K (n + 1)) • prod (𝕜 := K) ((n : ℤ) + 1) h with hE
  have h0 : PowerSeries.coeff 0 E = 0 := PowerSeries.coeff_zero_X_mul _
  have h1 : ∀ n, PowerSeries.coeff (n + 1) E = ((-1 : K) ^ n * ratInv K (n + 1)) • prod (𝕜 := K) ((n : ℤ) + 1) h :=
    fun n => by rw [hE, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
  have h2 := LinearMap.congr_fun (ModuleShift.smul_expCoeff (R := K) h0 (fun i j => ?_) k) x
  · rw [LinearMap.smul_apply, LinearMap.sum_apply, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h2
    refine h2.trans (Finset.sum_congr rfl fun i _ => ?_)
    change superShiftCoeff (R := K) h (k - i) (((i : K) • PowerSeries.coeff i E) x) = _
    rcases i with _ | i
    · rw [ite_eq_left rfl, Nat.cast_zero, zero_smul, LinearMap.zero_apply, map_zero]
    · have h3 : ((i + 1 : ℕ) : K) * ((-1 : K) ^ i * ratInv K (i + 1)) = (-1 : K) ^ (i + 1 + 1) := by
        linear_combination (-1 : K) ^ i * mul_ratInv K (Nat.succ_pos i)
      rw [ite_eq_right (Nat.succ_ne_zero i), h1, smul_smul, h3, LinearMap.smul_apply, map_smul]
      rfl
  · -- the coefficients of the exponent commute
    rcases i with _ | i
    · rw [h0, zero_mul, mul_zero]
    rcases j with _ | j
    · rw [h0, zero_mul, mul_zero]
    have h3 : prod (𝕜 := K) ((i : ℤ) + 1) h * prod (𝕜 := K) ((j : ℤ) + 1) h =
        prod (𝕜 := K) ((j : ℤ) + 1) h * prod (𝕜 := K) ((i : ℤ) + 1) h :=
      LinearMap.ext fun x => hF.comm (i + 1) (j + 1) x
    rw [h1, h1, smul_mul_smul_comm, smul_mul_smul_comm, h3, mul_comm]

/-- The coefficient of `t⁻ᵏ` in `Θ(x)` is `Δ_k x`, if `h₍₀₎x = 0`. -/
private theorem GeneratedBy.loopCoeff_neg (k : ℕ) {x : D.Voa} (hx : prod (𝕜 := K) 0 h x = 0) :
    loopCoeff (-(k : ℤ)) (F.loopHom x) = superShiftCoeff (R := K) h k x := by
  have : CharZero K := algebraRat.charZero K
  induction k using Nat.strong_induction_on generalizing x with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [Nat.cast_zero, neg_zero, (hF.mem_leading_zero hx).2.1, superShiftCoeff_zero]
      rfl
    have h0 : ∀ i : ℕ, prod (𝕜 := K) 0 h (prod (𝕜 := K) (i : ℤ) h x) = 0 := fun i => by
      have h1 := hF.comm 0 i x
      rw [Nat.cast_zero, hx, map_zero] at h1
      exact h1
    refine smul_right_injective _ (Nat.cast_ne_zero.mpr hk.ne' : (k : K) ≠ 0) ?_
    have h1 := hF.smul_loopCoeff x (-k)
    rw [finiteSum_eq_sum_range (N := k + 1) fun i hi => by
      rw [(hF.mem_leading_zero (h0 i)).2.2 _ (by omega), smul_zero]] at h1
    change (k : K) • loopCoeff (-(k : ℤ)) (F.loopHom x) = (k : K) • superShiftCoeff (R := K) h k x
    rw [hF.smul_superShiftCoeff, ← neg_inj, ← neg_smul, ← Finset.sum_neg_distrib, ← Int.cast_natCast (R := K) k,
      ← Int.cast_neg, h1]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h2 := Finset.mem_range.mp hi
    rcases i with _ | i
    · rw [Nat.cast_zero, hx, map_zero, map_zero, smul_zero, ite_eq_left rfl, neg_zero]
    · rw [ite_eq_right (Nat.succ_ne_zero i), ← ih (k - (i + 1)) (by omega) (h0 _), pow_succ _ (i + 1), mul_neg_one,
        neg_smul, neg_neg, Nat.cast_sub (by omega), neg_sub', sub_neg_eq_add]

variable {M : Type*} [AddCommGroup M] [Module K M] (S : VertexSuperModule K D.Voa M)

/-- **The flow by a current.** Let the flow `F` be generated by the current `h`, and let `x ∈ Voa D` with `h₍₀₎x = 0`.
Then `x` acts on the module with the flow by `x₍ₙ₎' = ∑_{k ≥ 0} (Δ_k x)₍ₙ₋ₖ₎`, where the operators `Δ_k` are the
coefficients of `exp(∑_{n ≥ 1} ((-1)^{n+1}/n) h₍ₙ₎ z⁻ⁿ)` (`superShiftCoeff`). Only finitely many terms are different
from zero. -/
theorem GeneratedBy.module_act {x : D.Voa} (hx : prod (𝕜 := K) 0 h x = 0) (n : ℤ) (v : M) :
    (F.module S).act n x v = finiteSum fun k : ℕ => S.act (n - k) (superShiftCoeff (R := K) h k x) v := by
  obtain ⟨A, hA⟩ := exists_loopCoeff_eq_zero (F.loopHom x)
  have h1 : F.loopHom x = ∑ k ∈ range A, superShiftCoeff (R := K) h k x ⊗ₜ[K] mono K (-(k : ℤ)) := by
    refine loop_ext fun j => ?_
    simp only [map_sum, loopCoeff_tmul]
    rcases lt_or_ge 0 j with hj | hj
    · rw [(hF.mem_leading_zero hx).2.2 j hj, Finset.sum_eq_zero fun k _ => ite_eq_right (by omega)]
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = -k := ⟨j.natAbs, by omega⟩
      by_cases hk : k < A
      · rw [Finset.sum_eq_single k (fun i _ hi => ite_eq_right (by omega)) fun h => absurd (Finset.mem_range.mpr hk) h,
          ite_eq_left rfl, hF.loopCoeff_neg k hx]
      · rw [hA _ (by omega), Finset.sum_eq_zero fun i hi => ite_eq_right (by have := Finset.mem_range.mp hi; omega)]
  change S.loop.act n (F.loopHom x) v = _
  rw [finiteSum_eq_sum_range (N := A) fun k hk => by
    rw [← hF.loopCoeff_neg k hx, hA _ (by omega), map_zero, LinearMap.zero_apply], h1, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [VertexSuperModule.loop_act_tmul, sub_eq_add_neg]

/-- **The elements that commute with the current are not changed by the flow**: if `h₍ᵢ₎x = 0` for all `i ≥ 0`, then `x`
acts on the module with the flow by the same operators `x₍ₙ₎` as on the module without the flow. -/
theorem GeneratedBy.module_act_of_commute {x : D.Voa} (hx : ∀ i : ℕ, prod (𝕜 := K) (i : ℤ) h x = 0) (n : ℤ) (v : M) :
    (F.module S).act n x v = S.act n x v := by
  have : CharZero K := algebraRat.charZero K
  rw [hF.module_act S (hx 0), finiteSum_eq_single 0 fun k hk => ?_, superShiftCoeff_zero, Nat.cast_zero, sub_zero]
  · rfl
  · have h1 : superShiftCoeff (R := K) h k x = 0 := by
      refine (smul_eq_zero.mp ((hF.smul_superShiftCoeff k x).trans (Finset.sum_eq_zero fun i _ => ?_))).resolve_left
        (Nat.cast_ne_zero.mpr hk)
      rw [hx, map_zero, smul_zero, ite_self]
    rw [h1, map_zero, LinearMap.zero_apply]

/-! ### Even vertex algebras -/

variable {C : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C] {u : C} {κ : K} (hu : IsCurrent (R := K) u κ)
  (h0 : ∀ c : C, prod (𝕜 := K) 0 u c = 0) (f : VertexAlgHom K C D.Voa)
  (hf : ∀ (i : ℕ) (c : C), prod (𝕜 := K) (i : ℤ) h (f c) = f (prod (𝕜 := K) (i : ℤ) u c))

include hu h0 hf in
/-- Let `f` be a homomorphism from an even vertex algebra `C` to `Voa D`, and let the modes `h₍ᵢ₎`, `i ≥ 0`, act on the
image of `C` like the modes `u₍ᵢ₎` of a current `u ∈ C` whose zero mode vanishes on `C`. Then `Δ_k f(c) = f(Δ_k c)`,
where the operators `Δ_k` are formed with `h` on the left side and with `u` on the right side. -/
theorem GeneratedBy.superShiftCoeff_hom (k : ℕ) (c : C) :
    superShiftCoeff (R := K) h k (f c) = f (shiftCoeff (R := K) u k c) := by
  have : CharZero K := algebraRat.charZero K
  induction k using Nat.strong_induction_on generalizing c with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [superShiftCoeff_zero, ModuleShift.shiftCoeff_zero]; rfl
    refine smul_right_injective _ (Nat.cast_ne_zero.mpr hk.ne' : (k : K) ≠ 0) ?_
    change (k : K) • superShiftCoeff (R := K) h k (f c) = (k : K) • f _
    rw [hF.smul_superShiftCoeff, ← map_smul, ModuleShift.smul_shiftCoeff hu h0,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases i with _ | i
    · rw [ite_eq_left rfl, Nat.cast_zero, h0, map_zero, smul_zero, map_zero]
    · rw [ite_eq_right (Nat.succ_ne_zero i), hf, ih _ (by omega), map_smul]

include hf in
/-- **The flow by a current and the shift of a module over an even vertex algebra.** Let `f` be a homomorphism from an
even vertex algebra `C` to `Voa D`, and let `u ∈ C` be a current whose zero mode vanishes on `C` and whose positive
modes are locally nilpotent on `C`. Suppose that `h₍ᵢ₎f(c) = f(u₍ᵢ₎c)` for all `c ∈ C` and `i ≥ 0`, where `h` is the
current that generates the flow. Then `C` acts on the module with the flow by the action on the module without the flow,
shifted by the current `u` (`VertexModule.shift`). -/
theorem GeneratedBy.module_act_hom (hnil : ∀ c : C, ∃ N, IsKilledByModes K u N c) (n : ℤ) (c : C) (v : M) :
    (F.module S).act n (f c) v =
      (letI := (S.comap f).toVertexModule; VertexModule.shift hu h0 hnil : VertexModule K C M).act n c v := by
  have h1 : prod (𝕜 := K) 0 h (f c) = 0 := by
    have h2 := hf 0 c
    rwa [Nat.cast_zero, h0, map_zero] at h2
  refine (hF.module_act S h1 n v).trans (finiteSum_congr fun k => ?_)
  rw [hF.superShiftCoeff_hom hu h0 f hf]
  rfl

end LinearOPE.SpectralFlow

end VertexAlgebraTools
