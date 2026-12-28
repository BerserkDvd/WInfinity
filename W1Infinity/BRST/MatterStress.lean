module

public import W1Infinity.BRST.Cohomology.ConformalVectors
public import W1Infinity.BRST.GradedCurrents
public import W1Infinity.BRST.StressFormulas

import W1Infinity.VertexAlgebra.Stress
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The conformal vectors of the matter algebras

The BRST reductions in `W1Infinity.BRST.CosetCohomology` have the matter algebras `V^Ψ(𝔤𝔩(N|L)) ⊗ Sb` for `N = M` and
`V^Ψ(𝔤𝔩(M+1|L))` for `N = M + 1`. This file contains their conformal vectors for `Ψ ≠ 0`. In this library a conformal
vector is a `VirasoroElement`: an even vector `ω`, such that `ω₍₀₎` is the translation operator, `ω₍₁₎ω = 2ω`,
`ω₍₂₎ω = 0`, `ω₍₃₎ω = c/2`, and `ω₍ₙ₎ω = 0` for `n ≥ 4`. The number `c` is the central charge. Let `d = N - L` be the
superdimension.

* `glStress p Ψ` is the Sugawara vector `1/(2Ψ) ∑ (-1)^{|b|} E_ab E_ba` of `V^Ψ(𝔤𝔩(N|L))`. It is a conformal vector of
  the central charge `d² - d(d² - 1)/Ψ` (`glVirasoro`).
* `matterStress p Ψ` is the vector `1/(2Ψ) ∑ (-1)^{|b|} A_ab A_ba + ½ ∑ (∂y_a x_a - y_a ∂x_a)` of
  `V^Ψ(𝔤𝔩(N|L)) ⊗ Sb`. It is a conformal vector of the central charge `d² - d(d² - 1)/Ψ - d` (`matterVirasoro`).
* `glStress_one`, `matterStress_one`: the operator `ω₍₁₎` multiplies the vectors of the conformal weight `h` with `h`.
  The currents have the weight one, and the pairs `y_a`, `x_a` have the weight `1/2`.

The Sugawara vector `Currents.Ω` of a family of currents is defined with the inverse of an invariant form. For currents
of `𝔤𝔩(N|L)` of the level `k ≠ 0` this is the form `2k str(xy)`. Its inverse is `levelInverse p hk`, and the Sugawara
vector is `1/(2k) ∑ (-1)^{|b|} X_ab X_ba` (`Ω_levelInverse`).

*Proof.* The zero mode of an even vector is a derivation of all products. So it is the translation operator, if this is
true on the generators (`zeroMode_eq_T`). In the same way the operator `ω₍₁₎` is determined by its values on the
generators (`two_oneMode_eq_energy`). For `V^Ψ(𝔤𝔩(N|L))` the other properties hold for every Sugawara vector
(`Currents.virasoro`). For `V^Ψ(𝔤𝔩(N|L)) ⊗ Sb` the products `ω₍ₙ₎ω` with `n = 1, 2, 3` are calculated in
`W1Infinity.BRST.StressFormulas`. The products with `n ≥ 4` vanish, because `ω` has the weight two (`matterStress_wt`)
and there are no vectors of negative weight.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open Cohomology.GlSuper (gl glForm glInverse)

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I]

/-! ### The Sugawara vector of currents of `𝔤𝔩(N|L)` -/

section Sugawara

variable (p : I → Parity) {k : K} (hk : k ≠ 0)

/-- **The inverse of the form `2k str(xy)`** for `k ≠ 0`. It belongs to currents of the level `k`: with this inverse
`Currents.Ω` is their Sugawara vector `1/(2k) ∑ (-1)^{|b|} X_ab X_ba` (`Ω_levelInverse`). -/
abbrev levelInverse : Cohomology.Inverse (glForm K p (2 * k) 0) :=
  glInverse K p (c' := (2 * k)⁻¹) (by
    have : CharZero K := algebraRat.charZero K
    exact inv_mul_cancel₀ (mul_ne_zero two_ne_zero hk))

private theorem sum_levelInverse {M : Type*} [AddCommGroup M] [Module K M] (F : I × I → I × I → M) :
    ∑ x, ∑ y, (levelInverse p hk).Y x y • F x y = (2 * k)⁻¹ • ∑ a, ∑ b, sg K p b b • F (a, b) (b, a) := by
  rw [Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single (b, a), smul_smul]
  · simp only [glInverse, strForm, sg, and_self, ite_true, ← sgn_eq]
  · intro c _ hc
    rw [show (levelInverse p hk).Y (a, b) c = 0 by
      simp only [glInverse, strForm]
      rw [ite_eq_right fun h => hc (Prod.ext h.2 h.1), mul_zero], zero_smul]
  · exact fun h => absurd (Finset.mem_univ _) h

variable {p}

/-- **The Sugawara vector of currents `X_ab` of `𝔤𝔩(N|L)`** of the level `k` is `1/(2k) ∑ (-1)^{|b|} X_ab X_ba`. -/
theorem Ω_levelInverse {W : Type*} [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W]
    {κ : Cohomology.Form (gl K p)} (X : Cohomology.Currents κ W) :
    X.Ω (levelInverse p hk) = (2 * k)⁻¹ • casimirVector K p X.X := sum_levelInverse p hk _

end Sugawara

/-! ### The operators `ω₍₀₎` and `ω₍₁₎` -/

section Modes

variable {G W : Type*} [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W] {D : LinearOPE K G}
  {f : VertexAlgHom K D.Voa W} {ω : W} (hω : proj (𝕜 := K) Parity.even ω = ω)
  (h0 : ∀ a, prod (𝕜 := K) 0 ω (f (Voa.gen D a)) = T (𝕜 := K) (f (Voa.gen D a)))

include hω h0

/-- Let `W` be the image of the vertex superalgebra of a list of linear operator products under a homomorphism `f`. If
the zero mode of an even vector `ω` acts on the images of the generators as the translation operator, then it is the
translation operator. -/
theorem zeroMode_eq_T (hf : Function.Surjective f) (w : W) : prod (𝕜 := K) 0 ω w = T (𝕜 := K) w := by
  obtain ⟨v, rfl⟩ := hf w
  refine Voa.linearMap_ext (f := prod (𝕜 := K) 0 ω ∘ₗ f.toLinearMap) (g := T (𝕜 := K) ∘ₗ f.toLinearMap) ?_
    (fun a m v _ hv => ?_) v
  · change prod (𝕜 := K) 0 ω (f (vac (𝕜 := K))) = T (𝕜 := K) (f (vac (𝕜 := K)))
    rw [f.map_vac, prod_vac_nonneg _ _ le_rfl, T_vac]
  · change prod (𝕜 := K) 0 ω (f v) = T (𝕜 := K) (f v) at hv
    change prod (𝕜 := K) 0 ω (f (Voa.op D a m v)) = T (𝕜 := K) (f (Voa.op D a m v))
    rw [← Voa.prod_gen, f.map_prod, Cohomology.even_deriv hω, h0, hv, T_prod]

/-- Let the generators have conformal weights in units of `1/2`. If the zero mode of an even vector `ω` acts on the
images of the generators as the translation operator, and if `ω₍₁₎` multiplies them with their conformal weights, then
`ω₍₁₎` is the operator of the conformal weight. (The operator `energy` gives the weight in units of `1/2`.) -/
theorem two_oneMode_eq_energy (w : Weight D) (hs : w.scale = 2)
    (h1 : ∀ a, (2 : K) • prod (𝕜 := K) 1 ω (f (Voa.gen D a)) = (w.wt a : K) • f (Voa.gen D a)) (v : D.Voa) :
    (2 : K) • prod (𝕜 := K) 1 ω (f v) = f (w.energy v) := by
  refine Voa.linearMap_ext (f := (2 : K) • prod (𝕜 := K) 1 ω ∘ₗ f.toLinearMap) (g := f.toLinearMap ∘ₗ w.energy) ?_
    (fun a m v _ hv => ?_) v
  · change (2 : K) • prod (𝕜 := K) 1 ω (f (vac (𝕜 := K))) = f (w.energy (Voa.vac D))
    rw [f.map_vac, prod_vac_nonneg _ _ zero_le_one, smul_zero, w.energy_vac, map_zero]
  · change (2 : K) • prod (𝕜 := K) 1 ω (f v) = f (w.energy v) at hv
    change (2 : K) • prod (𝕜 := K) 1 ω (f (Voa.op D a m v)) = f (w.energy (Voa.op D a m v))
    -- the commutator `[ω₍₁₎, φ₍ₘ₎] = (∂φ)₍ₘ₊₁₎ + (ω₍₁₎φ)₍ₘ₎` for the image `φ` of a generator
    have hφ : proj (𝕜 := K) (D.par a) (f (Voa.gen D a)) = f (Voa.gen D a) := by rw [← f.map_proj, Voa.gen_homog]
    have h := borcherds_comm (𝕜 := K) (f v) 1 m hω hφ
    rw [finiteSum_eq_sum_range (N := 2) fun j hj => by
      rw [show ((1 : ℤ) : K) = (((1 : ℕ) : ℤ) : K) by norm_num, genChoose_nat, Nat.choose_eq_zero_of_lt (by omega),
        Nat.cast_zero, zero_smul], Parity.koszulSign_even_left, one_smul, sub_eq_iff_eq_add] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
      genChoose_zero_right, genChoose_one_right, one_smul, sub_zero, h0, prod_T_left, Int.cast_one,
      add_sub_cancel_left] at h
    have h2 : (2 : K) • prod (𝕜 := K) m (prod (𝕜 := K) 1 ω (f (Voa.gen D a))) (f v) =
        (w.wt a : K) • prod (𝕜 := K) m (f (Voa.gen D a)) (f v) := by
      rw [← LinearMap.smul_apply, ← map_smul, h1, map_smul, LinearMap.smul_apply]
    rw [w.energy_op, ← Voa.prod_gen, ← Voa.prod_gen, f.map_prod, h, map_add, map_smul, f.map_prod, f.map_prod, ← hv,
      Weight.deg, hs, smul_add, smul_add, h2, map_smul]
    push_cast
    module

end Modes

/-! ### The conformal vector of `V^Ψ(𝔤𝔩(N|L))` -/

/-- **The conformal vector of `V^Ψ(𝔤𝔩(N|L))`** is the Sugawara vector `1/(2Ψ) ∑ (-1)^{|b|} E_ab E_ba`. -/
def glStress (p : I → Parity) (Ψ : K) : VGl p Ψ := (2 * Ψ)⁻¹ • casimirVector K p (curr p (Ψ - sdim K p) 1)

variable (p : I → Parity) {Ψ : K} (h0 : Ψ ≠ 0)
include h0

/-- For `Ψ ≠ 0` the vector `glStress p Ψ` is the Sugawara vector of the currents in the sense of `Currents.Ω`. -/
theorem glStress_eq : glStress p Ψ = (vglCurrents p Ψ).Ω (levelInverse p h0) :=
  (Ω_levelInverse h0 (vglCurrents p Ψ)).symm

private theorem glStress_gen (x : I × I) (n : ℕ) :
    prod (𝕜 := K) (n : ℤ) (glStress p Ψ) (Voa.gen (glOPE p (Ψ - sdim K p) 1) x) =
      if n = 0 then T (𝕜 := K) (Voa.gen (glOPE p (Ψ - sdim K p) 1) x)
        else if n = 1 then Voa.gen (glOPE p (Ψ - sdim K p) 1) x else 0 := by
  rw [glStress_eq p h0]
  exact (vglCurrents p Ψ).Ω_X (levelInverse p h0) (Cohomology.GlSuper.isShift_glForm _ _ Ψ) x n

/-- The central charge `2 ∑ Y_ac κ_ac` of the Sugawara vector. -/
private theorem charge_eq : 2 * ∑ x, ∑ y, (levelInverse p h0).Y x y *
    (glForm K p (Ψ - sdim K p) 1).B x y = sdim K p ^ 2 - sdim K p * (sdim K p ^ 2 - 1) / Ψ := by
  have : CharZero K := algebraRat.charZero K
  have h1 : ∀ a b, sg K p b b • (glForm K p (Ψ - sdim K p) 1).B (a, b) (b, a) =
      (Ψ - sdim K p) * (sgn K (p a) * sgn K (p b)) + if a = b then sgn K (p a) else 0 := fun a b => by
    simp only [Cohomology.GlSuper.glForm, strForm, strace, sg, and_self, ite_true, ← sgn_eq, smul_eq_mul]
    by_cases hab : a = b
    · subst hab
      simp only [ite_true]
      linear_combination (sgn K (p a)) * sgn_mul_self (R := K) (p a)
    · simp only [hab, Ne.symm hab, ite_false]
      ring
  refine (congrArg (2 * ·) (sum_levelInverse p h0 (glForm K p (Ψ - sdim K p) 1).B)).trans ?_
  simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← Finset.sum_mul, ← sdim, smul_eq_mul]
  field_simp
  ring

/-- **The Sugawara vector is a conformal vector of `V^Ψ(𝔤𝔩(N|L))`** for `Ψ ≠ 0`. Its central charge is
`d² - d(d² - 1)/Ψ` with `d = N - L`. -/
def glVirasoro : VirasoroElement K (VGl p Ψ) :=
  let v := (vglCurrents p Ψ).virasoro (levelInverse p h0) (Cohomology.GlSuper.isShift_glForm _ _ Ψ) (by
    rw [← glStress_eq p h0]
    refine zeroMode_eq_T (f := VertexAlgHom.id _) ?_ (fun x => glStress_gen p h0 x 0) Function.surjective_id
    rw [glStress_eq p h0]; exact (vglCurrents p Ψ).Ω_even _)
  { omega := glStress p Ψ
    centralCharge := sdim K p ^ 2 - sdim K p * (sdim K p ^ 2 - 1) / Ψ
    omega_even := by rw [glStress_eq p h0]; exact v.omega_even
    L_neg_one_eq_T := by rw [glStress_eq p h0]; exact v.L_neg_one_eq_T
    omega_zero := by rw [glStress_eq p h0]; exact v.omega_zero
    omega_one := by rw [glStress_eq p h0]; exact v.omega_one
    omega_two := by rw [glStress_eq p h0]; exact v.omega_two
    omega_three := by rw [glStress_eq p h0, ← charge_eq p h0]; exact v.omega_three
    omega_ge_four := by rw [glStress_eq p h0]; exact v.omega_ge_four }

/-- **The operator `ω₍₁₎` is the operator of the conformal weight on `V^Ψ(𝔤𝔩(N|L))`**: `ω₍₁₎v = (n/2) v` for the vectors
`v` of the weight `n/2`. -/
theorem glStress_one {n : ℕ} {v : VGl p Ψ} (hv : v ∈ (glWeight p (Ψ - sdim K p) 1).wtSpace n) :
    (2 : K) • prod (𝕜 := K) 1 (glStress p Ψ) v = (n : K) • v :=
  (two_oneMode_eq_energy (f := VertexAlgHom.id _) (glVirasoro p h0).omega_even (fun x => glStress_gen p h0 x 0)
    (glWeight p (Ψ - sdim K p) 1) rfl (fun x => congrArg ((2 : K) • ·) (glStress_gen p h0 x 1)) v).trans
      ((glWeight p (Ψ - sdim K p) 1).mem_wtSpace.mp hv)

/-! ### The conformal vector of `V^Ψ(𝔤𝔩(N|L)) ⊗ Sb` -/

section Matter

local infixr:75 " ⊙ " => prod (𝕜 := K) (V := Matter _ _) (-1)
local notation "∂" => T (𝕜 := K) (V := Matter _ _)

/-- **The conformal vector of the matter algebra for `N = M`**: the sum of the Sugawara vector
`1/(2Ψ) ∑ (-1)^{|b|} A_ab A_ba` of the currents in `V^Ψ(𝔤𝔩(N|L))` and of the vector `½ ∑ (∂y_a x_a - y_a ∂x_a)` for the
pairs of symplectic bosons and fermions. -/
def matterStress (p : I → Parity) (Ψ : K) : Matter p Ψ :=
  let y := fun a => matterPair p Ψ (.inr a)
  let x := fun a => matterPair p Ψ (.inl a)
  (2 * Ψ)⁻¹ • casimirVector K p (matterCurr p Ψ) + oneHalf K • ∑ a, (∂ (y a) ⊙ x a - y a ⊙ ∂ (x a))

end Matter

/-- For `Ψ ≠ 0` the vector `matterStress p Ψ` is `1/(2Ψ)` times the vector `matterStress'`, for which the products are
known. -/
theorem matterStress_eq :
    matterStress p Ψ = (2 * Ψ)⁻¹ • matterStress' K p Ψ (matterCurr p Ψ) (matterPair p Ψ) := by
  have h1 : oneHalf K = (2 * Ψ)⁻¹ * Ψ := by
    have : CharZero K := algebraRat.charZero K
    field_simp
    exact (mul_comm _ _).trans Cohomology.two_mul_oneHalf
  rw [matterStress, matterStress', smul_add, smul_smul, h1]

omit h0 in
private theorem matterStress_even (Ψ : K) : proj (𝕜 := K) Parity.even (matterStress p Ψ) = matterStress p Ψ := by
  have h := matter_hasOPE p Ψ
  -- the product of two vectors of the same parity is even
  have key : ∀ {q : Parity} {u v : Matter p Ψ}, proj (𝕜 := K) q u = u → proj (𝕜 := K) q v = v →
      prod (𝕜 := K) (-1) u v ∈ LinearMap.eqLocus (proj (𝕜 := K) Parity.even) LinearMap.id := fun hu hv => by
    have := isHomog_prod (𝕜 := K) (-1) hu hv
    rwa [Parity.add_self] at this
  have hA : ∀ a b, proj (𝕜 := K) (p a + p b) (matterCurr p Ψ (b, a)) = matterCurr p Ψ (b, a) := fun a b =>
    (congrArg (proj (𝕜 := K) · _) (Parity.add_comm _ _)).trans (h.homog (.inl (b, a)))
  exact add_mem
    (Submodule.smul_mem _ _ (sum_mem fun a _ => sum_mem fun b _ => Submodule.smul_mem _ _
      (key (h.homog (.inl (a, b))) (hA a b))))
    (Submodule.smul_mem _ _ (sum_mem fun a _ => sub_mem
      (key (isHomog_T (h.homog (.inr (.inr a)))) (h.homog (.inr (.inl a))))
      (key (h.homog (.inr (.inr a))) (isHomog_T (h.homog (.inr (.inl a)))))))

omit h0 in
/-- **The conformal vector of the matter algebra has the weight two.** (The space `matterWt p Ψ n` contains the vectors
of the weight `n/2`.) -/
theorem matterStress_wt (Ψ : K) : matterStress p Ψ ∈ matterWt p Ψ 4 := by
  have hg := gen_mem_matterWt p Ψ
  have hT : ∀ a, T (𝕜 := K) (matterPair p Ψ a) ∈ matterWt p Ψ 3 := fun a => by
    rw [← prod_neg_two_vac]
    exact prod_mem_matterWt (hg (.inr a)) (vac_mem_matterWt p Ψ) rfl
  exact add_mem
    (Submodule.smul_mem _ _ (sum_mem fun a _ => sum_mem fun b _ => Submodule.smul_mem _ _
      (prod_mem_matterWt (hg (.inl (a, b))) (hg (.inl (b, a))) rfl)))
    (Submodule.smul_mem _ _ (sum_mem fun a _ => sub_mem
      (prod_mem_matterWt (hT (.inr a)) (hg (.inr (.inl a))) rfl)
      (prod_mem_matterWt (hg (.inr (.inr a))) (hT (.inl a)) rfl)))

/-- The products of the conformal vector with the generators of the matter algebra. -/
private theorem matterStress_gen (x : (I × I) ⊕ (I ⊕ I)) :
    let φ := toTensor (glOPE p (Ψ - sdim K p) 1) (pairOPE K p) (Voa.gen _ x)
    prod (𝕜 := K) 0 (matterStress p Ψ) φ = T (𝕜 := K) φ ∧
      (2 : K) • prod (𝕜 := K) 1 (matterStress p Ψ) φ = ((matterWeight p Ψ).wt x : K) • φ := by
  have : CharZero K := algebraRat.charZero K
  have h := StressFormulas.matterStress'_gen (matter_hasOPE p Ψ) x
  dsimp only
  rw [show toTensor _ _ (Voa.gen _ x) = Sum.elim (matterCurr p Ψ) (matterPair p Ψ) x by
      rcases x with x | x; exacts [toTensor_inl _ _ x, toTensor_inr _ _ x],
    matterStress_eq p h0, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, h.1, h.2, smul_smul,
    smul_smul, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero h0), one_smul]
  refine ⟨rfl, congrArg (· • _) ?_⟩
  field_simp

open StressFormulas in
/-- **The matter algebra for `N = M` has the conformal vector `matterStress p Ψ`**, for `Ψ ≠ 0`. The central charge is
`d² - d(d² - 1)/Ψ - d` with `d = N - L`. -/
def matterVirasoro : VirasoroElement K (Matter p Ψ) :=
  have h := matter_hasOPE p Ψ
  have _ : CharZero K := algebraRat.charZero K
  have hT : ∀ v, prod (𝕜 := K) 0 (matterStress p Ψ) v = T (𝕜 := K) v := by
    exact zeroMode_eq_T (matterStress_even p Ψ) (fun x => (matterStress_gen p h0 x).1) (tensorEquiv _ _).surjective
  { omega := matterStress p Ψ
    centralCharge := sdim K p ^ 2 - sdim K p * (sdim K p ^ 2 - 1) / Ψ - sdim K p
    omega_even := by exact matterStress_even p Ψ
    L_neg_one_eq_T := hT
    omega_zero := hT _
    omega_one := by
      rw [matterStress_eq p h0, map_smul, map_smul, LinearMap.smul_apply, matterStress'_one h, smul_smul, smul_smul,
        smul_smul]
      congr 1
      field_simp
      ring
    omega_two := by
      rw [matterStress_eq p h0, map_smul, map_smul, LinearMap.smul_apply, matterStress'_two h, smul_zero, smul_zero]
    omega_three := by
      rw [matterStress_eq p h0, map_smul, map_smul, LinearMap.smul_apply, matterStress'_three h, smul_smul, smul_smul,
        map_div₀, map_one, map_ofNat]
      congr 1
      field_simp
      ring
    omega_ge_four := fun n hn =>
      prod_eq_zero_of_matterWt (matterStress_wt p Ψ) (matterStress_wt p Ψ) (by push_cast; omega) }

/-- **The operator `ω₍₁₎` is the operator of the conformal weight on the matter algebra for `N = M`**:
`ω₍₁₎v = (n/2) v` for the vectors `v` of the weight `n/2`. -/
theorem matterStress_one {n : ℕ} {v : Matter p Ψ} (hv : v ∈ matterWt p Ψ n) :
    (2 : K) • prod (𝕜 := K) 1 (matterStress p Ψ) v = (n : K) • v := by
  obtain ⟨u, hu, rfl⟩ := hv
  refine (two_oneMode_eq_energy (matterStress_even p Ψ) (fun x => (matterStress_gen p h0 x).1) (matterWeight p Ψ) rfl
    (fun x => (matterStress_gen p h0 x).2) u).trans ?_
  rw [(matterWeight p Ψ).mem_wtSpace.mp hu, map_smul]
  rfl

end W1Infinity.BRST
