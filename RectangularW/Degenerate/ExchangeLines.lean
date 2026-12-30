module

public import RectangularW.Degenerate.Existence
public import RectangularW.Degenerate.Fusion

import VertexAlgebraTools.Modules.ModesOfProducts
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Lines under the exchange of the two kinds

Let `K ≥ 2` be the number of matrix indices, let `Kε₁ + ε₂ + ε₃ = 0`, let `ε₂` and `ε₃` be units, and let `ε₂c' = ε₃c`.
The algebras `W_{1+∞}` with matrix coefficients for the parameters `(ε₁, ε₃, c)` and `(ε₁, ε₂, c')` are isomorphic. The
isomorphism is the composition of the duality and the conjugation, and it exchanges the two kinds of Miura operators. So
every module of the second algebra is a module of the first one (`exchangeModule` in
`RectangularW.Degenerate.Existence`). This file shows that both algebras have the same lines between two modules.

* `chargeOp_exchangeModule`: the operators `𝓔^{ab}`, `a ≠ b`, of the two algebras are related by `𝓔^{ab} = -𝓔̃^{ba}`,
  where the tilde stands for the parameters `(ε₁, ε₂, c')`.
* `isInsertion_leftEnd_exchange`, `isInsertion_rightEnd_exchange`, `isInsertion_crossing_exchange`: a line of one of the
  three sorts of `RectangularW.Degenerate.Lines` with the mass `e` and the matrices `X^{ab}` is a line of the same sort
  for the other algebra. The mass is the same, and the new matrices are `-(X^{ba} + (ε₁/ε₃) δ_{ab} ∑_d X^{dd})`.
* `isDegeneratePair_exchange_iff`: **a pair of degenerate fields of one kind for one algebra is a pair of degenerate
  fields of the other kind for the other algebra.** An example is in `RectangularW.Degenerate.CurrentFields`.

*Proof.* Let `κ = ε₁/ε₃`. The isomorphism maps `u₀^{ab}` to `-(u₀^{ba} + κ δ_{ab} tr u₀)`. Up to derivatives it maps
`u₁^{ab}`, `a ≠ b`, to `-u₁^{ba} + ε₁ ∑_h :u₀^{bh} u₀^{ha}: + ε₁κ :u₀^{ba} tr u₀:`. In the zero modes of the normally
ordered products the two currents occur in both orders. One half of the terms cancels the sum that is subtracted in the
definition of `𝓔^{ab}`, and the other half is the sum in `-𝓔̃^{ba}`. In the conditions for a line the terms with a trace
cancel for `a ≠ b`.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra Filter MatW1Inf
open Finset (range)

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I]

/-! ### The operators -/

section Operators

variable {ε₁ : R} {ε₂ ε₃ : Rˣ} (hε : (Fintype.card I : R) * ε₁ + ε₂ + ε₃ = 0) {c c' : R} (hc : (ε₃ : R) * c = ε₂ * c')
  {M : Type*} [AddCommGroup M] [Module R M] [VertexModule R (MatW1Inf I R ε₁ (ε₂ : R) c') M]

omit [Algebra ℚ R] [Nontrivial I] in
/-- In the difference of the products in the two orders the traces cancel. -/
private theorem sum_exchange_sub {P Q : Type*} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    (A : I → I → P →ₗ[R] Q) (B : I → I → P) (κ : R) {a b : I} (hab : a ≠ b) :
    ∑ h, (A b h + (κ * dl R b h) • ∑ d, A d d) (B h a + (κ * dl R h a) • ∑ d, B d d) -
      ∑ h, (A h a + (κ * dl R h a) • ∑ d, A d d) (B b h + (κ * dl R b h) • ∑ d, B d d) =
        ∑ h, A b h (B h a) - ∑ h, A h a (B b h) := by
  rw [sum_exchange_left A B κ hab, sum_exchange_right A B κ hab, add_sub_add_right_eq_sub]

/-- **The operators `𝓔^{ab}` under the exchange of the two kinds**: `𝓔^{ab} = -𝓔̃^{ba}` for `a ≠ b`, where `𝓔̃^{ba}` is
the operator on the given module. -/
theorem chargeOp_exchangeModule {a b : I} (hab : a ≠ b) (x : M) : letI := exchangeModule hε hc (M := M)
    chargeOp ε₁ (ε₃ : R) c M a b x = -chargeOp ε₁ (ε₂ : R) c' M b a x := by
  let := exchangeModule hε hc (M := M)
  have h (p q p' q' : I) : ∀ᶠ k : ℕ in atTop, VertexModule.act (R := R) 0
      (prod (𝕜 := R) (-1) (gen ε₁ (ε₂ : R) c' 0 p q) (gen ε₁ (ε₂ : R) c' 0 p' q')) x = ∑ m ∈ range k,
        (modeJ ε₁ (ε₂ : R) c' M p q (-1 - m) (modeJ ε₁ (ε₂ : R) c' M p' q' m x) +
          modeJ ε₁ (ε₂ : R) c' M p' q' (-1 - m) (modeJ ε₁ (ε₂ : R) c' M p q m x)) := by
    filter_upwards [eventually_act_prod_neg (R := R) (gen ε₁ (ε₂ : R) c' 0 p q) (gen ε₁ (ε₂ : R) c' 0 p' q') x 0 0]
      with k hk
    simp only [Nat.cast_zero, sub_zero, genChoose_zero_right, one_smul, zero_add] at hk
    exact hk
  obtain ⟨k, h1, h2, h3, h4⟩ := (((eventually_chargeOp (ε₁ := ε₁) (ε₃ := (ε₃ : R)) (c := c) a b x).and
    ((eventually_chargeOp (ε₁ := ε₁) (ε₃ := (ε₂ : R)) (c := c') b a x).and
      ((eventually_all.mpr fun e : I => h b e e a).and (eventually_all.mpr fun d : I => h b a d d))))).exists
  rw [h1, h2]
  change VertexModule.act (R := R) 0 (dualConjHom I _ _ _ _ (gen ε₁ (ε₃ : R) c 1 a b)) x - _ = _
  rw [dualConjHom_gen_one, dualTwo, matMul, matTrace, dl_ne hab.symm, zero_smul, add_zero]
  simp only [map_add, map_sub, map_smul, map_sum, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, act_zero_T, smul_zero, sub_zero, add_zero, h3, h4]
  have h5 : ∀ m : ℕ, ∑ f, modeJ ε₁ (ε₃ : R) c M a f (-1 - m) (modeJ ε₁ (ε₃ : R) c M f b m x) = _ := fun m =>
    (Finset.sum_congr rfl fun f _ => by
      rw [modeJ_exchangeModule hε hc, modeJ_exchangeModule hε hc, LinearMap.neg_apply, LinearMap.neg_apply, map_neg,
        neg_neg]
      simp only [LinearMap.add_apply (modeJ ε₁ (ε₂ : R) c' M b f m), LinearMap.smul_apply _ (∑ d, _),
        LinearMap.sum_apply _ _ x]).trans (sum_exchange_right (fun p q => modeJ ε₁ (ε₂ : R) c' M p q (-1 - m))
          (fun p q => modeJ ε₁ (ε₂ : R) c' M p q m x) (ε₁ * (ε₃⁻¹ : Rˣ)) hab)
  simp only [h5, Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ) (t := range k), ← Finset.smul_sum, map_sum]
  module

/-- The operator `P₍₀₎` under the exchange of the two kinds: `P₍₀₎ = (ε₂/ε₃) P̃₍₀₎`. -/
theorem act_preStress_exchangeModule (x : M) :
    (exchangeModule hε hc (M := M)).act 0 (preStress (I := I) ε₁ (ε₃ : R) c) x =
      (ε₂ * (ε₃⁻¹ : Rˣ) : R) • VertexModule.act (R := R) 0 (preStress (I := I) ε₁ (ε₂ : R) c') x := by
  let := exchangeModule hε hc (M := M)
  refine (smul_translationOp (ε₂ := ε₂) x).symm.trans ?_
  rw [translationOp_exchangeModule hε hc, translationOp, LinearMap.smul_apply, smul_smul]

end Operators

/-! ### The data of the lines -/

section Data

omit [Algebra ℚ R] [Nontrivial I] in
/-- **The data of a line after the exchange of the two kinds**, for data without a potential. The numbers are
`κ = ε₁/ε₃` and `δ = ε₂/ε₃`. -/
def exchangeData {P : Type*} [AddCommGroup P] [Module R P] (κ δ : R) (d : LineData R (I × I) (ChargeIndex I) P) :
    LineData R (I × I) (ChargeIndex I) P where
  left p n := -(d.left (p.2, p.1) n + (κ * dl R p.2 p.1) • ∑ h, d.left (h, h) n)
  right p n := -(d.right (p.2, p.1) n + (κ * dl R p.2 p.1) • ∑ h, d.right (h, h) n)
  kinetic
    | .translation => δ • d.kinetic .translation
    | .charge a b h => -d.kinetic (.charge b a h.symm)
  potential := 0

variable {ε₂ ε₃ : Rˣ} {F : Type*} (κ e s : R) (X : I → I → Matrix F F R)

omit [Algebra ℚ R] [Nontrivial I] in
/-- The entries of the new matrices. -/
private theorem neg_dualOne_apply (a b : I) (f g : F) : (-dualOne κ X b a) f g =
    -(X b a f g + (κ * dl R b a) * ∑ h, X h h f g) := by
  rw [dualOne, matTrace, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    mul_comm (dl R b a)]

variable [Fintype F]

omit [Algebra ℚ R] [Nontrivial I] in
/-- The exchange of the two kinds for a line that ends from the left. -/
theorem exchangeData_leftEnd : exchangeData κ (ε₂ * (ε₃⁻¹ : Rˣ)) (leftEnd (I := I) (ε₃ : R) e s X) =
    leftEnd (ε₂ : R) e s fun a b => -dualOne κ X b a := by
  refine LineData.ext (funext₂ fun p n => Finsupp.lhom_ext fun y r => ?_)
    (funext₂ fun p n => LinearMap.ext fun x => by simp [exchangeData, leftEnd]) (funext fun b => ?_) rfl
  · simp only [exchangeData, leftEnd, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, Finsupp.linearCombination_single, neg_dualOne_apply]
    rw [← Finset.smul_sum, Finset.sum_comm, smul_comm _ r, ← smul_add, ← smul_neg, Finset.smul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun g _ => ?_)
    rw [← Finsupp.single_finsetSum, Finsupp.smul_single, ← Finsupp.single_add, ← Finsupp.single_neg, smul_eq_mul]
  · cases b with
    | translation =>
      refine Finsupp.lhom_ext fun y r => ?_
      simp only [exchangeData, leftEnd, LinearMap.smul_apply, Finsupp.linearCombination_single]
      rw [smul_comm, Finsupp.smul_single, smul_eq_mul, mul_assoc, ← mul_assoc _ (ε₃ : R), Units.inv_mul, one_mul]
    | charge a b h =>
      refine Finsupp.lhom_ext fun y r => ?_
      simp only [exchangeData, leftEnd, LinearMap.neg_apply, Finsupp.linearCombination_single, neg_dualOne_apply,
        dl_ne h.symm, mul_zero, zero_mul, add_zero]
      rw [← smul_neg, ← Finset.sum_neg_distrib]
      refine congrArg _ (Finset.sum_congr rfl fun g _ => ?_)
      rw [← Finsupp.single_neg, mul_neg]

omit [Algebra ℚ R] [Nontrivial I] in
/-- The exchange of the two kinds for a line that ends from the right. -/
theorem exchangeData_rightEnd : exchangeData κ (ε₂ * (ε₃⁻¹ : Rˣ)) (rightEnd (I := I) (ε₃ : R) e s X) =
    rightEnd (ε₂ : R) e s fun a b => -dualOne κ X b a := by
  refine LineData.ext (funext₂ fun p n => LinearMap.ext fun x => by simp [exchangeData, rightEnd])
    (funext₂ fun p n => Finsupp.lhom_ext fun y r => ?_) (funext fun b => ?_) rfl
  · simp only [exchangeData, rightEnd, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, Finsupp.linearCombination_single, neg_dualOne_apply]
    rw [← Finset.smul_sum, Finset.sum_comm, smul_comm _ r, ← smul_add, ← smul_neg, Finset.smul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun g _ => ?_)
    rw [← Finsupp.single_finsetSum, Finsupp.smul_single, ← Finsupp.single_add, ← Finsupp.single_neg, smul_eq_mul]
  · cases b with
    | translation =>
      refine Finsupp.lhom_ext fun y r => ?_
      simp only [exchangeData, rightEnd, LinearMap.smul_apply, Finsupp.linearCombination_single]
      rw [smul_comm, Finsupp.smul_single, smul_eq_mul, mul_assoc, ← mul_assoc _ (ε₃ : R), Units.inv_mul, one_mul]
    | charge a b h =>
      refine Finsupp.lhom_ext fun y r => ?_
      simp only [exchangeData, rightEnd, LinearMap.neg_apply, Finsupp.linearCombination_single, neg_dualOne_apply,
        dl_ne h.symm, mul_zero, zero_mul, add_zero]
      rw [← smul_neg, ← Finset.sum_neg_distrib]
      refine congrArg _ (Finset.sum_congr rfl fun g _ => ?_)
      rw [← Finsupp.single_neg, mul_neg]

omit [Nontrivial I] in
/-- The exchange of the two kinds for a line that crosses the surface. -/
theorem exchangeData_crossing : exchangeData κ (ε₂ * (ε₃⁻¹ : Rˣ)) (crossing (I := I) (ε₃ : R) e s X) =
    crossing (ε₂ : R) e s fun a b => -dualOne κ X b a := by
  refine LineData.ext (funext₂ fun p n => Finsupp.lhom_ext fun y r => ?_)
    (funext₂ fun p n => Finsupp.lhom_ext fun y r => ?_) (funext fun b => ?_) rfl
  · simp only [exchangeData, crossing, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, Finsupp.linearCombination_single, neg_dualOne_apply]
    rw [← Finset.smul_sum, Finset.sum_comm, smul_comm _ r, ← smul_add, ← smul_neg, Finset.smul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun g _ => ?_)
    rw [← Finsupp.single_finsetSum, Finsupp.smul_single, ← Finsupp.single_add, ← Finsupp.single_neg, smul_eq_mul]
  · simp only [exchangeData, crossing, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, Finsupp.linearCombination_single, neg_dualOne_apply]
    rw [← Finset.smul_sum, Finset.sum_comm (s := (Finset.univ : Finset I)), smul_comm _ r, ← smul_add, ← smul_neg,
      Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun g _ => ?_)
    rw [Finset.sum_comm (s := (Finset.univ : Finset I)), Finset.smul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finsupp.single_finsetSum, Finsupp.smul_single, ← Finsupp.single_add, ← Finsupp.single_neg, smul_eq_mul,
      ← Finset.sum_mul]
    exact congrArg _ (by ring)
  · cases b with
    | translation =>
      refine Finsupp.lhom_ext fun y r => ?_
      simp only [exchangeData, crossing, LinearMap.smul_apply, Finsupp.linearCombination_single]
      rw [smul_comm, Finsupp.smul_single, smul_eq_mul, mul_assoc, ← mul_assoc _ (ε₃ : R), Units.inv_mul, one_mul]
    | charge a b h =>
      refine Finsupp.lhom_ext fun y r => ?_
      simp only [exchangeData, crossing, LinearMap.neg_apply, Finsupp.linearCombination_single, neg_dualOne_apply,
        dl_ne h.symm, mul_zero, zero_mul, add_zero]
      rw [← smul_neg, ← Finset.sum_neg_distrib]
      refine congrArg _ (Finset.sum_congr rfl fun g _ => ?_)
      simp only [mul_neg, Finsupp.single_neg]
      abel

end Data

/-! ### Lines -/

section Lines

variable {ε₁ : R} {ε₂ ε₃ : Rˣ} (hε : (Fintype.card I : R) * ε₁ + ε₂ + ε₃ = 0) {c c' : R} (hc : (ε₃ : R) * c = ε₂ * c')
  {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [VertexModule R (MatW1Inf I R ε₁ (ε₂ : R) c') M] [VertexModule R (MatW1Inf I R ε₁ (ε₂ : R) c') N]

/-- **Lines under the exchange of the two kinds.** Let `ε₂c' = ε₃c`. A line without a potential between two modules of
the algebra with the parameters `(ε₁, ε₂, c')` is a line between the same modules for the algebra with the parameters
`(ε₁, ε₃, c)`, with the new data `exchangeData`. -/
theorem isInsertion_exchange {κ : Type*} {d : LineData R (I × I) (ChargeIndex I) (κ →₀ R)} (hd : d.potential = 0)
    {O : (κ →₀ R) →ₗ[R] M →ₗ[R] N} (h : IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ (ε₂ : R) c' M)
      (modeOperators ε₁ (ε₂ : R) c' N) d O) :
    letI := exchangeModule hε hc (M := M); letI := exchangeModule hε hc (M := N)
    IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ (ε₃ : R) c M) (modeOperators ε₁ (ε₃ : R) c N)
      (exchangeData (ε₁ * (ε₃⁻¹ : Rˣ)) (ε₂ * (ε₃⁻¹ : Rˣ)) d) O := by
  let := exchangeModule hε hc (M := M)
  let := exchangeModule hε hc (M := N)
  obtain ⟨h1, h2, h3⟩ := (isInsertion_iff hd).mp h
  refine (isInsertion_iff rfl).mpr ⟨fun a b n x v => ?_, fun x v => ?_, fun a b hab x v => ?_⟩
  · rw [modeJ_exchangeModule hε hc, modeJ_exchangeModule hε hc]
    simp only [exchangeData, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, h1,
      map_neg, map_add, map_smul, map_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    module
  · refine (act_preStress_exchangeModule hε hc _).trans ?_
    rw [h2, act_preStress_exchangeModule hε hc]
    simp only [exchangeData, LinearMap.smul_apply, map_smul, smul_add]
  · -- the products of a mode and an action, in terms of the operators on the given modules
    have t1 (p q p' q' : I) (m n : ℤ) : modeJ ε₁ (ε₃ : R) c N p q n (O ((exchangeData (ε₁ * (ε₃⁻¹ : Rˣ))
        (ε₂ * (ε₃⁻¹ : Rˣ)) d).left (p', q') m (Finsupp.single x 1)) v) =
        (modeJ ε₁ (ε₂ : R) c' N q p n + (ε₁ * (ε₃⁻¹ : Rˣ) * dl R q p) • ∑ g : I, modeJ ε₁ (ε₂ : R) c' N g g n)
          (O (d.left (q', p') m (Finsupp.single x 1)) v +
            (ε₁ * (ε₃⁻¹ : Rˣ) * dl R q' p') • ∑ h : I, O (d.left (h, h) m (Finsupp.single x 1)) v) := by
      rw [modeJ_exchangeModule hε hc]
      simp only [exchangeData, LinearMap.neg_apply, map_neg, neg_neg]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_add, map_smul, map_sum]
    have t2 (p q p' q' : I) (m n : ℤ) : O ((exchangeData (ε₁ * (ε₃⁻¹ : Rˣ)) (ε₂ * (ε₃⁻¹ : Rˣ)) d).right (p, q) n
        (Finsupp.single x 1)) (modeJ ε₁ (ε₃ : R) c M p' q' m v) = (O (d.right (q, p) n (Finsupp.single x 1)) +
          (ε₁ * (ε₃⁻¹ : Rˣ) * dl R q p) • ∑ h : I, O (d.right (h, h) n (Finsupp.single x 1)))
            (modeJ ε₁ (ε₂ : R) c' M q' p' m v +
              (ε₁ * (ε₃⁻¹ : Rˣ) * dl R q' p') • ∑ g : I, modeJ ε₁ (ε₂ : R) c' M g g m v) := by
      rw [modeJ_exchangeModule hε hc]
      simp only [exchangeData, LinearMap.neg_apply, map_neg, neg_neg]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_add, map_smul, map_sum]
    filter_upwards [h3 b a hab.symm x v] with k hk
    rw [chargeOp_exchangeModule hε hc hab, chargeOp_exchangeModule hε hc hab, hk]
    have h5 (m : ℕ) := sum_exchange_sub (fun p q => modeJ ε₁ (ε₂ : R) c' N p q (-1 - m))
      (fun p q => O (d.left (p, q) m (Finsupp.single x 1)) v) (ε₁ * (ε₃⁻¹ : Rˣ)) hab
    have h6 (m : ℕ) := sum_exchange_sub (fun p q => O (d.right (p, q) (-1 - m) (Finsupp.single x 1)))
      (fun p q => modeJ ε₁ (ε₂ : R) c' M p q m v) (ε₁ * (ε₃⁻¹ : Rˣ)) hab
    simp only [t1, t2, Finset.sum_sub_distrib]
    simp only [exchangeData, LinearMap.neg_apply, map_neg]
    have h7 := Finset.sum_congr rfl fun m (_ : m ∈ range k) => congrArg₂ (· - ·) (h5 m) (h6 m)
    simp only [Finset.sum_sub_distrib] at h7
    linear_combination (norm := module) -ε₁ • h7

variable {F : Type*} [Fintype F] {e s : R} {X : I → I → Matrix F F R}

/-- **Lines that end from the left under the exchange of the two kinds.** The mass does not change, and the new matrices
are `-(X^{ba} + (ε₁/ε₃) δ_{ab} ∑_d X^{dd})`. -/
theorem isInsertion_leftEnd_exchange {O : (F × ℤ →₀ R) →ₗ[R] M →ₗ[R] N} (h : IsInsertion (chargeCoproduct ε₁)
      (modeOperators (I := I) ε₁ (ε₂ : R) c' M) (modeOperators ε₁ (ε₂ : R) c' N) (leftEnd (ε₃ : R) e s X) O) :
    letI := exchangeModule hε hc (M := M); letI := exchangeModule hε hc (M := N)
    IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ (ε₃ : R) c M) (modeOperators ε₁ (ε₃ : R) c N)
      (leftEnd (ε₂ : R) e s fun a b => -dualOne (ε₁ * (ε₃⁻¹ : Rˣ)) X b a) O :=
  exchangeData_leftEnd (ε₂ := ε₂) (ε₃ := ε₃) _ e s X ▸ isInsertion_exchange hε hc rfl h

/-- **Lines that end from the right under the exchange of the two kinds.** The mass does not change, and the new
matrices are `-(X^{ba} + (ε₁/ε₃) δ_{ab} ∑_d X^{dd})`. -/
theorem isInsertion_rightEnd_exchange {O : (F × ℤ →₀ R) →ₗ[R] M →ₗ[R] N} (h : IsInsertion (chargeCoproduct ε₁)
      (modeOperators (I := I) ε₁ (ε₂ : R) c' M) (modeOperators ε₁ (ε₂ : R) c' N) (rightEnd (ε₃ : R) e s X) O) :
    letI := exchangeModule hε hc (M := M); letI := exchangeModule hε hc (M := N)
    IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ (ε₃ : R) c M) (modeOperators ε₁ (ε₃ : R) c N)
      (rightEnd (ε₂ : R) e s fun a b => -dualOne (ε₁ * (ε₃⁻¹ : Rˣ)) X b a) O :=
  exchangeData_rightEnd (ε₂ := ε₂) (ε₃ := ε₃) _ e s X ▸ isInsertion_exchange hε hc rfl h

/-- **Lines that cross the surface under the exchange of the two kinds.** The mass and the exponent do not change, and
the new matrices are `-(X^{ba} + (ε₁/ε₃) δ_{ab} ∑_d X^{dd})`. -/
theorem isInsertion_crossing_exchange {O : (F × F × ℤ × ℕ →₀ R) →ₗ[R] M →ₗ[R] N} (h : IsInsertion (chargeCoproduct ε₁)
      (modeOperators (I := I) ε₁ (ε₂ : R) c' M) (modeOperators ε₁ (ε₂ : R) c' N) (crossing (ε₃ : R) e s X) O) :
    letI := exchangeModule hε hc (M := M); letI := exchangeModule hε hc (M := N)
    IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ (ε₃ : R) c M) (modeOperators ε₁ (ε₃ : R) c N)
      (crossing (ε₂ : R) e s fun a b => -dualOne (ε₁ * (ε₃⁻¹ : Rˣ)) X b a) O :=
  exchangeData_crossing (ε₂ := ε₂) (ε₃ := ε₃) _ e s X ▸ isInsertion_exchange hε hc rfl h

end Lines

/-! ### Pairs of degenerate fields -/

section Pairs

variable {ε₁ : R} {ε₂ ε₃ : Rˣ} (hε : (Fintype.card I : R) * ε₁ + ε₂ + ε₃ = 0) {c c' : R} (hc : (ε₃ : R) * c = ε₂ * c')
  {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {k : Bool} {s s' : R} {φ : I × ℤ → N →ₗ[R] M} {χ : I × ℤ → M →ₗ[R] N}

omit [Algebra ℚ R] in
include hc in
/-- The exponent of a kind for the parameters `(ε₁, ε₂, c')` is the exponent of the other kind for the parameters
`(ε₁, ε₃, c)`. -/
theorem kindExponent_exchange (k : Bool) : kindExponent ε₁ ε₃ ε₂ c' k = kindExponent ε₁ ε₂ ε₃ c (!k) := by
  rw [kindExponent, kindExponent, kindMass_exchange, hc]

/-- A pair of degenerate fields of one kind, after the exchange, is a pair of the other kind. -/
private theorem isDegeneratePair_exchange [VertexModule R (MatW1Inf I R ε₁ (ε₂ : R) c') M]
    [VertexModule R (MatW1Inf I R ε₁ (ε₂ : R) c') N] (h : IsDegeneratePair ε₁ ε₃ ε₂ c' k s s' φ χ) :
    letI := exchangeModule hε hc (M := M); letI := exchangeModule hε hc (M := N)
    IsDegeneratePair ε₁ ε₂ ε₃ c (!k) s s' φ χ := by
  let := exchangeModule hε hc (M := M)
  let := exchangeModule hε hc (M := N)
  have h1 := isInsertion_leftEnd_exchange hε hc h.left
  have h2 := isInsertion_rightEnd_exchange hε hc h.right
  simp only [neg_dualOne_kindData hε] at h1 h2
  rw [kindMass_exchange] at h1 h2
  have key : ∀ {l : R} (_ : kindExponent ε₁ ε₃ ε₂ c' k = l), ∃ hl : ∀ f g, IsVacuumChannel (fun i => φ (f, i))
      (fun j => χ (g, j)) (1 + l), s + s' + (1 + l) = 0 ∧
        ∀ f g i, fusion (hl f g) s' (i, 0) = if f = g ∧ i = 0 then LinearMap.id else 0 := by
    rintro _ rfl
    exact ⟨h.channel, h.exponents, h.leading⟩
  obtain ⟨h3, h4, h5⟩ := key (kindExponent_exchange hc k)
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **The exchange of the two kinds for pairs of degenerate fields.** Let `ε₂c' = ε₃c`. Two fields between modules of
the algebra with the parameters `(ε₁, ε₂, c')` are a pair of degenerate fields of one kind if and only if they are a
pair of degenerate fields of the other kind for the algebra with the parameters `(ε₁, ε₃, c)`. -/
theorem isDegeneratePair_exchange_iff [VertexModule R (MatW1Inf I R ε₁ (ε₂ : R) c') M]
    [VertexModule R (MatW1Inf I R ε₁ (ε₂ : R) c') N] :
    (letI := exchangeModule hε hc (M := M); letI := exchangeModule hε hc (M := N);
      IsDegeneratePair ε₁ ε₂ ε₃ c (!k) s s' φ χ) ↔ IsDegeneratePair ε₁ ε₃ ε₂ c' k s s' φ χ := by
  refine ⟨fun h => ?_, isDegeneratePair_exchange hε hc⟩
  let := exchangeModule hε hc (M := M)
  let := exchangeModule hε hc (M := N)
  have h1 := isDegeneratePair_exchange (by linear_combination hε) hc.symm h
  rw [exchangeModule_exchangeModule, exchangeModule_exchangeModule, Bool.not_not] at h1
  exact h1

end Pairs

end RectangularW
