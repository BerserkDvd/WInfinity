module

public import W1Infinity.BRST.Hook.HookCosetStress

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The conformal weights and the conformal vectors

In `Reduction` the conformal weights on the affine algebra of `𝔭` are defined by the grading with the columns: the
hatted current `Ê_rs` has the weight `1 + col r - col s` (`hookWeight`). The weight of a class in the Drinfeld–Sokolov
reduction `W` is the weight of its representative (`reductionGraded`). In this file these weights are compared with the
conformal vectors. The field has characteristic zero, and the weights are counted in units of `1/2`.

* `hookStress_one_hat`: let `Ψ ≠ 0`, and let `ω` be the conformal vector of the BRST complex (`hookStress`). Then
  `ω₍₁₎Ê_rs = (1 - x₀(r) + x₀(s)) Ê_rs`, where `x₀` is the matrix of the Dynkin grading (`dynkin`).
* `two_hookStress_one`: let `E` be the energy operator, whose eigenvalues are the weights in units of `1/2`, and let
  `J = ∑_{a ∈ I} Ê_aa`. On the affine algebra of `𝔭`

      2ω₍₁₎ = E + (n - 1 - 2q) J₍₀₎.

* `two_reductionStress_one`: the same formula on the reduction `W` for its conformal vector `[ω]`. So the weights are
  the eigenvalues of `[ω]₍₁₎` on the vectors that have the charge zero for the current `J`. For `n = 2q + 1` this holds
  for all vectors of `W`.
* `hookField_one_of_mem_wtSpace`: let `Ψ ≠ 0, 1`. On the coset `Com(𝔤𝔩(M|L), W)` the weights are the eigenvalues of
  `T₍₁₎`, where `T = hookField p q Ψ 1` is the conformal vector of the coset.

*Proof.* Both sides of the second formula are operators `D` with `D(x₍ₘ₎y) = (Dx)₍ₘ₎y + x₍ₘ₎Dy - 2(m+1) x₍ₘ₎y`, so it is
enough to compare them on the generators `Ê_rs`. There the formula follows from `2x₀(r) = n - 1 - 2 col r` for the rows
`r` of the block, and from `x₀(r) = 0` and `col r = q` for the rows `r` of `I` (`two_mul_dynkin`). The last statement
follows from `[T] = [ω] - Ω` (`cosetClass_hookField_one`), since the modes with nonnegative index of the currents of
`𝔤𝔩(M|L)` and of their Sugawara vector `Ω` annihilate the coset.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE

/-! ### The mode `ω₍₁₎` of a conformal vector -/

section Mode

variable {𝕜 V : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup V] [Module 𝕜 V] [VertexSuperAlgebra 𝕜 V]
  (v : VirasoroElement 𝕜 V) {r : Parity} {x : V}

/-- The mode `ω₍₁₎` of a conformal vector on a product. -/
private theorem oneMode_prod (hx : proj (𝕜 := 𝕜) r x = x) (m : ℤ) (y : V) :
    prod (𝕜 := 𝕜) 1 v.omega (prod (𝕜 := 𝕜) m x y) = prod (𝕜 := 𝕜) m (prod (𝕜 := 𝕜) 1 v.omega x) y +
      prod (𝕜 := 𝕜) m x (prod (𝕜 := 𝕜) 1 v.omega y) - ((m : 𝕜) + 1) • prod (𝕜 := 𝕜) m x y := by
  have h := borcherds_comm (𝕜 := 𝕜) y 1 m v.omega_even hx
  rw [finiteSum_eq_sum_range (N := 2) fun j hj => by
    rw [show ((1 : ℤ) : 𝕜) = (((1 : ℕ) : ℤ) : 𝕜) by norm_num, genChoose_nat, Nat.choose_eq_zero_of_lt (by omega),
      Nat.cast_zero, zero_smul], Parity.koszulSign_even_left, one_smul, sub_eq_iff_eq_add] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
    genChoose_zero_right, genChoose_one_right, one_smul, sub_zero, v.L_neg_one_eq_T, prod_T_left, Int.cast_one,
    add_sub_cancel_left] at h
  rw [h]
  push_cast
  module

/-- The mode `ω₍₁₎x` for a vector `x` with `x₍₁₎ω = cx` and `x₍₂₎ω = d|0⟩`, for which the products `x₍ₘ₎ω`, `m ≥ 3`,
vanish. -/
private theorem oneMode_of_prod {c d : 𝕜} (hx : proj (𝕜 := 𝕜) r x = x) (h1 : prod (𝕜 := 𝕜) 1 x v.omega = c • x)
    (h2 : prod (𝕜 := 𝕜) 2 x v.omega = d • vac (𝕜 := 𝕜))
    (h3 : ∀ m : ℕ, 3 ≤ m → prod (𝕜 := 𝕜) (m : ℤ) x v.omega = 0) : prod (𝕜 := 𝕜) 1 v.omega x = c • x := by
  rw [skew_symmetry (𝕜 := 𝕜) 1 v.omega_even hx, Parity.koszulSign_even_left, one_smul,
    finiteSum_eq_sum_range (N := 2) fun j hj => by
      rw [show (1 : ℤ) + j = ((j + 1 : ℕ) : ℤ) by push_cast; ring, h3 _ (by omega),
        Function.iterate_fixed (map_zero _), smul_zero]]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one, add_zero, h1,
    show (1 : ℤ) + 1 = 2 by norm_num, h2]
  simp [intSign, T_vac (𝕜 := 𝕜)]

end Mode

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (p : I → Parity)
  (q : Fin n) {Ψ : K}

/-! ### The affine algebra of `𝔭` -/

/-- **The weights of the hatted currents**: `ω₍₁₎Ê_rs = (1 - x₀(r) + x₀(s)) Ê_rs`. -/
theorem hookStress_one_hat (h0 : Ψ ≠ 0) (x : Row n I × Row n I) : prod (𝕜 := K) 1 (hookStress p q Ψ) (hat p q Ψ x) =
    (1 + dynkin K x.2 - dynkin K x.1) • hat p q Ψ x := by
  have h := hat_hookStress p q h0 x
  refine oneMode_of_prod (hookVirasoro p q h0) ((hookData p q Ψ).hat_par x) (h 1) (h 2) fun m hm => (h m).trans ?_
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

omit [DecidableEq I] [Fintype I] [Algebra ℚ K] in
/-- The entries of the matrix `x₀` in terms of the columns: `2x₀(r) = n - 1 - 2 col r` for the rows `r` of the block,
and `2x₀(r) = n - 1 - 2 col r - (n - 1 - 2q) = 0` for the rows of `I`. -/
theorem two_mul_dynkin [CharZero K] (r : Row n I) : 2 * dynkin K r = (n : K) - 1 - 2 * (col q r : ℕ) -
    ((n : K) - 1 - 2 * (q : ℕ)) * Sum.elim (fun _ => 0) (fun _ => 1) r := by
  rcases r with i | a
  · simp only [dynkin, col, Sum.elim_inl, id]
    ring
  · simp only [dynkin, col, Sum.elim_inr]
    ring

/-- **The conformal vector of the complex and the conformal weights.** Let `E` be the energy operator of the affine
algebra of `𝔭`, whose eigenvalues are the weights in units of `1/2`, and let `J = ∑_{a ∈ I} Ê_aa`. Then
`2ω₍₁₎ = E + (n - 1 - 2q) J₍₀₎` on the affine algebra of `𝔭`, for `Ψ ≠ 0`. -/
theorem two_hookStress_one (h0 : Ψ ≠ 0) (v : NegAlgebra p q Ψ) :
    (2 : K) • prod (𝕜 := K) 1 (hookStress p q Ψ) (toComplex p q Ψ v) = toComplex p q Ψ ((hookWeight p q Ψ).energy v +
      ((n : K) - 1 - 2 * (q : ℕ)) • prod (𝕜 := K) 0 (∑ a : I, innerCurr p q Ψ (a, a)) v) := by
  have : CharZero K := algebraRat.charZero K
  set J := ∑ a : I, innerCurr p q Ψ (a, a) with hJ
  set c : K := (n : K) - 1 - 2 * (q : ℕ) with hc
  have hJ0 : proj (𝕜 := K) Parity.even J = J := by
    rw [hJ, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h := (innerCurr_hasOPE p q Ψ).homog (a, a)
    rwa [show (glOPE p (Ψ - 1 - sdim K p) 1).par (a, a) = Parity.even from Parity.add_self _] at h
  -- the operator on the right hand side, on a generator and on a product with a generator
  let D : Module.End K (NegAlgebra p q Ψ) := (hookWeight p q Ψ).energy + c • prod (𝕜 := K) 0 J
  have hD : ∀ x : Neg I q, D (Voa.gen _ x) = (2 * (1 + dynkin K x.1.2 - dynkin K x.1.1)) • Voa.gen _ x := fun x => by
    have h1 : prod (𝕜 := K) 0 J (Voa.gen _ x) = (Sum.elim (fun _ => 0) (fun _ => 1) x.1.1 -
        Sum.elim (fun _ => 0) (fun _ => 1) x.1.2 : K) • Voa.gen (negOPE p q Ψ) x := by
      rw [hJ, Cohomology.prod_sum_left, Finset.sum_congr rfl fun a _ => innerCurr_diag p q Ψ a x, ← Finset.sum_smul]
      congr 1
      obtain ⟨⟨r | r, s | s⟩, hx⟩ := x <;> simp [Cohomology.GlSuper.diagWt]
    have h2 : ((hookWeight p q Ψ).wt x : K) = 2 * (1 - ((col q x.1.2 : ℕ) - (col q x.1.1 : ℕ))) := by
      have h := x.2
      unfold deg at h
      change ((2 * (1 + ((col q x.1.1 : ℕ) - (col q x.1.2 : ℕ))) : ℕ) : K) = _
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega)]
      push_cast
      ring
    change (hookWeight p q Ψ).energy _ + c • prod (𝕜 := K) 0 J _ = _
    rw [Weight.energy_gen, h1, h2, smul_smul, ← add_smul]
    congr 1
    linear_combination two_mul_dynkin (K := K) q x.1.1 - two_mul_dynkin (K := K) q x.1.2
  have hDp : ∀ (m : ℤ) (x y : NegAlgebra p q Ψ), D (prod (𝕜 := K) m x y) = prod (𝕜 := K) m (D x) y +
      prod (𝕜 := K) m x (D y) - (2 * ((m : K) + 1)) • prod (𝕜 := K) m x y := fun m x y => by
    change (hookWeight p q Ψ).energy _ + c • prod (𝕜 := K) 0 J _ = prod (𝕜 := K) m ((hookWeight p q Ψ).energy x +
      c • prod (𝕜 := K) 0 J x) y + prod (𝕜 := K) m x ((hookWeight p q Ψ).energy y + c • prod (𝕜 := K) 0 J y) - _
    rw [Weight.energy_prod, Cohomology.even_deriv hJ0, show (hookWeight p q Ψ).scale = 2 from rfl]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    push_cast
    module
  refine Voa.linearMap_ext (f := (2 : K) • (prod (𝕜 := K) 1 (hookStress p q Ψ) ∘ₗ (toComplex p q Ψ).toLinearMap))
    (g := (toComplex p q Ψ).toLinearMap ∘ₗ D) ?_ (fun x m v _ hv => ?_) v
  · change (2 : K) • prod (𝕜 := K) 1 _ (toComplex p q Ψ (vac (𝕜 := K))) = toComplex p q Ψ
      ((hookWeight p q Ψ).energy (Voa.vac _) + c • prod (𝕜 := K) 0 J (vac (𝕜 := K)))
    rw [VertexAlgHom.map_vac, prod_vac_nonneg _ _ zero_le_one, prod_vac_nonneg _ _ le_rfl,
      (hookWeight p q Ψ).energy_vac, smul_zero, smul_zero, add_zero, map_zero]
  · have hv' : (2 : K) • prod (𝕜 := K) 1 (hookStress p q Ψ) (toComplex p q Ψ v) = toComplex p q Ψ (D v) := hv
    change (2 : K) • prod (𝕜 := K) 1 (hookStress p q Ψ) (toComplex p q Ψ (Voa.op _ x m v)) =
      toComplex p q Ψ (D (Voa.op _ x m v))
    have h1 := oneMode_prod (hookVirasoro p q h0) ((hookData p q Ψ).hat_par x.1) m (toComplex p q Ψ v)
    have h2 : toComplex p q Ψ (Voa.gen _ x) = hat p q Ψ x.1 := by rw [toComplex, HasOPE.lift_gen]
    rw [← Voa.prod_gen, hDp, hD, VertexAlgHom.map_prod, h2]
    refine (congrArg ((2 : K) • ·) h1).trans ?_
    rw [show prod (𝕜 := K) 1 (hookVirasoro p q h0).omega ((hookData p q Ψ).hat x.1) = _ from
      hookStress_one_hat p q h0 x.1, map_sub, map_add, map_smul, map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, map_smul, VertexAlgHom.map_prod, VertexAlgHom.map_prod, h2, ← hv', map_smul]
    change (2 : K) • (_ • prod (𝕜 := K) m (hat p q Ψ x.1) _ + prod (𝕜 := K) m (hat p q Ψ x.1)
      (prod (𝕜 := K) 1 (hookStress p q Ψ) _) - _ • prod (𝕜 := K) m (hat p q Ψ x.1) _) = _
    module

/-! ### The reduction and the coset -/

/-- **The conformal vector of the reduction and the conformal weights.** For `Ψ ≠ 0` a vector `x` of the reduction of
the weight `w/2` satisfies `2[ω]₍₁₎x = wx + (n - 1 - 2q) J₍₀₎x`, where `J` is the sum of the currents of `E_aa`,
`a ∈ I`. -/
theorem two_reductionStress_one (h0 : Ψ ≠ 0) {w : ℕ} {x : HookReduction p q Ψ}
    (hx : x ∈ (reductionGraded p q Ψ).gr w) : (2 : K) • prod (𝕜 := K) 1 (reductionStress p q h0) x = (w : K) • x +
      ((n : K) - 1 - 2 * (q : ℕ)) • prod (𝕜 := K) 0 (∑ a : I, reductionCurr p q Ψ (a, a)) x := by
  obtain ⟨v, rfl⟩ := (hookClass_bijective p q Ψ).2 x
  -- the weight of a class is the weight of its representative
  change representative p q Ψ (hookClass p q Ψ v) ∈ (hookWeight p q Ψ).wtSpace w at hx
  rw [representative_hookClass, Weight.mem_wtSpace] at hx
  let J : (hookClosed p q Ψ).carrier := ∑ a : I, ⟨innerCurr p q Ψ (a, a), innerCurr_mem p q Ψ (a, a)⟩
  have hJ : J.1 = ∑ a : I, innerCurr p q Ψ (a, a) := Submodule.coe_sum _ _ _
  rw [show ∑ a : I, reductionCurr p q Ψ (a, a) = hookClass p q Ψ J from (map_sum _ _ _).symm, ← VertexAlgHom.map_prod]
  -- both sides are classes of vectors of the complex
  let c := (hookMatter p q Ψ).cohomologyClass ∅
  let y : ((hookMatter p q Ψ).cocycleSubalgebra ∅).carrier := ⟨toComplex p q Ψ v.1, toComplex_mem_cocycles v.2⟩
  let z : ((hookMatter p q Ψ).cocycleSubalgebra ∅).carrier :=
    ⟨toComplex p q Ψ (prod (𝕜 := K) 0 J.1 v.1), toComplex_mem_cocycles ((hookClosed p q Ψ).prod_mem' 0 J.2 v.2)⟩
  change (2 : K) • prod (𝕜 := K) 1 (c ⟨hookStress p q Ψ, hookStress_mem p q h0⟩) (c y) = (w : K) • c y + _ • c z
  rw [← c.map_prod, ← map_smul c, ← map_smul c, ← map_smul c, ← map_add c]
  refine congrArg c (Subtype.ext ((two_hookStress_one p q h0 v.1).trans ?_))
  rw [hx, ← hJ, map_add, map_smul, map_smul]
  rfl

/-- **A vector of the coset of the conformal weight `w` satisfies `T₍₁₎v = wv`**, for `Ψ ≠ 0, 1`. The weights are
counted in units of `1/2`, so `v` belongs to the space with the number `2w`. -/
theorem hookField_one_of_mem_wtSpace (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1) {w : ℕ} {v : NegAlgebra p q Ψ}
    (hv : v ∈ (hookCoset p q Ψ).carrier) (hw : v ∈ (hookWeight p q Ψ).wtSpace (2 * w)) :
    prod (𝕜 := K) 1 (hookField p q Ψ 1) v = (w : K) • v := by
  have : CharZero K := algebraRat.charZero K
  set x := hookClass p q Ψ ⟨v, hv.1⟩ with hx
  have hc : x ∈ (reductionCoset p q Ψ).carrier := (cosetClass p q Ψ ⟨v, hv⟩).2
  have h2 := two_reductionStress_one p q h0 (w := 2 * w) (x := x) (by
    change representative p q Ψ x ∈ (hookWeight p q Ψ).wtSpace (2 * w)
    rw [hx, representative_hookClass]
    exact hw)
  -- the currents of `𝔤𝔩(M|L)` and their Sugawara vector do not contribute
  have hJ : prod (𝕜 := K) 0 (∑ a : I, reductionCurr p q Ψ (a, a)) x = 0 := by
    rw [Cohomology.prod_sum_left]
    exact Finset.sum_eq_zero fun a _ => mem_commutant.mp hc (a, a) 0
  have hΩ : prod (𝕜 := K) 1 ((reductionCurrents p q Ψ).Ω (levelInverse p (sub_ne_zero.mpr h1))) x = 0 := by
    rw [← lift_glStress_reductionCurr p q h1]
    exact (mem_commutant_iff_lift (reductionCurr_hasOPE p q Ψ)).mp hc _ 1
  rw [hJ, smul_zero, add_zero, Nat.cast_mul, Nat.cast_ofNat, mul_smul] at h2
  have h3 : hookClass p q Ψ (prod (𝕜 := K) 1 ⟨hookField p q Ψ 1, (hookField_mem p q h0 h1 1).1⟩ ⟨v, hv.1⟩) =
      hookClass p q Ψ ((w : K) • ⟨v, hv.1⟩) := by
    rw [map_smul, VertexAlgHom.map_prod, show hookClass p q Ψ ⟨hookField p q Ψ 1, _⟩ = _ from
      cosetClass_hookField_one p q h0 h1, map_sub, LinearMap.sub_apply, hΩ, sub_zero]
    exact smul_right_injective _ (two_ne_zero (α := K)) h2
  exact congrArg Subtype.val ((hookClass_bijective p q Ψ).1 h3)

end W1Infinity.BRST.Hook
