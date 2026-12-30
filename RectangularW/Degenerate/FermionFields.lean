module

public import RectangularW.Degenerate.Fusion
public import RectangularW.FreeFermions
public import VertexAlgebraTools.Modules.SuperModules

import RectangularW.Degenerate.IrreducibleSpin
import VertexAlgebraTools.Modules.ModesOfProducts
import VertexAlgebraTools.Correlators.SimplePoles
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Free fermions as degenerate fields with matrix indices

Let `ψ^a_j`, `χ_{b,j}` be free fields with at least two matrix indices `a, b ∈ I` and finitely many copies `j`, as in
`RectangularW.FreeFermions`: fermions, or symplectic bosons, with `χ_{b,j}(x) ψ^a_j(x') ~ δ_{ab}/(x - x')`. The
bilinears `ε₃ˢ ∑ⱼ ψ^a_j ∂ˢχ_{b,j}` have the operator products of the generators of `W_{1+∞}` with matrix coefficients at
`ε₁ = 0`, where `ε₃c` is the number of the copies of fermions minus the number of the copies of symplectic bosons. So
the space of all states of the free fields, even and odd, is a module of this algebra (`freeFieldModule`).

**The fields `ψ` and `χ` are degenerate fields**, operators from this module to itself with the commutators of
`RectangularW.Degenerate.Lines`. At `ε₁ = 0` one has `ε₂ = -ε₃`, and the matrices of the two kinds are `X^{ab} = E_ba`
for the first kind, with the mass `ε₃`, and `X^{ab} = -E_ab` for the second kind, with the mass `ε₂`.

* `isInsertion_chi_leftEnd`, `isInsertion_psi_rightEnd`: `χ` is a field `φ⁻` of the second kind, and `ψ` is a field `φ⁺`
  of the second kind.
* `isInsertion_psi_leftEnd`, `isInsertion_chi_rightEnd`: `ψ` is also a field `φ⁻` of the first kind, and `χ` is a field
  `φ⁺` of the first kind.

**Their product is in the channel of the vacuum.** The exponents `λ = ε₁ε₃c/e` of both kinds are zero, and

`χ_{a,j}(x) ψ^b_j(x') = (x - x')⁻¹ (δ_{ab} + O(x - x'))`.

This is `isVacuumChannel_chi_psi` with `fusion_chi_psi`, in the terms of `VertexAlgebraTools.Series.VacuumChannel`. For
the product `ψ^a_j(x) χ_{b,j}(x')` the same holds, for symplectic bosons with the opposite sign
(`isVacuumChannel_psi_chi`, `fusion_psi_chi`).

So `χ` and `ψ` are a pair of degenerate fields of the second kind for every copy `j`, and `ψ` and `χ` are a pair of the
first kind for every copy of fermions, in the sense of `RectangularW.Degenerate.Fusion` (`isDegeneratePair_chi_psi`,
`isDegeneratePair_psi_chi`). Since `λ = 0`, the theorem `fusion_eq_miuraField` for such pairs says nothing about the
terms `O(x - x')`: the number `λ(λ-1)⋯(λ-d+1)` in it is zero for `d ≥ 1`.

`fermionModule` is the case of `N` copies of free fermions, with `ε₃c = N`.

*Proof.* Let `J^{ab} = ∑ⱼ ψ^a_j χ_{b,j}` and `V^{ab} = ∑ⱼ ψ^a_j ∂χ_{b,j}`. By the theorem of Wick
`J^{ab}₍₀₎ψ^f = δ_{fb}ψ^a`, `J^{ab}₍₀₎χ_f = -δ_{fa}χ_b`, `V^{ab}₍₀₎ψ^f = -δ_{fb}∂ψ^a`, `V^{ab}₍₀₎χ_f = -δ_{fa}∂χ_b`, and
the products `J^{ab}₍ₙ₎` with `n > 0` vanish. The commutator formula gives the commutators with the fields. At `ε₁ = 0`
the operators `𝓔^{ab}` are the zero modes `ε₃V^{ab}₍₀₎`, and `P₍₀₎` is their sum over `a = b`. The statements on the
product hold for all pairs of fields of a vertex superalgebra with a simple pole and a number as residue
(`isVacuumChannel_simplePole` and `fusion_simplePole` in `VertexAlgebraTools.Correlators.SimplePoles`).
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra LinearOPE Filter

/-! ### The matrices at `ε₁ = 0` -/

section Matrices

variable {R I : Type*} [CommRing R] [DecidableEq I]

/-- The matrix elements of the matrices of the first kind without a multiple of the identity: `(E_ba)_{fg}`. -/
private theorem kindData_true_zero_apply (a b f g : I) : kindData true (0 : R) a b f g = dl R f b * dl R g a := by
  rw [kindData, kindMatrix, ite_eq_left rfl, zero_mul, zero_smul, add_zero, Matrix.single_apply, dl_comm f, dl_comm g,
    dl, dl]
  by_cases h : b = f <;> by_cases h' : a = g <;> simp [h, h']

/-- The matrix elements of the matrices of the second kind: `-(E_ab)_{fg}`. -/
private theorem kindData_false_zero_apply (a b f g : I) : kindData false (0 : R) a b f g = -(dl R f a * dl R g b) := by
  rw [kindData, kindMatrix, ite_eq_right Bool.false_ne_true, zero_mul, zero_smul, add_zero, Matrix.neg_apply,
    Matrix.single_apply, dl_comm f, dl_comm g, dl, dl]
  by_cases h : a = f <;> by_cases h' : b = g <;> simp [h, h']

variable [Fintype I]

/-- The sum over the diagonal of the matrices of the first kind. -/
private theorem trace_true (f g : I) : (-1 : R) * ∑ a, kindData true (0 : R) a a f g = -dl R f g := by
  have e := sum_dl_smul (R := R) f fun a => dl R g a
  simp only [smul_eq_mul] at e
  simp only [kindData_true_zero_apply, e, neg_one_mul, dl_comm g f]

/-- The sum over the diagonal of the matrices of the second kind. -/
private theorem trace_false (f g : I) : (1 : R) * ∑ a, kindData false (0 : R) a a f g = -dl R f g := by
  have e := sum_dl_smul (R := R) f fun a => dl R g a
  simp only [smul_eq_mul] at e
  simp only [kindData_false_zero_apply, Finset.sum_neg_distrib, e, one_mul, dl_comm g f]

end Matrices

variable {R W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W]
  {I J : Type*} [DecidableEq I] [DecidableEq J] [Fintype J] {q : J → Parity} {φ : (I × J) ⊕ (I × J) → W}
  (h : HasOPE (pairOPE R fun x : I × J => q x.2) φ)

section Bilinears

include h

/-- The products of the current `∑ⱼ ψ^a_j χ_{b,j}` with `ψ^f_i`. -/
private theorem zero_psi (a b f : I) (i : J) (n : ℕ) :
    prod (𝕜 := R) (n : ℤ) (pairField R φ 0 a b) (φ (.inr (f, i))) =
      if n = 0 then dl R f b • φ (.inr (a, i)) else 0 := by
  have h1 : ∀ j, prod (𝕜 := R) (n : ℤ) (prod (𝕜 := R) (-1) (φ (.inr (a, j))) (φ (.inl (b, j)))) (φ (.inr (f, i))) =
      if n = 0 ∧ (b, j) = (f, i) then φ (.inr (a, j)) else 0 := fun j => bilinear_y h ((a, j), (b, j)) (f, i) n
  rw [pairField, map_sum, LinearMap.sum_apply]
  simp only [Function.iterate_zero, id_eq, h1]
  rw [Finset.sum_eq_single i (fun j _ hj => ite_eq_right (by simp [hj])) (fun hi => absurd (Finset.mem_univ i) hi)]
  by_cases hn : n = 0 <;> by_cases hb : b = f <;> simp [hn, hb, dl, eq_comm]

/-- The products of the current `∑ⱼ ψ^a_j χ_{b,j}` with `χ_{f,i}`. -/
private theorem zero_chi (a b f : I) (i : J) (n : ℕ) :
    prod (𝕜 := R) (n : ℤ) (pairField R φ 0 a b) (φ (.inl (f, i))) =
      if n = 0 then -dl R f a • φ (.inl (b, i)) else 0 := by
  have h1 : ∀ j, prod (𝕜 := R) (n : ℤ) (prod (𝕜 := R) (-1) (φ (.inr (a, j))) (φ (.inl (b, j)))) (φ (.inl (f, i))) =
      if n = 0 ∧ (a, j) = (f, i) then -φ (.inl (b, j)) else 0 := fun j => by
    have h2 := bilinear_x h ((a, j), (b, j)) (f, i) n
    rwa [Parity.add_self, Parity.koszulSign_even_left, neg_one_smul] at h2
  rw [pairField, map_sum, LinearMap.sum_apply]
  simp only [Function.iterate_zero, id_eq, h1]
  rw [Finset.sum_eq_single i (fun j _ hj => ite_eq_right (by simp [hj])) (fun hi => absurd (Finset.mem_univ i) hi)]
  by_cases hn : n = 0 <;> by_cases hb : a = f <;> simp [hn, hb, dl, eq_comm]

/-- The operator `V^{ab}₍₀₎`, `V^{ab} = ∑ⱼ ψ^a_j ∂χ_{b,j}`, on `ψ^f_i`. -/
private theorem one_psi (a b f : I) (i : J) : prod (𝕜 := R) 0 (pairField R φ 1 a b) (φ (.inr (f, i))) =
    -dl R f b • T (𝕜 := R) (φ (.inr (a, i))) := by
  have h1 : ∀ (j : J) (k : ℕ), prod (𝕜 := R) (0 + (k : ℤ)) (T (𝕜 := R) (φ (.inl (b, j)))) (φ (.inr (f, i))) =
      (if k = 1 ∧ j = i then -dl R f b else 0) • vac (𝕜 := R) := fun j k => by
    rw [zero_add, prod_T_left]
    rcases k with _ | k
    · simp
    · rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by push_cast; ring, pair_xy h, dl_comm]
      by_cases hk : k = 0 <;> by_cases hb : b = f <;> simp [hk, hb, dl]
  have h2 : ∀ j, prod (𝕜 := R) 0 (prod (𝕜 := R) (-1) (φ (.inr (a, j))) (T (𝕜 := R) (φ (.inl (b, j)))))
      (φ (.inr (f, i))) = if j = i then -dl R f b • T (𝕜 := R) (φ (.inr (a, i))) else 0 := fun j => by
    rw [borcherds_normal_order (𝕜 := R) _ _ (h.homog (.inr (a, j))) (isHomog_T (h.homog (.inl (b, j)))),
      finiteSum_eq_single 1 fun k hk => by
        rw [h1, ite_eq_right (by tauto), pair_yy h, zero_smul, map_zero, map_zero, smul_zero, add_zero],
      h1, pair_yy h, map_zero, smul_zero, add_zero, map_smul, show (-1 - ((1 : ℕ) : ℤ)) = -2 by norm_num,
      prod_neg_two_vac]
    by_cases hj : j = i <;> simp [hj]
  rw [pairField, map_sum, LinearMap.sum_apply]
  simp only [Function.iterate_one, h2, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The operator `V^{ab}₍₀₎`, `V^{ab} = ∑ⱼ ψ^a_j ∂χ_{b,j}`, on `χ_{f,i}`. -/
private theorem one_chi (a b f : I) (i : J) : prod (𝕜 := R) 0 (pairField R φ 1 a b) (φ (.inl (f, i))) =
    -dl R f a • T (𝕜 := R) (φ (.inl (b, i))) := by
  have h1 : ∀ (j : J) (k : ℕ), prod (𝕜 := R) (0 + (k : ℤ)) (T (𝕜 := R) (φ (.inl (b, j)))) (φ (.inl (f, i))) = 0 :=
    fun j k => by
      rw [zero_add, prod_T_left]
      rcases k with _ | k
      · simp
      · rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by push_cast; ring, pair_xx h, smul_zero]
  have h2 : ∀ j, prod (𝕜 := R) 0 (prod (𝕜 := R) (-1) (φ (.inr (a, j))) (T (𝕜 := R) (φ (.inl (b, j)))))
      (φ (.inl (f, i))) = if j = i then -dl R f a • T (𝕜 := R) (φ (.inl (b, i))) else 0 := fun j => by
    rw [borcherds_normal_order (𝕜 := R) _ _ (h.homog (.inr (a, j))) (isHomog_T (h.homog (.inl (b, j)))),
      finiteSum_eq_single 0 fun k hk => by
        rw [h1, pair_yx h, ite_eq_right (by tauto), map_zero, map_zero, smul_zero, add_zero],
      h1, map_zero, zero_add, pair_yx h, dl_comm]
    by_cases hj : j = i
    · subst hj
      by_cases had : a = f
      · have h3 : Parity.koszulSign R (q j) (q j) * sgn R (q j) = 1 := by rw [← sgn_eq, sgn_mul_self]
        simp [had, smul_smul, pairOPE, h3, prod_vac_neg_one]
      · simp [had, dl_ne]
    · simp [hj]
  rw [pairField, map_sum, LinearMap.sum_apply]
  simp only [Function.iterate_one, h2, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end Bilinears

/-! ### The free fields as a module -/

section FreeModule

variable [Fintype I] [Nontrivial I] {ε₃ c : R} (hc : ε₃ * c = (oddCount q : R) - evenCount q)

/-- **The space of the free fields as a module** of `W_{1+∞}` with matrix coefficients at `ε₁ = 0`. -/
@[reducible] def freeFieldModule : VertexModule R (MatW1Inf I R 0 ε₃ c) W :=
  (VertexSuperModule.ofHom ((evenPart R W).valHom.comp (freeFieldHom h hc))).toVertexModule

/-- The generators act on the free fields by the modes of the bilinears `ε₃ˢ ∑ⱼ ψ^a_j ∂ˢχ_{b,j}`. -/
theorem freeFieldModule_act_gen (n : ℤ) (s : ℕ) (a b : I) (v : W) :
    (freeFieldModule h hc).act n (MatW1Inf.gen 0 ε₃ c s a b) v = ε₃ ^ s • prod (𝕜 := R) n (pairField R φ s a b) v := by
  change prod (𝕜 := R) n (freeFieldHom h hc (MatW1Inf.gen 0 ε₃ c s a b)).1 v = _
  rw [freeFieldHom_gen, map_smul, LinearMap.smul_apply]

/-- The operators `𝓔^{ab}` on the free fields are the zero modes of `ε₃ ∑ⱼ ψ^a_j ∂χ_{b,j}`. -/
private theorem chargeOp_free (a b : I) (v : W) :
    letI := freeFieldModule h hc
    MatW1Inf.chargeOp 0 ε₃ c W a b v = ε₃ • prod (𝕜 := R) 0 (pairField R φ 1 a b) v := by
  let := freeFieldModule h hc
  have h1 := freeFieldModule_act_gen h hc 0 1 a b v
  rw [pow_one] at h1
  rw [MatW1Inf.chargeOp, zero_smul, sub_zero]
  exact h1

/-- The operator `P₍₀₎` on the free fields. -/
private theorem act_preStress_free (v : W) :
    (freeFieldModule h hc).act 0 (MatW1Inf.preStress (I := I) 0 ε₃ c) v =
      ε₃ • ∑ a, prod (𝕜 := R) 0 (pairField R φ 1 a a) v := by
  let := freeFieldModule h hc
  have h1 := fun a => freeFieldModule_act_gen h hc 0 1 a a v
  simp only [pow_one] at h1
  rw [MatW1Inf.preStress, mul_zero, zero_smul, sub_zero, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    act_zero_T, smul_zero, add_zero, map_sum, LinearMap.sum_apply, Finset.sum_congr rfl fun a _ => h1 a,
    Finset.smul_sum]

end FreeModule

/-! ### Fields on which the bilinears act by matrices -/

section Primary

variable {A : I → W} {p : Parity} (hA : ∀ f, proj (𝕜 := R) p (A f) = A f) [Fintype I] {Y : I → I → Matrix I I R} {y : R}
  (h0 : ∀ (a b f : I) (n : ℕ), prod (𝕜 := R) (n : ℤ) (pairField R φ 0 a b) (A f) =
    if n = 0 then ∑ g, Y a b f g • A g else 0)
  (h1 : ∀ a b f, prod (𝕜 := R) 0 (pairField R φ 1 a b) (A f) = y • ∑ g, Y a b f g • T (𝕜 := R) (A g))

include h hA h0 in
/-- The commutators with the modes of the currents. -/
private theorem comm_zero (a b f : I) (n m : ℤ) (v : W) :
    prod (𝕜 := R) n (pairField R φ 0 a b) (prod (𝕜 := R) m (A f) v) =
      prod (𝕜 := R) m (A f) (prod (𝕜 := R) n (pairField R φ 0 a b) v) +
        ∑ g, Y a b f g • prod (𝕜 := R) (m + n) (A g) v := by
  have h2 := borcherds_comm (𝕜 := R) v n m (pairField_even h 0 a b) (hA f)
  rw [finiteSum_eq_single 0 fun k hk => by
      rw [h0, ite_eq_right hk, map_zero, LinearMap.zero_apply, smul_zero],
    h0, ite_eq_left rfl, genChoose_zero_right, one_smul, Parity.koszulSign_even_left, one_smul, Nat.cast_zero, sub_zero,
    add_comm n m, sub_eq_iff_eq_add'] at h2
  rw [h2]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]

include h hA h1 in
/-- The commutators with the zero modes of `∑ⱼ ψ^a_j ∂χ_{b,j}`. -/
private theorem comm_one (a b f : I) (m : ℤ) (v : W) :
    prod (𝕜 := R) 0 (pairField R φ 1 a b) (prod (𝕜 := R) m (A f) v) =
      prod (𝕜 := R) m (A f) (prod (𝕜 := R) 0 (pairField R φ 1 a b) v) -
        (y * m) • ∑ g, Y a b f g • prod (𝕜 := R) (m - 1) (A g) v := by
  rw [prod_zero_deriv (𝕜 := R) _ _ (pairField_even h 1 a b) (hA f), h1, Parity.koszulSign_even_left, one_smul]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, prod_T_left, Finset.smul_sum]
  refine (add_comm _ _).trans (Eq.trans ?_ (sub_eq_add_neg _ _).symm)
  rw [← Finset.sum_neg_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun g _ => by module)

variable [Nontrivial I] {ε₃ c : R} (hc : ε₃ * c = (oddCount q : R) - evenCount q)
  (hY : ∀ f g, y * ∑ a, Y a a f g = -dl R f g)

include hA h1 hY in
/-- The commutator with the operator `P₍₀₎` on the free fields. -/
private theorem comm_preStress (f : I) (m : ℤ) (v : W) :
    (freeFieldModule h hc).act 0 (MatW1Inf.preStress (I := I) 0 ε₃ c) (prod (𝕜 := R) m (A f) v) =
      prod (𝕜 := R) m (A f) ((freeFieldModule h hc).act 0 (MatW1Inf.preStress (I := I) 0 ε₃ c) v) +
        (ε₃ * m) • prod (𝕜 := R) (m - 1) (A f) v := by
  have h2 : ∑ a, ∑ g, (y * Y a a f g) • prod (𝕜 := R) (m - 1) (A g) v = -prod (𝕜 := R) (m - 1) (A f) v := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Finset.mul_sum, hY, neg_smul, Finset.sum_neg_distrib, sum_dl_smul]
  rw [act_preStress_free, act_preStress_free]
  simp only [comm_one h hA h1, Finset.sum_sub_distrib, map_smul, map_sum, smul_sub]
  have h3 : ∑ a, (y * m) • ∑ g, Y a a f g • prod (𝕜 := R) (m - 1) (A g) v =
      (m : R) • ∑ a, ∑ g, (y * Y a a f g) • prod (𝕜 := R) (m - 1) (A g) v := by
    simp only [Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun g _ => by congr 1; ring
  rw [h3, h2]
  module

include hA h0 h1 hY in
/-- **Fields that end from the left.** -/
private theorem isInsertion_leftEnd_primary (k : ℤ) :
    letI := freeFieldModule h hc
    IsInsertion (MatW1Inf.chargeCoproduct 0) (MatW1Inf.modeOperators (I := I) 0 ε₃ c W)
      (MatW1Inf.modeOperators 0 ε₃ c W) (leftEnd (-ε₃) (-(ε₃ * y)) (k : R) Y)
        (fieldOp fun x => prod (𝕜 := R) (-1 - k - x.2) (A x.1)) := by
  let := freeFieldModule h hc
  refine isInsertion_leftEnd_iff.mpr ⟨fun a b n f i v => ?_, fun f i v => ?_, fun a b hab f i v =>
    Eventually.of_forall fun N => ?_⟩
  · have e : ∀ u : W, MatW1Inf.modeJ 0 ε₃ c W a b n u = prod (𝕜 := R) n (pairField R φ 0 a b) u := fun u =>
      (freeFieldModule_act_gen h hc n 0 a b u).trans (by rw [pow_zero, one_smul])
    dsimp only
    rw [e, e, comm_zero h hA h0, show -1 - k - (i - n) = -1 - k - i + n by ring]
  · refine (comm_preStress h hA h1 hc hY f _ v).trans (congrArg _ ?_)
    rw [show -1 - k - (i + 1) = -1 - k - i - 1 by ring]
    push_cast
    congr 1
    ring
  · dsimp only
    rw [chargeOp_free, chargeOp_free, comm_one h hA h1, zero_smul, add_zero, smul_sub, map_smul, smul_smul,
      show -1 - k - (i + 1) = -1 - k - i - 1 by ring]
    push_cast
    congr 2
    ring

include hA h0 h1 hY in
/-- **Fields that end from the right.** -/
private theorem isInsertion_rightEnd_primary {X : I → I → Matrix I I R} (hX : ∀ a b f g, X a b g f = -Y a b f g)
    (k : ℤ) :
    letI := freeFieldModule h hc
    IsInsertion (MatW1Inf.chargeCoproduct 0) (MatW1Inf.modeOperators (I := I) 0 ε₃ c W)
      (MatW1Inf.modeOperators 0 ε₃ c W) (rightEnd (-ε₃) (ε₃ * y) (k : R) X)
        (fieldOp fun x => prod (𝕜 := R) (-1 - k - x.2) (A x.1)) := by
  let := freeFieldModule h hc
  refine isInsertion_rightEnd_iff.mpr ⟨fun a b n f i v => ?_, fun f i v => ?_, fun a b hab f i v =>
    Eventually.of_forall fun N => ?_⟩
  · have e : ∀ u : W, MatW1Inf.modeJ 0 ε₃ c W a b n u = prod (𝕜 := R) n (pairField R φ 0 a b) u := fun u =>
      (freeFieldModule_act_gen h hc n 0 a b u).trans (by rw [pow_zero, one_smul])
    dsimp only
    rw [e, e, comm_zero h hA h0, show -1 - k - (i - n) = -1 - k - i + n by ring]
    simp only [hX, neg_smul, Finset.sum_neg_distrib, sub_neg_eq_add]
  · refine (comm_preStress h hA h1 hc hY f _ v).trans (congrArg _ ?_)
    rw [show -1 - k - (i + 1) = -1 - k - i - 1 by ring]
    push_cast
    congr 1
    ring
  · dsimp only
    rw [chargeOp_free, chargeOp_free, comm_one h hA h1, zero_smul, add_zero, smul_sub, map_smul, smul_smul,
      show -1 - k - (i + 1) = -1 - k - i - 1 by ring]
    simp only [hX, neg_smul, Finset.sum_neg_distrib, smul_neg]
    push_cast
    congr 1
    rw [← neg_smul]
    congr 1
    ring

end Primary

/-! ### The free fields as degenerate fields -/

section Fields

variable (R) in
/-- The fields `A_f(x)` of a family of vectors of a vertex superalgebra, as series `x^k ∑ᵢ A_{f,i} xⁱ`: the coefficient
`A_{f,i}` is the mode `(A_f)₍₋₁₋ₖ₋ᵢ₎`. -/
def fieldCoeff (k : ℤ) (A : I → W) (x : I × ℤ) : W →ₗ[R] W := prod (𝕜 := R) (-1 - k - x.2) (A x.1)

variable [Fintype I] (j : J)

include h

/-- The bilinears act on `ψ` by the matrices of the first kind. -/
private theorem zero_psi_matrix (a b f : I) (n : ℕ) :
    prod (𝕜 := R) (n : ℤ) (pairField R φ 0 a b) (φ (.inr (f, j))) =
      if n = 0 then ∑ g, kindData true (0 : R) a b f g • φ (.inr (g, j)) else 0 := by
  simp only [zero_psi h, sum_kindData_true, zero_mul, zero_smul, add_zero]

/-- The operators `V^{ab}₍₀₎` act on `ψ` by the matrices of the first kind and the derivative. -/
private theorem one_psi_matrix (a b f : I) : prod (𝕜 := R) 0 (pairField R φ 1 a b) (φ (.inr (f, j))) =
    (-1 : R) • ∑ g, kindData true (0 : R) a b f g • T (𝕜 := R) (φ (.inr (g, j))) := by
  simp only [one_psi h, sum_kindData_true, zero_mul, zero_smul, add_zero, neg_smul, one_smul]

/-- The bilinears act on `χ` by the matrices of the second kind. -/
private theorem zero_chi_matrix (a b f : I) (n : ℕ) :
    prod (𝕜 := R) (n : ℤ) (pairField R φ 0 a b) (φ (.inl (f, j))) =
      if n = 0 then ∑ g, kindData false (0 : R) a b f g • φ (.inl (g, j)) else 0 := by
  simp only [zero_chi h, sum_kindData_false, zero_mul, zero_smul, add_zero, neg_smul]

/-- The operators `V^{ab}₍₀₎` act on `χ` by the matrices of the second kind and the derivative. -/
private theorem one_chi_matrix (a b f : I) : prod (𝕜 := R) 0 (pairField R φ 1 a b) (φ (.inl (f, j))) =
    (1 : R) • ∑ g, kindData false (0 : R) a b f g • T (𝕜 := R) (φ (.inl (g, j))) := by
  simp only [one_chi h, sum_kindData_false, zero_mul, zero_smul, add_zero, neg_smul, one_smul]

variable [Nontrivial I] {ε₃ c : R} (hc : ε₃ * c = (oddCount q : R) - evenCount q)

/-- **The field `χ` ends from the left**, with the matrices `X^{ab} = -E_ab` and the mass `ε₂ = -ε₃` of the second kind.
Here `χ_{f,j}(x) = x^k ∑ᵢ χ_{f,j,i} xⁱ` with any integer `k`. -/
theorem isInsertion_chi_leftEnd (k : ℤ) :
    letI := freeFieldModule h hc
    IsInsertion (MatW1Inf.chargeCoproduct 0) (MatW1Inf.modeOperators (I := I) 0 ε₃ c W)
      (MatW1Inf.modeOperators 0 ε₃ c W) (leftEnd (-ε₃) (-ε₃) (k : R) (kindData false 0))
        (fieldOp (fieldCoeff R k fun f => φ (.inl (f, j)))) := by
  have h1 := isInsertion_leftEnd_primary (p := q j) h (fun f => h.homog (.inl (f, j))) (zero_chi_matrix h j)
    (one_chi_matrix h j) hc trace_false k
  rwa [mul_one] at h1

/-- **The field `ψ` ends from the right**, with the matrices `X^{ab} = -E_ab` and the mass `ε₂ = -ε₃` of the second
kind. -/
theorem isInsertion_psi_rightEnd (k : ℤ) :
    letI := freeFieldModule h hc
    IsInsertion (MatW1Inf.chargeCoproduct 0) (MatW1Inf.modeOperators (I := I) 0 ε₃ c W)
      (MatW1Inf.modeOperators 0 ε₃ c W) (rightEnd (-ε₃) (-ε₃) (k : R) (kindData false 0))
        (fieldOp (fieldCoeff R k fun f => φ (.inr (f, j)))) := by
  have h1 := isInsertion_rightEnd_primary (p := q j) h (fun f => h.homog (.inr (f, j))) (zero_psi_matrix h j)
    (one_psi_matrix h j) hc trace_true (X := kindData false 0) (fun a b f g => by
      rw [kindData_false_zero_apply, kindData_true_zero_apply, mul_comm]) k
  rwa [mul_neg_one] at h1

/-- **The field `ψ` ends from the left**, with the matrices `X^{ab} = E_ba` and the mass `ε₃` of the first kind. -/
theorem isInsertion_psi_leftEnd (k : ℤ) :
    letI := freeFieldModule h hc
    IsInsertion (MatW1Inf.chargeCoproduct 0) (MatW1Inf.modeOperators (I := I) 0 ε₃ c W)
      (MatW1Inf.modeOperators 0 ε₃ c W) (leftEnd (-ε₃) ε₃ (k : R) (kindData true 0))
        (fieldOp (fieldCoeff R k fun f => φ (.inr (f, j)))) := by
  have h1 := isInsertion_leftEnd_primary (p := q j) h (fun f => h.homog (.inr (f, j))) (zero_psi_matrix h j)
    (one_psi_matrix h j) hc trace_true k
  rwa [mul_neg_one, neg_neg] at h1

/-- **The field `χ` ends from the right**, with the matrices `X^{ab} = E_ba` and the mass `ε₃` of the first kind. -/
theorem isInsertion_chi_rightEnd (k : ℤ) :
    letI := freeFieldModule h hc
    IsInsertion (MatW1Inf.chargeCoproduct 0) (MatW1Inf.modeOperators (I := I) 0 ε₃ c W)
      (MatW1Inf.modeOperators 0 ε₃ c W) (rightEnd (-ε₃) ε₃ (k : R) (kindData true 0))
        (fieldOp (fieldCoeff R k fun f => φ (.inl (f, j)))) := by
  have h1 := isInsertion_rightEnd_primary (p := q j) h (fun f => h.homog (.inl (f, j))) (zero_chi_matrix h j)
    (one_chi_matrix h j) hc trace_false (X := kindData true 0) (fun a b f g => by
      rw [kindData_false_zero_apply, kindData_true_zero_apply, neg_neg, mul_comm]) k
  rwa [mul_one] at h1

end Fields

/-! ### The products of the fields -/

section Products

omit [Fintype J]

include h

/-- The poles of the product `χ_{a,j}(x) ψ^b_j(x')`. -/
private theorem chi_psi_pole (a b : I) (j : J) (n : ℕ) : prod (𝕜 := R) (n : ℤ) (φ (.inl (a, j))) (φ (.inr (b, j))) =
    if n = 0 then dl R a b • vac (𝕜 := R) else 0 := by
  rw [pair_xy h]
  by_cases hn : n = 0 <;> by_cases hab : a = b <;> simp [hn, hab, dl]

/-- The poles of the product `ψ^a_j(x) χ_{b,j}(x')`. -/
private theorem psi_chi_pole (a b : I) (j : J) (n : ℕ) : prod (𝕜 := R) (n : ℤ) (φ (.inr (a, j))) (φ (.inl (b, j))) =
    if n = 0 then (-sgn R (q j) * dl R a b) • vac (𝕜 := R) else 0 := by
  rw [pair_yx h]
  by_cases hn : n = 0 <;> by_cases hab : a = b <;> simp [hn, hab, dl]

variable (a b : I) (j : J) (k : ℤ)

/-- **The product `χ_{a,j}(x) ψ^b_j(x')` of the degenerate fields of the second kind is in the channel of the vacuum.**
The fields are written with the powers `x^k` and `x'^(-1-k)`, for any integer `k`. -/
theorem isVacuumChannel_chi_psi : IsVacuumChannel (fun m => fieldCoeff R k (fun f => φ (.inl (f, j))) (a, m))
    (fun n => fieldCoeff R (-1 - k) (fun f => φ (.inr (f, j))) (b, n)) (1 : R) :=
  isVacuumChannel_simplePole (h.homog (.inl (a, j))) (h.homog (.inr (b, j))) (chi_psi_pole h a b j) k

/-- **The leading term is the identity**: `χ_{a,j}(x) ψ^b_j(x') = (x - x')⁻¹ (δ_{ab} + O(x - x'))`. -/
theorem fusion_chi_psi (κ : R) (m : ℤ) : fusion (isVacuumChannel_chi_psi h a b j k) κ (m, 0) =
    if m = 0 then dl R a b • LinearMap.id else 0 :=
  fusion_simplePole (h.homog (.inl (a, j))) (h.homog (.inr (b, j))) (chi_psi_pole h a b j) k κ m

/-- **The product `ψ^a_j(x) χ_{b,j}(x')` of the degenerate fields of the first kind is in the channel of the vacuum.**
-/
theorem isVacuumChannel_psi_chi : IsVacuumChannel (fun m => fieldCoeff R k (fun f => φ (.inr (f, j))) (a, m))
    (fun n => fieldCoeff R (-1 - k) (fun f => φ (.inl (f, j))) (b, n)) (1 : R) :=
  isVacuumChannel_simplePole (h.homog (.inr (a, j))) (h.homog (.inl (b, j))) (psi_chi_pole h a b j) k

/-- **The leading term**: `ψ^a_j(x) χ_{b,j}(x') = (x - x')⁻¹ (±δ_{ab} + O(x - x'))` with the sign `+` for fermions and
the sign `-` for symplectic bosons. -/
theorem fusion_psi_chi (κ : R) (m : ℤ) : fusion (isVacuumChannel_psi_chi h a b j k) κ (m, 0) =
    if m = 0 then (-sgn R (q j) * dl R a b) • LinearMap.id else 0 :=
  fusion_simplePole (h.homog (.inr (a, j))) (h.homog (.inl (b, j))) (psi_chi_pole h a b j) k κ m

end Products

/-! ### Pairs of degenerate fields -/

section Pairs

open MatW1Inf

omit [Algebra ℚ R] in
/-- The exponents of both kinds are zero at `ε₁ = 0`. -/
private theorem one_add_kindExponent_zero (ε₂ ε₃ : Rˣ) (c : R) (k : Bool) : 1 + kindExponent 0 ε₂ ε₃ c k = 1 := by
  rw [kindExponent, zero_mul, add_zero]

omit [VertexSuperAlgebra R W] in
/-- The leading term of a product with the exponent `μ = 1`, in the form that belongs to an exponent `μ'` with the same
value. -/
private theorem leading_of_eq_one {A B : ℤ → W →ₗ[R] W} {μ' κ : R} (h : IsVacuumChannel A B μ') (hμ : μ' = 1)
    (h' : IsVacuumChannel A B (1 : R)) {a b : I} {i : ℤ}
    (e : fusion h' κ (i, 0) = if i = 0 then dl R a b • LinearMap.id else 0) :
    fusion h κ (i, 0) = if a = b ∧ i = 0 then LinearMap.id else 0 := by
  subst hμ
  exact e.trans (ite_dl_smul_id a b i)

variable [Fintype I] [Nontrivial I] {ε₃ : Rˣ} {c : R} (hc : (ε₃ : R) * c = (oddCount q : R) - evenCount q) (j : J)
  (k : ℤ)
include h

/-- **The fields `χ` and `ψ` are a pair of degenerate fields of the second kind**, for every copy `j` of fermions or
symplectic bosons. -/
theorem isDegeneratePair_chi_psi : letI := freeFieldModule h hc
    IsDegeneratePair (I := I) 0 (-ε₃) ε₃ c false (k : R) ((-1 - k : ℤ) : R) (fieldCoeff R k fun f => φ (.inl (f, j)))
      (fieldCoeff R (-1 - k) fun f => φ (.inr (f, j))) := by
  let := freeFieldModule h hc
  have h1 := one_add_kindExponent_zero (-ε₃) ε₃ c false
  exact
    { left := isInsertion_chi_leftEnd h j hc k
      right := isInsertion_psi_rightEnd h j hc (-1 - k)
      channel := fun f g => h1.symm ▸ isVacuumChannel_chi_psi h f g j k
      exponents := by rw [h1]; push_cast; ring
      leading := fun f g i =>
        leading_of_eq_one _ h1 (isVacuumChannel_chi_psi h f g j k) (fusion_chi_psi h f g j k _ i) }

/-- **The fields `ψ` and `χ` are a pair of degenerate fields of the first kind**, for every copy `j` of fermions. -/
theorem isDegeneratePair_psi_chi (hj : q j = Parity.odd) : letI := freeFieldModule h hc
    IsDegeneratePair (I := I) 0 (-ε₃) ε₃ c true (k : R) ((-1 - k : ℤ) : R) (fieldCoeff R k fun f => φ (.inr (f, j)))
      (fieldCoeff R (-1 - k) fun f => φ (.inl (f, j))) := by
  let := freeFieldModule h hc
  have h1 := one_add_kindExponent_zero (-ε₃) ε₃ c true
  have h2 : kindShift 0 ε₃ true = 0 := by rw [kindShift, ite_eq_left rfl, zero_mul]
  exact
    { left := by rw [h2]; exact isInsertion_psi_leftEnd h j hc k
      right := by rw [h2]; exact isInsertion_chi_rightEnd h j hc (-1 - k)
      channel := fun f g => h1.symm ▸ isVacuumChannel_psi_chi h f g j k
      exponents := by rw [h1]; push_cast; ring
      leading := fun f g i => leading_of_eq_one _ h1 (isVacuumChannel_psi_chi h f g j k) (by
        rw [fusion_psi_chi h, hj, show -sgn R Parity.odd = 1 from neg_neg 1, one_mul]) }

end Pairs

/-! ### Copies of free fermions -/

/-- **`N` copies of free fermions as a module** of `W_{1+∞}` with matrix coefficients at `ε₁ = 0` and `ε₃c = N`. The
theorems of this file apply to it, with the operator products `gen_hasOPE` of the generators. -/
@[reducible] def fermionModule [Fintype I] [Nontrivial I] {ε₃ c : R} (N : ℕ) (hc : ε₃ * c = N) :
    VertexModule R (MatW1Inf I R 0 ε₃ c) (FreePairs R fun _ : I × Fin N => Parity.odd) :=
  freeFieldModule (q := fun _ => Parity.odd) (gen_hasOPE _) (by
    rw [count_odd.1, count_odd.2, Fintype.card_fin, Nat.cast_zero, sub_zero, hc])

end RectangularW
