module

public import VertexAlgebraTools.OperatorProducts.ConformalWeights
public import VertexAlgebraTools.FreePairs.Oscillators

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Creation and annihilation operators on the free pairs

The algebra `FreePairs K p` of the free pairs `y_a, x_a`, `a ∈ I`, is a Fock space. The creation operators are the modes
`y_a₍₋ₘ₋₁₎` and `x_a₍₋ₘ₋₁₎` with `m ≥ 0`. The annihilation operators are the modes `x_a₍ₘ₎`, which remove a letter
`y_a₍₋ₘ₋₁₎`, and `y_a₍ₘ₎`, which remove a letter `x_a₍₋ₘ₋₁₎`.

* `yCre`, `xCre`, `yAnn`, `xAnn`: these four kinds of operators. `osc` is the system of the operators `y_a₍₋ₘ₋₁₎`,
  `x_a₍ₘ₎` with the copies `m = 0, 1, 2, …`, in the sense of `SignedTensors.Oscillators`.
* `zeroMode c d`: the zero mode of the bilinear `y_c x_d`, which is the action of the matrix unit `E_{cd}` of
  `𝔤𝔩(M|L)`. The field `y_a` transforms like the basis vectors (`zeroMode_y`), and `x_a` like the dual basis
  (`x_zeroMode`). `zeroMode_eq_sum` writes it as a sum of products of a creation and an annihilation operator.
* `pairInv p`: the invariant vectors, which the zero modes of all bilinears `y_c x_d` annihilate.
* `numY`: the operator that multiplies a word by the number of its letters `y`. It is the sum of the operators
  `y_a₍₋ₘ₋₁₎x_a₍ₘ₎` over `a` and `m`, and on every vector only finitely many terms are different from zero
  (`exists_numY`).
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra LinearOPE

/-! ### Invariants -/

section Invariants

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I]

variable (R) in
/-- The invariant vectors in the algebra of the pairs: they are annihilated by the zero modes of all bilinears
`y_a x_b`. -/
def pairInv (p : I → Parity) : Submodule R (FreePairs R p) :=
  ⨅ x : I × I, LinearMap.ker (prod (𝕜 := R) 0 (bilinear R (Voa.gen (pairOPE R p)) x))

/-- A vector belongs to `pairInv` if and only if the zero modes of all bilinears `y_a x_b` annihilate it. -/
theorem mem_pairInv {p : I → Parity} {v : FreePairs R p} :
    v ∈ pairInv R p ↔ ∀ x, prod (𝕜 := R) 0 (bilinear R (Voa.gen (pairOPE R p)) x) v = 0 := by
  simp [pairInv, Submodule.mem_iInf]

end Invariants

end VertexAlgebraTools

namespace VertexAlgebraTools.FreePairs

open VertexSuperAlgebra LinearOPE SignedTensors

/-! ### The operators -/

section Operators

variable (K : Type*) [CommRing K] {I : Type*} [DecidableEq I] (p : I → Parity)

/-- The commutation relations of two modes, as an identity of operators. -/
private theorem op_mul_op (g h : I ⊕ I) (m n : ℤ) : Voa.op (pairOPE K p) g m * Voa.op (pairOPE K p) h n =
    Parity.koszulSign K ((pairOPE K p).par g) ((pairOPE K p).par h) •
      (Voa.op (pairOPE K p) h n * Voa.op (pairOPE K p) g m) +
        if m + n = -1 then (pairOPE K p).simple g h • 1 else 0 := by
  refine LinearMap.ext fun v => (pair_op_op p g h m n v).trans (congrArg _ ?_)
  split_ifs
  · rfl
  · rw [zero_smul]; rfl

/-- The creation operator `y_a₍₋ₘ₋₁₎`. -/
def yCre (m : ℕ) (a : I) : Module.End K (pairOPE K p).Voa := Voa.op (pairOPE K p) (.inr a) (-(m : ℤ) - 1)

/-- The creation operator `x_a₍₋ₘ₋₁₎`. -/
def xCre (m : ℕ) (a : I) : Module.End K (pairOPE K p).Voa := Voa.op (pairOPE K p) (.inl a) (-(m : ℤ) - 1)

/-- The annihilation operator `y_a₍ₘ₎`. It removes a letter `x_a₍₋ₘ₋₁₎`. -/
def yAnn (m : ℕ) (a : I) : Module.End K (pairOPE K p).Voa := Voa.op (pairOPE K p) (.inr a) m

/-- The annihilation operator `x_a₍ₘ₎`. It removes a letter `y_a₍₋ₘ₋₁₎`. -/
def xAnn (m : ℕ) (a : I) : Module.End K (pairOPE K p).Voa := Voa.op (pairOPE K p) (.inl a) m

/-- The creation operators `y_a₍₋ₘ₋₁₎` commute up to signs. -/
theorem yCre_yCre : Supercommute K p (yCre K p) := fun i j a b => by
  refine (op_mul_op K p (.inr a) (.inr b) _ _).trans ?_
  rw [ite_eq_right (by omega), add_zero]
  rfl

/-- The annihilation operators `x_a₍ₘ₎` commute up to signs. -/
theorem xAnn_xAnn : Supercommute K p (xAnn K p) := fun i j a b => by
  refine (op_mul_op K p (.inl a) (.inl b) _ _).trans ?_
  rw [ite_eq_right (by omega), add_zero]
  rfl

/-- The two kinds of creation operators commute up to signs. -/
theorem xCre_yCre (i j : ℕ) (a b : I) :
    xCre K p i a * yCre K p j b = Parity.koszulSign K (p a) (p b) • (yCre K p j b * xCre K p i a) := by
  refine (op_mul_op K p (.inl a) (.inr b) _ _).trans ?_
  rw [ite_eq_right (by omega), add_zero]
  rfl

/-- The supercommutator of `x_a₍ᵢ₎` and `y_b₍₋ⱼ₋₁₎` is `δ_ij δ_ab`. -/
theorem xAnn_yCre (i j : ℕ) (a b : I) : xAnn K p i a * yCre K p j b =
    Parity.koszulSign K (p a) (p b) • (yCre K p j b * xAnn K p i a) + if i = j ∧ a = b then 1 else 0 := by
  refine (op_mul_op K p (.inl a) (.inr b) _ _).trans ?_
  congr 1
  have e : (i : ℤ) + (-(j : ℤ) - 1) = -1 ↔ i = j := by omega
  change (if _ then (if a = b then (1 : K) else 0) • _ else _) = _
  simp only [e, ite_and, ite_smul, one_smul, zero_smul]

/-- The creation operators `y_a₍₋ₘ₋₁₎` and the annihilation operators `x_a₍ₘ₎`, with one copy for every
`m = 0, 1, 2, …`. -/
def osc : Oscillators K p ℕ (pairOPE K p).Voa where
  y := yCre K p
  d := xAnn K p
  y_y := yCre_yCre K p
  d_d := xAnn_xAnn K p
  d_y := xAnn_yCre K p

end Operators

/-! ### The zero modes of the bilinears -/

section Zero

variable (K : Type*) [CommRing K] [Algebra ℚ K] {I : Type*} [DecidableEq I] (p : I → Parity)

/-- The zero mode of the bilinear `y_c x_d`. This is the action of the matrix unit `E_{cd}` of `𝔤𝔩(M|L)`. -/
def zeroMode (c d : I) : Module.End K (FreePairs K p) := prod (𝕜 := K) 0 (bilinear K (Voa.gen (pairOPE K p)) (c, d))

/-- The vacuum is invariant under `𝔤𝔩(M|L)`. -/
theorem zeroMode_vac (c d : I) : zeroMode K p c d (Voa.vac (pairOPE K p)) = 0 := prod_vac_nonneg 0 _ le_rfl

/-- The modes of `y_e` transform like the basis vectors: the supercommutator of `E_{cd}` and `y_e` is `δ_{ed} y_c`. -/
theorem zeroMode_y (c d : I) (n : ℤ) (e : I) : zeroMode K p c d * Voa.op (pairOPE K p) (.inr e) n =
    Parity.koszulSign K (p c + p d) (p e) • (Voa.op (pairOPE K p) (.inr e) n * zeroMode K p c d) +
      if e = d then Voa.op (pairOPE K p) (.inr c) n else 0 := by
  have hD := gen_hasOPE (pairOPE K p)
  refine LinearMap.ext fun v => ?_
  have h := prod_zero_deriv (𝕜 := K) v n (bilinear_homog hD (c, d)) (hD.homog (.inr e))
  have h1 := bilinear_y hD (c, d) e 0
  rw [Nat.cast_zero] at h1
  rw [h1] at h
  simp only [true_and, eq_comm (a := d), Voa.prod_gen] at h
  refine h.trans ((add_comm _ _).trans (congrArg _ ?_))
  split_ifs
  · exact Voa.prod_gen _ _ _ _
  · rw [map_zero]

/-- The modes of `x_e` transform like the dual basis vectors. -/
theorem x_zeroMode (c d : I) (n : ℤ) (e : I) : Voa.op (pairOPE K p) (.inl e) n * zeroMode K p c d =
    Parity.koszulSign K (p c + p d) (p e) • (zeroMode K p c d * Voa.op (pairOPE K p) (.inl e) n) +
      if e = c then Voa.op (pairOPE K p) (.inl d) n else 0 := by
  have hD := gen_hasOPE (pairOPE K p)
  refine LinearMap.ext fun v => ?_
  have h := prod_zero_deriv (𝕜 := K) v n (bilinear_homog hD (c, d)) (hD.homog (.inl e))
  have h1 := bilinear_x hD (c, d) e 0
  rw [Nat.cast_zero] at h1
  rw [h1] at h
  simp only [true_and, eq_comm (a := c), Voa.prod_gen] at h
  have hs := Parity.koszulSign_mul_self K (p c + p d) (p e)
  set k := Parity.koszulSign K (p c + p d) (p e) with hk
  have h2 : zeroMode K p c d (Voa.op (pairOPE K p) (.inl e) n v) =
      -(if e = c then k • Voa.op (pairOPE K p) (.inl d) n v else 0) +
        k • Voa.op (pairOPE K p) (.inl e) n (zeroMode K p c d v) := by
    refine h.trans (congrArg (· + _) ?_)
    split_ifs
    · rw [map_smul, LinearMap.smul_apply, neg_smul]
      exact congrArg (fun w => -(k • w)) (Voa.prod_gen _ _ _ _)
    · rw [map_zero, neg_zero]; rfl
  rw [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp, mul_apply_eq_comp, h2]
  split_ifs
  · linear_combination (norm := module) hs • Voa.op (pairOPE K p) (.inl d) n v -
      hs • Voa.op (pairOPE K p) (.inl e) n (zeroMode K p c d v)
  · rw [LinearMap.zero_apply]
    linear_combination (norm := module) -(hs • Voa.op (pairOPE K p) (.inl e) n (zeroMode K p c d v))

/-- If all modes with an index `≥ M` annihilate `v`, they also annihilate the vectors that are obtained from `v` with
annihilation operators. -/
theorem bound_op {M : ℕ} {v : FreePairs K p} (h : Voa.Bound (pairOPE K p) M v) (g : I ⊕ I) {n : ℤ} (hn : 0 ≤ n) :
    Voa.Bound (pairOPE K p) M (Voa.op (pairOPE K p) g n v) := fun a m hm => by
  have h1 := LinearMap.congr_fun (op_mul_op K p a g m n) v
  rw [ite_eq_right (by omega), add_zero] at h1
  refine h1.trans ?_
  rw [LinearMap.smul_apply, mul_apply_eq_comp, h a m hm, map_zero, smul_zero]

/-- The zero mode of `y_c x_d` is a sum of products of a creation and an annihilation operator. -/
theorem zeroMode_eq_sum {M : ℕ} {v : FreePairs K p} (h : Voa.Bound (pairOPE K p) M v) (c d : I) : zeroMode K p c d v =
    ∑ j ∈ Finset.range M, (yCre K p j c (xAnn K p j d v) +
      Parity.koszulSign K (p c) (p d) • xCre K p j d (yAnn K p j c v)) := by
  have hD := gen_hasOPE (pairOPE K p)
  have h1 := borcherds_normal_order (𝕜 := K) v 0 (hD.homog (.inr c)) (hD.homog (.inl d))
  refine h1.trans ?_
  simp only [Voa.prod_gen]
  rw [finiteSum_eq_sum_range (N := M) fun j hj => by
    rw [h _ _ (by omega), h _ _ (by omega), map_zero, map_zero, smul_zero, add_zero]]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (-1 : ℤ) - j = -(j : ℤ) - 1 by ring, zero_add, zero_sub, show (-1 : ℤ) - j = -(j : ℤ) - 1 by ring]
  rfl

end Zero

/-! ### The number of letters -/

section Number

variable (K : Type*) [CommRing K] {I : Type*} [DecidableEq I] (p : I → Parity)

/-- The change of the number of letters `y` by a mode: `y_a₍ₙ₎` with `n < 0` adds a letter, and `x_a₍ₙ₎` with `n ≥ 0`
removes one. -/
def yDeg : I ⊕ I → ℤ → ℤ
  | .inr _, n => if n < 0 then 1 else 0
  | .inl _, n => if n < 0 then 0 else -1

/-- The commutation relations are homogeneous for the number of letters `y`. -/
theorem isDegree_yDeg : ModeAlg.IsDegree K (pairOPE K p) fun g n => (yDeg g n : K) where
  lin _ _ _ _ _ h := by simp [pairOPE] at h
  const g h m n := by
    rw [LinearOPE.const, show (pairOPE K p).double g h = 0 from rfl, mul_zero, ite_self, add_zero]
    by_cases e : m + n = -1
    · have e1 : ∀ a b : I, yDeg (.inl a) m + yDeg (.inr b) n = 0 := fun a b => by
        simp only [yDeg]; split_ifs <;> omega
      have e2 : ∀ a b : I, yDeg (.inr a) m + yDeg (.inl b) n = 0 := fun a b => by
        simp only [yDeg]; split_ifs <;> omega
      rcases g with a | a <;> rcases h with b | b
      · simp [pairOPE]
      · rw [← Int.cast_add, e1, Int.cast_zero, zero_mul]
      · rw [← Int.cast_add, e2, Int.cast_zero, zero_mul]
      · simp [pairOPE]
    · rw [ite_eq_right e, mul_zero]

omit [DecidableEq I] in
/-- The number of the letters `y` of a word in creation operators is not negative. -/
theorem wordDeg_yDeg_nonneg {l : List ((I ⊕ I) × ℤ)} (hl : ∀ x ∈ l, x.2 < 0) : 0 ≤ wordDeg yDeg l := by
  refine List.sum_nonneg fun n hn => ?_
  obtain ⟨⟨e | e, m⟩, hx, rfl⟩ := List.mem_map.mp hn
  · simp only [yDeg, ite_eq_left (hl _ hx), le_refl]
  · simp only [yDeg, ite_eq_left (hl _ hx), zero_le_one]

/-- The operator that multiplies a word by the number of its letters `y_a₍₋ₘ₋₁₎`. -/
def numY : Module.End K (pairOPE K p).Voa := degOp (isDegree_yDeg K p)

/-- The vacuum has no letters. -/
theorem numY_vac : numY K p (Voa.vac (pairOPE K p)) = 0 := degOp_vac _

/-- The number of letters `y` after a mode is applied. -/
theorem numY_op (g : I ⊕ I) (n : ℤ) (v : (pairOPE K p).Voa) : numY K p (Voa.op (pairOPE K p) g n v) =
    (yDeg g n : K) • Voa.op (pairOPE K p) g n v + Voa.op (pairOPE K p) g n (numY K p v) := degOp_op _ g n v

/-- The commutator of `y_a₍₋ⱼ₋₁₎x_a₍ⱼ₎` and the mode `y_e₍ₙ₎` is `y_e₍ₙ₎` if this mode is `y_a₍₋ⱼ₋₁₎`, and zero
otherwise. -/
private theorem yCre_xAnn_mul_y (j : ℕ) (a e : I) (n : ℤ) :
    yCre K p j a * xAnn K p j a * Voa.op (pairOPE K p) (.inr e) n =
      Voa.op (pairOPE K p) (.inr e) n * (yCre K p j a * xAnn K p j a) +
        if n = -(j : ℤ) - 1 ∧ a = e then Voa.op (pairOPE K p) (.inr e) n else 0 := by
  have h1 : xAnn K p j a * Voa.op (pairOPE K p) (.inr e) n = Parity.koszulSign K (p a) (p e) •
      (Voa.op (pairOPE K p) (.inr e) n * xAnn K p j a) + if n = -(j : ℤ) - 1 ∧ a = e then 1 else 0 := by
    refine (op_mul_op K p (.inl a) (.inr e) _ _).trans ?_
    have e1 : (j : ℤ) + n = -1 ↔ n = -(j : ℤ) - 1 := by omega
    change _ + (if _ then (if a = e then (1 : K) else 0) • _ else _) = _
    simp only [e1, ite_and, ite_smul, one_smul, zero_smul]
    rfl
  have h2 : yCre K p j a * Voa.op (pairOPE K p) (.inr e) n = Parity.koszulSign K (p a) (p e) •
      (Voa.op (pairOPE K p) (.inr e) n * yCre K p j a) := by
    refine (op_mul_op K p (.inr a) (.inr e) _ _).trans ?_
    change _ + (if _ then (0 : K) • _ else _) = _
    rw [zero_smul, ite_self, add_zero]
    rfl
  rw [mul_assoc, h1, mul_add, mul_smul_comm, ← mul_assoc, h2, smul_mul_assoc, smul_smul, Parity.koszulSign_mul_self,
    one_smul, mul_assoc]
  congr 1
  split_ifs with h
  · rw [mul_one, yCre, h.1, h.2]
  · rw [mul_zero]

/-- The commutator of `y_a₍₋ⱼ₋₁₎x_a₍ⱼ₎` and the mode `x_e₍ₙ₎` is `-x_e₍ₙ₎` if this mode is `x_a₍ⱼ₎`, and zero
otherwise. -/
private theorem yCre_xAnn_mul_x (j : ℕ) (a e : I) (n : ℤ) :
    yCre K p j a * xAnn K p j a * Voa.op (pairOPE K p) (.inl e) n =
      Voa.op (pairOPE K p) (.inl e) n * (yCre K p j a * xAnn K p j a) -
        if n = j ∧ a = e then Voa.op (pairOPE K p) (.inl e) n else 0 := by
  have h1 : xAnn K p j a * Voa.op (pairOPE K p) (.inl e) n = Parity.koszulSign K (p a) (p e) •
      (Voa.op (pairOPE K p) (.inl e) n * xAnn K p j a) := by
    refine (op_mul_op K p (.inl a) (.inl e) _ _).trans ?_
    change _ + (if _ then (0 : K) • _ else _) = _
    rw [zero_smul, ite_self, add_zero]
    rfl
  have h2 : yCre K p j a * Voa.op (pairOPE K p) (.inl e) n = Parity.koszulSign K (p a) (p e) •
      (Voa.op (pairOPE K p) (.inl e) n * yCre K p j a) + if n = j ∧ a = e then (-sgn K (p a)) • 1 else 0 := by
    refine (op_mul_op K p (.inr a) (.inl e) _ _).trans ?_
    have e1 : -(j : ℤ) - 1 + n = -1 ↔ n = j := by omega
    change _ + (if _ then (if a = e then -sgn K (p a) else 0) • _ else _) = _
    simp only [e1, ite_and, ite_smul, zero_smul]
    rfl
  rw [mul_assoc, h1, mul_smul_comm, ← mul_assoc, h2, add_mul, smul_mul_assoc, smul_add, smul_smul,
    Parity.koszulSign_mul_self, one_smul, mul_assoc, sub_eq_add_neg]
  congr 1
  split_ifs with h
  · rw [smul_mul_assoc, one_mul, smul_smul, h.2, mul_neg, ← sgn_eq, sgn_mul_self, neg_one_smul, xAnn, h.1]
  · rw [zero_mul, smul_zero, neg_zero]

variable [Fintype I]

/-- **Euler's formula for the letters `y`.** For every vector `v` there is a number `N` such that `numY v` is the sum
of the vectors `y_a₍₋ⱼ₋₁₎x_a₍ⱼ₎v` over `a` and `j < M`, for all `M ≥ N`. -/
theorem exists_numY (v : (pairOPE K p).Voa) : ∃ N : ℕ, ∀ M, N ≤ M →
    numY K p v = ∑ j ∈ Finset.range M, ∑ a, yCre K p j a (xAnn K p j a v) := by
  let S : Submodule K (pairOPE K p).Voa :=
    { carrier := {v | ∃ N : ℕ, ∀ M, N ≤ M → numY K p v = ∑ j ∈ Finset.range M, ∑ a, yCre K p j a (xAnn K p j a v)}
      zero_mem' := ⟨0, fun M _ => by simp⟩
      add_mem' := by
        rintro v w ⟨N, hN⟩ ⟨N', hN'⟩
        refine ⟨max N N', fun M hM => ?_⟩
        rw [map_add, hN M (by omega), hN' M (by omega)]
        simp only [map_add, Finset.sum_add_distrib]
      smul_mem' := by
        rintro c v ⟨N, hN⟩
        refine ⟨N, fun M hM => ?_⟩
        rw [map_smul, hN M hM]
        simp only [map_smul, Finset.smul_sum] }
  have hS : S = ⊤ := by
    refine Voa.eq_top_of_mem _ ⟨0, fun M _ => ?_⟩ fun g n v hv => ?_
    · rw [numY_vac]
      exact (Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun a _ => by
        rw [xAnn, Voa.op_vac _ _ (Int.natCast_nonneg j), map_zero]).symm
    · obtain ⟨N, hN⟩ := hv
      refine ⟨max N (n.natAbs + 1), fun M hM => ?_⟩
      rw [numY_op, hN M (by omega)]
      -- the operators `y_a₍₋ⱼ₋₁₎x_a₍ⱼ₎` commute with `g₍ₙ₎` for all but one `j`
      rcases g with e | e
      · have h1 : ∀ j a, yCre K p j a (xAnn K p j a (Voa.op (pairOPE K p) (.inl e) n v)) =
            Voa.op (pairOPE K p) (.inl e) n (yCre K p j a (xAnn K p j a v)) -
              if n = j ∧ a = e then Voa.op (pairOPE K p) (.inl e) n v else 0 := fun j a => by
          refine (LinearMap.congr_fun (yCre_xAnn_mul_x K p j a e n) v).trans ?_
          rw [LinearMap.sub_apply]
          split_ifs <;> rfl
        have h2 : ∑ j ∈ Finset.range M, (if n = (j : ℤ) then Voa.op (pairOPE K p) (.inl e) n v else 0) =
            if n < 0 then 0 else Voa.op (pairOPE K p) (.inl e) n v := by
          by_cases hn : n < 0
          · rw [ite_eq_left hn]
            exact Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)
          · rw [ite_eq_right hn, Finset.sum_eq_single_of_mem n.toNat (Finset.mem_range.mpr (by omega))
              fun j _ hj => ite_eq_right (by omega), ite_eq_left (by omega)]
        simp only [h1, Finset.sum_sub_distrib, map_sum, ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true, Finset.sum_const_zero, h2, yDeg]
        split_ifs <;> simp [add_comm, sub_eq_add_neg]
      · have h1 : ∀ j a, yCre K p j a (xAnn K p j a (Voa.op (pairOPE K p) (.inr e) n v)) =
            Voa.op (pairOPE K p) (.inr e) n (yCre K p j a (xAnn K p j a v)) +
              if n = -(j : ℤ) - 1 ∧ a = e then Voa.op (pairOPE K p) (.inr e) n v else 0 := fun j a => by
          refine (LinearMap.congr_fun (yCre_xAnn_mul_y K p j a e n) v).trans ?_
          rw [LinearMap.add_apply]
          split_ifs <;> rfl
        have h2 : ∑ j ∈ Finset.range M, (if n = -(j : ℤ) - 1 then Voa.op (pairOPE K p) (.inr e) n v else 0) =
            if n < 0 then Voa.op (pairOPE K p) (.inr e) n v else 0 := by
          by_cases hn : n < 0
          · rw [ite_eq_left hn, Finset.sum_eq_single_of_mem (-n - 1).toNat (Finset.mem_range.mpr (by omega))
              fun j _ hj => ite_eq_right (by omega), ite_eq_left (by omega)]
          · rw [ite_eq_right hn]
            exact Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)
        simp only [h1, Finset.sum_add_distrib, map_sum, ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true, Finset.sum_const_zero, h2, yDeg]
        split_ifs <;> simp [add_comm]
  exact (hS ▸ Submodule.mem_top : v ∈ S)

end Number

end VertexAlgebraTools.FreePairs
