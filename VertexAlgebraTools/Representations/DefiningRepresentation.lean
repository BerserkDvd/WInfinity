module

public import VertexAlgebraTools.Representations.DirectSums
public import VertexAlgebraTools.Representations.TensorProducts

import Mathlib.Tactic.LinearCombination

/-!
# The defining representation of `𝔤𝔩(M|L)`, representations with the zero action, and duals

* `GlRep.vectorRep K p`: the defining representation with the basis `e_a`, `a ∈ I`, `E_ab e_b = e_a`.
* `GlRep.zeroAction K p π`: the representation on which all matrix units act by zero. The basis vectors have the
  parities `π`. `GlRep.trivialRep K p`: the trivial representation of dimension one.
* `GlRep.dual ρ`: the dual representation with the dual basis, for a finite basis. The matrix units act by
  `(E φ)(v) = -(-1)^(|E||φ|) φ(E v)` (`GlRep.dual_op`). `GlRep.dual_tensor_op`: the matrix units on `ρ^* ⊗ σ`.
* `GlRep.changeParity`: the Lie superalgebra `𝔤𝔩(I)` depends only on the parities `p a + p b` of the matrix units. So a
  representation for the parities `p` is a representation for the opposite parities.

Tensor products are defined in `Representations.TensorProducts`, direct sums and subrepresentations that are spanned by
basis vectors in `Representations.DirectSums`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open LinearOPE

namespace GlRep

variable {K : Type*} [CommRing K] {I : Type*} [DecidableEq I] {p : I → Parity} {J : Type*}

/-! ### The defining representation and the zero action -/

section Vector

variable (K p)

/-- **The defining representation** with the basis `e_a`, `a ∈ I`: the matrix unit `E_ab` maps `e_b` to `e_a`. -/
def vectorRep : GlRep K p I where
  par := p
  act x b := if x.2 = b then Finsupp.single x.1 1 else 0
  act_par x b i hi := by
    split_ifs at hi with h
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hi), h, Parity.add_assoc, Parity.add_self,
        Parity.add_even]
    · simp at hi
  act_lin x y j := by
    have h : ∀ (x : I × I) (c : Prop) [Decidable c] (a : I), Finsupp.linearCombination K
        (fun b => if x.2 = b then Finsupp.single x.1 (1 : K) else 0) (if c then Finsupp.single a 1 else 0) =
          if x.2 = a then if c then Finsupp.single x.1 1 else 0 else 0 := fun x c _ a => by
      by_cases hc : c
      · rw [ite_eq_left hc, ite_eq_left hc, Finsupp.linearCombination_single, one_smul]
      · rw [ite_eq_right hc, ite_eq_right hc, map_zero, ite_self]
    rw [linComb_glBracket, h, h]
    rfl
  wt b i := if b = i then 1 else 0
  act_diag i b := by
    by_cases h : i = b
    · subst h; simp
    · simp [h, Ne.symm h]

/-- **Representations with the zero action.** All matrix units act by zero on the space with the basis `J`. The basis
vector `j` has the parity `π j`. -/
def zeroAction (π : J → Parity) : GlRep K p J where
  par := π
  act _ _ := 0
  act_par _ _ _ h := by simp at h
  act_lin _ _ _ := by simp [linComb_eq_zero]
  wt _ _ := 0
  act_diag _ _ := by simp

/-- The matrix units act by zero. -/
theorem zeroAction_op (π : J → Parity) (x : I × I) (v : J →₀ K) : (zeroAction K p π).op x v = 0 :=
  linComb_eq_zero (fun _ => rfl) v

/-- If all basis vectors are even, the sign operators are the identity. -/
theorem zeroAction_signOp (q : Parity) (v : J →₀ K) : (zeroAction K p fun _ => .even).signOp q v = v := by
  ext j
  rw [signOp_apply, zeroAction, Parity.koszulSign_even_right, one_mul]

/-- **The trivial representation** of dimension one. -/
def trivialRep : GlRep K p Unit := zeroAction K p fun _ => .even

/-- The matrix units act by zero on the trivial representation. -/
theorem trivialRep_op (x : I × I) (v : Unit →₀ K) : (trivialRep K p).op x v = 0 := zeroAction_op K p _ x v

end Vector

/-! ### The dual representation -/

section Dual

variable [Fintype J]

/-- The pairing `∑_j φ_j v_j` of coordinate vectors. -/
def dot (φ v : J →₀ K) : K := ∑ j, φ j * v j

/-- The pairing is additive in the first vector. -/
theorem dot_add_left (φ φ' v : J →₀ K) : dot (φ + φ') v = dot φ v + dot φ' v := by
  simp only [dot, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]

/-- The pairing is additive in the second vector. -/
theorem dot_add_right (φ v v' : J →₀ K) : dot φ (v + v') = dot φ v + dot φ v' := by
  simp only [dot, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]

/-- The pairing is linear in the first vector. -/
theorem dot_smul_left (c : K) (φ v : J →₀ K) : dot (c • φ) v = c * dot φ v := by
  simp only [dot, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- The pairing is linear in the second vector. -/
theorem dot_smul_right (c : K) (φ v : J →₀ K) : dot φ (c • v) = c * dot φ v := by
  simp only [dot, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

/-- The pairing of zero with a vector is zero. -/
theorem dot_zero_left (v : J →₀ K) : dot 0 v = 0 := by simp [dot]

/-- The pairing of a vector with zero is zero. -/
theorem dot_zero_right (φ : J →₀ K) : dot φ 0 = 0 := by simp [dot]

/-- The pairing with a multiple of a basis vector is a multiple of a coordinate. -/
theorem dot_single_right (φ : J →₀ K) (j : J) (c : K) : dot φ (Finsupp.single j c) = φ j * c := by
  rw [dot, Finset.sum_eq_single j (fun i _ h => by rw [Finsupp.single_eq_of_ne h, mul_zero]) (by simp),
    Finsupp.single_eq_same]

/-- The pairing of a multiple of a basis vector with a vector is a multiple of a coordinate. -/
theorem dot_single_left (v : J →₀ K) (j : J) (c : K) : dot (Finsupp.single j c) v = c * v j := by
  rw [dot, Finset.sum_eq_single j (fun i _ h => by rw [Finsupp.single_eq_of_ne h, zero_mul]) (by simp),
    Finsupp.single_eq_same]

/-- Two coordinate vectors are equal if their pairings with all vectors are equal. -/
theorem ext_dot {φ φ' : J →₀ K} (h : ∀ v, dot φ v = dot φ' v) : φ = φ' := by
  classical
  ext j
  have h1 := h (Finsupp.single j 1)
  rwa [dot_single_right, dot_single_right, mul_one, mul_one] at h1

variable (ρ : GlRep K p J)

/-- The sign operators are symmetric for the pairing. -/
theorem dot_signOp (q : Parity) (φ v : J →₀ K) : dot (ρ.signOp q φ) v = dot φ (ρ.signOp q v) :=
  Finset.sum_congr rfl fun j _ => by rw [signOp_apply, signOp_apply]; ring

/-- The action of a matrix unit `E` on the vector `e_j^*` of the dual basis. The coordinate of `E e_j^*` for `e_i^*` is
`-(-1)^(|E||j|)` times the coefficient of the basis vector `j` in `E i`. -/
def dualAct (x : I × I) (j : J) : J →₀ K :=
  Finsupp.equivFunOnFinite.symm fun i => -Parity.koszulSign K (p x.1 + p x.2) (ρ.par j) * ρ.act x i j

private theorem dot_dualAct (x : I × I) (φ v : J →₀ K) :
    dot (Finsupp.linearCombination K (ρ.dualAct x) φ) v = -dot (ρ.signOp (p x.1 + p x.2) φ) (ρ.op x v) := by
  classical
  induction φ using Finsupp.induction_linear with
  | zero => simp [dot_zero_left]
  | add φ φ' h h' => rw [map_add, dot_add_left, h, h', map_add, dot_add_left, neg_add]
  | single j c =>
    induction v using Finsupp.induction_linear with
    | zero => simp [dot_zero_right]
    | add v v' h h' => rw [map_add, dot_add_right, h, h', dot_add_right, neg_add]
    | single i a =>
      rw [Finsupp.linearCombination_single, dot_smul_left, dot_single_right, op_single, dot_smul_right, signOp_single,
        dot_single_left]
      change c * (-Parity.koszulSign K (p x.1 + p x.2) (ρ.par j) * ρ.act x i j * a) = _
      ring

private theorem dot_linComb {ι : Type*} (l : ι →₀ K) (f : ι → J →₀ K) (v : J →₀ K) :
    dot (Finsupp.linearCombination K f l) v = l.sum fun c a => a * dot (f c) v := by
  induction l using Finsupp.induction_linear with
  | zero => simp [dot_zero_left]
  | add l l' h h' =>
    rw [map_add, dot_add_left, h, h', Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _]
  | single c a => rw [Finsupp.linearCombination_single, dot_smul_left, Finsupp.sum_single_index (zero_mul _)]

private theorem dot_linComb_right {ι : Type*} (l : ι →₀ K) (f : ι → J →₀ K) (φ : J →₀ K) :
    dot φ (Finsupp.linearCombination K f l) = l.sum fun c a => a * dot φ (f c) := by
  induction l using Finsupp.induction_linear with
  | zero => simp [dot_zero_right]
  | add l l' h h' =>
    rw [map_add, dot_add_right, h, h', Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _]
  | single c a => rw [Finsupp.linearCombination_single, dot_smul_right, Finsupp.sum_single_index (zero_mul _)]

/-- **The dual representation** with the dual basis, for a finite basis. The matrix units act by
`(E φ)(v) = -(-1)^(|E||φ|) φ(E v)`. A vector of the dual basis has the parity of the corresponding basis vector, and
minus its weight. -/
def dual : GlRep K p J where
  par := ρ.par
  act := ρ.dualAct
  act_par x j i hi := by
    have h1 : -Parity.koszulSign K (p x.1 + p x.2) (ρ.par j) * ρ.act x i j ≠ 0 := Finsupp.mem_support_iff.mp hi
    rw [ρ.act_par x i j (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul h1)), ← Parity.add_assoc, Parity.add_self,
      Parity.even_add]
  act_lin x y j := by
    -- both sides are compared by their pairings with all vectors `v`
    refine ext_dot fun v => ?_
    have h0 : ∀ z, ρ.dualAct z j = Finsupp.linearCombination K (ρ.dualAct z) (Finsupp.single j 1) := fun z => by
      rw [Finsupp.linearCombination_single, one_smul]
    have h1 : dot (Finsupp.linearCombination K (fun c => ρ.dualAct c j) (glBracket p x y)) v =
        -dot (ρ.signOp (p x.1 + p x.2 + (p y.1 + p y.2)) (Finsupp.single j 1))
          (Finsupp.linearCombination K (fun c => ρ.op c v) (glBracket p x y)) := by
      rw [dot_linComb, dot_linComb_right, Finsupp.sum, Finsupp.sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [h0, dot_dualAct, parity_of_mem hc, mul_neg]
    have h2 := ρ.op_op' x y v
    rw [h1, ← sub_eq_iff_eq_add'.mpr h2, h0 x, h0 y]
    generalize Finsupp.single j (1 : K) = φ
    have h3 : ∀ a b : J →₀ K, dot (a - b) v = dot a v - dot b v := fun a b => by
      rw [sub_eq_add_neg, ← neg_one_smul K, dot_add_left, dot_smul_left]; ring
    have h4 : ∀ a b c : J →₀ K, dot c (a - b) = dot c a - dot c b := fun a b c => by
      rw [sub_eq_add_neg, ← neg_one_smul K, dot_add_right, dot_smul_right]; ring
    have h5 : ∀ x y : I × I, dot (Finsupp.linearCombination K (ρ.dualAct x)
        (Finsupp.linearCombination K (ρ.dualAct y) φ)) v = Parity.koszulSign K (p x.1 + p x.2) (p y.1 + p y.2) *
          dot (ρ.signOp (p x.1 + p x.2 + (p y.1 + p y.2)) φ) (ρ.op y (ρ.op x v)) := fun x y => by
      rw [dot_dualAct, dot_signOp, dot_dualAct, op_signOp, dot_smul_right, ← dot_signOp, signOp_signOp]
      ring
    have h6 := Parity.koszulSign_mul_self K (p x.1 + p x.2) (p y.1 + p y.2)
    have h7 : glSign K p x y = Parity.koszulSign K (p x.1 + p x.2) (p y.1 + p y.2) := rfl
    rw [h3, h4, dot_smul_left, dot_smul_right, h5, h5, h7, Parity.add_comm (p y.1 + p y.2),
      Parity.koszulSign_comm K (p y.1 + p y.2)]
    linear_combination dot (ρ.signOp (p x.1 + p x.2 + (p y.1 + p y.2)) φ) (ρ.op x (ρ.op y v)) * h6
  wt j i := -ρ.wt j i
  act_diag i j := by
    classical
    ext k
    change -Parity.koszulSign K (p i + p i) (ρ.par j) * ρ.act (i, i) k j = _
    rw [Parity.add_self, Parity.koszulSign_even_left, ρ.act_diag]
    by_cases h : k = j
    · subst h; simp
    · rw [Finsupp.single_eq_of_ne (Ne.symm h), Finsupp.single_eq_of_ne h, mul_zero]

/-- **The matrix units on the dual representation**: `(E φ)(v) = -(-1)^(|E||φ|) φ(E v)`. Here `φ` is a coordinate vector
for the dual basis, and its value on `v` is the pairing `dot φ v`. -/
theorem dual_op (x : I × I) (φ v : J →₀ K) :
    dot (ρ.dual.op x φ) v = -dot (ρ.signOp (p x.1 + p x.2) φ) (ρ.op x v) := dot_dualAct ρ x φ v

/-- **A matrix unit on `ρ^* ⊗ σ`.** On the vector `s^* ⊗ u`, where `s^*` belongs to the dual basis, it acts by
`E (s^* ⊗ u) = (-1)^(|E||s|) (s^* ⊗ E u - ∑ᵢ cᵢ i^* ⊗ u)`, where `cᵢ` is the coefficient of `s` in `E i`. -/
theorem dual_tensor_op {J' : Type*} (σ : GlRep K p J') (x : I × I) (s : J) (u : J' →₀ K) :
    (ρ.dual.tensor σ).op x (coordTensor (Finsupp.single s 1) u) = Parity.koszulSign K (p x.1 + p x.2) (ρ.par s) •
      (coordTensor (Finsupp.single s 1) (σ.op x u) - ∑ i, ρ.act x i s • coordTensor (Finsupp.single i 1) u) := by
  ext ⟨j, j'⟩
  have h1 : ρ.dual.op x (Finsupp.single s 1) j = -Parity.koszulSign K (p x.1 + p x.2) (ρ.par s) * ρ.act x j s := by
    rw [op_single, one_smul]
    rfl
  have h2 : ρ.dual.signOp (p x.1 + p x.2) (Finsupp.single s 1) =
      Parity.koszulSign K (p x.1 + p x.2) (ρ.par s) • Finsupp.single s 1 := by
    rw [signOp_single, mul_one, Finsupp.smul_single_one]
    rfl
  have h3 : (∑ i, ρ.act x i s • coordTensor (Finsupp.single i 1) u) (j, j') = ρ.act x j s * u j' := by
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j (fun i _ h => ?_) fun h => absurd (Finset.mem_univ j) h]
    · rw [Finsupp.smul_apply, coordTensor_apply, Finsupp.single_eq_same, one_mul, smul_eq_mul]
    · rw [Finsupp.smul_apply, coordTensor_apply, Finsupp.single_eq_of_ne (Ne.symm h), zero_mul, smul_zero]
  rw [tensor_op, h2, Finsupp.add_apply, coordTensor_apply, coordTensor_apply, h1, Finsupp.smul_apply,
    Finsupp.smul_apply, Finsupp.sub_apply, coordTensor_apply, h3, smul_eq_mul, smul_eq_mul]
  ring

end Dual

/-! ### Change of the parities of the indices -/

/-- **Change of the parities of the indices.** The Lie superalgebra `𝔤𝔩(I)` depends only on the parities `p a + p b` of
the matrix units. So a representation for the parities `p` is a representation for the parities `p'`, if
`p a + p b = p' a + p' b` for all `a`, `b`. This holds for the opposite parities `p' = p + 1`. -/
def changeParity {p' : I → Parity} (h : ∀ a b, p a + p b = p' a + p' b) (ρ : GlRep K p J) : GlRep K p' J where
  par := ρ.par
  act := ρ.act
  act_par x j i hi := by rw [← h]; exact ρ.act_par x j i hi
  act_lin x y j := by
    have h1 : glBracket (R := K) p' x y = glBracket p x y := by simp only [glBracket, h]
    have h2 : glSign K p' x y = glSign K p x y := by simp only [glSign, h]
    rw [h1, h2]
    exact ρ.act_lin x y j
  wt := ρ.wt
  act_diag := ρ.act_diag

/-- The operators of the matrix units do not change if the parities of the indices are changed. -/
theorem changeParity_op {p' : I → Parity} (h : ∀ a b, p a + p b = p' a + p' b) (ρ : GlRep K p J) (x : I × I) :
    (ρ.changeParity h).op x = ρ.op x := rfl

end GlRep

end VertexAlgebraTools
