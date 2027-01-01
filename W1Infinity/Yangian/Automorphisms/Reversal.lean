module

public import W1Infinity.Yangian.AffineYangian
public import Mathlib.Algebra.Algebra.Opposite

/-!
# The Yangian anti-involution

Reverse products and interchange the two charged families.
Every Cartan generator is fixed.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian

open VertexAlgebraTools MulOpposite

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

private theorem op_bracket (x y : A) : ⁅op x, op y⁆ = -op ⁅x, y⁆ := by
  simp only [Ring.lie_def, ← op_mul, ← op_sub, ← op_neg, neg_sub]

private theorem op_cubic (s : R) (X Y : ℕ → A) (i j : ℕ) :
    cubic s (fun n => op (X n)) (fun n => op (Y n)) i j = -op (cubic s X Y i j) := by
  simp only [cubic, op_bracket, op_add, op_sub, op_smul, neg_add, neg_sub, smul_neg, smul_sub]
  abel

private theorem op_anti (x y : A) : anti (op x) (op y) = op (anti x y) := by
  simp only [anti, op_add, op_mul, add_comm]

/-- Reversing multiplication and interchanging the charged families preserves the presentation. -/
theorem Relations.reversal {s p : R} {E F H : ℕ → A} (h : Relations s p E F H) :
    Relations s p (fun i => op (F i)) (fun i => op (E i)) (fun i => op (H i)) where
  ef i j := by rw [op_bracket, ← op_neg, lie_skew, h.ef, add_comm]
  psipsi i j := by rw [op_bracket, h.psipsi, op_zero, neg_zero]
  ee i j := by
    rw [op_cubic, op_anti, ← op_smul, ← op_neg, ← op_sub, ← neg_add', h.ff, neg_zero, op_zero]
  ff i j := by
    rw [op_cubic, op_anti, ← op_smul, ← op_neg, ← op_add, sub_eq_zero.mp (h.ee i j), neg_add_cancel, op_zero]
  psie i j := by
    rw [op_cubic, op_anti, ← op_smul, ← op_neg, ← op_sub, ← neg_add', h.psif, neg_zero, op_zero]
  psif i j := by
    rw [op_cubic, op_anti, ← op_smul, ← op_neg, ← op_add, sub_eq_zero.mp (h.psie i j), neg_add_cancel, op_zero]
  psi0_e i := by rw [op_bracket, h.psi0_f, op_zero, neg_zero]
  psi0_f i := by rw [op_bracket, h.psi0_e, op_zero, neg_zero]
  psi1_e i := by rw [op_bracket, h.psi1_f, op_zero, neg_zero]
  psi1_f i := by rw [op_bracket, h.psi1_e, op_zero, neg_zero]
  psi2_e i := by rw [op_bracket, h.psi2_f, op_neg, neg_neg, op_smul]
  psi2_f i := by rw [op_bracket, h.psi2_e, op_smul]
  serre_e i j k := by
    simpa only [sym3, op_bracket, lie_neg, neg_neg, op_add, op_zero] using congrArg op (h.serre_f i j k)
  serre_f i j k := by
    simpa only [sym3, op_bracket, lie_neg, neg_neg, op_add, op_zero] using congrArg op (h.serre_e i j k)

namespace AffineYangian

variable (s p : R)

local notation "Y" => AffineYangian s p

/-- The homomorphism to the opposite algebra. -/
def reversalHom : Y →ₐ[R] (Y)ᵐᵒᵖ := lift (relations s p).reversal

/-- The linear map reversing products. -/
def reversal : Y →ₗ[R] Y where
  toFun x := unop (reversalHom s p x)
  map_add' x y := by rw [map_add, unop_add]
  map_smul' r x := by rw [map_smul, unop_smul]; rfl

/-- The unit is fixed. -/
@[simp] theorem reversal_one : reversal s p 1 = 1 := by
  change unop (reversalHom s p 1) = 1
  rw [map_one, unop_one]

/-- Products reverse order. -/
theorem reversal_mul (x y : Y) : reversal s p (x*y) = reversal s p y * reversal s p x := by
  change unop (reversalHom s p (x*y)) = _
  rw [map_mul, unop_mul]
  rfl

/-- Raising and lowering are exchanged. -/
@[simp] theorem reversal_e (i : ℕ) : reversal s p (e s p i) = f s p i := by
  change unop (lift (relations s p).reversal (e s p i)) = _
  rw [lift_e, unop_op]

/-- Lowering becomes raising. -/
@[simp] theorem reversal_f (i : ℕ) : reversal s p (f s p i) = e s p i := by
  change unop (lift (relations s p).reversal (f s p i)) = _
  rw [lift_f, unop_op]

/-- All Cartan generators are fixed. -/
@[simp] theorem reversal_psi (i : ℕ) : reversal s p (psi s p i) = psi s p i := by
  change unop (lift (relations s p).reversal (psi s p i)) = _
  rw [lift_psi, unop_op]

/-- Reversal is an anti-involution at every parameter. -/
@[simp] theorem reversal_reversal (x : Y) : reversal s p (reversal s p x) = x := by
  have he : (AlgHom.opComm (reversalHom s p)).comp (reversalHom s p) = AlgHom.id R (Y) := by
    apply hom_ext
    · intro i
      change reversal s p (reversal s p (e s p i)) = _
      rw [reversal_e, reversal_f]; rfl
    · intro i
      change reversal s p (reversal s p (f s p i)) = _
      rw [reversal_f, reversal_e]; rfl
    · intro i
      change reversal s p (reversal s p (psi s p i)) = _
      rw [reversal_psi, reversal_psi]; rfl
  exact DFunLike.congr_fun he x

end AffineYangian

end W1Infinity.Yangian
