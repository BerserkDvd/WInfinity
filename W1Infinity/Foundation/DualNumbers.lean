module

public import Mathlib.Algebra.Algebra.Hom
import Mathlib.Tactic.Abel

/-!
# Dual numbers over an associative algebra
-/

@[expose] public section

noncomputable section


namespace W1Infinity.VOA

/-- The extension of `R` by a central square-zero variable. -/
structure DualRing (R : Type*) where
  fst : R
  snd : R

namespace DualRing

variable {𝕜 R : Type*} [CommRing 𝕜] [Ring R] [Algebra 𝕜 R]

instance : Zero (DualRing R) := ⟨⟨0, 0⟩⟩
instance : One (DualRing R) := ⟨⟨1, 0⟩⟩
instance : Add (DualRing R) := ⟨fun a b => ⟨a.fst + b.fst, a.snd + b.snd⟩⟩
instance : Neg (DualRing R) := ⟨fun a => ⟨-a.fst, -a.snd⟩⟩
instance : Sub (DualRing R) := ⟨fun a b => ⟨a.fst - b.fst, a.snd - b.snd⟩⟩
instance : Mul (DualRing R) := ⟨fun a b => ⟨a.fst * b.fst, a.snd * b.fst + a.fst * b.snd⟩⟩
instance : SMul 𝕜 (DualRing R) := ⟨fun c a => ⟨c • a.fst, c • a.snd⟩⟩

@[simp] theorem zero_fst : (0 : DualRing R).fst = 0 := rfl
@[simp] theorem zero_snd : (0 : DualRing R).snd = 0 := rfl
@[simp] theorem one_fst : (1 : DualRing R).fst = 1 := rfl
@[simp] theorem one_snd : (1 : DualRing R).snd = 0 := rfl
@[simp] theorem add_fst (a b : DualRing R) : (a + b).fst = a.fst + b.fst := rfl
@[simp] theorem add_snd (a b : DualRing R) : (a + b).snd = a.snd + b.snd := rfl
@[simp] theorem neg_fst (a : DualRing R) : (-a).fst = -a.fst := rfl
@[simp] theorem neg_snd (a : DualRing R) : (-a).snd = -a.snd := rfl
@[simp] theorem sub_fst (a b : DualRing R) : (a - b).fst = a.fst - b.fst := rfl
@[simp] theorem sub_snd (a b : DualRing R) : (a - b).snd = a.snd - b.snd := rfl
@[simp] theorem mul_fst (a b : DualRing R) : (a * b).fst = a.fst * b.fst := rfl
@[simp] theorem mul_snd (a b : DualRing R) : (a * b).snd = a.snd * b.fst + a.fst * b.snd := rfl
@[simp] theorem smul_fst (c : 𝕜) (a : DualRing R) : (c • a).fst = c • a.fst := rfl
@[simp] theorem smul_snd (c : 𝕜) (a : DualRing R) : (c • a).snd = c • a.snd := rfl

omit [CommRing 𝕜] [Ring R] [Algebra 𝕜 R] in
@[ext] theorem ext {a b : DualRing R} (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) : a = b := by
  cases a; cases b; congr

instance : Ring (DualRing R) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by
    ext
    · exact mul_assoc a.fst b.fst c.fst
    · simp only [mul_snd, mul_fst, add_mul, mul_add, mul_assoc, add_assoc]
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by
    ext
    · exact mul_add a.fst b.fst c.fst
    · simp only [mul_snd, add_fst, add_snd, mul_add]; abel
  right_distrib a b c := by
    ext
    · exact add_mul a.fst b.fst c.fst
    · simp only [mul_snd, add_fst, add_snd, add_mul]; abel
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp

instance {R : Type*} [CommRing R] : CommRing (DualRing R) where
  mul_comm a b := by
    ext
    · exact mul_comm a.fst b.fst
    · simp only [mul_snd, mul_comm, add_comm]

instance : Algebra 𝕜 (DualRing R) where
  algebraMap :=
    { toFun := fun r => ⟨algebraMap 𝕜 R r, 0⟩
      map_one' := by ext <;> simp
      map_mul' := fun r s => by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' := fun r s => by ext <;> simp }
  commutes' r a := by
    ext
    · exact Algebra.commutes r a.fst
    · change 0 * a.fst + algebraMap 𝕜 R r * a.snd = a.snd * algebraMap 𝕜 R r + a.fst * 0
      rw [zero_mul, zero_add, mul_zero, add_zero, Algebra.commutes]
  smul_def' r a := by
    ext
    · exact Algebra.smul_def r a.fst
    · change r • a.snd = 0 * a.fst + algebraMap 𝕜 R r * a.snd
      rw [zero_mul, zero_add, Algebra.smul_def]

/-- Reduction modulo the square-zero ideal. -/
def fstAlgHom : DualRing R →ₐ[𝕜] R where
  toFun := DualRing.fst
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

end DualRing

end W1Infinity.VOA
