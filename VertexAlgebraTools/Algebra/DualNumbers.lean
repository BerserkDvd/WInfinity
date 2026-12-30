module

public import Mathlib.Algebra.Algebra.Hom
import Mathlib.Tactic.Abel

/-!
# Dual numbers over an associative algebra

Let `R` be an associative algebra with unit over a commutative ring `𝕜`, not necessarily commutative. The ring
`DualNumbers R` consists of the elements `a + a'ε` with `a, a' ∈ R`. Here `ε` commutes with `R`, and `ε² = 0`, so

    (a + a'ε)(b + b'ε) = ab + (a'b + ab')ε.

In Lean an element is the pair of its components, `fst = a` and `snd = a'`. The file proves that `DualNumbers R` is a
ring and an algebra over `𝕜`, and that it is commutative if `R` is commutative.

* `DualNumbers.mul_fst`, `DualNumbers.mul_snd`: the two components of a product.
* `DualNumbers.ext`: two elements with equal components are equal.
* `DualNumbers.fstAlgHom`: the reduction modulo `ε`, `a + a'ε ↦ a`, is a homomorphism of `𝕜`-algebras.

The ring serves to construct derivations. If `a ↦ a + D(a)ε` is a homomorphism of algebras from `R` to `DualNumbers R`,
then the second component of the product is the Leibniz rule for `D`. So the values on the variables define a derivation
of a polynomial ring. The translation operator in `VertexAlgebraTools.FreeBosons.Definition` is defined in this way; the
present file contains only the ring. Mathlib has the same ring as `DualNumber` in `Mathlib.Algebra.DualNumber`; the two
definitions are not compared here.
-/

@[expose] public section

noncomputable section


namespace VertexAlgebraTools

/-- The dual numbers `a + a'ε` over a ring `R`, where `ε` commutes with `R` and `ε² = 0`. In Lean an element is the pair
of its components `a` (`fst`) and `a'` (`snd`). The ring `R` need not be commutative. -/
structure DualNumbers (R : Type*) where
  fst : R
  snd : R

namespace DualNumbers

variable {𝕜 R : Type*} [CommRing 𝕜] [Ring R] [Algebra 𝕜 R]

instance : Zero (DualNumbers R) := ⟨⟨0, 0⟩⟩
instance : One (DualNumbers R) := ⟨⟨1, 0⟩⟩
instance : Add (DualNumbers R) := ⟨fun a b => ⟨a.fst + b.fst, a.snd + b.snd⟩⟩
instance : Neg (DualNumbers R) := ⟨fun a => ⟨-a.fst, -a.snd⟩⟩
instance : Sub (DualNumbers R) := ⟨fun a b => ⟨a.fst - b.fst, a.snd - b.snd⟩⟩
instance : Mul (DualNumbers R) := ⟨fun a b => ⟨a.fst * b.fst, a.snd * b.fst + a.fst * b.snd⟩⟩
instance : SMul 𝕜 (DualNumbers R) := ⟨fun c a => ⟨c • a.fst, c • a.snd⟩⟩

@[simp] theorem zero_fst : (0 : DualNumbers R).fst = 0 := rfl
@[simp] theorem zero_snd : (0 : DualNumbers R).snd = 0 := rfl
@[simp] theorem one_fst : (1 : DualNumbers R).fst = 1 := rfl
@[simp] theorem one_snd : (1 : DualNumbers R).snd = 0 := rfl
@[simp] theorem add_fst (a b : DualNumbers R) : (a + b).fst = a.fst + b.fst := rfl
@[simp] theorem add_snd (a b : DualNumbers R) : (a + b).snd = a.snd + b.snd := rfl
@[simp] theorem neg_fst (a : DualNumbers R) : (-a).fst = -a.fst := rfl
@[simp] theorem neg_snd (a : DualNumbers R) : (-a).snd = -a.snd := rfl
@[simp] theorem sub_fst (a b : DualNumbers R) : (a - b).fst = a.fst - b.fst := rfl
@[simp] theorem sub_snd (a b : DualNumbers R) : (a - b).snd = a.snd - b.snd := rfl
/-- The first component of the product `(a + a'ε)(b + b'ε)` of two dual numbers is `ab`. -/
@[simp] theorem mul_fst (a b : DualNumbers R) : (a * b).fst = a.fst * b.fst := rfl
/-- The second component of the product `(a + a'ε)(b + b'ε)` of two dual numbers is `a'b + ab'`. For `a' = D(a)` and
`b' = D(b)` this is the Leibniz rule for `D(ab)`. -/
@[simp] theorem mul_snd (a b : DualNumbers R) : (a * b).snd = a.snd * b.fst + a.fst * b.snd := rfl
@[simp] theorem smul_fst (c : 𝕜) (a : DualNumbers R) : (c • a).fst = c • a.fst := rfl
@[simp] theorem smul_snd (c : 𝕜) (a : DualNumbers R) : (c • a).snd = c • a.snd := rfl

omit [CommRing 𝕜] [Ring R] [Algebra 𝕜 R] in
/-- Two elements of `DualNumbers R` with equal first components and equal second components are equal. -/
@[ext] theorem ext {a b : DualNumbers R} (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) : a = b := by
  cases a; cases b; congr

instance : Ring (DualNumbers R) where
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

instance {R : Type*} [CommRing R] : CommRing (DualNumbers R) where
  mul_comm a b := by
    ext
    · exact mul_comm a.fst b.fst
    · simp only [mul_snd, mul_comm, add_comm]

instance : Algebra 𝕜 (DualNumbers R) where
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

/-- The homomorphism `a + a'ε ↦ a` of `𝕜`-algebras from the dual numbers over `R` to `R`. -/
def fstAlgHom : DualNumbers R →ₐ[𝕜] R where
  toFun := DualNumbers.fst
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

end DualNumbers

end VertexAlgebraTools
