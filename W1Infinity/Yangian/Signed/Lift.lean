module

public import W1Infinity.Yangian.Signed.Presentation

/-!
# Lifts, uniqueness, and the central element in Y

This file is a step in the proof of the basis theorem (`W1Infinity.Yangian.Basis.Descent`). It follows section 7 of D.
Gaiotto, M. Rapčák and Y. Zhou, arXiv:2309.16929. There the algebra `Y` is glued from two copies of the algebra `A`.
-/

@[expose] public section
noncomputable section
namespace W1Infinity.DoubleCurrent.LoopShift.Central
open Parameters
attribute [local instance 100] LieRing.ofAssociativeRing
variable (k : Type*) [Field k] [Algebra ℚ k] (K : ℕ)
local notation "P" => Poly k

local notation "A₀" => Universal k K

local notation "Y" => Presented k K
local notation "C" => central k K

variable {B : Type*} [Ring B] [Algebra (Poly k) B]
  (f : Bool → (Universal k K →ₐ[Poly k] B)) (c : B)
local notation "Z" => symbol k K

/-- Evaluate a free word in a compatible pair of chart maps. -/
def eval : Words k K →ₐ[P] B := FreeAlgebra.lift (P) (fun
  | none => c
  | some (i, x) => f i x)

local notation "e" => eval k K f c

/-- Evaluation on a chart generator. -/
theorem eval_atom (i : Bool) (x : A₀) : e (atom k K i x) = f i x := by
  rw [eval, atom, FreeAlgebra.lift_ι_apply]

/-- Evaluation on the free central symbol. -/
theorem eval_symbol : e (Z) = c := by
  rw [eval, symbol, FreeAlgebra.lift_ι_apply]

/-- The homomorphism induced by compatible chart maps and a charge. -/
def lift (h : Laws k K f c) : Y →ₐ[P] B :=
  RingQuot.liftAlgHom (P) ⟨e, by
    intro x y r
    cases r with
    | coeff i d => rw [eval_atom, AlgHom.commutes, AlgHom.commutes]
    | sum i x y => rw [map_add, eval_atom, eval_atom, eval_atom, map_add]
    | product i x y => rw [map_mul, eval_atom, eval_atom, eval_atom, map_mul]
    | comm i x => rw [map_mul, map_mul, eval_atom, eval_symbol, h.comm]
    | origin => rw [eval_atom, eval_atom, h.origin]
    | down => rw [eval_atom, map_sub, map_neg, map_smul, map_mul, eval_symbol, eval_atom, eval_atom, h.down]
    | up => rw [eval_atom, map_add, map_neg, map_smul, map_mul, eval_symbol, eval_atom, eval_atom, h.up]
    | fixed => rw [eval_atom, eval_atom, h.fixed]
    | matrix X u => rw [eval_atom, eval_atom, h.matrix X u]
    | pair X u => rw [eval_atom, map_neg, eval_atom, h.pair X u]
    | scalarPole =>
      rw [Ring.lie_def, map_sub, map_mul, map_mul, eval_atom, eval_atom, map_smul, eval_symbol]
      exact h.scalarPole
    | matrixPole X u =>
      rw [Ring.lie_def, map_sub, map_mul, map_mul, eval_atom, eval_atom, map_zero]
      exact h.matrixPole X u⟩

/-- The induced map restricts to each given chart map. -/
theorem lift_copy (h : Laws k K f c) (i : Bool) (x : A₀) :
    lift k K f c h (copy k K i x) = f i x := by
  change lift k K f c h (mk k K (atom k K i x)) = _
  rw [lift, mk, RingQuot.liftAlgHom_mkAlgHom_apply, eval_atom]

/-- The induced map takes the central generator to the prescribed charge. -/
theorem lift_central (h : Laws k K f c) : lift k K f c h (C) = c := by
  rw [central, lift, mk, RingQuot.liftAlgHom_mkAlgHom_apply, eval_symbol]

/-- The charge and both chart restrictions determine a homomorphism. -/
theorem hom_ext {u v : Y →ₐ[P] B}
    (hc : u (C) = v (C))
    (hf : ∀ i x, u (copy k K i x) = v (copy k K i x)) : u = v := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext j
  cases j with
  | none => exact hc
  | some w => exact hf w.1 w.2

/-- A subalgebra containing both charts and the central charge is the whole algebra. -/
theorem generate (S : Subalgebra (P) (Y)) (hc : C ∈ S)
    (hf : ∀ i x, copy k K i x ∈ S) (z : Y) : z ∈ S := by
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective (P) (Relation k K) z
  induction x using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact S.algebraMap_mem r
  | grade1 i =>
    cases i with
    | none => exact hc
    | some w => exact hf w.1 w.2
  | add x y hx hy => rw [map_add]; exact S.add_mem hx hy
  | mul x y hx hy => rw [map_mul]; exact S.mul_mem hx hy

/-- The charge commutes with every element of the glued algebra. -/
theorem central_commute (x : Y) : Commute (C) x := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective (P) (Relation k K) x
  induction y using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact (Algebra.commutes r (C)).symm
  | grade1 i =>
    cases i with
    | none => exact Commute.refl (C)
    | some w => exact (relations k K).comm w.1 w.2
  | add x y hx hy => rw [map_add]; exact hx.add_right hy
  | mul x y hx hy => rw [map_mul]; exact hx.mul_right hy

end W1Infinity.DoubleCurrent.LoopShift.Central
