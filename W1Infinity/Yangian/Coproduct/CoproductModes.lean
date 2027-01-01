module

public import W1Infinity.Yangian.Modes.ModeDensity
public import W1Infinity.Yangian.Coproduct.ModeTensor
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The ordered coproduct on a generating family

The current modes and the element Q = [e₂,e₁] generate the affine
Yangian (`of_currents_energy`). They act on the Miura tensor product
by primitive currents (`current_pair`) and a one-sided sum of pairs
of currents (`energy_pair`). The order of the factors in this sum is
the one of Gaiotto and Rapčák, arXiv:2012.04118, §§2.6 and 4.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Coproduct

open VertexAlgebraTools GeneratingFunctions W1Infinity.W1Inf AffineYangian Shifted VertexAlgebraTools.ModeClosure
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

universe v u

variable {R : Type u} [CommRing R] [Algebra ℚ R] (s p : R)

/-- The negative current of index minus n minus one. -/
def creation : ℕ → AffineYangian s p
  | 0 => e s p 0
  | n+1 => ratInv R (n+1) • ⁅e s p 1, creation n⁆

/-- All current modes, including the charge at index zero. -/
def current : ℤ → AffineYangian s p
  | .ofNat n => vertical s p n
  | .negSucc n => creation s p n

/-- A subalgebra containing the currents and Q is the whole Yangian.
Only the nonnegative currents and the mode of index minus one are needed. -/
theorem of_currents_energy {S : Subalgebra R (AffineYangian s p)}
    (h : ∀ n : ℤ, -1 ≤ n → current s p n ∈ S) (hq : Shifted.energy s p ∈ S) : S = ⊤ :=
  eq_top_of_range_le (range_le_iff.mpr ⟨fun m => h m (by omega), hq⟩) (h (-1) le_rfl)

/-- Two algebra maps are equal as soon as their values agree on this family. -/
theorem ext_currents {A : Type*} [Semiring A] [Algebra R A] {F G : AffineYangian s p →ₐ[R] A}
    (h : ∀ n : ℤ, -1 ≤ n → F (current s p n) = G (current s p n))
    (hq : F (Shifted.energy s p) = G (Shifted.energy s p)) : F = G := by
  have he : F.equalizer G = ⊤ := of_currents_energy s p (fun n hn => h n hn) hq
  exact AlgHom.ext fun x => show x ∈ F.equalizer G from he.ge Algebra.mem_top

variable {a b z w : R}

local notation "σ" => sigma₂ a b
local notation "p₃" => sigma₃ a b

/-- Tensor product of weak modules using the vertex coproduct. -/
def pair (M : Weak.{v} a b z) (N : Weak.{v} a b w) : Weak.{v} a b (z+w) where
  space := M.space ⊗[R] N.space
  act := tensorModule a b z w M.space N.space

/-- The action through the vertex coproduct on a specified pair of modules. -/
def paired (M : Weak.{v} a b z) (N : Weak.{v} a b w) :
    AffineYangian (σ) (p₃) →ₐ[R] Module.End R (M.space ⊗[R] N.space) :=
  yangianAction a b (z+w) (pair M N).space

variable (M : Weak.{v} a b z) (N : Weak.{v} a b w)

private theorem creation_act (n : ℕ) :
    yangianAction a b z M.space (creation (σ) (p₃) n) = modeJ a b z M.space (-((n : ℤ)+1)) := by
  induction n with
  | zero => rw [creation, yangianAction_e, Nat.cast_zero, zero_add]; rfl
  | succ n ih =>
    rw [creation, map_smul, Ring.lie_def, map_sub, map_mul, map_mul, ← Ring.lie_def, ih,
      yangianAction_e, yangianE_one, lie_modeL_modeJ, Int.cast_neg, neg_neg,
      show (-1 : ℤ) + -((n : ℤ)+1) = -(((n+1 : ℕ) : ℤ)+1) by omega, smul_smul, mul_comm,
      show (n : ℤ)+1 = ((n+1 : ℕ) : ℤ) by omega, Int.cast_natCast, mul_ratInv R (by omega), one_smul]

/-- Both current rays act by the ordinary vertex operators of spin one. -/
theorem current_act (n : ℤ) :
    yangianAction a b z M.space (current (σ) (p₃) n) = modeJ a b z M.space n := by
  match n with
  | .ofNat 0 => exact yangianAction_psi_one a b z M.space
  | .ofNat (n+1) => exact yangianAction_w1Mode a b z M.space n
  | .negSucc n => exact creation_act M n

/-- Each current is primitive. -/
theorem current_pair (n : ℤ) (x : M.space) (y : N.space) :
    paired M N (current (σ) (p₃) n) (x ⊗ₜ y) =
      modeJ a b z M.space n x ⊗ₜ y + x ⊗ₜ modeJ a b w N.space n y := by
  exact (LinearMap.congr_fun (current_act (pair M N) n) (x ⊗ₜ[R] y)).trans (modeJ_tmul a b z w x y n)

/-- A current cutoff for a fixed vector, measured in nonnegative indices. -/
def Cut (x : M.space) (k : ℕ) : Prop := ∀ m : ℕ, k ≤ m → modeJ a b z M.space m x = 0

/-- Every vector has a current cutoff. -/
theorem cut_exists (x : M.space) : ∃ k, Cut M x k := by
  obtain ⟨k, h⟩ := smooth_modeJ a b z M.space x
  exact ⟨k, fun m hm => h m (by omega)⟩

/-- The ordered interaction on Q. The two terms of a pair have indices m and minus m minus two. -/
theorem energy_pair {k : ℕ} {x : M.space} {y : N.space} (hx : Cut M x k) (hy : Cut N y k) :
    paired M N (Shifted.energy (σ) (p₃)) (x ⊗ₜ y) =
      energyOp a b z M.space x ⊗ₜ y + x ⊗ₜ energyOp a b w N.space y +
        (2 * (p₃)) • ∑ m ∈ Finset.range k, ((m : R)+1) •
          (modeJ a b z M.space m x ⊗ₜ[R] modeJ a b w N.space (-(m : ℤ)-2) y) := by
  exact (LinearMap.congr_fun (yangianAction_e_two_e_one a b (z+w) (pair M N).space)
    (x ⊗ₜ[R] y)).trans (energyOp_tmul a b z w hx hy)

end W1Infinity.Yangian.Coproduct
