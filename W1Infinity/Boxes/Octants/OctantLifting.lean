module

public import W1Infinity.Boxes.Octants.OctantCongruence
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Lifting the graded congruence

Choose a prime larger than the geometric bound and both
counts. The field of order two to the power one less than
that prime contains a unit of the required order.
-/

@[expose] public section

namespace VertexAlgebraTools.Octant

open Triples

/-- A finite field with a unit of the given odd prime order. -/
theorem field_for_order (p : ℕ) [hp : Fact p.Prime] (h : 2 < p) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K), ∃ ω : Kˣ, orderOf ω = p := by
  let K := GaloisField 2 (p-1)
  have he : Nat.card K = 2^(p-1) := GaloisField.card _ _ (by omega)
  have hp' : 0 < 2^(p-1) := by positivity
  let _ : Finite K := Nat.finite_of_card_ne_zero (by rw [he]; exact hp'.ne')
  have hc : Nat.Coprime 2 p := (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) h)).symm
  have hd : p ∣ Nat.card Kˣ := by
    rw [Nat.card_units, he]
    exact (Nat.modEq_iff_dvd' hp').mp (Nat.ModEq.pow_card_sub_one_eq_one hp.out hc).symm
  exact ⟨K, inferInstance, inferInstance, exists_prime_orderOf_dvd_card' p hd⟩

variable {G : Type*} [Fintype G] [Nonempty G] {g : G → Exponent} {M n x y : ℕ}

/-- It suffices to count the two graded models over an arbitrary finite field modulo
a prime dividing its unit group order. The adapted basis may depend on the field. -/
theorem count_eq (h : Compatible g) (hg : ∀ j i, g j i ≤ M)
    (hx : ∀ (K : Type) [Field K] [Finite K] (A : Adapted g (fun _ => M) K),
      Nat.card (A.grading.Graded n n) = x)
    (hy : ∀ (K : Type) [Field K] [Finite K] (A : Adapted g (fun _ => M) K)
      (p : ℕ) [Fact p.Prime] (ω : Kˣ), orderOf ω = p →
      Nat.card (A.grading.trans.Graded n n) ≡ y [MOD p]) : x = y := by
  obtain ⟨p, hp, pr⟩ := Nat.exists_infinite_primes (2*(M+n+1) + x + y + 1)
  let _ : Fact p.Prime := ⟨pr⟩
  obtain ⟨K, _, _, ω, ho⟩ := field_for_order p (by omega)
  obtain ⟨A⟩ := adapted_exists K h (m := fun _ => M) hg
  have he := A.congruence hg ho (n := n) (by omega)
  rw [hx K A] at he
  exact (he.trans (hy K A p ω ho)).eq_of_lt_of_lt (by omega) (by omega)

end VertexAlgebraTools.Octant
