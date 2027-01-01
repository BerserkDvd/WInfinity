module

public import W1Infinity.Yangian.Level.Specialization
public import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Inductions

/-!
# Eliminating the polynomial variable at a prescribed level

If the variable is the negative level, it may be replaced by the
negative zeroth Cartan generator on both representations at once.
-/

@[expose] public section

namespace W1Infinity.Yangian.AffineYangian

open VertexAlgebraTools Polynomial

variable {P B D : Type*} [CommRing P] [Ring B] [Ring D]
  [Algebra (Polynomial P) B] [Algebra (Polynomial P) D]
  {s p : P} {t q : Polynomial P} (hs : C s = t) (hp : C p = q)
  (ρ : AffineYangian t q →ₐ[Polynomial P] B) (τ : AffineYangian t q →ₐ[Polynomial P] D)
  (hρ : ρ (psi t q 0) = algebraMap (Polynomial P) B (-X))
  (hτ : τ (psi t q 0) = algebraMap (Polynomial P) D (-X))

local notation "F" => specialize C hs hp

include hρ hτ in
/-- Every operator at polynomial level has a representative over the original ring. -/
theorem level_representative (y : AffineYangian t q) :
    ∃ x, ρ ((F) x) = ρ y ∧ τ ((F) x) = τ y := by
  induction y using induction with
  | scalar r =>
    induction r using Polynomial.induction_on' with
    | add c d hc hd =>
      obtain ⟨x, hx, kx⟩ := hc
      obtain ⟨y, hy, ky⟩ := hd
      exact ⟨x+y, by rw [map_add, map_add, hx, hy, map_add, map_add],
        by rw [map_add, map_add, kx, ky, map_add, map_add]⟩
    | monomial j c =>
      refine ⟨algebraMap P _ c * (-psi s p 0)^j, ?_, ?_⟩
      · rw [← C_mul_X_pow_eq_monomial, map_mul, specialize_scalar, map_pow, map_neg,
          specialize_psi, map_mul, map_pow, map_neg, hρ, map_neg, neg_neg, AlgHom.commutes,
          AlgHom.commutes, map_mul, map_pow]
      · rw [← C_mul_X_pow_eq_monomial, map_mul, specialize_scalar, map_pow, map_neg,
          specialize_psi, map_mul, map_pow, map_neg, hτ, map_neg, neg_neg, AlgHom.commutes,
          AlgHom.commutes, map_mul, map_pow]
  | he j => exact ⟨e s p j, by rw [specialize_e], by rw [specialize_e]⟩
  | hf j => exact ⟨f s p j, by rw [specialize_f], by rw [specialize_f]⟩
  | hpsi j => exact ⟨psi s p j, by rw [specialize_psi], by rw [specialize_psi]⟩
  | add x y hx hy =>
    obtain ⟨u, h, k⟩ := hx
    obtain ⟨v, l, m⟩ := hy
    exact ⟨u+v, by rw [map_add, map_add, h, l, map_add], by rw [map_add, map_add, k, m, map_add]⟩
  | mul x y hx hy =>
    obtain ⟨u, h, k⟩ := hx
    obtain ⟨v, l, m⟩ := hy
    exact ⟨u*v, by rw [map_mul, map_mul, h, l, map_mul], by rw [map_mul, map_mul, k, m, map_mul]⟩

end W1Infinity.Yangian.AffineYangian
