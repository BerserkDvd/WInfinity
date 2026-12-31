module

public import VertexAlgebraTools.Algebra.Supertraces
public import VertexAlgebraTools.Basic.EvenAlgebras

import VertexAlgebraTools.Basic.SuperLowPoles
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Products of matrices of vectors of a vertex superalgebra

Let `X` and `Y` be matrices of vectors of a vertex superalgebra, with rows and columns in a finite set `I`. This file is
about their products, with the entries `∑ₑ X^{ae}₍ₙ₎Y^{eb}`. For `n = -1` this is **the normally ordered product**
`matMul X Y`.

* The product `matMul` is additive in both factors (`matMul_add_left`, `matMul_add_right`), and homomorphisms of vertex
  superalgebras are compatible with it (`map_matMul`). If one of the factors is a multiple `v · 1` of the unit matrix
  with a vector `v`, then the entries of the product are the normally ordered products of `v` with the entries of the
  other factor (`matMul_scalar_left`, `matMul_scalar_right`).
* **Even and odd indices.** Let the entry `X^{ab}` have the parity `|a| + |b|`, with parities `|a|` of the elements of
  `I`. Then the entries of the products have these parities as well (`matrix_mul_homog`), and so have the entries of an
  even multiple of the unit matrix (`dl_smul_homog`).
* **Zero modes.** Let the zero mode of a vector `j` of the parity `|a| + |b|` act on the entries of matrices as the
  current `J^{ab}` of `𝔤𝔩(I)` does, that is, by `j₍₀₎X^{cd} = σ(a,b,c) (δ_cb X^{ad} - δ_ad X^{cb})` with the sign `σ` of
  three indices (`triSign`), and let the entries `X^{cd}` have the parities `|c| + |d|`.
  Then it acts in this way on the entries of the products too, without additional signs (`zeroMode_matrix_mul`), and it
  annihilates the supertrace `∑_c (-1)^{|c|} X^{cc}` (`zeroMode_supertrace`). If the zero modes of the entries of a
  matrix `Y` act in this way, then the zero mode of the supertrace of `Y` annihilates the entries of all matrices
  (`supertrace_zeroMode`). Supertraces are even (`supertrace_even`).
* **Transposition.** The transposed matrix of `X` is `(Xᵀ)^{ab} = τ(a,b) X^{ba}` with the sign `τ(a,b) =
  (-1)^{|a|(1 + |b|)}` (`transposeSign`). If the entries of `X` and `Y` commute up to the sign for their exchange, then
  `(XY)ᵀ = YᵀXᵀ` (`transposeSign_smul_matrix_mul`).

*Source.* The products of matrices without signs are in Rapčák, arXiv:1910.00031, equation (4.5).
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

/-! ### The normally ordered product -/

section Products

variable {R V I : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V] [Fintype I]

variable (R) in
/-- The normally ordered matrix product `(xy)^{ab} = ∑ₑ x^{ae}₍₋₁₎y^{eb}`. -/
def matMul (x y : I → I → V) (a b : I) : V := ∑ e, prod (𝕜 := R) (-1) (x a e) (y e b)

/-- The matrix product is additive in the first factor. -/
theorem matMul_add_left (x x' y : I → I → V) (a b : I) :
    matMul R (fun a b => x a b + x' a b) y a b = matMul R x y a b + matMul R x' y a b := by
  simp only [matMul, map_add, LinearMap.add_apply, Finset.sum_add_distrib]

/-- The matrix product is additive in the second factor. -/
theorem matMul_add_right (x y y' : I → I → V) (a b : I) :
    matMul R x (fun a b => y a b + y' a b) a b = matMul R x y a b + matMul R x y' a b := by
  simp only [matMul, map_add, Finset.sum_add_distrib]

/-- The product with a multiple of the identity matrix on the left: `((v · 1) x)^{ab} = v₍₋₁₎x^{ab}`. -/
theorem matMul_scalar_left [DecidableEq I] (v : V) (x : I → I → V) (a b : I) :
    matMul R (fun a b => dl R a b • v) x a b = prod (𝕜 := R) (-1) v (x a b) := by
  simp only [matMul, map_smul, LinearMap.smul_apply, sum_dl_smul]

/-- The product with a multiple of the identity matrix on the right: `(x (v · 1))^{ab} = x^{ab}₍₋₁₎v`. -/
theorem matMul_scalar_right [DecidableEq I] (x : I → I → V) (v : V) (a b : I) :
    matMul R x (fun a b => dl R a b • v) a b = prod (𝕜 := R) (-1) (x a b) v := by
  simp only [matMul, map_smul, sum_dl_smul']

/-- Homomorphisms of vertex superalgebras, which may be semilinear over a homomorphism of the base rings, are compatible
with the matrix product. -/
theorem map_matMul {S W : Type*} [CommRing S] [Algebra ℚ S] [AddCommGroup W] [Module S W] [VertexSuperAlgebra S W]
    {σ : R →+* S} {φ : V →ₛₗ[σ] W} (hφ : IsVertexHom φ) (x y : I → I → V) (a b : I) :
    φ (matMul R x y a b) = matMul S (fun a b => φ (x a b)) (fun a b => φ (y a b)) a b := by
  simp only [matMul, map_sum, hφ.map_prod]

end Products

/-! ### Even and odd indices -/

section Signs

variable {R I : Type*} [CommRing R] {p : I → Parity} [Algebra ℚ R] {W : Type*} [AddCommGroup W] [Module R W]
  [VertexSuperAlgebra R W] {X Y : I → I → W}

/-- If the entries `(a, b)` of two matrices have the parities `|a| + |b|`, then so do the entries of their products. -/
theorem matrix_mul_homog [Fintype I] (hX : ∀ a b, proj (𝕜 := R) (p a + p b) (X a b) = X a b)
    (hY : ∀ a b, proj (𝕜 := R) (p a + p b) (Y a b) = Y a b) (n : ℤ) (a b : I) :
    proj (𝕜 := R) (p a + p b) (∑ e, prod (𝕜 := R) n (X a e) (Y e b)) = ∑ e, prod (𝕜 := R) n (X a e) (Y e b) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← parity_cancel (p a) (p e) (p b)]
  exact isHomog_prod n (hX a e) (hY e b)

/-- **Supertraces are even**, if the entries `(a, b)` of the matrix have the parities `|a| + |b|`. -/
theorem supertrace_even [Fintype I] (hX : ∀ a b, proj (𝕜 := R) (p a + p b) (X a b) = X a b) :
    proj (𝕜 := R) .even (∑ a, sgn R (p a) • X a a) = ∑ a, sgn R (p a) • X a a := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, ← Parity.add_self (p a), hX]

/-- **The transposition reverses the order of products of matrices** whose entries supercommute: `(XY)ᵀ = YᵀXᵀ` for the
transposed matrices `(Xᵀ)^{ab} = τ(a,b) X^{ba}` with the sign `transposeSign`. The entries `(a, b)` of `X` and `Y` have
the parities `|a| + |b|`. -/
theorem transposeSign_smul_matrix_mul [Fintype I]
    (hX : ∀ a b, proj (𝕜 := R) (p a + p b) (X a b) = X a b) (hY : ∀ a b, proj (𝕜 := R) (p a + p b) (Y a b) = Y a b)
    (h : ∀ (a b c d : I) (n : ℕ), prod (𝕜 := R) (n : ℤ) (X a b) (Y c d) = 0) (a b : I) :
    transposeSign R p a b • ∑ e, prod (𝕜 := R) (-1) (X b e) (Y e a) =
      ∑ e, prod (𝕜 := R) (-1) (transposeSign R p a e • Y e a) (transposeSign R p e b • X b e) := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h1 := VertexAlgebraTools.super_modes_comm (hX b e) (hY e a) (h b e e a) (-1) (-1) (vac (𝕜 := R))
  rw [prod_vac_neg_one, prod_vac_neg_one] at h1
  rw [h1, map_smul, map_smul, LinearMap.smul_apply, smul_smul, smul_smul, mul_comm (transposeSign R p e b),
    transposeSign_mul]

variable [DecidableEq I]

/-- The entries `δ_ab x` of a multiple of the unit matrix have the parities `|a| + |b|`, if the vector `x` is even. -/
theorem dl_smul_homog {x : W} (hx : proj (𝕜 := R) .even x = x) (a b : I) :
    proj (𝕜 := R) (p a + p b) (dl R a b • x) = dl R a b • x := by
  by_cases h : a = b
  · rw [h, Parity.add_self, map_smul, hx]
  · rw [dl_ne h, zero_smul, map_zero]

/-- **Products of matrices have no signs.** Let the vector `j` have the parity `|a| + |b|`, and let the entries `X^{cd}`
have the parities `|c| + |d|`. Let the zero mode of `j` act on the entries of two matrices `X` and `Y` in the same way
as the zero mode of `J^{ab}` acts on the currents. Then it acts in this way also on the entries `∑ₑ X^{ce}₍ₙ₎Y^{ed}` of
their products. -/
theorem zeroMode_matrix_mul [Fintype I] {j : W} {a b : I} (hj : proj (𝕜 := R) (p a + p b) j = j)
    (hX : ∀ c d, proj (𝕜 := R) (p c + p d) (X c d) = X c d)
    (h1 : ∀ c d, prod (𝕜 := R) 0 j (X c d) = triSign R p a b c • (dl R c b • X a d - dl R a d • X c b))
    (h2 : ∀ c d, prod (𝕜 := R) 0 j (Y c d) = triSign R p a b c • (dl R c b • Y a d - dl R a d • Y c b)) (n : ℤ)
    (c d : I) : prod (𝕜 := R) 0 j (∑ e, prod (𝕜 := R) n (X c e) (Y e d)) =
      triSign R p a b c • (dl R c b • ∑ e, prod (𝕜 := R) n (X a e) (Y e d) -
        dl R a d • ∑ e, prod (𝕜 := R) n (X c e) (Y e b)) := by
  have h : ∀ e, prod (𝕜 := R) 0 j (prod (𝕜 := R) n (X c e) (Y e d)) =
      triSign R p a b c • (dl R c b • prod (𝕜 := R) n (X a e) (Y e d) - dl R a e • prod (𝕜 := R) n (X c b) (Y e d) +
        dl R e b • prod (𝕜 := R) n (X c e) (Y a d) - dl R a d • prod (𝕜 := R) n (X c e) (Y e b)) := fun e => by
    rw [prod_zero_deriv (𝕜 := R) _ n hj (hX c e), h1, h2]
    simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply]
    linear_combination (norm := module) koszulSign_mul_triSign (R := R) (p := p) a b c e •
      (dl R e b • prod (𝕜 := R) n (X c e) (Y a d) - dl R a d • prod (𝕜 := R) n (X c e) (Y e b))
  rw [map_sum]
  simp only [h, ← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_dl_smul, sum_dl_smul',
    sub_add_cancel]

/-- **Zero modes annihilate supertraces.** If the zero mode of a vector `j` acts on the entries of a matrix `X` in the
same way as the zero mode of `J^{ab}` acts on the currents, then `j₍₀₎ ∑_c (-1)^{|c|} X^{cc} = 0`. -/
theorem zeroMode_supertrace [Fintype I] {j : W} {a b : I}
    (h : ∀ c d, prod (𝕜 := R) 0 j (X c d) = triSign R p a b c • (dl R c b • X a d - dl R a d • X c b)) :
    prod (𝕜 := R) 0 j (∑ c, sgn R (p c) • X c c) = 0 := by
  simp only [map_sum, map_smul, h, smul_sub, Finset.sum_sub_distrib, sum_sgn_triSign_dl,
    sum_sgn_triSign_dl' a b fun c => X c b, sub_self]

/-- **The zero mode of the supertrace of the currents annihilates the entries of matrices.** Let the zero modes of the
entries of a matrix `Y` act on the entries of a matrix `X` in the same way as the zero modes of the `J^{ab}` act on the
currents. Then `(∑ₐ (-1)^{|a|} Y^{aa})₍₀₎X^{cd} = 0`. -/
theorem supertrace_zeroMode [Fintype I] (h : ∀ a b c d, prod (𝕜 := R) 0 (Y a b) (X c d) =
    triSign R p a b c • (dl R c b • X a d - dl R a d • X c b)) (c d : I) :
    prod (𝕜 := R) 0 (∑ a, sgn R (p a) • Y a a) (X c d) = 0 := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, h, triSign_self_left, smul_smul,
    sgn_mul_self, one_smul, Finset.sum_sub_distrib, sum_dl_smul, sum_dl_smul', sub_self]

end Signs

end VertexAlgebraTools
