module

public import RectangularW.Miura.OperatorProducts

import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The formal adjoint of a product of matrix-valued differential operators

Let `K i` be matrices of fields, and let `l = [i₁, …, iₙ]` be a list such that the entries of the `K i` for different
places of the list commute. The operator `(α∂ + K i₁) ⋯ (α∂ + K iₙ)` is up to the sign `(-1)ⁿ` the formal adjoint of an
operator with the coefficients `Yₖ`. So it is equal to `∑ₖ (α∂)ⁿ⁻ᵏ Yₖ`, where the derivatives stand to the left of the
coefficients. If they are moved to the right by the Leibniz rule, the coefficient of `(-1)ˢ (α∂)ⁿ⁻ˢ` is

`(-1)ˢ ∑_{j+k=s} αʲ C(n - k, j) ∂ʲYₖ`.

This is the theorem `miuraOf_neg_eq_sum`. The `Yₖ` are characterized by the recursion for one more factor,
`Yₖ₊₁(l ++ [i]) = Yₖ₊₁(l) + Yₖ(l)₍₋₁₎K i - α∂Yₖ(l)`. In the applications `K i` is a transposed matrix `(J i)ᵀ`, and the
`Yₖ` are the transposed coefficients of the product of the operators `α∂ - J i` in the opposite order. For even matrix
indices see `miuraOf_neg_transpose` in `RectangularW.Conjugation`, for even and odd ones
`RectangularW.Super.Conjugation`. The proof is an induction on `n`, with the product formula for one more factor on the
right.

* `conjFamily`: the same combinations of derivatives for the normalized fields `uₛ = ε₁ˢUₛ₊₁`, which have the weights
  `s + 1`. They are the values of the charge conjugation on the generators (`smul_sum_eq_conjFamily`).
* `revIndex L`: the reversal of the order of the numbers `0, …, L - 1`.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra
open Finset.HasAntidiagonal (antidiagonal mem_antidiagonal)

section Adjoint

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]

/-! ### Derivatives on the left of the coefficients -/

/-- The sum `Aₓ(X)ₛ = ∑_{j+k=s} αʲ C(x - k, j) ∂ʲXₖ`. By the Leibniz rule
`∑ₖ (α∂)ˣ⁻ᵏ Xₖ = ∑ₛ Aₓ(X)ₛ (α∂)ˣ⁻ˢ`, so these are the coefficients on the left of the derivatives of an operator that is
given by its coefficients on the right. -/
private def leftCoeff (α x : R) (X : ℕ → V) (s : ℕ) : V :=
  ∑ p ∈ antidiagonal s, (α ^ p.1 * genChoose (x - p.2) p.1) • ((T (𝕜 := R))^[p.1]) (X p.2)

/-- The coefficients depend linearly on `X`. -/
private theorem leftCoeff_sum {I : Type*} [Fintype I] (α x : R) (X : I → ℕ → V) (s : ℕ) :
    leftCoeff α x (fun k => ∑ e, X e k) s = ∑ e, leftCoeff α x (X e) s := by
  simp only [leftCoeff, ← pow_apply_eq_iterate, map_sum, Finset.smul_sum]
  exact Finset.sum_comm

/-- One more factor: if `X'₀ = X₀` and `X'ₖ₊₁ = Xₖ₊₁ + Zₖ - α∂Xₖ`, then `Aₓ₊₁(X')ₛ₊₁ = Aₓ(X)ₛ₊₁ + Aₓ(Z)ₛ`. -/
private theorem leftCoeff_add_one (α x : R) {X X' Z : ℕ → V} (h0 : X' 0 = X 0)
    (h1 : ∀ k, X' (k + 1) = X (k + 1) + Z k - α • T (𝕜 := R) (X k)) (s : ℕ) :
    leftCoeff α (x + 1) X' (s + 1) = leftCoeff α x X (s + 1) + leftCoeff α x Z s := by
  -- the terms with `X' - X`
  have h2 : leftCoeff α (x + 1) X' (s + 1) = leftCoeff α (x + 1) X (s + 1) +
      (leftCoeff α x Z s - α • leftCoeff α x (fun k => T (𝕜 := R) (X k)) s) := by
    simp only [leftCoeff, Finset.smul_sum, ← Finset.sum_sub_distrib]
    rw [Finset.Nat.sum_antidiagonal_succ', Finset.Nat.sum_antidiagonal_succ', add_assoc, ← Finset.sum_add_distrib, h0]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [h1, show x + 1 - ((p.2 + 1 : ℕ) : R) = x - p.2 by push_cast; ring]
    simp only [← pow_apply_eq_iterate, map_add, map_sub, map_smul]
    module
  -- Pascal's identity for the terms with `X`
  have h3 : leftCoeff α (x + 1) X (s + 1) = leftCoeff α x X (s + 1) +
      α • leftCoeff α x (fun k => T (𝕜 := R) (X k)) s := by
    simp only [leftCoeff, Finset.smul_sum]
    rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ, add_assoc, ← Finset.sum_add_distrib]
    simp only [genChoose_zero_right]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show x + 1 - (p.2 : R) = x - p.2 + 1 by ring, ← genChoose_succ_succ, Function.iterate_succ_apply]
    module
  rw [h2, h3]
  module

/-- The products with a vector `y` on the right:
`Aₓ(X₍₋₁₎y)ₛ = ∑_{p+r=s} αʳ C(x - p, r) Aₓ(X)ₚ₍₋₁₎∂ʳy`. -/
private theorem leftCoeff_prod (α x : R) (X : ℕ → V) (y : V) (s : ℕ) :
    leftCoeff α x (fun k => prod (𝕜 := R) (-1) (X k) y) s = ∑ p ∈ antidiagonal s,
      (α ^ p.2 * genChoose (x - p.1) p.2) • prod (𝕜 := R) (-1) (leftCoeff α x X p.1) (((T (𝕜 := R))^[p.2]) y) := by
  -- the term with `(∂ⁱXₖ)₍₋₁₎∂ʳy` on both sides
  let f (r i k : ℕ) : V := (α ^ (i + r) * (genChoose (x - k) (i + r) * ((i + r).choose i : R))) •
    prod (𝕜 := R) (-1) (((T (𝕜 := R))^[i]) (X k)) (((T (𝕜 := R))^[r]) y)
  have h1 : leftCoeff α x (fun k => prod (𝕜 := R) (-1) (X k) y) s =
      ∑ p ∈ antidiagonal s, ∑ q ∈ antidiagonal p.1, f q.1 q.2 p.2 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [iter_T_prod_neg_one, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [mem_antidiagonal, add_comm] at hq
    simp only [f]
    rw [hq, Nat.choose_symm_of_eq_add hq.symm, ← Nat.cast_smul_eq_nsmul R, smul_smul, mul_assoc]
  rw [h1, ← sum_antidiagonal_assoc, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [leftCoeff, map_sum, LinearMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  simp only [f, Prod.fst_swap]
  rw [genChoose_mul_choose, map_smul, LinearMap.smul_apply, smul_smul,
    show x - (q.2 : R) - q.1 = x - p.1 by rw [← mem_antidiagonal.mp hq]; push_cast; ring]
  congr 1
  ring

/-! ### The formal adjoint -/

variable {ι I : Type*} [DecidableEq I] [Fintype I]

/-- **The formal adjoint of a product of operators.** Let `K i` be matrices of vectors of a vertex superalgebra whose
entries `(a, b)` have the parities `|a| + |b|`, and let `l = [i₁, …, iₙ]` be a list such that the entries of `K i` and
`K j` commute if `i` and `j` stand at different places of the list. Let the matrices `Yₖ(l')` be defined for the lists
`l'` at the beginning of `l`, with `Y₀ = 1`, `Yₖ₊₁([]) = 0` and the recursion
`Yₖ₊₁(l' ++ [i]) = Yₖ₊₁(l') + Yₖ(l')₍₋₁₎K i - α∂Yₖ(l')`. Then the coefficients of `(α∂ + K i₁) ⋯ (α∂ + K iₙ)` are

`(-1)ˢ ∑_{j+k=s} αʲ C(n - k, j) ∂ʲYₖ(l)^{ab}`. -/
theorem miuraOf_neg_eq_sum {p : I → Parity} {K : ι → I → I → V} {l : List ι}
    (hK : ∀ i ∈ l, ∀ a b, proj (𝕜 := R) (p a + p b) (K i a b) = K i a b)
    (h : l.Pairwise fun i j => ∀ (a b c d : I) (n : ℕ), prod (𝕜 := R) (n : ℤ) (K i a b) (K j c d) = 0) (α : R)
    {Y : List ι → ℕ → I → I → V} (hY : ∀ l' a b, Y l' 0 a b = dl R a b • vac (𝕜 := R))
    (hnil : ∀ s a b, Y [] (s + 1) a b = 0)
    (hsucc : ∀ l' i, l' ++ [i] <+: l → ∀ s a b, Y (l' ++ [i]) (s + 1) a b =
      Y l' (s + 1) a b + ∑ e, prod (𝕜 := R) (-1) (Y l' s a e) (K i e b) - α • T (𝕜 := R) (Y l' s a b)) (s : ℕ)
    (a b : I) : miuraOf (fun i a b => -K i a b) α l s a b = (-1 : R) ^ s • ∑ q ∈ antidiagonal s,
      (α ^ q.1 * genChoose ((l.length : R) - q.2) q.1) • ((T (𝕜 := R))^[q.1]) (Y l q.2 a b) := by
  change _ = (-1 : R) ^ s • leftCoeff α l.length (fun k => Y l k a b) s
  induction l using List.reverseRecOn generalizing s a b with
  | nil =>
    cases s with
    | zero => simp [leftCoeff, hY]
    | succ s => simp [leftCoeff, Finset.Nat.sum_antidiagonal_succ', hY, hnil]
  | append_singleton l i ih =>
    cases s with
    | zero => simp [leftCoeff, hY]
    | succ s =>
      obtain ⟨hl, -, hi⟩ := List.pairwise_append.mp h
      replace ih := ih (fun j hj => hK j (List.mem_append_left _ hj)) hl
        fun l' j hj => hsucc l' j (hj.trans (List.prefix_append l [i]))
      have h2 := leftCoeff_add_one α l.length (X := fun k => Y l k a b) (X' := fun k => Y (l ++ [i]) k a b)
        (by simp only [hY]) (fun k => hsucc l i List.prefix_rfl k a b) s
      rw [leftCoeff_sum] at h2
      rw [miuraOf_append_singleton_of_homogeneous (p := p) (fun j hj a b => by rw [map_neg, hK j hj])
          fun j hj a b c d n => by
            simp only [map_neg, LinearMap.neg_apply, hi j hj i List.mem_cons_self, neg_zero],
        List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one, h2]
      simp only [ih, leftCoeff_prod]
      rw [Finset.sum_comm, smul_add, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun q hq => ?_
      simp only [Finset.smul_sum, map_smul, LinearMap.smul_apply, iterate_map_neg, map_neg, ← neg_smul, smul_smul]
      refine Finset.sum_congr rfl fun e _ => congrArg (· • _) ?_
      rw [← mem_antidiagonal.mp hq, neg_pow α]
      ring

end Adjoint

/-! ### The conjugate family -/

section Family

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V] {I : Type*}

/-- **The conjugate family** of a family of matrices `u₀, u₁, u₂, …` of vectors, where `uₛ` has the weight `s + 1`: the
vectors `(-1)ˢ⁺¹ ∑_{j+k=s} ε₃ʲ C(x - (k + 1), j) ∂ʲu_k^{ba}`. For the generators of `MatW1Inf I R ε₁ ε₃ c` the parameter
`x` is `ε₁c`. -/
def conjFamily (ε₃ x : R) (u : ℕ → I → I → V) (s : ℕ) (a b : I) : V :=
  (-1 : R) ^ (s + 1) • ∑ p ∈ antidiagonal s,
    (ε₃ ^ p.1 * genChoose (x - ((p.2 + 1 : ℕ) : R)) p.1) • ((T (𝕜 := R))^[p.1]) (u p.2 b a)

/-- A homomorphism of vertex superalgebras, which may be semilinear over a homomorphism of the base rings, maps the
conjugate family to the conjugate family of the images. -/
theorem map_conjFamily {S W : Type*} [CommRing S] [Algebra ℚ S] {σ : R →+* S} [AddCommGroup W] [Module S W]
    [VertexSuperAlgebra S W] {φ : V →ₛₗ[σ] W} (hφ : IsVertexHom φ) (ε₃ x : R) (u : ℕ → I → I → V) (s : ℕ) (a b : I) :
    φ (conjFamily ε₃ x u s a b) = conjFamily (σ ε₃) (σ x) (fun s a b => φ (u s a b)) s a b := by
  simp only [conjFamily, map_smulₛₗ, map_sum, hφ.map_iter_T, map_mul, map_pow, map_neg, map_one, map_genChoose, map_sub,
    map_natCast]

/-- The combinations of derivatives in the formal adjoint for the coefficients `Uₖ` of an operator with the leading
coefficient one, in terms of the normalized fields `uₛ = ε₁ˢUₛ₊₁`. The term with `U₀ = 1` vanishes. -/
theorem smul_sum_eq_conjFamily [DecidableEq I] {ε₁ ε₃ α : R} (hα : ε₁ * α = ε₃) (x : R) {U : ℕ → I → I → V}
    (hU : ∀ a b, U 0 a b = dl R a b • vac (𝕜 := R)) (s : ℕ) (a b : I) :
    ε₁ ^ s • (-1 : R) ^ (s + 1) • ∑ q ∈ antidiagonal (s + 1),
      (α ^ q.1 * genChoose (x - q.2) q.1) • ((T (𝕜 := R))^[q.1]) (U q.2 b a) =
        conjFamily ε₃ x (fun s a b => ε₁ ^ s • U (s + 1) a b) s a b := by
  have h : ((T (𝕜 := R))^[s + 1]) (dl R b a • vac (𝕜 := R) (V := V)) = 0 := by
    rw [Function.iterate_succ_apply, map_smul, T_vac, smul_zero, iterate_map_zero]
  rw [Finset.Nat.sum_antidiagonal_succ', hU, h, smul_zero, zero_add, conjFamily, smul_comm]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  simp only [← pow_apply_eq_iterate, map_smul, smul_smul]
  rw [← mem_antidiagonal.mp hq, ← hα]
  congr 1
  ring

end Family

/-! ### The reversal of the order -/

/-- The reversal of the order of the numbers `0, 1, …, L - 1`. The numbers `i ≥ L` are fixed. -/
def revIndex (L i : ℕ) : ℕ := if i < L then L - 1 - i else i

/-- The reversal of the order is an involution. -/
theorem revIndex_involutive (L : ℕ) : Function.Involutive (revIndex L) := fun i => by
  unfold revIndex; split_ifs <;> omega

/-- The reversal of the order maps the list `L - 1, …, 1, 0` to `0, 1, …, L - 1`. -/
theorem map_revIndex (L : ℕ) : (List.range L).reverse.map (revIndex L) = List.range L := by
  refine List.ext_getElem (by simp) fun i _ h => ?_
  rw [List.length_range] at h
  simp only [revIndex, List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range]
  rw [ite_eq_left (by omega)]
  omega

end RectangularW
