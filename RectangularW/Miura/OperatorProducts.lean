module

public import VertexAlgebraTools.Algebra.ConstantMatrices
public import VertexAlgebraTools.Basic.EvenAlgebras
public import Mathlib.Algebra.BigOperators.NatAntidiagonal

import VertexAlgebraTools.Constructions.Commutants
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Products of matrix-valued differential operators with fields as coefficients

Let `V` be a vertex superalgebra, `I` a finite set, and let `J i` be matrices of vectors of `V` with rows and columns in
`I`, where `i` runs over some set of indices. For a list `l = [i₁, …, iₙ]` of indices the product of matrix-valued
differential operators

`(α∂ - J i₁)(α∂ - J i₂) ⋯ (α∂ - J iₙ) = ∑ₛ (-1)ˢ Xₛ(l) (α∂)ⁿ⁻ˢ`

defines matrices `Xₛ(l) = miuraOf J α l s` of vectors of `V`, with `X₀(l) = 1` and `Xₛ(l) = 0` for `s > n`. The product
of the matrices is the ordinary one, without signs, and the coefficients stand to the left of the powers of `∂`.

* `miuraOf_map`: a homomorphism of vertex superalgebras maps the coefficients for the matrices `J i` to the coefficients
  for their images.
* `miuraOf_list_map`: change of the set of indices.
* `miuraOf_homog`: let the elements `a` of `I` be even or odd, with the parities `|a|`. If the entries `(a, b)` of all
  factors have the parities `|a| + |b|`, then so do the entries of the coefficients. This condition is assumed in the
  following statements. It is no condition for algebras without odd vectors, where all indices are even.
* `prod_miuraOf_eq_zero_of_homogeneous`, `miuraOf_prod_miuraOf_eq_zero_of_homogeneous`: a vector `x`, which is even or
  odd, commutes with a vector `y` if `x₍ₙ₎y = 0` for all `n ≥ 0`. If `x` commutes with the entries of all factors, then
  it commutes with the coefficients. If the factors of two products commute with each other, then so do the
  coefficients.
* `miuraOf_append_of_homogeneous`: **the product formula**. Let `l₁ ++ l₂` be the list `l₁` followed by the list `l₂`,
  and let `n` be the length of `l₁`. If the entries of `J i` and `J j` commute for all `i` in `l₁` and `j` in `l₂`, then

  `Xₛ(l₁ ++ l₂)^{ab} = ∑_{p+r+q=s} (-α)ʳ C(n - p, r) ∑ₑ Xₚ(l₁)^{ae}₍₋₁₎ ∂ʳX_q(l₂)^{eb}`

  with the binomial coefficients `C(x, r) = x(x - 1)⋯(x - r + 1)/r!`. In `miuraOf_append_split_of_homogeneous` the terms
  with `p = 0` or `q = 0` are written separately. `miuraOf_append_singleton_of_homogeneous` is the case of one more
  factor on the right.

The formulas contain no signs for odd vectors. So they are used for even matrix indices, where they are stated without
the condition on the parities in `RectangularW.Miura.Product`, and for even and odd ones in `RectangularW.Super`.

*Proof of the product formula.* For a sequence `Y₀, Y₁, …` of vectors let `D_x(Y)ₖ = ∑_{r+q=k} (-α)ʳ C(x, r) ∂ʳY_q`. By
the Leibniz rule `(α∂)ˣ ∑_q (-1)^q Y_q (α∂)^{m-q} = ∑ₖ (-1)ᵏ D_x(Y)ₖ (α∂)^{x+m-k}`, so the right side of the formula is
`Fₛ(l₁) = ∑_{p+k=s} Xₚ(l₁)₍₋₁₎D_{n-p}(X(l₂))ₖ`. The proof is by induction on the length of `l₁`. Let `i :: l₁` be the
list with the first element `i`, followed by `l₁`. Both sides of the formula satisfy the recursion

`Fₛ₊₁(i :: l₁) = Fₛ₊₁(l₁) + (J i)₍₋₁₎Fₛ(l₁) - α∂Fₛ(l₁)`.

For the left side this is the definition of the coefficients. For the right side it follows from Pascal's identity, in
the form `D_{x+1}(Y)ₖ₊₁ = D_x(Y)ₖ₊₁ - α∂D_x(Y)ₖ`, because `∂` is a derivation of the normally ordered product, and
because `(J₍₋₁₎X)₍₋₁₎Y = J₍₋₁₎(X₍₋₁₎Y)` if `Y` commutes with `J` and `X`.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra

/-! ### The coefficients of a product of operators -/

section Definition

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V] {ι κ I : Type*}
  [DecidableEq I] [Fintype I]

/-- The matrix entry `(a, b)` of the coefficient `Xₛ(l)` in the product `∑ₛ (-1)ˢ Xₛ(l) (α∂)ⁿ⁻ˢ` of the `n` operators
`α∂ - J i`, where `i` runs over the list `l`. The definition is the recursion
`Xₛ₊₁(i :: l) = Xₛ₊₁(l) + (J i)₍₋₁₎Xₛ(l) - α∂Xₛ(l)` for one more factor on the left, with `X₀(l) = 1`. -/
def miuraOf (J : ι → I → I → V) (α : R) : List ι → ℕ → I → I → V
  | _, 0, a, b => dl R a b • vac (𝕜 := R)
  | [], _ + 1, _, _ => 0
  | i :: l, s + 1, a, b => miuraOf J α l (s + 1) a b + ∑ e, prod (𝕜 := R) (-1) (J i a e) (miuraOf J α l s e b) -
      α • T (𝕜 := R) (miuraOf J α l s a b)

variable (J : ι → I → I → V) (α : R)

/-- The coefficient of weight zero is the identity matrix. -/
@[simp] theorem miuraOf_zero (l : List ι) (a b : I) : miuraOf J α l 0 a b = dl R a b • vac (𝕜 := R) := by
  cases l <;> rfl

/-- The empty product has no coefficients of positive weight. -/
@[simp] theorem miuraOf_nil_succ (s : ℕ) (a b : I) : miuraOf J α [] (s + 1) a b = 0 := rfl

/-- One more factor on the left. -/
theorem miuraOf_cons_succ (i : ι) (l : List ι) (s : ℕ) (a b : I) : miuraOf J α (i :: l) (s + 1) a b =
    miuraOf J α l (s + 1) a b + ∑ e, prod (𝕜 := R) (-1) (J i a e) (miuraOf J α l s e b) -
      α • T (𝕜 := R) (miuraOf J α l s a b) := rfl

/-- The coefficient of weight one of the operator `α∂ - J i` is `J i`. -/
@[simp] theorem miuraOf_singleton_one (i : ι) (a b : I) : miuraOf J α [i] 1 a b = J i a b := by
  simp only [miuraOf_cons_succ, miuraOf_nil_succ, miuraOf_zero, map_smul, T_vac, smul_zero, sub_zero, zero_add,
    prod_vac_neg_one, sum_dl_smul']

/-- A product of `n` operators has no coefficients of weight larger than `n`. -/
theorem miuraOf_eq_zero {l : List ι} {s : ℕ} (h : l.length < s) (a b : I) : miuraOf J α l s a b = 0 := by
  induction l generalizing s a b with
  | nil => obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'; rfl
  | cons i l ih =>
    rw [List.length_cons] at h
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    simp only [Nat.succ_eq_add_one, miuraOf_cons_succ, ih (by omega : l.length < s), ih (by omega : l.length < s + 1),
      map_zero, Finset.sum_const_zero, smul_zero, add_zero, sub_zero]

/-- Change of the set of indices: the operators `α∂ - J (f k)`, where `k` runs over the list `l`. -/
theorem miuraOf_list_map (f : κ → ι) (l : List κ) : miuraOf J α (l.map f) = miuraOf (fun k => J (f k)) α l := by
  funext s a b
  induction l generalizing s a b with
  | nil => cases s <;> rfl
  | cons k l ih =>
    cases s with
    | zero => rfl
    | succ s => simp only [List.map_cons, miuraOf_cons_succ, ih]

/-- **The image under a homomorphism** `φ` of vertex superalgebras, which may be semilinear over a homomorphism `σ` of
the base rings. The coefficients for the matrices `J i` and the parameter `α` are mapped to the coefficients for the
matrices `φ (J i)` and the parameter `σ α`. -/
theorem miuraOf_map {S W : Type*} [CommRing S] [Algebra ℚ S] {σ : R →+* S} [AddCommGroup W] [Module S W]
    [VertexSuperAlgebra S W] {φ : V →ₛₗ[σ] W} (hφ : IsVertexHom φ) (l : List ι) (s : ℕ) (a b : I) :
    φ (miuraOf J α l s a b) = miuraOf (fun i a b => φ (J i a b)) (σ α) l s a b := by
  have h0 : ∀ l a b, φ (miuraOf J α l 0 a b) = miuraOf (fun i a b => φ (J i a b)) (σ α) l 0 a b := fun l a b => by
    rw [miuraOf_zero, miuraOf_zero, map_smulₛₗ, hφ.map_vac, map_dl]
  induction l generalizing s a b with
  | nil =>
    cases s with
    | zero => exact h0 _ a b
    | succ s => exact map_zero φ
  | cons i l ih =>
    cases s with
    | zero => exact h0 _ a b
    | succ s => simp only [miuraOf_cons_succ, map_sub, map_add, map_sum, map_smulₛₗ, hφ.map_prod, hφ.map_T, ih]

/-- The image under a homomorphism of vertex superalgebras over the same ring. -/
theorem hom_miuraOf {W : Type*} [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W] (f : VertexAlgHom R V W)
    (l : List ι) (s : ℕ) (a b : I) : f (miuraOf J α l s a b) = miuraOf (fun i a b => f (J i a b)) α l s a b :=
  miuraOf_map J α (isVertexHom_of_hom f) l s a b

/-- A vertex subalgebra that contains the entries of the matrices `J i` for all `i` in the list contains the
coefficients. -/
theorem miuraOf_mem (S : VertexSubalgebra R V) {l : List ι} (h : ∀ i ∈ l, ∀ a b, J i a b ∈ S.carrier) (s : ℕ)
    (a b : I) : miuraOf J α l s a b ∈ S.carrier := by
  induction l generalizing s a b with
  | nil =>
    cases s with
    | zero => exact Submodule.smul_mem _ _ S.vac_mem'
    | succ s => exact zero_mem _
  | cons i l ih =>
    cases s with
    | zero => exact Submodule.smul_mem _ _ S.vac_mem'
    | succ s =>
      have hl := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
      exact sub_mem (add_mem (hl _ _ _) (sum_mem fun e _ => S.prod_mem' _ (h i List.mem_cons_self a e) (hl _ _ _)))
        (Submodule.smul_mem _ _ (S.T_mem' (hl _ _ _)))

/-- **The entries of the coefficients have the same parities as the entries of the factors**: let `p` be the parities of
the matrix indices. If the entries `(a, b)` of the matrices `J i` for all `i` in the list have the parities `|a| + |b|`,
then so do the entries of the coefficients. -/
theorem miuraOf_homog {p : I → Parity} {l : List ι}
    (h : ∀ i ∈ l, ∀ a b, proj (𝕜 := R) (p a + p b) (J i a b) = J i a b) (s : ℕ) (a b : I) :
    proj (𝕜 := R) (p a + p b) (miuraOf J α l s a b) = miuraOf J α l s a b := by
  have h0 : ∀ l a b, proj (𝕜 := R) (p a + p b) (miuraOf J α l 0 a b) = miuraOf J α l 0 a b := fun l a b => by
    rw [miuraOf_zero, map_smul]
    by_cases e : a = b
    · rw [e, Parity.add_self, proj_vac]
    · rw [dl_ne e, zero_smul, zero_smul]
  induction l generalizing s a b with
  | nil =>
    cases s with
    | zero => exact h0 _ a b
    | succ s => exact map_zero _
  | cons i l ih =>
    cases s with
    | zero => exact h0 _ a b
    | succ s =>
      have hl := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
      have h1 : ∀ e, proj (𝕜 := R) (p a + p b) (prod (𝕜 := R) (-1) (J i a e) (miuraOf J α l s e b)) =
          prod (𝕜 := R) (-1) (J i a e) (miuraOf J α l s e b) := fun e => by
        have h2 : p a + p b = p a + p e + (p e + p b) := by cases p a <;> cases p e <;> cases p b <;> rfl
        rw [h2]
        exact isHomog_prod _ (h i List.mem_cons_self a e) (hl s e b)
      rw [miuraOf_cons_succ, map_sub, map_add, map_sum, map_smul, hl, isHomog_T (hl s a b)]
      simp only [h1]

end Definition

/-! ### Commuting factors -/

section Commuting

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V] {ι κ I : Type*}
  [DecidableEq I] [Fintype I] {J : ι → I → I → V} {J' : κ → I → I → V} {α β : R} {p : I → Parity}

/-- A vector `x` commutes with a vector `y` if all products `x₍ₙ₎y` with `n ≥ 0` vanish. If `x` is even or odd and
commutes with the entries of the matrices `J i` for all `i` in the list `l`, then `x` commutes with the coefficients
`Xₛ(l)`. -/
theorem prod_miuraOf_eq_zero_of_homogeneous {x : V} (hx : ∃ q, proj (𝕜 := R) q x = x) {l : List ι}
    (h : ∀ i ∈ l, ∀ (a b : I) (n : ℕ), prod (𝕜 := R) (n : ℤ) x (J i a b) = 0) (s : ℕ) (a b : I) (n : ℕ) :
    prod (𝕜 := R) (n : ℤ) x (miuraOf J α l s a b) = 0 :=
  miuraOf_mem J α (superCommutantOf R x hx) h s a b n

/-- If the factors of two products of operators commute with each other, then the coefficients of the two products
commute with each other. Here the entries `(a, b)` of the factors have the parities `|a| + |b|`. -/
theorem miuraOf_prod_miuraOf_eq_zero_of_homogeneous {l : List ι} {l' : List κ}
    (hJ : ∀ i ∈ l, ∀ a b, proj (𝕜 := R) (p a + p b) (J i a b) = J i a b)
    (hJ' : ∀ j ∈ l', ∀ a b, proj (𝕜 := R) (p a + p b) (J' j a b) = J' j a b)
    (h : ∀ i ∈ l, ∀ j ∈ l', ∀ (a b c d : I) (n : ℕ), prod (𝕜 := R) (n : ℤ) (J i a b) (J' j c d) = 0) (s t : ℕ)
    (a b c d : I) (n : ℕ) : prod (𝕜 := R) (n : ℤ) (miuraOf J α l s a b) (miuraOf J' β l' t c d) = 0 :=
  prod_miuraOf_eq_zero_of_homogeneous ⟨_, miuraOf_homog J α hJ s a b⟩ (fun j hj c d =>
    VertexAlgebraTools.super_prod_nonneg_symm (hJ' j hj c d) (miuraOf_homog J α hJ s a b)
      (prod_miuraOf_eq_zero_of_homogeneous ⟨_, hJ' j hj c d⟩
        (fun i hi a b => VertexAlgebraTools.super_prod_nonneg_symm (hJ i hi a b) (hJ' j hj c d) (h i hi j hj a b c d)) s
          a b)) t c d n

end Commuting

/-! ### The product formula -/

section Append

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]

/-- The derivatives of a multiple of the vacuum vanish. -/
private theorem iter_T_smul_vac (r : ℕ) (c : R) : ((T (𝕜 := R))^[r + 1]) (c • vac (𝕜 := R) (V := V)) = 0 := by
  rw [Function.iterate_succ_apply, map_smul, T_vac, smul_zero, iterate_map_zero]

/-- The sum `D_x(Y)ₖ = ∑_{r+q=k} (-α)ʳ C(x, r) ∂ʳY_q`. By the Leibniz rule
`(α∂)ˣ ∑_q (-1)^q Y_q (α∂)^{m-q} = ∑ₖ (-1)ᵏ D_x(Y)ₖ (α∂)^{x+m-k}`. -/
private def derivSum (α x : R) (Y : ℕ → V) (k : ℕ) : V :=
  ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, ((-α) ^ q.1 * genChoose x q.1) • ((T (𝕜 := R))^[q.1]) (Y q.2)

private theorem derivSum_zero (α x : R) (Y : ℕ → V) : derivSum α x Y 0 = Y 0 := by
  rw [derivSum, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, pow_zero, genChoose_zero_right, one_mul, one_smul,
    Function.iterate_zero_apply]

private theorem derivSum_zero_left (α : R) (Y : ℕ → V) (k : ℕ) : derivSum α 0 Y k = Y k := by
  cases k with
  | zero => exact derivSum_zero α 0 Y
  | succ k =>
    rw [derivSum, Finset.Nat.sum_antidiagonal_succ, Finset.sum_eq_zero fun q _ => by
      rw [genChoose_zero_succ, mul_zero, zero_smul], pow_zero, genChoose_zero_right, one_mul, one_smul, add_zero,
      Function.iterate_zero_apply]

/-- One more factor `α∂`: Pascal's identity. -/
private theorem derivSum_add_one (α x : R) (Y : ℕ → V) (k : ℕ) :
    derivSum α (x + 1) Y (k + 1) = derivSum α x Y (k + 1) - α • T (𝕜 := R) (derivSum α x Y k) := by
  rw [derivSum, derivSum, derivSum, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ, map_sum,
    Finset.smul_sum, add_sub_assoc, ← Finset.sum_sub_distrib]
  simp only [genChoose_zero_right]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← genChoose_succ_succ, map_smul, ← Function.iterate_succ_apply' (T (𝕜 := R)), pow_succ]
  module

/-- A vector that commutes with all `Y_q` commutes with `D_x(Y)ₖ`. -/
private theorem prod_derivSum_eq_zero (α x : R) {y : V} {Y : ℕ → V}
    (hY : ∀ q (n : ℕ), prod (𝕜 := R) (n : ℤ) y (Y q) = 0) (k n : ℕ) :
    prod (𝕜 := R) (n : ℤ) y (derivSum α x Y k) = 0 := by
  have hT : ∀ r q (n : ℕ), prod (𝕜 := R) (n : ℤ) y (((T (𝕜 := R))^[r]) (Y q)) = 0 := fun r q => by
    induction r with
    | zero => exact hY q
    | succ r ih => rw [Function.iterate_succ_apply']; exact prod_T_right_of_killed ih
  rw [derivSum, map_sum]
  exact Finset.sum_eq_zero fun q _ => by rw [map_smul, hT, smul_zero]

/-- The sum `∑_{p+k=s} Xₚ₍₋₁₎D_{x-p}(Y)ₖ`. This is the coefficient of `(-1)ˢ (α∂)^{x+m-s}` in the product of the
operators `∑ₚ (-1)ᵖ Xₚ (α∂)ˣ⁻ᵖ` and `∑_q (-1)^q Y_q (α∂)^{m-q}`. -/
private def mulSum (α x : R) (X Y : ℕ → V) (s : ℕ) : V :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal s, prod (𝕜 := R) (-1) (X p.1) (derivSum α (x - p.1) Y p.2)

private theorem mulSum_zero (α x : R) (X Y : ℕ → V) : mulSum α x X Y 0 = prod (𝕜 := R) (-1) (X 0) (Y 0) := by
  rw [mulSum, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, derivSum_zero]

/-- The product with an operator of order zero. -/
private theorem mulSum_of_eq_zero (α : R) {X : ℕ → V} (Y : ℕ → V) (hX : ∀ p, X (p + 1) = 0) (s : ℕ) :
    mulSum α 0 X Y s = prod (𝕜 := R) (-1) (X 0) (Y s) := by
  cases s with
  | zero => exact mulSum_zero α 0 X Y
  | succ s =>
    rw [mulSum, Finset.Nat.sum_antidiagonal_succ, Finset.sum_eq_zero fun p _ => by
      rw [hX, map_zero, LinearMap.zero_apply], add_zero, Nat.cast_zero, sub_zero, derivSum_zero_left]

/-- One more factor on the left, which changes the coefficients `X` to `X'`. -/
private theorem mulSum_add_one (α x : R) {X X' Z : ℕ → V} (Y : ℕ → V) (h0 : X' 0 = X 0)
    (h1 : ∀ p, X' (p + 1) = X (p + 1) + Z p - α • T (𝕜 := R) (X p)) (s : ℕ) : mulSum α (x + 1) X' Y (s + 1) =
      mulSum α x X Y (s + 1) + mulSum α x Z Y s - α • T (𝕜 := R) (mulSum α x X Y s) := by
  -- the terms with `X' - X`
  have h2 : mulSum α (x + 1) X' Y (s + 1) = mulSum α (x + 1) X Y (s + 1) + (mulSum α x Z Y s -
      α • mulSum α x (fun p => T (𝕜 := R) (X p)) Y s) := by
    simp only [mulSum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ, add_assoc, ← Finset.sum_add_distrib, h0]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [h1, show x + 1 - ((p.1 + 1 : ℕ) : R) = x - p.1 by push_cast; ring]
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]
    module
  -- Pascal's identity and the Leibniz rule for the terms with `X`
  have h3 : mulSum α (x + 1) X Y (s + 1) = mulSum α x X Y (s + 1) +
      (α • mulSum α x (fun p => T (𝕜 := R) (X p)) Y s - α • T (𝕜 := R) (mulSum α x X Y s)) := by
    simp only [mulSum, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    rw [Finset.Nat.sum_antidiagonal_succ', Finset.Nat.sum_antidiagonal_succ', add_assoc, ← Finset.sum_add_distrib,
      derivSum_zero, derivSum_zero]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show x + 1 - (p.1 : R) = x - p.1 + 1 by ring, derivSum_add_one, T_prod, map_sub, map_smul]
    module
  rw [h2, h3]
  module

/-- The normally ordered products with fields `jₑ` that commute with `Y`, summed over `e`. -/
private theorem mulSum_sum_prod (α x : R) {I : Type*} [Fintype I] {j : I → V} {X : I → ℕ → V} {Y : ℕ → V}
    (hj' : ∀ e, ∃ q, proj (𝕜 := R) q (j e) = j e) (hX' : ∀ e p, ∃ q, proj (𝕜 := R) q (X e p) = X e p)
    (hj : ∀ e q (n : ℕ), prod (𝕜 := R) (n : ℤ) (j e) (Y q) = 0)
    (hX : ∀ e p q (n : ℕ), prod (𝕜 := R) (n : ℤ) (X e p) (Y q) = 0) (s : ℕ) :
    mulSum α x (fun p => ∑ e, prod (𝕜 := R) (-1) (j e) (X e p)) Y s =
      ∑ e, prod (𝕜 := R) (-1) (j e) (mulSum α x (X e) Y s) := by
  simp only [mulSum, map_sum, LinearMap.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun p _ => ?_
  obtain ⟨q, hq⟩ := hj' e
  obtain ⟨r, hr⟩ := hX' e p.1
  exact VertexAlgebraTools.normal_assoc_of_killed hq hr (prod_derivSum_eq_zero _ _ (hj e) _)
    (prod_derivSum_eq_zero _ _ (hX e p.1) _)

variable {ι I : Type*} [DecidableEq I] [Fintype I]

/-- The matrix entry `(a, b)` of the coefficients `Xₛ(l)`, as a sequence. -/
private abbrev entry (J : ι → I → I → V) (α : R) (l : List ι) (a b : I) (s : ℕ) : V := miuraOf J α l s a b

variable {J : ι → I → I → V} {p : I → Parity} {l₁ l₂ : List ι}
  (hJ : ∀ i ∈ l₁ ++ l₂, ∀ a b, proj (𝕜 := R) (p a + p b) (J i a b) = J i a b)
  (h : ∀ i ∈ l₁, ∀ j ∈ l₂, ∀ (a b c d : I) (n : ℕ), prod (𝕜 := R) (n : ℤ) (J i a b) (J j c d) = 0)

include hJ h in
/-- The product formula in terms of the sums `mulSum`. -/
private theorem miuraOf_append_eq_mulSum (α : R) (s : ℕ) (a b : I) : miuraOf J α (l₁ ++ l₂) s a b =
    ∑ e, mulSum α l₁.length (entry J α l₁ a e) (entry J α l₂ e b) s := by
  induction l₁ generalizing s a b with
  | nil =>
    have h1 : ∀ e, mulSum α 0 (entry J α [] a e) (entry J α l₂ e b) s = dl R a e • miuraOf J α l₂ s e b := fun e => by
      rw [mulSum_of_eq_zero α _ fun _ => rfl, entry, miuraOf_zero, map_smul, LinearMap.smul_apply, vac_neg_one]
    simp only [List.length_nil, Nat.cast_zero, h1, sum_dl_smul, List.nil_append]
  | cons i l ih =>
    have hl : ∀ i ∈ l, ∀ j ∈ l₂, ∀ (a b c d : I) (n : ℕ), prod (𝕜 := R) (n : ℤ) (J i a b) (J j c d) = 0 :=
      fun i hi => h i (List.mem_cons_of_mem _ hi)
    have hJl : ∀ i ∈ l ++ l₂, ∀ a b, proj (𝕜 := R) (p a + p b) (J i a b) = J i a b :=
      fun i hi => hJ i (List.mem_cons_of_mem _ hi)
    have hl₁ : ∀ i ∈ l, ∀ a b, proj (𝕜 := R) (p a + p b) (J i a b) = J i a b :=
      fun i hi => hJl i (List.mem_append_left _ hi)
    have hl₂ : ∀ i ∈ l₂, ∀ a b, proj (𝕜 := R) (p a + p b) (J i a b) = J i a b :=
      fun i hi => hJl i (List.mem_append_right _ hi)
    cases s with
    | zero => simp only [mulSum_zero, miuraOf_zero, map_smul, LinearMap.smul_apply, vac_neg_one, sum_dl_smul']
    | succ s =>
      have h1 : ∀ e, mulSum α (i :: l).length (entry J α (i :: l) a e) (entry J α l₂ e b) (s + 1) =
          mulSum α l.length (entry J α l a e) (entry J α l₂ e b) (s + 1) +
          ∑ f, prod (𝕜 := R) (-1) (J i a f) (mulSum α l.length (entry J α l f e) (entry J α l₂ e b) s) -
          α • T (𝕜 := R) (mulSum α l.length (entry J α l a e) (entry J α l₂ e b) s) := fun e => by
        rw [List.length_cons, Nat.cast_succ, mulSum_add_one (X := entry J α l a e)
          (Z := fun p => ∑ f, prod (𝕜 := R) (-1) (J i a f) (entry J α l f e p)) α _ _ (by simp only [miuraOf_zero])
          fun p => miuraOf_cons_succ J α i l p a e, mulSum_sum_prod]
        · exact fun f => ⟨_, hJ i List.mem_cons_self a f⟩
        · exact fun f k => ⟨_, miuraOf_homog J α hl₁ k f e⟩
        · exact fun f q n => prod_miuraOf_eq_zero_of_homogeneous ⟨_, hJ i List.mem_cons_self a f⟩
            (h i List.mem_cons_self · · a f) _ _ _ _
        · exact fun f k q n => miuraOf_prod_miuraOf_eq_zero_of_homogeneous hl₁ hl₂ hl _ _ _ _ _ _ _
      rw [List.cons_append, miuraOf_cons_succ, ih hJl hl, ih hJl hl]
      simp only [ih hJl hl, h1, map_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.smul_sum]
      rw [Finset.sum_comm]

include hJ h in
/-- **The product formula.** Let the entries of the matrices `J i` and `J j` commute for all `i` in the list `l₁` and
all `j` in the list `l₂`, let the entries `(a, b)` have the parities `|a| + |b|`, and let `n` be the length of `l₁`.
Then

`Xₛ(l₁ ++ l₂)^{ab} = ∑_{p+r+q=s} (-α)ʳ C(n - p, r) ∑ₑ Xₚ(l₁)^{ae}₍₋₁₎ ∂ʳX_q(l₂)^{eb}`. -/
theorem miuraOf_append_of_homogeneous (α : R) (s : ℕ) (a b : I) :
    miuraOf J α (l₁ ++ l₂) s a b = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal s,
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.2, ((-α) ^ q.1 * genChoose ((l₁.length : R) - p.1) q.1) •
        ∑ e, prod (𝕜 := R) (-1) (miuraOf J α l₁ p.1 a e) (((T (𝕜 := R))^[q.1]) (miuraOf J α l₂ q.2 e b)) := by
  rw [miuraOf_append_eq_mulSum hJ h]
  simp only [mulSum, derivSum, map_sum, map_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_comm

include hJ h in
/-- The product formula for the coefficients of positive weight. The terms with `X₀(l₂) = 1` are written separately. -/
theorem miuraOf_append_succ_of_homogeneous (α : R) (s : ℕ) (a b : I) :
    miuraOf J α (l₁ ++ l₂) (s + 1) a b = miuraOf J α l₁ (s + 1) a b + ∑ p ∈ Finset.HasAntidiagonal.antidiagonal s,
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.2, ((-α) ^ q.1 * genChoose ((l₁.length : R) - p.1) q.1) •
        ∑ e, prod (𝕜 := R) (-1) (miuraOf J α l₁ p.1 a e)
          (((T (𝕜 := R))^[q.1]) (miuraOf J α l₂ (q.2 + 1) e b)) := by
  rw [miuraOf_append_of_homogeneous hJ h, Finset.Nat.sum_antidiagonal_succ']
  congr 1
  · rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp only [pow_zero, genChoose_zero_right, mul_one, one_smul, Function.iterate_zero_apply, miuraOf_zero, map_smul,
      prod_vac_neg_one, sum_dl_smul']
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.Nat.sum_antidiagonal_succ']
    simp only [miuraOf_zero, iter_T_smul_vac, map_zero, Finset.sum_const_zero, smul_zero, zero_add]

include hJ h in
/-- The product formula for the coefficients of positive weight. The terms with `X₀(l₁) = 1` and with `X₀(l₂) = 1` are
written separately:

`Xₛ₊₁(l₁ ++ l₂)^{ab} = Xₛ₊₁(l₁)^{ab} + ∑_{r+q=s} (-α)ʳ C(n, r) ∂ʳX_{q+1}(l₂)^{ab}`
`  + ∑_{p+r+q+1=s} (-α)ʳ C(n - (p + 1), r) ∑ₑ Xₚ₊₁(l₁)^{ae}₍₋₁₎ ∂ʳX_{q+1}(l₂)^{eb}`. -/
theorem miuraOf_append_split_of_homogeneous (α : R) (s : ℕ) (a b : I) :
    miuraOf J α (l₁ ++ l₂) (s + 1) a b = miuraOf J α l₁ (s + 1) a b +
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal s, ((-α) ^ q.1 * genChoose (l₁.length : R) q.1) •
        ((T (𝕜 := R))^[q.1]) (miuraOf J α l₂ (q.2 + 1) a b) +
      ∑ p ∈ Finset.range s, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal (s - (p + 1)),
        ((-α) ^ q.1 * genChoose ((l₁.length : R) - ((p + 1 : ℕ) : R)) q.1) •
          ∑ e, prod (𝕜 := R) (-1) (miuraOf J α l₁ (p + 1) a e)
            (((T (𝕜 := R))^[q.1]) (miuraOf J α l₂ (q.2 + 1) e b)) := by
  rw [miuraOf_append_succ_of_homogeneous hJ h, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ', add_assoc]
  simp only [miuraOf_zero, map_smul, LinearMap.smul_apply, vac_neg_one, sum_dl_smul, Nat.cast_zero, sub_zero,
    Nat.sub_zero]
  rw [add_comm (∑ q ∈ _, _) (∑ p ∈ _, _)]

/-- **One more factor on the right.** Let the entries of the matrix `J i` commute with those of `J j` for all `j` in the
list `l`, and let `n` be the length of `l`. Then

`Xₛ₊₁(l ++ [i])^{ab} = Xₛ₊₁(l)^{ab} + ∑_{p+r=s} (-α)ʳ C(n - p, r) ∑ₑ Xₚ(l)^{ae}₍₋₁₎ ∂ʳ(J i)^{eb}`. -/
theorem miuraOf_append_singleton_of_homogeneous {l : List ι} {i : ι}
    (hJ : ∀ j ∈ l ++ [i], ∀ a b, proj (𝕜 := R) (p a + p b) (J j a b) = J j a b)
    (h : ∀ j ∈ l, ∀ (a b c d : I) (n : ℕ), prod (𝕜 := R) (n : ℤ) (J j a b) (J i c d) = 0) (α : R) (s : ℕ) (a b : I) :
    miuraOf J α (l ++ [i]) (s + 1) a b = miuraOf J α l (s + 1) a b + ∑ p ∈ Finset.HasAntidiagonal.antidiagonal s,
      ((-α) ^ p.2 * genChoose ((l.length : R) - p.1) p.2) •
        ∑ e, prod (𝕜 := R) (-1) (miuraOf J α l p.1 a e) (((T (𝕜 := R))^[p.2]) (J i e b)) := by
  rw [miuraOf_append_succ_of_homogeneous hJ fun j hj k hk => List.mem_singleton.mp hk ▸ h j hj]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  -- only the coefficient of weight one of the operator `α∂ - J i` contributes
  rw [Finset.sum_eq_single (p.2, 0) (fun q hq hne => ?_) fun hp =>
    absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero _)) hp]
  · simp only [zero_add, miuraOf_singleton_one]
  · have hq' : [i].length < q.2 + 1 := by
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      refine Nat.succ_lt_succ (Nat.pos_of_ne_zero fun h0 => hne (Prod.ext ?_ h0))
      rwa [h0, add_zero] at hq
    simp only [miuraOf_eq_zero J α hq', iterate_map_zero, map_zero, Finset.sum_const_zero, smul_zero]

end Append

end RectangularW
