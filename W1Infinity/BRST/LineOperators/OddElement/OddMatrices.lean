module

public import VertexAlgebraTools.BRST.OddCharge
public import W1Infinity.BRST.LineOperators.OddElement.OddRows

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Contracted sums and the reduction by an odd zero mode

Let `f : V' → V` be a homomorphism of vertex superalgebras, and let `d ∈ V` be an odd vector whose zero mode `D` is a
differential that annihilates the image of `f` (`IsOddCharge f d`). A vector `x` of `V` *reduces* to a vector `u` of
`V'` if `x = f(u) + Dy` for some `y`. In the applications `V` belongs to an index set with additional pairs of indices
`i_t`, `o_t`, and `V'` to the index set `I` without them. Many vectors are defined by sums over all indices. This file
compares the sums over the larger index set with the sums over `I`.

* `MatrixReduces f d p π σ B B'`: the vectors `B_rs` of `V`, for rows `r`, `s` of the larger index set, have the
  parities `π + |r| + |s|`, they satisfy

      D B_rs = B_{up r, s} - (-1)^{σ+|r|+|s|} B_{r, down s},

  and for two old rows `r`, `s` the vector `B_rs` reduces to the vector `B'_rs` of `V'`. Here `up` is the shift
  `o_t ↦ i_t` of the rows, and `down` its inverse. A term is zero if the shifted row does not exist. For `σ = 0` this is
  the formula for the supercommutator of `∑_t E_{i_t o_t}` with the matrix units `E_rs`.
* `MatrixReduces.loop`, `MatrixReduces.oppLoop`: **matrix products.** Let `σ = π` for the matrix `B`, and let the
  coefficients satisfy `c(o_t) = -c(i_t)`. Then the sums `∑_a c(a) B_ra₍ₘ₎C_as` over all rows `a`, and the sums with the
  factors in the opposite order, form a matrix with the same property. For old rows `r`, `s` they reduce to the sums
  over the old rows `a`.
* `MatrixReduces.T`, `MatrixReduces.map`: derivatives, and homomorphisms of vertex superalgebras.
* `MatrixReduces.trace`: **traces.** The sum `∑_a c(a) B_aa` over the rows of the larger index set reduces to the sum
  over the rows of the smaller one, if `c(o_t) = (-1)^σ c(i_t)`.

*Proof.* In the derivative of `∑_a c(a) B_ra₍ₘ₎C_as` the terms cancel in which `D` acts on the index `a`. For old rows
`r`, `s` the additional terms of the sum are exact:

    c(i_t) B_{r i_t}₍ₘ₎C_{i_t s} + c(o_t) B_{r o_t}₍ₘ₎C_{o_t s} = ±c(i_t) D(B_{r i_t}₍ₘ₎C_{o_t s}).

In the same way `B_{i_t i_t} + (-1)^σ B_{o_t o_t} = D B_{o_t i_t}`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools VertexSuperAlgebra

variable {K V V' : Type*} [CommRing K] [Algebra ℚ K] [AddCommGroup V] [Module K V] [VertexSuperAlgebra K V]
  [AddCommGroup V'] [Module K V'] [VertexSuperAlgebra K V'] {I T : Type*} {n : ℕ}

/-- **Matrices of vectors that reduce to matrices for the smaller index set.** The entry `B r s` has the parity
`π + |r| + |s|`. The zero mode `D` of `d` acts by `D B_rs = B_{up r, s} - (-1)^{σ+|r|+|s|} B_{r, down s}`, where a term
is zero if the shifted row does not exist. For two old rows `B_rs = f(B'_rs) + Dy` for some `y`. The parity `σ`
determines the sign in the second term. For `σ = 0` the vectors transform as the matrix units under the supercommutator
with `∑_t E_{i_t o_t}`. -/
structure MatrixReduces (f : VertexAlgHom K V' V) (d : V) (p : I → Parity) (π σ : Parity)
    (B : Row n (WithPairs I T) → Row n (WithPairs I T) → V) (B' : Row n I → Row n I → V') : Prop where
  /-- The parity of the entries. -/
  par : ∀ r s, proj (𝕜 := K) (π + (rowParity (pairsParity p) r + rowParity (pairsParity p) s)) (B r s) = B r s
  /-- The action of the zero mode of `d` on the entries. -/
  zeroMode : ∀ r s, prod (𝕜 := K) 0 d (B r s) = (rowShift.up r).elim 0 (fun r' => B r' s) -
    Parity.koszulSign K .odd (σ + (rowParity (pairsParity p) r + rowParity (pairsParity p) s)) •
      (rowShift.down s).elim 0 fun s' => B r s'
  /-- The entries with two old rows reduce to the entries of `B'`. -/
  reduces : ∀ r s, ReducesModExact f d (B (oldRow r) (oldRow s)) (B' r s)

omit [Algebra ℚ K] in
/-- The signs for two factors with a common index. -/
private theorem sign_mul (a b x y z : Parity) : Parity.koszulSign K .odd (a + (x + y)) *
    Parity.koszulSign K .odd (b + (y + z)) = Parity.koszulSign K .odd (a + b + (x + z)) := by
  cases a <;> cases b <;> cases x <;> cases y <;> cases z <;> simp

omit [Algebra ℚ K] in
/-- The sign for an even and for an odd index. -/
private theorem sign_odd (a x : Parity) : Parity.koszulSign K .odd (a + (x + Parity.odd)) =
    -Parity.koszulSign K .odd (a + (x + Parity.even)) := by
  cases a <;> cases x <;> simp

omit [Algebra ℚ K] in
/-- The signs in the opposite matrix product: the terms with the derivative on the contracted index. -/
private theorem oppSign_even_odd (c : K) (a b x y : Parity) :
    -c * Parity.koszulSign K (a + (x + Parity.odd)) (b + (Parity.odd + y)) =
      c * Parity.koszulSign K (a + (x + Parity.even)) (b + (Parity.even + y)) *
        Parity.koszulSign K .odd (b + (Parity.even + y)) * Parity.koszulSign K .odd (a + (x + Parity.even)) := by
  cases a <;> cases b <;> cases x <;> cases y <;> simp

omit [Algebra ℚ K] in
/-- The signs in the opposite matrix product: the terms with the derivative on the first index. -/
private theorem oppSign_left (a b x y : Parity) :
    Parity.koszulSign K (a + (Parity.odd + x)) (b + (x + y)) * Parity.koszulSign K .odd (b + (x + y)) =
      Parity.koszulSign K (a + (Parity.even + x)) (b + (x + y)) := by
  cases a <;> cases b <;> cases x <;> cases y <;> simp

omit [Algebra ℚ K] in
/-- The signs in the opposite matrix product: the terms with the derivative on the last index. -/
private theorem oppSign_right (a b e x y : Parity) :
    Parity.koszulSign K (a + (x + y)) (b + (y + Parity.even)) * Parity.koszulSign K .odd (e + (y + Parity.even)) =
      Parity.koszulSign K .odd (a + e + (x + Parity.even)) *
        Parity.koszulSign K (a + (x + y)) (b + (y + Parity.odd)) := by
  cases a <;> cases b <;> cases e <;> cases x <;> cases y <;> simp

omit [Algebra ℚ K] in
/-- The signs in the opposite matrix product: the exact terms. -/
private theorem oppSign_exact (c : K) (a b x y : Parity) :
    -(c * Parity.koszulSign K (a + (x + Parity.even)) (b + (Parity.even + y)) *
      Parity.koszulSign K .odd (b + (Parity.odd + y)) * Parity.koszulSign K .odd (a + (x + Parity.even))) =
        -c * Parity.koszulSign K (a + (x + Parity.odd)) (b + (Parity.odd + y)) := by
  cases a <;> cases b <;> cases x <;> cases y <;> simp

namespace MatrixReduces

variable {f : VertexAlgHom K V' V} {d : V} {p : I → Parity} {π π' σ σ' : Parity}
  {B C : Row n (WithPairs I T) → Row n (WithPairs I T) → V} {B' C' : Row n I → Row n I → V'}

/-- The derivatives of the entries. -/
protected theorem T (hB : MatrixReduces f d p π σ B B') :
    MatrixReduces f d p π σ (fun r s => VertexSuperAlgebra.T (𝕜 := K) (B r s)) fun r s =>
      VertexSuperAlgebra.T (𝕜 := K) (B' r s) where
  par r s := isHomog_T (hB.par r s)
  zeroMode r s := by
    rw [prod_T_right, Int.cast_zero, zero_smul, add_zero, hB.zeroMode, map_sub, map_smul]
    rcases rowShift.up r with _ | r' <;> rcases rowShift.down s with _ | s' <;> simp
  reduces r s := (hB.reduces r s).T

/-- The images of the entries under a homomorphism `g : V → W`. Let `g'` and `f₁` be homomorphisms with `g f = f₁ g'`.
Then the matrix `g(B)` reduces to the matrix `g'(B')` for `f₁` and the vector `g(d)`. -/
theorem map {W W' : Type*} [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W] [AddCommGroup W'] [Module K W']
    [VertexSuperAlgebra K W'] {g : VertexAlgHom K V W} {g' : VertexAlgHom K V' W'} {f₁ : VertexAlgHom K W' W}
    (hg : ∀ u, g (f u) = f₁ (g' u)) (hB : MatrixReduces f d p π σ B B') :
    MatrixReduces f₁ (g d) p π σ (fun r s => g (B r s)) fun r s => g' (B' r s) where
  par r s := by rw [← g.map_proj, hB.par]
  zeroMode r s := by
    rw [← g.map_prod, hB.zeroMode, map_sub, map_smul]
    rcases rowShift.up r with _ | r' <;> rcases rowShift.down s with _ | s' <;> simp
  reduces r s := (hB.reduces r s).map hg

variable (h : IsOddCharge f d)
include h

/-- The zero mode of `d` on a product of two entries. -/
private theorem zeroMode_prod (hB : MatrixReduces f d p π σ B B') (hC : MatrixReduces f d p π' σ' C C') (m : ℤ)
    (r a b s : Row n (WithPairs I T)) : prod (𝕜 := K) 0 d (prod (𝕜 := K) m (B r a) (C b s)) =
      ((rowShift.up r).elim 0 (fun r' => prod (𝕜 := K) m (B r' a) (C b s)) -
        Parity.koszulSign K .odd (σ + (rowParity (pairsParity p) r + rowParity (pairsParity p) a)) •
          (rowShift.down a).elim 0 fun a' => prod (𝕜 := K) m (B r a') (C b s)) +
      Parity.koszulSign K .odd (π + (rowParity (pairsParity p) r + rowParity (pairsParity p) a)) •
        ((rowShift.up b).elim 0 (fun b' => prod (𝕜 := K) m (B r a) (C b' s)) -
          Parity.koszulSign K .odd (σ' + (rowParity (pairsParity p) b + rowParity (pairsParity p) s)) •
            (rowShift.down s).elim 0 fun s' => prod (𝕜 := K) m (B r a) (C b s')) := by
  rw [prod_zero_deriv (𝕜 := K) _ m h.odd (hB.par r a), hB.zeroMode, hC.zeroMode]
  rcases rowShift.up r with _ | r' <;> rcases rowShift.down a with _ | a' <;> rcases rowShift.up b with _ | b' <;>
    rcases rowShift.down s with _ | s' <;> simp

variable [Fintype I] [Fintype T]

/-- **Matrix products.** Let `σ = π` for the matrix `B`, and let the coefficients satisfy `c(o_t) = -c(i_t)`. Then the
matrix `∑_a c(a) B_ra₍ₘ₎C_as`, with a sum over all rows `a` of the larger index set, reduces to the matrix
`∑_a c(a) B'_ra₍ₘ₎C'_as`, with a sum over the rows of the smaller one. -/
theorem loop (hB : MatrixReduces f d p π π B B') (hC : MatrixReduces f d p π' σ C C')
    {c : Row n (WithPairs I T) → K} (hc : ∀ t, c (oddRow t) = -c (evenRow t)) (m : ℤ) :
    MatrixReduces f d p (π + π') (π + σ) (fun r s => ∑ a, c a • prod (𝕜 := K) m (B r a) (C a s))
      fun r s => ∑ a : Row n I, c (oldRow a) • prod (𝕜 := K) m (B' r a) (C' a s) where
  par r s := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul]
    congr 1
    have h1 := isHomog_prod (𝕜 := K) m (hB.par r a) (hC.par a s)
    have h2 : ∀ x y z u v : Parity, x + (z + u) + (y + (u + v)) = x + y + (z + v) := fun x y z u v => by
      cases x <;> cases y <;> cases z <;> cases u <;> cases v <;> rfl
    rwa [h2] at h1
  zeroMode r s := by
    -- the terms in which `D` acts on the index `a` cancel
    have h1 : ∑ a, c a • Parity.koszulSign K .odd (π + (rowParity (pairsParity p) r + rowParity (pairsParity p) a)) •
        (rowShift.down a).elim 0 (fun a' => prod (𝕜 := K) m (B r a') (C a s)) =
          ∑ a, c a • Parity.koszulSign K .odd (π + (rowParity (pairsParity p) r + rowParity (pairsParity p) a)) •
            (rowShift.up a).elim 0 fun a' => prod (𝕜 := K) m (B r a) (C a' s) := by
      rw [sum_rows, sum_rows]
      congr 1
      · exact Finset.sum_congr rfl fun a _ => by rw [(rowShift_oldRow a).1, (rowShift_oldRow a).2]; rfl
      · refine Finset.sum_congr rfl fun t _ => ?_
        change _ • _ • prod (𝕜 := K) m (B r (oddRow t)) (C (evenRow t) s) + _ • _ • (0 : V) =
          _ • _ • (0 : V) + _ • _ • prod (𝕜 := K) m (B r (oddRow t)) (C (evenRow t) s)
        rw [hc, smul_zero, smul_zero, smul_zero, smul_zero, add_zero, zero_add, smul_smul, smul_smul]
        congr 1
        exact (neg_mul_neg _ _).symm.trans (congrArg (-c (evenRow t) * ·) (sign_odd π _).symm)
    rw [map_sum]
    simp only [map_smul, hB.zeroMode_prod h hC, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [h1, sub_add_sub_cancel]
    congr 1
    · rcases rowShift.up r with _ | r' <;> simp
    · rcases rowShift.down s with _ | s'
      · simp
      · simp only [Option.elim_some]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [smul_smul (Parity.koszulSign K _ _) (Parity.koszulSign K _ _), sign_mul, smul_comm]
  reduces r s := by
    rw [sum_rows]
    have h1 : ReducesModExact f d (∑ a : Row n I, c (oldRow a) • prod (𝕜 := K) m (B (oldRow r) (oldRow a))
        (C (oldRow a) (oldRow s))) (∑ a : Row n I, c (oldRow a) • prod (𝕜 := K) m (B' r a) (C' a s)) :=
      ReducesModExact.sum _ fun a _ => (h.reduces_prod (hB.reduces r a) (hC.reduces a s) m).smul _
    -- the additional terms are exact
    have h2 : ∑ t : T, (c (evenRow t) • prod (𝕜 := K) m (B (oldRow r) (evenRow t)) (C (evenRow t) (oldRow s)) +
        c (oddRow t) • prod (𝕜 := K) m (B (oldRow r) (oddRow t)) (C (oddRow t) (oldRow s))) =
          prod (𝕜 := K) 0 d (∑ t : T, (c (evenRow t) * Parity.koszulSign K .odd (π + rowParity (pairsParity p)
            (oldRow (T := T) r))) • prod (𝕜 := K) m (B (oldRow r) (evenRow t)) (C (oddRow t) (oldRow s))) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_smul, hB.zeroMode_prod h hC, (rowShift_oldRow r).1, (rowShift_oldRow s).2]
      change _ = _ • ((0 - Parity.koszulSign K .odd (π + (_ + Parity.even)) •
        prod (𝕜 := K) m (B (oldRow r) (oddRow t)) (C (oddRow t) (oldRow s))) +
          Parity.koszulSign K .odd (π + (_ + Parity.even)) • (prod (𝕜 := K) m (B (oldRow r) (evenRow t))
            (C (evenRow t) (oldRow s)) - _ • (0 : V)))
      rw [hc, Parity.add_even]
      have h3 := Parity.koszulSign_mul_self K .odd (π + rowParity (pairsParity p) (oldRow (T := T) r))
      set x := Parity.koszulSign K .odd (π + rowParity (pairsParity p) (oldRow (T := T) r))
      linear_combination (norm := module) -(c (evenRow t) * h3) • prod (𝕜 := K) m (B (oldRow r) (evenRow t))
        (C (evenRow t) (oldRow s)) + (c (evenRow t) * h3) • prod (𝕜 := K) m (B (oldRow r) (oddRow t))
          (C (oddRow t) (oldRow s))
    rw [h2]
    exact h1.add_exact _

/-- **Matrix products in the opposite order.** Let `σ = π` for the matrix `B`, and let the coefficients satisfy
`c(o_t) = -c(i_t)`. Then the matrix `∑_a ± c(a) C_as₍ₘ₎B_ra`, with a sum over all rows `a` of the larger index set,
reduces to the matrix `∑_a ± c(a) C'_as₍ₘ₎B'_ra`, with a sum over the rows of the smaller one. The sign is the sign for
the exchange of the two factors. -/
theorem oppLoop (hB : MatrixReduces f d p π π B B') (hC : MatrixReduces f d p π' σ C C')
    {c : Row n (WithPairs I T) → K} (hc : ∀ t, c (oddRow t) = -c (evenRow t)) (m : ℤ) :
    MatrixReduces f d p (π + π') (π + σ)
      (fun r s => ∑ a, (c a * Parity.koszulSign K (π + (rowParity (pairsParity p) r + rowParity (pairsParity p) a))
        (π' + (rowParity (pairsParity p) a + rowParity (pairsParity p) s))) • prod (𝕜 := K) m (C a s) (B r a))
      fun r s => ∑ a : Row n I, (c (oldRow a) * Parity.koszulSign K (π + (rowParity p r + rowParity p a))
        (π' + (rowParity p a + rowParity p s))) • prod (𝕜 := K) m (C' a s) (B' r a) where
  par r s := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul]
    congr 1
    have h1 := isHomog_prod (𝕜 := K) m (hC.par a s) (hB.par r a)
    have h2 : ∀ x y z u v : Parity, x + (u + v) + (y + (z + u)) = y + x + (z + v) := fun x y z u v => by
      cases x <;> cases y <;> cases z <;> cases u <;> cases v <;> rfl
    rwa [h2] at h1
  zeroMode r s := by
    -- the terms in which `D` acts on the index `a` cancel
    have h1 : ∑ a, (c a * Parity.koszulSign K (π + (rowParity (pairsParity p) r + rowParity (pairsParity p) a))
        (π' + (rowParity (pairsParity p) a + rowParity (pairsParity p) s))) •
          (rowShift.up a).elim 0 (fun a' => prod (𝕜 := K) m (C a' s) (B r a)) =
      ∑ a, (c a * Parity.koszulSign K (π + (rowParity (pairsParity p) r + rowParity (pairsParity p) a))
        (π' + (rowParity (pairsParity p) a + rowParity (pairsParity p) s))) •
          Parity.koszulSign K .odd (π' + (rowParity (pairsParity p) a + rowParity (pairsParity p) s)) •
            Parity.koszulSign K .odd (π + (rowParity (pairsParity p) r + rowParity (pairsParity p) a)) •
              (rowShift.down a).elim 0 fun a' => prod (𝕜 := K) m (C a s) (B r a') := by
      rw [sum_rows, sum_rows]
      congr 1
      · exact Finset.sum_congr rfl fun a _ => by rw [(rowShift_oldRow a).1, (rowShift_oldRow a).2]; simp
      · refine Finset.sum_congr rfl fun t _ => ?_
        change _ • (0 : V) + _ • prod (𝕜 := K) m (C (evenRow t) s) (B r (oddRow t)) =
          _ • _ • _ • prod (𝕜 := K) m (C (evenRow t) s) (B r (oddRow t)) + _ • _ • _ • (0 : V)
        rw [hc, smul_zero, smul_zero, smul_zero, smul_zero, add_zero, zero_add, smul_smul, smul_smul]
        congr 1
        exact oppSign_even_odd (c (evenRow t)) π π' _ _
    rw [map_sum]
    simp only [map_smul, hC.zeroMode_prod h hB, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [h1]
    rw [show ∀ x y z : V, x - y + (z - x) = z - y by intros; abel]
    congr 1
    · rcases hr : rowShift.up r with _ | r'
      · simp
      · simp only [Option.elim_some]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [smul_smul, mul_assoc, (rowParity_up p hr).1, (rowParity_up p hr).2]
        congr 2
        exact oppSign_left _ _ _ _
    · rcases hs : rowShift.down s with _ | s'
      · simp
      · simp only [Option.elim_some]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [smul_smul, smul_smul, mul_assoc, mul_left_comm (Parity.koszulSign K .odd _) (c a),
          (rowParity_down p hs).1, (rowParity_down p hs).2]
        congr 2
        exact oppSign_right _ _ _ _ _
  reduces r s := by
    rw [sum_rows]
    have h1 : ReducesModExact f d (∑ a : Row n I, (c (oldRow a) * Parity.koszulSign K (π + (rowParity (pairsParity p)
        (oldRow (T := T) r) + rowParity (pairsParity p) (oldRow (T := T) a))) (π' + (rowParity (pairsParity p)
          (oldRow (T := T) a) + rowParity (pairsParity p) (oldRow (T := T) s)))) •
            prod (𝕜 := K) m (C (oldRow a) (oldRow s)) (B (oldRow r) (oldRow a)))
        (∑ a : Row n I, (c (oldRow a) * Parity.koszulSign K (π + (rowParity p r + rowParity p a))
          (π' + (rowParity p a + rowParity p s))) • prod (𝕜 := K) m (C' a s) (B' r a)) :=
      ReducesModExact.sum _ fun a _ => by
        rw [rowParity_oldRow, rowParity_oldRow, rowParity_oldRow]
        exact (h.reduces_prod (hC.reduces a s) (hB.reduces r a) m).smul _
    -- the additional terms are exact
    refine Eq.subst (motive := fun x => ReducesModExact f d x _) ?_ (h1.add_exact (∑ t : T, (c (evenRow t) *
      Parity.koszulSign K (π + (rowParity (pairsParity p) (oldRow (T := T) r) + Parity.even))
        (π' + (Parity.even + rowParity (pairsParity p) (oldRow (T := T) s)))) •
          prod (𝕜 := K) m (C (oddRow t) (oldRow s)) (B (oldRow r) (evenRow t))))
    congr 1
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_smul, hC.zeroMode_prod h hB, (rowShift_oldRow r).1, (rowShift_oldRow s).2]
    change _ • (prod (𝕜 := K) m (C (evenRow t) (oldRow s)) (B (oldRow r) (evenRow t)) - _ • (0 : V) +
      Parity.koszulSign K .odd (π' + (Parity.odd + _)) • (0 - Parity.koszulSign K .odd (π + (_ + Parity.even)) •
        prod (𝕜 := K) m (C (oddRow t) (oldRow s)) (B (oldRow r) (oddRow t)))) =
          _ • prod (𝕜 := K) m (C (evenRow t) (oldRow s)) (B (oldRow r) (evenRow t)) + (c (oddRow t) *
            Parity.koszulSign K (π + (_ + Parity.odd)) (π' + (Parity.odd + _))) •
              prod (𝕜 := K) m (C (oddRow t) (oldRow s)) (B (oldRow r) (oddRow t))
    rw [smul_zero, sub_zero, zero_sub, smul_add, smul_neg, smul_neg, smul_smul, smul_smul, ← neg_smul, hc]
    congr 2
    exact oppSign_exact (c (evenRow t)) π π' _ _

omit h in
/-- **Traces.** If the coefficients satisfy `c(o_t) = (-1)^σ c(i_t)`, then the sum `∑_a c(a) B_aa` over the rows of the
larger index set reduces to the sum `∑_a c(a) B'_aa` over the rows of the smaller one. -/
theorem trace (hB : MatrixReduces f d p π σ B B') {c : Row n (WithPairs I T) → K}
    (hc : ∀ t, c (oddRow t) = Parity.koszulSign K .odd σ * c (evenRow t)) :
    ReducesModExact f d (∑ a, c a • B a a) (∑ a : Row n I, c (oldRow a) • B' a a) := by
  rw [sum_rows]
  have h1 : ReducesModExact f d (∑ a : Row n I, c (oldRow a) • B (oldRow a) (oldRow a))
      (∑ a : Row n I, c (oldRow a) • B' a a) := ReducesModExact.sum _ fun a _ => (hB.reduces a a).smul _
  refine Eq.subst (motive := fun x => ReducesModExact f d x _) ?_
    (h1.add_exact (∑ t : T, c (evenRow t) • B (oddRow t) (evenRow t)))
  congr 1
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_smul, hB.zeroMode]
  change _ • (B (evenRow t) (evenRow t) - Parity.koszulSign K .odd (σ + (Parity.odd + Parity.even)) •
    B (oddRow t) (oddRow t)) = _
  rw [hc, smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 2
  cases σ <;> simp

end MatrixReduces

end W1Infinity.BRST.Hook
