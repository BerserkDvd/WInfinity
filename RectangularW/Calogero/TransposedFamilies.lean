module

public import RectangularW.Calogero.MiuraFamilies
public import RectangularW.Miura.DualRealization

import VertexAlgebraTools.Basic.LowPoles
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The transposed Miura family

Let the fields `tₛ` be a Miura family with matrix coefficients for the vectors `u^{ab}` and `v^{ab}` of a vertex
algebra, with the matrices `X^{ab}` (`RectangularW.Calogero.MiuraFamilies`). Let `∑ₐ X^{aa}` be the number `τ`, let
`tr u = ∑ₐ u^{aa}`, and let `κ` be a number.

* `IsMatrixMiura.transpose`: **the same fields are a Miura family for the vectors** `-(u^{ba} + κδ_ab tr u)` and
  `ε₁(uu)^{ba} - v^{ba} + ε₁κ u^{ba} tr u`, `a ≠ b`, up to multiples of the derivative `∂u^{ba}`, with the matrices
  `-X^{ba} - κτδ_ab`. The mass and the exponent do not change.
* `IsMatrixMiura.map`: homomorphisms of vertex algebras preserve Miura families.

If `X^{ab} = E_ba + κ'δ_ab`, the new matrices are `-E_ab` up to multiples of the identity matrix. So the transposition
exchanges the two kinds of `RectangularW.Calogero.KindFamilies`. The vectors in the theorem are those that the duality
of `W_{1+∞}` with matrix coefficients, composed with the conjugation, assigns to the generators of weight one and two.

*Proof.* The zero mode of a normally ordered product is computed with
`(x₍₋₁₎y)₍₀₎ = ∑_{k≥0} (x₍₋₁₋ₖ₎y₍ₖ₎ + y₍₋₁₋ₖ₎x₍ₖ₎)`. In `ε₁(uu)^{ba} - v^{ba}` one half of the terms with a current of
the first product cancels against the terms with a current of `v^{ba}`. The other half are the terms with a current for
the new family, with the matrices on the other side of the sum over the matrix index.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra
open Finset (range)

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]
  {I : Type*} [Fintype I] [DecidableEq I]

/-- `P m a b` is the product `a₍ₘ₎b`. -/
local notation "P" => prod (𝕜 := R) (V := V)

namespace IsMatrixMiura

variable {ε₁ : R} {u v : I → I → V} {X : I → I → Matrix I I R} {e lam : R} {t : ℕ → I → I → V}
  (H : IsMatrixMiura ε₁ u v X e lam t)
include H

/-- Homomorphisms of vertex algebras preserve Miura families. -/
theorem map {W : Type*} [AddCommGroup W] [Module R W] [VertexAlgebra R W] (f : VertexAlgHom R V W) :
    IsMatrixMiura ε₁ (fun a b => f (u a b)) (fun a b => f (v a b)) X e lam fun s a b => f (t s a b) where
  leading c d := by rw [H.leading, map_smul, VertexAlgHom.map_vac]
  current a b s k hk c d := by
    rw [← VertexAlgHom.map_prod, H.current a b hk, map_sub, map_smul, apply_ite f, map_zero, map_constMul,
      map_mulConst]
  current_of_lt a b s k hk c d := by rw [← VertexAlgHom.map_prod, H.current_of_lt a b hk, map_zero]
  charge {a b} hab s c d := by
    rw [← VertexAlgHom.map_prod, H.charge hab]
    simp only [map_add, map_sub, map_smul, map_sum, VertexAlgHom.map_T, VertexAlgHom.map_prod, map_constMul,
      map_mulConst]

/-- The products of the trace of the fields `u^{ab}` with the family, if `∑ₐ X^{aa}` is the number `τ`. -/
theorem trace_current {τ : R} (hX : ∑ a, X a a = τ • 1) {s k : ℕ} (hk : k ≤ s) (c d : I) :
    P k (matTrace u) (t s c d) = (if k = 0 then τ • t s c d else 0) - (poleNum e lam s k * τ) • t (s - k) c d := by
  have h1 (y : I → I → V) : ∑ a, constMul (X a a) y c d = τ • y c d := by
    rw [← constMul_smul_one, ← hX]
    simp only [constMul, Matrix.sum_apply, Finset.sum_smul]
    exact Finset.sum_comm
  have h2 (y : I → I → V) : ∑ a, mulConst y (X a a) c d = τ • y c d := by
    rw [← mulConst_smul_one, ← hX]
    simp only [mulConst, Matrix.sum_apply, Finset.sum_smul]
    exact Finset.sum_comm
  rw [matTrace, map_sum, LinearMap.sum_apply, Finset.sum_congr rfl fun a _ => H.current a a hk c d,
    Finset.sum_sub_distrib, ← Finset.smul_sum, h2, smul_smul]
  split_ifs
  · rw [h1]
  · rw [Finset.sum_const_zero]

/-- The trace of the fields `u^{ab}` has no poles of higher order. -/
theorem trace_current_of_lt {s k : ℕ} (hk : s < k) (c d : I) : P k (matTrace u) (t s c d) = 0 := by
  rw [matTrace, map_sum, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun a _ => H.current_of_lt a a hk c d

omit [Algebra ℚ R] [VertexAlgebra R V] H in
/-- A sum over a matrix index with two Kronecker symbols. -/
private theorem sum_dl_dl {a b : I} (hab : a ≠ b) (r₁ r₂ r₃ : R) (A B C D' : I → V) :
    ∑ f, (A f + (r₁ * dl R a f) • B f + (dl R b f * r₂) • C f + (r₃ * (dl R b f * dl R a f)) • D' f) =
      ∑ f, A f + r₁ • B a + r₂ • C b := by
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_eq_single_of_mem (f := fun f => (r₁ * dl R a f) • B f) a (Finset.mem_univ a) fun f _ hf => by
      rw [dl_ne hf.symm, mul_zero, zero_smul],
    Finset.sum_eq_single_of_mem (f := fun f => (dl R b f * r₂) • C f) b (Finset.mem_univ b) fun f _ hf => by
      rw [dl_ne hf.symm, zero_mul, zero_smul],
    Finset.sum_eq_zero (f := fun f => (r₃ * (dl R b f * dl R a f)) • D' f) fun f _ => by
      by_cases hf : a = f
      · subst hf; rw [dl_ne hab.symm, zero_mul, mul_zero, zero_smul]
      · rw [dl_ne hf, mul_zero, mul_zero, zero_smul],
    dl_self, dl_self, mul_one, one_mul, add_zero]

/-- **The transposed family.** Let `∑ₐ X^{aa} = τ`, and let `tr` be the trace of the fields `u^{ab}`. The same fields
`tₛ` are a Miura family for the vectors `-(u^{ba} + κ δ_ab tr)` and `ε₁(uu)^{ba} - v^{ba} + ε₁κ u^{ba} tr`, `a ≠ b`, up
to a multiple of a derivative, with the matrices `-X^{ba} - κτ δ_ab`. -/
theorem transpose {τ κ : R} (hX : ∑ a, X a a = τ • 1) {v' : I → I → V} (hv' : ∀ a b, a ≠ b → ∃ r : R, v' a b =
      ε₁ • matMul R u u b a - v b a + (ε₁ * κ) • P (-1) (u b a) (matTrace u) + r • T (𝕜 := R) (u b a)) :
    IsMatrixMiura ε₁ (fun a b => -dualOne κ u b a) v' (fun a b => -X b a + (-(κ * τ) * dl R a b) • 1) e lam t where
  leading := H.leading
  current_of_lt a b s k hk c d := by
    rw [dualOne, map_neg, LinearMap.neg_apply, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      H.current_of_lt b a hk, H.trace_current_of_lt hk, smul_zero, add_zero, neg_zero]
  current a b s k hk c d := by
    rw [dualOne, map_neg, LinearMap.neg_apply, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      H.current b a hk, H.trace_current hX hk, constMul_add, mulConst_add, constMul_neg, mulConst_neg,
        constMul_smul_one,
      mulConst_smul_one, dl_comm b a]
    split_ifs <;> module
  charge {a b} hab s c d := by
    obtain ⟨r, hr⟩ := hv' a b hab
    let p (k : ℕ) : R := poleNum e lam s k
    let δ (k : ℕ) : R := if k = 0 then 1 else 0
    let x : V := t s c d
    -- the products with the zero modes of normally ordered products
    have hcur (a b : I) {k : ℕ} (hk : k ∈ range (s + 1)) : P k (u a b) x =
        δ k • constMul (X a b) (t s) c d - p k • mulConst (t (s - k)) (X a b) c d := by
      rw [H.current a b (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      simp only [δ, ite_smul, one_smul, zero_smul]
      rfl
    have htr {k : ℕ} (hk : k ∈ range (s + 1)) : P k (matTrace u) x = (δ k * τ) • x - (p k * τ) • t (s - k) c d := by
      rw [H.trace_current hX (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      simp only [δ, ite_mul, one_mul, zero_mul, ite_smul, zero_smul]
      rfl
    have h1 (f : I) : P 0 (P (-1) (u b f) (u f a)) x = ∑ k ∈ range (s + 1),
        (P (-1 - (k : ℤ)) (u b f) (δ k • constMul (X f a) (t s) c d - p k • mulConst (t (s - k)) (X f a) c d) +
          P (-1 - (k : ℤ)) (u f a) (δ k • constMul (X b f) (t s) c d - p k • mulConst (t (s - k)) (X b f) c d)) := by
      rw [normal_prod_zero _ _ _ s (fun n hn => H.current_of_lt b f hn c d) fun n hn => H.current_of_lt f a hn c d]
      exact Finset.sum_congr rfl fun k hk => by rw [hcur f a hk, hcur b f hk]
    have h2 : P 0 (P (-1) (u b a) (matTrace u)) x = ∑ k ∈ range (s + 1),
        (P (-1 - (k : ℤ)) (u b a) ((δ k * τ) • x - (p k * τ) • t (s - k) c d) +
          P (-1 - (k : ℤ)) (matTrace u)
            (δ k • constMul (X b a) (t s) c d - p k • mulConst (t (s - k)) (X b a) c d)) := by
      rw [normal_prod_zero _ _ _ s (fun n hn => H.current_of_lt b a hn c d) fun n hn => H.trace_current_of_lt hn c d]
      exact Finset.sum_congr rfl fun k hk => by rw [htr hk, hcur b a hk]
    -- the sums over the matrix index on the right side
    have h3 (m : ℤ) (y : I → I → V) :
        ∑ f, P m (-dualOne κ u b f) (constMul (-X f a + (-(κ * τ) * dl R a f) • 1) y c d) =
        ∑ f, P m (u b f) (constMul (X f a) y c d) + (κ * τ) • P m (u b a) (y c d) +
          κ • P m (matTrace u) (constMul (X b a) y c d) := by
      rw [← sum_dl_dl hab (κ * τ) κ (κ * κ * τ) (fun f => P m (u b f) (constMul (X f a) y c d))
        (fun f => P m (u b f) (y c d)) (fun f => P m (matTrace u) (constMul (X f a) y c d))
        fun _ => P m (matTrace u) (y c d)]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [dualOne, constMul_add, constMul_neg, constMul_smul_one]
      simp only [map_neg, map_add, map_smul, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply]
      module
    have h4 (m : ℤ) (y : I → I → V) :
        ∑ f, P m (-dualOne κ u f a) (mulConst y (-X b f + (-(κ * τ) * dl R f b) • 1) c d) =
        ∑ f, P m (u f a) (mulConst y (X b f) c d) + (κ * τ) • P m (u b a) (y c d) +
          κ • P m (matTrace u) (mulConst y (X b a) c d) := by
      rw [← sum_dl_dl hab.symm (κ * τ) κ (κ * κ * τ) (fun f => P m (u f a) (mulConst y (X b f) c d))
        (fun f => P m (u f a) (y c d)) (fun f => P m (matTrace u) (mulConst y (X b f) c d))
        fun _ => P m (matTrace u) (y c d)]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [dualOne, mulConst_add, mulConst_neg, mulConst_smul_one, dl_comm f a, dl_comm f b]
      simp only [map_neg, map_add, map_smul, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply]
      module
    let SA (k : ℕ) : V := ∑ f, P (-1 - (k : ℤ)) (u b f) (constMul (X f a) (t s) c d)
    let SB (k : ℕ) : V := ∑ f, P (-1 - (k : ℤ)) (u b f) (mulConst (t (s - k)) (X f a) c d)
    let SC (k : ℕ) : V := ∑ f, P (-1 - (k : ℤ)) (u f a) (constMul (X b f) (t s) c d)
    let SD (k : ℕ) : V := ∑ f, P (-1 - (k : ℤ)) (u f a) (mulConst (t (s - k)) (X b f) c d)
    have h5 : ∑ f, P 0 (P (-1) (u b f) (u f a)) x =
        ∑ k ∈ range (s + 1), (δ k • SA k - p k • SB k + δ k • SC k - p k • SD k) := by
      rw [Finset.sum_congr rfl fun f _ => h1 f, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [SA, SB, SC, SD, map_sub, map_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum]
      abel
    have h6 : ∑ f, ∑ k ∈ range (s + 1), (δ k • P (-1 - (k : ℤ)) (u f a) (constMul (X b f) (t s) c d) -
        p k • P (-1 - (k : ℤ)) (u b f) (mulConst (t (s - k)) (X f a) c d)) =
          ∑ k ∈ range (s + 1), (δ k • SC k - p k • SB k) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [SB, SC, Finset.sum_sub_distrib, ← Finset.smul_sum]
    have h7 : ∑ f, ∑ k ∈ range (s + 1), (δ k • P (-1 - (k : ℤ)) (-dualOne κ u b f)
        (constMul (-X f a + (-(κ * τ) * dl R a f) • 1) (t s) c d) -
          p k • P (-1 - (k : ℤ)) (-dualOne κ u f a) (mulConst (t (s - k)) (-X b f + (-(κ * τ) * dl R f b) • 1) c d)) =
        ∑ k ∈ range (s + 1), (δ k • (SA k + (κ * τ) • P (-1 - (k : ℤ)) (u b a) x +
            κ • P (-1 - (k : ℤ)) (matTrace u) (constMul (X b a) (t s) c d)) -
          p k • (SD k + (κ * τ) • P (-1 - (k : ℤ)) (u b a) (t (s - k) c d) +
            κ • P (-1 - (k : ℤ)) (matTrace u) (mulConst (t (s - k)) (X b a) c d))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.smul_sum, h3, h4]
    have h8 : P 0 (v b a) x = constMul (X b a) (t (s + 1)) c d - mulConst (t (s + 1)) (X b a) c d -
        e • T (𝕜 := R) (constMul (X b a) (t s) c d) + ε₁ • ∑ k ∈ range (s + 1), (δ k • SC k - p k • SB k) := by
      rw [← h6]; exact H.charge hab.symm s c d
    have h9 : P 0 (T (𝕜 := R) (u b a)) x = 0 := by rw [prod_T_left]; simp
    -- the terms with currents
    have h10 : ∑ k ∈ range (s + 1), (δ k • SA k - p k • SB k + δ k • SC k - p k • SD k) -
        ∑ k ∈ range (s + 1), (δ k • SC k - p k • SB k) + κ • ∑ k ∈ range (s + 1),
          (P (-1 - (k : ℤ)) (u b a) ((δ k * τ) • x - (p k * τ) • t (s - k) c d) +
            P (-1 - (k : ℤ)) (matTrace u)
              (δ k • constMul (X b a) (t s) c d - p k • mulConst (t (s - k)) (X b a) c d)) =
        ∑ k ∈ range (s + 1), (δ k • (SA k + (κ * τ) • P (-1 - (k : ℤ)) (u b a) x +
            κ • P (-1 - (k : ℤ)) (matTrace u) (constMul (X b a) (t s) c d)) -
          p k • (SD k + (κ * τ) • P (-1 - (k : ℤ)) (u b a) (t (s - k) c d) +
            κ • P (-1 - (k : ℤ)) (matTrace u) (mulConst (t (s - k)) (X b a) c d))) := by
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [map_sub, map_smul]
      module
    change P 0 (v' a b) x = _ + ε₁ • ∑ f, ∑ k ∈ range (s + 1), (δ k • P (-1 - (k : ℤ)) (-dualOne κ u b f)
        (constMul (-X f a + (-(κ * τ) * dl R a f) • 1) (t s) c d) -
          p k • P (-1 - (k : ℤ)) (-dualOne κ u f a) (mulConst (t (s - k)) (-X b f + (-(κ * τ) * dl R f b) • 1) c d))
    rw [h7, hr, matMul, constMul_add, mulConst_add, constMul_add, constMul_neg, mulConst_neg, constMul_neg, dl_ne hab,
      mul_zero, constMul_smul_one, mulConst_smul_one, constMul_smul_one, zero_smul, zero_smul, add_zero,
      add_zero, add_zero, map_neg, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, map_sub,
      LinearMap.sub_apply, map_smul, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, map_sum, LinearMap.sum_apply, h5, h2, h8, h9]
    linear_combination (norm := module) ε₁ • h10

end IsMatrixMiura

end RectangularW
