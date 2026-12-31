module

public import RectangularW.Super.Calogero.MiuraFamilies
import VertexAlgebraTools.Basic.MatrixProducts

import VertexAlgebraTools.Basic.LowPoles
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The transposed Miura family for even and odd indices

This is the version of `RectangularW.Calogero.TransposedFamilies` for matrices whose indices can be even or odd. Let the
fields `tₛ` be a Miura family for the vectors `u^{ab}` and `v^{ab}` of a vertex superalgebra, with the matrices `X^{ab}`
(`RectangularW.Super.Calogero.MiuraFamilies`). Let `τ(a,b) = (-1)^{|a|(1+|b|)}` be the sign of the transposition
(`transposeSign`), let the supertrace `∑ₐ (-1)^{|a|} X^{aa}` be the number `θ`, let `str u = ∑ₐ (-1)^{|a|} u^{aa}`, and
let `κ` be a number.

* `IsMatrixMiura.transpose`: **the same fields are a Miura family for the vectors** `-τ(a,b) (u^{ba} + κδ_ab str u)` and
  `τ(a,b) (ε₁ ∑_f u^{bf}₍₋₁₎u^{fa} - v^{ba} + ε₁κ u^{ba} str u)`, `a ≠ b`, up to multiples of the derivative `∂u^{ba}`,
  with the matrices `-τ(a,b) X^{ba} - κθδ_ab`. The mass and the exponent do not change.
* `IsMatrixMiura.map`: homomorphisms of vertex superalgebras preserve Miura families.

If `X^{ab} = (-1)^{|b|} E_ba + κ'δ_ab`, the new matrices are `-(-1)^{|a||b|} E_ab` up to multiples of the identity
matrix. So the transposition exchanges the two kinds of `RectangularW.Super.Calogero.KindFamilies`. The vectors in the
theorem are those that the duality of `W_{1+∞}`, followed by the conjugation, assigns to the generators of weight one
and two (`MatW1Inf.conj_dualHom_gen_zero`, `MatW1Inf.conj_dualHom_gen_one`).

*Proof.* The proof is that for even indices. The zero mode of a normally ordered product is computed with
`(x₍₋₁₎y)₍₀₎ = ∑_{k≥0} (x₍₋₁₋ₖ₎y₍ₖ₎ + (-1)^{|x||y|} y₍₋₁₋ₖ₎x₍ₖ₎)`. The sign for the exchange of `u^{bf}` and `u^{fa}` is
`(-1)^{(|a|+|f|)(|f|+|b|)}`. This is the sign in the definition of a Miura family and also the sign in
`τ(a,f) τ(f,b) = (-1)^{(|a|+|f|)(|f|+|b|)} τ(a,b)`.
-/

@[expose] public section

noncomputable section

namespace RectangularW.Super

open VertexAlgebraTools VertexSuperAlgebra
open Finset (range)

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]
  {I : Type*} [Fintype I] [DecidableEq I] {p : I → Parity}

/-- `P m a b` is the product `a₍ₘ₎b`. -/
local notation "P" => prod (𝕜 := R) (V := V)

namespace IsMatrixMiura

variable {ε₁ : R} {u v : I → I → V} {X : I → I → Matrix I I R} {e lam : R} {t : ℕ → I → I → V}
  (H : IsMatrixMiura p ε₁ u v X e lam t)
include H

/-- Homomorphisms of vertex superalgebras preserve Miura families. -/
theorem map {W : Type*} [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W] (f : VertexAlgHom R V W) :
    IsMatrixMiura p ε₁ (fun a b => f (u a b)) (fun a b => f (v a b)) X e lam fun s a b => f (t s a b) where
  parity := H.parity
  homog s c d := by rw [← VertexAlgHom.map_proj, H.homog]
  leading c d := by rw [H.leading, map_smul, VertexAlgHom.map_vac]
  current a b s k hk c d := by
    rw [← VertexAlgHom.map_prod, H.current a b hk, map_sub, map_smul, apply_ite f, map_zero, map_constMul,
      map_superMulConst]
  current_of_lt a b s k hk c d := by rw [← VertexAlgHom.map_prod, H.current_of_lt a b hk, map_zero]
  charge {a b} hab s c d := by
    rw [← VertexAlgHom.map_prod, H.charge hab]
    simp only [map_add, map_sub, map_smul, map_sum, VertexAlgHom.map_T, VertexAlgHom.map_prod, map_constMul,
      map_superMulConst]

/-- The products of the supertrace of the fields `u^{ab}` with the family, if `∑ₐ (-1)^{|a|} X^{aa}` is the number
`θ`. -/
theorem trace_current {θ : R} (hX : ∑ a, sgn R (p a) • X a a = θ • 1) {s k : ℕ} (hk : k ≤ s) (c d : I) :
    P k (∑ a, sgn R (p a) • u a a) (t s c d) =
      (if k = 0 then θ • t s c d else 0) - (poleNum e lam s k * θ) • t (s - k) c d := by
  have h1 (y : I → I → V) : ∑ a, sgn R (p a) • constMul (X a a) y c d = θ • y c d := by
    rw [← constMul_smul_one, ← hX]
    simp only [constMul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_smul, Finset.smul_sum, mul_smul]
    exact Finset.sum_comm
  have h2 (y : I → I → V) : ∑ a, sgn R (p a) • superMulConst p y (X a a) c d = θ • y c d := by
    rw [← superMulConst_smul_one p y c d θ, ← hX]
    simp only [superMulConst, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_smul,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun a _ => ?_
    rw [mul_left_comm]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, H.current _ _ hk c d, smul_sub,
    Finset.sum_sub_distrib, smul_comm _ (poleNum e lam s k)]
  rw [← Finset.smul_sum, h2, smul_smul]
  split_ifs
  · rw [h1]
  · simp only [smul_zero, Finset.sum_const_zero]

/-- The supertrace of the fields `u^{ab}` has no poles of higher order. -/
theorem trace_current_of_lt {s k : ℕ} (hk : s < k) (c d : I) :
    P k (∑ a, sgn R (p a) • u a a) (t s c d) = 0 := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, H.current_of_lt _ _ hk c d, smul_zero,
    Finset.sum_const_zero]

omit [Algebra ℚ R] [VertexSuperAlgebra R V] H in
/-- A sum over a matrix index with two Kronecker symbols. -/
private theorem sum_dl_dl {a b : I} (hab : a ≠ b) (r₁ r₂ r₃ : I → R) (A B C D' : I → V) :
    ∑ f, (A f + (r₁ f * dl R a f) • B f + (dl R b f * r₂ f) • C f + (r₃ f * (dl R b f * dl R a f)) • D' f) =
      ∑ f, A f + r₁ a • B a + r₂ b • C b := by
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_eq_single_of_mem (f := fun f => (r₁ f * dl R a f) • B f) a (Finset.mem_univ a) fun f _ hf => by
      rw [dl_ne hf.symm, mul_zero, zero_smul],
    Finset.sum_eq_single_of_mem (f := fun f => (dl R b f * r₂ f) • C f) b (Finset.mem_univ b) fun f _ hf => by
      rw [dl_ne hf.symm, zero_mul, zero_smul],
    Finset.sum_eq_zero (f := fun f => (r₃ f * (dl R b f * dl R a f)) • D' f) fun f _ => by
      by_cases hf : a = f
      · subst hf; rw [dl_ne hab.symm, zero_mul, mul_zero, zero_smul]
      · rw [dl_ne hf, mul_zero, mul_zero, zero_smul],
    dl_self, dl_self, mul_one, one_mul, add_zero]

/-- **The transposed family.** Let `∑ₐ (-1)^{|a|} X^{aa} = θ`, and let `str` be the supertrace of the fields `u^{ab}`.
The same fields `tₛ` are a Miura family for the vectors `-τ(a,b) (u^{ba} + κ δ_ab str)` and
`τ(a,b) (ε₁ ∑_f u^{bf}₍₋₁₎u^{fa} - v^{ba} + ε₁κ u^{ba} str)`, `a ≠ b`, up to a multiple of a derivative, with the
matrices `-τ(a,b) X^{ba} - κθ δ_ab`, where `τ(a,b) = (-1)^{|a|(1+|b|)}`. -/
theorem transpose (hu : ∀ a b, proj (𝕜 := R) (p a + p b) (u a b) = u a b) {θ κ : R}
    (hX : ∑ a, sgn R (p a) • X a a = θ • 1) {u' v' : I → I → V} (hu' : ∀ a b, u' a b =
      -(transposeSign R p a b • (u b a + (κ * dl R a b) • ∑ c, sgn R (p c) • u c c)))
    (hv' : ∀ a b, a ≠ b → ∃ r : R, v' a b = transposeSign R p a b • (ε₁ • ∑ f, P (-1) (u b f) (u f a) - v b a +
      (ε₁ * κ) • P (-1) (u b a) (∑ c, sgn R (p c) • u c c) + r • T (𝕜 := R) (u b a))) :
    IsMatrixMiura p ε₁ u' v' (fun a b => -(transposeSign R p a b • X b a) + (-(κ * θ) * dl R a b) • 1) e lam t where
  parity a b := by
    intro c d h
    have h1 : X b a c d = 0 := H.parity b a c d fun h2 => h (h2.trans (Parity.add_comm _ _))
    rw [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, h1, smul_zero, neg_zero, zero_add, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      by_cases hcd : c = d
      · subst hcd; exact absurd ((Parity.add_self _).trans (Parity.add_self _).symm) h
      · rw [ite_eq_right hcd, mul_zero]
    · rw [dl_ne hab, mul_zero, zero_mul]
  homog := H.homog
  leading := H.leading
  current_of_lt a b s k hk c d := by
    rw [hu', map_neg, LinearMap.neg_apply, map_smul, LinearMap.smul_apply, map_add, LinearMap.add_apply, map_smul,
      LinearMap.smul_apply, H.current_of_lt b a hk, H.trace_current_of_lt hk, smul_zero, add_zero, smul_zero, neg_zero]
  current a b s k hk c d := by
    have hθ : transposeSign R p a b * dl R a b = dl R a b := by
      by_cases hab : a = b
      · subst hab; rw [transposeSign_self, one_mul]
      · rw [dl_ne hab, mul_zero]
    have hc (y : I → I → V) : constMul (transposeSign R p a b • X b a) y c d =
        transposeSign R p a b • constMul (X b a) y c d := by
      simp only [constMul, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
    rw [hu', map_neg, LinearMap.neg_apply, map_smul, LinearMap.smul_apply, map_add, LinearMap.add_apply, map_smul,
      LinearMap.smul_apply, H.current b a hk, H.trace_current hX hk, constMul_add, superMulConst_add, constMul_neg,
      superMulConst_neg, constMul_smul_one, superMulConst_smul_one, hc, superMulConst_smul]
    generalize transposeSign R p a b = q at hθ ⊢
    split_ifs
    · linear_combination (norm := module) (-(κ * θ)) • congrArg (· • t s c d) hθ +
        (κ * θ * poleNum e lam s k) • congrArg (· • t (s - k) c d) hθ
    · linear_combination (norm := module) (κ * θ * poleNum e lam s k) • congrArg (· • t (s - k) c d) hθ
  charge {a b} hab s c d := by
    obtain ⟨r, hr⟩ := hv' a b hab
    let tr : V := ∑ c, sgn R (p c) • u c c
    have htr0 : proj (𝕜 := R) .even tr = tr := supertrace_even hu
    let q : R := transposeSign R p a b
    let κs (f : I) : R := Parity.koszulSign R (p a + p f) (p f + p b)
    let π (k : ℕ) : R := poleNum e lam s k
    let δ (k : ℕ) : R := if k = 0 then 1 else 0
    let x : V := t s c d
    have hκs (f : I) : Parity.koszulSign R (p b + p f) (p f + p a) = κs f := by
      rw [Parity.koszulSign_comm, Parity.add_comm (p f) (p a), Parity.add_comm (p b)]
    -- the signs of the transposition
    have hq (f : I) : κs f * (transposeSign R p a f * transposeSign R p f b) = q := by
      simp only [κs, q, transposeSign]
      cases p a <;> cases p b <;> cases p f <;> simp
    have hq' (f : I) : transposeSign R p a f * transposeSign R p f b = q * κs f := by
      simp only [κs, q, transposeSign]
      cases p a <;> cases p b <;> cases p f <;> simp
    -- the products with the zero modes of normally ordered products
    have hcur (a b : I) {k : ℕ} (hk : k ∈ range (s + 1)) : P k (u a b) x =
        δ k • constMul (X a b) (t s) c d - π k • superMulConst p (t (s - k)) (X a b) c d := by
      rw [H.current a b (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      simp only [δ, ite_smul, one_smul, zero_smul]
      rfl
    have htr {k : ℕ} (hk : k ∈ range (s + 1)) : P k tr x = (δ k * θ) • x - (π k * θ) • t (s - k) c d := by
      rw [H.trace_current hX (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      simp only [δ, ite_mul, one_mul, zero_mul, ite_smul, zero_smul]
      rfl
    have h1 (f : I) : P 0 (P (-1) (u b f) (u f a)) x = ∑ k ∈ range (s + 1),
        (P (-1 - (k : ℤ)) (u b f) (δ k • constMul (X f a) (t s) c d - π k • superMulConst p (t (s - k)) (X f a) c d) +
          κs f • P (-1 - (k : ℤ)) (u f a)
            (δ k • constMul (X b f) (t s) c d - π k • superMulConst p (t (s - k)) (X b f) c d)) := by
      rw [normal_prod_zero_of_homogeneous (hu b f) (hu f a) _ s (fun n hn => H.current_of_lt b f hn c d) fun n hn =>
        H.current_of_lt f a hn c d, hκs]
      exact Finset.sum_congr rfl fun k hk => by rw [hcur f a hk, hcur b f hk]
    have h2 : P 0 (P (-1) (u b a) tr) x = ∑ k ∈ range (s + 1),
        (P (-1 - (k : ℤ)) (u b a) ((δ k * θ) • x - (π k * θ) • t (s - k) c d) +
          P (-1 - (k : ℤ)) tr (δ k • constMul (X b a) (t s) c d - π k • superMulConst p (t (s - k)) (X b a) c d)) := by
      rw [normal_prod_zero_of_homogeneous (hu b a) htr0 _ s (fun n hn => H.current_of_lt b a hn c d) fun n hn =>
        H.trace_current_of_lt hn c d, Parity.koszulSign_even_right]
      exact Finset.sum_congr rfl fun k hk => by rw [htr hk, hcur b a hk, one_smul]
    -- the sums over the matrix index on the right side
    have hc (a' b' : I) (y : I → I → V) : constMul (transposeSign R p a' b' • X b' a') y c d =
        transposeSign R p a' b' • constMul (X b' a') y c d := by
      simp only [constMul, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
    have h3 (m : ℤ) (y : I → I → V) : ∑ f, κs f • P m (u' f b)
        (constMul (-(transposeSign R p a f • X f a) + (-(κ * θ) * dl R a f) • 1) y c d) =
        q • (∑ f, P m (u b f) (constMul (X f a) y c d) + (κ * θ) • P m (u b a) (y c d) +
          κ • P m tr (constMul (X b a) y c d)) := by
      have ha : κs a * transposeSign R p a b * (κ * θ) = q * (κ * θ) := by
        simp only [κs, q, Parity.add_self, Parity.koszulSign_even_left, one_mul]
      have hb : κ * (κs b * (transposeSign R p a b * transposeSign R p b b)) = q * κ := by rw [hq b, mul_comm]
      have h := sum_dl_dl hab (fun f => κs f * transposeSign R p f b * (κ * θ))
        (fun f => κ * (κs f * (transposeSign R p a f * transposeSign R p f b)))
        (fun f => κs f * transposeSign R p f b * κ * (κ * θ)) (fun f => q • P m (u b f) (constMul (X f a) y c d))
        (fun f => P m (u b f) (y c d)) (fun f => P m tr (constMul (X f a) y c d)) fun _ => P m tr (y c d)
      simp only [ha, hb] at h
      rw [smul_add, smul_add, Finset.smul_sum, smul_smul, smul_smul, ← h]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [hu', constMul_add, constMul_neg, constMul_smul_one, hc, ← hq f, dl_comm f b]
      simp only [map_neg, map_add, map_smul, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply]
      module
    have h4 (m : ℤ) (y : I → I → V) : ∑ f, P m (u' a f)
        (superMulConst p y (-(transposeSign R p f b • X b f) + (-(κ * θ) * dl R f b) • 1) c d) =
        q • (∑ f, κs f • P m (u f a) (superMulConst p y (X b f) c d) + (κ * θ) • P m (u b a) (y c d) +
          κ • P m tr (superMulConst p y (X b a) c d)) := by
      have ha : κ * (transposeSign R p a a * transposeSign R p a b) = q * κ := by
        rw [transposeSign_self, one_mul, mul_comm]
      have h := sum_dl_dl hab.symm (fun f => transposeSign R p a f * (κ * θ))
        (fun f => κ * (transposeSign R p a f * transposeSign R p f b))
        (fun f => transposeSign R p a f * κ * (κ * θ)) (fun f => q • κs f • P m (u f a) (superMulConst p y (X b f) c d))
        (fun f => P m (u f a) (y c d)) (fun f => P m tr (superMulConst p y (X b f) c d)) fun _ => P m tr (y c d)
      simp only [ha] at h
      rw [smul_add, smul_add, Finset.smul_sum, smul_smul, smul_smul, ← h]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [hu', superMulConst_add, superMulConst_neg, superMulConst_smul_one, superMulConst_smul, smul_smul q, ← hq' f,
        dl_comm f b]
      simp only [map_neg, map_add, map_smul, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply]
      module
    let SA (k : ℕ) : V := ∑ f, P (-1 - (k : ℤ)) (u b f) (constMul (X f a) (t s) c d)
    let SB (k : ℕ) : V := ∑ f, P (-1 - (k : ℤ)) (u b f) (superMulConst p (t (s - k)) (X f a) c d)
    let SC (k : ℕ) : V := ∑ f, κs f • P (-1 - (k : ℤ)) (u f a) (constMul (X b f) (t s) c d)
    let SD (k : ℕ) : V := ∑ f, κs f • P (-1 - (k : ℤ)) (u f a) (superMulConst p (t (s - k)) (X b f) c d)
    have h5 : ∑ f, P 0 (P (-1) (u b f) (u f a)) x =
        ∑ k ∈ range (s + 1), (δ k • SA k - π k • SB k + δ k • SC k - π k • SD k) := by
      rw [Finset.sum_congr rfl fun f _ => h1 f, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [SA, SB, SC, SD, map_sub, map_smul, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.smul_sum, smul_comm (κs _)]
      abel
    have h6 : ∑ f, ∑ k ∈ range (s + 1), (((if k = 0 then (1 : R) else 0) *
        Parity.koszulSign R (p b + p f) (p f + p a)) • P (-1 - (k : ℤ)) (u f a) (constMul (X b f) (t s) c d) -
          π k • P (-1 - (k : ℤ)) (u b f) (superMulConst p (t (s - k)) (X f a) c d)) =
            ∑ k ∈ range (s + 1), (δ k • SC k - π k • SB k) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [SB, SC, hκs, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
      rfl
    have h7 : ∑ f, ∑ k ∈ range (s + 1), (((if k = 0 then (1 : R) else 0) *
        Parity.koszulSign R (p a + p f) (p f + p b)) • P (-1 - (k : ℤ)) (u' f b)
          (constMul (-(transposeSign R p a f • X f a) + (-(κ * θ) * dl R a f) • 1) (t s) c d) -
          π k • P (-1 - (k : ℤ)) (u' a f)
            (superMulConst p (t (s - k)) (-(transposeSign R p f b • X b f) + (-(κ * θ) * dl R f b) • 1) c d)) =
        q • ∑ k ∈ range (s + 1), (δ k • (SA k + (κ * θ) • P (-1 - (k : ℤ)) (u b a) x +
            κ • P (-1 - (k : ℤ)) tr (constMul (X b a) (t s) c d)) -
          π k • (SD k + (κ * θ) • P (-1 - (k : ℤ)) (u b a) (t (s - k) c d) +
            κ • P (-1 - (k : ℤ)) tr (superMulConst p (t (s - k)) (X b a) c d))) := by
      rw [Finset.sum_comm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_sub_distrib, ← Finset.smul_sum, h4, smul_sub, smul_comm q (δ k), ← h3, smul_comm q (π k),
        Finset.smul_sum]
      simp only [smul_smul]
      rfl
    have h8 : P 0 (v b a) x = constMul (X b a) (t (s + 1)) c d - superMulConst p (t (s + 1)) (X b a) c d -
        e • T (𝕜 := R) (constMul (X b a) (t s) c d) + ε₁ • ∑ k ∈ range (s + 1), (δ k • SC k - π k • SB k) := by
      rw [← h6]; exact H.charge hab.symm s c d
    have h9 : P 0 (T (𝕜 := R) (u b a)) x = 0 := by rw [prod_T_left]; simp
    -- the terms with currents
    have h10 : ∑ k ∈ range (s + 1), (δ k • SA k - π k • SB k + δ k • SC k - π k • SD k) -
        ∑ k ∈ range (s + 1), (δ k • SC k - π k • SB k) + κ • ∑ k ∈ range (s + 1),
          (P (-1 - (k : ℤ)) (u b a) ((δ k * θ) • x - (π k * θ) • t (s - k) c d) +
            P (-1 - (k : ℤ)) tr
              (δ k • constMul (X b a) (t s) c d - π k • superMulConst p (t (s - k)) (X b a) c d)) =
        ∑ k ∈ range (s + 1), (δ k • (SA k + (κ * θ) • P (-1 - (k : ℤ)) (u b a) x +
            κ • P (-1 - (k : ℤ)) tr (constMul (X b a) (t s) c d)) -
          π k • (SD k + (κ * θ) • P (-1 - (k : ℤ)) (u b a) (t (s - k) c d) +
            κ • P (-1 - (k : ℤ)) tr (superMulConst p (t (s - k)) (X b a) c d))) := by
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [map_sub, map_smul]
      module
    change P 0 (v' a b) x = _ + ε₁ • ∑ f, ∑ k ∈ range (s + 1), (((if k = 0 then (1 : R) else 0) *
        Parity.koszulSign R (p a + p f) (p f + p b)) • P (-1 - (k : ℤ)) (u' f b)
          (constMul (-(transposeSign R p a f • X f a) + (-(κ * θ) * dl R a f) • 1) (t s) c d) -
          π k • P (-1 - (k : ℤ)) (u' a f)
            (superMulConst p (t (s - k)) (-(transposeSign R p f b • X b f) + (-(κ * θ) * dl R f b) • 1) c d))
    rw [h7, hr, constMul_add, superMulConst_add, constMul_add, constMul_neg, superMulConst_neg, constMul_neg, dl_ne hab,
      mul_zero, constMul_smul_one, superMulConst_smul_one, constMul_smul_one, zero_smul, zero_smul, add_zero,
      add_zero, add_zero, hc, superMulConst_smul, hc]
    change P 0 (q • (ε₁ • ∑ f, P (-1) (u b f) (u f a) - v b a + (ε₁ * κ) • P (-1) (u b a) tr +
      r • T (𝕜 := R) (u b a))) x = _
    rw [map_smul, LinearMap.smul_apply, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, map_sub,
      LinearMap.sub_apply, map_smul, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, map_sum, LinearMap.sum_apply, h5, h2, h8, h9, map_neg, map_smul]
    linear_combination (norm := module) (q * ε₁) • h10

end IsMatrixMiura

end RectangularW.Super
