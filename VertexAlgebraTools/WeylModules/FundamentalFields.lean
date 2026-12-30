module

public import VertexAlgebraTools.OperatorProducts.EvenAffineGl
public import VertexAlgebraTools.WeylModules.PrimaryFields

import VertexAlgebraTools.OperatorProducts.AffineGlAndPairsBasis
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The primary fields of the fundamental representation of `𝔤𝔩(I)`

Let `I` be a finite set with `K` elements, and let `V` be the vertex algebra of the currents `J^{ab}`, `a, b ∈ I`, of
`𝔤𝔩(I)` with the form `α tr(xy) + tr(x) tr(y)`, over a commutative `ℚ`-algebra. Let `M₊` be the module that is induced
from the fundamental representation (`FundamentalModule`), with the lowest vectors `w_f`, `f ∈ I`,

`J^{ab}_0 w_f = δ_{fb} w_a`,   `J^{ab}_n w_f = 0` for `n > 0`.

Let `α + K` be invertible, let `κ = -1/(α + K)` and `λ = κα`, and let the numbers `λ - m` be invertible for
`m = 0, 1, 2, …`. Let `D` be the translation operator on `M₊`. It is determined by `[D, a₍ₙ₎] = -n a₍ₙ₋₁₎` and
`D w_f = -κ ∑_h J^{fh}_{-1} w_h`. In this file `D` is any operator with these properties.

* `existsUnique_dualField`: **there is exactly one family of fields** `φ⁻_f(x) = x^{-1-λ} ∑ᵢ φ_{f,i} xⁱ` from `M₊` to
  `V` with `[J^{ab}_n, φ⁻_f(x)] = -δ_{fa} xⁿ φ⁻_b(x)`, with `[D, φ⁻_f(x)] = ∂φ⁻_f(x)` and with
  `φ⁻_f(x)w_g = x^{-1-λ} (δ_{fg}|0⟩ + O(x))`. So it is a primary field (`IsPrimaryField` in
  `VertexAlgebraTools.WeylModules.PrimaryFields`) that transforms in the dual of the fundamental representation.
* `exists_isVacuumChannel_dualField`: let `φ⁺_g(x)v = e^{xD} Y(v, -x)w_g` be the field from `V` to `M₊` with
  `φ⁺_g(0)|0⟩ = w_g`, see `VertexAlgebraTools.Modules.FieldsFromVectors`. The product of the two fields is in the
  channel of the vacuum: `φ⁻_f(x) φ⁺_g(x') = (x - x')^{-1-λ} (δ_{fg} + O(x - x'))`.

For a form `α tr(xy) + β tr(x) tr(y)` with `β ≠ 1` the vector `D w_f` contains a second term, with the trace current
`∑_h J^{hh}`. This case is not treated here. The definitions of the representations and of the module (`fundamentalRep`,
`dualRep`, `FundamentalModule`) and the statement on the product are for every `β`.

*Proof.* By the universal property of the induced module, a primary field that starts from `M₊` is determined by the
series `φ⁻_f(x)w_g = x^{-1-λ} ∑ᵢ G_i^{fg} xⁱ`, whose coefficients are vectors in `V`. The equation `[D, φ⁻] = ∂φ⁻` is a
recursion for them (`translation_iff_recursion`):

`(i - λ) G_{i+1}^{fg} - κ δ_{fg} ∑_h G_{i+1}^{hh} = ∂G_i^{fg} + κ ∑_h J^{gh}_{-1} G_i^{fh}`.

The left side is invertible: on matrices with trace zero it is the number `i - λ`, and on the trace it is `i + 1`. So
there is exactly one solution with `G_0^{fg} = δ_{fg}|0⟩` and `G_i = 0` for `i < 0` (`exists_kzSeries`). By induction
over `i` the modes `J^{ab}_n`, `n ≥ 0`, act on it as on a primary field (`kzSeries_current`), so it defines `φ⁻`.

For the product, both sides of the claim have the same commutators with the modes of the currents and with
translations. So it is enough to know the product on the vacuum vector at `x' = 0`, where it is `φ⁻_f(x)w_g`
(`IsPrimaryField.exists_isVacuumChannel` in `VertexAlgebraTools.WeylModules.PrimaryFields`).

*Sources.* The primary fields of the currents and their differential equation are due to V. G. Knizhnik and
A. B. Zamolodchikov, *Current algebra and Wess-Zumino model in two dimensions*, Nucl. Phys. B 247 (1984), 83–103. For
the derivation of the equation from the relation `D w_f = -κ ∑_h J^{fh}_{-1} w_h` see also M. B. Halpern, E. Kiritsis,
N. A. Obers and K. Clubok, arXiv:hep-th/9501144v2, Section 9.7.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra LinearOPE

variable {R : Type*} [CommRing R] {I : Type*} [DecidableEq I]

/-! ### The fundamental representation and its dual -/

section Representations

variable (I) in
/-- **The fundamental representation** of the zero modes of the currents: `J^{ab}_0 w_f = δ_{fb} w_a`. The currents have
the form `α tr(xy) + β tr(x) tr(y)`, which does not enter in the relations of the zero modes. -/
def fundamentalRep (α β : R) : LetterRep (evenGlOPE I α β) I where
  par _ := Parity.even
  act x f := dl R f x.2 • Finsupp.single x.1 1
  act_par _ _ _ _ := rfl
  act_lin := fun ⟨a, b⟩ ⟨c, d⟩ f => by
    rw [linComb_evenGlOPE, sg_eq_one, one_smul]
    simp only [map_smul, Finsupp.linearCombination_single, one_smul]
    module

variable (I) in
/-- **The dual of the fundamental representation**: `J^{ab}_0 w_f = -δ_{fa} w_b`. -/
def dualRep (α β : R) : LetterRep (evenGlOPE I α β) I where
  par _ := Parity.even
  act x f := -dl R f x.1 • Finsupp.single x.2 1
  act_par _ _ _ _ := rfl
  act_lin := fun ⟨a, b⟩ ⟨c, d⟩ f => by
    rw [linComb_evenGlOPE, sg_eq_one, one_smul]
    simp only [map_smul, Finsupp.linearCombination_single, one_smul, dl_comm d a, dl_comm b c]
    module

/-- Linear combinations with the coefficients of the fundamental representation. -/
theorem linComb_fundamentalRep {α β : R} {M : Type*} [AddCommGroup M] [Module R M] (x : I → M) (a b f : I) :
    Finsupp.linearCombination R x ((fundamentalRep I α β).act (a, b) f) = dl R f b • x a := by
  rw [fundamentalRep, map_smul, Finsupp.linearCombination_single, one_smul]

/-- Linear combinations with the coefficients of the dual representation. -/
theorem linComb_dualRep {α β : R} {M : Type*} [AddCommGroup M] [Module R M] (x : I → M) (a b f : I) :
    Finsupp.linearCombination R x ((dualRep I α β).act (a, b) f) = -(dl R f a • x b) := by
  rw [dualRep, map_smul, Finsupp.linearCombination_single, one_smul, neg_smul]

end Representations

variable [Algebra ℚ R]

/-! ### The induced module -/

section Module

variable (I) in
/-- **The induced module `M₊`**: the module of the currents that is induced from the fundamental representation. The
currents have the form `α tr(xy) + β tr(x) tr(y)`. -/
abbrev FundamentalModule (α β : R) : Type _ := weyl (fundamentalRep I α β)

/-- The lowest vectors `w_f` of the module `M₊`, with `J^{ab}_0 w_f = δ_{fb} w_a` and `J^{ab}_n w_f = 0` for `n > 0`. -/
abbrev fundamentalVec (α β : R) (f : I) : FundamentalModule I α β := weylVec (fundamentalRep I α β) f

end Module

/-! ### The solution of the equation of Knizhnik and Zamolodchikov -/

section Recursion

variable [Fintype I] {α κ lam : R} (hK : 1 + lam + κ * Fintype.card I = 0) (hlam : κ * α = lam)
  (hu : ∀ m : ℕ, IsUnit (lam - m))

include hK in
omit [Algebra ℚ R] in
/-- The trace of the left side of the recursion. -/
private theorem trace_shift {V : Type*} [AddCommGroup V] [Module R V] (i : R) (U : I → I → V) :
    ∑ b, ((i - lam) • U b b - (κ * dl R b b) • ∑ y, U y y) = (i + 1) • ∑ y, U y y := by
  simp only [Finset.sum_sub_distrib, ← Finset.smul_sum, dl_self, mul_one, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul R, smul_smul, ← sub_smul]
  congr 1
  linear_combination (-1 : R) * hK

include hK hu in
/-- The left side of the recursion determines the matrix, for natural numbers `i`. -/
private theorem eq_zero_of_shift {V : Type*} [AddCommGroup V] [Module R V] (i : ℕ) {U : I → I → V}
    (h : ∀ b f, ((i : R) - lam) • U b f - (κ * dl R b f) • ∑ y, U y y = 0) (b f : I) : U b f = 0 := by
  have h1 : ∑ y, U y y = 0 := by
    refine (isUnit_natCast_of_pos (R := R) i.succ_pos).smul_eq_zero.mp ?_
    rw [Nat.cast_succ, ← trace_shift hK (i : R) U]
    exact Finset.sum_eq_zero fun b _ => h b b
  have h2 := h b f
  rw [h1, smul_zero, sub_zero] at h2
  exact (IsUnit.smul_eq_zero (by simpa using (hu i).neg)).mp h2

include hK hu in
/-- **The solution of the recursion.** Let `1 + λ + κK = 0`, and let `λ - m` be invertible for `m = 0, 1, 2, …`. There
are vectors `G_i^{bf}` of the vertex algebra of the currents, `i ∈ ℤ`, with `G₀^{bf} = δ_{bf}|0⟩`, with `G_i = 0` for
`i < 0`, and with

`(i - λ) G_{i+1}^{bf} - κ δ_{bf} ∑_y G_{i+1}^{yy} = ∂G_i^{bf} + κ ∑_y J^{fy}_{-1} G_i^{by}`   for all integers `i`. -/
theorem exists_kzSeries (α : R) : ∃ G : ℤ → I → I → (evenGlOPE I α 1).Voa,
    (∀ b f, G 0 b f = dl R b f • vac (𝕜 := R)) ∧ (∀ i < 0, ∀ b f, G i b f = 0) ∧
      ∀ (i : ℤ) b f, ((i : R) - lam) • G (i + 1) b f - (κ * dl R b f) • ∑ y, G (i + 1) y y =
        T (𝕜 := R) (G i b f) + κ • ∑ y, Voa.op (evenGlOPE I α 1) (f, y) (-1) (G i b y) := by
  let V := (evenGlOPE I α 1).Voa
  -- one step of the recursion
  let Y : (I → I → V) → I → I → V := fun U b f => T (𝕜 := R) (U b f) + κ • ∑ y, Voa.op _ (f, y) (-1) (U b y)
  let step : ℕ → (I → I → V) → I → I → V := fun n U b f => Ring.inverse ((n : R) - lam) •
    (Y U b f + (κ * ratInv R (n + 1) * dl R b f) • ∑ y, Y U y y)
  have hstep : ∀ (n : ℕ) U b f, ((n : R) - lam) • step n U b f - (κ * dl R b f) • ∑ y, step n U y y = Y U b f :=
    fun n U b f => by
      have e1 := Ring.inverse_mul_cancel ((n : R) - lam) (by simpa using (hu n).neg)
      have e2 := mul_ratInv R (n := n + 1) (Nat.succ_pos n)
      push_cast at e2
      have h1 : ∑ y, step n U y y = ratInv R (n + 1) • ∑ y, Y U y y := by
        simp only [step, ← Finset.smul_sum, Finset.sum_add_distrib, dl_self, mul_one]
        rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R]
        linear_combination (norm := module) (ratInv R (n + 1) * e1 - Ring.inverse ((n : R) - lam) * e2 +
          Ring.inverse ((n : R) - lam) * ratInv R (n + 1) * hK) • ∑ y, Y U y y
      rw [h1]
      simp only [step]
      linear_combination (norm := module) e1 • (Y U b f + (κ * ratInv R (n + 1) * dl R b f) • ∑ y, Y U y y)
  let G : ℕ → I → I → V := fun n => Nat.rec (fun b f => dl R b f • vac (𝕜 := R)) (fun n U => step n U) n
  refine ⟨fun i b f => if 0 ≤ i then G i.toNat b f else 0, fun b f => ?_, fun i hi b f => ite_eq_right (by omega),
    fun i b f => ?_⟩
  · exact ite_eq_left le_rfl
  dsimp only
  rcases lt_trichotomy i (-1) with hi | rfl | hi
  · simp only [ite_eq_right (show ¬ 0 ≤ i + 1 by omega), ite_eq_right (show ¬ 0 ≤ i by omega), map_zero, smul_zero,
      Finset.sum_const_zero, sub_zero, add_zero]
  · have h0 : ∀ b f, (if 0 ≤ (-1 : ℤ) + 1 then G ((-1 : ℤ) + 1).toNat b f else 0) = dl R b f • vac (𝕜 := R) :=
      fun b f => ite_eq_left (by omega)
    simp only [h0, ite_eq_right (show ¬ (0 : ℤ) ≤ -1 by omega), map_zero, Finset.sum_const_zero, smul_zero, add_zero,
      sum_dl_self]
    push_cast
    linear_combination (norm := module) (-dl R b f * hK) • vac (𝕜 := R) (V := V)
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i by omega)
    simp only [ite_eq_left (show 0 ≤ (n : ℤ) + 1 by omega), ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast,
      show ((n : ℤ) + 1).toNat = n + 1 by omega, Int.cast_natCast]
    exact hstep n (G n) b f

variable {G : ℤ → I → I → (evenGlOPE I α 1).Voa} (h0 : ∀ b f, G 0 b f = dl R b f • vac (𝕜 := R))
  (hneg : ∀ i < 0, ∀ b f, G i b f = 0) (hG : ∀ (i : ℤ) b f, ((i : R) - lam) • G (i + 1) b f -
    (κ * dl R b f) • ∑ y, G (i + 1) y y = T (𝕜 := R) (G i b f) + κ • ∑ y, Voa.op _ (f, y) (-1) (G i b y))

include hK hlam hu h0 hneg hG in
/-- **The currents on the solution of the recursion.** If moreover `λ = κα`, where `α` is the level of the currents,
then `J^{cd}_j G_i^{bf} = -δ_{bc} G_{i-j}^{df} + δ_{j0} δ_{fd} G_i^{bc}` for all `j ≥ 0`. -/
theorem kzSeries_current (i : ℤ) (c d b f : I) (j : ℕ) : Voa.op (evenGlOPE I α 1) (c, d) j (G i b f) =
    -(dl R b c • G (i - j) d f) + if j = 0 then dl R f d • G i b c else 0 := by
  -- the commutators with a creation mode and with the translation operator
  have hop : ∀ (c d : I) (j : ℤ) (f y : I) v, Voa.op (evenGlOPE I α 1) (c, d) j (Voa.op _ (f, y) (-1) v) =
      Voa.op _ (f, y) (-1) (Voa.op _ (c, d) j v) + (dl R f d • Voa.op _ (c, y) (j - 1) v -
        dl R c y • Voa.op _ (f, d) (j - 1) v) +
          (if j = 1 then α * (dl R f d * dl R c y) + dl R c d * dl R f y else 0) • v := fun c d j f y v => by
    have e := sg_eq_one (D := evenGlOPE I α 1) (c, d) (f, y)
    rw [LinearOPE.sg] at e
    rw [Voa.op_op, linComb_evenGlOPE, e, one_smul, LinearOPE.const, evenGlOPE_double,
      show (evenGlOPE I α 1).simple (c, d) (f, y) = 0 from rfl, ite_self, zero_add, ← sub_eq_add_neg]
    by_cases hj : j = 1
    · rw [ite_eq_left (by omega), ite_eq_left hj, hj, Int.cast_one]
      module
    · rw [ite_eq_right (by omega), ite_eq_right hj]
  have hT : ∀ (c d : I) (j : ℤ) v, Voa.op (evenGlOPE I α 1) (c, d) j (T (𝕜 := R) v) =
      T (𝕜 := R) (Voa.op _ (c, d) j v) + (j : R) • Voa.op _ (c, d) (j - 1) v := fun c d j v => by
    have h := Voa.transl_op (evenGlOPE I α 1) (c, d) j v
    rw [Voa.T_eq]
    linear_combination (norm := module) -h
  rcases lt_or_ge i 0 with hi | hi
  · rw [hneg i hi, hneg i hi, hneg (i - j) (by omega), map_zero, smul_zero, smul_zero, ite_self, neg_zero, add_zero]
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
  clear hi
  induction n generalizing c d b f j with
  | zero =>
    rw [Nat.cast_zero, h0, map_smul, Voa.vac_eq, Voa.op_vac _ _ (Int.natCast_nonneg j), smul_zero]
    rcases j with _ | j
    · rw [Nat.cast_zero, sub_zero, h0, h0, ite_eq_left rfl, dl_comm d f]
      module
    · rw [hneg _ (by omega), ite_eq_right (Nat.succ_ne_zero j), smul_zero, neg_zero, add_zero]
  | succ n ih =>
    -- the difference `U` of the two sides satisfies the homogeneous equation
    rw [Nat.cast_succ, ← sub_eq_zero]
    refine eq_zero_of_shift hK hu n (U := fun b f => Voa.op (evenGlOPE I α 1) (c, d) j (G (n + 1) b f) -
      (-(dl R b c • G (n + 1 - j) d f) + if j = 0 then dl R f d • G (n + 1) b c else 0)) (fun b f => ?_) b f
    have h1 := congrArg (Voa.op (evenGlOPE I α 1) (c, d) j) (hG n b f)
    rw [map_sub, map_smul, map_smul, map_sum, map_add, map_smul, map_sum, Int.cast_natCast, hT] at h1
    rcases j with _ | k
    · have h2 := hG n d f
      have h3 := hG n b c
      have ih0 : ∀ b f, Voa.op (evenGlOPE I α 1) (c, d) 0 (G n b f) =
          -(dl R b c • G n d f) + dl R f d • G n b c := fun b f => by simpa using ih c d b f 0
      simp only [hop, ih0, Nat.cast_zero, sub_zero, ite_true, Int.cast_zero, zero_smul, add_zero, zero_sub,
        show ¬ (0 : ℤ) = 1 by norm_num, ite_false, map_add, map_neg, map_smul, smul_add, smul_neg,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.smul_sum, sum_dl_smul,
        sum_dl_smul', Int.cast_natCast, dl_comm d f] at h1 h2 h3 ⊢
      linear_combination (norm := module) h1 + dl R b c • h2 - dl R f d • h3
    · have h2 := hG (n - (k + 1 : ℕ)) d f
      have e1 : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℕ) := by push_cast; ring
      have e2 : ((n : ℤ) - (k + 1 : ℕ)) + 1 = n - (k : ℕ) := by push_cast; ring
      have e3 : (n : ℤ) + 1 - ((k + 1 : ℕ) : ℤ) = n - (k : ℕ) := by push_cast; ring
      have e4 : ((k + 1 : ℕ) : ℤ) = 1 ↔ k = 0 := by omega
      rw [e2] at h2
      simp only [hop, ih, e1, e3, e4, Nat.succ_ne_zero, ite_false, add_zero, map_neg, map_smul] at h1 ⊢
      by_cases hk : k = 0
      · simp only [hk, ite_true, smul_add, smul_sub, add_smul, mul_smul, smul_neg, sub_neg_eq_add,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.smul_sum, sum_dl_smul,
          sum_dl_smul', sum_dl_self, dl_comm d f] at h1 h2 ⊢
        push_cast at h1 h2 ⊢
        linear_combination (norm := module) h1 + dl R b c • h2 + (dl R f d * hK + dl R f d * hlam) • G n b c
      · simp only [hk, ite_false, zero_smul, add_zero, smul_neg, sub_neg_eq_add, Finset.sum_add_distrib,
          Finset.sum_neg_distrib, ← Finset.smul_sum, sum_dl_smul, sum_dl_smul', dl_comm d f] at h1 h2 ⊢
        push_cast at h1 h2 ⊢
        linear_combination (norm := module) h1 + dl R b c • h2

end Recursion

/-! ### The field from the induced module to the vacuum module -/

section DualField

attribute [local instance] weylVertexModule VertexModule.adjoint

variable [Fintype I] {α κ lam : R} {D : Module.End R (FundamentalModule I α 1)}
  (hw : ∀ f, D (fundamentalVec α 1 f) = -(κ • ∑ h, genMode (D := evenGlOPE I α 1) (FundamentalModule I α 1) (f, h) (-1)
    (fundamentalVec α 1 h)))
  (hD : ∀ (a : (evenGlOPE I α 1).Voa) (n : ℤ) (x : FundamentalModule I α 1), D (VertexModule.act (R := R) n a x) =
    VertexModule.act (R := R) n a (D x) - (n : R) • VertexModule.act (R := R) (n - 1) a x)
  {φ : I × ℤ → FundamentalModule I α 1 →ₗ[R] (evenGlOPE I α 1).Voa} (hφ : IsPrimaryField (dualRep I α 1) φ)

include hw hD hφ in
/-- **The equation of Knizhnik and Zamolodchikov.** Let `D` be an operator on `M₊` with `[D, a₍ₙ₎] = -n a₍ₙ₋₁₎` and
`D w_f = -κ ∑_h J^{fh}_{-1} w_h`. Let `φ_f(x) = x^{-1-λ} ∑ᵢ φ_{f,i} xⁱ` be a primary field from `M₊` to the vacuum
module that transforms in the dual of the fundamental representation, `[J^{ab}_n, φ_f(x)] = -δ_{fa} xⁿ φ_b(x)`. Then
`[D, φ_f(x)] = ∂φ_f(x)` if and only if the vectors `G_i^{fg} = φ_{f,i} w_g` satisfy the recursion

`(i - λ) G_{i+1}^{fg} - κ δ_{fg} ∑_h G_{i+1}^{hh} = ∂G_i^{fg} + κ ∑_h J^{gh}_{-1} G_i^{fh}`. -/
theorem translation_iff_recursion :
    (∀ f i v, T (𝕜 := R) (φ (f, i) v) = φ (f, i) (D v) + ((i : R) + 1 + -(1 + lam)) • φ (f, i + 1) v) ↔
      ∀ (i : ℤ) f g, ((i : R) - lam) • φ (f, i + 1) (fundamentalVec α 1 g) -
        (κ * dl R f g) • ∑ h, φ (h, i + 1) (fundamentalVec α 1 h) = T (𝕜 := R) (φ (f, i) (fundamentalVec α 1 g)) +
          κ • ∑ h, Voa.op (evenGlOPE I α 1) (g, h) (-1) (φ (f, i) (fundamentalVec α 1 h)) := by
  -- the values on `D w_g`
  have h1 : ∀ f i g, φ (f, i) (D (fundamentalVec α 1 g)) =
      -(κ • (∑ h, Voa.op (evenGlOPE I α 1) (g, h) (-1) (φ (f, i) (fundamentalVec α 1 h)) +
        dl R f g • ∑ h, φ (h, i + 1) (fundamentalVec α 1 h))) := fun f i g => by
    have h2 : ∀ h, φ (f, i) (genMode (D := evenGlOPE I α 1) (FundamentalModule I α 1) (g, h) (-1)
        (fundamentalVec α 1 h)) = Voa.op (evenGlOPE I α 1) (g, h) (-1) (φ (f, i) (fundamentalVec α 1 h)) +
          dl R f g • φ (h, i + 1) (fundamentalVec α 1 h) := fun h => by
      have h3 := hφ (g, h) (-1) f i (fundamentalVec α 1 h)
      rw [linComb_dualRep, genMode, VertexModule.adjoint_act, Voa.prod_gen, sub_neg_eq_add] at h3
      rw [h3, neg_add_cancel_right]
    rw [hw, map_neg, map_smul, map_sum]
    simp only [h2, Finset.sum_add_distrib, ← Finset.smul_sum]
  refine ⟨fun h i f g => ?_, fun h f i v => ?_⟩
  · linear_combination (norm := module) -h f i (fundamentalVec α 1 g) - h1 f i g
  · -- the defect of the covariance is a primary field that vanishes on the lowest vectors
    have h3 := hφ.translation (P := D) (P' := T (𝕜 := R)) (e := 1) (fun a n v => by rw [mul_one]; exact hD _ n v)
      (fun a n v => by
        rw [genMode, VertexModule.adjoint_act, T_prod, prod_T_left, mul_one, genMode, VertexModule.adjoint_act]
        module)
      (-(1 + lam))
    have h4 := LinearMap.congr_fun (h3.eq_zero_of_weylVec (fun g y => ?_) (f, i)) v
    · simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.zero_apply, one_mul, sub_sub, sub_eq_zero] at h4
      exact h4
    · obtain ⟨f, i⟩ := y
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, one_mul]
      linear_combination (norm := module) -h i f g - h1 f i g

variable (hK : 1 + lam + κ * Fintype.card I = 0) (hlam : κ * α = lam) (hu : ∀ m : ℕ, IsUnit (lam - m))

include hw hD hK hlam hu in
/-- **The field `φ⁻`.** Let `κ(α + K) = -1` and `λ = κα`, and let `λ - m` be invertible for `m = 0, 1, 2, …`. Let `D`
be the translation operator on `M₊`, that is, `[D, a₍ₙ₎] = -n a₍ₙ₋₁₎` and `D w_f = -κ ∑_h J^{fh}_{-1} w_h`. There is
exactly one family of fields `φ_f(x) = x^{-1-λ} ∑ᵢ φ_{f,i} xⁱ` from `M₊` to the vacuum module with

* `[J^{ab}_n, φ_f(x)] = -δ_{fa} xⁿ φ_b(x)`, and `[D, φ_f(x)] = ∂φ_f(x)`;
* `φ_f(x)w_g = x^{-1-λ} (δ_{fg}|0⟩ + O(x))`. -/
theorem existsUnique_dualField : ∃! φ : I × ℤ → FundamentalModule I α 1 →ₗ[R] (evenGlOPE I α 1).Voa,
    IsPrimaryField (dualRep I α 1) φ ∧
      (∀ f i v, T (𝕜 := R) (φ (f, i) v) = φ (f, i) (D v) + ((i : R) + 1 + -(1 + lam)) • φ (f, i + 1) v) ∧
      (∀ f g (i : ℤ), i < 0 → φ (f, i) (fundamentalVec α 1 g) = 0) ∧
      ∀ f g, φ (f, 0) (fundamentalVec α 1 g) = dl R f g • vac (𝕜 := R) := by
  obtain ⟨G, h0, hneg, hG⟩ := exists_kzSeries hK hu α
  -- the field with the values `φ_f(x)w_g = x^{-1-λ} ∑ G_i^{fg} xⁱ`
  obtain ⟨φ, h1, h2⟩ := exists_isPrimaryField (ρ := fundamentalRep I α 1) (σ := dualRep I α 1) (glOPE_isLie _ α 1)
    (u := fun g y => G y.2 y.1 g) fun a n hn g f i => by
      obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      obtain ⟨a, b⟩ := a
      rw [genMode, VertexModule.adjoint_act, Voa.prod_gen, kzSeries_current hK hlam hu h0 hneg hG, linComb_dualRep,
        linComb_fundamentalRep]
      simp only [Int.natCast_eq_zero]
  refine ⟨φ, ⟨h1, (translation_iff_recursion hw hD h1).mpr fun i f g => ?_, fun f g i hi => ?_, fun f g => ?_⟩,
    fun φ' ⟨k1, k2, k3, k4⟩ => k1.ext_of_weylVec h1 fun g ⟨f, i⟩ => ?_⟩
  · simp only [fundamentalVec, h2]
    exact hG i f g
  · exact (h2 g (f, i)).trans (hneg i hi f g)
  · exact (h2 g (f, 0)).trans (h0 f g)
  -- the recursion determines the values on the lowest vectors
  · rcases lt_or_ge i 0 with hi | hi
    · exact (k3 f g i hi).trans ((h2 g (f, i)).trans (hneg i hi f g)).symm
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    clear hi
    induction n generalizing f g with
    | zero => exact (k4 f g).trans ((h2 g (f, 0)).trans (h0 f g)).symm
    | succ n ih =>
      have e := (translation_iff_recursion hw hD k1).mp k2 n
      have e' := hG n
      rw [Nat.cast_succ, h2, ← sub_eq_zero]
      refine eq_zero_of_shift hK hu n (U := fun f g => φ' (f, n + 1) (fundamentalVec α 1 g) - G (n + 1) f g)
        (fun f g => ?_) f g
      have e1 := e f g
      simp only [ih, h2] at e1
      rw [Finset.sum_sub_distrib]
      linear_combination (norm := (push_cast; module)) e1 - e' f g

end DualField

/-! ### The product of the two fields -/

section Product

attribute [local instance] weylVertexModule VertexModule.adjoint

/-- **The product of the two fields is in the channel of the vacuum.** Let the currents have the form
`α tr(xy) + β tr(x) tr(y)`, let `D` be an operator on `M₊` with `[D, a₍ₙ₎] = -n a₍ₙ₋₁₎`, and let `φ⁻_f(x)` be a primary
field from `M₊` to the vacuum module that transforms in the dual of the fundamental representation, with
`[D, φ⁻_f(x)] = ∂φ⁻_f(x)` and `φ⁻_f(x)w_g = x^{-1-λ} (δ_{fg}|0⟩ + O(x))`, as in the previous theorem. Let
`φ⁺_g(x)v = e^{xD} Y(v, -x)w_g` be the field from the vacuum module to `M₊` with `φ⁺_g(0)|0⟩ = w_g`. Then
`φ⁻_f(x) φ⁺_g(x') = (x - x')^{-1-λ} (δ_{fg} + O(x - x'))` as operators on the vacuum module. -/
theorem exists_isVacuumChannel_dualField {α β lam : R} {D : Module.End R (FundamentalModule I α β)}
    (hD : ∀ (a : (evenGlOPE I α β).Voa) (n : ℤ) (x : FundamentalModule I α β),
      D (VertexModule.act (R := R) n a x) =
        VertexModule.act (R := R) n a (D x) - (n : R) • VertexModule.act (R := R) (n - 1) a x)
    {φ : I × ℤ → FundamentalModule I α β →ₗ[R] (evenGlOPE I α β).Voa} (h1 : IsPrimaryField (dualRep I α β) φ)
    (h2 : ∀ f i v, T (𝕜 := R) (φ (f, i) v) = φ (f, i) (D v) + ((i : R) + 1 + -(1 + lam)) • φ (f, i + 1) v)
    (h3 : ∀ f g (i : ℤ), i < 0 → φ (f, i) (fundamentalVec α β g) = 0)
    (h4 : ∀ f g, φ (f, 0) (fundamentalVec α β g) = dl R f g • vac (𝕜 := R)) (f g : I) :
    ∃ h : IsVacuumChannel (fun i => φ (f, i))
        (fun j => fieldOfVector (V := (evenGlOPE I α β).Voa) D j (fundamentalVec α β g)) (1 + lam),
      ∀ i, fusion h 0 (i, 0) = if i = 0 then dl R f g • LinearMap.id else 0 := by
  have hχ : IsPrimaryField (fundamentalRep I α β) fun y : I × ℤ =>
      fieldOfVector (V := (evenGlOPE I α β).Voa) D y.2 (fundamentalVec α β y.1) :=
    isPrimaryField_fieldOfVector hD (fun a _ hn f => genMode_weylVec_pos _ a f hn) fun a f => genMode_weylVec_zero _ a f
  have hb (g : I) (v : (evenGlOPE I α β).Voa) : ∃ K : ℕ, ∀ j : ℤ, j < -K →
      fieldOfVector (V := (evenGlOPE I α β).Voa) D j (fundamentalVec α β g) v = 0 := by
    obtain ⟨B, hB⟩ := exists_fieldOfVector_eq_zero (V := (evenGlOPE I α β).Voa) D (fundamentalVec α β g) v
    exact ⟨B.natAbs, fun j hj => hB j (by omega)⟩
  have ht (a : I × I) (f g : I) : Finsupp.linearCombination R (fun f' => dl R f' g) ((dualRep I α β).act a f) +
      Finsupp.linearCombination R (dl R f) ((fundamentalRep I α β).act a g) = 0 := by
    obtain ⟨a, b⟩ := a
    rw [linComb_dualRep, linComb_fundamentalRep, smul_eq_mul, smul_eq_mul, dl_comm b g]
    ring
  exact h1.exists_isVacuumChannel hχ hb h2 (fun g j v => translate_fieldOfVector hD j _ v) ht
    (fun g j hj => fieldOfVector_vac_of_neg hj _) (fun f g i hi => by rw [fieldOfVector_zero_vac]; exact h3 f g i hi)
    (fun f g => by rw [fieldOfVector_zero_vac]; exact h4 f g) (neg_add_cancel _) f g

end Product

end VertexAlgebraTools
