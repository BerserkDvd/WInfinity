module

public import VertexAlgebraTools.Algebra.Eigenvectors
public import Mathlib.LinearAlgebra.Lagrange
public import W1Infinity.Boxes.Model.BoxSeries

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Modules whose states are labelled by configurations of boxes

A box model (`Yangian.BoxModel`) is a set of configurations. A configuration `Λ` is a finite multiset of weights. The
model also contains, for every configuration `Λ`, the set `A(Λ)` of the weights that can be added to it, the set `R(Λ)`
of the weights that can be removed, and numbers `r_Λ(s)` for the elements `s` of these two sets. The eigenvalue of
`ψ(u)` on a state with the configuration `Λ` is `1 + σ₃ ∑ₛ r_Λ(s)/(u - s)`. For `ε₁`, `ε₂` linearly independent over `ℚ`
the plane partitions form a box model (`planePartitionModel`).

A system of states (`BoxModel.IsStates`) in a module consists of joint eigenvectors `x_Λ ≠ 0` of the `ψ_n` with

  `e_j x_Λ = ∑_{s ∈ A(Λ)} sʲ a(Λ, s) x_{Λ+s}`,   `f_j x_Λ = ∑_{s ∈ R(Λ)} sʲ b(Λ, s) x_{Λ-s}`,

where `a(Λ, s) ≠ 0` and `a(Λ, s) b(Λ + s, s) = -r_Λ(s)`. Suppose that `σ₃ ≠ 0` and that the characteristic is zero.

* `BoxModel.IsStates.linearIndependent`: the vectors `x_Λ` are linearly independent.
* `BoxModel.raised_eq_span`: the `x_Λ` with `n` boxes span the space of level `n`, the span of the vectors
  `e_{j₁} ⋯ e_{jₙ} x₀`.
* `BoxModel.exists_isStates_of_e`: if `x₀` is a highest weight vector and the `e_j` act on vectors `x_Λ ≠ 0` as above,
  with `a ≠ 0`, then the `x_Λ` form a system of states. So the action of the `e_j` determines the action of the `f_j`
  and of the `ψ_n`.
* `BoxModel.exists_isStates`: let `v ≠ 0` be a highest weight vector, and suppose that a vector of level `n ≥ 1` that is
  annihilated by all `f_j` is zero. If `r_Λ(s) ≠ 0` for all `Λ` and all `s ∈ A(Λ)`, then there is a system of states
  with `x₀ = v`.

## The proofs

For a polynomial `p` put `E(p) = ∑ⱼ pⱼ e_j` (`Yangian.polyOp`). For `s ∈ A(Λ)` let `ℓ_s` be the Lagrange polynomial: it
is `1` at `s` and `0` at the other elements of `A(Λ)`. Let `Λ` have `n` boxes, and suppose that the `f_j` and `ψ_n` act
on the states with at most `n` boxes, and the `e_j` on the states with less than `n` boxes, in the required way. Then
`[e_j, f_i] = ψ_{i+j}` gives (`BoxModel.exists_F_polyOp`)

  `f_i E(p) x_Λ = ∑_{s ∈ A(Λ)} p(s) ∑_{s' ∈ R(Λ+s)} s'ⁱ γ(s, s') x_{Λ+s-s'}`   with   `γ(s, s) = -r_Λ(s)`.

For `exists_isStates_of_e` note that `E(ℓ_s) x_Λ = a(Λ, s) x_{Λ+s}`. So the formula for `p = ℓ_s` describes
`f_i x_{Λ+s}`, and `Relations.psi_polyOp_E` gives the eigenvalues of the `ψ_n` on `x_{Λ+s}`. This is an induction on the
number of boxes.

For `exists_isStates` the states are defined by recursion: for every configuration `Λ' ≠ 0` choose a box `s ∈ R(Λ')`,
and put `x_{Λ'} = E(ℓ_s) x_{Λ'-s}`.

* If `p` vanishes on `A(Λ)`, then all `f_i` annihilate `E(p) x_Λ` by the formula, so `E(p) x_Λ = 0`. Therefore
  `e_j x_Λ = ∑_{s ∈ A(Λ)} sʲ E(ℓ_s) x_Λ`.
* The vectors `x_{Λ+s-s'}` with `s' ∈ R(Λ+s)` are linearly independent, and `γ(s, s) ≠ 0`. So `E(ℓ_s) x_Λ ≠ 0`.
* Let `s` and `s'` be different elements of `R(Λ')`. The quadratic relations between the `e_j`, applied to
  `x_{Λ'-s-s'}`, show that `E(ℓ_s) x_{Λ'-s}` and `E(ℓ_{s'}) x_{Λ'-s'}` are proportional (`BoxModel.exchange`,
  `BoxModel.exists_smul_eq`). So `E(ℓ_s) x_{Λ'-s} = a(Λ'-s, s) x_{Λ'}` with a factor `a(Λ'-s, s) ≠ 0` for all elements
  `s` of `R(Λ')`, and not only for the chosen one.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian

open VertexAlgebraTools GeneratingFunctions

/-- The combinatorics of a module whose states are labelled by configurations of boxes. A configuration is given by the
multiset of the weights of its boxes. -/
structure BoxModel {K : Type*} [Field K] (ε₁ ε₂ : K) (χ : ℕ → K) where
  /-- The configurations. -/
  mem : Set (Multiset K)
  /-- The weights of the boxes that can be added to a configuration. -/
  add : Multiset K → Finset K
  /-- The weights of the boxes that can be removed from a configuration. -/
  rem : Multiset K → Finset K
  /-- The eigenvalue of `ψ(u)` on the configuration `Λ` is `1 + σ₃ ∑ₛ res Λ s/(u - s)`. The sum is over the weights of
  the boxes that can be added or removed. -/
  res : Multiset K → K → K
  /-- There is a configuration without boxes. -/
  zero_mem : 0 ∈ mem
  /-- The box `s` can be added to `Λ` if and only if `Λ + s` is a configuration. -/
  mem_add : ∀ Λ ∈ mem, ∀ s, s ∈ add Λ ↔ s ::ₘ Λ ∈ mem
  /-- The box `s` can be removed from `Λ` if and only if `Λ = Λ' + s` for a configuration `Λ'`. -/
  mem_rem : ∀ Λ ∈ mem, ∀ s, s ∈ rem Λ ↔ ∃ Λ' ∈ mem, Λ = s ::ₘ Λ'
  /-- A box that can be added and a box that can be removed have different weights. -/
  disjoint : ∀ Λ ∈ mem, Disjoint (add Λ) (rem Λ)
  /-- The eigenvalue of `ψ_n` on `Λ` is `∑ₛ res Λ s · sⁿ`. The sum is over the boxes that can be added or removed. -/
  boxPsi_eq : ∀ Λ ∈ mem, ∀ n,
    boxPsi ε₁ ε₂ χ Λ n = ∑ s ∈ add Λ, res Λ s * s ^ n + ∑ s ∈ rem Λ, res Λ s * s ^ n
  /-- The residue at `s` changes its sign when the box `s` is added. -/
  res_cons : ∀ Λ ∈ mem, ∀ s ∈ add Λ, res (s ::ₘ Λ) s = -res Λ s
  /-- A box can be removed from every configuration that is not empty. -/
  exists_rem : ∀ Λ ∈ mem, Λ ≠ 0 → (rem Λ).Nonempty
  /-- Two different boxes that can be added to `Λ` can be added one after the other. -/
  diamond : ∀ Λ ∈ mem, ∀ s t, s ≠ t → s ::ₘ Λ ∈ mem → t ::ₘ Λ ∈ mem → s ::ₘ t ::ₘ Λ ∈ mem
  /-- If `s` and `t` can be removed from `Λ`, then `Λ` without both is a configuration. -/
  codiamond : ∀ Λ ∈ mem, ∀ s ∈ rem Λ, ∀ t ∈ rem Λ, s ≠ t → ∃ Λ' ∈ mem, Λ = s ::ₘ t ::ₘ Λ'
  /-- The weights of two boxes that can be removed do not differ by `ε₁`, `ε₂` or `ε₃`. -/
  rem_sep : ∀ Λ ∈ mem, ∀ s ∈ rem Λ, ∀ t ∈ rem Λ, s ≠ t → s - t ≠ ε₁ ∧ s - t ≠ ε₂ ∧ s - t ≠ eps₃ ε₁ ε₂

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] {ε₁ ε₂ : K} {χ : ℕ → K}

open Classical in
/-- The vectors `x_Λ` of a module form a system of states for the box model `B`: they are joint eigenvectors of the
`ψ_n` with the eigenvalues `boxPsi ε₁ ε₂ χ Λ`, the `e_j` add a box and the `f_j` remove one, with the amplitudes `a` and
`b`. -/
structure BoxModel.IsStates (B : BoxModel ε₁ ε₂ χ) (E F Ψ : ℕ → Module.End K M) (x : Multiset K → M)
    (a b : Multiset K → K → K) : Prop where
  /-- The states are not zero. -/
  ne_zero : ∀ Λ ∈ B.mem, x Λ ≠ 0
  /-- `ψ_n x_Λ = χ_{Λ,n} x_Λ`, where `χ_Λ(u) = χ(u) ∏_{h ∈ Λ} φ(u - h)`. -/
  psi : ∀ Λ ∈ B.mem, ∀ n, Ψ n (x Λ) = boxPsi ε₁ ε₂ χ Λ n • x Λ
  /-- `e_j x_Λ = ∑_{s ∈ A(Λ)} sʲ a(Λ, s) x_{Λ+s}`. -/
  e : ∀ Λ ∈ B.mem, ∀ j, E j (x Λ) = ∑ s ∈ B.add Λ, (s ^ j * a Λ s) • x (s ::ₘ Λ)
  /-- `f_j x_Λ = ∑_{s ∈ R(Λ)} sʲ b(Λ, s) x_{Λ-s}`. -/
  f : ∀ Λ ∈ B.mem, ∀ j, F j (x Λ) = ∑ s ∈ B.rem Λ, (s ^ j * b Λ s) • x (Λ.erase s)
  /-- `a(Λ, s) ≠ 0`. -/
  a_ne_zero : ∀ Λ ∈ B.mem, ∀ s ∈ B.add Λ, a Λ s ≠ 0
  /-- `a(Λ, s) b(Λ + s, s) = -r_Λ(s)`. -/
  mul_eq : ∀ Λ ∈ B.mem, ∀ s ∈ B.add Λ, a Λ s * b (s ::ₘ Λ) s = -B.res Λ s

namespace BoxModel

variable {E F Ψ : ℕ → Module.End K M}

/-! ### Joint eigenvectors and Lagrange interpolation -/

section Operators

open Polynomial
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-- If `e_j w = ∑_{i ∈ A} sᵢʲ yᵢ` for all `j`, then `E(p)w = ∑_{i ∈ A} p(sᵢ) yᵢ`. -/
theorem polyOp_apply_eq_sum {ι : Type*} {w : M} {A : Finset ι} {s : ι → K} {y : ι → M}
    (h : ∀ j, E j w = ∑ i ∈ A, s i ^ j • y i) (p : K[X]) : polyOp E p w = ∑ i ∈ A, p.eval (s i) • y i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq, eval_add, add_smul, Finset.sum_add_distrib]
  | monomial j c => simp only [polyOp_monomial, LinearMap.smul_apply, h, Finset.smul_sum, eval_monomial, mul_smul]

/-- `f_i E(p) = E(p) f_i - ∑ⱼ pⱼ ψ_{i+j}`. -/
theorem F_polyOp (hY : Relations (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) E F Ψ) (i : ℕ) (p : K[X]) (w : M) :
    F i (polyOp E p w) = polyOp E p (F i w) - polyOp (fun j => Ψ (j + i)) p w := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, hp, hq]
    abel
  | monomial j c =>
    have h := LinearMap.congr_fun (hY.ef j i) w
    rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp] at h
    simp only [polyOp_monomial, LinearMap.smul_apply, map_smul, ← smul_sub, ← h, sub_sub_cancel]

variable [DecidableEq K] {A : Finset K} {s s' : K}

/-- The values of the Lagrange polynomials: `ℓ_s(s) = 1`, and `ℓ_s(s') = 0` for the other elements `s'` of `A`. -/
theorem eval_basis (hs' : s' ∈ A) : (Lagrange.basis A id s).eval s' = if s' = s then 1 else 0 := by
  split_ifs with h
  · exact h ▸ Lagrange.eval_basis_self (v := id) (Set.injOn_id _) hs'
  · exact Lagrange.eval_basis_of_ne (v := id) (Ne.symm h) hs'

/-- `∑_{s' ∈ A} ℓ_s(s') z_{s'} = z_s`. -/
theorem sum_eval_basis_smul (hs : s ∈ A) (z : K → M) : ∑ s' ∈ A, (Lagrange.basis A id s).eval s' • z s' = z s := by
  rw [Finset.sum_eq_single_of_mem s hs fun s' hs' hne => by rw [eval_basis hs', ite_eq_right hne, zero_smul],
    eval_basis hs, ite_eq_left rfl, one_smul]

/-- If `e_j w = ∑_{s ∈ A} sʲ y_s` for all `j`, then `E((X - s)ℓ_s)w = 0`. -/
theorem polyOp_sub_mul_basis {w : M} {y : K → M} (h : ∀ j, E j w = ∑ s ∈ A, s ^ j • y s) (s : K) :
    polyOp E ((X - C s) * Lagrange.basis A id s) w = 0 := by
  rw [polyOp_apply_eq_sum h]
  refine Finset.sum_eq_zero fun s' hs' => ?_
  rw [eval_mul, eval_basis hs', eval_sub, eval_X, eval_C, mul_ite, mul_one, mul_zero, ite_smul, zero_smul]
  exact ite_eq_right_iff.mpr fun e => by rw [e, sub_self, zero_smul]

/-- If `E(p)w = 0` for all polynomials `p` that vanish on `A`, then `e_j w = ∑_{s ∈ A} sʲ E(ℓ_s)w`. -/
theorem apply_eq_sum_basis {w : M} (h : ∀ p : K[X], (∀ s ∈ A, p.eval s = 0) → polyOp E p w = 0) (j : ℕ) :
    E j w = ∑ s ∈ A, s ^ j • polyOp E (Lagrange.basis A id s) w := by
  have h1 := h (X ^ j - ∑ s ∈ A, s ^ j • Lagrange.basis A id s) fun s hs => by
    simp only [eval_sub, eval_pow, eval_X, eval_finsetSum, eval_smul, eval_basis hs, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, hs, ite_true, sub_self]
  rw [map_sub, polyOp_X_pow, LinearMap.sub_apply, sub_eq_zero] at h1
  simp only [h1, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]

omit [DecidableEq K] in
/-- **Two boxes in different order.** Let `e_j w = ∑_{s ∈ A} sʲ z_s`, and let `e_j z_s = ∑_{s' ∈ A'(s)} s'ʲ y_{s,s'}`
for `s ∈ A`. Then `P(s' - s) y_{s,s'} = -P(s - s') y_{s',s}`, where `P(z) = (z - ε₁)(z - ε₂)(z - ε₃)`.

For a polynomial `q(x, y) = ∑ q_{ij} xⁱyʲ` put `E(q) = ∑ q_{ij} e_i e_j`. Then `E(q)w = ∑_{s,s'} q(s', s) y_{s,s'}`. The
relations between the `e_j` say that `E(P(x - y)q(x, y)) = -E(P(x - y)q(y, x))` (`Bounded.pairMap_box`). Take for `q` a
polynomial that is `1` at `(s', s)` and `0` at the other pairs of weights that occur. -/
theorem exchange (hE : ∀ i j, cubic (sigma₂ ε₁ ε₂) E E i j - sigma₃ ε₁ ε₂ • anti (E i) (E j) = 0) {w : M}
    {A' : K → Finset K} {z : K → M} {y : K → K → M} (hw : ∀ j, E j w = ∑ s ∈ A, s ^ j • z s)
    (hz : ∀ s ∈ A, ∀ j, E j (z s) = ∑ s' ∈ A' s, s' ^ j • y s s') (hs : s ∈ A) (hs' : s' ∈ A)
    (h : s' ∈ A' s) (h' : s ∈ A' s') :
    ((s' - s - ε₁) * (s' - s - ε₂) * (s' - s - eps₃ ε₁ ε₂)) • y s s' =
      -(((s - s' - ε₁) * (s - s' - ε₂) * (s - s' - eps₃ ε₁ ε₂)) • y s' s) := by
  classical
  -- the value of an element of `K[x, y]` at `(c, d)`
  let ev : K → K → K[X] ⊗[K] K[X] →ₐ[K] K := fun c d =>
    Algebra.TensorProduct.lift (aeval c) (aeval d) fun _ _ => Commute.all _ _
  have hev : ∀ c d p q, ev c d (p ⊗ₜ q) = p.eval c * q.eval d := fun c d p q => by
    rw [Algebra.TensorProduct.lift_tmul, coe_aeval_eq_eval, coe_aeval_eq_eval]
  have hbox : ∀ c d, ev c d (Bounded.boxPoly ε₁ ε₂) = (c - d - ε₁) * (c - d - ε₂) * (c - d - eps₃ ε₁ ε₂) :=
    fun c d => by
      simp only [Bounded.boxPoly, map_mul, map_sub, hev, AlgHom.commutes, eval_X, eval_one, mul_one, one_mul,
        Algebra.algebraMap_self, RingHom.id_apply]
  have hpair : ∀ T, Bounded.pairMap E w T = ∑ c ∈ A, ∑ d ∈ A' c, ev d c T • y c d := fun T => by
    induction T using TensorProduct.inductionOn with
    | add T T' hT hT' => simp only [map_add, hT, hT', add_smul, Finset.sum_add_distrib]
    | tmul p q =>
      rw [Bounded.pairMap_tmul, polyOp_apply_eq_sum hw, map_sum]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [map_smul, polyOp_apply_eq_sum (hz c hc), Finset.smul_sum]
      exact Finset.sum_congr rfl fun d _ => by rw [hev, smul_smul, mul_comm]
  -- Lagrange polynomials for the set of all weights that occur
  let U := A ∪ A.biUnion A'
  have hU : ∀ c ∈ A, c ∈ U := fun c hc => Finset.mem_union_left _ hc
  have hU' : ∀ c ∈ A, ∀ d ∈ A' c, d ∈ U := fun c hc d hd =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, hc, hd⟩)
  have key : ∀ c ∈ A, ∀ d ∈ A' c,
      Bounded.pairMap E w (Bounded.boxPoly ε₁ ε₂ * Lagrange.basis U id d ⊗ₜ Lagrange.basis U id c) =
        ((d - c - ε₁) * (d - c - ε₂) * (d - c - eps₃ ε₁ ε₂)) • y c d := fun c hc d hd => by
    rw [hpair, Finset.sum_eq_single_of_mem c hc, Finset.sum_eq_single_of_mem d hd]
    · rw [map_mul, hbox, hev, eval_basis (hU c hc), eval_basis (hU' c hc d hd), ite_eq_left rfl, ite_eq_left rfl,
        mul_one, mul_one]
    · intro d' hd' hne
      rw [map_mul, hev, eval_basis (hU' c hc d' hd'), ite_eq_right hne, zero_mul, mul_zero, zero_smul]
    · intro c' hc' hne
      refine Finset.sum_eq_zero fun d' _ => ?_
      rw [map_mul, hev, eval_basis (hU c' hc'), ite_eq_right hne, mul_zero, mul_zero, zero_smul]
  rw [← key s hs s' h, ← key s' hs' s h', Bounded.pairMap_box hE, Algebra.TensorProduct.comm_tmul]

end Operators

/-! ### Adding and removing boxes -/

section Combinatorics

open scoped Classical

variable {B : BoxModel ε₁ ε₂ χ} {Λ : Multiset K} {s s' : K}

/-- If `s ∈ A(Λ)`, then `Λ + s` is a configuration. -/
theorem cons_mem (hΛ : Λ ∈ B.mem) (hs : s ∈ B.add Λ) : s ::ₘ Λ ∈ B.mem := (B.mem_add Λ hΛ s).mp hs

/-- If `s ∈ A(Λ)`, then `s ∈ R(Λ + s)`. -/
theorem mem_rem_cons (hΛ : Λ ∈ B.mem) (hs : s ∈ B.add Λ) : s ∈ B.rem (s ::ₘ Λ) :=
  (B.mem_rem _ (cons_mem hΛ hs) s).mpr ⟨Λ, hΛ, rfl⟩

/-- If `s ∈ R(Λ)`, then `Λ - s` is a configuration. -/
theorem erase_mem (hΛ : Λ ∈ B.mem) (hs : s ∈ B.rem Λ) : Λ.erase s ∈ B.mem := by
  obtain ⟨Λ', h, rfl⟩ := (B.mem_rem Λ hΛ s).mp hs
  rwa [Multiset.erase_cons_head]

/-- If `s ∈ R(Λ)`, then `(Λ - s) + s = Λ`. -/
theorem cons_erase (hΛ : Λ ∈ B.mem) (hs : s ∈ B.rem Λ) : s ::ₘ Λ.erase s = Λ := by
  obtain ⟨Λ', -, rfl⟩ := (B.mem_rem Λ hΛ s).mp hs
  rw [Multiset.erase_cons_head]

/-- If `s ∈ R(Λ)`, then `s ∈ A(Λ - s)`. -/
theorem mem_add_erase (hΛ : Λ ∈ B.mem) (hs : s ∈ B.rem Λ) : s ∈ B.add (Λ.erase s) :=
  (B.mem_add _ (erase_mem hΛ hs) s).mpr ((cons_erase hΛ hs).symm ▸ hΛ)

/-- If `s ∈ R(Λ)`, then `Λ - s` has one box less than `Λ`. -/
theorem card_erase (hΛ : Λ ∈ B.mem) (hs : s ∈ B.rem Λ) : Multiset.card (Λ.erase s) + 1 = Multiset.card Λ := by
  conv_rhs => rw [← cons_erase hΛ hs, Multiset.card_cons]

/-- Induction on the number of boxes: a property that holds for the empty configuration, and that holds for `Λ ≠ 0` if
it holds for all `Λ - s` with `s ∈ R(Λ)`, holds for all configurations. -/
theorem induction_on_boxes (B : BoxModel ε₁ ε₂ χ) {p : Multiset K → Prop} (zero : p 0)
    (step : ∀ Λ ∈ B.mem, Λ ≠ 0 → (∀ s ∈ B.rem Λ, p (Λ.erase s)) → p Λ) : ∀ Λ ∈ B.mem, p Λ := by
  have h : ∀ n, ∀ Λ ∈ B.mem, Multiset.card Λ = n → p Λ := fun n => by
    induction n with
    | zero => exact fun Λ _ h => Multiset.card_eq_zero.mp h ▸ zero
    | succ n ih =>
      refine fun Λ hΛ h => step Λ hΛ (fun h0 => ?_) fun s hs =>
        ih _ (erase_mem hΛ hs) (Nat.succ_injective ((card_erase hΛ hs).trans h))
      rw [h0, Multiset.card_zero] at h
      omega
  exact fun Λ hΛ => h _ Λ hΛ rfl

/-- For different boxes `s`, `s'` the two statements "`s` can be removed from `Λ` and then `s'` can be added" and "`s'`
can be added to `Λ` and then `s` can be removed" are equivalent. -/
theorem mem_rem_and_mem_add_iff (hΛ : Λ ∈ B.mem) : s ∈ B.rem Λ ∧ s' ∈ (B.add (Λ.erase s)).erase s ↔
    s ∈ (B.rem (s' ::ₘ Λ)).erase s' ∧ s' ∈ B.add Λ := by
  simp only [Finset.mem_erase]
  constructor
  · rintro ⟨hs, hne, hs'⟩
    have h1 := cons_mem (erase_mem hΛ hs) hs'
    have h2 := B.diamond _ (erase_mem hΛ hs) s' s hne h1 (by rwa [cons_erase hΛ hs])
    rw [cons_erase hΛ hs] at h2
    refine ⟨⟨hne.symm, (B.mem_rem _ h2 s).mpr ⟨_, h1, ?_⟩⟩, (B.mem_add Λ hΛ s').mpr h2⟩
    rw [Multiset.cons_swap, cons_erase hΛ hs]
  · rintro ⟨⟨hne, hs⟩, hs'⟩
    obtain ⟨Λ₂, h2, e⟩ := B.codiamond _ (cons_mem hΛ hs') s hs s' (mem_rem_cons hΛ hs') hne
    obtain ⟨Λ₁, h1, e1⟩ := (B.mem_rem _ (cons_mem hΛ hs') s).mp hs
    rw [e, Multiset.cons_inj_right] at e1
    rw [Multiset.cons_swap, Multiset.cons_inj_right] at e
    subst e
    rw [Multiset.erase_cons_head]
    exact ⟨(B.mem_rem _ hΛ s).mpr ⟨_, h2, rfl⟩, hne.symm, (B.mem_add _ h2 s').mpr (e1 ▸ h1)⟩

end Combinatorics

/-! ### The operators `f_j` -/

section States

open Polynomial
open scoped Classical

variable {B : BoxModel ε₁ ε₂ χ} {x : Multiset K → M} {a : Multiset K → K → K} {Λ : Multiset K} {s s' : K} {N : ℕ}

/-- If `e_j x_Λ = ∑_{s ∈ A(Λ)} sʲ a(Λ, s) x_{Λ+s}` for all `j`, then `E(ℓ_s) x_Λ = a(Λ, s) x_{Λ+s}`. -/
theorem polyOp_basis (h : ∀ j, E j (x Λ) = ∑ s ∈ B.add Λ, (s ^ j * a Λ s) • x (s ::ₘ Λ)) (hs : s ∈ B.add Λ) :
    polyOp E (Lagrange.basis (B.add Λ) id s) (x Λ) = a Λ s • x (s ::ₘ Λ) := by
  rw [polyOp_apply_eq_sum (y := fun s => a Λ s • x (s ::ₘ Λ)) (by simpa only [mul_smul] using h),
    sum_eval_basis_smul hs]

/-- **The formula for** `f_i E(p) x_Λ`. Suppose that `x_Λ` is a joint eigenvector of the `ψ_n`, that
`f_j x_Λ = ∑_{s ∈ R(Λ)} sʲ β(s) x_{Λ-s}` with `a(Λ - s, s) β(s) = r_Λ(s)`, and that the `e_j` act on the vectors
`x_{Λ-s}` with the amplitudes `a`. Then `f_i E(p) x_Λ = ∑_{s ∈ A(Λ)} p(s) ∑_{s' ∈ R(Λ+s)} s'ⁱ γ(s, s') x_{Λ+s-s'}` with
`γ(s, s) = -r_Λ(s)` and `γ(s, s') = β(s') a(Λ - s', s)` for `s' ≠ s`.

The proof uses `f_i E(p) = E(p) f_i - ∑ⱼ pⱼ ψ_{i+j}`. The terms of `E(p) f_i x_Λ` in which the same box is removed and
added cancel the terms with `s ∈ R(Λ)` in the eigenvalues of the `ψ_{i+j}`. -/
theorem exists_F_polyOp_coeff (hY : Relations (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) E F Ψ) (hΛ : Λ ∈ B.mem)
    (hψ : ∀ n, Ψ n (x Λ) = boxPsi ε₁ ε₂ χ Λ n • x Λ) {β : K → K}
    (hF : ∀ j, F j (x Λ) = ∑ s ∈ B.rem Λ, (s ^ j * β s) • x (Λ.erase s))
    (hβ : ∀ s ∈ B.rem Λ, a (Λ.erase s) s * β s = B.res Λ s)
    (hE : ∀ s ∈ B.rem Λ, ∀ j, E j (x (Λ.erase s)) =
      ∑ s' ∈ B.add (Λ.erase s), (s' ^ j * a (Λ.erase s) s') • x (s' ::ₘ Λ.erase s)) :
    ∃ γ : K → K → K, (∀ s, γ s s = -B.res Λ s) ∧ (∀ s s', s' ≠ s → γ s s' = β s' * a (Λ.erase s') s) ∧
      ∀ i p, F i (polyOp E p (x Λ)) =
        ∑ s ∈ B.add Λ, p.eval s • ∑ s' ∈ B.rem (s ::ₘ Λ), (s' ^ i * γ s s') • x ((s ::ₘ Λ).erase s') := by
  obtain ⟨γ, hγ, hγ'⟩ : ∃ γ : K → K → K, (∀ s, γ s s = -B.res Λ s) ∧
      ∀ s s', s' ≠ s → γ s s' = β s' * a (Λ.erase s') s :=
    ⟨fun s s' => if s' = s then -B.res Λ s else β s' * a (Λ.erase s') s, fun _ => ite_eq_left rfl,
      fun _ _ h => ite_eq_right h⟩
  refine ⟨γ, hγ, hγ', fun i p => ?_⟩
  have h1 : polyOp (fun j => Ψ (j + i)) p (x Λ) =
      ∑ s ∈ B.rem Λ, p.eval s • s ^ i • B.res Λ s • x Λ + ∑ s ∈ B.add Λ, p.eval s • s ^ i • B.res Λ s • x Λ := by
    rw [← Finset.sum_union (B.disjoint Λ hΛ).symm]
    refine polyOp_apply_eq_sum (fun j => ?_) p
    rw [hψ, B.boxPsi_eq Λ hΛ, add_comm, ← Finset.sum_union (B.disjoint Λ hΛ).symm, Finset.sum_smul]
    exact Finset.sum_congr rfl fun s _ => by module
  have h2 : polyOp E p (F i (x Λ)) = ∑ s ∈ B.rem Λ, p.eval s • s ^ i • B.res Λ s • x Λ +
      ∑ s ∈ B.rem Λ, ∑ s' ∈ (B.add (Λ.erase s)).erase s,
        (s ^ i * β s * p.eval s' * a (Λ.erase s) s') • x (s' ::ₘ Λ.erase s) := by
    rw [hF, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [map_smul, polyOp_apply_eq_sum (y := fun s' => a (Λ.erase s) s' • x (s' ::ₘ Λ.erase s)) (by
      simpa only [mul_smul] using hE s hs), ← Finset.add_sum_erase _ _ (mem_add_erase hΛ hs), smul_add,
      Finset.smul_sum, cons_erase hΛ hs, ← hβ s hs]
    exact congrArg₂ _ (by module) (Finset.sum_congr rfl fun s' _ => by module)
  have h3 : ∑ s ∈ B.rem Λ, ∑ s' ∈ (B.add (Λ.erase s)).erase s,
        (s ^ i * β s * p.eval s' * a (Λ.erase s) s') • x (s' ::ₘ Λ.erase s) =
      ∑ s' ∈ B.add Λ, ∑ s ∈ (B.rem (s' ::ₘ Λ)).erase s',
        (s ^ i * β s * p.eval s' * a (Λ.erase s) s') • x (s' ::ₘ Λ.erase s) :=
    Finset.sum_comm' fun _ _ => mem_rem_and_mem_add_iff hΛ
  rw [F_polyOp hY, h1, h2, h3, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [← Finset.add_sum_erase _ _ (mem_rem_cons hΛ hs), hγ, Multiset.erase_cons_head, smul_add, Finset.smul_sum,
    sub_eq_neg_add]
  refine congrArg₂ _ (by module) (Finset.sum_congr rfl fun s' hs' => ?_)
  have hne := Finset.ne_of_mem_erase hs'
  rw [hγ' s s' hne, Multiset.erase_cons_tail Λ hne.symm]
  module

/-- The formula for `f_i E(p) x_Λ` of `exists_F_polyOp_coeff`, with `γ(s, s) = r_{Λ+s}(s)` for the coefficients on the
diagonal. -/
theorem exists_F_polyOp (hY : Relations (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) E F Ψ) (hΛ : Λ ∈ B.mem)
    (hψ : ∀ n, Ψ n (x Λ) = boxPsi ε₁ ε₂ χ Λ n • x Λ) {β : K → K}
    (hF : ∀ j, F j (x Λ) = ∑ s ∈ B.rem Λ, (s ^ j * β s) • x (Λ.erase s))
    (hβ : ∀ s ∈ B.rem Λ, a (Λ.erase s) s * β s = B.res Λ s)
    (hE : ∀ s ∈ B.rem Λ, ∀ j, E j (x (Λ.erase s)) =
      ∑ s' ∈ B.add (Λ.erase s), (s' ^ j * a (Λ.erase s) s') • x (s' ::ₘ Λ.erase s)) :
    ∃ γ : K → K → K, (∀ s ∈ B.add Λ, γ s s = B.res (s ::ₘ Λ) s) ∧ ∀ i p, F i (polyOp E p (x Λ)) =
      ∑ s ∈ B.add Λ, p.eval s • ∑ s' ∈ B.rem (s ::ₘ Λ), (s' ^ i * γ s s') • x ((s ::ₘ Λ).erase s') :=
  let ⟨γ, hγ, _, h⟩ := exists_F_polyOp_coeff hY hΛ hψ hF hβ hE
  ⟨γ, fun s hs => (hγ s).trans (B.res_cons Λ hΛ s hs).symm, h⟩

/-- The assumptions of `BoxModel.exists_isStates_of_e` for the states with less than `N` boxes: `x₀` is a highest weight
vector with the eigenvalues `χ`, and the `e_j` act on the vectors `x_Λ ≠ 0` by adding a box, with amplitudes
`a(Λ, s) ≠ 0`. -/
structure StatesBelow (B : BoxModel ε₁ ε₂ χ) (N : ℕ) (E F Ψ : ℕ → Module.End K M) (x : Multiset K → M)
    (a : Multiset K → K → K) : Prop where
  /-- `ψ_n x₀ = χ_n x₀`. -/
  psi_zero : ∀ n, Ψ n (x 0) = χ n • x 0
  /-- `f_j x₀ = 0`. -/
  f_zero : ∀ j, F j (x 0) = 0
  /-- `x_Λ ≠ 0` for `|Λ| < N`. -/
  ne_zero : ∀ Λ ∈ B.mem, Multiset.card Λ < N → x Λ ≠ 0
  /-- `e_j x_Λ = ∑_{s ∈ A(Λ)} sʲ a(Λ, s) x_{Λ+s}` for `|Λ| < N`. -/
  e : ∀ Λ ∈ B.mem, Multiset.card Λ < N → ∀ j, E j (x Λ) = ∑ s ∈ B.add Λ, (s ^ j * a Λ s) • x (s ::ₘ Λ)
  /-- `a(Λ, s) ≠ 0` for `|Λ| < N`. -/
  a_ne_zero : ∀ Λ ∈ B.mem, Multiset.card Λ < N → ∀ s ∈ B.add Λ, a Λ s ≠ 0

variable [CharZero K]

/-- The states with at most `N` boxes are joint eigenvectors of the `ψ_n` with the eigenvalues `boxPsi ε₁ ε₂ χ Λ`. -/
theorem StatesBelow.psi (hx : B.StatesBelow N E F Ψ x a) (hY : Relations (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) E F Ψ)
    (hσ : sigma₃ ε₁ ε₂ ≠ 0) :
    ∀ Λ ∈ B.mem, Multiset.card Λ ≤ N → ∀ n, Ψ n (x Λ) = boxPsi ε₁ ε₂ χ Λ n • x Λ := by
  refine B.induction_on_boxes (fun _ n => by rw [hx.psi_zero, boxPsi_zero hσ]) fun Λ hΛ h0 ih hN n => ?_
  obtain ⟨s, hs⟩ := B.exists_rem Λ hΛ h0
  have hc : Multiset.card (Λ.erase s) < N := by have := card_erase hΛ hs; omega
  have he := hx.e _ (erase_mem hΛ hs) hc
  have h1 := hY.psi_polyOp_E hσ (ih s hs hc.le) (polyOp_sub_mul_basis
    (y := fun s' => a (Λ.erase s) s' • x (s' ::ₘ Λ.erase s)) (by simpa only [mul_smul] using he) s) n
  rw [polyOp_basis he (mem_add_erase hΛ hs), ← boxPsi_cons hσ, cons_erase hΛ hs, map_smul, smul_comm] at h1
  exact smul_right_injective M (hx.a_ne_zero _ (erase_mem hΛ hs) hc s (mem_add_erase hΛ hs)) h1

/-- For a configuration `Λ` with at most `N` boxes the states `x_{Λ-s}`, `s ∈ R(Λ)`, are linearly independent. -/
theorem StatesBelow.linearIndepOn (hx : B.StatesBelow N E F Ψ x a) (hY : Relations (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) E F Ψ)
    (hσ : sigma₃ ε₁ ε₂ ≠ 0) (hΛ : Λ ∈ B.mem) (hN : Multiset.card Λ ≤ N) :
    LinearIndepOn K (fun s => x (Λ.erase s)) (B.rem Λ : Set K) := by
  have hc : ∀ s ∈ B.rem Λ, Multiset.card (Λ.erase s) < N := fun s hs => by have := card_erase hΛ hs; omega
  refine linearIndepOn_of_eigenvalues (fun s hs => hx.ne_zero _ (erase_mem hΛ hs) (hc s hs))
    (fun s hs => hx.psi hY hσ _ (erase_mem hΛ hs) (hc s hs).le) fun s hs s' hs' h => ?_
  refine (Multiset.cons_inj_left (Λ.erase s)).mp ?_
  rw [cons_erase hΛ hs, boxPsi_injective hσ χ h, cons_erase hΛ hs']

/-- **The `f_j` remove a box.** For the states with at most `N` boxes `f_j x_Λ = ∑_{s ∈ R(Λ)} sʲ β(s) x_{Λ-s}`, where
`a(Λ - s, s) β(s) = r_Λ(s)`. -/
theorem StatesBelow.exists_F (hx : B.StatesBelow N E F Ψ x a) (hY : Relations (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) E F Ψ)
    (hσ : sigma₃ ε₁ ε₂ ≠ 0) :
    ∀ Λ ∈ B.mem, Multiset.card Λ ≤ N → ∃ β : K → K,
      (∀ j, F j (x Λ) = ∑ s ∈ B.rem Λ, (s ^ j * β s) • x (Λ.erase s)) ∧
        ∀ s ∈ B.rem Λ, a (Λ.erase s) s * β s = B.res Λ s := by
  refine B.induction_on_boxes (fun _ => ⟨0, fun j => ?_, fun s hs => ?_⟩) fun Λ hΛ h0 ih hN => ?_
  · simp only [hx.f_zero, Pi.zero_apply, mul_zero, zero_smul, Finset.sum_const_zero]
  · obtain ⟨Λ', -, h⟩ := (B.mem_rem 0 B.zero_mem s).mp hs
    exact absurd h Multiset.zero_ne_cons
  have hc : ∀ s ∈ B.rem Λ, Multiset.card (Λ.erase s) < N := fun s hs => by have := card_erase hΛ hs; omega
  -- the operators `f_i` on the vectors `a(Λ - s, s) x_Λ = E(ℓ_s) x_{Λ-s}`
  have h1 : ∀ s ∈ B.rem Λ, ∃ g : K → K, g s = B.res Λ s ∧
      ∀ i, F i (a (Λ.erase s) s • x Λ) = ∑ s' ∈ B.rem Λ, (s' ^ i * g s') • x (Λ.erase s') := fun s hs => by
    have hΛ' := erase_mem hΛ hs
    have hs' := mem_add_erase hΛ hs
    obtain ⟨β, hF, hβ⟩ := ih s hs (hc s hs).le
    obtain ⟨γ, hγ, h⟩ := exists_F_polyOp hY hΛ' (hx.psi hY hσ _ hΛ' (hc s hs).le) hF hβ fun u hu =>
      hx.e _ (erase_mem hΛ' hu) (by have := card_erase hΛ' hu; have := hc s hs; omega)
    have h2 := polyOp_basis (hx.e _ hΛ' (hc s hs)) hs'
    rw [cons_erase hΛ hs] at h2
    refine ⟨γ s, by rw [hγ s hs', cons_erase hΛ hs], fun i => ?_⟩
    rw [← h2, h, sum_eval_basis_smul hs', cons_erase hΛ hs]
  obtain ⟨s₀, hs₀⟩ := B.exists_rem Λ hΛ h0
  obtain ⟨g₀, -, hg₀⟩ := h1 s₀ hs₀
  have ha := hx.a_ne_zero _ (erase_mem hΛ hs₀) (hc s₀ hs₀) s₀ (mem_add_erase hΛ hs₀)
  have hF : ∀ j, F j (x Λ) = ∑ s ∈ B.rem Λ, (s ^ j * ((a (Λ.erase s₀) s₀)⁻¹ * g₀ s)) • x (Λ.erase s) := fun j => by
    rw [← inv_smul_smul₀ ha (F j (x Λ)), ← map_smul, hg₀, Finset.smul_sum]
    exact Finset.sum_congr rfl fun s _ => by module
  refine ⟨_, hF, fun s hs => ?_⟩
  -- compare the coefficients of `x_{Λ-s}` in the two formulas for `f₀ x_Λ`
  obtain ⟨g, hg, hg'⟩ := h1 s hs
  rw [← hg, ← sub_eq_zero]
  refine linearIndepOn_finset_iff.mp (hx.linearIndepOn hY hσ hΛ hN)
    (fun s' => a (Λ.erase s) s * ((a (Λ.erase s₀) s₀)⁻¹ * g₀ s') - g s') ?_ s hs
  have h2 := hg' 0
  rw [map_smul, hF, Finset.smul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h2
  exact Eq.trans (Finset.sum_congr rfl fun s' _ => by module) h2

/-- The formula for `f_i E(p) x_Λ` holds for the states with at most `N` boxes. -/
theorem StatesBelow.exists_F_polyOp (hx : B.StatesBelow N E F Ψ x a)
    (hY : Relations (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) E F Ψ) (hσ : sigma₃ ε₁ ε₂ ≠ 0)
    (hΛ : Λ ∈ B.mem) (hN : Multiset.card Λ ≤ N) :
    ∃ γ : K → K → K, (∀ s ∈ B.add Λ, γ s s = B.res (s ::ₘ Λ) s) ∧ ∀ i p, F i (polyOp E p (x Λ)) =
      ∑ s ∈ B.add Λ, p.eval s • ∑ s' ∈ B.rem (s ::ₘ Λ), (s' ^ i * γ s s') • x ((s ::ₘ Λ).erase s') := by
  obtain ⟨β, hF, hβ⟩ := hx.exists_F hY hσ Λ hΛ hN
  exact BoxModel.exists_F_polyOp hY hΛ (hx.psi hY hσ Λ hΛ hN) hF hβ fun s hs =>
    hx.e _ (erase_mem hΛ hs) (by have := card_erase hΛ hs; omega)

/-! ### The construction of the states -/

/-- The vectors `x_Λ` satisfy a recursion: for every configuration `Λ ≠ 0` there is a box `s ∈ R(Λ)` with
`x_Λ = E(ℓ_s) x_{Λ-s}`, where `ℓ_s` is the Lagrange polynomial for the set `A(Λ - s)`. -/
def IsRecursive (B : BoxModel ε₁ ε₂ χ) (E : ℕ → Module.End K M) (x : Multiset K → M) : Prop :=
  ∀ Λ ∈ B.mem, Λ ≠ 0 → ∃ s ∈ B.rem Λ, x Λ = polyOp E (Lagrange.basis (B.add (Λ.erase s)) id s) (x (Λ.erase s))

omit [CharZero K] in
/-- For every vector `v` there are vectors `x_Λ` with `x₀ = v` that satisfy such a recursion. -/
theorem exists_isRecursive (B : BoxModel ε₁ ε₂ χ) (E : ℕ → Module.End K M) (v : M) :
    ∃ x : Multiset K → M, x 0 = v ∧ B.IsRecursive E x := by
  choose! c hc using B.exists_rem
  let y : ℕ → Multiset K → M := fun n => Nat.rec (fun _ => v) (fun _ y Λ =>
    polyOp E (Lagrange.basis (B.add (Λ.erase (c Λ))) id (c Λ)) (y (Λ.erase (c Λ)))) n
  refine ⟨fun Λ => y (Multiset.card Λ) Λ, rfl, fun Λ hΛ h0 => ⟨c Λ, hc Λ hΛ h0, ?_⟩⟩
  change y (Multiset.card Λ) Λ = _
  rw [← card_erase hΛ (hc Λ hΛ h0)]

omit [CharZero K] in
/-- The vector `x_Λ` belongs to the level `n`, where `n` is the number of boxes of `Λ`. -/
theorem IsRecursive.mem_raised (hr : B.IsRecursive E x) : ∀ Λ ∈ B.mem, x Λ ∈ raised E (x 0) (Multiset.card Λ) := by
  refine B.induction_on_boxes (Submodule.mem_span_singleton_self _) fun Λ hΛ h0 ih => ?_
  obtain ⟨s, hs, h⟩ := hr Λ hΛ h0
  rw [h, ← card_erase hΛ hs]
  exact polyOp_mem_raised _ (ih s hs)

/-- If there are no singular vectors, then `e_j x_Λ = ∑_{s ∈ A(Λ)} sʲ E(ℓ_s) x_Λ` for the states with at most `N` boxes.
For a polynomial `p` that vanishes on `A(Λ)` the vector `E(p) x_Λ` is annihilated by all `f_i`, so it is zero. -/
theorem StatesBelow.e_eq_sum_basis (hx : B.StatesBelow N E F Ψ x a) (hr : B.IsRecursive E x)
    (hY : Relations (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) E F Ψ) (hσ : sigma₃ ε₁ ε₂ ≠ 0)
    (hs : ∀ n, ∀ w ∈ raised E (x 0) (n + 1), (∀ j, F j w = 0) → w = 0) (hΛ : Λ ∈ B.mem) (hN : Multiset.card Λ ≤ N)
    (j : ℕ) : E j (x Λ) = ∑ s ∈ B.add Λ, s ^ j • polyOp E (Lagrange.basis (B.add Λ) id s) (x Λ) := by
  obtain ⟨γ, -, h⟩ := hx.exists_F_polyOp hY hσ hΛ hN
  refine apply_eq_sum_basis (fun p hp => hs _ _ (polyOp_mem_raised p (hr.mem_raised Λ hΛ)) fun i => ?_) j
  rw [h]
  exact Finset.sum_eq_zero fun s hs => by rw [hp s hs, zero_smul]

/-- If the residues at the boxes that can be added are not zero, then the states with at most `N` boxes are not zero.
Let `x_Λ = E(ℓ_s) x_{Λ-s}`. Then the coefficient of `x_{Λ-s}` in `f₀ x_Λ` is `r_Λ(s) = -r_{Λ-s}(s)`. -/
theorem StatesBelow.ne_zero_of_le (hx : B.StatesBelow N E F Ψ x a) (hr : B.IsRecursive E x)
    (hY : Relations (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) E F Ψ) (hσ : sigma₃ ε₁ ε₂ ≠ 0)
    (hres : ∀ Λ ∈ B.mem, ∀ s ∈ B.add Λ, B.res Λ s ≠ 0)
    (h0 : x 0 ≠ 0) (hΛ : Λ ∈ B.mem) (hN : Multiset.card Λ ≤ N) : x Λ ≠ 0 := by
  rcases eq_or_ne Λ 0 with rfl | hΛ0
  · exact h0
  obtain ⟨s, hs, hxs⟩ := hr Λ hΛ hΛ0
  have hΛ' := erase_mem hΛ hs
  have hs' := mem_add_erase hΛ hs
  obtain ⟨γ, hγ, h⟩ := hx.exists_F_polyOp hY hσ hΛ' (by have := card_erase hΛ hs; omega)
  intro h1
  have h2 := h 0 (Lagrange.basis (B.add (Λ.erase s)) id s)
  rw [← hxs, h1, map_zero, sum_eval_basis_smul hs', cons_erase hΛ hs] at h2
  have h3 := linearIndepOn_finset_iff.mp (hx.linearIndepOn hY hσ hΛ hN) _ h2.symm s hs
  rw [pow_zero, one_mul, hγ s hs', B.res_cons _ hΛ' s hs'] at h3
  exact hres _ hΛ' s hs' (neg_eq_zero.mp h3)

omit [CharZero K] in
/-- Let the `e_j` act on `x_Λ` with amplitudes `a(Λ, u) ≠ 0`, and let `e_j x_{Λ+u} = ∑_{u'} u'ʲ y(Λ + u, u')` for the
boxes `u ∈ A(Λ)`. If `s` and `s'` are different elements of `A(Λ)`, then `y(Λ + s', s)` is a multiple of `y(Λ + s, s')`,
with a factor different from zero. -/
theorem exists_smul_eq (hY : Relations (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) E F Ψ) {y : Multiset K → K → M} (hΛ : Λ ∈ B.mem)
    (he : ∀ j, E j (x Λ) = ∑ u ∈ B.add Λ, (u ^ j * a Λ u) • x (u ::ₘ Λ)) (ha : ∀ u ∈ B.add Λ, a Λ u ≠ 0)
    (hy : ∀ u ∈ B.add Λ, ∀ j, E j (x (u ::ₘ Λ)) = ∑ u' ∈ B.add (u ::ₘ Λ), u' ^ j • y (u ::ₘ Λ) u')
    (hs : s ∈ B.add Λ) (hs' : s' ∈ B.add Λ) (hne : s ≠ s') :
    ∃ c : K, c ≠ 0 ∧ y (s' ::ₘ Λ) s = c • y (s ::ₘ Λ) s' := by
  have hmem := B.diamond Λ hΛ s s' hne (cons_mem hΛ hs) (cons_mem hΛ hs')
  have hA : s ∈ B.add (s' ::ₘ Λ) := (B.mem_add _ (cons_mem hΛ hs') s).mpr hmem
  have hA' : s' ∈ B.add (s ::ₘ Λ) := (B.mem_add _ (cons_mem hΛ hs) s').mpr (Multiset.cons_swap s s' Λ ▸ hmem)
  have hR := mem_rem_cons (cons_mem hΛ hs') hA
  have hR' := mem_rem_cons (cons_mem hΛ hs) hA'
  rw [Multiset.cons_swap] at hR'
  have h := exchange hY.ee (w := x Λ) (A' := fun u => B.add (u ::ₘ Λ)) (z := fun u => a Λ u • x (u ::ₘ Λ))
    (y := fun u u' => a Λ u • y (u ::ₘ Λ) u') (by simpa only [mul_smul] using he) (fun u hu j => by
      rw [map_smul, hy u hu, Finset.smul_sum]
      exact Finset.sum_congr rfl fun u' _ => smul_comm _ _ _) hs hs' hA' hA
  -- the factors in this relation are not zero, because both boxes can be removed from `Λ + s + s'`
  have hP : ∀ {u u'}, u ∈ B.rem (s ::ₘ s' ::ₘ Λ) → u' ∈ B.rem (s ::ₘ s' ::ₘ Λ) → u ≠ u' →
      (u - u' - ε₁) * (u - u' - ε₂) * (u - u' - eps₃ ε₁ ε₂) ≠ 0 := fun hu hu' hne => by
    obtain ⟨h1, h2, h3⟩ := B.rem_sep _ hmem _ hu _ hu' hne
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h2)) (sub_ne_zero.mpr h3)
  have h1 := mul_ne_zero (hP hR' hR hne.symm) (ha s hs)
  have h2 := mul_ne_zero (hP hR hR' hne) (ha s' hs')
  refine ⟨-(_⁻¹ * _), neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero h2) h1), smul_right_injective M h2 ?_⟩
  beta_reduce at h ⊢
  rw [smul_smul, mul_neg, mul_inv_cancel_left₀ h2]
  linear_combination (norm := module) h

/-- For the states with at most `N` boxes and `s ∈ A(Λ)` the vector `E(ℓ_s) x_Λ` is a multiple of `x_{Λ+s}`, with a
factor different from zero. The recursion says that `x_{Λ+s} = E(ℓ_u) x_{Λ+s-u}` for one of the boxes `u ∈ R(Λ + s)`. If
`u ≠ s`, use `BoxModel.exists_smul_eq` for the configuration `Λ - u`. -/
theorem StatesBelow.exists_smul_eq (hx : B.StatesBelow N E F Ψ x a) (hr : B.IsRecursive E x)
    (hY : Relations (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) E F Ψ) (hσ : sigma₃ ε₁ ε₂ ≠ 0)
    (hw : ∀ n, ∀ w ∈ raised E (x 0) (n + 1), (∀ j, F j w = 0) → w = 0) (hΛ : Λ ∈ B.mem) (hN : Multiset.card Λ ≤ N)
    (hs : s ∈ B.add Λ) : ∃ c : K, c ≠ 0 ∧ polyOp E (Lagrange.basis (B.add Λ) id s) (x Λ) = c • x (s ::ₘ Λ) := by
  obtain ⟨u, hu, hxu⟩ := hr _ (cons_mem hΛ hs) Multiset.cons_ne_zero
  rcases eq_or_ne s u with rfl | hne
  · exact ⟨1, one_ne_zero, by rw [hxu, Multiset.erase_cons_head, one_smul]⟩
  obtain ⟨Λ₀, hΛ₀, e⟩ := B.codiamond _ (cons_mem hΛ hs) s (mem_rem_cons hΛ hs) u hu hne
  obtain rfl := (Multiset.cons_inj_right s).mp e
  have h1 := erase_mem (cons_mem hΛ hs) hu
  rw [Multiset.cons_swap, Multiset.erase_cons_head] at h1 hxu
  rw [Multiset.card_cons] at hN
  rw [Multiset.cons_swap, hxu]
  exact BoxModel.exists_smul_eq hY (y := fun Λ s => polyOp E (Lagrange.basis (B.add Λ) id s) (x Λ)) hΛ₀
    (hx.e Λ₀ hΛ₀ hN) (hx.a_ne_zero Λ₀ hΛ₀ hN)
    (fun u hu => hx.e_eq_sum_basis hr hY hσ hw (cons_mem hΛ₀ hu) (by rwa [Multiset.card_cons]))
    ((B.mem_add _ hΛ₀ s).mpr h1) ((B.mem_add _ hΛ₀ u).mpr hΛ) hne

/-- **The induction step** for `BoxModel.exists_isStates`: from the states with less than `N` boxes to the states with
`N` boxes. -/
theorem StatesBelow.succ (hx : B.StatesBelow N E F Ψ x a) (hr : B.IsRecursive E x)
    (hY : Relations (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) E F Ψ) (hσ : sigma₃ ε₁ ε₂ ≠ 0)
    (hres : ∀ Λ ∈ B.mem, ∀ s ∈ B.add Λ, B.res Λ s ≠ 0)
    (h0 : x 0 ≠ 0) (hw : ∀ n, ∀ w ∈ raised E (x 0) (n + 1), (∀ j, F j w = 0) → w = 0) :
    ∃ a', B.StatesBelow (N + 1) E F Ψ x a' := by
  choose! c hc hc' using fun Λ hΛ (hN : Multiset.card Λ < N + 1) s hs =>
    hx.exists_smul_eq hr hY hσ hw (Λ := Λ) (s := s) hΛ (Nat.lt_succ_iff.mp hN) hs
  refine ⟨c, hx.psi_zero, hx.f_zero, fun Λ hΛ hN =>
    hx.ne_zero_of_le hr hY hσ hres h0 hΛ (Nat.lt_succ_iff.mp hN), fun Λ hΛ hN j => ?_, hc⟩
  rw [hx.e_eq_sum_basis hr hY hσ hw hΛ (Nat.lt_succ_iff.mp hN)]
  exact Finset.sum_congr rfl fun s hs => by rw [hc' Λ hΛ hN s hs, smul_smul]

end States

end BoxModel

/-! ### Systems of states -/

section Main

variable {B : BoxModel ε₁ ε₂ χ} {E F Ψ : ℕ → Module.End K M} {x : Multiset K → M} {a b : Multiset K → K → K}

/-- The vectors `e_{j₁} ⋯ e_{jₙ} x₀` span the same space as the states with `n` boxes. -/
theorem BoxModel.raised_eq_span (hx : ∀ Λ ∈ B.mem, ∀ j, E j (x Λ) = ∑ s ∈ B.add Λ, (s ^ j * a Λ s) • x (s ::ₘ Λ))
    (ha : ∀ Λ ∈ B.mem, ∀ s ∈ B.add Λ, a Λ s ≠ 0) (n : ℕ) :
    raised E (x 0) n = Submodule.span K (x '' {Λ | Λ ∈ B.mem ∧ Multiset.card Λ = n}) := by
  classical
  induction n with
  | zero =>
    have : {Λ | Λ ∈ B.mem ∧ Multiset.card Λ = 0} = {0} := by
      ext Λ
      exact ⟨fun h => Multiset.card_eq_zero.mp h.2, fun h => h ▸ ⟨B.zero_mem, Multiset.card_zero⟩⟩
    rw [this, Set.image_singleton, raised]
  | succ n ih =>
    refine le_antisymm (raised_succ_le fun j => ?_) (Submodule.span_le.mpr ?_)
    · change raised E (x 0) n ≤ (Submodule.span K _).comap (E j)
      rw [ih, Submodule.span_le]
      rintro _ ⟨Λ, ⟨hΛ, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, hx Λ hΛ]
      exact Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨_, ⟨cons_mem hΛ hs, Multiset.card_cons _ _⟩, rfl⟩)
    · rintro _ ⟨Λ, ⟨hΛ, hn⟩, rfl⟩
      obtain ⟨s, hs⟩ := B.exists_rem Λ hΛ fun h => by rw [h, Multiset.card_zero] at hn; omega
      have hΛ' := erase_mem hΛ hs
      have h1 := polyOp_basis (hx _ hΛ') (mem_add_erase hΛ hs)
      rw [cons_erase hΛ hs] at h1
      refine (Submodule.smul_mem_iff _ (ha _ hΛ' s (mem_add_erase hΛ hs))).mp (h1 ▸ polyOp_mem_raised _ ?_)
      rw [ih]
      exact Submodule.subset_span ⟨_, ⟨hΛ', Nat.succ_injective ((card_erase hΛ hs).trans hn)⟩, rfl⟩

variable [CharZero K]

/-- For `σ₃ ≠ 0` in characteristic zero the states are linearly independent: the `ψ_n` have different eigenvalues. -/
theorem BoxModel.IsStates.linearIndependent (hσ : sigma₃ ε₁ ε₂ ≠ 0) (hx : B.IsStates E F Ψ x a b) :
    LinearIndependent K fun Λ : B.mem => x Λ :=
  linearIndepOn_of_eigenvalues hx.ne_zero hx.psi (boxPsi_injective hσ χ).injOn

/-- **The `e_j` determine everything else**, for `σ₃ ≠ 0` in characteristic zero. If the `e_j` act on nonzero vectors
`x_Λ` by adding a box, with amplitudes different from zero, and `x₀` is a highest weight vector with the eigenvalues
`χ`, then the `x_Λ` form a system of states. There is no condition on the residues. -/
theorem BoxModel.exists_isStates_of_e (B : BoxModel ε₁ ε₂ χ)
    (hY : Relations (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) E F Ψ) (hσ : sigma₃ ε₁ ε₂ ≠ 0)
    (hv : ∀ n, Ψ n (x 0) = χ n • x 0) (hf : ∀ j, F j (x 0) = 0) (hx0 : ∀ Λ ∈ B.mem, x Λ ≠ 0)
    (hx : ∀ Λ ∈ B.mem, ∀ j, E j (x Λ) = ∑ s ∈ B.add Λ, (s ^ j * a Λ s) • x (s ::ₘ Λ))
    (ha : ∀ Λ ∈ B.mem, ∀ s ∈ B.add Λ, a Λ s ≠ 0) : ∃ b, B.IsStates E F Ψ x a b := by
  classical
  have h : ∀ N, B.StatesBelow N E F Ψ x a := fun N =>
    ⟨hv, hf, fun Λ hΛ _ => hx0 Λ hΛ, fun Λ hΛ _ => hx Λ hΛ, fun Λ hΛ _ => ha Λ hΛ⟩
  choose! b hb hb' using fun Λ hΛ => (h _).exists_F hY hσ Λ hΛ le_rfl
  refine ⟨b, hx0, fun Λ hΛ => (h _).psi hY hσ Λ hΛ le_rfl, hx, hb, ha, fun Λ hΛ s hs => ?_⟩
  have h1 := hb' _ (cons_mem hΛ hs) s (mem_rem_cons hΛ hs)
  rwa [Multiset.erase_cons_head, B.res_cons Λ hΛ s hs] at h1

/-- **Modules without singular vectors**, for `σ₃ ≠ 0` in characteristic zero. Let `v ≠ 0` be annihilated by the `f_j`,
with the eigenvalues `χ` of the `ψ_n`, and let no nonzero vector in the span of the `e_{j₁} ⋯ e_{jₙ} v`, `n ≥ 1`, be
annihilated by all `f_j`. If the residues at addable boxes are not zero, there is a system of states with `x₀ = v`. -/
theorem BoxModel.exists_isStates (B : BoxModel ε₁ ε₂ χ)
    (hY : Relations (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) E F Ψ) (hσ : sigma₃ ε₁ ε₂ ≠ 0)
    (hres : ∀ Λ ∈ B.mem, ∀ s ∈ B.add Λ, B.res Λ s ≠ 0) {v : M} (hv0 : v ≠ 0) (hv : ∀ n, Ψ n v = χ n • v)
    (hf : ∀ j, F j v = 0) (hs : ∀ n, ∀ w ∈ raised E v (n + 1), (∀ j, F j w = 0) → w = 0) :
    ∃ (x : Multiset K → M) (a b : Multiset K → K → K), x 0 = v ∧ B.IsStates E F Ψ x a b := by
  obtain ⟨x, rfl, hr⟩ := B.exists_isRecursive E v
  have key : ∀ N, ∃ a, B.StatesBelow N E F Ψ x a := fun N => by
    induction N with
    | zero => exact ⟨0, hv, hf, fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _),
        fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ N ih => exact ih.elim fun a ha => ha.succ hr hY hσ hres hv0 hs
  choose a ha using key
  obtain ⟨b, hb⟩ := B.exists_isStates_of_e (a := fun Λ => a (Multiset.card Λ + 1) Λ) hY hσ hv hf
    (fun Λ hΛ => (ha _).ne_zero Λ hΛ (Nat.lt_succ_self _)) (fun Λ hΛ => (ha _).e Λ hΛ (Nat.lt_succ_self _))
    fun Λ hΛ => (ha _).a_ne_zero Λ hΛ (Nat.lt_succ_self _)
  exact ⟨x, _, b, rfl, hb⟩

end Main

end W1Infinity.Yangian
