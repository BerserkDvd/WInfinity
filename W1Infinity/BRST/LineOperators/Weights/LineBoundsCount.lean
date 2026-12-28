module

public import W1Infinity.BRST.LineOperators.Count.ChainCount
public import W1Infinity.BRST.LineOperators.LeadingTerms.HookLineBound
public import W1Infinity.BRST.LineOperators.Weights.HookWeights
public import W1Infinity.BRST.LineOperators.Weights.LineLegs
public import W1Infinity.BRST.LineOperators.Weights.LineLevels
public import W1Infinity.BRST.LineOperators.LeadingTerms.MatterBound
public import W1Infinity.BRST.LineOperators.Weights.MatterWeights

import W1Infinity.BRST.Representations.GlExistence
import W1Infinity.BRST.LineOperators.Weights.HookWeylStress
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.LinearCombination

/-!
# The line spaces are bounded by plane partitions

Let `Ψ` be irrational, let `ρ` be a representation of contravariant type `l` of `𝔤𝔩(M|L)`, if `N = M`, or of
`𝔤𝔩(M+n|L)`, if `N = M + n`, and let `σ` be a representation of `𝔤𝔩(M|L)` of contravariant type `m`, both with finite
bases. Let `Λ = (∅, l, mᵗ)`. The algebra `W_{1+∞}` acts on the line spaces with these labels by a homomorphism `φ` to
the coset algebra that maps the conformal vector to the conformal vector `T` of the coset. This file shows that the line
spaces are bounded by the plane partitions with the legs `Λ` that do not contain the box `(L, M, N)`, in the sense of
`IsBounded`.

* `isBounded_matterLine_of_contravariant`: **the bound for `N = M`.**
* `Hook.isBounded_hookLine_of_contravariant`: **the bound for `N = M + n`.**
* `modeL_zero_matterLineWeight`, `Hook.modeL_zero_hookLineWeight`: **the conformal weights.** The line space is the
  direct sum of the spaces of the elements of the line weights `w = 0, 1, 2, …` (`matterLineWeight`, `hookLineWeight`).
  On the elements of the line weight `w` the operator `L₀` is the number `h_Λ + w - w_Λ`. Here `h_Λ` is the conformal
  weight of the legs, and `w_Λ` is the weight of the chain of the slices of the legs, which is the regularized number of
  the boxes of the legs.

*Proof.* The leading parts embed the space of the elements of the line weight `w` in the space of the equivariant maps
of the weight `w` from `σ` to `ρ ⊗ F` (`MatterBound`, `HookLineBound`). Its dimension is at most the number of the
chains of horizontal strips from `l` to `m` of the weight `w` such that the cell `(M, L)` does not belong to a given
diagram of the chain (`ChainCount`). For the operator `L₀` one combines the formulas of `MatterWeights` and
`HookWeights` with the formula for the conformal weight of the legs (`two_mul_legsWeight`). For `N = M + n` one uses in
addition the action of the conformal vector of the Drinfeld–Sokolov reduction, which is known from `HookWeylStress`. The
number of the chains of the weight `w_Λ + d` is at most the number of the plane partitions with `d` boxes outside of the
legs (`isBounded_of_chains`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA VertexSuperAlgebra LinearOPE W1Inf
open W1Infinity.Algebra hiding invFact

variable {K : Type*} [Field K] [Algebra ℚ K] {I J J' : Type*} [Fintype I] [DecidableEq I] [Finite J']
  {l m : YoungDiagram}

/-! ### The case `N = M` -/

section Matter

variable {p : I → Parity} {Ψ ψ : K} {ρ : GlRep K p J} {σ : GlRep K p J'}
  (φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (cornerCoset p Ψ).carrier) (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ)
  (hψ : ψ = -(sdim K p) / (Ψ * (Ψ - 1))) (hφ : φ (stress 1 (-Ψ) ψ) = ⟨_, cosetT_mem p⟩)
  (hρ : ρ.IsContravariant l) (hσ : σ.IsContravariant m)

include hΨ hψ hφ hρ hσ

/-- **The operator `L₀` on the elements of the line weight `w` of the line space for `N = M`** is the number
`h_Λ + w - w_Λ`. Here `h_Λ` is the conformal weight of the legs `Λ = (∅, l, mᵗ)`, and `w_Λ` is the weight of their
chain. -/
theorem modeL_zero_matterLineWeight {w : ℤ} {Φ : matterLine Ψ ρ σ} (hΦ : Φ ∈ matterLineWeight Ψ ρ σ w) :
    letI := matterLineAct ρ σ φ
    modeL 1 (-Ψ) ψ (matterLine Ψ ρ σ) 0 Φ =
      (legsWeight 1 (-Ψ) ψ ![⊥, l, m.transpose] + w - (legsChain l m).weight) • Φ := by
  have : CharZero K := algebraRat.charZero K
  have h0 := ne_zero_of_irrational hΨ
  have h1 := ne_one_of_irrational hΨ
  have h2 := two_mul_legsWeight h0 h1 (L := oddCount p) (M := evenCount p) (n := 0) (sigma₃_mul_level h0 h1 hψ) l m
  refine Subtype.ext (funext fun j => smul_right_injective _ (two_ne_zero (α := K)) ?_)
  refine (two_modeL_zero_matterLine ρ σ φ hΨ hφ hρ hσ Φ j).trans ?_
  -- the energy of `Φ_j` for the weights one of `y_a` and zero of `x_a`
  have h3 : matterEnergy Ψ ρ (ghostWeight p) (Φ.1 j) = _ :=
    (mem_matterLineWeight_iff hρ.sum_wt hσ.sum_wt).mp hΦ j
  rw [h3, ← add_smul]
  change _ = (2 : K) • ((_ : K) • Φ.1 j)
  rw [smul_smul]
  congr 1
  rw [sdim_eq]
  push_cast at h2 ⊢
  linear_combination -h2

/-- **The line space for `N = M` is bounded by plane partitions**: it is the sum of the eigenspaces of `L₀` for the
conformal weight of the legs `Λ = (∅, l, mᵗ)` plus `d = 0, 1, 2, …`, and the dimensions are at most the numbers of the
plane partitions with the legs `Λ` that do not contain the box `(L, M, M)` and have `d` boxes outside of the legs. -/
theorem isBounded_matterLine_of_contravariant :
    letI := matterLineAct ρ σ φ
    IsBounded 1 (-Ψ) ψ ![⊥, l, m.transpose] (cosetBox p) (matterLine Ψ ρ σ) := by
  have : CharZero K := algebraRat.charZero K
  have := hρ.finite
  let := matterLineAct ρ σ φ
  obtain ⟨-, h1, h2⟩ := matterLine_upperBound ρ σ hΨ
  exact isBounded_of_chains (n := 0) (fun w : ℕ => matterLineWeight Ψ ρ σ w) h1
    (fun w Φ hΦ => (modeL_zero_matterLineWeight φ hΨ hψ hφ hρ hσ hΦ).trans (by rw [Int.cast_natCast]))
    fun w => ⟨(h2 w).1, w, w + 1, Nat.zero_le _,
      (h2 w).2.trans (finrank_lineInv_zero_le_card_finiteChain hρ hσ le_rfl (Nat.lt_succ_self w))⟩

end Matter

/-! ### The case `N = M + n` -/

namespace Hook

variable {n : ℕ} {p : I → Parity} {q : Fin n} {Ψ : K} {ρ : GlRep K (rowParity (n := n) p) J} {σ : GlRep K p J'}
  (φ : VertexAlgHom K (W1Inf K 1 (-Ψ) (hookLevel p n Ψ)) (hookCoset p q Ψ).carrier)
  (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) (hφ : (φ (stress 1 (-Ψ) (hookLevel p n Ψ))).1 = hookField p q Ψ 1)
  (hρ : ρ.IsContravariant l) (hσ : σ.IsContravariant m)

include hΨ hφ hρ hσ

/-- **The operator `L₀` on the elements of the line weight `w` of the line space for `N = M + n`** is the number
`h_Λ + w - w_Λ`. Here `h_Λ` is the conformal weight of the legs `Λ = (∅, l, mᵗ)`, and `w_Λ` is the weight of their
chain. -/
theorem modeL_zero_hookLineWeight {w : ℤ} {Φ : hookLine q Ψ ρ σ} (hΦ : Φ ∈ hookLineWeight q Ψ ρ σ w) :
    letI := hookLineAct ρ φ σ
    modeL 1 (-Ψ) (hookLevel p n Ψ) (hookLine q Ψ ρ σ) 0 Φ =
      (legsWeight 1 (-Ψ) (hookLevel p n Ψ) ![⊥, l, m.transpose] + w - (legsChain l m).weight) • Φ := by
  have : CharZero K := algebraRat.charZero K
  have := hρ.finite
  have h0 := ne_zero_of_irrational hΨ
  have h1 := ne_one_of_irrational hΨ
  have h2 := two_mul_legsWeight h0 h1 (L := oddCount p) (M := evenCount p) (n := n) (sigma₃_mul_hookLevel p n h0 h1) l m
  -- conformal weights for which all weights of the letters are natural numbers
  obtain ⟨C₀, hC₀⟩ := exists_letterCol_bound q ρ
  have hk : ∀ j, (((C₀ + 2 * letterCol q ρ j).toNat : ℕ) : ℤ) = C₀ + 2 * letterCol q ρ j := fun j =>
    Int.toNat_of_nonneg (hC₀ j)
  set w₀ := hookExtWeight q Ψ ρ _ hk
  refine Subtype.ext (funext fun j => smul_right_injective _ (two_ne_zero (α := K)) ?_)
  refine (two_modeL_zero_hookLine h0 h1 φ hφ (E := w₀.energy)
    (κ := (sdim K (rowParity (n := n) p) * l.card + 2 * contentSum l) * Ψ⁻¹ - C₀ - ((n : K) - 1) * (-l.card : ℤ))
    (fun v hv => ?_) hσ Φ j).trans ?_
  · -- the action of the conformal vector of the reduction
    refine (two_representative_one q ρ w₀ rfl (fun _ => rfl) hρ.casimir_apply hρ.sum_wt hk h0 hv).trans ?_
    rw [map_sum, Cohomology.prod_sum_left]
    rfl
  · rw [(mem_hookLineWeight_iff (w₀ := w₀) rfl (fun _ => rfl) hk hρ.sum_wt hσ.sum_wt).mp hΦ j, ← add_smul]
    change _ = (2 : K) • ((_ : K) • Φ.1 j)
    rw [smul_smul]
    congr 1
    rw [sdim_rows, sdim_eq]
    push_cast
    linear_combination -h2

/-- **The line space for `N = M + n` is bounded by plane partitions**: it is the sum of the eigenspaces of `L₀` for the
conformal weight of the legs `Λ = (∅, l, mᵗ)` plus `d = 0, 1, 2, …`, and the dimensions are at most the numbers of the
plane partitions with the legs `Λ` that do not contain the box `(L, M, M + n)` and have `d` boxes outside of the
legs. -/
theorem isBounded_hookLine_of_contravariant :
    letI := hookLineAct ρ φ σ
    IsBounded 1 (-Ψ) (hookLevel p n Ψ) ![⊥, l, m.transpose] (hookBox p n) (hookLine q Ψ ρ σ) := by
  have : CharZero K := algebraRat.charZero K
  have := hρ.finite
  let := hookLineAct ρ φ σ
  -- the weights of a representation of contravariant type are at most zero
  obtain ⟨-, h1, h2⟩ := hookLine_upperBound q ρ σ hΨ fun j i => by
    have h : 0 ≤ -ρ.wt j (.inl i) := (GlRep.isContravariant_iff.mp hρ).wt_nonneg j (.inl i)
    omega
  exact isBounded_of_chains (fun w : ℕ => hookLineWeight q Ψ ρ σ w) h1
    (fun w Φ hΦ => (modeL_zero_hookLineWeight φ hΨ hφ hρ hσ hΦ).trans (by rw [Int.cast_natCast]))
    fun w => ⟨(h2 w).1, w, n + (w + 1), Nat.le_add_right _ _,
      (h2 w).2.trans (finrank_lineInv_le_card_finiteChain hρ hσ (fun _ => rfl) le_rfl (by omega)
        (Nat.le_add_right _ _))⟩

end Hook

end W1Infinity.BRST
