module

public import VertexAlgebraTools.GeneralLinear.IrrationalLevel

import VertexAlgebraTools.Representations.Casimir
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Casimir operator of the zero modes of currents

Let `A` be a vertex superalgebra with currents `X_x` of `𝔤𝔩(M|L)`. Their zero modes `E_ij` define an action of the Lie
superalgebra `𝔤𝔩(M|L)` on `A`. This file contains the Casimir operator of this action.

* `casimirOp X`: **the Casimir operator** `C = ∑_{i,j} (-1)^{|j|} E_ij E_ji`. It commutes with the zero modes
  (`casimirOp_z`).
* `sugawara_sub_casimirOp_mem_of_prod`: let `L` be the Sugawara operator for the inverse of the form `2Ψ str(xy)`.
  **Then `Lx - (2Ψ)⁻¹Cx` is a combination of vectors `X_a₍₋ₖ₋₁₎X_c₍ₖ₊₁₎x` with `k ≥ 0`.** So it belongs to every stable
  subspace that contains the vectors `X_c₍ₖ₊₁₎x` (`sugawara_sub_casimirOp_mem`).
* `exists_casimir_factors`: suppose that `A` is spanned by joint eigenvectors of the zero modes of the diagonal currents
  with integral eigenvalues, and let `P` be a finite dimensional subspace that is stable under the zero modes. **Then a
  product of factors `C - c` with integers `c` annihilates `P`.** So all generalized eigenvalues of `C` on `P` are
  integers.

*Proof.* The zero modes satisfy the commutation relations of the matrix units (`GeneralLinear.z_z`), so the first
statement is a case of `casimir_comm_of_relations`. The second one follows from the formula for the modes of a normal
ordered product of two currents. For the third one we use induction on the dimension. If `P ≠ 0`, then it contains a
highest weight vector `y`, and `Cy = cy` with an integer `c` (`GeneralLinear.exists_casimir_eigen`). So the image
of `P` under `C - c` has a smaller dimension than `P`, and it is stable under the zero modes.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra LinearOPE
open GeneralLinear (gl glInverse matrixUnitZeroMode z_z exists_casimir_eigen wtSpace)

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {p : I → Parity}
  {A : Type*} [AddCommGroup A] [Module K A] [VertexSuperAlgebra K A] {κ : InvariantForm (gl K p)}
    (X : AffineCurrents κ A)

/-! ### The Casimir operator of the zero modes -/

/-- **The Casimir operator** `C = ∑_{i,j} (-1)^{|j|} E_ij E_ji` of the zero modes of the currents. -/
def casimirOp : Module.End K A := ∑ i, ∑ j, sgn K (p j) • (matrixUnitZeroMode X (i, j) * matrixUnitZeroMode X (j, i))

variable {X}

/-- The value of the Casimir operator on a vector. -/
theorem casimirOp_apply (v : A) : casimirOp X v = ∑ i, ∑ j,
    sgn K (p j) • matrixUnitZeroMode X (i, j) (matrixUnitZeroMode X (j, i) v) := by
  simp only [casimirOp, LinearMap.sum_apply, LinearMap.smul_apply, mul_apply_eq_comp]

/-- **The Casimir operator commutes with the zero modes.** -/
theorem casimirOp_z (x : I × I) (v : A) :
    casimirOp X (matrixUnitZeroMode X x v) = matrixUnitZeroMode X x (casimirOp X v) := by
  rw [casimirOp_apply, casimirOp_apply, casimir_comm_of_relations (z_z X)]

/-! ### The Sugawara operator and the Casimir operator -/

/-- **The Sugawara operator and the Casimir operator.** Let the subspace `N` contain all vectors `X_a₍₋ₖ₋₁₎X_c₍ₖ₊₁₎x`
with `k ≥ 0`. Then `Lx - (2Ψ)⁻¹Cx` belongs to `N`. Here `L` is the Sugawara operator, and `C` is the Casimir operator of
the zero modes. -/
theorem sugawara_sub_casimirOp_mem_of_prod {Ψ : K} (h2 : (2 * Ψ)⁻¹ * (2 * Ψ) = 1) {N : Submodule K A} {x : A}
    (hx : ∀ a c (k : ℕ), prod (𝕜 := K) (-(k : ℤ) - 1) (X.X a) (prod (𝕜 := K) ((k : ℤ) + 1) (X.X c) x) ∈ N) :
    X.L (glInverse K p h2) x - (2 * Ψ)⁻¹ • casimirOp X x ∈ N := by
  set Y := glInverse K p h2
  have hx' : ∀ a c (k : ℕ) (m n : ℤ), m = -k - 1 → n = k + 1 →
      prod (𝕜 := K) m (X.X a) (prod (𝕜 := K) n (X.X c) x) ∈ N := by
    rintro a c k _ _ rfl rfl; exact hx a c k
  -- a normal ordered product of two currents: all terms except the product of the zero modes belong to `N`
  have h : ∀ a c, prod (𝕜 := K) 1 (prod (𝕜 := K) (-1) (X.X a) (X.X c)) x - glSign K p a c •
      matrixUnitZeroMode X c (matrixUnitZeroMode X a x) ∈
      N := fun a c => by
    rw [borcherds_normal_order (𝕜 := K) _ 1 (X.par a) (X.par c)]
    obtain ⟨M₁, h₁⟩ := truncation_nat (𝕜 := K) (X.X c) x 1
    obtain ⟨M₂, h₂⟩ := truncation_nat (𝕜 := K) (X.X a) x 0
    rw [finiteSum_eq_sum_range (N := max M₁ M₂ + 1) fun j hj => by
      have h3 := h₂ j (by omega)
      rw [zero_add] at h3
      rw [h₁ j (by omega), h3, map_zero, map_zero, smul_zero, add_zero], Finset.sum_range_succ', add_sub_assoc]
    refine add_mem (sum_mem fun j _ => add_mem (hx' a c (j + 1) _ _ (by push_cast; ring) (by push_cast; ring))
      (Submodule.smul_mem _ _ (hx' c a j _ _ (by push_cast; ring) (by push_cast; ring)))) ?_
    have e : prod (𝕜 := K) (1 - 1 - ((0 : ℕ) : ℤ)) (X.X c) (prod (𝕜 := K) ((0 : ℕ) : ℤ) (X.X a) x) =
        matrixUnitZeroMode X c (matrixUnitZeroMode X a x) := by simp [matrixUnitZeroMode]
    rw [e]
    change _ + glSign K p a c • matrixUnitZeroMode X c (matrixUnitZeroMode X a x) - glSign K p a c •
      matrixUnitZeroMode X c (matrixUnitZeroMode X a x) ∈ _
    rw [add_sub_cancel_right]
    exact hx' a c 0 _ _ (by simp) (by simp)
  -- the sum of the remaining terms is the Casimir operator
  have h1 : X.L Y x = ∑ a, ∑ c, Y.Y a c • prod (𝕜 := K) 1 (prod (𝕜 := K) (-1) (X.X a) (X.X c)) x := by
    simp only [AffineCurrents.L, AffineCurrents.Ω, prod_sum_left, map_smul, LinearMap.smul_apply]
  have h3 : ∑ a, ∑ c, Y.Y a c • glSign K p a c • matrixUnitZeroMode X c (matrixUnitZeroMode X a x) = (2 * Ψ)⁻¹ •
    casimirOp X x := by
    rw [casimirOp_apply, ← GlRep.sum_strForm (p := p) (2 * Ψ)⁻¹ fun a b => matrixUnitZeroMode X a
      (matrixUnitZeroMode X b x), Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    rw [smul_smul, Y.symm c a, show (gl K p).ε c a = glSign K p c a from rfl]
    congr 1
    change glSign K p c a * ((2 * Ψ)⁻¹ * strForm p c a) * glSign K p c a = (2 * Ψ)⁻¹ * strForm p c a
    linear_combination (2 * Ψ)⁻¹ * strForm p c a * glSign_mul_self (R := K) p c a
  rw [h1, ← h3, ← Finset.sum_sub_distrib]
  refine sum_mem fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact sum_mem fun c _ => by rw [← smul_sub]; exact Submodule.smul_mem _ _ (h a c)

variable (X) in
/-- **The Sugawara operator and the Casimir operator modulo a stable subspace.** Let `N` be stable under all modes of
the currents, and let the positive modes map `x` into `N`. Then `L x - (2Ψ)⁻¹ C x` belongs to `N`, where `C` is the
Casimir operator of the zero modes. -/
theorem sugawara_sub_casimirOp_mem {Ψ : K} (h2 : (2 * Ψ)⁻¹ * (2 * Ψ) = 1) {N : Submodule K A}
    (hN : ∀ a (m : ℤ), ∀ u ∈ N, prod (𝕜 := K) m (X.X a) u ∈ N) {x : A}
    (hx : ∀ a (m : ℕ), prod (𝕜 := K) ((m : ℤ) + 1) (X.X a) x ∈ N) :
    X.L (glInverse K p h2) x - (2 * Ψ)⁻¹ • casimirOp X x ∈ N :=
  sugawara_sub_casimirOp_mem_of_prod h2 fun a c k => hN a _ _ (hx c k)

/-! ### The Casimir operator on finite dimensional subspaces -/

/-- **The eigenvalues of the Casimir operator are integers.** Let `A` be the sum of the joint eigenspaces of the zero
modes of the diagonal currents with integral eigenvalues, and let `P` be a finite dimensional subspace that is stable
under the zero modes. Then a product of factors `C - c` with integers `c` annihilates `P`. -/
theorem exists_casimir_factors (hwt : ⨆ l, wtSpace X l = ⊤) (P : Submodule K A) [FiniteDimensional K P]
    (hP : ∀ a, ∀ x ∈ P, matrixUnitZeroMode X a x ∈ P) :
    ∃ l : List ℤ, ∀ x ∈ P, (l.map fun c : ℤ => casimirOp X - (c : K) • 1).prod x = 0 := by
  -- induction on the dimension
  have key : ∀ d (P : Submodule K A), FiniteDimensional K P → Module.finrank K P ≤ d →
      (∀ a, ∀ x ∈ P, matrixUnitZeroMode X a x ∈ P) →
      ∃ l : List ℤ, ∀ x ∈ P, (l.map fun c : ℤ => casimirOp X - (c : K) • 1).prod x = 0 := by
    intro d
    induction d with
    | zero =>
      intro P _ hd _
      refine ⟨[], fun x hx => ?_⟩
      rw [Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hd), Submodule.mem_bot] at hx
      rw [hx, map_zero]
    | succ d ih =>
      intro P _ hd hP
      by_cases h0 : P = ⊥
      · exact ⟨[], fun x hx => by rw [h0, Submodule.mem_bot] at hx; rw [hx, map_zero]⟩
      -- a highest weight vector `y` with `C y = c y`
      obtain ⟨y, hy, hy0, -, c, hc⟩ := exists_casimir_eigen X hwt h0 hP
      rw [← casimirOp_apply] at hc
      set T : Module.End K A := casimirOp X - (c : K) • 1 with hT
      -- the image of `P` under `C - c` has a smaller dimension
      have h1 : Module.finrank K (P.map T) ≤ d := by
        have h2 := LinearMap.finrank_range_add_finrank_ker (T.domRestrict P)
        rw [LinearMap.range_domRestrict] at h2
        have h3 : 0 < Module.finrank K (LinearMap.ker (T.domRestrict P)) := by
          refine Submodule.one_le_finrank_iff.mpr ((Submodule.ne_bot_iff _).mpr ⟨⟨y, hy⟩, ?_, fun h => hy0 ?_⟩)
          · rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, hT, LinearMap.sub_apply, hc, LinearMap.smul_apply,
              one_apply_eq_self, sub_self]
          · exact congrArg Subtype.val h
        omega
      obtain ⟨l, hl⟩ := ih (P.map T) inferInstance h1 (by
        rintro a _ ⟨x, hx, rfl⟩
        refine ⟨matrixUnitZeroMode X a x, hP a x hx, ?_⟩
        simp only [hT, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, casimirOp_z, map_sub, map_smul])
      refine ⟨l ++ [c], fun x hx => ?_⟩
      rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, mul_apply_eq_comp]
      exact hl _ ⟨x, hx, rfl⟩
  exact key _ P inferInstance le_rfl hP

end VertexAlgebraTools
