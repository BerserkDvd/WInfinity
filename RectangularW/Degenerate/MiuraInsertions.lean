module

public import RectangularW.Degenerate.Lines
public import RectangularW.Sphere.MiuraOperators

import RectangularW.Degenerate.Multiplets
import VertexAlgebraTools.Modules.ModesOfProducts
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Miura operators with matrix coefficients are lines that cross the surface

Let `t₀, t₁, …` be a matrix Miura family of `W_{1+∞}` with matrix coefficients (`IsMatrixMiura`), with at least two
matrix indices, constant matrices `X^{ab}`, the mass `e` and the exponent `λ`. On every module the Miura operator is

`M(x) = ∑_r t_r(x) (-e∂)^{λ-r} = ∑_{i,r} (t_r)₍₋ᵢ₋₁₎ xⁱ (-e∂)^{λ-r}`,

a matrix of operators with the coefficients `(t_r^{fg})₍₋ᵢ₋₁₎` (`MatW1Inf.miuraOp`). Functions of `x`, derivatives and
constant matrices act on it from both sides.

* `MatW1Inf.isInsertion_miuraOp`: **the Miura operator is an insertion** with the data `crossing` of a line that crosses
  the surface, on every module, for all parameters. So

  `[J^{ab}_n, M] = xⁿ X^{ab} M - M X^{ab} xⁿ`,   `[P₍₀₎, M] = ε₂ (∂M - M∂)`,

  `[𝓔^{ab}, M] = -e (∂X^{ab} M - M X^{ab} ∂) + ε₁ ∑_{m ≥ 0} ∑_h (x^m (J^{hb}_{-1-m} X^{ah} - J^{ah}_{-1-m} X^{hb}) M`
  `    + M (X^{ah} J^{hb}_m - X^{hb} J^{ah}_m) x^{-1-m})`   for `a ≠ b`.
* `MatW1Inf.isInsertion_miuraField`: this holds for the Miura operators of both kinds of `W_{1+∞}` with matrix
  coefficients.
* `isInsertion_iff_zeroMode`: for any operator `O` that satisfies the condition for the modes `J^{ab}_n`, the condition
  for `𝓔^{ab}` is equivalent to one for the zero mode of the generator `u₁^{ab}`,

  `[(u₁^{ab})₍₀₎, O] = kinetic term + ε₁ ∑_h (:J^{hb} X^{ah} O: - :O X^{hb} J^{ah}:)`,

  where `:J O: = ∑_{m ≥ 0} (J_{-1-m} x^m O + x^{-1-m} O J_m)`. The first normally ordered product is absent if there is
  no action from the left, the second one if there is no action from the right.
* `coeffMat`: the coefficient of `xⁱ (-e∂)^{λ-r}` in a line that crosses the surface, as a matrix. The actions from the
  left and from the right in terms of these matrices are `crossing_left`, `crossing_right`, `crossing_translation` and
  `crossing_charge`.

*Proof.* For a vector `t` of the algebra the commutator formula gives `[(u₁^{ab})₍₀₎, t(x)] = (u₁^{ab}₍₀₎t)(x)` and
`[J^{ab}_n, t(x)] = ∑_j C(n, j) x^{n-j} (u₀^{ab}₍ⱼ₎t)(x)`, and the products on the right sides are those in the
definition of a Miura family. This gives the condition for `J^{ab}_n` and the one for the zero mode of `u₁^{ab}`. The
operator `𝓔^{ab}` contains in addition `-ε₁ ∑_{m ≥ 0} ∑_h J^{ah}_{-1-m} J^{hb}_m`. The commutator with this sum is given
by the condition for `J^{ab}_n`. It cancels the terms in which a mode `J_m`, `m ≥ 0`, stands together with an action
from the left, and those in which a mode `J_{-1-m}` stands together with an action from the right.

## Sources

For Miura operators of one kind the commutation with all elements of the deformed double current algebra is Theorem 16
of D. Gaiotto, M. Rapčák and Y. Zhou, arXiv:2309.16929v3. For matrices of size one see
`W1Infinity.Degenerate.MiuraInsertions`.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra Filter
open Finset (range)

/-! ### The conditions with the zero modes of the generators of weight two -/

section Conditions

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I]
  {ε₁ ε₃ c : R} {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [VertexModule R (MatW1Inf I R ε₁ ε₃ c) M] [VertexModule R (MatW1Inf I R ε₁ ε₃ c) N]

open MatW1Inf

/-- **The conditions for a line in terms of the zero modes** `(u₁^{ab})₍₀₎`, `a ≠ b`. If the condition for the modes
`J^{ab}_n` holds, then the one for `𝓔^{ab}` is equivalent to

`[(u₁^{ab})₍₀₎, O] = kinetic term + ε₁ ∑_h (:J^{hb} X^{ah} O: - :O X^{hb} J^{ah}:)`

with the normally ordered products `:J O: = ∑_{m ≥ 0} (J_{-1-m} x^m O + x^{-1-m} O J_m)`. -/
theorem isInsertion_iff_zeroMode {κ : Type*} {d : LineData R (I × I) (ChargeIndex I) (κ →₀ R)}
    (hd : d.potential = 0) {O : (κ →₀ R) →ₗ[R] M →ₗ[R] N} :
    IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c M) (modeOperators ε₁ ε₃ c N) d O ↔
      (∀ (a b : I) (n : ℤ) (x : κ) (v : M), modeJ ε₁ ε₃ c N a b n (O (Finsupp.single x 1) v) =
        O (Finsupp.single x 1) (modeJ ε₁ ε₃ c M a b n v) +
          (O (d.left (a, b) n (Finsupp.single x 1)) v - O (d.right (a, b) n (Finsupp.single x 1)) v)) ∧
      (∀ (x : κ) (v : M), VertexModule.act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) (O (Finsupp.single x 1) v) =
        O (Finsupp.single x 1) (VertexModule.act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) v) +
          O (d.kinetic .translation (Finsupp.single x 1)) v) ∧
      ∀ (a b : I) (h : a ≠ b) (x : κ) (v : M), ∀ᶠ k : ℕ in atTop,
        VertexModule.act (R := R) 0 (gen ε₁ ε₃ c 1 a b) (O (Finsupp.single x 1) v) =
          O (Finsupp.single x 1) (VertexModule.act (R := R) 0 (gen ε₁ ε₃ c 1 a b) v) +
            O (d.kinetic (.charge a b h) (Finsupp.single x 1)) v + ε₁ • ∑ m ∈ range k, ∑ h,
              ((modeJ ε₁ ε₃ c N h b (-1 - m) (O (d.left (a, h) m (Finsupp.single x 1)) v) +
                O (d.left (a, h) (-1 - m) (Finsupp.single x 1)) (modeJ ε₁ ε₃ c M h b m v)) -
              (modeJ ε₁ ε₃ c N a h (-1 - m) (O (d.right (h, b) m (Finsupp.single x 1)) v) +
                O (d.right (h, b) (-1 - m) (Finsupp.single x 1)) (modeJ ε₁ ε₃ c M a h m v))) := by
  rw [isInsertion_iff hd]
  refine and_congr_right fun hJ => and_congr_right fun _ => forall_congr' fun a => forall_congr' fun b =>
    forall_congr' fun hab => forall_congr' fun x => forall_congr' fun v => eventually_congr ?_
  filter_upwards [eventually_chargeOp (ε₁ := ε₁) (ε₃ := ε₃) (c := c) a b (O (Finsupp.single x 1) v),
    eventually_chargeOp (ε₁ := ε₁) (ε₃ := ε₃) (c := c) a b v] with k h1 h2
  rw [h1, h2, map_sub, map_smul, map_sum]
  simp only [map_sum]
  -- the commutator with the products `J_{-1-m} J_m`
  have key : ∀ (m : ℕ) (h : I), modeJ ε₁ ε₃ c N a h (-1 - m) (modeJ ε₁ ε₃ c N h b m (O (Finsupp.single x 1) v)) -
      O (Finsupp.single x 1) (modeJ ε₁ ε₃ c M a h (-1 - m) (modeJ ε₁ ε₃ c M h b m v)) +
        ((modeJ ε₁ ε₃ c N h b (-1 - m) (O (d.left (a, h) m (Finsupp.single x 1)) v) -
          O (d.right (h, b) (-1 - m) (Finsupp.single x 1)) (modeJ ε₁ ε₃ c M a h m v)) -
        (modeJ ε₁ ε₃ c N a h (-1 - m) (O (d.left (h, b) m (Finsupp.single x 1)) v) -
          O (d.right (a, h) (-1 - m) (Finsupp.single x 1)) (modeJ ε₁ ε₃ c M h b m v))) =
        (modeJ ε₁ ε₃ c N h b (-1 - m) (O (d.left (a, h) m (Finsupp.single x 1)) v) +
          O (d.left (a, h) (-1 - m) (Finsupp.single x 1)) (modeJ ε₁ ε₃ c M h b m v)) -
        (modeJ ε₁ ε₃ c N a h (-1 - m) (O (d.right (h, b) m (Finsupp.single x 1)) v) +
          O (d.right (h, b) (-1 - m) (Finsupp.single x 1)) (modeJ ε₁ ε₃ c M a h m v)) := fun m h => by
    rw [hJ h b m x v, map_add, map_sub, hJ a h (-1 - m) x]
    abel
  simp only [← key, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  constructor <;> intro h
  · linear_combination (norm := module) h
  · linear_combination (norm := module) h

end Conditions

/-! ### The coefficients of a line that crosses the surface -/

section Crossing

variable {R : Type*} [CommRing R] {F M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- **The coefficient of `xⁱ (-e∂)^{λ-r}` in an operator `O`**, applied to a vector `v` of `M`: a matrix with entries in
the module `N`. -/
def coeffMat (O : (F × F × ℤ × ℕ →₀ R) →ₗ[R] M →ₗ[R] N) (i : ℤ) (r : ℕ) (v : M) (f g : F) : N :=
  O (Finsupp.single (f, g, i, r) 1) v

/-- The coefficients are additive in the vector. -/
theorem coeffMat_add (O : (F × F × ℤ × ℕ →₀ R) →ₗ[R] M →ₗ[R] N) (i : ℤ) (r : ℕ) (v w : M) :
    coeffMat O i r (v + w) = coeffMat O i r v + coeffMat O i r w :=
  funext fun _ => funext fun _ => map_add _ v w

/-- The coefficients are homogeneous in the vector. -/
theorem coeffMat_smul (O : (F × F × ℤ × ℕ →₀ R) →ₗ[R] M →ₗ[R] N) (i : ℤ) (r : ℕ) (s : R) (v : M) :
    coeffMat O i r (s • v) = s • coeffMat O i r v := funext fun _ => funext fun _ => map_smul _ s v

/-- The coefficients applied to the zero vector. -/
theorem coeffMat_zero (O : (F × F × ℤ × ℕ →₀ R) →ₗ[R] M →ₗ[R] N) (i : ℤ) (r : ℕ) :
    coeffMat O i r (0 : M) = 0 := funext fun _ => funext fun _ => map_zero _

variable [Fintype F] [Algebra ℚ R] {I : Type*} {ε₂ e lam : R} {X : I → I → Matrix F F R}
  (O : (F × F × ℤ × ℕ →₀ R) →ₗ[R] M →ₗ[R] N)

omit [Fintype F] [Algebra ℚ R] in
/-- An operator on a multiple of a basis vector of the test functions. -/
private theorem apply_single (y : F × F × ℤ × ℕ) (s : R) (v : M) :
    O (Finsupp.single y s) v = s • coeffMat O y.2.2.1 y.2.2.2 v y.1 y.2.1 := by
  rw [coeffMat, ← LinearMap.smul_apply, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The coefficients of `xⁿ X^{ab} O`. -/
theorem crossing_left (a b : I) (n : ℤ) (f g : F) (i : ℤ) (r : ℕ) (v : M) :
    O ((crossing ε₂ e lam X).left (a, b) n (Finsupp.single (f, g, i, r) 1)) v =
      constMul (X a b) (coeffMat O (i - n) r v) f g := by
  simp only [crossing, Finsupp.linearCombination_single, one_smul, map_sum, LinearMap.sum_apply, apply_single, constMul]

/-- The coefficients of `O X^{ab} xⁿ`. -/
theorem crossing_right (a b : I) (n : ℤ) (f g : F) (i : ℤ) (r : ℕ) (v : M) :
    O ((crossing ε₂ e lam X).right (a, b) n (Finsupp.single (f, g, i, r) 1)) v =
      ∑ k ∈ range (r + 1), (poleNum e lam r k * genChoose (n : R) k) •
        mulConst (coeffMat O (i - n + k) (r - k) v) (X a b) f g := by
  simp only [crossing, Finsupp.linearCombination_single, one_smul, map_sum, LinearMap.sum_apply, apply_single, mulConst,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun h _ => by rw [mul_comm]

/-- The coefficients of `ε₂ (∂O - O∂)`. -/
theorem crossing_translation (f g : F) (i : ℤ) (r : ℕ) (v : M) :
    O ((crossing ε₂ e lam X).kinetic .translation (Finsupp.single (f, g, i, r) 1)) v =
      (ε₂ * ((i : R) + 1)) • coeffMat O (i + 1) r v f g := by
  simp only [crossing, Finsupp.linearCombination_single, one_smul, apply_single]

/-- The coefficients of `-e (∂X^{ab} O - O X^{ab} ∂)`. -/
theorem crossing_charge {a b : I} (hab : a ≠ b) (f g : F) (i : ℤ) (r : ℕ) (v : M) :
    O ((crossing ε₂ e lam X).kinetic (.charge a b hab) (Finsupp.single (f, g, i, r) 1)) v =
      constMul (X a b) (coeffMat O i (r + 1) v) f g - mulConst (coeffMat O i (r + 1) v) (X a b) f g -
        (e * ((i : R) + 1)) • constMul (X a b) (coeffMat O (i + 1) r v) f g := by
  simp only [crossing, Finsupp.linearCombination_single, one_smul, map_sum, map_add, map_sub, LinearMap.sum_apply,
    LinearMap.add_apply, LinearMap.sub_apply, apply_single, constMul, mulConst, Finset.smul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun h _ => by module

end Crossing

/-! ### Miura operators -/

namespace MatW1Inf

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I]
  {ε₁ ε₂ ε₃ c e lam : R}

/-- **The Miura operator** with the coefficients `t₀, t₁, …` on a module: the coefficient of `xⁱ (-e∂)^{λ-r}` in the
entry `(f, g)` is the mode `(t_r^{fg})₍₋ᵢ₋₁₎`. -/
def miuraOp (M : Type*) [AddCommGroup M] [Module R M] [VertexModule R (MatW1Inf I R ε₁ ε₃ c) M]
    (t : ℕ → I → I → MatW1Inf I R ε₁ ε₃ c) : (I × I × ℤ × ℕ →₀ R) →ₗ[R] M →ₗ[R] M :=
  fieldOp fun y => VertexModule.act (R := R) (-y.2.2.1 - 1) (t y.2.2.2 y.1 y.2.1)

section Actions

variable {M : Type*} [AddCommGroup M] [Module R M] [VertexModule R (MatW1Inf I R ε₁ ε₃ c) M]
  {t : ℕ → I → I → MatW1Inf I R ε₁ ε₃ c} {X : I → I → Matrix I I R}

/-- The coefficients of the Miura operator. -/
@[simp] theorem miuraOp_single (f g : I) (i : ℤ) (r : ℕ) : miuraOp M t (Finsupp.single (f, g, i, r) 1) =
    VertexModule.act (R := R) (-i - 1) (t r f g) := by
  rw [miuraOp, fieldOp_single, one_smul]

/-- The coefficients of the product of a constant matrix and a Miura operator. -/
theorem constMul_miuraOp (Y : Matrix I I R) (i : ℤ) (r : ℕ) (v : M) (f g : I) :
    constMul Y (coeffMat (miuraOp M t) i r v) f g = VertexModule.act (R := R) (-i - 1) (constMul Y (t r) f g) v := by
  simp only [constMul, coeffMat, miuraOp_single, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]

/-- The coefficients of the product of a Miura operator and a constant matrix. -/
theorem mulConst_miuraOp (Y : Matrix I I R) (i : ℤ) (r : ℕ) (v : M) (f g : I) :
    mulConst (coeffMat (miuraOp M t) i r v) Y f g = VertexModule.act (R := R) (-i - 1) (mulConst (t r) Y f g) v := by
  simp only [mulConst, coeffMat, miuraOp_single, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]

/-- The coefficients of the normally ordered product `:J^{pq} Y M:`, for a constant matrix `Y`. -/
theorem eventually_normal_left (p q : I) (Y : Matrix I I R) (f g : I) (i : ℤ) (r : ℕ) (v : M) : ∀ᶠ K : ℕ in atTop,
    VertexModule.act (R := R) (-i - 1) (prod (𝕜 := R) (-1) (gen ε₁ ε₃ c 0 p q) (constMul Y (t r) f g)) v =
      ∑ m ∈ range K, (modeJ ε₁ ε₃ c M p q (-1 - m) (constMul Y (coeffMat (miuraOp M t) (i - m) r v) f g) +
        constMul Y (coeffMat (miuraOp M t) (i - (-1 - m)) r (modeJ ε₁ ε₃ c M p q m v)) f g) := by
  filter_upwards [eventually_act_prod_neg (R := R) (gen ε₁ ε₃ c 0 p q) (constMul Y (t r) f g) v 0 (-i - 1)] with K hK
  rw [Nat.cast_zero, sub_zero, sub_zero] at hK
  rw [hK]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [constMul_miuraOp, constMul_miuraOp, genChoose_zero_right, genChoose_zero_right, one_smul, one_smul,
    show -(i - (m : ℤ)) - 1 = -i - 1 + m by ring, show -(i - (-1 - (m : ℤ))) - 1 = -i - 1 + (-1 - m) by ring]
  rfl

/-- The coefficients of the normally ordered product `:M Y J^{pq}:`, for a constant matrix `Y`. The derivatives in `M`
act on the field `J^{pq}(x)`, and this gives the sum over `k`. -/
theorem eventually_normal_right (p q : I) (Y : Matrix I I R) (f g : I) (i : ℤ) (r : ℕ) (v : M) : ∀ᶠ K : ℕ in atTop,
    ∑ k ∈ range (r + 1), poleNum e lam r k • VertexModule.act (R := R) (-i - 1) (prod (𝕜 := R) (-1 - (k : ℤ))
      (gen ε₁ ε₃ c 0 p q) (mulConst (t (r - k)) Y f g)) v = ∑ m ∈ range K,
        (modeJ ε₁ ε₃ c M p q (-1 - m) (∑ k ∈ range (r + 1), (poleNum e lam r k * genChoose ((m : ℤ) : R) k) •
            mulConst (coeffMat (miuraOp M t) (i - m + k) (r - k) v) Y f g) +
          ∑ k ∈ range (r + 1), (poleNum e lam r k * genChoose ((-1 - m : ℤ) : R) k) •
            mulConst (coeffMat (miuraOp M t) (i - (-1 - m) + k) (r - k) (modeJ ε₁ ε₃ c M p q m v)) Y f g) := by
  filter_upwards [(Filter.eventually_all_finset (range (r + 1))).mpr fun k _ => eventually_act_prod_neg (R := R)
    (gen ε₁ ε₃ c 0 p q) (mulConst (t (r - k)) Y f g) v k (-i - 1)] with K hK
  rw [Finset.sum_congr rfl fun k hk => congrArg _ (hK k hk)]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mulConst_miuraOp, mulConst_miuraOp, map_smul, show -(i - (m : ℤ) + k) - 1 = -i - 1 - k + m by ring,
    show -(i - (-1 - (m : ℤ)) + k) - 1 = -i - 1 - k + (-1 - m) by ring, smul_add, smul_smul, smul_smul]
  rfl

/-- **The commutator of a Miura operator with the modes of weight one**: `[J^{ab}_n, M] = xⁿ X^{ab} M - M X^{ab} xⁿ`. -/
theorem modeJ_miuraOp (h : IsMatrixMiura ε₁ (gen ε₁ ε₃ c 0) (gen ε₁ ε₃ c 1) X e lam t) (a b : I) (n : ℤ) (f g : I)
    (i : ℤ) (r : ℕ) (v : M) : modeJ ε₁ ε₃ c M a b n (VertexModule.act (R := R) (-i - 1) (t r f g) v) =
      VertexModule.act (R := R) (-i - 1) (t r f g) (modeJ ε₁ ε₃ c M a b n v) +
        (constMul (X a b) (coeffMat (miuraOp M t) (i - n) r v) f g - ∑ k ∈ range (r + 1),
          (poleNum e lam r k * genChoose (n : R) k) •
            mulConst (coeffMat (miuraOp M t) (i - n + k) (r - k) v) (X a b) f g) := by
  refine (VertexModule.comm_formula (R := R) (gen ε₁ ε₃ c 0 a b) (t r f g) v n (-i - 1)).trans (congrArg _ ?_)
  rw [finiteSum_eq_sum_range (N := r + 1) fun j hj => by
    rw [h.current_of_lt a b hj, map_zero, LinearMap.zero_apply, smul_zero], constMul_miuraOp]
  have e0 : ∀ k ∈ range (r + 1), genChoose (n : R) k • VertexModule.act (R := R) (n + (-i - 1) - k)
      (prod (𝕜 := R) (k : ℤ) (gen ε₁ ε₃ c 0 a b) (t r f g)) v =
        (if k = 0 then VertexModule.act (R := R) (-(i - n) - 1) (constMul (X a b) (t r) f g) v else 0) -
          (poleNum e lam r k * genChoose (n : R) k) •
            mulConst (coeffMat (miuraOp M t) (i - n + k) (r - k) v) (X a b) f g := fun k hk => by
    rw [h.current a b (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), map_sub, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, mulConst_miuraOp, show n + (-i - 1) - (k : ℤ) = -(i - n + k) - 1 by ring, smul_sub]
    split_ifs with h0
    · subst h0
      rw [genChoose_zero_right, Nat.cast_zero, add_zero]
      module
    · rw [map_zero, LinearMap.zero_apply]
      module
  rw [Finset.sum_congr rfl e0, Finset.sum_sub_distrib, Finset.sum_ite_eq' (range (r + 1)) 0,
    ite_eq_left (Finset.mem_range.mpr (Nat.succ_pos r))]

/-- **Miura operators are insertions**, on every module of `W_{1+∞}` with matrix coefficients: lines that cross the
surface, with the matrices `X^{ab}`, the mass `e` and the exponent `λ` of the Miura family. -/
theorem isInsertion_miuraOp (hε : (Fintype.card I : R) * ε₁ + ε₂ + ε₃ = 0)
    (h : IsMatrixMiura ε₁ (gen ε₁ ε₃ c 0) (gen ε₁ ε₃ c 1) X e lam t) :
    IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c M) (modeOperators ε₁ ε₃ c M)
      (crossing ε₂ e lam X) (miuraOp M t) := by
  rw [isInsertion_iff_zeroMode rfl]
  simp only [Prod.forall, crossing_left, crossing_right, crossing_translation, crossing_charge, miuraOp_single]
  refine ⟨modeJ_miuraOp h, fun f g i r v => ?_, fun a b hab f g i r v => ?_⟩
  · -- translations
    rw [act_preStress_act, eps₂_eq hε, coeffMat, miuraOp_single, show -(i + 1) - 1 = -i - 1 - 1 by ring]
    push_cast
    module
  -- the zero mode of `u₁^{ab}`
  filter_upwards [eventually_all.mpr fun h : I => (eventually_normal_left (t := t) h b (X a h) f g i r v).and
    (eventually_normal_right (e := e) (lam := lam) (t := t) a h (X h b) f g i r v)] with K hK
  rw [act_zero_act, h.charge hab, add_assoc, constMul_miuraOp, constMul_miuraOp, mulConst_miuraOp, map_add, map_sub,
    map_sub, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sub_apply, map_smul, map_smul, LinearMap.smul_apply,
    LinearMap.smul_apply, VertexModule.act_T, Finset.sum_comm (s := range K), map_sum, LinearMap.sum_apply]
  refine congrArg _ (congrArg₂ _ (congrArg _ ?_) (congrArg _ (Finset.sum_congr rfl fun h' _ => ?_)))
  · rw [show -(i + 1) - 1 = -i - 1 - 1 by ring]
    push_cast
    module
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, map_sub, LinearMap.sub_apply, ← (hK h').1, ← (hK h').2, map_sum,
    LinearMap.sum_apply]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos r)) fun k _ hk => by
    rw [ite_eq_right hk, zero_smul], ite_eq_left rfl, one_smul, Nat.cast_zero, sub_zero]

/-- The leading coefficient of the Miura operator of a Miura family is the identity. -/
theorem miuraOp_zero (ht : IsMatrixMiura ε₁ (gen ε₁ ε₃ c 0) (gen ε₁ ε₃ c 1) X e lam t) (f g : I) (i : ℤ) :
    miuraOp M t (Finsupp.single (f, g, i, 0) 1) = if f = g ∧ i = 0 then LinearMap.id else 0 := by
  rw [miuraOp_single, ht.leading, map_smul, VertexModule.act_vac]
  by_cases hi : i = 0
  · rw [ite_eq_left (show -i - 1 = -1 by omega)]
    by_cases hfg : f = g
    · rw [ite_eq_left ⟨hfg, hi⟩, hfg, dl_self, one_smul]
      rfl
    · rw [ite_eq_right fun h => hfg h.1, dl_ne hfg, zero_smul]
  · rw [ite_eq_right (show ¬-i - 1 = -1 by omega), ite_eq_right fun h => hi h.2, smul_zero]

end Actions

/-- **The two Miura operators of `W_{1+∞}` with matrix coefficients are insertions**, on every module: lines of the kind
`k` that cross the surface. -/
theorem isInsertion_miuraField (ε₁ : R) (ε₂ ε₃ : Rˣ) (hε : (Fintype.card I : R) * ε₁ + ε₂ + ε₃ = 0) (c : R) (k : Bool)
    (M : Type*) [AddCommGroup M] [Module R M] [VertexModule R (MatW1Inf I R ε₁ (ε₃ : R) c) M] :
    IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ (ε₃ : R) c M) (modeOperators ε₁ (ε₃ : R) c M)
      (crossing (ε₂ : R) (kindMass ε₂ ε₃ k : R) (kindExponent ε₁ ε₂ ε₃ c k) (kindData k (kindShift ε₁ ε₃ k)))
        (miuraOp M (miuraField ε₁ ε₂ ε₃ hε c k)) :=
  isInsertion_miuraOp hε (isMatrixMiura_miuraField ε₁ ε₂ ε₃ hε c k)

end MatW1Inf

end RectangularW
