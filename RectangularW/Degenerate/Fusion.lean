module

public import RectangularW.Degenerate.Lines
public import RectangularW.Sphere.PairCorrelators
public import VertexAlgebraTools.Series.VacuumChannel

import RectangularW.Degenerate.MiuraUniqueness
import VertexAlgebraTools.Modules.ModesOfProducts
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The operator product of two degenerate fields with matrix indices

Consider two lines in the sense of `RectangularW.Degenerate.Lines`, with the same constant matrices `X^{ab}` and the
same mass `e`: a column of fields `φ_f(x)`, a line that ends from the left, and a row of fields `χ_g(x')`, a line that
ends from the right. They are operators between modules of `W_{1+∞}` with matrix coefficients, and there are at least
two matrix indices. Suppose that

`φ_f(x) χ_g(x') = (x - x')^{-1-μ} ∑_{d ≥ 0} (x' - x)^d W_d^{fg}(x)`

with fields `W_d^{fg}(x)` that contain integer powers of `x`, in the sense of `VertexAlgebraTools.Series.VacuumChannel`.

* `isInsertion_fusion`: the matrix of operators `∑_d μ(μ-1)⋯(μ-d+1) W_d(x) (-e)^d (-e∂)^{μ-d}` is a line that crosses
  the surface, with the same matrices and the same mass. This holds for all matrices `X^{ab}` and all numbers `e`, `μ`.

In the other statements the matrices and the mass are those of one of the two kinds of Miura operators of `W_{1+∞}` with
matrix coefficients (`RectangularW.Sphere.MiuraOperators`), so `φ` and `χ` are degenerate fields. Let
`M(x) = ∑_d t_d(x) (-e∂)^{λ-d}` be the Miura operator of this kind.

* `exists_fusion_eq_miuraField`: if `1 + μ` is invertible, then `W₀(x) = A · 1` with a homomorphism of modules `A`, and
  `(μ - λ) A = 0`. If `μ = λ`, the product of the two fields is the Miura operator, followed by `A`.
* `sub_kindExponent_smul_eq_zero`: if the product starts with the identity, `W₀^{fg} = δ_fg`, then `(μ - λ) v = 0` for
  all vectors `v`, for every number `μ`. So over a field the exponent is `λ`, unless the module is zero.
* `fusion_eq_miuraField`: **the Miura operators are products of two degenerate fields.** Let `μ = λ` and
  `W₀^{fg} = δ_fg` (`IsDegeneratePair`). Then `(-e)^d λ(λ-1)⋯(λ-d+1) W_d^{fg}(x)` is the field `t_d^{fg}(x)`, on every
  module and for all values of the parameters.
* `fusion_eq_pairField`: if moreover all numbers `λ - m`, `m = 0, 1, 2, …`, are units, then the `W_d` are the fields
  `pairField` of the algebra. So the product is the integral kernel of the Miura operator, and there is only one such
  product on a given module (`IsDegeneratePair.comp_eq`).
* `coeff_expand_pairCorrelator`: **the vacuum correlators of such products**, of any kinds, are the matrices of
  functions `pairCorrelator`. If the numbers `1 + λ` are units too, these are the only normalized solutions of the
  equation `H_x G = G H_{x'}` with the spin Calogero Hamiltonian `H` (`MatW1Inf.eq_pairCorrelator_iff`).

On the vacuum module there is such a pair at every level at which all numbers `λ - m` are units
(`RectangularW.Degenerate.PairExistence`). Other examples are the primary fields of one copy of the currents, for the
second kind (`RectangularW.Degenerate.CurrentFields`) and for the first one (`RectangularW.Degenerate.ExchangeLines`),
and free fermions at `ε₁ = 0`, for both kinds (`RectangularW.Degenerate.FermionFields`).

*Proof.* The commutators of `J^{ab}_n`, `P₍₀₎` and `𝓔^{ab}` with the product contain an action from the left at the
point `x` and one from the right at the point `x'`, and there is no potential between the two points. The expansion in
`u = x' - x` gives the commutators with the fields `W_d` (`modeJ_fusion`, `act_preStress_fusion`, `chargeOp_fusion`).
The multiplication of the product by `x'ⁿ = (x + u)ⁿ` becomes the multiplication of `W_d ∂^{μ-d}` by `xⁿ` from the
right, and the derivatives `-e (X^{ab}∂ₓ + ∂ₓ'X^{ab})` of the product become the commutator with `-e X^{ab}∂`. The
coefficient of `u⁻¹` in the equation for `𝓔^{ab}` is `e (1 + μ) [X^{ab}, W₀] = 0`. For the other statements the Miura
operator is the only line that crosses the surface with the given data and the given leading coefficient
(`RectangularW.Degenerate.MiuraUniqueness`).

## Sources

Gaiotto and Zeng, arXiv:2603.08783, §3.4, define matrix-valued Miura operators of two kinds by the operator products of
degenerate fields, and expect them to coincide with the Miura operators in other definitions of the algebra. For
matrices of size one see `W1Infinity.Degenerate.MiuraPairs` and the references there.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra Filter MatW1Inf
open Finset (range)

/-! ### Commutators with the fields in the product -/

section Commutators

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I]
  {ε₁ ε₂ ε₃ c e s κ μ : R} {F : Type*} [Fintype F] {X : I → I → Matrix F F R}
  {M M' N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [AddCommGroup N] [Module R N]
  [VertexModule R (MatW1Inf I R ε₁ ε₃ c) M] [VertexModule R (MatW1Inf I R ε₁ ε₃ c) M']
  [VertexModule R (MatW1Inf I R ε₁ ε₃ c) N] {φ : F × ℤ → N →ₗ[R] M'} {χ : F × ℤ → M →ₗ[R] N}
  (h1 : IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c N) (modeOperators ε₁ ε₃ c M')
    (leftEnd ε₂ e s X) (fieldOp φ))
  (h2 : IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c M) (modeOperators ε₁ ε₃ c N)
    (rightEnd ε₂ e κ X) (fieldOp χ))
  (h : ∀ f g, IsVacuumChannel (fun i => φ (f, i)) (fun j => χ (g, j)) μ)
include h1 h2

/-- **The commutators of the modes `J^{ab}_n` with the fields `W_d`:**

`[J^{ab}_n, W_d(x)] = xⁿ X^{ab} W_d(x) - ∑_{k ≤ d} C(n, k) x^{n-k} W_{d-k}(x) X^{ab}`. -/
theorem modeJ_fusion (a b : I) (n : ℤ) (f g : F) (i : ℤ) (d : ℕ) (v : M) :
    modeJ ε₁ ε₃ c M' a b n (fusion (h f g) κ (i, d) v) = fusion (h f g) κ (i, d) (modeJ ε₁ ε₃ c M a b n v) +
      (∑ l, X a b f l • fusion (h l g) κ (i - n, d) v -
        ∑ l, X a b l g • ∑ k ∈ range (d + 1), genChoose (n : R) k • fusion (h f l) κ (i - n + k, d - k) v) := by
  have : Nonempty F := ⟨f⟩
  have h3 := (IsVacuumChannel.matrix h).map_fusion_of_mode (κ := κ) (i := i) (n := n) (d := d) (v := v)
    (A := onEntries F F (modeJ ε₁ ε₃ c M' a b n)) (L := matrixMulLeft M' F (X a b)) (L' := matrixMulRight M' F (X a b))
    (v₀ := modeJ ε₁ ε₃ c M a b n v) fun i j => by
      funext f g
      change modeJ ε₁ ε₃ c M' a b n (φ (f, i) (χ (g, j) v)) = φ (f, i) (χ (g, j) (modeJ ε₁ ε₃ c M a b n v)) +
        (∑ l, X a b f l • φ (l, i - n) (χ (g, j) v) - ∑ l, X a b l g • φ (f, i) (χ (l, j - n) v))
      rw [(isInsertion_leftEnd_iff.mp h1).1, (isInsertion_rightEnd_iff.mp h2).1]
      simp only [map_sub, map_sum, map_smul]
      abel
  have h4 := congrFun (congrFun h3 f) g
  simpa only [Pi.add_apply, Pi.sub_apply, onEntries_apply, matrixMulLeft_apply, matrixMulRight_apply, Finset.sum_apply,
    Pi.smul_apply, fusion_matrix h] using h4

/-- **The commutator of the operator `P₍₀₎` with the fields `W_d`:** `[P₍₀₎, W_d(x)] = ε₂ ∂W_d(x)`. -/
theorem act_preStress_fusion (hs : s + κ + μ = 0) (f g : F) (i : ℤ) (d : ℕ) (v : M) :
    VertexModule.act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) (fusion (h f g) κ (i, d) v) =
      fusion (h f g) κ (i, d) (VertexModule.act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) v) +
        (ε₂ * ((i : R) + 1)) • fusion (h f g) κ (i + 1, d) v := by
  obtain ⟨k, hk⟩ := (((h f g).map_fusion_of_deriv (κ := κ) (v := v) hs (S := Fin 0)
    (A := VertexModule.act (R := R) 0 (preStress (I := I) ε₁ ε₃ c)) (L := ε₂ • LinearMap.id) (L' := ε₂ • LinearMap.id)
    (D := 0) (E := 0) (v₀ := VertexModule.act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) v) (w := 0) (p := 0)
    (Eventually.of_forall fun _ _ => rfl) fun i j => Eventually.of_forall fun k => by
      rw [(isInsertion_leftEnd_iff.mp h1).2.1, (isInsertion_rightEnd_iff.mp h2).2.1]
      simp only [map_add, map_smul, LinearMap.smul_apply, LinearMap.id_apply, Pi.zero_apply, LinearMap.zero_apply,
        Finset.sum_const_zero, add_zero]
      module).2 i d).exists
  rw [hk]
  simp only [LinearMap.smul_apply, LinearMap.id_apply, Pi.zero_apply, LinearMap.zero_apply, Finset.sum_const_zero,
    add_zero, sub_self, smul_zero, smul_smul, mul_comm]

/-- **The commutators of the operators `𝓔^{ab}`, `a ≠ b`, with the fields `W_d`.** Let `(x - x')^{-μ}` be the power in
the product. Then `e μ (X^{ab} W₀(x) - W₀(x) X^{ab}) = 0`, and

`[𝓔^{ab}, W_d(x)] = -e X^{ab} ∂W_d(x) - e (μ - 1 - d) (X^{ab} W_{d+1}(x) - W_{d+1}(x) X^{ab})`
`  + ε₁ ∑_{m ≥ 0} ∑_h (x^m (J^{hb}_{-1-m} X^{ah} - J^{ah}_{-1-m} X^{hb}) W_d(x)`
`    + ∑_{r ≤ d} C(-1-m, r) x^{-1-m-r} W_{d-r}(x) (X^{ah} J^{hb}_m - X^{hb} J^{ah}_m))`. -/
theorem chargeOp_fusion (hs : s + κ + μ = 0) {a b : I} (hab : a ≠ b) (f g : F) (v : M) :
    (∀ i, (e * μ) • (∑ l, X a b f l • fusion (h l g) κ (i, 0) v - ∑ l, X a b l g • fusion (h f l) κ (i, 0) v) = 0) ∧
    ∀ (i : ℤ) (d : ℕ), ∀ᶠ k : ℕ in atTop, chargeOp ε₁ ε₃ c M' a b (fusion (h f g) κ (i, d) v) =
      fusion (h f g) κ (i, d) (chargeOp ε₁ ε₃ c M a b v) -
        e • (((i : R) + 1) • ∑ l, X a b f l • fusion (h l g) κ (i + 1, d) v + (μ - 1 - d) •
          (∑ l, X a b f l • fusion (h l g) κ (i, d + 1) v - ∑ l, X a b l g • fusion (h f l) κ (i, d + 1) v)) +
        ε₁ • ∑ m ∈ range k, ∑ t, ((modeJ ε₁ ε₃ c M' t b (-1 - m) (∑ l, X a t f l • fusion (h l g) κ (i - m, d) v) -
            ∑ l, X t b l g • ∑ r ∈ range (d + 1), genChoose ((-1 - m : ℤ) : R) r •
              fusion (h f l) κ (i + 1 + m + r, d - r) (modeJ ε₁ ε₃ c M a t m v)) -
          (modeJ ε₁ ε₃ c M' a t (-1 - m) (∑ l, X t b f l • fusion (h l g) κ (i - m, d) v) -
            ∑ l, X a t l g • ∑ r ∈ range (d + 1), genChoose ((-1 - m : ℤ) : R) r •
              fusion (h f l) κ (i + 1 + m + r, d - r) (modeJ ε₁ ε₃ c M t b m v))) := by
  have : Nonempty F := ⟨f⟩
  let D (m : ℕ) : (F → F → M') →ₗ[R] F → F → M' := ε₁ • ∑ t,
    (onEntries F F (modeJ ε₁ ε₃ c M' t b (-1 - m)) ∘ₗ matrixMulLeft M' F (X a t) -
      onEntries F F (modeJ ε₁ ε₃ c M' a t (-1 - m)) ∘ₗ matrixMulLeft M' F (X t b))
  let E (_ : ℕ) (t : Bool × I) : (F → F → M') →ₗ[R] F → F → M' :=
    if t.1 then ε₁ • matrixMulRight M' F (X a t.2) else -ε₁ • matrixMulRight M' F (X t.2 b)
  let w (m : ℕ) (t : Bool × I) : M := if t.1 then modeJ ε₁ ε₃ c M t.2 b m v else modeJ ε₁ ε₃ c M a t.2 m v
  have hw : ∀ᶠ m : ℕ in atTop, ∀ t, w m t = 0 := eventually_all.mpr fun ⟨t, l⟩ => by
    cases t with
    | true =>
      obtain ⟨K, hK⟩ := smooth_modeJ ε₁ ε₃ c M l b v
      filter_upwards [eventually_ge_atTop K] with m hm using hK m (by exact_mod_cast hm)
    | false =>
      obtain ⟨K, hK⟩ := smooth_modeJ ε₁ ε₃ c M a l v
      filter_upwards [eventually_ge_atTop K] with m hm using hK m (by exact_mod_cast hm)
  -- the entries of the sums
  have e1 (m : ℕ) (u : F → F → M') (f g : F) : D m u f g = ε₁ • ∑ t,
      (modeJ ε₁ ε₃ c M' t b (-1 - m) (∑ l, X a t f l • u l g) -
        modeJ ε₁ ε₃ c M' a t (-1 - m) (∑ l, X t b f l • u l g)) := by
    simp only [D, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      Pi.smul_apply, Finset.sum_apply, Pi.sub_apply, onEntries_apply, matrixMulLeft_apply]
  have e2 (m : ℕ) (u : Bool × I → F → F → M') (f g : F) : ∑ t, E m t (u t) f g = ε₁ • ∑ t,
      (∑ l, X a t l g • u (true, t) f l - ∑ l, X t b l g • u (false, t) f l) := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [E, ite_true, Bool.false_eq_true, ite_false, LinearMap.smul_apply, Pi.smul_apply, matrixMulRight_apply]
    module
  have h3 := (IsVacuumChannel.matrix h).map_fusion_of_deriv (κ := κ) (v := v) hs
    (A := onEntries F F (chargeOp ε₁ ε₃ c M' a b)) (L := -e • matrixMulLeft M' F (X a b))
    (L' := -e • matrixMulRight M' F (X a b)) (D := D) (E := E) (v₀ := chargeOp ε₁ ε₃ c M a b v) (p := 1) hw
    fun i j => by
      filter_upwards [eventually_all.mpr fun f => eventually_all.mpr fun g =>
        (isInsertion_leftEnd_iff.mp h1).2.2 a b hab f i (χ (g, j) v), eventually_all.mpr fun g =>
          (isInsertion_rightEnd_iff.mp h2).2.2 a b hab g j v] with k hk hk'
      funext f g
      change chargeOp ε₁ ε₃ c M' a b (φ (f, i) (χ (g, j) v)) = _
      rw [hk f g, hk' g]
      have e4 (m : ℕ) : j + m + ((1 : ℕ) : ℤ) = j + 1 + m := by push_cast; ring
      simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, LinearMap.smul_apply, matrixMulLeft_apply,
        matrixMulRight_apply, columnField_rowField, e1, e2, e4, map_add, map_sub, map_smul, map_sum (φ (f, i))]
      rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
      simp only [w, ite_true, Bool.false_eq_true, ite_false]
      module
  refine ⟨fun i => ?_, fun i d => ?_⟩
  · have h4 := congrFun (congrFun (h3.1 i) f) g
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, LinearMap.smul_apply, matrixMulLeft_apply,
      matrixMulRight_apply, fusion_matrix h] at h4
    linear_combination (norm := module) (-1 : R) • h4
  filter_upwards [h3.2 i d] with k hk
  have h4 := congrFun (congrFun hk f) g
  have e4 (m r : ℕ) : i + m + ((1 : ℕ) : ℤ) + r = i + 1 + m + r := by push_cast; ring
  have e5 (m : ℕ) : -(m : ℤ) - ((1 : ℕ) : ℤ) = -1 - m := by push_cast; ring
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, LinearMap.smul_apply, matrixMulLeft_apply,
    matrixMulRight_apply, onEntries_apply, e1, e2, e4, e5, fusion_matrix h] at h4
  rw [h4, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
  simp only [w, ite_true, Bool.false_eq_true, ite_false, Finset.sum_sub_distrib]
  module

end Commutators

/-! ### The product is a line that crosses the surface -/

section Crossing

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I]
  {ε₁ ε₂ ε₃ c e s s' lam : R} {F : Type*} [Fintype F] {X : I → I → Matrix F F R}
  {M M' N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [AddCommGroup N] [Module R N]
  [VertexModule R (MatW1Inf I R ε₁ ε₃ c) M] [VertexModule R (MatW1Inf I R ε₁ ε₃ c) M']
  [VertexModule R (MatW1Inf I R ε₁ ε₃ c) N] {φ : F × ℤ → N →ₗ[R] M'} {χ : F × ℤ → M →ₗ[R] N}

omit [Algebra ℚ R] in
/-- The numbers `(-e)ʳ λ(λ-1)⋯(λ-r+1)` absorb the numbers in the multiplication by `xⁿ` from the right. -/
theorem poleNum_mul_descPoch (e lam : R) {r l : ℕ} (hl : l ≤ r) :
    poleNum e lam r l * ((-e) ^ (r - l) * descPoch lam (r - l)) = (-e) ^ r * descPoch lam r := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hl
  rw [poleNum, Nat.add_sub_cancel, pow_add, descPoch_add_nat]
  ring

/-- **The product of two lines that end on the surface is a line that crosses it.** Let `φ` end from the left and `χ`
from the right, with the same matrices `X^{ab}` and the same mass `e`, and let
`φ_f(x)χ_g(x') = (x - x')^{-1-λ} ∑_d (x' - x)^d W_d^{fg}(x)` in the sense of `IsVacuumChannel`. Then the matrix of
operators `∑_d λ(λ-1)⋯(λ-d+1) W_d(x) (-e)^d (-e∂)^{λ-d}` is a line that crosses the surface, with the same matrices, the
mass `e` and the exponent `λ`. -/
theorem isInsertion_fusion
    (h1 : IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c N) (modeOperators ε₁ ε₃ c M')
      (leftEnd ε₂ e s X) (fieldOp φ))
    (h2 : IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c M) (modeOperators ε₁ ε₃ c N)
      (rightEnd ε₂ e s' X) (fieldOp χ))
    (h : ∀ f g, IsVacuumChannel (fun i => φ (f, i)) (fun j => χ (g, j)) (1 + lam)) (hs : s + s' + (1 + lam) = 0) :
    IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c M) (modeOperators ε₁ ε₃ c M')
      (crossing ε₂ e lam X) (fieldOp fun y : F × F × ℤ × ℕ =>
        ((-e) ^ y.2.2.2 * descPoch lam y.2.2.2) • fusion (h y.1 y.2.1) s' y.2.2) := by
  -- the action from the right
  have right (Y : Matrix F F R) (n i : ℤ) (f g : F) (r : ℕ) (v : M) :
      ∑ t, ∑ l ∈ range (r + 1), (Y t g * (poleNum e lam r l * genChoose (n : R) l)) •
        (((-e) ^ (r - l) * descPoch lam (r - l)) • fusion (h f t) s' (i + l, r - l)) v =
      ((-e) ^ r * descPoch lam r) • ∑ t, Y t g • ∑ l ∈ range (r + 1), genChoose (n : R) l •
        fusion (h f t) s' (i + l, r - l) v := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [← poleNum_mul_descPoch e lam (Nat.le_of_lt_succ (Finset.mem_range.mp hl)), LinearMap.smul_apply]
    module
  -- the action from the left
  have left (Y : Matrix F F R) (r : ℕ) (x : ℤ × ℕ) (f g : F) (v : M) :
      ∑ t, Y f t • (((-e) ^ r * descPoch lam r) • fusion (h t g) s' x) v =
        ((-e) ^ r * descPoch lam r) • ∑ t, Y f t • fusion (h t g) s' x v := by
    simp only [Finset.smul_sum, LinearMap.smul_apply, smul_comm (Y f _)]
  -- the kinetic term
  have kin (α β γ : R) (Y Z : F → R) (t u w : F → M') :
      ∑ x, ((α * Y x) • β • t x + Y x • γ • u x - Z x • γ • w x) =
        (α * β) • ∑ x, Y x • t x + γ • ∑ x, Y x • u x - γ • ∑ x, Z x • w x := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
    exact congrArg₂ _ (congrArg₂ _ (Finset.sum_congr rfl fun x _ => by module)
      (Finset.sum_congr rfl fun x _ => by module)) (Finset.sum_congr rfl fun x _ => by module)
  rw [isInsertion_crossing_iff]
  refine ⟨fun a b n f g i r v => ?_, fun f g i r v => ?_, fun a b hab f g i r v => ?_⟩
  · simp only [right, left]
    simp only [LinearMap.smul_apply, map_smul, modeJ_fusion h1 h2 h]
    module
  · simp only [LinearMap.smul_apply, map_smul, act_preStress_fusion h1 h2 h hs]
    module
  · filter_upwards [(chargeOp_fusion h1 h2 h hs hab f g v).2 i r] with k hk
    simp only [right, left, map_smul]
    simp only [LinearMap.smul_apply, map_smul, hk]
    rw [kin, pow_succ, show descPoch lam (r + 1) = descPoch lam r * (lam - r) from descPoch_succ lam r]
    simp only [← smul_sub, ← Finset.smul_sum]
    module

end Crossing

/-! ### Pairs of degenerate fields -/

section Pairs

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I]
  {ε₁ : R} {ε₂ ε₃ : Rˣ} {c : R} {M N N' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup N'] [Module R N'] [VertexModule R (MatW1Inf I R ε₁ (ε₃ : R) c) M]
  [VertexModule R (MatW1Inf I R ε₁ (ε₃ : R) c) N] [VertexModule R (MatW1Inf I R ε₁ (ε₃ : R) c) N']

section Exponent

variable (hε : (Fintype.card I : R) * ε₁ + ε₂ + ε₃ = 0) (k : Bool) {s s' μ : R} {φ : I × ℤ → N →ₗ[R] N'}
  {χ : I × ℤ → M →ₗ[R] N}
  (h1 : IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ (ε₃ : R) c N) (modeOperators ε₁ (ε₃ : R) c N')
    (leftEnd ε₂ (kindMass ε₂ ε₃ k : R) s (kindData k (kindShift ε₁ ε₃ k))) (fieldOp φ))
  (h2 : IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ (ε₃ : R) c M) (modeOperators ε₁ (ε₃ : R) c N)
    (rightEnd ε₂ (kindMass ε₂ ε₃ k : R) s' (kindData k (kindShift ε₁ ε₃ k))) (fieldOp χ))
  (h : ∀ f g, IsVacuumChannel (fun i => φ (f, i)) (fun j => χ (g, j)) (1 + μ)) (hs : s + s' + (1 + μ) = 0)
include h1 h2 hs

/-- The products whose leading coefficient commutes with the matrices `X^{ab}`, `a ≠ b`, of the kind. -/
private theorem exists_fusion_eq_of_commute (h0 : ∀ a b, a ≠ b → ∀ (i : ℤ) (v : M) (f g : I),
    ∑ l, kindData k (kindShift ε₁ ε₃ k) a b f l • fusion (h l g) s' (i, 0) v =
      ∑ l, kindData k (kindShift ε₁ ε₃ k) a b l g • fusion (h f l) s' (i, 0) v) :
    ∃ A : M →ₗ[R] N', VertexModule.IsHom R (MatW1Inf I R ε₁ (ε₃ : R) c) A ∧
      (∀ f g i, fusion (h f g) s' (i, 0) = if f = g ∧ i = 0 then A else 0) ∧
      (μ - kindExponent ε₁ ε₂ ε₃ c k) • A = 0 ∧ (μ = kindExponent ε₁ ε₂ ε₃ c k → ∀ f g i d v,
        ((-(kindMass ε₂ ε₃ k : R)) ^ d * descPoch μ d) • fusion (h f g) s' (i, d) v =
          A (VertexModule.act (R := R) (-i - 1) (miuraField ε₁ ε₂ ε₃ hε c k d f g) v)) := by
  have h4 (f g : I) (i : ℤ) (v : M) : coeffMat (fieldOp fun y : I × I × ℤ × ℕ => ((-(kindMass ε₂ ε₃ k : R)) ^ y.2.2.2 *
      descPoch μ y.2.2.2) • fusion (h y.1 y.2.1) s' y.2.2) i 0 v f g = fusion (h f g) s' (i, 0) v := by
    rw [coeffMat, fieldOp_single, one_smul, pow_zero, descPoch_zero, mul_one, one_smul]
  obtain ⟨A, h5, h6, h7, h8⟩ := exists_leading_of_kind ε₁ ε₂ ε₃ hε c k (isInsertion_fusion h1 h2 h hs)
    fun a b hab i v f g => by simpa only [constMul, mulConst, h4] using h0 a b hab i v f g
  refine ⟨A, (isModeHom_iff_isHom ε₃.isUnit).mp h6, fun f g i => ?_, h7, fun hm f g i d v => ?_⟩
  · rw [← h5 f g i, fieldOp_single, one_smul, pow_zero, descPoch_zero, mul_one, one_smul]
  · have := h8 hm (Finsupp.single (f, g, i, d) 1) v
    rwa [fieldOp_single, one_smul, miuraOp_single] at this

/-- **Products of two degenerate fields of one kind in the channel of the vacuum**, between any modules and with any
exponent. Let `χ : M → N` be a line of the kind `k` that ends from the right and `φ : N → N'` one that ends from the
left, and let `φ_f(x)χ_g(x') = (x - x')^{-1-μ} ∑_d (x' - x)^d W_d^{fg}(x)`, where `1 + μ` is invertible. Then
`W₀(x) = A · 1` with a homomorphism of modules `A : M → N'` that does not depend on `x`, and `(μ - λ) A = 0`, where `λ`
is the exponent of the Miura operator of the kind `k`. If `μ = λ`, then
`(-e)^d λ(λ-1)⋯(λ-d+1) W_d^{fg}(x) = A t_d^{fg}(x)` for the coefficients `t_d` of the Miura operator. -/
theorem exists_fusion_eq_miuraField (hu : IsUnit (1 + μ)) :
    ∃ A : M →ₗ[R] N', VertexModule.IsHom R (MatW1Inf I R ε₁ (ε₃ : R) c) A ∧
      (∀ f g i, fusion (h f g) s' (i, 0) = if f = g ∧ i = 0 then A else 0) ∧
      (μ - kindExponent ε₁ ε₂ ε₃ c k) • A = 0 ∧ (μ = kindExponent ε₁ ε₂ ε₃ c k → ∀ f g i d v,
        ((-(kindMass ε₂ ε₃ k : R)) ^ d * descPoch μ d) • fusion (h f g) s' (i, d) v =
          A (VertexModule.act (R := R) (-i - 1) (miuraField ε₁ ε₂ ε₃ hε c k d f g) v)) :=
  exists_fusion_eq_of_commute hε k h1 h2 h hs fun _ _ hab i v f g => sub_eq_zero.mp
    (((kindMass ε₂ ε₃ k).isUnit.mul hu).smul_eq_zero.mp ((chargeOp_fusion h1 h2 h hs hab f g v).1 i))

end Exponent

/-- **The exponent of a normalized product.** Let `χ : M → N` and `φ : N → M` be lines of the kind `k` that end from the
right and from the left, and let `φ_f(x)χ_g(x') = (x - x')^{-1-μ} (δ_fg + O(x' - x))` with any exponent `μ`. Then
`(μ - λ) v = 0` for all `v ∈ M`, where `λ` is the exponent of the Miura operator of the kind `k`. -/
theorem sub_kindExponent_smul_eq_zero (hε : (Fintype.card I : R) * ε₁ + ε₂ + ε₃ = 0) (k : Bool) {s s' μ : R}
    {φ : I × ℤ → N →ₗ[R] M} {χ : I × ℤ → M →ₗ[R] N}
    (h1 : IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ (ε₃ : R) c N) (modeOperators ε₁ (ε₃ : R) c M)
      (leftEnd ε₂ (kindMass ε₂ ε₃ k : R) s (kindData k (kindShift ε₁ ε₃ k))) (fieldOp φ))
    (h2 : IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ (ε₃ : R) c M) (modeOperators ε₁ (ε₃ : R) c N)
      (rightEnd ε₂ (kindMass ε₂ ε₃ k : R) s' (kindData k (kindShift ε₁ ε₃ k))) (fieldOp χ))
    (h : ∀ f g, IsVacuumChannel (fun i => φ (f, i)) (fun j => χ (g, j)) (1 + μ)) (hs : s + s' + (1 + μ) = 0)
    (h0 : ∀ f g i, fusion (h f g) s' (i, 0) = if f = g ∧ i = 0 then LinearMap.id else 0) (v : M) :
    (μ - kindExponent ε₁ ε₂ ε₃ c k) • v = 0 := by
  obtain ⟨A, -, hA, h3, -⟩ := exists_fusion_eq_of_commute hε k h1 h2 h hs fun a b _ i v f g => by
    rw [Finset.sum_eq_single_of_mem g (Finset.mem_univ g) fun l _ hl => by
        rw [h0, ite_eq_right fun hc => hl hc.1, LinearMap.zero_apply, smul_zero],
      Finset.sum_eq_single_of_mem f (Finset.mem_univ f) fun l _ hl => by
        rw [h0, ite_eq_right fun hc => hl hc.1.symm, LinearMap.zero_apply, smul_zero], h0, h0]
    simp only [true_and]
  obtain ⟨f₀⟩ : Nonempty I := inferInstance
  have hid := (hA f₀ f₀ 0).symm.trans (h0 f₀ f₀ 0)
  rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩] at hid
  rw [hid] at h3
  exact LinearMap.congr_fun h3 v

omit [Algebra ℚ R] [Fintype I] [Nontrivial I] [VertexModule R (MatW1Inf I R ε₁ (ε₃ : R) c) M] in
/-- Two ways to write the operators `δ_ab δ_{i,0}`. -/
theorem ite_dl_smul_id (a b : I) (i : ℤ) : (if i = 0 then dl R a b • LinearMap.id else 0 : M →ₗ[R] M) =
    if a = b ∧ i = 0 then LinearMap.id else 0 := by
  by_cases hi : i = 0 <;> by_cases hab : a = b <;> simp [hi, hab, dl]

variable (ε₁ ε₂ ε₃ c) in
/-- **A pair of degenerate fields of the kind `k`** in the channel of the vacuum, on a module `M`: a line
`φ(x) = x^s ∑ᵢ φᵢ xⁱ` that ends from the left, `φ : N → M`, and a line `χ(x') = x'^{s'} ∑ⱼ χⱼ x'ʲ` that ends from the
right, `χ : M → N`, both of the kind `k`, with a product of the form

`φ_f(x) χ_g(x') = (x - x')^{-1-λ} (δ_fg + O(x' - x))`,

where `λ` is the exponent of the Miura operator of the kind `k`. -/
structure IsDegeneratePair (k : Bool) (s s' : R) (φ : I × ℤ → N →ₗ[R] M) (χ : I × ℤ → M →ₗ[R] N) : Prop where
  /-- The field `φ` is a line of the kind `k` that ends from the left. -/
  left : IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ (ε₃ : R) c N) (modeOperators ε₁ (ε₃ : R) c M)
    (leftEnd ε₂ (kindMass ε₂ ε₃ k : R) s (kindData k (kindShift ε₁ ε₃ k))) (fieldOp φ)
  /-- The field `χ` is a line of the kind `k` that ends from the right. -/
  right : IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ (ε₃ : R) c M) (modeOperators ε₁ (ε₃ : R) c N)
    (rightEnd ε₂ (kindMass ε₂ ε₃ k : R) s' (kindData k (kindShift ε₁ ε₃ k))) (fieldOp χ)
  /-- All products of the components are in the channel of the vacuum, with the exponent of the kind. -/
  channel : ∀ f g, IsVacuumChannel (fun i => φ (f, i)) (fun j => χ (g, j)) (1 + kindExponent ε₁ ε₂ ε₃ c k)
  /-- The fields in the product contain integer powers of `x`. -/
  exponents : s + s' + (1 + kindExponent ε₁ ε₂ ε₃ c k) = 0
  /-- The product starts with the identity. -/
  leading : ∀ f g i, fusion (channel f g) s' (i, 0) = if f = g ∧ i = 0 then LinearMap.id else 0

variable (hε : (Fintype.card I : R) * ε₁ + ε₂ + ε₃ = 0) {k : Bool} {s s' : R} {φ : I × ℤ → N →ₗ[R] M}
  {χ : I × ℤ → M →ₗ[R] N}
include hε

/-- **The Miura operators are products of two degenerate fields.** For a pair of degenerate fields of the kind `k` with
the product `φ_f(x)χ_g(x') = (x - x')^{-1-λ} ∑_d (x' - x)^d W_d^{fg}(x)` the field `W_d^{fg}` is, up to the factor
`(-e)^d λ(λ-1)⋯(λ-d+1)`, the coefficient `t_d^{fg}` of the Miura operator of the kind `k`. This holds on every module
and for all values of the parameters. -/
theorem fusion_eq_miuraField (h : IsDegeneratePair ε₁ ε₂ ε₃ c k s s' φ χ) (f g : I) (i : ℤ) (d : ℕ) :
    ((-(kindMass ε₂ ε₃ k : R)) ^ d * descPoch (kindExponent ε₁ ε₂ ε₃ c k) d) • fusion (h.channel f g) s' (i, d) =
      VertexModule.act (R := R) (-i - 1) (miuraField ε₁ ε₂ ε₃ hε c k d f g) := by
  have e := (eq_miuraOp_iff ε₁ ε₂ ε₃ hε c k fun f g i => ?_).mp
    (isInsertion_fusion h.left h.right h.channel h.exponents)
  · have e' := LinearMap.congr_fun e (Finsupp.single (f, g, i, d) 1)
    rwa [miuraOp_single, fieldOp_single, one_smul] at e'
  · rw [fieldOp_single, one_smul, h.leading, pow_zero, descPoch_zero, mul_one, one_smul]

variable (hl : ∀ m : ℕ, IsUnit (kindExponent ε₁ ε₂ ε₃ c k - m))
include hl

/-- **The fields in the operator product of two degenerate fields.** Let all numbers `λ - m`, `m = 0, 1, 2, …`, be
units. Then the fields in the product are the fields `W_d^{fg} = t_d^{fg}/((-e)^d λ(λ-1)⋯(λ-d+1))` of `W_{1+∞}`, on
every module. -/
theorem fusion_eq_pairField (h : IsDegeneratePair ε₁ ε₂ ε₃ c k s s' φ χ) (f g : I) (i : ℤ) (d : ℕ) :
    fusion (h.channel f g) s' (i, d) = VertexModule.act (R := R) (-i - 1) (pairField ε₁ ε₂ ε₃ hε c k d f g) := by
  refine (isUnit_mass_mul_descPoch k hl d).smul_left_cancel.mp ?_
  rw [fusion_eq_miuraField hε h, ← smul_pairField hε k hl, map_smul]

/-- **The product of two degenerate fields is determined by the kind.** Two pairs of degenerate fields of the same kind
on the same module have the same product, also if the modules between the two fields are different. Here all numbers
`λ - m`, `m = 0, 1, 2, …`, are units, and `χ` and `χ'` contain the same powers of `x'`. -/
theorem IsDegeneratePair.comp_eq {φ' : I × ℤ → N' →ₗ[R] M} {χ' : I × ℤ → M →ₗ[R] N'}
    (h : IsDegeneratePair ε₁ ε₂ ε₃ c k s s' φ χ) (h' : IsDegeneratePair ε₁ ε₂ ε₃ c k s s' φ' χ') (f g : I) (i j : ℤ)
    (v : M) : φ (f, i) (χ (g, j) v) = φ' (f, i) (χ' (g, j) v) :=
  (h.channel f g).eq_of_fusion_eq (h'.channel f g) (κ := s')
    (fun x => (fusion_eq_pairField hε hl h f g x.1 x.2).trans (fusion_eq_pairField hε hl h' f g x.1 x.2).symm) i j v

end Pairs

/-! ### Correlators -/

section Correlators

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I]
  {ε₁ : R} {ε₂ ε₃ : Rˣ} (hε : (Fintype.card I : R) * ε₁ + ε₂ + ε₃ = 0) {c : R}
  {M : Type*} [AddCommGroup M] [Module R M] [VertexModule R (MatW1Inf I R ε₁ (ε₃ : R) c) M]

/-- **The correlators of products of two degenerate fields.** For `i = 0, …, n-1` let `φᵢ(x)χᵢ(x')` be the product of a
pair of degenerate fields of the kind `kᵢ` on a module `M`, and let all numbers `λᵢ - m`, `m = 0, 1, 2, …`, be units.
Let `g` be a homomorphism from the vacuum module to `M`, and let `ω` be a functional on `M` with `ω(g(a)) = ⟨a⟩`. For
the vacuum module itself see `coeff_expand_pairCorrelator_vac`. The correlator

`ω(φ₍ₙ₋₁₎(x_{n-1}) χ₍ₙ₋₁₎(x'_{n-1}) ⋯ φ₀(x₀) χ₀(x'₀) g(|0⟩))`

without the factors `(xᵢ - x'ᵢ)^{-1-λᵢ}` is the matrix of functions `pairCorrelator`: the coefficients of
`∏ᵢ xᵢ^{eᵢ} (x'ᵢ - xᵢ)^{dᵢ}` agree, if the functions are expanded in the region `|x₀| < |x₁| < ⋯`. The row index `x`
belongs to the fields `φᵢ` and the column index `y` to the fields `χᵢ`. -/
theorem coeff_expand_pairCorrelator {g : MatW1Inf I R ε₁ (ε₃ : R) c →ₗ[R] M} {ω : M →ₗ[R] R}
    (hg : ∀ (m : ℤ) a b, g (prod (𝕜 := R) m a b) = VertexModule.act (R := R) m a (g b))
    (hω : ∀ a, ω (g a) = vacExp I ε₁ (ε₃ : R) c a) {n : ℕ} {kind : Fin n → Bool} {s s' : Fin n → R}
    {N : Fin n → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    [∀ i, VertexModule R (MatW1Inf I R ε₁ (ε₃ : R) c) (N i)] {φ : ∀ i, I × ℤ → N i →ₗ[R] M}
    {χ : ∀ i, I × ℤ → M →ₗ[R] N i} (h : ∀ i, IsDegeneratePair ε₁ ε₂ ε₃ c (kind i) (s i) (s' i) (φ i) (χ i))
    (hl : ∀ i (m : ℕ), IsUnit (kindExponent ε₁ ε₂ ε₃ c (kind i) - m)) (x y : Fin n → I) (e : Fin n → ℤ)
    (d : Fin n → ℕ) : (expand R n (pairCorrelator ε₁ ε₂ ε₃ hε c kind d x y)).coeff e =
      ω (Fin.foldl n (fun v i => fusion ((h i).channel (x i) (y i)) (s' i) (e i, d i) v) (g (vac (𝕜 := R)))) := by
  rw [expand_pairCorrelator, coeff_cor, ← hω, map_modes hg]
  congr 2
  funext v i
  rw [fusion_eq_pairField hε (hl i) (h i), show -1 - e i = -e i - 1 by ring]

attribute [local instance] VertexModule.adjoint

/-- **The vacuum expectation values of products of two degenerate fields** that act on the vacuum module, the algebra
`W_{1+∞}` itself, are the matrices of functions `pairCorrelator`, under the same condition on the exponents `λᵢ`. -/
theorem coeff_expand_pairCorrelator_vac {n : ℕ} {kind : Fin n → Bool} {s s' : Fin n → R} {N : Fin n → Type*}
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] [∀ i, VertexModule R (MatW1Inf I R ε₁ (ε₃ : R) c) (N i)]
    {φ : ∀ i, I × ℤ → N i →ₗ[R] MatW1Inf I R ε₁ (ε₃ : R) c} {χ : ∀ i, I × ℤ → MatW1Inf I R ε₁ (ε₃ : R) c →ₗ[R] N i}
    (h : ∀ i, IsDegeneratePair ε₁ ε₂ ε₃ c (kind i) (s i) (s' i) (φ i) (χ i))
    (hl : ∀ i (m : ℕ), IsUnit (kindExponent ε₁ ε₂ ε₃ c (kind i) - m)) (x y : Fin n → I) (e : Fin n → ℤ)
    (d : Fin n → ℕ) : (expand R n (pairCorrelator ε₁ ε₂ ε₃ hε c kind d x y)).coeff e = vacExp I ε₁ (ε₃ : R) c
      (Fin.foldl n (fun v i => fusion ((h i).channel (x i) (y i)) (s' i) (e i, d i) v) (vac (𝕜 := R))) :=
  coeff_expand_pairCorrelator hε (g := LinearMap.id) (fun _ _ _ => rfl) (fun _ => rfl) h hl x y e d

end Correlators

end RectangularW
