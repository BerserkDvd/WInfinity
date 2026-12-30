module

public import VertexAlgebraTools.Correlators.Definition
public import VertexAlgebraTools.Constructions.Generators
public import VertexAlgebraTools.Modules.Submodules
public import Mathlib.Order.Filter.AtTopBot.Basic

import VertexAlgebraTools.Modules.NullVectors
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Modes of products on modules, lowest vectors and homomorphisms

Let `V` be an even vertex algebra over a commutative `ℚ`-algebra, and let `M` be a module. This file contains
consequences of the Borcherds identity for the operators `a₍ₙ₎` on `M`, `a ∈ V`.

* **Zero modes** (`act_zero_act`, `act_prod_zero`): `[a₍₀₎, b₍ₙ₎] = (a₍₀₎b)₍ₙ₎` for all integers `n`, and
  `(a₍₁₎b)₍₀₎ = [a₍₁₎, b₍₀₎] - [a₍₀₎, b₍₁₎]` (`act_zero_prod_one`).
* **Normally ordered products** (`eventually_act_prod_neg`): for `k ≥ 0` and all vectors `v`

  `(a₍₋₁₋ₖ₎b)₍ₙ₎v = ∑_{m ≥ 0} (C(m, k) a₍₋₁₋ₘ₎b₍ₙ₋ₖ₊ₘ₎v + C(-1-m, k) b₍ₙ₋ₖ₋₁₋ₘ₎a₍ₘ₎v)`.
* **Vectors that positive modes annihilate.** Let `a₍ᵢ₎x = 0` for all `i > 0`. Then
  * `(a₍₋₁₋ₖ₎b)₍ₙ₎x = (-1)ᵏ b₍ₙ₋₁₋ₖ₎a₍₀₎x`, if `b₍ᵢ₎x = 0` for `i ≥ n` (`act_prod_neg_of_positive`);
  * `(a₍₋₁₎b)₍₀₎x = a₍₋₁₎b₍₀₎x + b₍₋₁₎a₍₀₎x`, if `b₍ᵢ₎x = 0` for `i > 0` (`act_zero_normal_of_positive`).

  If `b₍ₙ₎x = 0`, then `b₍ₙ₎a₍₋₁₎x` is a combination of the vectors `(a₍ⱼ₎b)₍ₙ₋₁₋ⱼ₎x`, `j ≥ 0`
  (`act_act_neg_one_of_eq_zero`).
* **Homomorphisms** (`isHom_of_vertexClosure`): a linear map between two modules is a homomorphism of modules, if it
  commutes with the modes of vectors that generate the vertex algebra. Two module structures on one space are equal, if
  the operators `a₍ₙ₎` agree (`vertexModule_ext`).
* **Products of modes** (`map_modes`): a homomorphism `g : V → M`, that is, a linear map with `g(a₍ₙ₎b) = a₍ₙ₎g(b)`,
  maps the product `a₍ₘ₎b₍ₙ₎⋯v` in `V` to the product `a₍ₘ₎b₍ₙ₎⋯g(v)` in `M`. So if `ω` is a functional on `M` with
  `ω(g(v)) = ⟨v⟩`, the vacuum correlators of `V` can be computed in `M`.

*Proof of the statement on homomorphisms.* The graph of the map is a subspace of the product of the two modules that is
stable under the modes of the generators, so it is a submodule.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra Filter
open VertexModule (act IsHom)
open Finset (range)

variable {R V M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]
  [AddCommGroup M] [Module R M]

section Formulas

variable [VertexModule R V M]

/-! ### Zero modes and derivatives -/

/-- **The commutator with a zero mode**: `a₍₀₎b₍ₙ₎v = b₍ₙ₎a₍₀₎v + (a₍₀₎b)₍ₙ₎v`. -/
theorem act_zero_act (a b : V) (n : ℤ) (v : M) : act (R := R) 0 a (act (R := R) n b v) =
    act (R := R) n b (act (R := R) 0 a v) + act (R := R) n (prod (𝕜 := R) 0 a b) v := by
  have h := VertexModule.comm_formula_nat (R := R) a b v 0 n
  rwa [Finset.sum_range_one, Nat.choose_self, Nat.cast_one, one_smul, Nat.cast_zero, zero_add, sub_zero] at h

/-- The modes of `a₍₀₎b` on a module are commutators: `(a₍₀₎b)₍ₙ₎v = a₍₀₎b₍ₙ₎v - b₍ₙ₎a₍₀₎v`. -/
theorem act_prod_zero (a b : V) (n : ℤ) (v : M) : act (R := R) n (prod (𝕜 := R) 0 a b) v =
    act (R := R) 0 a (act (R := R) n b v) - act (R := R) n b (act (R := R) 0 a v) := by
  rw [act_zero_act, add_sub_cancel_left]

/-- The zero mode of `a₍₁₎b` is a difference of two commutators: `(a₍₁₎b)₍₀₎v = [a₍₁₎, b₍₀₎]v - [a₍₀₎, b₍₁₎]v`. -/
theorem act_zero_prod_one (a b : V) (v : M) : act (R := R) 0 (prod (𝕜 := R) 1 a b) v =
    act (R := R) 1 a (act (R := R) 0 b v) - act (R := R) 0 b (act (R := R) 1 a v) -
      (act (R := R) 0 a (act (R := R) 1 b v) - act (R := R) 1 b (act (R := R) 0 a v)) := by
  have h := VertexModule.comm_formula_nat (R := R) a b v 1 0
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, one_smul, add_zero, sub_zero,
    sub_self] at h
  rw [h, ← act_prod_zero]
  module

/-- The zero mode of a derivative vanishes. -/
theorem act_zero_T (a : V) (v : M) : act (R := R) 0 (T (𝕜 := R) a) v = 0 := by
  rw [VertexModule.act_T, Int.cast_zero, neg_zero, zero_smul]

/-! ### Normally ordered products -/

/-- **The modes of the normally ordered product** `a₍₋₁₋ₖ₎b = :(∂ᵏa) b:/k!`:

`(a₍₋₁₋ₖ₎b)₍ₙ₎v = ∑_{m ≥ 0} (C(m, k) a₍₋₁₋ₘ₎b₍ₙ₋ₖ₊ₘ₎v + C(-1-m, k) b₍ₙ₋ₖ₋₁₋ₘ₎a₍ₘ₎v)`.

The sum is finite: its partial sums become constant. -/
theorem eventually_act_prod_neg (a b : V) (v : M) (k : ℕ) (n : ℤ) :
    ∀ᶠ K : ℕ in atTop, act (R := R) n (prod (𝕜 := R) (-1 - (k : ℤ)) a b) v = ∑ m ∈ range K,
      (genChoose ((m : ℤ) : R) k • act (R := R) (-1 - m) a (act (R := R) (n - k + m) b v) +
        genChoose ((-1 - (m : ℤ) : ℤ) : R) k • act (R := R) (n - k + (-1 - m)) b (act (R := R) m a v)) := by
  obtain ⟨A, hA⟩ := VertexModule.truncation (R := R) a v
  obtain ⟨B, hB⟩ := VertexModule.truncation_nat (R := R) b v (n - k)
  filter_upwards [eventually_ge_atTop (A + B)] with K hK
  have hk : IsUnit ((k.factorial : ℕ) : R) := isUnit_natCast_of_pos k.factorial_pos
  have h := VertexModule.normal_iter_T_split (R := R) k a b v n
  rw [prod_neg_one_iter_T, map_smul, LinearMap.smul_apply,
    finiteSum_eq_sum_range (N := K) fun i hi => by rw [hB i (by omega), map_zero, smul_zero],
    finiteSum_eq_sum_range (N := K) fun i hi => by rw [hA i (by omega), map_zero, smul_zero], Finset.smul_sum,
    ← Finset.sum_add_distrib] at h
  refine hk.smul_left_cancel.mp (h.trans ?_)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  -- the binomial coefficient `C(-1-m, k) = (-1)ᵏ C(m + k, k)`
  have e := genChoose_neg (𝕜 := R) ((-1 - (m : ℤ) : ℤ) : R) k
  rw [show (k : R) - ((-1 - (m : ℤ) : ℤ) : R) - 1 = ((m + k : ℕ) : R) by push_cast; ring, genChoose_natCast] at e
  rw [Int.cast_natCast, genChoose_natCast, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose, show n - 1 - (k : ℤ) - m = n - k + (-1 - m) by ring]
  have e' : (-1 : R) ^ k * (-1) ^ k = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  push_cast at e ⊢
  linear_combination (norm := module) ((k.factorial : R) * ((-1) ^ k * -e + genChoose (-1 - (m : R)) k * e')) •
    act (R := R) (n - k + (-1 - m)) b (act (R := R) m a v)

/-! ### Vectors that positive modes annihilate -/

variable {a b : V} {x : M} {n : ℤ}

/-- **Normally ordered products with derivatives:** `(a₍₋₁₋ₖ₎b)₍ₙ₎x = (-1)ᵏ b₍ₙ₋₁₋ₖ₎a₍₀₎x`, if `a₍ᵢ₎x = 0` for `i > 0`
and `b₍ᵢ₎x = 0` for `i ≥ n`. -/
theorem act_prod_neg_of_positive (k : ℕ) (ha : ∀ i : ℤ, 0 < i → act (R := R) i a x = 0)
    (hb : ∀ i : ℤ, n ≤ i → act (R := R) i b x = 0) : act (R := R) n (prod (𝕜 := R) (-1 - k) a b) x =
      (-1 : R) ^ k • act (R := R) (n - 1 - k) b (act (R := R) 0 a x) := by
  rw [VertexModule.iterate_formula, finiteSum_eq_single 0 fun j hj => by
    rw [hb _ (by omega), ha _ (by omega), map_zero, map_zero, smul_zero, sub_zero, smul_zero]]
  rw [hb _ (by simp), map_zero, zero_sub, pow_zero, genChoose_zero_right, one_mul, one_smul, intSign_sub,
    intSign_neg_one, intSign_natCast, ← neg_smul, neg_one_mul, neg_neg, Nat.cast_zero, sub_zero,
    show n + (-1 - (k : ℤ)) = n - 1 - k by ring]

/-- **The zero mode of a normally ordered product:** `(a₍₋₁₎b)₍₀₎x = a₍₋₁₎b₍₀₎x + b₍₋₁₎a₍₀₎x`, if the positive modes of
`a` and of `b` annihilate `x`. -/
theorem act_zero_normal_of_positive (ha : ∀ i : ℤ, 0 < i → act (R := R) i a x = 0)
    (hb : ∀ i : ℤ, 0 < i → act (R := R) i b x = 0) : act (R := R) 0 (prod (𝕜 := R) (-1) a b) x =
      act (R := R) (-1) a (act (R := R) 0 b x) + act (R := R) (-1) b (act (R := R) 0 a x) := by
  rw [VertexModule.normal_formula, finiteSum_eq_single 0 fun j hj => by
    rw [ha j (by omega), hb _ (by omega), map_zero, map_zero, add_zero]]
  simp

/-- **Exchange with the mode `a₍₋₁₎`:** `b₍ₙ₎a₍₋₁₎x = -∑_{j < N} (-1)ʲ (a₍ⱼ₎b)₍ₙ₋₁₋ⱼ₎x`, if `b₍ₙ₎x = 0` and `a₍ⱼ₎b = 0`
for `j ≥ N`. -/
theorem act_act_neg_one_of_eq_zero {N : ℕ} (hN : ∀ j : ℕ, N ≤ j → prod (𝕜 := R) (j : ℤ) a b = 0)
    (hb : act (R := R) n b x = 0) : act (R := R) n b (act (R := R) (-1) a x) =
      -∑ j ∈ range N, (-1 : R) ^ j • act (R := R) (n - 1 - j) (prod (𝕜 := R) (j : ℤ) a b) x := by
  have h := VertexModule.comm_formula (R := R) a b x (-1) n
  rw [hb, map_zero, finiteSum_eq_sum_range (N := N) fun j hj => by
    rw [hN j hj, map_zero, LinearMap.zero_apply, smul_zero]] at h
  rw [eq_neg_iff_add_eq_zero, h]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [Int.cast_neg, Int.cast_one, genChoose_neg_one, show (-1 : ℤ) + n - j = n - 1 - j by ring]

/-! ### Homomorphisms and generators -/

/-- **Homomorphisms of modules and generators.** Let the vectors `g i` generate the vertex algebra. A linear map between
two modules that commutes with all modes of the `g i` is a homomorphism of modules. -/
theorem isHom_of_vertexClosure {ι M' : Type*} [AddCommGroup M'] [Module R M'] [VertexModule R V M'] {g : ι → V}
    (hg : vertexClosure R (Set.range g) = ⊤) {f : M →ₗ[R] M'}
    (hf : ∀ (n : ℤ) (i : ι) (x : M), f (act (R := R) n (g i) x) = act (R := R) n (g i) (f x)) : IsHom R V f := by
  let := VertexModule.product R V M M'
  have h := VertexModule.isSubmodule_of_vertexClosure (M := M × M') hg (N := f.graph) fun n i x hx => by
    rw [LinearMap.mem_graph_iff] at hx ⊢
    rw [VertexModule.product_act, hx, hf]
  exact fun n a x => ((LinearMap.mem_graph_iff ..).mp (h n a (x, f x) ((LinearMap.mem_graph_iff ..).mpr rfl))).symm

/-- **Products of modes.** Let `g` be a homomorphism from the vertex algebra to a module, that is, a linear map with
`g(a₍ₙ₎b) = a₍ₙ₎g(b)`. It maps the product of modes `b_{n-1}₍ₘ₎ ⋯ b₁₍ₘ₎b₀₍ₘ₎v` in the algebra, where every factor has an
index `m` of its own, to the product `b_{n-1}₍ₘ₎ ⋯ b₁₍ₘ₎b₀₍ₘ₎g(v)` of the modes with the same indices on the module. -/
theorem map_modes {g : V →ₗ[R] M} (hg : ∀ (m : ℤ) (a b : V), g (prod (𝕜 := R) m a b) = act (R := R) m a (g b)) :
    ∀ {n : ℕ} (b : Fin n → V) (m : Fin n → ℤ) (v : V), g (modes (R := R) b m v) =
      Fin.foldl n (fun w i => act (R := R) (m i) (b i) w) (g v)
  | 0, _, _, _ => rfl
  | n + 1, b, m, v => by
    rw [modes, map_modes hg, hg, Fin.foldl_succ]
    rfl

end Formulas

/-- Two module structures on the same space with the same operators `a₍ₙ₎` are equal. -/
theorem vertexModule_ext {S S' : VertexModule R V M} (h : ∀ n a x, S.act n a x = S'.act n a x) : S = S' := by
  obtain ⟨act, _, _, _, _⟩ := S
  obtain ⟨act', _, _, _, _⟩ := S'
  obtain rfl : act = act' := funext fun n => LinearMap.ext fun a => LinearMap.ext fun x => h n a x
  rfl

end VertexAlgebraTools
