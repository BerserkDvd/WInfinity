module

public import RectangularW.Degenerate.Lines
public import RectangularW.Sphere.PairCorrelators
public import VertexAlgebraTools.Series.KernelExpansions

import RectangularW.Degenerate.Fusion
import RectangularW.Degenerate.MiuraInsertions
import RectangularW.Degenerate.Multiplets
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The kernel of the Miura operator on the vacuum module

Let `W_{1+∞}` be the algebra with matrix coefficients with `K ≥ 2` matrix indices and the parameters `Kε₁ + ε₂ + ε₃ = 0`
and `c`, where `ε₂` and `ε₃` are units. Let `e` and `λ` be the mass and the exponent of one of the two kinds of Miura
operators, let `X^{ab}` be the matrices of this kind, and let `t_d` be the coefficients of the Miura operator
(`RectangularW.Sphere.MiuraOperators`). Suppose that all numbers `λ - m`, `m = 0, 1, 2, …`, are units. (Over a field:
`λ` is not one of the numbers `0, 1, 2, …`.) Then the fields

`W_d(x) = t_d(x)/((-e)^d λ(λ-1)⋯(λ-d+1))`,   `W₀ = 1`,

are defined, and with them the kernel of the Miura operator, a matrix of operators that depend on two points,

`K(x, x') = (x - x')^{-1-λ} ∑_{d ≥ 0} (x' - x)^d W_d(x)`.

The Taylor series in `x' - x` is infinite. This file shows that on every vector of the vacuum module, the algebra
itself, the kernel is a series in the powers of `x` and `x'` in the region `|x| > |x'|`, as for the product of two
fields.

* `hasExpansion_pairKernel`: for every vector `v` there is an array of vectors `pairKernel v i j`, the coefficients of
  `x^{-1-λ+i} x'ʲ` in `K(x, x')v`. The powers of `x` and `x'` in `(x - x')^{1+λ} K(x, x')v` are bounded below, and the
  expansion of this series at `x' = x` is `∑_d (x' - x)^d W_d(x)v`. The array is unique.
* **The commutators with the kernel** are those of a product `φ(x)χ(x')` of two fields, a line that ends from the left
  at `x` and a line that ends from the right at `x'`:

  `[J^{ab}_n, K] = xⁿ X^{ab} K - K X^{ab} x'ⁿ`   (`modeJ_pairKernel`),

  `[P₍₀₎, K] = ε₂ (∂ₓ + ∂ₓ') K`   (`act_preStress_pairKernel`),

  `[𝓔^{ab}, K] = -e (X^{ab} ∂ₓK + ∂ₓ'K X^{ab}) + ε₁ ∑_{m ≥ 0} ∑_h (x^m (J^{hb}_{-1-m} X^{ah} - J^{ah}_{-1-m} X^{hb}) K`
  `    + x'^{-1-m} K (X^{ah} J^{hb}_m - X^{hb} J^{ah}_m))`   for `a ≠ b`   (`chargeOp_pairKernel`).

The statements on commutators hold for all matrices of fields `W_d^{fg}(x)` between two modules which have the
commutators of the fields in a product of two such lines (`HasProductCommutators`): the vectors `v` for which the series
`(x - x')^{-μ} ∑_d (x' - x)^d W_d(x)v` exists in this sense form a submodule
(`HasProductCommutators.isSubmodule_expansionSpace`), and if these are all vectors, then the kernel has the commutators
above (`HasProductCommutators.modeJ_expansionKernel`, `HasProductCommutators.chargeOp_expansionKernel`). Examples are
the fields in a product of two lines (`hasProductCommutators_fusion`) and the coefficients of a line that crosses the
surface, divided by the numbers `(-e)^d λ(λ-1)⋯(λ-d+1)` (`hasProductCommutators_of_crossing`).

*Proof.* The Miura operator is a line that crosses the surface (`RectangularW.Degenerate.MiuraInsertions`). This gives
the commutators of `J^{ab}_n` and `𝓔^{ab}` with the `W_d`. If the kernel exists on `v`, then these formulas define it on
`J^{ab}_n v` and on `𝓔^{ab}v` (`VertexAlgebraTools.Series.KernelExpansions`). On the vacuum it exists, because
`W_d(x)|0⟩` contains no negative powers of `x`. The operators `J^{ab}_n` and `𝓔^{ab}` generate the vacuum module from
the vacuum.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra Filter MatW1Inf
open Finset (range)

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I]

/-! ### Fields with the commutators of a product -/

section Relations

variable {ε₁ ε₃ c e μ κ : R} {F : Type*} [Fintype F] {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [VertexModule R (MatW1Inf I R ε₁ ε₃ c) M] [VertexModule R (MatW1Inf I R ε₁ ε₃ c) N]

variable (ε₁ ε₃ c e μ) in
/-- **The commutators of the fields in the product of two lines that end on the surface.** Let `W_d^{fg}(x)`, `d ≥ 0`,
be matrices of fields from `M` to `N`, and let `W (i, d) v f g` be the coefficient of `xⁱ` in `W_d^{fg}(x)v`. The
conditions are

`[J^{ab}_n, W_d(x)] = xⁿ X^{ab} W_d(x) - ∑_{k ≤ d} C(n, k) x^{n-k} W_{d-k}(x) X^{ab}`,

`X^{ab} W₀(x) = W₀(x) X^{ab}` for `a ≠ b`, and, for `a ≠ b`,

`[𝓔^{ab}, W_d(x)] = -e X^{ab} ∂W_d(x) - e (μ - 1 - d) (X^{ab} W_{d+1}(x) - W_{d+1}(x) X^{ab})`
`  + ε₁ ∑_{m ≥ 0} ∑_h (x^m (J^{hb}_{-1-m} X^{ah} - J^{ah}_{-1-m} X^{hb}) W_d(x)`
`    + ∑_{r ≤ d} C(-1-m, r) x^{-1-m-r} W_{d-r}(x) (X^{ah} J^{hb}_m - X^{hb} J^{ah}_m))`.

The fields in the product `(x - x')^{-μ} ∑_d (x' - x)^d W_d(x)` of two lines have these commutators, see
`hasProductCommutators_fusion`. -/
structure HasProductCommutators (X : I → I → Matrix F F R) (W : ℤ × ℕ → M →ₗ[R] F → F → N) : Prop where
  /-- The commutators with the modes of weight one. -/
  current : ∀ (a b : I) (n : ℤ) (f g : F) (i : ℤ) (d : ℕ) (v : M), modeJ ε₁ ε₃ c N a b n (W (i, d) v f g) =
    W (i, d) (modeJ ε₁ ε₃ c M a b n v) f g + (∑ l, X a b f l • W (i - n, d) v l g -
      ∑ l, X a b l g • ∑ k ∈ range (d + 1), genChoose (n : R) k • W (i - n + k, d - k) v f l)
  /-- The leading term commutes with the matrices. -/
  leading : ∀ a b : I, a ≠ b → ∀ (f g : F) (i : ℤ) (v : M),
    ∑ l, X a b f l • W (i, 0) v l g = ∑ l, X a b l g • W (i, 0) v f l
  /-- The commutators with the operators `𝓔^{ab}`. -/
  charge : ∀ a b : I, a ≠ b → ∀ (f g : F) (v : M) (i : ℤ) (d : ℕ), ∀ᶠ k : ℕ in atTop,
    chargeOp ε₁ ε₃ c N a b (W (i, d) v f g) = W (i, d) (chargeOp ε₁ ε₃ c M a b v) f g -
      e • (((i : R) + 1) • ∑ l, X a b f l • W (i + 1, d) v l g + (μ - 1 - d) •
        (∑ l, X a b f l • W (i, d + 1) v l g - ∑ l, X a b l g • W (i, d + 1) v f l)) +
      ε₁ • ∑ m ∈ range k, ∑ t, ((modeJ ε₁ ε₃ c N t b (-1 - m) (∑ l, X a t f l • W (i - m, d) v l g) -
          ∑ l, X t b l g • ∑ r ∈ range (d + 1), genChoose ((-1 - m : ℤ) : R) r •
            W (i + 1 + m + r, d - r) (modeJ ε₁ ε₃ c M a t m v) f l) -
        (modeJ ε₁ ε₃ c N a t (-1 - m) (∑ l, X t b f l • W (i - m, d) v l g) -
          ∑ l, X a t l g • ∑ r ∈ range (d + 1), genChoose ((-1 - m : ℤ) : R) r •
            W (i + 1 + m + r, d - r) (modeJ ε₁ ε₃ c M t b m v) f l))

/-- **The fields in the product of two lines that end on the surface** have these commutators. Let `φ` be a line that
ends from the left and `χ` a line that ends from the right, with the same matrices `X^{ab}` and the same mass `e`, and
let `φ_f(x) χ_g(x') = (x - x')^{-μ} ∑_d (x' - x)^d W_d^{fg}(x)` in the sense of `IsVacuumChannel`, where `e μ` is a
unit. -/
theorem hasProductCommutators_fusion {ε₂ s : R} {N' : Type*} [AddCommGroup N'] [Module R N']
    [VertexModule R (MatW1Inf I R ε₁ ε₃ c) N'] {X : I → I → Matrix F F R} {φ : F × ℤ → N' →ₗ[R] N}
    {χ : F × ℤ → M →ₗ[R] N'} (hu : IsUnit (e * μ))
    (h1 : IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c N') (modeOperators ε₁ ε₃ c N)
      (leftEnd ε₂ e s X) (fieldOp φ))
    (h2 : IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c M) (modeOperators ε₁ ε₃ c N')
      (rightEnd ε₂ e κ X) (fieldOp χ))
    (h : ∀ f g, IsVacuumChannel (fun i => φ (f, i)) (fun j => χ (g, j)) μ) (hs : s + κ + μ = 0) :
    HasProductCommutators ε₁ ε₃ c e μ X fun x => LinearMap.pi fun f => LinearMap.pi fun g => fusion (h f g) κ x where
  current a b n f g i d v := modeJ_fusion h1 h2 h a b n f g i d v
  leading _ _ hab f g i v := sub_eq_zero.mp (hu.smul_eq_zero.mp ((chargeOp_fusion h1 h2 h hs hab f g v).1 i))
  charge _ _ hab f g v i d := (chargeOp_fusion h1 h2 h hs hab f g v).2 i d

namespace HasProductCommutators

variable {X : I → I → Matrix F F R} {W : ℤ × ℕ → M →ₗ[R] F → F → N} (H : HasProductCommutators ε₁ ε₃ c e μ X W)
include H

/-- **The modes of weight one and arrays.** If the series `W_d(x)v` are the expansion of the array `Φ`, then the
`W_d(x) J^{ab}_n v` are the expansion of `J^{ab}_n Φ - xⁿ X^{ab} Φ + Φ X^{ab} x'ⁿ`. -/
theorem hasExpansion_modeJ {v : M} {Φ : ℤ → ℤ → F → F → N} (h : HasExpansion μ κ (fun d i => W (i, d) v) Φ) (a b : I)
    (n : ℤ) : HasExpansion μ κ (fun d i => W (i, d) (modeJ ε₁ ε₃ c M a b n v)) fun i j f g =>
      modeJ ε₁ ε₃ c N a b n (Φ i j f g) - (∑ l, X a b f l • Φ (i - n) j l g - ∑ l, X a b l g • Φ i (j - n) f l) :=
  h.of_mode (A := onEntries F F (modeJ ε₁ ε₃ c N a b n)) (L := matrixMulLeft N F (X a b))
    (L' := matrixMulRight N F (X a b)) fun d i => by
      funext f g
      simp only [Pi.add_apply, Pi.sub_apply, onEntries_apply, matrixMulLeft_apply, matrixMulRight_apply,
        Finset.sum_apply, Pi.smul_apply]
      exact H.current a b n f g i d v

/-- **The operators `𝓔^{ab}` and arrays.** Let the series `W_d(x)v` be the expansion of the array `Φ`, and let the
`W_d(x) J^{pq}_m v` be the expansions of arrays `Ψ^{pq}_m`. Then the `W_d(x) 𝓔^{ab}v` are the expansion of an array `Φ₀`
with

`𝓔^{ab} Φ = Φ₀ - e (X^{ab} ∂ₓΦ + ∂ₓ'Φ X^{ab}) + ε₁ ∑_{m ≥ 0} ∑_h (x^m (J^{hb}_{-1-m} X^{ah} - J^{ah}_{-1-m} X^{hb}) Φ`
`  + x'^{-1-m} (Ψ^{hb}_m X^{ah} - Ψ^{ah}_m X^{hb}))`. -/
theorem exists_hasExpansion_chargeOp {s : R} (hs : s + κ + μ = 0) {v : M} {Φ : ℤ → ℤ → F → F → N}
    (h : HasExpansion μ κ (fun d i => W (i, d) v) Φ) {Ψ : I → I → ℕ → ℤ → ℤ → F → F → N}
    (hΨ : ∀ (p q : I) (m : ℕ), HasExpansion μ κ (fun d i => W (i, d) (modeJ ε₁ ε₃ c M p q m v)) (Ψ p q m))
    {a b : I} (hab : a ≠ b) : ∃ Φ₀, HasExpansion μ κ (fun d i => W (i, d) (chargeOp ε₁ ε₃ c M a b v)) Φ₀ ∧
      ∀ i j, ∀ᶠ k : ℕ in atTop, ∀ f g, chargeOp ε₁ ε₃ c N a b (Φ i j f g) = Φ₀ i j f g -
        e • (((i : R) + 1 + s) • ∑ l, X a b f l • Φ (i + 1) j l g +
          ((j : R) + 1 + κ) • ∑ l, X a b l g • Φ i (j + 1) f l) +
        ε₁ • ∑ m ∈ range k, ∑ t, ((modeJ ε₁ ε₃ c N t b (-1 - m) (∑ l, X a t f l • Φ (i - m) j l g) -
            ∑ l, X t b l g • Ψ a t m i (j + 1 + m) f l) -
          (modeJ ε₁ ε₃ c N a t (-1 - m) (∑ l, X t b f l • Φ (i - m) j l g) -
            ∑ l, X a t l g • Ψ t b m i (j + 1 + m) f l)) := by
  let D (m : ℕ) : (F → F → N) →ₗ[R] F → F → N := ε₁ • ∑ t,
    (onEntries F F (modeJ ε₁ ε₃ c N t b (-1 - m)) ∘ₗ matrixMulLeft N F (X a t) -
      onEntries F F (modeJ ε₁ ε₃ c N a t (-1 - m)) ∘ₗ matrixMulLeft N F (X t b))
  let E (_ : ℕ) (t : Bool × I) : (F → F → N) →ₗ[R] F → F → N :=
    if t.1 then ε₁ • matrixMulRight N F (X a t.2) else -ε₁ • matrixMulRight N F (X t.2 b)
  let w (m : ℕ) (t : Bool × I) : M := if t.1 then modeJ ε₁ ε₃ c M t.2 b m v else modeJ ε₁ ε₃ c M a t.2 m v
  let Ψ' (m : ℕ) (t : Bool × I) : ℤ → ℤ → F → F → N := if t.1 then Ψ t.2 b m else Ψ a t.2 m
  have hw : ∀ m t, HasExpansion μ κ (fun d i => W (i, d) (w m t)) (Ψ' m t) := fun m ⟨t, l⟩ => by
    cases t with
    | true => exact hΨ l b m
    | false => exact hΨ a l m
  have hw₀ : ∀ᶠ m : ℕ in atTop, ∀ t, w m t = 0 := eventually_all.mpr fun ⟨t, l⟩ => by
    cases t with
    | true =>
      obtain ⟨K, hK⟩ := smooth_modeJ ε₁ ε₃ c M l b v
      filter_upwards [eventually_ge_atTop K] with m hm using hK m (by exact_mod_cast hm)
    | false =>
      obtain ⟨K, hK⟩ := smooth_modeJ ε₁ ε₃ c M a l v
      filter_upwards [eventually_ge_atTop K] with m hm using hK m (by exact_mod_cast hm)
  have hΨ₀ : ∀ᶠ m : ℕ in atTop, ∀ t i j, Ψ' m t i j = 0 := by
    filter_upwards [hw₀] with m hm t i j
    exact congrFun (congrFun ((hw m t).unique (HasExpansion.zero.congr (fun d i => by rw [hm, map_zero])
      fun _ _ => rfl)) i) j
  -- the entries of the sums
  have e1 (m : ℕ) (u : F → F → N) (f g : F) : D m u f g = ε₁ • ∑ t,
      (modeJ ε₁ ε₃ c N t b (-1 - m) (∑ l, X a t f l • u l g) -
        modeJ ε₁ ε₃ c N a t (-1 - m) (∑ l, X t b f l • u l g)) := by
    simp only [D, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      Pi.smul_apply, Finset.sum_apply, Pi.sub_apply, onEntries_apply, matrixMulLeft_apply]
  have e2 (m : ℕ) (u : Bool × I → F → F → N) (f g : F) : (∑ t, E m t (u t)) f g = ε₁ • ∑ t,
      (∑ l, X a t l g • u (true, t) f l - ∑ l, X t b l g • u (false, t) f l) := by
    rw [Finset.sum_apply, Finset.sum_apply, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [E, ite_true, Bool.false_eq_true, ite_false, LinearMap.smul_apply, Pi.smul_apply, matrixMulRight_apply]
    module
  obtain ⟨Φ₀, h1, h2⟩ := h.exists_of_deriv (w₀ := fun d i => W (i, d) (chargeOp ε₁ ε₃ c M a b v)) hs
    (A := onEntries F F (chargeOp ε₁ ε₃ c N a b)) (L := -e • matrixMulLeft N F (X a b))
    (L' := -e • matrixMulRight N F (X a b)) (D := D) (E := E) hw hΨ₀ (p := 1)
    (fun i => by
      funext f g
      simp only [LinearMap.smul_apply, Pi.smul_apply, matrixMulLeft_apply, matrixMulRight_apply]
      rw [H.leading a b hab]) fun d i => by
      filter_upwards [eventually_all.mpr fun f => eventually_all.mpr fun g => H.charge a b hab f g v i d] with k hk
      funext f g
      have e4 (m r : ℕ) : i + m + ((1 : ℕ) : ℤ) + r = i + 1 + m + r := by push_cast; ring
      have e5 (m : ℕ) : -(m : ℤ) - ((1 : ℕ) : ℤ) = -1 - m := by push_cast; ring
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply _ (range k), LinearMap.smul_apply,
        matrixMulLeft_apply, matrixMulRight_apply, onEntries_apply, e1, e2, e4, e5, hk f g]
      simp only [Finset.sum_apply, Pi.smul_apply, w, ite_true, Bool.false_eq_true, ite_false]
      rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
      simp only [Finset.sum_sub_distrib]
      module
  refine ⟨Φ₀, h1, fun i j => ?_⟩
  filter_upwards [h2 i j] with k hk f g
  have h4 := congrFun (congrFun hk f) g
  have e4 (m : ℕ) : j + m + ((1 : ℕ) : ℤ) = j + 1 + m := by push_cast; ring
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply _ (range k), LinearMap.smul_apply, matrixMulLeft_apply,
    matrixMulRight_apply, onEntries_apply, e1, e2, e4] at h4
  rw [h4, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
  simp only [Ψ', ite_true, Bool.false_eq_true, ite_false, Finset.sum_sub_distrib]
  module

/-- **The vectors with an expansion form a submodule**, if `ε₃` is invertible. -/
theorem isSubmodule_expansionSpace (hε₃ : IsUnit ε₃) :
    VertexModule.IsSubmodule R (MatW1Inf I R ε₁ ε₃ c) (expansionSpace μ κ W) :=
  isSubmodule_of_chargeOp hε₃ (fun a b n _ ⟨_, h⟩ => ⟨_, H.hasExpansion_modeJ h a b n⟩) fun a b hab v ⟨_, h⟩ => by
    obtain ⟨Φ₀, h₀, -⟩ := H.exists_hasExpansion_chargeOp (s := -κ - μ) (by ring) h
      (fun p q m => H.hasExpansion_modeJ h p q m) hab
    exact ⟨Φ₀, h₀⟩

variable (h : expansionSpace μ κ W = ⊤)

/-- **The commutators of the modes of weight one with the kernel**:
`[J^{ab}_n, K(x, x')] = xⁿ X^{ab} K(x, x') - K(x, x') X^{ab} x'ⁿ`. -/
theorem modeJ_expansionKernel (a b : I) (n : ℤ) (v : M) (i j : ℤ) (f g : F) :
    modeJ ε₁ ε₃ c N a b n (expansionKernel h v i j f g) = expansionKernel h (modeJ ε₁ ε₃ c M a b n v) i j f g +
      (∑ l, X a b f l • expansionKernel h v (i - n) j l g - ∑ l, X a b l g • expansionKernel h v i (j - n) f l) := by
  have h1 := (H.hasExpansion_modeJ (hasExpansion_expansionKernel h v) a b n).eq_kernel h
  rw [← h1, sub_add_cancel]

/-- **The commutators of the operators `𝓔^{ab}`, `a ≠ b`, with the kernel**, which belongs to the powers
`x^{s+i} x'^{κ+j}` with `s + κ + μ = 0`:

`[𝓔^{ab}, K] = -e (X^{ab} ∂ₓK + ∂ₓ'K X^{ab}) + ε₁ ∑_{m ≥ 0} ∑_h (x^m (J^{hb}_{-1-m} X^{ah} - J^{ah}_{-1-m} X^{hb}) K`
`  + x'^{-1-m} K (X^{ah} J^{hb}_m - X^{hb} J^{ah}_m))`. -/
theorem chargeOp_expansionKernel {s : R} (hs : s + κ + μ = 0) {a b : I} (hab : a ≠ b) (v : M) (i j : ℤ) :
    ∀ᶠ k : ℕ in atTop, ∀ f g, chargeOp ε₁ ε₃ c N a b (expansionKernel h v i j f g) =
      expansionKernel h (chargeOp ε₁ ε₃ c M a b v) i j f g -
        e • (((i : R) + 1 + s) • ∑ l, X a b f l • expansionKernel h v (i + 1) j l g +
          ((j : R) + 1 + κ) • ∑ l, X a b l g • expansionKernel h v i (j + 1) f l) +
        ε₁ • ∑ m ∈ range k, ∑ t, ((modeJ ε₁ ε₃ c N t b (-1 - m) (∑ l, X a t f l • expansionKernel h v (i - m) j l g) -
            ∑ l, X t b l g • expansionKernel h (modeJ ε₁ ε₃ c M a t m v) i (j + 1 + m) f l) -
          (modeJ ε₁ ε₃ c N a t (-1 - m) (∑ l, X t b f l • expansionKernel h v (i - m) j l g) -
            ∑ l, X a t l g • expansionKernel h (modeJ ε₁ ε₃ c M t b m v) i (j + 1 + m) f l)) := by
  obtain ⟨Φ₀, h1, h2⟩ := H.exists_hasExpansion_chargeOp hs (hasExpansion_expansionKernel h v)
    (fun p q m => hasExpansion_expansionKernel h (modeJ ε₁ ε₃ c M p q m v)) hab
  rw [← h1.eq_kernel h]
  exact h2 i j

end HasProductCommutators

/-! ### Lines that cross the surface -/

/-- **From a line that crosses the surface to the commutators of its normalized coefficients.** Let the operator
`∑_d λ(λ-1)⋯(λ-d+1) W_d(x) (-e)^d (-e∂)^{λ-d}` be a line that crosses the surface, with the matrices `X^{ab}`, the mass
`e` and the exponent `λ`. If all numbers `(-e)^d λ(λ-1)⋯(λ-d+1)` are units and `X^{ab} W₀(x) = W₀(x) X^{ab}` for
`a ≠ b`, then the matrices of fields `W_d(x)` have the commutators of the fields in a product of two lines, with
`μ = 1 + λ`. This is the converse of `isInsertion_fusion`. -/
theorem hasProductCommutators_of_crossing {ε₂ lam : R} {X : I → I → Matrix F F R} {W : ℤ × ℕ → M →ₗ[R] F → F → N}
    (hu : ∀ r : ℕ, IsUnit ((-e) ^ r * descPoch lam r)) (h0 : ∀ a b : I, a ≠ b → ∀ (f g : F) (i : ℤ) (v : M),
      ∑ l, X a b f l • W (i, 0) v l g = ∑ l, X a b l g • W (i, 0) v f l)
    (h : IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c M) (modeOperators ε₁ ε₃ c N)
      (crossing ε₂ e lam X) (fieldOp fun y : F × F × ℤ × ℕ => ((-e) ^ y.2.2.2 * descPoch lam y.2.2.2) •
        (LinearMap.proj y.2.1 ∘ₗ LinearMap.proj y.1 ∘ₗ W y.2.2))) :
    HasProductCommutators ε₁ ε₃ c e (1 + lam) X W := by
  -- the action from the right
  have right (Y : Matrix F F R) (n i : ℤ) (f g : F) (r : ℕ) (v : M) :
      ∑ t, ∑ l ∈ range (r + 1), (Y t g * (poleNum e lam r l * genChoose (n : R) l)) •
        ((-e) ^ (r - l) * descPoch lam (r - l)) • W (i + l, r - l) v f t =
      ((-e) ^ r * descPoch lam r) • ∑ t, Y t g • ∑ l ∈ range (r + 1), genChoose (n : R) l •
        W (i + l, r - l) v f t := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [← poleNum_mul_descPoch e lam (Nat.le_of_lt_succ (Finset.mem_range.mp hl))]
    module
  -- the action from the left
  have left (Y : Matrix F F R) (r : ℕ) (x : ℤ × ℕ) (f g : F) (v : M) :
      ∑ t, Y f t • ((-e) ^ r * descPoch lam r) • W x v t g =
        ((-e) ^ r * descPoch lam r) • ∑ t, Y f t • W x v t g := by
    simp only [Finset.smul_sum, smul_comm (Y f _)]
  -- the kinetic term
  have kin (α β γ : R) (Y Z : F → R) (t u w : F → N) :
      ∑ x, ((α * Y x) • β • t x + Y x • γ • u x - Z x • γ • w x) =
        (α * β) • ∑ x, Y x • t x + γ • ∑ x, Y x • u x - γ • ∑ x, Z x • w x := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
    exact congrArg₂ _ (congrArg₂ _ (Finset.sum_congr rfl fun x _ => by module)
      (Finset.sum_congr rfl fun x _ => by module)) (Finset.sum_congr rfl fun x _ => by module)
  obtain ⟨h1, -, h3⟩ := isInsertion_crossing_iff.mp h
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, right, left, map_smul] at h1 h3
  refine ⟨fun a b n f g i d v => (hu d).smul_left_cancel.mp ?_, h0, fun a b hab f g v i d => ?_⟩
  · rw [h1 a b n f g i d v]
    module
  · filter_upwards [h3 a b hab f g i d v] with k hk
    refine (hu d).smul_left_cancel.mp (hk.trans ?_)
    rw [kin, pow_succ, show descPoch lam (d + 1) = descPoch lam d * (lam - d) from descPoch_succ lam d]
    simp only [← smul_sub, ← Finset.smul_sum]
    module

end Relations

/-! ### The kernel of the Miura operator -/

section Kinds

variable {ε₁ : R} {ε₂ ε₃ : Rˣ} (hε : (Fintype.card I : R) * ε₁ + ε₂ + ε₃ = 0) {c : R} (k : Bool)

/-- The leading field is `W₀^{fg} = δ_fg |0⟩`. -/
theorem pairField_zero (f g : I) : pairField ε₁ ε₂ ε₃ hε c k 0 f g = dl R f g • vac (𝕜 := R) := by
  rw [pairField, descPoch_zero, Ring.inverse_one, pow_zero, one_mul, one_smul,
    (isMatrixMiura_miuraField ε₁ ε₂ ε₃ hε c k).leading]

variable (c) in
/-- **The matrices of the operators `(W_d^{fg})₍₋ᵢ₋₁₎`** on a module, the coefficients of `xⁱ` in the fields
`W_d^{fg}(x)`, `W_d = t_d/((-e)^d λ(λ-1)⋯(λ-d+1))`. -/
def pairModes (M : Type*) [AddCommGroup M] [Module R M] [VertexModule R (MatW1Inf I R ε₁ (ε₃ : R) c) M] (x : ℤ × ℕ) :
    M →ₗ[R] I → I → M := LinearMap.pi fun f => LinearMap.pi fun g =>
      VertexModule.act (R := R) (-x.1 - 1) (pairField ε₁ ε₂ ε₃ hε c k x.2 f g)

section Module

variable {M : Type*} [AddCommGroup M] [Module R M] [VertexModule R (MatW1Inf I R ε₁ (ε₃ : R) c) M]

/-- The entries of `pairModes`. -/
@[simp] theorem pairModes_apply (i : ℤ) (d : ℕ) (v : M) (f g : I) : pairModes hε c k M (i, d) v f g =
    VertexModule.act (R := R) (-i - 1) (pairField ε₁ ε₂ ε₃ hε c k d f g) v := rfl

/-- **The commutators of the fields `W_d`** on a module are those of the fields in a product of two degenerate fields,
if all numbers `λ - m`, `m = 0, 1, 2, …`, are units. -/
theorem hasProductCommutators_pairModes (hl : ∀ m : ℕ, IsUnit (kindExponent ε₁ ε₂ ε₃ c k - m)) :
    HasProductCommutators ε₁ (ε₃ : R) c (kindMass ε₂ ε₃ k : R) (1 + kindExponent ε₁ ε₂ ε₃ c k)
      (kindData k (kindShift ε₁ ε₃ k)) (pairModes hε c k M) := by
  refine hasProductCommutators_of_crossing (ε₂ := (ε₂ : R)) (isUnit_mass_mul_descPoch k hl) (fun a b _ f g i v => ?_) ?_
  · -- the leading term is the identity
    simp only [pairModes_apply, pairField_zero, map_smul, LinearMap.smul_apply, smul_smul]
    rw [Finset.sum_eq_single_of_mem g (Finset.mem_univ g) fun l _ hl => by rw [dl_ne hl, mul_zero, zero_smul],
      Finset.sum_eq_single_of_mem f (Finset.mem_univ f) fun l _ hl => by rw [dl_ne hl.symm, mul_zero, zero_smul],
      dl_self, dl_self]
  · refine (congrArg (IsInsertion _ _ _ _) ?_).mpr (isInsertion_miuraField ε₁ ε₂ ε₃ hε c k M)
    refine congrArg fieldOp (funext fun y => LinearMap.ext fun v => ?_)
    rw [← smul_pairField hε k hl, map_smul]
    rfl

/-- The commutator of `P₍₀₎` with the fields `W_d`: `[P₍₀₎, W_d(x)] = ε₂ ∂W_d(x)`. -/
theorem act_preStress_pairModes (i : ℤ) (d : ℕ) (v : M) (f g : I) :
    VertexModule.act (R := R) 0 (preStress (I := I) ε₁ (ε₃ : R) c) (pairModes hε c k M (i, d) v f g) =
      pairModes hε c k M (i, d) (VertexModule.act (R := R) 0 (preStress (I := I) ε₁ (ε₃ : R) c) v) f g +
        (ε₂ * ((i : R) + 1)) • pairModes hε c k M (i + 1, d) v f g := by
  rw [pairModes_apply, act_preStress_act, eps₂_eq hε, pairModes_apply, pairModes_apply,
    show -(i + 1) - 1 = -i - 1 - 1 by ring]
  push_cast
  module

end Module

variable {k} (hl : ∀ m : ℕ, IsUnit (kindExponent ε₁ ε₂ ε₃ c k - m))

attribute [local instance] VertexModule.adjoint

local notation "W" => MatW1Inf I R ε₁ (ε₃ : R) c

variable (c k) in
/-- The expansion on the vacuum: `W_d(x)|0⟩` contains no negative powers of `x`. -/
private theorem exists_hasExpansion_vac : ∃ Φ, HasRegularPart (1 + kindExponent ε₁ ε₂ ε₃ c k) 0 Φ ∧
    HasExpansion (1 + kindExponent ε₁ ε₂ ε₃ c k) 0 (fun d i => pairModes hε c k W (i, d) (vac (𝕜 := R))) Φ :=
  exists_hasExpansion _ fun d i hi => funext fun f => funext fun g => prod_vac_nonneg _ _ (by omega)

include hl in
/-- On the algebra itself every vector has an expansion. -/
theorem expansionSpace_pairModes : expansionSpace (1 + kindExponent ε₁ ε₂ ε₃ c k) 0 (pairModes hε c k W) = ⊤ := by
  refine eq_top_iff.mpr fun a _ => ?_
  have h1 : (vac (𝕜 := R) : W) ∈ expansionSpace (1 + kindExponent ε₁ ε₂ ε₃ c k) 0 (pairModes hε c k W) := by
    obtain ⟨Φ, -, h⟩ := exists_hasExpansion_vac hε c k
    exact ⟨Φ, h⟩
  have h2 := (hasProductCommutators_pairModes hε k hl).isSubmodule_expansionSpace (κ := 0) ε₃.isUnit (-1) a _ h1
  rwa [show VertexModule.act (R := R) (-1) a (vac (𝕜 := R) : W) = a from prod_vac_neg_one a] at h2

/-- **The kernel of the Miura operator** of the kind `k` in the vacuum module, for a level at which all numbers `λ - m`,
`m = 0, 1, 2, …`, are units: the matrix of kernels

`K^{fg}(x, x') = (x - x')^{-1-λ} ∑_{d ≥ 0} (x' - x)^d W_d^{fg}(x)`,   `W_d = t_d/((-e)^d λ(λ-1)⋯(λ-d+1))`.

`pairKernel hε hl v i j f g` is the coefficient of `x^{-1-λ+i} x'ʲ` in `K^{fg}(x, x')v`, expanded for `|x| > |x'|`. -/
def pairKernel : W →ₗ[R] ℤ → ℤ → I → I → W := expansionKernel (expansionSpace_pairModes hε hl)

/-- **The kernel on a vector.** For every vector `v` the product of `K^{fg}(x, x')v` and `(x - x')^{1+λ}` contains only
powers of `x` and `x'` that are bounded below, and its expansion at `x' = x` is `∑_d (x' - x)^d W_d^{fg}(x)v`. -/
theorem hasExpansion_pairKernel (v : W) (f g : I) : HasExpansion (1 + kindExponent ε₁ ε₂ ε₃ c k) 0
    (fun d i => VertexModule.act (R := R) (-i - 1) (pairField ε₁ ε₂ ε₃ hε c k d f g) v)
      fun i j => pairKernel hε hl v i j f g :=
  (hasExpansion_expansionKernel (expansionSpace_pairModes hε hl) v).map (LinearMap.proj g ∘ₗ LinearMap.proj f)

/-- On the vacuum the kernel contains no negative powers of `x'`. -/
theorem pairKernel_vac (i : ℤ) {j : ℤ} (hj : j < 0) (f g : I) :
    pairKernel hε hl (vac (𝕜 := R) : W) i j f g = 0 := by
  obtain ⟨Φ, h1, h2⟩ := exists_hasExpansion_vac hε c k
  rw [pairKernel, ← h2.eq_kernel, h1.right i j (by simpa using hj)]
  rfl

/-- **The commutators of the modes of weight one with the kernel**:
`[J^{ab}_n, K(x, x')] = xⁿ X^{ab} K(x, x') - K(x, x') X^{ab} x'ⁿ`. -/
theorem modeJ_pairKernel (a b : I) (n : ℤ) (v : W) (i j : ℤ) (f g : I) :
    modeJ ε₁ (ε₃ : R) c W a b n (pairKernel hε hl v i j f g) =
      pairKernel hε hl (modeJ ε₁ (ε₃ : R) c W a b n v) i j f g +
        (∑ l, kindData k (kindShift ε₁ ε₃ k) a b f l • pairKernel hε hl v (i - n) j l g -
          ∑ l, kindData k (kindShift ε₁ ε₃ k) a b l g • pairKernel hε hl v i (j - n) f l) :=
  (hasProductCommutators_pairModes hε k hl).modeJ_expansionKernel _ a b n v i j f g

/-- **Translations of the kernel**: `[P₍₀₎, K(x, x')] = ε₂ (∂ₓ + ∂ₓ') K(x, x')`. -/
theorem act_preStress_pairKernel (v : W) (i j : ℤ) (f g : I) :
    VertexModule.act (R := R) 0 (preStress (I := I) ε₁ (ε₃ : R) c) (pairKernel hε hl v i j f g) =
      pairKernel hε hl (VertexModule.act (R := R) 0 (preStress (I := I) ε₁ (ε₃ : R) c) v) i j f g +
        (ε₂ : R) • (((i : R) + 1 + -(1 + kindExponent ε₁ ε₂ ε₃ c k)) • pairKernel hε hl v (i + 1) j f g +
          ((j : R) + 1) • pairKernel hε hl v i (j + 1) f g) := by
  have h1 := ((hasExpansion_expansionKernel (expansionSpace_pairModes hε hl) v).of_translation
    (s := -(1 + kindExponent ε₁ ε₂ ε₃ c k)) (by ring)
    (A := onEntries I I (VertexModule.act (R := R) 0 (preStress (I := I) ε₁ (ε₃ : R) c))) (c := (ε₂ : R))
    fun d i => funext fun f => funext fun g => act_preStress_pairModes hε k i d v f g).eq_kernel
      (expansionSpace_pairModes hε hl)
  have h2 := congrFun (congrFun (congrFun (congrFun h1 i) j) f) g
  simp only [add_zero] at h2
  exact sub_eq_iff_eq_add.mp h2

/-- **The commutators of the operators `𝓔^{ab}`, `a ≠ b`, with the kernel**:

`[𝓔^{ab}, K] = -e (X^{ab} ∂ₓK + ∂ₓ'K X^{ab}) + ε₁ ∑_{m ≥ 0} ∑_h (x^m (J^{hb}_{-1-m} X^{ah} - J^{ah}_{-1-m} X^{hb}) K`
`  + x'^{-1-m} K (X^{ah} J^{hb}_m - X^{hb} J^{ah}_m))`. -/
theorem chargeOp_pairKernel {a b : I} (hab : a ≠ b) (v : W) (i j : ℤ) : ∀ᶠ K : ℕ in atTop, ∀ f g,
    chargeOp ε₁ (ε₃ : R) c W a b (pairKernel hε hl v i j f g) =
      pairKernel hε hl (chargeOp ε₁ (ε₃ : R) c W a b v) i j f g -
        (kindMass ε₂ ε₃ k : R) • (((i : R) + 1 + -(1 + kindExponent ε₁ ε₂ ε₃ c k)) •
          ∑ l, kindData k (kindShift ε₁ ε₃ k) a b f l • pairKernel hε hl v (i + 1) j l g +
            ((j : R) + 1 + 0) • ∑ l, kindData k (kindShift ε₁ ε₃ k) a b l g • pairKernel hε hl v i (j + 1) f l) +
        ε₁ • ∑ m ∈ range K, ∑ t, ((modeJ ε₁ (ε₃ : R) c W t b (-1 - m)
              (∑ l, kindData k (kindShift ε₁ ε₃ k) a t f l • pairKernel hε hl v (i - m) j l g) -
            ∑ l, kindData k (kindShift ε₁ ε₃ k) t b l g •
              pairKernel hε hl (modeJ ε₁ (ε₃ : R) c W a t m v) i (j + 1 + m) f l) -
          (modeJ ε₁ (ε₃ : R) c W a t (-1 - m)
              (∑ l, kindData k (kindShift ε₁ ε₃ k) t b f l • pairKernel hε hl v (i - m) j l g) -
            ∑ l, kindData k (kindShift ε₁ ε₃ k) a t l g •
              pairKernel hε hl (modeJ ε₁ (ε₃ : R) c W t b m v) i (j + 1 + m) f l)) :=
  (hasProductCommutators_pairModes hε k hl).chargeOp_expansionKernel (expansionSpace_pairModes hε hl) (by ring) hab v
    i j

end Kinds

end RectangularW
