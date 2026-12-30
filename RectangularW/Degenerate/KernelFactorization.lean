module

public import RectangularW.Degenerate.Lines
public import VertexAlgebraTools.Series.KernelExpansions
public import VertexAlgebraTools.Modules.ModulesFromOperators

import RectangularW.Degenerate.MiuraInsertions
import VertexAlgebraTools.Modules.ModesOfProducts
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Kernels as products of two lines that end on the surface

Let `P` and `P'` be modules of `W_{1+∞}` with matrix coefficients and at least two matrix indices, and let
`K^{fg}(x, x')` be a matrix of operators from `P` to `P'` that depend on two points, a series in the powers
`x^{s+i} x'^{κ+j}`. Suppose that its commutators are those of a product `φ_f(x) χ_g(x')` of a line that ends from the
left and a line that ends from the right, with the matrices `X^{ab}` and the mass `e` (`IsLinePairKernel`):

`[J^{ab}_n, K] = xⁿ X^{ab} K - K X^{ab} x'ⁿ`,   `[P₍₀₎, K] = ε₂ (∂ₓ + ∂ₓ') K`,

`[𝓔^{ab}, K] = -e (X^{ab} ∂ₓK + ∂ₓ'K X^{ab}) + ε₁ ∑_{m ≥ 0} ∑_h (x^m (J^{hb}_{-1-m} X^{ah} - J^{ah}_{-1-m} X^{hb}) K`
`    + x'^{-1-m} K (X^{ah} J^{hb}_m - X^{hb} J^{ah}_m))`   for `a ≠ b`.

**Theorem** (`IsLinePairKernel.exists_module`). Let `ε₃` be invertible, and let the matrices `X^{ab}` satisfy
`[X^{ab}, X^{pq}] = δ_aq X^{pb} - δ_pb X^{aq}`. Let `N` be the space that the columns of the kernel span, the functions
`(f, i) ↦ K^{fg}_{ij}v` with `v ∈ P`. Then `N` is a module of `W_{1+∞}`, and `K^{fg}(x, x') = φ_f(x) χ_g(x')` with the
two fields `φ : N → P'` and `χ : P → N` that belong to this factorization (`factorLeft`, `factorRight`). The field `χ`
has the commutators of a line that ends from the right with `J^{ab}_n` and `𝓔^{ab}` (`HasRightEndCommutators`). On `N`
there is an operator `D` with `[D, a₍ₙ₎] = (P₍₀₎a)₍ₙ₎` for all vectors `a` of the algebra, and
`D χ(x') = χ(x') P₍₀₎ + ε₂ ∂χ(x')`. If `P₍₀₎ = D` on `N`, then `φ` is a line that ends from the left, and `χ` is a line
that ends from the right.

The difference `P₍₀₎ - D` commutes with the algebra. For the kernel of the Miura operator it vanishes, see
`RectangularW.Degenerate.PairExistence`.

*Proof.* The fields `φ_f(x)` separate the vectors of `N`. So the action of the algebra on `N` is determined by the
condition that the `φ_f(x)` commute with the fields of the algebra up to poles at `z = x`: every vector of the algebra
has at most one partner, a field on `N` (`VertexAlgebraTools.Modules.ModulesFromOperators`). The formula
`φ(x) J^{ab}_n = J^{ab}_n φ(x) - xⁿ X^{ab} φ(x)` defines the operators `J^{ab}_n` on `N`; the space `N` is stable, by
the commutator of the kernel with `J^{ab}_n`. They are the partners of the generators of weight one. In the same way

`φ(x) U^{ab} = (u₁^{ab})₍₀₎ φ(x) + e X^{ab} ∂φ(x) - ε₁ ∑_h X^{ah} :J^{hb}(x)φ(x):`   for `a ≠ b`

defines operators `U^{ab}` on `N`. The right side contains the derivative of `φ` and normally ordered products with
fields that have partners. So the commutator with `U^{ab}` maps partners to partners: if `A` is the partner of a vector
`a`, then `[U^{ab}, A]` is the partner of `u₁^{ab}₍₀₎a`. The modes `J^{ab}_n` and the derivations `(u₁^{ab})₍₀₎`,
`a ≠ b`, generate the algebra from the vacuum. Therefore every vector has a partner, and `N` is a module. The operator
`U^{ab}` is the zero mode of `u₁^{ab}` on `N`, because both are equal to `[J^{aa}_0, U^{ab}]`: for the zero mode this
follows from `[(u₁^{ab})₍₀₎, J^{aa}_0] = [U^{ab}, J^{aa}_0]`, and for `U^{ab}` from the commutators of the matrices
`X^{ab}`. The operator `D` is defined by `φ(x) D = P₍₀₎ φ(x) - ε₂ ∂φ(x)`.

Two further statements hold for all lines and not only for those of a factorization. The conditions for a line that
ends from the left can be written with the zero modes `(u₁^{ab})₍₀₎` instead of the operators `𝓔^{ab}`
(`isInsertion_leftEnd_iff_zeroMode`). Let `ε₃` be invertible, let `χ` be a line from `P` to `N` that ends from the
right, and let `S` be a submodule of `N`. Then the vectors `v` for which all coefficients of the series `χ(x)v` are in
`S` form a submodule of `P` (`HasRightEndCommutators.isSubmodule_iInf_comap`).
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra Filter MatW1Inf
open Finset (range)

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I]
  {ε₁ ε₂ ε₃ c e s κ : R} {F : Type*} [Fintype F] {X : I → I → Matrix F F R}

/-! ### Lines that end from the left, in terms of the zero modes -/

/-- **The conditions for a line that ends from the left, in terms of the zero modes** `(u₁^{ab})₍₀₎`, `a ≠ b`. The
condition for `𝓔^{ab}` can be replaced by

`[(u₁^{ab})₍₀₎, φ(x)] = -e X^{ab} ∂φ(x) + ε₁ ∑_h X^{ah} :J^{hb}(x)φ(x):`,

with the normally ordered product `:J(x)φ(x): = ∑_{m ≥ 0} (x^m J_{-1-m} φ(x) + x^{-1-m} φ(x) J_m)`. -/
theorem isInsertion_leftEnd_iff_zeroMode {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [VertexModule R (MatW1Inf I R ε₁ ε₃ c) M] [VertexModule R (MatW1Inf I R ε₁ ε₃ c) N] {φ : F × ℤ → M →ₗ[R] N} :
    IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c M) (modeOperators ε₁ ε₃ c N)
      (leftEnd ε₂ e s X) (fieldOp φ) ↔
      (∀ (a b : I) (n : ℤ) (f : F) (i : ℤ) (v : M), modeJ ε₁ ε₃ c N a b n (φ (f, i) v) =
        φ (f, i) (modeJ ε₁ ε₃ c M a b n v) + ∑ g, X a b f g • φ (g, i - n) v) ∧
      (∀ (f : F) (i : ℤ) (v : M), VertexModule.act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) (φ (f, i) v) =
        φ (f, i) (VertexModule.act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) v) +
          (ε₂ * ((i : R) + 1 + s)) • φ (f, i + 1) v) ∧
      ∀ (a b : I), a ≠ b → ∀ (f : F) (i : ℤ) (v : M), ∀ᶠ k : ℕ in atTop,
        VertexModule.act (R := R) 0 (gen ε₁ ε₃ c 1 a b) (φ (f, i) v) =
          φ (f, i) (VertexModule.act (R := R) 0 (gen ε₁ ε₃ c 1 a b) v) -
            (e * ((i : R) + 1 + s)) • ∑ g, X a b f g • φ (g, i + 1) v + ε₁ • ∑ m ∈ range k, ∑ h,
              (modeJ ε₁ ε₃ c N h b (-1 - m) (∑ g, X a h f g • φ (g, i - m) v) +
                ∑ g, X a h f g • φ (g, i + 1 + m) (modeJ ε₁ ε₃ c M h b m v)) := by
  rw [isInsertion_iff_zeroMode rfl]
  have e1 : ∀ (i : ℤ) (m : ℕ), i - (-1 - (m : ℤ)) = i + 1 + m := fun i m => by ring
  simp only [leftEnd, Prod.forall, fieldOp_single, one_smul, Finsupp.linearCombination_single, map_sum,
    LinearMap.sum_apply, LinearMap.smul_apply, Pi.zero_apply, LinearMap.zero_apply, map_zero, sub_zero, map_smul,
    add_zero, e1]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun a => forall_congr' fun b => forall_congr' fun _ =>
    forall_congr' fun f => forall_congr' fun i => forall_congr' fun v => ?_))
  rw [sub_eq_add_neg, ← neg_smul, Finset.smul_sum]
  simp only [smul_smul]

/-! ### Fields between a space and a module -/

section Fields

variable {N P' : Type*} [AddCommGroup N] [Module R N] [AddCommGroup P'] [Module R P']
  [VertexModule R (MatW1Inf I R ε₁ ε₃ c) P'] {φ : F × ℤ → N →ₗ[R] P'}

/-- **Partners of the generators of weight one.** Let the fields `Jᵃᵇ(z)` on `N` have the commutators
`J^{ab}_n φ(x) - φ(x) Jᵃᵇ_n = xⁿ X^{ab} φ(x)` with a column of fields `φ_f(x)`. Then they are partners of the
generators. -/
private theorem isPartner_current {J : VField R N} {a b : I} (hJ : ∀ (n : ℤ) (f : F) (i : ℤ) (t : N),
    φ (f, i) (J.mode n t) = modeJ ε₁ ε₃ c P' a b n (φ (f, i) t) - ∑ l, X a b f l • φ (l, i - n) t) :
    IsPartner φ (gen ε₁ ε₃ c 0 a b) J := fun f =>
  .of_commutators (N := 1) (χ := fun _ i => ∑ l, X a b f l • φ (l, i)) fun n i t => by
    rw [hJ, Finset.sum_range_one, genChoose_zero_right, one_smul, Nat.cast_zero, add_zero, LinearMap.sum_apply]
    exact sub_sub_cancel _ _

variable (ε₁ ε₃ c e s X) in
/-- The commutator `(u₁^{ab})₍₀₎ φ(x) - φ(x) U^{ab}` for a line that ends from the left:
`-e X^{ab} ∂φ(x) + ε₁ ∑_h X^{ah} :J^{hb}(x)φ(x):`, where `φ(x)` belongs to the powers `x^{s+i}`. -/
private def zeroModeTerm (hφ : ∀ f, IsLowerBounded fun i => φ (f, i)) (J : I → I → VField R N) (a b : I) (f : F)
    (i : ℤ) : N →ₗ[R] P' :=
  ∑ l, (-(e * X a b f l)) • ((i : R) + 1 + s) • φ (l, i + 1) +
    ε₁ • ∑ h, ∑ l, X a h f l • seriesProd (-1) (moduleField P' (gen ε₁ ε₃ c 0 h b)) (J h b) (hφ l) i

variable (hφ : ∀ f, IsLowerBounded fun i => φ (f, i)) (J : I → I → VField R N)

/-- The value of `zeroModeTerm` on a vector, with a finite sum. -/
private theorem eventually_zeroModeTerm (a b : I) (i : ℤ) (t : N) : ∀ᶠ k : ℕ in atTop, ∀ f,
    zeroModeTerm ε₁ ε₃ c e s X hφ J a b f i t = -((e * ((i : R) + 1 + s)) • ∑ l, X a b f l • φ (l, i + 1) t) +
      ε₁ • ∑ m ∈ range k, ∑ h, (modeJ ε₁ ε₃ c P' h b (-1 - m) (∑ l, X a h f l • φ (l, i - m) t) +
        ∑ l, X a h f l • φ (l, i + 1 + m) ((J h b).mode m t)) := by
  filter_upwards [eventually_all.mpr fun h : I => eventually_all.mpr fun l : F =>
    eventually_seriesProd_neg_one (moduleField P' (gen ε₁ ε₃ c 0 h b)) (J h b) (hφ l) i t] with k hk f
  simp only [zeroModeTerm, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, hk]
  refine congrArg₂ _ ?_ (congrArg _ ?_)
  · rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => by module
  · rw [Finset.sum_comm (s := range k)]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [Finset.smul_sum, map_sum, map_smul, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by rw [smul_add]; rfl

variable {hφ J}

/-- The commutator `zeroModeTerm` satisfies the same relation with the partners as the field `φ`. -/
private theorem locallyIntertwines_zeroModeTerm (hφ' : IsSeparating φ)
    (hJ : ∀ a b, IsPartner φ (gen ε₁ ε₃ c 0 a b) (J a b)) {x : MatW1Inf I R ε₁ ε₃ c} {A : VField R N}
    (hA : IsPartner φ x A) (a b : I) (f : F) :
    LocallyIntertwines (moduleField P' x) A (zeroModeTerm ε₁ ε₃ c e s X hφ'.bounded J a b f) := by
  -- the derivative
  have b1 (l : F) := ((hφ'.bounded l).deriv_power s).smul (-(e * X a b f l))
  have h1 (l : F) := ((hA l).deriv_power (hφ'.bounded l) s).smul (-(e * X a b f l))
  -- the normally ordered products
  have b2 (h : I) (l : F) := (isLowerBounded_seriesProd (-1) (moduleField P' (gen ε₁ ε₃ c 0 h b)) (J h b)
    (hφ'.bounded l)).smul (X a h f l)
  have h2 (h : I) (l : F) := (hA.normal hφ' (hJ h b) (-1) l).smul (X a h f l)
  have b3 (h : I) := IsLowerBounded.sum Finset.univ (b2 h)
  have h3 (h : I) := LocallyIntertwines.sum Finset.univ (b2 h) (h2 h)
  exact (LocallyIntertwines.sum Finset.univ b1 h1).add (.sum Finset.univ b1)
    ((IsLowerBounded.sum Finset.univ b3).smul ε₁) ((LocallyIntertwines.sum Finset.univ b3 h3).smul ε₁)

/-- **The derivation by the zero mode of `u₁^{ab}`.** Let `U` be an operator on `N` such that
`(u₁^{ab})₍₀₎ φ(x) - φ(x) U` is the commutator `zeroModeTerm`. If `A` is a partner of a vector `x`, then `[U, A]` is a
partner of `u₁^{ab}₍₀₎x`. -/
private theorem isPartner_zeroMode (hφ' : IsSeparating φ) (hJ : ∀ a b, IsPartner φ (gen ε₁ ε₃ c 0 a b) (J a b))
    {a b : I} {U : Module.End R N}
    (hU : ∀ f i t, φ (f, i) (U t) = VertexModule.act (R := R) 0 (gen ε₁ ε₃ c 1 a b) (φ (f, i) t) -
      zeroModeTerm ε₁ ε₃ c e s X hφ'.bounded J a b f i t) {x : MatW1Inf I R ε₁ ε₃ c} {A : VField R N}
    (hA : IsPartner φ x A) : IsPartner φ (prod (𝕜 := R) 0 (gen ε₁ ε₃ c 1 a b) x) (commField U A) := by
  refine hA.derivation_zeroMode hφ'.bounded (gen ε₁ ε₃ c 1 a b) fun f => ?_
  have h2 := locallyIntertwines_zeroModeTerm (e := e) (s := s) (X := X) hφ' hJ hA a b f
  rwa [show zeroModeTerm ε₁ ε₃ c e s X hφ'.bounded J a b f = fun i =>
    VertexModule.act (R := R) 0 (gen ε₁ ε₃ c 1 a b) ∘ₗ φ (f, i) - φ (f, i) ∘ₗ U from funext fun i =>
      LinearMap.ext fun t => by
        rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, hU, sub_sub_cancel]] at h2

omit [Fintype F] in
/-- **The derivation by the operator `P₍₀₎`.** Let `D` be an operator on `N` with
`φ(x) D = P₍₀₎ φ(x) - ε₂ ∂φ(x)`. If `A` is a partner of a vector `x`, then `[D, A]` is a partner of `P₍₀₎x`. -/
private theorem isPartner_translation (hφ' : IsSeparating φ) {D : Module.End R N}
    (hD : ∀ f i t, φ (f, i) (D t) = VertexModule.act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) (φ (f, i) t) -
      (ε₂ * ((i : R) + 1 + s)) • φ (f, i + 1) t) {x : MatW1Inf I R ε₁ ε₃ c} {A : VField R N} (hA : IsPartner φ x A) :
    IsPartner φ (prod (𝕜 := R) 0 (preStress (I := I) ε₁ ε₃ c) x) (commField D A) := by
  refine hA.derivation_zeroMode hφ'.bounded (preStress (I := I) ε₁ ε₃ c) fun f => ?_
  have h2 := ((hA f).deriv_power (hφ'.bounded f) s).smul ε₂
  rwa [show (fun i : ℤ => ε₂ • ((i : R) + 1 + s) • φ (f, i + 1)) = fun i =>
    VertexModule.act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) ∘ₗ φ (f, i) - φ (f, i) ∘ₗ D from funext fun i =>
      LinearMap.ext fun t => by
        rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, hD, sub_sub_cancel, smul_smul]
        rfl] at h2

attribute [local instance] VertexModule.adjoint in
/-- **Every vector has a partner**, if the generators of weight one have partners, and if there are operators `U^{ab}`,
`a ≠ b`, on `N` for which `(u₁^{ab})₍₀₎ φ(x) - φ(x) U^{ab}` is the commutator `zeroModeTerm`. -/
private theorem exists_partner (hε₃ : IsUnit ε₃) (hφ' : IsSeparating φ)
    (hJ : ∀ a b, IsPartner φ (gen ε₁ ε₃ c 0 a b) (J a b)) {U : I → I → Module.End R N}
    (hU : ∀ a b, a ≠ b → ∀ f i t, φ (f, i) (U a b t) = VertexModule.act (R := R) 0 (gen ε₁ ε₃ c 1 a b) (φ (f, i) t) -
      zeroModeTerm ε₁ ε₃ c e s X hφ'.bounded J a b f i t) (x : MatW1Inf I R ε₁ ε₃ c) : ∃ A, IsPartner φ x A := by
  have h1 : VertexModule.IsSubmodule R (MatW1Inf I R ε₁ ε₃ c) (partnerSpace (V := MatW1Inf I R ε₁ ε₃ c) hφ') :=
    isSubmodule_of_low hε₃ (fun a b n x hx => prod_mem_partnerSpace hφ' n ⟨_, hJ a b⟩ hx) fun a b hab x ⟨_, hA⟩ =>
      ⟨_, isPartner_zeroMode hφ' hJ (hU a b hab) hA⟩
  have h2 := h1 (-1) x _ (vac_mem_partnerSpace hφ')
  rwa [show VertexModule.act (R := R) (-1) x (vac (𝕜 := R) : MatW1Inf I R ε₁ ε₃ c) = x from prod_vac_neg_one x] at h2

end Fields

/-! ### The covariance of the commutator with the zero modes -/

section Covariance

omit [Algebra ℚ R] in
/-- The product of a constant matrix and a column of vectors. -/
private def colMul {V : Type*} [AddCommGroup V] [Module R V] (Y : Matrix F F R) (y : F → V) (f : F) : V :=
  ∑ l, Y f l • y l

omit [Algebra ℚ R] in
/-- The product with a constant matrix commutes with linear maps. -/
private theorem map_colMul {V V' : Type*} [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V']
    (A : V →ₗ[R] V') (Y : Matrix F F R) (y : F → V) (f : F) : A (colMul Y y f) = colMul Y (fun l => A (y l)) f := by
  simp only [colMul, map_sum, map_smul]

omit [Algebra ℚ R] in
/-- The product with a constant matrix is additive. -/
private theorem colMul_add {V : Type*} [AddCommGroup V] [Module R V] (Y : Matrix F F R) (y z : F → V) (f : F) :
    colMul Y (fun l => y l + z l) f = colMul Y y f + colMul Y z f := by
  simp only [colMul, smul_add, Finset.sum_add_distrib]

omit [Algebra ℚ R] in
/-- The product with a constant matrix commutes with multiples. -/
private theorem colMul_smul {V : Type*} [AddCommGroup V] [Module R V] (Y : Matrix F F R) (r : R) (y : F → V) (f : F) :
    colMul Y (fun l => r • y l) f = r • colMul Y y f := by
  simp only [colMul, Finset.smul_sum, smul_comm r]

omit [Algebra ℚ R] in
/-- The product with a constant matrix commutes with finite sums. -/
private theorem colMul_sum {V S : Type*} [AddCommGroup V] [Module R V] (T : Finset S) (Y : Matrix F F R)
    (y : S → F → V) (f : F) : colMul Y (fun l => ∑ h ∈ T, y h l) f = ∑ h ∈ T, colMul Y (y h) f := by
  simp only [colMul, Finset.smul_sum]
  exact Finset.sum_comm

variable (hX : ∀ a b p q, X a b * X p q - X p q * X a b = dl R a q • X p b - dl R p b • X a q)

omit [Algebra ℚ R] [Fintype I] [Nontrivial I] in
include hX in
/-- The product of the matrices `X^{ah}` and `X^{aa}` in the two orders. -/
private theorem colMul_colMul {V : Type*} [AddCommGroup V] [Module R V] (a h : I) (y : F → V) (f : F) :
    colMul (X a h) (colMul (X a a) y) f = colMul (X a a) (colMul (X a h) y) f + colMul (X a h) y f -
      dl R a h • colMul (X a a) y f := by
  have e (Y Z : Matrix F F R) : colMul Y (colMul Z y) f = colMul (Y * Z) y f := by
    simp only [colMul, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm
  have h1 := congrArg (fun Y => colMul Y y f) (hX a h a a)
  simp only [dl_self, one_smul] at h1
  have h2 (Y Z : Matrix F F R) : colMul (Y - Z) y f = colMul Y y f - colMul Z y f := by
    simp only [colMul, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]
  have h3 (r : R) (Z : Matrix F F R) : colMul (r • Z) y f = r • colMul Z y f := by
    simp only [colMul, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  rw [h2, h2, h3] at h1
  rw [e, e]
  linear_combination (norm := module) h1

variable {N P' : Type*} [AddCommGroup N] [Module R N] [AddCommGroup P'] [Module R P']
  [VertexModule R (MatW1Inf I R ε₁ ε₃ c) N] [VertexModule R (MatW1Inf I R ε₁ ε₃ c) P'] {φ : F × ℤ → N →ₗ[R] P'}

/-- The commutator of `J^{aa}_0` with the modes of an entry of the column `b ≠ a`. -/
private theorem modeJ_zero_modeJ {a b : I} (hab : a ≠ b) (h : I) (n : ℤ) (y : N) :
    modeJ ε₁ ε₃ c N a a 0 (modeJ ε₁ ε₃ c N h b n y) = modeJ ε₁ ε₃ c N h b n (modeJ ε₁ ε₃ c N a a 0 y) +
      dl R h a • modeJ ε₁ ε₃ c N a b n y := by
  rw [modeJ_modeJ, dl_ne hab, zero_add]
  simp

/-- The commutator of `J^{aa}_0` with the zero mode of `u₁^{ab}`, `a ≠ b`: `[J^{aa}_0, (u₁^{ab})₍₀₎] = (u₁^{ab})₍₀₎`. -/
private theorem modeJ_zero_act_zero {a b : I} (hab : a ≠ b) (y : N) :
    modeJ ε₁ ε₃ c N a a 0 (VertexModule.act (R := R) 0 (gen ε₁ ε₃ c 1 a b) y) =
      VertexModule.act (R := R) 0 (gen ε₁ ε₃ c 1 a b) (modeJ ε₁ ε₃ c N a a 0 y) +
        VertexModule.act (R := R) 0 (gen ε₁ ε₃ c 1 a b) y := by
  have h := act_prod_zero (R := R) (gen ε₁ ε₃ c 0 a a) (gen ε₁ ε₃ c 1 a b) 0 y
  rw [gen_matrixOPE.one_zero, dl_self, dl_ne hab, one_smul, zero_smul, sub_zero] at h
  exact sub_eq_iff_eq_add'.mp h.symm

include hX in
/-- The covariance of the sum `∑_h X^{ah} J^{hb}_n y`, for a column of vectors `y` on which `J^{aa}_0` acts by the
matrix `X^{aa}`, up to the vectors `z`. -/
private theorem modeJ_sum_modeJ {a b : I} (hab : a ≠ b) (n : ℤ) {y z : F → P'}
    (hy : ∀ l, modeJ ε₁ ε₃ c P' a a 0 (y l) = z l + colMul (X a a) y l) (f : F) :
    modeJ ε₁ ε₃ c P' a a 0 (∑ h, modeJ ε₁ ε₃ c P' h b n (colMul (X a h) y f)) =
      ∑ h, modeJ ε₁ ε₃ c P' h b n (colMul (X a h) z f) + ∑ h, modeJ ε₁ ε₃ c P' h b n (colMul (X a h) y f) +
        colMul (X a a) (fun l => ∑ h, modeJ ε₁ ε₃ c P' h b n (colMul (X a h) y l)) f := by
  have h1 (h : I) : modeJ ε₁ ε₃ c P' a a 0 (modeJ ε₁ ε₃ c P' h b n (colMul (X a h) y f)) =
      modeJ ε₁ ε₃ c P' h b n (colMul (X a h) z f) + modeJ ε₁ ε₃ c P' h b n (colMul (X a h) y f) +
        colMul (X a a) (fun l => modeJ ε₁ ε₃ c P' h b n (colMul (X a h) y l)) f +
          (dl R h a • modeJ ε₁ ε₃ c P' a b n (colMul (X a h) y f) -
            dl R a h • modeJ ε₁ ε₃ c P' h b n (colMul (X a a) y f)) := by
    rw [modeJ_zero_modeJ hab, map_colMul, funext hy, colMul_add, colMul_colMul hX, ← map_colMul, map_add, map_sub,
      map_add, map_smul]
    abel
  rw [map_sum, Finset.sum_congr rfl fun h _ => h1 h, colMul_sum]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_dl_smul, sum_dl_smul', sub_self, add_zero]

include hX in
/-- The covariance of the sum `∑_h X^{ah} y_h`, for columns of vectors `y_h` that transform under `J^{aa}_0` as the
columns `φ(x) J^{hb}_m`, up to the vectors `z_h`. -/
private theorem modeJ_sum_colMul {a : I} {y z : I → F → P'} (hy : ∀ h l, modeJ ε₁ ε₃ c P' a a 0 (y h l) =
      z h l + dl R h a • y a l + colMul (X a a) (y h) l) (f : F) :
    modeJ ε₁ ε₃ c P' a a 0 (∑ h, colMul (X a h) (y h) f) =
      ∑ h, colMul (X a h) (z h) f + ∑ h, colMul (X a h) (y h) f +
        colMul (X a a) (fun l => ∑ h, colMul (X a h) (y h) l) f := by
  have h1 (h : I) : modeJ ε₁ ε₃ c P' a a 0 (colMul (X a h) (y h) f) = colMul (X a h) (z h) f +
      colMul (X a h) (y h) f + colMul (X a a) (colMul (X a h) (y h)) f +
        (dl R h a • colMul (X a h) (y a) f - dl R a h • colMul (X a a) (y h) f) := by
    rw [map_colMul, funext (hy h), colMul_add, colMul_add, colMul_smul, colMul_colMul hX]
    abel
  rw [map_sum, Finset.sum_congr rfl fun h _ => h1 h, colMul_sum]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_dl_smul, sum_dl_smul', sub_self, add_zero]

variable (hφ : ∀ f, IsLowerBounded fun i => φ (f, i))
  (hJ : ∀ (a b : I) (n : ℤ) (f : F) (i : ℤ) (t : N), modeJ ε₁ ε₃ c P' a b n (φ (f, i) t) =
    φ (f, i) (modeJ ε₁ ε₃ c N a b n t) + ∑ l, X a b f l • φ (l, i - n) t)
include hX hJ

/-- **Covariance.** Let `φ_f(x)` have the commutators of a line that ends from the left with the modes of weight one.
The commutator `zeroModeTerm` of `φ` for the pair `(a, b)`, `a ≠ b`, transforms under `J^{aa}_0` as `u₁^{ab}` and `φ`
together. -/
private theorem modeJ_zeroModeTerm {a b : I} (hab : a ≠ b) (f : F) (i : ℤ)
    (t : N) : letI Z := zeroModeTerm ε₁ ε₃ c e s X hφ (fun a b => moduleField N (gen ε₁ ε₃ c 0 a b)) a b
    modeJ ε₁ ε₃ c P' a a 0 (Z f i t) = Z f i (modeJ ε₁ ε₃ c N a a 0 t) + Z f i t + ∑ l, X a a f l • Z l i t := by
  have hJ₀ (l : F) (i : ℤ) (t : N) : modeJ ε₁ ε₃ c P' a a 0 (φ (l, i) t) = φ (l, i) (modeJ ε₁ ε₃ c N a a 0 t) +
      colMul (X a a) (fun l => φ (l, i) t) l := by rw [hJ, sub_zero]; rfl
  obtain ⟨k, h1, h2⟩ := ((eventually_zeroModeTerm (ε₁ := ε₁) (ε₃ := ε₃) (c := c) (e := e) (s := s) (X := X) hφ
    (fun a b => moduleField N (gen ε₁ ε₃ c 0 a b)) a b i t).and (eventually_zeroModeTerm (ε₁ := ε₁) (ε₃ := ε₃) (c := c)
      (e := e) (s := s) (X := X) hφ (fun a b => moduleField N (gen ε₁ ε₃ c 0 a b)) a b i
        (modeJ ε₁ ε₃ c N a a 0 t))).exists
  -- the values of the commutator
  let E : R := -(e * ((i : R) + 1 + s))
  let S (t : N) (m : ℕ) (f : F) : P' :=
    ∑ h, modeJ ε₁ ε₃ c P' h b (-1 - m) (colMul (X a h) (fun l => φ (l, i - m) t) f) +
      ∑ h, colMul (X a h) (fun l => φ (l, i + 1 + m) (modeJ ε₁ ε₃ c N h b m t)) f
  have h3 (f : F) := (h1 f).trans (show _ = E • colMul (X a b) (fun l => φ (l, i + 1) t) f +
    ε₁ • ∑ m ∈ range k, S t m f by simp only [E, S, neg_smul, ← Finset.sum_add_distrib]; rfl)
  have h4 := (h2 f).trans (show _ = E • colMul (X a b) (fun l => φ (l, i + 1) (modeJ ε₁ ε₃ c N a a 0 t)) f +
    ε₁ • ∑ m ∈ range k, S (modeJ ε₁ ε₃ c N a a 0 t) m f by
      simp only [E, S, neg_smul, ← Finset.sum_add_distrib]; rfl)
  -- the covariance of every term
  have h5 (m : ℕ) : modeJ ε₁ ε₃ c P' a a 0 (S t m f) =
      S (modeJ ε₁ ε₃ c N a a 0 t) m f + S t m f + colMul (X a a) (S t m) f := by
    simp only [S]
    rw [map_add, modeJ_sum_modeJ hX hab (-1 - m) (fun l => hJ₀ l _ _) f,
      modeJ_sum_colMul hX (z := fun h l => φ (l, i + 1 + m) (modeJ ε₁ ε₃ c N h b m (modeJ ε₁ ε₃ c N a a 0 t)))
        (fun h l => by rw [hJ₀, modeJ_zero_modeJ hab, map_add, map_smul]) f, colMul_add]
    abel
  have h6 : modeJ ε₁ ε₃ c P' a a 0 (colMul (X a b) (fun l => φ (l, i + 1) t) f) =
      colMul (X a b) (fun l => φ (l, i + 1) (modeJ ε₁ ε₃ c N a a 0 t)) f + colMul (X a b) (fun l => φ (l, i + 1) t) f +
        colMul (X a a) (colMul (X a b) fun l => φ (l, i + 1) t) f := by
    rw [map_colMul, funext fun l => hJ₀ l (i + 1) t, colMul_add, colMul_colMul hX, dl_ne hab, zero_smul, sub_zero]
    abel
  refine ((congrArg _ (h3 f)).trans ?_).trans (congrArg₂ _ (congrArg₂ _ h4.symm (h3 f).symm)
    (congrArg (fun z => colMul (X a a) z f) (funext h3)).symm)
  rw [map_add, map_smul, map_smul, map_sum, h6, Finset.sum_congr rfl fun m _ => h5 m, colMul_add, colMul_smul,
    colMul_smul, colMul_sum]
  simp only [Finset.sum_add_distrib]
  module

omit hφ in
/-- **The zero mode of `u₁^{ab}` on `N`.** Let the fields `φ_f(x)` separate the vectors of `N` and have the commutators
of a line that ends from the left with the modes of weight one. For `a ≠ b` let `U` be an operator on `N` such that
`(u₁^{ab})₍₀₎ φ(x) - φ(x) U` is the commutator `zeroModeTerm`, and such that `[U, J^{aa}_0]` is the zero mode of
`u₁^{ab}₍₀₎u₀^{aa}` on `N`. Then `U` is the zero mode of `u₁^{ab}`. Both operators are equal to `[J^{aa}_0, U]`. -/
private theorem act_zero_eq_zeroMode (hφ : IsSeparating φ) {a b : I} (hab : a ≠ b) {U : Module.End R N}
    (hU : ∀ f i t, φ (f, i) (U t) = VertexModule.act (R := R) 0 (gen ε₁ ε₃ c 1 a b) (φ (f, i) t) -
      zeroModeTerm ε₁ ε₃ c e s X hφ.bounded (fun a b => moduleField N (gen ε₁ ε₃ c 0 a b)) a b f i t)
    (hU' : ∀ t, VertexModule.act (R := R) 0 (prod (𝕜 := R) 0 (gen ε₁ ε₃ c 1 a b) (gen ε₁ ε₃ c 0 a a)) t =
      U (modeJ ε₁ ε₃ c N a a 0 t) - modeJ ε₁ ε₃ c N a a 0 (U t)) (t : N) :
    VertexModule.act (R := R) 0 (gen ε₁ ε₃ c 1 a b) t = U t := by
  have h1 : VertexModule.act (R := R) 0 (gen ε₁ ε₃ c 1 a b) t =
      modeJ ε₁ ε₃ c N a a 0 (U t) - U (modeJ ε₁ ε₃ c N a a 0 t) := by
    rw [← neg_sub (U _), ← hU', act_prod_zero]
    exact (add_sub_cancel_left _ _).symm.trans ((congrArg (· - _) (modeJ_zero_act_zero hab t).symm).trans
      (neg_sub _ _).symm)
  rw [h1]
  refine hφ.ext fun ⟨f, i⟩ => ?_
  have h2 (y : N) : φ (f, i) (modeJ ε₁ ε₃ c N a a 0 y) = modeJ ε₁ ε₃ c P' a a 0 (φ (f, i) y) -
      ∑ l, X a a f l • φ (l, i) y := by rw [hJ, sub_zero, add_sub_cancel_right]
  rw [map_sub, h2, hU, map_sub, modeJ_zero_act_zero hab, modeJ_zeroModeTerm hX hφ.bounded hJ hab, hU, h2, map_sub,
    map_sum]
  simp only [hU, map_smul, smul_sub, Finset.sum_sub_distrib]
  abel

end Covariance

/-! ### Lines that end from the right, without the condition for translations -/

section RightEnd

variable {P N : Type*} [AddCommGroup P] [Module R P] [AddCommGroup N] [Module R N]
  [VertexModule R (MatW1Inf I R ε₁ ε₃ c) P] [VertexModule R (MatW1Inf I R ε₁ ε₃ c) N]

variable (ε₁ ε₃ c e s X) in
/-- **The commutators of a line that ends from the right with the operators `J^{ab}_n` and `𝓔^{ab}`**, for a row of
fields `χ_g(x) = x^s ∑ᵢ χ_{g,i} xⁱ`:

`[J^{ab}_n, χ] = -xⁿ χ X^{ab}`, and for `a ≠ b`

`[𝓔^{ab}, χ] = -e ∂χ X^{ab} + ε₁ ∑_{m ≥ 0} ∑_h x^{-1-m} χ (X^{ah} J^{hb}_m - X^{hb} J^{ah}_m)`.

Together with the condition `[P₍₀₎, χ] = ε₂ ∂χ` for translations they define a line that ends from the right
(`isInsertion_rightEnd_iff`). -/
structure HasRightEndCommutators (χ : F × ℤ → P →ₗ[R] N) : Prop where
  /-- The commutators with the modes of weight one. -/
  current : ∀ (a b : I) (n : ℤ) (g : F) (i : ℤ) (v : P), modeJ ε₁ ε₃ c N a b n (χ (g, i) v) =
    χ (g, i) (modeJ ε₁ ε₃ c P a b n v) - ∑ l, X a b l g • χ (l, i - n) v
  /-- The commutators with the operators `𝓔^{ab}`. -/
  charge : ∀ a b : I, a ≠ b → ∀ (g : F) (i : ℤ) (v : P), ∀ᶠ k : ℕ in atTop,
    chargeOp ε₁ ε₃ c N a b (χ (g, i) v) = χ (g, i) (chargeOp ε₁ ε₃ c P a b v) -
      (e * ((i : R) + 1 + s)) • ∑ l, X a b l g • χ (l, i + 1) v + ε₁ • ∑ m ∈ range k, ∑ h,
        (∑ l, X a h l g • χ (l, i + 1 + m) (modeJ ε₁ ε₃ c P h b m v) -
          ∑ l, X h b l g • χ (l, i + 1 + m) (modeJ ε₁ ε₃ c P a h m v))

/-- **Submodules and lines.** Let the row of fields `χ_g(x)` from `P` to `N` have the commutators of a line that ends
from the right with `J^{ab}_n` and `𝓔^{ab}`, and let `ε₃` be invertible. For a submodule `S` of `N` the vectors `v` of
`P` for which all coefficients of the series `χ_g(x)v` are in `S` form a submodule of `P`. -/
theorem HasRightEndCommutators.isSubmodule_iInf_comap {χ : F × ℤ → P →ₗ[R] N}
    (H : HasRightEndCommutators ε₁ ε₃ c e s X χ) (hε₃ : IsUnit ε₃) {S : Submodule R N}
    (hS : VertexModule.IsSubmodule R (MatW1Inf I R ε₁ ε₃ c) S) :
    VertexModule.IsSubmodule R (MatW1Inf I R ε₁ ε₃ c) (⨅ y, S.comap (χ y)) := by
  have h0 {v : P} : v ∈ ⨅ y, S.comap (χ y) ↔ ∀ y, χ y v ∈ S := by
    simp only [Submodule.mem_iInf, Submodule.mem_comap]
  have h1 (a b : I) (n : ℤ) (v : P) (hv : ∀ y, χ y v ∈ S) (y : F × ℤ) : χ y (modeJ ε₁ ε₃ c P a b n v) ∈ S := by
    rw [← sub_add_cancel (χ y _) (∑ l, X a b l y.1 • χ (l, y.2 - n) v), ← H.current a b n y.1 y.2 v]
    exact add_mem (hS n _ _ (hv y)) (sum_mem fun l _ => S.smul_mem _ (hv _))
  refine isSubmodule_of_chargeOp hε₃ (fun a b n v hv => h0.mpr (h1 a b n v (h0.mp hv))) fun a b hab v hv =>
    h0.mpr fun ⟨g, i⟩ => ?_
  have hv' := h0.mp hv
  obtain ⟨k, hk, hk'⟩ := ((H.charge a b hab g i v).and (eventually_chargeOp (ε₁ := ε₁) (ε₃ := ε₃) (c := c) a b
    (χ (g, i) v))).exists
  -- the operator `𝓔^{ab}` maps `S` to itself
  have h2 : chargeOp ε₁ ε₃ c N a b (χ (g, i) v) ∈ S := by
    rw [hk']
    exact sub_mem (hS _ _ _ (hv' _)) (S.smul_mem _ (sum_mem fun m _ => sum_mem fun h _ => hS _ _ _ (hS _ _ _ (hv' _))))
  rw [hk, sub_add] at h2
  refine (S.sub_mem_iff_left ?_).mp h2
  exact sub_mem (S.smul_mem _ (sum_mem fun l _ => S.smul_mem _ (hv' _))) (S.smul_mem _ (sum_mem fun m _ =>
    sum_mem fun h _ => sub_mem (sum_mem fun l _ => S.smul_mem _ (h1 _ _ _ v hv' _))
      (sum_mem fun l _ => S.smul_mem _ (h1 _ _ _ v hv' _))))

end RightEnd

/-! ### Kernels -/

section Kernel

variable {P P' : Type*} [AddCommGroup P] [Module R P] [AddCommGroup P'] [Module R P']
  [VertexModule R (MatW1Inf I R ε₁ ε₃ c) P] [VertexModule R (MatW1Inf I R ε₁ ε₃ c) P']

variable (ε₁ ε₂ ε₃ c e s κ) in
/-- **Kernels with the commutators of a product of two lines that end on the surface.** The operators
`K (f, i) (g, j)` from `P` to `P'` are the coefficients of `x^{s+i} x'^{κ+j}` in the entry `(f, g)` of a matrix
`K(x, x')`. On every vector the powers of `x` are bounded below for every power of `x'`, the powers of `x'` are bounded
below, and

`[J^{ab}_n, K] = xⁿ X^{ab} K - K X^{ab} x'ⁿ`,   `[P₍₀₎, K] = ε₂ (∂ₓ + ∂ₓ') K`,

`[𝓔^{ab}, K] = -e (X^{ab} ∂ₓK + ∂ₓ'K X^{ab}) + ε₁ ∑_{m ≥ 0} ∑_h (x^m (J^{hb}_{-1-m} X^{ah} - J^{ah}_{-1-m} X^{hb}) K`
`    + x'^{-1-m} K (X^{ah} J^{hb}_m - X^{hb} J^{ah}_m))`   for `a ≠ b`.

The product `φ_f(x) χ_g(x')` of a line that ends from the left and a line that ends from the right has these properties,
if the powers in the product are bounded in this sense. -/
structure IsLinePairKernel (X : I → I → Matrix F F R) (K : F × ℤ → F × ℤ → P →ₗ[R] P') : Prop where
  /-- On every vector the powers of `x` are bounded below, for every power of `x'`. -/
  bounded_left : ∀ (y : F × ℤ) (v : P), ∃ B : ℤ, ∀ f, ∀ i < B, K (f, i) y v = 0
  /-- On every vector the powers of `x'` are bounded below. -/
  bounded_right : ∀ v : P, ∃ B : ℤ, ∀ x g, ∀ j < B, K x (g, j) v = 0
  /-- The commutators with the modes of weight one. -/
  current : ∀ (a b : I) (n : ℤ) (f g : F) (i j : ℤ) (v : P), modeJ ε₁ ε₃ c P' a b n (K (f, i) (g, j) v) =
    K (f, i) (g, j) (modeJ ε₁ ε₃ c P a b n v) +
      (∑ l, X a b f l • K (l, i - n) (g, j) v - ∑ l, X a b l g • K (f, i) (l, j - n) v)
  /-- The commutators with the translation. -/
  translation : ∀ (f g : F) (i j : ℤ) (v : P),
    VertexModule.act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) (K (f, i) (g, j) v) =
      K (f, i) (g, j) (VertexModule.act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) v) +
        ε₂ • (((i : R) + 1 + s) • K (f, i + 1) (g, j) v + ((j : R) + 1 + κ) • K (f, i) (g, j + 1) v)
  /-- The commutators with the operators `𝓔^{ab}`. -/
  charge : ∀ a b : I, a ≠ b → ∀ (i j : ℤ) (v : P), ∀ᶠ k : ℕ in atTop, ∀ f g : F,
    chargeOp ε₁ ε₃ c P' a b (K (f, i) (g, j) v) = K (f, i) (g, j) (chargeOp ε₁ ε₃ c P a b v) -
      e • (((i : R) + 1 + s) • ∑ l, X a b f l • K (l, i + 1) (g, j) v +
        ((j : R) + 1 + κ) • ∑ l, X a b l g • K (f, i) (l, j + 1) v) +
      ε₁ • ∑ m ∈ range k, ∑ t, ((modeJ ε₁ ε₃ c P' t b (-1 - m) (∑ l, X a t f l • K (l, i - m) (g, j) v) -
          ∑ l, X t b l g • K (f, i) (l, j + 1 + m) (modeJ ε₁ ε₃ c P a t m v)) -
        (modeJ ε₁ ε₃ c P' a t (-1 - m) (∑ l, X t b f l • K (l, i - m) (g, j) v) -
          ∑ l, X a t l g • K (f, i) (l, j + 1 + m) (modeJ ε₁ ε₃ c P t b m v)))

namespace IsLinePairKernel

variable {K : F × ℤ → F × ℤ → P →ₗ[R] P'} (H : IsLinePairKernel ε₁ ε₂ ε₃ c e s κ X K)
include H

/-- The coefficients of the columns separate the vectors of the space of columns. -/
private theorem isSeparating_factorLeft : IsSeparating (factorLeft K) where
  bounded f t := by
    let S : Submodule R (factorSpace K) :=
      { carrier := {t | ∃ B : ℤ, ∀ i < B, factorLeft K (f, i) t = 0}
        add_mem' := fun ⟨B, hB⟩ ⟨B', hB'⟩ => ⟨min B B', fun i hi => by
          rw [map_add, hB i (by omega), hB' i (by omega), add_zero]⟩
        zero_mem' := ⟨0, fun i _ => map_zero _⟩
        smul_mem' := fun r _ ⟨B, hB⟩ => ⟨B, fun i hi => by rw [map_smul, hB i hi, smul_zero]⟩ }
    have hS : S = ⊤ := factorSpace_eq_top fun y v => by
      obtain ⟨B, hB⟩ := H.bounded_left y v
      exact ⟨B, fun i hi => hB f i hi⟩
    exact (hS ▸ Submodule.mem_top : t ∈ S)
  eq_zero t h := factorSpace_ext fun x => (h x).trans (map_zero _).symm

/-- **The modes of weight one on the space of the columns.** -/
private theorem exists_currents : ∃ J : I → I → VField R (factorSpace K),
    (∀ (a b : I) (n : ℤ) (f : F) (i : ℤ) t, factorLeft K (f, i) ((J a b).mode n t) =
      modeJ ε₁ ε₃ c P' a b n (factorLeft K (f, i) t) - ∑ l, X a b f l • factorLeft K (l, i - n) t) ∧
    ∀ (a b : I) (n : ℤ) (g : F) (j : ℤ) (v : P), (J a b).mode n (factorRight K (g, j) v) =
      factorRight K (g, j) (modeJ ε₁ ε₃ c P a b n v) - ∑ l, X a b l g • factorRight K (l, j - n) v := by
  have h1 : ∀ (a b : I) (n : ℤ), ∃ D : Module.End R (factorSpace K), (∀ x t, factorLeft K x (D t) =
      (modeJ ε₁ ε₃ c P' a b n ∘ₗ factorLeft K x - ∑ l, X a b x.1 l • factorLeft K (l, x.2 - n)) t) ∧
        ∀ y v, D (factorRight K y v) = factorRight K y (modeJ ε₁ ε₃ c P a b n v) -
          ∑ l, X a b l y.1 • factorRight K (l, y.2 - n) v := fun a b n =>
    exists_factorSpace_end fun ⟨f, i⟩ ⟨g, j⟩ v => by
      simp only [map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, factorLeft_factorRight, H.current]
      abel
  choose D hD hD' using h1
  have h2 : ∀ (a b : I) t, ∃ N : ℕ, ∀ n : ℤ, N ≤ n → D a b n t = 0 := fun a b t => by
    let S : Submodule R (factorSpace K) :=
      { carrier := {t | ∃ N : ℕ, ∀ n : ℤ, N ≤ n → D a b n t = 0}
        add_mem' := fun ⟨B, hB⟩ ⟨B', hB'⟩ => ⟨max B B', fun i hi => by
          rw [map_add, hB i (by omega), hB' i (by omega), add_zero]⟩
        zero_mem' := ⟨0, fun i _ => map_zero _⟩
        smul_mem' := fun r _ ⟨B, hB⟩ => ⟨B, fun i hi => by rw [map_smul, hB i hi, smul_zero]⟩ }
    have hS : S = ⊤ := factorSpace_eq_top fun ⟨g, j⟩ v => by
      obtain ⟨N, hN⟩ := smooth_modeJ ε₁ ε₃ c P a b v
      obtain ⟨B, hB⟩ := H.bounded_right v
      refine ⟨N + (j - B).toNat + 1, fun n hn => ?_⟩
      have h3 : ∀ l, factorRight K (l, j - n) v = 0 := fun l => factorSpace_ext fun x => by
        rw [factorLeft_factorRight, map_zero, hB x l _ (by omega)]
      rw [hD', hN n (by omega), map_zero, Finset.sum_eq_zero fun l _ => by rw [h3, smul_zero], sub_zero]
    exact (hS ▸ Submodule.mem_top : t ∈ S)
  refine ⟨fun a b => ⟨D a b, h2 a b⟩, fun a b n f i t => (hD a b n (f, i) t).trans ?_, fun a b n g j v =>
    hD' a b n (g, j) v⟩
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply]

/-- **The zero modes of the generators of weight two on the space of the columns.** For `a ≠ b` there is an operator `U`
such that `(u₁^{ab})₍₀₎ φ(x) - φ(x) U` is the commutator `zeroModeTerm`. Its values on the columns are given by the
operator `𝓔^{ab}` and by the action of the matrices from the right. -/
private theorem exists_zeroMode {J : I → I → VField R (factorSpace K)} (hJ : ∀ (a b : I) (n : ℤ) (f : F) (i : ℤ) t,
    factorLeft K (f, i) ((J a b).mode n t) = modeJ ε₁ ε₃ c P' a b n (factorLeft K (f, i) t) -
      ∑ l, X a b f l • factorLeft K (l, i - n) t) {a b : I} (hab : a ≠ b) :
    ∃ U : Module.End R (factorSpace K), (∀ f i t, factorLeft K (f, i) (U t) =
      VertexModule.act (R := R) 0 (gen ε₁ ε₃ c 1 a b) (factorLeft K (f, i) t) -
        zeroModeTerm ε₁ ε₃ c e s X H.isSeparating_factorLeft.bounded J a b f i t) ∧
      ∀ (g : F) (j : ℤ) (v : P), ∀ᶠ k : ℕ in atTop, U (factorRight K (g, j) v) =
        factorRight K (g, j) (chargeOp ε₁ ε₃ c P a b v) -
          (e * ((j : R) + 1 + κ)) • ∑ l, X a b l g • factorRight K (l, j + 1) v +
        ε₁ • ∑ m ∈ range k, ∑ h, ((J a h).mode (-1 - m) ((J h b).mode m (factorRight K (g, j) v)) +
          (∑ l, X a h l g • factorRight K (l, j + 1 + m) (modeJ ε₁ ε₃ c P h b m v) -
            ∑ l, X h b l g • factorRight K (l, j + 1 + m) (modeJ ε₁ ε₃ c P a h m v))) := by
  -- the terms of the sum over `m`; only finitely many are not zero on a column
  let S (y : F × ℤ) (v : P) (m : ℕ) : factorSpace K :=
    ∑ h, ((J a h).mode (-1 - m) ((J h b).mode m (factorRight K y v)) +
      (∑ l, X a h l y.1 • factorRight K (l, y.2 + 1 + m) (modeJ ε₁ ε₃ c P h b m v) -
        ∑ l, X h b l y.1 • factorRight K (l, y.2 + 1 + m) (modeJ ε₁ ε₃ c P a h m v)))
  have h0 : ∀ y v, ∃ k : ℕ, ∀ m, k ≤ m → S y v m = 0 := fun y v => by
    choose N₁ hN₁ using fun h : I => (J h b).trunc (factorRight K y v)
    choose N₂ hN₂ using fun h : I => smooth_modeJ ε₁ ε₃ c P h b v
    choose N₃ hN₃ using fun h : I => smooth_modeJ ε₁ ε₃ c P a h v
    refine ⟨Finset.univ.sup N₁ + Finset.univ.sup N₂ + Finset.univ.sup N₃, fun m hm => Finset.sum_eq_zero fun h _ => ?_⟩
    have e1 := Finset.le_sup (f := N₁) (Finset.mem_univ h)
    have e2 := Finset.le_sup (f := N₂) (Finset.mem_univ h)
    have e3 := Finset.le_sup (f := N₃) (Finset.mem_univ h)
    rw [hN₁ h m (by omega), hN₂ h m (by omega), hN₃ h m (by omega)]
    simp
  choose k₀ hk₀ using h0
  let t (k : ℕ) (y : F × ℤ) (v : P) : factorSpace K := factorRight K y (chargeOp ε₁ ε₃ c P a b v) -
    (e * ((y.2 : R) + 1 + κ)) • ∑ l, X a b l y.1 • factorRight K (l, y.2 + 1) v + ε₁ • ∑ m ∈ range k, S y v m
  have ht : ∀ y v k, k₀ y v ≤ k → t k y v = t (k₀ y v) y v := fun y v k hk => by
    simp only [t]
    rw [← Finset.sum_subset (Finset.range_mono hk) fun m _ hm => hk₀ y v m (by simpa using hm)]
  obtain ⟨U, h1, h2⟩ := exists_factorSpace_end (K := K) (T := fun x =>
    VertexModule.act (R := R) 0 (gen ε₁ ε₃ c 1 a b) ∘ₗ factorLeft K x -
      zeroModeTerm ε₁ ε₃ c e s X H.isSeparating_factorLeft.bounded J a b x.1 x.2) (t := fun y v => t (k₀ y v) y v)
    fun ⟨f, i⟩ ⟨g, j⟩ v => by
      obtain ⟨k, h3, h4, h5, h6⟩ := ((H.charge a b hab i j v).and ((eventually_chargeOp (ε₁ := ε₁) (ε₃ := ε₃) (c := c)
        a b (K (f, i) (g, j) v)).and ((eventually_zeroModeTerm (ε₁ := ε₁) (ε₃ := ε₃) (c := c) (e := e) (s := s) (X := X)
          H.isSeparating_factorLeft.bounded J a b i (factorRight K (g, j) v)).and
            (eventually_ge_atTop (k₀ (g, j) v))))).exists
      -- the product of two modes of weight one
      have h7 : ∀ (m : ℕ) (h : I), modeJ ε₁ ε₃ c P' a h (-1 - m) (modeJ ε₁ ε₃ c P' h b m (K (f, i) (g, j) v)) =
          factorLeft K (f, i) ((J a h).mode (-1 - m) ((J h b).mode m (factorRight K (g, j) v))) +
            ∑ l, X a h f l • factorLeft K (l, i + 1 + m) ((J h b).mode m (factorRight K (g, j) v)) +
              modeJ ε₁ ε₃ c P' a h (-1 - m) (∑ l, X h b f l • K (l, i - m) (g, j) v) := fun m h => by
        have e1 := hJ h b m f i (factorRight K (g, j) v)
        have e2 := hJ a h (-1 - m) f i ((J h b).mode m (factorRight K (g, j) v))
        rw [show i - (-1 - (m : ℤ)) = i + 1 + m by ring] at e2
        rw [factorLeft_factorRight] at e1
        rw [sub_eq_iff_eq_add.mp e1.symm, map_add, sub_eq_iff_eq_add.mp e2.symm]
        rfl
      rw [← ht _ _ k h6, LinearMap.sub_apply, LinearMap.comp_apply, h5 f, factorLeft_factorRight,
        eq_add_of_sub_eq h4.symm, h3 f g]
      simp only [t, S, h7, map_add, map_sub, map_smul, map_sum (factorLeft K (f, i)), factorLeft_factorRight,
        Finset.sum_add_distrib, Finset.sum_sub_distrib]
      module
  refine ⟨U, fun f i t => (h1 (f, i) t).trans rfl, fun g j v => ?_⟩
  filter_upwards [eventually_ge_atTop (k₀ (g, j) v)] with k hk
  exact (h2 (g, j) v).trans (ht _ _ k hk).symm

/-- **The translation on the space of the columns.** -/
private theorem exists_translation : ∃ D : Module.End R (factorSpace K),
    (∀ (f : F) (i : ℤ) t, factorLeft K (f, i) (D t) =
      VertexModule.act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) (factorLeft K (f, i) t) -
        (ε₂ * ((i : R) + 1 + s)) • factorLeft K (f, i + 1) t) ∧
    ∀ (g : F) (j : ℤ) (v : P), D (factorRight K (g, j) v) =
      factorRight K (g, j) (VertexModule.act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) v) +
        (ε₂ * ((j : R) + 1 + κ)) • factorRight K (g, j + 1) v := by
  obtain ⟨D, h1, h2⟩ := exists_factorSpace_end (K := K) (T := fun x =>
    VertexModule.act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) ∘ₗ factorLeft K x -
      (ε₂ * ((x.2 : R) + 1 + s)) • factorLeft K (x.1, x.2 + 1)) (t := fun y v =>
        factorRight K y (VertexModule.act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) v) +
          (ε₂ * ((y.2 : R) + 1 + κ)) • factorRight K (y.1, y.2 + 1) v) fun ⟨f, i⟩ ⟨g, j⟩ v => by
    simp only [map_add, map_smul, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      factorLeft_factorRight, H.translation]
    module
  exact ⟨D, fun f i t => h1 (f, i) t, fun g j v => h2 (g, j) v⟩

/-- **The factorization of a kernel into two lines that end on the surface.** Let `K(x, x')` be a kernel from `P` to
`P'` with the commutators of a product of two lines, for matrices with `[X^{ab}, X^{pq}] = δ_aq X^{pb} - δ_pb X^{aq}`,
and let `ε₃` be invertible. Let `N = factorSpace K` be the space of its columns, `φ = factorLeft K : N → P'` and
`χ = factorRight K : P → N`, so that `K = φ(x) χ(x')`. Then `N` is a module of the algebra, and there is an operator `D`
on `N` such that

* `[D, a₍ₙ₎] = (P₍₀₎a)₍ₙ₎` for all vectors `a` of the algebra;
* `D χ(x') = χ(x') P₍₀₎ + ε₂ ∂χ(x')`;
* `χ` has the commutators of a line that ends from the right with the operators `J^{ab}_n` and `𝓔^{ab}`;
* if `D = P₍₀₎` on `N`, then `φ` is a line that ends from the left and `χ` is a line that ends from the right. -/
theorem exists_module (hε₃ : IsUnit ε₃)
    (hX : ∀ a b p q, X a b * X p q - X p q * X a b = dl R a q • X p b - dl R p b • X a q) :
    ∃ (_ : VertexModule R (MatW1Inf I R ε₁ ε₃ c) (factorSpace K)) (D : Module.End R (factorSpace K)),
      (∀ (x : MatW1Inf I R ε₁ ε₃ c) (n : ℤ) (t : factorSpace K), D (VertexModule.act (R := R) n x t) =
        VertexModule.act (R := R) n x (D t) +
          VertexModule.act (R := R) n (prod (𝕜 := R) 0 (preStress (I := I) ε₁ ε₃ c) x) t) ∧
      (∀ (g : F) (j : ℤ) (v : P), D (factorRight K (g, j) v) =
        factorRight K (g, j) (VertexModule.act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) v) +
          (ε₂ * ((j : R) + 1 + κ)) • factorRight K (g, j + 1) v) ∧
      HasRightEndCommutators ε₁ ε₃ c e κ X (factorRight K) ∧
      ((∀ t, VertexModule.act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) t = D t) →
        IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c (factorSpace K)) (modeOperators ε₁ ε₃ c P')
          (leftEnd ε₂ e s X) (fieldOp (factorLeft K)) ∧
        IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c P) (modeOperators ε₁ ε₃ c (factorSpace K))
          (rightEnd ε₂ e κ X) (fieldOp (factorRight K))) := by
  have hφ := H.isSeparating_factorLeft
  obtain ⟨J, hJ, hJ'⟩ := H.exists_currents
  choose! U hU hU' using fun (a b : I) (hab : a ≠ b) => H.exists_zeroMode hJ hab
  obtain ⟨D, hD, hD'⟩ := H.exists_translation
  have hJP : ∀ a b, IsPartner (factorLeft K) (gen ε₁ ε₃ c 0 a b) (J a b) := fun a b => isPartner_current (hJ a b)
  have hall := exists_partner hε₃ hφ hJP hU
  -- the module
  let inst := moduleOfPartners hφ hall
  have act {x : MatW1Inf I R ε₁ ε₃ c} {A : VField R (factorSpace K)} (hA : IsPartner (factorLeft K) x A) (n : ℤ) t :
      VertexModule.act (R := R) n x t = A.mode n t := by rw [moduleOfPartners_act hφ hall hA]
  have actJ (a b : I) (n : ℤ) t : modeJ ε₁ ε₃ c (factorSpace K) a b n t = (J a b).mode n t := act (hJP a b) n t
  have hJ'' : (fun a b => moduleField (factorSpace K) (gen ε₁ ε₃ c 0 a b)) = J := funext₂ fun a b =>
    VField.ext (funext fun n => LinearMap.ext fun t => actJ a b n t)
  have hJL (a b : I) (n : ℤ) (f : F) (i : ℤ) (t : factorSpace K) : modeJ ε₁ ε₃ c P' a b n (factorLeft K (f, i) t) =
      factorLeft K (f, i) (modeJ ε₁ ε₃ c (factorSpace K) a b n t) + ∑ l, X a b f l • factorLeft K (l, i - n) t := by
    rw [actJ, hJ, sub_add_cancel]
  -- the zero modes of the generators of weight two
  have actU {a b : I} (hab : a ≠ b) (t : factorSpace K) :
      VertexModule.act (R := R) 0 (gen ε₁ ε₃ c 1 a b) t = U a b t := by
    refine act_zero_eq_zeroMode (e := e) (s := s) hX hJL hφ hab (fun f i t => ?_) (fun t => ?_) t
    · rw [hJ'']
      exact hU a b hab f i t
    · rw [act (isPartner_zeroMode hφ hJP (hU a b hab) (hJP a a)), commField_mode, actJ, actJ]
  have hR : HasRightEndCommutators ε₁ ε₃ c e κ X (factorRight K) :=
    ⟨fun a b n g j v => (actJ a b n _).trans (hJ' a b n g j v), fun a b hab g j v => by
      filter_upwards [eventually_chargeOp (ε₁ := ε₁) (ε₃ := ε₃) (c := c) a b (factorRight K (g, j) v),
        hU' a b hab g j v] with k h1 h2
      rw [h1, actU hab, h2]
      simp only [actJ, Finset.sum_add_distrib]
      module⟩
  refine ⟨inst, D, fun x n t => ?_, hD', hR, fun hP => ⟨isInsertion_leftEnd_iff_zeroMode.mpr ⟨hJL, fun f i t => ?_,
    fun a b hab f i t => ?_⟩, isInsertion_rightEnd_iff.mpr ⟨hR.current, fun g j v => by rw [hP, hD'], hR.charge⟩⟩⟩
  · obtain ⟨A, hA⟩ := hall x
    rw [act (isPartner_translation hφ hD hA), act hA, act hA, commField_mode, add_sub_cancel]
  · rw [hP, hD, sub_add_cancel]
  · filter_upwards [eventually_zeroModeTerm (ε₁ := ε₁) (ε₃ := ε₃) (c := c) (e := e) (s := s) (X := X) hφ.bounded J a b
      i t] with k hk
    rw [actU hab, hU a b hab, hk]
    simp only [actJ]
    module

end IsLinePairKernel

end Kernel

end RectangularW
