module

public import RectangularW.Degenerate.Existence
public import RectangularW.Degenerate.Fusion
public import VertexAlgebraTools.WeylModules.FundamentalFields

import RectangularW.Degenerate.ExchangeLines
import RectangularW.Degenerate.IrreducibleSpin
import VertexAlgebraTools.OperatorProducts.Injectivity
import VertexAlgebraTools.Modules.ModesOfProducts
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Degenerate fields for one copy of the currents

Let `I` be a finite set with `K ≥ 2` elements, let `Kε₁ + ε₂ + ε₃ = 0`, and let `ε₁` and `ε₂` be invertible. For
`c = 1/ε₁` there is a homomorphism from `W_{1+∞}` with matrix coefficients onto the vertex algebra `V` of the currents
`J^{ab}` of `𝔤𝔩(I)` with the form `α tr(xy) + tr(x) tr(y)`, `α = ε₃/ε₁`. It maps `u₀^{ab}` to `J^{ab}`, and `uₛ` to zero
for `s > 0` (`currentHom`). So every module of the currents is a module of `W_{1+∞}` (`currentModule`). In such a module
all vectors `w_f`, `f ∈ I`, that are annihilated by the `J^{ab}_n`, `n > 0`, and on which the `J^{ab}_0` act by the
matrices of the second kind are a multiplet (`isLeftMultiplet_currentModule`, `isRightMultiplet_currentModule`). This
file constructs a pair of degenerate fields between two such modules, the vacuum module `V` and a module `M₊`.

**Theorem** (`exists_degenerateFields_current`). Let `λ = ε₃/ε₂`, and let the numbers `λ - m` be invertible for
`m = 0, 1, 2, …`. Let `M₊` be the module of the currents that is induced from the fundamental representation of `𝔤𝔩(I)`,
with the lowest vectors `w_f`, `f ∈ I`,

`J^{ab}_0 w_f = δ_{fb} w_a`,   `J^{ab}_n w_f = 0` for `n > 0`.

There are two degenerate fields of the second kind, that is, with the mass `ε₂` and the matrices `X^{ab} = -E_ab`:

* `φ⁺_g(x) : V → M₊`, a line that ends from the right, with `φ⁺_g(0)|0⟩ = w_g`;
* `φ⁻_f(x) : M₊ → V`, a line that ends from the left.

Their product is in the channel of the vacuum,

`φ⁻_f(x) φ⁺_g(x') = (x - x')^{-1-λ} (δ_{fg} + O(x - x'))`.

So they are a pair of degenerate fields in the sense of `RectangularW.Degenerate.Fusion`, and the fields in the product
are given by the coefficients of the Miura operator of the second kind (`exists_isDegeneratePair_current`). The vacuum
expectation values of products of `n` such pairs are the functions `pairCorrelator`
(`coeff_expand_pairCorrelator_current`).

**The first kind** (`exists_isDegeneratePair_current_firstKind`). The exchange of `ε₂` and `ε₃`
(`RectangularW.Degenerate.ExchangeLines`) turns the two primary fields into a pair of degenerate fields of the first
kind, for the currents with `α = ε₂/ε₁` and for `c = ε₂/(ε₁ε₃)`, if the numbers `ε₂/ε₃ - m` are invertible.

*Proof.*

* **The two fields** are primary fields of the currents. They and their product belong to the vertex algebra of the
  currents alone, and they are constructed in `VertexAlgebraTools.WeylModules.FundamentalFields`, at the level `α` and
  with `κ = ε₁/ε₂` and `λ = κα`.
* **Lines and the equation of Knizhnik and Zamolodchikov** (`isInsertion_leftEnd_of_zeroMode`,
  `isInsertion_rightEnd_of_zeroMode`). Where `u₁` acts as zero, `P₍₀₎ = ε₂D` is the sum
  `-ε₁ ∑_{m ≥ 0} ∑_{a,b} J^{ab}_{-1-m} J^{ba}_m`, and the operators `𝓔^{ab}` are similar sums. Let `φ_f(x)` be fields
  with `[J^{ab}_n, φ_f(x)] = -δ_{fa} xⁿ φ_b(x)`. Then the equation `[D, φ_f(x)] = ∂φ_f(x)` says
  `ε₂ ∂φ_f = ε₁ ∑_h :J^{hf} φ_h:`, and this implies the commutators with the operators `𝓔^{ab}`. So a primary field on
  which translations act by the derivative is a line of the second kind.

*Sources.* Degenerate fields with matrix indices and products of this form are in Gaiotto and Zeng, arXiv:2603.08783,
§3.4. For the primary fields of the currents and their equation see the source in
`VertexAlgebraTools.WeylModules.FundamentalFields`.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra LinearOPE Filter
open Finset (range)

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I]

/-! ### The homomorphism to one copy of the currents -/

section Hom

variable {ε₁ ε₃ c α : R}

omit [Fintype I] in
/-- The currents of the first copy have the operator products of one copy. -/
private theorem firstCopy_hasOPE (α : R) : HasOPE (currentOPE I α) fun x : I × I => cur α 0 x.1 x.2 :=
  (gen_hasOPE (copies ℕ (currentOPE I α))).restrict_of (Prod.mk 0) (fun _ => rfl) (fun x y => copies_lin_self 0 x y)
    (fun x y => (copies_simple_self 0 x y).symm) fun x y => (copies_double_self 0 x y).symm

/-- The inclusion of the vertex algebra of one copy as the first copy. -/
private def firstCopy (α : R) : VertexAlgHom R (currentOPE I α).Voa (AffineCopies I α) := (firstCopy_hasOPE α).lift

omit [Fintype I] in
/-- The inclusion of the first copy is injective. -/
private theorem firstCopy_injective (α : R) : Function.Injective (firstCopy (I := I) α) :=
  injective_of_gen (IsLie.copies (currentOPE_isLie α)) (currentOPE_isLie α) (j := Prod.mk 0)
    (fun _ _ h => congrArg Prod.snd h) fun x => (firstCopy_hasOPE α).lift_gen x

/-- The images of the generators in one copy of the currents: `u₀^{ab} = J^{ab}`, and `uₛ = 0` for `s > 0`. -/
def currentGen (α : R) (s : ℕ) (a b : I) : (currentOPE I α).Voa :=
  if s = 0 then Voa.gen (currentOPE I α) (a, b) else 0

/-- In the first copy these vectors are the coefficients of the Miura operator with one factor. -/
private theorem firstCopy_currentGen (ε₁ α : R) (s : ℕ) (a b : I) :
    firstCopy α (currentGen α s a b) = normMiura ε₁ α 1 s a b := by
  rcases s with _ | s
  · rw [currentGen, ite_eq_left rfl, normMiura, pow_zero, one_smul, zero_add, miura_one, Finset.sum_range_one]
    exact (firstCopy_hasOPE α).lift_gen (a, b)
  · rw [currentGen, ite_eq_right (Nat.succ_ne_zero s), map_zero, normMiura, miura_eq_zero α (by omega), smul_zero]

variable [Nontrivial I] (hε₁ : IsUnit ε₁) (hα : ε₁ * α = ε₃) (hc : ε₁ * c = 1)

include hε₁ hα hc in
/-- The evaluation at these vectors is a homomorphism, because it is one in the first copy. -/
theorem MatW1Inf.eval_currentGen_isVertexHom :
    IsVertexHom (MatW1Inf.eval (currentGen α) : MatW1Inf I R ε₁ ε₃ c →ₗ[R] (currentOPE I α).Voa) := by
  have h1 := MatW1Inf.eval_normMiura_isVertexHom (I := I) (L := 1) hε₁ hα (by rw [hc, Nat.cast_one])
  have hf := isVertexHom_of_hom (firstCopy (I := I) α)
  have h2 : ∀ x : MatW1Inf I R ε₁ ε₃ c, firstCopy α (MatW1Inf.eval (currentGen α) x) =
      MatW1Inf.eval (normMiura ε₁ α 1) x := fun x => by
    refine LinearMap.congr_fun (MatW1Inf.basis.ext (f₁ := (firstCopy α).toLinearMap ∘ₗ MatW1Inf.eval (currentGen α))
      (f₂ := MatW1Inf.eval (normMiura ε₁ α 1)) fun m => ?_) x
    rw [LinearMap.comp_apply, MatW1Inf.eval_basis, MatW1Inf.eval_basis]
    refine (hf.map_modeWord _ _).trans (congrArg (fun g => modeWord R g _) (funext fun x => ?_))
    exact firstCopy_currentGen ε₁ α _ _ _
  refine ⟨firstCopy_injective α ?_, fun n x y => firstCopy_injective α ?_⟩
  · rw [h2, h1.map_vac, VertexAlgHom.map_vac]
  · rw [h2, h1.map_prod, VertexAlgHom.map_prod, h2, h2]

/-- **The homomorphism to one copy of the currents.** Let `ε₁` be a unit, `ε₃ = ε₁α` and `ε₁c = 1`. The algebra
`W_{1+∞}` with matrix coefficients is mapped onto the affine vertex algebra of `𝔤𝔩(I)` with the form
`α tr(xy) + tr(x) tr(y)`, with `u₀^{ab} ↦ J^{ab}` and `uₛ ↦ 0` for `s > 0`. -/
def currentHom : VertexAlgHom R (MatW1Inf I R ε₁ ε₃ c) (currentOPE I α).Voa :=
  (MatW1Inf.eval_currentGen_isVertexHom hε₁ hα hc).toHom

/-- The generators of weight one are mapped to the currents. -/
theorem currentHom_gen_zero (a b : I) :
    currentHom hε₁ hα hc (MatW1Inf.gen ε₁ ε₃ c 0 a b) = Voa.gen (currentOPE I α) (a, b) := by
  refine (MatW1Inf.eval_gen (currentGen α) 0 a b).trans ?_
  rw [currentGen, ite_eq_left rfl]

/-- The generators of higher weight are mapped to zero. -/
theorem currentHom_gen_succ (s : ℕ) (a b : I) : currentHom hε₁ hα hc (MatW1Inf.gen ε₁ ε₃ c (s + 1) a b) = 0 := by
  refine (MatW1Inf.eval_gen (currentGen α) (s + 1) a b).trans ?_
  rw [currentGen, ite_eq_right (Nat.succ_ne_zero s)]

/-- The homomorphism to one copy of the currents is surjective. -/
theorem currentHom_surjective : Function.Surjective (currentHom (I := I) hε₁ hα hc) := by
  refine LinearMap.range_eq_top.mp (Voa.eq_top_of_mem (currentOPE I α)
    (S := LinearMap.range (currentHom (I := I) hε₁ hα hc).toLinearMap) ⟨_, VertexAlgHom.map_vac _⟩ ?_)
  rintro a m _ ⟨x, rfl⟩
  refine ⟨prod (𝕜 := R) m (MatW1Inf.gen ε₁ ε₃ c 0 a.1 a.2) x, ?_⟩
  refine (VertexAlgHom.map_prod _ _ _ _).trans ?_
  rw [currentHom_gen_zero, Voa.prod_gen]
  rfl

/-- The homomorphism to one copy of the currents preserves the vacuum expectation values. -/
theorem voaVacExp_currentHom (x : MatW1Inf I R ε₁ ε₃ c) :
    voaVacExp (currentOPE_isLie α) (currentHom hε₁ hα hc x) = MatW1Inf.vacExp I ε₁ ε₃ c x := by
  refine LinearMap.congr_fun (MatW1Inf.vacExp_unique (ε := voaVacExp (currentOPE_isLie α) ∘ₗ
    (currentHom (I := I) hε₁ hα hc).toLinearMap) ?_ fun s a b r x => ?_) x
  · exact (congrArg _ (VertexAlgHom.map_vac _)).trans (voaVacExp_vac _)
  · change voaVacExp _ (currentHom hε₁ hα hc (prod (𝕜 := R) _ (MatW1Inf.gen ε₁ ε₃ c s a b) x)) = 0
    rw [VertexAlgHom.map_prod]
    cases s with
    | zero => rw [currentHom_gen_zero, voaVacExp_gen]
    | succ s => rw [currentHom_gen_succ, map_zero, LinearMap.zero_apply, map_zero]

/-- **Modules of the currents** as modules of `W_{1+∞}` with matrix coefficients at `ε₁c = 1`. -/
@[reducible] def currentModule (M : Type*) [AddCommGroup M] [Module R M] [VertexModule R (currentOPE I α).Voa M] :
    VertexModule R (MatW1Inf I R ε₁ ε₃ c) M := VertexModule.comap (currentHom hε₁ hα hc)

end Hom

/-! ### Modules on which the zero modes of the fields of weight two vanish -/

section ZeroModes

open MatW1Inf

variable [Nontrivial I] {ε₁ ε₂ ε₃ c s : R} {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [VertexModule R (MatW1Inf I R ε₁ ε₃ c) M] [VertexModule R (MatW1Inf I R ε₁ ε₃ c) N]

variable (ε₁ ε₃ c) in
/-- The partial sums `∑_{m < k} ∑_h J^{ah}_{-1-m} J^{hb}_m v`. -/
private def squareSum (a b : I) (k : ℕ) (v : M) : M :=
  ∑ m ∈ range k, ∑ h, modeJ ε₁ ε₃ c M a h (-1 - m) (modeJ ε₁ ε₃ c M h b m v)

variable (hM : ∀ (a b : I) (v : M), VertexModule.act (R := R) 0 (gen ε₁ ε₃ c 1 a b) v = 0)
include hM

/-- The operators `𝓔^{ab}` on such a module. -/
private theorem eventually_chargeOp_eq (a b : I) (v : M) :
    ∀ᶠ k : ℕ in atTop, chargeOp ε₁ ε₃ c M a b v = -(ε₁ • squareSum ε₁ ε₃ c a b k v) := by
  filter_upwards [eventually_chargeOp (ε₁ := ε₁) (ε₃ := ε₃) (c := c) a b v] with k hk
  rw [hk, hM, zero_sub, squareSum]

/-- The operator `P₍₀₎` on such a module. -/
private theorem eventually_preStress_eq (v : M) : ∀ᶠ k : ℕ in atTop,
    VertexModule.act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) v =
      -(ε₁ • ∑ a : I, squareSum ε₁ ε₃ c a a k v) := by
  have h1 : ∀ a b : I, ∀ᶠ k : ℕ in atTop, VertexModule.act (R := R) 0
      (prod (𝕜 := R) (-1) (gen ε₁ ε₃ c 0 a b) (gen ε₁ ε₃ c 0 b a)) v = ∑ m ∈ range k,
        (modeJ ε₁ ε₃ c M a b (-1 - m) (modeJ ε₁ ε₃ c M b a m v) +
          modeJ ε₁ ε₃ c M b a (-1 - m) (modeJ ε₁ ε₃ c M a b m v)) := fun a b => by
    filter_upwards [eventually_act_prod_neg (R := R) (gen ε₁ ε₃ c 0 a b) (gen ε₁ ε₃ c 0 b a) v 0 0] with k hk
    rw [Nat.cast_zero, sub_zero] at hk
    refine hk.trans (Finset.sum_congr rfl fun m _ => ?_)
    rw [genChoose_zero_right, genChoose_zero_right, one_smul, one_smul, sub_zero, zero_add, zero_add]
    rfl
  filter_upwards [eventually_all.mpr fun a => eventually_all.mpr fun b => h1 a b] with k hk
  have h2 : ∑ a : I, ∑ b, ∑ m ∈ range k, modeJ ε₁ ε₃ c M b a (-1 - m) (modeJ ε₁ ε₃ c M a b m v) =
      ∑ a : I, squareSum ε₁ ε₃ c a a k v := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have h3 : ∑ a : I, ∑ b, ∑ m ∈ range k, modeJ ε₁ ε₃ c M a b (-1 - m) (modeJ ε₁ ε₃ c M b a m v) =
      ∑ a : I, squareSum ε₁ ε₃ c a a k v := Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [preStress, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, map_smul, map_smul, LinearMap.smul_apply,
    LinearMap.smul_apply, act_zero_T, smul_zero, add_zero, map_sum, LinearMap.sum_apply,
    Finset.sum_eq_zero fun (a : I) _ => hM a a v, zero_sub]
  simp only [map_sum, LinearMap.sum_apply, hk, Finset.sum_add_distrib, h2, h3]
  rw [← two_smul R, smul_smul, show ratHalf R * ε₁ * 2 = ε₁ by linear_combination ε₁ * ratHalf_mul_two (R := R)]

variable (hN : ∀ (a b : I) (v : N), VertexModule.act (R := R) 0 (gen ε₁ ε₃ c 1 a b) v = 0) {φ : I × ℤ → M →ₗ[R] N}
include hN

/-- **Fields of the second kind that end from the left.** Let the zero modes of all `u₁^{ab}` vanish on the modules `M`
and `N`, and let `φ_f(x) = x^s ∑ᵢ φ_{f,i} xⁱ` be operators from `M` to `N` with `[J^{ab}_n, φ_f(x)] = -δ_{fa} xⁿ φ_b(x)`
and `[P₍₀₎, φ_f(x)] = ε₂ ∂φ_f(x)`. Then `φ` is a line of the second kind that ends from the left. -/
theorem isInsertion_leftEnd_of_zeroMode (hJ : ∀ (a b : I) (n : ℤ) (f : I) (i : ℤ) (v : M),
      modeJ ε₁ ε₃ c N a b n (φ (f, i) v) = φ (f, i) (modeJ ε₁ ε₃ c M a b n v) - dl R f a • φ (b, i - n) v)
    (hP : ∀ (f : I) (i : ℤ) (v : M), VertexModule.act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) (φ (f, i) v) =
      φ (f, i) (VertexModule.act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) v) +
        (ε₂ * ((i : R) + 1 + s)) • φ (f, i + 1) v) :
    IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c M) (modeOperators ε₁ ε₃ c N)
      (leftEnd ε₂ ε₂ s (kindData false 0)) (fieldOp φ) := by
  -- the normally ordered product of the currents and the field
  let K : ℕ → I → ℤ → M → N := fun k f i v => ∑ m ∈ range k, ∑ h,
    (φ (h, i + 1 + m) (modeJ ε₁ ε₃ c M h f m v) + modeJ ε₁ ε₃ c N h f (-1 - m) (φ (h, i - m) v))
  have h1 : ∀ (a b f : I) (i : ℤ) (v : M) (k : ℕ), squareSum ε₁ ε₃ c a b k (φ (f, i) v) =
      φ (f, i) (squareSum ε₁ ε₃ c a b k v) - ∑ m ∈ range k,
        (dl R f a • ∑ h, φ (h, i + 1 + m) (modeJ ε₁ ε₃ c M h b m v) +
          modeJ ε₁ ε₃ c N a f (-1 - m) (φ (b, i - m) v)) := fun a b f i v k => by
    rw [squareSum, squareSum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have e : ∀ h, modeJ ε₁ ε₃ c N a h (-1 - m) (modeJ ε₁ ε₃ c N h b m (φ (f, i) v)) =
        φ (f, i) (modeJ ε₁ ε₃ c M a h (-1 - m) (modeJ ε₁ ε₃ c M h b m v)) -
          (dl R f a • φ (h, i + 1 + m) (modeJ ε₁ ε₃ c M h b m v) +
            dl R f h • modeJ ε₁ ε₃ c N a h (-1 - m) (φ (b, i - m) v)) := fun h => by
      rw [hJ, map_sub, hJ, map_smul, show i - (-1 - (m : ℤ)) = i + 1 + m by ring]
      abel
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, map_sum, ← Finset.smul_sum, sum_dl_smul]
  -- the equation with `P₍₀₎` is an equation of first order
  have h2 : ∀ (f : I) (i : ℤ) (v : M), ∀ᶠ k : ℕ in atTop,
      ε₁ • K k f i v = (ε₂ * ((i : R) + 1 + s)) • φ (f, i + 1) v := fun f i v => by
    filter_upwards [eventually_preStress_eq hN (φ (f, i) v), eventually_preStress_eq hM v] with k hk hk'
    have e := hP f i v
    rw [hk, hk', ← sub_eq_iff_eq_add'] at e
    rw [← e, map_neg, map_smul, map_sum]
    simp only [h1, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := range k)]
    simp only [K, Finset.sum_add_distrib, sum_dl_smul]
    module
  refine isInsertion_leftEnd_iff.mpr ⟨fun a b n f i v => ?_, fun f i v => hP f i v, fun a b _ f i v => ?_⟩
  · rw [hJ, sum_kindData_false, zero_mul, zero_smul, add_zero, sub_eq_add_neg]
  · filter_upwards [eventually_chargeOp_eq hN a b (φ (f, i) v), eventually_chargeOp_eq hM a b v, h2 b i v]
      with k hk hk' hk''
    simp only [hk, hk', h1, sum_kindData_false, zero_mul, zero_smul, add_zero, map_neg, map_smul]
    have e : (ε₂ * ((i : R) + 1 + s)) • -(dl R f a • φ (b, i + 1) v) = -(dl R f a • ε₁ • K k b i v) := by
      rw [hk'']; module
    rw [e]
    simp only [K, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.smul_sum,
      sum_dl_smul]
    module

/-- **Fields of the second kind that end from the right.** Let the zero modes of all `u₁^{ab}` vanish on the modules `M`
and `N`, and let `φ_f(x) = x^s ∑ᵢ φ_{f,i} xⁱ` be operators from `M` to `N` with `[J^{ab}_n, φ_f(x)] = δ_{fb} xⁿ φ_a(x)`
and `[P₍₀₎, φ_f(x)] = ε₂ ∂φ_f(x)`. Then `φ` is a line of the second kind that ends from the right. -/
theorem isInsertion_rightEnd_of_zeroMode (hJ : ∀ (a b : I) (n : ℤ) (f : I) (i : ℤ) (v : M),
      modeJ ε₁ ε₃ c N a b n (φ (f, i) v) = φ (f, i) (modeJ ε₁ ε₃ c M a b n v) + dl R f b • φ (a, i - n) v)
    (hP : ∀ (f : I) (i : ℤ) (v : M), VertexModule.act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) (φ (f, i) v) =
      φ (f, i) (VertexModule.act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) v) +
        (ε₂ * ((i : R) + 1 + s)) • φ (f, i + 1) v) :
    IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c M) (modeOperators ε₁ ε₃ c N)
      (rightEnd ε₂ ε₂ s (kindData false 0)) (fieldOp φ) := by
  -- the normally ordered product of the currents and the field
  let K : ℕ → I → ℤ → M → N := fun k f i v => ∑ m ∈ range k, ∑ h,
    (φ (h, i + 1 + m) (modeJ ε₁ ε₃ c M f h m v) + modeJ ε₁ ε₃ c N f h (-1 - m) (φ (h, i - m) v))
  have h1 : ∀ (a b f : I) (i : ℤ) (v : M) (k : ℕ), squareSum ε₁ ε₃ c a b k (φ (f, i) v) =
      φ (f, i) (squareSum ε₁ ε₃ c a b k v) + ∑ m ∈ range k,
        (φ (a, i + 1 + m) (modeJ ε₁ ε₃ c M f b m v) +
          dl R f b • ∑ h, modeJ ε₁ ε₃ c N a h (-1 - m) (φ (h, i - m) v)) := fun a b f i v k => by
    rw [squareSum, squareSum, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have e : ∀ h, modeJ ε₁ ε₃ c N a h (-1 - m) (modeJ ε₁ ε₃ c N h b m (φ (f, i) v)) =
        φ (f, i) (modeJ ε₁ ε₃ c M a h (-1 - m) (modeJ ε₁ ε₃ c M h b m v)) +
          (dl R f h • φ (a, i + 1 + m) (modeJ ε₁ ε₃ c M h b m v) +
            dl R f b • modeJ ε₁ ε₃ c N a h (-1 - m) (φ (h, i - m) v)) := fun h => by
      rw [hJ, map_add, hJ, map_smul, show i - (-1 - (m : ℤ)) = i + 1 + m by ring]
      abel
    simp only [e, Finset.sum_add_distrib, map_sum, ← Finset.smul_sum, sum_dl_smul]
  -- the equation with `P₍₀₎` is an equation of first order
  have h2 : ∀ (f : I) (i : ℤ) (v : M), ∀ᶠ k : ℕ in atTop,
      ε₁ • K k f i v = -((ε₂ * ((i : R) + 1 + s)) • φ (f, i + 1) v) := fun f i v => by
    filter_upwards [eventually_preStress_eq hN (φ (f, i) v), eventually_preStress_eq hM v] with k hk hk'
    have e := hP f i v
    rw [hk, hk', ← sub_eq_iff_eq_add'] at e
    rw [← e, map_neg, map_smul, map_sum]
    simp only [h1, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := range k), Finset.sum_comm (s := Finset.univ) (t := range k)]
    simp only [K, Finset.sum_add_distrib, sum_dl_smul]
    module
  refine isInsertion_rightEnd_iff.mpr ⟨fun a b n f i v => ?_, fun f i v => hP f i v, fun a b _ f i v => ?_⟩
  · rw [hJ, sum_kindData_false', zero_mul, zero_smul, add_zero, dl_comm b f, sub_neg_eq_add]
  · filter_upwards [eventually_chargeOp_eq hN a b (φ (f, i) v), eventually_chargeOp_eq hM a b v, h2 a i v]
      with k hk hk' hk''
    simp only [hk, hk', h1, sum_kindData_false', zero_mul, zero_smul, add_zero, dl_comm b f, map_neg, map_smul]
    have e : (ε₂ * ((i : R) + 1 + s)) • -(dl R f b • φ (a, i + 1) v) = dl R f b • ε₁ • K k a i v := by
      rw [hk'']; module
    rw [e]
    simp only [K, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.smul_sum,
      sum_dl_smul']
    module

end ZeroModes

/-! ### Modules of the currents -/

section Modules

variable [Nontrivial I] {ε₁ ε₃ c α : R} (hε₁ : IsUnit ε₁) (hα : ε₁ * α = ε₃) (hc : ε₁ * c = 1)

section General

variable {M : Type*} [AddCommGroup M] [Module R M] [VertexModule R (currentOPE I α).Voa M]

/-- The modes `J^{ab}_n` on a module of the currents. -/
theorem modeJ_currentModule (a b : I) (n : ℤ) (x : M) : letI := currentModule (I := I) hε₁ hα hc M
    MatW1Inf.modeJ ε₁ ε₃ c M a b n x = genMode (D := currentOPE I α) M (a, b) n x := by
  change VertexModule.act (R := R) n (currentHom hε₁ hα hc (MatW1Inf.gen ε₁ ε₃ c 0 a b)) x = _
  rw [currentHom_gen_zero]

/-- The modes of the generators of higher weight vanish on a module of the currents. -/
theorem act_gen_succ_currentModule (s : ℕ) (a b : I) (n : ℤ) (x : M) :
    (currentModule (I := I) hε₁ hα hc M).act n (MatW1Inf.gen ε₁ ε₃ c (s + 1) a b) x = 0 := by
  change VertexModule.act (R := R) n (currentHom hε₁ hα hc (MatW1Inf.gen ε₁ ε₃ c (s + 1) a b)) x = _
  rw [currentHom_gen_succ, map_zero, LinearMap.zero_apply]

variable (ε₂ : Rˣ) {w : I → M}
  (hw : ∀ (a b : I) (n : ℤ), 0 < n → ∀ f, genMode (D := currentOPE I α) M (a, b) n (w f) = 0)
include hw

/-- **Multiplets of `φ⁻` in modules of the currents.** Let `M` be a module of the currents, and let `w_f`, `f ∈ I`, be
vectors of `M` with `J^{ab}_n w_f = 0` for `n > 0` and `J^{ab}_0 w_f = -δ_{fa} w_b`. They are a multiplet of `φ⁻` of the
second kind. The relation at level one is the equation of Knizhnik and Zamolodchikov. -/
theorem isLeftMultiplet_currentModule
    (h0 : ∀ a b f, genMode (D := currentOPE I α) M (a, b) 0 (w f) = -(dl R f a • w b)) :
    letI := currentModule (I := I) hε₁ hα hc M
    IsLeftMultiplet ε₁ ε₂ ε₃ c (ε₂ : R) (kindData false 0) w := by
  let := currentModule (I := I) hε₁ hα hc M
  exact isLeftMultiplet_of_act_gen_one (v := 0)
    (fun a b n hn f => (modeJ_currentModule hε₁ hα hc a b n _).trans (hw a b n hn f))
    (fun a b f => (modeJ_currentModule hε₁ hα hc a b 0 _).trans (h0 a b f)) fun a b f => by
      rw [Pi.zero_apply, smul_zero]; exact act_gen_succ_currentModule hε₁ hα hc 0 a b 0 _

/-- **Multiplets of `φ⁺` in modules of the currents.** Let `M` be a module of the currents, and let `w_f`, `f ∈ I`, be
vectors of `M` with `J^{ab}_n w_f = 0` for `n > 0` and `J^{ab}_0 w_f = δ_{bf} w_a`. They are a multiplet of `φ⁺` of the
second kind. The relation at level one is the equation of Knizhnik and Zamolodchikov. -/
theorem isRightMultiplet_currentModule
    (h0 : ∀ a b f, genMode (D := currentOPE I α) M (a, b) 0 (w f) = dl R b f • w a) :
    letI := currentModule (I := I) hε₁ hα hc M
    IsRightMultiplet ε₁ ε₂ ε₃ c (ε₂ : R) (kindData false 0) w := by
  let := currentModule (I := I) hε₁ hα hc M
  exact isRightMultiplet_of_act_gen_one (v := 0)
    (fun a b n hn f => (modeJ_currentModule hε₁ hα hc a b n _).trans (hw a b n hn f))
    (fun a b f => (modeJ_currentModule hε₁ hα hc a b 0 _).trans (h0 a b f)) fun a b f => by
      rw [Pi.zero_apply, smul_zero]; exact act_gen_succ_currentModule hε₁ hα hc 0 a b 0 _

end General

variable (ε₂ : Rˣ) (M : Type*) [AddCommGroup M] [Module R M] [VertexModule R (currentOPE I α).Voa M]

/-- **The translation operator** `D = ε₂⁻¹P₍₀₎` on a module of the currents. -/
def currentTranslation : Module.End R M :=
  letI := currentModule (I := I) hε₁ hα hc M
  MatW1Inf.translationOp (I := I) ε₁ ε₂ ε₃ c M

variable (hε : (Fintype.card I : R) * ε₁ + ε₂ + ε₃ = 0)

include hε in
/-- The commutator of `D` with the modes of all vectors: `[D, a₍ₙ₎] = -n a₍ₙ₋₁₎`. -/
theorem currentTranslation_act (a : (currentOPE I α).Voa) (n : ℤ) (x : M) :
    currentTranslation (I := I) hε₁ hα hc ε₂ M (VertexModule.act (R := R) n a x) =
      VertexModule.act (R := R) n a (currentTranslation (I := I) hε₁ hα hc ε₂ M x) -
        (n : R) • VertexModule.act (R := R) (n - 1) a x := by
  obtain ⟨b, rfl⟩ := currentHom_surjective (I := I) hε₁ hα hc a
  let := currentModule (I := I) hε₁ hα hc M
  exact MatW1Inf.translationOp_act hε b n x

/-- The operator `P₍₀₎` is `ε₂D`. -/
theorem act_preStress_currentModule (x : M) :
    (currentModule (I := I) hε₁ hα hc M).act 0 (MatW1Inf.preStress (I := I) ε₁ ε₃ c) x =
      (ε₂ : R) • currentTranslation (I := I) hε₁ hα hc ε₂ M x := by
  let := currentModule (I := I) hε₁ hα hc M
  exact (MatW1Inf.smul_translationOp x).symm

attribute [local instance] VertexModule.adjoint

include hε in
/-- On the vertex algebra of the currents `D` is the translation operator. -/
theorem currentTranslation_adjoint (x : (currentOPE I α).Voa) :
    currentTranslation (I := I) hε₁ hα hc ε₂ (currentOPE I α).Voa x = T (𝕜 := R) x := by
  obtain ⟨b, rfl⟩ := currentHom_surjective (I := I) hε₁ hα hc x
  change ((ε₂⁻¹ : Rˣ) : R) • prod (𝕜 := R) 0 (currentHom hε₁ hα hc (MatW1Inf.preStress ε₁ ε₃ c))
    (currentHom hε₁ hα hc b) = _
  rw [← VertexAlgHom.map_prod, MatW1Inf.preStress_prod_zero, map_smul, VertexAlgHom.map_T, smul_smul,
    MatW1Inf.eps₂_eq hε, Units.inv_mul, one_smul]

end Modules

/-! ### Both degenerate fields of the second kind -/

section Lines

variable [Nontrivial I] {ε₁ ε₃ c α : R} (hε₁ : IsUnit ε₁) (hα : ε₁ * α = ε₃) (hc : ε₁ * c = 1) (ε₂ : Rˣ)

section Primary

variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [VertexModule R (currentOPE I α).Voa M] [VertexModule R (currentOPE I α).Voa N] {φ : I × ℤ → M →ₗ[R] N} {s : R}
  (hD : ∀ f i v, currentTranslation (I := I) hε₁ hα hc ε₂ N (φ (f, i) v) =
    φ (f, i) (currentTranslation (I := I) hε₁ hα hc ε₂ M v) + ((i : R) + 1 + s) • φ (f, i + 1) v)
include hD

/-- **Lines that end from the left.** Let `φ_f(x)` be a primary field between two modules of the currents that
transforms in the dual of the fundamental representation, `[J^{ab}_n, φ_f(x)] = -δ_{fa} xⁿ φ_b(x)`, and let
`[D, φ_f(x)] = ∂φ_f(x)`. Then `φ` is a line of the second kind that ends from the left. -/
theorem isInsertion_leftEnd_of_isPrimaryField (h : IsPrimaryField (dualRep I α 1) φ) :
    letI := currentModule (I := I) hε₁ hα hc M
    letI := currentModule (I := I) hε₁ hα hc N
    IsInsertion (MatW1Inf.chargeCoproduct ε₁) (MatW1Inf.modeOperators (I := I) ε₁ ε₃ c M)
      (MatW1Inf.modeOperators ε₁ ε₃ c N) (leftEnd (ε₂ : R) ε₂ s (kindData false 0)) (fieldOp φ) := by
  let := currentModule (I := I) hε₁ hα hc M
  let := currentModule (I := I) hε₁ hα hc N
  refine isInsertion_leftEnd_of_zeroMode (fun a b v => act_gen_succ_currentModule hε₁ hα hc 0 a b 0 v)
    (fun a b v => act_gen_succ_currentModule hε₁ hα hc 0 a b 0 v) (fun a b n f i v => ?_) fun f i v => ?_
  · refine (modeJ_currentModule hε₁ hα hc a b n _).trans ((h (a, b) n f i v).trans ?_)
    rw [linComb_dualRep, ← sub_eq_add_neg]
    exact congrArg₂ (· - ·) (congrArg _ (modeJ_currentModule hε₁ hα hc a b n v).symm) rfl
  · refine (act_preStress_currentModule hε₁ hα hc ε₂ _ _).trans ?_
    rw [hD, act_preStress_currentModule hε₁ hα hc ε₂, map_smul]
    module

/-- **Lines that end from the right.** Let `φ_f(x)` be a primary field between two modules of the currents that
transforms in the fundamental representation, `[J^{ab}_n, φ_f(x)] = δ_{fb} xⁿ φ_a(x)`, and let
`[D, φ_f(x)] = ∂φ_f(x)`. Then `φ` is a line of the second kind that ends from the right. -/
theorem isInsertion_rightEnd_of_isPrimaryField (h : IsPrimaryField (fundamentalRep I α 1) φ) :
    letI := currentModule (I := I) hε₁ hα hc M
    letI := currentModule (I := I) hε₁ hα hc N
    IsInsertion (MatW1Inf.chargeCoproduct ε₁) (MatW1Inf.modeOperators (I := I) ε₁ ε₃ c M)
      (MatW1Inf.modeOperators ε₁ ε₃ c N) (rightEnd (ε₂ : R) ε₂ s (kindData false 0)) (fieldOp φ) := by
  let := currentModule (I := I) hε₁ hα hc M
  let := currentModule (I := I) hε₁ hα hc N
  refine isInsertion_rightEnd_of_zeroMode (fun a b v => act_gen_succ_currentModule hε₁ hα hc 0 a b 0 v)
    (fun a b v => act_gen_succ_currentModule hε₁ hα hc 0 a b 0 v) (fun a b n f i v => ?_) fun f i v => ?_
  · refine (modeJ_currentModule hε₁ hα hc a b n _).trans ((h (a, b) n f i v).trans ?_)
    rw [linComb_fundamentalRep]
    exact congrArg₂ (· + ·) (congrArg _ (modeJ_currentModule hε₁ hα hc a b n v).symm) rfl
  · refine (act_preStress_currentModule hε₁ hα hc ε₂ _ _).trans ?_
    rw [hD, act_preStress_currentModule hε₁ hα hc ε₂, map_smul]
    module

end Primary

attribute [local instance] weylVertexModule

/-- The modes `J^{ab}_0` and `J^{ab}_n`, `n > 0`, on the lowest vectors of the module `M₊`. -/
private theorem modeJ_fundamentalVec (a b f : I) : letI := currentModule (I := I) hε₁ hα hc (FundamentalModule I α 1)
    MatW1Inf.modeJ ε₁ ε₃ c (FundamentalModule I α 1) a b 0 (fundamentalVec α 1 f) = dl R b f • fundamentalVec α 1 a ∧
      ∀ n : ℤ, 0 < n → MatW1Inf.modeJ ε₁ ε₃ c (FundamentalModule I α 1) a b n (fundamentalVec α 1 f) = 0 :=
  ⟨by rw [modeJ_currentModule, genMode_weylVec_zero, linComb_fundamentalRep, dl_comm],
    fun n hn => by rw [modeJ_currentModule, genMode_weylVec_pos _ _ _ hn]⟩

/-- **The lowest vectors `w_f` of the module `M₊` are a multiplet** of the second kind, of the sort of the fields that
end from the right: the relation at level one is the equation `ε₂ D w_f = -ε₁ ∑_h J^{fh}_{-1} w_h`. -/
theorem isRightMultiplet_fundamentalVec : letI := currentModule (I := I) hε₁ hα hc (FundamentalModule I α 1)
    IsRightMultiplet ε₁ ε₂ ε₃ c (ε₂ : R) (kindData false 0) (fundamentalVec (I := I) α 1) :=
  isRightMultiplet_currentModule hε₁ hα hc ε₂ (fun _ _ _ hn _ => genMode_weylVec_pos _ _ _ hn) fun a b f => by
    rw [genMode_weylVec_zero, linComb_fundamentalRep, dl_comm]

/-- The operator `D` on the lowest vectors: `D w_f = -(ε₁/ε₂) ∑_h J^{fh}_{-1} w_h`. -/
theorem currentTranslation_fundamentalVec (f : I) :
    currentTranslation (I := I) hε₁ hα hc ε₂ (FundamentalModule I α 1) (fundamentalVec α 1 f) =
      -(((ε₂⁻¹ : Rˣ) * ε₁ : R) • ∑ h, genMode (D := currentOPE I α) (FundamentalModule I α 1) (f, h) (-1)
        (fundamentalVec α 1 h)) := by
  let := currentModule (I := I) hε₁ hα hc (FundamentalModule I α 1)
  have h1 := MatW1Inf.act_preStress_zero (I := I) (ε₁ := ε₁) (ε₃ := ε₃) (c := c) (x := fundamentalVec α 1 f)
    fun a b n hn => (modeJ_fundamentalVec hε₁ hα hc a b f).2 n hn
  rw [Finset.sum_eq_zero fun (a : I) _ => act_gen_succ_currentModule hε₁ hα hc 0 a a 0 (fundamentalVec α 1 f),
    zero_sub] at h1
  simp only [fun a b => (modeJ_fundamentalVec hε₁ hα hc a b f).1, map_smul, dl_comm (R := R) _ f] at h1
  change ((ε₂⁻¹ : Rˣ) : R) • VertexModule.act (R := R) 0 (MatW1Inf.preStress (I := I) ε₁ ε₃ c)
    (fundamentalVec α 1 f) = _
  rw [h1]
  simp only [← Finset.smul_sum, sum_dl_smul, smul_neg, smul_smul]
  refine congrArg (fun x => -(_ • x)) (Finset.sum_congr rfl fun h _ => ?_)
  exact modeJ_currentModule hε₁ hα hc f h (-1) _

attribute [local instance] VertexModule.adjoint

/-- **Both degenerate fields of the second kind exist for one copy of the currents, and their product is in the channel
of the vacuum.** Let `ε₁` and `ε₂` be invertible, `Kε₁ + ε₂ + ε₃ = 0`, `c = 1/ε₁` and `λ = ε₃/ε₂`, and let `λ - m` be
invertible for `m = 0, 1, 2, …`. Let `V` be the vertex algebra of the currents of `𝔤𝔩(I)` at the level `α = ε₃/ε₁`,
and let `M₊` be the module that is induced from the fundamental representation, with the lowest vectors `w_f`. There are
two lines of the second kind, `φ⁻_f(x) : M₊ → V`, which ends from the left, and `φ⁺_g(x) : V → M₊`, which ends from the
right, with

`φ⁺_g(0)|0⟩ = w_g`   and   `φ⁻_f(x) φ⁺_g(x') = (x - x')^{-1-λ} (δ_{fg} + O(x - x'))`. -/
theorem exists_degenerateFields_current (hε : (Fintype.card I : R) * ε₁ + ε₂ + ε₃ = 0)
    (hu : ∀ m : ℕ, IsUnit (((ε₂⁻¹ : Rˣ) : R) * ε₃ - m)) :
    letI := currentModule (I := I) hε₁ hα hc (currentOPE I α).Voa
    letI := currentModule (I := I) hε₁ hα hc (FundamentalModule I α 1)
    ∃ (φ : I × ℤ → FundamentalModule I α 1 →ₗ[R] (currentOPE I α).Voa)
      (χ : I × ℤ → (currentOPE I α).Voa →ₗ[R] FundamentalModule I α 1),
      IsInsertion (MatW1Inf.chargeCoproduct ε₁) (MatW1Inf.modeOperators (I := I) ε₁ ε₃ c (FundamentalModule I α 1))
        (MatW1Inf.modeOperators ε₁ ε₃ c (currentOPE I α).Voa)
          (leftEnd (ε₂ : R) ε₂ (-(1 + ((ε₂⁻¹ : Rˣ) : R) * ε₃)) (kindData false 0)) (fieldOp φ) ∧
      IsInsertion (MatW1Inf.chargeCoproduct ε₁) (MatW1Inf.modeOperators (I := I) ε₁ ε₃ c (currentOPE I α).Voa)
        (MatW1Inf.modeOperators ε₁ ε₃ c (FundamentalModule I α 1)) (rightEnd (ε₂ : R) ε₂ 0 (kindData false 0))
          (fieldOp χ) ∧
      (∀ g, χ (g, 0) (vac (𝕜 := R)) = fundamentalVec α 1 g ∧ ∀ i < 0, χ (g, i) (vac (𝕜 := R)) = 0) ∧
      ∀ f g, ∃ h : IsVacuumChannel (fun i => φ (f, i)) (fun j => χ (g, j)) (1 + ((ε₂⁻¹ : Rˣ) : R) * ε₃),
        ∀ i, fusion h 0 (i, 0) = if i = 0 then dl R f g • LinearMap.id else 0 := by
  -- the parameters of the equation of Knizhnik and Zamolodchikov are `κ = ε₁/ε₂` and `λ = ε₃/ε₂`
  have hK : 1 + ((ε₂⁻¹ : Rˣ) : R) * ε₃ + ((ε₂⁻¹ : Rˣ) : R) * ε₁ * Fintype.card I = 0 := by
    linear_combination ((ε₂⁻¹ : Rˣ) : R) * hε - Units.inv_mul ε₂
  have hD := currentTranslation_act (I := I) hε₁ hα hc ε₂ (FundamentalModule I α 1) hε
  obtain ⟨φ, ⟨h1, h2, h3, h4⟩, -⟩ := existsUnique_dualField (currentTranslation_fundamentalVec hε₁ hα hc ε₂) hD hK
    (by rw [mul_assoc, hα]) hu
  refine ⟨φ, fun y => fieldOfVector (V := (currentOPE I α).Voa) (currentTranslation hε₁ hα hc ε₂ _) y.2
    (fundamentalVec α 1 y.1), ?_, ?_, fun g => ⟨fieldOfVector_zero_vac _, fun i hi => fieldOfVector_vac_of_neg hi _⟩,
      exists_isVacuumChannel_dualField hD h1 h2 h3 h4⟩
  · exact isInsertion_leftEnd_of_isPrimaryField hε₁ hα hc ε₂
      (fun f i v => by rw [currentTranslation_adjoint hε₁ hα hc ε₂ hε, h2]) h1
  · exact isInsertion_rightEnd_of_isPrimaryField hε₁ hα hc ε₂ (fun f i v => by
      rw [currentTranslation_adjoint hε₁ hα hc ε₂ hε, add_zero]
      exact translate_fieldOfVector hD i _ v)
      (isPrimaryField_fieldOfVector hD (fun a _ hn f => genMode_weylVec_pos _ a f hn) fun a f =>
        genMode_weylVec_zero _ a f)

end Lines

/-! ### The pair of degenerate fields -/

section Pair

open MatW1Inf

variable [Nontrivial I] {ε₁ c α : R} {ε₂ ε₃ : Rˣ} (hε₁ : IsUnit ε₁) (hα : ε₁ * α = ε₃) (hc : ε₁ * c = 1)
  (hε : (Fintype.card I : R) * ε₁ + ε₂ + ε₃ = 0)

attribute [local instance] weylVertexModule VertexModule.adjoint

/-- **Both degenerate fields of the second kind for one copy of the currents, and their operator product.** Let
`Kε₁ + ε₂ + ε₃ = 0`, let `ε₁`, `ε₂`, `ε₃` be invertible, and let `c = 1/ε₁`. The exponent of the Miura operator of the
second kind is then `λ = ε₃/ε₂`; let `λ - m` be invertible for `m = 0, 1, 2, …`. The two fields of the previous theorem
are a pair of degenerate fields of the second kind on the vacuum module `V` of the currents, with the module `M₊`
between them, and `φ⁺_g(0)|0⟩ = w_g`. So their operator product is

`φ⁻_f(x) φ⁺_g(x') = (x - x')^{-1-λ} ∑_d (x' - x)^d W_d^{fg}(x)`,

where `W_d^{fg} = t_d^{fg}/((-ε₂)^d λ(λ-1)⋯(λ-d+1))` is the image in `V` of the vector `pairField` of `W_{1+∞}`, and the
`t_d^{fg}` are the coefficients of the Miura operator. -/
theorem exists_isDegeneratePair_current (hu : ∀ m : ℕ, IsUnit (kindExponent ε₁ ε₂ ε₃ c false - m)) :
    letI := currentModule (I := I) hε₁ hα hc (currentOPE I α).Voa
    letI := currentModule (I := I) hε₁ hα hc (FundamentalModule I α 1)
    ∃ (φ : I × ℤ → FundamentalModule I α 1 →ₗ[R] (currentOPE I α).Voa)
      (χ : I × ℤ → (currentOPE I α).Voa →ₗ[R] FundamentalModule I α 1)
      (h : IsDegeneratePair ε₁ ε₂ ε₃ c false (-(1 + kindExponent ε₁ ε₂ ε₃ c false)) 0 φ χ),
      (∀ g, χ (g, 0) (vac (𝕜 := R)) = fundamentalVec α 1 g) ∧
      ∀ f g i d, fusion (h.channel f g) 0 (i, d) =
        VertexModule.act (R := R) (-i - 1) (pairField ε₁ ε₂ ε₃ hε c false d f g) := by
  let := currentModule (I := I) hε₁ hα hc (currentOPE I α).Voa
  let := currentModule (I := I) hε₁ hα hc (FundamentalModule I α 1)
  have hlam : kindExponent ε₁ ε₂ ε₃ c false = ((ε₂⁻¹ : Rˣ) : R) * ε₃ := by
    rw [kindExponent, kindMass, ite_eq_right Bool.false_ne_true]
    linear_combination ((ε₂⁻¹ : Rˣ) : R) * ε₃ * hc
  obtain ⟨φ, χ, h1, h2, h3, h4⟩ := exists_degenerateFields_current (I := I) hε₁ hα hc ε₂ hε fun m => hlam ▸ hu m
  rw [← hlam] at h1
  simp only [← hlam] at h4
  have h : IsDegeneratePair ε₁ ε₂ ε₃ c false (-(1 + kindExponent ε₁ ε₂ ε₃ c false)) 0 φ χ :=
    { left := h1
      right := h2
      channel := fun f g => (h4 f g).1
      exponents := by rw [add_zero, neg_add_cancel]
      leading := fun f g i => ((h4 f g).2 i).trans (ite_dl_smul_id f g i) }
  exact ⟨φ, χ, h, fun g => (h3 g).1, fusion_eq_pairField hε hu h⟩

/-- **The correlators of `n` pairs of degenerate fields on the vacuum module of the currents.** Let the parameters be as
in the previous theorem. For `i = 0, …, n-1` let `φᵢ(x)χᵢ(x')` be the product of a pair of degenerate fields of the
second kind on the vacuum module `V` of the currents, for example of the pair in the previous theorem. The vacuum
expectation value of the product of these `n` operators, without the factors `(xᵢ - x'ᵢ)^{-1-λ}`, is the matrix of
functions `pairCorrelator` for `n` pairs of the second kind: the coefficients of `∏ᵢ xᵢ^{eᵢ} (x'ᵢ - xᵢ)^{dᵢ}` agree, if
the functions are expanded in the region `|x₀| < |x₁| < ⋯`. -/
theorem coeff_expand_pairCorrelator_current (hu : ∀ m : ℕ, IsUnit (kindExponent ε₁ ε₂ ε₃ c false - m)) {n : ℕ}
    {s s' : Fin n → R} {N : Fin n → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    [∀ i, VertexModule R (MatW1Inf I R ε₁ (ε₃ : R) c) (N i)] {φ : ∀ i, I × ℤ → N i →ₗ[R] (currentOPE I α).Voa}
    {χ : ∀ i, I × ℤ → (currentOPE I α).Voa →ₗ[R] N i} :
    letI := currentModule (I := I) hε₁ hα hc (currentOPE I α).Voa
    ∀ (h : ∀ i, IsDegeneratePair ε₁ ε₂ ε₃ c false (s i) (s' i) (φ i) (χ i)) (x y : Fin n → I) (e : Fin n → ℤ)
      (d : Fin n → ℕ), (expand R n (pairCorrelator ε₁ ε₂ ε₃ hε c (fun _ => false) d x y)).coeff e =
        voaVacExp (currentOPE_isLie α) (Fin.foldl n (fun v i =>
          fusion ((h i).channel (x i) (y i)) (s' i) (e i, d i) v) (vac (𝕜 := R))) := by
  let := currentModule (I := I) hε₁ hα hc (currentOPE I α).Voa
  intro h x y e d
  refine (coeff_expand_pairCorrelator hε (g := (currentHom hε₁ hα hc).toLinearMap)
    (VertexAlgHom.map_prod (currentHom hε₁ hα hc)) (voaVacExp_currentHom hε₁ hα hc) h
      (fun _ => hu) x y e d).trans ?_
  congr 2
  exact VertexAlgHom.map_vac _

end Pair

/-! ### The first kind -/

section FirstKind

open MatW1Inf

variable [Nontrivial I] {ε₁ c c' α : R} {ε₂ ε₃ : Rˣ} (hε₁ : IsUnit ε₁) (hα : ε₁ * α = ε₂) (hc' : ε₁ * c' = 1)
  (hc : (ε₃ : R) * c = ε₂ * c') (hε : (Fintype.card I : R) * ε₁ + ε₂ + ε₃ = 0)

attribute [local instance] weylVertexModule VertexModule.adjoint

/-- **Both degenerate fields of the first kind for one copy of the currents.** Let `Kε₁ + ε₂ + ε₃ = 0`, let `ε₁`, `ε₂`,
`ε₃` be invertible, and let `c = ε₂/(ε₁ε₃)`. The exponent of the Miura operator of the first kind is then `λ = ε₂/ε₃`;
let `λ - m` be invertible for `m = 0, 1, 2, …`. By the exchange of the two kinds the algebra acts on the modules of the
currents of `𝔤𝔩(I)` at the level `α = ε₂/ε₁`. The two primary fields of `exists_isDegeneratePair_current`, for this
level, are a pair of degenerate fields of the first kind. -/
theorem exists_isDegeneratePair_current_firstKind (hu : ∀ m : ℕ, IsUnit (kindExponent ε₁ ε₂ ε₃ c true - m)) :
    letI := currentModule (I := I) hε₁ hα hc' (currentOPE I α).Voa
    letI := currentModule (I := I) hε₁ hα hc' (FundamentalModule I α 1)
    letI := exchangeModule hε hc (M := (currentOPE I α).Voa)
    letI := exchangeModule hε hc (M := FundamentalModule I α 1)
    ∃ (φ : I × ℤ → FundamentalModule I α 1 →ₗ[R] (currentOPE I α).Voa)
      (χ : I × ℤ → (currentOPE I α).Voa →ₗ[R] FundamentalModule I α 1),
      IsDegeneratePair ε₁ ε₂ ε₃ c true (-(1 + kindExponent ε₁ ε₂ ε₃ c true)) 0 φ χ ∧
        ∀ g, χ (g, 0) (vac (𝕜 := R)) = fundamentalVec α 1 g := by
  let := currentModule (I := I) hε₁ hα hc' (currentOPE I α).Voa
  let := currentModule (I := I) hε₁ hα hc' (FundamentalModule I α 1)
  have e : kindExponent ε₁ ε₃ ε₂ c' false = kindExponent ε₁ ε₂ ε₃ c true := kindExponent_exchange hc false
  obtain ⟨φ, χ, h, h1, -⟩ := exists_isDegeneratePair_current (I := I) hε₁ hα hc' (by linear_combination hε)
    fun m => e ▸ hu m
  have h2 := (isDegeneratePair_exchange_iff hε hc).mpr h
  rw [e] at h2
  exact ⟨φ, χ, h2, h1⟩

end FirstKind

end RectangularW
