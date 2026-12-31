module

public import RectangularW.Degenerate.Multiplets
public import RectangularW.Sphere.MiuraOperators

import RectangularW.Degenerate.IrreducibleSpin
import RectangularW.Generation
import VertexAlgebraTools.Modules.ModesOfProducts
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Modules with the vectors of degenerate fields

Let `I` be a finite set with `K ≥ 2` elements, and let `Kε₁ + ε₂ + ε₃ = 0`. This file constructs modules of `W_{1+∞}`
with matrix coefficients that contain the vectors of degenerate fields, in the sense of
`RectangularW.Degenerate.Multiplets`. These are multiplets of `φ⁻` and of `φ⁺`, and there are two kinds: for the first
kind the mass is `ε₃` and the matrices are `X^{ab} = E_ba + (ε₁/ε₃) δ_ab`; for the second kind the mass is `ε₂` and
`X^{ab} = -E_ab`. The modules exist for all values of `ε₁` and `c`. The construction uses only operator products of the
generators, and no fields between modules.

* **Rows and columns of currents** (`isLeftMultiplet_row`, `isRightMultiplet_col`). Let `J` be a larger set of matrix
  indices, and let `o` be an index that is not in `I`. The algebra with the matrix indices in `J` and the same
  parameters `ε₁`, `ε₃`, `c` is a module of the algebra with the indices in `I` (`indexModule`). In it the vectors
  `u₀^{of}`, `f ∈ I`, are a multiplet of `φ⁻` of the second kind, and the vectors `u₀^{fo}` are a multiplet of `φ⁺` of
  the second kind:

  `J^{ab}_0 u₀^{of} = -δ_{fa} u₀^{ob}`,   `(u₁^{ab})₍₀₎ u₀^{of} = -δ_{fa} u₁^{ob}`,

  `J^{ab}_0 u₀^{fo} = δ_{fb} u₀^{ao}`,   `(u₁^{ab})₍₀₎ u₀^{fo} = δ_{fb} (u₁^{ao} + ε₃(ε₁c - 1) ∂u₀^{ao})`.
* **The exchange of the two kinds** (`exchangeModule`). Let `ε₂c' = ε₃c`. The composition of the duality and the
  conjugation is an isomorphism between the algebras with the parameters `(ε₁, ε₃, c)` and `(ε₁, ε₂, c')`, so every
  module of one of them is a module of the other one. A multiplet with the mass `e` and the matrices `X^{ab}` remains a
  multiplet of the same sort with the same mass, and its matrices are then `-(X^{ba} + (ε₁/ε₃) δ_ab ∑_d X^{dd})`
  (`IsLeftMultiplet.exchange`, `IsRightMultiplet.exchange`). In this way the two kinds are exchanged
  (`isLeftMultiplet_exchange_iff`, `isRightMultiplet_exchange_iff`).
* **Existence** (`exists_isLeftMultiplet`, `exists_isRightMultiplet`). For both kinds and for all parameters in a
  commutative `ℚ`-algebra for which `ε₂` and `ε₃` are units, there is a module with a multiplet of `φ⁻`, and one with a
  multiplet of `φ⁺`, whose vectors are linearly independent.
* **Tensor products** (`IsLeftMultiplet.tmul_left`, `IsRightMultiplet.tmul_right`). Let `s` be a vacuum vector in a
  module with the parameter `c₂`. If the vectors `w_f` are a multiplet of `φ⁻` in a module with the parameter `c₁`, then
  so are the vectors `w_f ⊗ s` in the tensor product, whose parameter is `c₁ + c₂`. For `φ⁺` this holds for the vectors
  `s ⊗ w_f`. The order of the factors matters, because the coproduct of `u₁` is not symmetric.

*Proof for the second kind.* On a vector that the modes `J^{ab}_n`, `n > 0`, annihilate, the operator `ε₂D = P₍₀₎` is
`∑ₐ (u₁^{aa})₍₀₎ - ε₁ ∑_{a,b} J^{ab}_{-1} J^{ba}_0` (`MatW1Inf.act_preStress_zero`). Insert this in the relation at
level one. For `J^{ab}_0 w_f = -δ_{fa} w_b` the terms with `J_{-1}` cancel, and the relation says
`(u₁^{ab})₍₀₎ w_f = δ_{fa} ∑_d (u₁^{dd})₍₀₎ w_b`. This is true if `(u₁^{ab})₍₀₎ w_f = δ_{fa} v_b` for all `a`, `b`, `f`,
with any vectors `v_b` (`isLeftMultiplet_of_act_gen_one`). For one copy of the currents, where `u₁ = 0`, it is true with
`v_b = 0`, see `RectangularW.Degenerate.CurrentFields`.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra MatW1Inf
open scoped TensorProduct

universe u v

variable {R : Type u} [CommRing R] [Algebra ℚ R]

variable {I : Type v} [DecidableEq I] [Fintype I] [Nontrivial I]

/-! ### Multiplets of the second kind -/

section SecondKind

variable {ε₁ : R} {ε₂ : Rˣ} {ε₃ c : R} {M : Type*} [AddCommGroup M] [Module R M]
  [VertexModule R (MatW1Inf I R ε₁ ε₃ c) M]

/-- **The operator `P₍₀₎` on a vector that the modes `J^{ab}_n`, `n > 0`, annihilate:**
`P₍₀₎x = ∑ₐ (u₁^{aa})₍₀₎x - ε₁ ∑_{a,b} J^{ab}_{-1} J^{ba}_0 x`. -/
theorem MatW1Inf.act_preStress_zero {x : M} (hx : ∀ (a b : I) (n : ℤ), 0 < n → modeJ ε₁ ε₃ c M a b n x = 0) :
    VertexModule.act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) x =
      ∑ a : I, VertexModule.act (R := R) 0 (gen ε₁ ε₃ c 1 a a) x -
        ε₁ • ∑ a : I, ∑ b, modeJ ε₁ ε₃ c M a b (-1) (modeJ ε₁ ε₃ c M b a 0 x) := by
  have h (a b : I) : VertexModule.act (R := R) 0
      (prod (𝕜 := R) (-1) (gen ε₁ ε₃ c 0 a b) (gen ε₁ ε₃ c 0 b a)) x =
        modeJ ε₁ ε₃ c M a b (-1) (modeJ ε₁ ε₃ c M b a 0 x) + modeJ ε₁ ε₃ c M b a (-1) (modeJ ε₁ ε₃ c M a b 0 x) :=
    act_zero_normal_of_positive (hx a b) (hx b a)
  simp only [preStress, map_add, map_sub, map_sum, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, act_zero_T, h, Finset.sum_add_distrib, Finset.sum_const_zero, smul_zero,
    add_zero]
  rw [Finset.sum_comm (f := fun a b => modeJ ε₁ ε₃ c M b a (-1) (modeJ ε₁ ε₃ c M a b 0 x))]
  have h2 := two_mul_ratHalf (R := R)
  linear_combination (norm := module)
    (-ε₁ • h2) • ∑ a : I, ∑ b, modeJ ε₁ ε₃ c M a b (-1) (modeJ ε₁ ε₃ c M b a 0 x)

variable {w v : I → M}

/-- **A criterion for multiplets of `φ⁻` of the second kind.** Let the modes `J^{ab}_n`, `n > 0`, annihilate the vectors
`w_f`, and let `J^{ab}_0 w_f = -δ_{fa} w_b`. If `(u₁^{ab})₍₀₎ w_f = δ_{fa} v_b` for all `a`, `b`, `f`, with some vectors
`v_b`, then the `w_f` are a multiplet. -/
theorem isLeftMultiplet_of_act_gen_one (hw : ∀ (a b : I) (n : ℤ), 0 < n → ∀ f, modeJ ε₁ ε₃ c M a b n (w f) = 0)
    (h0 : ∀ a b f, modeJ ε₁ ε₃ c M a b 0 (w f) = -(dl R f a • w b))
    (h1 : ∀ a b f, VertexModule.act (R := R) 0 (gen ε₁ ε₃ c 1 a b) (w f) = dl R f a • v b) :
    IsLeftMultiplet ε₁ ε₂ ε₃ c ε₂ (kindData false 0) w where
  positive := hw
  charge a b f := by rw [h0, sum_kindData_false, zero_mul, zero_smul, add_zero]
  null a b _ f := by
    -- the operator `P₍₀₎` on the vectors
    have h2 : VertexModule.act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) (w b) =
        v b + ε₁ • ∑ h, modeJ ε₁ ε₃ c M h b (-1) (w h) := by
      rw [act_preStress_zero fun a b n hn => hw a b n hn _]
      simp only [h0, h1, map_neg, map_smul, Finset.sum_neg_distrib, sum_dl_smul, smul_neg, sub_neg_eq_add]
    rw [h0, h1, map_neg, map_smul, smul_neg, smul_comm, smul_translationOp, h2]
    simp only [h0, map_neg, map_smul, Finset.sum_neg_distrib, ← Finset.smul_sum]
    module

/-- **A criterion for multiplets of `φ⁺` of the second kind.** Let the modes `J^{ab}_n`, `n > 0`, annihilate the vectors
`w_f`, and let `J^{ab}_0 w_f = δ_{bf} w_a`. If `(u₁^{ab})₍₀₎ w_f = δ_{bf} v_a` for all `a`, `b`, `f`, with some vectors
`v_a`, then the `w_f` are a multiplet. -/
theorem isRightMultiplet_of_act_gen_one (hw : ∀ (a b : I) (n : ℤ), 0 < n → ∀ f, modeJ ε₁ ε₃ c M a b n (w f) = 0)
    (h0 : ∀ a b f, modeJ ε₁ ε₃ c M a b 0 (w f) = dl R b f • w a)
    (h1 : ∀ a b f, VertexModule.act (R := R) 0 (gen ε₁ ε₃ c 1 a b) (w f) = dl R b f • v a) :
    IsRightMultiplet ε₁ ε₂ ε₃ c ε₂ (kindData false 0) w where
  positive := hw
  charge a b f := by rw [h0, sum_kindData_false', zero_mul, zero_smul, add_zero, neg_neg]
  null a b _ f := by
    -- the operator `P₍₀₎` on the vectors
    have h2 : VertexModule.act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) (w a) =
        v a - ε₁ • ∑ h, modeJ ε₁ ε₃ c M a h (-1) (w h) := by
      rw [act_preStress_zero fun a b n hn => hw a b n hn _]
      simp only [h0, h1, map_smul, sum_dl_smul']
      rw [Finset.sum_comm]
      simp only [sum_dl_smul']
    rw [h0, h1, map_smul, smul_comm, smul_translationOp, h2]
    simp only [h0, map_smul, ← Finset.smul_sum]
    module

end SecondKind

/-! ### Rows and columns of currents with one additional index -/

section Products

variable {ε₁ ε₃ c : R} {a b o f : I}

/-- `u₁^{ab}₍₀₎u₀^{of} = -δ_{fa} u₁^{ob}` for `o ≠ b` and `o ≠ f`. -/
theorem MatW1Inf.gen_one_zero_row (hb : o ≠ b) (hf : o ≠ f) :
    prod (𝕜 := R) 0 (gen ε₁ ε₃ c 1 a b) (gen ε₁ ε₃ c 0 o f) = -(dl R f a • gen ε₁ ε₃ c 1 o b) := by
  rw [gen_spinTwoOPE.two_zero, tail, tail, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, Finset.sum_singleton,
    gen_normal_comm o b a f, dl_ne hb, dl_ne hf, dl_comm a f]
  simp only [ite_true, pow_zero, descPoch_zero, Nat.cast_zero, sub_zero, map_sub, map_smul]
  module

/-- `u₁^{ab}₍₀₎u₀^{fo} = δ_{fb} (u₁^{ao} + ε₃(ε₁c - 1) ∂u₀^{ao})` for `o ≠ a` and `o ≠ f`. -/
theorem MatW1Inf.gen_one_zero_col (ha : o ≠ a) (hf : o ≠ f) :
    prod (𝕜 := R) 0 (gen ε₁ ε₃ c 1 a b) (gen ε₁ ε₃ c 0 f o) =
      dl R f b • (gen ε₁ ε₃ c 1 a o + (ε₃ * (ε₁ * c - 1)) • T (𝕜 := R) (gen ε₁ ε₃ c 0 a o)) := by
  rw [gen_spinTwoOPE.two_zero, tail, tail, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, Finset.sum_singleton,
    gen_normal_comm f b a o, dl_ne ha.symm, dl_ne hf.symm, show -1 - ((0 + 1 : ℕ) : ℤ) = -2 by norm_num,
    prod_neg_two_vac]
  simp only [ite_true, pow_zero, descPoch_zero, descPoch_succ_left, Nat.cast_zero, sub_zero, map_sub, map_smul,
    zero_add, pow_one]
  module

/-- The products `u₀^{ab}₍ₙ₎u₀^{fg}` with `n > 0` vanish if `δ_{ag}δ_{fb} = 0` and `δ_{ab}δ_{fg} = 0`. -/
private theorem prod_gen_pos {a b f g : I} (h1 : dl R a g * dl R f b = 0) (h2 : dl R a b * dl R f g = 0) {n : ℤ}
    (hn : 0 < n) : prod (𝕜 := R) n (gen ε₁ ε₃ c 0 a b) (gen ε₁ ε₃ c 0 f g) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m + 1 : ℕ) := ⟨(n - 1).toNat, by omega⟩
  cases m with
  | zero => rw [gen_matrixOPE.one_top 0, h1, h2, mul_zero, mul_zero, add_zero, mul_zero, zero_smul]
  | succ m => exact gen_matrixOPE.one_gt (by omega) _ _ _ _

end Products

section Rows

variable {ε₁ : R} {ε₂ : Rˣ} {ε₃ c : R} {J : Type*} [DecidableEq J] [Fintype J] [Nontrivial J] (ι : I ↪ J)

variable (ε₁ ε₃ c) in
/-- **The algebra for a larger index set as a module.** For an embedding `ι` of the index set `I` into `J`, the algebra
with the matrix indices in `J` is a module of the algebra with the matrix indices in `I` and the same parameters `ε₁`,
`ε₃`, `c`. The generator `uₛ^{ab}` acts by the products with `uₛ^{ι(a)ι(b)}`. -/
@[reducible] def indexModule : VertexModule R (MatW1Inf I R ε₁ ε₃ c) (MatW1Inf J R ε₁ ε₃ c) :=
  letI := VertexModule.adjoint R (MatW1Inf J R ε₁ ε₃ c)
  VertexModule.comap (indexMap ι)

/-- The action of the generators on the module `indexModule`. -/
theorem indexModule_act_gen (s : ℕ) (a b : I) (n : ℤ) (x : MatW1Inf J R ε₁ ε₃ c) :
    (indexModule ε₁ ε₃ c ι).act n (gen ε₁ ε₃ c s a b) x = prod (𝕜 := R) n (gen ε₁ ε₃ c s (ι a) (ι b)) x :=
  congrArg (fun y => prod (𝕜 := R) n y x) (indexMap_gen ι s a b)

variable {o : J} (ho : ∀ a, o ≠ ι a)
include ho

/-- **A row of currents.** Let `o` be an index of `J` that is not in the image of `I`. In the algebra with the indices
in `J`, regarded as a module of the algebra with the indices in `I`, the vectors `u₀^{of}`, `f ∈ I`, are a multiplet of
`φ⁻` of the second kind, for all values of `ε₁`, `ε₃` and `c`. -/
theorem isLeftMultiplet_row : letI := indexModule ε₁ ε₃ c ι
    IsLeftMultiplet ε₁ ε₂ ε₃ c ε₂ (kindData false 0) fun f : I => gen ε₁ ε₃ c 0 o (ι f) := by
  let := indexModule ε₁ ε₃ c ι
  refine isLeftMultiplet_of_act_gen_one (v := fun b => -gen ε₁ ε₃ c 1 o (ι b)) (fun a b n hn f => ?_) (fun a b f => ?_)
    fun a b f => ?_
  · exact (indexModule_act_gen ι 0 a b n _).trans
      (prod_gen_pos (by rw [dl_ne (ho b), mul_zero]) (by rw [dl_ne (ho f), mul_zero]) hn)
  · refine (indexModule_act_gen ι 0 a b 0 _).trans ?_
    rw [gen_matrixOPE.one_zero, dl_ne (ho b), dl_embedding, zero_smul, zero_sub, dl_comm]
  · refine (indexModule_act_gen ι 1 a b 0 _).trans ?_
    rw [gen_one_zero_row (ho b) (ho f), dl_embedding, smul_neg]

/-- **A column of currents.** Let `o` be an index of `J` that is not in the image of `I`. In the algebra with the
indices in `J`, regarded as a module of the algebra with the indices in `I`, the vectors `u₀^{fo}`, `f ∈ I`, are a
multiplet of `φ⁺` of the second kind, for all values of `ε₁`, `ε₃` and `c`. -/
theorem isRightMultiplet_col : letI := indexModule ε₁ ε₃ c ι
    IsRightMultiplet ε₁ ε₂ ε₃ c ε₂ (kindData false 0) fun f : I => gen ε₁ ε₃ c 0 (ι f) o := by
  let := indexModule ε₁ ε₃ c ι
  refine isRightMultiplet_of_act_gen_one
    (v := fun a => gen ε₁ ε₃ c 1 (ι a) o + (ε₃ * (ε₁ * c - 1)) • T (𝕜 := R) (gen ε₁ ε₃ c 0 (ι a) o))
    (fun a b n hn f => ?_) (fun a b f => ?_) fun a b f => ?_
  · exact (indexModule_act_gen ι 0 a b n _).trans
      (prod_gen_pos (by rw [dl_ne (ho a).symm, zero_mul]) (by rw [dl_ne (ho f).symm, mul_zero]) hn)
  · refine (indexModule_act_gen ι 0 a b 0 _).trans ?_
    rw [gen_matrixOPE.one_zero, dl_ne (ho a).symm, dl_embedding, zero_smul, sub_zero, dl_comm]
  · refine (indexModule_act_gen ι 1 a b 0 _).trans ?_
    rw [gen_one_zero_col (ho a) (ho f), dl_embedding, dl_comm]

end Rows

/-! ### Tensor products with a vacuum vector -/

section Tensor

variable {ε₁ : R} {ε₂ : Rˣ} {ε₃ c₁ c₂ : R} {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [VertexModule R (MatW1Inf I R ε₁ ε₃ c₁) M] [VertexModule R (MatW1Inf I R ε₁ ε₃ c₂) N]

attribute [local instance] tensorModule

/-- **The zero modes of `u₁^{ab}` on `x ⊗ y`**, if the modes `J^{ab}_n`, `n > 0`, annihilate `x` and `y`:
`(u₁^{ab})₍₀₎x ⊗ y + x ⊗ (u₁^{ab})₍₀₎y + ε₁ ∑_h (J^{ah}_0 x ⊗ J^{hb}_{-1} y + J^{ah}_{-1} x ⊗ J^{hb}_0 y)`. -/
theorem MatW1Inf.act_gen_one_tmul {x : M} {y : N}
    (hx : ∀ (a b : I) (n : ℤ), 0 < n → modeJ ε₁ ε₃ c₁ M a b n x = 0)
    (hy : ∀ (a b : I) (n : ℤ), 0 < n → modeJ ε₁ ε₃ c₂ N a b n y = 0) (a b : I) :
    VertexModule.act (R := R) 0 (gen ε₁ ε₃ (c₁ + c₂) 1 a b) (x ⊗ₜ[R] y) =
      VertexModule.act (R := R) 0 (gen ε₁ ε₃ c₁ 1 a b) x ⊗ₜ y +
        x ⊗ₜ VertexModule.act (R := R) 0 (gen ε₁ ε₃ c₂ 1 a b) y +
          ε₁ • ∑ h, (modeJ ε₁ ε₃ c₁ M a h 0 x ⊗ₜ[R] modeJ ε₁ ε₃ c₂ N h b (-1) y +
            modeJ ε₁ ε₃ c₁ M a h (-1) x ⊗ₜ[R] modeJ ε₁ ε₃ c₂ N h b 0 y) := by
  have h (f : I) : (VertexModule.tensor (R := R) (V := MatW1Inf I R ε₁ ε₃ c₁) (W := MatW1Inf I R ε₁ ε₃ c₂)).act 0
      (gen ε₁ ε₃ c₁ 0 a f ⊗ₜ[R] gen ε₁ ε₃ c₂ 0 f b) (x ⊗ₜ y) =
        modeJ ε₁ ε₃ c₁ M a f 0 x ⊗ₜ[R] modeJ ε₁ ε₃ c₂ N f b (-1) y +
          modeJ ε₁ ε₃ c₁ M a f (-1) x ⊗ₜ[R] modeJ ε₁ ε₃ c₂ N f b 0 y := by
    obtain ⟨k, h1, hk⟩ := ((eventually_act_tmul ε₁ ε₃ c₁ c₂ a f b x y).and (Filter.eventually_ge_atTop 1)).exists
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [h1, Finset.sum_range_succ', Finset.sum_eq_zero fun m _ => by
      rw [hx a f (m + 1 : ℕ) (by omega), hy f b (m + 1 : ℕ) (by omega), TensorProduct.zero_tmul,
        TensorProduct.tmul_zero, add_zero], zero_add, Nat.cast_zero, sub_zero]
  change (VertexModule.tensor (R := R) (V := MatW1Inf I R ε₁ ε₃ c₁) (W := MatW1Inf I R ε₁ ε₃ c₂)).act 0
    (coprod ε₁ ε₃ c₁ c₂ (gen ε₁ ε₃ (c₁ + c₂) 1 a b)) (x ⊗ₜ y) = _
  rw [coprod_gen_one]
  simp only [map_add, map_sub, map_smul, map_sum, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, VertexModule.tensor_act_left, VertexModule.tensor_act_right, act_zero_T,
    TensorProduct.tmul_zero, smul_zero, sub_zero, h]

/-- The operator of translation on a tensor product: `D(x ⊗ y) = Dx ⊗ y + x ⊗ Dy`. -/
theorem MatW1Inf.translationOp_tmul (x : M) (y : N) :
    translationOp (I := I) ε₁ ε₂ ε₃ (c₁ + c₂) (M ⊗[R] N) (x ⊗ₜ y) =
      translationOp (I := I) ε₁ ε₂ ε₃ c₁ M x ⊗ₜ y + x ⊗ₜ translationOp (I := I) ε₁ ε₂ ε₃ c₂ N y := by
  simp only [translationOp, LinearMap.smul_apply, act_preStress_tmul, smul_add, TensorProduct.smul_tmul',
    TensorProduct.tmul_smul]

variable {e : R} {s : N} (hJ : ∀ (a b : I) (n : ℤ), 0 ≤ n → modeJ ε₁ ε₃ c₂ N a b n s = 0)
  (hP : VertexModule.act (R := R) 0 (preStress (I := I) ε₁ ε₃ c₂) s = 0)
  (hu : ∀ a b : I, a ≠ b → VertexModule.act (R := R) 0 (gen ε₁ ε₃ c₂ 1 a b) s = 0)
  {F : Type*} [Fintype F] {X : I → I → Matrix F F R} {w : F → M}
include hJ hP hu

/-- **Multiplets of `φ⁻` at other levels.** Let the vectors `w_f` be a multiplet of `φ⁻` in a module with the parameter
`c₁`, and let `s` be a vector of a module with the parameter `c₂` that is annihilated by the modes `J^{ab}_n`, `n ≥ 0`,
by `P₍₀₎` and by `(u₁^{ab})₍₀₎`, `a ≠ b`, for example the vacuum. Then the vectors `w_f ⊗ s` are a multiplet of `φ⁻`
with the same mass and the same matrices in the tensor product, a module with the parameter `c₁ + c₂`. -/
theorem IsLeftMultiplet.tmul_left (h : IsLeftMultiplet ε₁ ε₂ ε₃ c₁ e X w) :
    IsLeftMultiplet ε₁ ε₂ ε₃ (c₁ + c₂) e X fun f => w f ⊗ₜ[R] s := by
  have hn : ∀ (a b : I) (n : ℤ), 0 ≤ n → ∀ x : M, modeJ ε₁ ε₃ (c₁ + c₂) (M ⊗[R] N) a b n (x ⊗ₜ s) =
      modeJ ε₁ ε₃ c₁ M a b n x ⊗ₜ s := fun a b n hn x => by
    rw [modeJ_tmul, hJ a b n hn, TensorProduct.tmul_zero, add_zero]
  have hD : translationOp (I := I) ε₁ ε₂ ε₃ c₂ N s = 0 := by rw [translationOp, LinearMap.smul_apply, hP, smul_zero]
  refine ⟨fun a b n h0 f => ?_, fun a b f => ?_, fun a b hab f => ?_⟩
  · rw [hn a b n h0.le, h.positive a b n h0, TensorProduct.zero_tmul]
  · rw [hn a b 0 le_rfl, h.charge, TensorProduct.sum_tmul]
    simp only [TensorProduct.smul_tmul']
  · rw [act_gen_one_tmul (fun a b n h0 => h.positive a b n h0 f) fun a b n h0 => hJ a b n h0.le, h.null a b hab,
      hu a b hab]
    simp only [hn _ _ 0 le_rfl, modeJ_tmul, translationOp_tmul, hD, hJ _ _ 0 le_rfl, TensorProduct.tmul_zero, add_zero,
      Finset.sum_add_distrib, TensorProduct.add_tmul, TensorProduct.neg_tmul, ← TensorProduct.smul_tmul',
      TensorProduct.sum_tmul, smul_add]
    abel

/-- **Multiplets of `φ⁺` at other levels.** Let the vectors `w_f` be a multiplet of `φ⁺` in a module with the parameter
`c₁`, and let `s` be a vector of a module with the parameter `c₂` as in `IsLeftMultiplet.tmul_left`. Then the vectors
`s ⊗ w_f` are a multiplet of `φ⁺` with the same mass and the same matrices in the tensor product, a module with the
parameter `c₂ + c₁`. -/
theorem IsRightMultiplet.tmul_right (h : IsRightMultiplet ε₁ ε₂ ε₃ c₁ e X w) :
    IsRightMultiplet ε₁ ε₂ ε₃ (c₂ + c₁) e X fun f => s ⊗ₜ[R] w f := by
  have hn : ∀ (a b : I) (n : ℤ), 0 ≤ n → ∀ x : M, modeJ ε₁ ε₃ (c₂ + c₁) (N ⊗[R] M) a b n (s ⊗ₜ x) =
      s ⊗ₜ modeJ ε₁ ε₃ c₁ M a b n x := fun a b n hn x => by
    rw [modeJ_tmul, hJ a b n hn, TensorProduct.zero_tmul, zero_add]
  have hD : translationOp (I := I) ε₁ ε₂ ε₃ c₂ N s = 0 := by rw [translationOp, LinearMap.smul_apply, hP, smul_zero]
  refine ⟨fun a b n h0 f => ?_, fun a b f => ?_, fun a b hab f => ?_⟩
  · rw [hn a b n h0.le, h.positive a b n h0, TensorProduct.tmul_zero]
  · rw [hn a b 0 le_rfl, h.charge, TensorProduct.tmul_neg, TensorProduct.tmul_sum]
    simp only [TensorProduct.tmul_smul]
  · rw [act_gen_one_tmul (fun a b n h0 => hJ a b n h0.le) fun a b n h0 => h.positive a b n h0 f, h.null a b hab,
      hu a b hab]
    simp only [hn _ _ 0 le_rfl, modeJ_tmul, translationOp_tmul, hD, hJ _ _ 0 le_rfl, TensorProduct.zero_tmul, zero_add,
      Finset.sum_add_distrib, TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_sum, smul_add]
    abel

end Tensor

section Vacuum

variable {ε₁ : R} {ε₂ : Rˣ} {ε₃ c₁ e : R} {M : Type*} [AddCommGroup M] [Module R M]
  [VertexModule R (MatW1Inf I R ε₁ ε₃ c₁) M] {F : Type*} [Fintype F] {X : I → I → Matrix F F R} {w : F → M} (c₂ : R)

/-- **The tensor product of a multiplet of `φ⁻` with the vacuum module.** If the vectors `w_f` are a multiplet of `φ⁻`
in a module with the parameter `c₁`, then for every `c₂` the vectors `w_f ⊗ |0⟩` are a multiplet of `φ⁻` with the same
mass and the same matrices in a module with the parameter `c₁ + c₂`. -/
theorem IsLeftMultiplet.tmul_vac (h : IsLeftMultiplet ε₁ ε₂ ε₃ c₁ e X w) :
    letI := VertexModule.adjoint R (MatW1Inf I R ε₁ ε₃ c₂)
    letI := tensorModule (I := I) ε₁ ε₃ c₁ c₂ M (MatW1Inf I R ε₁ ε₃ c₂)
    IsLeftMultiplet ε₁ ε₂ ε₃ (c₁ + c₂) e X fun f => w f ⊗ₜ[R] (vac (𝕜 := R) : MatW1Inf I R ε₁ ε₃ c₂) :=
  letI := VertexModule.adjoint R (MatW1Inf I R ε₁ ε₃ c₂)
  h.tmul_left (fun _ _ _ hn => prod_vac_nonneg _ _ hn) (prod_vac_nonneg _ _ le_rfl)
    fun _ _ _ => prod_vac_nonneg _ _ le_rfl

/-- **The tensor product of the vacuum module with a multiplet of `φ⁺`.** If the vectors `w_f` are a multiplet of `φ⁺`
in a module with the parameter `c₁`, then for every `c₂` the vectors `|0⟩ ⊗ w_f` are a multiplet of `φ⁺` with the same
mass and the same matrices in a module with the parameter `c₂ + c₁`. -/
theorem IsRightMultiplet.vac_tmul (h : IsRightMultiplet ε₁ ε₂ ε₃ c₁ e X w) :
    letI := VertexModule.adjoint R (MatW1Inf I R ε₁ ε₃ c₂)
    letI := tensorModule (I := I) ε₁ ε₃ c₂ c₁ (MatW1Inf I R ε₁ ε₃ c₂) M
    IsRightMultiplet ε₁ ε₂ ε₃ (c₂ + c₁) e X fun f => (vac (𝕜 := R) : MatW1Inf I R ε₁ ε₃ c₂) ⊗ₜ[R] w f :=
  letI := VertexModule.adjoint R (MatW1Inf I R ε₁ ε₃ c₂)
  h.tmul_right (fun _ _ _ hn => prod_vac_nonneg _ _ hn) (prod_vac_nonneg _ _ le_rfl)
    fun _ _ _ => prod_vac_nonneg _ _ le_rfl

end Vacuum

/-! ### The exchange of the two kinds -/

section Exchange

section Sums

variable {P Q : Type*} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q] (A : I → I → P →ₗ[R] Q)
  (B : I → I → P) (κ : R) {a b : I} (hab : a ≠ b)
include hab

omit [Algebra ℚ R] [Nontrivial I] in
/-- An entry off the diagonal of the product of two matrices to which multiples of the traces are added. The entries of
`A` are linear maps, and those of `B` are vectors. -/
theorem sum_exchange_left :
    ∑ h, (A b h + (κ * dl R b h) • ∑ d, A d d) (B h a + (κ * dl R h a) • ∑ d, B d d) =
      ∑ h, A b h (B h a) + κ • (A b a (∑ d, B d d) + ∑ d, A d d (B b a)) := by
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_add, map_smul, mul_smul,
    Finset.sum_add_distrib, smul_add, ← Finset.smul_sum, sum_dl_smul, sum_dl_smul', dl_ne hab.symm, zero_smul,
    smul_zero, add_zero]
  module

omit [Algebra ℚ R] [Nontrivial I] in
/-- The same product with the other order of the matrix indices. -/
theorem sum_exchange_right :
    ∑ h, (A h a + (κ * dl R h a) • ∑ d, A d d) (B b h + (κ * dl R b h) • ∑ d, B d d) =
      ∑ h, A h a (B b h) + κ • (A b a (∑ d, B d d) + ∑ d, A d d (B b a)) := by
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_add, map_smul, mul_smul,
    Finset.sum_add_distrib, smul_add, ← Finset.smul_sum, sum_dl_smul, sum_dl_smul', dl_ne hab.symm, zero_smul,
    smul_zero, add_zero]
  module

end Sums

variable {ε₁ : R} {ε₂ ε₃ : Rˣ} (hε : (Fintype.card I : R) * ε₁ + ε₂ + ε₃ = 0) {c c' : R} (hc : (ε₃ : R) * c = ε₂ * c')
  {M : Type*} [AddCommGroup M] [Module R M]

section Modes

variable [VertexModule R (MatW1Inf I R ε₁ (ε₂ : R) c') M]

/-- **The exchange of the two kinds.** Let `ε₂c' = ε₃c`. A module of the algebra with the parameters `(ε₁, ε₂, c')` is a
module of the algebra with the parameters `(ε₁, ε₃, c)`, through the isomorphism of the two algebras which is the
composition of the duality and the conjugation. -/
@[reducible] def exchangeModule : VertexModule R (MatW1Inf I R ε₁ (ε₃ : R) c) M :=
  VertexModule.comap (dualConjHom I (κ := ε₁ * (ε₃⁻¹ : Rˣ)) (Units.inv_mul_cancel_right _ _) ε₃.isUnit hε hc)

/-- The modes of weight one on the module `exchangeModule`:
`J^{ab}_n = -(J̃^{ba}_n + (ε₁/ε₃) δ_{ab} ∑_d J̃^{dd}_n)`, where `J̃` are the modes of the given module. -/
theorem modeJ_exchangeModule (a b : I) (n : ℤ) : letI := exchangeModule hε hc (M := M)
    modeJ ε₁ (ε₃ : R) c M a b n = -(modeJ ε₁ (ε₂ : R) c' M b a n +
      (ε₁ * (ε₃⁻¹ : Rˣ) * dl R b a) • ∑ d : I, modeJ ε₁ (ε₂ : R) c' M d d n) := by
  change VertexModule.act (R := R) n (dualConjHom I _ _ _ _ (gen ε₁ (ε₃ : R) c 0 a b)) = _
  rw [dualConjHom_gen_zero, dualOne, matTrace, map_neg, map_add, map_smul, map_sum, mul_comm (dl R b a)]
  rfl

/-- The operators of translation of the two modules agree. -/
theorem translationOp_exchangeModule : letI := exchangeModule hε hc (M := M)
    translationOp (I := I) ε₁ ε₂ (ε₃ : R) c M = translationOp (I := I) ε₁ ε₃ (ε₂ : R) c' M := by
  let := exchangeModule hε hc (M := M)
  have h1 := congrArg (fun y =>
      ((ε₂⁻¹ : Rˣ) * (ε₃⁻¹ : Rˣ) : R) • VertexModule.act (R := R) (M := M) 0 (conj ε₁ ε₂ c' y))
    (dualHom_preStress (I := I) (κ := ε₁ * (ε₃⁻¹ : Rˣ)) (Units.inv_mul_cancel_right _ _) ε₃.isUnit hε hc)
  simp only [map_smul, conj_preStress] at h1
  rw [smul_smul, smul_smul, mul_assoc, Units.inv_mul, mul_one, mul_right_comm, Units.inv_mul, one_mul] at h1
  exact h1

/-- The zero modes of `u₁^{ab}`, `a ≠ b`, on the module `exchangeModule`, applied to a vector that the positive modes of
weight one annihilate. -/
private theorem act_gen_one_exchangeModule {a b : I} (hab : a ≠ b) {x : M}
    (hx : ∀ (a b : I) (n : ℤ), 0 < n → modeJ ε₁ (ε₂ : R) c' M a b n x = 0) : letI := exchangeModule hε hc (M := M)
    VertexModule.act (R := R) 0 (gen ε₁ (ε₃ : R) c 1 a b) x =
      -VertexModule.act (R := R) 0 (gen ε₁ (ε₂ : R) c' 1 b a) x +
      ε₁ • ∑ h, modeJ ε₁ (ε₂ : R) c' M b h (-1) (modeJ ε₁ (ε₂ : R) c' M h a 0 x) +
      ε₁ • ∑ h, modeJ ε₁ (ε₂ : R) c' M h a (-1) (modeJ ε₁ (ε₂ : R) c' M b h 0 x) +
      ε₁ • (ε₁ * (ε₃⁻¹ : Rˣ)) • (modeJ ε₁ (ε₂ : R) c' M b a (-1) (∑ d : I, modeJ ε₁ (ε₂ : R) c' M d d 0 x) +
        ∑ d : I, modeJ ε₁ (ε₂ : R) c' M d d (-1) (modeJ ε₁ (ε₂ : R) c' M b a 0 x)) := by
  have h (a b a' b' : I) : VertexModule.act (R := R) 0
      (prod (𝕜 := R) (-1) (gen ε₁ (ε₂ : R) c' 0 a b) (gen ε₁ (ε₂ : R) c' 0 a' b')) x =
        modeJ ε₁ (ε₂ : R) c' M a b (-1) (modeJ ε₁ (ε₂ : R) c' M a' b' 0 x) +
          modeJ ε₁ (ε₂ : R) c' M a' b' (-1) (modeJ ε₁ (ε₂ : R) c' M a b 0 x) :=
    act_zero_normal_of_positive (hx a b) (hx a' b')
  change VertexModule.act (R := R) 0 (dualConjHom I _ _ _ _ (gen ε₁ (ε₃ : R) c 1 a b)) x = _
  rw [dualConjHom_gen_one, dualTwo, matMul, matTrace, dl_ne hab.symm, zero_smul, add_zero]
  simp only [map_add, map_sub, map_smul, map_sum, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, act_zero_T, smul_zero, sub_zero, add_zero, h, Finset.sum_add_distrib]
  module

variable {e : R}

/-- A space of vectors of the type of `φ⁻` with the mass `e` has the same type and the same mass in the module
`exchangeModule`. -/
theorem IsLeftSpace.exchange {F : Submodule R M} (h : IsLeftSpace (I := I) ε₁ ε₃ (ε₂ : R) c' e F) :
    letI := exchangeModule hε hc (M := M)
    IsLeftSpace (I := I) ε₁ ε₂ (ε₃ : R) c e F := by
  let := exchangeModule hε hc (M := M)
  refine ⟨fun a b n hn x hx => ?_, fun a b x hx => ?_, fun a b hab x hx => ?_⟩
  · simp only [modeJ_exchangeModule hε hc, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, h.positive _ _ n hn x hx, Finset.sum_const_zero, smul_zero, add_zero, neg_zero]
  · simp only [modeJ_exchangeModule hε hc, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sum_apply]
    exact neg_mem (add_mem (h.zeroMode_mem _ _ x hx) (F.smul_mem _ (sum_mem fun d _ => h.zeroMode_mem _ _ x hx)))
  · rw [act_gen_one_exchangeModule hε hc hab fun a b n hn => h.positive a b n hn x hx, h.null b a hab.symm x hx,
      translationOp_exchangeModule hε hc]
    have h1 := sum_exchange_left (fun p q => modeJ ε₁ (ε₂ : R) c' M p q (-1))
      (fun p q => modeJ ε₁ (ε₂ : R) c' M p q 0 x) (ε₁ * (ε₃⁻¹ : Rˣ)) hab
    simp only [modeJ_exchangeModule hε hc, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, map_neg, neg_neg, dl_ne hab.symm, mul_zero, zero_smul, add_zero] at h1 ⊢
    rw [h1]
    module

/-- A space of vectors of the type of `φ⁺` with the mass `e` has the same type and the same mass in the module
`exchangeModule`. -/
theorem IsRightSpace.exchange {F : Submodule R M} (h : IsRightSpace (I := I) ε₁ ε₃ (ε₂ : R) c' e F) :
    letI := exchangeModule hε hc (M := M)
    IsRightSpace (I := I) ε₁ ε₂ (ε₃ : R) c e F := by
  let := exchangeModule hε hc (M := M)
  refine ⟨fun a b n hn x hx => ?_, fun a b x hx => ?_, fun a b hab x hx => ?_⟩
  · simp only [modeJ_exchangeModule hε hc, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, h.positive _ _ n hn x hx, Finset.sum_const_zero, smul_zero, add_zero, neg_zero]
  · simp only [modeJ_exchangeModule hε hc, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sum_apply]
    exact neg_mem (add_mem (h.zeroMode_mem _ _ x hx) (F.smul_mem _ (sum_mem fun d _ => h.zeroMode_mem _ _ x hx)))
  · rw [act_gen_one_exchangeModule hε hc hab fun a b n hn => h.positive a b n hn x hx, h.null b a hab.symm x hx,
      translationOp_exchangeModule hε hc]
    have h1 := sum_exchange_right (fun p q => modeJ ε₁ (ε₂ : R) c' M p q (-1))
      (fun p q => modeJ ε₁ (ε₂ : R) c' M p q 0 x) (ε₁ * (ε₃⁻¹ : Rˣ)) hab
    simp only [modeJ_exchangeModule hε hc, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, map_neg, neg_neg, dl_ne hab.symm, mul_zero, zero_smul, add_zero] at h1 ⊢
    rw [h1]
    module

variable {F : Type*} [Fintype F] {X : I → I → Matrix F F R} {w : F → M}

/-- **Multiplets of `φ⁻` under the exchange of the kinds.** A multiplet of `φ⁻` with the mass `e` and the matrices
`X^{ab}` is a multiplet of `φ⁻` with the same mass and the matrices `-(X^{ba} + (ε₁/ε₃) δ_ab ∑_d X^{dd})` in the module
`exchangeModule`. -/
theorem IsLeftMultiplet.exchange (h : IsLeftMultiplet ε₁ ε₃ (ε₂ : R) c' e X w) :
    letI := exchangeModule hε hc (M := M)
    IsLeftMultiplet ε₁ ε₂ (ε₃ : R) c e (fun a b => -dualOne (ε₁ * (ε₃⁻¹ : Rˣ)) X b a) w := by
  let := exchangeModule hε hc (M := M)
  refine isLeftMultiplet_iff.mpr ⟨h.isLeftSpace.exchange hε hc, fun a b f => ?_⟩
  simp only [modeJ_exchangeModule hε hc, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, h.charge, dualOne, matTrace, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sum_apply, neg_smul, add_smul, Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_smul,
    smul_eq_mul, mul_smul, Finset.smul_sum]
  refine congrArg Neg.neg (congrArg _ (Finset.sum_comm.trans ?_))
  exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun d _ => by module

/-- **Multiplets of `φ⁺` under the exchange of the kinds.** A multiplet of `φ⁺` with the mass `e` and the matrices
`X^{ab}` is a multiplet of `φ⁺` with the same mass and the matrices `-(X^{ba} + (ε₁/ε₃) δ_ab ∑_d X^{dd})` in the module
`exchangeModule`. -/
theorem IsRightMultiplet.exchange (h : IsRightMultiplet ε₁ ε₃ (ε₂ : R) c' e X w) :
    letI := exchangeModule hε hc (M := M)
    IsRightMultiplet ε₁ ε₂ (ε₃ : R) c e (fun a b => -dualOne (ε₁ * (ε₃⁻¹ : Rˣ)) X b a) w := by
  let := exchangeModule hε hc (M := M)
  refine isRightMultiplet_iff.mpr ⟨h.isRightSpace.exchange hε hc, fun a b f => ?_⟩
  simp only [modeJ_exchangeModule hε hc, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, h.charge, dualOne, matTrace, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sum_apply, neg_smul, add_smul, Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_smul,
    smul_eq_mul, mul_smul, Finset.smul_sum, smul_neg]
  rw [← neg_add]
  refine congrArg Neg.neg (congrArg Neg.neg (congrArg _ (Finset.sum_comm.trans ?_)))
  exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun d _ => by module

end Modes

/-! ### The matrices of the two kinds -/

include hε in
omit [Algebra ℚ R] [Nontrivial I] in
/-- Under the exchange the matrices of each kind go over into those of the other kind. -/
theorem neg_dualOne_kindData (k : Bool) (a b : I) :
    -dualOne (ε₁ * (ε₃⁻¹ : Rˣ)) (kindData k (kindShift ε₁ ε₂ k)) b a = kindData (!k) (kindShift ε₁ ε₃ (!k)) a b := by
  cases k with
  | false =>
    simp only [dualOne, matTrace, kindData, kindMatrix, kindShift, Bool.not_false, Bool.false_eq_true, ite_false,
      ite_true, zero_mul, zero_smul, add_zero, Finset.sum_neg_distrib, Matrix.sum_single_one]
    rw [dl_comm b a]
    module
  | true =>
    have h1 : ε₁ * (ε₃⁻¹ : Rˣ) + ε₁ * (ε₂⁻¹ : Rˣ) + Fintype.card I * (ε₁ * (ε₃⁻¹ : Rˣ)) * (ε₁ * (ε₂⁻¹ : Rˣ)) = 0 := by
      refine ε₃.isUnit.mul_left_cancel (ε₂.isUnit.mul_left_cancel ?_)
      linear_combination ε₁ * hε + (ε₂ * ε₁ + Fintype.card I * ε₁ ^ 2 * (ε₂ * (ε₂⁻¹ : Rˣ))) * ε₃.mul_inv +
        (ε₃ * ε₁ + Fintype.card I * ε₁ ^ 2) * ε₂.mul_inv
    simp only [dualOne, matTrace, kindData, kindMatrix, kindShift, Bool.not_true, Bool.false_eq_true, ite_false,
      ite_true, zero_mul, zero_smul, add_zero, Finset.sum_add_distrib, Matrix.sum_single_one, dl_self, mul_one,
      Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R]
    linear_combination (norm := module) (-dl R b a * h1) • (1 : Matrix I I R)

omit [Algebra ℚ R] in
/-- The mass of a kind for the parameters `(ε₁, ε₂, c')` is the mass of the other kind for the parameters
`(ε₁, ε₃, c)`. -/
theorem kindMass_exchange (k : Bool) : kindMass ε₃ ε₂ k = kindMass ε₂ ε₃ (!k) := by cases k <;> rfl

/-- The exchange, applied twice, gives back the module. -/
theorem exchangeModule_exchangeModule [S : VertexModule R (MatW1Inf I R ε₁ (ε₂ : R) c') M] :
    (letI := exchangeModule hε hc (M := M); exchangeModule (by linear_combination hε) hc.symm (M := M)) = S :=
  vertexModule_ext fun n a x => congrArg (fun y => VertexModule.act (R := R) (M := M) n y x)
    (dualConjHom_dualConjHom _ _ _ _ _ ε₃.isUnit hε hc a)

variable [VertexModule R (MatW1Inf I R ε₁ (ε₂ : R) c') M] {k : Bool} {w : I → M}

/-- **The exchange of the two kinds for `φ⁻`.** A family of vectors is a multiplet of `φ⁻` of one kind for the algebra
with the parameters `(ε₁, ε₂, c')` if and only if it is a multiplet of `φ⁻` of the other kind for the algebra with the
parameters `(ε₁, ε₃, c)`, where `ε₂c' = ε₃c`. -/
theorem isLeftMultiplet_exchange_iff :
    (letI := exchangeModule hε hc (M := M);
      IsLeftMultiplet ε₁ ε₂ (ε₃ : R) c (kindMass ε₂ ε₃ (!k)) (kindData (!k) (kindShift ε₁ ε₃ (!k))) w) ↔
      IsLeftMultiplet ε₁ ε₃ (ε₂ : R) c' (kindMass ε₃ ε₂ k) (kindData k (kindShift ε₁ ε₂ k)) w := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · let := exchangeModule hε hc (M := M)
    have h1 := h.exchange (by linear_combination hε) hc.symm
    simp only [neg_dualOne_kindData (show (Fintype.card I : R) * ε₁ + ε₃ + ε₂ = 0 by linear_combination hε),
      Bool.not_not] at h1
    rw [exchangeModule_exchangeModule] at h1
    rw [kindMass_exchange]
    exact h1
  · have h1 := h.exchange hε hc
    simp only [neg_dualOne_kindData hε] at h1
    rw [← kindMass_exchange]
    exact h1

/-- **The exchange of the two kinds for `φ⁺`.** A family of vectors is a multiplet of `φ⁺` of one kind for the algebra
with the parameters `(ε₁, ε₂, c')` if and only if it is a multiplet of `φ⁺` of the other kind for the algebra with the
parameters `(ε₁, ε₃, c)`, where `ε₂c' = ε₃c`. -/
theorem isRightMultiplet_exchange_iff :
    (letI := exchangeModule hε hc (M := M);
      IsRightMultiplet ε₁ ε₂ (ε₃ : R) c (kindMass ε₂ ε₃ (!k)) (kindData (!k) (kindShift ε₁ ε₃ (!k))) w) ↔
      IsRightMultiplet ε₁ ε₃ (ε₂ : R) c' (kindMass ε₃ ε₂ k) (kindData k (kindShift ε₁ ε₂ k)) w := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · let := exchangeModule hε hc (M := M)
    have h1 := h.exchange (by linear_combination hε) hc.symm
    simp only [neg_dualOne_kindData (show (Fintype.card I : R) * ε₁ + ε₃ + ε₂ = 0 by linear_combination hε),
      Bool.not_not] at h1
    rw [exchangeModule_exchangeModule] at h1
    rw [kindMass_exchange]
    exact h1
  · have h1 := h.exchange hε hc
    simp only [neg_dualOne_kindData hε] at h1
    rw [← kindMass_exchange]
    exact h1

end Exchange

/-! ### Existence of modules with multiplets -/

section Existence

/-- The generators `u₀^{f(i)g(i)}` are linearly independent if the pairs `(f(i), g(i))` are different. -/
private theorem linearIndependent_gen {J κ : Type*} [DecidableEq J] {ε₁ ε₃ c : R} {f : κ → J × J}
    (hf : Function.Injective f) :
    LinearIndependent R fun i => (gen ε₁ ε₃ c 0 (f i).1 (f i).2 : MatW1Inf J R ε₁ ε₃ c) :=
  basis.linearIndependent.comp (fun i => {((0, (f i).1, (f i).2), 0)}) fun i j h => hf (by
    simpa [Prod.ext_iff] using Multiset.singleton_inj.mp h)

variable {ε₁ : R} {ε₂ ε₃ : Rˣ} (hε : (Fintype.card I : R) * ε₁ + ε₂ + ε₃ = 0) (c : R) (k : Bool)
include hε

/-- **Modules with a multiplet of `φ⁻`.** Let `ε₂` and `ε₃` be units in a commutative `ℚ`-algebra. For each of the two
kinds and for all values of `ε₁` and `c` there is a module of `W_{1+∞}` with matrix coefficients that contains a
multiplet of `φ⁻` of this kind whose vectors are linearly independent. -/
theorem exists_isLeftMultiplet : ∃ (M : Type (max u v)) (_ : AddCommGroup M) (_ : Module R M)
    (_ : VertexModule R (MatW1Inf I R ε₁ (ε₃ : R) c) M) (w : I → M), LinearIndependent R w ∧
      IsLeftMultiplet ε₁ ε₂ (ε₃ : R) c (kindMass ε₂ ε₃ k) (kindData k (kindShift ε₁ ε₃ k)) w := by
  -- the row with the additional index `none`
  have h1 (ε₂ ε₃ : Rˣ) (c : R) := isLeftMultiplet_row (ε₁ := ε₁) (ε₂ := ε₂) (ε₃ := (ε₃ : R)) (c := c)
    (Function.Embedding.some (α := I)) (o := none) fun a => (Option.some_ne_none a).symm
  have h2 (ε₃ : Rˣ) (c : R) := linearIndependent_gen (ε₁ := ε₁) (ε₃ := (ε₃ : R)) (c := c)
    (f := fun f : I => (none, some f)) fun f g h => by simpa using h
  cases k with
  | false => exact ⟨_, _, _, indexModule ε₁ (ε₃ : R) c Function.Embedding.some, _, h2 ε₃ c, h1 ε₂ ε₃ c⟩
  | true =>
    let := indexModule ε₁ (ε₂ : R) ((ε₂⁻¹ : Rˣ) * (ε₃ * c)) (Function.Embedding.some (α := I))
    exact ⟨_, _, _, exchangeModule hε (Units.mul_inv_cancel_left ε₂ (ε₃ * c)).symm, _, h2 ε₂ _,
      (isLeftMultiplet_exchange_iff hε _ (k := false)).mpr (h1 ε₃ ε₂ _)⟩

/-- **Modules with a multiplet of `φ⁺`.** Let `ε₂` and `ε₃` be units in a commutative `ℚ`-algebra. For each of the two
kinds and for all values of `ε₁` and `c` there is a module of `W_{1+∞}` with matrix coefficients that contains a
multiplet of `φ⁺` of this kind whose vectors are linearly independent. -/
theorem exists_isRightMultiplet : ∃ (M : Type (max u v)) (_ : AddCommGroup M) (_ : Module R M)
    (_ : VertexModule R (MatW1Inf I R ε₁ (ε₃ : R) c) M) (w : I → M), LinearIndependent R w ∧
      IsRightMultiplet ε₁ ε₂ (ε₃ : R) c (kindMass ε₂ ε₃ k) (kindData k (kindShift ε₁ ε₃ k)) w := by
  -- the column with the additional index `none`
  have h1 (ε₂ ε₃ : Rˣ) (c : R) := isRightMultiplet_col (ε₁ := ε₁) (ε₂ := ε₂) (ε₃ := (ε₃ : R)) (c := c)
    (Function.Embedding.some (α := I)) (o := none) fun a => (Option.some_ne_none a).symm
  have h2 (ε₃ : Rˣ) (c : R) := linearIndependent_gen (ε₁ := ε₁) (ε₃ := (ε₃ : R)) (c := c)
    (f := fun f : I => (some f, none)) fun f g h => by simpa using h
  cases k with
  | false => exact ⟨_, _, _, indexModule ε₁ (ε₃ : R) c Function.Embedding.some, _, h2 ε₃ c, h1 ε₂ ε₃ c⟩
  | true =>
    let := indexModule ε₁ (ε₂ : R) ((ε₂⁻¹ : Rˣ) * (ε₃ * c)) (Function.Embedding.some (α := I))
    exact ⟨_, _, _, exchangeModule hε (Units.mul_inv_cancel_left ε₂ (ε₃ * c)).symm, _, h2 ε₂ _,
      (isRightMultiplet_exchange_iff hε _ (k := false)).mpr (h1 ε₃ ε₂ _)⟩

end Existence

end RectangularW
