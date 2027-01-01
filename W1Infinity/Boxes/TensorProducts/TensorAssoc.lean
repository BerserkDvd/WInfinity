module

public import W1Infinity.Yangian.Homomorphisms
public import W1Infinity.Yangian.Coproduct.TensorAction

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import VertexAlgebraTools.Modules.TensorHomomorphisms

/-!
# Associativity of the tensor product of modules

Let `M`, `N` and `P` be modules of `W_{1+∞}` of the levels `ψ`, `χ` and `κ` over a commutative ring that contains `ℚ`.

* `isHom_assoc`: the linear isomorphism `(M ⊗ N) ⊗ P ≅ M ⊗ (N ⊗ P)` is an isomorphism of modules of `W_{1+∞}`.
* `assoc_yangianE`, `assoc_yangianF`, `assoc_yangianPsi`: it commutes with the operators `e_j`, `f_j` and `ψ_j`.
* `isHom_tensorModule_map`: the tensor product of two homomorphisms is a homomorphism.

The levels of the two sides are `(ψ + χ) + κ` and `ψ + (χ + κ)`. In Lean these are different expressions, and modules
of these levels are modules over different types. For `ψ = ψ'` the definition `castModule` makes a module of level
`ψ'` a module of level `ψ`, without changing the action. The statements on submodules, highest weight vectors,
irreducibility and homomorphisms do not change either (`isSubmodule_castModule_iff`, `isHighestWeight_castModule_iff`,
`isIrreducible_castModule_iff`, `isHom_castModule_iff`).

*Proof.* The operators `t`, `J₋₁` and `J₁` generate the action of the affine Yangian, so it is enough to consider
them. The modes of the current act by `J_n ⊗ 1 + 1 ⊗ J_n`. The operator `t` on a tensor product is given by an
explicit formula (`yangianT_tmul`). If one applies it twice, then both bracketings give the same result: the three
sums `σ₃ ∑ₘ m J_m ⊗ J₋ₘ` over the pairs of factors, the terms `-σ₃ψ L₀`, `-σ₃(ψ + χ) L₀` on the second and the third
factor, and terms with `J₀`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open VertexAlgebraTools GeneratingFunctions W1Infinity.Fock
open VertexModule (IsHom IsSubmodule)
open scoped TensorProduct
open Finset (range)

attribute [local instance 100] LieRing.ofAssociativeRing

section Assoc

attribute [local instance] tensorModule

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ χ κ : R} {M N P : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] [VertexModule R (W1Inf R ε₁ ε₂ ψ) M]
  [VertexModule R (W1Inf R ε₁ ε₂ χ) N] [VertexModule R (W1Inf R ε₁ ε₂ κ) P]

/-- The isomorphism `(M ⊗ N) ⊗ P ≅ M ⊗ (N ⊗ P)` commutes with the modes of the current. -/
theorem assoc_modeJ (n : ℤ) (u : (M ⊗[R] N) ⊗[R] P) :
    TensorProduct.assoc R M N P (modeJ ε₁ ε₂ (ψ + χ + κ) ((M ⊗[R] N) ⊗[R] P) n u) =
      modeJ ε₁ ε₂ (ψ + (χ + κ)) (M ⊗[R] (N ⊗[R] P)) n (TensorProduct.assoc R M N P u) := by
  induction u using TensorProduct.inductionOn with
  | add u u' hu hu' => simp only [map_add, hu, hu']
  | tmul u z =>
    induction u using TensorProduct.inductionOn with
    | add u u' hu hu' => simp only [map_add, TensorProduct.add_tmul, hu, hu']
    | tmul x y =>
      rw [TensorProduct.assoc_tmul, modeJ_tmul, modeJ_tmul, modeJ_tmul, modeJ_tmul, TensorProduct.add_tmul, map_add,
        map_add, TensorProduct.assoc_tmul, TensorProduct.assoc_tmul, TensorProduct.assoc_tmul, TensorProduct.tmul_add,
        add_assoc]

/-- The isomorphism `(M ⊗ N) ⊗ P ≅ M ⊗ (N ⊗ P)` commutes with the operator `t`. -/
theorem assoc_yangianT (u : (M ⊗[R] N) ⊗[R] P) :
    TensorProduct.assoc R M N P (yangianT ε₁ ε₂ (ψ + χ + κ) ((M ⊗[R] N) ⊗[R] P) u) =
      yangianT ε₁ ε₂ (ψ + (χ + κ)) (M ⊗[R] (N ⊗[R] P)) (TensorProduct.assoc R M N P u) := by
  induction u using TensorProduct.inductionOn with
  | add u u' hu hu' => simp only [map_add, hu, hu']
  | tmul u z =>
    induction u using TensorProduct.inductionOn with
    | add u u' hu hu' => simp only [map_add, TensorProduct.add_tmul, hu, hu']
    | tmul x y =>
      obtain ⟨a, ha⟩ := smooth_modeJ ε₁ ε₂ ψ M x
      obtain ⟨b, hb⟩ := smooth_modeJ ε₁ ε₂ χ N y
      obtain ⟨c, hc⟩ := smooth_modeJ ε₁ ε₂ κ P z
      -- `B` is a common bound for the sums
      obtain ⟨B, hB⟩ : ∃ B : ℕ, B = max a (max b c) := ⟨_, rfl⟩
      have h1 : ∀ m : ℕ, B ≤ m → modeJ ε₁ ε₂ ψ M (m + 1) x = 0 := fun m hm => ha _ (by omega)
      have h2 : ∀ m : ℕ, B ≤ m → modeJ ε₁ ε₂ χ N (m + 1) y = 0 := fun m hm => hb _ (by omega)
      have h3 : ∀ m : ℕ, B ≤ m → modeJ ε₁ ε₂ κ P (m + 1) z = 0 := fun m hm => hc _ (by omega)
      rw [TensorProduct.assoc_tmul, yangianT_tmul ε₁ ε₂ (ψ + χ) κ (x ⊗ₜ y) z (K := B)
        (fun m hm => by rw [modeJ_tmul, h1 m hm, h2 m hm, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero])
        h3,
        yangianT_tmul ε₁ ε₂ ψ χ x y h1 h2, yangianT_tmul ε₁ ε₂ ψ (χ + κ) x (y ⊗ₜ z) (K := B) h1
        (fun m hm => by rw [modeJ_tmul, h2 m hm, h3 m hm, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]),
        yangianT_tmul ε₁ ε₂ χ κ y z h2 h3]
      have h6 : 3 * ratInv R 6 = ratHalf R := by
        rw [ratInv, ratHalf, ← map_ofNat (algebraMap ℚ R) 3, ← map_mul]
        norm_num
      simp only [modeJ_tmul, modeL_tmul, map_add, map_sub, map_smul, map_sum, TensorProduct.add_tmul,
        TensorProduct.sub_tmul, TensorProduct.tmul_add, TensorProduct.tmul_sub, TensorProduct.sum_tmul,
        TensorProduct.tmul_sum, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', TensorProduct.assoc_tmul, smul_add,
        Finset.sum_add_distrib, Int.cast_zero, zero_add, mul_one]
      match_scalars
      all_goals first
        | ring1
        | linear_combination (-(sigma₃ ε₁ ε₂ ^ 2 * ψ * κ)) * h6
        | linear_combination (sigma₃ ε₁ ε₂ ^ 2 * ψ * χ) * h6

end Assoc

/-! ### Linear maps between modules of different levels -/

section Operators

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ ψ' : R} {M M' : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] [VertexModule R (W1Inf R ε₁ ε₂ ψ) M] [VertexModule R (W1Inf R ε₁ ε₂ ψ') M']
  {g : M →ₗ[R] M'} (ht : ∀ x, g (yangianT ε₁ ε₂ ψ M x) = yangianT ε₁ ε₂ ψ' M' (g x))

include ht

/-- Let `g : M → M'` be a linear map between modules of the levels `ψ` and `ψ'` that commutes with `t` and `J₋₁`. Then
it commutes with all `e_j`. -/
theorem map_yangianE_of_map_yangianT (he : ∀ x, g (modeJ ε₁ ε₂ ψ M (-1) x) = modeJ ε₁ ε₂ ψ' M' (-1) (g x)) (j : ℕ)
    (x : M) : g (yangianE ε₁ ε₂ ψ M j x) = yangianE ε₁ ε₂ ψ' M' j (g x) := by
  induction j generalizing x with
  | zero => exact he x
  | succ j ih =>
    change g (⁅yangianT ε₁ ε₂ ψ M, yangianE ε₁ ε₂ ψ M j⁆ x) =
      ⁅yangianT ε₁ ε₂ ψ' M', yangianE ε₁ ε₂ ψ' M' j⁆ (g x)
    simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, map_sub, ht, ih]

/-- Let `g : M → M'` be a linear map between modules of the levels `ψ` and `ψ'` that commutes with `t` and `J₁`. Then it
commutes with all `f_j`. -/
theorem map_yangianF_of_map_yangianT (hf : ∀ x, g (modeJ ε₁ ε₂ ψ M 1 x) = modeJ ε₁ ε₂ ψ' M' 1 (g x)) (j : ℕ)
    (x : M) : g (yangianF ε₁ ε₂ ψ M j x) = yangianF ε₁ ε₂ ψ' M' j (g x) := by
  induction j generalizing x with
  | zero =>
    change g ((-modeJ ε₁ ε₂ ψ M 1) x) = (-modeJ ε₁ ε₂ ψ' M' 1) (g x)
    rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, hf]
  | succ j ih =>
    change g ((-⁅yangianT ε₁ ε₂ ψ M, yangianF ε₁ ε₂ ψ M j⁆) x) =
      (-⁅yangianT ε₁ ε₂ ψ' M', yangianF ε₁ ε₂ ψ' M' j⁆) (g x)
    simp only [Ring.lie_def, LinearMap.neg_apply, LinearMap.sub_apply, mul_apply_eq_comp, map_neg, map_sub, ht, ih]

/-- Let `g : M → M'` be a linear map between modules of the levels `ψ` and `ψ'` that commutes with `t`, `J₋₁` and `J₁`.
Then it commutes with all `ψ_n`. -/
theorem map_yangianPsi_of_map_yangianT (he : ∀ x, g (modeJ ε₁ ε₂ ψ M (-1) x) = modeJ ε₁ ε₂ ψ' M' (-1) (g x))
    (hf : ∀ x, g (modeJ ε₁ ε₂ ψ M 1 x) = modeJ ε₁ ε₂ ψ' M' 1 (g x)) (n : ℕ) (x : M) :
    g (yangianPsi ε₁ ε₂ ψ M n x) = yangianPsi ε₁ ε₂ ψ' M' n (g x) := by
  change g (⁅yangianE ε₁ ε₂ ψ M n, yangianF ε₁ ε₂ ψ M 0⁆ x) = ⁅yangianE ε₁ ε₂ ψ' M' n, yangianF ε₁ ε₂ ψ' M' 0⁆ (g x)
  simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, map_sub, map_yangianE_of_map_yangianT ht he,
    map_yangianF_of_map_yangianT ht hf]

end Operators

/-! ### The change of the level along an equation -/

section Cast

variable {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₂ : R) {ψ ψ' : R}

/-- **A module of level `ψ'` is a module of level `ψ`, if `ψ = ψ'`.** This is needed if the two levels are given by
different expressions, for example by `(ψ + χ) + κ` and `ψ + (χ + κ)`. The action does not change. -/
@[reducible] def castModule (h : ψ = ψ') (M : Type*) [AddCommGroup M] [Module R M]
    [inst : VertexModule R (W1Inf R ε₁ ε₂ ψ') M] : VertexModule R (W1Inf R ε₁ ε₂ ψ) M := h ▸ inst

variable {ε₁ ε₂} (h : ψ = ψ') {M M' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [VertexModule R (W1Inf R ε₁ ε₂ ψ') M]

/-- The operators `e_j` do not change. -/
theorem yangianE_castModule (j : ℕ) :
    (letI := castModule ε₁ ε₂ h M; yangianE ε₁ ε₂ ψ M j) = yangianE ε₁ ε₂ ψ' M j := by subst h; rfl

/-- The operators `f_j` do not change. -/
theorem yangianF_castModule (j : ℕ) :
    (letI := castModule ε₁ ε₂ h M; yangianF ε₁ ε₂ ψ M j) = yangianF ε₁ ε₂ ψ' M j := by subst h; rfl

/-- The operators `ψ_n` do not change. -/
theorem yangianPsi_castModule (n : ℕ) :
    (letI := castModule ε₁ ε₂ h M; yangianPsi ε₁ ε₂ ψ M n) = yangianPsi ε₁ ε₂ ψ' M n := by subst h; rfl

/-- The operators `L_n` do not change. -/
theorem modeL_castModule (n : ℤ) :
    (letI := castModule ε₁ ε₂ h M; modeL ε₁ ε₂ ψ M n) = modeL ε₁ ε₂ ψ' M n := by subst h; rfl

/-- The submodules do not change. -/
theorem isSubmodule_castModule_iff {S : Submodule R M} :
    (letI := castModule ε₁ ε₂ h M; IsSubmodule R (W1Inf R ε₁ ε₂ ψ) S) ↔ IsSubmodule R (W1Inf R ε₁ ε₂ ψ') S := by
  subst h; rfl

/-- The submodule generated by a vector does not change. -/
theorem generated_castModule (v : M) : (letI := castModule ε₁ ε₂ h M; VertexModule.generated R (W1Inf R ε₁ ε₂ ψ) v) =
    VertexModule.generated R (W1Inf R ε₁ ε₂ ψ') v := by subst h; rfl

/-- The highest weight vectors do not change. -/
theorem isHighestWeight_castModule_iff {ω : ℕ → R} {v : M} :
    (letI := castModule ε₁ ε₂ h M; IsHighestWeight ε₁ ε₂ ψ M ω v) ↔ IsHighestWeight ε₁ ε₂ ψ' M ω v := by subst h; rfl

/-- The irreducible modules are the same. -/
theorem isIrreducible_castModule_iff :
    (letI := castModule ε₁ ε₂ h M; VertexModule.IsIrreducible R (W1Inf R ε₁ ε₂ ψ) M) ↔
      VertexModule.IsIrreducible R (W1Inf R ε₁ ε₂ ψ') M := by subst h; rfl

/-- The homomorphisms do not change. -/
theorem isHom_castModule_iff [VertexModule R (W1Inf R ε₁ ε₂ ψ') M'] {f : M →ₗ[R] M'} :
    (letI := castModule ε₁ ε₂ h M; letI := castModule ε₁ ε₂ h M'; IsHom R (W1Inf R ε₁ ε₂ ψ) f) ↔
      IsHom R (W1Inf R ε₁ ε₂ ψ') f := by subst h; rfl

end Cast

/-! ### Tensor products of homomorphisms -/

section Map

attribute [local instance] tensorModule

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ χ : R} {M M' N N' : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']
  [VertexModule R (W1Inf R ε₁ ε₂ ψ) M] [VertexModule R (W1Inf R ε₁ ε₂ ψ) M'] [VertexModule R (W1Inf R ε₁ ε₂ χ) N]
  [VertexModule R (W1Inf R ε₁ ε₂ χ) N'] {f : M →ₗ[R] M'} {g : N →ₗ[R] N'}

/-- **The tensor product of two homomorphisms.** If `f : M → M'` and `g : N → N'` are homomorphisms of modules of
`W_{1+∞}`, then `f ⊗ g : M ⊗ N → M' ⊗ N'` is a homomorphism. -/
theorem isHom_tensorModule_map (hf : IsHom R (W1Inf R ε₁ ε₂ ψ) f) (hg : IsHom R (W1Inf R ε₁ ε₂ χ) g) :
    IsHom R (W1Inf R ε₁ ε₂ (ψ + χ)) (TensorProduct.map f g) := fun n a u =>
  VertexModule.isHom_tensorMap hf hg n (coprod ε₁ ε₂ ψ χ a) u

end Map

/-! ### Associativity -/

section Hom

attribute [local instance] tensorModule

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ χ κ : R} {M N P : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] [VertexModule R (W1Inf R ε₁ ε₂ ψ) M]
  [VertexModule R (W1Inf R ε₁ ε₂ χ) N] [VertexModule R (W1Inf R ε₁ ε₂ κ) P]

/-- The isomorphism `(M ⊗ N) ⊗ P ≅ M ⊗ (N ⊗ P)` commutes with the operators `e_j`. -/
theorem assoc_yangianE (j : ℕ) (u : (M ⊗[R] N) ⊗[R] P) :
    TensorProduct.assoc R M N P (yangianE ε₁ ε₂ (ψ + χ + κ) ((M ⊗[R] N) ⊗[R] P) j u) =
      yangianE ε₁ ε₂ (ψ + (χ + κ)) (M ⊗[R] (N ⊗[R] P)) j (TensorProduct.assoc R M N P u) :=
  map_yangianE_of_map_yangianT (g := (TensorProduct.assoc R M N P).toLinearMap) assoc_yangianT (assoc_modeJ (-1)) j u

/-- The isomorphism `(M ⊗ N) ⊗ P ≅ M ⊗ (N ⊗ P)` commutes with the operators `f_j`. -/
theorem assoc_yangianF (j : ℕ) (u : (M ⊗[R] N) ⊗[R] P) :
    TensorProduct.assoc R M N P (yangianF ε₁ ε₂ (ψ + χ + κ) ((M ⊗[R] N) ⊗[R] P) j u) =
      yangianF ε₁ ε₂ (ψ + (χ + κ)) (M ⊗[R] (N ⊗[R] P)) j (TensorProduct.assoc R M N P u) :=
  map_yangianF_of_map_yangianT (g := (TensorProduct.assoc R M N P).toLinearMap) assoc_yangianT (assoc_modeJ 1) j u

/-- The isomorphism `(M ⊗ N) ⊗ P ≅ M ⊗ (N ⊗ P)` commutes with the operators `ψ_n`. -/
theorem assoc_yangianPsi (n : ℕ) (u : (M ⊗[R] N) ⊗[R] P) :
    TensorProduct.assoc R M N P (yangianPsi ε₁ ε₂ (ψ + χ + κ) ((M ⊗[R] N) ⊗[R] P) n u) =
      yangianPsi ε₁ ε₂ (ψ + (χ + κ)) (M ⊗[R] (N ⊗[R] P)) n (TensorProduct.assoc R M N P u) :=
  map_yangianPsi_of_map_yangianT (g := (TensorProduct.assoc R M N P).toLinearMap) assoc_yangianT (assoc_modeJ (-1))
    (assoc_modeJ 1) n u

/-- **Associativity.** The isomorphism `(M ⊗ N) ⊗ P ≅ M ⊗ (N ⊗ P)` is an isomorphism of modules of `W_{1+∞}`. The
module on the left hand side has the level `(ψ + χ) + κ`, and `castModule` makes it a module of level `ψ + (χ + κ)`.
-/
theorem isHom_assoc : letI := castModule ε₁ ε₂ (add_assoc ψ χ κ).symm ((M ⊗[R] N) ⊗[R] P)
    IsHom R (W1Inf R ε₁ ε₂ (ψ + (χ + κ))) (TensorProduct.assoc R M N P).toLinearMap := by
  let := castModule ε₁ ε₂ (add_assoc ψ χ κ).symm ((M ⊗[R] N) ⊗[R] P)
  refine isHom_of_map_yangian (fun x => ?_) (fun x => ?_) fun x => ?_
  · rw [yangianE_castModule (add_assoc ψ χ κ).symm]
    exact assoc_yangianE 0 x
  · rw [yangianF_castModule (add_assoc ψ χ κ).symm]
    exact assoc_yangianF 0 x
  · rw [yangianPsi_castModule (add_assoc ψ χ κ).symm]
    exact assoc_yangianPsi 3 x

end Hom

end W1Infinity.W1Inf
