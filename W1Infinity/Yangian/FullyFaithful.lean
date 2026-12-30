module

public import VertexAlgebraTools.Modules.Submodules
public import W1Infinity.Yangian.Action

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Submodules and homomorphisms in terms of the affine Yangian

The affine Yangian of `gl₁` acts on every module of `W_{1+∞}` (`yangianAction`). This file shows that nothing is lost if
one keeps only this action:

* `isSubmodule_iff_yangian`: a subspace of a module of `W_{1+∞}` is a submodule if and only if it is stable under the
  affine Yangian;
* `isHom_iff_yangian`: a linear map between two modules of `W1Inf R ε₁ ε₂ ψ` is a homomorphism if and only if it
  commutes with the affine Yangian;
* `isIrreducible_iff_yangian`: a module of `W_{1+∞}` is irreducible if and only if the affine Yangian acts irreducibly.

So the modules of `W_{1+∞}` of level `ψ` form a full subcategory of the category of modules of the affine Yangian. There
is no condition on the parameters. For W-algebras of `𝔤𝔩_N` Schiffmann and Vasserot, arXiv:1202.2756, Corollary 8.27,
prove an equivalence between the categories of admissible modules.

The proof. Let `N` be a subspace that is stable under `e₀ = J₋₁`, `f₀ = -J₁` and `ψ₃`. Then it is stable under all
`e_j`, `f_j`, `ψ_j`. Among them are `L₋₁ = e₁` and `L₁ = -f₁`, and their commutators with `J₋₁` and `J₁` give all `J_n`.
So `N` is stable under the locally finite sum `∑ m J₋ₘJₘ`, and with `ψ₃` this gives `V₀`. The modes `L_n` and `V_n` are
commutators of `V₀` with `J_n` and `L_n`. The fields `J`, `T`, `V` generate `W_{1+∞}`, and by the iterate formula the
modes of a product `a₍ₖ₎b` are locally finite sums of products of modes of `a` and `b`. For a homomorphism one applies
this to its graph.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open VertexAlgebraTools
open VertexModule (IsSubmodule IsHom IsIrreducible)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ : R} {M M' : Type*} [AddCommGroup M] [Module R M]
  [VertexModule R (W1Inf R ε₁ ε₂ ψ) M] [AddCommGroup M'] [Module R M'] [VertexModule R (W1Inf R ε₁ ε₂ ψ) M']

/-! ### Submodules -/

namespace FullyFaithful

/-- The algebra of the operators that preserve the subspace `N`. -/
def preserving (N : Submodule R M) : Subalgebra R (Module.End R M) where
  carrier := {x | ∀ v ∈ N, x v ∈ N}
  mul_mem' hx hy v hv := hx _ (hy v hv)
  add_mem' hx hy v hv := N.add_mem (hx v hv) (hy v hv)
  algebraMap_mem' r _ hv := N.smul_mem r hv

variable {N : Submodule R M} {x y : Module.End R M}

omit [Algebra ℚ R] in
/-- Commutators of operators that preserve `N` preserve `N`. -/
theorem lie_mem (hx : x ∈ preserving N) (hy : y ∈ preserving N) : ⁅x, y⁆ ∈ preserving N :=
  (preserving N).sub_mem ((preserving N).mul_mem hx hy) ((preserving N).mul_mem hy hx)

/-- A nonzero integer can be cancelled. -/
theorem mem_of_intCast_smul {n : ℤ} (hn : n ≠ 0) (h : (n : R) • x ∈ preserving N) : x ∈ preserving N := by
  refine mem_of_natCast_smul_mem (R := R) (S := Subalgebra.toSubmodule (preserving N)) (Int.natAbs_ne_zero.mpr hn) ?_
  rcases Int.natAbs_eq n with e | e
  · rwa [← Int.cast_natCast (R := R), ← e]
  · rw [← Int.cast_natCast (R := R), eq_neg_iff_add_eq_zero.mpr (by rw [e]; simp : ((n.natAbs : ℤ)) + n = 0)]
    rw [Int.cast_neg, neg_smul]
    exact (preserving N).neg_mem h

/-- If the modes of `J`, `T`, `V` preserve a subspace, then so do the modes of all states. -/
theorem isSubmodule_of_modes (hJ : ∀ n, modeJ ε₁ ε₂ ψ M n ∈ preserving N) (hL : ∀ n, modeL ε₁ ε₂ ψ M n ∈ preserving N)
    (hV : ∀ n, modeV ε₁ ε₂ ψ M n ∈ preserving N) : IsSubmodule R (W1Inf R ε₁ ε₂ ψ) N := by
  let A : Submodule R (W1Inf R ε₁ ε₂ ψ) :=
    ⨅ n : ℤ, (Subalgebra.toSubmodule (preserving N)).comap (VertexModule.act (R := R) (M := M) n)
  have hA : ∀ {a : W1Inf R ε₁ ε₂ ψ}, a ∈ A ↔ ∀ n : ℤ, VertexModule.act (R := R) (M := M) n a ∈ preserving N := by
    simp [A, Submodule.mem_iInf]
  have h : A = ⊤ := by
    refine eq_top_of_mem (hA.mpr fun n => ?_) (fun k a b ha hb => hA.mpr fun n v hv => ?_) (hA.mpr hJ)
      (hA.mpr fun n => ?_) (hA.mpr fun n => ?_)
    · rw [VertexModule.act_vac]
      split
      · exact (preserving N).one_mem
      · exact (preserving N).zero_mem
    · rw [VertexModule.iterate_formula]
      exact finiteSum_mem N fun j => N.smul_mem _ (N.sub_mem (hA.mp ha _ _ (hA.mp hb _ _ hv))
        (N.smul_mem _ (hA.mp hb _ _ (hA.mp ha _ _ hv))))
    · simpa [modeL] using hL (n - 1)
    · simpa [modeV] using hV (n - 2)
  exact fun n a => hA.mp (h ▸ Submodule.mem_top : a ∈ A) n

/-- The locally finite sum `∑ m J₋ₘJₘ` preserves every subspace that the `J_n` preserve. -/
theorem bilocal_mem (hJ : ∀ n, modeJ ε₁ ε₂ ψ M n ∈ preserving N) :
    Yangian.bilocal (modeJ ε₁ ε₂ ψ M) (smooth_modeJ ε₁ ε₂ ψ M) ∈ preserving N := fun v hv => by
  rw [Yangian.bilocal, VertexAlgebraTools.locSum_apply]
  exact finiteSum_mem N fun m => N.smul_mem _ (hJ _ _ (hJ _ _ hv))

/-- A subspace that is stable under `J₋₁`, `J₁` and `ψ₃` is a submodule. -/
theorem isSubmodule_of_mem (h₁ : modeJ ε₁ ε₂ ψ M (-1) ∈ preserving N) (h₂ : modeJ ε₁ ε₂ ψ M 1 ∈ preserving N)
    (h₃ : yangianPsi ε₁ ε₂ ψ M 3 ∈ preserving N) : IsSubmodule R (W1Inf R ε₁ ε₂ ψ) N := by
  have h := currentModes ε₁ ε₂ ψ M
  have hY := (yangian_relations ε₁ ε₂ ψ M).mem_of_mem (S := preserving N) h₁ ((preserving N).neg_mem h₂) h₃
  have hL₁ : modeL ε₁ ε₂ ψ M (-1) ∈ preserving N := yangianE_one ε₁ ε₂ ψ M ▸ (hY 1).1
  have hL₂ : modeL ε₁ ε₂ ψ M 1 ∈ preserving N := by
    have := (preserving N).neg_mem (hY 1).2.1
    rwa [yangianF_one, neg_neg] at this
  have hL₀ : modeL ε₁ ε₂ ψ M 0 ∈ preserving N :=
    mem_of_intCast_smul (n := 2) two_ne_zero (by simpa [yangianPsi_two] using (hY 2).2.2)
  -- the modes of `J`
  have hJ₁ : ∀ n : ℕ, modeJ ε₁ ε₂ ψ M (n + 1) ∈ preserving N := fun n => by
    induction n with
    | zero => simpa using h₂
    | succ n ih =>
      have e := lie_mem hL₂ ih
      rw [h.LJ, ← Int.cast_neg] at e
      have := mem_of_intCast_smul (by omega) e
      rwa [show (1 : ℤ) + (n + 1) = ((n + 1 : ℕ) : ℤ) + 1 by push_cast; ring] at this
  have hJ₂ : ∀ n : ℕ, modeJ ε₁ ε₂ ψ M (-((n : ℤ) + 1)) ∈ preserving N := fun n => by
    induction n with
    | zero => simpa using h₁
    | succ n ih =>
      have e := lie_mem hL₁ ih
      rw [h.LJ, ← Int.cast_neg] at e
      have := mem_of_intCast_smul (by omega) e
      rwa [show (-1 : ℤ) + -((n : ℤ) + 1) = -(((n + 1 : ℕ) : ℤ) + 1) by push_cast; ring] at this
  have hJ : ∀ n, modeJ ε₁ ε₂ ψ M n ∈ preserving N := fun n => by
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · have := hJ₂ (-n - 1).toNat
      rwa [show -(((-n - 1).toNat : ℤ) + 1) = n by omega] at this
    · exact yangianPsi_one ε₁ ε₂ ψ M ▸ (hY 1).2.2
    · have := hJ₁ (n - 1).toNat
      rwa [show ((n - 1).toNat : ℤ) + 1 = n by omega] at this
  -- the zero mode of `V`
  have hV₀ : modeV ε₁ ε₂ ψ M 0 ∈ preserving N := by
    have ht : yangianT ε₁ ε₂ ψ M ∈ preserving N := by
      refine mem_of_intCast_smul (n := 6) (by omega) ?_
      have := (preserving N).sub_mem h₃ ((preserving N).smul_mem hL₀ (2 * (sigma₃ ε₁ ε₂ * ψ)))
      rw [yangianPsi_three, add_sub_cancel_right] at this
      exact_mod_cast this
    have e : modeV ε₁ ε₂ ψ M 0 = (2 : R) • yangianT ε₁ ε₂ ψ M -
        sigma₃ ε₁ ε₂ • Yangian.bilocal (modeJ ε₁ ε₂ ψ M) (smooth_modeJ ε₁ ε₂ ψ M) +
          (sigma₃ ε₁ ε₂ * ψ) • modeL ε₁ ε₂ ψ M 0 -
            (ratInv R 6 * sigma₃ ε₁ ε₂) • (modeJ ε₁ ε₂ ψ M 0 * modeJ ε₁ ε₂ ψ M 0) := by
      rw [yangianT, Yangian.hamiltonian, smul_smul, two_mul_ratHalf, one_smul]
      abel
    rw [e]
    exact (preserving N).sub_mem ((preserving N).add_mem ((preserving N).sub_mem ((preserving N).smul_mem ht _)
      ((preserving N).smul_mem (bilocal_mem hJ) _)) ((preserving N).smul_mem hL₀ _))
      ((preserving N).smul_mem ((preserving N).mul_mem (hJ 0) (hJ 0)) _)
  -- the modes of `T` and `V`
  have hL : ∀ n, modeL ε₁ ε₂ ψ M n ∈ preserving N := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · exact hL₀
    · have e := lie_mem (hJ n) hV₀
      rw [h.JV, add_zero] at e
      exact mem_of_intCast_smul (n := 2 * n) (by omega) (by push_cast; exact e)
  have hV : ∀ n, modeV ε₁ ε₂ ψ M n ∈ preserving N := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · exact hV₀
    · have e := lie_mem (hL n) hV₀
      rw [h.LV, add_zero, Int.cast_zero, sub_zero] at e
      refine mem_of_intCast_smul (n := 2 * n) (by omega) ?_
      push_cast
      exact (Submodule.sub_mem_iff_left (Subalgebra.toSubmodule (preserving N))
        ((preserving N).smul_mem (hJ n) _)).mp e
  exact isSubmodule_of_modes hJ hL hV

/-- `ψ₃` preserves every submodule. -/
theorem yangianPsi_three_mem (hN : IsSubmodule R (W1Inf R ε₁ ε₂ ψ) N) : yangianPsi ε₁ ε₂ ψ M 3 ∈ preserving N := by
  have hJ : ∀ n, modeJ ε₁ ε₂ ψ M n ∈ preserving N := fun n => hN _ _
  have hL : modeL ε₁ ε₂ ψ M 0 ∈ preserving N := hN _ _
  have hV : modeV ε₁ ε₂ ψ M 0 ∈ preserving N := hN _ _
  rw [yangianPsi_three]
  exact (preserving N).add_mem ((preserving N).smul_mem ((preserving N).smul_mem ((preserving N).add_mem
    ((preserving N).sub_mem ((preserving N).add_mem hV ((preserving N).smul_mem (bilocal_mem hJ) _))
      ((preserving N).smul_mem hL _)) ((preserving N).smul_mem ((preserving N).mul_mem (hJ 0) (hJ 0)) _)) _) _)
    ((preserving N).smul_mem hL _)

end FullyFaithful

open FullyFaithful

/-- **Submodules.** A subspace of a module of `W_{1+∞}` is a submodule if and only if it is stable under the affine
Yangian. -/
theorem isSubmodule_iff_yangian {N : Submodule R M} : IsSubmodule R (W1Inf R ε₁ ε₂ ψ) N ↔
    ∀ (a : Yangian.AffineYangian (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂)), ∀ v ∈ N, yangianAction ε₁ ε₂ ψ M a v ∈ N := by
  refine ⟨fun hN => ?_, fun h => isSubmodule_of_mem ?_ ?_ ?_⟩
  · have h : (⊤ : Subalgebra R (Yangian.AffineYangian (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂))) ≤
        (preserving N).comap (yangianAction ε₁ ε₂ ψ M) := by
      rw [← Yangian.AffineYangian.adjoin_eq_top]
      refine Algebra.adjoin_le ?_
      rintro _ (rfl | rfl | rfl)
      · change yangianAction ε₁ ε₂ ψ M _ ∈ preserving N
        rw [yangianAction_e]
        exact hN _ _
      · change yangianAction ε₁ ε₂ ψ M _ ∈ preserving N
        rw [yangianAction_f]
        exact (preserving N).neg_mem (hN _ _)
      · change yangianAction ε₁ ε₂ ψ M _ ∈ preserving N
        rw [yangianAction_psi]
        exact yangianPsi_three_mem hN
    exact fun a => h Algebra.mem_top
  · have := h (Yangian.AffineYangian.e _ _ 0)
    rwa [yangianAction_e] at this
  · have := (preserving N).neg_mem (h (Yangian.AffineYangian.f _ _ 0))
    rwa [yangianAction_f, yangianF, Yangian.fMode, neg_neg] at this
  · have := h (Yangian.AffineYangian.psi _ _ 3)
    rwa [yangianAction_psi] at this

/-- **Irreducible modules.** A module of `W_{1+∞}` is irreducible if and only if it is not zero and has no subspaces
besides `⊥` and `⊤` that are stable under the affine Yangian. -/
theorem isIrreducible_iff_yangian : IsIrreducible R (W1Inf R ε₁ ε₂ ψ) M ↔ Nontrivial M ∧ ∀ N : Submodule R M,
    (∀ (a : Yangian.AffineYangian (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂)), ∀ v ∈ N, yangianAction ε₁ ε₂ ψ M a v ∈ N) →
      N = ⊥ ∨ N = ⊤ :=
  ⟨fun h => ⟨h.1, fun N hN => h.2 N (isSubmodule_iff_yangian.mpr hN)⟩,
    fun h => ⟨h.1, fun N hN => h.2 N (isSubmodule_iff_yangian.mp hN)⟩⟩

/-! ### Homomorphisms -/

variable {f : M →ₗ[R] M'}

/-- Homomorphisms commute with the operator `t`. -/
theorem FullyFaithful.map_yangianT (hf : IsHom R (W1Inf R ε₁ ε₂ ψ) f) (v : M) :
    f (yangianT ε₁ ε₂ ψ M v) = yangianT ε₁ ε₂ ψ M' (f v) := by
  have hJ : ∀ n v, f (modeJ ε₁ ε₂ ψ M n v) = modeJ ε₁ ε₂ ψ M' n (f v) := fun n v => hf _ _ v
  have hL : ∀ v, f (modeL ε₁ ε₂ ψ M 0 v) = modeL ε₁ ε₂ ψ M' 0 (f v) := fun v => hf _ _ v
  have hV : ∀ v, f (modeV ε₁ ε₂ ψ M 0 v) = modeV ε₁ ε₂ ψ M' 0 (f v) := fun v => hf _ _ v
  have hB : f (Yangian.bilocal (modeJ ε₁ ε₂ ψ M) (smooth_modeJ ε₁ ε₂ ψ M) v) =
      Yangian.bilocal (modeJ ε₁ ε₂ ψ M') (smooth_modeJ ε₁ ε₂ ψ M') (f v) := by
    rw [Yangian.bilocal, Yangian.bilocal, VertexAlgebraTools.locSum_apply, VertexAlgebraTools.locSum_apply,
      map_finiteSum_add f
      ((smooth_modeJ ε₁ ε₂ ψ M).isLocallyFinite_comp (fun m => (m : R) + 1) (fun m => modeJ ε₁ ε₂ ψ M (-((m : ℤ) + 1)))
        v)]
    refine congrArg _ (funext fun m => ?_)
    simp only [LinearMap.smul_apply, mul_apply_eq_comp, map_smul, hJ]
  unfold yangianT Yangian.hamiltonian
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, mul_apply_eq_comp, map_smul, map_add,
    map_sub, hB, hJ, hL, hV]

/-- Homomorphisms commute with the affine Yangian. -/
theorem FullyFaithful.map_yangianAction (hf : IsHom R (W1Inf R ε₁ ε₂ ψ) f)
    (a : Yangian.AffineYangian (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂)) (v : M) :
    f (yangianAction ε₁ ε₂ ψ M a v) = yangianAction ε₁ ε₂ ψ M' a (f v) := by
  have ha : a ∈ (⊤ : Subalgebra R (Yangian.AffineYangian (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂))) := Algebra.mem_top
  rw [← Yangian.AffineYangian.adjoin_eq_top] at ha
  induction ha using Algebra.adjoin_induction generalizing v with
  | mem x hx =>
    obtain rfl | rfl | rfl := hx
    · rw [yangianAction_e, yangianAction_e]
      exact hf _ _ v
    · rw [yangianAction_f, yangianAction_f]
      exact (map_neg f _).trans (congrArg Neg.neg (hf _ _ v))
    · rw [yangianAction_psi, yangianAction_psi, yangianPsi_three, yangianPsi_three]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, map_yangianT hf]
      exact congrArg _ (congrArg _ (hf _ _ v))
  | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes]; exact map_smul f r v
  | add x y _ _ hx hy => rw [map_add, map_add, LinearMap.add_apply, map_add, hx, hy, LinearMap.add_apply]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, mul_apply_eq_comp, hx, hy, mul_apply_eq_comp]

/-- **Homomorphisms.** A linear map between two modules of `W_{1+∞}` of the same level is a homomorphism if and only if
it commutes with the affine Yangian. -/
theorem isHom_iff_yangian : IsHom R (W1Inf R ε₁ ε₂ ψ) f ↔
    ∀ (a : Yangian.AffineYangian (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂)) (v : M),
      f (yangianAction ε₁ ε₂ ψ M a v) = yangianAction ε₁ ε₂ ψ M' a (f v) := by
  refine ⟨map_yangianAction, fun h => ?_⟩
  -- the graph of `f` is stable under the affine Yangian
  let := VertexModule.product R (W1Inf R ε₁ ε₂ ψ) M M'
  have hG : IsSubmodule R (W1Inf R ε₁ ε₂ ψ) (LinearMap.graph f) := isSubmodule_iff_yangian.mpr fun a x hx => by
    have h1 := map_yangianAction (VertexModule.isHom_fst R (W1Inf R ε₁ ε₂ ψ) M M') a x
    have h2 := map_yangianAction (VertexModule.isHom_snd R (W1Inf R ε₁ ε₂ ψ) M M') a x
    rw [LinearMap.mem_graph_iff] at hx ⊢
    refine h2.trans ?_
    rw [LinearMap.snd_apply, hx, ← h]
    exact congrArg f h1.symm
  exact fun n a v => ((LinearMap.mem_graph_iff f _).mp (hG n a (v, f v) ((LinearMap.mem_graph_iff f _).mpr rfl))).symm

end W1Infinity.W1Inf
