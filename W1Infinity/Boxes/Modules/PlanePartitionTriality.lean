module

public import W1Infinity.Boxes.BoxPermutations
public import W1Infinity.Boxes.Modules.PlanePartitionModules

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import W1Infinity.SymmetricForm

/-!
# Permutations of the parameters for modules of plane partitions

Let `K` be a field that contains `ℚ`, and let `ε₁`, `ε₂` be linearly independent over `ℚ`, `ε₃ = -ε₁ - ε₂`. The algebra
`W_{1+∞}` does not change if the parameters `ε₁, ε₂, ε₃` are permuted (`W1Inf.triality`). It also does not change if
they are multiplied by a number `t ≠ 0` and the level by `t⁻²`. This file contains the consequences for the modules with
three asymptotic Young diagrams `Λ` and the excluded box `N` (`IsPlanePartitionModule`).

* `IsPlanePartitionModule.permute`: **a permutation `π` of the parameters permutes the legs and the coordinates of the
  excluded box.** Let `ε'ᵢ = tε_{π(i)}` and `ψ' = t⁻²ψ`. If `U` is a module of plane partitions for `ε`, `Λ`, `N`, then
  it is a module of plane partitions for `ε'`, the permuted legs `permLegs π Λ` and the box `N ∘ π`. The diagrams of the
  permuted legs are transposed if `π` is a transposition. `IsTightModule.permute` is the same statement for irreducible
  modules and tight boxes.
* `IsPlanePartitionModule.exchange_fst_snd`: the exchange of `ε₁` and `ε₂`, together with a common factor. The legs
  `(Λ₁, Λ₂, Λ₃)` and the box `(L, M, N)` become the legs `(Λ₂ᵗ, Λ₁ᵗ, Λ₃ᵗ)` and the box `(M, L, N)`. For the parameters
  `(1, -Ψ)` and the factor `t = -1/Ψ` one gets the parameters `(1, -1/Ψ)`.
* `IsPlanePartitionModule.exchange_snd_thd`: **the exchange of `ε₂` and `ε₃`.** The legs `(ν, l, mᵗ)` and the box
  `(L, M, N)` become the legs `(νᵗ, m, lᵗ)` and the box `(L, N, M)`. For `ν = ∅` this is an equivalence
  (`isPlanePartitionModule_exchange_iff`). `isPlanePartitionModule_exchange` is the same statement for a module over a
  vertex algebra to which `W_{1+∞}` is mapped. It is used to show that a module is a module of plane partitions, if the
  module is defined by a reduction for `1 - Ψ` in place of `Ψ`.

**The formulation.** The space `U` carries two actions, one of the algebra with the parameters `ε₁`, `ε₂` and the level
`ψ`, and one of the algebra with the parameters `ε₁'`, `ε₂'` and the level `ψ'`. The relation `IsRescaled` says that
`σ₃' = t³σ₃` and `ψ' = t⁻²ψ`, and that the modes of the fields of the spins one, two and three are related by
`J' = t⁻¹J`, `L' = L`, `V' = tV`. These fields generate the algebra, so the two actions contain the same information.
There are two ways to obtain this situation. Either the second action is the first one, composed with the triality
isomorphism (`isRescaled_triality`). Or the parameters are related as above, `U` is a module of a vertex algebra `C`,
and there are homomorphisms from both algebras to `C` with related values on `J`, `T`, `V` (`isRescaled_comap`).

*Proof.* The operators of the affine Yangian are `e'_j = t^{j-1}e_j`, `f'_j = t^{j-1}f_j` and `ψ'_n = t^{n-2}ψ_n`. So
the two actions have the same submodules, the same joint eigenvectors of the `ψ_n` and the same vectors that are
annihilated by all `f_j`. The eigenvalues are related in the same way as the functions of the plane partitions
(`legsSeq_permLegs`, `boxPsi_permute`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools GeneratingFunctions W1Infinity.W1Inf BoxSet
open VertexModule (IsSubmodule IsIrreducible)

/-! ### Two actions with different parameters -/

section Rescaled

variable {K : Type*} [Field K] [Algebra ℚ K]

section Definition

variable (t ε₁ ε₂ ψ ε₁' ε₂' ψ' : K) (U : Type*) [AddCommGroup U] [Module K U] [VertexModule K (W1Inf K ε₁ ε₂ ψ) U]
  [VertexModule K (W1Inf K ε₁' ε₂' ψ') U]

/-- **One action, written with two sets of parameters.** The space `U` is a module of `W_{1+∞}` for the parameters `ε₁`,
`ε₂` and the level `ψ`, and also for the parameters `ε₁'`, `ε₂'` and the level `ψ'`. Here `σ₃' = t³σ₃` and `ψ' = t⁻²ψ`
for a number `t ≠ 0`, and the modes of the fields of the spins one, two and three are related by `J'_n = t⁻¹J_n`,
`L'_n = L_n` and `V'_n = tV_n`. -/
structure IsRescaled : Prop where
  /-- The factor is not zero. -/
  ne_zero : t ≠ 0
  /-- The products of the three parameters. -/
  sigma₃_eq : sigma₃ ε₁' ε₂' = t ^ 3 * sigma₃ ε₁ ε₂
  /-- The levels. -/
  level_eq : t ^ 2 * ψ' = ψ
  /-- The modes of the current. -/
  modeJ_eq : ∀ n, t • modeJ ε₁' ε₂' ψ' U n = modeJ ε₁ ε₂ ψ U n
  /-- The modes of the stress tensor. -/
  modeL_eq : ∀ n, modeL ε₁' ε₂' ψ' U n = modeL ε₁ ε₂ ψ U n
  /-- The modes of the field of spin three. -/
  modeV_eq : ∀ n, modeV ε₁' ε₂' ψ' U n = t • modeV ε₁ ε₂ ψ U n

end Definition

variable {t ε₁ ε₂ ψ ε₁' ε₂' ψ' : K} {U : Type*} [AddCommGroup U] [Module K U] [VertexModule K (W1Inf K ε₁ ε₂ ψ) U]
  [VertexModule K (W1Inf K ε₁' ε₂' ψ') U]

namespace IsRescaled

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- The relation is symmetric. -/
theorem symm (h : IsRescaled t ε₁ ε₂ ψ ε₁' ε₂' ψ' U) : IsRescaled t⁻¹ ε₁' ε₂' ψ' ε₁ ε₂ ψ U where
  ne_zero := inv_ne_zero h.ne_zero
  sigma₃_eq := by rw [h.sigma₃_eq, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero 3 h.ne_zero)]
  level_eq := by rw [← h.level_eq, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero 2 h.ne_zero)]
  modeJ_eq n := by rw [← h.modeJ_eq, smul_smul, inv_mul_cancel₀ h.ne_zero, one_smul]
  modeL_eq n := (h.modeL_eq n).symm
  modeV_eq n := by rw [h.modeV_eq, smul_smul, inv_mul_cancel₀ h.ne_zero, one_smul]

/-- The operator `t = (V₀ + σ₃ ∑ m J₋ₘJₘ - σ₃ψL₀ + (σ₃/6)J₀²)/2` is multiplied by the factor. -/
theorem yangianT_eq (h : IsRescaled t ε₁ ε₂ ψ ε₁' ε₂' ψ' U) : yangianT ε₁' ε₂' ψ' U = t • yangianT ε₁ ε₂ ψ U := by
  have hB : t ^ 2 • Yangian.bilocal (modeJ ε₁' ε₂' ψ' U) (smooth_modeJ ε₁' ε₂' ψ' U) =
      Yangian.bilocal (modeJ ε₁ ε₂ ψ U) (smooth_modeJ ε₁ ε₂ ψ U) := LinearMap.ext fun x => by
    rw [LinearMap.smul_apply, Yangian.bilocal, Yangian.bilocal, VertexAlgebraTools.locSum_apply,
      VertexAlgebraTools.locSum_apply,
        ← finiteSum_smul _ (((smooth_modeJ ε₁' ε₂' ψ' U).isLocallyFinite_comp (fun m => (m : K) + 1) fun m =>
        modeJ ε₁' ε₂' ψ' U (-((m : ℤ) + 1))) x)]
    refine congrArg _ (funext fun m => ?_)
    rw [← h.modeJ_eq, ← h.modeJ_eq, smul_mul_smul_comm]
    simp only [LinearMap.smul_apply]
    module
  have hψ : sigma₃ ε₁ ε₂ * ψ = sigma₃ ε₁ ε₂ * (t ^ 2 * ψ') := by rw [h.level_eq]
  rw [yangianT, yangianT, Yangian.hamiltonian, Yangian.hamiltonian, ← hB, hψ, ← h.modeL_eq, ← h.modeJ_eq, h.modeV_eq,
    h.sigma₃_eq, smul_mul_smul_comm]
  module

/-- The operators `e_j`: `e'_j = t^{j-1}e_j`. -/
theorem yangianE_eq (h : IsRescaled t ε₁ ε₂ ψ ε₁' ε₂' ψ' U) (j : ℕ) :
    t • yangianE ε₁' ε₂' ψ' U j = t ^ j • yangianE ε₁ ε₂ ψ U j := by
  induction j with
  | zero =>
    rw [pow_zero, one_smul]
    exact h.modeJ_eq (-1)
  | succ j ih =>
    change t • ⁅yangianT ε₁' ε₂' ψ' U, yangianE ε₁' ε₂' ψ' U j⁆ =
      t ^ (j + 1) • ⁅yangianT ε₁ ε₂ ψ U, yangianE ε₁ ε₂ ψ U j⁆
    rw [h.yangianT_eq, ← lie_smul, ih, smul_lie, lie_smul, smul_smul, pow_succ']

/-- The operators `f_j`: `f'_j = t^{j-1}f_j`. -/
theorem yangianF_eq (h : IsRescaled t ε₁ ε₂ ψ ε₁' ε₂' ψ' U) (j : ℕ) :
    t • yangianF ε₁' ε₂' ψ' U j = t ^ j • yangianF ε₁ ε₂ ψ U j := by
  induction j with
  | zero =>
    rw [pow_zero, one_smul]
    change t • -modeJ ε₁' ε₂' ψ' U 1 = -modeJ ε₁ ε₂ ψ U 1
    rw [smul_neg, h.modeJ_eq]
  | succ j ih =>
    change t • -⁅yangianT ε₁' ε₂' ψ' U, yangianF ε₁' ε₂' ψ' U j⁆ =
      t ^ (j + 1) • -⁅yangianT ε₁ ε₂ ψ U, yangianF ε₁ ε₂ ψ U j⁆
    rw [h.yangianT_eq, smul_neg, ← lie_smul, ih, smul_lie, lie_smul, smul_smul, pow_succ', smul_neg]

/-- The operators `ψ_n`: `ψ'_n = t^{n-2}ψ_n`. -/
theorem yangianPsi_eq (h : IsRescaled t ε₁ ε₂ ψ ε₁' ε₂' ψ' U) (n : ℕ) :
    t ^ 2 • yangianPsi ε₁' ε₂' ψ' U n = t ^ n • yangianPsi ε₁ ε₂ ψ U n := by
  change t ^ 2 • ⁅yangianE ε₁' ε₂' ψ' U n, yangianF ε₁' ε₂' ψ' U 0⁆ =
    t ^ n • ⁅yangianE ε₁ ε₂ ψ U n, yangianF ε₁ ε₂ ψ U 0⁆
  rw [pow_two, ← smul_smul, ← lie_smul, ← smul_lie, h.yangianE_eq, h.yangianF_eq, pow_zero, one_smul, smul_lie]

/-- The submodules are the same for both sets of parameters. -/
theorem isSubmodule (h : IsRescaled t ε₁ ε₂ ψ ε₁' ε₂' ψ' U) {S : Submodule K U}
    (hS : IsSubmodule K (W1Inf K ε₁ ε₂ ψ) S) : IsSubmodule K (W1Inf K ε₁' ε₂' ψ') S := by
  refine isSubmodule_of_yangian_mem (fun x hx => ?_) (fun x hx => ?_) fun x hx => ?_
  · refine (S.smul_mem_iff h.ne_zero).mp ?_
    rw [← LinearMap.smul_apply, h.yangianE_eq]
    exact S.smul_mem _ (hS.yangian_mem 0 hx).1
  · refine (S.smul_mem_iff h.ne_zero).mp ?_
    rw [← LinearMap.smul_apply, h.yangianF_eq]
    exact S.smul_mem _ (hS.yangian_mem 0 hx).2.1
  · refine (S.smul_mem_iff (pow_ne_zero 2 h.ne_zero)).mp ?_
    rw [← LinearMap.smul_apply, h.yangianPsi_eq]
    exact S.smul_mem _ (hS.yangian_mem 3 hx).2.2

/-- The submodule that is generated by a vector is the same for both sets of parameters. -/
theorem generated_eq (h : IsRescaled t ε₁ ε₂ ψ ε₁' ε₂' ψ' U) (v : U) :
    VertexModule.generated K (W1Inf K ε₁' ε₂' ψ') v = VertexModule.generated K (W1Inf K ε₁ ε₂ ψ) v :=
  le_antisymm (VertexModule.generated_le (h.isSubmodule (VertexModule.isSubmodule_generated v))
    (VertexModule.self_mem_generated v)) (VertexModule.generated_le
      (h.symm.isSubmodule (VertexModule.isSubmodule_generated v)) (VertexModule.self_mem_generated v))

end IsRescaled

/-- **Two homomorphisms to a vertex algebra.** Let `t ≠ 0`, `σ₃' = t³σ₃` and `ψ' = t⁻²ψ`. Let `U` be a module of a
vertex algebra `C`, and let `φ` and `φ'` be homomorphisms from `W_{1+∞}` to `C` for the two sets of parameters. If
`φ'(J) = t⁻¹φ(J)`, `φ'(T) = φ(T)` and `φ'(V) = tφ(V)`, then the two actions on `U` are related as in `IsRescaled`. -/
theorem isRescaled_comap {C : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C] {U : Type*} [AddCommGroup U]
    [Module K U] [VertexModule K C U] (ht : t ≠ 0) (hσ : sigma₃ ε₁' ε₂' = t ^ 3 * sigma₃ ε₁ ε₂) (hψ : t ^ 2 * ψ' = ψ)
    {φ : VertexAlgHom K (W1Inf K ε₁ ε₂ ψ) C} {φ' : VertexAlgHom K (W1Inf K ε₁' ε₂' ψ') C}
    (hJ : t • φ' (J ε₁' ε₂' ψ') = φ (J ε₁ ε₂ ψ)) (hT : φ' (stress ε₁' ε₂' ψ') = φ (stress ε₁ ε₂ ψ))
    (hV : φ' (spin3 ε₁' ε₂' ψ') = t • φ (spin3 ε₁ ε₂ ψ)) :
    letI := VertexModule.comap (M := U) φ
    letI := VertexModule.comap (M := U) φ'
    IsRescaled t ε₁ ε₂ ψ ε₁' ε₂' ψ' U :=
  letI := VertexModule.comap (M := U) φ
  letI := VertexModule.comap (M := U) φ'
  { ne_zero := ht
    sigma₃_eq := hσ
    level_eq := hψ
    modeJ_eq := fun n => by
      change t • VertexModule.act (R := K) n (φ' (J ε₁' ε₂' ψ')) = VertexModule.act (R := K) n (φ (J ε₁ ε₂ ψ))
      rw [← map_smul, hJ]
    modeL_eq := fun n => by
      change VertexModule.act (R := K) (n + 1) (φ' (stress ε₁' ε₂' ψ')) =
        VertexModule.act (R := K) (n + 1) (φ (stress ε₁ ε₂ ψ))
      rw [hT]
    modeV_eq := fun n => by
      change VertexModule.act (R := K) (n + 2) (φ' (spin3 ε₁' ε₂' ψ')) =
        t • VertexModule.act (R := K) (n + 2) (φ (spin3 ε₁ ε₂ ψ))
      rw [← map_smul, hV] }

omit [VertexModule K (W1Inf K ε₁ ε₂ ψ) U] [VertexModule K (W1Inf K ε₁' ε₂' ψ') U] in
/-- **The triality isomorphism.** Let `U` be a module of `W_{1+∞}` for the parameters `ε₁, ε₂, ε₃`. The triality
isomorphism makes it a module for the parameters `ε_{π(1)}, ε_{π(2)}, ε_{π(3)}` of the same level, and `J`, `T` and `V`
act in the same way. -/
theorem isRescaled_triality {ε : Fin 3 → K} (hsum : ∑ i, ε i = 0) (π : Equiv.Perm (Fin 3))
    [VertexModule K (W1Inf K (ε 0) (ε 1) ψ) U] :
    letI := VertexModule.comap (M := U) (triality ε hsum π ψ).hom
    IsRescaled 1 (ε 0) (ε 1) ψ (ε (π 0)) (ε (π 1)) ψ U :=
  letI := VertexModule.comap (M := U) (triality ε hsum π ψ).hom
  { ne_zero := one_ne_zero
    sigma₃_eq := by rw [one_pow, one_mul, sigma₃_perm ε hsum]
    level_eq := by rw [one_pow, one_mul]
    modeJ_eq := fun n => (one_smul K _).trans
      (congrArg (VertexModule.act (R := K) n) (triality_lowSpin ε hsum π ψ 0))
    modeL_eq := fun n => congrArg (VertexModule.act (R := K) (n + 1)) (triality_lowSpin ε hsum π ψ 1)
    modeV_eq := fun n => (congrArg (VertexModule.act (R := K) (n + 2)) (triality_lowSpin ε hsum π ψ 2)).trans
      (one_smul K _).symm }

end Rescaled

/-! ### Modules of plane partitions -/

/-- A box is tight for the legs if and only if the box with permuted coordinates is tight for the permuted legs. -/
theorem isTight_permLegs_iff {π : Equiv.Perm (Fin 3)} {Λ : Fin 3 → YoungDiagram} {N : Box} :
    IsTight (permLegs π Λ) (N ∘ π) ↔ IsTight Λ N := by
  rw [IsTight, IsTight, firstOutside_comp (comp_mem_legs_iff π Λ)]
  exact (permBox π).injective.eq_iff (a := (legs Λ).firstOutside N) (b := N)

section Main

variable {K : Type*} [Field K] [Algebra ℚ K] {t ε₁ ε₂ ψ ε₁' ε₂' ψ' : K} (hε : LinearIndependent ℚ ![ε₁, ε₂])
  {π : Equiv.Perm (Fin 3)} (hπ : ∀ i, ![ε₁', ε₂', eps₃ ε₁' ε₂'] i = t * ![ε₁, ε₂, eps₃ ε₁ ε₂] (π i))
  {Λ : Fin 3 → YoungDiagram} {N : Box} {U : Type*} [AddCommGroup U] [Module K U]
  [VertexModule K (W1Inf K ε₁ ε₂ ψ) U] [VertexModule K (W1Inf K ε₁' ε₂' ψ') U]

include hε hπ

/-- A lowest vector for the legs `Λ` is a lowest vector for the permuted legs with respect to the permuted
parameters. -/
theorem IsLowestVector.permute {v : U} (hv : IsLowestVector ε₁ ε₂ ψ Λ v) (h : IsRescaled t ε₁ ε₂ ψ ε₁' ε₂' ψ' U) :
    IsLowestVector ε₁' ε₂' ψ' (permLegs π Λ) v := by
  refine .of_yangianPsi hv.1 (fun j => ?_) fun n => ?_
  · refine (smul_eq_zero_iff_right h.ne_zero).mp ?_
    rw [← LinearMap.smul_apply, h.yangianF_eq, LinearMap.smul_apply, hv.yangianF_apply, smul_zero]
  · refine smul_right_injective U (pow_ne_zero 2 h.ne_zero) ?_
    change t ^ 2 • yangianPsi ε₁' ε₂' ψ' U n v = t ^ 2 • legsSeq ε₁' ε₂' ψ' (permLegs π Λ) n • v
    rw [← LinearMap.smul_apply, h.yangianPsi_eq, LinearMap.smul_apply, hv.yangianPsi_apply, smul_smul, smul_smul,
      legsSeq_permLegs hπ h.ne_zero hε h.level_eq]

/-- **Modules of plane partitions after a permutation of the parameters.** Let `π` be a permutation of `{1, 2, 3}`, and
let `ε'ᵢ = tε_{π(i)}` and `ψ' = t⁻²ψ`. Let `U` be a module of plane partitions for the parameters `ε₁, ε₂, ε₃`, the legs
`Λ` and the box `N`. If the same action is written with the parameters `ε'` and the level `ψ'`, then `U` is a module of
plane partitions for the permuted legs and the box `N ∘ π = (N_{π(1)}, N_{π(2)}, N_{π(3)})`. -/
theorem IsPlanePartitionModule.permute (hU : IsPlanePartitionModule ε₁ ε₂ ψ Λ N U)
    (h : IsRescaled t ε₁ ε₂ ψ ε₁' ε₂' ψ' U) : IsPlanePartitionModule ε₁' ε₂' ψ' (permLegs π Λ) (N ∘ π) U := by
  obtain ⟨v, hv, hgen, y, hy⟩ := hU.exists_basis
  have hS := comp_mem_legs_iff π Λ
  refine ⟨?_, fun h1 => hU.notMem ((hS N).mp h1), v, hv.permute hε hπ h, (h.generated_eq v).trans hgen,
    y.reindex (AvoidStates.permEquiv hS N), fun T n => ?_⟩
  · rw [h.sigma₃_eq, boxWeight_permute hπ]
    have h1 := hU.level
    rw [← h.level_eq] at h1
    linear_combination t * h1
  · obtain ⟨T, rfl⟩ := (AvoidStates.permEquiv hS N).surjective T
    rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, AvoidStates.weights_permEquiv hS hπ]
    refine smul_right_injective U (pow_ne_zero 2 h.ne_zero) ?_
    change t ^ 2 • yangianPsi ε₁' ε₂' ψ' U n (y T) = t ^ 2 • _ • y T
    rw [← LinearMap.smul_apply, h.yangianPsi_eq, LinearMap.smul_apply, hy, smul_smul, smul_smul,
      boxPsi_permute hπ h.ne_zero (legsSeq_permLegs hπ h.ne_zero hε h.level_eq Λ)]

/-- **Irreducible modules for tight boxes after a permutation of the parameters.** -/
theorem IsTightModule.permute (hU : IsTightModule ε₁ ε₂ ψ Λ N U) (h : IsRescaled t ε₁ ε₂ ψ ε₁' ε₂' ψ' U) :
    IsTightModule ε₁' ε₂' ψ' (permLegs π Λ) (N ∘ π) U :=
  ((hU.isPlanePartitionModule hε).permute hε hπ h).isTightModule (linearIndependent_permute hπ h.ne_zero hε)
    (isTight_permLegs_iff.mpr hU.isTight)

end Main

/-- **The exchange of `ε₁` and `ε₂`**, together with a common factor `t`. If `U` is a module of plane partitions for the
parameters `(ε₁, ε₂)`, the legs `(Λ₁, Λ₂, Λ₃)` and the box `(L, M, N)`, then it is a module of plane partitions for the
parameters `(tε₂, tε₁)` and the level `t⁻²ψ`, the legs `(Λ₂ᵗ, Λ₁ᵗ, Λ₃ᵗ)` and the box `(M, L, N)`. -/
theorem IsPlanePartitionModule.exchange_fst_snd {K : Type*} [Field K] [Algebra ℚ K] {t ε₁ ε₂ ψ ε₁' ε₂' ψ' : K}
    (hε : LinearIndependent ℚ ![ε₁, ε₂]) (h₁ : ε₁' = t * ε₂) (h₂ : ε₂' = t * ε₁) {l₁ l₂ l₃ : YoungDiagram} {L M N : ℕ}
    {U : Type*} [AddCommGroup U] [Module K U] [VertexModule K (W1Inf K ε₁ ε₂ ψ) U]
    [VertexModule K (W1Inf K ε₁' ε₂' ψ') U] (hU : IsPlanePartitionModule ε₁ ε₂ ψ ![l₁, l₂, l₃] ![L, M, N] U)
    (h : IsRescaled t ε₁ ε₂ ψ ε₁' ε₂' ψ' U) :
    IsPlanePartitionModule ε₁' ε₂' ψ' ![l₂.transpose, l₁.transpose, l₃.transpose] ![M, L, N] U := by
  have hπ : ∀ i, ![ε₁', ε₂', eps₃ ε₁' ε₂'] i = t * ![ε₁, ε₂, eps₃ ε₁ ε₂] (Equiv.swap 0 1 i) := fun i => by
    fin_cases i
    · exact h₁
    · exact h₂
    · change -ε₁' - ε₂' = t * (-ε₁ - ε₂)
      linear_combination -h₁ - h₂
  have h3 : (![L, M, N] : Box) ∘ Equiv.swap 0 1 = ![M, L, N] := funext fun i => by fin_cases i <;> rfl
  have h4 := hU.permute hε hπ h
  rwa [permLegs_swap_zero_one, h3] at h4

/-! ### The exchange of the second and the third parameter -/

section Exchange

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ ε₃ ψ : K} {ν l m : YoungDiagram} {L M N : ℕ}

section Rescaled

variable {U : Type*} [AddCommGroup U] [Module K U] [VertexModule K (W1Inf K ε₁ ε₂ ψ) U]
  [VertexModule K (W1Inf K ε₁ ε₃ ψ) U]

/-- **The exchange of `ε₂` and `ε₃`.** Let `ε₁ + ε₂ + ε₃ = 0`, and suppose that `J`, `T` and `V` act in the same way for
the parameters `(ε₁, ε₂)` and `(ε₁, ε₃)`. If `U` is a module of plane partitions for `(ε₁, ε₂)`, the legs `(ν, l, mᵗ)`
and the box `(L, M, N)`, then it is a module of plane partitions for `(ε₁, ε₃)`, the legs `(νᵗ, m, lᵗ)` and the box
`(L, N, M)`. -/
theorem IsPlanePartitionModule.exchange_snd_thd (hsum : ε₁ + ε₂ + ε₃ = 0) (hε : LinearIndependent ℚ ![ε₁, ε₂])
    (hU : IsPlanePartitionModule ε₁ ε₂ ψ ![ν, l, m.transpose] ![L, M, N] U) (h : IsRescaled 1 ε₁ ε₂ ψ ε₁ ε₃ ψ U) :
    IsPlanePartitionModule ε₁ ε₃ ψ ![ν.transpose, m, l.transpose] ![L, N, M] U := by
  have hπ : ∀ i, ![ε₁, ε₃, eps₃ ε₁ ε₃] i = 1 * ![ε₁, ε₂, eps₃ ε₁ ε₂] (Equiv.swap 1 2 i) := fun i => by
    fin_cases i
    · exact (one_mul _).symm
    · change ε₃ = 1 * (-ε₁ - ε₂)
      linear_combination hsum
    · change -ε₁ - ε₃ = 1 * ε₂
      linear_combination -hsum
  have h1 : permLegs (Equiv.swap 1 2) ![ν, l, m.transpose] = ![ν.transpose, m, l.transpose] :=
    (permLegs_swap_one_two _).trans (congrArg (![ν.transpose, ·, l.transpose]) m.transpose_transpose)
  have h2 : (![L, M, N] : Box) ∘ Equiv.swap 1 2 = ![L, N, M] := funext fun i => by fin_cases i <;> rfl
  rw [← h1, ← h2]
  exact hU.permute hε hπ h

/-- **The exchange of `ε₂` and `ε₃`.** Let `ε₁ + ε₂ + ε₃ = 0`, and suppose that `J`, `T` and `V` act in the same way for
the parameters `(ε₁, ε₂)` and `(ε₁, ε₃)`. Then `U` is a module of plane partitions for `(ε₁, ε₂)`, the legs `(∅, l, mᵗ)`
and the box `(L, M, N)` if and only if it is a module of plane partitions for `(ε₁, ε₃)`, the legs `(∅, m, lᵗ)` and the
box `(L, N, M)`. -/
theorem isPlanePartitionModule_exchange_iff (hsum : ε₁ + ε₂ + ε₃ = 0) (hε : LinearIndependent ℚ ![ε₁, ε₂])
    (h : IsRescaled 1 ε₁ ε₂ ψ ε₁ ε₃ ψ U) : IsPlanePartitionModule ε₁ ε₂ ψ ![⊥, l, m.transpose] ![L, M, N] U ↔
      IsPlanePartitionModule ε₁ ε₃ ψ ![⊥, m, l.transpose] ![L, N, M] U := by
  have hε' : LinearIndependent ℚ ![ε₁, ε₃] := by
    refine LinearIndependent.pair_iff.mpr fun a b hab => ?_
    have h1 := LinearIndependent.pair_iff.mp hε (a - b) (-b) (by
      rw [← hab, show ε₃ = -ε₁ - ε₂ by linear_combination hsum]
      module)
    have h2 := neg_eq_zero.mp h1.2
    exact ⟨by rw [← h1.1, h2, sub_zero], h2⟩
  have h' : IsRescaled 1 ε₁ ε₃ ψ ε₁ ε₂ ψ U := inv_one (G := K) ▸ h.symm
  refine ⟨fun hU => ?_, fun hU => ?_⟩
  · have h1 := hU.exchange_snd_thd hsum hε h
    rwa [transpose_bot] at h1
  · have h1 := hU.exchange_snd_thd (by rw [← hsum]; ring) hε' h'
    rwa [transpose_bot] at h1

end Rescaled

/-- **The exchange of `ε₂` and `ε₃` for modules over a vertex algebra.** Let `ε₁ + ε₂ + ε₃ = 0`, let `ε₁`, `ε₂` be
linearly independent over `ℚ`, and let `U` be a module of a vertex algebra `A` with three elements `f = (J, T, V)`.
Suppose that `U` is a module of plane partitions for the parameters `(ε₁, ε₂)`, the legs `(ν, l, mᵗ)` and the box
`(L, M, N)`, if `W_{1+∞}` acts through a homomorphism to `A` with the values `f`. Then `U` is a module of plane
partitions for the parameters `(ε₁, ε₃)`, the legs `(νᵗ, m, lᵗ)` and the box `(L, N, M)`, if `W_{1+∞}` acts through a
homomorphism `φ` with the values `f`. For `(ε₁, ε₂, ε₃) = (1, Ψ - 1, -Ψ)` this describes the modules of `Y_{L,N,M}[Ψ]`
that are defined by a reduction for `1 - Ψ`. -/
theorem isPlanePartitionModule_exchange (hsum : ε₁ + ε₂ + ε₃ = 0) (hε : LinearIndependent ℚ ![ε₁, ε₂]) {A U : Type*}
    [AddCommGroup A] [Module K A] [VertexAlgebra K A] [AddCommGroup U] [Module K U] [VertexModule K A U] {f : Fin 3 → A}
    (h : ∀ φ : VertexAlgHom K (W1Inf K ε₁ ε₂ ψ) A, (∀ i, φ (W1Inf.lowSpin ε₁ ε₂ ψ i) = f i) →
      letI := VertexModule.comap (M := U) φ
      IsPlanePartitionModule ε₁ ε₂ ψ ![ν, l, m.transpose] ![L, M, N] U)
    {φ : VertexAlgHom K (W1Inf K ε₁ ε₃ ψ) A} (hφ : ∀ i, φ (W1Inf.lowSpin ε₁ ε₃ ψ i) = f i) :
    letI := VertexModule.comap (M := U) φ
    IsPlanePartitionModule ε₁ ε₃ ψ ![ν.transpose, m, l.transpose] ![L, N, M] U := by
  obtain rfl : ε₃ = -ε₁ - ε₂ := by linear_combination hsum
  -- the algebra for the parameters `(ε₁, ε₃)` is the same algebra, with the same fields `J`, `T`, `V`
  have h₂ : sigma₂ ε₁ ε₂ = sigma₂ ε₁ (-ε₁ - ε₂) := by unfold sigma₂ eps₃; ring
  have h₃ : sigma₃ ε₁ ε₂ = sigma₃ ε₁ (-ε₁ - ε₂) := by unfold sigma₃ eps₃; ring
  let τ := equivOfSigma ψ h₂ h₃
  have hτ : ∀ i, φ (τ (W1Inf.lowSpin _ _ _ i)) = φ (W1Inf.lowSpin _ _ _ i) := fun i =>
    congrArg φ (equivOfSigma_lowSpin ψ h₂ h₃ i)
  have h1 := h (φ.comp τ.hom) fun i => (hτ i).trans (hφ i)
  let _ := VertexModule.comap (M := U) (φ.comp τ.hom)
  let _ := VertexModule.comap (M := U) φ
  exact h1.exchange_snd_thd hsum hε (isRescaled_comap (φ := φ.comp τ.hom) (φ' := φ) one_ne_zero (by rw [h₃]; ring)
    (by ring) (by rw [one_smul]; exact (hτ 0).symm) (hτ 1).symm (by rw [one_smul]; exact (hτ 2).symm))

end Exchange

end W1Infinity
