module

public import W1Infinity.BRST.Cohomology.ComplexModuleMaps
public import W1Infinity.BRST.SpectralFlow.Modules.GaugeModuleCoeff
public import W1Infinity.VertexAlgebra.ModuleShift

import Mathlib.Tactic.Abel

/-!
# The BRST reduction by `𝔤𝔩(M|L)` for matter modules that differ by a character

Let `A₀` be a matter algebra with currents `X₀` of `𝔤𝔩(M|L)` of the level `Ψ - 1`, and let `N` and `N'` be two modules
over `A₀`. Suppose that there is a linear bijection `ε : N → N'` that commutes with the modes of the currents up to the
constants `t str(E_x)` in the zero modes (`IsCurrentShift`),

    ε(X₀_x₍ₙ₎v) = X₀_x₍ₙ₎ε(v) + t str(E_x) δ_{n,0} ε(v).

The other elements of `A₀` can act on `N` and `N'` in different ways. This file shows that the constants can be moved
from the matter module to the representation `μ`.

* `gaugeModuleShiftEquiv`: **the BRST cohomology of `N ⊗ V^{1-Ψ}_μ ⊗ ghosts` is isomorphic to the BRST cohomology of
  `N' ⊗ V^{1-Ψ}_{μ'} ⊗ ghosts` with `μ' = μ ⊗ (t · str)`** (`GlRep.addStr`), for every `Ψ`, for every representation `μ`
  and in every ghost number.
* `isHom_gaugeModuleShiftEquiv`: **the actions of the elements that commute with the currents.** Let `C` be an even
  vertex algebra with a homomorphism to the commutant of the currents in `A₀`. Suppose that `C` acts on `N` like on
  `N'`, but with the action on `N'` shifted by a current `u ∈ C` in the sense of `VertexModule.shift`. Then the same is
  true for the two cohomologies.

*Proof.* The ghosts are coupled only to the sum of the currents of the two factors. By `auxShift` there is an
isomorphism `τ` from the Weyl module of `μ` to the Weyl module of `μ'` for which the currents `Y_x` of the auxiliary
affine algebra become `Y_x - t str(E_x) δ_{n,0}`. So the map `ε ⊗ τ ⊗ 1` commutes with the modes of the ghosts and of
the sums of the currents, and `ComplexModuleMaps` gives the isomorphism of the cohomologies. An element `c` of the
commutant acts only on the first factor.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA VertexSuperAlgebra LinearOPE
open W1Infinity.Algebra hiding invFact
open W1Infinity.VOA.CosetInvariants (tensorInlHom tensorInrHom)
open Cohomology (Currents ComplexModule Intertwines ModuleSign VertexSuperModule exists_tmulSpan_map_eq signTwist
  tmulSpan tmulSpan_map_eq_zero tmulSpan_map_mem)
open Cohomology.GlSuper (glForm)
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {p : I → Parity} {Ψ : K}
  {A₀ : Type*} [AddCommGroup A₀] [Module K A₀] [VertexSuperAlgebra K A₀]
  {X₀ : Currents (glForm K p (Ψ - 1 - sdim K p) 1) A₀} {N N' : Type*} [AddCommGroup N] [Module K N] [AddCommGroup N']
  [Module K N'] {S : VertexSuperModule K A₀ N} {σ : ModuleSign S} {S' : VertexSuperModule K A₀ N'} {σ' : ModuleSign S'}
  {t : ℤ} {ε : N ≃ₗ[K] N'}

variable (X₀ σ σ' t ε) in
/-- **Two modules over the matter algebra for which the currents differ by the character `t · str`.** The linear
bijection `ε` from `N` to `N'` transforms the modes `X₀_x₍ₙ₎` of the currents into `X₀_x₍ₙ₎ + t str(E_x) δ_{n,0}`, and
it commutes with the sign operators. Nothing is assumed on the other elements of the matter algebra. -/
structure IsCurrentShift : Prop where
  /-- The modes of the currents. -/
  current : ∀ (x : I × I) (n : ℤ) (v : N), ε (S.act n (X₀.X x) v) = S'.act n (X₀.X x) (ε v) +
    if n = 0 ∧ x.1 = x.2 then ((t : K) * sgn K (p x.1)) • ε v else 0
  /-- The sign operators. -/
  sign : ∀ v, ε (σ.sign v) = σ'.sign (ε v)

/-- The map commutes with the powers of the sign operators. -/
private theorem IsCurrentShift.pow (h : IsCurrentShift X₀ σ σ' t ε) (q : Parity) (v : N) :
    ε (σ.pow q v) = σ'.pow q (ε v) := by
  cases q with
  | even => rfl
  | odd => exact h.sign v

/-! ### The map of the complexes -/

section Map

variable {J : Type*} (μ : GlRep K p J)

variable (h : IsCurrentShift X₀ σ σ' t ε)
include h

/-- The map `ε ⊗ τ ⊗ 1` commutes with the modes of the ghosts. -/
private theorem intertwines_ghost {q : Parity} {z : Ghosts K p} (hz : proj (𝕜 := K) q z = z) :
    Intertwines (gaugeComplex X₀ σ μ).mod (gaugeComplex X₀ σ' (μ.addStr t)).mod (gaugeComplex X₀ σ μ).carrier
      (gaugeShiftMap Ψ t ε.toLinearMap μ) (tensorInrHom (tensorInrHom z)) (tensorInrHom (tensorInrHom z)) :=
  fun n x hx => by
  refine gaugeComplex_eq_of_tmul μ (f := gaugeShiftMap Ψ t ε.toLinearMap μ ∘ₗ (gaugeComplex X₀ σ μ).mod.act n _)
    (g := (gaugeComplex X₀ σ' (μ.addStr t)).mod.act n _ ∘ₗ gaugeShiftMap Ψ t ε.toLinearMap μ)
    (fun v u hu w => ?_) hx
  rw [LinearMap.comp_apply, LinearMap.comp_apply, gaugeComplex_act_ghost X₀ σ μ hz, gaugeShiftMap_tmul,
    gaugeShiftMap_tmul, gaugeComplex_act_ghost X₀ σ' (μ.addStr t) hz, auxShift_signTwist Ψ μ t q hu]
  exact congrArg (· ⊗ₜ[K] _) (h.pow q v)

/-- The map `ε ⊗ τ ⊗ 1` commutes with the modes of the matter currents, the sums of the currents of the two factors. The
constants in the zero modes of the two currents cancel. -/
private theorem intertwines_matter (x : I × I) :
    Intertwines (gaugeComplex X₀ σ μ).mod (gaugeComplex X₀ σ' (μ.addStr t)).mod (gaugeComplex X₀ σ μ).carrier
      (gaugeShiftMap Ψ t ε.toLinearMap μ) ((gaugeData X₀).matter.K x) ((gaugeData X₀).matter.K x) := fun n y hy => by
  refine gaugeComplex_eq_of_tmul μ (f := gaugeShiftMap Ψ t ε.toLinearMap μ ∘ₗ (gaugeComplex X₀ σ μ).mod.act n _)
    (g := (gaugeComplex X₀ σ' (μ.addStr t)).mod.act n _ ∘ₗ gaugeShiftMap Ψ t ε.toLinearMap μ)
    (fun v u hu w => ?_) hy
  rw [LinearMap.comp_apply, LinearMap.comp_apply, gaugeComplex_act_matter X₀ σ μ, gaugeShiftMap_tmul,
    gaugeComplex_act_matter X₀ σ' (μ.addStr t), map_add, gaugeShiftMap_tmul, gaugeShiftMap_tmul,
    auxShift_currents Ψ μ t x n hu, LinearEquiv.coe_coe, h.current, h.pow]
  by_cases hx : n = 0 ∧ x.1 = x.2
  · rw [ite_eq_left hx, ite_eq_left hx, hx.2, Parity.add_self, TensorProduct.add_tmul,
      TensorProduct.sub_tmul, TensorProduct.tmul_sub, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul]
    change _ + _ + (ε v ⊗ₜ _ - _ • ε v ⊗ₜ _) = _ + ε v ⊗ₜ _
    abel
  · rw [ite_eq_right hx, ite_eq_right hx, add_zero, sub_zero]

/-- **The map `ε ⊗ τ ⊗ 1` is an isomorphism of modules over the BRST complex** in the sense of `IsModuleIso`, from
`N ⊗ V^{1-Ψ}_μ ⊗ ghosts` to `N' ⊗ V^{1-Ψ}_{μ'} ⊗ ghosts`, where `μ' = μ ⊗ (t · str)`. -/
theorem IsCurrentShift.isModuleIso : ComplexModule.IsModuleIso (gaugeComplex X₀ σ μ)
    (gaugeComplex X₀ σ' (μ.addStr t)) (gaugeShiftMap Ψ t ε.toLinearMap μ) := by
  have hb := fun a => intertwines_ghost μ h ((Cohomology.ghostFields (Cohomology.GlSuper.gl K p)).b_par a)
  have hc := fun a => intertwines_ghost μ h ((Cohomology.ghostFields (Cohomology.GlSuper.gl K p)).c_par a)
  exact
  { b := hb
    c := hc
    K := intertwines_matter μ h
    num_mem := fun x hx => neg_mem ((gaugeComplex X₀ σ μ).act_mem 0 _ x hx)
    num := fun x hx => (map_neg (gaugeShiftMap Ψ t ε.toLinearMap μ) _).trans
      (congrArg Neg.neg (ComplexModule.IsModuleIso.intertwines_numState hb hc 0 x hx))
    mem := fun x hx => tmulSpan_map_mem (fun _ _ => Submodule.mem_top)
      (fun y hy => tmulSpan_map_mem (fun u hu => auxShift_mem Ψ μ t hu) (fun _ _ => Submodule.mem_top) hy) hx
    inj := fun x hx => tmulSpan_map_eq_zero (fun v _ hv => (LinearEquiv.map_eq_zero_iff ε).mp hv)
      (fun y hy => tmulSpan_map_eq_zero (fun u hu => eq_zero_of_auxShift Ψ μ t hu) (fun _ _ hw => hw) hy) hx
    surj := fun y hy => exists_tmulSpan_map_eq (fun w _ => ⟨ε.symm w, Submodule.mem_top, ε.apply_symm_apply w⟩)
      (fun y hy => exists_tmulSpan_map_eq (fun u hu => exists_auxShift_eq Ψ μ t hu)
        (fun w _ => ⟨w, Submodule.mem_top, rfl⟩) hy) hy }

/-! ### The isomorphism of the cohomologies -/

/-- **A character can be moved from the matter module to the representation `μ`.** Let `ε` be a linear bijection from
the module `N` to the module `N'` over the matter algebra that transforms the modes `X₀_x₍ₙ₎` of the currents into
`X₀_x₍ₙ₎ + t str(E_x) δ_{n,0}`. Then the BRST cohomology of `N ⊗ V^{1-Ψ}_μ ⊗ ghosts` is isomorphic to the BRST
cohomology of `N' ⊗ V^{1-Ψ}_{μ'} ⊗ ghosts` with `μ' = μ ⊗ (t · str)`, for every `Ψ` and in every ghost number. -/
def gaugeModuleShiftEquiv (i : ℤ) : gaugeModuleH X₀ σ μ i ≃ₗ[K] gaugeModuleH X₀ σ' (μ.addStr t) i :=
  (h.isModuleIso μ).equivH Set.univ i

variable {C : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C] {u : C} {κ : K} (hu : IsCurrent (R := K) u κ)
  (h0 : ∀ c : C, prod (𝕜 := K) 0 u c = 0) (hnil : ∀ c : C, ∃ N, IsNil K u N c)
  (f : VertexAlgHom K C (commutant K X₀.par).carrier)

/-- **The isomorphism and the elements that commute with the currents.** Let `f` be a homomorphism from an even vertex
algebra `C` to the commutant of the currents in the matter algebra, and let `u ∈ C` be a current whose zero mode
vanishes and whose positive modes are locally nilpotent on `C`. Suppose that the map `ε` transforms the action of `C` on
`N` into the action on `N'`, shifted by `u`. Then the isomorphism of the cohomologies transforms the action of `C` on
the first cohomology into the action on the second one, shifted by `u`. -/
theorem isHom_gaugeModuleShiftEquiv
    (hε : ∀ (m : ℤ) (c : C) (v : N), ε (S.act m (f c).1 v) =
      finiteSum fun k => S'.act (m - k) (f (shiftCoeff (R := K) u k c)).1 (ε v)) (i : ℤ) :
    letI := gaugeModuleAct X₀ σ μ ((gaugeHom X₀ Set.univ).comp f) i
    letI := (letI := gaugeModuleAct X₀ σ' (μ.addStr t) ((gaugeHom X₀ Set.univ).comp f) i
      VertexModule.shift hu h0 hnil : VertexModule K C (gaugeModuleH X₀ σ' (μ.addStr t) i))
    VertexModule.IsHom K C (gaugeModuleShiftEquiv μ h i).toLinearMap := by
  intro m c y
  obtain ⟨A, hA⟩ := ModuleShift.exists_shiftCoeff hu h0 hnil c
  let S₂ := gaugeModuleAct X₀ σ' (μ.addStr t) ((gaugeHom X₀ Set.univ).comp f) i
  refine Eq.trans ?_ (VertexModule.shift_act_eq_sum hu h0 hnil hA m (gaugeModuleShiftEquiv μ h i y)).symm
  -- the cocycle `f(c) ⊗ 1 ⊗ 1`
  let z : C → ((gaugeData X₀).matter.cocycleSubalgebra Set.univ).carrier := fun c =>
    ⟨(gaugeEmbedding X₀).i (f c).1, (gaugeEmbedding X₀).i_mem_cocycles Set.univ (f c).2⟩
  refine (h.isModuleIso μ).equivH_act Set.univ i (u := z c) (v := fun k => z (shiftCoeff (R := K) u k c)) (A := A)
    (fun m x hx => ?_) m y
  clear hx
  -- it acts only on the first factor
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => (map_add _ _ _).symm
  | tmul v w =>
    have h1 : ∀ (m : ℤ) (c : C), (gaugeComplex X₀ σ' (μ.addStr t)).mod.act m (z c).1
        (gaugeShiftMap Ψ t ε.toLinearMap μ (v ⊗ₜ w)) =
          S'.act m (f c).1 (ε v) ⊗ₜ TensorProduct.map (auxShift Ψ μ t) LinearMap.id w := fun m c =>
      gaugeComplex_act_inl X₀ σ' (μ.addStr t) (f c).1 m (ε v) _
    rw [Finset.sum_congr rfl fun k _ => h1 _ _, ← TensorProduct.sum_tmul]
    refine (congrArg (gaugeShiftMap Ψ t ε.toLinearMap μ) (gaugeComplex_act_inl X₀ σ μ (f c).1 m v w)).trans ?_
    refine congrArg (· ⊗ₜ[K] _) ((hε m c v).trans (finiteSum_eq_sum_range fun k hk => ?_))
    rw [hA k hk, map_zero]
    exact congrArg (· (ε v)) (map_zero (S'.act (m - k)))

end Map

end W1Infinity.BRST
