module

public import W1Infinity.BRST.Cohomology.SquareZeroExtension
public import W1Infinity.BRST.Cohomology.ModuleIntegrable
public import W1Infinity.BRST.SpectralFlow.Modules.GaugeModuleCoeff

import Mathlib.Tactic.Module

/-!
# Realizing current modules in the square-zero extension

The general extension of a vertex superalgebra by a module is constructed in
`W1Infinity.BRST.Cohomology.SquareZeroExtension`. Here we apply it to the current modules used in BRST reduction.

* `isRealization_squareZero`: **the module is realized** in the square-zero extension, with the currents
  `X₀.map inl`, the subspace `0 × N` and the shift `0`.
* `integrableSquareZero`: **an integrable action** of the currents on `V` and on `N` gives an integrable action on
  `V ⋉ N`, with the subspaces `F w × F' w`.

The realization is the formula `(a, 0)₍ₙ₎(0, x) = (0, a₍ₙ₎x)` and the parity of `0 × N` given by `σ`. The subspaces of
the integrable action are products of the subspaces for `V` and for `N`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Cohomology

open W1Infinity.VOA VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

/-! ### The realization and the integrability -/

section Realization

open Cohomology.GlSuper (glForm Integrable ModuleIntegrable wtSpace mem_wtSpace moduleWtSpace)

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {p : I → Parity} {Ψ : K}
  {A₀ : Type*} [AddCommGroup A₀] [Module K A₀] [VertexSuperAlgebra K A₀]
  (X₀ : Currents (glForm K p (Ψ - 1 - sdim K p) 1) A₀) {N : Type*} [AddCommGroup N] [Module K N]
  {S : VertexSuperModule K A₀ N} (σ : ModuleSign S) (TN : Module.End K N)
  (hT : ∀ (n : ℤ) (a : A₀) (x : N), TN (S.act n a x) = S.act n a (TN x) - (n : K) • S.act (n - 1) a x)

/-- **The module is realized in the square-zero extension**: the currents `X₀.map inl`, the subspace `0 × N`, the
shift `0` and the map `x ↦ (0, x)`. -/
theorem isRealization_squareZero :
    IsRealization X₀ σ (X₀.map (SquareZero.inl S σ TN hT)) (LinearMap.range (SquareZero.inr S σ TN hT)) 0
      (SquareZero.inr S σ TN hT) where
  current x n v := by
    rw [show (X₀.map (SquareZero.inl S σ TN hT)).X x = SquareZero.inl S σ TN hT (X₀.X x) from rfl,
      SquareZero.prod_inl_inr]
    split_ifs <;> simp
  sign v := (SquareZero.signTwist_inr S σ TN hT v).symm
  inj v hv := congrArg Prod.snd hv
  range := rfl

/-- **The integrable action on the square-zero extension**: the subspaces are the products `F w × F' w` of the
subspaces of an integrable action on `A₀` and of an integrable action on the module. -/
def integrableSquareZero {κ' : Form (Cohomology.GlSuper.gl K p)} (Y : Inverse κ') (hA : Integrable X₀ (X₀.L Y))
    (hN : ModuleIntegrable X₀ S (S.act 1 (X₀.Ω Y))) :
    Integrable (X₀.map (SquareZero.inl S σ TN hT)) ((X₀.map (SquareZero.inl S σ TN hT)).L Y) where
  F w := ((hA.F w).prod (hN.F w)).comap (SquareZero.equiv S σ TN hT).toLinearMap
  mono _ _ h := Submodule.comap_mono (Submodule.prod_mono (hA.mono h) (hN.mono h))
  fin w := by
    have := hA.fin w
    have := hN.fin w
    have : Module.Finite K ((hA.F w).prod (hN.F w)) :=
      Module.Finite.equiv (Submodule.prodEquiv (hA.F w) (hN.F w)).symm
    rw [Submodule.comap_equiv_eq_map_symm]
    infer_instance
  exh := by
    refine eq_top_iff.mpr fun x _ => ?_
    obtain ⟨w₁, h₁⟩ := (Submodule.mem_iSup_of_directed _ hA.mono.directed_le).mp
      (hA.exh ▸ Submodule.mem_top : (SquareZero.equiv S σ TN hT x).1 ∈ _)
    obtain ⟨w₂, h₂⟩ := (Submodule.mem_iSup_of_directed _ hN.mono.directed_le).mp
      (hN.exh ▸ Submodule.mem_top : (SquareZero.equiv S σ TN hT x).2 ∈ _)
    exact Submodule.mem_iSup_of_mem (max w₁ w₂) (Submodule.mem_comap.mpr
      (Submodule.mem_prod.mpr ⟨hA.mono (le_max_left _ _) h₁, hN.mono (le_max_right _ _) h₂⟩))
  zero a w x hx := by
    rw [Submodule.mem_comap, Submodule.mem_prod] at hx ⊢
    rw [← (SquareZero.equiv S σ TN hT).symm_apply_apply x, show (X₀.map (SquareZero.inl S σ TN hT)).X a =
      SquareZero.inl S σ TN hT (X₀.X a) from rfl, LinearEquiv.coe_coe, SquareZero.equiv_prod_inl]
    exact ⟨hA.zero a w _ hx.1, hN.zero a w _ hx.2⟩
  pos_zero a n x hx := by
    rw [Submodule.mem_comap, Submodule.mem_prod] at hx
    apply (SquareZero.equiv S σ TN hT).injective
    rw [map_zero, ← (SquareZero.equiv S σ TN hT).symm_apply_apply x, show (X₀.map (SquareZero.inl S σ TN hT)).X a =
      SquareZero.inl S σ TN hT (X₀.X a) from rfl, SquareZero.equiv_prod_inl]
    exact Prod.ext (hA.pos_zero a n _ hx.1) (hN.pos_zero a n _ hx.2)
  pos a n w x hx := by
    rw [Submodule.mem_comap, Submodule.mem_prod] at hx ⊢
    rw [← (SquareZero.equiv S σ TN hT).symm_apply_apply x, show (X₀.map (SquareZero.inl S σ TN hT)).X a =
      SquareZero.inl S σ TN hT (X₀.X a) from rfl, LinearEquiv.coe_coe, SquareZero.equiv_prod_inl]
    exact ⟨hA.pos a n w _ hx.1, hN.pos a n w _ hx.2⟩
  L_mem w x hx := by
    -- the Sugawara vector of the mapped currents is the image of the Sugawara vector
    have hΩ : (X₀.map (SquareZero.inl S σ TN hT)).Ω Y = SquareZero.inl S σ TN hT (X₀.Ω Y) := by
      simp only [Currents.Ω, map_sum, map_smul, VertexAlgHom.map_prod]
      rfl
    rw [Submodule.mem_comap, Submodule.mem_prod] at hx ⊢
    rw [← (SquareZero.equiv S σ TN hT).symm_apply_apply x,
      show (X₀.map (SquareZero.inl S σ TN hT)).L Y = prod (𝕜 := K) 1 ((X₀.map (SquareZero.inl S σ TN hT)).Ω Y) from rfl,
      hΩ, LinearEquiv.coe_coe, SquareZero.equiv_prod_inl]
    exact ⟨hA.L_mem w _ hx.1, hN.L_mem w _ hx.2⟩
  wt := by
    set e := SquareZero.equiv S σ TN hT with he
    have hX : ∀ i : I, (X₀.map (SquareZero.inl S σ TN hT)).X (i, i) = SquareZero.inl S σ TN hT (X₀.X (i, i)) :=
      fun i => rfl
    -- the vectors `(u, 0)` and `(0, v)` of integral weights
    have h1 : ∀ u : A₀, e.symm (u, 0) ∈ ⨆ l, wtSpace (X₀.map (SquareZero.inl S σ TN hT)) l := fun u => by
      refine Submodule.iSup_induction (fun l => wtSpace X₀ l)
        (motive := fun u => e.symm (u, 0) ∈ ⨆ l, wtSpace (X₀.map (SquareZero.inl S σ TN hT)) l)
        (hA.wt ▸ Submodule.mem_top) (fun l u hu => Submodule.mem_iSup_of_mem l ((mem_wtSpace _).mpr fun i => ?_))
        (by rw [Prod.mk_zero_zero, map_zero]; exact zero_mem _)
        (fun u u' h h' => by rw [← add_zero (0 : N), ← Prod.mk_add_mk, map_add]; exact add_mem h h')
      apply e.injective
      rw [Cohomology.GlSuper.z, hX, he, SquareZero.equiv_prod_inl, map_smul, LinearEquiv.apply_symm_apply]
      exact Prod.ext ((mem_wtSpace X₀).mp hu i) (by simp)
    have h2 : ∀ v : N, e.symm (0, v) ∈ ⨆ l, wtSpace (X₀.map (SquareZero.inl S σ TN hT)) l := fun v => by
      refine Submodule.iSup_induction (fun l => moduleWtSpace X₀ S l)
        (motive := fun v => e.symm (0, v) ∈ ⨆ l, wtSpace (X₀.map (SquareZero.inl S σ TN hT)) l)
        (hN.wt ▸ Submodule.mem_top) (fun l v hv => Submodule.mem_iSup_of_mem l ((mem_wtSpace _).mpr fun i => ?_))
        (by rw [Prod.mk_zero_zero, map_zero]; exact zero_mem _)
        (fun v v' h h' => by rw [← add_zero (0 : A₀), ← Prod.mk_add_mk, map_add]; exact add_mem h h')
      have hv' := (Submodule.mem_iInf _).mp hv i
      rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hv'
      apply e.injective
      rw [Cohomology.GlSuper.z, hX, he, SquareZero.equiv_prod_inl, map_smul, LinearEquiv.apply_symm_apply]
      exact Prod.ext (by simp) hv'
    refine eq_top_iff.mpr fun x _ => ?_
    rw [← e.symm_apply_apply x, show e x = ((e x).1, 0) + (0, (e x).2) by simp, map_add]
    exact add_mem (h1 _) (h2 _)

end Realization

end W1Infinity.BRST.Cohomology
