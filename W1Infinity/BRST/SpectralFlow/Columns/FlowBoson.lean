module

public import W1Infinity.BRST.SpectralFlow.Reduction.FlowSpaces
public import W1Infinity.Boxes.FlowChains
public import W1Infinity.Boxes.PlanePartitionModules
public import W1Infinity.BRST.LineOperators.Weights.LineLevels

import W1Infinity.Boxes.ModuleIsomorphisms
import W1Infinity.BRST.LineOperators.LineSystem
import W1Infinity.BRST.LineOperators.OneIndex.BosonModules
import W1Infinity.BRST.LineOperators.OneIndex.OneIndexLegs
import W1Infinity.BRST.SpectralFlow.Columns.OneColumnFlow
import W1Infinity.Boxes.ShiftedModules
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The line spaces with a flow for one free boson

Let `Ψ` be irrational, let `n = 1`, and let there be no rows of `𝔤𝔩(M|L)`. Then the algebra is the affine algebra of
`𝔤𝔩(1)`, that is, one free boson with the current `Ê_oo` of the level `Ψ`. The flow is given by one number `h ≥ 0`. The
label of the representation `ρ` of `𝔤𝔩(1)` is a Young diagram `l` with at most one row, of the length `k`.

* `isTightModule_flowLine_boson`: **the line space with the flow `h` is the irreducible module of `W_{1+∞}` with the
  asymptotic Young diagrams `(ν, l, ∅)` for the box `(0, 0, 1)`**, where `ν` is a column with `h` cells.

*Proof.* For one column all vectors of the Weyl module are closed. So the line space with the flow is the same space as
the line space without a flow, and only the action of `W_{1+∞}` is different. The flow adds the number `hΨ` to the zero
mode of `Ê_oo`, which is `-k` without a flow. So we have a Fock module with another momentum. The generator `J` of
`W_{1+∞}` is mapped to `-Ê_oo/Ψ`. Therefore the module with the flow is the module without a flow, shifted by the
current `cJ` with `c = -hΨ = hε₂` (`shiftModule_act`). This corresponds to the shift `u ↦ u - c` of the spectral
parameter of the affine Yangian. The module without a flow is the irreducible module for the legs `(∅, l, ∅)`
(`isTightModule_hookLine_boson`). Its function is `(u - kε₁ - ε₃)/(u - kε₁)`, and the shifted function

    (u - kε₁ - hε₂ - ε₃)/(u - kε₁ - hε₂)

is the function of the legs `(ν, l, ∅)`. For these legs are the boxes that are neither `≥ (0, 0, 1)` nor `≥ (k, h, 0)`
(`legs_row_flow`). So the theorem follows from `IsTightModule.shift`.

The two actions are compared in two steps. The affine algebra of `𝔤𝔩(1)` is an even vertex algebra, and it is generated
by `Ê_oo`. So the module with the flow is the module shifted by the current `h Ê_oo`, because the modes of `Ê_oo` agree
(`bosonShift_act`). The homomorphism from `W_{1+∞}` to the affine algebra maps `cJ` to `h Ê_oo`, and the shift is
functorial (`ModuleShift.map_shiftCoeff`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE W1Inf BoxSet
open Cohomology (VertexSuperModule)

variable {K : Type*} [Field K] [Algebra ℚ K] {I J J' : Type*} [Fintype I] [DecidableEq I] [IsEmpty I] {p : I → Parity}
  {Ψ : K}

/-! ### The affine algebra of `𝔤𝔩(1)` -/

omit [Fintype I] [DecidableEq I] in
/-- There is only one matrix unit, `E_oo`. -/
private theorem eq_oo (x : Neg I (0 : Fin 1)) : x = ⟨(.inl 0, .inl 0), (deg_one_column _).le⟩ := by
  obtain ⟨⟨r | a, s | b⟩, hx⟩ := x
  · obtain rfl := Subsingleton.elim r 0
    obtain rfl := Subsingleton.elim s 0
    rfl
  · exact isEmptyElim b
  · exact isEmptyElim a
  · exact isEmptyElim a

omit [Algebra ℚ K] in
/-- The generators are the current `h = Ê_oo`. -/
private theorem gen_eq (x : Neg I (0 : Fin 1)) :
    Voa.gen (negOPE p (0 : Fin 1) Ψ) x = neg p (0 : Fin 1) Ψ (.inl 0) (.inl 0) := by
  rw [eq_oo x]
  exact (neg_eq_gen p (0 : Fin 1) Ψ (deg_one_column (.inl 0, .inl 0)).le).symm

/-- The affine algebra of `𝔤𝔩(1)` has no odd elements. -/
private theorem proj_odd_eq_zero (x : NegAlgebra p (0 : Fin 1) Ψ) : proj (𝕜 := K) Parity.odd x = 0 := by
  refine Voa.mem_of_homog (N := LinearMap.ker (proj (𝕜 := K) (V := NegAlgebra p (0 : Fin 1) Ψ) Parity.odd))
    proj_odd_vac (fun a m q w _ hw => ?_) x
  have hw' : proj (𝕜 := K) Parity.even w = w := by
    have h := proj_add (𝕜 := K) w
    rwa [show proj (𝕜 := K) Parity.odd w = 0 from hw, add_zero] at h
  have ha : proj (𝕜 := K) Parity.even (Voa.gen (negOPE p (0 : Fin 1) Ψ) a) = Voa.gen _ a := by
    rw [gen_eq]
    exact neg_homog p (0 : Fin 1) Ψ (.inl 0) (.inl 0)
  exact proj_eq_zero_of_homog (by decide) (isHomog_prod (𝕜 := K) m ha hw')

/-- **The affine algebra of `𝔤𝔩(1)` is an even vertex algebra.** -/
@[reducible] private def evenAlgebra : VertexAlgebra K (NegAlgebra p (0 : Fin 1) Ψ) where
  odd_eq_zero := proj_odd_eq_zero

attribute [local instance] evenAlgebra

/-- The current `h = Ê_oo` has the operator product `h(z)h(w) ~ Ψ/(z-w)²`. -/
private theorem isCurrent_neg : IsCurrent (R := K) (neg p (0 : Fin 1) Ψ (.inl 0) (.inl 0)) Ψ := by
  have h := neg_hasOPE_of_isEmpty p Ψ
  refine ⟨(h.zero () ()).trans ?_, h.one () (), fun k hk => h.ge_two () () k (by exact_mod_cast hk)⟩
  change Finsupp.linearCombination K _ 0 + (0 : K) • _ = 0
  rw [map_zero, zero_smul, add_zero]

/-- The zero mode of the current vanishes on the affine algebra. -/
private theorem prod_zero_neg (x : NegAlgebra p (0 : Fin 1) Ψ) :
    prod (𝕜 := K) 0 (neg p (0 : Fin 1) Ψ (.inl 0) (.inl 0)) x = 0 := by
  refine Voa.mem_of_homog (N := LinearMap.ker (prod (𝕜 := K) 0 (neg p (0 : Fin 1) Ψ (.inl 0) (.inl 0))))
    (prod_vac_nonneg 0 _ le_rfl) (fun a m q w _ hw => ?_) x
  rw [LinearMap.mem_ker, gen_eq, prod_zero_deriv w m (neg_homog p (0 : Fin 1) Ψ (.inl 0) (.inl 0))
    (neg_homog p (0 : Fin 1) Ψ (.inl 0) (.inl 0)), isCurrent_neg.zero, map_zero, LinearMap.zero_apply,
    LinearMap.mem_ker.mp hw, map_zero, smul_zero, add_zero]

/-- The positive modes of the current are locally nilpotent on the affine algebra. -/
private theorem exists_isNil_neg (x : NegAlgebra p (0 : Fin 1) Ψ) :
    ∃ N, IsNil K (neg p (0 : Fin 1) Ψ (.inl 0) (.inl 0)) N x := by
  let S : Submodule K (NegAlgebra p (0 : Fin 1) Ψ) :=
    { carrier := {x | ∃ N, IsNil K (neg p (0 : Fin 1) Ψ (.inl 0) (.inl 0)) N x}
      add_mem' := by
        rintro x y ⟨N, hN⟩ ⟨M, hM⟩
        exact ⟨max N M, (hN.mono (le_max_left _ _)).add (hM.mono (le_max_right _ _))⟩
      zero_mem' := ⟨0, fun l _ => by simpa using annWord_smul (R := K) l (0 : K) (0 : NegAlgebra p (0 : Fin 1) Ψ)⟩
      smul_mem' := by
        rintro c x ⟨N, hN⟩
        exact ⟨N, hN.smul c⟩ }
  have hS : S = ⊤ := by
    refine Voa.eq_top_of_creation_mem _ ⟨1, fun l hl => ?_⟩ fun a m v hm hv => ?_
    · obtain ⟨n, l, rfl⟩ := List.exists_cons_of_length_pos hl
      rw [annWord_cons, ← Voa.vac_eq, prod_vac_nonneg _ _ (by omega)]
      simpa using annWord_smul (R := K) l (0 : K) (0 : NegAlgebra p (0 : Fin 1) Ψ)
    · obtain ⟨N, hN⟩ := hv
      obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = -1 - (r : ℤ) := ⟨(-1 - m).toNat, by omega⟩
      rw [← Voa.prod_gen, gen_eq]
      exact ⟨N + 1, hN.create isCurrent_neg r⟩
  exact (hS ▸ Submodule.mem_top : x ∈ S)

/-- The current generates the affine algebra. -/
private theorem vertexClosure_neg :
    vertexClosure K {neg p (0 : Fin 1) Ψ (.inl 0) (.inl 0)} = ⊤ := by
  refine Voa.eq_top_of_mem _ vac_mem_vertexClosure fun a m v hv => ?_
  rw [← Voa.prod_gen, gen_eq]
  exact prod_mem_vertexClosure m _ _ (subset_vertexClosure rfl) hv

/-! ### The flow is a spectral shift -/

section Shift

variable (ρ : GlRep K (rowParity (n := 1) p) J)

/-- The algebra with letters as a module over the affine algebra of `𝔤𝔩(1)`, without a flow. -/
@[reducible] private def bosonAct : VertexModule K (NegAlgebra p (0 : Fin 1) Ψ) (NegExt (0 : Fin 1) Ψ ρ) :=
  (VertexSuperModule.ofHom (negIncl (0 : Fin 1) Ψ ρ)).toVertexModule

/-- This module, shifted by the current `h Ê_oo`. -/
@[reducible] private def bosonShift (h : ℕ) : VertexModule K (NegAlgebra p (0 : Fin 1) Ψ) (NegExt (0 : Fin 1) Ψ ρ) :=
  letI := bosonAct (Ψ := Ψ) ρ
  VertexModule.shift (M := NegExt (0 : Fin 1) Ψ ρ) (ModuleShift.isCurrent_smul (h : K) isCurrent_neg)
    (ModuleShift.prod_zero_smul (h : K) prod_zero_neg) (ModuleShift.exists_isNil_smul (h : K) exists_isNil_neg)

/-- **The flow of one free boson is the shift by the current `h Ê_oo`.** -/
private theorem bosonShift_act (h : ℕ) (n : ℤ) (x : NegAlgebra p (0 : Fin 1) Ψ) (v : NegExt (0 : Fin 1) Ψ ρ) :
    (bosonShift ρ h).act n x v = (flowAct (0 : Fin 1) ![h] Ψ ρ).act n x v := by
  refine VertexModule.act_eq_of_vertexClosure (S := bosonShift ρ h)
    (S' := (flowAct (0 : Fin 1) ![h] Ψ ρ).toVertexModule) vertexClosure_neg ?_ n x v
  rintro _ rfl n v
  let := bosonAct (Ψ := Ψ) ρ
  refine (VertexModule.shift_smul_act_self isCurrent_neg prod_zero_neg exists_isNil_neg (h : K) n v).trans ?_
  have h1 := (negFlow p (0 : Fin 1) ![h] Ψ).module_gen (VertexSuperModule.ofHom (negIncl (0 : Fin 1) Ψ ρ)) n
    ⟨(.inl 0, .inl 0), (deg_one_column _).le⟩ v
  rw [gen_eq, negFlow_const_one_inl, show sdim K p = 0 from Finset.sum_of_isEmpty _, sub_zero,
    show (negFlow p (0 : Fin 1) ![h] Ψ).charge ⟨(.inl 0, .inl 0), (deg_one_column _).le⟩ = 0 from sub_self _,
    add_zero] at h1
  refine Eq.trans ?_ h1.symm
  rw [ite_smul, zero_smul]
  rfl

variable [Finite J'] {ψ : K} (φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p (0 : Fin 1) Ψ).carrier)
  (σ : GlRep K p J')

/-- **The action on the line space with a flow is the shifted action on the line space without a flow.** The shift is
the one by the current `-hΨ J`. -/
private theorem shiftModule_act (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1) (hJ : (φ (W1Inf.J 1 (-Ψ) ψ)).1 = hookField p (0 : Fin 1) Ψ 0)
    (h : ℕ) (n : ℤ) (x : W1Inf K 1 (-Ψ) ψ) (Φ : hookLine (0 : Fin 1) Ψ ρ σ) (j : J') :
    ((letI := hookLineAct ρ φ σ; shiftModule 1 (-Ψ) ψ (hookLine (0 : Fin 1) Ψ ρ σ) (-(h * Ψ))).act n x Φ).1 j =
      (flowAct (0 : Fin 1) ![h] Ψ ρ).act n (φ x).1 (Φ.1 j) := by
  let := hookLineAct ρ φ σ
  let φ' : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (NegAlgebra p (0 : Fin 1) Ψ) := (hookCoset p (0 : Fin 1) Ψ).valHom.comp φ
  -- the image of the current `-hΨ J` is the current `h Ê_oo`
  have h2 : φ' (-(h * Ψ) • W1Inf.J 1 (-Ψ) ψ) = (h : K) • neg p (0 : Fin 1) Ψ (.inl 0) (.inl 0) := by
    rw [map_smul]
    change _ • (φ (W1Inf.J 1 (-Ψ) ψ)).1 = _
    rw [hJ, hookField_zero_of_isEmpty (0 : Fin 1) h1, smul_smul]
    congr 1
    field_simp
  have hc := ModuleShift.isCurrent_smul (-(h * Ψ)) (isCurrent_J (1 : K) (-Ψ) ψ)
  have hz := ModuleShift.prod_zero_smul (-(h * Ψ)) (current_zero (1 : K) (-Ψ) ψ)
  have hn := ModuleShift.exists_isNil_smul (-(h * Ψ)) (exists_isNil (1 : K) (-Ψ) (ψ := ψ))
  -- evaluation of the components
  let ev : hookLine (0 : Fin 1) Ψ ρ σ →ₗ[K] NegExt (0 : Fin 1) Ψ ρ := LinearMap.proj j ∘ₗ Submodule.subtype _
  refine (map_finiteSum ev (ModuleShift.exists_act_shiftCoeff hc hz hn x n Φ)).trans ?_
  rw [← bosonShift_act]
  refine finiteSum_congr fun k => ?_
  have h3 : φ' (shiftCoeff (R := K) (-(h * Ψ) • W1Inf.J 1 (-Ψ) ψ) k x) =
      shiftCoeff (R := K) ((h : K) • neg p (0 : Fin 1) Ψ (.inl 0) (.inl 0)) k (φ' x) := by
    rw [ModuleShift.map_shiftCoeff φ' hc hz (κ' := (h : K) ^ 2 * Ψ), h2]
    · rw [h2]; exact ModuleShift.isCurrent_smul (h : K) isCurrent_neg
    · rw [h2]; exact ModuleShift.prod_zero_smul (h : K) prod_zero_neg
  exact congrArg (fun u => prod (𝕜 := K) (n - k) (negIncl (0 : Fin 1) Ψ ρ u) (Φ.1 j)) h3

end Shift

/-! ### The legs -/

/-- **The legs for one free boson with a flow.** Let `l` have at most one row, with `k` cells, and let `m = ∅`. The legs
`(ν, l, ∅)`, where `ν` is a column with `h` cells, are the boxes that are neither `≥ (0, 0, 1)` nor `≥ (k, h, 0)`. -/
private theorem legs_row_flow {l m : YoungDiagram} (hl : (1, 0) ∉ l) (hm : m = ⊥) (h : ℕ) :
    legs ![flowDiagram ![h], l, m.transpose] = avoiding ![0, 0, 1] ⊓ avoiding ![l.rowLen 0, h, 0] := by
  subst hm
  refine BoxSet.ext (Set.ext fun b => mem_legs_iff.trans ?_)
  change (b 1, b 2) ∈ flowDiagram ![h] ∨ (b 2, b 0) ∈ l ∨ (b 0, b 1) ∈ (⊥ : YoungDiagram).transpose ↔
    ¬_ ≤ b ∧ ¬_ ≤ b
  rw [vec_le_iff, vec_le_iff, mem_flowDiagram, Fin.forall_fin_one, Matrix.cons_val_fin_one, mem_of_one_row hl,
    YoungDiagram.mem_transpose, or_iff_left (YoungDiagram.notMem_bot _)]
  dsimp only [Fin.val_zero]
  omega

/-! ### The theorem -/

/-- **The line space with a flow for one free boson.** Let `Ψ` be irrational, let `n = 1`, and let there be no rows of
`𝔤𝔩(M|L)`. Let `ρ` be a representation of `𝔤𝔩(1)` of contravariant type `l`, and let `σ` be a representation of
`𝔤𝔩(0|0)` of contravariant type `m`, so `m = ∅`. Then the line space with the flow `h` is an irreducible module of
`W_{1+∞}` with a lowest vector for the legs `(ν, l, mᵗ)`, where `ν` is a column with `h` cells, and the box `(0, 0, 1)`
is tight. The homomorphism `φ` from `W_{1+∞}` to the coset is fixed by its values on the fields of spin 1, 2 and 3. -/
theorem isTightModule_flowLine_boson (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) {l m : YoungDiagram} {ψ : K} [Finite J']
    {h : ℕ} {ρ : GlRep K (rowParity (n := 1) p) J} {σ : GlRep K p J'}
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p (0 : Fin 1) Ψ).carrier}
    (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p (0 : Fin 1) Ψ i) (hρ : ρ.IsContravariant l)
    (hσ : σ.IsContravariant m) :
    letI := flowLineAct (0 : Fin 1) ![h] ρ φ σ
    IsTightModule 1 (-Ψ) ψ ![flowDiagram ![h], l, m.transpose] (hookBox p 1) (flowLine (0 : Fin 1) ![h] Ψ ρ σ) := by
  have h0 := ne_zero_of_irrational hΨ
  have h1 := ne_one_of_irrational hΨ
  have hε := linearIndependent_of_irrational hΨ
  have hσ₃ := sigma₃_ne_zero_of_independent hε
  have hbox : hookBox p 1 = ![0, 0, 1] := by
    rw [hookBox, evenCount, oddCount, Finset.univ_eq_empty, Finset.filter_empty, Finset.filter_empty,
      Finset.card_empty]
  -- the labels: `l` has at most one row, and `m` is empty
  obtain ⟨hl, hm⟩ := labels_of_isEmpty hρ hσ
  -- the line space without a flow, and the shifted module
  let S₀ := hookLineAct ρ φ σ
  have hU := isTightModule_hookLine_boson hΨ hφ hρ hσ
  have hN := hU.level
  rw [hbox] at hU hN ⊢
  have hN' : IsTight ![flowDiagram ![h], l, m.transpose] ![0, 0, 1] := by
    refine isTight_of_eq_zero ?_ ⟨0, rfl⟩
    rw [legs_row_flow hl hm h]
    exact fun hb => hb.1 le_rfl
  have hc : legsSeq 1 (-Ψ) ψ ![flowDiagram ![h], l, m.transpose] =
      Yangian.shiftSeq (-(h * Ψ)) (legsSeq 1 (-Ψ) ψ ![⊥, l, m.transpose]) := by
    refine RationalModules.HasZerosPoles.unique hσ₃ (hasZerosPoles_legs_two hε hN (legs_row_flow hl hm h)) ?_
    have h2 : ∀ x : ℕ, boxWeight 1 (-Ψ) ![l.rowLen 0, h, x] = boxWeight 1 (-Ψ) ![l.rowLen 0, 0, x] + -(h * Ψ) :=
      fun x => by
        simp only [boxWeight, Matrix.cons_val]
        push_cast
        ring
    have h3 : ∀ x : ℕ, (![0, 0, 1] ⊔ ![l.rowLen 0, x, 0] : Box) = ![l.rowLen 0, x, 1] := fun x => by
      ext i
      fin_cases i <;> simp
    have h4 := (hasZerosPoles_legs_two hε hN (legs_row hl hm)).shiftSeq (-(h * Ψ))
    rwa [List.map_singleton, h3, ← h2, ← h2, ← h3] at h4
  have hS := hU.shift hN' hc
  have hE : hookLine (0 : Fin 1) Ψ ρ σ = flowLine (0 : Fin 1) ![h] Ψ ρ σ := by
    rw [hookLine, closedWeyl_one, flowLine, closedFlow_one]
  have hE' : letI := shiftModule 1 (-Ψ) ψ (hookLine (0 : Fin 1) Ψ ρ σ) (-(h * Ψ))
      letI := flowLineAct (0 : Fin 1) ![h] ρ φ σ
      VertexModule.IsHom K (W1Inf K 1 (-Ψ) ψ) (LinearEquiv.ofEq _ _ hE).toLinearMap := fun n x Φ =>
    Subtype.ext (funext fun j => shiftModule_act ρ φ σ h0 h1 (hφ 0) h n x Φ j)
  let S₁ := shiftModule 1 (-Ψ) ψ (hookLine (0 : Fin 1) Ψ ρ σ) (-(h * Ψ))
  let := flowLineAct (0 : Fin 1) ![h] ρ φ σ
  exact hS.congr hε (.of_isHom hE')

end W1Infinity.BRST.Hook
