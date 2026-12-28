module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistColumns
public import W1Infinity.BRST.SpectralFlow.Twist.TwistRowInjective
public import W1Infinity.BRST.SpectralFlow.Twist.TwistSingular
public import W1Infinity.BRST.SpectralFlow.Twist.TwistWeights

/-!
# The column map of the modules with the twist for one column is injective

Let `Ψ` be irrational and `ρ` a representation of `𝔤𝔩(1+M|L)` of contravariant type, and let all bases be finite. The
column map of `TwistColumns` for one column, the twist of the free field realization of the Weyl module of `ρ` followed
by isomorphisms, is injective, for all labels. So at the last step of the induction on the number of columns the column
map is not zero as soon as the line space is not zero, and it does not annihilate a vector of the lowest conformal
weight as soon as the line weight `w_Λ + c₀'` is not zero. The case of `n + 1 ≥ 2` columns is `TwistInjective`.

* `twistColumnMapRow_injective`: **one column is injective**.
* `rowTheta_act_eq_zero`, `rowTheta_twistEnergy_eq_zero`: the kernel of `rowTheta` is stable under all modes of the
  reduction and under the energy `E_T`.
* `rowTheta_lowestTwist_ne_zero`: **the image of the lowest vector `w₀[t]` under `rowTheta` is not zero**, for a top
  vector `t ≠ 0` on which `E_{r₀r₀}` acts by the weight of all basis vectors of `ρ₁`.
* `twistColumnMapRow_ne_zero`: **the column map is not zero if the line space with the twist is not zero.**
* `exists_twistColumnMapRow_lowest`: **if the line weight `w_Λ + c₀'` of the line space is not zero, the column map
  does not annihilate a vector `Ω` with `L₀ Ω = h_Λ Ω`**, where `h_Λ` is the conformal weight of the legs
  (`modeL_zero_twistLineWeight`).

*Proof of the injectivity.* By `twistColumnMapRow_injective_of_rowTheta` it suffices that the map `rowTheta` of
`TwistColumns` is injective: the twist of the free field realization followed by isomorphisms. Its kernel is stable
under all modes of the reduction (`rowTheta_act`, `rowTheta_act_eq_zero`), and under the energy `E_T`, which is a
combination of modes (`twistEnergy_eq_act`, `rowTheta_twistEnergy_eq_zero`). The lowest vector `t₀` of the block pair
is a top vector, a highest vector of `𝔤𝔩(M|L)` for some order, and an eigenvector of `E_{r₀r₀}` for the weight of
`ρ₁` (`exists_twistTop_of_isBlockPair`). If the kernel is not zero, it contains `w₀[t₀]` (`lowestTwist_mem_of_ne_bot`).
But the image of `w₀[t₀]` is not zero (`rowTheta_lowestTwist_ne_zero`).

*Proof that the image of `w₀[t₀]` is not zero.* It suffices that `rowTwist` does not annihilate it
(`rowTwist_eq_zero_of_rowTheta`), and `rowTwist` maps `w₀[t₀] = e^{-1}[x]` to `e^{-1} u` in the twist of the free
fields, with `u` the image of `x = ∏ Ê_{a,r₀}(-d) · t₀` (`Twisting.towerMap_towerDiv`). The vector `u` is not zero,
because the free field realization is injective on the Weyl module (`rowLift_injective`), and the modes `x_c(m)` of the
even pairs, `0 ≤ m < α`, annihilate it (`prod_rowPairField_x_rowLift_lowestClosed`). So `e^{-1} u ≠ 0` by
`towerDiv_rowData_ne_zero`.

*Proof of the other statements.* A nonzero element of the line space has a nonzero image. On the line weight
`w_Λ + c₀'` the operator `L₀` is `h_Λ` (`modeL_zero_twistLineWeight`).
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE W1Inf W1Infinity.Fock
open scoped TensorProduct

variable {K : Type u} [Field K] [Algebra ℚ K] {I I₀ J J₀ J₁ J₂ J' : Type} [Fintype I] [DecidableEq I] [Fintype I₀]
  [DecidableEq I₀] [IsEmpty I₀] {p : I → Parity} {p₀ : I₀ → Parity}

/-! ### The kernel of the twist of the free field realization -/

section Kernel

variable {Ψ : K} {α : ℕ} {ρ : GlRep K (rowParity (n := 1) p) J} {ρ₁ : GlRep K (rowParity (n := 1) p₀) J₁}
  {ρ₂ : GlRep K p J₂} (hb : ρ.IsBlockPair (rowSplit I I₀) ρ₁ ρ₂) [Finite J] [Finite J₁] [Finite J₂]

/-- **The kernel of `rowTheta` is stable under all modes of the reduction.** -/
theorem rowTheta_act_eq_zero {w : (twistFlowModule (0 : Fin 1) rfl Ψ ![α] ρ).carrier}
    (hw : rowTheta Ψ hb w = 0) (m : ℤ) (a : HookReduction p (0 : Fin 1) Ψ) :
    rowTheta Ψ hb ((twistFlowModule (0 : Fin 1) rfl Ψ ![α] ρ).mod.act m a w) = 0 := by
  rw [← hookClass_closedOne_representative p a, rowTheta_act, hw, map_zero]

/-- **The kernel of `rowTheta` is stable under the energy `E_T`**, which is a combination of modes of the
reduction (`twistEnergy_eq_act`). -/
theorem rowTheta_twistEnergy_eq_zero (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) {l : YoungDiagram}
    (hρ : ρ.IsContravariant l) {w : (twistFlowModule (0 : Fin 1) rfl Ψ ![α] ρ).carrier}
    (hw : rowTheta Ψ hb w = 0) : rowTheta Ψ hb (twistEnergy rfl Ψ ρ (isFlowShape_one α) w) = 0 := by
  have : CharZero K := algebraRat.charZero K
  rw [twistEnergy_eq_act rfl (isFlowShape_one α) hρ.casimir_apply hρ.sum_wt (ne_zero_of_irrational hΨ)]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, map_add, map_smul,
    rowTheta_act_eq_zero hb hw, hw, smul_zero, add_zero]

/-- **The image of the lowest vector is not zero**: for irrational `Ψ` and a nonzero top vector `t` on which `E_{r₀r₀}`
acts by the weight `w` of all basis vectors of `ρ₁`, the twist of the free field realization does not annihilate
`w₀[t]`. Such a vector exists (`exists_twistTop_of_isBlockPair`). -/
theorem rowTheta_lowestTwist_ne_zero (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) {t : J →₀ K} (ht : IsTwistTop ρ t)
    (h0 : t ≠ 0) {w : ℤ} (htw : ρ.op (.inl 0, .inl 0) t = (w : K) • t) (hw : ∀ j, ρ₁.wt j (.inl 0) = w) :
    rowTheta (α := α) Ψ hb (lowestTwist rfl Ψ ρ (isFlowShape_one α) ht) ≠ 0 := by
  intro h
  have h1 := rowTwist_eq_zero_of_rowTheta hb h
  let x : closedFlow (0 : Fin 1) ![α] Ψ ρ :=
    ⟨lowestClosed rfl Ψ ρ (![α] 0) t, lowestClosed_mem rfl Ψ ρ (isFlowShape_one α) ht⟩
  have e : rowTwist Ψ hb (lowestTwist rfl Ψ ρ (isFlowShape_one α) ht) =
      Twisting.towerDiv (rowData p₀ Ψ α) (rowBundled Ψ ρ₂ α ρ₁) 1
        (rowBase Ψ hb (closedFlowClass (0 : Fin 1) ![α] Ψ ρ x)) := by
    exact Twisting.towerMap_towerDiv (RowRel (p₀ := p₀) (Ψ := Ψ)) (twistData p (0 : Fin 1) Ψ rfl ![α])
      (rowData p₀ Ψ α) (flowBundled (0 : Fin 1) ![α] Ψ ρ) (rowBundled Ψ ρ₂ α ρ₁) (rowBase Ψ hb)
      (fun _ _ hab m v => rowBase_act Ψ hb hab m v) (forall₂_rowRel_twistData Ψ) 1 _
  rw [e] at h1
  -- the realization of the representative of the class
  have h2 : closedRowIncl Ψ ρ₂ (rowBaseClosed Ψ hb (closedFlowClass (0 : Fin 1) ![α] Ψ ρ x)) =
      rowLift Ψ hb (lowestClosed (q := (0 : Fin 1)) rfl Ψ ρ α t) := by
    rw [closedRowIncl_rowBaseClosed, IsFlowShape.flowRepresentative_closedFlowClass]
    rfl
  have hinj : Function.Injective (TensorProduct.map (closedFlowClass (0 : Fin 1) ![α] Ψ ρ₁)
      (LinearMap.id : (ρ₂.weylModule Ψ ⊗[K] Pairs K p) →ₗ[K] _)) :=
    TensorProduct.map_injective_of_flat_flat _ _ ((isFlowShape_one α).closedFlowClass_bijective (0 : Fin 1) Ψ ρ₁).1
      Function.injective_id
  refine towerDiv_rowData_ne_zero (fun c hc m _ => ?_) (fun h3 => ?_) h1
  · -- the modes `x_c(m)` annihilate the image
    have hx : proj (𝕜 := K) Parity.even (Voa.gen (pairOPE K p) (.inl c)) = Voa.gen (pairOPE K p) (.inl c) := by
      have h := Voa.gen_homog (pairOPE K p) (.inl c)
      rwa [show (pairOPE K p).par (.inl c) = Parity.even from hc] at h
    change LinearMap.lTensor _ (LinearMap.lTensor _ (Voa.op (pairOPE K p) (.inl c) (m : ℤ)))
      (TensorProduct.map (closedFlowClass (0 : Fin 1) ![α] Ψ ρ₁) LinearMap.id
        (rowBaseClosed Ψ hb (closedFlowClass (0 : Fin 1) ![α] Ψ ρ x))) = 0
    -- `f ⊗ 1` commutes with `1 ⊗ B`
    rw [LinearMap.lTensor_map, LinearMap.comp_id, ← LinearMap.id_comp (LinearMap.lTensor _ _), ← LinearMap.map_lTensor]
    refine (map_eq_zero_iff _ hinj).mpr (closedRowIncl_injective Ψ ρ₂ ?_)
    rw [map_zero, closedRowIncl, map_map_lTensor_lTensor, ← closedRowIncl, h2, ← prod_rowPairField_eq hx]
    exact prod_rowPairField_x_rowLift_lowestClosed hb ht htw hw α hc m
  · -- the vector is not zero, because the free field realization is injective on the Weyl module
    have h4 : TensorProduct.map (closedFlowClass (0 : Fin 1) ![α] Ψ ρ₁) LinearMap.id
        (rowBaseClosed Ψ hb (closedFlowClass (0 : Fin 1) ![α] Ψ ρ x)) = 0 := h3
    have h5 : rowLift Ψ hb (lowestClosed (q := (0 : Fin 1)) rfl Ψ ρ α t) = 0 := by
      rw [← h2, (map_eq_zero_iff _ hinj).mp h4, map_zero]
    have h6 : lowestClosed (q := (0 : Fin 1)) rfl Ψ ρ (![α] 0) t = 0 :=
      rowLift_injective Ψ hb hΨ ((closedFlow_one (0 : Fin 1) ![α] Ψ ρ).le x.2) h5
    exact lowestClosed_not_mem (g := ![α]) rfl Ψ ρ h0 (by rw [h6]; exact zero_mem _)


end Kernel

/-! ### One column -/

section Row

variable {Ψ : K} {α : ℕ} {ρ : GlRep K (rowParity (n := 1) p) J} {ρ₁ : GlRep K (rowParity (n := 1) p₀) J₁}
  {ρ₂ : GlRep K p J₂} (hb : ρ.IsBlockPair (rowSplit I I₀) ρ₁ ρ₂) (σ : GlRep K p J') (σ₀ : GlRep K p₀ J₀)
  (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) [Finite J] [Finite J₁] [Finite J₂] [Finite J'] [Unique J₀]
  {l : YoungDiagram} (hρ : ρ.IsContravariant l)
include hΨ hρ

/-- **One column is injective.** Let `Ψ` be irrational, `ρ` of contravariant type, and `σ₀` a representation with one
basis vector. Then the map of the line spaces with the twist for one column, the twist of the free field realization
followed by isomorphisms, is injective. -/
theorem twistColumnMapRow_injective : Function.Injective (twistColumnMapRow (α := α) Ψ hb σ σ₀) := by
  refine twistColumnMapRow_injective_of_rowTheta Ψ hb σ σ₀ ?_
  obtain ⟨o, t₀, w, ho, ht₀, h0, hh, htw, hw⟩ := exists_twistTop_of_isBlockPair hb
  refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
  by_contra hne
  -- the kernel is stable under the modes and the energy; if it is not zero, it contains `w₀[t₀]`
  have hmem := lowestTwist_mem_of_ne_bot hΨ hρ ho ht₀ h0 hh (LinearMap.ker (rowTheta (α := α) Ψ hb))
    (fun m c v hv => rowTheta_act_eq_zero hb (LinearMap.mem_ker.mp hv) m c)
    (fun v hv => rowTheta_twistEnergy_eq_zero hb hΨ hρ (LinearMap.mem_ker.mp hv))
    ((Submodule.ne_bot_iff _).mpr ⟨v, hv, hne⟩)
  exact rowTheta_lowestTwist_ne_zero hb hΨ ht₀ h0 htw hw hmem

/-- **One column is not zero if the line space is not zero.** -/
theorem twistColumnMapRow_ne_zero (hU : twistLine (0 : Fin 1) rfl Ψ ![α] ρ σ ≠ ⊥) :
    twistColumnMapRow (α := α) Ψ hb σ σ₀ ≠ 0 := by
  obtain ⟨Φ, hΦ, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  intro h0
  apply hne
  -- a nonzero element has a nonzero image
  have h1 : (⟨Φ, hΦ⟩ : twistLine (0 : Fin 1) rfl Ψ ![α] ρ σ) = 0 :=
    (injective_iff_map_eq_zero _).mp (twistColumnMapRow_injective hb σ σ₀ hΨ hρ) _
      (by rw [h0, LinearMap.zero_apply])
  exact (Submodule.mk_eq_zero _ _).mp h1

/-- **One column does not annihilate a vector of the lowest conformal weight**, if the line weight `w_Λ + c₀'` of the
line space with the twist is not zero: there is an element `Ω` with `L₀ Ω = h_Λ Ω`, where `h_Λ` is the conformal
weight of the legs `(ν, l, mᵗ)`, whose image is not zero. -/
theorem exists_twistColumnMapRow_lowest {m : YoungDiagram} (hσ : σ.IsContravariant m) {ψ : K}
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p (0 : Fin 1) Ψ).carrier}
    (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p (0 : Fin 1) Ψ i)
    (hL : twistLineWeight rfl Ψ ρ (isFlowShape_one α) σ (flowLegsWeight ![α] l m + twistShift p α) ≠ ⊥) :
    letI := twistLineAct (0 : Fin 1) rfl Ψ ![α] ρ φ σ
    ∃ Ω : twistLine (0 : Fin 1) rfl Ψ ![α] ρ σ,
      modeL 1 (-Ψ) ψ (twistLine (0 : Fin 1) rfl Ψ ![α] ρ σ) 0 Ω =
        legsWeight 1 (-Ψ) ψ ![flowDiagram ![α], l, m.transpose] • Ω ∧ twistColumnMapRow Ψ hb σ σ₀ Ω ≠ 0 := by
  obtain ⟨Ω, hΩ, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
  refine ⟨Ω, ?_, fun h0 => hne ((injective_iff_map_eq_zero _).mp (twistColumnMapRow_injective hb σ σ₀ hΨ hρ) _ h0)⟩
  -- on the line weight `w_Λ + c₀'` the operator `L₀` is the conformal weight of the legs
  have h1 : legsWeight 1 (-Ψ) ψ ![flowDiagram ![α], l, m.transpose] + ((flowLegsWeight ![α] l m + twistShift p α -
      twistShift p (![α] 0) - flowLegsWeight ![α] l m : ℤ) : K) =
        legsWeight 1 (-Ψ) ψ ![flowDiagram ![α], l, m.transpose] := by
    rw [Matrix.cons_val_zero, add_sub_cancel_right, sub_self, Int.cast_zero, add_zero]
  exact (modeL_zero_twistLineWeight rfl hΨ (isFlowShape_one α) hρ hσ hφ hΩ).trans
    (congrArg (fun c : K => c • Ω) h1)

end Row

end W1Infinity.BRST.Hook
