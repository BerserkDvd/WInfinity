module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistLastColumnMap

/-!
# The column maps of the modules with the twist: one column

The induction on the number `n` of columns removes one column at a time, by the twists of the maps in `FlowEmbeddings`.
The map for the last column is in `TwistLastColumnMap`, the map for one column in this file. For irrational `Ψ` they are
homomorphisms of modules of `W_{1+∞}`, and injective if `ρ` is of contravariant type (`twistColumnMapRow_injective` of
`TwistInjectiveRow`, `twistColumnMapLast_injective` of `TwistInjective` if the projection `ρ → ρ₁ ⊗ ρ₂` is not zero).

* `twistColumnMapRow`: **one column**, `n = 1`, for indices of all parities: the twist of the free field realization of
  the Weyl module of `𝔤𝔩(1+M|L)` (`exists_rowLift`), followed by `twistTensorEquiv` and by the isomorphism of the
  twisted flowed pairs with the pairs (`exists_pairFlowEquiv_mixed`), applied to the components of the homomorphisms:

      twistLine 0 (α) ρ σ → flowLine 0 (α) ρ₁ σ₀ ⊗ matterLine Ψ ρ₂ σ.

  It is injective as soon as the map `rowTheta` of the components is injective
  (`twistColumnMapRow_injective_of_rowTheta`).
* `isHom_twistColumnMapRow`: **the map is a homomorphism of modules of `W_{1+∞}`**, which acts on the tensor product
  through the coproduct.

The map is `rowColumnMap` if all bases are finite and `σ₀` has one basis vector, and zero otherwise
(`twistColumnMapRow_eq`). All statements about the map are for this case.

*Proof for one column.* The free field realization `f : V_ρ → V_{ρ₁} ⊗ V_{ρ₂} ⊗ P` (`rowLift`, from `exists_rowLift`)
intertwines the modes of `a` with the modes of `rowHom a` on the tensor product in which the first factor and the pairs
have the flow `α` (`rowLift_flowAct`). Here the flow of the pairs of both parities is `module_rowExtHom_mixed`, and
`rowFlowAct_eq_rowTensorModule` identifies the action `rowFlowAct` on the tensor product with the tensor product of
the three modules. The values on the Weyl module lie in the tensor product of the Weyl modules (`rowLift_mem`), so on
the classes `f` gives a map `rowBase` from the reduction to the tensor product of three modules (`rowBase_act`). The
roots `Ê_{u,r₀}` go to the pairs `1 ⊗ 1 ⊗ y_u` (`rowRel_root`), so the twist data correspond
(`forall₂_rowRel_twistData`) and the tower map `rowTwist` goes to the tower of the data `(1 ⊗ 1 ⊗ y_u, α - m)`. Two
applications of `twistTensorEquiv` move the tower to the pairs, and the isomorphism of the twisted flowed pairs with the
pairs without a flow (`rowPairEquiv`; it intertwines all modes by `VertexSuperModule.map_act_of_gen`) gives the map
`rowTheta : T(A) → V_{ρ₁} ⊗ V_{ρ₂} ⊗ P` with the flow `α` only in the first factor (`rowTheta_act`). There the currents
of `𝔤𝔩(M|L)` act by the total currents (`rowFlowAct_inr`), so the components of a homomorphism from `σ` go to a
homomorphism for the currents `1 ⊗ X` (`rowLine`). All vectors of the Weyl module of `ρ₁` have one parity
(`exists_closedFlow_homog`), so the inverse of `homTensorEquivRight` gives an element of the tensor product of the line
spaces. The map is a homomorphism by `rowHom_hookHom` and `rowFlowAct_superTensorHom`, as in `FlowRow`.
-/

@[expose] public section

noncomputable section

universe u

/-! ### One column: the free fields with a flow, for indices of all parities -/

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open W1Infinity.BRST.Cohomology (VertexSuperModule ModuleSign inverseHom inverseHom_apply tmulSpan)
open scoped TensorProduct

section RowFree

variable {K : Type*} [Field K] [Algebra ℚ K] {I I₀ J₁ J₂ : Type*} [Fintype I] [DecidableEq I] [Fintype I₀]
  [DecidableEq I₀] {p : I → Parity} {p₀ : I₀ → Parity} (Ψ : K) (ρ₁ : GlRep K (rowParity (n := 1) p₀) J₁)
  (ρ₂ : GlRep K p J₂)

variable [IsEmpty I₀]

/-- **The flow of the currents of `𝔤𝔩(1+M|L)` corresponds to the flow of the free fields**, for indices of all parities.
The affine algebra of `𝔤𝔩(1+M|L)` acts on the algebra with letters through the free field realization. The flow `h` of
this module is the module in which the free fields act with the flow `h` of the first factor and with the flow `h` of
the pairs. -/
theorem module_rowExtHom_mixed (h : ℕ) :
    (negFlow p (0 : Fin 1) ![h] Ψ).module (VertexSuperModule.ofHom (rowExtHom Ψ ρ₁ ρ₂)) =
      (rowFlowAct Ψ ρ₁ ρ₂ h h).comap (rowHom p p₀ Ψ) := by
  have hF := isFreeFlow_rowFlowAct (p := p) Ψ ρ₁ ρ₂ h
  have H := row_freeFields p p₀ Ψ
  refine VertexSuperModule.ext_of_gen fun x n v => ?_
  obtain ⟨⟨r, s⟩, hx⟩ := x
  have hg : Voa.gen (negOPE p (0 : Fin 1) Ψ) ⟨(r, s), hx⟩ = neg p (0 : Fin 1) Ψ r s :=
    (neg_eq_gen p (0 : Fin 1) Ψ hx).symm
  have hS : ∀ m, (VertexSuperModule.ofHom (rowExtHom Ψ ρ₁ ρ₂)).act m (neg p (0 : Fin 1) Ψ r s) v =
      (VertexSuperModule.ofHom (rowIncl Ψ ρ₁ ρ₂)).act m (rowCurr p p₀ Ψ (r, s)) v := fun m =>
    congrArg (fun u => prod (𝕜 := K) m u v) (rowExtHom_neg Ψ ρ₁ ρ₂ r s)
  have h0 : ∀ r s hx, r ≠ s → (negFlow p (0 : Fin 1) ![h] Ψ).const ⟨(r, s), hx⟩ = 0 := fun r s hx hrs =>
    (negFlow_const_one h _).trans (ite_eq_right hrs)
  have hc : (negFlow p (0 : Fin 1) ![h] Ψ).charge ⟨(r, s), hx⟩ = rowFlow I ![h] r - rowFlow I ![h] s := rfl
  rw [Flow.module_gen, VertexSuperModule.comap_act, hg, rowHom_neg, hS, hc]
  rcases r with r | a <;> rcases s with s | b
  · obtain rfl := Subsingleton.elim r 0
    obtain rfl := Subsingleton.elim s 0
    refine Eq.trans ?_ (hF.current_diag_mixed H n v).symm
    rw [negFlow_const_one_inl, sub_self, add_zero, Int.cast_natCast]
    rfl
  · obtain rfl := Subsingleton.elim r 0
    refine Eq.trans ?_ (hF.current_upper_mixed H b n v).symm
    rw [h0 _ _ hx Sum.inl_ne_inr, zero_smul, ite_self, add_zero,
      show rowFlow I ![h] (.inl 0) - rowFlow I ![h] (.inr b) = h by change (h : ℤ) - 0 = h; exact sub_zero _]
    rfl
  · obtain rfl := Subsingleton.elim s 0
    refine Eq.trans ?_ (hF.current_lower a n v).symm
    rw [h0 _ _ hx Sum.inr_ne_inl, zero_smul, ite_self, add_zero,
      show rowFlow I ![h] (.inr a) - rowFlow I ![h] (.inl 0) = -h by change 0 - (h : ℤ) = -h; exact zero_sub _,
      ← sub_eq_add_neg]
    rfl
  · refine Eq.trans ?_ (hF.current_inner_mixed H a b n v).symm
    rw [negFlow_const_one_inr, Int.cast_natCast,
      show rowFlow I ![h] (.inr a) - rowFlow I ![h] (.inr b) = 0 from sub_self _, add_zero]
    refine congrArg₂ (· + ·) rfl ?_
    by_cases hn : n = 0 <;> by_cases hab : a = b <;> simp [hn, hab]


/-- **The free fields as a tensor product of three modules**: the algebra with the letters of `ρ₁` with the flow `h`,
the algebra with the letters of `ρ₂` without a flow, and the pairs with the flow of the charges `k`. -/
def rowTensorModule (h : ℕ) (k : I → ℤ) :
    VertexSuperModule K (NegAlgebra p₀ (0 : Fin 1) Ψ ⊗[K] Matter p Ψ) (RowExt Ψ ρ₁ ρ₂) :=
  VertexSuperModule.tensor (negSign (0 : Fin 1) ![h] Ψ ρ₁)
    (VertexSuperModule.tensor (ModuleSign.ofHom (extendHom (ρ₂.letters (Ψ - sdim K p) 1)))
      ((pairFlow (R := K) p k).module (VertexSuperModule.adjoint K (Pairs K p))))

omit [IsEmpty I₀] in
/-- The operators `σ^q` of the sign of the algebra with letters are the operators `v ↦ (-1)^{q|v|} v`. -/
theorem negSign_pow {q₁ : Fin 1} {g₁ : Fin 1 → ℕ} (r : Parity) (v : NegExt q₁ Ψ ρ₁) :
    (negSign q₁ g₁ Ψ ρ₁).pow r v = Cohomology.signTwist (𝕜 := K) r v := by
  cases r
  · exact (signTwist_even v).symm
  · rfl

omit [IsEmpty I₀] in
/-- The modes of the current of `𝔤𝔩(1)` in the tensor product of three modules. -/
theorem rowTensorModule_gen_left (h : ℕ) (k : I → ℤ) (x : Neg I₀ (0 : Fin 1)) (n : ℤ) (t : RowExt Ψ ρ₁ ρ₂) :
    (rowTensorModule Ψ ρ₁ ρ₂ h k).act n (Voa.gen (negOPE p₀ (0 : Fin 1) Ψ) x ⊗ₜ vac (𝕜 := K)) t =
      prod (𝕜 := K) (n + (negFlow p₀ (0 : Fin 1) ![h] Ψ).charge x)
        (negIncl (0 : Fin 1) Ψ ρ₁ (Voa.gen (negOPE p₀ (0 : Fin 1) Ψ) x) ⊗ₜ vac (𝕜 := K)) t +
          if n = 0 then (negFlow p₀ (0 : Fin 1) ![h] Ψ).const x • t else 0 := by
  induction t using TensorProduct.inductionOn with
  | add v w hv hw =>
    rw [map_add, hv, hw, map_add, smul_add]
    split_ifs <;> abel
  | tmul v w =>
    rw [rowTensorModule, VertexSuperModule.tensor_act_inl, CosetInvariants.tensor_prod_vac_right_tmul]
    change ((negFlow p₀ (0 : Fin 1) ![h] Ψ).module _).act n _ v ⊗ₜ w = _
    rw [Flow.module_gen, TensorProduct.add_tmul]
    split_ifs
    · rw [TensorProduct.smul_tmul']
      rfl
    · rw [TensorProduct.zero_tmul]
      rfl

omit [IsEmpty I₀] in
/-- The modes of the currents `A_ab` and of the pairs in the tensor product of three modules. -/
theorem rowTensorModule_gen_right (h : ℕ) (k : ℤ) (y : (I × I) ⊕ (I ⊕ I)) (n : ℤ) (t : RowExt Ψ ρ₁ ρ₂) :
    (rowTensorModule Ψ ρ₁ ρ₂ h fun _ => k).act n (vac (𝕜 := K) ⊗ₜ Sum.elim (matterCurr p Ψ) (matterPair p Ψ) y) t =
      prod (𝕜 := K) (n + (matterFlow p Ψ k).charge y)
        (vac (𝕜 := K) ⊗ₜ matterIncl Ψ ρ₂ (Sum.elim (matterCurr p Ψ) (matterPair p Ψ) y)) t := by
  have hO := (matter_hasOPE (p := p) Ψ).homog y
  induction t using TensorProduct.inductionOn with
  | add v w hv hw => rw [map_add, hv, hw, map_add]
  | tmul v w =>
    have hb : proj (𝕜 := K) ((MatterFields.matterOPE p Ψ).par y)
        (matterIncl Ψ ρ₂ (Sum.elim (matterCurr p Ψ) (matterPair p Ψ) y)) =
          matterIncl Ψ ρ₂ (Sum.elim (matterCurr p Ψ) (matterPair p Ψ) y) := by
      rw [← VertexAlgHom.map_proj, hO]
    change _ = prod (𝕜 := K) _ (CosetInvariants.tensorInrHom (𝕜 := K) (V := NegExt (0 : Fin 1) Ψ ρ₁)
      (matterIncl Ψ ρ₂ _)) (v ⊗ₜ w)
    rw [rowTensorModule, VertexSuperModule.tensor_act_inr _ _ n hO, Cohomology.prod_inr_tmul hb, negSign_pow]
    congr 1
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' => rw [map_add, hw, hw', map_add]
    | tmul w₁ w₂ =>
      rcases y with y | a
      · rw [show (matterFlow p Ψ k).charge (.inl y) = 0 from rfl, add_zero]
        change (VertexSuperModule.tensor _ _).act n (curr p (Ψ - sdim K p) 1 y ⊗ₜ vac (𝕜 := K)) (w₁ ⊗ₜ w₂) =
          prod (𝕜 := K) n (matterIncl Ψ ρ₂ (curr p (Ψ - sdim K p) 1 y ⊗ₜ vac (𝕜 := K))) (w₁ ⊗ₜ w₂)
        rw [VertexSuperModule.tensor_act_inl]
        exact (CosetInvariants.tensor_prod_vac_right_tmul n _ w₁ w₂).symm
      · have ha := Voa.gen_homog (pairOPE K p) a
        rw [Sum.elim_inr, matterIncl_pair]
        change (VertexSuperModule.tensor _ _).act n (vac (𝕜 := K) ⊗ₜ Voa.gen (pairOPE K p) a) (w₁ ⊗ₜ w₂) =
          prod (𝕜 := K) _ (CosetInvariants.tensorInrHom (𝕜 := K) (V := ρ₂.Ext (Ψ - sdim K p) 1)
            (Voa.gen (pairOPE K p) a)) (w₁ ⊗ₜ w₂)
        rw [VertexSuperModule.tensor_act_inr _ _ n ha, Cohomology.prod_inr_tmul ha, Flow.module_gen,
          show (pairFlow (R := K) p fun _ => k).const a = 0 from rfl, zero_smul, ite_self, add_zero]
        congr 1
        exact ModuleSign.adjoint_pow _ _

omit [IsEmpty I₀] in
/-- **The free fields with the flow of the pairs are the tensor product of three modules.** For the flow `h` of the
first factor and the charge `k` of all pairs the modules `rowFlowAct` and `rowTensorModule` agree. -/
theorem rowFlowAct_eq_rowTensorModule (h : ℕ) (k : ℤ) (u : NegAlgebra p₀ (0 : Fin 1) Ψ ⊗[K] Matter p Ψ) (n : ℤ)
    (t : RowExt Ψ ρ₁ ρ₂) : (rowFlowAct Ψ ρ₁ ρ₂ h k).act n u t = (rowTensorModule Ψ ρ₁ ρ₂ h fun _ => k).act n u t := by
  -- the union `j` of the two lists of generators
  let j : VertexAlgHom K ((negOPE p₀ (0 : Fin 1) Ψ).sum ((glOPE p (Ψ - sdim K p) 1).sum (pairOPE K p))).Voa
      (NegAlgebra p₀ (0 : Fin 1) Ψ ⊗[K] Matter p Ψ) :=
    (superTensorHom (VertexAlgHom.id _) (toTensor _ _)).comp (toTensor _ _)
  have hj : Function.Surjective j :=
    (TensorProduct.map_surjective Function.surjective_id (tensorEquiv _ _).surjective).comp (tensorEquiv _ _).surjective
  have h₁ : ∀ x, j (Voa.gen _ (.inl x)) = Voa.gen (negOPE p₀ (0 : Fin 1) Ψ) x ⊗ₜ vac (𝕜 := K) := fun x => by
    change superTensorHom _ _ (toTensor _ _ (Voa.gen _ (.inl x))) = _
    rw [toTensor_inl, superTensorHom_tmul, VertexAlgHom.map_vac]
    rfl
  have h₂ : ∀ y, j (Voa.gen _ (.inr y)) = vac (𝕜 := K) ⊗ₜ Sum.elim (matterCurr p Ψ) (matterPair p Ψ) y := fun y => by
    change superTensorHom _ _ (toTensor _ _ (Voa.gen _ (.inr y))) = _
    rw [toTensor_inr, superTensorHom_tmul, VertexAlgHom.map_vac, toTensor_gen_matter]
  -- it is enough to consider the generators
  obtain ⟨u, rfl⟩ := hj u
  refine VertexSuperModule.map_act_of_gen (S := (rowFlowAct Ψ ρ₁ ρ₂ h k).comap j)
    (S' := (rowTensorModule Ψ ρ₁ ρ₂ h fun _ => k).comap j) (N := ⊤) (θ := LinearMap.id)
    (fun _ _ _ _ => Submodule.mem_top) (fun x n v _ => ?_) u n Submodule.mem_top
  change (rowFlowAct Ψ ρ₁ ρ₂ h k).act n (j (Voa.gen _ x)) v = (rowTensorModule Ψ ρ₁ ρ₂ h fun _ => k).act n
    (j (Voa.gen _ x)) v
  rcases x with x | y
  · rw [h₁, rowFlowAct_gen_inl, rowTensorModule_gen_left]
  · rw [h₂, rowFlowAct_gen_inr, rowTensorModule_gen_right]

end RowFree

section RowBase

variable {K : Type u} [Field K] [Algebra ℚ K] {I I₀ J J₁ J₂ : Type} [Fintype I] [DecidableEq I] [Fintype I₀]
  [DecidableEq I₀] {p : I → Parity} {p₀ : I₀ → Parity} (Ψ : K)

variable (p) in
/-- For one column the affine algebra of `𝔭` is the algebra of its closed vectors. -/
def closedOne : VertexAlgHom K (NegAlgebra p (0 : Fin 1) Ψ) (hookClosed p (0 : Fin 1) Ψ).carrier where
  toLinearMap := LinearMap.codRestrict _ LinearMap.id fun v => mem_hookClosed_of_one p Ψ v
  map_proj' _ _ := rfl
  map_vac' := rfl
  map_T' _ := rfl
  map_prod' _ _ _ := rfl

variable {α : ℕ} {ρ : GlRep K (rowParity (n := 1) p) J} {ρ₁ : GlRep K (rowParity (n := 1) p₀) J₁}
  (ρ₂ : GlRep K p J₂)

/-- The module of the affine algebra of `𝔤𝔩(M|L)` on the Weyl module of `ρ₂`. -/
def weylModuleAct : VertexSuperModule K (VGl p Ψ) (ρ₂.weylModule Ψ) :=
  (VertexSuperModule.ofHom (extendHom (ρ₂.letters (Ψ - sdim K p) 1))).ofSubmodule fun n a _ hv =>
    prod_mem_weyl _ a n hv

/-- The sign operator of the Weyl module of `ρ₂`: `v ↦ (-1)^{|v|} v`. -/
def weylModuleSign : ModuleSign (weylModuleAct Ψ ρ₂) :=
  (ModuleSign.ofHom (extendHom (ρ₂.letters (Ψ - sdim K p) 1))).restrict _ fun _ hv =>
    add_mem (proj_mem_weyl _ _ hv) (Submodule.smul_mem _ _ (proj_mem_weyl _ _ hv))

/-- **The three factors of the free fields**, for the twist: the reduction of the last column `ρ₁` with the flow `α`,
the Weyl module of `ρ₂`, and the pairs with the flow `α`. -/
def rowBundled (α : ℕ) (ρ₁ : GlRep K (rowParity (n := 1) p₀) J₁) :
    Twisting.BundledSignedModule K (HookReduction p₀ (0 : Fin 1) Ψ ⊗[K] (VGl p Ψ ⊗[K] Pairs K p)) :=
  (flowBundled (0 : Fin 1) ![α] Ψ ρ₁).tensor
    ((⟨ρ₂.weylModule Ψ, weylModuleAct Ψ ρ₂, weylModuleSign Ψ ρ₂⟩ : Twisting.BundledSignedModule K (VGl p Ψ)).tensor
      (pairFlowModule (K := K) p fun _ => (α : ℤ)))

/-- The inclusion of the tensor product of the closed vectors of `ρ₁`, the Weyl module of `ρ₂` and the pairs in the
algebra of the free fields with letters. -/
def closedRowIncl : closedFlow (0 : Fin 1) ![α] Ψ ρ₁ ⊗[K] (ρ₂.weylModule Ψ ⊗[K] Pairs K p) →ₗ[K] RowExt Ψ ρ₁ ρ₂ :=
  TensorProduct.map (closedFlow (0 : Fin 1) ![α] Ψ ρ₁).subtype
    (TensorProduct.map (ρ₂.weylModule Ψ).subtype LinearMap.id)

/-- The inclusion is injective. -/
theorem closedRowIncl_injective : Function.Injective (closedRowIncl Ψ ρ₂ (α := α) (ρ₁ := ρ₁)) :=
  TensorProduct.map_injective_of_flat_flat _ _ (Submodule.injective_subtype _)
    (TensorProduct.map_injective_of_flat_flat _ _ (Submodule.injective_subtype _) Function.injective_id)

omit [Algebra ℚ K] in
/-- The tensor product of a subspace and of a subspace in the range of a linear map lies in the range of the tensor
product of the inclusion and of the map. -/
theorem tmulSpan_le_range_map {V W W' : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup W'] [Module K W'] (N : Submodule K V) {M : Submodule K W} {g : W' →ₗ[K] W}
    (hg : M ≤ LinearMap.range g) : tmulSpan N M ≤ LinearMap.range (TensorProduct.map N.subtype g) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨v, hv, w, hw, rfl⟩
  obtain ⟨w', rfl⟩ := hg hw
  exact ⟨⟨v, hv⟩ ⊗ₜ w', rfl⟩

/-- **The tensor product of the Weyl modules lies in the image of the inclusion.** -/
theorem rowModule_le_range : rowModule Ψ ρ₁ ρ₂ ≤ LinearMap.range (closedRowIncl Ψ ρ₂ (α := α) (ρ₁ := ρ₁)) := by
  rw [rowModule, ← closedFlow_one (0 : Fin 1) ![α] Ψ ρ₁]
  refine tmulSpan_le_range_map _ ?_
  rw [matterModule]
  exact tmulSpan_le_range_map _ fun w _ => ⟨w, rfl⟩

variable [IsEmpty I₀] [Finite J] [Finite J₁] [Finite J₂] {ρ₂} (hb : ρ.IsBlockPair (rowSplit I I₀) ρ₁ ρ₂)

/-- **The free field realization of the Weyl module of `ρ`**, a map with the properties of `exists_rowLift`. -/
def rowLift : NegExt (0 : Fin 1) Ψ ρ →ₗ[K] RowExt Ψ ρ₁ ρ₂ := (exists_rowLift Ψ ρ₁ ρ₂ hb).choose

omit [Finite J] in
/-- The free field realization intertwines the modes without a flow. -/
theorem rowLift_act (a : NegAlgebra p (0 : Fin 1) Ψ) (n : ℤ) (v : NegExt (0 : Fin 1) Ψ ρ) :
    rowLift Ψ hb (prod (𝕜 := K) n (negIncl (0 : Fin 1) Ψ ρ a) v) =
      prod (𝕜 := K) n (rowExtHom Ψ ρ₁ ρ₂ a) (rowLift Ψ hb v) :=
  (exists_rowLift Ψ ρ₁ ρ₂ hb).choose_spec.1 a n v

omit [Finite J] in
/-- The free field realization maps the Weyl module of `ρ` to the tensor product of the Weyl modules. -/
theorem rowLift_mem {v : NegExt (0 : Fin 1) Ψ ρ} (hv : v ∈ weyl (negRep (0 : Fin 1) Ψ ρ)) :
    rowLift Ψ hb v ∈ rowModule Ψ ρ₁ ρ₂ :=
  (exists_rowLift Ψ ρ₁ ρ₂ hb).choose_spec.2.1 v hv

/-- The free field realization is injective on the Weyl module of `ρ`, for irrational `Ψ`. -/
theorem rowLift_injective (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) {v : NegExt (0 : Fin 1) Ψ ρ}
    (hv : v ∈ weyl (negRep (0 : Fin 1) Ψ ρ)) (h0 : rowLift Ψ hb v = 0) : v = 0 :=
  (exists_rowLift Ψ ρ₁ ρ₂ hb).choose_spec.2.2 inferInstance hΨ v hv h0

omit [Finite J] in
/-- **The free field realization intertwines the modes with the flow** `α` with the modes of the tensor product of
three modules, in which the first factor and the pairs have the flow `α`. -/
theorem rowLift_flowAct (a : NegAlgebra p (0 : Fin 1) Ψ) (n : ℤ) (v : NegExt (0 : Fin 1) Ψ ρ) :
    rowLift Ψ hb ((flowAct (0 : Fin 1) ![α] Ψ ρ).act n a v) =
      (rowTensorModule Ψ ρ₁ ρ₂ α fun _ => (α : ℤ)).act n (rowHom p p₀ Ψ a) (rowLift Ψ hb v) := by
  rw [← rowFlowAct_eq_rowTensorModule]
  refine (Flow.map_module_act (F := negFlow p (0 : Fin 1) ![α] Ψ) (F' := negFlow p (0 : Fin 1) ![α] Ψ)
    (S' := VertexSuperModule.ofHom (rowExtHom Ψ ρ₁ ρ₂)) (f := VertexAlgHom.id _) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun x m v => rowLift_act Ψ hb _ m v) n a v).trans ?_
  rw [module_rowExtHom_mixed Ψ ρ₁ ρ₂ α]
  rfl

/-- **The free field realization on the reduction**: the map to the tensor product of the closed vectors of `ρ₁`, the
Weyl module of `ρ₂` and the pairs, for the representative of a class. -/
def rowBaseClosed : flowCohomology (0 : Fin 1) ![α] Ψ ρ 0 →ₗ[K]
    closedFlow (0 : Fin 1) ![α] Ψ ρ₁ ⊗[K] (ρ₂.weylModule Ψ ⊗[K] Pairs K p) :=
  (LinearEquiv.ofInjective (closedRowIncl Ψ ρ₂) (closedRowIncl_injective Ψ ρ₂)).symm.toLinearMap ∘ₗ
    (rowLift Ψ hb ∘ₗ (isFlowShape_one α).flowRepresentative (0 : Fin 1) Ψ ρ).codRestrict _ fun v =>
      rowModule_le_range Ψ ρ₂ (rowLift_mem Ψ hb (by
        rw [← closedFlow_one (0 : Fin 1) ![α] Ψ ρ]
        exact Submodule.coe_mem _))

/-- The free field realization on the reduction is the realization of the representative. -/
theorem closedRowIncl_rowBaseClosed (v : flowCohomology (0 : Fin 1) ![α] Ψ ρ 0) :
    closedRowIncl Ψ ρ₂ (rowBaseClosed Ψ hb v) =
      rowLift Ψ hb ((isFlowShape_one α).flowRepresentative (0 : Fin 1) Ψ ρ v) :=
  congrArg Subtype.val
    ((LinearEquiv.ofInjective (closedRowIncl Ψ ρ₂) (closedRowIncl_injective Ψ ρ₂)).apply_symm_apply ⟨_, _⟩)

/-- **The free field realization of the reduction**: the map to the tensor product of the reduction of the last
column, the Weyl module of `ρ₂` and the pairs. -/
def rowBase : flowCohomology (0 : Fin 1) ![α] Ψ ρ 0 →ₗ[K] flowCohomology (0 : Fin 1) ![α] Ψ ρ₁ 0 ⊗[K]
    (ρ₂.weylModule Ψ ⊗[K] Pairs K p) :=
  TensorProduct.map (closedFlowClass (0 : Fin 1) ![α] Ψ ρ₁) LinearMap.id ∘ₗ rowBaseClosed Ψ hb

variable {Ψ} in
/-- **The pairs of modes that the free field realization intertwines**: the class of an element `c` of the affine
algebra of `𝔤𝔩(1+M|L)`, and the class of its image `rowHom c` in the first factor. -/
def RowRel (a : HookReduction p (0 : Fin 1) Ψ) (b : HookReduction p₀ (0 : Fin 1) Ψ ⊗[K] (VGl p Ψ ⊗[K] Pairs K p)) :
    Prop :=
  ∃ c : NegAlgebra p (0 : Fin 1) Ψ, hookClass p 0 Ψ (closedOne p Ψ c) = a ∧
    superTensorHom ((hookClass p₀ 0 Ψ).comp (closedOne p₀ Ψ)) (VertexAlgHom.id _) (rowHom p p₀ Ψ c) = b

/-- The module of the tensor product of the closed vectors of `ρ₁`, the Weyl module of `ρ₂` and the pairs. -/
abbrev rowClosedModule (α : ℕ) (ρ₁ : GlRep K (rowParity (n := 1) p₀) J₁) :
    VertexSuperModule K ((hookClosed p₀ (0 : Fin 1) Ψ).carrier ⊗[K] (VGl p Ψ ⊗[K] Pairs K p))
      (closedFlow (0 : Fin 1) ![α] Ψ ρ₁ ⊗[K] (ρ₂.weylModule Ψ ⊗[K] Pairs K p)) :=
  VertexSuperModule.tensor (closedFlowSign (0 : Fin 1) ![α] Ψ ρ₁)
    (VertexSuperModule.tensor (weylModuleSign Ψ ρ₂) (pairFlowModule (K := K) p fun _ => (α : ℤ)).mod)

omit [IsEmpty I₀] [Finite J] [Finite J₁] [Finite J₂] in
/-- The inclusion of the three factors intertwines their modes with the modes of the free fields. -/
theorem closedRowIncl_act (m : ℤ) (d : (hookClosed p₀ (0 : Fin 1) Ψ).carrier ⊗[K] (VGl p Ψ ⊗[K] Pairs K p))
    (z : closedFlow (0 : Fin 1) ![α] Ψ ρ₁ ⊗[K] (ρ₂.weylModule Ψ ⊗[K] Pairs K p)) :
    closedRowIncl Ψ ρ₂ ((rowClosedModule Ψ α ρ₁ (ρ₂ := ρ₂)).act m d z) =
      (rowTensorModule Ψ ρ₁ ρ₂ α fun _ => (α : ℤ)).act m
        (superTensorHom (hookClosed p₀ (0 : Fin 1) Ψ).valHom (VertexAlgHom.id _) d) (closedRowIncl Ψ ρ₂ z) :=
  Twisting.map_tensor_act (f := (closedFlow (0 : Fin 1) ![α] Ψ ρ₁).subtype)
    (g := TensorProduct.map (ρ₂.weylModule Ψ).subtype LinearMap.id) (φ := (hookClosed p₀ (0 : Fin 1) Ψ).valHom)
    (ψ := VertexAlgHom.id _) _ _ _ _ (fun _ _ _ => rfl) (fun _ => rfl)
    (fun n b y => (Twisting.map_tensor_act (f := (ρ₂.weylModule Ψ).subtype) (g := LinearMap.id)
      (φ := VertexAlgHom.id _) (ψ := VertexAlgHom.id _) (weylModuleSign Ψ ρ₂)
        (pairFlowModule (K := K) p fun _ => (α : ℤ)).mod (ModuleSign.ofHom (extendHom (ρ₂.letters (Ψ - sdim K p) 1)))
        ((pairFlow (R := K) p fun _ => (α : ℤ)).module (VertexSuperModule.adjoint K (Pairs K p)))
        (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) n b y).trans (by rw [superTensorHom_id_id]; rfl)) m d z

/-- The free field realization on the classes of closed vectors intertwines the modes. -/
theorem rowBaseClosed_act (c : NegAlgebra p (0 : Fin 1) Ψ) (m : ℤ) (x : closedFlow (0 : Fin 1) ![α] Ψ ρ) :
    rowBaseClosed Ψ hb (closedFlowClass (0 : Fin 1) ![α] Ψ ρ ((closedFlowModule (0 : Fin 1) ![α] Ψ ρ).act m
      (closedOne p Ψ c) x)) = (rowClosedModule Ψ α ρ₁ (ρ₂ := ρ₂)).act m
        (superTensorHom (closedOne p₀ Ψ) (VertexAlgHom.id _) (rowHom p p₀ Ψ c))
          (rowBaseClosed Ψ hb (closedFlowClass (0 : Fin 1) ![α] Ψ ρ x)) := by
  refine closedRowIncl_injective Ψ ρ₂ ?_
  rw [closedRowIncl_act, closedRowIncl_rowBaseClosed, closedRowIncl_rowBaseClosed,
    IsFlowShape.flowRepresentative_closedFlowClass, IsFlowShape.flowRepresentative_closedFlowClass,
    coe_closedFlowModule_act, superTensorHom_superTensorHom]
  refine (rowLift_flowAct Ψ hb (α := α) c m x.1).trans ?_
  congr 2
  -- the closed vectors of the last column are all vectors
  induction rowHom p p₀ Ψ c using TensorProduct.inductionOn with
  | add y z hy hz => rw [map_add, ← hy, ← hz]
  | tmul y z => rfl

/-- **The free field realization of the reduction intertwines the modes** of the pairs of `RowRel`. -/
theorem rowBase_act {a : HookReduction p (0 : Fin 1) Ψ}
    {b : HookReduction p₀ (0 : Fin 1) Ψ ⊗[K] (VGl p Ψ ⊗[K] Pairs K p)} (hab : RowRel a b) (m : ℤ)
    (v : flowCohomology (0 : Fin 1) ![α] Ψ ρ 0) :
    rowBase Ψ hb ((flowModule (0 : Fin 1) ![α] Ψ ρ 0).act m a v) =
      (rowBundled Ψ ρ₂ α ρ₁).mod.act m b (rowBase Ψ hb v) := by
  obtain ⟨c, rfl, rfl⟩ := hab
  obtain ⟨x, rfl⟩ := ((isFlowShape_one α).closedFlowClass_bijective (0 : Fin 1) Ψ ρ).2 v
  rw [← closedFlowClass_act]
  refine (congrArg (TensorProduct.map (closedFlowClass (0 : Fin 1) ![α] Ψ ρ₁) LinearMap.id)
    (rowBaseClosed_act Ψ hb c m x)).trans ?_
  -- the classes of the last column intertwine the modes and the sign operators
  refine (Twisting.map_tensor_act (closedFlowSign (0 : Fin 1) ![α] Ψ ρ₁)
    (VertexSuperModule.tensor (weylModuleSign Ψ ρ₂) (pairFlowModule (K := K) p fun _ => (α : ℤ)).mod)
      (flowSign (0 : Fin 1) ![α] Ψ ρ₁ 0)
      (VertexSuperModule.tensor (weylModuleSign Ψ ρ₂) (pairFlowModule (K := K) p fun _ => (α : ℤ)).mod)
      (ψ := VertexAlgHom.id _) (fun n a x => closedFlowClass_act _ _ Ψ ρ₁ n a x)
      (fun x => (flowSign_closedFlowClass _ _ Ψ ρ₁ x).symm) (fun _ _ _ => rfl) m _ _).trans ?_
  rw [superTensorHom_superTensorHom]
  rfl

/-! ### The twist of the free field realization -/

/-- The Weyl module of `ρ₂` as a module over the affine algebra of `𝔤𝔩(M|L)` with its sign operator. -/
abbrev weylBundled (ρ₂ : GlRep K p J₂) : Twisting.BundledSignedModule K (VGl p Ψ) :=
  ⟨ρ₂.weylModule Ψ, weylModuleAct Ψ ρ₂, weylModuleSign Ψ ρ₂⟩

variable (p₀) in
/-- **The twist data of the free fields**: `(1 ⊗ 1 ⊗ y_u, α - m)` for the even indices `u` and `1 ≤ m ≤ α`, the images
of the data `(Ê_{u,r₀}, α - m)`. -/
abbrev rowData (α : ℕ) : List (Twisting.TwistDatum K (HookReduction p₀ (0 : Fin 1) Ψ ⊗[K] (VGl p Ψ ⊗[K] Pairs K p))) :=
  ((yData (K := K) p fun _ => α).map (Twisting.TwistDatum.inr (VGl p Ψ))).map
    (Twisting.TwistDatum.inr (HookReduction p₀ (0 : Fin 1) Ψ))

omit [Finite J] [Finite J₁] [Finite J₂] in
/-- **The roots are pairs**: `Ê_{u,r₀} ↦ 1 ⊗ 1 ⊗ y_u`. -/
theorem rowRel_root (u : I) : RowRel (p₀ := p₀) (reductionRoot p (0 : Fin 1) Ψ rfl u)
    (vac (𝕜 := K) ⊗ₜ (vac (𝕜 := K) ⊗ₜ Voa.gen (pairOPE K p) (.inr u))) :=
  ⟨rootCurr p 0 Ψ u, rfl, by
    rw [rootCurr, rowHom_neg]
    change superTensorHom _ _ (vac (𝕜 := K) ⊗ₜ matterPair p Ψ (.inr u)) = _
    rw [superTensorHom_tmul, VertexAlgHom.map_vac]
    rfl⟩

omit [Finite J] [Finite J₁] [Finite J₂] in
/-- **The twist data of the reduction and of the free fields correspond.** -/
theorem forall₂_rowRel_twistData : List.Forall₂ (Twisting.DatumRel (RowRel (p₀ := p₀) (Ψ := Ψ)))
    (twistData p (0 : Fin 1) Ψ rfl ![α]) (rowData p₀ Ψ α) := by
  rw [List.forall₂_map_right_iff, List.forall₂_map_right_iff, twistData, yData, evenIndices]
  refine Twisting.forall₂_flatMap _ fun u _ => ?_
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact List.forall₂_same.mpr fun i _ => ⟨rowRel_root Ψ u.1, rfl⟩

/-- **The twist of the free field realization**, a map of towers to the twist of the tensor product of three
modules. -/
def rowTwist : (twistFlowModule (0 : Fin 1) rfl Ψ ![α] ρ).carrier →ₗ[K]
    (Twisting.twistTower (rowData p₀ Ψ α) (rowBundled Ψ ρ₂ α ρ₁)).carrier :=
  Twisting.towerMap (RowRel (p₀ := p₀) (Ψ := Ψ)) (twistData p (0 : Fin 1) Ψ rfl ![α]) (rowData p₀ Ψ α)
    (flowBundled (0 : Fin 1) ![α] Ψ ρ) (rowBundled Ψ ρ₂ α ρ₁) (rowBase Ψ hb)
    (fun _ _ hab m v => rowBase_act Ψ hb hab m v) (forall₂_rowRel_twistData Ψ)

/-- The isomorphism of the twisted flowed pairs with the pairs (`exists_pairFlowEquiv_mixed`). -/
def rowPairEquiv (α : ℕ) : Pairs K p ≃ₗ[K]
    (Twisting.twistTower (yData (K := K) p fun _ => α) (pairFlowModule (K := K) p fun _ => (α : ℤ))).carrier :=
  (exists_pairFlowEquiv_mixed (K := K) (p := p) fun _ => α).choose

omit [Finite J] [Finite J₁] [Finite J₂] [IsEmpty I₀] in
/-- The inverse of the isomorphism of the pairs maps the modes of the twisted flowed pairs to the modes of the pairs. -/
theorem rowPairEquiv_symm_act (α : ℕ) (n : ℤ) (b : Pairs K p)
    (y : (Twisting.twistTower (yData (K := K) p fun _ => α) (pairFlowModule (K := K) p fun _ => (α : ℤ))).carrier) :
    (rowPairEquiv α).symm ((Twisting.twistTower (yData (K := K) p fun _ => α)
      (pairFlowModule (K := K) p fun _ => (α : ℤ))).mod.act n b y) =
        ((pairFlow (R := K) p fun _ => (0 : ℤ)).module (VertexSuperModule.adjoint K (Pairs K p))).act n b
          ((rowPairEquiv α).symm y) := by
  refine VertexSuperModule.map_act_of_gen (S := (Twisting.twistTower (yData (K := K) p fun _ => α)
    (pairFlowModule (K := K) p fun _ => (α : ℤ))).mod) (S' := (pairFlow (R := K) p fun _ => (0 : ℤ)).module
      (VertexSuperModule.adjoint K (Pairs K p))) (N := ⊤) (θ := (rowPairEquiv α).symm.toLinearMap)
    (fun _ _ _ _ => Submodule.mem_top) (fun x m v _ => ?_) b n Submodule.mem_top
  -- the generators: the isomorphism intertwines the modes of the generators
  obtain ⟨w, rfl⟩ := (rowPairEquiv α).surjective v
  have e : (rowPairEquiv α) (Voa.op (pairOPE K p) x m w) = (Twisting.twistTower (yData (K := K) p fun _ => α)
      (pairFlowModule (K := K) p fun _ => (α : ℤ))).mod.act m (Voa.gen (pairOPE K p) x) ((rowPairEquiv α) w) :=
    (exists_pairFlowEquiv_mixed (K := K) (p := p) fun _ => α).choose_spec.1 x m w
  change (rowPairEquiv α).symm ((Twisting.twistTower (yData (K := K) p fun _ => α)
      (pairFlowModule (K := K) p fun _ => (α : ℤ))).mod.act m (Voa.gen (pairOPE K p) x) ((rowPairEquiv α) w)) =
    ((pairFlow (R := K) p fun _ => (0 : ℤ)).module (VertexSuperModule.adjoint K (Pairs K p))).act m
      (Voa.gen (pairOPE K p) x) ((rowPairEquiv α).symm ((rowPairEquiv α) w))
  rw [← e, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, Flow.module_gen,
    show (pairFlow (R := K) p fun _ => (0 : ℤ)).const x = 0 from rfl, zero_smul, ite_self, add_zero,
    show (pairFlow (R := K) p fun _ => (0 : ℤ)).charge x = 0 by rcases x with x | x <;> simp [pairFlow], add_zero]
  exact (Voa.prod_gen _ _ _ _).symm


omit [IsEmpty I₀] [Finite J] [Finite J₂] in
/-- The representative of a class of the reduction of one column intertwines the modes through `representative`. -/
theorem flowRepresentative_one_act (n : ℤ) (a : HookReduction p₀ (0 : Fin 1) Ψ)
    (x : flowCohomology (0 : Fin 1) ![α] Ψ ρ₁ 0) :
    (isFlowShape_one α).flowRepresentative (0 : Fin 1) Ψ ρ₁ ((flowModule (0 : Fin 1) ![α] Ψ ρ₁ 0).act n a x) =
      (flowAct (0 : Fin 1) ![α] Ψ ρ₁).act n (representative p₀ (0 : Fin 1) Ψ a)
        ((isFlowShape_one α).flowRepresentative (0 : Fin 1) Ψ ρ₁ x) := by
  obtain ⟨c, rfl⟩ := (hookClass_bijective p₀ (0 : Fin 1) Ψ).2 a
  obtain ⟨y, rfl⟩ := ((isFlowShape_one α).closedFlowClass_bijective (0 : Fin 1) Ψ ρ₁).2 x
  rw [← closedFlowClass_act, IsFlowShape.flowRepresentative_closedFlowClass,
    IsFlowShape.flowRepresentative_closedFlowClass, representative_hookClass, coe_closedFlowModule_act]

omit [IsEmpty I₀] [Finite J] [Finite J₂] in
/-- The representative of a class of the reduction of one column intertwines the sign operators. -/
theorem flowRepresentative_one_sign (x : flowCohomology (0 : Fin 1) ![α] Ψ ρ₁ 0) :
    (isFlowShape_one α).flowRepresentative (0 : Fin 1) Ψ ρ₁ ((flowSign (0 : Fin 1) ![α] Ψ ρ₁ 0).sign x) =
      (negSign (0 : Fin 1) ![α] Ψ ρ₁).sign ((isFlowShape_one α).flowRepresentative (0 : Fin 1) Ψ ρ₁ x) := by
  obtain ⟨y, rfl⟩ := ((isFlowShape_one α).closedFlowClass_bijective (0 : Fin 1) Ψ ρ₁).2 x
  rw [flowSign_closedFlowClass, IsFlowShape.flowRepresentative_closedFlowClass,
    IsFlowShape.flowRepresentative_closedFlowClass]
  rfl

/-- **The twist of the free field realization, followed by the isomorphisms of the tensor factors and of the pairs**:
a map from the module with the twist for one column to the algebra of the free fields with letters, without a flow of
the pairs. -/
def rowTheta : (twistFlowModule (0 : Fin 1) rfl Ψ ![α] ρ).carrier →ₗ[K] RowExt Ψ ρ₁ ρ₂ :=
  TensorProduct.map ((isFlowShape_one α).flowRepresentative (0 : Fin 1) Ψ ρ₁)
      (TensorProduct.map (ρ₂.weylModule Ψ).subtype (rowPairEquiv α).symm.toLinearMap) ∘ₗ
    ((Twisting.twistTensorEquiv (yData (K := K) p fun _ => α) (weylBundled Ψ ρ₂)
      (pairFlowModule (K := K) p fun _ => (α : ℤ))).toLinearMap.lTensor _) ∘ₗ
    (Twisting.twistTensorEquiv ((yData (K := K) p fun _ => α).map (Twisting.TwistDatum.inr (VGl p Ψ)))
      (flowBundled (0 : Fin 1) ![α] Ψ ρ₁)
      ((weylBundled Ψ ρ₂).tensor (pairFlowModule (K := K) p fun _ => (α : ℤ)))).toLinearMap ∘ₗ
    rowTwist Ψ hb

omit [Finite J] [Finite J₁] [Finite J₂] in
/-- The representatives of the classes of the images of an element of the affine algebra of `𝔤𝔩(1+M|L)`. -/
theorem superTensorHom_representative_rowHom (c : NegAlgebra p (0 : Fin 1) Ψ) :
    superTensorHom (representative p₀ (0 : Fin 1) Ψ) (superTensorHom (VertexAlgHom.id _) (VertexAlgHom.id _))
      (superTensorHom (VertexAlgHom.id _) (VertexAlgHom.id _)
        (superTensorHom ((hookClass p₀ 0 Ψ).comp (closedOne p₀ Ψ)) (VertexAlgHom.id _) (rowHom p p₀ Ψ c))) =
      rowHom p p₀ Ψ c := by
  induction rowHom p p₀ Ψ c using TensorProduct.inductionOn with
  | add y z hy hz => rw [map_add, map_add, map_add, hy, hz]
  | tmul y z =>
    rw [superTensorHom_tmul, superTensorHom_tmul, superTensorHom_tmul, superTensorHom_id_id]
    exact congrArg (· ⊗ₜ z) (representative_hookClass p₀ (0 : Fin 1) Ψ _)

/-- **The twist of the free field realization intertwines the modes**: the class of an element `c` of the affine
algebra of `𝔤𝔩(1+M|L)` acts as `rowHom c` on the free fields, without a flow of the pairs. -/
theorem rowTheta_act (c : NegAlgebra p (0 : Fin 1) Ψ) (m : ℤ) (w : (twistFlowModule (0 : Fin 1) rfl Ψ ![α] ρ).carrier) :
    rowTheta Ψ hb ((twistFlowModule (0 : Fin 1) rfl Ψ ![α] ρ).mod.act m (hookClass p 0 Ψ (closedOne p Ψ c)) w) =
      (rowTensorModule Ψ ρ₁ ρ₂ α fun _ => (0 : ℤ)).act m (rowHom p p₀ Ψ c) (rowTheta Ψ hb w) := by
  -- the map of the towers, the two isomorphisms of the tensor factors, and the isomorphism of the pairs
  have e1 := Twisting.towerMap_act (RowRel (p₀ := p₀) (Ψ := Ψ)) (twistData p (0 : Fin 1) Ψ rfl ![α])
    (rowData p₀ Ψ α) (flowBundled (0 : Fin 1) ![α] Ψ ρ) (rowBundled Ψ ρ₂ α ρ₁) (rowBase Ψ hb)
    (fun _ _ hab m v => rowBase_act Ψ hb hab m v) (forall₂_rowRel_twistData Ψ) _ _ ⟨c, rfl, rfl⟩ m w
  have e2 := Twisting.twistTensorEquiv_act ((yData (K := K) p fun _ => α).map (Twisting.TwistDatum.inr (VGl p Ψ)))
    (flowBundled (0 : Fin 1) ![α] Ψ ρ₁) ((weylBundled Ψ ρ₂).tensor (pairFlowModule (K := K) p fun _ => (α : ℤ))) m
      (superTensorHom ((hookClass p₀ 0 Ψ).comp (closedOne p₀ Ψ)) (VertexAlgHom.id _) (rowHom p p₀ Ψ c))
      (rowTwist Ψ hb w)
  have e3 := Twisting.map_tensor_act (flowSign (0 : Fin 1) ![α] Ψ ρ₁ 0)
    (Twisting.twistTower ((yData (K := K) p fun _ => α).map (Twisting.TwistDatum.inr (VGl p Ψ)))
      ((weylBundled Ψ ρ₂).tensor (pairFlowModule (K := K) p fun _ => (α : ℤ)))).mod
    (flowSign (0 : Fin 1) ![α] Ψ ρ₁ 0)
    (VertexSuperModule.tensor (weylModuleSign Ψ ρ₂)
      (Twisting.twistTower (yData (K := K) p fun _ => α) (pairFlowModule (K := K) p fun _ => (α : ℤ))).mod)
    (f := LinearMap.id) (φ := VertexAlgHom.id _) (ψ := VertexAlgHom.id _) (fun _ _ _ => rfl) (fun _ => rfl)
    (fun n b y => Twisting.twistTensorEquiv_act (yData (K := K) p fun _ => α) (weylBundled Ψ ρ₂)
      (pairFlowModule (K := K) p fun _ => (α : ℤ)) n b y) m
    (superTensorHom ((hookClass p₀ 0 Ψ).comp (closedOne p₀ Ψ)) (VertexAlgHom.id _) (rowHom p p₀ Ψ c))
    (Twisting.twistTensorEquiv _ _ _ (rowTwist Ψ hb w))
  have e4 := Twisting.map_tensor_act (flowSign (0 : Fin 1) ![α] Ψ ρ₁ 0)
    (VertexSuperModule.tensor (weylModuleSign Ψ ρ₂)
      (Twisting.twistTower (yData (K := K) p fun _ => α) (pairFlowModule (K := K) p fun _ => (α : ℤ))).mod)
    (negSign (0 : Fin 1) ![α] Ψ ρ₁)
    (VertexSuperModule.tensor (ModuleSign.ofHom (extendHom (ρ₂.letters (Ψ - sdim K p) 1)))
      ((pairFlow (R := K) p fun _ => (0 : ℤ)).module (VertexSuperModule.adjoint K (Pairs K p))))
    (f := (isFlowShape_one α).flowRepresentative (0 : Fin 1) Ψ ρ₁)
    (g := TensorProduct.map (ρ₂.weylModule Ψ).subtype (rowPairEquiv α).symm.toLinearMap)
    (φ := representative p₀ (0 : Fin 1) Ψ) (ψ := superTensorHom (VertexAlgHom.id _) (VertexAlgHom.id _))
    (fun n a x => flowRepresentative_one_act Ψ n a x) (fun x => flowRepresentative_one_sign Ψ x)
    (fun n b y => Twisting.map_tensor_act (weylModuleSign Ψ ρ₂)
      (Twisting.twistTower (yData (K := K) p fun _ => α) (pairFlowModule (K := K) p fun _ => (α : ℤ))).mod
      (ModuleSign.ofHom (extendHom (ρ₂.letters (Ψ - sdim K p) 1)))
      ((pairFlow (R := K) p fun _ => (0 : ℤ)).module (VertexSuperModule.adjoint K (Pairs K p)))
      (φ := VertexAlgHom.id _) (ψ := VertexAlgHom.id _) (fun _ _ _ => rfl) (fun _ => rfl)
      (fun n b y => rowPairEquiv_symm_act α n b y) n b y) m
    (superTensorHom (VertexAlgHom.id _) (VertexAlgHom.id _)
      (superTensorHom ((hookClass p₀ 0 Ψ).comp (closedOne p₀ Ψ)) (VertexAlgHom.id _) (rowHom p p₀ Ψ c)))
    (LinearMap.lTensor _ (Twisting.twistTensorEquiv _ _ _).toLinearMap (Twisting.twistTensorEquiv _ _ _
      (rowTwist Ψ hb w)))
  rw [superTensorHom_representative_rowHom] at e4
  exact ((congrArg _ ((congrArg _ ((congrArg _ e1).trans e2)).trans e3)).trans e4)


/-- **The image of the twist of the free field realization lies in the tensor product of the Weyl modules.** -/
theorem rowTheta_mem (w : (twistFlowModule (0 : Fin 1) rfl Ψ ![α] ρ).carrier) :
    rowTheta Ψ hb w ∈ tmulSpan (closedFlow (0 : Fin 1) ![α] Ψ ρ₁) (matterModule Ψ ρ₂) := by
  refine Cohomology.tmulSpan_map_mem (N := ⊤) (M := ⊤) (fun v _ => Submodule.coe_mem _) (fun y _ => ?_)
    (by rw [Cohomology.tmulSpan_top]; trivial)
  exact Cohomology.tmulSpan_map_mem (N := ⊤) (M := ⊤) (fun v _ => Submodule.coe_mem _) (fun _ _ => trivial)
    (by rw [Cohomology.tmulSpan_top]; trivial)

variable {J' : Type} (σ : GlRep K p J')

/-- **The image of a homomorphism under the twist of the free field realization** is a homomorphism from `σ` for the
total currents of the matter algebra. -/
theorem rowTheta_mem_homSpace (Φ : twistLine (0 : Fin 1) rfl Ψ ![α] ρ σ) :
    (fun j => rowTheta Ψ hb (Φ.1 j)) ∈ homSpace ((matterExtCurrents Ψ ρ₂).map
      (CosetInvariants.tensorInrHom (𝕜 := K) (V := NegExt (0 : Fin 1) Ψ ρ₁)))
      (tmulSpan (closedFlow (0 : Fin 1) ![α] Ψ ρ₁) (matterModule Ψ ρ₂)) σ := by
  refine ⟨fun j => rowTheta_mem Ψ hb (Φ.1 j), fun x n j => ?_⟩
  -- the currents of `𝔤𝔩(M|L)` with the flow go to the total currents without a flow
  have h1 := rowTheta_act Ψ hb (innerCurr p (0 : Fin 1) Ψ x) n (Φ.1 j)
  rw [rowHom_innerCurr, ← rowFlowAct_eq_rowTensorModule, rowFlowAct_inr] at h1
  refine h1.symm.trans ?_
  have h2 := Φ.2 x n j
  refine (congrArg (rowTheta Ψ hb) h2).trans ?_
  split_ifs
  · rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, map_finsuppSum]
    exact Finsupp.sum_congr fun i _ => map_smul (rowTheta Ψ hb) _ _
  · exact map_zero _

/-- **The map of the line spaces for one column**: the twist of the free field realization applied to the components of
the homomorphisms. -/
def rowLine : twistLine (0 : Fin 1) rfl Ψ ![α] ρ σ →ₗ[K]
    homSpace ((matterExtCurrents Ψ ρ₂).map (CosetInvariants.tensorInrHom (𝕜 := K) (V := NegExt (0 : Fin 1) Ψ ρ₁)))
      (tmulSpan (closedFlow (0 : Fin 1) ![α] Ψ ρ₁) (matterModule Ψ ρ₂)) σ where
  toFun Φ := ⟨fun j => rowTheta Ψ hb (Φ.1 j), rowTheta_mem_homSpace Ψ hb σ Φ⟩
  map_add' Φ Φ' := Subtype.ext (funext fun j => map_add (rowTheta Ψ hb) (Φ.1 j) (Φ'.1 j))
  map_smul' c Φ := Subtype.ext (funext fun j => map_smul (rowTheta Ψ hb) c (Φ.1 j))

/-- The components of the image of a homomorphism under the map of the line spaces for one column. -/
theorem rowLine_apply (Φ : twistLine (0 : Fin 1) rfl Ψ ![α] ρ σ) (j : J') :
    (rowLine Ψ hb σ Φ).1 j = rowTheta Ψ hb (Φ.1 j) := rfl

omit [Finite J] [Finite J₁] [Finite J₂] in
/-- All vectors of the Weyl module of an irreducible representation of `𝔤𝔩(1)` have the same parity. -/
theorem exists_closedFlow_homog (hb₁ : ρ₁.IsIrreducible) :
    ∃ r : Parity, ∀ v ∈ closedFlow (0 : Fin 1) ![α] Ψ ρ₁, proj (𝕜 := K) r v = v := by
  have : CharZero K := algebraRat.charZero K
  obtain ⟨r, hr⟩ := hb₁.isBalanced
  exact ⟨r, fun v hv => ColumnSplit.weyl_homog_of_isEmpty (0 : Fin 1) Ψ ρ₁ (fun j => by
    rw [hr, ColumnSplit.weightParity_of_isEmpty, Parity.add_even]) hv.1⟩

end RowBase

end W1Infinity.BRST.Hook

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE W1Inf W1Infinity.Fock
open scoped TensorProduct

variable {K : Type u} [Field K] [Algebra ℚ K] {I I₀ J J₀ J₁ J₂ J' : Type} [Fintype I] [DecidableEq I] [Fintype I₀]
  [DecidableEq I₀] [IsEmpty I₀] {p : I → Parity} {p₀ : I₀ → Parity}

/-! ### One column -/

section Row

variable (Ψ : K) {α : ℕ} {ρ : GlRep K (rowParity (n := 1) p) J} {ρ₁ : GlRep K (rowParity (n := 1) p₀) J₁}
  {ρ₂ : GlRep K p J₂} (hb : ρ.IsBlockPair (rowSplit I I₀) ρ₁ ρ₂) (σ : GlRep K p J') (σ₀ : GlRep K p₀ J₀)

/-- The map for one column for finite bases: `rowLine` followed by the inverse of `homTensorEquivRight`. -/
def rowColumnMap [Finite J] [Finite J₁] [Finite J₂] [Finite J'] [Unique J₀] : twistLine (0 : Fin 1) rfl Ψ ![α] ρ σ →ₗ[K]
    flowLine (0 : Fin 1) ![α] Ψ ρ₁ σ₀ ⊗[K] matterLine Ψ ρ₂ σ :=
  (homTensorEquivRight (X₁ := hookExtCurrents (0 : Fin 1) Ψ ρ₁) (N₁ := closedFlow (0 : Fin 1) ![α] Ψ ρ₁)
    (σ₁ := σ₀) (X₂ := matterExtCurrents Ψ ρ₂) (N₂ := matterModule Ψ ρ₂) (σ₂ := σ)
    (exists_closedFlow_homog Ψ hb.irreducible₁).choose_spec).symm.toLinearMap ∘ₗ rowLine Ψ hb σ

open scoped Classical in
/-- **One column of the module with the twist**: the twist of the free field realization of the Weyl module of
`𝔤𝔩(1+M|L)`, followed by the isomorphism of the twisted flowed bosons for the even pairs and the flow of the odd pairs,
applied to the components. It is defined for finite bases and `σ₀` with one basis vector; otherwise it is zero. -/
def twistColumnMapRow (hb : ρ.IsBlockPair (rowSplit I I₀) ρ₁ ρ₂) (σ : GlRep K p J') (σ₀ : GlRep K p₀ J₀) :
    twistLine (0 : Fin 1) rfl Ψ ![α] ρ σ →ₗ[K]
    flowLine (0 : Fin 1) ![α] Ψ ρ₁ σ₀ ⊗[K] matterLine Ψ ρ₂ σ :=
  if hc : Finite J ∧ Finite J₁ ∧ Finite J₂ ∧ Finite J' ∧ Nonempty (Unique J₀) then
    haveI := hc.1
    haveI := hc.2.1
    haveI := hc.2.2.1
    haveI := hc.2.2.2.1
    letI : Unique J₀ := hc.2.2.2.2.some
    rowColumnMap Ψ hb σ σ₀
  else 0

/-- For finite bases and `σ₀` with one basis vector the map for one column is `rowColumnMap`. -/
theorem twistColumnMapRow_eq [Finite J] [Finite J₁] [Finite J₂] [Finite J'] [Unique J₀] :
    twistColumnMapRow (α := α) Ψ hb σ σ₀ = rowColumnMap (α := α) Ψ hb σ σ₀ := by
  rw [twistColumnMapRow, dite_eq_left ⟨inferInstance, inferInstance, inferInstance, inferInstance, ⟨inferInstance⟩⟩]
  congr 1
  exact Subsingleton.elim _ _

/-- **The map for one column is injective if the twist of the free field realization is injective**: it applies
`rowTheta` to the components and then the isomorphism `homTensorEquivRight`. -/
theorem twistColumnMapRow_injective_of_rowTheta [Finite J] [Finite J₁] [Finite J₂] [Finite J'] [Unique J₀]
    (h : Function.Injective (rowTheta (α := α) Ψ hb)) :
    Function.Injective (twistColumnMapRow (α := α) Ψ hb σ σ₀) := by
  rw [twistColumnMapRow_eq, rowColumnMap, LinearMap.coe_comp]
  exact (LinearEquiv.injective _).comp fun Φ Φ' hΦ =>
    Subtype.ext (funext fun j => h (congrFun (congrArg Subtype.val hΦ) j))

variable {Ψ} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) [Finite J] [Finite J₁] [Finite J₂] [Finite J'] [Unique J₀]
  {ψ₁ ψ₂ : K} (hψ₁ : ψ₁ = hookLevel p₀ 1 Ψ) (hψ₂ : ψ₂ = -(sdim K p) / (Ψ * (Ψ - 1)))
  {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) (ψ₁ + ψ₂)) (hookCoset p (0 : Fin 1) Ψ).carrier}
  {φ₁ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ₁) (hookCoset p₀ (0 : Fin 1) Ψ).carrier}
  {φ₂ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ₂) (cornerCoset p Ψ).carrier}
  (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p (0 : Fin 1) Ψ i)
  (hφ₁ : ∀ i, (φ₁ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p₀ (0 : Fin 1) Ψ i) (hφ₂ : IsCosetHom φ₂)
include hΨ hψ₁ hψ₂ hφ hφ₁ hφ₂

/-- **One column is a homomorphism of modules of `W_{1+∞}`**, which acts on the tensor product through the coproduct. -/
theorem isHom_twistColumnMapRow :
    letI := twistLineAct (0 : Fin 1) rfl Ψ ![α] ρ φ σ
    letI := flowLineAct (0 : Fin 1) ![α] ρ₁ φ₁ σ₀
    letI := matterLineAct ρ₂ σ φ₂
    letI := W1Inf.tensorModule 1 (-Ψ) ψ₁ ψ₂ (flowLine (0 : Fin 1) ![α] Ψ ρ₁ σ₀) (matterLine Ψ ρ₂ σ)
    VertexModule.IsHom K (W1Inf K 1 (-Ψ) (ψ₁ + ψ₂)) (M' := flowLine (0 : Fin 1) ![α] Ψ ρ₁ σ₀ ⊗[K] matterLine Ψ ρ₂ σ)
      (twistColumnMapRow Ψ hb σ σ₀) := by
  let := twistLineAct (0 : Fin 1) rfl Ψ ![α] ρ φ σ
  rw [twistColumnMapRow_eq (α := α) Ψ hb σ σ₀, rowColumnMap]
  let g₁ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ₁) (NegAlgebra p₀ (0 : Fin 1) Ψ) :=
    (hookCoset p₀ (0 : Fin 1) Ψ).valHom.comp φ₁
  let g₂ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ₂) (Matter p Ψ) := (cornerCoset p Ψ).valHom.comp φ₂
  refine isHom_homTensorEquivRight_symm_comp_of_act (flowCosetAct (0 : Fin 1) ![α] ρ₁ φ₁)
    (algebraModule ((matterIncl Ψ ρ₂).comp g₂))
    (fun c x m n v =>
      flowAct_commute (0 : Fin 1) ![α] Ψ ρ₁ (φ₁ c) (congrArg Subtype.val (proj_even_hom φ₁ c)) x m n v)
    (fun c m _ hv => flowAct_mem_closedFlow (0 : Fin 1) ![α] Ψ ρ₁ (φ₁ c).2.1 m hv) (fun c x m n v => ?_)
    (fun _ => matterIncl_mem_stab Ψ ρ₂ _) _ (W1Inf.coprod 1 (-Ψ) ψ₁ ψ₂) (rowLine Ψ hb σ) fun n a Φ j => ?_
  · -- the elements of the coset commute with the total currents
    change prod (𝕜 := K) (n : ℤ) _ (prod (𝕜 := K) m ((matterIncl Ψ ρ₂).comp g₂ c) v) = prod (𝕜 := K) m _ _
    rw [modes_comm ((matterExtCurrents Ψ ρ₂).par x) (proj_even_hom ((matterIncl Ψ ρ₂).comp g₂) c)
      (matterIncl_commute ρ₂ φ₂ c x) n m v, Parity.koszulSign_even_right, one_smul]
    rfl
  · -- the image of an element of `W_{1+∞}` in the free fields is the image of its coproduct
    refine (congrArg (rowTheta Ψ hb) (twistLineAct_act (0 : Fin 1) rfl Ψ ![α] ρ φ σ n a Φ j)).trans ?_
    refine (rowTheta_act Ψ hb (φ a).1 n (Φ.1 j)).trans ?_
    rw [← rowFlowAct_eq_rowTensorModule,
      rowHom_hookHom (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) hφ hφ₁ hφ₂ hψ₁ hψ₂]
    exact rowFlowAct_superTensorHom Ψ ρ₁ ρ₂ g₁ g₂ α n _ _

end Row

end W1Infinity.BRST.Hook
