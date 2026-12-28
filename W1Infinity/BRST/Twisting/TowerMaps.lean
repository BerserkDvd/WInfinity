module

public import W1Infinity.BRST.Twisting.TensorFactor
public import W1Infinity.BRST.Twisting.Functorial
public import W1Infinity.BRST.TensorFamilies
public import W1Infinity.VertexAlgebra.TensorHom
public import W1Infinity.VertexAlgebra.ModuleTensorHom
public import W1Infinity.BRST.LineOperators.Spaces.ModuleHoms

/-!
# Maps of towers of twists and their tensor products
-/

@[expose] public section

noncomputable section

/-! ### Maps of towers of twists -/

namespace W1Infinity.BRST.Twisting

open W1Infinity.VOA VertexSuperAlgebra
open W1Infinity.BRST.Cohomology (VertexSuperModule ModuleSign)
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K]

section TowerMap

variable {V W : Type*} [AddCommGroup V] [Module K V] [VertexSuperAlgebra K V] [AddCommGroup W] [Module K W]
  [VertexSuperAlgebra K W] (R : V → W → Prop)

/-- **Two twist data correspond** for a relation `R` between the vectors of two vertex superalgebras: their vectors are
a pair of `R`, and their modes are equal. -/
def DatumRel (d : TwistDatum K V) (d' : TwistDatum K W) : Prop := R d.u d'.u ∧ d.P = d'.P

/-- A map that intertwines the modes of the pairs of `R` intertwines the operators `u₍P₎` of two corresponding data. -/
theorem comp_act_eq_of_datumRel {d : TwistDatum K V} {d' : TwistDatum K W} (hd : DatumRel R d d')
    {X : BundledSignedModule K V} {Y : BundledSignedModule K W} (f : X.carrier →ₗ[K] Y.carrier)
    (hf : ∀ a b, R a b → ∀ (n : ℤ) v, f (X.mod.act n a v) = Y.mod.act n b (f v)) :
    f ∘ₗ X.mod.act d.P d.u = Y.mod.act d'.P d'.u ∘ₗ f :=
  LinearMap.ext fun v => (hf _ _ hd.1 d.P v).trans (by rw [hd.2]; rfl)

/-- **The map of two towers of twists.** Let `f : X → Y` intertwine the modes `a₍ₙ₎` and `b₍ₙ₎` for all pairs `(a, b)`
of the relation `R`, and let the data of the two lists correspond. Then `f` induces a map of the towers, step by step by
`twMap`. -/
def towerMap : (Ds : List (TwistDatum K V)) → (Ds' : List (TwistDatum K W)) → (X : BundledSignedModule K V) →
    (Y : BundledSignedModule K W) → (f : X.carrier →ₗ[K] Y.carrier) →
    (∀ a b, R a b → ∀ (n : ℤ) v, f (X.mod.act n a v) = Y.mod.act n b (f v)) →
    List.Forall₂ (DatumRel R) Ds Ds' → ((twistTower Ds X).carrier →ₗ[K] (twistTower Ds' Y).carrier)
  | [], [], _, _, f, _, _ => f
  | [], _ :: _, _, _, _, _, hD => absurd hD (by simp)
  | _ :: _, [], _, _, _, _, hD => absurd hD (by simp)
  | d :: Ds, d' :: Ds', X, Y, f, hf, hD =>
    towerMap Ds Ds' (twistStep d X) (twistStep d' Y)
      (twMap f (comp_act_eq_of_datumRel R (List.forall₂_cons.mp hD).1 f hf))
      (fun a b hab n w => by
        change twMap f _ ((twistModule X.mod d.even d.P d.nil).act n a w) =
          (twistModule Y.mod d'.even d'.P d'.nil).act n b (twMap f _ w)
        rw [twistModule_act, twistModule_act]
        exact twMap_twAct f _ _ _ (LinearMap.ext fun v => hf a b hab n v) w)
      (List.forall₂_cons.mp hD).2

/-- **The map of the towers intertwines the modes** of the pairs of `R`. -/
theorem towerMap_act : ∀ (Ds : List (TwistDatum K V)) (Ds' : List (TwistDatum K W)) (X : BundledSignedModule K V)
    (Y : BundledSignedModule K W) (f : X.carrier →ₗ[K] Y.carrier)
    (hf : ∀ a b, R a b → ∀ (n : ℤ) v, f (X.mod.act n a v) = Y.mod.act n b (f v))
    (hD : List.Forall₂ (DatumRel R) Ds Ds') (a : V) (b : W), R a b → ∀ (n : ℤ) (w : (twistTower Ds X).carrier),
      towerMap R Ds Ds' X Y f hf hD ((twistTower Ds X).mod.act n a w) =
        (twistTower Ds' Y).mod.act n b (towerMap R Ds Ds' X Y f hf hD w)
  | [], [], _, _, _, hf, _, a, b, hab, n, w => hf a b hab n w
  | [], _ :: _, _, _, _, _, hD, _, _, _, _, _ => absurd hD (by simp)
  | _ :: _, [], _, _, _, _, hD, _, _, _, _, _ => absurd hD (by simp)
  | _ :: Ds, _ :: Ds', _, _, _, _, hD, a, b, hab, n, w =>
    towerMap_act Ds Ds' _ _ _ _ (List.forall₂_cons.mp hD).2 a b hab n w

/-- **The map of the towers on the vectors `e^{-k} x`**: it maps `e^{-k} x` to `e'^{-k} f(x)`. -/
theorem towerMap_towerDiv : ∀ (Ds : List (TwistDatum K V)) (Ds' : List (TwistDatum K W))
    (X : BundledSignedModule K V) (Y : BundledSignedModule K W) (f : X.carrier →ₗ[K] Y.carrier)
    (hf : ∀ a b, R a b → ∀ (n : ℤ) v, f (X.mod.act n a v) = Y.mod.act n b (f v))
    (hD : List.Forall₂ (DatumRel R) Ds Ds') (k : Fin Ds.length → ℕ) (x : X.carrier),
      towerMap R Ds Ds' X Y f hf hD (towerDiv Ds X k x) =
        towerDiv Ds' Y (fun j => k (j.cast hD.length_eq.symm)) (f x)
  | [], [], _, _, _, _, _, _, _ => rfl
  | [], _ :: _, _, _, _, _, hD, _, _ => absurd hD (by simp)
  | _ :: _, [], _, _, _, _, hD, _, _ => absurd hD (by simp)
  | d :: Ds, d' :: Ds', X, Y, f, hf, hD, k, x => by
    refine (towerMap_towerDiv Ds Ds' _ _ _ _ (List.forall₂_cons.mp hD).2 (fun j => k j.succ) _).trans ?_
    change towerDiv Ds' (twistStep d' Y) _ (twMap f _ (twDiv (X.mod.act d.P d.u) x _)) = _
    rw [twMap_twDiv]
    rfl

/-- Two lists of lists over the same index list are related elementwise if the lists of every index are. -/
theorem forall₂_flatMap {α β γ : Type*} {S : β → γ → Prop} (L : List α) {F : α → List β} {G : α → List γ}
    (h : ∀ a ∈ L, List.Forall₂ S (F a) (G a)) : List.Forall₂ S (L.flatMap F) (L.flatMap G) := by
  induction L with
  | nil => exact List.Forall₂.nil
  | cons a L ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact List.rel_append (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem a hb))

end TowerMap

/-! ### Sign operators and tensor products -/

/-- **The restriction of a sign operator** to a subspace that is stable under the modes and under the sign. -/
def _root_.W1Infinity.BRST.Cohomology.ModuleSign.restrict {V M : Type*} [AddCommGroup V] [Module K V]
    [VertexSuperAlgebra K V] [AddCommGroup M] [Module K M] {S : VertexSuperModule K V M} (σ : ModuleSign S)
    {N : Submodule K M} (hN : ∀ (n : ℤ) (a : V), ∀ x ∈ N, S.act n a x ∈ N) (hσ : ∀ x ∈ N, σ.sign x ∈ N) :
    ModuleSign (S.ofSubmodule hN) where
  sign := σ.sign.restrict hσ
  sign_sign x := Subtype.ext (σ.sign_sign x.1)
  sign_act n _ _ ha x := Subtype.ext (σ.sign_act n ha x.1)

section TensorMap

variable {V₁ W₁ V₂ W₂ M₁ N₁ M₂ N₂ : Type*} [AddCommGroup V₁] [Module K V₁] [VertexSuperAlgebra K V₁]
  [AddCommGroup W₁] [Module K W₁] [VertexSuperAlgebra K W₁] [AddCommGroup V₂] [Module K V₂] [VertexSuperAlgebra K V₂]
  [AddCommGroup W₂] [Module K W₂] [VertexSuperAlgebra K W₂] [AddCommGroup M₁] [Module K M₁] [AddCommGroup N₁]
  [Module K N₁] [AddCommGroup M₂] [Module K M₂] [AddCommGroup N₂] [Module K N₂]
  {S₁ : VertexSuperModule K V₁ M₁} (σ₁ : ModuleSign S₁) (T₁ : VertexSuperModule K W₁ N₁)
  {S₂ : VertexSuperModule K V₂ M₂} (σ₂ : ModuleSign S₂) (T₂ : VertexSuperModule K W₂ N₂)
  {φ : VertexAlgHom K V₁ V₂} {ψ : VertexAlgHom K W₁ W₂} {f : M₁ →ₗ[K] M₂} {g : N₁ →ₗ[K] N₂}

/-- A map that intertwines two sign operators intertwines their powers. -/
theorem pow_map_of_sign (hσ : ∀ x, f (σ₁.sign x) = σ₂.sign (f x)) (q : Parity) (x : M₁) :
    f (σ₁.pow q x) = σ₂.pow q (f x) := by
  cases q
  · rfl
  · exact hσ x

/-- **Maps of tensor products of modules.** Let `f` intertwine the modes of `S₁` and `S₂` through `φ` and the sign
operators, and let `g` intertwine the modes of `T₁` and `T₂` through `ψ`. Then `f ⊗ g` intertwines the modes of the
tensor products through `φ ⊗ ψ`. -/
theorem map_tensor_act (hf : ∀ (n : ℤ) a x, f (S₁.act n a x) = S₂.act n (φ a) (f x))
    (hσ : ∀ x, f (σ₁.sign x) = σ₂.sign (f x)) (hg : ∀ (n : ℤ) b y, g (T₁.act n b y) = T₂.act n (ψ b) (g y))
    (n : ℤ) (u : V₁ ⊗[K] W₁) (z : M₁ ⊗[K] N₁) :
    TensorProduct.map f g ((VertexSuperModule.tensor σ₁ T₁).act n u z) =
      (VertexSuperModule.tensor σ₂ T₂).act n (superTensorHom φ ψ u) (TensorProduct.map f g z) := by
  -- it suffices to check the vectors `a ⊗ 1` and `1 ⊗ b`
  refine map_act_of_inl_inr (T' := (VertexSuperModule.tensor σ₂ T₂).comap (superTensorHom φ ψ))
    (θ := TensorProduct.map f g) (fun a n z => ?_) (fun q b hb n z => ?_) u n z
  · induction z using TensorProduct.inductionOn with
    | tmul x y =>
      rw [VertexSuperModule.tensor_act_inl, TensorProduct.map_tmul, TensorProduct.map_tmul,
        VertexSuperModule.comap_act, superTensorHom_tmul, VertexAlgHom.map_vac, VertexSuperModule.tensor_act_inl, hf]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  · have hb' : proj (𝕜 := K) q (ψ b) = ψ b := by rw [← ψ.map_proj, hb]
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      rw [VertexSuperModule.tensor_act_inr σ₁ T₁ n hb, TensorProduct.map_tmul, TensorProduct.map_tmul,
        VertexSuperModule.comap_act, superTensorHom_tmul, VertexAlgHom.map_vac,
        VertexSuperModule.tensor_act_inr σ₂ T₂ n hb', hg, pow_map_of_sign σ₁ σ₂ hσ]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

end TensorMap

/-! ### Homomorphisms to a tensor product with a factor without currents -/

section Families

variable {I J V W M N : Type*} [DecidableEq I] {p : I → Parity} {σ : GlRep K p J} [AddCommGroup V] [Module K V]
  [VertexSuperAlgebra K V] [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] {S : VertexSuperModule K V M} (τ : ModuleSign S) (S' : VertexSuperModule K W N)
  {X : I × I → W}

omit [Algebra ℚ K] in
/-- A partial evaluation in the first factor commutes with the operators of the second factor. -/
theorem evalFst_lTensor (ξ : M →ₗ[K] K) (A : Module.End K N) (t : M ⊗[K] N) :
    evalFst ξ (A.lTensor M t) = A (evalFst ξ t) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul v w => rw [LinearMap.lTensor_tmul, evalFst_tmul, evalFst_tmul, map_smul]

omit [Algebra ℚ K] in
/-- A partial evaluation in the first factor after an operator of the first factor. -/
theorem evalFst_rTensor (ξ : M →ₗ[K] K) {M' : Type*} [AddCommGroup M'] [Module K M'] (A : M' →ₗ[K] M)
    (t : M' ⊗[K] N) : evalFst ξ (A.rTensor N t) = evalFst (ξ ∘ₗ A) t := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | tmul v w => rfl

omit [Algebra ℚ K] in
/-- A partial evaluation in the second factor after an operator of the first factor. -/
theorem evalSnd_rTensor (η : N →ₗ[K] K) {M' : Type*} [AddCommGroup M'] [Module K M'] (A : M' →ₗ[K] M)
    (t : M' ⊗[K] N) : evalSnd η (A.rTensor N t) = A (evalSnd η t) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul v w => rw [LinearMap.rTensor_tmul, evalSnd_tmul, evalSnd_tmul, map_smul]

omit [Algebra ℚ K] in
/-- The operators `1 ⊗ A` and `B ⊗ 1` commute. -/
theorem lTensor_rTensor_comm (A : Module.End K N) (B : Module.End K M) (z : M ⊗[K] N) :
    A.lTensor M (B.rTensor N z) = B.rTensor N (A.lTensor M z) := by
  rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply]

/-- The operators `τ^q ⊗ 1` multiply like the operators `τ^q`. -/
theorem rTensor_pow_pow (q r : Parity) (t : M ⊗[K] N) :
    (τ.pow q).rTensor N ((τ.pow r).rTensor N t) = (τ.pow (q + r)).rTensor N t := by
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
  exact congrArg (fun A => LinearMap.rTensor N A t) (LinearMap.ext fun x => τ.pow_pow q r x)

/-- **Homomorphisms to a tensor product with a factor without currents.** Let `t` be a family of tensors that is a
homomorphism from `σ` for the currents `1 ⊗ X`, and let `τ` be the sign operator of the first factor. Then for every
linear form `ξ` on this factor the partial evaluations of `(τ^{|j|} ⊗ 1) t_j` are a homomorphism from `σ` for `X`. -/
theorem evalFst_pow_mem_moduleHoms (hX : ∀ x : I × I, proj (𝕜 := K) (p x.1 + p x.2) (X x) = X x)
    {t : J → M ⊗[K] N}
    (ht : t ∈ moduleHoms (VertexSuperModule.tensor τ S') (fun x => vac (𝕜 := K) ⊗ₜ[K] X x) σ) (ξ : M →ₗ[K] K) :
    (fun j => evalFst ξ ((τ.pow (σ.par j)).rTensor N (t j))) ∈ moduleHoms S' X σ := by
  intro x n j
  set q := p x.1 + p x.2
  -- the modes of `X x` on the second factor are those of `1 ⊗ X x` after the sign `τ^{|x|}`
  have h1 : (S'.act (n : ℤ) (X x)).lTensor M (t j) =
      (τ.pow q).rTensor N ((VertexSuperModule.tensor τ S').act n (vac (𝕜 := K) ⊗ₜ X x) (t j)) := by
    have e : (S'.act (n : ℤ) (X x)).lTensor M = (τ.pow q).rTensor N ∘ₗ
        (VertexSuperModule.tensor τ S').act n (vac (𝕜 := K) ⊗ₜ X x) := TensorProduct.ext' fun a b => by
      rw [LinearMap.comp_apply, VertexSuperModule.tensor_act_inr τ S' n (hX x), LinearMap.rTensor_tmul,
        LinearMap.lTensor_tmul, τ.pow_pow, Parity.add_self]
      rfl
    exact LinearMap.congr_fun e (t j)
  rw [← evalFst_lTensor, lTensor_rTensor_comm, h1, ht x n j]
  change (evalFst ξ) ((τ.pow (σ.par j)).rTensor N ((τ.pow q).rTensor N _)) = _
  rw [rTensor_pow_pow]
  split_ifs
  · rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, map_finsuppSum, map_finsuppSum]
    -- the vectors `t_i` in the image have the parity `|i| = |x| + |j|`
    refine Finsupp.sum_congr fun i hi => ?_
    rw [map_smul, map_smul, σ.act_par x j i hi, Parity.add_comm (σ.par j)]
  · rw [map_zero, map_zero]

end Families

end W1Infinity.BRST.Twisting

/-! ### The even part of a tensor product of modules -/

namespace W1Infinity.BRST.Twisting

open W1Infinity.VOA VertexSuperAlgebra
open W1Infinity.BRST.Cohomology (VertexSuperModule ModuleSign)
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K] {V W M N C₁ C₂ : Type*} [AddCommGroup V] [Module K V]
  [VertexSuperAlgebra K V] [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [AddCommGroup C₁] [Module K C₁] [VertexAlgebra K C₁] [AddCommGroup C₂] [Module K C₂]
  [VertexAlgebra K C₂] {S : VertexSuperModule K V M} (σ : ModuleSign S) (S' : VertexSuperModule K W N)

/-- **Even vertex algebras on a tensor product of modules.** Let `f₁ : C₁ → V` and `f₂ : C₂ → W` be homomorphisms from
even vertex algebras. Then `C₁ ⊗ C₂` acts on `M ⊗ N` through `f₁ ⊗ f₂` as on the tensor product of the module `M` over
`C₁` and the module `N` over `C₂`; the sign operator does not enter. -/
theorem tensor_act_superTensorHom (f₁ : VertexAlgHom K C₁ V) (f₂ : VertexAlgHom K C₂ W) (n : ℤ) (x : C₁ ⊗[K] C₂)
    (t : M ⊗[K] N) :
    letI := (S.comap f₁).toVertexModule
    letI := (S'.comap f₂).toVertexModule
    (VertexSuperModule.tensor σ S').act n (superTensorHom f₁ f₂ x) t =
      (VertexModule.tensor : VertexModule K (C₁ ⊗[K] C₂) (M ⊗[K] N)).act n x t := by
  let := (S.comap f₁).toVertexModule
  let := (S'.comap f₂).toVertexModule
  -- the identity is a homomorphism between two structures of a module over `C₁ ⊗ C₂`
  refine @VertexModule.isHom_of_tmul_vac K C₁ C₂ _ _ _ _ _ _ _ _ (M ⊗[K] N) (M ⊗[K] N) _ _
    ((VertexSuperModule.tensor σ S').comap (superTensorHom f₁ f₂)).toVertexModule _ _ VertexModule.tensor
    LinearMap.id (fun n a u => ?_) (fun n b u => ?_) n x t
  · induction u using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul v w =>
      refine Eq.trans ?_ (VertexModule.tensor_act_left n a v w).symm
      change (VertexSuperModule.tensor σ S').act n (f₁ a ⊗ₜ[K] f₂ (vac (𝕜 := K))) (v ⊗ₜ[K] w) = _
      rw [f₂.map_vac]
      exact VertexSuperModule.tensor_act_inl σ S' n (f₁ a) v w
  · induction u using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul v w =>
      refine Eq.trans ?_ (VertexModule.tensor_act_right n b v w).symm
      change (VertexSuperModule.tensor σ S').act n (f₁ (vac (𝕜 := K)) ⊗ₜ[K] f₂ b) (v ⊗ₜ[K] w) = _
      rw [f₁.map_vac]
      exact VertexSuperModule.tensor_act_inr σ S' n (q := Parity.even)
        (by rw [← VertexAlgHom.map_proj, VertexAlgebra.proj_even_eq]) v w

end W1Infinity.BRST.Twisting
