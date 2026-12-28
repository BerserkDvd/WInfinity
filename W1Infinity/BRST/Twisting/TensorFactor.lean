module

public import W1Infinity.BRST.Twisting.Towers
public import W1Infinity.BRST.Cohomology.ModuleTensor

/-!
# Twists of tensor products at an operator of one factor

Let `X` be a module over a vertex superalgebra `V` with a sign operator, `Y` a module over `W`, and `D` a twist datum of
`W`. On `X ⊗ Y` the mode `(1 ⊗ u)₍P₎` acts as `1 ⊗ u₍P₎`, so the twist of `X ⊗ Y` at this mode is `X ⊗ T(Y)`, also as a
module over `V ⊗ W`: the modes `(a ⊗ b)₍ₙ₎ = ∑_i ± a₍ᵢ₎ ⊗ b₍ₙ₋ᵢ₋₁₎` are finite on every vector, and
`ad_{1⊗e}(a₍ᵢ₎ ⊗ b₍ⱼ₎) = a₍ᵢ₎ ⊗ ad_e(b₍ⱼ₎)`.

* `ModuleSign.tensor`, `BundledSignedModule.tensor`: the tensor product of two modules with sign operators, with the
  sign operator `σ ⊗ σ'`.
* `proj_vac_tmul`, `isAdNilpotent_vac_tmul`, `TwistDatum.inr`: the twist datum `1 ⊗ D` of `V ⊗ W`.
* `tensorTwEquiv`: **the twist of `A ⊗ B` at `1 ⊗ e` is `A ⊗ T_e(B)`**, for vector spaces `A`, `B` and an operator `e`
  on `B`; the vector `a ⊗ [b/e^k]` goes to `[(a ⊗ b)/(1 ⊗ e)^k]`.
* `exists_twistTower_equiv`: isomorphic modules have isomorphic towers of twists.
* `map_act_of_inl_inr`: a linear map between two modules over `V ⊗ W` that intertwines the modes of the vectors `a ⊗ 1`
  and `1 ⊗ b` intertwines all modes.
* `exists_twistTensorEquiv`, `twistTensorEquiv`: **the twist of `X ⊗ Y` along the data `1 ⊗ D` is isomorphic to
  `X ⊗ T(Y)`**, as a module over `V ⊗ W`, for every list of data.

*Proof.* The sign operator: `σ ⊗ σ'` maps the modes of `u ∈ V ⊗ W` to the modes of the parity twist of `u`
(`tensor_act_map`), and on `V ⊗ W` the tensor product of the parity twists is the parity twist
(`superTensorHom_signTwist`). The datum: `(1 ⊗ u)₍ⱼ₎(v ⊗ w) = v ⊗ (σ^p u)₍ⱼ₎ w` for `v` of the parity `p`, and the
parity twist `σ^p u` of an ad-nilpotent vector is ad-nilpotent, since the parity twist is an automorphism.

One step of the twist. The map `A ⊗ T_e(B) → T_E(A ⊗ B)`, `E = 1 ⊗ e`, sends `a ⊗ w` to the image of `w` under the map
of twisted spaces induced by `b ↦ a ⊗ b` (`twMap`). Its inverse sends a fraction `[z/E^k]` to `(1 ⊗ [·/e^k]) z`; this
does not depend on the fraction, since `(1 ⊗ [·/e^{j+k}]) (E^j z) = (1 ⊗ [·/e^k]) z`. For the modules: the operators
`a₍ₙ₎ ⊗ 1` commute with `E` and act on the numerators; the operators `1 ⊗ b₍ₙ₎` are intertwined by the maps
`b ↦ a ⊗ b`, so their extensions correspond (`twMap_twAct`); the modes of `1 ⊗ b` are `(σ^{|b|} ⊗ 1)(1 ⊗ b₍ₙ₎)`. Since
`a ⊗ b = (a ⊗ 1)₍₋₁₎(1 ⊗ b)`, the iterate formula on both sides gives all modes (`map_act_of_inl_inr`).

The tower. By induction on the list: the tower of `1 ⊗ D :: Ds` over `X ⊗ Y` is the tower of `Ds` over the first step,
which is isomorphic to `X ⊗ T_e(Y)`; isomorphic modules have isomorphic towers (`twMap` along the isomorphism and its
inverse), and the induction hypothesis for `T_e(Y)` gives `X ⊗ T(Y)`.
-/

@[expose] public section

noncomputable section

universe w

namespace W1Infinity.BRST.Twisting

open W1Infinity.VOA VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact
open W1Infinity.BRST.Cohomology (VertexSuperModule ModuleSign signTwist signTwist_of_homog signTwistHom
  signTwistHom_apply)
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K] {V W : Type*} [AddCommGroup V] [Module K V] [VertexSuperAlgebra K V]
  [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W]

/-! ### Sign operators -/

/-- **A sign operator intertwines the modes with the modes of the parity twist**: `σ(a₍ₙ₎x) = (σa)₍ₙ₎σ(x)`, where
`σa = (-1)^{|a|} a`. -/
theorem _root_.W1Infinity.BRST.Cohomology.ModuleSign.sign_act_signTwist {M : Type*} [AddCommGroup M] [Module K M]
    {S : VertexSuperModule K V M} (σ : ModuleSign S) (n : ℤ) (a : V) (x : M) :
    σ.sign (S.act n a x) = S.act n (signTwist (𝕜 := K) Parity.odd a) (σ.sign x) := by
  have h := fun q => σ.sign_act n (proj_self (𝕜 := K) q a) x
  conv_lhs => rw [← proj_add (𝕜 := K) a]
  rw [map_add, LinearMap.add_apply, map_add, h, h, signTwist, LinearMap.add_apply, LinearMap.smul_apply, map_add,
    map_smul, LinearMap.add_apply, LinearMap.smul_apply, Parity.koszulSign_even_left, one_smul,
    Parity.koszulSign_comm]

/-- The tensor product of the parity twists of `V` and `W` is the parity twist of `V ⊗ W`. -/
theorem superTensorHom_signTwist (u : V ⊗[K] W) :
    superTensorHom (signTwistHom K V Parity.odd) (signTwistHom K W Parity.odd) u =
      signTwist (𝕜 := K) Parity.odd u := by
  induction u using TensorProduct.inductionOn with
  | tmul a b =>
    -- on homogeneous pure tensors both sides are `(-1)^{|a| + |b|} a ⊗ b`
    have key : ∀ q r, superTensorHom (signTwistHom K V Parity.odd) (signTwistHom K W Parity.odd)
        (proj (𝕜 := K) q a ⊗ₜ proj (𝕜 := K) r b) =
          signTwist (𝕜 := K) Parity.odd (proj (𝕜 := K) q a ⊗ₜ[K] proj (𝕜 := K) r b) := fun q r => by
      rw [superTensorHom_tmul, signTwistHom_apply, signTwistHom_apply, signTwist_of_homog _ (proj_self q a),
        signTwist_of_homog _ (proj_self r b),
        signTwist_of_homog (p := q + r) _ (tensorProj_tmul_homog (proj_self q a) (proj_self r b)),
        TensorProduct.smul_tmul_smul, Parity.koszulSign_add_right]
    rw [← proj_add (𝕜 := K) a, ← proj_add (𝕜 := K) b]
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, key]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- **The sign operator of a tensor product of modules**: `σ ⊗ σ'`. -/
def _root_.W1Infinity.BRST.Cohomology.ModuleSign.tensor {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N]
    [Module K N] {S : VertexSuperModule K V M} {S' : VertexSuperModule K W N} (σ : ModuleSign S)
    (σ' : ModuleSign S') : ModuleSign (VertexSuperModule.tensor σ S') where
  sign := TensorProduct.map σ.sign σ'.sign
  sign_sign x := by
    induction x using TensorProduct.inductionOn with
    | tmul a b => rw [TensorProduct.map_tmul, TensorProduct.map_tmul, σ.sign_sign, σ'.sign_sign]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  sign_act n p a ha x := by
    -- `σ ⊗ σ'` intertwines the modes of `a` with those of the parity twist of `a`
    have h := VertexSuperModule.tensor_act_map (σ₁ := σ) (S₁' := S') (f := signTwistHom K V Parity.odd)
      (h := signTwistHom K W Parity.odd) (θ := σ.sign) (κ := σ'.sign) (fun n a x => σ.sign_act_signTwist n a x)
      (fun _ => rfl) (fun n b y => σ'.sign_act_signTwist n b y) n a x
    rw [superTensorHom_signTwist, signTwist_of_homog _ ha, map_smul, LinearMap.smul_apply,
      Parity.koszulSign_comm] at h
    exact h

/-! ### The data `1 ⊗ D` -/

/-- The vector `1 ⊗ u` is even if `u` is even. -/
theorem proj_vac_tmul {u : W} (hu : proj (𝕜 := K) Parity.even u = u) :
    proj (𝕜 := K) Parity.even (vac (𝕜 := K) ⊗ₜ[K] u : V ⊗[K] W) = vac (𝕜 := K) ⊗ₜ[K] u :=
  ((CosetInvariants.tensorInrHom (𝕜 := K) (V := V)).map_proj Parity.even u).symm.trans (congrArg _ hu)

/-- The iterated products of a list with a first element. -/
private theorem iterProd_cons' (u : V) (j : ℕ) (l : List ℕ) (a : V) :
    iterProd K u (j :: l) a = prod (𝕜 := K) (j : ℤ) u (iterProd K u l a) := rfl

/-- The iterated products are additive in the last vector. -/
private theorem iterProd_add' (u : V) (l : List ℕ) (a b : V) :
    iterProd K u l (a + b) = iterProd K u l a + iterProd K u l b := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [iterProd_cons', iterProd_cons', iterProd_cons', ih, map_add]

/-- The iterated products of the zero vector vanish. -/
private theorem iterProd_zero' (u : V) (l : List ℕ) : iterProd K u l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [iterProd_cons', ih, map_zero]

/-- The iterated products of a concatenated list. -/
private theorem iterProd_append' (u : V) (l₁ l₂ : List ℕ) (a : V) :
    iterProd K u (l₁ ++ l₂) a = iterProd K u l₁ (iterProd K u l₂ a) :=
  List.foldr_append

/-- If all products of `N` nonnegative modes of `u` annihilate `a`, then so do all products of more modes. -/
private theorem iterProd_eq_zero_of_le {u a : V} {N : ℕ} (h : ∀ l : List ℕ, l.length = N → iterProd K u l a = 0)
    {l : List ℕ} (hl : N ≤ l.length) : iterProd K u l a = 0 := by
  rw [← List.take_append_drop (l.length - N) l, iterProd_append', h _ (by rw [List.length_drop]; omega),
    iterProd_zero']

/-- The vectors that are annihilated by all products of `N` nonnegative modes of `u`, for some `N`, are closed under
addition. -/
private theorem exists_iterProd_add {u a b : V} (ha : ∃ N : ℕ, ∀ l : List ℕ, l.length = N → iterProd K u l a = 0)
    (hb : ∃ N : ℕ, ∀ l : List ℕ, l.length = N → iterProd K u l b = 0) :
    ∃ N : ℕ, ∀ l : List ℕ, l.length = N → iterProd K u l (a + b) = 0 := by
  obtain ⟨N₁, h₁⟩ := ha
  obtain ⟨N₂, h₂⟩ := hb
  exact ⟨N₁ + N₂, fun l hl => by
    rw [iterProd_add', iterProd_eq_zero_of_le h₁ (by omega), iterProd_eq_zero_of_le h₂ (by omega), add_zero]⟩

/-- **The parity twist of an ad-nilpotent vector is ad-nilpotent**, since the parity twist is an automorphism. -/
theorem isAdNilpotent_signTwist {u : W} (hu : IsAdNilpotent K u) (q : Parity) :
    IsAdNilpotent K (signTwist (𝕜 := K) q u) := by
  intro b
  obtain ⟨N, hN⟩ := hu (signTwist (𝕜 := K) q b)
  refine ⟨N, fun l hl => ?_⟩
  -- `σ` maps the iterated products of `u` to those of `σ u`
  have h : ∀ (l : List ℕ) (a : W), iterProd K (signTwist (𝕜 := K) q u) l (signTwist (𝕜 := K) q a) =
      signTwist (𝕜 := K) q (iterProd K u l a) := fun l a => by
    induction l with
    | nil => rfl
    | cons j l ih =>
      rw [iterProd_cons', iterProd_cons', ih, ← signTwistHom_apply, ← signTwistHom_apply, ← signTwistHom_apply,
        (signTwistHom K W q).map_prod]
  rw [← signTwist_self (K := K) q b, h, hN l hl, map_zero]

/-- The products of `1 ⊗ u` with a pure tensor whose first factor has the parity `p`:
`(1 ⊗ u)₍ⱼ₎(v ⊗ w) = v ⊗ (σ^p u)₍ⱼ₎ w`. -/
theorem prod_vac_tmul_homog {p : Parity} {v : V} (hv : proj (𝕜 := K) p v = v) (j : ℤ) (u w : W) :
    prod (𝕜 := K) j (vac (𝕜 := K) ⊗ₜ[K] u : V ⊗[K] W) (v ⊗ₜ w) = v ⊗ₜ prod (𝕜 := K) j (signTwist (𝕜 := K) p u) w := by
  conv_lhs => rw [← proj_add (𝕜 := K) u]
  rw [TensorProduct.tmul_add, map_add, LinearMap.add_apply,
    CosetInvariants.tensor_prod_vac_left_homog_tmul j (proj_self (𝕜 := K) _ u) hv,
    CosetInvariants.tensor_prod_vac_left_homog_tmul j (proj_self (𝕜 := K) _ u) hv, signTwist, LinearMap.add_apply,
    LinearMap.smul_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, TensorProduct.tmul_add,
    TensorProduct.tmul_smul, Parity.koszulSign_even_left, one_smul, Parity.koszulSign_comm]

/-- The iterated products of `1 ⊗ u` with a pure tensor whose first factor has the parity `p`. -/
theorem iterProd_vac_tmul_homog {p : Parity} {v : V} (hv : proj (𝕜 := K) p v = v) (u : W) (l : List ℕ) (w : W) :
    iterProd K (vac (𝕜 := K) ⊗ₜ[K] u : V ⊗[K] W) l (v ⊗ₜ w) = v ⊗ₜ iterProd K (signTwist (𝕜 := K) p u) l w := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [iterProd_cons', iterProd_cons', ih, prod_vac_tmul_homog hv]

/-- The vector `1 ⊗ u` is ad-nilpotent if `u` is ad-nilpotent. -/
theorem isAdNilpotent_vac_tmul {u : W} (hu : IsAdNilpotent K u) :
    IsAdNilpotent K (vac (𝕜 := K) ⊗ₜ[K] u : V ⊗[K] W) := by
  intro a
  induction a using TensorProduct.inductionOn with
  | tmul v w =>
    -- split the first factor into its homogeneous parts
    have h : ∀ q, ∃ N : ℕ, ∀ l : List ℕ, l.length = N →
        iterProd K (vac (𝕜 := K) ⊗ₜ[K] u : V ⊗[K] W) l (proj (𝕜 := K) q v ⊗ₜ w) = 0 := fun q => by
      obtain ⟨N, hN⟩ := isAdNilpotent_signTwist hu q w
      exact ⟨N, fun l hl => by rw [iterProd_vac_tmul_homog (proj_self q v), hN l hl, TensorProduct.tmul_zero]⟩
    rw [← proj_add (𝕜 := K) v, TensorProduct.add_tmul]
    exact exists_iterProd_add (h _) (h _)
  | add x y hx hy => exact exists_iterProd_add hx hy

/-! ### Maps of twisted spaces -/

section Transport

variable {R M M' : Type*} [Field R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  {e : Module.End R M} {e' : Module.End R M'}

/-- **The map of the twisted spaces intertwines the extended operators** of `x ∈ adNil e` and `x' ∈ adNil e'`, if
`f` intertwines `x` and `x'`. -/
theorem twMap_twAct (f : M →ₗ[R] M') (hf : f ∘ₗ e = e' ∘ₗ f) (x : adNil e) (x' : adNil e')
    (hx : f ∘ₗ (x : Module.End R M) = (x' : Module.End R M') ∘ₗ f) (w : Tw e) :
    twMap f hf (twAct e x w) = twAct e' x' (twMap f hf w) := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  rw [twAct_mk, twMap, Submodule.mapQ_apply, Submodule.mapQ_apply, twAct_mk, locMap_locAct f hf x x' hx]

end Transport

/-! ### The twist of a tensor product at an operator of the second factor -/

section TensorTwist

variable {R A B : Type*} [Field R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  {e : Module.End R B} {E : Module.End R (A ⊗[R] B)} (hE : ∀ a b, E (a ⊗ₜ b) = a ⊗ₜ e b)

include hE in
/-- The operator `E = 1 ⊗ e`. -/
theorem eq_lTensor_of_tmul : E = LinearMap.lTensor A e :=
  TensorProduct.ext' fun a b => (hE a b).trans (LinearMap.lTensor_tmul A e a b).symm

include hE in
/-- The map `b ↦ a ⊗ b` intertwines `e` and `E = 1 ⊗ e`. -/
theorem mk_comp_eq_of_tmul (a : A) : TensorProduct.mk R A B a ∘ₗ e = E ∘ₗ TensorProduct.mk R A B a :=
  LinearMap.ext fun b => (hE a b).symm

/-- The map `a ⊗ [b/e^k] ↦ [(a ⊗ b)/E^k]` as a bilinear map. -/
def twTensorBil : A →ₗ[R] Tw e →ₗ[R] Tw E where
  toFun a := twMap (TensorProduct.mk R A B a) (mk_comp_eq_of_tmul hE a)
  map_add' a a' := LinearMap.ext fun w => by
    obtain ⟨b, k, rfl⟩ := exists_twDiv w
    rw [LinearMap.add_apply, twMap_twDiv, twMap_twDiv, twMap_twDiv, TensorProduct.mk_apply, TensorProduct.mk_apply,
      TensorProduct.mk_apply, TensorProduct.add_tmul, twDiv_add]
  map_smul' c a := LinearMap.ext fun w => by
    obtain ⟨b, k, rfl⟩ := exists_twDiv w
    rw [LinearMap.smul_apply, twMap_twDiv, twMap_twDiv, TensorProduct.mk_apply, TensorProduct.mk_apply,
      ← TensorProduct.smul_tmul', twDiv_smul, RingHom.id_apply]

/-- **The map `A ⊗ T_e(B) → T_E(A ⊗ B)`**, `a ⊗ [b/e^k] ↦ [(a ⊗ b)/E^k]`. -/
def twTensorMap : A ⊗[R] Tw e →ₗ[R] Tw E := TensorProduct.lift (twTensorBil hE)

/-- The map `A ⊗ T_e(B) → T_E(A ⊗ B)` on pure tensors. -/
theorem twTensorMap_tmul (a : A) (w : Tw e) :
    twTensorMap hE (a ⊗ₜ w) = twMap (TensorProduct.mk R A B a) (mk_comp_eq_of_tmul hE a) w :=
  TensorProduct.lift.tmul _ _

/-- The map `A ⊗ T_e(B) → T_E(A ⊗ B)` on the classes of fractions. -/
theorem twTensorMap_tmul_twDiv (a : A) (b : B) (k : ℕ) : twTensorMap hE (a ⊗ₜ twDiv e b k) = twDiv E (a ⊗ₜ b) k := by
  rw [twTensorMap_tmul, twMap_twDiv, TensorProduct.mk_apply]

include hE in
/-- The numerators `E^j z` with the denominators `E^{j+k}` give the same classes in `A ⊗ T_e(B)` as `z` with `E^k`. -/
theorem lTensor_twDivLin_pow (j k : ℕ) (z : A ⊗[R] B) :
    LinearMap.lTensor A (twDivLin e (j + k)) ((E ^ j) z) = LinearMap.lTensor A (twDivLin e k) z := by
  rw [eq_lTensor_of_tmul hE, LinearMap.lTensor_pow, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
  congr 2
  exact LinearMap.ext fun b => congrArg Submodule.Quotient.mk (locDiv_pow b j k)

/-- The function `[z/E^k] ↦ (1 ⊗ [·/e^k]) z`, on a chosen fraction. -/
def twTensorInvFun (w : Loc E) : A ⊗[R] Tw e :=
  LinearMap.lTensor A (twDivLin e (exists_locDiv w).choose_spec.choose) (exists_locDiv w).choose

include hE in
/-- The function `[z/E^k] ↦ (1 ⊗ [·/e^k]) z` does not depend on the chosen fraction. -/
theorem twTensorInvFun_locDiv (z : A ⊗[R] B) (k : ℕ) :
    twTensorInvFun (e := e) (locDiv E z k) = LinearMap.lTensor A (twDivLin e k) z := by
  obtain ⟨l, hl⟩ := locDiv_eq_locDiv_iff.mp (exists_locDiv (locDiv E z k)).choose_spec.choose_spec
  change LinearMap.lTensor A (twDivLin e (exists_locDiv (locDiv E z k)).choose_spec.choose)
    (exists_locDiv (locDiv E z k)).choose = _
  rw [← lTensor_twDivLin_pow hE (l + k), ← hl, show l + k + (exists_locDiv (locDiv E z k)).choose_spec.choose =
    l + (exists_locDiv (locDiv E z k)).choose_spec.choose + k by omega, lTensor_twDivLin_pow hE]

/-- The map `[z/E^k] ↦ (1 ⊗ [·/e^k]) z` from `(A ⊗ B)[E⁻¹]`. -/
def twTensorInvLoc : Loc E →ₗ[R] A ⊗[R] Tw e where
  toFun := twTensorInvFun
  map_add' w₁ w₂ := by
    obtain ⟨z₁, k₁, rfl⟩ := exists_locDiv w₁
    obtain ⟨z₂, k₂, rfl⟩ := exists_locDiv w₂
    -- the common denominator `E^{k₁ + k₂}`
    rw [← locDiv_pow z₁ k₂ k₁, ← locDiv_pow z₂ k₁ k₂, add_comm k₁ k₂, ← locDiv_add, twTensorInvFun_locDiv hE,
      twTensorInvFun_locDiv hE, twTensorInvFun_locDiv hE, map_add]
  map_smul' c w := by
    obtain ⟨z, k, rfl⟩ := exists_locDiv w
    rw [← locDiv_smul, twTensorInvFun_locDiv hE, twTensorInvFun_locDiv hE, map_smul, RingHom.id_apply]

/-- **The map `T_E(A ⊗ B) → A ⊗ T_e(B)`**, `[z/E^k] ↦ (1 ⊗ [·/e^k]) z`. -/
def twTensorInv : Tw E →ₗ[R] A ⊗[R] Tw e :=
  (LinearMap.range (locOf E)).liftQ (twTensorInvLoc hE) (by
    rintro _ ⟨z, rfl⟩
    rw [LinearMap.mem_ker, ← locDiv_zero]
    change twTensorInvFun (locDiv E z 0) = 0
    rw [twTensorInvFun_locDiv hE, show twDivLin e 0 = 0 from LinearMap.ext fun b => twDiv_zero b,
      LinearMap.lTensor_zero, LinearMap.zero_apply])

/-- The map `T_E(A ⊗ B) → A ⊗ T_e(B)` on the classes of fractions. -/
theorem twTensorInv_twDiv (z : A ⊗[R] B) (k : ℕ) :
    twTensorInv hE (twDiv E z k) = LinearMap.lTensor A (twDivLin e k) z :=
  twTensorInvFun_locDiv hE z k

/-- **The twist of `A ⊗ B` at `E = 1 ⊗ e` is `A ⊗ T_e(B)`.** -/
def tensorTwEquiv : A ⊗[R] Tw e ≃ₗ[R] Tw E :=
  LinearEquiv.ofLinearMap (twTensorMap hE) (twTensorInv hE)
    (LinearMap.ext fun w => by
      obtain ⟨z, k, rfl⟩ := exists_twDiv w
      rw [LinearMap.comp_apply, twTensorInv_twDiv, LinearMap.id_apply]
      induction z using TensorProduct.inductionOn with
      | tmul a b => rw [LinearMap.lTensor_tmul, twDivLin_apply, twTensorMap_tmul_twDiv]
      | add x y hx hy => rw [map_add, map_add, hx, hy, twDiv_add])
    (TensorProduct.ext' fun a w => by
      obtain ⟨b, k, rfl⟩ := exists_twDiv w
      rw [LinearMap.comp_apply, twTensorMap_tmul_twDiv, twTensorInv_twDiv, LinearMap.lTensor_tmul, twDivLin_apply,
        LinearMap.id_apply])

/-- The isomorphism `A ⊗ T_e(B) ≅ T_E(A ⊗ B)` on pure tensors. -/
theorem tensorTwEquiv_tmul (a : A) (w : Tw e) :
    tensorTwEquiv hE (a ⊗ₜ w) = twMap (TensorProduct.mk R A B a) (mk_comp_eq_of_tmul hE a) w :=
  twTensorMap_tmul hE a w

/-- **Operators `c ⊗ 1` on the twist of `A ⊗ B`**: if `c ⊗ 1` commutes with `E`, its extension acts on the first
factor of `A ⊗ T_e(B)`. -/
theorem twAct_tensorTwEquiv_rTensor {c : Module.End R A} (hc : Commute E (LinearMap.rTensor B c)) (a : A)
    (w : Tw e) : twAct E ⟨_, mem_adNil_of_commute hc⟩ (tensorTwEquiv hE (a ⊗ₜ w)) = tensorTwEquiv hE (c a ⊗ₜ w) := by
  obtain ⟨b, k, rfl⟩ := exists_twDiv w
  change twAct E _ (twTensorMap hE _) = twTensorMap hE _
  rw [twTensorMap_tmul_twDiv, twTensorMap_tmul_twDiv, twAct_twDiv_of_commute hc, LinearMap.rTensor_tmul]

/-- **Operators `1 ⊗ y` on the twist of `A ⊗ B`**: the extension of `1 ⊗ y` acts on `A ⊗ T_e(B)` as `1 ⊗ T(y)`. -/
theorem twAct_tensorTwEquiv_lTensor {y : adNil e} (hy : LinearMap.lTensor A (y : Module.End R B) ∈ adNil E) (a : A)
    (w : Tw e) : twAct E ⟨_, hy⟩ (tensorTwEquiv hE (a ⊗ₜ w)) = tensorTwEquiv hE (a ⊗ₜ twAct e y w) := by
  rw [tensorTwEquiv_tmul, tensorTwEquiv_tmul]
  exact (twMap_twAct (TensorProduct.mk R A B a) (mk_comp_eq_of_tmul hE a) y ⟨_, hy⟩
    (LinearMap.ext fun m => (LinearMap.lTensor_tmul A (y : Module.End R B) a m).symm) w).symm

omit hE in
/-- `1 ⊗ y` lies in `adNil (1 ⊗ e)` if `y ∈ adNil e`: `(ad (1 ⊗ e))^N (1 ⊗ y) = 1 ⊗ (ad e)^N y`. -/
theorem lTensor_mem_adNil {y : Module.End R B} (hy : y ∈ adNil e) :
    LinearMap.lTensor A y ∈ adNil (LinearMap.lTensor A e) := by
  obtain ⟨N, hN⟩ := hy
  refine ⟨N, ?_⟩
  have h : ∀ n, (adOp (LinearMap.lTensor A e) ^ n) (LinearMap.lTensor A y) =
      LinearMap.lTensor A ((adOp e ^ n) y) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, pow_succ' (adOp e), mul_apply_eq_comp, adOp_apply, adOp_apply,
        LinearMap.lTensor_sub, LinearMap.lTensor_mul, LinearMap.lTensor_mul]
  rw [h, hN, LinearMap.lTensor_zero]

omit hE in
/-- The operators `c ⊗ 1` and `1 ⊗ e` commute. -/
theorem commute_lTensor_rTensor (c : Module.End R A) :
    Commute (LinearMap.lTensor A e) (LinearMap.rTensor B c) :=
  TensorProduct.ext' fun a b => by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
      LinearMap.rTensor_tmul]

end TensorTwist

/-! ### Towers of isomorphic modules -/

section Towers

variable {U : Type*} [AddCommGroup U] [Module K U] [VertexSuperAlgebra K U]

/-- **One step of the tower of isomorphic modules**: an isomorphism that intertwines the modes induces an isomorphism of
the twisted modules. -/
theorem exists_twistStep_equiv (d : TwistDatum K U) {Z₁ Z₂ : BundledSignedModule.{w} K U}
    (θ : Z₁.carrier ≃ₗ[K] Z₂.carrier)
    (hθ : ∀ (n : ℤ) (a : U) (z : Z₁.carrier), θ (Z₁.mod.act n a z) = Z₂.mod.act n a (θ z)) :
    ∃ θ' : (twistStep d Z₁).carrier ≃ₗ[K] (twistStep d Z₂).carrier,
      ∀ (n : ℤ) (a : U) (z : (twistStep d Z₁).carrier),
        θ' ((twistStep d Z₁).mod.act n a z) = (twistStep d Z₂).mod.act n a (θ' z) := by
  have hf : θ.toLinearMap ∘ₗ Z₁.mod.act d.P d.u = Z₂.mod.act d.P d.u ∘ₗ θ.toLinearMap :=
    LinearMap.ext fun z => hθ d.P d.u z
  have hf' : θ.symm.toLinearMap ∘ₗ Z₂.mod.act d.P d.u = Z₁.mod.act d.P d.u ∘ₗ θ.symm.toLinearMap :=
    LinearMap.ext fun z => by
      change θ.symm (Z₂.mod.act d.P d.u z) = Z₁.mod.act d.P d.u (θ.symm z)
      rw [← θ.apply_symm_apply z, ← hθ, θ.symm_apply_apply, θ.symm_apply_apply]
  -- the two maps of the twisted spaces are inverse to each other on the classes of fractions
  have h₁ : ∀ w, twMap θ.symm.toLinearMap hf' (twMap θ.toLinearMap hf w) = w := fun w => by
    obtain ⟨m, k, rfl⟩ := exists_twDiv w
    rw [twMap_twDiv, twMap_twDiv, LinearEquiv.coe_coe, LinearEquiv.coe_coe, θ.symm_apply_apply]
  have h₂ : ∀ w, twMap θ.toLinearMap hf (twMap θ.symm.toLinearMap hf' w) = w := fun w => by
    obtain ⟨m, k, rfl⟩ := exists_twDiv w
    rw [twMap_twDiv, twMap_twDiv, LinearEquiv.coe_coe, LinearEquiv.coe_coe, θ.apply_symm_apply]
  refine ⟨LinearEquiv.ofLinearMap (twMap θ.toLinearMap hf) (twMap θ.symm.toLinearMap hf') (LinearMap.ext h₂)
    (LinearMap.ext h₁), fun n a z => ?_⟩
  change twMap θ.toLinearMap hf (twAct _ (actAdNil Z₁.mod d.even d.P d.nil n a) z) =
    twAct _ (actAdNil Z₂.mod d.even d.P d.nil n a) (twMap θ.toLinearMap hf z)
  exact twMap_twAct _ hf _ _ (LinearMap.ext fun z => hθ n a z) z

/-- **Isomorphic modules have isomorphic towers**, by an isomorphism that intertwines the modes. -/
theorem exists_twistTower_equiv (Ds : List (TwistDatum K U)) {Z₁ Z₂ : BundledSignedModule.{w} K U}
    (θ : Z₁.carrier ≃ₗ[K] Z₂.carrier)
    (hθ : ∀ (n : ℤ) (a : U) (z : Z₁.carrier), θ (Z₁.mod.act n a z) = Z₂.mod.act n a (θ z)) :
    ∃ θ' : (twistTower Ds Z₁).carrier ≃ₗ[K] (twistTower Ds Z₂).carrier,
      ∀ (n : ℤ) (a : U) (z : (twistTower Ds Z₁).carrier),
        θ' ((twistTower Ds Z₁).mod.act n a z) = (twistTower Ds Z₂).mod.act n a (θ' z) := by
  induction Ds generalizing Z₁ Z₂ with
  | nil => exact ⟨θ, hθ⟩
  | cons d Ds ih =>
    obtain ⟨θ₁, hθ₁⟩ := exists_twistStep_equiv d θ hθ
    exact ih θ₁ hθ₁

end Towers

/-! ### Generators of the tensor product -/

section Generators

variable {U : Type*} [AddCommGroup U] [Module K U] [VertexSuperAlgebra K U]

/-- **A map that intertwines the modes of two homogeneous vectors intertwines the modes of their products.** -/
theorem map_act_prod_of_homog {M M' : Type*} [AddCommGroup M] [Module K M] [AddCommGroup M'] [Module K M']
    {S : VertexSuperModule K U M} {S' : VertexSuperModule K U M'} {θ : M →ₗ[K] M'} {p q : Parity} {a b : U}
    (ha : proj (𝕜 := K) p a = a) (hb : proj (𝕜 := K) q b = b) (hA : ∀ (n : ℤ) v, θ (S.act n a v) = S'.act n a (θ v))
    (hB : ∀ (n : ℤ) v, θ (S.act n b v) = S'.act n b (θ v)) (k n : ℤ) (v : M) :
    θ (S.act n (prod (𝕜 := K) k a b) v) = S'.act n (prod (𝕜 := K) k a b) (θ v) := by
  obtain ⟨N₁, h₁⟩ := S.truncation_nat b v n
  obtain ⟨N₂, h₂⟩ := S.truncation a v
  -- both sides by the iterate formula, with the same coefficients
  rw [S.iterate_formula ha hb, S'.iterate_formula ha hb, map_finiteSum θ ⟨N₁ + N₂, fun j hj => ?_⟩]
  · refine finiteSum_congr fun j => ?_
    rw [map_smul, map_sub, map_smul, hA, hB, hB, hA]
  · rw [h₁ j (by omega), h₂ j (by omega), map_zero, map_zero, smul_zero, sub_zero, smul_zero]

/-- **A map between two modules over `V ⊗ W` that intertwines the modes of the vectors `a ⊗ 1` and `1 ⊗ b`
intertwines all modes**, since `a ⊗ b = (a ⊗ 1)₍₋₁₎(1 ⊗ b)`. -/
theorem map_act_of_inl_inr {P P' : Type*} [AddCommGroup P] [Module K P] [AddCommGroup P'] [Module K P']
    {T : VertexSuperModule K (V ⊗[K] W) P} {T' : VertexSuperModule K (V ⊗[K] W) P'} {θ : P →ₗ[K] P'}
    (hA : ∀ (a : V) (n : ℤ) z, θ (T.act n (a ⊗ₜ vac (𝕜 := K)) z) = T'.act n (a ⊗ₜ vac (𝕜 := K)) (θ z))
    (hB : ∀ (q : Parity) (b : W), proj (𝕜 := K) q b = b → ∀ (n : ℤ) z,
      θ (T.act n (vac (𝕜 := K) ⊗ₜ b) z) = T'.act n (vac (𝕜 := K) ⊗ₜ b) (θ z))
    (u : V ⊗[K] W) (n : ℤ) (z : P) : θ (T.act n u z) = T'.act n u (θ z) := by
  have hadd : ∀ u u' : V ⊗[K] W, (∀ (n : ℤ) z, θ (T.act n u z) = T'.act n u (θ z)) →
      (∀ (n : ℤ) z, θ (T.act n u' z) = T'.act n u' (θ z)) → ∀ (n : ℤ) z,
        θ (T.act n (u + u') z) = T'.act n (u + u') (θ z) := fun u u' hu hu' n z => by
    rw [map_add, LinearMap.add_apply, map_add, hu, hu', map_add, LinearMap.add_apply]
  have hpure : ∀ (p q : Parity) (a : V) (b : W), proj (𝕜 := K) p a = a → proj (𝕜 := K) q b = b →
      ∀ (n : ℤ) z, θ (T.act n (a ⊗ₜ b) z) = T'.act n (a ⊗ₜ b) (θ z) := fun p q a b ha hb n z => by
    have ha' : proj (𝕜 := K) p (a ⊗ₜ[K] vac (𝕜 := K) : V ⊗[K] W) = a ⊗ₜ vac (𝕜 := K) :=
      ((CosetInvariants.tensorInlHom (𝕜 := K) (W := W)).map_proj p a).symm.trans (congrArg _ ha)
    have hb' : proj (𝕜 := K) q (vac (𝕜 := K) ⊗ₜ[K] b : V ⊗[K] W) = vac (𝕜 := K) ⊗ₜ b :=
      ((CosetInvariants.tensorInrHom (𝕜 := K) (V := V)).map_proj q b).symm.trans (congrArg _ hb)
    have e1 : (a ⊗ₜ[K] b : V ⊗[K] W) = prod (𝕜 := K) (-1) (a ⊗ₜ vac (𝕜 := K)) (vac (𝕜 := K) ⊗ₜ b) := by
      rw [CosetInvariants.tensor_prod_vac_right_tmul, prod_vac_neg_one]
    rw [e1]
    exact map_act_prod_of_homog ha' hb' (hA a) (hB q b hb) (-1) n z
  induction u using TensorProduct.inductionOn generalizing n z with
  | tmul a b =>
    rw [← proj_add (𝕜 := K) a, ← proj_add (𝕜 := K) b, TensorProduct.add_tmul, TensorProduct.tmul_add,
      TensorProduct.tmul_add]
    exact hadd _ _ (hadd _ _ (hpure _ _ _ _ (proj_self _ _) (proj_self _ _))
      (hpure _ _ _ _ (proj_self _ _) (proj_self _ _))) (hadd _ _ (hpure _ _ _ _ (proj_self _ _) (proj_self _ _))
        (hpure _ _ _ _ (proj_self _ _) (proj_self _ _))) n z
  | add u u' hu hu' => exact hadd u u' (fun n z => hu n z) (fun n z => hu' n z) n z

end Generators

/-! ### Tensor factors -/

/-- **The tensor product of two modules with sign operators**, a module over `V ⊗ W`. -/
def BundledSignedModule.tensor (X : BundledSignedModule.{w} K V) (Y : BundledSignedModule.{w} K W) :
    BundledSignedModule.{w} K (V ⊗[K] W) :=
  ⟨X.carrier ⊗[K] Y.carrier, VertexSuperModule.tensor X.sign Y.mod, X.sign.tensor Y.sign⟩

variable (V) in
/-- **The twist datum `1 ⊗ D`** of `V ⊗ W` for a twist datum `D` of `W`. -/
def TwistDatum.inr (D : TwistDatum K W) : TwistDatum K (V ⊗[K] W) where
  u := vac (𝕜 := K) ⊗ₜ[K] D.u
  P := D.P
  even := proj_vac_tmul D.even
  nil := isAdNilpotent_vac_tmul D.nil

section OneStep

variable {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] {S : VertexSuperModule K V M}
  (σ : ModuleSign S) (S' : VertexSuperModule K W N)

/-- The modes of `a ⊗ 1` on `M ⊗ N` are `a₍ₙ₎ ⊗ 1`. -/
theorem tensor_act_inl_eq (n : ℤ) (a : V) :
    (VertexSuperModule.tensor σ S').act n (a ⊗ₜ vac (𝕜 := K)) = LinearMap.rTensor N (S.act n a) :=
  TensorProduct.ext' fun x m => VertexSuperModule.tensor_act_inl σ S' n a x m

/-- The modes of `1 ⊗ b` on `M ⊗ N` are `σ^{|b|} ⊗ b₍ₙ₎`. -/
theorem tensor_act_inr_eq (n : ℤ) {q : Parity} {b : W} (hb : proj (𝕜 := K) q b = b) :
    (VertexSuperModule.tensor σ S').act n (vac (𝕜 := K) ⊗ₜ b) =
      LinearMap.lTensor M (S'.act n b) * LinearMap.rTensor N (σ.pow q) :=
  TensorProduct.ext' fun x m => (VertexSuperModule.tensor_act_inr σ S' n hb x m).trans rfl

variable (d : TwistDatum K W)

/-- On `M ⊗ N` the operator `(1 ⊗ u)₍P₎` of the datum `1 ⊗ D` is `1 ⊗ u₍P₎`. -/
theorem tensor_act_vac_tmul (x : M) (m : N) :
    (VertexSuperModule.tensor σ S').act d.P (vac (𝕜 := K) ⊗ₜ d.u) (x ⊗ₜ m) = x ⊗ₜ S'.act d.P d.u m :=
  VertexSuperModule.tensor_act_inr σ S' d.P d.even x m

/-- The modes of `a ⊗ 1` on `M ⊗ T_e(N)` and on `T(M ⊗ N)` agree under the isomorphism `tensorTwEquiv`. -/
theorem tensorTwEquiv_act_inl (a : V) (n : ℤ) (z : M ⊗[K] Tw (S'.act d.P d.u)) :
    tensorTwEquiv (tensor_act_vac_tmul σ S' d)
        ((VertexSuperModule.tensor σ (twistModule S' d.even d.P d.nil)).act n (a ⊗ₜ vac (𝕜 := K)) z) =
      (twistModule (VertexSuperModule.tensor σ S') (proj_vac_tmul d.even) d.P (isAdNilpotent_vac_tmul d.nil)).act n
        (a ⊗ₜ vac (𝕜 := K)) (tensorTwEquiv (tensor_act_vac_tmul σ S' d) z) := by
  have hE := tensor_act_vac_tmul σ S' d
  -- the operator `a₍ₙ₎ ⊗ 1` commutes with `1 ⊗ e`
  have hc : Commute ((VertexSuperModule.tensor σ S').act d.P (vac (𝕜 := K) ⊗ₜ d.u))
      (LinearMap.rTensor N (S.act n a)) := by
    rw [eq_lTensor_of_tmul hE]; exact commute_lTensor_rTensor _
  have h1 : (twistModule (VertexSuperModule.tensor σ S') (proj_vac_tmul d.even) d.P
      (isAdNilpotent_vac_tmul d.nil)).act n (a ⊗ₜ vac (𝕜 := K)) = twAct _ ⟨_, mem_adNil_of_commute hc⟩ :=
    (twistModule_act _ _ _ _ n _).trans (congrArg (twAct _) (Subtype.ext (tensor_act_inl_eq σ S' n a)))
  have key : (tensorTwEquiv hE).toLinearMap ∘ₗ
      (VertexSuperModule.tensor σ (twistModule S' d.even d.P d.nil)).act n (a ⊗ₜ vac (𝕜 := K)) =
        twAct _ ⟨_, mem_adNil_of_commute hc⟩ ∘ₗ (tensorTwEquiv hE).toLinearMap :=
    TensorProduct.ext' fun x w => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        VertexSuperModule.tensor_act_inl σ (twistModule S' d.even d.P d.nil) n a x w,
        twAct_tensorTwEquiv_rTensor hE hc]
  rw [h1]
  exact LinearMap.congr_fun key z

/-- The modes of `1 ⊗ b` on `M ⊗ T_e(N)` and on `T(M ⊗ N)` agree under the isomorphism `tensorTwEquiv`. -/
theorem tensorTwEquiv_act_inr {q : Parity} {b : W} (hb : proj (𝕜 := K) q b = b) (n : ℤ)
    (z : M ⊗[K] Tw (S'.act d.P d.u)) :
    tensorTwEquiv (tensor_act_vac_tmul σ S' d)
        ((VertexSuperModule.tensor σ (twistModule S' d.even d.P d.nil)).act n (vac (𝕜 := K) ⊗ₜ b) z) =
      (twistModule (VertexSuperModule.tensor σ S') (proj_vac_tmul d.even) d.P (isAdNilpotent_vac_tmul d.nil)).act n
        (vac (𝕜 := K) ⊗ₜ b) (tensorTwEquiv (tensor_act_vac_tmul σ S' d) z) := by
  have hE := tensor_act_vac_tmul σ S' d
  -- `σ^{|b|} ⊗ 1` commutes with `1 ⊗ e`, and `1 ⊗ b₍ₙ₎` is the extension of `b₍ₙ₎`
  have hc : Commute ((VertexSuperModule.tensor σ S').act d.P (vac (𝕜 := K) ⊗ₜ d.u))
      (LinearMap.rTensor N (σ.pow q)) := by
    rw [eq_lTensor_of_tmul hE]; exact commute_lTensor_rTensor _
  have hl : LinearMap.lTensor M (S'.act n b) ∈ adNil ((VertexSuperModule.tensor σ S').act d.P
      (vac (𝕜 := K) ⊗ₜ d.u)) := by
    rw [eq_lTensor_of_tmul hE]; exact lTensor_mem_adNil (act_mem_adNil S' d.even d.P d.nil n b)
  have h1 : (twistModule (VertexSuperModule.tensor σ S') (proj_vac_tmul d.even) d.P
      (isAdNilpotent_vac_tmul d.nil)).act n (vac (𝕜 := K) ⊗ₜ b) =
        twAct _ ⟨_, hl⟩ ∘ₗ twAct _ ⟨_, mem_adNil_of_commute hc⟩ :=
    (twistModule_act _ _ _ _ n _).trans ((congrArg (twAct _) (Subtype.ext (tensor_act_inr_eq σ S' n hb))).trans
      (twAct_mul _ _))
  have key : (tensorTwEquiv hE).toLinearMap ∘ₗ
      (VertexSuperModule.tensor σ (twistModule S' d.even d.P d.nil)).act n (vac (𝕜 := K) ⊗ₜ b) =
        (twAct _ ⟨_, hl⟩ ∘ₗ twAct _ ⟨_, mem_adNil_of_commute hc⟩) ∘ₗ (tensorTwEquiv hE).toLinearMap :=
    TensorProduct.ext' fun x w => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        VertexSuperModule.tensor_act_inr σ (twistModule S' d.even d.P d.nil) n hb x w, LinearMap.comp_apply,
        twAct_tensorTwEquiv_rTensor hE hc, twistModule_act]
      exact (twAct_tensorTwEquiv_lTensor hE (y := actAdNil S' d.even d.P d.nil n b) hl _ w).symm
  rw [h1]
  exact LinearMap.congr_fun key z

/-- **The modes on `M ⊗ T_e(N)` and on `T(M ⊗ N)` agree** under the isomorphism `tensorTwEquiv`. -/
theorem tensorTwEquiv_act (n : ℤ) (u : V ⊗[K] W) (z : M ⊗[K] Tw (S'.act d.P d.u)) :
    tensorTwEquiv (tensor_act_vac_tmul σ S' d)
        ((VertexSuperModule.tensor σ (twistModule S' d.even d.P d.nil)).act n u z) =
      (twistModule (VertexSuperModule.tensor σ S') (proj_vac_tmul d.even) d.P (isAdNilpotent_vac_tmul d.nil)).act n u
        (tensorTwEquiv (tensor_act_vac_tmul σ S' d) z) :=
  map_act_of_inl_inr (θ := (tensorTwEquiv (tensor_act_vac_tmul σ S' d)).toLinearMap)
    (fun a n z => tensorTwEquiv_act_inl σ S' d a n z) (fun _ _ hb n z => tensorTwEquiv_act_inr σ S' d hb n z) u n z

/-- **One step: the twist of `X ⊗ Y` at `1 ⊗ e` is `X ⊗ T_e(Y)`**, as a module over `V ⊗ W`. -/
theorem exists_twistStep_tensorEquiv (X : BundledSignedModule.{w} K V) (Y : BundledSignedModule.{w} K W) :
    ∃ θ : (twistStep (TwistDatum.inr V d) (X.tensor Y)).carrier ≃ₗ[K] (X.tensor (twistStep d Y)).carrier,
      ∀ (n : ℤ) (a : V ⊗[K] W) (z : (twistStep (TwistDatum.inr V d) (X.tensor Y)).carrier),
        θ ((twistStep (TwistDatum.inr V d) (X.tensor Y)).mod.act n a z) =
          (X.tensor (twistStep d Y)).mod.act n a (θ z) := by
  refine ⟨(tensorTwEquiv (tensor_act_vac_tmul X.sign Y.mod d)).symm, fun n a z => ?_⟩
  set ψ := tensorTwEquiv (tensor_act_vac_tmul X.sign Y.mod d)
  change ψ.symm ((twistModule (VertexSuperModule.tensor X.sign Y.mod) (proj_vac_tmul d.even) d.P
    (isAdNilpotent_vac_tmul d.nil)).act n a z) =
      (VertexSuperModule.tensor X.sign (twistModule Y.mod d.even d.P d.nil)).act n a (ψ.symm z)
  conv_lhs => rw [← ψ.apply_symm_apply z]
  rw [← tensorTwEquiv_act, ψ.symm_apply_apply]

end OneStep

/-- **Tensor factors**: the twist of `X ⊗ Y` along the data `1 ⊗ D` is isomorphic to `X ⊗ T(Y)`, as a module over
`V ⊗ W`. -/
theorem exists_twistTensorEquiv (Ds : List (TwistDatum K W)) (X : BundledSignedModule.{w} K V)
    (Y : BundledSignedModule.{w} K W) :
    ∃ θ : (twistTower (Ds.map (TwistDatum.inr V)) (X.tensor Y)).carrier ≃ₗ[K] X.carrier ⊗[K] (twistTower Ds Y).carrier,
      ∀ (n : ℤ) (a : V ⊗[K] W) (z : (twistTower (Ds.map (TwistDatum.inr V)) (X.tensor Y)).carrier),
        θ ((twistTower (Ds.map (TwistDatum.inr V)) (X.tensor Y)).mod.act n a z) =
          (VertexSuperModule.tensor X.sign (twistTower Ds Y).mod).act n a (θ z) := by
  induction Ds generalizing Y with
  | nil => exact ⟨LinearEquiv.refl K _, fun n a z => rfl⟩
  | cons d Ds ih =>
    -- the first step, then the isomorphic towers, then the induction hypothesis for `T_e(Y)`
    obtain ⟨θ₁, hθ₁⟩ := exists_twistStep_tensorEquiv d X Y
    obtain ⟨θ₂, hθ₂⟩ := exists_twistTower_equiv (Ds.map (TwistDatum.inr V)) θ₁ hθ₁
    obtain ⟨θ₃, hθ₃⟩ := ih (twistStep d Y)
    exact ⟨θ₂.trans θ₃, fun n a z => (congrArg θ₃ (hθ₂ n a z)).trans (hθ₃ n a (θ₂ z))⟩

/-- **The isomorphism of the tensor factors**: the twist of `X ⊗ Y` along the data `1 ⊗ D` is `X ⊗ T(Y)`. -/
def twistTensorEquiv (Ds : List (TwistDatum K W)) (X : BundledSignedModule.{w} K V) (Y : BundledSignedModule.{w} K W) :
    (twistTower (Ds.map (TwistDatum.inr V)) (X.tensor Y)).carrier ≃ₗ[K] X.carrier ⊗[K] (twistTower Ds Y).carrier :=
  (exists_twistTensorEquiv Ds X Y).choose

/-- The isomorphism of the tensor factors intertwines the modes of `V ⊗ W`. -/
theorem twistTensorEquiv_act (Ds : List (TwistDatum K W)) (X : BundledSignedModule.{w} K V)
    (Y : BundledSignedModule.{w} K W) (n : ℤ) (a : V ⊗[K] W)
    (z : (twistTower (Ds.map (TwistDatum.inr V)) (X.tensor Y)).carrier) :
    twistTensorEquiv Ds X Y ((twistTower (Ds.map (TwistDatum.inr V)) (X.tensor Y)).mod.act n a z) =
      (VertexSuperModule.tensor X.sign (twistTower Ds Y).mod).act n a (twistTensorEquiv Ds X Y z) :=
  (exists_twistTensorEquiv Ds X Y).choose_spec n a z

end W1Infinity.BRST.Twisting
