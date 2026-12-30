module

public import VertexAlgebraTools.ModeLocalization.FreeModules
public import VertexAlgebraTools.ModeLocalization.Operators

/-!
# Towers of twists

Let `V` be a vertex superalgebra. A twist datum is an even ad-nilpotent vector `u ∈ V` with an integer `P`
(`TwistDatum`). For a module `X` with a sign operator (`BundledSignedModule`) one step of the tower is the twist
`T_e(X) = X[e⁻¹]/X` at the mode `e = u₍P₎` (`twistStep`), with the sign operator `σ.twist`. The tower of a list of data
is the iterated twist (`twistTower`); for the empty list it is `X` itself.

* `towerOp`: **the extension of an operator `D` of `X` along the tower**, if `[D, e_d] = c_d e_d` on `X` for every datum
  `d`. The relations on the later steps follow from the relations on `X`. `towerOp_comm_act`: a relation
  `[D, a₍ₙ₎] = c a₍ₙ₎` on `X` holds on the tower.
* `towerPow`, `towerDiv`: the monomials `∏ e_j^{k_j}` on `X`, and the vectors `e_r^{-k_r} ⋯ e_1^{-k_1} x` of the tower
  (the first datum is inverted first). They depend linearly on `x` (`towerDiv_add`, `towerDiv_smul`, `towerDivLin`).
  `towerOp_towerDiv`: `D(e^{-k} x) = e^{-k}(D x) - (∑_j k_j c_j) e^{-k} x`.
* `twistStepDiv`, `twistStepAct`: the classes `[x/e^k]` and the extended operators on the first step `T_e(X)`, with
  the types of the first step of the tower; `towerDiv_cons`, `twistStep_act` relate them to the tower.
* `twistTower_linearIndependent`, `twistTower_span`, `twistTowerBasis`: **the basis of a tower of twists of a free
  module.** If the operators `e_j` commute on `X` and the vectors `e^k (b i)` form a basis of `X`, then the vectors
  `e^{-(k+1)} (b i)` form a basis of the tower.
* `towerDiv_towerPow`: **monomials in the numerators**: `e^{-k}(e^m x) = e^{-(k-m)}(e^{m-k} x)` with truncated
  differences, if the operators `e_j` commute. A vector `e^{-k} x` is zero if one of the exponents is zero
  (`towerDiv_eq_zero`). Special cases are `towerDiv_towerPow_eq_ite`, `towerDiv_one_towerPow_eq_zero` and the formulas
  for one operator `e_j` in the numerator (`towerDiv_add_single_towerE`, `towerDiv_towerE`).
* `twistTower_act_towerDiv`: **the Ore formula along the tower**: the modes act on the vectors `e^{-k} x` by finite
  combinations of the vectors `e^{-k-I} ((ad e)^I a₍ₙ₎) x`. The iterated commutators `(ad e)^I a₍ₙ₎` vanish outside
  a box `I_j < N` (`exists_towerAd_eq_zero`), and the formula holds for the sum over every such box
  (`twistTower_act_towerDiv_of_box`).
* `twistTower_act_towerDiv_of_adOp`: **the Ore formula to the first order**, for modes with vanishing double commutators
  with the operators `e_j`; `twistTower_act_towerDiv_of_comm_central`, `twistTower_act_towerDiv_of_commute`: the cases
  of modes whose commutators with the `e_j` are scalars, or zero.

*Proof.* The statements are proved by induction on the list, the first datum `d` with the operator `e = e_d` being
split off: the tower of `d :: Ds` over `X` is the tower of `Ds` over `T_e(X)`. For `towerOp_towerDiv` the step is
`twAct_twDiv_of_comm_smul`. For the bases: the vectors `e^{k₀} e'^{k'} (b i)` form a basis of `X`, so `X` is free over
`K[e]` on the vectors `e'^{k'} (b i)` of the other data, and `T_e(X)` has the basis `[e'^{k'} (b i)/e^{k₀+1}]`
(`linearIndependent_twDiv_of_free`, `span_twDiv_of_free`). The other operators commute with `e`, so their extensions act
on the numerators (`towerPow_twistStepDiv`): `T_e(X)` is again free over the polynomials in the extended operators
`e'`, which commute, on the classes `[b i/e^{k₀+1}]`, and the induction hypothesis applies. For the Ore formula: the
extension is a ring homomorphism, so the iterated commutators with the extended operators are the extensions of the
iterated commutators (`towerAd_twistStep`); then the Ore formula of the first step (`twistStepAct_twistStepDiv`) is
applied to every term of the formula for the rest of the tower. The box exists because every mode lies in `adNil e_j`
for every `j` (`act_mem_adNil`), and the iterated commutators stay there (`towerAd_mem`). The formula to the first order
is the formula for the box `I_j < 2`: only the exponents `0` and `δ_j` contribute (`towerAd_apply_eq_zero`).

*Sources.* For enveloping algebras and the root vectors of a nilpotent subalgebra such iterated quotients are in
Arkhipov, arXiv:math/0105042v1, Lemma 2.1.10, and in Andersen and Lauritzen, *Twisted Verma modules*,
arXiv:math/0105012v1, Theorem 6.1.
-/

@[expose] public section

noncomputable section

universe w

namespace VertexAlgebraTools.ModeLocalization

open VertexSuperAlgebra

variable (K : Type*) [Field K] [Algebra ℚ K] (V : Type*) [AddCommGroup V] [Module K V] [VertexSuperAlgebra K V]

/-- **A twist datum**: an even vector `u` that is ad-nilpotent on `V`, and the mode `P`. The twist inverts the
operator `u₍P₎`. -/
structure TwistDatum where
  /-- The vector. -/
  u : V
  /-- The mode. -/
  P : ℤ
  /-- The vector is even. -/
  even : proj (𝕜 := K) Parity.even u = u
  /-- The vector is ad-nilpotent. -/
  nil : IsAdNilpotent K u

/-- **A module with a sign operator over a vertex superalgebra**, together with its vector space. -/
structure BundledSignedModule where
  /-- The vector space. -/
  carrier : Type w
  /-- The addition. -/
  [addCommGroup : AddCommGroup carrier]
  /-- The multiplication with scalars. -/
  [module : Module K carrier]
  /-- The action of the modes. -/
  mod : VertexSuperModule K V carrier
  /-- The sign operator. -/
  sign : ModuleSign mod

attribute [instance] BundledSignedModule.addCommGroup BundledSignedModule.module

variable {K V}

/-- **One step of the tower**: the twist `T_e(X)` at `e = u₍P₎`, with the extended sign operator. -/
def twistStep (D : TwistDatum K V) (X : BundledSignedModule.{w} K V) : BundledSignedModule.{w} K V where
  carrier := Tw (X.mod.act D.P D.u)
  mod := twistModule X.mod D.even D.P D.nil
  sign := X.sign.twist D.even D.P D.nil

/-- **The tower of twists** for a list of twist data: the twists are applied in the order of the list. -/
def twistTower : List (TwistDatum K V) → BundledSignedModule.{w} K V → BundledSignedModule.{w} K V
  | [], X => X
  | D :: Ds, X => twistTower Ds (twistStep D X)

/-- The tower of the empty list is the module itself. -/
@[simp] theorem twistTower_nil (X : BundledSignedModule.{w} K V) : twistTower [] X = X := rfl

/-- The tower of a list with a first datum. -/
theorem twistTower_cons (D : TwistDatum K V) (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V) :
    twistTower (D :: Ds) X = twistTower Ds (twistStep D X) := rfl

/-! ### Operators along the tower -/

/-- **The extension of an operator along the tower.** Let `D` be an operator on `X` with `[D, e_d] = c_d e_d` on `X`
for every datum `d` of the list, where `e_d = d.u₍d.P₎`. Then `D` extends step by step to the tower (`twAct`). The
relations on the later steps follow from those on `X` (`twAct_comm_act`), so they are not hypotheses. -/
def towerOp : (Ds : List (TwistDatum K V)) → (X : BundledSignedModule.{w} K V) → (D : Module.End K X.carrier) →
    (c : TwistDatum K V → K) →
    (∀ d ∈ Ds, D * X.mod.act d.P d.u = X.mod.act d.P d.u * D + c d • X.mod.act d.P d.u) →
    Module.End K (twistTower Ds X).carrier
  | [], _, D, _, _ => D
  | d :: Ds, X, D, c, hD => towerOp Ds (twistStep d X)
      (twAct _ ⟨D, mem_adNil_of_comm_smul (hD d (List.mem_cons.mpr (Or.inl rfl)))⟩) c
      (fun d' hd' => twAct_comm_act X.mod d.even d.P d.nil _ (hD d' (List.mem_cons.mpr (Or.inr hd'))))

/-- **Relations along the tower**: a relation `[D, a₍ₙ₎] = c' a₍ₙ₎` on `X` holds for the extension of `D` and the modes
of the tower. -/
theorem towerOp_comm_act (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V) (D : Module.End K X.carrier)
    (c : TwistDatum K V → K)
    (hD : ∀ d ∈ Ds, D * X.mod.act d.P d.u = X.mod.act d.P d.u * D + c d • X.mod.act d.P d.u) {n : ℤ} {a : V}
    {c' : K} (h : D * X.mod.act n a = X.mod.act n a * D + c' • X.mod.act n a) :
    towerOp Ds X D c hD * (twistTower Ds X).mod.act n a =
      (twistTower Ds X).mod.act n a * towerOp Ds X D c hD + c' • (twistTower Ds X).mod.act n a := by
  induction Ds generalizing X D with
  | nil => exact h
  | cons d Ds ih => exact ih _ _ _ (twAct_comm_act X.mod d.even d.P d.nil _ h)

/-! ### Bases -/

/-- The operator `e_j = u₍P₎` of the datum at the position `j` of the list, on `X`. -/
def towerE (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V) (j : Fin Ds.length) :
    Module.End K X.carrier :=
  X.mod.act (Ds.get j).P (Ds.get j).u

/-- The monomial `∏_j e_j^{k_j}` on `X`. -/
def towerPow (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V) (k : Fin Ds.length → ℕ) :
    Module.End K X.carrier :=
  (List.ofFn fun j => towerE Ds X j ^ k j).prod

/-- **The vector `e_r^{-k_r} ⋯ e_1^{-k_1} x` of the tower**: at the step `j` the class of the fraction with the
denominator `e_j^{k_j}`, beginning with the first datum. -/
def towerDiv : (Ds : List (TwistDatum K V)) → (X : BundledSignedModule.{w} K V) → (Fin Ds.length → ℕ) →
    X.carrier → (twistTower Ds X).carrier
  | [], _, _, x => x
  | d :: Ds, X, k, x => towerDiv Ds (twistStep d X) (fun j => k j.succ)
      (twDiv (X.mod.act d.P d.u) x (k ⟨0, Nat.succ_pos _⟩))

/-- The composition `∏_j (ad e_j)^{I_j}` of the adjoint actions of the operators of the data on `X`. -/
def towerAd (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V) (I : Fin Ds.length → ℕ) :
    Module.End K (Module.End K X.carrier) :=
  (List.ofFn fun j => adOp (towerE Ds X j) ^ I j).prod

/-- The vectors `e^{-k} x` of the tower depend additively on `x`. -/
theorem towerDiv_add (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V) (k : Fin Ds.length → ℕ)
    (x y : X.carrier) : towerDiv Ds X k (x + y) = towerDiv Ds X k x + towerDiv Ds X k y := by
  induction Ds generalizing X with
  | nil => rfl
  | cons d Ds ih =>
    exact (congrArg (towerDiv Ds (twistStep d X) fun j => k j.succ) ((twDivLin _ _).map_add x y)).trans
      (ih _ _ _ _)

/-- The vectors `e^{-k} x` of the tower depend linearly on `x`. -/
theorem towerDiv_smul (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V) (k : Fin Ds.length → ℕ)
    (a : K) (x : X.carrier) : towerDiv Ds X k (a • x) = a • towerDiv Ds X k x := by
  induction Ds generalizing X with
  | nil => rfl
  | cons d Ds ih =>
    exact (congrArg (towerDiv Ds (twistStep d X) fun j => k j.succ) ((twDivLin _ _).map_smul a x)).trans
      (ih _ _ _)

/-- **The vectors `e^{-k} x` of the tower as a linear map of `x`.** -/
def towerDivLin (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V) (k : Fin Ds.length → ℕ) :
    X.carrier →ₗ[K] (twistTower Ds X).carrier where
  toFun := towerDiv Ds X k
  map_add' := towerDiv_add Ds X k
  map_smul' := towerDiv_smul Ds X k

/-- The linear map `x ↦ e^{-k} x` on a vector. -/
theorem towerDivLin_apply (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V) (k : Fin Ds.length → ℕ)
    (x : X.carrier) : towerDivLin Ds X k x = towerDiv Ds X k x := rfl

/-- The vectors `e^{-k} x` of the tower depend additively on `x`: differences. -/
theorem towerDiv_sub (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V) (k : Fin Ds.length → ℕ)
    (x y : X.carrier) : towerDiv Ds X k (x - y) = towerDiv Ds X k x - towerDiv Ds X k y :=
  map_sub (towerDivLin Ds X k) x y

/-- The vectors `e^{-k} 0` of a tower are zero. -/
theorem towerDiv_zero_right (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V)
    (k : Fin Ds.length → ℕ) : towerDiv Ds X k 0 = 0 :=
  map_zero (towerDivLin Ds X k)

/-- **The extended operator on the vectors `e^{-k} x`.** If `[D, e_d] = c_d e_d` on `X` for every datum `d`, then
`D(e^{-k} x) = e^{-k}(D x) - (∑_j k_j c_j) e^{-k} x`. -/
theorem towerOp_towerDiv (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V) (D : Module.End K X.carrier)
    (c : TwistDatum K V → K)
    (hD : ∀ d ∈ Ds, D * X.mod.act d.P d.u = X.mod.act d.P d.u * D + c d • X.mod.act d.P d.u)
    (k : Fin Ds.length → ℕ) (x : X.carrier) :
    towerOp Ds X D c hD (towerDiv Ds X k x) =
      towerDiv Ds X k (D x) - (∑ j, (k j : K) * c (Ds.get j)) • towerDiv Ds X k x := by
  induction Ds generalizing X D with
  | nil =>
    show D x = D x - (∑ j : Fin 0, (k j : K) * c (List.get [] j)) • x
    rw [Finset.univ_eq_empty, Finset.sum_empty, zero_smul, sub_zero]
  | cons d Ds ih =>
    have h1 : ∑ j : Fin (d :: Ds).length, (k j : K) * c ((d :: Ds).get j) =
        (k ⟨0, Nat.succ_pos _⟩ : K) * c d + ∑ j : Fin Ds.length, (k j.succ : K) * c (Ds.get j) :=
      Fin.sum_univ_succ (n := Ds.length) _
    rw [h1]
    show towerOp Ds (twistStep d X) _ c _
        (towerDiv Ds (twistStep d X) (fun j => k j.succ) (twDiv _ x (k ⟨0, Nat.succ_pos _⟩))) =
      towerDiv Ds (twistStep d X) (fun j => k j.succ) (twDiv _ (D x) (k ⟨0, Nat.succ_pos _⟩)) -
        ((k ⟨0, Nat.succ_pos _⟩ : K) * c d + ∑ j : Fin Ds.length, (k j.succ : K) * c (Ds.get j)) •
          towerDiv Ds (twistStep d X) (fun j => k j.succ) (twDiv _ x (k ⟨0, Nat.succ_pos _⟩))
    -- one step: `D [x/e^{k₀}] = [D x/e^{k₀}] - k₀ c_d [x/e^{k₀}]`, then the rest of the tower
    have h2 := (congrArg (towerDiv Ds (twistStep d X) fun j => k j.succ)
      (twAct_twDiv_of_comm_smul (hD d (List.mem_cons.mpr (Or.inl rfl))) x (k ⟨0, Nat.succ_pos _⟩))).trans
        ((towerDiv_sub Ds (twistStep d X) _ _ _).trans (congrArg _ (towerDiv_smul Ds (twistStep d X) _ _ _)))
    refine (ih (twistStep d X) _ _ _ _).trans ((congrArg (· - (∑ j : Fin Ds.length, (k j.succ : K) * c (Ds.get j)) •
      towerDiv Ds (twistStep d X) (fun j => k j.succ) (twDiv _ x (k ⟨0, Nat.succ_pos _⟩))) h2).trans ?_)
    rw [add_smul, sub_sub]

/-! ### The first step of a tower -/

/-- **The class `[x/e^k]` in the first step `T_e(X)` of a tower**, as a linear map of `x`, where `e` is the operator
of the datum. -/
def twistStepDiv (d : TwistDatum K V) (X : BundledSignedModule.{w} K V) (k : ℕ) :
    X.carrier →ₗ[K] (twistStep d X).carrier :=
  twDivLin (X.mod.act d.P d.u) k

/-- **The extension of the operators of `adNil e` to the first step `T_e(X)` of a tower**, a ring homomorphism. -/
def twistStepAct (d : TwistDatum K V) (X : BundledSignedModule.{w} K V) :
    adNil (X.mod.act d.P d.u) →+* Module.End K (twistStep d X).carrier :=
  twActHom (X.mod.act d.P d.u)

/-- The vectors of a tower with a first datum `d` are the vectors of the rest of the tower for the classes of the
first step. -/
theorem towerDiv_cons (d : TwistDatum K V) (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V)
    (k : Fin (d :: Ds).length → ℕ) (x : X.carrier) :
    towerDiv (d :: Ds) X k x =
      towerDiv Ds (twistStep d X) (fun j => k j.succ) (twistStepDiv d X (k ⟨0, Nat.succ_pos _⟩) x) := rfl

/-- The modes of the first step of a tower are the extensions of the modes of `X`. -/
theorem twistStep_act (d : TwistDatum K V) (X : BundledSignedModule.{w} K V) (n : ℤ) (a : V) :
    (twistStep d X).mod.act n a = twistStepAct d X (actAdNil X.mod d.even d.P d.nil n a) :=
  twistModule_act X.mod d.even d.P d.nil n a

/-- An operator that commutes with `e` acts on the numerators of the classes of the first step. -/
theorem twistStepAct_twistStepDiv_of_commute (d : TwistDatum K V) (X : BundledSignedModule.{w} K V)
    (y : adNil (X.mod.act d.P d.u)) (h : Commute (X.mod.act d.P d.u) (y : Module.End K X.carrier)) (k : ℕ)
    (x : X.carrier) :
    twistStepAct d X y (twistStepDiv d X k x) = twistStepDiv d X k ((y : Module.End K X.carrier) x) :=
  twAct_twDiv_of_commute h x k

/-- **The Ore formula for the first step of a tower**: if `(ad e)^N y = 0`, then
`y [x/e^k] = ∑_{i<N} C(k+i-1, i) [((ad e)^i y)(x)/e^{k+i}]`. -/
theorem twistStepAct_twistStepDiv (d : TwistDatum K V) (X : BundledSignedModule.{w} K V)
    (y : adNil (X.mod.act d.P d.u)) {N : ℕ} (hN : (adOp (X.mod.act d.P d.u) ^ N) (y : Module.End K X.carrier) = 0)
    (k : ℕ) (x : X.carrier) :
    twistStepAct d X y (twistStepDiv d X k x) = ∑ i ∈ Finset.range N, ((k + i - 1).choose i : K) •
      twistStepDiv d X (k + i) (((adOp (X.mod.act d.P d.u) ^ i) (y : Module.End K X.carrier)) x) :=
  (twAct_twDiv y hN x k).trans (Finset.sum_congr rfl fun _ _ => (Nat.cast_smul_eq_nsmul K _ _).symm)

/-- The monomial of a list with a first datum `d`: `e^k = e_d^{k_0} ∏_{j} e_{j+1}^{k_{j+1}}`. -/
theorem towerPow_cons (d : TwistDatum K V) (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V)
    (k : Fin (d :: Ds).length → ℕ) :
    towerPow (d :: Ds) X k = X.mod.act d.P d.u ^ k ⟨0, Nat.succ_pos _⟩ * towerPow Ds X fun j => k j.succ := by
  show (List.ofFn (n := Ds.length + 1) fun j => towerE (d :: Ds) X j ^ k j).prod = _
  rw [List.ofFn_succ, List.prod_cons]
  rfl

/-- **The operators of the data commute on the first step of a tower** if they commute on `X`. -/
theorem commute_towerE_twistStep (d : TwistDatum K V) (Ds : List (TwistDatum K V))
    (X : BundledSignedModule.{w} K V) {i j : Fin Ds.length} (h : Commute (towerE Ds X i) (towerE Ds X j)) :
    Commute (towerE Ds (twistStep d X) i) (towerE Ds (twistStep d X) j) := by
  -- the operators of the first step are the extensions, and the extension is multiplicative
  have h1 : Commute (actAdNil X.mod d.even d.P d.nil (Ds.get i).P (Ds.get i).u)
      (actAdNil X.mod d.even d.P d.nil (Ds.get j).P (Ds.get j).u) := Subtype.ext h.eq
  have h2 := h1.map (twistStepAct d X)
  rw [← twistStep_act, ← twistStep_act] at h2
  exact h2

/-- **A monomial in the operators of the other data acts on the numerators** of the first step of a tower, if these
operators commute with the operator `e` of the first datum: `e'^k [v/e^K] = [e'^k v/e^K]`. -/
theorem towerPow_twistStepDiv (d : TwistDatum K V) (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V)
    (hc : ∀ j, Commute (X.mod.act d.P d.u) (towerE Ds X j)) (k : Fin Ds.length → ℕ) (K' : ℕ) (v : X.carrier) :
    towerPow Ds (twistStep d X) k (twistStepDiv d X K' v) = twistStepDiv d X K' (towerPow Ds X k v) := by
  induction Ds with
  | nil => rfl
  | cons d' Ds ih =>
    rw [towerPow_cons, towerPow_cons, mul_apply_eq_comp, mul_apply_eq_comp, ih (fun j => hc j.succ),
      twistStep_act, ← map_pow]
    -- the factor of the first datum is the extension of an operator that commutes with `e`
    exact twistStepAct_twistStepDiv_of_commute d X _ ((hc ⟨0, Nat.succ_pos _⟩).pow_right _) _ _

/-- Reindexing of the exponents of a list with a first datum: `(k₀, k', i) ↦ (cons k₀ k', i)`. -/
def consIdx (r : ℕ) (ι : Type*) : ℕ × ((Fin r → ℕ) × ι) ≃ (Fin (r + 1) → ℕ) × ι where
  toFun p := (Fin.cons p.1 p.2.1, p.2.2)
  invFun q := (q.1 0, Fin.tail q.1, q.2)
  left_inv p := by simp
  right_inv q := by simp

/-- Reindexing of the exponents: `(k', k₀, i) ↦ (k₀, k', i)`. -/
def swapIdx (r : ℕ) (ι : Type*) : (Fin r → ℕ) × (ℕ × ι) ≃ ℕ × ((Fin r → ℕ) × ι) where
  toFun p := (p.2.1, p.1, p.2.2)
  invFun p := (p.2.1, p.1, p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The vectors `e^k (b i)` for a list with a first datum, reindexed by `consIdx`. -/
theorem towerPow_consIdx (d : TwistDatum K V) (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V)
    {ι : Type*} (b : ι → X.carrier) (p : ℕ × ((Fin Ds.length → ℕ) × ι)) :
    towerPow (d :: Ds) X (consIdx Ds.length ι p).1 (b (consIdx Ds.length ι p).2) =
      (X.mod.act d.P d.u ^ p.1) (towerPow Ds X p.2.1 (b p.2.2)) := by
  rw [towerPow_cons, mul_apply_eq_comp]
  rfl

/-- **The first step of a tower of a module that is free over `K[e]`: linear independence** of the classes
`[b i/e^{k+1}]`. -/
theorem linearIndependent_twistStepDiv_of_free (d : TwistDatum K V) (X : BundledSignedModule.{w} K V) {ι : Type*}
    {b : ι → X.carrier} (hb : LinearIndependent K fun ki : ℕ × ι => (X.mod.act d.P d.u ^ ki.1) (b ki.2))
    (hs : Submodule.span K (Set.range fun ki : ℕ × ι => (X.mod.act d.P d.u ^ ki.1) (b ki.2)) = ⊤) :
    LinearIndependent K fun ki : ℕ × ι => twistStepDiv d X (ki.1 + 1) (b ki.2) :=
  linearIndependent_twDiv_of_free hb hs

/-- **The first step of a tower of a module that is free over `K[e]`: the classes `[b i/e^{k+1}]` span.** -/
theorem span_twistStepDiv_of_free (d : TwistDatum K V) (X : BundledSignedModule.{w} K V) {ι : Type*}
    {b : ι → X.carrier} (hs : Submodule.span K (Set.range fun ki : ℕ × ι => (X.mod.act d.P d.u ^ ki.1) (b ki.2)) = ⊤) :
    Submodule.span K (Set.range fun ki : ℕ × ι => twistStepDiv d X (ki.1 + 1) (b ki.2)) = ⊤ :=
  span_twDiv_of_free hs

/-- **A basis `e^k (b i)` of `X` for a list `d :: Ds` makes `X` free over `K[e_d]`** on the vectors `e'^{k'} (b i)`
of the other data: linear independence. -/
theorem linearIndependent_towerPow_cons (d : TwistDatum K V) (Ds : List (TwistDatum K V))
    (X : BundledSignedModule.{w} K V) {ι : Type*} (b : ι → X.carrier)
    (hb : LinearIndependent K fun kb : (Fin (d :: Ds).length → ℕ) × ι => towerPow (d :: Ds) X kb.1 (b kb.2)) :
    LinearIndependent K fun p : ℕ × ((Fin Ds.length → ℕ) × ι) =>
      (X.mod.act d.P d.u ^ p.1) (towerPow Ds X p.2.1 (b p.2.2)) := by
  have h := hb.comp _ (consIdx Ds.length ι).injective
  simp only [Function.comp_def, towerPow_consIdx] at h
  exact h

/-- **A basis `e^k (b i)` of `X` for a list `d :: Ds` makes `X` free over `K[e_d]`** on the vectors `e'^{k'} (b i)`
of the other data: the vectors span. -/
theorem span_towerPow_cons (d : TwistDatum K V) (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V)
    {ι : Type*} (b : ι → X.carrier)
    (hs : Submodule.span K (Set.range fun kb : (Fin (d :: Ds).length → ℕ) × ι => towerPow (d :: Ds) X kb.1 (b kb.2))
      = ⊤) :
    Submodule.span K (Set.range fun p : ℕ × ((Fin Ds.length → ℕ) × ι) =>
      (X.mod.act d.P d.u ^ p.1) (towerPow Ds X p.2.1 (b p.2.2))) = ⊤ := by
  have h := hs
  rw [← (consIdx Ds.length ι).surjective.range_comp] at h
  simp only [Function.comp_def, towerPow_consIdx] at h
  exact h

/-- **The first step of a tower is free over the polynomials in the extended operators of the other data**, on the
classes `[b i/e^{k+1}]`, if these operators commute with `e`: linear independence. -/
theorem linearIndependent_towerPow_twistStepDiv (d : TwistDatum K V) (Ds : List (TwistDatum K V))
    (X : BundledSignedModule.{w} K V) {ι : Type*} (b : ι → X.carrier)
    (hc : ∀ j, Commute (X.mod.act d.P d.u) (towerE Ds X j))
    (hb : LinearIndependent K fun p : ℕ × ((Fin Ds.length → ℕ) × ι) =>
      (X.mod.act d.P d.u ^ p.1) (towerPow Ds X p.2.1 (b p.2.2)))
    (hs : Submodule.span K (Set.range fun p : ℕ × ((Fin Ds.length → ℕ) × ι) =>
      (X.mod.act d.P d.u ^ p.1) (towerPow Ds X p.2.1 (b p.2.2))) = ⊤) :
    LinearIndependent K fun kb : (Fin Ds.length → ℕ) × (ℕ × ι) =>
      towerPow Ds (twistStep d X) kb.1 (twistStepDiv d X (kb.2.1 + 1) (b kb.2.2)) := by
  -- the extended operators act on the numerators
  simp_rw [towerPow_twistStepDiv d Ds X hc]
  have h := (linearIndependent_twistStepDiv_of_free d X
    (b := fun q : (Fin Ds.length → ℕ) × ι => towerPow Ds X q.1 (b q.2)) hb hs).comp _ (swapIdx Ds.length ι).injective
  exact h

/-- **The first step of a tower is free over the polynomials in the extended operators of the other data**, on the
classes `[b i/e^{k+1}]`, if these operators commute with `e`: the vectors span. -/
theorem span_towerPow_twistStepDiv (d : TwistDatum K V) (Ds : List (TwistDatum K V))
    (X : BundledSignedModule.{w} K V) {ι : Type*} (b : ι → X.carrier)
    (hc : ∀ j, Commute (X.mod.act d.P d.u) (towerE Ds X j))
    (hs : Submodule.span K (Set.range fun p : ℕ × ((Fin Ds.length → ℕ) × ι) =>
      (X.mod.act d.P d.u ^ p.1) (towerPow Ds X p.2.1 (b p.2.2))) = ⊤) :
    Submodule.span K (Set.range fun kb : (Fin Ds.length → ℕ) × (ℕ × ι) =>
      towerPow Ds (twistStep d X) kb.1 (twistStepDiv d X (kb.2.1 + 1) (b kb.2.2))) = ⊤ := by
  simp_rw [towerPow_twistStepDiv d Ds X hc]
  have h := span_twistStepDiv_of_free d X (b := fun q : (Fin Ds.length → ℕ) × ι => towerPow Ds X q.1 (b q.2)) hs
  rw [← (swapIdx Ds.length ι).surjective.range_comp] at h
  exact h

variable {Ds : List (TwistDatum K V)} {X : BundledSignedModule.{w} K V} {ι : Type*} {b : ι → X.carrier}

/-- **The basis of a tower of twists of a free module: linear independence.** Let the operators `e_j` commute on `X`,
and let the vectors `e^k (b i)` form a basis of `X`. Then the vectors `e^{-(k+1)} (b i)` of the tower are linearly
independent. -/
theorem twistTower_linearIndependent (hcomm : ∀ i j, Commute (towerE Ds X i) (towerE Ds X j))
    (hb : LinearIndependent K fun kb : (Fin Ds.length → ℕ) × ι => towerPow Ds X kb.1 (b kb.2))
    (hs : Submodule.span K (Set.range fun kb : (Fin Ds.length → ℕ) × ι => towerPow Ds X kb.1 (b kb.2)) = ⊤) :
    LinearIndependent K fun kb : (Fin Ds.length → ℕ) × ι => towerDiv Ds X (kb.1 + 1) (b kb.2) := by
  induction Ds generalizing X ι b with
  | nil => exact hb
  | cons d Ds ih =>
    have hc : ∀ j, Commute (X.mod.act d.P d.u) (towerE Ds X j) := fun j => hcomm ⟨0, Nat.succ_pos _⟩ j.succ
    -- `X` is free over `K[e_d]`, so the first step is free over the polynomials in the other operators
    have hs1 := span_towerPow_cons d Ds X b hs
    have h := (ih (X := twistStep d X) (ι := ℕ × ι) (b := fun p => twistStepDiv d X (p.1 + 1) (b p.2))
      (fun i j => commute_towerE_twistStep d Ds X (hcomm i.succ j.succ))
      (linearIndependent_towerPow_twistStepDiv d Ds X b hc (linearIndependent_towerPow_cons d Ds X b hb) hs1)
      (span_towerPow_twistStepDiv d Ds X b hc hs1)).comp _
        ((consIdx Ds.length ι).symm.trans (swapIdx Ds.length ι).symm).injective
    exact h

/-- **The basis of a tower of twists of a free module: the vectors span.** -/
theorem twistTower_span (hcomm : ∀ i j, Commute (towerE Ds X i) (towerE Ds X j))
    (hs : Submodule.span K (Set.range fun kb : (Fin Ds.length → ℕ) × ι => towerPow Ds X kb.1 (b kb.2)) = ⊤) :
    Submodule.span K (Set.range fun kb : (Fin Ds.length → ℕ) × ι => towerDiv Ds X (kb.1 + 1) (b kb.2)) = ⊤ := by
  induction Ds generalizing X ι b with
  | nil => exact hs
  | cons d Ds ih =>
    have hc : ∀ j, Commute (X.mod.act d.P d.u) (towerE Ds X j) := fun j => hcomm ⟨0, Nat.succ_pos _⟩ j.succ
    have h := ih (X := twistStep d X) (ι := ℕ × ι) (b := fun p => twistStepDiv d X (p.1 + 1) (b p.2))
      (fun i j => commute_towerE_twistStep d Ds X (hcomm i.succ j.succ))
      (span_towerPow_twistStepDiv d Ds X b hc (span_towerPow_cons d Ds X b hs))
    rw [← ((consIdx Ds.length ι).symm.trans (swapIdx Ds.length ι).symm).surjective.range_comp] at h
    exact h

/-- **The basis of a tower of twists of a free module**: the vectors `e^{-(k+1)} (b i)`. -/
def twistTowerBasis (hcomm : ∀ i j, Commute (towerE Ds X i) (towerE Ds X j))
    (hb : LinearIndependent K fun kb : (Fin Ds.length → ℕ) × ι => towerPow Ds X kb.1 (b kb.2))
    (hs : Submodule.span K (Set.range fun kb : (Fin Ds.length → ℕ) × ι => towerPow Ds X kb.1 (b kb.2)) = ⊤) :
    Module.Basis ((Fin Ds.length → ℕ) × ι) K (twistTower Ds X).carrier :=
  .mk (twistTower_linearIndependent hcomm hb hs) (twistTower_span hcomm hs).ge

/-- The vectors of the basis of the tower. -/
theorem twistTowerBasis_apply (hcomm : ∀ i j, Commute (towerE Ds X i) (towerE Ds X j))
    (hb : LinearIndependent K fun kb : (Fin Ds.length → ℕ) × ι => towerPow Ds X kb.1 (b kb.2))
    (hs : Submodule.span K (Set.range fun kb : (Fin Ds.length → ℕ) × ι => towerPow Ds X kb.1 (b kb.2)) = ⊤)
    (kb : (Fin Ds.length → ℕ) × ι) : twistTowerBasis hcomm hb hs kb = towerDiv Ds X (kb.1 + 1) (b kb.2) :=
  Module.Basis.mk_apply _ _ _

/-! ### Monomials in the numerators -/

/-- The class `[x/e^0]` of the first step of a tower is zero. -/
theorem twistStepDiv_zero (d : TwistDatum K V) (X : BundledSignedModule.{w} K V) (x : X.carrier) :
    twistStepDiv d X 0 x = 0 :=
  twDiv_zero (e := X.mod.act d.P d.u) x

/-- Numerator and denominator of the classes of the first step can be multiplied by a power of `e`. -/
theorem twistStepDiv_pow_add (d : TwistDatum K V) (X : BundledSignedModule.{w} K V) (j k : ℕ) (x : X.carrier) :
    twistStepDiv d X (j + k) ((X.mod.act d.P d.u ^ j) x) = twistStepDiv d X k x :=
  congrArg Submodule.Quotient.mk (locDiv_pow (e := X.mod.act d.P d.u) x j k)

/-- **A vector `e^{-k} x` of the tower vanishes if one of the exponents is zero.** -/
theorem towerDiv_eq_zero (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V)
    {k : Fin Ds.length → ℕ} (hk : ∃ j, k j = 0) (x : X.carrier) : towerDiv Ds X k x = 0 := by
  induction Ds generalizing X with
  | nil => exact hk.choose.elim0
  | cons d Ds ih =>
    obtain ⟨j, hj⟩ := hk
    rw [towerDiv_cons]
    induction j using Fin.cases with
    | zero =>
      rw [show k ⟨0, Nat.succ_pos _⟩ = 0 from hj, twistStepDiv_zero]
      exact towerDiv_zero_right Ds (twistStep d X) _
    | succ j => exact ih (twistStep d X) ⟨j, hj⟩ _

/-- The monomial with all exponents zero is the identity. -/
theorem towerPow_zero (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V) : towerPow Ds X 0 = 1 :=
  List.prod_eq_one fun x hx => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    exact pow_zero _

/-- The iterated adjoint action with all exponents zero is the identity. -/
theorem towerAd_zero (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V) : towerAd Ds X 0 = 1 :=
  List.prod_eq_one fun x hx => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    exact pow_zero _

/-- **Powers of the operator of the first step in the numerator**: `[e^m x/e^k] = [e^{m-k} x/e^{k-m}]`. -/
theorem twistStepDiv_pow (d : TwistDatum K V) (X : BundledSignedModule.{w} K V) (k m : ℕ) (x : X.carrier) :
    twistStepDiv d X k ((X.mod.act d.P d.u ^ m) x) =
      twistStepDiv d X (k - m) ((X.mod.act d.P d.u ^ (m - k)) x) := by
  rcases le_total m k with h | h
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left, Nat.sub_eq_zero_of_le (Nat.le_add_right m k'), pow_zero, one_apply_eq_self,
      twistStepDiv_pow_add]
  · obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.sub_eq_zero_of_le (Nat.le_add_right k m'), Nat.add_sub_cancel_left, twistStepDiv_zero, pow_add,
      mul_apply_eq_comp]
    exact (twistStepDiv_pow_add d X k 0 _).trans (twistStepDiv_zero d X _)

/-- The operator of a datum commutes with the monomials of the other data if it commutes with their operators. -/
theorem commute_pow_towerPow (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V) {e : Module.End K X.carrier}
    (hc : ∀ j, Commute e (towerE Ds X j)) (a : ℕ) (m : Fin Ds.length → ℕ) : Commute (e ^ a) (towerPow Ds X m) :=
  (Commute.list_prod_right _ _ fun y hy => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
    exact (hc j).pow_right _).pow_left a

/-- **Monomials in the numerator of the vectors of the tower**: `e^{-k}(e^m x) = e^{-(k-m)}(e^{m-k} x)`, with the
truncated differences of the exponents. -/
theorem towerDiv_towerPow (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V)
    (hcomm : ∀ i j, Commute (towerE Ds X i) (towerE Ds X j)) (k m : Fin Ds.length → ℕ) (x : X.carrier) :
    towerDiv Ds X k (towerPow Ds X m x) = towerDiv Ds X (k - m) (towerPow Ds X (m - k) x) := by
  induction Ds generalizing X with
  | nil => rfl
  | cons d Ds ih =>
    have hc : ∀ j, Commute (X.mod.act d.P d.u) (towerE Ds X j) := fun j => hcomm 0 j.succ
    have hc' : ∀ i j, Commute (towerE Ds X i) (towerE Ds X j) := fun i j => hcomm i.succ j.succ
    rw [towerDiv_cons, towerDiv_cons, towerPow_cons, towerPow_cons, mul_apply_eq_comp, mul_apply_eq_comp,
      twistStepDiv_pow, ← mul_apply_eq_comp, (commute_pow_towerPow Ds X hc _ _).eq, mul_apply_eq_comp,
      ← towerPow_twistStepDiv d Ds X hc, ih (twistStep d X) (fun i j => commute_towerE_twistStep d Ds X (hc' i j)),
      towerPow_twistStepDiv d Ds X hc, ← mul_apply_eq_comp, ← (commute_pow_towerPow Ds X hc _ _).eq,
      mul_apply_eq_comp]
    rfl

/-- The product of the powers of the elements of a list, if one exponent is one and the others are zero. -/
private theorem prod_ofFn_pow_single {M : Type*} [Monoid M] : ∀ {r : ℕ} (f : Fin r → M) (j : Fin r),
    (List.ofFn fun i => f i ^ (Pi.single j 1 : Fin r → ℕ) i).prod = f j
  | 0, _, j => j.elim0
  | r + 1, f, j => by
    rw [List.ofFn_succ, List.prod_cons]
    induction j using Fin.cases with
    | zero =>
      rw [Pi.single_eq_same, pow_one, List.prod_eq_one fun x hx => ?_, mul_one]
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      rw [Pi.single_eq_of_ne (Fin.succ_ne_zero i), pow_zero]
    | succ j =>
      rw [Pi.single_eq_of_ne (Fin.succ_ne_zero j).symm, pow_zero, one_mul, ← prod_ofFn_pow_single (fun i => f i.succ) j]
      simp only [Pi.single_apply, Fin.succ_inj]

/-- **The monomial with a single exponent** is the operator of the datum. -/
theorem towerPow_single (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V) (j : Fin Ds.length) :
    towerPow Ds X (Pi.single j 1) = towerE Ds X j := prod_ofFn_pow_single _ j

/-- The iterated commutator with a single exponent is the commutator with the operator of the datum. -/
theorem towerAd_single (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V) (j : Fin Ds.length) :
    towerAd Ds X (Pi.single j 1) = adOp (towerE Ds X j) := prod_ofFn_pow_single _ j

/-- **Monomials in the numerator with comparable exponents**: `e^{-k} (e^m x)` is `e^{-(k-m)} x` if `m_j < k_j` for
all `j`, and zero otherwise, if the operators of the data commute. -/
theorem towerDiv_towerPow_eq_ite (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V)
    (hcomm : ∀ i j, Commute (towerE Ds X i) (towerE Ds X j)) (k m : Fin Ds.length → ℕ) (x : X.carrier) :
    towerDiv Ds X k (towerPow Ds X m x) = if ∀ j, m j < k j then towerDiv Ds X (k - m) x else 0 := by
  rw [towerDiv_towerPow Ds X hcomm]
  split_ifs with h
  · rw [show m - k = 0 from funext fun j => Nat.sub_eq_zero_of_le (h j).le, towerPow_zero, one_apply_eq_self]
  · obtain ⟨j, hj⟩ := not_forall.mp h
    exact towerDiv_eq_zero Ds X ⟨j, Nat.sub_eq_zero_of_le (not_lt.mp hj)⟩ _

/-- **The monomials `e^k x`, `k ≠ 0`, vanish in the first piece of the tower**: if the operators `e_j` of the data
commute on `X`, then `e^{-(1,…,1)} (e^k x) = 0` for every `k ≠ 0`, because `[e x/e] = [x/1] = 0`. -/
theorem towerDiv_one_towerPow_eq_zero (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V)
    (hcomm : ∀ i j, Commute (towerE Ds X i) (towerE Ds X j)) (k : Fin Ds.length → ℕ) (hk : k ≠ 0) (x : X.carrier) :
    towerDiv Ds X 1 (towerPow Ds X k x) = 0 := by
  rw [towerDiv_towerPow_eq_ite Ds X hcomm, ite_eq_right fun h => hk (funext fun j => Nat.lt_one_iff.mp (h j))]

/-- **The operator `e_j` cancels one denominator `e_j`**: `e^{-(k + δ_j)} (e_j x) = e^{-k} x`, when the operators of
the data commute. -/
theorem towerDiv_add_single_towerE (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V)
    (hcomm : ∀ i j, Commute (towerE Ds X i) (towerE Ds X j)) (k : Fin Ds.length → ℕ) (j : Fin Ds.length)
    (x : X.carrier) : towerDiv Ds X (k + Pi.single j 1) (towerE Ds X j x) = towerDiv Ds X k x := by
  rw [← towerPow_single Ds X j, towerDiv_towerPow Ds X hcomm,
    show k + Pi.single j 1 - Pi.single j 1 = k from funext fun _ => Nat.add_sub_cancel _ _,
    show Pi.single j 1 - (k + Pi.single j 1) = 0 from funext fun _ => Nat.sub_eq_zero_of_le (Nat.le_add_left _ _),
    towerPow_zero, one_apply_eq_self]

/-- **A vector `e^{-k} (e_j x)` with `k_j = 1` is zero**, if the operators `e_i` commute. -/
theorem towerDiv_towerE (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V)
    (hcomm : ∀ i j, Commute (towerE Ds X i) (towerE Ds X j)) (k : Fin Ds.length → ℕ) (x : X.carrier)
    (j : Fin Ds.length) (hj : k j = 1) : towerDiv Ds X k (towerE Ds X j x) = 0 := by
  rw [← towerPow_single Ds X j, towerDiv_towerPow Ds X hcomm]
  exact towerDiv_eq_zero Ds X ⟨j, by rw [Pi.sub_apply, hj, Pi.single_eq_same]⟩ _

/-! ### The Ore formula -/

omit [Algebra ℚ K] in
/-- The operators of an algebra of operators stay in it under the adjoint actions of its elements. -/
theorem adOp_pow_mem {M : Type*} [AddCommGroup M] [Module K M] (A : Subalgebra K (Module.End K M))
    {a y : Module.End K M} (ha : a ∈ A) (hy : y ∈ A) (n : ℕ) : (adOp a ^ n) y ∈ A := by
  induction n with
  | zero => rwa [pow_zero, one_apply_eq_self]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, adOp_apply]
    exact A.sub_mem (A.mul_mem ha ih) (A.mul_mem ih ha)

omit [Algebra ℚ K] in
/-- The adjoint actions of two commuting operators commute. -/
theorem commute_adOp {M : Type*} [AddCommGroup M] [Module K M] {a b : Module.End K M} (h : Commute a b) :
    Commute (adOp a) (adOp b) := LinearMap.ext fun T => by
  have h1 : a * (b * T) = b * (a * T) := by rw [← mul_assoc, h.eq, mul_assoc]
  have h2 : T * (b * a) = T * (a * b) := by rw [h.eq]
  simp only [mul_apply_eq_comp, adOp_apply, mul_sub, sub_mul, mul_assoc, h1, h2]
  abel

/-- **The adjoint actions of the extensions on the first step of a tower** are the extensions of the adjoint
actions. -/
theorem adOp_pow_twistStepAct (d : TwistDatum K V) (X : BundledSignedModule.{w} K V)
    (a y : adNil (X.mod.act d.P d.u)) (n : ℕ) :
    (adOp (twistStepAct d X a) ^ n) (twistStepAct d X y) =
      twistStepAct d X ⟨(adOp (a : Module.End K X.carrier) ^ n) y, adOp_pow_mem _ a.2 y.2 n⟩ := by
  induction n with
  | zero => rw [pow_zero, one_apply_eq_self]; rfl
  | succ n ih =>
    rw [pow_succ' (adOp (twistStepAct d X a)) n, mul_apply_eq_comp, ih, adOp_apply, ← map_mul, ← map_mul,
      ← map_sub]
    congr 1
    apply Subtype.ext
    change (a : Module.End K X.carrier) * (adOp (a : Module.End K X.carrier) ^ n) y -
      (adOp (a : Module.End K X.carrier) ^ n) y * a = (adOp (a : Module.End K X.carrier) ^ (n + 1)) y
    rw [pow_succ' (adOp (a : Module.End K X.carrier)) n, mul_apply_eq_comp, adOp_apply]

/-- The iterated adjoint action of a list with a first datum `d`. -/
theorem towerAd_cons (d : TwistDatum K V) (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V)
    (I : Fin (d :: Ds).length → ℕ) :
    towerAd (d :: Ds) X I = adOp (X.mod.act d.P d.u) ^ I ⟨0, Nat.succ_pos _⟩ * towerAd Ds X fun j => I j.succ := by
  show (List.ofFn (n := Ds.length + 1) fun j => adOp (towerE (d :: Ds) X j) ^ I j).prod = _
  rw [List.ofFn_succ, List.prod_cons]
  rfl

/-- The iterated adjoint actions of the operators of the data stay in an algebra that contains these operators. -/
theorem towerAd_mem (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V)
    (A : Subalgebra K (Module.End K X.carrier)) (hA : ∀ j, towerE Ds X j ∈ A) (I : Fin Ds.length → ℕ)
    {z : Module.End K X.carrier} (hz : z ∈ A) : towerAd Ds X I z ∈ A := by
  induction Ds with
  | nil => exact hz
  | cons d Ds ih =>
    rw [towerAd_cons, mul_apply_eq_comp]
    exact adOp_pow_mem A (hA ⟨0, Nat.succ_pos _⟩) (ih (fun j => hA j.succ) _) _

/-- **The iterated adjoint actions on the first step of a tower** are the extensions of those on `X`. -/
theorem towerAd_twistStep (d : TwistDatum K V) (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V)
    (I : Fin Ds.length → ℕ) (y : adNil (X.mod.act d.P d.u)) :
    towerAd Ds (twistStep d X) I (twistStepAct d X y) = twistStepAct d X ⟨towerAd Ds X I y,
      towerAd_mem Ds X _ (fun _ => act_mem_adNil X.mod d.even d.P d.nil _ _) I y.2⟩ := by
  induction Ds with
  | nil =>
    show (1 : Module.End K (Module.End K (twistStep d X).carrier)) (twistStepAct d X y) = _
    rw [one_apply_eq_self]
    rfl
  | cons d' Ds ih =>
    rw [towerAd_cons d' Ds (twistStep d X) I, mul_apply_eq_comp, ih, twistStep_act, adOp_pow_twistStepAct]
    congr 1
    apply Subtype.ext
    change (adOp (X.mod.act d'.P d'.u) ^ I ⟨0, Nat.succ_pos _⟩) (towerAd Ds X (fun j => I j.succ) y) =
      towerAd (d' :: Ds) X I y
    rw [towerAd_cons d' Ds X I, mul_apply_eq_comp]

/-- **The iterated adjoint actions vanish outside a box**: for an operator `z` on which every `ad e_j` is locally
nilpotent, `towerAd I z = 0` as soon as one exponent `I j` is at least some `N`. -/
theorem exists_towerAd_eq_zero (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V)
    (z : Module.End K X.carrier) (hz : ∀ j, z ∈ adNil (towerE Ds X j))
    (hE : ∀ i j, towerE Ds X i ∈ adNil (towerE Ds X j)) :
    ∃ N : ℕ, ∀ I : Fin Ds.length → ℕ, (∃ j, N ≤ I j) → towerAd Ds X I z = 0 := by
  induction Ds with
  | nil => exact ⟨0, fun _ ⟨j, _⟩ => j.elim0⟩
  | cons d Ds ih =>
    obtain ⟨N₁, hN₁⟩ := ih (fun j => hz j.succ) (fun i j => hE i.succ j.succ)
    -- the operators `towerAd I' z` of the box `I' < N₁` lie in `adNil e`, `e` the operator of `d`; the bound is the
    -- largest of their nilpotency orders
    have hmem : ∀ I', towerAd Ds X I' z ∈ adNil (X.mod.act d.P d.u) := fun I' =>
      towerAd_mem Ds X _ (fun j => hE j.succ ⟨0, Nat.succ_pos _⟩) I' (hz ⟨0, Nat.succ_pos _⟩)
    set N₂ := (Fintype.piFinset fun _ : Fin Ds.length => Finset.range N₁).sup fun I' =>
      nilOrd (⟨_, hmem I'⟩ : adNil (X.mod.act d.P d.u))
    refine ⟨max N₁ N₂, fun I ⟨j, hj⟩ => ?_⟩
    rw [towerAd_cons, mul_apply_eq_comp]
    by_cases h : ∃ j' : Fin Ds.length, N₁ ≤ I j'.succ
    · rw [hN₁ _ h, map_zero]
    · simp only [not_exists, not_le] at h
      have hI : (fun j => I j.succ) ∈ Fintype.piFinset fun _ : Fin Ds.length => Finset.range N₁ :=
        Fintype.mem_piFinset.mpr fun j => Finset.mem_range.mpr (h j)
      -- the large exponent is the first one
      have h0 : max N₁ N₂ ≤ I ⟨0, Nat.succ_pos _⟩ := by
        obtain ⟨_ | j', hj'⟩ := j
        · exact hj
        · exact absurd (h ⟨j', Nat.lt_of_succ_lt_succ hj'⟩) (not_lt.mpr ((le_max_left _ _).trans hj))
      exact adOp_pow_eq_zero_of_le (adOp_pow_nilOrd _ ⟨_, hmem _⟩)
        ((Finset.le_sup (f := fun I' => nilOrd (⟨_, hmem I'⟩ : adNil (X.mod.act d.P d.u))) hI).trans
          ((le_max_right _ _).trans h0))

/-- A sum over the tuples of a box with one more coordinate, as an iterated sum. -/
theorem sum_piFinset_succ {M : Type*} [AddCommMonoid M] (r N : ℕ) (F : (Fin (r + 1) → ℕ) → M) :
    ∑ I ∈ Fintype.piFinset (fun _ : Fin (r + 1) => Finset.range N), F I =
      ∑ i ∈ Finset.range N, ∑ I' ∈ Fintype.piFinset (fun _ : Fin r => Finset.range N), F (Fin.cons i I') := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun I => (I 0, Fin.tail I)) (fun p => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro I hI
    rw [Fintype.mem_piFinset] at hI
    exact Finset.mem_product.mpr ⟨hI 0, Fintype.mem_piFinset.mpr fun j => hI j.succ⟩
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    refine Fintype.mem_piFinset.mpr fun j => ?_
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa using h1
    · simpa using Fintype.mem_piFinset.mp h2 j
  · intro I _
    exact Fin.cons_self_tail I
  · intro p _
    simp
  · intro I _
    rw [Fin.cons_self_tail]

/-- **The Ore formula along the tower, summed over a box.** If the iterated adjoint actions of `a₍ₙ₎` vanish as
soon as one exponent is at least `N`, then
`a₍ₙ₎ (e^{-k} x) = ∑_{I_j < N} ∏_j C(k_j + I_j - 1, I_j) e^{-k-I} ((ad e)^I a₍ₙ₎)(x)`. -/
theorem twistTower_act_towerDiv_of_box (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V) (n : ℤ)
    (a : V) (N : ℕ) (hN : ∀ I : Fin Ds.length → ℕ, (∃ j, N ≤ I j) → towerAd Ds X I (X.mod.act n a) = 0)
    (k : Fin Ds.length → ℕ) (x : X.carrier) :
    (twistTower Ds X).mod.act n a (towerDiv Ds X k x) =
      ∑ I ∈ Fintype.piFinset fun _ => Finset.range N, ((∏ j, (k j + I j - 1).choose (I j) : ℕ) : K) •
        towerDiv Ds X (k + I) ((towerAd Ds X I (X.mod.act n a)) x) := by
  induction Ds generalizing X with
  | nil =>
    show X.mod.act n a x = ∑ I ∈ Fintype.piFinset fun _ : Fin 0 => Finset.range N,
      ((∏ j : Fin 0, (k j + I j - 1).choose (I j) : ℕ) : K) • (towerAd [] X I (X.mod.act n a)) x
    rw [Fintype.piFinset_of_isEmpty, Finset.univ_unique, Finset.sum_singleton, Fin.prod_univ_zero, Nat.cast_one,
      one_smul]
    rfl
  | cons d Ds ih =>
    -- the hypothesis on the box for the rest of the tower over the first step
    have hN' : ∀ I' : Fin Ds.length → ℕ, (∃ j, N ≤ I' j) →
        towerAd Ds (twistStep d X) I' ((twistStep d X).mod.act n a) = 0 := fun I' ⟨j, hj⟩ => by
      have h : towerAd Ds X I' (X.mod.act n a) = 0 := by
        have := hN (Fin.cons 0 I') ⟨j.succ, hj⟩
        rw [towerAd_cons, mul_apply_eq_comp] at this
        exact this
      rw [twistStep_act, towerAd_twistStep, ← map_zero (twistStepAct d X)]
      congr 1
      exact Subtype.ext h
    -- the Ore formula of the first step for the iterated adjoint actions of the rest of the tower
    have h2 : ∀ I' : Fin Ds.length → ℕ, towerAd Ds (twistStep d X) I' ((twistStep d X).mod.act n a)
        (twistStepDiv d X (k ⟨0, Nat.succ_pos _⟩) x) = ∑ i ∈ Finset.range N,
          ((k ⟨0, Nat.succ_pos _⟩ + i - 1).choose i : K) • twistStepDiv d X (k ⟨0, Nat.succ_pos _⟩ + i)
            (towerAd (d :: Ds) X (Fin.cons i I') (X.mod.act n a) x) := fun I' => by
      have hZ : (adOp (X.mod.act d.P d.u) ^ N) (towerAd Ds X I' (X.mod.act n a)) = 0 := by
        have := hN (Fin.cons N I') ⟨⟨0, Nat.succ_pos _⟩, le_rfl⟩
        rw [towerAd_cons, mul_apply_eq_comp] at this
        exact this
      rw [twistStep_act, towerAd_twistStep]
      refine (twistStepAct_twistStepDiv d X _ hZ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [towerAd_cons d Ds X (Fin.cons i I'), mul_apply_eq_comp]
      rfl
    -- the coefficients
    have h3 : ∀ (i : ℕ) (I' : Fin Ds.length → ℕ), ((∏ j : Fin (Ds.length + 1),
        (k j + (Fin.cons i I' : Fin (Ds.length + 1) → ℕ) j - 1).choose
          ((Fin.cons i I' : Fin (Ds.length + 1) → ℕ) j) : ℕ) : K) =
        ((∏ j : Fin Ds.length, (k j.succ + I' j - 1).choose (I' j) : ℕ) : K) *
          ((k ⟨0, Nat.succ_pos _⟩ + i - 1).choose i : K) := fun i I' => by
      rw [Fin.prod_univ_succ, Nat.cast_mul, mul_comm]
      rfl
    -- both sides as sums over the rest of the tower: the left side by the Ore formula of the rest of the tower,
    -- the right side by splitting off the first exponent
    change (twistTower Ds (twistStep d X)).mod.act n a
      (towerDiv Ds (twistStep d X) (fun j => k j.succ) (twistStepDiv d X (k ⟨0, Nat.succ_pos _⟩) x)) =
      ∑ I ∈ Fintype.piFinset fun _ : Fin (Ds.length + 1) => Finset.range N,
        ((∏ j : Fin (Ds.length + 1), (k j + I j - 1).choose (I j) : ℕ) : K) •
          towerDiv Ds (twistStep d X) (fun j => (k + I) j.succ)
            (twistStepDiv d X ((k + I) ⟨0, Nat.succ_pos _⟩) (towerAd (d :: Ds) X I (X.mod.act n a) x))
    rw [ih (twistStep d X) hN' (fun j => k j.succ) (twistStepDiv d X (k ⟨0, Nat.succ_pos _⟩) x),
      sum_piFinset_succ Ds.length N, Finset.sum_comm]
    refine Finset.sum_congr rfl fun I' _ => ?_
    rw [h2 I', ← towerDivLin_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_smul, towerDivLin_apply, h3 i I']
    rfl

/-- **The Ore formula along the tower.** A mode `a₍ₙ₎` maps the vector `e^{-k} x` to a finite combination of the
vectors `e^{-k-I} ((ad e)^I a₍ₙ₎)(x)`, with the coefficients `∏_j C(k_j + I_j - 1, I_j)`. -/
theorem twistTower_act_towerDiv (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V) (n : ℤ) (a : V)
    (k : Fin Ds.length → ℕ) (x : X.carrier) : ∃ N : ℕ, (twistTower Ds X).mod.act n a (towerDiv Ds X k x) =
      ∑ I ∈ Fintype.piFinset fun _ => Finset.range N, (∏ j, (k j + I j - 1).choose (I j)) •
        towerDiv Ds X (k + I) ((towerAd Ds X I (X.mod.act n a)) x) := by
  -- all modes lie in `adNil e_j` for every datum, so the iterated adjoint actions vanish outside a box
  obtain ⟨N, hN⟩ := exists_towerAd_eq_zero Ds X (X.mod.act n a)
    (fun j => act_mem_adNil X.mod (Ds.get j).even (Ds.get j).P (Ds.get j).nil n a)
    (fun _ j => act_mem_adNil X.mod (Ds.get j).even (Ds.get j).P (Ds.get j).nil _ _)
  exact ⟨N, (twistTower_act_towerDiv_of_box Ds X n a N hN k x).trans
    (Finset.sum_congr rfl fun _ _ => Nat.cast_smul_eq_nsmul K _ _)⟩

/-- Natural numbers with the sum one: one of them is one, and the others are zero. -/
private theorem exists_eq_single_of_sum_eq_one {r : ℕ} {I : Fin r → ℕ} (h : ∑ j, I j = 1) :
    ∃ j, I = Pi.single j 1 := by
  obtain ⟨j, hj⟩ := (Finsupp.sum_eq_one_iff (Finsupp.equivFunOnFinite.symm I)).mp
    ((Finsupp.sum_fintype _ _ fun _ => rfl).trans h)
  exact ⟨j, (congrArg DFunLike.coe hj).trans (Finsupp.single_eq_pi_single j 1)⟩

/-- **The iterated commutators of an operator with vanishing double commutators** vanish as soon as the sum of the
exponents is at least two. -/
theorem towerAd_apply_eq_zero (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V)
    {A : Module.End K X.carrier} (h : ∀ i j, adOp (towerE Ds X i) (adOp (towerE Ds X j) A) = 0)
    (I : Fin Ds.length → ℕ) (hI : 2 ≤ ∑ j, I j) : towerAd Ds X I A = 0 := by
  induction Ds with
  | nil => exact absurd hI (by simp)
  | cons d Ds ih =>
    have hs : ∑ j, I j = I ⟨0, Nat.succ_pos _⟩ + ∑ j : Fin Ds.length, I j.succ :=
      Fin.sum_univ_succ (n := Ds.length) _
    rw [towerAd_cons, mul_apply_eq_comp]
    rcases lt_trichotomy (∑ j : Fin Ds.length, I j.succ) 1 with h0 | h1 | h2
    · obtain ⟨m, hm⟩ : ∃ m, I ⟨0, Nat.succ_pos _⟩ = m + 2 := Nat.exists_eq_add_of_le' (by omega)
      rw [show (fun j : Fin Ds.length => I j.succ) = 0 from funext fun j =>
        Finset.sum_eq_zero_iff.mp (Nat.lt_one_iff.mp h0) j (Finset.mem_univ j), towerAd_zero, hm, pow_add, pow_two,
        mul_apply_eq_comp, mul_apply_eq_comp]
      exact (congrArg _ (h ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩)).trans (map_zero _)
    · obtain ⟨j, hj⟩ := exists_eq_single_of_sum_eq_one h1
      obtain ⟨m, hm⟩ : ∃ m, I ⟨0, Nat.succ_pos _⟩ = m + 1 := Nat.exists_eq_add_of_le' (by omega)
      rw [hj, towerAd_single, hm, pow_succ, mul_apply_eq_comp]
      exact (congrArg _ (h ⟨0, Nat.succ_pos _⟩ j.succ)).trans (map_zero _)
    · rw [ih (fun i j => h i.succ j.succ) _ h2, map_zero]

/-- **The Ore formula along the tower, to the first order.** If the double commutators `[e_i, [e_j, a₍ₙ₎]]` vanish on
`X`, then `a₍ₙ₎ (e^{-k} x) = e^{-k} (a₍ₙ₎ x) + ∑_j k_j e^{-(k + δ_j)} ([e_j, a₍ₙ₎] x)`. -/
theorem twistTower_act_towerDiv_of_adOp (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V) (n : ℤ)
    (a : V) (h : ∀ i j, adOp (towerE Ds X i) (adOp (towerE Ds X j) (X.mod.act n a)) = 0) (k : Fin Ds.length → ℕ)
    (x : X.carrier) : (twistTower Ds X).mod.act n a (towerDiv Ds X k x) = towerDiv Ds X k (X.mod.act n a x) +
      ∑ j, (k j : K) • towerDiv Ds X (k + Pi.single j 1) (adOp (towerE Ds X j) (X.mod.act n a) x) := by
  rw [twistTower_act_towerDiv_of_box Ds X n a 2 (fun I ⟨j, hj⟩ => towerAd_apply_eq_zero Ds X h I
    (hj.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)))) k x]
  -- only the exponents `0` and `δ_j` contribute
  let e : Option (Fin Ds.length) → Fin Ds.length → ℕ := fun o => o.elim 0 fun j => Pi.single j 1
  have he : ∀ o, ∑ j, e o j = if o = none then 0 else 1 := fun o => by cases o <;> simp [e]
  refine (Finset.sum_of_injOn (s := Finset.univ) (f := fun o => _) e (fun o _ o' _ hoo => ?_) (fun o _ => ?_)
    (fun I hI hIe => ?_) fun _ _ => rfl).symm.trans ?_
  · cases o with
    | none => cases o' with
      | none => rfl
      | some j => simpa [e] using congrFun hoo j
    | some i => cases o' with
      | none => simpa [e] using congrFun hoo i
      | some j => simpa [e, Pi.single_apply] using congrFun hoo i
  · refine Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_)
    have := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i) (f := e o)
    have := he o
    split_ifs at this <;> omega
  · rw [towerAd_apply_eq_zero Ds X h I ?_, LinearMap.zero_apply, towerDiv_zero_right, smul_zero]
    by_contra hlt
    rcases Nat.lt_or_ge (∑ j, I j) 1 with h0 | h1
    · exact hIe ⟨none, by simp, (funext fun j =>
        Finset.sum_eq_zero_iff.mp (Nat.lt_one_iff.mp h0) j (Finset.mem_univ j)).symm⟩
    · obtain ⟨j, hj⟩ := exists_eq_single_of_sum_eq_one (I := I) (by omega)
      exact hIe ⟨some j, by simp, hj.symm⟩
  · rw [Fintype.sum_option]
    refine congrArg₂ (· + ·) (by simp [e, towerAd_zero]) (Finset.sum_congr rfl fun j _ => ?_)
    change _ • towerDiv Ds X (k + Pi.single j 1) (towerAd Ds X (Pi.single j 1) _ _) = _
    rw [towerAd_single, Finset.prod_eq_single j (fun i _ hij => by simp [e, Pi.single_eq_of_ne hij])
      (fun h => absurd (Finset.mem_univ j) h)]
    simp [e]

/-- **An operator that commutes with the operators `e_j` acts on the numerators** of the vectors of a tower: if the
mode `a₍ₙ₎` commutes with all `e_j` on `X`, then `a₍ₙ₎ (e^{-k} x) = e^{-k} (a₍ₙ₎ x)`. -/
theorem twistTower_act_towerDiv_of_commute (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V) {n : ℤ}
    {a : V} (hc : ∀ j, Commute (towerE Ds X j) (X.mod.act n a)) (k : Fin Ds.length → ℕ) (x : X.carrier) :
    (twistTower Ds X).mod.act n a (towerDiv Ds X k x) = towerDiv Ds X k (X.mod.act n a x) := by
  have h : ∀ j, adOp (towerE Ds X j) (X.mod.act n a) = 0 := fun j => by rw [adOp_apply, (hc j).eq, sub_self]
  rw [twistTower_act_towerDiv_of_adOp Ds X n a (fun i j => by rw [h, map_zero])]
  simp only [h, LinearMap.zero_apply, towerDiv_zero_right, smul_zero, Finset.sum_const_zero, add_zero]

/-- **A mode with scalar commutators with the operators `e_j`**: if `[a₍ₙ₎, e_j] = c_j` on `X` for all `j`, then
`a₍ₙ₎ (e^{-k} x) = e^{-k} (a₍ₙ₎ x) - ∑_j k_j c_j e^{-k-δ_j} x` on the tower. -/
theorem twistTower_act_towerDiv_of_comm_central (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V)
    {n : ℤ} {a : V} (c : Fin Ds.length → K)
    (hc : ∀ j, X.mod.act n a * towerE Ds X j = towerE Ds X j * X.mod.act n a + c j • 1)
    (k : Fin Ds.length → ℕ) (x : X.carrier) : (twistTower Ds X).mod.act n a (towerDiv Ds X k x) =
      towerDiv Ds X k (X.mod.act n a x) - ∑ j, ((k j : K) * c j) • towerDiv Ds X (k + Pi.single j 1) x := by
  have h : ∀ j, adOp (towerE Ds X j) (X.mod.act n a) = (-c j) • 1 := fun j => by
    rw [adOp_apply, hc j, sub_add_cancel_left, neg_smul]
  rw [twistTower_act_towerDiv_of_adOp Ds X n a (fun i j => by
    rw [h, map_smul, adOp_apply, mul_one, one_mul, sub_self, smul_zero]), sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [h, LinearMap.smul_apply, one_apply_eq_self, towerDiv_smul, smul_smul, mul_neg, neg_smul]

end VertexAlgebraTools.ModeLocalization
