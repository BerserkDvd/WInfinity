module

public import W1Infinity.BRST.Twisting.Free
public import W1Infinity.BRST.Twisting.Operators

/-!
# Towers of twists

Let `V` be a vertex superalgebra. A twist datum is an even ad-nilpotent vector `u ∈ V` with an integer `P`
(`TwistDatum`). For a module `X` with a sign operator (`BundledSignedModule`) one step of the tower is the twisted
module `T_e(X)`, `e = u₍P₎` (`twistStep`), with the sign operator `σ.twist`. The tower of a list of data is the
iterated twist (`twistTower`); for the empty list it is `X` itself.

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
* `twistTower_act_towerDiv`: **the Ore formula along the tower**: the modes act on the vectors `e^{-k} x` by finite
  combinations of the vectors `e^{-k-I} ((ad e)^I a₍ₙ₎) x`. The iterated commutators `(ad e)^I a₍ₙ₎` vanish outside
  a box `I_j < N` (`exists_towerAd_eq_zero`), and the formula holds for the sum over every such box
  (`twistTower_act_towerDiv_of_box`).

*Proof.* Every statement is proved by induction on the list, the first datum `d` with the operator `e = e_d` being
split off: the tower of `d :: Ds` over `X` is the tower of `Ds` over `T_e(X)`. For `towerOp_towerDiv` the step is
`twAct_twDiv_of_comm_smul`. For the bases: the vectors `e^{k₀} e'^{k'} (b i)` form a basis of `X`, so `X` is free over
`K[e]` on the vectors `e'^{k'} (b i)` of the other data, and `T_e(X)` has the basis `[e'^{k'} (b i)/e^{k₀+1}]`
(`linearIndependent_twDiv_of_free`, `span_twDiv_of_free`). The other operators commute with `e`, so their extensions act
on the numerators (`towerPow_twistStepDiv`): `T_e(X)` is again free over the polynomials in the extended operators
`e'`, which commute, on the classes `[b i/e^{k₀+1}]`, and the induction hypothesis applies. For the Ore formula: the
extension is a ring homomorphism, so the iterated commutators with the extended operators are the extensions of the
iterated commutators (`towerAd_twistStep`); then the Ore formula of the first step (`twistStepAct_twistStepDiv`) is
applied to every term of the formula for the rest of the tower. The box exists because every mode lies in `adNil e_j`
for every `j` (`act_mem_adNil`), and the iterated commutators stay there (`towerAd_mem`).
-/

@[expose] public section

noncomputable section

universe w

namespace W1Infinity.BRST.Twisting

open W1Infinity.VOA VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact
open W1Infinity.BRST.Cohomology (VertexSuperModule ModuleSign)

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

/-- **One step of the tower**: the twisted module `T_e(X)` for `e = u₍P₎`, with the extended sign operator. -/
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

end W1Infinity.BRST.Twisting
