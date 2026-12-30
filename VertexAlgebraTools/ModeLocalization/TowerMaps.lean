module

public import VertexAlgebraTools.ModeLocalization.TensorProducts

/-!
# Maps of towers of twists

Let `V` and `W` be vertex superalgebras over a field `K` of characteristic zero. Let `u ∈ V` be even and ad-nilpotent.
The twist of a module `X` over `V` at the mode `e = u₍P₎` is the quotient of the localization `X[e⁻¹]` by the image of
`X`. A tower of twists is the iterated twist for a list of pairs `(u, P)` (`twistTower` in
`VertexAlgebraTools.ModeLocalization.Towers`). This file contains maps between towers.

* `towerMap`: **the map of two towers.** Let `X` and `Y` be modules with sign operators over `V` and `W`, let `R` be any
  relation between the vectors of `V` and of `W`, and let `f : X → Y` be a linear map with `f(a₍ₙ₎x) = b₍ₙ₎f(x)` for all
  pairs `(a, b)` of `R` and all integers `n`. If the entries of the two lists correspond, that is, the vectors `u` form
  pairs of `R` and the numbers `P` are equal (`DatumRel`), then `f` induces a linear map of the towers.
* `towerMap_act`, `towerMap_towerDiv`: this map intertwines the modes of all pairs of `R`, and it maps the class of an
  iterated fraction `e^{-k}x` to the class of `e'^{-k}f(x)`, with the modes `e'` of the second list.

*Construction.* The map of towers is defined by induction on the lists, from the map `[x/eᵏ] ↦ [f(x)/e'ᵏ]` of one twist
(`twMap` in `VertexAlgebraTools.ModeLocalization.Fractions`). The kernel and the image of `towerMap` are not studied
here.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.ModeLocalization

open VertexSuperAlgebra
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

/-! ### Operators of one factor of a tensor product -/

section Factors

variable {V M N : Type*} [AddCommGroup V] [Module K V] [VertexSuperAlgebra K V] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] {S : VertexSuperModule K V M} (τ : ModuleSign S)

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

end Factors

end VertexAlgebraTools.ModeLocalization
