module

public import W1Infinity.VertexAlgebra.Submodule

/-!
# Pulling a vertex module back along a semilinear homomorphism

A homomorphism `φ : V →ₛₗ[σ] W` of vertex algebras over different rings makes every
`W`-module a `V`-module. Its scalars act through `σ` and the modes of `a` act by the
modes of `φ a`. Both structures are explicit so a module can be pulled back along
different coefficient maps. No injectivity or flatness hypothesis enters the construction.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.VertexModule

open W1Infinity.VOA VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] {σ : R →+* S}
  {V W M N : Type*} [AddCommGroup V] [Module R V] [VertexAlgebra R V]
  [AddCommGroup W] [Module S W] [VertexAlgebra S W]
  [AddCommGroup M] [Module R M] [VertexModule R V M]
  [AddCommGroup N] [Module S N] [VertexModule S W N]

/-- A semilinear map of modules over a map `φ` of vertex algebras intertwines every mode. -/
def IsHomOver (φ : V →ₛₗ[σ] W) (F : M →ₛₗ[σ] N) : Prop :=
  ∀ (n : ℤ) (a : V) (v : M), F (act (R := R) n a v) = act (R := S) n (φ a) (F v)

variable {φ : V →ₛₗ[σ] W} {F : M →ₛₗ[σ] N}

/-- Regard a semilinear map as linear by restricting scalars on its target. -/
def asLinear (F : M →ₛₗ[σ] N) : letI := Module.compHom N σ
    M →ₗ[R] N :=
  letI := Module.compHom N σ
  { toFun := F
    map_add' := map_add F
    map_smul' := map_smulₛₗ F }

variable (N) in
/-- Pull an action back along a semilinear homomorphism by using the same mode numbers. -/
@[instance_reducible] def pullback (hφ : IsVertexHom φ) : letI := Module.compHom N σ
    VertexModule R V N :=
  letI := Module.compHom N σ
  { act := fun n =>
      { toFun := fun a =>
          { toFun := act (R := S) n (φ a)
            map_add' := map_add _
            map_smul' := fun c x => map_smul (act (R := S) n (φ a)) (σ c) x }
        map_add' := fun x y => by
          ext v
          exact congrArg (fun g : Module.End S N => g v)
            (by rw [map_add, map_add] : act n (φ (x + y)) = act (R := S) n (φ x) + act n (φ y))
        map_smul' := fun c x => by
          ext v
          change act (R := S) n (φ (c • x)) v = σ c • act (R := S) n (φ x) v
          rw [map_smulₛₗ, map_smul, LinearMap.smul_apply] }
    truncation := fun a v => truncation (R := S) (φ a) v
    vac_neg_one := fun v => by
      change act (R := S) (-1) (φ (vac (𝕜 := R))) v = v
      rw [hφ.map_vac, vac_neg_one]
    vac_ne := fun n v hn => by
      change act (R := S) n (φ (vac (𝕜 := R))) v = 0
      rw [hφ.map_vac, vac_ne n v hn]
    borcherds := fun a b v m n k => by
      have h := borcherds (R := S) (φ a) (φ b) v m n k
      have hs (r : R) (x : N) : r • x = σ r • x := rfl
      simp only [hs, map_genChoose, map_intSign, map_intCast, map_mul, map_neg, map_one, map_pow]
      simp only [← hφ.map_prod] at h
      exact h }

/-- The pulled-back mode is the target mode on the image of the state. -/
theorem pullback_act (hφ : IsVertexHom φ) (n : ℤ) (a : V) (x : N) :
    letI := Module.compHom N σ
    (pullback N hφ).act n a x = act (R := S) n (φ a) x := rfl

/-- Semilinear intertwining is ordinary intertwining into the pulled-back module. -/
theorem isHomOver_iff (hφ : IsVertexHom φ) :
    IsHomOver φ F ↔
      letI := Module.compHom N σ
      letI := pullback N hφ
      IsHom R V (asLinear F) := Iff.rfl

/-- Intertwiners compose across two successive changes of coefficients. -/
theorem IsHomOver.comp {T U P : Type*} [CommRing T] [Algebra ℚ T] {τ : S →+* T} {ρ : R →+* T}
    [RingHomCompTriple σ τ ρ] [AddCommGroup U] [Module T U] [VertexAlgebra T U]
    [AddCommGroup P] [Module T P] [VertexModule T U P]
    {χ : W →ₛₗ[τ] U} {G : N →ₛₗ[τ] P} (hG : IsHomOver χ G) (hF : IsHomOver φ F) :
    IsHomOver (χ.comp φ : V →ₛₗ[ρ] U) (G.comp F : M →ₛₗ[ρ] P) := by
  intro n a v
  simp only [LinearMap.comp_apply, hF n a v, hG n (φ a) (F v)]

end W1Infinity.VertexModule
