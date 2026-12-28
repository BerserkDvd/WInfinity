module

public import W1Infinity.BaseChange
public import W1Infinity.Boxes.VacuumBasis
public import W1Infinity.Yangian.ModuleBaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.Algebra.Polynomial.AlgebraMap

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Roots

/-!
# A homogeneous box basis over a family of levels

Let `K` be a field that contains `ℚ`, and let `ε₁`, `ε₂` be linearly independent over `ℚ`. Extend the basis at level
zero to a commutative `K`-algebra `S` and transport it to a level `χ : S`. For every `K`-point of `S` the resulting
vectors specialize to the prescribed box states at the corresponding level.

The proof uses the raising modes to identify the states after specialization. Only the
initial and final modules need to be over a field. In particular the basis at level `X`
is defined over `K[X]` without inverting any polynomials in the level.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open W1Infinity.VOA VertexSuperAlgebra
open Polynomial

attribute [local instance] VertexModule.adjoint

private theorem specialize_raising {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    {ε₁ ε₂ ψ : R} {a b χ : S} (g : R →+* S) (ha : g ε₁ = a) (hb : g ε₂ = b) (hχ : g ψ = χ)
    (j : ℕ) (v : W1Inf R ε₁ ε₂ ψ) :
    map g ha hb hχ (yangianE ε₁ ε₂ ψ _ j v) = yangianE a b χ _ j (map g ha hb hχ v) := by
  subst a b χ
  exact map_yangianE_of_isHomOver g ε₁ ε₂ ψ _ (map_isVertexHom g rfl rfl rfl).map_prod j v

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ : K} (hε : LinearIndependent ℚ ![ε₁, ε₂])

include hε

/-- A single homogeneous basis at level `χ` specializes at every `K`-point to the
normalized box basis, including points where the vacuum module becomes reducible. -/
theorem exists_boxBasis_over {S : Type*} [CommRing S] [Algebra ℚ S] [Algebra K S] (χ : S) :
    ∃ B : Module.Basis PlanePartition S (W1Inf S (algebraMap K S ε₁) (algebraMap K S ε₂) χ),
      B ∅ = vac (𝕜 := S) ∧
      (∀ π, B π ∈ wt S _ _ χ π.size) ∧
      ∀ (g : S →ₐ[K] K) (a : K) (ha : g χ = a) π,
        map g.toRingHom (g.commutes ε₁) (g.commutes ε₂) ha (B π) = boxState hε a π := by
  let i := algebraMap K S
  obtain ⟨θ, hθ, -, hE, hw⟩ := exists_levelIso (i ε₁) (i ε₂) (i 0) χ
  let B := ((boxBasis hε 0).baseChange S).map ((baseChange S ε₁ ε₂ 0).trans θ)
  have hB (π : PlanePartition) : B π = θ (map i rfl rfl rfl (boxState hε 0 π)) := by
    simp only [B, Module.Basis.map_apply, Module.Basis.baseChange_apply, LinearEquiv.trans_apply,
      boxBasis_apply, baseChange_tmul, one_smul, i]
  refine ⟨B, ?_, ?_, ?_⟩
  · rw [hB, boxState_empty, (map_isVertexHom i rfl rfl rfl).map_vac, hθ]
  · intro π
    rw [hB, ← hw]
    intro m hm
    exact boxState_mem_wt hε 0 π m fun h => hm (by rw [map_coeff, h, map_zero])
  · rintro g _ rfl π
    let f : W1Inf K ε₁ ε₂ 0 →ₗ[K] W1Inf K ε₁ ε₂ (g χ) :=
      { toFun := fun v => map g.toRingHom (g.commutes ε₁) (g.commutes ε₂) rfl
          (θ (map i rfl rfl rfl v))
        map_add' := by intros; simp only [map_add]
        map_smul' := by
          intro c v
          simp only [map_smulₛₗ, RingHom.id_apply]
          change g (algebraMap K S c) • _ = c • _
          rw [g.commutes]
          rfl }
    have hf : f (vac (𝕜 := K)) = vac (𝕜 := K) := by
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk, (map_isVertexHom i rfl rfl rfl).map_vac,
        hθ, (map_isVertexHom g.toRingHom (g.commutes ε₁) (g.commutes ε₂) rfl).map_vac]
    have hfE (j : ℕ) (v : W1Inf K ε₁ ε₂ 0) :
        f (yangianE ε₁ ε₂ 0 _ j v) = yangianE ε₁ ε₂ (g χ) _ j (f v) := by
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk, specialize_raising, hE]
      exact specialize_raising g.toRingHom (g.commutes ε₁) (g.commutes ε₂) rfl j _
    rw [hB]
    exact map_boxState hε hf hfE π

/-- The polynomial family has a basis regular at every level. Evaluation sends its
vectors to the given box states, with no scalar normalization left to choose. -/
theorem exists_polynomial_boxBasis :
    ∃ B : Module.Basis PlanePartition K[X] (W1Inf K[X] (C ε₁) (C ε₂) X),
      B ∅ = vac (𝕜 := K[X]) ∧
      (∀ π, B π ∈ wt K[X] _ _ X π.size) ∧
      ∀ (a : K) π, map (evalRingHom a) (by simp) (by simp) (by simp) (B π) = boxState hε a π := by
  obtain ⟨B, h₀, hw, hg⟩ := exists_boxBasis_over hε (X : K[X])
  refine ⟨B, h₀, hw, fun a π => ?_⟩
  exact hg (aeval a) a (aeval_X a) π

/-- The box basis over the polynomial ring in the level. Its specialization property
determines each vector uniquely, independently of the equivalence used to construct it. -/
def polynomialBoxBasis : Module.Basis PlanePartition K[X] (W1Inf K[X] (C ε₁) (C ε₂) X) :=
  (exists_polynomial_boxBasis hε).choose

/-- The empty partition gives the vacuum over the polynomial ring. -/
theorem polynomialBoxBasis_empty : polynomialBoxBasis hε ∅ = vac (𝕜 := K[X]) :=
  (exists_polynomial_boxBasis hε).choose_spec.1

/-- The basis is homogeneous before evaluation. -/
theorem polynomialBoxBasis_mem_wt (π : PlanePartition) :
    polynomialBoxBasis hε π ∈ wt K[X] (C ε₁) (C ε₂) X π.size :=
  (exists_polynomial_boxBasis hε).choose_spec.2.1 π

/-- Evaluation takes the polynomial basis vector to the chosen box state. -/
theorem eval_polynomialBoxBasis (a : K) (π : PlanePartition) :
    map (evalRingHom a) (by simp) (by simp) (by simp) (polynomialBoxBasis hε π) = boxState hε a π :=
  (exists_polynomial_boxBasis hε).choose_spec.2.2 a π

/-- A polynomial section with these values is necessarily the given box vector. -/
theorem eq_polynomialBoxBasis_of_eval (v : W1Inf K[X] (C ε₁) (C ε₂) X) (π : PlanePartition)
    (hv : ∀ a : K, map (evalRingHom a) (by simp) (by simp) (by simp) v = boxState hε a π) :
    v = polynomialBoxBasis hε π := by
  have _ : CharZero K := algebraRat.charZero K
  apply W1Inf.ext
  apply Finsupp.ext
  intro m
  apply Polynomial.funext
  intro a
  exact congrArg (fun w : W1Inf K ε₁ ε₂ a => w.coeff m)
    ((hv a).trans (eval_polynomialBoxBasis hε a π).symm)

/-- Box coordinates commute with evaluation, even at a reducible level. -/
theorem eval_polynomialBoxBasis_repr (a : K) (v : W1Inf K[X] (C ε₁) (C ε₂) X) (π : PlanePartition) :
    eval a ((polynomialBoxBasis hε).repr v π) =
      (boxBasis hε a).repr (map (evalRingHom a) (by simp) (by simp) (by simp) v) π := by
  have hv : v ∈ Submodule.span K[X] (Set.range (polynomialBoxBasis hε)) := by
    rw [Module.Basis.span_eq]; exact Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨ρ, rfl⟩ := hw
    rw [eval_polynomialBoxBasis, ← boxBasis_apply, Module.Basis.repr_self, Module.Basis.repr_self]
    by_cases h : π = ρ
    · simp [h]
    · rw [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne h, eval_zero]
  | zero => simp
  | add v w _ _ hv hw => simp only [map_add, Finsupp.add_apply, eval_add, hv, hw]
  | smul c v _ hv => simp only [map_smul, map_smulₛₗ, Finsupp.smul_apply, smul_eq_mul, eval_mul,
      hv, coe_evalRingHom]

end W1Infinity.W1Inf
