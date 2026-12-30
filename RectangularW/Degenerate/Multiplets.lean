module

public import RectangularW.Degenerate.Modes

import VertexAlgebraTools.Modules.ModesOfProducts
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The vectors that degenerate fields create from the vacuum

Let `M` be a module of `W_{1+∞}` with matrix coefficients and at least two matrix indices, let `ε₂` be invertible, and
let `D = ε₂⁻¹ P₍₀₎` be the translation operator on `M` (`MatW1Inf.translationOp`), so `[D, a₍ₙ₎] = -n a₍ₙ₋₁₎` for all
vectors `a` of the algebra (`MatW1Inf.translationOp_act`).

A degenerate field `φ⁻(x)`, a line that ends from the left, is a column of fields, on which the currents act by constant
matrices `X^{ab}`. It creates from the vacuum a column of vectors `w_f = φ_f(0)|0⟩`. They satisfy (`IsLeftMultiplet`)

* `J^{ab}_n w = 0` for `n > 0`, and `J^{ab}_0 w = X^{ab} w`;
* `(u₁^{ab})₍₀₎ w = -e D J^{ab}_0 w + ε₁ ∑_h J^{hb}_{-1} J^{ah}_0 w` for `a ≠ b`, where `e` is the mass of the line.

For a degenerate field `φ⁺(x)`, a line that ends from the right, the vectors are a row, and the conditions are
(`IsRightMultiplet`)

* `J^{ab}_n w = 0` for `n > 0`, and `J^{ab}_0 w = -w X^{ab}`;
* `(u₁^{ab})₍₀₎ w = e D J^{ab}_0 w + ε₁ ∑_h J^{ah}_{-1} J^{hb}_0 w` for `a ≠ b`.

The last equation is a linear relation between vectors at level one. For one copy of the currents, where `u₁ = 0`, it
is a consequence of the formula for `D` as a square of the currents, the Knizhnik–Zamolodchikov equation.

The conditions make sense for a subspace `F` of `M` that the zero modes `J^{ab}_0` map to itself (`IsLeftSpace`,
`IsRightSpace`). The span of a multiplet is an example (`IsLeftMultiplet.isLeftSpace`, `IsRightMultiplet.isRightSpace`).

A homomorphism of modules maps multiplets to multiplets (`IsLeftMultiplet.map`, `IsRightMultiplet.map`), and an
injective one reflects them (`IsLeftMultiplet.of_injective`, `IsRightMultiplet.of_injective`).
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I]

namespace MatW1Inf

section Translation

variable (ε₁ : R) (ε₂ : Rˣ) (ε₃ c : R) (M : Type*) [AddCommGroup M] [Module R M]
  [VertexModule R (MatW1Inf I R ε₁ ε₃ c) M]

/-- **The translation operator** `D = ε₂⁻¹ P₍₀₎ = L₋₁` on a module. -/
def translationOp : Module.End R M :=
  ((ε₂⁻¹ : Rˣ) : R) • VertexModule.act (R := R) 0 (preStress (I := I) ε₁ ε₃ c)

variable {ε₁ ε₂ ε₃ c M}

/-- The operator `ε₂D` is `P₍₀₎`. -/
theorem smul_translationOp (x : M) : (ε₂ : R) • translationOp (I := I) ε₁ ε₂ ε₃ c M x =
    VertexModule.act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) x := by
  rw [translationOp, LinearMap.smul_apply, smul_smul, Units.mul_inv, one_smul]

/-- The commutator with the operator `P₍₀₎`: `[P₍₀₎, a₍ₙ₎] = -n ε₂ a₍ₙ₋₁₎`. -/
theorem act_preStress_act (a : MatW1Inf I R ε₁ ε₃ c) (n : ℤ) (x : M) :
    VertexModule.act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) (VertexModule.act (R := R) n a x) =
      VertexModule.act (R := R) n a (VertexModule.act (R := R) 0 (preStress (I := I) ε₁ ε₃ c) x) -
        (n * eps₂ I ε₁ ε₃) • VertexModule.act (R := R) (n - 1) a x := by
  rw [act_zero_act, preStress_prod_zero, map_smul, LinearMap.smul_apply, VertexModule.act_T]
  module

omit [Algebra ℚ R] [DecidableEq I] [Nontrivial I] in
/-- The number `eps₂` is the parameter `ε₂` in the relation `Kε₁ + ε₂ + ε₃ = 0`. -/
theorem eps₂_eq {ε₂ : R} (hε : (Fintype.card I : R) * ε₁ + ε₂ + ε₃ = 0) : eps₂ I ε₁ ε₃ = ε₂ := by
  rw [eps₂]
  linear_combination -hε

/-- **The commutator with translations**: `[D, a₍ₙ₎] = -n a₍ₙ₋₁₎`. -/
theorem translationOp_act (hε : (Fintype.card I : R) * ε₁ + ε₂ + ε₃ = 0) (a : MatW1Inf I R ε₁ ε₃ c) (n : ℤ) (x : M) :
    translationOp (I := I) ε₁ ε₂ ε₃ c M (VertexModule.act (R := R) n a x) =
      VertexModule.act (R := R) n a (translationOp (I := I) ε₁ ε₂ ε₃ c M x) -
        (n : R) • VertexModule.act (R := R) (n - 1) a x := by
  have h1 : ((ε₂⁻¹ : Rˣ) : R) * eps₂ I ε₁ ε₃ = 1 := by rw [eps₂_eq hε, Units.inv_mul]
  rw [translationOp, LinearMap.smul_apply, LinearMap.smul_apply, act_preStress_act, map_smul, smul_sub, smul_smul]
  congr 2
  linear_combination (n : R) * h1

end Translation

end MatW1Inf

open MatW1Inf

section Multiplets

variable {ε₁ : R} {ε₂ : Rˣ} {ε₃ c : R} {M : Type*} [AddCommGroup M] [Module R M]
  [VertexModule R (MatW1Inf I R ε₁ ε₃ c) M]

variable (ε₁ ε₂ ε₃ c) in
/-- **Spaces of vectors that degenerate fields `φ⁻` create.** A subspace `F` with the mass `e`, on which the modes
`J^{ab}_n`, `n > 0`, vanish, which the `J^{ab}_0` map to itself, and with
`(u₁^{ab})₍₀₎ x = -e D J^{ab}_0 x + ε₁ ∑_h J^{hb}_{-1} J^{ah}_0 x` for `x ∈ F` and `a ≠ b`. -/
structure IsLeftSpace (e : R) (F : Submodule R M) : Prop where
  /-- The positive modes of weight one vanish on the space. -/
  positive : ∀ (a b : I) (n : ℤ), 0 < n → ∀ x ∈ F, modeJ ε₁ ε₃ c M a b n x = 0
  /-- The zero modes of weight one map the space to itself. -/
  zeroMode_mem : ∀ (a b : I), ∀ x ∈ F, modeJ ε₁ ε₃ c M a b 0 x ∈ F
  /-- The relation at level one. -/
  null : ∀ a b : I, a ≠ b → ∀ x ∈ F, VertexModule.act (R := R) 0 (gen ε₁ ε₃ c 1 a b) x =
    -(e • translationOp (I := I) ε₁ ε₂ ε₃ c M (modeJ ε₁ ε₃ c M a b 0 x)) +
      ε₁ • ∑ h, modeJ ε₁ ε₃ c M h b (-1) (modeJ ε₁ ε₃ c M a h 0 x)

variable (ε₁ ε₂ ε₃ c) in
/-- **Spaces of vectors that degenerate fields `φ⁺` create.** A subspace `F` with the mass `e`, on which the modes
`J^{ab}_n`, `n > 0`, vanish, which the `J^{ab}_0` map to itself, and with
`(u₁^{ab})₍₀₎ x = e D J^{ab}_0 x + ε₁ ∑_h J^{ah}_{-1} J^{hb}_0 x` for `x ∈ F` and `a ≠ b`. -/
structure IsRightSpace (e : R) (F : Submodule R M) : Prop where
  /-- The positive modes of weight one vanish on the space. -/
  positive : ∀ (a b : I) (n : ℤ), 0 < n → ∀ x ∈ F, modeJ ε₁ ε₃ c M a b n x = 0
  /-- The zero modes of weight one map the space to itself. -/
  zeroMode_mem : ∀ (a b : I), ∀ x ∈ F, modeJ ε₁ ε₃ c M a b 0 x ∈ F
  /-- The relation at level one. -/
  null : ∀ a b : I, a ≠ b → ∀ x ∈ F, VertexModule.act (R := R) 0 (gen ε₁ ε₃ c 1 a b) x =
    e • translationOp (I := I) ε₁ ε₂ ε₃ c M (modeJ ε₁ ε₃ c M a b 0 x) +
      ε₁ • ∑ h, modeJ ε₁ ε₃ c M a h (-1) (modeJ ε₁ ε₃ c M h b 0 x)

variable {F : Type*} [Fintype F]

variable (ε₁ ε₂ ε₃ c) in
/-- **The vectors that a degenerate field `φ⁻` creates from the vacuum**, for a line with the mass `e` and the matrices
`X^{ab}`: a column `w` with the equations at the beginning of the file. -/
structure IsLeftMultiplet (e : R) (X : I → I → Matrix F F R) (w : F → M) : Prop where
  /-- The positive modes of weight one annihilate the vectors. -/
  positive : ∀ (a b : I) (n : ℤ), 0 < n → ∀ f, modeJ ε₁ ε₃ c M a b n (w f) = 0
  /-- The zero modes of weight one act by the matrices `X^{ab}` from the left. -/
  charge : ∀ (a b : I) (f : F), modeJ ε₁ ε₃ c M a b 0 (w f) = ∑ g, X a b f g • w g
  /-- The relation at level one. -/
  null : ∀ a b : I, a ≠ b → ∀ f, VertexModule.act (R := R) 0 (gen ε₁ ε₃ c 1 a b) (w f) =
    -(e • translationOp (I := I) ε₁ ε₂ ε₃ c M (modeJ ε₁ ε₃ c M a b 0 (w f))) +
      ε₁ • ∑ h, modeJ ε₁ ε₃ c M h b (-1) (modeJ ε₁ ε₃ c M a h 0 (w f))

variable (ε₁ ε₂ ε₃ c) in
/-- **The vectors that a degenerate field `φ⁺` creates from the vacuum**, for a line with the mass `e` and the matrices
`X^{ab}`: a row `w` with the equations at the beginning of the file. -/
structure IsRightMultiplet (e : R) (X : I → I → Matrix F F R) (w : F → M) : Prop where
  /-- The positive modes of weight one annihilate the vectors. -/
  positive : ∀ (a b : I) (n : ℤ), 0 < n → ∀ f, modeJ ε₁ ε₃ c M a b n (w f) = 0
  /-- The zero modes of weight one act by the matrices `-X^{ab}` from the right. -/
  charge : ∀ (a b : I) (f : F), modeJ ε₁ ε₃ c M a b 0 (w f) = -∑ g, X a b g f • w g
  /-- The relation at level one. -/
  null : ∀ a b : I, a ≠ b → ∀ f, VertexModule.act (R := R) 0 (gen ε₁ ε₃ c 1 a b) (w f) =
    e • translationOp (I := I) ε₁ ε₂ ε₃ c M (modeJ ε₁ ε₃ c M a b 0 (w f)) +
      ε₁ • ∑ h, modeJ ε₁ ε₃ c M a h (-1) (modeJ ε₁ ε₃ c M h b 0 (w f))

/-- The span of the vectors of `φ⁻` is a space of the same type. -/
theorem IsLeftMultiplet.isLeftSpace {e : R} {X : I → I → Matrix F F R} {w : F → M}
    (h : IsLeftMultiplet ε₁ ε₂ ε₃ c e X w) :
    IsLeftSpace (I := I) ε₁ ε₂ ε₃ c e (Submodule.span R (Set.range w)) where
  positive a b n hn x hx := by
    have h1 : Submodule.span R (Set.range w) ≤ LinearMap.ker (modeJ ε₁ ε₃ c M a b n) := Submodule.span_le.mpr (by
      rintro _ ⟨f, rfl⟩
      exact h.positive a b n hn f)
    exact h1 hx
  zeroMode_mem a b x hx := by
    have h1 : Submodule.span R (Set.range w) ≤ (Submodule.span R (Set.range w)).comap (modeJ ε₁ ε₃ c M a b 0) :=
      Submodule.span_le.mpr (by
        rintro _ ⟨f, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap, h.charge]
        exact sum_mem fun g _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩))
    exact h1 hx
  null a b hab x hx := by
    have h1 : Submodule.span R (Set.range w) ≤ LinearMap.eqLocus (VertexModule.act (R := R) 0 (gen ε₁ ε₃ c 1 a b))
        (-(e • (translationOp (I := I) ε₁ ε₂ ε₃ c M ∘ₗ modeJ ε₁ ε₃ c M a b 0)) +
          ε₁ • ∑ h, modeJ ε₁ ε₃ c M h b (-1) ∘ₗ modeJ ε₁ ε₃ c M a h 0) := Submodule.span_le.mpr (by
      rintro _ ⟨f, rfl⟩
      simpa [LinearMap.sum_apply] using h.null a b hab f)
    simpa [LinearMap.sum_apply] using LinearMap.mem_eqLocus.mp (h1 hx)

/-- The span of the vectors of `φ⁺` is a space of the same type. -/
theorem IsRightMultiplet.isRightSpace {e : R} {X : I → I → Matrix F F R} {w : F → M}
    (h : IsRightMultiplet ε₁ ε₂ ε₃ c e X w) :
    IsRightSpace (I := I) ε₁ ε₂ ε₃ c e (Submodule.span R (Set.range w)) where
  positive a b n hn x hx := by
    have h1 : Submodule.span R (Set.range w) ≤ LinearMap.ker (modeJ ε₁ ε₃ c M a b n) := Submodule.span_le.mpr (by
      rintro _ ⟨f, rfl⟩
      exact h.positive a b n hn f)
    exact h1 hx
  zeroMode_mem a b x hx := by
    have h1 : Submodule.span R (Set.range w) ≤ (Submodule.span R (Set.range w)).comap (modeJ ε₁ ε₃ c M a b 0) :=
      Submodule.span_le.mpr (by
        rintro _ ⟨f, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap, h.charge]
        exact neg_mem (sum_mem fun g _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)))
    exact h1 hx
  null a b hab x hx := by
    have h1 : Submodule.span R (Set.range w) ≤ LinearMap.eqLocus (VertexModule.act (R := R) 0 (gen ε₁ ε₃ c 1 a b))
        (e • (translationOp (I := I) ε₁ ε₂ ε₃ c M ∘ₗ modeJ ε₁ ε₃ c M a b 0) +
          ε₁ • ∑ h, modeJ ε₁ ε₃ c M a h (-1) ∘ₗ modeJ ε₁ ε₃ c M h b 0) := Submodule.span_le.mpr (by
      rintro _ ⟨f, rfl⟩
      simpa [LinearMap.sum_apply] using h.null a b hab f)
    simpa [LinearMap.sum_apply] using LinearMap.mem_eqLocus.mp (h1 hx)

end Multiplets

/-! ### Homomorphisms of modules -/

section Homomorphisms

variable {ε₁ : R} {ε₂ : Rˣ} {ε₃ c e : R} {M M' : Type*} [AddCommGroup M] [Module R M]
  [VertexModule R (MatW1Inf I R ε₁ ε₃ c) M] [AddCommGroup M'] [Module R M']
  [VertexModule R (MatW1Inf I R ε₁ ε₃ c) M'] {F : Type*} [Fintype F] {X : I → I → Matrix F F R}

/-- A family of vectors is a multiplet of `φ⁻` if and only if its span is a space of this type and the zero modes of
weight one act on the family by the given matrices. -/
theorem isLeftMultiplet_iff {w : F → M} : IsLeftMultiplet ε₁ ε₂ ε₃ c e X w ↔
    IsLeftSpace (I := I) ε₁ ε₂ ε₃ c e (Submodule.span R (Set.range w)) ∧
      ∀ (a b : I) (f : F), modeJ ε₁ ε₃ c M a b 0 (w f) = ∑ g, X a b f g • w g :=
  ⟨fun h => ⟨h.isLeftSpace, h.charge⟩, fun h =>
    ⟨fun a b n hn f => h.1.positive a b n hn _ (Submodule.subset_span ⟨f, rfl⟩), h.2,
      fun a b hab f => h.1.null a b hab _ (Submodule.subset_span ⟨f, rfl⟩)⟩⟩

/-- A family of vectors is a multiplet of `φ⁺` if and only if its span is a space of this type and the zero modes of
weight one act on the family by the given matrices. -/
theorem isRightMultiplet_iff {w : F → M} : IsRightMultiplet ε₁ ε₂ ε₃ c e X w ↔
    IsRightSpace (I := I) ε₁ ε₂ ε₃ c e (Submodule.span R (Set.range w)) ∧
      ∀ (a b : I) (f : F), modeJ ε₁ ε₃ c M a b 0 (w f) = -∑ g, X a b g f • w g :=
  ⟨fun h => ⟨h.isRightSpace, h.charge⟩, fun h =>
    ⟨fun a b n hn f => h.1.positive a b n hn _ (Submodule.subset_span ⟨f, rfl⟩), h.2,
      fun a b hab f => h.1.null a b hab _ (Submodule.subset_span ⟨f, rfl⟩)⟩⟩

variable {f : M →ₗ[R] M'} (hf : VertexModule.IsHom R (MatW1Inf I R ε₁ ε₃ c) f)
include hf

/-- A homomorphism of modules commutes with the modes of weight one. -/
private theorem hom_modeJ (a b : I) (n : ℤ) (x : M) :
    f (modeJ ε₁ ε₃ c M a b n x) = modeJ ε₁ ε₃ c M' a b n (f x) := hf _ _ _

/-- A homomorphism of modules commutes with the operator of translation. -/
private theorem hom_translationOp (x : M) :
    f (translationOp (I := I) ε₁ ε₂ ε₃ c M x) = translationOp (I := I) ε₁ ε₂ ε₃ c M' (f x) := by
  rw [translationOp, translationOp, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hf]

/-- The image of a multiplet of `φ⁻` under a homomorphism of modules is a multiplet of the same kind. -/
theorem IsLeftMultiplet.map {w : F → M} (h : IsLeftMultiplet ε₁ ε₂ ε₃ c e X w) :
    IsLeftMultiplet ε₁ ε₂ ε₃ c e X fun g => f (w g) where
  positive a b n hn g := by rw [← hom_modeJ hf, h.positive a b n hn, map_zero]
  charge a b g := by rw [← hom_modeJ hf, h.charge, map_sum]; simp only [map_smul]
  null a b hab g := by
    rw [← hf, h.null a b hab]
    simp only [map_add, map_neg, map_smul, map_sum, hom_modeJ hf, hom_translationOp hf]

/-- The image of a multiplet of `φ⁺` under a homomorphism of modules is a multiplet of the same kind. -/
theorem IsRightMultiplet.map {w : F → M} (h : IsRightMultiplet ε₁ ε₂ ε₃ c e X w) :
    IsRightMultiplet ε₁ ε₂ ε₃ c e X fun g => f (w g) where
  positive a b n hn g := by rw [← hom_modeJ hf, h.positive a b n hn, map_zero]
  charge a b g := by rw [← hom_modeJ hf, h.charge, map_neg, map_sum]; simp only [map_smul]
  null a b hab g := by
    rw [← hf, h.null a b hab]
    simp only [map_add, map_smul, map_sum, hom_modeJ hf, hom_translationOp hf]

variable (hi : Function.Injective f)
include hi

/-- A family of vectors is a multiplet of `φ⁻` if its image under an injective homomorphism of modules is one. -/
theorem IsLeftMultiplet.of_injective {w : F → M} (h : IsLeftMultiplet ε₁ ε₂ ε₃ c e X fun g => f (w g)) :
    IsLeftMultiplet ε₁ ε₂ ε₃ c e X w where
  positive a b n hn g := hi (by rw [hom_modeJ hf, h.positive a b n hn, map_zero])
  charge a b g := hi (by rw [hom_modeJ hf, h.charge, map_sum]; simp only [map_smul])
  null a b hab g := hi (by
    rw [hf, h.null a b hab]
    simp only [map_add, map_neg, map_smul, map_sum, hom_modeJ hf, hom_translationOp hf])

/-- A family of vectors is a multiplet of `φ⁺` if its image under an injective homomorphism of modules is one. -/
theorem IsRightMultiplet.of_injective {w : F → M} (h : IsRightMultiplet ε₁ ε₂ ε₃ c e X fun g => f (w g)) :
    IsRightMultiplet ε₁ ε₂ ε₃ c e X w where
  positive a b n hn g := hi (by rw [hom_modeJ hf, h.positive a b n hn, map_zero])
  charge a b g := hi (by rw [hom_modeJ hf, h.charge, map_neg, map_sum]; simp only [map_smul])
  null a b hab g := hi (by
    rw [hf, h.null a b hab]
    simp only [map_add, map_smul, map_sum, hom_modeJ hf, hom_translationOp hf])

end Homomorphisms

end RectangularW
