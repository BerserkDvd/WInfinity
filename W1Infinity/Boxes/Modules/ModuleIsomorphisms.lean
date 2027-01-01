module

public import W1Infinity.Boxes.Annihilators.LineAssembly

import W1Infinity.Boxes.Model.PlanePartitionLabels

/-!
# Isomorphic modules of `W_{1+∞}`

The level of a module of `W_{1+∞}` is part of its type. Often two modules have the same level, but the level is given by
different expressions, for example by the formula for a coset and by the formula for a box. This file contains the
notion of isomorphic modules for this situation, and it shows that the properties of modules in
`W1Infinity.Boxes.Annihilators.LineAssembly` and `W1Infinity.Boxes.Modules.PlanePartitionModules` do not change if one
passes to isomorphic modules.

* `IsomorphicModules ε₁ ε₂ κ ψ U A`: the levels `κ` and `ψ` of the modules `U` and `A` are equal, and there is a
  bijective homomorphism of modules from `U` to `A`. This is an equivalence relation (`IsomorphicModules.refl`,
  `IsomorphicModules.symm`, `IsomorphicModules.trans`).
* `EmbedsInTensor.congr`: if `U` embeds into the tensor product `A ⊗ B`, and `U'`, `A'`, `B'` are isomorphic to `U`,
  `A`, `B`, then `U'` embeds into `A' ⊗ B'`.
* `HasNonzeroHom.congr`: if there is a homomorphism from `U` to `A` that is not zero, then there is one from `U'` to
  `A'`.
* `IsPlanePartitionModule.congr`: a module that is isomorphic to a module of plane partitions is a module of plane
  partitions, for the same legs and the same box. `IsTightModule.congr` is the same statement for the irreducible
  modules that belong to tight boxes, if `ε₁`, `ε₂` are linearly independent over `ℚ`.
* `IsPlanePartitionModule.isomorphicModules_iff`: if `ε₁`, `ε₂` are linearly independent over `ℚ`, then two modules of
  plane partitions are isomorphic if and only if they have the same legs and the same box.
* `IsomorphicModules.annihilator_eq`, `IsomorphicModules.annihilator_eq_boxIdeal`: isomorphic modules have the same
  annihilators.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools GeneratingFunctions W1Infinity.W1Inf BoxSet
open VertexModule (IsHom annihilator)
open scoped TensorProduct

/-! ### Isomorphic modules -/

section Definition

variable {K : Type*} [Field K] [Algebra ℚ K] (ε₁ ε₂ κ ψ : K) (U A : Type*) [AddCommGroup U] [Module K U]
  [AddCommGroup A] [Module K A] [VertexModule K (W1Inf K ε₁ ε₂ κ) U] [VertexModule K (W1Inf K ε₁ ε₂ ψ) A]

/-- **Isomorphic modules.** The levels `κ` and `ψ` of `U` and `A` are equal, and there is a bijective homomorphism of
modules of `W_{1+∞}` from `U` to `A`. -/
def IsomorphicModules : Prop :=
  ∃ (h : κ = ψ) (E : U ≃ₗ[K] A), letI := castModule ε₁ ε₂ h A; IsHom K (W1Inf K ε₁ ε₂ κ) E.toLinearMap

end Definition

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ κ κ' κ'' ψ ψ' χ χ' : K} {U U' U'' A A' B B' : Type*}
  [AddCommGroup U] [Module K U] [AddCommGroup U'] [Module K U'] [AddCommGroup U''] [Module K U''] [AddCommGroup A]
  [Module K A] [AddCommGroup A'] [Module K A'] [AddCommGroup B] [Module K B] [AddCommGroup B'] [Module K B']

namespace IsomorphicModules

/-- An isomorphism of two modules whose levels are given by the same expression. -/
theorem of_isHom [VertexModule K (W1Inf K ε₁ ε₂ κ) U] [VertexModule K (W1Inf K ε₁ ε₂ κ) A] {E : U ≃ₗ[K] A}
    (hE : IsHom K (W1Inf K ε₁ ε₂ κ) E.toLinearMap) : IsomorphicModules ε₁ ε₂ κ κ U A := ⟨rfl, E, hE⟩

variable [VertexModule K (W1Inf K ε₁ ε₂ κ) U] [VertexModule K (W1Inf K ε₁ ε₂ κ') U']
  [VertexModule K (W1Inf K ε₁ ε₂ κ'') U'']

/-- The levels of isomorphic modules are equal. -/
theorem level_eq (h : IsomorphicModules ε₁ ε₂ κ κ' U U') : κ = κ' := h.choose

variable (ε₁ ε₂ κ U) in
/-- Every module is isomorphic to itself. -/
theorem refl : IsomorphicModules ε₁ ε₂ κ κ U U := .of_isHom (E := LinearEquiv.refl K U) .id

/-- The inverse of an isomorphism. -/
theorem symm (h : IsomorphicModules ε₁ ε₂ κ κ' U U') : IsomorphicModules ε₁ ε₂ κ' κ U' U := by
  obtain ⟨h, E, hE⟩ := h
  subst h
  have h1 : IsHom K (W1Inf K ε₁ ε₂ κ) E.toLinearMap := hE
  exact .of_isHom h1.symm

/-- The composition of two isomorphisms. -/
theorem trans (h : IsomorphicModules ε₁ ε₂ κ κ' U U') (h' : IsomorphicModules ε₁ ε₂ κ' κ'' U' U'') :
    IsomorphicModules ε₁ ε₂ κ κ'' U U'' := by
  obtain ⟨h, E, hE⟩ := h
  obtain ⟨h', E', hE'⟩ := h'
  subst h h'
  have h1 : IsHom K (W1Inf K ε₁ ε₂ κ) E.toLinearMap := hE
  have h2 : IsHom K (W1Inf K ε₁ ε₂ κ) E'.toLinearMap := hE'
  exact .of_isHom (E := E.trans E') (h2.comp h1)

/-- Isomorphic modules of the same level are related by an isomorphism of modules. -/
theorem exists_linearEquiv [VertexModule K (W1Inf K ε₁ ε₂ κ) A] (h : IsomorphicModules ε₁ ε₂ κ κ U A) :
    ∃ E : U ≃ₗ[K] A, IsHom K (W1Inf K ε₁ ε₂ κ) E.toLinearMap := h.choose_spec

end IsomorphicModules

/-! ### Properties that do not change -/

section Congr

variable [VertexModule K (W1Inf K ε₁ ε₂ κ) U] [VertexModule K (W1Inf K ε₁ ε₂ κ') U']
  [VertexModule K (W1Inf K ε₁ ε₂ ψ) A] [VertexModule K (W1Inf K ε₁ ε₂ ψ') A'] [VertexModule K (W1Inf K ε₁ ε₂ χ) B]
  [VertexModule K (W1Inf K ε₁ ε₂ χ') B']

/-- **Embeddings into tensor products do not depend on the choice of the modules**, up to isomorphisms. -/
theorem EmbedsInTensor.congr (h : EmbedsInTensor ε₁ ε₂ κ ψ χ U A B) (hU : IsomorphicModules ε₁ ε₂ κ κ' U U')
    (hA : IsomorphicModules ε₁ ε₂ ψ ψ' A A') (hB : IsomorphicModules ε₁ ε₂ χ χ' B B') :
    EmbedsInTensor ε₁ ε₂ κ' ψ' χ' U' A' B' := by
  obtain ⟨h1, E, hE⟩ := hU.symm
  obtain ⟨h2, a, ha⟩ := hA
  obtain ⟨h3, b, hb⟩ := hB
  subst h1 h2 h3
  exact h.map (f := E.toLinearMap) hE E.injective (a := a.toLinearMap) ha a.injective (b := b.toLinearMap) hb
    b.injective

/-- **The existence of a homomorphism different from zero does not depend on the choice of the modules**, up to
isomorphisms. -/
theorem HasNonzeroHom.congr (h : HasNonzeroHom ε₁ ε₂ κ ψ U A) (hU : IsomorphicModules ε₁ ε₂ κ κ' U U')
    (hA : IsomorphicModules ε₁ ε₂ ψ ψ' A A') : HasNonzeroHom ε₁ ε₂ κ' ψ' U' A' := by
  obtain ⟨h1, E, hE⟩ := hU.symm
  obtain ⟨h2, a, ha⟩ := hA
  subst h1 h2
  exact h.map (f := E.toLinearMap) hE E.surjective (a := a.toLinearMap) ha a.injective

variable {Λ Λ' : Fin 3 → YoungDiagram} {N N' : Box}

/-- **A module that is isomorphic to a module of plane partitions is a module of plane partitions**, for the same legs
and the same excluded box. -/
theorem IsPlanePartitionModule.congr (h : IsPlanePartitionModule ε₁ ε₂ κ Λ N U)
    (hU : IsomorphicModules ε₁ ε₂ κ κ' U U') : IsPlanePartitionModule ε₁ ε₂ κ' Λ N U' := by
  obtain ⟨h1, E, hE⟩ := hU
  subst h1
  exact h.of_linearEquiv hE

/-- **A module that is isomorphic to an irreducible module with a lowest vector for the legs `Λ` and a tight box `N`**
is a module of the same kind, for the same legs and the same box. -/
theorem IsTightModule.congr (hε : LinearIndependent ℚ ![ε₁, ε₂]) (h : IsTightModule ε₁ ε₂ κ Λ N U)
    (hU : IsomorphicModules ε₁ ε₂ κ κ' U U') : IsTightModule ε₁ ε₂ κ' Λ N U' :=
  ((h.isPlanePartitionModule hε).congr hU).isTightModule hε h.isTight

/-- **Classification.** Let `ε₁`, `ε₂` be linearly independent over `ℚ`. Two modules of plane partitions are isomorphic
if and only if they have the same legs and the same excluded box. -/
theorem IsPlanePartitionModule.isomorphicModules_iff (hε : LinearIndependent ℚ ![ε₁, ε₂])
    (h : IsPlanePartitionModule ε₁ ε₂ κ Λ N U) (h' : IsPlanePartitionModule ε₁ ε₂ κ' Λ' N' U') :
    IsomorphicModules ε₁ ε₂ κ κ' U U' ↔ Λ = Λ' ∧ N = N' := by
  refine ⟨fun hU => (h.congr hU).labels_unique hε h', ?_⟩
  rintro ⟨rfl, rfl⟩
  -- the levels are determined by the box
  obtain rfl : κ = κ' := (eq_boxLevel hε h.level).trans (eq_boxLevel hε h'.level).symm
  obtain ⟨E, hE⟩ := h.exists_linearEquiv hε h'
  exact .of_isHom hE

/-- **The annihilators of isomorphic modules of the same level are equal.** -/
theorem IsomorphicModules.annihilator_eq [VertexModule K (W1Inf K ε₁ ε₂ κ) U'']
    (hU : IsomorphicModules ε₁ ε₂ κ κ U U'') :
    annihilator K (W1Inf K ε₁ ε₂ κ) U = annihilator K (W1Inf K ε₁ ε₂ κ) U'' := by
  obtain ⟨E, hE⟩ := hU.exists_linearEquiv
  exact le_antisymm (VertexModule.annihilator_le_of_injective hE.symm E.symm.injective)
    (VertexModule.annihilator_le_of_injective hE E.injective)

/-- If the annihilator of `U` is the ideal of the box `N`, and if `U'` is isomorphic to `U`, then the annihilator of
`U'` is the ideal of the box `N`. -/
theorem IsomorphicModules.annihilator_eq_boxIdeal {hε : LinearIndependent ℚ ![ε₁, ε₂]}
    (hU : IsomorphicModules ε₁ ε₂ κ κ' U U') (h : annihilator K (W1Inf K ε₁ ε₂ κ) U = boxIdeal hε κ N) :
    annihilator K (W1Inf K ε₁ ε₂ κ') U' = boxIdeal hε κ' N := by
  obtain rfl := hU.level_eq
  exact hU.annihilator_eq.symm.trans h

end Congr

end W1Infinity
