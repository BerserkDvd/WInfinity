module

public import VertexAlgebraTools.Representations.Morphisms

import VertexAlgebraTools.OperatorProducts.Commutants

/-!
# Other names for the indices of `𝔤𝔩(M|L)`

Let `I` and `I'` be sets of indices with the parities `p` and `p'`, and let `e : I' ≃ I` be a bijection that respects
the parities, `p'(a) = p(e(a))`. A representation `ρ` of `𝔤𝔩(I)` defines the representation `ρ.relabel e hp` of `𝔤𝔩(I')`
on the same space: the matrix unit `E_ab` of `𝔤𝔩(I')` acts as the matrix unit `E_{e(a) e(b)}` of `𝔤𝔩(I)`. Here `hp` is
the condition on the parities.

* `GlRep.relabel_symm`: the inverse bijection gives back the representation `ρ`.
* `GlRep.isIrreducible_relabel`, `GlRep.isCovariant_relabel`, `GlRep.isContravariant_relabel`: the representation is
  irreducible, of covariant type `l`, or of contravariant type `l` if and only if `ρ` is.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open LinearOPE

namespace GlRep

/-! ### The representation -/

section Relabel

variable {K : Type*} [CommRing K] {I I' : Type*} [DecidableEq I] [DecidableEq I'] {p : I → Parity} {p' : I' → Parity}
  {J : Type*} (ρ : GlRep K p J) (e : I' ≃ I) (hp : ∀ a, p' a = p (e a))

/-- **Other names for the indices.** Let `e : I' ≃ I` be a bijection that respects the parities. The representation `ρ`
of `𝔤𝔩(I)` defines a representation of `𝔤𝔩(I')` on the same space, with the same parities of the basis vectors: the
matrix unit `E_ab` acts as `E_{e(a) e(b)}`, and the weights are `w'(a) = w(e(a))`. -/
def relabel : GlRep K p' J where
  par := ρ.par
  act x := ρ.act (e x.1, e x.2)
  act_par x j i hi := by rw [hp, hp]; exact ρ.act_par (e x.1, e x.2) j i hi
  act_lin x y j := by
    obtain rfl : p' = p ∘ e := funext hp
    exact (ρ.restrict e.injective).act_lin x y j
  wt j a := ρ.wt j (e a)
  act_diag a := ρ.act_diag (e a)

/-- The matrix unit `E_ab` of the new representation is the operator `E_{e(a) e(b)}` of `ρ`. -/
theorem relabel_op (x : I' × I') : (ρ.relabel e hp).op x = ρ.op (e x.1, e x.2) := rfl

/-- **The inverse bijection gives back the representation.** -/
theorem relabel_symm (hp' : ∀ a, p a = p' (e.symm a)) : (ρ.relabel e hp).relabel e.symm hp' = ρ := by
  refine GlRep.ext rfl (funext fun x => ?_) (funext fun j => funext fun a => ?_)
  · change ρ.act (e (e.symm x.1), e (e.symm x.2)) = ρ.act x
    rw [e.apply_symm_apply, e.apply_symm_apply]
  · exact congrArg (ρ.wt j) (e.apply_symm_apply a)

/-- The twist by the supertranspose is compatible with other names for the indices. -/
private theorem relabel_twist : ρ.twist.relabel e hp = (ρ.relabel e hp).twist := by
  obtain rfl : p' = p ∘ e := funext hp
  rfl

variable {ρ}

/-- **The representation is irreducible** if and only if `ρ` is irreducible. -/
theorem isIrreducible_relabel : (ρ.relabel e hp).IsIrreducible ↔ ρ.IsIrreducible := by
  have h : ∀ S : Submodule K (J →₀ K), (ρ.relabel e hp).IsInvariant S ↔ ρ.IsInvariant S := fun S =>
    ⟨fun h x v hv => by
      have h1 := h (e.symm x.1, e.symm x.2) v hv
      rwa [relabel_op, e.apply_symm_apply, e.apply_symm_apply] at h1, fun h x => h (e x.1, e x.2)⟩
  simp only [IsIrreducible, h]

end Relabel

/-! ### Types -/

section Types

variable {K : Type*} [Field K] {I I' : Type*} [DecidableEq I] [DecidableEq I'] {p : I → Parity} {p' : I' → Parity}
  {J : Type*} {ρ : GlRep K p J} (e : I' ≃ I) (hp : ∀ a, p' a = p (e a))

/-- A representation of covariant type `l` has this type after a change of the names of the indices. -/
theorem IsCovariant.relabel {l : YoungDiagram} (h : ρ.IsCovariant l) : (ρ.relabel e hp).IsCovariant l := by
  obtain rfl : p' = p ∘ e := funext hp
  obtain ⟨h1, o, ho, h2, v, hv⟩ := h
  -- the order `o` of `I` is the image of an order of `I'`
  have h3 : (o.map e.symm).map e = o := by simp
  have h4 : IsOrder (o.map e.symm) :=
    ⟨ho.nodup.map e.symm.injective, fun a => List.mem_map.mpr ⟨e a, ho.mem _, e.symm_apply_apply a⟩⟩
  refine ⟨(isIrreducible_relabel e hp).mpr h1, o.map e.symm, h4, by rw [← diagramRest_map, h3, h2], v, hv.ne_zero,
    fun a => ?_, List.pairwise_map.mp (by rw [h3]; exact hv.raise)⟩
  rw [← diagramReading_map p e.injective l (o.map e.symm) a, h3]
  exact hv.weight (e a)

/-- **The covariant type** does not depend on the names of the indices. -/
theorem isCovariant_relabel {l : YoungDiagram} : (ρ.relabel e hp).IsCovariant l ↔ ρ.IsCovariant l :=
  ⟨fun h => by
    have h1 := h.relabel e.symm (parity_symm e hp)
    rwa [relabel_symm] at h1, fun h => h.relabel e hp⟩

/-- **The contravariant type** does not depend on the names of the indices. -/
theorem isContravariant_relabel {l : YoungDiagram} : (ρ.relabel e hp).IsContravariant l ↔ ρ.IsContravariant l := by
  rw [isContravariant_iff, isContravariant_iff, ← relabel_twist, isCovariant_relabel]

/-- A representation of contravariant type `l` has this type after a change of the names of the indices. -/
theorem IsContravariant.relabel {l : YoungDiagram} (h : ρ.IsContravariant l) :
    (ρ.relabel e hp).IsContravariant l := (isContravariant_relabel e hp).mpr h

end Types

end GlRep

end VertexAlgebraTools
