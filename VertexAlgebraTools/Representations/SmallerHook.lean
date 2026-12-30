module

public import VertexAlgebraTools.Representations.ContravariantTypes

/-!
# Representations for a smaller index set

Let `e : I₀ → I` be an injective map of finite index sets. The field has characteristic zero.

* `IsContravariant.exists_wt_eq_zero`: let `ρ` be a representation of `𝔤𝔩(I)` of contravariant type `m`. **If the
  diagram `m` belongs to the hook for the index set `I₀`, then `ρ` has a basis vector whose weights vanish for all
  indices outside of `e(I₀)`.**
* `IsContravariant.exists_subrep_restrict`: let all indices outside of `e(I₀)` be even, and let `r` be their number.
  Let `ρ` be a representation of `𝔤𝔩(I)` of contravariant type `l`. **The restriction of `ρ` to `𝔤𝔩(I₀)` has a
  subrepresentation of contravariant type `l'`, where `l'` is the diagram `l` without the first `r` rows.**

*Proofs.* For the first statement take the lowest vector for an order in which the indices in `e(I₀)` come first. The
reading of `m` along this order gives zero to the other indices, because nothing is left of the diagram after the
indices in `e(I₀)`. For the second statement take the lowest vector for an order in which the indices outside of `e(I₀)`
come first. They read the first `r` rows of `l`, so the weights for the indices in `I₀` are given by minus the reading
of `l'`. A lowest vector with this weight generates an irreducible subrepresentation of the restriction, because the
twist of the restriction by the supertranspose is a polynomial representation
(`IsPolynomial.exists_subrep_of_isHighest`).
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.GlRep

open LinearOPE

universe u

variable {K : Type*} [Field K] [CharZero K] {I I₀ : Type u} [Fintype I] [DecidableEq I] [Fintype I₀] {p : I → Parity}
  {J : Type*} {ρ : GlRep K p J} {e : I₀ → I}

/-- **Orders of the index set `I` that contain a given order of `I₀`.** There is a list of the indices outside of
`e(I₀)` that gives an order of `I`, if it is put after or before the image of the order of `I₀`. -/
private theorem exists_order (he : Function.Injective e) {o : List I₀} (ho : IsOrder o) : ∃ o' : List I,
    (∀ a, a ∈ o' ↔ a ∉ Set.range e) ∧ o'.length = Fintype.card I - Fintype.card I₀ ∧ IsOrder (o.map e ++ o') ∧
      IsOrder (o' ++ o.map e) := by
  classical
  have h1 : ∀ a, a ∈ (Finset.univ.image e)ᶜ.toList ↔ a ∉ Set.range e := fun a => by simp
  have h2 : ∀ a, a ∈ o.map e ↔ a ∈ Set.range e := fun a => by
    rw [List.mem_map]
    exact ⟨fun ⟨b, _, hb⟩ => ⟨b, hb⟩, fun ⟨b, hb⟩ => ⟨b, ho.mem b, hb⟩⟩
  have h3 : (o.map e ++ (Finset.univ.image e)ᶜ.toList).Nodup := List.nodup_append.mpr
    ⟨ho.nodup.map he, Finset.nodup_toList _, fun a ha b hb hab => (h1 b).mp hb ((h2 b).mp (hab ▸ ha))⟩
  have h4 : ∀ a, a ∈ o.map e ++ (Finset.univ.image e)ᶜ.toList := fun a => by
    rw [List.mem_append, h1, h2]
    exact em _
  refine ⟨(Finset.univ.image e)ᶜ.toList, h1, ?_, ⟨h3, h4⟩, ⟨?_, fun a => ?_⟩⟩
  · rw [Finset.length_toList, Finset.card_compl, Finset.card_image_of_injective _ he, Finset.card_univ]
  · exact (List.perm_append_comm.nodup_iff).mp h3
  · exact (List.perm_append_comm.mem_iff).mp (h4 a)

/-- **Basis vectors whose weights vanish outside of a part of the index set.** Let `ρ` be a representation of
contravariant type `m`, where the diagram `m` belongs to the hook for the index set `I₀`. Then there is a basis vector
whose weights are zero for all indices outside of `e(I₀)`. -/
theorem IsContravariant.exists_wt_eq_zero {m : YoungDiagram} (hρ : ρ.IsContravariant m) (he : Function.Injective e)
    (hm : InHook (p ∘ e) m) : ∃ j, ∀ a, a ∉ Set.range e → ρ.wt j a = 0 := by
  classical
  obtain ⟨o', h1, -, ho, -⟩ := exists_order he (isOrder_evenOdd (p ∘ e))
  obtain ⟨-, v, hv⟩ := hρ.exists_isLowest ho
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hv.ne_zero
  refine ⟨j, fun a ha => ?_⟩
  have h2 : a ∉ (evenOdd (p ∘ e)).map e := fun h => by
    obtain ⟨b, -, hb⟩ := List.mem_map.mp h
    exact ha ⟨b, hb⟩
  rw [hasWeight_iff.mp hv.weight j hj]
  dsimp only
  rw [diagramReading_append_right p h2, diagramRest_map, (diagramRest_eq_bot_iff_inHook (isOrder_evenOdd (p ∘ e))).mpr
    hm, diagramReading_bot, Nat.cast_zero, neg_zero]

/-- **Subrepresentations of the restriction.** Let `ρ` be a representation of contravariant type `l` for the index set
`I`, and let all indices outside of `e(I₀)` be even. The restriction of `ρ` to the index set `I₀` has a
subrepresentation of contravariant type `l'`, where `l'` is the diagram `l` without the first `r` rows, and `r` is the
number of the indices outside of `e(I₀)`. -/
theorem IsContravariant.exists_subrep_restrict [DecidableEq I₀] {l : YoungDiagram} (hρ : ρ.IsContravariant l)
    (he : Function.Injective e) (hodd : ∀ i, p i = .odd → i ∈ Set.range e) :
    ∃ (d : ℕ) (σ : GlRep K (p ∘ e) (Fin d)) (f : (Fin d →₀ K) →ₗ[K] (J →₀ K)),
      σ.IsContravariant (innerPart l (Fintype.card I - Fintype.card I₀) 0) ∧ σ.IsHom (ρ.restrict he) f ∧
        Function.Injective f := by
  have ho := isOrder_evenOdd (p ∘ e)
  obtain ⟨o', h1, h2, -, ho'⟩ := exists_order he ho
  obtain ⟨h3, v, hv⟩ := hρ.exists_isLowest ho'
  -- the first indices read the first rows of the diagram
  have h4 : diagramRest p l o' = innerPart l (Fintype.card I - Fintype.card I₀) 0 := by
    rw [← h2]
    refine diagramRest_of_even p (fun i hi => ?_) l
    by_contra h
    exact (h1 i).mp hi (hodd i (by cases h5 : p i <;> simp_all))
  set l' := innerPart l (Fintype.card I - Fintype.card I₀) 0
  have h5 : ∀ a, diagramReading p l (o' ++ (evenOdd (p ∘ e)).map e) (e a) =
      diagramReading (p ∘ e) l' (evenOdd (p ∘ e)) a := fun a => by
    rw [diagramReading_append_right p (fun h => (h1 _).mp h ⟨a, rfl⟩), h4, diagramReading_map p he]
  have h6 : diagramRest (p ∘ e) l' (evenOdd (p ∘ e)) = ⊥ := by rw [← diagramRest_map, ← h4, ← diagramRest_append, h3]
  -- the vector is a highest vector of the twist of the restriction
  have h7 : (ρ.restrict he).twist.IsHighest (evenOdd (p ∘ e)) (fun a => diagramReading (p ∘ e) l' (evenOdd (p ∘ e)) a)
    v := by
    refine isHighest_twist.mpr ⟨hv.ne_zero, fun a => ?_, ?_⟩
    · have h8 := hv.weight (e a)
      rw [h5] at h8
      exact h8
    · exact List.pairwise_map.mp (List.pairwise_append.mp hv.lower).2.1
  have h8 : (ρ.restrict he).twist.IsPolynomial := (isContravariant_iff.mp hρ).isPolynomial.restrict he hodd
  obtain ⟨d, X, f, hX, hf, hi⟩ := h8.exists_subrep_of_isHighest ho h7 h6
  exact ⟨d, X.twist, (ρ.restrict he).signEquiv.toLinearMap ∘ₗ f, isCovariant_iff.mp hX,
    ((ρ.restrict he).isHom_signEquiv).comp hf.twist, by
      rw [LinearMap.coe_comp]; exact (ρ.restrict he).signEquiv.injective.comp hi⟩

end VertexAlgebraTools.GlRep
