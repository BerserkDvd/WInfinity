module

public import VertexAlgebraTools.Representations.BlockDiagonal

import VertexAlgebraTools.Representations.HookDiagrams

/-!
# Representations for a decomposition of the set of indices

Let `e : I ≃ I₁ ⊕ I₂` be a decomposition of the set of indices in two blocks. Let `ρ`, `ρ₁`, `ρ₂` be irreducible
representations of `𝔤𝔩(I)`, `𝔤𝔩(I₁)`, `𝔤𝔩(I₂)`. The representations `ρ₁` and `ρ₂` belong to `ρ` in the following sense:
for an order of the indices in which `I₁` comes before `I₂`, the weight of the lowest vector of `ρ` consists of the
weights of the lowest vectors of `ρ₁` and `ρ₂`. The field has characteristic zero.

* `GlRep.IsBlockPair e ρ ρ₁ ρ₂`: the representations `ρ₁` and `ρ₂` belong to `ρ` in this sense.
* `GlRep.IsContravariant.isBlockPair`: **the Young diagrams.** Let `N₁` and `L₁` be the numbers of the even and odd
  indices of `I₁`. Let `ρ` have the contravariant type `l`, let `ρ₁` have the type given by the cells of `l` outside of
  the quadrant (row `≥ N₁`, column `≥ L₁`), and `ρ₂` the type given by the cells in this quadrant. Then `ρ₁` and `ρ₂`
  belong to `ρ`.
* `GlRep.IsBlockPair.exists_incl`: **`ρ₁ ⊗ ρ₂` is a subspace of `ρ`** that is stable under `𝔤𝔩(I₁) ⊕ 𝔤𝔩(I₂)` and
  annihilated by the `E_ib`, `i ∈ I₂`, `b ∈ I₁`.
* `GlRep.IsBlockPair.exists_map`: let operators on a space `V` satisfy the commutation relations of the matrix units of
  `𝔤𝔩(I)`. Suppose that `V` contains a copy of `ρ₁ ⊗ ρ₂` that is annihilated by the `E_ib`, and that every nonzero
  invariant subspace of `V` contains a nonzero vector of this copy. Then `V` contains a copy of `ρ`.

In the last two statements the representations of the blocks have finite bases, and in the first of them also `ρ`.

*Proofs.* The reading of `l` along an order in which `I₁` comes before `I₂` gives to the indices of `I₁` the reading of
the outer cells, because these are the cells that are removed, and to the indices of `I₂` the reading of the remaining
diagram. The statement on the subspace of `ρ` is `GlRep.exists_levi_map`. For the last one let `v₁ ⊗ v₂` be the product
of the lowest vectors. In `V` it has the weight of the lowest vector of `ρ`, and it is annihilated by the matrix units
that annihilate this vector. An invariant subspace `S ≠ 0` of `V` contains a nonzero vector of `ρ₁ ⊗ ρ₂`, and so all of
`ρ₁ ⊗ ρ₂`, because this is an irreducible representation of `𝔤𝔩(I₁) ⊕ 𝔤𝔩(I₂)`. So one can apply
`GlRep.IsLowest.exists_hom`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open LinearOPE

/-! ### Pairs of representations -/

section Pair

variable {K : Type*} [Field K] {I I₁ I₂ J J₁ J₂ : Type*} [DecidableEq I] [DecidableEq I₁] [DecidableEq I₂]
  {p : I → Parity} {p₁ : I₁ → Parity} {p₂ : I₂ → Parity}

/-- **Representations `ρ₁`, `ρ₂` of the two blocks that belong to a representation `ρ`.** The three representations are
irreducible. There are orders of `I₁` and `I₂` with the following property. Put them together to an order of `I` in
which `I₁` comes before `I₂`. The weight of the lowest vector of `ρ` for this order consists of the weights of the
lowest vectors of `ρ₁` and `ρ₂`. -/
structure GlRep.IsBlockPair (e : I ≃ I₁ ⊕ I₂) (ρ : GlRep K p J) (ρ₁ : GlRep K p₁ J₁) (ρ₂ : GlRep K p₂ J₂) : Prop where
  /-- The representation of `𝔤𝔩(I)` is irreducible. -/
  irreducible : ρ.IsIrreducible
  /-- The representation of `𝔤𝔩(I₁)` is irreducible. -/
  irreducible₁ : ρ₁.IsIrreducible
  /-- The representation of `𝔤𝔩(I₂)` is irreducible. -/
  irreducible₂ : ρ₂.IsIrreducible
  /-- The weights of the lowest vectors. -/
  exists_lowest : ∃ (o₁ : List I₁) (o₂ : List I₂) (w₁ : I₁ → ℤ) (w₂ : I₂ → ℤ) (v : J →₀ K) (v₁ : J₁ →₀ K)
    (v₂ : J₂ →₀ K), IsOrder o₁ ∧ IsOrder o₂ ∧ ρ.IsLowest (joinOrder e o₁ o₂) (fun a => Sum.elim w₁ w₂ (e a)) v ∧
      ρ₁.IsLowest o₁ w₁ v₁ ∧ ρ₂.IsLowest o₂ w₂ v₂

variable {e : I ≃ I₁ ⊕ I₂} {ρ : GlRep K p J} {ρ₁ : GlRep K p₁ J₁} {ρ₂ : GlRep K p₂ J₂}

/-- **The Young diagrams of the two blocks.** Let `N₁` and `L₁` be the numbers of the even and odd indices of `I₁`. Let
`ρ` have the contravariant type `l`. Let `ρ₁` have the contravariant type that consists of the cells of `l` with row
`< N₁` or column `< L₁`, and let `ρ₂` have the contravariant type that consists of the other cells, moved by
`-(N₁, L₁)`. Then `ρ₁` and `ρ₂` belong to `ρ` in the sense of `IsBlockPair`. -/
theorem GlRep.IsContravariant.isBlockPair [CharZero K] [Fintype I₁] [Fintype I₂] {l : YoungDiagram}
    (h : ρ.IsContravariant l) (hp : ∀ a, p a = Sum.elim p₁ p₂ (e a))
    (h₁ : ρ₁.IsContravariant (outerPart l (evenCount p₁) (oddCount p₁)))
    (h₂ : ρ₂.IsContravariant (innerPart l (evenCount p₁) (oddCount p₁))) : ρ.IsBlockPair e ρ₁ ρ₂ := by
  have h₁' := h₁
  have h₂' := h₂
  obtain ⟨-, o₁, ho₁, -⟩ := h₁'
  obtain ⟨-, o₂, ho₂, -⟩ := h₂'
  obtain ⟨-, v, hv⟩ := h.exists_isLowest (isOrder_joinOrder e ho₁ ho₂)
  obtain ⟨-, v₁, hv₁⟩ := h₁.exists_isLowest ho₁
  obtain ⟨-, v₂, hv₂⟩ := h₂.exists_isLowest ho₂
  refine ⟨h.1, h₁.1, h₂.1, o₁, o₂, _, _, v, v₁, v₂, ho₁, ho₂, ?_, hv₁, hv₂⟩
  have hl : Function.Injective fun b : I₁ => e.symm (.inl b) := e.symm.injective.comp Sum.inl_injective
  have hr : Function.Injective fun i : I₂ => e.symm (.inr i) := e.symm.injective.comp Sum.inr_injective
  have hpl : p ∘ (fun b : I₁ => e.symm (.inl b)) = p₁ := funext fun b => by
    rw [Function.comp_apply, hp, e.apply_symm_apply]; rfl
  have hpr : p ∘ (fun i : I₂ => e.symm (.inr i)) = p₂ := funext fun i => by
    rw [Function.comp_apply, hp, e.apply_symm_apply]; rfl
  have key : (fun a => -(diagramReading p l (joinOrder e o₁ o₂) a : ℤ)) = fun a =>
      Sum.elim (fun b => -(diagramReading p₁ (outerPart l (evenCount p₁) (oddCount p₁)) o₁ b : ℤ))
        (fun i => -(diagramReading p₂ (innerPart l (evenCount p₁) (oddCount p₁)) o₂ i : ℤ)) (e a) := by
    funext a
    obtain ⟨a, rfl⟩ := e.symm.surjective a
    rw [e.apply_symm_apply]
    rcases a with b | i
    · -- an index of the first block
      rw [Sum.elim_inl, joinOrder, diagramReading_append_left p (List.mem_map.mpr ⟨b, ho₁.mem b, rfl⟩),
        diagramReading_map p hl, hpl, diagramReading_congr p₁ (l' := outerPart l (evenCount p₁) (oddCount p₁)) fun i j
          hij => ?_]
      rw [countPar_even ho₁, countPar_odd ho₁] at hij
      rw [mem_outerPart]
      exact ⟨fun h => ⟨h, by omega⟩, fun h => h.1⟩
    · -- an index of the second block
      have h3 : e.symm (.inr i) ∉ o₁.map fun b => e.symm (.inl b) := fun h => by
        obtain ⟨b, -, h4⟩ := List.mem_map.mp h
        exact absurd (e.symm.injective h4) (by simp)
      rw [Sum.elim_inr, joinOrder, diagramReading_append_right p h3, diagramReading_map p hr, hpr, diagramRest_map, hpl,
        diagramRest_eq, countPar_even ho₁, countPar_odd ho₁]
  rwa [key] at hv

variable [CharZero K] [Finite I₁] [Finite J₁] [Finite J₂]

/-- **The representation of `𝔤𝔩(I)` in a space that contains the representations of the blocks.** Let `ρ₁` and `ρ₂` have
finite bases. Let operators `H_x` on a space `V` satisfy the commutation relations of the matrix units of `𝔤𝔩(I)`. Let
`G : ρ₁ ⊗ ρ₂ → V` be an injective linear map that commutes with `𝔤𝔩(I₁) ⊕ 𝔤𝔩(I₂)`, such that the operators of `E_ib`,
`i ∈ I₂`, `b ∈ I₁`, annihilate its image. Let `T` be an invariant subspace that contains the image of `G`, such that
every nonzero invariant subspace of `T` contains a vector `G(u) ≠ 0`. Then there is an injective linear map from `ρ` to
`T` that commutes with `𝔤𝔩(I)`. -/
theorem GlRep.IsBlockPair.exists_map (h : ρ.IsBlockPair e ρ₁ ρ₂) {V : Type*} [AddCommGroup V] [Module K V]
    {H : I × I → Module.End K V} (hH : SatisfiesRelations (glSign K p) (glBracket p) H) {G : (J₁ × J₂ →₀ K) →ₗ[K] V}
    (hG : Function.Injective G) (hG₁ : ∀ x u, H (leviUnit e x) (G u) = G (ρ₁.outerOp ρ₂ x u))
    (hG₂ : ∀ i b u, H (e.symm (.inr i), e.symm (.inl b)) (G u) = 0) {T : Submodule K V} (hT : IsInvariantUnder H T)
    (hGT : ∀ u, G u ∈ T) (hS : ∀ S ≤ T, IsInvariantUnder H S → S ≠ ⊥ → ∃ u, u ≠ 0 ∧ G u ∈ S) :
    ∃ F : (J →₀ K) →ₗ[K] V, Function.Injective F ∧ (∀ x u, F (ρ.op x u) = H x (F u)) ∧ ∀ u, F u ∈ T := by
  obtain ⟨o₁, o₂, w₁, w₂, v, v₁, v₂, ho₁, ho₂, hv, hv₁, hv₂⟩ := h.exists_lowest
  have ho := isOrder_joinOrder e ho₁ ho₂
  -- the vector `v₁ ⊗ v₂` has the weight of the lowest vector of `ρ`
  have h0 : G (coordTensor v₁ v₂) ≠ 0 := fun h' =>
    coordTensor_ne_zero hv₁.ne_zero hv₂.ne_zero (hG (h'.trans (map_zero G).symm))
  have hw : ∀ a, H (a, a) (G (coordTensor v₁ v₂)) = ((Sum.elim w₁ w₂ (e a) : ℤ) : K) • G (coordTensor v₁ v₂) := fun a =>
    by
    obtain ⟨a, rfl⟩ := e.symm.surjective a
    rw [e.apply_symm_apply]
    rcases a with b | i
    · refine (hG₁ (.inl (b, b)) _).trans ?_
      rw [GlRep.outerOp_inl, hv₁.weight b, coordTensor_smul_left, map_smul, Sum.elim_inl]
    · refine (hG₁ (.inr (i, i)) _).trans ?_
      rw [GlRep.outerOp_inr, hv₂.weight i, Parity.add_self, GlRep.signOp_even, coordTensor_smul_right, map_smul,
        Sum.elim_inr]
  -- the matrix units that annihilate the lowest vector of `ρ` annihilate `v₁ ⊗ v₂`
  have hl : ∀ a b, (joinOrder e o₁ o₂).idxOf b < (joinOrder e o₁ o₂).idxOf a → H (a, b) (G (coordTensor v₁ v₂)) = 0 :=
    by
    have h1 : (joinOrder e o₁ o₂).Pairwise fun a b => H (b, a) (G (coordTensor v₁ v₂)) = 0 := by
      refine (pairwise_joinOrder _).mpr ⟨hv₁.lower.imp fun {b c} h1 => ?_, hv₂.lower.imp fun {i j} h1 => ?_,
        fun b _ i _ => hG₂ i b _⟩
      · refine (hG₁ (.inl (c, b)) _).trans ?_
        rw [GlRep.outerOp_inl, h1, coordTensor_zero_left, map_zero]
      · refine (hG₁ (.inr (j, i)) _).trans ?_
        rw [GlRep.outerOp_inr, h1, coordTensor_zero_right, map_zero]
    exact fun a b hab => ho.pairwise_iff.mp h1 b a hab
  obtain ⟨F, h1, h2, -, h3⟩ := hv.exists_hom h.irreducible ho hH h0 hw hl hT (hGT _) fun S hST hS' hS0 => by
    -- the vectors `u` with `G(u) ∈ S` form an invariant subspace of the irreducible representation `ρ₁ ⊗ ρ₂`
    obtain ⟨u, hu0, hu⟩ := hS S hST hS' hS0
    rcases GlRep.outerOp_irreducible h.irreducible₁ h.irreducible₂ (S.comap G) (fun x u hu => by
      rw [Submodule.mem_comap, ← hG₁]; exact hS' _ _ hu) with h1 | h1
    · have h2 : u ∈ S.comap G := hu
      rw [h1, Submodule.mem_bot] at h2
      exact absurd h2 hu0
    · exact (h1 ▸ Submodule.mem_top : coordTensor v₁ v₂ ∈ S.comap G)
  exact ⟨F, h1, h2, h3⟩

/-- **The part of `ρ` that is annihilated by one block.** Let all bases be finite. The tensor product `ρ₁ ⊗ ρ₂` is a
subspace of `ρ`. The inclusion commutes with `𝔤𝔩(I₁) ⊕ 𝔤𝔩(I₂)`, and the matrix units `E_ib`, `i ∈ I₂`, `b ∈ I₁`,
annihilate its image. -/
theorem GlRep.IsBlockPair.exists_incl [Finite J] (h : ρ.IsBlockPair e ρ₁ ρ₂) (hp : ∀ a, p a = Sum.elim p₁ p₂ (e a)) :
    ∃ ι : (J₁ × J₂ →₀ K) →ₗ[K] (J →₀ K), Function.Injective ι ∧
      (∀ x u, ι (ρ₁.outerOp ρ₂ x u) = ρ.op (leviUnit e x) (ι u)) ∧
        ∀ i b u, ρ.op (e.symm (.inr i), e.symm (.inl b)) (ι u) = 0 := by
  obtain ⟨o₁, o₂, w₁, w₂, v, v₁, v₂, ho₁, ho₂, hv, hv₁, hv₂⟩ := h.exists_lowest
  obtain ⟨ι, h1, h2, h3, -⟩ := GlRep.exists_levi_map e hp h.irreducible h.irreducible₁ h.irreducible₂ ho₁ ho₂ hv hv₁ hv₂
  exact ⟨ι, h1, h2, h3⟩

end Pair

end VertexAlgebraTools
