module

public import W1Infinity.BRST.Restriction.BlockMap

/-!
# The weights of the free field realization for two blocks

Let the set of indices `I` be the union of two blocks `I₁`, `I₂`. The free field realization of
`W1Infinity.BRST.Restriction` maps the currents and pairs with indices in `I` to the expressions `blockImage` in free
pairs `a_ib`, `s_bi`, `i ∈ I₂`, `b ∈ I₁`, and in the currents and pairs of the two blocks.

* `map_blockImage`: a homomorphism of vertex superalgebras maps these expressions to the same expressions in the images
  of the free fields.
* `blockImage_mem`: **the conformal weights.** Give the weight one to `a_ib` and to the currents of the blocks, the
  weight `1/2` to the pairs of the blocks, and the weight zero to `s_bi`. Then the images of the currents have the
  weight one, and the images of the pairs have the weight `1/2`.

*Proof.* The weights are additive for normal ordered products, and a derivative adds one (`IsWeightFamily`). So one has
to look at every term of the formulas.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE MatterFields Restriction

variable {K : Type*} [Field K] [Algebra ℚ K] {I I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {p₁ : I₁ → Parity}
  {p₂ : I₂ → Parity} {Ψ : K} {B B' : Type*} [AddCommGroup B] [Module K B] [VertexSuperAlgebra K B] [AddCommGroup B']
  [Module K B'] [VertexSuperAlgebra K B']

/-- A homomorphism of vertex superalgebras maps the expressions `blockImage` in the free fields `φ` to the same
expressions in the images of these fields. -/
theorem map_blockImage (f : VertexAlgHom K B B') (φ : FreeGen I₁ I₂ → B) (t : ℕ) (a b : Calc.Ix (I₁ ⊕ I₂)) :
    f (blockImage p₁ p₂ Ψ φ t a b) = blockImage p₁ p₂ Ψ (fun g => f (φ g)) t a b := by
  unfold blockImage
  dsimp only
  split <;> simp only [map_add, map_sub, map_sum, map_smul, map_zero, VertexAlgHom.map_prod, VertexAlgHom.map_T]

/-- **The conformal weights.** Give the weight one to `a_ib` and to the currents of the blocks, the weight `1/2` to the
pairs of the blocks, and the weight zero to `s_bi`. Then the free field realization preserves the weights: the images of
the currents have the weight one, and the images of the pairs have the weight `1/2`. (The subspace `w n` contains the
vectors of the weight `n/2`.) -/
theorem blockImage_mem {w : ℕ → Submodule K B} (hw : IsWeightFamily w) {φ : FreeGen I₁ I₂ → B}
    (ha : ∀ x, φ (.inl (.inl x)) ∈ w 2) (hs : ∀ x, φ (.inl (.inr x)) ∈ w 0)
    (h₁ : ∀ x, φ (.inr (.inl (.inl x))) ∈ w 2) (h₁' : ∀ x, φ (.inr (.inl (.inr x))) ∈ w 1)
    (h₂ : ∀ x, φ (.inr (.inr (.inl x))) ∈ w 2) (h₂' : ∀ x, φ (.inr (.inr (.inr x))) ∈ w 1) (e : I ≃ I₁ ⊕ I₂)
    (x : (I × I) ⊕ (I ⊕ I)) :
    blockImage p₁ p₂ Ψ φ (splitLab e x).1 (splitLab e x).2.1 (splitLab e x).2.2 ∈
      w (Sum.elim (fun _ => 2) (fun _ => 1) x) := by
  have h1 : ∀ {f : I₁ → B} {n : ℕ}, (∀ i, f i ∈ w n) → ∑ i, f i ∈ w n := fun h => Submodule.sum_mem _ fun i _ => h i
  have h2 : ∀ {f : I₂ → B} {n : ℕ}, (∀ i, f i ∈ w n) → ∑ i, f i ∈ w n := fun h => Submodule.sum_mem _ fun i _ => h i
  have hm : ∀ {n : ℕ} (c : K) {v : B}, v ∈ w n → c • v ∈ w n := fun c _ h => Submodule.smul_mem _ c h
  rcases x with ⟨a, b⟩ | a | a
  · change blockImage p₁ p₂ Ψ φ (currTy (blockSort (e a)) (blockSort (e b))) (.idx (e a)) (.idx (e b)) ∈ w 2
    rcases e a with a | a <;> rcases e b with b | b
    · exact sub_mem (add_mem (h₁ _) (h2 fun _ => hw.prod (hs _) (ha _) rfl))
        (h2 fun _ => hm _ (hw.prod (hs _) (hw.prod (h₂' _) (h₁' _) rfl) rfl))
    · exact add_mem (add_mem (sub_mem (sub_mem (h2 fun _ => hm _ (hw.prod (hs _) (h₂ _) rfl))
        (h1 fun _ => hm _ (hw.prod (h₁ _) (hs _) rfl)))
          (h2 fun _ => h1 fun _ => hm _ (hw.prod (hs _) (hw.prod (ha _) (hs _) rfl) rfl)))
            (h2 fun _ => h1 fun _ => hm _ (hw.prod (hs _) (hw.prod (h₂' _) (hw.prod (h₁' _) (hs _) rfl) rfl) rfl)))
              (hm _ (hw.T (hs _) rfl))
    · exact sub_mem (hm _ (ha _)) (hw.prod (h₂' _) (h₁' _) rfl)
    · exact add_mem (sub_mem (h₂ _) (h1 fun _ => hm _ (hw.prod (ha _) (hs _) rfl)))
        (h1 fun _ => hm _ (hw.prod (h₂' _) (hw.prod (h₁' _) (hs _) rfl) rfl))
  · change blockImage p₁ p₂ Ψ φ (if blockSort (e a) = 1 then 6 else 8) .none (.idx (e a)) ∈ w 1
    rcases e a with a | a
    · exact h₁' _
    · exact sub_mem (h₂' _) (h1 fun _ => hm _ (hw.prod (h₁' _) (hs _) rfl))
  · change blockImage p₁ p₂ Ψ φ (if blockSort (e a) = 1 then 5 else 7) (.idx (e a)) .none ∈ w 1
    rcases e a with a | a
    · exact add_mem (h₁' _) (h2 fun _ => hm _ (hw.prod (hs _) (h₂' _) rfl))
    · exact h₂' _

end W1Infinity.BRST
