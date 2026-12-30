module

public import W1Infinity.BRST.Restriction.Homomorphism

import Mathlib.Tactic.Abel

/-!
# The total currents of two blocks in the free field realization

Let the set of indices `I` be the union of two blocks `I₁` and `I₂`, with `b, c ∈ I₁` and `i, j ∈ I₂`, and let `C` be a
vertex superalgebra with currents and pairs of the two blocks, for example the tensor product of the matter algebras of
the two blocks. The homomorphism `blockHom` (see `Homomorphism`) maps the matter algebra `V^Ψ(𝔤𝔩(I)) ⊗ Sb(I)` to the
tensor product of the algebra of the free pairs `a_ib`, `s_bi` with `C`. It maps the total current `D_ib` to `±a_ib`
(`blockHom_total`). This file contains the images of the total currents `D_bc` and `D_ij` of the two blocks.

* `blockTotal₁`, `blockTotal₂`: the total currents `D¹_bc = A¹_bc + y¹_b x¹_c` and `D²_ij = A²_ij + y²_i x²_j` in `C`.
* `blockHom_total₁`, `blockHom_total₂`: **the image of `D_bc` is `D¹_bc + ∑_i s_bi a_ic`, and the image of `D_ij` is
  `D²_ij - ∑_b (-1)^{|i|+|b|} a_ib s_bj`.**
* `killPairs_normal_of_commute`: if the modes `a_ib₍ₙ₎`, `n ≥ 0`, annihilate a vector `v`, then all modes of the
  products `s_bi a_ic` and `a_ib s_bj` map `v` to vectors that the projection `killPairs` along the free pairs
  annihilates.

So on such vectors the projection intertwines the images of `D_bc` and `D_ij` with the total currents of the blocks. For
the modules with letters this is used in `LineOperators/Blocks/BlockRestriction`.

*Proofs.* In the images of `D_bc` and `D_ij` the terms with a free pair and the fields `y`, `x` cancel. In every term of
a mode of a normal ordered product `s_bi a_ic` there is a creation mode of a pair on the left, or a mode `a_ic₍ₙ₎`,
`n ≥ 0`, that can be moved to the right.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Restriction

open VertexAlgebraTools FreePairs VertexSuperAlgebra LinearOPE IndexCalculus W1Infinity.Calc MatterFields
open scoped TensorProduct

/-! ### Normal ordered products of the pairs -/

section Kill

variable {K : Type*} [Field K] [Algebra ℚ K] {J T : Type*} [DecidableEq J] {q : J → Parity} [AddCommGroup T]
  [Module K T] [VertexSuperAlgebra K T]

omit [VertexSuperAlgebra K T] in
/-- The projection annihilates a finite sum of vectors that it annihilates. -/
private theorem killPairs_finiteSum {f : ℕ → FreePairs K q ⊗[K] T} (hf : ∃ N : ℕ, ∀ i, N ≤ i → f i = 0)
    (h0 : ∀ i, killPairs q (f i) = 0) : killPairs q (finiteSum f) = 0 := by
  obtain ⟨N, hN⟩ := hf
  rw [finiteSum_eq_sum_range hN, map_sum]
  exact Finset.sum_eq_zero fun i _ => h0 i

/-- **All modes of the products `x_j y_k` and `y_k x_j`** of the free pairs map a vector `v` that commutes with the
fields `x` to vectors that the projection annihilates. -/
theorem killPairs_normal_of_commute (j k : J) {v : FreePairs K q ⊗[K] T}
    (hv : ∀ (j : J) (n : ℕ), prod (𝕜 := K) (n : ℤ) (Voa.gen (pairOPE K q) (.inl j) ⊗ₜ[K] vac (𝕜 := K)) v = 0) (n : ℤ) :
    killPairs q (prod (𝕜 := K) n (prod (𝕜 := K) (-1) (Voa.gen (pairOPE K q) (.inl j) ⊗ₜ vac (𝕜 := K))
      (Voa.gen (pairOPE K q) (.inr k) ⊗ₜ vac (𝕜 := K))) v) = 0 ∧
    killPairs q (prod (𝕜 := K) n (prod (𝕜 := K) (-1) (Voa.gen (pairOPE K q) (.inr k) ⊗ₜ vac (𝕜 := K))
      (Voa.gen (pairOPE K q) (.inl j) ⊗ₜ vac (𝕜 := K))) v) = 0 := by
  have h : HasOPE (pairOPE K q) fun a => Voa.gen (pairOPE K q) a ⊗ₜ[K] vac (𝕜 := K) (V := T) :=
    (gen_hasOPE (pairOPE K q)).map (VertexAlgebraTools.tensorInlHom (𝕜 := K) (V := FreePairs K q) (W := T))
  constructor
  · rw [borcherds_normal_order (𝕜 := K) v n (h.homog (.inl j)) (h.homog (.inr k))]
    obtain ⟨N, hN⟩ := truncation_nat (𝕜 := K) (Voa.gen (pairOPE K q) (.inr k) ⊗ₜ[K] vac (𝕜 := K) (V := T)) v n
    refine killPairs_finiteSum ⟨N, fun i hi => ?_⟩ fun i => ?_
    · rw [hN i hi, hv, map_zero, map_zero, smul_zero, add_zero]
    · rw [hv, map_zero, smul_zero, add_zero, killPairs_gen q _ (by omega)]
  · rw [borcherds_normal_order (𝕜 := K) v n (h.homog (.inr k)) (h.homog (.inl j))]
    obtain ⟨M, hM⟩ := truncation_nat (𝕜 := K) (Voa.gen (pairOPE K q) (.inl j) ⊗ₜ[K] vac (𝕜 := K) (V := T)) v n
    obtain ⟨N, hN⟩ := truncation_nat (𝕜 := K) (Voa.gen (pairOPE K q) (.inr k) ⊗ₜ[K] vac (𝕜 := K) (V := T)) v 0
    refine killPairs_finiteSum ⟨max M N, fun i hi => ?_⟩ fun i => ?_
    · have h2 := hN i (le_trans (le_max_right _ _) hi)
      rw [zero_add] at h2
      rw [hM i (le_trans (le_max_left _ _) hi), h2, map_zero, map_zero, smul_zero, add_zero]
    · rw [map_add, map_smul, killPairs_gen q _ (by omega), zero_add]
      by_cases hn : n - 1 - i < 0
      · rw [killPairs_gen q _ hn, smul_zero]
      · -- the modes `x_j₍ₗ₎` and `y_k₍ᵢ₎` with `l, i ≥ 0` supercommute
        obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hn)
        have e := h.comm (.inl j) (.inr k) (n - 1 - i) i v
        have h0 : (pairOPE K q).lin (.inl j) (.inr k) = 0 := rfl
        rw [const_eq_zero_of_nonneg _ _ _ (not_lt.mp hn) (Int.natCast_nonneg i), zero_smul, add_zero, h0, map_zero,
          add_zero] at e
        rw [e, hl]
        change _ • killPairs q (_ • prod (𝕜 := K) (i : ℤ) _ (prod (𝕜 := K) (l : ℤ) _ v)) = 0
        rw [hv, map_zero, smul_zero, map_zero, smul_zero]

end Kill

/-- The normal ordered product `(sy)x` of three fields is `s(yx)`, if the operator products of `s` and `y` with `x` are
regular. -/
private theorem normal_assoc {K W : Type*} [Field K] [Algebra ℚ K] [AddCommGroup W] [Module K W]
    [VertexSuperAlgebra K W] {r r' : Parity} {s y x : W} (hs : proj (𝕜 := K) r s = s) (hy : proj (𝕜 := K) r' y = y)
    (h1 : ∀ n : ℕ, prod (𝕜 := K) (n : ℤ) s x = 0) (h2 : ∀ n : ℕ, prod (𝕜 := K) (n : ℤ) y x = 0) :
    prod (𝕜 := K) (-1) (prod (𝕜 := K) (-1) s y) x = prod (𝕜 := K) (-1) s (prod (𝕜 := K) (-1) y x) := by
  rw [borcherds_normal_order (𝕜 := K) x (-1) hs hy, finiteSum_eq_single 0 fun j hj => ?_]
  · rw [h1, map_zero, smul_zero, add_zero]; simp
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [h1, map_zero, smul_zero, add_zero, show (-1 : ℤ) + (k.succ : ℕ) = (k : ℕ) by push_cast; ring, h2, map_zero]

/-! ### The total currents of the blocks -/

section Total

variable {K : Type*} [Field K] [Algebra ℚ K] {I I₁ I₂ : Type*} [Fintype I] [DecidableEq I] {p : I → Parity} {Ψ : K}

variable {C : Type*} [AddCommGroup C] [Module K C] [VertexSuperAlgebra K C]

variable (K) in
/-- The total current `D¹_bc = A¹_bc + y¹_b x¹_c` of the first block, formed from the fields `τ`. -/
def blockTotal₁ (τ : BlockGen I₁ I₂ → C) (b c : I₁) : C :=
  τ (.inl (.inl (b, c))) + prod (𝕜 := K) (-1) (τ (.inl (.inr (.inr b)))) (τ (.inl (.inr (.inl c))))

variable (K) in
/-- The total current `D²_ij = A²_ij + y²_i x²_j` of the second block, formed from the fields `τ`. -/
def blockTotal₂ (τ : BlockGen I₁ I₂ → C) (i j : I₂) : C :=
  τ (.inr (.inl (i, j))) + prod (𝕜 := K) (-1) (τ (.inr (.inr (.inr i)))) (τ (.inr (.inr (.inl j))))

variable [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] {p₁ : I₁ → Parity} {p₂ : I₂ → Parity}
  {τ : BlockGen I₁ I₂ → C} (hτ : HasOPE (blockOPE p₁ p₂ Ψ) τ) (e : I ≃ I₁ ⊕ I₂) (hp : ∀ a, p a = Sum.elim p₁ p₂ (e a))

/-- **The image of the total current `D_bc`** in the free fields is `D¹_bc + ∑_i s_bi a_ic`. -/
theorem blockHom_total₁ (b c : I₁) :
    blockHom hτ e hp (totalCurrent p Ψ (e.symm (.inl b), e.symm (.inl c))) =
      vac (𝕜 := K) ⊗ₜ[K] blockTotal₁ K τ b c +
        ∑ i, prod (𝕜 := K) (-1) (Voa.gen (pairOPE K (pairPar p₁ p₂)) (.inr (i, b)) ⊗ₜ vac (𝕜 := K))
          (Voa.gen (pairOPE K (pairPar p₁ p₂)) (.inl (i, c)) ⊗ₜ vac (𝕜 := K)) := by
  have h1 := blockHom_gen hτ e hp (.inl (e.symm (.inl b), e.symm (.inl c)))
  have h2 := blockHom_gen hτ e hp (.inr (.inr (e.symm (.inl b))))
  have h3 := blockHom_gen hτ e hp (.inr (.inl (e.symm (.inl c))))
  have hf := freeFields_hasOPE (p₁ := p₁) (p₂ := p₂) (Ψ := Ψ) hτ
  have ht : vac (𝕜 := K) ⊗ₜ[K] prod (𝕜 := K) (-1) (τ (.inl (.inr (.inr b)))) (τ (.inl (.inr (.inl c)))) =
      prod (𝕜 := K) (-1) (freeFields K p₁ p₂ τ (.inr (.inl (.inr (.inr b)))))
        (freeFields K p₁ p₂ τ (.inr (.inl (.inr (.inl c))))) :=
    (VertexAlgebraTools.tensorInrHom (𝕜 := K) (V := FreePairs K (pairPar p₁ p₂)) (W := C)).map_prod (-1) _ _
  simp only [splitLab, Sum.elim_inl, Sum.elim_inr, Equiv.apply_symm_apply] at h1 h2 h3
  rw [totalCurrent_eq, map_add, VertexAlgHom.map_prod, h1, h2, h3, blockTotal₁, TensorProduct.tmul_add, ht]
  -- the formulas for the images; the terms with `s_bi y²_i x¹_c` cancel
  change freeFields K p₁ p₂ τ (.inr (.inl (.inl (b, c)))) +
      ∑ i, prod (𝕜 := K) (-1) (freeFields K p₁ p₂ τ (.inl (.inr (i, b)))) (freeFields K p₁ p₂ τ (.inl (.inl (i, c)))) -
      ∑ i, sg K p₂ i i • prod (𝕜 := K) (-1) (freeFields K p₁ p₂ τ (.inl (.inr (i, b))))
        (prod (𝕜 := K) (-1) (freeFields K p₁ p₂ τ (.inr (.inr (.inr (.inr i)))))
          (freeFields K p₁ p₂ τ (.inr (.inl (.inr (.inl c)))))) +
      prod (𝕜 := K) (-1) (freeFields K p₁ p₂ τ (.inr (.inl (.inr (.inr b)))) +
        ∑ i, sg K p₂ i i • prod (𝕜 := K) (-1) (freeFields K p₁ p₂ τ (.inl (.inr (i, b))))
          (freeFields K p₁ p₂ τ (.inr (.inr (.inr (.inr i)))))) (freeFields K p₁ p₂ τ (.inr (.inl (.inr (.inl c))))) =
    freeFields K p₁ p₂ τ (.inr (.inl (.inl (b, c)))) +
      prod (𝕜 := K) (-1) (freeFields K p₁ p₂ τ (.inr (.inl (.inr (.inr b)))))
        (freeFields K p₁ p₂ τ (.inr (.inl (.inr (.inl c))))) +
      ∑ i, prod (𝕜 := K) (-1) (freeFields K p₁ p₂ τ (.inl (.inr (i, b)))) (freeFields K p₁ p₂ τ (.inl (.inl (i, c))))
  rw [map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply]
  rw [Finset.sum_congr rfl fun i _ => congrArg (sg K p₂ i i • ·) (normal_assoc (hf.homog (.inl (.inr (i, b))))
    (hf.homog (.inr (.inr (.inr (.inr i))))) (fun n => hf.comm_of_eq_zero rfl rfl rfl n)
      (fun n => hf.comm_of_eq_zero rfl rfl rfl n))]
  abel

/-- **The image of the total current `D_ij`** in the free fields is `D²_ij - ∑_b (-1)^{|i|+|b|} a_ib s_bj`. -/
theorem blockHom_total₂ (i j : I₂) :
    blockHom hτ e hp (totalCurrent p Ψ (e.symm (.inr i), e.symm (.inr j))) =
      vac (𝕜 := K) ⊗ₜ[K] blockTotal₂ K τ i j -
        ∑ b, (sg K p₂ i i * sg K p₁ b b) • prod (𝕜 := K) (-1)
          (Voa.gen (pairOPE K (pairPar p₁ p₂)) (.inl (i, b)) ⊗ₜ vac (𝕜 := K))
          (Voa.gen (pairOPE K (pairPar p₁ p₂)) (.inr (j, b)) ⊗ₜ vac (𝕜 := K)) := by
  have h1 := blockHom_gen hτ e hp (.inl (e.symm (.inr i), e.symm (.inr j)))
  have h2 := blockHom_gen hτ e hp (.inr (.inr (e.symm (.inr i))))
  have h3 := blockHom_gen hτ e hp (.inr (.inl (e.symm (.inr j))))
  have ht : vac (𝕜 := K) ⊗ₜ[K] prod (𝕜 := K) (-1) (τ (.inr (.inr (.inr i)))) (τ (.inr (.inr (.inl j)))) =
      prod (𝕜 := K) (-1) (freeFields K p₁ p₂ τ (.inr (.inr (.inr (.inr i)))))
        (freeFields K p₁ p₂ τ (.inr (.inr (.inr (.inl j))))) :=
    (VertexAlgebraTools.tensorInrHom (𝕜 := K) (V := FreePairs K (pairPar p₁ p₂)) (W := C)).map_prod (-1) _ _
  simp only [splitLab, Sum.elim_inl, Sum.elim_inr, Equiv.apply_symm_apply] at h1 h2 h3
  rw [totalCurrent_eq, map_add, VertexAlgHom.map_prod, h1, h2, h3, blockTotal₂, TensorProduct.tmul_add, ht]
  -- the formulas for the images; the terms with `y²_i x¹_b s_bj` cancel
  change freeFields K p₁ p₂ τ (.inr (.inr (.inl (i, j)))) -
      ∑ b, (sg K p₂ i i * sg K p₁ b b) • prod (𝕜 := K) (-1) (freeFields K p₁ p₂ τ (.inl (.inl (i, b))))
        (freeFields K p₁ p₂ τ (.inl (.inr (j, b)))) +
      ∑ b, sg K p₁ b b • prod (𝕜 := K) (-1) (freeFields K p₁ p₂ τ (.inr (.inr (.inr (.inr i)))))
        (prod (𝕜 := K) (-1) (freeFields K p₁ p₂ τ (.inr (.inl (.inr (.inl b)))))
          (freeFields K p₁ p₂ τ (.inl (.inr (j, b))))) +
      prod (𝕜 := K) (-1) (freeFields K p₁ p₂ τ (.inr (.inr (.inr (.inr i)))))
        (freeFields K p₁ p₂ τ (.inr (.inr (.inr (.inl j)))) -
          ∑ b, sg K p₁ b b • prod (𝕜 := K) (-1) (freeFields K p₁ p₂ τ (.inr (.inl (.inr (.inl b)))))
            (freeFields K p₁ p₂ τ (.inl (.inr (j, b))))) =
    freeFields K p₁ p₂ τ (.inr (.inr (.inl (i, j)))) +
      prod (𝕜 := K) (-1) (freeFields K p₁ p₂ τ (.inr (.inr (.inr (.inr i)))))
        (freeFields K p₁ p₂ τ (.inr (.inr (.inr (.inl j))))) -
      ∑ b, (sg K p₂ i i * sg K p₁ b b) • prod (𝕜 := K) (-1) (freeFields K p₁ p₂ τ (.inl (.inl (i, b))))
        (freeFields K p₁ p₂ τ (.inl (.inr (j, b))))
  rw [map_sub, map_sum]
  simp only [map_smul]
  abel

end Total

end W1Infinity.BRST.Restriction
