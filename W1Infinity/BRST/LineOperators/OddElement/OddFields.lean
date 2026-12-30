module

public import W1Infinity.BRST.LineOperators.OddElement.OddDerivation
public import W1Infinity.BRST.LineOperators.OddElement.OddMatrices

/-!
# The fields `J`, `T`, `V` and the odd derivation

Let `WithPairs I T` be the index set `I` with additional pairs of an even and an odd index. Let `f` be the inclusion of
the affine algebra of `𝔭` for the index set `I` in the affine algebra for the larger index set, and let `D` be the zero
mode of the odd current `oddCurr T p q Ψ`. The explicit fields `hookField p q Ψ i`, `i = 0, 1, 2`, of the
Drinfeld–Sokolov reduction contain sums over the index set. This file compares these fields for the two index sets.

* `neg_matrixReduces`: the hatted currents `Ê_rs` form a matrix of vectors in the sense of `MatrixReduces`.
* `reduces_hookField`: **every field `hookField` for the larger index set is the sum of the image under `f` of the field
  for the index set `I` and of a vector `Dy`.**

*Proof.* All fields are formed from the hatted currents by matrix products, traces, products and derivatives, and these
operations are compatible with the reduction (`MatrixReduces.loop`, `MatrixReduces.trace`, `IsOddCharge.reduces_prod`).
The coefficients depend on the index set only through its superdimension, which is the same for the two index sets.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools VertexSuperAlgebra LinearOPE LevelLimit

variable {K : Type*} [Field K] [Algebra ℚ K] {I T : Type*} [Fintype I] [Fintype T] {n : ℕ}

/-! ### Sums over the index set -/

omit [Fintype I] [Fintype T] in
/-- The normal ordered product of two sums. -/
private theorem prod_sum_sum {ι W : Type*} [Fintype ι] [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W]
    (x y : ι → W) : prod (𝕜 := K) (-1) (∑ a, x a) (∑ b, y b) = ∑ a, ∑ b, prod (𝕜 := K) (-1) (x a) (y b) := by
  rw [VertexAlgebraTools.prod_sum_left]
  exact Finset.sum_congr rfl fun a _ => map_sum _ _ _

namespace MatrixReduces

variable {V V' : Type*} [AddCommGroup V] [Module K V] [VertexSuperAlgebra K V] [AddCommGroup V'] [Module K V']
  [VertexSuperAlgebra K V'] {f : VertexAlgHom K V' V} {d : V} {p : I → Parity} {π π' σ : Parity}
  {B C : Row n (WithPairs I T) → Row n (WithPairs I T) → V} {B' C' : Row n I → Row n I → V'}

/-- Traces with a sum over the index set, without the rows of the block. -/
private theorem innerTrace (hB : MatrixReduces f d p π .even B B') :
    ReducesModExact f d (∑ a : WithPairs I T, B (.inr a) (.inr a)) (∑ a : I, B' (.inr a) (.inr a)) := by
  have h1 := hB.trace (c := Sum.elim (fun _ => 0) fun _ => 1) fun t => by simp
  have h2 : ∀ i : Fin n, (Sum.elim (fun _ => (0 : K)) (fun _ => 1) (oldRow (I := I) (T := T) (.inl i)) : K) = 0 :=
    fun _ => rfl
  have h3 : ∀ a : I, (Sum.elim (fun _ => (0 : K)) (fun _ => 1) (oldRow (n := n) (T := T) (.inr a)) : K) = 1 :=
    fun _ => rfl
  simpa only [Fintype.sum_sum_type (α₁ := Fin n), Sum.elim_inl, Sum.elim_inr, zero_smul, one_smul,
    Finset.sum_const_zero, zero_add, h2, h3] using h1

variable (h : IsOddCharge f d)
include h

/-- Matrix products with a sum over the index set, without the rows of the block. -/
private theorem innerLoop (hB : MatrixReduces f d p π π B B') (hC : MatrixReduces f d p π' σ C C') (m : ℤ) :
    MatrixReduces f d p (π + π') (π + σ)
      (fun r s => ∑ a : WithPairs I T, sg K (pairsParity p) a a • prod (𝕜 := K) m (B r (.inr a)) (C (.inr a) s))
      fun r s => ∑ a : I, sg K p a a • prod (𝕜 := K) m (B' r (.inr a)) (C' (.inr a) s) := by
  have h1 := hB.loop h hC (c := Sum.elim (fun _ => 0) fun a => sg K (pairsParity p) a a) (fun t => by simp [sg]) m
  have h2 : ∀ i : Fin n, (Sum.elim (fun _ => (0 : K)) (fun a => sg K (pairsParity (T := T) p) a a)
      (oldRow (I := I) (T := T) (.inl i)) : K) = 0 := fun _ => rfl
  have h3 : ∀ a : I, (Sum.elim (fun _ => (0 : K)) (fun a => sg K (pairsParity (T := T) p) a a)
      (oldRow (n := n) (T := T) (.inr a)) : K) = sg K p a a := fun _ => rfl
  simpa only [Fintype.sum_sum_type (α₁ := Fin n), Sum.elim_inl, Sum.elim_inr, zero_smul, Finset.sum_const_zero,
    zero_add, h2, h3] using h1

/-- Matrix products in which only one row of the block contributes. -/
private theorem through (hB : MatrixReduces f d p π π B B') (hC : MatrixReduces f d p π' σ C C') (i : Fin n) (m : ℤ) :
    MatrixReduces f d p (π + π') (π + σ) (fun r s => prod (𝕜 := K) m (B r (.inl i)) (C (.inl i) s))
      fun r s => prod (𝕜 := K) m (B' r (.inl i)) (C' (.inl i) s) := by
  classical
  have h1 := hB.loop h hC (c := Sum.elim (fun j => if j = i then 1 else 0) fun _ => 0) (fun t => by simp) m
  have h2 : ∀ j : Fin n, (Sum.elim (fun j => if j = i then (1 : K) else 0) (fun _ => 0)
      (oldRow (I := I) (T := T) (.inl j)) : K) = if j = i then 1 else 0 := fun _ => rfl
  have h3 : ∀ a : I, (Sum.elim (fun j => if j = i then (1 : K) else 0) (fun _ => 0)
      (oldRow (n := n) (T := T) (.inr a)) : K) = 0 := fun _ => rfl
  simpa only [Fintype.sum_sum_type (α₁ := Fin n), Sum.elim_inl, Sum.elim_inr, zero_smul, Finset.sum_const_zero,
    add_zero, h2, h3, ite_smul, one_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h1

end MatrixReduces

/-! ### The hatted currents -/

variable [DecidableEq I] [DecidableEq T] (p : I → Parity) (q : Fin n) (Ψ : K)

/-- The inclusion of the affine algebra for the index set `I` maps the hatted currents to the hatted currents with the
same rows. -/
private theorem negAlgebra_hom_neg (r s : Row n I) :
    (negOPE_isSublist (T := T) p q Ψ).hom (neg p q Ψ r s) = neg (pairsParity p) q Ψ (oldRow r) (oldRow s) := by
  unfold neg
  by_cases h : deg q (r, s) ≤ 0
  · rw [dite_eq_left h, dite_eq_left ((deg_oldRow q r s).trans_le h)]
    exact (negOPE_isSublist p q Ψ).hom_gen _
  · rw [dite_eq_right h, dite_eq_right fun h1 => h ((deg_oldRow q r s).symm.trans_le h1), map_zero]

/-- **The hatted currents** for the larger index set form a matrix that reduces to the matrix of the hatted currents for
the index set `I`. -/
theorem neg_matrixReduces : MatrixReduces (negOPE_isSublist (T := T) p q Ψ).hom (oddCurr T p q Ψ) p .even .even
    (neg (pairsParity p) q Ψ) (neg p q Ψ) where
  par := neg_homog (pairsParity p) q Ψ
  zeroMode := oddCurr_neg p q Ψ
  reduces r s := negAlgebra_hom_neg (T := T) p q Ψ r s ▸ ReducesModExact.of_hom _

/-! ### The fields of the column `q` -/

section Fields

variable {V V' : Type*} [AddCommGroup V] [Module K V] [VertexSuperAlgebra K V] [AddCommGroup V'] [Module K V']
  [VertexSuperAlgebra K V'] {f : VertexAlgHom K V' V} {d : V} {p}
  {B : Row n (WithPairs I T) → Row n (WithPairs I T) → V} {B' : Row n I → Row n I → V'}

omit [DecidableEq I] [DecidableEq T] in
/-- The first field of the column `q`. -/
private theorem reduces_oneJ' (hB : MatrixReduces f d p .even .even B B') :
    ReducesModExact f d (oneJ' K Ψ fun x => B (blockRow q x.1) (blockRow q x.2))
      (oneJ' K Ψ fun x => B' (blockRow q x.1) (blockRow q x.2)) :=
  hB.innerTrace.sub ((hB.reduces (.inl q) (.inl q)).smul _)

variable (h : IsOddCharge f d)
include h

omit [DecidableEq I] [DecidableEq T] in
/-- The second field of the column `q`. -/
private theorem reduces_oneT' (hB : MatrixReduces f d p .even .even B B') :
    ReducesModExact f d (oneT' K (pairsParity p) Ψ fun x => B (blockRow q x.1) (blockRow q x.2))
      (oneT' K p Ψ fun x => B' (blockRow q x.1) (blockRow q x.2)) := by
  have hu := hB.reduces (.inl q) (.inl q)
  unfold oneT'
  rw [sdim_pairsParity]
  exact ((((h.reduces_prod hu hu (-1)).smul _).add ((hB.through h hB q (-1)).innerTrace.smul _)).sub
    (hB.innerLoop h hB (-1)).innerTrace |>.add (hu.T.smul _)).sub (hB.T.innerTrace.smul _)

omit [DecidableEq I] [DecidableEq T] in
/-- The third field of the column `q`. -/
private theorem reduces_oneV' (hB : MatrixReduces f d p .even .even B B') :
    ReducesModExact f d (oneV' K (pairsParity p) Ψ fun x => B (blockRow q x.1) (blockRow q x.2))
      (oneV' K p Ψ fun x => B' (blockRow q x.1) (blockRow q x.2)) := by
  have hu := hB.reduces (.inl q) (.inl q)
  have h1 := (hB.innerLoop h (hB.innerLoop h hB (-1)) (-1)).innerTrace
  have h2 := h.reduces_prod hB.T.innerTrace hB.innerTrace (-1)
  have h3 := (hB.T.innerLoop h hB (-1)).innerTrace
  have h4 := h.reduces_prod hu (h.reduces_prod hu hu (-1)) (-1)
  have h5 := h.reduces_prod hu (hB.through h hB q (-1)).innerTrace (-1)
  have h6 := h.reduces_prod hu.T hu (-1)
  have h7 := (h.reduces_prod hu hB.T.innerTrace (-1)).sub (h.reduces_prod hu.T hB.innerTrace (-1))
  have h8 := (hB.through h hB.T q (-1)).innerTrace.sub (hB.T.through h hB q (-1)).innerTrace
  have h9 := hB.T.T.innerTrace
  have h10 := (hB.through h (hB.innerLoop h hB (-1)) q (-1)).innerTrace
  simp only [map_sum, map_smul, Finset.smul_sum, smul_smul] at h1 h5 h7 h10
  simp only [← Finset.sum_sub_distrib] at h7 h8
  rw [prod_sum_sum, prod_sum_sum] at h2
  unfold oneV'
  rw [sdim_pairsParity]
  exact ((((((((((h1.smul 4).add (h2.smul 2)).add (h3.smul _)).sub (h4.smul _)).sub (h5.smul _)).sub
    (h6.smul _)).add (h7.smul _)).add (h8.smul _)).add (hu.T.T.smul _)).add (h9.smul _)).sub (h10.smul _)

omit [Fintype I] [Fintype T] [DecidableEq I] [DecidableEq T] in
/-- The fields of a free boson. -/
private theorem reduces_boson (c : K) {j : V} {j' : V'} (hj : ReducesModExact f d j j') (k : Fin 3) :
    ReducesModExact f d (boson c j k) (boson c j' k) := by
  fin_cases k
  · exact hj
  · exact (h.reduces_prod hj hj (-1)).smul _
  · exact (h.reduces_prod hj (h.reduces_prod hj hj (-1)) (-1)).smul _

omit [DecidableEq I] [DecidableEq T] in
/-- The fields of a column. -/
private theorem reduces_tripleOf (hB : MatrixReduces f d p .even .even B B') (i : ℕ) (k : Fin 3) :
    ReducesModExact f d (tripleOf (pairsParity p) q Ψ B i k) (tripleOf p q Ψ B' i k) := by
  unfold tripleOf
  split_ifs with h1 h2
  · fin_cases k
    · exact (reduces_oneJ' q Ψ hB).smul _
    · exact (reduces_oneT' q Ψ h hB).smul _
    · exact (reduces_oneV' q Ψ h hB).smul _
  · exact reduces_boson h Ψ ((hB.reduces (.inl ⟨i, h2⟩) (.inl ⟨i, h2⟩)).smul _) k
  · exact reduces_boson h Ψ (ReducesModExact.zero.smul _) k

omit [Fintype I] [Fintype T] [DecidableEq I] [DecidableEq T] in
/-- The sum of two triples in the sense of the coproduct formula. -/
private theorem reduces_join (s ψ χ : K) {t₁ t₂ : Fin 3 → V} {t₁' t₂' : Fin 3 → V'}
    (h₁ : ∀ k, ReducesModExact f d (t₁ k) (t₁' k)) (h₂ : ∀ k, ReducesModExact f d (t₂ k) (t₂' k)) (k : Fin 3) :
    ReducesModExact f d (join s ψ χ t₁ t₂ k) (join s ψ χ t₁' t₂' k) := by
  fin_cases k
  · exact (h₁ 0).add (h₂ 0)
  · exact (((h₁ 1).add (h₂ 1)).add ((h₂ 0).T.smul _)).sub ((h₁ 0).T.smul _)
  · exact ((((((h₁ 2).add (h₂ 2)).add (((h.reduces_prod (h₁ 0) (h₂ 0).T (-1)).sub
      (h.reduces_prod (h₁ 0).T (h₂ 0) (-1))).smul _)).add ((h₂ 1).T.smul _)).sub ((h₁ 1).T.smul _)).add
        ((h₁ 0).T.T.smul _)).add ((h₂ 0).T.T.smul _)

omit [Fintype I] [Fintype T] [DecidableEq I] [DecidableEq T] in
/-- The sum of several triples in the sense of the coproduct formula. -/
private theorem reduces_joinAll (s : K) (ψ : ℕ → K) {t : ℕ → Fin 3 → V} {t' : ℕ → Fin 3 → V'}
    (ht : ∀ i k, ReducesModExact f d (t i k) (t' i k)) (m : ℕ) (k : Fin 3) :
    ReducesModExact f d (joinAll s ψ t m k) (joinAll s ψ t' m k) := by
  induction m generalizing k with
  | zero => exact ReducesModExact.zero
  | succ m ih => exact reduces_join h s _ _ (ht m) ih k

end Fields

/-! ### The fields of the reduction -/

omit [Algebra ℚ K] [DecidableEq I] [DecidableEq T] in
/-- The levels of the columns do not change. -/
private theorem columnLevel_pairsParity : columnLevel (pairsParity (T := T) p) q Ψ = columnLevel p q Ψ := by
  funext i
  unfold columnLevel
  rw [sdim_pairsParity]

/-- The currents with two rows of the block. -/
private theorem reduces_entC (i j : ℕ) : ReducesModExact (negOPE_isSublist (T := T) p q Ψ).hom (oddCurr T p q Ψ)
    (entC (pairsParity p) q Ψ i j) (entC p q Ψ i j) := by
  unfold entC
  split_ifs with h1
  · exact (neg_matrixReduces p q Ψ).reduces (.inl ⟨i, h1.1⟩) (.inl ⟨j, h1.2⟩)
  · exact ReducesModExact.zero

/-- The sums over the index set in the field `V`. -/
private theorem reduces_entR_entL (i j : ℕ) : ReducesModExact (negOPE_isSublist (T := T) p q Ψ).hom (oddCurr T p q Ψ)
    (∑ a, sgn K (pairsParity p a) • prod (𝕜 := K) (-1) (entR (pairsParity p) q Ψ i a) (entL (pairsParity p) q Ψ a j))
    (∑ a, sgn K (p a) • prod (𝕜 := K) (-1) (entR p q Ψ i a) (entL p q Ψ a j)) := by
  have h := (negAlgebra_isReduction (T := T) p q Ψ).toIsOddCharge
  have hB := neg_matrixReduces (T := T) p q Ψ
  unfold entR entL
  by_cases hi : i < n
  · by_cases hj : j < n
    · simp only [dite_eq_left hi, dite_eq_left hj, sgn_eq]
      exact (hB.innerLoop h hB (-1)).reduces (.inl ⟨i, hi⟩) (.inl ⟨j, hj⟩)
    · simp only [dite_eq_right hj, map_zero, smul_zero, Finset.sum_const_zero]
      exact ReducesModExact.zero
  · simp only [dite_eq_right hi, map_zero, LinearMap.zero_apply, smul_zero, Finset.sum_const_zero]
    exact ReducesModExact.zero

/-- **The fields `J`, `T`, `V` for the index set with additional pairs reduce to the fields for the index set `I`**: the
difference of a field for the larger index set and of the image of the field for `I` is of the form `Dy`, where `D` is
the zero mode of the odd current. -/
theorem reduces_hookField (k : Fin 3) : ReducesModExact (negOPE_isSublist (T := T) p q Ψ).hom (oddCurr T p q Ψ)
    (hookField (pairsParity p) q Ψ k) (hookField p q Ψ k) := by
  have h := (negAlgebra_isReduction (T := T) p q Ψ).toIsOddCharge
  have hB := neg_matrixReduces (T := T) p q Ψ
  have hC := reduces_entC (T := T) p q Ψ
  refine ReducesModExact.add ?_ ?_
  · unfold columnsTriple columnTriple
    rw [columnLevel_pairsParity]
    exact reduces_joinAll h _ _ (reduces_tripleOf q Ψ h hB) n k
  · fin_cases k
    · exact ReducesModExact.zero
    · exact (ReducesModExact.sum _ fun i _ => hC (i + 1) i).smul _
    · change ReducesModExact _ _ (liftV (pairsParity p) q Ψ) (liftV p q Ψ)
      have h1 : ∀ i, liftCoeff (pairsParity (T := T) p) q Ψ i = liftCoeff p q Ψ i := fun i => by
        unfold liftCoeff; rw [sdim_pairsParity]
      have h2 := reduces_entR_entL (T := T) p q Ψ
      have h3 : ReducesModExact (negOPE_isSublist (T := T) p q Ψ).hom (oddCurr T p q Ψ)
          (∑ a, sgn K (pairsParity p a) • ((if (q : ℕ) = 0 then 0 else prod (𝕜 := K) (-1)
            (entR (pairsParity p) q Ψ q a) (entL (pairsParity p) q Ψ a (q - 1))) + prod (𝕜 := K) (-1)
              (entR (pairsParity p) q Ψ (q + 1) a) (entL (pairsParity p) q Ψ a q)))
          (∑ a, sgn K (p a) • ((if (q : ℕ) = 0 then 0 else prod (𝕜 := K) (-1) (entR p q Ψ q a)
            (entL p q Ψ a (q - 1))) + prod (𝕜 := K) (-1) (entR p q Ψ (q + 1) a) (entL p q Ψ a q))) := by
        simp only [smul_add, Finset.sum_add_distrib]
        refine ReducesModExact.add ?_ (h2 _ _)
        by_cases h0 : (q : ℕ) = 0
        · simp only [ite_eq_left h0, smul_zero, Finset.sum_const_zero]
          exact ReducesModExact.zero
        · simp only [ite_eq_right h0]
          exact h2 _ _
      unfold liftV
      simp only [h1]
      exact ((((ReducesModExact.sum _ fun i _ => hC (i + 2) i).sub
        (ReducesModExact.sum _ fun i _ => h.reduces_prod (hC (i + 1) i)
        ((hC i i).add (hC (i + 1) (i + 1))) (-1))).sub h3).add
          (ReducesModExact.sum _ fun i _ => (hC (i + 1) i).T.smul _)).smul _

end W1Infinity.BRST.Hook
