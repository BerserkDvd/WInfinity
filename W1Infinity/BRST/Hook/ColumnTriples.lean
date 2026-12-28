module

public import W1Infinity.BRST.Hook.Fields

import Mathlib.Tactic.FinCases

/-!
# The triples of the columns

The fields `J`, `T`, `V` in the Drinfeld–Sokolov reduction are formed from the triples of the single columns with the
coproduct formula (`columnTriple`, `columnsTriple`). The same expressions occur in other algebras, with other fields in
place of the hatted currents `Ê_rs` (`blockTriple`, `tripleOf`, `joinAll` in the file `Fields`). This file contains
their common properties.

* The triples are compatible with homomorphisms (`map_blockTriple`, `map_tripleOf`, `map_joinAll`). In particular a
  homomorphism maps `columnsTriple` to the sum of the triples of the images of the hatted currents
  (`map_columnsTriple`).
* If the currents have the conformal weight one, then the three fields of a triple have the weights one, two, three
  (`IsWeightFamily.tripleOf`, `IsWeightFamily.joinAll`). The statements hold for every family of subspaces that behaves
  like a family of weight spaces. Such a family is also given by a vertex subalgebra, where all subspaces are equal
  (`isWeightFamily_carrier`). So a vertex subalgebra that contains the currents contains the triples.
* `sum_columnLevel`: the sum of the levels of the first `m` columns.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE LevelLimit

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] {n : ℕ} (p : I → Parity) (q : Fin n) (Ψ : K)
  {W W' : Type*} [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W] [AddCommGroup W'] [Module K W']
  [VertexSuperAlgebra K W']

namespace Hook

/-! ### Dependence on the fields -/

/-- The triple of the column `i` depends only on the fields `G r s` for the rows `r`, `s` in this column. -/
theorem tripleOf_congr {G G' : Row n I → Row n I → W} {i : ℕ}
    (h : ∀ r s, (col q r : ℕ) = i → (col q s : ℕ) = i → G r s = G' r s) :
    tripleOf p q Ψ G i = tripleOf p q Ψ G' i := by
  unfold tripleOf
  split_ifs with h1 h2
  · subst h1
    congr 1
    funext ⟨a, b⟩
    exact h _ _ (by cases a <;> rfl) (by cases b <;> rfl)
  · rw [h _ _ rfl rfl]
  · rfl

/-- The sum of the first `m` triples depends only on these triples. -/
theorem joinAll_congr {s : K} {ψ : ℕ → K} {t t' : ℕ → Fin 3 → W} : ∀ {m : ℕ}, (∀ i < m, t i = t' i) →
    joinAll s ψ t m = joinAll s ψ t' m
  | 0, _ => rfl
  | m + 1, h => by
    rw [joinAll, joinAll, h m (Nat.lt_succ_self m), joinAll_congr fun i hi => h i (hi.trans (Nat.lt_succ_self m))]

/-! ### Homomorphisms -/

section Hom

variable (f : VertexAlgHom K W W')

/-- A homomorphism maps the triple for currents `F` to the triple for their images. -/
theorem map_blockTriple (F : Option I × Option I → W) (j : Fin 3) :
    f (blockTriple p Ψ F j) = blockTriple p Ψ (fun x => f (F x)) j := by
  fin_cases j
  · exact (map_smul f _ _).trans (congrArg _ (map_oneJ' f Ψ F))
  · exact (map_smul f _ _).trans (congrArg _ (map_oneT' f p Ψ F))
  · exact (map_smul f _ _).trans (congrArg _ (map_oneV' f p Ψ F))

/-- A homomorphism maps the triple of a column to the triple for the images of the fields. -/
theorem map_tripleOf (G : Row n I → Row n I → W) (i : ℕ) (j : Fin 3) :
    f (tripleOf p q Ψ G i j) = tripleOf p q Ψ (fun r s => f (G r s)) i j := by
  unfold tripleOf
  split_ifs
  · exact map_blockTriple p Ψ f _ j
  · refine (map_boson (isSemilinearHom_of_hom f) Ψ _ j).trans (congrArg (fun x => boson Ψ x j) ?_)
    exact map_smul f _ _
  · refine (map_boson (isSemilinearHom_of_hom f) Ψ _ j).trans (congrArg (fun x => boson Ψ x j) ?_)
    exact (map_smul f _ _).trans (congrArg _ (map_zero f))

/-- A homomorphism maps the sum of triples to the sum of their images. -/
theorem map_joinAll (s : K) (ψ : ℕ → K) (t : ℕ → Fin 3 → W) : ∀ (m : ℕ) (j : Fin 3),
    f (joinAll s ψ t m j) = joinAll s ψ (fun i j => f (t i j)) m j
  | 0, _ => map_zero f
  | m + 1, j => (map_join (isSemilinearHom_of_hom f) _ _ _ _ _ j).trans
      (congrArg (fun x => join _ _ _ _ x j) (funext (map_joinAll s ψ t m)))

variable [DecidableEq I]

/-- **The image of the sum of the columns** under a homomorphism from the affine algebra of `𝔭`. -/
theorem map_columnsTriple (f : VertexAlgHom K (NegAlgebra p q Ψ) W) (m : ℕ) (j : Fin 3) :
    f (columnsTriple p q Ψ m j) =
      joinAll (-(Ψ * (Ψ - 1))) (columnLevel p q Ψ) (tripleOf p q Ψ fun r s => f (neg p q Ψ r s)) m j := by
  rw [columnsTriple, map_joinAll]
  exact congrArg (fun t => joinAll _ _ t m j) (funext fun i => funext (map_tripleOf p q Ψ f _ i))

end Hom

omit [Algebra ℚ K] in
/-- The sum of the levels of the first `m` columns. -/
theorem sum_columnLevel (m : ℕ) : ∑ j ∈ Finset.range m, columnLevel p q Ψ j =
    m * Ψ⁻¹ - if (q : ℕ) < m then sdim K p / (Ψ * (Ψ - 1)) else 0 := by
  have h : ∀ j, columnLevel p q Ψ j = Ψ⁻¹ - if j = q then sdim K p / (Ψ * (Ψ - 1)) else 0 := fun j => by
    unfold columnLevel; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.sum_ite_eq']
  simp only [Finset.mem_range]

end Hook

/-! ### Weights and subalgebras -/

/-- For a vertex subalgebra `S` the constant family `S` behaves like a family of weight spaces: `S` is closed under
products and derivatives. -/
theorem isWeightFamily_carrier (S : VertexSubalgebra K W) : IsWeightFamily fun _ => S.carrier where
  prod hx hy _ := S.prod_mem' (-1) hx hy
  T hx _ := S.T_mem' hx

namespace IsWeightFamily

open Hook

variable {p q Ψ} {w : ℕ → Submodule K W} (hw : IsWeightFamily w)

include hw

/-- The weights of the fields `J`, `T`, `V` for currents of `𝔤𝔩(M+1|L)`. -/
theorem blockTriple {F : Option I × Option I → W} (hF : ∀ x, F x ∈ w 2) (i : Fin 3) :
    blockTriple p Ψ F i ∈ w (2 * (i + 1)) := by
  fin_cases i
  · exact Submodule.smul_mem _ _ (sub_mem (sum_mem fun _ _ => hF _) (Submodule.smul_mem _ _ (hF _)))
  · exact Submodule.smul_mem _ _ (hw.oneT' p Ψ hF)
  · exact Submodule.smul_mem _ _ (hw.oneV' p Ψ hF)

/-- The weights of the fields `J`, `T`, `V` of a free boson. -/
theorem boson {j : W} (hj : j ∈ w 2) (c : K) (i : Fin 3) : boson c j i ∈ w (2 * (i + 1)) := by
  fin_cases i
  · exact hj
  · exact Submodule.smul_mem _ _ (hw.prod hj hj rfl)
  · exact Submodule.smul_mem _ _ (hw.prod hj (hw.prod hj hj rfl) rfl)

/-- The coproduct formula preserves the weights. -/
theorem join {t t' : Fin 3 → W} (h : ∀ i : Fin 3, t i ∈ w (2 * (i + 1))) (h' : ∀ i : Fin 3, t' i ∈ w (2 * (i + 1)))
    (s ψ χ : K) (i : Fin 3) : join s ψ χ t t' i ∈ w (2 * (i + 1)) := by
  have e0 := h 0
  have e1 := h 1
  have e0' := h' 0
  have e1' := h' 1
  fin_cases i
  · exact add_mem e0 e0'
  · exact sub_mem (add_mem (add_mem e1 e1') (Submodule.smul_mem _ _ (hw.T e0' rfl)))
      (Submodule.smul_mem _ _ (hw.T e0 rfl))
  · exact add_mem (add_mem (sub_mem (add_mem (add_mem (add_mem (h 2) (h' 2)) (Submodule.smul_mem _ _
      (sub_mem (hw.prod e0 (hw.T e0' rfl) rfl) (hw.prod (hw.T e0 rfl) e0' rfl))))
      (Submodule.smul_mem _ _ (hw.T e1' rfl))) (Submodule.smul_mem _ _ (hw.T e1 rfl)))
      (Submodule.smul_mem _ _ (hw.T (hw.T e0 rfl) rfl))) (Submodule.smul_mem _ _ (hw.T (hw.T e0' rfl) rfl))

/-- The weights of the sum of the first `m` triples. -/
theorem joinAll {s : K} {ψ : ℕ → K} {t : ℕ → Fin 3 → W} : ∀ {m : ℕ},
    (∀ l < m, ∀ i : Fin 3, t l i ∈ w (2 * (i + 1))) → ∀ i : Fin 3, joinAll s ψ t m i ∈ w (2 * (i + 1))
  | 0, _, _ => zero_mem _
  | m + 1, h, i => hw.join (h m (Nat.lt_succ_self m)) (joinAll fun l hl => h l (hl.trans (Nat.lt_succ_self m))) _ _ _ i

/-- The weights of the triple of the column `m`, if the fields `G r s` for the rows `r`, `s` of this column have the
weight one. -/
theorem tripleOf {G : Row n I → Row n I → W} {m : ℕ}
    (hG : ∀ r s, (col q r : ℕ) = m → (col q s : ℕ) = m → G r s ∈ w 2) (i : Fin 3) :
    tripleOf p q Ψ G m i ∈ w (2 * (i + 1)) := by
  unfold Hook.tripleOf
  split_ifs with h h'
  · subst h
    exact hw.blockTriple (fun x => hG _ _ (by rcases x.1 with _ | a <;> rfl) (by rcases x.2 with _ | a <;> rfl)) i
  · exact hw.boson (Submodule.smul_mem _ _ (hG _ _ rfl rfl)) Ψ i
  · exact hw.boson (Submodule.smul_mem _ _ (zero_mem _)) Ψ i

end IsWeightFamily

end W1Infinity.BRST
