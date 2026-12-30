module

public import RectangularW.Miura.Operator
public import VertexAlgebraTools.Constructions.BoundedSequences

/-!
# The filtration of the affine vertex algebras by the weight

Let `g : ι → V` be a family of vectors with positive weights, such that all singular products of two of them are words
of the expected weight (`WtBound`). Then the spans of the words of weight at most `n` form a filtration of the vertex
algebra (`VertexFiltration.ofWords` in `VertexAlgebraTools.Constructions.BoundedSequences`).

The application is the vertex algebra `AffineCopies I α` of countably many copies of the affine vertex algebra of
`𝔤𝔩(I)`, where all currents have the weight one (`weightFiltration`). The coefficient `Uₛ` of the matrix Miura
operator has the weight `s` for every number of factors (`miura_mem`).
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I]

/-- All currents as one family. -/
def curGen (α : R) (x : ℕ × I × I) : AffineCopies I α := cur α x.1 x.2.1 x.2.2

/-- The singular products of the currents. -/
theorem curGen_wtBound (α : R) (Δ : ℕ) : WtBound R (curGen (I := I) α) (fun _ => 1) Δ where
  pos _ := Nat.one_pos
  pole := by
    rintro ⟨i, a, b⟩ ⟨j, c, d⟩ n _
    have hg : ∀ (i : ℕ) (a b : I), n = 0 →
        cur α i a b ∈ wtSpan R (curGen (I := I) α) (fun _ => 1) (((1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) - n - 1) (1 + 1 - 1) :=
      fun i a b hn => gen_mem_wtSpan (R := R) (g := curGen α) (wt := fun _ => 1) (i, a, b) (by subst hn; simp) le_rfl
    change prod (𝕜 := R) (n : ℤ) (cur α i a b) (cur α j c d) ∈ _
    by_cases h : i = j
    · subst h
      rw [cur_prod]
      split_ifs with h0 h1
      · exact sub_mem (Submodule.smul_mem _ _ (hg _ _ _ h0)) (Submodule.smul_mem _ _ (hg _ _ _ h0))
      · subst h1; exact Submodule.smul_mem _ _ (vac_mem_wtSpan (by simp))
      · exact zero_mem _
    · rw [cur_ne α h]; exact zero_mem _

variable (I) in
/-- **The filtration by the conformal weight** of the copies of the affine vertex algebra. -/
def weightFiltration (α : R) : VertexFiltration R (AffineCopies I α) :=
  VertexFiltration.ofWords (curGen α) (fun _ => 1) (curGen_wtBound α)

/-- The currents have the weight one. -/
theorem cur_mem (α : R) (i : ℕ) (a b : I) : cur α i a b ∈ (weightFiltration I α).F 1 :=
  gen_mem_wtSpan (R := R) (g := curGen α) (wt := fun _ => 1) (i, a, b) le_rfl le_rfl

/-- The coefficient `Uₛ` of the Miura operator has the weight `s`. -/
theorem miura_mem [Fintype I] (α : R) (L s : ℕ) (a b : I) : miura α L s a b ∈ (weightFiltration I α).F s := by
  induction L generalizing s a b with
  | zero =>
    cases s with
    | zero => rw [miura_zero]; exact Submodule.smul_mem _ _ (weightFiltration I α).vac_mem
    | succ s => rw [miura_zero_succ]; exact zero_mem _
  | succ L ih =>
    cases s with
    | zero => rw [miura_zero]; exact Submodule.smul_mem _ _ (weightFiltration I α).vac_mem
    | succ s =>
      rw [miura_succ]
      refine sub_mem (add_mem (ih _ _ _) (sum_mem fun e _ => ?_)) (Submodule.smul_mem _ _ ?_)
      · exact (weightFiltration I α).mono (by push_cast; omega) ((weightFiltration I α).prod_mem (-1) (cur_mem α L a e)
          (ih s e b))
      · exact (weightFiltration I α).mono (by push_cast; omega) ((weightFiltration I α).T_mem (ih s a b))

end RectangularW
