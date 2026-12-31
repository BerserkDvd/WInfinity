module

public import RectangularW.Super.Miura.Operator
public import VertexAlgebraTools.Constructions.BoundedSequences

/-!
# The filtration of the affine vertex superalgebras by the weight

Let `p` be the parities of the elements of a set `I` of matrix indices. In the vertex superalgebra `AffineCopies p α` of
countably many copies of the affine vertex superalgebra of `𝔤𝔩(I)` all currents `J^{ab} = (-1)^{|b|} E_ab` have the
weight one. The spans of the words of weight at most `n` in the currents form a filtration (`weightFiltration`). It is
compatible with the parity: the even and the odd part of a vector have at most its weight, because every current is even
or odd. The coefficient `Uₛ` of the matrix Miura operator has the weight `s` for every number of factors (`miura_mem`).

For even indices this is the filtration of `RectangularW.Miura.Filtration`.
-/

@[expose] public section

noncomputable section

namespace RectangularW.Super

open VertexAlgebraTools VertexSuperAlgebra

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] (p : I → Parity) (α : R)

/-- All currents as one family. -/
def curGen (x : ℕ × I × I) : AffineCopies p α := cur p α x.1 x.2.1 x.2.2

/-- The singular products of the currents. -/
theorem curGen_wtBound (Δ : ℕ) : WtBound R (curGen p α) (fun _ => 1) Δ where
  pos _ := Nat.one_pos
  pole := by
    rintro ⟨i, a, b⟩ ⟨j, c, d⟩ n _
    have hg : ∀ (i : ℕ) (a b : I), n = 0 →
        cur p α i a b ∈ wtSpan R (curGen p α) (fun _ => 1) (((1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) - n - 1) (1 + 1 - 1) :=
      fun i a b hn => gen_mem_wtSpan (R := R) (g := curGen p α) (wt := fun _ => 1) (i, a, b) (by subst hn; simp) le_rfl
    change prod (𝕜 := R) (n : ℤ) (cur p α i a b) (cur p α j c d) ∈ _
    by_cases h : i = j
    · subst h
      rw [cur_prod]
      split_ifs with h0 h1
      · exact Submodule.smul_mem _ _
          (sub_mem (Submodule.smul_mem _ _ (hg _ _ _ h0)) (Submodule.smul_mem _ _ (hg _ _ _ h0)))
      · subst h1; exact Submodule.smul_mem _ _ (vac_mem_wtSpan (by simp))
      · exact zero_mem _
    · rw [cur_ne p α h]; exact zero_mem _

/-- **The filtration by the conformal weight** of the copies of the affine vertex superalgebra. -/
def weightFiltration : VertexFiltration R (AffineCopies p α) :=
  VertexFiltration.ofHomogeneousWords (curGen p α) (fun _ => 1) (curGen_wtBound p α) fun x => ⟨_, cur_homog p α x.1 _ _⟩

/-- The filtration is compatible with the parity. -/
instance : (weightFiltration p α).IsGraded :=
  inferInstanceAs (VertexFiltration.ofHomogeneousWords (curGen p α) _ _ _).IsGraded

/-- The currents have the weight one. -/
theorem cur_mem (i : ℕ) (a b : I) : cur p α i a b ∈ (weightFiltration p α).F 1 :=
  gen_mem_wtSpan (R := R) (g := curGen p α) (wt := fun _ => 1) (i, a, b) le_rfl le_rfl

/-- The coefficient `Uₛ` of the Miura operator has the weight `s`. -/
theorem miura_mem [Fintype I] (L s : ℕ) (a b : I) : miura p α L s a b ∈ (weightFiltration p α).F s := by
  induction L generalizing s a b with
  | zero =>
    cases s with
    | zero => rw [miura_zero]; exact Submodule.smul_mem _ _ (weightFiltration p α).vac_mem
    | succ s => rw [miura_zero_succ]; exact zero_mem _
  | succ L ih =>
    cases s with
    | zero => rw [miura_zero]; exact Submodule.smul_mem _ _ (weightFiltration p α).vac_mem
    | succ s =>
      rw [miura_succ]
      refine sub_mem (add_mem (ih _ _ _) (sum_mem fun e _ => ?_)) (Submodule.smul_mem _ _ ?_)
      · exact (weightFiltration p α).mono (by push_cast; omega)
          ((weightFiltration p α).prod_mem (-1) (cur_mem p α L a e) (ih s e b))
      · exact (weightFiltration p α).mono (by push_cast; omega) ((weightFiltration p α).T_mem (ih s a b))

end RectangularW.Super
