module

public import W1Infinity.BRST.Hook.Hat
public import W1Infinity.BRST.LineOperators.Columns.ColumnSplit
public import VertexAlgebraTools.OperatorProducts.TensorProducts
public import VertexAlgebraTools.Constructions.SuperTensorHomomorphisms
public import VertexAlgebraTools.WeylModules.Sublists

/-!
# The projection to two groups of columns

The matrix units `E_rs` of degree `≤ 0`, that is with `col r ≥ col s`, span the subalgebra `𝔭` of `𝔤𝔩(M+n|L)`. Let the
columns be divided into two groups (`ColumnSplit`). The matrix units of `𝔭` with two rows in the same group of columns
span the direct sum `𝔭₁ ⊕ 𝔭₂` of the corresponding algebras for the two groups, and the map that sends the other matrix
units to zero is a homomorphism `𝔭 → 𝔭₁ ⊕ 𝔭₂`. This file contains the consequence for the operator products of the
hatted currents `Ê_rs`, `col r ≥ col s`, and of the ghosts `c^{rs}`, `col r < col s`.

* `ColumnSplit.gen_isSublist`: the operator products of the hatted currents and the ghosts with two rows in the same
  group are those of the two groups. Fields of different groups have regular operator products.
* `ColumnSplit.hasOPE`: **the projection to the two groups.** Let `φ₁`, `φ₂` be fields with the operator products of the
  hatted currents and the ghosts of the two groups, in two vertex superalgebras `W₁`, `W₂`. Then the fields `φ₁(a) ⊗ 1`
  and `1 ⊗ φ₂(b)`, together with zero for the matrix units with rows in different groups, have the operator products of
  the hatted currents and the ghosts of all columns.
* `ColumnSplit.family`: the family of these fields.

*Proof.* If the current `Ê_ru` occurs in the product of `Ê_rs` and `Ê_su`, then `col r ≥ col s ≥ col u`. So if `r` and
`u` belong to the same group, then `s` belongs to it, too. The same is true for the products of a current and a ghost.
So a generator of one of the groups occurs only in the products of two generators of the same group. The double pole of
`Ê_rs` and `Ê_tu` vanishes unless all four rows belong to the same column. Therefore one can map the generators with
rows in different groups to zero (`LinearOPE.IsSublist.extendZero`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open VertexAlgebraTools VertexSuperAlgebra
open scoped TensorProduct

namespace Hook

open LinearOPE

namespace ColumnSplit

variable {I I₁ I₂ : Type*} {n n₁ n₂ : ℕ} {p : I → Parity} {q : Fin n} {p₁ : I₁ → Parity} {q₁ : Fin n₁}
  {p₂ : I₂ → Parity} {q₂ : Fin n₂} (S : ColumnSplit p q p₁ q₁ p₂ q₂)

/-- The rows of the generators of the first group. -/
private theorem le_col_gen_inl (a : Neg I₁ q₁ ⊕ Pos I₁ q₁) : n₂ ≤ col q (rowPair (S.gen (.inl a))).1 := by
  rcases a with a | a <;> exact (S.exists_inl_iff _).mp ⟨_, rfl⟩

/-- The rows of the generators of the second group. -/
private theorem not_le_col_gen_inr (b : Neg I₂ q₂ ⊕ Pos I₂ q₂) : ¬ n₂ ≤ col q (rowPair (S.gen (.inr b))).1 := by
  rcases b with b | b <;> exact not_le.mpr ((S.exists_inr_iff _).mp ⟨_, rfl⟩)

/-! ### The coefficients of the operator products -/

variable [Fintype I] [DecidableEq I] [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] {K : Type*} [Field K]

include S in
omit [DecidableEq I] [DecidableEq I₁] [DecidableEq I₂] in
/-- The superdimension of a column of the first group. -/
private theorem columnDim_inl (r : Row n₁ I₁) :
    columnDim (K := K) p q (col q (S.rows (.inl r))) = columnDim p₁ q₁ (col q₁ r) := by
  rw [columnDim_eq_sum, columnDim_eq_sum, ← S.rows.sum_comp, Fintype.sum_sum_type]
  simp only [Fin.ext_iff, S.col_inl, S.col_inr, S.par_inl, S.par_inr, Nat.add_left_cancel_iff]
  refine add_eq_left.mpr (Finset.sum_eq_zero fun s _ => ite_eq_right ?_)
  have := (col q₂ s).2
  omega

include S in
omit [DecidableEq I] [DecidableEq I₁] [DecidableEq I₂] in
/-- The superdimension of a column of the second group. -/
private theorem columnDim_inr (r : Row n₂ I₂) :
    columnDim (K := K) p q (col q (S.rows (.inr r))) = columnDim p₂ q₂ (col q₂ r) := by
  rw [columnDim_eq_sum, columnDim_eq_sum, ← S.rows.sum_comp, Fintype.sum_sum_type]
  simp only [Fin.ext_iff, S.col_inl, S.col_inr, S.par_inl, S.par_inr]
  refine add_eq_right.mpr (Finset.sum_eq_zero fun s _ => ite_eq_right ?_)
  have := (col q₂ r).2
  omega

/-- The structure constants of the bracket of matrix units. -/
private theorem f_eq {R : Type*} [Fintype R] [DecidableEq R] (p : R → Parity) (x y z : R × R) :
    (GeneralLinear.gl K p).f x y z = (if x.2 = y.1 ∧ x.1 = z.1 ∧ y.2 = z.2 then 1 else 0) -
      Parity.koszulSign K (p x.1 + p x.2) (p y.1 + p y.2) * if y.2 = x.1 ∧ y.1 = z.1 ∧ x.2 = z.2 then 1 else 0 := rfl

/-- The matrix units in a bracket. -/
private theorem of_f_ne_zero {R : Type*} [Fintype R] [DecidableEq R] {p : R → Parity} {x y z : R × R}
    (h : (GeneralLinear.gl K p).f x y z ≠ 0) :
    x.2 = y.1 ∧ x.1 = z.1 ∧ y.2 = z.2 ∨ y.2 = x.1 ∧ y.1 = z.1 ∧ x.2 = z.2 := by
  by_contra h1
  rw [not_or] at h1
  exact h (by rw [f_eq, ite_eq_right h1.1, ite_eq_right h1.2, mul_zero, sub_zero])

omit [Fintype I] [Fintype I₁] [Fintype I₂] [DecidableEq I] [DecidableEq I₁] [DecidableEq I₂] in
/-- Rows of different groups are different. -/
private theorem rows_eq (x y : Row n₁ I₁ ⊕ Row n₂ I₂) : (S.rows x = S.rows y) = (x = y) :=
  propext S.rows.injective.eq_iff

omit [Fintype I₂] [DecidableEq I₂] in
/-- The brackets of the matrix units of the first group. -/
private theorem f_inl (a b c d e f : Row n₁ I₁) : (GeneralLinear.gl K (rowParity (n := n) p)).f
    (S.rows (.inl a), S.rows (.inl b)) (S.rows (.inl c), S.rows (.inl d)) (S.rows (.inl e), S.rows (.inl f)) =
      (GeneralLinear.gl K (rowParity (n := n₁) p₁)).f (a, b) (c, d) (e, f) := by
  simp only [f_eq, S.rows_eq, Sum.inl.injEq, S.par_inl]

omit [Fintype I₁] [DecidableEq I₁] in
/-- The brackets of the matrix units of the second group. -/
private theorem f_inr (a b c d e f : Row n₂ I₂) : (GeneralLinear.gl K (rowParity (n := n) p)).f
    (S.rows (.inr a), S.rows (.inr b)) (S.rows (.inr c), S.rows (.inr d)) (S.rows (.inr e), S.rows (.inr f)) =
      (GeneralLinear.gl K (rowParity (n := n₂) p₂)).f (a, b) (c, d) (e, f) := by
  simp only [f_eq, S.rows_eq, Sum.inr.injEq, S.par_inr]

section Coefficients

variable (Ψ : K)

/-- The coefficients of the hatted currents in the product of two hatted currents. -/
private theorem lin_inl_inl_inl (x y z : Neg I q) :
    (extOPE p q Ψ).lin (.inl x) (.inl y) (.inl z) = (GeneralLinear.gl K (rowParity p)).f x.1 y.1 z.1 :=
  (Finsupp.mapDomain_apply_of_injective Sum.inl_injective _ _).trans
    (GeneralLinear.glBracket_apply K (rowParity (n := n) p) x.1 y.1 z.1)

/-- The product of two hatted currents contains no ghosts. -/
private theorem lin_inl_inl_inr (x y : Neg I q) (a : Pos I q) :
    (extOPE p q Ψ).lin (.inl x) (.inl y) (.inr a) = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ fun ⟨_, h⟩ => Sum.inl_ne_inr h

omit [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] in
/-- **The generators in a product.** The generators `x` and `y` both belong to one of the two groups if and only if this
is true for the generators `z` in their product. In this case all three belong to the same group. -/
private theorem range_of_lin_ne_zero {x y z : Neg I q ⊕ Pos I q} (h : (extOPE p q Ψ).lin x y z ≠ 0) :
    (x ∈ Set.range S.gen ∧ y ∈ Set.range S.gen ↔ z ∈ Set.range S.gen) ∧ (z ∈ Set.range S.gen →
      (n₂ ≤ col q (rowPair x).1 ↔ n₂ ≤ col q (rowPair y).1) ∧
        (n₂ ≤ col q (rowPair x).1 ↔ n₂ ≤ col q (rowPair z).1)) := by
  simp only [S.mem_range_gen]
  -- the columns of the rows of three matrix units, where the third one occurs in the bracket of the other two
  have key : ∀ x y z : Row n I × Row n I, (GeneralLinear.gl K (rowParity (n := n) p)).f x y z ≠ 0 →
      ((col q x.2 : ℕ) = col q y.1 ∧ (col q x.1 : ℕ) = col q z.1 ∧ (col q y.2 : ℕ) = col q z.2) ∨
        (col q y.2 : ℕ) = col q x.1 ∧ (col q y.1 : ℕ) = col q z.1 ∧ (col q x.2 : ℕ) = col q z.2 := fun x y z h => by
    rcases of_f_ne_zero h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨by rw [h1], by rw [h2], by rw [h3]⟩
    · exact Or.inr ⟨by rw [h1], by rw [h2], by rw [h3]⟩
  rcases x with ⟨x, hx⟩ | ⟨x, hx⟩ <;> rcases y with ⟨y, hy⟩ | ⟨y, hy⟩ <;> rcases z with ⟨z, hz⟩ | ⟨z, hz⟩
  · have h' : (GeneralLinear.gl K (rowParity (n := n) p)).f x y z ≠ 0 := fun h0 => h
      ((lin_inl_inl_inl Ψ ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩).trans h0)
    unfold deg at hx hy hz
    rcases key _ _ _ h' with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> dsimp only [rowPair, Sum.elim_inl] <;> omega
  · exact absurd (lin_inl_inl_inr Ψ _ _ _) h
  · exact absurd rfl h
  · have h' : (GeneralLinear.gl K (rowParity (n := n) p)).f x z y ≠ 0 := fun h0 => h
      ((congrArg (fun t => -(_ * t)) h0).trans (by rw [mul_zero, _root_.neg_zero]))
    unfold deg at hx hy hz
    rcases key _ _ _ h' with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> dsimp only [rowPair, Sum.elim_inl, Sum.elim_inr] <;> omega
  · exact absurd rfl h
  · have h' : (GeneralLinear.gl K (rowParity (n := n) p)).f y z x ≠ 0 := fun h0 => h
      ((congrArg (fun t => _ * t) h0).trans (mul_zero _))
    unfold deg at hx hy hz
    rcases key _ _ _ h' with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> dsimp only [rowPair, Sum.elim_inl, Sum.elim_inr] <;> omega
  · exact absurd rfl h
  · exact absurd rfl h

omit [Fintype I₂] [DecidableEq I₂] in
/-- The products of two generators of the first group. -/
private theorem lin_gen_inl (a b c : Neg I₁ q₁ ⊕ Pos I₁ q₁) :
    (extOPE p q Ψ).lin (S.gen (.inl a)) (S.gen (.inl b)) (S.gen (.inl c)) = (extOPE p₁ q₁ Ψ).lin a b c := by
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c
  · refine (lin_inl_inl_inl Ψ _ _ _).trans (Eq.trans ?_ (lin_inl_inl_inl Ψ _ _ _).symm)
    exact S.f_inl _ _ _ _ _ _
  · exact (lin_inl_inl_inr Ψ _ _ _).trans (lin_inl_inl_inr Ψ _ _ _).symm
  · rfl
  · refine congrArg (-·) (congrArg₂ (· * ·) ?_ (S.f_inl _ _ _ _ _ _))
    change Parity.koszulSign K (rowParity p _ + rowParity p _) (rowParity p _ + rowParity p _) = _
    rw [S.par_inl, S.par_inl, S.par_inl, S.par_inl]
    rfl
  · rfl
  · refine congrArg₂ (fun a b : K => a * b) ?_ (S.f_inl _ _ _ _ _ _)
    change sgn K (rowParity p _ + rowParity p _) = _
    rw [S.par_inl, S.par_inl]
    rfl
  · rfl
  · rfl

omit [Fintype I₁] [DecidableEq I₁] in
/-- The products of two generators of the second group. -/
private theorem lin_gen_inr (a b c : Neg I₂ q₂ ⊕ Pos I₂ q₂) :
    (extOPE p q Ψ).lin (S.gen (.inr a)) (S.gen (.inr b)) (S.gen (.inr c)) = (extOPE p₂ q₂ Ψ).lin a b c := by
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c
  · refine (lin_inl_inl_inl Ψ _ _ _).trans (Eq.trans ?_ (lin_inl_inl_inl Ψ _ _ _).symm)
    exact S.f_inr _ _ _ _ _ _
  · exact (lin_inl_inl_inr Ψ _ _ _).trans (lin_inl_inl_inr Ψ _ _ _).symm
  · rfl
  · refine congrArg (-·) (congrArg₂ (· * ·) ?_ (S.f_inr _ _ _ _ _ _))
    change Parity.koszulSign K (rowParity p _ + rowParity p _) (rowParity p _ + rowParity p _) = _
    rw [S.par_inr, S.par_inr, S.par_inr, S.par_inr]
    rfl
  · rfl
  · refine congrArg₂ (fun a b : K => a * b) ?_ (S.f_inr _ _ _ _ _ _)
    change sgn K (rowParity p _ + rowParity p _) = _
    rw [S.par_inr, S.par_inr]
    rfl
  · rfl
  · rfl

/-- If the form does not vanish on two matrix units, then all rows belong to the same column. -/
private theorem col_of_columnForm_ne_zero {x y : Row n I × Row n I} (h : columnForm p q Ψ x y ≠ 0) :
    (col q x.1 : ℕ) = col q x.2 ∧ (col q x.1 : ℕ) = col q y.1 ∧ (col q x.1 : ℕ) = col q y.2 := by
  by_contra h1
  refine h (ite_eq_right fun h2 => h1 ?_)
  obtain ⟨h3, h4, h5⟩ := h2
  unfold deg at h3 h4
  rw [h5] at h3 ⊢
  omega

omit [DecidableEq I₂] in
/-- The form on the matrix units of the first group. -/
private theorem columnForm_inl (a b c d : Row n₁ I₁) :
    columnForm p q Ψ (S.rows (.inl a), S.rows (.inl b)) (S.rows (.inl c), S.rows (.inl d)) =
      columnForm p₁ q₁ Ψ (a, b) (c, d) := by
  have h : ∀ r s, (col q (S.rows (.inl r)) = col q (S.rows (.inl s))) = (col q₁ r = col q₁ s) := fun r s => by
    rw [Fin.ext_iff, Fin.ext_iff, S.col_inl, S.col_inl, Nat.add_left_cancel_iff]
  simp only [columnForm, S.deg_inl, S.columnDim_inl, strForm, strace, S.rows_eq, Sum.inl.injEq, S.par_inl, h]

omit [DecidableEq I₁] in
/-- The form on the matrix units of the second group. -/
private theorem columnForm_inr (a b c d : Row n₂ I₂) :
    columnForm p q Ψ (S.rows (.inr a), S.rows (.inr b)) (S.rows (.inr c), S.rows (.inr d)) =
      columnForm p₂ q₂ Ψ (a, b) (c, d) := by
  have h : ∀ r s, (col q (S.rows (.inr r)) = col q (S.rows (.inr s))) = (col q₂ r = col q₂ s) := fun r s => by
    rw [Fin.ext_iff, Fin.ext_iff, S.col_inr, S.col_inr]
  simp only [columnForm, S.deg_inr, S.columnDim_inr, strForm, strace, S.rows_eq, Sum.inr.injEq, S.par_inr, h]

omit [DecidableEq I₂] [Fintype I₂] in
/-- The parities of the generators of the first group. -/
theorem par_gen_inl (a : Neg I₁ q₁ ⊕ Pos I₁ q₁) :
    (extOPE p q Ψ).par (S.gen (.inl a)) = (extOPE p₁ q₁ Ψ).par a := by
  rcases a with a | a
  · exact congrArg₂ (· + ·) (S.par_inl _) (S.par_inl _)
  · exact congrArg (· + Parity.odd) (congrArg₂ (· + ·) (S.par_inl _) (S.par_inl _))

omit [DecidableEq I₁] [Fintype I₁] in
/-- The parities of the generators of the second group. -/
theorem par_gen_inr (b : Neg I₂ q₂ ⊕ Pos I₂ q₂) :
    (extOPE p q Ψ).par (S.gen (.inr b)) = (extOPE p₂ q₂ Ψ).par b := by
  rcases b with b | b
  · exact congrArg₂ (· + ·) (S.par_inr _) (S.par_inr _)
  · exact congrArg (· + Parity.odd) (congrArg₂ (· + ·) (S.par_inr _) (S.par_inr _))

/-- **The generators of the two groups are a sublist.** The operator products of the hatted currents and the ghosts with
two rows in the same group of columns are those of the union of the lists for the two groups. In the union the products
of generators of different groups are regular. -/
theorem gen_isSublist : IsSublist ((extOPE p₁ q₁ Ψ).sum (extOPE p₂ q₂ Ψ)) (extOPE p q Ψ) S.gen := by
  have hinl := S.le_col_gen_inl
  have hinr := S.not_le_col_gen_inr
  refine ⟨?_, fun a b => Finsupp.ext fun x => ?_, ?_, ?_⟩
  · rintro (a | a)
    · exact (S.par_gen_inl Ψ a).symm
    · exact (S.par_gen_inr Ψ a).symm
  · by_cases hx : x ∈ Set.range S.gen
    · obtain ⟨c, rfl⟩ := hx
      rw [Finsupp.mapDomain_apply_of_injective S.gen_injective]
      -- generators of different groups do not occur in the same product
      have h0 := or_iff_not_imp_right.mpr fun h : (extOPE p q Ψ).lin (S.gen a) (S.gen b) (S.gen c) ≠ 0 =>
        (S.range_of_lin_ne_zero Ψ h).2 ⟨c, rfl⟩
      rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c
      · exact (S.lin_gen_inl Ψ a b c).trans (Finsupp.mapDomain_apply_of_injective Sum.inl_injective _ _).symm
      · refine Eq.trans ?_ (Finsupp.mapDomain_of_notMem_range _ _ fun ⟨_, h⟩ => Sum.inl_ne_inr h).symm
        exact h0.resolve_left fun h => hinr c (h.2.mp (hinl a))
      · exact h0.resolve_left fun h => hinr b (h.1.mp (hinl a))
      · exact h0.resolve_left fun h => hinr b (h.1.mp (hinl a))
      · exact h0.resolve_left fun h => hinr a (h.1.mpr (hinl b))
      · exact h0.resolve_left fun h => hinr a (h.1.mpr (hinl b))
      · refine Eq.trans ?_ (Finsupp.mapDomain_of_notMem_range _ _ fun ⟨_, h⟩ => Sum.inr_ne_inl h).symm
        exact h0.resolve_left fun h => hinr a (h.2.mpr (hinl c))
      · exact (S.lin_gen_inr Ψ a b c).trans (Finsupp.mapDomain_apply_of_injective Sum.inr_injective _ _).symm
    · rw [Finsupp.mapDomain_of_notMem_range _ _ hx]
      by_contra h3
      exact hx ((S.range_of_lin_ne_zero Ψ h3).1.mp ⟨⟨a, rfl⟩, b, rfl⟩)
  · rintro (a | a) (b | b) <;> rfl
  · -- the form vanishes on two matrix units of different groups
    have h5 : ∀ a b, ¬ (n₂ ≤ col q (rowPair (S.gen a)).1 ↔ n₂ ≤ col q (rowPair (S.gen b)).1) →
        0 = (extOPE p q Ψ).double (S.gen a) (S.gen b) := fun a b h5 => by
      revert h5
      rcases S.gen a with x | x <;> rcases S.gen b with y | y <;> intro h5
      · by_contra h6
        have h7 := col_of_columnForm_ne_zero Ψ (Ne.symm h6)
        refine h5 ?_
        dsimp only [rowPair, Sum.elim_inl]
        rw [h7.2.1]
      all_goals rfl
    rintro (a | a) (b | b)
    · rcases a with a | a <;> rcases b with b | b
      · exact (S.columnForm_inl Ψ _ _ _ _).symm
      all_goals rfl
    · exact h5 _ _ fun h => hinr b (h.mp (hinl a))
    · exact h5 _ _ fun h => hinr a (h.mpr (hinl b))
    · rcases a with a | a <;> rcases b with b | b
      · exact (S.columnForm_inr Ψ _ _ _ _).symm
      all_goals rfl

end Coefficients

/-! ### The projection -/

section Projection

variable [Algebra ℚ K] {Ψ : K} {W₁ W₂ : Type*} [AddCommGroup W₁] [Module K W₁] [VertexSuperAlgebra K W₁]
  [AddCommGroup W₂] [Module K W₂] [VertexSuperAlgebra K W₂] {φ₁ : Neg I₁ q₁ ⊕ Pos I₁ q₁ → W₁}
  {φ₂ : Neg I₂ q₂ ⊕ Pos I₂ q₂ → W₂}

/-- The fields for the projection to the two groups: `φ₁(a) ⊗ 1` for a generator `a` of the first group, `1 ⊗ φ₂(b)` for
a generator `b` of the second group, and zero for the other generators. -/
def family (φ₁ : Neg I₁ q₁ ⊕ Pos I₁ q₁ → W₁) (φ₂ : Neg I₂ q₂ ⊕ Pos I₂ q₂ → W₂) : Neg I q ⊕ Pos I q → W₁ ⊗[K] W₂ :=
  Function.extend S.gen (Sum.elim (fun a => VertexAlgebraTools.tensorInlHom (𝕜 := K) (φ₁ a))
    fun b => VertexAlgebraTools.tensorInrHom (𝕜 := K) (φ₂ b)) 0

/-- **The projection to the two groups of columns.** If the fields `φ₁` and `φ₂` have the operator products of the
hatted currents and the ghosts of the two groups, then the fields `φ₁(a) ⊗ 1` and `1 ⊗ φ₂(b)`, together with zero for
the matrix units with rows in different groups, have the operator products of the hatted currents and the ghosts of all
columns. -/
theorem hasOPE (h₁ : HasOPE (extOPE p₁ q₁ Ψ) φ₁) (h₂ : HasOPE (extOPE p₂ q₂ Ψ) φ₂) :
    HasOPE (extOPE p q Ψ) (S.family (K := K) φ₁ φ₂) := by
  have h : HasOPE ((extOPE p₁ q₁ Ψ).sum (extOPE p₂ q₂ Ψ))
      (Sum.elim (fun a => VertexAlgebraTools.tensorInlHom (𝕜 := K) (W := W₂) (φ₁ a))
        fun b => VertexAlgebraTools.tensorInrHom (𝕜 := K) (V := W₁) (φ₂ b)) :=
    (h₁.map _).sum (h₂.map _) fun a b n => VertexAlgebraTools.tensor_prod_left_right_nonneg (Int.natCast_nonneg n) _ _
  refine (S.gen_isSublist Ψ).extendZero S.gen_injective (fun x y c hxy => ?_) (fun _ _ _ => rfl) (fun x y hxy => ?_) h
  · -- a generator of one of the groups occurs only in the products of two generators of this group
    by_contra h3
    have h4 := (S.range_of_lin_ne_zero Ψ h3).1.mpr ⟨c, rfl⟩
    exact hxy.elim (fun h => h h4.1) fun h => h h4.2
  · -- the form vanishes unless all rows belong to the same column
    rcases x with x | x <;> rcases y with y | y
    · by_contra h6
      have h7 := col_of_columnForm_ne_zero Ψ h6
      simp only [S.mem_range_gen, rowPair, Sum.elim_inl] at hxy
      omega
    all_goals rfl

omit [Fintype I] [DecidableEq I] [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] in
/-- The field for a generator of the first group. -/
theorem family_inl (a : Neg I₁ q₁ ⊕ Pos I₁ q₁) :
    S.family (K := K) φ₁ φ₂ (S.gen (.inl a)) = VertexAlgebraTools.tensorInlHom (𝕜 := K) (φ₁ a) :=
  S.gen_injective.extend_apply _ _ (.inl a)

omit [Fintype I] [DecidableEq I] [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] in
/-- The field for a generator of the second group. -/
theorem family_inr (b : Neg I₂ q₂ ⊕ Pos I₂ q₂) :
    S.family (K := K) φ₁ φ₂ (S.gen (.inr b)) = VertexAlgebraTools.tensorInrHom (𝕜 := K) (φ₂ b) :=
  S.gen_injective.extend_apply _ _ (.inr b)

omit [Fintype I] [DecidableEq I] [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] in
/-- The field for a generator with rows in different groups is zero. -/
theorem family_eq_zero {x : Neg I q ⊕ Pos I q} (hx : x ∉ Set.range S.gen) : S.family (K := K) φ₁ φ₂ x = 0 :=
  Function.extend_apply' _ _ _ hx

omit [Fintype I] [DecidableEq I] [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] in
/-- Two homomorphisms map the fields for the projection to the fields for the images of `φ₁` and `φ₂`. -/
theorem map_family {W₁' W₂' : Type*} [AddCommGroup W₁'] [Module K W₁'] [VertexSuperAlgebra K W₁'] [AddCommGroup W₂']
    [Module K W₂'] [VertexSuperAlgebra K W₂'] (f₁ : VertexAlgHom K W₁ W₁') (f₂ : VertexAlgHom K W₂ W₂')
    (x : Neg I q ⊕ Pos I q) : superTensorHom f₁ f₂ (S.family (K := K) φ₁ φ₂ x) =
      S.family (K := K) (fun a => f₁ (φ₁ a)) (fun b => f₂ (φ₂ b)) x := by
  by_cases hx : x ∈ Set.range S.gen
  · obtain ⟨a | b, rfl⟩ := hx
    · rw [S.family_inl, S.family_inl]
      exact congrArg (f₁ (φ₁ a) ⊗ₜ[K] ·) f₂.map_vac
    · rw [S.family_inr, S.family_inr]
      exact congrArg (· ⊗ₜ[K] f₂ (φ₂ b)) f₁.map_vac
  · rw [S.family_eq_zero hx, S.family_eq_zero hx, map_zero]

end Projection

end ColumnSplit

end Hook

end W1Infinity.BRST
