module

public import W1Infinity.BRST.Hook.Hat

import VertexAlgebraTools.OperatorProducts.TensorProducts

/-!
# The projection of `𝔭` to its columns

The subalgebra `𝔭` is spanned by the matrix units `E_rs` with `col r ≥ col s`. The matrix units with `col r = col s`
span the direct sum of the general linear superalgebras `𝔤𝔩(column i)`, and the map that sends the matrix units with
`col r > col s` to zero is a homomorphism of Lie superalgebras from `𝔭` to this sum. The form of the hatted currents
is the sum of the forms of the columns. This file contains the consequences for fields.

* `columnOPE p q Ψ S`: the brackets of `𝔭`, with the form of the columns in the set `S`. For the set of all columns
  these are the operator products of the hatted currents (`hasOPE_negOPE`).
* `columnFamily_hasOPE`: let `F` be currents of the general linear superalgebra of the column `i`. The family that is
  equal to `F` for two rows in the column `i` and zero otherwise has the operator products `columnOPE p q Ψ {i}`.
* `hasOPE_union`: the sum of two families that belong to disjoint sets `S`, `S'` of columns, in the tensor product of
  two algebras, belongs to the union `S ∪ S'`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook.Miura

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (p : I → Parity)
  (q : Fin n) (Ψ : K) {W W' : Type*} [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W] [AddCommGroup W']
  [Module K W'] [VertexSuperAlgebra K W']

/-! ### The form of a set of columns -/

omit [Algebra ℚ K] in
/-- **The operator products with the form of the columns in `S`**: the brackets are those of `𝔭`, and the form is
`columnForm` for two matrix units in the same column that belongs to `S`, and zero otherwise. -/
def columnOPE (S : Finset ℕ) : LinearOPE K (Neg I q) where
  par := (negOPE p q Ψ).par
  lin := (negOPE p q Ψ).lin
  simple _ _ := 0
  double x y := if (col q x.1.1 : ℕ) ∈ S then columnForm p q Ψ x.1 y.1 else 0
  lin_par := (negOPE p q Ψ).lin_par
  simple_par _ _ _ := rfl
  double_par x y h := by
    split_ifs
    · exact (negOPE p q Ψ).double_par x y h
    · rfl

/-- For the set of all columns the operator products `columnOPE` are those of the hatted currents. -/
theorem hasOPE_negOPE {φ : Neg I q → W} (h : HasOPE (columnOPE p q Ψ (Finset.range n)) φ) :
    HasOPE (negOPE p q Ψ) φ where
  homog := h.homog
  zero := h.zero
  one x y := (h.one x y).trans (congrArg (· • _) (ite_eq_left (Finset.mem_range.mpr (col q x.1.1).2)))
  ge_two := h.ge_two

omit [Algebra ℚ K] [VertexSuperAlgebra K W] in
/-- The combination of vectors `V r s` that belongs to the bracket of two matrix units in `𝔭`. -/
private theorem linComb_lin (V : Row n I → Row n I → W) (x y : Neg I q) :
    Finsupp.linearCombination K (fun z : Neg I q => V z.1.1 z.1.2) ((negOPE p q Ψ).lin x y) =
      (if x.1.2 = y.1.1 then V x.1.1 y.1.2 else 0) -
        Parity.koszulSign K (rowParity p x.1.1 + rowParity p x.1.2) (rowParity p y.1.1 + rowParity p y.1.2) •
          (if y.1.2 = x.1.1 then V y.1.1 x.1.2 else 0) := by
  rw [← linComb_glBracket (rowParity (n := n) p) x.1 y.1 fun z => V z.1 z.2]
  change Finsupp.linearCombination K _ ((glBracket (rowParity (n := n) p) x.1 y.1).subtypeDomain _) = _
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  have h : ∀ z ∈ (glBracket (R := K) (rowParity (n := n) p) x.1 y.1).support, deg q z ≤ 0 := fun z hz => by
    rw [deg_of_mem_support p q hz]; exact add_nonpos x.2 y.2
  exact Finsupp.sum_subtypeDomain_index (p := fun z => deg q z ≤ 0) (h := fun z a => a • V z.1 z.2) h

/-! ### The currents of one column -/

/-- The family of fields for the projection of `𝔭` to the column `i`: the field `F (e r, e s)`, if the rows `r` and `s`
belong to the column `i`, and zero otherwise. Here `e` is a map from the rows to the index set of the family `F`. -/
def columnFamily {J : Type*} (i : Fin n) (e : Row n I → J) (F : J × J → W) (r s : Row n I) : W :=
  if col q r = i ∧ col q s = i then F (e r, e s) else 0

/-- **The projection to a column.** Let `e` be injective on the rows of the column `i`, and let `F` be currents of the
general linear superalgebra of this column, with the form of the hatted currents. Then the family `columnFamily` has the
operator products of `𝔭` with the form of the column `i`. The reason is that the projection of `𝔭` to the column is a
homomorphism of Lie superalgebras. -/
theorem columnFamily_hasOPE {J : Type*} [DecidableEq J] {i : Fin n} {e : Row n I → J}
    (he : ∀ r s, col q r = i → col q s = i → e r = e s → r = s) {p' : J → Parity}
    (hp : ∀ r, col q r = i → p' (e r) = rowParity p r) {F : J × J → W}
    (hF : HasOPE (glOPE p' (Ψ - columnDim p q i) 1) F) :
    HasOPE (columnOPE p q Ψ {(i : ℕ)}) fun x : Neg I q => columnFamily q i e F x.1.1 x.1.2 := by
  -- the columns of the rows of a matrix unit in `𝔭`
  have hle : ∀ x : Neg I q, (col q x.1.2 : ℕ) ≤ col q x.1.1 := fun x => by
    have h := x.2; unfold deg at h; omega
  have hiff : ∀ r s, col q r = i → col q s = i → (e r = e s ↔ r = s) := fun r s h1 h2 => ⟨he r s h1 h2, congrArg e⟩
  refine ⟨fun x => ?_, fun x y => ?_, fun x y => ?_, fun x y m hm => ?_⟩
  · by_cases hx : col q x.1.1 = i ∧ col q x.1.2 = i
    · have h := hF.homog (e x.1.1, e x.1.2)
      change proj (𝕜 := K) (p' (e x.1.1) + p' (e x.1.2)) _ = _ at h
      rw [hp _ hx.1, hp _ hx.2] at h
      rw [columnFamily, ite_eq_left hx]
      exact h
    · rw [columnFamily, ite_eq_right hx, map_zero]
  · refine Eq.trans ?_ ((congrArg (· + (0 : K) • vac (𝕜 := K)) (linComb_lin p q Ψ (columnFamily q i e F) x y)).symm)
    by_cases h : (col q x.1.1 = i ∧ col q x.1.2 = i) ∧ col q y.1.1 = i ∧ col q y.1.2 = i
    · obtain ⟨hx, hy⟩ := h
      simp only [columnFamily, hx.1, hx.2, hy.1, hy.2, and_self, ite_true]
      refine (hF.zero _ _).trans ?_
      change Finsupp.linearCombination K F (glBracket p' _ _) + _ = _
      rw [linComb_glBracket]
      simp only [hiff _ _ hx.2 hy.1, hiff _ _ hy.2 hx.1, hp _ hx.1, hp _ hx.2, hp _ hy.1, hp _ hy.2]
      rfl
    · -- if one of the matrix units does not belong to the column, the bracket has no component in the column
      have h0 : prod (𝕜 := K) 0 (columnFamily q i e F x.1.1 x.1.2) (columnFamily q i e F y.1.1 y.1.2) = 0 := by
        by_cases hx : col q x.1.1 = i ∧ col q x.1.2 = i
        · rw [columnFamily, columnFamily, ite_eq_right fun hy => h ⟨hx, hy⟩, map_zero]
        · rw [columnFamily, ite_eq_right hx, map_zero, LinearMap.zero_apply]
      have h1 := hle x
      have h2 := hle y
      have key : ∀ r s r' s' : Row n I, r' = s' → (col q s' : ℕ) ≤ col q r → (col q s : ℕ) ≤ col q r' →
          ¬ ((col q r = i ∧ col q r' = i) ∧ col q s' = i ∧ col q s = i) → columnFamily q i e F r s = 0 :=
        fun r s r' s' e1 e2 e3 e4 => ite_eq_right fun e5 => e4 (by
          subst e1
          rw [e5.1] at e2
          rw [e5.2] at e3
          have e6 : col q r' = i := Fin.ext (le_antisymm e2 e3)
          exact ⟨⟨e5.1, e6⟩, e6, e5.2⟩)
      have t1 : (if x.1.2 = y.1.1 then columnFamily q i e F x.1.1 y.1.2 else 0) = 0 :=
        ite_eq_right_iff.mpr fun e1 => key _ _ _ _ e1 (e1 ▸ h1) (e1 ▸ h2) h
      have t2 : (if y.1.2 = x.1.1 then columnFamily q i e F y.1.1 x.1.2 else 0) = 0 :=
        ite_eq_right_iff.mpr fun e1 => key _ _ _ _ e1 (e1 ▸ h2) (e1 ▸ h1) fun e2 => h ⟨e2.2, e2.1⟩
      rw [h0, t1, t2, smul_zero, sub_zero, zero_smul, add_zero]
  · change _ = (if (col q x.1.1 : ℕ) ∈ ({(i : ℕ)} : Finset ℕ) then columnForm p q Ψ x.1 y.1 else 0) • _
    by_cases h : (col q x.1.1 = i ∧ col q x.1.2 = i) ∧ col q y.1.1 = i ∧ col q y.1.2 = i
    · obtain ⟨hx, hy⟩ := h
      rw [columnFamily, columnFamily, ite_eq_left hx, ite_eq_left hy, hx.1, ite_eq_left (Finset.mem_singleton_self _),
        hF.one, columnForm, ite_eq_left ⟨by unfold deg; rw [hx.1, hx.2, sub_self],
          by unfold deg; rw [hy.1, hy.2, sub_self], hx.1.trans hy.1.symm⟩, hx.1]
      congr 1
      simp only [glOPE, strForm, strace, one_mul, hiff _ _ hx.2 hy.1, hiff _ _ hx.1 hy.2, hiff _ _ hx.1 hx.2,
        hiff _ _ hy.1 hy.2, hp _ hx.1, hp _ hy.1]
    · have h0 : prod (𝕜 := K) 1 (columnFamily q i e F x.1.1 x.1.2) (columnFamily q i e F y.1.1 y.1.2) = 0 := by
        by_cases hx : col q x.1.1 = i ∧ col q x.1.2 = i
        · rw [columnFamily, columnFamily, ite_eq_right fun hy => h ⟨hx, hy⟩, map_zero]
        · rw [columnFamily, ite_eq_right hx, map_zero, LinearMap.zero_apply]
      have h1 : (if (col q x.1.1 : ℕ) ∈ ({(i : ℕ)} : Finset ℕ) then columnForm p q Ψ x.1 y.1 else 0) = 0 := by
        refine ite_eq_right_iff.mpr fun e1 => ite_eq_right fun e2 => h ?_
        obtain ⟨e3, e4, e5⟩ := e2
        have e6 : col q x.1.1 = i := Fin.ext (Finset.mem_singleton.mp e1)
        have e7 : ∀ z : Row n I × Row n I, deg q z = 0 → col q z.2 = col q z.1 := fun z hz =>
          Fin.ext (by unfold deg at hz; omega)
        exact ⟨⟨e6, (e7 _ e3).trans e6⟩, e5.symm.trans e6, (e7 _ e4).trans (e5.symm.trans e6)⟩
      rw [h0, h1, zero_smul]
  · by_cases hx : col q x.1.1 = i ∧ col q x.1.2 = i
    · by_cases hy : col q y.1.1 = i ∧ col q y.1.2 = i
      · rw [columnFamily, columnFamily, ite_eq_left hx, ite_eq_left hy]
        exact hF.ge_two _ _ m hm
      · rw [columnFamily, columnFamily, ite_eq_right hy, map_zero]
    · rw [columnFamily, ite_eq_right hx, map_zero, LinearMap.zero_apply]

open scoped TensorProduct in
/-- **The sum over the columns.** Let `φ` and `φ'` be families of fields with the forms of two disjoint sets of columns.
Then the family `φ ⊗ 1 + 1 ⊗ φ'` has the form of the union. -/
theorem hasOPE_union {S S' : Finset ℕ} (h : Disjoint S S') {φ : Neg I q → W} {φ' : Neg I q → W'}
    (h₁ : HasOPE (columnOPE p q Ψ S) φ) (h₂ : HasOPE (columnOPE p q Ψ S') φ') :
    HasOPE (columnOPE p q Ψ (S ∪ S')) fun x => φ x ⊗ₜ[K] vac (𝕜 := K) + vac (𝕜 := K) ⊗ₜ[K] φ' x :=
  h₁.total h₂ rfl rfl rfl rfl (fun _ _ => (add_zero _).symm) fun x y => by
    change (if (col q x.1.1 : ℕ) ∈ S ∪ S' then columnForm p q Ψ x.1 y.1 else 0) =
      (if (col q x.1.1 : ℕ) ∈ S then columnForm p q Ψ x.1 y.1 else 0) +
        if (col q x.1.1 : ℕ) ∈ S' then columnForm p q Ψ x.1 y.1 else 0
    by_cases h1 : (col q x.1.1 : ℕ) ∈ S
    · rw [ite_eq_left (Finset.mem_union_left _ h1), ite_eq_left h1, ite_eq_right (Finset.disjoint_left.mp h h1),
        add_zero]
    · by_cases h2 : (col q x.1.1 : ℕ) ∈ S'
      · rw [ite_eq_left (Finset.mem_union_right _ h2), ite_eq_right h1, ite_eq_left h2, zero_add]
      · rw [ite_eq_right fun e => (Finset.mem_union.mp e).elim h1 h2, ite_eq_right h1, ite_eq_right h2, add_zero]

end W1Infinity.BRST.Hook.Miura
