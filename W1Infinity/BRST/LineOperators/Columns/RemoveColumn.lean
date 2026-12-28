module

public import W1Infinity.BRST.LineOperators.Columns.ColumnMaps
public import W1Infinity.BRST.Representations.GlOrders

import W1Infinity.BRST.Representations.GlCut
import W1Infinity.BRST.Representations.GlRelabel
import W1Infinity.BRST.LineOperators.Weights.LineLevels
import Mathlib.Algebra.CharP.Algebra

/-!
# Removing the last or the first column

Let `n ≥ 1`, let `Ψ` be irrational, `ρ` a representation of `𝔤𝔩(M+n+1|L)` of contravariant type `l`, and `σ` a
representation of `𝔤𝔩(M|L)`. This file contains homomorphisms from the line module of `ρ`, `σ` for `n + 1` columns to
the tensor product of a line module for `n` columns and of a line module for one column without rows of `I`. The latter
is the Weyl module of the affine algebra of `𝔤𝔩(1)` for a one-dimensional representation. All homomorphisms are
injective, and `W_{1+∞}` acts on the tensor product through its coproduct.

* `exists_lineMap_last`: **removing the last column**, if the rows of `I` do not belong to it:

      hookLine q Ψ ρ σ → hookLine 0 Ψ ρ₁ σ₀ ⊗ hookLine q Ψ ρ₂ σ.

  The type of `ρ₁` is the first row of `l`, and the type of `ρ₂` is `l` without the first row. The representation `σ₀`
  is the representation of the zero Lie superalgebra on a one-dimensional space.
* `exists_lineMap_first`: **removing the first column**, if the rows of `I` do not belong to it:

      hookLine (q + 1) Ψ ρ σ → hookLine q Ψ ρ₁ σ ⊗ hookLine 0 Ψ ρ₂ σ₀.

  The type of `ρ₁` is the diagram `l`, where the row with the number `M + n`, counted from zero, is cut to the length
  `L`. The type of `ρ₂` is the rest of this row.
* `ColumnSplit.last`, `ColumnSplit.first`: the decompositions of the columns that are used here.
* `ColumnSplit.exists_isLetterSplit`: for every decomposition of the columns into two groups, and for representations
  `ρ₁`, `ρ₂` of the types given by the cut of `l`, there is a projection `pr ≠ 0` from `ρ` to `ρ₁ ⊗ ρ₂`.
* `ColumnSplit.exists_isContravariant_split`: representations `ρ₁`, `ρ₂` of these types exist, for every decomposition
  of the columns.

The representations `ρ₁`, `ρ₂` are arbitrary representations of the given types with finite bases. The projection of the
representations preserves the parity only after a change of all parities of `ρ₂` by a constant, so the theorems contain
the representation `ρ₂.shift r`, which has the same type. The algebra `W_{1+∞}` acts by homomorphisms to the cosets with
the values `hookField` on `J`, `T`, `V`. They exist by `exists_hookHom`.

*Proof.* These are the theorems of `ColumnMaps` for the two decompositions. The projections of the representations exist
by the theorem on the cut of a representation of contravariant type (`GlRep.IsContravariant.exists_isCut`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE W1Inf W1Infinity.Fock
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K] {I I₀ I₁ I₂ J J₀ J₁ J₂ J' : Type*} [Fintype I] [DecidableEq I]
  [Fintype I₀] [DecidableEq I₀] [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] {n n₁ n₂ : ℕ}

namespace ColumnSplit

/-! ### The projections of the representations -/

variable {p : I → Parity} {q : Fin n} {p₁ : I₁ → Parity} {q₁ : Fin n₁} {p₂ : I₂ → Parity} {q₂ : Fin n₂}
  (S : ColumnSplit p q p₁ q₁ p₂ q₂)

/-- **Projections of representations of contravariant type.** Let `ρ` be a representation of `𝔤𝔩(M+n|L)` of
contravariant type `l`. Let `N₁`, `L₁` be the numbers of the even and odd rows in the first group of columns. Let `ρ₁`
be a representation of contravariant type `l'` for the rows of the first group, where `l'` consists of the cells of `l`
that are not in the quadrant (row `≥ N₁`, column `≥ L₁`), and let `ρ₂` be a representation of contravariant type `l''`
for the rows of the second group, where `l''` is the diagram `l` without the first `N₁` rows and `L₁` columns. The bases
of `ρ₁` and `ρ₂` are finite. After a change of all parities of `ρ₂` by a constant `r` there is a projection from `ρ` to
`ρ₁ ⊗ ρ₂` with the properties in `IsLetterSplit`. It is not zero. -/
theorem exists_isLetterSplit {l : YoungDiagram} {ρ : GlRep K (rowParity (n := n) p) J} (hρ : ρ.IsContravariant l)
    [Finite J₁] [Finite J₂] {ρ₁ : GlRep K (rowParity (n := n₁) p₁) J₁} {ρ₂ : GlRep K (rowParity (n := n₂) p₂) J₂}
    (h₁ : ρ₁.IsContravariant (outerPart l (evenCount p₁ + n₁) (oddCount p₁)))
    (h₂ : ρ₂.IsContravariant (innerPart l (evenCount p₁ + n₁) (oddCount p₁))) :
    ∃ (r : Parity) (pr : (J →₀ K) →ₗ[K] (J₁ × J₂ →₀ K)), pr ≠ 0 ∧ S.IsLetterSplit ρ ρ₁ (ρ₂.shift r) pr := by
  have : CharZero K := algebraRat.charZero K
  -- the parities of the rows of the two groups
  have e₁ : rowParity (n := n) p ∘ S.rows ∘ Sum.inl = rowParity (n := n₁) p₁ := funext S.par_inl
  have e₂ : rowParity (n := n) p ∘ S.rows ∘ Sum.inr = rowParity (n := n₂) p₂ := funext S.par_inr
  have c₁ : evenCount (rowParity (n := n) p ∘ S.rows ∘ Sum.inl) = evenCount p₁ + n₁ := by
    rw [e₁]; exact (count_rowParity p₁ n₁).1
  have c₂ : oddCount (rowParity (n := n) p ∘ S.rows ∘ Sum.inl) = oddCount p₁ := by
    rw [e₁]; exact (count_rowParity p₁ n₁).2
  -- `ρ₁` and `ρ₂` as representations for the rows of the two groups in the set of all rows
  obtain ⟨r, pr, incl, hc, h0, -⟩ := hρ.exists_isCut S.rows (ρ₁ := ρ₁.relabel (Equiv.refl _) (congrFun e₁))
    (ρ₂ := ρ₂.relabel (Equiv.refl _) (congrFun e₂)) (by rw [c₁, c₂]; exact h₁.relabel (Equiv.refl _) (congrFun e₁))
    (by rw [c₁, c₂]; exact h₂.relabel (Equiv.refl _) (congrFun e₂))
  refine ⟨r, pr, fun h => ?_, fun a b v => hc.pr_left a b v, fun a b v => ?_, h0, fun v => hc.pr_sign v⟩
  · obtain ⟨⟨j₁⟩, -⟩ := h₁.1
    obtain ⟨⟨j₂⟩, -⟩ := h₂.1
    have h3 := hc.pr_incl (Finsupp.single (j₁, j₂) 1)
    rw [h, LinearMap.zero_apply] at h3
    exact one_ne_zero (Finsupp.single_eq_zero.mp h3.symm)
  · rw [hc.pr_right, S.par_inr, S.par_inr]
    rfl

include S in
/-- **Existence of representations of the types in** `exists_isLetterSplit`: if there is a representation `ρ` of
contravariant type `l` for the rows of all columns, then there are representations of the contravariant types `l'` and
`l''` with finite bases for the rows of the two groups. -/
theorem exists_isContravariant_split {l : YoungDiagram} {ρ : GlRep K (rowParity (n := n) p) J}
    (hρ : ρ.IsContravariant l) :
    (∃ (m : ℕ) (ρ₁ : GlRep K (rowParity (n := n₁) p₁) (Fin m)),
      ρ₁.IsContravariant (outerPart l (evenCount p₁ + n₁) (oddCount p₁))) ∧
    ∃ (m : ℕ) (ρ₂ : GlRep K (rowParity (n := n₂) p₂) (Fin m)),
      ρ₂.IsContravariant (innerPart l (evenCount p₁ + n₁) (oddCount p₁)) := by
  have : CharZero K := algebraRat.charZero K
  have e₁ : rowParity (n := n) p ∘ S.rows ∘ Sum.inl = rowParity (n := n₁) p₁ := funext S.par_inl
  have e₂ : rowParity (n := n) p ∘ S.rows ∘ Sum.inr = rowParity (n := n₂) p₂ := funext S.par_inr
  have h₁ := GlRep.inHook_outerPart (rowParity (n := n₁) p₁) l
  have h₂ := GlRep.inHook_innerPart S.rows hρ.inHook
  rw [e₁, e₂] at h₂
  rw [(count_rowParity p₁ n₁).1, (count_rowParity p₁ n₁).2] at h₁ h₂
  exact ⟨GlRep.exists_isContravariant K h₁, GlRep.exists_isContravariant K h₂⟩

/-! ### The last and the first column -/

variable (p) (p₀ : I₀ → Parity) [IsEmpty I₀]

/-- **The decomposition into the last column and the other columns**, if the rows of `I` do not belong to the last
column. The last column is the first group. -/
def last (q : Fin n) : ColumnSplit p q.castSucc p₀ (0 : Fin 1) p q where
  add := rfl
  inner := Equiv.emptySum I₀ I
  par₁ a := isEmptyElim a
  par₂ _ := rfl
  col₁ a := isEmptyElim a
  col₂ _ := rfl

/-- **The decomposition into the other columns and the first column**, if the rows of `I` do not belong to the first
column. The first column is the second group. -/
def first (q : Fin n) : ColumnSplit p q.succ p q p₀ (0 : Fin 1) where
  add := Nat.add_comm 1 n
  inner := Equiv.sumEmpty I I₀
  par₁ _ := rfl
  par₂ a := isEmptyElim a
  col₁ _ := (Fin.val_succ q).trans (Nat.add_comm _ _)
  col₂ a := isEmptyElim a

end ColumnSplit

/-! ### The homomorphisms of the line modules -/

section Maps

variable {p : I → Parity} {q : Fin n} {p₀ : I₀ → Parity} [IsEmpty I₀] {Ψ : K}
  (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) {ψ₁ ψ₂ : K} {l : YoungDiagram} (σ : GlRep K p J') (σ₀ : GlRep K p₀ J₀)
  [Finite J] [Finite J₁] [Finite J₂] [Finite J'] [Unique J₀]
include hΨ

/-- **Removing the last column.** Let `Ψ` be irrational. Let `ρ` be a representation of `𝔤𝔩(M+n+1|L)` of contravariant
type `l`, and `σ` a representation of `𝔤𝔩(M|L)`, both with finite bases. The rows of `I` belong to a column `q < n`, so
they do not belong to the last one. Let `ρ₁` be a representation of `𝔤𝔩(1)` whose contravariant type is the first row of
`l`, and `ρ₂` a representation of `𝔤𝔩(M+n|L)` whose contravariant type is `l` without the first row, both with finite
bases. Let `σ₀` be the representation of the zero Lie superalgebra on a one-dimensional space. Then there is an
injective homomorphism of modules over `W_{1+∞}` from the line space of `ρ`, `σ` for `n + 1` columns to the tensor
product of the line space of `ρ₁`, `σ₀` for one column and of the line space of `ρ₂`, `σ` for `n` columns, after a
change of all parities of `ρ₂` by a constant `r`. The algebra `W_{1+∞}` acts by homomorphisms `φ`, `φ₁`, `φ₂` to the
cosets that map `J`, `T`, `V` to the fields `hookField`. -/
theorem exists_lineMap_last {ρ : GlRep K (rowParity (n := n + 1) p) J} (hρ : ρ.IsContravariant l)
    {ρ₁ : GlRep K (rowParity (n := 1) p₀) J₁} (h₁ : ρ₁.IsContravariant (outerPart l 1 0))
    {ρ₂ : GlRep K (rowParity (n := n) p) J₂} (h₂ : ρ₂.IsContravariant (innerPart l 1 0))
    (hψ₁ : ψ₁ = hookLevel p₀ 1 Ψ) (hψ₂ : ψ₂ = hookLevel p n Ψ)
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) (ψ₁ + ψ₂)) (hookCoset p q.castSucc Ψ).carrier}
    {φ₁ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ₁) (hookCoset p₀ (0 : Fin 1) Ψ).carrier}
    {φ₂ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ₂) (hookCoset p q Ψ).carrier}
    (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p q.castSucc Ψ i)
    (hφ₁ : ∀ i, (φ₁ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p₀ (0 : Fin 1) Ψ i)
    (hφ₂ : ∀ i, (φ₂ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p q Ψ i) :
    ∃ r : Parity, letI := hookLineAct ρ φ σ
      letI := hookLineAct ρ₁ φ₁ σ₀
      letI := hookLineAct (ρ₂.shift r) φ₂ σ
      letI := W1Inf.tensorModule 1 (-Ψ) ψ₁ ψ₂ (hookLine 0 Ψ ρ₁ σ₀) (hookLine q Ψ (ρ₂.shift r) σ)
      ∃ g : hookLine q.castSucc Ψ ρ σ →ₗ[K] hookLine 0 Ψ ρ₁ σ₀ ⊗[K] hookLine q Ψ (ρ₂.shift r) σ, Function.Injective g ∧
        VertexModule.IsHom K (W1Inf K 1 (-Ψ) (ψ₁ + ψ₂))
          (M' := hookLine 0 Ψ ρ₁ σ₀ ⊗[K] hookLine q Ψ (ρ₂.shift r) σ) g := by
  have : CharZero K := algebraRat.charZero K
  have c₁ : evenCount p₀ + 1 = 1 := by rw [evenCount, Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty]
  have c₂ : oddCount p₀ = 0 := by rw [oddCount, Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty]
  obtain ⟨r, pr, hpr, h⟩ := (ColumnSplit.last p p₀ q).exists_isLetterSplit hρ (ρ₁ := ρ₁) (ρ₂ := ρ₂)
    (by rw [c₁, c₂]; exact h₁) (by rw [c₁, c₂]; exact h₂)
  exact ⟨r, ColumnSplit.exists_lineMap_right (fun _ => rfl) h σ σ₀ hΨ hρ.1 h₁.1.isBalanced hpr hψ₁ hψ₂ hφ hφ₁ hφ₂⟩

/-- **Removing the first column.** Let `Ψ` be irrational. Let `ρ` be a representation of `𝔤𝔩(M+n+1|L)` of contravariant
type `l`, and `σ` a representation of `𝔤𝔩(M|L)`, both with finite bases. The rows of `I` belong to a column `q + 1`, so
they do not belong to the first one. Let `ρ₁` be a representation of `𝔤𝔩(M+n|L)` whose contravariant type consists of
the cells of `l` that belong to the first `M + n` rows or to the first `L` columns, and `ρ₂` a representation of `𝔤𝔩(1)`
whose contravariant type is the rest of `l`, a diagram with at most one row, both with finite bases. Let `σ₀` be the
representation of the zero Lie superalgebra on a one-dimensional space. Then there is an injective homomorphism of
modules over `W_{1+∞}` from the line space of `ρ`, `σ` for `n + 1` columns to the tensor product of the line space of
`ρ₁`, `σ` for `n` columns and of the line space of `ρ₂`, `σ₀` for one column, after a change of all parities of `ρ₂` by
a constant `r`. The algebra `W_{1+∞}` acts by homomorphisms `φ`, `φ₁`, `φ₂` to the cosets that map `J`, `T`, `V` to the
fields `hookField`. -/
theorem exists_lineMap_first {ρ : GlRep K (rowParity (n := n + 1) p) J} (hρ : ρ.IsContravariant l)
    {ρ₁ : GlRep K (rowParity (n := n) p) J₁} (h₁ : ρ₁.IsContravariant (outerPart l (evenCount p + n) (oddCount p)))
    {ρ₂ : GlRep K (rowParity (n := 1) p₀) J₂}
    (h₂ : ρ₂.IsContravariant (innerPart l (evenCount p + n) (oddCount p)))
    (hψ₁ : ψ₁ = hookLevel p n Ψ) (hψ₂ : ψ₂ = hookLevel p₀ 1 Ψ)
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) (ψ₁ + ψ₂)) (hookCoset p q.succ Ψ).carrier}
    {φ₁ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ₁) (hookCoset p q Ψ).carrier}
    {φ₂ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ₂) (hookCoset p₀ (0 : Fin 1) Ψ).carrier}
    (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p q.succ Ψ i)
    (hφ₁ : ∀ i, (φ₁ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p q Ψ i)
    (hφ₂ : ∀ i, (φ₂ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p₀ (0 : Fin 1) Ψ i) :
    ∃ r : Parity, letI := hookLineAct ρ φ σ
      letI := hookLineAct ρ₁ φ₁ σ
      letI := hookLineAct (ρ₂.shift r) φ₂ σ₀
      letI := W1Inf.tensorModule 1 (-Ψ) ψ₁ ψ₂ (hookLine q Ψ ρ₁ σ) (hookLine 0 Ψ (ρ₂.shift r) σ₀)
      ∃ g : hookLine q.succ Ψ ρ σ →ₗ[K] hookLine q Ψ ρ₁ σ ⊗[K] hookLine 0 Ψ (ρ₂.shift r) σ₀, Function.Injective g ∧
        VertexModule.IsHom K (W1Inf K 1 (-Ψ) (ψ₁ + ψ₂))
          (M' := hookLine q Ψ ρ₁ σ ⊗[K] hookLine 0 Ψ (ρ₂.shift r) σ₀) g := by
  obtain ⟨r, pr, hpr, h⟩ := (ColumnSplit.first p p₀ q).exists_isLetterSplit hρ h₁ h₂
  exact ⟨r, ColumnSplit.exists_lineMap_left (fun _ => rfl) h σ σ₀ hΨ hρ.1 hpr hψ₁ hψ₂ hφ hφ₁ hφ₂⟩

end Maps

end W1Infinity.BRST.Hook
