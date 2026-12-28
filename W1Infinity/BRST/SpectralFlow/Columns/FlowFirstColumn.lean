module

public import W1Infinity.BRST.LineOperators.Columns.RemoveColumn
public import W1Infinity.BRST.SpectralFlow.Reduction.FlowSpaces

import W1Infinity.BRST.SpectralFlow.Columns.FlowColumnMaps

/-!
# Removing the first column, for the reduction with a flow

Let `Ψ` be irrational, `ρ` a representation of `𝔤𝔩(M+n+1|L)` of contravariant type `l`, and `σ` a representation of
`𝔤𝔩(M|L)` with a finite basis. The rows of `I` belong to the column `q + 1`, so they do not belong to the first column.
Let `g` be a flow of the `n + 1` columns (`IsFlow`). The line space with a flow `flowLine` is the space of the
homomorphisms from `σ` to the vectors of the Weyl module of `𝔭` that are closed for the BRST operator with the flow.

* `exists_flowLineMap_first`: **removing the first column**: there is an injective homomorphism of modules over
  `W_{1+∞}`

      flowLine (q + 1) g Ψ ρ σ → flowLine q (g(1), …, g(n)) Ψ ρ₁ σ ⊗ flowLine 0 (g(0)) Ψ ρ₂ σ₀.

  The type of `ρ₁` is the diagram `l`, where the row with the number `M + n`, counted from zero, is cut to the length
  `L`. The type of `ρ₂` is the rest of this row. In the statement all parities of `ρ₂` are changed by a constant. The
  representation `σ₀` is the representation of the zero Lie superalgebra on a one-dimensional space. On the tensor
  product `W_{1+∞}` acts through its coproduct.
* `flowLineZeroEquiv`, `isHom_flowLineZeroEquiv`: **for the flow zero** the line space `flowLine` is the line space
  `hookLine` of the reduction without a flow, and an even vertex algebra that maps to the coset acts in the same way on
  the two spaces. So for `g(0) = 0` the second factor of the tensor product is the Weyl module of `𝔤𝔩(1)` without a
  flow. By the definition of a flow this is the case if one of the indices of `I` is even.

The statement `exists_lineMap_first` in `RemoveColumn` is the special case without a flow.

*Proof.* The other columns and the first column are a decomposition of the columns into two groups
(`ColumnSplit.first`), and the second group contains no rows of `I`. The restrictions of the flow to the two groups are
`g(1), …, g(n)` and `g(0)`. So the first statement is a case of `ColumnSplit.exists_flowLineMap_left`. For the flow zero
the closed vectors and the modes are those of the reduction without a flow (`closedFlow_zero`, `flowAct_zero`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE W1Inf W1Infinity.Fock
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K]

/-! ### The flow zero -/

section Zero

variable {I J J' : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity} (q : Fin n) {Ψ : K}
  (ρ : GlRep K (rowParity (n := n) p) J) (σ : GlRep K p J')

/-- **The line space with the flow zero** is the line space of the reduction without a flow. The two subspaces are
equal, and the isomorphism is the identity on the components of the homomorphisms. -/
def flowLineZeroEquiv : flowLine q (fun _ => 0) Ψ ρ σ ≃ₗ[K] hookLine q Ψ ρ σ :=
  LinearEquiv.ofEq _ _ (congrArg (fun N => homSpace (hookExtCurrents q Ψ ρ) N σ) (closedFlow_zero q ρ))

/-- **For the flow zero the actions on the two line spaces agree**: let `C` be an even vertex algebra with a
homomorphism `f` to the coset. Then `flowLineZeroEquiv` is an isomorphism of modules over `C`. -/
theorem isHom_flowLineZeroEquiv [Finite J'] {C : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C]
    (f : VertexAlgHom K C (hookCoset p q Ψ).carrier) :
    letI := flowLineAct q (fun _ => 0) ρ f σ
    letI := hookLineAct ρ f σ
    VertexModule.IsHom K C (flowLineZeroEquiv q (Ψ := Ψ) ρ σ).toLinearMap :=
  fun m c Φ => Subtype.ext (funext fun j => flowAct_zero q ρ (f c).1 m (Φ.1 j))

end Zero

/-! ### The first column -/

variable {I I₀ J J₀ J₁ J₂ J' : Type*} [Fintype I] [DecidableEq I] [Fintype I₀] [DecidableEq I₀] [IsEmpty I₀] {n : ℕ}
  {p : I → Parity} {p₀ : I₀ → Parity} {Ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) {l : YoungDiagram}

omit [Fintype I] [DecidableEq I] [Fintype I₀] [DecidableEq I₀] in
/-- The restrictions of a flow `g` of `n + 1` columns to the columns `1, …, n` and to the first column are the numbers
`g(1), …, g(n)` and the number `g(0)`. -/
private theorem isFlowSplit_first (q : Fin n) (g : Fin (n + 1) → ℕ) :
    (ColumnSplit.first p p₀ q).IsFlowSplit g (g ∘ Fin.succ) ![g 0] := by
  refine ⟨fun r => ?_, fun r => ?_⟩
  · rcases r with i | a
    · exact congrArg (fun i => (g i : ℤ)) (Fin.ext (Nat.add_comm 1 i))
    · rfl
  · rcases r with i | a
    · rw [Subsingleton.elim i 0]
      rfl
    · exact isEmptyElim a

include hΨ

/-- **Removing the first column**, for the reduction with a flow. Let `Ψ` be irrational. Let `ρ` be a representation of
`𝔤𝔩(M+n+1|L)` of contravariant type `l`, and `σ` a representation of `𝔤𝔩(M|L)`, both with finite bases. The rows of `I`
belong to a column `q + 1`, so they do not belong to the first one. Let `g` be a flow of the `n + 1` columns. Let `ρ₁`
be a representation of `𝔤𝔩(M+n|L)` whose contravariant type consists of the cells of `l` that belong to the first
`M + n` rows or to the first `L` columns, and `ρ₂` a representation of `𝔤𝔩(1)` whose contravariant type is the rest of
`l`, a diagram with at most one row, both with finite bases. Let `σ₀` be the representation of the zero Lie superalgebra
on a one-dimensional space. Then there is an injective homomorphism of modules over `W_{1+∞}` from the line space of
`ρ`, `σ` for the `n + 1` columns with the flow `g` to the tensor product of the line space of `ρ₁`, `σ` for `n` columns
with the flow `g(1), …, g(n)` and of the line space of `ρ₂`, `σ₀` for one column with the flow `g(0)`, after a change of
all parities of `ρ₂` by a constant `r`. The algebra `W_{1+∞}` acts by homomorphisms `φ`, `φ₁`, `φ₂` to the cosets that
map `J`, `T`, `V` to the fields `hookField`, by the modes with the flows. -/
theorem exists_flowLineMap_first {q : Fin n} {g : Fin (n + 1) → ℕ} (hg : IsFlow p q.succ g) (σ : GlRep K p J')
    (σ₀ : GlRep K p₀ J₀) [Finite J] [Finite J₁] [Finite J₂] [Finite J'] [Unique J₀] {ψ₁ ψ₂ : K}
    {ρ : GlRep K (rowParity (n := n + 1) p) J} (hρ : ρ.IsContravariant l)
    {ρ₁ : GlRep K (rowParity (n := n) p) J₁} (h₁ : ρ₁.IsContravariant (outerPart l (evenCount p + n) (oddCount p)))
    {ρ₂ : GlRep K (rowParity (n := 1) p₀) J₂} (h₂ : ρ₂.IsContravariant (innerPart l (evenCount p + n) (oddCount p)))
    (hψ₁ : ψ₁ = hookLevel p n Ψ) (hψ₂ : ψ₂ = hookLevel p₀ 1 Ψ)
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) (ψ₁ + ψ₂)) (hookCoset p q.succ Ψ).carrier}
    {φ₁ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ₁) (hookCoset p q Ψ).carrier}
    {φ₂ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ₂) (hookCoset p₀ (0 : Fin 1) Ψ).carrier}
    (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p q.succ Ψ i)
    (hφ₁ : ∀ i, (φ₁ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p q Ψ i)
    (hφ₂ : ∀ i, (φ₂ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p₀ (0 : Fin 1) Ψ i) :
    ∃ r : Parity, letI := flowLineAct q.succ g ρ φ σ
      letI := flowLineAct q (g ∘ Fin.succ) ρ₁ φ₁ σ
      letI := flowLineAct (0 : Fin 1) ![g 0] (ρ₂.shift r) φ₂ σ₀
      letI := W1Inf.tensorModule 1 (-Ψ) ψ₁ ψ₂ (flowLine q (g ∘ Fin.succ) Ψ ρ₁ σ)
        (flowLine (0 : Fin 1) ![g 0] Ψ (ρ₂.shift r) σ₀)
      ∃ G : flowLine q.succ g Ψ ρ σ →ₗ[K]
          flowLine q (g ∘ Fin.succ) Ψ ρ₁ σ ⊗[K] flowLine (0 : Fin 1) ![g 0] Ψ (ρ₂.shift r) σ₀,
        Function.Injective G ∧ VertexModule.IsHom K (W1Inf K 1 (-Ψ) (ψ₁ + ψ₂))
          (M' := flowLine q (g ∘ Fin.succ) Ψ ρ₁ σ ⊗[K] flowLine (0 : Fin 1) ![g 0] Ψ (ρ₂.shift r) σ₀) G := by
  obtain ⟨r, pr, hpr, h⟩ := (ColumnSplit.first p p₀ q).exists_isLetterSplit hρ h₁ h₂
  exact ⟨r, ColumnSplit.exists_flowLineMap_left (fun _ => rfl) h (isFlowSplit_first q g) σ σ₀ hg hΨ hρ.1 hpr hψ₁ hψ₂
    hφ hφ₁ hφ₂⟩

end W1Infinity.BRST.Hook
