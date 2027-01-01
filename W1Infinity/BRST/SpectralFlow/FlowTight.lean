module

public import W1Infinity.Boxes.Modules.PlanePartitionModules
public import W1Infinity.Boxes.Flow.FlowChains
public import W1Infinity.BRST.SpectralFlow.Reduction.FlowSpaces

import W1Infinity.Boxes.Flow.FlowCuts
import W1Infinity.BRST.LineOperators.LineRepresentations
import W1Infinity.BRST.LineOperators.LineTheorem
import W1Infinity.BRST.LineOperators.Relabel.HookRelabel
import W1Infinity.BRST.SpectralFlow.Weights.FlowBounds
import W1Infinity.BRST.SpectralFlow.FlowEmbeddings

/-!
# The line spaces with a flow for tight boxes

Let `Ψ` be irrational. Let `p` be the parities of the indices of `𝔤𝔩(M|L)`, let `n ≥ 1` be the number of the columns of
the Drinfeld–Sokolov reduction from `𝔤𝔩(M+n|L)`, and let `q` be the column of the indices of `𝔤𝔩(M|L)`. Let `ρ` be a
representation of `𝔤𝔩(M+n|L)` of the contravariant type `l`, let `σ` be a representation of `𝔤𝔩(M|L)` of the
contravariant type `m`, and let `g_0 ≤ ⋯ ≤ g_{n-1}` be a flow (`IsFlow`), with the value `α = g_q` on the columns
`0, …, q`. By the definition of a flow `α = 0` or `M = 0`. The algebra `W_{1+∞}` acts on the line space
`U = flowLine q g Ψ ρ (σ ⊗ (-α str))` through a homomorphism to the coset. The three labels are the Young diagrams
`ν = flowDiagram g`, `l` and `m`.

* `isTightModule_flowLine`: **if the box `(L, M, M + n)` is tight for the legs `(ν, l, mᵗ)`, then `U` is the irreducible
  module of the plane partitions with these legs that do not contain this box.** A box is tight if it is the first box
  on its line in the direction `(1,1,1)` outside of the legs. This is always true for `L = 0` and for `M = 0`.

*Proof.* The proof is an induction on `n`, for all representations at the same time. The line space is bounded by the
numbers of the plane partitions, and it is not zero (`isBounded_flowLine`, `nontrivial_flowLine`). For such a module it
is enough to find a homomorphism different from zero to the tensor product of the irreducible modules for the outer and
the inner legs of a cut of the legs at a box (`IsBounded.isTightModule_of_tensor`). The homomorphisms are the embeddings
in `FlowEmbeddings`, in which one factor is an irreducible Fock module of one free boson for the box `(0, 0, 1)`.

1. Let `n ≥ 2`, and suppose that `q` is not the last column. One removes the last column (`exists_embedsInTensor_last`).
   The labels of the two factors belong to the cut of the legs at the box `(0, 0, 1)` (`outerLegs_flow_e₃`,
   `innerLegs_flow_e₃`). The box `(L, M, M + n - 1)` is tight for the legs of the second factor (`IsTight.innerLegs`),
   so this factor is irreducible by the induction hypothesis.
2. Let `n ≥ 2`, and let `q` be the last column. One removes the first column (`exists_embedsInTensor_first`). The labels
   of the two factors belong to the cut of the legs at the box `(L, M, M + n - 1)` (`outerLegs_flow_corner`,
   `innerLegs_flow_corner`). Here one uses that `M = 0` or `g_0 = 0`. The induction hypothesis applies to the first
   factor.
3. Let `n = 1` and `α = 0`. Then there is no flow, and the statement is the theorem on the modules with two labels
   (`isPlanePartitionModule_hookLine`).
4. Let `n = 1` and `α > 0`. Then `M = 0`, and the line space embeds into the tensor product of a Fock module of one free
   boson with the flow `α` and of a line space for `N = M = 0` (`exists_embedsInTensor_row`). The labels belong to the
   cut at the box `(0, 0, 1)`. The second factor is irreducible by the theorem on the modules with two labels for
   `N = M` (`isPlanePartitionModule_matterLine`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools W1Infinity.Fock VertexSuperAlgebra LinearOPE GeneratingFunctions W1Infinity.W1Inf

variable {K : Type*} [Field K] [Algebra ℚ K] {I J J' : Type*} [Fintype I] [DecidableEq I] [Finite J'] {n : ℕ}
  {p : I → Parity} {Ψ ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) {l m : YoungDiagram}

/-! ### The induction -/

section Induction

/-- The statement of the theorem for `n` columns, for a fixed representation `σ` of `𝔤𝔩(M|L)`, and for representations
`ρ` with a basis `0, …, d - 1`. -/
private def TightFor (σ : GlRep K p J') (m : YoungDiagram) (Ψ : K) (n : ℕ) : Prop :=
  ∀ {q : Fin n} {g : Fin n → ℕ}, IsFlow p q g → ∀ {l : YoungDiagram} {d : ℕ}
    {ρ : GlRep K (rowParity (n := n) p) (Fin d)}, ρ.IsContravariant l →
      IsTight ![flowDiagram g, l, m.transpose] (hookBox p n) →
        ∀ {ψ : K} {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p q Ψ).carrier},
          (∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p q Ψ i) →
            letI := flowLineAct q g ρ φ (σ.addStr (-(g q : ℤ)))
            IsTightModule 1 (-Ψ) ψ ![flowDiagram g, l, m.transpose] (hookBox p n)
              (flowLine q g Ψ ρ (σ.addStr (-(g q : ℤ))))

variable {σ : GlRep K p J'} (hσ : σ.IsContravariant m)

include hΨ hσ

/-- **One column without a flow.** This is the theorem on the modules with two labels. -/
private theorem isTightModule_zero {ρ : GlRep K (rowParity (n := 1) p) J} (hρ : ρ.IsContravariant l)
    (ht : IsTight ![flowDiagram ![0], l, m.transpose] (hookBox p 1))
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p (0 : Fin 1) Ψ).carrier}
    (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p (0 : Fin 1) Ψ i) :
    letI := flowLineAct (0 : Fin 1) ![0] ρ φ (σ.addStr (-((0 : ℕ) : ℤ)))
    IsTightModule 1 (-Ψ) ψ ![flowDiagram ![0], l, m.transpose] (hookBox p 1)
      (flowLine (0 : Fin 1) ![0] Ψ ρ (σ.addStr (-((0 : ℕ) : ℤ)))) := by
  have h : (![0] : Fin 1 → ℕ) = fun _ => 0 := funext fun i => by rw [Subsingleton.elim i 0]; rfl
  have h1 : flowDiagram (fun _ => 0 : Fin 1 → ℕ) = ⊥ := flowDiagram_zero
  rw [Nat.cast_zero, _root_.neg_zero, GlRep.addStr_zero]
  rw [h] at ht ⊢
  rw [h1] at ht ⊢
  let := hookLineAct ρ φ σ
  let := flowLineAct (0 : Fin 1) (fun _ => 0) ρ φ σ
  exact ((isPlanePartitionModule_hookLine hΨ hρ hσ hφ).congr (isomorphicModules_flowLine_zero ρ σ φ)).isTightModule
    (linearIndependent_of_irrational hΨ) ht

/-- **One column and only odd indices.** The line space for `n = 1` and `M = 0` with the flow `h` is the irreducible
module for the legs `(ν, l, mᵗ)`, where `ν` is the column of the length `h`, and for the box `(L, 0, 1)`. -/
private theorem isTightModule_row (h : ℕ) (hg : IsFlow p (0 : Fin 1) ![h]) (h0 : h ≠ 0)
    {ρ : GlRep K (rowParity (n := 1) p) J} (hρ : ρ.IsContravariant l)
    (ht : IsTight ![flowDiagram ![h], l, m.transpose] (hookBox p 1))
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p (0 : Fin 1) Ψ).carrier}
    (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p (0 : Fin 1) Ψ i) :
    letI := flowLineAct (0 : Fin 1) ![h] ρ φ (σ.addStr (-(h : ℤ)))
    IsTightModule 1 (-Ψ) ψ ![flowDiagram ![h], l, m.transpose] (hookBox p 1)
      (flowLine (0 : Fin 1) ![h] Ψ ρ (σ.addStr (-(h : ℤ)))) := by
  have hε := linearIndependent_of_irrational hΨ
  obtain ⟨A, _, _, _, hA, d, ρ₂, φ₂, hρ₂, hφ₂, hG⟩ := exists_embedsInTensor_row hΨ (hg.inner.resolve_left h0) h σ hρ hφ
  let := flowLineAct (0 : Fin 1) ![h] ρ φ (σ.addStr (-(h : ℤ)))
  let := matterLineAct ρ₂ σ φ₂
  -- the second factor is irreducible, because `M = 0`
  have hP : IsTightModule 1 (-Ψ) _ ![⊥, innerPart l 1 0, m.transpose] (cosetBox p) (matterLine Ψ ρ₂ σ) :=
    (isPlanePartitionModule_matterLine hΨ hρ₂ hσ hφ₂).isTightModule hε
      (isTight_of_eq_zero (cosetBox_notMem_legs hρ₂ hσ) ⟨1, hg.evenCount_eq_zero h0⟩)
  refine (isBounded_flowLine hg hρ hσ hΨ hφ).isTightModule_of_embedsInTensor hε
    (box_add (Nat.zero_add _) (Nat.zero_add _) (Nat.add_comm _ _)) (outerLegs_flow_e₃ ![h] l m) ?_ ht
    (nontrivial_flowLine hg hρ hσ hΨ) hG hA hP
  rw [innerLegs_flow_e₃ l m hg.mono, Subsingleton.elim (![h] ∘ Fin.castSucc : Fin 0 → ℕ) 0, flowDiagram_zero]

/-- **The induction step, if the indices of `𝔤𝔩(M|L)` do not belong to the last column**: the last column is removed. -/
private theorem isTightModule_castSucc (ih : TightFor σ m Ψ n) {q : Fin n} {g : Fin (n + 1) → ℕ}
    (hg : IsFlow p q.castSucc g) {ρ : GlRep K (rowParity (n := n + 1) p) J} (hρ : ρ.IsContravariant l)
    (ht : IsTight ![flowDiagram g, l, m.transpose] (hookBox p (n + 1)))
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p q.castSucc Ψ).carrier}
    (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p q.castSucc Ψ i) :
    letI := flowLineAct q.castSucc g ρ φ (σ.addStr (-(g q.castSucc : ℤ)))
    IsTightModule 1 (-Ψ) ψ ![flowDiagram g, l, m.transpose] (hookBox p (n + 1))
      (flowLine q.castSucc g Ψ ρ (σ.addStr (-(g q.castSucc : ℤ)))) := by
  have hN : (![0, 0, 1] + hookBox p n : Box) = hookBox p (n + 1) :=
    box_add (Nat.zero_add _) (Nat.zero_add _) (by omega)
  have hi := innerLegs_flow_e₃ l m hg.mono
  obtain ⟨A, _, _, _, hA, d, ρ₂, φ₂, hρ₂, hφ₂, hG⟩ := exists_embedsInTensor_last hΨ hg
    (σ.addStr (-(g q.castSucc : ℤ))) hρ hφ
  let := flowLineAct q.castSucc g ρ φ (σ.addStr (-(g q.castSucc : ℤ)))
  let := flowLineAct q (g ∘ Fin.castSucc) ρ₂ φ₂ (σ.addStr (-(g q.castSucc : ℤ)))
  exact (isBounded_flowLine hg hρ hσ hΨ hφ).isTightModule_of_embedsInTensor (linearIndependent_of_irrational hΨ) hN
    (outerLegs_flow_e₃ g l m) hi ht (nontrivial_flowLine hg hρ hσ hΨ) hG hA
      (ih hg.castSucc hρ₂ (hi ▸ (hN ▸ ht : IsTight _ (![0, 0, 1] + hookBox p n)).innerLegs) hφ₂)

/-- **The induction step, if the indices of `𝔤𝔩(M|L)` do not belong to the first column**: the first column is removed.
-/
private theorem isTightModule_succ (ih : TightFor σ m Ψ n) {q : Fin n} {g : Fin (n + 1) → ℕ}
    (hg : IsFlow p q.succ g) {ρ : GlRep K (rowParity (n := n + 1) p) J} (hρ : ρ.IsContravariant l)
    (ht : IsTight ![flowDiagram g, l, m.transpose] (hookBox p (n + 1)))
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p q.succ Ψ).carrier}
    (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p q.succ Ψ i) :
    letI := flowLineAct q.succ g ρ φ (σ.addStr (-(g q.succ : ℤ)))
    IsTightModule 1 (-Ψ) ψ ![flowDiagram g, l, m.transpose] (hookBox p (n + 1))
      (flowLine q.succ g Ψ ρ (σ.addStr (-(g q.succ : ℤ)))) := by
  have hN : (hookBox p n + ![0, 0, 1] : Box) = hookBox p (n + 1) := box_add rfl rfl rfl
  have hM := hg.evenCount_eq_zero_or
  have ho := outerLegs_flow_corner l hσ.notMem hM
  -- the representation and the homomorphism for the first factor
  have hρ₁ := isContravariant_contraRep K (p := rowParity (n := n) p)
    (l := outerPart l (evenCount p + n) (oddCount p)) (inHook_iff.mpr fun h => by
      rw [(count_rowParity p _).1, (count_rowParity p _).2] at h
      exact (mem_outerPart.mp h).2 ⟨le_rfl, le_rfl⟩)
  obtain ⟨φ₁, hφ₁, -⟩ := exists_hookHom p q hΨ (linearIndependent_of_irrational hΨ) rfl
  obtain ⟨P, _, _, _, hP, hG⟩ := exists_embedsInTensor_first hΨ hg (σ.addStr (-(g q.succ : ℤ))) hρ hφ hρ₁ hφ₁
  let := flowLineAct q.succ g ρ φ (σ.addStr (-(g q.succ : ℤ)))
  let := flowLineAct q (g ∘ Fin.succ) (contraRep K (rowParity (n := n) p)
    (outerPart l (evenCount p + n) (oddCount p))) φ₁ (σ.addStr (-(g q.succ : ℤ)))
  exact (isBounded_flowLine hg hρ hσ hΨ hφ).isTightModule_of_embedsInTensor (linearIndependent_of_irrational hΨ) hN
    ho (innerLegs_flow_corner l hσ.notMem hM hg.mono) ht (nontrivial_flowLine hg hρ hσ hΨ) hG
      (ih hg.succ hρ₁ (ho ▸ (hN ▸ ht : IsTight _ (hookBox p n + ![0, 0, 1])).outerLegs) hφ₁) hP

/-- **The induction step** from `n` to `n + 1` columns, for all representations `ρ`. -/
private theorem isTightModule_step (ih : TightFor σ m Ψ n) {q : Fin (n + 1)} {g : Fin (n + 1) → ℕ}
    (hg : IsFlow p q g) {ρ : GlRep K (rowParity (n := n + 1) p) J} (hρ : ρ.IsContravariant l)
    (ht : IsTight ![flowDiagram g, l, m.transpose] (hookBox p (n + 1)))
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p q Ψ).carrier}
    (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p q Ψ i) :
    letI := flowLineAct q g ρ φ (σ.addStr (-(g q : ℤ)))
    IsTightModule 1 (-Ψ) ψ ![flowDiagram g, l, m.transpose] (hookBox p (n + 1))
      (flowLine q g Ψ ρ (σ.addStr (-(g q : ℤ)))) := by
  rcases Fin.eq_castSucc_or_eq_last q with ⟨q, rfl⟩ | rfl
  · exact isTightModule_castSucc hΨ hσ ih hg hρ ht hφ
  · cases n with
    | zero =>
      -- there is only one column
      obtain ⟨h, rfl⟩ : ∃ h, g = ![h] := ⟨g 0, funext (Fin.cases rfl fun i => i.elim0)⟩
      rcases Nat.eq_zero_or_pos h with rfl | h0
      · exact isTightModule_zero hΨ hσ hρ ht hφ
      · exact isTightModule_row hΨ hσ h hg h0.ne' hρ ht hφ
    | succ n => exact isTightModule_succ hΨ hσ ih (q := Fin.last n) hg hρ ht hφ

/-- The theorem for representations `ρ` with a basis `0, …, d - 1`. -/
private theorem tightFor (n : ℕ) : TightFor σ m Ψ n := by
  induction n with
  | zero => exact fun {q} => q.elim0
  | succ n ih => exact fun hg _ _ _ hρ ht _ _ hφ => isTightModule_step hΨ hσ ih hg hρ ht hφ

end Induction

/-! ### The theorem -/

include hΨ

/-- **The line spaces with a flow for tight boxes.** Let `Ψ` be irrational, let `ρ` be a representation of `𝔤𝔩(M+n|L)`
of the contravariant type `l`, and `σ` a representation of `𝔤𝔩(M|L)` of the contravariant type `m`. Let `g` be a flow
with the value `α = g_q` on the columns `0, …, q`, where `q` is the column of the indices of `𝔤𝔩(M|L)`. Let `ν` be the
Young diagram of `g`. If the box `(L, M, M + n)` is tight for the legs `(ν, l, mᵗ)`, then the line space of `ρ` and
`σ ⊗ (-α str)` with the flow `g` is the irreducible module of `W_{1+∞}` for these legs and this box. In particular it
has a basis that is labelled by the plane partitions with these legs that do not contain the box
(`IsTightModule.isPlanePartitionModule`). Here `W_{1+∞}` acts through the homomorphism `φ` to the coset that maps `J`,
`T`, `V` to the explicit fields. -/
theorem isTightModule_flowLine {q : Fin n} {g : Fin n → ℕ} (hg : IsFlow p q g)
    {ρ : GlRep K (rowParity (n := n) p) J} (hρ : ρ.IsContravariant l) {σ : GlRep K p J'} (hσ : σ.IsContravariant m)
    (ht : IsTight ![flowDiagram g, l, m.transpose] (hookBox p n))
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p q Ψ).carrier}
    (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p q Ψ i) :
    letI := flowLineAct q g ρ φ (σ.addStr (-(g q : ℤ)))
    IsTightModule 1 (-Ψ) ψ ![flowDiagram g, l, m.transpose] (hookBox p n)
      (flowLine q g Ψ ρ (σ.addStr (-(g q : ℤ)))) := by
  cases n with
  | zero => exact q.elim0
  | succ n => exact isTightModule_step hΨ hσ (tightFor hΨ hσ n) hg hρ ht hφ

end W1Infinity.BRST.Hook
