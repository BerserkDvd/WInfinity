module

public import W1Infinity.BRST.LineOperators.Columns.MiuraWeyl
public import W1Infinity.BRST.SpectralFlow.Reduction.FlowSpaces

import W1Infinity.BRST.LineOperators.Spaces.HookWeyl
import W1Infinity.BRST.SpectralFlow.Reduction.FlowRanks
import W1Infinity.BRST.SpectralFlow.Reduction.FlowExactness
import Mathlib.Tactic.Abel

/-!
# The projection to two groups of columns for the closed vectors with a flow

Let the columns be divided into two groups (`ColumnSplit`), and let `pr : ρ → ρ₁ ⊗ ρ₂` be a projection of
representations as in `ColumnSplit.IsLetterSplit`. It defines the homomorphism `f = splitNeg` from the affine algebra of
`𝔭` with the letters of `ρ` to the tensor product of the algebras of the two groups. A flow `g` of all columns gives a
flow `g₁` of the first group and a flow `g₂` of the second group.

* `ColumnSplit.IsFlowSplit`: the flows `g₁` and `g₂` are the restrictions of the flow `g`, that is, every row has the
  same flow in its group and among all rows.
* `ColumnSplit.splitNeg_mem_closedFlow`: **`f` maps the vectors of the Weyl module of `𝔭` that are closed for the BRST
  operator with the flow `g` to the tensor product of the spaces of the closed vectors of the two Weyl modules for the
  flows `g₁` and `g₂`.** The bases of the representations are finite. This holds for all levels `Ψ` and all numbers
  `g(i)`.

*Proof.* On the algebra of the hatted currents, the ghosts `c` and the letters the BRST operator with the flow `g` is
`d + ∑_i (c^{i,i+1}₍μ_i₎ - c^{i,i+1}₍₀₎)`, where `d` is the differential without a flow and `μ_i = g(i+1) - g(i)`
(`extFlowQ`). On the Weyl module the projection of this algebra to the two groups commutes with the differentials
without a flow (`splitExt_extExtDiff`). It is a homomorphism of vertex superalgebras, it maps the ghosts `c^{i,i+1}`
with `i` and `i + 1` in the same group to the ghosts of this group, and the ghost between the two groups to zero. The
numbers `μ_i` for the two groups are those for all columns. So the projection commutes with the differentials with the
flows, too.

Let `v` be closed, and `t = f(v)`. Then `(d₁ ⊗ 1 ± 1 ⊗ d₂)t = 0` for the differentials `d₁`, `d₂` with the flows `g₁`,
`g₂`. The first term has the ghost number one in the first factor, and the second term has the ghost number zero there.
So both terms vanish, and `t` belongs to the tensor product of the two spaces of closed vectors
(`mem_tmulSpan_of_tensorDiff_eq_zero`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open W1Infinity.VOA.CosetInvariants
open Cohomology (signTwist tmulSpan)
open scoped TensorProduct

namespace Hook

variable {K : Type*} [Field K] [Algebra ℚ K] {I I₁ I₂ J J₁ J₂ : Type*} [Fintype I] [DecidableEq I] [Fintype I₁]
  [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] {n n₁ n₂ : ℕ} {p : I → Parity} {q : Fin n} {p₁ : I₁ → Parity}
  {q₁ : Fin n₁} {p₂ : I₂ → Parity} {q₂ : Fin n₂}

/-! ### The differential with a flow -/

/-- The part `∑_i (c^{i,i+1}₍μ_i₎ - c^{i,i+1}₍₀₎)` of the differential with a flow. -/
private def flowPart (q : Fin n) (g : Fin n → ℕ) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J) :
    Module.End K (ExtExt q Ψ ρ) := ∑ a : Pos I q, character K a.1 •
  (Voa.op ((extOPE p q Ψ).extend (extRep q Ψ ρ)) (.inl (.inr a)) (ghostShift g a) -
    Voa.op ((extOPE p q Ψ).extend (extRep q Ψ ρ)) (.inl (.inr a)) 0)

/-- The differential with a flow is the sum of the differential without a flow and of `flowPart`. -/
private theorem extFlowQ_eq (q : Fin n) (g : Fin n → ℕ) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J) [Finite J] :
    extFlowQ q g Ψ ρ = extExtDiff q Ψ ρ + flowPart q g Ψ ρ := rfl

namespace ColumnSplit

/-! ### The flows of the two groups -/

omit [Fintype I] [DecidableEq I] [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] in
/-- **The flows of the two groups of columns**: `g₁` and `g₂` are the restrictions of the flow `g` of all columns to the
first and to the second group. The condition is written for the flows of the rows. The rows of `I` have the flow zero,
so it is a condition on the rows of the block. -/
structure IsFlowSplit (S : ColumnSplit p q p₁ q₁ p₂ q₂) (g : Fin n → ℕ) (g₁ : Fin n₁ → ℕ) (g₂ : Fin n₂ → ℕ) :
    Prop where
  /-- The rows of the first group have the same flow for `g₁` and for `g`. -/
  inl : ∀ r, rowFlow I g (S.rows (.inl r)) = rowFlow I₁ g₁ r
  /-- The rows of the second group have the same flow for `g₂` and for `g`. -/
  inr : ∀ r, rowFlow I g (S.rows (.inr r)) = rowFlow I₂ g₂ r

/-! ### The ghosts of the two groups -/

/-- The ghosts of the two groups as ghosts for all columns. -/
private def pos (S : ColumnSplit p q p₁ q₁ p₂ q₂) : Pos I₁ q₁ ⊕ Pos I₂ q₂ → Pos I q
  | .inl a => ⟨(S.rows (.inl a.1.1), S.rows (.inl a.1.2)), a.2.trans_eq (S.deg_inl _ _).symm⟩
  | .inr a => ⟨(S.rows (.inr a.1.1), S.rows (.inr a.1.2)), a.2.trans_eq (S.deg_inr _ _).symm⟩

omit [Fintype I] [DecidableEq I] [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] in
/-- The maps `pos` for the ghosts and `gen` for all generators agree. -/
private theorem gen_ghost (S : ColumnSplit p q p₁ q₁ p₂ q₂) (a : Pos I₁ q₁ ⊕ Pos I₂ q₂) :
    S.gen (Sum.map .inr .inr a) = .inr (S.pos a) := by
  rcases a with a | a <;> rfl

omit [Fintype I] [DecidableEq I] [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] in
/-- Different ghosts of the two groups are different ghosts for all columns. -/
private theorem pos_injective (S : ColumnSplit p q p₁ q₁ p₂ q₂) : Function.Injective S.pos := fun a b hab =>
  Sum.map_injective.mpr ⟨Sum.inr_injective, Sum.inr_injective⟩
    (S.gen_injective ((S.gen_ghost a).trans ((congrArg _ hab).trans (S.gen_ghost b).symm)))

omit [Fintype I] [DecidableEq I] [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] in
/-- A ghost that is a generator of one of the two groups is a ghost of this group. -/
private theorem mem_range_pos (S : ColumnSplit p q p₁ q₁ p₂ q₂) {a : Pos I q}
    (ha : (.inr a : Neg I q ⊕ Pos I q) ∈ Set.range S.gen) : a ∈ Set.range S.pos := by
  obtain ⟨(x | x) | (x | x), hx⟩ := ha
  · exact absurd hx Sum.inl_ne_inr
  · exact ⟨.inl x, Sum.inr_injective hx⟩
  · exact absurd hx Sum.inl_ne_inr
  · exact ⟨.inr x, Sum.inr_injective hx⟩

omit [Algebra ℚ K] [Fintype I] [DecidableEq I] [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] in
/-- The character on the matrix units of the two groups. -/
private theorem character_pos (S : ColumnSplit p q p₁ q₁ p₂ q₂) (a : Pos I₁ q₁ ⊕ Pos I₂ q₂) :
    character K (S.pos a).1 = Sum.elim (fun a => character K a.1) (fun a => character K a.1) a := by
  rcases a with a | a
  · exact character_inl S a.1.1 a.1.2
  · exact character_inr S a.1.1 a.1.2

/-! ### The projection and the differentials -/

variable (Ψ : K) {S : ColumnSplit p q p₁ q₁ p₂ q₂} {ρ : GlRep K (rowParity (n := n) p) J}
  {ρ₁ : GlRep K (rowParity (n := n₁) p₁) J₁} {ρ₂ : GlRep K (rowParity (n := n₂) p₂) J₂}
  {pr : (J →₀ K) →ₗ[K] (J₁ × J₂ →₀ K)} (h : S.IsLetterSplit ρ ρ₁ ρ₂ pr) {g : Fin n → ℕ} {g₁ : Fin n₁ → ℕ}
  {g₂ : Fin n₂ → ℕ} (hg : S.IsFlowSplit g g₁ g₂)
include h hg

/-- The projection commutes with the part of the differential that depends on the flow. -/
private theorem splitExt_flowPart (v : ExtExt q Ψ ρ) : splitExt Ψ h (flowPart q g Ψ ρ v) =
    tensorDiff (flowPart q₁ g₁ Ψ ρ₁) (flowPart q₂ g₂ Ψ ρ₂) (splitExt Ψ h v) := by
  -- the term of a ghost `c^a` after the projection
  set F : Pos I q → Module.End K (ExtExt q₁ Ψ ρ₁ ⊗[K] ExtExt q₂ Ψ ρ₂) := fun a => character K a.1 •
    (prod (𝕜 := K) (ghostShift g a) (splitExt Ψ h (Voa.gen _ (.inl (.inr a)))) -
      prod (𝕜 := K) 0 (splitExt Ψ h (Voa.gen _ (.inl (.inr a))))) with hF
  have e1 : splitExt Ψ h (flowPart q g Ψ ρ v) = ∑ a, F a (splitExt Ψ h v) := by
    simp only [flowPart, hF, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply, map_sum, map_smul, map_sub,
      ← Voa.prod_gen, VertexAlgHom.map_prod]
  -- only the ghosts of the two groups contribute
  have e2 : ∑ a, F a = ∑ a, F (S.pos (.inl a)) + ∑ a, F (S.pos (.inr a)) := by
    rw [← Fintype.sum_sum_type fun a => F (S.pos a)]
    refine (Fintype.sum_of_injective S.pos S.pos_injective _ F (fun a ha => ?_) fun _ => rfl).symm
    rw [hF]
    dsimp only
    rw [splitExt_gen, S.family_eq_zero fun h1 => ha (S.mem_range_pos h1), map_zero, map_zero, sub_zero, smul_zero]
  rw [e1, ← LinearMap.sum_apply, e2]
  refine LinearMap.congr_fun (TensorProduct.ext' fun v w => ?_) _
  have e3 : ∀ a, F (S.pos (.inl a)) (v ⊗ₜ w) = (character K a.1 •
      (Voa.op _ (.inl (.inr a)) (ghostShift g₁ a) v - Voa.op _ (.inl (.inr a)) 0 v)) ⊗ₜ w := fun a => by
    have h1 : splitExt Ψ h (Voa.gen _ (.inl (.inr (S.pos (.inl a))))) =
        tensorInlHom (𝕜 := K) (Voa.gen ((extOPE p₁ q₁ Ψ).extend (extRep q₁ Ψ ρ₁)) (.inl (.inr a))) :=
      (splitExt_gen Ψ h _).trans (S.family_inl (.inr a))
    have h2 : ghostShift g (S.pos (.inl a)) = ghostShift g₁ a := congrArg₂ (· - ·) (hg.inl _) (hg.inl _)
    simp only [hF, h1, h2, character_pos, Sum.elim_inl, LinearMap.smul_apply, LinearMap.sub_apply, tensorInlHom_apply,
      tensor_prod_vac_right_tmul, Voa.prod_gen]
    rw [← TensorProduct.sub_tmul, TensorProduct.smul_tmul']
  have e4 : ∀ a, F (S.pos (.inr a)) (v ⊗ₜ w) = signTwist (𝕜 := K) .odd v ⊗ₜ (character K a.1 •
      (Voa.op _ (.inl (.inr a)) (ghostShift g₂ a) w - Voa.op _ (.inl (.inr a)) 0 w)) := fun a => by
    by_cases ha : character K a.1 = 0
    · simp only [hF, character_pos, Sum.elim_inr, ha, zero_smul, LinearMap.zero_apply, TensorProduct.tmul_zero]
    have h1 : splitExt Ψ h (Voa.gen _ (.inl (.inr (S.pos (.inr a))))) =
        tensorInrHom (𝕜 := K) (Voa.gen ((extOPE p₂ q₂ Ψ).extend (extRep q₂ Ψ ρ₂)) (.inl (.inr a))) :=
      (splitExt_gen Ψ h _).trans (S.family_inr (.inr a))
    have h2 : ghostShift g (S.pos (.inr a)) = ghostShift g₂ a := congrArg₂ (· - ·) (hg.inr _) (hg.inr _)
    -- the ghosts `c^{i,i+1}` are odd
    have h3 : proj (𝕜 := K) .odd (Voa.gen ((extOPE p₂ q₂ Ψ).extend (extRep q₂ Ψ ρ₂)) (.inl (.inr a))) =
        Voa.gen _ (.inl (.inr a)) := by
      have h4 := Voa.gen_homog ((extOPE p₂ q₂ Ψ).extend (extRep q₂ Ψ ρ₂)) (.inl (.inr a))
      obtain ⟨⟨r | r, s | s⟩, hd⟩ := a
      · exact h4
      all_goals exact absurd rfl ha
    simp only [hF, h1, h2, character_pos, Sum.elim_inr, LinearMap.smul_apply, LinearMap.sub_apply,
      Cohomology.prod_inr_tmul h3, Voa.prod_gen, TensorProduct.tmul_smul, TensorProduct.tmul_sub]
  rw [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply, Finset.sum_congr rfl fun a _ => e3 a,
    Finset.sum_congr rfl fun a _ => e4 a, ← TensorProduct.sum_tmul, ← TensorProduct.tmul_sum]
  simp only [tensorDiff, flowPart, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.sub_apply]

variable [Finite J] [Finite J₁] [Finite J₂]

/-- **The projection is compatible with the differentials with a flow** on the Weyl module of the algebra with the
ghosts `c`: `f(dv) = (d₁ ⊗ 1 ± 1 ⊗ d₂)f(v)`, where `d`, `d₁`, `d₂` are the differentials with the flows `g`, `g₁`, `g₂`.
-/
private theorem splitExt_extFlowQ {v : ExtExt q Ψ ρ} (hv : v ∈ weyl (extRep q Ψ ρ)) :
    splitExt Ψ h (extFlowQ q g Ψ ρ v) =
      tensorDiff (extFlowQ q₁ g₁ Ψ ρ₁) (extFlowQ q₂ g₂ Ψ ρ₂) (splitExt Ψ h v) := by
  have h1 : tensorDiff (extFlowQ q₁ g₁ Ψ ρ₁) (extFlowQ q₂ g₂ Ψ ρ₂) =
      tensorDiff (extExtDiff q₁ Ψ ρ₁) (extExtDiff q₂ Ψ ρ₂) +
        tensorDiff (flowPart q₁ g₁ Ψ ρ₁) (flowPart q₂ g₂ Ψ ρ₂) := by
    simp only [tensorDiff, extFlowQ_eq, TensorProduct.map_add_left, TensorProduct.map_add_right]
    abel
  rw [h1, LinearMap.add_apply, ← splitExt_extExtDiff Ψ h hv, ← splitExt_flowPart Ψ h hg, ← map_add, extFlowQ_eq]
  rfl

/-- **The projection to two groups of columns maps the closed vectors for the reduction with a flow to the tensor
product of the spaces of the closed vectors of the two groups.** The flows `g₁` and `g₂` of the two groups are the
restrictions of the flow `g`. -/
theorem splitNeg_mem_closedFlow {v : NegExt q Ψ ρ} (hv : v ∈ closedFlow q g Ψ ρ) :
    splitNeg Ψ h v ∈ tmulSpan (closedFlow q₁ g₁ Ψ ρ₁) (closedFlow q₂ g₂ Ψ ρ₂) := by
  obtain ⟨hw, hc⟩ := (mem_closedFlow_iff_extFlowQ q g Ψ ρ).mp hv
  obtain ⟨N, hN₀, hN₁⟩ := exists_ghostNumber q₁ Ψ ρ₁ fun v =>
    extFlowQ_mem_degSpan q₁ g₁ Ψ ρ₁ (negToExtExt_mem_degSpan q₁ Ψ ρ₁ v)
  refine Cohomology.tmulSpan_mono (fun x hx => (mem_closedFlow_iff_extFlowQ q₁ g₁ Ψ ρ₁).mpr hx)
    (fun x hx => (mem_closedFlow_iff_extFlowQ q₂ g₂ Ψ ρ₂).mpr hx)
    (mem_tmulSpan_of_tensorDiff_eq_zero (d₂ := extFlowQ q₂ g₂ Ψ ρ₂) (negToExtExt_injective q₁ Ψ ρ₁)
      (negToExtExt_injective q₂ Ψ ρ₂) hN₀ hN₁ (splitNeg_mem_weyl Ψ h hw) ?_)
  rw [superTensorHom_splitNeg, ← splitExt_extFlowQ Ψ h hg (negToExtExt_mem_weyl q Ψ ρ hw), hc, map_zero]

end ColumnSplit

end Hook

end W1Infinity.BRST
