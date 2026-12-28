module

public import W1Infinity.BRST.LineOperators.OddElement.OddLeading
public import W1Infinity.BRST.SpectralFlow.OddElement.FlowOddReduction

/-!
# The leading terms of the reduction by an odd nilpotent element, with a flow

Let `WithPairs I T` be the index set `I` with additional pairs `(i_t, o_t)` of an even and an odd index, and let `ρ` and
`σ` be representations of `𝔤𝔩(M+k+n|L+k)` and of `𝔤𝔩(M+k|L+k)` for which all weights are at most zero. For the
Drinfeld–Sokolov reduction with a flow `g` the leading map `θ` (`flowLeading`) maps the vectors of the affine algebra of
`𝔭` with the letters of `ρ` to `ρ ⊗ F`, where `F` is the free supercommutative algebra of the letters `t_s₍₋ᵢ₎`,
`x_a₍₋ᵢ₎`, `y_a₍₋ᵢ₎`. Let `ρ₋` be the zero part of `ρ`, and let `F₋` be the algebra of the letters for the index set
`I`. The leading map for `ρ₋` is also denoted by `θ`. Let `κ` be the projection `oddRestr ρ` from `ρ ⊗ F` to `ρ₋ ⊗ F₋`.
It sets the letters `x_a`, `y_a` for the additional indices `a` and the basis vectors outside of `ρ₋` equal to zero.

* `flowLeading_of_reduces`: **if the vector `x` reduces to `u`, then `κ(θ(x)) = θ(u)`.**
* `flowLeading_flowOddReduction`: **the leading terms of the image** `F(Φ)` of a homomorphism `Φ` under the reduction of
  the line spaces (`flowOddReduction`) are the images of the leading terms of `Φ` under `κ`.
* `flowOddReduction_ne_zero`: **if `κ(θ(Φ_s)) ≠ 0` for a basis vector `s` of the zero part of `σ`, then `F(Φ) ≠ 0`.**

All statements hold for every number `Ψ` and for every function `g`. For the reduction without a flow they are proved in
`OddLeading`. In the last two statements the basis of `ρ` is finite.

*Proof.* Let `x = f(u) + Dy`, where `f` is the inclusion of the algebra for the index set `I`. The leading part of
`f(u)` consists of the same words as the leading part of `u` (`hookPoly_negExtIncl`). To obtain `θ` one replaces in
these words the creation operators `Ê_rs₍ₘ₎` by their free letters (`flowFree`). For old rows `r`, `s` the free letter
is the same for the two index sets. So `κ(θ(f(u))) = θ(u)`. The map `θ` commutes with the zero modes of the currents of
`𝔤𝔩(M+k|L+k)` (`flowLeading_zeroMode`), so `θ(Dy) = ∑_t E_{i_t o_t} θ(y)`. The matrix unit `E_{i_t o_t}` replaces a
letter by a letter with an additional index, or it lowers the weight of a basis vector of `ρ` at the index `o_t`. As all
weights are at most zero, `κ` annihilates the result.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE CosetBound
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K] {I T : Type*} [DecidableEq I] [DecidableEq T] {n : ℕ} {p : I → Parity}
  {J : Type*} (ρ : GlRep K (rowParity (n := n) (pairsParity (T := T) p)) J)

/-! ### The free letters for the smaller index set -/

section Letters

variable {g : Fin n → ℕ}

omit [DecidableEq I] [DecidableEq T] in
open Classical in
/-- The free letter of `Ê_rs₍ₘ₎` for two old rows is the free letter for the smaller index set. -/
private theorem flowFree_oldRow (r s : Row n I) (m : ℤ) : flowFree g (oldRow (T := T) r, oldRow (T := T) s) m =
    (flowFree g (r, s) m).map fun y => (letterIncl n (Sum.inl : I → WithPairs I T) y.1, y.2) := by
  rcases r with i | a <;> rcases s with j | b
  · change (if _ then _ else _) = Option.map _ (if _ then _ else _)
    split_ifs <;> rfl
  · change (if _ then _ else _) = Option.map _ (if _ then _ else _)
    split_ifs <;> rfl
  · change (if _ then _ else _) = Option.map _ (if _ then _ else _)
    split_ifs <;> rfl
  · rfl

omit [DecidableEq I] [DecidableEq T] in
/-- The restriction of the letters commutes with the operators that belong to the hatted currents. -/
private theorem freeRestr_flowOp (r s : Row n I) (m : ℤ) (f : LineFree K n (pairsParity (T := T) p)) :
    freeRestr Sum.inl_injective (pairsParity_inl p) (flowOp K (pairsParity p) g (oldRow r, oldRow s) m f) =
      flowOp K p g (r, s) m (freeRestr Sum.inl_injective (pairsParity_inl p) f) := by
  rw [flowOp_apply, flowOp_apply, flowFree_oldRow]
  rcases flowFree g (r, s) m with _ | y
  · exact map_zero _
  · exact freeRestr_op _ _ y.1 y.2 f

/-- The projection commutes with the operators that belong to the hatted currents. -/
private theorem oddRestr_flowTensorOp (r s : Row n I) (m : ℤ)
    (z : (J →₀ K) ⊗[K] LineFree K n (pairsParity (T := T) p)) :
    oddRestr ρ (flowTensorOp g (innerRep ρ) (oldRow r, oldRow s) m z) =
      flowTensorOp g (innerRep (hookZeroPart ρ)) (r, s) m (oddRestr ρ z) := by
  rw [flowTensorOp_apply, flowTensorOp_apply, flowFree_oldRow]
  rcases flowFree g (r, s) m with _ | y
  · exact map_zero _
  · exact lineRestr_letterOp Sum.inl_injective Subtype.val_injective (pairsParity_inl p) (τ := innerRep ρ)
      (τ₀ := innerRep (hookZeroPart ρ)) (fun _ => rfl) y.1 y.2 z

end Letters

/-! ### The leading parts of the vectors of the smaller algebra -/

section Inclusion

variable [Fintype I] [Fintype T] (q : Fin n) (g : Fin n → ℕ) (Ψ : K)

/-- **The projection commutes with the substitution of the free letters**, on the polynomials in the letters for the
smaller index set. -/
private theorem oddRestr_flowPoly (s : LettersPoly q Ψ (hookZeroPart ρ)) :
    (freeRestr Sum.inl_injective (pairsParity_inl p)).prodMap (oddRestr ρ)
        (flowPoly q g Ψ ρ ((poly_isSublist ρ q Ψ).hom s)) = flowPoly q g Ψ (hookZeroPart ρ) s := by
  refine Voa.linearMap_ext (M := LineFree K n p × ({j // ρ.IsZeroAt (rowEquiv I T n) j} →₀ K) ⊗[K] LineFree K n p)
    (f := (freeRestr Sum.inl_injective (pairsParity_inl p)).prodMap (oddRestr ρ) ∘ₗ flowPoly q g Ψ ρ ∘ₗ
      (poly_isSublist ρ q Ψ).hom.toLinearMap) (g := flowPoly q g Ψ (hookZeroPart ρ)) ?_ (fun a m v hm hv => ?_) s
  · change (freeRestr _ _).prodMap (oddRestr ρ) (flowPoly q g Ψ ρ ((poly_isSublist ρ q Ψ).hom (vac (𝕜 := K)))) = _
    rw [VertexAlgHom.map_vac]
    refine (congrArg _ (flowPoly_vac q g Ψ ρ)).trans (Eq.trans ?_ (flowPoly_vac q g Ψ _).symm)
    exact Prod.ext (freeRestr_vac Sum.inl_injective (pairsParity_inl p)) (map_zero (oddRestr ρ))
  · change (freeRestr _ _).prodMap (oddRestr ρ) (flowPoly q g Ψ ρ ((poly_isSublist ρ q Ψ).hom v)) = _ at hv
    change (freeRestr _ _).prodMap (oddRestr ρ) (flowPoly q g Ψ ρ ((poly_isSublist ρ q Ψ).hom (Voa.op _ a m v))) = _
    rw [IsSublist.hom_op, flowPoly_op _ _ _ _ _ hm, flowPoly_op _ _ _ _ _ hm, ← hv]
    rcases a with x | j
    · exact Prod.ext (freeRestr_flowOp x.1.1 x.1.2 m _) (oddRestr_flowTensorOp ρ x.1.1 x.1.2 m _)
    · exact oddRestr_letterSubst ρ q (.inr j) m _

/-- **The leading terms of the image of a vector of the smaller algebra** under the inclusion `f`: `κ(θ(f(u))) = θ(u)`.
-/
private theorem oddRestr_flowLeading_negExtIncl (u : NegExt q Ψ (hookZeroPart ρ)) :
    oddRestr ρ (flowLeading q g Ψ ρ (negExtIncl q Ψ ρ u)) = flowLeading q g Ψ (hookZeroPart ρ) u := by
  rw [flowLeading_apply, flowLeading_apply, hookPoly_negExtIncl, ← oddRestr_flowPoly]
  rfl

end Inclusion

/-! ### The leading terms and the reduction -/

section Reduction

variable [Fintype I] [Fintype T] {q : Fin n} {g : Fin n → ℕ} {Ψ : K} {ρ} (hρ : ∀ j r, ρ.wt j r ≤ 0)
include hρ

/-- **The leading terms and the reduction, with a flow.** Let all weights of `ρ` be at most zero. If the vector `x`
reduces to `u`, then the leading terms of `u` are the images of the leading terms of `x` under the projection `κ`. -/
theorem flowLeading_of_reduces {x : NegExt q Ψ ρ} {u : NegExt q Ψ (hookZeroPart ρ)}
    (h : Reduces (negExtIncl q Ψ ρ) (negIncl q Ψ ρ (oddCurr T p q Ψ)) x u) :
    oddRestr ρ (flowLeading q g Ψ ρ x) = flowLeading q g Ψ (hookZeroPart ρ) u := by
  obtain ⟨y, rfl⟩ := h
  rw [map_add, map_add, oddRestr_zeroMode hρ (flowLeading_zeroMode q g Ψ ρ), add_zero, oddRestr_flowLeading_negExtIncl]

variable {J' : Type*} {σ : GlRep K (pairsParity (T := T) p) J'} [Finite J] (hσ : ∀ j a, σ.wt j a ≤ 0)

/-- **The leading terms of the image of a homomorphism** under the reduction by the odd nilpotent element are the images
of the leading terms of the homomorphism under the projection `κ`. -/
theorem flowLeading_flowOddReduction (Φ : flowLine q g Ψ ρ σ) (j : {j // σ.IsZeroAt (Equiv.refl (WithPairs I T)) j}) :
    flowLeading q g Ψ (hookZeroPart ρ) ((flowOddReduction hρ hσ Φ).1 j) = oddRestr ρ (flowLeading q g Ψ ρ (Φ.1 j)) :=
  (flowLeading_of_reduces hρ (reduces_flowOddReduction hρ hσ Φ j)).symm

/-- **A criterion for a nonzero image under the reduction.** Suppose that for a basis vector `s` of `σ` whose weights
are zero for all additional indices the projection `κ` does not annihilate the leading terms of `Φ_s`. Then the image of
`Φ` under the reduction by the odd nilpotent element is not zero. -/
theorem flowOddReduction_ne_zero {Φ : flowLine q g Ψ ρ σ} (j : {j // σ.IsZeroAt (Equiv.refl (WithPairs I T)) j})
    (h : oddRestr ρ (flowLeading q g Ψ ρ (Φ.1 j)) ≠ 0) : flowOddReduction hρ hσ Φ ≠ 0 := fun h0 => h <| by
  rw [← flowLeading_flowOddReduction hρ hσ, h0]
  exact map_zero _

end Reduction

end W1Infinity.BRST.Hook
