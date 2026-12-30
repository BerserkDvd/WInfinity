module

public import RectangularW.Reduction.Hat

import VertexAlgebraTools.OperatorProducts.JacobiCriterion

/-!
# The Jacobi identity for the hatted currents and the ghosts `c`

The lists of operator products `negOPE p L Ψ` of the hatted currents of `𝔭` and `extOPE p L Ψ` of the hatted currents
and the ghosts `c` satisfy skew-symmetry and the Jacobi identity (`negOPE_isLie`, `extOPE_isLie`). So the vertex
superalgebras with these generators and operator products, for example `NegAlgebra p L Ψ`, have bases of ordered words.

*Proof.* The hatted currents, the ghosts `c` and the vacuum are linearly independent in the BRST complex
`V^Ψ(𝔤) ⊗ ghosts` (`ext_linearIndependent`). Operator products that are realized by linearly independent vectors satisfy
the Jacobi identity (`LinearOPE.HasOPE.isLie`). To see the linear independence, one applies to a linear relation the
functional of the ghost algebra that is one on the vacuum and zero on the image of the creation operators. It maps `Ê_x`
to the current `E_x`, the vacuum to the vacuum, and the ghosts `c` to zero. The currents `E_x` and the vacuum are
linearly independent, and then the remaining relation contains only the ghosts `c`.
-/

@[expose] public section

noncomputable section

namespace RectangularW.Reduction

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

variable {I : Type*} [Fintype I] [DecidableEq I] {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] (p : I → Parity) (L : ℕ) (Ψ : 𝕜)

/-- **The hatted currents of `𝔭`, the ghosts `c` and the vacuum are linearly independent** in the BRST complex. -/
theorem ext_linearIndependent : LinearIndependent 𝕜 fun o : Option (Neg L I ⊕ Pos L I) =>
    o.elim (vac (𝕜 := 𝕜)) (Sum.elim (fun x : Neg L I => hat p L Ψ x.1) (rectGhosts p L Ψ).c) := by
  -- the functionals that are one on the vacuum and zero on the image of the creation operators
  obtain ⟨ε, h1, h2⟩ := (pairOPE_isLie (R := 𝕜) (posLie 𝕜 p L).ghostPar).exists_counit
  obtain ⟨δ, h3, -⟩ := (glOPE_isLie (rowParity p L) (Ψ - sdim 𝕜 (rowParity p L)) 1).exists_counit
  -- `π` maps `v ⊗ w` to `ε(w)v`, and `ρ` maps it to `δ(v)w`
  let π : RectComplex p L Ψ →ₗ[𝕜] VGl (rowParity p L) Ψ :=
    (TensorProduct.rid 𝕜 _).toLinearMap ∘ₗ TensorProduct.map LinearMap.id ε
  let ρ : RectComplex p L Ψ →ₗ[𝕜] FreePairs 𝕜 (posLie 𝕜 p L).ghostPar :=
    (TensorProduct.lid 𝕜 _).toLinearMap ∘ₗ TensorProduct.map δ LinearMap.id
  have hπl : ∀ v, π (tensorInlHom (𝕜 := 𝕜) v) = v := fun v => by
    change ε (Voa.vac _) • v = v
    rw [h1, one_smul]
  have hπr : ∀ w, π (tensorInrHom (𝕜 := 𝕜) w) = ε w • vac (𝕜 := 𝕜) := fun w => rfl
  have hρ : ∀ w, ρ (tensorInrHom (𝕜 := 𝕜) w) = w := fun w => by
    change δ (Voa.vac _) • w = w
    rw [h3, one_smul]
  have hhat : ∀ x, π (hat p L Ψ x) = curr (rowParity p L) (Ψ - sdim 𝕜 (rowParity p L)) 1 x := by
    intro x
    have hE : ∀ j i, π ((rectGhosts p L Ψ).E j i) = 0 := fun j i => by
      have e : (rectGhosts p L Ψ).E j i = tensorInrHom (𝕜 := 𝕜)
          (Voa.op (pairOPE 𝕜 (posLie 𝕜 p L).ghostPar) (.inr j) (-1) (Voa.gen _ (.inl i))) := by
        rw [← Voa.prod_gen]
        exact ((tensorInrHom (𝕜 := 𝕜)).map_prod _ _ _).symm
      rw [e, hπr, h2 _ _ _ (by norm_num), zero_smul]
    rw [hat, map_add, rectCurr, hπl]
    simp only [map_smul, map_sum, hE, smul_zero, Finset.sum_const_zero, add_zero]
  have hc : ∀ a, π ((rectGhosts p L Ψ).c a) = 0 := fun a => by
    refine (hπr _).trans ?_
    rw [show ε ((VertexAlgebraTools.ghostFields (posLie 𝕜 p L)).φ (.inl a)) = 0 from h2 _ _ _ (by norm_num), zero_smul]
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fintype.sum_option, Fintype.sum_sum_type] at hg
  -- the coefficients of the vacuum and of the hatted currents
  have h4 : ∀ o : Option (Neg L I), o.elim (g none) (fun x => g (some (.inl x))) = 0 := by
    have hli := (glOPE_isLie (rowParity p L) (Ψ - sdim 𝕜 (rowParity p L)) 1).linearIndependent_gen.comp
      (Option.map (Subtype.val : Neg L I → _)) (Option.map_injective Subtype.val_injective)
    refine Fintype.linearIndependent_iff.mp hli _ ?_
    have h := congrArg π hg
    simp only [Option.elim_none, Option.elim_some, Sum.elim_inl, Sum.elim_inr, map_add, map_smul, map_sum, hhat, hc,
      smul_zero, Finset.sum_const_zero, add_zero, map_zero] at h
    rw [Fintype.sum_option]
    refine Eq.trans ?_ h
    congr 1
    exact congrArg (g none • ·) (hπl (vac (𝕜 := 𝕜))).symm
  have h5 : g none = 0 := h4 none
  have h6 : ∀ x, g (some (.inl x)) = 0 := fun x => h4 (some x)
  -- the coefficients of the ghosts
  have h7 : ∀ a, g (some (.inr a)) = 0 := by
    have hli := (pairOPE_isLie (R := 𝕜) (posLie 𝕜 p L).ghostPar).linearIndependent_gen.comp
      (fun a : Pos L I => some (.inl a)) fun a b h => Sum.inl_injective (Option.some_injective _ h)
    refine Fintype.linearIndependent_iff.mp hli _ ?_
    have h := congrArg ρ hg
    simp only [Option.elim_none, Option.elim_some, Sum.elim_inl, Sum.elim_inr, h5, h6, zero_smul,
      Finset.sum_const_zero, zero_add, map_smul, map_sum, map_zero] at h
    refine Eq.trans (Finset.sum_congr rfl fun a _ => congrArg _ ?_) h
    exact (hρ _).symm
  rintro (_ | x | a)
  · exact h5
  · exact h6 x
  · exact h7 a

/-- **The operator products of the hatted currents and the ghosts `c` satisfy the Jacobi identity.** -/
theorem extOPE_isLie : IsLie (extOPE p L Ψ) := (ext_hasOPE p L Ψ).isLie (ext_linearIndependent p L Ψ)

/-- **The operator products `negOPE` satisfy the Jacobi identity**, and the form `columnForm` is invariant. -/
theorem negOPE_isLie : IsLie (negOPE p L Ψ) := (hat_hasOPE p L Ψ).isLie <| by
  convert (ext_linearIndependent p L Ψ).comp (Option.map .inl) (Option.map_injective Sum.inl_injective) using 1
  funext o
  cases o <;> rfl

end RectangularW.Reduction
