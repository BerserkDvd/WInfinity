module

public import W1Infinity.Yangian.Basis.M2Basis
import VertexAlgebraTools.Algebra.BasisDescent
import W1Infinity.Yangian.ScalarExtension.Descent
import W1Infinity.Yangian.BaseChange
import W1Infinity.Yangian.ScalarExtension.M2BaseChange

/-!
# Freeness of the two rank-one algebras over any `ℚ`-algebra

The ordered words of the glued algebra and of the chart specialize to a basis
after adjoining the roots. Their vectors descend since neither chart requires the
individual roots. The free splitting extension is faithfully flat, so the resulting
families are bases over the original ring.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.YangianCharts

open VertexAlgebraTools W1Infinity.DoubleCurrent W1Infinity.DoubleCurrent.Parameters
  W1Infinity.DoubleCurrent.LoopShift.Central
open GeneratingFunctions W1Infinity.Yangian W1Infinity.Yangian.AffineYangian W1Infinity.Yangian.Shifted
open TensorProduct

local notation "P" => Poly ℚ
local notation "a" => (MvPolynomial.X 0 : P)
local notation "b" => (MvPolynomial.X 1 : P)

variable {R : Type*} [CommRing R]

private theorem trivial_basis [Subsingleton R] {B : Type*} [AddCommGroup B] [Module R B]
    {I : Type} (v : I → B) : ∃ w : Module.Basis I R B, ∀ i, w i = v i := by
  have := Module.subsingleton R B
  have h : ⊤ ≤ Submodule.span R (Set.range v) := by
    intro x _
    rw [Subsingleton.elim x 0]
    exact zero_mem _
  exact ⟨Module.Basis.mk linearIndependent_of_subsingleton h, fun i => Module.Basis.mk_apply _ _ i⟩

variable [Algebra ℚ R]

/-- Both ordered families give bases over any `ℚ`-algebra, for independent choices of orders. -/
theorem ordered_bases (s p : R)
    (r : ℕ × ℤ → ℕ × ℤ → Prop) [Std.Antisymm r] [Std.Total r] [IsTrans _ r]
    (t : ℕ × ℕ → ℕ × ℕ → Prop) [Std.Antisymm t] [Std.Total t] [IsTrans _ t] :
    (∃ v : Module.Basis (ℕ × OrderedWord r) R (AffineYangian s p), ∀ i, v i = loopWord s p i) ∧
    (∃ v : Module.Basis (OrderedWord t) R (M2 s p), ∀ i, v i = m2Word s p i) := by
  cases subsingleton_or_nontrivial R with
  | inl hs => exact ⟨trivial_basis _, trivial_basis _⟩
  | inr hn =>
    obtain ⟨T, _, _, _, _, x, y, h₂, h₃⟩ := exists_free_parameter_roots s p
    let : Algebra ℚ T := Algebra.compHom T (algebraMap ℚ R)
    let g : P →+* T := (MvPolynomial.aeval (R := ℚ) (values x y)).toRingHom
    let : Algebra (P) T := g.toAlgebra
    have h₀ : algebraMap (P) T a = x := by change g a = x; simp [g, values]
    have h₁ : algebraMap (P) T b = y := by change g b = y; simp [g, values]
    have k₂ : algebraMap (P) T (sigma₂ a b) = sigma₂ x y := by simp [sigma₂, eps₃, h₀, h₁]
    have k₃ : algebraMap (P) T (sigma₃ a b) = sigma₃ x y := by simp [sigma₃, eps₃, h₀, h₁]
    constructor
    · obtain ⟨v, hv⟩ := universal_loop_basis r
      obtain ⟨w, hw⟩ := basis_specialize k₂ k₃ v
      apply VertexAlgebraTools.basis_of_baseChange _ (w.map (baseChange h₂ h₃).toLinearEquiv.symm)
      intro i
      rw [Module.Basis.map_apply, LinearEquiv.symm_apply_eq, hw, hv, specialize_loopWord,
        AlgEquiv.toLinearEquiv_apply, baseChange_tmul, one_smul, specialize_loopWord]
    · obtain ⟨v, hv⟩ := universal_m2_basis t
      obtain ⟨w, hw⟩ := M2.basis_specialize k₂ k₃ v
      apply VertexAlgebraTools.basis_of_baseChange _ (w.map (M2.baseChange h₂ h₃).toLinearEquiv.symm)
      intro i
      rw [Module.Basis.map_apply, LinearEquiv.symm_apply_eq, hw, hv, specialize_m2Word,
        AlgEquiv.toLinearEquiv_apply, M2.baseChange_tmul, one_smul, specialize_m2Word]

private abbrev pairOrder {D : Type} [LinearOrder D] : ℕ × D → ℕ × D → Prop :=
  InvImage (· ≤ ·) (fun i : ℕ × D => toLex (i.2, i.1))

private instance {D : Type} [LinearOrder D] : Std.Antisymm (pairOrder (D := D)) :=
  InvImage.antisymm (fun _ _ h => Prod.swap_injective (toLex.injective h))

/-- The Laurent modes together with the central powers give a basis for every choice of order. -/
theorem loop_basis (s p : R) (r : ℕ × ℤ → ℕ × ℤ → Prop) [Std.Antisymm r] [Std.Total r] [IsTrans _ r] :
    ∃ v : Module.Basis (ℕ × OrderedWord r) R (AffineYangian s p), ∀ i, v i = loopWord s p i := by
  exact (ordered_bases s p r pairOrder).1

/-- The ordered M2 words give a basis for every choice of order. -/
theorem m2_basis (s p : R) (t : ℕ × ℕ → ℕ × ℕ → Prop) [Std.Antisymm t] [Std.Total t] [IsTrans _ t] :
    ∃ v : Module.Basis (OrderedWord t) R (M2 s p), ∀ i, v i = m2Word s p i := by
  exact (ordered_bases s p pairOrder t).2

/-- Both algebras are free over every commutative `ℚ`-algebra, for arbitrary parameters. -/
theorem free_all (s p : R) : Module.Free R (AffineYangian s p) ∧ Module.Free R (M2 s p) := by
  obtain ⟨⟨v, _⟩, ⟨w, _⟩⟩ := ordered_bases s p pairOrder pairOrder
  exact ⟨Module.Free.of_basis v, Module.Free.of_basis w⟩

end W1Infinity.YangianCharts
