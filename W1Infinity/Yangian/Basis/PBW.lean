module

public import W1Infinity.Yangian.Basis.Descent
import VertexAlgebraTools.Algebra.BasisDescent
import W1Infinity.Yangian.ScalarExtension.Descent
import W1Infinity.Yangian.BaseChange

/-!
# The triangular PBW theorem of the affine Yangian

The signed basis and the triangular basis have the same leading symbols.
The mixed change used in the origin chart also works over every base ring.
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

private theorem family_leads (mix : Bool) (i : ℕ × ℤ) :
    Leads (Shifted.PBW.family (sigma₂ a b) (sigma₃ a b) mix i) i.1 i.2 := by
  unfold Shifted.PBW.family
  split
  · exact leads_loop i
  · exact leads_letter i

variable {R : Type*} [CommRing R] [Algebra ℚ R] (s p : R)
  (r : ℕ × ℤ → ℕ × ℤ → Prop) [Std.Antisymm r] [Std.Total r] [IsTrans _ r]

/-- Changing the letters on all indices or only on the nonnegative indices gives a basis. -/
theorem family_basis (mix : Bool) :
    ∃ v : Module.Basis (ℕ × OrderedWord r) R (AffineYangian s p),
      ∀ i, v i = Shifted.PBW.familyWord s p mix i := by
  cases subsingleton_or_nontrivial R with
  | inl hs =>
    have := Module.subsingleton R (AffineYangian s p)
    obtain ⟨v, _⟩ := loop_basis s p r
    exact ⟨v, fun _ => Subsingleton.elim _ _⟩
  | inr hn =>
    obtain ⟨T, _, _, _, _, x, y, h₂, h₃⟩ := exists_free_parameter_roots s p
    let : Algebra ℚ T := Algebra.compHom T (algebraMap ℚ R)
    let g : P →+* T := (MvPolynomial.aeval (R := ℚ) (values x y)).toRingHom
    let : Algebra (P) T := g.toAlgebra
    have h₀ : algebraMap (P) T a = x := by change g a = x; simp [g, values]
    have h₁ : algebraMap (P) T b = y := by change g b = y; simp [g, values]
    have k₂ : algebraMap (P) T (sigma₂ a b) = sigma₂ x y := by simp [sigma₂, eps₃, h₀, h₁]
    have k₃ : algebraMap (P) T (sigma₃ a b) = sigma₃ x y := by simp [sigma₃, eps₃, h₀, h₁]
    obtain ⟨v, hv⟩ := universal_symbol_basis _ (family_leads mix) r
    obtain ⟨w, hw⟩ := basis_specialize k₂ k₃ v
    apply VertexAlgebraTools.basis_of_baseChange _ (w.map (baseChange h₂ h₃).toLinearEquiv.symm)
    intro i
    have he : v i = Shifted.PBW.familyWord (sigma₂ a b) (sigma₃ a b) mix i := hv i
    rw [Module.Basis.map_apply, LinearEquiv.symm_apply_eq, hw, he, Shifted.PBW.specialize_familyWord,
      AlgEquiv.toLinearEquiv_apply, baseChange_tmul, one_smul, Shifted.PBW.specialize_familyWord]

/-- Ordered products of the raising, Cartan and lowering letters, in any total order. -/
theorem triangular_basis :
    ∃ v : Module.Basis (ℕ × OrderedWord r) R (AffineYangian s p), ∀ i, v i = Shifted.PBW.word s p i := by
  obtain ⟨v, hv⟩ := family_basis s p r false
  exact ⟨v, fun i => (hv i).trans (Shifted.PBW.family_false s p i)⟩

end W1Infinity.YangianCharts
