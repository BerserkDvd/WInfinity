module

public import VertexAlgebraTools.Induction.Induction
public import VertexAlgebraTools.Conformal.GradedCharacter
public import W1Infinity.Yangian.Cuts.LoopDegree
public import W1Infinity.Character

import Mathlib.Tactic.Ring

/-!
# Character of induction from the shifted algebra

The balanced tensor product has a basis of pairs of a negative word and a
basis vector of the inducing module. If the latter has relative degree j,
the degree of the pair is the word weight plus j. Counting the pairs gives
the MacMahon function times the original character.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted

open VertexAlgebraTools AffineYangian W1Infinity.Fock TensorProduct
open VertexAlgebraTools.Induction

variable {R M J : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]
  {s p : R} (ρ : shifted s p →ₐ[R] Module.End R M)

local notation "Y" => AffineYangian s p

/-- The second Cartan element belongs to the shifted algebra at every specialization. -/
def degreeMode (s p : R) : shifted s p :=
  ⟨psi s p 2, (shifted_le_iff.mp (le_refl _)).2.2 2⟩

/-- Subtract the ground eigenvalue and divide the second Cartan mode by two. -/
def relativeDegree (h : R) (D : Module.End R M) : Module.End R M :=
  ratInv R 2 • (D - h • 1)

/-- Subtracting the ground energy recovers the relative degree. -/
theorem relativeDegree_apply (h : R) (D : Module.End R M) (x : M) (n : ℕ)
    (hx : D x = (h + 2 * (n : R)) • x) : relativeDegree h D x = (n : R) • x := by
  have hi : ratInv R 2 * 2 = 1 := by
    rw [mul_comm]
    simpa using two_mul_ratInv (R := R) 0
  rw [relativeDegree, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    one_apply_eq_self, hx, add_smul, add_sub_cancel_left, mul_smul, smul_smul, hi, one_smul]

/-- The inducing vector contributes its degree in addition to the word weight. -/
theorem induced_charge (h : R) (x : M) (j : ℕ) (hx : ρ (degreeMode s p) x = (h + 2 * (j : R)) • x)
    (m : WMonomial) :
    action ρ (psi s p 2) (Induction.pure ρ (lowerWord s p m) x) =
      (h + 2 * ((wMonWeight m + j : ℕ) : R)) • Induction.pure ρ (lowerWord s p m) x := by
  let y := lowerWord s p m
  have hc : psi s p 2 * y - y * psi s p 2 = (2 * (wMonWeight m : R)) • y :=
    lowerWord_charge s p m
  have eq : Induction.pure ρ (y * psi s p 2) x = Induction.pure ρ y ((h + 2 * (j : R)) • x) := by
    rw [← hx]
    exact balance ρ y (degreeMode s p) x
  rw [action_pure]
  change Induction.pure ρ (psi s p 2 * y) x = _
  rw [sub_eq_iff_eq_add.mp hc]
  have add (z w : Y) : Induction.pure ρ (z+w) x = Induction.pure ρ z x + Induction.pure ρ w x := by
    simp only [Induction.pure, add_tmul, map_add]
  rw [add, eq, Nat.cast_add, show h + 2 * ((wMonWeight m : R) + j) =
    2 * wMonWeight m + (h + 2 * (j : R)) by ring, add_smul (2 * (wMonWeight m : R)) (h + 2 * (j : R))]
  simp only [Induction.pure, tmul_smul, ← smul_tmul', map_smul, y]

variable (b : Module.Basis J R M) (w : Module.Basis WMonomial (shifted s p).op (AffineYangian s p))

/-- A basis of the induced module over the coefficient ring. -/
def inducedBasis : Module.Basis (WMonomial × J) R (Induced ρ) :=
  ((Finsupp.basis (fun _ : WMonomial => b)).reindex (Equiv.sigmaEquivProd _ _)).map (directSum ρ w)

omit [Algebra ℚ R] in
/-- A basis vector is the class of a pair of basis vectors. -/
theorem inducedBasis_apply (m : WMonomial) (j : J) :
    inducedBasis ρ b w (m, j) = Induction.pure ρ (w m) (b j) := by
  rw [inducedBasis, Module.Basis.map_apply, Module.Basis.reindex_apply, Finsupp.coe_basis]
  exact directSum_single ρ w m (b j)

/-- For a homogeneous basis with finite weight spaces, the character is multiplied by MacMahon. -/
theorem character_of_right_basis [Nontrivial R] (hw : ∀ m, w m = lowerWord s p m) (h : R)
    (d : J → ℕ) [∀ n, Finite {j // d j = n}]
    (hb : ∀ j, ρ (degreeMode s p) (b j) = (h + 2 * (d j : R)) • b j) :
    eigenCharacter (relativeDegree h (action ρ (psi s p 2))) =
      macMahon * eigenCharacter (relativeDegree h (ρ (degreeMode s p))) := by
  have ht (i : WMonomial × J) :
      relativeDegree h (action ρ (psi s p 2)) (inducedBasis ρ b w i) =
        ((wMonWeight i.1 + d i.2 : ℕ) : R) • inducedBasis ρ b w i := by
    obtain ⟨m, j⟩ := i
    rw [inducedBasis_apply, hw]
    exact relativeDegree_apply _ _ _ _ (induced_charge ρ h _ _ (hb j) m)
  rw [eigenCharacter_eq (fun i : WMonomial × J => wMonWeight i.1 + d i.2) (inducedBasis ρ b w) _ ht,
    eigenCharacter_eq d b _ (fun j => relativeDegree_apply _ _ _ _ (hb j)), weightSeries_prod]
  rfl

end W1Infinity.Yangian.Shifted
