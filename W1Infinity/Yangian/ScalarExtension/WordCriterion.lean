module

public import W1Infinity.Yangian.InducedModules.InductionCharacter
public import VertexAlgebraTools.Induction.InducedOrbit
import VertexAlgebraTools.Conformal.GradedInjection
import Mathlib.Tactic.Ring

/-!
# Testing induction on a homogeneous family of words

The negative words in a right basis may be replaced in the injectivity test
by any family with the same degrees. It suffices to prove independence
after applying those words to a homogeneous basis of the inducing space.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted

open VertexAlgebraTools AffineYangian W1Infinity.Fock TensorProduct VertexAlgebraTools.Induction

variable {K M J : Type*} [Field K] [Algebra ℚ K] [AddCommGroup M] [Module K M] {s p : K}

local notation "Y" => AffineYangian s p
local notation "B" => shifted s p
local notation "D" => psi s p 2

omit [Algebra ℚ K] in
/-- Degree on a pure tensor for a homogeneous element of the algebra. -/
theorem pure_charge (ρ : (B) →ₐ[K] Module.End K M) (h : K)
    (x : M) (j : ℕ) (hx : ρ (degreeMode s p) x = (h + 2 * (j : K)) • x)
    (y : Y) (n : ℕ) (hy : D * y - y * D = (2 * (n : K)) • y) :
    action ρ (D) (Induction.pure ρ y x) = (h + 2 * ((n+j : ℕ) : K)) • Induction.pure ρ y x := by
  have he : Induction.pure ρ (y * D) x = Induction.pure ρ y ((h + 2 * (j : K)) • x) := by
    rw [← hx]
    exact balance ρ y (degreeMode s p) x
  rw [action_pure, sub_eq_iff_eq_add.mp hy]
  have ha (z u : Y) : Induction.pure ρ (z+u) x = Induction.pure ρ z x + Induction.pure ρ u x := by
    simp only [Induction.pure, add_tmul, map_add]
  rw [ha, he, Nat.cast_add, show h + 2 * ((n : K) + j) = 2*n + (h + 2 * (j : K)) by ring,
    add_smul (2 * (n : K)) (h + 2 * (j : K))]
  simp only [Induction.pure, tmul_smul, ← smul_tmul', map_smul]

/-- An independent family of translates with the right degrees proves injectivity of evaluation. -/
theorem evaluate_injective_of_words (π : (Y) →ₐ[K] Module.End K M) (v : M)
    (w : Module.Basis WMonomial (B).op (Y)) (hw : ∀ m, w m = lowerWord s p m)
    (b : Module.Basis J K (orbit (B) π v)) (h : K) (d : J → ℕ) [∀ n, Finite {j // d j = n}]
    (hb : ∀ j, π (D) (b j) = (h + 2 * (d j : K)) • (b j).val)
    (u : WMonomial → Y) (hu : ∀ m, D * u m - u m * D = (2 * (wMonWeight m : K)) • u m)
    (hi : LinearIndependent K fun i : WMonomial × J => π (u i.1) (b i.2)) :
    Function.Injective (evaluate (B) π v) := by
  let ρ := orbitAction (B) π v
  let f := fun i : WMonomial × J => Induction.pure ρ (u i.1) (b i.2)
  let e := fun i : WMonomial × J => wMonWeight i.1 + d i.2
  have hf : ∀ n, Finite {i // e i = n} := finite_weightPairs wMonWeight d
  have h' (j) : ρ (degreeMode s p) (b j) = (h + 2 * (d j : K)) • b j := Subtype.ext (hb j)
  refine injective_of_graded_images (inducedBasis ρ b w) e (relativeDegree h (action ρ (D))) ?_
    (v := f) ?_ _ hi
  · rintro ⟨m, j⟩
    rw [inducedBasis_apply, hw]
    exact relativeDegree_apply _ _ _ _ (induced_charge ρ h _ _ (h' j) m)
  · rintro ⟨m, j⟩
    exact relativeDegree_apply _ _ _ _ (pure_charge ρ h _ _ (h' j) _ _ (hu m))

end W1Infinity.Yangian.Shifted
