module

public import W1Infinity.Yangian.Symmetric.SymmetricCriterion
public import W1Infinity.Yangian.Modes.RecoveredFields
public import VertexAlgebraTools.Modules.FieldRelations

/-!
# An intrinsic criterion for the whole weak category

The input is a Yangian representation. Compute three series and
test truncation and the vanishing of relations. No vertex module
on the given vector space occurs in these tests.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Sym.Recovery

open VertexAlgebraTools GeneratingFunctions W1Infinity.Yangian Yangian.AffineYangian

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]
  {s p : R} (z : R) (ρ : AffineYangian s p →ₐ[R] Module.End R M)

/-- The recovered series in vertex indexing. -/
def modes (hj : Smooth (jMode ρ)) : Fin 3 → ℤ → Module.End R M
  | 0 => jMode ρ
  | 1 => fun n => lMode z ρ hj (n-1)
  | 2 => fun n => vMode z ρ hj (n-2)

/-- The computed fields once truncation has been verified. -/
def fields (hj : Smooth (jMode ρ)) (ht : ∀ i, Smooth (modes z ρ hj i)) (i : Fin 3) : VField R M :=
  ⟨modes z ρ hj i, ht i⟩

/-- Test all finite expressions in the three fields. The test makes sense at arbitrary parameters. -/
def Admissible : Prop :=
  ρ (psi s p 0) = z • 1 ∧ ∃ hj : Smooth (jMode ρ), ∃ ht : ∀ i, Smooth (modes z ρ hj i),
    FieldRelations (low s p z) (fields z ρ hj ht)

variable {z ρ}

section Given

variable [VertexModule R (W1Sym R s p z) M]

private theorem modes_eq (h : Corresponds s p z ρ) (hj : Smooth (jMode ρ)) (i : Fin 3) (n : ℤ) :
    modes z ρ hj i n = VertexModule.act (R := R) (M := M) n (low s p z i) := by
  fin_cases i
  · exact congrFun (jMode_eq h) n
  · change lMode z ρ hj (n-1) = _
    rw [lMode_eq hj h, stressMode, sub_add_cancel]
    rfl
  · change vMode z ρ hj (n-2) = _
    rw [vMode_eq hj h, thirdMode, sub_add_cancel]
    rfl

/-- Necessity uses the iterate identity on the given weak module. -/
theorem admissible_of_corresponds (h : Corresponds s p z ρ) : Admissible z ρ := by
  have hj : Smooth (jMode ρ) := by rw [jMode_eq h]; exact current_smooth s p z M
  have ht (i) : Smooth (modes z ρ hj i) := by
    intro x
    obtain ⟨N, hN⟩ := VertexModule.truncation (R := R) (low s p z i) x
    exact ⟨N, fun n hn => by rw [modes_eq h hj]; exact hN n hn⟩
  refine ⟨h.psi_zero, hj, ht, fieldRelations_of_module ?_⟩
  intro i
  exact VField.ext (funext fun n => (modes_eq h hj i n).symm)

private theorem agrees {hj : Smooth (jMode ρ)} {ht : ∀ i, Smooth (modes z ρ hj i)}
    (h : ∀ i, moduleField (R := R) M (low s p z i) = fields z ρ hj ht i)
    {τ : AffineYangian s p →ₐ[R] Module.End R M} (k : Corresponds s p z τ) : τ = ρ := by
  have hm (i n) : VertexModule.act (R := R) (M := M) n (low s p z i) = modes z ρ hj i n :=
    congrArg (fun A : VField R M => A.mode n) (h i)
  have hJ : current s p z M = jMode ρ := funext fun n => hm 0 n
  have hL : stressMode s p z M = lMode z ρ hj := by
    funext n
    rw [stressMode, hm]
    change lMode z ρ hj (n+1-1) = _
    rw [add_sub_cancel_right]
  have hV : thirdMode s p z M = vMode z ρ hj := by
    funext n
    rw [thirdMode, hm]
    change vMode z ρ hj (n+2-2) = _
    rw [add_sub_cancel_right]
  apply hom_ext_three
  · rw [k.e_zero, hJ, jMode_neg_one]
  · rw [k.f_zero, hJ, jMode_one, neg_neg]
  · have hh : energy s p z M = hamiltonian p z (jMode ρ) (lMode z ρ hj) (vMode z ρ hj) hj := by
      unfold energy
      exact (show ∀ X Y : ℤ → Module.End R M, ∀ hx hy, X = Y →
        hamiltonian p z X (stressMode s p z M) (thirdMode s p z M) hx =
          hamiltonian p z Y (lMode z ρ hj) (vMode z ρ hj) hy by
        rintro _ _ _ _ rfl; rw [hL, hV]) _ _ _ _ hJ
    rw [k.psi_three, hh, hL, cartan]

end Given

/-- Exactly the admissible Yangian actions come from weak modules. The vertex structure is unique. -/
theorem weak_criterion :
    (∃! _ : VertexModule R (W1Sym R s p z) M, Corresponds s p z ρ) ↔ Admissible z ρ := by
  constructor
  · rintro ⟨D, hD, _⟩
    exact admissible_of_corresponds hD
  rintro ⟨_, hj, ht, hr⟩
  obtain ⟨D, hD⟩ := hr.realize (fun A hv hp hl => eq_top_of_low A hv hp hl)
  obtain ⟨τ, k, _⟩ := existsUnique_yangian (M := M) (s := s) (p := p) z
  have he := agrees hD k
  subst τ
  exact ⟨D, k, fun E hE => unique_vertex (D := E) (E := D) hE k⟩

end W1Infinity.W1Sym.Recovery
