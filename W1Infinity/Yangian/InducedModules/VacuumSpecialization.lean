module

public import W1Infinity.Yangian.Cuts.SymmetricWords
public import W1Infinity.Yangian.InducedModules.VacuumSpan

/-!
# Change of coefficients for the induced vacuum

Specialization carries each defining relation to the same relation over the
new ring. In particular the images of the negative words are independent if
they are independent after an injective change of scalars.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted

open VertexAlgebraTools GeneratingFunctions W1Infinity.Fock AffineYangian

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
  {s p : R} {s' p' : S} (g : R →+* S) (h : g s = s') (k : g p = p') (z : R)

local notation "sp" => AffineYangian.specialize g h k
local notation "V" => vacuumRelations s p z
local notation "V'" => vacuumRelations s' p' (g z)

private theorem specialize_generator {x : AffineYangian s p} (hx : x ∈ vacuumGenerators s p z) :
    sp x ∈ vacuumGenerators s' p' (g z) := by
  rcases hx with (rfl | rfl) | ⟨d, rfl⟩
  · rw [map_sub, specialize_psi, specialize_scalar]
    exact Or.inl (Or.inl rfl)
  · rw [specialize_m2ToYangian, M2.specialize_t]
    exact Or.inl (Or.inr rfl)
  · rw [specialize_m2ToYangian, M2.specialize_t]
    exact Or.inr ⟨d, rfl⟩

/-- The canonical map on vacuum quotients induced by a parameter map. -/
def specializeVacuum : InducedVacuum s p z →ₛₗ[g] InducedVacuum s' p' (g z) :=
  let F : AffineYangian s p →ₛₗ[g] InducedVacuum s' p' (g z) :=
    { toFun := fun y => (V').mkQ (sp y)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun r x => by rw [specialize_smul, map_smul] }
  (V).liftQ F (by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, b, hb, rfl⟩
    change (V').mkQ (sp (a*b)) = 0
    rw [map_mul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨_, _, specialize_generator g h k z hb, rfl⟩)

/-- Specialization carries each spanning word to the corresponding word. -/
theorem specializeVacuum_word (m : WMonomial) :
    specializeVacuum g h k z (vacuumWord s p z m) = vacuumWord s' p' (g z) m := by
  change (V').mkQ (sp (lowerWord s p m)) = _
  rw [specialize_lowerWord]
  rfl

include h k in
/-- Independence of the negative words descends along injective maps. -/
theorem independent_vacuumWord_of_injective (hg : Function.Injective g)
    (hi : LinearIndependent S (vacuumWord s' p' (g z))) : LinearIndependent R (vacuumWord s p z) := by
  rw [linearIndependent_iff'] at hi ⊢
  intro t c hc i hi'
  have H := congrArg (specializeVacuum g h k z) hc
  simp only [map_sum, map_smulₛₗ, specializeVacuum_word, map_zero] at H
  exact hg ((hi t (fun j => g (c j)) H i hi').trans (map_zero g).symm)

end W1Infinity.Yangian.Shifted
