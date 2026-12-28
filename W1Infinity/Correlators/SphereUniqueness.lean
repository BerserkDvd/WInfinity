module

public import W1Infinity.Correlators.FaithfulExpansion
public import W1Infinity.Correlators.Miura

/-!
# Uniqueness of the rational sphere correlator

All vacuum matrix elements of the ordered modes determine the function with poles
on the diagonals. This uses the full family of mode indices in just one order.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open W1Infinity.VOA W1Infinity.Configuration VertexSuperAlgebra

variable {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ}

/-- A rational function is the sphere correlator precisely when it has the prescribed
vacuum matrix elements at every mode index. -/
theorem eq_sphereCor_iff (ε₁ ε₂ ψ : R) (s : Fin n → ℕ) (f : ConfigRing n R) :
    f = sphereCor ε₁ ε₂ ψ s ↔ ∀ m : Fin n → ℤ,
      vacCoeff R ε₁ ε₂ ψ (modes (R := R) (fun i => tgen ε₁ ε₂ ψ (s i)) m (vac (𝕜 := R))) =
        Ser.coeff (expand R n f) (fun i => -1 - m i) := by
  constructor
  · rintro rfl
    exact vacCoeff_modes ε₁ ε₂ ψ s
  · intro h
    apply (eq_iff_expand_coeff _ _).mpr
    intro e
    have he := h (fun i => -1 - e i)
    rw [vacCoeff_modes] at he
    simpa only [sub_sub_cancel] using he.symm

/-- The expansion of the ordered vacuum correlator has exactly one rational lift. -/
theorem existsUnique_sphereCor (ε₁ ε₂ ψ : R) (s : Fin n → ℕ) :
    ∃! f : ConfigRing n R,
      cor (vacCoeff R ε₁ ε₂ ψ) (fun i => tgen ε₁ ε₂ ψ (s i)) (vac (𝕜 := R)) = expand R n f :=
  ⟨sphereCor ε₁ ε₂ ψ s, cor_tgen ε₁ ε₂ ψ s,
    fun _ h => expand_injective (h.symm.trans (cor_tgen ε₁ ε₂ ψ s))⟩

end W1Infinity.W1Inf
