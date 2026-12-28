module

public import W1Infinity.MiuraFields
public import W1Infinity.SymbolCoeff
public import W1Infinity.VertexAlgebra.Closure

/-!
# Vacuum functional and generation by Miura fields
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

universe u

namespace W1Inf

section Functional

variable {R : Type u} [CommRing R] [Algebra ℚ R]

omit [Algebra ℚ R] in
/-- The functional on the Fock space in terms of symbols. -/
theorem counit_eq_constantCoeff {N : ℕ} {φ : R} (v : MultiHeisenbergVOA R N φ) :
    MultiHeisenbergVOA.counit v = MvPolynomial.constantCoeff (symbol v) := by
  rw [MultiHeisenbergVOA.counit_apply, symbol_apply]
  have h : (MvPolynomial.aeval (0 : Fin N × ℕ → R)) =
      (MvPolynomial.aeval (0 : Fin N → R)).comp (symHom R N) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, r⟩
    rw [AlgHom.comp_apply, symHom_X, MvPolynomial.aeval_X]
    split
    · rw [MvPolynomial.aeval_X]; rfl
    · rw [map_zero]; rfl
  rw [h, AlgHom.comp_apply, MvPolynomial.aeval_zero]
  rfl

omit [Algebra ℚ R] in
theorem constantCoeff_esymmSubst {N : ℕ} (f : MvPolynomial (Fin N) R) :
    MvPolynomial.constantCoeff (esymmSubst R N f) = MvPolynomial.constantCoeff f := by
  have h : (MvPolynomial.constantCoeff (σ := Fin N) (R := R)).comp (esymmSubst R N).toRingHom =
      MvPolynomial.constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change MvPolynomial.constantCoeff (esymmSubst R N (MvPolynomial.C r)) = _
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
    · intro i
      change MvPolynomial.constantCoeff (esymmSubst R N (MvPolynomial.X i)) = _
      have e : esymmSubst R N (MvPolynomial.X i) = MvPolynomial.esymm (Fin N) R (i.1 + 1) :=
        MvPolynomial.aeval_X _ i
      rw [e, MvPolynomial.constantCoeff_X, MvPolynomial.esymm, map_sum]
      refine Finset.sum_eq_zero fun t ht => ?_
      rw [map_prod]
      have hc : t.card = i.1 + 1 := (Finset.mem_powersetCard.mp ht).2
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < t.card)
      exact Finset.prod_eq_zero hj (MvPolynomial.constantCoeff_X R j)
  exact congrArg (fun g => g f) h

/-- The free-field realization preserves the vacuum expectation value. -/
theorem counit_toFock (ε₁ ε₂ : Rˣ) (N : ℕ) (x : W1Inf R ε₁ ε₂ (N * level₃ ε₁ ε₂)) :
    MultiHeisenbergVOA.counit (toFock ε₁ ε₂ N x) = vacCoeff R _ _ _ x := by
  rw [counit_eq_constantCoeff, ← esymmSubst_symPoly, constantCoeff_esymmSubst, constantCoeff_symPoly]
  rfl

end Functional

section Generation

variable {R : Type u} [CommRing R] [Algebra ℚ R]

/-- The strong generators generate the vertex algebra. -/
theorem vertexClosure_gen (ε₁ ε₂ ψ : R) : vertexClosure R (Set.range (gen ε₁ ε₂ ψ)) = ⊤ := by
  rw [eq_top_iff, ← allWords_gen ε₁ ε₂ ψ]
  exact allWords_le vac_mem_vertexClosure fun s r x hx =>
    prod_mem_vertexClosure _ _ _ (subset_vertexClosure ⟨s, rfl⟩) hx

/-- The Miura coefficients generate when their common scalar factor is invertible. -/
theorem vertexClosure_tgen {ε₁ ε₂ : R} (h : IsUnit (ε₁ * ε₂)) (ψ : R) :
    vertexClosure R (Set.range (tgen ε₁ ε₂ ψ)) = ⊤ := by
  obtain ⟨p, hp⟩ := h
  rw [eq_top_iff, ← vertexClosure_gen ε₁ ε₂ ψ]
  refine vertexClosure_le ⟨vac_mem_vertexClosure, ?_, prod_mem_vertexClosure⟩
  rintro _ ⟨s, rfl⟩
  have h1 : gen ε₁ ε₂ ψ s = ((p⁻¹ : Rˣ) : R) • tgen ε₁ ε₂ ψ (s + 1) := by
    change _ = _ • (ε₁ * ε₂) • gen ε₁ ε₂ ψ s
    rw [← hp, smul_smul, Units.inv_mul, one_smul]
  rw [h1]
  exact Submodule.smul_mem _ _ (subset_vertexClosure ⟨s + 1, rfl⟩)

end Generation

end W1Inf

end W1Infinity
