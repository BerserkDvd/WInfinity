module

public import VertexAlgebraTools.Conformal.GradedCharacter

/-!
# Relabeling the vectors in a homogeneous basis

Equality of characters gives a bijection in each finite degree. Combine
the bijections before changing the index type of the basis.
-/

@[expose] public section

namespace VertexAlgebraTools

variable {I J R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Let `J` have as many labels of every degree as `I`. Then a basis of eigenvectors with the eigenvalues `u i`,
`i ∈ I`, can be indexed by `J` such that the eigenvalues are `v j`. -/
theorem relabel_basis (u : I → ℕ) (v : J → ℕ)
    [∀ n, Finite {i // u i = n}] [∀ n, Finite {j // v j = n}]
    (h : weightSeries u = weightSeries v) (b : Module.Basis I R M) (E : Module.End R M)
    (he : ∀ i, E (b i) = (u i : R) • b i) :
    ∃ c : Module.Basis J R M, ∀ j, E (c j) = (v j : R) • c j := by
  classical
  have e (n : ℕ) : Nonempty ({j // v j = n} ≃ {i // u i = n}) := by
    let := Fintype.ofFinite {i // u i = n}
    let := Fintype.ofFinite {j // v j = n}
    have hc := congrArg (PowerSeries.coeff n) h.symm
    simp only [weightSeries, PowerSeries.coeff_mk, Int.natCast_inj, Nat.card_eq_fintype_card] at hc
    exact ⟨Fintype.equivOfCardEq hc⟩
  let f := fun n => (e n).some
  refine ⟨b.reindex (Equiv.ofFiberEquiv f).symm, fun j => ?_⟩
  rw [Module.Basis.reindex_apply, Equiv.symm_symm, he, Equiv.ofFiberEquiv_map f j]

end VertexAlgebraTools
