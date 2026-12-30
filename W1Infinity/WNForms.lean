module

public import W1Infinity.Truncation
public import VertexAlgebraTools.Constructions.SubalgebraIsomorphisms

/-!
# Identifying two normalizations of the finite algebra `W_N`

For units `ε₁, ε₂`, the realization at `ψ = N κ₃` has image `wN ε₁ ε₂ N` inside
`N` free bosons of level `κ₃ = -1/(ε₁ε₂)`. Gaiotto–Rapčák–Zhou (arXiv:2309.16929, §3)
use the algebra `finiteMiura ε₁ ε₂ N` inside bosons of level `α + 1` with `α = ε₃/ε₁`.

The two free-field maps agree after the change of normalization `Jᵢ ↦ ε₂ jᵢ`.
Surjectivity of `toFiniteMiura` identifies the images. Restricting the isomorphism
of the ambient bosons then gives `wNEquivMiura`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open VertexAlgebraTools W1Infinity.Fock

variable {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₂ : Rˣ) (N : ℕ)

/-- The image of the normalized Miura map is the rescaled finite algebra. -/
theorem wN_eq_map_wLSubalgebra :
    (wN ε₁ ε₂ N).carrier =
      (finiteMiura ε₁ ε₂ N).carrier.map (finiteRescaling ε₁ ε₂ N).toLinearEquiv.toLinearMap := by
  ext v
  constructor
  · rintro ⟨x, _, rfl⟩
    exact ⟨_, (toFiniteMiura ε₁ ε₂ N x).property, (toFock_via_finiteMiura ε₁ ε₂ N x).symm⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, hx⟩ := toFiniteMiura_surjective ε₁ ε₂ N ⟨z, hz⟩
    refine ⟨x, trivial, ?_⟩
    change toFock ε₁ ε₂ N x = _
    rw [toFock_via_finiteMiura, hx]
    rfl

/-- The isomorphism between the two finite algebras is the restriction of the ambient one. -/
def wNEquivMiura : VertexAlgEquiv R (finiteMiura ε₁ ε₂ N).carrier (wN ε₁ ε₂ N).carrier :=
  (finiteRescaling ε₁ ε₂ N).restrict (wN_eq_map_wLSubalgebra ε₁ ε₂ N).symm

/-- On each element this is the same normalization as on the ambient bosons. -/
theorem wNEquivMiura_apply (x : (finiteMiura ε₁ ε₂ N).carrier) :
    (wNEquivMiura ε₁ ε₂ N x : FreeBosons R N (level₃ ε₁ ε₂)) =
      finiteRescaling ε₁ ε₂ N x := rfl

/-- The finite quotient map followed by the isomorphism agrees with the original realization. -/
theorem wNEquivMiura_toFiniteMiura (x : W1Inf R ε₁ ε₂ (N * level₃ ε₁ ε₂)) :
    (wNEquivMiura ε₁ ε₂ N (toFiniteMiura ε₁ ε₂ N x)).val = toFock ε₁ ε₂ N x :=
  (toFock_via_finiteMiura ε₁ ε₂ N x).symm

/-- The equivalence with the finite algebra of Gaiotto–Rapčák–Zhou. -/
alias wNEquivGRZ := wNEquivMiura

/-- The formula for this equivalence inside the ambient Fock space. -/
alias wNEquivGRZ_apply := wNEquivMiura_apply

end W1Infinity.W1Inf
