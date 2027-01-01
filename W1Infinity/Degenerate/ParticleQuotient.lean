module

public import W1Infinity.Degenerate.ParticleKernel
public import W1Infinity.Degenerate.SurfaceLines
public import VertexAlgebraTools.LinearAlgebra.CyclicImage

/-!
# The finite particle quotient for right endpoints

A product of right fields gives a representation of the algebra of
differential operators on the same list of positions on the cyclic
space of any coefficient. For one boson the coefficient of index zero
at every step is the new ground vector. This gives the quotient for
arbitrarily many compatible lines, in any order.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Degenerate

open VertexAlgebraTools Yangian.Shifted GeneratingFunctions W1Infinity.W1Inf

variable {K : Type*} [Field K] [Algebra ℚ K] {a b z : K}
  {M : Type*} [AddCommGroup M] [Module K M] [VertexModule K (W1Inf K a b z) M]

/-- The action on the cyclic space factors through the untwisted scalar particle image. -/
theorem EndpointProduct.factor {v : M} {L : List (LineKind (sigma₂ a b) (sigma₃ a b) × K)}
    (h : EndpointProduct a b z v L) :
    ∃ ρ : (particleHom (L.map Prod.fst)).range →ₐ[K]
        Module.End K (cyclicSubspace (m2Action a b z M) v),
      ∀ d (x : cyclicSubspace (m2Action a b z M) v),
        (ρ ((particleHom (L.map Prod.fst)).rangeRestrict d) x).val = m2Action a b z M d x.val := by
  apply cyclicSubspace.factor
  exact fun d hd => h.annihilates ((PointSpace.kernel_iff _ L d).mpr hd)

/-- An allowed endpoint on the boson at level z. -/
structure BosonEnd (a b z : K) where
  ε : K
  ne : ε ≠ 0
  root : ε^3 + sigma₂ a b * ε = sigma₃ a b
  allowed : z * ε * (ε - sigma₃ a b * z) = 1

namespace BosonEnd

/-- The kind of the scalar variable associated to an endpoint. -/
def kind (l : BosonEnd a b z) : LineKind (sigma₂ a b) (sigma₃ a b) :=
  ⟨l.ε, l.ε⁻¹, inv_mul_cancel₀ l.ne, l.root⟩

/-- Sum of the charges, from inside to outside. -/
def momentum : List (BosonEnd a b z) → K
  | [] => 0
  | l :: L => momentum L + l.ε⁻¹

/-- Endpoints and their powers on the intermediate ground vectors. -/
def powers : List (BosonEnd a b z) → List (LineKind (sigma₂ a b) (sigma₃ a b) × K)
  | [] => []
  | l :: L => (l.kind, l.ε⁻¹ * z⁻¹ * momentum L) :: powers L

variable (hz : z ≠ 0) (hc : centralCharge a b z = 1)

/-- The product of the endpoint fields has the required ground coefficient. -/
theorem ground (L : List (BosonEnd a b z)) :
    EndpointProduct a b z (fockVac hz hc (momentum L)) (powers L) := by
  induction L with
  | nil => exact EndpointProduct.nil (energyOp_fockVac hz hc) (modeJ_fockVac hz hc)
  | cons l L ih =>
    have h := ih.cons l.kind (l.ε⁻¹ * z⁻¹ * momentum L)
      (isBoundedField_fockField hz hc (momentum L) l.ε⁻¹)
      (isInsertion_fieldRight hz hc (momentum L) l.ne l.allowed) 0
    rw [fockField_vac] at h
    exact h

/-- The cyclic subspace at the endpoint momentum is a module over the image
on ordinary functions of precisely the given positions. -/
theorem quotient (L : List (BosonEnd a b z)) :
    let π := m2Action a b z (FockSpace hz hc (momentum L))
    let U := cyclicSubspace π (fockVac hz hc (momentum L))
    let f := particleHom (L.map kind)
    ∃ ρ : f.range →ₐ[K] Module.End K U, ∀ d (x : U), (ρ (f.rangeRestrict d) x).val = π d x.val := by
  have e : (powers L).map Prod.fst = L.map kind := by
    induction L with
    | nil => rfl
    | cons l L ih => rw [powers, List.map_cons, ih, List.map_cons]
  have h := (ground hz hc L).factor
  rw [e] at h
  exact h

end BosonEnd

end W1Infinity.Degenerate
