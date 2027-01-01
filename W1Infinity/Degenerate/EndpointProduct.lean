module

public import W1Infinity.Degenerate.ParticlePair

/-!
# The particle ideal kills coefficients of products of right endpoints

Start with a vector killed by the energy and by the nonnegative current
modes. Retain an arbitrary outside junction, so one can move the outermost
field into that junction in the induction step. Both the separating
pairing and the coefficientwise left action survive this operation.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Degenerate

open VertexAlgebraTools FormalCalculus Yangian.Particles Yangian.Shifted GeneratingFunctions W1Infinity.W1Inf

universe u v

variable {R : Type v} [CommRing R] [Algebra ℚ R] {s p : R}

/-- Ordered variables of the product, starting with the outermost field.
The scalar action has opposite exponents to the fields. -/
def PointSpace.extend (P : PointSpace s p) (L : List (LineKind s p × R)) : PointSpace s p :=
  L.foldl (fun Q l => Q.add l.1 (-l.2)) P

variable {a b z : R} {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [VertexModule R (W1Inf R a b z) M] [VertexModule R (W1Inf R a b z) N]

/-- The particle kernel condition in every outside junction. -/
def EndpointProduct (a b z : R) {M : Type u} [AddCommGroup M] [Module R M]
    [VertexModule R (W1Inf R a b z) M] (v : M)
    (L : List (LineKind (sigma₂ a b) (sigma₃ a b) × R)) : Prop :=
  ∀ (X : JunctionSpace.{u} (sigma₂ a b) (sigma₃ a b) z 0) (Ω : M →ₗ[R] X.carrier),
    X.IsJunction Ω → ∀ (P : PointSpace (sigma₂ a b) (sigma₃ a b))
      (V : Type u) [AddCommGroup V] [Module R V], ParticlePair X P V →
    ∀ d, (P.extend L).hom d = 0 → X.leftHom d (Ω v) = 0

namespace EndpointProduct

variable {L : List (LineKind (sigma₂ a b) (sigma₃ a b) × R)} {v : M}

/-- The empty product on a vector satisfying the vacuum equations. -/
theorem nil (hE : energyOp a b z M v = 0) (hJ : ∀ n : ℕ, modeJ a b z M n v = 0) :
    EndpointProduct a b z v [] := by
  intro X Ω h P V _ _ B d hd
  refine (X.leftHom_eq_rightHom ?_ (fun n => ?_) d).trans (B.right_zero hd _)
  · obtain ⟨k, hk⟩ := (h.energy v).exists
    rw [hk, hE, map_zero, zero_add, Finset.sum_eq_zero fun m _ => by
      rw [hJ, map_zero, map_zero, smul_zero], smul_zero, add_zero]
  · rw [h.current, hJ, map_zero, zero_add]

/-- Extract any coefficient of one more bounded field ending on the right. -/
theorem cons (h : EndpointProduct a b z v L) (ℓ : LineKind (sigma₂ a b) (sigma₃ a b))
    (t : R) {φ : ℤ → M →ₗ[R] N}
    (hφ : IsBoundedField φ)
    (hi : IsInsertion a b z (rightEnd ℓ.ε ℓ.ε' t) (fieldOp φ)) (i : ℤ) :
    EndpointProduct a b z (φ i v) ((ℓ, t) :: L) := by
  intro X Ω hΩ P V _ _ B d hd
  have e := h (X.addRight ℓ t) (fieldComp Ω φ hφ) (hΩ.compRight hφ hi)
    (P.add ℓ (-t)) V (B.add ℓ t) d hd
  rw [JunctionSpace.leftHom_addRight] at e
  have hcoeff := congrArg (fun f : HahnSeries ℤ X.carrier => f.coeff i) e
  change X.leftHom d (Ω (φ i v)) = 0 at hcoeff
  exact hcoeff

/-- An element of the algebra of M2 branes that acts by zero on the functions of the positions in `L` annihilates `v`.
-/
theorem annihilates (h : EndpointProduct a b z v L) {d : M2 (sigma₂ a b) (sigma₃ a b)}
    (hd : ((PointSpace.empty (sigma₂ a b) (sigma₃ a b)).extend L).hom d = 0) : m2Action a b z M d v = 0 := by
  have e : (JunctionSpace.ofModule a b z M).leftHom = m2Action a b z M := by
    apply m2Action_unique a b z M
    · intro n
      exact (JunctionSpace.ofModule a b z M).left.m2.hom_vertical n
    · exact (JunctionSpace.ofModule a b z M).left.m2.hom_energy
  have h' := h (JunctionSpace.ofModule a b z M) LinearMap.id
    (isJunction_id (ε₁ := a) (ε₂ := b) (ψ := z)) (.empty _ _) M (ParticlePair.base a b z M) d hd
  rw [← e]
  exact h'

end EndpointProduct

end W1Infinity.Degenerate
