module

public import W1Infinity.Degenerate.EndpointProduct
public import W1Infinity.Degenerate.Exponent

/-!
# The particle kernel is independent of the powers prefixed to the fields

Apply the shift argument successively at each position, leaving all
later variables fixed. The kernel is thus the kernel on ordinary
iterated Laurent series, including for nonintegral field exponents.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Degenerate

open VertexAlgebraTools Yangian.Shifted

variable {K : Type*} [Field K] [Algebra ℚ K] {s p : K}

namespace PointSpace

/-- Adjoin a list of untwisted positions. -/
def positions (P : PointSpace s p) (L : List (LineKind s p)) : PointSpace s p :=
  L.foldl (fun Q ℓ => Q.add ℓ 0) P

private theorem varies (F : Exponent s p) (L : List (LineKind s p)) (d : M2 s p) (x y : K)
    (h : ((F.atValue x).positions L).hom d = 0) : ((F.atValue y).positions L).hom d = 0 := by
  induction L generalizing F with
  | nil => exact F.vanishes (x := x) h y
  | cons ℓ L ih => exact ih (F.add ℓ 0) h

/-- The kernel of the particle representation is independent of the exponents. -/
theorem kernel_iff (P : PointSpace s p) (L : List (LineKind s p × K)) (d : M2 s p) :
    (P.extend L).hom d = 0 ↔ (P.positions (L.map Prod.fst)).hom d = 0 := by
  induction L generalizing P with
  | nil => exact Iff.rfl
  | cons l L ih =>
    change ((P.add l.1 (-l.2)).extend L).hom d = 0 ↔
      ((P.add l.1 0).positions (L.map Prod.fst)).hom d = 0
    rw [ih]
    exact ⟨varies (.vary P l.1) _ d (-l.2) 0, varies (.vary P l.1) _ d 0 (-l.2)⟩

end PointSpace

/-- Differential operators on ordinary scalar functions of the listed positions. -/
def particleHom (L : List (LineKind s p)) :=
  ((PointSpace.empty s p).positions L).hom

end W1Infinity.Degenerate
