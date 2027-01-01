module

public import W1Infinity.Degenerate.BosonSchedule

/-!
# Products realizing an ordered assignment

Fill the suffix while the prefix has zero momentum. A new endpoint on
the receiver then passes through every factor of that filled suffix.
This gives exactly the concatenation of the assigned lists of kinds.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Degenerate.BosonParameters

open VertexAlgebraTools

universe u

variable {K : Type u} [Field K] [Algebra ℚ K] (E : BosonParameters K) {z : K}

/-- Add the levels in the order of the tensor product. -/
def total (z : K) (L : List Assignment) : K :=
  L.foldl (fun a A => a + E.level A.kind) z

/-- The ordered tensor with the indicated final momenta. -/
def stack {z : K} (X : GroundTensor (E.e 0) (E.e 1) z) :
    (L : List Assignment) → GroundTensor (E.e 0) (E.e 1) (E.total z L)
  | [] => X
  | A :: L => stack (X.tensor (E.factor A.kind A.particles)) L

/-- Fields attached to one receiver with their final powers. -/
def fields (r : Fin 3) (L : List Assignment) : List (Fin 3) →
    List (LineKind (sigma₂ (E.e 0) (E.e 1)) (sigma₃ (E.e 0) (E.e 1)) × K)
  | [] => []
  | i :: l => (E.line i, E.output i (E.power i r l) L) :: fields r L l

/-- All fields from outermost to innermost. -/
def lines : List Assignment → List (LineKind (sigma₂ (E.e 0) (E.e 1)) (sigma₃ (E.e 0) (E.e 1)) × K)
  | [] => []
  | A :: L => E.fields A.kind L A.particles ++ lines L

/-- An endpoint in the first factor crosses all factors of the list `L` on its right, if it meets the crossing
conditions. -/
theorem pass_all {X Y : GroundTensor (E.e 0) (E.e 1) z} {i : Fin 3} {t : K}
    (h : GroundTensor.Step (E.e i) t X Y) {L : List Assignment} (ht : E.passes i t L) :
    GroundTensor.Step (E.e i) (E.output i t L) (E.stack X L) (E.stack Y L) := by
  induction L generalizing z t with
  | nil => exact h
  | cons A L ih =>
    rw [passes] at ht
    exact ih (E.pass A h ht.1) ht.2

private theorem fill (P : List (Fin 3) → GroundTensor (E.e 0) (E.e 1) z)
    {r : Fin 3} {L : List Assignment}
    (hP : ∀ i l, i ≠ r → GroundTensor.Step (E.e i) (E.power i r l) (P l) (P (i :: l)))
    (h₀ : (E.stack (P []) L).Product (E.lines L))
    {l : List (Fin 3)} (hl : E.receives r L l) :
    (E.stack (P l) L).Product (E.fields r L l ++ E.lines L) := by
  induction l with
  | nil => exact h₀
  | cons i l ih =>
    rw [receives] at hl
    have h := E.pass_all (hP i l hl.1) hl.2.1
    exact RightStep.prepend h (E.ne i) (E.line i).root (ih hl.2.2)

/-- Let `X` satisfy the vacuum equations, and let `L` be admissible. Then the kernel condition `EndpointProduct` holds
for the ground vector of the tensor product of `X` with the bosons of `L` and for the fields of all their particles.
-/
theorem suffix (X : GroundTensor (E.e 0) (E.e 1) z) (hx : X.Initial)
    {L : List Assignment} (hL : E.admissible L) : (E.stack X L).Product (E.lines L) := by
  induction L generalizing z with
  | nil => exact EndpointProduct.nil hx.1 hx.2
  | cons A L ih =>
    rw [admissible] at hL
    exact E.fill (fun l => X.tensor (E.factor A.kind l))
      (fun _ l h => GroundTensor.Step.left (E.start l h) X)
      (ih _ (hx.tensor (GroundTensor.initial_boson (E.nonzero A.kind) (E.charge_one A.kind))) hL.2) hL.1

/-- The tensor ground vector is obtained by taking successive leading coefficients. -/
theorem product {A : Assignment} {L : List Assignment} (h : E.admissible (A :: L)) :
    (E.stack (E.factor A.kind A.particles) L).Product (E.lines (A :: L)) := by
  rw [admissible] at h
  exact E.fill (E.factor A.kind) (fun _ l he => E.start l he)
    (E.suffix _ (GroundTensor.initial_boson (E.nonzero A.kind) (E.charge_one A.kind)) h.2) h.1

end W1Infinity.Degenerate.BosonParameters
