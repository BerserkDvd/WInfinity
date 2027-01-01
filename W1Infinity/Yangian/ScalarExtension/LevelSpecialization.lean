module

public import W1Infinity.Yangian.Restriction.M2Highest

/-!
# Changing the coefficients of a chart at fixed level

On the polynomial presentation the two maps agree on constants and on
the central indeterminate. This gives naturality on every chart operator.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted

open VertexAlgebraTools AffineYangian Polynomial

variable {K L : Type*} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L]
  (g : K →+* L) {s p : K} {t q : L} (hs : g s = t) (hp : g p = q)

local notation "A" => M2 s p
local notation "B" => shifted s p
local notation "F" => M2.specialize g hs hp

omit [Algebra ℚ K] [Algebra ℚ L] in
/-- Restriction of the Yangian coefficient homomorphism to the chart. -/
def chartSpecialize : shifted s p →+* shifted t q :=
  ((specialize g hs hp).comp (shifted s p).val.toRingHom).codRestrict (shifted t q)
    (fun x => specialize_mem_shifted g hs hp x.property)

local notation "G" => chartSpecialize g hs hp

/-- Specialization respects the inclusion of the M2 algebra. -/
theorem chartSpecialize_intoShifted (x : A) :
    G (intoShifted s p x) = intoShifted t q (F x) := Subtype.ext (specialize_m2ToYangian g hs hp x)

omit [Algebra ℚ K] [Algebra ℚ L] in
/-- The central variable specializes to the central variable. -/
theorem chartSpecialize_central :
    G (centralLetter s p) = centralLetter t q :=
  Subtype.ext (show specialize g hs hp (-psi s p 0) = -psi t q 0 by rw [map_neg, specialize_psi])

omit [Algebra ℚ K] [Algebra ℚ L] in
/-- Specialization preserves each lowering generator. -/
theorem chartSpecialize_down (j : ℕ) : G (down s p j) = down t q j :=
  Subtype.ext (specialize_f g hs hp j)

omit [Algebra ℚ K] [Algebra ℚ L] in
/-- Specialization preserves each Cartan generator. -/
theorem chartSpecialize_cartan (j : ℕ) : G (cartan s p j) = cartan t q j :=
  Subtype.ext (specialize_psi g hs hp j)

variable (hi : Function.Bijective (centralEvaluation s p)) (hj : Function.Bijective (centralEvaluation t q))

/-- Every letter evaluated at level z specializes to the same letter at the image of z. -/
theorem specialize_atLevel (z : K) (x : B) :
    F (atLevel hi z x) = atLevel hj (g z) (G x) := by
  let f := (F).comp (atLevel hi z).toRingHom
  let k := (atLevel hj (g z)).toRingHom.comp (G)
  have e : f.comp (centralEvaluation s p).toRingHom = k.comp (centralEvaluation s p).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a
      change F (atLevel hi z (centralEvaluation s p (C a))) =
        atLevel hj (g z) (G (centralEvaluation s p (C a)))
      rw [centralEvaluation_C, atLevel_intoShifted, chartSpecialize_intoShifted, atLevel_intoShifted]
    · change F (atLevel hi z (centralEvaluation s p X)) =
        atLevel hj (g z) (G (centralEvaluation s p X))
      rw [centralEvaluation_X, chartSpecialize_central, atLevel_centralLetter, atLevel_centralLetter,
        M2.specialize_scalar, map_neg]
  obtain ⟨a, rfl⟩ := hi.2 x
  exact DFunLike.congr_fun e a

end W1Infinity.Yangian.Shifted
