module

public import W1Infinity.Yangian.Cuts.CentralPolynomial
public import W1Infinity.Yangian.Cuts.Overlap
public import W1Infinity.Yangian.Shifted.Rotation
import W1Infinity.Yangian.Restriction.HighestDescent

/-!
# Moving the cut from one family of modes to the other

Use the quarter turn on M2 and negate the independent level variable.
The result fixes the operator that generates the two sequences by
commutators. Its fourth power fixes all generators. Composing with
the reflection gives the change of cut of D. Gaiotto and J. Oh,
arXiv:1907.06495, (5.11).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted.ChangeCut

open VertexAlgebraTools AffineYangian SphereGluing Polynomial

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] [Algebra ℚ R] (s p : R)

local notation "B" => shifted s p
local notation "Y" => AffineYangian s p

/-- Raising modes in the origin chart, numbered after the cut. -/
def up (j : ℕ) : B := ⟨_, e_mem₀ s p j⟩

/-- Lowering modes in the origin chart. -/
def down (j : ℕ) : B := ⟨_, f_mem₀ s p j⟩

/-- Cartan modes in the origin chart. -/
def weight (j : ℕ) : B := ⟨_, p_mem₀ s p j⟩

/-- The turn on polynomial coefficients, composed with negation on the central variable. -/
def evaluate : Polynomial (M2 s p) →ₐ[R] (B) where
  toRingHom := eval₂RingHom' ((intoShifted s p).comp (M2.turn s p)).toRingHom (-centralLetter s p)
    (fun x => Subtype.ext ((show Commute (m2ToYangian s p (M2.turn s p x)) (psi s p 0) from
      psi_zero_comm _).neg_right.neg_right.eq))
  commutes' r := by
    rw [Polynomial.algebraMap_apply]
    change eval₂ _ _ (C _) = _
    rw [eval₂_C]
    exact ((intoShifted s p).comp (M2.turn s p)).commutes r

variable {s p} (hi : Function.Bijective (centralEvaluation s p))

/-- Transport the turn through the polynomial presentation of the chart. -/
def rotate : (B) →ₐ[R] (B) :=
  (evaluate s p).comp (AlgEquiv.ofBijective _ hi).symm.toAlgHom

private theorem eval (q : Polynomial (M2 s p)) : rotate hi (centralEvaluation s p q) = evaluate s p q := by
  let a := AlgEquiv.ofBijective _ hi
  change evaluate s p (a.symm (a q)) = _
  rw [a.symm_apply_apply]

private theorem coeff (x : M2 s p) : rotate hi (intoShifted s p x) = intoShifted s p (M2.turn s p x) := by
  rw [← centralEvaluation_C, eval]
  exact eval₂_C _ _

local notation "U" => up s p
local notation "V" => down s p
local notation "P" => weight s p
local notation "T" => M2.t s p
local notation "ι" => intoShifted s p

private theorem level : rotate hi (P 0) = -P 0 := by
  have h : rotate hi (centralLetter s p) = -centralLetter s p := by
    rw [← centralEvaluation_X, eval, centralEvaluation_X]
    exact eval₂_X _ _
  change rotate hi (-P 0) = -(-P 0) at h
  rwa [map_neg, neg_inj] at h

private theorem first : ι (T 1 0) = -U 0 :=
  Subtype.ext ((m2ToYangian_t s p 1 0).trans m2Mode_one_zero)

private theorem second : ι (T 0 1) = -V 0 :=
  Subtype.ext ((m2ToYangian_t s p 0 1).trans vertical_one)

private theorem third : ι (T 2 1) = U 1 + p • (P 0 * U 0) :=
  Subtype.ext ((m2ToYangian_t s p 2 1).trans m2Mode_two_one)

private theorem fourth : ι (T 1 2) = V 1 + p • (P 0 * V 0) :=
  Subtype.ext ((m2ToYangian_t s p 1 2).trans m2Mode_one_two)

private theorem up_zero : rotate hi (U 0) = -V 0 := by
  have h := coeff hi (T 1 0)
  rwa [first, map_neg, M2.turn_horizontal, map_neg, second, neg_inj] at h

private theorem down_zero : rotate hi (V 0) = U 0 := by
  have h := coeff hi (T 0 1)
  rwa [second, map_neg, M2.turn_vertical, first, neg_inj] at h

private theorem up_one : rotate hi (U 1) = V 1 := by
  have h := coeff hi (T 2 1)
  rwa [third, map_add, map_smul, map_mul, level, up_zero, neg_mul_neg, M2.turn_two_one, fourth,
    add_left_inj] at h

private theorem down_one : rotate hi (V 1) = -U 1 := by
  have h := coeff hi (T 1 2)
  rwa [fourth, map_add, map_smul, map_mul, level, down_zero, neg_mul, smul_neg, M2.turn_one_two, map_neg,
    third, neg_add, add_left_inj] at h

omit [Algebra ℚ R] in
private theorem mixed (i j : ℕ) : ⁅U i, V j⁆ = P (i + j + 1) := by
  apply Subtype.ext
  change ⁅e s p (i + 1), f s p j⁆ = psi s p _
  rw [(relations s p).ef, Nat.succ_add]

private def generator (s p : R) : shifted s p :=
  ratInv R 6 • (weight s p 3 - p • (weight s p 0 * weight s p 2))

private theorem fixed : rotate hi (generator s p) = generator s p := by
  have a : rotate hi (P 2) = -P 2 := by
    rw [show P 2 = ⁅U 1, V 0⁆ from (mixed 1 0).symm, ← AlgHom.coe_toLieHom, LieHom.map_lie]
    change ⁅rotate hi (U 1), rotate hi (V 0)⁆ = _
    rw [up_one, down_zero, ← lie_skew, mixed, mixed]
  have b : rotate hi (P 3) = P 3 := by
    rw [show P 3 = ⁅U 1, V 1⁆ from (mixed 1 1).symm, ← AlgHom.coe_toLieHom, LieHom.map_lie]
    change ⁅rotate hi (U 1), rotate hi (V 1)⁆ = _
    rw [up_one, down_one, lie_neg, lie_skew]
  rw [generator, map_smul, map_sub, b, map_smul, map_mul, a, level, neg_mul_neg]

private theorem step_up (j : ℕ) : ⁅generator s p, U j⁆ = U (j + 1) :=
  Subtype.ext (shiftElt_lie_e (j + 1))

private theorem step_down (j : ℕ) : ⁅generator s p, V j⁆ = -V (j + 1) :=
  Subtype.ext (shiftElt_lie_f j)

private theorem bracket (a b : B) : rotate hi ⁅a, b⁆ = ⁅rotate hi a, rotate hi b⁆ :=
  (rotate hi).toLieHom.map_lie a b

/-- Rotation of the raising family. -/
theorem rotate_up (j : ℕ) : rotate hi (U j) = (-1 : R)^(j+1) • V j := by
  induction j with
  | zero => simp [up_zero]
  | succ j ih =>
    rw [← step_up, bracket, fixed, ih, lie_smul, step_down, pow_succ _ (j + 1), mul_neg_one, neg_smul, smul_neg]

/-- Rotation of the lowering family. -/
theorem rotate_down (j : ℕ) : rotate hi (V j) = (-1 : R)^j • U j := by
  induction j with
  | zero => simp [down_zero]
  | succ j ih =>
    rw [← neg_neg (V (j + 1)), ← step_down, map_neg, bracket, fixed, ih, lie_smul, step_up,
      pow_succ, mul_neg_one, neg_smul]

/-- Rotation of the Cartan family. -/
theorem rotate_weight (j : ℕ) : rotate hi (P j) = (-1 : R)^(j+1) • P j := by
  cases j with
  | zero => simp [level]
  | succ j =>
    rw [show P (j+1) = ⁅U j, V 0⁆ from (mixed j 0).symm, bracket, rotate_up, down_zero, smul_lie,
      ← lie_skew (V j), mixed, mixed, Nat.zero_add, pow_succ _ (j+1), mul_neg_one, neg_smul, smul_neg]

omit [Algebra ℚ R] in
private theorem signs (j : ℕ) : (-1 : R)^j * (-1 : R)^j = 1 := by
  rw [← mul_pow, neg_mul_neg, one_mul, one_pow]

private theorem square_up (j : ℕ) : rotate hi (rotate hi (U j)) = -U j := by
  rw [rotate_up, map_smul, rotate_down, smul_smul, pow_succ, mul_neg_one, neg_mul, signs, neg_smul, one_smul]

private theorem square_down (j : ℕ) : rotate hi (rotate hi (V j)) = -V j := by
  rw [rotate_down, map_smul, rotate_up, smul_smul, pow_succ, mul_neg_one, mul_neg, signs, neg_smul, one_smul]

private theorem square_weight (j : ℕ) : rotate hi (rotate hi (P j)) = P j := by
  rw [rotate_weight, map_smul, rotate_weight, smul_smul, signs, one_smul]

/-- Four turns give the identity on the entire shifted chart. -/
theorem four (x : B) : rotate hi (rotate hi (rotate hi (rotate hi x))) = x := by
  suffices ∀ y (hy : y ∈ B), rotate hi (rotate hi (rotate hi (rotate hi ⟨y, hy⟩))) = ⟨y, hy⟩ from
    this x x.property
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · change rotate hi (rotate hi (rotate hi (rotate hi (U j)))) = U j
      rw [square_up, map_neg, map_neg, square_up, neg_neg]
    · change rotate hi (rotate hi (rotate hi (rotate hi (V j)))) = V j
      rw [square_down, map_neg, map_neg, square_down, neg_neg]
    · change rotate hi (rotate hi (rotate hi (rotate hi (P j)))) = P j
      rw [square_weight, square_weight]
  | algebraMap r =>
    change rotate hi (rotate hi (rotate hi (rotate hi (algebraMap R (B) r)))) = algebraMap R (B) r
    simp
  | add y z hy hz a b =>
    change rotate hi (rotate hi (rotate hi (rotate hi (⟨y, hy⟩ + ⟨z, hz⟩)))) = (⟨y, hy⟩ + ⟨z, hz⟩ : B)
    simp only [map_add, a, b]
  | mul y z hy hz a b =>
    change rotate hi (rotate hi (rotate hi (rotate hi (⟨y, hy⟩ * ⟨z, hz⟩)))) = (⟨y, hy⟩ * ⟨z, hz⟩ : B)
    simp only [map_mul, a, b]

/-- The quarter turn is bijective. -/
theorem bijective : Function.Bijective (rotate hi) := by
  constructor
  · intro x y h
    rw [← four hi x, ← four hi y, h]
  · exact fun y => ⟨_, four hi y⟩

/-- The change of cut from the chart missing the first raising mode
to the chart missing the first lowering mode. -/
def equiv : (B) ≃ₐ[R] shiftedInf s p :=
  AlgEquiv.ofBijective
    (((flip s p).toAlgHom.comp ((B).val.comp (rotate hi))).codRestrict (shiftedInf s p)
      (fun x => flip_zero _ _ (rotate hi x).property)) (by
        constructor
        · intro x y h
          exact (bijective hi).1 (Subtype.ext ((flip s p).injective (congrArg Subtype.val h)))
        · intro y
          obtain ⟨x, hx⟩ := (bijective hi).2 ⟨_, flip_inf _ _ y.property⟩
          refine ⟨x, Subtype.ext ?_⟩
          change flip s p (rotate hi x) = (y : Y)
          rw [hx]
          exact AffineYangian.flip_flip _)

/-- The raising index decreases by one. -/
theorem equiv_up (j : ℕ) : (equiv hi (U j) : Y) = e s p j := by
  change flip s p (rotate hi (U j)) = _
  rw [rotate_up]
  change flip s p ((-1 : R)^(j+1) • f s p j) = _
  rw [map_smul, flip_f, smul_smul, signs, one_smul]

/-- The lowering index increases by one. -/
theorem equiv_down (j : ℕ) : (equiv hi (V j) : Y) = f s p (j+1) := by
  change flip s p (rotate hi (V j)) = _
  rw [rotate_down]
  change flip s p ((-1 : R)^j • e s p (j+1)) = _
  rw [map_smul, flip_e, smul_smul, pow_succ _ (j+1), pow_succ _ j, mul_neg_one, mul_neg_one,
    neg_neg, signs, one_smul]

/-- All Cartan modes, including the level, are unchanged. -/
theorem equiv_weight (j : ℕ) : (equiv hi (P j) : Y) = psi s p j := by
  change flip s p (rotate hi (P j)) = _
  rw [rotate_weight]
  change flip s p ((-1 : R)^(j+1) • psi s p j) = _
  rw [map_smul, flip_psi, smul_smul, signs, one_smul]

universe u

/-- Moving just the raising family, with the lowering family fixed, fails even
on a level-zero module. Preserving the mixed relation in degrees zero and
zero would force the next Cartan mode to vanish. -/
theorem obstruction {K : Type u} [Field K] [Algebra ℚ K] (a b : K) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module K M)
      (ρ : AffineYangian a b →ₐ[K] Module.End K M), ρ (psi a b 0) = 0 ∧
        ¬ ∃ τ : AffineYangian a b →ₐ[K] Module.End K M,
          τ (psi a b 0) = 0 ∧ τ (e a b 0) = ρ (e a b 1) ∧ τ (f a b 0) = ρ (f a b 0) := by
  obtain ⟨M, _, _, ρ, v, h, hv, -⟩ := exists_simpleHighest_all a b (fun i => (i : K))
  refine ⟨M, _, _, ρ, by simpa using h, ?_⟩
  rintro ⟨τ, hτ, he, hf⟩
  have hz : ρ (psi a b 1) = 0 := by
    change ρ (psi a b (1 + 0)) = _
    rw [← (relations a b).ef, Ring.lie_def, map_sub, map_mul, map_mul, ← he, ← hf, ← map_mul,
      ← map_mul, ← map_sub, ← Ring.lie_def, (relations a b).ef]
    exact hτ
  have e : ρ (psi a b 1) v = ((1 : ℕ) : K) • v := hv.weight 1
  rw [hz, LinearMap.zero_apply, Nat.cast_one, one_smul] at e
  exact hv.ne e.symm

end W1Infinity.Yangian.Shifted.ChangeCut
