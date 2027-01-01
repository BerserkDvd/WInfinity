module

public import W1Infinity.Yangian.Cuts.LoopWords
import Mathlib.Tactic.Module

/-!
# Triangular PBW letters for the two halves and the Cartan

Use the signed alphabet (order k, index m). The charge is k-m. In
positive charge n use the raising generators of orders 0 and 1 below
the cut k = n, and those of orders 1 and 2 above it. Advance by
commutation with the shift. The other half uses the lowering currents.
The diagonal letters are normalized Cartan generators.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted.PBW

open VertexAlgebraTools AffineYangian

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (s p : R)

local notation "Y" => AffineYangian s p

/-- False denotes the raising side, true the lowering side. -/
def direction (b : Bool) : ℤ := if b then -1 else 1

/-- The normalized currents of absolute charge one. -/
def current (b : Bool) (k : ℕ) : Y :=
  if b then (-1 : R)^(k+1) • f s p k else (-1 : R)^k • e s p k

/-- Twice the element advancing the current index. -/
def advance : Y := (2 : R) • shiftElt s p

/-- The commutator with leading coefficient minus direction times l, normalized to one. -/
def step (b : Bool) (l : ℕ) (x y : Y) : Y :=
  (-(direction b : R) * ratInv R l) • ⁅x, y⁆

/-- A seed of absolute charge n+1. The two cuts use d = 0 and d = 1. -/
def seed (b : Bool) (d : ℕ) : ℕ → Y
  | 0 => current s p b d
  | n+1 => step s p b (n+1) (current s p b (d+1)) (seed b d n)

/-- Apply the shift j times to the seed of absolute charge n+1. -/
def shiftedSeed (b : Bool) (d n : ℕ) : ℕ → Y
  | 0 => seed s p b d n
  | j+1 => step s p b (2*(n+1)) (advance s p) (shiftedSeed b d n j)

/-- One letter of each order k and each nonzero charge of absolute value n+1. -/
def halfLetter (b : Bool) (n k : ℕ) : Y :=
  if k < n+1 then shiftedSeed s p b 0 n k else shiftedSeed s p b 1 n (k-(n+1))

/-- The Cartan letter of order k, apart from the separate central generator. -/
def diagonal (k : ℕ) : Y := ((-1 : R)^k * ratInv R (k+1)) • psi s p (k+1)

/-- The triangular letter at an arbitrary signed index. -/
def letter (i : ℕ × ℤ) : Y :=
  match (i.1 : ℤ) - i.2 with
  | .ofNat 0 => diagonal s p i.1
  | .ofNat (n+1) => halfLetter s p false n i.1
  | .negSucc n => halfLetter s p true n i.1

/-- A power of the central letter followed by a word in the triangular letters. -/
def word {r : ℕ × ℤ → ℕ × ℤ → Prop} (i : ℕ × OrderedWord r) : Y :=
  (-psi s p 0)^i.1 * (i.2.val.map (letter s p)).prod

/-- The current recursion advances one index. -/
theorem current_succ (b : Bool) (k : ℕ) :
    current s p b (k+1) = step s p b 2 (advance s p) (current s p b k) := by
  have he : ratInv R 2 * 2 = 1 := by rw [← ratHalf_eq_ratInv, ratHalf_mul_two]
  cases b <;> simp only [current, step, advance, direction, Bool.false_eq_true, ↓reduceIte,
    Int.cast_neg, Int.cast_one, smul_lie, lie_smul, shiftElt_lie_e, shiftElt_lie_f, smul_neg,
    smul_smul, ← mul_assoc, neg_neg, neg_mul, one_mul] <;>
    rw [mul_right_comm (ratInv R 2), he, one_mul]
  · rw [pow_succ, mul_neg_one, neg_smul]
  · rw [pow_succ _ (k+1), mul_neg_one, neg_smul]

/-- The diagonal letter is a normalized commutator of opposite currents. -/
theorem diagonal_eq (k : ℕ) :
    diagonal s p k = step s p true (k+1) (current s p false (k+1)) (current s p true 0) := by
  simp only [diagonal, step, current, direction, Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_one,
    neg_neg, one_mul, zero_add, pow_zero, smul_lie, lie_smul, (relations s p).ef, add_zero, smul_smul,
    mul_neg_one, pow_succ, neg_neg]
  rw [mul_comm (ratInv R _), neg_mul_neg, one_mul]

variable {s p} (g : R →+* S) {t q : S} (hs : g s = t) (hp : g p = q)

local notation "F" => specialize g hs hp

/-- A recursion step commutes with specialization. -/
theorem specialize_step (b : Bool) (l : ℕ) (x y : Y) :
    F (step s p b l x y) = step t q b l (F x) (F y) := by
  simp only [step, Ring.lie_def, specialize_smul, map_mul, map_neg, map_intCast, map_ratInv, map_sub]

omit [Algebra ℚ R] [Algebra ℚ S] in
/-- Current elements commute with specialization. -/
theorem specialize_current (b : Bool) (k : ℕ) : F (current s p b k) = current t q b k := by
  cases b <;> simp [current, specialize_smul]

/-- The initial element commutes with specialization. -/
theorem specialize_seed (b : Bool) (d n : ℕ) : F (seed s p b d n) = seed t q b d n := by
  induction n with
  | zero => exact specialize_current g hs hp b d
  | succ n ih => rw [seed, seed, specialize_step, specialize_current, ih]

/-- The shifted initial element commutes with specialization. -/
theorem specialize_shiftedSeed (b : Bool) (d n j : ℕ) :
    F (shiftedSeed s p b d n j) = shiftedSeed t q b d n j := by
  have ha : F (advance s p) = advance t q := by
    simp only [advance, shiftElt, specialize_smul, map_ratInv, map_sub, map_mul, specialize_psi,
      map_ofNat, hp]
  induction j with
  | zero => exact specialize_seed g hs hp b d n
  | succ j ih => rw [shiftedSeed, shiftedSeed, specialize_step, ha, ih]

/-- The letters in either half commute with specialization. -/
theorem specialize_halfLetter (b : Bool) (n k : ℕ) : F (halfLetter s p b n k) = halfLetter t q b n k := by
  unfold halfLetter
  split <;> rw [specialize_shiftedSeed]

/-- Specializing a triangular letter preserves its indices. -/
theorem specialize_letter (i : ℕ × ℤ) : F (letter s p i) = letter t q i := by
  unfold letter
  split
  · simp only [diagonal, specialize_smul, map_mul, map_ratInv, map_pow, map_neg, map_one, specialize_psi]
  · rw [specialize_halfLetter]
  · rw [specialize_halfLetter]

/-- Specialization preserves every ordered word with its central exponent. -/
theorem specialize_word {r : ℕ × ℤ → ℕ × ℤ → Prop} (i : ℕ × OrderedWord r) :
    F (word s p i) = word t q i := by
  simp only [word, map_pow, map_mul, map_neg, specialize_psi, map_list_prod, List.map_map,
    Function.comp_def, specialize_letter]

end W1Infinity.Yangian.Shifted.PBW
