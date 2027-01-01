module

public import W1Infinity.Yangian.Cuts.TriangularLetters
public import W1Infinity.Yangian.Cuts.CentralPolynomial
import W1Infinity.Yangian.Shifted.SphereGluing

/-!
# The triangular letters of the origin chart

With nonnegative second index, the raising seeds never use the missing
generator. For the mixed alphabet keep the old modes outside the chart.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted.PBW

open VertexAlgebraTools AffineYangian SphereGluing

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (s p : R)

local notation "Y" => AffineYangian s p
local notation "A" => shifted s p

private theorem step_mem (u : Bool) (l : ℕ) {x y : Y} (hx : x ∈ A) (hy : y ∈ A) :
    step s p u l x y ∈ A :=
  (A).smul_mem (sub_mem (mul_mem hx hy) (mul_mem hy hx)) _

private theorem advance_mem : advance s p ∈ A :=
  (A).smul_mem ((A).smul_mem (sub_mem (p_mem₀ s p 3)
    ((A).smul_mem (mul_mem (p_mem₀ s p 0) (p_mem₀ s p 2)) p)) _) _

omit [Algebra ℚ R] in
private theorem current_mem (u : Bool) (k : ℕ) (h : u = true ∨ 0 < k) : current s p u k ∈ A := by
  cases u
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simp at h; omega : k ≠ 0)
    exact (A).smul_mem (e_mem₀ s p j) _
  · exact (A).smul_mem (f_mem₀ s p k) _

private theorem shiftedSeed_mem (u : Bool) (d n j : ℕ) (h : u = true ∨ 0 < d) :
    shiftedSeed s p u d n j ∈ A := by
  induction j with
  | zero =>
    rw [shiftedSeed]
    induction n with
    | zero => exact current_mem s p u d h
    | succ n ih => exact step_mem s p u _ (current_mem s p u (d+1) (.inr (by omega))) ih
  | succ j ih => exact step_mem s p u _ (advance_mem s p) ih

/-- The nonnegative letters belong to the shifted algebra. -/
theorem letter_mem (i : ℕ × ℕ) : letter s p (above i) ∈ A := by
  change letter s p (i.1, (i.2:ℤ)) ∈ A
  unfold letter
  split
  · exact (A).smul_mem (p_mem₀ s p _) _
  · rename_i n hn
    change (i.1:ℤ) - i.2 = ↑(n+1:ℕ) at hn
    rw [halfLetter, ite_eq_right (by dsimp; omega)]
    exact shiftedSeed_mem s p _ _ _ _ (.inr (by decide))
  · unfold halfLetter
    split <;> exact shiftedSeed_mem s p _ _ _ _ (.inl rfl)

/-- A single triangular letter of the chart. -/
def chartLetter (i : ℕ × ℕ) : A := ⟨_, letter_mem s p i⟩

/-- At flag true, retain the original negative modes. -/
def family (mix : Bool) (i : ℕ × ℤ) : Y :=
  if mix = true ∧ i.2 < 0 then loopMode s p i else letter s p i

/-- Ordered words for the full or the mixed basis. -/
def familyWord (mix : Bool) {r : ℕ × ℤ → ℕ × ℤ → Prop} (i : ℕ × OrderedWord r) : Y :=
  (-psi s p 0)^i.1 * (i.2.val.map (family s p mix)).prod

/-- The unmodified family gives the triangular words. -/
theorem family_false {r : ℕ × ℤ → ℕ × ℤ → Prop} (i : ℕ × OrderedWord r) :
    familyWord s p false i = word s p i := by
  have h : family s p false = letter s p := by funext j; simp [family]
  rw [familyWord, h, word]

variable {s p} (g : R →+* S) {t q : S} (hs : g s = t) (hp : g p = q)

/-- Each choice of letters commutes with specialization. -/
theorem specialize_family (mix : Bool) (i : ℕ × ℤ) :
    specialize g hs hp (family s p mix i) = family t q mix i := by
  unfold family
  split
  · exact specialize_loopMode g hs hp i
  · exact specialize_letter g hs hp i

/-- Each family of words commutes with specialization. -/
theorem specialize_familyWord (mix : Bool) {r : ℕ × ℤ → ℕ × ℤ → Prop} (i : ℕ × OrderedWord r) :
    specialize g hs hp (familyWord s p mix i) = familyWord t q mix i := by
  simp only [familyWord, map_pow, map_mul, map_neg, specialize_psi, map_list_prod, List.map_map,
    Function.comp_def, specialize_family]

end W1Infinity.Yangian.Shifted.PBW
