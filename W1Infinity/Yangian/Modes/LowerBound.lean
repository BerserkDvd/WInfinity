module

public import W1Infinity.Yangian.Modes.LowerTopology
public import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Representations bounded in the lowering direction

A vector is killed by all sufficiently long lowering words if and only if
it is killed by all sufficiently negative homogeneous elements. The
quotients by the lowering ideals supply test modules for this condition.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.AffineYangian

open VertexAlgebraTools

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {s p : R}

local notation "Y" => AffineYangian s p

variable (ρ : AffineYangian s p →ₐ[R] Module.End R M)

/-- The bound is per vector and uniform over the indices in the word. -/
def LowerBounded : Prop :=
  ∀ x, ∃ d : ℕ, ∀ l : List ℕ, d ≤ l.length → ρ (l.map (f s p)).prod x = 0

/-- The left annihilator of one vector. -/
def vectorIdeal (x : M) : Ideal (Y) where
  carrier := {y | ρ y x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change ρ (a+b) x = 0
    rw [map_add, LinearMap.add_apply, show ρ a x = 0 from ha, show ρ b x = 0 from hb, add_zero]
  smul_mem' := by
    intro a b hb
    change ρ (a*b) x = 0
    rw [map_mul, mul_apply_eq_comp, show ρ b x = 0 from hb, map_zero]

/-- A vector satisfies the word bound precisely when a lowering ideal annihilates it. -/
theorem lowerBounded_iff_ideal : LowerBounded ρ ↔ ∀ x, ∃ d : ℕ, lowerIdeal s p d ≤ vectorIdeal ρ x := by
  constructor
  · intro h x
    obtain ⟨d, hd⟩ := h x
    refine ⟨d, Ideal.span_le.mpr ?_⟩
    rintro _ ⟨l, hl, rfl⟩
    exact hd l hl
  · intro h x
    obtain ⟨d, hd⟩ := h x
    exact ⟨d, fun l hl => hd (lowering_mem l hl)⟩

/-- Under this bound every lowering generator `f_j` is locally nilpotent. -/
theorem LowerBounded.nilpotent (h : LowerBounded ρ) (x : M) (j : ℕ) : ∃ d : ℕ, ρ (f s p j ^ d) x = 0 := by
  obtain ⟨d, hd⟩ := h x
  exact ⟨d, by simpa using hd (List.replicate d j) (by simp)⟩

variable [Algebra ℚ R]

/-- The equivalent energy bound on operators. -/
theorem lowerBounded_iff_charge : LowerBounded ρ ↔
    ∀ x, ∃ d : ℕ, ∀ n : ℤ, n ≤ -(d : ℤ) → ∀ y : Y, HasCharge n y → ρ y x = 0 := by
  rw [lowerBounded_iff_ideal]
  constructor
  · intro h x
    obtain ⟨d, hd⟩ := h x
    exact ⟨d, fun _ hn _ hy => hd (hy.mem_lowerIdeal hn)⟩
  · intro h x
    obtain ⟨d, hd⟩ := h x
    refine ⟨d, ?_⟩
    rw [lowerIdeal_eq]
    apply Ideal.span_le.mpr
    rintro y ⟨n, hn, hy⟩
    exact hd n hn y hy

omit [Algebra ℚ R] in
/-- The left regular representation on the quotient by a lowering ideal. -/
def stageAction (s p : R) (d : ℕ) :
    AffineYangian s p →ₐ[R] Module.End R (AffineYangian s p ⧸ lowerIdeal s p d) :=
  Algebra.lsmul R R _

omit [Algebra ℚ R] in
/-- The action on a representative is left multiplication. -/
theorem stageAction_mk (s p : R) (d : ℕ) (x y : AffineYangian s p) :
    stageAction s p d x ((lowerIdeal s p d).mkQ y) = (lowerIdeal s p d).mkQ (x*y) := by
  change x • (lowerIdeal s p d).mkQ y = _
  rw [← map_smul, smul_eq_mul]

/-- Every regular quotient satisfies the required bound on every vector. -/
theorem stageAction_lowerBounded (s p : R) (d : ℕ) : LowerBounded (stageAction s p d) := by
  rw [lowerBounded_iff_ideal]
  intro v
  obtain ⟨y, rfl⟩ := (lowerIdeal s p d).mkQ_surjective v
  obtain ⟨k, hk⟩ := right_mul_continuous y d
  refine ⟨k, fun x hx => ?_⟩
  change stageAction s p d x ((lowerIdeal s p d).mkQ y) = 0
  rw [stageAction_mk]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (hk _ hx)

omit [Algebra ℚ R] in
/-- Evaluation at the class of one detects the filtration level. -/
theorem stageAction_one_iff (s p : R) (d : ℕ) (x : AffineYangian s p) :
    stageAction s p d x ((lowerIdeal s p d).mkQ 1) = 0 ↔ x ∈ lowerIdeal s p d := by
  rw [stageAction_mk, mul_one]
  exact Submodule.Quotient.mk_eq_zero _

end W1Infinity.Yangian.AffineYangian
