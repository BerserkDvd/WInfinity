module

public import W1Infinity.Yangian.InducedModules.InducedVacuum
public import W1Infinity.Yangian.InducedModules.RightBasis

/-!
# Spanning the vacuum induced from the origin

Modulo the left ideal of the inducing relations the shifted algebra sends the
inducing vector to its scalar multiples. Thus the right basis spans the
quotient over the coefficient ring.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted

open VertexAlgebraTools GeneratingFunctions AffineYangian

variable {R : Type*} [CommRing R] [Algebra ℚ R] (s p z : R)

local notation "Y" => AffineYangian s p
local notation "B" => shifted s p
local notation "V" => vacuumRelations s p z
local notation "u" => m2ToYangian s p
local notation "C" => algebraMap R (Y)

/-- The submodule of inducing relations is a left ideal. -/
theorem mul_vacuumRelations (x : Y) {y : Y} (hy : y ∈ V) : x * y ∈ V := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, b, hb, rfl⟩ := hy
    exact Submodule.subset_span ⟨x*a, b, hb, mul_assoc x a b⟩
  | zero => rw [mul_zero]; exact zero_mem _
  | add _ _ _ _ h k => rw [mul_add]; exact add_mem h k
  | smul r _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h

private theorem generator_mem {x : Y} (hx : x ∈ vacuumGenerators s p z) : x ∈ V :=
  Submodule.subset_span ⟨1, x, hx, one_mul _⟩

/-- The scalar plus the left ideal is a subalgebra. -/
def scalarOnVacuum : Subalgebra R (Y) where
  carrier := {x | ∃ c : R, x - C c ∈ V}
  mul_mem' := by
    rintro x y ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c*d, ?_⟩
    have h := add_mem (mul_vacuumRelations s p z x hd) (mul_vacuumRelations s p z (C d) hc)
    rw [mul_sub, mul_sub, Algebra.commutes d x, ← map_mul] at h
    rw [mul_comm d c] at h
    simpa only [sub_add_sub_cancel] using h
  one_mem' := ⟨1, by rw [map_one, sub_self]; exact zero_mem _⟩
  add_mem' := by
    rintro x y ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c+d, by rw [map_add, add_sub_add_comm]; exact add_mem hc hd⟩
  zero_mem' := ⟨0, by rw [map_zero, sub_self]; exact zero_mem _⟩
  algebraMap_mem' c := ⟨c, by rw [sub_self]; exact zero_mem _⟩

/-- Every shifted element has a scalar value on the inducing line. -/
theorem shifted_scalar (x : B) : ∃ c : R, (x : Y) - C c ∈ V := by
  have hg {y : Y} (hy : y ∈ vacuumGenerators s p z) : y ∈ scalarOnVacuum s p z :=
    ⟨0, by rw [map_zero, sub_zero]; exact generator_mem s p z hy⟩
  have ha : (u).range ≤ scalarOnVacuum s p z := by
    rw [range_le_iff]
    constructor
    · intro m
      have h := hg (y := u (M2.t s p 0 m)) (.inr ⟨m, rfl⟩)
      rw [m2ToYangian_t] at h
      exact h
    · have h := hg (y := u (M2.t s p 2 0)) (.inl (.inr rfl))
      rwa [m2ToYangian_t, m2Mode_two_zero] at h
  exact shifted_le_of_range_le ha ⟨z, generator_mem s p z (.inl (.inl rfl))⟩ x.property

/-- The negative words acting on the inducing vector. -/
def vacuumWord (m : (ℕ × ℕ) →₀ ℕ) : InducedVacuum s p z := (V).mkQ (lowerWord s p m)

/-- Spanning requires only the right basis and the inducing relations. -/
theorem vacuumWord_span (w : Module.Basis ((ℕ × ℕ) →₀ ℕ) (B).op (Y))
    (hw : ∀ m, w m = lowerWord s p m) :
    Submodule.span R (Set.range (vacuumWord s p z)) = ⊤ := by
  let N := Submodule.span R (Set.range (vacuumWord s p z))
  apply top_unique
  intro y _
  obtain ⟨x, rfl⟩ := (V).mkQ_surjective y
  rw [← w.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  apply Submodule.sum_mem
  intro i _
  let a := (B).linearEquivOp.symm (w.repr x i)
  obtain ⟨c, hc⟩ := shifted_scalar s p z a
  have h : (V).mkQ (w i * (a : Y)) = c • vacuumWord s p z i := by
    rw [vacuumWord, ← hw, ← map_smul]
    rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    have he := mul_vacuumRelations s p z (w i) hc
    rw [mul_sub, ← Algebra.commutes c (w i), ← Algebra.smul_def] at he
    exact he
  change (V).mkQ (w i * (a : Y)) ∈ N
  rw [h]
  exact N.smul_mem c (Submodule.subset_span ⟨i, rfl⟩)

end W1Infinity.Yangian.Shifted
