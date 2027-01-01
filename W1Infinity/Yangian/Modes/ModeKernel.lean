module

public import W1Infinity.Yangian.Gluing.Depth
public import W1Infinity.Yangian.Modes.Modes
public import W1Infinity.Yangian.Coproduct.Coproduct
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Faithfulness at any fixed level

The central quotient of the affine Yangian embeds densely in
the completed mode algebra. For faithfulness, test on the cyclic
quotients by lowering words and the given central relation. The
ordered basis shows that their kernels on the cyclic vectors
intersect in the central ideal alone.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.YangianCharts

open VertexAlgebraTools GeneratingFunctions W1Infinity.Yangian W1Infinity.Yangian.AffineYangian
  W1Infinity.Yangian.Shifted
open W1Infinity.Yangian.Shifted.PBW W1Infinity.Yangian.Coproduct

universe u

variable {R : Type u} [CommRing R] [Algebra ℚ R] (a b z : R)

local notation "s" => sigma₂ a b
local notation "p" => sigma₃ a b
local notation "Y" => AffineYangian (s) (p)
local notation "W" => ℕ × OrderedWord normalOrder
local notation "Z" => psi (s) (p) 0

/-- Impose the scalar value of the central generator. -/
def levelIdeal : Ideal (Y) := Ideal.span {(Z) - algebraMap R (Y) z}

private theorem finite_projection (x : Y) :
    ∃ (d : ℕ) (F : (Y) →ₗ[R] (Y)), F x = x ∧
      (∀ y ∈ lowerIdeal (s) (p) d, F y = 0) ∧ (∀ y ∈ levelIdeal a b z, F y ∈ levelIdeal a b z) := by
  obtain ⟨v, hv⟩ := triangular_basis (s) (p) normalOrder
  let F (d : ℕ) := v.constr R fun i => if d ≤ (i.2.val.map depth).sum then 0 else v i
  have hf (d : ℕ) (i : W) :
      F d (v i) = if d ≤ (i.2.val.map depth).sum then 0 else v i :=
    Module.Basis.constr_basis _ _ _ _
  have span (y : Y) : y ∈ Submodule.span R (Set.range v) := by rw [v.span_eq]; exact Submodule.mem_top
  have fix (y : Y) : ∃ m, ∀ d ≥ m, F d y = y := by
    induction span y using Submodule.span_induction with
    | zero => exact ⟨0, fun d _ => map_zero _⟩
    | add x y _ _ ih jh =>
      obtain ⟨m, hm⟩ := ih
      obtain ⟨n, hn⟩ := jh
      exact ⟨max m n, fun d hd => by rw [map_add, hm d (by omega), hn d (by omega)]⟩
    | smul r x _ ih =>
      obtain ⟨m, hm⟩ := ih
      exact ⟨m, fun d hd => by rw [map_smul, hm d hd]⟩
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact ⟨(i.2.val.map depth).sum+1, fun d hd => by rw [hf, ite_eq_right (by omega)]⟩
  obtain ⟨d, hd⟩ := fix x
  refine ⟨d, F d, hd d le_rfl, ?_, ?_⟩
  · intro y hy
    have h : y ∈ deepWords (s) (p) d := (lowerIdeal_eq_deepWords a b d).le hy
    clear hy
    induction h using Submodule.span_induction with
    | zero => exact map_zero _
    | add _ _ _ _ ih jh => rw [map_add, ih, jh, zero_add]
    | smul r _ _ ih => rw [map_smul, ih, smul_zero]
    | mem y hy =>
      obtain ⟨i, hi, rfl⟩ := hy
      rw [← hv, hf, ite_eq_left hi]
  · have central (y : Y) : F d (-(Z) * y) = -(Z) * F d y := by
      induction span y using Submodule.span_induction with
      | zero => rw [mul_zero, map_zero, mul_zero]
      | add _ _ _ _ ih jh => rw [mul_add, map_add, ih, jh, map_add, mul_add]
      | smul r _ _ ih => rw [mul_smul_comm, map_smul, ih, map_smul, mul_smul_comm]
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        have hi : -(Z) * v i = v (i.1+1, i.2) := by
          rw [hv, hv, word, word]
          dsimp only
          rw [pow_succ', mul_assoc]
        rw [hi, hf, hf]
        by_cases h : d ≤ (i.2.val.map depth).sum <;> simp only [h, ↓reduceIte, mul_zero, hi]
    intro y hy
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    refine Ideal.mem_span_singleton'.mpr ⟨F d t, ?_⟩
    have he := central t
    rw [neg_mul, map_neg, neg_mul, neg_inj] at he
    rw [mul_sub, mul_sub, psi_zero_comm, psi_zero_comm t, ← Algebra.commutes z (F d t),
      ← Algebra.commutes z t, ← Algebra.smul_def, ← Algebra.smul_def, map_sub, map_smul, he]

/-- The lowering topology on the central quotient is separated. -/
theorem separated_at_level (x : Y)
    (h : ∀ d, x ∈ lowerIdeal (s) (p) d ⊔ levelIdeal a b z) : x ∈ levelIdeal a b z := by
  obtain ⟨d, F, fix, kill, keep⟩ := finite_projection a b z x
  obtain ⟨y, hy, t, ht, e⟩ := Submodule.mem_sup.mp (h d)
  rw [← fix, ← e, map_add, kill y hy, zero_add]
  exact keep t ht

private theorem vanishes_on_quotient (d : ℕ) (x : Y) (hx : toModes.{u} a b z x = 0) :
    x ∈ lowerIdeal (s) (p) d ⊔ levelIdeal a b z := by
  let I := lowerIdeal (s) (p) d ⊔ levelIdeal a b z
  let ρ : (Y) →ₐ[R] Module.End R ((Y) ⧸ I) := Algebra.lsmul R R _
  have mul (v y : Y) : ρ v (I.mkQ y) = I.mkQ (v*y) := by
    change v • I.mkQ y = _
    rw [← map_smul, smul_eq_mul]
  have hc : ρ (Z) = algebraMap R _ z := by
    apply LinearMap.ext
    intro u
    obtain ⟨y, rfl⟩ := I.mkQ_surjective u
    rw [mul, ← AlgHom.commutes ρ, mul, ← sub_eq_zero, ← map_sub]
    apply (Submodule.Quotient.mk_eq_zero I).mpr
    apply (le_sup_right : levelIdeal a b z ≤ I)
    rw [← psi_zero_comm, Algebra.commutes, ← mul_sub]
    exact Ideal.mem_span_singleton'.mpr ⟨y, rfl⟩
  have hb : LowerBounded ρ := by
    rw [lowerBounded_iff_ideal]
    intro u
    obtain ⟨y, rfl⟩ := I.mkQ_surjective u
    obtain ⟨k, hk⟩ := right_mul_continuous y d
    refine ⟨k, fun t ht => ?_⟩
    change ρ t (I.mkQ y) = 0
    rw [mul]
    exact (Submodule.Quotient.mk_eq_zero I).mpr ((le_sup_left : lowerIdeal (s) (p) d ≤ I) (hk t ht))
  obtain ⟨D, hD⟩ := all_modes a b z _ ρ hc hb
  let M : Weak.{u} a b z := { space := (Y) ⧸ I, act := D }
  have he : W1Inf.yangianAction a b z ((Y) ⧸ I) x = 0 := congrFun (congrArg Subtype.val hx) M
  rw [hD] at he
  apply (Submodule.Quotient.mk_eq_zero I).mp
  change I.mkQ x = 0
  simpa only [mul, mul_one, LinearMap.zero_apply] using LinearMap.congr_fun he (I.mkQ 1)

/-- The only kernel of the action on all weak modules of this level comes from fixing ψ₀. -/
theorem ker_toModes : RingHom.ker (toModes.{u} a b z) = levelIdeal a b z := by
  apply le_antisymm
  · intro x hx
    exact separated_at_level a b z x (fun d => vanishes_on_quotient a b z d x hx)
  · apply Ideal.span_le.mpr
    rintro _ (rfl : _ = _)
    change toModes.{u} a b z ((Z) - algebraMap R (Y) z) = 0
    rw [map_sub, sub_eq_zero, AlgHom.commutes]
    apply Subtype.ext
    funext M
    change W1Inf.yangianAction a b z M.space (Z) = algebraMap R _ z
    rw [W1Inf.yangianAction_psi, W1Inf.yangianPsi_zero, Algebra.algebraMap_eq_smul_one]

instance levelIdeal_twoSided : (levelIdeal a b z).IsTwoSided := by
  rw [← ker_toModes]
  infer_instance

/-- The map on the central quotient. -/
def levelMap : ((Y) ⧸ levelIdeal a b z) →ₐ[R] completed.{u} a b z :=
  Ideal.Quotient.liftₐ _ (toModes a b z) fun _ hx => (ker_toModes a b z).ge hx

/-- The algebraic central quotient embeds in the completed modes. -/
theorem levelMap_injective : Function.Injective (levelMap a b z) :=
  RingHom.lift_injective_of_ker_le_ideal _ (f := (toModes.{u} a b z).toRingHom)
    (fun _ hx => (ker_toModes a b z).ge hx) (ker_toModes a b z).le

/-- This embedding has dense image on simultaneous finite lists. -/
theorem levelMap_dense (T : completed.{u} a b z) (l : List (Σ M : Weak.{u} a b z, M.space)) :
    ∃ y, ∀ x ∈ l, (levelMap a b z y).val x.1 x.2 = T.val x.1 x.2 := by
  obtain ⟨y, hy⟩ := approximate a b z T l
  exact ⟨Ideal.Quotient.mk _ y, hy⟩

/-- At a pair of prescribed levels the coproduct factors through the central quotient at their sum. -/
def levelDelta (w : R) : ((Y) ⧸ levelIdeal a b (z+w)) →ₐ[R] tensorTarget.{u} a b z w :=
  (modeDelta a b z w).comp (levelMap a b (z+w))

/-- Lifting back to the Yangian recovers its ordered coproduct. -/
theorem levelDelta_comp (w : R) :
    (levelDelta a b z w).comp (Ideal.Quotient.mkₐ R _) = delta a b z w :=
  compatibility a b z w

end W1Infinity.YangianCharts
