module

public import W1Infinity.Yangian.ScalarExtension.LevelSpecialization
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Descending two highest descriptions of a single vector

The annihilator of the vector upstairs is a proper left ideal downstairs.
Both sets of relations survive in the simple quotient by a maximal left
ideal containing it. This avoids any assumption that restriction of
scalars preserves simplicity.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted

open VertexAlgebraTools

universe u

variable {K : Type u} {L V : Type*} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L]
  [AddCommGroup V] [Module L V] (g : K →+* L) {s p : K} {t q : L} (hs : g s = t) (hp : g p = q)
  (hi : Function.Bijective (centralEvaluation s p)) (hj : Function.Bijective (centralEvaluation t q))
  {π : M2 t q →ₐ[L] Module.End L V} {v : V}

local notation "A" => M2 s p
local notation "F" => M2.specialize g hs hp

include hs hp in
/-- A pair of highest weights over an extension which come from the base field occur on one vector downstairs. -/
theorem descend_weights (z c : K) (w b : ℕ → K)
    (h : M2Highest hj (g z) π (g ∘ w) v) (k : M2Highest hj (g c) π (g ∘ b) v) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module K M) (ρ : (A) →ₐ[K] Module.End K M) (x : M),
      M2Highest hi z ρ w x ∧ M2Highest hi c ρ b x := by
  let I : Ideal (A) := {
    carrier := {x | π (F x) v = 0}
    zero_mem' := by simp
    add_mem' := by
      intro x y hx hy
      change π (F (x+y)) v = 0
      rw [map_add, map_add, LinearMap.add_apply, show π (F x) v = 0 from hx, show π (F y) v = 0 from hy, add_zero]
    smul_mem' := by
      intro x y hy
      change π (F (x*y)) v = 0
      rw [map_mul, map_mul, mul_apply_eq_comp, show π (F y) v = 0 from hy, map_zero] }
  have hI : I ≠ ⊤ := by
    apply (Ideal.ne_top_iff_one I).mpr
    change π (F 1) v ≠ 0
    rw [map_one, map_one, one_apply_eq_self]
    exact (show SimpleHighest _ _ _ from h).ne
  obtain ⟨P, hP, hIP⟩ := Ideal.exists_le_maximal I hI
  let Q := (A) ⧸ P
  let ρ : (A) →ₐ[K] Module.End K Q := Algebra.lsmul K K Q
  let x : Q := P.mkQ 1
  have hx : x ≠ 0 := fun he => (Ideal.ne_top_iff_one P).mp hP.ne_top
    ((Submodule.Quotient.mk_eq_zero P).mp he)
  have h0 (a : A) (ha : π (F a) v = 0) : ρ a x = 0 := by
    change a • P.mkQ 1 = 0
    rw [← map_smul, smul_eq_mul, mul_one]
    exact (Submodule.Quotient.mk_eq_zero P).mpr (hIP ha)
  have lift (d : K) (u : ℕ → K) (hu : M2Highest hj (g d) π (g ∘ u) v) : M2Highest hi d ρ u x := by
    unfold M2Highest at hu
    refine ⟨hx, ?_, ?_, ?_⟩
    · intro j
      apply h0 (atLevel hi d (down s p j))
      rw [specialize_atLevel g hs hp hi hj, chartSpecialize_down]
      exact hu.kill j
    · intro j
      have he : g (levelSequence d u j) = levelSequence (g d) (g ∘ u) j := by cases j <;> rfl
      have ha : ρ (atLevel hi d (cartan s p j) - algebraMap K (A) (levelSequence d u j)) x = 0 := by
        apply h0
        rw [map_sub, specialize_atLevel g hs hp hi hj, chartSpecialize_cartan, M2.specialize_scalar, he,
          map_sub, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.sub_apply,
          LinearMap.smul_apply, one_apply_eq_self, sub_eq_zero]
        exact hu.weight j
      rwa [map_sub, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.sub_apply,
        LinearMap.smul_apply, one_apply_eq_self, sub_eq_zero] at ha
    · intro y hy
      have : IsSimpleModule (A) Q := isSimpleModule_iff_isCoatom.mpr hP.1
      have hm : x ∈ Submodule.span (A) {(ρ.comp (atLevel hi d)) y x} := by
        rw [IsSimpleModule.span_singleton_eq_top _ hy]
        exact Submodule.mem_top
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hm
      exact ⟨intoShifted s p a, by rw [AlgHom.comp_apply, atLevel_intoShifted]; exact ha⟩
  exact ⟨Q, _, _, ρ, x, lift z w h, lift c b k⟩

end W1Infinity.Yangian.Shifted
