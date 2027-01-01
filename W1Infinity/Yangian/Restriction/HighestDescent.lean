module

public import W1Infinity.Yangian.Shifted.Existence
public import W1Infinity.ParameterRoots
import W1Infinity.Yangian.Level.Specialization
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Highest weight existence without a choice of roots

A highest vector over a splitting field witnesses that the defining left ideal
over the original field is proper. Enlarge it to a maximal left ideal downstairs.
The quotient has the prescribed highest vector and is simple over the given field.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted

open VertexAlgebraTools AffineYangian

universe u

variable {K : Type u} [Field K] [Algebra ℚ K] (s p : K) (w : ℕ → K)

local notation "Y" => AffineYangian s p

omit [Algebra ℚ K] in
/-- A field extension in the same universe splitting the parameter cubic. -/
theorem field_roots :
    ∃ (L : Type u) (_ : Field L) (g : K →+* L) (a b : L),
      g s = sigma₂ a b ∧ g p = sigma₃ a b := by
  obtain ⟨T, _, _, _, _, a, b, ha, hb⟩ := exists_free_parameter_roots s p
  obtain ⟨P, hP⟩ := Ideal.exists_maximal T
  let := Ideal.Quotient.field P
  let q := Ideal.Quotient.mk P
  refine ⟨T ⧸ P, _, q.comp (algebraMap K T), q a, q b, ?_, ?_⟩
  · rw [RingHom.comp_apply, ha]; simp [sigma₂, eps₃]
  · rw [RingHom.comp_apply, hb]; simp [sigma₃, eps₃]

private theorem proper_highest :
    ∃ I : Ideal (Y), I ≠ ⊤ ∧ (∀ j, f s p j ∈ I) ∧
      ∀ j, psi s p j - algebraMap K (Y) (w j) ∈ I := by
  obtain ⟨L, _, g, a, b, h₂, h₃⟩ := field_roots s p
  let : Algebra ℚ L := (g.comp (algebraMap ℚ K)).toAlgebra
  obtain ⟨V, _, _, ρ, v, _, h, _⟩ := exists_simpleHighest a b (fun i => g (w i))
  let F := specialize g h₂ h₃
  let I : Ideal (Y) := {
    carrier := {x | ρ (F x) v = 0}
    zero_mem' := by simp
    add_mem' := by
      intro x y hx hy
      change ρ (F (x+y)) v = 0
      rw [map_add, map_add, LinearMap.add_apply, show ρ (F x) v = 0 from hx, show ρ (F y) v = 0 from hy, add_zero]
    smul_mem' := by
      intro x y hy
      change ρ (F (x*y)) v = 0
      rw [map_mul, map_mul, mul_apply_eq_comp, show ρ (F y) v = 0 from hy, map_zero] }
  refine ⟨I, (Ideal.ne_top_iff_one I).mpr ?_, fun j => ?_, fun j => ?_⟩
  · change ρ (F 1) v ≠ 0
    rw [map_one, map_one, one_apply_eq_self]
    exact h.ne
  · change ρ (specialize g h₂ h₃ (f s p j)) v = 0
    rw [specialize_f]
    exact h.kill j
  · change ρ (specialize g h₂ h₃ (psi s p j - algebraMap K (Y) (w j))) v = 0
    rw [map_sub, specialize_psi, specialize_scalar, map_sub, LinearMap.sub_apply, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self, sub_eq_zero]
    exact h.weight j

/-- Existence for arbitrary Cartan sequences and arbitrary parameters in a field of characteristic zero. -/
theorem exists_simpleHighest_all :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module K V)
      (ρ : (Y) →ₐ[K] Module.End K V) (v : V),
      ρ (psi s p 0) = algebraMap K (Module.End K V) (w 0) ∧
      SimpleHighest (ρ.comp (shifted s p).val) w v ∧
      ∀ x : V, x ≠ 0 → ∃ a, ρ (m2ToYangian s p a) x = v := by
  obtain ⟨I, hi, hf, hp⟩ := proper_highest s p w
  obtain ⟨P, hP, hIP⟩ := Ideal.exists_le_maximal I hi
  let Q := (Y) ⧸ P
  let ρ : (Y) →ₐ[K] Module.End K Q := Algebra.lsmul K K Q
  let v : Q := P.mkQ 1
  have hv : v ≠ 0 := fun hz => (Ideal.ne_top_iff_one P).mp hP.ne_top
    ((Submodule.Quotient.mk_eq_zero P).mp hz)
  have he (x : Y) : ρ x v = P.mkQ x := by
    change x • P.mkQ 1 = _
    rw [← map_smul, smul_eq_mul, mul_one]
  have hf' (j : ℕ) : ρ (f s p j) v = 0 := by
    rw [he]
    exact (Submodule.Quotient.mk_eq_zero P).mpr (hIP (hf j))
  have hp' (j : ℕ) : ρ (psi s p j) v = w j • v := by
    have h : ρ (psi s p j - algebraMap K (Y) (w j)) v = 0 := by
      rw [he]
      exact (Submodule.Quotient.mk_eq_zero P).mpr (hIP (hp j))
    rwa [map_sub, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.sub_apply,
      LinearMap.smul_apply, one_apply_eq_self, sub_eq_zero] at h
  have hz : ρ (psi s p 0) = algebraMap K (Module.End K Q) (w 0) := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := P.mkQ_surjective x
    rw [← he, ← mul_apply_eq_comp, ← map_mul, ← psi_zero_comm, map_mul, mul_apply_eq_comp, hp',
      map_smul, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self]
  have simple : ∀ S : Submodule K Q, S ≠ ⊥ → (∀ y, ∀ x ∈ S, ρ y x ∈ S) → S = ⊤ := by
    have : IsSimpleModule (Y) Q := isSimpleModule_iff_isCoatom.mpr hP.1
    intro S hS stable
    obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
    apply top_unique
    intro y _
    have hy : y ∈ Submodule.span (Y) {x} := by
      rw [IsSimpleModule.span_singleton_eq_top _ hne]
      exact Submodule.mem_top
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact stable a x hx
  have ret := m2_returns ρ hz simple hv hf' hp'
  refine ⟨Q, _, _, ρ, v, hz, ⟨hv, hf', hp', ?_⟩, ret⟩
  intro x hx
  obtain ⟨a, ha⟩ := ret _ hx
  exact ⟨⟨m2ToYangian s p a, range_le_shifted s p ⟨a, rfl⟩⟩, ha⟩

end W1Infinity.Yangian.Shifted
