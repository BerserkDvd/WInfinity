module

public import W1Infinity.Yangian.Cuts.LetterDegrees
public import W1Infinity.Yangian.Modes.LowerBound
import VertexAlgebraTools.Algebra.Eigenvectors
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Projection of ordered products to the highest line

A functional taking the value one on the highest vector and vanishing
on positive grades extracts the product of the diagonal eigenvalues.
No semisimplicity of the whole module is required.
-/

@[expose] public section

namespace W1Infinity.Yangian

open VertexAlgebraTools AffineYangian

variable {R S : Type*} [CommRing R] [CommRing S] {s p : R} {t q : S}

namespace AffineYangian

/-- Specialization respects the lowering ideals. -/
theorem specialize_lowerIdeal (g : R →+* S) (hs : g s = t) (hp : g p = q) (d : ℕ) :
    lowerIdeal s p d ≤ (lowerIdeal t q d).comap (specialize g hs hp) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨l, hl, rfl⟩
  change specialize g hs hp _ ∈ lowerIdeal t q d
  simp only [map_list_prod, List.map_map, Function.comp_def, specialize_f]
  exact lowering_mem l hl

variable {M : Type*} [AddCommGroup M] [Module R M] (ρ : AffineYangian s p →ₐ[R] Module.End R M)

/-- The first lowering ideal annihilates a highest vector. -/
theorem highest_bound {v : M} (h : ∀ j, ρ (f s p j) v = 0) : lowerIdeal s p 1 ≤ vectorIdeal ρ v := by
  apply Ideal.span_le.mpr
  rintro _ ⟨l, hl, rfl⟩
  induction l using List.reverseRecOn with
  | nil => simp at hl
  | append_singleton l j _ =>
    change ρ _ v = 0
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      map_mul, mul_apply_eq_comp, h, map_zero]

end AffineYangian

namespace Shifted.PBW

variable {K V : Type*} [Field K] [Algebra ℚ K] [AddCommGroup V] [Module K V] {a b : K}
  (ρ : AffineYangian a b →ₐ[K] Module.End K V) {v : V} {w : ℕ → K}

local notation "I" => ℕ × ℤ
local notation "L" => letter a b
local notation "D" => ρ (ratHalf K • psi a b 2)

private theorem raised {μ : K} (hv : D v = μ • v) (l : List (I)) :
    D (ρ (l.map (L)).prod v) =
      (μ + ((l.map energyIndex).sum : K)) • (ρ (l.map (L)).prod v) := by
  have h := letters_charge a b l
  unfold HasCharge at h
  have e := LinearMap.congr_fun (congrArg ρ h) v
  rw [map_sub, map_mul, map_mul, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    hv, map_smul (ρ _ : Module.End K V) μ, map_smul ρ (↑(l.map energyIndex).sum : K), LinearMap.smul_apply] at e
  rw [add_smul, add_comm]
  exact sub_eq_iff_eq_add.mp e

private theorem kills {l : List (I)} (h : l.Pairwise normalOrder)
    (hf : lowerIdeal a b 1 ≤ vectorIdeal ρ v) (hn : ∃ i ∈ l, energyIndex i < 0) :
    ρ (l.map (L)).prod v = 0 := by
  apply hf
  apply word_mem_lower a b h
  obtain ⟨i, hi, he⟩ := hn
  have hd := List.single_le_sum (l := l.map depth) (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hi)
  unfold depth at *
  omega

private theorem diagonal_value (hw : ∀ k, ρ (diagonal a b k) v = w k • v)
    {l : List (I)} (h : ∀ i ∈ l, energyIndex i = 0) :
    ρ (l.map (L)).prod v = (l.map (fun i => w i.1)).prod • v := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have e : L i = diagonal a b i.1 := by
      have he := h i List.mem_cons_self
      unfold energyIndex at he
      simp only [letter, he]
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp,
      ih (fun j hj => h j (List.mem_cons_of_mem _ hj)), map_smul, e, hw, smul_smul, mul_comm]

/-- A linear functional testing the diagonal part of an arbitrary normal word. -/
theorem projection [CharZero K] (hv : v ≠ 0) (hf : ∀ j, ρ (f a b j) v = 0)
    (hw : ∀ k, ρ (diagonal a b k) v = w k • v) {μ : K} (hμ : D v = μ • v) :
    ∃ π : V →ₗ[K] K, (∀ l : List (I), l.Pairwise normalOrder →
      π (ρ (l.map (L)).prod v) = 0 ∨ ∀ i ∈ l, energyIndex i = 0) ∧
      ∀ l : List (I), (∀ i ∈ l, energyIndex i = 0) →
        π (ρ (l.map (L)).prod v) = (l.map (fun i => w i.1)).prod := by
  let S := ⨆ i : {n : ℤ // 0 < n}, (D).eigenspace (μ + i.val)
  have hy : S.mkQ v ≠ 0 := fun e => hv (VertexAlgebraTools.eq_zero_of_mem_iSup
    (μ := fun i : {n : ℤ // 0 < n} => μ + i.val)
    (fun i => by
      simp only [ne_eq, add_eq_left]
      exact Int.cast_ne_zero.mpr i.property.ne')
    hμ (Submodule.Quotient.mk_eq_zero S |>.mp e))
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one K hy
  refine ⟨g.comp S.mkQ, ?_, ?_⟩
  · intro l h
    by_cases hn : ∃ i ∈ l, energyIndex i < 0
    · left
      rw [kills ρ h (highest_bound ρ hf) hn, map_zero]
    push Not at hn
    by_cases hz : ∀ i ∈ l, energyIndex i = 0
    · exact Or.inr hz
    left
    push Not at hz
    obtain ⟨i, hi, he⟩ := hz
    have hs : 0 < (l.map energyIndex).sum :=
      (lt_of_le_of_ne (hn i hi) he.symm).trans_le (List.single_le_sum (by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
        exact hn j hj) _ (List.mem_map_of_mem hi))
    have hm : ρ (l.map (L)).prod v ∈ S :=
      (le_iSup (fun j : {n : ℤ // 0 < n} => (D).eigenspace (μ + j.val)) ⟨_, hs⟩)
        (Module.End.mem_eigenspace_iff.mpr (raised ρ hμ l))
    have ez : S.mkQ _ = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hm
    rw [LinearMap.comp_apply, ez, map_zero]
  · intro l h
    rw [diagonal_value ρ hw h, map_smul, LinearMap.comp_apply, hg, smul_eq_mul, mul_one]

end Shifted.PBW

end W1Infinity.Yangian
