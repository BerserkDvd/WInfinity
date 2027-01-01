module

public import W1Infinity.Yangian.Basis.PBW

/-!
# The lowering ideals in the ordered basis

Expand a central polynomial into powers before specialization.
Every ordered basis word multiplying a lowering word is the
image of the same product over the universal ring. Consequently
the description by lowering depth holds over every rational
algebra with the roots given.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.YangianCharts

open VertexAlgebraTools W1Infinity.DoubleCurrent W1Infinity.DoubleCurrent.Parameters
open W1Infinity.DoubleCurrent.LoopShift W1Infinity.DoubleCurrent.LoopShift.Central
open GeneratingFunctions W1Infinity.Yangian W1Infinity.Yangian.AffineYangian W1Infinity.Yangian.Shifted
open W1Infinity.Yangian.Shifted.PBW FiniteTest

local notation "P" => Poly ℚ
local notation "a" => (MvPolynomial.X 0 : P)
local notation "b" => (MvPolynomial.X 1 : P)
local notation "s" => sigma₂ a b
local notation "p" => sigma₃ a b
local notation "G" => Presented ℚ 1
local notation "C" => Polynomial (P)
local notation "W" => ℕ × OrderedWord normalOrder

variable {R : Type*} [CommRing R] [Algebra ℚ R] (t q : R)

/-- The span of ordered words of a given minimum lowering depth, including all central powers. -/
def deepWords (d : ℕ) : Submodule R (AffineYangian t q) :=
  Submodule.span R {x | ∃ i : W, d ≤ (i.2.val.map depth).sum ∧ x = word t q i}

private theorem universal_deep (d : ℕ) (x : AffineYangian (s) (p)) (hx : x ∈ lowerIdeal (s) (p) d) :
    x ∈ deepWords (s) (p) d := by
  have h : comparison.symm x ∈ deepSpan d := by
    rw [← target_eq_deepSpan, mem_target]
    change comparison (comparison.symm x) ∈ _
    rw [AlgEquiv.apply_symm_apply]
    exact hx
  have he (y : G) (hy : y ∈ deepSpan d) (r : C) :
      comparison (algebraMap (C) (G) r * y) ∈ deepWords (s) (p) d := by
    induction hy using Submodule.span_induction generalizing r with
    | zero => erw [mul_zero, map_zero]; exact zero_mem _
    | add x y _ _ ih jh => erw [mul_add, map_add]; exact add_mem (ih _) (jh _)
    | smul u x _ ih => erw [Algebra.smul_def, ← mul_assoc, ← map_mul]; exact ih _
    | mem y hy =>
      obtain ⟨i, hi, rfl⟩ := hy
      induction r using Polynomial.induction_on' with
      | add u v hu hv => erw [map_add (algebraMap (C) (G)), add_mul, map_add]; exact add_mem hu hv
      | monomial k c =>
        have hk : comparison (central ℚ 1 ^ k * alphabet.word i.val) ∈ deepWords (s) (p) d := by
          refine Submodule.subset_span ⟨(k, i), hi, ?_⟩
          rw [map_mul, map_pow]
          change fromGluing _ ^ k * fromGluing _ = _
          rw [compare_word]
          rw [fromGluing_central]
          rfl
        erw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul (algebraMap (C) (G)), map_pow, central_X,
          central_C, mul_assoc, ← Algebra.smul_def, map_smul]
        exact Submodule.smul_mem _ c hk
  simpa only [map_one, one_mul, AlgEquiv.apply_symm_apply] using he _ h 1

private theorem product_deep (g : P →+* R) (hs : g (s) = t) (hp : g (p) = q)
    (d : ℕ) (l : List ℕ) (hl : d ≤ l.length) (i : W) :
    word t q i * (l.map (f t q)).prod ∈ deepWords t q d := by
  have h := universal_deep d _ (Ideal.mul_mem_left _ (word (s) (p) i) (lowering_mem l hl))
  have he (x : AffineYangian (s) (p)) (hx : x ∈ deepWords (s) (p) d) :
      specialize g hs hp x ∈ deepWords t q d := by
    induction hx using Submodule.span_induction with
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ ih jh => rw [map_add]; exact add_mem ih jh
    | smul r _ _ ih => rw [AffineYangian.specialize_smul]; exact Submodule.smul_mem _ _ ih
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      rw [specialize_word]
      exact Submodule.subset_span ⟨j, hj, rfl⟩
  simpa only [map_mul, specialize_word, map_list_prod, List.map_map, Function.comp_def, specialize_f] using he _ h

private theorem lower_le_deep (g : P →+* R) (hs : g (s) = t) (hp : g (p) = q) (d : ℕ) :
    (lowerIdeal t q d).restrictScalars R ≤ deepWords t q d := by
  let I : Ideal (AffineYangian t q) := {
    carrier := {x | ∀ y, y*x ∈ deepWords t q d}
    zero_mem' := fun y => by rw [mul_zero]; exact zero_mem _
    add_mem' := fun hx hy z => by rw [mul_add]; exact add_mem (hx z) (hy z)
    smul_mem' := fun u x hx y => by rw [smul_eq_mul, ← mul_assoc]; exact hx (y*u) }
  have h : lowerIdeal t q d ≤ I := by
    apply Ideal.span_le.mpr
    rintro _ ⟨l, hl, rfl⟩ y
    obtain ⟨v, hv⟩ := triangular_basis t q normalOrder
    have hy : y ∈ Submodule.span R (Set.range v) := by rw [v.span_eq]; exact Submodule.mem_top
    induction hy using Submodule.span_induction with
    | zero => rw [zero_mul]; exact zero_mem _
    | add _ _ _ _ ih jh => rw [add_mul]; exact add_mem ih jh
    | smul r _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ih
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      rw [hv]
      exact product_deep t q g hs hp d l hl i
  intro x hx
  simpa only [one_mul] using h hx 1

/-- A lowering ideal is the span of the ordered words of depth at least `d`, with all central powers. -/
theorem lowerIdeal_eq_deepWords (x y : R) (d : ℕ) :
    (lowerIdeal (sigma₂ x y) (sigma₃ x y) d).restrictScalars R = deepWords (sigma₂ x y) (sigma₃ x y) d := by
  let g : P →+* R := (MvPolynomial.aeval (R := ℚ) (values x y)).toRingHom
  have h₁ : g a = x := by simp [g, values]
  have h₂ : g b = y := by simp [g, values]
  apply le_antisymm (lower_le_deep _ _ g (by rw [map_sigma₂, h₁, h₂]) (by rw [map_sigma₃, h₁, h₂]) d)
  apply Submodule.span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  exact Ideal.mul_mem_left _ _ (word_mem_lower _ _ i.2.property hi)

end W1Infinity.YangianCharts
