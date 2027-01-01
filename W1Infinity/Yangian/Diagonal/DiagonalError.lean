module

public import W1Infinity.Yangian.Diagonal.DiagonalOrder
import Mathlib.RingTheory.AlgebraTower

/-!
# Lower diagonal terms over the universal root ring

Keep just words of total charge zero and expand central
polynomials into powers. Each surviving letter has smaller
first index.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.YangianCharts.Diagonal

open VertexAlgebraTools GeneratingFunctions W1Infinity.Yangian W1Infinity.Yangian.AffineYangian
  W1Infinity.Yangian.Shifted
open W1Infinity.Yangian.Shifted.PBW

attribute [local instance 100] LieRing.ofAssociativeRing

open W1Infinity.DoubleCurrent W1Infinity.DoubleCurrent.Parameters
open W1Infinity.DoubleCurrent.LoopShift W1Infinity.DoubleCurrent.LoopShift.Central
open W1Infinity.DoubleCurrent.Ordered W1Infinity.DoubleCurrent.PBW W1Infinity.DoubleCurrent.Weights
open VertexAlgebraTools.OrderedWeights

local notation "P" => Poly ℚ
local notation "a" => (MvPolynomial.X 0 : P)
local notation "b" => (MvPolynomial.X 1 : P)
local notation "s" => sigma₂ a b
local notation "p" => sigma₃ a b
local notation "Y" => AffineYangian (s) (p)
local notation "G" => Presented ℚ 1
local notation "R" => Polynomial (P)
local notation "V" => fil ℚ 1 True

local notation "ι" => comparison.symm

local notation "F" => raw (s) (p)

private theorem small_charge (n : ℕ) (i : Small n) :
    ι (psi (s) (p) 2) * small n i - small n i * ι (psi (s) (p) 2) =
      (deg n i : R) • small n i := by
  rw [show small n i = ι ((F) i.val) from comparison.eq_symm_apply.mpr (raw_leads i.val).image]
  have h := congrArg (ι) (raw_charge (s) (p) i.val)
  rw [Ring.lie_def, Algebra.smul_def, map_intCast, map_sub, map_mul, map_mul, map_mul, map_intCast] at h
  erw [Algebra.smul_def, map_intCast]
  exact h

private theorem correction (n : ℕ) :
    ι (errorTerm (s) (p) n) ∈ piece (small n) (deg n) (R) 0 := by
  have ht := leads_raw n n
  have hu := leads_diagonal n
  have h := sub_mem ht.lower hu.lower
  have e {x : Y} {k j} (v : Leads x k j) : v.val = ι x :=
    comparison.eq_symm_apply.mpr v.image
  rw [e ht, e hu] at h
  erw [sub_sub_sub_cancel_right] at h
  have hm : ι (errorTerm (s) (p) n) ∈ V (n : ℤ) := by rw [errorTerm, map_sub]; exact h
  have hw := bounded_span n (n+1) le_rfl (widen ℚ 1 (by omega) hm)
  apply homogeneous_mem _ _ (small_charge n) hw
  have hq := congrArg (ι) (error_charge (s) (p) n)
  rw [Ring.lie_def, map_sub, map_mul, map_mul, map_zero] at hq
  erw [Int.cast_zero, Algebra.smul_def, map_zero, zero_mul]
  exact hq

private theorem power_word (n k : ℕ) (l : List (Small n))
    (hl : l.Pairwise (fun i j => deg n j ≤ deg n i)) (hz : (l.map (deg n)).sum = 0) :
    comparison (central ℚ 1 ^ k * (l.map (small n)).prod) ∈ terms (s) (p) n := by
  refine ⟨k, l.map Subtype.val, ?_, List.pairwise_map.mpr hl, ?_, ?_⟩
  · intro i hi
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hi
    exact x.property
  · rw [List.map_map]; exact hz
  · change _ = fromGluing _
    rw [map_mul, map_pow, fromGluing_central, map_list_prod, List.map_map, term, List.map_map]
    congr 3
    funext j
    exact (raw_leads _).image.symm

/-- The universal correction is spanned by ordered words with smaller first indices. -/
theorem universal_error (n : ℕ) : errorTerm (s) (p) n ∈ Submodule.span (P) (terms (s) (p) n) := by
  have he (x : G) (hx : x ∈ piece (small n) (deg n) (R) 0) (q : R) :
      comparison (algebraMap (R) (G) q * x) ∈ Submodule.span (P) (terms (s) (p) n) := by
    induction hx using Submodule.span_induction generalizing q with
    | zero => erw [mul_zero, map_zero]; exact zero_mem _
    | add x y _ _ ih jh => erw [mul_add, map_add]; exact add_mem (ih _) (jh _)
    | smul r x _ ih => erw [Algebra.smul_def, ← mul_assoc, ← map_mul]; exact ih _
    | mem x h =>
      obtain ⟨l, hl, hz, rfl⟩ := h
      induction q using Polynomial.induction_on' with
      | add u v hu hv => erw [map_add (algebraMap (R) (G)), add_mul, map_add]; exact add_mem hu hv
      | monomial k c =>
        have h : comparison (central ℚ 1 ^ k * (l.map (small n)).prod) ∈
            Submodule.span (P) (terms (s) (p) n) := Submodule.subset_span (power_word n k l hl hz)
        erw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul (algebraMap (R) (G)), map_pow, central_X,
          central_C, mul_assoc, ← Algebra.smul_def, map_smul]
        exact Submodule.smul_mem _ c h
  simpa only [map_one, one_mul, AlgEquiv.apply_symm_apply] using he _ (correction n) 1

end W1Infinity.YangianCharts.Diagonal
