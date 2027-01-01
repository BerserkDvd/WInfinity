module

public import W1Infinity.Yangian.Triangular
import VertexAlgebraTools.Algebra.Eigenvectors

/-!
# Triangular words of fixed charge

Commutation with half the second Cartan mode measures the number of
raising letters minus the number of lowering letters. Independence of
the integer eigenspaces selects just the terms of a prescribed charge
from triangular spanning, even over rings with zero divisors.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.AffineYangian

open VertexAlgebraTools

variable {R : Type*} [CommRing R] [Algebra ℚ R] {s p : R}

local notation "Y" => AffineYangian s p
local notation "D" => (ratHalf R • psi s p 2)

/-- A homogeneous element of the Yangian in the energy grading. -/
def HasCharge (n : ℤ) (x : Y) : Prop := D * x - x * (D) = (n : R) • x

/-- Charges add under multiplication. -/
theorem HasCharge.mul {n m : ℤ} {x y : Y} (hx : HasCharge n x) (hy : HasCharge m y) :
    HasCharge (n+m) (x*y) := by
  unfold HasCharge at *
  rw [Int.cast_add, add_smul, ← smul_mul_assoc, ← mul_smul_comm, ← hx, ← hy, sub_mul, mul_sub,
    mul_assoc, mul_assoc, mul_assoc, sub_add_sub_cancel]

/-- The unit has charge zero. -/
theorem hasCharge_one (s p : R) : HasCharge 0 (1 : AffineYangian s p) := by simp [HasCharge]

/-- Each raising generator has charge one. -/
theorem hasCharge_e (s p : R) (j : ℕ) : HasCharge 1 (e s p j) := by
  have h : psi s p 2 * e s p j - e s p j * psi s p 2 = (2 : R) • e s p j := (relations s p).psi2_e j
  rw [HasCharge, smul_mul_assoc, mul_smul_comm, ← smul_sub, h, smul_smul, ratHalf_mul_two, Int.cast_one]

/-- Each lowering generator has charge minus one. -/
theorem hasCharge_f (s p : R) (j : ℕ) : HasCharge (-1) (f s p j) := by
  have h : psi s p 2 * f s p j - f s p j * psi s p 2 = -((2 : R) • f s p j) := (relations s p).psi2_f j
  rw [HasCharge, smul_mul_assoc, mul_smul_comm, ← smul_sub, h, smul_neg, smul_smul, ratHalf_mul_two,
    Int.cast_neg, Int.cast_one, neg_smul]

/-- Cartan generators have charge zero. -/
theorem hasCharge_psi (s p : R) (j : ℕ) : HasCharge 0 (psi s p j) := by
  have h : psi s p 2 * psi s p j - psi s p j * psi s p 2 = 0 := (relations s p).psipsi 2 j
  rw [HasCharge, smul_mul_assoc, mul_smul_comm, ← smul_sub, h, smul_zero, Int.cast_zero, zero_smul]

/-- The charge of a product is the sum of the charges. -/
theorem hasCharge_prod {n : ℤ} {X : ℕ → Y} (h : ∀ j, HasCharge n (X j)) (l : List ℕ) :
    HasCharge (l.length*n) (l.map X).prod := by
  induction l with
  | nil => simpa using hasCharge_one s p
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    exact (h j).mul ih

/-- A raising block, a Cartan block and a lowering block. -/
def triangular (s p : R) (u v w : List ℕ) :=
  (u.map (e s p)).prod * ((v.map (psi s p)).prod * (w.map (f s p)).prod)

/-- The charge of a triangular word is the difference of its two lengths. -/
theorem hasCharge_triangular (s p : R) (u v w : List ℕ) :
    HasCharge ((u.length : ℤ) - w.length) (triangular s p u v w) := by
  simpa only [triangular, mul_one, mul_zero, mul_neg, zero_add, sub_eq_add_neg] using
    (hasCharge_prod (hasCharge_e s p) u).mul
      ((hasCharge_prod (hasCharge_psi s p) v).mul (hasCharge_prod (hasCharge_f s p) w))

/-- The span of the triangular words with the indicated difference of lengths. -/
def chargePiece (s p : R) (n : ℤ) : Submodule R (AffineYangian s p) :=
  Submodule.span R {x | ∃ u v w : List ℕ, (u.length : ℤ) - w.length = n ∧ x = triangular s p u v w}

omit [Algebra ℚ R] in
/-- The decomposition into charge spaces is exhaustive. -/
theorem iSup_chargePiece (s p : R) : ⨆ n, chargePiece s p n = ⊤ := by
  apply top_unique
  rw [← span_triangularWords s p]
  apply Submodule.span_le.mpr
  rintro _ ⟨u, v, w, rfl⟩
  exact Submodule.mem_iSup_of_mem ((u.length : ℤ) - w.length)
    (Submodule.subset_span ⟨u, v, w, rfl, rfl⟩)

/-- Each charge space is spanned by the triangular words of that charge. -/
theorem mem_chargePiece_iff {x : Y} {n : ℤ} : x ∈ chargePiece s p n ↔ HasCharge n x := by
  let T : Module.End R (Y) := LinearMap.mulLeft R (D) - LinearMap.mulRight R (D)
  have ht (k : ℤ) : chargePiece s p k ≤ T.eigenspace (k : R) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, v, w, rfl, rfl⟩
    exact Module.End.mem_eigenspace_iff.mpr (hasCharge_triangular s p u v w)
  refine ⟨fun hx => Module.End.mem_eigenspace_iff.mp (ht n hx), fun hx => ?_⟩
  exact VertexAlgebraTools.mem_of_mem_iSup_of_le iSupIndep_eigenspace ht
    (by rw [iSup_chargePiece]; exact Submodule.mem_top) (Module.End.mem_eigenspace_iff.mpr hx)

end W1Infinity.Yangian.AffineYangian
