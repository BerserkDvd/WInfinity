module

public import W1Infinity.Yangian.Basis.SymbolBasis
public import W1Infinity.Yangian.Cuts.LoopDegree
public import VertexAlgebraTools.Induction.OrderedWeights

/-!
# Lower terms of a diagonal letter

Use the original M2 letters in the nonnegative chart.
The other signed letters all have positive charge. The terms
of the error in degree n involve only orders below n.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.YangianCharts.Diagonal

open VertexAlgebraTools GeneratingFunctions W1Infinity.Yangian W1Infinity.Yangian.AffineYangian
  W1Infinity.Yangian.Shifted
open W1Infinity.Yangian.Shifted.PBW

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
  (s p : R)

/-- Signed letters with original nonnegative modes. -/
def raw : ℕ × ℤ → AffineYangian s p
  | (i, .ofNat j) => m2Mode s p i j
  | (i, .negSucc j) => loopMode s p (i, .negSucc j)

/-- Twice the charge. -/
def degree (i : ℕ × ℤ) := 2 * ((i.1 : ℤ)-i.2)

/-- The commutator with the second Cartan mode reads twice the charge. -/
theorem raw_charge (i : ℕ × ℤ) :
    ⁅psi s p 2, raw s p i⁆ = (degree i : R) • raw s p i := by
  obtain ⟨k, j|j⟩ := i
  · simpa [degree, raw] using m2Mode_charge s p k j
  · have h := lower_charge s p (k, j)
    change ⁅psi s p 2, loopMode s p (k, .negSucc j)⁆ = (2 * (((k+j+1 : ℕ) : R))) • _ at h
    rw [raw, h]
    congr 1
    simp only [degree, Int.negSucc_eq]
    push_cast
    ring

/-- The diagonal correction whose action is determined by earlier weights. -/
def errorTerm (n : ℕ) : AffineYangian s p := m2Mode s p n n - diagonal s p n

/-- The error has charge zero. -/
theorem error_charge (n : ℕ) : ⁅psi s p 2, errorTerm s p n⁆ = 0 := by
  rw [errorTerm, lie_sub, m2Mode_charge, sub_self, mul_zero, zero_smul, diagonal, lie_smul,
    (relations s p).psipsi, smul_zero, sub_zero]

/-- A central power times an ordered signed word. -/
def term (k : ℕ) (l : List (ℕ × ℤ)) : AffineYangian s p :=
  (-psi s p 0)^k * (l.map (raw s p)).prod

/-- Ordered terms of charge zero with all first indices strictly below n. -/
def terms (n : ℕ) : Set (AffineYangian s p) :=
  {x | ∃ k, ∃ l : List (ℕ × ℤ), (∀ i ∈ l, i.1 < n) ∧ l.Pairwise (fun i j => degree j ≤ degree i) ∧
    (l.map degree).sum = 0 ∧ term s p k l = x}

variable {s p} (g : R →+* S) {t q : S} (hs : g s = t) (hp : g p = q)

/-- Change parameters in a signed letter. -/
theorem map_raw (i : ℕ × ℤ) : specialize g hs hp (raw s p i) = raw t q i := by
  obtain ⟨i, j|j⟩ := i
  · exact specialize_m2Mode g hs hp _ _
  · exact specialize_loopMode g hs hp (i, .negSucc j)

/-- Change parameters in a lower term. -/
theorem map_term (k : ℕ) (l : List (ℕ × ℤ)) :
    specialize g hs hp (term s p k l) = term t q k l := by
  simp [term, map_list_prod, List.map_map, Function.comp_def, map_raw]

/-- Change parameters in the error. -/
theorem map_error (n : ℕ) : specialize g hs hp (errorTerm s p n) = errorTerm t q n := by
  simp [errorTerm, diagonal, ratInv, specialize_smul]

end W1Infinity.YangianCharts.Diagonal
