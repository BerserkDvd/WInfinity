module

public import W1Infinity.Yangian.Signed.Order

public import W1Infinity.Yangian.Basis.GluedYangian
public import W1Infinity.Yangian.Cuts.LoopWords
import Mathlib.RingTheory.AlgebraTower
import Mathlib.Algebra.Polynomial.Basis

/-!
# Explicit indices of the rank-one ordered bases

Removing the unique scalar slot identifies the two alphabets with pairs of
integers. Both orders are arbitrary. Under the comparison the nonnegative
modes give the first chart, the negative ones the reflected outer modes.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.YangianCharts

open VertexAlgebraTools W1Infinity.DoubleCurrent W1Infinity.DoubleCurrent.Parameters
open W1Infinity.DoubleCurrent.LoopShift W1Infinity.DoubleCurrent.LoopShift.Central
open W1Infinity.DoubleCurrent.Ordered W1Infinity.DoubleCurrent.PBW W1Infinity.DoubleCurrent.Weights
open W1Infinity.Yangian W1Infinity.Yangian.AffineYangian W1Infinity.Yangian.Shifted

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "P" => Poly ℚ
local notation "a" => (MvPolynomial.X 0 : P)
local notation "b" => (MvPolynomial.X 1 : P)
local notation "s" => sigma₂ a b
local notation "p" => sigma₃ a b
local notation "g" => A.gen 1 a b
local notation "E" => (∅ : Set (Mat ℚ 1))

/-- The single scalar label gives the rank-one basis. -/
theorem one_basis : LinearIndepOn ℚ id (insert 1 (E)) ∧
    Submodule.span ℚ (insert 1 (E)) = ⊤ := by
  constructor
  · simp
  · apply top_unique
    intro x _
    rw [show insert (1 : Mat ℚ 1) (E) = {1} by simp]
    rw [Submodule.mem_span_singleton]
    refine ⟨x 0 0, ?_⟩
    apply Matrix.ext
    intro i j
    simp [Subsingleton.elim i (0 : Fin 1), Subsingleton.elim j (0 : Fin 1)]

/-- Every chosen label in the scalar family is the scalar slot. -/
theorem scalar_only (slot : Slot (P) 1) (hs : chosen (constants (E)) True slot) : slot = none := by
  cases slot with
  | none => rfl
  | some X => simp [chosen, PBW.constants] at hs

/-- Remove the redundant slot from a rank-one letter. -/
def forgetSlot (D : Type) :
    {i : Slot (P) 1 × D // chosen (constants (E)) True i.1} ≃ D where
  toFun i := i.val.2
  invFun i := ⟨(none, i), trivial⟩
  left_inv := by
    rintro ⟨⟨j, i⟩, h⟩
    have hj := scalar_only j h
    subst j
    rfl
  right_inv _ := rfl

/-- Remove the redundant slots throughout an ordered word. -/
def forgetWords {I J : Type} (e : I ≃ J) (r : J → J → Prop) :
    OrderedWord (InvImage r e) ≃ OrderedWord r where
  toFun i := ⟨i.val.map e, List.pairwise_map.mpr i.property⟩
  invFun j := ⟨j.val.map e.symm, by
    rw [List.pairwise_map]
    simpa only [InvImage, Equiv.apply_symm_apply] using j.property⟩
  left_inv i := Subtype.ext (by simp [List.map_map, Function.comp_def])
  right_inv i := Subtype.ext (by simp [List.map_map, Function.comp_def])

private theorem chart_modified (n m : ℕ) :
    origin a b (modified (g) none n m) = chartMode (s) (p) n m := by
  have ht (i j : ℕ) : origin a b (g (none, i, j)) = m2Mode (s) (p) i j := chart_plus a b i j
  induction d : m-2*n using Nat.strong_induction_on generalizing n with
  | _ d ih =>
    rw [chartMode]
    split
    next h =>
      rw [modified_inner _ _ h]
      clear ih d
      induction m with
      | zero => exact ht n 0
      | succ m ind =>
        rw [inner, Ring.lie_def, map_smul, map_sub, map_mul, map_mul, ht, ind (by omega)]
        rfl
    next h =>
      rw [modified_outer _ _ (by omega), Ring.lie_def, map_smul, map_sub, map_mul, map_mul, ht,
        ih (m-2*(n+1)) (by omega) (n+1) rfl]
      rfl

/-- The comparison on a single scalar loop mode. -/
theorem fromGluing_mode (n : ℕ) (m : ℤ) :
    fromGluing (Central.mode ℚ 1 none n m) = loopMode (s) (p) (n, m) := by
  cases m with
  | ofNat m =>
    rw [Central.mode, fromGluing_copy]
    exact chart_modified n m
  | negSucc m =>
    rw [Central.mode, map_smul, fromGluing_copy, chart, AlgHom.comp_apply, chart_modified]
    rfl

end W1Infinity.YangianCharts
