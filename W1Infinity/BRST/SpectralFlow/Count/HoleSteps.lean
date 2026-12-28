module

public import W1Infinity.BRST.Representations.GlAddStr
public import W1Infinity.BRST.Representations.GlRow
public import W1Infinity.BRST.SpectralFlow.Count.DimensionBounds

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Steps for odd letters `y_a` of weight at most zero

Let all indices of `𝔤𝔩(M|L)` be odd, so `M = 0`. The defining representation `V` has `L` odd basis vectors, and the
symmetric power `Sym^b(V)` is the exterior power `Λ^b` of a vector space of dimension `L`. The pairing
`Λ^b × Λ^(L-b) → Λ^L` with the one-dimensional representation `Λ^L`, on which `E_ab` acts as the number `δ_ab`, shows
that `Λ^b ⊗ (Λ^L)^* = (Λ^(L-b))^*`. In terms of the letters `y_a₍ₘ₎`, `a ∈ I`, of one mode this is the exchange of the
letters that occur and of the letters that do not occur in a monomial, the *holes*. The field has characteristic zero.

* `isContravariant_sym_addStr`: **the representation `Sym^b(V) ⊗ str` has the contravariant type of the Young diagram
  with one row of `L - b` cells**, for `b ≤ L`.
* `exists_isSumContravariant_holes`: let `X` be a representation of contravariant type `l`. Then `X ⊗ (Sym^b(V) ⊗ str)`
  is a direct sum of representations of contravariant types `ν`, without repetition, where `ν/l` is a horizontal strip
  with `L - b` cells. For `b > L` it is zero.
* `dimLE_holeStep`: **the step for the letters `y_a₍ₘ₀₎`, `a ∈ I`, of the weight `-D`.** The equivariant maps from
  `σ ⊗ (t · str)` to `X ⊗ F` are bounded by the equivariant maps from `σ ⊗ ((t + 1) · str)` to `X' ⊗ F` without these
  letters, where `X'` has a contravariant type `ν` such that `ν/l` is a horizontal strip. The weight of this step is
  `D (|ν| - |l|) - D L`.

*Proof of `isContravariant_sym_addStr`.* The representation is irreducible, because `Sym^b(V)` is irreducible. For an
order `i_0, i_1, …` of the indices the highest vector of `Sym^b(V)` is the monomial `e_{i_0} ⋯ e_{i_{b-1}}`. It is a
lowest vector for the opposite order, and its weight for `Sym^b(V) ⊗ str` is `0` for `i_0, …, i_{b-1}`, and `-1` for the
other indices. This is minus the reading of the diagram with one row of `L - b` cells along the opposite order.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open scoped TensorProduct

universe u

namespace GlRep

/-! ### Exterior powers -/

section Holes

/-- The lengths of the columns of the diagram with one row. -/
private theorem colLen_rowDiagram (b k : ℕ) : (rowDiagram b).colLen k = if k < b then 1 else 0 := by
  have h : ∀ i, i < (rowDiagram b).colLen k ↔ i = 0 ∧ k < b := fun i => by
    rw [← YoungDiagram.mem_iff_lt_colLen, mem_rowDiagram]
  split_ifs with hk
  · have h0 := (h 0).mpr ⟨rfl, hk⟩
    have h1 : ¬1 < (rowDiagram b).colLen k := fun h' => one_ne_zero ((h 1).mp h').1
    omega
  · have h0 : ¬0 < (rowDiagram b).colLen k := fun h' => hk ((h 0).mp h').2
    omega

variable {K : Type*} [Field K] [CharZero K] {I : Type u} [Fintype I] [DecidableEq I] {p : I → Parity}
  (hp : ∀ a, p a = Parity.odd) {J : Type*}
include hp

/-- **The exterior powers and their duals.** Let all indices be odd, and let `L` be their number. For `b ≤ L` the
representation `Sym^b(V) ⊗ str` has the contravariant type of the Young diagram with one row of `L - b` cells. -/
theorem isContravariant_sym_addStr {b : ℕ} (hb : b ≤ Fintype.card I) :
    ((sym K p b).addStr 1).IsContravariant (rowDiagram (Fintype.card I - b)) := by
  have h0 : InHook p (rowDiagram b) := by
    have h1 : evenCount p = 0 := evenCount_eq_zero_iff.mpr hp
    have h2 : oddCount p = Fintype.card I := congrArg Finset.card (Finset.filter_true_of_mem fun a _ => hp a)
    rw [InHook, h1, h2, mem_rowDiagram]
    omega
  obtain ⟨h1, o, ho, -, v, hv⟩ := isCovariant_sym (K := K) h0
  have hL : o.length = Fintype.card I := by
    rw [← List.toFinset_card_of_nodup ho.nodup, Finset.card_eq_iff_eq_univ]
    exact Finset.eq_univ_iff_forall.mpr fun a => List.mem_toFinset.mpr (ho.mem a)
  refine ⟨isIrreducible_addStr.mpr h1, o.reverse, ho.reverse, ?_, v, isLowest_iff.mpr ?_⟩
  · -- nothing is left of the diagram after the last index
    rw [rest_of_odd _ fun i _ => hp i, eq_bot_iff_notMem, mem_innerPart, List.length_reverse, hL, mem_rowDiagram]
    omega
  · rw [List.reverse_reverse]
    refine ⟨hv.ne_zero, fun i => ?_, ?_⟩
    · -- the weight of the highest vector
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (ho.mem i)
      have h2 : reading p (rowDiagram b) o o[k] = if k < b then 1 else 0 := by
        rw [reading_getElem_odd p ho.nodup (fun i _ => hp i) _ hk, colLen_rowDiagram]
      have hk' : o.length - 1 - k < o.reverse.length := by rw [List.length_reverse]; omega
      have h3 : reading p (rowDiagram (Fintype.card I - b)) o.reverse o[k] = if b ≤ k then 1 else 0 := by
        have h4 : o.reverse[o.length - 1 - k] = o[k] := by
          rw [List.getElem_reverse]
          congr 1
          omega
        rw [← h4, reading_getElem_odd p ho.reverse.nodup (fun i _ => hp i) _ hk', colLen_rowDiagram]
        exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl
      rw [addStr_op, hv.weight, strace, ite_eq_left rfl, hp, sgn_odd, ← add_smul]
      dsimp only
      rw [h2, h3]
      congr 1
      by_cases hkb : k < b
      · rw [ite_eq_left hkb, ite_eq_right (not_le.mpr hkb)]
        push_cast
        ring
      · rw [ite_eq_right hkb, ite_eq_left (not_lt.mp hkb)]
        push_cast
        ring
    · refine (List.Pairwise.and hv.raise ho.nodup).imp fun {a b} h => ?_
      rw [addStr_op, h.1, strace, ite_eq_right h.2, mul_zero, zero_smul, add_zero]

omit [DecidableEq I] [CharZero K] in
/-- There are no monomials of a degree larger than the number of the variables, if all variables are odd. -/
private theorem isEmpty_symIndex {b : ℕ} (hb : Fintype.card I < b) : IsEmpty (SymIndex p b) := ⟨fun m => by
  have h1 : ∑ i, m.1 i ≤ ∑ _i : I, 1 := Finset.sum_le_sum fun i _ => m.2.1 i (hp i)
  rw [m.2.2, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at h1
  omega⟩

/-- **The Pieri rule for the holes.** Let all indices be odd, and let `L` be their number. Let `X` be a representation
of contravariant type `l`. Then `X ⊗ (Sym^b(V) ⊗ str)` is a direct sum of representations of contravariant types `ν`,
without repetition, where every `ν` arises from `l` by adding a horizontal strip with `L - b` cells. For `b > L` there
are no summands. -/
theorem exists_isSumContravariant_holes {X : GlRep K p J} {l : YoungDiagram} (hX : X.IsContravariant l) (b : ℕ) :
    ∃ T : Finset YoungDiagram, (∀ ν ∈ T, IsHorizontalStrip l ν ∧ ν.card + b = l.card + Fintype.card I) ∧
      (X.tensor ((sym K p b).addStr 1)).IsSumContravariant fun ν : T => (ν : YoungDiagram) := by
  by_cases hb : b ≤ Fintype.card I
  · obtain ⟨T, h1, h2⟩ := hX.tensor_row (isContravariant_sym_addStr (K := K) hp hb)
    exact ⟨T, fun ν hν => ⟨(h1 ν hν).1, by rw [(h1 ν hν).2]; omega⟩, h2⟩
  · -- both sides are zero
    have := isEmpty_symIndex hp (not_le.mp hb)
    refine ⟨∅, fun ν hν => absurd hν (Finset.notMem_empty ν), fun _ => 0,
      fun ν => absurd ν.2 (Finset.notMem_empty _), fun ν => absurd ν.2 (Finset.notMem_empty _), ?_⟩
    have : IsEmpty (Σ _ : {ν : YoungDiagram // ν ∈ (∅ : Finset YoungDiagram)}, Fin 0) := ⟨fun x => x.2.elim0⟩
    exact ⟨LinearEquiv.ofSubsingleton _ _, fun x v => Subsingleton.elim _ _, fun v => Subsingleton.elim _ _⟩

end Holes

end GlRep

/-! ### The step for the odd letters `y_a` of one mode -/

section Step

open GlRep

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type u} [DecidableEq I] {n : ℕ} {p : I → Parity} {J J' : Type*}

/-- The matrix units on `(τ ⊗ (t · str)) ⊗ F` differ from those on `τ ⊗ F` by the numbers `t str(E_x)`. -/
theorem lineOp_addStr (τ : GlRep K p J) (t : ℤ) (x : I × I) (z : (J →₀ K) ⊗[K] LineFree K n p) :
    lineOp n (τ.addStr t) x z = lineOp n τ x z + ((t : K) * strace p x) • z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, smul_add]; abel
  | tmul u f =>
    rw [lineOp_tmul, lineOp_tmul, addStr_op, addStr_signOp, TensorProduct.add_tmul, TensorProduct.smul_tmul']
    abel

/-- **The supertrace can be moved from the source to the target**: an equivariant map from `σ ⊗ (t · str)` to `τ ⊗ F` is
an equivariant map from `σ ⊗ ((t + s) · str)` to `(τ ⊗ (s · str)) ⊗ F`. -/
theorem weightMaps_addStr_le (τ : GlRep K p J) (σ : GlRep K p J') (s t : ℤ)
    (E : Module.End K ((J →₀ K) ⊗[K] LineFree K n p)) (Q : Submodule K (LineFree K n p)) (w : ℤ) :
    weightMaps (lineOp n τ) E (tensorIn _ Q) (σ.addStr t) w ≤
      weightMaps (lineOp n (τ.addStr s)) E (tensorIn _ Q) (σ.addStr (t + s)) w := by
  rintro f ⟨h1, h2, h3⟩
  refine ⟨fun x u => ?_, h2, h3⟩
  have h4 : (σ.addStr (t + s)).op x u = (σ.addStr t).op x u + ((s : K) * strace p x) • u := by
    rw [addStr_op, addStr_op, add_assoc, ← add_smul]
    push_cast
    ring_nf
  rw [h4, map_add, map_smul, h1, lineOp_addStr]

variable [Fintype I] (hp : ∀ a, p a = Parity.odd) {δ : Fin n ⊕ (I ⊕ I) → ℤ → ℤ} {P Q : Set ((Fin n ⊕ (I ⊕ I)) × ℤ)}
  {X : GlRep K p J} {l : YoungDiagram} (hX : X.IsContravariant l) {σ : GlRep K p J'} {w : ℤ} {A : Type*}
  {A' : YoungDiagram → Type*}
include hp hX

/-- **The step for the odd letters `y_a₍₋ᵢ₎` of the weight `-D`.** Let all indices be odd, and let `L` be their number.
Let `X` be a representation of contravariant type `l`. The equivariant maps of the weight `w` from `σ ⊗ (t · str)` to
`X ⊗ F` with letters in `P` are bounded by those of the weights `w - D (|ν| - |l|) + D L` from `σ ⊗ ((t + 1) · str)` to
`X' ⊗ F` with letters in `Q`, where `X'` are representations of the contravariant types `ν`, for the Young diagrams `ν`
such that `ν/l` is a horizontal strip. The set `Q` contains all letters of `P` except the letters `y_a₍ₘ₀₎`, `a ∈ I`. -/
theorem dimLE_holeStep {D m₀ : ℤ} (hδ : ∀ a, δ (.inr (.inr a)) m₀ = -D) (hP : ∀ x ∈ P, x.2 < 0)
    (hPQ : ∀ x ∈ P, (∀ a, x ≠ (.inr (.inr a), m₀)) → x ∈ Q) {t : ℤ}
    (h : ∀ ν, IsHorizontalStrip l ν → ∀ (d : ℕ) (X' : GlRep K p (Fin d)), X'.IsContravariant ν →
      DimLE (weightMaps (lineOp n X') (modeEnergy n p δ fun _ => 0) (tensorIn _ (letterSpan _ Q)) (σ.addStr (t + 1))
        (w - D * ((ν.card : ℤ) - l.card) + D * Fintype.card I)) (A' ν))
    (he : ∃ e : (Σ ν : {ν // IsHorizontalStrip l ν}, A' ν) → A, Function.Injective e) :
    DimLE (weightMaps (lineOp n X) (modeEnergy n p δ fun _ => 0) (tensorIn _ (letterSpan _ P)) (σ.addStr t) w) A := by
  have : CharZero K := algebraRat.charZero K
  refine .mono ?_ (weightMaps_addStr_le X σ 1 t _ _ w)
  obtain ⟨C, hC⟩ := exists_isSeparation_y (K := K) (n := n) hP hδ hPQ
  choose T hT d X' hX' g hg using fun b => exists_isSumContravariant_holes hp hX b
  obtain ⟨e, he⟩ := he
  refine .of_isSeparation hC (A' := fun b => Σ ν : T b, A' ν) (fun b => ?_)
    ⟨fun x => e ⟨⟨x.2.1, (hT x.1 _ x.2.1.2).1⟩, x.2.2⟩, he.comp ?_⟩
  · refine .of_sum (X := X' b) (g b) ((hg b).comp (addStr_tensor 1)) (k' := fun _ _ => 0) (c := fun _ => b * -D)
      (fun u s => ?_) (fun ν => ?_) ⟨id, Function.injective_id⟩
    · have h1 : wtOp K (fun _ : J × SymIndex p b => (0 : ℤ) + b * -D) u = ((b * -D : ℤ) : K) • u := by
        ext x
        rw [wtOp_apply, Finsupp.smul_apply, smul_eq_mul, zero_add]
      rw [h1, map_smul, Finsupp.smul_apply, smul_eq_mul, zero_add]
    · have h1 : w - b * -D = w - D * (((ν : YoungDiagram).card : ℤ) - l.card) + D * Fintype.card I := by
        have h2 : ((ν : YoungDiagram).card : ℤ) + b = l.card + Fintype.card I := by exact_mod_cast (hT b ν ν.2).2
        linear_combination D * h2
      rw [h1]
      exact h ν (hT b ν ν.2).1 _ (X' b ν) (hX' b ν)
  · rintro ⟨b, ⟨ν, hν⟩, x⟩ ⟨b', ⟨ν', hν'⟩, x'⟩ h1
    obtain ⟨h2, h3⟩ := Sigma.mk.inj_iff.mp h1
    obtain rfl : ν = ν' := congrArg Subtype.val h2
    obtain rfl : b = b' := by
      have h4 := (hT b ν hν).2
      have h5 := (hT b' ν hν').2
      omega
    obtain rfl := eq_of_heq h3
    rfl

end Step

end W1Infinity.BRST
