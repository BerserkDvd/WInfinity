module

public import W1Infinity.BRST.SpectralFlow.Count.LetterProducts
public import W1Infinity.BRST.SpectralFlow.Count.RowCount

import Mathlib.Algebra.CharP.Algebra
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The spaces of the equivariant maps for a flow have finite dimensions

Let `g` be a flow and `α = g_q`. The letters for the line spaces with a flow (`flowModes`) are `t_s₍₋ᵢ₎` of the weight
`i ≥ 1`, `x_a₍₋w₋₁₎` of the weight `w ≥ 1`, and `y_a₍₋ₖ₎` of the weight `k - α` (`flowFreeDeg`). The weights of the
letters `y_a₍₋ₖ₎` with `k ≤ α` are not positive. But if `α > 0`, then all indices of `𝔤𝔩(M|L)` are odd, and each of
these finitely many letters occurs at most once in a monomial.

* `Hook.finite_flowMaps_of_finite`: **the spaces of the equivariant maps of a given weight have finite dimensions**, if
  the bases of the representations are finite.

*Proof.* Assign the degree `i` to every letter with the mode `-i`. These degrees are positive, so the polynomials of a
given degree form a space of finite dimension. Let `δ` be the weight of a letter. Its degree is at most `(α + 2) δ`,
except for the letters `y_a₍₋ₖ₎` with `k ≤ α`, where it is at most `(α + 2) δ + (α + 2) α`. There are `α L` letters of
the second kind, and each of them occurs at most once in a nonzero monomial. So the degree of a nonzero monomial of the
weight `e` is at most `(α + 2) e + (α + 2) α · α L`, and the polynomials of the weight `e` form a space of finite
dimension. The components of an equivariant map with respect to the bases of the representations are polynomials of
given weights, and they determine the map.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE GlRep
open scoped TensorProduct

namespace Hook

variable {K : Type*} [Field K] [Algebra ℚ K] {I J J' : Type*} [Fintype I] {n : ℕ} {p : I → Parity} {q : Fin n}
  {g : Fin n → ℕ}

/-- The degree `i` of the letters `a₍₋ᵢ₎`, as conformal weights: all letters `a` have the conformal weight one. -/
private def unitWeight (K : Type*) [Field K] (n : ℕ) (p : I → Parity) : Weight (commOPE K (linePar n p)) where
  scale := 1
  wt _ := 1
  lin _ _ _ h := absurd h (Finset.notMem_empty _)
  simple _ _ _ := rfl
  double _ _ _ := rfl

omit [Fintype I] [Algebra ℚ K] in
/-- The degree of a letter `a₍ₘ₎` is `-m`. -/
private theorem unitWeight_deg (a : Fin n ⊕ (I ⊕ I)) (m : ℤ) : (unitWeight K n p).deg a m = -m := by
  change ((1 : ℕ) : ℤ) - (1 : ℕ) * (m + 1) = -m
  push_cast
  ring

/-- **The polynomials of a given weight in the letters for the line spaces with a flow form a space of finite
dimension.** -/
private theorem finite_flowWeight (hg : IsFlow p q g) (e : ℤ) :
    Module.Finite K ((letterSpan (commOPE K (linePar n p)) (flowModes I g q) ⊓
      Module.End.eigenspace (degOp (commOPE_isDegree (flowFreeDeg I g q))) (e : K) :
        Submodule K (commOPE K (linePar n p)).Voa)) := by
  classical
  have : CharZero K := algebraRat.charZero K
  set α := g q with hα
  -- the letters whose weight is not positive
  let P : (Fin n ⊕ (I ⊕ I)) × ℤ → Prop := fun x => (∃ a, x.1 = .inr (.inr a)) ∧ -(α : ℤ) ≤ x.2 ∧ x.2 < 0
  let H : Finset ((Fin n ⊕ (I ⊕ I)) × ℤ) :=
    (Finset.univ ×ˢ Finset.range α).image fun x : I × ℕ => (.inr (.inr x.1), -((x.2 : ℤ) + 1))
  have hH : ∀ x, P x → x ∈ H := by
    rintro ⟨x, m⟩ ⟨⟨a, rfl⟩, h1, h2⟩
    dsimp only at h1 h2
    refine Finset.mem_image.mpr ⟨(a, (-m - 1).toNat), Finset.mem_product.mpr ⟨Finset.mem_univ a, ?_⟩, ?_⟩
    · rw [Finset.mem_range]
      dsimp only
      omega
    · refine Prod.ext rfl ?_
      dsimp only
      omega
  have hP : ∀ x, P x → linePar n p x.1 = Parity.odd := by
    rintro ⟨x, m⟩ ⟨⟨a, rfl⟩, h1, h2⟩
    dsimp only at h1 h2
    exact hg.odd (by omega) a
  -- the bound for the degree of a letter
  let c : ℤ := (α + 2) * α
  have h1 : ∀ x ∈ flowModes I g q, 0 ≤ (unitWeight K n p).deg x.1 x.2 ∧ (unitWeight K n p).deg x.1 x.2 ≤
      (α + 2) * flowFreeDeg I g q x.1 x.2 + if P x then c else 0 := by
    rintro ⟨x, m⟩ ⟨h2, h3⟩
    rw [unitWeight_deg]
    dsimp only at h2 h3 ⊢
    refine ⟨by omega, ?_⟩
    rcases x with s | a | a
    · rw [ite_eq_right (by rintro ⟨⟨a, h⟩, -⟩; exact absurd h Sum.inl_ne_inr)]
      change -m ≤ (α + 2) * -m + 0
      nlinarith
    · obtain ⟨h4, -⟩ := h3
      rw [ite_eq_right (by rintro ⟨⟨a, h⟩, -⟩; exact absurd (Sum.inr_injective h) Sum.inl_ne_inr)]
      change -m ≤ (α + 2) * (-m - 1) + 0
      have h5 : (0 : ℤ) ≤ α := Int.natCast_nonneg _
      nlinarith
    · change -m ≤ (α + 2) * (-m - g q) + _
      split_ifs with h4
      · simp only [c]
        rw [← hα]
        nlinarith
      · have h5 : m < -(α : ℤ) := by
          by_contra h
          exact h4 ⟨⟨a, rfl⟩, not_lt.mp h, h2⟩
        have h6 : (0 : ℤ) ≤ α := Int.natCast_nonneg _
        rw [← hα]
        nlinarith
  -- the bound for the degree of a monomial
  have h2 : ∀ l : List ((Fin n ⊕ (I ⊕ I)) × ℤ), (∀ x ∈ l, x ∈ flowModes I g q) →
      0 ≤ wordDeg (unitWeight K n p).deg l ∧ wordDeg (unitWeight K n p).deg l ≤
        (α + 2) * wordDeg (flowFreeDeg I g q) l + (l.filter fun x => P x).length * c := by
    intro l hl
    induction l with
    | nil => simp
    | cons x l ih =>
      obtain ⟨h3, h4⟩ := List.forall_mem_cons.mp hl
      obtain ⟨h5, h6⟩ := ih h4
      obtain ⟨h7, h8⟩ := h1 x h3
      rw [wordDeg_cons, wordDeg_cons]
      refine ⟨by omega, ?_⟩
      by_cases hx : P x
      · rw [ite_eq_left hx] at h8
        rw [List.filter_cons_of_pos (by simpa using hx), List.length_cons]
        push_cast
        linarith
      · rw [ite_eq_right hx] at h8
        rw [List.filter_cons_of_neg (by simpa using hx)]
        linarith
  let B : ℕ := ((α + 2) * e + H.card * c).toNat
  have h3 : letterSpan (commOPE K (linePar n p)) (flowModes I g q) ⊓
      Module.End.eigenspace (degOp (commOPE_isDegree (flowFreeDeg I g q))) (e : K) ≤
        ⨆ i : Fin (B + 1), (unitWeight K n p).wtSpace i := by
    rintro v ⟨hv, hv'⟩
    refine (Submodule.span_le.mpr ?_) (mem_span_of_degOp (commOPE_isDegree (flowFreeDeg I g q))
      (W := fun l => ∀ x ∈ l, x ∈ flowModes I g q) hv (Module.End.mem_eigenspace_iff.mp hv'))
    rintro _ ⟨l, hl, h4, rfl⟩
    by_cases h5 : Voa.word (commOPE K (linePar n p)) l = 0
    · rw [h5]
      exact zero_mem _
    obtain ⟨h6, h7⟩ := h2 l hl
    have h8 : (l.filter fun x => P x).length ≤ H.card := by
      rw [← List.toFinset_card_of_nodup (nodup_filter_of_word_ne_zero hP h5)]
      refine Finset.card_le_card fun x hx => hH x ?_
      simpa using (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
    have h9 : (0 : ℤ) ≤ c := by positivity
    have h10 : ((l.filter fun x => P x).length : ℤ) * c ≤ H.card * c :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h8) h9
    rw [h4] at h7
    obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le h6
    refine Submodule.mem_iSup_of_mem ⟨N, by omega⟩ ?_
    rw [Weight.mem_wtSpace, Weight.energy_word, hN, Int.cast_natCast]
  have h4 : ∀ i, Module.Finite K ((unitWeight K n p).wtSpace i) :=
    (unitWeight K n p).finite_wtSpace (fun _ => Nat.one_pos) Nat.one_pos
  exact Submodule.finiteDimensional_of_le h3

variable [DecidableEq I]

/-- **The spaces of the equivariant maps have finite dimensions.** Let `g` be a flow, and let the bases of the
representations `ρ` and `σ` be finite. The space of the equivariant maps of the weight `w` from `σ` to `ρ ⊗ F`, where
`F` consists of the polynomials in the letters for the line spaces with the flow, has a finite dimension. -/
theorem finite_flowMaps_of_finite (hg : IsFlow p q g) [Finite J] [Finite J'] (ρ : GlRep K (rowParity (n := n) p) J)
    (σ : GlRep K p J') (w : ℤ) : Module.Finite K (flowMaps q g ρ σ w) := by
  let V : J → Submodule K (commOPE K (linePar n p)).Voa := fun i =>
    letterSpan (commOPE K (linePar n p)) (flowModes I g q) ⊓
      Module.End.eigenspace (degOp (commOPE_isDegree (flowFreeDeg I g q))) ((w - flowBlockWeight g ρ i : ℤ) : K)
  have hV : ∀ i, Module.Finite K (V i) := fun i => finite_flowWeight hg _
  let G : flowMaps q g ρ σ w →ₗ[K] ∀ (_ : J') (i : J), V i := LinearMap.pi fun j => LinearMap.pi fun i =>
    LinearMap.codRestrict (V i) (tensorCoord i ∘ₗ LinearMap.applyₗ (Finsupp.single j 1) ∘ₗ
      (flowMaps q g ρ σ w).subtype) fun f => by
        refine ⟨mem_tensorIn_iff.mp (f.2.2.2 _) i, Module.End.mem_eigenspace_iff.mpr ?_⟩
        have h1 := congrArg (tensorCoord i) (f.2.2.1 (Finsupp.single j 1))
        have h2 := tensorCoord_modeEnergy (δ := flowFreeDeg I g q) (flowBlockWeight g ρ) i (f.1 (Finsupp.single j 1))
        rw [map_smul] at h1
        have h3 := h2.symm.trans h1
        rw [Int.cast_sub, sub_smul]
        exact eq_sub_of_add_eq' h3
  refine Module.Finite.of_injective G fun f f' h => Subtype.ext (Finsupp.lhom_ext fun j c => ?_)
  have h1 : f.1 (Finsupp.single j 1) - f'.1 (Finsupp.single j 1) = 0 := eq_zero_of_tensorCoord fun i => by
    have h2 : tensorCoord i (f.1 (Finsupp.single j 1)) = tensorCoord i (f'.1 (Finsupp.single j 1)) :=
      congrArg Subtype.val (congrFun (congrFun h j) i)
    rw [map_sub, h2, sub_self]
  have h2 : Finsupp.single j c = c • Finsupp.single j (1 : K) := by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [h2, map_smul, map_smul, sub_eq_zero.mp h1]

end Hook

end W1Infinity.BRST
