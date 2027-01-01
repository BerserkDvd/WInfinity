module

public import W1Infinity.Boxes.OneLeg.StepPole
public import W1Infinity.Boxes.OneLeg.StepSpan

/-!
# Reaching all joint weights from a graded character

For each label choose one predecessor. The grading supplies a
finite-dimensional space at each step. The earlier eigenvectors
already exhaust their degrees, so the pole criterion applies to the
whole image of the lowering operator.
-/

@[expose] public section

namespace W1Infinity.Yangian

open VertexAlgebraTools GeneratingFunctions Polynomial

variable {I K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- A family of spectra with one incoming pole for each positive-degree label. -/
structure StepSpectrum (a b : K) (w : I → ℕ) (χ : I → ℕ → K) : Prop where
  inj : Function.Injective χ
  step : ∀ i n, w i = n+1 → ∃ j s, w j = n ∧ s ≠ 0 ∧ (∀ q ∈ hankelIdeal (χ j), q.eval s = 0) ∧
    χ i = boxPsi a b (χ j) {s} ∧ ∀ k, χ j ≠ boxPsi a b (χ k) {s}

/-- The shifted grading only uses positive indices for the raising operator. -/
structure StepGrading (E F : ℕ → Module.End K M) (L : ℕ → Submodule K M) (w : I → ℕ) : Prop where
  finite : ∀ n, FiniteDimensional K (L n)
  count : ∀ n, Module.finrank K (L n) = Nat.card {i // w i = n}
  up : ∀ n, ∀ y ∈ L n, ∀ p, polyOp E (X*p) y ∈ L (n+1)
  low : ∀ y ∈ L 0, F 0 y = 0
  down : ∀ n, ∀ y ∈ L (n+1), F 0 y ∈ L n

variable [CharZero K] {a b : K} {E F Ψ : ℕ → Module.End K M} {w : I → ℕ} {χ : I → ℕ → K}
  {L : ℕ → Submodule K M} [∀ n, Finite {i // w i = n}]

/-- The expected characters all occur as eigenvalues, even when the other poles repeat. -/
theorem StepSpectrum.reach (h : StepSpectrum a b w χ) (hσ : sigma₃ a b ≠ 0)
    (hY : Relations (sigma₂ a b) (sigma₃ a b) E F Ψ) (g : StepGrading E F L w)
    (h0 : ∀ i, w i = 0 → ∃ y ∈ L 0, y ≠ 0 ∧ ∀ r, Ψ r y = χ i r • y)
    (n : ℕ) : ∀ i, w i ≤ n → ∃ y ∈ L (w i), y ≠ 0 ∧ ∀ r, Ψ r y = χ i r • y := by
  classical
  induction n with
  | zero =>
    intro i hi
    have he := Nat.eq_zero_of_le_zero hi
    rw [he]
    exact h0 i he
  | succ n ih =>
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with hi | hi
    · obtain ⟨j, s, hj, hs, hp, he, hne⟩ := h.step i n hi
      choose! y hm hy0 hy using ih
      have hfull (m : ℕ) (hle : m ≤ n) : FullWeight Ψ χ y {l | w l = m} (L m) := by
        have := g.finite m
        refine fullWeight_of_count (fun l hl => hy _ ((show w l = m from hl).le.trans hle))
          (fun l hl => hy0 _ ((show w l = m from hl).le.trans hle)) h.inj ?_ (g.count m)
        intro l hl
        have e : w l = m := hl
        exact e ▸ hm l (e.le.trans hle)
      have hh := hfull n le_rfl
      obtain ⟨ξ, hξ, hc⟩ := hh.coordinate ⟨j, hj⟩
      have hmem := hh.mem j hj
      have := g.finite (n+1)
      rw [hi, he]
      refine eigenvector_at_pole hY hσ (hy j hj.le) (g.up n _ hmem) (ξ := ξ)
        (hξ.trans_ne one_ne_zero) hs hp ?_
      cases n with
      | zero => exact ⟨1, by simp, fun q => by rw [g.low _ hmem, map_zero, map_zero]⟩
      | succ m =>
        exact (hfull m (Nat.le_succ _)).avoid hY hσ (g.up m) hc (fun k _ => hne k) (g.down m _ hmem)
    · exact ih i (Nat.le_of_lt_succ hi)

/-- The joint eigenvectors can be chosen simultaneously to span each degree. -/
theorem StepSpectrum.states (h : StepSpectrum a b w χ) (hσ : sigma₃ a b ≠ 0)
    (hY : Relations (sigma₂ a b) (sigma₃ a b) E F Ψ) (g : StepGrading E F L w)
    (h0 : ∀ i, w i = 0 → ∃ y ∈ L 0, y ≠ 0 ∧ ∀ r, Ψ r y = χ i r • y) :
    ∃ y : I → M, (∀ i, y i ∈ L (w i)) ∧ (∀ i, y i ≠ 0) ∧
      (∀ i r, Ψ r (y i) = χ i r • y i) ∧ ∀ n, FullWeight Ψ χ y {l | w l = n} (L n) := by
  choose y hm hn he using fun i => h.reach hσ hY g h0 (w i) i le_rfl
  refine ⟨y, hm, hn, he, fun n => ?_⟩
  have := g.finite n
  refine fullWeight_of_count (fun l _ => he l) (fun l _ => hn l) h.inj ?_ (g.count n)
  intro l hl
  exact (show w l = n from hl) ▸ hm l

end W1Infinity.Yangian
