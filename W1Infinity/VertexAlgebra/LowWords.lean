module

public import W1Infinity.VertexAlgebra.Words

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Words of bounded degree in low generators

Let `g₀, g₁, g₂, …` be a sequence in a vertex algebra, where `gᵢ` has spin `i + 2`. `lowSpan g d ℓ` is
the span of the creation words of total spin at most `d` in the letters `gᵢ`, `i < ℓ`.

Suppose that the singular products `gᵢ₍ₙ₎gⱼ` with `i + j ≤ K` have total spin at most `i + j + 2`, that
is, every contraction lowers the total spin by at least two (`Level`). Then the products of words of
total spin at most `K + 4` are again words, with control of the letters (`Level.prod_mem`). Under similar bounds a
nonnegative mode of `gᵢ` takes words of total spin `d` to words of total spin at most `i + d` (`Level.letter_mem`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]
  [VertexAlgebra R V]

/-- The spin of the generator `gᵢ`. -/
abbrev spinDeg (i : ℕ) : ℕ := i + 2

/-- The total spin of a word. -/
theorem listSpin_cons (p : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    listDeg spinDeg (p :: l) = p.1 + 2 + listDeg spinDeg l := listDeg_cons _ _ _

variable (R) in
/-- The span of the creation words of total spin at most `d` in the letters `gᵢ`, `i < ℓ`. -/
def lowSpan (g : ℕ → V) (d ℓ : ℕ) : Submodule R V :=
  Submodule.span R {x | ∃ l, listDeg spinDeg l ≤ d ∧ (∀ p ∈ l, p.1 < ℓ) ∧ x = modeWord R g l}

section Basic

variable {g : ℕ → V} {d e ℓ ℓ' : ℕ}

theorem modeWord_mem_low {l : List (ℕ × ℕ)} (h : listDeg spinDeg l ≤ d) (hl : ∀ p ∈ l, p.1 < ℓ) :
    modeWord R g l ∈ lowSpan R g d ℓ := Submodule.subset_span ⟨l, h, hl, rfl⟩

theorem vac_mem_low : vac (𝕜 := R) ∈ lowSpan R g d ℓ :=
  modeWord_mem_low (l := []) (Nat.zero_le d) (by simp)

theorem gen_mem_low {i : ℕ} (h : i + 2 ≤ d) (hi : i < ℓ) : g i ∈ lowSpan R g d ℓ := by
  have h1 := modeWord_mem_low (R := R) (g := g) (d := d) (ℓ := ℓ) (l := [(i, 0)])
    (by simpa [listDeg] using h) (by simpa using hi)
  rwa [modeWord_cons, modeWord_nil, Nat.cast_zero, sub_zero, prod_vac_neg_one] at h1

theorem lowSpan_mono (h : d ≤ e) (h' : ℓ ≤ ℓ') : lowSpan R g d ℓ ≤ lowSpan R g e ℓ' :=
  Submodule.span_mono fun _ ⟨l, hl, hl', hx⟩ =>
    ⟨l, hl.trans h, fun p hp => (hl' p hp).trans_le h', hx⟩

theorem lowSpan_le_wordSpan : lowSpan R g d ℓ ≤ wordSpan R g spinDeg d :=
  Submodule.span_mono fun _ ⟨l, hl, _, hx⟩ => ⟨l, hl, hx⟩

/-- Induction over words. -/
theorem lowSpan_induction {p : V → Prop} (h0 : p 0) (hadd : ∀ x y, p x → p y → p (x + y))
    (hsmul : ∀ (c : R) x, p x → p (c • x))
    (hword : ∀ l : List (ℕ × ℕ), listDeg spinDeg l ≤ d → (∀ q ∈ l, q.1 < ℓ) → p (modeWord R g l))
    {x : V} (hx : x ∈ lowSpan R g d ℓ) : p x := by
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨l, hl, hl', rfl⟩ := hy; exact hword l hl hl'
  | zero => exact h0
  | add y z _ _ hy hz => exact hadd y z hy hz
  | smul c y _ hy => exact hsmul c y hy

theorem creation_mem_low {i : ℕ} (hi : i < ℓ) {n : ℤ} (hn : n < 0) {x : V}
    (hx : x ∈ lowSpan R g d ℓ) : prod (𝕜 := R) n (g i) x ∈ lowSpan R g (i + 2 + d) ℓ := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = -1 - (r : ℤ) := ⟨(-1 - n).toNat, by omega⟩
  refine lowSpan_induction (p := fun x => prod (𝕜 := R) (-1 - (r : ℤ)) (g i) x ∈
    lowSpan R g (i + 2 + d) ℓ) ?_ ?_ ?_ ?_ hx
  · rw [map_zero]; exact zero_mem _
  · intro y z hy hz; rw [map_add]; exact add_mem hy hz
  · intro c y hy; rw [map_smul]; exact Submodule.smul_mem _ c hy
  · intro l hl hl'
    refine modeWord_mem_low (l := (i, r) :: l) (by rw [listSpin_cons]; omega) ?_
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hi
    · exact hl' p hp

/-- The translation operator preserves total spin and letters. -/
theorem T_mem_low {x : V} (hx : x ∈ lowSpan R g d ℓ) : T (𝕜 := R) x ∈ lowSpan R g d ℓ := by
  refine lowSpan_induction (p := fun x => T (𝕜 := R) x ∈ lowSpan R g d ℓ) ?_ ?_ ?_ ?_ hx
  · rw [map_zero]; exact zero_mem _
  · intro y z hy hz; rw [map_add]; exact add_mem hy hz
  · intro c y hy; rw [map_smul]; exact Submodule.smul_mem _ c hy
  · clear hx
    intro l
    induction l generalizing d with
    | nil => intro _ _; rw [modeWord_nil, T_vac]; exact zero_mem _
    | cons p l ih =>
      intro hl hl'
      rw [listSpin_cons] at hl
      have hp := hl' p List.mem_cons_self
      have hl'' : ∀ q ∈ l, q.1 < ℓ := fun q hq => hl' q (List.mem_cons_of_mem _ hq)
      have h1 := prod_T_right (R := R) (-1 - (p.2 : ℤ)) (g p.1) (modeWord R g l)
      have h2 : T (𝕜 := R) (modeWord R g (p :: l)) =
          prod (𝕜 := R) (-1 - (p.2 : ℤ)) (g p.1) (T (𝕜 := R) (modeWord R g l)) -
            ((-1 - (p.2 : ℤ) : ℤ) : R) •
              prod (𝕜 := R) (-1 - (p.2 : ℤ) - 1) (g p.1) (modeWord R g l) := by
        rw [h1, modeWord_cons]; abel
      rw [h2]
      refine sub_mem ?_ (Submodule.smul_mem _ _ ?_)
      · exact lowSpan_mono (by omega) le_rfl
          (creation_mem_low hp (by omega) (ih (d := listDeg spinDeg l) le_rfl hl''))
      · exact lowSpan_mono (by omega) le_rfl
          (creation_mem_low hp (by omega) (modeWord_mem_low (R := R) (g := g) le_rfl hl''))

theorem iter_T_mem_low {x : V} (hx : x ∈ lowSpan R g d ℓ) (r : ℕ) :
    ((T (𝕜 := R))^[r]) x ∈ lowSpan R g d ℓ := by
  induction r with
  | zero => exact hx
  | succ r ih => rw [Function.iterate_succ_apply']; exact T_mem_low ih

end Basic

/-! ### Closure up to a level -/

variable (R) in
/-- Every contraction of two generators of indices `i + j ≤ K` lowers the total spin by at least two. -/
def Level (g : ℕ → V) (K : ℕ) : Prop :=
  ∀ i j n : ℕ, i + j ≤ K →
    prod (𝕜 := R) (n : ℤ) (g i) (g j) ∈ lowSpan R g (i + j + 2) (i + j + 1)

section Closure

variable {g : ℕ → V} {K ℓ : ℕ}

theorem Level.mono {K' : ℕ} (h : Level R g K) (hK : K' ≤ K) : Level R g K' :=
  fun i j n hij => h i j n (hij.trans hK)

private def GenActsLow (g : ℕ → V) (ℓ k : ℕ) : Prop :=
  ∀ i < ℓ, ∀ (n : ℤ) (e : ℕ) (x : V), x ∈ lowSpan R g e ℓ → i + 2 + e ≤ k →
    prod (𝕜 := R) n (g i) x ∈ lowSpan R g (i + 2 + e) ℓ

private theorem word_acts_low {k : ℕ} (h : GenActsLow (R := R) g ℓ k) (l : List (ℕ × ℕ)) :
    (∀ p ∈ l, p.1 < ℓ) → ∀ (n : ℤ) (e : ℕ) (x : V), x ∈ lowSpan R g e ℓ →
      listDeg spinDeg l + e ≤ k →
      prod (𝕜 := R) n (modeWord R g l) x ∈ lowSpan R g (listDeg spinDeg l + e) ℓ := by
  induction l with
  | nil =>
    intro _ n e x hx _
    rw [listDeg_nil, zero_add, modeWord_nil]
    by_cases hn : n = -1
    · rw [hn, vac_neg_one]; exact hx
    · rw [vac_prod_ne n x hn]; exact zero_mem _
  | cons p l ih =>
    intro hl n e x hx hk
    have hp := hl p List.mem_cons_self
    have ih' := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
    rw [listSpin_cons] at hk ⊢
    rw [modeWord_cons, iterate_formula]
    refine finiteSum_mem _ fun j => Submodule.smul_mem _ _ (sub_mem ?_ (Submodule.smul_mem _ _ ?_))
    · have h1 := creation_mem_low (R := R) (g := g) hp (n := -1 - (p.2 : ℤ) - j) (by omega)
        (ih' (n + j) e x hx (by omega))
      rwa [← add_assoc] at h1
    · have h1 := ih' (n + (-1 - (p.2 : ℤ)) - j) _ _ (h p.1 hp j e x hx (by omega)) (by omega)
      rwa [← add_assoc, add_comm (listDeg spinDeg l)] at h1

private theorem span_acts_low {k : ℕ} (h : GenActsLow (R := R) g ℓ k) {d e : ℕ} (hk : d + e ≤ k)
    {z x : V} (hz : z ∈ lowSpan R g d ℓ) (hx : x ∈ lowSpan R g e ℓ) (n : ℤ) :
    prod (𝕜 := R) n z x ∈ lowSpan R g (d + e) ℓ := by
  refine lowSpan_induction (p := fun z => prod (𝕜 := R) n z x ∈ lowSpan R g (d + e) ℓ)
    ?_ ?_ ?_ ?_ hz
  · rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
  · intro y z hy hz; rw [map_add, LinearMap.add_apply]; exact add_mem hy hz
  · intro c y hy; rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c hy
  · intro l hl hl'
    exact lowSpan_mono (by omega) le_rfl (word_acts_low h l hl' n e x hx (by omega))

private theorem gen_acts_low (hL : Level R g K) (k : ℕ) (h1 : k ≤ K + 4) (h2 : k ≤ ℓ + 3) :
    GenActsLow (R := R) g ℓ k := by
  induction k with
  | zero => intro i _ n e x _ hk; omega
  | succ k ih =>
    have ih' := ih (by omega) (by omega)
    intro i hi n e x hx hk
    have key : ∀ l : List (ℕ × ℕ), (∀ p ∈ l, p.1 < ℓ) → i + 2 + listDeg spinDeg l ≤ k + 1 →
        ∀ n : ℤ, prod (𝕜 := R) n (g i) (modeWord R g l) ∈
          lowSpan R g (i + 2 + listDeg spinDeg l) ℓ := by
      intro l
      induction l with
      | nil =>
        intro _ _ n
        by_cases hn : n < 0
        · exact creation_mem_low hi hn vac_mem_low
        · rw [modeWord_nil, prod_vac_nonneg n _ (by omega)]; exact zero_mem _
      | cons p l ihl =>
        intro hl hk n
        have hp := hl p List.mem_cons_self
        have hl' : ∀ q ∈ l, q.1 < ℓ := fun q hq => hl q (List.mem_cons_of_mem _ hq)
        by_cases hn : n < 0
        · exact creation_mem_low hi hn (modeWord_mem_low le_rfl hl)
        · rw [listSpin_cons] at hk ⊢
          rw [modeWord_cons, comm_formula]
          refine add_mem ?_ (finiteSum_mem _ fun t => Submodule.smul_mem _ _ ?_)
          · have h3 := creation_mem_low (R := R) (g := g) hp (n := -1 - (p.2 : ℤ)) (by omega)
              (ihl hl' (by omega) n)
            exact lowSpan_mono (by omega) le_rfl h3
          · have h3 := lowSpan_mono (R := R) (g := g) (le_refl (i + p.1 + 2))
              (by omega : i + p.1 + 1 ≤ ℓ) (hL i p.1 t (by omega))
            exact lowSpan_mono (by omega) le_rfl (span_acts_low ih' (by omega) h3
              (modeWord_mem_low (R := R) (g := g) (l := l) le_rfl hl') _)
    refine lowSpan_induction (p := fun x => prod (𝕜 := R) n (g i) x ∈ lowSpan R g (i + 2 + e) ℓ)
      ?_ ?_ ?_ ?_ hx
    · rw [map_zero]; exact zero_mem _
    · intro y z hy hz; rw [map_add]; exact add_mem hy hz
    · intro c y hy; rw [map_smul]; exact Submodule.smul_mem _ c hy
    · intro l hl hl'
      exact lowSpan_mono (by omega) le_rfl (key l hl' (by omega) n)

/-- Products of words of total spin at most `K + 4` are words. -/
theorem Level.prod_mem (hL : Level R g K) {a b : ℕ} (h1 : a + b ≤ K + 4) (h2 : a + b ≤ ℓ + 3)
    {x y : V} (hx : x ∈ lowSpan R g a ℓ) (hy : y ∈ lowSpan R g b ℓ) (n : ℤ) :
    prod (𝕜 := R) n x y ∈ lowSpan R g (a + b) ℓ :=
  span_acts_low (gen_acts_low hL (a + b) h1 h2) le_rfl hx hy n

/-- A nonnegative mode of `gᵢ` takes words of total spin at most `d` to words of total spin at most `i + d`. -/
theorem Level.letter_mem (hL : Level R g K) {i d : ℕ} (h1 : i + ℓ ≤ K + 1) (h2 : i + d ≤ K + 4)
    (h3 : d ≤ ℓ + 3) {x : V} (hx : x ∈ lowSpan R g d ℓ) (n : ℕ) :
    prod (𝕜 := R) (n : ℤ) (g i) x ∈ lowSpan R g (i + d) (i + ℓ) := by
  have key : ∀ l : List (ℕ × ℕ), (∀ p ∈ l, p.1 < ℓ) → listDeg spinDeg l ≤ d →
      prod (𝕜 := R) (n : ℤ) (g i) (modeWord R g l) ∈
        lowSpan R g (i + listDeg spinDeg l) (i + ℓ) := by
    intro l
    induction l with
    | nil =>
      intro _ _
      rw [modeWord_nil, prod_vac_nonneg _ _ (Int.natCast_nonneg n)]; exact zero_mem _
    | cons p l ihl =>
      intro hl hd
      have hp := hl p List.mem_cons_self
      have hl' : ∀ q ∈ l, q.1 < ℓ := fun q hq => hl q (List.mem_cons_of_mem _ hq)
      rw [listSpin_cons] at hd ⊢
      rw [modeWord_cons, comm_formula]
      refine add_mem ?_ (finiteSum_mem _ fun t => Submodule.smul_mem _ _ ?_)
      · have h4 := creation_mem_low (R := R) (g := g) (by omega : p.1 < i + ℓ)
          (n := -1 - (p.2 : ℤ)) (by omega) (ihl hl' (by omega))
        exact lowSpan_mono (by omega) le_rfl h4
      · have h4 := lowSpan_mono (R := R) (g := g) (le_refl (i + p.1 + 2))
          (by omega : i + p.1 + 1 ≤ i + ℓ) (hL i p.1 t (by omega))
        have h5 := lowSpan_mono (R := R) (g := g) (le_refl (listDeg spinDeg l))
          (by omega : ℓ ≤ i + ℓ) (modeWord_mem_low (R := R) (g := g) (l := l) le_rfl hl')
        exact lowSpan_mono (by omega) le_rfl (hL.prod_mem (by omega) (by omega) h4 h5 _)
  refine lowSpan_induction (p := fun x => prod (𝕜 := R) (n : ℤ) (g i) x ∈
    lowSpan R g (i + d) (i + ℓ)) ?_ ?_ ?_ ?_ hx
  · rw [map_zero]; exact zero_mem _
  · intro y z hy hz; rw [map_add]; exact add_mem hy hz
  · intro c y hy; rw [map_smul]; exact Submodule.smul_mem _ c hy
  · intro l hl hl'
    exact lowSpan_mono (by omega) le_rfl (key l hl' hl)

/-- The same with the factors exchanged. -/
theorem Level.word_letter_mem (hL : Level R g K) {j d : ℕ} (h1 : j + ℓ ≤ K + 1)
    (h2 : j + d ≤ K + 4) (h3 : d ≤ ℓ + 3) {x : V} (hx : x ∈ lowSpan R g d ℓ) (n : ℕ) :
    prod (𝕜 := R) (n : ℤ) x (g j) ∈ lowSpan R g (j + d) (j + ℓ) := by
  rw [skew_formula]
  refine finiteSum_mem _ fun s => Submodule.smul_mem _ _ (iter_T_mem_low ?_ s)
  have e : (n : ℤ) + s = ((n + s : ℕ) : ℤ) := by push_cast; rfl
  rw [e]
  exact hL.letter_mem h1 h2 h3 hx (n + s)

end Closure

end W1Infinity
