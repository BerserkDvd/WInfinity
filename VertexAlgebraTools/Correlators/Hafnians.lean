module

public import VertexAlgebraTools.DifferentialOperators.FirstOrderFactors
public import Mathlib.Data.Fintype.Perm

/-!
# Hafnians as sums over matchings

Let `c i j` be a symmetric matrix over a commutative ring, where the rows and columns belong to `n` points, and let `χ`
choose some of the points, those with `χ i = true`. The hafnian `haf c χ` is defined by expansion along the first of the
chosen points. It is compatible with homomorphisms of rings (`map_haf`).

* `haf_eq_sum`: **the hafnian is the sum over all divisions of the chosen points into pairs `{i, j}` of the products of
  the numbers `c i j` over the pairs.** Such a division, a matching, is given by the involution `σ` that exchanges the
  two points of every pair and does not move the other points. `matchings χ` is the set of these involutions, and
  `matchProd c σ` is the product of `c i (σ i)` over the points with `i < σ i`. If the number of the chosen points is
  odd, then there are no matchings, and the hafnian is zero.
* `haf_expand`, `sum_matchings_expand`: the expansions of the two sides along the first of the chosen points. They have
  the same form, so the theorem follows by induction on the number of these points.

*Source.* Hafnians and the Wick formula: J.-G. Luque and J.-Y. Thibon, *Pfaffian and hafnian identities in shuffle
algebras*, arXiv:math/0204026, section 2.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

variable {A : Type*} [CommRing A]

/-! ### Definition -/

/-- The hafnian of `c` over the points with `χ i = true`: the sum over all pairings of these points of the
products of `c i j` over the pairs `i < j`. It is expanded along the first point. -/
def haf : ∀ {n : ℕ}, (Fin n → Fin n → A) → (Fin n → Bool) → A
  | 0, _, _ => 1
  | n + 1, c, χ =>
    if χ 0 then ∑ j : Fin n, if χ j.succ then
        c 0 j.succ * haf (fun i k => c i.succ k.succ) (Function.update (Fin.tail χ) j false) else 0
    else haf (fun i k => c i.succ k.succ) (Fin.tail χ)

/-- The expansion along the first point, if it is one of the points. -/
theorem haf_succ_true {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → A) {χ : Fin (n + 1) → Bool}
    (h : χ 0 = true) : haf c χ = ∑ j : Fin n, if χ j.succ then
      c 0 j.succ * haf (fun i k => c i.succ k.succ) (Function.update (Fin.tail χ) j false) else 0 := by
  rw [haf, ite_eq_left h]

/-- If the first point is not one of the points, it can be left out. -/
theorem haf_succ_false {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → A) {χ : Fin (n + 1) → Bool}
    (h : χ 0 = false) : haf c χ = haf (fun i k => c i.succ k.succ) (Fin.tail χ) := by
  rw [haf, ite_eq_right (by rw [h]; exact Bool.false_ne_true)]

/-- The hafnian over the empty set of points is one. -/
theorem haf_of_false : ∀ {n : ℕ} (c : Fin n → Fin n → A) {χ : Fin n → Bool}, (∀ i, χ i = false) → haf c χ = 1
  | 0, _, _, _ => rfl
  | _ + 1, c, _, h => (haf_succ_false c (h 0)).trans (haf_of_false _ fun i => h i.succ)

/-- Hafnians are compatible with ring homomorphisms. -/
theorem map_haf {B : Type*} [CommRing B] (f : A →+* B) : ∀ {n : ℕ} (c : Fin n → Fin n → A)
    (χ : Fin n → Bool), f (haf c χ) = haf (fun i j => f (c i j)) χ
  | 0, _, _ => map_one f
  | n + 1, c, χ => by
    cases h : χ 0 with
    | true =>
      rw [haf_succ_true c h, haf_succ_true _ h, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split
      · rw [map_mul, map_haf f]
      · exact map_zero f
    | false => rw [haf_succ_false c h, haf_succ_false _ h, map_haf f]

/-! ### Expansion along the first occupied point -/

/-- Expansion of the hafnian along its first point. -/
theorem haf_expand : ∀ {n : ℕ} (c : Fin n → Fin n → A) (χ : Fin n → Bool) (a : Fin n),
    χ a = true → (∀ i < a, χ i = false) → haf c χ = ∑ j, if χ j = true ∧ j ≠ a then
      c a j * haf c (Function.update (Function.update χ a false) j false) else 0
  | 0, _, _, a, _, _ => a.elim0
  | n + 1, c, χ, a, ha, hmin => by
    rw [Fin.sum_univ_succ]
    induction a using Fin.cases with
    | zero =>
      rw [ite_eq_right fun h => h.2 rfl, zero_add, haf_succ_true c ha]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h0 : Function.update (Function.update χ 0 false) j.succ false 0 = false := by
        rw [Function.update_of_ne (Fin.succ_ne_zero j).symm, Function.update_self]
      have h1 : Fin.tail (Function.update (Function.update χ 0 false) j.succ false) =
          Function.update (Fin.tail χ) j false := by
        rw [Fin.tail_update_succ, Fin.tail_update_zero]
      rw [haf_succ_false c h0, h1]
      by_cases hj : χ j.succ = true
      · rw [ite_eq_left hj, ite_eq_left ⟨hj, Fin.succ_ne_zero j⟩]
      · rw [ite_eq_right hj, ite_eq_right fun h => hj h.1]
    | succ a =>
      have hχ0 : χ 0 = false := hmin 0 (Fin.succ_pos a)
      rw [ite_eq_right fun h => by rw [hχ0] at h; exact Bool.false_ne_true h.1, zero_add,
        haf_succ_false c hχ0, haf_expand (fun i k => c i.succ k.succ) (Fin.tail χ) a ha
          fun i hi => hmin i.succ (Fin.succ_lt_succ_iff.mpr hi)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h0 : Function.update (Function.update χ a.succ false) j.succ false 0 = false := by
        rw [Function.update_of_ne (Fin.succ_ne_zero j).symm,
          Function.update_of_ne (Fin.succ_ne_zero a).symm, hχ0]
      have h1 : Fin.tail (Function.update (Function.update χ a.succ false) j.succ false) =
          Function.update (Function.update (Fin.tail χ) a false) j false := by
        rw [Fin.tail_update_succ, Fin.tail_update_succ]
      have ht : Fin.tail χ j = χ j.succ := rfl
      rw [haf_succ_false c h0, h1, ht]
      by_cases hj : χ j.succ = true ∧ j ≠ a
      · rw [ite_eq_left hj, ite_eq_left ⟨hj.1, fun h => hj.2 (Fin.succ_injective _ h)⟩]
      · rw [ite_eq_right hj, ite_eq_right fun h => hj ⟨h.1, fun h' => h.2 (congrArg _ h')⟩]

/-! ### Matchings -/

variable {n : ℕ}

/-- The involutions that move exactly the points with `χ i = true`. -/
def matchings (χ : Fin n → Bool) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ => σ * σ = 1 ∧ movedPoints σ = χ

theorem mem_matchings {χ : Fin n → Bool} {σ : Equiv.Perm (Fin n)} :
    σ ∈ matchings χ ↔ (∀ i, σ (σ i) = i) ∧ ∀ i, (σ i ≠ i ↔ χ i = true) := by
  unfold matchings
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨-, h1, h2⟩
    refine ⟨fun i => by rw [← Equiv.Perm.mul_apply, h1]; rfl, fun i => ?_⟩
    rw [← h2, movedPoints, decide_eq_true_iff]
  · rintro ⟨h1, h2⟩
    refine ⟨Finset.mem_univ _, Equiv.ext h1, funext fun i => ?_⟩
    rw [movedPoints]
    cases hχ : χ i with
    | true => rw [decide_eq_true_iff]; exact (h2 i).mpr hχ
    | false => rw [decide_eq_false_iff_not]; exact fun h => Bool.false_ne_true (hχ ▸ (h2 i).mp h)

/-- The product over the pairs of a matching. -/
def matchProd (c : Fin n → Fin n → A) (σ : Equiv.Perm (Fin n)) : A :=
  ∏ i, if i < σ i then c i (σ i) else 1

/-- Removing a pair from a matching. -/
theorem swap_mul_mem {χ : Fin n → Bool} {a j : Fin n} (haj : j ≠ a) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ matchings χ) (hj : σ a = j) :
    Equiv.swap a j * σ ∈ matchings (Function.update (Function.update χ a false) j false) := by
  obtain ⟨h1, h2⟩ := mem_matchings.mp hσ
  have hj' : σ j = a := by rw [← hj, h1]
  have hne : ∀ i, i ≠ a → i ≠ j → (Equiv.swap a j * σ) i = σ i := fun i hi hi' => by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
    · exact fun h => hi' (σ.injective (h.trans hj'.symm))
    · exact fun h => hi (σ.injective (h.trans hj.symm))
  have ha : (Equiv.swap a j * σ) a = a := by rw [Equiv.Perm.mul_apply, hj, Equiv.swap_apply_right]
  have hjj : (Equiv.swap a j * σ) j = j := by
    rw [Equiv.Perm.mul_apply, hj', Equiv.swap_apply_left]
  refine mem_matchings.mpr ⟨fun i => ?_, fun i => ?_⟩
  · by_cases hi : i = a
    · rw [hi, ha, ha]
    · by_cases hi' : i = j
      · rw [hi', hjj, hjj]
      · have e1 : σ i ≠ a := fun h => hi' (σ.injective (h.trans hj'.symm))
        have e2 : σ i ≠ j := fun h => hi (σ.injective (h.trans hj.symm))
        rw [hne i hi hi', hne _ e1 e2, h1]
  · by_cases hi' : i = j
    · subst hi'
      rw [hjj, Function.update_self]
      exact ⟨fun h => absurd rfl h, fun h => absurd h Bool.false_ne_true⟩
    · rw [Function.update_of_ne hi']
      by_cases hi : i = a
      · subst hi
        rw [ha, Function.update_self]
        exact ⟨fun h => absurd rfl h, fun h => absurd h Bool.false_ne_true⟩
      · rw [Function.update_of_ne hi, hne i hi hi']
        exact h2 i

/-- Adding a pair to a matching. -/
theorem swap_mul_mem' {χ : Fin n → Bool} {a j : Fin n} (haj : j ≠ a) (ha : χ a = true)
    (hj : χ j = true) {τ : Equiv.Perm (Fin n)}
    (hτ : τ ∈ matchings (Function.update (Function.update χ a false) j false)) :
    Equiv.swap a j * τ ∈ matchings χ ∧ (Equiv.swap a j * τ) a = j := by
  obtain ⟨h1, h2⟩ := mem_matchings.mp hτ
  have ta : τ a = a := by
    by_contra h
    have h3 := (h2 a).mp h
    rw [Function.update_of_ne haj.symm, Function.update_self] at h3
    exact Bool.false_ne_true h3
  have tj : τ j = j := by
    by_contra h
    have h3 := (h2 j).mp h
    rw [Function.update_self] at h3
    exact Bool.false_ne_true h3
  have ea : (Equiv.swap a j * τ) a = j := by rw [Equiv.Perm.mul_apply, ta, Equiv.swap_apply_left]
  have ej : (Equiv.swap a j * τ) j = a := by rw [Equiv.Perm.mul_apply, tj, Equiv.swap_apply_right]
  have hne : ∀ i, i ≠ a → i ≠ j → (Equiv.swap a j * τ) i = τ i := fun i hi hi' => by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
    · exact fun h => hi (τ.injective (h.trans ta.symm))
    · exact fun h => hi' (τ.injective (h.trans tj.symm))
  refine ⟨mem_matchings.mpr ⟨fun i => ?_, fun i => ?_⟩, ea⟩
  · by_cases hi : i = a
    · rw [hi, ea, ej]
    · by_cases hi' : i = j
      · rw [hi', ej, ea]
      · have e1 : τ i ≠ a := fun h => hi (τ.injective (h.trans ta.symm))
        have e2 : τ i ≠ j := fun h => hi' (τ.injective (h.trans tj.symm))
        rw [hne i hi hi', hne _ e1 e2, h1]
  · by_cases hi : i = a
    · rw [hi, ea]; exact ⟨fun _ => ha, fun _ => haj⟩
    · by_cases hi' : i = j
      · rw [hi', ej]; exact ⟨fun _ => hj, fun _ => haj.symm⟩
      · rw [hne i hi hi', h2 i, Function.update_of_ne hi', Function.update_of_ne hi]

/-- The product over the pairs after removing a pair, for symmetric `c`. -/
theorem matchProd_swap {c : Fin n → Fin n → A} (hc : ∀ i j, c i j = c j i) {a j : Fin n} (haj : j ≠ a)
    {σ : Equiv.Perm (Fin n)} (h1 : ∀ i, σ (σ i) = i) (hj : σ a = j) :
    matchProd c σ = c a j * matchProd c (Equiv.swap a j * σ) := by
  have hj' : σ j = a := by rw [← hj, h1]
  have hne : ∀ i, i ≠ a → i ≠ j → (Equiv.swap a j * σ) i = σ i := fun i hi hi' => by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
    · exact fun h => hi' (σ.injective (h.trans hj'.symm))
    · exact fun h => hi (σ.injective (h.trans hj.symm))
  have ha : (Equiv.swap a j * σ) a = a := by rw [Equiv.Perm.mul_apply, hj, Equiv.swap_apply_right]
  have hjj : (Equiv.swap a j * σ) j = j := by
    rw [Equiv.Perm.mul_apply, hj', Equiv.swap_apply_left]
  have hmem : j ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨haj, Finset.mem_univ j⟩
  unfold matchProd
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), ← Finset.mul_prod_erase _ _ hmem,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a), ← Finset.mul_prod_erase _ _ hmem, ha,
    hjj, ite_eq_right (lt_irrefl a), ite_eq_right (lt_irrefl j), hj, hj', one_mul, one_mul]
  have e : ∏ i ∈ (Finset.univ.erase a).erase j, (if i < (Equiv.swap a j * σ) i then
      c i ((Equiv.swap a j * σ) i) else 1) =
      ∏ i ∈ (Finset.univ.erase a).erase j, if i < σ i then c i (σ i) else 1 := by
    refine Finset.prod_congr rfl fun i hi => ?_
    obtain ⟨hi', hi⟩ := Finset.mem_erase.mp hi
    rw [hne i (Finset.mem_erase.mp hi).1 hi']
  rw [e, ← mul_assoc]
  congr 1
  rcases lt_or_gt_of_ne haj with h | h
  · rw [ite_eq_right (not_lt.mpr h.le), ite_eq_left h, one_mul, hc]
  · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h.le), mul_one]

/-- Expansion of the sum over matchings along an occupied point, for symmetric `c`. -/
theorem sum_matchings_expand {c : Fin n → Fin n → A} (hc : ∀ i j, c i j = c j i) {χ : Fin n → Bool}
    {a : Fin n} (ha : χ a = true) : ∑ σ ∈ matchings χ, matchProd c σ =
      ∑ j, if χ j = true ∧ j ≠ a then c a j *
        ∑ τ ∈ matchings (Function.update (Function.update χ a false) j false), matchProd c τ else 0 := by
  rw [← Finset.sum_fiberwise (matchings χ) (fun σ => σ a)]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : χ j = true ∧ j ≠ a
  · rw [ite_eq_left hj, Finset.mul_sum]
    refine Finset.sum_bij' (fun σ _ => Equiv.swap a j * σ) (fun τ _ => Equiv.swap a j * τ)
      (fun σ hσ => ?_) (fun τ hτ => ?_) (fun σ _ => ?_) (fun τ _ => ?_) fun σ hσ => ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hσ
      exact swap_mul_mem hj.2 h1 h2
    · exact Finset.mem_filter.mpr (swap_mul_mem' hj.2 ha hj.1 hτ)
    · rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
    · rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hσ
      exact matchProd_swap hc hj.2 (mem_matchings.mp h1).1 h2
  · rw [ite_eq_right hj]
    refine Finset.sum_eq_zero fun σ hσ => ?_
    exfalso
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hσ
    obtain ⟨h3, h4⟩ := mem_matchings.mp h1
    have hja : j ≠ a := fun h => (h4 a).mpr ha (h2.trans h)
    refine hj ⟨(h4 j).mp fun h => hja ?_, hja⟩
    rw [← h, ← h2, h3]

/-- **The hafnian of a symmetric matrix is the sum over all matchings** of the products over the pairs. -/
theorem haf_eq_sum {c : Fin n → Fin n → A} (hc : ∀ i j, c i j = c j i) (χ : Fin n → Bool) :
    haf c χ = ∑ σ ∈ matchings χ, matchProd c σ := by
  obtain ⟨m, hm⟩ : ∃ m, (Finset.univ.filter fun i => χ i = true).card = m := ⟨_, rfl⟩
  induction m using Nat.strong_induction_on generalizing χ with
  | _ m ih =>
    by_cases h : ∀ i, χ i = false
    · rw [haf_of_false c h]
      have e : matchings χ = {1} := by
        ext σ
        rw [mem_matchings, Finset.mem_singleton]
        constructor
        · rintro ⟨-, h2⟩
          refine Equiv.ext fun i => ?_
          by_contra h3
          exact Bool.false_ne_true ((h i).symm.trans ((h2 i).mp h3))
        · rintro rfl
          exact ⟨fun _ => rfl, fun i => ⟨fun h3 => absurd rfl h3, fun h3 => absurd
            ((h i).symm.trans h3) Bool.false_ne_true⟩⟩
      rw [e, Finset.sum_singleton, matchProd]
      exact (Finset.prod_eq_one fun i _ => ite_eq_right (lt_irrefl i)).symm
    · push Not at h
      have hne : (Finset.univ.filter fun i => χ i = true).Nonempty := by
        obtain ⟨i, hi⟩ := h
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simpa using hi⟩⟩
      let a := (Finset.univ.filter fun i => χ i = true).min' hne
      have ha : χ a = true := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
      have hmin : ∀ i < a, χ i = false := fun i hi => by
        by_contra h3
        have h4 := Finset.min'_le (Finset.univ.filter fun i => χ i = true) i
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simpa using h3⟩)
        exact absurd hi (not_lt.mpr h4)
      rw [haf_expand c χ a ha hmin, sum_matchings_expand hc ha]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : χ j = true ∧ j ≠ a
      · rw [ite_eq_left hj, ite_eq_left hj]
        congr 1
        refine ih _ ?_ _ rfl
        rw [← hm]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi => ?_, fun h3 => ?_⟩)
        · have h4 := (Finset.mem_filter.mp hi).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
          by_cases hij : i = j
          · rw [hij]; exact hj.1
          · rw [Function.update_of_ne hij] at h4
            by_cases hia : i = a
            · rw [hia]; exact ha
            · rwa [Function.update_of_ne hia] at h4
        · have h4 : j ∈ Finset.univ.filter fun i =>
              Function.update (Function.update χ a false) j false i = true :=
            h3 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.1⟩
          have h5 := (Finset.mem_filter.mp h4).2
          rw [Function.update_self] at h5
          exact Bool.false_ne_true h5
      · rw [ite_eq_right hj, ite_eq_right hj]

end VertexAlgebraTools
