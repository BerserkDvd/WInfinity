module

public import W1Infinity.Correlators.Wick

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Powers of the Miura operator of one boson

The vacuum expectation value of `n` Miura operators `p j(xᵢ) - q ∂ᵢ` of one boson `j` of level `-1/p` is the operator

`D = ∑ ∏_{(i,j)} (-p)/(xᵢ - xⱼ)² ∏ₖ (-q ∂ₖ)`,

summed over the sets of disjoint pairs `(i,j)`, with `k` running over the unpaired points. A family `G` of functions
indexed by `s ∈ ℕⁿ` stands for the pseudo-differential operator `∑ₛ Gₛ ∏ᵢ (-q ∂ᵢ)^{λ - sᵢ}`. Composition with
`D` on the left acts on the families by `wickOp`. This action is unipotent, so that `D^λ` makes sense for every
`λ` in a `ℚ`-algebra: its coefficients are `wickPow λ`, polynomials in `λ`.

Apart from `wickPow`, everything is defined over an arbitrary commutative ring with additive maps `∂ᵢ` and elements
`c i j`, which stand for the partial derivatives and for `1/(xᵢ - xⱼ)²`. No division by `q` is needed.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.Algebra hiding invFact

variable {A : Type*} [CommRing A] {n : ℕ}

/-! ### Elementary steps -/

/-- Lowering the `i`-th index. -/
def lowerAt (i : Fin n) : ((Fin n → ℕ) → A) →+ ((Fin n → ℕ) → A) where
  toFun G s := if s i = 0 then 0 else G (Function.update s i (s i - 1))
  map_zero' := by funext s; exact ite_self _
  map_add' G H := by
    funext s
    by_cases h : s i = 0 <;> simp [h]

theorem lowerAt_apply (i : Fin n) (G : (Fin n → ℕ) → A) (s : Fin n → ℕ) :
    lowerAt i G s = if s i = 0 then 0 else G (Function.update s i (s i - 1)) := rfl

/-- Composition with `-q ∂ᵢ`. -/
def derivAt (der : Fin n → A →+ A) (q : A) (i : Fin n) :
    ((Fin n → ℕ) → A) →+ ((Fin n → ℕ) → A) where
  toFun G s := G s - q * der i (lowerAt i G s)
  map_zero' := by
    funext s
    change (0 : A) - q * der i (lowerAt i 0 s) = 0
    rw [map_zero, Pi.zero_apply, map_zero, mul_zero, sub_zero]
  map_add' G H := by
    funext s
    change G s + H s - q * der i (lowerAt i (G + H) s) =
      (G s - q * der i (lowerAt i G s)) + (H s - q * der i (lowerAt i H s))
    rw [map_add, Pi.add_apply, map_add]; ring

theorem derivAt_apply (der : Fin n → A →+ A) (q : A) (i : Fin n) (G : (Fin n → ℕ) → A)
    (s : Fin n → ℕ) : derivAt der q i G s = G s - q * der i (lowerAt i G s) := rfl

/-- The step at the point `i`: the point is paired (`true`) or carries a derivative (`false`). -/
def stepAt (der : Fin n → A →+ A) (q : A) (χ : Fin n → Bool) (i : Fin n) :
    ((Fin n → ℕ) → A) →+ ((Fin n → ℕ) → A) := if χ i then lowerAt i else derivAt der q i

/-- The steps at all points of a list. -/
def steps (der : Fin n → A →+ A) (q : A) (χ : Fin n → Bool) :
    List (Fin n) → ((Fin n → ℕ) → A) →+ ((Fin n → ℕ) → A)
  | [] => AddMonoidHom.id _
  | i :: l => (stepAt der q χ i).comp (steps der q χ l)

theorem steps_cons (der : Fin n → A →+ A) (q : A) (χ : Fin n → Bool) (i : Fin n) (l : List (Fin n))
    (G : (Fin n → ℕ) → A) : steps der q χ (i :: l) G = stepAt der q χ i (steps der q χ l G) := rfl

/-- **Composition with the Miura operator of one boson**: the sum over all sets of paired points of the
hafnian of `-p/(xᵢ - xⱼ)²` over the paired points times the derivatives `-q ∂ₖ` at the others. -/
def wickOp (der : Fin n → A →+ A) (c : Fin n → Fin n → A) (p q : A) :
    ((Fin n → ℕ) → A) →+ ((Fin n → ℕ) → A) where
  toFun G s := ∑ χ : Fin n → Bool, haf (fun i j => -p * c i j) χ * steps der q χ (List.finRange n) G s
  map_zero' := by
    funext s
    refine Finset.sum_eq_zero fun χ _ => ?_
    rw [map_zero, Pi.zero_apply, mul_zero]
  map_add' G H := by
    funext s
    simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem wickOp_apply (der : Fin n → A →+ A) (c : Fin n → Fin n → A) (p q : A) (G : (Fin n → ℕ) → A)
    (s : Fin n → ℕ) : wickOp der c p q G s =
      ∑ χ : Fin n → Bool, haf (fun i j => -p * c i j) χ * steps der q χ (List.finRange n) G s := rfl

/-! ### Unipotence -/

/-- `G` vanishes below total index `m`. -/
def VanishBelow (m : ℕ) (G : (Fin n → ℕ) → A) : Prop := ∀ s, ∑ i, s i < m → G s = 0

theorem VanishBelow.mono {m m' : ℕ} (h : m' ≤ m) {G : (Fin n → ℕ) → A} (hG : VanishBelow m G) :
    VanishBelow m' G := fun s hs => hG s (hs.trans_le h)

theorem sum_update (s : Fin n → ℕ) (i : Fin n) (h : s i ≠ 0) :
    ∑ j, Function.update s i (s i - 1) j + 1 = ∑ j, s j := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
  omega

theorem VanishBelow.lowerAt {m : ℕ} {G : (Fin n → ℕ) → A} (hG : VanishBelow m G) (i : Fin n) :
    VanishBelow (m + 1) (lowerAt i G) := fun s hs => by
  rw [lowerAt_apply]
  split
  · rfl
  · rename_i h
    have h1 := sum_update s i h
    exact hG _ (by omega)

/-- A derivative does not change the lowest part. -/
theorem VanishBelow.derivAt_eq {m : ℕ} {G : (Fin n → ℕ) → A} (hG : VanishBelow m G)
    (der : Fin n → A →+ A) (q : A) (i : Fin n) {s : Fin n → ℕ} (hs : ∑ i, s i < m + 1) :
    derivAt der q i G s = G s := by
  rw [derivAt_apply, hG.lowerAt i s hs, map_zero, mul_zero, sub_zero]

theorem VanishBelow.stepAt {m : ℕ} {G : (Fin n → ℕ) → A} (hG : VanishBelow m G)
    (der : Fin n → A →+ A) (q : A) (χ : Fin n → Bool) (i : Fin n) :
    VanishBelow m (stepAt der q χ i G) := by
  unfold W1Infinity.stepAt
  split
  · exact (hG.lowerAt i).mono (Nat.le_succ m)
  · intro s hs
    rw [hG.derivAt_eq der q i (by omega), hG s hs]

theorem VanishBelow.steps {m : ℕ} {G : (Fin n → ℕ) → A} (hG : VanishBelow m G)
    (der : Fin n → A →+ A) (q : A) (χ : Fin n → Bool) :
    ∀ l : List (Fin n), VanishBelow m (steps der q χ l G)
  | [] => hG
  | i :: l => (hG.steps der q χ l).stepAt der q χ i

/-- If a point is paired, the order drops. -/
theorem VanishBelow.steps_of_true {m : ℕ} {G : (Fin n → ℕ) → A} (hG : VanishBelow m G)
    (der : Fin n → A →+ A) (q : A) {χ : Fin n → Bool} {i : Fin n} (hi : χ i = true) :
    ∀ l : List (Fin n), i ∈ l → VanishBelow (m + 1) (W1Infinity.steps der q χ l G)
  | [], h => absurd h List.not_mem_nil
  | j :: l, h => by
    rw [steps_cons]
    rcases List.mem_cons.mp h with rfl | h
    · unfold W1Infinity.stepAt
      rw [ite_eq_left hi]
      exact (hG.steps der q χ l).lowerAt i
    · exact (hG.steps_of_true der q hi l h).stepAt der q χ j

theorem VanishBelow.steps_false {m : ℕ} {G : (Fin n → ℕ) → A} (hG : VanishBelow m G)
    (der : Fin n → A →+ A) (q : A) {s : Fin n → ℕ} (hs : ∑ i, s i < m + 1) :
    ∀ l : List (Fin n), W1Infinity.steps der q (fun _ => false) l G s = G s
  | [] => rfl
  | j :: l => by
    rw [steps_cons]
    unfold W1Infinity.stepAt
    rw [ite_eq_right Bool.false_ne_true, (hG.steps der q _ l).derivAt_eq der q j hs,
      hG.steps_false der q hs l]

theorem haf_false : ∀ {n : ℕ} (c : Fin n → Fin n → A), haf c (fun _ => false) = 1
  | 0, _ => rfl
  | _ + 1, c => (haf_succ_false c rfl).trans (haf_false _)

/-- The operator `wickOp - 1` raises the lowest total index. -/
theorem VanishBelow.wickOp_sub {m : ℕ} {G : (Fin n → ℕ) → A} (hG : VanishBelow m G)
    (der : Fin n → A →+ A) (c : Fin n → Fin n → A) (p q : A) :
    VanishBelow (m + 1) (wickOp der c p q G - G) := fun s hs => by
  rw [Pi.sub_apply, wickOp_apply, Finset.sum_eq_single (fun _ => false), haf_false, one_mul,
    hG.steps_false der q hs, sub_self]
  · intro χ _ hχ
    obtain ⟨i, hi⟩ : ∃ i, χ i = true := by
      by_contra hne
      push Not at hne
      exact hχ (funext fun i => Bool.eq_false_iff.mpr (hne i))
    rw [hG.steps_of_true der q hi _ (List.mem_finRange i) s hs, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Powers -/

/-- The family of the operator `1`. -/
def unitFam : (Fin n → ℕ) → A := fun s => if s = 0 then 1 else 0

/-- The `k`-th power of `wickOp - 1`, applied to the unit family. -/
def nilPow (der : Fin n → A →+ A) (c : Fin n → Fin n → A) (p q : A) : ℕ → (Fin n → ℕ) → A
  | 0 => unitFam
  | k + 1 => wickOp der c p q (nilPow der c p q k) - nilPow der c p q k

theorem nilPow_vanish (der : Fin n → A →+ A) (c : Fin n → Fin n → A) (p q : A) :
    ∀ k : ℕ, VanishBelow k (nilPow der c p q k)
  | 0 => fun _ hs => absurd hs (Nat.not_lt_zero _)
  | k + 1 => (nilPow_vanish der c p q k).wickOp_sub der c p q

/-- The `N`-fold composition of the Miura operator of one boson. -/
def wickIter (der : Fin n → A →+ A) (c : Fin n → Fin n → A) (p q : A) : ℕ → (Fin n → ℕ) → A
  | 0 => unitFam
  | N + 1 => wickOp der c p q (wickIter der c p q N)

/-- The binomial expansion of the `N`-fold composition. -/
theorem wickIter_eq (der : Fin n → A →+ A) (c : Fin n → Fin n → A) (p q : A) (N : ℕ) :
    wickIter der c p q N = ∑ k ∈ Finset.range (N + 1), (N.choose k) • nilPow der c p q k := by
  induction N with
  | zero => simp [wickIter, nilPow]
  | succ N ih =>
    have h : ∀ k, wickOp der c p q (nilPow der c p q k) =
        nilPow der c p q (k + 1) + nilPow der c p q k := fun k => by
      rw [nilPow, sub_add_cancel]
    have h0 : ∑ k ∈ Finset.range (N + 1), N.choose k • nilPow der c p q k =
        ∑ k ∈ Finset.range N, N.choose (k + 1) • nilPow der c p q (k + 1) + nilPow der c p q 0 := by
      rw [Finset.sum_range_succ', Nat.choose_zero_right, one_smul]
    have h1 : ∑ k ∈ Finset.range (N + 1), N.choose (k + 1) • nilPow der c p q (k + 1) =
        ∑ k ∈ Finset.range N, N.choose (k + 1) • nilPow der c p q (k + 1) := by
      rw [Finset.sum_range_succ, Nat.choose_succ_self, zero_smul, add_zero]
    have h2 : ∑ k ∈ Finset.range (N + 1 + 1), (N + 1).choose k • nilPow der c p q k =
        ∑ k ∈ Finset.range (N + 1), N.choose k • nilPow der c p q (k + 1) +
          ∑ k ∈ Finset.range (N + 1), N.choose (k + 1) • nilPow der c p q (k + 1) +
            nilPow der c p q 0 := by
      rw [Finset.sum_range_succ', Nat.choose_zero_right, one_smul, ← Finset.sum_add_distrib]
      simp only [Nat.choose_succ_succ, add_smul]
    rw [h2, h1, add_assoc, ← h0, ← Finset.sum_add_distrib, wickIter, ih, map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_nsmul, h, smul_add]

/-- **The `λ`-th power of the Miura operator of one boson**, for every element `λ` of the base ring: the
binomial series of `(1 + (wickOp - 1))^λ`, which is a finite sum for each coefficient. -/
def wickPow {R : Type*} [CommRing R] [Algebra ℚ R] (f : R →+* A) (der : Fin n → A →+ A)
    (c : Fin n → Fin n → A) (p q : A) (lam : R) (s : Fin n → ℕ) : A :=
  ∑ k ∈ Finset.range (∑ i, s i + 1), f (genChoose lam k) * nilPow der c p q k s

/-- For natural numbers the power is the iterated composition. -/
theorem wickPow_natCast {R : Type*} [CommRing R] [Algebra ℚ R] (f : R →+* A) (der : Fin n → A →+ A)
    (c : Fin n → Fin n → A) (p q : A) (N : ℕ) :
    wickPow f der c p q (N : R) = wickIter der c p q N := by
  funext s
  rw [wickIter_eq, Finset.sum_apply]
  unfold wickPow
  have h1 : ∀ k, f (genChoose (N : R) k) * nilPow der c p q k s = (N.choose k • nilPow der c p q k) s :=
    fun k => by rw [genChoose_natCast, map_natCast, Pi.smul_apply, nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun k _ => h1 k]
  -- both sums can be extended to a common range
  have h2 : ∀ k, k ∉ Finset.range (N + 1) → (N.choose k • nilPow der c p q k) s = 0 := fun k hk => by
    rw [Nat.choose_eq_zero_of_lt (by simpa using hk), zero_smul, Pi.zero_apply]
  have h3 : ∀ k, k ∉ Finset.range (∑ i, s i + 1) → (N.choose k • nilPow der c p q k) s = 0 :=
    fun k hk => by
      rw [Pi.smul_apply, nilPow_vanish der c p q k s (by simpa using hk), smul_zero]
  classical
  rw [Finset.sum_subset (Finset.subset_union_left (s₂ := Finset.range (N + 1))) fun k _ hk => h3 k hk,
    ← Finset.sum_subset (Finset.subset_union_right (s₁ := Finset.range (∑ i, s i + 1)))
      fun k _ hk => h2 k hk]

/-! ### Functoriality -/

section Map

variable {B : Type*} [CommRing B] (f : A →+* B) {der : Fin n → A →+ A} {der' : Fin n → B →+ B}
  (hder : ∀ i a, f (der i a) = der' i (f a))

theorem map_lowerAt (i : Fin n) (G : (Fin n → ℕ) → A) (s : Fin n → ℕ) :
    f (lowerAt i G s) = lowerAt i (fun s => f (G s)) s := by
  rw [lowerAt_apply, lowerAt_apply]
  split
  · exact map_zero f
  · rfl

include hder in
theorem map_steps (q : A) (χ : Fin n → Bool) (G : (Fin n → ℕ) → A) : ∀ (l : List (Fin n)) (s : Fin n → ℕ),
    f (steps der q χ l G s) = steps der' (f q) χ l (fun s => f (G s)) s
  | [], _ => rfl
  | i :: l, s => by
    have ih : (fun s => f (steps der q χ l G s)) = steps der' (f q) χ l fun s => f (G s) :=
      funext (map_steps q χ G l)
    rw [steps_cons, steps_cons, ← ih]
    unfold stepAt
    split
    · exact map_lowerAt f i _ s
    · rw [derivAt_apply, derivAt_apply, map_sub, map_mul, hder, map_lowerAt]

include hder in
theorem map_wickOp (c : Fin n → Fin n → A) (p q : A) (G : (Fin n → ℕ) → A) (s : Fin n → ℕ) :
    f (wickOp der c p q G s) =
      wickOp der' (fun i j => f (c i j)) (f p) (f q) (fun s => f (G s)) s := by
  rw [wickOp_apply, wickOp_apply, map_sum]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [map_mul, map_haf, map_steps f hder]
  simp only [map_mul, map_neg]

include hder in
theorem map_nilPow (c : Fin n → Fin n → A) (p q : A) : ∀ (k : ℕ) (s : Fin n → ℕ),
    f (nilPow der c p q k s) = nilPow der' (fun i j => f (c i j)) (f p) (f q) k s
  | 0, s => by
    change f (if s = 0 then 1 else 0) = if s = 0 then 1 else 0
    split
    · exact map_one f
    · exact map_zero f
  | k + 1, s => by
    have ih : (fun s => f (nilPow der c p q k s)) = nilPow der' (fun i j => f (c i j)) (f p) (f q) k :=
      funext (map_nilPow c p q k)
    change f (wickOp der c p q (nilPow der c p q k) s - nilPow der c p q k s) = _
    rw [map_sub, map_wickOp f hder, ih, map_nilPow c p q k s]
    rfl

include hder in
/-- The powers are compatible with ring homomorphisms. -/
theorem map_wickPow {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (g : R →+* S)
    (a : R →+* A) (b : S →+* B) (hab : ∀ r, f (a r) = b (g r)) (c : Fin n → Fin n → A) (p q : A)
    (lam : R) (s : Fin n → ℕ) : f (wickPow a der c p q lam s) =
      wickPow b der' (fun i j => f (c i j)) (f p) (f q) (g lam) s := by
  unfold wickPow
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_nilPow f hder, hab, map_genChoose]

end Map

end W1Infinity
