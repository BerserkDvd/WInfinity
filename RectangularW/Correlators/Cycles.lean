module

public import VertexAlgebraTools.Algebra.ConstantMatrices
public import Mathlib.GroupTheory.Perm.Cycle.Factors

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Sums over permutations with weights for the cycles

Let `P` be a finite set of points, and let every point `i` carry two indices `aᵢ`, `bᵢ` in a set `I`. Let `q(i, j)` be
elements of a commutative ring with `q(j, i) = -q(i, j)`. In the applications `q(i, j) = 1/(xⱼ - xᵢ)`. For three
parameters `κ, η, τ` a cycle `c` of length `ℓ ≥ 3` has the weight

`w(c) = -κ η^(ℓ-2) ∏_{i ∈ c} δ(aᵢ, b_{c(i)}) q(i, c(i))`,

and the transposition of `i` and `j` has the weight

`w(i j) = (κ δ(aᵢ, bⱼ) δ(aⱼ, bᵢ) + τ δ(aᵢ, bᵢ) δ(aⱼ, bⱼ)) q(i, j)²`

(`cycleWeight`, `cycleWeight_swap`). The weight of a permutation is the product of the weights of its cycles of length
at least two (`permWeight`), and `cycleSum S` is the sum of the weights of all permutations that move exactly the points
of `S`.

The main result `cycleSum_expand` expands this sum along a point `o ∈ S`. If

`q(k, o) q(o, l) = (q(k, o) - q(l, o)) q(k, l)`

for different points `k, l, o`, then `cycleSum S` is the sum over the points `j ≠ o` in `S` of

* `w(o j)` times the sum for `S` without `o` and `j`, and
* `η q(j, o)` times the difference of two sums for `S` without `o`: in the first one `aⱼ` is replaced by `a_o`, with the
  factor `δ(aⱼ, b_o)`, and in the second one `bⱼ` is replaced by `b_o`, with the factor `δ(a_o, bⱼ)`.

These are the terms with double and with simple poles in the Ward identity for the currents of `𝔤𝔩(I)`.

*Proof.* A permutation `σ` that moves `o` is `(o j) ρ`, where `j = σ(o)` and where `ρ` fixes `o`. If `ρ` fixes `j`, then
`(o j)` is a cycle of `σ`. This gives the first terms. If not, then `σ` arises from `ρ` by insertion of the point `o`
before `j` into the cycle of `j`. For one cycle the sum over all places for the insertion is computed with the identity
for `q` (`sum_cycleWeight_insert`). The case of several cycles follows, because the weight is a product
(`sum_permWeight_insert`).

If `I` has only one element, the terms with simple poles cancel, and `cycleSum S` is the sum over all complete
pairings of the points of `S` (`cycleSum_expand_of_subsingleton`; `cycleSum_eq_haf` in
`RectangularW.Correlators.RankOneFormula`).
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools Equiv Equiv.Perm

variable {A : Type*} [CommRing A] {P I : Type*} [Fintype P] [DecidableEq P] [DecidableEq I]

/-! ### The weights -/

/-- **The weight of a cycle** `c` of length `ℓ ≥ 2`: the product `-κ η^(ℓ-2) ∏_{i ∈ c} δ(aᵢ, b_{c(i)}) q(i, c(i))`, and
for `ℓ = 2` in addition the term `-τ ∏_{i ∈ c} δ(aᵢ, bᵢ) q(i, c(i))`. -/
def cycleWeight (κ η τ : A) (q : P → P → A) (a b : P → I) (c : Perm P) : A :=
  -(κ * η ^ (c.support.card - 2) * ∏ i ∈ c.support, dl A (a i) (b (c i)) * q i (c i)) -
    if c.support.card = 2 then τ * ∏ i ∈ c.support, dl A (a i) (b i) * q i (c i) else 0

/-- **The weight of a permutation**: the product of the weights of its cycles of length at least two. -/
def permWeight (κ η τ : A) (q : P → P → A) (a b : P → I) (σ : Perm P) : A :=
  ∏ c ∈ σ.cycleFactorsFinset, cycleWeight κ η τ q a b c

variable (κ η τ : A) (q : P → P → A) (a b : P → I)

/-- If `q(j, i) = -q(i, j)`, the weight of a transposition of `i` and `j` is
`(κ δ(aᵢ, bⱼ) δ(aⱼ, bᵢ) + τ δ(aᵢ, bᵢ) δ(aⱼ, bⱼ)) q(i, j)²`. -/
theorem cycleWeight_swap (hq : ∀ i j, q j i = -q i j) {i j : P} (h : i ≠ j) : cycleWeight κ η τ q a b (swap i j) =
    (κ * (dl A (a i) (b j) * dl A (a j) (b i)) + τ * (dl A (a i) (b i) * dl A (a j) (b j))) * (q i j * q i j) := by
  rw [cycleWeight, card_support_swap h, ite_eq_left rfl, support_swap h, Finset.prod_pair h, Finset.prod_pair h,
    swap_apply_left, swap_apply_right, hq i j]
  ring

/-- The weight of the identity is one. -/
@[simp] theorem permWeight_one : permWeight κ η τ q a b 1 = 1 := by
  rw [permWeight, cycleFactorsFinset_one, Finset.prod_empty]

/-- The weight of a permutation with only one cycle of length at least two is the weight of this cycle. -/
theorem permWeight_of_isCycle {c : Perm P} (hc : c.IsCycle) :
    permWeight κ η τ q a b c = cycleWeight κ η τ q a b c := by
  rw [permWeight, hc.cycleFactorsFinset_eq_singleton, Finset.prod_singleton]

/-- The weight of a product of disjoint permutations is the product of the weights. -/
theorem permWeight_mul {σ ρ : Perm P} (h : σ.Disjoint ρ) :
    permWeight κ η τ q a b (σ * ρ) = permWeight κ η τ q a b σ * permWeight κ η τ q a b ρ := by
  rw [permWeight, h.cycleFactorsFinset_mul_eq_union, Finset.prod_union h.disjoint_cycleFactorsFinset]; rfl

variable {a b} in
/-- The weight depends only on the indices of the points that are moved. -/
theorem permWeight_congr {a' b' : P → I} {σ : Perm P} (ha : ∀ i ∈ σ.support, a i = a' i)
    (hb : ∀ i ∈ σ.support, b i = b' i) : permWeight κ η τ q a b σ = permWeight κ η τ q a' b' σ := by
  refine Finset.prod_congr rfl fun c hc => ?_
  have hs := mem_cycleFactorsFinset_support_le hc
  have h1 : ∀ i ∈ c.support, dl A (a i) (b (c i)) * q i (c i) = dl A (a' i) (b' (c i)) * q i (c i) := fun i hi => by
    rw [ha i (hs hi), hb _ (hs (apply_mem_support.mpr hi))]
  have h2 : ∀ i ∈ c.support, dl A (a i) (b i) * q i (c i) = dl A (a' i) (b' i) * q i (c i) := fun i hi => by
    rw [ha i (hs hi), hb i (hs hi)]
  rw [cycleWeight, cycleWeight, Finset.prod_congr rfl h1, Finset.prod_congr rfl h2]

/-! ### Insertion of a point into a cycle -/

section Insert

/-- The points that are moved after the insertion of the point `o` into the cycle of `j`. -/
theorem support_swap_mul_insert {ρ : Perm P} {o j : P} (ho : ρ o = o) (hj : ρ j ≠ j) :
    (swap o j * ρ).support = insert o ρ.support := by
  have hoj : o ≠ j := fun h => hj (h ▸ ho)
  ext x
  have hx : ρ x = o → x = o := fun h => ρ.injective (h.trans ho.symm)
  simp only [mem_support, Finset.mem_insert, Perm.mul_apply, swap_apply_def]
  grind

/-- The insertion of a point into a cycle gives a cycle. -/
theorem isCycle_swap_mul_insert {c : Perm P} (hc : c.IsCycle) {o j : P} (ho : c o = o) (hj : c j ≠ j) :
    (swap o j * c).IsCycle := by
  have hoj : o ≠ j := fun h => hj (h ▸ ho)
  have h0 : (swap o j * c) o = j := by rw [Perm.mul_apply, ho, swap_apply_left]
  -- all points of `c` lie on one cycle
  have key : ∀ n : ℕ, (swap o j * c).SameCycle j ((c ^ n) j) := fun n => by
    induction n with
    | zero => exact SameCycle.refl _ _
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      by_cases h : c ((c ^ n) j) = j
      · rw [h]
      · have h1 : (swap o j * c) ((c ^ n) j) = c ((c ^ n) j) := by
          refine (Perm.mul_apply _ _ _).trans (swap_apply_of_ne_of_ne (fun h2 => ?_) h)
          have h3 : (c ^ (n + 1)) j ∈ c.support := pow_apply_mem_support.mpr (mem_support.mpr hj)
          rw [pow_succ', Perm.mul_apply, h2, mem_support] at h3
          exact h3 ho
        rw [← h1]
        exact sameCycle_apply_right.mpr ih
  refine ⟨o, by rw [h0]; exact hoj.symm, fun y hy => ?_⟩
  have h2 : (swap o j * c).SameCycle o j := by
    have h3 := sameCycle_apply_right.mpr (SameCycle.refl (swap o j * c) o)
    rwa [h0] at h3
  have hy' : y ∈ insert o c.support := support_swap_mul_insert ho hj ▸ mem_support.mpr hy
  rcases Finset.mem_insert.mp hy' with rfl | hy'
  · exact SameCycle.refl _ _
  · obtain ⟨n, hn⟩ := hc.exists_pow_eq hj (mem_support.mp hy')
    exact h2.trans (hn ▸ key n)

variable {κ η τ q}

/-- The product along the cycle after the insertion of the point `o` between `k` and `c(k)`. -/
private theorem prod_insert {c : Perm P} {o k : P} (ho : c o = o) (hk : c k ≠ k) :
    ∏ i ∈ (swap o (c k) * c).support, dl A (a i) (b ((swap o (c k) * c) i)) * q i ((swap o (c k) * c) i) =
      dl A (a o) (b (c k)) * q o (c k) * (dl A (a k) (b o) * q k o) *
        ∏ i ∈ c.support.erase k, dl A (a i) (b (c i)) * q i (c i) := by
  have h0 : o ∉ c.support := fun h => mem_support.mp h ho
  have h1 : (swap o (c k) * c) o = c k := by rw [Perm.mul_apply, ho, swap_apply_left]
  have h2 : (swap o (c k) * c) k = o := by rw [Perm.mul_apply, swap_apply_right]
  rw [support_swap_mul_insert ho (fun h => hk (c.injective h)), Finset.prod_insert h0,
    ← Finset.mul_prod_erase _ _ (mem_support.mpr hk), h1, h2, ← mul_assoc]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  obtain ⟨hik, hi⟩ := Finset.mem_erase.mp hi
  have h3 : (swap o (c k) * c) i = c i := by
    refine (Perm.mul_apply _ _ _).trans (swap_apply_of_ne_of_ne (fun h => ?_) (fun h => hik (c.injective h)))
    exact h0 (h ▸ apply_mem_support.mpr hi)
  rw [h3]

variable {o : P} (hq' : ∀ k l, k ≠ o → l ≠ o → k ≠ l → q k o * q o l = (q k o - q l o) * q k l)
include hq'

/-- **Insertion of a point into a cycle.** The sum of the weights over all places where the point `o` can be inserted
into the cycle `c` is a sum over the points `j` of the cycle, where `aⱼ` or `bⱼ` is replaced by the index of `o`. -/
theorem sum_cycleWeight_insert {c : Perm P} (hc : c.IsCycle) (ho : c o = o) :
    ∑ j ∈ c.support, cycleWeight κ η τ q a b (swap o j * c) = ∑ j ∈ c.support, η * q j o *
      (dl A (a j) (b o) * cycleWeight κ η τ q (Function.update a j (a o)) b c -
        dl A (a o) (b j) * cycleWeight κ η τ q a (Function.update b j (b o)) c) := by
  have h0 : o ∉ c.support := fun h => mem_support.mp h ho
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hc.two_le_card_support
  let G : P → A := fun i => dl A (a i) (b (c i)) * q i (c i)
  let H : P → A := fun i => dl A (a i) (b i) * q i (c i)
  let X : P → A := fun j => η * q j o * (dl A (a j) (b o) * cycleWeight κ η τ q (Function.update a j (a o)) b c)
  let Y : P → A := fun j => η * q j o * (dl A (a o) (b j) * cycleWeight κ η τ q a (Function.update b j (b o)) c)
  -- the part with `τ`, which cancels in the sum
  let T : P → A := fun j => η * q j o * if 2 + m = 2 then
    τ * (dl A (a j) (b o) * dl A (a o) (b j) * q j (c j) * ∏ i ∈ c.support.erase j, H i) else 0
  -- the change of a row index
  have h1 : ∀ j ∈ c.support, cycleWeight κ η τ q (Function.update a j (a o)) b c =
      -(κ * η ^ m * (dl A (a o) (b (c j)) * q j (c j) * ∏ i ∈ c.support.erase j, G i)) -
        if 2 + m = 2 then τ * (dl A (a o) (b j) * q j (c j) * ∏ i ∈ c.support.erase j, H i) else 0 := fun j hj => by
    have h : ∀ i ∈ c.support.erase j, Function.update a j (a o) i = a i := fun i hi =>
      Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
    have e1 : ∏ i ∈ c.support.erase j, dl A (Function.update a j (a o) i) (b (c i)) * q i (c i) =
      ∏ i ∈ c.support.erase j, G i := Finset.prod_congr rfl fun i hi => by rw [h i hi]
    have e2 : ∏ i ∈ c.support.erase j, dl A (Function.update a j (a o) i) (b i) * q i (c i) =
      ∏ i ∈ c.support.erase j, H i := Finset.prod_congr rfl fun i hi => by rw [h i hi]
    rw [cycleWeight, hm, Nat.add_sub_cancel_left, ← Finset.mul_prod_erase _ _ hj, ← Finset.mul_prod_erase _ _ hj,
      Function.update_self, e1, e2]
  -- the change of a column index
  have h2 : ∀ k ∈ c.support, cycleWeight κ η τ q a (Function.update b (c k) (b o)) c =
      -(κ * η ^ m * (dl A (a k) (b o) * q k (c k) * ∏ i ∈ c.support.erase k, G i)) -
        if 2 + m = 2 then τ * (dl A (a (c k)) (b o) * q (c k) (c (c k)) * ∏ i ∈ c.support.erase (c k), H i) else 0 :=
      fun k hk => by
    have h : ∀ i ∈ c.support.erase k, Function.update b (c k) (b o) (c i) = b (c i) := fun i hi =>
      Function.update_of_ne (c.injective.ne (Finset.ne_of_mem_erase hi)) _ _
    have h' : ∀ i ∈ c.support.erase (c k), Function.update b (c k) (b o) i = b i := fun i hi =>
      Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
    have e1 : ∏ i ∈ c.support.erase k, dl A (a i) (Function.update b (c k) (b o) (c i)) * q i (c i) =
      ∏ i ∈ c.support.erase k, G i := Finset.prod_congr rfl fun i hi => by rw [h i hi]
    have e2 : ∏ i ∈ c.support.erase (c k), dl A (a i) (Function.update b (c k) (b o) i) * q i (c i) =
      ∏ i ∈ c.support.erase (c k), H i := Finset.prod_congr rfl fun i hi => by rw [h' i hi]
    rw [cycleWeight, hm, Nat.add_sub_cancel_left, ← Finset.mul_prod_erase _ _ hk,
      ← Finset.mul_prod_erase c.support _ (apply_mem_support.mpr hk), Function.update_self, e1, e2]
  -- the insertion between `k` and `c(k)`
  have key : ∀ k ∈ c.support, cycleWeight κ η τ q a b (swap o (c k) * c) = X k - Y (c k) + (T k - T (c k)) :=
      fun k hk => by
    have hk' := mem_support.mp hk
    have hko : k ≠ o := fun h => h0 (h ▸ hk)
    have hcko : c k ≠ o := fun h => h0 (h ▸ apply_mem_support.mpr hk)
    simp only [X, Y, T, h1 k hk, h2 k hk]
    rw [cycleWeight, prod_insert a b ho hk', support_swap_mul_insert ho (fun h => hk' (c.injective h)),
      Finset.card_insert_of_notMem h0, hm, ite_eq_right (by omega), show 2 + m + 1 - 2 = m + 1 by omega]
    have h3 := hq' k (c k) hko hcko (Ne.symm hk')
    split_ifs
    all_goals
      linear_combination (-(κ * η ^ (m + 1) * dl A (a o) (b (c k)) * dl A (a k) (b o) *
        ∏ i ∈ c.support.erase k, G i)) * h3
  have hs : ∀ f : P → A, ∑ i ∈ c.support, f (c i) = ∑ i ∈ c.support, f i := fun f =>
    Perm.sum_comp c c.support f fun _ h => mem_support.mpr h
  rw [← hs fun j => cycleWeight κ η τ q a b (swap o j * c), Finset.sum_congr rfl key,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hs Y,
    hs T, sub_self, add_zero, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

omit hq' in
/-- Insertion into one of two disjoint permutations. -/
private theorem permWeight_insert_mul {σ ρ : Perm P} (h : σ.Disjoint ρ) {o j : P} (hσ : σ o = o) (hρ : ρ o = o)
    (hj : σ j ≠ j) : permWeight κ η τ q a b (swap o j * (σ * ρ)) =
      permWeight κ η τ q a b (swap o j * σ) * permWeight κ η τ q a b ρ := by
  rw [← mul_assoc]
  refine permWeight_mul κ η τ q a b (disjoint_iff_disjoint_support.mpr ?_)
  rw [support_swap_mul_insert hσ hj, Finset.disjoint_insert_left]
  exact ⟨fun h1 => mem_support.mp h1 hρ, h.disjoint_support⟩

/-- **Insertion of a point into a permutation.** The sum of the weights over all places where the point `o` can be
inserted into the cycles of `ρ` is a sum over the points `j` that `ρ` moves, where `aⱼ` or `bⱼ` is replaced by the index
of `o`. -/
theorem sum_permWeight_insert {ρ : Perm P} (ho : ρ o = o) :
    ∑ j ∈ ρ.support, permWeight κ η τ q a b (swap o j * ρ) = ∑ j ∈ ρ.support, η * q j o *
      (dl A (a j) (b o) * permWeight κ η τ q (Function.update a j (a o)) b ρ -
        dl A (a o) (b j) * permWeight κ η τ q a (Function.update b j (b o)) ρ) := by
  induction ρ using cycle_induction_on with
  | base_one => simp only [support_one, Finset.sum_empty]
  | base_cycles c hc =>
    simp only [permWeight_of_isCycle _ _ _ _ _ _ hc]
    rw [← sum_cycleWeight_insert a b hq' hc ho]
    exact Finset.sum_congr rfl fun j hj =>
      permWeight_of_isCycle _ _ _ _ _ _ (isCycle_swap_mul_insert hc ho (mem_support.mp hj))
  | induction_disjoint σ ρ h hc h1 h2 =>
    obtain ⟨hσ, hρ⟩ := h.mul_apply_eq_iff.mp ho
    -- the indices of a point of one factor do not change the weight of the other factor
    have key : ∀ {σ ρ : Perm P}, σ.Disjoint ρ → ∀ j ∈ σ.support,
        η * q j o * (dl A (a j) (b o) * permWeight κ η τ q (Function.update a j (a o)) b (σ * ρ) -
          dl A (a o) (b j) * permWeight κ η τ q a (Function.update b j (b o)) (σ * ρ)) =
        η * q j o * (dl A (a j) (b o) * permWeight κ η τ q (Function.update a j (a o)) b σ -
          dl A (a o) (b j) * permWeight κ η τ q a (Function.update b j (b o)) σ) * permWeight κ η τ q a b ρ := by
      intro σ ρ h j hj
      have hne : ∀ i ∈ ρ.support, i ≠ j := fun i hi hij => h.mem_imp hj (hij ▸ hi)
      have e1 : permWeight κ η τ q (Function.update a j (a o)) b ρ = permWeight κ η τ q a b ρ :=
        permWeight_congr κ η τ q (fun i hi => Function.update_of_ne (hne i hi) _ _) fun _ _ => rfl
      have e2 : permWeight κ η τ q a (Function.update b j (b o)) ρ = permWeight κ η τ q a b ρ :=
        permWeight_congr κ η τ q (fun _ _ => rfl) fun i hi => Function.update_of_ne (hne i hi) _ _
      rw [permWeight_mul _ _ _ _ _ _ h, permWeight_mul _ _ _ _ _ _ h, e1, e2]
      ring
    have hs : (σ * ρ).support = σ.support ∪ ρ.support := h.support_mul
    rw [hs, Finset.sum_union h.disjoint_support, Finset.sum_union h.disjoint_support,
      Finset.sum_congr rfl fun j hj => permWeight_insert_mul a b h hσ hρ (mem_support.mp hj),
      Finset.sum_congr rfl fun j hj => key h j hj, h.commute.eq,
      Finset.sum_congr (s₁ := ρ.support) rfl fun j hj => permWeight_insert_mul a b h.symm hρ hσ (mem_support.mp hj),
      Finset.sum_congr (s₁ := ρ.support) rfl fun j hj => key h.symm j hj,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, h1 hσ, h2 hρ]

end Insert

/-! ### Sums over permutations -/

/-- **The sum of the weights of all permutations that move exactly the points of `S`.** -/
def cycleSum (κ η τ : A) (q : P → P → A) (a b : P → I) (S : Finset P) : A :=
  ∑ σ ∈ Finset.univ.filter fun σ : Perm P => σ.support = S, permWeight κ η τ q a b σ

private theorem mem_perms {S : Finset P} {σ : Perm P} :
    σ ∈ Finset.univ.filter (fun σ : Perm P => σ.support = S) ↔ σ.support = S := by
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ σ)]

/-- Only the identity moves no point. -/
@[simp] theorem cycleSum_empty : cycleSum κ η τ q a b ∅ = 1 := by
  rw [cycleSum, Finset.sum_eq_single 1, permWeight_one]
  · exact fun σ hσ h => absurd (support_eq_empty_iff.mp (mem_perms.mp hσ)) h
  · exact fun h => absurd (mem_perms.mpr support_one) h

/-- The points that are moved after the point `o` is removed from a permutation with `o ↦ j`. -/
private theorem support_swap_mul_remove {S : Finset P} {o j : P} {σ : Perm P} (hσ : σ.support = S) (ho : σ o = j)
    (hj : j ≠ o) : (swap o j * σ).support = if σ j = o then (S.erase o).erase j else S.erase o := by
  subst hσ ho
  ext x
  have h1 : σ x = σ o → x = o := fun h => σ.injective h
  split_ifs with h
  · have h2 : σ x = o → x = σ o := fun h' => σ.injective (h'.trans h.symm)
    simp only [mem_support, Finset.mem_erase, Perm.mul_apply, swap_apply_def]
    grind
  · have h2 : σ x = o → σ (σ x) = σ o := fun h' => by rw [h']
    simp only [mem_support, Finset.mem_erase, Perm.mul_apply, swap_apply_def]
    grind

/-- The permutations with support `S` that map `o` to `j` are the products `(o j) ρ`, where `ρ` moves the points of `S`
without `o` and `j`, or the points of `S` without `o`. -/
private theorem sum_perms_fiber {S : Finset P} {o j : P} (ho : o ∈ S) (hj : j ∈ S.erase o) (W : Perm P → A) :
    ∑ σ ∈ (Finset.univ.filter fun σ : Perm P => σ.support = S) with σ o = j, W σ =
      ∑ ρ ∈ Finset.univ.filter (fun ρ : Perm P => ρ.support = (S.erase o).erase j), W (swap o j * ρ) +
        ∑ ρ ∈ Finset.univ.filter (fun ρ : Perm P => ρ.support = S.erase o), W (swap o j * ρ) := by
  obtain ⟨hjo, hjS⟩ := Finset.mem_erase.mp hj
  have hinv : ∀ σ : Perm P, swap o j * (swap o j * σ) = σ := fun σ => by rw [← mul_assoc, swap_mul_self, one_mul]
  have h0 : ∀ ρ : Perm P, ρ o = o → (swap o j * ρ) o = j := fun ρ h => by rw [Perm.mul_apply, h, swap_apply_left]
  rw [← Finset.sum_filter_add_sum_filter_not _ fun σ : Perm P => σ j = o]
  congr 1
  · refine Finset.sum_nbij' (swap o j * ·) (swap o j * ·) (fun σ hσ => ?_) (fun ρ hρ => ?_) (fun σ _ => hinv σ)
      (fun ρ _ => hinv ρ) fun σ _ => by rw [hinv]
    · obtain ⟨hσ, h2⟩ := Finset.mem_filter.mp hσ
      obtain ⟨hσ, h1⟩ := Finset.mem_filter.mp hσ
      rw [mem_perms, support_swap_mul_remove (mem_perms.mp hσ) h1 hjo, ite_eq_left h2]
    · have hρ' := mem_perms.mp hρ
      have h1 : ρ o = o := notMem_support.mp (by simp [hρ'])
      have h2 : ρ j = j := notMem_support.mp (by simp [hρ'])
      have hd : (swap o j).Disjoint ρ := disjoint_iff_disjoint_support.mpr (by
        rw [support_swap hjo.symm, hρ']; simp)
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_perms.mpr ?_, h0 ρ h1⟩, ?_⟩
      · rw [hd.support_mul, support_swap hjo.symm, hρ', Finset.insert_union, Finset.singleton_union,
          Finset.insert_erase hj, Finset.insert_erase ho]
      · rw [Perm.mul_apply, h2, swap_apply_right]
  · refine Finset.sum_nbij' (swap o j * ·) (swap o j * ·) (fun σ hσ => ?_) (fun ρ hρ => ?_) (fun σ _ => hinv σ)
      (fun ρ _ => hinv ρ) fun σ _ => by rw [hinv]
    · obtain ⟨hσ, h2⟩ := Finset.mem_filter.mp hσ
      obtain ⟨hσ, h1⟩ := Finset.mem_filter.mp hσ
      rw [mem_perms, support_swap_mul_remove (mem_perms.mp hσ) h1 hjo, ite_eq_right h2]
    · have hρ' := mem_perms.mp hρ
      have h1 : ρ o = o := notMem_support.mp (by simp [hρ'])
      have h2 : ρ j ≠ j := mem_support.mp (by rw [hρ']; exact hj)
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_perms.mpr ?_, h0 ρ h1⟩, fun h => h2 ?_⟩
      · rw [support_swap_mul_insert h1 h2, hρ', Finset.insert_erase ho]
      · rw [Perm.mul_apply, swap_apply_eq_iff, swap_apply_left] at h
        exact h

variable {κ η τ q} in
/-- **Expansion of the sum over permutations along a point** `o` of `S`. The first terms come from the permutations with
a transposition `(o j)`, and the other terms come from the permutations where `o` lies on a longer cycle. -/
theorem cycleSum_expand (hq : ∀ i j, q j i = -q i j) {o : P}
    (hq' : ∀ k l, k ≠ o → l ≠ o → k ≠ l → q k o * q o l = (q k o - q l o) * q k l) {S : Finset P} (ho : o ∈ S) :
    cycleSum κ η τ q a b S = ∑ j ∈ S.erase o,
      ((κ * (dl A (a o) (b j) * dl A (a j) (b o)) + τ * (dl A (a o) (b o) * dl A (a j) (b j))) * (q o j * q o j) *
          cycleSum κ η τ q a b ((S.erase o).erase j) +
        η * q j o * (dl A (a j) (b o) * cycleSum κ η τ q (Function.update a j (a o)) b (S.erase o) -
          dl A (a o) (b j) * cycleSum κ η τ q a (Function.update b j (b o)) (S.erase o))) := by
  have h1 : ∀ σ ∈ Finset.univ.filter (fun σ : Perm P => σ.support = S), σ o ∈ S.erase o := fun σ hσ => by
    have h := mem_perms.mp hσ
    rw [← h] at ho ⊢
    exact Finset.mem_erase.mpr ⟨mem_support.mp ho, apply_mem_support.mpr ho⟩
  rw [cycleSum, ← Finset.sum_fiberwise_of_maps_to h1,
    Finset.sum_congr rfl fun j hj => sum_perms_fiber ho hj (permWeight κ η τ q a b), Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  congr 1
  · -- the transpositions
    refine Finset.sum_congr rfl fun j hj => ?_
    have hoj := (Finset.mem_erase.mp hj).1.symm
    rw [cycleSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    rw [permWeight_mul, permWeight_of_isCycle _ _ _ _ _ _ (isCycle_swap hoj), cycleWeight_swap _ _ _ _ _ _ hq hoj]
    refine disjoint_iff_disjoint_support.mpr ?_
    rw [support_swap hoj, mem_perms.mp hρ]
    simp
  · -- the longer cycles
    rw [Finset.sum_comm]
    have h2 : ∀ ρ ∈ Finset.univ.filter (fun ρ : Perm P => ρ.support = S.erase o),
        ∑ j ∈ S.erase o, permWeight κ η τ q a b (swap o j * ρ) = ∑ j ∈ S.erase o, η * q j o *
          (dl A (a j) (b o) * permWeight κ η τ q (Function.update a j (a o)) b ρ -
            dl A (a o) (b j) * permWeight κ η τ q a (Function.update b j (b o)) ρ) := fun ρ hρ => by
      have h := mem_perms.mp hρ
      rw [← h]
      exact sum_permWeight_insert a b hq' (notMem_support.mp (by simp [h]))
    rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rfl

variable {κ η τ q} in
/-- If `I` has only one element, the contributions of the cycles of length at least three cancel. The remaining
expansion is that of the hafnian, the sum over all pairings of the points of `S`, for the matrix `(κ + τ) q(i, j)²`. -/
theorem cycleSum_expand_of_subsingleton [Subsingleton I] (hq : ∀ i j, q j i = -q i j) {o : P}
    (hq' : ∀ k l, k ≠ o → l ≠ o → k ≠ l → q k o * q o l = (q k o - q l o) * q k l) {S : Finset P} (ho : o ∈ S) :
    cycleSum κ η τ q a b S =
      ∑ j ∈ S.erase o, (κ + τ) * (q o j * q o j) * cycleSum κ η τ q a b ((S.erase o).erase j) := by
  have h1 : ∀ x y : I, dl A x y = 1 := fun x y => by rw [Subsingleton.elim x y, dl_self]
  rw [cycleSum_expand a b hq hq' ho]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Subsingleton.elim (Function.update a j (a o)) a, Subsingleton.elim (Function.update b j (b o)) b]
  simp only [h1]
  ring

/-! ### Ring homomorphisms -/

section Maps

variable {A' : Type*} [CommRing A'] (h : A →+* A')

/-- The weights of cycles are compatible with ring homomorphisms. -/
theorem map_cycleWeight (c : Perm P) : h (cycleWeight κ η τ q a b c) =
    cycleWeight (h κ) (h η) (h τ) (fun i j => h (q i j)) a b c := by
  simp only [cycleWeight, map_sub, map_neg, map_mul, map_pow, map_prod, map_dl, apply_ite h, map_zero]

/-- The weights of permutations are compatible with ring homomorphisms. -/
theorem map_permWeight (σ : Perm P) : h (permWeight κ η τ q a b σ) =
    permWeight (h κ) (h η) (h τ) (fun i j => h (q i j)) a b σ := by
  rw [permWeight, map_prod]
  exact Finset.prod_congr rfl fun c _ => map_cycleWeight κ η τ q a b h c

/-- The sums over permutations are compatible with ring homomorphisms. -/
theorem map_cycleSum (S : Finset P) : h (cycleSum κ η τ q a b S) =
    cycleSum (h κ) (h η) (h τ) (fun i j => h (q i j)) a b S := by
  rw [cycleSum, map_sum]
  exact Finset.sum_congr rfl fun σ _ => map_permWeight κ η τ q a b h σ

end Maps

end RectangularW
