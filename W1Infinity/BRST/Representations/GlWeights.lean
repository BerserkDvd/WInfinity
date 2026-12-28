module

public import W1Infinity.BRST.Representations.GlModule

import Mathlib.Tactic.LinearCombination

/-!
# Orders of the index set, and weights

An *order* of the index set `I` is a list `o` that contains every index exactly once (`IsOrder o`). So the index set is
finite. The index `a` comes before the index `b` if its position `o.idxOf a` is smaller. The matrix units `E_ab` with
`a = b` or `a` before `b` span a Borel subalgebra of `𝔤𝔩(I)`.

A vector `v` of a representation of `𝔤𝔩(I)` over a field of characteristic zero has the *weight* `w : I → ℤ` if
`E_ii v = w_i v` for all `i` (`GlRep.HasWeight`). Let `ε_a` be the weight with the value one at `a` and zero elsewhere.

* `IsOrder.pairwise_iff`: statements on all pairs of entries of an order, the first one before the second one, in terms
  of the positions.
* `GlRep.hasWeight_iff`: a vector has the weight `w` if and only if all basis vectors that occur in it have the weight
  `w`.
* `GlRep.wt_eq`, `GlRep.HasWeight.op`: the matrix unit `E_ab` changes the weight by `ε_a - ε_b`.
* `GlRep.exists_weight_part`: let the index set be finite. If a subspace is mapped to itself by all `E_ii`, then it
  contains with a vector also the components of this vector in the weight spaces.

*Proof of the last statement.* On the basis vectors that occur in a given vector `v` the operator `E_ii` has finitely
many eigenvalues, and these are different integers. The operator `(m - k)⁻¹ (E_ii - k)` removes the component with the
eigenvalue `k` and does not change the one with the eigenvalue `m ≠ k`. This is applied for all `k ≠ m`, and then for
all indices `i`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA

/-! ### Orders of the index set -/

section Orders

variable {I : Type*}

/-- **An order of the index set**: a list that contains every index exactly once. -/
structure IsOrder (o : List I) : Prop where
  /-- No index occurs twice. -/
  nodup : o.Nodup
  /-- Every index occurs. -/
  mem : ∀ i, i ∈ o

variable [DecidableEq I] {o : List I}

/-- Two different indices have different positions. -/
theorem IsOrder.lt_or_lt (ho : IsOrder o) {a b : I} (h : a ≠ b) : o.idxOf a < o.idxOf b ∨ o.idxOf b < o.idxOf a :=
  lt_or_gt_of_ne fun e => h ((List.idxOf_inj (ho.mem a)).mp e)

/-- A relation `R x y` holds for all pairs of entries of an order, `x` before `y`, if and only if it holds for all
indices `x`, `y` such that `x` has a smaller position than `y`. -/
theorem IsOrder.pairwise_iff (ho : IsOrder o) {R : I → I → Prop} :
    o.Pairwise R ↔ ∀ a b, o.idxOf a < o.idxOf b → R a b := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h a b hab
    have h1 := h _ _ (List.idxOf_lt_length_of_mem (ho.mem a)) (List.idxOf_lt_length_of_mem (ho.mem b)) hab
    rwa [List.getElem_idxOf, List.getElem_idxOf] at h1
  · intro h i j hi hj hij
    refine h _ _ ?_
    rwa [ho.nodup.idxOf_getElem, ho.nodup.idxOf_getElem]

/-- An injective map does not change the positions of the entries of a list. -/
theorem idxOf_map_of_injective {I' : Type*} [DecidableEq I'] {f : I' → I} (hf : Function.Injective f) (o : List I')
    (a : I') : (o.map f).idxOf (f a) = o.idxOf a := by
  rw [List.idxOf, List.idxOf, List.findIdx_map]
  exact congrArg (o.findIdx ·) (funext fun b => by simp [hf.eq_iff])

omit [DecidableEq I] in
/-- The reversed list of an order is an order. -/
theorem IsOrder.reverse (ho : IsOrder o) : IsOrder o.reverse :=
  ⟨List.nodup_reverse.mpr ho.nodup, fun i => List.mem_reverse.mpr (ho.mem i)⟩

/-- If `a` comes before `b`, then `b` comes before `a` in the reversed order. -/
theorem IsOrder.reverse_lt (ho : IsOrder o) {a b : I} (h : o.idxOf a < o.idxOf b) :
    o.reverse.idxOf b < o.reverse.idxOf a := by
  -- the pairs of the reversed list, exchanged, are pairs of the list
  have h1 := (ho.reverse.pairwise_iff (R := fun x y => o.idxOf y < o.idxOf x)).mp
    (List.pairwise_reverse.mpr (ho.pairwise_iff.mpr fun _ _ h => h))
  exact (ho.reverse.lt_or_lt fun e => h.ne (congrArg o.idxOf e)).resolve_left fun h2 => (h1 a b h2).asymm h

end Orders

/-! ### Weights -/

section Weights

variable {K : Type*} [Field K] [CharZero K] {I : Type*} [DecidableEq I] {p : I → Parity} {J : Type*}

/-- **The matrix unit `E_ab` changes the weight by `ε_a - ε_b`.** This version uses only the commutation relations and
the action of the diagonal matrix units. It is needed for the construction of representations. -/
theorem wt_eq_of_act_ne_zero {act : I × I → J → J →₀ K} {wt : J → I → ℤ}
    (hlin : ∀ x y j, Finsupp.linearCombination K (fun c => act c j) (glBracket p x y) =
      Finsupp.linearCombination K (act x) (act y j) - glSign K p x y • Finsupp.linearCombination K (act y) (act x j))
    (hdiag : ∀ i j, act (i, i) j = Finsupp.single j (wt j i : K)) {a b : I} {j i : J} (h : act (a, b) j i ≠ 0) (c : I) :
    wt i c = wt j c + (if c = a then 1 else 0) - if c = b then 1 else 0 := by
  -- the coordinate `i` of the relation `[E_cc, E_ab] = δ_ca E_cb - δ_bc E_ac`, applied to the basis vector `j`
  have h1 := DFunLike.congr_fun (hlin (c, c) (a, b) j) i
  have h2 : ∀ v : J →₀ K, Finsupp.linearCombination K (act (c, c)) v i = wt i c * v i := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => rw [map_add, Finsupp.add_apply, hu, hv, Finsupp.add_apply, mul_add]
    | single k r =>
      rw [Finsupp.linearCombination_single, hdiag, Finsupp.smul_apply, smul_eq_mul]
      by_cases e : k = i
      · subst e; simp [mul_comm]
      · rw [Finsupp.single_eq_of_ne (Ne.symm e), Finsupp.single_eq_of_ne (Ne.symm e), mul_zero, mul_zero]
  rw [linComb_glBracket, glSign_of_eq p rfl, one_smul, Finsupp.sub_apply, Finsupp.sub_apply, h2, hdiag,
    Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul] at h1
  have h3 : ((wt i c : ℤ) : K) = ((wt j c + (if c = a then 1 else 0) - if c = b then 1 else 0 : ℤ) : K) := by
    refine mul_right_cancel₀ h ?_
    push_cast
    rw [show Parity.koszulSign K (p c + p c) (p a + p b) = 1 by rw [Parity.add_self, Parity.koszulSign_even_left],
      one_mul, Finsupp.smul_apply, smul_eq_mul] at h1
    dsimp only at h1
    by_cases h4 : c = a <;> by_cases h5 : c = b
    · subst h4; subst h5
      simp only [ite_true] at h1 ⊢
      linear_combination -h1
    · subst h4
      simp only [ite_true, ite_eq_right h5, ite_eq_right (Ne.symm h5), Finsupp.coe_zero, Pi.zero_apply] at h1 ⊢
      linear_combination -h1
    · subst h5
      simp only [ite_true, ite_eq_right h4, Finsupp.coe_zero, Pi.zero_apply] at h1 ⊢
      linear_combination -h1
    · simp only [ite_eq_right h4, ite_eq_right h5, ite_eq_right (Ne.symm h5), Finsupp.coe_zero, Pi.zero_apply] at h1 ⊢
      linear_combination -h1
  exact_mod_cast h3

namespace GlRep

variable (ρ : GlRep K p J)

/-- **The matrix unit `E_ab` changes the weight by `ε_a - ε_b`**: if the basis vector `i` occurs in `E_ab j`, then its
weight is the weight of `j` plus `ε_a - ε_b`. -/
theorem wt_eq {a b : I} {j i : J} (h : ρ.act (a, b) j i ≠ 0) (c : I) :
    ρ.wt i c = ρ.wt j c + (if c = a then 1 else 0) - if c = b then 1 else 0 :=
  wt_eq_of_act_ne_zero ρ.act_lin ρ.act_diag h c

omit [CharZero K] in
/-- The coordinates of the image of a vector: `(E_x v)_i = ∑_j v_j (E_x j)_i`. -/
theorem op_apply (x : I × I) (v : J →₀ K) (i : J) : ρ.op x v i = v.sum fun j c => c * ρ.act x j i := by
  rw [op, Finsupp.linearCombination_apply, Finsupp.sum_apply]
  rfl

omit [CharZero K] in
/-- If the basis vector `i` occurs in `E_x v`, then it occurs in `E_x j` for a basis vector `j` that occurs in `v`. -/
theorem exists_of_op_apply_ne_zero {x : I × I} {v : J →₀ K} {i : J} (h : ρ.op x v i ≠ 0) :
    ∃ j, v j ≠ 0 ∧ ρ.act x j i ≠ 0 := by
  by_contra hne
  refine h ?_
  rw [op_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  by_contra h1
  exact hne ⟨j, Finsupp.mem_support_iff.mp hj, right_ne_zero_of_mul h1⟩

/-- **The vector `v` has the weight `w`**: `E_ii v = w_i v` for all indices `i`. (The vector zero has every weight.) -/
def HasWeight (w : I → ℤ) (v : J →₀ K) : Prop := ∀ i, ρ.op (i, i) v = (w i : K) • v

variable {ρ}

/-- A vector has the weight `w` if and only if all basis vectors that occur in it have the weight `w`. -/
theorem hasWeight_iff {w : I → ℤ} {v : J →₀ K} : ρ.HasWeight w v ↔ ∀ j, v j ≠ 0 → ρ.wt j = w := by
  constructor
  · intro h j hj
    funext i
    have h1 := DFunLike.congr_fun (h i) j
    rw [op_diag_apply, Finsupp.smul_apply, smul_eq_mul] at h1
    exact_mod_cast mul_right_cancel₀ hj h1
  · intro h i
    ext j
    rw [op_diag_apply, Finsupp.smul_apply, smul_eq_mul]
    by_cases hj : v j = 0
    · rw [hj, mul_zero, mul_zero]
    · rw [h j hj]

omit [CharZero K] in
/-- A multiple of the basis vector `j` has the weight of `j`. -/
theorem hasWeight_single (j : J) (c : K) : ρ.HasWeight (ρ.wt j) (Finsupp.single j c) := fun i => by
  rw [op_single, act_diag, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_comm]

omit [CharZero K] in
/-- A linear map between two representations that commutes with the matrix units preserves the weights. -/
theorem HasWeight.map {J' : Type*} {σ : GlRep K p J'} {w : I → ℤ} {v : J →₀ K} (h : ρ.HasWeight w v)
    {f : (J →₀ K) →ₗ[K] (J' →₀ K)} (hf : ∀ x v, f (ρ.op x v) = σ.op x (f v)) : σ.HasWeight w (f v) := fun i => by
  rw [← hf, h i, map_smul]

/-- The operator `E_ab` changes the weight of a vector by `ε_a - ε_b`. -/
theorem HasWeight.op {w w' : I → ℤ} {v : J →₀ K} (h : ρ.HasWeight w v) {a b : I}
    (hw : ∀ c, w' c = w c + (if c = a then 1 else 0) - if c = b then 1 else 0) : ρ.HasWeight w' (ρ.op (a, b) v) := by
  refine hasWeight_iff.mpr fun i hi => ?_
  obtain ⟨j, hj, h1⟩ := ρ.exists_of_op_apply_ne_zero hi
  funext c
  rw [ρ.wt_eq h1, hasWeight_iff.mp h j hj, hw]

/-! ### Projections to weight spaces -/

/-- Let `S` be a subspace that is mapped to itself by an operator which multiplies every basis vector `j` by an integer
`n j`. For a vector `v` of `S` the part of `v` with the basis vectors with `n j = m` belongs to `S`. -/
private theorem exists_part_aux {S : Submodule K (J →₀ K)} {A : Module.End K (J →₀ K)} {n : J → ℤ}
    (hA : ∀ v j, A v j = n j * v j) (hS : ∀ v ∈ S, A v ∈ S) (m : ℤ) {v : J →₀ K} (hv : v ∈ S) :
    ∃ u ∈ S, ∀ j, (n j = m → u j = v j) ∧ (n j ≠ m → u j = 0) := by
  classical
  -- the basis vectors with `n j` in a finite set `F` are removed one value at a time
  have key : ∀ F : Finset ℤ, m ∉ F → ∃ u ∈ S, ∀ j, (n j ∈ F → u j = 0) ∧ (n j = m → u j = v j) ∧
      (v j = 0 → u j = 0) := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact fun _ => ⟨v, hv, fun j => ⟨fun h => by simp at h, fun _ => rfl, id⟩⟩
    | insert k F hk ih =>
      intro hm
      rw [Finset.mem_insert, not_or] at hm
      obtain ⟨u, hu, h⟩ := ih hm.2
      have hmk : (m : K) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hm.1)
      refine ⟨((m : K) - k)⁻¹ • (A u - (k : K) • u), S.smul_mem _ (sub_mem (hS u hu) (S.smul_mem _ hu)), fun j => ?_⟩
      have h1 : (((m : K) - k)⁻¹ • (A u - (k : K) • u)) j = ((m : K) - k)⁻¹ * ((n j - k) * u j) := by
        rw [Finsupp.smul_apply, Finsupp.sub_apply, hA, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, sub_mul]
      obtain ⟨h2, h3, h4⟩ := h j
      refine ⟨fun hj => ?_, fun hj => ?_, fun hj => by rw [h1, h4 hj, mul_zero, mul_zero]⟩
      · rcases Finset.mem_insert.mp hj with hj | hj
        · rw [h1, hj, sub_self, zero_mul, mul_zero]
        · rw [h1, h2 hj, mul_zero, mul_zero]
      · rw [h1, hj, h3 hj, ← mul_assoc, inv_mul_cancel₀ hmk, one_mul]
  obtain ⟨u, hu, h⟩ := key ((v.support.image n).erase m) (Finset.notMem_erase _ _)
  refine ⟨u, hu, fun j => ⟨(h j).2.1, fun hj => ?_⟩⟩
  by_cases hv0 : v j = 0
  · exact (h j).2.2 hv0
  · exact (h j).1 (Finset.mem_erase.mpr ⟨hj, Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr hv0)⟩)

/-- **Projection to a weight space.** Let the index set be finite. If a subspace `S` is mapped to itself by the diagonal
matrix units, then it contains with a vector `v` also the component `u` of `v` with the weight `w`: the coordinates of
`u` are those of `v` for the basis vectors of the weight `w`, and zero for all other basis vectors. -/
theorem exists_weight_part [Finite I] {S : Submodule K (J →₀ K)} (hS : ∀ i, ∀ v ∈ S, ρ.op (i, i) v ∈ S) (w : I → ℤ)
    {v : J →₀ K} (hv : v ∈ S) : ∃ u ∈ S, ∀ j, (ρ.wt j = w → u j = v j) ∧ (ρ.wt j ≠ w → u j = 0) := by
  classical
  have := Fintype.ofFinite I
  -- the conditions on the weight are imposed for one index after the other
  have key : ∀ s : Finset I, ∃ u ∈ S, ∀ j, ((∀ i ∈ s, ρ.wt j i = w i) → u j = v j) ∧
      (¬(∀ i ∈ s, ρ.wt j i = w i) → u j = 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨v, hv, fun j => ⟨fun _ => rfl, fun h => absurd (by simp) h⟩⟩
    | insert i s hi ih =>
      obtain ⟨u, hu, h⟩ := ih
      obtain ⟨u', hu', h'⟩ := exists_part_aux (ρ.op_diag_apply i) (hS i) (w i) hu
      refine ⟨u', hu', fun j => ⟨fun hj => ?_, fun hj => ?_⟩⟩
      · rw [(h' j).1 (hj i (Finset.mem_insert_self _ _)), (h j).1 fun k hk => hj k (Finset.mem_insert_of_mem hk)]
      · by_cases h1 : ρ.wt j i = w i
        · rw [(h' j).1 h1]
          refine (h j).2 fun h2 => hj fun k hk => ?_
          rcases Finset.mem_insert.mp hk with rfl | hk
          · exact h1
          · exact h2 k hk
        · exact (h' j).2 h1
  obtain ⟨u, hu, h⟩ := key Finset.univ
  exact ⟨u, hu, fun j => ⟨fun hj => (h j).1 fun i _ => congrFun hj i,
    fun hj => (h j).2 fun h1 => hj (funext fun i => h1 i (Finset.mem_univ i))⟩⟩

end GlRep

end Weights

end W1Infinity.BRST
