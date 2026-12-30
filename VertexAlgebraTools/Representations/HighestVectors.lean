module

public import Mathlib.Data.Set.Finite.Lemmas
public import VertexAlgebraTools.Representations.Weights
public import VertexAlgebraTools.Algebra.OperatorFamilies

/-!
# Highest and lowest vectors of representations of `𝔤𝔩(M|L)`

Let `o` be an order of the index set `I` (`IsOrder o`). For an order there are two kinds of extremal weight vectors in a
representation `ρ` of `𝔤𝔩(I)`.

* `ρ.IsHighest o w v`: the vector `v ≠ 0` has the weight `w` and is annihilated by all `E_ab` with `a` before `b`.
* `ρ.IsLowest o w v`: the vector `v ≠ 0` has the weight `w` and is annihilated by all `E_ab` with `a` after `b`. The
  lowest vectors for `o` are the highest vectors for the reversed order (`isLowest_iff`).

The main results on highest vectors are the following. The field has the characteristic zero.

* `exists_isHighest`: if the basis is finite, every nonzero subspace that is mapped to itself by the operators `E_ab`
  with `a` before `b` and by the diagonal matrix units contains a highest vector.
* `IsHighest.unique`: in an irreducible representation the highest vector for a given order is unique up to a factor.
* `IsIrreducible.exists_equiv`: two irreducible representations are isomorphic if they have highest vectors of the same
  weight for one order. `IsHighest.exists_eq_smul`: if an irreducible representation has a highest vector, every linear
  map that commutes with the matrix units is multiplication by a number.
* `IsHighest.eq_bot`: let `ρ` be irreducible with the highest vector `v`, and let `j` be a basis vector that occurs in
  `v`. A subspace as in the first statement, in which no vector contains `j`, is zero.

*Proofs.* The height of a weight `w` is `-∑ n(i) w(i)`, where `n(i)` is the position of `i` in the order. The operator
`E_ab` changes the height by `n(b) - n(a)`. So `E_ab` with `a` before `b` raises the height, and `E_ab` with `a` after
`b` lowers it. In the first statement one takes a weight of maximal height that occurs in the subspace. By the
triangular decomposition (`SatisfiesRelations.eq_top`) every vector of an irreducible representation is the sum of a
multiple of the highest vector and of vectors of lower height. The uniqueness follows. The isomorphism of two
representations is given by `SatisfiesRelations.exists_equiv`, where the subspaces `N`, `N'` consist of the vectors of
lower height.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools


/-! ### The height of a weight -/

section Height

variable {I : Type*} [DecidableEq I]

/-- The height of a weight with respect to an order of the index set: `-∑ n(i) w(i)`, where `n(i)` is the position
of `i`. -/
private def height (o : List I) (w : I → ℤ) : ℤ := -∑ i ∈ o.toFinset, (o.idxOf i : ℤ) * w i

/-- The height of `w + ε_a - ε_b`. -/
private theorem IsOrder.height_shift {o : List I} (ho : IsOrder o) {w w' : I → ℤ} {a b : I}
    (h : ∀ c, w' c = w c + (if c = a then 1 else 0) - if c = b then 1 else 0) :
    height o w' = height o w - o.idxOf a + o.idxOf b := by
  simp only [height, h, mul_sub, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', List.mem_toFinset, ho.mem, ite_true]
  ring

end Height

/-! ### Extremal vectors -/

section Extremal

namespace GlRep

variable {K : Type*} [Field K] [CharZero K] {I : Type*} [DecidableEq I] {p : I → Parity} {J : Type*} {ρ : GlRep K p J}

variable (ρ) in
/-- **Highest vectors for an order of the indices**: the vector `v ≠ 0` has the weight `w` and is annihilated by all
matrix units `E_ab` with `a` before `b`. -/
structure IsHighest (o : List I) (w : I → ℤ) (v : J →₀ K) : Prop where
  /-- The vector is not zero. -/
  ne_zero : v ≠ 0
  /-- The vector has the weight `w`. -/
  weight : ρ.HasWeight w v
  /-- The vector is annihilated by `E_ab` for `a` before `b`. -/
  raise : o.Pairwise fun a b => ρ.op (a, b) v = 0

variable (ρ) in
/-- **Lowest vectors for an order of the indices**: the vector `v ≠ 0` has the weight `w` and is annihilated by all
matrix units `E_ab` with `a` after `b`. -/
structure IsLowest (o : List I) (w : I → ℤ) (v : J →₀ K) : Prop where
  /-- The vector is not zero. -/
  ne_zero : v ≠ 0
  /-- The vector has the weight `w`. -/
  weight : ρ.HasWeight w v
  /-- The vector is annihilated by `E_ab` for `a` after `b`. -/
  lower : o.Pairwise fun a b => ρ.op (b, a) v = 0

variable {o : List I} {w w' : I → ℤ} {v v' : J →₀ K}

omit [CharZero K] in
/-- The lowest vectors for an order are the highest vectors for the reversed order, with the same weight. -/
theorem isLowest_iff : ρ.IsLowest o w v ↔ ρ.IsHighest o.reverse w v :=
  ⟨fun h => ⟨h.ne_zero, h.weight, List.pairwise_reverse.mpr h.lower⟩,
    fun h => ⟨h.ne_zero, h.weight, List.pairwise_reverse.mp h.raise⟩⟩

omit [CharZero K] in
/-- The operators of a representation satisfy the commutation relations of `𝔤𝔩(I)`, in the form that is used for general
families of operators. -/
theorem satisfies_op : SatisfiesRelations (glSign K p) (glBracket p) ρ.op := ρ.op_op'

omit [CharZero K] in
/-- The operators of an irreducible representation are an irreducible family of operators. (The notion of invariant
subspaces is the same: `ρ.IsInvariant S` is `IsInvariantUnder ρ.op S`.) -/
theorem IsIrreducible.family (h : ρ.IsIrreducible) : IrreducibleFamily ρ.op := h.2

/-- A matrix unit `E_ab` with `a` after `b` lowers the height of the basis vectors. -/
private theorem height_lt (ho : IsOrder o) {a b : I} (hab : o.idxOf b < o.idxOf a) {j k : J}
    (h : ρ.act (a, b) j k ≠ 0) : height o (ρ.wt k) < height o (ρ.wt j) := by
  have h1 := ho.height_shift (ρ.wt_eq h)
  omega

/-- All basis vectors in a highest vector have the height of its weight. -/
private theorem HasWeight.height_eq (hv : ρ.HasWeight w v) {j : J} (hj : v j ≠ 0) :
    height o (ρ.wt j) = height o w := by rw [hasWeight_iff.mp hv j hj]

/-- Every vector of an irreducible representation is the sum of a multiple of the highest vector and of a vector with
lower heights: the coordinates of `u` for the basis vectors whose height is at least the height of `w` are those of
`c v`. -/
private theorem IsHighest.exists_smul (hv : ρ.IsHighest o w v) (hρ : ρ.IsIrreducible) (ho : IsOrder o) (u : J →₀ K) :
    ∃ c : K, ∀ j, height o w ≤ height o (ρ.wt j) → u j = c * v j := by
  -- the vectors with this property are a subspace, to which the triangular decomposition applies
  let T : Submodule K (J →₀ K) :=
    { carrier := {u | ∃ c : K, ∀ j, height o w ≤ height o (ρ.wt j) → u j = c * v j}
      add_mem' := by
        rintro u₁ u₂ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
        exact ⟨c₁ + c₂, fun j hj => by rw [Finsupp.add_apply, h₁ j hj, h₂ j hj, add_mul]⟩
      zero_mem' := ⟨0, fun j _ => by simp⟩
      smul_mem' := by
        rintro r u ⟨c, h⟩
        exact ⟨r * c, fun j hj => by rw [Finsupp.smul_apply, h j hj, smul_eq_mul, mul_assoc]⟩ }
  have hT : T = ⊤ := by
    refine ρ.satisfies_op.eq_top hρ.family (fun x => o.idxOf x.2 < o.idxOf x.1) (W := Submodule.span K {v}) ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ hx u hu
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
      rw [map_smul]
      refine Submodule.smul_mem _ r ?_
      by_cases hab : a = b
      · subst hab
        rw [hv.weight a]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      · rw [ho.pairwise_iff.mp hv.raise a b ((ho.lt_or_lt hab).resolve_right hx)]
        exact zero_mem _
    · rintro ⟨a, b⟩ hx u ⟨c, h⟩
      refine ⟨0, fun j hj => ?_⟩
      rw [zero_mul]
      by_contra h1
      obtain ⟨k, hk, h2⟩ := ρ.exists_of_op_apply_ne_zero h1
      have h3 := height_lt ho hx h2
      rw [h k (by omega)] at hk
      rw [hv.weight.height_eq (right_ne_zero_of_mul hk)] at h3
      omega
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨1, fun j _ => (one_mul _).symm⟩
    · exact fun h => hv.ne_zero (Submodule.span_singleton_eq_bot.mp h)
  have hu : u ∈ T := hT ▸ Submodule.mem_top
  exact hu

/-- In an irreducible representation the basis vectors that occur in a highest vector do not occur in the images of the
matrix units `E_ab` with `a` after `b`. -/
theorem IsHighest.op_apply_eq_zero (hv : ρ.IsHighest o w v) (hρ : ρ.IsIrreducible) (ho : IsOrder o) {j : J}
    (hj : v j ≠ 0) {a b : I} (hab : o.idxOf b < o.idxOf a) (u : J →₀ K) : ρ.op (a, b) u j = 0 := by
  by_contra h1
  obtain ⟨k, hk, h2⟩ := ρ.exists_of_op_apply_ne_zero h1
  obtain ⟨c, h⟩ := hv.exists_smul hρ ho u
  have h3 := height_lt ho hab h2
  rw [hv.weight.height_eq hj] at h3
  rw [h k h3.le] at hk
  exact absurd (hv.weight.height_eq (right_ne_zero_of_mul hk)) h3.ne'

/-- **Uniqueness of the highest vector.** Two highest vectors of an irreducible representation for the same order have
the same weight, and they are proportional. -/
theorem IsHighest.unique (hv : ρ.IsHighest o w v) (hρ : ρ.IsIrreducible) (ho : IsOrder o)
    (hv' : ρ.IsHighest o w' v') : w' = w ∧ ∃ c : K, c ≠ 0 ∧ v' = c • v := by
  -- the vector of larger height is a multiple of the other one
  have key : ∀ {w w' : I → ℤ} {v v' : J →₀ K}, ρ.IsHighest o w v → ρ.IsHighest o w' v' →
      height o w ≤ height o w' → ∃ c : K, c ≠ 0 ∧ v' = c • v := by
    intro w w' v v' hv hv' h
    obtain ⟨c, hc⟩ := hv.exists_smul hρ ho v'
    have h1 : v' = c • v := by
      ext j
      rw [Finsupp.smul_apply, smul_eq_mul]
      by_cases h2 : height o w ≤ height o (ρ.wt j)
      · exact hc j h2
      · have h3 : v j = 0 := by
          by_contra h3
          exact h2 (hv.weight.height_eq h3).ge
        have h4 : v' j = 0 := by
          by_contra h4
          exact h2 (h.trans (hv'.weight.height_eq h4).ge)
        rw [h3, h4, mul_zero]
    exact ⟨c, fun h2 => hv'.ne_zero (by rw [h1, h2, zero_smul]), h1⟩
  have h1 : ∃ c : K, c ≠ 0 ∧ v' = c • v := by
    rcases le_total (height o w) (height o w') with h | h
    · exact key hv hv' h
    · obtain ⟨c, hc, h1⟩ := key hv' hv h
      exact ⟨c⁻¹, inv_ne_zero hc, by rw [h1, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩
  refine ⟨?_, h1⟩
  obtain ⟨c, hc, h1⟩ := h1
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hv.ne_zero
  rw [← hasWeight_iff.mp hv.weight j hj]
  refine (hasWeight_iff.mp hv'.weight j ?_).symm
  rw [h1]
  exact mul_ne_zero hc hj

/-- **Existence of highest vectors.** If the basis is finite, every nonzero subspace that is mapped to itself by the
diagonal matrix units and by all `E_ab` with `a` before `b` contains a highest vector. -/
theorem exists_isHighest [Finite J] (ho : IsOrder o) {S : Submodule K (J →₀ K)} (h0 : S ≠ ⊥)
    (hdiag : ∀ i, ∀ v ∈ S, ρ.op (i, i) v ∈ S)
    (hraise : ∀ a b, o.idxOf a < o.idxOf b → ∀ v ∈ S, ρ.op (a, b) v ∈ S) : ∃ w, ∃ v ∈ S, ρ.IsHighest o w v := by
  have : Finite I := Finite.of_injective (fun i : I => (⟨o.idxOf i, List.idxOf_lt_length_of_mem (ho.mem i)⟩ :
    Fin o.length)) fun a b h => (List.idxOf_inj (ho.mem a)).mp (congrArg Fin.val h)
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hu0
  -- a basis vector of maximal height that occurs in `S`
  obtain ⟨m, ⟨v, hv, hm⟩, hmax⟩ := Set.exists_max_image {j | ∃ v ∈ S, v j ≠ 0} (fun j => height o (ρ.wt j))
    (Set.toFinite _) ⟨j, u, hu, hj⟩
  obtain ⟨v', hv', h⟩ := ρ.exists_weight_part hdiag (ρ.wt m) hv
  have h1 : ρ.HasWeight (ρ.wt m) v' := hasWeight_iff.mpr fun k hk => by
    by_contra h2
    exact hk ((h k).2 h2)
  refine ⟨ρ.wt m, v', hv', fun h2 => hm ?_, h1, ho.pairwise_iff.mpr fun a b hab => ?_⟩
  · rw [← (h m).1 rfl, h2]; rfl
  · ext k
    by_contra h2
    obtain ⟨i, hi, h3⟩ := ρ.exists_of_op_apply_ne_zero h2
    have h4 := ho.height_shift (ρ.wt_eq h3)
    have h5 := hmax k ⟨_, hraise a b hab v' hv', h2⟩
    rw [hasWeight_iff.mp h1 i hi] at h4
    omega

/-- **A criterion for zero.** Let `v` be a highest vector of an irreducible representation, and `j` a basis vector that
occurs in `v`. If a subspace is mapped to itself by the diagonal matrix units and by all `E_ab` with `a` before `b`,
and if `j` does not occur in its vectors, then the subspace is zero. -/
theorem IsHighest.eq_bot [Finite J] (hv : ρ.IsHighest o w v) (hρ : ρ.IsIrreducible) (ho : IsOrder o) {j : J}
    (hj : v j ≠ 0) {S : Submodule K (J →₀ K)} (hdiag : ∀ i, ∀ v ∈ S, ρ.op (i, i) v ∈ S)
    (hraise : ∀ a b, o.idxOf a < o.idxOf b → ∀ v ∈ S, ρ.op (a, b) v ∈ S) (h : ∀ u ∈ S, u j = 0) : S = ⊥ := by
  by_contra h0
  obtain ⟨w', v', hv', h1⟩ := ρ.exists_isHighest ho h0 hdiag hraise
  obtain ⟨-, c, hc, rfl⟩ := hv.unique hρ ho h1
  exact mul_ne_zero hc hj (h _ hv')

/-- **Endomorphisms of irreducible representations.** If an irreducible representation has a highest vector, then every
linear map that commutes with all matrix units is multiplication by a number. -/
theorem IsHighest.exists_eq_smul (hv : ρ.IsHighest o w v) (hρ : ρ.IsIrreducible) (ho : IsOrder o)
    {f : Module.End K (J →₀ K)} (hf : ∀ x u, f (ρ.op x u) = ρ.op x (f u)) : ∃ c : K, ∀ u, f u = c • u := by
  obtain ⟨c, hc⟩ : ∃ c : K, f v = c • v := by
    by_cases h : f v = 0
    · exact ⟨0, by rw [h, zero_smul]⟩
    · have h1 : ρ.IsHighest o w (f v) := ⟨h, hv.weight.map hf, hv.raise.imp fun {a b} h => by rw [← hf, h, map_zero]⟩
      obtain ⟨-, c, -, h2⟩ := hv.unique hρ ho h1
      exact ⟨c, h2⟩
  refine ⟨c, fun u => ?_⟩
  have h1 : LinearMap.ker (f - c • LinearMap.id) = ⊤ := by
    refine (hρ.2 _ fun x u hu => ?_).resolve_left fun h => hv.ne_zero ?_
    · rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hu ⊢
      rw [hf, hu, map_smul]
    · rw [← Submodule.mem_bot K, ← h, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        hc, sub_self]
  have h2 : u ∈ LinearMap.ker (f - c • LinearMap.id) := h1 ▸ Submodule.mem_top
  rwa [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at h2

omit [CharZero K] in
/-- A highest vector is an eigenvector of the matrix units `E_ab` with `a` before `b` or `a = b`. -/
private theorem IsHighest.op_eq_smul (hv : ρ.IsHighest o w v) (ho : IsOrder o) (x : I × I)
    (hx : ¬o.idxOf x.2 < o.idxOf x.1) : ρ.op x v = (if x.1 = x.2 then (w x.1 : K) else 0) • v := by
  obtain ⟨a, b⟩ := x
  by_cases hab : a = b
  · subst hab
    rw [hv.weight a, ite_eq_left rfl]
  · rw [ho.pairwise_iff.mp hv.raise a b ((ho.lt_or_lt hab).resolve_right hx), ite_eq_right hab, zero_smul]

variable (ρ) in
/-- The combinations of the basis vectors with a height smaller than `m`. -/
private def below (o : List I) (m : ℤ) : Submodule K (J →₀ K) where
  carrier := {u | ∀ j, m ≤ height o (ρ.wt j) → u j = 0}
  add_mem' h₁ h₂ j hj := by rw [Finsupp.add_apply, h₁ j hj, h₂ j hj, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' r _ h j hj := by rw [Finsupp.smul_apply, h j hj, smul_zero]

/-- The matrix units `E_ab` with `a` after `b` map vectors with heights `≤ m` to vectors with heights `< m`. -/
private theorem op_mem_below (ho : IsOrder o) {m : ℤ} {x : I × I} (hx : o.idxOf x.2 < o.idxOf x.1) {u : J →₀ K}
    (hu : ∀ j, m < height o (ρ.wt j) → u j = 0) : ρ.op x u ∈ ρ.below o m := fun j hj => by
  by_contra h1
  obtain ⟨k, hk, h2⟩ := ρ.exists_of_op_apply_ne_zero h1
  have h3 := height_lt ho hx h2
  exact hk (hu k (by omega))

/-- **Uniqueness of irreducible representations.** Two irreducible representations with highest vectors `v`, `v'` of the
same weight for the same order are isomorphic: there is a bijective linear map that commutes with the matrix units and
maps `v` to `v'`. (For the parities see `IsIrreducible.exists_equivalent` in `Representations.Morphisms`.) -/
theorem IsIrreducible.exists_equiv {J' : Type*} {σ : GlRep K p J'} {v' : J' →₀ K} (hρ : ρ.IsIrreducible)
    (hσ : σ.IsIrreducible) (ho : IsOrder o) (hv : ρ.IsHighest o w v) (hv' : σ.IsHighest o w v') :
    ∃ f : (J →₀ K) ≃ₗ[K] (J' →₀ K), (∀ x u, f (ρ.op x u) = σ.op x (f u)) ∧ f v = v' := by
  refine ρ.satisfies_op.exists_equiv σ.satisfies_op hρ.family hσ.family (fun x => o.idxOf x.2 < o.idxOf x.1)
    (hv.op_eq_smul ho) (hv'.op_eq_smul ho) (N := ρ.below o (height o w)) (N' := σ.below o (height o w))
    (fun x hx => op_mem_below ho hx fun j hj => ?_) (fun x hx => op_mem_below ho hx fun j hj => ?_)
    (fun x hx n hn => op_mem_below ho hx fun j hj => hn j hj.le)
    (fun x hx n hn => op_mem_below ho hx fun j hj => hn j hj.le) (fun h => hv.ne_zero ?_) (fun h => hv'.ne_zero ?_)
  · by_contra h
    exact hj.ne' (hv.weight.height_eq h)
  · by_contra h
    exact hj.ne' (hv'.weight.height_eq h)
  · ext j
    by_contra h1
    exact h1 (h j (hv.weight.height_eq h1).ge)
  · ext j
    by_contra h1
    exact h1 (h j (hv'.weight.height_eq h1).ge)

end GlRep

end Extremal

end VertexAlgebraTools
