module

public import W1Infinity.BRST.Hook.Reduction

/-!
# Hatted currents and free fields

The upper bound for the coset compares vectors in the affine algebra of `𝔭` with vectors in the algebra
`hookFree K p n` of the free fields `c_0, …, c_{n-1}`, `y_a`, `x_a`. This file contains the correspondence of the
generators. The columns are numbered `0, …, n-1`.

* `diagSum q i j = ∑_m Ê_{i+m,j+m}` is the sum of the currents of the block along a diagonal, from the entry `(i, j)`
  on.
* `toFree x`: the free field that belongs to a hatted current `Ê_x`,

      Ê_{i,0} ↦ c_i,      Ê_{a,0} ↦ y_a,      Ê_{n-1,a} ↦ x_a.

  To the other hatted currents there belongs no free field.
* `backLetter q g`: the combination of hatted currents that belongs to a free field,

      c_i ↦ ∑_m Ê_{i+m,m},      y_a ↦ Ê_{a,0},      x_a ↦ Ê_{n-1,a}.

  Together with the currents of `𝔤𝔩(M|L)` these are the currents of the centralizer of the nilpotent element.
* `centralizerProj q`: the composition `π` of the two maps. It satisfies `π² = π` (`centralizerProj_proj`), and it
  preserves the parity and the degree (`centralizerProj_mem`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook.CosetBound

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE

variable {K : Type*} [Field K] {I : Type*} {n : ℕ} (p : I → Parity) (q : Fin n)

/-! ### Sums along diagonals -/

variable (K) in
/-- The letter `Ê_rs`, and zero if the degree of `E_rs` is positive. -/
def negL (r s : Row n I) : Neg I q →₀ K := if h : deg q (r, s) ≤ 0 then Finsupp.single ⟨(r, s), h⟩ 1 else 0

variable (K I) in
/-- The letter `Ê_ij` for two rows of the block, and zero if `i` or `j` is not smaller than `n`. -/
def entL (i j : ℕ) : Neg I q →₀ K :=
  if h : i < n ∧ j < n then negL K q (.inl ⟨i, h.1⟩) (.inl ⟨j, h.2⟩) else 0

variable (K I) in
/-- The sum `∑_m Ê_{i+m,j+m}` along a diagonal of the block. -/
def diagSum (i j : ℕ) : Neg I q →₀ K := ∑ m ∈ Finset.range n, entL K I q (i + m) (j + m)

/-- The first term of a sum along a diagonal. -/
theorem diagSum_succ (i j : ℕ) : diagSum K I q i j = entL K I q i j + diagSum K I q (i + 1) (j + 1) := by
  have h0 : entL K I q (i + n) (j + n) = 0 := dite_eq_right fun h => absurd h.1 (by omega)
  have h1 := Finset.sum_range_succ (fun m => entL K I q (i + m) (j + m)) n
  rw [Finset.sum_range_succ', h0] at h1
  simp only [add_zero] at h1
  rw [diagSum, ← h1, add_comm]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun m _ => by rw [add_right_comm, add_right_comm j]; rfl)

/-- A sum along a diagonal that begins outside of the block is zero. -/
theorem diagSum_eq_zero {i : ℕ} (hi : n ≤ i) (j : ℕ) : diagSum K I q i j = 0 :=
  Finset.sum_eq_zero fun _ _ => dite_eq_right fun h => absurd h.1 (by omega)

/-- The support of a letter `Ê_rs`. -/
theorem negL_mem {P : Neg I q → Prop} (r s : Row n I) (h : ∀ h : deg q (r, s) ≤ 0, P ⟨(r, s), h⟩) :
    negL K q r s ∈ Finsupp.supported K K {x | P x} := by
  unfold negL
  split_ifs with h1
  · exact Finsupp.single_mem_supported K _ (h h1)
  · exact zero_mem _

/-- The support of a sum along a diagonal. -/
theorem diagSum_mem {P : Neg I q → Prop} (i j : ℕ) (h : ∀ (m : ℕ) (hi : i + m < n) (hj : j + m < n)
    (h : deg q ((.inl ⟨i + m, hi⟩ : Row n I), (.inl ⟨j + m, hj⟩ : Row n I)) ≤ 0), P ⟨_, h⟩) :
    diagSum K I q i j ∈ Finsupp.supported K K {x | P x} := by
  refine Submodule.sum_mem _ fun m _ => ?_
  unfold entL
  split_ifs with h1
  · exact negL_mem q _ _ (h m h1.1 h1.2)
  · exact zero_mem _

/-! ### The correspondence of the generators -/

/-- **The free field that belongs to a hatted current**: `c_i` for `Ê_{i,0}`, `y_a` for `Ê_{a,0}`, and `x_a` for
`Ê_{n-1,a}`. -/
def toFree : Row n I × Row n I → Option (Fin n ⊕ (I ⊕ I))
  | (.inl i, .inl j) => if (j : ℕ) = 0 then some (.inl i) else none
  | (.inr a, .inl j) => if (j : ℕ) = 0 then some (.inr (.inr a)) else none
  | (.inl i, .inr a) => if (i : ℕ) + 1 = n then some (.inr (.inl a)) else none
  | (.inr _, .inr _) => none

variable (K) in
/-- **The combination of hatted currents that belongs to a free field**: `∑_m Ê_{i+m,m}` for `c_i`, `Ê_{a,0}` for
`y_a`, and `Ê_{n-1,a}` for `x_a`. -/
def backLetter : Fin n ⊕ (I ⊕ I) → Neg I q →₀ K
  | .inl i => diagSum K I q i 0
  | .inr (.inl a) => negL K q (.inl ⟨n - 1, by have := q.2; omega⟩) (.inr a)
  | .inr (.inr a) => negL K q (.inr a) (.inl ⟨0, by have := q.2; omega⟩)

/-- The degree of the hatted currents that belong to a free field. -/
def freeDeg : Fin n ⊕ (I ⊕ I) → ℤ
  | .inl i => -(i : ℕ)
  | .inr (.inl _) => (q : ℕ) - ((n : ℤ) - 1)
  | .inr (.inr _) => -(q : ℕ)

/-- The parity and the degree of a hatted current to which there belongs a free field. -/
theorem toFree_spec [DecidableEq I] {x : Row n I × Row n I} {g : Fin n ⊕ (I ⊕ I)} (h : toFree x = some g) :
    rowParity p x.1 + rowParity p x.2 = (hookFree K p n).par g ∧ deg q x = freeDeg q g := by
  obtain ⟨i | a, j | b⟩ := x
  · have h : (if (j : ℕ) = 0 then some (.inl i : Fin n ⊕ (I ⊕ I)) else none) = some g := h
    split_ifs at h with hj
    obtain rfl := Option.some_injective _ h
    refine ⟨rfl, ?_⟩
    change ((j : ℕ) : ℤ) - (i : ℕ) = -(i : ℕ)
    omega
  · have h : (if (i : ℕ) + 1 = n then some (.inr (.inl b) : Fin n ⊕ (I ⊕ I)) else none) = some g := h
    split_ifs at h with hi
    obtain rfl := Option.some_injective _ h
    refine ⟨rfl, ?_⟩
    change ((q : ℕ) : ℤ) - (i : ℕ) = (q : ℕ) - ((n : ℤ) - 1)
    omega
  · have h : (if (j : ℕ) = 0 then some (.inr (.inr a) : Fin n ⊕ (I ⊕ I)) else none) = some g := h
    split_ifs at h with hj
    obtain rfl := Option.some_injective _ h
    refine ⟨Parity.add_even _, ?_⟩
    change ((j : ℕ) : ℤ) - (q : ℕ) = -(q : ℕ)
    omega
  · exact absurd h (Option.some_ne_none _).symm

/-- The parity and the degree of the hatted currents in the combination that belongs to a free field. -/
theorem backLetter_spec [DecidableEq I] (g : Fin n ⊕ (I ⊕ I)) : ∀ y ∈ (backLetter K q g).support,
    rowParity p y.1.1 + rowParity p y.1.2 = (hookFree K p n).par g ∧ deg q y.1 = freeDeg q g := by
  suffices h : backLetter K q g ∈ Finsupp.supported K K {y : Neg I q | rowParity p y.1.1 + rowParity p y.1.2 =
      (hookFree K p n).par g ∧ deg q y.1 = freeDeg q g} from fun y hy => (Finsupp.mem_supported K _).mp h hy
  have hn := q.2
  rcases g with i | a | a
  · refine diagSum_mem q _ _ fun m hi hj _ => ⟨rfl, ?_⟩
    change ((0 + m : ℕ) : ℤ) - ((i : ℕ) + m : ℕ) = -(i : ℕ)
    omega
  · refine negL_mem q _ _ fun _ => ⟨rfl, ?_⟩
    change ((q : ℕ) : ℤ) - (n - 1 : ℕ) = (q : ℕ) - ((n : ℤ) - 1)
    omega
  · refine negL_mem q _ _ fun _ => ⟨Parity.add_even _, ?_⟩
    change ((0 : ℕ) : ℤ) - (q : ℕ) = -(q : ℕ)
    omega

/-- **The two maps are inverse to each other on the free fields.** Let `G` be a function of the free fields. If one
replaces every hatted current in the combination `backLetter q g` by the value of `G` on the free field that belongs to
it, the result is `G g`. -/
theorem linComb_backLetter {M : Type*} [AddCommGroup M] [Module K M] (G : Fin n ⊕ (I ⊕ I) → M)
    (g : Fin n ⊕ (I ⊕ I)) :
    Finsupp.linearCombination K (fun x : Neg I q => (toFree x.1).elim 0 G) (backLetter K q g) = G g := by
  have hn : 0 < n := by have := q.2; omega
  -- the value on one letter
  have h1 : ∀ (r s : Row n I), deg q (r, s) ≤ 0 → ∀ g, toFree (r, s) = some g →
      Finsupp.linearCombination K (fun x : Neg I q => (toFree x.1).elim 0 G) (negL K q r s) = G g := by
    intro r s h g hg
    rw [negL, dite_eq_left h, Finsupp.linearCombination_single, one_smul, hg]
    rfl
  rcases g with i | a | a
  · -- in the sum along the diagonal only the first term contributes
    change Finsupp.linearCombination K _ (diagSum K I q i 0) = _
    rw [diagSum, map_sum, Finset.sum_eq_single 0]
    · rw [entL, dite_eq_left ⟨i.2, hn⟩]
      refine h1 _ _ ?_ _ (ite_eq_left rfl)
      change ((0 : ℕ) : ℤ) - ((i : ℕ) : ℤ) ≤ 0
      omega
    · intro m _ hm
      unfold entL negL
      split_ifs with h h2
      · rw [Finsupp.linearCombination_single, one_smul]
        exact congrArg (fun o : Option (Fin n ⊕ (I ⊕ I)) => o.elim 0 G) (ite_eq_right (by change ¬ 0 + m = 0; omega))
      · exact map_zero _
      · exact map_zero _
    · exact fun h => absurd (Finset.mem_range.mpr hn) h
  · refine h1 _ _ ?_ _ (ite_eq_left (by change n - 1 + 1 = n; omega))
    have := q.2
    change ((q : ℕ) : ℤ) - (n - 1 : ℕ) ≤ 0
    omega
  · refine h1 _ _ ?_ _ (ite_eq_left rfl)
    change ((0 : ℕ) : ℤ) - (q : ℕ) ≤ 0
    omega

/-! ### The projection -/

variable (K) in
/-- **The projection** `π` to the currents of the centralizer, without the currents of `𝔤𝔩(M|L)`. -/
def centralizerProj (x : Neg I q) : Neg I q →₀ K := (toFree x.1).elim 0 (backLetter K q)

/-- The projection on a current of the block. -/
theorem centralizerProj_inl_inl (i j : Fin n) (h : deg q ((.inl i : Row n I), (.inl j : Row n I)) ≤ 0) :
    centralizerProj K q ⟨(.inl i, .inl j), h⟩ = if (j : ℕ) = 0 then diagSum K I q i 0 else 0 := by
  change (if (j : ℕ) = 0 then some (.inl i : Fin n ⊕ (I ⊕ I)) else none).elim 0 (backLetter K q) = _
  split_ifs <;> rfl

/-- The projection on a current `Ê_ia`. -/
theorem centralizerProj_inl_inr (i : Fin n) (a : I) (h : deg q ((.inl i : Row n I), (.inr a : Row n I)) ≤ 0) :
    centralizerProj K q ⟨(.inl i, .inr a), h⟩ =
      if (i : ℕ) + 1 = n then Finsupp.single ⟨(.inl i, .inr a), h⟩ 1 else 0 := by
  change (if (i : ℕ) + 1 = n then some (.inr (.inl a) : Fin n ⊕ (I ⊕ I)) else none).elim 0 (backLetter K q) = _
  split_ifs with hi
  · have e : (⟨n - 1, by omega⟩ : Fin n) = i := Fin.ext (by change n - 1 = (i : ℕ); omega)
    change negL K q (.inl ⟨n - 1, _⟩) (.inr a) = _
    rw [e]
    exact dite_eq_left h
  · rfl

/-- The projection on a current `Ê_aj`. -/
theorem centralizerProj_inr_inl (a : I) (j : Fin n) (h : deg q ((.inr a : Row n I), (.inl j : Row n I)) ≤ 0) :
    centralizerProj K q ⟨(.inr a, .inl j), h⟩ =
      if (j : ℕ) = 0 then Finsupp.single ⟨(.inr a, .inl j), h⟩ 1 else 0 := by
  change (if (j : ℕ) = 0 then some (.inr (.inr a) : Fin n ⊕ (I ⊕ I)) else none).elim 0 (backLetter K q) = _
  split_ifs with hj
  · have e : (⟨0, by omega⟩ : Fin n) = j := Fin.ext hj.symm
    change negL K q (.inr a) (.inl ⟨0, _⟩) = _
    rw [e]
    exact dite_eq_left h
  · rfl

/-- `π² = π`. -/
theorem centralizerProj_proj (x : Neg I q) :
    Finsupp.linearCombination K (centralizerProj K q) (centralizerProj K q x) = centralizerProj K q x := by
  conv_lhs => rw [centralizerProj]
  unfold centralizerProj
  rcases toFree x.1 with _ | g
  · exact map_zero _
  · exact linComb_backLetter q (backLetter K q) g

/-- The projection preserves the parity and the degree. -/
theorem centralizerProj_mem [DecidableEq I] (x : Neg I q) : ∀ y ∈ (centralizerProj K q x).support,
    rowParity p y.1.1 + rowParity p y.1.2 = rowParity p x.1.1 + rowParity p x.1.2 ∧ deg q y.1 = deg q x.1 := by
  intro y hy
  unfold centralizerProj at hy
  rcases h : toFree x.1 with _ | g
  · rw [h] at hy
    exact absurd hy (Finset.notMem_empty _)
  · rw [h] at hy
    obtain ⟨h1, h2⟩ := toFree_spec (K := K) p q h
    obtain ⟨h3, h4⟩ := backLetter_spec (K := K) p q g y hy
    exact ⟨h3.trans h1.symm, h4.trans h2.symm⟩

end W1Infinity.BRST.Hook.CosetBound
