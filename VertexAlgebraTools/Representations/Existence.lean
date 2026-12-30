module

public import VertexAlgebraTools.Representations.RationalForms
public import VertexAlgebraTools.Representations.HookDiagrams

/-!
# Existence of the representations labelled by Young diagrams, and classification

Let the index set `I` have `M` even elements `e_0, …, e_{M-1}` and `L` odd elements `o_0, …, o_{L-1}`. A Young diagram
belongs to the `(M|L)`-hook if it does not contain the cell in the row `M` and the column `L`, counted from zero
(`InHook`). The field has characteristic zero.

* `exists_isCovariant`: **for every Young diagram `l` in the `(M|L)`-hook there is a representation of covariant type
  `l`** with a finite basis, and its dual is of contravariant type `l` (`exists_isContravariant` in
  `Representations.SchurLemma`). The labels are those of Sergeev, Mat. Sb. 123 (1984) 422, and of Berele and Regev, Adv.
  Math. 64 (1987) 118.
* `isCovariant_iff_evenOdd`, `isContravariant_iff_evenOdd`: the definition of the types in terms of the standard order
  of the indices, in which all even indices come first.
* `IsCovariant.exists_embedding`: every representation of covariant type is a subrepresentation of a representation
  with a finite basis, a positive rational form and nonnegative weights. In particular it has a finite basis and
  nonnegative weights (`IsCovariant.finite`, `IsCovariant.wt_nonneg`).
* `IsIrreducible.exists_isCovariant`: **every irreducible representation with a finite basis and nonnegative weights is
  of covariant type `l`** for a Young diagram `l` in the hook.

*Proof of the existence*, by induction on the number of the cells of `l`. The basis vectors of the defining
representation `V` are denoted like the indices. For the empty diagram one takes the symmetric power `Sym^0(V)`. If `l`
has more than `L` columns, let `l'` be the diagram without the column `L`. The length `c` of this column is at most `M`,
because `l` belongs to the hook. Let `v` be a highest vector of the representation of type `l'` for the order in which
all even indices come first. Such a vector exists by the theorem on orders and readings. The vector `e_0 ∧ ⋯ ∧ e_{c-1}`
of the exterior power `Λ^c(V)` is a highest vector for this order, and the weight of `v ⊗ (e_0 ∧ ⋯ ∧ e_{c-1})` is the
reading of `l`. If `l` has at most `L` columns, let `l'` be the diagram without the first row, and let `k ≤ L` be the
length of this row. Now one takes the order in which all odd indices come first, and the vector `o_0 ⋯ o_{k-1}` of the
symmetric power `Sym^k(V)`. In both cases the highest vector of the tensor product generates an irreducible
subrepresentation, because the tensor product has a positive rational form.

*Proof of the classification.* The weight `w` of a highest vector for the order in which all even indices come first is
weakly decreasing on the even indices and on the odd indices (`IsHighest.le_of_eq`). Suppose that `s` odd indices have a
positive weight. They are the first ones among the odd indices, and one can move the last even index past them by `s`
odd reflections. Each of them lowers the weight of the last even index by one, and in the end the weight is not
negative. So the weight of the last even index is at least `s`. This says that `w` is the reading of a diagram
(`exists_hookDiagram`).

*Source.* The highest weights for the order with all even indices first are in N. I. Stoilova and J. Van der Jeugt,
arXiv:1004.2381, (2.17)–(2.21).
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open LinearOPE

universe u

namespace GlRep

variable {K : Type*} [Field K] [CharZero K] {I : Type u} [DecidableEq I] [Fintype I] {p : I → Parity}

/-! ### Highest vectors in symmetric powers -/

section Monomials

/-- **A monomial is a highest vector** of the symmetric power for a given order, if the following holds: whenever a
variable `e_y` occurs in the monomial, all indices `x` before `y` are odd, and `e_x` occurs too. The weight is the
exponent of the monomial. -/
theorem isHighest_monomial {o : List I} (ho : IsOrder o) {b : ℕ} (m : SymIndex p b)
    (h : ∀ x y, o.idxOf x < o.idxOf y → m.1 y ≠ 0 → p x = .odd ∧ m.1 x ≠ 0) :
    (sym K p b).IsHighest o (fun i => m.1 i) (Finsupp.single m 1) := by
  refine ⟨fun h1 => one_ne_zero (Finsupp.single_eq_zero.mp h1), hasWeight_iff.mpr fun j hj => ?_,
    ho.pairwise_iff.mpr fun x y hxy => ?_⟩
  · have h1 : j = m := by
      by_contra h1
      exact hj (Finsupp.single_eq_of_ne h1)
    rw [h1]
    exact funext (sym_wt m)
  · rw [op_single, one_smul]
    ext m'
    by_contra h1
    obtain ⟨-, h2, h3⟩ := of_sym_act_ne_zero h1
    obtain ⟨h4, h5⟩ := h x y hxy h2
    exact h5 (h3 h4 fun e => hxy.ne (congrArg (fun z => o.idxOf z) e))

omit [CharZero K] [Field K] in
/-- The product of the variables `e_i`, `i ∈ A`, for a list `A` of different indices is a monomial. Its degree is the
length of the list. -/
theorem isSymIndex_indicator {A : List I} (hA : A.Nodup) :
    IsSymIndex p A.length (fun i => if i ∈ A then 1 else 0) := by
  refine ⟨fun i _ => ?_, ?_⟩
  · dsimp only
    split_ifs <;> omega
  · rw [← List.toFinset_card_of_nodup hA, Finset.sum_boole, Nat.cast_id]
    exact congrArg Finset.card (by ext i; simp)

/-- If the first indices `A` of an order are odd, then the product of their variables is a highest vector of the
symmetric power for this order. -/
private theorem isHighest_indicator {A B : List I} (ho : IsOrder (A ++ B)) (hA : ∀ i ∈ A, p i = .odd)
    (hA' : A.Nodup) : (sym K p A.length).IsHighest (A ++ B) (fun i => ((if i ∈ A then 1 else 0 : ℕ) : ℤ))
      (Finsupp.single ⟨_, isSymIndex_indicator hA'⟩ 1) := by
  have h1 := isHighest_monomial (K := K) (p := p) ho ⟨_, isSymIndex_indicator hA'⟩ fun x y hxy hy => ?_
  · exact h1
  · have hy' : y ∈ A := by
      by_contra h
      exact hy (ite_eq_right h)
    have hx : x ∈ A := by
      by_contra h
      rw [List.idxOf_append_of_mem hy', List.idxOf_append_of_notMem h] at hxy
      have h2 := List.idxOf_lt_length_of_mem hy'
      omega
    exact ⟨hA x hx, by dsimp only; rw [ite_eq_left hx]; exact one_ne_zero⟩

end Monomials

/-! ### Existence -/

section Existence

variable (K p) in
/-- There is a balanced representation with a finite basis, a positive rational form and nonnegative weights that
contains a highest vector whose weight is the reading of `l` along one order. -/
private def Realized (l : YoungDiagram) : Prop :=
  ∃ (J : Type u) (_ : Finite J) (τ : GlRep K p J), τ.HasRationalForm ∧ τ.IsBalanced ∧ (∀ j i, 0 ≤ τ.wt j i) ∧
    ∃ o v, IsOrder o ∧ τ.IsHighest o (fun i => diagramReading p l o i) v

/-- A highest vector as in `Realized` generates a subrepresentation of covariant type `l`. -/
private theorem Realized.exists_subrep {l : YoungDiagram} (hl : InHook p l) (h : Realized K p l) :
    ∃ (n : ℕ) (X : GlRep K p (Fin n)) (J : Type u) (_ : Finite J) (τ : GlRep K p J)
      (f : (Fin n →₀ K) →ₗ[K] (J →₀ K)), X.IsCovariant l ∧ τ.HasRationalForm ∧ τ.IsBalanced ∧
        (∀ j i, 0 ≤ τ.wt j i) ∧ X.IsHom τ f ∧ Function.Injective f := by
  obtain ⟨J, hJ, τ, h1, h2, h3, o, v, ho, hv⟩ := h
  obtain ⟨n, X, f, hf, hr, hfh, -⟩ := h2.exists_subrep (τ.isInvariant_gen v)
  obtain ⟨x, hx⟩ : v ∈ LinearMap.range f := hr ▸ τ.mem_gen v
  exact ⟨n, X, J, hJ, τ, f, ⟨(isIrreducible_iff_range hfh.map_op hf).mpr (hr ▸ h1.isIrreducibleOn_gen ho hv), o, ho,
    (diagramRest_eq_bot_iff_inHook ho).mpr hl, x, (hx ▸ hv).of_map hfh.map_op hf⟩, h1, h2, h3, hfh, hf⟩

/-- The step of the induction. Suppose that the property holds for `l'`, and that a representation `σ` with the same
properties has a highest vector whose weight is the difference of the readings of `l` and `l'` along the same order.
Then the property holds for `l`: one takes the tensor product with `σ`. -/
private theorem Realized.step {l l' : YoungDiagram} (hl' : InHook p l') (h : Realized K p l') {o : List I}
    (ho : IsOrder o) {J' : Type u} [Finite J'] {σ : GlRep K p J'} (h1 : σ.HasRationalForm) (h2 : σ.IsBalanced)
    (h3 : ∀ j i, 0 ≤ σ.wt j i) {w : I → ℤ} {z : J' →₀ K} (hz : σ.IsHighest o w z)
    (hw : ∀ i, (diagramReading p l o i : ℤ) = diagramReading p l' o i + w i) : Realized K p l := by
  obtain ⟨n, X, J, _, τ, f, h4, h5, h6, h7, h8, h9⟩ := h.exists_subrep hl'
  obtain ⟨-, v, hv⟩ := h4.exists_isHighest ho
  have h10 := GlRep.IsHighest.coordTensor (hv.map h8.map_op fun h => hv.ne_zero ((map_eq_zero_iff f h9).mp h)) hz
  refine ⟨J × J', inferInstance, τ.tensor σ, h5.tensor h1, h6.tensor h2, fun j i => add_nonneg (h7 _ _) (h3 _ _), o,
    coordTensor (f v) z, ho, ?_⟩
  convert h10 using 1
  funext i
  exact hw i

/-- **Highest vectors in exterior and symmetric powers.** Let `A = (a_1, …, a_k)` be the first indices of an order, and
suppose that they have the same parity `q`. For even `q` the vector `e_{a_1} ∧ ⋯ ∧ e_{a_k}` of the exterior power
`Λ^k(V)`, that is, of the symmetric power for the opposite parities, is a highest vector for this order. For odd `q` the
same holds for the vector `e_{a_1} ⋯ e_{a_k}` of the symmetric power `Sym^k(V)`. The weight has the value one for the
indices in `A` and zero for the others. The representation `σ` in the statement is this power. It has a positive
rational form, it is balanced, and its weights are not negative. -/
theorem exists_isHighest_diagramStrip {A B : List I} (ho : IsOrder (A ++ B)) {q : Parity} (hq : ∀ i ∈ A, p i = q) :
    ∃ (σ : GlRep K p (SymIndex (fun i => p i + q + .odd) A.length))
      (z : SymIndex (fun i => p i + q + .odd) A.length →₀ K),
      σ.HasRationalForm ∧ σ.IsBalanced ∧ (∀ j i, 0 ≤ σ.wt j i) ∧
        (∀ x, σ.op x = (sym K (fun i => p i + q + .odd) A.length).op x) ∧
          σ.IsHighest (A ++ B) (fun i => ((if i ∈ A then 1 else 0 : ℕ) : ℤ)) z := by
  have hA : A.Nodup := (List.nodup_append.mp ho.nodup).1
  have h1 := isHighest_indicator (K := K) (p := fun i => p i + q + .odd) ho
    (fun i hi => by rw [hq i hi, Parity.add_self]; rfl) hA
  have h2 : ∀ a b, p a + q + .odd + (p b + q + .odd) = p a + p b := fun a b => by
    cases p a <;> cases p b <;> cases q <;> rfl
  refine ⟨(sym K _ A.length).changeParity h2, _, (hasRationalForm_sym _).changeParity _, ?_, fun m i => ?_,
    fun _ => rfl, h1.ne_zero, fun i => ?_, h1.raise⟩
  · cases q
    · exact isBalanced_sym_changeParity (fun i => by rw [Parity.add_even]) _ _
    · obtain ⟨q, hq⟩ := isBalanced_sym (K := K) (p := fun i => p i + .odd + .odd) A.length
      have h3 : (fun i => p i + .odd + .odd) = p := funext fun i => by cases p i <;> rfl
      exact ⟨q, fun m => (hq m).trans (congrArg (fun p' : I → Parity => q + weightParity p'
        ((sym K (fun i => p i + .odd + .odd) A.length).wt m)) h3)⟩
  · change 0 ≤ (sym K (fun i => p i + q + .odd) A.length).wt m i
    rw [sym_wt]
    exact Int.natCast_nonneg _
  · have h3 := h1.weight i
    push_cast at h3 ⊢
    exact h3

/-- The property `Realized` holds for all diagrams in the hook, by induction on the number of the cells. -/
private theorem realized (l : YoungDiagram) (hl : InHook p l) : Realized K p l := by
  induction hn : l.card using Nat.strong_induction_on generalizing l with
  | _ n ih =>
  by_cases h0 : l = ⊥
  · -- the empty diagram
    subst h0
    have h2 : IsSymIndex p 0 (fun _ => 0) := ⟨fun _ _ => Nat.zero_le _, by simp⟩
    refine ⟨SymIndex p 0, inferInstance, sym K p 0, hasRationalForm_sym _, isBalanced_sym _, fun m i => ?_, evenOdd p,
      Finsupp.single ⟨_, h2⟩ 1, isOrder_evenOdd p, ?_⟩
    · rw [sym_wt]
      exact Int.natCast_nonneg _
    · have h3 := isHighest_monomial (K := K) (p := p) (isOrder_evenOdd p) ⟨_, h2⟩ fun x y _ h => absurd rfl h
      convert h3 using 1
      funext i
      rw [diagramReading_bot]
  · obtain ⟨l', A, B, q, hl', ho, hA, hq, hr, hc⟩ := exists_diagramStrip hl h0
    have h1 : 0 < A.length := List.length_pos_iff.mpr hA
    obtain ⟨σ, z, h2, h3, h4, -, h5⟩ := exists_isHighest_diagramStrip (K := K) ho hq
    exact (ih _ (by omega) l' hl' rfl).step hl' ho h2 h3 h4 h5 fun i => by rw [hr i]; push_cast; rfl

variable (K) in
/-- **Existence.** For every Young diagram `l` in the hook there is a representation of covariant type `l`. It has a
finite basis. -/
theorem exists_isCovariant {l : YoungDiagram} (hl : InHook p l) :
    ∃ (n : ℕ) (ρ : GlRep K p (Fin n)), ρ.IsCovariant l := by
  obtain ⟨n, X, -, -, -, -, h, -⟩ := (realized (K := K) l hl).exists_subrep hl
  exact ⟨n, X, h⟩

variable {J : Type*} {ρ : GlRep K p J} {l : YoungDiagram}

omit [CharZero K] in
/-- If there is a representation of covariant type `l`, then `l` belongs to the hook. -/
theorem IsCovariant.inHook (h : ρ.IsCovariant l) : InHook p l := by
  obtain ⟨-, o, ho, h1, -⟩ := h
  exact (diagramRest_eq_bot_iff_inHook ho).mp h1

omit [CharZero K] in
/-- If there is a representation of contravariant type `l`, then `l` belongs to the hook. -/
theorem IsContravariant.inHook (h : ρ.IsContravariant l) : InHook p l := (isContravariant_iff.mp h).inHook

/-- **The covariant type in terms of the standard order**, in which all even indices come first. The reading of `l`
along this order gives to the even index `e_i` the length of the row `i`, and to the odd index `o_j` the number of the
cells of the column `j` below the first `M` rows, where `M` is the number of the even indices
(`diagramReading_evenOdd_even`, `diagramReading_evenOdd_odd`). -/
theorem isCovariant_iff_evenOdd : ρ.IsCovariant l ↔ ρ.IsIrreducible ∧ InHook p l ∧
    ∃ v, ρ.IsHighest (evenOdd p) (fun i => diagramReading p l (evenOdd p) i) v := by
  have ho := isOrder_evenOdd p
  exact ⟨fun h => ⟨h.1, h.inHook, (h.exists_isHighest ho).2⟩,
    fun ⟨h1, h2, v, hv⟩ => ⟨h1, _, ho, (diagramRest_eq_bot_iff_inHook ho).mpr h2, v, hv⟩⟩

/-- **The contravariant type in terms of the standard order**, in which all even indices come first. The weight of the
lowest vector is minus the reading of `l`. -/
theorem isContravariant_iff_evenOdd : ρ.IsContravariant l ↔ ρ.IsIrreducible ∧ InHook p l ∧
    ∃ v, ρ.IsLowest (evenOdd p) (fun i => -(diagramReading p l (evenOdd p) i : ℤ)) v := by
  have ho := isOrder_evenOdd p
  exact ⟨fun h => ⟨h.1, h.inHook, (h.exists_isLowest ho).2⟩,
    fun ⟨h1, h2, v, hv⟩ => ⟨h1, _, ho, (diagramRest_eq_bot_iff_inHook ho).mpr h2, v, hv⟩⟩

/-- **Embedding.** Every representation of covariant type is a subrepresentation of a balanced representation with a
finite basis, a positive rational form and nonnegative weights. -/
theorem IsCovariant.exists_embedding (h : ρ.IsCovariant l) :
    ∃ (L : Type u) (_ : Finite L) (τ : GlRep K p L) (f : (J →₀ K) →ₗ[K] (L →₀ K)), τ.HasRationalForm ∧ τ.IsBalanced ∧
      (∀ j i, 0 ≤ τ.wt j i) ∧ ρ.IsHom τ f ∧ Function.Injective f := by
  obtain ⟨n, X, L, hL, τ, f, h1, h2, h3, h4, h5, h6⟩ := (realized (K := K) l h.inHook).exists_subrep h.inHook
  obtain ⟨q, g, hg⟩ := h.exists_equivalent h1
  exact ⟨L, hL, τ.shift q, f ∘ₗ g.toLinearMap, h2.shift q, h3.shift q, h4, (h5.shift q).comp hg, h6.comp g.injective⟩

/-- A representation of covariant type has a finite basis. -/
theorem IsCovariant.finite (h : ρ.IsCovariant l) : Finite J := by
  obtain ⟨n, X, hX⟩ := exists_isCovariant K h.inHook
  obtain ⟨q, g, -⟩ := h.exists_equivalent hX
  have h1 : Module.Finite K (J →₀ K) := Module.Finite.equiv g.symm
  exact (Module.Finite.finite_basis (Finsupp.basisSingleOne (R := K) (ι := J)))

/-- The weights of a representation of covariant type are not negative. -/
theorem IsCovariant.wt_nonneg (h : ρ.IsCovariant l) (j : J) (i : I) : 0 ≤ ρ.wt j i := by
  obtain ⟨L, -, τ, f, -, -, h1, h2, h3⟩ := h.exists_embedding
  obtain ⟨k, hk⟩ := Finsupp.ne_iff.mp fun h4 : f (Finsupp.single j 1) = 0 =>
    one_ne_zero (Finsupp.single_eq_zero.mp ((map_eq_zero_iff f h3).mp h4))
  have h4 : τ.HasWeight (ρ.wt j) (f (Finsupp.single j 1)) := (hasWeight_single j 1).map h2.map_op
  rw [← hasWeight_iff.mp h4 k hk]
  exact h1 k i

end Existence

/-! ### Classification -/

section Classification

variable {J : Type*} {ρ : GlRep K p J}

omit [CharZero K] [DecidableEq I] [Fintype I] in
/-- The decomposition of a list into the first `k` entries, the entries `k` and `k + 1`, and the rest. -/
private theorem list_split (o : List I) {k : ℕ} (hk : k + 1 < o.length) :
    o = o.take k ++ o[k] :: o[k + 1] :: o.drop (k + 2) := by
  conv_lhs => rw [← List.take_append_drop k o]
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hk]

omit [Fintype I] in
/-- The weight of a highest vector does not increase from one entry of the order to the next one, if both have the same
parity. -/
private theorem weight_antitone [Finite J] {o : List I} (ho : IsOrder o) {w : I → ℤ} {v : J →₀ K}
    (hv : ρ.IsHighest o w v) {k : ℕ} (hk : k + 1 < o.length) (hp : p o[k] = p o[k + 1]) : w o[k + 1] ≤ w o[k] := by
  have h1 := list_split o hk
  exact IsHighest.le_of_eq (h1 ▸ hv) (h1 ▸ ho) hp

omit [Fintype I] in
/-- Suppose that all weights of the representation are nonnegative, and that in an order the even index `e` is followed
by a list `B` of odd indices for which the weight `w` of a highest vector is positive. Then `w_e` is at least the length
of `B`. -/
private theorem length_le (hw : ∀ j i, 0 ≤ ρ.wt j i) {e : I} (he : p e = .even) (B C : List I) :
    ∀ (A : List I) (w : I → ℤ) (v : J →₀ K), IsOrder (A ++ e :: (B ++ C)) → ρ.IsHighest (A ++ e :: (B ++ C)) w v →
      (∀ b ∈ B, p b = .odd ∧ 0 < w b) → (B.length : ℤ) ≤ w e := by
  induction B with
  | nil =>
    intro A w v _ hv _
    obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hv.ne_zero
    rw [← hasWeight_iff.mp hv.weight j hj]
    exact hw j e
  | cons b B ih =>
    intro A w v ho hv hB
    obtain ⟨hb, hb0⟩ := hB b List.mem_cons_self
    have hne : p e ≠ p b := by rw [he, hb]; exact Parity.noConfusion
    have h0 : 0 ≤ w e := by
      obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hv.ne_zero
      rw [← hasWeight_iff.mp hv.weight j hj]
      exact hw j e
    -- the odd reflection that exchanges `e` and `b`
    have h1 := hv.swap_of_ne (l₁ := A) (l₂ := B ++ C) ho hne (by omega)
    have ho' := ho.swap (l₁ := A) (l₂ := B ++ C)
    have h2 : A ++ b :: e :: (B ++ C) = (A ++ [b]) ++ e :: (B ++ C) := by simp
    rw [h2] at h1 ho'
    have hnd := ho.nodup
    rw [List.nodup_append] at hnd
    have hnd1 := hnd.2.1
    rw [List.cons_append, List.nodup_cons, List.nodup_cons, List.mem_cons, not_or, List.mem_append, not_or,
      List.mem_append, not_or] at hnd1
    obtain ⟨⟨h3, h4, -⟩, ⟨h5, -⟩, -⟩ := hnd1
    have h6 := ih (A ++ [b]) _ _ ho' h1 fun c hc => by
      refine ⟨(hB c (List.mem_cons_of_mem _ hc)).1, ?_⟩
      have h7 := (hB c (List.mem_cons_of_mem _ hc)).2
      have h8 : c ≠ e := fun h => h4 (h ▸ hc)
      have h9 : c ≠ b := fun h => h5 (h ▸ hc)
      rw [ite_eq_right h8, ite_eq_right h9]
      omega
    rw [ite_eq_left rfl, ite_eq_right h3] at h6
    rw [List.length_cons]
    push_cast
    omega

/-- **Classification.** Every irreducible representation with a finite basis and nonnegative weights is of covariant
type `l` for a Young diagram `l`. (The diagram belongs to the hook by `IsCovariant.inHook`.) -/
theorem IsIrreducible.exists_isCovariant [Finite J] (hρ : ρ.IsIrreducible) (hw : ∀ j i, 0 ≤ ρ.wt j i) :
    ∃ l, ρ.IsCovariant l := by
  have ho := isOrder_evenOdd p
  obtain ⟨w, v, -, hv⟩ := ρ.exists_isHighest ho (S := ⊤) (fun h => by
    obtain ⟨j⟩ := hρ.1
    have h1 : Finsupp.single j (1 : K) ∈ (⊤ : Submodule K (J →₀ K)) := Submodule.mem_top
    rw [h, Submodule.mem_bot, Finsupp.single_eq_zero] at h1
    exact one_ne_zero h1) (fun _ _ _ => Submodule.mem_top) fun _ _ _ _ _ => Submodule.mem_top
  have h0 : ∀ i, 0 ≤ w i := fun i => by
    obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hv.ne_zero
    rw [← hasWeight_iff.mp hv.weight j hj]
    exact hw j i
  have hN : (parList p .even).length = evenCount p := length_parList_even
  have hL : (parList p .odd).length = oddCount p := length_parList_odd
  have hlen : (evenOdd p).length = evenCount p + oddCount p := by rw [evenOdd, List.length_append, hN, hL]
  have he : ∀ k (hk : k < evenCount p), (evenOdd p)[k]'(by omega) = (parList p .even)[k]'(by omega) := fun k hk =>
    List.getElem_append_left (by omega)
  have hod : ∀ k (hk : k < oddCount p),
      (evenOdd p)[evenCount p + k]'(by omega) = (parList p .odd)[k]'(by omega) :=
    fun k hk => by
      simp only [evenOdd]
      rw [List.getElem_append_right (by omega)]
      congr 1
      omega
  -- the values `r k` of the weight for the even indices, and the values `c k` for the odd indices
  let r : ℕ → ℕ := fun k => if h : k < evenCount p then (w ((parList p .even)[k]'(by omega))).toNat else 0
  let c : ℕ → ℕ := fun k => if h : k < oddCount p then (w ((parList p .odd)[k]'(by omega))).toNat else 0
  have hr : ∀ k (h : k < evenCount p), (r k : ℤ) = w ((parList p .even)[k]'(by omega)) := fun k h => by
    simp only [r, h, dite_true]
    exact Int.toNat_of_nonneg (h0 _)
  have hc : ∀ k (h : k < oddCount p), (c k : ℤ) = w ((parList p .odd)[k]'(by omega)) := fun k h => by
    simp only [c, h, dite_true]
    exact Int.toNat_of_nonneg (h0 _)
  have hr1 : ∀ k, k + 1 < evenCount p → r (k + 1) ≤ r k := fun k hk => by
    have h1 := weight_antitone ho hv (k := k) (by omega) (by
      rw [he k (by omega), he (k + 1) hk, par_getElem_parList (p := p), par_getElem_parList (p := p)])
    rw [he k (by omega), he (k + 1) hk, ← hr k (by omega), ← hr (k + 1) hk] at h1
    exact_mod_cast h1
  have hc1 : ∀ k, k + 1 < oddCount p → c (k + 1) ≤ c k := fun k hk => by
    have h1 := weight_antitone ho hv (k := evenCount p + k) (by omega) (by
      have h2 := hod (k + 1) hk
      rw [hod k (by omega)]
      simp only [← Nat.add_assoc] at h2
      rw [h2, par_getElem_parList (p := p), par_getElem_parList (p := p)])
    have h2 := hod (k + 1) hk
    simp only [← Nat.add_assoc] at h2
    rw [hod k (by omega), h2, ← hc k (by omega), ← hc (k + 1) hk] at h1
    exact_mod_cast h1
  have hr2 : ∀ i i', i ≤ i' → i' < evenCount p → r i' ≤ r i := fun i i' h => by
    induction i', h using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ k _ ih => exact fun hk => (hr1 k hk).trans (ih (by omega))
  have hc2 : ∀ i i', i ≤ i' → i' < oddCount p → c i' ≤ c i := fun i i' h => by
    induction i', h using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ k _ ih => exact fun hk => (hc1 k hk).trans (ih (by omega))
  -- the weight of the last even index is at least the number of the odd indices with positive weight
  have hrc : ∀ i j, i < evenCount p → j < oddCount p → 0 < c j → j < r i := fun i j hi hj hj0 => by
    have hN0 : evenCount p - 1 < (parList p .even).length := by omega
    have h1 : evenOdd p = (parList p .even).take (evenCount p - 1) ++ (parList p .even)[evenCount p - 1] ::
        ((parList p .odd).take (j + 1) ++ (parList p .odd).drop (j + 1)) := by
      rw [List.take_append_drop, evenOdd]
      conv_lhs => rw [← List.take_append_drop (evenCount p - 1) (parList p .even)]
      rw [List.drop_eq_getElem_cons hN0, List.drop_eq_nil_of_le (by omega), List.append_assoc]
      rfl
    have h2 := length_le hw (mem_parList.mp (List.getElem_mem hN0)) _ _ _ w v (h1 ▸ ho) (h1 ▸ hv) fun b hb => by
      refine ⟨mem_parList.mp (List.mem_of_mem_take hb), ?_⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
      rw [List.length_take] at hk
      rw [List.getElem_take, ← hc k (by omega)]
      have h3 := hc2 k j (by omega) hj
      omega
    rw [List.length_take, ← hr _ (by omega)] at h2
    have h3 := hr2 i (evenCount p - 1) (by omega) (by omega)
    omega
  -- the diagram with the rows `r k` and with `c k` cells in the column `k` below the first `M` rows
  obtain ⟨l, h1, h2, h3⟩ := exists_hookDiagram hr1 hc1 hrc
  refine ⟨l, hρ, evenOdd p, ho, (diagramRest_eq_bot_iff_inHook ho).mpr h1, v, ?_⟩
  convert hv using 1
  funext i
  revert i
  refine forall_index (p := p) (fun k hk => ?_) fun k hk => ?_
  · rw [diagramReading_evenOdd_even, h2 k (by omega), hr k (by omega)]
  · rw [diagramReading_evenOdd_odd, h3 k (by omega), hc k (by omega)]

end Classification

end GlRep

end VertexAlgebraTools
