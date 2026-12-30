module

public import VertexAlgebraTools.Representations.PolynomialRepresentations

/-!
# The Pieri rule for `𝔤𝔩(M|L)`

Let `I` be an index set with `M` even and `L` odd indices. Let `ρ` be a representation of `𝔤𝔩(I)` of covariant type `r`,
and `Sym^b(V)` a symmetric power of the defining representation. The field has characteristic zero.

* `IsCovariant.tensor_sym`: **the tensor product `ρ ⊗ Sym^b(V)` is a direct sum of representations of covariant types
  `s`, without repetition. All these diagrams `s` arise from `r` by adding a horizontal strip of `b` cells**: `r ⊆ s`,
  and `s` has in every column at most one cell more than `r`.

That every such diagram `s` in the hook occurs is a separate theorem, `IsCovariant.mem_of_tensor_sym` in
`VertexAlgebraTools.Representations.PieriExistence`.

*Proof.* The tensor product is polynomial, so it is a direct sum of representations of covariant types. For an order of
the indices let `u` be a highest vector of a summand of type `s`. It is determined by its leading component `v ⊗ z`,
where `v` is the highest vector of `ρ` and `z ≠ 0` a vector of `Sym^b(V)`. The weight of `z` is the difference of the
readings of `s` and `r`. A weight of `Sym^b(V)` occurs only once, so `u` is determined by `s` up to a factor, and there
are no repetitions.

The weights of `Sym^b(V)` are nonnegative, their sum is `b`, and they are at most one for the odd indices. If all odd
indices come first, this gives the condition for the first `L` columns. The other columns have cells only in the first
`M` rows. If all even indices come first, the condition `s_{i+1} ≤ r_i` for these rows is obtained as follows. Let `F`
be the matrix unit that maps the even basis vector `e_i` to `e_{i+1}`. Then `F^(m+1) u = 0` for `m = s_i - s_{i+1}`. The
component `z` satisfies the same equation, because `v` does not occur in the image of `F` on `ρ`. On the other hand
`F^k z ≠ 0` as long as `k` is at most the exponent `s_i - r_i` of `e_i` in the monomial `z`. So `s_i - r_i ≤ m`.

*Sources.* This is a case of the Littlewood–Richardson rule for the tensor products of these representations, see
T. Heidersdorf, arXiv:1406.0444, §1. For `b = 1` it is (2.6) of E. Mukhin, B. Vicedo and C. A. S. Young,
arXiv:1404.3526.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open LinearOPE

universe u

namespace GlRep

variable {K : Type*} [Field K] [CharZero K] {I : Type u} [DecidableEq I] [Fintype I] {p : I → Parity} {J J' : Type*}
  {ρ : GlRep K p J} {σ : GlRep K p J'}

/-! ### Weights and powers of matrix units on monomials -/

section Monomials

variable {b : ℕ}

/-- A weight vector of the symmetric power is a multiple of a monomial. -/
private theorem exists_monomial {w : I → ℤ} {z : SymIndex p b →₀ K} (hz : (sym K p b).HasWeight w z) (h0 : z ≠ 0) :
    ∃ (m : SymIndex p b) (c : K), c ≠ 0 ∧ z = Finsupp.single m c ∧ ∀ i, w i = m.1 i := by
  obtain ⟨m, hm⟩ := Finsupp.ne_iff.mp h0
  have h1 : ∀ m', z m' ≠ 0 → ∀ i, w i = m'.1 i := fun m' hm' i => by
    rw [← hasWeight_iff.mp hz m' hm', sym_wt]
  refine ⟨m, z m, hm, ?_, h1 m hm⟩
  ext m'
  by_cases h2 : m' = m
  · rw [h2, Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne h2]
    by_contra h3
    refine h2 (Subtype.ext (funext fun i => ?_))
    have h4 := (h1 m' h3 i).symm.trans (h1 m hm i)
    exact_mod_cast h4

/-- Two weight vectors of the symmetric power with the same weight are proportional. -/
private theorem exists_smul_eq {w : I → ℤ} {z z' : SymIndex p b →₀ K} (hz : (sym K p b).HasWeight w z)
    (hz' : (sym K p b).HasWeight w z') (h0 : z ≠ 0) : ∃ c : K, z' = c • z := by
  by_cases h0' : z' = 0
  · exact ⟨0, by rw [h0', zero_smul]⟩
  · obtain ⟨m, c, hc, rfl, h1⟩ := exists_monomial hz h0
    obtain ⟨m', c', -, rfl, h2⟩ := exists_monomial hz' h0'
    have h3 : m' = m := Subtype.ext (funext fun i => by exact_mod_cast (h2 i).symm.trans (h1 i))
    refine ⟨c' / c, ?_⟩
    rw [h3, Finsupp.smul_single, smul_eq_mul, div_mul_cancel₀ _ hc]

/-- Let `x ≠ y` be indices, where `x` is even. The power `E_xy^k` of the matrix unit, which replaces `k` factors `e_y`
by `e_x`, does not annihilate a monomial in which the exponent of `e_y` is at least `k`. -/
private theorem pow_op_monomial_ne_zero {x y : I} (hxy : x ≠ y) (hx : p x = .even) (k : ℕ) (m : SymIndex p b)
    (hk : k ≤ m.1 y) {c : K} (hc : c ≠ 0) : ((sym K p b).op (x, y) ^ k) (Finsupp.single m c) ≠ 0 := by
  induction k generalizing m c with
  | zero => simpa using hc
  | succ k ih =>
    have hy : m.1 y ≠ 0 := by omega
    have hx' : p x ≠ .odd := fun h => by rw [hx] at h; exact Parity.noConfusion h
    -- the new monomial
    have h1 : IsSymIndex p b (m.1 - Pi.single y 1 + Pi.single x 1) := m.2.sub_add hy fun h => absurd h hx'
    have h2 : (sym K p b).op (x, y) (Finsupp.single m c) =
        Finsupp.single ⟨_, h1⟩ (c * (sym K p b).act (x, y) m ⟨_, h1⟩) := by
      rw [op_single]
      ext m'
      rw [Finsupp.smul_apply, smul_eq_mul]
      by_cases h3 : m' = ⟨_, h1⟩
      · rw [h3, Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne h3]
        by_contra h4
        exact h3 (Subtype.ext (of_sym_act_ne_zero (right_ne_zero_of_mul h4)).1)
    rw [pow_succ, mul_apply_eq_comp, h2]
    refine ih _ ?_ (mul_ne_zero hc (sym_act_ne_zero hxy rfl hy fun h => absurd h hx'))
    dsimp only
    rw [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hxy)]
    omega

end Monomials

/-! ### The types of the summands -/

section Pieri

variable {r s : YoungDiagram} {b : ℕ}

/-- **The leading component.** Let `ρ` be of covariant type `r`, and let `u` be a highest vector of `ρ ⊗ Sym^b(V)` for
an order, whose weight is the reading of a diagram `s`. There is a basis vector `j` of `ρ` that does not occur in the
images of the matrix units `E_yx` with `x` before `y`, such that the component of `u` with the first factor `j` is a
multiple `c e^m ≠ 0` of a monomial. The reading of `s` is the sum of the reading of `r` and of the exponent `m`. -/
private theorem exists_exponent [Finite J] (hρ : ρ.IsCovariant r) {o : List I} (ho : IsOrder o)
    {u : J × SymIndex p b →₀ K} (hu : (ρ.tensor (sym K p b)).IsHighest o (fun i => diagramReading p s o i) u) :
    ∃ (j : J) (m : SymIndex p b) (c : K), c ≠ 0 ∧ sliceR (Finsupp.lapply j) u = Finsupp.single m c ∧
      (∀ x y, o.idxOf x < o.idxOf y → ∀ v, ρ.op (y, x) v j = 0) ∧
      ∀ i, diagramReading p s o i = diagramReading p r o i + m.1 i := by
  obtain ⟨-, v, hv⟩ := hρ.exists_isHighest ho
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hv.ne_zero
  have h1 : sliceR (Finsupp.lapply j) u ≠ 0 := fun h =>
    hu.ne_zero (hv.eq_zero_of_sliceR hρ.1 ho hj hu.weight hu.raise h)
  obtain ⟨m, c, hc, h2, h3⟩ := exists_monomial (hu.weight.sliceR j) h1
  refine ⟨j, m, c, hc, h2, fun x y hxy v' => hv.op_apply_eq_zero hρ.1 ho hj hxy v', fun i => ?_⟩
  have h4 := h3 i
  rw [hasWeight_iff.mp hv.weight j hj] at h4
  dsimp only at h4
  omega

/-- **The types of the summands.** Let `ρ` be of covariant type `r`, and let `σ` be a representation of covariant type
`s` that is contained in `ρ ⊗ Sym^b(V)`. Then `s` arises from `r` by adding a horizontal strip with `b` cells. -/
private theorem IsCovariant.isHorizontalStrip_of_tensor_sym (hρ : ρ.IsCovariant r) (hσ : σ.IsCovariant s)
    {f : (J' →₀ K) →ₗ[K] (J × SymIndex p b →₀ K)} (hf : ∀ x v, f (σ.op x v) = (ρ.tensor (sym K p b)).op x (f v))
    (hi : Function.Injective f) : IsHorizontalStrip r s ∧ s.card = r.card + b := by
  have := hρ.finite
  have hN : (parList p .even).length = evenCount p := length_parList_even
  have hL : (parList p .odd).length = oddCount p := length_parList_odd
  have key : ∀ {o : List I} (ho : IsOrder o) {v : J' →₀ K}, σ.IsHighest o (fun i => diagramReading p s o i) v →
      (ρ.tensor (sym K p b)).IsHighest o (fun i => diagramReading p s o i) (f v) := fun _ _ hv =>
    hv.map hf fun h => hv.ne_zero ((map_eq_zero_iff f hi).mp h)
  have heo := isOrder_evenOdd p
  have hoe := isOrder_oddEven p
  obtain ⟨-, v, hv⟩ := hσ.exists_isHighest heo
  obtain ⟨-, v', hv'⟩ := hσ.exists_isHighest hoe
  obtain ⟨j, m, c, hc, h1, h2, h3⟩ := exists_exponent hρ heo (key heo hv)
  obtain ⟨-, m', -, -, -, -, h3'⟩ := exists_exponent hρ hoe (key hoe hv')
  refine ⟨isHorizontalStrip_of_hook hσ.inHook (fun k hk => ?_) (fun k hk => ?_) fun k hk => ?_, ?_⟩
  · -- the columns, from the order with the odd indices first
    have h4 := h3' (parList p .odd)[k]
    rw [diagramReading_oddEven_odd, diagramReading_oddEven_odd] at h4
    have h5 := m'.2.1 _ (par_getElem_parList (p := p) (q := .odd) (k := k) (by omega))
    omega
  · -- the rows, from the order with the even indices first
    have h4 : k < evenCount p := by
      by_contra h4
      exact hρ.inHook (r.up_left_mem (not_lt.mp h4) le_rfl hk)
    have h5 := h3 ((parList p .even)[k]'(by omega))
    rw [diagramReading_evenOdd_even, diagramReading_evenOdd_even] at h5
    omega
  · -- the power of the matrix unit that maps `e_k` to `e_{k+1}`
    have hk1 : k + 1 < (parList p .even).length := by omega
    have hk0 : k < (parList p .even).length := by omega
    set x := (parList p .even)[k] with hx
    set y := (parList p .even)[k + 1] with hy
    have hpx : p x = .even := par_getElem_parList (p := p) hk0
    have hpy : p y = .even := par_getElem_parList (p := p) hk1
    have h4 : evenOdd p = (parList p .even).take k ++ x :: y :: ((parList p .even).drop (k + 2) ++ parList p .odd) := by
      rw [evenOdd]
      conv_lhs => rw [← List.take_append_drop k (parList p .even)]
      rw [List.drop_eq_getElem_cons hk0, List.drop_eq_getElem_cons hk1, List.append_assoc]
      rfl
    have h5 : diagramReading p s (evenOdd p) x = s.rowLen k := diagramReading_evenOdd_even s hk0
    have h6 : diagramReading p s (evenOdd p) y = s.rowLen (k + 1) := diagramReading_evenOdd_even s hk1
    have h7 : diagramReading p r (evenOdd p) x = r.rowLen k := diagramReading_evenOdd_even r hk0
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (s.rowLen_anti k (k + 1) (Nat.le_succ k))
    have h8 : (σ.op (y, x) ^ (n + 1)) v = 0 := by
      have h9 : σ.IsHighest ((parList p .even).take k ++ x :: y :: ((parList p .even).drop (k + 2) ++ parList p .odd))
          (fun i => diagramReading p s (evenOdd p) i) v := h4 ▸ hv
      exact (h9.swap_of_eq hσ.1 (h4 ▸ heo) (hpx.trans hpy.symm) (m := n) (by rw [h5, h6, hn]; push_cast; ring)).1
    have hidx : (evenOdd p).idxOf x < (evenOdd p).idxOf y := by
      rw [evenOdd, List.idxOf_append_of_mem (List.getElem_mem _), List.idxOf_append_of_mem (List.getElem_mem _),
        (nodup_parList _).idxOf_getElem, (nodup_parList _).idxOf_getElem]
      omega
    have hne : y ≠ x := fun h => by rw [h] at hidx; exact lt_irrefl _ hidx
    -- the leading component is annihilated by the same power
    have h9 : ∀ n u, sliceR (Finsupp.lapply j) (((ρ.tensor (sym K p b)).op (y, x) ^ n) u) =
        ((sym K p b).op (y, x) ^ n) (sliceR (Finsupp.lapply j) u) := fun n u => by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp, sliceR_tensor_op (h2 x y hidx), ih, pow_succ', mul_apply_eq_comp]
        dsimp only
        rw [hpx, hpy, Parity.add_self, Parity.koszulSign_even_left, one_smul]
    have h10 : ∀ n, ((ρ.tensor (sym K p b)).op (y, x) ^ n) (f v) = f ((σ.op (y, x) ^ n) v) := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, ← hf, pow_succ', mul_apply_eq_comp]
    have h11 := h9 (n + 1) (f v)
    rw [h10, h8, map_zero, map_zero, h1] at h11
    by_contra h12
    refine pow_op_monomial_ne_zero hne hpy (n + 1) m ?_ hc h11.symm
    have h13 := h3 x
    rw [h5, h7] at h13
    omega
  · -- the number of the cells
    have h4 := sum_diagramReading p heo.nodup s
    have h5 := sum_diagramReading p heo.nodup r
    have h6 : (evenOdd p).toFinset = Finset.univ := Finset.eq_univ_of_forall fun i => List.mem_toFinset.mpr (heo.mem i)
    have h7 : (⊥ : YoungDiagram).card = 0 := rfl
    rw [(diagramRest_eq_bot_iff_inHook heo).mpr hσ.inHook, h6, h7, add_zero] at h4
    rw [(diagramRest_eq_bot_iff_inHook heo).mpr hρ.inHook, h6, h7, add_zero] at h5
    rw [← h4, ← h5, ← m.2.2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => h3 i

/-- **There are no repetitions**: two highest vectors of `ρ ⊗ Sym^b(V)` with the same weight for the same order are
proportional, if `ρ` is of covariant type. -/
private theorem exists_smul_of_highest [Finite J] (hρ : ρ.IsCovariant r) {o : List I} (ho : IsOrder o) {w : I → ℤ}
    {u u' : J × SymIndex p b →₀ K} (hu : (ρ.tensor (sym K p b)).IsHighest o w u)
    (hu' : (ρ.tensor (sym K p b)).IsHighest o w u') : ∃ c : K, u' = c • u := by
  obtain ⟨-, v, hv⟩ := hρ.exists_isHighest ho
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hv.ne_zero
  have h1 : sliceR (Finsupp.lapply j) u ≠ 0 := fun h =>
    hu.ne_zero (hv.eq_zero_of_sliceR hρ.1 ho hj hu.weight hu.raise h)
  obtain ⟨c, hc⟩ := exists_smul_eq (hu.weight.sliceR j) (hu'.weight.sliceR j) h1
  refine ⟨c, sub_eq_zero.mp (hv.eq_zero_of_sliceR (σ := sym K p b) hρ.1 ho hj (w' := w) ?_ ?_ ?_)⟩
  · intro i
    rw [map_sub, map_smul, hu'.weight i, hu.weight i, smul_sub, smul_comm c]
  · refine (hu.raise.and hu'.raise).imp fun {a b} h => ?_
    rw [map_sub, map_smul, h.1, h.2, smul_zero, sub_zero]
  · rw [map_sub, map_smul, hc, sub_self]

/-- **The Pieri rule.** Let `ρ` be a representation of covariant type `r`. The tensor product with the symmetric power
`Sym^b(V)` of the defining representation is a direct sum of representations of covariant types `s`, without repetition.
Every `s` arises from `r` by adding a horizontal strip with `b` cells. -/
theorem IsCovariant.tensor_sym (hρ : ρ.IsCovariant r) (b : ℕ) :
    ∃ T : Finset YoungDiagram, (∀ s ∈ T, IsHorizontalStrip r s ∧ s.card = r.card + b) ∧
      (ρ.tensor (sym K p b)).IsSumCovariant fun s : T => (s : YoungDiagram) := by
  have := hρ.finite
  obtain ⟨n, t, ht⟩ := (hρ.isPolynomial.tensor (isPolynomial_sym b)).exists_isSumCovariant
  obtain ⟨T, hT⟩ := ht.exists_finset (isOrder_evenOdd p) fun hu hu' =>
    exists_smul_of_highest hρ (isOrder_evenOdd p) hu hu'
  refine ⟨T, fun s hs => ?_, hT⟩
  obtain ⟨d, X, f, h1, h2, h3⟩ := hT.exists_hom ⟨s, hs⟩
  exact hρ.isHorizontalStrip_of_tensor_sym h1 h2.map_op h3

end Pieri

end GlRep

end VertexAlgebraTools
