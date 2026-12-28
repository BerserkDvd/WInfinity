module

public import W1Infinity.BRST.Hook.Hat
public import W1Infinity.BRST.LineOperators.OddElement.OddHomotopy
public import W1Infinity.BRST.Weyl.Sublists

/-!
# Additional pairs of an even and an odd index

Let `I` be the index set of `𝔤𝔩(M|L)` with the parities `p`. This file adds to `I` for every element `t` of a finite set
`T` an even index `i_t` and an odd index `o_t`. The larger index set is `WithPairs I T`, with the parities
`pairsParity p`. It belongs to `𝔤𝔩(M+k|L+k)`, where `k` is the number of elements of `T`. The superdimension does not
change (`sdim_pairsParity`).

* `rowEquiv`: the rows of the matrices for the larger index set are the old rows (`oldRow r`) and the additional rows
  `evenRow t`, `oddRow t`. The old rows keep their columns, their parities and the degrees of their matrix units
  (`col_oldRow`, `rowParity_oldRow`, `deg_oldRow`). All additional rows belong to the column `q`.
* `rowShift`: the partial shift `o_t ↦ i_t` of the rows, with the inverse `i_t ↦ o_t`. It preserves the columns and
  changes the parity (`col_up`, `rowParity_up`).
* `negMap`, `posMap`: the matrix units for the smaller index set as matrix units for the larger one.
* `negOPE_isSublist`, `extOPE_isSublist`: **the operator products of the hatted currents and of the ghosts `c` for the
  smaller index set are a sublist of those for the larger one** (`IsSublist`). The brackets of matrix units with old
  rows contain only matrix units with old rows. The forms agree, because they depend on the index set only through its
  superdimension.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open Cohomology.GlSuper (gl)

/-! ### The indices -/

/-- **The index set `I` with additional pairs of indices**: for every `t ∈ T` an even index `i_t` in the first copy of
`T` and an odd index `o_t` in the second copy. -/
abbrev WithPairs (I T : Type*) : Type _ := I ⊕ (T ⊕ T)

/-- The parities for the index set with additional pairs. -/
abbrev pairsParity {I T : Type*} (p : I → Parity) : WithPairs I T → Parity :=
  Sum.elim p (Sum.elim (fun _ => Parity.even) fun _ => Parity.odd)

/-- The parities of the old indices do not change. -/
theorem pairsParity_inl {I T : Type*} (p : I → Parity) (a : I) : pairsParity (T := T) p (.inl a) = p a := rfl

/-- **The superdimension does not change** if one adds pairs of an even and an odd index. -/
theorem sdim_pairsParity {R I T : Type*} [CommRing R] [Fintype I] [Fintype T] (p : I → Parity) :
    sdim R (pairsParity (T := T) p) = sdim R p := by
  unfold sdim
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [sgn_even, sgn_odd]

variable {I T : Type*} {n : ℕ}

variable (I T n) in
/-- The rows for the larger index set are the rows for `I` and the additional rows. -/
def rowEquiv : Row n I ⊕ (T ⊕ T) ≃ Row n (WithPairs I T) := Equiv.sumAssoc (Fin n) I (T ⊕ T)

/-- A row for the smaller index set as a row for the larger one. -/
abbrev oldRow (r : Row n I) : Row n (WithPairs I T) := rowEquiv I T n (.inl r)

/-- The row of the additional even index `i_t`. -/
abbrev evenRow (t : T) : Row n (WithPairs I T) := .inr (.inr (.inl t))

/-- The row of the additional odd index `o_t`. -/
abbrev oddRow (t : T) : Row n (WithPairs I T) := .inr (.inr (.inr t))

/-- Different rows for the smaller index set are different rows for the larger one. -/
theorem oldRow_injective : Function.Injective (oldRow (I := I) (T := T) (n := n)) :=
  (rowEquiv I T n).injective.comp Sum.inl_injective

/-- The old rows keep their columns. -/
theorem col_oldRow (q : Fin n) (r : Row n I) : col q (oldRow (T := T) r) = col q r := by cases r <;> rfl

/-- The old rows keep their parities. -/
theorem rowParity_oldRow (p : I → Parity) (r : Row n I) :
    rowParity (pairsParity p) (oldRow (T := T) r) = rowParity p r := by cases r <;> rfl

/-- The rows of the additional even indices are even. -/
theorem rowParity_even (p : I → Parity) (t : T) :
    rowParity (pairsParity p) (rowEquiv I T n (.inr (.inl t))) = Parity.even := rfl

/-- The rows of the additional odd indices are odd. -/
theorem rowParity_odd (p : I → Parity) (t : T) :
    rowParity (pairsParity p) (rowEquiv I T n (.inr (.inr t))) = Parity.odd := rfl

/-- The degrees of the matrix units with old rows do not change. -/
theorem deg_oldRow (q : Fin n) (r s : Row n I) :
    deg q (oldRow (T := T) r, oldRow (T := T) s) = deg q (r, s) := by
  unfold deg; rw [col_oldRow, col_oldRow]

/-- **A sum over all rows** is the sum over the old rows and the sums over the additional rows. -/
theorem sum_rows {M : Type*} [AddCommMonoid M] [Fintype I] [Fintype T] (g : Row n (WithPairs I T) → M) :
    ∑ r, g r = ∑ r : Row n I, g (oldRow r) + ∑ t : T, (g (evenRow t) + g (oddRow t)) := by
  rw [← (rowEquiv I T n).sum_comp, Fintype.sum_sum_type, Finset.sum_add_distrib]
  exact congrArg _ (Fintype.sum_sum_type _)

/-- **The partial shift of the rows**: `up` maps the row `o_t` to the row `i_t`, and `down` maps `i_t` to `o_t`. For all
other rows the values do not exist. -/
def rowShift : PartialShift (Row n (WithPairs I T)) where
  up
    | .inr (.inr (.inr t)) => some (evenRow t)
    | _ => none
  down
    | .inr (.inr (.inl t)) => some (oddRow t)
    | _ => none
  up_iff := by
    rintro (i | a | t | t) (j | b | s | s) <;> simp [eq_comm]
  up_up := by
    rintro (i | a | t | t) (j | b | s | s) h <;> simp_all

/-- The shift and its inverse do not exist on the old rows. -/
theorem rowShift_oldRow (r : Row n I) :
    (rowShift (I := I) (T := T) (n := n)).up (oldRow r) = none ∧ rowShift.down (oldRow (T := T) r) = none := by
  cases r <;> exact ⟨rfl, rfl⟩

/-- The rows on which the shift and its inverse do not exist are the old rows. -/
theorem isFixed_iff {r : Row n (WithPairs I T)} : rowShift.IsFixed r ↔ r ∈ Set.range (oldRow (I := I) (T := T)) := by
  constructor
  · rcases r with i | a | t | t
    · exact fun _ => ⟨.inl i, rfl⟩
    · exact fun _ => ⟨.inr a, rfl⟩
    · exact fun h => absurd h.2 (Option.some_ne_none _)
    · exact fun h => absurd h.1 (Option.some_ne_none _)
  · rintro ⟨r, rfl⟩
    exact rowShift_oldRow r

/-- A sum over the additional pairs with one possible term, in terms of the shift of the rows. -/
theorem sum_ite_up {M : Type*} [AddCommMonoid M] [Fintype T] [DecidableEq I] [DecidableEq T]
    (g : Row n (WithPairs I T) → M) (r : Row n (WithPairs I T)) :
    (∑ t : T, if (oddRow t : Row n (WithPairs I T)) = r then g (evenRow t) else 0) = (rowShift.up r).elim 0 g := by
  rcases r with i | a | t | t
  · exact Finset.sum_eq_zero fun t _ => ite_eq_right Sum.inr_ne_inl
  · exact Finset.sum_eq_zero fun t _ => ite_eq_right fun h => Sum.inr_ne_inl (Sum.inr_injective h)
  · exact Finset.sum_eq_zero fun s _ => ite_eq_right fun h =>
      Sum.inr_ne_inl (Sum.inr_injective (Sum.inr_injective h))
  · rw [Finset.sum_eq_single t (fun s _ hs => ite_eq_right fun h =>
      hs (Sum.inr_injective (Sum.inr_injective (Sum.inr_injective h)))) fun h => absurd (Finset.mem_univ _) h]
    exact ite_eq_left rfl

/-- A sum over the additional pairs with one possible term, in terms of the inverse shift of the rows. -/
theorem sum_ite_down {M : Type*} [AddCommMonoid M] [Fintype T] [DecidableEq I] [DecidableEq T]
    (g : Row n (WithPairs I T) → M) (r : Row n (WithPairs I T)) :
    (∑ t : T, if r = (evenRow t : Row n (WithPairs I T)) then g (oddRow t) else 0) = (rowShift.down r).elim 0 g := by
  rcases r with i | a | t | t
  · exact Finset.sum_eq_zero fun t _ => ite_eq_right Sum.inl_ne_inr
  · exact Finset.sum_eq_zero fun t _ => ite_eq_right fun h => Sum.inl_ne_inr (Sum.inr_injective h)
  · rw [Finset.sum_eq_single t (fun s _ hs => ite_eq_right fun h =>
      hs (Sum.inl_injective (Sum.inr_injective (Sum.inr_injective h))).symm) fun h => absurd (Finset.mem_univ _) h]
    exact ite_eq_left rfl
  · exact Finset.sum_eq_zero fun s _ => ite_eq_right fun h =>
      Sum.inr_ne_inl (Sum.inr_injective (Sum.inr_injective h))

/-- The shift preserves the columns. -/
theorem col_up (q : Fin n) {r r' : Row n (WithPairs I T)} (h : rowShift.up r = some r') : col q r' = col q r := by
  rcases r with i | a | t | t <;> cases h
  rfl

/-- The inverse shift preserves the columns. -/
theorem col_down (q : Fin n) {r r' : Row n (WithPairs I T)} (h : rowShift.down r = some r') : col q r' = col q r :=
  (col_up q ((rowShift.up_iff _ _).mpr h)).symm

/-- The shift changes the parity: it maps odd rows to even rows. -/
theorem rowParity_up (p : I → Parity) {r r' : Row n (WithPairs I T)} (h : rowShift.up r = some r') :
    rowParity (pairsParity p) r = Parity.odd ∧ rowParity (pairsParity p) r' = Parity.even := by
  rcases r with i | a | t | t <;> cases h
  exact ⟨rfl, rfl⟩

/-- The inverse shift maps even rows to odd rows. -/
theorem rowParity_down (p : I → Parity) {r r' : Row n (WithPairs I T)} (h : rowShift.down r = some r') :
    rowParity (pairsParity p) r = Parity.even ∧ rowParity (pairsParity p) r' = Parity.odd :=
  (rowParity_up p ((rowShift.up_iff _ _).mpr h)).symm

/-! ### The matrix units -/

section Units

variable (q : Fin n)

/-- A matrix unit of degree `≤ 0` for the smaller index set as a matrix unit for the larger one. -/
def negMap (x : Neg I q) : Neg (WithPairs I T) q :=
  ⟨(oldRow x.1.1, oldRow x.1.2), (deg_oldRow q _ _).trans_le x.2⟩

/-- A matrix unit of positive degree for the smaller index set as a matrix unit for the larger one. -/
def posMap (a : Pos I q) : Pos (WithPairs I T) q :=
  ⟨(oldRow a.1.1, oldRow a.1.2), a.2.trans_eq (deg_oldRow q _ _).symm⟩

/-- Different matrix units for the smaller index set are different matrix units for the larger one. -/
theorem negMap_injective : Function.Injective (negMap (I := I) (T := T) q) := fun x y h => by
  have h1 := Prod.ext_iff.mp (congrArg Subtype.val h)
  exact Subtype.ext (Prod.ext (oldRow_injective h1.1) (oldRow_injective h1.2))

/-- Different matrix units for the smaller index set are different matrix units for the larger one. -/
theorem posMap_injective : Function.Injective (posMap (I := I) (T := T) q) := fun x y h => by
  have h1 := Prod.ext_iff.mp (congrArg Subtype.val h)
  exact Subtype.ext (Prod.ext (oldRow_injective h1.1) (oldRow_injective h1.2))

variable {q}

/-- The matrix units of degree `≤ 0` for the smaller index set are those with two old rows. -/
theorem mem_range_negMap {x : Neg (WithPairs I T) q} :
    x ∈ Set.range (negMap (I := I) (T := T) q) ↔ rowShift.IsFixed x.1.1 ∧ rowShift.IsFixed x.1.2 := by
  rw [isFixed_iff, isFixed_iff]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨⟨_, rfl⟩, _, rfl⟩
  · obtain ⟨⟨r, s⟩, h⟩ := x
    rintro ⟨⟨r, rfl⟩, s, rfl⟩
    exact ⟨⟨(r, s), (deg_oldRow q r s).symm.trans_le h⟩, rfl⟩

/-- The matrix units of positive degree for the smaller index set are those with two old rows. -/
theorem mem_range_posMap {x : Pos (WithPairs I T) q} :
    x ∈ Set.range (posMap (I := I) (T := T) q) ↔ rowShift.IsFixed x.1.1 ∧ rowShift.IsFixed x.1.2 := by
  rw [isFixed_iff, isFixed_iff]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨⟨_, rfl⟩, _, rfl⟩
  · obtain ⟨⟨r, s⟩, h⟩ := x
    rintro ⟨⟨r, rfl⟩, s, rfl⟩
    exact ⟨⟨(r, s), h.trans_eq (deg_oldRow q r s)⟩, rfl⟩

end Units

/-! ### Sublists -/

section Sublists

variable {K : Type*} [Field K] [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T] (p : I → Parity) (q : Fin n)
  (Ψ : K)

omit [Fintype I] [Fintype T] in
/-- The bracket of two matrix units with old rows is the image of the bracket for the smaller index set. -/
private theorem glBracket_oldRow (x y : Row n I × Row n I) :
    glBracket (R := K) (rowParity (pairsParity p)) (oldRow (T := T) x.1, oldRow (T := T) x.2)
      (oldRow y.1, oldRow y.2) =
        (glBracket (rowParity p) x y).mapDomain fun z => (oldRow z.1, oldRow z.2) := by
  have h : ∀ l : (Row n (WithPairs I T) × Row n (WithPairs I T)) →₀ K,
      l = Finsupp.linearCombination K (fun z => Finsupp.single z 1) l := fun l => by
    rw [Finsupp.linearCombination_apply]
    simp
  rw [h (glBracket _ _ _), h (Finsupp.mapDomain _ _), Finsupp.linearCombination_mapDomain, linComb_glBracket,
    linComb_glBracket]
  simp only [oldRow_injective.eq_iff, rowParity_oldRow, Function.comp_apply]

/-- **The operator products of the hatted currents of `𝔭`** for the smaller index set are a sublist of those for the
larger one. -/
theorem negOPE_isSublist : IsSublist (negOPE p q Ψ) (negOPE (pairsParity (T := T) p) q Ψ) (negMap q) where
  par x := by
    change _ = rowParity (pairsParity p) (oldRow x.1.1) + rowParity (pairsParity p) (oldRow x.1.2)
    rw [rowParity_oldRow, rowParity_oldRow]
    rfl
  lin x y := by
    refine Finsupp.ext fun z => ?_
    change glBracket _ (oldRow x.1.1, oldRow x.1.2) (oldRow y.1.1, oldRow y.1.2) z.1 = _
    rw [glBracket_oldRow]
    have hi : Function.Injective fun z : Row n I × Row n I => (oldRow (T := T) z.1, oldRow (T := T) z.2) :=
      fun z w h => Prod.ext (oldRow_injective (Prod.ext_iff.mp h).1) (oldRow_injective (Prod.ext_iff.mp h).2)
    by_cases hz : z ∈ Set.range (negMap (I := I) (T := T) q)
    · obtain ⟨w, rfl⟩ := hz
      rw [Finsupp.mapDomain_apply_of_injective (negMap_injective q)]
      exact Finsupp.mapDomain_apply_of_injective hi _ w.1
    · rw [Finsupp.mapDomain_of_notMem_range _ _ hz]
      refine Finsupp.mapDomain_of_notMem_range _ _ ?_
      rintro ⟨w, hw⟩
      refine hz (mem_range_negMap.mpr ?_)
      rw [← hw, isFixed_iff, isFixed_iff]
      exact ⟨⟨_, rfl⟩, _, rfl⟩
  simple _ _ := rfl
  double x y := by
    change columnForm p q Ψ x.1 y.1 = columnForm (pairsParity p) q Ψ (oldRow x.1.1, oldRow x.1.2)
      (oldRow y.1.1, oldRow y.1.2)
    unfold columnForm columnDim strForm strace
    simp only [deg_oldRow, col_oldRow, rowParity_oldRow, oldRow_injective.eq_iff, sdim_pairsParity]

/-- **The operator products of the hatted currents and the ghosts `c`** for the smaller index set are a sublist of those
for the larger one. -/
theorem extOPE_isSublist :
    IsSublist (extOPE p q Ψ) (extOPE (pairsParity (T := T) p) q Ψ) (Sum.map (negMap q) (posMap q)) := by
  have h := negOPE_isSublist (T := T) p q Ψ
  have hi : Function.Injective (Sum.map (negMap (I := I) (T := T) q) (posMap (I := I) (T := T) q)) :=
    (negMap_injective q).sumMap (posMap_injective q)
  have hpar : ∀ a : Pos I q, (posLie K p q).par a =
      (posLie K (pairsParity (T := T) p) q).par (posMap q a) := fun a => by
    change _ = rowParity (pairsParity p) (oldRow a.1.1) + rowParity (pairsParity p) (oldRow a.1.2)
    rw [rowParity_oldRow, rowParity_oldRow]
    rfl
  -- the structure constants with two old matrix units
  have hf : ∀ (x : Neg I q) (a : Pos I q), (∀ i : Pos I q,
      (gl K (rowParity (n := n) (pairsParity (T := T) p))).f (negMap q x).1 (posMap q i).1 (posMap q a).1 =
        (gl K (rowParity (n := n) p)).f x.1 i.1 a.1) ∧ ∀ i : Pos (WithPairs I T) q, i ∉ Set.range (posMap q) →
      (gl K (rowParity (n := n) (pairsParity (T := T) p))).f (negMap q x).1 i.1 (posMap q a).1 = 0 := fun x a => by
    constructor
    · intro i
      refine (Cohomology.GlSuper.glBracket_apply K _ _ _ _).symm.trans
        (Eq.trans ?_ (Cohomology.GlSuper.glBracket_apply K _ _ _ _))
      change glBracket _ (oldRow x.1.1, oldRow x.1.2) (oldRow i.1.1, oldRow i.1.2)
        (oldRow a.1.1, oldRow a.1.2) = _
      rw [glBracket_oldRow]
      exact Finsupp.mapDomain_apply_of_injective (f := fun z : Row n I × Row n I => (oldRow (T := T) z.1,
        oldRow (T := T) z.2)) (fun z w h => Prod.ext (oldRow_injective (Prod.ext_iff.mp h).1)
          (oldRow_injective (Prod.ext_iff.mp h).2)) _ a.1
    · intro i hi
      by_contra h0
      have h1 : (posMap q a).1 ∈ (glBracket (R := K) (rowParity (n := n) (pairsParity p)) (negMap q x).1 i.1).support :=
        Finsupp.mem_support_iff.mpr ((Cohomology.GlSuper.glBracket_apply K _ _ _ _).trans_ne h0)
      refine hi (mem_range_posMap.mpr ?_)
      rcases mem_support_glBracket h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · have h4 := (Prod.ext_iff.mp h3).2
        dsimp only at h4
        rw [← h2, ← h4, isFixed_iff, isFixed_iff]
        exact ⟨⟨_, rfl⟩, _, rfl⟩
      · have h4 := (Prod.ext_iff.mp h3).1
        dsimp only at h4
        rw [h2, ← h4, isFixed_iff, isFixed_iff]
        exact ⟨⟨_, rfl⟩, _, rfl⟩
  refine ⟨?_, ?_, fun _ _ => rfl, ?_⟩
  · rintro (x | a)
    · exact h.par x
    · exact congrArg (· + Parity.odd) (hpar a)
  · -- a combination of ghosts with coefficients that vanish outside of the old matrix units
    have hc : ∀ (u : Pos I q → K) (v : Pos (WithPairs I T) q → K), (∀ i, v (posMap q i) = u i) →
        (∀ i, i ∉ Set.range (posMap (I := I) (T := T) q) → v i = 0) →
        (Finsupp.equivFunOnFinite.symm fun i : Neg (WithPairs I T) q ⊕ Pos (WithPairs I T) q => i.elim (fun _ => 0) v) =
          (Finsupp.equivFunOnFinite.symm fun i : Neg I q ⊕ Pos I q => i.elim (fun _ => 0) u).mapDomain
            (Sum.map (negMap q) (posMap q)) := fun u v h1 h2 => by
      refine Finsupp.ext fun z => ?_
      by_cases hz : z ∈ Set.range (Sum.map (negMap (I := I) (T := T) q) (posMap q))
      · obtain ⟨w, rfl⟩ := hz
        rw [Finsupp.mapDomain_apply_of_injective hi]
        rcases w with w | w
        · rfl
        · exact h1 w
      · rw [Finsupp.mapDomain_of_notMem_range _ _ hz]
        rcases z with z | z
        · rfl
        · exact h2 z fun ⟨w, hw⟩ => hz ⟨.inr w, congrArg Sum.inr hw⟩
    rintro (x | a) (y | b)
    · refine (congrArg (Finsupp.mapDomain _) (h.lin x y)).trans ?_
      refine (Finsupp.mapDomain_comp (f := negMap q) (g := Sum.inl)).symm.trans ?_
      exact Finsupp.mapDomain_comp (f := Sum.inl) (g := Sum.map (negMap q) (posMap q))
    · refine hc _ _ (fun i => ?_) fun i hi => ?_
      · rw [(hf x b).1, ← h.par, ← hpar]
      · rw [(hf x b).2 i hi, mul_zero, _root_.neg_zero]
    · refine hc _ _ (fun i => ?_) fun i hi => ?_
      · rw [(hf y a).1, ← h.par]
      · rw [(hf y a).2 i hi, mul_zero]
    · exact Finsupp.mapDomain_zero.symm
  · rintro (x | a) (y | b)
    · exact h.double x y
    all_goals rfl

end Sublists

end W1Infinity.BRST.Hook
