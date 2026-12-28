module

public import W1Infinity.BRST.LineOperators.OddElement.OddRows

/-!
# Elimination of the generators with additional rows

Let `WithPairs I T` be the index set `I` with additional pairs of an even index `i_t` and an odd index `o_t`, `t ∈ T`.
This file contains homotopies on the span of the hatted currents `Ê_rs` and on the span of the ghosts `c^{rs}` for the
larger index set. They eliminate all generators with at least one additional row, so that the generators with two old
rows remain. These are the generators for the index set `I`. Let `up : o_t ↦ i_t` be the shift of the rows, and `down`
its inverse (`rowShift`). The differentials are

    d Ê_rs = Ê_{up r, s} - (-1)^{|r|+|s|} Ê_{r, down s},     d c^{rs} = -(-1)^{|s|} c^{down r, s} - c^{r, up s}.

A term is zero if the shifted row does not exist. The file `OddDerivation` shows that these are the values of the zero
mode of the current `∑_t Ê_{i_t o_t}` on the generators.

* `negHomotopy`, `posHomotopy`: **the homotopies on the hatted currents and on the ghosts.** The formulas for the
  differentials are `negHomotopy_d` and `posHomotopy_d`.
* `negPosHomotopy`: the homotopy on the union of the hatted currents and the ghosts.
* `negHomotopy_d_negMap`, `negPosHomotopy_d_map`: the differentials vanish on the generators with two old rows.

*Proof.* The homotopies are cases of `matrixHomotopy`, restricted to the matrix units of degree `≤ 0` and of positive
degree. The shift of the rows preserves the columns, so it preserves the degree of a matrix unit.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE

variable {K : Type*} [Field K] {I T : Type*} {n : ℕ} (p : I → Parity) (q : Fin n) (Ψ : K)

/-! ### Signs and degrees -/

variable (K) in
/-- The sign `-(-1)^{|r|}` of a row. -/
def rowSign (r : Row n (WithPairs I T)) : K := -Parity.koszulSign K .odd (rowParity (pairsParity p) r)

/-- The square of the sign of a row is one. -/
private theorem rowSign_mul_self (r : Row n (WithPairs I T)) : rowSign K p r * rowSign K p r = 1 := by
  rw [rowSign, neg_mul_neg, Parity.koszulSign_mul_self]

/-- The sign is one for an additional odd row, and minus one for an additional even row. -/
private theorem rowSign_up {r r' : Row n (WithPairs I T)} (h : rowShift.up r = some r') :
    rowSign K p r = 1 ∧ rowSign K p r' = -1 := by
  unfold rowSign
  rw [(rowParity_up p h).1, (rowParity_up p h).2, Parity.koszulSign_even_right, Parity.koszulSign_odd_odd, neg_neg]
  exact ⟨rfl, rfl⟩

/-- The degree of a matrix unit depends only on the columns of its rows. -/
private theorem deg_of_col_eq {r r' s s' : Row n (WithPairs I T)} (hr : col q r' = col q r) (hs : col q s' = col q s) :
    deg q (r', s') = deg q (r, s) := by
  unfold deg; rw [hr, hs]

/-! ### The homotopies -/

variable [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]

/-- **The homotopy on the hatted currents** that eliminates the currents with an additional row. -/
def negHomotopy :
    AddHomotopy K (negOPE (pairsParity (T := T) p) q Ψ).par fun x => x ∉ Set.range (negMap q) :=
  ((matrixHomotopy (S := rowShift) (u := fun _ => (1 : K)) (v := rowSign K p) (fun _ => one_mul 1)
    (by exact rowSign_mul_self p)
    (fun r r' _ _ hr _ => by rw [(rowSign_up p hr).1, (rowSign_up p hr).2, one_mul, one_mul, neg_add_cancel])
    (p := rowParity (pairsParity p)) .even fun r r' h => by
      rw [(rowParity_up p h).1, (rowParity_up p h).2]; rfl).subtype (P := fun x => deg q x ≤ 0)
    (fun _ hx => by
      exact matrixDiff_mem (fun _ hr => (deg_of_col_eq q (col_up q hr) rfl).trans_le hx) fun _ hs =>
        (deg_of_col_eq q rfl (col_down q hs)).trans_le hx)
    (fun _ hx => by
      exact matrixHtpy_mem (fun _ hr => (deg_of_col_eq q (col_down q hr) rfl).trans_le hx) fun _ hs =>
        (deg_of_col_eq q rfl (col_up q hs)).trans_le hx)).congr
          (fun _ => Parity.add_even _) fun _ => not_congr mem_range_negMap.symm

/-- **The homotopy on the ghosts** that eliminates the ghosts with an additional row. -/
def posHomotopy :
    AddHomotopy K (posLie K (pairsParity (T := T) p) q).ghostPar fun x => x ∉ Set.range (posMap q) :=
  ((matrixHomotopy (S := rowShift.symm) (u := rowSign K p) (v := fun _ => (-1 : K)) (by exact rowSign_mul_self p)
    (fun _ => by rw [neg_mul_neg, one_mul]) (fun _ _ s s' _ hs => by
      rw [(rowSign_up p (r := s) (r' := s') hs).1, (rowSign_up p (r := s) (r' := s') hs).2, neg_mul_neg, one_mul,
        one_mul, neg_add_cancel])
    (p := rowParity (pairsParity p)) .odd fun r r' h => by
      rw [(rowParity_down p h).1, (rowParity_down p h).2]; rfl).subtype (P := fun x => 0 < deg q x)
    (fun _ hx => by
      exact matrixDiff_mem (fun _ hr => hx.trans_eq (deg_of_col_eq q (col_down q hr) rfl).symm) fun _ hs =>
        hx.trans_eq (deg_of_col_eq q rfl (col_up q hs)).symm)
    (fun _ hx => by
      exact matrixHtpy_mem (fun _ hr => hx.trans_eq (deg_of_col_eq q (col_up q hr) rfl).symm) fun _ hs =>
        hx.trans_eq (deg_of_col_eq q rfl (col_down q hs)).symm)).congr
          (fun _ => rfl) fun _ => not_congr <| (and_congr and_comm and_comm).trans mem_range_posMap.symm

/-- **The differential of the homotopy on the hatted currents**: `d Ê_rs = Ê_{up r, s} - (-1)^{|r|+|s|} Ê_{r, down s}`.
The formula is stated for the images of both sides under the linear map that maps the generator of the matrix unit `x`
to the vector `g(x)`. -/
theorem negHomotopy_d {M : Type*} [AddCommGroup M] [Module K M]
    (g : Row n (WithPairs I T) × Row n (WithPairs I T) → M) (x : Neg (WithPairs I T) q) :
    Finsupp.linearCombination K (fun c : Neg (WithPairs I T) q => g c.1) ((negHomotopy p q Ψ).d x) =
      (rowShift.up x.1.1).elim 0 (fun r => g (r, x.1.2)) -
        Parity.koszulSign K .odd (rowParity (pairsParity p) x.1.1 + rowParity (pairsParity p) x.1.2) •
          (rowShift.down x.1.2).elim 0 fun s => g (x.1.1, s) := by
  obtain ⟨⟨r, s⟩, hx⟩ := x
  refine (AddHomotopy.linComb_subtypeDomain (P := fun x => deg q x ≤ 0) (l := matrixDiff rowShift (fun _ => (1 : K))
    (rowSign K p) (r, s)) (matrixDiff_mem (fun _ hr => (deg_of_col_eq q (col_up q hr) rfl).trans_le hx) fun _ hs =>
      (deg_of_col_eq q rfl (col_down q hs)).trans_le hx) g).trans ((linComb_matrixDiff g r s).trans ?_)
  rw [sub_eq_add_neg, ← neg_smul]
  dsimp only
  congr 1
  · cases rowShift.up r <;> simp
  · rcases hs : rowShift.down s with _ | s'
    · simp
    · rw [Option.elim_some, Option.elim_some, (rowParity_down p hs).1, Parity.add_even]
      rfl

/-- **The differential of the homotopy on the ghosts**: `d c^{rs} = -(-1)^{|s|} c^{down r, s} - c^{r, up s}`, in the
same form as `negHomotopy_d`. -/
theorem posHomotopy_d {M : Type*} [AddCommGroup M] [Module K M]
    (g : Row n (WithPairs I T) × Row n (WithPairs I T) → M) (x : Pos (WithPairs I T) q) :
    Finsupp.linearCombination K (fun c : Pos (WithPairs I T) q => g c.1) ((posHomotopy (K := K) p q).d x) =
      -(Parity.koszulSign K .odd (rowParity (pairsParity p) x.1.2) •
        (rowShift.down x.1.1).elim 0 fun r => g (r, x.1.2)) - (rowShift.up x.1.2).elim 0 fun s => g (x.1.1, s) := by
  obtain ⟨⟨r, s⟩, hx⟩ := x
  refine (AddHomotopy.linComb_subtypeDomain (P := fun x => 0 < deg q x) (l := matrixDiff rowShift.symm (rowSign K p)
    (fun _ => (-1 : K)) (r, s)) (matrixDiff_mem (fun _ hr => hx.trans_eq (deg_of_col_eq q (col_down q hr) rfl).symm)
      fun _ hs => hx.trans_eq (deg_of_col_eq q rfl (col_up q hs)).symm) g).trans ((linComb_matrixDiff g r s).trans ?_)
  rw [sub_eq_add_neg, ← neg_smul]
  change (rowShift.down r).elim 0 _ + (rowShift.up s).elim 0 _ = _
  dsimp only
  congr 1
  · cases rowShift.down r <;> simp [rowSign]
  · cases rowShift.up s <;> simp

/-- The differential of the homotopy vanishes on the hatted currents with two old rows. -/
theorem negHomotopy_d_negMap (x : Neg I q) : (negHomotopy p q Ψ).d (negMap (T := T) q x) = 0 := by
  have h := negHomotopy_d p q Ψ (fun z => if h : deg q z ≤ 0 then Finsupp.single (⟨z, h⟩ : Neg _ q) (1 : K) else 0)
    (negMap (T := T) q x)
  have h1 : (fun c : Neg (WithPairs I T) q => if h : deg q c.1 ≤ 0 then
      Finsupp.single (⟨c.1, h⟩ : Neg (WithPairs I T) q) (1 : K) else 0) = fun c => Finsupp.single c 1 :=
    funext fun c => dite_eq_left c.2
  rw [h1, show rowShift.up (negMap (T := T) q x).1.1 = none from (rowShift_oldRow _).1,
    show rowShift.down (negMap (T := T) q x).1.2 = none from (rowShift_oldRow _).2, Option.elim_none, Option.elim_none,
    smul_zero, sub_zero, Finsupp.linearCombination_apply] at h
  simpa using h

/-- The differential of the homotopy vanishes on the ghosts with two old rows. -/
private theorem posHomotopy_d_posMap (x : Pos I q) : (posHomotopy (K := K) p q).d (posMap (T := T) q x) = 0 := by
  have h := posHomotopy_d (K := K) p q (fun z => if h : 0 < deg q z then
    Finsupp.single (⟨z, h⟩ : Pos (WithPairs I T) q) (1 : K) else 0) (posMap (T := T) q x)
  have h1 : (fun c : Pos (WithPairs I T) q => if h : 0 < deg q c.1 then
      Finsupp.single (⟨c.1, h⟩ : Pos (WithPairs I T) q) (1 : K) else 0) = fun c => Finsupp.single c 1 :=
    funext fun c => dite_eq_left c.2
  rw [h1, show rowShift.up (posMap (T := T) q x).1.2 = none from (rowShift_oldRow _).1,
    show rowShift.down (posMap (T := T) q x).1.1 = none from (rowShift_oldRow _).2, Option.elim_none, Option.elim_none,
    smul_zero, _root_.neg_zero, sub_zero, Finsupp.linearCombination_apply] at h
  simpa using h

/-! ### The union of the hatted currents and the ghosts -/

omit [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T] in
/-- The generators with an additional row in the union of the hatted currents and the ghosts. -/
private theorem notMem_range_sumMap (b : Neg (WithPairs I T) q ⊕ Pos (WithPairs I T) q) : Sum.elim
    (fun x => x ∉ Set.range (negMap (I := I) (T := T) q)) (fun x => x ∉ Set.range (posMap (I := I) (T := T) q)) b ↔
      b ∉ Set.range (Sum.map (negMap (I := I) (T := T) q) (posMap q)) := by
  rcases b with x | a
  · refine not_congr ⟨fun ⟨y, hy⟩ => ⟨.inl y, congrArg Sum.inl hy⟩, ?_⟩
    rintro ⟨y | y, hy⟩
    · exact ⟨y, Sum.inl_injective hy⟩
    · exact absurd hy Sum.inr_ne_inl
  · refine not_congr ⟨fun ⟨y, hy⟩ => ⟨.inr y, congrArg Sum.inr hy⟩, ?_⟩
    rintro ⟨y | y, hy⟩
    · exact absurd hy Sum.inl_ne_inr
    · exact ⟨y, Sum.inr_injective hy⟩

variable (T) in
/-- **The homotopy on the hatted currents and the ghosts `c`** that eliminates the generators with an additional row. -/
def negPosHomotopy : AddHomotopy K (extOPE (pairsParity (T := T) p) q Ψ).par fun x =>
    x ∉ Set.range (Sum.map (negMap (I := I) (T := T) q) (posMap q)) :=
  ((negHomotopy (T := T) p q Ψ).sum (posHomotopy (T := T) p q)).congr (fun _ => rfl)
    (by exact notMem_range_sumMap q)

/-- The differential of the homotopy vanishes on the generators with two old rows. -/
theorem negPosHomotopy_d_map (a : Neg I q ⊕ Pos I q) :
    (negPosHomotopy T p q Ψ).d (Sum.map (negMap q) (posMap q) a) = 0 := by
  rcases a with x | a
  · exact (congrArg (Finsupp.mapDomain _) (negHomotopy_d_negMap p q Ψ x)).trans Finsupp.mapDomain_zero
  · exact (congrArg (Finsupp.mapDomain _) (posHomotopy_d_posMap p q a)).trans Finsupp.mapDomain_zero

end W1Infinity.BRST.Hook
