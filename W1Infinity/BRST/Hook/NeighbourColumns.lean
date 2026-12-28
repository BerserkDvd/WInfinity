module

public import W1Infinity.BRST.Hook.ComplexCurrents
public import W1Infinity.BRST.Hook.NeighbourSignature

/-!
# Two neighbouring columns in the BRST complex

The hatted currents `Ê_rs` for two rows `r`, `s` in the same column are the currents of the column. This file shows
that the currents of two neighbouring columns, together with the ghosts `c^{rs}` for a row `r` of the left and a row
`s` of the right column, have the operator products `NeighbourFields`, if one of the columns has only one row.

* `neighbourFields_left`: the left column has the rows `row o`, where `o` is `none` or an element of a set `J`.
* `neighbourFields_right`: the right column has the rows `row o`.

This is used for the column `q` and the column before or after it, where `J = I`, and for two columns with one row,
where `J` is empty.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook.Closed

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE Neighbour

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (p : I → Parity)
  (q : Fin n) (Ψ : K)

/-! ### Currents of different columns -/

/-- The hatted currents of two different columns commute. -/
private theorem hatC_comm {r s t u : Row n I} (h : deg q (r, s) = 0) (h' : deg q (t, u) = 0)
    (hc : col q r ≠ col q t) (m : ℕ) : prod (𝕜 := K) (m : ℤ) (hatC p q Ψ r s) (hatC p q Ψ t u) = 0 := by
  have h1 : (col q r : ℕ) ≠ col q t := fun e => hc (Fin.ext e)
  unfold deg at h h'
  dsimp only at h h'
  rw [← toComplex_neg, ← toComplex_neg, ← VertexAlgHom.map_prod]
  refine (congrArg _ ?_).trans (map_zero _)
  rcases m with _ | _ | m
  · refine (neg_zero p q Ψ (x := (r, s)) (y := (t, u)) (by unfold deg; dsimp only; omega)
      (by unfold deg; dsimp only; omega)).trans ?_
    dsimp only
    rw [ite_eq_right fun e => h1 (by rw [← e]; omega), ite_eq_right fun e => h1 (by rw [← e]; omega), smul_zero,
      sub_zero]
  · refine (neg_one p q Ψ (x := (r, s)) (y := (t, u)) (by unfold deg; dsimp only; omega)
      (by unfold deg; dsimp only; omega)).trans ?_
    rw [columnForm, ite_eq_right fun e => hc e.2.2, zero_smul]
  · exact neg_ge_two p q Ψ (x := (r, s)) (y := (t, u)) (by unfold deg; dsimp only; omega)
      (by unfold deg; dsimp only; omega) (by push_cast; omega)

/-- The hatted current of a column with one row is a free boson of the level `Ψ`. -/
private theorem hatC_boson {r : Row n I} (h : columnDim (K := K) p q (col q r) = 1) (hr : rowParity p r = .even) :
    HasOPE (heisOPE fun _ : Unit => Ψ) fun _ => hatC p q Ψ r r := by
  have hd : deg q (r, r) ≤ 0 := (sub_self _).le
  rw [← toComplex_neg]
  refine HasOPE.map (φ := fun _ : Unit => neg p q Ψ r r)
    ⟨fun _ => ?_, fun _ _ => ?_, fun _ _ => ?_, fun _ _ m hm => ?_⟩ _
  · have h1 := neg_homog p q Ψ r r
    rwa [hr] at h1
  · refine (neg_zero p q Ψ (x := (r, r)) (y := (r, r)) hd hd).trans ?_
    dsimp only
    rw [hr]
    simp [heisOPE]
  · refine (neg_one p q Ψ (x := (r, r)) (y := (r, r)) hd hd).trans (congrArg (· • _) ?_)
    rw [columnForm, ite_eq_left ⟨sub_self _, sub_self _, rfl⟩]
    dsimp only
    rw [h]
    simp [heisOPE, strForm, strace, hr, sgn]
  · exact neg_ge_two p q Ψ hd hd hm

/-! ### The fields of two neighbouring columns -/

section Pairs

variable {J : Type*} [Fintype J] [DecidableEq J] {p' : J → Parity} {row : Option J → Row n I}
  (hrow : Function.Injective row) (hp : ∀ o, rowParity p (row o) = oneParity p' o)

include hrow hp

/-- the currents of the first column -/
private theorem hatC_block {i : Fin n} (hi : ∀ o, col q (row o) = i)
    (hd : columnDim p q i = sdim K (oneParity p')) :
    HasOPE (glOPE (oneParity p') (Ψ - sdim K (oneParity p')) 1) fun x => hatC p q Ψ (row x.1) (row x.2) := by
  have h := (column_hasOPE p q Ψ hrow hi).map (toComplex p q Ψ)
  simp only [toComplex_neg] at h
  rwa [hd, show (fun a => rowParity p (row a)) = oneParity p' from funext hp] at h

/-- **Two neighbouring columns, the left one with the rows** `row o`. The right column has only the row `r`. -/
theorem neighbourFields_left {i : Fin n} (hi : ∀ o, col q (row o) = i)
    (hd : columnDim p q i = sdim K (oneParity p')) {r : Row n I} (hr : (col q r : ℕ) = i + 1)
    (hr' : columnDim (K := K) p q (col q r) = 1) (hr'' : rowParity p r = .even) :
    NeighbourFields false p' Ψ (fun x => hatC p q Ψ (row x.1) (row x.2)) (hatC p q Ψ r r)
      fun o => ghostC p q Ψ (row o) r where
  block := hatC_block p q Ψ hrow hp hi hd
  boson := hatC_boson p q Ψ hr' hr''
  block_boson x m := hatC_comm p q Ψ (by unfold deg; rw [hi, hi, sub_self]) (sub_self _) (fun e => by
    rw [← e, hi] at hr; omega) m
  ghost_par o := by
    have h := ghostC_homog p q Ψ (row o) r
    rwa [hr'', Parity.add_even, hp] at h
  ghost_ghost o o' m := ghostC_ghostC p q Ψ _ _ _ _ m
  block_ghost x y o := by
    have h : ∀ o, row o ≠ r := fun o e => by rw [← e, hi] at hr; omega
    rw [hatC_ghostC p q Ψ (by unfold deg; rw [hi, hi, sub_self]) (by unfold deg; rw [hi, hr]; push_cast; omega),
      ite_eq_right (h y), smul_zero, sub_zero, hr'', Parity.add_even, hp, hp, hp]
    simp only [hrow.eq_iff, smul_ite, smul_zero]
  block_ghost_pos x o m hm := hatC_ghostC_pos p q Ψ _ _ _ _ hm
  boson_ghost o := by
    have h : r ≠ row o := fun e => by rw [e, hi] at hr; omega
    rw [hatC_ghostC p q Ψ (sub_self _).le (by unfold deg; rw [hi, hr]; push_cast; omega), ite_eq_right h,
      ite_eq_left rfl, hr'']
    simp [ghostCharge]
  boson_ghost_pos o m hm := hatC_ghostC_pos p q Ψ _ _ _ _ hm

/-- **Two neighbouring columns, the right one with the rows** `row o`. The left column has only the row `r`. -/
theorem neighbourFields_right {i : Fin n} (hi : ∀ o, col q (row o) = i)
    (hd : columnDim p q i = sdim K (oneParity p')) {r : Row n I} (hr : (col q r : ℕ) + 1 = i)
    (hr' : columnDim (K := K) p q (col q r) = 1) (hr'' : rowParity p r = .even) :
    NeighbourFields true p' Ψ (fun x => hatC p q Ψ (row x.1) (row x.2)) (hatC p q Ψ r r)
      fun o => ghostC p q Ψ r (row o) where
  block := hatC_block p q Ψ hrow hp hi hd
  boson := hatC_boson p q Ψ hr' hr''
  block_boson x m := hatC_comm p q Ψ (by unfold deg; rw [hi, hi, sub_self]) (sub_self _) (fun e => by
    rw [← e, hi] at hr; omega) m
  ghost_par o := by
    have h := ghostC_homog p q Ψ r (row o)
    rwa [hr'', Parity.even_add, hp] at h
  ghost_ghost o o' m := ghostC_ghostC p q Ψ _ _ _ _ m
  block_ghost x y o := by
    have h : ∀ o, row o ≠ r := fun o e => by rw [← e, hi] at hr; omega
    rw [hatC_ghostC p q Ψ (by unfold deg; rw [hi, hi, sub_self]) (by unfold deg; rw [hi]; dsimp only; omega),
      ite_eq_right (h x), zero_sub, hr'', Parity.even_add, Parity.even_add, hp, hp, hp]
    simp only [hrow.eq_iff, smul_ite, smul_zero]
    split_ifs with e
    · subst e
      rw [smul_neg, neg_smul, neg_neg, smul_smul]
      congr 1
      cases oneParity p' x <;> cases oneParity p' y <;> simp [sgn]
    · rw [_root_.neg_zero, smul_zero]
  block_ghost_pos x o m hm := hatC_ghostC_pos p q Ψ _ _ _ _ hm
  boson_ghost o := by
    have h : r ≠ row o := fun e => by rw [e, hi] at hr; omega
    rw [hatC_ghostC p q Ψ (sub_self _).le (by unfold deg; rw [hi]; dsimp only; omega), ite_eq_left rfl, ite_eq_right h,
      hr'']
    simp [ghostCharge]
  boson_ghost_pos o m hm := hatC_ghostC_pos p q Ψ _ _ _ _ hm

end Pairs

end W1Infinity.BRST.Hook.Closed
