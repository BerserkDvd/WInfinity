module

public import W1Infinity.BRST.Hook.NeighbourSignature

import Mathlib.Tactic.Ring
import VertexAlgebraTools.AffineAlgebras.LieSuperalgebras

/-!
# Two neighbouring columns: the realization of the signature

Let `F`, `h`, `C` be the fields of two neighbouring columns in a vertex superalgebra (`NeighbourFields`): the currents
of `𝔤𝔩(M+1|L)` in the column with the rows of `I`, the current of the other column, and the ghosts that connect the
two columns. This file shows that they are a realization of the signature `neighbourSig b` (`neighbourReal`). So
identities between composite fields of `F`, `h`, `C` can be proved with the calculus for operator products.

*Proof.* There are three classes of fields, so there are nine kinds of operator products. The products of two currents
of the block are the ones in `oneSig` (`oneReal`). The products of a ghost with a current follow from those of the
current with the ghost, because there is only a simple pole. The remaining work is the comparison of the signs.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook.Neighbour

open VertexAlgebraTools VertexSuperAlgebra LinearOPE IndexCalculus W1Infinity.Calc IndexCalculus.Poly OneCalc

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {W : Type*} [AddCommGroup W]
  [Module K W] [VertexSuperAlgebra K W]

/-- The field of the type `t` with the indices `a`, `b`. -/
def field (F : Option I × Option I → W) (h : W) (C : Option I → W) (t : ℕ) (a b : Ix I) : W :=
  if t ≤ 4 then F (opt a, opt b) else if t = 5 then h else C (opt a)

variable {b : Bool} {p : I → Parity} {Ψ : K} {F : Option I × Option I → W} {h : W} {C : Option I → W}

section Lists

variable {φ : ℕ → Ix I} {x y o : Option I}

omit [Fintype I] [DecidableEq I] [Algebra ℚ K] in
/-- the sign `(-1)^{|o||o'|}` of a pair of labels with the values `o`, `o'` -/
private theorem sg1_ixo {l l' : ℕ} {o o' : Option I} (hx : φ l = ixo o) (hy : φ l' = ixo o') :
    sg1 (pab p) K φ (l, l') = Parity.koszulSign K (oneParity p o) (oneParity p o') := by
  rw [← toPar_par, ← toPar_par, koszul_toPar, sg1, hx, hy]

omit [Fintype I] [DecidableEq I] [Algebra ℚ K] in
/-- the sign for the odd unit and an index -/
private theorem sg1_unit (h1 : φ 1 = .unit) {l : ℕ} (hx : φ l = ixo x) :
    sg1 (pab p) K φ (1, l) = Parity.koszulSign K .odd (oneParity p x) := by
  rw [← toPar_par, show Parity.odd = toPar true from rfl, koszul_toPar, sg1, h1, hx]
  rfl

omit [Fintype I] [Algebra ℚ K] in
private theorem dlt_ixo {l l' : ℕ} {o o' : Option I} (hx : φ l = ixo o) (hy : φ l' = ixo o') (h : cnt o = cnt o') :
    dlt K φ (dIx (cnt o) l l') = if o = o' then 1 else 0 := by
  rw [dlt_dIx fun h0 => ?_, hx, hy]
  · simp only [ixo_injective.eq_iff]
  · rcases o with _ | i <;> rcases o' with _ | j
    exacts [hx.trans hy.symm, absurd h (by simp [cnt]), absurd h0 (by simp [cnt]), absurd h0 (by simp [cnt])]

omit [Fintype I] in
/-- the value of the list `currGhost` -/
private theorem currGhost_val (h2 : φ 2 = ixo x) (h3 : φ 3 = ixo y) (h4 : φ 4 = ixo o) (v : ℕ → K) :
    ((currGhost b (cnt x) (cnt y) (cnt o)).map fun r => (ev v r.cf * IndexCalculus.signValue (pab p) K φ r.sg *
      dlt K φ r.dl) •
      (match r.op with | none => vac (𝕜 := K) | some (t, l, r) => field F h C t (φ l) (φ r))).sum =
      match b with
      | false => if x = o then -Parity.koszulSign K (oneParity p x + oneParity p y) (oneParity p o) • C y else 0
      | true => if y = o then VertexAlgebraTools.sgn K (oneParity p x + oneParity p y) • C x else 0 := by
  have hf : ∀ (m l : ℕ) (z : Ix I) (o : Option I), φ l = ixo o → field F h C (6 + m) (φ l) z = C o :=
    fun m l z o e => by rw [field, ite_eq_right (by omega), ite_eq_right (by omega), e, opt_ixo]
  cases b <;> simp only [currGhost]
  · by_cases e : cnt x = cnt o
    · rw [ite_eq_left e, ← e, List.map_singleton, List.sum_singleton]
      dsimp only
      rw [dlt_ixo h2 h4 e, hf _ _ _ _ h3]
      simp only [IndexCalculus.sgn_cons, IndexCalculus.sgn_nil, sg1_ixo h2 h4, sg1_ixo h3 h4, ev_const]
      split_ifs
      · rw [mul_one, Parity.koszulSign_add_left]
        congr 1
        push_cast; ring
      · rw [mul_zero, zero_smul]
    · rw [ite_eq_right e, ite_eq_right fun e' => e (congrArg cnt e')]; rfl
  · by_cases e : cnt y = cnt o
    · rw [ite_eq_left e, ← e, List.map_singleton, List.sum_singleton]
      dsimp only
      rw [dlt_ixo h3 h4 e, hf _ _ _ _ h2]
      simp only [IndexCalculus.sgn_cons, IndexCalculus.sgn_nil, sg1_ixo h2 h2, sg1_ixo h3 h3, ev_one]
      split_ifs
      · congr 1
        cases oneParity p x <;> cases oneParity p y <;> simp [VertexAlgebraTools.sgn]
      · rw [mul_zero, zero_smul]
    · rw [ite_eq_right e, ite_eq_right fun e' => e (congrArg cnt e')]; rfl

omit [Fintype I] in
/-- the value of the list `ghostCurr` -/
private theorem ghostCurr_val (h1 : φ 1 = .unit) (h2 : φ 2 = ixo o) (h4 : φ 4 = ixo x) (h5 : φ 5 = ixo y) (v : ℕ → K) :
    ((ghostCurr b (cnt x) (cnt y) (cnt o)).map fun r => (ev v r.cf * IndexCalculus.signValue (pab p) K φ r.sg *
      dlt K φ r.dl) •
      (match r.op with | none => vac (𝕜 := K) | some (t, l, r) => field F h C t (φ l) (φ r))).sum =
      -(Parity.koszulSign K (oneParity p x + oneParity p y) (oneParity p o + .odd) • match b with
      | false => if x = o then -Parity.koszulSign K (oneParity p x + oneParity p y) (oneParity p o) • C y else 0
      | true => if y = o then VertexAlgebraTools.sgn K (oneParity p x + oneParity p y) • C x else 0) := by
  have hf : ∀ (m l : ℕ) (z : Ix I) (o : Option I), φ l = ixo o → field F h C (6 + m) (φ l) z = C o :=
    fun m l z o e => by rw [field, ite_eq_right (by omega), ite_eq_right (by omega), e, opt_ixo]
  cases b <;> simp only [ghostCurr]
  · by_cases e : cnt x = cnt o
    · rw [ite_eq_left e, List.map_singleton, List.sum_singleton]
      dsimp only
      rw [dlt_ixo h2 h4 e.symm, hf _ _ _ _ h5]
      simp only [IndexCalculus.sgn_cons, IndexCalculus.sgn_nil, sg1_unit h1 h4, sg1_unit h1 h5, ev_one,
        eq_comm (a := x)]
      split_ifs with h
      · subst h
        rw [smul_smul, ← neg_smul]
        congr 1
        cases oneParity p o <;> cases oneParity p y <;> simp
      · rw [mul_zero, zero_smul, smul_zero, neg_zero]
    · rw [ite_eq_right e, ite_eq_right fun e' => e (congrArg cnt e')]; simp
  · by_cases e : cnt y = cnt o
    · rw [ite_eq_left e, List.map_singleton, List.sum_singleton]
      dsimp only
      rw [dlt_ixo h2 h5 e.symm, hf _ _ _ _ h4]
      simp only [IndexCalculus.sgn_cons, IndexCalculus.sgn_nil, sg1_ixo h4 h4, sg1_ixo h4 h5, sg1_unit h1 h4,
        sg1_unit h1 h5, ev_const, eq_comm (a := y)]
      split_ifs with h
      · subst h
        rw [smul_smul, ← neg_smul]
        congr 1
        cases oneParity p o <;> cases oneParity p x <;> simp [VertexAlgebraTools.sgn]
      · rw [mul_zero, zero_smul, smul_zero, neg_zero]
    · rw [ite_eq_right e, ite_eq_right fun e' => e (congrArg cnt e')]; simp

end Lists

/-! The products of the fields. -/

namespace NeighbourFields

variable (H : NeighbourFields b p Ψ F h C)

include H

private theorem boson_block (x : Option I × Option I) (n : ℕ) : prod (𝕜 := K) (n : ℤ) h (F x) = 0 :=
  super_prod_nonneg_symm (H.block.homog x) (H.boson.homog ()) (H.block_boson x) n

private theorem boson_boson (n : ℕ) : prod (𝕜 := K) (n : ℤ) h h = if n = 1 then Ψ • vac (𝕜 := K) else 0 := by
  rcases n with _ | _ | n
  · exact (H.boson.zero () ()).trans (by simp [heisOPE])
  · exact (H.boson.one () ()).trans (by simp [heisOPE])
  · rw [ite_eq_right (by omega)]
    exact H.boson.ge_two () () _ (by push_cast; omega)

private theorem ghost_block (x : Option I × Option I) (o : Option I) (n : ℕ) :
    prod (𝕜 := K) (n : ℤ) (C o) (F x) = if n = 0 then -(Parity.koszulSign K (oneParity p x.1 + oneParity p x.2)
      (oneParity p o + .odd) • prod (𝕜 := K) 0 (F x) (C o)) else 0 :=
  VertexAlgebraTools.simple_symm (H.block.homog x) (H.ghost_par o) (H.block_ghost_pos x o) n

private theorem ghost_boson (o : Option I) (n : ℕ) :
    prod (𝕜 := K) (n : ℤ) (C o) h = if n = 0 then ((-ghostCharge b : ℤ) : K) • C o else 0 := by
  rw [VertexAlgebraTools.simple_symm (H.boson.homog ()) (H.ghost_par o) (H.boson_ghost_pos o) n, H.boson_ghost]
  change (if n = 0 then -(Parity.koszulSign K Parity.even _ • _) else 0) = _
  rw [Parity.koszulSign_even_left, one_smul, Int.cast_neg, neg_smul]

end NeighbourFields

omit [Fintype I] [DecidableEq I] in
/-- the possible types and values of the indices: a current of the block, the current `h`, or a ghost -/
private theorem index_cases {t : ℕ} {a c : Ix I} (ha : GoodIx (fun _ : I => 1) ((neighbourSig b).ls t) a)
    (hc : GoodIx (fun _ : I => 1) ((neighbourSig b).rs t) c) :
    (∃ x y, t = tyIx (cnt x) (cnt y) ∧ a = ixo x ∧ c = ixo y) ∨ (t = 5 ∧ a = .none ∧ c = .none) ∨
      ∃ o, t = 6 + cnt o ∧ a = ixo o ∧ c = .none := by
  have key : ∀ t, GoodIx (fun _ : I => 1) (oneSig.ls t) a → GoodIx (fun _ : I => 1) (oneSig.rs t) c →
      ∃ x y, t = tyIx (cnt x) (cnt y) ∧ a = ixo x ∧ c = ixo y := fun t h h' => by
    obtain ⟨x, hx⟩ := exists_oneLab h h'
    exact ⟨x.1, x.2, (congrArg Prod.fst hx).symm, (congrArg (·.2.1) hx).symm, (congrArg (·.2.2) hx).symm⟩
  match t with
  | 1 => exact Or.inl (key 1 ha hc)
  | 2 => exact Or.inl (key 2 ha hc)
  | 3 => exact Or.inl (key 3 ha hc)
  | 4 => exact Or.inl (key 4 ha hc)
  | 5 => exact Or.inr (Or.inl ⟨rfl, ha, hc⟩)
  | 6 => exact Or.inr (Or.inr ⟨none, rfl, ha, hc⟩)
  | 7 => obtain ⟨i, rfl, -⟩ := ha; exact Or.inr (Or.inr ⟨some i, rfl, rfl, hc⟩)
  | 0 | n + 8 => obtain ⟨i, -, h⟩ := ha; exact absurd (show (1 : ℕ) = 2 from h) (by decide)

section Values

omit [Fintype I] [DecidableEq I] [AddCommGroup W]

private theorem field_curr (x y : Option I) (a c : Ix I) (ha : a = ixo x) (hc : c = ixo y) :
    field F h C (tyIx (cnt x) (cnt y)) a c = F (x, y) := by
  subst ha hc
  rcases x with _ | x <;> rcases y with _ | y <;> rfl

private theorem field_boson (a c : Ix I) : field F h C 5 a c = h := rfl

private theorem field_ghost (o : Option I) (c : Ix I) : field F h C (6 + cnt o) (ixo o) c = C o := by
  rcases o with _ | o <;> rfl

end Values

/-- **The fields of two neighbouring columns are a realization of the signature** `neighbourSig b`. -/
def neighbourReal (H : NeighbourFields b p Ψ F h C) : Realization (neighbourSig b) K W I where
  so _ := 1
  pa := pab p
  val := vals Ψ (sdim K p)
  g := field F h C
  parity t a c ha hc := by
    rcases index_cases ha hc with ⟨x, y, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨o, rfl, rfl, rfl⟩
    · rw [field_curr x y _ _ rfl rfl, toPar_xor, toPar_xor, toPar_par, toPar_par,
        show (neighbourSig b).od (tyIx (cnt x) (cnt y)) = false by rcases x with _ | x <;> rcases y with _ | y <;> rfl]
      exact H.block.homog (x, y)
    · exact H.boson.homog ()
    · rw [field_ghost, toPar_xor, toPar_xor, toPar_par, show (neighbourSig b).od (6 + cnt o) = true from
        decide_eq_true (by omega), Parity.add_comm]
      change proj (𝕜 := K) (oneParity p o + Parity.even + Parity.odd) _ = _
      rw [Parity.add_even, H.ghost_par]
  ope0 t u a b' c d ha hb hc hd := by
    rcases index_cases ha hb with ⟨x, y, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨o, rfl, rfl, rfl⟩ <;>
      rcases index_cases hc hd with ⟨x', y', rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨o', rfl, rfl, rfl⟩
    · have e := (oneReal H.block).ope0 (tyIx (cnt x) (cnt y)) (tyIx (cnt x') (cnt y')) (ixo x) (ixo y) (ixo x') (ixo y')
      rcases x with _ | x <;> rcases y with _ | y <;> rcases x' with _ | x' <;> rcases y' with _ | y' <;>
        exact e ha hb hc hd
    · rw [field_curr x y _ _ rfl rfl, show (neighbourSig b).ope0 (tyIx (cnt x) (cnt y)) 5 = [] by
        rcases x with _ | x <;> rcases y with _ | y <;> rfl]
      exact H.block_boson _ 0
    · rw [field_curr x y _ _ rfl rfl, field_ghost, H.block_ghost,
        show (neighbourSig b).ope0 (tyIx (cnt x) (cnt y)) (6 + cnt o') = currGhost b (cnt x) (cnt y) (cnt o') by
          rcases x with _ | x <;> rcases y with _ | y <;> rcases o' with _ | o' <;> rfl]
      exact (currGhost_val (φ := args (ixo x) (ixo y) (ixo o') .none) rfl rfl rfl _).symm
    · rw [field_curr x' y' _ _ rfl rfl, show (neighbourSig b).ope0 5 (tyIx (cnt x') (cnt y')) = [] by
        rcases x' with _ | x <;> rcases y' with _ | y <;> rfl]
      exact H.boson_block _ 0
    · exact H.boson_boson 0
    · rw [field_ghost]
      refine (H.boson_ghost o').trans ?_
      rcases o' with _ | o' <;>
        exact ((add_zero _).trans
          (by dsimp only; rw [IndexCalculus.sgn_nil, dlt_nil, mul_one, mul_one, ev_const]; rfl)).symm
    · rw [field_curr x' y' _ _ rfl rfl, field_ghost]
      refine (H.ghost_block _ o 0).trans ?_
      rw [show (neighbourSig b).ope0 (6 + cnt o) (tyIx (cnt x') (cnt y')) = ghostCurr b (cnt x') (cnt y') (cnt o) by
          rcases x' with _ | x <;> rcases y' with _ | y <;> rcases o with _ | o <;> rfl, ite_eq_left rfl, H.block_ghost]
      exact (ghostCurr_val (φ := args (ixo o) .none (ixo x') (ixo y')) rfl rfl rfl rfl _).symm
    · rw [field_ghost]
      refine ((H.ghost_boson o 0).trans (ite_eq_left rfl)).trans ?_
      rcases o with _ | o <;>
        exact ((add_zero _).trans
          (by dsimp only; rw [IndexCalculus.sgn_nil, dlt_nil, mul_one, mul_one, ev_const]; rfl)).symm
    · rw [field_ghost, field_ghost, show (neighbourSig b).ope0 (6 + cnt o) (6 + cnt o') = [] by
        rcases o with _ | o <;> rcases o' with _ | o' <;> rfl]
      exact H.ghost_ghost o o' 0
  ope1 t u a b' c d ha hb hc hd := by
    rcases index_cases ha hb with ⟨x, y, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨o, rfl, rfl, rfl⟩ <;>
      rcases index_cases hc hd with ⟨x', y', rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨o', rfl, rfl, rfl⟩
    · have e := (oneReal H.block).ope1 (tyIx (cnt x) (cnt y)) (tyIx (cnt x') (cnt y')) (ixo x) (ixo y) (ixo x') (ixo y')
      rcases x with _ | x <;> rcases y with _ | y <;> rcases x' with _ | x' <;> rcases y' with _ | y' <;>
        exact e ha hb hc hd
    · rcases x with _ | x <;> rcases y with _ | y <;> exact H.block_boson _ 1
    · rcases x with _ | x <;> rcases y with _ | y <;> rcases o' with _ | o' <;> exact H.block_ghost_pos _ _ 1 le_rfl
    · rcases x' with _ | x <;> rcases y' with _ | y <;> exact H.boson_block _ 1
    · refine (H.boson_boson 1).trans ?_
      change Ψ • _ = (ev (vals Ψ (sdim K p)) pΨ * 1 * 1) • _ + (0 : W)
      rw [ev_pΨ, mul_one, mul_one, add_zero]
    · rcases o' with _ | o' <;> exact H.boson_ghost_pos _ 1 le_rfl
    · rcases x' with _ | x <;> rcases y' with _ | y <;> rcases o with _ | o <;>
        exact (H.ghost_block _ _ 1).trans (ite_eq_right one_ne_zero)
    · rcases o with _ | o <;> exact (H.ghost_boson _ 1).trans (ite_eq_right one_ne_zero)
    · rcases o with _ | o <;> rcases o' with _ | o' <;> exact H.ghost_ghost _ _ 1
  ope_ge t u a b' c d n hn ha hb hc hd := by
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
    rcases index_cases ha hb with ⟨x, y, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨o, rfl, rfl, rfl⟩ <;>
      rcases index_cases hc hd with ⟨x', y', rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨o', rfl, rfl, rfl⟩ <;>
      simp only [field_curr _ _ _ _ rfl rfl, field_boson, field_ghost]
    · exact H.block.ge_two _ _ _ hn
    · exact H.block_boson _ m
    · exact H.block_ghost_pos _ o' m (by omega)
    · exact H.boson_block _ m
    · exact H.boson.ge_two () () _ hn
    · exact H.boson_ghost_pos o' m (by omega)
    · exact (H.ghost_block _ o m).trans (ite_eq_right (by omega))
    · exact (H.ghost_boson o m).trans (ite_eq_right (by omega))
    · exact H.ghost_ghost o o' m
  dims := ev_dims p Ψ

end W1Infinity.BRST.Hook.Neighbour
