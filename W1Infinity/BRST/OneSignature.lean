module

public import VertexAlgebraTools.IndexCalculus.Products
public import W1Infinity.BRST.FormulaValues

/-!
# The currents of `𝔤𝔩(M+1|L)` in the calculus for operator products

Let `I` be the set of the indices of `𝔤𝔩(M|L)`, with the parities `p` and the superdimension `d = M - L`. The indices of
`𝔤𝔩(M+1|L)` are the elements of `Option I`. The additional even index is `none`; in formulas it is denoted by `o`. The
currents `F` of `𝔤𝔩(M+1|L)` are divided into four types, according to the indices that belong to `I`:

    1:  u = F_oo,      2:  P_a = F_ao,      3:  Q_a = F_oa,      4:  A_ab = F_ab.

In this way all sums run over the indices of `𝔤𝔩(M|L)`, and the calculus in `VertexAlgebraTools.IndexCalculus.Algorithm`
can be used. The operator products of the four types are listed in the signature `oneSig`. The coefficients are
polynomials in two variables with the values `Ψ` and `d`.

* `models_one`: the lists in `oneSig` are the operator products of the currents of `𝔤𝔩(M+1|L)` of the level `Ψ`.
* `oneReal`: such currents in a vertex superalgebra are a realization of `oneSig`. So the results of the calculus hold
  for them.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.OneCalc

open VertexAlgebraTools VertexSuperAlgebra LinearOPE IndexCalculus W1Infinity.Calc IndexCalculus.Poly

/-! ### The signature -/

/-- The number of left indices of a current of the type `t = 1, …, 4`. The other types are not used; they have an index
of the sort `2`, which does not exist. -/
def lIx (t : ℕ) : ℕ := [2, 0, 1, 0, 1].getD t 2

/-- The number of right indices of a current of the type `t = 1, …, 4`. -/
def rIx (t : ℕ) : ℕ := [2, 0, 0, 1, 1].getD t 2

/-- The type of the current with `l` left and `r` right indices. -/
def tyIx (l r : ℕ) : ℕ := 1 + l + 2 * r

/-- **The operator products of the currents of `𝔤𝔩(M+1|L)`** of the level `Ψ`, written with the four types `u`, `P_a`,
`Q_a`, `A_ab`: the bracket `[F_ab, F_cd] = δ_bc F_ad - (±1) δ_da F_cb` and the form
`(Ψ - d - 1) str(xy) + str(x) str(y)`. -/
def oneSig : Sig where
  ls := lIx
  rs := rIx
  od _ := false
  hw _ := 2
  ope0 t u := if (1 ≤ t ∧ t ≤ 4) ∧ 1 ≤ u ∧ u ≤ 4 then glPole tyIx (lIx t) (rIx t) (lIx u) (rIx u) else []
  ope1 t u := if (1 ≤ t ∧ t ≤ 4) ∧ 1 ≤ u ∧ u ≤ 4 then glForm (pΨ - 1 - pd) (lIx t) (rIx t) (lIx u) (rIx u) else []
  dv s := if s = 1 then pd else []

/-- The operator products in `oneSig` respect the sorts of the labels and the conformal weights. -/
theorem oneSig_wf : oneSig.WF :=
  Sig.WF.of_types [1, 2, 3, 4] (fun t u h => by
    have h1 : ¬((1 ≤ t ∧ t ≤ 4) ∧ 1 ≤ u ∧ u ≤ 4) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      omega
    exact ⟨ite_eq_right h1, ite_eq_right h1⟩) rfl

/-! ### The realization -/

section Realization

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {W : Type*} [AddCommGroup W]
  [Module K W] [VertexSuperAlgebra K W] {p : I → Parity} {Ψ : K} {F : Option I × Option I → W}

omit [Fintype I] [DecidableEq I] in
/-- Only the types `1, …, 4` have indices. -/
theorem mem_types {t : ℕ} {a : Ix I} (ha : GoodIx (fun _ : I => 1) (oneSig.ls t) a) : t ∈ [1, 2, 3, 4] := by
  match t with
  | 1 | 2 | 3 | 4 => decide
  | 0 | n + 5 => obtain ⟨i, -, h⟩ := ha; exact absurd (show (1 : ℕ) = 2 from h) (by decide)

/-- The type and the indices of the current `F_xy`. -/
def oneLab (x : Option I × Option I) : Name I := (tyIx (cnt x.1) (cnt x.2), ixo x.1, ixo x.2)

omit [Fintype I] [DecidableEq I] in
/-- Every triple of a type and two indices of the right sorts belongs to a current of `𝔤𝔩(M+1|L)`. -/
theorem exists_oneLab {t : ℕ} {a b : Ix I} (ha : GoodIx (fun _ : I => 1) (oneSig.ls t) a)
    (hb : GoodIx (fun _ : I => 1) (oneSig.rs t) b) : ∃ x : Option I × Option I, oneLab x = (t, a, b) := by
  match t with
  | 1 => obtain rfl : a = .none := ha; obtain rfl : b = .none := hb; exact ⟨(none, none), rfl⟩
  | 2 => obtain ⟨i, rfl, -⟩ := ha; obtain rfl : b = .none := hb; exact ⟨(some i, none), rfl⟩
  | 3 => obtain rfl : a = .none := ha; obtain ⟨j, rfl, -⟩ := hb; exact ⟨(none, some j), rfl⟩
  | 4 => obtain ⟨i, rfl, -⟩ := ha; obtain ⟨j, rfl, -⟩ := hb; exact ⟨(some i, some j), rfl⟩
  | 0 | n + 5 => obtain ⟨i, -, h⟩ := ha; exact absurd (show (1 : ℕ) = 2 from h) (by decide)

omit [Algebra ℚ K] in
/-- **The signature `oneSig` describes the operator products of the currents of `𝔤𝔩(M+1|L)`** of the level `Ψ`. -/
theorem models_one (p : I → Parity) (Ψ : K) : Models oneSig (glOPE (oneParity p) (Ψ - sdim K (oneParity p)) 1)
    (fun _ : I => 1) (pab p) (vals Ψ (sdim K p)) oneLab :=
  models_gl ixo_injective (fun o => (toPar_par p o).symm) (s := cnt)
    (by rintro (_ | i) h; exacts [rfl, absurd h one_ne_zero]) (ty := tyIx) (κ := pΨ - 1 - pd)
    (by rw [ev_hSub, ev_hSub, ev_one, ev_pΨ, ev_pd, sdim_oneParity, sub_sub])
    (by rintro (_ | _) (_ | _) (_ | _) (_ | _) <;> rfl) (by rintro (_ | _) (_ | _) (_ | _) (_ | _) <;> rfl)
    fun _ _ => rfl

omit [Algebra ℚ K] [DecidableEq I] in
/-- The value of the variable `d` is the superdimension of the set of indices. -/
theorem ev_dims (p : I → Parity) (Ψ : K) (s : ℕ) : ev (vals Ψ (sdim K p)) (if s = 1 then pd else []) =
    ∑ i : I with 1 = s, if pab p i then (-1 : K) else 1 := by
  split_ifs with hs
  · simp only [ev_pd, hs, Finset.filter_true, sdim_pab]
  · simp [Ne.symm hs]

/-- **Currents of `𝔤𝔩(M+1|L)` of the level `Ψ` are a realization of the signature `oneSig`.** -/
def oneReal (h : HasOPE (glOPE (oneParity p) (Ψ - sdim K (oneParity p)) 1) F) : Realization oneSig K W I :=
  Realization.ofHasOPE (models_one p Ψ) (fun _ a b => F (opt a, opt b)) (fun x => by simp only [oneLab, opt_ixo])
    (fun _ _ _ => exists_oneLab) (ev_dims p Ψ) h

end Realization

end W1Infinity.BRST.OneCalc
