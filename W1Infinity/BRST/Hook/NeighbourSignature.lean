module

public import W1Infinity.BRST.Lines
public import W1Infinity.BRST.OneSignature

/-!
# Two neighbouring columns in the calculus for operator products

The fields `J`, `T`, `V` in the Drinfeld–Sokolov reduction are formed with the currents inside of the columns, up to
additional terms. To compute the action of the BRST operator on them it is enough to consider two neighbouring columns
`i`, `i + 1`. Let one of them be the column with the rows of `I`. (The case of two columns with one row is the case that
`I` is empty.) The fields that occur are (`NeighbourFields`)

* the currents `F` of `𝔤𝔩(M+1|L)` in this column. The additional index `none` is the row of the block in this column;
* the current `h` of the other column, which has only one row;
* the ghosts `C_o` for the row `o` of the first and the single row of the second column. Under the currents `F` they
  transform as a covector, if the column with several rows is on the left (`b = false`), and as a vector, if it is on
  the right (`b = true`).

`neighbourSig b` is the list of the operator products of these fields, in the form that is required by the calculus in
`VertexAlgebraTools.IndexCalculus.Algorithm`. The types `1, …, 4` are the four types of currents of `𝔤𝔩(M+1|L)` as in
`oneSig`, the type `5` is `h`, the type `6` is the ghost `C_none`, and the type `7` stands for the ghosts `C_a`,
`a ∈ I`. The file `W1Infinity.BRST.Hook.NeighbourRealization` shows that fields with the properties `NeighbourFields`
are a realization of this signature.

*Signs.* The ghost `C_o` has the parity `|o| + 1`. In the calculus the summand `1` is the parity of the label `1`. Signs
`(-1)^{|a|}` that come from the exchange of a ghost and a field with the index `a` are written with the pair of labels
`(1, a)`. The pair `(a, a)` has the same value.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook.Neighbour

open VertexAlgebraTools VertexSuperAlgebra LinearOPE IndexCalculus W1Infinity.Calc IndexCalculus.Poly OneCalc

/-! ### The signature -/

section Signature

/-- The charge of the ghosts under the current `h`: one for `b = false`, minus one for `b = true`. -/
def ghostCharge : Bool → ℤ
  | false => 1
  | true => -1

/-- The product `F₍₀₎C` of a current with `l` left and `r` right indices and a ghost with `m` indices. The ghost with
`m` indices has the type `6 + m`. -/
def currGhost : Bool → ℕ → ℕ → ℕ → List RTerm
  | false, l, r, m => if l = m then [⟨Poly.const (-1), [(2, 4), (3, 4)], dIx m 2 4, some (6 + r, 3, 0)⟩] else []
  | true, l, r, m => if r = m then [⟨1, [(2, 2), (3, 3)], dIx m 3 4, some (6 + l, 2, 0)⟩] else []

/-- The product `C₍₀₎F` of a ghost with `m` indices and a current with `l` left and `r` right indices. The label `1`
in the signs stands for the odd parity of the ghost. -/
def ghostCurr : Bool → ℕ → ℕ → ℕ → List RTerm
  | false, l, r, m => if l = m then [⟨1, [(1, 4), (1, 5)], dIx m 2 4, some (6 + r, 5, 0)⟩] else []
  | true, l, r, m =>
    if r = m then [⟨Poly.const (-1), [(4, 4), (4, 5), (1, 4), (1, 5)], dIx m 2 5, some (6 + l, 4, 0)⟩] else []

/-- **The operator products for two neighbouring columns.** The types `1, …, 4` are the currents of `𝔤𝔩(M+1|L)`, `5`
is the current of the other column, `6` and `7` are the ghosts. The column with several rows is the left one for
`b = false` and the right one for `b = true`. Types that are not used have indices of the sort `2`, which does not
exist. -/
def neighbourSig (b : Bool) : Sig where
  ls t := [2, 0, 1, 0, 1, 0, 0, 1].getD t 2
  rs t := [2, 0, 0, 1, 1, 0, 0, 0].getD t 2
  od t := decide (6 ≤ t)
  hw t := if t ≤ 5 then 2 else 0
  ope0 t v :=
    if 1 ≤ t ∧ t ≤ 4 then
      (if 1 ≤ v ∧ v ≤ 4 then oneSig.ope0 t v
      else if v = 6 ∨ v = 7 then currGhost b (lIx t) (rIx t) (v - 6) else [])
    else if t = 5 then (if v = 6 ∨ v = 7 then [⟨Poly.const (ghostCharge b), [], [], some (v, 4, 0)⟩] else [])
    else if t = 6 ∨ t = 7 then
      (if 1 ≤ v ∧ v ≤ 4 then ghostCurr b (lIx v) (rIx v) (t - 6)
      else if v = 5 then [⟨Poly.const (-ghostCharge b), [], [], some (t, 2, 0)⟩] else [])
    else []
  ope1 t v :=
    if (1 ≤ t ∧ t ≤ 4) ∧ 1 ≤ v ∧ v ≤ 4 then oneSig.ope1 t v else if t = 5 ∧ v = 5 then [⟨pΨ, [], [], none⟩] else []
  dv s := if s = 1 then pd else []

/-- The operator products in `neighbourSig` respect the sorts of the labels and the conformal weights. -/
theorem neighbourSig_wf (b : Bool) : (neighbourSig b).WF :=
  Sig.WF.of_types [1, 2, 3, 4, 5, 6, 7] (fun t v h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    constructor <;> simp only [neighbourSig] <;> split_ifs <;> first | rfl | omega) (by cases b <;> rfl)

end Signature

/-! ### The fields -/

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {W : Type*} [AddCommGroup W]
  [Module K W] [VertexSuperAlgebra K W]

/-- **The fields of two neighbouring columns**, one with the rows `none` and `a ∈ I`, the other one with a single row:
the currents `F` of `𝔤𝔩(M+1|L)` of the level `Ψ` in the first one, the current `h` of the level `Ψ` in the second one,
and the ghosts `C o` for the row `o` of the first and the row of the second column. For `b = false` the column with
several rows is the left one, and `F_xy₍₀₎C_o = -(-1)^{(|x|+|y|)|o|} δ_xo C_y`, `h₍₀₎C_o = C_o`. For `b = true` it is
the right one, and `F_xy₍₀₎C_o = (-1)^{|x|+|y|} δ_yo C_x`, `h₍₀₎C_o = -C_o`. -/
structure NeighbourFields (b : Bool) (p : I → Parity) (Ψ : K) (F : Option I × Option I → W) (h : W) (C : Option I → W) :
    Prop where
  block : HasOPE (glOPE (oneParity p) (Ψ - sdim K (oneParity p)) 1) F
  boson : HasOPE (heisOPE fun _ : Unit => Ψ) fun _ => h
  block_boson : ∀ x (n : ℕ), prod (𝕜 := K) (n : ℤ) (F x) h = 0
  ghost_par : ∀ o, proj (𝕜 := K) (oneParity p o + .odd) (C o) = C o
  ghost_ghost : ∀ o o' (n : ℕ), prod (𝕜 := K) (n : ℤ) (C o) (C o') = 0
  block_ghost : ∀ x y o, prod (𝕜 := K) 0 (F (x, y)) (C o) = match b with
    | false => if x = o then -Parity.koszulSign K (oneParity p x + oneParity p y) (oneParity p o) • C y else 0
    | true => if y = o then VertexAlgebraTools.sgn K (oneParity p x + oneParity p y) • C x else 0
  block_ghost_pos : ∀ x o (n : ℕ), 1 ≤ n → prod (𝕜 := K) (n : ℤ) (F x) (C o) = 0
  boson_ghost : ∀ o, prod (𝕜 := K) 0 h (C o) = (ghostCharge b : K) • C o
  boson_ghost_pos : ∀ o (n : ℕ), 1 ≤ n → prod (𝕜 := K) (n : ℤ) h (C o) = 0

end W1Infinity.BRST.Hook.Neighbour
