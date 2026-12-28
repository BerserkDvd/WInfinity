module

public import W1Infinity.BRST.Calculus.Models
public import W1Infinity.BRST.Fields

/-!
# Formulas for fields with indices of `𝔤𝔩(N|L)`

The fields `J`, `T`, `V` in the cosets are given by explicit expressions, in which one sums over the indices of
`𝔤𝔩(N|L)`. To compute with them they are written as formulas of the calculus for operator products
(`W1Infinity.BRST.Calculus.Expressions`). This file contains the common notation for these formulas and a tactic for
their evaluation.

* The coefficients are polynomials in the variables `pΨ`, `pd`, `pd'`. Their values (`vals`) are the level `Ψ` and the
  superdimensions `d`, `d'` of one or two sets of indices.
* `pab p` are the parities `p : I → Parity` of the indices as truth values.
* The indices of `𝔤𝔩(M+1|L)` are the elements `o` of `Option I`. If `o` is the additional index `none`, the field has
  no index at this place, and the label is `0`. `ixo o` is the value of the label, and `opt` is the inverse map.
* `sum1`, `sum2`, `sum3` are the sums over one, two, three indices. The labels of the indices are `10`, `11`, `12`. The
  free labels in a formula are `2` and `3` (`fits_two`).
* `eval_formula [l]` computes the value of a formula.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Calc

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra W1Infinity.BRST LinearOPE Calc.Poly

/-! ### The variables -/

/-- The variable with the value `Ψ`. -/
def pΨ : Poly := [(1, [1])]

/-- The variable with the value `d`, the superdimension of the first set of indices. -/
def pd : Poly := [(1, [0, 1])]

/-- The variable with the value `d'`, the superdimension of the second set of indices. -/
def pd' : Poly := [(1, [0, 0, 1])]

/-- The values of the variables `pΨ`, `pd`, `pd'`. If there is only one set of indices, the last one is zero. -/
def vals {K : Type*} [Zero K] (Ψ d : K) (d' : K := 0) : ℕ → K
  | 0 => Ψ
  | 1 => d
  | 2 => d'
  | _ => 0

section Variables

variable {K : Type*} [CommRing K] (Ψ d : K) {d' : K}

/-- The value of the first variable. -/
theorem ev_pΨ : ev (vals Ψ d d') pΨ = Ψ := by simp [ev, mon, pΨ, vals]

/-- The value of the second variable. -/
theorem ev_pd : ev (vals Ψ d d') pd = d := by simp [ev, mon, pd, vals]

/-- The value of the third variable. -/
theorem ev_pd' : ev (vals Ψ d d') pd' = d' := by simp [ev, mon, pd', vals]

end Variables

/-! ### Parities -/

section Parities

variable {I : Type*} (p : I → Parity)

/-- The parity of an index as a truth value; `true` means odd. -/
def pab (i : I) : Bool := match p i with
  | .even => false
  | .odd => true

/-- The truth value `pab p i` stands for the parity `p i`. -/
theorem toPar_pab (i : I) : toPar (pab p i) = p i := by
  unfold pab toPar; cases p i <;> rfl

/-- The superdimension as a sum over truth values. -/
theorem sdim_pab (K : Type*) [CommRing K] [Fintype I] : sdim K p = ∑ i, if pab p i then (-1 : K) else 1 :=
  Finset.sum_congr rfl fun i _ => by rw [← toPar_pab p i, sgn_toPar]

/-- The sign `(-1)^{|i||j|}`. -/
theorem sg_ite {K : Type*} [CommRing K] (i j : I) :
    (if (Ix.par (pab p) (.idx i) && Ix.par (pab p) (.idx j)) = true then -1 else 1) = sg K p i j := by
  rw [BRST.sg, ← toPar_pab p i, ← toPar_pab p j, koszul_toPar]; rfl

end Parities

/-! ### The indices of `𝔤𝔩(M+1|L)` -/

section Option

variable {I : Type*}

/-- The value of a label that stands for the index `o` of `𝔤𝔩(M+1|L)`. For the additional index this is the value of the
label `0`: the field has no index at this place. -/
def ixo : Option I → Ix I
  | none => .none
  | some i => .idx i

/-- The index of `𝔤𝔩(M+1|L)` that belongs to the value of a label. -/
def opt : Ix I → Option I
  | .idx i => some i
  | _ => none

/-- `opt` is a left inverse of `ixo`. -/
@[simp] theorem opt_ixo (o : Option I) : opt (ixo o) = o := by cases o <;> rfl

/-- Different indices have different values. -/
theorem ixo_injective : Function.Injective (ixo (I := I)) := fun o o' h => by rw [← opt_ixo o, h, opt_ixo]

/-- The number of labels that are needed for the index `o` of `𝔤𝔩(M+1|L)`: none for the additional index, one for the
other indices. This is also the sort of the label. -/
def cnt : Option I → ℕ
  | none => 0
  | some _ => 1

/-- The parity of the value of a label is the parity of the index of `𝔤𝔩(M+1|L)`. -/
theorem toPar_par (p : I → Parity) (o : Option I) : toPar ((ixo o).par (pab p)) = oneParity p o := by
  cases o with
  | none => rfl
  | some i => exact toPar_pab p i

/-- The index of `𝔤𝔩(M+1|L)` that belongs to the value `i` of a label. -/
theorem opt_idx (i : I) : opt (.idx i) = some i := rfl

/-- Is the value of a label an index? -/
def isIdx : Ix I → Bool
  | .idx _ => true
  | _ => false

/-- The value `i` of a label is an index. -/
theorem isIdx_idx (i : I) : isIdx (.idx i) = true := rfl

end Option

/-! ### Sums and values -/

/-- The sum over an index `a` (label `10`) of the sort `s`. -/
def sum1 (e : Expr) (s : ℕ := 1) : Expr := .sum 10 s e

/-- The sum over two indices `a`, `b` (labels `10`, `11`) of the sort `s`. -/
def sum2 (e : Expr) (s : ℕ := 1) : Expr := .sum 10 s (.sum 11 s e)

/-- The sum over three indices `a`, `b`, `c` (labels `10`, `11`, `12`) of the sort `s`. -/
def sum3 (e : Expr) (s : ℕ := 1) : Expr := .sum 10 s (.sum 11 s (.sum 12 s e))

/-- The values `a`, `b` of the free labels `2`, `3`, if there is only one sort of indices. -/
theorem fits_two {I : Type*} (a b : I) :
    Fits (fun _ : I => 1) [(2, 1), (3, 1)] (args (.idx a) (.idx b) .none .none) := ⟨rfl, rfl, by simp [args]⟩

/-- `1/2 · 2 = 1`. -/
theorem oneHalf_mul_two {K : Type*} [CommRing K] [Algebra ℚ K] : oneHalf K * 2 = 1 := by
  rw [mul_two, oneHalf_add_oneHalf]

/-- `eval_formula [l]` computes the value of a formula with the help of the equations `l`: it unfolds the values of
sums, products and multiples and evaluates the labels, the signs and the polynomials. -/
macro "eval_formula" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp (config := {decide := true}) only [$l,*, Expr.val_add, Expr.val_sub, Expr.val_smul, Expr.val, ev_hSub, ev_hAdd,
    ev_hMul, ev_ofNat, ev_pΨ, ev_one, ev_pd, ev_pd', Finset.filter_true, Function.update_apply, isIdx_idx, opt_idx,
    ite_true, ite_false, List.map_cons, List.map_nil, Calc.sgn_cons, Calc.sgn_nil, sg1, mul_one, sg_ite, sum1, sum2,
    sum3])

end W1Infinity.Calc
