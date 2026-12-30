module

public import Mathlib.Data.Nat.Choose.Basic

/-!
# A calculus for operator products with contracted indices: the algorithm

Many fields carry matrix indices, for example the currents `A_ab` of `𝔤𝔩(M|L)`, or `M` symplectic bosons and `L`
fermions `x_a`, `y_a`. States are sums of words such as

    ∑_{a,b} (-1)^{|b|} (A_ab)₍₋₁₎ (x_b)₍₋₂₎ (y_a)₍₋₁₎ |0⟩.

This file contains an algorithm that brings such sums to a normal form. The indices run over arbitrary finite sets, and
every index `a` has a parity `|a|`. The result depends on these sets only through the superdimensions `∑_a (-1)^{|a|}`,
which enter as variables of polynomials. So one computation proves an identity for all `M` and `L`. That the algorithm
is correct is proved in `VertexAlgebraTools.IndexCalculus.NormalForm` and `VertexAlgebraTools.IndexCalculus.Products`.

* An index is represented by a *label*, a natural number. The label `0` means that the field has no index at this
  place, and `1` stands for an odd unit in signs. Every other label has a *sort*, a number that names the set over which
  the index runs. A label is *bound* if one sums over the index, and *free* otherwise.
* An operator (`Op`) has a type, a mode, a left and a right label.
* A term (`Term`) consists of a polynomial coefficient, a sign, Kronecker deltas, the bound labels, and a word of
  operators, which acts on the vacuum. The sign is `(-1)^q`, where `q` is a sum of products `|a||b|`, given by a list of
  pairs of labels.
* A signature (`Sig`) lists the sorts, parities and conformal weights of the types of fields and the operator products
  `a₍₀₎b` and `a₍₁₎b`. The products `a₍ₙ₎b` with `n ≥ 2` are zero.

`step` carries out one step: it eliminates a delta, replaces a closed index loop by the superdimension, exchanges two
neighbouring operators and adds the commutator, or removes a word whose last operator annihilates the vacuum. `norm`
repeats this and collects equal words. `cmode` expands the modes of a composite state, and `prodT` computes the product
`X₍ₙ₎Y` of two states. In practice one does not write lists of terms, but formulas
(`VertexAlgebraTools.IndexCalculus.Expressions`), which are translated into lists of terms.

*Source.* The rules correspond to equations (3.3.1)-(3.3.11) of Thielemans, arXiv:hep-th/9506159, here in terms of
modes.
-/

@[expose] public section

namespace VertexAlgebraTools.IndexCalculus

/-! ### Polynomials with integer coefficients -/

/-- A polynomial: a list of pairs (coefficient, exponents), sorted by the exponents, without zero coefficients. -/
abbrev Poly := List (ℤ × List ℕ)

/-- The lexicographic order of lists of numbers. -/
def lexLt : List ℕ → List ℕ → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: l, b :: m => if a = b then lexLt l m else Nat.blt a b

/-- Add the monomial with the coefficient `c` and the exponents `e` to a polynomial. -/
def Poly.insert (c : ℤ) (e : List ℕ) : Poly → Poly
  | [] => if c = 0 then [] else [(c, e)]
  | (c', e') :: p =>
    if e = e' then (if c + c' = 0 then p else (c + c', e') :: p)
    else if lexLt e e' then (if c = 0 then (c', e') :: p else (c, e) :: (c', e') :: p)
    else (c', e') :: Poly.insert c e p

/-- The sum of two polynomials. -/
def Poly.add (p q : Poly) : Poly := p.foldr (fun x r => Poly.insert x.1 x.2 r) q

/-- The sum of two lists of exponents. -/
def addExp : List ℕ → List ℕ → List ℕ
  | [], m => m
  | l, [] => l
  | a :: l, b :: m => (a + b) :: addExp l m

/-- The product of a monomial and a polynomial. -/
def Poly.mul1 (c : ℤ) (e : List ℕ) (q : Poly) : Poly :=
  q.foldr (fun x r => Poly.insert (c * x.1) (addExp e x.2) r) []

/-- The product of two polynomials. -/
def Poly.mul (p q : Poly) : Poly := p.foldr (fun x r => Poly.add (Poly.mul1 x.1 x.2 q) r) []

/-- The product of a number and a polynomial. -/
def Poly.smul (c : ℤ) (q : Poly) : Poly := if c = 1 then q else Poly.mul1 c [] q

/-- A constant polynomial. -/
def Poly.const (c : ℤ) : Poly := if c = 0 then [] else [(c, [])]

/-! ### Terms -/

/-- An operator: type, mode, left label, right label. -/
structure Op where
  /-- the type of the field -/
  ty : ℕ
  /-- the mode -/
  md : ℤ
  /-- the left label -/
  l : ℕ
  /-- the right label -/
  r : ℕ
  deriving DecidableEq, Repr

/-- A term: coefficient, sign, deltas, bound labels with their sorts, and a word of operators. -/
structure Term where
  /-- the coefficient -/
  cf : Poly
  /-- the sign, a list of pairs of labels -/
  sg : List (ℕ × ℕ)
  /-- the Kronecker deltas -/
  dl : List (ℕ × ℕ)
  /-- the bound labels with their sorts -/
  lab : List (ℕ × ℕ)
  /-- the word -/
  ops : List Op
  deriving DecidableEq, Repr

/-- A term in the product `a₍ₙ₎b` of two generators. The labels `2`, `3` stand for the left and right index of `a`,
and `4`, `5` for those of `b`. The last entry is a field (type, left label, right label), or `none` for the vacuum. -/
structure RTerm where
  /-- the coefficient -/
  cf : Poly
  /-- the sign -/
  sg : List (ℕ × ℕ)
  /-- the Kronecker deltas -/
  dl : List (ℕ × ℕ)
  /-- the field -/
  op : Option (ℕ × ℕ × ℕ)
  deriving Repr

/-- A signature. The parity of the field `a` of the type `t` with the indices `i`, `j` is `od t + |i| + |j|`. A
signature describes a field for every natural number `t`. For the numbers that are not used, let `ls t` be a sort that
no index has. Then there are no such fields. -/
structure Sig where
  /-- the sort of the left index; `0`: no index -/
  ls : ℕ → ℕ
  /-- the sort of the right index; `0`: no index -/
  rs : ℕ → ℕ
  /-- the intrinsic parity (`true` = odd) -/
  od : ℕ → Bool
  /-- twice the conformal weight -/
  hw : ℕ → ℕ
  /-- the products `a₍₀₎b` -/
  ope0 : ℕ → ℕ → List RTerm
  /-- the products `a₍₁₎b` -/
  ope1 : ℕ → ℕ → List RTerm
  /-- the superdimension of a sort -/
  dv : ℕ → Poly

/-! ### Substitution of labels -/

/-- The substitution of the label `b` by `a`. -/
def sub1 (a b x : ℕ) : ℕ := if x = b then a else x

/-- Substitute labels in a list of pairs. -/
def subL (f : ℕ → ℕ) (L : List (ℕ × ℕ)) : List (ℕ × ℕ) := L.map fun x => (f x.1, f x.2)

/-- Substitute labels in a word. -/
def subO (f : ℕ → ℕ) (L : List Op) : List Op := L.map fun o => ⟨o.ty, o.md, f o.l, f o.r⟩

/-- The labels `2, 3, 4, 5` of an `RTerm` for two given operators. -/
def argl (o1 o2 : Op) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => o1.l
  | 3 => o1.r
  | 4 => o2.l
  | _ => o2.r

/-- The sort of a label in a list of labels with sorts. -/
def srtOf : List (ℕ × ℕ) → ℕ → Option ℕ
  | [], _ => none
  | y :: L, x => if y.1 = x then some y.2 else srtOf L x

/-! ### Signs -/

/-- The labels whose parities add up to the parity of the operator. -/
def parl (S : Sig) (o : Op) : List ℕ :=
  (if S.od o.ty then [1] else []) ++ (if o.l = 0 then [] else [o.l]) ++ (if o.r = 0 then [] else [o.r])

/-- The sign `(-1)^{(∑ |a|)(∑ |b|)}` of two lists of labels. -/
def sgMul (A B : List ℕ) : List (ℕ × ℕ) := A.flatMap fun a => B.map fun b => (a, b)

/-- Insert a pair into a sorted list of pairs; two equal pairs cancel. -/
def sgIns (x : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [x]
  | y :: L => if x = y then L else if x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2) then x :: y :: L else y :: sgIns x L

/-- The normal form of a pair: `|1||a| = |a||a|`, and `|a||b| = |b||a|`. -/
def sgPair (x : ℕ × ℕ) : ℕ × ℕ :=
  if x.1 = 1 then (x.2, x.2) else if x.2 = 1 then (x.1, x.1) else if x.1 ≤ x.2 then x else (x.2, x.1)

/-- The normal form of a sign. Pairs with the label `0` are dropped. The pair `(1, 1)`, the sign `-1`, comes first. -/
def sgNorm (L : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  L.foldr (fun x r => if x.1 = 0 ∨ x.2 = 0 then r else sgIns (sgPair x) r) []

/-! ### Primitive steps -/

/-- The terms of the commutator of two operators, as triples (number, term, mode). -/
def comm1 (S : Sig) (o1 o2 : Op) : List (ℤ × RTerm × ℤ) :=
  (S.ope0 o1.ty o2.ty).map (fun r => (1, r, o1.md + o2.md)) ++
    (if o1.md = 0 then [] else (S.ope1 o1.ty o2.ty).map fun r => (o1.md, r, o1.md + o2.md - 1))

/-- The word `pre o1 o2 post` is replaced by `± pre o2 o1 post` and the terms with the commutator of `o1` and `o2`. -/
def swapT (S : Sig) (t : Term) (pre : List Op) (o1 o2 : Op) (post : List Op) : List Term :=
  { t with sg := sgMul (parl S o1) (parl S o2) ++ t.sg, ops := pre ++ o2 :: o1 :: post } ::
  (comm1 S o1 o2).flatMap fun (c, r, m) =>
    let f := argl o1 o2
    match r.op with
    | none =>
      if m = -1 then
        [{ t with cf := Poly.mul (Poly.smul c r.cf) t.cf, sg := subL f r.sg ++ t.sg, dl := subL f r.dl ++ t.dl,
                  ops := pre ++ post }]
      else []
    | some (ty, x, y) =>
      [{ t with cf := Poly.mul (Poly.smul c r.cf) t.cf, sg := subL f r.sg ++ t.sg, dl := subL f r.dl ++ t.dl,
                ops := pre ++ ⟨ty, m, f x, f y⟩ :: post }]

/-- Is `x` a bound label of the term? -/
def isBound (t : Term) (x : ℕ) : Bool := t.lab.any fun y => y.1 = x

/-- The bound label `b` is replaced by `a`; `dl` are the other deltas. -/
def elimT (t : Term) (dl : List (ℕ × ℕ)) (a b : ℕ) : Term :=
  { cf := t.cf, sg := subL (sub1 a b) t.sg, dl := subL (sub1 a b) dl, lab := t.lab.filter (fun x => x.1 ≠ b),
    ops := subO (sub1 a b) t.ops }

/-- Does the label `x` occur in the word or in a delta? -/
def occurs (t : Term) (x : ℕ) : Bool :=
  t.ops.any (fun o => o.l = x || o.r = x) || t.dl.any (fun y => y.1 = x || y.2 = x)

/-! ### Order and canonical form -/

/-- The order of creation operators: by the type, then by the mode. -/
def opLt (o1 o2 : Op) : Bool := if o1.ty = o2.ty then decide (o1.md < o2.md) else decide (o1.ty < o2.ty)

/-- The position of the operator with the left label `x`. -/
def posL (ops : List Op) (x : ℕ) : ℕ := (ops.findIdx fun o => o.l = x)

/-- The code of a word: for every operator the position of the operator with which its right index is contracted, and
the free labels. -/
def codeW (lab : List (ℕ × ℕ)) (ops : List Op) : List ℕ :=
  ops.flatMap fun o =>
    [if o.r = 0 then 0 else if lab.any (fun y => y.1 = o.r) then 1 + posL ops o.r else 1000 + o.r,
     if o.l = 0 then 0 else if lab.any (fun y => y.1 = o.l) then 1 else 1000 + o.l]

/-- The last pair of neighbouring operators in the wrong order, together with the operators before and after it.
Annihilation operators have to stand on the right of creation operators, and creation operators have to be sorted. -/
def findSwap : List Op → Option (List Op × Op × Op × List Op)
  | o1 :: o2 :: post =>
    match findSwap (o2 :: post) with
    | some (pre, x, y, q) => some (o1 :: pre, x, y, q)
    | none =>
      if (0 ≤ o1.md ∧ o2.md < 0) ∨ (o1.md < 0 ∧ o2.md < 0 ∧ opLt o2 o1 = true) then some ([], o1, o2, post) else none
  | _ => none

/-- All ways to insert an operator among operators of the same type and mode at the beginning of a word. The operator is
not moved past an operator that is equal to it. -/
def insertAll (o : Op) : List Op → List (List Op)
  | [] => [[o]]
  | x :: q => (o :: x :: q) ::
      (if o.ty = x.ty ∧ o.md = x.md ∧ ¬(o.l = x.l ∧ o.r = x.r) then (insertAll o q).map (x :: ·) else [])

/-- All words that differ from a sorted word by permutations of operators of the same type and mode. -/
def perms : List Op → List (List Op)
  | [] => [[]]
  | o :: ops => (perms ops).flatMap fun q => insertAll o q

/-- The first word in the list with the smallest code, if this code is smaller than `c`; otherwise `b`. -/
def bestOf (lab : List (ℕ × ℕ)) : List (List Op) → List Op → List ℕ → List Op
  | [], b, _ => b
  | q :: L, b, c => if lexLt (codeW lab q) c then bestOf lab L q (codeW lab q) else bestOf lab L b c

/-- The first pair of neighbouring operators that stand in the opposite order in the word `q`. -/
def findTie (q : List Op) : List Op → Option (List Op × Op × Op × List Op)
  | o1 :: o2 :: post =>
    if q.findIdx (· = o2) < q.findIdx (· = o1) then some ([], o1, o2, post)
    else match findTie q (o2 :: post) with
      | some (pre, x, y, r) => some (o1 :: pre, x, y, r)
      | none => none
  | _ => none

/-- The first pair of neighbouring operators in a sorted word that stand in the opposite order in the word with the
smallest code among the permutations of operators of the same type and mode. If there is only one permutation, there is
no such pair, and one does not have to compute the codes. -/
def findBest (lab : List (ℕ × ℕ)) (ops : List Op) : Option (List Op × Op × Op × List Op) :=
  match perms ops with
  | [_] => none
  | L => findTie (bestOf lab L ops (codeW lab ops)) ops

/-- The canonical name of a bound label: `100` plus the position of the operator with this left label. -/
def canonMap (t : Term) (x : ℕ) : ℕ := if isBound t x then 100 + posL t.ops x else x

/-- Insert a label into a sorted list of labels. -/
def insLab (x : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [x]
  | y :: L => if x.1 < y.1 then x :: y :: L else y :: insLab x L

/-- In the presence of the delta `x` the larger label is replaced by the smaller one. -/
def freeSub1 (x : ℕ × ℕ) (t : Term) : Term :=
  if x ∈ t.dl then
    { t with sg := subL (sub1 (min x.1 x.2) (max x.1 x.2)) t.sg, ops := subO (sub1 (min x.1 x.2) (max x.1 x.2)) t.ops,
             dl := (min x.1 x.2, max x.1 x.2) :: t.dl.filter (· ≠ x) }
  else t

/-- Use all deltas of the term to replace labels. The deltas remain. -/
def freeSub (t : Term) : Term := t.dl.foldr freeSub1 t

/-- All labels that occur in a term. -/
def used (t : Term) : List ℕ :=
  t.sg.flatMap (fun x => [x.1, x.2]) ++ t.dl.flatMap (fun x => [x.1, x.2]) ++ t.ops.flatMap fun o => [o.l, o.r]

/-- The test whether the bound labels can be renamed by `f`. -/
def renOK (t : Term) (f : ℕ → ℕ) : Bool :=
  decide (t.lab.map fun x => f x.1).Nodup &&
    t.lab.all fun y => (2 ≤ f y.1 : Bool) && (used t).all fun x => isBound t x || x ≠ f y.1

/-- Rename the labels. -/
def renT (f : ℕ → ℕ) (t : Term) : Term :=
  { cf := t.cf, sg := subL f t.sg, dl := subL f t.dl, lab := t.lab.map fun x => (f x.1, x.2), ops := subO f t.ops }

/-- Bring the sign to its normal form and move the sign `-1` to the coefficient. -/
def signT (t : Term) : Term :=
  match sgNorm t.sg with
  | (1, 1) :: L => { t with cf := Poly.smul (-1) t.cf, sg := L }
  | L => { t with sg := L }

/-- The canonical form of a term whose word is sorted. -/
def canonT (t : Term) : Term :=
  let t := if renOK t (canonMap t) then renT (canonMap t) t else t
  let t := signT t
  { t with lab := t.lab.foldr insLab [] }

/-! ### The normal form -/

/-- The result of one step: a list of terms with the same sum, a term in normal form, or a failure. -/
inductive Res
  | more (l : List Term)
  | nf (t : Term)
  | fail

/-- A delta that can be used for an elimination: the other deltas, and the pair `a`, `b` with `a = b` or `b` bound. -/
def findDelta (t : Term) : List (ℕ × ℕ) → Option (List (ℕ × ℕ) × ℕ × ℕ)
  | [] => none
  | (a, b) :: L =>
    if a = b ∨ isBound t b then some (L, a, b)
    else if isBound t a then some (L, b, a)
    else (findDelta t L).map fun (M, x, y) => ((a, b) :: M, x, y)

/-- The test whether the labels of an operator have the right sorts. -/
def okOp (S : Sig) (L : List (ℕ × ℕ)) (o : Op) : Bool :=
  (if S.ls o.ty = 0 then o.l = 0 else srtOf L o.l = some (S.ls o.ty)) &&
    (if S.rs o.ty = 0 then o.r = 0 else srtOf L o.r = some (S.rs o.ty))

/-- The test whether the bound labels are different from each other and from `0`, `1`. -/
def labOK (t : Term) : Bool := decide (t.lab.map Prod.fst).Nodup && t.lab.all fun x => (2 ≤ x.1 : Bool)

/-- One step for a term whose remaining deltas have been used. `ctx` lists the free labels with their sorts. A closed
loop is a bound label that does not occur in the word. Its sign has to be `(-1)^{|a|}`. -/
def step2 (S : Sig) (ctx : List (ℕ × ℕ)) (t : Term) : Res :=
  match t.lab.find? (fun x => !occurs t x.1) with
  | some (x, s) =>
    if (sgNorm t.sg).filter (fun y => y.1 = x || y.2 = x) = [(x, x)] then
      .more [{ t with cf := Poly.mul (S.dv s) t.cf, sg := (sgNorm t.sg).filter (fun y => !(y.1 = x || y.2 = x)),
                      lab := t.lab.filter fun y => y.1 ≠ x }]
    else .fail
  | none =>
  match t.ops.getLast? with
  | some o => if 0 ≤ o.md then .more [] else
    match findSwap t.ops with
    | some (pre, o1, o2, post) =>
      if okOp S (t.lab ++ ctx) o1 && okOp S (t.lab ++ ctx) o2 then .more (swapT S t pre o1 o2 post) else .fail
    | none =>
      match findBest t.lab t.ops with
      | some (pre, o1, o2, post) =>
        if okOp S (t.lab ++ ctx) o1 && okOp S (t.lab ++ ctx) o2 then .more (swapT S t pre o1 o2 post) else .fail
      | none => .nf (canonT t)
  | none => .nf (canonT t)

/-- One step of the normalization. -/
def step (S : Sig) (ctx : List (ℕ × ℕ)) (t : Term) : Res :=
  if t.cf = [] then .more [] else if labOK t = false then .fail else
  match findDelta t t.dl with
  | some (dl, a, b) =>
    if a = b then .more [{ t with dl := dl }]
    else match srtOf (t.lab ++ ctx) a, srtOf t.lab b with
      | some s, some s' => if s = s' then .more [elimT t dl a b] else .more []
      | _, _ => .fail
  | none => step2 S ctx (if t.dl = [] then t else freeSub t)

/-- The comparison of two integers. -/
def intEq : ℤ → ℤ → Bool
  | .ofNat m, .ofNat n => Nat.beq m n
  | .negSucc m, .negSucc n => Nat.beq m n
  | _, _ => false

/-- The comparison of two operators. -/
def opEq (o p : Op) : Bool := Nat.beq o.ty p.ty && intEq o.md p.md && Nat.beq o.l p.l && Nat.beq o.r p.r

/-- The comparison of two pairs of labels. -/
def pairEq (x y : ℕ × ℕ) : Bool := Nat.beq x.1 y.1 && Nat.beq x.2 y.2

/-- The comparison of two lists, with a given comparison of the entries. -/
def listEq {α : Type*} (f : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: L, b :: M =>
    match f a b with
    | true => listEq f L M
    | false => false
  | _, _ => false

/-- The test whether two terms are equal up to their coefficients. The kernel of Lean carries it out much faster than
the general decision procedure for equations between lists. -/
def sameT (t u : Term) : Bool :=
  listEq opEq t.ops u.ops && listEq pairEq t.sg u.sg && listEq pairEq t.dl u.dl && listEq pairEq t.lab u.lab

/-- Add a term in normal form to a list of terms. -/
def addT (t : Term) : List Term → List Term
  | [] => [t]
  | u :: L =>
    if sameT t u then
      (let c := Poly.add t.cf u.cf; if c = [] then L else { u with cf := c } :: L)
    else u :: addT t L

/-- **The normal form** of a sum of terms after at most `n` steps: `todo` are the terms to be treated, `done` the
terms in normal form. The second component of the result contains the terms that are left if the steps are not
sufficient or if a step fails. -/
def norm (S : Sig) (ctx : List (ℕ × ℕ)) : ℕ → List Term → List Term → List Term × List Term
  | 0, todo, done => (done, todo)
  | _ + 1, [], done => (done, [])
  | n + 1, t :: ts, done =>
    match step S ctx t with
    | .more l => norm S ctx n (l ++ ts) done
    | .nf u => norm S ctx n ts (addT u done)
    | .fail => (done, t :: ts)

/-! ### Modes of composite states and products -/

/-- Twice the conformal weight of a word. -/
def wt2 (S : Sig) (ops : List Op) : ℤ := (ops.map fun o => 2 * (-o.md - 1) + (S.hw o.ty : ℤ)).sum

/-- The operator `(O₁ O₂ ⋯ |0⟩)₍ₙ₎` on vectors of weight at most `W/2`, as a list of triples (number, sign, word). This
is the iterate formula for normally ordered products. The sums over `j` stop where the weight becomes negative. -/
def cmode (S : Sig) : List Op → ℤ → ℤ → List (ℤ × List (ℕ × ℕ) × List Op)
  | [], n, _ => if n = -1 then [(1, [], [])] else []
  | o :: rest, n, W =>
    let k := (-o.md - 1).toNat
    let hb := wt2 S rest
    let ha : ℤ := S.hw o.ty
    (List.range ((W + hb) / 2 - n).toNat).flatMap (fun (j : ℕ) =>
      (cmode S rest (n + j) W).map fun (c, s, L) =>
        ((Nat.choose (k + j) j : ℤ) * c, s, ⟨o.ty, o.md - j, o.l, o.r⟩ :: L)) ++
    (List.range ((W + ha) / 2).toNat).flatMap (fun (j : ℕ) =>
      (cmode S rest (n + o.md - j) (W + ha - 2 * (j + 1))).map fun (c, s, L) =>
        ((Nat.choose (k + j) j : ℤ) * (if k % 2 = 0 then 1 else -1) * c,
          sgMul (parl S o) (rest.flatMap (parl S)) ++ s, L ++ [⟨o.ty, j, o.l, o.r⟩]))

/-- The shift of the bound labels of a term by `k`. -/
def shf (k : ℕ) (t : Term) (x : ℕ) : ℕ := if isBound t x then x + k else x

/-- Shift the bound labels of a term. -/
def shiftT (k : ℕ) (t : Term) : Term := renT (shf k t) t

/-- The product `t₍ₙ₎u` of two terms with different bound labels. -/
def prod1 (S : Sig) (n : ℤ) (t u : Term) : List Term :=
  (cmode S t.ops n (wt2 S u.ops)).map fun x =>
    { cf := Poly.smul x.1 (Poly.mul t.cf u.cf), sg := x.2.1 ++ (t.sg ++ u.sg), dl := t.dl ++ u.dl,
      lab := t.lab ++ u.lab, ops := x.2.2 ++ u.ops }

/-- The test whether `t` and `u` are words of creation operators with admissible and different bound labels. -/
def pairOK (S : Sig) (ctx : List (ℕ × ℕ)) (t u : Term) : Bool :=
  labOK { t with lab := t.lab ++ u.lab } &&
    (t.ops ++ u.ops).all (fun o => okOp S (t.lab ++ u.lab ++ ctx) o && decide (o.md < 0)) &&
    (used t).all (fun l => !isBound u l) && (used u).all fun l => !isBound t l

/-- **The product** `X₍ₙ₎Y` of two sums of terms. -/
def prodT (S : Sig) (n : ℤ) (X Y : List Term) : List Term :=
  X.flatMap fun t => Y.flatMap fun u => prod1 S n t (shiftT 1000 u)

/-- The test whether `prodT` can be applied. -/
def prodOK (S : Sig) (ctx : List (ℕ × ℕ)) (X Y : List Term) : Bool :=
  X.all fun t => Y.all fun u => renOK u (shf 1000 u) && pairOK S ctx t (shiftT 1000 u)

/-! ### Linear operations, translation, sums over an index -/

/-- Multiply a sum of terms by a polynomial. -/
def scaleT (c : Poly) (L : List Term) : List Term := L.map fun t => { t with cf := Poly.mul c t.cf }

/-- The derivatives of a word. -/
def dOps : List Op → List (ℤ × List Op)
  | [] => []
  | a :: L => (-a.md, ⟨a.ty, a.md - 1, a.l, a.r⟩ :: L) :: (dOps L).map fun x => (x.1, a :: x.2)

/-- The translation operator on a sum of terms. -/
def dT (L : List Term) : List Term :=
  L.flatMap fun t => (dOps t.ops).map fun x => { t with cf := Poly.smul x.1 t.cf, ops := x.2 }

/-- The sum over the values of the label `x` of the sort `s`, with the sign `sg`. -/
def bindT (x s : ℕ) (sg : List (ℕ × ℕ)) (L : List Term) : List Term :=
  L.map fun t => { t with sg := sg ++ t.sg, lab := (x, s) :: t.lab }

/-- The test whether `bindT` can be applied. -/
def bindOK (x : ℕ) (sg : List (ℕ × ℕ)) (L : List Term) : Bool :=
  L.all fun t => !isBound t x && sg.all fun y => !isBound t y.1 && !isBound t y.2

end VertexAlgebraTools.IndexCalculus
