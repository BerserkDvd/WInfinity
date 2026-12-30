module

public import VertexAlgebraTools.IndexCalculus.Weights
public import VertexAlgebraTools.OperatorProducts.TensorProducts

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The calculus for operator products: realizations by families of generators

The calculus works with a signature `S`, which lists the operator products of fields that carry indices. This file
connects signatures with the lists `D : LinearOPE K G` of operator products of generators `x : G`.

* `Models S D so pa val lab`: the signature `S` describes the operator products `D`, if the generator `x` is regarded
  as a field with the name `lab x`, that is, with a type and two indices. This is a statement about the two lists
  only.
* `Realization.ofHasOPE`: then every family of vectors with the operator products `D` in a vertex superalgebra is a
  realization of `S`, and all identities that the calculus proves hold for it. `Models.hasOPE` is the converse: the
  fields of a realization of `S` have the operator products `D`.
* `glPole`, `glForm` are the entries of a signature for the currents of `𝔤𝔩(I)`, and `xyPole`, `yxPole` those for free
  pairs. The indices may have several sorts, and the type of a field may depend on the sorts of its indices.
  `models_gl` and `models_pair` say that these entries describe the lists `glOPE` and `pairOPE`. `Models.sum` treats two
  systems with trivial operator products between them.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.IndexCalculus

open VertexSuperAlgebra LinearOPE

/-! ### Signatures that describe a list of operator products -/

section Models

variable {K 𝕀 G G₁ G₂ : Type*} [CommRing K] [DecidableEq 𝕀]

/-- The name of a field: its type and its two indices. -/
abbrev Name (𝕀 : Type*) := ℕ × Ix 𝕀 × Ix 𝕀

/-- The coefficient of a term in the operator product of two fields with the indices `a`, `b` and `c`, `d`. -/
def coef (pa : 𝕀 → Bool) (val : ℕ → K) (a b c d : Ix 𝕀) (r : RTerm) : K :=
  ev val r.cf * signValue pa K (args a b c d) r.sg * dlt K (args a b c d) r.dl

/-- The linear part of an operator product, as a combination of names of fields. -/
def linPart (pa : 𝕀 → Bool) (val : ℕ → K) (a b c d : Ix 𝕀) (l : List RTerm) : Name 𝕀 →₀ K :=
  (l.map fun r => match r.op with
    | none => 0
    | some (v, i, j) => Finsupp.single (v, args a b c d i, args a b c d j) (coef pa val a b c d r)).sum

/-- The multiple of the vacuum in an operator product. -/
def vacPart (pa : 𝕀 → Bool) (val : ℕ → K) (a b c d : Ix 𝕀) (l : List RTerm) : K :=
  (l.map fun r => match r.op with
    | none => coef pa val a b c d r
    | some _ => 0).sum

/-- **The signature `S` describes the operator products `D`**, if the generator `x` has the name `lab x`. The indices
have the sorts `so` and the parities `pa`, and `val` are the values of the variables. -/
structure Models (S : Sig) (D : LinearOPE K G) (so : 𝕀 → ℕ) (pa : 𝕀 → Bool) (val : ℕ → K) (lab : G → Name 𝕀) :
    Prop where
  /-- the parities of the generators -/
  par : ∀ x, D.par x = toPar (xor (S.od (lab x).1) (xor ((lab x).2.1.par pa) ((lab x).2.2.par pa)))
  /-- the linear part of the simple poles -/
  lin : ∀ x y, (D.lin x y).mapDomain lab =
    linPart pa val (lab x).2.1 (lab x).2.2 (lab y).2.1 (lab y).2.2 (S.ope0 (lab x).1 (lab y).1)
  /-- the multiples of the vacuum in the simple poles -/
  simple : ∀ x y, D.simple x y =
    vacPart pa val (lab x).2.1 (lab x).2.2 (lab y).2.1 (lab y).2.2 (S.ope0 (lab x).1 (lab y).1)
  /-- the double poles have no linear part -/
  lin_one : ∀ x y, linPart pa val (lab x).2.1 (lab x).2.2 (lab y).2.1 (lab y).2.2 (S.ope1 (lab x).1 (lab y).1) = 0
  /-- the double poles -/
  double : ∀ x y, D.double x y =
    vacPart pa val (lab x).2.1 (lab x).2.2 (lab y).2.1 (lab y).2.2 (S.ope1 (lab x).1 (lab y).1)

/-- Two systems with trivial operator products between them. -/
theorem Models.sum {S : Sig} {D₁ : LinearOPE K G₁} {D₂ : LinearOPE K G₂} {so : 𝕀 → ℕ} {pa : 𝕀 → Bool} {val : ℕ → K}
    {lab₁ : G₁ → Name 𝕀} {lab₂ : G₂ → Name 𝕀} (h₁ : Models S D₁ so pa val lab₁) (h₂ : Models S D₂ so pa val lab₂)
    (h : ∀ x y, S.ope0 (lab₁ x).1 (lab₂ y).1 = [] ∧ S.ope0 (lab₂ y).1 (lab₁ x).1 = [] ∧
      S.ope1 (lab₁ x).1 (lab₂ y).1 = [] ∧ S.ope1 (lab₂ y).1 (lab₁ x).1 = []) :
    Models S (D₁.sum D₂) so pa val (Sum.elim lab₁ lab₂) where
  par := by
    rintro (x | x)
    · exact h₁.par x
    · exact h₂.par x
  lin := by
    rintro (x | x) (y | y)
    · exact (Finsupp.mapDomain_comp).symm.trans (h₁.lin x y)
    · change Finsupp.mapDomain _ 0 = linPart _ _ _ _ _ _ (S.ope0 (lab₁ x).1 (lab₂ y).1)
      rw [(h x y).1, Finsupp.mapDomain_zero]; rfl
    · change Finsupp.mapDomain _ 0 = linPart _ _ _ _ _ _ (S.ope0 (lab₂ x).1 (lab₁ y).1)
      rw [(h y x).2.1, Finsupp.mapDomain_zero]; rfl
    · exact (Finsupp.mapDomain_comp).symm.trans (h₂.lin x y)
  simple := by
    rintro (x | x) (y | y)
    · exact h₁.simple x y
    · change 0 = vacPart _ _ _ _ _ _ (S.ope0 (lab₁ x).1 (lab₂ y).1)
      rw [(h x y).1]; rfl
    · change 0 = vacPart _ _ _ _ _ _ (S.ope0 (lab₂ x).1 (lab₁ y).1)
      rw [(h y x).2.1]; rfl
    · exact h₂.simple x y
  lin_one := by
    rintro (x | x) (y | y)
    · exact h₁.lin_one x y
    · change linPart _ _ _ _ _ _ (S.ope1 (lab₁ x).1 (lab₂ y).1) = 0
      rw [(h x y).2.2.1]; rfl
    · change linPart _ _ _ _ _ _ (S.ope1 (lab₂ x).1 (lab₁ y).1) = 0
      rw [(h y x).2.2.2]; rfl
    · exact h₂.lin_one x y
  double := by
    rintro (x | x) (y | y)
    · exact h₁.double x y
    · change 0 = vacPart _ _ _ _ _ _ (S.ope1 (lab₁ x).1 (lab₂ y).1)
      rw [(h x y).2.2.1]; rfl
    · change 0 = vacPart _ _ _ _ _ _ (S.ope1 (lab₂ x).1 (lab₁ y).1)
      rw [(h y x).2.2.2]; rfl
    · exact h₂.double x y

end Models

/-! ### Realizations and families of generators -/

section Realize

variable {K M 𝕀 G : Type*} [CommRing K] [Algebra ℚ K] [AddCommGroup M] [Module K M] [VertexSuperAlgebra K M]
  [Fintype 𝕀] [DecidableEq 𝕀] {S : Sig} {D : LinearOPE K G} {so : 𝕀 → ℕ} {pa : 𝕀 → Bool} {val : ℕ → K}
  {lab : G → Name 𝕀} {φ : G → M}

omit [Algebra ℚ K] [VertexSuperAlgebra K M] [Fintype 𝕀] in
private theorem linComb_part (g : ℕ → Ix 𝕀 → Ix 𝕀 → M) (w : M) (a b c d : Ix 𝕀) (l : List RTerm) :
    Finsupp.linearCombination K (fun n : Name 𝕀 => g n.1 n.2.1 n.2.2) (linPart pa val a b c d l) +
        vacPart pa val a b c d l • w =
      (l.map fun r => coef pa val a b c d r • (match r.op with
        | none => w
        | some (v, x, y) => g v (args a b c d x) (args a b c d y))).sum := by
  induction l with
  | nil => simp [linPart, vacPart]
  | cons r l ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    simp only [linPart, vacPart, List.map_cons, List.sum_cons, map_add, add_smul]
    rcases r.op with _ | ⟨v, x, y⟩
    · simp only [map_zero]; abel
    · simp only [Finsupp.linearCombination_single, zero_smul]; abel

/-- **A family of vectors with the operator products `D` is a realization of every signature that describes `D`.** The
field of the realization with the name of the generator `x` is `φ x` (hypothesis `hg`). The hypothesis `hs` says that
the signature has no other fields, and `hd` that it knows the superdimensions. -/
def Realization.ofHasOPE (hM : Models S D so pa val lab) (g : ℕ → Ix 𝕀 → Ix 𝕀 → M)
    (hg : ∀ x, g (lab x).1 (lab x).2.1 (lab x).2.2 = φ x)
    (hs : ∀ t a b, GoodIx so (S.ls t) a → GoodIx so (S.rs t) b → ∃ x, lab x = (t, a, b))
    (hd : ∀ s, ev val (S.dv s) = ∑ i with so i = s, if pa i then (-1 : K) else 1) (h : HasOPE D φ) :
    Realization S K M 𝕀 where
  so := so
  pa := pa
  val := val
  g := g
  parity t a b ha hb := by
    obtain ⟨x, hx⟩ := hs t a b ha hb
    have e := hM.par x
    have e' := hg x
    rw [hx] at e e'
    rw [e', ← e]
    exact h.homog x
  ope0 t u a b c d ha hb hc hd := by
    obtain ⟨x, hx⟩ := hs t a b ha hb
    obtain ⟨y, hy⟩ := hs u c d hc hd
    have e1 := hM.lin x y
    have e2 := hM.simple x y
    have e3 := hg x
    have e4 := hg y
    rw [hx] at e3
    rw [hy] at e4
    rw [hx, hy] at e1 e2
    rw [e3, e4, h.zero, e2]
    refine Eq.trans (congrArg (· + _) ?_) (linComb_part g (vac (𝕜 := K)) a b c d (S.ope0 t u))
    rw [← e1, Finsupp.linearCombination_mapDomain]
    exact congrArg (fun f => Finsupp.linearCombination K f _) (funext fun z => (hg z).symm)
  ope1 t u a b c d ha hb hc hd := by
    obtain ⟨x, hx⟩ := hs t a b ha hb
    obtain ⟨y, hy⟩ := hs u c d hc hd
    have e1 := hM.lin_one x y
    have e2 := hM.double x y
    have e3 := hg x
    have e4 := hg y
    rw [hx] at e3
    rw [hy] at e4
    rw [hx, hy] at e1 e2
    rw [e3, e4, h.one, e2]
    refine Eq.trans ?_ (linComb_part g (vac (𝕜 := K)) a b c d (S.ope1 t u))
    dsimp only at e1
    rw [e1, map_zero, zero_add]
  ope_ge t u a b c d n hn ha hb hc hd := by
    obtain ⟨x, hx⟩ := hs t a b ha hb
    obtain ⟨y, hy⟩ := hs u c d hc hd
    have e3 := hg x
    have e4 := hg y
    rw [hx] at e3
    rw [hy] at e4
    rw [e3, e4, h.ge_two x y n hn]
  dims := hd

/-- **The fields of a realization of `S` have the operator products `D`**, if `S` describes `D`. The hypothesis `hl`
says that the indices of the generators have the right sorts. -/
theorem Models.hasOPE (R : Realization S K M 𝕀) (hM : Models S D R.so R.pa R.val lab)
    (hl : ∀ x, GoodIx R.so (S.ls (lab x).1) (lab x).2.1 ∧ GoodIx R.so (S.rs (lab x).1) (lab x).2.2) :
    HasOPE D fun x => R.g (lab x).1 (lab x).2.1 (lab x).2.2 where
  homog x := by rw [hM.par]; exact R.parity _ _ _ (hl x).1 (hl x).2
  zero x y := by
    rw [R.ope0 _ _ _ _ _ _ (hl x).1 (hl x).2 (hl y).1 (hl y).2, hM.simple]
    refine (linComb_part R.g (vac (𝕜 := K)) _ _ _ _ _).symm.trans (congrArg (· + _) ?_)
    rw [← hM.lin, Finsupp.linearCombination_mapDomain]
    rfl
  one x y := by
    rw [R.ope1 _ _ _ _ _ _ (hl x).1 (hl x).2 (hl y).1 (hl y).2, hM.double]
    refine (linComb_part R.g (vac (𝕜 := K)) _ _ _ _ _).symm.trans ?_
    rw [hM.lin_one, map_zero, zero_add]
  ge_two x y n hn := R.ope_ge _ _ _ _ _ _ n hn (hl x).1 (hl x).2 (hl y).1 (hl y).2

end Realize

/-! ### Currents and pairs -/

section Lists

/-- The Kronecker delta for the labels `x`, `y` of two indices of the sort `s`. It is left out for `s = 0`, that is, if
there are no indices. -/
def dIx (s x y : ℕ) : List (ℕ × ℕ) := if s = 0 then [] else [(x, y)]

/-- **The simple pole of the currents** `A_ab` and `A_cd` of `𝔤𝔩(I)`, where `s₁, …, s₄` are the sorts of `a, b, c, d`
and `ty s s'` is the type of a current with indices of the sorts `s`, `s'`. It is `δ_bc A_ad - (±1) δ_da A_cb`. A
delta of two indices of different sorts is zero. -/
def glPole (ty : ℕ → ℕ → ℕ) (s₁ s₂ s₃ s₄ : ℕ) : List RTerm :=
  (if s₂ = s₃ then [⟨[(1, [])], [], dIx s₂ 3 4, some (ty s₁ s₄, 2, 5)⟩] else []) ++
    if s₁ = s₄ then [⟨[(-1, [])], [(2, 4), (2, 5), (3, 4), (3, 5)], dIx s₁ 2 5, some (ty s₃ s₂, 4, 3)⟩] else []

/-- **The double pole of the currents** `A_ab` and `A_cd` for the form `κ str(xy) + str(x) str(y)`. -/
def glForm (κ : Poly) (s₁ s₂ s₃ s₄ : ℕ) : List RTerm :=
  (if s₂ = s₃ ∧ s₁ = s₄ then [⟨κ, [(2, 2)], dIx s₂ 3 4 ++ dIx s₁ 2 5, none⟩] else []) ++
    if s₁ = s₂ ∧ s₃ = s₄ then [⟨[(1, [])], [(2, 2), (4, 4)], dIx s₁ 2 3 ++ dIx s₃ 4 5, none⟩] else []

/-- **The pole of `x_i` and `y_j`** for free pairs `x_i(z)y_j(w) ~ δ_ij/(z-w)`. The field `x_i` has a left index of the
sort `s₁` and a right index of the sort `s₂`, and `y_i` has the same two indices in the other order. If there is only
one index, then `s₁ = 0`. -/
def xyPole (s₁ s₂ : ℕ) : List RTerm := [⟨[(1, [])], [], dIx s₂ 3 4 ++ dIx s₁ 2 5, none⟩]

/-- The pole of `y_i` and `x_j` for free pairs. -/
def yxPole (s₁ s₂ : ℕ) : List RTerm := [⟨[(-1, [])], [(2, 2), (3, 3)], dIx s₁ 3 4 ++ dIx s₂ 2 5, none⟩]

end Lists

section Atoms

variable {K 𝕀 I J : Type*} [CommRing K] [DecidableEq 𝕀] [DecidableEq I] [DecidableEq J] {S : Sig} {so : 𝕀 → ℕ}
  {pa : 𝕀 → Bool} {val : ℕ → K}

omit [DecidableEq 𝕀] in
/-- The value of the constant polynomial `1`. -/
theorem ev_polyOne : ev val [(1, [])] = 1 := by simp [ev_cons, mon]

omit [DecidableEq 𝕀] in
/-- The value of the constant polynomial `-1`. -/
theorem ev_polyNeg : ev val [(-1, [])] = -1 := by simp [ev_cons, mon]

/-- The sign that belongs to a parity. -/
theorem sgn_toPar (a : Bool) : VertexAlgebraTools.sgn K (toPar a) = if a then -1 else 1 := by
  cases a <;> simp [VertexAlgebraTools.sgn, toPar]

/-- The value of the delta `dIx`, if labels of the sort `0` stand for no index. -/
theorem dlt_dIx {φ : ℕ → Ix 𝕀} {s x y : ℕ} (h : s = 0 → φ x = φ y) :
    dlt K φ (dIx s x y) = if φ x = φ y then 1 else 0 := by
  unfold dIx
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (h h1) h2
  · simp [h2]
  · simp [h2]

/-- **The currents of `𝔤𝔩(I)`** with the form `α str(xy) + str(x) str(y)`. The index `a ∈ I` has the value `e a` and the
sort `s a`, and the current `A_ab` has the type `ty (s a) (s b)`. The polynomial `κ` has the value `α`. -/
theorem models_gl {p : I → Parity} {α : K} {e : I → Ix 𝕀} (he : Function.Injective e)
    (hp : ∀ a, p a = toPar ((e a).par pa)) {s : I → ℕ} (hs : ∀ a, s a = 0 → e a = .none) {ty : ℕ → ℕ → ℕ} {κ : Poly}
    (hκ : ev val κ = α)
    (h0 : ∀ a b c d : I, S.ope0 (ty (s a) (s b)) (ty (s c) (s d)) = glPole ty (s a) (s b) (s c) (s d))
    (h1 : ∀ a b c d : I, S.ope1 (ty (s a) (s b)) (ty (s c) (s d)) = glForm κ (s a) (s b) (s c) (s d))
    (h2 : ∀ a b, S.od (ty (s a) (s b)) = false) :
    Models S (glOPE p α 1) so pa val fun x : I × I => (ty (s x.1) (s x.2), e x.1, e x.2) := by
  -- the deltas for two indices of the same sort
  have hδ : ∀ {φ : ℕ → Ix 𝕀} {x y : ℕ} {a b : I}, φ x = e a → φ y = e b → s a = s b →
      dlt K φ (dIx (s a) x y) = if a = b then 1 else 0 := fun {φ x y a b} hx hy h => by
    rw [dlt_dIx fun h3 => by rw [hx, hy, hs a h3, hs b (h ▸ h3)], hx, hy]
    simp only [he.eq_iff]
  have hσ : ∀ a, (if (e a).par pa && (e a).par pa then -1 else 1 : K) = VertexAlgebraTools.sgn K (p a) := fun a => by
    rw [hp, sgn_toPar, Bool.and_self]
  refine ⟨fun x => ?_, fun ⟨a, b⟩ ⟨c, d⟩ => ?_, fun x y => ?_, fun x y => ?_, fun ⟨a, b⟩ ⟨c, d⟩ => ?_⟩
  · rw [h2, Bool.false_xor, toPar_xor]
    change p x.1 + p x.2 = _
    rw [hp, hp]
  · dsimp only
    rw [h0]
    change Finsupp.mapDomain _ (glBracket p (a, b) (c, d)) = _
    rw [glBracket, Finsupp.mapDomain_sub, Finsupp.mapDomain_smul, sub_eq_add_neg, glPole, linPart, List.map_append,
      List.sum_append]
    congr 1
    · by_cases h : s b = s c
      · rw [ite_eq_left h, List.map_singleton, List.sum_singleton]
        dsimp only [coef]
        rw [hδ (a := b) (b := c) rfl rfl h, ev_polyOne, sgn_nil, one_mul, one_mul]
        split_ifs <;> simp [args]
      · rw [ite_eq_right h, ite_eq_right fun e => h (congrArg s e)]; simp
    · by_cases h : s a = s d
      · rw [ite_eq_left h, List.map_singleton, List.sum_singleton]
        dsimp only [coef]
        rw [hδ (a := a) (b := d) rfl rfl h, ev_polyNeg]
        have h3 : signValue pa K (args (e a) (e b) (e c) (e d)) [(2, 4), (2, 5), (3, 4), (3, 5)] =
            Parity.koszulSign K (p a + p b) (p c + p d) := by
          rw [Parity.koszulSign_add_left, Parity.koszulSign_add_right, Parity.koszulSign_add_right, hp a, hp b, hp c,
            hp d]
          simp only [koszul_toPar, sgn_cons, sgn_nil, sg1, args]
          ring
        rw [h3]
        by_cases h4 : a = d
        · rw [ite_eq_left h4, ite_eq_left h4.symm]
          simp [args]
        · rw [ite_eq_right h4, ite_eq_right (Ne.symm h4)]; simp
      · rw [ite_eq_right h, ite_eq_right fun e => h (congrArg s e.symm)]; simp
  · rw [h0, glPole]
    simp only [vacPart, List.map_append, List.sum_append]
    split_ifs <;> simp [glOPE]
  · rw [h1, glForm]
    simp only [linPart, List.map_append, List.sum_append]
    split_ifs <;> simp
  · rw [h1, glForm, vacPart, List.map_append, List.sum_append]
    change α * strForm p (a, b) (c, d) + 1 * (strace p (a, b) * strace p (c, d)) = _
    congr 1
    · by_cases h : s b = s c ∧ s a = s d
      · rw [ite_eq_left h, List.map_singleton, List.sum_singleton]
        dsimp only [coef]
        rw [dlt_append, hδ (a := b) (b := c) rfl rfl h.1, hδ (a := a) (b := d) rfl rfl h.2, hκ, strForm]
        simp only [sgn_cons, sgn_nil, sg1, args, hσ, ite_and]
        split_ifs <;> simp
      · rw [ite_eq_right h, strForm, ite_eq_right fun e => h ⟨congrArg s e.1, congrArg s e.2⟩]; simp
    · by_cases h : s a = s b ∧ s c = s d
      · rw [ite_eq_left h, List.map_singleton, List.sum_singleton]
        dsimp only [coef]
        rw [dlt_append, hδ (a := a) (b := b) rfl rfl h.1, hδ (a := c) (b := d) rfl rfl h.2, ev_polyOne, strace, strace]
        simp only [sgn_cons, sgn_nil, sg1, args, hσ]
        split_ifs <;> simp
      · rw [ite_eq_right h, strace, strace]
        by_cases h3 : a = b
        · rw [ite_eq_right (c := c = d) fun e => h ⟨congrArg s h3, congrArg s e⟩]; simp
        · rw [ite_eq_right h3]; simp

/-- **Free pairs** `x_i(z)y_j(w) ~ δ_ij/(z-w)`. The field `x_j` has the type `tx j` and the indices `l j`, `r j` of the
sorts `s₁ j`, `s₂ j`, and `y_j` has the type `ty j` and the same indices in the other order. -/
theorem models_pair {q : J → Parity} {l r : J → Ix 𝕀} (hlr : ∀ i j, l i = l j → r i = r j → i = j)
    (hq : ∀ j, q j = toPar (xor ((l j).par pa) ((r j).par pa))) {s₁ s₂ : J → ℕ} (h₁ : ∀ j, s₁ j = 0 → l j = .none)
    (h₂ : ∀ j, s₂ j = 0 → r j = .none) {tx ty : J → ℕ}
    (hxy : ∀ i j, S.ope0 (tx i) (ty j) = if s₁ i = s₁ j ∧ s₂ i = s₂ j then xyPole (s₁ i) (s₂ i) else [])
    (hyx : ∀ i j, S.ope0 (ty i) (tx j) = if s₁ i = s₁ j ∧ s₂ i = s₂ j then yxPole (s₁ i) (s₂ i) else [])
    (h0 : ∀ i j, S.ope0 (tx i) (tx j) = [] ∧ S.ope0 (ty i) (ty j) = [])
    (h1 : ∀ i j, ∀ t ∈ [tx i, ty i], ∀ u ∈ [tx j, ty j], S.ope1 t u = [])
    (h2 : ∀ j, S.od (tx j) = false ∧ S.od (ty j) = false) :
    Models S (pairOPE K q) so pa val (Sum.elim (fun j => (tx j, l j, r j)) fun j => (ty j, r j, l j)) := by
  -- the coefficients of the two poles
  have hx : ∀ i j, s₁ i = s₁ j ∧ s₂ i = s₂ j →
      vacPart pa val (l i) (r i) (r j) (l j) (xyPole (s₁ i) (s₂ i)) = if i = j then 1 else 0 := fun i j h => by
    simp only [vacPart, xyPole, List.map_singleton, List.sum_singleton, coef]
    rw [dlt_append, dlt_dIx fun h3 => (h₂ i h3).trans (h₂ j (h.2 ▸ h3)).symm,
      dlt_dIx fun h3 => (h₁ i h3).trans (h₁ j (h.1 ▸ h3)).symm, ev_polyOne, sgn_nil]
    by_cases e : i = j
    · subst e; simp [args]
    · rw [ite_eq_right e]
      by_cases e1 : l i = l j
      · simp [args, e1, show r i ≠ r j from fun e2 => e (hlr i j e1 e2)]
      · simp [args, e1]
  have hy : ∀ i j, s₁ i = s₁ j ∧ s₂ i = s₂ j → vacPart pa val (r i) (l i) (l j) (r j) (yxPole (s₁ i) (s₂ i)) =
      if i = j then -VertexAlgebraTools.sgn K (q i) else 0 := fun i j h => by
    simp only [vacPart, yxPole, List.map_singleton, List.sum_singleton, coef]
    rw [dlt_append, dlt_dIx fun h3 => (h₁ i h3).trans (h₁ j (h.1 ▸ h3)).symm,
      dlt_dIx fun h3 => (h₂ i h3).trans (h₂ j (h.2 ▸ h3)).symm, ev_polyNeg]
    by_cases e : i = j
    · subst e
      rw [ite_eq_left rfl, hq, sgn_toPar]
      simp only [sgn_cons, sgn_nil, sg1, args]
      cases (l i).par pa <;> cases (r i).par pa <;> simp
    · rw [ite_eq_right e]
      by_cases e1 : l i = l j
      · simp [args, e1, show r i ≠ r j from fun e2 => e (hlr i j e1 e2)]
      · simp [args, e1]
  have h3 : ∀ i j, ¬ (s₁ i = s₁ j ∧ s₂ i = s₂ j) → i ≠ j := fun i j h e => h ⟨congrArg s₁ e, congrArg s₂ e⟩
  refine ⟨?_, fun x y => ?_, ?_, ?_, ?_⟩
  · rintro (j | j)
    · change q j = toPar (xor (S.od (tx j)) _)
      rw [(h2 j).1, Bool.false_xor, hq]; rfl
    · change q j = toPar (xor (S.od (ty j)) _)
      rw [(h2 j).2, Bool.false_xor, hq, Bool.xor_comm]; rfl
  · refine (Finsupp.mapDomain_zero (M := K)).trans ?_
    rcases x with i | i <;> rcases y with j | j <;> dsimp only [Sum.elim_inl, Sum.elim_inr]
    · rw [(h0 i j).1]; rfl
    · rw [hxy]; split_ifs <;> simp [linPart, xyPole]
    · rw [hyx]; split_ifs <;> simp [linPart, yxPole]
    · rw [(h0 i j).2]; rfl
  · rintro (i | i) (j | j) <;> dsimp only [Sum.elim_inl, Sum.elim_inr]
    · rw [(h0 i j).1]; rfl
    · rw [hxy]
      split_ifs with h
      · exact (hx i j h).symm
      · exact ite_eq_right (h3 i j h)
    · rw [hyx]
      split_ifs with h
      · exact (hy i j h).symm
      · exact ite_eq_right (h3 i j h)
    · rw [(h0 i j).2]; rfl
  · rintro (i | i) (j | j) <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> rw [h1 i j _ (by simp) _ (by simp)] <;> rfl
  · rintro (i | i) (j | j) <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> rw [h1 i j _ (by simp) _ (by simp)] <;> rfl

end Atoms

end VertexAlgebraTools.IndexCalculus
