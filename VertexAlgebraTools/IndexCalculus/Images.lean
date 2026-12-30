module

public import VertexAlgebraTools.IndexCalculus.Weights

/-!
# The calculus for operator products: fields that are given by formulas

Let `R` be a realization of a signature `S`, and let `S'` be another signature. For every type `t` of `S'` let a formula
`im t l r` in the fields of `S` be given, where `l`, `r` are the labels of the two indices. This file contains a test
whether the values of these formulas have the operator products that are listed in `S'`.

* `poleDefect S' im n t u L` is the formula for the difference between the product `a₍ₙ₎b` of the images `a`, `b` of two
  fields of the types `t`, `u` and its value according to the list `L`.
* `imageOK S S' im t u` is the test for two types: the differences for `n = 0, 1` are zero, the first image has the
  listed weight and parity, and the sum of the two weights is less than 3. If all pairs pass, `a₍ₙ₎b = 0` for `n ≥ 2`.
* `Realization.ofImages`: if the test is successful for all pairs of types, the values of the formulas are a realization
  of `S'`. It is assumed that `S` and `S'` satisfy `Sig.WF` and give the same superdimensions.

For example, `S'` describes the currents of `𝔤𝔩(I)` and free pairs, and the images are a free field realization.
-/

@[expose] public section

namespace VertexAlgebraTools.IndexCalculus

open VertexSuperAlgebra

/-! ### The test -/

/-- The label `n` for an index of the sort `s`, and `0` if there is no index (`s = 0`). -/
def slot (s n : ℕ) : ℕ := if s = 0 then 0 else n

/-- The labels of the four indices of two fields of the types `t`, `u`: these are `2, …, 5`, or `0` if there is no
index. -/
def slots (S : Sig) (t u : ℕ) : ℕ → ℕ :=
  argl ⟨t, 0, slot (S.ls t) 2, slot (S.rs t) 3⟩ ⟨u, 0, slot (S.ls u) 4, slot (S.rs u) 5⟩

/-- The labels that occur for two fields of the types `t`, `u`, with their sorts. -/
def slotSorts (S : Sig) (t u : ℕ) : List (ℕ × ℕ) :=
  [(2, S.ls t), (3, S.rs t), (4, S.ls u), (5, S.rs u)].filter fun x => x.2 ≠ 0

section Images

variable (S S' : Sig) (im : ℕ → ℕ → ℕ → Expr)

/-- The formula for a term in an operator product of `S'`, after the fields have been replaced by their formulas. The
labels in the term are replaced by `f`. -/
def imageRow (f : ℕ → ℕ) (r : RTerm) : Expr :=
  r.cf • .sign (subL f r.sg) (.delta (subL f r.dl) (match r.op with
    | none => .vac
    | some (v, x, y) => im v (f x) (f y)))

/-- The formula for the difference between the `n`-th product of the images of two fields of the types `t`, `u` and its
value according to the list `L`. -/
def poleDefect (n t u : ℕ) (L : List RTerm) : Expr :=
  .mul n (im t (slots S' t u 2) (slots S' t u 3)) (im u (slots S' t u 4) (slots S' t u 5)) -
    L.foldr (fun r e => imageRow im (slots S' t u) r + e) (.scale [] .vac)

/-- **The test** whether the images of two fields of the types `t`, `u` have the operator product that is listed in
`S'`, and whether the first one has the right weight and parity. -/
def imageOK (t u : ℕ) : Bool :=
  decide ((im t (slots S' t u 2) (slots S' t u 3)).grade? S (slotSorts S' t u) =
      some ((S'.hw t : ℤ), parAdd (parl S' ⟨t, 0, slots S' t u 2, slots S' t u 3⟩) [])) &&
    (decide (S'.hw t + S'.hw u < 6) && ((poleDefect S' im 0 t u (S'.ope0 t u)).isZero S (slotSorts S' t u) &&
      (poleDefect S' im 1 t u (S'.ope1 t u)).isZero S (slotSorts S' t u)))

end Images

/-! ### The test is correct -/

section Sound

variable {K M 𝕀 : Type*} [CommRing K] [Algebra ℚ K] [AddCommGroup M] [Module K M] [VertexSuperAlgebra K M]
  [Fintype 𝕀] [DecidableEq 𝕀] {S S' : Sig} {R : Realization S K M 𝕀} {im : ℕ → ℕ → ℕ → Expr}
  {g : ℕ → Ix 𝕀 → Ix 𝕀 → M}

omit [Fintype 𝕀] [DecidableEq 𝕀] in
private theorem GoodIx.eq_none {so : 𝕀 → ℕ} {s : ℕ} {a : Ix 𝕀} (h : GoodIx so s a) (hs : s = 0) : a = .none := by
  rwa [GoodIx, ite_eq_left hs] at h

omit [Fintype 𝕀] [DecidableEq 𝕀] in
private theorem GoodIx.exists_eq {so : 𝕀 → ℕ} {s : ℕ} {a : Ix 𝕀} (h : GoodIx so s a) (hs : s ≠ 0) :
    ∃ i, a = .idx i ∧ so i = s := by
  rwa [GoodIx, ite_eq_right hs] at h

section Labels

variable {so : 𝕀 → ℕ} {t u : ℕ} {a b c d : Ix 𝕀} (ha : GoodIx so (S'.ls t) a) (hb : GoodIx so (S'.rs t) b)
  (hc : GoodIx so (S'.ls u) c) (hd : GoodIx so (S'.rs u) d)

include ha hb hc hd

omit [Fintype 𝕀] [DecidableEq 𝕀] in
private theorem args_slots : args a b c d ∘ slots S' t u = args a b c d := by
  rw [slots, Realization.args_comp rfl rfl]
  have key : ∀ {s n : ℕ} {x : Ix 𝕀}, GoodIx so s x → args a b c d n = x → args a b c d (slot s n) = x := by
    intro s n x hx h
    unfold slot
    split_ifs with hs
    · exact (hx.eq_none hs).symm
    · exact h
  rw [key ha rfl, key hb rfl, key hc rfl, key hd rfl]

omit [Fintype 𝕀] [DecidableEq 𝕀] in
private theorem fits_args : Fits so (slotSorts S' t u) (args a b c d) := by
  refine ⟨rfl, rfl, fun x hx => ?_⟩
  obtain ⟨hx, hs⟩ := List.mem_filter.mp hx
  replace hs : x.2 ≠ 0 := of_decide_eq_true hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  exacts [ha.exists_eq hs, hb.exists_eq hs, hc.exists_eq hs, hd.exists_eq hs]

end Labels

private theorem slots_lt (S' : Sig) (t u x : ℕ) : slots S' t u x < 20 := by
  have h : ∀ s n, slot s n ≤ n := fun s n => by unfold slot; split_ifs <;> omega
  unfold slots argl
  split
  · omega
  · omega
  · exact (h _ 2).trans_lt (by omega)
  · exact (h _ 3).trans_lt (by omega)
  · exact (h _ 4).trans_lt (by omega)
  · exact (h _ 5).trans_lt (by omega)

variable (hS : S.WF) (hS' : S'.WF) {T : List ℕ}
  (hT : ∀ t a b, GoodIx R.so (S'.ls t) a → GoodIx R.so (S'.rs t) b → t ∈ T)
  (hg : ∀ (φ : ℕ → Ix 𝕀) (t l r : ℕ), φ 0 = .none → l < 20 → r < 20 → GoodIx R.so (S'.ls t) (φ l) →
    GoodIx R.so (S'.rs t) (φ r) → (im t l r).val R φ = g t (φ l) (φ r))
  (h : ∀ t ∈ T, ∀ u ∈ T, imageOK S S' im t u = true)

section Values

variable {t u : ℕ} {a b c d : Ix 𝕀} (ha : GoodIx R.so (S'.ls t) a) (hb : GoodIx R.so (S'.rs t) b)
  (hc : GoodIx R.so (S'.ls u) c) (hd : GoodIx R.so (S'.rs u) d)

include hg ha hb hc hd

/-- the values of the formulas for two fields -/
private theorem val_slots : (im t (slots S' t u 2) (slots S' t u 3)).val R (args a b c d) = g t a b ∧
    (im u (slots S' t u 4) (slots S' t u 5)).val R (args a b c d) = g u c d := by
  have e : ∀ x, args a b c d (slots S' t u x) = args a b c d x := congrFun (args_slots ha hb hc hd)
  constructor
  · rw [hg _ _ _ _ rfl (slots_lt ..) (slots_lt ..) (by rw [e]; exact ha) (by rw [e]; exact hb), e, e]; rfl
  · rw [hg _ _ _ _ rfl (slots_lt ..) (slots_lt ..) (by rw [e]; exact hc) (by rw [e]; exact hd), e, e]; rfl

include hS hT h in
/-- the weight and the parity of the vector `g t a b` -/
private theorem grade_image : g t a b ∈ R.W (S'.hw t) ∧
    proj (𝕜 := K) (toPar (xor (S'.od t) (xor (a.par R.pa) (b.par R.pa)))) (g t a b) = g t a b := by
  have h1 := h t (hT t a b ha hb) u (hT u c d hc hd)
  rw [imageOK, Bool.and_eq_true] at h1
  have e : ∀ x, args a b c d (slots S' t u x) = args a b c d x := congrFun (args_slots ha hb hc hd)
  have h2 := Expr.val_grade R hS _ (fits_args ha hb hc hd) (of_decide_eq_true h1.1)
  rwa [(val_slots hg ha hb hc hd).1, parOf_parAdd, Realization.parOf_parl rfl rfl,
    show parOf (pa := R.pa) _ [] = false from rfl, Bool.xor_false, e, e] at h2

include hS in
/-- if the formula `poleDefect` is zero, the list `L` gives the `n`-th product -/
private theorem prod_image {n : ℕ} {L : List RTerm} (hL : ∀ r ∈ L, r.ok S' t u n = true)
    (h1 : (poleDefect S' im n t u L).isZero S (slotSorts S' t u) = true) :
    prod (𝕜 := K) (n : ℤ) (g t a b) (g u c d) = (L.map fun r =>
      (ev R.val r.cf * signValue R.pa K (args a b c d) r.sg * dlt K (args a b c d) r.dl) • (match r.op with
        | none => vac (𝕜 := K)
        | some (v, x, y) => g v (args a b c d x) (args a b c d y))).sum := by
  have e' := args_slots (S' := S') ha hb hc hd
  have e : ∀ x, args a b c d (slots S' t u x) = args a b c d x := congrFun e'
  have h2 := Expr.val_eq_zero R hS (fits_args ha hb hc hd) h1
  rw [poleDefect, Expr.val_sub, sub_eq_zero, Expr.val, (val_slots hg ha hb hc hd).1,
    (val_slots hg ha hb hc hd).2] at h2
  rw [h2]
  clear h1 h2
  induction L with
  | nil => exact zero_smul K _
  | cons r L ih =>
    rw [List.foldr_cons, Expr.val_add, ih fun r hr => hL r (List.mem_cons_of_mem _ hr), List.map_cons, List.sum_cons]
    congr 1
    rw [imageRow, Expr.val_smul, Expr.val, Expr.val, sgn_subL, dlt_subL, e', smul_smul, smul_smul]
    congr 1
    have hr := hL r List.mem_cons_self
    unfold RTerm.ok at hr
    rcases r with ⟨cf, sg, dl, _ | ⟨v, x, y⟩⟩
    · rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      have hx := Realization.goodIx_args ha hb hc hd hr.2.1
      have hy := Realization.goodIx_args ha hb hc hd hr.2.2
      rw [← e] at hx hy
      rw [hg _ _ _ _ rfl (slots_lt ..) (slots_lt ..) hx hy, e, e]

end Values

/-- **Fields that are given by formulas.** Let the formulas `im t l r` have the values `g t a b`, where `a`, `b` are the
values of the labels `l`, `r` (hypothesis `hg`; the formulas may use the labels `n ≥ 20` for sums). Let `T` be a list of
all types of the signature `S'`. If the test `imageOK` is successful for all pairs of types, the vectors `g t a b` are a
realization of `S'`. Both signatures have to satisfy `Sig.WF` and to give the same superdimensions (`hdv`). -/
def Realization.ofImages (hdv : S'.dv = S.dv) : Realization S' K M 𝕀 where
  so := R.so
  pa := R.pa
  val := R.val
  g := g
  parity _ _ _ ha hb := by exact (grade_image hS hT hg h ha hb ha hb).2
  ope0 t u a b c d ha hb hc hd := by
    have h1 := h t (hT t a b ha hb) u (hT u c d hc hd)
    rw [imageOK, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h1
    exact prod_image hS hg ha hb hc hd (n := 0) (hS'.ope0 t u) h1.2.2.1
  ope1 t u a b c d ha hb hc hd := by
    have h1 := h t (hT t a b ha hb) u (hT u c d hc hd)
    rw [imageOK, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h1
    exact prod_image hS hg ha hb hc hd (n := 1) (hS'.ope1 t u) h1.2.2.2
  ope_ge t u a b c d n hn ha hb hc hd := by
    have h1 := h t (hT t a b ha hb) u (hT u c d hc hd)
    rw [imageOK, Bool.and_eq_true, Bool.and_eq_true] at h1
    have h2 := of_decide_eq_true h1.2.1
    exact R.prod_eq_zero_of_mem_W hS (grade_image hS hT hg h ha hb ha hb).1 (grade_image hS hT hg h hc hd hc hd).1
      (by omega)
  dims s := by rw [hdv]; exact R.dims s

end Sound

end VertexAlgebraTools.IndexCalculus
