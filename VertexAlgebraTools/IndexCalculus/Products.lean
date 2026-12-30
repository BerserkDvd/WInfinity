module

public import VertexAlgebraTools.IndexCalculus.NormalForm

/-!
# The calculus for operator products: products of composite states

Let `a = O₁O₂⋯|0⟩` be a word of creation operators. By the iterate formula

    (o₍ₖ₎b)₍ₙ₎ = ∑_{j≥0} (-1)^j (k choose j) (o₍ₖ₋ⱼ₎b₍ₙ₊ⱼ₎ - (-1)^k (±1) b₍ₙ₊ₖ₋ⱼ₎o₍ⱼ₎)

the modes of `a` are sums of words. On a vector of given weight only finitely many terms are different from zero,
because there are no vectors of negative weight. The function `cmode` lists them. It follows that `prodT` computes the
products `X₍ₙ₎Y` of two sums of words (`Realization.prodT_sound`).

Here the weight is defined by the spaces `Realization.W w`, which are spanned by the words of creation operators of the
total weight `w/2`; a mode of a generator maps `W w` to the expected space (`Realization.lv_mem`). This holds if the
operator products in the signature respect the weights and the sorts of the indices. `Sig.WF` is this condition, and
`Sig.WF.of_types` reduces it to a computation.
-/

@[expose] public section

namespace VertexAlgebraTools.IndexCalculus

open VertexSuperAlgebra

/-- The sort of the index that a label in a term of an operator product stands for (`none`: the label is not allowed).
-/
def sortArg (S : Sig) (t u : ℕ) : ℕ → Option ℕ
  | 0 => some 0
  | 2 => some (S.ls t)
  | 3 => some (S.rs t)
  | 4 => some (S.ls u)
  | 5 => some (S.rs u)
  | _ => none

/-- The test whether a term in the `n`-th product of two generators of the types `t`, `u` respects the sorts of the
labels and the conformal weights. -/
def RTerm.ok (S : Sig) (t u n : ℕ) (r : RTerm) : Bool :=
  match r.op with
  | none => decide (S.hw t + S.hw u = 2 * n + 2)
  | some (v, x, y) => decide (S.hw v + 2 * n + 2 = S.hw t + S.hw u) && (decide (sortArg S t u x = some (S.ls v)) &&
      decide (sortArg S t u y = some (S.rs v)))

/-- The operator products of a signature respect the sorts and the conformal weights. -/
structure Sig.WF (S : Sig) : Prop where
  /-- the products `a₍₀₎b` -/
  ope0 : ∀ t u, ∀ r ∈ S.ope0 t u, r.ok S t u 0 = true
  /-- the products `a₍₁₎b` -/
  ope1 : ∀ t u, ∀ r ∈ S.ope1 t u, r.ok S t u 1 = true

/-- If only the types in the list `T` have operator products, the condition `Sig.WF` is checked by a computation. -/
theorem Sig.WF.of_types {S : Sig} (T : List ℕ)
    (h : ∀ t u, t ∉ T ∨ u ∉ T → S.ope0 t u = [] ∧ S.ope1 t u = [])
    (h' : (T.all fun t => T.all fun u => (S.ope0 t u).all (RTerm.ok S t u 0) && (S.ope1 t u).all (RTerm.ok S t u 1)) =
      true) : S.WF := by
  have key : ∀ t u, (∀ r ∈ S.ope0 t u, r.ok S t u 0 = true) ∧ ∀ r ∈ S.ope1 t u, r.ok S t u 1 = true := fun t u => by
    by_cases ht : t ∈ T ∧ u ∈ T
    · simpa only [Bool.and_eq_true, List.all_eq_true] using List.all_eq_true.mp (List.all_eq_true.mp h' t ht.1) u ht.2
    · rw [(h t u (not_and_or.mp ht)).1, (h t u (not_and_or.mp ht)).2]
      exact ⟨by simp, by simp⟩
  exact ⟨fun t u => (key t u).1, fun t u => (key t u).2⟩

variable {K M 𝕀 : Type*} [CommRing K] [Algebra ℚ K] [AddCommGroup M] [Module K M] [VertexSuperAlgebra K M]
  [Fintype 𝕀] [DecidableEq 𝕀] {S : Sig} (R : Realization S K M 𝕀)

private theorem wt2_cons (o : Op) (A : List Op) : wt2 S (o :: A) = 2 * (-o.md - 1) + (S.hw o.ty : ℤ) + wt2 S A :=
    by simp [wt2]

private theorem wt2_append (A B : List Op) : wt2 S (A ++ B) = wt2 S A + wt2 S B := by simp [wt2]

namespace Realization

/-- A letter: an operator with values for its two indices. -/
structure Letter (𝕀 : Type*) where
  /-- the type of the field -/
  ty : ℕ
  /-- the mode -/
  md : ℤ
  /-- the left index -/
  a : Ix 𝕀
  /-- the right index -/
  b : Ix 𝕀

/-- The indices of the letter have possible values. -/
def lgood (L : Letter 𝕀) : Prop := GoodIx R.so (S.ls L.ty) L.a ∧ GoodIx R.so (S.rs L.ty) L.b

/-- The operator of a letter. -/
def lv (L : Letter 𝕀) : M →ₗ[K] M := prod (𝕜 := K) L.md (R.g L.ty L.a L.b)

/-- Twice the weight that the operator of a letter adds. -/
def lwt (S : Sig) (L : Letter 𝕀) : ℤ := 2 * (-L.md - 1) + (S.hw L.ty : ℤ)

/-- The span of the words of creation operators of the weight `w/2`. -/
def W (w : ℤ) : Submodule K M :=
  Submodule.span K {x | ∃ A : List (Letter 𝕀), (∀ L ∈ A, R.lgood L ∧ L.md < 0) ∧ (A.map (lwt S)).sum = w ∧
      x = A.foldr (fun L v => R.lv L v) (vac (𝕜 := K))}

/-- The vacuum has the weight zero. -/
theorem vac_mem_W : vac (𝕜 := K) ∈ R.W 0 := Submodule.subset_span ⟨[], by simp, by simp, rfl⟩

/-- There are no vectors of negative weight. -/
theorem W_neg {w : ℤ} (hw : w < 0) {x : M} (hx : x ∈ R.W w) : x = 0 := by
  have : R.W w = ⊥ := by
    rw [W, Submodule.span_eq_bot]
    rintro x ⟨A, hA, h, -⟩
    exfalso
    have : 0 ≤ (A.map (lwt S)).sum := by
      refine List.sum_nonneg fun y hy => ?_
      obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hy
      have := (hA L hL).2
      unfold lwt; omega
    omega
  rw [this] at hx
  exact (Submodule.mem_bot K).mp hx

private theorem lv_neg_mem {L : Letter 𝕀} (hL : R.lgood L) (hm : L.md < 0) {w : ℤ} {x : M} (hx : x ∈ R.W w) :
    R.lv L x ∈ R.W (w + lwt S L) := by
  rw [W] at hx
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  | mem x hx =>
    obtain ⟨A, hA, hw, rfl⟩ := hx
    refine Submodule.subset_span ⟨L :: A, fun L' hL' => ?_, ?_, rfl⟩
    · rcases List.mem_cons.mp hL' with rfl | h
      · exact ⟨hL, hm⟩
      · exact hA L' h
    · simp [hw]; ring

omit [Fintype 𝕀] [DecidableEq 𝕀] in
/-- The labels in a term of an operator product stand for indices of the right sorts. -/
theorem goodIx_args {so : 𝕀 → ℕ} {s t u x : ℕ} {a b c d : Ix 𝕀} (ha : GoodIx so (S.ls t) a)
    (hb : GoodIx so (S.rs t) b) (hc : GoodIx so (S.ls u) c) (hd : GoodIx so (S.rs u) d)
    (h : sortArg S t u x = some s) : GoodIx so s (args a b c d x) := by
  match x with
  | 0 => simp only [sortArg, Option.some.injEq] at h; subst h; simp [GoodIx, args]
  | 1 => simp [sortArg] at h
  | 2 => simp only [sortArg, Option.some.injEq] at h; subst h; exact ha
  | 3 => simp only [sortArg, Option.some.injEq] at h; subst h; exact hb
  | 4 => simp only [sortArg, Option.some.injEq] at h; subst h; exact hc
  | 5 => simp only [sortArg, Option.some.injEq] at h; subst h; exact hd
  | _ + 6 => simp [sortArg] at h

/-- the commutator of two letters, applied to a vector `y` on which all letters respect the weights -/
private theorem lv_comm_mem (hS : S.WF) {L L' : Letter 𝕀} (hL : R.lgood L) (hL' : R.lgood L') {w : ℤ} {y : M}
    (hy : y ∈ R.W w) (IH : ∀ N : Letter 𝕀, R.lgood N → R.lv N y ∈ R.W (w + lwt S N))
    (h1 : R.lv L' (R.lv L y) ∈ R.W (w + lwt S L + lwt S L')) :
    R.lv L (R.lv L' y) ∈ R.W (w + lwt S L + lwt S L') := by
  have h := borcherds_comm (𝕜 := K) y L.md L'.md (R.parity L.ty _ _ hL.1 hL.2) (R.parity L'.ty _ _ hL'.1 hL'.2)
  rw [sub_eq_iff_eq_add'] at h
  change prod (𝕜 := K) L.md (R.g L.ty L.a L.b) (prod (𝕜 := K) L'.md (R.g L'.ty L'.a L'.b) y) ∈ _
  rw [h]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ h1) ?_
  rw [finiteSum_eq_sum_range (N := 2) fun j hj => by
    rw [R.ope_ge _ _ _ _ _ _ _ (by exact_mod_cast hj) hL.1 hL.2 hL'.1 hL'.2]; simp]
  refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
  have key : ∀ (n : ℕ) (l : List RTerm), (∀ r ∈ l, r.ok S L.ty L'.ty n = true) → ∀ m : ℤ, m = L.md + L'.md - n →
      prod (𝕜 := K) m ((l.map fun r => (ev R.val r.cf * signValue R.pa K (args L.a L.b L'.a L'.b) r.sg *
          dlt K (args L.a L.b L'.a L'.b) r.dl) •
        (match r.op with
          | none => vac (𝕜 := K)
          | some (v, x, y) => R.g v (args L.a L.b L'.a L'.b x) (args L.a L.b L'.a L'.b y))).sum) y ∈
        R.W (w + lwt S L + lwt S L') := by
    intro n l hl m hm
    induction l with
    | nil => simp
    | cons r l ih =>
      rw [List.map_cons, List.sum_cons, map_add, LinearMap.add_apply]
      refine Submodule.add_mem _ ?_ (ih fun r' hr' => hl r' (List.mem_cons_of_mem _ hr'))
      rw [map_smul, LinearMap.smul_apply]
      refine Submodule.smul_mem _ _ ?_
      have hr := hl r List.mem_cons_self
      unfold RTerm.ok at hr
      rcases hop : r.op with _ | ⟨v, x, z⟩
      · rw [hop] at hr
        replace hr := of_decide_eq_true hr
        dsimp only
        by_cases h2 : m = -1
        · rw [h2, vac_neg_one]
          have : w + lwt S L + lwt S L' = w := by unfold lwt; omega
          rw [this]; exact hy
        · rw [vac_prod_ne _ _ h2]; exact Submodule.zero_mem _
      · rw [hop] at hr
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
        dsimp only
        have h3 := IH ⟨v, m, args L.a L.b L'.a L'.b x, args L.a L.b L'.a L'.b z⟩
          ⟨goodIx_args hL.1 hL.2 hL'.1 hL'.2 hr.2.1, goodIx_args hL.1 hL.2 hL'.1 hL'.2 hr.2.2⟩
        have : w + lwt S (⟨v, m, args L.a L.b L'.a L'.b x, args L.a L.b L'.a L'.b z⟩ : Letter 𝕀) =
            w + lwt S L + lwt S L' := by
          unfold lwt; dsimp only; omega
        rw [this] at h3; exact h3
  have hj2 : j = 0 ∨ j = 1 := by have := Finset.mem_range.mp hj; omega
  rcases hj2 with rfl | rfl
  · have e := R.ope0 _ _ _ _ _ _ hL.1 hL.2 hL'.1 hL'.2
    rw [Nat.cast_zero, e]
    exact key 0 _ (hS.ope0 _ _) _ (by simp)
  · have e := R.ope1 _ _ _ _ _ _ hL.1 hL.2 hL'.1 hL'.2
    rw [Nat.cast_one, e]
    exact key 1 _ (hS.ope1 _ _) _ (by simp)

/-- The operators of letters respect the weights. -/
theorem lv_mem (hS : S.WF) {L : Letter 𝕀} (hL : R.lgood L) {w : ℤ} {x : M} (hx : x ∈ R.W w) :
    R.lv L x ∈ R.W (w + lwt S L) := by
  by_cases hm : L.md < 0
  · exact R.lv_neg_mem hL hm hx
  -- words of creation operators, by induction on the length
  have key : ∀ (A : List (Letter 𝕀)), (∀ N ∈ A, R.lgood N ∧ N.md < 0) → ∀ L : Letter 𝕀, R.lgood L →
      R.lv L (A.foldr (fun L v => R.lv L v) (vac (𝕜 := K))) ∈ R.W ((A.map (lwt S)).sum + lwt S L) := by
    intro A
    induction A with
    | nil =>
      intro _ L hL
      by_cases hm : L.md < 0
      · exact R.lv_neg_mem hL hm R.vac_mem_W
      · have : R.lv L (vac (𝕜 := K)) = 0 := prod_vac_nonneg _ _ (not_lt.mp hm)
        change R.lv L (vac (𝕜 := K)) ∈ _
        rw [this]; exact Submodule.zero_mem _
    | cons N A ih =>
      intro hA L hL
      have hA' : ∀ N' ∈ A, R.lgood N' ∧ N'.md < 0 := fun N' h => hA N' (List.mem_cons_of_mem _ h)
      have hN := hA N List.mem_cons_self
      have hy : A.foldr (fun L v => R.lv L v) (vac (𝕜 := K)) ∈ R.W (A.map (lwt S)).sum :=
          Submodule.subset_span ⟨A, hA', rfl, rfl⟩
      by_cases hm : L.md < 0
      · refine R.lv_neg_mem hL hm (Submodule.subset_span ⟨N :: A, hA, rfl, rfl⟩)
      · have h := R.lv_comm_mem hS hL hN.1 hy (ih hA') (R.lv_neg_mem hN.1 hN.2 (ih hA' L hL))
        have e : (A.map (lwt S)).sum + lwt S L + lwt S N = ((N :: A).map (lwt S)).sum + lwt S L := by simp; ring
        rw [e] at h; exact h
  rw [W] at hx
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  | mem x hx =>
    obtain ⟨A, hA, hw, rfl⟩ := hx
    rw [← hw]; exact key A hA L hL

/-- Words respect the weights. -/
private theorem wv_mem (hS : S.WF) {φ : ℕ → Ix 𝕀} {A : List Op} (hA : ∀ o ∈ A, R.Good φ o) {w : ℤ} {x : M}
    (hx : x ∈ R.W w) : R.wv φ A x ∈ R.W (w + wt2 S A) := by
  induction A with
  | nil => simpa [wt2] using hx
  | cons o A ih =>
    have h1 := ih fun o' ho' => hA o' (List.mem_cons_of_mem _ ho')
    have h2 := R.lv_mem hS (L := ⟨o.ty, o.md, φ o.l, φ o.r⟩) (hA o List.mem_cons_self) h1
    have e : w + wt2 S A + lwt S (⟨o.ty, o.md, φ o.l, φ o.r⟩ : Letter 𝕀) = w + wt2 S (o :: A) := by
      rw [wt2_cons]; unfold lwt; ring
    rw [e] at h2; exact h2

end Realization

private theorem cmode_wt : ∀ (A : List Op) (n W : ℤ), ∀ x ∈ cmode S A n W, wt2 S x.2.2 = wt2 S A - 2 * n - 2
  | [], n, W, x, hx => by
    unfold cmode at hx
    split_ifs at hx with h
    · rw [List.mem_singleton] at hx; subst hx; simp [wt2, h]
    · simp at hx
  | o :: A, n, W, x, hx => by
    unfold cmode at hx
    dsimp only at hx
    rw [List.mem_append, List.mem_flatMap, List.mem_flatMap] at hx
    rcases hx with ⟨j, -, hx⟩ | ⟨j, -, hx⟩
    · rw [List.mem_map] at hx
      obtain ⟨⟨c, s, L⟩, h, rfl⟩ := hx
      have := cmode_wt A _ _ _ h
      dsimp only at this ⊢
      rw [wt2_cons, wt2_cons, this]; dsimp only; ring
    · rw [List.mem_map] at hx
      obtain ⟨⟨c, s, L⟩, h, rfl⟩ := hx
      have := cmode_wt A _ _ _ h
      dsimp only at this ⊢
      rw [wt2_append, wt2_cons, wt2_cons, this]; simp only [wt2, List.map_nil, List.sum_nil]; ring

/-- a property of the labels passes to all operators of a mode -/
private theorem cmode_mem (P : ℕ → ℕ → ℕ → Prop) : ∀ (A : List Op) (n W : ℤ), (∀ o ∈ A, P o.ty o.l o.r) →
    ∀ x ∈ cmode S A n W, ∀ o ∈ x.2.2, P o.ty o.l o.r
  | [], n, W, _, x, hx, o, ho => by
    unfold cmode at hx
    split_ifs at hx with h
    · rw [List.mem_singleton] at hx; subst hx; simp at ho
    · simp at hx
  | a :: A, n, W, hA, x, hx, o, ho => by
    have hA' : ∀ o ∈ A, P o.ty o.l o.r := fun o h => hA o (List.mem_cons_of_mem _ h)
    unfold cmode at hx
    dsimp only at hx
    rw [List.mem_append, List.mem_flatMap, List.mem_flatMap] at hx
    rcases hx with ⟨j, -, hx⟩ | ⟨j, -, hx⟩
    · rw [List.mem_map] at hx
      obtain ⟨⟨c, s, L⟩, h, rfl⟩ := hx
      dsimp only at ho
      rcases List.mem_cons.mp ho with rfl | ho
      · exact hA a List.mem_cons_self
      · exact cmode_mem P A _ _ hA' _ h o ho
    · rw [List.mem_map] at hx
      obtain ⟨⟨c, s, L⟩, h, rfl⟩ := hx
      dsimp only at ho
      rcases List.mem_append.mp ho with ho | ho
      · exact cmode_mem P A _ _ hA' _ h o ho
      · rw [List.mem_singleton] at ho; subst ho
        exact hA a List.mem_cons_self

namespace Realization

/-- The value of a triple (number, sign, word), applied to a vector. -/
private def mval (φ : ℕ → Ix 𝕀) (x : ℤ × List (ℕ × ℕ) × List Op) (y : M) : M :=
  ((x.1 : K) * signValue R.pa K φ x.2.1) • R.wv φ x.2.2 y

private theorem wv_vac_parity {φ : ℕ → Ix 𝕀} (h0 : φ 0 = .none) (h1 : φ 1 = .unit) {A : List Op}
    (hA : ∀ o ∈ A, R.Good φ o) :
    proj (𝕜 := K) (toPar (parOf (pa := R.pa) φ (A.flatMap (parl S)))) (R.wv φ A (vac (𝕜 := K))) =
      R.wv φ A (vac (𝕜 := K)) := by
  induction A with
  | nil => exact proj_vac
  | cons o A ih =>
    have ih' := ih fun o' h => hA o' (List.mem_cons_of_mem _ h)
    have hg := hA o List.mem_cons_self
    have h2 := R.parity o.ty _ _ hg.1 hg.2
    have h3 := isHomog_prod (𝕜 := K) o.md h2 ih'
    have e : ∀ X Y : List ℕ, parOf (pa := R.pa) φ (X ++ Y) = xor (parOf (pa := R.pa) φ X) (parOf (pa := R.pa) φ Y) := by
      intro X Y
      induction X with
      | nil => simp [parOf]
      | cons x X ihX =>
        have a : ∀ Z, parOf (pa := R.pa) φ (x :: Z) = xor ((φ x).par R.pa) (parOf (pa := R.pa) φ Z) := fun _ => rfl
        rw [List.cons_append, a, a, ihX, Bool.xor_assoc]
    rwa [List.flatMap_cons, e, parOf_parl h0 h1, toPar_xor]

private theorem coeff_iter (k j : ℕ) :
    (-1 : K) ^ j * genChoose (((-1 - (k : ℤ) : ℤ)) : K) j = (Nat.choose (k + j) j : K) := by
  rw [genChoose_neg]
  have : (j : K) - ((-1 - (k : ℤ) : ℤ) : K) - 1 = ((k + j : ℕ) : K) := by push_cast; ring
  rw [this, genChoose_natCast]

omit [Algebra ℚ K] [Module K M] [VertexSuperAlgebra K M] in
private theorem sum_flatMap_range {α : Type*} (N : ℕ) (f : ℕ → List α) (g : α → M) :
    (((List.range N).flatMap f).map g).sum = ∑ j ∈ Finset.range N, ((f j).map g).sum := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]; simp

/-- **Modes of composite states**: `cmode` lists the terms of the operator `(O₁O₂⋯|0⟩)₍ₙ₎` on vectors of a weight
`≤ W/2`. -/
private theorem cmode_sound (hS : S.WF) {φ : ℕ → Ix 𝕀} (h0 : φ 0 = .none) (h1 : φ 1 = .unit) :
    ∀ (A : List Op) (n W w : ℤ) (y : M),
    (∀ o ∈ A, R.Good φ o ∧ o.md < 0) → w ≤ W → y ∈ R.W w →
    prod (𝕜 := K) n (R.wv φ A (vac (𝕜 := K))) y = ((cmode S A n W).map fun x => R.mval φ x y).sum
  | [], n, W, w, y, _, _, _ => by
    unfold cmode
    split_ifs with h
    · subst h; simp [mval, vac_neg_one]
    · rw [wv_nil, vac_prod_ne _ _ h]; simp
  | o :: A, n, W, w, y, hA, hw, hy => by
    have hA' : ∀ o ∈ A, R.Good φ o ∧ o.md < 0 := fun o h => hA o (List.mem_cons_of_mem _ h)
    have hg := hA o List.mem_cons_self
    obtain ⟨k, hk⟩ : ∃ k : ℕ, o.md = -1 - (k : ℤ) := ⟨(-o.md - 1).toNat, by have := hg.2; omega⟩
    have hk' : (-o.md - 1).toNat = k := by omega
    have hgood : ∀ (n W : ℤ), ∀ x ∈ cmode S A n W, ∀ o ∈ x.2.2, R.Good φ o := fun n W =>
      cmode_mem (fun t l r => GoodIx R.so (S.ls t) (φ l) ∧ GoodIx R.so (S.rs t) (φ r)) A n W fun o h => (hA' o h).1
    -- the operator of the first letter
    set a : M := R.g o.ty (φ o.l) (φ o.r) with ha
    set b : M := R.wv φ A (vac (𝕜 := K)) with hb
    have hay : ∀ j : ℤ, prod (𝕜 := K) j a y ∈ R.W (w + (S.hw o.ty : ℤ) - 2 * (j + 1)) := by
      intro j
      have := R.lv_mem hS (L := ⟨o.ty, j, φ o.l, φ o.r⟩) hg.1 hy
      have e : w + lwt S (⟨o.ty, j, φ o.l, φ o.r⟩ : Letter 𝕀) = w + (S.hw o.ty : ℤ) - 2 * (j + 1) := by unfold lwt; ring
      rw [e] at this; exact this
    -- the modes of `b` on `y` vanish for large index
    have hby : ∀ j : ℕ, ((W + wt2 S A) / 2 - n).toNat ≤ j → prod (𝕜 := K) (n + j) b y = 0 := by
      intro j hj
      rw [hb, cmode_sound hS h0 h1 A (n + j) W w y hA' hw hy]
      refine List.sum_eq_zero fun z hz => ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      have h2 := R.wv_mem hS (hgood _ _ x hx) hy
      rw [cmode_wt A _ _ x hx] at h2
      unfold mval
      rw [R.W_neg (by omega) h2, smul_zero]
    have hay0 : ∀ j : ℕ, ((W + (S.hw o.ty : ℤ)) / 2).toNat ≤ j → prod (𝕜 := K) (j : ℤ) a y = 0 := fun j hj =>
      R.W_neg (by omega) (hay j)
    have hpar := R.parity o.ty _ _ hg.1.1 hg.1.2
    have hparb := R.wv_vac_parity h0 h1 fun o h => (hA' o h).1
    have h := borcherds_iterate (𝕜 := K) y o.md n hpar hparb
    change prod (𝕜 := K) n (prod (𝕜 := K) o.md a b) y = _
    rw [h]
    set J1 := ((W + wt2 S A) / 2 - n).toNat with hJ1
    set J2 := ((W + (S.hw o.ty : ℤ)) / 2).toNat with hJ2
    rw [finiteSum_eq_sum_range (N := max J1 J2) fun j hj => by
      rw [hby j (le_trans (le_max_left _ _) hj), hay0 j (le_trans (le_max_right _ _) hj)]; simp]
    -- split into the two sums
    have hsign : ∀ j : ℕ, ((-1 : K) ^ j * genChoose (o.md : K) j) = (Nat.choose (k + j) j : K) := by
      intro j; rw [hk]; exact coeff_iter k j
    have hσ : intSign K o.md = -(-1 : K) ^ k := by
      rw [hk, show (-1 - (k : ℤ)) = -1 - k from rfl, intSign_sub, intSign_neg_one, intSign_natCast]; ring
    simp only [hsign, smul_sub, Finset.sum_sub_distrib]
    have e1 : ∑ j ∈ Finset.range (max J1 J2),
        (Nat.choose (k + j) j : K) • prod (𝕜 := K) (o.md - j) a (prod (𝕜 := K) (n + j) b y) =
        ∑ j ∈ Finset.range J1, (Nat.choose (k + j) j : K) • prod (𝕜 := K) (o.md - j) a (prod (𝕜 := K) (n + j) b y) := by
      refine (Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun j _ hj => ?_).symm
      rw [hby j (by simpa using hj)]; simp
    set κ : K := Parity.koszulSign K (toPar (xor (S.od o.ty) (xor ((φ o.l).par R.pa) ((φ o.r).par R.pa))))
      (toPar (parOf (pa := R.pa) φ (A.flatMap (parl S)))) with hκdef
    have e2 : ∑ j ∈ Finset.range (max J1 J2), (Nat.choose (k + j) j : K) • (intSign K o.md * κ) •
          prod (𝕜 := K) (n + o.md - j) b (prod (𝕜 := K) (j : ℤ) a y) =
        ∑ j ∈ Finset.range J2, (Nat.choose (k + j) j : K) • (intSign K o.md * κ) •
          prod (𝕜 := K) (n + o.md - j) b (prod (𝕜 := K) (j : ℤ) a y) := by
      refine (Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun j _ hj => ?_).symm
      rw [hay0 j (by simpa using hj)]; simp
    rw [e1, e2]
    -- the right side
    unfold cmode
    dsimp only
    rw [hk', List.map_append, List.sum_append, sub_eq_add_neg]
    congr 1
    · -- first sum
      rw [sum_flatMap_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hb, cmode_sound hS h0 h1 A (n + j) W w y hA' hw hy, List.map_map]
      generalize cmode S A (n + j) W = l
      induction l with
      | nil => simp
      | cons x l ih =>
        obtain ⟨c, s, L⟩ := x
        rw [List.map_cons, List.sum_cons, map_add, smul_add, ih, List.map_cons, List.sum_cons]
        congr 1
        simp only [mval, Function.comp, map_smul, smul_smul, wv_cons]
        change _ = _ • prod (𝕜 := K) (o.md - j) a _
        congr 1; push_cast; ring
    · -- second sum
      rw [sum_flatMap_range, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hb, cmode_sound hS h0 h1 A (n + o.md - j) (W + (S.hw o.ty : ℤ) - 2 * (j + 1))
        (w + (S.hw o.ty : ℤ) - 2 * (j + 1)) _ hA' (by omega) (hay j), List.map_map]
      have hκ : κ = signValue R.pa K φ (sgMul (parl S o) (A.flatMap (parl S))) := by
        rw [hκdef, koszul_toPar, sgn_sgMul, parOf_parl h0 h1]
      rw [hκ]
      have hε : ((if k % 2 = 0 then (1 : ℤ) else -1 : ℤ) : K) = (-1) ^ k := by
        split_ifs with h2
        · rw [Even.neg_one_pow (Nat.even_iff.mpr h2)]; simp
        · rw [Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))]; simp
      generalize cmode S A (n + o.md - j) (W + (S.hw o.ty : ℤ) - 2 * (j + 1)) = l
      induction l with
      | nil => simp
      | cons x l ih =>
        obtain ⟨c, s, L⟩ := x
        rw [List.map_cons, List.sum_cons, smul_add, smul_add, neg_add, ih, List.map_cons, List.sum_cons]
        congr 1
        simp only [mval, Function.comp, smul_smul, wv_append, wv_cons, wv_nil, sgn_append]
        change -(_ • _) = _ • R.wv φ L (prod (𝕜 := K) (j : ℤ) a y)
        rw [← neg_smul]
        congr 1
        rw [hσ]
        push_cast
        rw [show ((if k % 2 = 0 then (1 : K) else -1) : K) = (-1) ^ k by rw [← hε]; split_ifs <;> simp]
        ring

end Realization

/-- A label is bound if it occurs in the list of bound labels. -/
theorem isBound_iff {t : Term} {x : ℕ} : isBound t x = true ↔ ∃ y ∈ t.lab, y.1 = x := by unfold isBound; simp

namespace Realization

private theorem prod_tv0 (hS : S.WF) {φ : ℕ → Ix 𝕀} (h0 : φ 0 = .none) (h1 : φ 1 = .unit) {t u : Term}
    (ht : ∀ o ∈ t.ops, R.Good φ o ∧ o.md < 0) (hu : ∀ o ∈ u.ops, R.Good φ o ∧ o.md < 0) (n : ℤ) :
    prod (𝕜 := K) n (R.tv0 φ t) (R.tv0 φ u) = ((prod1 S n t u).map (R.tv0 φ)).sum := by
  have hy : R.wv φ u.ops (vac (𝕜 := K)) ∈ R.W (wt2 S u.ops) := by
    have := R.wv_mem hS (fun o ho => (hu o ho).1) R.vac_mem_W
    simpa using this
  unfold tv0 prod1
  rw [map_smul, map_smul, LinearMap.smul_apply, R.cmode_sound hS h0 h1 _ n _ _ _ ht le_rfl hy, List.map_map]
  generalize cmode S t.ops n (wt2 S u.ops) = l
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, smul_add, smul_add, ih, List.map_cons, List.sum_cons]
    congr 1
    simp only [mval, Function.comp, smul_smul, ev_smul, ev_mul, sgn_append, dlt_append, wv_append]
    congr 1; ring

/-- The product of two terms with different bound labels. -/
private theorem prod1_sound (hS : S.WF) {ctx : List (ℕ × ℕ)} {ρ : ℕ → Ix 𝕀} (hρ : Fits R.so ctx ρ) {t u : Term}
    (h : pairOK S ctx t u = true) (n : ℤ) :
    prod (𝕜 := K) n (R.tv ρ t) (R.tv ρ u) = R.tvs ρ (prod1 S n t u) := by
  unfold pairOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hl : LabOK (t.lab ++ u.lab) := labOK_iff.mp h1
  have hdis : ∀ x ∈ t.lab, ∀ y ∈ u.lab, x.1 ≠ y.1 := by
    have := hl.1
    rw [List.map_append, List.nodup_append] at this
    intro x hx y hy
    exact this.2.2 _ (List.mem_map.mpr ⟨x, hx, rfl⟩) _ (List.mem_map.mpr ⟨y, hy, rfl⟩)
  -- the sum over the labels of the product
  have hR : R.tvs ρ (prod1 S n t u) = ∑ χ ∈ Env R.so (t.lab ++ u.lab) ρ, prod (𝕜 := K) n (R.tv0 χ t) (R.tv0 χ u) := by
    have hlab : ∀ v ∈ prod1 S n t u, v.lab = t.lab ++ u.lab := by
      intro v hv
      unfold prod1 at hv
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hv
      rfl
    rw [Finset.sum_congr rfl fun χ hχ => by
      obtain ⟨h5, h6⟩ := env_zero_one hl hχ hρ
      exact R.prod_tv0 hS h5 h6 (fun o ho => ⟨R.good_of_okOp hl hχ hρ (h2 o (List.mem_append_left _ ho)).1,
          (h2 o (List.mem_append_left _ ho)).2⟩)
        (fun o ho => ⟨R.good_of_okOp hl hχ hρ (h2 o (List.mem_append_right _ ho)).1,
            (h2 o (List.mem_append_right _ ho)).2⟩) n]
    unfold tvs
    generalize prod1 S n t u = L at hlab
    induction L with
    | nil => simp
    | cons v L ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [Finset.sum_add_distrib, ← ih fun w hw => hlab w (List.mem_cons_of_mem _ hw)]
      congr 1
      unfold tv
      rw [hlab v List.mem_cons_self]
  rw [hR]
  unfold tv
  have e0 : prod (𝕜 := K) n (∑ φ ∈ Env R.so t.lab ρ, R.tv0 φ t) (∑ φ ∈ Env R.so u.lab ρ, R.tv0 φ u) =
      ∑ φ ∈ Env R.so t.lab ρ, ∑ ψ ∈ Env R.so u.lab ρ, prod (𝕜 := K) n (R.tv0 φ t) (R.tv0 ψ u) := by
    rw [map_sum (prod (𝕜 := K) n), LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun φ _ => map_sum _ _ _
  rw [e0, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij (fun χ => (fun l => if isBound u l then ρ l else χ l,
      fun l => if isBound t l then ρ l else χ l)) ?_ ?_ ?_ ?_
  · intro χ hχ
    rw [mem_Env] at hχ
    rw [Finset.mem_product, mem_Env, mem_Env]
    refine ⟨⟨fun x hx => ?_, fun l hl' => ?_⟩, ⟨fun x hx => ?_, fun l hl' => ?_⟩⟩
    · dsimp only
      rw [ite_eq_right fun e => by obtain ⟨y, hy, e⟩ := isBound_iff.mp e; exact hdis x hx y hy e.symm]
      exact hχ.1 x (List.mem_append_left _ hx)
    · dsimp only
      split_ifs with e
      · rfl
      · refine hχ.2 l fun x hx e2 => ?_
        rcases List.mem_append.mp hx with hx | hx
        · exact hl' x hx e2
        · exact e (isBound_iff.mpr ⟨x, hx, e2⟩)
    · dsimp only
      rw [ite_eq_right fun e => by obtain ⟨y, hy, e⟩ := isBound_iff.mp e; exact hdis y hy x hx e]
      exact hχ.1 x (List.mem_append_right _ hx)
    · dsimp only
      split_ifs with e
      · rfl
      · refine hχ.2 l fun x hx e2 => ?_
        rcases List.mem_append.mp hx with hx | hx
        · exact e (isBound_iff.mpr ⟨x, hx, e2⟩)
        · exact hl' x hx e2
  · intro χ hχ χ' hχ' e
    rw [Prod.mk.injEq] at e
    funext l
    by_cases h5 : isBound u l = true
    · have h6 : isBound t l = false := by
        by_contra h7
        obtain ⟨x, hx, e1⟩ := isBound_iff.mp (by simpa using h7 : isBound t l = true)
        obtain ⟨y, hy, e2⟩ := isBound_iff.mp h5
        exact hdis x hx y hy (e1.trans e2.symm)
      have := congrFun e.2 l
      simpa [h6] using this
    · have := congrFun e.1 l
      simpa [h5] using this
  · rintro ⟨φ, ψ⟩ hp
    rw [Finset.mem_coe, Finset.mem_product, mem_Env, mem_Env] at hp
    obtain ⟨hφ, hψ⟩ := hp
    dsimp only at hφ hψ
    refine ⟨fun l => if isBound u l then ψ l else φ l, ?_, ?_⟩
    · rw [Finset.mem_coe, mem_Env]
      refine ⟨fun x hx => ?_, fun l hl' => ?_⟩
      · rcases List.mem_append.mp hx with hx | hx
        · rw [ite_eq_right fun e => by obtain ⟨y, hy, e⟩ := isBound_iff.mp e; exact hdis x hx y hy e.symm]
          exact hφ.1 x hx
        · rw [ite_eq_left (isBound_iff.mpr ⟨x, hx, rfl⟩)]
          exact hψ.1 x hx
      · rw [ite_eq_right fun e => by obtain ⟨y, hy, e⟩ := isBound_iff.mp e; exact hl' y (List.mem_append_right _ hy) e]
        exact hφ.2 l fun x hx => hl' x (List.mem_append_left _ hx)
    · refine Prod.ext ?_ ?_
      · funext l
        dsimp only
        split_ifs with e
        · refine (hφ.2 l fun x hx e2 => ?_).symm
          obtain ⟨y, hy, e⟩ := isBound_iff.mp e
          exact hdis x hx y hy (e2.trans e.symm)
        · rfl
      · funext l
        dsimp only
        split_ifs with e e2
        · refine (hψ.2 l fun y hy e2 => ?_).symm
          obtain ⟨x, hx, e⟩ := isBound_iff.mp e
          exact hdis x hx y hy (e.trans e2.symm)
        · rfl
        · rw [hφ.2 l fun x hx e3 => e (isBound_iff.mpr ⟨x, hx, e3⟩),
            hψ.2 l fun x hx e3 => e2 (isBound_iff.mpr ⟨x, hx, e3⟩)]
  · intro χ hχ
    dsimp only
    rw [R.tv0_congr (t := t) (ψ := fun l => if isBound u l then ρ l else χ l) fun l hl' => by simp [h3 l hl'],
      R.tv0_congr (t := u) (ψ := fun l => if isBound t l then ρ l else χ l) fun l hl' => by simp [h4 l hl']]

/-- **Products of states**: `prodT` computes `X₍ₙ₎Y`. -/
theorem prodT_sound (hS : S.WF) {ctx : List (ℕ × ℕ)} {ρ : ℕ → Ix 𝕀} (hρ : Fits R.so ctx ρ) {X Y : List Term}
    (h : prodOK S ctx X Y = true) (n : ℤ) :
    prod (𝕜 := K) n (R.tvs ρ X) (R.tvs ρ Y) = R.tvs ρ (prodT S n X Y) := by
  unfold prodOK at h
  simp only [List.all_eq_true, Bool.and_eq_true] at h
  unfold prodT
  induction X with
  | nil => simp
  | cons t X ih =>
    rw [tvs_cons, map_add, LinearMap.add_apply, ih fun t ht => h t (List.mem_cons_of_mem _ ht), List.flatMap_cons,
        tvs_append]
    congr 1
    have h' := h t List.mem_cons_self
    clear ih h
    induction Y with
    | nil => simp
    | cons u Y ih =>
      rw [tvs_cons, map_add, ih fun u hu => h' u (List.mem_cons_of_mem _ hu), List.flatMap_cons, tvs_append]
      congr 1
      obtain ⟨h1, h2⟩ := h' u List.mem_cons_self
      rw [← R.prod1_sound hS hρ h2 n]
      congr 1
      exact (R.renT_sound (fun x hx => by unfold shf; simp [hx]) h1).symm

end Realization

end VertexAlgebraTools.IndexCalculus
