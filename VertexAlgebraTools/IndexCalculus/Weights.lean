module

public import VertexAlgebraTools.IndexCalculus.ZeroCriterion

import VertexAlgebraTools.Basic.EvenAlgebras

/-!
# The calculus for operator products: weights, parities, and regular products

`Realization.W w` is the space of the vectors of the conformal weight `w/2` that are formed with the fields of a
realization (see `VertexAlgebraTools.IndexCalculus.Products`). The theorems below assume that the signature satisfies
`Sig.WF`.

* `Realization.prod_mem_W`: the product `x₍ₙ₎y` of vectors of the weights `a/2` and `b/2` has the weight
  `(a + b)/2 - n - 1`. The proof is by induction on the length of the word `x`, with the iterate formula. There are no
  vectors of negative weight, so the products `x₍ₙ₎y` vanish for large `n` (`Realization.prod_eq_zero_of_mem_W`).
* `Expr.grade?` computes the weight and the parity of a formula, and `Expr.val_grade` proves that its value has this
  weight and this parity.
* `Expr.isRegular S ctx e f` is a test whether all products `e₍ₙ₎f`, `n ≥ 0`, vanish (`Expr.prod_eq_zero`). For large
  `n` this follows from the weights, and the finitely many other products are computed with `Expr.isZero`.
-/

@[expose] public section

namespace VertexAlgebraTools.IndexCalculus

open VertexSuperAlgebra

/-! ### The algorithm -/

/-- Insert a label into a sorted list of labels. Two equal labels cancel. -/
def parIns (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: L => if x = y then L else if x < y then x :: y :: L else y :: parIns x L

/-- The sum of two parities. A parity is given by a list of labels and is the sum of the parities of these labels. The
list `B` is sorted. -/
def parAdd (A B : List ℕ) : List ℕ := A.foldr parIns B

namespace Expr

/-- Twice the conformal weight of a formula, and its parity as a sorted list of labels. The result is `none` if a field
has labels of the wrong sort, or if the summands of a sum have different weights or parities. `ctx` lists the free
labels with their sorts. -/
def grade? (S : Sig) : List (ℕ × ℕ) → Expr → Option (ℤ × List ℕ)
  | _, vac => some (0, [])
  | ctx, gen t l r => if okOp S ctx ⟨t, -1, l, r⟩ then some (S.hw t, parAdd (parl S ⟨t, -1, l, r⟩) []) else none
  | ctx, der e =>
    match e.grade? S ctx with
    | some (a, A) => some (a + 2, A)
    | none => none
  | ctx, mul n e f =>
    match e.grade? S ctx, f.grade? S ctx with
    | some (a, A), some (b, B) => some (a + b - 2 * (n + 1), parAdd A B)
    | _, _ => none
  | ctx, scale _ e => e.grade? S ctx
  | ctx, sign _ e => e.grade? S ctx
  | ctx, delta _ e => e.grade? S ctx
  | ctx, add e f =>
    match e.grade? S ctx, f.grade? S ctx with
    | some g, some g' => if g = g' then some g else none
    | _, _ => none
  | ctx, sum x s e =>
    if (2 ≤ x : Bool) && ctx.all fun y => decide (y.1 ≠ x) then
      match e.grade? S ((x, s) :: ctx) with
      | some g => if x ∈ g.2 then none else some g
      | none => none
    else none

/-- The test whether all products `e₍ₙ₎f`, `n ≥ 0`, of the values of two formulas vanish. -/
def isRegular (S : Sig) (ctx : List (ℕ × ℕ)) (e f : Expr) : Bool :=
  match e.grade? S ctx, f.grade? S ctx with
  | some (a, _), some (b, _) => (List.range ((a + b) / 2).toNat).all fun n => (mul n e f).isZero S ctx
  | _, _ => false

end Expr

variable {K M 𝕀 : Type*} [CommRing K] [Algebra ℚ K] [AddCommGroup M] [Module K M] [VertexSuperAlgebra K M]
  [Fintype 𝕀] [DecidableEq 𝕀] {S : Sig} (R : Realization S K M 𝕀)

/-! ### The weight of a product -/

namespace Realization

private theorem word_parity {A : List (Letter 𝕀)} (hA : ∀ L ∈ A, R.lgood L) :
    ∃ q : Parity, proj (𝕜 := K) q (A.foldr (fun L v => R.lv L v) (vac (𝕜 := K))) =
      A.foldr (fun L v => R.lv L v) (vac (𝕜 := K)) := by
  induction A with
  | nil => exact ⟨_, proj_vac⟩
  | cons L A ih =>
    obtain ⟨q, hq⟩ := ih fun L' h => hA L' (List.mem_cons_of_mem _ h)
    have hL := hA L List.mem_cons_self
    exact ⟨_, isHomog_prod L.md (R.parity L.ty _ _ hL.1 hL.2) hq⟩

/-- **The weight of a product**: if `x` and `y` have the weights `a/2` and `b/2`, then `x₍ₙ₎y` has the weight
`(a + b)/2 - n - 1`. It is assumed that the operator products in the signature respect the weights (`Sig.WF`). -/
theorem prod_mem_W (hS : S.WF) {a b : ℤ} {x y : M} (hx : x ∈ R.W a) (hy : y ∈ R.W b) (n : ℤ) :
    prod (𝕜 := K) n x y ∈ R.W (a + b - 2 * (n + 1)) := by
  -- it suffices to consider a word `x`; the proof is by induction on its length with the iterate formula
  have key : ∀ (A : List (Letter 𝕀)), (∀ L ∈ A, R.lgood L ∧ L.md < 0) → ∀ (n b : ℤ) (y : M), y ∈ R.W b →
      prod (𝕜 := K) n (A.foldr (fun L v => R.lv L v) (vac (𝕜 := K))) y ∈
        R.W ((A.map (lwt S)).sum + b - 2 * (n + 1)) := by
    intro A
    induction A with
    | nil =>
      intro _ n b y hy
      change prod (𝕜 := K) n (vac (𝕜 := K)) y ∈ _
      by_cases h : n = -1
      · subst h
        rw [vac_neg_one]
        simpa using hy
      · rw [vac_prod_ne _ _ h]; exact Submodule.zero_mem _
    | cons L A ih =>
      intro hA n b y hy
      have hA' : ∀ L' ∈ A, R.lgood L' ∧ L'.md < 0 := fun L' h => hA L' (List.mem_cons_of_mem _ h)
      have hL := (hA L List.mem_cons_self).1
      obtain ⟨q, hq⟩ := R.word_parity fun L' h => (hA' L' h).1
      change prod (𝕜 := K) n (prod (𝕜 := K) L.md (R.g L.ty L.a L.b) _) y ∈ _
      rw [borcherds_iterate (𝕜 := K) y L.md n (R.parity L.ty _ _ hL.1 hL.2) hq]
      refine finiteSum_mem _ fun j => Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ ?_))
      · have h1 := R.lv_mem hS (L := ⟨L.ty, L.md - j, L.a, L.b⟩) hL (ih hA' (n + j) b y hy)
        have e : (A.map (lwt S)).sum + b - 2 * (n + j + 1) + lwt S (⟨L.ty, L.md - j, L.a, L.b⟩ : Letter 𝕀) =
            ((L :: A).map (lwt S)).sum + b - 2 * (n + 1) := by
          rw [List.map_cons, List.sum_cons]; unfold lwt; ring
        rw [e] at h1; exact h1
      · have h1 := ih hA' (n + L.md - j) _ _ (R.lv_mem hS (L := ⟨L.ty, j, L.a, L.b⟩) hL hy)
        have e : (A.map (lwt S)).sum + (b + lwt S (⟨L.ty, j, L.a, L.b⟩ : Letter 𝕀)) - 2 * (n + L.md - j + 1) =
            ((L :: A).map (lwt S)).sum + b - 2 * (n + 1) := by
          rw [List.map_cons, List.sum_cons]; unfold lwt; ring
        rw [e] at h1; exact h1
  rw [W] at hx
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
  | add x x' _ _ hx hx' => rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ hx hx'
  | smul c x _ hx => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ _ hx
  | mem x hx =>
    obtain ⟨A, hA, hw, rfl⟩ := hx
    rw [← hw]; exact key A hA n b y hy

/-- A product whose weight would be negative vanishes. -/
theorem prod_eq_zero_of_mem_W (hS : S.WF) {a b : ℤ} {x y : M} (hx : x ∈ R.W a) (hy : y ∈ R.W b) {n : ℤ}
    (h : a + b < 2 * (n + 1)) : prod (𝕜 := K) n x y = 0 :=
  R.W_neg (by omega) (R.prod_mem_W hS hx hy n)

end Realization

/-! ### The weight and the parity of a formula -/

omit [Fintype 𝕀] [DecidableEq 𝕀] in
private theorem parOf_cons {pa : 𝕀 → Bool} (φ : ℕ → Ix 𝕀) (x : ℕ) (A : List ℕ) :
    parOf (pa := pa) φ (x :: A) = xor ((φ x).par pa) (parOf (pa := pa) φ A) := rfl

omit [Fintype 𝕀] [DecidableEq 𝕀] in
private theorem parOf_parIns {pa : 𝕀 → Bool} (φ : ℕ → Ix 𝕀) (x : ℕ) (A : List ℕ) :
    parOf (pa := pa) φ (parIns x A) = xor ((φ x).par pa) (parOf (pa := pa) φ A) := by
  induction A with
  | nil => rfl
  | cons y A ih =>
    unfold parIns
    split_ifs with h1 h2
    · rw [h1, parOf_cons]; simp
    · rfl
    · rw [parOf_cons, ih, parOf_cons]
      cases (φ x).par pa <;> cases (φ y).par pa <;> simp

omit [Fintype 𝕀] [DecidableEq 𝕀] in
/-- The list `parAdd A B` is the sum of the parities `A` and `B`. -/
theorem parOf_parAdd {pa : 𝕀 → Bool} (φ : ℕ → Ix 𝕀) (A B : List ℕ) :
    parOf (pa := pa) φ (parAdd A B) = xor (parOf (pa := pa) φ A) (parOf (pa := pa) φ B) := by
  induction A with
  | nil => exact (Bool.false_xor _).symm
  | cons x A ih => rw [parOf_cons, Bool.xor_assoc, ← ih]; exact parOf_parIns φ x _

omit [Fintype 𝕀] [DecidableEq 𝕀] in
private theorem parOf_congr {pa : 𝕀 → Bool} {φ ψ : ℕ → Ix 𝕀} {A : List ℕ} (h : ∀ x ∈ A, φ x = ψ x) :
    parOf (pa := pa) φ A = parOf (pa := pa) ψ A := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    rw [parOf_cons, parOf_cons, h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

namespace Expr

/-- **The weight and the parity of a formula**: if `e.grade? S ctx = some (w, A)`, then the value of `e` has the
conformal weight `w/2`, and its parity is the sum of the parities of the labels in `A`. -/
theorem val_grade (hS : S.WF) : ∀ (e : Expr) {ctx : List (ℕ × ℕ)} {ρ : ℕ → Ix 𝕀}, Fits R.so ctx ρ →
    ∀ {g : ℤ × List ℕ}, e.grade? S ctx = some g → e.val R ρ ∈ R.W g.1 ∧
      proj (𝕜 := K) (toPar (parOf (pa := R.pa) ρ g.2)) (e.val R ρ) = e.val R ρ
  | vac, _, _, _, g, h => by
    rw [grade?, Option.some.injEq] at h
    subst h
    exact ⟨R.vac_mem_W, proj_vac⟩
  | gen t l r, ctx, ρ, hρ, g, h => by
    rw [grade?] at h
    split_ifs at h with h1
    obtain rfl := Option.some.inj h
    have hg := R.good_of_okOp (lab := []) ⟨List.nodup_nil, by simp⟩ (mem_Env.mpr ⟨by simp, fun _ _ => rfl⟩) hρ h1
    constructor
    · have h2 := R.lv_mem hS (L := ⟨t, -1, ρ l, ρ r⟩) hg R.vac_mem_W
      have e1 : R.lv ⟨t, -1, ρ l, ρ r⟩ (VertexSuperAlgebra.vac (𝕜 := K)) = R.g t (ρ l) (ρ r) := prod_vac_neg_one _
      have e2 : (0 : ℤ) + Realization.lwt S (⟨t, -1, ρ l, ρ r⟩ : Realization.Letter 𝕀) = S.hw t := by
        unfold Realization.lwt; ring
      rwa [e1, e2] at h2
    · rw [parOf_parAdd, Realization.parOf_parl hρ.1 hρ.2.1, show parOf (pa := R.pa) ρ [] = false from rfl,
        Bool.xor_false]
      exact R.parity t _ _ hg.1 hg.2
  | der e, ctx, ρ, hρ, g, h => by
    rw [grade?] at h
    split at h
    · rename_i a A ha
      obtain rfl := Option.some.inj h
      obtain ⟨h1, h2⟩ := val_grade hS e hρ ha
      refine ⟨?_, isHomog_T h2⟩
      have h3 := R.prod_mem_W hS h1 R.vac_mem_W (-2)
      have e3 : a + 0 - 2 * (-2 + 1) = a + 2 := by ring
      rwa [prod_neg_two_vac, e3] at h3
    · cases h
  | mul n e f, ctx, ρ, hρ, g, h => by
    rw [grade?] at h
    split at h
    · rename_i a A b B ha hb
      obtain rfl := Option.some.inj h
      obtain ⟨h1, h2⟩ := val_grade hS e hρ ha
      obtain ⟨h3, h4⟩ := val_grade hS f hρ hb
      refine ⟨R.prod_mem_W hS h1 h3 n, ?_⟩
      rw [parOf_parAdd, toPar_xor]
      exact isHomog_prod n h2 h4
    · cases h
  | scale _ e, _, _, hρ, _, h =>
    ⟨Submodule.smul_mem _ _ (val_grade hS e hρ h).1, (map_smul _ _ _).trans (congrArg _ (val_grade hS e hρ h).2)⟩
  | sign _ e, _, _, hρ, _, h =>
    ⟨Submodule.smul_mem _ _ (val_grade hS e hρ h).1, (map_smul _ _ _).trans (congrArg _ (val_grade hS e hρ h).2)⟩
  | delta _ e, _, _, hρ, _, h =>
    ⟨Submodule.smul_mem _ _ (val_grade hS e hρ h).1, (map_smul _ _ _).trans (congrArg _ (val_grade hS e hρ h).2)⟩
  | add e f, ctx, ρ, hρ, g, h => by
    rw [grade?] at h
    split at h
    · rename_i g₁ g₂ h₁ h₂
      split_ifs at h with h3
      obtain rfl := Option.some.inj h
      subst h3
      obtain ⟨h4, h5⟩ := val_grade hS e hρ h₁
      obtain ⟨h6, h7⟩ := val_grade hS f hρ h₂
      exact ⟨Submodule.add_mem _ h4 h6, (map_add _ _ _).trans (congrArg₂ _ h5 h7)⟩
    · cases h
  | sum x s e, ctx, ρ, hρ, g, h => by
    rw [grade?] at h
    split_ifs at h with h1
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h1
    split at h
    · rename_i g' hg'
      split_ifs at h with h2
      obtain rfl := Option.some.inj h
      have key := fun i (hi : i ∈ Finset.univ.filter fun i => R.so i = s) =>
        val_grade hS e (hρ.update h1.1 h1.2 (Finset.mem_filter.mp hi).2) hg'
      refine ⟨Submodule.sum_mem _ fun i hi => (key i hi).1, (map_sum _ _ _).trans (Finset.sum_congr rfl fun i hi => ?_)⟩
      rw [← parOf_congr (φ := Function.update ρ x (.idx i)) fun y hy =>
        Function.update_of_ne (fun e : y = x => h2 (e ▸ hy)) _ _]
      exact (key i hi).2
    · cases h

/-- **Regular products**: if `S` satisfies `Sig.WF` and the test `isRegular` is true, all `e₍ₙ₎f`, `n ≥ 0`, vanish. -/
theorem prod_eq_zero (hS : S.WF) {ctx : List (ℕ × ℕ)} {ρ : ℕ → Ix 𝕀} (hρ : Fits R.so ctx ρ) {e f : Expr}
    (h : isRegular S ctx e f = true) (n : ℕ) : prod (𝕜 := K) (n : ℤ) (e.val R ρ) (f.val R ρ) = 0 := by
  unfold isRegular at h
  split at h
  · rename_i a _ b _ ha hb
    by_cases hn : n < ((a + b) / 2).toNat
    · exact val_eq_zero R hS hρ (List.all_eq_true.mp h n (List.mem_range.mpr hn))
    · exact R.prod_eq_zero_of_mem_W hS (val_grade R hS e hρ ha).1 (val_grade R hS f hρ hb).1 (by omega)
  · cases h

end Expr

end VertexAlgebraTools.IndexCalculus
