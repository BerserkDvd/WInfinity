module

public import VertexAlgebraTools.IndexCalculus.Expressions
public import VertexAlgebraTools.IndexCalculus.Linear

/-!
# The calculus for operator products: the test whether a formula vanishes

Let `e` be a formula for a composite field (`Expr`). This file contains a test which shows by a computation that the
value of `e` is zero, in every realization of the signature, if the signature respects weights and sorts (`Sig.WF`).

* `Expr.nf` writes a formula as a sum of terms in the sense of `VertexAlgebraTools.IndexCalculus.Algorithm`. It follows
  the formula from the inside to the outside and writes every product as a sum of words in creation operators.
  `Expr.normal` also brings the whole sum to its normal form. `Expr.nf_sound`, `Expr.normal_sound`: the value does not
  change.
* `Expr.isZero S ctx e` is the test, where `S` is the signature and `ctx` lists the free labels with their sorts.
  `Expr.val_eq_zero`: if the result is `true`, the value of the formula is zero. One proves this hypothesis by
  `decide +kernel`, that is, the kernel of Lean carries out the computation.

The test does not check the condition `Sig.WF`. The result `false` has no meaning: it also occurs if another technical
condition of the calculus is not satisfied, or if the bound for the number of steps is not sufficient.
-/

@[expose] public section

namespace VertexAlgebraTools.IndexCalculus

open VertexSuperAlgebra

namespace Expr

/-! ### The algorithm -/

/-- Multiply a sum of terms by a sign. -/
def signL (q : List (ℕ × ℕ)) (L : List Term) : List Term := L.map fun t => { t with sg := q ++ t.sg }

/-- Multiply a sum of terms by a product of deltas. -/
def deltaL (q : List (ℕ × ℕ)) (L : List Term) : List Term := L.map fun t => { t with dl := q ++ t.dl }

/-- The test whether the labels in a list of pairs are not bound in a sum of terms. -/
def freeOK (q : List (ℕ × ℕ)) (L : List Term) : Bool := L.all fun t => q.all fun y => !isBound t y.1 && !isBound t y.2

/-- Is every operator in the sum of terms a creation operator? -/
def allNeg (L : List Term) : Bool := L.all fun t => t.ops.all fun o => decide (o.md < 0)

/-- A number that is computed from a word. It is used to compare words: if the numbers are different, the words are
different. -/
def wordCode (w : List Op) : ℕ :=
  w.foldl (fun k o => Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul k 64) o.ty) 64)
    (match o.md with | .ofNat m => m | .negSucc m => m)) 4096) o.l) 4096) o.r) 1

/-- Add a term in normal form with the number `k` to a list of terms with their numbers. -/
def addCode (k : ℕ) (t : Term) : List (ℕ × Term) → List (ℕ × Term)
  | [] => [(k, t)]
  | (k', u) :: L =>
    match Nat.beq k k' with
    | false => (k', u) :: addCode k t L
    | true =>
      if sameT t u then
        (let c := Poly.add t.cf u.cf; if c = [] then L else (k', { u with cf := c }) :: L)
      else (k', u) :: addCode k t L

/-- Bring the terms of a sum to their normal forms, one after the other, with at most `N` steps for every term, and add
the results to the list `acc`. -/
def normTerms (S : Sig) (N : ℕ) (ctx : List (ℕ × ℕ)) : List Term → List (ℕ × Term) → Option (List (ℕ × Term))
  | [], acc => some acc
  | t :: ts, acc =>
    match norm S ctx N [t] [] with
    | (L, []) => normTerms S N ctx ts (L.foldl (fun a u => addCode (wordCode u.ops) u a) acc)
    | _ => none

/-- **A formula as a sum of terms.** `ctx` lists the free labels with their sorts. The result is `none` if one of the
tests of the calculus fails or if `N` steps are not sufficient for the normal form of a term. -/
def nf (S : Sig) (N : ℕ) : List (ℕ × ℕ) → Expr → Option (List Term)
  | _, vac => some [⟨[(1, [])], [], [], [], []⟩]
  | _, gen t l r => some [⟨[(1, [])], [], [], [], [⟨t, -1, l, r⟩]⟩]
  | ctx, der e =>
    match e.nf S N ctx with
    | some [t] => some (dT [t])
    | some L =>
      match normTerms S N ctx (dT L) [] with
      | some X => some (X.map Prod.snd)
      | none => none
    | none => none
  | ctx, mul n e f =>
    match e.nf S N ctx, f.nf S N ctx with
    | some X, some Y =>
      if prodOK S ctx X Y then
        (if allNeg (prodT S n X Y) then some (prodT S n X Y)
        else match normTerms S N ctx (prodT S n X Y) [] with
          | some L => some (L.map Prod.snd)
          | none => none)
      else none
    | _, _ => none
  | ctx, scale c e =>
    match e.nf S N ctx with
    | some L => some (scaleT c L)
    | none => none
  | ctx, sign q e =>
    match e.nf S N ctx with
    | some L => if freeOK q L then some (signL q L) else none
    | none => none
  | ctx, delta q e =>
    match e.nf S N ctx with
    | some L => if freeOK q L then some (deltaL q L) else none
    | none => none
  | ctx, add e f =>
    match e.nf S N ctx, f.nf S N ctx with
    | some X, some Y => some (X ++ Y)
    | _, _ => none
  | ctx, sum x s e =>
    if (2 ≤ x : Bool) && ctx.all fun y => decide (y.1 ≠ x) then
      match e.nf S N ((x, s) :: ctx) with
      | some L => if bindOK x [] L then some (bindT x s [] L) else none
      | none => none
    else none

/-- **The normal form of a formula**, or `none` if one of the tests of the calculus fails. The computation uses at most
10,000 elementary steps for every product and every term. -/
def normal (S : Sig) (ctx : List (ℕ × ℕ)) (e : Expr) : Option (List Term) :=
  match e.nf S 10000 ctx with
  | some L =>
    match normTerms S 10000 ctx L [] with
    | some X => some (X.map Prod.snd)
    | none => none
  | none => none

/-- The test whether the normal form of a formula is the empty sum. If the result is `true`, the value of the formula is
zero, provided that the signature respects weights and sorts (`Sig.WF`), see `Expr.val_eq_zero`. -/
def isZero (S : Sig) (ctx : List (ℕ × ℕ)) (e : Expr) : Bool :=
  match e.normal S ctx with
  | some [] => true
  | _ => false

end Expr

variable {K M 𝕀 : Type*} [CommRing K] [Algebra ℚ K] [AddCommGroup M] [Module K M] [VertexSuperAlgebra K M]
  [Fintype 𝕀] [DecidableEq 𝕀] {S : Sig} (R : Realization S K M 𝕀)

/-! ### The algorithm is correct -/

namespace Realization

private theorem env_free {lab : List (ℕ × ℕ)} {ρ φ : ℕ → Ix 𝕀} (hφ : φ ∈ Env R.so lab ρ) {t : Term} (ht : t.lab = lab)
    {q : List (ℕ × ℕ)} (h : (q.all fun y => !isBound t y.1 && !isBound t y.2) = true) :
    ∀ x ∈ q, φ x.1 = ρ x.1 ∧ φ x.2 = ρ x.2 := by
  subst ht
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  have h2 : ∀ l, isBound t l = false → φ l = ρ l := fun l hl => (mem_Env.mp hφ).2 l fun x hx e => by
    rw [isBound_iff.mpr ⟨x, hx, e⟩] at hl; exact absurd hl (by simp)
  exact fun x hx => ⟨h2 _ (h x hx).1, h2 _ (h x hx).2⟩

/-- The multiple by a sign. -/
private theorem tvs_signL (ρ : ℕ → Ix 𝕀) {q : List (ℕ × ℕ)} {L : List Term} (h : Expr.freeOK q L = true) :
    R.tvs ρ (Expr.signL q L) = signValue R.pa K ρ q • R.tvs ρ L := by
  unfold Expr.freeOK at h
  rw [List.all_eq_true] at h
  induction L with
  | nil => simp [Expr.signL]
  | cons t L ih =>
    have e : Expr.signL q (t :: L) = { t with sg := q ++ t.sg } :: Expr.signL q L := rfl
    rw [e, tvs_cons, tvs_cons, ih fun u hu => h u (List.mem_cons_of_mem _ hu), smul_add]
    congr 1
    unfold tv
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun φ hφ => ?_
    unfold tv0
    rw [sgn_append, sgn_congr (R.env_free hφ rfl (h t List.mem_cons_self)), smul_smul]
    congr 1; ring

/-- The multiple by a product of deltas. -/
private theorem tvs_deltaL (ρ : ℕ → Ix 𝕀) {q : List (ℕ × ℕ)} {L : List Term} (h : Expr.freeOK q L = true) :
    R.tvs ρ (Expr.deltaL q L) = dlt K ρ q • R.tvs ρ L := by
  unfold Expr.freeOK at h
  rw [List.all_eq_true] at h
  induction L with
  | nil => simp [Expr.deltaL]
  | cons t L ih =>
    have e : Expr.deltaL q (t :: L) = { t with dl := q ++ t.dl } :: Expr.deltaL q L := rfl
    rw [e, tvs_cons, tvs_cons, ih fun u hu => h u (List.mem_cons_of_mem _ hu), smul_add]
    congr 1
    unfold tv
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun φ hφ => ?_
    unfold tv0
    rw [dlt_append, dlt_congr (R.env_free hφ rfl (h t List.mem_cons_self)), smul_smul]
    congr 1; ring

private theorem addCode_sound (ρ : ℕ → Ix 𝕀) (k : ℕ) (t : Term) (L : List (ℕ × Term)) :
    R.tvs ρ ((Expr.addCode k t L).map Prod.snd) = R.tv ρ t + R.tvs ρ (L.map Prod.snd) := by
  induction L with
  | nil => simp [Expr.addCode]
  | cons x L ih =>
    obtain ⟨k', u⟩ := x
    have h := R.addT_sound ρ t [u]
    unfold Expr.addCode
    split
    · rw [List.map_cons, tvs_cons, ih, List.map_cons, tvs_cons]; abel
    · split_ifs with h1
      · unfold addT at h
        rw [ite_eq_left h1, tvs_cons, tvs_nil, add_zero] at h
        rw [List.map_cons, tvs_cons, ← add_assoc, ← h]
        dsimp only
        split_ifs with h2
        · rw [tvs_nil, zero_add]
        · rw [tvs_cons, tvs_nil, add_zero, List.map_cons, tvs_cons]
      · rw [List.map_cons, tvs_cons, ih, List.map_cons, tvs_cons]; abel

private theorem foldl_addCode_sound (ρ : ℕ → Ix 𝕀) (X : List Term) : ∀ L : List (ℕ × Term),
    R.tvs ρ ((X.foldl (fun a u => Expr.addCode (Expr.wordCode u.ops) u a) L).map Prod.snd) =
      R.tvs ρ X + R.tvs ρ (L.map Prod.snd) := by
  induction X with
  | nil => intro L; simp
  | cons t X ih => intro L; rw [List.foldl_cons, ih, R.addCode_sound, tvs_cons]; abel

/-- `Expr.normTerms` does not change the value. -/
private theorem normTerms_sound {ctx : List (ℕ × ℕ)} {ρ : ℕ → Ix 𝕀} (hρ : Fits R.so ctx ρ) {N : ℕ} {L : List Term} :
    ∀ {acc acc' : List (ℕ × Term)}, Expr.normTerms S N ctx L acc = some acc' →
      R.tvs ρ (acc'.map Prod.snd) = R.tvs ρ L + R.tvs ρ (acc.map Prod.snd) := by
  induction L with
  | nil =>
    intro acc acc' h
    unfold Expr.normTerms at h
    rw [Option.some.inj h, tvs_nil, zero_add]
  | cons t L ih =>
    intro acc acc' h
    have h2 := R.norm_sound hρ N [t] []
    unfold Expr.normTerms at h
    split at h
    · rename_i X e
      rw [e] at h2
      simp only [tvs_nil, add_zero, tvs_cons] at h2
      rw [ih h, R.foldl_addCode_sound, h2, tvs_cons]; abel
    · simp at h

end Realization

namespace Expr

/-- **The algorithm is correct**: `nf` does not change the value of a formula, if the signature satisfies `Sig.WF`. -/
theorem nf_sound (hS : S.WF) {N : ℕ} : ∀ (e : Expr) {ctx : List (ℕ × ℕ)} {ρ : ℕ → Ix 𝕀}, Fits R.so ctx ρ →
    ∀ {L : List Term}, e.nf S N ctx = some L → e.val R ρ = R.tvs ρ L
  | vac, ctx, ρ, hρ, L, h => by
    simp only [nf, Option.some.injEq] at h
    subst h
    rw [Realization.tvs_cons, Realization.tvs_nil, add_zero, R.tv_nil ρ rfl]
    simp [val, Realization.tv0, ev, mon]
  | gen t l r, ctx, ρ, hρ, L, h => by
    simp only [nf, Option.some.injEq] at h
    subst h
    rw [Realization.tvs_cons, Realization.tvs_nil, add_zero, R.tv_nil ρ rfl]
    simp [val, Realization.tv0, Realization.opv, ev, mon, prod_vac_neg_one]
  | der e, ctx, ρ, hρ, L, h => by
    simp only [nf] at h
    split at h
    · rename_i t hX
      simp only [Option.some.injEq] at h
      subst h
      rw [val, nf_sound hS e hρ hX, R.T_tvs]
    · rename_i X _ hX
      split at h
      · rename_i Z hZ
        simp only [Option.some.injEq] at h
        subst h
        rw [val, nf_sound hS e hρ hX, R.T_tvs, R.normTerms_sound hρ hZ]
        simp
      · simp at h
    · simp at h
  | mul n e f, ctx, ρ, hρ, L, h => by
    simp only [nf] at h
    split at h
    · rename_i X Y hX hY
      split_ifs at h with h1 h2
      · simp only [Option.some.injEq] at h
        subst h
        rw [val, nf_sound hS e hρ hX, nf_sound hS f hρ hY, R.prodT_sound hS hρ h1]
      · split at h
        · rename_i Z hZ
          simp only [Option.some.injEq] at h
          subst h
          rw [val, nf_sound hS e hρ hX, nf_sound hS f hρ hY, R.prodT_sound hS hρ h1, R.normTerms_sound hρ hZ]
          simp
        · simp at h
    · simp at h
  | scale c e, ctx, ρ, hρ, L, h => by
    simp only [nf] at h
    split at h
    · rename_i X hX
      simp only [Option.some.injEq] at h
      subst h
      rw [val, nf_sound hS e hρ hX, R.tvs_scaleT]
    · simp at h
  | sign q e, ctx, ρ, hρ, L, h => by
    simp only [nf] at h
    split at h
    · rename_i X hX
      split_ifs at h with h1
      simp only [Option.some.injEq] at h
      subst h
      rw [val, nf_sound hS e hρ hX, R.tvs_signL ρ h1]
    · simp at h
  | delta q e, ctx, ρ, hρ, L, h => by
    simp only [nf] at h
    split at h
    · rename_i X hX
      split_ifs at h with h1
      simp only [Option.some.injEq] at h
      subst h
      rw [val, nf_sound hS e hρ hX, R.tvs_deltaL ρ h1]
    · simp at h
  | add e f, ctx, ρ, hρ, L, h => by
    simp only [nf] at h
    split at h
    · rename_i X Y hX hY
      simp only [Option.some.injEq] at h
      subst h
      rw [val, nf_sound hS e hρ hX, nf_sound hS f hρ hY, R.tvs_append]
    · simp at h
  | sum x s e, ctx, ρ, hρ, L, h => by
    simp only [nf] at h
    split_ifs at h with h0
    split at h
    · rename_i X hX
      split_ifs at h with h1
      simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h0
      rw [val, R.tvs_bindT ρ h1]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [nf_sound hS e (hρ.update h0.1 h0.2 (Finset.mem_filter.mp hi).2) hX, sgn_nil, one_smul]
    · simp at h

variable (hS : S.WF) {e : Expr} {ctx : List (ℕ × ℕ)} {ρ : ℕ → Ix 𝕀} (hρ : Fits R.so ctx ρ)

include hS hρ

/-- **The normal form of a formula has the same value**, if the signature satisfies `Sig.WF`. -/
theorem normal_sound {L : List Term} (h : e.normal S ctx = some L) : e.val R ρ = R.tvs ρ L := by
  unfold normal at h
  split at h
  · rename_i X hX
    split at h
    · rename_i Y hY
      obtain rfl := Option.some.inj h
      have h3 := R.normTerms_sound hρ hY
      rw [List.map_nil, Realization.tvs_nil, add_zero] at h3
      rw [nf_sound R hS e hρ hX, h3]
    · simp at h
  · simp at h

/-- **The test for the vanishing of a formula**, for a signature that satisfies `Sig.WF`. -/
theorem val_eq_zero (h : e.isZero S ctx = true) : e.val R ρ = 0 := by
  unfold isZero at h
  split at h
  · rename_i h1
    rw [normal_sound R hS hρ h1, Realization.tvs_nil]
  · simp at h

end Expr

end VertexAlgebraTools.IndexCalculus
