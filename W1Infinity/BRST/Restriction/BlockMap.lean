module

public import W1Infinity.BRST.Calculus.Images
public import W1Infinity.BRST.Restriction.FreeFields

/-!
# The free field realization for two blocks

Let the set of indices be the union of two blocks `I₁` and `I₂`. The currents of `𝔤𝔩(I₁ ⊕ I₂)` of the level `Ψ` and
the pairs `y_a`, `x_a` can be expressed by the free fields of `W1Infinity.BRST.Restriction.FreeFields`, that is, by
free pairs `a_ib`, `s_bi` with `i ∈ I₂`, `b ∈ I₁` and by the currents and pairs of the two blocks. This is a free
field realization of Wakimoto type for the parabolic subalgebra of `𝔤𝔩(I₁ ⊕ I₂)` with the Levi subalgebra
`𝔤𝔩(I₁) ⊕ 𝔤𝔩(I₂)`. The formulas are chosen such that the total current `D_ib = A_ib + y_i x_b` is mapped to
`(-1)^{|i|} a_ib`.

* `blockImage` are the images of the currents and pairs.
* `blockImage_hasOPE`: they have the operator products of the currents and pairs with indices in `I₁ ⊕ I₂`.

*Proof.* The type of a current `A_ab` in the calculus for operator products depends on the blocks of `a` and `b`,
because the images for different blocks have different formulas. `splitSig` is the signature with these types, and
`image` are the formulas for the images. The calculus compares the operator products of the formulas with the entries
of `splitSig` (`image_ok`, see `Realization.ofImages`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Restriction

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE Calc Calc.Poly MatterFields

/-! ### Currents and pairs with indices in two blocks -/

/-- The type of a current with indices of the sorts `s`, `s'`. -/
def currTy (s s' : ℕ) : ℕ := if s = 1 then (if s' = 1 then 3 else 2) else if s' = 1 then 1 else 4

/-- The signature of currents and pairs with indices in `I₁ ⊕ I₂`. With `b, c ∈ I₁` and `i, j ∈ I₂` the types are
`1 = A_ib`, `2 = A_bi`, `3 = A_bc`, `4 = A_ij`, `5 = y_b`, `6 = x_b`, `7 = y_i`, `8 = x_i`. -/
def splitSig : Sig where
  ls := freeSig.ls
  rs := freeSig.rs
  od _ := false
  hw t := if t ≤ 4 then 2 else 1
  ope0 t u :=
    if (1 ≤ t ∧ t ≤ 4) ∧ 1 ≤ u ∧ u ≤ 4 then glPole currTy (freeSig.ls t) (freeSig.rs t) (freeSig.ls u) (freeSig.rs u)
    else if t = 6 ∧ u = 5 then xyPole 0 1 else if t = 5 ∧ u = 6 then yxPole 0 1
    else if t = 8 ∧ u = 7 then xyPole 0 2 else if t = 7 ∧ u = 8 then yxPole 0 2 else []
  ope1 t u :=
    if (1 ≤ t ∧ t ≤ 4) ∧ 1 ≤ u ∧ u ≤ 4 then
      glForm (pΨ - pd - pd') (freeSig.ls t) (freeSig.rs t) (freeSig.ls u) (freeSig.rs u)
    else []
  dv := freeSig.dv

/-- The operator products in `splitSig` respect the sorts of the labels and the conformal weights. -/
theorem splitSig_wf : splitSig.WF :=
  Sig.WF.of_types [1, 2, 3, 4, 5, 6, 7, 8] (fun t u h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    constructor <;> simp only [splitSig] <;> split_ifs <;> first | rfl | omega) rfl

section Split

variable {I I₁ I₂ : Type*}

/-- The names of the currents and pairs with indices in `I`, where `e : I ≃ I₁ ⊕ I₂` is a decomposition of `I` in two
blocks. -/
def splitLab (e : I ≃ I₁ ⊕ I₂) : (I × I) ⊕ (I ⊕ I) → Name (I₁ ⊕ I₂) :=
  Sum.elim (fun x => (currTy (blockSort (e x.1)) (blockSort (e x.2)), .idx (e x.1), .idx (e x.2)))
    (Sum.elim (fun a => (if blockSort (e a) = 1 then 6 else 8, .none, .idx (e a)))
      fun a => (if blockSort (e a) = 1 then 5 else 7, .idx (e a), .none))

/-- Every admissible name in `splitSig` is the name of a current or of a field of the pairs. -/
theorem exists_splitLab (e : I ≃ I₁ ⊕ I₂) {t : ℕ} {a b : Ix (I₁ ⊕ I₂)} (ha : GoodIx blockSort (splitSig.ls t) a)
    (hb : GoodIx blockSort (splitSig.rs t) b) : ∃ x, splitLab e x = (t, a, b) := by
  obtain ⟨x, hx⟩ := exists_freeLab ha hb
  simp only [← hx]
  rcases x with (⟨i, b⟩ | ⟨i, b⟩) | (⟨b, c⟩ | b | b) | (⟨i, j⟩ | i | i)
  exacts [⟨.inl (e.symm (.inr i), e.symm (.inl b)), by simp [splitLab, freeLab, blockSort, currTy]⟩,
    ⟨.inl (e.symm (.inl b), e.symm (.inr i)), by simp [splitLab, freeLab, blockSort, currTy]⟩,
    ⟨.inl (e.symm (.inl b), e.symm (.inl c)), by simp [splitLab, freeLab, blockLab, matterLab, blockSort, currTy]⟩,
    ⟨.inr (.inl (e.symm (.inl b))), by simp [splitLab, freeLab, blockLab, matterLab, blockSort]⟩,
    ⟨.inr (.inr (e.symm (.inl b))), by simp [splitLab, freeLab, blockLab, matterLab, blockSort]⟩,
    ⟨.inl (e.symm (.inr i), e.symm (.inr j)), by simp [splitLab, freeLab, blockLab, matterLab, blockSort, currTy]⟩,
    ⟨.inr (.inl (e.symm (.inr i))), by simp [splitLab, freeLab, blockLab, matterLab, blockSort]⟩,
    ⟨.inr (.inr (e.symm (.inr i))), by simp [splitLab, freeLab, blockLab, matterLab, blockSort]⟩]

variable {K : Type*} [CommRing K] [Fintype I] [Fintype I₁] [Fintype I₂]

/-- The superdimension is additive. -/
theorem sdim_sum {p : I → Parity} {p₁ : I₁ → Parity} {p₂ : I₂ → Parity} (e : I ≃ I₁ ⊕ I₂)
    (hp : ∀ a, p a = Sum.elim p₁ p₂ (e a)) : sdim K p = sdim K p₁ + sdim K p₂ := by
  rw [sdim, ← e.symm.sum_comp, Fintype.sum_sum_type]
  simp [sdim, hp]

variable [DecidableEq I] [DecidableEq I₁] [DecidableEq I₂]

/-- **The signature `splitSig` describes the operator products of currents and pairs** with indices in `I`. -/
theorem models_split (e : I ≃ I₁ ⊕ I₂) {p : I → Parity} {p₁ : I₁ → Parity} {p₂ : I₂ → Parity} (Ψ : K)
    (hp : ∀ a, p a = Sum.elim p₁ p₂ (e a)) :
    Models splitSig (matterOPE p Ψ) blockSort (pab (Sum.elim p₁ p₂)) (blockVal p₁ p₂ Ψ) (splitLab e) := by
  have hpa : ∀ a, p a = toPar (pab (Sum.elim p₁ p₂) (e a)) := fun a => (hp a).trans (elim_eq_toPar p₁ p₂ _)
  have he : Function.Injective fun a => Ix.idx (e a) := fun _ _ h => e.injective (Ix.idx.inj h)
  have hs : ∀ a, blockSort (e a) = 0 → Ix.idx (e a) = .none := fun a h => by
    generalize e a = x at h
    rcases x with x | x <;> cases h
  refine (models_gl he hpa (s := fun a => blockSort (e a)) hs (ty := currTy) (κ := pΨ - pd - pd') ?_ (fun a b c d => ?_)
    (fun a b c d => ?_) fun _ _ => rfl).sum
    (models_pair (l := fun _ => .none) (r := fun a => .idx (e a)) (fun _ _ _ h => he h)
      (fun a => (hpa a).trans (congrArg toPar (Bool.false_xor _).symm)) (s₁ := fun _ => 0) (fun _ _ => rfl) hs
      (tx := fun a => if blockSort (e a) = 1 then 6 else 8) (ty := fun a => if blockSort (e a) = 1 then 5 else 7)
      (fun a b => ?_) (fun a b => ?_) (fun a b => ?_) (fun a b => ?_) fun _ => ⟨rfl, rfl⟩) ?_
  · rw [sdim_sum e hp, ev_hSub, ev_hSub, ev_pΨ, ev_pd, ev_pd', sub_sub]
  · rcases e a with a | a <;> rcases e b with b | b <;> rcases e c with c | c <;> rcases e d with d | d <;> rfl
  · rcases e a with a | a <;> rcases e b with b | b <;> rcases e c with c | c <;> rcases e d with d | d <;> rfl
  · rcases e a with a | a <;> rcases e b with b | b <;> rfl
  · rcases e a with a | a <;> rcases e b with b | b <;> rfl
  · rcases e a with a | a <;> rcases e b with b | b <;> exact ⟨rfl, rfl⟩
  · rcases e a with a | a <;> rcases e b with b | b <;> simp [splitSig, blockSort]
  · rintro ⟨a, b⟩ (c | c) <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;>
      rcases e a with a | a <;> rcases e b with b | b <;> rcases e c with c | c <;> exact ⟨rfl, rfl, rfl, rfl⟩

end Split

/-! ### The formulas for the images -/

section Formulas

local infixr:75 " ⊙ " => Expr.mul (-1)
local infixr:73 " ± " => Expr.sign
local notation "a" => Expr.gen 1
local notation "s" => Expr.gen 2
local notation "A₁" => Expr.gen 3
local notation "A₂" => Expr.gen 4
local notation "y₁" => fun l => Expr.gen 5 l 0
local notation "x₁" => fun l => Expr.gen 6 0 l
local notation "y₂" => fun l => Expr.gen 7 l 0
local notation "x₂" => fun l => Expr.gen 8 0 l

/-- The formula for the image of the field with the name `(t, l, r)` in `splitSig`. The bound labels are `20`, `21`. -/
def image (t l r : ℕ) : Expr := match t with
  | 1 => [(l, l)] ± a l r - y₂ l ⊙ x₁ r
  | 2 =>
    .sum 20 2 ([(20, 20)] ± s l 20 ⊙ A₂ 20 r) - .sum 20 1 ([(20, 20)] ± A₁ l 20 ⊙ s 20 r) -
      .sum 20 2 (.sum 21 1 ([(21, 21)] ± s l 20 ⊙ a 20 21 ⊙ s 21 r)) +
      .sum 20 2 (.sum 21 1 ([(20, 20), (21, 21)] ± s l 20 ⊙ y₂ 20 ⊙ x₁ 21 ⊙ s 21 r)) +
      (pΨ - pd - pd') • .der (s l r)
  | 3 => A₁ l r + .sum 20 2 (s l 20 ⊙ a 20 r) - .sum 20 2 ([(20, 20)] ± s l 20 ⊙ y₂ 20 ⊙ x₁ r)
  | 4 => A₂ l r - .sum 20 1 ([(l, l), (20, 20)] ± a l 20 ⊙ s 20 r) + .sum 20 1 ([(20, 20)] ± y₂ l ⊙ x₁ 20 ⊙ s 20 r)
  | 5 => y₁ l + .sum 20 2 ([(20, 20)] ± s l 20 ⊙ y₂ 20)
  | 6 => x₁ r
  | 7 => y₂ l
  | _ => x₂ r - .sum 20 1 ([(20, 20)] ± x₁ 20 ⊙ s 20 r)

/-! The next theorems are computations: the images have the operator products that are listed in `splitSig`. -/

private theorem image_ok₁ : ∀ u ∈ [1, 2, 3, 4, 5, 6, 7, 8], imageOK freeSig splitSig image 1 u = true := by
  decide +kernel

private theorem image_ok₂ : ∀ u ∈ [1, 2, 3, 4, 5, 6, 7, 8], imageOK freeSig splitSig image 2 u = true := by
  decide +kernel

private theorem image_ok₃ : ∀ u ∈ [1, 2, 3, 4, 5, 6, 7, 8], imageOK freeSig splitSig image 3 u = true := by
  decide +kernel

private theorem image_ok₄ : ∀ u ∈ [1, 2, 3, 4, 5, 6, 7, 8], imageOK freeSig splitSig image 4 u = true := by
  decide +kernel

private theorem image_ok₅ : ∀ t ∈ [5, 6, 7, 8], ∀ u ∈ [1, 2, 3, 4, 5, 6, 7, 8],
    imageOK freeSig splitSig image t u = true := by
  decide +kernel

private theorem image_ok : ∀ t ∈ [1, 2, 3, 4, 5, 6, 7, 8], ∀ u ∈ [1, 2, 3, 4, 5, 6, 7, 8],
    imageOK freeSig splitSig image t u = true := by
  intro t ht
  obtain rfl | rfl | rfl | rfl | ht : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t ∈ [5, 6, 7, 8] := by simpa using ht
  exacts [image_ok₁, image_ok₂, image_ok₃, image_ok₄, image_ok₅ t ht]

end Formulas

/-! ### The images -/

section Images

variable {K : Type*} [CommRing K] [Algebra ℚ K] {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {B : Type*} [AddCommGroup B]
  [Module K B] [VertexSuperAlgebra K B] (p₁ : I₁ → Parity) (p₂ : I₂ → Parity) (Ψ : K)

local infixr:75 " ⊙ " => prod (𝕜 := K) (V := B) (-1)

/-- **The images of the currents and pairs**, as functions of their names in `splitSig`. With
`ā_ib = (-1)^{|i|} a_ib - y²_i x¹_b` they are

    A_ib ↦ ā_ib,   A_bc ↦ A¹_bc + ∑_i (-1)^{|i|} s_bi ā_ic,   A_ij ↦ A²_ij - ∑_b (-1)^{|b|} ā_ib s_bj,
    A_bi ↦ ∑_j (-1)^{|j|} s_bj A²_ji - ∑_c (-1)^{|c|} A¹_bc s_ci - ∑_{j,c} (-1)^{|j|+|c|} s_bj ā_jc s_ci
             + (Ψ - d₁ - d₂) ∂s_bi,
    y_b ↦ y¹_b + ∑_i (-1)^{|i|} s_bi y²_i,   y_i ↦ y²_i,   x_b ↦ x¹_b,   x_i ↦ x²_i - ∑_b (-1)^{|b|} x¹_b s_bi. -/
def blockImage (φ : FreeGen I₁ I₂ → B) : ℕ → Ix (I₁ ⊕ I₂) → Ix (I₁ ⊕ I₂) → B :=
  let a := fun (i : I₂) (b : I₁) => φ (.inl (.inl (i, b)))
  let s := fun (b : I₁) (i : I₂) => φ (.inl (.inr (i, b)))
  let A₁ := fun b c : I₁ => φ (.inr (.inl (.inl (b, c))))
  let y₁ := fun b : I₁ => φ (.inr (.inl (.inr (.inr b))))
  let x₁ := fun b : I₁ => φ (.inr (.inl (.inr (.inl b))))
  let A₂ := fun i j : I₂ => φ (.inr (.inr (.inl (i, j))))
  let y₂ := fun i : I₂ => φ (.inr (.inr (.inr (.inr i))))
  let x₂ := fun i : I₂ => φ (.inr (.inr (.inr (.inl i))))
  fun
  | 1, .idx (.inr i), .idx (.inl b) => sg K p₂ i i • a i b - y₂ i ⊙ x₁ b
  | 2, .idx (.inl b), .idx (.inr i) =>
    ∑ j, sg K p₂ j j • s b j ⊙ A₂ j i - ∑ c, sg K p₁ c c • A₁ b c ⊙ s c i -
      ∑ j, ∑ c, sg K p₁ c c • s b j ⊙ a j c ⊙ s c i +
      ∑ j, ∑ c, (sg K p₂ j j * sg K p₁ c c) • s b j ⊙ y₂ j ⊙ x₁ c ⊙ s c i +
      (Ψ - sdim K p₁ - sdim K p₂) • T (𝕜 := K) (s b i)
  | 3, .idx (.inl b), .idx (.inl c) => A₁ b c + ∑ i, s b i ⊙ a i c - ∑ i, sg K p₂ i i • s b i ⊙ y₂ i ⊙ x₁ c
  | 4, .idx (.inr i), .idx (.inr j) =>
    A₂ i j - ∑ b, (sg K p₂ i i * sg K p₁ b b) • a i b ⊙ s b j + ∑ b, sg K p₁ b b • y₂ i ⊙ x₁ b ⊙ s b j
  | 5, .idx (.inl b), _ => y₁ b + ∑ i, sg K p₂ i i • s b i ⊙ y₂ i
  | 6, _, .idx (.inl b) => x₁ b
  | 7, .idx (.inr i), _ => y₂ i
  | 8, _, .idx (.inr i) => x₂ i - ∑ b, sg K p₁ b b • x₁ b ⊙ s b i
  | _, _, _ => 0

variable [DecidableEq I₁] [DecidableEq I₂] {p₁ p₂ Ψ} {φ : FreeGen I₁ I₂ → B} (h : HasOPE (freeOPE p₁ p₂ Ψ) φ)

include h

private theorem val_image (ρ : ℕ → Ix (I₁ ⊕ I₂)) (t l r : ℕ) (h0 : ρ 0 = .none) (h1 : l < 20) (h2 : r < 20)
    (hl : GoodIx blockSort (splitSig.ls t) (ρ l)) (hr : GoodIx blockSort (splitSig.rs t) (ρ r)) :
    (image t l r).val (freeReal h) ρ = blockImage p₁ p₂ Ψ φ t (ρ l) (ρ r) := by
  have e1 : ∀ F : I₁ ⊕ I₂ → B, ∑ i with (freeReal h).so i = 1, F i = ∑ b, F (.inl b) := fun F => by
    change ∑ i with blockSort i = 1, F i = _
    rw [Finset.sum_filter, Fintype.sum_sum_type]
    simp [blockSort]
  have e2 : ∀ F : I₁ ⊕ I₂ → B, ∑ i with (freeReal h).so i = 2, F i = ∑ i, F (.inr i) := fun F => by
    change ∑ i with blockSort i = 2, F i = _
    rw [Finset.sum_filter, Fintype.sum_sum_type]
    simp [blockSort]
  have e3 : (freeReal h).val = blockVal p₁ p₂ Ψ := rfl
  have e4 : (freeReal h).pa = pab (Sum.elim p₁ p₂) := rfl
  have e5 : (freeReal h).g = freeField φ := rfl
  have s1 : ∀ a b, sg K (Sum.elim p₁ p₂) (.inl a) (.inl b) = sg K p₁ a b := fun _ _ => rfl
  have s2 : ∀ a b, sg K (Sum.elim p₁ p₂) (.inr a) (.inr b) = sg K p₂ a b := fun _ _ => rfl
  have hl0 : (l = 20) = False := eq_false (by omega)
  have hl1 : (l = 21) = False := eq_false (by omega)
  have hr0 : (r = 20) = False := eq_false (by omega)
  have hr1 : (r = 21) = False := eq_false (by omega)
  match t with
  | 0 => exact (not_goodIx_three hl).elim
  | 1 =>
    obtain ⟨⟨i, hi⟩, ⟨b, hb⟩⟩ := And.intro (goodIx_two hl) (goodIx_one hr)
    eval_formula [image, blockImage, e4, e5, s2, h0, hi, hb, freeField, blockField]
  | 2 =>
    obtain ⟨⟨b, hb⟩, ⟨i, hi⟩⟩ := And.intro (goodIx_one hl) (goodIx_two hr)
    eval_formula [image, blockImage, e1, e2, e3, e4, e5, s1, s2, h0, hl0, hl1, hr0, hr1, hi, hb, freeField, blockField]
  | 3 =>
    obtain ⟨⟨b, hb⟩, ⟨c, hc⟩⟩ := And.intro (goodIx_one hl) (goodIx_one hr)
    eval_formula [image, blockImage, e2, e4, e5, s2, h0, hl0, hr0, hc, hb, freeField, blockField]
  | 4 =>
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := And.intro (goodIx_two hl) (goodIx_two hr)
    eval_formula [image, blockImage, e1, e4, e5, s1, s2, h0, hl0, hr0, hi, hj, freeField, blockField]
  | 5 =>
    obtain ⟨b, hb⟩ := goodIx_one hl
    eval_formula [image, blockImage, e2, e4, e5, s2, h0, hl0, hb, freeField, blockField]
  | 6 =>
    obtain ⟨b, hb⟩ := goodIx_one hr
    eval_formula [image, blockImage, e5, h0, hb, freeField, blockField]
  | 7 =>
    obtain ⟨i, hi⟩ := goodIx_two hl
    eval_formula [image, blockImage, e5, h0, hi, freeField, blockField]
  | 8 =>
    obtain ⟨i, hi⟩ := goodIx_two hr
    eval_formula [image, blockImage, e1, e4, e5, s1, h0, hr0, hi, freeField, blockField]
  | n + 9 => exact (not_goodIx_three hl).elim

/-- **The free field realization for two blocks.** Let `e : I ≃ I₁ ⊕ I₂` be a decomposition of the set of indices in two
blocks. The images `blockImage` have the operator products of the currents and pairs with indices in `I`. -/
theorem blockImage_hasOPE {I : Type*} [Fintype I] [DecidableEq I] (e : I ≃ I₁ ⊕ I₂) {p : I → Parity}
    (hp : ∀ a, p a = Sum.elim p₁ p₂ (e a)) : HasOPE (matterOPE p Ψ) fun x =>
      blockImage p₁ p₂ Ψ φ (splitLab e x).1 (splitLab e x).2.1 (splitLab e x).2.2 := by
  refine Models.hasOPE ((freeReal h).ofImages (S' := splitSig) (im := image) (T := [1, 2, 3, 4, 5, 6, 7, 8])
    (g := blockImage p₁ p₂ Ψ φ) freeSig_wf splitSig_wf (fun t a b ha _ => ?_) (val_image h) image_ok rfl)
    (models_split e Ψ hp) fun x => ?_
  · match t with
    | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => decide
    | 0 | n + 9 => exact (not_goodIx_three ha).elim
  · rcases x with ⟨a, b⟩ | a | a <;> dsimp only [splitLab, Sum.elim_inl, Sum.elim_inr]
    · rcases h1 : e a with a | a <;> rcases h2 : e b with b | b <;> exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩
    · rcases h1 : e a with a | a <;> exact ⟨rfl, ⟨_, rfl, rfl⟩⟩
    · rcases h1 : e a with a | a <;> exact ⟨⟨_, rfl, rfl⟩, rfl⟩

end Images

end W1Infinity.BRST.Restriction
