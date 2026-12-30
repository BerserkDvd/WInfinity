module

public import VertexAlgebraTools.IndexCalculus.Images
public import W1Infinity.BRST.MatterFields
public import W1Infinity.BRST.OneFields

/-!
# Currents of `𝔤𝔩(M+1|L)` formed with free fields

Let `h` be a current of the level `Ψ`, `A_ab` currents of `𝔤𝔩(M|L)` of the level `Ψ`, and `x_a`, `y_a` pairs, which
commute with each other (`FreeFields`). Let `d = M - L`. This file shows that the fields

    F_oo = h - ∑_b y_b x_b,      F_ao = y_a,      F_ab = A_ab + y_a x_b,
    F_oa = h x_a - ∑_b (-1)^{|a||b|} A_ba x_b - ∑_b y_b x_b x_a - (Ψ - d - 1) ∂x_a

(`freeCurrent`) are currents of `𝔤𝔩(M+1|L)` of the level `Ψ` (`freeCurrent_hasOPE`). Here `o` is the additional index,
and the products are normal ordered and nested to the right. This is a free field realization of Wakimoto type: it
belongs to the parabolic subalgebra of `𝔤𝔩(M+1|L)` with the Levi factor `𝔤𝔩(1) + 𝔤𝔩(M|L)`.

*Proof.* The fields `h`, `A_ab`, `y_a`, `x_a` are a realization of the signature `freeSig` (`freeReal`). The fields
`F` are given by formulas of the calculus for operator products (`imageA`, `imageP`, `imageQ`, `imageU`). For each of
the 16 pairs of types of currents the calculus compares the products of two fields with the bracket and the invariant
form of `𝔤𝔩(M+1|L)` (`image_ok`, see `Realization.ofImages`). In the calculus `y_a` has the conformal weight one and
`x_a` the weight zero, so that all fields `F` have the weight one.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.OneCalc

open VertexAlgebraTools VertexSuperAlgebra LinearOPE IndexCalculus W1Infinity.Calc IndexCalculus.Poly MatterFields

/-! ### The free fields -/

/-- **The operator products of the free fields** `h` (type `1`), `A_ab` (type `2`), `y_a` (type `3`) and `x_a` (type
`4`). Types that are not used have indices of the sort `2`, which does not exist. -/
def freeSig : Sig where
  ls t := [2, 0, 1, 1, 0].getD t 2
  rs t := [2, 0, 1, 0, 1].getD t 2
  od _ := false
  hw t := if t = 4 then 0 else 2
  ope0 t u :=
    if t = 2 ∧ u = 2 then glPole (fun _ _ => 2) 1 1 1 1
    else if t = 4 ∧ u = 3 then xyPole 0 1 else if t = 3 ∧ u = 4 then yxPole 0 1 else []
  ope1 t u :=
    if t = 1 ∧ u = 1 then [⟨pΨ, [], [], none⟩] else if t = 2 ∧ u = 2 then glForm (pΨ - pd) 1 1 1 1 else []
  dv s := if s = 1 then pd else []

/-- The operator products in `freeSig` respect the sorts of the labels and the conformal weights. -/
theorem freeSig_wf : freeSig.WF :=
  Sig.WF.of_types [1, 2, 3, 4] (fun t u h => by constructor <;> simp only [freeSig] <;> split_ifs <;> simp_all) rfl

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {W : Type*} [AddCommGroup W]
  [Module K W] [VertexSuperAlgebra K W]

/-- A current `h` of the level `Ψ`, currents `A_ab` of `𝔤𝔩(M|L)` of the level `Ψ`, and pairs `x_a = ψ (inl a)`,
`y_a = ψ (inr a)`, which commute with each other. -/
def FreeFields (p : I → Parity) (Ψ : K) (h : W) (A : I × I → W) (ψ : I ⊕ I → W) : Prop :=
  HasOPE ((heisOPE fun _ : Unit => Ψ).sum (matterOPE p Ψ)) (Sum.elim (fun _ => h) (Sum.elim A ψ))

/-- The free field of the type `t` with the indices `a`, `b`. -/
def freeField (h : W) (A : I × I → W) (ψ : I ⊕ I → W) (t : ℕ) (a b : Ix I) : W :=
  match t, a, b with
  | 1, _, _ => h
  | 2, .idx i, .idx j => A (i, j)
  | 3, .idx i, _ => ψ (.inr i)
  | 4, _, .idx i => ψ (.inl i)
  | _, _, _ => 0

/-- The types and the indices of the free fields. -/
def freeLab : Unit ⊕ ((I × I) ⊕ (I ⊕ I)) → Name I := Sum.elim (fun _ => (1, .none, .none)) (matterLab 2 3 4 id)

variable {p : I → Parity} {Ψ : K}

omit [Algebra ℚ K] in
private theorem models_free : Models freeSig ((heisOPE fun _ : Unit => Ψ).sum (matterOPE p Ψ)) (fun _ : I => 1)
    (pab p) (vals Ψ (sdim K p)) freeLab := by
  refine Models.sum ⟨fun _ => rfl, fun _ _ => Finsupp.mapDomain_zero, fun _ _ => rfl, fun _ _ => ?_, fun _ _ => ?_⟩
    (models_matter (κ := pΨ - pd) (fun _ _ h => h) (fun a => (toPar_pab p a).symm) one_ne_zero
      (by rw [ev_hSub, ev_pΨ, ev_pd]) rfl rfl rfl (by simp [freeSig]) rfl (by simp [freeSig]) ⟨rfl, rfl, rfl⟩)
    (by rintro x (y | y | y) <;> exact ⟨rfl, rfl, rfl, rfl⟩)
  · simp [linPart, freeSig]
  · simp [vacPart, freeSig, heisOPE, coef, ev_pΨ, dlt]

variable {h : W} {A : I × I → W} {ψ : I ⊕ I → W} (H : FreeFields p Ψ h A ψ)

/-- **Free fields are a realization of the signature `freeSig`.** -/
def freeReal : Realization freeSig K W I :=
  Realization.ofHasOPE (so := fun _ => 1) (pa := pab p) (val := vals Ψ (sdim K p)) (lab := freeLab)
    (by exact models_free) (freeField h A ψ) (by rintro (_ | _ | _ | _) <;> rfl)
    (fun t a b ha hb => by
      match t with
      | 1 => obtain rfl : a = .none := ha; obtain rfl : b = .none := hb; exact ⟨.inl (), rfl⟩
      | 2 => obtain ⟨i, rfl, -⟩ := ha; obtain ⟨j, rfl, -⟩ := hb; exact ⟨.inr (.inl (i, j)), rfl⟩
      | 3 => obtain ⟨i, rfl, -⟩ := ha; obtain rfl : b = .none := hb; exact ⟨.inr (.inr (.inr i)), rfl⟩
      | 4 => obtain rfl : a = .none := ha; obtain ⟨i, rfl, -⟩ := hb; exact ⟨.inr (.inr (.inl i)), rfl⟩
      | 0 | n + 5 => obtain ⟨i, -, h⟩ := ha; exact absurd (show (1 : ℕ) = 2 from h) (by decide))
    (ev_dims p Ψ) H

/-- The currents `A_ab` and the pairs in the signature `freeSig`. -/
def freeE : MatterExpr := .gen 2 3 4 1

/-- The fields of the types 2, 3, 4 are the currents `A` and the pairs. -/
theorem represents_freeReal : freeE.Represents (freeReal H) id p A ψ :=
  IsMatter.represents
    { sum := fun _ => Finset.sum_congr (Finset.filter_true_of_mem fun _ _ => rfl) fun _ _ => rfl
      so := fun _ => rfl
      pa := fun a => (toPar_pab p a).symm
      curr := fun _ _ => rfl
      y := fun _ => rfl
      x := fun _ => rfl }

/-! ### The formulas for the currents -/

section Formulas

local infixr:75 " ⊙ " => Expr.mul (-1)
local infixr:73 " ± " => Expr.sign

/-- The formula `A_ab + y_a x_b`. -/
def imageA (a b : ℕ) : Expr := .gen 2 a b + .gen 3 a 0 ⊙ .gen 4 0 b

/-- The formula `y_a`. -/
def imageP (a : ℕ) : Expr := .gen 3 a 0

/-- The formula `h x_a - ∑_b (-1)^{|a||b|} A_ba x_b - ∑_b y_b x_b x_a - (Ψ - d - 1) ∂x_a`. The label of `b` is `20`. -/
def imageQ (a : ℕ) : Expr :=
  .gen 1 0 0 ⊙ .gen 4 0 a - .sum 20 1 ([(a, 20)] ± .gen 2 20 a ⊙ .gen 4 0 20) -
    .sum 20 1 (.gen 3 20 0 ⊙ .gen 4 0 20 ⊙ .gen 4 0 a) - (pΨ - pd - 1) • .der (.gen 4 0 a)

/-- The formula `h - ∑_b y_b x_b`. The label of `b` is `20`. -/
def imageU : Expr := .gen 1 0 0 - .sum 20 1 (.gen 3 20 0 ⊙ .gen 4 0 20)

/-- The formula for the current of the type `t` with the labels `l`, `r`. -/
def image (t l r : ℕ) : Expr := match t with
  | 1 => imageU
  | 2 => imageP l
  | 3 => imageQ r
  | _ => imageA l r

/-- This is a computation: the formulas have the operator products of the currents of `𝔤𝔩(M+1|L)`. -/
private theorem image_ok : ∀ t ∈ [1, 2, 3, 4], ∀ u ∈ [1, 2, 3, 4], imageOK freeSig oneSig image t u = true := by
  decide +kernel

end Formulas

/-! ### The currents -/

section Currents

local infixr:75 " ⊙ " => prod (𝕜 := K) (V := W) (-1)

/-- **The currents of `𝔤𝔩(M+1|L)`** formed with a current `h`, currents `A_ab` of `𝔤𝔩(M|L)` and pairs `x_a = ψ (inl a)`,
`y_a = ψ (inr a)`. -/
def freeCurrent (p : I → Parity) (Ψ : K) (h : W) (A : I × I → W) (ψ : I ⊕ I → W) : Option I × Option I → W
  | (some a, some b) => A (a, b) + ψ (.inr a) ⊙ ψ (.inl b)
  | (some a, none) => ψ (.inr a)
  | (none, some a) =>
    h ⊙ ψ (.inl a) - ∑ b, sg K p a b • A (b, a) ⊙ ψ (.inl b) - ∑ b, ψ (.inr b) ⊙ ψ (.inl b) ⊙ ψ (.inl a) -
      (Ψ - sdim K p - 1) • T (𝕜 := K) (ψ (.inl a))
  | (none, none) => h - ∑ b, ψ (.inr b) ⊙ ψ (.inl b)

omit [Fintype I] [DecidableEq I] in
private theorem eq_idx {a : Ix I} (h : isIdx a = true) : ∃ i, a = .idx i := by
  cases a with
  | none => cases h
  | unit => cases h
  | idx i => exact ⟨i, rfl⟩

/-- The formulas `imageA`, `imageP`, `imageQ`, `imageU` have the values `freeCurrent`. -/
theorem represents_image : Represents (freeReal H) imageA imageP imageQ imageU (freeCurrent p Ψ h A ψ) := by
  have e1 : (freeReal H).so = fun _ => 1 := rfl
  have e2 : (freeReal H).val = vals Ψ (sdim K p) := rfl
  have e3 : (freeReal H).g = freeField h A ψ := rfl
  have e4 : (freeReal H).pa = pab p := rfl
  constructor
  · intro φ a b h0 ha hb hia hib
    obtain ⟨i, hi⟩ := eq_idx hia
    obtain ⟨j, hj⟩ := eq_idx hib
    eval_formula [imageA, freeCurrent, e1, e2, e3, e4, hi, hj, h0, freeField]
  · intro φ a h0 ha hia
    obtain ⟨i, hi⟩ := eq_idx hia
    eval_formula [imageP, freeCurrent, e1, e2, e3, e4, hi, h0, freeField]
  · intro φ a h0 ha hia
    obtain ⟨i, hi⟩ := eq_idx hia
    have h2 : (a = 20) = False := eq_false (by omega)
    eval_formula [imageQ, freeCurrent, e1, e2, e3, e4, hi, h0, h2, freeField]
  · intro φ h0
    eval_formula [imageU, freeCurrent, e1, e2, e3, e4, h0, freeField]

include H

private theorem val_image (φ : ℕ → Ix I) (t l r : ℕ) (h0 : φ 0 = .none) (h1 : l < 20) (h2 : r < 20)
    (hl : GoodIx (freeReal H).so (oneSig.ls t) (φ l)) (hr : GoodIx (freeReal H).so (oneSig.rs t) (φ r)) :
    (image t l r).val (freeReal H) φ = freeCurrent p Ψ h A ψ (opt (φ l), opt (φ r)) := by
  have B := represents_image H
  match t with
  | 1 => rw [show φ l = .none from hl, show φ r = .none from hr]; exact B.u φ h0
  | 2 =>
    obtain ⟨i, hi, -⟩ := hl
    rw [show φ r = .none from hr]
    exact B.P φ l h0 h1 (by rw [hi]; rfl)
  | 3 =>
    obtain ⟨i, hi, -⟩ := hr
    rw [show φ l = .none from hl]
    exact B.Q φ r h0 h2 (by rw [hi]; rfl)
  | 4 =>
    obtain ⟨⟨i, hi, -⟩, ⟨j, hj, -⟩⟩ := And.intro hl hr
    exact B.A φ l r h0 h1 h2 (by rw [hi]; rfl) (by rw [hj]; rfl)
  | 0 | n + 5 => obtain ⟨i, -, h⟩ := hl; exact absurd (show (1 : ℕ) = 2 from h) (by decide)

/-- **The fields `freeCurrent` are currents of `𝔤𝔩(M+1|L)` of the level `Ψ`.** -/
theorem freeCurrent_hasOPE :
    HasOPE (glOPE (oneParity p) (Ψ - sdim K (oneParity p)) 1) (freeCurrent p Ψ h A ψ) := by
  have e := Models.hasOPE ((freeReal H).ofImages (S' := oneSig) (im := image) (T := [1, 2, 3, 4])
      (g := fun _ a b => freeCurrent p Ψ h A ψ (opt a, opt b)) freeSig_wf oneSig_wf
      (fun _ _ _ ha _ => mem_types ha) (val_image H) image_ok rfl) (models_one p Ψ) fun x => by
    obtain ⟨_ | i, _ | j⟩ := x
    exacts [⟨rfl, rfl⟩, ⟨rfl, j, rfl, rfl⟩, ⟨⟨i, rfl, rfl⟩, rfl⟩, ⟨⟨i, rfl, rfl⟩, ⟨j, rfl, rfl⟩⟩]
  refine (congrArg _ (funext fun x => ?_)).mp e
  change freeCurrent p Ψ h A ψ (opt (ixo x.1), opt (ixo x.2)) = _
  rw [opt_ixo, opt_ixo]

end Currents

end W1Infinity.BRST.OneCalc
