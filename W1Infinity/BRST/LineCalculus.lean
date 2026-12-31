module

public import VertexAlgebraTools.IndexCalculus.Models
public import VertexAlgebraTools.IndexCalculus.Weights
public import W1Infinity.BRST.Fields
public import W1Infinity.BRST.Lines
public import VertexAlgebraTools.FreeBosons.CurrentModes
public import VertexAlgebraTools.Constructions.GeneratedSubalgebras

import Mathlib.Tactic.LinearCombination

/-!
# One index: the calculus for operator products, and the current `J`

For one index of the parity `q` the free fields are a current `h` of the level `±κ` and a pair `y`, `x` of the parity
`q`. For an even index `y`, `x` are symplectic bosons, and the sign is `+`. For an odd index they are fermions, and the
sign is `-`. The parameters satisfy `ε₁ + ε₂ + ε₃ = 0` and `κ = -ε₁ε₂ = ε₂(ε₂ + ε₃)`.

This file makes the calculus of `VertexAlgebraTools.IndexCalculus.Algorithm` available for these fields. A composite
field is given by a formula `e : Expr` in the fields `h`, `y`, `x` (types `1`, `2`, `3`), whose coefficients are
polynomials in `ε₂` and `ε₃`.

* `lineSig q` is the list of the operator products, and `lineReal hφ` says that free fields `φ` in a vertex
  superalgebra are a realization of it. `lineVal hφ e` is the value of the formula `e`.
* `lineVal_eq`: two formulas have the same value if a computation shows that their difference is zero.
* `prod_lineVal_eq_zero`: the products `e₍ₙ₎f`, `n ≥ 0`, vanish, except for the numbers `n` in a given finite list. For
  small `n` this is a computation, and for large `n` the conformal weight would be negative.

As a first application, `J = e (ε₂ y₍₋₁₎x - h)` is a current of the level `±e` for `e = 1/(ε₂ε₃)` (`lineJ_level`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Line

open VertexAlgebraTools VertexSuperAlgebra LinearOPE IndexCalculus IndexCalculus.Poly

/-! ### The operator products -/

section Signature

/-- The variable with the value `ε₂`. -/
def p₂ : Poly := [(1, [1])]

/-- The variable with the value `ε₃`. -/
def p₃ : Poly := [(1, [0, 1])]

/-- The sign `(-1)^q`, as a list of pairs of labels. The label `1` stands for an odd index. -/
def signOf : Parity → List (ℕ × ℕ)
  | .even => []
  | .odd => [(1, 1)]

/-- **The operator products for one index** of the parity `q`. The types `1`, `2`, `3` are the fields `h`, `y`, `x`. -/
def lineSig (q : Parity) : Sig where
  ls t := if t = 1 ∨ t = 2 ∨ t = 3 then 0 else 1
  rs _ := 0
  od t := decide (q = .odd ∧ (t = 2 ∨ t = 3))
  hw t := if t = 1 then 2 else 1
  ope0 t u :=
    if t = 3 ∧ u = 2 then [⟨1, [], [], none⟩]
    else if t = 2 ∧ u = 3 then [⟨Poly.const (-1), signOf q, [], none⟩] else []
  ope1 t u := if t = 1 ∧ u = 1 then [⟨p₂ * (p₂ + p₃), signOf q, [], none⟩] else []
  dv _ := []

/-- The operator products in `lineSig` respect the conformal weights. -/
theorem lineSig_wf (q : Parity) : (lineSig q).WF where
  ope0 t u r hr := by
    simp only [lineSig] at hr
    split_ifs at hr with h1 h2
    · obtain ⟨rfl, rfl⟩ := h1
      rw [List.mem_singleton] at hr; subst hr; rfl
    · obtain ⟨rfl, rfl⟩ := h2
      rw [List.mem_singleton] at hr; subst hr; rfl
    · simp at hr
  ope1 t u r hr := by
    simp only [lineSig] at hr
    split_ifs at hr with h1
    · obtain ⟨rfl, rfl⟩ := h1
      rw [List.mem_singleton] at hr; subst hr; rfl
    · simp at hr

end Signature

/-! ### The realization -/

section Realization

variable {K W : Type*} [CommRing K] {ε₂ ε₃ : K} {q : Parity}

/-- The values of the variables. -/
def lineVals (ε₂ ε₃ : K) : ℕ → K
  | 0 => ε₂
  | 1 => ε₃
  | _ => 0

/-- The value of the first variable. -/
theorem ev_p₂ : ev (lineVals ε₂ ε₃) p₂ = ε₂ := by simp [ev, mon, p₂, lineVals]

/-- The value of the second variable. -/
theorem ev_p₃ : ev (lineVals ε₂ ε₃) p₃ = ε₃ := by simp [ev, mon, p₃, lineVals]

/-- The names of the fields. They have no indices. -/
def lineLab : Unit ⊕ (Unit ⊕ Unit) → Name Empty :=
  Sum.elim (fun _ => (1, .none, .none)) (Sum.elim (fun _ => (3, .none, .none)) fun _ => (2, .none, .none))

private theorem sgn_signOf {ρ : ℕ → Ix Empty} (hρ : ρ 1 = .unit) :
    IndexCalculus.signValue Empty.elim K ρ (signOf q) = VertexAlgebraTools.sgn K q := by
  cases q <;> simp [signOf, VertexAlgebraTools.sgn, sg1, hρ, Ix.par]

/-- The signature `lineSig q` describes the operator products of `linesOPE` for one index. -/
theorem models_line : Models (lineSig q) (linesOPE (fun _ : Unit => q) (ε₂ * (ε₂ + ε₃))) Empty.elim Empty.elim
    (lineVals ε₂ ε₃) lineLab where
  par := by cases q <;> rintro (_ | _ | _) <;> rfl
  lin := by
    rintro (_ | _ | _) (_ | _ | _) <;> refine (Finsupp.mapDomain_zero (M := K)).trans ?_ <;>
      simp [linPart, lineSig, lineLab]
  simple := by
    rintro (_ | _ | _) (_ | _ | _) <;>
      simp [vacPart, coef, lineSig, lineLab, linesOPE, heisOPE, pairOPE, LinearOPE.sum, args, sgn_signOf, ev_one,
        ev_const]
  lin_one := by rintro (_ | _ | _) (_ | _ | _) <;> simp [linPart, lineSig, lineLab]
  double := by
    rintro (_ | _ | _) (_ | _ | _) <;>
      simp [vacPart, coef, lineSig, lineLab, linesOPE, heisOPE, pairOPE, LinearOPE.sum, args, sgn_signOf, ev_hMul,
        ev_hAdd, ev_p₂, ev_p₃, mul_comm]

variable [Algebra ℚ K] [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W] {φ : Unit ⊕ (Unit ⊕ Unit) → W}
  (hφ : HasOPE (linesOPE (fun _ : Unit => q) (ε₂ * (ε₂ + ε₃))) φ)

/-- **The free fields for one index are a realization of `lineSig`.** -/
def lineReal : Realization (lineSig q) K W Empty :=
  Realization.ofHasOPE models_line
    (fun t _ _ => if t = 1 then φ (.inl ()) else if t = 2 then φ (.inr (.inr ())) else φ (.inr (.inl ())))
    (by rintro (_ | _ | _) <;> rfl) (by
      intro t a b ha hb
      obtain rfl : b = .none := hb
      by_cases ht : t = 1 ∨ t = 2 ∨ t = 3
      · obtain rfl : a = .none := by simpa [GoodIx, lineSig, ht] using ha
        rcases ht with rfl | rfl | rfl
        exacts [⟨.inl (), rfl⟩, ⟨.inr (.inr ()), rfl⟩, ⟨.inr (.inl ()), rfl⟩]
      · simp [GoodIx, lineSig, ht] at ha)
    (fun s => by simp [lineSig, ev]) hφ

/-- The values of the labels: `0` stands for no index, and `1` for an odd index. -/
def lineEnv : ℕ → Ix Empty := fun l => if l = 1 then .unit else .none

/-- **The value of a formula** in the free fields for one index. -/
def lineVal (e : Expr) : W := e.val (lineReal hφ) lineEnv

private theorem fits_lineEnv : Fits (lineReal hφ).so [] lineEnv := ⟨rfl, rfl, by simp⟩

/-! ### Computations -/

/-- The value of a formula is zero if the calculus brings it to the normal form zero. -/
theorem lineVal_eq_zero {e : Expr} (h : e.isZero (lineSig q) [] = true) : lineVal hφ e = 0 :=
  Expr.val_eq_zero _ (lineSig_wf q) (fits_lineEnv hφ) h

/-- **Identities between composite fields** are proved by a computation. -/
theorem lineVal_eq {e f : Expr} (h : (e - f).isZero (lineSig q) [] = true) : lineVal hφ e = lineVal hφ f :=
  sub_eq_zero.mp ((Expr.val_sub _ e f _).symm.trans (lineVal_eq_zero hφ h))

/-- **Products that vanish**: `e₍ₙ₎f = 0` for all `n ≥ 0` that are not in the list `s`. The hypothesis `hc` is a
computation for the numbers `n < N`, and `hN` says that the products with `n ≥ N` have a negative weight. -/
theorem prod_lineVal_eq_zero {e f : Expr} (s : List ℕ) (N : ℕ)
    (hN : ((Expr.mul N e f).grade? (lineSig q) []).any (·.1 < 0) = true)
    (hc : ∀ n < N, n ∉ s → (Expr.mul (n : ℕ) e f).isZero (lineSig q) [] = true) {n : ℕ} (hn : n ∉ s) :
    prod (𝕜 := K) (n : ℤ) (lineVal hφ e) (lineVal hφ f) = 0 := by
  rcases lt_or_ge n N with h | h
  · exact lineVal_eq_zero hφ (hc n h hn)
  · rw [Expr.grade?] at hN
    split at hN
    · rename_i a _ b _ ha hb
      refine (lineReal hφ).prod_eq_zero_of_mem_W (lineSig_wf q)
        (Expr.val_grade _ (lineSig_wf q) _ (fits_lineEnv hφ) ha).1
        (Expr.val_grade _ (lineSig_wf q) _ (fits_lineEnv hφ) hb).1 ?_
      simp only [Option.any_some, decide_eq_true_eq] at hN
      omega
    · simp at hN

/-- The value of a product. -/
theorem lineVal_mul (n : ℤ) (e f : Expr) :
    lineVal hφ (.mul n e f) = prod (𝕜 := K) n (lineVal hφ e) (lineVal hφ f) := rfl

/-- The value of a derivative. -/
theorem lineVal_der (e : Expr) : lineVal hφ (.der e) = T (𝕜 := K) (lineVal hφ e) := rfl

/-- The value of the formula for the vacuum. -/
theorem lineVal_vac : lineVal hφ .vac = vac (𝕜 := K) := rfl

/-- The value of a sum. -/
theorem lineVal_add (e f : Expr) : lineVal hφ (e + f) = lineVal hφ e + lineVal hφ f := rfl

/-- The value of a difference. -/
theorem lineVal_sub (e f : Expr) : lineVal hφ (e - f) = lineVal hφ e - lineVal hφ f := Expr.val_sub _ e f _

/-- The value of a multiple. -/
theorem lineVal_smul (c : Poly) (e : Expr) : lineVal hφ (c • e) = ev (lineVals ε₂ ε₃) c • lineVal hφ e := rfl

/-- The value of a formula with a sign. -/
theorem lineVal_sign (e : Expr) : lineVal hφ (.sign (signOf q) e) = VertexAlgebraTools.sgn K q • lineVal hφ e :=
  congrArg (· • _) (sgn_signOf rfl)

/-- The value of the formula `h`. -/
theorem lineVal_h : lineVal hφ (.gen 1 0 0) = φ (.inl ()) := rfl

/-- The value of the formula `y`. -/
theorem lineVal_y : lineVal hφ (.gen 2 0 0) = φ (.inr (.inr ())) := rfl

/-- The value of the formula `x`. -/
theorem lineVal_x : lineVal hφ (.gen 3 0 0) = φ (.inr (.inl ())) := rfl

/-- `eval_line [l]` computes the values of formulas in the free fields for one index, with the help of the equations
`l`. -/
macro "eval_line" "[" l:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp only [lineVal_mul, lineVal_der, lineVal_vac, lineVal_add, lineVal_sub, lineVal_smul, lineVal_sign, lineVal_h,
    lineVal_y, lineVal_x, ev_hSub, ev_hAdd, ev_hMul, ev_ofNat, ev_one, ev_p₂, ev_p₃, $l,*] $[$loc]?)

/-! ### The current `J` -/

/-- The formula for `J/e = ε₂ y₍₋₁₎x - h`. -/
def jF : Expr := p₂ • .mul (-1) (.gen 2 0 0) (.gen 3 0 0) - .gen 1 0 0

/-- The field `J` for one index. -/
theorem lineJ_eq (e : K) : lineJ ε₂ e (φ (.inl ())) (φ (.inr (.inr ()))) (φ (.inr (.inl ()))) = e • lineVal hφ jF := by
  eval_line [jF, lineJ]

include hφ

/-- **The level of `J`.** For `e = 1/(ε₂ε₃)` the products `J₍ₙ₎J`, `n ≥ 0`, are those of a current of the level `±e`. -/
theorem lineJ_level {e : K} (he : e * (ε₂ * ε₃) = 1) (n : ℕ) :
    prod (𝕜 := K) (n : ℤ) (lineJ ε₂ e (φ (.inl ())) (φ (.inr (.inr ()))) (φ (.inr (.inl ()))))
      (lineJ ε₂ e (φ (.inl ())) (φ (.inr (.inr ()))) (φ (.inr (.inl ())))) =
      (if n = 1 then VertexAlgebraTools.sgn K q * e else 0) • vac (𝕜 := K) := by
  rw [lineJ_eq hφ, map_smul, map_smul, LinearMap.smul_apply]
  split_ifs with hn
  · subst hn
    have h1 := lineVal_eq hφ (e := .mul 1 jF jF) (f := (p₂ * p₃) • .sign (signOf q) .vac)
      (by cases q <;> decide +kernel)
    eval_line [] at h1
    refine (congrArg (fun v => e • e • v) h1).trans ?_
    linear_combination (norm := module) (e * VertexAlgebraTools.sgn K q) • he • (vac (𝕜 := K) : W)
  · rw [prod_lineVal_eq_zero hφ [1] 2 (by cases q <;> decide +kernel) (by cases q <;> decide +kernel)
      (by simpa using hn)]
    simp

/-- `J` is even. -/
theorem lineJ_mem (e : K) :
    lineJ ε₂ e (φ (.inl ())) (φ (.inr (.inr ()))) (φ (.inr (.inl ()))) ∈ (evenPart K W).carrier := by
  have h1 := bilinear_homog hφ.inr ((), ())
  rw [Parity.add_self] at h1
  exact Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ _ (mem_evenPart.mpr
    (proj_eq_zero_of_homog (by decide) h1))) (mem_evenPart.mpr
      (proj_eq_zero_of_homog (q := Parity.even) (by decide) (hφ.homog (.inl ())))))

omit hφ in
/-- A vector `a` of an even vertex algebra is a current of the level `ψ` if `a₍₁₎a = ψ|0⟩` is the only product `a₍ₙ₎a`,
`n ≥ 0`, that is not zero. -/
theorem isCurrent_of_prod {V : Type*} [AddCommGroup V] [Module K V] [VertexAlgebra K V] {a : V} {ψ : K}
    (ha : ∀ n : ℕ, prod (𝕜 := K) (n : ℤ) a a = (if n = 1 then ψ else 0) • vac (𝕜 := K)) : IsCurrent (R := K) a ψ :=
  ⟨(ha 0).trans (zero_smul K _), ha 1, fun k hk => (ha k).trans (by rw [ite_eq_right (by omega), zero_smul])⟩

end Realization

end W1Infinity.BRST.Line
