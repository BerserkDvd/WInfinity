module

public import W1Infinity.BRST.FormulaValues

/-!
# The elements `J`, `T`, `V` for `N = M` in the calculus for operator products

The vectors `matterJ'`, `matterT'`, `matterV'` of `W1Infinity.BRST.Fields` are the elements `Ψ(Ψ-1) J`, `2Ψ(Ψ-1) T`,
`6Ψ(Ψ-1) V`, written with currents `A_ab` of `𝔤𝔩(N|L)` and pairs `y_a`, `x_a`. This file writes them as formulas of the
calculus for operator products.

* `MatterExpr` consists of formulas for the fields `A_ab`, `y_a`, `x_a` and for the sums over the indices. An index in a
  formula is a pair `(label, sort)`. In the simplest case (`MatterExpr.gen`) all indices have the same sort, and `A`,
  `y`, `x` are generating fields. For the restriction to two blocks the indices have two sorts, and the types of the
  fields depend on the sorts.
* `matterJFormula`, `matterTFormula`, `matterVFormula` are the formulas; the last one is the formula for `2 matterV'`,
  which has integral coefficients.
* `MatterExpr.Represents` says that the formulas for `A`, `y`, `x` have the values `A_ab`, `y_a`, `x_a` in a given
  realization. In this case the values of the three formulas are `matterJ'`, `matterT'`, `2 matterV'`
  (`Represents.val_J`, `Represents.val_T`, `Represents.val_V`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open VertexAlgebraTools VertexSuperAlgebra LinearOPE IndexCalculus W1Infinity.Calc IndexCalculus.Poly

namespace MatterFields

/-! ### The formulas -/

/-- Formulas for a system of currents `A_ab` and pairs `y_a`, `x_a`. An index `a` is a pair of a label `a.1` and a sort
`a.2`. -/
structure MatterExpr where
  /-- the current `A_ab` -/
  A : ℕ × ℕ → ℕ × ℕ → Expr
  /-- the field `y_a` -/
  y : ℕ × ℕ → Expr
  /-- the field `x_a` -/
  x : ℕ × ℕ → Expr
  /-- the sum over all values of an index with the label `n` -/
  sum : ℕ → (ℕ × ℕ → Expr) → Expr

/-- The system in which the currents and pairs are the generating fields of the types `tA`, `ty`, `tx`, and all indices
have the sort `s`. -/
def MatterExpr.gen (tA ty tx s : ℕ) : MatterExpr where
  A a b := .gen tA a.1 b.1
  y a := .gen ty a.1 0
  x a := .gen tx 0 a.1
  sum n f := .sum n s (f (n, s))

/-- The multiple of a formula by the sign `(-1)^{∑ |a||b|}` for a list of pairs `(a, b)` of indices. -/
def signIx (q : List ((ℕ × ℕ) × (ℕ × ℕ))) (f : Expr) : Expr := .sign (q.map fun z => (z.1.1, z.2.1)) f

section Formulas

local infixr:75 " ⊙ " => Expr.mul (-1)
local infixr:73 " ± " => signIx
local prefix:max "∂" => Expr.der

variable (E : MatterExpr) (d : Poly)

/-- The formula for `matterJ'`, that is for `Ψ(Ψ-1) J`. -/
def matterJFormula : Expr := pΨ • E.sum 10 (fun a => E.y a ⊙ E.x a) + E.sum 10 fun a => E.A a a

/-- The formula for `matterT'`, that is for `2Ψ(Ψ-1) T`. The polynomial `d` stands for the superdimension. -/
def matterTFormula : Expr :=
  let A := E.A
  let y := E.y
  let x := E.x
  let sum2 := fun f : ℕ × ℕ → ℕ × ℕ → Expr => E.sum 10 fun a => E.sum 11 fun b => f a b
  (pΨ * (pΨ - 1 - d)) • E.sum 10 (fun a => ∂ (y a) ⊙ x a - y a ⊙ ∂ (x a)) -
    sum2 (fun a b => [(b, b)] ± A a b ⊙ A b a) - (2 * pΨ) • sum2 (fun a b => [(b, b)] ± A a b ⊙ y b ⊙ x a) -
    pΨ • sum2 (fun a b => [(a, b)] ± y a ⊙ y b ⊙ x a ⊙ x b)

/-- The formula for `2 matterV'`, that is for `12Ψ(Ψ-1) V`. -/
def matterVFormula : Expr :=
  let A := E.A
  let y := E.y
  let x := E.x
  let sum2 := fun f : ℕ × ℕ → ℕ × ℕ → Expr => E.sum 10 fun a => E.sum 11 fun b => f a b
  let sum3 := fun f : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → Expr => E.sum 10 fun a => E.sum 11 fun b => E.sum 12 fun c => f a b c
  (2 * 2 : Poly) • sum3 (fun a b c => [(b, b), (c, c)] ± A a b ⊙ A b c ⊙ A c a) +
    (2 * (6 * pΨ)) • sum3 (fun a b c => [(b, b), (c, c)] ± A a b ⊙ A b c ⊙ y c ⊙ x a) +
    (2 * (3 * pΨ)) • sum2 (fun a b => ∂ (A a a) ⊙ y b ⊙ x b) -
    (2 * (3 * d * pΨ)) • sum2 (fun a b => [(b, b)] ± ∂ (A a b) ⊙ y b ⊙ x a) +
    (2 * (6 * pΨ)) • sum3 (fun a b c => [(a, c), (b, b)] ± A a b ⊙ y b ⊙ y c ⊙ x a ⊙ x c) +
    (2 * (3 * pΨ * (2 + d - 2 * pΨ))) •
      sum2 (fun a b => [(b, b)] ± (A a b ⊙ ∂ (y b) ⊙ x a - A a b ⊙ y b ⊙ ∂ (x a))) +
    (2 * (3 * pΨ)) • sum2 (fun a b => A a a ⊙ ∂ (y b) ⊙ x b - A a a ⊙ y b ⊙ ∂ (x b)) +
    (2 * (2 * pΨ)) • sum3 (fun a b c => [(a, b), (a, c), (b, c)] ± y a ⊙ y b ⊙ y c ⊙ x a ⊙ x b ⊙ x c) +
    (2 * (3 * pΨ * (2 + d - pΨ))) •
      sum2 (fun a b => [(a, b)] ± (∂ (y a) ⊙ y b ⊙ x a ⊙ x b - y a ⊙ y b ⊙ ∂ (x a) ⊙ x b)) +
    (pΨ * (2 + 3 * d + d * d - 3 * pΨ - 3 * d * pΨ + 2 * (pΨ * pΨ))) •
      E.sum 10 (fun a => ∂ (∂ (y a)) ⊙ x a - (4 : Poly) • (∂ (y a) ⊙ ∂ (x a)) + y a ⊙ ∂ (∂ (x a))) +
    ((2 : Poly) • sum2 (fun a b => ∂ (A a a) ⊙ A b b) - (2 * d) • sum2 fun a b => [(b, b)] ± ∂ (A a b) ⊙ A b a)

end Formulas

/-! ### The values -/

section Values

variable {K W 𝕀 I : Type*} [CommRing K] [Algebra ℚ K] [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W]
  [Fintype 𝕀] [DecidableEq 𝕀] [Fintype I] {S : Sig}

/-- **The formulas `E` stand for the currents `A` and the pairs `ψ`** with indices in `I`, where the index `a ∈ I` is
represented by the value `e a` of a label. The parities of the indices are `p`. -/
structure MatterExpr.Represents (E : MatterExpr) (R : Realization S K W 𝕀) (e : I → 𝕀) (p : I → Parity)
    (A : I × I → W) (ψ : I ⊕ I → W) : Prop where
  sum : ∀ (n : ℕ) (f : ℕ × ℕ → Expr) (φ : ℕ → Ix 𝕀),
    (E.sum n f).val R φ = ∑ a, (f (n, R.so (e a))).val R (Function.update φ n (.idx (e a)))
  pa : ∀ a, p a = toPar (R.pa (e a))
  curr : ∀ (φ : ℕ → Ix 𝕀) (m n : ℕ) (a b : I), φ m = .idx (e a) → φ n = .idx (e b) →
    (E.A (m, R.so (e a)) (n, R.so (e b))).val R φ = A (a, b)
  y : ∀ (φ : ℕ → Ix 𝕀) (m : ℕ) (a : I), φ 0 = .none → φ m = .idx (e a) →
    (E.y (m, R.so (e a))).val R φ = ψ (.inr a)
  x : ∀ (φ : ℕ → Ix 𝕀) (m : ℕ) (a : I), φ 0 = .none → φ m = .idx (e a) →
    (E.x (m, R.so (e a))).val R φ = ψ (.inl a)

namespace MatterExpr.Represents

variable {E : MatterExpr} {R : Realization S K W 𝕀} {e : I → 𝕀} {p : I → Parity} {A : I × I → W} {ψ : I ⊕ I → W}
  (h : E.Represents R e p A ψ)

include h

private theorem sign (a b : I) : (if (Ix.par R.pa (.idx (e a)) && Ix.par R.pa (.idx (e b))) = true then -1 else 1) =
    BRST.sg K p a b := by
  rw [BRST.sg, h.pa, h.pa, koszul_toPar]; rfl

variable {Ψ : K} (hΨ : ev R.val pΨ = Ψ) {φ : ℕ → Ix 𝕀} (h0 : φ 0 = .none)

include hΨ h0

/-- The value of `matterJFormula` is `matterJ'`. -/
theorem val_J : (matterJFormula E).val R φ = matterJ' K Ψ A ψ := by
  eval_formula [matterJFormula, matterJ', hΨ, h0, h.sum, h.curr, h.y, h.x]

variable {d : Poly} (hd : ev R.val d = sdim K p)

include hd

/-- The value of `matterTFormula` is `matterT'`. -/
theorem val_T : (matterTFormula E d).val R φ = matterT' K p Ψ A ψ := by
  eval_formula [matterTFormula, matterT', signIx, hΨ, hd, h0, h.sum, h.curr, h.y, h.x, h.sign]

/-- The value of `matterVFormula` is `2 matterV'`. -/
theorem val_V : (matterVFormula E d).val R φ = (2 : K) • matterV' K p Ψ A ψ := by
  eval_formula [matterVFormula, matterV', signIx, hΨ, hd, h0, h.sum, h.curr, h.y, h.x, h.sign, smul_add, smul_sub,
    smul_smul, ← mul_assoc, mul_comm (2 : K) (ratHalf K), ratHalf_mul_two, one_mul, pow_two]

end MatterExpr.Represents

/-- In the realization `R` the fields of the types `tA`, `ty`, `tx` with indices of the sort `s` are the currents `A`
and the pairs `ψ` with indices in `I`. The index `a ∈ I` is represented by `e a`. -/
structure IsMatter (R : Realization S K W 𝕀) (tA ty tx s : ℕ) (e : I → 𝕀) (p : I → Parity) (A : I × I → W)
    (ψ : I ⊕ I → W) : Prop where
  sum : ∀ F : 𝕀 → W, ∑ i with R.so i = s, F i = ∑ a, F (e a)
  so : ∀ a, R.so (e a) = s
  pa : ∀ a, p a = toPar (R.pa (e a))
  curr : ∀ a b, R.g tA (.idx (e a)) (.idx (e b)) = A (a, b)
  y : ∀ a, R.g ty (.idx (e a)) .none = ψ (.inr a)
  x : ∀ a, R.g tx .none (.idx (e a)) = ψ (.inl a)

/-- In this case the generating fields stand for the currents and pairs. -/
theorem IsMatter.represents {R : Realization S K W 𝕀} {tA ty tx s : ℕ} {e : I → 𝕀} {p : I → Parity} {A : I × I → W}
    {ψ : I ⊕ I → W} (h : IsMatter R tA ty tx s e p A ψ) : (MatterExpr.gen tA ty tx s).Represents R e p A ψ where
  sum n f φ := by simp only [MatterExpr.gen, Expr.val, h.sum, h.so]
  pa := h.pa
  curr φ m n a b h1 h2 := by simp only [MatterExpr.gen, Expr.val, h1, h2, h.curr]
  y φ m a h0 h1 := by simp only [MatterExpr.gen, Expr.val, h0, h1, h.y]
  x φ m a h0 h1 := by simp only [MatterExpr.gen, Expr.val, h0, h1, h.x]

end Values

end MatterFields

end W1Infinity.BRST
