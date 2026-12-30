module

public import VertexAlgebraTools.IndexCalculus.Realization

/-!
# The calculus for operator products: formulas

A composite field is given by a formula: it is built from the generating fields by products, derivatives, multiples and
sums over matrix indices. `Expr` is the type of such formulas, and `Expr.val` is the value of a formula in a realization
of the signature. In this way a composite field can be written as in a text, and one can compute with it: the test
`Expr.isZero` in `VertexAlgebraTools.IndexCalculus.ZeroCriterion` shows by a computation that the value of a formula is
zero.

The coefficients in the formulas are polynomials. `open IndexCalculus.Poly` provides the usual notation for them, that
is numbers, sums, differences and products (`Poly.ev_hMul`, `Poly.ev_hAdd`, …).
-/

@[expose] public section

namespace VertexAlgebraTools.IndexCalculus

open VertexSuperAlgebra

/-! ### Notation for polynomials -/

namespace Poly

/-- The product of polynomials. -/
scoped instance : Mul Poly := ⟨Poly.mul⟩

/-- The sum of polynomials. -/
scoped instance : Add Poly := ⟨Poly.add⟩

/-- The difference of polynomials. -/
scoped instance : Sub Poly := ⟨fun p q => Poly.add p (Poly.smul (-1) q)⟩

/-- The constant polynomials `2, 3, …`. -/
scoped instance (n : ℕ) [n.AtLeastTwo] : OfNat Poly n := ⟨Poly.const n⟩

/-- The constant polynomial `1`. -/
scoped instance : OfNat Poly 1 := ⟨Poly.const 1⟩

variable {K : Type*} [CommRing K] (val : ℕ → K) (p q : Poly)

/-- The value of a product. -/
theorem ev_hMul : ev val (p * q) = ev val p * ev val q := ev_mul val p q

/-- The value of a sum. -/
theorem ev_hAdd : ev val (p + q) = ev val p + ev val q := ev_add val p q

/-- The value of a difference. -/
theorem ev_hSub : ev val (p - q) = ev val p - ev val q := by
  change ev val (Poly.add p (Poly.smul (-1) q)) = _
  rw [ev_add, ev_smul]; push_cast; ring

/-- The value of a constant. -/
theorem ev_const (c : ℤ) : ev val (Poly.const c) = c := by
  unfold Poly.const
  split_ifs with h
  · simp [h]
  · simp [ev, mon]

/-- The value of a number. -/
theorem ev_ofNat (n : ℕ) [n.AtLeastTwo] : ev val ofNat(n) = (OfNat.ofNat n : K) :=
  (ev_const val _).trans (Int.cast_natCast n)

/-- The value of `1`. -/
theorem ev_one : ev val 1 = 1 := (ev_const val 1).trans Int.cast_one

end Poly

/-! ### Formulas -/

/-- A formula for a composite field. The labels of the fields and the lists of pairs of labels have the same meaning as
in the calculus for sums of terms. -/
inductive Expr
  /-- the vacuum -/
  | vac
  /-- the field of the type `t` with the labels `l`, `r` -/
  | gen (t l r : ℕ)
  /-- the derivative -/
  | der (e : Expr)
  /-- the product `e₍ₙ₎f` -/
  | mul (n : ℤ) (e f : Expr)
  /-- the multiple by a polynomial -/
  | scale (c : Poly) (e : Expr)
  /-- the multiple by the sign `(-1)^{∑ |a||b|}` for a list of pairs of labels -/
  | sign (q : List (ℕ × ℕ)) (e : Expr)
  /-- the multiple by a product of Kronecker deltas -/
  | delta (q : List (ℕ × ℕ)) (e : Expr)
  /-- the sum of two formulas -/
  | add (e f : Expr)
  /-- the sum over all values of the label `x` of the sort `s` -/
  | sum (x s : ℕ) (e : Expr)

namespace Expr

/-- The sum of two formulas. -/
instance : Add Expr := ⟨add⟩

/-- The multiple of a formula by a polynomial. -/
instance : SMul Poly Expr := ⟨scale⟩

/-- The difference of two formulas. -/
instance : Sub Expr := ⟨fun e f => add e (scale [(-1, [])] f)⟩

end Expr

/-! ### Values -/

variable {K M 𝕀 : Type*} [CommRing K] [Algebra ℚ K] [AddCommGroup M] [Module K M] [VertexSuperAlgebra K M]
  [Fintype 𝕀] [DecidableEq 𝕀] {S : Sig} (R : Realization S K M 𝕀)

namespace Expr

/-- **The value of a formula** for given values `ρ` of the free labels. -/
noncomputable def val : Expr → (ℕ → Ix 𝕀) → M
  | vac, _ => VertexSuperAlgebra.vac (𝕜 := K)
  | gen t l r, ρ => R.g t (ρ l) (ρ r)
  | der e, ρ => T (𝕜 := K) (e.val ρ)
  | mul n e f, ρ => prod (𝕜 := K) n (e.val ρ) (f.val ρ)
  | scale c e, ρ => ev R.val c • e.val ρ
  | sign q e, ρ => signValue R.pa K ρ q • e.val ρ
  | delta q e, ρ => dlt K ρ q • e.val ρ
  | add e f, ρ => e.val ρ + f.val ρ
  | sum x s e, ρ => ∑ i with R.so i = s, e.val (Function.update ρ x (.idx i))

/-- The value of a sum. -/
theorem val_add (e f : Expr) (ρ : ℕ → Ix 𝕀) : (e + f).val R ρ = e.val R ρ + f.val R ρ := rfl

/-- The value of a multiple. -/
theorem val_smul (c : Poly) (e : Expr) (ρ : ℕ → Ix 𝕀) : (c • e).val R ρ = ev R.val c • e.val R ρ := rfl

/-- The value of a difference. -/
theorem val_sub (e f : Expr) (ρ : ℕ → Ix 𝕀) : (e - f).val R ρ = e.val R ρ - f.val R ρ := by
  change e.val R ρ + ev R.val [(-1, [])] • f.val R ρ = _
  simp [ev, mon, sub_eq_add_neg]

end Expr

end VertexAlgebraTools.IndexCalculus
