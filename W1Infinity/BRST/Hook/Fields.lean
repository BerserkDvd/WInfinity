module

public import W1Infinity.BRST.Hook.Basic
public import W1Infinity.BRST.LineSums
public import W1Infinity.BRST.Weights

/-!
# The fields `J`, `T`, `V` in the Drinfeld–Sokolov reduction

This file contains explicit elements `hookField p q Ψ i`, `i = 0, 1, 2`, of the conformal weights one, two, three of the
affine algebra of `𝔭`. They commute with the currents of `𝔤𝔩(M|L)`, and for `Ψ ≠ 0, 1` they are closed for the BRST
operator. They correspond to the fields `J`, `T`, `V` of `W_{1+∞}`.

The columns are numbered `0, …, n-1`. Every column has a triple of fields (`columnTriple`): for `i ≠ q` the fields of
one free boson `-Ê_ii/Ψ` of level `1/Ψ`, and for the column `q` the fields of the coset of `𝔤𝔩(M|L)` in `𝔤𝔩(M+1|L)`.
The sum of the columns in the sense of the coproduct, where the last column is the first factor, is `columnsTriple n`.
It is the image of `hookField` in the algebra of the block diagonal currents. The additional terms contain currents of
negative degree (`liftT`, `liftV`).

The same triples occur in other algebras, with other fields `G r s` in place of the hatted currents `Ê_rs`. So they are
defined for arbitrary fields: `blockTriple p Ψ F` is the triple for currents `F` of `𝔤𝔩(M+1|L)`, `tripleOf p q Ψ G i` is
the triple of the column `i`, and `joinAll s ψ t m` is the sum of the triples `t 0, …, t (m-1)`. Their properties are in
`ColumnTriples`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE LevelLimit

/-! ### Triples of fields -/

section Triples

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] {n : ℕ} (p : I → Parity) (q : Fin n) (Ψ : K)
  {W : Type*} [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W]

/-- The fields `J`, `T`, `V` for currents `F` of `𝔤𝔩(M+1|L)`. -/
def blockTriple (F : Option I × Option I → W) : Fin 3 → W :=
  ![(Ψ * (Ψ - 1))⁻¹ • oneJ' K Ψ F, (2 * (Ψ * (Ψ - 1)))⁻¹ • oneT' K p Ψ F, (12 * (Ψ * (Ψ - 1)))⁻¹ • oneV' K p Ψ F]

omit [Fintype I] in
/-- The rows of the column `q`. The additional index is the row of the block. -/
def blockRow (o : Option I) : Row n I := o.elim (.inl q) .inr

omit [Fintype I] in
/-- Different indices belong to different rows. -/
theorem blockRow_injective : Function.Injective (blockRow (I := I) q) := by
  rintro (_ | a) (_ | b) h
  · rfl
  · simp [blockRow] at h
  · simp [blockRow] at h
  · exact congrArg some (Sum.inr_injective h)

/-- The fields `J`, `T`, `V` of the column `i`, where the field `G r s` takes the place of the hatted current `Ê_rs`. -/
def tripleOf (G : Row n I → Row n I → W) (i : ℕ) : Fin 3 → W :=
  if i = q then blockTriple p Ψ fun x => G (blockRow q x.1) (blockRow q x.2)
  else boson Ψ (-Ψ⁻¹ • if h : i < n then G (.inl ⟨i, h⟩) (.inl ⟨i, h⟩) else 0)

/-- The sum of the triples `t 0, …, t (m-1)` of the levels `ψ 0, …, ψ (m-1)` in the sense of the coproduct. The last
triple is the first factor. -/
def joinAll (s : K) (ψ : ℕ → K) (t : ℕ → Fin 3 → W) : ℕ → Fin 3 → W
  | 0 => 0
  | m + 1 => join s (ψ m) (∑ i ∈ Finset.range m, ψ i) (t m) (joinAll s ψ t m)

end Triples

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (p : I → Parity)
  (q : Fin n) (Ψ : K)

local infixr:75 " ⊙ " => prod (𝕜 := K) (V := NegAlgebra p q Ψ) (-1)
local notation "∂" => T (𝕜 := K) (V := NegAlgebra p q Ψ)

/-! ### The currents -/

/-- The hatted current `Ê_rs` in the affine algebra of `𝔭`. It is zero if the degree of `E_rs` is positive. -/
def neg (r s : Row n I) : NegAlgebra p q Ψ := if h : deg q (r, s) ≤ 0 then Voa.gen _ ⟨(r, s), h⟩ else 0

/-- The current `Ê_ij` for two rows of the block, and zero if `i` or `j` is not smaller than `n`. -/
def entC (i j : ℕ) : NegAlgebra p q Ψ :=
  if h : i < n ∧ j < n then neg p q Ψ (.inl ⟨i, h.1⟩) (.inl ⟨j, h.2⟩) else 0

/-- The current `Ê_ia` for a row `i` of the block and `a ∈ I`. -/
def entR (i : ℕ) (a : I) : NegAlgebra p q Ψ := if h : i < n then neg p q Ψ (.inl ⟨i, h⟩) (.inr a) else 0

/-- The current `Ê_ai` for a row `i` of the block and `a ∈ I`. -/
def entL (a : I) (i : ℕ) : NegAlgebra p q Ψ := if h : i < n then neg p q Ψ (.inr a) (.inl ⟨i, h⟩) else 0

/-- The currents of `𝔤𝔩(M+1|L)` in the column `q`. The additional index is the row `q` of the block. -/
def blockCurr (x : Option I × Option I) : NegAlgebra p q Ψ := neg p q Ψ (blockRow q x.1) (blockRow q x.2)

/-! ### The columns -/

/-- The level of the triple of the column `i`. -/
def columnLevel (i : ℕ) : K := if i = q then Ψ⁻¹ - sdim K p / (Ψ * (Ψ - 1)) else Ψ⁻¹

/-- The fields `J`, `T`, `V` of the column `i`: for `i = q` those for the currents `blockCurr` of `𝔤𝔩(M+1|L)`, and for
`i ≠ q` those of the free boson `-Ê_ii/Ψ`. -/
def columnTriple : ℕ → Fin 3 → NegAlgebra p q Ψ := tripleOf p q Ψ (neg p q Ψ)

/-- The fields `J`, `T`, `V` of the columns `0, …, m-1`: the sum of the triples in the sense of the coproduct. The last
column is the first factor. -/
def columnsTriple : ℕ → Fin 3 → NegAlgebra p q Ψ :=
  joinAll (-(Ψ * (Ψ - 1))) (columnLevel p q Ψ) (columnTriple p q Ψ)

/-! ### The terms with currents of negative degree -/

/-- The additional term in `T`: `-(1/Ψ) ∑ Ê_{i+1,i}`. -/
def liftT : NegAlgebra p q Ψ := -Ψ⁻¹ • ∑ i ∈ Finset.range n, entC p q Ψ (i + 1) i

/-- The coefficient of `∂Ê_{i+1,i}` in `-ΨV`. -/
def liftCoeff (i : ℕ) : K :=
  (Ψ - 1) * (i + 1 - n / 2) - sdim K p * ((if (q : ℕ) < i then 1 else 0) - 1 / 2)

/-- The additional terms in `V`. -/
def liftV : NegAlgebra p q Ψ := -Ψ⁻¹ • (∑ i ∈ Finset.range n, entC p q Ψ (i + 2) i -
  ∑ i ∈ Finset.range n, entC p q Ψ (i + 1) i ⊙ (entC p q Ψ i i + entC p q Ψ (i + 1) (i + 1)) -
  ∑ a, sgn K (p a) • ((if (q : ℕ) = 0 then 0 else entR p q Ψ q a ⊙ entL p q Ψ a (q - 1)) +
    entR p q Ψ (q + 1) a ⊙ entL p q Ψ a q) +
  ∑ i ∈ Finset.range n, liftCoeff p q Ψ i • ∂ (entC p q Ψ (i + 1) i))

/-- **The fields `J`, `T`, `V` in the Drinfeld–Sokolov reduction.** -/
def hookField : Fin 3 → NegAlgebra p q Ψ := columnsTriple p q Ψ n + ![0, liftT p q Ψ, liftV p q Ψ]

end W1Infinity.BRST.Hook
