module

public import W1Infinity.BRST.Hook.ColumnTriples

import W1Infinity.BRST.Hook.NeighbourIdentities
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# The fields `J`, `T`, `V` for arbitrary currents

The fields `J`, `T`, `V` in the Drinfeld–Sokolov reduction are explicit elements `hookField p q Ψ i` of the affine
algebra of `𝔭`. Every column has a triple of fields. The fields `J`, `T`, `V` are the sum of the triples of all columns
in the sense of the coproduct formula of `W_{1+∞}` (`LevelLimit.join`), plus terms with currents of a negative degree in
`T` and `V`. This file contains the tools for the computation of their images under homomorphisms.

* `LevelLimit.join_assoc`, `Hook.joinAll_add`: **the coproduct formula is associative.** So the sum of the triples of
  `m + k` columns is the sum of the triples of the last `k` columns and of the first `m` columns.
* `LevelLimit.join_add_vec`: the coproduct formula for triples with additional terms in `T` and `V`.
* `Hook.blockTriple_of_isEmpty`: for `Ψ ≠ 0, 1` and an empty set `I` the triple for currents of `𝔤𝔩(1)` is the triple of
  a free boson.
* `Hook.fieldOf p q Ψ G`: the fields `J`, `T`, `V` for arbitrary vectors `G r s` in place of the hatted currents `Ê_rs`.
* `Hook.map_hookField_eq_fieldOf`: **for a homomorphism `f` the vectors `f(J)`, `f(T)`, `f(V)` are the fields for
  `G r s = f(Ê_rs)`.**
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE LevelLimit
open Finset (range)

variable {K : Type*} [Field K] [Algebra ℚ K] {W : Type*} [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W]

/-! ### Associativity of the coproduct formula -/

section Join

/-- The coproduct formula with the triple `0` of the level zero as the first factor. -/
private theorem join_zero_left (s χ : K) (t : Fin 3 → W) : join s 0 χ 0 t = t := by
  funext i
  fin_cases i <;> simp [join]

/-- **The coproduct formula is associative.** -/
theorem LevelLimit.join_assoc (s ψ₁ ψ₂ ψ₃ : K) (t₁ t₂ t₃ : Fin 3 → W) :
    join s ψ₁ (ψ₂ + ψ₃) t₁ (join s ψ₂ ψ₃ t₂ t₃) = join s (ψ₁ + ψ₂) ψ₃ (join s ψ₁ ψ₂ t₁ t₂) t₃ := by
  have : CharZero K := algebraRat.charZero K
  have h1 : oneHalf K = 1 / 2 := by rw [oneHalf, map_div₀, map_one, map_ofNat]
  have h2 : algebraMap ℚ K (1 / 12) = 1 / 12 := by rw [map_div₀, map_one, map_ofNat]
  funext i
  fin_cases i
  · exact (add_assoc _ _ _).symm
  · simp only [join, h1, Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, map_add]
    module
  · simp only [join, h1, h2, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_one, Matrix.cons_val_zero,
      map_add, map_sub, map_smul, LinearMap.add_apply]
    module

/-- **The sum of `m + k` triples** is the sum of the last `k` triples and of the first `m` triples in the sense of the
coproduct formula. -/
theorem Hook.joinAll_add (s : K) (ψ : ℕ → K) (t : ℕ → Fin 3 → W) (m : ℕ) : ∀ k, Hook.joinAll s ψ t (m + k) =
    join s (∑ i ∈ range k, ψ (m + i)) (∑ i ∈ range m, ψ i) (Hook.joinAll s (fun i => ψ (m + i)) (fun i => t (m + i)) k)
      (Hook.joinAll s ψ t m)
  | 0 => by rw [Finset.sum_range_zero]; exact (join_zero_left s _ _).symm
  | k + 1 => by
    rw [← Nat.add_assoc, Hook.joinAll, joinAll_add s ψ t m k, Finset.sum_range_add, add_comm (∑ i ∈ range m, ψ i),
      join_assoc, Finset.sum_range_succ_comm]
    rfl

/-- **The coproduct formula and additional terms in `T` and `V`.** If one adds `a`, `b` to the second and third field of
the first triple, and `a'`, `b'` to those of the second triple, then the sum changes by `a + a'` in the second field,
and by `b + b' + (s/2)(ψ ∂a' - χ ∂a)` in the third field. Here `ψ` and `χ` are the levels of the two triples. -/
theorem LevelLimit.join_add_vec (s ψ χ : K) (t t' : Fin 3 → W) (a b a' b' : W) :
    join s ψ χ (t + ![0, a, b]) (t' + ![0, a', b']) = join s ψ χ t t' + ![0, a + a',
      b + b' + (oneHalf K * s * ψ) • T (𝕜 := K) a' - (oneHalf K * s * χ) • T (𝕜 := K) a] := by
  funext i
  fin_cases i
  · simp [join]
  · simp only [join, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.add_apply, add_zero]
    module
  · simp only [join, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val, Matrix.cons_val_one, Matrix.cons_val_zero,
      Pi.add_apply, add_zero, map_add]
    module

/-- The sum of the first `m` triples depends only on these triples and their levels. -/
theorem Hook.joinAll_congr₂ {s : K} {ψ ψ' : ℕ → K} {t t' : ℕ → Fin 3 → W} : ∀ {m : ℕ}, (∀ i < m, ψ i = ψ' i) →
    (∀ i < m, t i = t' i) → Hook.joinAll s ψ t m = Hook.joinAll s ψ' t' m
  | 0, _, _ => rfl
  | m + 1, hψ, ht => by
    rw [Hook.joinAll, Hook.joinAll, hψ m (Nat.lt_succ_self m), ht m (Nat.lt_succ_self m),
      Hook.joinAll_congr₂ (fun i hi => hψ i (hi.trans (Nat.lt_succ_self m)))
        fun i hi => ht i (hi.trans (Nat.lt_succ_self m)),
      Finset.sum_congr rfl fun i hi => hψ i ((Finset.mem_range.mp hi).trans (Nat.lt_succ_self m))]

end Join

namespace Hook

/-! ### The triple of one column -/

section Block

variable {I : Type*} [Fintype I] (Ψ : K)

/-- For an empty set of indices and `Ψ ≠ 0, 1` the triple for currents of `𝔤𝔩(1)` is the triple of a free boson. -/
theorem blockTriple_of_isEmpty [IsEmpty I] (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1) (p : I → Parity) (F : Option I × Option I → W) :
    blockTriple p Ψ F = boson Ψ (-Ψ⁻¹ • F (none, none)) := by
  rw [← Neighbour.blockTriple_empty h0 h1 p (F (none, none))]
  exact congrArg _ (funext fun x => congrArg F (Subsingleton.elim _ _))

end Block

/-! ### The fields for arbitrary currents -/

section Fields

variable {I : Type*} [Fintype I] {n : ℕ}

/-- The current `G r s` for the rows `r = i`, `s = j` of the block, and zero if one of them does not exist. -/
def rowC (G : Row n I → Row n I → W) (i j : ℕ) : W :=
  if h : i < n ∧ j < n then G (.inl ⟨i, h.1⟩) (.inl ⟨j, h.2⟩) else 0

/-- The current `G r s` for a row `r = i` of the block and a row `s = a` of `I`, and zero if `i` does not exist. -/
def rowR (G : Row n I → Row n I → W) (i : ℕ) (a : I) : W := if h : i < n then G (.inl ⟨i, h⟩) (.inr a) else 0

/-- The current `G r s` for a row `r = a` of `I` and a row `s = i` of the block, and zero if `i` does not exist. -/
def rowL (G : Row n I → Row n I → W) (a : I) (i : ℕ) : W := if h : i < n then G (.inr a) (.inl ⟨i, h⟩) else 0

variable (p : I → Parity) (q : Fin n) (Ψ : K) (G : Row n I → Row n I → W)

/-- The additional term `-(1/Ψ) ∑_i G_{i+1,i}` in `T`, for arbitrary currents. -/
def liftTOf : W := -Ψ⁻¹ • ∑ i ∈ range n, rowC G (i + 1) i

/-- The additional terms in `V`, for arbitrary currents. The vector `G r s` takes the place of `Ê_rs` in `liftV`. -/
def liftVOf : W := -Ψ⁻¹ • (∑ i ∈ range n, rowC G (i + 2) i -
  ∑ i ∈ range n, prod (𝕜 := K) (-1) (rowC G (i + 1) i) (rowC G i i + rowC G (i + 1) (i + 1)) -
  ∑ a, sgn K (p a) • ((if (q : ℕ) = 0 then 0 else prod (𝕜 := K) (-1) (rowR G q a) (rowL G a (q - 1))) +
    prod (𝕜 := K) (-1) (rowR G (q + 1) a) (rowL G a q)) +
  ∑ i ∈ range n, liftCoeff p q Ψ i • T (𝕜 := K) (rowC G (i + 1) i))

/-- **The fields `J`, `T`, `V` for arbitrary currents**: the vector `G r s` takes the place of the hatted current
`Ê_rs` in the definition of `hookField`. -/
def fieldOf : Fin 3 → W :=
  joinAll (-(Ψ * (Ψ - 1))) (columnLevel p q Ψ) (tripleOf p q Ψ G) n + ![0, liftTOf Ψ G, liftVOf p q Ψ G]

variable [DecidableEq I]

/-- **The images of the fields `J`, `T`, `V`** under a homomorphism are the fields for the images of the hatted
currents. -/
theorem map_hookField_eq_fieldOf (f : VertexAlgHom K (NegAlgebra p q Ψ) W) (i : Fin 3) :
    f (hookField p q Ψ i) = fieldOf p q Ψ (fun r s => f (neg p q Ψ r s)) i := by
  have hC : ∀ i j, f (entC p q Ψ i j) = rowC (fun r s => f (neg p q Ψ r s)) i j := fun i j => by
    unfold entC rowC; split_ifs; exacts [rfl, map_zero f]
  have hR : ∀ i a, f (entR p q Ψ i a) = rowR (fun r s => f (neg p q Ψ r s)) i a := fun i a => by
    unfold entR rowR; split_ifs; exacts [rfl, map_zero f]
  have hL : ∀ a i, f (entL p q Ψ a i) = rowL (fun r s => f (neg p q Ψ r s)) a i := fun a i => by
    unfold entL rowL; split_ifs; exacts [rfl, map_zero f]
  have hif : ∀ v : NegAlgebra p q Ψ, f (if (q : ℕ) = 0 then 0 else v) = if (q : ℕ) = 0 then 0 else f v := fun v => by
    split_ifs; exacts [map_zero f, rfl]
  have hT : f (liftT p q Ψ) = liftTOf Ψ fun r s => f (neg p q Ψ r s) := by
    simp only [liftT, liftTOf, map_smul, map_sum, hC]
  have hV : f (liftV p q Ψ) = liftVOf p q Ψ fun r s => f (neg p q Ψ r s) := by
    simp only [liftV, liftVOf, map_smul, map_add, map_sub, map_sum, VertexAlgHom.map_prod, VertexAlgHom.map_T, hC, hR,
      hL, hif]
  change f (columnsTriple p q Ψ n i + ![0, liftT p q Ψ, liftV p q Ψ] i) = _ + _
  rw [map_add, map_columnsTriple]
  refine congrArg (_ + ·) ?_
  fin_cases i
  exacts [map_zero f, hT, hV]

end Fields

/-! ### Columns without rows of `I` -/

section OneRow

variable {I : Type*} [Fintype I] {n : ℕ} (p : I → Parity) (q : Fin n) {Ψ : K} (G : Row n I → Row n I → W)

/-- The triple of a column that contains no rows of `I` is the triple of a free boson. -/
theorem tripleOf_of_ne {i : ℕ} (hi : i < n) (h : i ≠ q) :
    tripleOf p q Ψ G i = boson Ψ (-Ψ⁻¹ • G (.inl ⟨i, hi⟩) (.inl ⟨i, hi⟩)) := by
  rw [tripleOf, ite_eq_right h, dite_eq_left hi]

/-- If `I` is empty and `Ψ ≠ 0, 1`, then the triple of every column is the triple of a free boson. -/
theorem tripleOf_of_isEmpty [IsEmpty I] (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1) {i : ℕ} (hi : i < n) :
    tripleOf p q Ψ G i = boson Ψ (-Ψ⁻¹ • G (.inl ⟨i, hi⟩) (.inl ⟨i, hi⟩)) := by
  by_cases h : i = q
  · subst h
    rw [tripleOf, ite_eq_left rfl, blockTriple_of_isEmpty Ψ h0 h1]
    rfl
  · exact tripleOf_of_ne p q G hi h

end OneRow

end Hook

end W1Infinity.BRST
