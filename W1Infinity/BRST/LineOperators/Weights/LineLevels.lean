module

public import W1Infinity.Boxes.Counting.Slices
public import W1Infinity.BRST.Hook.Reduction
public import VertexAlgebraTools.Representations.Morphisms

import VertexAlgebraTools.Representations.Existence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The boxes and the levels of the line spaces

Let `ρ` be a representation of contravariant type `l` of `𝔤𝔩(M|L)`, if `N = M`, or of `𝔤𝔩(M+n|L)`, if `N = M + n`, and
let `σ` be a representation of `𝔤𝔩(M|L)` of contravariant type `m`. The line space with these labels is compared with
the module of `W_{1+∞}` for the plane partitions with the legs `(∅, l, mᵗ)` that do not contain the box `(L, M, N)`.
This file contains the elementary facts on this box. The parameters are `(ε₁, ε₂, ε₃) = (1, -Ψ, Ψ - 1)`.

* `GlRep.IsContravariant.notMem`: the diagram `l` does not contain the cell with the numbers of the even and of the odd
  indices, which is `(M, L)` or `(M + n, L)`.
* `cosetBox_notMem_legs`, `hookBox_notMem_legs`: **the box `(L, M, N)` does not belong to the legs `(∅, l, mᵗ)`.**
* `sigma₃_mul_level`, `Hook.sigma₃_mul_hookLevel`: **the level `ψ` of the coset belongs to the box `(L, M, N)`**, that
  is `σ₃ψ = -h` for `h = L ε₁ + M ε₂ + N ε₃`.
* `count_rowParity`, `Hook.sdim_rows`: the numbers of the indices, and the superdimension, for `𝔤𝔩(M+n|L)`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open VertexAlgebraTools LinearOPE GeneratingFunctions W1Infinity.W1Inf

/-! ### The box outside of the legs -/

section Labels

variable {K : Type*} [Field K] {I J J' : Type*} [Fintype I] [DecidableEq I] {p : I → Parity}

/-- **The hook condition**: the diagram `l` of a representation of `𝔤𝔩(M|L)` of contravariant type `l` does not contain
the cell `(M, L)`. This is `GlRep.IsContravariant.inHook` in terms of the numbers `evenCount p = M`, `oddCount p = L`.
-/
theorem _root_.VertexAlgebraTools.GlRep.IsContravariant.notMem {ρ : GlRep K p J} {l : YoungDiagram}
    (h : ρ.IsContravariant l) :
    (evenCount p, oddCount p) ∉ l := h.inHook

/-- For representations `ρ`, `σ` of `𝔤𝔩(M|L)` of contravariant types `l`, `m` the box `(L, M, M)` does not belong to the
legs `(∅, l, mᵗ)`. -/
theorem cosetBox_notMem_legs {ρ : GlRep K p J} {σ : GlRep K p J'} {l m : YoungDiagram} (hρ : ρ.IsContravariant l)
    (hσ : σ.IsContravariant m) : cosetBox p ∉ (legs ![⊥, l, m.transpose]).boxes := fun h =>
  (mem_legs_bot_iff.mp h).elim hρ.notMem hσ.notMem

omit [DecidableEq I] in
/-- The numbers of the even and of the odd indices of `𝔤𝔩(M+n|L)` are `M + n` and `L`. -/
theorem count_rowParity (p : I → Parity) (n : ℕ) : evenCount (Hook.rowParity (n := n) p) = evenCount p + n ∧
    oddCount (Hook.rowParity (n := n) p) = oddCount p := by
  obtain ⟨h1, h2⟩ := count_even (I := Fin n)
  refine ⟨(evenCount_sum _ p).trans ?_, (oddCount_sum _ p).trans ?_⟩
  · rw [h1, Fintype.card_fin, add_comm]
  · rw [h2, zero_add]

/-- The diagram of a representation of `𝔤𝔩(M+n|L)` of contravariant type `l` does not contain the cell `(M + n, L)`. -/
theorem _root_.VertexAlgebraTools.GlRep.IsContravariant.notMem_rows {n : ℕ} {ρ : GlRep K (Hook.rowParity (n := n) p) J}
    {l : YoungDiagram}
    (h : ρ.IsContravariant l) : (evenCount p + n, oddCount p) ∉ l := by
  have h1 := h.notMem
  rwa [(count_rowParity p n).1, (count_rowParity p n).2] at h1

/-- For a representation `ρ` of `𝔤𝔩(M+n|L)` of contravariant type `l` and a representation `σ` of `𝔤𝔩(M|L)` of
contravariant type `m` the box `(L, M, M + n)` does not belong to the legs `(∅, l, mᵗ)`. -/
theorem hookBox_notMem_legs {n : ℕ} {ρ : GlRep K (Hook.rowParity (n := n) p) J} {σ : GlRep K p J'} {l m : YoungDiagram}
    (hρ : ρ.IsContravariant l) (hσ : σ.IsContravariant m) :
    Hook.hookBox p n ∉ (legs ![⊥, l, m.transpose]).boxes := fun h =>
  (mem_legs_bot_iff.mp h).elim hρ.notMem_rows hσ.notMem

end Labels

/-! ### The levels -/

section Levels

variable {K : Type*} [Field K] {I : Type*} [Fintype I]

/-- **The level for `N = M`**: for `Ψ ≠ 0, 1` the number `ψ = -(M - L)/(Ψ(Ψ - 1))` belongs to the box `(L, M, M)`, that
is `σ₃ψ = -h` for the weight `h` of this box. -/
theorem sigma₃_mul_level {p : I → Parity} {Ψ ψ : K} (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1)
    (hψ : ψ = -(sdim K p) / (Ψ * (Ψ - 1))) : sigma₃ 1 (-Ψ) * ψ + boxWeight 1 (-Ψ) (cosetBox p) = 0 := by
  have h2 := sub_ne_zero.mpr h1
  simp only [cosetBox, boxWeight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hψ, sdim_eq]
  unfold sigma₃ eps₃
  field_simp
  ring

/-- **The level for `N = M + n`**: for `Ψ ≠ 0, 1` the number `hookLevel p n Ψ = n/Ψ - (M - L)/(Ψ(Ψ - 1))` belongs to the
box `(L, M, M + n)`, that is `σ₃ψ = -h` for the weight `h` of this box. -/
theorem Hook.sigma₃_mul_hookLevel {Ψ : K} (p : I → Parity) (n : ℕ) (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1) :
    sigma₃ 1 (-Ψ) * hookLevel p n Ψ + boxWeight 1 (-Ψ) (hookBox p n) = 0 := by
  have h2 := sub_ne_zero.mpr h1
  simp only [hookBox, boxWeight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hookLevel, sdim_eq]
  unfold sigma₃ eps₃
  push_cast
  field_simp
  ring

/-- The superdimension of `𝔤𝔩(M+n|L)` is `n + (M - L)`. -/
theorem Hook.sdim_rows (p : I → Parity) (n : ℕ) : sdim K (rowParity (n := n) p) = n + sdim K p := by
  rw [sdim, Fintype.sum_sum_type]
  simp [rowParity, sdim, sgn]

end Levels

end W1Infinity.BRST
