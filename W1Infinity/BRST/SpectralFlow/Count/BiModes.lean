module

public import W1Infinity.Boxes.Flow.FlowChains

/-!
# The modes and weights of the letters for two flows

For each of the two flows, the row letters omit the gaps of that flow. The two families of charged letters
omit the gaps on their respective sides. The allowed modes and their weights depend only on the two lists of
gaps and the index set `I`.
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools

section Letters

variable (I : Type u) {n k : ℕ} (g : Fin n → ℕ) (g' : Fin k → ℕ)

/-- **The letters of the two-sided table**: `t_j₍₋ᵢ₎` for the rows `j < n` of the left block if `γ_j + i` is not a gap
of `g`, `t_{n+r}₍₋ᵢ₎` for the rows `r < k` of the right block if `γ'_r + i` is not a gap of `g'`, `x_a₍₋w₋₁₎` if `w` is
not a gap of `g`, and `y_a₍₋ᵢ₎` if `i - 1` is not a gap of `g'`; all modes are negative. -/
def biModes : Set ((Fin (n + k) ⊕ (I ⊕ I)) × ℤ) := {x | x.2 < 0 ∧
  Sum.elim (fun s => Fin.addCases (motive := fun _ => Prop) (fun j => ∀ r, (gap g j : ℤ) - x.2 ≠ gap g r)
      (fun r => ∀ r', (gap g' r : ℤ) - x.2 ≠ gap g' r') s)
    (Sum.elim (fun _ => ∀ r, -x.2 - 1 ≠ (gap g r : ℤ)) fun _ => ∀ r, -x.2 - 1 ≠ (gap g' r : ℤ)) x.1}

/-- **The weights of the letters**: `t_s₍₋ᵢ₎` and `y_a₍₋ᵢ₎` have the weight `i`, and `x_a₍₋w₋₁₎` the weight `w`. -/
def biFreeDeg : Fin (n + k) ⊕ (I ⊕ I) → ℤ → ℤ
  | .inl _, m => -m
  | .inr (.inl _), m => -m - 1
  | .inr (.inr _), m => -m

variable {I g g'}

/-- The letters `t_j₍ᵢ₎` of the left block in `biModes`: `i < 0`, and `γ_j - i` is not a gap of `g`. -/
theorem mem_biModes_castAdd {j : Fin n} {i : ℤ} :
    (.inl (Fin.castAdd k j), i) ∈ biModes I g g' ↔ i < 0 ∧ ∀ r, (gap g j : ℤ) - i ≠ gap g r := by
  simp only [biModes, Set.mem_ofPred_eq, Sum.elim_inl, Fin.addCases_left]

/-- The letters `t̄_r₍ᵢ₎ = t_{n+r}₍ᵢ₎` of the right block in `biModes`: `i < 0`, and `γ'_r - i` is not a gap of `g'`. -/
theorem mem_biModes_natAdd {r : Fin k} {i : ℤ} :
    (.inl (Fin.natAdd n r), i) ∈ biModes I g g' ↔ i < 0 ∧ ∀ r', (gap g' r : ℤ) - i ≠ gap g' r' := by
  simp only [biModes, Set.mem_ofPred_eq, Sum.elim_inl, Fin.addCases_right]

end Letters

end W1Infinity.BRST.Hook
