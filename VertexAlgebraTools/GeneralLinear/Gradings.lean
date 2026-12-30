module

public import VertexAlgebraTools.GeneralLinear.IrrationalLevel

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Graded vertex superalgebras with currents of `𝔤𝔩(M|L)`

`Graded X` is a grading of a vertex superalgebra `A` with currents `X` of `𝔤𝔩(M|L)` by conformal weights in `½ℕ`, with
finite dimensional weight spaces, for which the currents have the weight one and the matrix units `E_ii` have integral
eigenvalues. The weights are counted in units of `1/2`. The action of the currents on such an algebra is integrable
(`Graded.integrable`): for the increasing sequence of finite dimensional subspaces take the sums of the first weight
spaces. So the results of `GeneralLinear.IrrationalLevel` hold for `A`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.GeneralLinear

open VertexSuperAlgebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {𝕜 : Type*} [Field 𝕜] [Algebra ℚ 𝕜] {p : ι → Parity}
  {A : Type*} [AddCommGroup A] [Module 𝕜 A] [VertexSuperAlgebra 𝕜 A] {κ : InvariantForm (gl 𝕜 p)}
    (X : AffineCurrents κ A)

/-- **A grading of a vertex superalgebra with currents of `𝔤𝔩(M|L)`** by conformal weights, in units of `1/2`: the
weight spaces `gr 0, gr 1, gr 2, …` are finite dimensional, the product `x₍ₙ₎y` of vectors of the weights `d/2` and
`e/2` has the weight `(d + e)/2 - n - 1`, the currents have the weight one, and the zero modes of the currents `E_ii`
are diagonalizable with integral eigenvalues. -/
structure Graded where
  /-- The vectors of the weight `w/2`. -/
  gr : ℕ → Submodule 𝕜 A
  /-- The weight spaces are finite dimensional. -/
  fin : ∀ w, FiniteDimensional 𝕜 (gr w)
  /-- The weight spaces span the algebra. -/
  top : ⨆ w, gr w = ⊤
  /-- The weight of a product. -/
  prod_mem : ∀ (d e : ℕ) (n : ℤ) (x y : A), x ∈ gr d → y ∈ gr e → ∀ w : ℕ, (w : ℤ) = d + e - 2 * n - 2 →
    prod (𝕜 := 𝕜) n x y ∈ gr w
  /-- A product vanishes if its weight would be negative. -/
  prod_zero : ∀ (d e : ℕ) (n : ℤ) (x y : A), x ∈ gr d → y ∈ gr e → (d + e : ℤ) - 2 * n - 2 < 0 → prod (𝕜 := 𝕜) n x y = 0
  /-- The currents have the weight one. -/
  curr : ∀ a, X.X a ∈ gr 2
  /-- The zero modes of the currents `E_ii` are diagonalizable with integral eigenvalues. -/
  wt : ⨆ l, wtSpace X l = ⊤

namespace Graded

variable {X} (G : Graded X)

/-- The sum of the weight spaces of the weights `0, 1/2, …, w/2`. -/
def F (w : ℕ) : Submodule 𝕜 A := ⨆ i : Fin (w + 1), G.gr i

/-- The weight spaces are contained in the sums. -/
theorem gr_le {i w : ℕ} (h : i ≤ w) : G.gr i ≤ G.F w :=
  le_iSup (fun i : Fin (w + 1) => G.gr i) ⟨i, by omega⟩

/-- A subspace that contains the first weight spaces contains their sum. -/
theorem F_le {w : ℕ} {P : Submodule 𝕜 A} (h : ∀ i ≤ w, G.gr i ≤ P) : G.F w ≤ P :=
  iSup_le fun i => h i (by omega)

/-- The Sugawara vector has the weight two. -/
private theorem Ω_mem {κ' : InvariantForm (gl 𝕜 p)} (Y : InverseForm κ') : X.Ω Y ∈ G.gr 4 :=
  Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _
    (G.prod_mem 2 2 (-1) _ _ (G.curr a) (G.curr c) 4 (by norm_num))

/-- **A graded action of the currents is integrable.** -/
def integrable {κ' : InvariantForm (gl 𝕜 p)} (Y : InverseForm κ') : Integrable X (X.L Y) where
  F := G.F
  mono i j hij := G.F_le fun k hk => G.gr_le (hk.trans hij)
  fin w := by
    have : ∀ i : Fin (w + 1), FiniteDimensional 𝕜 (G.gr i) := fun i => G.fin i
    exact Submodule.finiteDimensional_iSup _
  exh := eq_top_iff.mpr (G.top ▸ iSup_le fun w => (G.gr_le le_rfl).trans (le_iSup G.F w))
  zero a w x hx := by
    have h : G.F w ≤ (G.F w).comap (prod (𝕜 := 𝕜) 0 (X.X a)) := G.F_le fun i hi y hy =>
      G.gr_le hi (G.prod_mem 2 i 0 _ _ (G.curr a) hy i (by push_cast; ring))
    exact h hx
  pos_zero a n x hx := by
    have h : G.F 0 ≤ LinearMap.ker (prod (𝕜 := 𝕜) ((n : ℤ) + 1) (X.X a)) := G.F_le fun i hi y hy =>
      G.prod_zero 2 i _ _ _ (G.curr a) hy (by push_cast; omega)
    exact h hx
  pos a n w x hx := by
    have h : G.F (w + 1) ≤ (G.F w).comap (prod (𝕜 := 𝕜) ((n : ℤ) + 1) (X.X a)) := G.F_le fun i hi y hy => by
      by_cases hneg : 2 * (n + 1) ≤ i
      · exact G.gr_le (by omega : i - 2 * (n + 1) ≤ w)
          (G.prod_mem 2 i _ _ _ (G.curr a) hy (i - 2 * (n + 1)) (by push_cast [Nat.cast_sub hneg]; ring))
      · change prod (𝕜 := 𝕜) ((n : ℤ) + 1) (X.X a) y ∈ G.F w
        rw [G.prod_zero 2 i _ _ _ (G.curr a) hy (by push_cast; omega)]
        exact Submodule.zero_mem _
    exact h hx
  L_mem w x hx := by
    have h : G.F w ≤ (G.F w).comap (X.L Y) := G.F_le fun i hi y hy =>
      G.gr_le hi (G.prod_mem 4 i 1 _ _ (G.Ω_mem Y) hy i (by push_cast; ring))
    exact h hx
  wt := G.wt

end Graded

end VertexAlgebraTools.GeneralLinear
