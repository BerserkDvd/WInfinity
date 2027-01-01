module

public import W1Infinity.Boxes.Modules.DegenerateModules

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import VertexAlgebraTools.Algebra.YoungDiagrams
import W1Infinity.Yangian.Level.LevelTwo

/-!
# The charge and the conformal weight of the modules with three asymptotic Young diagrams

Let `Λ₁`, `Λ₂`, `Λ₃` be three Young diagrams (`Λ 0`, `Λ 1`, `Λ 2` in Lean), and let `v` be a highest weight vector of a
module of `W_{1+∞}` of level `ψ` on which the `ψ_n` have the eigenvalues `legsSeq` for these diagrams, for example the
highest weight vector of the irreducible module in `exists_irreducible_legs`. The base ring is a field that contains
`ℚ`, and `ε₁`, `ε₂`, `ε₃` are different from zero. There is no other condition on the parameters. Let `λᵢ = -σ₃ψ/εᵢ`,
and let the indices be taken modulo 3.

* `modeJ_zero_legs`: `J₀ v = -(|Λ₁|/ε₁ + |Λ₂|/ε₂ + |Λ₃|/ε₃) v` (`legsCharge`).
* `modeL_zero_legs`: `L₀ v = h v` (`legsWeight`), where

      h = ∑ᵢ ∑_{(p,q) ∈ Λᵢ} ((1 + λᵢ)/2 - (p εᵢ₊₁ + q εᵢ₊₂)/εᵢ) - (overlap).

  The overlap of the legs is a sum over all boxes: a box that belongs to `k ≥ 2` of the three legs contributes `k - 1`
  (`legsOverlap`). `legsOverlap_eq_sum` is a formula for the overlap in terms of the lengths of the rows and columns.

For one or two legs this is Procházka, arXiv:1512.07178, (5.45), with `ψ₂ = 2L₀`. See also Procházka and Rapčák,
arXiv:1711.06888, §2.4. Their Appendix D.2 explains the rule for several legs: the conformal weight is a regularized
number of boxes, and the boxes in the intersections must not be counted twice.

*Proof.* The set of the boxes of the legs is a disjoint union of infinite rows (`legsRows`). Let `i` be the direction
and `c` the first box of a row. The function of this row is, with `z = u - h_c`,

    z(z + εᵢ)/((z - εᵢ₊₁)(z - εᵢ₊₂)) = 1 - εᵢ₊₁εᵢ₊₂/u² + (σ₃ - 2h_c εᵢ₊₁εᵢ₊₂)/u³ + O(u⁻⁴)

(`LowCoeffs.row`). The coefficients of `u⁻²` and `u⁻³` are additive for products of such series (`LowCoeffs.mul`).
Multiplication by `(u + σ₃ψ)/u` and division by `σ₃` give the eigenvalues of `ψ₁ = J₀` and `ψ₂ = 2L₀` as sums over the
rows,

    p₁ = -∑ 1/εᵢ,        p₂ = ∑ (1 + λᵢ - 2h_c/εᵢ)

(`divisorSeq_rows_one`, `divisorSeq_rows_two`). There is one row over every cell `(p, q)` of the three diagrams
(`map_legsRows`), and `h_c/εᵢ = cᵢ + (p εᵢ₊₁ + q εᵢ₊₂)/εᵢ`. The sum of the numbers `cᵢ` over all rows is the overlap
(`sum_legsRows`). For `cᵢ` is the number of the boxes over the cell `(p, q)` that lie before the row, and these boxes
belong to other rows. A box that belongs to `k ≥ 1` of the legs lies over one cell of each of these `k` diagrams, and it
belongs to exactly one row. So it is counted `k - 1` times.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools VertexSuperAlgebra GeneratingFunctions W1Infinity.W1Inf
open PowerSeries (C X)

/-! ### Low coefficients -/

/-- `F = 1 + a X² + b X³ + O(X⁴)` -/
structure LowCoeffs {K : Type*} [Field K] (F : PowerSeries K) (a b : K) : Prop where
  /-- The constant term is one. -/
  zero : PowerSeries.coeff 0 F = 1
  /-- There is no linear term. -/
  one : PowerSeries.coeff 1 F = 0
  /-- The coefficient of `X²`. -/
  two : PowerSeries.coeff 2 F = a
  /-- The coefficient of `X³`. -/
  three : PowerSeries.coeff 3 F = b

namespace LowCoeffs

variable {K : Type*} [Field K] {F G : PowerSeries K} {a b a' b' : K}

/-- The coefficients of `X²` and `X³` are additive. -/
theorem mul (h : LowCoeffs F a b) (h' : LowCoeffs G a' b') : LowCoeffs (F * G) (a + a') (b + b') := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  obtain ⟨h0', h1', h2', h3'⟩ := h'
  constructor <;> simp only [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_cons, Finset.map_singleton, Finset.sum_singleton, Finset.map_cons,
    Function.Embedding.prodMap, Function.Embedding.coeFn_mk, Prod.map, Function.Embedding.refl_apply,
    Nat.succ_eq_add_one, Nat.reduceAdd, zero_add, h0, h1, h2, h3, h0', h1', h2', h3'] <;> ring

/-- The series `1`. -/
theorem of_one : LowCoeffs (1 : PowerSeries K) 0 0 := by
  constructor <;> simp [PowerSeries.coeff_one]

/-- The coefficients of `X²` and `X³` of a finite product. -/
theorem multiset_prod {α : Type*} (r : Multiset α) {F : α → PowerSeries K} {a b : α → K}
    (h : ∀ s ∈ r, LowCoeffs (F s) (a s) (b s)) :
    LowCoeffs (r.map F).prod (r.map a).sum (r.map b).sum := by
  induction r using Multiset.induction_on with
  | empty => simpa using of_one (K := K)
  | cons s r ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    exact (h s (Multiset.mem_cons_self s r)).mul (ih fun t ht => h t (Multiset.mem_cons_of_mem ht))

/-- The function of one row: `z(z + e)/((z - e')(z - e''))` with `z = u - h` and `e + e' + e'' = 0` is
`1 - e'e''/u² + (ee'e'' - 2he'e'')/u³ + O(u⁻⁴)`. -/
theorem row {e e' e'' : K} (he : e + e' + e'' = 0) (h : K) :
    LowCoeffs ((1 - C h * X) * (1 - C (h - e) * X) *
      (GeneratingFunctions.invOneSub (h + e') * GeneratingFunctions.invOneSub (h + e'')))
      (-(e' * e'')) (e * e' * e'' - 2 * h * e' * e'') := by
  obtain rfl : e = -e' - e'' := by linear_combination he
  constructor <;> simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, GeneratingFunctions.invOneSub,
    PowerSeries.coeff_X, sub_mul, mul_assoc] <;> ring

end LowCoeffs

section Rows

variable {K : Type*} [Field K] (ε₁ ε₂ : K)

/-- `εᵢεᵢ₊₁εᵢ₊₂ = σ₃`, with the indices of `ε₁`, `ε₂`, `ε₃` taken modulo 3. -/
theorem prod_eps_eq (i : Fin 3) : ![ε₁, ε₂, eps₃ ε₁ ε₂] i * ![ε₁, ε₂, eps₃ ε₁ ε₂] (i + 1) *
    ![ε₁, ε₂, eps₃ ε₁ ε₂] (i + 2) = sigma₃ ε₁ ε₂ := by
  fin_cases i <;> simp [sigma₃] <;> ring

/-- The low coefficients of the function of a union of rows, without the factor `(u + σ₃ψ)/u`. -/
theorem lowCoeffs_rows (r : Multiset (Fin 3 × Box)) :
    LowCoeffs ((((BoxSet.rowZeros r).map (boxWeight ε₁ ε₂)).map fun z => 1 - C z * X).prod *
        (((BoxSet.rowPoles r).map (boxWeight ε₁ ε₂)).map GeneratingFunctions.invOneSub).prod)
      (r.map fun s => -(![ε₁, ε₂, eps₃ ε₁ ε₂] (s.1 + 1) * ![ε₁, ε₂, eps₃ ε₁ ε₂] (s.1 + 2))).sum
      (r.map fun s => sigma₃ ε₁ ε₂ -
        2 * boxWeight ε₁ ε₂ s.2 * ![ε₁, ε₂, eps₃ ε₁ ε₂] (s.1 + 1) * ![ε₁, ε₂, eps₃ ε₁ ε₂] (s.1 + 2)).sum := by
  -- the function is the product of the functions of the rows
  have h0 : GeneratingFunctions.invOneSub (0 : K) = 1 := by
    simpa using GeneratingFunctions.one_sub_mul_invOneSub (0 : K)
  simp only [BoxSet.rowZeros, BoxSet.rowPoles, Multiset.map_cons, Multiset.map_bind, Multiset.prod_cons,
    Multiset.prod_bind, Multiset.insert_eq_cons, Multiset.map_singleton, Multiset.prod_singleton, boxWeight_zero, h0,
    one_mul, ← Multiset.prod_map_mul, boxWeight_add_single, boxWeight_add_compl]
  refine LowCoeffs.multiset_prod r fun s _ => ?_
  simpa only [prod_eps_eq] using LowCoeffs.row (eps_add_eps_add_eps ε₁ ε₂ s.1) (boxWeight ε₁ ε₂ s.2)

variable {ε₁ ε₂} (hσ : sigma₃ ε₁ ε₂ ≠ 0) (ψ : K) (r : Multiset (Fin 3 × Box))

include hσ

/-- The eigenvalue of `ψ₁` for a union of rows is `-∑ 1/εᵢ`, with one term for every row, where `i` is its direction. -/
theorem divisorSeq_rows_one : divisorSeq ε₁ ε₂ ψ ((BoxSet.rowZeros r).map (boxWeight ε₁ ε₂))
      ((BoxSet.rowPoles r).map (boxWeight ε₁ ε₂)) 1 =
    -(r.map fun s => (![ε₁, ε₂, eps₃ ε₁ ε₂] s.1)⁻¹).sum := by
  obtain ⟨-, h1, h2, -⟩ := lowCoeffs_rows ε₁ ε₂ r
  rw [divisorSeq, add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, h1, h2,
    mul_zero, add_zero, ← Multiset.sum_map_mul_left, ← Multiset.sum_map_neg]
  refine congrArg _ (Multiset.map_congr rfl fun s _ => ?_)
  have h4 := prod_eps_eq ε₁ ε₂ s.1
  have h5 : ![ε₁, ε₂, eps₃ ε₁ ε₂] s.1 ≠ 0 := fun h => hσ (by rw [← h4, h, zero_mul, zero_mul])
  field_simp
  linear_combination -h4

/-- The eigenvalue of `ψ₂` for a union of rows is `∑ (1 - σ₃ψ/εᵢ - 2h_c/εᵢ)`, with one term for every row, where `i` is
its direction and `c` its first box. -/
theorem divisorSeq_rows_two : divisorSeq ε₁ ε₂ ψ ((BoxSet.rowZeros r).map (boxWeight ε₁ ε₂))
      ((BoxSet.rowPoles r).map (boxWeight ε₁ ε₂)) 2 =
    (r.map fun s => 1 - ψ * sigma₃ ε₁ ε₂ / ![ε₁, ε₂, eps₃ ε₁ ε₂] s.1 -
      2 * boxWeight ε₁ ε₂ s.2 / ![ε₁, ε₂, eps₃ ε₁ ε₂] s.1).sum := by
  obtain ⟨-, -, h2, h3⟩ := lowCoeffs_rows ε₁ ε₂ r
  rw [divisorSeq, add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, h2, h3,
    ← Multiset.sum_map_mul_left, ← Multiset.sum_map_add, ← Multiset.sum_map_mul_left]
  refine congrArg _ (Multiset.map_congr rfl fun s _ => ?_)
  have h4 := prod_eps_eq ε₁ ε₂ s.1
  have h5 : ![ε₁, ε₂, eps₃ ε₁ ε₂] s.1 ≠ 0 := fun h => hσ (by rw [← h4, h, zero_mul, zero_mul])
  field_simp
  linear_combination (-(2 * boxWeight ε₁ ε₂ s.2) - ψ * sigma₃ ε₁ ε₂) * h4

end Rows

/-! ### The rows of the legs -/

/-- The overlap of the three legs: every box that belongs to `k ≥ 2` of them is counted `k - 1` times. This is a finite
sum, see `sum_legsRows`. -/
def legsOverlap (Λ : Fin 3 → YoungDiagram) : ℕ :=
  ∑ᶠ b : Box, ((Finset.univ.filter fun i : Fin 3 => (b (i + 1), b (i + 2)) ∈ Λ i).card - 1)

/-- There are `∑ g(x)` boxes `b` in the direction `i` over the cells `x` of the Young diagram `μ` with `bᵢ < g(x)`. -/
theorem finsum_boxes_over (i : Fin 3) (μ : YoungDiagram) (g : ℕ × ℕ → ℕ) :
    (Function.support fun b : Box =>
      if (b (i + 1), b (i + 2)) ∈ μ ∧ b i < g (b (i + 1), b (i + 2)) then 1 else 0).Finite ∧
    ∑ᶠ b : Box, (if (b (i + 1), b (i + 2)) ∈ μ ∧ b i < g (b (i + 1), b (i + 2)) then 1 else 0) =
      ∑ x ∈ μ.cells, g x := by
  classical
  obtain ⟨-, -, -, -, h1, h2, h3⟩ := BoxSet.fin_three_add i
  let β : (_ : ℕ × ℕ) × ℕ → Box := fun s l => if l = i then s.2 else if l = i + 1 then s.1.1 else s.1.2
  have hβ : ∀ s, β s i = s.2 ∧ β s (i + 1) = s.1.1 ∧ β s (i + 2) = s.1.2 := fun s => by simp [β, h1, h2, h3]
  let B : Finset Box := (μ.cells.sigma fun x => Finset.range (g x)).image β
  have hB : ∀ b : Box, b ∈ B ↔ (b (i + 1), b (i + 2)) ∈ μ ∧ b i < g (b (i + 1), b (i + 2)) := fun b => by
    simp only [B, Finset.mem_image, Finset.mem_sigma, Finset.mem_range, YoungDiagram.mem_cells]
    refine ⟨fun ⟨s, hs, e⟩ => ?_, fun h => ⟨⟨(b (i + 1), b (i + 2)), b i⟩, h, funext <|
      (BoxSet.forall_fin_three i).mpr (hβ _)⟩⟩
    rw [← e, (hβ s).1, (hβ s).2.1, (hβ s).2.2]
    exact hs
  have hinj : Function.Injective β := fun s s' e => by
    have e1 := congrFun e i; have e2 := congrFun e (i + 1); have e3 := congrFun e (i + 2)
    simp only [(hβ _).1, (hβ _).2.1, (hβ _).2.2] at e1 e2 e3
    exact Sigma.ext (Prod.ext e2 e3) (heq_of_eq e1)
  have hs : (Function.support fun b : Box => if (b (i + 1), b (i + 2)) ∈ μ ∧ b i < g (b (i + 1), b (i + 2)) then 1
      else 0) ⊆ B := fun b hb => (hB b).mpr (by simpa using hb)
  refine ⟨B.finite_toSet.subset hs, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hs, Finset.sum_congr rfl fun b hb => ite_eq_left ((hB b).mp hb),
    Finset.sum_const, smul_eq_mul, mul_one, Finset.card_image_of_injective _ hinj, Finset.card_sigma]
  exact Finset.sum_congr rfl fun x _ => Finset.card_range _

/-- The cells of the Young diagrams over which the rows of the legs lie. -/
theorem map_legsRows (Λ : Fin 3 → YoungDiagram) :
    (legsRows Λ).map (fun s => (s.1, s.2 (s.1 + 1), s.2 (s.1 + 2))) = ∑ i, (Λ i).cells.val.map (fun x => (i, x)) := by
  simp [legsRows, Fin.sum_univ_three]

/-- The distances of the first boxes of the rows from the coordinate planes add up to the overlap of the legs. -/
theorem sum_legsRows (Λ : Fin 3 → YoungDiagram) : ((legsRows Λ).map fun s => s.2 s.1).sum = legsOverlap Λ := by
  -- a box of the second leg below the first box of its row belongs to the first leg, and so on
  have key : ∀ b : Box, (Finset.univ.filter fun i : Fin 3 => (b (i + 1), b (i + 2)) ∈ Λ i).card - 1 =
      (if (b (1 + 1), b (1 + 2)) ∈ Λ 1 ∧ b 1 < (Λ 0).colLen (b (1 + 1), b (1 + 2)).1 then 1 else 0) +
        if (b (2 + 1), b (2 + 2)) ∈ Λ 2 ∧
          b 2 < max ((Λ 0).rowLen (b (2 + 1), b (2 + 2)).2) ((Λ 1).colLen (b (2 + 1), b (2 + 2)).1) then 1 else 0 := by
    intro b
    have h1 := YoungDiagram.mem_iff_lt_colLen (μ := Λ 0) (i := b 1) (j := b 2)
    have h2 := YoungDiagram.mem_iff_lt_rowLen (μ := Λ 0) (i := b 1) (j := b 2)
    have h3 := YoungDiagram.mem_iff_lt_colLen (μ := Λ 1) (i := b 2) (j := b 0)
    simp only [Finset.card_filter, Fin.sum_univ_three, (by decide : (0 : Fin 3) + 1 = 1),
      (by decide : (0 : Fin 3) + 2 = 2), (by decide : (1 : Fin 3) + 1 = 2), (by decide : (1 : Fin 3) + 2 = 0),
      (by decide : (2 : Fin 3) + 1 = 0), (by decide : (2 : Fin 3) + 2 = 1), lt_max_iff, ← h1, ← h2, ← h3]
    split_ifs <;> tauto
  rw [legsOverlap, finsum_congr key, finsum_add_distrib (finsum_boxes_over 1 _ fun x => (Λ 0).colLen x.1).1
    (finsum_boxes_over 2 _ fun x => max ((Λ 0).rowLen x.2) ((Λ 1).colLen x.1)).1,
    (finsum_boxes_over 1 _ fun x => (Λ 0).colLen x.1).2,
    (finsum_boxes_over 2 _ fun x => max ((Λ 0).rowLen x.2) ((Λ 1).colLen x.1)).2]
  simp [legsRows, Function.comp_def]

/-- **The overlap of the legs** `(ν, l, mᵗ)`: the sum of the lengths of the columns `r` of `ν` over the cells `(r, s)`
of `l`, and of the numbers `max(ν_r, l'_s)` over the cells `(r, s)` of `m`. Here `ν_r` is the length of the row `r` of
`ν`, and `l'_s` is the length of the column `s` of `l`. -/
theorem legsOverlap_eq_sum (ν l m : YoungDiagram) : legsOverlap ![ν, l, m.transpose] =
    ∑ x ∈ l.cells, ν.colLen x.1 + ∑ x ∈ m.cells, max (ν.rowLen x.1) (l.colLen x.2) := by
  rw [← sum_legsRows]
  refine Eq.trans ?_ (congrArg _ (sum_cells_transpose m fun x => max (ν.rowLen x.2) (l.colLen x.1)))
  simp [legsRows, Function.comp_def]

/-! ### Charge and conformal weight -/

section Weight

variable {K : Type*} [Field K] (ε₁ ε₂ ψ : K) (Λ : Fin 3 → YoungDiagram)

/-- The `U(1)` charge of the module with the asymptotic Young diagrams `Λ`: `-∑ᵢ |Λᵢ|/εᵢ`. -/
def legsCharge : K := -∑ i, ((Λ i).cells.card : K) / ![ε₁, ε₂, eps₃ ε₁ ε₂] i

/-- The conformal weight of the module with the asymptotic Young diagrams `Λ` at the level `ψ`: every box `(p, q)` of
the diagram in the direction `i` contributes `(1 + λᵢ)/2 - (pεⱼ + qεₖ)/εᵢ`, where `λᵢ = -σ₃ψ/εᵢ` and `j = i+1`,
`k = i+2` modulo 3, and the overlap of the legs is subtracted. -/
def legsWeight : K := ∑ i, ∑ x ∈ (Λ i).cells, ((1 - ψ * sigma₃ ε₁ ε₂ / ![ε₁, ε₂, eps₃ ε₁ ε₂] i) / 2 -
  (x.1 * ![ε₁, ε₂, eps₃ ε₁ ε₂] (i + 1) + x.2 * ![ε₁, ε₂, eps₃ ε₁ ε₂] (i + 2)) / ![ε₁, ε₂, eps₃ ε₁ ε₂] i) - legsOverlap Λ

/-- A sum over the rows of the legs is a sum over the cells of the three Young diagrams. -/
theorem sum_map_legsRows {A : Type*} [AddCommMonoid A] (g : Fin 3 × ℕ × ℕ → A) :
    ((legsRows Λ).map fun s => g (s.1, s.2 (s.1 + 1), s.2 (s.1 + 2))).sum = ∑ i, ∑ x ∈ (Λ i).cells, g (i, x) := by
  have h := congrArg (fun m => (m.map g).sum) (map_legsRows Λ)
  simp only [Multiset.map_map, Function.comp_def, Fin.sum_univ_three, Multiset.map_add, Multiset.sum_add] at h
  rw [h, Fin.sum_univ_three]
  rfl

variable {ε₁ ε₂} (hσ : sigma₃ ε₁ ε₂ ≠ 0)

include hσ

/-- The eigenvalue of `ψ₁` on the highest weight vector is the `U(1)` charge. -/
theorem legsSeq_one : legsSeq ε₁ ε₂ ψ Λ 1 = legsCharge ε₁ ε₂ Λ := by
  rw [legsSeq, divisorSeq_rows_one hσ, legsCharge, sum_map_legsRows Λ fun s => (![ε₁, ε₂, eps₃ ε₁ ε₂] s.1)⁻¹]
  simp [div_eq_mul_inv]

/-- The eigenvalue of `ψ₂` on the highest weight vector is twice the conformal weight. -/
theorem legsSeq_two (h20 : (2 : K) ≠ 0) : legsSeq ε₁ ε₂ ψ Λ 2 = 2 * legsWeight ε₁ ε₂ ψ Λ := by
  let g : Fin 3 × ℕ × ℕ → K := fun x => (1 - ψ * sigma₃ ε₁ ε₂ / ![ε₁, ε₂, eps₃ ε₁ ε₂] x.1) / 2 -
    (x.2.1 * ![ε₁, ε₂, eps₃ ε₁ ε₂] (x.1 + 1) + x.2.2 * ![ε₁, ε₂, eps₃ ε₁ ε₂] (x.1 + 2)) / ![ε₁, ε₂, eps₃ ε₁ ε₂] x.1
  have h3 : ∀ s : Fin 3 × Box, 1 - ψ * sigma₃ ε₁ ε₂ / ![ε₁, ε₂, eps₃ ε₁ ε₂] s.1 -
      2 * boxWeight ε₁ ε₂ s.2 / ![ε₁, ε₂, eps₃ ε₁ ε₂] s.1 =
        2 * (g (s.1, s.2 (s.1 + 1), s.2 (s.1 + 2)) - (s.2 s.1 : ℕ)) := fun s => by
    have h4 : ![ε₁, ε₂, eps₃ ε₁ ε₂] s.1 ≠ 0 := fun h => hσ (by rw [← prod_eps_eq ε₁ ε₂ s.1, h, zero_mul, zero_mul])
    have h5 : boxWeight ε₁ ε₂ s.2 = s.2 s.1 * ![ε₁, ε₂, eps₃ ε₁ ε₂] s.1 +
        (s.2 (s.1 + 1) * ![ε₁, ε₂, eps₃ ε₁ ε₂] (s.1 + 1) + s.2 (s.1 + 2) * ![ε₁, ε₂, eps₃ ε₁ ε₂] (s.1 + 2)) := by
      obtain ⟨i, c⟩ := s
      fin_cases i <;> simp [boxWeight] <;> ring
    simp only [g, h5]
    field_simp
    ring
  have h4 : ((legsRows Λ).map fun s => ((s.2 s.1 : ℕ) : K)).sum = legsOverlap Λ := by
    rw [← sum_legsRows, Nat.cast_multiset_sum, Multiset.map_map]
    rfl
  rw [legsSeq, divisorSeq_rows_two hσ, Multiset.map_congr rfl fun s _ => h3 s, Multiset.sum_map_mul_left,
    Multiset.sum_map_sub, sum_map_legsRows Λ g, h4, legsWeight]

end Weight

section Modules

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ : K} (hσ : sigma₃ ε₁ ε₂ ≠ 0) {Λ : Fin 3 → YoungDiagram}
  {M : Type*} [AddCommGroup M] [Module K M] [VertexModule K (W1Inf K ε₁ ε₂ ψ) M] {ω : ℕ → K} {v : M}
  (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) (hω : highestPsi ε₁ ε₂ ψ ω = legsSeq ε₁ ε₂ ψ Λ)

include hσ hv hω

/-- **The charge**: `J₀ v = -∑ᵢ |Λᵢ|/εᵢ · v` for the highest weight vector `v` of a module with the asymptotic Young
diagrams `Λ`. -/
theorem modeJ_zero_legs : modeJ ε₁ ε₂ ψ M 0 v = legsCharge ε₁ ε₂ Λ • v := by
  rw [← yangianPsi_one, hv.yangianPsi_apply, hω, legsSeq_one ψ Λ hσ]

/-- **The conformal weight** `legsWeight` of the highest weight vector of a module with the asymptotic Young diagrams
`Λ`. -/
theorem modeL_zero_legs : modeL ε₁ ε₂ ψ M 0 v = legsWeight ε₁ ε₂ ψ Λ • v := by
  have _ : CharZero K := algebraRat.charZero K
  have h := hv.yangianPsi_apply 2
  rw [hω, legsSeq_two ψ Λ hσ two_ne_zero, yangianPsi_two, LinearMap.smul_apply, mul_smul] at h
  exact smul_right_injective M (two_ne_zero (α := K)) h

end Modules

end W1Infinity
