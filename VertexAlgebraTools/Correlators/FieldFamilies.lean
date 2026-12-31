module

public import VertexAlgebraTools.Correlators.Definition
public import VertexAlgebraTools.DifferentialOperators.FirstOrderFactors

import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Correlators of sums and of sequences of fields

Let `ε` be a linear functional on a vertex superalgebra. All correlators are formed with `ε`. The formulas contain no
signs, and the fields need not be even or odd.

* `corMulti`: the correlator as a multilinear function of the fields. `cor_smul_all`: the correlator of the fields
  `cᵢ bᵢ`. `cor_add`: the correlator of the fields `zᵢ + yᵢ` is the sum over all choices of one of the two terms at
  every point.
* `corFam ε f s`, for `s ∈ ℕⁿ`: the vacuum correlator of the fields `f i (s i)`, where a sequence `f i` of fields is
  given at every point `i`. So `corFam ε f` is a family of series, indexed by `s`.
* `firstOrderSteps_corFam_all`: the multiplication of such a family by factors `1` and `-q ∂ᵢ`
  (`VertexAlgebraTools.DifferentialOperators.FirstOrderFactors`) changes the sequences of fields. With the convention
  `f(-1) = 0` the factor `1` replaces the sequence `f(s)` by `f(s-1)`, and the factor `-q ∂ᵢ` replaces it by
  `f(s) - q T f(s-1)` (`modSeq`).
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra
open Ser

universe u v

variable {R : Type u} [CommRing R] [Algebra ℚ R] {V : Type v} [AddCommGroup V] [Module R V]
  [VertexSuperAlgebra R V] (ε : V →ₗ[R] R)

/-! ### Expansion of sums -/

/-- The correlator as a multilinear function of the fields. -/
def corMulti (n : ℕ) (v : V) : MultilinearMap (const R n) (fun _ : Fin n => V) (Ser R n) where
  toFun b := cor ε b v
  map_update_add' {inst} b i y z := by
    have e : inst = instDecidableEqFin n := Subsingleton.elim _ _
    subst e
    exact cor_update_add ε b i y z v
  map_update_smul' {inst} b i r y := by
    have e : inst = instDecidableEqFin n := Subsingleton.elim _ _
    subst e
    exact cor_update_smul ε b i r y v

/-- The correlator of multiples `cᵢ bᵢ` of the fields. -/
theorem cor_smul_all (ω : V →ₗ[R] R) {n : ℕ} (c : Fin n → R) (b : Fin n → V) (v : V) :
    cor ω (fun i => c i • b i) v = const R n (∏ i, c i) * cor ω b v := by
  rw [map_prod]
  exact (corMulti ω n v).map_smul_univ c b

/-- The correlator of sums of fields. -/
theorem cor_add {n : ℕ} (y z : Fin n → V) (v : V) : cor ε (fun i => z i + y i) v =
    ∑ χ : Fin n → Bool, cor ε (fun i => if χ i then z i else y i) v := by
  have h : cor ε (z + y) v = ∑ s : Finset (Fin n), cor ε (s.piecewise z y) v :=
    (corMulti ε n v).map_add_univ z y
  refine h.trans ?_
  refine Finset.sum_bij' (fun s _ => fun i => decide (i ∈ s))
    (fun χ _ => Finset.univ.filter fun i => χ i = true) (fun _ _ => Finset.mem_univ _)
    (fun _ _ => Finset.mem_univ _) (fun s _ => ?_) (fun χ _ => ?_) fun s _ => ?_
  · ext i; simp
  · funext i; simp
  · refine congrArg (fun b => cor ε b v) (funext fun i => ?_)
    simp [Finset.piecewise]

/-! ### Families of fields -/

section Steps

omit [CommRing R] [Algebra ℚ R] [Module R V] [VertexSuperAlgebra R V] in
/-- The sequence `0, f₀, f₁, …`. -/
def prependZero (f : ℕ → V) : ℕ → V
  | 0 => 0
  | s + 1 => f s

variable (R) in
/-- The sequence `f(s-1)` for `b = true`, and the sequence `f(s) - q T f(s-1)` for `b = false`, where `f(-1) = 0`. -/
def modSeq (q : R) (b : Bool) (f : ℕ → V) (s : ℕ) : V :=
  if b then prependZero f s else f s - q • T (𝕜 := R) (prependZero f s)

/-- The family of correlators of sequences of fields. -/
def corFam {n : ℕ} (f : Fin n → ℕ → V) (s : Fin n → ℕ) : Ser R n :=
  cor ε (fun i => f i (s i)) (vac (𝕜 := R))

/-- Lowering the index at the point `i` replaces the fields `U₀, U₁, …` at this point by `0, U₀, U₁, …`. -/
theorem lowerAt_corFam {n : ℕ} (f : Fin n → ℕ → V) (i : Fin n) :
    lowerAt i (corFam ε f) = corFam ε (Function.update f i (prependZero (f i))) := by
  funext s
  rw [lowerAt_apply]
  unfold corFam
  split
  · rename_i h
    refine (cor_eq_zero ε _ i ?_ _).symm
    rw [Function.update_self, h]; rfl
  · rename_i h
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h
    refine congrArg (fun b => cor ε b (vac (𝕜 := R))) (funext fun j => ?_)
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, Function.update_self, hk]; rfl
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]

/-- The factor for the point `i` changes only the fields at this point, by `modSeq`. -/
theorem firstOrderStepAt_corFam {n : ℕ} (q : R) (χ : Fin n → Bool) (f : Fin n → ℕ → V) (i : Fin n) :
    firstOrderStepAt D (const R n q) χ i (corFam ε f) =
      corFam ε (Function.update f i (modSeq R q (χ i) (f i))) := by
  unfold firstOrderStepAt
  cases h : χ i with
  | true =>
    rw [ite_eq_left rfl, lowerAt_corFam]
    rfl
  | false =>
    rw [ite_eq_right Bool.false_ne_true]
    funext s
    rw [derivAt_apply, lowerAt_corFam]
    unfold corFam
    -- expand the field at the point `i`
    have e : ∀ g : ℕ → V, (fun j => Function.update f i g j (s j)) =
        Function.update (fun j => f j (s j)) i (g (s i)) := fun g => by
      funext j
      by_cases hj : j = i
      · subst hj; rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    have e1 : modSeq R q false (f i) (s i) =
        f i (s i) + (-q) • T (𝕜 := R) (prependZero (f i) (s i)) := by
      unfold modSeq; rw [ite_eq_right Bool.false_ne_true]; module
    rw [e, e, e1, cor_update_add, cor_update_smul, cor_T, map_neg]
    have e2 : Function.update (fun j => f j (s j)) i (f i (s i)) = fun j => f j (s j) :=
      Function.update_eq_self i _
    rw [e2]
    ring

/-- Take the correlators with a sequence `f i` of fields at every point `i` (`corFam`), and multiply them by one factor
for every point `i` of a list without repetitions (`firstOrderSteps`): by `1` if `χ i = true`, and by `-q ∂ᵢ` if
`χ i = false`. This gives the correlators with other sequences of fields at the points of the list: `f i (s-1)` for the
factor `1`, and `f i (s) - q T f i (s-1)` for the factor `-q ∂ᵢ`, where `f i (-1) = 0` (`modSeq`). -/
theorem firstOrderSteps_corFam_all {n : ℕ} (q : R) (χ : Fin n → Bool) (f : Fin n → ℕ → V) : ∀ l :
    List (Fin n), l.Nodup →
    firstOrderSteps D (const R n q) χ l (corFam ε f) = corFam ε fun i => if i ∈ l then modSeq R q (χ i) (f i) else f i
  | [], _ => congrArg (corFam ε) (funext fun i => (ite_eq_right List.not_mem_nil).symm)
  | i :: l, hl => by
    have hi := (List.nodup_cons.mp hl).1
    rw [firstOrderSteps_cons, firstOrderSteps_corFam_all q χ f l (List.nodup_cons.mp hl).2, firstOrderStepAt_corFam]
    refine congrArg (corFam ε) (funext fun j => ?_)
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, ite_eq_right hi, ite_eq_left List.mem_cons_self]
    · rw [Function.update_of_ne hj]
      simp only [List.mem_cons, hj, false_or]

end Steps

end VertexAlgebraTools
