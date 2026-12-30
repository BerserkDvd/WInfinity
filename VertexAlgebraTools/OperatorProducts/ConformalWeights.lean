module

public import VertexAlgebraTools.OperatorProducts.AffineGlAndPairs
public import VertexAlgebraTools.Algebra.Eigenvectors
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.Data.Set.Finite.List

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Degrees and conformal weights

A degree function `δ : G → ℤ → ℤ` for which the relations of the mode algebra are homogeneous defines an operator
`degOp` on `Voa D` with `[degOp, a₍ₘ₎] = δ a m • a₍ₘ₎`. The words are eigenvectors, and the eigenvalue is the sum of the
degrees of the letters (`degOp_word`).

For example, let the generators have conformal weights such that the operator products are homogeneous (`Weight D`). The
weights are natural numbers in units of `1/scale`, where `scale` is the weight of the translation operator. So with
`scale = 2` half-integral conformal weights are possible, and a current has the weight `2` in these units. The operator
`degOp` for these weights is the energy operator (`Weight.energy`), and its eigenspaces are the weight spaces
(`Weight.wtSpace`).

* `Weight.iSup_wtSpace`: `Voa D` is the sum of the weight spaces for the weights `0, 1, 2, …`.
* `Weight.wtSpace_eq_span`: over a `ℚ`-algebra a weight space is spanned by the words in creation operators of this
  weight, and there are no vectors of negative weight (`Weight.eigenspace_eq_bot_of_neg`).
* `Weight.finite_wtSpace`, `Weight.wtSpace_zero`: over a `ℚ`-algebra, if there are finitely many generators, and if
  their weights and the weight of the translation operator are positive, then the weight spaces are finitely generated,
  and the space of weight zero is spanned by the vacuum.
* `glWeight`, `pairWeight`, `ghostWeight`: the weights of the currents of `gl(I)`, of the free pairs and of the ghosts.

*Source.* That a grading of the generators extends to the vertex algebra is Remark 1.21 of De Sole and Kac,
arXiv:math-ph/0511055.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra LinearOPE

namespace LinearOPE

variable {R G : Type*} [CommRing R] (D : LinearOPE R G)

/-! ### Degree operators -/

section Degree

variable {D} {δ : G → ℤ → ℤ} (h : ModeAlg.IsDegree R D fun a m => (δ a m : R))

/-- The operator that multiplies a word by its degree. -/
def degOp : D.Voa →ₗ[R] D.Voa := Voa.derOp h.isDer fun a _ hm =>
  smul_mem_vacIdeal D _ (mode_mem_vacIdeal D a hm)

/-- The degree operator annihilates the vacuum. -/
theorem degOp_vac : degOp h (Voa.vac D) = 0 := Voa.derOp_vac _ _

/-- The commutator of the degree operator with `a₍ₘ₎` is the degree of `a₍ₘ₎` times `a₍ₘ₎`. -/
theorem degOp_op (a : G) (m : ℤ) (v : D.Voa) :
    degOp h (Voa.op D a m v) = (δ a m : R) • Voa.op D a m v + Voa.op D a m (degOp h v) := by
  rw [degOp, Voa.derOp_op, map_smul]
  rfl

/-- The degree of a word. -/
def wordDeg (δ : G → ℤ → ℤ) (l : List (G × ℤ)) : ℤ := (l.map fun x => δ x.1 x.2).sum

/-- The empty word has the degree zero. -/
@[simp] theorem wordDeg_nil (δ : G → ℤ → ℤ) : wordDeg δ [] = 0 := rfl

/-- The degree of a word is the sum of the degrees of its letters. -/
@[simp] theorem wordDeg_cons (δ : G → ℤ → ℤ) (x : G × ℤ) (l : List (G × ℤ)) :
    wordDeg δ (x :: l) = δ x.1 x.2 + wordDeg δ l := by simp [wordDeg]

/-- A word is an eigenvector of the degree operator. -/
theorem degOp_word (l : List (G × ℤ)) : degOp h (Voa.word D l) = (wordDeg δ l : R) • Voa.word D l := by
  induction l with
  | nil => rw [Voa.word_nil, degOp_vac, wordDeg_nil, Int.cast_zero, zero_smul]
  | cons x l ih => rw [Voa.word_cons, degOp_op, ih, map_smul, ← add_smul, wordDeg_cons, Int.cast_add]

end Degree

/-! ### Conformal weights -/

/-- Conformal weights of the generators, in units of `1/scale`. They are compatible with the operator products: the
product `a₍ₙ₎b` has the weight `wt a + wt b - (n + 1) scale`. -/
structure Weight where
  /-- The weight of the translation operator. -/
  scale : ℕ
  /-- The weight of a generator. -/
  wt : G → ℕ
  /-- The weights of the generators in `a₍₀₎b`. -/
  lin : ∀ a b c, c ∈ (D.lin a b).support → wt c + scale = wt a + wt b
  /-- The product `a₍₀₎b` contains the vacuum only if it has the weight zero. -/
  simple : ∀ a b, wt a + wt b ≠ scale → D.simple a b = 0
  /-- The product `a₍₁₎b` is different from zero only if it has the weight zero. -/
  double : ∀ a b, wt a + wt b ≠ 2 * scale → D.double a b = 0

namespace Weight

variable {D} (w : Weight D)

/-- The weight of the mode `a₍ₘ₎`. -/
def deg (a : G) (m : ℤ) : ℤ := w.wt a - w.scale * (m + 1)

/-- The degrees of the modes given by weights are compatible with the commutation relations. -/
theorem isDegree : ModeAlg.IsDegree R D fun a m => (w.deg a m : R) where
  lin a b c m n hc := by
    rw [← Int.cast_add]
    congr 1
    have e := w.lin a b c hc
    simp only [deg]
    have e' : (w.wt c : ℤ) + w.scale = w.wt a + w.wt b := by exact_mod_cast e
    linear_combination e'
  const a b m n := by
    rw [LinearOPE.const, ← Int.cast_add]
    by_cases h1 : m + n = -1
    · rw [ite_eq_left h1, ite_eq_right (by omega), add_zero]
      by_cases e : w.wt a + w.wt b = w.scale
      · have e' : (w.wt a : ℤ) + w.wt b = w.scale := by exact_mod_cast e
        have : w.deg a m + w.deg b n = 0 := by
          simp only [deg]
          linear_combination e' - (w.scale : ℤ) * h1
        rw [this, Int.cast_zero, zero_mul]
      · rw [w.simple a b e, mul_zero]
    · rw [ite_eq_right h1, zero_add]
      by_cases h0 : m + n = 0
      · rw [ite_eq_left h0]
        by_cases e : w.wt a + w.wt b = 2 * w.scale
        · have e' : (w.wt a : ℤ) + w.wt b = 2 * w.scale := by exact_mod_cast e
          have : w.deg a m + w.deg b n = 0 := by
            simp only [deg]
            linear_combination e' - (w.scale : ℤ) * h0
          rw [this, Int.cast_zero, zero_mul]
        · rw [w.double a b e, mul_zero, mul_zero]
      · rw [ite_eq_right h0, mul_zero]

/-- The energy operator. -/
def energy : D.Voa →ₗ[R] D.Voa := degOp (δ := w.deg) w.isDegree

/-- The vacuum has the energy zero. -/
theorem energy_vac : w.energy (Voa.vac D) = 0 := degOp_vac _

/-- The commutator of the energy operator with `a₍ₘ₎`. -/
theorem energy_op (a : G) (m : ℤ) (v : D.Voa) :
    w.energy (Voa.op D a m v) = (w.deg a m : R) • Voa.op D a m v + Voa.op D a m (w.energy v) := degOp_op _ a m v

/-- A word is an eigenvector of the energy operator. -/
theorem energy_word (l : List (G × ℤ)) :
    w.energy (Voa.word D l) = (wordDeg w.deg l : R) • Voa.word D l := degOp_word _ l

/-- The weight of a creation mode. -/
private theorem deg_neg (a : G) {m : ℤ} (hm : m < 0) : w.deg a m = (w.wt a + w.scale * (-1 - m).toNat : ℕ) := by
  have e : ((-1 - m).toNat : ℤ) = -1 - m := Int.toNat_of_nonneg (by omega)
  push_cast
  rw [e, deg]
  ring

/-- The degree of a word in creation operators is not negative. -/
private theorem wordDeg_nonneg {l : List (G × ℤ)} (hl : ∀ x ∈ l, x.2 < 0) : 0 ≤ wordDeg w.deg l := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih =>
    rw [wordDeg_cons, w.deg_neg _ (hl x List.mem_cons_self)]
    exact add_nonneg (Int.natCast_nonneg _) (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))

/-- The creation words of weight `n`. -/
def words (n : ℕ) : Set (List (G × ℤ)) := {l | (∀ x ∈ l, x.2 < 0) ∧ wordDeg w.deg l = n}

/-- If all weights are positive, a word of the degree `n` has at most `n` letters, and its modes are bounded. -/
private theorem length_le_of_mem_words (hw : ∀ a, 0 < w.wt a) {n : ℕ} {l : List (G × ℤ)} (hl : l ∈ w.words n) :
    l.length ≤ n ∧ ∀ x ∈ l, 0 < w.scale → -(n : ℤ) - 1 ≤ x.2 := by
  induction l generalizing n with
  | nil => exact ⟨Nat.zero_le _, by simp⟩
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := hl
    have hx := h1 x List.mem_cons_self
    have hl' : ∀ y ∈ l, y.2 < 0 := fun y hy => h1 y (List.mem_cons_of_mem _ hy)
    rw [wordDeg_cons, w.deg_neg _ hx] at h2
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (w.wordDeg_nonneg hl')
    have h3 := ih (n := k) ⟨hl', hk⟩
    rw [hk] at h2
    have h4 : w.wt x.1 + w.scale * (-1 - x.2).toNat + k = n := by exact_mod_cast h2
    have h5 := hw x.1
    refine ⟨by rw [List.length_cons]; omega, fun y hy hs => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · have h6 : (-1 - y.2).toNat ≤ w.scale * (-1 - y.2).toNat := Nat.le_mul_of_pos_left _ hs
      omega
    · have := h3.2 y hy hs
      omega

/-- There are finitely many creation words of given weight. -/
private theorem finite_words [Finite G] (hw : ∀ a, 0 < w.wt a) (hs : 0 < w.scale) (n : ℕ) : (w.words n).Finite := by
  let f : G × Fin (n + 1) → G × ℤ := fun x => (x.1, -1 - (x.2 : ℤ))
  refine ((List.finite_length_le (G × Fin (n + 1)) n).image (List.map f)).subset fun l hl => ?_
  obtain ⟨h1, h2⟩ := w.length_le_of_mem_words hw hl
  refine ⟨l.map fun x => (x.1, ⟨min (-1 - x.2).toNat n, by omega⟩), by simpa using h1, ?_⟩
  rw [List.map_map]
  refine (List.map_congr_left (g := id) fun x hx => ?_).trans (List.map_id l)
  have h3 := h2 x hx hs
  have h4 := hl.1 x hx
  refine Prod.ext rfl ?_
  change -1 - ((min (-1 - x.2).toNat n : ℕ) : ℤ) = x.2
  omega

/-! ### The weight spaces -/

/-- The vectors of weight `n`. -/
def wtSpace (n : ℕ) : Submodule R D.Voa := Module.End.eigenspace w.energy (n : R)

/-- The weight spaces are the eigenspaces of the energy operator. -/
theorem mem_wtSpace {n : ℕ} {v : D.Voa} : v ∈ w.wtSpace n ↔ w.energy v = (n : R) • v :=
  Module.End.mem_eigenspace_iff

/-- The weight space `n` as the eigenspace for the integer `n`. -/
theorem eigenspace_intCast (n : ℕ) : Module.End.eigenspace w.energy ((n : ℤ) : R) = w.wtSpace n := by
  rw [Int.cast_natCast, wtSpace]

/-- The words in creation operators of all degrees span `Voa D`. -/
private theorem iSup_span_words : ⨆ n, Submodule.span R (Voa.word D '' w.words n) = ⊤ := by
  rw [eq_top_iff, ← Voa.span_word D, Submodule.span_le]
  rintro _ ⟨l, hl, rfl⟩
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (w.wordDeg_nonneg hl)
  exact Submodule.mem_iSup_of_mem n (Submodule.subset_span ⟨l, ⟨hl, hn⟩, rfl⟩)

/-- The words of the degree `n` span a subspace of the weight space `n`. -/
private theorem span_words_le (n : ℕ) : Submodule.span R (Voa.word D '' w.words n) ≤ w.wtSpace n := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨l, hl, rfl⟩
  exact w.mem_wtSpace.mpr (by rw [energy_word, hl.2, Int.cast_natCast])

/-- **`Voa D` is the sum of the weight spaces.** -/
theorem iSup_wtSpace : ⨆ n, w.wtSpace n = ⊤ :=
  eq_top_iff.mpr (w.iSup_span_words.ge.trans (iSup_mono w.span_words_le))

/-- Over a field the eigenvalues of the energy operator are natural numbers. -/
theorem eigenspace_eq_bot {K G : Type*} [Field K] {D : LinearOPE K G} (w : Weight D) {c : K}
    (hc : ∀ n : ℕ, (n : K) ≠ c) : Module.End.eigenspace w.energy c = ⊥ :=
  eigenspace_eq_bot_of_iSup (fun _ => le_rfl) w.iSup_wtSpace hc

variable [Algebra ℚ R]

/-- Over a `ℚ`-algebra the creation words of weight `n` span the vectors of weight `n`. -/
theorem wtSpace_eq_span (n : ℕ) : w.wtSpace n = Submodule.span R (Voa.word D '' w.words n) := by
  have h : iSupIndep w.wtSpace := by
    simpa only [Function.comp_def, eigenspace_intCast] using
      (VertexAlgebraTools.iSupIndep_eigenspace (f := w.energy)).comp (f := fun n : ℕ => (n : ℤ)) Nat.cast_injective
  exact (congrFun ((h.le_iff_eq_of_iSup_eq_top w.iSup_span_words).mp w.span_words_le) n).symm

/-- Over a `ℚ`-algebra there are no vectors of negative weight. -/
theorem eigenspace_eq_bot_of_neg {n : ℤ} (hn : n < 0) : Module.End.eigenspace w.energy (n : R) = ⊥ := by
  have h : (⨆ (m : ℤ) (_ : m ≠ n), Module.End.eigenspace w.energy (m : R)) = ⊤ := top_unique
    (w.iSup_wtSpace.ge.trans (iSup_le fun k => (w.eigenspace_intCast k).ge.trans
      (le_iSup₂ (f := fun (m : ℤ) (_ : m ≠ n) => Module.End.eigenspace w.energy (m : R)) k (by omega))))
  exact disjoint_top.mp (h ▸ iSupIndep_def.mp VertexAlgebraTools.iSupIndep_eigenspace n)

/-- **The weight spaces are finitely generated**, if there are finitely many generators, if their weights are positive,
and if the weight `scale` of the translation operator is positive. -/
theorem finite_wtSpace [Finite G] (hw : ∀ a, 0 < w.wt a) (hs : 0 < w.scale) (n : ℕ) :
    Module.Finite R (w.wtSpace n) := by
  rw [wtSpace_eq_span]
  exact Module.Finite.span_of_finite R ((w.finite_words hw hs n).image _)

/-- **The vectors of weight zero are the multiples of the vacuum**, if the weights of the generators are positive. -/
theorem wtSpace_zero (hw : ∀ a, 0 < w.wt a) : w.wtSpace 0 = Submodule.span R {Voa.vac D} := by
  rw [wtSpace_eq_span]
  congr 1
  ext v
  constructor
  · rintro ⟨l, hl, rfl⟩
    have := (w.length_le_of_mem_words hw hl).1
    obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp this)
    rfl
  · rintro rfl
    exact ⟨[], ⟨by simp, rfl⟩, rfl⟩

end Weight

end LinearOPE

/-! ### Weights of the two systems -/

section Systems

variable {R : Type*} [CommRing R]

/-- The currents of `gl(I)` have weight one (two units of `1/2`). -/
def glWeight {I : Type*} [DecidableEq I] (p : I → Parity) (α β : R) : LinearOPE.Weight (glOPE p α β) where
  scale := 2
  wt _ := 2
  lin _ _ _ _ := rfl
  simple _ _ _ := rfl
  double _ _ h := absurd rfl h

/-- Free pairs of weight `1/2`. -/
def pairWeight {J : Type*} [DecidableEq J] (q : J → Parity) : LinearOPE.Weight (pairOPE R q) where
  scale := 2
  wt _ := 1
  lin _ _ _ h := by simp [pairOPE] at h
  simple _ _ h := absurd rfl h
  double _ _ _ := rfl

/-- Ghosts: `xⱼ = cⱼ` has weight zero and `yⱼ = bⱼ` weight one. -/
def ghostWeight {J : Type*} [DecidableEq J] (q : J → Parity) : LinearOPE.Weight (pairOPE R q) where
  scale := 2
  wt := Sum.elim (fun _ => 0) fun _ => 2
  lin _ _ _ h := by simp [pairOPE] at h
  simple a b h := by rcases a with i | i <;> rcases b with j | j <;> simp_all [pairOPE]
  double _ _ _ := rfl

end Systems

end VertexAlgebraTools
