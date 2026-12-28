module

public import W1Infinity.BRST.Systems
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.Data.Set.Finite.List

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Degrees and conformal weights

A degree function `δ : G → ℤ → ℤ` for which the relations of the mode algebra are homogeneous defines an operator
`degOp` on `Voa D` with `[degOp, a₍ₘ₎] = δ a m • a₍ₘ₎`. The words are eigenvectors, and the eigenvalue is the sum of the
degrees of the letters (`degOp_word`). For example, let the generators have conformal weights such that the operator
products are homogeneous (`Weight D`). Then this gives the energy operator (`Weight.energy`). Its eigenspaces are the
weight spaces (`Weight.wtSpace`).

* `Weight.iSup_wtSpace`: over a field `Voa D` is the sum of the weight spaces for the weights `0, 1, 2, …`.
* `Weight.wtSpace_eq_span`: in characteristic zero a weight space is spanned by the words in creation operators of this
  weight.
* `Weight.finite_wtSpace`, `Weight.wtSpace_zero`: in characteristic zero, if there are finitely many generators, and if
  their weights and the weight of the translation operator are positive, then the weight spaces are finite dimensional,
  and the space of weight zero is spanned by the vacuum.
* `glWeight`, `pairWeight`, `ghostWeight`: the weights of the currents of `gl(I)`, of the free pairs and of the ghosts.
* `eq_zero_of_eigen`: a combination of eigenvectors of an operator over a commutative ring, whose eigenvalues differ
  from `c` by units, is not an eigenvector with the eigenvalue `c`, unless it is zero.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE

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

/-! ### Combinations of eigenvectors -/

section Eigen

/-- Integers different from zero are invertible in a `ℚ`-algebra. -/
theorem isUnit_intCast [Algebra ℚ R] {n : ℤ} (hn : n ≠ 0) : IsUnit (n : R) := by
  have h : IsUnit ((n : ℚ)) := isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hn)
  simpa using h.map (algebraMap ℚ R)

/-- If `v` is a combination of eigenvectors of `f` whose eigenvalues differ from `c` by units, then `f v = c v`
implies `v = 0`. -/
theorem eq_zero_of_eigen {V : Type*} [AddCommGroup V] [Module R V] {f : V →ₗ[R] V} {s : Set V} {c : R}
    (hf : ∀ x ∈ s, ∃ a : R, IsUnit (c - a) ∧ f x = a • x) {v : V} (hvs : v ∈ Submodule.span R s)
    (hv : f v = c • v) : v = 0 := by
  -- a product of the operators `f - a` annihilates every vector
  have key : ∀ x ∈ Submodule.span R s, ∃ P : Polynomial R, IsUnit (P.eval c) ∧
      Polynomial.aeval (R := R) (A := Module.End R V) f P x = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, hc, hn⟩ := hf x hx
      refine ⟨Polynomial.X - Polynomial.C n, by simpa using hc, ?_⟩
      rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, LinearMap.sub_apply, hn, Module.algebraMap_end_apply,
        sub_self]
    | zero => exact ⟨1, by simp, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨P, hP, hx⟩ := hx
      obtain ⟨Q, hQ, hy⟩ := hy
      refine ⟨P * Q, by rw [Polynomial.eval_mul]; exact hP.mul hQ, ?_⟩
      rw [map_add, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hy, map_zero, add_zero, ← mul_apply_eq_comp,
        ← map_mul, mul_comm, map_mul, mul_apply_eq_comp, hx, map_zero]
    | smul r x _ hx =>
      obtain ⟨P, hP, hx⟩ := hx
      exact ⟨P, hP, by rw [map_smul, hx, smul_zero]⟩
  obtain ⟨P, hP, h0⟩ := key v hvs
  exact hP.smul_eq_zero.mp ((Module.End.aeval_apply_of_mem_apply_eq_smul hv).symm.trans h0)

end Eigen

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

end Weight

end LinearOPE

/-! ### Eigenspaces that span -/

section Eigen

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {f : Module.End K V} {ι : Type*} {μ : ι → K}
  {S : ι → Submodule K V}

/-- If eigenvectors with distinct eigenvalues `μ i` span, they span the eigenspaces. -/
theorem eigenspace_eq_of_iSup (hμ : Function.Injective μ) (hS : ∀ i, S i ≤ f.eigenspace (μ i))
    (htop : ⨆ i, S i = ⊤) (i : ι) : f.eigenspace (μ i) = S i := by
  refine le_antisymm (fun x hx => ?_) (hS i)
  have hind := (f.eigenspaces_iSupIndep.comp hμ) i
  have h1 : x ∈ S i ⊔ ⨆ (j) (_ : j ≠ i), S j := by
    have h2 : (⊤ : Submodule K V) ≤ S i ⊔ ⨆ (j) (_ : j ≠ i), S j := by
      rw [← htop]
      refine iSup_le fun j => ?_
      by_cases e : j = i
      · exact e ▸ le_sup_left
      · exact (le_iSup₂ (f := fun j (_ : j ≠ i) => S j) j e).trans le_sup_right
    exact h2 Submodule.mem_top
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp h1
  have h3 : z ∈ f.eigenspace (μ i) := by
    have := sub_mem hx (hS i hy)
    rwa [add_sub_cancel_left] at this
  have h4 : z ∈ ⨆ (j) (_ : j ≠ i), f.eigenspace (μ j) := (iSup₂_mono fun j _ => hS j) hz
  have h5 : z = 0 := by
    have := hind.le_bot ⟨h3, h4⟩
    simpa using this
  rw [h5, add_zero]
  exact hy

/-- There are no other eigenvalues. -/
theorem eigenspace_eq_bot_of_iSup (hS : ∀ i, S i ≤ f.eigenspace (μ i)) (htop : ⨆ i, S i = ⊤) {c : K}
    (hc : ∀ i, μ i ≠ c) : f.eigenspace c = ⊥ := by
  have h1 := f.eigenspaces_iSupIndep c
  have h2 : (⊤ : Submodule K V) ≤ ⨆ (j) (_ : j ≠ c), f.eigenspace j := by
    rw [← htop]
    exact iSup_le fun i => (hS i).trans (le_iSup₂_of_le (μ i) (hc i) le_rfl)
  exact eq_bot_iff.mpr (h1.mono_right h2 |>.le_bot.trans' (le_inf le_rfl le_top))

end Eigen

namespace LinearOPE.Weight

variable {K G : Type*} [Field K] [CharZero K] {D : LinearOPE K G} (w : Weight D)

/-- The vectors of weight `n`. -/
def wtSpace (n : ℕ) : Submodule K D.Voa := Module.End.eigenspace w.energy (n : K)

omit [CharZero K] in
/-- The weight spaces are the eigenspaces of the energy operator. -/
theorem mem_wtSpace {n : ℕ} {v : D.Voa} : v ∈ w.wtSpace n ↔ w.energy v = (n : K) • v :=
  Module.End.mem_eigenspace_iff

omit [CharZero K] in
/-- A word of the degree `n` belongs to the weight space `n`. -/
private theorem word_mem_wtSpace {n : ℕ} {l : List (G × ℤ)} (hl : l ∈ w.words n) : Voa.word D l ∈ w.wtSpace n := by
  rw [mem_wtSpace, energy_word, hl.2, Int.cast_natCast]

omit [CharZero K] in
/-- The words in creation operators of all degrees span `Voa D`. -/
private theorem iSup_span_words : ⨆ n, Submodule.span K (Voa.word D '' w.words n) = ⊤ := by
  rw [eq_top_iff, ← Voa.span_word D, Submodule.span_le]
  rintro _ ⟨l, hl, rfl⟩
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (w.wordDeg_nonneg hl)
  exact Submodule.mem_iSup_of_mem n (Submodule.subset_span ⟨l, ⟨hl, hn⟩, rfl⟩)

omit [CharZero K] in
/-- The words of the degree `n` span a subspace of the weight space `n`. -/
private theorem span_words_le (n : ℕ) : Submodule.span K (Voa.word D '' w.words n) ≤ w.wtSpace n :=
  Submodule.span_le.mpr fun _ ⟨_, hl, e⟩ => e ▸ w.word_mem_wtSpace hl

/-- In characteristic zero the creation words of weight `n` span the vectors of weight `n`. -/
theorem wtSpace_eq_span (n : ℕ) : w.wtSpace n = Submodule.span K (Voa.word D '' w.words n) :=
  eigenspace_eq_of_iSup (μ := fun n : ℕ => (n : K)) Nat.cast_injective w.span_words_le w.iSup_span_words n

omit [CharZero K] in
/-- **`Voa D` is the sum of the weight spaces.** -/
theorem iSup_wtSpace : ⨆ n, w.wtSpace n = ⊤ :=
  eq_top_iff.mpr (w.iSup_span_words.ge.trans (iSup_mono w.span_words_le))

omit [CharZero K] in
/-- The eigenvalues of the energy operator are natural numbers. -/
theorem eigenspace_eq_bot {c : K} (hc : ∀ n : ℕ, (n : K) ≠ c) : Module.End.eigenspace w.energy c = ⊥ :=
  eigenspace_eq_bot_of_iSup w.span_words_le w.iSup_span_words hc

/-- **The weight spaces are finite dimensional.** -/
theorem finite_wtSpace [Finite G] (hw : ∀ a, 0 < w.wt a) (hs : 0 < w.scale) (n : ℕ) :
    Module.Finite K (w.wtSpace n) := by
  rw [wtSpace_eq_span]
  exact Module.Finite.span_of_finite K ((w.finite_words hw hs n).image _)

/-- **The vectors of weight zero are the multiples of the vacuum.** -/
theorem wtSpace_zero (hw : ∀ a, 0 < w.wt a) : w.wtSpace 0 = Submodule.span K {Voa.vac D} := by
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

end LinearOPE.Weight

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

end W1Infinity.BRST
