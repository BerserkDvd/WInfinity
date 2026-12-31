module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.SetTheory.Cardinal.Order
public import VertexAlgebraTools.OperatorProducts.Straightening
public import Mathlib.LinearAlgebra.FreeModule.Basic

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The Poincaré-Birkhoff-Witt basis of `Voa D`

If the operator products `D` satisfy skew-symmetry and the Jacobi identity (`IsLie D`), the ordered words in the
creation operators `a₍ₘ₎`, `m < 0`, without repeated odd letters are a basis of `Voa D` over any commutative
`ℚ`-algebra (`basis`). In particular `Voa D` is a free module (`IsLie.free`), the vacuum is not zero
(`IsLie.vac_ne_zero`), and there is a linear functional that is one on the vacuum and vanishes on the image of the
creation operators (`IsLie.exists_counit`).

The operators `a₍ₘ₎` can be ordered by any linear order in which all creation operators come before the annihilation
operators `a₍ₘ₎`, `m ≥ 0` (`CreationFirst`). A linear order on the generators defines such an order: compare the modes
`m` first, and then the generators. One can also prescribe the order of some of the creation operators
(`exists_creationFirst`).

*Proof.* The modes form a Lie superalgebra with a central element (`IsLie.modes`). So one can bring every word into the
right order, and the ordered words span. For the linear independence one constructs functionals with given values on
the ordered words. Consider the functions on words that are compatible with all commutation relations (`compatible`).
The mode algebra acts on them by the insertion of a letter on the right (`shift`). So a compatible function `g` that
vanishes on all words that end with a mode `a₍ₘ₎`, `m ≥ 0`, defines a functional on `Voa D` with the value `g(w)` on the
word `w`, by the universal property of the vacuum module. By the diamond lemma every function on the ordered words
extends to a compatible function, and the condition on the last letter is preserved (`exists_functional`).

*Sources.* For Lie conformal superalgebras over `ℂ` this is Proposition 1.20 of De Sole and Kac, arXiv:math-ph/0511055;
for operator products that contain multiples of the vacuum see Theorem 3.9 and Example 3.12 of arXiv:math-ph/0312042.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

namespace LinearOPE

variable {R G : Type*} [CommRing R] (D : LinearOPE R G)

/-- The sign `(-1)^{|a||b|}`. -/
def sg (a b : G) : R := Parity.koszulSign R (D.par a) (D.par b)

/-- The operator products satisfy skew-symmetry and the Jacobi identity. So the linear parts are the bracket of a Lie
superalgebra, the vacuum terms of the simple poles are a two-cocycle, and the double poles are an invariant form. -/
structure IsLie : Prop where
  /-- The bracket is skew-symmetric. -/
  lin_skew : ∀ a b, D.lin b a = -D.sg a b • D.lin a b
  /-- The vacuum terms of the simple poles are skew-symmetric. -/
  simple_skew : ∀ a b, D.simple b a = -D.sg a b * D.simple a b
  /-- The vacuum terms of the double poles are symmetric. -/
  double_symm : ∀ a b, D.double b a = D.sg a b * D.double a b
  /-- The Jacobi identity. -/
  lin_jacobi : ∀ a b c, Finsupp.linearCombination R (fun x => D.lin x c) (D.lin a b) +
      (D.sg a b * D.sg a c) • Finsupp.linearCombination R (fun x => D.lin x a) (D.lin b c) =
      D.sg b c • Finsupp.linearCombination R (fun x => D.lin x b) (D.lin a c)
  /-- The Jacobi identity for the vacuum terms of the simple poles. -/
  simple_jacobi : ∀ a b c, Finsupp.linearCombination R (fun x => D.simple x c) (D.lin a b) +
      (D.sg a b * D.sg a c) * Finsupp.linearCombination R (fun x => D.simple x a) (D.lin b c) =
      D.sg b c * Finsupp.linearCombination R (fun x => D.simple x b) (D.lin a c)
  /-- The form given by the double poles is invariant. -/
  double_inv : ∀ a b c, Finsupp.linearCombination R (fun x => D.double x c) (D.lin a b) =
      (D.sg a b * D.sg a c) * Finsupp.linearCombination R (fun x => D.double x a) (D.lin b c)

/-- The letters of the mode algebra. A linear order on `G` gives the order of the letters by the mode first. -/
abbrev Letter (G : Type*) := ℤ ×ₗ G

/-- The letter `a₍ₘ₎`. -/
abbrev letter (a : G) (m : ℤ) : Letter G := toLex (m, a)

/-- A linear order of the letters in which the creation operators `a₍ₘ₎`, `m < 0`, come before the annihilation
operators `a₍ₘ₎`, `m ≥ 0`. -/
class CreationFirst (G : Type*) [LinearOrder (Letter G)] : Prop where
  /-- A letter that is larger than an annihilation operator is an annihilation operator. -/
  nonneg_of_le : ∀ x y : Letter G, x ≤ y → 0 ≤ (ofLex x).1 → 0 ≤ (ofLex y).1

/-- The order by the mode first has this property. -/
instance [LinearOrder G] : CreationFirst G where
  nonneg_of_le _ _ h hx := hx.trans (Prod.Lex.monotone_fst _ _ h)

/-- For every function `f` with values in an ordered set there is a linear order of the letters in which the creation
operators come first and are ordered by the values of `f`. -/
theorem exists_creationFirst {β : Type*} [LinearOrder β] (f : Letter G → β) :
    ∃ _ : LinearOrder (Letter G), CreationFirst G ∧
      ∀ x y : Letter G, (ofLex x).1 < 0 → (ofLex y).1 < 0 → f x < f y → x < y := by
  obtain ⟨γ, _, g, hg⟩ : ∃ (γ : Type _) (_ : LinearOrder γ) (g : Letter G → γ), Function.Injective g :=
    ⟨Letter G, WellOrderingRel.isWellOrder.linearOrder, id, Function.injective_id⟩
  let F : Letter G → Bool ×ₗ β ×ₗ γ := fun x => toLex (decide (0 ≤ (ofLex x).1), toLex (f x, g x))
  have hF : Function.Injective F := fun x y e => hg (congrArg (fun z => (ofLex (ofLex z).2).2) e)
  let _ : LinearOrder (Letter G) := LinearOrder.lift' F hF
  refine ⟨inferInstance, ⟨fun x y hxy hx => ?_⟩, fun x y hx hy hxy => ?_⟩
  · have h1 : decide (0 ≤ (ofLex x).1) ≤ decide (0 ≤ (ofLex y).1) := Prod.Lex.monotone_fst _ _ (hxy : F x ≤ F y)
    rw [decide_eq_true hx] at h1
    exact of_decide_eq_true (top_le_iff.mp h1)
  · change F x < F y
    simp only [F, Prod.Lex.toLex_lt_toLex, decide_eq_false (not_le.mpr hx), decide_eq_false (not_le.mpr hy),
      lt_irrefl, true_and, false_or]
    exact Or.inl hxy

variable {D}

/-- The invariance of the form given by the double poles, with another order of the arguments. -/
private theorem IsLie.double_inv' (h : IsLie D) (a b c : G) :
    Finsupp.linearCombination R (fun x => D.double x c) (D.lin a b) =
      -D.sg b c * Finsupp.linearCombination R (fun x => D.double x b) (D.lin a c) := by
  have e1 := h.double_inv a b c
  have e2 := h.double_inv a c b
  rw [h.lin_skew b c, map_smul, smul_eq_mul] at e2
  rw [e1, e2]
  have h1 : D.sg b c * D.sg b c = 1 := Parity.koszulSign_mul_self _ _ _
  linear_combination -(D.sg a b * D.sg a c) * Finsupp.linearCombination R (fun x => D.double x a) (D.lin b c) * h1

variable (D) in
/-- The bracket of two letters. -/
def modeBr (x y : Letter G) : (Letter G →₀ R) × R :=
  (Finsupp.mapDomain (fun c => letter c ((ofLex x).1 + (ofLex y).1)) (D.lin (ofLex x).2 (ofLex y).2),
    D.const (ofLex x).2 (ofLex y).2 (ofLex x).1 (ofLex y).1)

/-- The bracket of a combination of letters of mode `M` with a letter. -/
private theorem linComb_modeBr (l : G →₀ R) (M : ℤ) (z : Letter G) :
    Finsupp.linearCombination R (fun c => modeBr D c z) (Finsupp.mapDomain (fun c => letter c M) l) =
      (Finsupp.mapDomain (fun c => letter c (M + (ofLex z).1))
        (Finsupp.linearCombination R (fun c => D.lin c (ofLex z).2) l),
        (if M + (ofLex z).1 = -1 then Finsupp.linearCombination R (fun c => D.simple c (ofLex z).2) l else 0) +
          if M + (ofLex z).1 = 0 then (M : R) * Finsupp.linearCombination R (fun c => D.double c (ofLex z).2) l
          else 0) := by
  rw [Finsupp.linearCombination_mapDomain]
  refine Prod.ext ?_ ?_
  · refine (map_linComb (LinearMap.fst R (Letter G →₀ R) R) _ _).trans ?_
    exact (map_linComb (Finsupp.lmapDomain R R fun c => letter c (M + (ofLex z).1)) _ _).symm
  · refine (map_linComb (LinearMap.snd R (Letter G →₀ R) R) _ _).trans ?_
    change Finsupp.linearCombination R (fun c => D.const c (ofLex z).2 M (ofLex z).1) l = _
    simp only [const, Finsupp.linearCombination_apply]
    split_ifs with h1 h2 h2
    · omega
    · simp only [add_zero]
    · simp only [zero_add, Finsupp.mul_sum, smul_eq_mul]
      exact Finsupp.sum_congr fun c _ => mul_left_comm _ _ _
    · simp only [add_zero, smul_zero]
      exact Finset.sum_const_zero

/-- The Lie superalgebra of the modes. -/
def IsLie.modes (h : IsLie D) : LieData R (Letter G) where
  par x := D.par (ofLex x).2
  br := modeBr D
  par_br x y c hc := by
    classical
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
    exact D.lin_par _ _ d hd
  par_const x y hxy := D.const_par _ _ _ _ hxy
  skew x y := by
    refine Prod.ext ?_ ?_
    · change Finsupp.mapDomain _ _ = -_ • Finsupp.mapDomain _ _
      rw [h.lin_skew (ofLex x).2, Finsupp.mapDomain_smul, add_comm]
      rfl
    · change D.const _ _ _ _ = -_ * D.const _ _ _ _
      rw [const, const, h.simple_skew (ofLex x).2, h.double_symm (ofLex x).2, add_comm (ofLex y).1]
      change _ = -D.sg (ofLex x).2 (ofLex y).2 * _
      split_ifs with h1 h2 h2
      · omega
      · ring
      · have : ((ofLex y).1 : R) = -((ofLex x).1 : R) := by rw [← Int.cast_neg]; congr 1; omega
        rw [this]; ring
      · ring
  jacobi x y z := by
    change Finsupp.linearCombination R _ (Finsupp.mapDomain _ _) + (D.sg (ofLex x).2 (ofLex y).2 *
      D.sg (ofLex x).2 (ofLex z).2) • Finsupp.linearCombination R _ (Finsupp.mapDomain _ _) =
      D.sg (ofLex y).2 (ofLex z).2 • Finsupp.linearCombination R _ (Finsupp.mapDomain _ _)
    rw [linComb_modeBr, linComb_modeBr, linComb_modeBr, show (ofLex y).1 + (ofLex z).1 + (ofLex x).1 =
      (ofLex x).1 + (ofLex y).1 + (ofLex z).1 by ring, show (ofLex x).1 + (ofLex z).1 + (ofLex y).1 =
      (ofLex x).1 + (ofLex y).1 + (ofLex z).1 by ring]
    refine Prod.ext ?_ ?_
    · change Finsupp.mapDomain _ _ + _ • Finsupp.mapDomain _ _ = _ • Finsupp.mapDomain _ _
      rw [← Finsupp.mapDomain_smul, ← Finsupp.mapDomain_add, h.lin_jacobi, Finsupp.mapDomain_smul]
    · change (_ : R) + (_ : R) * (_ : R) = (_ : R) * (_ : R)
      have e1 := h.simple_jacobi (ofLex x).2 (ofLex y).2 (ofLex z).2
      have e2 := h.double_inv (ofLex x).2 (ofLex y).2 (ofLex z).2
      have e3 := h.double_inv' (ofLex x).2 (ofLex y).2 (ofLex z).2
      split_ifs with h1 h2 h2
      · omega
      · linear_combination e1
      · have h3 : ((ofLex z).1 : R) = -((ofLex x).1 : R) - (ofLex y).1 := by
          rw [← Int.cast_neg, ← Int.cast_sub]; congr 1; omega
        push_cast
        rw [h3]
        linear_combination ((ofLex x).1 : R) * e2 + ((ofLex y).1 : R) * e3
      · ring

/-! ### Words of letters -/

section Words

/-- The operator `a₍ₘ₎` of a letter. -/
def lop (x : Letter G) : Module.End R D.Voa := Voa.op D (ofLex x).2 (ofLex x).1

variable (D) in
/-- The word of a list of letters. -/
def lword (l : List (Letter G)) : D.Voa := l.foldr (fun x v => lop x v) (Voa.vac D)

/-- A word of operators as a word of letters. -/
theorem word_eq_lword (l : List (G × ℤ)) : Voa.word D l = lword D (l.map fun x => letter x.1 x.2) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [Voa.word_cons, ih]; rfl

/-- A word of letters as a word of operators. -/
theorem lword_eq_word (l : List (Letter G)) : lword D l = Voa.word D (l.map fun x => ((ofLex x).2, (ofLex x).1)) := by
  rw [word_eq_lword, List.map_map]
  exact congrArg (lword D) (List.map_id l).symm

/-- The words satisfy the commutation relations at every place. -/
theorem lword_pair (p q : List (Letter G)) (x y : Letter G) : lword D (p ++ x :: y :: q) =
    D.sg (ofLex x).2 (ofLex y).2 • lword D (p ++ y :: x :: q) + LieData.put (lword D) p q (modeBr D x y) := by
  rw [LieData.put_apply, modeBr, Finsupp.linearCombination_mapDomain]
  induction p with
  | nil => exact (Voa.op_op D _ _ _ _ _).trans (add_assoc _ _ _)
  | cons a p ih =>
    refine (congrArg (lop a) ih).trans ?_
    rw [map_add, map_smul, map_add, map_smul, map_linComb]
    rfl

end Words

/-! ### Functionals -/

section Functional

variable (D) in
/-- The functions on words that are compatible with all commutation relations. -/
private def compatible : Submodule R (List (Letter G) → R) where
  carrier := {g | ∀ p q x y, g (p ++ x :: y :: q) =
    D.sg (ofLex x).2 (ofLex y).2 * g (p ++ y :: x :: q) + LieData.put g p q (modeBr D x y)}
  zero_mem' p q x y := by
    rw [LieData.put_apply]
    simp only [Pi.zero_apply, linComb_eq_zero fun _ : Letter G => (rfl : (0 : R) = 0), mul_zero, smul_zero,
      add_zero]
  add_mem' {g g'} hg hg' p q x y := by
    have h1 := hg p q x y
    have h2 := hg' p q x y
    rw [LieData.put_apply] at h1 h2 ⊢
    simp only [Pi.add_apply, Finsupp.linearCombination_apply, smul_add, Finsupp.sum_add] at h1 h2 ⊢
    rw [h1, h2]
    ring
  smul_mem' r g hg p q x y := by
    have h1 := hg p q x y
    rw [LieData.put_apply] at h1 ⊢
    have h2 : Finsupp.linearCombination R (fun c => (r • g) (p ++ c :: q)) (modeBr D x y).1 =
        r • Finsupp.linearCombination R (fun c => g (p ++ c :: q)) (modeBr D x y).1 := by
      rw [← linComb_smul]; rfl
    rw [h2]
    simp only [Pi.smul_apply, smul_eq_mul] at h1 ⊢
    rw [h1]
    ring

/-- The insertion of a letter on the right. -/
private def shift (x : Letter G) : Module.End R (compatible D) where
  toFun g := ⟨fun w => g.1 (w ++ [x]), fun p q y z => by
    have h := g.2 p (q ++ [x]) y z
    rw [LieData.put_apply] at h ⊢
    simpa only [List.append_assoc, List.cons_append] using h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The insertions of letters satisfy the relations of the mode algebra. -/
private theorem shift_satisfies : ModeAlg.Satisfies D fun a m => shift (D := D) (letter a m) := fun a b m n => by
  refine LinearMap.ext fun g => Subtype.ext (funext fun w => ?_)
  have h := g.2 w [] (letter a m) (letter b n)
  rw [LieData.put_apply] at h
  let E : Module.End R (compatible D) →ₗ[R] R :=
    (LinearMap.proj w).comp ((compatible D).subtype.comp (LinearMap.applyₗ g))
  have h1 : ((Finsupp.linearCombination R (fun c => shift (D := D) (letter c (m + n))) (D.lin a b)) g).1 w =
      Finsupp.linearCombination R (fun c => g.1 (w ++ [c])) (modeBr D (letter a m) (letter b n)).1 := by
    rw [modeBr, Finsupp.linearCombination_mapDomain]
    exact map_linComb E (fun c => shift (D := D) (letter c (m + n))) (D.lin a b)
  have h2 : ∀ (x : Letter G) (g : compatible D) (w : List (Letter G)), (shift x g).1 w = g.1 (w ++ [x]) :=
    fun _ _ _ => rfl
  simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp, Module.algebraMap_end_apply,
    Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, h2, h1, List.append_assoc,
    List.singleton_append]
  rw [h, List.append_nil, ← add_assoc]
  rfl

/-- A function on words that is compatible with the commutation relations and vanishes on the words ending with a mode
`a₍ₘ₎`, `m ≥ 0`, defines a functional on `Voa D`. -/
private theorem exists_of_compatible (g : compatible D) (hg : ∀ w a m, 0 ≤ m → g.1 (w ++ [letter a m]) = 0) :
    ∃ F : D.Voa →ₗ[R] R, ∀ l, F (lword D l) = g.1 l := by
  have h0 : ∀ a m, 0 ≤ m → shift (letter a m) g = 0 := fun a m hm => Subtype.ext (funext fun w => hg w a m hm)
  let Φ := Voa.orbitMap (shift_satisfies (D := D)) h0
  have h : ∀ l w : List (Letter G), (Φ (lword D l)).1 w = g.1 (w ++ l) := fun l => by
    induction l with
    | nil => intro w; rw [List.append_nil, show Φ (lword D []) = g from Voa.orbitMap_vac _ h0]
    | cons x l ih =>
      intro w
      rw [show Φ (lword D (x :: l)) = shift x (Φ (lword D l)) from Voa.orbitMap_op _ h0 _ _ _]
      refine (ih (w ++ [x])).trans ?_
      rw [List.append_assoc]; rfl
  exact ⟨(LinearMap.proj [] ∘ₗ (compatible D).subtype) ∘ₗ Φ, fun l => h l []⟩

end Functional

/-! ### The basis -/

section Basis

variable [Algebra ℚ R] [LinearOrder (Letter G)] (h : IsLie D)

include h

/-- The words that cannot be reduced: the letters are in weakly increasing order, and odd letters are not
repeated. -/
def IsNormal (l : List (Letter G)) : Prop := ¬Nonempty (h.modes.rules.Place l)

/-- The words that end with an annihilation operator `a₍ₘ₎`, `m ≥ 0`, are stable under reductions. -/
private theorem stable_last [CreationFirst G] : h.modes.rules.Stable fun w => ∃ (v : List (Letter G)) (x : Letter G),
    0 ≤ (ofLex x).1 ∧ w = v ++ [x] := by
  rintro p x y q t hr ⟨v, z, hz, e⟩ ht
  rcases List.eq_nil_or_concat q with rfl | ⟨q', u, rfl⟩
  · -- the reduced pair is at the end
    have e1 : p ++ [x] ++ [y] = v ++ [z] := by simpa using e
    obtain ⟨-, e2⟩ := List.append_inj' e1 rfl
    obtain rfl : y = z := by simpa using e2
    have hx : 0 ≤ (ofLex x).1 := by
      rcases hr with h1 | ⟨h1, -⟩
      · exact CreationFirst.nonneg_of_le _ _ h1.le hz
      · rwa [h1]
    rcases h.modes.mem_support_reduct ht with ⟨rfl, -⟩ | ⟨c, hc, rfl⟩ | ⟨-, hc⟩
    · exact ⟨p ++ [y], x, hx, by simp⟩
    · classical
      obtain ⟨d, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
      exact ⟨p, letter d ((ofLex x).1 + (ofLex y).1), add_nonneg hx hz, by simp⟩
    · exact absurd (D.const_eq_zero_of_nonneg _ _ hx hz) hc
  · refine ⟨p ++ t ++ q', u, ?_, by simp⟩
    have e1 : p ++ x :: y :: q' ++ [u] = v ++ [z] := by simpa using e
    obtain ⟨-, e2⟩ := List.append_inj' e1 rfl
    obtain rfl : u = z := by simpa using e2
    exact hz

/-- The nonempty words in creation operators are stable under reductions. -/
theorem stable_neg : h.modes.rules.Stable fun w => (∀ x ∈ w, (ofLex x).1 < 0) ∧ w ≠ [] := by
  rintro p x y q t hr ⟨hw, -⟩ ht
  have hx : (ofLex x).1 < 0 := hw x (by simp)
  have hy : (ofLex y).1 < 0 := hw y (by simp)
  have key : t ≠ [] ∧ ∀ z ∈ t, (ofLex z).1 < 0 := by
    rcases h.modes.mem_support_reduct ht with ⟨rfl, -⟩ | ⟨c, hc, rfl⟩ | ⟨-, hc⟩
    · exact ⟨by simp, by simp [hx, hy]⟩
    · classical
      obtain ⟨d, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
      exact ⟨by simp, by simpa using add_neg hx hy⟩
    · exact absurd (D.const_eq_zero_of_neg _ _ hx hy) hc
  refine ⟨fun z hz => ?_, by simp [key.1]⟩
  rcases List.mem_append.mp hz with hz | hz
  · rcases List.mem_append.mp hz with hz | hz
    · exact hw z (by simp [hz])
    · exact key.2 z hz
  · exact hw z (by simp [hz])

variable [CreationFirst G]

/-- **Functionals with given values on the ordered words.** Let `f` be a function on the words that vanishes on the
words that end with a mode `a₍ₘ₎`, `m ≥ 0`. There is a functional on `Voa D` with the value `f(l)` on every normal word
`l`. On an arbitrary word its value is given by the straightening rules. -/
theorem exists_functional (f : List (Letter G) → R) (hf : ∀ v x, 0 ≤ (ofLex x).1 → f (v ++ [x]) = 0) :
    ∃ F : D.Voa →ₗ[R] R, ∀ l, F (lword D l) = h.modes.rules.normal f l :=
  exists_of_compatible ⟨h.modes.rules.normal f, fun p q x y => h.modes.normal_pair f p q x y⟩ fun w a m hm =>
    h.modes.rules.normal_eq_zero f h.modes.confluent (stable_last h)
      (by rintro _ ⟨v, x, hx, rfl⟩ -; exact hf v x hx) _ ⟨w, letter a m, hm, rfl⟩

/-- The index set of the basis: the normal words in creation operators. -/
def NormalWord : Type _ := {l : List (Letter G) // (∀ x ∈ l, (ofLex x).1 < 0) ∧ IsNormal h l}

/-- **The normal words are linearly independent.** -/
theorem linearIndependent_normalWord : LinearIndependent R fun l : NormalWord h => lword D l.1 := by
  classical
  rw [linearIndependent_iff']
  intro s g hs i hi
  let f : List (Letter G) → R := fun w => if w = i.1 then 1 else 0
  have hf : ∀ v x, 0 ≤ (ofLex x).1 → f (v ++ [x]) = 0 := fun v x hx =>
    ite_eq_right fun e => absurd (i.2.1 x (by rw [← e]; simp)) (not_lt.mpr hx)
  obtain ⟨F, hF⟩ := exists_functional h f hf
  have hF' : ∀ j : NormalWord h, F (lword D j.1) = f j.1 := fun j =>
    (hF j.1).trans (h.modes.rules.normal_of_irreducible f j.2.2)
  have e := congrArg F hs
  rw [map_zero, map_sum, Finset.sum_eq_single_of_mem i hi] at e
  · rwa [map_smul, hF', smul_eq_mul, show f i.1 = 1 from ite_eq_left rfl, mul_one] at e
  · intro j _ hj
    rw [map_smul, hF', show f j.1 = 0 from ite_eq_right fun e => hj (Subtype.ext e), smul_zero]

omit [CreationFirst G] in
/-- The words are compatible with all reductions. -/
theorem lword_good (w : List (Letter G)) : h.modes.rules.Good (lword D) w := by
  rintro p x y q hr rfl
  have e := lword_pair (D := D) p q x y
  by_cases hxy : x = y
  · subst hxy
    have hx := (hr.resolve_left (lt_irrefl _)).2
    refine Eq.trans ?_ (h.modes.ev_red_self (lword D) p q x).symm
    change lword D _ = ratHalf R • LieData.put (lword D) p q (modeBr D x x)
    rw [show D.sg (ofLex x).2 (ofLex x).2 = -1 from
      (congrArg₂ _ hx hx).trans (Parity.koszulSign_odd_odd R)] at e
    linear_combination (norm := module) ratHalf R • e -
      ratHalf_add_ratHalf (R := R) • lword D (p ++ x :: x :: q)
  · exact e.trans (h.modes.ev_red_ne (lword D) p q hxy).symm

omit [CreationFirst G] in
/-- The normal words span. -/
theorem span_normalWord : ⊤ ≤ Submodule.span R (Set.range fun l : NormalWord h => lword D l.1) := by
  rw [← Voa.span_word D, Submodule.span_le]
  rintro _ ⟨l, hl, rfl⟩
  rw [word_eq_lword]
  set l' : List (Letter G) := l.map fun x => letter x.1 x.2
  by_cases h0 : l' = []
  · rw [h0]
    exact Submodule.subset_span ⟨⟨[], by simp, fun ⟨d⟩ => by simpa using congrArg List.length d.eq⟩, rfl⟩
  · have hl' : ∀ x ∈ l', (ofLex x).1 < 0 := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact hl y hy
    refine Submodule.span_mono ?_ (h.modes.rules.mem_span_of_good (lword_good h) (stable_neg h) l' ⟨hl', h0⟩)
    rintro _ ⟨v, ⟨⟨h1, -⟩, h2⟩, rfl⟩
    exact ⟨⟨v, h1, h2⟩, rfl⟩

/-- **The Poincaré-Birkhoff-Witt basis of `Voa D`**: the ordered words in the operators `a₍ₘ₎`, `m < 0`. -/
def basis : Module.Basis (NormalWord h) R D.Voa :=
  Module.Basis.mk (linearIndependent_normalWord h) (span_normalWord h)

/-- The basis vectors are the normal words, applied to the vacuum. -/
theorem basis_apply (l : NormalWord h) : basis h l = lword D l.1 := Module.Basis.mk_apply _ _ _

omit [CreationFirst G] in
/-- **Straightening.** Let `F` be a linear map on `Voa D`, let `g` be a function on words, and let `X` be a set of words
such that for every word `p x y q` in `X` with a reducible pair `x y`

* the word `p y x q` belongs to `X`, if `x ≠ y`;
* `g(p x y q) = (-1)^{|x||y|} g(p y x q) + F(p [x, y] q)`. For the proof of this equation one can assume that `F` has
  the value `g(v)` on all words `v` in `X` that are shorter than `p x y q`.

If `F` has the value `g(w)` on every normal word `w` in `X`, then this is true for all words `w` in `X`. -/
theorem eq_of_isNormal {M : Type*} [AddCommGroup M] [Module R M] (F : D.Voa →ₗ[R] M) (g : List (Letter G) → M)
    {X : List (Letter G) → Prop} (h1 : ∀ w, X w → IsNormal h w → F (lword D w) = g w)
    (h2 : ∀ p x y q, h.modes.rules.Red x y → X (p ++ x :: y :: q) →
      (∀ v, X v → v.length < (p ++ x :: y :: q).length → F (lword D v) = g v) → (x ≠ y → X (p ++ y :: x :: q)) ∧
        g (p ++ x :: y :: q) = D.sg (ofLex x).2 (ofLex y).2 • g (p ++ y :: x :: q) +
          F (LieData.put (lword D) p q (modeBr D x y)))
    (w : List (Letter G)) (hw : X w) : F (lword D w) = g w := by
  induction w using h.modes.rules.wf.induction with
  | h w ih =>
    by_cases hn : Nonempty (h.modes.rules.Place w)
    · obtain ⟨p, x, y, q, hr, rfl⟩ := hn
      obtain ⟨h3, h4⟩ := h2 p x y q hr hw fun v hv hl => ih v (Prod.Lex.left _ _ hl) hv
      have e := congrArg F (lword_pair (D := D) p q x y)
      rw [map_add, map_smul] at e
      by_cases hxy : x = y
      · -- a repeated odd letter: the difference of the two sides is equal to its negative
        subst hxy
        have hx := (hr.resolve_left (lt_irrefl _)).2
        rw [show D.sg (ofLex x).2 (ofLex x).2 = (-1 : R) from
          (congrArg₂ _ hx hx).trans (Parity.koszulSign_odd_odd R)] at e h4
        refine sub_eq_zero.mp (eq_zero_of_eq_neg (R := R) ?_)
        linear_combination (norm := module) e - h4
      · rw [e, h4, ih _ (h.modes.rank_swap p q (hr.resolve_right fun h => hxy h.1)) (h3 hxy)]
    · exact h1 w hw hn

omit [CreationFirst G] in
/-- A word is normal if and only if no letter is followed by a smaller letter, and no odd letter by itself. -/
theorem isNormal_iff (l : List (Letter G)) :
    IsNormal h l ↔ l.IsChain fun x y => ¬(y < x ∨ x = y ∧ D.par (ofLex x).2 = Parity.odd) := by
  rw [List.isChain_iff_forall_rel_of_append_cons_cons]
  exact ⟨fun hl x y p q e hr => hl ⟨⟨p, x, y, q, hr, e⟩⟩, fun hl ⟨d⟩ => hl d.eq d.red⟩

end Basis

section Counit

variable {R G : Type*} [CommRing R] [Algebra ℚ R] {D : LinearOPE R G} (h : IsLie D)

include h

/-- There is a functional that is one on the vacuum and zero on the image of the creation operators. -/
theorem IsLie.exists_counit : ∃ ε : D.Voa →ₗ[R] R, ε (Voa.vac D) = 1 ∧
    ∀ (a : G) (m : ℤ) (v : D.Voa), m < 0 → ε (Voa.op D a m v) = 0 := by
  let : LinearOrder G := WellOrderingRel.isWellOrder.linearOrder
  let f : List (Letter G) → R := fun l => if l = [] then 1 else 0
  obtain ⟨ε, hε⟩ := exists_functional h f fun v x _ => by simp [f]
  refine ⟨ε, (hε []).trans ((h.modes.rules.normal_of_irreducible f ?_).trans (ite_eq_left rfl)), fun a m v hm => ?_⟩
  · exact fun ⟨d⟩ => by simpa using congrArg List.length d.eq
  -- it is enough to consider the words, and the nonempty words of creation operators are stable under the reductions
  have hv : v ∈ Submodule.span R (Set.range fun l : NormalWord h => lword D l.1) :=
    span_normalWord h Submodule.mem_top
  refine (Submodule.span_le (p := LinearMap.ker (ε ∘ₗ Voa.op D a m))).mpr ?_ hv
  rintro _ ⟨l, rfl⟩
  refine (hε (letter a m :: l.1)).trans (h.modes.rules.normal_eq_zero f h.modes.confluent (stable_neg h)
    (fun w hw _ => ite_eq_right hw.2) _ ⟨List.forall_mem_cons.mpr ⟨hm, l.2.1⟩, List.cons_ne_nil _ _⟩)

/-- **The vacuum is not zero.** -/
theorem IsLie.vac_ne_zero [Nontrivial R] : Voa.vac D ≠ 0 := fun e => by
  obtain ⟨ε, h1, -⟩ := h.exists_counit
  rw [e, map_zero] at h1
  exact zero_ne_one h1

/-- **`Voa D` is a free module** over the base ring. -/
theorem IsLie.free : Module.Free R D.Voa := by
  obtain ⟨_, _, _⟩ := exists_creationFirst (G := G) (fun _ => (0 : ℕ))
  exact Module.Free.of_basis (basis h)

end Counit

end LinearOPE

end VertexAlgebraTools
