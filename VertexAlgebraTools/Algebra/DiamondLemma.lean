module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Order.Prod.Lex.Basic

/-!
# The diamond lemma for two-letter rules

Let `red x y` be a linear combination of words, for every pair of letters with `Red x y`. A function `f` on words with
values in a module is *good* at a word `w` if `f w = ∑ₜ (red x y)(t) f(p t q)` for all ways to write `w = p x y q` with
`Red x y`. Suppose that all words in `p (red x y) q` have smaller rank than `p x y q`, and that the two reductions of
`p x y z q` with `Red x y`, `Red y z` have the same value for every function that is good at all smaller words
(`Confluent`). Then every function on the irreducible words extends to a function `normal f` that is good at all words
(`normal_good`, `normal_of_irreducible`).

*Proof.* The extension is defined by recursion on the rank: one chooses a place where the word can be reduced. The
value does not depend on the place. If the two pairs of letters overlap, this is the assumption `Confluent`. If they
are disjoint, one applies the induction hypothesis to the words in which one of the pairs is reduced.

*Source.* G. M. Bergman, *The diamond lemma for ring theory*, Adv. Math. 29 (1978), 178–218, Theorem 1.2. There the
rules replace words of any length in a free algebra. Here they replace words of two letters, and they act on functions
on the words with values in a module. The condition `Confluent` corresponds to the condition that the ambiguities are
resolvable relative to the order of the words. Related theorems of A. I. Shirshov (1962) and L. A. Bokut' (1976) are
described in A. V. Shepler and S. Witherspoon, *Poincaré-Birkhoff-Witt Theorems*, arXiv:1404.6497, Section 8.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

/-- Rewriting rules for two-letter words. -/
structure RewritingRules (R X : Type*) [CommRing R] where
  /-- The reducible pairs. -/
  Red : X → X → Prop
  /-- The reduction of a pair. -/
  red : X → X → List X →₀ R
  /-- The rank of a word. -/
  rank : List X → ℕ ×ₗ ℕ
  /-- A reduction decreases the rank. -/
  rank_lt : ∀ p x y q t, Red x y → t ∈ (red x y).support → rank (p ++ t ++ q) < rank (p ++ x :: y :: q)

namespace RewritingRules

variable {R X M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (S : RewritingRules R X) (f : List X → M)

/-- The value `∑ₜ l(t) f(p t q)`. -/
def ev (p q : List X) : (List X →₀ R) →ₗ[R] M := Finsupp.linearCombination R fun t => f (p ++ t ++ q)

/-- The value `ev` depends only on the values of the function at the words that occur. -/
private theorem ev_congr {g : List X → M} (p q : List X) {l : List X →₀ R}
    (h : ∀ t ∈ l.support, f (p ++ t ++ q) = g (p ++ t ++ q)) : ev (R := R) f p q l = ev (R := R) g p q l := by
  rw [ev, ev, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  exact Finsupp.sum_congr fun t ht => by rw [h t ht]

/-- The function is compatible with all reductions of the word `w`. -/
def Good (w : List X) : Prop :=
  ∀ p x y q, S.Red x y → w = p ++ x :: y :: q → f w = ev f p q (S.red x y)

/-- The two reductions of a word `p x y z q` agree for functions that are good at all smaller words. -/
def Confluent (M : Type*) [AddCommGroup M] [Module R M] : Prop :=
  ∀ (f : List X → M) (p q : List X) (x y z : X), S.Red x y → S.Red y z →
    (∀ w, S.rank w < S.rank (p ++ x :: y :: z :: q) → S.Good f w) →
    ev f p (z :: q) (S.red x y) = ev f (p ++ [x]) q (S.red y z)

/-- Reductions of disjoint pairs commute. -/
private theorem disjoint (p s q : List X) (x y z t : X) (h1 : S.Red x y) (h2 : S.Red z t)
    (ih : ∀ w, S.rank w < S.rank (p ++ x :: y :: s ++ z :: t :: q) → S.Good f w) :
    ev f p (s ++ z :: t :: q) (S.red x y) = ev f (p ++ x :: y :: s) q (S.red z t) := by
  have e1 : ∀ u ∈ (S.red x y).support, f (p ++ u ++ (s ++ z :: t :: q)) = ev f (p ++ u ++ s) q (S.red z t) :=
    fun u hu => by
      refine ih _ ?_ _ z t q h2 (by simp only [List.append_assoc])
      have := S.rank_lt p x y (s ++ z :: t :: q) u h1 hu
      simpa only [List.append_assoc, List.cons_append] using this
  have e2 : ∀ u ∈ (S.red z t).support, f (p ++ x :: y :: s ++ u ++ q) = ev f p (s ++ u ++ q) (S.red x y) :=
    fun u hu => by
      refine ih _ (S.rank_lt (p ++ x :: y :: s) z t q u h2 hu) p x y _ h1 ?_
      simp only [List.append_assoc, List.cons_append]
  calc
    ev f p (s ++ z :: t :: q) (S.red x y) = (S.red x y).sum fun u r => (S.red z t).sum fun v c =>
        r • c • f (p ++ u ++ s ++ v ++ q) := by
      rw [ev, Finsupp.linearCombination_apply]
      refine Finsupp.sum_congr fun u hu => ?_
      rw [e1 u hu, ev, Finsupp.linearCombination_apply, Finsupp.smul_sum]
    _ = (S.red z t).sum fun v c => (S.red x y).sum fun u r => r • c • f (p ++ u ++ s ++ v ++ q) :=
      Finsupp.sum_comm _ _ _
    _ = ev f (p ++ x :: y :: s) q (S.red z t) := by
      rw [ev, Finsupp.linearCombination_apply]
      refine Finsupp.sum_congr fun v hv => ?_
      rw [e2 v hv, ev, Finsupp.linearCombination_apply, Finsupp.smul_sum]
      refine Finsupp.sum_congr fun u _ => ?_
      rw [smul_comm]
      simp only [List.append_assoc]

/-- A place where the word `w` can be reduced: a decomposition `w = p x y q` such that the pair `x y` is reducible. -/
structure Place (w : List X) where
  /-- The part of the word before the pair. -/
  p : List X
  /-- The first letter of the pair. -/
  x : X
  /-- The second letter of the pair. -/
  y : X
  /-- The part of the word after the pair. -/
  q : List X
  /-- The pair is reducible. -/
  red : S.Red x y
  /-- The decomposition of the word. -/
  eq : w = p ++ x :: y :: q

/-- Comparison of two reductions of a word, if the place of the second one is to the right of the first one. -/
private theorem compare_right (hc : S.Confluent M) (p q s t : List X) (x y z u : X) (h1 : S.Red x y) (h2 : S.Red z u)
    (e : x :: y :: q = s ++ z :: u :: t) (ih : ∀ w, S.rank w < S.rank (p ++ x :: y :: q) → S.Good f w) :
    ev f p q (S.red x y) = ev f (p ++ s) t (S.red z u) := by
  match s with
  | [] =>
    simp only [List.nil_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    rw [List.append_nil]
  | [a] =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact hc f p t _ _ _ h1 h2 ih
  | a :: b :: s =>
    simp only [List.cons_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact S.disjoint f p s t _ _ _ _ h1 h2 (by simpa only [List.append_assoc, List.cons_append] using ih)

/-- Two reductions of a word have the same value, if all words of smaller rank are good. -/
private theorem compare (hc : S.Confluent M) {w : List X} (d e : S.Place w)
    (ih : ∀ v, S.rank v < S.rank w → S.Good f v) : ev f d.p d.q (S.red d.x d.y) = ev f e.p e.q (S.red e.x e.y) := by
  obtain ⟨p, x, y, q, h1, rfl⟩ := d
  obtain ⟨p', z, u, t, h2, h⟩ := e
  dsimp only
  rcases List.append_eq_append_iff.mp h with ⟨s, rfl, hs⟩ | ⟨s, rfl, hs⟩
  · exact S.compare_right f hc p q s t x y z u h1 h2 hs ih
  · rw [h] at ih
    exact (S.compare_right f hc p' t s q z u x y h2 h1 hs ih).symm

/-! ### The extension to all words -/

/-- The order of the words by their rank is well founded. -/
theorem wf : WellFounded fun v w : List X => S.rank v < S.rank w :=
  InvImage.wf S.rank (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf

open Classical in
/-- One step of the recursion: the value at a reducible word is the value of one of its reductions, and the value at an
irreducible word is the value of `f`. -/
def step (w : List X) (rec : ∀ v, S.rank v < S.rank w → M) : M :=
  if h : Nonempty (S.Place w) then
    ev (fun v => if hv : S.rank v < S.rank w then rec v hv else 0) (Classical.choice h).p (Classical.choice h).q
      (S.red (Classical.choice h).x (Classical.choice h).y)
  else f w

/-- The extension of the values of `f` on irreducible words to all words. -/
def normal : List X → M := S.wf.fix (C := fun _ => M) (S.step f)

/-- The extension `normal f` has the value `f w` at an irreducible word `w`. -/
theorem normal_of_irreducible {w : List X} (h : ¬Nonempty (S.Place w)) : S.normal f w = f w := by
  rw [normal, WellFounded.fix_eq, step, dite_eq_right h]

/-- The value of `normal f` at a reducible word is the value of one of its reductions. -/
private theorem normal_chosen {w : List X} (h : Nonempty (S.Place w)) :
    ∃ d : S.Place w, S.normal f w = ev (S.normal f) d.p d.q (S.red d.x d.y) := by
  refine ⟨Classical.choice h, ?_⟩
  conv_lhs => rw [normal, WellFounded.fix_eq, step, dite_eq_left h]
  refine ev_congr _ _ _ fun t ht => ?_
  have hd := S.rank_lt (Classical.choice h).p _ _ (Classical.choice h).q t (Classical.choice h).red ht
  rw [← (Classical.choice h).eq] at hd
  rw [dite_eq_left hd]
  rfl

/-- **The diamond lemma.** If the rules are confluent, the extension `normal f` is compatible with all reductions of all
words. -/
theorem normal_good (hc : S.Confluent M) (w : List X) : S.Good (S.normal f) w := by
  induction w using S.wf.induction with
  | h w ih =>
    intro p x y q hr e
    let d : S.Place w := ⟨p, x, y, q, hr, e⟩
    obtain ⟨c, hc'⟩ := S.normal_chosen f ⟨d⟩
    exact hc'.trans (S.compare _ hc c d ih)

/-- A set of words that is stable under reductions. -/
def Stable (P : List X → Prop) : Prop := ∀ p x y q t, S.Red x y → P (p ++ x :: y :: q) →
  t ∈ (S.red x y).support → P (p ++ t ++ q)

/-- On a stable set of words the values of a good function are combinations of its values on irreducible words. -/
theorem mem_span_of_good {g : List X → M} (hg : ∀ w, S.Good g w) {P : List X → Prop} (hP : S.Stable P)
    (w : List X) (hw : P w) : g w ∈ Submodule.span R (g '' {v | P v ∧ ¬Nonempty (S.Place v)}) := by
  induction w using S.wf.induction with
  | h w ih =>
    by_cases h : Nonempty (S.Place w)
    · obtain ⟨p, x, y, q, hr, rfl⟩ := h
      rw [hg _ p x y q hr rfl, ev, Finsupp.linearCombination_apply]
      exact Submodule.finsuppSum_mem _ _ _ _ fun t ht => Submodule.smul_mem _ _
        (ih _ (S.rank_lt p x y q t hr (Finsupp.mem_support_iff.mpr ht))
          (hP p x y q t hr hw (Finsupp.mem_support_iff.mpr ht)))
    · exact Submodule.subset_span ⟨w, ⟨hw, h⟩, rfl⟩

/-- If a function vanishes on the irreducible words of a stable set, its extension vanishes on the set. -/
theorem normal_eq_zero (hc : S.Confluent M) {P : List X → Prop} (hP : S.Stable P)
    (h0 : ∀ v, P v → ¬Nonempty (S.Place v) → f v = 0) (w : List X) (hw : P w) : S.normal f w = 0 := by
  have h := S.mem_span_of_good (S.normal_good f hc) hP w hw
  have h1 : S.normal f '' {v | P v ∧ ¬Nonempty (S.Place v)} ⊆ {0} := by
    rintro _ ⟨v, ⟨h1, h2⟩, rfl⟩
    exact (S.normal_of_irreducible f h2).trans (h0 v h1 h2)
  simpa using Submodule.span_mono h1 h

end RewritingRules

end VertexAlgebraTools
