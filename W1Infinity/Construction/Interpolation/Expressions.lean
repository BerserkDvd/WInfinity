module

public import W1Infinity.Construction.Interpolation.Summation
public import W1Infinity.Construction.Interpolation.Alpha
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ordered sums for products of Miura monomials

The Miura fields of `L` free bosons of level `α + 1` are sums over increasing tuples of bosons. This file describes such
sums by finite data that do not depend on `L`. A *term* (`PolyOrdTerm`) consists of a number `k`, of `k` monomials
`μ_a ≠ 1` in the modes of one boson, its *shapes*, and of a polynomial `P` with rational coefficients. Its value
(`evalTerm`) is

`∑_{0 ≤ i_0 < ⋯ < i_{k-1} < L} P(α, L, i_0, …, i_{k-1}) ∏_a μ_a(J_{i_a})`,

for every rational number `α` and every natural number `L`. An *ordered-index expression* (`PolyOrdExpr`), below called
expression, is a finite list of terms, and its value `evalExpr E α L` is the sum of their values.

* `evalExpr_prodExpr`: for every integer `n` the product `u₍ₙ₎v` of the values of two expressions is the value of an
  expression (`prodExpr`), which is the same for all `α` and `L`. The translation `T` has the same property
  (`evalExpr_T_expr`).
* `evalExpr_miuraUExpr`, `evalExpr_pbwExpr`: every Miura field and every Miura monomial is the value of an expression.
* `embedShape_eq_iff`: a product `∏_a μ_a(J_{i_a})` with increasing indices and shapes different from `1` determines its
  indices and its shapes. So the coefficients of the value of an expression can be read off.

For the product of two terms, two increasing tuples with `k₁` and `k₂` entries are merged to one in all possible ways,
where entries may coincide (`sum_prod_orderedTuples`). The product of the two monomials is then computed in the
`k ≤ k₁ + k₂` bosons that occur. A boson that does not occur in the result is summed out by Faulhaber's formula
(`contractTerm`).

That the structure constants are polynomials in `α` and `L` is derived in
`W1Infinity.Construction.Interpolation.Coordinates`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Fock

open VertexAlgebraTools

open scoped TensorProduct

section PolyOrdSection

private theorem finsupp_finset_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (g : ι → α →₀ M) (x : α) :
    (∑ i ∈ s, g i) x = ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => rw [Finset.sum_insert hat, Finset.sum_insert hat, Finsupp.add_apply, ih]

private theorem mapDomain_finset_sum {ι α β M : Type*} [AddCommMonoid M]
    (f : α → β) (s : Finset ι) (g : ι → α →₀ M) :
    Finsupp.mapDomain f (∑ i ∈ s, g i) = ∑ i ∈ s, Finsupp.mapDomain f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => rw [Finset.sum_insert hat, Finset.sum_insert hat, Finsupp.mapDomain_add, ih]

private theorem strictMono_eq_of_image_eq {k L : ℕ} {f₁ f₂ : Fin k → Fin L}
    (hf₁ : StrictMono f₁) (hf₂ : StrictMono f₂)
    (himg : Finset.univ.image f₁ = Finset.univ.image f₂) : f₁ = f₂ := by
  funext i
  suffices h : ∀ n (hn : n < k), f₁ ⟨n, hn⟩ = f₂ ⟨n, hn⟩ from h i.1 i.isLt
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    let x : Fin k := ⟨n, hn⟩
    rcases lt_trichotomy (f₁ x) (f₂ x) with hlt | heq | hgt
    · have hmem : f₁ x ∈ Finset.univ.image f₂ :=
        himg ▸ Finset.mem_image_of_mem f₁ (Finset.mem_univ x)
      rcases Finset.mem_image.mp hmem with ⟨y, _, hy⟩
      have hyx : y < x := by
        by_contra hge; push Not at hge
        have : f₂ x ≤ f₂ y := hf₂.monotone hge
        rw [hy] at this
        exact absurd hlt (not_lt.mpr this)
      have hyn : y.1 < n := hyx
      have heq_y : f₁ y = f₂ y := ih y.1 hyn y.isLt
      exact absurd (hf₁ hyx) (not_lt.mpr (le_of_eq (heq_y.trans hy).symm))
    · exact heq
    · have hmem : f₂ x ∈ Finset.univ.image f₁ :=
        himg.symm ▸ Finset.mem_image_of_mem f₂ (Finset.mem_univ x)
      rcases Finset.mem_image.mp hmem with ⟨y, _, hy⟩
      have hyx : y < x := by
        by_contra hge; push Not at hge
        have : f₁ x ≤ f₁ y := hf₁.monotone hge
        rw [hy] at this
        exact absurd hgt (not_lt.mpr this)
      have hyn : y.1 < n := hyx
      have heq_y : f₁ y = f₂ y := ih y.1 hyn y.isLt
      exact absurd (hf₂ hyx) (not_lt.mpr (le_of_eq (heq_y.symm.trans hy).symm))

private theorem list_map_toList_sum {α M : Type*} [AddCommMonoid M] (s : Finset α) (F : α → M) :
    (s.toList.map F).sum = ∑ x ∈ s, F x := by
  rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList s, Multiset.map_coe, Multiset.sum_coe]

/-- The monomial `∏_a μ_a(J_{f(a)})` in the creation modes of `L` bosons, for a tuple `f(0), …, f(k-1)` of bosons and
monomials `μ_0, …, μ_{k-1}` in the creation modes `J₍₋₁₋ᵣ₎`, `r ≥ 0`, of one boson, called shapes. In Lean all
monomials are given by their exponents. -/
def embedShape {k L : ℕ} (f : Fin k → Fin L) (shape : Fin k → (ℕ →₀ ℕ)) :
    (Fin L × ℕ) →₀ ℕ :=
  ∑ a : Fin k, (shape a).mapDomain (fun r => (f a, r))

/-- If the bosons `f(0), …, f(k-1)` are different, the mode with the index `-1 - r` of the boson `f(a)` has the same
exponent in the monomial `∏_a μ_a(J_{f(a)})` as the mode with the index `-1 - r` in the shape `μ_a`. -/
theorem embedShape_apply_of_inj {k L : ℕ} {f : Fin k → Fin L} (hf : Function.Injective f)
    (shape : Fin k → (ℕ →₀ ℕ)) (a : Fin k) (r : ℕ) :
    embedShape f shape (f a, r) = shape a r := by
  unfold embedShape
  rw [finsupp_finset_sum_apply, Finset.sum_eq_single a]
  · have hinj : Function.Injective (fun s : ℕ => (f a, s)) := fun _ _ h => (Prod.mk.inj h).2
    exact Finsupp.mapDomain_apply_of_injective hinj (shape a) r
  · intro b _ hba
    by_contra hne
    have hmem := Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hne)
    rcases Finset.mem_image.mp hmem with ⟨s, _, hs⟩
    exact hba (hf (Prod.mk.inj hs).1)
  · intro h; exact absurd (Finset.mem_univ a) h

/-- The modes of a boson that is not one of the `f(a)` do not occur in the monomial `∏_a μ_a(J_{f(a)})`. -/
theorem embedShape_apply_of_notMem {k L : ℕ} (f : Fin k → Fin L)
    (shape : Fin k → (ℕ →₀ ℕ)) {i : Fin L} (hi : ∀ a : Fin k, f a ≠ i) (r : ℕ) :
    embedShape f shape (i, r) = 0 := by
  unfold embedShape
  rw [finsupp_finset_sum_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_contra hne
  have hmem := Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hne)
  rcases Finset.mem_image.mp hmem with ⟨s, _, hs⟩
  exact hi a (Prod.mk.inj hs).1

/-- Two maps of the bosons can be carried out one after the other: the monomial `∏_a μ_a(J_{f(g(a))})` arises from
`∏_a μ_a(J_{g(a)})` if every boson `b` is replaced by `f(b)`. -/
theorem embedShape_comp {k₁ k₂ L : ℕ} (f : Fin k₂ → Fin L) (g : Fin k₁ → Fin k₂)
    (shape : Fin k₁ → (ℕ →₀ ℕ)) :
    embedShape (f ∘ g) shape =
      (embedShape g shape).mapDomain (fun p : Fin k₂ × ℕ => (f p.1, p.2)) := by
  unfold embedShape
  rw [mapDomain_finset_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finsupp.mapDomain_comp]; rfl

/-- A shape that is equal to `1` can be removed from the monomial `∏_a μ_a(J_{f(a)})`, together with the corresponding
boson. -/
theorem embedShape_erase_zero {k L : ℕ} (f : Fin (k + 1) → Fin L) (r : Fin (k + 1))
    {shape : Fin (k + 1) → (ℕ →₀ ℕ)} (h0 : shape r = 0) :
    embedShape f shape = embedShape (f ∘ r.succAbove) (shape ∘ r.succAbove) := by
  unfold embedShape
  rw [Fin.sum_univ_succAbove _ r, h0, Finsupp.mapDomain_zero, zero_add]
  rfl

/-- The set of the bosons that occur in a monomial in the modes of `L` bosons. -/
def activeBosons {L : ℕ} (m : (Fin L × ℕ) →₀ ℕ) : Finset (Fin L) :=
  m.support.image Prod.fst

/-- If the bosons `f(a)` are different and no shape `μ_a` is equal to `1`, the bosons that occur in the monomial
`∏_a μ_a(J_{f(a)})` are the `f(a)`. -/
theorem activeBosons_embedShape {k L : ℕ} {f : Fin k → Fin L} (hf : Function.Injective f)
    {shape : Fin k → (ℕ →₀ ℕ)} (hne : ∀ a, shape a ≠ 0) :
    activeBosons (embedShape f shape) = Finset.univ.image f := by
  ext i
  simp only [activeBosons, Finset.mem_image, Finsupp.mem_support_iff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨j, r⟩, hne0, rfl⟩
    by_contra hnot
    push Not at hnot
    exact hne0 (embedShape_apply_of_notMem f shape hnot r)
  · rintro ⟨a, rfl⟩
    obtain ⟨r, hr⟩ := Finsupp.support_nonempty_iff.mpr (hne a)
    refine ⟨(f a, r), ?_, rfl⟩
    rw [embedShape_apply_of_inj hf shape a r]
    exact Finsupp.mem_support_iff.mp hr

/-- A monomial `∏_a μ_a(J_{f(a)})` with an increasing tuple `f` of bosons and shapes `μ_a ≠ 1` determines the tuple and
the shapes. In other words, two monomials of this form are equal if and only if they have the same number `k` of
bosons, the same tuple and the same shapes. -/
theorem embedShape_eq_iff {k₁ k₂ L : ℕ} {f₁ : Fin k₁ → Fin L} {f₂ : Fin k₂ → Fin L}
    (hf₁ : StrictMono f₁) (hf₂ : StrictMono f₂)
    {s₁ : Fin k₁ → (ℕ →₀ ℕ)} {s₂ : Fin k₂ → (ℕ →₀ ℕ)}
    (hs₁ : ∀ a, s₁ a ≠ 0) (hs₂ : ∀ b, s₂ b ≠ 0) :
    embedShape f₁ s₁ = embedShape f₂ s₂ ↔
      ∃ h : k₁ = k₂, (∀ a : Fin k₁, f₁ a = f₂ (Fin.cast h a)) ∧
        (∀ a : Fin k₁, s₁ a = s₂ (Fin.cast h a)) := by
  constructor
  · intro heq
    have himg : Finset.univ.image f₁ = Finset.univ.image f₂ := by
      rw [← activeBosons_embedShape hf₁.injective hs₁, ← activeBosons_embedShape hf₂.injective hs₂, heq]
    have hk : k₁ = k₂ := by
      have hc := congrArg Finset.card himg
      rw [Finset.card_image_of_injective _ hf₁.injective,
        Finset.card_image_of_injective _ hf₂.injective,
        Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at hc
      exact hc
    subst hk
    have hf_eq : f₁ = f₂ := strictMono_eq_of_image_eq hf₁ hf₂ himg
    subst hf_eq
    refine ⟨rfl, fun _ => rfl, fun a => ?_⟩
    ext r
    have hval := congrArg (fun m : (Fin L × ℕ) →₀ ℕ => m (f₁ a, r)) heq
    simpa [embedShape_apply_of_inj hf₁.injective] using hval
  · rintro ⟨rfl, hf, hs⟩
    have hf' : f₁ = f₂ := funext hf
    have hs' : s₁ = s₂ := funext hs
    rw [hf', hs']

/-- A term consists of a number `k`, of `k` monomials `μ_a ≠ 1` in the modes of one boson, its shapes (`shape`), and of
a polynomial `P` with rational coefficients in the variables `α`, `L`, `i_0, …, i_{k-1}` (`weight`). It stands for
the sums

`∑_{0 ≤ i_0 < ⋯ < i_{k-1} < L} P(α, L, i_0, …, i_{k-1}) ∏_a μ_a(J_{i_a})`

in `L` free bosons, for all natural numbers `L` (`evalTerm`). In Lean the shapes are given by their exponents, and
`shape_ne` says that no shape is equal to `1`. -/
structure PolyOrdTerm where
  k : ℕ
  shape : Fin k → (ℕ →₀ ℕ)
  shape_ne : ∀ a, shape a ≠ 0
  weight : MvPolynomial (Fin (2 + k)) ℚ

/-- An ordered-index expression, or expression for short: a finite list of terms (`PolyOrdTerm`). It stands for the sum
of the terms (`evalExpr`). -/
abbrev PolyOrdExpr : Type := List PolyOrdTerm

/-- The value of a term for a rational number `α` and a natural number `L`, a state of `L` free bosons of level `α + 1`
over `ℚ`. It is the sum of `P(α, L, i_0, …, i_{k-1}) ∏_a μ_a(J_{i_a})` over all `0 ≤ i_0 < ⋯ < i_{k-1} < L`, where
the `μ_a` are the shapes of the term, and `P` is its polynomial. -/
def evalTerm (t : PolyOrdTerm) (α : ℚ) (L : ℕ) : FreeBosons ℚ L (α + 1) :=
  ⟨∑ f ∈ OrderedTuples t.k L,
    MvPolynomial.monomial (embedShape f t.shape) (evalWeight t.weight α f)⟩

/-- The value of an expression for a rational number `α` and a natural number `L`, a state of `L` free bosons of level
`α + 1` over `ℚ`: the sum of the values of its terms (`evalTerm`). -/
def evalExpr (E : PolyOrdExpr) (α : ℚ) (L : ℕ) : FreeBosons ℚ L (α + 1) :=
  (E.map fun t => evalTerm t α L).sum

@[simp] theorem evalExpr_nil (α : ℚ) (L : ℕ) : evalExpr [] α L = 0 := rfl

@[simp] theorem evalExpr_cons (t : PolyOrdTerm) (E : PolyOrdExpr) (α : ℚ) (L : ℕ) :
    evalExpr (t :: E) α L = evalTerm t α L + evalExpr E α L := rfl

@[simp] theorem evalExpr_append (E₁ E₂ : PolyOrdExpr) (α : ℚ) (L : ℕ) :
    evalExpr (E₁ ++ E₂) α L = evalExpr E₁ α L + evalExpr E₂ α L := by
  unfold evalExpr; rw [List.map_append, List.sum_append]

theorem evalExpr_flatMap {ι : Type*} (l : List ι) (F : ι → PolyOrdExpr) (α : ℚ) (L : ℕ) :
    evalExpr (l.flatMap F) α L = (l.map fun x => evalExpr (F x) α L).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [List.flatMap_cons, evalExpr_append, List.map_cons, List.sum_cons, ih]

/-- The term for `k` monomials in the modes of one boson, some of which can be equal to `1`, and a polynomial `P` in
`α`, `L` and `k` indices. If one of the monomials is `1`, the corresponding boson does not occur, and the sum over
its index is carried out in the polynomial (`eliminateIdx`). This is repeated until no monomial is equal to `1`. -/
def contractTerm : (k : ℕ) → (Fin k → (ℕ →₀ ℕ)) → MvPolynomial (Fin (2 + k)) ℚ → PolyOrdTerm
  | 0, shape, weight => ⟨0, shape, fun a => Fin.elim0 a, weight⟩
  | k + 1, shape, weight => by
    classical
    exact if h : ∀ a, shape a ≠ 0 then
      ⟨k + 1, shape, h, weight⟩
    else
      have hex : ∃ r : Fin (k + 1), shape r = 0 := by
        by_contra hall; push Not at hall; exact h hall
      let r : Fin (k + 1) := Classical.choose hex
      contractTerm k (shape ∘ r.succAbove) (eliminateIdx r weight)

/-- The value of the term `contractTerm k shape weight` is the sum of `P(α, L, i_0, …, i_{k-1}) ∏_a μ_a(J_{i_a})` over
all `0 ≤ i_0 < ⋯ < i_{k-1} < L`, where the `μ_a` are the given monomials (`shape`), some of which can be `1`, and
`P` is the given polynomial (`weight`). -/
theorem evalTerm_contractTerm :
    ∀ (k : ℕ) (shape : Fin k → (ℕ →₀ ℕ)) (weight : MvPolynomial (Fin (2 + k)) ℚ) (α : ℚ) (L : ℕ),
      evalTerm (contractTerm k shape weight) α L =
        ⟨∑ f ∈ OrderedTuples k L,
          MvPolynomial.monomial (embedShape f shape) (evalWeight weight α f)⟩
  | 0, shape, weight, α, L => rfl
  | k + 1, shape, weight, α, L => by
    classical
    unfold contractTerm
    split_ifs with h
    · rfl
    · have hex : ∃ r : Fin (k + 1), shape r = 0 := by
        by_contra hall; push Not at hall; exact h hall
      let r : Fin (k + 1) := Classical.choose hex
      have hr0 : shape r = 0 := Classical.choose_spec hex
      rw [evalTerm_contractTerm k (shape ∘ r.succAbove) (eliminateIdx r weight) α L]
      apply FreeBosons.ext
      change ∑ g ∈ OrderedTuples k L,
          MvPolynomial.monomial (embedShape g (shape ∘ r.succAbove)) (evalWeight (eliminateIdx r weight) α g) =
        ∑ f ∈ OrderedTuples (k + 1) L,
          MvPolynomial.monomial (embedShape f shape) (evalWeight weight α f)
      rw [← Finset.sum_fiberwise_of_maps_to (s := OrderedTuples (k + 1) L) (t := OrderedTuples k L)
        (g := fun f : Fin (k + 1) → Fin L => f ∘ r.succAbove) (fun f hf =>
          mem_OrderedTuples.mpr ((mem_OrderedTuples.mp hf).comp (Fin.strictMono_succAbove r)))]
      refine Finset.sum_congr rfl fun g hg => ?_
      rw [evalWeight_eliminateIdx_fiber r weight α hg, map_sum]
      refine Finset.sum_congr rfl fun f hf => ?_
      have hfg : f ∘ r.succAbove = g := (Finset.mem_filter.mp hf).2
      rw [embedShape_erase_zero f r hr0, hfg]

/-- The parts of a monomial in the modes of `k` bosons that belong to the single bosons, each as a monomial in the modes
of one boson. -/
def shapeOfMono {k : ℕ} (ν : (Fin k × ℕ) →₀ ℕ) : Fin k → (ℕ →₀ ℕ) :=
  fun a => Finsupp.comapDomain (fun r : ℕ => (a, r)) ν
    (fun _ _ _ _ h => (Prod.mk.inj h).2)

/-- If the parts of a monomial in the modes of `k` bosons are inserted for the bosons `f(0), …, f(k-1)`, the result is
the monomial in which every boson `a` is replaced by `f(a)`. -/
theorem embedShape_shapeOfMono {k L : ℕ} (f : Fin k → Fin L) (ν : (Fin k × ℕ) →₀ ℕ) :
    embedShape f (shapeOfMono ν) = ν.mapDomain (fun p : Fin k × ℕ => (f p.1, p.2)) := by
  have hid : embedShape (id : Fin k → Fin k) (shapeOfMono ν) = ν := by
    ext ⟨a, r⟩
    change embedShape (id : Fin k → Fin k) (shapeOfMono ν) (id a, r) = ν (a, r)
    rw [embedShape_apply_of_inj Function.injective_id]
    rfl
  have hcomp := embedShape_comp f (id : Fin k → Fin k) (shapeOfMono ν)
  rw [hid] at hcomp
  exact hcomp

/-- The expression with the value `|0⟩`: one term with `k = 0` and the polynomial `1`. -/
def vacExpr : PolyOrdExpr :=
  [⟨0, Fin.elim0, fun a => Fin.elim0 a, 1⟩]

/-- The value of the expression `vacExpr` is the vacuum, for all `α` and `L`. -/
theorem evalExpr_vacExpr (α : ℚ) (L : ℕ) :
    evalExpr vacExpr α L = FreeBosons.vac := by
  unfold evalExpr vacExpr evalTerm
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  apply FreeBosons.ext
  have hord : OrderedTuples 0 L = {Fin.elim0} := by
    ext f; simp only [mem_OrderedTuples, Finset.mem_singleton]
    exact ⟨fun _ => funext fun a => Fin.elim0 a, fun h => h ▸ fun a => Fin.elim0 a⟩
  rw [hord, Finset.sum_singleton]
  simp [embedShape, evalWeight, FreeBosons.vac_val]

/-- The expression for the translation of a term. The derivation `T` is applied to the product of the shapes, a monomial
in the modes of `k` bosons, and every monomial of the result gives one term. The value of the expression is `T` of
the value of the term (`evalExpr_T_term`). -/
def T_term (t : PolyOrdTerm) : PolyOrdExpr :=
  let P : MvPolynomial (Fin t.k × ℕ) ℚ :=
    FreeBosons.T_poly (𝕜 := ℚ) t.k (MvPolynomial.monomial (embedShape id t.shape) 1)
  P.support.toList.map fun ν =>
    contractTerm t.k (shapeOfMono ν) ((P.coeff ν) • t.weight)

/-- The expression for the translation of an expression, the list of the translations of its terms (`T_term`). -/
def T_expr (E : PolyOrdExpr) : PolyOrdExpr :=
  E.flatMap T_term

/-- The value of the expression `T_term t` is `T` of the value of the term `t`, for every rational number `α` and every
natural number `L`. -/
theorem evalExpr_T_term (t : PolyOrdTerm) (α : ℚ) (L : ℕ) :
    evalExpr (T_term t) α L = FreeBosons.T (evalTerm t α L) := by
  unfold T_term evalExpr
  rw [List.map_map]
  set P : MvPolynomial (Fin t.k × ℕ) ℚ :=
    FreeBosons.T_poly (𝕜 := ℚ) t.k (MvPolynomial.monomial (embedShape id t.shape) 1)
  rw [list_map_toList_sum]
  dsimp only [Function.comp_apply]
  apply FreeBosons.ext
  have hsum_val : (∑ ν ∈ P.support, evalTerm (contractTerm t.k (shapeOfMono ν) (P.coeff ν • t.weight)) α L).val =
      ∑ ν ∈ P.support, (evalTerm (contractTerm t.k (shapeOfMono ν) (P.coeff ν • t.weight)) α L).val :=
    map_sum (FreeBosons.toPolyEquiv (L := L) (κ := α + 1)) _ _
  rw [hsum_val]
  simp_rw [evalTerm_contractTerm]
  change ∑ ν ∈ P.support, ∑ f ∈ OrderedTuples t.k L,
      MvPolynomial.monomial (embedShape f (shapeOfMono ν)) (evalWeight (P.coeff ν • t.weight) α f) =
    FreeBosons.T_poly L
      (∑ f ∈ OrderedTuples t.k L, MvPolynomial.monomial (embedShape f t.shape) (evalWeight t.weight α f))
  rw [Finset.sum_comm, map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hren : FreeBosons.T_poly (𝕜 := ℚ) L
      (MvPolynomial.monomial (embedShape f t.shape) (evalWeight t.weight α f)) =
      (evalWeight t.weight α f) •
        MvPolynomial.rename (fun p : Fin t.k × ℕ => (f p.1, p.2)) P := by
    have hT := congrArg FreeBosons.val
      (FreeBosons.renameBosons_T (𝕜 := ℚ) (κ := α + 1) f
        ⟨MvPolynomial.monomial (embedShape id t.shape) 1⟩)
    simp only [FreeBosons.renameBosons_val, FreeBosons.T_val] at hT
    rw [MvPolynomial.rename_monomial, ← embedShape_comp f id t.shape] at hT
    change MvPolynomial.rename (fun p : Fin t.k × ℕ => (f p.1, p.2)) P =
      FreeBosons.T_poly L (MvPolynomial.monomial (embedShape f t.shape) 1) at hT
    rw [show MvPolynomial.monomial (embedShape f t.shape) (evalWeight t.weight α f) =
        evalWeight t.weight α f • MvPolynomial.monomial (embedShape f t.shape) 1 by
          rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one],
      map_smul, ← hT]
  rw [hren]
  conv_rhs => rw [P.as_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [MvPolynomial.rename_monomial, ← embedShape_shapeOfMono f ν, MvPolynomial.smul_monomial,
    evalWeight, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  rfl

/-- The value of the expression `T_expr E` is `T` of the value of `E`, for every rational number `α` and every natural
number `L`. The expression `T_expr E` does not depend on `α` and `L`. -/
theorem evalExpr_T_expr (E : PolyOrdExpr) (α : ℚ) (L : ℕ) :
    evalExpr (T_expr E) α L = FreeBosons.T (evalExpr E α L) := by
  induction E with
  | nil => simp [T_expr]
  | cons t tl ih =>
    rw [T_expr, List.flatMap_cons, evalExpr_append, evalExpr_T_term, evalExpr_cons, map_add, ← T_expr, ih]

/-! ### Products of expressions -/

/-- The ways to merge an increasing tuple with `k₁` entries and an increasing tuple with `k₂` entries to an increasing
tuple with `k` entries, where entries of the two can coincide. Such a way is a pair of strictly increasing maps `ι₁`
and `ι₂` from the `k₁` and the `k₂` positions to the `k` positions, whose images together contain all positions. -/
def MergeShuffles (k₁ k₂ k : ℕ) : Finset ((Fin k₁ → Fin k) × (Fin k₂ → Fin k)) :=
  Finset.univ.filter fun p =>
    StrictMono p.1 ∧ StrictMono p.2 ∧ ∀ c : Fin k, (∃ a, p.1 a = c) ∨ (∃ b, p.2 b = c)

/-- The polynomial in `α`, `L` and `k` indices `i_0, …, i_{k-1}` that arises from a polynomial `P` in `α`, `L` and `k₁`
indices if the index with the number `a` is replaced by `i_{ι(a)}`, for a map `ι` from the `k₁` positions to the `k`
positions. -/
def pullWeight {k₁ k : ℕ} (ι : Fin k₁ → Fin k) (P : MvPolynomial (Fin (2 + k₁)) ℚ) :
    MvPolynomial (Fin (2 + k)) ℚ :=
  MvPolynomial.rename (fun i : Fin (2 + k₁) =>
    if h : i.1 < 2 then ⟨i.1, by omega⟩ else ⟨2 + (ι ⟨i.1 - 2, by omega⟩).1, by omega⟩) P

/-- The value of the polynomial `pullWeight ι P` at a tuple `f` is the value of `P` at the tuple `f ∘ ι`. -/
theorem evalWeight_pullWeight {k₁ k L : ℕ} (ι : Fin k₁ → Fin k) (P : MvPolynomial (Fin (2 + k₁)) ℚ)
    (α : ℚ) (f : Fin k → Fin L) :
    evalWeight (pullWeight ι P) α f = evalWeight P α (f ∘ ι) := by
  unfold evalWeight pullWeight
  rw [MvPolynomial.aeval_rename]
  refine congrArg (fun env => MvPolynomial.aeval env P) (funext fun i => ?_)
  simp only [Function.comp_apply]
  by_cases h0 : i.1 = 0
  · have hlt : i.1 < 2 := by omega
    rw [dite_eq_left hlt]
    simp [weightEnv, h0]
  · by_cases h1 : i.1 = 1
    · have hlt : i.1 < 2 := by omega
      rw [dite_eq_left hlt]
      simp [weightEnv, h1]
    · have hnot : ¬ (i.1 < 2) := by omega
      rw [dite_eq_right hnot, weightEnv_idx]
      simp only [weightEnv, h0, h1, ↓reduceDIte, Function.comp_apply]

/-- A polynomial in `α`, regarded as a polynomial in `α`, `L`, `i_0, …, i_{k-1}`. -/
def liftAlphaPoly (k : ℕ) (p : Polynomial ℚ) : MvPolynomial (Fin (2 + k)) ℚ :=
  Polynomial.aeval (MvPolynomial.X ⟨0, by omega⟩) p

theorem evalWeight_liftAlphaPoly {k L : ℕ} (p : Polynomial ℚ) (α : ℚ) (f : Fin k → Fin L) :
    evalWeight (liftAlphaPoly k p) α f = p.eval α := by
  unfold evalWeight liftAlphaPoly
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    rw [map_add, map_add, Polynomial.eval_add, hp₁, hp₂]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial, map_mul, map_pow,
      AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, MvPolynomial.aeval_X,
      weightEnv_zero]

/-- A sum over two increasing tuples as a sum over one. Let `f₁` and `f₂` be increasing tuples of bosons with `k₁` and
`k₂` entries, and let `f` be the increasing tuple of all bosons that occur in them, with `k ≤ k₁ + k₂` entries. Then
`f₁ = f ∘ ι₁` and `f₂ = f ∘ ι₂` for a unique pair `(ι₁, ι₂)` in `MergeShuffles k₁ k₂ k`. So the sum of `F(f₁, f₂)`
over all pairs of tuples is the sum of `F(f ∘ ι₁, f ∘ ι₂)` over all `k`, `(ι₁, ι₂)` and `f`, for every function `F`
with values in a commutative monoid. -/
theorem sum_prod_orderedTuples {k₁ k₂ L : ℕ} {M : Type*} [AddCommMonoid M]
    (F : (Fin k₁ → Fin L) → (Fin k₂ → Fin L) → M) :
    ∑ f₁ ∈ OrderedTuples k₁ L, ∑ f₂ ∈ OrderedTuples k₂ L, F f₁ f₂ =
      ∑ k ∈ Finset.range (k₁ + k₂ + 1),
        ∑ ι ∈ MergeShuffles k₁ k₂ k,
          ∑ f ∈ OrderedTuples k L, F (f ∘ ι.1) (f ∘ ι.2) := by
  classical
  rw [← Finset.sum_product']
  let rhsIdx : Finset ((k : ℕ) × ((Fin k₁ → Fin k) × (Fin k₂ → Fin k)) × (Fin k → Fin L)) :=
    (Finset.range (k₁ + k₂ + 1)).sigma fun k =>
      MergeShuffles k₁ k₂ k ×ˢ OrderedTuples k L
  have hrhs_eq :
      ∑ k ∈ Finset.range (k₁ + k₂ + 1),
        ∑ ι ∈ MergeShuffles k₁ k₂ k,
          ∑ f ∈ OrderedTuples k L, F (f ∘ ι.1) (f ∘ ι.2) =
      ∑ x ∈ rhsIdx, F (x.2.2 ∘ x.2.1.1) (x.2.2 ∘ x.2.1.2) := by
    simp only [rhsIdx, Finset.sum_sigma, Finset.sum_product]
  rw [hrhs_eq]
  refine (Finset.sum_nbij (fun x => (x.2.2 ∘ x.2.1.1, x.2.2 ∘ x.2.1.2)) ?_ ?_ ?_ ?_).symm
  · intro x hx
    simp only [rhsIdx, Finset.mem_sigma, Finset.mem_product, MergeShuffles, Finset.mem_filter,
      Finset.mem_univ, true_and, mem_OrderedTuples] at hx
    rw [Finset.mem_product, mem_OrderedTuples, mem_OrderedTuples]
    exact ⟨hx.2.2.comp hx.2.1.1, hx.2.2.comp hx.2.1.2.1⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [Finset.mem_coe, rhsIdx, Finset.mem_sigma, Finset.mem_product, MergeShuffles,
      Finset.mem_filter, Finset.mem_univ, true_and, mem_OrderedTuples] at hx₁ hx₂
    rcases x₁ with ⟨k₁', ⟨ι₁₁, ι₁₂⟩, f₁⟩
    rcases x₂ with ⟨k₂', ⟨ι₂₁, ι₂₂⟩, f₂⟩
    dsimp only at hx₁ hx₂ heq
    have hf1_eq : f₁ ∘ ι₁₁ = f₂ ∘ ι₂₁ := (Prod.mk.inj heq).1
    have hf2_eq : f₁ ∘ ι₁₂ = f₂ ∘ ι₂₂ := (Prod.mk.inj heq).2
    have himg : Finset.univ.image f₁ = Finset.univ.image f₂ := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨c, rfl⟩
        rcases hx₁.2.1.2.2 c with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · exact ⟨ι₂₁ a, (congrFun hf1_eq a).symm⟩
        · exact ⟨ι₂₂ b, (congrFun hf2_eq b).symm⟩
      · rintro ⟨c, rfl⟩
        rcases hx₂.2.1.2.2 c with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · exact ⟨ι₁₁ a, congrFun hf1_eq a⟩
        · exact ⟨ι₁₂ b, congrFun hf2_eq b⟩
    have hk : k₁' = k₂' := by
      have hc := congrArg Finset.card himg
      rw [Finset.card_image_of_injective _ hx₁.2.2.injective,
        Finset.card_image_of_injective _ hx₂.2.2.injective,
        Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at hc
      exact hc
    subst hk
    have hf_eq : f₁ = f₂ := strictMono_eq_of_image_eq hx₁.2.2 hx₂.2.2 himg
    subst hf_eq
    have hι1 : ι₁₁ = ι₂₁ := funext fun a => hx₁.2.2.injective (congrFun hf1_eq a)
    have hι2 : ι₁₂ = ι₂₂ := funext fun b => hx₁.2.2.injective (congrFun hf2_eq b)
    subst hι1; subst hι2; rfl
  · intro ⟨f₁, f₂⟩ hf
    simp only [Finset.mem_coe, Finset.mem_product, mem_OrderedTuples] at hf
    let S : Finset (Fin L) := Finset.univ.image f₁ ∪ Finset.univ.image f₂
    let k : ℕ := S.card
    have hk_le : k ≤ k₁ + k₂ := by
      calc S.card ≤ (Finset.univ.image f₁).card + (Finset.univ.image f₂).card := Finset.card_union_le _ _
        _ ≤ (Finset.univ : Finset (Fin k₁)).card + (Finset.univ : Finset (Fin k₂)).card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = k₁ + k₂ := by simp
    let emb : Fin k ↪o Fin L := S.orderEmbOfFin rfl
    have hemb_mem : ∀ c : Fin k, emb c ∈ S := fun c => Finset.orderEmbOfFin_mem S rfl c
    have hex_pre : ∀ y ∈ S, ∃ c : Fin k, emb c = y := fun y hy => by
      have hrange : Set.range emb = (S : Set (Fin L)) := Finset.range_orderEmbOfFin S rfl
      have : y ∈ Set.range emb := by rw [hrange]; exact hy
      exact this
    let ι₁ : Fin k₁ → Fin k := fun a =>
      Classical.choose (hex_pre (f₁ a) (Finset.mem_union_left _ (Finset.mem_image_of_mem f₁ (Finset.mem_univ a))))
    let ι₂ : Fin k₂ → Fin k := fun b =>
      Classical.choose (hex_pre (f₂ b) (Finset.mem_union_right _ (Finset.mem_image_of_mem f₂ (Finset.mem_univ b))))
    have hι₁_eq : ∀ a, emb (ι₁ a) = f₁ a := fun a =>
      Classical.choose_spec (hex_pre (f₁ a) (Finset.mem_union_left _ (Finset.mem_image_of_mem f₁ (Finset.mem_univ a))))
    have hι₂_eq : ∀ b, emb (ι₂ b) = f₂ b := fun b =>
      Classical.choose_spec (hex_pre (f₂ b) (Finset.mem_union_right _ (Finset.mem_image_of_mem f₂ (Finset.mem_univ b))))
    refine ⟨⟨k, ((ι₁, ι₂), ⇑emb)⟩, ?_, Prod.ext (funext hι₁_eq) (funext hι₂_eq)⟩
    simp only [Finset.mem_coe, rhsIdx, Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
      MergeShuffles, Finset.mem_filter, Finset.mem_univ, true_and, mem_OrderedTuples]
    refine ⟨Nat.lt_succ_of_le hk_le, ⟨?_, ?_, ?_⟩, emb.strictMono⟩
    · intro a₁ a₂ hlt
      exact emb.lt_iff_lt.mp (by rw [hι₁_eq, hι₁_eq]; exact hf.1 hlt)
    · intro b₁ b₂ hlt
      exact emb.lt_iff_lt.mp (by rw [hι₂_eq, hι₂_eq]; exact hf.2 hlt)
    · intro c
      rcases Finset.mem_union.mp (hemb_mem c) with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨a, _, ha⟩
        exact Or.inl ⟨a, emb.injective ((hι₁_eq a).trans ha)⟩
      · rcases Finset.mem_image.mp h2 with ⟨b, _, hb⟩
        exact Or.inr ⟨b, emb.injective ((hι₂_eq b).trans hb)⟩
  · intro _ _; rfl

/-- The expression for the product `u₍ₙ₎v` of the values of two terms (`evalExpr_prodTerm`). For every way to merge the
two tuples of bosons (`MergeShuffles`) the product of the two monomials is computed in `k` free bosons of level
`X + 1` over `ℚ[X]`, where `X` stands for `α`. Every monomial of the result gives one term: its coefficient, a
polynomial in `α`, is multiplied by the polynomials of the two terms, and the bosons that do not occur in it are
summed out (`contractTerm`). -/
def prodTerm (n : ℤ) (t₁ t₂ : PolyOrdTerm) : PolyOrdExpr :=
  (List.range (t₁.k + t₂.k + 1)).flatMap fun k =>
    (MergeShuffles t₁.k t₂.k k).toList.flatMap fun ι =>
      let u₁ : FreeBosons (Polynomial ℚ) k (Polynomial.X + 1) :=
        ⟨MvPolynomial.monomial (embedShape ι.1 t₁.shape) 1⟩
      let u₂ : FreeBosons (Polynomial ℚ) k (Polynomial.X + 1) :=
        ⟨MvPolynomial.monomial (embedShape ι.2 t₂.shape) 1⟩
      let P : FreeBosons (Polynomial ℚ) k (Polynomial.X + 1) :=
        VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) n u₁ u₂
      let Wbase : MvPolynomial (Fin (2 + k)) ℚ :=
        pullWeight ι.1 t₁.weight * pullWeight ι.2 t₂.weight
      P.val.support.toList.map fun ν =>
        contractTerm k (shapeOfMono ν) (liftAlphaPoly k (P.val.coeff ν) * Wbase)

/-- The expression for the product `u₍ₙ₎v` of the values of two expressions, the list of the products of their terms
(`prodTerm`). -/
def prodExpr (n : ℤ) (E₁ E₂ : PolyOrdExpr) : PolyOrdExpr :=
  E₁.flatMap fun t₁ => E₂.flatMap fun t₂ => prodTerm n t₁ t₂

/-- The polynomial of a finite sum of states of free bosons is the sum of the polynomials. -/
private theorem val_sum_Q {ι : Type*} {L : ℕ} {κ : ℚ} (s : Finset ι)
    (f : ι → FreeBosons ℚ L κ) :
    (∑ x ∈ s, f x).val = ∑ x ∈ s, (f x).val :=
  map_sum (FreeBosons.toPolyEquiv (L := L) (κ := κ)) f s

/-- The value of the expression `prodTerm n t₁ t₂` is `u₍ₙ₎v`, where `u` and `v` are the values of the terms `t₁` and
`t₂`, for every integer `n`, every rational number `α` and every natural number `L`. -/
theorem evalExpr_prodTerm (n : ℤ) (t₁ t₂ : PolyOrdTerm) (α : ℚ) (L : ℕ) :
    evalExpr (prodTerm n t₁ t₂) α L =
      VertexSuperAlgebra.prod (𝕜 := ℚ) n (evalTerm t₁ α L) (evalTerm t₂ α L) := by
  have hterm_sum : ∀ t : PolyOrdTerm,
      evalTerm t α L = ∑ f ∈ OrderedTuples t.k L,
        (evalWeight t.weight α f) •
          (⟨MvPolynomial.monomial (embedShape f t.shape) 1⟩ : FreeBosons ℚ L (α + 1)) := by
    intro t
    apply FreeBosons.ext
    rw [val_sum_Q]
    exact Finset.sum_congr rfl fun f _ => by
      rw [FreeBosons.smul_val, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hterm_sum t₁, hterm_sum t₂]
  have hbilin :
      VertexSuperAlgebra.prod (𝕜 := ℚ) n
        (∑ f₁ ∈ OrderedTuples t₁.k L,
          evalWeight t₁.weight α f₁
            • (⟨MvPolynomial.monomial (embedShape f₁ t₁.shape) 1⟩ : FreeBosons ℚ L (α + 1)))
        (∑ f₂ ∈ OrderedTuples t₂.k L,
          evalWeight t₂.weight α f₂ • ⟨MvPolynomial.monomial (embedShape f₂ t₂.shape) 1⟩) =
      ∑ f₁ ∈ OrderedTuples t₁.k L, ∑ f₂ ∈ OrderedTuples t₂.k L,
        (evalWeight t₁.weight α f₁ * evalWeight t₂.weight α f₂) •
          VertexSuperAlgebra.prod (𝕜 := ℚ) n
            (⟨MvPolynomial.monomial (embedShape f₁ t₁.shape) 1⟩ : FreeBosons ℚ L (α + 1))
            ⟨MvPolynomial.monomial (embedShape f₂ t₂.shape) 1⟩ := by
    have h1 : VertexSuperAlgebra.prod (𝕜 := ℚ) n
        (∑ f₁ ∈ OrderedTuples t₁.k L,
          evalWeight t₁.weight α f₁
            • (⟨MvPolynomial.monomial (embedShape f₁ t₁.shape) 1⟩ : FreeBosons ℚ L (α + 1))) =
        ∑ f₁ ∈ OrderedTuples t₁.k L,
          VertexSuperAlgebra.prod (𝕜 := ℚ) n
            (evalWeight t₁.weight α f₁ • ⟨MvPolynomial.monomial (embedShape f₁ t₁.shape) 1⟩) :=
      map_sum (VertexSuperAlgebra.prod (𝕜 := ℚ) n) _ _
    rw [h1, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun f₁ _ => ?_
    rw [map_smul, LinearMap.smul_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun f₂ _ => ?_
    rw [map_smul, smul_smul]
  rw [hbilin, sum_prod_orderedTuples]
  unfold prodTerm
  rw [evalExpr_flatMap]
  have hlist_range : ∀ (N : ℕ) (F : ℕ → FreeBosons ℚ L (α + 1)),
      ((List.range N).map F).sum = ∑ k ∈ Finset.range N, F k := by
    intro N F
    induction N with
    | zero => simp
    | succ N ihN => rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, Finset.sum_range_succ, ihN]
  rw [hlist_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [evalExpr_flatMap, list_map_toList_sum]
  refine Finset.sum_congr rfl fun ι _ => ?_
  set u₁ : FreeBosons (Polynomial ℚ) k (Polynomial.X + 1) :=
    ⟨MvPolynomial.monomial (embedShape ι.1 t₁.shape) 1⟩
  set u₂ : FreeBosons (Polynomial ℚ) k (Polynomial.X + 1) :=
    ⟨MvPolynomial.monomial (embedShape ι.2 t₂.shape) 1⟩
  set P : FreeBosons (Polynomial ℚ) k (Polynomial.X + 1) :=
    VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) n u₁ u₂
  set Wbase : MvPolynomial (Fin (2 + k)) ℚ := pullWeight ι.1 t₁.weight * pullWeight ι.2 t₂.weight
  unfold evalExpr
  rw [List.map_map, list_map_toList_sum]
  dsimp only [Function.comp_apply]
  apply FreeBosons.ext
  rw [val_sum_Q, val_sum_Q]
  simp_rw [evalTerm_contractTerm]
  change ∑ ν ∈ P.val.support, ∑ f ∈ OrderedTuples k L,
      MvPolynomial.monomial (embedShape f (shapeOfMono ν))
        (evalWeight (liftAlphaPoly k (P.val.coeff ν) * Wbase) α f) =
    ∑ f ∈ OrderedTuples k L,
      ((evalWeight t₁.weight α (f ∘ ι.1) * evalWeight t₂.weight α (f ∘ ι.2)) •
        VertexSuperAlgebra.prod (𝕜 := ℚ) n
          (⟨MvPolynomial.monomial (embedShape (f ∘ ι.1) t₁.shape) 1⟩ : FreeBosons ℚ L (α + 1))
          ⟨MvPolynomial.monomial (embedShape (f ∘ ι.2) t₂.shape) 1⟩).val
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f hf => ?_
  have hfs : Function.Injective f := (mem_OrderedTuples.mp hf).injective
  have hprod_eq :
      VertexSuperAlgebra.prod (𝕜 := ℚ) n
        (⟨MvPolynomial.monomial (embedShape (f ∘ ι.1) t₁.shape) 1⟩ : FreeBosons ℚ L (α + 1))
        ⟨MvPolynomial.monomial (embedShape (f ∘ ι.2) t₂.shape) 1⟩ =
      FreeBosons.renameBosons f (evalAlphaVOA α P) := by
    have hu1_eq : (⟨MvPolynomial.monomial (embedShape (f ∘ ι.1) t₁.shape) 1⟩ : FreeBosons ℚ L (α + 1)) =
        FreeBosons.renameBosonsHom f hfs (evalAlphaVOA α u₁) := by
      apply FreeBosons.ext
      simp only [FreeBosons.renameBosonsHom_apply, FreeBosons.renameBosons_val,
        evalAlphaVOA_val, u₁, MvPolynomial.map_monomial, map_one, MvPolynomial.rename_monomial,
        embedShape_comp]
    have hu2_eq : (⟨MvPolynomial.monomial (embedShape (f ∘ ι.2) t₂.shape) 1⟩ : FreeBosons ℚ L (α + 1)) =
        FreeBosons.renameBosonsHom f hfs (evalAlphaVOA α u₂) := by
      apply FreeBosons.ext
      simp only [FreeBosons.renameBosonsHom_apply, FreeBosons.renameBosons_val,
        evalAlphaVOA_val, u₂, MvPolynomial.map_monomial, map_one, MvPolynomial.rename_monomial,
        embedShape_comp]
    rw [hu1_eq, hu2_eq, ← (FreeBosons.renameBosonsHom (κ := α + 1) f hfs).map_prod n,
      ← evalAlphaVOA_prod α n u₁ u₂]
    rfl
  rw [hprod_eq, FreeBosons.smul_val, FreeBosons.renameBosons_val, evalAlphaVOA_val]
  conv_rhs => rw [P.val.as_sum, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [MvPolynomial.map_monomial, MvPolynomial.rename_monomial, ← embedShape_shapeOfMono f ν,
    MvPolynomial.smul_monomial, smul_eq_mul, evalWeight, map_mul]
  change MvPolynomial.monomial (embedShape f (shapeOfMono ν))
      (evalWeight (liftAlphaPoly k (P.val.coeff ν)) α f * evalWeight Wbase α f) = _
  rw [evalWeight_liftAlphaPoly, show evalWeight Wbase α f =
      evalWeight t₁.weight α (f ∘ ι.1) * evalWeight t₂.weight α (f ∘ ι.2) by
    unfold Wbase evalWeight
    rw [map_mul]
    exact congrArg₂ (· * ·) (evalWeight_pullWeight ι.1 t₁.weight α f)
      (evalWeight_pullWeight ι.2 t₂.weight α f)]
  congr 1; change _ = _ * (P.val.coeff ν).eval α; ring

/-- **Products of expressions.** The value of the expression `prodExpr n E₁ E₂` is `u₍ₙ₎v`, where `u` and `v` are the
values of the expressions `E₁` and `E₂`, for every integer `n`, every rational number `α` and every natural number
`L`. The expression `prodExpr n E₁ E₂` does not depend on `α` and `L`. -/
theorem evalExpr_prodExpr (n : ℤ) (E₁ E₂ : PolyOrdExpr) (α : ℚ) (L : ℕ) :
    evalExpr (prodExpr n E₁ E₂) α L =
      VertexSuperAlgebra.prod (𝕜 := ℚ) n (evalExpr E₁ α L) (evalExpr E₂ α L) := by
  induction E₁ with
  | nil => simp [prodExpr]
  | cons t₁ tl₁ ih₁ =>
    rw [prodExpr, List.flatMap_cons, evalExpr_append, evalExpr_cons, map_add, LinearMap.add_apply,
      ← prodExpr, ih₁]
    congr 1
    clear ih₁
    induction E₂ with
    | nil => simp
    | cons t₂ tl₂ ih₂ =>
      rw [List.flatMap_cons, evalExpr_append, evalExpr_prodTerm, evalExpr_cons, map_add, ih₂]

/-! ### The Miura fields and the Miura monomials as values of expressions -/

/-- The polynomial `P(α, L - 1 - i_0, i_1 - 1 - i_0, …, i_k - 1 - i_0)` in `α`, `L`, `i_0, …, i_k`, for a polynomial `P`
in `α`, `L` and `k` indices. If the first `i_0 + 1` bosons are removed from `L` bosons, `L - 1 - i_0` bosons are
left, and the boson `i_a` gets the number `i_a - 1 - i_0`. -/
def shiftWeightByHead {k : ℕ} (P : MvPolynomial (Fin (2 + k)) ℚ) :
    MvPolynomial (Fin (2 + (k + 1))) ℚ :=
  MvPolynomial.aeval (fun i : Fin (2 + k) =>
    if h0 : i.1 = 0 then MvPolynomial.X ⟨0, by omega⟩
    else if h1 : i.1 = 1 then
      MvPolynomial.X ⟨1, by omega⟩ - 1 - MvPolynomial.X ⟨2, by omega⟩
    else
      MvPolynomial.X ⟨i.1 + 1, by omega⟩ - 1 - MvPolynomial.X ⟨2, by omega⟩) P

/-- The value of the polynomial `shiftWeightByHead P` for the tuple that consists of a boson `j` and of bosons after it
is the value of `P` for the `L - 1 - j` bosons after `j`, counted from zero. -/
theorem evalWeight_shiftWeightByHead {k L : ℕ} (P : MvPolynomial (Fin (2 + k)) ℚ) (α : ℚ)
    (j : ℕ) (g : Fin k → Fin (L - 1 - j)) (hj : j < L) :
    let f : Fin (k + 1) → Fin L := Fin.cases ⟨j, hj⟩ (fun a => ⟨j + 1 + (g a).val, by
      have := (g a).isLt; omega⟩)
    evalWeight (shiftWeightByHead P) α f =
      evalWeight P α g := by
  intro f
  unfold evalWeight shiftWeightByHead
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    simp only [MvPolynomial.aeval_X]
    by_cases h0 : i.1 = 0
    · rw [dite_eq_left h0, MvPolynomial.aeval_X, weightEnv_zero]
      have hi : i = ⟨0, by omega⟩ := Fin.ext h0
      rw [hi, weightEnv_zero]
    · by_cases h1 : i.1 = 1
      · rw [dite_eq_right h0, dite_eq_left h1, map_sub, map_sub, map_one,
          MvPolynomial.aeval_X, MvPolynomial.aeval_X, weightEnv_one,
          show (⟨2, by omega⟩ : Fin (2 + (k + 1))) = ⟨2 + (0 : Fin (k + 1)).1, by omega⟩ from rfl,
          weightEnv_idx]
        have hi : i = ⟨1, by omega⟩ := Fin.ext h1
        rw [hi, weightEnv_one]
        have hf0 : (f 0).val = j := by simp [f]
        rw [hf0]
        have hsub : ((L - 1 - j : ℕ) : ℚ) = (L : ℚ) - 1 - (j : ℚ) := by
          rw [Nat.cast_sub (by omega : j ≤ L - 1), Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
        exact hsub.symm
      · rw [dite_eq_right h0, dite_eq_right h1, map_sub, map_sub, map_one,
          MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        have ha_idx : (⟨i.1 + 1, by omega⟩ : Fin (2 + (k + 1))) =
            ⟨2 + (Fin.succ (⟨i.1 - 2, by omega⟩ : Fin k)).1, by simp only [Fin.val_succ]; omega⟩ :=
          Fin.ext (by simp only [Fin.val_succ]; omega)
        have h0_idx : (⟨2, by omega⟩ : Fin (2 + (k + 1))) =
            ⟨2 + (0 : Fin (k + 1)).1, by omega⟩ := rfl
        rw [ha_idx, h0_idx, weightEnv_idx, weightEnv_idx]
        have hi_idx : i = ⟨2 + (⟨i.1 - 2, by omega⟩ : Fin k).1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        conv_rhs => rw [hi_idx, weightEnv_idx]
        have hf0 : (f 0).val = j := by simp [f]
        have hfs : (f (Fin.succ ⟨i.1 - 2, by omega⟩)).val = j + 1 + (g ⟨i.1 - 2, by omega⟩).val := by
          simp [f]
        rw [hf0, hfs]; push_cast; ring

/-- The term that arises from a term `t` by a new first boson with the mode `J₍₋₁₎`. Its value for `L` bosons is
`∑_j J_j₍₋₁₎t_j`, where `t_j` is the value of `t` for the `L - 1 - j` bosons after the boson `j`
(`evalTerm_prependJTerm`). -/
def prependJTerm (t : PolyOrdTerm) : PolyOrdTerm where
  k := t.k + 1
  shape := Fin.cases (Finsupp.single 0 1) t.shape
  shape_ne := fun a => by
    cases a using Fin.cases with
    | zero => simp
    | succ b => exact t.shape_ne b
  weight := shiftWeightByHead t.weight

/-- The polynomial of the term in `sumShiftedAlphaTerm t`: the sum over `0 ≤ j < i_0` of `-α` times the polynomial of
`t` for the bosons after the boson `j` (`shiftWeightByHead`). -/
def sumShiftedAlphaWeight (t : PolyOrdTerm) : MvPolynomial (Fin (2 + t.k)) ℚ :=
  eliminateIdx (0 : Fin (t.k + 1))
    (-MvPolynomial.X ⟨0, by omega⟩ * shiftWeightByHead t.weight)

/-- The expression for `-α ∑_j t_j`, where `t_j` is the value of a term `t` for the `L - 1 - j` bosons after the boson
`j` (`evalExpr_sumShiftedAlphaTerm`). It consists of one term with the shapes of `t`. For a term `t` without bosons
(`k = 0`) it is defined as the empty expression. This case is not needed, because such terms do not occur in
`T_expr E`. -/
def sumShiftedAlphaTerm (t : PolyOrdTerm) : PolyOrdExpr :=
  if t.k = 0 then []
  else
    [⟨t.k, t.shape, t.shape_ne, sumShiftedAlphaWeight t⟩]

/-- The expression for the Miura field `U_s`, which does not depend on `α` and on the number `L` of bosons
(`evalExpr_miuraUExpr`). It is defined by recursion in `s` with the formula
`U_{s+1} = ∑_j (J_j₍₋₁₎U_s^{(j)} - α T U_s^{(j)})`, where the sum is over all bosons `j`, and `U_s^{(j)}` is the
Miura field of the bosons after `j`. -/
def miuraUExpr : ℕ → PolyOrdExpr
  | 0 => vacExpr
  | s + 1 =>
    (miuraUExpr s).map prependJTerm ++ (T_expr (miuraUExpr s)).flatMap sumShiftedAlphaTerm

/-- The Miura field `U_{s+1}` of `L` bosons as a sum over the bosons:
`U_{s+1} = ∑_j (J_j₍₋₁₎U_s^{(j)} - α T U_s^{(j)})`, `0 ≤ j < L`, where `U_s^{(j)}` is the Miura field of the
`L - 1 - j` bosons after the boson `j`. This is the recursion `miuraU_succ_succ`, applied to one boson after the
other. -/
private theorem miuraU_telescope (α : ℚ) (L s : ℕ) :
    FreeBosons.miuraU α L (s + 1) =
      ∑ j ∈ Finset.range L,
        if hj : j < L then
          let shiftR : Fin (L - 1 - j) → Fin L := fun a => ⟨j + 1 + a.1, by omega⟩
          VertexSuperAlgebra.prod (𝕜 := ℚ) (-1) (FreeBosons.J ⟨j, hj⟩)
            (FreeBosons.renameBosons shiftR (FreeBosons.miuraU α (L - 1 - j) s)) -
          α • FreeBosons.renameBosons shiftR
            (FreeBosons.T (FreeBosons.miuraU α (L - 1 - j) s))
        else 0 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [FreeBosons.miuraU_succ_succ, ih, Finset.sum_range_succ']
    rw [dite_eq_left (Nat.zero_lt_succ L)]
    rw [add_comm (FreeBosons.embedSucc _), add_sub_assoc]
    have h0_eq :
        let shiftR : Fin (L + 1 - 1 - 0) → Fin (L + 1) := fun a => ⟨0 + 1 + a.1, by omega⟩
        VertexSuperAlgebra.prod (𝕜 := ℚ) (-1) (FreeBosons.J ⟨0, Nat.zero_lt_succ L⟩)
          (FreeBosons.renameBosons shiftR (FreeBosons.miuraU α (L + 1 - 1 - 0) s)) -
        α • FreeBosons.renameBosons shiftR
          (FreeBosons.T (FreeBosons.miuraU α (L + 1 - 1 - 0) s)) =
        VertexSuperAlgebra.prod (𝕜 := ℚ) (-1) (FreeBosons.J 0)
          (FreeBosons.embedSucc (FreeBosons.miuraU α L s)) -
        α • FreeBosons.T (FreeBosons.embedSucc (FreeBosons.miuraU α L s)) := by
      dsimp only
      have hsub0 : L + 1 - 1 - 0 = L := by omega
      have hgen : ∀ (m : ℕ) (hm : m = L) (shiftR : Fin m → Fin (L + 1))
          (hsh : ∀ a : Fin m, (shiftR a).val = a.1 + 1),
          VertexSuperAlgebra.prod (𝕜 := ℚ) (-1) (FreeBosons.J ⟨0, Nat.zero_lt_succ L⟩)
            (FreeBosons.renameBosons shiftR (FreeBosons.miuraU α m s)) -
          α • FreeBosons.renameBosons shiftR
            (FreeBosons.T (FreeBosons.miuraU α m s)) =
          VertexSuperAlgebra.prod (𝕜 := ℚ) (-1) (FreeBosons.J 0)
            (FreeBosons.embedSucc (FreeBosons.miuraU α L s)) -
          α • FreeBosons.T (FreeBosons.embedSucc (FreeBosons.miuraU α L s)) := by
        rintro m rfl shiftR hsh
        have hren : FreeBosons.renameBosons (κ := α + 1) shiftR (FreeBosons.miuraU α m s) =
            FreeBosons.embedSucc (FreeBosons.miuraU α m s) := by
          apply FreeBosons.ext
          simp only [FreeBosons.embedSucc_apply, FreeBosons.renameBosons_val]
          exact congrArg (fun g => MvPolynomial.rename g _)
            (funext fun ⟨a, r⟩ => Prod.ext (Fin.ext (by simp [hsh a])) rfl)
        have hrenT : FreeBosons.renameBosons (κ := α + 1) shiftR
            (FreeBosons.T (FreeBosons.miuraU α m s)) =
            FreeBosons.T (FreeBosons.embedSucc (FreeBosons.miuraU α m s)) := by
          rw [FreeBosons.renameBosons_T, hren]
        rw [hren, hrenT]; rfl
      exact hgen (L + 1 - 1 - 0) hsub0 (fun a => ⟨0 + 1 + a.1, by omega⟩) (fun a => by dsimp only; omega)
    have hsucc_eq :
        FreeBosons.embedSucc (κ := α + 1)
          (∑ j ∈ Finset.range L,
            if hj : j < L then
              let shiftR : Fin (L - 1 - j) → Fin L := fun a => ⟨j + 1 + a.1, by omega⟩
              VertexSuperAlgebra.prod (𝕜 := ℚ) (-1) (FreeBosons.J ⟨j, hj⟩)
                (FreeBosons.renameBosons shiftR (FreeBosons.miuraU α (L - 1 - j) s)) -
              α • FreeBosons.renameBosons shiftR
                (FreeBosons.T (FreeBosons.miuraU α (L - 1 - j) s))
            else 0) =
        ∑ j ∈ Finset.range L,
          if hj : j + 1 < L + 1 then
            let shiftR : Fin (L + 1 - 1 - (j + 1)) → Fin (L + 1) := fun a => ⟨j + 1 + 1 + a.1, by omega⟩
            VertexSuperAlgebra.prod (𝕜 := ℚ) (-1) (FreeBosons.J ⟨j + 1, hj⟩)
              (FreeBosons.renameBosons shiftR (FreeBosons.miuraU α (L + 1 - 1 - (j + 1)) s)) -
            α • FreeBosons.renameBosons shiftR
              (FreeBosons.T (FreeBosons.miuraU α (L + 1 - 1 - (j + 1)) s))
          else 0 := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjL : j < L := Finset.mem_range.mp hj
      have hjL1 : j + 1 < L + 1 := by omega
      rw [dite_eq_left hjL, dite_eq_left hjL1, map_sub,
        (FreeBosons.embedSucc (κ := α + 1)).map_prod (-1), map_smul]
      have hJ : FreeBosons.embedSucc (κ := α + 1) (FreeBosons.J ⟨j, hjL⟩) =
          FreeBosons.J ⟨j + 1, hjL1⟩ := by
        rw [FreeBosons.embedSucc_apply, FreeBosons.renameBosons_J]; rfl
      rw [hJ]
      have hsub_eq : L + 1 - 1 - (j + 1) = L - 1 - j := by omega
      have hgen : ∀ (m : ℕ) (hm : m = L - 1 - j) (f₁ : Fin (L - 1 - j) → Fin L)
          (f₂ : Fin m → Fin (L + 1))
          (hf : ∀ a : Fin m, (f₁ (Fin.cast hm a)).val + 1 = (f₂ a).val),
          VertexSuperAlgebra.prod (𝕜 := ℚ) (-1) (FreeBosons.J ⟨j + 1, hjL1⟩)
            (FreeBosons.embedSucc
              (FreeBosons.renameBosons f₁ (FreeBosons.miuraU α (L - 1 - j) s))) -
          α • FreeBosons.embedSucc
            (FreeBosons.renameBosons f₁ (FreeBosons.T (FreeBosons.miuraU α (L - 1 - j) s))) =
          VertexSuperAlgebra.prod (𝕜 := ℚ) (-1) (FreeBosons.J ⟨j + 1, hjL1⟩)
            (FreeBosons.renameBosons f₂ (FreeBosons.miuraU α m s)) -
          α • FreeBosons.renameBosons f₂
            (FreeBosons.T (FreeBosons.miuraU α m s)) := by
        rintro m rfl f₁ f₂ hf
        have hren : ∀ (u : FreeBosons ℚ (L - 1 - j) (α + 1)),
            FreeBosons.embedSucc (FreeBosons.renameBosons f₁ u) =
              FreeBosons.renameBosons f₂ u := by
          intro u; apply FreeBosons.ext
          simp only [FreeBosons.embedSucc_apply, FreeBosons.renameBosons_val,
            MvPolynomial.rename_rename]
          exact congrArg (fun g => MvPolynomial.rename g u.val)
            (funext fun ⟨a, r⟩ => Prod.ext (Fin.ext (by
              have hfa := hf a
              simp only [Fin.cast_refl, id_eq] at hfa
              simpa using hfa)) rfl)
        rw [hren, hren]
      exact hgen (L + 1 - 1 - (j + 1)) hsub_eq
        (fun a => ⟨j + 1 + a.1, by have := a.isLt; omega⟩)
        (fun a => ⟨j + 1 + 1 + a.1, by have := a.isLt; omega⟩)
        (fun a => by simp only [Fin.val_cast]; omega)
    rw [h0_eq, hsucc_eq]; abel

/-- In every term of the expression `T_term t` at least one boson occurs. -/
private theorem T_term_k_ne_zero (t : PolyOrdTerm) :
    ∀ u ∈ T_term t, u.k ≠ 0 := by
  rcases t with ⟨k, shape, shape_ne, weight⟩
  intro u hu
  unfold T_term at hu
  dsimp only at hu
  rcases List.mem_map.mp hu with ⟨ν, hν, rfl⟩
  have hν_supp : ν ∈ (FreeBosons.T_poly (𝕜 := ℚ) k
      (MvPolynomial.monomial (embedShape id shape) 1)).support :=
    Finset.mem_toList.mp hν
  cases k with
  | zero =>
    have hm0 : embedShape (id : Fin 0 → Fin 0) shape = 0 := by
      ext ⟨a, _⟩; exact Fin.elim0 a
    rw [hm0, MvPolynomial.monomial_zero', FreeBosons.T_poly_C] at hν_supp
    simp at hν_supp
  | succ k' =>
    have hν_ne : ν ≠ 0 := by
      have hdeg := PolyDegEq_T_poly (𝕜 := ℚ) (L := k' + 1) (d := monoDeg (embedShape id shape))
        (p := MvPolynomial.monomial (embedShape id shape) 1) (fun m hm => by
          have hmeq : m = embedShape id shape := by
            by_contra hne
            exact MvPolynomial.mem_support_iff.mp hm (by rw [MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm hne)])
          subst hmeq; rfl) ν hν_supp
      intro h0; subst h0
      rw [monoDeg_zero] at hdeg
      have hpos : 0 < monoDeg (embedShape (id : Fin (k' + 1) → Fin (k' + 1)) shape) := by
        let a0 : Fin (k' + 1) := 0
        obtain ⟨r, hr⟩ := Finsupp.support_nonempty_iff.mpr (shape_ne a0)
        have hmem : (a0, r) ∈ (embedShape (id : Fin (k' + 1) → Fin (k' + 1)) shape).support := by
          rw [Finsupp.mem_support_iff]
          change embedShape (id : Fin (k' + 1) → Fin (k' + 1)) shape (id a0, r) ≠ 0
          rw [embedShape_apply_of_inj Function.injective_id]
          exact Finsupp.mem_support_iff.mp hr
        have hle : embedShape (id : Fin (k' + 1) → Fin (k' + 1)) shape (a0, r) ≤
            monoDeg (embedShape (id : Fin (k' + 1) → Fin (k' + 1)) shape) :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
        have hval_pos : 0 < embedShape (id : Fin (k' + 1) → Fin (k' + 1)) shape (a0, r) :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
        omega
      omega
    have hcontract_ne : ∀ (m : ℕ) (s : Fin m → (ℕ →₀ ℕ)) (w : MvPolynomial (Fin (2 + m)) ℚ),
        (∃ a, s a ≠ 0) → (contractTerm m s w).k ≠ 0 := by
      intro m
      induction m with
      | zero => rintro _ _ ⟨a, _⟩; exact Fin.elim0 a
      | succ m ihm =>
        intro s w hs
        classical
        unfold contractTerm
        split_ifs with hall
        · exact Nat.succ_ne_zero m
        · have hex : ∃ r : Fin (m + 1), s r = 0 := by
            by_contra h; push Not at h; exact hall h
          let r := Classical.choose hex
          have hr0 : s r = 0 := Classical.choose_spec hex
          rcases hs with ⟨a, ha⟩
          have har : a ≠ r := fun h => ha (h ▸ hr0)
          obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq har
          exact ihm (s ∘ r.succAbove) (eliminateIdx r w) ⟨b, ha⟩
    obtain ⟨⟨a, r⟩, har⟩ := Finsupp.support_nonempty_iff.mpr hν_ne
    refine hcontract_ne (k' + 1) (shapeOfMono ν) _ ⟨a, ?_⟩
    intro h0
    have h1 := congrArg (fun f : ℕ →₀ ℕ => f r) h0
    simp only [shapeOfMono, Finsupp.coe_zero, Pi.zero_apply] at h1
    exact Finsupp.mem_support_iff.mp har h1

/-- The value of the term `prependJTerm t` for `L` bosons is `∑_j J_j₍₋₁₎t_j`, `0 ≤ j < L`, where `t_j` is the value of
`t` for the `L - 1 - j` bosons after the boson `j`. -/
private theorem evalTerm_prependJTerm (t : PolyOrdTerm) (α : ℚ) (L : ℕ) :
    evalTerm (prependJTerm t) α L =
      ∑ j ∈ Finset.range L,
        if hj : j < L then
          let shiftR : Fin (L - 1 - j) → Fin L := fun a => ⟨j + 1 + a.1, by omega⟩
          VertexSuperAlgebra.prod (𝕜 := ℚ) (-1) (FreeBosons.J ⟨j, hj⟩)
            (FreeBosons.renameBosons shiftR (evalTerm t α (L - 1 - j)))
        else 0 := by
  apply FreeBosons.ext
  rw [val_sum_Q]
  change ∑ f ∈ OrderedTuples (t.k + 1) L,
      MvPolynomial.monomial (embedShape f (prependJTerm t).shape)
        (evalWeight (shiftWeightByHead t.weight) α f) =
    ∑ j ∈ Finset.range L,
      (if hj : j < L then
        VertexSuperAlgebra.prod (𝕜 := ℚ) (-1) (FreeBosons.J ⟨j, hj⟩)
          (FreeBosons.renameBosons (fun a : Fin (L - 1 - j) => ⟨j + 1 + a.1, by omega⟩)
            (evalTerm t α (L - 1 - j)))
       else 0).val
  rw [← Finset.sum_fiberwise_of_maps_to (s := OrderedTuples (t.k + 1) L) (t := Finset.range L)
    (g := fun f : Fin (t.k + 1) → Fin L => (f 0).val) (fun f _ => Finset.mem_range.mpr (f 0).isLt)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjL : j < L := Finset.mem_range.mp hj
  rw [dite_eq_left hjL, FreeBosons.prod_J,
    show (-1 : ℤ) = -1 - ((0 : ℕ) : ℤ) by omega, FreeBosons.aMode_neg_val,
    FreeBosons.renameBosons_val]
  change ∑ f ∈ (OrderedTuples (t.k + 1) L).filter (fun f => (f 0).val = j),
      MvPolynomial.monomial (embedShape f (prependJTerm t).shape)
        (evalWeight (shiftWeightByHead t.weight) α f) =
    MvPolynomial.X (⟨j, hjL⟩, 0) * MvPolynomial.rename (fun p : Fin (L - 1 - j) × ℕ =>
      (⟨j + 1 + p.1.1, by omega⟩, p.2))
        (∑ g ∈ OrderedTuples t.k (L - 1 - j),
          MvPolynomial.monomial (embedShape g t.shape) (evalWeight t.weight α g))
  rw [map_sum, Finset.mul_sum]
  refine (Finset.sum_nbij
    (fun g : Fin t.k → Fin (L - 1 - j) =>
      Fin.cases (⟨j, hjL⟩ : Fin L) (fun a => ⟨j + 1 + (g a).val, by have := (g a).isLt; omega⟩))
    ?_ ?_ ?_ ?_).symm
  · intro g hg
    rw [Finset.mem_filter, mem_OrderedTuples]
    have hgs := mem_OrderedTuples.mp hg
    refine ⟨?_, by simp⟩
    intro i₁ i₂ hlt
    cases i₁ using Fin.cases with
    | zero =>
      cases i₂ using Fin.cases with
      | zero => exact absurd hlt (lt_irrefl _)
      | succ b => exact Fin.lt_def.mpr (by simp only [Fin.cases_zero, Fin.cases_succ]; omega)
    | succ a =>
      cases i₂ using Fin.cases with
      | zero => exact absurd hlt (not_lt.mpr (Fin.zero_le _))
      | succ b =>
        have hab : a < b := Fin.succ_lt_succ_iff.mp hlt
        have hltg : (g a).val < (g b).val := hgs hab
        exact Fin.lt_def.mpr (by simp only [Fin.cases_succ]; omega)
  · intro g₁ _ g₂ _ heq
    funext a
    have h := congrArg (fun f : Fin (t.k + 1) → Fin L => (f (Fin.succ a)).val) heq
    simp only [Fin.cases_succ] at h
    exact Fin.ext (by omega)
  · intro f hf
    simp only [Finset.mem_coe, Finset.mem_filter, mem_OrderedTuples] at hf
    rcases hf with ⟨hfs, hf0⟩
    let g : Fin t.k → Fin (L - 1 - j) := fun a =>
      ⟨(f (Fin.succ a)).val - (j + 1), by
        have hlt : j < (f (Fin.succ a)).val := hf0 ▸ hfs (Fin.succ_pos a)
        have hltL := (f (Fin.succ a)).isLt
        omega⟩
    refine ⟨g, ?_, ?_⟩
    · rw [Finset.mem_coe, mem_OrderedTuples]
      intro a₁ a₂ hlt
      have h1 : (f (Fin.succ a₁)).val < (f (Fin.succ a₂)).val := hfs (Fin.succ_lt_succ_iff.mpr hlt)
      have hj1 : j < (f (Fin.succ a₁)).val := hf0 ▸ hfs (Fin.succ_pos a₁)
      exact Fin.lt_def.mpr (by dsimp only [g]; omega)
    · funext i
      cases i using Fin.cases with
      | zero => exact Fin.ext (by simp [hf0])
      | succ a =>
        have hj1 : j < (f (Fin.succ a)).val := hf0 ▸ hfs (Fin.succ_pos a)
        exact Fin.ext (by simp only [Fin.cases_succ, g]; omega)
  · intro g _
    rw [MvPolynomial.rename_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
      evalWeight_shiftWeightByHead t.weight α j g hjL]
    congr 1
    refine congrArg MvPolynomial.monomial ?_
    unfold embedShape prependJTerm
    rw [Fin.sum_univ_succ, mapDomain_finset_sum]
    refine congrArg₂ (Add.add : ((Fin L × ℕ) →₀ ℕ) → _ → _) ?_ ?_
    · dsimp only
      rw [Fin.cases_zero, Fin.cases_zero, Finsupp.mapDomain_single]
    · refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only
      rw [Fin.cases_succ, Fin.cases_succ, ← Finsupp.mapDomain_comp]; rfl

private theorem sum_orderedTuples_head_fiber {k L j : ℕ} (hjL : j < L)
    {M : Type*} [AddCommMonoid M] (F : (Fin (k + 1) → Fin L) → M) :
    ∑ f' ∈ (OrderedTuples (k + 1) L).filter (fun f' => (f' 0).val = j), F f' =
      ∑ g ∈ OrderedTuples k (L - 1 - j),
        F (Fin.cases (⟨j, hjL⟩ : Fin L) (fun a => ⟨j + 1 + (g a).val, by have := (g a).isLt; omega⟩)) := by
  refine (Finset.sum_nbij
    (fun g : Fin k → Fin (L - 1 - j) =>
      Fin.cases (⟨j, hjL⟩ : Fin L) (fun a => ⟨j + 1 + (g a).val, by have := (g a).isLt; omega⟩))
    ?_ ?_ ?_ ?_).symm
  · intro g hg
    rw [Finset.mem_filter, mem_OrderedTuples]
    have hgs := mem_OrderedTuples.mp hg
    refine ⟨?_, by simp⟩
    intro i₁ i₂ hlt
    cases i₁ using Fin.cases with
    | zero =>
      cases i₂ using Fin.cases with
      | zero => exact absurd hlt (lt_irrefl _)
      | succ b => exact Fin.lt_def.mpr (by simp only [Fin.cases_zero, Fin.cases_succ]; omega)
    | succ a =>
      cases i₂ using Fin.cases with
      | zero => exact absurd hlt (not_lt.mpr (Fin.zero_le _))
      | succ b =>
        have hltg : (g a).val < (g b).val := hgs (Fin.succ_lt_succ_iff.mp hlt)
        exact Fin.lt_def.mpr (by simp only [Fin.cases_succ]; omega)
  · intro g₁ _ g₂ _ heq
    funext a
    have h := congrArg (fun f' : Fin (k + 1) → Fin L => (f' (Fin.succ a)).val) heq
    simp only [Fin.cases_succ] at h
    exact Fin.ext (by omega)
  · intro f' hf'
    simp only [Finset.mem_coe, Finset.mem_filter, mem_OrderedTuples] at hf'
    rcases hf' with ⟨hfs, hf0⟩
    let g : Fin k → Fin (L - 1 - j) := fun a =>
      ⟨(f' (Fin.succ a)).val - (j + 1), by
        have hlt : j < (f' (Fin.succ a)).val := hf0 ▸ hfs (Fin.succ_pos a)
        have hltL := (f' (Fin.succ a)).isLt
        omega⟩
    refine ⟨g, ?_, ?_⟩
    · rw [Finset.mem_coe, mem_OrderedTuples]
      intro a₁ a₂ hlt
      have h1 : (f' (Fin.succ a₁)).val < (f' (Fin.succ a₂)).val := hfs (Fin.succ_lt_succ_iff.mpr hlt)
      have hj1 : j < (f' (Fin.succ a₁)).val := hf0 ▸ hfs (Fin.succ_pos a₁)
      exact Fin.lt_def.mpr (by dsimp only [g]; omega)
    · funext i
      cases i using Fin.cases with
      | zero => exact Fin.ext (by simp [hf0])
      | succ a =>
        have hj1 : j < (f' (Fin.succ a)).val := hf0 ▸ hfs (Fin.succ_pos a)
        exact Fin.ext (by simp only [Fin.cases_succ, g]; omega)
  · intro _ _; rfl

private theorem evalWeight_sumShiftedAlphaWeight (t : PolyOrdTerm) (α : ℚ) {L : ℕ}
    {f : Fin t.k → Fin L} (hf : f ∈ OrderedTuples t.k L) :
    evalWeight (sumShiftedAlphaWeight t) α f =
      ∑ f' ∈ (OrderedTuples (t.k + 1) L).filter (fun f' => f' ∘ Fin.succ = f),
        evalWeight (-MvPolynomial.X ⟨0, by omega⟩ * shiftWeightByHead t.weight) α f' := by
  unfold sumShiftedAlphaWeight
  rw [evalWeight_eliminateIdx_fiber (0 : Fin (t.k + 1)) _ α hf, Fin.succAbove_zero]

private theorem evalTerm_val (t : PolyOrdTerm) (α : ℚ) (L : ℕ) :
    (evalTerm t α L).val =
      ∑ f ∈ OrderedTuples t.k L,
        MvPolynomial.monomial (embedShape f t.shape) (evalWeight t.weight α f) := rfl

private theorem evalTerm_sumShiftedAlphaWeight_val (t : PolyOrdTerm) (α : ℚ) (L : ℕ) :
    (evalTerm ⟨t.k, t.shape, t.shape_ne, sumShiftedAlphaWeight t⟩ α L).val =
      ∑ f' ∈ OrderedTuples (t.k + 1) L,
        MvPolynomial.monomial (embedShape (f' ∘ Fin.succ) t.shape)
          (evalWeight (-MvPolynomial.X ⟨0, by omega⟩ * shiftWeightByHead t.weight) α f') := by
  let P₀ : MvPolynomial (Fin (2 + (t.k + 1))) ℚ :=
    -MvPolynomial.X ⟨0, by omega⟩ * shiftWeightByHead t.weight
  have h1 :
      (evalTerm ⟨t.k, t.shape, t.shape_ne, sumShiftedAlphaWeight t⟩ α L).val =
      ∑ f ∈ OrderedTuples t.k L,
        ∑ f' ∈ (OrderedTuples (t.k + 1) L).filter (fun f' => f' ∘ Fin.succ = f),
          MvPolynomial.monomial (embedShape (f' ∘ Fin.succ) t.shape) (evalWeight P₀ α f') := by
    rw [evalTerm_val]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [evalWeight_sumShiftedAlphaWeight t α hf, map_sum]
    exact Finset.sum_congr rfl fun f' hf' => by rw [(Finset.mem_filter.mp hf').2]
  rw [h1]
  exact Finset.sum_fiberwise_of_maps_to (s := OrderedTuples (t.k + 1) L) (t := OrderedTuples t.k L)
    (g := fun f' => f' ∘ Fin.succ) (fun f' hf' =>
      mem_OrderedTuples.mpr ((mem_OrderedTuples.mp hf').comp Fin.strictMono_succ)) _

/-- If at least one boson occurs in the term `t`, the value of the expression `sumShiftedAlphaTerm t` for `L` bosons is
`-α ∑_j t_j`, `0 ≤ j < L`, where `t_j` is the value of `t` for the `L - 1 - j` bosons after the boson `j`. -/
private theorem evalExpr_sumShiftedAlphaTerm (t : PolyOrdTerm) (htk : t.k ≠ 0) (α : ℚ) (L : ℕ) :
    evalExpr (sumShiftedAlphaTerm t) α L =
      ∑ j ∈ Finset.range L,
        if hj : j < L then
          let shiftR : Fin (L - 1 - j) → Fin L := fun a => ⟨j + 1 + a.1, by omega⟩
          (-α) • FreeBosons.renameBosons shiftR (evalTerm t α (L - 1 - j))
        else 0 := by
  unfold sumShiftedAlphaTerm
  rw [ite_eq_right htk]
  simp only [evalExpr_cons, evalExpr_nil, add_zero]
  apply FreeBosons.ext
  rw [val_sum_Q, evalTerm_sumShiftedAlphaWeight_val t α L]
  rw [← Finset.sum_fiberwise_of_maps_to (s := OrderedTuples (t.k + 1) L) (t := Finset.range L)
    (g := fun f' : Fin (t.k + 1) → Fin L => (f' 0).val) (fun f' _ => Finset.mem_range.mpr (f' 0).isLt)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjL : j < L := Finset.mem_range.mp hj
  rw [dite_eq_left hjL, sum_orderedTuples_head_fiber hjL]
  rw [FreeBosons.smul_val, FreeBosons.renameBosons_val, evalTerm_val]
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [MvPolynomial.rename_monomial, MvPolynomial.smul_monomial, smul_eq_mul]
  have hevP0 : evalWeight (-MvPolynomial.X ⟨0, by omega⟩ * shiftWeightByHead t.weight) α
      (Fin.cases (⟨j, hjL⟩ : Fin L) (fun a => ⟨j + 1 + (g a).val, by have := (g a).isLt; omega⟩)) =
      (-α) * evalWeight t.weight α g := by
    unfold evalWeight
    rw [map_mul, map_neg, MvPolynomial.aeval_X, weightEnv_zero]
    exact congrArg ((-α) * ·) (evalWeight_shiftWeightByHead t.weight α j g hjL)
  rw [hevP0]
  refine congrArg (fun m => MvPolynomial.monomial m ((-α) * evalWeight t.weight α g)) ?_
  rw [← embedShape_comp (fun a : Fin (L - 1 - j) => (⟨j + 1 + a.1, by omega⟩ : Fin L)) g t.shape]
  exact congrArg (fun h => embedShape h t.shape)
    (funext fun a => by simp only [Function.comp_apply, Fin.cases_succ])

/-- The value of the expression `miuraUExpr s` is the Miura field `U_s` of `L` bosons of level `α + 1`, for every
`s ≥ 0`, every rational number `α` and every natural number `L`. -/
theorem evalExpr_miuraUExpr (s : ℕ) (α : ℚ) (L : ℕ) :
    evalExpr (miuraUExpr s) α L = FreeBosons.miuraU α L s := by
  induction s generalizing L with
  | zero =>
    rw [miuraUExpr, evalExpr_vacExpr, FreeBosons.miuraU_zero_spin]
  | succ s ih =>
    rw [miuraUExpr, evalExpr_append, miuraU_telescope]
    have hsplit_tele :
        (∑ j ∈ Finset.range L,
          if hj : j < L then
            let shiftR : Fin (L - 1 - j) → Fin L := fun a => ⟨j + 1 + a.1, by omega⟩
            VertexSuperAlgebra.prod (𝕜 := ℚ) (-1) (FreeBosons.J ⟨j, hj⟩)
              (FreeBosons.renameBosons shiftR (FreeBosons.miuraU α (L - 1 - j) s)) -
            α • FreeBosons.renameBosons shiftR
              (FreeBosons.T (FreeBosons.miuraU α (L - 1 - j) s))
          else 0) =
        (∑ j ∈ Finset.range L,
          if hj : j < L then
            let shiftR : Fin (L - 1 - j) → Fin L := fun a => ⟨j + 1 + a.1, by omega⟩
            VertexSuperAlgebra.prod (𝕜 := ℚ) (-1) (FreeBosons.J ⟨j, hj⟩)
              (FreeBosons.renameBosons shiftR (evalExpr (miuraUExpr s) α (L - 1 - j)))
          else 0) +
        (∑ j ∈ Finset.range L,
          if hj : j < L then
            let shiftR : Fin (L - 1 - j) → Fin L := fun a => ⟨j + 1 + a.1, by omega⟩
            (-α) • FreeBosons.renameBosons shiftR
              (evalExpr (T_expr (miuraUExpr s)) α (L - 1 - j))
          else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjL : j < L := Finset.mem_range.mp hj
      rw [dite_eq_left hjL, dite_eq_left hjL, dite_eq_left hjL,
        ih (L - 1 - j), evalExpr_T_expr, ih (L - 1 - j), neg_smul, sub_eq_add_neg]
    rw [hsplit_tele]
    congr 1
    · have hlist : ∀ E : PolyOrdExpr,
          evalExpr (E.map prependJTerm) α L =
            ∑ j ∈ Finset.range L,
              if hj : j < L then
                let shiftR : Fin (L - 1 - j) → Fin L := fun a => ⟨j + 1 + a.1, by omega⟩
                VertexSuperAlgebra.prod (𝕜 := ℚ) (-1) (FreeBosons.J ⟨j, hj⟩)
                  (FreeBosons.renameBosons shiftR (evalExpr E α (L - 1 - j)))
              else 0 := by
        intro E
        induction E with
        | nil =>
          symm
          exact Finset.sum_eq_zero fun j _ => by split_ifs <;> simp
        | cons t tl ihtl =>
          rw [List.map_cons, evalExpr_cons, evalTerm_prependJTerm t α L, ihtl, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjL : j < L := Finset.mem_range.mp hj
          rw [dite_eq_left hjL, dite_eq_left hjL, dite_eq_left hjL]
          dsimp only
          rw [evalExpr_cons, map_add, map_add]
      exact hlist (miuraUExpr s)
    · have hlist2 : ∀ E : PolyOrdExpr, (∀ t ∈ E, t.k ≠ 0) →
          evalExpr (E.flatMap sumShiftedAlphaTerm) α L =
            ∑ j ∈ Finset.range L,
              if hj : j < L then
                let shiftR : Fin (L - 1 - j) → Fin L := fun a => ⟨j + 1 + a.1, by omega⟩
                (-α) • FreeBosons.renameBosons shiftR (evalExpr E α (L - 1 - j))
              else 0 := by
        intro E
        induction E with
        | nil =>
          intro _
          symm
          exact Finset.sum_eq_zero fun j _ => by split_ifs <;> simp
        | cons t tl ihtl =>
          intro hne
          rw [List.flatMap_cons, evalExpr_append,
            evalExpr_sumShiftedAlphaTerm t (hne t (List.mem_cons_self)) α L,
            ihtl (fun u hu => hne u (List.mem_cons_of_mem t hu)), ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjL : j < L := Finset.mem_range.mp hj
          rw [dite_eq_left hjL, dite_eq_left hjL, dite_eq_left hjL]
          dsimp only
          rw [evalExpr_cons, map_add, smul_add]
      refine hlist2 (T_expr (miuraUExpr s)) fun u hu => ?_
      rcases List.mem_flatMap.mp hu with ⟨t, _, hut⟩
      exact T_term_k_ne_zero t u hut

/-- The expression for the Miura monomial of `m`, which does not depend on `α` and on the number `L` of bosons
(`evalExpr_pbwExpr`). -/
def pbwExpr (m : WMonomial) : PolyOrdExpr :=
  (wMonList m).foldr
    (fun p acc => prodExpr (-1) ((T_expr^[p.2]) (miuraUExpr (p.1 + 1))) acc)
    vacExpr

/-- The value of the expression `pbwExpr m` is the Miura monomial of `m` in `L` bosons of level `α + 1`, for every
rational number `α` and every natural number `L`. -/
theorem evalExpr_pbwExpr (m : WMonomial) (α : ℚ) (L : ℕ) :
    evalExpr (pbwExpr m) α L = evalMiuraPBW α L m := by
  unfold pbwExpr evalMiuraPBW
  have hT_iter : ∀ (r : ℕ) (E : PolyOrdExpr),
      evalExpr ((T_expr^[r]) E) α L =
        ((FreeBosons.T (L := L) (κ := α + 1))^[r]) (evalExpr E α L) := by
    intro r E
    induction r with
    | zero => rfl
    | succ r ihr => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', evalExpr_T_expr, ihr]
  induction (wMonList m) with
  | nil => exact evalExpr_vacExpr α L
  | cons p tl ih =>
    simp only [List.foldr_cons]
    rw [evalExpr_prodExpr, hT_iter, evalExpr_miuraUExpr, ih]

end PolyOrdSection

end W1Infinity.Fock
