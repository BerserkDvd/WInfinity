module

public import W1Infinity.Construction.Miura
public import Mathlib.Data.Nat.Pairing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ordered PBW monomials and the rank filtration

The fields `U₁, U₂, …` of `W_{1+∞}` have the spins `1, 2, …`, and the algebra has a basis of Poincaré–Birkhoff–Witt
(PBW) type, the ordered products of their derivatives `Tʳ U_{s+1}`. This file contains the labels of this basis and
their values in free bosons. A *letter* is a pair `(s, r)` of natural numbers, which stands for `Tʳ U_{s+1}`. A
*monomial* (`WMonomial`) is a finite multiset of letters, given by the multiplicities `m(s, r)`.

* `wMonWeight m = ∑ m(s, r) (s + r + 1)` is the conformal weight of `m`. `wMonPolyDeg m = ∑ m(s, r) (s + 1)` is the
  degree of its leading term, a polynomial in the modes of the free bosons.
* `WMonomialOfWeight w` is the set of the monomials of weight `w`. It is finite (`instFiniteWMonomialOfWeight`).
* `inFilt L m` says that all letters of `m` have `s < L`, so that only the fields `U₁, …, U_L` occur. Every monomial of
  weight at most `L` has this property (`inFilt_of_weight_le`). This is the filtration of Gaiotto, Rapčák and Zhou,
  arXiv:2309.16929, Definition 4.2.1, by the number `L` of free bosons, the *rank*.
* `wMonList m` is the list of the letters of `m`, with their multiplicities, in a fixed order. The order is a
  convention. It comes from a numbering of the pairs `(s, r)`.
* `evalMiuraPBW α L m` is the *Miura monomial* `a₁₍₋₁₎(a₂₍₋₁₎(⋯ |0⟩))` in `L` free bosons of level `α + 1`. Here `α` is
  an element of a commutative `ℚ`-algebra, and `a₁, a₂, …` are the derivatives `Tʳ U_{s+1}` of the Miura fields of these
  bosons, one for every entry `(s, r)` of `wMonList m`.

Two properties of the Miura monomials with `inFilt L m` are not proved here but in `W1Infinity.Construction.FixedRank`:
they are linearly independent, and their span is closed under all products.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Fock

open VertexAlgebraTools

open scoped TensorProduct

/-! ### The monomials and the filtration by the spins (Gaiotto, Rapčák and Zhou, arXiv:2309.16929, Def. 4.2.1) -/

/-- A monomial in the letters `(s, r)`, `s, r ≥ 0`, given by the multiplicity `m(s, r)` of every letter. Only finitely
many of the multiplicities are different from zero. The letter `(s, r)` stands for the derivative `Tʳ U_{s+1}` of
the field `U_{s+1}` of spin `s + 1`, which has the conformal weight `s + r + 1`. The monomials label a basis of
`W_{1+∞}` of Poincaré–Birkhoff–Witt (PBW) type. -/
abbrev WMonomial : Type := (ℕ × ℕ) →₀ ℕ

/-- The conformal weight `∑ m(s, r) (s + r + 1)` of a monomial `m`. The sum is over all letters `(s, r)`. -/
def wMonWeight (m : WMonomial) : ℕ :=
  m.sum fun p k => k * (p.1 + p.2 + 1)

/-- The sum `∑ m(s, r) (s + 1)` of the spins of the letters of a monomial `m`, in which derivatives do not count. It is
the degree of the leading term of the Miura monomial of `m`, a polynomial in the modes of free bosons
(`evalMiuraPBW_top_deg` in `W1Infinity.Construction.Symbols`). -/
def wMonPolyDeg (m : WMonomial) : ℕ :=
  m.sum fun p k => k * (p.1 + 1)

theorem wMonWeight_zero : wMonWeight 0 = 0 := by simp [wMonWeight]

theorem wMonPolyDeg_zero : wMonPolyDeg 0 = 0 := by simp [wMonPolyDeg]

theorem wMonWeight_single (s r k : ℕ) :
    wMonWeight (Finsupp.single (s, r) k) = k * (s + r + 1) := by
  simp [wMonWeight]

theorem wMonPolyDeg_single (s r k : ℕ) :
    wMonPolyDeg (Finsupp.single (s, r) k) = k * (s + 1) := by
  simp [wMonPolyDeg]

/-- The conformal weight of a product of two monomials, in which the multiplicities are added, is the sum of the weights
of the monomials. -/
theorem wMonWeight_add (m₁ m₂ : WMonomial) :
    wMonWeight (m₁ + m₂) = wMonWeight m₁ + wMonWeight m₂ := by
  unfold wMonWeight
  rw [Finsupp.sum_add_index']
  · intro _; simp
  · intro _ _ _; ring

theorem wMonPolyDeg_add (m₁ m₂ : WMonomial) :
    wMonPolyDeg (m₁ + m₂) = wMonPolyDeg m₁ + wMonPolyDeg m₂ := by
  unfold wMonPolyDeg
  rw [Finsupp.sum_add_index']
  · intro _; simp
  · intro _ _ _; ring

/-- A letter `(s, r)` that occurs in `m` with the multiplicity `m(s, r)` contributes `m(s, r) (s + r + 1)` to the weight
of `m`, so this number is at most the weight of `m`. -/
theorem mem_support_wMonWeight_le {m : WMonomial} {p : ℕ × ℕ} (hp : p ∈ m.support) :
    m p * (p.1 + p.2 + 1) ≤ wMonWeight m :=
  Finset.single_le_sum (f := fun q => m q * (q.1 + q.2 + 1)) (fun _ _ => Nat.zero_le _) hp

/-- If the letter `(s, r)` occurs in `m`, then `s` is less than the conformal weight of `m`. -/
theorem mem_support_fst_lt_wMonWeight {m : WMonomial} {p : ℕ × ℕ} (hp : p ∈ m.support) :
    p.1 < wMonWeight m := by
  have hpos : 1 ≤ m p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  have hle := mem_support_wMonWeight_le hp
  have h1 : 1 * (p.1 + p.2 + 1) ≤ m p * (p.1 + p.2 + 1) := Nat.mul_le_mul_right _ hpos
  omega

/-- If the letter `(s, r)` occurs in `m`, then `r` is less than the conformal weight of `m`. -/
theorem mem_support_snd_lt_wMonWeight {m : WMonomial} {p : ℕ × ℕ} (hp : p ∈ m.support) :
    p.2 < wMonWeight m := by
  have hpos : 1 ≤ m p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  have hle := mem_support_wMonWeight_le hp
  have h1 : 1 * (p.1 + p.2 + 1) ≤ m p * (p.1 + p.2 + 1) := Nat.mul_le_mul_right _ hpos
  omega

/-- The multiplicity of every letter in `m` is at most the conformal weight of `m`. -/
theorem apply_le_wMonWeight (m : WMonomial) (p : ℕ × ℕ) : m p ≤ wMonWeight m := by
  by_cases hp : p ∈ m.support
  · have hle := mem_support_wMonWeight_le hp
    have h1 : m p * 1 ≤ m p * (p.1 + p.2 + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  · have h0 : m p = 0 := Finsupp.notMem_support_iff.mp hp
    omega

/-- The monomials of conformal weight `w`. They are finite in number (`instFiniteWMonomialOfWeight`), and they label a
basis of the space of the vectors of weight `w` in `W_{1+∞}`, which is `W_{-w}` in the notation of
Gaiotto–Rapčák–Zhou, Def. 4.2.1. -/
abbrev WMonomialOfWeight (w : ℕ) : Type := { m : WMonomial // wMonWeight m = w }

/-- The table of the multiplicities `m(s, r)`, `0 ≤ s, r < w`, of a monomial `m` of weight `w`. The multiplicities are
at most `w`, and all letters `(s, r)` of `m` satisfy `s, r < w`. So the table determines `m`, and there are only
finitely many tables. -/
private def encodeWMon (w : ℕ) (m : WMonomialOfWeight w) : Fin w × Fin w → Fin (w + 1) :=
  fun p => ⟨m.1 (p.1.1, p.2.1), by
    have h := apply_le_wMonWeight m.1 (p.1.1, p.2.1)
    rw [m.2] at h
    exact Nat.lt_succ_of_le h⟩

private theorem encodeWMon_injective (w : ℕ) : Function.Injective (encodeWMon w) := by
  intro ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ h
  apply Subtype.ext
  ext ⟨s, r⟩
  by_cases hs : s < w
  · by_cases hr : r < w
    · have hval := congrArg (fun f : Fin w × Fin w → Fin (w + 1) => (f (⟨s, hs⟩, ⟨r, hr⟩)).1) h
      simpa [encodeWMon] using hval
    · have h1 : (s, r) ∉ m₁.support := fun hp => hr (hm₁ ▸ mem_support_snd_lt_wMonWeight hp)
      have h2 : (s, r) ∉ m₂.support := fun hp => hr (hm₂ ▸ mem_support_snd_lt_wMonWeight hp)
      rw [Finsupp.notMem_support_iff.mp h1, Finsupp.notMem_support_iff.mp h2]
  · have h1 : (s, r) ∉ m₁.support := fun hp => hs (hm₁ ▸ mem_support_fst_lt_wMonWeight hp)
    have h2 : (s, r) ∉ m₂.support := fun hp => hs (hm₂ ▸ mem_support_fst_lt_wMonWeight hp)
    rw [Finsupp.notMem_support_iff.mp h1, Finsupp.notMem_support_iff.mp h2]

/-- There are only finitely many monomials of a given conformal weight `w`. -/
instance instFiniteWMonomialOfWeight (w : ℕ) : Finite (WMonomialOfWeight w) :=
  Finite.of_injective (encodeWMon w) (encodeWMon_injective w)

/-- The monomials of conformal weight `w` as a finite set, over which one can take sums. -/
noncomputable instance instFintypeWMonomialOfWeight (w : ℕ) : Fintype (WMonomialOfWeight w) :=
  Fintype.ofFinite (WMonomialOfWeight w)

/-- The condition that all letters `(s, r)` of the monomial `m` have `s < L`, so that only the fields `U₁, …, U_L` of
spin at most `L` occur in it. The monomials with this property label a basis of the subspace `F_L` of `W_{1+∞}` in
the filtration of Gaiotto–Rapčák–Zhou, Def. 4.2.1. -/
def inFilt (L : ℕ) (m : WMonomial) : Prop :=
  ∀ p ∈ m.support, p.1 < L

/-- A monomial of conformal weight at most `L` contains only fields of spin at most `L`. So for each weight all
monomials of this weight satisfy `inFilt L` if `L` is large. -/
theorem inFilt_of_weight_le {L : ℕ} {m : WMonomial} (h : wMonWeight m ≤ L) : inFilt L m :=
  fun _ hp => lt_of_lt_of_le (mem_support_fst_lt_wMonWeight hp) h

/-- The list of the letters of a monomial `m`, in which every letter `(s, r)` occurs `m(s, r)` times, in a fixed order.
The order is a convention: the letters are ordered by the numbers `Nat.pair s r`, where `Nat.pair` is a bijection
between the pairs of natural numbers and the natural numbers. -/
def wMonList (m : WMonomial) : List (ℕ × ℕ) :=
  ((m.support.image (fun p => Nat.pair p.1 p.2)).sort (· ≤ ·)).flatMap
    (fun n => List.replicate (m (Nat.unpair n)) (Nat.unpair n))

theorem wMonList_zero : wMonList 0 = [] := by
  simp [wMonList]

theorem wMonList_single_one (p : ℕ × ℕ) : wMonList (Finsupp.single p 1) = [p] := by
  simp [wMonList, Nat.unpair_pair]

/-- A product over the list of the letters of `m`, with values `f(s, r)` in a commutative monoid, is the product of the
powers `f(s, r)^{m(s, r)}`. -/
theorem prod_map_wMonList {M : Type*} [CommMonoid M] (m : WMonomial) (f : ℕ × ℕ → M) :
    ((wMonList m).map f).prod = m.prod fun p k => (f p) ^ k := by
  have hflat : ∀ (l : List ℕ) (g : ℕ → List M),
      (l.flatMap g).prod = (l.map fun x => (g x).prod).prod := by
    intro l g
    induction l with
    | nil => simp
    | cons a t ih => simp [List.flatMap_cons, List.prod_append, ih]
  unfold wMonList
  rw [List.map_flatMap, hflat]
  have hrep : ∀ n : ℕ, ((List.replicate (m (Nat.unpair n)) (Nat.unpair n)).map f).prod =
      (f (Nat.unpair n)) ^ (m (Nat.unpair n)) := by
    intro n
    rw [List.map_replicate, List.prod_replicate]
  simp only [hrep]
  have hsort : (List.map (fun x => f (Nat.unpair x) ^ m (Nat.unpair x))
      ((Finset.image (fun p : ℕ × ℕ => Nat.pair p.1 p.2) m.support).sort (· ≤ ·))).prod =
      ∏ x ∈ m.support.image (fun p : ℕ × ℕ => Nat.pair p.1 p.2),
        f (Nat.unpair x) ^ m (Nat.unpair x) := by
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.sort_eq]; rfl
  rw [hsort, Finset.prod_image]
  · rw [Finsupp.prod]
    refine Finset.prod_congr rfl fun p _ => by rw [Nat.unpair_pair]
  · intro a _ b _ hab
    have h := congrArg Nat.unpair hab
    simpa [Nat.unpair_pair] using h

/-- A sum over the list of the letters of `m`, with natural numbers `f(s, r)`, is the sum `∑ m(s, r) f(s, r)`. -/
theorem sum_map_wMonList (m : WMonomial) (f : ℕ × ℕ → ℕ) :
    ((wMonList m).map f).sum = m.sum fun p k => k * f p := by
  have hflat : ∀ (l : List ℕ) (g : ℕ → List ℕ),
      (l.flatMap g).sum = (l.map fun x => (g x).sum).sum := by
    intro l g
    induction l with
    | nil => simp
    | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]
  unfold wMonList
  rw [List.map_flatMap, hflat]
  have hrep : ∀ n : ℕ, ((List.replicate (m (Nat.unpair n)) (Nat.unpair n)).map f).sum =
      m (Nat.unpair n) * f (Nat.unpair n) := by
    intro n
    rw [List.map_replicate, List.sum_replicate, smul_eq_mul]
  simp only [hrep]
  have hsort : (List.map (fun x => m (Nat.unpair x) * f (Nat.unpair x))
      ((Finset.image (fun p : ℕ × ℕ => Nat.pair p.1 p.2) m.support).sort (· ≤ ·))).sum =
      ∑ x ∈ m.support.image (fun p : ℕ × ℕ => Nat.pair p.1 p.2),
        m (Nat.unpair x) * f (Nat.unpair x) := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq]; rfl
  rw [hsort, Finset.sum_image]
  · rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun p _ => by rw [Nat.unpair_pair]
  · intro a _ b _ hab
    have h := congrArg Nat.unpair hab
    simpa [Nat.unpair_pair] using h

/-- The Miura monomial `U_m = a₁₍₋₁₎(a₂₍₋₁₎(⋯ |0⟩))` of a monomial `m`, a state of `L` free bosons of level `α + 1`,
where `α` is an element of a commutative `ℚ`-algebra. The factors `a₁, a₂, …` are the derivatives `Tʳ U_{s+1}` of
the Miura fields of these bosons (`miuraU α L (s + 1)`), one for every entry `(s, r)` of the list `wMonList m` and
in its order. -/
def evalMiuraPBW {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] (α : 𝕜) (L : ℕ) (m : WMonomial) :
    FreeBosons 𝕜 L (α + 1) :=
  (wMonList m).foldr
    (fun p acc =>
      VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1)
        (((FreeBosons.T (L := L) (κ := α + 1))^[p.2])
          (FreeBosons.miuraU α L (p.1 + 1))) acc)
    FreeBosons.vac

/-- The Miura monomial without letters is the vacuum. -/
theorem evalMiuraPBW_zero {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] (α : 𝕜) (L : ℕ) :
    evalMiuraPBW α L 0 = FreeBosons.vac := by
  simp [evalMiuraPBW, wMonList_zero]

/-- The Miura monomial with the single letter `(s, r)` is the derivative `Tʳ U_{s+1}` of a Miura field. -/
theorem evalMiuraPBW_single_one {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] (α : 𝕜) (L s r : ℕ) :
    evalMiuraPBW α L (Finsupp.single (s, r) 1) =
      ((FreeBosons.T (L := L) (κ := α + 1))^[r])
        (FreeBosons.miuraU α L (s + 1)) := by
  simp only [evalMiuraPBW, wMonList_single_one, List.foldr_cons, List.foldr_nil]
  exact VertexSuperAlgebra.prod_vac_neg_one (𝕜 := 𝕜) _

end W1Infinity.Fock
