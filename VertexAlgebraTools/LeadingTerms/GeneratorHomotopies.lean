module

public import VertexAlgebraTools.LeadingTerms.Homotopies

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Homotopies that eliminate some of the generators

Let `d` and `k` be odd linear maps on the span of a set `G` of generators with `d² = 0`. Let `A` be a subset of `G`. In
this file the anticommutator `dk + kd` is one on the generators in `A` and zero on the other generators
(`AddHomotopy K par A`). Then `d` and `k` are a homotopy in the sense of `LetterHomotopy`, and the theorem on the
elimination of generators can be applied to the generators in `A`.

* `AddHomotopy.sum`, `AddHomotopy.subtype`: the homotopies on the disjoint union of two sets of generators, and on a
  subset of the generators that is stable under `d` and `k`.
* `PartialShift R`: a set `R` with a bijection `up` between two disjoint subsets, and its inverse `down`. Let `V` be the
  vector space with the basis `R`. Then `up` defines a linear map `x` with `x² = 0`.
* `matrixHomotopy`: **the homotopy on the matrix units** `E_rs`, `r, s ∈ R`. The differential is the commutator with
  `x`, with signs:

      d E_rs = u(s) E_{up r, s} + v(r) E_{r, down s}.

  A term is zero if `up r` or `down s` does not exist. The subset `A` consists of the matrix units `E_rs` for which `r`
  or `s` belongs to one of the two subsets of `R`.

*Proof.* The matrix units are a basis of `V ⊗ V*`. If `r` belongs to one of the two subsets, one takes the homotopy
`E_rs ↦ u(s) E_{down r, s}` on the first factor. If `r` does not belong to them, one takes the homotopy
`E_rs ↦ v(r) E_{r, up s}` on the second factor.

*Source.* The cohomology of the commutator with such a matrix is `𝔤𝔩(m-k|n-k)`, see Remark 6.4 of Duflo and Serganova,
arXiv:math/0507198.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.LinearOPE


/-! ### Homotopies for a subset of the generators -/

/-- **A homotopy that eliminates the generators in `A`**: two odd linear maps `d` and `k` on the span of the generators
with `d² = 0`, such that `dk + kd` is one on the generators in `A` and zero on the other ones. -/
structure AddHomotopy (K : Type*) [Field K] {G : Type*} (par : G → Parity) (A : G → Prop) where
  /-- The images of the generators under the differential. -/
  d : G → G →₀ K
  /-- The images of the generators under the homotopy. -/
  k : G → G →₀ K
  /-- The differential is odd. -/
  d_mem : ∀ a, ∀ c ∈ (d a).support, par c = par a + Parity.odd
  /-- The homotopy is odd. -/
  k_mem : ∀ a, ∀ c ∈ (k a).support, par c = par a + Parity.odd
  /-- The square of the differential is zero. -/
  d_d : ∀ a, Finsupp.linearCombination K d (d a) = 0
  /-- The anticommutator is one on the generators in `A`. -/
  n_of : ∀ a, A a → letterAnticomm d k a = Finsupp.single a 1
  /-- The anticommutator is zero on the other generators. -/
  n_of_not : ∀ a, ¬A a → letterAnticomm d k a = 0

namespace AddHomotopy

variable {K : Type*} [Field K]

section Letter

variable {G : Type*} {par : G → Parity} {A : G → Prop} (H : AddHomotopy K par A)

/-- The homotopy as a homotopy in the sense of `LetterHomotopy`, if all generators have the rank one. -/
def toLetterHomotopy : LetterHomotopy K par fun _ => 1 where
  d := H.d
  k := H.k
  d_mem a c hc := ⟨H.d_mem a c hc, rfl⟩
  k_mem a c hc := ⟨H.k_mem a c hc, rfl⟩
  d_d := H.d_d
  idem a := by
    by_cases h : A a
    · rw [H.n_of a h, Finsupp.linearCombination_single, one_smul, H.n_of a h]
    · rw [H.n_of_not a h, map_zero]

/-- The same homotopy for other descriptions of the parities and of the set `A`. -/
def congr {par' : G → Parity} {A' : G → Prop} (hp : ∀ a, par a = par' a) (hA : ∀ a, A a ↔ A' a) :
    AddHomotopy K par' A' where
  d := H.d
  k := H.k
  d_mem a c hc := by rw [← hp, ← hp]; exact H.d_mem a c hc
  k_mem a c hc := by rw [← hp, ← hp]; exact H.k_mem a c hc
  d_d := H.d_d
  n_of a ha := H.n_of a ((hA a).mpr ha)
  n_of_not a ha := H.n_of_not a fun h => ha ((hA a).mp h)

end Letter

section Sum

variable {G₁ G₂ : Type*} {par₁ : G₁ → Parity} {par₂ : G₂ → Parity} {A₁ : G₁ → Prop} {A₂ : G₂ → Prop}

/-- A combination of the values of a map on a disjoint union that preserves the two sets. -/
private theorem linComb_sum (F₁ : G₁ → G₁ →₀ K) (F₂ : G₂ → G₂ →₀ K) :
    (∀ l : G₁ →₀ K, Finsupp.linearCombination K (Sum.elim (fun a => (F₁ a).mapDomain .inl)
      fun a => (F₂ a).mapDomain (.inr : G₂ → G₁ ⊕ G₂)) (l.mapDomain .inl) =
        (Finsupp.linearCombination K F₁ l).mapDomain .inl) ∧
    ∀ l : G₂ →₀ K, Finsupp.linearCombination K (Sum.elim (fun a => (F₁ a).mapDomain .inl)
      fun a => (F₂ a).mapDomain (.inr : G₂ → G₁ ⊕ G₂)) (l.mapDomain .inr) =
        (Finsupp.linearCombination K F₂ l).mapDomain .inr := by
  constructor
  · intro l
    rw [Finsupp.linearCombination_mapDomain]
    exact (map_linComb (Finsupp.lmapDomain K K Sum.inl) F₁ l).symm
  · intro l
    rw [Finsupp.linearCombination_mapDomain]
    exact (map_linComb (Finsupp.lmapDomain K K Sum.inr) F₂ l).symm

/-- **The homotopy on the disjoint union** of two sets of generators with homotopies. -/
def sum (H₁ : AddHomotopy K par₁ A₁) (H₂ : AddHomotopy K par₂ A₂) :
    AddHomotopy K (Sum.elim par₁ par₂) (Sum.elim A₁ A₂) where
  d := Sum.elim (fun a => (H₁.d a).mapDomain .inl) fun a => (H₂.d a).mapDomain .inr
  k := Sum.elim (fun a => (H₁.k a).mapDomain .inl) fun a => (H₂.k a).mapDomain .inr
  d_mem := by
    classical
    rintro (a | a) c hc
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
      exact H₁.d_mem a e he
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
      exact H₂.d_mem a e he
  k_mem := by
    classical
    rintro (a | a) c hc
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
      exact H₁.k_mem a e he
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
      exact H₂.k_mem a e he
  d_d := by
    rintro (a | a)
    · exact ((linComb_sum H₁.d H₂.d).1 _).trans (by rw [H₁.d_d, Finsupp.mapDomain_zero])
    · exact ((linComb_sum H₁.d H₂.d).2 _).trans (by rw [H₂.d_d, Finsupp.mapDomain_zero])
  n_of := by
    rintro (a | a) ha
    · refine (congrArg₂ _ ((linComb_sum H₁.d H₂.d).1 _) ((linComb_sum H₁.k H₂.k).1 _)).trans ?_
      rw [← Finsupp.mapDomain_add]
      exact (congrArg _ (H₁.n_of a ha)).trans Finsupp.mapDomain_single
    · refine (congrArg₂ _ ((linComb_sum H₁.d H₂.d).2 _) ((linComb_sum H₁.k H₂.k).2 _)).trans ?_
      rw [← Finsupp.mapDomain_add]
      exact (congrArg _ (H₂.n_of a ha)).trans Finsupp.mapDomain_single
  n_of_not := by
    rintro (a | a) ha
    · refine (congrArg₂ _ ((linComb_sum H₁.d H₂.d).1 _) ((linComb_sum H₁.k H₂.k).1 _)).trans ?_
      rw [← Finsupp.mapDomain_add]
      exact (congrArg _ (H₁.n_of_not a ha)).trans Finsupp.mapDomain_zero
    · refine (congrArg₂ _ ((linComb_sum H₁.d H₂.d).2 _) ((linComb_sum H₁.k H₂.k).2 _)).trans ?_
      rw [← Finsupp.mapDomain_add]
      exact (congrArg _ (H₂.n_of_not a ha)).trans Finsupp.mapDomain_zero

end Sum

section Subtype

variable {G : Type*} {par : G → Parity} {A : G → Prop} (H : AddHomotopy K par A) {P : G → Prop}

/-- A combination of the values of a map that preserves a subset, for coefficients in this subset. -/
private theorem linComb_subtype (F : G → G →₀ K) {l : G →₀ K} (hl : ∀ c ∈ l.support, P c) :
    Finsupp.linearCombination K (fun a : Subtype P => (F a).subtypeDomain P) (l.subtypeDomain P) =
      (Finsupp.linearCombination K F l).subtypeDomain P := by
  refine Eq.trans ?_ (map_linComb (Finsupp.lsubtypeDomain (R := K) (M := K) {a | P a}) F l).symm
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  exact Finsupp.sum_subtypeDomain_index (p := P) (h := fun a c => c • (F a).subtypeDomain P) hl

/-- **The homotopy on a subset `P` of the generators** that is stable under the differential and the homotopy. -/
def subtype (hd : ∀ a, P a → ∀ c ∈ (H.d a).support, P c) (hk : ∀ a, P a → ∀ c ∈ (H.k a).support, P c) :
    AddHomotopy K (fun a : Subtype P => par a) fun a => A a where
  d a := (H.d a).subtypeDomain P
  k a := (H.k a).subtypeDomain P
  d_mem a c hc := H.d_mem a c (Finsupp.mem_support_iff.mpr (Finsupp.mem_support_iff (f := _).mp hc :))
  k_mem a c hc := H.k_mem a c (Finsupp.mem_support_iff.mpr (Finsupp.mem_support_iff (f := _).mp hc :))
  d_d a := by rw [linComb_subtype H.d (hd a a.2), H.d_d, Finsupp.subtypeDomain_zero]
  n_of a ha := by
    rw [letterAnticomm, linComb_subtype H.d (hk a a.2), linComb_subtype H.k (hd a a.2), ← Finsupp.subtypeDomain_add]
    refine (congrArg _ (H.n_of a ha)).trans (Finsupp.ext fun c => ?_)
    rw [Finsupp.subtypeDomain_apply]
    by_cases h : a = c
    · rw [h, Finsupp.single_eq_same, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne fun e => h (Subtype.ext e.symm), Finsupp.single_eq_of_ne (Ne.symm h)]
  n_of_not a ha := by
    rw [letterAnticomm, linComb_subtype H.d (hk a a.2), linComb_subtype H.k (hd a a.2), ← Finsupp.subtypeDomain_add]
    exact (congrArg _ (H.n_of_not a ha)).trans Finsupp.subtypeDomain_zero

omit H in
/-- If all coordinates `l_c` with `c ∉ P` are zero, then the sum of the `l_c g(c)` over the subset `P` is the sum over
all generators. -/
theorem linComb_subtypeDomain {M : Type*} [AddCommGroup M] [Module K M] {l : G →₀ K} (hl : ∀ c ∈ l.support, P c)
    (g : G → M) : Finsupp.linearCombination K (fun c : Subtype P => g c) (l.subtypeDomain P) =
      Finsupp.linearCombination K g l := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  exact Finsupp.sum_subtypeDomain_index (p := P) (h := fun c z => z • g c) hl

end Subtype

end AddHomotopy

/-! ### Matrix units -/

/-- **A partial shift** of a set `R`: a bijection `up` between two disjoint subsets of `R`, and its inverse `down`. For
elements outside of the subsets the value is `none`. -/
structure PartialShift (R : Type*) where
  /-- The bijection. -/
  up : R → Option R
  /-- The inverse of the bijection. -/
  down : R → Option R
  /-- The two maps are inverse to each other. -/
  up_iff : ∀ r s, up r = some s ↔ down s = some r
  /-- The two subsets are disjoint. -/
  up_up : ∀ r s, up r = some s → up s = none

namespace PartialShift

variable {R : Type*} (S : PartialShift R)

/-- If `down r` exists, then `up r` does not exist. -/
theorem up_eq_none {r s : R} (h : S.down r = some s) : S.up r = none := S.up_up s r ((S.up_iff s r).mpr h)

/-- If `up r` exists, then `down r` does not exist. -/
theorem down_eq_none {r s : R} (h : S.up r = some s) : S.down r = none := by
  by_contra h1
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp h1
  rw [S.up_eq_none ht] at h
  cases h

/-- The inverse shift. -/
def symm : PartialShift R where
  up := S.down
  down := S.up
  up_iff r s := (S.up_iff s r).symm
  up_up _ _ h := S.down_eq_none ((S.up_iff _ _).mpr h)

/-- The elements outside of the two subsets. -/
def IsFixed (r : R) : Prop := S.up r = none ∧ S.down r = none

end PartialShift

section Matrix

variable {K : Type*} [Field K] {R : Type*} (S : PartialShift R) (u v : R → K)

/-- The differential on the matrix units: `d E_rs = u(s) E_{up r, s} + v(r) E_{r, down s}`. -/
def matrixDiff (x : R × R) : R × R →₀ K :=
  (S.up x.1).elim 0 (fun r => Finsupp.single (r, x.2) (u x.2)) +
    (S.down x.2).elim 0 fun s => Finsupp.single (x.1, s) (v x.1)

/-- The homotopy on the matrix units: `k E_rs = u(s) E_{down r, s}` if `down r` exists, `k E_rs = v(r) E_{r, up s}` if
neither `up r` nor `down r` exist, and `k E_rs = 0` if `up r` exists. -/
def matrixHtpy (x : R × R) : R × R →₀ K :=
  (S.down x.1).elim ((S.up x.1).elim ((S.up x.2).elim 0 fun s => Finsupp.single (x.1, s) (v x.1)) fun _ => 0)
    fun r => Finsupp.single (r, x.2) (u x.2)

variable {S u v} (hu : ∀ s, u s * u s = 1) (hv : ∀ r, v r * v r = 1)
  (huv : ∀ r r' s s', S.up r = some r' → S.down s = some s' → u s * v r' + v r * u s' = 0)

include huv in
/-- The square of the differential on the matrix units is zero. -/
private theorem matrixDiff_matrixDiff (x : R × R) :
    Finsupp.linearCombination K (matrixDiff S u v) (matrixDiff S u v x) = 0 := by
  obtain ⟨r, s⟩ := x
  rcases hr : S.up r with _ | r' <;> rcases hs : S.down s with _ | s'
  · simp [matrixDiff, hr, hs]
  · simp [matrixDiff, hr, hs, show S.down s' = none from S.symm.up_up _ _ hs]
  · simp [matrixDiff, hr, hs, S.up_up _ _ hr]
  · have h1 : S.down s' = none := S.symm.up_up _ _ hs
    simp only [matrixDiff, hr, hs, h1, S.up_up _ _ hr, Option.elim_some, Option.elim_none, map_add,
      Finsupp.linearCombination_single, zero_add, add_zero, Finsupp.smul_single, smul_eq_mul, ← Finsupp.single_add]
    rw [huv r r' s s' hr hs, Finsupp.single_zero]

include hu hv huv in
/-- The anticommutator of the differential and the homotopy is one on the matrix units `E_rs` for which `r` or `s`
belongs to one of the two subsets. -/
private theorem matrix_anticomm {x : R × R} (hx : ¬(S.IsFixed x.1 ∧ S.IsFixed x.2)) :
    letterAnticomm (matrixDiff S u v) (matrixHtpy S u v) x = Finsupp.single x 1 := by
  obtain ⟨r, s⟩ := x
  rcases hr : S.down r with _ | r₁
  · rcases hr' : S.up r with _ | r₂
    · -- the row `r` is fixed
      rcases hs : S.up s with _ | s₂
      · rcases hs' : S.down s with _ | s₁
        · exact absurd ⟨⟨hr', hr⟩, hs, hs'⟩ hx
        · have h1 := (S.up_iff s₁ s).mpr hs'
          simp only [letterAnticomm, matrixDiff, matrixHtpy, hr, hr', hs, hs', h1, Option.elim_some, Option.elim_none,
            map_zero, zero_add, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul, hv]
      · have h1 := (S.up_iff s s₂).mp hs
        have h2 := S.down_eq_none hs
        simp only [letterAnticomm, matrixDiff, matrixHtpy, hr, hr', hs, h1, h2, Option.elim_some, Option.elim_none,
          map_zero, zero_add, add_zero, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul, hv]
    · -- the row `r` belongs to the domain of `up`
      have h1 := (S.up_iff r r₂).mp hr'
      have h2 : ∀ s₁, matrixHtpy S u v (r, s₁) = 0 := fun s₁ => by
        simp only [matrixHtpy, hr, hr', Option.elim_some, Option.elim_none]
      rcases hs' : S.down s with _ | s₁
      · simp only [letterAnticomm, h2, matrixDiff, hr', hs', Option.elim_some, Option.elim_none, map_zero, add_zero,
          zero_add, Finsupp.linearCombination_single]
        simp only [matrixHtpy, h1, Option.elim_some, Finsupp.smul_single, smul_eq_mul, hu]
      · simp only [letterAnticomm, h2, matrixDiff, hr', hs', Option.elim_some, map_zero, map_add, smul_zero, add_zero,
          zero_add, Finsupp.linearCombination_single]
        simp only [matrixHtpy, h1, Option.elim_some, Finsupp.smul_single, smul_eq_mul, hu]
  · -- the row `r` belongs to the image of `up`
    have h1 := (S.up_iff r₁ r).mpr hr
    have h2 := S.up_eq_none hr
    rcases hs' : S.down s with _ | s₁
    · simp only [letterAnticomm, matrixDiff, matrixHtpy, hr, h1, h2, hs', Option.elim_some, Option.elim_none, map_zero,
        add_zero, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul, hu]
    · have h3 : u s * v r₁ + v r * u s₁ = 0 := by
        have h4 := huv r₁ r s s₁ h1 hs'
        linear_combination (v r * v r₁) * h4 - (u s * v r₁) * hv r - (v r * u s₁) * hv r₁
      simp only [letterAnticomm, matrixDiff, matrixHtpy, hr, h1, h2, hs', Option.elim_some, Option.elim_none, zero_add,
        Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul, smul_add, hu]
      rw [add_assoc, ← Finsupp.single_add, h3, Finsupp.single_zero, add_zero]

/-- The anticommutator of the differential and the homotopy is zero on the matrix units `E_rs` for which `r` and `s` are
outside of the two subsets. -/
private theorem matrix_anticomm_of_isFixed {x : R × R} (hx : S.IsFixed x.1 ∧ S.IsFixed x.2) :
    letterAnticomm (matrixDiff S u v) (matrixHtpy S u v) x = 0 := by
  obtain ⟨r, s⟩ := x
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
  dsimp only at h1 h2 h3 h4
  simp only [letterAnticomm, matrixDiff, matrixHtpy, h1, h2, h3, h4, Option.elim_none, map_zero, add_zero]

/-- The linear map with the values `g(r, s)` on the matrix units `E_rs` maps `d E_rs` to
`u(s) g(up r, s) + v(r) g(r, down s)`. -/
theorem linComb_matrixDiff {M : Type*} [AddCommGroup M] [Module K M] (g : R × R → M) (r s : R) :
    Finsupp.linearCombination K g (matrixDiff S u v (r, s)) =
      (S.up r).elim 0 (fun r' => u s • g (r', s)) + (S.down s).elim 0 fun s' => v r • g (r, s') := by
  rw [matrixDiff, map_add]
  congr 1
  · dsimp only
    cases S.up r <;> simp
  · dsimp only
    cases S.down s <;> simp

/-- If the matrix units `E_{up r, s}` and `E_{r, down s}` have a property `P`, as far as they exist, then all matrix
units that occur in `d E_rs` have the property `P`. -/
theorem matrixDiff_mem {P : R × R → Prop} {x : R × R} (h₁ : ∀ r, S.up x.1 = some r → P (r, x.2))
    (h₂ : ∀ s, S.down x.2 = some s → P (x.1, s)) : ∀ c ∈ (matrixDiff S u v x).support, P c := by
  classical
  intro c hc
  rcases Finset.mem_union.mp (Finsupp.support_add hc) with h | h
  · rcases hr : S.up x.1 with _ | r
    · simp [hr] at h
    · rw [hr] at h
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h)]
      exact h₁ r hr
  · rcases hr : S.down x.2 with _ | r
    · simp [hr] at h
    · rw [hr] at h
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h)]
      exact h₂ r hr

/-- If the matrix units `E_{down r, s}` and `E_{r, up s}` have a property `P`, as far as they exist, then all matrix
units that occur in `k E_rs` have the property `P`. -/
theorem matrixHtpy_mem {P : R × R → Prop} {x : R × R} (h₁ : ∀ r, S.down x.1 = some r → P (r, x.2))
    (h₂ : ∀ s, S.up x.2 = some s → P (x.1, s)) : ∀ c ∈ (matrixHtpy S u v x).support, P c := by
  classical
  intro c hc
  unfold matrixHtpy at hc
  rcases hr : S.down x.1 with _ | r
  · rw [hr] at hc
    rcases hr' : S.up x.1 with _ | r'
    · rcases hs : S.up x.2 with _ | s
      · simp [hr', hs] at hc
      · rw [hr', hs] at hc
        rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hc)]
        exact h₂ s hs
    · simp [hr'] at hc
  · rw [hr] at hc
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hc)]
    exact h₁ r hr

/-- **The homotopy on the matrix units.** Let the signs `u`, `v` have the squares one, and let
`u(s) v(up r) + v(r) u(down s) = 0`, if `up r` and `down s` exist. Let the map `up` change the parity, and let the
matrix unit `E_rs` have the parity `|r| + |s| + c`. The homotopy eliminates the matrix units `E_rs` for which `r` or `s`
belongs to one of the two subsets. -/
def matrixHomotopy {p : R → Parity} (c : Parity) (hp : ∀ r r', S.up r = some r' → p r' = p r + Parity.odd) :
    AddHomotopy K (fun x : R × R => p x.1 + p x.2 + c) fun x => ¬(S.IsFixed x.1 ∧ S.IsFixed x.2) :=
  have hp' : ∀ r r', S.down r = some r' → p r' = p r + Parity.odd := fun r r' h => by
    rw [hp r' r ((S.up_iff r' r).mpr h), Parity.add_assoc, Parity.odd_add_odd, Parity.add_even]
  have h1 : ∀ a b c : Parity, a + Parity.odd + b + c = a + b + c + Parity.odd := fun a b c => by
    cases a <;> cases b <;> cases c <;> rfl
  have h2 : ∀ a b c : Parity, a + (b + Parity.odd) + c = a + b + c + Parity.odd := fun a b c => by
    cases a <;> cases b <;> cases c <;> rfl
  { d := matrixDiff S u v
    k := matrixHtpy S u v
    d_mem := fun x => matrixDiff_mem (fun r hr => by rw [hp _ _ hr, h1]) fun s hs => by rw [hp' _ _ hs, h2]
    k_mem := fun x => matrixHtpy_mem (fun r hr => by rw [hp' _ _ hr, h1]) fun s hs => by rw [hp _ _ hs, h2]
    d_d := by exact matrixDiff_matrixDiff huv
    n_of := by exact fun _ hx => matrix_anticomm hu hv huv hx
    n_of_not := by exact fun _ hx => matrix_anticomm_of_isFixed (not_not.mp hx) }

end Matrix

end VertexAlgebraTools.LinearOPE
