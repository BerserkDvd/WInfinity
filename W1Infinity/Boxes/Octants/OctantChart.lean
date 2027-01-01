module

public import W1Infinity.Boxes.Octants.OctantLines

/-!
# Quotient presentations of tuple spaces

Index the untagged degrees in reverse order by integer points.
A presentation gives an upper space and a kernel at every point
and intertwines inclusion with the restrictions on tuples.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Octant

open Triples
open scoped Classical

variable {K G : Type*} [Field K] {H : Type*} [Fintype G] {D : Triples.System K G H}
  (w : D.Grading (Option (Fin 3))) {n m : ℕ}
open Module

variable {S : Submodule K (D.arrays m)} {F : Degree → Submodule K (G → K)}
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Three integer coordinates. -/
abbrev Point := Fin 3 → ℤ

/-- Reverse each coordinate, exchanging the last negative and first nonnegative integers. -/
def rev (p : Point) : Degree := fun i => Option.elim i 0 (fun j => -p j - 1)

/-- The inverse on degrees of tag zero. -/
def point (d : Degree) : Point := fun i => -d (some i) - 1

/-- Recover a point from the corresponding degree. -/
theorem point_rev (p : Point) : point (rev p) = p := by
  funext i
  change -(-p i - 1) - 1 = p i
  omega

/-- Distinct points have distinct degrees. -/
theorem rev_injective : Function.Injective rev := Function.LeftInverse.injective point_rev

/-- Every degree of tag zero occurs. -/
theorem rev_point {d : Degree} (hd : d none = 0) : rev (point d) = d := by
  funext i
  cases i with
  | none => exact hd.symm
  | some j =>
    change -(-d (some j) - 1) - 1 = d (some j)
    omega

/-- Lowering the degree is increasing the point. -/
theorem reaches_rev {p q : Point} : Reaches (rev q) (rev p) ↔ p ≤ q := by
  rw [reaches_iff]
  change 0 = (0 : ℤ) ∧ (∀ i, -q i - 1 ≤ -p i - 1) ↔ ∀ i, p i ≤ q i
  simp

/-- Increasing families between two bounds, of fixed total dimension above the lower bound. -/
abbrev Flags (A B : Point → Submodule K V) (n : ℕ) :=
  {L : Point → Submodule K V // Monotone L ∧ (∀ p, B p ≤ L p ∧ L p ≤ A p) ∧
    FiniteTotal (fun p => finrank K (L p) - finrank K (B p)) n}

/-- A presentation by a family of maps from upper spaces A with kernels B. -/
structure Chart (A B : Point → Submodule K V) where
  linear : Point → V →ₗ[K] (G → K)
  le : B ≤ A
  mono : Monotone A
  kernel : ∀ p, ∀ x ∈ A p, linear p x = 0 ↔ x ∈ B p
  image : ∀ p x, Valid w (rev p) x ↔ ∃ v ∈ A p, linear p v = x
  restrict : ∀ {p q : Point}, p ≤ q → ∀ x ∈ A p, mask w.col (rev q) (linear p x) = linear q x

variable {w} {A B : Point → Submodule K V} (J : Chart w A B)

namespace Chart

/-- Take the preimage of a tuple subspace inside the upper bound. -/
def pull (p : Point) (U : Submodule K (G → K)) : Submodule K V :=
  A p ⊓ U.comap (J.linear p)

/-- Image followed by preimage recovers an intermediate subspace. -/
theorem pull_map (p : Point) {L : Submodule K V} (h : B p ≤ L ∧ L ≤ A p) :
    J.pull p (L.map (J.linear p)) = L := by
  apply le_antisymm
  · rintro v ⟨hv, u, hu, he⟩
    have hk := (J.kernel p (v-u) ((A p).sub_mem hv (h.2 hu))).mp (by rw [map_sub, he, sub_self])
    simpa using L.add_mem (h.1 hk) hu
  · exact fun v hv => ⟨h.2 hv, v, hv, rfl⟩

/-- Rank-nullity for an intermediate subspace. -/
theorem rank [FiniteDimensional K V] (p : Point) {L : Submodule K V} (h : B p ≤ L ∧ L ≤ A p) :
    finrank K (L.map (J.linear p)) = finrank K L - finrank K (B p) := by
  let f := (J.linear p).domRestrict L
  have he : (LinearMap.ker f).map L.subtype = B p := by
    apply le_antisymm
    · rintro _ ⟨v, hv, rfl⟩
      exact (J.kernel p v.val (h.2 v.property)).mp hv
    · exact fun v hv => ⟨⟨v, h.1 hv⟩, (J.kernel p v (J.le p hv)).mpr hv, rfl⟩
  have hr := f.finrank_range_add_finrank_ker
  rw [← L.finrank_map_subtype_eq (LinearMap.ker f), he] at hr
  have ht : LinearMap.range f = L.map (J.linear p) := LinearMap.range_domRestrict _ _
  rw [ht] at hr
  omega

end Chart

end VertexAlgebraTools.Octant
