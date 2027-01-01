module

public import VertexAlgebraTools.CommutingTriples.TripleGrading
public import VertexAlgebraTools.CommutingTriples.TripleTranspose
public import VertexAlgebraTools.CommutingTriples.WeightProjection

/-!
# The transpose identity for graded subspaces

The order of a root of unity only has to separate the degrees
in the two finite cubes. Counting fixed points gives the graded
identity modulo that order when the order is prime.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Triples.System

open FiniteCharacters

variable {K G H I : Type*} [Field K] [Fintype G] [Fintype I] {D : System K G H}

/-- Flatten the entries into a function on pairs. -/
def entries (D : System K G H) (m : ℕ) : D.arrays m →ₗ[K] ((G × Exponent) → K) where
  toFun x p := x.val p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The array entries determine the solution. -/
theorem entries_injective (D : System K G H) (m : ℕ) : Function.Injective (D.entries m) :=
  fun _ _ h => Subtype.ext (funext fun j => funext fun u => congrFun h (j, u))

namespace Grading

variable (w : Grading D I) (m : ℕ)

/-- Degrees of entries in the cube, including entries which may be forced to vanish. -/
def cube : Finset (I → ℤ) :=
  Finset.univ.image fun p : G × (Fin 3 → Fin m) => w.degree p.1 (fun i => (p.2 i).val)

/-- An order large enough to distinguish all the degrees. -/
def Separates (p : ℕ) : Prop :=
  ∀ d ∈ w.cube m, ∀ e ∈ w.cube m, ∀ i, (d i - e i).natAbs < p

/-- A nonzero entry has degree in the cube. -/
theorem degree_mem (x : D.arrays m) (b : G × Exponent) (hb : D.entries m x b ≠ 0) :
    w.degree b.1 b.2 ∈ w.cube m := by
  have h (i) : b.2 i < m := lt_of_not_ge fun hi => hb (x.property.1 _ _ i hi)
  exact Finset.mem_image.mpr ⟨(b.1, fun i => ⟨_, h i⟩), Finset.mem_univ _, rfl⟩

/-- The graded subspaces of a fixed dimension. -/
abbrev Graded (n : ℕ) :=
  {S : Spaces (D.target m) n // HasComponents (D.entries m) (fun b => w.degree b.1 b.2) S.val}

/-- The fixed spaces are precisely the graded spaces. -/
theorem fixed {ω : Kˣ} (h : w.Separates m (orderOf ω)) (S : Submodule K (D.arrays m)) :
    (∀ g, ∀ x ∈ S, (w.diagonal m ω).op g x ∈ S) ↔
      HasComponents (D.entries m) (fun b => w.degree b.1 b.2) S := by
  have ha (g : Torus ω I) (x : D.arrays m) (b : G × Exponent) :
      D.entries m ((w.diagonal m ω).op g x) b = (value g (w.degree b.1 b.2) : K) * D.entries m x b := rfl
  have he (d) (hd : d ∈ w.cube m) (t) (ht : t ∈ w.cube m) (hne : t ≠ d) :
      ∃ g : Torus ω I, (value g d : K) ≠ (value g t : K) := separate ω (h d hd t ht) hne
  exact ⟨hasComponents_of_invariant (χ := fun g d => (value g d : K)) (w.degree_mem m) ha he,
    fun hs => hs.invariant (χ := fun g d => (value g d : K)) (D.entries_injective m) (w.degree_mem m) ha⟩

variable [Finite K] {m} {p : ℕ} [Fact p.Prime]

/-- Reduction of the invariant subspace count to its graded part. -/
theorem reduce {ω : Kˣ} (ho : orderOf ω = p) (h : w.Separates m p) (n : ℕ) :
    Nat.card (Spaces (D.target m) n) ≡ Nat.card (w.Graded m n) [MOD p] := by
  subst p
  exact (w.diagonal m ω).reduce (prime_power ω _ rfl) _ fun S => w.fixed m h S.val

/-- Square monomial systems and their transposes have congruent graded counts. -/
theorem transpose_mod [Fintype H] (hc : Fintype.card G = Fintype.card H)
    {ω : Kˣ} (ho : orderOf ω = p) (h : w.Separates m p) (ht : w.trans.Separates m p)
    {n : ℕ} (hn : n ≤ m) : Nat.card (w.Graded m n) ≡ Nat.card (w.trans.Graded m n) [MOD p] := by
  have he := w.reduce ho h n
  rw [D.count_transpose hc hn] at he
  exact he.symm.trans (w.trans.reduce ho ht n)

end Grading

end VertexAlgebraTools.Triples.System
