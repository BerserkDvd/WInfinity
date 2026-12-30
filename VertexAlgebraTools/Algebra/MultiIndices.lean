module

public import VertexAlgebraTools.Algebra.Binomials
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Multi-indices and multivariate binomial identities

The calculus of operators in `n` variables uses two kinds of multi-indices. Lists `γ = (γ₁, …, γₙ)` of natural numbers
count derivatives, and lists `α = (α₁, …, αₙ)` of integers are the exponents of monomials in which negative powers are
allowed. This file fixes the notation for both and proves two identities for products of binomial coefficients.

* `natWeight γ` and `totalDegZ α` are the sums `|γ| = γ₁ + ⋯ + γₙ` and `|α| = α₁ + ⋯ + αₙ` of the entries, and
  `natToInt` regards a list of natural numbers as a list of integers.
* `multiIdxLeCoord β` is the finite set of all `γ ∈ ℕⁿ` with `γᵣ ≤ βᵣ` for every `r`, written `γ ≤ β`. The set
  `multiIdxOfSum n m` is given by `|γ| = m`, and the set `multiIdxLe n M` by `|γ| ≤ M`.
* `multiGenChooseVec a γ` is the product `C(a, γ) = C(a₁, γ₁) ⋯ C(aₙ, γₙ)`. The entries of `a` are arbitrary elements of
  a commutative `ℚ`-algebra, with `C(x, k) = x(x-1)⋯(x-k+1)/k!` (`genChoose` in
  `VertexAlgebraTools.Algebra.Binomials`). If the entries are integers, the product is called `multiGenChoose`.
* `multiGenChooseVec_add`: the Chu–Vandermonde identity `∑_{δ ≤ γ} C(a, δ) C(b, γ-δ) = C(a+b, γ)`.
* `multiGenChooseVec_mul_choose`: `C(a, γ+μ) C(γ+μ, γ) = C(a, γ) C(a-γ, μ)`.

Both identities are products of the corresponding identities for one variable. The associativity of the composition of
operators rests on them, see `symMulDrop_assoc` in `VertexAlgebraTools.DifferentialOperators.SymbolProduct`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

section MultiIndex

/-- The sum `|γ| = γ₁ + ⋯ + γₙ` of the entries of a list `γ` of `n` natural numbers. -/
def natWeight {n : ℕ} (γ : Fin n → ℕ) : ℕ :=
  ∑ r : Fin n, γ r

/-- The sum `|α| = α₁ + ⋯ + αₙ` of the entries of a list `α` of `n` integers. It is the degree of the monomial
`ξ₁^α₁ ⋯ ξₙ^αₙ`. -/
def totalDegZ {n : ℕ} (α : Fin n → ℤ) : ℤ :=
  ∑ r : Fin n, α r

/-- A list of `n` natural numbers, regarded as a list of `n` integers. -/
def natToInt {n : ℕ} (γ : Fin n → ℕ) : Fin n → ℤ :=
  fun r => (γ r : ℤ)

@[simp]
theorem natWeight_zero {n : ℕ} : natWeight (0 : Fin n → ℕ) = 0 := by
  simp [natWeight]

@[simp]
theorem natWeight_add {n : ℕ} (γ δ : Fin n → ℕ) :
    natWeight (γ + δ) = natWeight γ + natWeight δ := by
  simp [natWeight, Finset.sum_add_distrib]

@[simp]
theorem natWeight_single {n : ℕ} (r : Fin n) (k : ℕ) :
    natWeight (Pi.single r k) = k := by
  simp [natWeight]

theorem natWeight_eq_zero_iff {n : ℕ} {γ : Fin n → ℕ} :
    natWeight γ = 0 ↔ γ = 0 := by
  unfold natWeight
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h; funext r; exact h r (Finset.mem_univ r)
  · intro h r _; simp [h]

theorem natWeight_eq_one_iff {n : ℕ} {γ : Fin n → ℕ} :
    natWeight γ = 1 ↔ ∃ r : Fin n, γ = Pi.single r 1 := by
  constructor
  · intro h
    have hne : γ ≠ 0 := fun h0 => by rw [h0, natWeight_zero] at h; omega
    have hex : ∃ r : Fin n, γ r ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨r, hr⟩ := hex
    refine ⟨r, funext fun s => ?_⟩
    have hsplit : γ r + ∑ i ∈ Finset.univ.erase r, γ i = 1 := by
      simpa [natWeight] using Finset.add_sum_erase Finset.univ γ (Finset.mem_univ r) ▸ h
    by_cases hsr : s = r
    · subst hsr; simp; omega
    · have hmem : s ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hsr, Finset.mem_univ s⟩
      have hle : γ s ≤ ∑ i ∈ Finset.univ.erase r, γ i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
      simp [Pi.single_eq_of_ne hsr]
      omega
  · rintro ⟨r, rfl⟩
    simp

@[simp]
theorem totalDegZ_zero {n : ℕ} : totalDegZ (0 : Fin n → ℤ) = 0 := by
  simp [totalDegZ]

@[simp]
theorem totalDegZ_add {n : ℕ} (α β : Fin n → ℤ) :
    totalDegZ (α + β) = totalDegZ α + totalDegZ β := by
  simp [totalDegZ, Finset.sum_add_distrib]

@[simp]
theorem totalDegZ_neg {n : ℕ} (α : Fin n → ℤ) :
    totalDegZ (-α) = -totalDegZ α := by
  simp [totalDegZ, Finset.sum_neg_distrib]

@[simp]
theorem totalDegZ_sub {n : ℕ} (α β : Fin n → ℤ) :
    totalDegZ (α - β) = totalDegZ α - totalDegZ β := by
  simp [totalDegZ, Finset.sum_sub_distrib]

@[simp]
theorem totalDegZ_single {n : ℕ} (r : Fin n) (k : ℤ) :
    totalDegZ (Pi.single r k) = k := by
  simp [totalDegZ]

@[simp]
theorem totalDegZ_natToInt {n : ℕ} (γ : Fin n → ℕ) :
    totalDegZ (natToInt γ) = (natWeight γ : ℤ) := by
  simp [totalDegZ, natWeight, natToInt]

@[simp]
theorem natToInt_zero {n : ℕ} : natToInt (0 : Fin n → ℕ) = 0 := by
  funext r; simp [natToInt]

@[simp]
theorem natToInt_add {n : ℕ} (γ δ : Fin n → ℕ) :
    natToInt (γ + δ) = natToInt γ + natToInt δ := by
  funext r; simp [natToInt]

@[simp]
theorem natToInt_single {n : ℕ} (r : Fin n) (k : ℕ) :
    natToInt (Pi.single r k) = Pi.single r (k : ℤ) := by
  funext s
  by_cases h : s = r
  · subst h; simp [natToInt]
  · simp [natToInt, Pi.single_eq_of_ne h]

/-- The finite set of all lists `γ` of `n` natural numbers with `γᵣ ≤ βᵣ` for every `r`, written `γ ≤ β`. -/
def multiIdxLeCoord {n : ℕ} (β : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun r => Finset.range (β r + 1)

theorem mem_multiIdxLeCoord {n : ℕ} {β γ : Fin n → ℕ} :
    γ ∈ multiIdxLeCoord β ↔ ∀ r : Fin n, γ r ≤ β r := by
  simp [multiIdxLeCoord]

/-- The finite set of all lists `γ` of `n` natural numbers with `γ₁ + ⋯ + γₙ = m`. -/
def multiIdxOfSum (n m : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range (m + 1)).filter fun γ => natWeight γ = m

theorem mem_multiIdxOfSum {n m : ℕ} {γ : Fin n → ℕ} :
    γ ∈ multiIdxOfSum n m ↔ natWeight γ = m := by
  simp only [multiIdxOfSum, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Nat.lt_succ_iff, and_iff_right_iff_imp]
  intro h r
  have hle : γ r ≤ natWeight γ :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
  omega

theorem multiIdxOfSum_zero (n : ℕ) : multiIdxOfSum n 0 = {0} := by
  ext γ
  rw [mem_multiIdxOfSum, natWeight_eq_zero_iff, Finset.mem_singleton]

theorem multiIdxOfSum_one (n : ℕ) :
    multiIdxOfSum n 1 = (Finset.univ : Finset (Fin n)).image (fun r => Pi.single r (1 : ℕ)) := by
  ext γ
  rw [mem_multiIdxOfSum, natWeight_eq_one_iff, Finset.mem_image]
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨r, Finset.mem_univ r, rfl⟩
  · rintro ⟨r, _, rfl⟩; exact ⟨r, rfl⟩

/-- The finite set of all lists `γ` of `n` natural numbers with `γ₁ + ⋯ + γₙ ≤ M`. -/
def multiIdxLe (n M : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range (M + 1)).filter fun γ => natWeight γ ≤ M

theorem mem_multiIdxLe {n M : ℕ} {γ : Fin n → ℕ} :
    γ ∈ multiIdxLe n M ↔ natWeight γ ≤ M := by
  simp only [multiIdxLe, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Nat.lt_succ_iff, and_iff_right_iff_imp]
  intro h r
  have hle : γ r ≤ natWeight γ :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
  omega

/-- The product `C(a, γ) = C(a₁, γ₁) ⋯ C(aₙ, γₙ)` of binomial coefficients, for a list `a` of `n` elements of a
commutative `ℚ`-algebra and a list `γ` of `n` natural numbers. Here `C(x, k) = x(x-1)⋯(x-k+1)/k!` (`genChoose`). -/
def multiGenChooseVec {n : ℕ} {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜]
    (a : Fin n → 𝕜) (γ : Fin n → ℕ) : 𝕜 :=
  ∏ r : Fin n, genChoose (a r) (γ r)

/-- The product `C(α, γ) = C(α₁, γ₁) ⋯ C(αₙ, γₙ)` of binomial coefficients for a list `α` of `n` integers, which can be
negative, and a list `γ` of `n` natural numbers. It is regarded as an element of the commutative `ℚ`-algebra `𝕜`. -/
def multiGenChoose {n : ℕ} {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜]
    (α : Fin n → ℤ) (γ : Fin n → ℕ) : 𝕜 :=
  multiGenChooseVec (fun r => (α r : 𝕜)) γ

@[simp]
theorem multiGenChooseVec_zero {n : ℕ} {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜]
    (a : Fin n → 𝕜) : multiGenChooseVec a 0 = 1 := by
  simp [multiGenChooseVec]

@[simp]
theorem multiGenChoose_zero {n : ℕ} {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜]
    (α : Fin n → ℤ) : multiGenChoose (𝕜 := 𝕜) α 0 = 1 :=
  multiGenChooseVec_zero _

@[simp]
theorem multiGenChooseVec_single_one {n : ℕ} {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜]
    (a : Fin n → 𝕜) (r : Fin n) :
    multiGenChooseVec a (Pi.single r 1) = a r := by
  unfold multiGenChooseVec
  rw [Finset.prod_eq_single r]
  · simp
  · intro s _ hsr; simp [Pi.single_eq_of_ne hsr]
  · intro h; exact absurd (Finset.mem_univ r) h

@[simp]
theorem multiGenChoose_single_one {n : ℕ} {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜]
    (α : Fin n → ℤ) (r : Fin n) :
    multiGenChoose (𝕜 := 𝕜) α (Pi.single r 1) = (α r : 𝕜) :=
  multiGenChooseVec_single_one _ r

theorem multiGenChooseVec_zero_left_eq_zero {n : ℕ} {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜]
    {γ : Fin n → ℕ} (hγ : γ ≠ 0) :
    multiGenChooseVec (0 : Fin n → 𝕜) γ = 0 := by
  have hex : ∃ r : Fin n, γ r ≠ 0 := by
    by_contra hall; push Not at hall; exact hγ (funext hall)
  obtain ⟨r, hr⟩ := hex
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hr
  unfold multiGenChooseVec
  refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
  simp [hk]

/-- The Chu–Vandermonde identity in `n` variables: `∑_{δ ≤ γ} C(a, δ) C(b, γ-δ) = C(a+b, γ)`. Here `a` and `b` are lists
of elements of a commutative `ℚ`-algebra, and `γ` is a list of natural numbers. The sum is over all lists `δ` of
natural numbers with `δᵣ ≤ γᵣ` for every `r`. -/
theorem multiGenChooseVec_add {n : ℕ} {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜]
    (a b : Fin n → 𝕜) (γ : Fin n → ℕ) :
    ∑ δ ∈ multiIdxLeCoord γ, multiGenChooseVec a δ * multiGenChooseVec b (γ - δ) =
      multiGenChooseVec (a + b) γ := by
  unfold multiGenChooseVec multiIdxLeCoord
  simp_rw [← Finset.prod_mul_distrib, Pi.sub_apply]
  rw [← Finset.prod_univ_sum (fun r => Finset.range (γ r + 1))
    (fun r k => genChoose (a r) k * genChoose (b r) (γ r - k))]
  refine Finset.prod_congr rfl fun r _ => ?_
  simpa only [Pi.add_apply] using genChoose_add (a r) (b r) (γ r)

/-- Trinomial revision in `n` variables: `C(a, γ+μ) C(γ+μ, γ) = C(a, γ) C(a-γ, μ)`. Here `a` is a list of elements of a
commutative `ℚ`-algebra, and `γ` and `μ` are lists of natural numbers. All four factors are products of binomial
coefficients. For example, `C(γ+μ, γ)` is the product of the numbers `C(γᵣ+μᵣ, γᵣ)`. -/
theorem multiGenChooseVec_mul_choose {n : ℕ} {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜]
    (a : Fin n → 𝕜) (γ μ : Fin n → ℕ) :
    multiGenChooseVec a (γ + μ) * (∏ r : Fin n, (Nat.choose (γ r + μ r) (γ r) : 𝕜)) =
      multiGenChooseVec a γ * multiGenChooseVec (fun r => a r - (γ r : 𝕜)) μ := by
  unfold multiGenChooseVec
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ => ?_
  simpa only [Pi.add_apply] using genChoose_mul_choose (a r) (γ r) (μ r)

end MultiIndex

end VertexAlgebraTools
