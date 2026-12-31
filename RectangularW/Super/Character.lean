module

public import RectangularW.Super.TruncationWeights
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The characters of `W_{1+∞}` with matrix coefficients and of the algebras with `L` factors, for even and odd indices

Let `p` be the parities of the matrix indices, `K₁ = evenCount p` the number of the even indices and `K₂ = oddCount p`
the number of the odd ones, and let `K₁ + K₂ ≥ 2` for the algebras with `L` factors. The monomials of weight `d` without
repeated odd letters are a basis of the space of the vectors of conformal weight `d`, over every commutative `ℚ`-algebra
and for all parameters. The generating functions of the numbers of these monomials are

* `∑_d numMatMonomials p d q^d = ∏_{n ≥ 1} (1 + q^n)^{2K₁K₂ n} / (1 - q^n)^{(K₁² + K₂²) n}` for `W_{1+∞}` with matrix
  coefficients;
* `∑_d numMiuraMonomials p L d q^d = ∏_{n ≥ 1} (1 + q^n)^{2K₁K₂ min(n, L)} / (1 - q^n)^{(K₁² + K₂²) min(n, L)}` for the
  algebra `miuraW p α L` with `L` factors.

For `K₂ = 0` these are the formulas of `RectangularW.Character`. As there the identities are stated modulo `q^{N+1}`,
for every `N`, with the products over `n ≤ N`, and multiplied by the denominator.

* `MatW1Inf.wtBasis`, `MatW1Inf.finrank_wt`: the basis and the rank of the space of weight `d` of `W_{1+∞}`.
* `matCharacter_mul_prod`: the generating function for `W_{1+∞}`.
* `miuraW.wtBasis`, `miuraW.finrank_wt`, `miuraCharacter_mul_prod`: the same for the algebras with `L` factors.
* `numMatMonomials_eq_numMiuraMonomials`: for `d ≤ L` the two algebras have the same number of monomials of weight `d`.

*Proof.* The letters of weight `n` of the algebra with `L` factors are the `((s, a, b), r)` with `s < L` and
`s + 1 + r = n`. So there are `min(n, L)` of them for every pair `(a, b)` of indices. The letter is even for `K₁² + K₂²`
of these pairs (`card_even_letters`) and odd for the other `2K₁K₂` pairs (`card_odd_letters`). An odd letter of weight
`n` occurs in a monomial at most once and contributes the factor `1 + q^n`. An even letter contributes the factor
`(1 - q^n)⁻¹` (`coeff_mk_ncard_nodup_mul_prod` in `VertexAlgebraTools.Algebra.Multisets`). In weights `d ≤ L` the
condition `s < L` holds for all letters, so the case of `W_{1+∞}` follows with `L = N`.

*Source.* The product for `W_{1+∞}` is in Procházka and Rapčák, arXiv:1711.06888, equation (5.22) with `ρᵢ = 0`. For one
even and one odd index it is derived in §5.1 there, for `ρ = 0`. (The arXiv version differs in two places from the
formula here: equation (5.2) has the denominator `(1 + q^n)^{2n}` in the place of `(1 - q^n)^{2n}`, and in the rule for
the signs after equation (5.22) the two cases are exchanged.)
-/

@[expose] public section

noncomputable section

namespace RectangularW.Super

open VertexAlgebraTools

/-! ### The letters of given weight -/

section Letters

variable {I : Type*} [Fintype I] (p : I → Parity)

/-- The number of the letters of weight `k + 1` and parity `q` with `s < L`. -/
private theorem card_filter_lettersOfWeight (L k : ℕ) (q : Parity) :
    ((lettersOfWeight I L k).filter (matPar p ·.1 = q)).card =
      (∑ a, ∑ b, if p a + p b = q then 1 else 0) * min (k + 1) L := by
  rw [← Fintype.sum_prod_type' fun a b => if p a + p b = q then 1 else 0, ← Finset.card_filter, mul_comm,
    lettersOfWeight, Finset.filter_map, Finset.card_map]
  exact (congrArg Finset.card (Finset.filter_product_right fun x : I × I => p x.1 + p x.2 = q)).trans
    ((Finset.card_product _ _).trans (by rw [Finset.card_range]))

/-- The numbers of the pairs of indices with even and with odd parity `|a| + |b|`. -/
private theorem card_pairs :
    (∑ a, ∑ b, if p a + p b = .even then 1 else 0) = evenCount p ^ 2 + oddCount p ^ 2 ∧
      (∑ a, ∑ b, if p a + p b = .odd then 1 else 0) = 2 * evenCount p * oddCount p := by
  have h : 2 * evenCount p * oddCount p = evenCount p * oddCount p + oddCount p * evenCount p := by
    rw [mul_assoc, two_mul, mul_comm (oddCount p)]
  rw [h, sq, sq]
  simp only [evenCount, oddCount, Finset.card_filter, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  constructor <;> refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_ <;>
    cases p a <;> cases p b <;> rfl

/-- There are `(K₁² + K₂²) min(k + 1, L)` even letters of weight `k + 1` with `s < L`, where `K₁` is the number of the
even indices and `K₂` the number of the odd ones. -/
theorem card_even_letters (L k : ℕ) : ((lettersOfWeight I L k).filter (matPar p ·.1 = .even)).card =
    (evenCount p ^ 2 + oddCount p ^ 2) * min (k + 1) L := by
  rw [card_filter_lettersOfWeight, (card_pairs p).1]

/-- There are `2K₁K₂ min(k + 1, L)` odd letters of weight `k + 1` with `s < L`, where `K₁` is the number of the even
indices and `K₂` the number of the odd ones. -/
theorem card_odd_letters (L k : ℕ) : ((lettersOfWeight I L k).filter (matPar p ·.1 = .odd)).card =
    2 * evenCount p * oddCount p * min (k + 1) L := by
  rw [card_filter_lettersOfWeight, (card_pairs p).2]

end Letters

/-! ### The generating functions -/

section Characters

variable {I : Type*} (p : I → Parity)

/-- The number of the monomials of weight `d` without repeated odd letters. -/
def numMatMonomials (d : ℕ) : ℕ := Nat.card {m : MatMonomial p // monWeight m.1 = d}

/-- The number of the monomials of weight `d` without repeated odd letters in the generators `u₀, …, u_{L-1}` and their
derivatives. -/
def numMiuraMonomials (L d : ℕ) : ℕ :=
  Nat.card {m : MatMonomial p // (∀ y ∈ m.1, y.1.1 < L) ∧ monWeight m.1 = d}

/-- In weights `d ≤ L` only the generators `u₀, …, u_{L-1}` occur. -/
theorem numMatMonomials_eq_numMiuraMonomials {L d : ℕ} (hd : d ≤ L) :
    numMatMonomials p d = numMiuraMonomials p L d := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun m => ⟨fun h => ⟨fun y hy => ?_, h⟩, fun h => h.2⟩)
  have h1 : y.1.1 + 1 + y.2 ≤ monWeight m.1 := letterWt_le_monWeight hy
  omega

open PowerSeries

/-- The generating function `∑_d numMatMonomials p d q^d`. -/
def matCharacter : PowerSeries ℤ := mk fun d => (numMatMonomials p d : ℤ)

/-- The generating function `∑_d numMiuraMonomials p L d q^d`. -/
def miuraCharacter (L : ℕ) : PowerSeries ℤ := mk fun d => (numMiuraMonomials p L d : ℤ)

variable [Fintype I]

/-- **The character of the algebra with `L` factors.** Let `K₁` be the number of the even indices and `K₂` the number of
the odd ones. Then `(∑_d numMiuraMonomials p L d q^d) ∏_{n=1}^N (1 - q^n)^{(K₁² + K₂²) min(n, L)}` is equal to
`∏_{n=1}^N (1 + q^n)^{2K₁K₂ min(n, L)}` modulo `q^{N+1}`, for every `N`. -/
theorem miuraCharacter_mul_prod {L N d : ℕ} (hd : d ≤ N) :
    coeff d (miuraCharacter p L * ∏ k ∈ Finset.range N,
        (1 - (X : PowerSeries ℤ) ^ (k + 1)) ^ ((evenCount p ^ 2 + oddCount p ^ 2) * min (k + 1) L)) =
      coeff d (∏ k ∈ Finset.range N,
        (1 + (X : PowerSeries ℤ) ^ (k + 1)) ^ (2 * evenCount p * oddCount p * min (k + 1) L)) := by
  have h := coeff_mk_ncard_nodup_mul_prod letterWt_pos (fun y : MatLetter I => matPar p y.1 = .odd)
    (S := {y | y.1.1 < L}) mem_lettersOfWeight hd
  have h0 (q : Parity) : (¬q = .odd) ↔ q = .even := by cases q <;> decide
  simp only [h0, card_even_letters, card_odd_letters] at h
  rw [← h]
  refine congrArg (fun f : ℕ → ℕ => coeff d (mk (fun i => (f i : ℤ)) * _)) (funext fun i => ?_)
  exact Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ fun m : RectangularW.MatMonomial I =>
    (∀ y ∈ m, y.1.1 < L) ∧ monWeight m = i)

/-- **The character of `W_{1+∞}` with matrix coefficients.** Let `K₁` be the number of the even indices and `K₂` the
number of the odd ones. Then `(∑_d numMatMonomials p d q^d) ∏_{n=1}^N (1 - q^n)^{(K₁² + K₂²) n}` is equal to
`∏_{n=1}^N (1 + q^n)^{2K₁K₂ n}` modulo `q^{N+1}`, for every `N`. -/
theorem matCharacter_mul_prod {N d : ℕ} (hd : d ≤ N) :
    coeff d (matCharacter p * ∏ k ∈ Finset.range N,
        (1 - (X : PowerSeries ℤ) ^ (k + 1)) ^ ((evenCount p ^ 2 + oddCount p ^ 2) * (k + 1))) =
      coeff d (∏ k ∈ Finset.range N,
        (1 + (X : PowerSeries ℤ) ^ (k + 1)) ^ (2 * evenCount p * oddCount p * (k + 1))) := by
  have h := miuraCharacter_mul_prod p (L := N) hd
  have h1 (f : ℕ → ℕ → PowerSeries ℤ) :
      ∏ k ∈ Finset.range N, f k (min (k + 1) N) = ∏ k ∈ Finset.range N, f k (k + 1) :=
    Finset.prod_congr rfl fun k hk => by rw [min_eq_left (Finset.mem_range.mp hk : k + 1 ≤ N)]
  rw [h1 fun k n => (1 - X ^ (k + 1)) ^ (_ * n), h1 fun k n => (1 + X ^ (k + 1)) ^ (_ * n)] at h
  rw [← h, coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [matCharacter, miuraCharacter, coeff_mk, coeff_mk,
    numMatMonomials_eq_numMiuraMonomials p ((Finset.HasAntidiagonal.antidiagonal.fst_le hi).trans hd)]

end Characters

/-! ### The weight spaces -/

namespace MatW1Inf

variable {I : Type*} (p : I → Parity) {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₃ c : R) (d : ℕ)

/-- **The basis of the space of weight `d`** of `W_{1+∞}`: the basis vectors of the monomials of weight `d`. -/
def wtBasis : Module.Basis {m : MatMonomial p // monWeight m.1 = d} R (wt p ε₁ ε₃ c d) :=
  basisWtBasis basis (fun m => monWeight m.1) d

/-- The vectors of the basis `MatW1Inf.wtBasis`. -/
theorem wtBasis_apply (m : {m : MatMonomial p // monWeight m.1 = d}) :
    (wtBasis p ε₁ ε₃ c d m : MatW1Inf p R ε₁ ε₃ c) = basis m.1 := basisWtBasis_apply _ _ _

/-- Over a base ring `R ≠ 0` the rank of the space of weight `d` is the number of the monomials of weight `d` without
repeated odd letters. -/
theorem finrank_wt [Nontrivial R] : Module.finrank R (wt p ε₁ ε₃ c d) = numMatMonomials p d :=
  Module.finrank_eq_nat_card_basis (wtBasis p ε₁ ε₃ c d)

end MatW1Inf

namespace miuraW

variable {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I] (p : I → Parity) {R : Type*} [CommRing R] [Algebra ℚ R]
  (α : R) (L d : ℕ)

/-- **The basis of the space of weight `d`** of the algebra with `L` factors: the ordered words of weight `d` in
`U₁, …, U_L` and their derivatives without repeated odd letters. -/
def wtBasis : Module.Basis {m : MatMonomial p // (∀ y ∈ m.1, y.1.1 < L) ∧ monWeight m.1 = d} R (wt p α L d) :=
  (basisWtBasis (miuraWBasis p α L) (fun m => monWeight m.1.1) d).reindex
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun m : MatMonomial p => ∀ y ∈ m.1, y.1.1 < L) fun m => monWeight m.1 = d)

/-- The vectors of the basis `miuraW.wtBasis`. -/
theorem wtBasis_apply (m : {m : MatMonomial p // (∀ y ∈ m.1, y.1.1 < L) ∧ monWeight m.1 = d}) :
    (wtBasis p α L d m).1.1 = modeWord R (miuraGen p α L) (ordered m.1.1) :=
  (congrArg (fun x : wt p α L d => x.1.1) (Module.Basis.reindex_apply _ _ m)).trans
    ((congrArg Subtype.val (basisWtBasis_apply _ _ _)).trans (miuraWBasis_apply p α L _))

/-- Over a base ring `R ≠ 0` the rank of the space of weight `d` of the algebra with `L` factors is the number of the
monomials of weight `d` without repeated odd letters in the generators `u₀, …, u_{L-1}` and their derivatives. -/
theorem finrank_wt [Nontrivial R] : Module.finrank R (wt p α L d) = numMiuraMonomials p L d :=
  Module.finrank_eq_nat_card_basis (wtBasis p α L d)

end miuraW

end RectangularW.Super
