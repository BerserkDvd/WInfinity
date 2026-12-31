module

public import VertexAlgebraTools.Algebra.Binomials
public import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# Parities, signs and finite sums

The axioms of a vertex superalgebra (`VertexSuperAlgebra` in `VertexAlgebraTools.Basic.Definition`) contain parities,
signs, and sums whose number of terms depends on the vectors. This file provides these notions, together with identities
between binomial coefficients. It does not use vertex algebras. Below, `C(a,j)` is the binomial coefficient
`genChoose a j` of `VertexAlgebraTools.Algebra.Binomials`, for an element `a` of a commutative `ℚ`-algebra `𝕜` and an
integer `j ≥ 0`.

* `Parity`: the two parities `even` and `odd`, with the addition of `ℤ/2`. The Koszul sign `Parity.koszulSign 𝕜 p q` is
  `(-1)^{pq}`, that is, `-1` for two odd parities and `1` otherwise, as an element of a ring `𝕜`.
* `intSign 𝕜 k`: the sign `(-1)ᵏ` in a ring `𝕜`, for every integer `k`.
* Rules for the elements `1/n!` of a commutative `ℚ`-algebra `𝕜` (`invFact 𝕜 n`, which is defined in
  `VertexAlgebraTools.Algebra.Binomials`).
* `finiteSum f`: the sum `f(0) + f(1) + ⋯` of a sequence that vanishes from some index on, with values in an additive
  commutative monoid, for example in a module. If `f(j) = 0` for all `j ≥ N`, it is the sum over `j < N`
  (`finiteSum_eq_sum_range`). For all other sequences the value is `0` by definition. Therefore the rules for sums,
  multiples and linear maps (`finiteSum_add`, `finiteSum_smul`, `map_finiteSum`), and for the shift of the index if
  `f(0) = 0` (`finiteSum_shift`), are stated for sequences that vanish from some index on.
* `genChoose_succ_mul`, `genChoose_neg_one`: `(r+1) C(a,r+1) = (a-r) C(a,r)` and `C(-1,r) = (-1)ʳ`.
* `skew_binom_sum_pos`: `∑ᵢ (-1)ⁱ C(N,M+i) C(M-1+i,i) = 1`, `0 ≤ i ≤ N-M`, for natural numbers `1 ≤ M ≤ N`.
* `weak_assoc_binom_sum`: `∑ⱼ (-1)^{s-j} C(k,j) C(m+k-j,s-j) = (-1)ˢ C(m,s)`, `0 ≤ j ≤ s`, for all `k, m ∈ 𝕜`.

The last two identities follow from the Chu–Vandermonde identity. They are used in `VertexAlgebraTools.Basic.Locality`
for the proofs of skew symmetry and weak associativity. That the parities, signs and sums agree with the notions of
Mathlib is proved in `VertexAlgebraTools.Basic.MathlibComparison`.
-/

@[expose] public section

noncomputable section

open scoped Polynomial

namespace VertexAlgebraTools

/-- The parity of a vector in a vertex superalgebra: `even` or `odd`. These are the two elements of `ℤ/2`. -/
inductive Parity : Type
  | even
  | odd
  deriving DecidableEq, Repr

namespace Parity

/-- The sum of two parities as in `ℤ/2`, where `even` is `0` and `odd` is `1`. So `odd + odd = even`. -/
def add : Parity → Parity → Parity
  | even, q => q
  | odd, even => odd
  | odd, odd => even

instance : Add Parity := ⟨Parity.add⟩
instance : Zero Parity := ⟨Parity.even⟩

@[simp] theorem zero_eq_even : (0 : Parity) = Parity.even := rfl
@[simp] theorem even_add (q : Parity) : Parity.even + q = q := rfl
@[simp] theorem add_even (p : Parity) : p + Parity.even = p := by cases p <;> rfl
@[simp] theorem odd_add_odd : Parity.odd + Parity.odd = Parity.even := rfl
@[simp] theorem add_self (p : Parity) : p + p = Parity.even := by cases p <;> rfl

theorem add_comm (p q : Parity) : p + q = q + p := by
  cases p <;> cases q <;> rfl

theorem add_assoc (p q r : Parity) : p + q + r = p + (q + r) := by
  cases p <;> cases q <;> cases r <;> rfl

/-- The Koszul sign `(-1)^{pq}` of two parities `p` and `q`, as an element of a ring `𝕜`: it is `-1` if both parities
are odd, and `1` otherwise. -/
def koszulSign (𝕜 : Type*) [Ring 𝕜] (p q : Parity) : 𝕜 :=
  match p, q with
  | odd, odd => -1
  | _, _ => 1

@[simp] theorem koszulSign_even_left (𝕜 : Type*) [Ring 𝕜] (q : Parity) :
    koszulSign 𝕜 even q = 1 := rfl

@[simp] theorem koszulSign_even_right (𝕜 : Type*) [Ring 𝕜] (p : Parity) :
    koszulSign 𝕜 p even = 1 := by cases p <;> rfl

@[simp] theorem koszulSign_odd_odd (𝕜 : Type*) [Ring 𝕜] :
    koszulSign 𝕜 odd odd = -1 := rfl

theorem koszulSign_comm (𝕜 : Type*) [Ring 𝕜] (p q : Parity) :
    koszulSign 𝕜 p q = koszulSign 𝕜 q p := by
  cases p <;> cases q <;> rfl

@[simp] theorem koszulSign_mul_self (𝕜 : Type*) [Ring 𝕜] (p q : Parity) :
    koszulSign 𝕜 p q * koszulSign 𝕜 p q = 1 := by
  cases p <;> cases q <;> simp [koszulSign]

theorem koszulSign_add_left (𝕜 : Type*) [Ring 𝕜] (p₁ p₂ q : Parity) :
    koszulSign 𝕜 (p₁ + p₂) q = koszulSign 𝕜 p₁ q * koszulSign 𝕜 p₂ q := by
  cases p₁ <;> cases p₂ <;> cases q <;> simp [koszulSign]

theorem koszulSign_add_right (𝕜 : Type*) [Ring 𝕜] (p q₁ q₂ : Parity) :
    koszulSign 𝕜 p (q₁ + q₂) = koszulSign 𝕜 p q₁ * koszulSign 𝕜 p q₂ := by
  cases p <;> cases q₁ <;> cases q₂ <;> simp [koszulSign]

end Parity

/-- The sign `(-1)ᵏ` of an integer `k`, as an element of a ring `𝕜`: it is `1` for even `k` and `-1` for odd `k`. The
integer can be negative. -/
def intSign (𝕜 : Type*) [Ring 𝕜] (k : ℤ) : 𝕜 :=
  if k % 2 = 0 then 1 else -1

section IntSignLemmas

variable {𝕜 : Type*} [Ring 𝕜]

@[simp] theorem intSign_zero : intSign 𝕜 0 = 1 := by simp [intSign]
@[simp] theorem intSign_one : intSign 𝕜 1 = -1 := by simp [intSign]
@[simp] theorem intSign_neg_one : intSign 𝕜 (-1) = -1 := by simp [intSign]

theorem intSign_add (a b : ℤ) : intSign 𝕜 (a + b) = intSign 𝕜 a * intSign 𝕜 b := by
  unfold intSign
  have ha : a % 2 = 0 ∨ a % 2 = 1 := Int.emod_two_eq_zero_or_one a
  have hb : b % 2 = 0 ∨ b % 2 = 1 := Int.emod_two_eq_zero_or_one b
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    simp [Int.add_emod, ha, hb]

theorem intSign_neg (a : ℤ) : intSign 𝕜 (-a) = intSign 𝕜 a := by
  unfold intSign
  have ha : a % 2 = 0 ∨ a % 2 = 1 := Int.emod_two_eq_zero_or_one a
  rcases ha with ha | ha
  · have h : (-a) % 2 = 0 := by omega
    simp [ha, h]
  · have h : (-a) % 2 = 1 := by omega
    simp [ha, h]

theorem intSign_sub (a b : ℤ) : intSign 𝕜 (a - b) = intSign 𝕜 a * intSign 𝕜 b := by
  rw [sub_eq_add_neg, intSign_add, intSign_neg]

@[simp] theorem intSign_natCast (n : ℕ) : intSign 𝕜 (n : ℤ) = (-1 : 𝕜) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, intSign_add, ih, intSign_one, pow_succ]

@[simp] theorem intSign_mul_self (a : ℤ) : intSign 𝕜 a * intSign 𝕜 a = 1 := by
  unfold intSign
  split_ifs <;> simp

end IntSignLemmas

section InvFactLemmas

variable {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜]

@[simp] theorem invFact_zero : invFact 𝕜 0 = 1 := by simp [invFact]
@[simp] theorem invFact_one : invFact 𝕜 1 = 1 := by simp [invFact]

/-- `(1/n!) n! = 1`. This is `invFact_mul_factorial`, with the ring as an implicit argument. -/
theorem invFact_mul_fact (n : ℕ) : invFact 𝕜 n * (n.factorial : 𝕜) = 1 := by
  rw [invFact, show (n.factorial : 𝕜) = algebraMap ℚ 𝕜 (n.factorial : ℚ) by simp,
    ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]

/-- `n! (1/n!) = 1`. This is `factorial_mul_invFact`, with the ring as an implicit argument. -/
theorem fact_mul_invFact (n : ℕ) : (n.factorial : 𝕜) * invFact 𝕜 n = 1 := by
  rw [mul_comm, invFact_mul_fact]

theorem invFact_succ_mul (n : ℕ) : ((n + 1 : ℕ) : 𝕜) * invFact 𝕜 (n + 1) = invFact 𝕜 n := by
  rw [invFact, invFact, show ((n + 1 : ℕ) : 𝕜) = algebraMap ℚ 𝕜 (n + 1 : ℚ) by push_cast; rfl,
    ← map_mul]
  congr 1
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, ← mul_assoc]
  push_cast
  rw [mul_inv_cancel₀ (by positivity), one_mul]

theorem inv_natSucc_mul_invFact (n : ℕ) :
    algebraMap ℚ 𝕜 ((n + 1 : ℚ)⁻¹) * invFact 𝕜 n = invFact 𝕜 (n + 1) := by
  rw [invFact, invFact, ← map_mul]
  congr 1
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
  push_cast
  ring

theorem inv_natSucc_mul_natSucc (n : ℕ) :
    algebraMap ℚ 𝕜 ((n + 1 : ℚ)⁻¹) * ((n + 1 : ℕ) : 𝕜) = 1 := by
  rw [show ((n + 1 : ℕ) : 𝕜) = algebraMap ℚ 𝕜 (n + 1 : ℚ) by push_cast; rfl,
    ← map_mul, inv_mul_cancel₀ (by positivity), map_one]

/-- The relation `(r+1) C(a,r+1) = (a-r) C(a,r)` for an element `a` of a commutative `ℚ`-algebra and `r ≥ 0`. Here
`C(a,r)` is the binomial coefficient `genChoose a r`. -/
theorem genChoose_succ_mul (a : 𝕜) (r : ℕ) :
    ((r + 1 : ℕ) : 𝕜) * genChoose a (r + 1) = (a - (r : 𝕜)) * genChoose a r := by
  have h := genChoose_mul_choose (𝕜 := 𝕜) a r 1
  rw [Nat.choose_succ_self_right, genChoose_one_right] at h
  rw [mul_comm, h, mul_comm]

/-- The binomial coefficients of `-1`: `C(-1,r) = (-1)ʳ` in a commutative `ℚ`-algebra, for all `r ≥ 0`. Here `C(a,r)` is
`genChoose a r`. -/
theorem genChoose_neg_one (r : ℕ) : genChoose (-1 : 𝕜) r = (-1 : 𝕜) ^ r := by
  have h := genChoose_neg (𝕜 := 𝕜) (-1 : 𝕜) r
  have h1 : (r : 𝕜) - (-1 : 𝕜) - 1 = (r : 𝕜) := by ring
  rw [h1, genChoose_natCast, Nat.choose_self, Nat.cast_one] at h
  have hsq : (-1 : 𝕜) ^ r * (-1 : 𝕜) ^ r = 1 := by rw [← mul_pow]; norm_num
  calc genChoose (-1 : 𝕜) r
      = ((-1 : 𝕜) ^ r * (-1 : 𝕜) ^ r) * genChoose (-1 : 𝕜) r := by rw [hsq, one_mul]
    _ = (-1 : 𝕜) ^ r * ((-1 : 𝕜) ^ r * genChoose (-1 : 𝕜) r) := by ring
    _ = (-1 : 𝕜) ^ r := by rw [h, mul_one]

/-- The identity `∑ᵢ (-1)ⁱ C(N,M+i) C(M-1+i,i) = 1`, `0 ≤ i ≤ N-M`, for natural numbers `1 ≤ M ≤ N`, in a commutative
`ℚ`-algebra. It follows from the Chu–Vandermonde identity. It is used in the proof of skew symmetry in
`VertexAlgebraTools.Basic.Locality`. -/
theorem skew_binom_sum_pos (N M : ℕ) (hMpos : 1 ≤ M) (hMN : M ≤ N) :
    ∑ i ∈ Finset.range (N - M + 1),
      (-1 : 𝕜) ^ i * (Nat.choose N (M + i) : 𝕜) * genChoose ((M - 1 + i : ℕ) : 𝕜) i = 1 := by
  have hterm : ∀ i ∈ Finset.range (N - M + 1),
      (-1 : 𝕜) ^ i * (Nat.choose N (M + i) : 𝕜) * genChoose ((M - 1 + i : ℕ) : 𝕜) i =
      genChoose (-(M : 𝕜)) i * genChoose (N : 𝕜) (N - M - i) := by
    intro i hi
    have hi' : i ≤ N - M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hM1 : (i : 𝕜) - ((M - 1 + i : ℕ) : 𝕜) - 1 = -(M : 𝕜) := by
      rw [Nat.cast_add, Nat.cast_sub hMpos, Nat.cast_one]; ring
    have hneg : (-1 : 𝕜) ^ i * genChoose ((M - 1 + i : ℕ) : 𝕜) i = genChoose (-(M : 𝕜)) i := by
      rw [genChoose_neg, hM1]
    have hsymm : (Nat.choose N (M + i) : 𝕜) = genChoose (N : 𝕜) (N - M - i) := by
      rw [genChoose_natCast, ← Nat.choose_symm (by omega : M + i ≤ N)]
      congr 2; omega
    calc (-1 : 𝕜) ^ i * (Nat.choose N (M + i) : 𝕜) * genChoose ((M - 1 + i : ℕ) : 𝕜) i
        = ((-1 : 𝕜) ^ i * genChoose ((M - 1 + i : ℕ) : 𝕜) i) * (Nat.choose N (M + i) : 𝕜) := by ring
      _ = genChoose (-(M : 𝕜)) i * genChoose (N : 𝕜) (N - M - i) := by rw [hneg, hsymm]
  rw [Finset.sum_congr rfl hterm, genChoose_add]
  have hadd : -(M : 𝕜) + (N : 𝕜) = ((N - M : ℕ) : 𝕜) := by
    rw [Nat.cast_sub hMN]; ring
  rw [hadd, genChoose_natCast, Nat.choose_self, Nat.cast_one]

/-- The identity `∑ⱼ (-1)^{s-j} C(k,j) C(m+k-j,s-j) = (-1)ˢ C(m,s)`, `0 ≤ j ≤ s`, for elements `k` and `m` of a
commutative `ℚ`-algebra and `s ≥ 0`. It follows from the Chu–Vandermonde identity. It is used in the proof of weak
associativity in `VertexAlgebraTools.Basic.Locality`. -/
theorem weak_assoc_binom_sum (k m : 𝕜) (s : ℕ) :
    ∑ j ∈ Finset.range (s + 1),
      (-1 : 𝕜) ^ (s - j) * genChoose k j * genChoose (m + k - (j : 𝕜)) (s - j) =
    (-1 : 𝕜) ^ s * genChoose m s := by
  have hterm : ∀ j ∈ Finset.range (s + 1),
      (-1 : 𝕜) ^ (s - j) * genChoose k j * genChoose (m + k - (j : 𝕜)) (s - j) =
      genChoose k j * genChoose (-(m + k) + (s : 𝕜) - 1) (s - j) := by
    intro j hj
    have hjs : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hneg := genChoose_neg (𝕜 := 𝕜) (m + k - (j : 𝕜)) (s - j)
    have harg : ((s - j : ℕ) : 𝕜) - (m + k - (j : 𝕜)) - 1 = -(m + k) + (s : 𝕜) - 1 := by
      rw [Nat.cast_sub hjs]; ring
    rw [harg] at hneg
    calc (-1 : 𝕜) ^ (s - j) * genChoose k j * genChoose (m + k - (j : 𝕜)) (s - j)
        = genChoose k j * ((-1 : 𝕜) ^ (s - j) * genChoose (m + k - (j : 𝕜)) (s - j)) := by ring
      _ = genChoose k j * genChoose (-(m + k) + (s : 𝕜) - 1) (s - j) := by rw [hneg]
  rw [Finset.sum_congr rfl hterm, genChoose_add]
  have hsum : k + (-(m + k) + (s : 𝕜) - 1) = (s : 𝕜) - m - 1 := by ring
  rw [hsum, ← genChoose_neg]

end InvFactLemmas

open Classical in
/-- The sum `f(0) + f(1) + ⋯` of a sequence `f : ℕ → M` that vanishes from some index on, with values in an additive
commutative monoid `M`. If `f(j) = 0` for all `j ≥ N`, it is the sum over `j < N` (`finiteSum_eq_sum_range`). For
all other sequences the value is `0` by definition. -/
def finiteSum {M : Type*} [AddCommMonoid M] (f : ℕ → M) : M :=
  if h : ∃ N : ℕ, ∀ j : ℕ, N ≤ j → f j = 0 then
    ∑ j ∈ Finset.range (Classical.choose h), f j
  else 0

section FiniteSumLemmas

variable {M M' : Type*} [AddCommMonoid M] [AddCommMonoid M']

/-- If `f(j) = 0` for all `j ≥ N`, then `finiteSum f` is the sum of the values `f(j)` with `j < N`. -/
theorem finiteSum_eq_sum_range {f : ℕ → M} {N : ℕ} (hN : ∀ j : ℕ, N ≤ j → f j = 0) :
    finiteSum f = ∑ j ∈ Finset.range N, f j := by
  have hex : ∃ N' : ℕ, ∀ j : ℕ, N' ≤ j → f j = 0 := ⟨N, hN⟩
  simp only [finiteSum, hex, ↓reduceDIte]
  set N₀ := Classical.choose hex
  have hN₀ : ∀ j : ℕ, N₀ ≤ j → f j = 0 := Classical.choose_spec hex
  have hsub : ∀ {A B : ℕ}, A ≤ B → (∀ j : ℕ, A ≤ j → f j = 0) →
      ∑ j ∈ Finset.range A, f j = ∑ j ∈ Finset.range B, f j := by
    intro A B hAB hA
    apply Finset.sum_subset (Finset.range_mono hAB)
    intro j _ hjA
    exact hA j (by simp only [Finset.mem_range] at hjA; omega)
  rcases le_total N₀ N with h | h
  · exact hsub h hN₀
  · exact (hsub h hN).symm

theorem finiteSum_congr {f g : ℕ → M} (h : ∀ j : ℕ, f j = g j) :
    finiteSum f = finiteSum g := by
  have hfun : f = g := funext h
  rw [hfun]

theorem finiteSum_zero : finiteSum (fun _ : ℕ => (0 : M)) = 0 := by
  rw [finiteSum_eq_sum_range (N := 0) (fun _ _ => rfl)]
  simp

theorem finiteSum_eq_zero {f : ℕ → M} (h : ∀ j : ℕ, f j = 0) : finiteSum f = 0 := by
  rw [finiteSum_congr h, finiteSum_zero]

theorem finiteSum_eq_single {f : ℕ → M} (k : ℕ) (hk : ∀ j : ℕ, j ≠ k → f j = 0) :
    finiteSum f = f k := by
  rw [finiteSum_eq_sum_range (N := k + 1) (fun j hj => hk j (by omega))]
  rw [Finset.sum_eq_single k]
  · intro j _ hjk; exact hk j hjk
  · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (Nat.lt_succ_self k))

/-- If the sequences `f` and `g` vanish from some index on, then `∑ⱼ (f(j) + g(j)) = ∑ⱼ f(j) + ∑ⱼ g(j)`. Here `∑ⱼ` is
the sum over all `j ≥ 0` (`finiteSum`). -/
theorem finiteSum_add {f g : ℕ → M}
    (hf : ∃ N₁ : ℕ, ∀ j : ℕ, N₁ ≤ j → f j = 0)
    (hg : ∃ N₂ : ℕ, ∀ j : ℕ, N₂ ≤ j → g j = 0) :
    finiteSum (fun j => f j + g j) = finiteSum f + finiteSum g := by
  rcases hf with ⟨N₁, h₁⟩
  rcases hg with ⟨N₂, h₂⟩
  let N := max N₁ N₂
  have h₁' : ∀ j, N ≤ j → f j = 0 := fun j hj => h₁ j (le_trans (le_max_left _ _) hj)
  have h₂' : ∀ j, N ≤ j → g j = 0 := fun j hj => h₂ j (le_trans (le_max_right _ _) hj)
  rw [finiteSum_eq_sum_range (N := N) (fun j hj => by rw [h₁' j hj, h₂' j hj, add_zero]),
    finiteSum_eq_sum_range h₁', finiteSum_eq_sum_range h₂', Finset.sum_add_distrib]

theorem finiteSum_sub {G : Type*} [AddCommGroup G] {f g : ℕ → G}
    (hf : ∃ N₁ : ℕ, ∀ j : ℕ, N₁ ≤ j → f j = 0)
    (hg : ∃ N₂ : ℕ, ∀ j : ℕ, N₂ ≤ j → g j = 0) :
    finiteSum (fun j => f j - g j) = finiteSum f - finiteSum g := by
  rcases hf with ⟨N₁, h₁⟩
  rcases hg with ⟨N₂, h₂⟩
  let N := max N₁ N₂
  have h₁' : ∀ j, N ≤ j → f j = 0 := fun j hj => h₁ j (le_trans (le_max_left _ _) hj)
  have h₂' : ∀ j, N ≤ j → g j = 0 := fun j hj => h₂ j (le_trans (le_max_right _ _) hj)
  rw [finiteSum_eq_sum_range (N := N) (fun j hj => by rw [h₁' j hj, h₂' j hj, sub_self]),
    finiteSum_eq_sum_range h₁', finiteSum_eq_sum_range h₂', Finset.sum_sub_distrib]

/-- If the sequence `f` vanishes from some index on, then `∑ⱼ c f(j) = c ∑ⱼ f(j)`. Here `∑ⱼ` is the sum over all `j ≥ 0`
(`finiteSum`), the values of `f` belong to a module over a semiring, and `c` is an element of the semiring. -/
theorem finiteSum_smul {R : Type*} [Semiring R] [Module R M] (c : R) {f : ℕ → M}
    (hf : ∃ N : ℕ, ∀ j : ℕ, N ≤ j → f j = 0) :
    finiteSum (fun j => c • f j) = c • finiteSum f := by
  rcases hf with ⟨N, hN⟩
  rw [finiteSum_eq_sum_range (N := N) (fun j hj => by rw [hN j hj, smul_zero]),
    finiteSum_eq_sum_range hN, Finset.smul_sum]

/-- A linear map `L` commutes with the sum of a sequence `f` that vanishes from some index on:
`L(∑ⱼ f(j)) = ∑ⱼ L(f(j))`. Here `∑ⱼ` is the sum over all `j ≥ 0` (`finiteSum`). -/
theorem map_finiteSum {R : Type*} [Semiring R] [Module R M] [Module R M']
    (L : M →ₗ[R] M') {f : ℕ → M} (hf : ∃ N : ℕ, ∀ j : ℕ, N ≤ j → f j = 0) :
    L (finiteSum f) = finiteSum (fun j => L (f j)) := by
  rcases hf with ⟨N, hN⟩
  rw [finiteSum_eq_sum_range hN,
    finiteSum_eq_sum_range (N := N) (fun j hj => by rw [hN j hj, map_zero]), map_sum]

/-- If the sequence `f` vanishes from some index on and `f(0) = 0`, then `∑ⱼ f(j) = ∑ⱼ f(j+1)`. Here `∑ⱼ` is the sum
over all `j ≥ 0` (`finiteSum`). -/
theorem finiteSum_shift {f : ℕ → M} (h0 : f 0 = 0)
    (hf : ∃ N : ℕ, ∀ j : ℕ, N ≤ j → f j = 0) :
    finiteSum f = finiteSum (fun j => f (j + 1)) := by
  rcases hf with ⟨N, hN⟩
  rw [finiteSum_eq_sum_range (N := N + 1) (fun j hj => hN j (by omega)),
    finiteSum_eq_sum_range (N := N) (fun j hj => hN (j + 1) (by omega)),
    Finset.sum_range_succ', h0, add_zero]

end FiniteSumLemmas

end VertexAlgebraTools
