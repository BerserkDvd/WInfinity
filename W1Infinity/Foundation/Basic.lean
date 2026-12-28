module

public import W1Infinity.Foundation.Binomial
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vertex superalgebras and even vertex algebras
-/

@[expose] public section

noncomputable section

open scoped Polynomial
open W1Infinity.Algebra

namespace W1Infinity.VOA

/-! ### Section 1: $\mathbb{Z}/2$-Parity, Koszul Signs, Integer Signs, and Finite Sums -/

/-- $\mathbb{Z}/2$-grading parity for vertex superalgebras. -/
inductive Parity : Type
  | even
  | odd
  deriving DecidableEq, Repr

namespace Parity

/-- Addition on $\mathbb{Z}/2$-parities (`even` is `0`, `odd` is `1`). -/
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

/-- Koszul sign `(-1)^{|a||b|}` in an arbitrary ring `𝕜`. -/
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

/-- Integer sign `(-1)^k` in any ring `𝕜` (without requiring `GroupWithZero` for `zpow`). -/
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

/-- Inverse factorial `(n!)⁻¹` in any commutative `ℚ`-algebra `𝕜`. -/
def invFact (𝕜 : Type*) [CommRing 𝕜] [Algebra ℚ 𝕜] (n : ℕ) : 𝕜 :=
  algebraMap ℚ 𝕜 ((n.factorial : ℚ)⁻¹)

section InvFactLemmas

variable {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜]

@[simp] theorem invFact_zero : invFact 𝕜 0 = 1 := by simp [invFact]
@[simp] theorem invFact_one : invFact 𝕜 1 = 1 := by simp [invFact]

theorem invFact_mul_fact (n : ℕ) : invFact 𝕜 n * (n.factorial : 𝕜) = 1 := by
  rw [invFact, show (n.factorial : 𝕜) = algebraMap ℚ 𝕜 (n.factorial : ℚ) by simp,
    ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]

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

/-- Absorption identity for `genChoose`: `(r + 1) * \binom{a}{r + 1} = (a - r) * \binom{a}{r}`. -/
theorem genChoose_succ_mul (a : 𝕜) (r : ℕ) :
    ((r + 1 : ℕ) : 𝕜) * genChoose a (r + 1) = (a - (r : 𝕜)) * genChoose a r := by
  have h := genChoose_mul_choose (𝕜 := 𝕜) a r 1
  rw [Nat.choose_succ_self_right, genChoose_one_right] at h
  rw [mul_comm, h, mul_comm]

theorem genChoose_neg_one (r : ℕ) : genChoose (-1 : 𝕜) r = (-1 : 𝕜) ^ r := by
  have h := genChoose_neg (𝕜 := 𝕜) (-1 : 𝕜) r
  have h1 : (r : 𝕜) - (-1 : 𝕜) - 1 = (r : 𝕜) := by ring
  rw [h1, genChoose_natCast, Nat.choose_self, Nat.cast_one] at h
  have hsq : (-1 : 𝕜) ^ r * (-1 : 𝕜) ^ r = 1 := by rw [← mul_pow]; norm_num
  calc genChoose (-1 : 𝕜) r
      = ((-1 : 𝕜) ^ r * (-1 : 𝕜) ^ r) * genChoose (-1 : 𝕜) r := by rw [hsq, one_mul]
    _ = (-1 : 𝕜) ^ r * ((-1 : 𝕜) ^ r * genChoose (-1 : 𝕜) r) := by ring
    _ = (-1 : 𝕜) ^ r := by rw [h, mul_one]

/-- Key Chu–Vandermonde identity for the skew-symmetry of `a_{(n)} b` (with `M = n + 1 + r` for the term with `T^r`):
for natural numbers `1 ≤ M ≤ N`, $\sum_{i=0}^{N-M} (-1)^i \binom{N}{M+i} \binom{M-1+i}{i} = 1$. -/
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

/-- Key Chu–Vandermonde identity for weak associativity:
$\sum_{j=0}^s (-1)^{s-j} \binom{k}{j} \binom{m+k-j}{s-j} = (-1)^s \binom{m}{s}$. -/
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
/-- Sum of an eventually-zero sequence `f : ℕ → M`. If `∃ N, ∀ j ≥ N, f j = 0`, returns
`∑ j ∈ Finset.range N, f j` (independent of `N`); otherwise `0`. -/
def finiteSum {M : Type*} [AddCommMonoid M] (f : ℕ → M) : M :=
  if h : ∃ N : ℕ, ∀ j : ℕ, N ≤ j → f j = 0 then
    ∑ j ∈ Finset.range (Classical.choose h), f j
  else 0

section FiniteSumLemmas

variable {M M' : Type*} [AddCommMonoid M] [AddCommMonoid M']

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

theorem finiteSum_smul {R : Type*} [Semiring R] [Module R M] (c : R) {f : ℕ → M}
    (hf : ∃ N : ℕ, ∀ j : ℕ, N ≤ j → f j = 0) :
    finiteSum (fun j => c • f j) = c • finiteSum f := by
  rcases hf with ⟨N, hN⟩
  rw [finiteSum_eq_sum_range (N := N) (fun j hj => by rw [hN j hj, smul_zero]),
    finiteSum_eq_sum_range hN, Finset.smul_sum]

theorem map_finiteSum {R : Type*} [Semiring R] [Module R M] [Module R M']
    (L : M →ₗ[R] M') {f : ℕ → M} (hf : ∃ N : ℕ, ∀ j : ℕ, N ≤ j → f j = 0) :
    L (finiteSum f) = finiteSum (fun j => L (f j)) := by
  rcases hf with ⟨N, hN⟩
  rw [finiteSum_eq_sum_range hN,
    finiteSum_eq_sum_range (N := N) (fun j hj => by rw [hN j hj, map_zero]), map_sum]

theorem finiteSum_shift {f : ℕ → M} (h0 : f 0 = 0)
    (hf : ∃ N : ℕ, ∀ j : ℕ, N ≤ j → f j = 0) :
    finiteSum f = finiteSum (fun j => f (j + 1)) := by
  rcases hf with ⟨N, hN⟩
  rw [finiteSum_eq_sum_range (N := N + 1) (fun j hj => hN j (by omega)),
    finiteSum_eq_sum_range (N := N) (fun j hj => hN (j + 1) (by omega)),
    Finset.sum_range_succ', h0, add_zero]

end FiniteSumLemmas

/-! ### Section 2: `VertexSuperAlgebra` and `VertexAlgebra` -/

/-- A $\mathbb{Z}/2$-graded algebraic **Vertex Superalgebra** over a commutative `ℚ`-algebra `𝕜`,
axiomatized via Borcherds $n$-th products `prod (n : ℤ) : V →ₗ[𝕜] V →ₗ[𝕜] V` encoding
$Y(a, z) b = \sum_{n \in \mathbb{Z}} (a_{(n)} b) z^{-n-1}$. -/
class VertexSuperAlgebra (𝕜 : Type*) (V : Type*) [CommRing 𝕜] [Algebra ℚ 𝕜]
    [AddCommGroup V] [Module 𝕜 V] where
  /-- Parity projection onto the even (`Parity.even`) and odd (`Parity.odd`) parts of `V`. -/
  proj : Parity → (V →ₗ[𝕜] V)
  /-- Direct sum decomposition `proj even + proj odd = id`. -/
  proj_add : ∀ a : V, proj Parity.even a + proj Parity.odd a = a
  /-- Idempotence and orthogonality of parity projections. -/
  proj_comp : ∀ (p q : Parity) (a : V), proj p (proj q a) = if p = q then proj p a else 0
  /-- Vacuum vector `|0⟩`. -/
  vac : V
  /-- The vacuum is even. -/
  proj_vac : proj Parity.even vac = vac
  /-- Infinitesimal translation operator `T`. -/
  T : V →ₗ[𝕜] V
  /-- Translation preserves parity. -/
  proj_T : ∀ (p : Parity) (a : V), proj p (T a) = T (proj p a)
  /-- Vacuum is translation-invariant: `T |0⟩ = 0`. -/
  T_vac : T vac = 0
  /-- The $n$-th vertex product `a_{(n)} b`. -/
  prod : ℤ → V →ₗ[𝕜] V →ₗ[𝕜] V
  /-- Products respect the $\mathbb{Z}/2$-grading: `|a_{(n)} b| = |a| + |b|`. -/
  proj_prod : ∀ (n : ℤ) (p q : Parity) (a b : V),
    proj (p + q) (prod n (proj p a) (proj q b)) = prod n (proj p a) (proj q b)
  /-- Truncation: for every `a, b`, `a_{(n)} b = 0` for all sufficiently large `n`. -/
  truncation : ∀ a b : V, ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) ≤ n → prod n a b = 0
  /-- Left vacuum axiom: `vac_{(-1)} b = b`. -/
  vac_neg_one : ∀ b : V, prod (-1) vac b = b
  /-- Left vacuum vanishing: `vac_{(n)} b = 0` for `n ≠ -1`. -/
  vac_prod_ne : ∀ (n : ℤ) (b : V), n ≠ -1 → prod n vac b = 0
  /-- Right vacuum creation: `a_{(-1)} vac = a`. -/
  prod_vac_neg_one : ∀ a : V, prod (-1) a vac = a
  /-- Right vacuum regularity: `a_{(n)} vac = 0` for `n ≥ 0`. -/
  prod_vac_nonneg : ∀ (n : ℤ) (a : V), 0 ≤ n → prod n a vac = 0
  /-- Left translation formula: `(Ta)_{(n)} b = -n • a_{(n-1)} b`. -/
  prod_T_left : ∀ (n : ℤ) (a b : V), prod n (T a) b = -(n : 𝕜) • prod (n - 1) a b
  /-- Derivation property of `T`: `T(a_{(n)} b) = (Ta)_{(n)} b + a_{(n)} (Tb)`. -/
  T_prod : ∀ (n : ℤ) (a b : V), T (prod n a b) = prod n (T a) b + prod n a (T b)
  /-- Full Borcherds identity for homogeneous `a ∈ V_p`, `b ∈ V_q`, arbitrary `c ∈ V`,
  and all `m, n, k ∈ ℤ`. -/
  borcherds : ∀ {p q : Parity} {a b : V} (c : V) (m n k : ℤ),
    proj p a = a → proj q b = b →
    finiteSum (fun j => genChoose (m : 𝕜) j • prod (m + n - j) (prod (k + j) a b) c) =
    finiteSum (fun j => ((-1 : 𝕜) ^ j * genChoose (k : 𝕜) j) •
      (prod (m + k - j) a (prod (n + j) b c) -
        (intSign 𝕜 k * Parity.koszulSign 𝕜 p q) • prod (n + k - j) b (prod (m + j) a c)))

/-- Purely even **Vertex Algebra** over `𝕜` (the odd part `proj Parity.odd` vanishes). -/
class VertexAlgebra (𝕜 : Type*) (V : Type*) [CommRing 𝕜] [Algebra ℚ 𝕜]
    [AddCommGroup V] [Module 𝕜 V] extends VertexSuperAlgebra 𝕜 V where
  odd_eq_zero : ∀ a : V, proj Parity.odd a = 0

namespace VertexAlgebra

variable {𝕜 : Type*} {V : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [VertexAlgebra 𝕜 V]

@[simp]
theorem proj_even_eq (a : V) :
    VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even a = a := by
  have h := VertexSuperAlgebra.proj_add (𝕜 := 𝕜) a
  rw [odd_eq_zero a, add_zero] at h
  exact h

end VertexAlgebra

namespace VertexSuperAlgebra

section BasicLemmas

variable {𝕜 : Type*} {V : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [VertexSuperAlgebra 𝕜 V]

@[simp] theorem proj_self (p : Parity) (a : V) :
    proj (𝕜 := 𝕜) p (proj (𝕜 := 𝕜) p a) = proj (𝕜 := 𝕜) p a := by
  simp [proj_comp]

theorem proj_ne (p q : Parity) (hpq : p ≠ q) (a : V) :
    proj (𝕜 := 𝕜) p (proj (𝕜 := 𝕜) q a) = 0 := by
  rw [proj_comp, ite_eq_right hpq]

theorem proj_eq_zero_of_homog {p q : Parity} {a : V} (hpq : p ≠ q)
    (ha : proj (𝕜 := 𝕜) q a = a) : proj (𝕜 := 𝕜) p a = 0 := by
  rw [← ha, proj_ne p q hpq]

theorem proj_odd_vac : proj (𝕜 := 𝕜) Parity.odd (vac (𝕜 := 𝕜) (V := V)) = 0 := by
  rw [← proj_vac (𝕜 := 𝕜) (V := V), proj_ne Parity.odd Parity.even (by decide)]

theorem isHomog_prod {p q : Parity} {a b : V} (n : ℤ)
    (ha : proj (𝕜 := 𝕜) p a = a) (hb : proj (𝕜 := 𝕜) q b = b) :
    proj (𝕜 := 𝕜) (p + q) (prod (𝕜 := 𝕜) n a b) = prod (𝕜 := 𝕜) n a b := by
  conv_lhs => rw [← ha, ← hb]
  rw [proj_prod, ha, hb]

theorem isHomog_T {p : Parity} {a : V} (ha : proj (𝕜 := 𝕜) p a = a) :
    proj (𝕜 := 𝕜) p (T (𝕜 := 𝕜) a) = T (𝕜 := 𝕜) a := by
  rw [proj_T, ha]

theorem truncation_nat (a b : V) (k : ℤ) :
    ∃ N : ℕ, ∀ j : ℕ, N ≤ j → prod (𝕜 := 𝕜) (k + j) a b = 0 := by
  obtain ⟨M, hM⟩ := truncation (𝕜 := 𝕜) a b
  refine ⟨Int.toNat (max ((M : ℤ) - k) 0), fun j hj => ?_⟩
  apply hM
  omega

/-- **Borcherds Commutator Formula** (setting `k = 0` in the Borcherds identity):
$$a_{(m)}(b_{(n)} c) - (-1)^{|a||b|} b_{(n)}(a_{(m)} c)
  = \sum_{j \ge 0} \binom{m}{j} (a_{(j)} b)_{(m+n-j)} c.$$ -/
theorem borcherds_comm {p q : Parity} {a b : V} (c : V) (m n : ℤ)
    (ha : proj (𝕜 := 𝕜) p a = a) (hb : proj (𝕜 := 𝕜) q b = b) :
    prod (𝕜 := 𝕜) m a (prod (𝕜 := 𝕜) n b c) -
      Parity.koszulSign 𝕜 p q • prod (𝕜 := 𝕜) n b (prod (𝕜 := 𝕜) m a c) =
    finiteSum (fun j => genChoose (m : 𝕜) j • prod (𝕜 := 𝕜) (m + n - j) (prod (𝕜 := 𝕜) j a b) c) := by
  have h := borcherds (𝕜 := 𝕜) c m n 0 ha hb
  simp only [zero_add, add_zero, intSign_zero, one_mul] at h
  rw [h]
  symm
  rw [finiteSum_eq_single 0]
  · simp [genChoose_zero_right]
  · intro j hj
    cases j with
    | zero => exact absurd rfl hj
    | succ r =>
      rw [Int.cast_zero, genChoose_zero_succ, mul_zero, zero_smul]

/-- **Borcherds Iterate / Associativity Formula** (setting `m = 0` in the Borcherds identity):
$$(a_{(k)} b)_{(n)} c = \sum_{j \ge 0} (-1)^j \binom{k}{j}
  \Bigl(a_{(k-j)}(b_{(n+j)} c) - (-1)^{k + |a||b|} b_{(n+k-j)}(a_{(j)} c)\Bigr).$$ -/
theorem borcherds_iterate {p q : Parity} {a b : V} (c : V) (k n : ℤ)
    (ha : proj (𝕜 := 𝕜) p a = a) (hb : proj (𝕜 := 𝕜) q b = b) :
    prod (𝕜 := 𝕜) n (prod (𝕜 := 𝕜) k a b) c =
    finiteSum (fun j => ((-1 : 𝕜) ^ j * genChoose (k : 𝕜) j) •
      (prod (𝕜 := 𝕜) (k - j) a (prod (𝕜 := 𝕜) (n + j) b c) -
        (intSign 𝕜 k * Parity.koszulSign 𝕜 p q) • prod (𝕜 := 𝕜) (n + k - j) b (prod (𝕜 := 𝕜) j a c))) := by
  have h := borcherds (𝕜 := 𝕜) c 0 n k ha hb
  simp only [Int.cast_zero, zero_add] at h
  rw [← h]
  symm
  rw [finiteSum_eq_single 0]
  · simp [genChoose_zero_right]
  · intro j hj
    cases j with
    | zero => exact absurd rfl hj
    | succ r =>
      rw [genChoose_zero_succ, zero_smul]

/-- **Normal-Ordering Iterate Formula** (`k = -1` in `borcherds_iterate`):
$$(a_{(-1)} b)_{(n)} c = \sum_{j \ge 0} \Bigl(a_{(-1-j)}(b_{(n+j)} c) + (-1)^{|a||b|} b_{(n-1-j)}(a_{(j)} c)\Bigr).$$ -/
theorem borcherds_normal_order {p q : Parity} {a b : V} (c : V) (n : ℤ)
    (ha : proj (𝕜 := 𝕜) p a = a) (hb : proj (𝕜 := 𝕜) q b = b) :
    prod (𝕜 := 𝕜) n (prod (𝕜 := 𝕜) (-1) a b) c =
    finiteSum (fun j =>
      prod (𝕜 := 𝕜) (-1 - j) a (prod (𝕜 := 𝕜) (n + j) b c) +
        Parity.koszulSign 𝕜 p q • prod (𝕜 := 𝕜) (n - 1 - j) b (prod (𝕜 := 𝕜) j a c)) := by
  rw [borcherds_iterate (𝕜 := 𝕜) c (-1) n ha hb]
  refine finiteSum_congr fun j => ?_
  rw [Int.cast_neg, Int.cast_one, genChoose_neg_one, ← mul_pow, neg_one_mul, neg_neg, one_pow,
    one_smul, intSign_neg_one, neg_one_mul, neg_smul, sub_neg_eq_add]
  congr 2

/-- `a_{(0)}` is a graded derivation of all $n$-th products. -/
theorem prod_zero_deriv {p q : Parity} {a b : V} (c : V) (n : ℤ)
    (ha : proj (𝕜 := 𝕜) p a = a) (hb : proj (𝕜 := 𝕜) q b = b) :
    prod (𝕜 := 𝕜) 0 a (prod (𝕜 := 𝕜) n b c) =
      prod (𝕜 := 𝕜) n (prod (𝕜 := 𝕜) 0 a b) c +
        Parity.koszulSign 𝕜 p q • prod (𝕜 := 𝕜) n b (prod (𝕜 := 𝕜) 0 a c) := by
  have h := borcherds_comm (𝕜 := 𝕜) c 0 n ha hb
  rw [finiteSum_eq_single 0] at h
  · simp only [Int.cast_zero, genChoose_zero_right, one_smul, zero_add, Nat.cast_zero,
      sub_zero] at h
    exact eq_add_of_sub_eq h
  · intro j hj
    cases j with
    | zero => exact absurd rfl hj
    | succ r =>
      simp [genChoose_zero_succ]

/-- Iterated left translation: `(T^r a)_{(m)} b = (-1)^r r! \binom{m}{r} a_{(m-r)} b`. -/
theorem prod_iter_T_left (r : ℕ) (m : ℤ) (a b : V) :
    prod (𝕜 := 𝕜) m (((T (𝕜 := 𝕜))^[r]) a) b =
      ((-1 : 𝕜) ^ r * (r.factorial : 𝕜) * genChoose (m : 𝕜) r) • prod (𝕜 := 𝕜) (m - r) a b := by
  induction r generalizing m with
  | zero => simp [genChoose_zero_right]
  | succ r ih =>
    rw [Function.iterate_succ_apply', prod_T_left, ih (m - 1), smul_smul]
    have hcoeff :
        -(m : 𝕜) * ((-1 : 𝕜) ^ r * (r.factorial : 𝕜) * genChoose ((m - 1 : ℤ) : 𝕜) r) =
          (-1 : 𝕜) ^ (r + 1) * ((r + 1).factorial : 𝕜) * genChoose (m : 𝕜) (r + 1) := by
      have h1 : genChoose (m : 𝕜) (r + 1) * ((r + 1 : ℕ) : 𝕜) =
          (m : 𝕜) * genChoose ((m - 1 : ℤ) : 𝕜) r := by
        have hm := genChoose_mul_choose (𝕜 := 𝕜) (m : 𝕜) 1 r
        rw [Nat.add_comm 1 r, Nat.choose_one_right, genChoose_one_right, Nat.cast_one] at hm
        rw [Int.cast_sub, Int.cast_one]
        exact hm
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      calc -(m : 𝕜) * ((-1 : 𝕜) ^ r * (r.factorial : 𝕜) * genChoose ((m - 1 : ℤ) : 𝕜) r)
          = (-1 : 𝕜) ^ r * (-1 : 𝕜) * (r.factorial : 𝕜) *
              ((m : 𝕜) * genChoose ((m - 1 : ℤ) : 𝕜) r) := by ring
        _ = (-1 : 𝕜) ^ r * (-1 : 𝕜) * (r.factorial : 𝕜) *
              (genChoose (m : 𝕜) (r + 1) * ((r + 1 : ℕ) : 𝕜)) := by rw [← h1]
        _ = (-1 : 𝕜) ^ r * (-1 : 𝕜) * (((r + 1 : ℕ) : 𝕜) * (r.factorial : 𝕜)) *
              genChoose (m : 𝕜) (r + 1) := by ring
    rw [hcoeff, show m - 1 - (r : ℤ) = m - ((r + 1 : ℕ) : ℤ) by omega]

/-- Vacuum creation formula: `a_{(-1-r)} vac = (1 / r!) T^r a`. -/
theorem prod_neg_succ_vac (r : ℕ) (a : V) :
    prod (𝕜 := 𝕜) (-1 - (r : ℤ)) a (vac (𝕜 := 𝕜)) = invFact 𝕜 r • ((T (𝕜 := 𝕜))^[r]) a := by
  induction r with
  | zero => simp [prod_vac_neg_one]
  | succ r ih =>
    have hT := T_prod (𝕜 := 𝕜) (-1 - (r : ℤ)) a (vac (𝕜 := 𝕜))
    rw [T_vac, map_zero, add_zero, prod_T_left] at hT
    have hidx : -1 - (r : ℤ) - 1 = -1 - ((r + 1 : ℕ) : ℤ) := by omega
    rw [hidx] at hT
    have hcoeff : -((-1 - (r : ℤ) : ℤ) : 𝕜) = ((r + 1 : ℕ) : 𝕜) := by push_cast; ring
    rw [hcoeff, ih, map_smul, ← Function.iterate_succ_apply' (T (𝕜 := 𝕜)) r a] at hT
    have hmul := congrArg (fun v : V => algebraMap ℚ 𝕜 ((r + 1 : ℚ)⁻¹) • v) hT
    simp only [smul_smul, inv_natSucc_mul_invFact, inv_natSucc_mul_natSucc, one_smul] at hmul
    exact hmul.symm

/-- `a_{(-2)} vac = T a`. -/
theorem prod_neg_two_vac (a : V) : prod (𝕜 := 𝕜) (-2) a (vac (𝕜 := 𝕜)) = T (𝕜 := 𝕜) a := by
  have h := prod_neg_succ_vac (𝕜 := 𝕜) 1 a
  simpa using h

/-- **Skew-Symmetry** of a Vertex Superalgebra (derived from Borcherds at `m = -1, n = 0, c = vac`):
$$a_{(k)} b = (-1)^{|a||b|} \sum_{j \ge 0} \frac{(-1)^{k+1+j}}{j!} T^j (b_{(k+j)} a).$$ -/
theorem skew_symmetry {p q : Parity} {a b : V} (k : ℤ)
    (ha : proj (𝕜 := 𝕜) p a = a) (hb : proj (𝕜 := 𝕜) q b = b) :
    prod (𝕜 := 𝕜) k a b =
      Parity.koszulSign 𝕜 p q •
        finiteSum (fun j =>
          (intSign 𝕜 (k + 1 + j) * invFact 𝕜 j) • ((T (𝕜 := 𝕜))^[j]) (prod (𝕜 := 𝕜) (k + j) b a)) := by
  have h := borcherds (𝕜 := 𝕜) (vac (𝕜 := 𝕜)) (-1) 0 k hb ha
  have hRHS :
      finiteSum (fun j => ((-1 : 𝕜) ^ j * genChoose (k : 𝕜) j) •
        (prod (𝕜 := 𝕜) (-1 + k - j) b (prod (𝕜 := 𝕜) (0 + j) a (vac (𝕜 := 𝕜))) -
          (intSign 𝕜 k * Parity.koszulSign 𝕜 q p) •
            prod (𝕜 := 𝕜) (0 + k - j) a (prod (𝕜 := 𝕜) (-1 + j) b (vac (𝕜 := 𝕜))))) =
      -(intSign 𝕜 k * Parity.koszulSign 𝕜 q p) • prod (𝕜 := 𝕜) k a b := by
    rw [finiteSum_eq_single 0]
    · simp only [pow_zero, genChoose_zero_right, mul_one, one_smul, zero_add, Nat.cast_zero,
        sub_zero, add_zero, prod_vac_nonneg 0 a (le_refl 0), map_zero, prod_vac_neg_one, zero_sub,
        neg_smul]
    · intro j hj
      have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj
      have h1 : prod (𝕜 := 𝕜) (0 + (j : ℤ)) a (vac (𝕜 := 𝕜)) = 0 :=
        prod_vac_nonneg (0 + (j : ℤ)) a (by omega)
      have h2 : prod (𝕜 := 𝕜) (-1 + (j : ℤ)) b (vac (𝕜 := 𝕜)) = 0 :=
        prod_vac_nonneg (-1 + (j : ℤ)) b (by omega)
      rw [h1, h2, map_zero, map_zero, smul_zero, sub_self, smul_zero]
  rw [hRHS] at h
  have hmul : -(intSign 𝕜 k * Parity.koszulSign 𝕜 p q) *
      -(intSign 𝕜 k * Parity.koszulSign 𝕜 q p) = 1 := by
    rw [Parity.koszulSign_comm 𝕜 q p, neg_mul_neg]
    calc (intSign 𝕜 k * Parity.koszulSign 𝕜 p q) * (intSign 𝕜 k * Parity.koszulSign 𝕜 p q)
        = (intSign 𝕜 k * intSign 𝕜 k) * (Parity.koszulSign 𝕜 p q * Parity.koszulSign 𝕜 p q) := by ring
      _ = 1 := by rw [intSign_mul_self, Parity.koszulSign_mul_self, mul_one]
  have hL :
      -(intSign 𝕜 k * Parity.koszulSign 𝕜 p q) •
        finiteSum (fun j => genChoose ((-1 : ℤ) : 𝕜) j •
          prod (𝕜 := 𝕜) (-1 + 0 - j) (prod (𝕜 := 𝕜) (k + j) b a) (vac (𝕜 := 𝕜))) =
      prod (𝕜 := 𝕜) k a b := by
    rw [h, smul_smul, hmul, one_smul]
  rw [← hL]
  obtain ⟨N, hN⟩ := truncation_nat (𝕜 := 𝕜) b a k
  have hsupp : ∃ M : ℕ, ∀ j : ℕ, M ≤ j →
      genChoose ((-1 : ℤ) : 𝕜) j •
        prod (𝕜 := 𝕜) (-1 + 0 - j) (prod (𝕜 := 𝕜) (k + j) b a) (vac (𝕜 := 𝕜)) = 0 :=
    ⟨N, fun j hj => by rw [hN j hj, map_zero, LinearMap.zero_apply, smul_zero]⟩
  have hsupp2 : ∃ M : ℕ, ∀ j : ℕ, M ≤ j →
      (intSign 𝕜 (k + 1 + j) * invFact 𝕜 j) • ((T (𝕜 := 𝕜))^[j]) (prod (𝕜 := 𝕜) (k + j) b a) = 0 :=
    ⟨N, fun j hj => by rw [hN j hj, Function.iterate_fixed (map_zero _), smul_zero]⟩
  rw [← finiteSum_smul _ hsupp, ← finiteSum_smul _ hsupp2]
  refine finiteSum_congr fun j => ?_
  rw [show (-1 + 0 - (j : ℤ)) = -1 - (j : ℤ) by omega, prod_neg_succ_vac,
    Int.cast_neg, Int.cast_one, genChoose_neg_one, smul_smul, smul_smul, smul_smul]
  congr 1
  rw [intSign_add, intSign_add, intSign_one, intSign_natCast]
  ring

/-- **Locality** of a Vertex Superalgebra (derived from Borcherds at `k = N` above truncation):
for homogeneous `a ∈ V_p`, `b ∈ V_q`, there exists `N : ℕ` such that `(z - w)^N [Y(a, z), Y(b, w)] = 0`. -/
theorem locality {p q : Parity} {a b : V}
    (ha : proj (𝕜 := 𝕜) p a = a) (hb : proj (𝕜 := 𝕜) q b = b) :
    ∃ N : ℕ, ∀ (m n : ℤ) (c : V),
      ∑ j ∈ Finset.range (N + 1), ((-1 : 𝕜) ^ j * (Nat.choose N j : 𝕜)) •
        (prod (𝕜 := 𝕜) (m + N - j) a (prod (𝕜 := 𝕜) (n + j) b c) -
          Parity.koszulSign 𝕜 p q • prod (𝕜 := 𝕜) (n + j) b (prod (𝕜 := 𝕜) (m + N - j) a c)) = 0 := by
  obtain ⟨N, hN⟩ := truncation (𝕜 := 𝕜) a b
  refine ⟨N, fun m n c => ?_⟩
  have h := borcherds (𝕜 := 𝕜) c m n (N : ℤ) ha hb
  have hLHS : finiteSum (fun j => genChoose (m : 𝕜) j •
      prod (𝕜 := 𝕜) (m + n - j) (prod (𝕜 := 𝕜) ((N : ℤ) + j) a b) c) = 0 := by
    apply finiteSum_eq_zero
    intro j
    rw [hN ((N : ℤ) + j) (by omega), map_zero, LinearMap.zero_apply, smul_zero]
  rw [hLHS] at h
  have hRHS :
      finiteSum (fun j => ((-1 : 𝕜) ^ j * genChoose ((N : ℤ) : 𝕜) j) •
        (prod (𝕜 := 𝕜) (m + N - j) a (prod (𝕜 := 𝕜) (n + j) b c) -
          (intSign 𝕜 (N : ℤ) * Parity.koszulSign 𝕜 p q) •
            prod (𝕜 := 𝕜) (n + N - j) b (prod (𝕜 := 𝕜) (m + j) a c))) =
      ∑ j ∈ Finset.range (N + 1), ((-1 : 𝕜) ^ j * (Nat.choose N j : 𝕜)) •
        (prod (𝕜 := 𝕜) (m + N - j) a (prod (𝕜 := 𝕜) (n + j) b c) -
          (intSign 𝕜 (N : ℤ) * Parity.koszulSign 𝕜 p q) •
            prod (𝕜 := 𝕜) (n + N - j) b (prod (𝕜 := 𝕜) (m + j) a c)) := by
    rw [finiteSum_eq_sum_range (N := N + 1)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Int.cast_natCast, genChoose_natCast]
    · intro j hj
      rw [Int.cast_natCast, genChoose_natCast, Nat.choose_eq_zero_of_lt (by omega),
        Nat.cast_zero, mul_zero, zero_smul]
  rw [hRHS] at h
  simp only [smul_sub, Finset.sum_sub_distrib] at h
  have hrev :
      ∑ j ∈ Finset.range (N + 1),
        ((-1 : 𝕜) ^ j * (Nat.choose N j : 𝕜)) •
          ((intSign 𝕜 (N : ℤ) * Parity.koszulSign 𝕜 p q) •
            prod (𝕜 := 𝕜) (n + N - j) b (prod (𝕜 := 𝕜) (m + j) a c)) =
      ∑ j ∈ Finset.range (N + 1),
        ((-1 : 𝕜) ^ j * (Nat.choose N j : 𝕜)) •
          (Parity.koszulSign 𝕜 p q •
            prod (𝕜 := 𝕜) (n + j) b (prod (𝕜 := 𝕜) (m + N - j) a c)) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hidx : N + 1 - 1 - j = N - j := by omega
    rw [hidx, Nat.choose_symm hjN, smul_smul, smul_smul, intSign_natCast]
    have hsign : ((-1 : 𝕜) ^ (N - j) * (Nat.choose N j : 𝕜)) *
        ((-1 : 𝕜) ^ N * Parity.koszulSign 𝕜 p q) =
        ((-1 : 𝕜) ^ j * (Nat.choose N j : 𝕜)) * Parity.koszulSign 𝕜 p q := by
      have hpow : (-1 : 𝕜) ^ (N - j) * (-1 : 𝕜) ^ N = (-1 : 𝕜) ^ j := by
        rw [← pow_add, show N - j + N = 2 * (N - j) + j by omega, pow_add, pow_mul]
        norm_num
      calc ((-1 : 𝕜) ^ (N - j) * (Nat.choose N j : 𝕜)) * ((-1 : 𝕜) ^ N * Parity.koszulSign 𝕜 p q)
          = ((-1 : 𝕜) ^ (N - j) * (-1 : 𝕜) ^ N) * ((Nat.choose N j : 𝕜) * Parity.koszulSign 𝕜 p q) := by ring
        _ = (-1 : 𝕜) ^ j * ((Nat.choose N j : 𝕜) * Parity.koszulSign 𝕜 p q) := by rw [hpow]
        _ = ((-1 : 𝕜) ^ j * (Nat.choose N j : 𝕜)) * Parity.koszulSign 𝕜 p q := by ring
    rw [hsign]
    rw [show n + (N : ℤ) - ((N - j : ℕ) : ℤ) = n + (j : ℤ) by omega,
      show m + ((N - j : ℕ) : ℤ) = m + (N : ℤ) - (j : ℤ) by omega]
  rw [hrev, ← Finset.sum_sub_distrib] at h
  simp only [← smul_sub] at h
  exact h.symm

end BasicLemmas

end VertexSuperAlgebra

end W1Infinity.VOA
