module

public import VertexAlgebraTools.Modules.Definition
public import VertexAlgebraTools.FreeBosons.CurrentEnergy
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Modules shifted by a current

Let `h` be a current in an even vertex algebra `V`. Assume that the zero mode of `h` vanishes on `V` and that the
positive modes of `h` are locally nilpotent on `V`. Put (`shiftCoeff`)

`Δ(z) = exp(∑_{n ≥ 1} ((-1)^{n+1}/n) h₍ₙ₎ z⁻ⁿ) = ∑_k Δ_k z⁻ᵏ`.

For every module `M` over `V` the fields `Y'(a, z) = Y(Δ(z)a, z)` define a second module structure on the space `M`
(`VertexModule.shift`). Its modes are

`a₍ₙ₎' = ∑_k (Δ_k a)₍ₙ₋ₖ₎`.

If `h₍₁₎a = c|0⟩` and `h₍ₖ₎a = 0` for `k ≥ 2`, then `a₍ₙ₎' = a₍ₙ₎ + c δ_{n,0}` (`VertexModule.shift_act_of_linear`). For
example, the shift by the multiple `ph` of a current `h` of level `κ` adds `pκ` to the zero mode of `h`
(`VertexModule.shift_smul_act_self`). This gives modules with momentum.

The proof has three steps.

1. The differential equation of the exponential is the recursion `k Δ_k = ∑_{i+j=k} (-1)^{i+1} Δ_j h₍ᵢ₎`
   (`ModuleShift.smul_shiftCoeff`). It implies that for a given vector `a` only finitely many `Δ_k a` are nonzero.
2. Li's identity `Δ(w) Y(a, x) = Y(Δ(w + x)a, x) Δ(w)` says in components that `Δ_k(a₍ₙ₎b)` is the sum of
   `C(-r, q) (Δ_r a)₍ₙ₊q₎(Δ_p b)` over `p + r + q = k` (`ModuleShift.shiftCoeff_prod`). Both sides satisfy the same
   recursion in `k`.
3. By Li's identity and Vandermonde's identity `∑_{j+q=i} C(m, j) C(-r, q) = C(m-r, i)`, the Borcherds identity of the
   shifted module for `a`, `b` and the integers `(m, n, k)` is the sum over `r` and `p` of the Borcherds identities of
   `M` for `Δ_r a`, `Δ_p b` and `(m - r, n - p, k)` (`ModuleShift.shift_borcherds`).

*Sources.* The shifted module and the identity in step 2 are due to H. Li: *Local systems of twisted vertex operators,
vertex operator superalgebras and twisted modules*, arXiv:q-alg/9504022v1, Proposition 5.4, and *The physics
superselection principle in vertex operator algebra theory*, J. Algebra 196 (1997), 436–457,
arXiv:q-alg/9504026v1, (2.10), (2.24) and Proposition 2.14. There `V` has a conformal vector, and `h₍₀₎` is semisimple
and can be different from zero.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra
open Finset (range)
open Finset.HasAntidiagonal (antidiagonal mem_antidiagonal)
open PowerSeries (X coeff mk)
open scoped PowerSeries

namespace ModuleShift

/-! ### Sums over antidiagonals and finite sums -/

section Sums

variable {G : Type*} [AddCommMonoid G]

/-- The sums over `i + (j + k) = n` and over `(i + j) + k = n` agree. -/
theorem sum_antidiagonal_assoc (n : ℕ) (f : ℕ → ℕ → ℕ → G) :
    ∑ x ∈ antidiagonal n, ∑ y ∈ antidiagonal x.2, f x.1 y.1 y.2 =
      ∑ x ∈ antidiagonal n, ∑ y ∈ antidiagonal x.1, f y.1 y.2 x.2 := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x => ⟨(x.1.1 + x.2.1, x.2.2), (x.1.1, x.2.1)⟩)
    (fun x => ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨i, m⟩, ⟨j, k⟩⟩ hx
    simp only [Finset.mem_sigma, mem_antidiagonal, and_true] at hx ⊢
    omega
  · rintro ⟨⟨m, k⟩, ⟨i, j⟩⟩ hx
    simp only [Finset.mem_sigma, mem_antidiagonal, and_true] at hx ⊢
    omega
  · rintro ⟨⟨i, m⟩, ⟨j, k⟩⟩ hx
    simp only [Finset.mem_sigma, mem_antidiagonal] at hx ⊢
    obtain ⟨-, rfl⟩ := hx
    rfl
  · rintro ⟨⟨m, k⟩, ⟨i, j⟩⟩ hx
    simp only [Finset.mem_sigma, mem_antidiagonal] at hx ⊢
    obtain ⟨-, rfl⟩ := hx
    rfl
  · rintro ⟨⟨i, m⟩, ⟨j, k⟩⟩ _
    rfl

/-- The sums over `i + (j + k) = n` and over `j + (i + k) = n` agree. -/
theorem sum_antidiagonal_left_comm (n : ℕ) (f : ℕ → ℕ → ℕ → G) :
    ∑ x ∈ antidiagonal n, ∑ y ∈ antidiagonal x.2, f x.1 y.1 y.2 =
      ∑ x ∈ antidiagonal n, ∑ y ∈ antidiagonal x.2, f y.1 x.1 y.2 := by
  rw [sum_antidiagonal_assoc, sum_antidiagonal_assoc n fun i j k => f j i k]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact (Finset.Nat.sum_antidiagonal_swap (n := x.1) (f := fun y => f y.1 y.2 x.2)).symm

/-- The sums over `(i + j) + (k + l) = n` and over `(i + k) + (j + l) = n` agree. -/
theorem sum_antidiagonal_medial (n : ℕ) (f : ℕ → ℕ → ℕ → ℕ → G) :
    ∑ x ∈ antidiagonal n, ∑ y ∈ antidiagonal x.1, ∑ z ∈ antidiagonal x.2, f y.1 y.2 z.1 z.2 =
      ∑ x ∈ antidiagonal n, ∑ y ∈ antidiagonal x.1, ∑ z ∈ antidiagonal x.2, f y.1 z.1 y.2 z.2 := by
  rw [← sum_antidiagonal_assoc n fun i j m => ∑ z ∈ antidiagonal m, f i j z.1 z.2,
    ← sum_antidiagonal_assoc n fun i j m => ∑ z ∈ antidiagonal m, f i z.1 j z.2]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact sum_antidiagonal_left_comm x.2 (f x.1)

/-- A family on `ℕ × ℕ` with finite support can be summed along the antidiagonals. -/
theorem finiteSum_antidiagonal {g : ℕ → ℕ → G} (hg : ∃ N, ∀ i j, N ≤ i + j → g i j = 0) :
    finiteSum (fun k => ∑ x ∈ antidiagonal k, g x.1 x.2) = finiteSum fun i => finiteSum fun j => g i j := by
  obtain ⟨N, hN⟩ := hg
  have h1 : ∀ i, finiteSum (fun j => g i j) = ∑ j ∈ range N, g i j := fun i =>
    finiteSum_eq_sum_range fun j hj => hN _ _ (by omega)
  rw [finiteSum_eq_sum_range (N := N) fun k hk => Finset.sum_eq_zero fun x hx =>
      hN _ _ (by rw [mem_antidiagonal.mp hx]; exact hk),
    finiteSum_eq_sum_range (N := N) fun i hi => finiteSum_eq_zero fun j => hN _ _ (by omega)]
  simp only [h1, Finset.Nat.sum_antidiagonal_eq_sum_range_succ g]
  exact (sum_range_sum_range_eq_sum_diag g hN le_rfl le_rfl).symm

end Sums

/-! ### Binomial coefficients -/

section Binomials

variable {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]

/-- `(r + q) C(-r, q) = r C(-r-1, q)`. -/
theorem add_mul_genChoose (r q : ℕ) :
    ((r + q : ℕ) : R) * genChoose (-(r : R)) q = (r : R) * genChoose (-(r : R) - 1) q := by
  rcases q with _ | q
  · rw [genChoose_zero_right, genChoose_zero_right, add_zero]
  · have h1 := genChoose_mul_choose (𝕜 := R) (-(r : R)) 1 q
    rw [Nat.add_comm 1 q, Nat.choose_one_right, genChoose_one_right, Nat.cast_one] at h1
    have h2 := genChoose_succ_succ (𝕜 := R) (-(r : R) - 1) q
    rw [sub_add_cancel] at h2
    rw [Nat.cast_add]
    linear_combination h1 - (r : R) * h2

/-- `(-1)ᵗ C(s+t, s) = C(-s-1, t)`. -/
theorem neg_one_pow_mul_choose (s t : ℕ) :
    (-1 : R) ^ t * (Nat.choose (s + t) s : R) = genChoose (-(s : R) - 1) t := by
  have h1 := genChoose_neg (𝕜 := R) (-(s : R) - 1) t
  have h2 : (t : R) - (-(s : R) - 1) - 1 = ((s + t : ℕ) : R) := by push_cast; ring
  rw [h2, genChoose_natCast, ← Nat.choose_symm_add] at h1
  rw [← h1, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- `∑_{t+q=n} (-1)ᵗ C(s+t, s) C(-r, q) = C(-(s+r)-1, n)`. -/
theorem sum_choose_mul_genChoose (s r n : ℕ) :
    ∑ x ∈ antidiagonal n, (-1 : R) ^ x.1 * (Nat.choose (s + x.1) s : R) * genChoose (-(r : R)) x.2 =
      genChoose (-((s + r : ℕ) : R) - 1) n := by
  have h1 : -((s + r : ℕ) : R) - 1 = (-(s : R) - 1) + -(r : R) := by push_cast; ring
  rw [h1, ← genChoose_add, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    fun t q => genChoose (-(s : R) - 1) t * genChoose (-(r : R)) q]
  exact Finset.sum_congr rfl fun x _ => by rw [neg_one_pow_mul_choose]

/-- Vandermonde's identity: `∑_{i,j} C(x, i) C(y, j) g(i + j) = ∑_k C(x + y, k) g(k)`. -/
theorem finiteSum_vandermonde (x y : R) {g : ℕ → M} (hg : ∃ N, ∀ j, N ≤ j → g j = 0) :
    finiteSum (fun i => finiteSum fun j => (genChoose x i * genChoose y j) • g (i + j)) =
      finiteSum fun k => genChoose (x + y) k • g k := by
  obtain ⟨N, hN⟩ := hg
  have h1 : ∀ i, finiteSum (fun j => (genChoose x i * genChoose y j) • g (i + j)) =
      ∑ j ∈ range N, (genChoose x i * genChoose y j) • g (i + j) := fun i =>
    finiteSum_eq_sum_range fun j hj => by rw [hN _ (by omega), smul_zero]
  rw [finiteSum_eq_sum_range (N := N) fun i hi => finiteSum_eq_zero fun j => by rw [hN _ (by omega), smul_zero],
    finiteSum_eq_sum_range (N := N) fun k hk => by rw [hN k hk, smul_zero]]
  simp only [h1]
  exact sum_range_vandermonde x y g hN le_rfl le_rfl

end Binomials

/-! ### The exponential of a power series with commuting coefficients -/

section Exponential

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- If `F` has no constant term, then `Fˡ = O(Xˡ)`. -/
theorem coeff_pow_eq_zero {F : A⟦X⟧} (h0 : coeff 0 F = 0) {k l : ℕ} (hkl : k < l) : coeff k (F ^ l) = 0 := by
  induction l generalizing k with
  | zero => exact absurd hkl (Nat.not_lt_zero k)
  | succ l ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have h1 := mem_antidiagonal.mp hx
    by_cases h2 : x.1 < l
    · rw [ih h2, zero_mul]
    · have h3 : x.2 = 0 := by omega
      rw [h3, h0, mul_zero]

/-- The coefficients of `X d/dX F^{l+1} = (l+1) Fˡ (X d/dX F)`, for a series `F` with commuting coefficients. -/
theorem smul_coeff_pow_succ {F : A⟦X⟧} (hF : ∀ i j, coeff i F * coeff j F = coeff j F * coeff i F) (l k : ℕ) :
    (k : R) • coeff k (F ^ (l + 1)) =
      ((l + 1 : ℕ) : R) • ∑ x ∈ antidiagonal k, coeff x.2 (F ^ l) * ((x.1 : R) • coeff x.1 F) := by
  -- the derivation `X d/dX`
  let θ : A⟦X⟧ → A⟦X⟧ := fun G => mk fun k => (k : R) • coeff k G
  have hθ : ∀ (G : A⟦X⟧) (k : ℕ), coeff k (θ G) = (k : R) • coeff k G := fun G k => PowerSeries.coeff_mk _ _
  have hmul : ∀ G H : A⟦X⟧, θ (G * H) = θ G * H + G * θ H := fun G H => by
    ext k
    rw [hθ, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hθ, hθ, ← mem_antidiagonal.mp hx, Nat.cast_add, add_smul, smul_mul_assoc, mul_smul_comm]
  have hcomm : θ F * F = F * θ F := by
    ext k
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Prod.fst_swap, Prod.snd_swap, hθ, smul_mul_assoc, mul_smul_comm, hF]
  have hpow : ∀ l : ℕ, θ (F ^ (l + 1)) = ((l + 1 : ℕ) : R) • (F ^ l * θ F) := fun l => by
    induction l with
    | zero => rw [zero_add, pow_one, pow_zero, one_mul, Nat.cast_one, one_smul]
    | succ l ih =>
      rw [pow_succ F (l + 1), hmul, ih, smul_mul_assoc, mul_assoc, hcomm, ← mul_assoc, ← pow_succ,
        Nat.cast_succ (l + 1), add_smul, one_smul]
  have h1 := congrArg (coeff k) (hpow l)
  rw [hθ, PowerSeries.coeff_smul, PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap] at h1
  simpa only [Prod.fst_swap, Prod.snd_swap, hθ] using h1

variable [Algebra ℚ R]

variable (R) in
/-- The coefficient of `Xᵏ` in `exp F = ∑_l Fˡ/l!`, for a power series `F` without constant term over an associative
algebra. Only the terms with `l ≤ k` contribute (`expCoeff_eq_sum`). -/
def expCoeff (F : A⟦X⟧) (k : ℕ) : A := ∑ l ∈ range (k + 1), invFact R l • coeff k (F ^ l)

/-- The coefficient of `X⁰` is one. -/
theorem expCoeff_zero (F : A⟦X⟧) : expCoeff R F 0 = 1 := by
  rw [expCoeff, zero_add, Finset.sum_range_one, pow_zero, invFact_zero, one_smul, PowerSeries.coeff_zero_one]

/-- The coefficient of `Xᵏ` in `exp F` does not depend on the bound `N > k` for the exponents. -/
theorem expCoeff_eq_sum {F : A⟦X⟧} (h0 : coeff 0 F = 0) {k N : ℕ} (hN : k < N) :
    expCoeff R F k = ∑ l ∈ range N, invFact R l • coeff k (F ^ l) :=
  Finset.sum_subset (Finset.range_mono hN) fun l _ hl => by
    rw [coeff_pow_eq_zero h0 (by rw [Finset.mem_range] at hl; omega), smul_zero]

/-- The differential equation of the exponential: the coefficients `E_k` of `exp F` satisfy
`k E_k = ∑_{i+j=k} E_j (i F_i)`. -/
theorem smul_expCoeff {F : A⟦X⟧} (h0 : coeff 0 F = 0)
    (hF : ∀ i j, coeff i F * coeff j F = coeff j F * coeff i F) (k : ℕ) :
    (k : R) • expCoeff R F k = ∑ x ∈ antidiagonal k, expCoeff R F x.2 * ((x.1 : R) • coeff x.1 F) := by
  have h1 : (k : R) • coeff k (1 : A⟦X⟧) = 0 := by
    rw [PowerSeries.coeff_one]
    split_ifs with hk
    · rw [hk, Nat.cast_zero, zero_smul]
    · rw [smul_zero]
  have h2 : ∀ l ∈ range k, (k : R) • invFact R (l + 1) • coeff k (F ^ (l + 1)) =
      ∑ x ∈ antidiagonal k, (invFact R l • coeff x.2 (F ^ l)) * ((x.1 : R) • coeff x.1 F) := fun l _ => by
    rw [smul_comm, smul_coeff_pow_succ hF, smul_smul, mul_comm, invFact_succ_mul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun x _ => (smul_mul_assoc _ _ _).symm
  rw [expCoeff, Finset.sum_range_succ', smul_add, pow_zero, invFact_zero, one_smul, h1, add_zero, Finset.smul_sum,
    Finset.sum_congr rfl h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h3 := mem_antidiagonal.mp hx
  rcases Nat.eq_zero_or_pos x.1 with h4 | h4
  · rw [h4, Nat.cast_zero, zero_smul, mul_zero]
    exact Finset.sum_eq_zero fun l _ => mul_zero _
  · rw [← Finset.sum_mul, expCoeff_eq_sum h0 (N := k) (by omega)]

end Exponential

end ModuleShift

/-! ### The coefficients of the operator `Δ` -/

section Coefficients

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]

/-- The power series `∑_{n ≥ 1} ((-1)^{n+1}/n) h₍ₙ₎ Xⁿ` of operators on `V`, where `X = z⁻¹`. -/
def shiftExponent (h : V) : (Module.End R V)⟦X⟧ :=
  X * mk fun n : ℕ => ((-1 : R) ^ n * ratInv R (n + 1)) • prod (𝕜 := R) ((n : ℤ) + 1) h

/-- The operator `Δ_k` on `V`: the coefficient of `z⁻ᵏ` in `exp(∑_{n ≥ 1} ((-1)^{n+1}/n) h₍ₙ₎ z⁻ⁿ)`. -/
def shiftCoeff (h : V) (k : ℕ) : Module.End R V := ModuleShift.expCoeff R (shiftExponent (R := R) h) k

namespace ModuleShift

/-- The exponent of `Δ(z)` has no constant term. -/
theorem coeff_zero_shiftExponent (h : V) : coeff 0 (shiftExponent (R := R) h) = 0 :=
  PowerSeries.coeff_zero_X_mul _

/-- The coefficients of the exponent of `Δ(z)`. -/
theorem coeff_succ_shiftExponent (h : V) (n : ℕ) : coeff (n + 1) (shiftExponent (R := R) h) =
    ((-1 : R) ^ n * ratInv R (n + 1)) • prod (𝕜 := R) ((n : ℤ) + 1) h := by
  rw [shiftExponent, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]

/-- `Δ_0 = 1`. -/
theorem shiftCoeff_zero (h : V) : shiftCoeff (R := R) h 0 = 1 := expCoeff_zero _

variable {h : V} {κ : R} (hh : IsCurrent (R := R) h κ)

include hh

/-- The positive modes of a current commute. -/
theorem coeff_shiftExponent_comm (i j : ℕ) : coeff i (shiftExponent (R := R) h) * coeff j (shiftExponent h) =
    coeff j (shiftExponent h) * coeff i (shiftExponent h) := by
  rcases i with _ | i
  · rw [coeff_zero_shiftExponent, zero_mul, mul_zero]
  rcases j with _ | j
  · rw [coeff_zero_shiftExponent, zero_mul, mul_zero]
  have h1 : prod (𝕜 := R) ((i : ℤ) + 1) h * prod (𝕜 := R) ((j : ℤ) + 1) h =
      prod (𝕜 := R) ((j : ℤ) + 1) h * prod (𝕜 := R) ((i : ℤ) + 1) h :=
    LinearMap.ext fun x => hh.comm_ne (m := i + 1) (n := (j : ℤ) + 1) (by omega) x
  rw [coeff_succ_shiftExponent, coeff_succ_shiftExponent, smul_mul_smul_comm, smul_mul_smul_comm, h1, mul_comm]

variable (h0 : ∀ x : V, prod (𝕜 := R) 0 h x = 0)

include h0

/-- **The recursion for the coefficients of `Δ`**: `k Δ_k x = ∑_{i+j=k} (-1)^{i+1} Δ_j(h₍ᵢ₎x)`. -/
theorem smul_shiftCoeff (k : ℕ) (x : V) : (k : R) • shiftCoeff (R := R) h k x =
    ∑ y ∈ antidiagonal k, (-1 : R) ^ (y.1 + 1) • shiftCoeff (R := R) h y.2 (prod (𝕜 := R) (y.1 : ℤ) h x) := by
  have h1 := LinearMap.congr_fun (smul_expCoeff (R := R) (coeff_zero_shiftExponent h)
    (coeff_shiftExponent_comm hh) k) x
  rw [LinearMap.smul_apply, LinearMap.sum_apply] at h1
  refine h1.trans (Finset.sum_congr rfl fun y _ => ?_)
  obtain ⟨i, j⟩ := y
  change shiftCoeff (R := R) h j (((i : R) • coeff i (shiftExponent (R := R) h)) x) = _
  rcases i with _ | i
  · rw [Nat.cast_zero, zero_smul, LinearMap.zero_apply, map_zero, Nat.cast_zero, h0, map_zero, smul_zero]
  · have h2 : ((i + 1 : ℕ) : R) * ((-1 : R) ^ i * ratInv R (i + 1)) = (-1 : R) ^ (i + 1 + 1) := by
      linear_combination (-1 : R) ^ i * mul_ratInv R (Nat.succ_pos i)
    rw [coeff_succ_shiftExponent, smul_smul, h2, LinearMap.smul_apply, map_smul]
    rfl

/-- If all products of `N` positive modes of `h` annihilate `x`, then `Δ_k x = 0` for large `k`. -/
theorem exists_shiftCoeff_eq_zero {N : ℕ} {x : V} (hx : IsKilledByModes R h N x) :
    ∃ K, ∀ k, K ≤ k → shiftCoeff (R := R) h k x = 0 := by
  induction N generalizing x with
  | zero => exact ⟨0, fun k _ => by rw [hx.eq_zero, map_zero]⟩
  | succ N ih =>
    choose K hK using fun i => ih (hx.step i)
    obtain ⟨I, hI⟩ := truncation (𝕜 := R) h x
    refine ⟨I + (range I).sup K + 1, fun k hk => ?_⟩
    refine (isUnit_natCast_of_pos (R := R) (n := k) (by omega)).smul_eq_zero.mp ?_
    rw [smul_shiftCoeff hh h0]
    refine Finset.sum_eq_zero fun y hy => ?_
    have h1 := mem_antidiagonal.mp hy
    obtain ⟨i, j⟩ := y
    rcases i with _ | i
    · rw [Nat.cast_zero, h0, map_zero, smul_zero]
    by_cases h2 : I ≤ i + 1
    · rw [hI _ (by exact_mod_cast h2), map_zero, smul_zero]
    · have h3 : K i ≤ (range I).sup K := Finset.le_sup (Finset.mem_range.mpr (by omega))
      have h4 := hK i j (by simp only at h1; omega)
      rw [Nat.cast_succ, h4, smul_zero]

/-- For a given vector `x` only finitely many `Δ_k x` are nonzero. -/
theorem exists_shiftCoeff (hnil : ∀ x : V, ∃ N, IsKilledByModes R h N x) (x : V) :
    ∃ K, ∀ k, K ≤ k → shiftCoeff (R := R) h k x = 0 := by
  obtain ⟨N, hN⟩ := hnil x
  exact exists_shiftCoeff_eq_zero hh h0 hN

/-- In the sum `∑_k (Δ_k a)₍ₙ₋ₖ₎v` over a module only finitely many terms are not zero. -/
theorem exists_act_shiftCoeff {M : Type*} [AddCommGroup M] [Module R M] [VertexModule R V M]
    (hnil : ∀ x : V, ∃ N, IsKilledByModes R h N x) (a : V) (n : ℤ) (v : M) :
    ∃ N, ∀ k : ℕ, N ≤ k → VertexModule.act (R := R) (n - k) (shiftCoeff (R := R) h k a) v = 0 := by
  obtain ⟨A, hA⟩ := exists_shiftCoeff hh h0 hnil a
  exact ⟨A, fun k hk => by rw [hA k hk, map_zero, LinearMap.zero_apply]⟩

/-- `Δ(z)|0⟩ = |0⟩`. -/
theorem shiftCoeff_vac {k : ℕ} (hk : k ≠ 0) : shiftCoeff (R := R) h k (vac (𝕜 := R)) = 0 := by
  refine (isUnit_natCast_of_pos (R := R) (n := k) (by omega)).smul_eq_zero.mp ?_
  rw [smul_shiftCoeff hh h0]
  exact Finset.sum_eq_zero fun y _ => by rw [prod_vac_nonneg _ _ (Int.natCast_nonneg _), map_zero, smul_zero]

/-- `Δ_1 = h₍₁₎`. -/
theorem shiftCoeff_one (x : V) : shiftCoeff (R := R) h 1 x = prod (𝕜 := R) 1 h x := by
  have h1 := smul_shiftCoeff hh h0 1 x
  rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, Nat.cast_one, one_smul,
    Nat.cast_zero, h0, map_zero, smul_zero, zero_add, shiftCoeff_zero] at h1
  rw [h1]
  norm_num

/-- If `h₍₁₎a` is a multiple of the vacuum and `h₍ₖ₎a = 0` for `k ≥ 2`, then `Δ_k a = 0` for `k ≥ 2`. -/
theorem shiftCoeff_of_linear {a : V} {c : R} (h1 : prod (𝕜 := R) 1 h a = c • vac (𝕜 := R))
    (h2 : ∀ k : ℕ, 2 ≤ k → prod (𝕜 := R) (k : ℤ) h a = 0) {k : ℕ} (hk : 2 ≤ k) : shiftCoeff (R := R) h k a = 0 := by
  refine (isUnit_natCast_of_pos (R := R) (n := k) (by omega)).smul_eq_zero.mp ?_
  rw [smul_shiftCoeff hh h0]
  refine Finset.sum_eq_zero fun y hy => ?_
  have h3 := mem_antidiagonal.mp hy
  obtain ⟨i, j⟩ := y
  rcases i with _ | _ | i
  · rw [Nat.cast_zero, h0, map_zero, smul_zero]
  · rw [zero_add, Nat.cast_one, h1, map_smul, shiftCoeff_vac hh h0 (by simp only at h3; omega), smul_zero, smul_zero]
  · rw [h2 _ (by omega), map_zero, smul_zero]

end ModuleShift

end Coefficients

/-! ### Li's identity -/

namespace ModuleShift

section Conjugation

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]

/-- The commutator formula for the modes of `h`, as a sum over an antidiagonal. -/
theorem mode_prod (h a b : V) (i : ℕ) (n : ℤ) :
    prod (𝕜 := R) (i : ℤ) h (prod (𝕜 := R) n a b) = prod (𝕜 := R) n a (prod (𝕜 := R) (i : ℤ) h b) +
      ∑ z ∈ antidiagonal i, (Nat.choose i z.1 : R) •
        prod (𝕜 := R) (n + z.2) (prod (𝕜 := R) (z.1 : ℤ) h a) b := by
  rw [comm_formula_nat, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have h1 : (i : ℤ) + n - j = n + ((i - j : ℕ) : ℤ) := by
    have := Finset.mem_range.mp hj
    omega
  rw [h1]

/-- The coefficient of `w⁻ᵐ x⁻ⁿ⁻¹` in `Y(Δ(w + x)a, x)`, where the powers of `w + x` are expanded in non-negative powers
of `x`. It is the sum of `C(-r, q) (Δ_r a)₍ₙ₊q₎` over `r + q = m`. -/
def twistedMode (h : V) (n : ℤ) (a : V) (m : ℕ) : Module.End R V :=
  ∑ x ∈ antidiagonal m, genChoose (-(x.1 : R)) x.2 • prod (𝕜 := R) (n + x.2) (shiftCoeff (R := R) h x.1 a)

/-- The coefficient of `w⁰` in `Y(Δ(w + x)a, x)` is `a₍ₙ₎`. -/
theorem twistedMode_zero (h : V) (n : ℤ) (a : V) : twistedMode (R := R) h n a 0 = prod (𝕜 := R) n a := by
  rw [twistedMode, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, genChoose_zero_right, one_smul,
    shiftCoeff_zero, Nat.cast_zero, add_zero]
  rfl

/-- The coefficients vanish for `a = 0`. -/
theorem twistedMode_zero_right (h : V) (n : ℤ) (m : ℕ) : twistedMode (R := R) h n 0 m = 0 :=
  Finset.sum_eq_zero fun x _ => by rw [map_zero, map_zero, smul_zero]

variable {h : V} {κ : R} (hh : IsCurrent (R := R) h κ) (h0 : ∀ x : V, prod (𝕜 := R) 0 h x = 0)

include hh h0

/-- The recursion for the coefficients of `Y(Δ(w + x)a, x)`. By the commutator formula the coefficients of
`Δ(w) Y(a, x) Δ(w)⁻¹` satisfy the same recursion. -/
theorem smul_twistedMode (n : ℤ) (a : V) (m : ℕ) : (m : R) • twistedMode (R := R) h n a m =
    ∑ y ∈ antidiagonal m, (-1 : R) ^ (y.1 + 1) • ∑ z ∈ antidiagonal y.1, (Nat.choose y.1 z.1 : R) •
      twistedMode (R := R) h (n + z.2) (prod (𝕜 := R) (z.1 : ℤ) h a) y.2 := by
  -- the terms of the right-hand side, with `y.1 = s + t` and `y.2 = r + q`
  let f : ℕ → ℕ → ℕ → ℕ → Module.End R V := fun s t r q =>
    ((-1 : R) ^ (s + 1) * ((-1 : R) ^ t * (Nat.choose (s + t) s : R) * genChoose (-(r : R)) q)) •
      prod (𝕜 := R) (n + (t + q : ℕ)) (shiftCoeff (R := R) h r (prod (𝕜 := R) (s : ℤ) h a))
  have h1 : ∑ y ∈ antidiagonal m, (-1 : R) ^ (y.1 + 1) • ∑ z ∈ antidiagonal y.1, (Nat.choose y.1 z.1 : R) •
      twistedMode (R := R) h (n + z.2) (prod (𝕜 := R) (z.1 : ℤ) h a) y.2 =
        ∑ y ∈ antidiagonal m, ∑ z ∈ antidiagonal y.1, ∑ w ∈ antidiagonal y.2, f z.1 z.2 w.1 w.2 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [twistedMode, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have h2 : n + z.2 + w.2 = n + ((z.2 + w.2 : ℕ) : ℤ) := by push_cast; ring
    simp only [f]
    rw [smul_smul, smul_smul, h2, ← mem_antidiagonal.mp hz]
    congr 1
    ring
  -- sum over `s + r` and `t + q` instead
  rw [h1, sum_antidiagonal_medial, twistedMode, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  have h3 : ∀ z ∈ antidiagonal y.1, ∑ w ∈ antidiagonal y.2, f z.1 w.1 z.2 w.2 =
      genChoose (-(y.1 : R) - 1) y.2 • prod (𝕜 := R) (n + y.2)
        ((-1 : R) ^ (z.1 + 1) • shiftCoeff (R := R) h z.2 (prod (𝕜 := R) (z.1 : ℤ) h a)) := fun z hz => by
    have h4 : ∀ w ∈ antidiagonal y.2, f z.1 w.1 z.2 w.2 =
        ((-1 : R) ^ (z.1 + 1) * ((-1 : R) ^ w.1 * (Nat.choose (z.1 + w.1) z.1 : R) * genChoose (-(z.2 : R)) w.2)) •
          prod (𝕜 := R) (n + y.2) (shiftCoeff (R := R) h z.2 (prod (𝕜 := R) (z.1 : ℤ) h a)) := fun w hw => by
      simp only [f]
      rw [mem_antidiagonal.mp hw]
    rw [Finset.sum_congr rfl h4, ← Finset.sum_smul, ← Finset.mul_sum, sum_choose_mul_genChoose,
      mem_antidiagonal.mp hz, map_smul, smul_smul, mul_comm]
  rw [Finset.sum_congr rfl h3, ← Finset.smul_sum, ← map_sum, ← smul_shiftCoeff hh h0, map_smul, smul_smul, smul_smul,
    ← mem_antidiagonal.mp hy, add_mul_genChoose, mul_comm]

/-- **Li's identity** `Δ(w) Y(a, x)b = Y(Δ(w + x)a, x) Δ(w)b` in components:
`Δ_k(a₍ₙ₎b) = ∑_{p+r+q=k} C(-r, q) (Δ_r a)₍ₙ₊q₎(Δ_p b)`. -/
theorem shiftCoeff_prod (k : ℕ) (n : ℤ) (a b : V) : shiftCoeff (R := R) h k (prod (𝕜 := R) n a b) =
    ∑ y ∈ antidiagonal k, twistedMode (R := R) h n a y.2 (shiftCoeff (R := R) h y.1 b) := by
  induction k using Nat.strong_induction_on generalizing n a b with
  | _ k ih =>
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, twistedMode_zero, shiftCoeff_zero]
    rfl
  refine (isUnit_natCast_of_pos (R := R) hk).smul_left_cancel.mp ?_
  -- the two kinds of terms that come from the commutator formula for `h₍ᵢ₎(a₍ₙ₎b)`
  let F : ℕ → ℕ → ℕ → V := fun i p m => twistedMode (R := R) h n a m
    ((-1 : R) ^ (i + 1) • shiftCoeff (R := R) h p (prod (𝕜 := R) (i : ℤ) h b))
  let F' : ℕ → ℕ → ℕ → V := fun i p m => ((-1 : R) ^ (i + 1) • ∑ z ∈ antidiagonal i, (Nat.choose i z.1 : R) •
    twistedMode (R := R) h (n + z.2) (prod (𝕜 := R) (z.1 : ℤ) h a) m) (shiftCoeff (R := R) h p b)
  have h1 : ∀ y ∈ antidiagonal k, (-1 : R) ^ (y.1 + 1) •
      shiftCoeff (R := R) h y.2 (prod (𝕜 := R) (y.1 : ℤ) h (prod (𝕜 := R) n a b)) =
        ∑ u ∈ antidiagonal y.2, F y.1 u.1 u.2 + ∑ u ∈ antidiagonal y.2, F' y.1 u.1 u.2 := by
    rintro ⟨i, j⟩ hy
    have h2 := mem_antidiagonal.mp hy
    simp only [F, F']
    rcases i with _ | i
    · simp only [Nat.cast_zero, h0, map_zero, smul_zero, Finset.sum_const_zero, zero_add,
        Finset.Nat.antidiagonal_zero, Finset.sum_singleton, twistedMode_zero_right, LinearMap.zero_apply]
    · have h3 : j < k := by simp only at h2; omega
      rw [mode_prod, map_add, map_sum, ih j h3, smul_add, Finset.smul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun u _ => (map_smul _ _ _).symm
      · simp only [map_smul, ih j h3, Finset.smul_sum, LinearMap.smul_apply, LinearMap.sum_apply]
        exact Finset.sum_comm
  rw [smul_shiftCoeff hh h0, Finset.sum_congr rfl h1, Finset.sum_add_distrib, sum_antidiagonal_assoc k F,
    sum_antidiagonal_left_comm k F', ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  simp only [F, F']
  rw [← map_sum, ← smul_shiftCoeff hh h0, ← LinearMap.sum_apply, ← smul_twistedMode hh h0, map_smul,
    LinearMap.smul_apply, ← add_smul, ← mem_antidiagonal.mp hy, Nat.cast_add]

end Conjugation

/-! ### The Borcherds identity of the shifted module -/

section Borcherds

variable {R V M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]
  [AddCommGroup M] [Module R M] [VertexModule R V M] {h : V} {κ : R} (hh : IsCurrent (R := R) h κ)
  (h0 : ∀ x : V, prod (𝕜 := R) 0 h x = 0)

include hh h0

/-- The modes of `a₍ₙ₎b` in the shifted module, by Li's identity. -/
theorem finiteSum_act_shiftCoeff_prod {a b : V} {A B : ℕ} (hA : ∀ r, A ≤ r → shiftCoeff (R := R) h r a = 0)
    (hB : ∀ p, B ≤ p → shiftCoeff (R := R) h p b = 0) (l n : ℤ) (v : M) :
    finiteSum (fun k => VertexModule.act (R := R) (l - k) (shiftCoeff (R := R) h k (prod (𝕜 := R) n a b)) v) =
      ∑ x ∈ range A ×ˢ range B, finiteSum fun q => genChoose (-(x.1 : R)) q •
        VertexModule.act (R := R) (l - x.1 - x.2 - q)
          (prod (𝕜 := R) (n + q) (shiftCoeff (R := R) h x.1 a) (shiftCoeff (R := R) h x.2 b)) v := by
  let t : ℕ → ℕ → ℕ → M := fun r p q => genChoose (-(r : R)) q • VertexModule.act (R := R) (l - r - p - q)
    (prod (𝕜 := R) (n + q) (shiftCoeff (R := R) h r a) (shiftCoeff (R := R) h p b)) v
  have h1 : ∀ k : ℕ, VertexModule.act (R := R) (l - k) (shiftCoeff (R := R) h k (prod (𝕜 := R) n a b)) v =
      ∑ y ∈ antidiagonal k, ∑ x ∈ antidiagonal y.2, t x.1 y.1 x.2 := fun k => by
    rw [shiftCoeff_prod hh h0, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [twistedMode, LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun x hx => ?_
    have h2 := mem_antidiagonal.mp hy
    have h3 := mem_antidiagonal.mp hx
    have h4 : l - k = l - x.1 - y.1 - x.2 := by omega
    rw [LinearMap.smul_apply, map_smul, LinearMap.smul_apply, h4]
  -- the family `t` has finite support
  have ht : ∃ N, ∀ r p q, N ≤ r + p + q → t r p q = 0 := by
    choose Q hQ using fun r p => truncation_nat (𝕜 := R) (shiftCoeff (R := R) h r a) (shiftCoeff (R := R) h p b) n
    refine ⟨A + B + (range A).sup fun r => (range B).sup (Q r), fun r p q hN => ?_⟩
    simp only [t]
    rcases Nat.lt_or_ge r A with hr | hr
    · rcases Nat.lt_or_ge p B with hp | hp
      · have h2 : Q r p ≤ (range B).sup (Q r) := Finset.le_sup (Finset.mem_range.mpr hp)
        have h3 : (range B).sup (Q r) ≤ (range A).sup fun r => (range B).sup (Q r) :=
          Finset.le_sup (f := fun r => (range B).sup (Q r)) (Finset.mem_range.mpr hr)
        rw [hQ r p q (by omega), map_zero, LinearMap.zero_apply, smul_zero]
      · rw [hB p hp, map_zero, map_zero, LinearMap.zero_apply, smul_zero]
    · rw [hA r hr, map_zero, LinearMap.zero_apply, map_zero, LinearMap.zero_apply, smul_zero]
  obtain ⟨N, hN⟩ := ht
  have h5 : ∀ p, finiteSum (fun m => ∑ x ∈ antidiagonal m, t x.1 p x.2) =
      ∑ r ∈ range A, finiteSum fun q => t r p q := fun p => by
    rw [finiteSum_antidiagonal (g := fun r q => t r p q) ⟨N, fun r q hrq => hN r p q (by omega)⟩]
    refine finiteSum_eq_sum_range fun r hr => finiteSum_eq_zero fun q => ?_
    simp only [t]
    rw [hA r hr, map_zero, LinearMap.zero_apply, map_zero, LinearMap.zero_apply, smul_zero]
  rw [finiteSum_congr h1, finiteSum_antidiagonal (g := fun p m => ∑ x ∈ antidiagonal m, t x.1 p x.2)
      ⟨N, fun p m hpm => Finset.sum_eq_zero fun x hx => hN _ _ _ (by have := mem_antidiagonal.mp hx; omega)⟩,
    finiteSum_congr h5, Finset.sum_product_right' (range A) (range B) fun r p => finiteSum fun q => t r p q]
  refine finiteSum_eq_sum_range fun p hp => Finset.sum_eq_zero fun r _ => finiteSum_eq_zero fun q => ?_
  simp only [t]
  rw [hB p hp, map_zero, map_zero, LinearMap.zero_apply, smul_zero]

/-- **The Borcherds identity of the shifted module** for vectors `a`, `b` with `Δ_r a = 0` for `r ≥ A` and `Δ_p b = 0`
for `p ≥ B`. It is the sum over `r < A` and `p < B` of the identities of `M` for `Δ_r a`, `Δ_p b` and the integers
`(m - r, n - p, k)`. -/
theorem shift_borcherds {a b : V} {A B : ℕ} (hA : ∀ r, A ≤ r → shiftCoeff (R := R) h r a = 0)
    (hB : ∀ p, B ≤ p → shiftCoeff (R := R) h p b = 0) (v : M) (m n k : ℤ) :
    finiteSum (fun j => genChoose (m : R) j • finiteSum fun i => VertexModule.act (R := R) (m + n - j - i)
      (shiftCoeff (R := R) h i (prod (𝕜 := R) (k + j) a b)) v) =
    finiteSum (fun j => ((-1 : R) ^ j * genChoose (k : R) j) •
      (∑ r ∈ range A, VertexModule.act (R := R) (m + k - j - r) (shiftCoeff (R := R) h r a)
          (∑ p ∈ range B, VertexModule.act (R := R) (n + j - p) (shiftCoeff (R := R) h p b) v) -
        intSign R k • ∑ p ∈ range B, VertexModule.act (R := R) (n + k - j - p) (shiftCoeff (R := R) h p b)
          (∑ r ∈ range A, VertexModule.act (R := R) (m + j - r) (shiftCoeff (R := R) h r a) v))) := by
  -- the modes of the products of `Δ_r a` and `Δ_p b`
  let g : ℕ × ℕ → ℕ → M := fun x i => VertexModule.act (R := R) (m - x.1 + (n - x.2) - i)
    (prod (𝕜 := R) (k + i) (shiftCoeff (R := R) h x.1 a) (shiftCoeff (R := R) h x.2 b)) v
  have hg : ∀ x, ∃ N, ∀ i, N ≤ i → g x i = 0 := fun x => by
    obtain ⟨N, hN⟩ := truncation_nat (𝕜 := R) (shiftCoeff (R := R) h x.1 a) (shiftCoeff (R := R) h x.2 b) k
    refine ⟨N, fun i hi => ?_⟩
    simp only [g]
    rw [hN i hi, map_zero, LinearMap.zero_apply]
  -- the left-hand side is a sum over `r` and `p`
  have h1 : ∀ j : ℕ, genChoose (m : R) j • finiteSum (fun i => VertexModule.act (R := R) (m + n - j - i)
      (shiftCoeff (R := R) h i (prod (𝕜 := R) (k + j) a b)) v) =
        ∑ x ∈ range A ×ˢ range B, finiteSum fun q => (genChoose (m : R) j * genChoose (-(x.1 : R)) q) •
          g x (j + q) := fun j => by
    rw [finiteSum_act_shiftCoeff_prod hh h0 hA hB, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h2 : ∀ q : ℕ, VertexModule.act (R := R) (m + n - j - x.1 - x.2 - q) (prod (𝕜 := R) (k + j + q)
        (shiftCoeff (R := R) h x.1 a) (shiftCoeff (R := R) h x.2 b)) v = g x (j + q) := fun q => by
      have h3 : m + n - j - x.1 - x.2 - q = m - x.1 + (n - x.2) - ((j + q : ℕ) : ℤ) := by push_cast; ring
      have h4 : k + j + q = k + ((j + q : ℕ) : ℤ) := by push_cast; ring
      simp only [g]
      rw [h3, h4]
    obtain ⟨N, hN⟩ := hg x
    simp only [h2, mul_smul]
    exact (finiteSum_smul _ ⟨N, fun q hq => by rw [hN _ (by omega), smul_zero]⟩).symm
  have h5 : ∀ x ∈ range A ×ˢ range B, ∃ N, ∀ j, N ≤ j →
      finiteSum (fun q => (genChoose (m : R) j * genChoose (-(x.1 : R)) q) • g x (j + q)) = 0 := fun x _ => by
    obtain ⟨N, hN⟩ := hg x
    exact ⟨N, fun j hj => finiteSum_eq_zero fun q => by rw [hN _ (by omega), smul_zero]⟩
  -- the right-hand side is a sum over `r` and `p`
  let f : ℕ × ℕ → ℕ → M := fun x j => ((-1 : R) ^ j * genChoose (k : R) j) •
    (VertexModule.act (R := R) (m - x.1 + k - j) (shiftCoeff (R := R) h x.1 a)
        (VertexModule.act (R := R) (n - x.2 + j) (shiftCoeff (R := R) h x.2 b) v) -
      intSign R k • VertexModule.act (R := R) (n - x.2 + k - j) (shiftCoeff (R := R) h x.2 b)
        (VertexModule.act (R := R) (m - x.1 + j) (shiftCoeff (R := R) h x.1 a) v))
  have h6 : ∀ x ∈ range A ×ˢ range B, ∃ N, ∀ j, N ≤ j → f x j = 0 := fun x _ => by
    obtain ⟨N₁, hN₁⟩ := VertexModule.truncation_nat (R := R) (shiftCoeff (R := R) h x.2 b) v (n - x.2)
    obtain ⟨N₂, hN₂⟩ := VertexModule.truncation_nat (R := R) (shiftCoeff (R := R) h x.1 a) v (m - x.1)
    refine ⟨N₁ + N₂, fun j hj => ?_⟩
    simp only [f]
    rw [hN₁ j (by omega), hN₂ j (by omega), map_zero, map_zero, smul_zero, sub_zero, smul_zero]
  have h7 : ∀ j : ℕ, ((-1 : R) ^ j * genChoose (k : R) j) •
      (∑ r ∈ range A, VertexModule.act (R := R) (m + k - j - r) (shiftCoeff (R := R) h r a)
          (∑ p ∈ range B, VertexModule.act (R := R) (n + j - p) (shiftCoeff (R := R) h p b) v) -
        intSign R k • ∑ p ∈ range B, VertexModule.act (R := R) (n + k - j - p) (shiftCoeff (R := R) h p b)
          (∑ r ∈ range A, VertexModule.act (R := R) (m + j - r) (shiftCoeff (R := R) h r a) v)) =
        ∑ x ∈ range A ×ˢ range B, f x j := fun j => by
    simp only [map_sum]
    rw [← Finset.sum_product' (range A) (range B) fun r p => VertexModule.act (R := R) (m + k - j - r)
        (shiftCoeff (R := R) h r a) (VertexModule.act (R := R) (n + j - p) (shiftCoeff (R := R) h p b) v),
      ← Finset.sum_product_right' (range A) (range B) fun r p => VertexModule.act (R := R) (n + k - j - p)
        (shiftCoeff (R := R) h p b) (VertexModule.act (R := R) (m + j - r) (shiftCoeff (R := R) h r a) v),
      Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [f]
    have e1 : m + k - j - x.1 = m - x.1 + k - j := by ring
    have e2 : n + j - x.2 = n - x.2 + j := by ring
    have e3 : n + k - j - x.2 = n - x.2 + k - j := by ring
    have e4 : m + j - x.1 = m - x.1 + j := by ring
    rw [e1, e2, e3, e4]
  rw [finiteSum_congr h1, finiteSum_congr h7, finiteSum_sum _ h5, finiteSum_sum _ h6]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h8 : ((m - x.1 : ℤ) : R) = (m : R) + -(x.1 : R) := by push_cast; ring
  rw [finiteSum_vandermonde _ _ (hg x), ← h8]
  exact VertexModule.borcherds (R := R) (shiftCoeff (R := R) h x.1 a) (shiftCoeff (R := R) h x.2 b) v
    (m - x.1) (n - x.2) k

end Borcherds

/-! ### Multiples of a current -/

section Multiples

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V] {h : V}

/-- If `h` is a current of level `κ`, then `ph` is a current of level `p²κ`. -/
theorem isCurrent_smul {κ : R} (p : R) (hh : IsCurrent (R := R) h κ) : IsCurrent (R := R) (p • h) (p ^ 2 * κ) where
  zero := by rw [map_smul, map_smul, LinearMap.smul_apply, hh.zero, smul_zero, smul_zero]
  one := by rw [map_smul, map_smul, LinearMap.smul_apply, hh.one, smul_smul, smul_smul]; congr 1; ring
  ge_two k hk := by rw [map_smul, map_smul, LinearMap.smul_apply, hh.ge_two k hk, smul_zero, smul_zero]

/-- If the zero mode of `h` vanishes, then so does the zero mode of `ph`. -/
theorem prod_zero_smul (p : R) (h0 : ∀ x : V, prod (𝕜 := R) 0 h x = 0) (x : V) : prod (𝕜 := R) 0 (p • h) x = 0 := by
  rw [map_smul, LinearMap.smul_apply, h0, smul_zero]

/-- Words in the positive modes of `ph` are words in the positive modes of `h`, up to a power of `p`. -/
theorem annWord_smul_left (p : R) (l : List ℕ) (x : V) :
    annWord R (p • h) l x = p ^ l.length • annWord R h l x := by
  induction l generalizing x with
  | nil => rw [List.length_nil, pow_zero, one_smul]; rfl
  | cons n l ih =>
    rw [annWord_cons, annWord_cons, ih, map_smul, LinearMap.smul_apply, annWord_smul, smul_smul, ← pow_succ,
      List.length_cons]

/-- If the positive modes of `h` are locally nilpotent, then so are the positive modes of `ph`. -/
theorem exists_isKilledByModes_smul (p : R) (hnil : ∀ x : V, ∃ N, IsKilledByModes R h N x) (x : V) :
    ∃ N, IsKilledByModes R (p • h) N x := by
  obtain ⟨N, hN⟩ := hnil x
  exact ⟨N, fun l hl => by rw [annWord_smul_left, hN l hl, smul_zero]⟩

end Multiples

end ModuleShift

/-! ### The shifted module -/

namespace VertexModule

section Shift

variable {R V M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]
  [AddCommGroup M] [Module R M] [VertexModule R V M] {h : V} {κ : R}

/-- The modes of the shifted module as a finite sum, for a vector `a` with `Δ_k a = 0` for `k ≥ A`. -/
theorem finiteSum_act_shiftCoeff {a : V} {A : ℕ} (hA : ∀ k, A ≤ k → shiftCoeff (R := R) h k a = 0) (n : ℤ) (v : M) :
    finiteSum (fun k => act (R := R) (n - k) (shiftCoeff (R := R) h k a) v) =
      ∑ k ∈ range A, act (R := R) (n - k) (shiftCoeff (R := R) h k a) v :=
  finiteSum_eq_sum_range fun k hk => by rw [hA k hk, map_zero, LinearMap.zero_apply]

/-- **The module shifted by a current** `h` whose zero mode vanishes on `V` and whose positive modes are locally
nilpotent: the space `M` with the fields `Y'(a, z) = Y(Δ(z)a, z)`, that is `a₍ₙ₎' = ∑_k (Δ_k a)₍ₙ₋ₖ₎`, where
`Δ(z) = exp(∑_{n ≥ 1} ((-1)^{n+1}/n) h₍ₙ₎ z⁻ⁿ) = ∑_k Δ_k z⁻ᵏ` (`shiftCoeff`). -/
@[reducible] def shift (hh : IsCurrent (R := R) h κ) (h0 : ∀ x : V, prod (𝕜 := R) 0 h x = 0)
    (hnil : ∀ x : V, ∃ N, IsKilledByModes R h N x) : VertexModule R V M where
  act n :=
    have hs (a : V) (v : M) := ModuleShift.exists_act_shiftCoeff hh h0 hnil a n v
    LinearMap.mk₂ R (fun a v => finiteSum fun k => act (R := R) (n - k) (shiftCoeff (R := R) h k a) v)
      (fun a b v => by simp only [map_add, LinearMap.add_apply]; exact finiteSum_add (hs a v) (hs b v))
      (fun c a v => by simp only [map_smul, LinearMap.smul_apply]; exact finiteSum_smul c (hs a v))
      (fun a v w => by simp only [map_add]; exact finiteSum_add (hs a v) (hs a w))
      (fun c a v => by simp only [map_smul]; exact finiteSum_smul c (hs a v))
  truncation a v := by
    obtain ⟨A, hA⟩ := ModuleShift.exists_shiftCoeff hh h0 hnil a
    choose N hN using fun k => truncation (R := R) (shiftCoeff (R := R) h k a) v
    refine ⟨A + (range A).sup N, fun n hn => finiteSum_eq_zero fun k => ?_⟩
    rcases Nat.lt_or_ge k A with hk | hk
    · have h1 : N k ≤ (range A).sup N := Finset.le_sup (Finset.mem_range.mpr hk)
      exact hN k _ (by omega)
    · rw [hA k hk, map_zero, LinearMap.zero_apply]
  vac_neg_one v := by
    refine (finiteSum_eq_single 0 fun k hk => ?_).trans ?_
    · rw [ModuleShift.shiftCoeff_vac hh h0 hk, map_zero, LinearMap.zero_apply]
    · rw [ModuleShift.shiftCoeff_zero, Nat.cast_zero, sub_zero]
      exact vac_neg_one v
  vac_ne n v hn := by
    refine finiteSum_eq_zero fun k => ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [ModuleShift.shiftCoeff_zero, Nat.cast_zero, sub_zero]
      exact vac_ne n v hn
    · rw [ModuleShift.shiftCoeff_vac hh h0 hk.ne', map_zero, LinearMap.zero_apply]
  borcherds a b v m n k := by
    obtain ⟨A, hA⟩ := ModuleShift.exists_shiftCoeff hh h0 hnil a
    obtain ⟨B, hB⟩ := ModuleShift.exists_shiftCoeff hh h0 hnil b
    simp only [LinearMap.mk₂_apply, finiteSum_act_shiftCoeff hA, finiteSum_act_shiftCoeff hB]
    exact ModuleShift.shift_borcherds hh h0 hA hB v m n k

variable (hh : IsCurrent (R := R) h κ) (h0 : ∀ x : V, prod (𝕜 := R) 0 h x = 0)
  (hnil : ∀ x : V, ∃ N, IsKilledByModes R h N x)

/-- The modes of the shifted module: `a₍ₙ₎'v = ∑_k (Δ_k a)₍ₙ₋ₖ₎v`. -/
theorem shift_act (n : ℤ) (a : V) (v : M) : (shift hh h0 hnil : VertexModule R V M).act n a v =
    finiteSum fun k => act (R := R) (n - k) (shiftCoeff (R := R) h k a) v := rfl

/-- The modes of the shifted module as a finite sum, for a vector `a` with `Δ_k a = 0` for `k ≥ A`. -/
theorem shift_act_eq_sum {a : V} {A : ℕ} (hA : ∀ k, A ≤ k → shiftCoeff (R := R) h k a = 0) (n : ℤ) (v : M) :
    (shift hh h0 hnil : VertexModule R V M).act n a v =
      ∑ k ∈ range A, act (R := R) (n - k) (shiftCoeff (R := R) h k a) v := finiteSum_act_shiftCoeff hA n v

/-- **The shift of a field with `h(z)a(w) ~ c/(z-w)²`**: if `h₍₁₎a = c|0⟩` and `h₍ₖ₎a = 0` for `k ≥ 2`, then
`a₍ₙ₎' = a₍ₙ₎ + c δ_{n,0}` on the shifted module. -/
theorem shift_act_of_linear {a : V} {c : R} (h1 : prod (𝕜 := R) 1 h a = c • vac (𝕜 := R))
    (h2 : ∀ k : ℕ, 2 ≤ k → prod (𝕜 := R) (k : ℤ) h a = 0) (n : ℤ) (v : M) :
    (shift hh h0 hnil : VertexModule R V M).act n a v = act (R := R) n a v + (if n = 0 then c else 0) • v := by
  rw [shift_act_eq_sum hh h0 hnil (A := 2) fun k hk => ModuleShift.shiftCoeff_of_linear hh h0 h1 h2 hk,
    Finset.sum_range_succ, Finset.sum_range_one, ModuleShift.shiftCoeff_zero, ModuleShift.shiftCoeff_one hh h0, h1,
    Nat.cast_zero, sub_zero, Nat.cast_one, map_smul, LinearMap.smul_apply]
  congr 1
  split_ifs with hn
  · rw [hn, zero_sub, vac_neg_one]
  · rw [vac_ne _ _ (by omega), smul_zero, zero_smul]

/-- On the module shifted by `h` the zero mode of `h` is shifted by the level: `h₍ₙ₎' = h₍ₙ₎ + κ δ_{n,0}`. -/
theorem shift_act_self (n : ℤ) (v : M) :
    (shift hh h0 hnil : VertexModule R V M).act n h v = act (R := R) n h v + (if n = 0 then κ else 0) • v :=
  shift_act_of_linear hh h0 hnil hh.one hh.ge_two n v

/-- **Modules with momentum**: on the module shifted by the multiple `ph` the zero mode of `h` is shifted by `pκ`. -/
theorem shift_smul_act_self (p : R) (n : ℤ) (v : M) :
    (shift (ModuleShift.isCurrent_smul p hh) (ModuleShift.prod_zero_smul p h0)
      (ModuleShift.exists_isKilledByModes_smul p hnil) : VertexModule R V M).act n h v =
        act (R := R) n h v + (if n = 0 then p * κ else 0) • v :=
  shift_act_of_linear _ _ _ (by rw [map_smul, LinearMap.smul_apply, hh.one, smul_smul])
    (fun k hk => by rw [map_smul, LinearMap.smul_apply, hh.ge_two k hk, smul_zero]) n v

end Shift

end VertexModule

end VertexAlgebraTools
