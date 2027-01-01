module

public import VertexAlgebraTools.Algebra.SignsAndSums
public import Mathlib.Data.Int.Interval

import VertexAlgebraTools.Algebra.FiniteSums
import VertexAlgebraTools.Algebra.SumsAndBinomials
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Laurent series in two points and their Taylor expansion on the diagonal

Let `G` be a module. This file contains the formal calculus for a product `φ(x)χ(x')` of two fields.

* `mulPower μ Φ`: the coefficients of `(1 - x'/x)^μ ∑ Φᵢⱼ xⁱ x'ʲ`, expanded in the region `|x| > |x'|`. The array `Φ` is
  bounded below in the second index.
* `antiSum g f N = ∑_q g(q) f_{N-q,q}`: a sum over an antidiagonal with weights. The array `f` is bounded below in both
  indices, so the sum is finite. With the weights `C(q + κ, d)` it is a coefficient of the Taylor expansion of
  `(x'/x)^κ ∑ f_{p,q} xᵖ x'^q` in `u = x' - x` (`taylorCoeff`).
* `mulPower_kinetic`: the operator `∂ₓ² - ∂ₓ'²` for the series `x^s x'^{s'} Φ` and for its product with `(x - x')^μ`.
* `taylorCoeff_kinetic`: the same operator in the variables `x` and `u`.

The factor `1/(x - x')` that the derivatives of `(x - x')^μ` produce is avoided: both identities are multiplied by
`x - x'`. The proofs compare the coefficients. For `mulPower_kinetic` this is an identity between the numbers
`(-1)ˡ C(μ, l)` that follows from the recursion `(l+1) β_{l+1} = (l - μ) β_l` (`powerCoeff_succ`).
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.FormalCalculus

variable {R : Type*} [CommRing R] [Algebra ℚ R] {G : Type*} [AddCommGroup G] [Module R G]

/-! ### Multiplication by a power of `1 - x'/x` -/

/-- The coefficients `(-1)ˡ C(μ, l)` of `(1 - z)^μ`. They are zero for `l < 0`. -/
def powerCoeff (μ : R) (l : ℤ) : R := if 0 ≤ l then (-1) ^ l.toNat * genChoose μ l.toNat else 0

/-- The coefficients of `(1 - z)^μ` with a negative index vanish. -/
theorem powerCoeff_neg (μ : R) {l : ℤ} (h : l < 0) : powerCoeff μ l = 0 := ite_eq_right (by omega)

/-- The recursion `(l + 1) β_{l+1} = (l - μ) β_l` for all integers `l`. -/
theorem powerCoeff_succ (μ : R) (l : ℤ) : ((l : R) + 1) * powerCoeff μ (l + 1) = ((l : R) - μ) * powerCoeff μ l := by
  rcases lt_trichotomy l (-1) with h | rfl | h
  · rw [powerCoeff_neg μ (by omega), powerCoeff_neg μ (by omega), mul_zero, mul_zero]
  · rw [powerCoeff_neg μ (l := -1) (by omega)]
    push_cast
    ring
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (a := l) (by omega)
    have h1 := genChoose_succ_mul μ n
    rw [powerCoeff, powerCoeff, ite_eq_left (by omega), ite_eq_left (by omega), Int.toNat_natCast,
      show ((n : ℤ) + 1).toNat = n + 1 by omega, pow_succ, Int.cast_natCast]
    push_cast at h1
    linear_combination (-(-1) ^ n) * h1

/-- The coefficient of `xᵖ x'^q` in `(1 - x'/x)^μ ∑ Φᵢⱼ xⁱ x'ʲ`. -/
def mulPower (μ : R) (Φ : ℤ → ℤ → G) (p q : ℤ) : G := ∑ᶠ l : ℤ, powerCoeff μ l • Φ (p + l) (q - l)

/-- The sum in `mulPower` is finite. -/
theorem mulPower_support (μ : R) {Φ : ℤ → ℤ → G} {K : ℤ} (h : ∀ i j, j < K → Φ i j = 0) (p q : ℤ) :
    (fun l : ℤ => powerCoeff μ l • Φ (p + l) (q - l)).HasFiniteSupport :=
  hasFiniteSupport_int 0 (q - K) fun l hl => by
    rcases hl with hl | hl
    · rw [powerCoeff_neg μ hl, zero_smul]
    · rw [h _ _ (by omega), smul_zero]

/-- `mulPower` as a finite sum. -/
theorem mulPower_eq_sum (μ : R) {Φ : ℤ → ℤ → G} {p q : ℤ} {L : ℕ} (h : ∀ l : ℕ, L ≤ l → Φ (p + l) (q - l) = 0) :
    mulPower μ Φ p q = ∑ l ∈ Finset.range L, powerCoeff μ l • Φ (p + l) (q - l) := by
  have e : (fun l : ℤ => powerCoeff μ l • Φ (p + l) (q - l)).support ⊆ Set.range ((↑) : ℕ → ℤ) := fun l hl => by
    by_contra hc
    refine hl ?_
    dsimp only
    rw [powerCoeff_neg μ (by_contra fun hn => hc ⟨l.toNat, by omega⟩), zero_smul]
  rw [mulPower, ← finsum_mem_univ, ← finsum_mem_inter_support_eq' _ (Set.range ((↑) : ℕ → ℤ)) _ fun l hl =>
    ⟨fun _ => Set.mem_univ _, fun _ => e hl⟩, finsum_mem_range Nat.cast_injective]
  exact finsum_eq_sum_of_support_subset _ fun l hl => by
    by_contra hc
    rw [Finset.mem_coe, Finset.mem_range, not_lt] at hc
    exact hl (by dsimp only; rw [h l hc, smul_zero])

/-- **The second derivatives of `(x - x')^μ` times a series.** Let `F` be the product of `(1 - x'/x)^μ` and `Φ`, where
`Φ` belongs to the powers `x^{s+i} x'^{s'+j}` with `s + s' + μ = 0`. Then, multiplied by `x - x'`, the image of
`(∂ₓ² - ∂ₓ'²)Φ` is `(∂ₓ² - ∂ₓ'²)F - 2μ/(x - x') (∂ₓ + ∂ₓ')F`. -/
theorem mulPower_kinetic {μ s s' : R} (hs : s + s' + μ = 0) {Φ : ℤ → ℤ → G} {K : ℤ} (h : ∀ i j, j < K → Φ i j = 0)
    (p q : ℤ) :
    letI T := mulPower μ fun i j => (((i : R) + 1 + s) * ((i : R) + 2 + s)) • Φ (i + 2) j -
      (((j : R) + 1 + s') * ((j : R) + 2 + s')) • Φ i (j + 2)
    letI F := mulPower μ Φ
    T (p - 1) q - T p (q - 1) =
      (((p : R) - s') * ((p : R) + 1 - s')) • F (p + 1) q -
        (((q : R) + 1 + s') * ((q : R) + 2 + s')) • F (p - 1) (q + 2) -
        ((((p : R) + 1 - s') * ((p : R) + 2 - s')) • F (p + 2) (q - 1) -
          (((q : R) + s') * ((q : R) + 1 + s')) • F p (q + 1)) -
        (2 * μ) • (((p : R) + 1 - s') • F (p + 1) q + ((q : R) + 1 + s') • F p (q + 1)) := by
  -- all terms are sums over `r` of multiples of `Φ_{p+1+r, q-r}`, linear in the weights
  let β := powerCoeff μ
  have hβ : ∀ {l : ℤ}, l < 0 → β l = 0 := fun hl => powerCoeff_neg μ hl
  let W : Submodule R (ℤ → R) :=
    { carrier := {w | ∀ r, r < -3 → w r = 0}
      add_mem' := fun hw hw' r hr => by rw [Pi.add_apply, hw r hr, hw' r hr, add_zero]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c w hw r hr => by rw [Pi.smul_apply, hw r hr, smul_zero] }
  have fin : ∀ w ∈ W, (fun r => w r • Φ (p + 1 + r) (q - r)).HasFiniteSupport := fun w hw =>
    hasFiniteSupport_int (-3) (q - K) fun r hr => by
      rcases hr with hr | hr
      · rw [hw r hr, zero_smul]
      · rw [h _ _ (by omega), smul_zero]
  let A : W →ₗ[R] G :=
    { toFun := fun w => ∑ᶠ r, w.1 r • Φ (p + 1 + r) (q - r)
      map_add' := fun w w' => by
        simp only [Submodule.coe_add, Pi.add_apply, add_smul]
        exact finsum_add_distrib (fin w w.2) (fin w' w'.2)
      map_smul' := fun c w => by
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
        exact (smul_finsum' c (fin w w.2)).symm }
  have hA : ∀ (w : ℤ → R) (t : ℤ) (hw : (fun r => w (r - t)) ∈ W),
      ∑ᶠ l : ℤ, w l • Φ (p + 1 + t + l) (q - t - l) = A ⟨_, hw⟩ := fun w t hw => by
    change _ = ∑ᶠ r, w (r - t) • Φ (p + 1 + r) (q - r)
    rw [← finsum_move (fun r => w (r - t) • Φ (p + 1 + r) (q - r)) t]
    refine finsum_congr fun r => ?_
    rw [add_sub_cancel_right, show p + 1 + (r + t) = p + 1 + t + r by ring, show q - (r + t) = q - t - r by ring]
  -- a weight that is a multiple of `β`, at the position moved by `t`
  have mem : ∀ (g : ℤ → R) (t : ℤ), -3 ≤ t → (fun r => β (r - t) * g (r - t)) ∈ W := fun g t ht r hr => by
    dsimp only
    rw [hβ (by omega), zero_mul]
  have hF : ∀ (g : ℤ → R) (t : ℤ) (ht : -3 ≤ t) (p' q' : ℤ), p' = p + 1 + t → q' = q - t →
      ∑ᶠ l : ℤ, (β l * g l) • Φ (p' + l) (q' - l) = A ⟨_, mem g t ht⟩ := fun g t ht p' q' hp hq => by
    subst hp hq
    exact hA (fun l => β l * g l) t (mem g t ht)
  have hF1 : ∀ (t : ℤ) (ht : -3 ≤ t) (p' q' : ℤ), p' = p + 1 + t → q' = q - t →
      mulPower μ Φ p' q' = A ⟨_, mem (fun _ => 1) t ht⟩ := fun t ht p' q' hp hq => by
    rw [← hF (fun _ => 1) t ht p' q' hp hq, mulPower]
    simp only [mul_one]
    rfl
  have hT : ∀ (t : ℤ) (ht : 0 ≤ t) (p' q' : ℤ), p' = p - 1 + t → q' = q - t →
      mulPower μ (fun i j => (((i : R) + 1 + s) * ((i : R) + 2 + s)) • Φ (i + 2) j -
        (((j : R) + 1 + s') * ((j : R) + 2 + s')) • Φ i (j + 2)) p' q' =
      A ⟨_, mem (fun l => ((p' + l : ℤ) + 1 + s : R) * ((p' + l : ℤ) + 2 + s)) t (by omega)⟩ -
        A ⟨_, mem (fun l => ((q' - l : ℤ) + 1 + s' : R) * ((q' - l : ℤ) + 2 + s')) (t - 2) (by omega)⟩ :=
    fun t ht p' q' hp hq => by
      refine Eq.trans ?_ (congrArg₂ (· - ·)
        (hF (fun l => ((p' + l : ℤ) + 1 + s : R) * ((p' + l : ℤ) + 2 + s)) t (by omega) (p' + 2) q' (by omega) hq)
        (hF (fun l => ((q' - l : ℤ) + 1 + s' : R) * ((q' - l : ℤ) + 2 + s')) (t - 2) (by omega) p' (q' + 2) (by omega)
          (by omega)))
      rw [← finsum_sub_distrib, mulPower]
      · refine finsum_congr fun l => ?_
        rw [show p' + 2 + l = p' + l + 2 by ring, show q' + 2 - l = q' - l + 2 by ring, smul_sub, smul_smul, smul_smul]
      · exact hasFiniteSupport_int 0 (q' - K) fun l hl => by
          rcases hl with hl | hl
          · rw [hβ hl, zero_mul, zero_smul]
          · rw [h _ _ (by omega), smul_zero]
      · exact hasFiniteSupport_int 0 (q' + 2 - K) fun l hl => by
          rcases hl with hl | hl
          · rw [hβ hl, zero_mul, zero_smul]
          · rw [h _ _ (by omega), smul_zero]
  rw [hT 0 le_rfl (p - 1) q (by ring) (by ring), hT 1 (by omega) p (q - 1) (by ring) (by ring),
    hF1 0 (by omega) (p + 1) q (by ring) (by ring), hF1 (-2) (by omega) (p - 1) (q + 2) (by ring) (by ring),
    hF1 1 (by omega) (p + 2) (q - 1) (by ring) (by ring), hF1 (-1) (by omega) p (q + 1) (by ring) (by ring)]
  simp only [← map_smul, ← map_sub, ← map_add]
  refine congrArg A (Subtype.ext (funext fun r => ?_))
  -- the identity between the weights
  have E1 := powerCoeff_succ μ (r + 1)
  have E2 := powerCoeff_succ μ r
  have E3 := powerCoeff_succ μ (r - 1)
  rw [show r + 1 + 1 = r + 2 by ring] at E1
  rw [sub_add_cancel] at E3
  simp only [Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_add, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, mul_one, sub_zero, show r - (0 - 2) = r + 2 by ring, show r - (1 - 2) = r + 1 by ring,
    show r - -2 = r + 2 by ring, show r - -1 = r + 1 by ring, β]
  push_cast at E1 E2 E3 ⊢
  obtain rfl : s = -s' - μ := by linear_combination hs
  linear_combination (-((r : R) - 1 - 2 * ((q : R) + s'))) * E1 + (1 + μ) * E2 +
    (2 * ((p : R) + 1 - s') + r - μ) * E3

/-! ### Sums over antidiagonals and the Taylor expansion on the diagonal -/

/-- An array that vanishes if one of the two indices is small. -/
def IsBounded (f : ℤ → ℤ → G) : Prop := ∃ K : ℕ, ∀ p q : ℤ, p < -K ∨ q < -K → f p q = 0

/-- The sum `∑_q g(q) f_{N-q,q}` over an antidiagonal with the weights `g`. -/
def antiSum (g : ℤ → R) (f : ℤ → ℤ → G) (N : ℤ) : G := ∑ᶠ q : ℤ, g q • f (N - q) q

omit [Algebra ℚ R] in
/-- The sum over an antidiagonal of a bounded array is finite. -/
theorem antiSum_support (g : ℤ → R) {f : ℤ → ℤ → G} (hf : IsBounded f) (N : ℤ) :
    (fun q : ℤ => g q • f (N - q) q).HasFiniteSupport := by
  obtain ⟨K, hK⟩ := hf
  exact hasFiniteSupport_int (-K) (N + K) fun q hq => by rw [hK _ _ (by omega), smul_zero]

/-- The sum over an antidiagonal is linear in the weights. -/
def antiSumₗ {f : ℤ → ℤ → G} (hf : IsBounded f) (N : ℤ) : (ℤ → R) →ₗ[R] G where
  toFun g := antiSum g f N
  map_add' g g' := by
    simp only [antiSum, Pi.add_apply, add_smul]
    exact finsum_add_distrib (antiSum_support g hf N) (antiSum_support g' hf N)
  map_smul' c g := by
    simp only [antiSum, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
    exact (smul_finsum' c (antiSum_support g hf N)).symm

omit [Algebra ℚ R] in
/-- The sum over an antidiagonal of an array with moved indices. -/
theorem antiSum_shift (g : ℤ → R) (f : ℤ → ℤ → G) (a b N : ℤ) :
    antiSum g (fun p q => f (p + a) (q + b)) N = antiSum (fun q => g (q - b)) f (N + a + b) := by
  rw [antiSum, antiSum, ← finsum_move (fun q => g (q - b) • f (N + a + b - q) q) b]
  refine finsum_congr fun q => ?_
  rw [add_sub_cancel_right, show N + a + b - (q + b) = N - q + a by ring]

/-- **The Taylor coefficient on the diagonal**: the coefficient of `xⁱ u^d` in `(x'/x)^κ ∑ f_{p,q} xᵖ x'^q`, where
`x' = x + u`. -/
def taylorCoeff (κ : R) (f : ℤ → ℤ → G) (d : ℕ) (i : ℤ) : G := antiSum (fun q => genChoose ((q : R) + κ) d) f (i + d)

/-- Multiplication by `xⁿ`. -/
theorem taylorCoeff_left (κ : R) (f : ℤ → ℤ → G) (d : ℕ) (i n : ℤ) :
    taylorCoeff κ (fun p q => f (p - n) q) d i = taylorCoeff κ f d (i - n) := by
  have h := antiSum_shift (fun q => genChoose ((q : R) + κ) d) f (-n) 0 (i + d)
  simp only [add_zero, ← sub_eq_add_neg, sub_zero] at h
  rw [taylorCoeff, h, taylorCoeff, show i + d - n = i - n + d by ring]

/-- Multiplication by `x'ⁿ = (x + u)ⁿ`. -/
theorem taylorCoeff_right (κ : R) {f : ℤ → ℤ → G} (hf : IsBounded f) (d : ℕ) (i n : ℤ) :
    taylorCoeff κ (fun p q => f p (q - n)) d i =
      ∑ k ∈ Finset.range (d + 1), genChoose (n : R) k • taylorCoeff κ f (d - k) (i - n + k) := by
  have h := antiSum_shift (fun q => genChoose ((q : R) + κ) d) f 0 (-n) (i + d)
  simp only [add_zero, ← sub_eq_add_neg, sub_neg_eq_add] at h
  have e : ∀ k ∈ Finset.range (d + 1), genChoose (n : R) k • taylorCoeff κ f (d - k) (i - n + k) =
      antiSumₗ hf (i + d - n) (genChoose (n : R) k • fun q : ℤ => genChoose ((q : R) + κ) (d - k)) := fun k hk => by
    have hk' := Finset.mem_range.mp hk
    rw [map_smul, taylorCoeff, show i - n + k + ((d - k : ℕ) : ℤ) = i + d - n by omega]
    rfl
  rw [taylorCoeff, h, Finset.sum_congr rfl e, ← map_sum]
  refine congrArg (antiSumₗ hf (i + d - n)) (funext fun q => ?_)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [genChoose_add]
  congr 1
  push_cast
  ring

/-- `x C(x-1, k) = (x - k) C(x, k)`. -/
theorem mul_genChoose_sub_one (x : R) (k : ℕ) : x * genChoose (x - 1) k = (x - k) * genChoose x k := by
  have h : x * descPoch (x - 1) k = descPoch x k * (x - k) := by rw [← descPoch_succ_left, descPoch_succ]
  rw [← invFact_mul_descPoch, ← invFact_mul_descPoch]
  linear_combination invFact R k * h

omit [Algebra ℚ R] in
/-- The identity for the second derivatives, summed over an antidiagonal with the weights `g`. If
`w(q) = g(q) - g(q+1)`, the left side is the sum of `T` with the weights `w`. -/
theorem antiSum_kinetic {μ κ : R} {T F : ℤ → ℤ → G} (hT : IsBounded T) (hF : IsBounded F)
    (h : ∀ p q : ℤ, T (p - 1) q - T p (q - 1) =
      (((p : R) - κ) * ((p : R) + 1 - κ)) • F (p + 1) q -
        (((q : R) + 1 + κ) * ((q : R) + 2 + κ)) • F (p - 1) (q + 2) -
        ((((p : R) + 1 - κ) * ((p : R) + 2 - κ)) • F (p + 2) (q - 1) -
          (((q : R) + κ) * ((q : R) + 1 + κ)) • F p (q + 1)) -
        (2 * μ) • (((p : R) + 1 - κ) • F (p + 1) q + ((q : R) + 1 + κ) • F p (q + 1)))
    (N : ℤ) (g w : ℤ → R) (hw : ∀ q, g q - g (q+1) = w q) :
    antiSum w T (N - 1) =
      antiSumₗ hF (N + 1) ((fun q => g (q - 0) * ((((N - q + 0 : ℤ) : R) - κ) * (((N - q + 0 : ℤ) : R) + 1 - κ))) -
        (fun q => g (q - 2) * ((((q - 2 : ℤ) : R) + 1 + κ) * (((q - 2 : ℤ) : R) + 2 + κ))) -
        ((fun q => g (q - -1) * ((((N - q + -1 : ℤ) : R) + 1 - κ) * (((N - q + -1 : ℤ) : R) + 2 - κ))) -
          (fun q => g (q - 1) * ((((q - 1 : ℤ) : R) + κ) * (((q - 1 : ℤ) : R) + 1 + κ)))) -
        ((fun q => g (q - 0) * (2 * μ * (((N - q + 0 : ℤ) : R) + 1 - κ))) +
          fun q => g (q - 1) * (2 * μ * (((q - 1 : ℤ) : R) + 1 + κ)))) := by
  have left : ∑ᶠ q : ℤ, g q • (T (N - q - 1) q - T (N - q) (q - 1)) = antiSum w T (N - 1) := by
    have h1 := antiSum_shift g T (-1) 0 N
    have h2 := antiSum_shift g T 0 (-1) N
    simp only [add_zero, ← sub_eq_add_neg, sub_zero, sub_neg_eq_add] at h1 h2
    have b1 : IsBounded fun p q => T (p - 1) q := by
      obtain ⟨K, hK⟩ := hT
      exact ⟨K, fun p q hpq => hK _ _ (by omega)⟩
    have b2 : IsBounded fun p q => T p (q - 1) := by
      obtain ⟨K, hK⟩ := hT
      exact ⟨K, fun p q hpq => hK _ _ (by omega)⟩
    simp only [smul_sub]
    rw [finsum_sub_distrib (antiSum_support g b1 N) (antiSum_support g b2 N)]
    change antiSum g (fun p q => T (p - 1) q) N - antiSum g (fun p q => T p (q - 1)) N = _
    rw [h1, h2]
    change antiSumₗ hT (N - 1) g - antiSumₗ hT (N - 1) (fun q => g (q + 1)) = antiSum w T (N - 1)
    rw [← map_sub]
    exact congrArg (antiSumₗ hT (N - 1)) (funext hw)
  -- a term of the right side
  have term : ∀ (c : ℤ → ℤ → R) (a b : ℤ), a + b = 1 →
      (fun q : ℤ => g q • (c (N - q) q • F (N - q + a) (q + b))).HasFiniteSupport ∧
      ∑ᶠ q : ℤ, g q • (c (N - q) q • F (N - q + a) (q + b)) =
        antiSumₗ hF (N + 1) fun q => g (q - b) * c (N - q + b) (q - b) := fun c a b hab => by
    obtain ⟨K, hK⟩ := id hF
    refine ⟨hasFiniteSupport_int (-K - b) (N + a + K) fun q hq => by rw [hK _ _ (by omega), smul_zero, smul_zero], ?_⟩
    change _ = ∑ᶠ q : ℤ, (g (q - b) * c (N - q + b) (q - b)) • F (N + 1 - q) q
    rw [← finsum_move (fun q : ℤ => (g (q - b) * c (N - q + b) (q - b)) • F (N + 1 - q) q) b]
    refine finsum_congr fun q => ?_
    rw [add_sub_cancel_right, smul_smul, show N - (q + b) + b = N - q by ring,
      show N + 1 - (q + b) = N - q + a by omega]
  obtain ⟨s1, t1⟩ := term (fun p q => ((p : R) - κ) * ((p : R) + 1 - κ)) 1 0 (by norm_num)
  obtain ⟨s2, t2⟩ := term (fun p q => ((q : R) + 1 + κ) * ((q : R) + 2 + κ)) (-1) 2 (by norm_num)
  obtain ⟨s3, t3⟩ := term (fun p q => ((p : R) + 1 - κ) * ((p : R) + 2 - κ)) 2 (-1) (by norm_num)
  obtain ⟨s4, t4⟩ := term (fun p q => ((q : R) + κ) * ((q : R) + 1 + κ)) 0 1 (by norm_num)
  obtain ⟨s5, t5⟩ := term (fun p q => 2 * μ * ((p : R) + 1 - κ)) 1 0 (by norm_num)
  obtain ⟨s6, t6⟩ := term (fun p q => 2 * μ * ((q : R) + 1 + κ)) 0 1 (by norm_num)
  rw [← left]
  rw [map_sub, map_sub, map_sub, map_sub, map_add, ← t1, ← t2, ← t3, ← t4, ← t5, ← t6, ← finsum_sub_distrib s1 s2,
    ← finsum_sub_distrib s3 s4, ← finsum_add_distrib s5 s6,
    ← finsum_sub_distrib (Function.HasFiniteSupport.fun_sub s1 s2) (Function.HasFiniteSupport.fun_sub s3 s4),
    ← finsum_sub_distrib (Function.HasFiniteSupport.fun_sub (Function.HasFiniteSupport.fun_sub s1 s2)
      (Function.HasFiniteSupport.fun_sub s3 s4)) (Function.HasFiniteSupport.fun_add s5 s6)]
  refine finsum_congr fun q => ?_
  rw [h]
  simp only [add_zero, ← sub_eq_add_neg, smul_sub, smul_add, mul_smul]

/-- **The second derivatives in the variables `x` and `u = x' - x`.** Let `T` be the image of `(∂ₓ² - ∂ₓ'²)Φ` as in
`mulPower_kinetic`. Its Taylor coefficients are those of `∂ₓ²F - 2 ∂ₓ∂ᵤF + 2μ u⁻¹ ∂ₓF`. -/
theorem taylorCoeff_kinetic {μ κ : R} {T F : ℤ → ℤ → G} (hT : IsBounded T) (hF : IsBounded F)
    (h : ∀ p q : ℤ, T (p - 1) q - T p (q - 1) =
      (((p : R) - κ) * ((p : R) + 1 - κ)) • F (p + 1) q -
        (((q : R) + 1 + κ) * ((q : R) + 2 + κ)) • F (p - 1) (q + 2) -
        ((((p : R) + 1 - κ) * ((p : R) + 2 - κ)) • F (p + 2) (q - 1) -
          (((q : R) + κ) * ((q : R) + 1 + κ)) • F p (q + 1)) -
        (2 * μ) • (((p : R) + 1 - κ) • F (p + 1) q + ((q : R) + 1 + κ) • F p (q + 1))) (d : ℕ) (i : ℤ) :
    taylorCoeff κ T d i = (((i : R) + 1) * ((i : R) + 2)) • taylorCoeff κ F d (i + 2) +
      (2 * (((i : R) + 1) * (μ - 1 - d))) • taylorCoeff κ F (d + 1) (i + 1) := by
  let g : ℤ → R := fun q => genChoose ((q : R) + κ) (d + 1)
  let N : ℤ := i + d + 1
  have right := antiSum_kinetic hT hF h N g (fun q => -genChoose ((q : R) + κ) d) (by
    intro q
    have e := genChoose_succ_succ ((q : R) + κ) d
    simp only [g]
    push_cast
    rw [show (q : R) + 1 + κ = q + κ + 1 by ring]
    linear_combination e)
  have left : antiSum (fun q => -genChoose ((q : R) + κ) d) T (N - 1) = -taylorCoeff κ T d i := by
    rw [taylorCoeff, show i + (d : ℤ) = N - 1 by simp only [N]; ring]
    exact map_neg (antiSumₗ (R := R) hT (N - 1)) (fun q : ℤ => genChoose ((q : R) + κ) d)
  rw [left] at right
  have e1 : taylorCoeff κ F d (i + 2) = antiSumₗ hF (N + 1) fun q => genChoose ((q : R) + κ) d := by
    rw [taylorCoeff, show i + 2 + (d : ℤ) = N + 1 by simp only [N]; ring]
    rfl
  have e2 : taylorCoeff κ F (d + 1) (i + 1) = antiSumₗ hF (N + 1) g := by
    rw [taylorCoeff, show i + 1 + ((d + 1 : ℕ) : ℤ) = N + 1 by simp only [N]; push_cast; ring]
    rfl
  rw [e1, e2, ← map_smul, ← map_smul, ← map_add, ← neg_eq_iff_eq_neg.mpr right.symm, ← map_neg]
  refine congrArg (antiSumₗ hF (N + 1)) (funext fun q => ?_)
  -- the identity between the weights, for `t = q + κ`
  have P1 := genChoose_succ_succ ((q : R) + κ) d
  have P2 := genChoose_succ_succ ((q : R) + κ - 2) d
  have A1 := mul_genChoose_sub_one ((q : R) + κ) (d + 1)
  have A2 := mul_genChoose_sub_one ((q : R) + κ) d
  have A2' := mul_genChoose_sub_one ((q : R) + κ - 1) d
  have A3 := genChoose_succ_mul ((q : R) + κ) d
  rw [show (q : R) + κ - 2 + 1 = q + κ - 1 by ring] at P2
  rw [show (q : R) + κ - 1 - 1 = q + κ - 2 by ring] at A2'
  simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, g, N]
  push_cast at A1 A3 ⊢
  rw [show (q : R) - 0 + κ = q + κ by ring, show (q : R) - 2 + κ = q + κ - 2 by ring,
    show (q : R) - -1 + κ = q + κ + 1 by ring, show (q : R) - 1 + κ = q + κ - 1 by ring]
  linear_combination (-(((i : R) + d + 1 - (q + κ)) * (i + d + 2 - (q + κ)))) * P1 +
    (((q : R) + κ) * (q + κ - 1)) * P2 - ((q : R) + κ) * A2' - ((q : R) + κ - 1 - d) * A2 + 2 * μ * A1 +
      2 * ((i : R) + 1) * A3

/-! ### Linear maps -/

section Linear

variable {R : Type*} [CommRing R] [Algebra ℚ R] {G G' : Type*} [AddCommGroup G] [Module R G] [AddCommGroup G']
  [Module R G']

/-- `mulPower` commutes with linear maps. -/
theorem mulPower_map (μ : R) (f : G →ₗ[R] G') {Φ : ℤ → ℤ → G} {K : ℤ} (h : ∀ i j, j < K → Φ i j = 0) (p q : ℤ) :
    f (mulPower μ Φ p q) = mulPower μ (fun i j => f (Φ i j)) p q := by
  rw [mulPower, map_finsum _ (mulPower_support μ h p q)]
  exact finsum_congr fun l => map_smul _ _ _

/-- `mulPower` is additive, for arrays that are bounded below in the second index. -/
theorem mulPower_add_smul (μ c : R) {Φ Φ' : ℤ → ℤ → G} {K : ℤ} (h : ∀ i j, j < K → Φ i j = 0)
    (h' : ∀ i j, j < K → Φ' i j = 0) (p q : ℤ) :
    mulPower μ (fun i j => Φ i j + c • Φ' i j) p q = mulPower μ Φ p q + c • mulPower μ Φ' p q := by
  rw [mulPower, mulPower, mulPower, smul_finsum' _ (mulPower_support μ h' p q),
    ← finsum_add_distrib (mulPower_support μ h p q)
      ((mulPower_support μ h' p q).fun_comp (smul_zero _))]
  refine finsum_congr fun l => ?_
  rw [smul_add, smul_comm c]

omit [Algebra ℚ R] in
/-- Sums over antidiagonals commute with linear maps. -/
theorem antiSum_map (g : ℤ → R) (f : G →ₗ[R] G') {F : ℤ → ℤ → G} (hF : IsBounded F) (N : ℤ) :
    f (antiSum g F N) = antiSum g (fun p q => f (F p q)) N := by
  rw [antiSum, map_finsum _ (antiSum_support g hF N)]
  exact finsum_congr fun l => map_smul _ _ _

omit [Algebra ℚ R] in
/-- Sums over antidiagonals are linear in the array. -/
theorem antiSum_add_smul (g : ℤ → R) (c : R) {F F' : ℤ → ℤ → G} (hF : IsBounded F) (hF' : IsBounded F') (N : ℤ) :
    antiSum g (fun p q => F p q + c • F' p q) N = antiSum g F N + c • antiSum g F' N := by
  rw [antiSum, antiSum, antiSum, smul_finsum' _ (antiSum_support g hF' N),
    ← finsum_add_distrib (antiSum_support g hF N)
      ((antiSum_support g hF' N).fun_comp (smul_zero _))]
  refine finsum_congr fun l => ?_
  rw [smul_add, smul_comm c]

omit [Algebra ℚ R] [Module R G] in
/-- The sum of two bounded arrays, the second one with a factor, is bounded. -/
theorem IsBounded.add_smul [Module R G] {F F' : ℤ → ℤ → G} (hF : IsBounded F) (hF' : IsBounded F') (c : R) :
    IsBounded fun p q => F p q + c • F' p q := by
  obtain ⟨K, hK⟩ := hF
  obtain ⟨K', hK'⟩ := hF'
  refine ⟨max K K', fun p q hpq => ?_⟩
  dsimp only
  rw [hK _ _ (by omega), hK' _ _ (by omega), smul_zero, add_zero]

omit [Algebra ℚ R] in
/-- The sum over an antidiagonal, as a finite sum. -/
theorem antiSum_eq_sum (g : ℤ → R) {f : ℤ → ℤ → G} {K : ℕ}
    (hK : ∀ p q : ℤ, p < -K ∨ q < -K → f p q = 0) (N : ℤ) :
    antiSum g f N = ∑ q ∈ Finset.Icc (-(K : ℤ)) (N + K), g q • f (N - q) q :=
  finsum_eq_sum_of_support_subset _ fun q hq => by
    by_contra hc
    rw [Finset.coe_Icc, Set.mem_Icc, not_and_or, not_le, not_le] at hc
    exact hq (by dsimp only; rw [hK _ _ (by omega), smul_zero])

end Linear

end VertexAlgebraTools.FormalCalculus
