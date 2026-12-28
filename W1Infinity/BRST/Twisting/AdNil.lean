module

public import Mathlib.RingTheory.OreLocalization.Ring
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Order.Antidiag.Prod
public import Mathlib.Data.Finset.NatAntidiagonal

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NoncommRing

/-!
# Operators with a locally nilpotent adjoint action

Let `e` be a linear operator on a vector space `M`. The adjoint action of `e` on the operators is `x ↦ e x - x e`
(`adOp`). This file collects the facts on the operators `x` on which this action is locally nilpotent, that is
`(ad e)^N x = 0` for some `N`. They are the input for the localization of a module at `e` (`Loc`, `ModuleLoc`).

* `adOp_pow_mul`: **the Leibniz rule** `(ad e)^n (x y) = ∑_{i+j=n} C(n,i) (ad e)^i x · (ad e)^j y`.
* `pow_mul_eq_sum`: `e^l x = ∑_{i ≤ l} C(l,i) ((ad e)^i x) e^{l-i}`. If `(ad e)^N x = 0`, the terms with `i ≥ N`
  vanish, so `e^{k+N} x = x' e^k` with an operator `x'` (`pow_add_mul_eq`). This is the Ore condition.
* `adNil e`: **the subalgebra of the operators on which `ad e` is locally nilpotent.** It contains `e`.
* `oreSet_powersSet`: **the powers of `e` form a left Ore set** in `adNil e`. So Mathlib's `OreLocalization` gives the
  localization `M[e⁻¹]` as a module over `adNil e`, and the operators of `adNil e` extend to it.

*Proof.* The operators `x ↦ e x`, `x ↦ x e` commute, and the first is the second plus `ad e`. The binomial theorem for
the commuting operators `ad e` and `x ↦ x e` gives `pow_mul_eq_sum`. The Leibniz rule is proved by induction on `n`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Twisting

open Finset

variable {R M : Type*} [Field R] [AddCommGroup M] [Module R M]

/-- **The adjoint action** `x ↦ e x - x e` of an operator `e` on the operators. -/
def adOp (e : Module.End R M) : Module.End R M →ₗ[R] Module.End R M :=
  LinearMap.mulLeft R e - LinearMap.mulRight R e

/-- The commutator with `e`: `ad_e x = e x - x e`. -/
theorem adOp_apply (e x : Module.End R M) : adOp e x = e * x - x * e := rfl

/-- The adjoint action is a derivation of the products. -/
theorem adOp_mul (e x y : Module.End R M) : adOp e (x * y) = adOp e x * y + x * adOp e y := by
  simp only [adOp_apply]
  noncomm_ring

/-- **The Leibniz rule** for the powers of the adjoint action. -/
theorem adOp_pow_mul (e x y : Module.End R M) (n : ℕ) :
    (adOp e ^ n) (x * y) = ∑ ij ∈ antidiagonal n, n.choose ij.1 • ((adOp e ^ ij.1) x * (adOp e ^ ij.2) y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (fun i j => (adOp e ^ i) x * (adOp e ^ j) y) n, pow_succ',
      mul_apply_eq_comp, ih, map_sum]
    simp only [map_nsmul, adOp_mul, nsmul_add, sum_add_distrib, pow_succ', mul_apply_eq_comp]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun ij hij => ?_
    rw [mem_antidiagonal] at hij
    rw [Nat.choose_symm_of_eq_add hij.symm]

/-- If `(ad e)^N x = 0`, then `(ad e)^i x = 0` for all `i ≥ N`. -/
theorem adOp_pow_eq_zero_of_le {e x : Module.End R M} {N i : ℕ} (hx : (adOp e ^ N) x = 0) (hi : N ≤ i) :
    (adOp e ^ i) x = 0 := by
  rw [← Nat.sub_add_cancel hi, pow_add, mul_apply_eq_comp, hx, map_zero]

/-- If `(ad e)^N x = 0` and `(ad e)^N' y = 0`, then `(ad e)^(N + N') (x y) = 0`. -/
theorem adOp_pow_mul_eq_zero {e x y : Module.End R M} {N N' : ℕ} (hx : (adOp e ^ N) x = 0)
    (hy : (adOp e ^ N') y = 0) : (adOp e ^ (N + N')) (x * y) = 0 := by
  rw [adOp_pow_mul]
  refine sum_eq_zero fun ij hij => ?_
  rw [mem_antidiagonal] at hij
  rcases le_or_gt N ij.1 with h | h
  · rw [adOp_pow_eq_zero_of_le hx h, zero_mul, smul_zero]
  · rw [adOp_pow_eq_zero_of_le hy (by omega), mul_zero, smul_zero]

/-- The operators `x ↦ x e` and `ad e` commute. -/
theorem commute_adOp_mulRight (e : Module.End R M) : Commute (adOp e) (LinearMap.mulRight R e) := by
  ext x : 1
  simp only [mul_apply_eq_comp, adOp_apply, LinearMap.mulRight_apply]
  noncomm_ring

/-- **Moving powers of `e` to the right**: `e^l x = ∑_{i ≤ l} C(l,i) ((ad e)^i x) e^{l-i}`. -/
theorem pow_mul_eq_sum (e x : Module.End R M) (l : ℕ) :
    e ^ l * x = ∑ ij ∈ antidiagonal l, l.choose ij.1 • ((adOp e ^ ij.1) x * e ^ ij.2) := by
  have h : LinearMap.mulLeft R e = adOp e + LinearMap.mulRight R e := by
    rw [adOp, sub_add_cancel]
  have h1 := congrArg (fun f => f x) ((commute_adOp_mulRight e).add_pow' l)
  simp only [← h, LinearMap.pow_mulLeft, LinearMap.mulLeft_apply] at h1
  rw [h1, LinearMap.sum_apply]
  refine sum_congr rfl fun ij _ => ?_
  rw [LinearMap.smul_apply, ((commute_adOp_mulRight e).pow_pow ij.1 ij.2).eq, mul_apply_eq_comp,
    LinearMap.pow_mulRight, LinearMap.mulRight_apply]

/-- **The Ore condition for the powers of `e`**: if `(ad e)^N x = 0`, then `e^{k+N} x = x' e^k`, where
`x' = ∑_{i < N} C(k+N, i) ((ad e)^i x) e^{N-i}`. -/
theorem pow_add_mul_eq {e x : Module.End R M} {N : ℕ} (hx : (adOp e ^ N) x = 0) (k : ℕ) :
    e ^ (k + N) * x =
      (∑ i ∈ range N, (k + N).choose i • ((adOp e ^ i) x * e ^ (N - i))) * e ^ k := by
  rw [pow_mul_eq_sum, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_mul]
  rw [← sum_range_add_sum_Ico _ (show N ≤ k + N + 1 by omega)]
  rw [sum_eq_zero (s := Ico N (k + N + 1)) fun i hi => by
    rw [adOp_pow_eq_zero_of_le hx (mem_Ico.mp hi).1, zero_mul, smul_zero], add_zero]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [smul_mul_assoc, mul_assoc, ← pow_add, show N - i + k = k + N - i by omega]

/-- If `x e^k = 0`, then `e^{k+N} x = 0`, where `(ad e)^N x = 0`. -/
theorem pow_add_mul_eq_zero {e x : Module.End R M} {N k : ℕ} (hx : (adOp e ^ N) x = 0)
    (hk : x * e ^ k = 0) : e ^ (k + N) * x = 0 := by
  -- all operators `(ad e)^i x` are annihilated by `e^m` from the right for `m ≥ k`
  have h : ∀ i m, k ≤ m → (adOp e ^ i) x * e ^ m = 0 := by
    intro i
    induction i with
    | zero =>
      intro m hm
      rw [pow_zero, one_apply_eq_self, ← Nat.add_sub_cancel' hm, pow_add, ← mul_assoc, hk, zero_mul]
    | succ i ih =>
      intro m hm
      rw [pow_succ', mul_apply_eq_comp, adOp_apply, sub_mul, mul_assoc, ih m hm, mul_zero, mul_assoc,
        ← pow_succ', ih (m + 1) (by omega), sub_zero]
  rw [pow_add_mul_eq hx k, sum_mul]
  refine sum_eq_zero fun i _ => ?_
  rw [smul_mul_assoc, mul_assoc, ← pow_add, h i _ (by omega), smul_zero]

/-! ### The subalgebra and the Ore set -/

/-- **The operators on which `ad e` is locally nilpotent.** They form a subalgebra, which contains `e`. -/
def adNil (e : Module.End R M) : Subalgebra R (Module.End R M) where
  carrier := {x | ∃ N : ℕ, (adOp e ^ N) x = 0}
  mul_mem' := by
    rintro x y ⟨N, hx⟩ ⟨N', hy⟩
    exact ⟨N + N', adOp_pow_mul_eq_zero hx hy⟩
  add_mem' := by
    rintro x y ⟨N, hx⟩ ⟨N', hy⟩
    exact ⟨N + N', by rw [map_add, adOp_pow_eq_zero_of_le hx (by omega), adOp_pow_eq_zero_of_le hy (by omega),
      add_zero]⟩
  algebraMap_mem' c := ⟨1, by
    rw [pow_one, adOp_apply, Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
      sub_self]⟩

/-- An operator belongs to `adNil e` if and only if some power of `ad_e` annihilates it. -/
theorem mem_adNil {e x : Module.End R M} : x ∈ adNil e ↔ ∃ N : ℕ, (adOp e ^ N) x = 0 := Iff.rfl

/-- The operator `e` belongs to `adNil e`. -/
theorem self_mem_adNil (e : Module.End R M) : e ∈ adNil e := ⟨1, by rw [pow_one, adOp_apply, sub_self]⟩

/-- The subalgebra is stable under `ad e`. -/
theorem adOp_mem_adNil {e x : Module.End R M} (hx : x ∈ adNil e) : adOp e x ∈ adNil e := by
  obtain ⟨N, hN⟩ := hx
  exact ⟨N, by rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp, hN, map_zero]⟩

/-- The iterated commutators `ad_e^i x` of an operator `x ∈ adNil e` belong to `adNil e`. -/
theorem adOp_pow_mem_adNil {e x : Module.End R M} (hx : x ∈ adNil e) (i : ℕ) : (adOp e ^ i) x ∈ adNil e := by
  induction i with
  | zero => simpa using hx
  | succ i ih => rw [pow_succ', mul_apply_eq_comp]; exact adOp_mem_adNil ih

/-- An operator that commutes with `e` belongs to `adNil e`. -/
theorem mem_adNil_of_commute {e x : Module.End R M} (h : Commute e x) : x ∈ adNil e :=
  ⟨1, by rw [pow_one, adOp_apply, h.eq, sub_self]⟩

variable (e : Module.End R M)

/-- The element `e` of the subalgebra `adNil e`. -/
abbrev adNilSelf : adNil e := ⟨e, self_mem_adNil e⟩

/-- The powers of `e` in the subalgebra `adNil e`. -/
abbrev powersSet : Submonoid (adNil e) := Submonoid.powers (adNilSelf e)

/-- The exponent of an element of `powersSet e`. -/
def powExp (s : powersSet e) : ℕ := Classical.choose ((Submonoid.mem_powers_iff _ _).mp s.2)

/-- An element of `powersSet e` is the power of `e` with its exponent. -/
theorem pow_powExp (s : powersSet e) : adNilSelf e ^ powExp e s = s :=
  Classical.choose_spec ((Submonoid.mem_powers_iff _ _).mp s.2)

/-- An element of `powersSet e` is the power of `e` with its exponent, as an operator on `M`. -/
theorem coe_pow_powExp (s : powersSet e) : e ^ powExp e s = ((s : adNil e) : Module.End R M) := by
  rw [← pow_powExp e s, SubmonoidClass.coe_pow]

variable {e} in
/-- A number `N` with `(ad e)^N x = 0`, chosen for every element `x` of `adNil e`. It need not be the smallest one. -/
def nilOrd (x : adNil e) : ℕ := Classical.choose x.2

/-- The power `(ad e)^N` with the chosen number `N = nilOrd x` annihilates `x`. -/
theorem adOp_pow_nilOrd (x : adNil e) : (adOp e ^ nilOrd x) (x : Module.End R M) = 0 := Classical.choose_spec x.2

/-- The Ore numerator `∑_{i < N} C(k+N, i) ((ad e)^i x) e^{N-i}`. -/
def oreNumAd (x : adNil e) (k : ℕ) : adNil e :=
  ∑ i ∈ range (nilOrd x), (k + nilOrd x).choose i •
    (⟨(adOp e ^ i) x, adOp_pow_mem_adNil x.2 i⟩ * adNilSelf e ^ (nilOrd x - i))

/-- The numerator of the Ore formula as an operator on `M`. -/
theorem coe_oreNumAd (x : adNil e) (k : ℕ) : ((oreNumAd e x k : adNil e) : Module.End R M) =
    ∑ i ∈ range (nilOrd x), (k + nilOrd x).choose i • ((adOp e ^ i) x * e ^ (nilOrd x - i)) := by
  simp [oreNumAd]

/-- **The powers of `e` form a left Ore set in `adNil e`.** -/
instance oreSet_powersSet : OreLocalization.OreSet (powersSet e) where
  ore_right_cancel r₁ r₂ s h := by
    -- `(r₁ - r₂) e^k = 0` implies `e^{k+N} (r₁ - r₂) = 0`
    refine ⟨⟨adNilSelf e ^ (powExp e s + nilOrd (r₁ - r₂)), Submonoid.pow_mem _ (Submonoid.mem_powers _) _⟩, ?_⟩
    have hk : ((r₁ - r₂ : adNil e) : Module.End R M) * e ^ powExp e s = 0 := by
      rw [coe_pow_powExp, Subalgebra.coe_sub, sub_mul, ← Subalgebra.coe_mul, ← Subalgebra.coe_mul, h, sub_self]
    have h0 := pow_add_mul_eq_zero (adOp_pow_nilOrd e (r₁ - r₂)) hk
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow, Subalgebra.coe_sub, mul_sub] at h0 ⊢
    exact sub_eq_zero.mp h0
  oreNum x s := oreNumAd e x (powExp e s)
  oreDenom x s := ⟨adNilSelf e ^ (powExp e s + nilOrd x), Submonoid.pow_mem _ (Submonoid.mem_powers _) _⟩
  ore_eq x s := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow, coe_oreNumAd]
    rw [← coe_pow_powExp]
    exact pow_add_mul_eq (adOp_pow_nilOrd e x) (powExp e s)


/-- The Ore numerator `∑_{i < N} C(k+N, i) ((ad e)^i x) e^{N-i}` for a given `N`, as an element of `adNil e`. -/
def oreNumOf (x : adNil e) (N k : ℕ) : adNil e :=
  ∑ i ∈ range N, (k + N).choose i • (⟨(adOp e ^ i) x, adOp_pow_mem_adNil x.2 i⟩ * adNilSelf e ^ (N - i))

/-- The numerator of the Ore formula with the exponent `N` as an operator on `M`. -/
theorem coe_oreNumOf (x : adNil e) (N k : ℕ) : ((oreNumOf e x N k : adNil e) : Module.End R M) =
    ∑ i ∈ range N, (k + N).choose i • ((adOp e ^ i) x * e ^ (N - i)) := by
  simp [oreNumOf]

/-- **The Ore relation in `adNil e`**: if `(ad e)^N x = 0`, then `e^{k+N} x = x' e^k` with `x' = oreNumOf e x N k`. -/
theorem pow_add_mul_eq_oreNumOf {x : adNil e} {N : ℕ} (hx : (adOp e ^ N) (x : Module.End R M) = 0) (k : ℕ) :
    adNilSelf e ^ (k + N) * x = oreNumOf e x N k * adNilSelf e ^ k := by
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow, coe_oreNumOf]
  exact pow_add_mul_eq hx k

end W1Infinity.BRST.Twisting
