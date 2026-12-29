module

public import W1Infinity.Calogero.MiuraOperators
public import W1Infinity.Degenerate.LineEnds

import W1Infinity.Yangian.ModuleMiura
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Miura operators as insertions

Let `t₀, t₁, …` be a Miura family of `W_{1+∞}` with the parameters `a = -ε`, `b = σ₃/ε`, `λ`. On every module the Miura
operator is

`M(x) = ∑ₛ tₛ(x) (a∂)^(λ-s) = ∑_{i, s} (tₛ)₍₋ᵢ₋₁₎ xⁱ (a∂)^(λ-s)`.

Its coefficients are the operators `(tₛ)₍₋ᵢ₋₁₎` (`miuraOp`), and functions of `x` and derivatives act on it from both
sides, by the composition of pseudo-differential operators. The data `miuraLine` contain these two actions in the
basis `xⁱ (a∂)^(λ-s)`, `i ∈ ℤ`, `s ∈ ℕ`:

* `xⁿ M` has the coefficients `M_{i-n,s}`,
* `M xⁿ` has the coefficients `∑ₖ C(λ-s+k, k) aᵏ n(n-1)⋯(n-k+1) M_{i-n+k,s-k}`,
* `a(∂²M - M∂²)` has the coefficients `a(i+1)(i+2) M_{i+2,s} + 2(i+1) M_{i+1,s+1}`.

**Theorem** (`isInsertion_miuraOp`, and `isInsertion_miuraField` for the three Miura operators of `W_{1+∞}`): a Miura
operator is an insertion with both actions, on every module of `W_{1+∞}` at every level. So all three sorts of lines
satisfy the same condition, and `IsInsertion.family` applies to products in which they are mixed. This is the
condition (3.2) of Gaiotto and Rapčák, arXiv:2012.04118, for the generators `t₀,ₙ` and `t₂,₀`. For the Miura operator
of one boson of the same kind, applied to the vacuum, they verify it in (3.10), and in §3.4 they expect it in general.
Gaiotto, Rapčák and Zhou, arXiv:2309.16929, Theorem 16, prove it for Miura operators of one kind, for all elements of
their algebra `𝖸` and every matrix rank.

*Proof.* The zero mode of `V` gives `:∂J M: + :M ∂J:` with the normal ordering of `IsMiura.spin3_sum`. Its modes are
`∑ₘ (m+1) (J₋ₘ₋₂ (xᵐM + Mxᵐ) - (x^{-m-2}M + Mx^{-m-2}) J_m)`, up to the factor `-b`. The quadratic part of `energyOp`
gives `∑ₘ (m+1) (J₋ₘ₋₂ (xᵐM - Mxᵐ) + (x^{-m-2}M - Mx^{-m-2}) J_m)` with the same factor. In the sum the terms with
`J₋ₘ₋₂ Mxᵐ` and with `x^{-m-2}M J_m` cancel. -/

@[expose] public section

noncomputable section

namespace W1Infinity.Degenerate

open Calogero
open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra W1Inf Filter
open W1Infinity.Algebra hiding invFact
open Finset (range)

section Data

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The coefficients of `M xⁿ`, on the test functions. -/
def miuraRight (a lam : R) (n : ℤ) : Module.End R (ℤ × ℕ →₀ R) :=
  Finsupp.linearCombination R fun x : ℤ × ℕ => ∑ k ∈ range (x.2 + 1),
    Finsupp.single (x.1 - n + k, x.2 - k) (a ^ k * genChoose (lam - x.2 + k) k * descPoch (n : R) k)

/-- The coefficients of `a(∂²M - M∂²)`, on the test functions. -/
def miuraKinetic (a : R) : Module.End R (ℤ × ℕ →₀ R) :=
  Finsupp.linearCombination R fun x : ℤ × ℕ => Finsupp.single (x.1 + 2, x.2) (a * (((x.1 : R) + 1) * ((x.1 : R) + 2))) +
    Finsupp.single (x.1 + 1, x.2 + 1) (2 * ((x.1 : R) + 1))

/-- **The data of a Miura operator** `∑ₛ tₛ(x) (a∂)^(λ-s)`, a line that crosses the surface. The number `ε'` is
`-1/a`. -/
def miuraLine (a ε' lam : R) : LineData R (ℤ × ℕ →₀ R) where
  left n := ε' • Finsupp.lmapDomain R R fun x : ℤ × ℕ => (x.1 - n, x.2)
  right n := ε' • miuraRight a lam n
  kinetic := miuraKinetic a
  potential := 0

end Data

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ : R} (M : Type*) [AddCommGroup M] [Module R M]
  [VertexModule R (W1Inf R ε₁ ε₂ ψ) M]

/-- **The Miura operator** with the coefficients `t₀, t₁, …` on a module: the coefficient of `xⁱ (a∂)^(λ-s)` is the mode
`(tₛ)₍₋ᵢ₋₁₎`. -/
def miuraOp (t : ℕ → W1Inf R ε₁ ε₂ ψ) : (ℤ × ℕ →₀ R) →ₗ[R] M →ₗ[R] M :=
  fieldOp fun x => VertexModule.act (R := R) (-x.1 - 1) (t x.2)

/-- `C(y, k) x(x-1)⋯(x-k+1) = y(y-1)⋯(y-k+1) C(x, k)`. -/
theorem genChoose_mul_descPoch (x y : R) (k : ℕ) : genChoose y k * descPoch x k = genChoose x k * descPoch y k := by
  rw [← invFact_mul_descPoch, ← invFact_mul_descPoch]
  ring

variable {M} {a b ε' lam : R} {t : ℕ → W1Inf R ε₁ ε₂ ψ}

/-- **Miura operators are insertions**, on every module of `W_{1+∞}`. -/
theorem isInsertion_miuraOp (h : IsMiura (J ε₁ ε₂ ψ) (spin3 ε₁ ε₂ ψ) a b lam t) (ha : ε' * a = -1)
    (hb : b = sigma₃ ε₁ ε₂ * ε') : IsInsertion ε₁ ε₂ ψ (miuraLine a ε' lam) (miuraOp M t) := by
  -- the coefficients of the operators `xⁿM` and `Mxⁿ`
  let c : ℤ → ℕ → M → M := fun i s v => VertexModule.act (R := R) (-i - 1) (t s) v
  let r : ℤ → ℤ → ℕ → M → M := fun n i s v => ∑ k ∈ range (s + 1),
    (a ^ k * genChoose (lam - s + k) k * descPoch (n : R) k) • c (i - n + k) (s - k) v
  have hO : ∀ i s v, miuraOp M t (Finsupp.single (i, s) 1) v = c i s v := fun i s v => by
    simp only [miuraOp, fieldOp_single, one_smul, c]
  have hL : ∀ n i s v, miuraOp M t ((miuraLine a ε' lam).left n (Finsupp.single (i, s) 1)) v = ε' • c (i - n) s v :=
    fun n i s v => by
      simp [miuraLine, miuraOp, c]
  have hR : ∀ n i s v, miuraOp M t ((miuraLine a ε' lam).right n (Finsupp.single (i, s) 1)) v = ε' • r n i s v :=
    fun n i s v => by
      simp [miuraLine, miuraRight, miuraOp, c, r, LinearMap.sum_apply]
  -- the commutator with the current
  have hJ : ∀ n i s v, modeJ ε₁ ε₂ ψ M n (c i s v) = c i s (modeJ ε₁ ε₂ ψ M n v) - (ε' • c (i - n) s v - ε' • r n i
      s v) := by
    intro n i s v
    have h1 := VertexModule.comm_formula (R := R) (J ε₁ ε₂ ψ) (t s) v n (-i - 1)
    rw [finiteSum_eq_sum_range (N := s + 1) fun j hj => by
      rw [h.current_nat, ite_eq_left (Or.inr (by omega)), zero_smul, map_zero, LinearMap.zero_apply, smul_zero]] at h1
    refine h1.trans ?_
    rw [sub_eq_add_neg (c i s _)]
    refine congrArg (fun x => VertexModule.act (R := R) (-i - 1) (t s) (modeJ ε₁ ε₂ ψ M n v) + x) ?_
    simp only [r]
    rw [Finset.sum_range_succ', Finset.sum_range_succ', h.current_nat, ite_eq_left (Or.inl rfl), zero_smul, map_zero,
      LinearMap.zero_apply, smul_zero, add_zero]
    have e0 : (a ^ 0 * genChoose (lam - s + ((0 : ℕ) : R)) 0 * descPoch (n : R) 0) • c (i - n + ((0 : ℕ) : ℤ)) (s -
        0) v =
        c (i - n) s v := by
      simp [genChoose_zero_right, descPoch]
    rw [e0, smul_add, sub_add_cancel_right, neg_neg, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    rw [h.current_nat, ite_eq_right (by omega), Nat.add_sub_cancel, map_smul, LinearMap.smul_apply, smul_smul,
        smul_smul]
    have e1 : n + (-i - 1) - ((k + 1 : ℕ) : ℤ) = -(i - n + ((k + 1 : ℕ) : ℤ)) - 1 := by ring
    have e2 := genChoose_mul_descPoch (n : R) (lam - s + ((k + 1 : ℕ) : R)) (k + 1)
    simp only [c]
    rw [e1]
    congr 1
    rw [pow_succ]
    linear_combination a ^ k * e2 - a ^ k * genChoose (lam - s + ((k + 1 : ℕ) : R)) (k + 1) *
      descPoch (n : R) (k + 1) * ha
  rw [isInsertion_iff_single]
  refine ⟨fun n x v => ?_, fun x v => ?_⟩
  · obtain ⟨i, s⟩ := x
    rw [hO, hO, hL, hR, hJ]
  obtain ⟨i, s⟩ := x
  -- a common bound for the modes
  obtain ⟨K₁, h1⟩ := smooth_modeJ ε₁ ε₂ ψ M v
  obtain ⟨K₂, h2⟩ := smooth_modeJ ε₁ ε₂ ψ M (c i s v)
  choose B hB using fun u : ℕ => VertexModule.truncation (R := R) (t u) v
  filter_upwards [eventually_ge_atTop (K₁ + K₂ + (range (s + 1)).sup B + i.natAbs + s + 2)] with K hK
  have hv : ∀ m : ℕ, K ≤ m → modeJ ε₁ ε₂ ψ M m v = 0 := fun m hm => h1 _ (by omega)
  have hv' : ∀ m : ℕ, K ≤ m → modeJ ε₁ ε₂ ψ M m (c i s v) = 0 := fun m hm => h2 _ (by omega)
  -- the normally ordered products
  have cut : ∀ u ∈ range (s + 1), VertexModule.act (R := R) (-i - 1)
      (prod (𝕜 := R) (-1) ((T (𝕜 := R))^[u + 1] (J ε₁ ε₂ ψ)) (t (s - u))) v = ∑ m ∈ range K, ((m : R) + 1) •
        (descPoch (m : R) u • modeJ ε₁ ε₂ ψ M (-(m : ℤ) - 2) (c (i - m + u) (s - u) v) -
          descPoch ((-(m : ℤ) - 2 : ℤ) : R) u • c (i - (-(m : ℤ) - 2) + u) (s - u) (modeJ ε₁ ε₂ ψ M m v)) := by
    intro u hu
    have hB' : ∀ m : ℕ, K + 1 ≤ m → VertexModule.act (R := R) (-i - 1 - (u + 1) + m) (t (s - u)) v = 0 := fun m hm =>
      hB _ _ (by
        have h3 := Finset.le_sup (f := B) (show s - u ∈ range (s + 1) by rw [Finset.mem_range]; omega)
        have h4 := Finset.mem_range.mp hu
        omega)
    have h3 := ModuleMiura.normal_cut (u + 1) (J ε₁ ε₂ ψ) (t (s - u)) v (n := -i - 1) (p := -i - 1 - (u + 1))
      (K := K + 1) (by push_cast; ring) (fun m hm => h1 _ (by omega)) hB'
    rw [h3, Finset.sum_range_succ', Finset.sum_range_succ, Finset.sum_range_succ]
    have z1 : ∀ m : ℕ, K ≤ m → VertexModule.act (R := R) (m : ℤ) (J ε₁ ε₂ ψ) v = 0 := hv
    rw [z1 K le_rfl, z1 (K + 1) (by omega), map_zero, map_zero, smul_zero, smul_zero, add_zero, add_zero,
      Nat.cast_zero, descPoch_succ_left (0 : R), zero_mul, zero_smul, add_zero, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have e1 : descPoch ((m + 1 : ℕ) : R) (u + 1) = ((m : R) + 1) * descPoch (m : R) u := by
      rw [descPoch_succ_left, Nat.cast_succ, add_sub_cancel_right]
    have e2 : descPoch (-(m : R) - 1) (u + 1) = -(((m : R) + 1) * descPoch ((-(m : ℤ) - 2 : ℤ) : R) u) := by
      rw [descPoch_succ_left]
      push_cast
      rw [show -(m : R) - 1 - 1 = -m - 2 by ring]
      ring
    rw [e1, e2]
    simp only [c, modeJ]
    rw [show (-1 : ℤ) - ((m + 1 : ℕ) : ℤ) = -m - 2 by push_cast; ring,
      show -i - 1 - ((u : ℤ) + 1) + ((m + 1 : ℕ) : ℤ) = -(i - m + u) - 1 by push_cast; ring,
      show -i - 1 - ((u : ℤ) + 1) - 1 - m = -(i - (-(m : ℤ) - 2) + u) - 1 by ring]
    module
  -- a sum with the first term counted twice
  have twice : ∀ (n i : ℤ) (F : M →ₗ[R] M) (w : M), ∑ u ∈ range (s + 1), ((if u = 0 then 2 else 1) * b *
      (a ^ u * genChoose (lam - s + u) u) * descPoch (n : R) u) • F (c (i - n + u) (s - u) w) =
        b • (F (c (i - n) s w) + F (r n i s w)) := fun n i F w => by
    have t0 : ∀ y : M, ((if (0 : ℕ) = 0 then (2 : R) else 1) * b * (a ^ 0 * genChoose (lam - s + ((0 : ℕ) : R)) 0) *
        descPoch (n : R) 0) • y = (2 * b) • y := fun y => by simp [genChoose_zero_right]
    have t1 : ∀ y : M, (a ^ 0 * genChoose (lam - s + ((0 : ℕ) : R)) 0 * descPoch (n : R) 0) • y = y := fun y => by
      simp [genChoose_zero_right]
    simp only [r]
    rw [Finset.sum_range_succ', Finset.sum_range_succ', t0, t1, Nat.cast_zero, add_zero, Nat.sub_zero, map_add, map_sum,
      smul_add, smul_add, Finset.smul_sum]
    have t2 : ∀ u ∈ range s, ((if u + 1 = 0 then (2 : R) else 1) * b * (a ^ (u + 1) *
        genChoose (lam - s + ((u + 1 : ℕ) : R)) (u + 1)) * descPoch (n : R) (u + 1)) •
          F (c (i - n + ((u + 1 : ℕ) : ℤ)) (s - (u + 1)) w) = b • F ((a ^ (u + 1) *
            genChoose (lam - s + ((u + 1 : ℕ) : R)) (u + 1) * descPoch (n : R) (u + 1)) •
              c (i - n + ((u + 1 : ℕ) : ℤ)) (s - (u + 1)) w) := fun u _ => by
      rw [ite_eq_right (Nat.succ_ne_zero u), map_smul, smul_smul]
      congr 1
      ring
    rw [Finset.sum_congr rfl t2]
    module
  -- the kinetic term
  have hkin : miuraOp M t ((miuraLine a ε' lam).kinetic (Finsupp.single (i, s) 1)) v =
      VertexModule.act (R := R) (-i - 1) ((2 : R) • T (𝕜 := R) (t (s + 1)) + a • T (𝕜 := R) (T (𝕜 := R) (t s))) v := by
    have e : miuraOp M t ((miuraLine a ε' lam).kinetic (Finsupp.single (i, s) 1)) v =
        (a * (((i : R) + 1) * ((i : R) + 2))) • c (i + 2) s v + (2 * ((i : R) + 1)) • c (i + 1) (s + 1) v := by
      simp [miuraLine, miuraKinetic, miuraOp, c]
    rw [e, map_add, LinearMap.add_apply, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      VertexModule.act_T, VertexModule.act_T, VertexModule.act_T]
    simp only [c]
    rw [show -i - 1 - 1 = -(i + 1) - 1 by ring, show -(i + 1) - 1 - 1 = -(i + 2) - 1 by ring]
    push_cast
    module
  -- the zero mode of the field of spin three
  have hV : modeV ε₁ ε₂ ψ M (-2) (c i s v) = c i s (modeV ε₁ ε₂ ψ M (-2) v) +
      miuraOp M t ((miuraLine a ε' lam).kinetic (Finsupp.single (i, s) 1)) v - ∑ m ∈ range K, ((m : R) + 1) •
        (b • (modeJ ε₁ ε₂ ψ M (-(m : ℤ) - 2) (c (i - m) s v) + modeJ ε₁ ε₂ ψ M (-(m : ℤ) - 2) (r m i s v)) -
          b • (c (i - (-(m : ℤ) - 2)) s (modeJ ε₁ ε₂ ψ M m v) + r (-(m : ℤ) - 2) i s (modeJ ε₁ ε₂ ψ M m v))) := by
    have h3 := VertexModule.comm_formula_nat (R := R) (spin3 ε₁ ε₂ ψ) (t s) v 0 (-i - 1)
    rw [Finset.sum_range_one, Nat.choose_self, Nat.cast_one, one_smul, Nat.cast_zero, zero_add, sub_zero, h.spin3_sum,
      map_sub, LinearMap.sub_apply, ← hkin, map_sum, LinearMap.sum_apply] at h3
    refine h3.trans ?_
    rw [← add_sub_assoc]
    refine congrArg (fun x => c i s (modeV ε₁ ε₂ ψ M (-2) v) +
      miuraOp M t ((miuraLine a ε' lam).kinetic (Finsupp.single (i, s) 1)) v - x) ?_
    have h4 : ∀ u ∈ range (s + 1), VertexModule.act (R := R) (-i - 1) (((if u = 0 then 2 else 1) * b * (a ^ u *
        genChoose (lam - s + u) u)) • prod (𝕜 := R) (-1) ((T (𝕜 := R))^[u + 1] (J ε₁ ε₂ ψ)) (t (s - u))) v =
        ∑ m ∈ range K, ((m : R) + 1) • (((if u = 0 then 2 else 1) * b * (a ^ u * genChoose (lam - s + u) u) *
          descPoch ((m : ℤ) : R) u) • modeJ ε₁ ε₂ ψ M (-(m : ℤ) - 2) (c (i - m + u) (s - u) v) -
            ((if u = 0 then 2 else 1) * b * (a ^ u * genChoose (lam - s + u) u) *
              descPoch ((-(m : ℤ) - 2 : ℤ) : R) u) • LinearMap.id (R := R)
                (c (i - (-(m : ℤ) - 2) + u) (s - u) (modeJ ε₁ ε₂ ψ M m v))) := fun u hu => by
      rw [map_smul, LinearMap.smul_apply, cut u hu, Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Int.cast_natCast, LinearMap.id_apply]
      module
    rw [Finset.sum_congr rfl h4, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.smul_sum, Finset.sum_sub_distrib, twice, twice]
    rfl
  -- the quadratic part
  have hq : ∀ {w : M}, (∀ m : ℕ, K ≤ m → modeJ ε₁ ε₂ ψ M m w = 0) →
      ∑ᶠ m : ℕ, ((m : R) + 1) • modeJ ε₁ ε₂ ψ M (-2 - m) (modeJ ε₁ ε₂ ψ M m w) =
        ∑ m ∈ range K, ((m : R) + 1) • modeJ ε₁ ε₂ ψ M (-(m : ℤ) - 2) (modeJ ε₁ ε₂ ψ M m w) := fun hw => by
    rw [finsum_eq_sum_of_support_subset (s := range K)]
    · exact Finset.sum_congr rfl fun m _ => by rw [show (-2 : ℤ) - m = -m - 2 by ring]
    · intro m hm
      by_contra hc
      exact hm (by dsimp only; rw [hw m (by simpa using hc), map_zero, smul_zero])
  have hadd : ∀ x y : M, c i s (x + y) = c i s x + c i s y := fun x y => map_add _ _ _
  have hsmul : ∀ (e : R) (x : M), c i s (e • x) = e • c i s x := fun e x => map_smul _ _ _
  have hsum : ∀ f : ℕ → M, c i s (∑ m ∈ range K, f m) = ∑ m ∈ range K, c i s (f m) := fun f => map_sum _ _ _
  rw [hO, hO, energyOp_apply, energyOp_apply, hV, hq hv, hq hv', hadd, hsmul, hsum]
  simp only [hsmul, hL, hR]
  have key : ∀ m : ℕ, ((m : R) + 1) • (miuraOp M t ((miuraLine a ε' lam).potential m (Finsupp.single (i, s) 1)) v -
      (2 * sigma₃ ε₁ ε₂) • (modeJ ε₁ ε₂ ψ M (-(m : ℤ) - 2) (ε' • c (i - m) s v) -
        ε' • r (-(m : ℤ) - 2) i s (modeJ ε₁ ε₂ ψ M m v))) =
      sigma₃ ε₁ ε₂ • ((m : R) + 1) • modeJ ε₁ ε₂ ψ M (-(m : ℤ) - 2) (modeJ ε₁ ε₂ ψ M m (c i s v)) -
        sigma₃ ε₁ ε₂ • ((m : R) + 1) • c i s (modeJ ε₁ ε₂ ψ M (-(m : ℤ) - 2) (modeJ ε₁ ε₂ ψ M m v)) -
          ((m : R) + 1) • (b • (modeJ ε₁ ε₂ ψ M (-(m : ℤ) - 2) (c (i - m) s v) +
            modeJ ε₁ ε₂ ψ M (-(m : ℤ) - 2) (r m i s v)) -
              b • (c (i - (-(m : ℤ) - 2)) s (modeJ ε₁ ε₂ ψ M m v) + r (-(m : ℤ) - 2) i s (modeJ ε₁ ε₂ ψ M m v))) :=
    fun m => by
      have h5 : miuraOp M t ((miuraLine a ε' lam).potential m (Finsupp.single (i, s) 1)) v = 0 := by simp [miuraLine]
      rw [h5, hJ m i s v, map_sub, map_sub, hJ (-(m : ℤ) - 2) i s, hb]
      simp only [map_smul]
      module
  rw [Finset.sum_congr rfl fun m _ => key m, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.smul_sum,
    Finset.smul_sum]
  abel

/-- **The three Miura operators of `W_{1+∞}` are insertions**, on every module at every level: for the direction `k` the
operator `∑ₛ t⁽ᵏ⁾ₛ(x) (-εₖ∂)^(λₖ-s)` is a line with the parameter `εₖ` that crosses the surface. -/
theorem isInsertion_miuraField (ε : Fin 3 → R) (hε : ∑ i, ε i = 0) (ψ : R) (k : Fin 3) {ε' : R} (h : ε' * ε k = 1)
    (M : Type*) [AddCommGroup M] [Module R M] [VertexModule R (W1Inf R (ε 0) (ε 1) ψ) M] :
    IsInsertion (ε 0) (ε 1) ψ (miuraLine (-ε k) ε' (exponent ε ψ k)) (miuraOp M (miuraField ε hε ψ k)) := by
  refine isInsertion_miuraOp (isMiura_miuraField ε hε ψ k) (by linear_combination -h) ?_
  have e : sigma₃ (ε 0) (ε 1) = ∏ i, ε i := by
    rw [Fin.sum_univ_three] at hε
    rw [Fin.prod_univ_three, sigma₃, eps₃]
    linear_combination (-(ε 0 * ε 1)) * hε
  rw [e, ← mul_rot ε k]
  linear_combination (-(ε (rot k 0) * ε (rot k 1))) * h

end W1Infinity.Degenerate
