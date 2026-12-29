module

public import W1Infinity.Yangian.Particles.CurrentActions
public import W1Infinity.FormalCalculus.LaurentOperators

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Functions of a point with values in a module

Let the algebra of M2 branes act on a module `M` by `E` and `J_n`, together with creation operators (`IsCurrentAction`).
This file gives the action on the functions `x^s ∑ᵢ Ψᵢ xⁱ` with values in `M`, of which only finitely many powers have a
negative index `i`. The operators are

`E + ε∂² + 2σ₃ε⁻¹ ∑_{m ≥ 0} (m+1) xᵐ J₋ₘ₋₂` and `J_n + ε⁻¹xⁿ`

(`particleEnergy`, `particleCurrent`). The sum over `m` is finite in every coefficient.

**Theorem** (`IsCurrentAction.particle`). Let `ε` be a root of `ε³ + σ₂ε = σ₃`, that is one of `ε₁, ε₂, ε₃`. Then these
operators are again an action of the algebra of M2 branes with creation operators.

So particles of any kinds can be added one after the other. For the trivial module `M` this gives the representation of
Calogero type (2.15) of Gaiotto and Rapčák, arXiv:2012.04118, on the expansions of functions in the region
`|x₀| > |x₁| > ⋯`. For a module of `W_{1+∞}` it is the action by the mixed coproduct (2.43).

*Proof.* The relations of `IsParticle` are identities between power series in `x` with operators as coefficients. They
are compared coefficient by coefficient (`IsCurrentAction.isParticleData`, `IsCurrentAction.isParticle`). -/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Particles

open FormalCalculus Shifted
open Finset (range)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-! ### The series of creation operators -/

section Creation

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- The coefficients of the `r`-th derivative of the series `∑ₘ xᵐ J₋ₘ₋₁` of creation operators. -/
def creation (J : ℤ → Module.End R M) : ℕ → ℕ → Module.End R M
  | 0, m => J (-(m : ℤ) - 1)
  | r + 1, m => ((m : R) + 1) • creation J r (m + 1)

variable {J : ℤ → Module.End R M}

omit [Algebra ℚ R] in
/-- The coefficients of the series. -/
theorem creation_zero (m : ℕ) : creation J 0 m = J (-(m : ℤ) - 1) := rfl

omit [Algebra ℚ R] in
/-- The coefficients of the first derivative. -/
theorem creation_one (m : ℕ) : creation J 1 m = ((m : R) + 1) • J (-(m : ℤ) - 2) := by
  rw [creation, creation, show -((m + 1 : ℕ) : ℤ) - 1 = -m - 2 by push_cast; ring]

omit [Algebra ℚ R] in
/-- The coefficients of the second derivative. -/
theorem creation_two (m : ℕ) : creation J 2 m = (((m : R) + 1) * (m + 2)) • J (-(m : ℤ) - 3) := by
  rw [creation, creation_one, smul_smul, show -((m + 1 : ℕ) : ℤ) - 2 = -m - 3 by push_cast; ring]
  push_cast
  congr 1
  ring

omit [Algebra ℚ R] in
/-- The coefficients of the fourth derivative. -/
theorem creation_four (m : ℕ) :
    creation J 4 m = (((m : R) + 1) * (m + 2) * (m + 3) * (m + 4)) • J (-(m : ℤ) - 5) := by
  rw [creation, creation, creation_two, smul_smul, smul_smul,
    show -((m + 1 + 1 : ℕ) : ℤ) - 3 = -m - 5 by push_cast; ring]
  push_cast
  congr 1
  ring

omit [Algebra ℚ R] in
/-- An operator that commutes with the creation operators commutes with the coefficients of the series. -/
theorem lie_creation {A : Module.End R M} (h : ∀ k : ℕ, ⁅A, J (-(k : ℤ) - 1)⁆ = 0) (r m : ℕ) :
    ⁅A, creation J r m⁆ = 0 := by
  induction r generalizing m with
  | zero => exact h m
  | succ r ih => rw [creation, lie_smul, ih, smul_zero]

end Creation

/-! ### A particle at `x` -/

section Particle

variable {M : Type*} [AddCommGroup M] [Module R M]

omit [Algebra ℚ R] in
/-- `xⁿ` is the `n`-th power of `x`. -/
theorem mulX_pow (n : ℕ) : (mulX 1 : Module.End R (HahnSeries ℤ M)) ^ n = mulX n := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, mulX_zero]
  | succ n ih => rw [pow_succ, ih, mulX_mul, Nat.cast_succ]

omit [Algebra ℚ R] in
/-- `xⁿ` as a power series. -/
theorem mulX_eq_seriesOp (n : ℕ) :
    (mulX n : Module.End R (HahnSeries ℤ M)) = seriesOp fun m => if m = n then 1 else 0 :=
  (mulX_mul_mapCoeff n (1 : Module.End R M)).symm.trans rfl |>.symm

omit [Algebra ℚ R] in
/-- `6 ∑_{m ≤ n} (m+1)(m+2)(n+1-m) = (n+1)(n+2)(n+3)(n+4)/2`. -/
theorem twelve_mul_sum (n : ℕ) : 12 * ∑ m ∈ range (n + 1), ((m : R) + 1) * (m + 2) * ((n : R) + 1 - m) =
    ((n : R) + 1) * (n + 2) * (n + 3) * (n + 4) := by
  have h1 : ∀ n : ℕ, 3 * ∑ m ∈ range n, ((m : R) + 1) * (m + 2) = (n : R) * (n + 1) * (n + 2) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  induction n with
  | zero => norm_num
  | succ n ih =>
    have e : ∑ m ∈ range (n + 1 + 1), ((m : R) + 1) * (m + 2) * (((n + 1 : ℕ) : R) + 1 - m) =
        ∑ m ∈ range (n + 1), ((m : R) + 1) * (m + 2) * ((n : R) + 1 - m) +
          ∑ m ∈ range (n + 1 + 1), ((m : R) + 1) * (m + 2) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ _ (n + 1), ← add_assoc, ← Finset.sum_add_distrib]
      push_cast
      congr 1
      · exact Finset.sum_congr rfl fun m _ => by ring
      · ring
    have h2 := h1 (n + 1 + 1)
    rw [e, mul_add, ih]
    push_cast at h2 ⊢
    linear_combination 4 * h2

variable {σ₂ σ₃ ψ : R} {E : Module.End R M} {J : ℤ → Module.End R M} (h : IsCurrentAction σ₂ σ₃ ψ E J)
include h

/-- The creation operators commute with each other. -/
theorem IsCurrentAction.lie_J_J (j k : ℕ) : ⁅J (-(j : ℤ) - 1), J (-(k : ℤ) - 1)⁆ = 0 := by
  rw [h.J_J, ite_eq_right (by omega)]

/-- The coefficients of the series of creation operators commute with each other. -/
theorem IsCurrentAction.lie_creation_creation (r m t l : ℕ) : ⁅creation J r m, creation J t l⁆ = 0 := by
  refine lie_creation (fun k => ?_) t l
  rw [← lie_skew, lie_creation (fun j => h.lie_J_J k j), neg_zero]

/-- **The operators for a particle at `x` with values in a module**: the relations of `IsParticleData`. -/
theorem IsCurrentAction.isParticleData (s : R) : IsParticleData σ₂ σ₃ ψ (mapCoeff E) (fun n : ℕ => mapCoeff (J n))
    (mulX 1) (derivX s) fun r => seriesOp (creation J r) := by
  have hr : ∀ n m, raise R (mapCoeff E) (fun n : ℕ => mapCoeff (J n)) n m =
      mapCoeff (raise R E (fun n : ℕ => J n) n m) := fun n m =>
    (map_raise (mapCoeffHom R M) E (fun n : ℕ => J n) n m).symm
  have hd : ∀ f : Module.End R M, derivX s * mapCoeff f = mapCoeff f * derivX s := fun f =>
    LinearMap.ext fun Ψ => (mapCoeff_derivX f s Ψ).symm
  have hx : ∀ a : ℕ → Module.End R M, mulX 1 * seriesOp a = seriesOp fun m => if 1 ≤ m then a (m - 1) else 0 := by
    intro a
    simpa only [Nat.cast_one] using mulX_mul_seriesOp 1 a
  refine ⟨h.m2.map (mapCoeffHom R M), rfl, fun n => rfl, fun r => LinearMap.ext fun Ψ => seriesOp_mulX _ _ Ψ, ?_, hd E,
    fun n => hd _, fun r => derivX_mul_seriesOp s _, fun r t => ?_, fun n => ?_, fun q => ?_, ?_, ?_, ?_⟩
  · rw [derivX_mul_mulX, Int.cast_one, one_smul, sub_self, mulX_zero]
  · rw [← sub_eq_zero, ← Ring.lie_def, lie_seriesOp_seriesOp]
    simp only [h.lie_creation_creation, Finset.sum_const_zero]
    exact map_zero _
  · rw [lie_mapCoeff_seriesOp, mulX_pow, mulX_eq_seriesOp, ← map_smul]
    refine seriesOp_congr fun m => ?_
    rw [creation, h.J_J, Pi.smul_apply, smul_ite, smul_zero]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_natCast, Int.cast_one]
      exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl
  · rw [hr, lie_mapCoeff_seriesOp]
    simp only [mulX_pow, mulX_mul_seriesOp, mulX_mul_mapCoeff]
    simp only [mulX_eq_seriesOp, ← map_smul, ← map_sum, ← map_neg, ← map_sub]
    refine seriesOp_congr fun m => ?_
    have e : ∑ l ∈ range (q - 1), ((l : R) + 1) • (if m = l then J ((q - 2 - l : ℕ) : ℤ) else 0) =
        if m < q - 1 then ((m : R) + 1) • J ((q - 2 - m : ℕ) : ℤ) else 0 := by
      simp only [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_range]
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Finset.sum_apply, e]
    rw [creation, h.D_J]
    rcases q with _ | _ | p
    · simp only [Nat.zero_le, ite_true, Nat.sub_zero, creation_one, Nat.cast_zero, zero_smul, Nat.zero_sub, mul_zero,
        zero_mul, Nat.not_lt_zero, ite_false, zero_sub, sub_zero, show ¬ 0 = m + 2 by omega]
    · simp only [Nat.zero_add, Nat.sub_self, Nat.zero_le, ite_true, Nat.sub_zero, creation, Nat.cast_one,
        one_smul, sub_self, mul_zero, zero_smul, Nat.not_lt_zero, ite_false, sub_zero, show ¬ 1 = m + 2 by omega]
      rcases m with _ | m
      · simp
      · rw [ite_eq_left (by omega), Nat.add_sub_cancel,
          show (1 : ℤ) - ((m + 1 : ℕ) : ℤ) - 2 = -m - 2 by push_cast; ring,
          show -((m + 1 : ℕ) : ℤ) - 1 = -m - 2 by push_cast; ring]
        push_cast
        module
    · simp only [show p + 1 + 1 - 1 = p + 1 by omega, show p + 1 + 1 - 2 = p by omega]
      rcases lt_trichotomy m p with hm | rfl | hm
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
          ite_eq_right (by omega), show ((p + 1 + 1 : ℕ) : ℤ) - m - 2 = ((p - m : ℕ) : ℤ) by omega]
        module
      · rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left rfl,
          show ((m + 1 + 1 : ℕ) : ℤ) - m - 2 = ((m - m : ℕ) : ℤ) by omega]
        module
      · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (show p + 1 ≤ m by omega)
        rcases l with _ | l
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), Nat.add_sub_cancel_left, creation,
            show ((p + 1 + 1 : ℕ) : ℤ) - ((p + 1 + 0 : ℕ) : ℤ) - 2 = -((0 : ℕ) : ℤ) - 1 by push_cast; ring]
          push_cast
          module
        · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), Nat.add_sub_cancel_left, creation, show p + 1 + (l + 1) - (p + 1 + 1) = l by omega,
            creation_one, show ((p + 1 + 1 : ℕ) : ℤ) - ((p + 1 + (l + 1) : ℕ) : ℤ) - 2 = -l - 2 by push_cast; ring,
            show -((l + 1 : ℕ) : ℤ) - 1 = -l - 2 by push_cast; ring]
          push_cast
          module
  · -- `[S', [E, S]] = -S''''/6`
    rw [lie_mapCoeff_seriesOp, lie_seriesOp_seriesOp, ← map_smul, ← map_neg]
    refine seriesOp_congr fun n => ?_
    have e : ∀ m ∈ range (n + 1), ⁅creation J 1 m, ⁅E, creation J 0 (n - m)⁆⁆ =
        (-(2 * (((m : R) + 1) * (m + 2) * ((n : R) + 1 - m)))) • J (-(n : ℤ) - 5) := fun m hm => by
      have hm' : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have e1 := h.J_L (m + 1) (n - m)
      rw [show -((m + 1 : ℕ) : ℤ) - 1 = -m - 2 by push_cast; ring,
        show -((m + 1 : ℕ) : ℤ) - ((n - m : ℕ) : ℤ) - 4 = -n - 5 by omega] at e1
      rw [creation_one, creation, smul_lie, e1]
      push_cast [hm']
      module
    have e2 := twelve_mul_sum (R := R) n
    have e3 : (6 : R) * algebraMap ℚ R (1 / 6) = 1 := by
      rw [← map_ofNat (algebraMap ℚ R) 6, ← map_mul]; norm_num
    rw [Finset.sum_congr rfl e, ← Finset.sum_smul, Pi.neg_apply, Pi.smul_apply, creation_four, smul_smul, ← neg_smul,
      Finset.sum_neg_distrib, ← Finset.mul_sum]
    congr 1
    linear_combination (-(2 * ∑ m ∈ range (n + 1), ((m : R) + 1) * (m + 2) * ((n : R) + 1 - m))) * (-e3) -
      algebraMap ℚ R (1 / 6) * e2
  · -- the bracket with `t₂,₁`
    rw [hr, ← lie_skew, lie_mapCoeff_seriesOp, lie_mapCoeff_seriesOp, lie_mapCoeff_seriesOp, hx, ← map_neg, ← map_neg,
      ← map_smul, ← map_smul, ← map_sub, ← map_sub]
    refine seriesOp_congr fun m => ?_
    have e1 := h.T_J m
    rcases m with _ | m
    · simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, creation_one, creation_two, creation_zero, lie_smul, e1,
        show ¬ 1 ≤ 0 by omega, ite_false]
      push_cast
      module
    · simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, creation_one, creation_two, creation_zero, lie_smul, e1,
        show 1 ≤ m + 1 by omega, ite_true, Nat.add_sub_cancel]
      rw [show -((m + 1 : ℕ) : ℤ) - 1 = -m - 2 by push_cast; ring]
      push_cast
      module
  · -- the bracket with `t₃,₀`
    rw [hr, ← lie_skew, lie_mapCoeff_seriesOp, lie_mapCoeff_seriesOp, lie_mapCoeff_seriesOp, seriesOp_mul, ← map_neg,
      ← map_smul, ← map_smul, ← map_smul, ← map_smul, ← map_sub, ← map_add]
    refine seriesOp_congr fun n => ?_
    have e1 := h.W_J n
    have e2 : (2 : R) • ∑ m ∈ range (n + 1), creation J 1 m * creation J 2 (n - m) =
        ((n : R) + 1) • ∑ i ∈ range (n + 2), (((i : R) + 1) * ((n : R) + 2 - i)) • (J (-(i : ℤ) - 2) *
          J ((i : ℤ) - n - 3)) := by
      have c : ∀ i ∈ range (n + 2), J (-((n + 2 - 1 - i : ℕ) : ℤ) - 2) * J (((n + 2 - 1 - i : ℕ) : ℤ) - n - 3) =
          J (-(i : ℤ) - 2) * J ((i : ℤ) - n - 3) := fun i hi => by
        have hi' : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have e3 := h.lie_J_J (i + 1) (n + 2 - i)
        rw [Ring.lie_def, sub_eq_zero] at e3
        rw [show -((n + 2 - 1 - i : ℕ) : ℤ) - 2 = -((n + 2 - i : ℕ) : ℤ) - 1 by omega,
          show ((n + 2 - 1 - i : ℕ) : ℤ) - n - 3 = -((i + 1 : ℕ) : ℤ) - 1 by omega,
          show -(i : ℤ) - 2 = -((i + 1 : ℕ) : ℤ) - 1 by omega,
          show (i : ℤ) - n - 3 = -((n + 2 - i : ℕ) : ℤ) - 1 by omega, e3]
      have a1 : ∑ m ∈ range (n + 1), creation J 1 m * creation J 2 (n - m) = ∑ i ∈ range (n + 2),
          (((i : R) + 1) * ((n : R) + 2 - i) * ((n : R) + 1 - i)) • (J (-(i : ℤ) - 2) * J ((i : ℤ) - n - 3)) := by
        have z : (((n + 1 : ℕ) : R) + 1) * ((n : R) + 2 - (n + 1 : ℕ)) * ((n : R) + 1 - (n + 1 : ℕ)) = 0 := by
          push_cast
          ring
        rw [Finset.sum_range_succ _ (n + 1), z, zero_smul, add_zero]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [creation_one, creation_two, smul_mul_smul_comm, show -((n - i : ℕ) : ℤ) - 3 = i - n - 3 by omega]
        push_cast [hi']
        congr 1
        ring
      have a2 : ∑ i ∈ range (n + 2), (((i : R) + 1) * ((n : R) + 2 - i) * ((n : R) + 1 - i)) • (J (-(i : ℤ) - 2) *
          J ((i : ℤ) - n - 3)) = ∑ i ∈ range (n + 2),
            (((i : R) + 1) * ((n : R) + 2 - i) * i) • (J (-(i : ℤ) - 2) * J ((i : ℤ) - n - 3)) := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [c i hi, show n + 2 - 1 - i = n + 1 - i by omega]
        push_cast [hi']
        congr 1
        ring
      rw [a1, two_smul]
      nth_rw 2 [a2]
      rw [← Finset.sum_add_distrib, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by module
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.add_apply]
    rw [creation_one, creation_four, creation_zero, lie_smul]
    rw [← lie_skew] at e1
    linear_combination (norm := module) e1 - (3 * σ₃) • e2

/-- **A particle at `x` in a module with creation operators**: all relations of `IsParticle`. -/
theorem IsCurrentAction.isParticle (s : R) : IsParticle σ₂ σ₃ ψ (mapCoeff E) (fun n => mapCoeff (J n)) mulX (derivX s)
    fun r => seriesOp (creation J r) := by
  have hd : ∀ f : Module.End R M, derivX s * mapCoeff f = mapCoeff f * derivX s := fun f =>
    LinearMap.ext fun Ψ => (mapCoeff_derivX f s Ψ).symm
  have hSX : ∀ r n, seriesOp (creation J r) * mulX n = mulX n * seriesOp (creation J r) := fun r n =>
    LinearMap.ext fun Ψ => seriesOp_mulX _ _ Ψ
  refine ⟨h.isParticleData s, mulX_zero, mulX_mul, fun n => rfl, fun m n => rfl, hSX, derivX_mul_mulX s, fun n => hd _,
    fun r k => ?_, fun k => ?_⟩
  · rw [← sub_eq_zero, ← Ring.lie_def, ← lie_skew, lie_mapCoeff_seriesOp]
    simp only [lie_creation (h.lie_J_J k)]
    rw [neg_eq_zero]
    exact map_zero _
  · -- multiply by `x^{k+3}`, and compare the coefficients
    have hx : ∀ (n : ℕ) (a : ℕ → Module.End R M),
        mulX n * seriesOp a = seriesOp fun m => if n ≤ m then a (m - n) else 0 := mulX_mul_seriesOp
    have key : ∀ Z : Module.End R (HahnSeries ℤ M), mulX ((k + 3 : ℕ) : ℤ) * Z = 0 → Z = 0 := fun Z hZ => by
      have e := congrArg (fun Y => mulX (-((k + 3 : ℕ) : ℤ)) * Y) hZ
      simpa only [← mul_assoc, mulX_mul, neg_add_cancel, mulX_zero, one_mul, mul_zero] using e
    refine key _ ?_
    have e1 : ∀ i ∈ range (k + 2), (((i : R) + 1) * ((k : R) + 2 - i)) • (mulX ((k + 3 : ℕ) : ℤ) *
        (mulX ((i : ℤ) - k - 3) * mapCoeff (J (-(i : ℤ) - 2)))) = seriesOp fun m =>
          if m = i then (((i : R) + 1) * ((k : R) + 2 - i)) • J (-(i : ℤ) - 2) else 0 := fun i _ => by
      rw [← mul_assoc, mulX_mul, show ((k + 3 : ℕ) : ℤ) + (i - k - 3) = (i : ℕ) by push_cast; ring, mulX_mul_mapCoeff,
        ← map_smul]
      refine seriesOp_congr fun m => ?_
      rw [Pi.smul_apply, smul_ite, smul_zero]
    have e2 : mulX ((k + 3 : ℕ) : ℤ) * (mulX (-(k : ℤ) - 2) * seriesOp (creation J 2)) =
        seriesOp fun m => if 1 ≤ m then creation J 2 (m - 1) else 0 := by
      rw [← mul_assoc, mulX_mul, show ((k + 3 : ℕ) : ℤ) + (-k - 2) = (1 : ℕ) by push_cast; ring, hx]
    have e3 : mulX ((k + 3 : ℕ) : ℤ) * (mulX (-(k : ℤ) - 3) * seriesOp (creation J 1)) = seriesOp (creation J 1) := by
      rw [← mul_assoc, mulX_mul, show ((k + 3 : ℕ) : ℤ) + (-k - 3) = 0 by push_cast; ring, mulX_zero, one_mul]
    rw [lie_mapCoeff_seriesOp, lie_mapCoeff_mapCoeff, lie_seriesOp_mapCoeff, lie_mapCoeff_seriesOp, mul_add, mul_sub,
      mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm, Finset.mul_sum]
    simp only [mul_smul_comm]
    rw [Finset.sum_congr rfl e1, e2, e3, hx, hx, ← map_sum]
    simp only [← map_smul, ← map_add, ← map_sub]
    rw [show (0 : Module.End R (HahnSeries ℤ M)) = seriesOp (0 : ℕ → Module.End R M) from (map_zero _).symm]
    refine seriesOp_congr fun m => ?_
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Finset.sum_apply, Pi.zero_apply, Finset.sum_ite_eq,
      Finset.mem_range]
    have e4 : (if 1 ≤ m then creation J 2 (m - 1) else 0) = ((m : R) * (m + 1)) • J (-(m : ℤ) - 2) := by
      rcases m with _ | m
      · simp
      · rw [ite_eq_left (by omega), Nat.add_sub_cancel, creation_two,
          show -((m + 1 : ℕ) : ℤ) - 2 = -m - 3 by push_cast; ring]
        push_cast
        congr 1
        ring
    rw [e4, creation_one m]
    rcases lt_or_ge m (k + 3) with hm | hm
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
      · rw [ite_eq_left hm]
        module
      · rw [ite_eq_right (by omega)]
        push_cast
        module
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hm
      have e5 := h.J_L (l + 1) k
      have e6 := h.J_L (k + 1) l
      rw [show -((l + 1 : ℕ) : ℤ) - 1 = -l - 2 by push_cast; ring,
        show -((l + 1 : ℕ) : ℤ) - k - 4 = -((k + 3 + l : ℕ) : ℤ) - 2 by push_cast; ring] at e5
      rw [show -((k + 1 : ℕ) : ℤ) - 1 = -k - 2 by push_cast; ring,
        show -((k + 1 : ℕ) : ℤ) - l - 4 = -((k + 3 + l : ℕ) : ℤ) - 2 by push_cast; ring] at e6
      rw [ite_eq_left hm, ite_eq_left hm, ite_eq_right (by omega), Nat.add_sub_cancel_left, creation_one, creation_zero,
        smul_lie, e5, e6]
      push_cast
      module

end Particle

/-! ### The action on functions with values in a module -/

section Action

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- **The energy operator with one more particle**: `E + ε∂² + 2τ ∑ₘ (m+1) xᵐ J₋ₘ₋₂`, on the functions `x^s ∑ Ψᵢ xⁱ`. -/
def particleEnergy (ε τ s : R) (E : Module.End R M) (J : ℤ → Module.End R M) : Module.End R (HahnSeries ℤ M) :=
  addE ε τ (mapCoeff E) (derivX s) fun r => seriesOp (creation J r)

/-- **The current with one more particle**: `J_n + xⁿ/ε`. -/
def particleCurrent (ε' : R) (J : ℤ → Module.End R M) (n : ℤ) : Module.End R (HahnSeries ℤ M) :=
  mapCoeff (J n) + ε' • mulX n

omit [Algebra ℚ R] in
/-- The coefficients of `particleCurrent ε' J n Ψ`. -/
@[simp] theorem coeff_particleCurrent (ε' : R) (J : ℤ → Module.End R M) (n : ℤ) (Ψ : HahnSeries ℤ M) (i : ℤ) :
    (particleCurrent ε' J n Ψ).coeff i = J n (Ψ.coeff i) + ε' • Ψ.coeff (i - n) := rfl

omit [Algebra ℚ R] in
/-- The coefficients of `particleEnergy ε τ s E J Ψ`. The sum can be cut off at any large `k`. -/
theorem coeff_particleEnergy (ε τ s : R) (E : Module.End R M) (J : ℤ → Module.End R M) {Ψ : HahnSeries ℤ M} {K : ℤ}
    (hK : ∀ i < K, Ψ.coeff i = 0) {i : ℤ} {k : ℕ} (hi : i < K + k) : (particleEnergy ε τ s E J Ψ).coeff i =
      E (Ψ.coeff i) + (ε * (((i : R) + 1 + s) * ((i : R) + 2 + s))) • Ψ.coeff (i + 2) +
        (2 * τ) • ∑ m ∈ range k, ((m : R) + 1) • J (-(m : ℤ) - 2) (Ψ.coeff (i - m)) := by
  rw [particleEnergy, addE, LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_smul, HahnSeries.coeff_smul, coeff_mapCoeff,
    mul_apply_eq_comp, coeff_derivX, coeff_derivX, coeff_seriesOp _ hK hi, smul_smul, smul_smul,
    show i + 1 + 1 = i + 2 by ring]
  congr 1
  · push_cast
    congr 2
    ring
  · congr 1
    exact Finset.sum_congr rfl fun m _ => by rw [creation_one, LinearMap.smul_apply]

/-- **A module with creation operators and one more particle.** Let `ε` be a root of `ε³ + σ₂ε = σ₃`, that is one of
the parameters `ε₁, ε₂, ε₃`. If the algebra of M2 branes acts on `M` by `E` and `J_n`, together with creation
operators, then it acts on the functions of `x` with values in `M`, again together with creation operators. -/
theorem IsCurrentAction.particle {σ₂ σ₃ ψ : R} {E : Module.End R M} {J : ℤ → Module.End R M}
    (h : IsCurrentAction σ₂ σ₃ ψ E J) {ε ε' : R} (hε : ε' * ε = 1) (hc : ε ^ 3 + σ₂ * ε = σ₃) (s : R) :
    IsCurrentAction σ₂ σ₃ ψ (particleEnergy ε (σ₃ * ε') s E J) (particleCurrent ε' J) := by
  obtain ⟨τ, hτ, h2, h3⟩ : ∃ τ, τ = σ₃ * ε' ∧ σ₂ = τ - ε ^ 2 ∧ σ₃ = ε * τ :=
    ⟨σ₃ * ε', rfl, by linear_combination ε' * hc - (σ₂ + ε ^ 2) * hε, by linear_combination (-σ₃) * hε⟩
  rw [← hτ]
  subst h2 h3
  exact (h.isParticle s).isCurrentAction (h.map (mapCoeffHom R M)) hε

omit [Algebra ℚ R] in
/-- Operators on the coefficients commute with the new current. -/
theorem commute_particleCurrent {F : Module.End R M} {J : ℤ → Module.End R M} (ε' : R) {n : ℤ} (hF : Commute F (J n)) :
    Commute (mapCoeff F) (particleCurrent ε' J n) := by
  refine (show Commute (mapCoeff F) (mapCoeff (J n)) from hF.map (mapCoeffHom R M)).add_right ?_
  exact (show Commute (mapCoeff F) (mulX n) from rfl).smul_right _

omit [Algebra ℚ R] in
/-- Operators on the coefficients commute with the new energy operator. -/
theorem commute_particleEnergy {F : Module.End R M} {E : Module.End R M} {J : ℤ → Module.End R M} (ε τ s : R)
    (hE : Commute F E) (hJ : ∀ n, Commute F (J n)) : Commute (mapCoeff F) (particleEnergy ε τ s E J) := by
  have hd : Commute (mapCoeff F) (derivX s) := LinearMap.ext fun Ψ => mapCoeff_derivX F s Ψ
  have hS : Commute (mapCoeff F) (seriesOp (creation J 1)) := by
    rw [commute_iff_lie_eq, lie_mapCoeff_seriesOp]
    have e : (fun m => ⁅F, creation J 1 m⁆) = 0 := funext fun m => by
      rw [creation_one, lie_smul, (commute_iff_lie_eq).mp (hJ _), smul_zero]
      rfl
    rw [e, map_zero]
  exact ((show Commute (mapCoeff F) (mapCoeff E) from hE.map (mapCoeffHom R M)).add_right
    ((hd.mul_right hd).smul_right _)).add_right (hS.smul_right _)

end Action

end W1Infinity.Yangian.Particles
