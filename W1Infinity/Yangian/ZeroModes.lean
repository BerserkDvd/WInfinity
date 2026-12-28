module

public import Mathlib.Data.Finsupp.Weight
public import Mathlib.RingTheory.MvPolynomial.Basic
public import W1Infinity.Yangian.HighestModule

import Mathlib.Tactic.Ring
import W1Infinity.Yangian.Classification

/-!
# Zero modes on highest weight vectors

Let `v` be a highest weight vector with the weights `ω = (ω₀, ω₁, …)` in a module of `W_{1+∞}`: the zero mode of the
generator `u_{s+1}` acts on `v` by `ω_s`. For a state `x` of conformal weight `d` let `x₀ = x₍d₋₁₎` be its zero mode. It
acts on `v` by a number (`IsHighestWeight.mode_of_wt`).

* `exists_zeroModePoly`: this number is a polynomial `P_x` in the weights, which depends only on `x` and not on the
  module. Give `ω_s` the weight `s + 1`. Then the weight of the polynomial is at most `d` (`weightLE`).
* `zeroMode ε₁ ε₂ ψ ω x` is the number itself (`IsHighestWeight.act_eq_zeroMode_smul`), extended to a linear functional
  on the algebra.
* `zeroMode_modeJ`, `zeroMode_modeL`: `(J₋₁x)₀v = J₀x₀v`, and `(L₋₁x)₀v = -d x₀v` for a state `x` of weight `d`.

*Proof of the first statement* by induction on `d` (`HighestModule.wt_le_of_words`). The algebra is spanned by the
vacuum and by states of the form `x = (u_{s+1})₍₋₁₋ᵣ₎y`. Let `e` be the weight of `y`, so `d = s + r + 1 + e`. The
iterate formula expresses `x₀v` by the vectors `(u_{s+1})₍₋₁₋ᵣ₋ⱼ₎y₍d₋₁₊ⱼ₎v` and `y₍ₛ₊ₑ₋₁₋ⱼ₎(u_{s+1})₍ⱼ₎v` with `j ≥ 0`.
The positive modes of all states annihilate `v`. So the vectors of the first kind are zero, because `d - 1 + j ≥ e`, and
those of the second kind are zero for `j > s`. For `j = s` the generator contributes the factor `ω_s`, and `y₀v`
remains. For `j < s` the operator `y₍ₛ₊ₑ₋₁₋ⱼ₎` annihilates `v`, so only its commutator with `(u_{s+1})₍ⱼ₎` contributes.
This is a combination of the zero modes of the states `y₍ᵢ₎u_{s+1}`, `i ≥ 0`, which have the weights `e + s - i < d`.
One chooses the polynomials for the states of a homogeneous basis. The linear extension is the map `x ↦ P_x`.

The two relations follow from the formula for the modes of a normally ordered product, in which only the term `x₀J₀v` is
different from zero, and from `(L₋₁x)₍d₎ = -d x₍d₋₁₎`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact
open MvPolynomial (eval)

universe u

/-! ### Polynomials of bounded weight -/

/-- The polynomials in `X₀, X₁, X₂, …` over `R` of weight at most `n`, where `X_s` has the weight `s + 1`. -/
def weightLE (R : Type*) [CommRing R] (n : ℕ) : Submodule R (MvPolynomial ℕ R) :=
  MvPolynomial.restrictSupport R {m | Finsupp.weight (fun s : ℕ => s + 1) m ≤ n}

section WeightLE

variable {R : Type*} [CommRing R]

/-- The spaces `weightLE R n` increase with `n`. -/
theorem weightLE_mono {m n : ℕ} (h : m ≤ n) : weightLE R m ≤ weightLE R n :=
  MvPolynomial.restrictSupport_mono R fun _ hm => le_trans (b := m) hm h

/-- The polynomial `1` has the weight zero, so it belongs to all spaces `weightLE R n`. -/
theorem one_mem_weightLE (n : ℕ) : (1 : MvPolynomial ℕ R) ∈ weightLE R n := by
  rw [weightLE, ← MvPolynomial.C_1, ← MvPolynomial.monomial_zero', MvPolynomial.monomial_mem_restrictSupport]
  exact .inl (by simp)

/-- Multiplication by `X_s` raises the weight by `s + 1`. -/
theorem X_mul_mem_weightLE {s n : ℕ} {p : MvPolynomial ℕ R} (hp : p ∈ weightLE R n) :
    MvPolynomial.X s * p ∈ weightLE R (n + (s + 1)) := by
  rw [weightLE, MvPolynomial.mem_restrictSupport_iff, MvPolynomial.support_X_mul, Finset.coe_map, Set.image_subset_iff]
  intro m hm
  change Finsupp.weight (fun s : ℕ => s + 1) (Finsupp.single s 1 + m) ≤ n + (s + 1)
  rw [map_add, Finsupp.weight_single, one_smul, add_comm]
  exact Nat.add_le_add_right (hp hm) _

end WeightLE

/-! ### The polynomials -/

section Polynomials

open VertexModule (act)

variable {R : Type u} [CommRing R] [Algebra ℚ R] (ε₁ ε₂ ψ : R)

namespace ZeroModes

/-- The states `x` for which there is a polynomial `p` of weight at most `d` such that `x₍d₋₁₎v = p(ω) v` for all
highest weight vectors `v` with weights `ω` in all modules. For `d < 0` the weight of `p` is zero. -/
def polyStates (d : ℤ) : Submodule R (W1Inf R ε₁ ε₂ ψ) where
  carrier := {x | ∃ p ∈ weightLE R d.toNat, ∀ (M : Type u) [AddCommGroup M] [Module R M]
    [VertexModule R (W1Inf R ε₁ ε₂ ψ) M] (ω : ℕ → R) (v : M), IsHighestWeight ε₁ ε₂ ψ M ω v →
      act (R := R) (d - 1) x v = eval ω p • v}
  zero_mem' := ⟨0, zero_mem _, fun M _ _ _ ω v _ => by simp⟩
  add_mem' := fun ⟨p, hp, h⟩ ⟨q, hq, h'⟩ => ⟨p + q, add_mem hp hq, fun M _ _ _ ω v hv => by
    rw [map_add, LinearMap.add_apply, h M ω v hv, h' M ω v hv, map_add, add_smul]⟩
  smul_mem' := fun c _ ⟨p, hp, h⟩ => ⟨c • p, Submodule.smul_mem _ c hp, fun M _ _ _ ω v hv => by
    rw [map_smul, LinearMap.smul_apply, h M ω v hv, MvPolynomial.smul_eval, mul_smul]⟩

variable {ε₁ ε₂ ψ}

/-- Every state of weight `d` has such a polynomial. -/
theorem wt_le_polyStates (d : ℤ) : wt R ε₁ ε₂ ψ d ≤ polyStates ε₁ ε₂ ψ d := by
  refine HighestModule.wt_le_of_words (N := polyStates ε₁ ε₂ ψ) ?_ (fun s r e y hy ih => ?_) d
  · refine ⟨1, one_mem_weightLE _, fun M _ _ _ ω v _ => ?_⟩
    rw [zero_sub, VertexModule.vac_neg_one, map_one, one_smul]
  · -- `y` has the weight `e ≥ 0`, or it is zero
    rcases lt_or_ge e 0 with he | he
    · rw [eq_zero_of_wt_neg he hy, map_zero]
      exact zero_mem _
    -- the vectors `y₍ₛ₊ₑ₋₁₋ⱼ₎(u_{s+1})₍ⱼ₎v`, `j ≤ s`, of the iterate formula
    have key : ∀ j ≤ s, ∃ g ∈ weightLE R (s + r + 1 + e : ℤ).toNat, ∀ (M : Type u) [AddCommGroup M] [Module R M]
        [VertexModule R (W1Inf R ε₁ ε₂ ψ) M] (ω : ℕ → R) (v : M), IsHighestWeight ε₁ ε₂ ψ M ω v →
          act (R := R) (s + e - 1 - j) y (act (R := R) (j : ℤ) (gen ε₁ ε₂ ψ s) v) = eval ω g • v := fun j hj => by
      rcases hj.eq_or_lt with rfl | hj
      · -- the zero mode of the generator gives the factor `ω_s`
        obtain ⟨p, hp, h⟩ := ih e (by omega) hy
        refine ⟨MvPolynomial.X j * p, weightLE_mono (by omega) (X_mul_mem_weightLE hp), fun M _ _ _ ω v hv => ?_⟩
        have h1 := hv.weight j
        rw [modeGen, zero_add] at h1
        rw [h1, map_smul, show (j + e - 1 - j : ℤ) = e - 1 by ring, h M ω v hv, map_mul, MvPolynomial.eval_X, mul_smul]
      · -- the commutator consists of the zero modes of the states `y₍ᵢ₎u_{s+1}`
        choose q hq h using fun i : ℕ => ih (e + (s + 1) - i - 1) (by omega) (prod_mem_wt hy (gen_mem_wt s) i)
        refine ⟨∑ i ∈ Finset.range (s + e + 1).toNat, genChoose ((s + e - 1 - j : ℤ) : R) i • q i,
          sum_mem fun i _ => Submodule.smul_mem _ _ (weightLE_mono (by omega) (hq i)), fun M _ _ _ ω v hv => ?_⟩
        rw [VertexModule.comm_formula, HighestModule.act_eq_zero hv.raise hy (by omega), map_zero, zero_add,
          finiteSum_eq_sum_range (N := (s + e + 1).toNat) fun i hi => ?_, map_sum, Finset.sum_smul]
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [show (s + e - 1 - j + j - i : ℤ) = e + (s + 1) - i - 1 - 1 by ring, h i M ω v hv, MvPolynomial.smul_eval,
            mul_smul]
        · rw [eq_zero_of_wt_neg (by omega) (prod_mem_wt hy (gen_mem_wt s) i), map_zero, LinearMap.zero_apply, smul_zero]
    choose! g hg h using key
    refine ⟨∑ j ∈ Finset.range (s + 1), -((-1 : R) ^ j * genChoose ((-1 - r : ℤ) : R) j * intSign R (-1 - r)) • g j,
      sum_mem fun j hj => Submodule.smul_mem _ _ (hg j (Finset.mem_range_succ_iff.mp hj)), fun M _ _ _ ω v hv => ?_⟩
    have h0 : ∀ p : ℤ, e ≤ p → act (R := R) p y v = 0 := fun p hp => HighestModule.act_eq_zero hv.raise hy hp
    rw [VertexModule.iterate_formula, finiteSum_eq_sum_range (N := s + 1) fun j hj => ?_, map_sum, Finset.sum_smul]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [h0 _ (by omega), map_zero, zero_sub, show (s + r + 1 + e - 1 + (-1 - r) - j : ℤ) = s + e - 1 - j by ring,
        h j (Finset.mem_range_succ_iff.mp hj) M ω v hv, MvPolynomial.smul_eval, smul_neg, smul_smul, smul_smul, neg_mul,
        neg_smul]
    · rw [h0 _ (by omega), map_zero, HighestModule.act_gen_eq_zero hv.raise (by omega), map_zero, smul_zero, sub_zero,
        smul_zero]

end ZeroModes

/-- **The zero modes on highest weight vectors are polynomials in the weights.** There is a linear map `P` from the
algebra to the polynomials in `X₀, X₁, X₂, …` such that `x₀ v = P(x)(ω) v` for all homogeneous states `x` and all
highest weight vectors `v` with weights `ω` in all modules. If `x` has the weight `n`, then `P(x)` has at most the
weight `n`, where `X_s` has the weight `s + 1`. (In Lean the modules belong to the universe of `R`. Over a field
`IsHighestWeight.act_eq_zeroMode_smul` is the statement for all modules.) -/
theorem exists_zeroModePoly : ∃ P : W1Inf R ε₁ ε₂ ψ →ₗ[R] MvPolynomial ℕ R,
    (∀ (n : ℕ), ∀ x ∈ wt R ε₁ ε₂ ψ n, P x ∈ weightLE R n) ∧
    ∀ (M : Type u) [AddCommGroup M] [Module R M] [VertexModule R (W1Inf R ε₁ ε₂ ψ) M] (ω : ℕ → R) (v : M),
      IsHighestWeight ε₁ ε₂ ψ M ω v → ∀ (d : ℤ), ∀ x ∈ wt R ε₁ ε₂ ψ d, act (R := R) (d - 1) x v = eval ω (P x) • v := by
  -- the polynomials of the basis monomials
  choose p hp h using fun m : WMonomial => ZeroModes.wt_le_polyStates (R := R) (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) _
    (basis_mem_wt m)
  obtain ⟨P, hP⟩ : ∃ P : W1Inf R ε₁ ε₂ ψ →ₗ[R] MvPolynomial ℕ R, ∀ m, P (basis m) = p m :=
    ⟨basis.constr R p, fun m => Module.Basis.constr_basis _ R p m⟩
  refine ⟨P, fun n x hx => ?_, fun M _ _ _ ω v hv d x hx => ?_⟩
  · refine wt_induction (p := fun x => P x ∈ weightLE R n) (by rw [map_zero]; exact zero_mem _)
      (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
      (fun c x hx => by rw [map_smul]; exact Submodule.smul_mem _ c hx) (fun m hm => ?_) hx
    rw [hP]
    have := hp m
    rwa [hm, Int.toNat_natCast] at this
  · refine wt_induction (p := fun x => act (R := R) (d - 1) x v = eval ω (P x) • v)
      (by simp) (fun x y hx hy => by rw [map_add, LinearMap.add_apply, hx, hy, map_add, map_add, add_smul])
      (fun c x hx => by rw [map_smul, LinearMap.smul_apply, hx, map_smul, MvPolynomial.smul_eval, mul_smul])
      (fun m hm => ?_) hx
    rw [hP, ← h m M ω v hv, hm]

end Polynomials

/-! ### The eigenvalues of zero modes -/

section Eigenvalues

open VertexModule (act)

variable {K : Type u} [Field K] [Algebra ℚ K] (ε₁ ε₂ ψ : K)

/-- The polynomial `P_x` of `exists_zeroModePoly`. It is determined by the numbers by which the zero mode of `x` acts,
because `K` is infinite and every sequence `ω` consists of the weights of a highest weight vector
(`exists_isHighestWeight_of_weights`). -/
def zeroModePoly : W1Inf K ε₁ ε₂ ψ →ₗ[K] MvPolynomial ℕ K := (exists_zeroModePoly ε₁ ε₂ ψ).choose

variable {ε₁ ε₂ ψ} in
/-- The polynomial of a state of weight `n` has at most the weight `n`. -/
theorem zeroModePoly_mem_weightLE {n : ℕ} {x : W1Inf K ε₁ ε₂ ψ} (hx : x ∈ wt K ε₁ ε₂ ψ n) :
    zeroModePoly ε₁ ε₂ ψ x ∈ weightLE K n := (exists_zeroModePoly ε₁ ε₂ ψ).choose_spec.1 n x hx

/-- **The eigenvalue of the zero mode** of the state `x` on a highest weight vector with the weights `ω`, if `x` is
homogeneous. For other states it is the sum of the eigenvalues that belong to the homogeneous components. -/
def zeroMode (ω : ℕ → K) : W1Inf K ε₁ ε₂ ψ →ₗ[K] K :=
  (MvPolynomial.aeval ω).toLinearMap ∘ₗ zeroModePoly ε₁ ε₂ ψ

variable {ε₁ ε₂ ψ}

/-- The definition of `zeroMode`: the value of the polynomial `zeroModePoly` of `x` at `ω`. -/
theorem zeroMode_apply (ω : ℕ → K) (x : W1Inf K ε₁ ε₂ ψ) :
    zeroMode ε₁ ε₂ ψ ω x = eval ω (zeroModePoly ε₁ ε₂ ψ x) := by
  rw [← MvPolynomial.aeval_eq_eval]
  rfl

/-- `x₀ v = zeroMode ω x • v` for a homogeneous state `x` and a highest weight vector `v` with the weights `ω`, in every
module. -/
theorem IsHighestWeight.act_eq_zeroMode_smul {M : Type*} [AddCommGroup M] [Module K M]
    [VertexModule K (W1Inf K ε₁ ε₂ ψ) M] {ω : ℕ → K} {v : M} (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) {d : ℤ}
    {x : W1Inf K ε₁ ε₂ ψ} (hx : x ∈ wt K ε₁ ε₂ ψ d) : act (R := K) (d - 1) x v = zeroMode ε₁ ε₂ ψ ω x • v := by
  rcases eq_or_ne v 0 with rfl | hv0
  · rw [map_zero, smul_zero]
  obtain ⟨c, hc⟩ := (hv.mode_of_wt hx).2
  -- an irreducible module in the universe of `K` with the weights `ω` is a quotient of the submodule generated by `v`
  obtain ⟨L, _, _, _, w, hL, hw0, hw⟩ := exists_irreducible_of_weights ε₁ ε₂ ψ ω
  obtain ⟨f, hf, hfv, -⟩ := hv.exists_surjective hv0 hw hw0 hL
  let := VertexModule.ofSubmodule (VertexModule.isSubmodule_generated (R := K) (V := W1Inf K ε₁ ε₂ ψ) v)
  have h1 : act (R := K) (d - 1) x w = c • w := by
    rw [← hfv, ← hf, ← map_smul]
    exact congrArg f (Subtype.ext hc)
  have h2 := (exists_zeroModePoly ε₁ ε₂ ψ).choose_spec.2 L ω w hw d x hx
  rw [hc, zeroMode_apply, smul_left_injective K hw0 (h1.symm.trans h2), zeroModePoly]

/-- The eigenvalue on a vector `v ≠ 0` determines the number `zeroMode ω x`. -/
theorem zeroMode_eq_of_act {M : Type*} [AddCommGroup M] [Module K M]
    [VertexModule K (W1Inf K ε₁ ε₂ ψ) M] {ω : ℕ → K} {v : M} (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) (hv0 : v ≠ 0) {d : ℤ}
    {x : W1Inf K ε₁ ε₂ ψ} (hx : x ∈ wt K ε₁ ε₂ ψ d) {c : K} (h : act (R := K) (d - 1) x v = c • v) :
    zeroMode ε₁ ε₂ ψ ω x = c :=
  smul_left_injective K hv0 ((hv.act_eq_zeroMode_smul hx).symm.trans h)

variable (ω : ℕ → K)

/-- The zero mode of the vacuum acts by the number one. -/
theorem zeroMode_vac : zeroMode ε₁ ε₂ ψ ω (vac (𝕜 := K)) = 1 := by
  obtain ⟨M, _, _, _, v, hv0, hv⟩ := exists_isHighestWeight_of_weights ε₁ ε₂ ψ ω
  refine zeroMode_eq_of_act hv hv0 (d := 0) vac_mem_wt ?_
  rw [zero_sub, VertexModule.vac_neg_one, one_smul]

/-- `(J₋₁x)₀ v = J₀ x₀ v` for a highest weight vector `v`, on which `J₀` acts by `ω₀`. -/
theorem zeroMode_modeJ (x : W1Inf K ε₁ ε₂ ψ) :
    zeroMode ε₁ ε₂ ψ ω (prod (𝕜 := K) (-1) (J ε₁ ε₂ ψ) x) = ω 0 * zeroMode ε₁ ε₂ ψ ω x := by
  obtain ⟨M, _, _, _, v, hv0, hv⟩ := exists_isHighestWeight_of_weights ε₁ ε₂ ψ ω
  induction x using homogeneous_induction with
  | h0 => simp
  | hadd x y hx hy => rw [map_add, map_add, hx, hy, map_add, mul_add]
  | hhom d x hx =>
    refine zeroMode_eq_of_act hv hv0 (d := d + 1) ?_ ?_
    · have h := prod_mem_wt (J_mem_wt (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ)) hx (-1)
      rwa [show (1 + d - -1 - 1 : ℤ) = d + 1 by ring] at h
    · have hJ : ∀ n : ℤ, 0 < n → act (R := K) n (J ε₁ ε₂ ψ) v = 0 := fun n hn => hv.modeJ_of_pos hn
      rw [VertexModule.normal_formula, finiteSum_eq_single 0 fun j hj => ?_]
      · rw [HighestModule.act_eq_zero hv.raise hx (by omega), map_zero, zero_add, Nat.cast_zero, sub_zero]
        have h0 : act (R := K) 0 (J ε₁ ε₂ ψ) v = ω 0 • v := hv.modeJ_zero
        rw [h0, map_smul, show (d + 1 - 1 - 1 : ℤ) = d - 1 by ring, hv.act_eq_zeroMode_smul hx, smul_smul]
      · rw [HighestModule.act_eq_zero hv.raise hx (by omega), hJ j (by omega), map_zero, map_zero, add_zero]

/-- `(L₋₁x)₀ v = -d x₀ v` for a state `x` of weight `d` and a highest weight vector `v`. -/
theorem zeroMode_modeL {d : ℕ} {x : W1Inf K ε₁ ε₂ ψ} (hx : x ∈ wt K ε₁ ε₂ ψ d) :
    zeroMode ε₁ ε₂ ψ ω (prod (𝕜 := K) 0 (stress ε₁ ε₂ ψ) x) = -(d * zeroMode ε₁ ε₂ ψ ω x) := by
  obtain ⟨M, _, _, _, v, hv0, hv⟩ := exists_isHighestWeight_of_weights ε₁ ε₂ ψ ω
  refine zeroMode_eq_of_act hv hv0 (d := d + 1) ?_ ?_
  · have h := prod_mem_wt (stress_mem_wt ε₁ ε₂ ψ) hx 0
    rwa [show (2 + d - 0 - 1 : ℤ) = d + 1 by ring] at h
  · rw [stress_zero, VertexModule.act_T, show (d + 1 - 1 - 1 : ℤ) = d - 1 by ring, hv.act_eq_zeroMode_smul hx,
      smul_smul]
    congr 1
    push_cast
    ring

end Eigenvalues

end W1Infinity.W1Inf
