module

public import RectangularW.Super.Sphere.MiuraOperators
public import RectangularW.Super.Vacuum

import RectangularW.Sphere.TwoPoint
import RectangularW.Sphere.UniversalParameters
import RectangularW.Super.Sphere.FourPoint
import RectangularW.Super.VacuumWeights
import VertexAlgebraTools.Correlators.WardIdentities
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Two-point functions for even and odd indices

This is the version of `RectangularW.Sphere.TwoPoint` for matrices whose indices can be even or odd. Let `X` and `Y` be
fields of the conformal weights `k + 1` and `l + 1` and of the parities `r` and `s` in `W_{1+∞}` with matrix
coefficients. Their two-point function has only one term,

`⟨Y(x₁) X(x₀)⟩ = (-1)^{rs} V (x₀ - x₁)^{-k-l-2}`,   `V = ⟨0|X₍k+l+1₎Y⟩`   (`MatW1Inf.cor_two_fields_of_mem_wt`),

and the number `V` determines all matrix elements `⟨0|X₍ₘ₎Y₍ₙ₎|0⟩` (`MatW1Inf.vacExp_two_modes`).

* `MatW1Inf.vacExp_prod_gen_gen`: **the two-point functions of the generators** `u_k^{ab}` and `u_l^{a'b'}`, for all
  `ε₁, ε₃, c` in a commutative `ℚ`-algebra. They are given by the formula for ordinary matrices with the sign
  `σ(a,b,a') = (-1)^{|a||b| + |b||a'| + |a'||a|}` in front of `δ_{ab'} δ_{a'b}`. The numbers of the even and odd indices
  do not occur in the formula.
* `MatW1Inf.vacExp_prod_miuraField_same`: the two-point functions of the coefficients of one Miura operator
  (`MatW1Inf.miuraField`), for both kinds and units `ε₂`, `ε₃`. The formula is the one for ordinary matrices with the
  same sign.
* `MatW1Inf.vacExp_prod_miuraField_ne`: the two-point functions of the coefficients of two Miura operators of different
  kinds. The formula is the one for ordinary matrices with a sign: `(-1)^{|a||b|}`, if the first operator is of the
  first kind, and `(-1)^{|a||b| + |a| + |b|}` otherwise. Here `a` and `b` are the matrix indices of both fields.

*Proof.* The correlators of the generators for `K₁|K₂` are sums over the permutations of the points
(`MatW1Inf.famCor_gen_eq_sum`). For two points there are two terms, and they are two-point functions for matrices with
two even indices `0` and `1`: with the indices `(0,0), (1,1)` for the identity and `(0,1), (1,0)` for the exchange. The
coefficients of the first Miura operator are multiples of the generators, and those of the second one are the images of
such fields under a homomorphism that preserves the vacuum expectation value (`MatW1Inf.vacExp_dualConjHom`). For two
different kinds one uses the function of two pairs of degenerate fields in `RectangularW.Super.Sphere.FourPoint`, if all
numbers `1 + λ - m`, `m = 0, 1, 2, …`, are units, and universal parameters otherwise
(`RectangularW.Sphere.UniversalParameters`).
-/

@[expose] public section

noncomputable section

namespace RectangularW.Super

open VertexAlgebraTools VertexSuperAlgebra Calogero Ser
open Equiv (Perm swap)
open Finset (range)
open RectangularW.MatW1Inf (kindMass kindExponent kindExponent_true isUnit_kindExponent_sub isUnit_level
  mass_mul_descPoch_mul_mul map_kindMass map_kindExponent exists_universalParameters)

/-! ### Signs for two points -/

section Signs

variable {R : Type*} [CommRing R]

/-- For two points the sign for the order of the points, multiplied by the sign for the exchange of the two fields, is
the sign for passing the first field through the row at the second point. -/
private theorem orderSign_mul_koszulSign (α β : Fin 2 → Parity) :
    orderSign R α β * Parity.koszulSign R (α 0 + β 0) (α 1 + β 1) = Parity.koszulSign R (α 0 + β 0) (α 1) := by
  have h : passSign R (α 1 + β 1) β 1 = 1 := passSign_last _ _
  rw [orderSign, Fin.prod_univ_two, h, mul_one, passSign_zero, Fin.prod_univ_one, Fin.succ_zero_eq_one,
    Parity.koszulSign_add_right]
  linear_combination Parity.koszulSign R (α 0 + β 0) (α 1) * Parity.koszulSign_mul_self R (α 0 + β 0) (β 1)

variable {I : Type*} [DecidableEq I] (p : I → Parity) (a b a' b' : I)

/-- The signs in the two-point functions of one kind for the identity. -/
private theorem sign_one : Parity.koszulSign R (p a + p b) (p a') *
    (if ![b, b'] = ![a, a'] ∘ (1 : Perm (Fin 2)) then permSign R (p ∘ ![a, a']) 1 else 0) =
      dl R a b * dl R a' b' := by
  have h : ![b, b'] = ![a, a'] ∘ (1 : Perm (Fin 2)) ↔ a = b ∧ a' = b' := by
    rw [funext_iff, Fin.forall_fin_two, eq_comm, eq_comm (a := a')]; rfl
  rw [if_congr h rfl rfl, dl, dl, permSign_one]
  by_cases h1 : a = b <;> by_cases h2 : a' = b' <;> simp [h1, h2, Parity.add_self]

/-- The signs in the two-point functions of one kind for the exchange. -/
private theorem sign_swap : Parity.koszulSign R (p a + p b) (p a') *
    (if ![b, b'] = ![a, a'] ∘ swap (0 : Fin 2) 1 then permSign R (p ∘ ![a, a']) (swap 0 1) else 0) =
      triSign R p a b a' * (dl R a b' * dl R a' b) := by
  have h : ![b, b'] = ![a, a'] ∘ swap (0 : Fin 2) 1 ↔ a = b' ∧ a' = b := by
    rw [funext_iff, Fin.forall_fin_two, and_comm, eq_comm, eq_comm (a := a')]; rfl
  have h' : permSign R (p ∘ ![a, a']) (swap 0 1) = Parity.koszulSign R (p a) (p a') := by
    rw [permSign_swap _ Fin.zero_lt_one, show Finset.Ioo (0 : Fin 2) 1 = ∅ by decide, Finset.prod_empty, mul_one]; rfl
  rw [if_congr h rfl rfl, dl, dl, h']
  by_cases h1 : a = b'
  · by_cases h2 : a' = b
    · subst h2
      rw [triSign_self_right]
      cases p a <;> cases p a' <;> simp [h1, sgn]
    · simp [h2]
  · simp [h1]

/-- The signs in the two-point functions of two different kinds. -/
private theorem sign_contraction (j : Bool) : Parity.koszulSign R (p a + p b) (p a') *
    (sgn R (if j then p a else p b) * (dl R a a' * dl R b b')) =
      Parity.koszulSign R (p a) (p b) * (if j then 1 else sgn R (p a + p b)) * (dl R a a' * dl R b b') := by
  by_cases h : a = a'
  · subst h
    cases j <;> cases p a <;> cases p b <;> simp [sgn]
  · rw [dl_ne h, zero_mul, mul_zero, mul_zero, mul_zero]

/-- The matrix elements of the contraction with signs for two points, in any ring `S` with a homomorphism `f` from
`R`. -/
private theorem superContractionAt_two {S : Type*} [CommRing S] (f : R →+* S) (j : Bool) :
    superContractionAt S p j (0 : Fin 2) 1 ![a, a'] ![b, b'] =
      f (sgn R (if j then p a else p b) * (dl R a a' * dl R b b')) := by
  have h : (a = a' ∧ b = b' ∧ ∀ i : Fin 2, i ≠ 0 → i ≠ 1 → ![a, a'] i = ![b, b'] i) ↔ a = a' ∧ b = b' := by
    simp [Fin.forall_fin_two]
  have h' : betweenSign ℤ (p a + p b) (p ∘ ![a, a']) 0 1 = 1 := by
    rw [betweenSign_of_lt _ _ Fin.zero_lt_one, show Finset.Ioo (0 : Fin 2) 1 = ∅ by decide, Finset.prod_empty]
  rw [← superContractionAt_map p f, Matrix.map_apply]
  refine congrArg f ?_
  change (if a = a' ∧ b = b' ∧ ∀ i : Fin 2, i ≠ 0 → i ≠ 1 → ![a, a'] i = ![b, b'] i then
    ((sgn ℤ (if (0 : Fin 2) < 1 ↔ j = true then p a else p b) * betweenSign ℤ (p a + p b) (p ∘ ![a, a']) 0 1 : ℤ) : R)
      else 0) = _
  rw [h', mul_one, if_congr h rfl rfl, if_congr (iff_true_left Fin.zero_lt_one) rfl rfl, dl, dl]
  by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> cases j <;> cases p a <;> cases p b <;> simp [h1, h2, sgn]

end Signs

namespace MatW1Inf

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I]
  {p : I → Parity}

/-! ### Two fields of given weights -/

section TwoFields

variable {ε₁ ε₃ c : R} {k l : ℕ} {X Y : MatW1Inf p R ε₁ ε₃ c} (hX : X ∈ wt p ε₁ ε₃ c (k + 1))
  (hY : Y ∈ wt p ε₁ ε₃ c (l + 1))
include hX hY

/-- **The two-point function of two even or odd fields** `X` and `Y` of the conformal weights `k + 1` and `l + 1` and of
the parities `r` and `s` has only one term: `⟨Y(x₁) X(x₀)⟩ = (-1)^{rs} V (x₀ - x₁)^{-k-l-2}` with the number
`V = ⟨0|X₍k+l+1₎Y⟩`. -/
theorem cor_two_fields_of_mem_wt {r s : Parity} (hr : proj (𝕜 := R) r X = X) (hs : proj (𝕜 := R) s Y = Y) :
    cor (vacExp p ε₁ ε₃ c) ![X, Y] (vac (𝕜 := R)) =
      const R 2 (Parity.koszulSign R r s * vacExp p ε₁ ε₃ c (prod (𝕜 := R) (k + l + 1) X Y)) * dInv 0 1 ^ (k + l + 2) :=
  cor_two_fields_of_wt_of_homogeneous (weightGrading_cftType p ε₁ ε₃ c)
    (fun _ hd _ hx => vacExp_eq_zero_of_mem_wt hd hx) hX hY hr hs

/-- **The matrix elements of two modes.** Let `X` and `Y` be fields of the conformal weights `k + 1` and `l + 1`, and
let `V = ⟨0|X₍k+l+1₎Y⟩`. Then `⟨0|X₍ₘ₎Y₍₋₁₋ᵣ₎|0⟩ = C(m, r) V` for `m = k + l + 1 + r`, and the matrix elements for all
other integers `m` are zero. Here `r ≥ 0`. -/
theorem vacExp_two_modes (m : ℤ) (r : ℕ) :
    vacExp p ε₁ ε₃ c (prod (𝕜 := R) m X (prod (𝕜 := R) (-1 - r) Y (vac (𝕜 := R)))) =
      if m = k + l + 1 + r then ((k + l + 1 + r).choose r : R) * vacExp p ε₁ ε₃ c (prod (𝕜 := R) (k + l + 1) X Y)
      else 0 :=
  functional_two_modes (weightGrading_cftType p ε₁ ε₃ c) (fun _ hd _ hx => vacExp_eq_zero_of_mem_wt hd hx) hX hY m r

omit hX hY in
/-- The number in the two-point function of two fields, computed from the matrix of the correlators, which contains the
sign for the order of the points. -/
private theorem vacExp_prod_of_famCor {t : Fin 2 → ℕ → I → I → MatW1Inf p R ε₁ ε₃ c}
    (ht : ∀ i s a b, proj (𝕜 := R) (p a + p b) (t i s a b) = t i s a b) {s s' : ℕ} {a b a' b' : I}
    (h : t 0 s a b ∈ wt p ε₁ ε₃ c (k + 1)) (h' : t 1 s' a' b' ∈ wt p ε₁ ε₃ c (l + 1)) {r : R}
    (hr : famCor p (vacExp p ε₁ ε₃ c) t ![s, s'] ![a, a'] ![b, b'] = const R 2 r * dInv 0 1 ^ (k + l + 2)) :
    vacExp p ε₁ ε₃ c (prod (𝕜 := R) (k + l + 1) (t 0 s a b) (t 1 s' a' b')) =
      Parity.koszulSign R (p a + p b) (p a') * r := by
  have h1 : (fun i => t i (![s, s'] i) (![a, a'] i) (![b, b'] i)) = ![t 0 s a b, t 1 s' a' b'] :=
    funext fun i => by fin_cases i <;> rfl
  rw [famCor, h1, cor_two_fields_of_mem_wt h h' (ht _ _ _ _) (ht _ _ _ _), ← mul_assoc, ← map_mul, ← mul_assoc] at hr
  have h2 : Parity.koszulSign R (p a + p b) (p a') * _ = r := (congrArg (· * _) (orderSign_mul_koszulSign
    (p ∘ ![a, a']) (p ∘ ![b, b']))).symm.trans (const_mul_dInv_pow_injective _ hr)
  rw [← h2, ← mul_assoc, Parity.koszulSign_mul_self, one_mul]

end TwoFields

/-! ### The generators -/

variable (p) in
/-- **The two-point functions of the generators** of `W_{1+∞}` with matrix coefficients for even and odd indices, for
all `ε₁, ε₃, c` in a commutative `ℚ`-algebra. With `λ = ε₁c`

`⟨0|(u_k^{ab})₍k+l+1₎ u_l^{a'b'}⟩`
`  = (-1)^l c ∑ₘ (k+l-m)!/(m! (m+1)! (k-m)! (l-m)!) ε₃^{k+l-2m} [λ-1]_m [λ-m-1]_{k-m} [λ-m-1]_{l-m}`
`      (1²ε₃² - ε₁²)(2²ε₃² - ε₁²) ⋯ (m²ε₃² - ε₁²) (ε₁ δ_{ab} δ_{a'b'} + (m+1) ε₃ σ(a,b,a') δ_{ab'} δ_{a'b})`,

with `[x]ᵣ = x(x-1)⋯(x-r+1)` and `σ(a,b,a') = (-1)^{|a||b| + |b||a'| + |a'||a|}`. The sum is over
`0 ≤ m ≤ min(k, l)`. For even indices this is the formula in `RectangularW.Sphere.TwoPoint`. The numbers of the even and
odd indices do not occur in it. -/
theorem vacExp_prod_gen_gen (ε₁ ε₃ c : R) (k l : ℕ) (a b a' b' : I) :
    vacExp p ε₁ ε₃ c (prod (𝕜 := R) (k + l + 1) (gen p ε₁ ε₃ c k a b) (gen p ε₁ ε₃ c l a' b')) =
      (-1) ^ l * c * ∑ m ∈ range (min k l + 1),
        ((k + l - m).factorial / (m.factorial * (m + 1).factorial * (k - m).factorial * (l - m).factorial) : ℚ) •
          (ε₃ ^ (k + l - 2 * m) * descPoch (ε₁ * c - 1) m * descPoch (ε₁ * c - m - 1) (k - m) *
            descPoch (ε₁ * c - m - 1) (l - m) * (∏ j ∈ range m, ((j + 1) ^ 2 * ε₃ ^ 2 - ε₁ ^ 2)) *
              (ε₁ * (dl R a b * dl R a' b') + (m + 1) * ε₃ * (triSign R p a b a' * (dl R a b' * dl R a' b)))) := by
  -- the numbers for ordinary matrices with the indices `0` and `1`
  let E (σ : Perm (Fin 2)) : R := RectangularW.MatW1Inf.vacExp (Fin 2) ε₁ ε₃ c (prod (𝕜 := R) (k + l + 1)
    (RectangularW.MatW1Inf.gen ε₁ ε₃ c k 0 (σ 0)) (RectangularW.MatW1Inf.gen ε₁ ε₃ c l 1 (σ 1)))
  have h := vacExp_prod_of_famCor (t := fun _ => gen p ε₁ ε₃ c) (fun _ => gen_homog) (gen_mem_wt k a b)
    (gen_mem_wt l a' b') (r := ∑ σ : Perm (Fin 2),
      (if ![b, b'] = ![a, a'] ∘ σ then permSign R (p ∘ ![a, a']) σ else 0) * E σ) (by
    rw [famCor_gen_eq_sum p (.refl _), map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have h1 : (fun i => RectangularW.MatW1Inf.gen ε₁ ε₃ c (![k, l] i) i (σ i)) =
        ![RectangularW.MatW1Inf.gen ε₁ ε₃ c k 0 (σ 0), RectangularW.MatW1Inf.gen ε₁ ε₃ c l 1 (σ 1)] :=
      funext fun i => by fin_cases i <;> rfl
    rw [ite_mul, zero_mul, apply_ite (const R 2), map_zero, ite_mul, zero_mul, map_mul, mul_assoc,
      ← RectangularW.MatW1Inf.cor_two_fields_of_mem_wt (RectangularW.MatW1Inf.gen_mem_wt k _ _)
        (RectangularW.MatW1Inf.gen_mem_wt l _ _), ← h1]
    rfl)
  -- the two permutations and their signs
  refine h.trans ?_
  have h2 : (0 : Fin 2) ≠ 1 := by decide
  rw [show (Finset.univ : Finset (Perm (Fin 2))) = {1, swap 0 1} by decide, Finset.sum_pair (by decide), mul_add,
    ← mul_assoc, ← mul_assoc, sign_one, sign_swap]
  simp only [E, RectangularW.MatW1Inf.vacExp_prod_gen_gen, Perm.one_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right, dl_self, dl_ne h2, dl_ne h2.symm, Finset.mul_sum, ← Finset.sum_add_distrib,
    Algebra.smul_def]
  exact Finset.sum_congr rfl fun m _ => by ring

/-! ### The coefficients of the two Miura operators -/

section Kinds

/-- **The homomorphism `dualConjHom` preserves the vacuum expectation value**, if `ε₂` and `ε₃` are units, because it
preserves the vacuum and the conformal weights. -/
theorem vacExp_dualConjHom {ε₁ ε₂ ε₃ c c' κ : R} (hκ : κ * ε₃ = ε₁) (hε₃ : IsUnit ε₃) (hε₂ : IsUnit ε₂)
    (hK : sdim R p * ε₁ + ε₂ + ε₃ = 0) (hc : ε₃ * c = ε₂ * c') (x : MatW1Inf p R ε₁ ε₃ c) :
    vacExp p ε₁ ε₂ c' (dualConjHom p hκ hε₃ hK hc x) = vacExp p ε₁ ε₃ c x := by
  refine LinearMap.congr_fun (basis.ext (f₁ := (vacExp p ε₁ ε₂ c').comp (dualConjHom p hκ hε₃ hK hc).toLinearMap)
    fun m => ?_) x
  change vacExp p ε₁ ε₂ c' (dualConjHom p hκ hε₃ hK hc (basis m)) = _
  by_cases hm : m = .empty
  · rw [hm, ← vac_eq_basis, VertexAlgHom.map_vac, vacExp_vac, vacExp_vac]
  · rw [vacExp_basis hm]
    exact vacExp_eq_zero_of_mem_wt (Nat.cast_ne_zero.mpr fun h => hm (Subtype.ext (monWeight_eq_zero.mp h)))
      (dualConjHom_mem_wt hκ hε₃ hε₂ hK hc (basis_mem_wt m))

variable (ε₁ : R) (ε₂ ε₃ : Rˣ) (hε : sdim R p * ε₁ + ε₂ + ε₃ = 0) (c : R)

/-- **The two-point functions of the coefficients of one Miura operator**, for even and odd indices. Let `ε₂`, `ε₃` be
units, and let `∑ₛ tₛ(x) (-e∂)^{λ-s}` be the Miura operator of one of the two kinds, with the mass `e` and the exponent
`λ`. Then

`⟨0|(t_{k+1}^{ab})₍k+l+1₎ t_{l+1}^{a'b'}⟩`
`  = (-1)^l ε₁λ ∑ₘ (k+l-m)!/(m! (m+1)! (k-m)! (l-m)!) e^{k+l-2m} [λ-1]_m [λ-m-1]_{k-m} [λ-m-1]_{l-m}`
`      (1²e² - ε₁²)(2²e² - ε₁²) ⋯ (m²e² - ε₁²) (ε₁ δ_{ab} δ_{a'b'} + (m+1) e σ(a,b,a') δ_{ab'} δ_{a'b})`,

with `[x]ᵣ = x(x-1)⋯(x-r+1)` and `σ(a,b,a') = (-1)^{|a||b| + |b||a'| + |a'||a|}`. The sum is over
`0 ≤ m ≤ min(k, l)`. -/
theorem vacExp_prod_miuraField_same (j : Bool) (k l : ℕ) (a b a' b' : I) :
    vacExp p ε₁ (ε₃ : R) c (prod (𝕜 := R) (k + l + 1) (miuraField p ε₁ ε₂ ε₃ hε c j (k + 1) a b)
      (miuraField p ε₁ ε₂ ε₃ hε c j (l + 1) a' b')) =
      (-1) ^ l * (ε₁ * kindExponent ε₁ ε₂ ε₃ c j) * ∑ m ∈ range (min k l + 1),
        ((k + l - m).factorial / (m.factorial * (m + 1).factorial * (k - m).factorial * (l - m).factorial) : ℚ) •
          ((kindMass ε₂ ε₃ j : R) ^ (k + l - 2 * m) * descPoch (kindExponent ε₁ ε₂ ε₃ c j - 1) m *
            descPoch (kindExponent ε₁ ε₂ ε₃ c j - m - 1) (k - m) *
              descPoch (kindExponent ε₁ ε₂ ε₃ c j - m - 1) (l - m) *
                (∏ i ∈ range m, ((i + 1) ^ 2 * (kindMass ε₂ ε₃ j : R) ^ 2 - ε₁ ^ 2)) *
                  (ε₁ * (dl R a b * dl R a' b') +
                    (m + 1) * kindMass ε₂ ε₃ j * (triSign R p a b a' * (dl R a b' * dl R a' b)))) := by
  -- the formula for the first Miura operator of the algebra with the parameters `ε₁, ε₃, c`
  have key (ε₃ c : R) : vacExp p ε₁ ε₃ c (prod (𝕜 := R) (k + l + 1) (miuraSeq ε₁ (gen p ε₁ ε₃ c) (k + 1) a b)
      (miuraSeq ε₁ (gen p ε₁ ε₃ c) (l + 1) a' b')) = ε₁ * (ε₁ * _) :=
    (congrArg (vacExp p ε₁ ε₃ c) (by rw [miuraSeq, miuraSeq, map_smul, map_smul, LinearMap.smul_apply])).trans
      (((map_smul _ _ _).trans (congrArg _ (map_smul _ _ _))).trans
        (congrArg (fun y => ε₁ * (ε₁ * y)) (vacExp_prod_gen_gen p ε₁ ε₃ c k l a b a' b')))
  have h (c x : R) : ε₁ * (ε₁ * ((-1) ^ l * c * x)) = (-1) ^ l * (ε₁ * (ε₁ * c)) * x := by ring
  cases j with
  | true =>
    rw [kindExponent_true]
    exact (key ε₃ c).trans (h _ _)
  | false =>
    rw [miuraField, miuraField, ← VertexAlgHom.map_prod, vacExp_dualConjHom _ _ ε₃.isUnit]
    exact (key ε₂ _).trans (h _ _)

section DifferentKinds

/-- The number in the two-point function of the coefficients of two Miura operators of different kinds. -/
private def mixedValue {R I : Type*} [CommRing R] [DecidableEq I] (p : I → Parity) (ε₁ : R) (ε₂ ε₃ : Rˣ) (c : R)
    (j j' : Bool) (k l : ℕ) (a b a' b' : I) : R :=
  (-1) ^ (l + 1) * (k + l).choose k * ε₁ ^ 2 * (ε₃ * c) * (kindMass ε₂ ε₃ j : R) ^ k * (kindMass ε₂ ε₃ j' : R) ^ l *
    descPoch (kindExponent ε₁ ε₂ ε₃ c j - 1) k * descPoch (kindExponent ε₁ ε₂ ε₃ c j' - 1) l *
      (Parity.koszulSign R (p a) (p b) * (if j then 1 else sgn R (p a + p b)) * (dl R a a' * dl R b b'))

variable {ε₁ : R} {ε₂ ε₃ : Rˣ} (hε : sdim R p * ε₁ + ε₂ + ε₃ = 0) {c : R}

/-- The two-point functions of the coefficients of two Miura operators of different kinds, if all numbers `1 + λ - m`
are units. -/
private theorem vacExp_prod_ne_of_isUnit {j j' : Bool} (hj : j ≠ j')
    (h0 : ∀ j (m : ℕ), IsUnit (1 + kindExponent ε₁ ε₂ ε₃ c j - m)) (k l : ℕ) (a b a' b' : I) :
    vacExp p ε₁ (ε₃ : R) c (prod (𝕜 := R) (k + l + 1) (miuraField p ε₁ ε₂ ε₃ hε c j (k + 1) a b)
      (miuraField p ε₁ ε₂ ε₃ hε c j' (l + 1) a' b')) = mixedValue p ε₁ ε₂ ε₃ c j j' k l a b a' b' := by
  have hw (j : Bool) (s : ℕ) (a b : I) : pairField p ε₁ ε₂ ε₃ hε c j (s + 1) a b ∈ wt p ε₁ (ε₃ : R) c (s + 1) :=
    Submodule.smul_mem _ _ (by exact_mod_cast miuraField_mem_wt p ε₁ ε₂ ε₃ hε c j (s + 1) a b)
  -- the two-point function of the fields `pairField`
  have h := vacExp_prod_of_famCor (t := fun i => pairField p ε₁ ε₂ ε₃ hε c (![j, j'] i))
    (fun i s a b => (map_smul _ _ _).trans (congrArg _ (miuraField_homog p ε₁ ε₂ ε₃ hε c (![j, j'] i) s a b)))
    (hw j k a b) (hw j' l a' b') (r := (-1) ^ (k + 1) * (k + l).choose l * Ring.inverse (ε₃ * c) *
      (sgn R (if j then p a else p b) * (dl R a a' * dl R b b'))) (by
    rw [← expand_pairCorrelator p ε₁ ε₂ ε₃ hε c ![j, j'], pairCorrelator_two_ne_succ hε (kind := ![j, j']) hj
      (fun i => h0 _), Matrix.smul_apply, Matrix.smul_apply, Matrix.cons_val_zero, superContractionAt_two p a b a' b'
      (algebraMap R _), smul_eq_mul, map_mul, map_pow, expand_smul, expand_algebraMap, ← map_mul, mul_comm]
    rfl)
  rw [mul_left_comm, sign_contraction] at h
  -- the normalization
  have hl (j : Bool) := isUnit_kindExponent_sub (h0 j)
  rw [← smul_pairField hε j (hl j), ← smul_pairField hε j' (hl j'), map_smul, map_smul, map_smul,
    LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul, mixedValue, Nat.choose_symm_add]
  refine (congrArg (fun r => _ * (_ * r)) h).trans ?_
  linear_combination (k + l).choose l * (Parity.koszulSign R (p a) (p b) * (if j then 1 else sgn R (p a + p b)) *
    (dl R a a' * dl R b b')) * mass_mul_descPoch_mul_mul (ε₁ := ε₁) (ε₂ := ε₂) j (isUnit_level (h0 j)) j' k l

/-- The two-point functions of the coefficients of the Miura operators under a homomorphism of the base rings. -/
private theorem map_vacExp_prod_miuraField {R' : Type*} [CommRing R'] [Algebra ℚ R'] {ε₁' c' : R'} {ε₂' ε₃' : R'ˣ}
    (f : R →+* R') (h₁ : f ε₁ = ε₁') (h₂ : f ε₂ = ε₂') (h₃ : f ε₃ = ε₃') (hc : f c = c')
    (hε' : sdim R' p * ε₁' + ε₂' + ε₃' = 0) (j j' : Bool) (n : ℤ) (s r : ℕ) (a b a' b' : I) :
    f (vacExp p ε₁ (ε₃ : R) c (prod (𝕜 := R) n (miuraField p ε₁ ε₂ ε₃ hε c j s a b)
      (miuraField p ε₁ ε₂ ε₃ hε c j' r a' b'))) = vacExp p ε₁' (ε₃' : R') c' (prod (𝕜 := R') n
        (miuraField p ε₁' ε₂' ε₃' hε' c' j s a b) (miuraField p ε₁' ε₂' ε₃' hε' c' j' r a' b')) := by
  rw [← map_miuraField f h₁ h₂ h₃ hc hε hε', ← map_miuraField f h₁ h₂ h₃ hc hε hε',
    ← (map_isVertexHom f h₁ h₃ hc).map_prod]
  rfl

omit [Fintype I] [Nontrivial I] [Algebra ℚ R] in
/-- The numbers `mixedValue` under a homomorphism of the base rings. -/
private theorem map_mixedValue {R' : Type*} [CommRing R'] {ε₁' c' : R'} {ε₂' ε₃' : R'ˣ} (f : R →+* R')
    (h₁ : f ε₁ = ε₁') (h₂ : f ε₂ = ε₂') (h₃ : f ε₃ = ε₃') (hc : f c = c') (j j' : Bool) (k l : ℕ) (a b a' b' : I) :
    f (mixedValue p ε₁ ε₂ ε₃ c j j' k l a b a' b') = mixedValue p ε₁' ε₂' ε₃' c' j j' k l a b a' b' := by
  simp only [mixedValue, sgn, map_mul, map_pow, map_neg, map_one, map_natCast, map_sub, map_descPoch, map_dl,
    apply_ite f, LinearOPE.map_koszulSign, h₁, h₃, hc, map_kindMass f h₂ h₃, map_kindExponent f h₁ h₂ h₃ hc]

variable (ε₁ ε₂ ε₃ c) in
/-- **The two-point functions of the coefficients of two Miura operators of different kinds**, for even and odd indices.
Let `ε₂`, `ε₃` be units, let `∑ₛ tₛ(x) (-e∂)^{λ-s}` be the Miura operator of one kind and `∑ₛ t̃ₛ(x) (-ẽ∂)^{λ̃-s}` that
of the other kind. Then

`⟨0|(t_{k+1}^{ab})₍k+l+1₎ t̃_{l+1}^{a'b'}⟩ = (-1)^{l+1} C(k+l, k) ε₁² ε₃ c e^k ẽ^l [λ-1]_k [λ̃-1]_l s δ_{aa'} δ_{bb'}`,

with `[x]ᵣ = x(x-1)⋯(x-r+1)`. The sign is `s = (-1)^{|a||b|}` if the first operator is of the first kind, and
`s = (-1)^{|a||b| + |a| + |b|}` if it is of the second kind. -/
theorem vacExp_prod_miuraField_ne {j j' : Bool} (hj : j ≠ j') (k l : ℕ) (a b a' b' : I) :
    vacExp p ε₁ (ε₃ : R) c (prod (𝕜 := R) (k + l + 1) (miuraField p ε₁ ε₂ ε₃ hε c j (k + 1) a b)
      (miuraField p ε₁ ε₂ ε₃ hε c j' (l + 1) a' b')) =
        (-1) ^ (l + 1) * (k + l).choose k * ε₁ ^ 2 * (ε₃ * c) * (kindMass ε₂ ε₃ j : R) ^ k *
          (kindMass ε₂ ε₃ j' : R) ^ l * descPoch (kindExponent ε₁ ε₂ ε₃ c j - 1) k *
            descPoch (kindExponent ε₁ ε₂ ε₃ c j' - 1) l *
              (Parity.koszulSign R (p a) (p b) * (if j then 1 else sgn R (p a + p b)) * (dl R a a' * dl R b b')) := by
  change _ = mixedValue p ε₁ ε₂ ε₃ c j j' k l a b a' b'
  obtain ⟨S, F, _, _, _, _, f, i, e₁, t, e₂, e₃, h, h₁, h₂, h₃, hc, hi, h', h0⟩ :=
    exists_universalParameters (K := sdim ℤ p) (by rwa [intCast_sdim]) c
  rw [intCast_sdim] at h h'
  rw [← map_vacExp_prod_miuraField h f h₁ h₂ h₃ hc hε, ← map_mixedValue f h₁ h₂ h₃ hc]
  -- the formula in the field
  refine congrArg f (hi ?_)
  rw [map_vacExp_prod_miuraField h i rfl rfl rfl rfl h', map_mixedValue (ε₂' := Units.map i.toMonoidHom e₂)
    (ε₃' := Units.map i.toMonoidHom e₃) i rfl rfl rfl rfl]
  exact vacExp_prod_ne_of_isUnit h' hj h0 k l a b a' b'

end DifferentKinds

end Kinds

end MatW1Inf

end RectangularW.Super
