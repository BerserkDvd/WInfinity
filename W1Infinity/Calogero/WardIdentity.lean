module

public import W1Infinity.Calogero.Hamiltonian
public import W1Infinity.Correlators.AddBoson
public import W1Infinity.Correlators.Rational

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The Ward identity for correlators of Miura operators

A *Miura family* in a vertex algebra with a current `J` and a field `X` is a sequence of fields `t₀ = |0⟩, t₁, t₂, …`,
the coefficients of an operator `M(x) = ∑ₛ tₛ(x) (a ∂)^(λ-s)`, whose operator products with `J` and `X` are
(`IsMiura`)

* `J(w) M(x) ∼ a⁻¹ [1/(w - x), M(x)]`,
* `X₍₀₎ M = a [∂², M] - b (:∂J M: + :M ∂J:)`.

Take the correlator of `n` Miura operators `Mᵢ(xᵢ)` with the parameters `aᵢ`, `bᵢ`, `λᵢ`, which may belong to different
families for the same `J` and `X`. The functional `ω` vanishes on the images of the creation modes of `J` and on the
image of `X₍₀₎`. The Ward identity (`ward`, and `ward_rational` for rational functions) expresses the sum over `i` of
the commutators of `aᵢ ∂ᵢ²` with the correlator by a sum over pairs of points. If the `aᵢ` are invertible and all
products `aᵢbᵢ` are equal to `-σ`, this sum is the commutator with the potential of the Calogero Hamiltonian

`H = ∑ᵢ aᵢ ∂ᵢ² - ∑_{i≠j} σ/(aᵢaⱼ) (xᵢ - xⱼ)⁻²`,

so the correlator commutes with `H` (`commutesWith_of_isMiura` in `W1Infinity.Calogero.Commutation`).

The action of `X₍₀₎` on Miura operators goes back to Gaiotto and Rapčák, arXiv:2012.04118, (2.43) and (3.10). For Miura
operators of one kind the identity follows from an intertwining relation of Gaiotto, Rapčák and Zhou,
arXiv:2309.16929v3, Theorem 16, for the element `t_{2,0}` of the algebra of M2 branes.

## Proof

The zero mode of `X` annihilates the vacuum on both sides, so the sum of the correlators with `X₍₀₎` acting at one point
vanishes. The kinetic terms are the commutators with `aᵢ ∂ᵢ²`. The fields `:∂ᵏJ t:` at the point `xᵢ` are contour
integrals of `J` around `xᵢ`; the contours are moved to the other points `xⱼ` (`cor_insert_vac`), where the operator
product of `J` with `Mⱼ` gives the commutator with a function of `xᵢ - xⱼ` (`ward`). The terms for the pairs `(i, j)`
and `(j, i)` add up to the commutator with the potential.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Calogero

open W1Infinity.VOA VertexSuperAlgebra W1Infinity.Configuration Ser
open W1Infinity.Algebra hiding invFact
open Finset (range)

universe u v

variable {R : Type u} [CommRing R] [Algebra ℚ R] {V : Type v} [AddCommGroup V] [Module R V] [VertexAlgebra R V]
  {ω : V →ₗ[R] R} {n : ℕ}

/-- `P n a b` is the product `a₍ₙ₎b`. -/
local notation "P" => prod (𝕜 := R) (V := V)

/-- **A Miura family** `t₀, t₁, …` for the current `J` and the field `X`, with the parameters `a`, `b`, `λ`. The
products with `J` and `X₍₀₎` are those of the coefficients of `∑ₛ tₛ (a ∂)^(λ-s)`. -/
structure IsMiura (J X : V) (a b lam : R) (t : ℕ → V) : Prop where
  /-- The leading coefficient is the vacuum. -/
  zero : t 0 = vac (𝕜 := R)
  /-- The fields are neutral. -/
  current_zero : ∀ s, P 0 J (t s) = 0
  /-- The products with the current. -/
  current : ∀ s k : ℕ, k < s →
    P ((k : ℤ) + 1) J (t s) = (-(a ^ k * descPoch (lam - s + (k + 1)) (k + 1))) • t (s - (k + 1))
  /-- The products with the current vanish by weight. -/
  current_lt : ∀ s k : ℕ, s < k → P (k : ℤ) J (t s) = 0
  /-- The zero mode of `X`. -/
  spin3 : ∀ s : ℕ, P 0 X (t s) = (2 : R) • T (𝕜 := R) (t (s + 1)) + a • T (𝕜 := R) (T (𝕜 := R) (t s)) -
    (2 * b) • P (-1) (T (𝕜 := R) J) (t s) - b • ∑ k ∈ range s,
      (invFact R (k + 1) * a ^ (k + 1) * descPoch (lam - s + (k + 1)) (k + 1)) •
        P (-1) ((T (𝕜 := R))^[k + 2] J) (t (s - (k + 1)))

namespace IsMiura

/-- Homomorphisms preserve Miura families. -/
theorem map {V' : Type*} [AddCommGroup V'] [Module R V'] [VertexAlgebra R V'] {J X : V} {a b lam : R} {t : ℕ → V}
    (h : IsMiura J X a b lam t) (f : VertexAlgHom R V V') : IsMiura (f J) (f X) a b lam fun s => f (t s) where
  zero := by rw [h.zero, VertexAlgHom.map_vac]
  current_zero s := by rw [← VertexAlgHom.map_prod, h.current_zero, map_zero]
  current s k hk := by rw [← VertexAlgHom.map_prod, h.current s k hk, map_smul]
  current_lt s k hk := by rw [← VertexAlgHom.map_prod, h.current_lt s k hk, map_zero]
  spin3 s := by
    rw [← VertexAlgHom.map_prod, h.spin3]
    simp only [map_sub, map_add, map_smul, map_sum, VertexAlgHom.map_prod, VertexAlgHom.map_T, hom_iter_T]

variable {J X : V} {a b lam : R} {t : ℕ → V} (h : IsMiura J X a b lam t)
include h

/-- The product `J₍q₎tₛ` for all `q ≥ 0`. -/
theorem current_nat (s q : ℕ) : P (q : ℤ) J (t s) =
    (if q = 0 ∨ s < q then 0 else -(a ^ (q - 1) * descPoch (lam - s + q) q)) • t (s - q) := by
  rcases q with _ | k
  · rw [ite_eq_left (Or.inl rfl), zero_smul]; exact_mod_cast h.current_zero s
  · by_cases hk : s < k + 1
    · rw [ite_eq_left (Or.inr hk), zero_smul, h.current_lt s _ hk]
    · rw [ite_eq_right (by omega), Nat.add_sub_cancel]
      have := h.current s k (by omega)
      push_cast at this ⊢
      exact this

/-- The product `X₍₀₎tₛ` as one sum. -/
theorem spin3_sum (s : ℕ) : P 0 X (t s) = (2 : R) • T (𝕜 := R) (t (s + 1)) + a • T (𝕜 := R) (T (𝕜 := R) (t s)) -
    ∑ k ∈ range (s + 1), ((if k = 0 then 2 else 1) * b * (a ^ k * genChoose (lam - s + k) k)) •
      P (-1) ((T (𝕜 := R))^[k + 1] J) (t (s - k)) := by
  rw [h.spin3, Finset.sum_range_succ', sub_sub]
  congr 1
  rw [add_comm]
  congr 1
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, ite_eq_right (Nat.succ_ne_zero k), ← invFact_mul_descPoch]
    congr 1
    push_cast
    ring
  · simp [genChoose_zero_right]

end IsMiura

/-! ### The correlator as a function of the field at one point -/

/-- The vacuum correlator as a function of the field at `xᵢ`. -/
def slot (ω : V →ₗ[R] R) (B : Fin n → V) (i : Fin n) : V →+ Ser R n where
  toFun y := cor ω (Function.update B i y) (vac (𝕜 := R))
  map_zero' := by
    have := cor_update_smul ω B i (0 : R) (0 : V) (vac (𝕜 := R))
    rwa [zero_smul, map_zero, zero_mul] at this
  map_add' y z := cor_update_add ω B i y z _

/-- The correlator with the field `y` at `xᵢ`. -/
theorem slot_apply (B : Fin n → V) (i : Fin n) (y : V) :
    slot ω B i y = cor ω (Function.update B i y) (vac (𝕜 := R)) := rfl

/-- The correlator is linear in the field at `xᵢ`. -/
theorem slot_smul (B : Fin n → V) (i : Fin n) (r : R) (y : V) : slot ω B i (r • y) = const R n r * slot ω B i y :=
  cor_update_smul ω B i r y _

/-- A derivative of the field at `xᵢ` is a derivative of the correlator. -/
theorem slot_T (B : Fin n → V) (i : Fin n) (y : V) : slot ω B i (T (𝕜 := R) y) = D i (slot ω B i y) :=
  cor_T ω B i y _

/-- The derivatives of a field `J` have the property `KillsCreation` if `J` has it. -/
theorem _root_.W1Infinity.KillsCreation.iter_T {J : V} (hJ : KillsCreation ω J) (p : ℕ) :
    KillsCreation ω ((T (𝕜 := R))^[p] J) := fun r v => by
  rw [prod_iter_T_left, map_smul, show -1 - (r : ℤ) - p = -1 - ((r + p : ℕ) : ℤ) by push_cast; ring, hJ, smul_zero]

/-! ### The insertion of a derivative of the current -/

/-- The numbers in the products `(∂ᵖJ)₍ₚ₊B₎tₛ = insertCoeff • t_{s-B}` for `B ≤ s`. -/
def insertCoeff (a lam : R) (s p B : ℕ) : R :=
  (-1) ^ p * (p.factorial * (p + B).choose p) * if B = 0 then 0 else -(a ^ (B - 1) * descPoch (lam - s + B) B)

section Families

variable {J X : V} {a b lam : Fin n → R} {t : Fin n → ℕ → V} (ht : ∀ i, IsMiura J X (a i) (b i) (lam i) (t i))
include ht

/-- The products of the derivatives of the current with the fields of a Miura family. -/
theorem iter_T_prod (j : Fin n) (s p q : ℕ) : P (q : ℤ) ((T (𝕜 := R))^[p] J) (t j s) =
    if q < p ∨ p + s < q then 0 else insertCoeff (a j) (lam j) s p (q - p) • t j (s - (q - p)) := by
  rw [prod_iter_T_left, Int.cast_natCast, genChoose_natCast]
  by_cases hq : q < p
  · rw [ite_eq_left (Or.inl hq), Nat.choose_eq_zero_of_lt hq, Nat.cast_zero, mul_zero, zero_smul]
  · obtain ⟨B, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hq)
    rw [show ((p + B : ℕ) : ℤ) - p = (B : ℕ) by push_cast; ring, (ht j).current_nat, smul_smul, Nat.add_sub_cancel_left]
    by_cases hB : s < B
    · rw [ite_eq_left (Or.inr hB), ite_eq_left (Or.inr (by omega)), mul_zero, zero_smul]
    · rw [ite_eq_right (show ¬ (p + B < p ∨ p + s < p + B) by omega), insertCoeff]
      congr 2
      · ring
      · by_cases h0 : B = 0 <;> simp [h0, hB]

/-- The insertion of `:(∂ᵖJ) y:` at the point `xᵢ` in a correlator of Miura fields. -/
theorem slot_insert (hJ : KillsCreation ω J) (s : Fin n → ℕ) (i : Fin n) (y : V) (p : ℕ) :
    slot ω (fun j => t j (s j)) i (P (-1) ((T (𝕜 := R))^[p] J) y) = ∑ j, ∑ B ∈ range (s j + 1),
      const R n (insertCoeff (a j) (lam j) (s j) p B) * (dInv i j ^ (p + B + 1) *
        cor ω (Function.update (Function.update (fun j => t j (s j)) i y) j (t j (s j - B))) (vac (𝕜 := R))) := by
  have hle (j : Fin n) : s j ≤ ∑ k, s k := Finset.single_le_sum (fun k _ => Nat.zero_le (s k)) (Finset.mem_univ j)
  rw [slot_apply, cor_insert_vac (hJ.iter_T p) y _ (Q := p + (∑ k, s k + 1)) fun j q hq => by
    rw [iter_T_prod ht, ite_eq_left (Or.inr (by have := hle j; omega))]]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hz (k : ℕ) : cor ω (Function.update (Function.update (fun j => t j (s j)) i y) j (0 : V)) (vac (𝕜 := R)) = 0 :=
    map_zero (slot ω (Function.update (fun j => t j (s j)) i y) j)
  rw [Finset.sum_range_add, Finset.sum_eq_zero fun q hq => by
    rw [iter_T_prod ht, ite_eq_left (Or.inl (Finset.mem_range.mp hq)), hz q, mul_zero], zero_add]
  refine (Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ (hle j))) fun B _ hB => ?_).symm.trans
    (Finset.sum_congr rfl fun B hB => ?_)
  · rw [Finset.mem_range, not_lt] at hB
    rw [iter_T_prod ht, ite_eq_left (Or.inr (by omega)), hz B, mul_zero]
  · rw [Finset.mem_range] at hB
    rw [iter_T_prod ht, ite_eq_right (by omega), Nat.add_sub_cancel_left, cor_update_smul]
    ring

omit ht in
/-- The correlator with the field `t⁽ⁱ⁾ₖ` at `xᵢ`. -/
theorem slot_family (s : Fin n → ℕ) (i : Fin n) (k : ℕ) :
    slot ω (fun j => t j (s j)) i (t i k) = corFam ω t (Function.update s i k) := by
  rw [slot_apply, corFam]
  refine congrArg (fun B => cor ω B (vac (𝕜 := R))) (funext fun j => ?_)
  by_cases h : j = i
  · subst h; rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne h, Function.update_of_ne h]

/-- **The Ward identity of `X`** for a correlator of Miura fields. -/
theorem ward (hJ : KillsCreation ω J) (hX : ∀ v, ω (P 0 X v) = 0) (s : Fin n → ℕ) :
    ∑ i, (2 * D i (corFam ω t (Function.update s i (s i + 1))) + const R n (a i) * D i (D i (corFam ω t s))) =
      ∑ i, ∑ j, ∑ A ∈ range (s i + 1), ∑ B ∈ range (s j + 1),
        const R n ((if A = 0 then 2 else 1) * b i * (a i ^ A * genChoose (lam i - s i + A) A) *
          insertCoeff (a j) (lam j) (s j) (A + 1) B) *
            (dInv i j ^ (A + B + 2) * corFam ω t (Function.update (Function.update s i (s i - A)) j (s j - B))) := by
  have h0 := cor_zero_mode hX fun i => t i (s i)
  have h1 (i : Fin n) : cor ω (Function.update (fun i => t i (s i)) i (P 0 X (t i (s i)))) (vac (𝕜 := R)) =
      2 * D i (corFam ω t (Function.update s i (s i + 1))) + const R n (a i) * D i (D i (corFam ω t s)) -
        ∑ j, ∑ A ∈ range (s i + 1), ∑ B ∈ range (s j + 1),
          const R n ((if A = 0 then 2 else 1) * b i * (a i ^ A * genChoose (lam i - s i + A) A) *
            insertCoeff (a j) (lam j) (s j) (A + 1) B) *
              (dInv i j ^ (A + B + 2) *
                corFam ω t (Function.update (Function.update s i (s i - A)) j (s j - B))) := by
    rw [(ht i).spin3_sum, ← slot_apply, map_sub, map_add, slot_smul, slot_smul, slot_T, slot_T, slot_T, slot_family,
      slot_family, Function.update_eq_self, map_ofNat, map_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [slot_smul, slot_insert ht hJ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [show A + 1 + B + 1 = A + B + 2 by ring]
    by_cases hij : i = j
    · rw [hij, dInv_self]; simp
    have hF : cor ω (Function.update (Function.update (fun j => t j (s j)) i (t i (s i - A))) j (t j (s j - B)))
        (vac (𝕜 := R)) = corFam ω t (Function.update (Function.update s i (s i - A)) j (s j - B)) := by
      refine congrArg (fun B => cor ω B (vac (𝕜 := R))) (funext fun k => ?_)
      by_cases hkj : k = j
      · subst hkj; rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hkj, Function.update_of_ne hkj]
        by_cases hki : k = i
        · subst hki; rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hki, Function.update_of_ne hki]
    rw [hF, map_mul (const R n) _ (insertCoeff _ _ _ _ _)]
    ring
  simp only [h1, Finset.sum_sub_distrib] at h0
  exact sub_eq_zero.mp h0

/-- The correlator does not depend on `xᵢ` if `s i = 0`. -/
theorem D_corFam {s : Fin n → ℕ} {i : Fin n} (hi : s i = 0) : D i (corFam ω t s) = 0 := by
  have h := slot_T (ω := ω) (fun j => t j (s j)) i (t i 0)
  rw [(ht i).zero, T_vac, map_zero, ← (ht i).zero, slot_family, ← hi, Function.update_eq_self] at h
  exact h.symm

/-- The correlator of the leading coefficients is `ω(|0⟩)`. -/
theorem corFam_zero : corFam ω t (0 : Fin n → ℕ) = const R n (ω (vac (𝕜 := R))) := by
  have h : (fun i => t i ((0 : Fin n → ℕ) i)) = fun _ => vac (𝕜 := R) := funext fun i => (ht i).zero
  rw [corFam, h, cor_vac]

/-! ### Rational functions -/

/-- The Ward identity for the rational functions `F s` whose expansions are the correlators. -/
theorem ward_rational (hJ : KillsCreation ω J) (hX : ∀ v, ω (P 0 X v) = 0) {F : (Fin n → ℕ) → ConfigRing n R}
    (hF : ∀ s, expand R n (F s) = corFam ω t s) (s : Fin n → ℕ) :
    ∑ i, (2 * ConfigRing.pderiv i (F (Function.update s i (s i + 1))) +
        a i • ConfigRing.pderiv i (ConfigRing.pderiv i (F s))) =
      ∑ i, ∑ j, ∑ A ∈ range (s i + 1), ∑ B ∈ range (s j + 1),
        ((if A = 0 then 2 else 1) * b i * (a i ^ A * genChoose (lam i - s i + A) A) *
          insertCoeff (a j) (lam j) (s j) (A + 1) B) • (ConfigRing.invDiff0 i j ^ (A + B + 2) *
            F (Function.update (Function.update s i (s i - A)) j (s j - B))) := by
  refine expand_injective ?_
  have h := ward ht hJ hX s
  simp only [map_sum, map_add, expand_smul, expand_pderiv, hF, map_mul, map_pow, map_ofNat] at h ⊢
  exact h

end Families

end W1Infinity.Calogero
