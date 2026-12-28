module

public import W1Infinity.LowSpin

import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Miura coefficients in free bosons and in the universal algebra

The Miura operator is `∑ₛ tgen s (-ε₃∂)^{λ-s}` with `λ = -ε₁ε₂ψ`. Its coefficient `tgen 0` is the vacuum, and
`tgen s = ε₁ε₂ u_s` for `s ≥ 1`. The field `tgen s` has weight `s` and is compatible with change of coefficients,
including specialization at `ε₁ε₂ = 0`. Its products with the current are given by `current_tgen` and
`current_tgen_of_lt`.

At level `N φ` with `ε₁, ε₂` units and `φ = -1/(ε₁ε₂)`, the map to free bosons takes `tgen s` to the recursively
defined `fockU`. The recursion for positive indices makes sense before imposing the normalization
`p φ = -1` on the free fields.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

variable {R : Type*} [CommRing R] [Algebra ℚ R]

section Fock

variable {φ : R}

/-- The first boson commutes with the fields of the others. -/
theorem boson_embedSucc {N : ℕ} (k : ℕ) (v : MultiHeisenbergVOA R N φ) :
    prod (𝕜 := R) (k : ℤ) (MultiHeisenbergVOA.J (κ := φ) (0 : Fin (N + 1)))
      (MultiHeisenbergVOA.embedSucc v) = 0 := by
  rw [MultiHeisenbergVOA.prod_J]
  rcases k with _ | r
  · rw [Nat.cast_zero, MultiHeisenbergVOA.aMode_zero, LinearMap.zero_apply]
  · apply MultiHeisenbergVOA.ext
    have e : ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 := by push_cast; rfl
    rw [e, MultiHeisenbergVOA.aMode_pos_val, MultiHeisenbergVOA.embedSucc_apply,
      MultiHeisenbergVOA.renameBosons_val, MvPolynomial.pderiv_eq_zero_of_notMem_vars, smul_zero]
    · rfl
    · intro h
      classical
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ h)
      exact Fin.succ_ne_zero _ (congrArg Prod.fst hx)

/-- The coefficients of the Miura operator of `N` bosons, normalized to start with `1`. -/
def fockU (p q φ : R) (N s : ℕ) : MultiHeisenbergVOA R N φ := p • miura p q φ N s

variable {p q : R}

/-- Without bosons all coefficients except the first one vanish. -/
theorem fockU_rank_zero (s : ℕ) : fockU p q φ 0 (s + 1) = 0 := by
  unfold fockU
  rw [miura_rank_zero, smul_zero]

/-- The recursion of the Miura transformation. -/
theorem fockU_succ_succ (N s : ℕ) : fockU p q φ (N + 1) (s + 1) =
    MultiHeisenbergVOA.embedSucc (fockU p q φ N (s + 1)) +
      (-q) • T (𝕜 := R) (MultiHeisenbergVOA.embedSucc (fockU p q φ N s)) +
      p • prod (𝕜 := R) (-1) (MultiHeisenbergVOA.J 0) (MultiHeisenbergVOA.embedSucc (fockU p q φ N s)) := by
  unfold fockU
  rw [miura_succ_succ]
  simp only [map_smul]
  module

variable (hp : p * φ = -1)
include hp

/-- The normalization identifies the leading coefficient with the vacuum. -/
theorem fockU_zero (N : ℕ) : fockU p q φ N 0 = vac (𝕜 := R) := by
  unfold fockU
  rw [miura_zero, smul_neg, smul_smul, hp, neg_smul, neg_neg, one_smul]

end Fock

namespace W1Inf

/-- The coefficients of the Miura operator: `tgen 0 = 1` and `tgen s = ε₁ε₂ u_s`. -/
def tgen (ε₁ ε₂ ψ : R) : ℕ → W1Inf R ε₁ ε₂ ψ
  | 0 => vac (𝕜 := R)
  | s + 1 => (ε₁ * ε₂) • gen ε₁ ε₂ ψ s

/-- The free-field realization sends each coefficient to its bosonic expression. -/
theorem toFock_tgen (ε₁ ε₂ : Rˣ) (N s : ℕ) : toFock ε₁ ε₂ N (tgen (ε₁ : R) ε₂ _ s) =
    fockU (ε₁ * ε₂ : R) (eps₃ (ε₁ : R) ε₂) (level₃ ε₁ ε₂) N s := by
  cases s with
  | zero => rw [fockU_zero (mul_level₃ ε₁ ε₂)]; exact VertexAlgHom.map_vac _
  | succ s =>
    change toFock ε₁ ε₂ N ((ε₁ * ε₂ : R) • gen (ε₁ : R) ε₂ _ s) = _
    rw [map_smul, toFock_gen]; rfl

/-- The Miura coefficients commute with change of scalars. -/
theorem map_tgen {S : Type*} [CommRing S] [Algebra ℚ S] {ε₁ ε₂ ψ : R} {ε₁' ε₂' ψ' : S}
    (f : R →+* S) (h₁ : f ε₁ = ε₁') (h₂ : f ε₂ = ε₂') (h₃ : f ψ = ψ') (s : ℕ) :
    map f h₁ h₂ h₃ (tgen ε₁ ε₂ ψ s) = tgen ε₁' ε₂' ψ' s := by
  cases s with
  | zero => exact (map_isVertexHom f h₁ h₂ h₃).map_vac
  | succ s =>
    change map f h₁ h₂ h₃ ((ε₁ * ε₂) • gen ε₁ ε₂ ψ s) = (ε₁' * ε₂') • gen ε₁' ε₂' ψ' s
    rw [map_smulₛₗ, map_gen, map_mul, h₁, h₂]

/-- The field `tgen s` has conformal weight `s`. -/
theorem tgen_mem_wt (ε₁ ε₂ ψ : R) (s : ℕ) : tgen ε₁ ε₂ ψ s ∈ wt R ε₁ ε₂ ψ s := by
  cases s with
  | zero => exact vac_mem_wt
  | succ s =>
    have h := Submodule.smul_mem _ (ε₁ * ε₂) (gen_mem_wt (R := R) (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) s)
    exact_mod_cast h

/-- **Products with the current**: `J₍ₖ₊₁₎(tgen s) = -(-ε₃)ᵏ (λ-s+1)⋯(λ-s+k+1) tgen (s-k-1)` for `k < s`. -/
theorem current_tgen (ε₁ ε₂ ψ : R) {s k : ℕ} (hk : k < s) :
    prod (𝕜 := R) ((k : ℤ) + 1) (J ε₁ ε₂ ψ) (tgen ε₁ ε₂ ψ s) =
      (-((-eps₃ ε₁ ε₂) ^ k * descPoch (lamOf ε₁ ε₂ ψ - s + (k + 1)) (k + 1))) •
        tgen ε₁ ε₂ ψ (s - (k + 1)) := by
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
  have hd := descPoch_add_natCast (lamOf ε₁ ε₂ ψ - ((r + 1 : ℕ) : R)) (k + 1)
  rw [Nat.cast_add k 1, Nat.cast_one] at hd
  change prod (𝕜 := R) ((k : ℤ) + 1) (J ε₁ ε₂ ψ) ((ε₁ * ε₂) • gen ε₁ ε₂ ψ r) = _
  rw [map_smul, hd]
  rcases Nat.lt_or_ge k r with h | h
  · obtain ⟨i, hi⟩ : ∃ i, r + 1 - (k + 1) = i + 1 := ⟨r - (k + 1), by omega⟩
    have hi' : r - (k + 1) = i := by omega
    rw [current_gen ε₁ ε₂ ψ h, hi, hi']
    change _ = _ • ((ε₁ * ε₂) • gen ε₁ ε₂ ψ i)
    rw [smul_comm]
    unfold currCoeff
    push_cast
    rfl
  · obtain rfl : k = r := by omega
    rw [current_gen_vac, Nat.sub_self, smul_smul]
    change _ = _ • vac (𝕜 := R)
    have e : ∀ i ∈ Finset.range k, lamOf ε₁ ε₂ ψ - ((k + 1 : ℕ) : R) + i + 1 = lamOf ε₁ ε₂ ψ - k + i :=
      fun i _ => by push_cast; ring
    congr 1
    rw [Finset.prod_range_succ, Finset.prod_congr rfl e]
    generalize ∏ i ∈ Finset.range k, (lamOf ε₁ ε₂ ψ - (k : R) + i) = P
    unfold lamOf
    push_cast
    ring

/-- `J₍ₖ₎(tgen s) = 0` for `k > s`. -/
theorem current_tgen_of_lt (ε₁ ε₂ ψ : R) {s k : ℕ} (hk : s < k) :
    prod (𝕜 := R) (k : ℤ) (J ε₁ ε₂ ψ) (tgen ε₁ ε₂ ψ s) = 0 :=
  current_of_weight ε₁ ε₂ ψ (tgen_mem_wt ε₁ ε₂ ψ s) (by exact_mod_cast hk)

end W1Inf
end W1Infinity
