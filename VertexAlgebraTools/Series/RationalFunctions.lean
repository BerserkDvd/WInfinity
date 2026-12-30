module

public import VertexAlgebraTools.Algebra.Derivations
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rational functions with poles on the diagonals, and their partial derivatives

Let `𝕜` be a commutative ring. This file contains the ring of the rational functions of `n` points `z₁, …, zₙ` that have
poles only on the diagonals `zᵣ = zₛ`. By definition it is the localization `𝕜[z₁, …, zₙ][Δ⁻¹]` at the product
`Δ = ∏_{r<s} (zᵣ - zₛ)` (`ConfigRing n 𝕜`, with `Δ = vandermonde n 𝕜`). In Lean the points are numbered from `0` to
`n - 1`.

* `ConfigRing.z r` is the coordinate `zᵣ`. All differences `zᵣ - zₛ`, `r ≠ s`, are invertible
  (`ConfigRing.isUnit_z_sub_z`).
* `ConfigRing.invDiff r s h` is `1/(zᵣ - zₛ)`, where `h` is a proof of `r ≠ s`. `ConfigRing.invDiff0 r s` is the same
  function without such a proof, and `0` for `r = s`.
* `ConfigRing.invDiff_arnold`: Arnold's relation `1/(z₁₂z₂₃) + 1/(z₂₃z₃₁) + 1/(z₃₁z₁₂) = 0`, `zᵣₛ = zᵣ - zₛ`, for any
  three different points. `ConfigRing.invDiff0_arnold_weighted` is the relation
  `z₁/(z₁₂z₁₃) + z₂/(z₂₁z₂₃) + z₃/(z₃₁z₃₂) = 0`.
* `ConfigRing.permAct w`: a permutation `w` of the points acts by the automorphism with `zᵣ ↦ z_{w(r)}`.
* `ConfigRing.pderiv r`: the partial derivative `∂ᵣ`, a derivation with `∂ᵣzₛ = δᵣₛ` (`ConfigRing.pderiv_z`). The
  partial derivatives commute (`ConfigRing.pderiv_comm`), and `w(∂ᵣf) = ∂_{w(r)}(w(f))` (`ConfigRing.permAct_pderiv`).
  `ConfigRing.pderiv_invDiff` gives the derivatives of `1/(zᵣ - zₛ)`.
* `ConfigRing.algHom_ext`, `ConfigRing.algDeriv_ext_z`: homomorphisms of `𝕜`-algebras from this ring and derivations of
  this ring are determined by their values on the coordinates. This is how one proves that the `∂ᵣ` commute and that
  they are compatible with the permutations.

To extend `∂ᵣ` from polynomials to the localization, a derivation `D` is written as the homomorphism `f ↦ f + D(f)ε` to
the dual numbers, `ε² = 0`. Since `Δ + ∂ᵣ(Δ)ε` is invertible, this homomorphism extends to the localization
(`ConfigRing.pderivTsze`). The ring `𝕜` can have zero divisors. The expansion of these functions into Laurent series is
not in this file, but in `VertexAlgebraTools.Series.Expansion`.

*Sources.* V. I. Arnold, *The cohomology ring of the colored braid group*, Math. Notes 5 (1969), 138–140, has the
relation for the forms `d log(zᵣ - zₛ)`. For the functions `1/(zᵣ - zₛ)` see D. Moseley, N. Proudfoot and B. Young, *The
Orlik-Terao algebra and the cohomology of configuration space*, arXiv:1603.01189v3, Section 2.1.
-/

@[expose] public section

noncomputable section


namespace VertexAlgebraTools

/-- The finite set of the pairs `(r, s)` with `r < s`, where `r` and `s` are indices of the `n` points. -/
def orderedPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2

theorem mem_orderedPairs {n : ℕ} {p : Fin n × Fin n} :
    p ∈ orderedPairs n ↔ p.1 < p.2 := by
  simp [orderedPairs]

/-- The product `Δ = ∏_{r<s} (zᵣ - zₛ)` of the differences of the variables, a polynomial in `z₁, …, zₙ` over an
arbitrary commutative ring `𝕜`. Up to a sign it is the Vandermonde determinant. -/
def vandermonde (n : ℕ) (𝕜 : Type*) [CommRing 𝕜] : MvPolynomial (Fin n) 𝕜 :=
  ∏ p ∈ orderedPairs n, (MvPolynomial.X p.1 - MvPolynomial.X p.2)

/-- The ring `𝕜[z₁, …, zₙ][Δ⁻¹]` of the rational functions of `n` points that have poles only on the diagonals
`zᵣ = zₛ`, over an arbitrary commutative ring `𝕜`. It is the localization of the polynomial ring at the powers of
`Δ = vandermonde n 𝕜`. -/
abbrev ConfigRing (n : ℕ) (𝕜 : Type*) [CommRing 𝕜] :=
  Localization.Away (vandermonde n 𝕜)

namespace ConfigRing

section Basic

variable {n : ℕ} {𝕜 : Type*} [CommRing 𝕜]

/-- The homomorphism of `𝕜`-algebras from the polynomials in `z₁, …, zₙ` to their localization `ConfigRing n 𝕜`. -/
def toConfig : MvPolynomial (Fin n) 𝕜 →ₐ[𝕜] ConfigRing n 𝕜 :=
  IsScalarTower.toAlgHom 𝕜 (MvPolynomial (Fin n) 𝕜) (ConfigRing n 𝕜)

theorem toConfig_apply (p : MvPolynomial (Fin n) 𝕜) :
    toConfig (n := n) (𝕜 := 𝕜) p = algebraMap (MvPolynomial (Fin n) 𝕜) (ConfigRing n 𝕜) p :=
  rfl

/-- The coordinate `zᵣ` as an element of `ConfigRing n 𝕜`. In Lean the index `r` runs from `0` to `n - 1`. -/
def z (r : Fin n) : ConfigRing n 𝕜 :=
  toConfig (MvPolynomial.X r)

/-- A homomorphism of `𝕜`-algebras from `ConfigRing n 𝕜` is determined by its values on the coordinates: if
`f(zᵣ) = g(zᵣ)` for all `r`, then `f = g`. -/
theorem algHom_ext {S : Type*} [Semiring S] [Algebra 𝕜 S]
    {f g : ConfigRing n 𝕜 →ₐ[𝕜] S}
    (hz : ∀ r : Fin n, f (z r) = g (z r)) : f = g := by
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (vandermonde n 𝕜))
  apply MvPolynomial.ringHom_ext
  · intro c
    change f (algebraMap 𝕜 (ConfigRing n 𝕜) c) = g (algebraMap 𝕜 (ConfigRing n 𝕜) c)
    rw [AlgHom.commutes, AlgHom.commutes]
  · intro r
    exact hz r

/-- The polynomial `zᵣ - zₛ` divides `Δ = vandermonde n 𝕜` if `r ≠ s`. -/
theorem diff_dvd_vandermonde {r s : Fin n} (h : r ≠ s) :
    (MvPolynomial.X r - MvPolynomial.X s : MvPolynomial (Fin n) 𝕜) ∣ vandermonde n 𝕜 := by
  have hdvd_lt : ∀ {a b : Fin n}, a < b →
      (MvPolynomial.X a - MvPolynomial.X b : MvPolynomial (Fin n) 𝕜) ∣ vandermonde n 𝕜 := by
    intro a b hab
    have hp0 : (a, b) ∈ orderedPairs n := mem_orderedPairs.mpr hab
    unfold vandermonde
    rw [← Finset.mul_prod_erase (orderedPairs n)
      (fun p : Fin n × Fin n => (MvPolynomial.X p.1 - MvPolynomial.X p.2 : MvPolynomial (Fin n) 𝕜)) hp0]
    exact dvd_mul_right _ _
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact hdvd_lt hlt
  · rcases hdvd_lt hgt with ⟨q, hq⟩
    refine ⟨-q, ?_⟩
    rw [hq]; ring

/-- The difference `zᵣ - zₛ` is invertible in `ConfigRing n 𝕜` if `r ≠ s`. -/
theorem isUnit_z_sub_z {r s : Fin n} (h : r ≠ s) :
    IsUnit (z (n := n) (𝕜 := 𝕜) r - z s) := by
  have hdvd := diff_dvd_vandermonde (𝕜 := 𝕜) h
  have hmap : toConfig (n := n) (𝕜 := 𝕜) (MvPolynomial.X r - MvPolynomial.X s) = z r - z s := by
    simp [z]
  rw [← hmap]
  exact IsLocalization.Away.isUnit_of_dvd (vandermonde n 𝕜) hdvd

/-- The function `1/(zᵣ - zₛ)` in `ConfigRing n 𝕜` for `r ≠ s`. The argument `h` is a proof of `r ≠ s`. -/
def invDiff (r s : Fin n) (h : r ≠ s) : ConfigRing n 𝕜 :=
  ((isUnit_z_sub_z (𝕜 := 𝕜) h).unit⁻¹ : (ConfigRing n 𝕜)ˣ)

@[simp]
theorem z_sub_z_mul_invDiff (r s : Fin n) (h : r ≠ s) :
    (z (𝕜 := 𝕜) r - z s) * invDiff r s h = 1 :=
  (isUnit_z_sub_z (𝕜 := 𝕜) h).mul_val_inv

@[simp]
theorem invDiff_mul_z_sub_z (r s : Fin n) (h : r ≠ s) :
    invDiff (𝕜 := 𝕜) r s h * (z r - z s) = 1 :=
  (isUnit_z_sub_z (𝕜 := 𝕜) h).val_inv_mul

/-- If `(zᵣ - zₛ) x = 1` for an element `x` of `ConfigRing n 𝕜` and `r ≠ s`, then `x = 1/(zᵣ - zₛ)`. -/
theorem eq_invDiff_of_mul_eq_one {r s : Fin n} (h : r ≠ s) {x : ConfigRing n 𝕜}
    (hx : (z r - z s) * x = 1) : x = invDiff r s h := by
  calc x = 1 * x := (one_mul x).symm
    _ = (invDiff r s h * (z r - z s)) * x := by rw [invDiff_mul_z_sub_z]
    _ = invDiff r s h * ((z r - z s) * x) := mul_assoc _ _ _
    _ = invDiff r s h := by rw [hx, mul_one]

/-- The function `1/(zᵣ - zₛ)` is antisymmetric: `1/(zₛ - zᵣ) = -1/(zᵣ - zₛ)` for `r ≠ s`. -/
theorem invDiff_swap (r s : Fin n) (h : r ≠ s) :
    invDiff (𝕜 := 𝕜) s r h.symm = -invDiff r s h := by
  symm
  apply eq_invDiff_of_mul_eq_one h.symm
  calc (z (𝕜 := 𝕜) s - z r) * -invDiff r s h
      = (z r - z s) * invDiff r s h := by ring
    _ = 1 := z_sub_z_mul_invDiff r s h

/-- Arnold's relation: `1/(zᵣₛzₛₜ) + 1/(zₛₜzₜᵣ) + 1/(zₜᵣzᵣₛ) = 0`, where `zᵣₛ = zᵣ - zₛ`, for any three different points
`r`, `s`, `t`. -/
theorem invDiff_arnold {r s t : Fin n} (hrs : r ≠ s) (hst : s ≠ t) (htr : t ≠ r) :
    invDiff (𝕜 := 𝕜) r s hrs * invDiff s t hst +
      invDiff s t hst * invDiff t r htr +
      invDiff t r htr * invDiff r s hrs = 0 := by
  have h0 : ((z (𝕜 := 𝕜) r - z s) + (z s - z t) + (z t - z r)) *
      (invDiff r s hrs * invDiff s t hst * invDiff t r htr) = 0 := by
    have hz : (z (𝕜 := 𝕜) r - z s) + (z s - z t) + (z t - z r) = 0 := by ring
    rw [hz, zero_mul]
  have h1 : (z (𝕜 := 𝕜) r - z s) * (invDiff r s hrs * invDiff s t hst * invDiff t r htr) =
      invDiff s t hst * invDiff t r htr := by
    calc (z (𝕜 := 𝕜) r - z s) * (invDiff r s hrs * invDiff s t hst * invDiff t r htr)
        = ((z r - z s) * invDiff r s hrs) * (invDiff s t hst * invDiff t r htr) := by ring
      _ = invDiff s t hst * invDiff t r htr := by rw [z_sub_z_mul_invDiff, one_mul]
  have h2 : (z (𝕜 := 𝕜) s - z t) * (invDiff r s hrs * invDiff s t hst * invDiff t r htr) =
      invDiff t r htr * invDiff r s hrs := by
    calc (z (𝕜 := 𝕜) s - z t) * (invDiff r s hrs * invDiff s t hst * invDiff t r htr)
        = ((z s - z t) * invDiff s t hst) * (invDiff t r htr * invDiff r s hrs) := by ring
      _ = invDiff t r htr * invDiff r s hrs := by rw [z_sub_z_mul_invDiff, one_mul]
  have h3 : (z (𝕜 := 𝕜) t - z r) * (invDiff r s hrs * invDiff s t hst * invDiff t r htr) =
      invDiff r s hrs * invDiff s t hst := by
    calc (z (𝕜 := 𝕜) t - z r) * (invDiff r s hrs * invDiff s t hst * invDiff t r htr)
        = ((z t - z r) * invDiff t r htr) * (invDiff r s hrs * invDiff s t hst) := by ring
      _ = invDiff r s hrs * invDiff s t hst := by rw [z_sub_z_mul_invDiff, one_mul]
  rw [add_mul, add_mul, h1, h2, h3] at h0
  calc invDiff (𝕜 := 𝕜) r s hrs * invDiff s t hst +
        invDiff s t hst * invDiff t r htr +
        invDiff t r htr * invDiff r s hrs
      = invDiff s t hst * invDiff t r htr +
        invDiff t r htr * invDiff r s hrs +
        invDiff r s hrs * invDiff s t hst := by ring
    _ = 0 := h0

/-- The function `1/(zᵣ - zₛ)` if `r ≠ s`, and `0` if `r = s`. The definition needs no proof of `r ≠ s`, so it can be
used in sums over all pairs of indices. -/
def invDiff0 (r s : Fin n) : ConfigRing n 𝕜 :=
  if h : r = s then 0 else invDiff r s h

@[simp]
theorem invDiff0_self (r : Fin n) : invDiff0 (𝕜 := 𝕜) r r = 0 := by
  simp [invDiff0]

theorem invDiff0_of_ne {r s : Fin n} (h : r ≠ s) :
    invDiff0 (𝕜 := 𝕜) r s = invDiff r s h := by
  simp [invDiff0, h]

theorem invDiff0_swap (r s : Fin n) :
    invDiff0 (𝕜 := 𝕜) s r = -invDiff0 r s := by
  by_cases h : r = s
  · subst h; simp
  · rw [invDiff0_of_ne (Ne.symm h), invDiff0_of_ne h, invDiff_swap r s h]

theorem z_sub_z_mul_invDiff0 (r s : Fin n) :
    (z (𝕜 := 𝕜) r - z s) * invDiff0 r s = if r = s then 0 else 1 := by
  by_cases h : r = s
  · subst h; simp
  · simp [invDiff0_of_ne h, h]

/-- A form of Arnold's relation: `1/(zᵣₛzᵣₜ) + 1/(zₛᵣzₛₜ) + 1/(zₜᵣzₜₛ) = 0`, where `zᵣₛ = zᵣ - zₛ`, for any three
different points `r`, `s`, `t`. The left side is minus the one of `invDiff_arnold`. -/
theorem invDiff0_arnold_common {r s t : Fin n} (hrs : r ≠ s) (hst : s ≠ t) (htr : t ≠ r) :
    invDiff0 (𝕜 := 𝕜) r s * invDiff0 r t +
      invDiff0 s r * invDiff0 s t +
      invDiff0 t r * invDiff0 t s = 0 := by
  rw [invDiff0_of_ne hrs, invDiff0_of_ne htr.symm, invDiff0_of_ne hrs.symm,
    invDiff0_of_ne hst, invDiff0_of_ne htr, invDiff0_of_ne hst.symm,
    invDiff_swap t r htr, invDiff_swap r s hrs, invDiff_swap s t hst]
  have h := invDiff_arnold (𝕜 := 𝕜) hrs hst htr
  calc invDiff r s hrs * -invDiff t r htr + -invDiff r s hrs * invDiff s t hst +
        invDiff t r htr * -invDiff s t hst
      = -(invDiff r s hrs * invDiff s t hst + invDiff s t hst * invDiff t r htr +
          invDiff t r htr * invDiff r s hrs) := by ring
    _ = 0 := by rw [h, neg_zero]

/-- The relation `zᵣ/(zᵣₛzᵣₜ) + zₛ/(zₛᵣzₛₜ) + zₜ/(zₜᵣzₜₛ) = 0`, where `zᵣₛ = zᵣ - zₛ`, for any three different points
`r`, `s`, `t`. -/
theorem invDiff0_arnold_weighted {r s t : Fin n} (hrs : r ≠ s) (hst : s ≠ t) (htr : t ≠ r) :
    z (𝕜 := 𝕜) r * invDiff0 r s * invDiff0 r t +
      z s * invDiff0 s r * invDiff0 s t +
      z t * invDiff0 t r * invDiff0 t s = 0 := by
  rw [invDiff0_of_ne hrs, invDiff0_of_ne htr.symm, invDiff0_of_ne hrs.symm,
    invDiff0_of_ne hst, invDiff0_of_ne htr, invDiff0_of_ne hst.symm,
    invDiff_swap t r htr, invDiff_swap r s hrs, invDiff_swap s t hst]
  have h0 : (z (𝕜 := 𝕜) r * (z s - z t) + z s * (z t - z r) + z t * (z r - z s)) *
      (invDiff r s hrs * invDiff s t hst * invDiff t r htr) = 0 := by
    have hz : z (𝕜 := 𝕜) r * (z s - z t) + z s * (z t - z r) + z t * (z r - z s) = 0 := by ring
    rw [hz, zero_mul]
  have h1 : z (𝕜 := 𝕜) r * (z s - z t) * (invDiff r s hrs * invDiff s t hst * invDiff t r htr) =
      z r * invDiff r s hrs * invDiff t r htr := by
    calc z (𝕜 := 𝕜) r * (z s - z t) * (invDiff r s hrs * invDiff s t hst * invDiff t r htr)
        = ((z s - z t) * invDiff s t hst) * (z r * invDiff r s hrs * invDiff t r htr) := by ring
      _ = z r * invDiff r s hrs * invDiff t r htr := by rw [z_sub_z_mul_invDiff, one_mul]
  have h2 : z (𝕜 := 𝕜) s * (z t - z r) * (invDiff r s hrs * invDiff s t hst * invDiff t r htr) =
      z s * invDiff r s hrs * invDiff s t hst := by
    calc z (𝕜 := 𝕜) s * (z t - z r) * (invDiff r s hrs * invDiff s t hst * invDiff t r htr)
        = ((z t - z r) * invDiff t r htr) * (z s * invDiff r s hrs * invDiff s t hst) := by ring
      _ = z s * invDiff r s hrs * invDiff s t hst := by rw [z_sub_z_mul_invDiff, one_mul]
  have h3 : z (𝕜 := 𝕜) t * (z r - z s) * (invDiff r s hrs * invDiff s t hst * invDiff t r htr) =
      z t * invDiff t r htr * invDiff s t hst := by
    calc z (𝕜 := 𝕜) t * (z r - z s) * (invDiff r s hrs * invDiff s t hst * invDiff t r htr)
        = ((z r - z s) * invDiff r s hrs) * (z t * invDiff t r htr * invDiff s t hst) := by ring
      _ = z t * invDiff t r htr * invDiff s t hst := by rw [z_sub_z_mul_invDiff, one_mul]
  rw [add_mul, add_mul, h1, h2, h3] at h0
  calc z r * invDiff r s hrs * -invDiff t r htr + z s * -invDiff r s hrs * invDiff s t hst +
        z t * invDiff t r htr * -invDiff s t hst
      = -(z r * invDiff r s hrs * invDiff t r htr + z s * invDiff r s hrs * invDiff s t hst +
          z t * invDiff t r htr * invDiff s t hst) := by ring
    _ = 0 := by rw [h0, neg_zero]

/-! ### Permutations of the points -/

private def permPair (w : Equiv.Perm (Fin n)) (p : Fin n × Fin n) : Fin n × Fin n :=
  if w p.1 < w p.2 then (w p.1, w p.2) else (w p.2, w p.1)

private lemma permPair_mem {w : Equiv.Perm (Fin n)} {p : Fin n × Fin n}
    (hp : p ∈ orderedPairs n) : permPair w p ∈ orderedPairs n := by
  rw [mem_orderedPairs] at hp ⊢
  unfold permPair
  split_ifs with h
  · exact h
  · exact lt_of_le_of_ne (not_lt.mp h) (w.injective.ne (ne_of_gt hp))

private lemma permPair_inv (w : Equiv.Perm (Fin n)) {p : Fin n × Fin n}
    (hp : p ∈ orderedPairs n) : permPair w⁻¹ (permPair w p) = p := by
  rw [mem_orderedPairs] at hp
  unfold permPair
  split_ifs with h1 h2 h3
  · simp
  · simp at h2; exact absurd hp (not_lt.mpr h2)
  · simp at h3; exact absurd hp (not_lt.mpr (le_of_lt h3))
  · simp

/-- A permutation `w` of the variables changes the polynomial `Δ = vandermonde n 𝕜` at most by a sign. So the permuted
polynomial is invertible in `ConfigRing n 𝕜`, like `Δ`. -/
theorem isUnit_toConfig_rename_vandermonde (w : Equiv.Perm (Fin n)) :
    IsUnit (toConfig (n := n) (𝕜 := 𝕜) (MvPolynomial.rename w (vandermonde n 𝕜))) := by
  have hprod : MvPolynomial.rename w (vandermonde n 𝕜) =
      (∏ p ∈ orderedPairs n, (if w p.1 < w p.2 then (1 : MvPolynomial (Fin n) 𝕜) else -1)) *
        vandermonde n 𝕜 := by
    unfold vandermonde
    rw [map_prod]
    have hreidx :
        ∏ p ∈ orderedPairs n,
            (if w p.1 < w p.2 then (1 : MvPolynomial (Fin n) 𝕜) else -1) *
              (MvPolynomial.X (permPair w p).1 - MvPolynomial.X (permPair w p).2) =
          (∏ p ∈ orderedPairs n, (if w p.1 < w p.2 then (1 : MvPolynomial (Fin n) 𝕜) else -1)) *
            ∏ p ∈ orderedPairs n, (MvPolynomial.X p.1 - MvPolynomial.X p.2) := by
      rw [Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_bij (fun p _ => permPair w p)
        (fun p hp => permPair_mem hp)
        (fun p₁ hp₁ p₂ hp₂ h => by
          have := congrArg (permPair w⁻¹) h
          rwa [permPair_inv w hp₁, permPair_inv w hp₂] at this)
        (fun q hq => ⟨permPair w⁻¹ q, permPair_mem hq, by
          have h := permPair_inv w⁻¹ hq
          simpa using h⟩)
        (fun _ _ => rfl)
    rw [← hreidx]
    refine Finset.prod_congr rfl fun p _ => ?_
    simp only [map_sub, MvPolynomial.rename_X, permPair]
    split_ifs <;> ring
  rw [hprod, map_mul]
  refine IsUnit.mul ?_ (IsLocalization.Away.algebraMap_isUnit (vandermonde n 𝕜))
  rw [map_prod]
  refine Finset.prod_induction _ IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one fun p _ => ?_
  split_ifs
  · rw [map_one]; exact isUnit_one
  · rw [map_neg, map_one]; exact isUnit_one.neg

/-- The endomorphism of the `𝕜`-algebra `ConfigRing n 𝕜` with `zᵣ ↦ z_{w(r)}`, for a permutation `w` of the points. -/
def permActHom (w : Equiv.Perm (Fin n)) : ConfigRing n 𝕜 →ₐ[𝕜] ConfigRing n 𝕜 :=
  IsLocalization.Away.liftAlgHom (vandermonde n 𝕜)
    (f := toConfig.comp (MvPolynomial.renameEquiv 𝕜 w).toAlgHom)
    (isUnit_toConfig_rename_vandermonde w)

@[simp]
theorem permActHom_toConfig (w : Equiv.Perm (Fin n)) (p : MvPolynomial (Fin n) 𝕜) :
    permActHom (𝕜 := 𝕜) w (toConfig p) = toConfig (MvPolynomial.rename w p) :=
  IsLocalization.Away.lift_eq (vandermonde n 𝕜) (isUnit_toConfig_rename_vandermonde w) p

theorem permActHom_one : permActHom (n := n) (𝕜 := 𝕜) 1 = AlgHom.id 𝕜 (ConfigRing n 𝕜) := by
  apply algHom_ext
  intro r
  simp [z]

theorem permActHom_comp (w₁ w₂ : Equiv.Perm (Fin n)) :
    (permActHom (𝕜 := 𝕜) w₁).comp (permActHom w₂) = permActHom (w₁ * w₂) := by
  apply algHom_ext
  intro r
  simp [z]

/-- The automorphism of the `𝕜`-algebra `ConfigRing n 𝕜` with `zᵣ ↦ z_{w(r)}`, for a permutation `w` of the points.
These automorphisms define an action of the symmetric group (`permAct_one`, `permAct_mul`). -/
def permAct (w : Equiv.Perm (Fin n)) : ConfigRing n 𝕜 ≃ₐ[𝕜] ConfigRing n 𝕜 :=
  AlgEquiv.ofAlgHom (permActHom w) (permActHom w⁻¹)
    (by rw [permActHom_comp, mul_inv_cancel, permActHom_one])
    (by rw [permActHom_comp, inv_mul_cancel, permActHom_one])

@[simp]
theorem permAct_toConfig (w : Equiv.Perm (Fin n)) (p : MvPolynomial (Fin n) 𝕜) :
    permAct (𝕜 := 𝕜) w (toConfig p) = toConfig (MvPolynomial.rename w p) :=
  permActHom_toConfig w p

@[simp]
theorem permAct_z (w : Equiv.Perm (Fin n)) (r : Fin n) :
    permAct (𝕜 := 𝕜) w (z r) = z (w r) := by
  simp [z]

@[simp]
theorem permAct_one (f : ConfigRing n 𝕜) : permAct 1 f = f := by
  change permActHom 1 f = f
  rw [permActHom_one]; rfl

theorem permAct_mul (w₁ w₂ : Equiv.Perm (Fin n)) (f : ConfigRing n 𝕜) :
    permAct (w₁ * w₂) f = permAct w₁ (permAct w₂ f) := by
  change permActHom (w₁ * w₂) f = (permActHom w₁).comp (permActHom w₂) f
  rw [permActHom_comp]

@[simp]
theorem permAct_symm (w : Equiv.Perm (Fin n)) : (permAct (𝕜 := 𝕜) w).symm = permAct w⁻¹ :=
  rfl

@[simp]
theorem permAct_invDiff (w : Equiv.Perm (Fin n)) {r s : Fin n} (h : r ≠ s) :
    permAct (𝕜 := 𝕜) w (invDiff r s h) = invDiff (w r) (w s) (w.injective.ne h) := by
  apply eq_invDiff_of_mul_eq_one (w.injective.ne h)
  calc (z (w r) - z (w s)) * permAct w (invDiff r s h)
      = permAct w (z r - z s) * permAct w (invDiff r s h) := by simp
    _ = permAct w ((z r - z s) * invDiff r s h) := (map_mul _ _ _).symm
    _ = 1 := by rw [z_sub_z_mul_invDiff, map_one]

@[simp]
theorem permAct_invDiff0 (w : Equiv.Perm (Fin n)) (r s : Fin n) :
    permAct (𝕜 := 𝕜) w (invDiff0 r s) = invDiff0 (w r) (w s) := by
  by_cases h : r = s
  · subst h; simp
  · rw [invDiff0_of_ne h, invDiff0_of_ne (w.injective.ne h), permAct_invDiff]

/-! ### Partial derivatives -/

/-- The homomorphism `f ↦ f + D(f)ε` of `𝕜`-algebras from `ConfigRing n 𝕜` to its dual numbers, `ε² = 0`, for a
derivation `D` of `ConfigRing n 𝕜` over `𝕜`. The dual numbers are `TrivSqZeroExt` in Mathlib. -/
def derivToTsze (D : AlgDeriv 𝕜 (ConfigRing n 𝕜)) :
    ConfigRing n 𝕜 →ₐ[𝕜] TrivSqZeroExt (ConfigRing n 𝕜) (ConfigRing n 𝕜) where
  toFun f := TrivSqZeroExt.inl f + TrivSqZeroExt.inr (D f)
  map_one' := by simp [D.map_one]
  map_mul' a b := by
    apply TrivSqZeroExt.ext
    · simp
    · simp [D.leibniz, add_comm, mul_comm]
  map_zero' := by simp
  map_add' a b := by
    apply TrivSqZeroExt.ext <;> simp
  commutes' c := by
    have halg : algebraMap 𝕜 (TrivSqZeroExt (ConfigRing n 𝕜) (ConfigRing n 𝕜)) c =
        TrivSqZeroExt.inl (algebraMap 𝕜 (ConfigRing n 𝕜) c) := rfl
    apply TrivSqZeroExt.ext
    · rw [halg]; simp
    · rw [halg]; simp [D.map_algebraMap]

/-- A derivation of `ConfigRing n 𝕜` over `𝕜` is determined by its values on the coordinates: if `D₁(zᵣ) = D₂(zᵣ)` for
all `r`, then `D₁ = D₂`. -/
theorem algDeriv_ext_z {D₁ D₂ : AlgDeriv 𝕜 (ConfigRing n 𝕜)}
    (hz : ∀ r : Fin n, D₁ (z r) = D₂ (z r)) : D₁ = D₂ := by
  have hhom : derivToTsze D₁ = derivToTsze D₂ := by
    apply algHom_ext
    intro r
    change TrivSqZeroExt.inl (z r) + TrivSqZeroExt.inr (D₁ (z r)) =
      TrivSqZeroExt.inl (z r) + TrivSqZeroExt.inr (D₂ (z r))
    rw [hz r]
  ext f
  have hf := congrArg TrivSqZeroExt.snd (AlgHom.congr_fun hhom f)
  simpa [derivToTsze] using hf

/-- The homomorphism `p ↦ p + ∂ᵣ(p)ε` of `𝕜`-algebras from the polynomials in `z₁, …, zₙ` to the dual numbers of
`ConfigRing n 𝕜`, `ε² = 0`. Here `∂ᵣ` is the partial derivative of polynomials. -/
def pderivPolyToTsze (r : Fin n) :
    MvPolynomial (Fin n) 𝕜 →ₐ[𝕜] TrivSqZeroExt (ConfigRing n 𝕜) (ConfigRing n 𝕜) where
  toFun p := TrivSqZeroExt.inl (toConfig p) + TrivSqZeroExt.inr (toConfig (MvPolynomial.pderiv r p))
  map_one' := by simp
  map_mul' p q := by
    apply TrivSqZeroExt.ext
    · simp
    · simp [add_comm, mul_comm]
  map_zero' := by simp
  map_add' p q := by
    apply TrivSqZeroExt.ext <;> simp
  commutes' c := by
    have halg : algebraMap 𝕜 (TrivSqZeroExt (ConfigRing n 𝕜) (ConfigRing n 𝕜)) c =
        TrivSqZeroExt.inl (algebraMap 𝕜 (ConfigRing n 𝕜) c) := rfl
    apply TrivSqZeroExt.ext
    · rw [halg]; simp
    · rw [halg]; simp [MvPolynomial.algebraMap_eq]

theorem isUnit_pderivPolyToTsze_vandermonde (r : Fin n) :
    IsUnit (pderivPolyToTsze (𝕜 := 𝕜) r (vandermonde n 𝕜)) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
  simp only [pderivPolyToTsze, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
  exact IsLocalization.Away.algebraMap_isUnit (vandermonde n 𝕜)

/-- The extension of `pderivPolyToTsze r` to `ConfigRing n 𝕜`, a homomorphism of `𝕜`-algebras to the dual numbers of
this ring. It exists because the image of `Δ = vandermonde n 𝕜` is invertible. It has the form `f ↦ f + ∂ᵣ(f)ε` and
defines the partial derivative `∂ᵣ` on `ConfigRing n 𝕜` (`pderiv`). -/
def pderivTsze (r : Fin n) :
    ConfigRing n 𝕜 →ₐ[𝕜] TrivSqZeroExt (ConfigRing n 𝕜) (ConfigRing n 𝕜) :=
  IsLocalization.Away.liftAlgHom (vandermonde n 𝕜)
    (f := pderivPolyToTsze r) (isUnit_pderivPolyToTsze_vandermonde r)

theorem fst_pderivTsze (r : Fin n) (f : ConfigRing n 𝕜) :
    (pderivTsze (𝕜 := 𝕜) r f).fst = f := by
  have hcomp : (TrivSqZeroExt.fstHom 𝕜 (ConfigRing n 𝕜) (ConfigRing n 𝕜)).comp (pderivTsze r) =
      AlgHom.id 𝕜 (ConfigRing n 𝕜) := by
    apply algHom_ext
    intro i
    change (pderivTsze r (algebraMap (MvPolynomial (Fin n) 𝕜) (ConfigRing n 𝕜)
        (MvPolynomial.X i))).fst = z i
    rw [pderivTsze, IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]
    simp [pderivPolyToTsze, z]
  exact AlgHom.congr_fun hcomp f

/-- The partial derivative `∂ᵣ` on `ConfigRing n 𝕜`, a derivation over `𝕜`. On polynomials it is the usual partial
derivative (`pderiv_toConfig`). -/
def pderiv (r : Fin n) : AlgDeriv 𝕜 (ConfigRing n 𝕜) where
  toLinearMap :=
    { toFun := fun f => (pderivTsze r f).snd
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp }
  leibniz' a b := by
    change (pderivTsze r (a * b)).snd = (pderivTsze r a).snd * b + a * (pderivTsze r b).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, fst_pderivTsze, fst_pderivTsze,
      smul_eq_mul, op_smul_eq_mul, add_comm]

@[simp]
theorem pderiv_toConfig (r : Fin n) (p : MvPolynomial (Fin n) 𝕜) :
    pderiv (𝕜 := 𝕜) r (toConfig p) = toConfig (MvPolynomial.pderiv r p) := by
  change (pderivTsze r (algebraMap (MvPolynomial (Fin n) 𝕜) (ConfigRing n 𝕜) p)).snd = _
  rw [pderivTsze, IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]
  simp [pderivPolyToTsze]

/-- The partial derivatives of the coordinates: `∂ᵣzₛ` is `1` for `r = s` and `0` for `r ≠ s`. -/
@[simp]
theorem pderiv_z (r s : Fin n) :
    pderiv (𝕜 := 𝕜) r (z s) = if r = s then 1 else 0 := by
  rw [z, pderiv_toConfig]
  by_cases h : r = s
  · subst h; simp
  · simp [h, MvPolynomial.pderiv_X_of_ne (Ne.symm h)]

/-- The partial derivatives commute: `∂ᵣ(∂ₛf) = ∂ₛ(∂ᵣf)` for all `f` in `ConfigRing n 𝕜`. -/
theorem pderiv_comm (r s : Fin n) (f : ConfigRing n 𝕜) :
    pderiv (𝕜 := 𝕜) r (pderiv s f) = pderiv s (pderiv r f) := by
  let commD : AlgDeriv 𝕜 (ConfigRing n 𝕜) :=
    { toLinearMap := (pderiv r).toLinearMap.comp (pderiv s).toLinearMap -
        (pderiv s).toLinearMap.comp (pderiv r).toLinearMap
      leibniz' := fun a b => by
        change pderiv r (pderiv s (a * b)) - pderiv s (pderiv r (a * b)) =
          (pderiv r (pderiv s a) - pderiv s (pderiv r a)) * b +
            a * (pderiv r (pderiv s b) - pderiv s (pderiv r b))
        simp only [AlgDeriv.leibniz, map_add]
        ring }
  have hzero : commD = AlgDeriv.zero := by
    apply algDeriv_ext_z
    intro k
    change pderiv r (pderiv s (z k)) - pderiv s (pderiv r (z k)) = 0
    rw [pderiv_z, pderiv_z]
    split_ifs <;> simp [AlgDeriv.map_one]
  have hf := congrArg (fun D : AlgDeriv 𝕜 (ConfigRing n 𝕜) => D f) hzero
  exact sub_eq_zero.mp hf

/-- The permutations of the points permute the partial derivatives: `w(∂ᵣf) = ∂_{w(r)}(w(f))` for every permutation `w`
and all `f` in `ConfigRing n 𝕜`. -/
theorem permAct_pderiv (w : Equiv.Perm (Fin n)) (r : Fin n) (f : ConfigRing n 𝕜) :
    permAct (𝕜 := 𝕜) w (pderiv r f) = pderiv (w r) (permAct w f) := by
  let conjD : AlgDeriv 𝕜 (ConfigRing n 𝕜) :=
    { toLinearMap := (permAct (𝕜 := 𝕜) w⁻¹).toLinearMap.comp
        ((pderiv (w r)).toLinearMap.comp (permAct (𝕜 := 𝕜) w).toLinearMap)
      leibniz' := fun a b => by
        change permAct (𝕜 := 𝕜) w⁻¹ (pderiv (w r) (permAct w (a * b))) =
          permAct w⁻¹ (pderiv (w r) (permAct w a)) * b +
            a * permAct w⁻¹ (pderiv (w r) (permAct w b))
        rw [map_mul, (pderiv (w r)).leibniz, map_add, map_mul, map_mul]
        have hinv : ∀ x : ConfigRing n 𝕜, permAct w⁻¹ (permAct w x) = x := fun x => by
          rw [← permAct_mul, inv_mul_cancel, permAct_one]
        rw [hinv, hinv] }
  have heq : conjD = pderiv r := by
    apply algDeriv_ext_z
    intro k
    change permAct (𝕜 := 𝕜) w⁻¹ (pderiv (w r) (permAct w (z k))) = pderiv r (z k)
    rw [permAct_z, pderiv_z, pderiv_z]
    by_cases h : r = k
    · subst h; simp
    · simp [h, w.injective.ne h]
  have hf := congrArg (fun D : AlgDeriv 𝕜 (ConfigRing n 𝕜) => permAct w (D f)) heq
  change permAct w (permAct w⁻¹ (pderiv (w r) (permAct w f))) = permAct w (pderiv r f) at hf
  rw [← permAct_mul, mul_inv_cancel, permAct_one] at hf
  exact hf.symm

/-- The partial derivatives of `1/(zᵣ - zₛ)` for `r ≠ s`: the derivative with respect to `zₖ` is `-1/(zᵣ - zₛ)²` for
`k = r`, `1/(zᵣ - zₛ)²` for `k = s`, and `0` for all other `k`. -/
theorem pderiv_invDiff (k : Fin n) {r s : Fin n} (h : r ≠ s) :
    pderiv (𝕜 := 𝕜) k (invDiff r s h) =
      if k = r then -(invDiff r s h ^ 2) else if k = s then invDiff r s h ^ 2 else 0 := by
  have h1 := congrArg (pderiv (𝕜 := 𝕜) k) (z_sub_z_mul_invDiff (𝕜 := 𝕜) r s h)
  rw [(pderiv k).leibniz, (pderiv k).map_one, map_sub, pderiv_z, pderiv_z] at h1
  have h2 := congrArg (invDiff r s h * ·) h1
  rw [mul_zero, mul_add] at h2
  have hcancel : invDiff (𝕜 := 𝕜) r s h * ((z r - z s) * pderiv k (invDiff r s h)) =
      pderiv k (invDiff r s h) := by
    rw [← mul_assoc, invDiff_mul_z_sub_z, one_mul]
  rw [hcancel] at h2
  have h3 : pderiv (𝕜 := 𝕜) k (invDiff r s h) =
      -(invDiff r s h * (((if k = r then (1 : ConfigRing n 𝕜) else 0) -
        (if k = s then 1 else 0)) * invDiff r s h)) := eq_neg_of_add_eq_zero_right h2
  rw [h3]
  by_cases hkr : k = r
  · subst hkr; simp [h, sq]
  · by_cases hks : k = s
    · subst hks; simp [hkr, sq]
    · simp [hkr, hks]

theorem pderiv_invDiff0 (k r s : Fin n) :
    pderiv (𝕜 := 𝕜) k (invDiff0 r s) =
      if k = r then -(invDiff0 r s ^ 2) else if k = s then invDiff0 r s ^ 2 else 0 := by
  by_cases h : r = s
  · subst h; simp
  · rw [invDiff0_of_ne h, pderiv_invDiff k h]

theorem pderiv_invDiff0_sq (k r s : Fin n) :
    pderiv (𝕜 := 𝕜) k (invDiff0 r s ^ 2) =
      if k = r then -((2 : 𝕜) • invDiff0 r s ^ 3)
      else if k = s then (2 : 𝕜) • invDiff0 r s ^ 3
      else 0 := by
  rw [sq, (pderiv k).leibniz, pderiv_invDiff0]
  split_ifs
  · rw [two_smul]; ring
  · rw [two_smul]; ring
  · ring

end Basic

end ConfigRing

end VertexAlgebraTools
