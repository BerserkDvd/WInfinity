module

public import VertexAlgebraTools.DifferentialOperators.Composition
public import VertexAlgebraTools.DifferentialOperators.SymbolTwist
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conjugation by arbitrary powers of the formal derivatives

Let `ξ₁, …, ξₙ` be the formal derivatives in the algebra of pseudodifferential operators of
`VertexAlgebraTools.DifferentialOperators.Composition`, with coefficients in an associative algebra `R` over a
commutative `ℚ`-algebra `𝕜` and commuting derivations `∂₁, …, ∂ₙ` of `R`. For arbitrary exponents `aᵣ ∈ 𝕜` the product
`ξ^a = ξ₁^a₁ ⋯ ξₙ^aₙ` is in general only a formal expression, not an element of this algebra. This file defines the
conjugation by `ξ^a`, and the formal products of operators with the powers of `L₀ = ξ₁ ⋯ ξₙ`.

* `tauVec a` is the homomorphism of algebras `F ↦ ξ^a F ξ^(-a)`, given by `f ξ^β ↦ ∑_{γ ∈ ℕⁿ} C(a, γ) ∂^γ(f) ξ^(β-γ)`.
  Here `∂^γ` is `∂₁^γ₁ ⋯ ∂ₙ^γₙ`, and `C(a, γ)` is the product of the binomial coefficients `C(aᵣ, γᵣ)`. The maps for `a`
  and `b` compose to the map for `a + b` (`tauVec_comp`). For integer exponents `tauVec a` is the conjugation by the
  element `ξ^a` of the algebra (`tauVec_int`).
* `tauDiag λ` is the conjugation by `L₀^λ` for `λ ∈ 𝕜`. It is an automorphism (`tauDiagEquiv`), it preserves the order
  (`tauDiag_ordTot`) and fixes the `ξᵣ` (`tauDiag_xi`). If `F` has at most the order `d`, then `tauDiag λ F - F` has at
  most the order `d - 1` (`tauDiag_sub_self_ordTot_le`). If `z ∈ R` is a coordinate, with `∂ₛ(z) = 1` and `∂ᵣ(z) = 0`
  for `r ≠ s`, then `tauDiag λ` maps `z` to `z + λ ξₛ⁻¹` (`tauDiag_ofCoeff_linear`).
* `PsiDSTwisted D λ` is the space of the formal products `F L₀^λ`. The operators `G` act on it from both sides, by
  `G (F L₀^λ) = (G F) L₀^λ` and `(F L₀^λ) G = (F τ(G)) L₀^λ` with `τ = tauDiag λ`, and the two actions commute.
* `PsiDSTwisted.tmul` is the product `(F L₀^λ)(G L₀^μ) = (F τ(G)) L₀^(λ+μ)` with the same `τ`. It is associative
  (`PsiDSTwisted.tmul_assoc_toPsiDS`).

*Proof.* In every order the sums are finite. So the rules for `tauVec` follow from the rules for Laurent polynomials,
`symTauDrop_comp` and `symTauDrop_mul` in `VertexAlgebraTools.DifferentialOperators.SymbolTwist`.

*Sources.* In one variable the conjugation by `ξ^a` and the products with `ξ^a` are in J. M. Figueroa-O'Farrill, J. Mas
and E. Ramos, arXiv:hep-th/9207092v3, (2.5)–(2.7) and the text after them, and in B. Khesin and I. Zakharevich,
*Poisson-Lie group of pseudodifferential symbols*, arXiv:hep-th/9312088, Definition 3.1. For several variables see
D. Gaiotto, M. Rapčák and Y. Zhou, arXiv:2309.16929v3, Definition 4.1.1.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.PsiDS

section Twisting

variable {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] {n : ℕ} {R : Type*} [Ring R] [Algebra 𝕜 R]
  {D : CommDerivFamily 𝕜 n R}

/-- The part of order `-c` of the operator `ξ^a F ξ^(-a)`, for a list `a` of exponents in `𝕜`: the sum of `τₘ(F_j)` over
all `m ≥ 0`, with `j = m - c`. Here `F_j` is the part of `F` of order `j`, and `τₘ` is the part of the conjugation
of Laurent polynomials that lowers the degree by `m` (`symTauDrop`). The orders of the terms of `F` are bounded
above, so only finitely many terms of the sum are not zero. -/
def tauVecCoeff (a : Fin n → 𝕜) (F : PsiDS D) (c : ℤ) : RawSymbol n R :=
  ∑ m ∈ Finset.range ((c - F.toHahn.order).toNat + 1),
    symTauDrop D a m (F.toHahn.coeff (c - m))

private theorem tauVecCoeff_eq_box (a : Fin n → 𝕜) (F : PsiDS D) (c a₀ : ℤ) (Mmax : ℕ)
    (hF : ∀ x < a₀, F.toHahn.coeff x = 0) (hM : c - a₀ ≤ Mmax) :
    tauVecCoeff a F c =
      ∑ m ∈ Finset.range (Mmax + 1), symTauDrop D a m (F.toHahn.coeff (c - m)) := by
  let M₁ := max (c - F.toHahn.order).toNat Mmax
  have h1 : tauVecCoeff a F c =
      ∑ m ∈ Finset.range (M₁ + 1), symTauDrop D a m (F.toHahn.coeff (c - m)) := by
    unfold tauVecCoeff
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left _ _))) ?_
    intro m _ hm'
    have hgt : (c - F.toHahn.order).toNat < m := by rw [Finset.mem_range] at hm'; omega
    rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega), map_zero]
  have h2 :
      ∑ m ∈ Finset.range (Mmax + 1), symTauDrop D a m (F.toHahn.coeff (c - m)) =
      ∑ m ∈ Finset.range (M₁ + 1), symTauDrop D a m (F.toHahn.coeff (c - m)) := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_right _ _))) ?_
    intro m _ hm'
    have hgt : Mmax < m := by rw [Finset.mem_range] at hm'; omega
    rw [hF (c - m) (by omega), map_zero]
  exact h1.trans h2.symm

theorem tauVecCoeff_bddBelow (a : Fin n → 𝕜) (F : PsiDS D) :
    BddBelow (Function.support (tauVecCoeff a F)) := by
  refine ⟨F.toHahn.order, fun c hc => ?_⟩
  by_contra hlt
  have hlt' : c < F.toHahn.order := not_le.mp hlt
  apply hc
  rw [tauVecCoeff_eq_box a F c F.toHahn.order 0
    (fun _ h => HahnSeries.coeff_eq_zero_of_lt_order h) (by omega)]
  simp [HahnSeries.coeff_eq_zero_of_lt_order hlt']

theorem tauVecCoeff_isHomog (a : Fin n → 𝕜) (F : PsiDS D) (c : ℤ) :
    RawSymbol.IsHomog (-c) (tauVecCoeff a F c) := by
  unfold tauVecCoeff
  refine RawSymbol.IsHomog.sum fun m _ => ?_
  have h := symTauDrop_isHomog D a m (F.isHomog (c - m))
  have hdeg : -(c - (m : ℤ)) - (m : ℤ) = -c := by omega
  rwa [hdeg] at h

/-- The operator `ξ^a F ξ^(-a)`, for a list `a` of arbitrary exponents in the commutative `ℚ`-algebra `𝕜`. Every term
`f ξ^β` of `F` contributes `∑_{γ ∈ ℕⁿ} C(a, γ) ∂^γ(f) ξ^(β-γ)`. The map `F ↦ ξ^a F ξ^(-a)` is a homomorphism of
algebras (`tauVec`). -/
def tauVecFun (a : Fin n → 𝕜) (F : PsiDS D) : PsiDS D :=
  ofHahnCoeff (tauVecCoeff a F) (tauVecCoeff_bddBelow a F) (tauVecCoeff_isHomog a F)

theorem tauVecFun_toHahn_coeff_box (a : Fin n → 𝕜) (F : PsiDS D) (c a₀ : ℤ) (Mmax : ℕ)
    (hF : ∀ x < a₀, F.toHahn.coeff x = 0) (hM : c - a₀ ≤ Mmax) :
    (tauVecFun a F).toHahn.coeff c =
      ∑ m ∈ Finset.range (Mmax + 1), symTauDrop D a m (F.toHahn.coeff (c - m)) :=
  tauVecCoeff_eq_box a F c a₀ Mmax hF hM

theorem tauVecFun_coeff_eq_zero_of_lt (a : Fin n → 𝕜) (F : PsiDS D) {a₀ c : ℤ}
    (hF : ∀ x < a₀, F.toHahn.coeff x = 0) (hc : c < a₀) :
    (tauVecFun a F).toHahn.coeff c = 0 := by
  rw [tauVecFun_toHahn_coeff_box a F c a₀ 0 hF (by omega)]
  simp [hF c hc]

theorem tauVecFun_zero_param (F : PsiDS D) : tauVecFun (0 : Fin n → 𝕜) F = F := by
  refine ext_coeff fun c => ?_
  rw [tauVecFun_toHahn_coeff_box 0 F c F.toHahn.order (c - F.toHahn.order).toNat
    (fun _ h => HahnSeries.coeff_eq_zero_of_lt_order h) (by omega)]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro m _ hm0; simp [symTauDrop_zero_param, hm0]
  · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos _))

theorem tauVecFun_comp (a b : Fin n → 𝕜) (F : PsiDS D) :
    tauVecFun a (tauVecFun b F) = tauVecFun (a + b) F := by
  refine ext_coeff fun c => ?_
  let a₀ := F.toHahn.order
  have hF : ∀ x < a₀, F.toHahn.coeff x = 0 := fun _ h => HahnSeries.coeff_eq_zero_of_lt_order h
  have hBF : ∀ x < a₀, (tauVecFun b F).toHahn.coeff x = 0 := fun x hx =>
    tauVecFun_coeff_eq_zero_of_lt b F hF hx
  let M := (c - a₀).toNat
  rw [tauVecFun_toHahn_coeff_box a (tauVecFun b F) c a₀ M hBF (by omega),
    tauVecFun_toHahn_coeff_box (a + b) F c a₀ M hF (by omega)]
  have hexp :
      ∑ p ∈ Finset.range (M + 1), symTauDrop D a p ((tauVecFun b F).toHahn.coeff (c - p)) =
      ∑ p ∈ Finset.range (M + 1), ∑ q ∈ Finset.range (M + 1),
        symTauDrop D a p (symTauDrop D b q (F.toHahn.coeff (c - p - q))) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [tauVecFun_toHahn_coeff_box b F (c - p) a₀ M hF (by omega), map_sum]
  rw [hexp]
  have hR :
      ∑ N ∈ Finset.range (M + 1), symTauDrop D (a + b) N (F.toHahn.coeff (c - N)) =
      ∑ N ∈ Finset.range (M + 1), ∑ p ∈ Finset.range (N + 1),
        symTauDrop D a p (symTauDrop D b (N - p) (F.toHahn.coeff (c - N))) := by
    refine Finset.sum_congr rfl fun N _ => (symTauDrop_comp D a b N _).symm
  let P₂ : Finset (Σ _ : ℕ, ℕ) := (Finset.range (M + 1)).sigma fun N => Finset.range (N + 1)
  have hP₂ :
      ∑ N ∈ Finset.range (M + 1), ∑ p ∈ Finset.range (N + 1),
        symTauDrop D a p (symTauDrop D b (N - p) (F.toHahn.coeff (c - N))) =
      ∑ Np ∈ P₂,
        symTauDrop D a Np.2 (symTauDrop D b (Np.1 - Np.2) (F.toHahn.coeff (c - Np.1))) := by
    dsimp only [P₂]; rw [Finset.sum_sigma]
  rw [hR, ← Finset.sum_product', hP₂]
  refine Finset.sum_bij_ne_zero (fun pq _ _ => ⟨pq.1 + pq.2, pq.1⟩) ?_ ?_ ?_ ?_
  · intro pq hpq hne
    rcases pq with ⟨p, q⟩
    simp only [P₂, Finset.mem_sigma, Finset.mem_product, Finset.mem_range] at hpq ⊢
    have hle : p + q ≤ M := by
      by_contra hgt; exact hne (by simp [hF (c - p - q) (by omega)])
    omega
  · intro pq₁ _ _ pq₂ _ _ heq
    rcases pq₁ with ⟨p₁, q₁⟩; rcases pq₂ with ⟨p₂, q₂⟩
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    obtain ⟨h1, h2⟩ := heq; subst h2
    have : q₁ = q₂ := by omega
    subst this; rfl
  · intro Np hNp hne
    rcases Np with ⟨N, p⟩
    simp only [P₂, Finset.mem_sigma, Finset.mem_range] at hNp
    refine ⟨(p, N - p), ?_, ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]; omega
    · intro hz; apply hne
      have heq : c - (p : ℤ) - ((N - p : ℕ) : ℤ) = c - N := by omega
      simpa [heq] using hz
    · simp only [Sigma.mk.inj_iff, heq_eq_eq]; exact ⟨by omega, trivial⟩
  · intro pq _ _
    rcases pq with ⟨p, q⟩
    dsimp only
    have h1 : p + q - p = q := by omega
    have h2 : c - ((p + q : ℕ) : ℤ) = c - p - q := by omega
    rw [h1, h2]

theorem tauVecFun_mul (a : Fin n → 𝕜) (F G : PsiDS D) :
    tauVecFun a (F * G) = tauVecFun a F * tauVecFun a G := by
  refine ext_coeff fun c => ?_
  let a₀ := F.toHahn.order
  let b₀ := G.toHahn.order
  have hF : ∀ x < a₀, F.toHahn.coeff x = 0 := fun _ h => HahnSeries.coeff_eq_zero_of_lt_order h
  have hG : ∀ y < b₀, G.toHahn.coeff y = 0 := fun _ h => HahnSeries.coeff_eq_zero_of_lt_order h
  have hFG : ∀ x < a₀ + b₀, (F * G).toHahn.coeff x = 0 := fun x hx =>
    mul_toHahn_coeff_eq_zero_of_lt F G hF hG hx
  have htF : ∀ x < a₀, (tauVecFun a F).toHahn.coeff x = 0 := fun x hx =>
    tauVecFun_coeff_eq_zero_of_lt a F hF hx
  have htG : ∀ y < b₀, (tauVecFun a G).toHahn.coeff y = 0 := fun y hy =>
    tauVecFun_coeff_eq_zero_of_lt a G hG hy
  let M : ℕ := (c - a₀ - b₀).toNat
  let Amax : ℤ := c - b₀
  have hLHS :
      (tauVecFun a (F * G)).toHahn.coeff c =
        ∑ x ∈ Finset.Icc a₀ Amax, ∑ N ∈ Finset.range (M + 1), ∑ p ∈ Finset.range (N + 1),
          symTauDrop D a p (symMulDrop D (N - p) (F.toHahn.coeff x) (G.toHahn.coeff (c - x - N))) := by
    rw [tauVecFun_toHahn_coeff_box a (F * G) c (a₀ + b₀) M hFG (by omega)]
    have hexp : ∀ p ∈ Finset.range (M + 1),
        symTauDrop D a p ((F * G).toHahn.coeff (c - p)) =
        ∑ r ∈ Finset.range (M + 1), ∑ x ∈ Finset.Icc a₀ Amax,
          symTauDrop D a p (symMulDrop D r (F.toHahn.coeff x) (G.toHahn.coeff (c - x - p - r))) := by
      intro p _
      rw [mul_toHahn_coeff_box F G (c - p) a₀ b₀ Amax M hF hG (by omega) (by omega), map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have heq : c - (p : ℤ) - x - r = c - x - p - r := by omega
      rw [heq]
    rw [Finset.sum_congr rfl hexp]
    have hreord :
        ∑ p ∈ Finset.range (M + 1), ∑ r ∈ Finset.range (M + 1), ∑ x ∈ Finset.Icc a₀ Amax,
          symTauDrop D a p (symMulDrop D r (F.toHahn.coeff x) (G.toHahn.coeff (c - x - p - r))) =
        ∑ x ∈ Finset.Icc a₀ Amax, ∑ p ∈ Finset.range (M + 1), ∑ r ∈ Finset.range (M + 1),
          symTauDrop D a p (symMulDrop D r (F.toHahn.coeff x) (G.toHahn.coeff (c - x - p - r))) := by
      calc _
          = ∑ p ∈ Finset.range (M + 1), ∑ x ∈ Finset.Icc a₀ Amax, ∑ r ∈ Finset.range (M + 1),
              symTauDrop D a p (symMulDrop D r (F.toHahn.coeff x) (G.toHahn.coeff (c - x - p - r))) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hreord]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨hx1, _⟩ := Finset.mem_Icc.mp hx
    let P₁ : Finset (ℕ × ℕ) := Finset.range (M + 1) ×ˢ Finset.range (M + 1)
    let P₂ : Finset (Σ _ : ℕ, ℕ) := (Finset.range (M + 1)).sigma fun N => Finset.range (N + 1)
    have hP₁ :
        ∑ p ∈ Finset.range (M + 1), ∑ r ∈ Finset.range (M + 1),
          symTauDrop D a p (symMulDrop D r (F.toHahn.coeff x) (G.toHahn.coeff (c - x - p - r))) =
        ∑ pr ∈ P₁,
          symTauDrop D a pr.1 (symMulDrop D pr.2 (F.toHahn.coeff x) (G.toHahn.coeff (c - x - pr.1 - pr.2))) := by
      dsimp only [P₁]; rw [Finset.sum_product]
    have hP₂ :
        ∑ N ∈ Finset.range (M + 1), ∑ p ∈ Finset.range (N + 1),
          symTauDrop D a p (symMulDrop D (N - p) (F.toHahn.coeff x) (G.toHahn.coeff (c - x - N))) =
        ∑ Np ∈ P₂,
          symTauDrop D a Np.2 (symMulDrop D (Np.1 - Np.2) (F.toHahn.coeff x) (G.toHahn.coeff (c - x - Np.1))) := by
      dsimp only [P₂]; rw [Finset.sum_sigma]
    rw [hP₁, hP₂]
    refine Finset.sum_bij_ne_zero (fun pr _ _ => ⟨pr.1 + pr.2, pr.1⟩) ?_ ?_ ?_ ?_
    · intro pr hpr hne
      rcases pr with ⟨p, r⟩
      simp only [P₁, P₂, Finset.mem_sigma, Finset.mem_product, Finset.mem_range] at hpr ⊢
      have hle : p + r ≤ M := by
        by_contra hgt; exact hne (by simp [hG (c - x - p - r) (by omega)])
      omega
    · intro pr₁ _ _ pr₂ _ _ heq
      rcases pr₁ with ⟨p₁, r₁⟩; rcases pr₂ with ⟨p₂, r₂⟩
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      obtain ⟨h1, h2⟩ := heq; subst h2
      have : r₁ = r₂ := by omega
      subst this; rfl
    · intro Np hNp hne
      rcases Np with ⟨N, p⟩
      simp only [P₁, P₂, Finset.mem_sigma, Finset.mem_product, Finset.mem_range] at hNp ⊢
      refine ⟨(p, N - p), ?_, ?_, ?_⟩
      · omega
      · intro hz; apply hne
        have heq : c - x - (p : ℤ) - ((N - p : ℕ) : ℤ) = c - x - N := by omega
        simpa [heq] using hz
      · simp only [Sigma.mk.inj_iff, heq_eq_eq]; exact ⟨by omega, trivial⟩
    · intro pr _ _
      rcases pr with ⟨p, r⟩
      have h1 : p + r - p = r := by omega
      have h2 : c - x - ((p + r : ℕ) : ℤ) = c - x - p - r := by omega
      rw [h1, h2]
  have hRHS :
      (tauVecFun a F * tauVecFun a G).toHahn.coeff c =
        ∑ x ∈ Finset.Icc a₀ Amax, ∑ N ∈ Finset.range (M + 1),
          ∑ p ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N - p + 1),
            symMulDrop D (N - p - q) (symTauDrop D a p (F.toHahn.coeff x))
              (symTauDrop D a q (G.toHahn.coeff (c - x - N))) := by
    rw [mul_toHahn_coeff_box (tauVecFun a F) (tauVecFun a G) c a₀ b₀ Amax M htF htG (by omega) le_rfl]
    have hexp : ∀ r ∈ Finset.range (M + 1),
        ∑ y ∈ Finset.Icc a₀ Amax,
          symMulDrop D r ((tauVecFun a F).toHahn.coeff y) ((tauVecFun a G).toHahn.coeff (c - y - r)) =
        ∑ p ∈ Finset.range (M + 1), ∑ q ∈ Finset.range (M + 1), ∑ x ∈ Finset.Icc a₀ Amax,
          symMulDrop D r (symTauDrop D a p (F.toHahn.coeff x))
            (symTauDrop D a q (G.toHahn.coeff (c - x - p - q - r))) := by
      intro r _
      have hinner : ∀ y ∈ Finset.Icc a₀ Amax,
          symMulDrop D r ((tauVecFun a F).toHahn.coeff y) ((tauVecFun a G).toHahn.coeff (c - y - r)) =
          ∑ p ∈ Finset.range (M + 1), ∑ q ∈ Finset.range (M + 1),
            symMulDrop D r (symTauDrop D a p (F.toHahn.coeff (y - p)))
              (symTauDrop D a q (G.toHahn.coeff (c - y - r - q))) := by
        intro y hy
        obtain ⟨hy1, hy2⟩ := Finset.mem_Icc.mp hy
        rw [tauVecFun_toHahn_coeff_box a F y a₀ M hF (by omega),
          tauVecFun_toHahn_coeff_box a G (c - y - r) b₀ M hG (by omega)]
        change symMulDropBilin D r _ _ = _
        simp only [map_sum, LinearMap.sum_apply]
        rw [Finset.sum_comm]
        rfl
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      refine Finset.sum_bij_ne_zero (fun y _ _ => y - p) ?_ ?_ ?_ ?_
      · intro y hy hne
        obtain ⟨hy1, hy2⟩ := Finset.mem_Icc.mp hy
        refine Finset.mem_Icc.mpr ⟨?_, by omega⟩
        by_contra hlt; exact hne (by simp [hF (y - p) (not_le.mp hlt)])
      · intro y₁ _ _ y₂ _ _ heq; omega
      · intro x hx hne
        obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp hx
        have hmem : x + p ∈ Finset.Icc a₀ Amax := by
          refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
          by_contra hgt
          exact hne (by simp [hG (c - x - p - q - r) (by omega)])
        refine ⟨x + p, hmem, ?_, by omega⟩
        intro hz; apply hne
        have h1 : x + (p : ℤ) - p = x := by omega
        have h2 : c - (x + (p : ℤ)) - r - q = c - x - p - q - r := by omega
        simpa [h1, h2] using hz
      · intro y _ _
        have h2 : c - (y - (p : ℤ)) - p - q - r = c - y - r - q := by omega
        rw [h2]
    rw [Finset.sum_congr rfl hexp]
    have hreord :
        ∑ r ∈ Finset.range (M + 1), ∑ p ∈ Finset.range (M + 1), ∑ q ∈ Finset.range (M + 1),
          ∑ x ∈ Finset.Icc a₀ Amax,
            symMulDrop D r (symTauDrop D a p (F.toHahn.coeff x))
              (symTauDrop D a q (G.toHahn.coeff (c - x - p - q - r))) =
        ∑ x ∈ Finset.Icc a₀ Amax, ∑ p ∈ Finset.range (M + 1), ∑ q ∈ Finset.range (M + 1),
          ∑ r ∈ Finset.range (M + 1),
            symMulDrop D r (symTauDrop D a p (F.toHahn.coeff x))
              (symTauDrop D a q (G.toHahn.coeff (c - x - p - q - r))) := by
      calc _
          = ∑ r ∈ Finset.range (M + 1), ∑ p ∈ Finset.range (M + 1), ∑ x ∈ Finset.Icc a₀ Amax,
              ∑ q ∈ Finset.range (M + 1),
                symMulDrop D r (symTauDrop D a p (F.toHahn.coeff x))
                  (symTauDrop D a q (G.toHahn.coeff (c - x - p - q - r))) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r ∈ Finset.range (M + 1), ∑ x ∈ Finset.Icc a₀ Amax, ∑ p ∈ Finset.range (M + 1),
              ∑ q ∈ Finset.range (M + 1),
                symMulDrop D r (symTauDrop D a p (F.toHahn.coeff x))
                  (symTauDrop D a q (G.toHahn.coeff (c - x - p - q - r))) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ x ∈ Finset.Icc a₀ Amax, ∑ r ∈ Finset.range (M + 1), ∑ p ∈ Finset.range (M + 1),
              ∑ q ∈ Finset.range (M + 1),
                symMulDrop D r (symTauDrop D a p (F.toHahn.coeff x))
                  (symTauDrop D a q (G.toHahn.coeff (c - x - p - q - r))) := Finset.sum_comm
        _ = ∑ x ∈ Finset.Icc a₀ Amax, ∑ p ∈ Finset.range (M + 1), ∑ r ∈ Finset.range (M + 1),
              ∑ q ∈ Finset.range (M + 1),
                symMulDrop D r (symTauDrop D a p (F.toHahn.coeff x))
                  (symTauDrop D a q (G.toHahn.coeff (c - x - p - q - r))) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hreord]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨hx1, _⟩ := Finset.mem_Icc.mp hx
    let S₁ : Finset ((ℕ × ℕ) × ℕ) := (Finset.range (M + 1) ×ˢ Finset.range (M + 1)) ×ˢ Finset.range (M + 1)
    let S₂ : Finset (Σ N : ℕ, Σ p : ℕ, ℕ) :=
      (Finset.range (M + 1)).sigma fun N => (Finset.range (N + 1)).sigma fun p => Finset.range (N - p + 1)
    have hS₁ :
        ∑ p ∈ Finset.range (M + 1), ∑ q ∈ Finset.range (M + 1), ∑ r ∈ Finset.range (M + 1),
          symMulDrop D r (symTauDrop D a p (F.toHahn.coeff x))
            (symTauDrop D a q (G.toHahn.coeff (c - x - p - q - r))) =
        ∑ t ∈ S₁,
          symMulDrop D t.2 (symTauDrop D a t.1.1 (F.toHahn.coeff x))
            (symTauDrop D a t.1.2 (G.toHahn.coeff (c - x - t.1.1 - t.1.2 - t.2))) := by
      dsimp only [S₁]; rw [Finset.sum_product, Finset.sum_product]
    have hS₂ :
        ∑ N ∈ Finset.range (M + 1), ∑ p ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N - p + 1),
          symMulDrop D (N - p - q) (symTauDrop D a p (F.toHahn.coeff x))
            (symTauDrop D a q (G.toHahn.coeff (c - x - N))) =
        ∑ u ∈ S₂,
          symMulDrop D (u.1 - u.2.1 - u.2.2) (symTauDrop D a u.2.1 (F.toHahn.coeff x))
            (symTauDrop D a u.2.2 (G.toHahn.coeff (c - x - u.1))) := by
      dsimp only [S₂]; rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun N _ => by rw [Finset.sum_sigma]
    rw [hS₁, hS₂]
    refine Finset.sum_bij_ne_zero (fun t _ _ => ⟨t.1.1 + t.1.2 + t.2, ⟨t.1.1, t.1.2⟩⟩) ?_ ?_ ?_ ?_
    · intro t ht hne
      rcases t with ⟨⟨p, q⟩, r⟩
      simp only [S₁, S₂, Finset.mem_sigma, Finset.mem_product, Finset.mem_range] at ht ⊢
      have hle : p + q + r ≤ M := by
        by_contra hgt; exact hne (by simp [hG (c - x - p - q - r) (by omega)])
      omega
    · intro t₁ _ _ t₂ _ _ heq
      rcases t₁ with ⟨⟨p₁, q₁⟩, r₁⟩; rcases t₂ with ⟨⟨p₂, q₂⟩, r₂⟩
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      obtain ⟨hsum, hp, hq⟩ := heq
      subst hp; subst hq
      have : r₁ = r₂ := by omega
      subst this; rfl
    · intro u hu hne
      rcases u with ⟨N, ⟨p, q⟩⟩
      simp only [S₁, S₂, Finset.mem_sigma, Finset.mem_product, Finset.mem_range] at hu ⊢
      refine ⟨((p, q), N - p - q), ?_, ?_, ?_⟩
      · dsimp only; omega
      · intro hz; apply hne
        dsimp only at hz
        have heq : c - x - (p : ℤ) - q - ((N - p - q : ℕ) : ℤ) = c - x - N := by omega
        simpa [heq] using hz
      · simp only [Sigma.mk.inj_iff, heq_eq_eq]; exact ⟨by omega, trivial⟩
    · intro t _ _
      rcases t with ⟨⟨p, q⟩, r⟩
      dsimp only
      have h1 : p + q + r - p - q = r := by omega
      have h2 : c - x - ((p + q + r : ℕ) : ℤ) = c - x - p - q - r := by omega
      rw [h1, h2]
  rw [hLHS, hRHS]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun N _ =>
    symTauDrop_mul D a N (F.toHahn.coeff x) (G.toHahn.coeff (c - x - N))

/-- The conjugation `F ↦ ξ^a F ξ^(-a)` by `ξ^a = ξ₁^a₁ ⋯ ξₙ^aₙ`, as a homomorphism of `𝕜`-algebras. The exponents `aᵣ`
are arbitrary elements of the commutative `ℚ`-algebra `𝕜`, so `ξ^a` is in general only a formal expression and not
an operator. The map is given by `f ξ^β ↦ ∑_{γ ∈ ℕⁿ} C(a, γ) ∂^γ(f) ξ^(β-γ)`, where `∂^γ` is `∂₁^γ₁ ⋯ ∂ₙ^γₙ`, and
`C(a, γ)` is the product of the binomial coefficients `C(aᵣ, γᵣ)`. -/
def tauVec (a : Fin n → 𝕜) : PsiDS D →ₐ[𝕜] PsiDS D where
  toFun := tauVecFun a
  map_one' := by
    refine ext_coeff fun c => ?_
    rw [tauVecFun_toHahn_coeff_box a 1 c (min 0 c) (c - min 0 c).toNat
      (fun x hx => by rw [toHahn_one, HahnSeries.coeff_single_of_ne (by omega)]) (by omega)]
    by_cases hc : c = 0
    · subst hc
      rw [Finset.sum_eq_single 0]
      · simp
      · intro m _ hm0
        rw [toHahn_one, HahnSeries.coeff_single_of_ne (by omega), map_zero]
      · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos _))
    · rw [toHahn_one, HahnSeries.coeff_single_of_ne hc]
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hcm : c - (m : ℤ) = 0
      · have hm0 : m ≠ 0 := by omega
        rw [hcm, HahnSeries.coeff_single_same, AddMonoidAlgebra.one_def]
        unfold symTauDrop
        rw [LinearMap.sum_apply]
        refine Finset.sum_eq_zero fun γ hγ => ?_
        have hγne : γ ≠ 0 := fun h0 => by
          have := mem_multiIdxOfSum.mp hγ; rw [h0, natWeight_zero] at this; exact hm0 this.symm
        rw [LinearMap.smul_apply, symShiftDeriv_single, D.iterMulti_one_ring, ite_eq_right hγne,
          AddMonoidAlgebra.single_zero, smul_zero]
      · rw [HahnSeries.coeff_single_of_ne hcm, map_zero]
  map_mul' := tauVecFun_mul a
  map_zero' := by
    refine ext_coeff fun c => ?_
    rw [tauVecFun_toHahn_coeff_box a 0 c 0 (c - 0).toNat (fun _ _ => rfl) (by omega)]
    simp
  map_add' F G := by
    refine ext_coeff fun c => ?_
    let a₀ := min F.toHahn.order G.toHahn.order
    have hF : ∀ x < a₀, F.toHahn.coeff x = 0 := fun x hx =>
      HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hx (min_le_left _ _))
    have hG : ∀ x < a₀, G.toHahn.coeff x = 0 := fun x hx =>
      HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hx (min_le_right _ _))
    have hFG : ∀ x < a₀, (F + G).toHahn.coeff x = 0 := fun x hx => by simp [hF x hx, hG x hx]
    rw [toHahn_add, HahnSeries.coeff_add,
      tauVecFun_toHahn_coeff_box a (F + G) c a₀ (c - a₀).toNat hFG (by omega),
      tauVecFun_toHahn_coeff_box a F c a₀ (c - a₀).toNat hF (by omega),
      tauVecFun_toHahn_coeff_box a G c a₀ (c - a₀).toNat hG (by omega),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [toHahn_add, HahnSeries.coeff_add, map_add]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    have hsmul : ∀ (k : 𝕜) (F : PsiDS D), tauVecFun a (k • F) = k • tauVecFun a F := by
      intro k F
      refine ext_coeff fun d => ?_
      let a₀ := F.toHahn.order
      have hF : ∀ x < a₀, F.toHahn.coeff x = 0 := fun _ h => HahnSeries.coeff_eq_zero_of_lt_order h
      have hkF : ∀ x < a₀, (k • F).toHahn.coeff x = 0 := fun x hx => by simp [hF x hx]
      rw [toHahn_smul, HahnSeries.coeff_smul,
        tauVecFun_toHahn_coeff_box a (k • F) d a₀ (d - a₀).toNat hkF (by omega),
        tauVecFun_toHahn_coeff_box a F d a₀ (d - a₀).toNat hF (by omega),
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [toHahn_smul, HahnSeries.coeff_smul, map_smul]
    rw [hsmul]
    congr 1
    refine ext_coeff fun d => ?_
    rw [tauVecFun_toHahn_coeff_box a 1 d (min 0 d) (d - min 0 d).toNat
      (fun x hx => by rw [toHahn_one, HahnSeries.coeff_single_of_ne (by omega)]) (by omega)]
    by_cases hd : d = 0
    · subst hd
      rw [Finset.sum_eq_single 0]
      · simp
      · intro m _ hm0; rw [toHahn_one, HahnSeries.coeff_single_of_ne (by omega), map_zero]
      · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos _))
    · rw [toHahn_one, HahnSeries.coeff_single_of_ne hd]
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hdm : d - (m : ℤ) = 0
      · have hm0 : m ≠ 0 := by omega
        rw [hdm, HahnSeries.coeff_single_same, AddMonoidAlgebra.one_def]
        unfold symTauDrop; rw [LinearMap.sum_apply]
        refine Finset.sum_eq_zero fun γ hγ => ?_
        have hγne : γ ≠ 0 := fun h0 => by
          have := mem_multiIdxOfSum.mp hγ; rw [h0, natWeight_zero] at this; exact hm0 this.symm
        rw [LinearMap.smul_apply, symShiftDeriv_single, D.iterMulti_one_ring, ite_eq_right hγne,
          AddMonoidAlgebra.single_zero, smul_zero]
      · rw [HahnSeries.coeff_single_of_ne hdm, map_zero]

@[simp] theorem tauVec_zero (F : PsiDS D) : tauVec (D := D) 0 F = F := tauVecFun_zero_param F
/-- The conjugation by `ξ^b`, followed by the conjugation by `ξ^a`, is the conjugation by `ξ^(a+b)`, for all lists `a`
and `b` of exponents in `𝕜`. -/
theorem tauVec_comp (a b : Fin n → 𝕜) (F : PsiDS D) :
    tauVec a (tauVec b F) = tauVec (a + b) F := tauVecFun_comp a b F

/-- For a list `k` of integers the map `tauVec k` is the conjugation `F ↦ ξ^k F ξ^(-k)` by the operator
`ξ^k = ξ₁^k₁ ⋯ ξₙ^kₙ`, with the composition of operators. -/
theorem tauVec_int (k : Fin n → ℤ) (F : PsiDS D) :
    tauVec (fun r => (k r : 𝕜)) F = xiPow k * F * xiPow (-k) := by
  refine ext_coeff fun c => ?_
  let Mmax := (c - F.toHahn.order).toNat
  rw [tauVec, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    tauVecFun_toHahn_coeff_box _ F c F.toHahn.order Mmax
      (fun _ h => HahnSeries.coeff_eq_zero_of_lt_order h) (by omega),
    mul_xiPow_coeff (xiPow k * F) (-k) c, totalDegZ_neg,
    xiPow_mul_coeff k F (c + -totalDegZ k) Mmax (by omega)]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  have heq : c + -totalDegZ k + totalDegZ k - (m : ℤ) = c - m := by omega
  rw [heq]
  unfold symTauDrop symMulDrop
  rw [LinearMap.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [LinearMap.smul_apply]
  set S := F.toHahn.coeff (c - m)
  rw [← RawSymbol.sum_single S, map_sum, Finset.smul_sum]
  change ∑ β ∈ S.coeff.support, multiGenChooseVec (fun r => (k r : 𝕜)) γ •
      symShiftDeriv D γ (AddMonoidAlgebra.single β (S.coeff β)) =
    symPairBilin D γ (AddMonoidAlgebra.single k 1)
      (∑ β ∈ S.coeff.support, AddMonoidAlgebra.single β (S.coeff β)) *
      AddMonoidAlgebra.single (-k) 1
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun β _ => ?_
  change multiGenChooseVec (fun r => (k r : 𝕜)) γ •
      symShiftDeriv D γ (AddMonoidAlgebra.single β (S.coeff β)) =
    symPair D γ (AddMonoidAlgebra.single k 1) (AddMonoidAlgebra.single β (S.coeff β)) *
      AddMonoidAlgebra.single (-k) 1
  rw [symShiftDeriv_single, symPair_single_single, smul_mul_assoc,
    AddMonoidAlgebra.single_mul_single, one_mul, mul_one, multiGenChoose]
  congr 2; abel

/-- The conjugation `F ↦ L₀^λ F L₀^(-λ)` by a power of `L₀ = ξ₁ ⋯ ξₙ`, as a homomorphism of `𝕜`-algebras. The exponent
`λ` is an arbitrary element of the commutative `ℚ`-algebra `𝕜`. This is the map `tauVec a` for the list `a` with all
entries equal to `λ`. -/
def tauDiag (lam : 𝕜) : PsiDS D →ₐ[𝕜] PsiDS D :=
  tauVec (fun _ => lam)

@[simp]
theorem tauDiag_zero (F : PsiDS D) : tauDiag (D := D) 0 F = F :=
  tauVec_zero F

/-- The conjugation by `L₀^b`, followed by the conjugation by `L₀^a`, is the conjugation by `L₀^(a+b)`, for all
`a, b ∈ 𝕜`. -/
theorem tauDiag_comp (a b : 𝕜) (F : PsiDS D) :
    tauDiag a (tauDiag b F) = tauDiag (a + b) F :=
  tauVec_comp (fun _ => a) (fun _ => b) F

/-- The conjugation by `L₀^λ`, as an automorphism of the algebra of operators. Its inverse is the conjugation by
`L₀^(-λ)`. -/
def tauDiagEquiv (lam : 𝕜) : PsiDS D ≃ₐ[𝕜] PsiDS D :=
  AlgEquiv.ofAlgHom (tauDiag lam) (tauDiag (-lam))
    (by ext F; simp [tauDiag_comp])
    (by ext F; simp [tauDiag_comp])

theorem tauDiag_toHahn_coeff_box (lam : 𝕜) (F : PsiDS D) (c a₀ : ℤ) (Mmax : ℕ)
    (hF : ∀ x < a₀, F.toHahn.coeff x = 0) (hM : c - a₀ ≤ Mmax) :
    (tauDiag lam F).toHahn.coeff c =
      ∑ m ∈ Finset.range (Mmax + 1), symTauDrop D (fun _ => lam) m (F.toHahn.coeff (c - m)) :=
  tauVecFun_toHahn_coeff_box (fun _ => lam) F c a₀ Mmax hF hM

theorem tauDiag_ordTot_le (lam : 𝕜) (F : PsiDS D) : ordTot (tauDiag lam F) ≤ ordTot F := by
  cases hF : ordTot F with
  | bot =>
    have h0 : F = 0 := ordTot_eq_bot.mp hF
    rw [h0, map_zero, ordTot_zero]
  | coe d =>
    refine ordTot_le_of_toHahn_coeff_eq_zero fun c hc => ?_
    exact tauVecFun_coeff_eq_zero_of_lt (fun _ => lam) F
      (fun x hx => toHahn_coeff_eq_zero_of_ordTot_le hF.le hx) hc

/-- The conjugation by `L₀^λ` preserves the order: `L₀^λ F L₀^(-λ)` has the same order as `F`. -/
@[simp]
theorem tauDiag_ordTot (lam : 𝕜) (F : PsiDS D) : ordTot (tauDiag lam F) = ordTot F := by
  refine le_antisymm (tauDiag_ordTot_le lam F) ?_
  have h := tauDiag_ordTot_le (-lam) (tauDiag lam F)
  rwa [tauDiag_comp, neg_add_cancel, tauDiag_zero] at h

/-- The conjugation by `L₀^λ` does not change the terms of the highest order: if the order of `F` is at most `d`, then
the order of `L₀^λ F L₀^(-λ) - F` is at most `d - 1`. -/
theorem tauDiag_sub_self_ordTot_le (lam : 𝕜) (F : PsiDS D) {d : ℤ}
    (hF : ordTot F ≤ (d : WithBot ℤ)) :
    ordTot (tauDiag lam F - F) ≤ ((d - 1 : ℤ) : WithBot ℤ) := by
  refine ordTot_le_of_toHahn_coeff_eq_zero fun c hc => ?_
  rw [toHahn_sub, HahnSeries.coeff_sub,
    tauDiag_toHahn_coeff_box lam F c (-d) (c - (-d)).toNat
      (fun x hx => toHahn_coeff_eq_zero_of_ordTot_le hF hx) (by omega)]
  have h0 : (c - -d).toNat = 0 := by omega
  rw [h0, Finset.sum_range_one]
  simp

/-- For an integer `k` the map `tauDiag k` is the conjugation `F ↦ L₀^k F L₀^(-k)` by the operator `L₀^k`, with the
composition of operators. -/
theorem tauDiag_int (k : ℤ) (F : PsiDS D) :
    tauDiag (k : 𝕜) F = prodDerivPow k * F * prodDerivPow (-k) := by
  have h := tauVec_int (D := D) (fun _ => k) F
  have hneg : -(fun _ : Fin n => k) = (fun _ : Fin n => -k) := rfl
  rw [hneg] at h
  exact h

@[simp]
theorem tauDiag_xiPow (lam : 𝕜) (α : Fin n → ℤ) :
    tauDiag lam (xiPow (D := D) α) = xiPow α := by
  refine ext_coeff fun c => ?_
  let a₀ := -totalDegZ α
  rw [tauDiag_toHahn_coeff_box lam (xiPow α) c (min a₀ c) (c - min a₀ c).toNat
    (fun x hx => by
      have hlt : x < -totalDegZ α := lt_of_lt_of_le hx (min_le_left _ _)
      simp [xiPow, HahnSeries.coeff_single_of_ne (ne_of_lt hlt)])
    (by omega)]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro m _ hm0
    by_cases hcm : c - (m : ℤ) = -totalDegZ α
    · rw [hcm, xiPow, toHahn_singleMon, HahnSeries.coeff_single_same]
      unfold symTauDrop; rw [LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun γ hγ => ?_
      have hγne : γ ≠ 0 := fun h0 => by
        have := mem_multiIdxOfSum.mp hγ; rw [h0, natWeight_zero] at this; exact hm0 this.symm
      rw [LinearMap.smul_apply, symShiftDeriv_single, D.iterMulti_one_ring, ite_eq_right hγne,
        AddMonoidAlgebra.single_zero, smul_zero]
    · rw [xiPow, toHahn_singleMon, HahnSeries.coeff_single_of_ne hcm, map_zero]
  · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos _))

/-- The conjugation by `L₀^λ` fixes the formal derivatives: `L₀^λ ξᵣ L₀^(-λ) = ξᵣ`. -/
@[simp]
theorem tauDiag_xi (lam : 𝕜) (r : Fin n) :
    tauDiag lam (xi (D := D) r) = xi r :=
  tauDiag_xiPow lam (Pi.single r 1)

/-- Let `z ∈ R` be a coordinate: `∂ₛ(z) = 1`, and `∂ᵣ(z) = 0` for `r ≠ s`. Then `L₀^λ z L₀^(-λ) = z + λ ξₛ⁻¹` for every
`λ ∈ 𝕜`, where `z` stands for the operator of multiplication by `z`. -/
theorem tauDiag_ofCoeff_linear (s : Fin n) (z : R)
    (hz : ∀ r : Fin n, D.deriv r z = if r = s then 1 else 0) (lam : 𝕜) :
    tauDiag lam (ofCoeff (D := D) z) = ofCoeff z + lam • xiInv s := by
  refine ext_coeff fun c => ?_
  have hof : ∀ x < 0, (ofCoeff (D := D) z).toHahn.coeff x = 0 := fun x hx => by
    simp [ofCoeff, HahnSeries.coeff_single_of_ne (by omega : x ≠ 0)]
  let Mmax : ℕ := max 1 c.toNat
  rw [tauDiag_toHahn_coeff_box lam (ofCoeff z) c 0 Mmax hof (by omega)]
  have hsub : Finset.range 2 ⊆ Finset.range (Mmax + 1) := Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_zero, sub_zero, Nat.cast_one, symTauDrop_zero, toHahn_add,
      HahnSeries.coeff_add, toHahn_smul, HahnSeries.coeff_smul]
    congr 1
    by_cases hc : c = 1
    · subst hc
      simp only [sub_self, ofCoeff, toHahn_singleMon, totalDegZ_zero, neg_zero,
        HahnSeries.coeff_single_same, xiInv, xiPow, totalDegZ_single, neg_neg]
      unfold symTauDrop
      rw [LinearMap.sum_apply, multiIdxOfSum_one, Finset.sum_image]
      · rw [Finset.sum_eq_single s]
        · rw [LinearMap.smul_apply, symShiftDeriv_single, CommDerivFamily.iterMulti_single_one,
            hz s, ite_eq_left rfl, multiGenChooseVec_single_one, zero_sub, natToInt_single]
          simp [Pi.single_neg]
        · intro r _ hrs
          rw [LinearMap.smul_apply, symShiftDeriv_single, CommDerivFamily.iterMulti_single_one,
            hz r, ite_eq_right hrs, AddMonoidAlgebra.single_zero, smul_zero]
        · intro h; exact absurd (Finset.mem_univ s) h
      · intro r _ t _ h
        by_contra hrt; have := congrFun h r; simp [Pi.single_eq_of_ne hrt] at this
    · have hne : c - 1 ≠ 0 := by omega
      have hne1 : c ≠ -totalDegZ (Pi.single s (-1 : ℤ)) := by simp [hc]
      rw [ofCoeff, toHahn_singleMon, totalDegZ_zero, neg_zero, HahnSeries.coeff_single_of_ne hne,
        map_zero, xiInv, xiPow, toHahn_singleMon, HahnSeries.coeff_single_of_ne hne1, smul_zero]
  · intro m _ hm
    have hm2 : 2 ≤ m := by rw [Finset.mem_range] at hm; omega
    by_cases hcm : c - (m : ℤ) = 0
    · rw [hcm, ofCoeff, toHahn_singleMon, totalDegZ_zero, neg_zero, HahnSeries.coeff_single_same]
      unfold symTauDrop; rw [LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun γ hγ => ?_
      have hw : natWeight γ = m := mem_multiIdxOfSum.mp hγ
      rw [LinearMap.smul_apply, symShiftDeriv_single]
      have hDz : D.iterMulti γ z = 0 := by
        by_cases hother : ∃ r : Fin n, r ≠ s ∧ γ r ≠ 0
        · obtain ⟨r, hrs, hgr⟩ := hother
          have hsplit : γ = (γ - Pi.single r 1) + Pi.single r 1 := by
            funext i; by_cases hi : i = r
            · subst hi; simp; omega
            · simp [Pi.single_eq_of_ne hi]
          rw [hsplit, D.iterMulti_add, D.iterMulti_single_one, hz r, ite_eq_right hrs, map_zero]
        · push Not at hother
          have hgs : γ s = m := by
            rw [← hw, natWeight, Finset.sum_eq_single s]
            · intro r _ hrs; exact hother r hrs
            · intro h; exact absurd (Finset.mem_univ s) h
          have hsplit : γ = (γ - Pi.single s 1) + Pi.single s 1 := by
            funext i; by_cases hi : i = s
            · subst hi; simp; omega
            · simp [Pi.single_eq_of_ne hi]
          have hrem_ne : γ - Pi.single s 1 ≠ 0 := by
            intro h0; have := congrFun h0 s; simp at this; omega
          rw [hsplit, D.iterMulti_add, D.iterMulti_single_one, hz s, ite_eq_left rfl,
            D.iterMulti_one_ring, ite_eq_right hrem_ne]
      rw [hDz, AddMonoidAlgebra.single_zero, smul_zero]
    · rw [ofCoeff, toHahn_singleMon, totalDegZ_zero, neg_zero, HahnSeries.coeff_single_of_ne hcm,
        map_zero]

/-! ### Formal products with a power of `L₀ = ξ₁ ⋯ ξₙ` -/

/-- The space of the formal products `F L₀^λ` of an operator `F` and a power of `L₀ = ξ₁ ⋯ ξₙ`, for a fixed exponent
`λ ∈ 𝕜`. An element is given by the operator `F`, its component `toPsiDS`. If `𝕜` is a `ℚ`-algebra, the operators
`G` act on this space from the left by `G (F L₀^λ) = (G F) L₀^λ`, and from the right by
`(F L₀^λ) G = (F τ(G)) L₀^λ`, where `τ(G) = L₀^λ G L₀^(-λ)` is the conjugation by `L₀^λ` (`tauDiag`). -/
@[ext]
structure PsiDSTwisted {𝕜 : Type*} [CommRing 𝕜] {n : ℕ} {R : Type*} [Ring R] [Algebra 𝕜 R]
    (D : CommDerivFamily 𝕜 n R) (lam : 𝕜) where
  toPsiDS : PsiDS D

namespace PsiDSTwisted

section Basic

variable {lam : 𝕜}

omit [Algebra ℚ 𝕜] in
theorem toPsiDS_injective : Function.Injective (toPsiDS : PsiDSTwisted D lam → PsiDS D) :=
  fun _ _ h => PsiDSTwisted.ext h

instance : Zero (PsiDSTwisted D lam) := ⟨⟨0⟩⟩
instance : Inhabited (PsiDSTwisted D lam) := ⟨0⟩
instance : Add (PsiDSTwisted D lam) := ⟨fun x y => ⟨x.toPsiDS + y.toPsiDS⟩⟩
instance : Neg (PsiDSTwisted D lam) := ⟨fun x => ⟨-x.toPsiDS⟩⟩
instance : Sub (PsiDSTwisted D lam) := ⟨fun x y => ⟨x.toPsiDS - y.toPsiDS⟩⟩
instance : SMul ℕ (PsiDSTwisted D lam) := ⟨fun m x => ⟨m • x.toPsiDS⟩⟩
instance : SMul ℤ (PsiDSTwisted D lam) := ⟨fun m x => ⟨m • x.toPsiDS⟩⟩
instance : SMul 𝕜 (PsiDSTwisted D lam) := ⟨fun c x => ⟨c • x.toPsiDS⟩⟩

omit [Algebra ℚ 𝕜] in
@[simp] theorem toPsiDS_zero : (0 : PsiDSTwisted D lam).toPsiDS = 0 := rfl
omit [Algebra ℚ 𝕜] in
@[simp] theorem toPsiDS_add (x y : PsiDSTwisted D lam) : (x + y).toPsiDS = x.toPsiDS + y.toPsiDS := rfl
omit [Algebra ℚ 𝕜] in
@[simp] theorem toPsiDS_neg (x : PsiDSTwisted D lam) : (-x).toPsiDS = -x.toPsiDS := rfl
omit [Algebra ℚ 𝕜] in
@[simp] theorem toPsiDS_sub (x y : PsiDSTwisted D lam) : (x - y).toPsiDS = x.toPsiDS - y.toPsiDS := rfl
omit [Algebra ℚ 𝕜] in
@[simp] theorem toPsiDS_smul (c : 𝕜) (x : PsiDSTwisted D lam) : (c • x).toPsiDS = c • x.toPsiDS := rfl

instance : AddCommGroup (PsiDSTwisted D lam) :=
  toPsiDS_injective.addCommGroup toPsiDS rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module 𝕜 (PsiDSTwisted D lam) :=
  toPsiDS_injective.module 𝕜
    { toFun := toPsiDS, map_zero' := rfl, map_add' := fun _ _ => rfl }
    (fun _ _ => rfl)

/-- The operators `G` act on the formal products from the left, by `G (F L₀^λ) = (G F) L₀^λ`. -/
instance : SMul (PsiDS D) (PsiDSTwisted D lam) := ⟨fun A x => ⟨A * x.toPsiDS⟩⟩

@[simp]
theorem toPsiDS_smul_left (A : PsiDS D) (x : PsiDSTwisted D lam) :
    (A • x).toPsiDS = A * x.toPsiDS := rfl

instance : Module (PsiDS D) (PsiDSTwisted D lam) where
  one_smul x := PsiDSTwisted.ext (one_mul x.toPsiDS)
  mul_smul A B x := PsiDSTwisted.ext (mul_assoc A B x.toPsiDS)
  smul_zero A := PsiDSTwisted.ext (mul_zero A)
  smul_add A x y := PsiDSTwisted.ext (mul_add A x.toPsiDS y.toPsiDS)
  add_smul A B x := PsiDSTwisted.ext (add_mul A B x.toPsiDS)
  zero_smul x := PsiDSTwisted.ext (zero_mul x.toPsiDS)

/-- The operators `G` act on the formal products from the right, by `(F L₀^λ) G = (F τ(G)) L₀^λ`, where `τ` is the
conjugation by `L₀^λ` (`tauDiag`). In Lean this is an action of the opposite algebra from the left. -/
instance : SMul (PsiDS D)ᵐᵒᵖ (PsiDSTwisted D lam) :=
  ⟨fun B x => ⟨x.toPsiDS * tauDiag lam (MulOpposite.unop B)⟩⟩

@[simp]
theorem toPsiDS_smul_right (B : PsiDS D) (x : PsiDSTwisted D lam) :
    (MulOpposite.op B • x).toPsiDS = x.toPsiDS * tauDiag lam B := rfl

instance : Module (PsiDS D)ᵐᵒᵖ (PsiDSTwisted D lam) where
  one_smul x := PsiDSTwisted.ext (by change x.toPsiDS * tauDiag lam 1 = x.toPsiDS; simp)
  mul_smul B₁ B₂ x := PsiDSTwisted.ext (by
    change x.toPsiDS * tauDiag lam (MulOpposite.unop B₂ * MulOpposite.unop B₁) =
      x.toPsiDS * tauDiag lam (MulOpposite.unop B₂) * tauDiag lam (MulOpposite.unop B₁)
    rw [map_mul, mul_assoc])
  smul_zero _ := PsiDSTwisted.ext (zero_mul _)
  smul_add _ _ _ := PsiDSTwisted.ext (add_mul _ _ _)
  add_smul B₁ B₂ x := PsiDSTwisted.ext (by
    change x.toPsiDS * tauDiag lam (MulOpposite.unop B₁ + MulOpposite.unop B₂) =
      x.toPsiDS * tauDiag lam (MulOpposite.unop B₁) + x.toPsiDS * tauDiag lam (MulOpposite.unop B₂)
    rw [map_add, mul_add])
  zero_smul x := PsiDSTwisted.ext (by change x.toPsiDS * tauDiag lam 0 = 0; simp)

instance : SMulCommClass (PsiDS D) (PsiDS D)ᵐᵒᵖ (PsiDSTwisted D lam) where
  smul_comm A B x := PsiDSTwisted.ext (mul_assoc A x.toPsiDS (tauDiag lam (MulOpposite.unop B))).symm

/-- The product `(F L₀^a)(G L₀^b) = (F τ(G)) L₀^(a+b)` of two formal products with the exponents `a, b ∈ 𝕜`, where `τ`
is the conjugation by `L₀^a` (`tauDiag`). It is associative (`tmul_assoc_toPsiDS`). -/
def tmul {a b : 𝕜} (x : PsiDSTwisted D a) (y : PsiDSTwisted D b) : PsiDSTwisted D (a + b) :=
  ⟨x.toPsiDS * tauDiag a y.toPsiDS⟩

@[simp]
theorem toPsiDS_tmul {a b : 𝕜} (x : PsiDSTwisted D a) (y : PsiDSTwisted D b) :
    (tmul x y).toPsiDS = x.toPsiDS * tauDiag a y.toPsiDS := rfl

/-- The product of formal products (`tmul`) is associative: `(x y) z = x (y z)` for `x = F L₀^a`, `y = G L₀^b` and
`z = H L₀^c`. In Lean the two sides belong to different types, with the exponents `(a+b)+c` and `a+(b+c)`, so the
statement is the equality of their components `toPsiDS`. -/
theorem tmul_assoc_toPsiDS {a b c : 𝕜}
    (x : PsiDSTwisted D a) (y : PsiDSTwisted D b) (z : PsiDSTwisted D c) :
    (tmul (tmul x y) z).toPsiDS = (tmul x (tmul y z)).toPsiDS := by
  simp only [toPsiDS_tmul, map_mul, tauDiag_comp, mul_assoc]

end Basic

end PsiDSTwisted

end Twisting

end VertexAlgebraTools.PsiDS
