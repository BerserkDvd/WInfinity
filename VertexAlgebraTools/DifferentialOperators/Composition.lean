module

public import VertexAlgebraTools.DifferentialOperators.PseudoDifferential
public import VertexAlgebraTools.DifferentialOperators.SymbolProduct
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The algebra of formal pseudodifferential operators

This file defines the composition of formal pseudodifferential operators `F = ∑_α f_α ξ^α`, `α ∈ ℤⁿ`, in the formal
derivatives `ξ₁, …, ξₙ` (`PsiDS` in `VertexAlgebraTools.DifferentialOperators.PseudoDifferential`). The coefficients
`f_α` belong to an associative algebra `R` over a commutative `ℚ`-algebra `𝕜`, with commuting derivations `∂₁, …, ∂ₙ`.
The algebra `R` need not be commutative, so matrices of functions are allowed. The composition of two monomials is

`(a ξ^α)(b ξ^β) = ∑_{γ ∈ ℕⁿ} C(α, γ) a ∂^γ(b) ξ^(α+β-γ)`,

where `∂^γ` is `∂₁^γ₁ ⋯ ∂ₙ^γₙ`, and `C(α, γ)` is the product of the binomial coefficients `C(αᵣ, γᵣ)`.

* `instRingPsiDS`, `instAlgebraPsiDS`: the operators form an associative algebra over `𝕜` with the unit `1`.
* `xi_mul_ofCoeff`: `ξᵣ f = f ξᵣ + ∂ᵣ(f)`, where `f ∈ R` stands for the multiplication by `f`. The map that sends `f` to
  this multiplication is a homomorphism of algebras (`ofCoeffAlgHom`).
* `xiPow_mul_xiPow`: `ξ^α ξ^β = ξ^(α+β)` for all `α, β ∈ ℤⁿ`. In particular the `ξᵣ` commute and are invertible.
* `ordTot_mul_le`: the order of `F G` is at most the sum of the orders of `F` and `G`.
* `comm_ordTot_and_coeff_subleading`, `leadingSymbol_comm`: let `R` be commutative, and let `F` and `G` have the orders
  `d₁` and `d₂`. The terms of order `d₁ + d₂` in `F G - G F` cancel, and the part of order `d₁ + d₂ - 1` is the Poisson
  bracket of the leading symbols of `F` and `G` (`poissonBracket` in
  `VertexAlgebraTools.DifferentialOperators.Symbols`).

*Proof.* The orders of the terms of `F` and `G` are bounded above, so the part of `F G` of a given order is a finite sum
(`mul_toHahn_coeff_box`). After an exchange of finite sums the associativity is the identity `symMulDrop_assoc` for
Laurent polynomials in `VertexAlgebraTools.DifferentialOperators.SymbolProduct`.

*Sources.* For functions of one variable the algebra was introduced by I. Schur, *Über vertauschbare lineare
Differentialausdrücke*, Sitzungsber. Berliner Math. Ges. 4 (1905), 2–8; see A. N. Parshin,
arXiv:math/9911098, Section 1. For one derivation of an algebra that need not be commutative see F. Fathizadeh and
M. Khalkhali, arXiv:0810.0484v2, Section 2. For several commuting derivations a calculus with functions of `ξ` as
symbols is due to A. Connes, arXiv:hep-th/0101093 (translation of a note of 1980), Proposition 8; the composition, order
by order, is (7.9) of H. Ha, G. Lee and R. Ponge, arXiv:1803.03580v3.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.PsiDS

section Multiplication

variable {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] {n : ℕ} {R : Type*} [Ring R] [Algebra 𝕜 R]
  {D : CommDerivFamily 𝕜 n R}

/-- The part of order `-c` of the composition `F G` of two operators: the sum of `F_i ∘ₘ G_j` over all integers `i`, `j`
and all `m ≥ 0` with `i + j - m = -c`. Here `F_i` and `G_j` are the parts of `F` and `G` of the orders `i` and `j`,
and `∘ₘ` is the part of the composition of Laurent polynomials that lowers the degree by `m` (`symMulDrop`). The
orders of the terms of `F` and `G` are bounded above, so only finitely many terms of the sum are not zero. -/
def mulCoeff (F G : PsiDS D) (c : ℤ) : RawSymbol n R :=
  let a₀ := F.toHahn.order
  let b₀ := G.toHahn.order
  ∑ m ∈ Finset.range ((c - a₀ - b₀).toNat + 1),
    ∑ a ∈ Finset.Icc a₀ (c - b₀ - m),
      symMulDrop D m (F.toHahn.coeff a) (G.toHahn.coeff (c - a - m))

private theorem mulCoeff_eq_box (F G : PsiDS D) (c a₀ b₀ Amax : ℤ) (Mmax : ℕ)
    (hF : ∀ a < a₀, F.toHahn.coeff a = 0)
    (hG : ∀ b < b₀, G.toHahn.coeff b = 0)
    (hM : c - a₀ - b₀ ≤ Mmax)
    (hA : c - b₀ ≤ Amax) :
    mulCoeff F G c =
      ∑ m ∈ Finset.range (Mmax + 1),
        ∑ a ∈ Finset.Icc a₀ Amax,
          symMulDrop D m (F.toHahn.coeff a) (G.toHahn.coeff (c - a - m)) := by
  let f : ℕ → ℤ → RawSymbol n R := fun m a =>
    symMulDrop D m (F.toHahn.coeff a) (G.toHahn.coeff (c - a - m))
  let a₁ := min F.toHahn.order a₀
  let b₁ := min G.toHahn.order b₀
  let M₁ := max (c - F.toHahn.order - G.toHahn.order).toNat (max Mmax (c - a₁ - b₁).toNat)
  let A₁ := max (c - G.toHahn.order) (max Amax (c - b₁))
  have hconv : ∀ (a' b' A' : ℤ) (M' : ℕ),
      (∀ a < a', F.toHahn.coeff a = 0) →
      (∀ b < b', G.toHahn.coeff b = 0) →
      (a₁ ≤ a') → (b₁ ≤ b') → (M' ≤ M₁) → (A' ≤ A₁) →
      (c - a' - b' ≤ M') →
      (∀ m ≤ M', c - b' - m ≤ A') →
      (∑ m ∈ Finset.range (M' + 1), ∑ a ∈ Finset.Icc a' (min A' (c - b' - m)), f m a) =
      (∑ m ∈ Finset.range (M₁ + 1), ∑ a ∈ Finset.Icc a₁ A₁, f m a) := by
    intro a' b' A' M' hFa' hGb' ha1 hb1 hM1 hA1 hM' hA'
    have hinner : ∀ m ∈ Finset.range (M' + 1),
        ∑ a ∈ Finset.Icc a' (min A' (c - b' - m)), f m a =
        ∑ a ∈ Finset.Icc a₁ A₁, f m a := by
      intro m hm
      have hmle : m ≤ M' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hsub : Finset.Icc a' (min A' (c - b' - m)) ⊆ Finset.Icc a₁ A₁ := by
        intro a ha
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp ha
        exact Finset.mem_Icc.mpr ⟨le_trans ha1 h1, le_trans h2 (le_trans (min_le_left _ _) hA1)⟩
      rw [Finset.sum_subset hsub]
      intro a _ ha'
      simp only [Finset.mem_Icc, not_and_or, not_le] at ha'
      rcases ha' with hlt | hgt
      · simp [f, hFa' a hlt]
      · have hmin : min A' (c - b' - m) = c - b' - m := min_eq_right (hA' m hmle)
        rw [hmin] at hgt
        simp [f, hGb' (c - a - m) (by omega)]
    rw [Finset.sum_congr rfl hinner]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hM1)) ?_
    intro m _ hm'
    have hgt : M' < m := by rw [Finset.mem_range] at hm'; omega
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : a < a'
    · simp [f, hFa' a ha]
    · simp [f, hGb' (c - a - m) (by omega)]
  have hL := hconv F.toHahn.order G.toHahn.order (c - G.toHahn.order)
    (c - F.toHahn.order - G.toHahn.order).toNat
    (fun _ h => HahnSeries.coeff_eq_zero_of_lt_order h)
    (fun _ h => HahnSeries.coeff_eq_zero_of_lt_order h)
    (min_le_left _ _) (min_le_left _ _) (le_max_left _ _) (le_max_left _ _)
    (by omega) (fun m _ => by omega)
  have hR' := hconv a₀ b₀ Amax Mmax hF hG
    (min_le_right _ _) (min_le_right _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) (le_max_right _ _))
    hM (fun m _ => by omega)
  have hLsimp :
      ∑ m ∈ Finset.range ((c - F.toHahn.order - G.toHahn.order).toNat + 1),
        ∑ a ∈ Finset.Icc F.toHahn.order (min (c - G.toHahn.order) (c - G.toHahn.order - m)), f m a =
      mulCoeff F G c := by
    unfold mulCoeff
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [min_eq_right (by omega)]
  have hRsimp :
      ∑ m ∈ Finset.range (Mmax + 1), ∑ a ∈ Finset.Icc a₀ (min Amax (c - b₀ - m)), f m a =
      ∑ m ∈ Finset.range (Mmax + 1), ∑ a ∈ Finset.Icc a₀ Amax, f m a := by
    refine Finset.sum_congr rfl fun m _ => ?_
    refine Finset.sum_subset (fun a ha => ?_) (fun a _ ha' => ?_)
    · obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp ha
      exact Finset.mem_Icc.mpr ⟨h1, le_trans h2 (min_le_left _ _)⟩
    · simp only [Finset.mem_Icc, not_and_or, not_le] at ha'
      rcases ha' with hlt | hgt
      · simp [f, hF a hlt]
      · rw [min_eq_right (by omega)] at hgt
        simp [f, hG (c - a - m) (by omega)]
  rw [← hLsimp, hL, ← hR', hRsimp]

theorem mulCoeff_bddBelow (F G : PsiDS D) :
    BddBelow (Function.support (mulCoeff F G)) := by
  refine ⟨F.toHahn.order + G.toHahn.order, fun c hc => ?_⟩
  by_contra hlt
  have hlt' : c < F.toHahn.order + G.toHahn.order := not_le.mp hlt
  apply hc
  unfold mulCoeff
  refine Finset.sum_eq_zero fun m _ => ?_
  have hempty : Finset.Icc F.toHahn.order (c - G.toHahn.order - m) = ∅ := by
    rw [Finset.Icc_eq_empty_iff]; omega
  rw [hempty, Finset.sum_empty]

theorem mulCoeff_isHomog (F G : PsiDS D) (c : ℤ) :
    RawSymbol.IsHomog (-c) (mulCoeff F G c) := by
  unfold mulCoeff
  refine RawSymbol.IsHomog.sum fun m _ => RawSymbol.IsHomog.sum fun a _ => ?_
  have h := symMulDrop_isHomog D m (F.isHomog a) (G.isHomog (c - a - m))
  have hdeg : -a + -(c - a - (m : ℤ)) - (m : ℤ) = -c := by omega
  rwa [hdeg] at h

instance : Mul (PsiDS D) :=
  ⟨fun F G => ofHahnCoeff (mulCoeff F G) (mulCoeff_bddBelow F G) (mulCoeff_isHomog F G)⟩

/-- The part of order `-c` of a composition `F G` as a finite sum, for arbitrary bounds that are large enough. Let `F_i`
and `G_j` be the parts of `F` and `G` of the orders `i` and `j`, and suppose that `F_{-a} = 0` for all `a < a₀` and
`G_{-b} = 0` for all `b < b₀`. If `Mmax ≥ c - a₀ - b₀` and `Amax ≥ c - b₀`, then the part of order `-c` is the sum
of `F_{-a} ∘ₘ G_{-b}` with `b = c - a - m` over `0 ≤ m ≤ Mmax` and `a₀ ≤ a ≤ Amax`. Here `∘ₘ` is the part of the
composition of Laurent polynomials that lowers the degree by `m` (`symMulDrop`). -/
theorem mul_toHahn_coeff_box (F G : PsiDS D) (c a₀ b₀ Amax : ℤ) (Mmax : ℕ)
    (hF : ∀ a < a₀, F.toHahn.coeff a = 0)
    (hG : ∀ b < b₀, G.toHahn.coeff b = 0)
    (hM : c - a₀ - b₀ ≤ Mmax)
    (hA : c - b₀ ≤ Amax) :
    (F * G).toHahn.coeff c =
      ∑ m ∈ Finset.range (Mmax + 1),
        ∑ a ∈ Finset.Icc a₀ Amax,
          symMulDrop D m (F.toHahn.coeff a) (G.toHahn.coeff (c - a - m)) :=
  mulCoeff_eq_box F G c a₀ b₀ Amax Mmax hF hG hM hA

theorem mul_toHahn_coeff_eq_zero_of_lt (F G : PsiDS D) {a₀ b₀ c : ℤ}
    (hF : ∀ a < a₀, F.toHahn.coeff a = 0)
    (hG : ∀ b < b₀, G.toHahn.coeff b = 0)
    (hc : c < a₀ + b₀) : (F * G).toHahn.coeff c = 0 := by
  rw [mul_toHahn_coeff_box F G c a₀ b₀ (c - b₀) 0 hF hG (by omega) le_rfl]
  have hempty : Finset.Icc a₀ (c - b₀) = ∅ := by rw [Finset.Icc_eq_empty_iff]; omega
  simp [hempty]

/-- The order of a composition `F G` is at most the sum of the orders of `F` and `G`. -/
theorem ordTot_mul_le (F G : PsiDS D) : ordTot (F * G) ≤ ordTot F + ordTot G := by
  cases hF : ordTot F with
  | bot =>
    have h0 : F = 0 := ordTot_eq_bot.mp hF
    have hmul0 : F * G = 0 := by
      refine ext_coeff fun c => ?_
      rw [h0, mul_toHahn_coeff_box 0 G c 0 G.toHahn.order (c - G.toHahn.order)
        (c - 0 - G.toHahn.order).toNat (fun _ _ => rfl)
        (fun _ h => HahnSeries.coeff_eq_zero_of_lt_order h) (by omega) le_rfl]
      simp
    simp [hmul0]
  | coe dF =>
    cases hG : ordTot G with
    | bot =>
      have h0 : G = 0 := ordTot_eq_bot.mp hG
      have hmul0 : F * G = 0 := by
        refine ext_coeff fun c => ?_
        rw [h0, mul_toHahn_coeff_box F 0 c F.toHahn.order 0 (c - 0)
          (c - F.toHahn.order - 0).toNat
          (fun _ h => HahnSeries.coeff_eq_zero_of_lt_order h) (fun _ _ => rfl) (by omega) le_rfl]
        simp
      simp [hmul0]
    | coe dG =>
      change ordTot (F * G) ≤ ((dF + dG : ℤ) : WithBot ℤ)
      refine ordTot_le_of_toHahn_coeff_eq_zero fun c hc => ?_
      exact mul_toHahn_coeff_eq_zero_of_lt F G
        (fun a ha => toHahn_coeff_eq_zero_of_ordTot_le hF.le ha)
        (fun b hb => toHahn_coeff_eq_zero_of_ordTot_le hG.le hb) (by omega)

theorem zero_mul_psids (F : PsiDS D) : (0 : PsiDS D) * F = 0 := by
  refine ext_coeff fun c => ?_
  rw [mul_toHahn_coeff_box 0 F c 0 F.toHahn.order (c - F.toHahn.order)
    (c - 0 - F.toHahn.order).toNat (fun _ _ => rfl)
    (fun _ h => HahnSeries.coeff_eq_zero_of_lt_order h) (by omega) le_rfl]
  simp

theorem mul_zero_psids (F : PsiDS D) : F * (0 : PsiDS D) = 0 := by
  refine ext_coeff fun c => ?_
  rw [mul_toHahn_coeff_box F 0 c F.toHahn.order 0 (c - 0)
    (c - F.toHahn.order - 0).toNat
    (fun _ h => HahnSeries.coeff_eq_zero_of_lt_order h) (fun _ _ => rfl) (by omega) le_rfl]
  simp

theorem add_mul_psids (F G H : PsiDS D) : (F + G) * H = F * H + G * H := by
  refine ext_coeff fun c => ?_
  let a₀ := min F.toHahn.order G.toHahn.order
  let b₀ := H.toHahn.order
  have hF : ∀ a < a₀, F.toHahn.coeff a = 0 := fun a ha =>
    HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le ha (min_le_left _ _))
  have hG : ∀ a < a₀, G.toHahn.coeff a = 0 := fun a ha =>
    HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le ha (min_le_right _ _))
  have hFG : ∀ a < a₀, (F + G).toHahn.coeff a = 0 := fun a ha => by simp [hF a ha, hG a ha]
  have hH : ∀ b < b₀, H.toHahn.coeff b = 0 := fun _ h => HahnSeries.coeff_eq_zero_of_lt_order h
  rw [toHahn_add, HahnSeries.coeff_add,
    mul_toHahn_coeff_box (F + G) H c a₀ b₀ (c - b₀) (c - a₀ - b₀).toNat hFG hH (by omega) le_rfl,
    mul_toHahn_coeff_box F H c a₀ b₀ (c - b₀) (c - a₀ - b₀).toNat hF hH (by omega) le_rfl,
    mul_toHahn_coeff_box G H c a₀ b₀ (c - b₀) (c - a₀ - b₀).toNat hG hH (by omega) le_rfl,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [toHahn_add, HahnSeries.coeff_add, symMulDrop_add_left]

theorem mul_add_psids (F G H : PsiDS D) : F * (G + H) = F * G + F * H := by
  refine ext_coeff fun c => ?_
  let a₀ := F.toHahn.order
  let b₀ := min G.toHahn.order H.toHahn.order
  have hF : ∀ a < a₀, F.toHahn.coeff a = 0 := fun _ h => HahnSeries.coeff_eq_zero_of_lt_order h
  have hG : ∀ b < b₀, G.toHahn.coeff b = 0 := fun b hb =>
    HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hb (min_le_left _ _))
  have hH : ∀ b < b₀, H.toHahn.coeff b = 0 := fun b hb =>
    HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hb (min_le_right _ _))
  have hGH : ∀ b < b₀, (G + H).toHahn.coeff b = 0 := fun b hb => by simp [hG b hb, hH b hb]
  rw [toHahn_add, HahnSeries.coeff_add,
    mul_toHahn_coeff_box F (G + H) c a₀ b₀ (c - b₀) (c - a₀ - b₀).toNat hF hGH (by omega) le_rfl,
    mul_toHahn_coeff_box F G c a₀ b₀ (c - b₀) (c - a₀ - b₀).toNat hF hG (by omega) le_rfl,
    mul_toHahn_coeff_box F H c a₀ b₀ (c - b₀) (c - a₀ - b₀).toNat hF hH (by omega) le_rfl,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [toHahn_add, HahnSeries.coeff_add, symMulDrop_add_right]

theorem one_mul_psids (F : PsiDS D) : (1 : PsiDS D) * F = F := by
  refine ext_coeff fun c => ?_
  let a₀ := min 0 (c - F.toHahn.order)
  let b₀ := F.toHahn.order
  have h1 : ∀ a < a₀, (1 : PsiDS D).toHahn.coeff a = 0 := fun a ha => by
    rw [toHahn_one, HahnSeries.coeff_single_of_ne (by omega)]
  have hF : ∀ b < b₀, F.toHahn.coeff b = 0 := fun _ h => HahnSeries.coeff_eq_zero_of_lt_order h
  rw [mul_toHahn_coeff_box 1 F c a₀ b₀ (max 0 (c - b₀)) (c - a₀ - b₀).toNat
    h1 hF (by omega) (le_max_right _ _)]
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · simp [symMulDrop_zero]
    · intro a _ ha0
      rw [toHahn_one, HahnSeries.coeff_single_of_ne ha0, symMulDrop_zero_left]
    · intro h0; exfalso; exact h0 (Finset.mem_Icc.mpr ⟨min_le_left _ _, le_max_left _ _⟩)
  · intro m _ hm0
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha0 : a = 0
    · subst ha0
      rw [toHahn_one, HahnSeries.coeff_single_same]
      unfold symMulDrop
      refine Finset.sum_eq_zero fun γ hγ => ?_
      have hne : γ ≠ 0 := fun h0 => by
        have := mem_multiIdxOfSum.mp hγ; rw [h0, natWeight_zero] at this; exact hm0 this.symm
      rw [AddMonoidAlgebra.one_def]
      unfold symPair
      rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
      refine Finset.sum_eq_zero fun β _ => ?_
      dsimp only
      have h0 : multiGenChoose (𝕜 := 𝕜) 0 γ = 0 := by
        unfold multiGenChoose
        have hzero : (fun r : Fin n => (((0 : Fin n → ℤ) r : ℤ) : 𝕜)) = 0 := by funext r; simp
        rw [hzero]
        exact multiGenChooseVec_zero_left_eq_zero hne
      rw [h0, zero_smul]
    · rw [toHahn_one, HahnSeries.coeff_single_of_ne ha0, symMulDrop_zero_left]
  · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos _))

theorem mul_one_psids (F : PsiDS D) : F * (1 : PsiDS D) = F := by
  refine ext_coeff fun c => ?_
  let a₀ := min F.toHahn.order c
  let b₀ : ℤ := 0
  have hF : ∀ a < a₀, F.toHahn.coeff a = 0 := fun a ha =>
    HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le ha (min_le_left _ _))
  have h1 : ∀ b < b₀, (1 : PsiDS D).toHahn.coeff b = 0 := fun b hb => by
    rw [toHahn_one, HahnSeries.coeff_single_of_ne (by omega)]
  rw [mul_toHahn_coeff_box F 1 c a₀ b₀ (max c (c - b₀)) (c - a₀ - b₀).toNat
    hF h1 (by omega) (le_max_right _ _)]
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single c]
    · simp [symMulDrop_zero]
    · intro a _ hac
      rw [toHahn_one, HahnSeries.coeff_single_of_ne (by omega), symMulDrop_zero_right]
    · intro hc; exfalso; exact hc (Finset.mem_Icc.mpr ⟨min_le_right _ _, le_max_left _ _⟩)
  · intro m _ hm0
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases hca : c - a - m = 0
    · rw [hca, toHahn_one, HahnSeries.coeff_single_same]
      unfold symMulDrop
      refine Finset.sum_eq_zero fun γ hγ => ?_
      have hne : γ ≠ 0 := fun h0 => by
        have := mem_multiIdxOfSum.mp hγ; rw [h0, natWeight_zero] at this; exact hm0 this.symm
      rw [AddMonoidAlgebra.one_def]
      unfold symPair
      refine Finset.sum_eq_zero fun α _ => ?_
      dsimp only
      rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp), D.iterMulti_one_ring,
        ite_eq_right hne, mul_zero, AddMonoidAlgebra.single_zero, smul_zero]
    · rw [toHahn_one, HahnSeries.coeff_single_of_ne hca, symMulDrop_zero_right]
  · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos _))

theorem smul_mul_psids (c : 𝕜) (F G : PsiDS D) : (c • F) * G = c • (F * G) := by
  refine ext_coeff fun d => ?_
  let a₀ := F.toHahn.order
  let b₀ := G.toHahn.order
  have hF : ∀ a < a₀, F.toHahn.coeff a = 0 := fun _ h => HahnSeries.coeff_eq_zero_of_lt_order h
  have hcF : ∀ a < a₀, (c • F).toHahn.coeff a = 0 := fun a ha => by simp [hF a ha]
  have hG : ∀ b < b₀, G.toHahn.coeff b = 0 := fun _ h => HahnSeries.coeff_eq_zero_of_lt_order h
  rw [toHahn_smul, HahnSeries.coeff_smul,
    mul_toHahn_coeff_box (c • F) G d a₀ b₀ (d - b₀) (d - a₀ - b₀).toNat hcF hG (by omega) le_rfl,
    mul_toHahn_coeff_box F G d a₀ b₀ (d - b₀) (d - a₀ - b₀).toNat hF hG (by omega) le_rfl,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [toHahn_smul, HahnSeries.coeff_smul, symMulDrop_smul_left]

theorem mul_smul_psids (c : 𝕜) (F G : PsiDS D) : F * (c • G) = c • (F * G) := by
  refine ext_coeff fun d => ?_
  let a₀ := F.toHahn.order
  let b₀ := G.toHahn.order
  have hF : ∀ a < a₀, F.toHahn.coeff a = 0 := fun _ h => HahnSeries.coeff_eq_zero_of_lt_order h
  have hG : ∀ b < b₀, G.toHahn.coeff b = 0 := fun _ h => HahnSeries.coeff_eq_zero_of_lt_order h
  have hcG : ∀ b < b₀, (c • G).toHahn.coeff b = 0 := fun b hb => by simp [hG b hb]
  rw [toHahn_smul, HahnSeries.coeff_smul,
    mul_toHahn_coeff_box F (c • G) d a₀ b₀ (d - b₀) (d - a₀ - b₀).toNat hF hcG (by omega) le_rfl,
    mul_toHahn_coeff_box F G d a₀ b₀ (d - b₀) (d - a₀ - b₀).toNat hF hG (by omega) le_rfl,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [toHahn_smul, HahnSeries.coeff_smul, symMulDrop_smul_right]

/-- The composition of formal pseudodifferential operators is associative: `(F G) H = F (G H)`. The coefficients belong
to an associative algebra `R` over a commutative `ℚ`-algebra, and `R` need not be commutative. In every order the
statement follows from the identity `symMulDrop_assoc` for Laurent polynomials. -/
theorem mul_assoc_psids (F G H : PsiDS D) : (F * G) * H = F * (G * H) := by
  refine ext_coeff fun d => ?_
  let a₀ := F.toHahn.order
  let b₀ := G.toHahn.order
  let c₀ := H.toHahn.order
  have hF : ∀ a < a₀, F.toHahn.coeff a = 0 := fun _ h => HahnSeries.coeff_eq_zero_of_lt_order h
  have hG : ∀ b < b₀, G.toHahn.coeff b = 0 := fun _ h => HahnSeries.coeff_eq_zero_of_lt_order h
  have hH : ∀ c < c₀, H.toHahn.coeff c = 0 := fun _ h => HahnSeries.coeff_eq_zero_of_lt_order h
  have hFG : ∀ p < a₀ + b₀, (F * G).toHahn.coeff p = 0 := fun p hp =>
    mul_toHahn_coeff_eq_zero_of_lt F G hF hG hp
  have hGH : ∀ q < b₀ + c₀, (G * H).toHahn.coeff q = 0 := fun q hq =>
    mul_toHahn_coeff_eq_zero_of_lt G H hG hH hq
  let M : ℕ := (d - a₀ - b₀ - c₀).toNat
  let Amax : ℤ := d - b₀ - c₀
  let Bmax : ℤ := d - a₀ - c₀
  have hLHS :
      ((F * G) * H).toHahn.coeff d =
        ∑ a ∈ Finset.Icc a₀ Amax, ∑ b ∈ Finset.Icc b₀ Bmax,
          ∑ N ∈ Finset.range (M + 1), ∑ p ∈ Finset.range (N + 1),
            symMulDrop D (N - p) (symMulDrop D p (F.toHahn.coeff a) (G.toHahn.coeff b))
              (H.toHahn.coeff (d - a - b - N)) := by
    rw [mul_toHahn_coeff_box (F * G) H d (a₀ + b₀) c₀ (d - c₀) M hFG hH (by omega) le_rfl]
    have hexp : ∀ q ∈ Finset.range (M + 1),
        ∑ r ∈ Finset.Icc (a₀ + b₀) (d - c₀),
          symMulDrop D q ((F * G).toHahn.coeff r) (H.toHahn.coeff (d - r - q)) =
        ∑ p ∈ Finset.range (M + 1), ∑ a ∈ Finset.Icc a₀ Amax, ∑ b ∈ Finset.Icc b₀ Bmax,
          symMulDrop D q (symMulDrop D p (F.toHahn.coeff a) (G.toHahn.coeff b))
            (H.toHahn.coeff (d - a - b - p - q)) := by
      intro q _
      have hinner : ∀ r ∈ Finset.Icc (a₀ + b₀) (d - c₀),
          symMulDrop D q ((F * G).toHahn.coeff r) (H.toHahn.coeff (d - r - q)) =
          ∑ p ∈ Finset.range (M + 1), ∑ a ∈ Finset.Icc a₀ Amax,
            symMulDrop D q (symMulDrop D p (F.toHahn.coeff a) (G.toHahn.coeff (r - a - p)))
              (H.toHahn.coeff (d - r - q)) := by
        intro r hr
        obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
        rw [mul_toHahn_coeff_box F G r a₀ b₀ Amax M hF hG (by omega) (by omega)]
        change symMulDropBilin D q _ _ = _
        simp only [map_sum, LinearMap.sum_apply]
        rfl
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a ha => ?_
      obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp ha
      refine Finset.sum_bij_ne_zero (fun r _ _ => r - a - p) ?_ ?_ ?_ ?_
      · intro r hr hne
        obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
        refine Finset.mem_Icc.mpr ⟨?_, by omega⟩
        by_contra hlt
        exact hne (by simp [hG (r - a - p) (not_le.mp hlt)])
      · intro r₁ _ _ r₂ _ _ heq; omega
      · intro b hb hne
        obtain ⟨hb1, hb2⟩ := Finset.mem_Icc.mp hb
        have hmem : a + b + p ∈ Finset.Icc (a₀ + b₀) (d - c₀) := by
          refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
          by_contra hgt
          exact hne (by simp [hH (d - a - b - p - q) (by omega)])
        refine ⟨a + b + p, hmem, ?_, by omega⟩
        intro hz; apply hne
        have heq1 : a + b + (p : ℤ) - a - p = b := by omega
        have heq2 : d - (a + b + (p : ℤ)) - q = d - a - b - p - q := by omega
        simpa [heq1, heq2] using hz
      · intro r _ _
        have heq : d - a - (r - a - (p : ℤ)) - p - q = d - r - q := by omega
        rw [heq]
    rw [Finset.sum_congr rfl hexp]
    have hreord :
        ∑ q ∈ Finset.range (M + 1), ∑ p ∈ Finset.range (M + 1),
          ∑ a ∈ Finset.Icc a₀ Amax, ∑ b ∈ Finset.Icc b₀ Bmax,
            symMulDrop D q (symMulDrop D p (F.toHahn.coeff a) (G.toHahn.coeff b))
              (H.toHahn.coeff (d - a - b - p - q)) =
        ∑ a ∈ Finset.Icc a₀ Amax, ∑ b ∈ Finset.Icc b₀ Bmax,
          ∑ p ∈ Finset.range (M + 1), ∑ q ∈ Finset.range (M + 1),
            symMulDrop D q (symMulDrop D p (F.toHahn.coeff a) (G.toHahn.coeff b))
              (H.toHahn.coeff (d - a - b - p - q)) := by
      rw [Finset.sum_comm]
      calc _
          = ∑ p ∈ Finset.range (M + 1), ∑ a ∈ Finset.Icc a₀ Amax,
              ∑ q ∈ Finset.range (M + 1), ∑ b ∈ Finset.Icc b₀ Bmax,
                symMulDrop D q (symMulDrop D p (F.toHahn.coeff a) (G.toHahn.coeff b))
                  (H.toHahn.coeff (d - a - b - p - q)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a ∈ Finset.Icc a₀ Amax, ∑ p ∈ Finset.range (M + 1),
              ∑ q ∈ Finset.range (M + 1), ∑ b ∈ Finset.Icc b₀ Bmax,
                symMulDrop D q (symMulDrop D p (F.toHahn.coeff a) (G.toHahn.coeff b))
                  (H.toHahn.coeff (d - a - b - p - q)) := Finset.sum_comm
        _ = ∑ a ∈ Finset.Icc a₀ Amax, ∑ p ∈ Finset.range (M + 1),
              ∑ b ∈ Finset.Icc b₀ Bmax, ∑ q ∈ Finset.range (M + 1),
                symMulDrop D q (symMulDrop D p (F.toHahn.coeff a) (G.toHahn.coeff b))
                  (H.toHahn.coeff (d - a - b - p - q)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hreord]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    obtain ⟨ha1, _⟩ := Finset.mem_Icc.mp ha
    obtain ⟨hb1, _⟩ := Finset.mem_Icc.mp hb
    let P₂ : Finset (Σ _ : ℕ, ℕ) := (Finset.range (M + 1)).sigma fun N => Finset.range (N + 1)
    have hP₂ :
        ∑ N ∈ Finset.range (M + 1), ∑ p ∈ Finset.range (N + 1),
          symMulDrop D (N - p) (symMulDrop D p (F.toHahn.coeff a) (G.toHahn.coeff b))
            (H.toHahn.coeff (d - a - b - N)) =
        ∑ Np ∈ P₂,
          symMulDrop D (Np.1 - Np.2) (symMulDrop D Np.2 (F.toHahn.coeff a) (G.toHahn.coeff b))
            (H.toHahn.coeff (d - a - b - Np.1)) := by
      dsimp only [P₂]; rw [Finset.sum_sigma]
    rw [← Finset.sum_product', hP₂]
    refine Finset.sum_bij_ne_zero (fun pq _ _ => ⟨pq.1 + pq.2, pq.1⟩) ?_ ?_ ?_ ?_
    · intro pq hpq hne
      rcases pq with ⟨p, q⟩
      simp only [P₂, Finset.mem_sigma, Finset.mem_product, Finset.mem_range] at hpq ⊢
      have hle : p + q ≤ M := by
        by_contra hgt
        exact hne (by simp [hH (d - a - b - p - q) (by omega)])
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
        have heq : d - a - b - (p : ℤ) - ((N - p : ℕ) : ℤ) = d - a - b - N := by omega
        simpa [heq] using hz
      · simp only [Sigma.mk.inj_iff, heq_eq_eq]; exact ⟨by omega, trivial⟩
    · intro pq _ _
      rcases pq with ⟨p, q⟩
      dsimp only
      have h1 : p + q - p = q := by omega
      have h2 : d - a - b - ((p + q : ℕ) : ℤ) = d - a - b - p - q := by omega
      rw [h1, h2]
  have hRHS :
      (F * (G * H)).toHahn.coeff d =
        ∑ a ∈ Finset.Icc a₀ Amax, ∑ b ∈ Finset.Icc b₀ Bmax,
          ∑ N ∈ Finset.range (M + 1), ∑ p ∈ Finset.range (N + 1),
            symMulDrop D p (F.toHahn.coeff a)
              (symMulDrop D (N - p) (G.toHahn.coeff b) (H.toHahn.coeff (d - a - b - N))) := by
    rw [mul_toHahn_coeff_box F (G * H) d a₀ (b₀ + c₀) Amax M hF hGH (by omega) (by omega),
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp ha
    have hexp : ∀ p ∈ Finset.range (M + 1),
        symMulDrop D p (F.toHahn.coeff a) ((G * H).toHahn.coeff (d - a - p)) =
        ∑ b ∈ Finset.Icc b₀ Bmax, ∑ q ∈ Finset.range (M + 1),
          symMulDrop D p (F.toHahn.coeff a)
            (symMulDrop D q (G.toHahn.coeff b) (H.toHahn.coeff (d - a - b - p - q))) := by
      intro p _
      rw [mul_toHahn_coeff_box G H (d - a - p) b₀ c₀ Bmax M hG hH (by omega) (by omega),
        Finset.sum_comm]
      change symMulDropBilin D p (F.toHahn.coeff a) _ = _
      simp only [map_sum]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun q _ => ?_
      have heq : d - a - (p : ℤ) - b - q = d - a - b - p - q := by omega
      simp only [symMulDropBilin, LinearMap.mk₂_apply, heq]
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b hb => ?_
    obtain ⟨hb1, _⟩ := Finset.mem_Icc.mp hb
    let P₂ : Finset (Σ _ : ℕ, ℕ) := (Finset.range (M + 1)).sigma fun N => Finset.range (N + 1)
    have hP₂ :
        ∑ N ∈ Finset.range (M + 1), ∑ p ∈ Finset.range (N + 1),
          symMulDrop D p (F.toHahn.coeff a)
            (symMulDrop D (N - p) (G.toHahn.coeff b) (H.toHahn.coeff (d - a - b - N))) =
        ∑ Np ∈ P₂,
          symMulDrop D Np.2 (F.toHahn.coeff a)
            (symMulDrop D (Np.1 - Np.2) (G.toHahn.coeff b) (H.toHahn.coeff (d - a - b - Np.1))) := by
      dsimp only [P₂]; rw [Finset.sum_sigma]
    rw [← Finset.sum_product', hP₂]
    refine Finset.sum_bij_ne_zero (fun pq _ _ => ⟨pq.1 + pq.2, pq.1⟩) ?_ ?_ ?_ ?_
    · intro pq hpq hne
      rcases pq with ⟨p, q⟩
      simp only [P₂, Finset.mem_sigma, Finset.mem_product, Finset.mem_range] at hpq ⊢
      have hle : p + q ≤ M := by
        by_contra hgt
        exact hne (by simp [hH (d - a - b - p - q) (by omega)])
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
        have heq : d - a - b - (p : ℤ) - ((N - p : ℕ) : ℤ) = d - a - b - N := by omega
        simpa [heq] using hz
      · simp only [Sigma.mk.inj_iff, heq_eq_eq]; exact ⟨by omega, trivial⟩
    · intro pq _ _
      rcases pq with ⟨p, q⟩
      dsimp only
      have h1 : p + q - p = q := by omega
      have h2 : d - a - b - ((p + q : ℕ) : ℤ) = d - a - b - p - q := by omega
      rw [h1, h2]
  rw [hLHS, hRHS]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun N _ =>
      symMulDrop_assoc D N (F.toHahn.coeff a) (G.toHahn.coeff b) (H.toHahn.coeff (d - a - b - N))

/-- The formal pseudodifferential operators form a ring with the composition of operators as product and with the unit
`1`. The coefficients belong to an associative algebra `R` over a commutative `ℚ`-algebra, with a family of
commuting derivations. The algebra `R` need not be commutative. -/
instance instRingPsiDS : Ring (PsiDS D) where
  left_distrib := mul_add_psids
  right_distrib := add_mul_psids
  zero_mul := zero_mul_psids
  mul_zero := mul_zero_psids
  mul_assoc := mul_assoc_psids
  one_mul := one_mul_psids
  mul_one := mul_one_psids

/-- The map that sends `r ∈ R` to the multiplication by `r`, as a homomorphism of rings from `R` to the algebra of
operators. -/
def ofCoeffRingHom : R →+* PsiDS D where
  toFun := ofCoeff
  map_one' := rfl
  map_zero' := ofCoeff_zero
  map_add' := ofCoeff_add
  map_mul' r s := by
    refine ext_coeff fun c => ?_
    have hr : ∀ a < 0, (ofCoeff (D := D) r).toHahn.coeff a = 0 := fun a ha => by
      simp [ofCoeff, HahnSeries.coeff_single_of_ne (by omega : a ≠ 0)]
    have hs : ∀ b < 0, (ofCoeff (D := D) s).toHahn.coeff b = 0 := fun b hb => by
      simp [ofCoeff, HahnSeries.coeff_single_of_ne (by omega : b ≠ 0)]
    rw [mul_toHahn_coeff_box _ _ c 0 0 (max 0 c) (max 0 c).toNat hr hs (by omega) (by omega)]
    by_cases hc : c = 0
    · subst hc
      rw [Finset.sum_eq_single 0]
      · rw [Finset.sum_eq_single 0]
        · simp [ofCoeff, symMulDrop_zero, AddMonoidAlgebra.single_mul_single]
        · intro a _ ha0; simp [ofCoeff, HahnSeries.coeff_single_of_ne ha0]
        · intro h0; exfalso; exact h0 (Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩)
      · intro m _ hm0
        refine Finset.sum_eq_zero fun a _ => ?_
        by_cases ha0 : a = 0
        · subst ha0
          have hne : -(m : ℤ) ≠ 0 := by omega
          simp [ofCoeff, HahnSeries.coeff_single_of_ne hne]
        · simp [ofCoeff, HahnSeries.coeff_single_of_ne ha0]
      · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos _))
    · simp only [ofCoeff, toHahn_singleMon, totalDegZ_zero, neg_zero, HahnSeries.coeff_single_of_ne hc]
      symm
      refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun a _ => ?_
      by_cases ha0 : a = 0
      · subst ha0
        by_cases hm0 : m = 0
        · subst hm0
          simp [HahnSeries.coeff_single_of_ne hc]
        · rw [HahnSeries.coeff_single_same]
          unfold symMulDrop
          refine Finset.sum_eq_zero fun γ hγ => ?_
          have hγne : γ ≠ 0 := fun h0 => by
            have := mem_multiIdxOfSum.mp hγ; rw [h0, natWeight_zero] at this; exact hm0 this.symm
          unfold symPair
          rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
          refine Finset.sum_eq_zero fun β _ => ?_
          dsimp only
          have h0 : multiGenChoose (𝕜 := 𝕜) 0 γ = 0 := by
            unfold multiGenChoose
            have hz : (fun i : Fin n => (((0 : Fin n → ℤ) i : ℤ) : 𝕜)) = 0 := by funext i; simp
            rw [hz]; exact multiGenChooseVec_zero_left_eq_zero hγne
          rw [h0, zero_smul]
      · simp [HahnSeries.coeff_single_of_ne ha0]

/-- The ring of formal pseudodifferential operators is an algebra over the commutative `ℚ`-algebra `𝕜`. An element
`c ∈ 𝕜` stands for the operator of multiplication by `c·1 ∈ R`, which commutes with all operators. -/
instance instAlgebraPsiDS : Algebra 𝕜 (PsiDS D) where
  algebraMap := ofCoeffRingHom.comp (algebraMap 𝕜 R)
  commutes' c F := by
    have hl : ofCoeff (D := D) (algebraMap 𝕜 R c) * F = c • F := by
      rw [Algebra.algebraMap_eq_smul_one, ofCoeff_smul, ofCoeff_one, smul_mul_psids, one_mul_psids]
    have hr : F * ofCoeff (D := D) (algebraMap 𝕜 R c) = c • F := by
      rw [Algebra.algebraMap_eq_smul_one, ofCoeff_smul, ofCoeff_one, mul_smul_psids, mul_one_psids]
    exact hl.trans hr.symm
  smul_def' c F := by
    change c • F = ofCoeff (D := D) (algebraMap 𝕜 R c) * F
    rw [Algebra.algebraMap_eq_smul_one, ofCoeff_smul, ofCoeff_one, smul_mul_psids, one_mul_psids]

/-- The map that sends `r ∈ R` to the multiplication by `r`, as a homomorphism of `𝕜`-algebras from `R` to the algebra
of operators. -/
def ofCoeffAlgHom : R →ₐ[𝕜] PsiDS D :=
  { ofCoeffRingHom with commutes' := fun _ => rfl }

@[simp] theorem ofCoeffAlgHom_apply (r : R) : ofCoeffAlgHom (D := D) r = ofCoeff r := rfl
@[simp] theorem ofCoeff_mul (r s : R) : ofCoeff (D := D) (r * s) = ofCoeff r * ofCoeff s :=
  ofCoeffAlgHom.map_mul r s

/-- Composition with `ξ^β` from the right multiplies every term of `F` by `ξ^β`. There are no other terms, because the
derivatives of `1` are zero. So the part of `F ξ^β` of order `m + |β|` is `F_m ξ^β`, where `F_m` is the part of `F`
of order `m`, and `|β|` is `β₁ + ⋯ + βₙ`. In the Hahn series, where the index `c` belongs to the order `-c`, the
index goes down by `|β|`. -/
theorem mul_xiPow_coeff (F : PsiDS D) (β : Fin n → ℤ) (c : ℤ) :
    (F * xiPow β).toHahn.coeff c =
      F.toHahn.coeff (c + totalDegZ β) * AddMonoidAlgebra.single β 1 := by
  let a₀ := min F.toHahn.order (c + totalDegZ β)
  let b₀ := -totalDegZ β
  have hF : ∀ a < a₀, F.toHahn.coeff a = 0 := fun a ha =>
    HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le ha (min_le_left _ _))
  have hxi : ∀ b < b₀, (xiPow (D := D) β).toHahn.coeff b = 0 := fun b hb => by
    simp [xiPow, HahnSeries.coeff_single_of_ne (by omega : b ≠ -totalDegZ β)]
  rw [mul_toHahn_coeff_box F (xiPow β) c a₀ b₀ (c - b₀) (c - a₀ - b₀).toNat hF hxi (by omega) le_rfl]
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single (c + totalDegZ β)]
    · have hsub : c - (c + totalDegZ β) - (0 : ℕ) = -totalDegZ β := by omega
      rw [hsub, xiPow, toHahn_singleMon, HahnSeries.coeff_single_same, symMulDrop_zero]
    · intro a _ hane
      have hne : c - a - (0 : ℕ) ≠ -totalDegZ β := by omega
      rw [xiPow, toHahn_singleMon, HahnSeries.coeff_single_of_ne hne, symMulDrop_zero_right]
    · intro hc; exfalso; apply hc
      refine Finset.mem_Icc.mpr ⟨min_le_right _ _, by dsimp only [b₀]; omega⟩
  · intro m _ hm0
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases hca : c - a - (m : ℤ) = -totalDegZ β
    · rw [hca, xiPow, toHahn_singleMon, HahnSeries.coeff_single_same]
      unfold symMulDrop
      refine Finset.sum_eq_zero fun γ hγ => ?_
      have hγne : γ ≠ 0 := fun h0 => by
        have := mem_multiIdxOfSum.mp hγ; rw [h0, natWeight_zero] at this; exact hm0 this.symm
      unfold symPair
      refine Finset.sum_eq_zero fun α _ => ?_
      dsimp only
      rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp), D.iterMulti_one_ring,
        ite_eq_right hγne, mul_zero, AddMonoidAlgebra.single_zero, smul_zero]
    · rw [xiPow, toHahn_singleMon, HahnSeries.coeff_single_of_ne hca, symMulDrop_zero_right]
  · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos _))

/-- Composition with `ξ^α` from the left, by the Leibniz rule: the part of `ξ^α F` of order `-c` is the sum of
`ξ^α ∘ₘ F_j` over `0 ≤ m ≤ Mmax`, with `j = m - c - |α|` and `|α| = α₁ + ⋯ + αₙ`. Here `F_j` is the part of `F` of
order `j`, and `∘ₘ` is the part of the composition of Laurent polynomials that lowers the degree by `m`
(`symMulDrop`). The number `Mmax` must be at least `c + |α| + d`, where `d` is the order of `F`, or `0` for `F = 0`.
The terms with larger `m` are zero. -/
theorem xiPow_mul_coeff (α : Fin n → ℤ) (F : PsiDS D) (c : ℤ) (Mmax : ℕ)
    (hM : c + totalDegZ α - F.toHahn.order ≤ Mmax) :
    (xiPow (D := D) α * F).toHahn.coeff c =
      ∑ m ∈ Finset.range (Mmax + 1),
        symMulDrop D m (AddMonoidAlgebra.single α 1) (F.toHahn.coeff (c + totalDegZ α - m)) := by
  let a₀ := -totalDegZ α
  let b₀ := F.toHahn.order
  have hxi : ∀ a < a₀, (xiPow (D := D) α).toHahn.coeff a = 0 := fun a ha => by
    simp [xiPow, HahnSeries.coeff_single_of_ne (by omega : a ≠ -totalDegZ α)]
  have hF : ∀ b < b₀, F.toHahn.coeff b = 0 := fun _ h => HahnSeries.coeff_eq_zero_of_lt_order h
  rw [mul_toHahn_coeff_box (xiPow α) F c a₀ b₀ (max a₀ (c - b₀)) Mmax hxi hF (by dsimp only [a₀]; omega)
    (le_max_right _ _)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_eq_single a₀]
  · have hsub : c - a₀ - (m : ℤ) = c + totalDegZ α - m := by dsimp only [a₀]; omega
    rw [hsub, xiPow, toHahn_singleMon, HahnSeries.coeff_single_same]
  · intro a _ hane
    rw [xiPow, toHahn_singleMon, HahnSeries.coeff_single_of_ne hane, symMulDrop_zero_left]
  · intro hmem; exfalso; exact hmem (Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩)

theorem ofCoeff_mul_xiPow (r : R) (α : Fin n → ℤ) :
    ofCoeff (D := D) r * xiPow α = singleMon α r := by
  refine ext_coeff fun c => ?_
  rw [mul_xiPow_coeff]
  by_cases hc : c = -totalDegZ α
  · subst hc
    simp [ofCoeff, AddMonoidAlgebra.single_mul_single]
  · have hne : c + totalDegZ α ≠ 0 := by omega
    simp [ofCoeff, HahnSeries.coeff_single_of_ne hne, HahnSeries.coeff_single_of_ne hc]

omit [Algebra ℚ 𝕜] in
@[simp]
theorem xiPow_zero : xiPow (D := D) 0 = 1 := rfl

/-- The composition of two monomials in the formal derivatives: `ξ^α ξ^β = ξ^(α+β)` for all `α, β ∈ ℤⁿ`. In particular
the `ξᵣ` commute with each other and are invertible. -/
theorem xiPow_mul_xiPow (α β : Fin n → ℤ) :
    xiPow (D := D) α * xiPow β = xiPow (α + β) := by
  refine ext_coeff fun c => ?_
  rw [mul_xiPow_coeff]
  by_cases hc : c = -totalDegZ (α + β)
  · subst hc
    have heq : -totalDegZ (α + β) + totalDegZ β = -totalDegZ α := by rw [totalDegZ_add]; omega
    rw [xiPow, xiPow, toHahn_singleMon, toHahn_singleMon, heq, HahnSeries.coeff_single_same,
      HahnSeries.coeff_single_same, AddMonoidAlgebra.single_mul_single, mul_one]
  · have hne : c + totalDegZ β ≠ -totalDegZ α := by rw [totalDegZ_add] at hc; omega
    rw [xiPow, xiPow, toHahn_singleMon, toHahn_singleMon, HahnSeries.coeff_single_of_ne hne,
      HahnSeries.coeff_single_of_ne hc, zero_mul]

theorem xi_commute (r s : Fin n) : Commute (xi (D := D) r) (xi s) := by
  rw [Commute, SemiconjBy, xi, xi, xiPow_mul_xiPow, xiPow_mul_xiPow, add_comm]

/-- The composition of the formal derivative `ξᵣ` with the multiplication by `f ∈ R` is `ξᵣ f = f ξᵣ + ∂ᵣ(f)`. Here `∂ᵣ`
is the derivation of the family `D` with the index `r`, and the elements `f` and `∂ᵣ(f)` of `R` stand for the
operators of multiplication by them. -/
theorem xi_mul_ofCoeff (r : Fin n) (f : R) :
    xi (D := D) r * ofCoeff f = ofCoeff f * xi r + ofCoeff (D.deriv r f) := by
  refine ext_coeff fun c => ?_
  have hord : 0 ≤ (ofCoeff (D := D) f).toHahn.order := by
    by_cases hf : f = 0
    · simp [hf]
    · have hne : AddMonoidAlgebra.single (0 : Fin n → ℤ) f ≠ 0 := by
        intro h0; exact hf (by simpa using congrArg (fun S : RawSymbol n R => S.coeff 0) h0)
      rw [ofCoeff, toHahn_singleMon, totalDegZ_zero, neg_zero, HahnSeries.order_single hne]
  let Mmax : ℕ := max 1 (c + 1).toNat
  rw [xi, xiPow_mul_coeff (Pi.single r 1) (ofCoeff f) c Mmax (by simp; omega)]
  have hsub : Finset.range 2 ⊆ Finset.range (Mmax + 1) := Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_zero, sub_zero, Nat.cast_one, totalDegZ_single, symMulDrop_zero,
      symMulDrop_one]
    rw [toHahn_add, HahnSeries.coeff_add, mul_xiPow_coeff]
    simp only [totalDegZ_single]
    congr 1
    · by_cases hc : c + 1 = 0
      · rw [hc, ofCoeff, toHahn_singleMon, totalDegZ_zero, neg_zero, HahnSeries.coeff_single_same,
          AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, one_mul, mul_one,
          add_zero, zero_add]
      · rw [ofCoeff, toHahn_singleMon, totalDegZ_zero, neg_zero, HahnSeries.coeff_single_of_ne hc,
          mul_zero, zero_mul]
    · rw [Finset.sum_eq_single r]
      · rw [RawSymbol.derivXiSym_single]
        simp only [Pi.single_eq_same, Int.cast_one, one_smul, sub_self]
        by_cases hc : c = 0
        · subst hc
          simp [ofCoeff, AddMonoidAlgebra.single_mul_single]
        · simp [ofCoeff, HahnSeries.coeff_single_of_ne hc]
      · intro s _ hsr
        rw [RawSymbol.derivXiSym_single, Pi.single_eq_of_ne hsr, Int.cast_zero, zero_smul, zero_mul]
      · intro h; exact absurd (Finset.mem_univ r) h
  · intro m _ hm
    have hm2 : 2 ≤ m := by rw [Finset.mem_range] at hm; omega
    unfold symMulDrop
    refine Finset.sum_eq_zero fun γ hγ => ?_
    have hw : natWeight γ = m := mem_multiIdxOfSum.mp hγ
    unfold symPair
    rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
    refine Finset.sum_eq_zero fun β _ => ?_
    dsimp only
    have hzero : multiGenChoose (𝕜 := 𝕜) (Pi.single r 1) γ = 0 := by
      by_cases hex : ∃ s : Fin n, s ≠ r ∧ γ s ≠ 0
      · obtain ⟨s, hsr, hgs⟩ := hex
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hgs
        unfold multiGenChoose multiGenChooseVec
        refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
        simp [Pi.single_eq_of_ne hsr, hk]
      · push Not at hex
        have hgr : γ r = m := by
          rw [← hw, natWeight, Finset.sum_eq_single r]
          · intro s _ hsr; exact hex s hsr
          · intro h; exact absurd (Finset.mem_univ r) h
        unfold multiGenChoose multiGenChooseVec
        refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
        simp only [Pi.single_eq_same, Int.cast_one]
        rw [show (1 : 𝕜) = ((1 : ℕ) : 𝕜) by simp, genChoose_natCast,
          Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    rw [hzero, zero_smul]

omit [Algebra ℚ 𝕜] in
@[simp] theorem prodDerivPow_zero : prodDerivPow (D := D) 0 = 1 := rfl
omit [Algebra ℚ 𝕜] in
@[simp] theorem prodDerivPow_one : prodDerivPow (D := D) 1 = prodDeriv := rfl

theorem prodDerivPow_add (a b : ℤ) : prodDerivPow (D := D) (a + b) = prodDerivPow a * prodDerivPow b := by
  rw [prodDerivPow, prodDerivPow, prodDerivPow, xiPow_mul_xiPow]
  congr 1

theorem prodDerivPow_nat (k : ℕ) : prodDerivPow (D := D) (k : ℤ) = prodDeriv ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one, prodDerivPow_add, ih, prodDerivPow_one]

theorem ordTot_mul_prodDerivPow_le (F : PsiDS D) (k : ℤ) {d : ℤ}
    (hF : ordTot F ≤ (d : WithBot ℤ)) :
    ordTot (F * prodDerivPow k) ≤ ((d + (n : ℤ) * k : ℤ) : WithBot ℤ) := by
  refine ordTot_le_of_toHahn_coeff_eq_zero fun c hc => ?_
  rw [prodDerivPow, mul_xiPow_coeff]
  have hdeg : totalDegZ (fun _ : Fin n => k) = (n : ℤ) * k := by
    simp [totalDegZ, Finset.sum_const, Fintype.card_fin]
  rw [hdeg, toHahn_coeff_eq_zero_of_ordTot_le hF (by omega), zero_mul]

/-! ### The leading part of a commutator -/

section PoissonBracket

variable {R' : Type*} [CommRing R'] [Algebra 𝕜 R'] {D' : CommDerivFamily 𝕜 n R'}

/-- Let the algebra of the coefficients be commutative, and let `F` and `G` be operators of orders at most `d₁` and
`d₂`. Then the order of the commutator `F G - G F` is at most `d₁ + d₂ - 1`. Its part of order `d₁ + d₂ - 1` is the
Poisson bracket (`RawSymbol.poissonBracket`) of the part of `F` of order `d₁` and the part of `G` of order `d₂`. -/
theorem comm_ordTot_and_coeff_subleading (F G : PsiDS D') {d₁ d₂ : ℤ}
    (hF : ordTot F ≤ (d₁ : WithBot ℤ)) (hG : ordTot G ≤ (d₂ : WithBot ℤ)) :
    ordTot (F * G - G * F) ≤ ((d₁ + d₂ - 1 : ℤ) : WithBot ℤ) ∧
    (F * G - G * F).toHahn.coeff (-(d₁ + d₂ - 1)) =
      RawSymbol.poissonBracket D' (F.toHahn.coeff (-d₁)) (G.toHahn.coeff (-d₂)) := by
  have hF0 : ∀ a < -d₁, F.toHahn.coeff a = 0 := fun _ h => toHahn_coeff_eq_zero_of_ordTot_le hF h
  have hG0 : ∀ b < -d₂, G.toHahn.coeff b = 0 := fun _ h => toHahn_coeff_eq_zero_of_ordTot_le hG h
  refine ⟨?_, ?_⟩
  · refine ordTot_le_of_toHahn_coeff_eq_zero fun c hc => ?_
    rw [toHahn_sub, HahnSeries.coeff_sub]
    by_cases hlt : c < -d₁ + -d₂
    · rw [mul_toHahn_coeff_eq_zero_of_lt F G hF0 hG0 hlt,
        mul_toHahn_coeff_eq_zero_of_lt G F hG0 hF0 (by omega), sub_self]
    · have hceq : c = -d₁ + -d₂ := by omega
      subst hceq
      rw [mul_toHahn_coeff_box F G (-d₁ + -d₂) (-d₁) (-d₂) (-d₁) 0 hF0 hG0 (by omega) (by omega),
        mul_toHahn_coeff_box G F (-d₁ + -d₂) (-d₂) (-d₁) (-d₂) 0 hG0 hF0 (by omega) (by omega)]
      simp only [zero_add, Finset.sum_range_one, Finset.Icc_self, Finset.sum_singleton, Nat.cast_zero,
        sub_zero, add_sub_cancel_left, show -d₁ + -d₂ - -d₂ = -d₁ by omega, symMulDrop_zero]
      rw [mul_comm, sub_self]
  · let c : ℤ := -(d₁ + d₂ - 1)
    rw [toHahn_sub, HahnSeries.coeff_sub,
      mul_toHahn_coeff_box F G c (-d₁) (-d₂) (-d₁ + 1) 1 hF0 hG0 (by dsimp only [c]; omega) (by dsimp only [c]; omega),
      mul_toHahn_coeff_box G F c (-d₂) (-d₁) (-d₂ + 1) 1 hG0 hF0 (by dsimp only [c]; omega) (by dsimp only [c]; omega)]
    rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
    have hIcc2 : ∀ x : ℤ, Finset.Icc x (x + 1) = {x, x + 1} := fun x => by
      ext y; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hIcc2 (-d₁), hIcc2 (-d₂), Finset.sum_pair (by omega : -d₁ ≠ -d₁ + 1),
      Finset.sum_pair (by omega : -d₁ ≠ -d₁ + 1), Finset.sum_pair (by omega : -d₂ ≠ -d₂ + 1),
      Finset.sum_pair (by omega : -d₂ ≠ -d₂ + 1)]
    have h1 : c - -d₁ - (0 : ℕ) = -d₂ + 1 := by dsimp only [c]; omega
    have h2 : c - (-d₁ + 1) - (0 : ℕ) = -d₂ := by dsimp only [c]; omega
    have h3 : c - -d₁ - (1 : ℕ) = -d₂ := by dsimp only [c]; omega
    have h4 : c - (-d₁ + 1) - (1 : ℕ) = -d₂ - 1 := by dsimp only [c]; omega
    have h5 : c - -d₂ - (0 : ℕ) = -d₁ + 1 := by dsimp only [c]; omega
    have h6 : c - (-d₂ + 1) - (0 : ℕ) = -d₁ := by dsimp only [c]; omega
    have h7 : c - -d₂ - (1 : ℕ) = -d₁ := by dsimp only [c]; omega
    have h8 : c - (-d₂ + 1) - (1 : ℕ) = -d₁ - 1 := by dsimp only [c]; omega
    rw [h1, h2, h3, h4, h5, h6, h7, h8, hG0 (-d₂ - 1) (by omega), hF0 (-d₁ - 1) (by omega)]
    simp only [symMulDrop_zero_right, add_zero, symMulDrop_zero, symMulDrop_one]
    have hcancel :
        (F.toHahn.coeff (-d₁) * G.toHahn.coeff (-d₂ + 1) +
            F.toHahn.coeff (-d₁ + 1) * G.toHahn.coeff (-d₂)) -
        (G.toHahn.coeff (-d₂) * F.toHahn.coeff (-d₁ + 1) +
            G.toHahn.coeff (-d₂ + 1) * F.toHahn.coeff (-d₁)) = 0 := by ring
    calc (F.toHahn.coeff (-d₁) * G.toHahn.coeff (-d₂ + 1) +
            F.toHahn.coeff (-d₁ + 1) * G.toHahn.coeff (-d₂) +
            ∑ r : Fin n, RawSymbol.derivXiSym (𝕜 := 𝕜) r (F.toHahn.coeff (-d₁)) *
              RawSymbol.derivZSym D' r (G.toHahn.coeff (-d₂))) -
          (G.toHahn.coeff (-d₂) * F.toHahn.coeff (-d₁ + 1) +
            G.toHahn.coeff (-d₂ + 1) * F.toHahn.coeff (-d₁) +
            ∑ r : Fin n, RawSymbol.derivXiSym (𝕜 := 𝕜) r (G.toHahn.coeff (-d₂)) *
              RawSymbol.derivZSym D' r (F.toHahn.coeff (-d₁)))
        = ((F.toHahn.coeff (-d₁) * G.toHahn.coeff (-d₂ + 1) +
              F.toHahn.coeff (-d₁ + 1) * G.toHahn.coeff (-d₂)) -
            (G.toHahn.coeff (-d₂) * F.toHahn.coeff (-d₁ + 1) +
              G.toHahn.coeff (-d₂ + 1) * F.toHahn.coeff (-d₁))) +
          ((∑ r : Fin n, RawSymbol.derivXiSym (𝕜 := 𝕜) r (F.toHahn.coeff (-d₁)) *
              RawSymbol.derivZSym D' r (G.toHahn.coeff (-d₂))) -
            (∑ r : Fin n, RawSymbol.derivXiSym (𝕜 := 𝕜) r (G.toHahn.coeff (-d₂)) *
              RawSymbol.derivZSym D' r (F.toHahn.coeff (-d₁)))) := by abel
      _ = ∑ r : Fin n, (RawSymbol.derivXiSym (𝕜 := 𝕜) r (F.toHahn.coeff (-d₁)) *
              RawSymbol.derivZSym D' r (G.toHahn.coeff (-d₂)) -
            RawSymbol.derivXiSym (𝕜 := 𝕜) r (G.toHahn.coeff (-d₂)) *
              RawSymbol.derivZSym D' r (F.toHahn.coeff (-d₁))) := by
          rw [hcancel, zero_add, ← Finset.sum_sub_distrib]
      _ = RawSymbol.poissonBracket D' (F.toHahn.coeff (-d₁)) (G.toHahn.coeff (-d₂)) :=
          (RawSymbol.poissonBracket_eq_comm D' _ _).symm

/-- Let the algebra of the coefficients be commutative, and let `F` and `G` be non-zero operators of the orders `d₁` and
`d₂`. The part of order `d₁ + d₂ - 1` of the commutator `F G - G F` is the Poisson bracket
(`RawSymbol.poissonBracket`) of the leading symbols of `F` and `G`. If the bracket is zero, the order of the
commutator is smaller. -/
theorem leadingSymbol_comm {F G : PsiDS D'} (hF : F ≠ 0) (hG : G ≠ 0) :
    (F * G - G * F).coeffOrd ((-F.toHahn.order) + (-G.toHahn.order) - 1) =
      RawSymbol.poissonBracket D' (leadingSymbol F) (leadingSymbol G) := by
  have h1 : ordTot F ≤ ((-F.toHahn.order : ℤ) : WithBot ℤ) := by rw [ordTot_of_ne_zero hF]
  have h2 : ordTot G ≤ ((-G.toHahn.order : ℤ) : WithBot ℤ) := by rw [ordTot_of_ne_zero hG]
  have h := (comm_ordTot_and_coeff_subleading F G h1 h2).2
  simpa [coeffOrd, leadingSymbol, HahnSeries.leadingCoeff_eq] using h

end PoissonBracket

end Multiplication

end VertexAlgebraTools.PsiDS
