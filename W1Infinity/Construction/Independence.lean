module

public import W1Infinity.Construction.Symbols
public import W1Infinity.Construction.JetIndependence
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# PBW independence over the rationals
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Fock

open scoped TensorProduct
open W1Infinity.Algebra W1Infinity.VOA

section PBWLinearIndepAndGram

/-- Embed `Fin L × ℕ` into `ℕ × ℕ` via `(s, r) ↦ (s.val, r)`. -/
def finNatEmbed (L : ℕ) : Fin L × ℕ → ℕ × ℕ := fun p => (p.1.1, p.2)

theorem finNatEmbed_injective (L : ℕ) : Function.Injective (finNatEmbed L) := by
  rintro ⟨s₁, r₁⟩ ⟨s₂, r₂⟩ h
  exact Prod.ext (Fin.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2

/-- Pull back a filtered PBW monomial `m` (`inFilt L m`) to `(Fin L × ℕ) →₀ ℕ`. -/
def wMonToFin (L : ℕ) (m : WMonomial) : (Fin L × ℕ) →₀ ℕ :=
  Finsupp.comapDomain (finNatEmbed L) m (finNatEmbed_injective L).injOn

theorem wMonToFin_injective_on_filt (L : ℕ) {m₁ m₂ : WMonomial}
    (h₁ : inFilt L m₁) (h₂ : inFilt L m₂) (heq : wMonToFin L m₁ = wMonToFin L m₂) :
    m₁ = m₂ := by
  ext ⟨s, r⟩
  by_cases hs : s < L
  · have hv := congrArg (fun f : (Fin L × ℕ) →₀ ℕ => f (⟨s, hs⟩, r)) heq
    simpa [wMonToFin, finNatEmbed] using hv
  · have h1 : (s, r) ∉ m₁.support := fun hp => hs (h₁ (s, r) hp)
    have h2 : (s, r) ∉ m₂.support := fun hp => hs (h₂ (s, r) hp)
    rw [Finsupp.notMem_support_iff.mp h1, Finsupp.notMem_support_iff.mp h2]

theorem jetEsymmHom_monomial_wMonToFin (L : ℕ) {m : WMonomial} (hm : inFilt L m) :
    jetEsymmHom L (MvPolynomial.monomial (wMonToFin L m) (1 : ℚ)) =
      classicalPBW (𝕜 := ℚ) L m := by
  rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, map_one,
    one_mul, Finsupp.prod, map_prod, classicalPBW, Finsupp.prod]
  refine Finset.prod_nbij (finNatEmbed L) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finsupp.mem_support_iff] at hp ⊢
    simpa [wMonToFin, finNatEmbed] using hp
  · intro a _ b _ hab; exact finNatEmbed_injective L hab
  · intro p hp
    have hs : p.1 < L := hm p (Finset.mem_coe.mp hp)
    refine ⟨(⟨p.1, hs⟩, p.2), ?_, rfl⟩
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hp ⊢
    simpa [wMonToFin, finNatEmbed] using hp
  · intro ⟨s, r⟩ _
    simp [jetEsymmHom, wMonToFin, finNatEmbed]

/-- **Linear Independence of Classical PBW Monomials** `{ classicalPBW L m | inFilt L m }` over `ℚ`. -/
theorem classicalPBW_linearIndependent (L : ℕ) :
    LinearIndependent ℚ (fun m : { m : WMonomial // inFilt L m } =>
      classicalPBW (𝕜 := ℚ) L m.1) := by
  rw [linearIndependent_iff']
  intro s g hsum m hm
  have hQ : jetEsymmHom L (∑ x ∈ s, MvPolynomial.monomial (wMonToFin L x.1) (g x)) = 0 := by
    rw [map_sum]
    have hterm : ∀ x ∈ s,
        jetEsymmHom L (MvPolynomial.monomial (wMonToFin L x.1) (g x)) =
          g x • classicalPBW (𝕜 := ℚ) L x.1 := by
      intro x _
      rw [show MvPolynomial.monomial (wMonToFin L x.1) (g x) =
            g x • MvPolynomial.monomial (wMonToFin L x.1) (1 : ℚ) by
          rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one],
        map_smul, jetEsymmHom_monomial_wMonToFin L x.2]
    rw [Finset.sum_congr rfl hterm]
    exact hsum
  have hpoly0 : ∑ x ∈ s, MvPolynomial.monomial (wMonToFin L x.1) (g x) = 0 :=
    jet_esymm_algIndep L (by simpa using hQ)
  have hc := congrArg (fun p : MvPolynomial (Fin L × ℕ) ℚ => p.coeff (wMonToFin L m.1)) hpoly0
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single m] at hc
  · simpa [MvPolynomial.coeff_monomial] using hc
  · intro x _ hxm
    rw [MvPolynomial.coeff_monomial, ite_eq_right]
    intro heq
    exact hxm (Subtype.ext (wMonToFin_injective_on_filt L x.2 m.2 heq))
  · intro hnot; exact absurd hm hnot

/-- The filtered Miura PBW monomials are linearly independent for every rational
parameter `α` and every rank `L`. -/
theorem evalMiuraPBW_linearIndependent (α : ℚ) (L : ℕ) :
    LinearIndependent ℚ (fun m : { m : WMonomial // inFilt L m } =>
      evalMiuraPBW α L m.1) := by
  rw [linearIndependent_iff']
  intro s g hsum
  by_contra hne
  push Not at hne
  let s' := s.filter (fun x => g x ≠ 0)
  have hs'_ne : s'.Nonempty := by
    rcases hne with ⟨x, hx, hgx⟩
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, hgx⟩⟩
  let D := s'.sup (fun x => wMonPolyDeg x.1)
  have hsum_val : (∑ x ∈ s', g x • (evalMiuraPBW α L x.1).val) = 0 := by
    have hsub : ∑ x ∈ s', g x • evalMiuraPBW α L x.1 = ∑ x ∈ s, g x • evalMiuraPBW α L x.1 := by
      refine Finset.sum_subset (Finset.filter_subset _ s) fun x hx hnot => ?_
      have h0 : g x = 0 := by
        by_contra h
        exact hnot (Finset.mem_filter.mpr ⟨hx, h⟩)
      rw [h0, zero_smul]
    have hval := congrArg MultiHeisenbergVOA.val (hsub.trans hsum)
    have hmap : (∑ x ∈ s', g x • evalMiuraPBW α L x.1).val =
        ∑ x ∈ s', g x • (evalMiuraPBW α L x.1).val := by
      change MultiHeisenbergVOA.toPolyEquiv (L := L) (κ := α + 1)
        (∑ x ∈ s', g x • evalMiuraPBW α L x.1) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun x _ => rfl
    rw [MultiHeisenbergVOA.zero_val, hmap] at hval
    exact hval
  have hhomog := congrArg (homogPart D) hsum_val
  rw [homogPart_sum, show homogPart D (0 : MvPolynomial (Fin L × ℕ) ℚ) = 0 by
      ext μ; simp [coeff_homogPart]] at hhomog
  let sTop := s'.filter (fun x => wMonPolyDeg x.1 = D)
  have htop_sum : ∑ x ∈ sTop, g x • classicalPBW (𝕜 := ℚ) L x.1 = 0 := by
    rw [← hhomog]
    symm
    rw [← Finset.sum_filter_add_sum_filter_not s' (fun x => wMonPolyDeg x.1 = D)]
    have hlt0 : ∑ x ∈ s'.filter (fun x => wMonPolyDeg x.1 ≠ D),
        homogPart D (g x • (evalMiuraPBW α L x.1).val) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx' := Finset.mem_filter.mp hx
      have hle : wMonPolyDeg x.1 ≤ D := Finset.le_sup (f := fun y => wMonPolyDeg y.1) hx'.1
      have hlt : wMonPolyDeg x.1 < D := lt_of_le_of_ne hle hx'.2
      rw [homogPart_smul, homogPart_eq_zero_of_lt hlt (evalMiuraPBW_top_deg α L x.1).1, smul_zero]
    rw [hlt0, add_zero]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hdeg := (Finset.mem_filter.mp hx).2
    rw [homogPart_smul, ← hdeg, (evalMiuraPBW_top_deg α L x.1).2.2]
  obtain ⟨xmax, hxmax_mem, hxmax_deg⟩ := Finset.exists_mem_eq_sup s' hs'_ne (fun x => wMonPolyDeg x.1)
  have hxtop : xmax ∈ sTop := Finset.mem_filter.mpr ⟨hxmax_mem, hxmax_deg.symm⟩
  have hgx0 : g xmax = 0 :=
    (linearIndependent_iff'.mp (classicalPBW_linearIndependent L) sTop g htop_sum) xmax hxtop
  exact (Finset.mem_filter.mp hxmax_mem).2 hgx0

end PBWLinearIndepAndGram

end W1Infinity.Fock
