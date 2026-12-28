module

public import W1Infinity.Operators.Derivations
public import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Homogeneous Laurent symbols and the Poisson bracket
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Algebra

/-- Laurent polynomials in `\xi_1, ..., \xi_n` with coefficients in an associative ring `R`,
representing multivariable pseudodifferential symbols. -/
abbrev RawSymbol (n : ℕ) (R : Type*) [Semiring R] :=
  AddMonoidAlgebra R (Fin n → ℤ)

namespace RawSymbol

section Basic

variable {n : ℕ} {R : Type*} [Ring R]

/-- Decomposition of any `RawSymbol n R` as the finite sum of its single monomials. -/
theorem sum_single (S : RawSymbol n R) :
    ∑ α ∈ S.coeff.support, AddMonoidAlgebra.single α (S.coeff α) = S := by
  apply AddMonoidAlgebra.coeff_injective
  rw [AddMonoidAlgebra.coeff_sum]
  simp only [AddMonoidAlgebra.coeff_single]
  exact Finsupp.sum_single S.coeff

theorem coeff_sum_apply {ι : Type*} (s : Finset ι) (f : ι → RawSymbol n R) (α : Fin n → ℤ) :
    (∑ i ∈ s, f i).coeff α = ∑ i ∈ s, (f i).coeff α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, ih]

theorem single_smul {𝕜 : Type*} [CommRing 𝕜] [Algebra 𝕜 R] (c : 𝕜) (α : Fin n → ℤ) (a : R) :
    AddMonoidAlgebra.single α (c • a) = c • AddMonoidAlgebra.single α a :=
  (AddMonoidAlgebra.smul_single c α a).symm

theorem single_sum {ι : Type*} (s : Finset ι) (α : Fin n → ℤ) (f : ι → R) :
    AddMonoidAlgebra.single α (∑ i ∈ s, f i) = ∑ i ∈ s, AddMonoidAlgebra.single α (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => rw [Finset.sum_insert hat, Finset.sum_insert hat, AddMonoidAlgebra.single_add, ih]

theorem single_nsmul (k : ℕ) (α : Fin n → ℤ) (a : R) :
    AddMonoidAlgebra.single α (k • a) = k • AddMonoidAlgebra.single α a := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, succ_nsmul, AddMonoidAlgebra.single_add, ih]

/-- Homogeneity of a `RawSymbol n R` of exact total `\xi`-degree `d : ℤ`. -/
def IsHomog (d : ℤ) (S : RawSymbol n R) : Prop :=
  ∀ α : Fin n → ℤ, totalDegZ α ≠ d → S.coeff α = 0

theorem isHomog_zero (d : ℤ) : IsHomog d (0 : RawSymbol n R) := fun _ _ => rfl

theorem isHomog_single {d : ℤ} {α : Fin n → ℤ} (h : totalDegZ α = d) (r : R) :
    IsHomog d (AddMonoidAlgebra.single α r) := by
  intro β hβ
  have hne : β ≠ α := fun heq => hβ (heq ▸ h)
  rw [AddMonoidAlgebra.coeff_single]
  exact Finsupp.single_eq_of_ne hne

theorem IsHomog.add {d : ℤ} {S T : RawSymbol n R} (hS : IsHomog d S) (hT : IsHomog d T) :
    IsHomog d (S + T) := fun α hα => by
  simp [hS α hα, hT α hα]

theorem IsHomog.neg {d : ℤ} {S : RawSymbol n R} (hS : IsHomog d S) :
    IsHomog d (-S) := fun α hα => by
  simp [hS α hα]

theorem IsHomog.sub {d : ℤ} {S T : RawSymbol n R} (hS : IsHomog d S) (hT : IsHomog d T) :
    IsHomog d (S - T) := by
  rw [sub_eq_add_neg]; exact hS.add hT.neg

theorem IsHomog.smul {𝕜 : Type*} [CommRing 𝕜] [Algebra 𝕜 R] {d : ℤ} (c : 𝕜)
    {S : RawSymbol n R} (hS : IsHomog d S) : IsHomog d (c • S) := fun α hα => by
  simp [hS α hα]

theorem IsHomog.nsmul {d : ℤ} (m : ℕ) {S : RawSymbol n R} (hS : IsHomog d S) :
    IsHomog d (m • S) := by
  induction m with
  | zero => simpa using isHomog_zero d
  | succ m ih => rw [succ_nsmul]; exact ih.add hS

theorem IsHomog.zsmul {d : ℤ} (m : ℤ) {S : RawSymbol n R} (hS : IsHomog d S) :
    IsHomog d (m • S) := by
  cases m with
  | ofNat k => simpa using hS.nsmul k
  | negSucc k => rw [negSucc_zsmul]; exact (hS.nsmul (k + 1)).neg

theorem IsHomog.sum {ι : Type*} {d : ℤ} {s : Finset ι} {F : ι → RawSymbol n R}
    (h : ∀ i ∈ s, IsHomog d (F i)) : IsHomog d (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHomog_zero d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem IsHomog.mul {d₁ d₂ : ℤ} {S T : RawSymbol n R}
    (hS : IsHomog d₁ S) (hT : IsHomog d₂ T) : IsHomog (d₁ + d₂) (S * T) := by
  rw [AddMonoidAlgebra.mul_def]
  rw [Finsupp.sum]
  refine IsHomog.sum fun α hα => ?_
  have hαd : totalDegZ α = d₁ := by
    by_contra hne; exact Finsupp.mem_support_iff.mp hα (hS α hne)
  rw [Finsupp.sum]
  refine IsHomog.sum fun β hβ => ?_
  have hβd : totalDegZ β = d₂ := by
    by_contra hne; exact Finsupp.mem_support_iff.mp hβ (hT β hne)
  exact isHomog_single (by rw [totalDegZ_add, hαd, hβd]) _

/-- The `r`-th momentum symbol `\xi_r \in \mathrm{RawSymbol}\,n\,R`. -/
def xiSym (r : Fin n) : RawSymbol n R :=
  AddMonoidAlgebra.single (Pi.single r 1) 1

theorem isHomog_xiSym (r : Fin n) : IsHomog 1 (xiSym (n := n) (R := R) r) :=
  isHomog_single (by simp) 1

/-- Left multiplication by `single β 1` shifts every monomial exponent by `β`. -/
theorem single_one_mul_apply (β : Fin n → ℤ) (g : RawSymbol n R) (α : Fin n → ℤ) :
    (AddMonoidAlgebra.single β (1 : R) * g).coeff α = g.coeff (α - β) := by
  rw [AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (α - β) (fun γ _ => by
    constructor
    · intro h; have := congrArg (· - β) h; simpa [add_sub_cancel_left] using this
    · intro h; subst h; abel)]
  rw [one_mul]

/-- **Non-zero-divisor lemma for differences `\xi_s - \xi_r` ($r \neq s$)** over any ring `R`
(no integral domain hypothesis required): if `(\xi_s - \xi_r) * g = 0`, then `g = 0`. -/
theorem xiSym_sub_mul_eq_zero {r s : Fin n} (hrs : r ≠ s) {g : RawSymbol n R}
    (h : (xiSym s - xiSym r) * g = 0) : g = 0 := by
  by_contra hne
  have hsupp : g.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (fun h0 => hne (AddMonoidAlgebra.coeff_eq_zero.mp h0))
  obtain ⟨α₀, hα₀_mem, hα₀_max⟩ := Finset.exists_max_image g.coeff.support (fun α => α s) hsupp
  let β : Fin n → ℤ := α₀ + Pi.single s 1
  have hcoeff := congrArg (fun S : RawSymbol n R => S.coeff β) h
  rw [sub_mul, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_zero, Finsupp.sub_apply,
    Finsupp.zero_apply, xiSym, xiSym, single_one_mul_apply, single_one_mul_apply] at hcoeff
  have h1 : β - Pi.single s 1 = α₀ := by dsimp only [β]; abel
  have h2_out : β - Pi.single r (1 : ℤ) ∉ g.coeff.support := by
    intro hmem
    have hle := hα₀_max (β - Pi.single r (1 : ℤ)) hmem
    have hval : (β - (Pi.single r (1 : ℤ) : Fin n → ℤ)) s = α₀ s + 1 := by
      dsimp only [β]
      simp [Pi.single_eq_of_ne hrs.symm]
    omega
  rw [h1, Finsupp.notMem_support_iff.mp h2_out, sub_zero] at hcoeff
  exact Finsupp.mem_support_iff.mp hα₀_mem hcoeff

end Basic

section DerivAndPoisson

variable {𝕜 : Type*} [CommRing 𝕜] {n : ℕ} {R : Type*} [Ring R] [Algebra 𝕜 R]

/-- Partial differentiation `\partial_{\xi_r}` on `RawSymbol n R`:
`single α a ↦ (α r : 𝕜) • single (α - e_r) a`. -/
def derivXiSym (r : Fin n) : RawSymbol n R →ₗ[𝕜] RawSymbol n R where
  toFun S := S.coeff.sum fun α a => (α r : 𝕜) • AddMonoidAlgebra.single (α - Pi.single r 1) a
  map_add' S T := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index']
    · intro _; simp
    · intro _ _ _; rw [AddMonoidAlgebra.single_add, smul_add]
  map_smul' c S := by
    simp only [RingHom.id_apply, AddMonoidAlgebra.coeff_smul]
    rw [Finsupp.sum_smul_index' (by intro _; simp)]
    rw [Finsupp.smul_sum]
    refine Finsupp.sum_congr fun α _ => ?_
    rw [RawSymbol.single_smul, smul_comm]

@[simp]
theorem derivXiSym_single (r : Fin n) (α : Fin n → ℤ) (a : R) :
    derivXiSym (𝕜 := 𝕜) r (AddMonoidAlgebra.single α a) =
      (α r : 𝕜) • AddMonoidAlgebra.single (α - Pi.single r 1) a := by
  unfold derivXiSym
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]

theorem derivXiSym_isHomog {d : ℤ} {S : RawSymbol n R} (r : Fin n) (hS : IsHomog d S) :
    IsHomog (d - 1) (derivXiSym (𝕜 := 𝕜) r S) := by
  change IsHomog (d - 1)
    (S.coeff.sum fun α a => (α r : 𝕜) • AddMonoidAlgebra.single (α - Pi.single r 1) a)
  rw [Finsupp.sum]
  refine IsHomog.sum fun α hα => ?_
  have hαd : totalDegZ α = d := by
    by_contra hne; exact Finsupp.mem_support_iff.mp hα (hS α hne)
  exact (isHomog_single (by rw [totalDegZ_sub, hαd, totalDegZ_single]) _).smul _

/-- Coefficientwise differentiation `D_r` on `RawSymbol n R`:
`single α a ↦ single α (D.deriv r a)`. -/
def derivZSym (D : CommDerivFamily 𝕜 n R) (r : Fin n) : RawSymbol n R →ₗ[𝕜] RawSymbol n R where
  toFun S := S.coeff.sum fun α a => AddMonoidAlgebra.single α (D.deriv r a)
  map_add' S T := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index']
    · intro _; simp
    · intro _ _ _; rw [map_add, AddMonoidAlgebra.single_add]
  map_smul' c S := by
    simp only [RingHom.id_apply, AddMonoidAlgebra.coeff_smul]
    rw [Finsupp.sum_smul_index' (by intro _; simp)]
    rw [Finsupp.smul_sum]
    refine Finsupp.sum_congr fun α _ => ?_
    rw [map_smul, RawSymbol.single_smul]

@[simp]
theorem derivZSym_single (D : CommDerivFamily 𝕜 n R) (r : Fin n) (α : Fin n → ℤ) (a : R) :
    derivZSym D r (AddMonoidAlgebra.single α a) = AddMonoidAlgebra.single α (D.deriv r a) := by
  unfold derivZSym
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]

@[simp]
theorem derivZSym_apply (D : CommDerivFamily 𝕜 n R) (r : Fin n) (S : RawSymbol n R) (α : Fin n → ℤ) :
    (derivZSym D r S).coeff α = D.deriv r (S.coeff α) := by
  unfold derivZSym
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finsupp.sum, coeff_sum_apply]
  by_cases hmem : α ∈ S.coeff.support
  · rw [Finset.sum_eq_single α]
    · simp
    · intro β _ hβα; rw [AddMonoidAlgebra.coeff_single]; exact Finsupp.single_eq_of_ne (Ne.symm hβα)
    · intro h; exact absurd hmem h
  · rw [Finsupp.notMem_support_iff.mp hmem, map_zero]
    refine Finset.sum_eq_zero fun β hβ => ?_
    have hβα : β ≠ α := fun h => hmem (h ▸ hβ)
    rw [AddMonoidAlgebra.coeff_single]
    exact Finsupp.single_eq_of_ne (Ne.symm hβα)

theorem derivZSym_isHomog (D : CommDerivFamily 𝕜 n R) {d : ℤ} {S : RawSymbol n R} (r : Fin n)
    (hS : IsHomog d S) : IsHomog d (derivZSym D r S) := fun α hα => by
  rw [derivZSym_apply, hS α hα, map_zero]

/-- Canonical Poisson bracket on `RawSymbol n R`:
`{S, T} := ∑_r (∂_{ξ_r} S * D_r T - D_r S * ∂_{ξ_r} T)`. -/
def poissonBracket (D : CommDerivFamily 𝕜 n R) (S T : RawSymbol n R) : RawSymbol n R :=
  ∑ r : Fin n, (derivXiSym (𝕜 := 𝕜) r S * derivZSym D r T -
    derivZSym D r S * derivXiSym (𝕜 := 𝕜) r T)

theorem poissonBracket_eq_comm {R' : Type*} [CommRing R'] [Algebra 𝕜 R']
    (D : CommDerivFamily 𝕜 n R') (S T : RawSymbol n R') :
    poissonBracket D S T =
      ∑ r : Fin n, (derivXiSym (𝕜 := 𝕜) r S * derivZSym D r T -
        derivXiSym (𝕜 := 𝕜) r T * derivZSym D r S) := by
  unfold poissonBracket
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_comm (derivZSym D r S)]

end DerivAndPoisson

end RawSymbol

end W1Infinity.Algebra
