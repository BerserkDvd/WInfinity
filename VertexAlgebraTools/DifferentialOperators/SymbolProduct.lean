module

public import VertexAlgebraTools.DifferentialOperators.Symbols
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The composition of symbols, degree by degree

By the Leibniz rule the composition of two monomials in the formal derivatives `ξ₁, …, ξₙ` is

`(a ξ^α)(b ξ^β) = ∑_{γ ∈ ℕⁿ} C(α, γ) a ∂^γ(b) ξ^(α+β-γ)`,   `α, β ∈ ℤⁿ`.

Here `∂₁, …, ∂ₙ` are commuting derivations of an associative algebra `R` over a commutative `ℚ`-algebra `𝕜`, `∂^γ` is
`∂₁^γ₁ ⋯ ∂ₙ^γₙ`, and `C(α, γ)` is the product of the binomial coefficients `C(αᵣ, γᵣ)`. The coefficients `a` and `b`
belong to `R`, and `R` need not be commutative. If some of the exponents `αᵣ` are negative, the sum can be infinite. So
this file collects the terms with the same `|γ| = γ₁ + ⋯ + γₙ`, which are finite in number, and extends their sum to
Laurent polynomials `S`, `T` in the `ξᵣ` (`RawSymbol` in `VertexAlgebraTools.DifferentialOperators.Symbols`).

* `symPair D γ S T` is the term with the index `γ`, and `symMulDrop D m S T` is the sum of the terms with `|γ| = m`,
  below written `S ∘ₘ T`. Both are bilinear in `S` and `T` (`symPairBilin`, `symMulDropBilin`).
* `S ∘ₘ T` lowers the degree by `m`: if `S` and `T` are homogeneous of degrees `d₁` and `d₂`, it is homogeneous of
  degree `d₁ + d₂ - m` (`symMulDrop_isHomog`). It is the product `S T` for `m = 0`, and `∑ᵣ ∂S/∂ξᵣ ∂ᵣT` for `m = 1`,
  where `∂ᵣ` acts on the coefficients of `T` (`symMulDrop_zero`, `symMulDrop_one`).
* `symMulDrop_assoc`: `∑_{p ≤ M} (S ∘ₚ T) ∘_{M-p} U = ∑_{p ≤ M} S ∘ₚ (T ∘_{M-p} U)` for all `M`. This is the
  associativity of the composition, one degree at a time.

*Proof of the associativity.* For monomials `S`, `T`, `U` with the coefficients `a`, `b`, `c` both sides are
combinations of the terms `a ∂^γ(b) ∂^η(c)` with `|γ| + |η| = M`, by the Leibniz rule. Their coefficients agree by the
two identities for binomial coefficients in `VertexAlgebraTools.Algebra.MultiIndices`. The full composition is in
`VertexAlgebraTools.DifferentialOperators.Composition`.

*Source.* This is the usual composition of symbols. For `n` variables see A. N. Parshin, arXiv:math/9911098, Lemma 1;
for sums of homogeneous parts of decreasing degree, with noncommutative coefficients, see (7.9) of H. Ha, G. Lee and
R. Ponge, *Pseudodifferential calculus on noncommutative tori, II. Main properties*, arXiv:1803.03580v3.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

section SymbolOperators

variable {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] {n : ℕ} {R : Type*} [Ring R] [Algebra 𝕜 R]

/-- The term with the index `γ` in the composition of two Laurent polynomials `S` and `T` in the formal derivatives
`ξ₁, …, ξₙ`. For `S = a ξ^α` and `T = b ξ^β` it is `C(α, γ) a ∂^γ(b) ξ^(α+β-γ)`, and it is additive in `S` and in
`T`. Here `γ` is a list of `n` natural numbers, `∂^γ` is `∂₁^γ₁ ⋯ ∂ₙ^γₙ` with the derivations of the family `D`, and
`C(α, γ)` is the product of the binomial coefficients `C(αᵣ, γᵣ)`. -/
def symPair (D : CommDerivFamily 𝕜 n R) (γ : Fin n → ℕ) (S T : RawSymbol n R) : RawSymbol n R :=
  S.coeff.sum fun α a =>
    T.coeff.sum fun β b =>
      multiGenChoose (𝕜 := 𝕜) α γ •
        AddMonoidAlgebra.single (α + β - natToInt γ) (a * D.iterMulti γ b)

theorem symPair_single_single (D : CommDerivFamily 𝕜 n R) (γ : Fin n → ℕ)
    (α β : Fin n → ℤ) (a b : R) :
    symPair D γ (AddMonoidAlgebra.single α a) (AddMonoidAlgebra.single β b) =
      multiGenChoose (𝕜 := 𝕜) α γ •
        AddMonoidAlgebra.single (α + β - natToInt γ) (a * D.iterMulti γ b) := by
  unfold symPair
  rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

@[simp] theorem symPair_zero_left (D : CommDerivFamily 𝕜 n R) (γ : Fin n → ℕ) (T : RawSymbol n R) :
    symPair D γ 0 T = 0 := by simp [symPair]

@[simp] theorem symPair_zero_right (D : CommDerivFamily 𝕜 n R) (γ : Fin n → ℕ) (S : RawSymbol n R) :
    symPair D γ S 0 = 0 := by simp [symPair]

theorem symPair_add_left (D : CommDerivFamily 𝕜 n R) (γ : Fin n → ℕ) (S₁ S₂ T : RawSymbol n R) :
    symPair D γ (S₁ + S₂) T = symPair D γ S₁ T + symPair D γ S₂ T := by
  unfold symPair
  rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index']
  · intro _; simp
  · intro α a₁ a₂
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun β _ => ?_
    rw [add_mul, AddMonoidAlgebra.single_add, smul_add]

theorem symPair_add_right (D : CommDerivFamily 𝕜 n R) (γ : Fin n → ℕ) (S T₁ T₂ : RawSymbol n R) :
    symPair D γ S (T₁ + T₂) = symPair D γ S T₁ + symPair D γ S T₂ := by
  unfold symPair
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun α _ => ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index']
  · intro _; simp
  · intro β b₁ b₂
    rw [map_add, mul_add, AddMonoidAlgebra.single_add, smul_add]

theorem symPair_smul_left (D : CommDerivFamily 𝕜 n R) (γ : Fin n → ℕ) (c : 𝕜) (S T : RawSymbol n R) :
    symPair D γ (c • S) T = c • symPair D γ S T := by
  unfold symPair
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.sum_smul_index' (by intro _; simp), Finsupp.smul_sum]
  refine Finsupp.sum_congr fun α _ => ?_
  rw [Finsupp.smul_sum]
  refine Finsupp.sum_congr fun β _ => ?_
  rw [smul_mul_assoc, RawSymbol.single_smul, smul_comm]

theorem symPair_smul_right (D : CommDerivFamily 𝕜 n R) (γ : Fin n → ℕ) (c : 𝕜) (S T : RawSymbol n R) :
    symPair D γ S (c • T) = c • symPair D γ S T := by
  unfold symPair
  rw [Finsupp.smul_sum]
  refine Finsupp.sum_congr fun α _ => ?_
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.sum_smul_index' (by intro _; simp), Finsupp.smul_sum]
  refine Finsupp.sum_congr fun β _ => ?_
  rw [map_smul, mul_smul_comm, RawSymbol.single_smul, smul_comm]

/-- The term `symPair D γ S T` of the composition, as a `𝕜`-bilinear map of `S` and `T`. -/
def symPairBilin (D : CommDerivFamily 𝕜 n R) (γ : Fin n → ℕ) :
    RawSymbol n R →ₗ[𝕜] RawSymbol n R →ₗ[𝕜] RawSymbol n R :=
  LinearMap.mk₂ 𝕜 (symPair D γ)
    (symPair_add_left D γ) (symPair_smul_left D γ)
    (symPair_add_right D γ) (symPair_smul_right D γ)

theorem symPair_isHomog (D : CommDerivFamily 𝕜 n R) (γ : Fin n → ℕ)
    {d₁ d₂ : ℤ} {S T : RawSymbol n R} (hS : RawSymbol.IsHomog d₁ S) (hT : RawSymbol.IsHomog d₂ T) :
    RawSymbol.IsHomog (d₁ + d₂ - (natWeight γ : ℤ)) (symPair D γ S T) := by
  unfold symPair
  rw [Finsupp.sum]
  refine RawSymbol.IsHomog.sum fun α hα => ?_
  have hαd : totalDegZ α = d₁ := by
    by_contra hne; exact Finsupp.mem_support_iff.mp hα (hS α hne)
  rw [Finsupp.sum]
  refine RawSymbol.IsHomog.sum fun β hβ => ?_
  have hβd : totalDegZ β = d₂ := by
    by_contra hne; exact Finsupp.mem_support_iff.mp hβ (hT β hne)
  exact (RawSymbol.isHomog_single
    (by rw [totalDegZ_sub, totalDegZ_add, totalDegZ_natToInt, hαd, hβd]) _).smul _

theorem symPair_zero (D : CommDerivFamily 𝕜 n R) (S T : RawSymbol n R) :
    symPair D 0 S T = S * T := by
  unfold symPair
  rw [AddMonoidAlgebra.mul_def]
  refine Finsupp.sum_congr fun α _ => Finsupp.sum_congr fun β _ => ?_
  simp

theorem symPair_single_one (D : CommDerivFamily 𝕜 n R) (r : Fin n) (S T : RawSymbol n R) :
    symPair D (Pi.single r 1) S T = RawSymbol.derivXiSym (𝕜 := 𝕜) r S * RawSymbol.derivZSym D r T := by
  have hmon : ∀ (α β : Fin n → ℤ) (a b : R),
      symPair D (Pi.single r 1) (AddMonoidAlgebra.single α a) (AddMonoidAlgebra.single β b) =
        RawSymbol.derivXiSym (𝕜 := 𝕜) r (AddMonoidAlgebra.single α a) *
          RawSymbol.derivZSym D r (AddMonoidAlgebra.single β b) := by
    intro α β a b
    rw [symPair_single_single, multiGenChoose_single_one, CommDerivFamily.iterMulti_single_one,
      RawSymbol.derivXiSym_single, RawSymbol.derivZSym_single, smul_mul_assoc,
      AddMonoidAlgebra.single_mul_single, natToInt_single, Nat.cast_one,
      show α - Pi.single r 1 + β = α + β - Pi.single r 1 by abel]
  rw [← RawSymbol.sum_single S, ← RawSymbol.sum_single T]
  change symPairBilin D (Pi.single r 1)
    (∑ α ∈ S.coeff.support, AddMonoidAlgebra.single α (S.coeff α))
    (∑ β ∈ T.coeff.support, AddMonoidAlgebra.single β (T.coeff β)) = _
  simp only [map_sum, LinearMap.sum_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ =>
    hmon α β (S.coeff α) (T.coeff β)

/-- The part `S ∘ₘ T` of the composition of two Laurent polynomials that lowers the degree by `m`: the sum of the terms
`symPair D γ S T` over all lists `γ` of `n` natural numbers with `γ₁ + ⋯ + γₙ = m`. For `m = 0` it is the product
`S T` (`symMulDrop_zero`). -/
def symMulDrop (D : CommDerivFamily 𝕜 n R) (m : ℕ) (S T : RawSymbol n R) : RawSymbol n R :=
  ∑ γ ∈ multiIdxOfSum n m, symPair D γ S T

@[simp] theorem symMulDrop_zero_left (D : CommDerivFamily 𝕜 n R) (m : ℕ) (T : RawSymbol n R) :
    symMulDrop D m 0 T = 0 := by simp [symMulDrop]

@[simp] theorem symMulDrop_zero_right (D : CommDerivFamily 𝕜 n R) (m : ℕ) (S : RawSymbol n R) :
    symMulDrop D m S 0 = 0 := by simp [symMulDrop]

theorem symMulDrop_add_left (D : CommDerivFamily 𝕜 n R) (m : ℕ) (S₁ S₂ T : RawSymbol n R) :
    symMulDrop D m (S₁ + S₂) T = symMulDrop D m S₁ T + symMulDrop D m S₂ T := by
  simp only [symMulDrop, symPair_add_left, Finset.sum_add_distrib]

theorem symMulDrop_add_right (D : CommDerivFamily 𝕜 n R) (m : ℕ) (S T₁ T₂ : RawSymbol n R) :
    symMulDrop D m S (T₁ + T₂) = symMulDrop D m S T₁ + symMulDrop D m S T₂ := by
  simp only [symMulDrop, symPair_add_right, Finset.sum_add_distrib]

theorem symMulDrop_smul_left (D : CommDerivFamily 𝕜 n R) (m : ℕ) (c : 𝕜) (S T : RawSymbol n R) :
    symMulDrop D m (c • S) T = c • symMulDrop D m S T := by
  simp only [symMulDrop, symPair_smul_left, Finset.smul_sum]

theorem symMulDrop_smul_right (D : CommDerivFamily 𝕜 n R) (m : ℕ) (c : 𝕜) (S T : RawSymbol n R) :
    symMulDrop D m S (c • T) = c • symMulDrop D m S T := by
  simp only [symMulDrop, symPair_smul_right, Finset.smul_sum]

/-- The part `symMulDrop D m S T` of the composition, as a `𝕜`-bilinear map of `S` and `T`. -/
def symMulDropBilin (D : CommDerivFamily 𝕜 n R) (m : ℕ) :
    RawSymbol n R →ₗ[𝕜] RawSymbol n R →ₗ[𝕜] RawSymbol n R :=
  LinearMap.mk₂ 𝕜 (symMulDrop D m)
    (symMulDrop_add_left D m) (symMulDrop_smul_left D m)
    (symMulDrop_add_right D m) (symMulDrop_smul_right D m)

/-- The part of the composition that preserves the degree is the product of the Laurent polynomials: `S ∘₀ T = S T`.
Here `∘ₘ` is the part of the composition that lowers the degree by `m` (`symMulDrop`). -/
theorem symMulDrop_zero (D : CommDerivFamily 𝕜 n R) (S T : RawSymbol n R) :
    symMulDrop D 0 S T = S * T := by
  rw [symMulDrop, multiIdxOfSum_zero, Finset.sum_singleton, symPair_zero]

/-- The part of the composition that lowers the degree by one is `S ∘₁ T = ∑ᵣ ∂S/∂ξᵣ ∂ᵣT`, where `∂ᵣ` applies the
derivation of the family `D` with the index `r` to the coefficients of `T`. -/
theorem symMulDrop_one (D : CommDerivFamily 𝕜 n R) (S T : RawSymbol n R) :
    symMulDrop D 1 S T = ∑ r : Fin n, RawSymbol.derivXiSym (𝕜 := 𝕜) r S * RawSymbol.derivZSym D r T := by
  rw [symMulDrop, multiIdxOfSum_one, Finset.sum_image]
  · refine Finset.sum_congr rfl fun r _ => symPair_single_one D r S T
  · intro r _ s _ h
    by_contra hrs
    have := congrFun h r
    simp [Pi.single_eq_of_ne hrs] at this

/-- The part `S ∘ₘ T` of the composition (`symMulDrop`) lowers the degree by `m`: if `S` is homogeneous of degree `d₁`
and `T` is homogeneous of degree `d₂`, then `S ∘ₘ T` is homogeneous of degree `d₁ + d₂ - m`. -/
theorem symMulDrop_isHomog (D : CommDerivFamily 𝕜 n R) (m : ℕ)
    {d₁ d₂ : ℤ} {S T : RawSymbol n R} (hS : RawSymbol.IsHomog d₁ S) (hT : RawSymbol.IsHomog d₂ T) :
    RawSymbol.IsHomog (d₁ + d₂ - (m : ℤ)) (symMulDrop D m S T) := by
  unfold symMulDrop
  refine RawSymbol.IsHomog.sum fun γ hγ => ?_
  have hw : natWeight γ = m := mem_multiIdxOfSum.mp hγ
  simpa only [hw] using symPair_isHomog D γ hS hT

/-- The composition of Laurent polynomials is associative. For every natural number `M` the parts that lower the degree
by `M` satisfy `∑_{p ≤ M} (S ∘ₚ T) ∘_{M-p} U = ∑_{p ≤ M} S ∘ₚ (T ∘_{M-p} U)`, where `∘ₚ` is the part of the
composition that lowers the degree by `p` (`symMulDrop`). The coefficients belong to an associative algebra `R` over
a commutative `ℚ`-algebra, and `R` need not be commutative. -/
theorem symMulDrop_assoc (D : CommDerivFamily 𝕜 n R) (M : ℕ) (S T U : RawSymbol n R) :
    ∑ p ∈ Finset.range (M + 1), symMulDrop D (M - p) (symMulDrop D p S T) U =
      ∑ p ∈ Finset.range (M + 1), symMulDrop D p S (symMulDrop D (M - p) T U) := by
  -- First let `S`, `T` and `U` be the monomials `a ξ^α`, `b ξ^β` and `c ξ^δ`.
  have hmon : ∀ (α β δ : Fin n → ℤ) (a b c : R),
      ∑ p ∈ Finset.range (M + 1),
          symMulDrop D (M - p) (symMulDrop D p (AddMonoidAlgebra.single α a) (AddMonoidAlgebra.single β b))
            (AddMonoidAlgebra.single δ c) =
        ∑ p ∈ Finset.range (M + 1),
          symMulDrop D p (AddMonoidAlgebra.single α a)
            (symMulDrop D (M - p) (AddMonoidAlgebra.single β b) (AddMonoidAlgebra.single δ c)) := by
    intro α β δ a b c
    let term (γ η : Fin n → ℕ) : RawSymbol n R :=
      AddMonoidAlgebra.single (α + β + δ - natToInt γ - natToInt η)
        (a * D.iterMulti γ b * D.iterMulti η c)
    -- Write the left side as a sum over the pairs `(γ, η)` with `|γ| + |η| = M`.
    have hLHS :
        ∑ p ∈ Finset.range (M + 1),
            symMulDrop D (M - p) (symMulDrop D p (AddMonoidAlgebra.single α a) (AddMonoidAlgebra.single β b))
              (AddMonoidAlgebra.single δ c) =
          ∑ p ∈ Finset.range (M + 1), ∑ γ ∈ multiIdxOfSum n p, ∑ η ∈ multiIdxOfSum n (M - p),
            (multiGenChoose (𝕜 := 𝕜) α γ * multiGenChoose (𝕜 := 𝕜) (α + β - natToInt γ) η) • term γ η := by
      refine Finset.sum_congr rfl fun p _ => ?_
      unfold symMulDrop
      simp_rw [symPair_single_single]
      have hlin : ∀ η : Fin n → ℕ,
          symPair D η (∑ γ ∈ multiIdxOfSum n p, multiGenChoose (𝕜 := 𝕜) α γ •
            AddMonoidAlgebra.single (α + β - natToInt γ) (a * D.iterMulti γ b))
            (AddMonoidAlgebra.single δ c) =
          ∑ γ ∈ multiIdxOfSum n p, symPair D η (multiGenChoose (𝕜 := 𝕜) α γ •
            AddMonoidAlgebra.single (α + β - natToInt γ) (a * D.iterMulti γ b))
            (AddMonoidAlgebra.single δ c) := fun η => by
        change symPairBilin D η _ _ = _
        simp only [map_sum, LinearMap.sum_apply]
        rfl
      simp_rw [hlin]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun η _ => ?_
      rw [symPair_smul_left, symPair_single_single, smul_smul, mul_comm (multiGenChoose (𝕜 := 𝕜) α γ)]
      congr 2
      abel
    -- Write the right side with the Leibniz rule `iterMulti_leibniz`.
    have hRHS :
        ∑ p ∈ Finset.range (M + 1),
            symMulDrop D p (AddMonoidAlgebra.single α a)
              (symMulDrop D (M - p) (AddMonoidAlgebra.single β b) (AddMonoidAlgebra.single δ c)) =
          ∑ p ∈ Finset.range (M + 1), ∑ τ ∈ multiIdxOfSum n p, ∑ σ ∈ multiIdxOfSum n (M - p),
            ∑ γ ∈ multiIdxLeCoord τ,
              (multiGenChoose (𝕜 := 𝕜) α τ * (∏ r : Fin n, (Nat.choose (τ r) (γ r) : 𝕜)) *
                multiGenChoose (𝕜 := 𝕜) β σ) • term γ (τ - γ + σ) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      unfold symMulDrop
      simp_rw [symPair_single_single]
      refine Finset.sum_congr rfl fun τ _ => ?_
      have hsum_r : ∀ (s : Finset (Fin n → ℕ)) (f : (Fin n → ℕ) → RawSymbol n R),
          symPair D τ (AddMonoidAlgebra.single α a) (∑ x ∈ s, f x) =
            ∑ x ∈ s, symPair D τ (AddMonoidAlgebra.single α a) (f x) := fun s f => by
        exact map_sum (symPairBilin D τ (AddMonoidAlgebra.single α a)) f s
      rw [hsum_r]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [symPair_smul_right, symPair_single_single, D.iterMulti_leibniz, Finset.mul_sum,
        RawSymbol.single_sum, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun γ hγ => ?_
      rw [mul_smul_comm, RawSymbol.single_nsmul, ← Nat.cast_smul_eq_nsmul 𝕜,
        smul_smul, smul_smul, ← mul_assoc a, ← D.iterMulti_add]
      have hle : ∀ r, γ r ≤ τ r := mem_multiIdxLeCoord.mp hγ
      have hexp : α + (β + δ - natToInt σ) - natToInt τ =
          α + β + δ - natToInt γ - natToInt (τ - γ + σ) := by
        funext r
        simp only [Pi.add_apply, Pi.sub_apply, natToInt]
        have := hle r
        omega
      rw [hexp, Nat.cast_prod]
      congr 1
      ring
    rw [hLHS, hRHS]
    -- Expand the left side with `multiGenChooseVec_add` and `multiGenChooseVec_mul_choose`.
    have hLHS2 :
        ∑ p ∈ Finset.range (M + 1), ∑ γ ∈ multiIdxOfSum n p, ∑ η ∈ multiIdxOfSum n (M - p),
          (multiGenChoose (𝕜 := 𝕜) α γ * multiGenChoose (𝕜 := 𝕜) (α + β - natToInt γ) η) • term γ η =
        ∑ p ∈ Finset.range (M + 1), ∑ γ ∈ multiIdxOfSum n p, ∑ η ∈ multiIdxOfSum n (M - p),
          ∑ μ ∈ multiIdxLeCoord η,
            (multiGenChoose (𝕜 := 𝕜) α (γ + μ) * (∏ r : Fin n, (Nat.choose (γ r + μ r) (γ r) : 𝕜)) *
              multiGenChoose (𝕜 := 𝕜) β (η - μ)) • term γ η := by
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun γ _ =>
        Finset.sum_congr rfl fun η _ => ?_
      have hcv : multiGenChoose (𝕜 := 𝕜) (α + β - natToInt γ) η =
          ∑ μ ∈ multiIdxLeCoord η,
            multiGenChooseVec (fun r => (α r : 𝕜) - (γ r : 𝕜)) μ * multiGenChoose (𝕜 := 𝕜) β (η - μ) := by
        unfold multiGenChoose
        rw [multiGenChooseVec_add]
        congr 1
        funext r
        simp only [Pi.add_apply, Pi.sub_apply, natToInt, Int.cast_add, Int.cast_sub, Int.cast_natCast]
        ring
      rw [hcv, Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun μ _ => ?_
      dsimp only [multiGenChoose]
      rw [← mul_assoc, ← multiGenChooseVec_mul_choose]
    rw [hLHS2]
    -- The two sums agree by a bijection of the index sets. The terms of both sums correspond to the triples `(γ, μ, σ)`
    -- with `|γ| + |μ| + |σ| = M`, where `η = μ + σ` in the first sum and `τ = γ + μ` in the second one.
    let S₁ : Finset (Σ x : (Σ _ : ℕ, Fin n → ℕ), Σ _ : Fin n → ℕ, Fin n → ℕ) :=
      ((Finset.range (M + 1)).sigma (fun p => multiIdxOfSum n p)).sigma
        (fun pg => (multiIdxOfSum n (M - pg.1)).sigma (fun η => multiIdxLeCoord η))
    let S₂ : Finset (Σ x : (Σ _ : ℕ, Fin n → ℕ), Σ _ : Fin n → ℕ, Fin n → ℕ) :=
      ((Finset.range (M + 1)).sigma (fun p => multiIdxOfSum n p)).sigma
        (fun pt => (multiIdxOfSum n (M - pt.1)).sigma (fun _ => multiIdxLeCoord pt.2))
    have hS₁ :
        ∑ p ∈ Finset.range (M + 1), ∑ γ ∈ multiIdxOfSum n p, ∑ η ∈ multiIdxOfSum n (M - p),
          ∑ μ ∈ multiIdxLeCoord η,
            (multiGenChoose (𝕜 := 𝕜) α (γ + μ) * (∏ r : Fin n, (Nat.choose (γ r + μ r) (γ r) : 𝕜)) *
              multiGenChoose (𝕜 := 𝕜) β (η - μ)) • term γ η =
        ∑ x ∈ S₁,
          (multiGenChoose (𝕜 := 𝕜) α (x.1.2 + x.2.2) *
            (∏ r : Fin n, (Nat.choose (x.1.2 r + x.2.2 r) (x.1.2 r) : 𝕜)) *
            multiGenChoose (𝕜 := 𝕜) β (x.2.1 - x.2.2)) • term x.1.2 x.2.1 := by
      dsimp only [S₁]
      rw [Finset.sum_sigma, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun γ _ => ?_
      rw [Finset.sum_sigma]
    have hS₂ :
        ∑ p ∈ Finset.range (M + 1), ∑ τ ∈ multiIdxOfSum n p, ∑ σ ∈ multiIdxOfSum n (M - p),
          ∑ γ ∈ multiIdxLeCoord τ,
            (multiGenChoose (𝕜 := 𝕜) α τ * (∏ r : Fin n, (Nat.choose (τ r) (γ r) : 𝕜)) *
              multiGenChoose (𝕜 := 𝕜) β σ) • term γ (τ - γ + σ) =
        ∑ y ∈ S₂,
          (multiGenChoose (𝕜 := 𝕜) α y.1.2 * (∏ r : Fin n, (Nat.choose (y.1.2 r) (y.2.2 r) : 𝕜)) *
            multiGenChoose (𝕜 := 𝕜) β y.2.1) • term y.2.2 (y.1.2 - y.2.2 + y.2.1) := by
      dsimp only [S₂]
      rw [Finset.sum_sigma, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.sum_sigma]
    rw [hS₁, hS₂]
    refine Finset.sum_bij (fun x _ => ⟨⟨natWeight (x.1.2 + x.2.2), x.1.2 + x.2.2⟩, ⟨x.2.1 - x.2.2, x.1.2⟩⟩)
      ?_ ?_ ?_ ?_
    · intro x hx
      rcases x with ⟨⟨p, γ⟩, ⟨η, μ⟩⟩
      simp only [S₁, S₂, Finset.mem_sigma, Finset.mem_range, mem_multiIdxOfSum,
        mem_multiIdxLeCoord] at hx ⊢
      obtain ⟨⟨hp, hγ⟩, ⟨hη, hμ⟩⟩ := hx
      have hμ_le : natWeight μ ≤ natWeight η := Finset.sum_le_sum fun r _ => hμ r
      have hsub_w : natWeight (η - μ) = natWeight η - natWeight μ := by
        have hadd : η - μ + μ = η := by
          funext r; simp only [Pi.add_apply, Pi.sub_apply]; exact Nat.sub_add_cancel (hμ r)
        have := congrArg natWeight hadd
        rw [natWeight_add] at this
        omega
      refine ⟨⟨by rw [natWeight_add]; omega, trivial⟩, ⟨by rw [hsub_w, natWeight_add]; omega, fun r => by simp⟩⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      rcases x₁ with ⟨⟨p₁, γ₁⟩, ⟨η₁, μ₁⟩⟩
      rcases x₂ with ⟨⟨p₂, γ₂⟩, ⟨η₂, μ₂⟩⟩
      simp only [S₁, Finset.mem_sigma, Finset.mem_range, mem_multiIdxOfSum,
        mem_multiIdxLeCoord] at hx₁ hx₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      obtain ⟨⟨_, hτ⟩, ⟨hσ, hγ⟩⟩ := heq
      subst hγ
      have hμ : μ₁ = μ₂ := add_left_cancel hτ
      subst hμ
      have hη : η₁ = η₂ := by
        funext r
        have h1 := hx₁.2.2 r
        have h2 := hx₂.2.2 r
        have h3 := congrFun hσ r
        simp only [Pi.sub_apply] at h3
        omega
      subst hη
      have hp : p₁ = p₂ := by omega
      subst hp
      rfl
    · intro y hy
      rcases y with ⟨⟨p, τ⟩, ⟨σ, γ⟩⟩
      simp only [S₁, S₂, Finset.mem_sigma, Finset.mem_range, mem_multiIdxOfSum,
        mem_multiIdxLeCoord] at hy ⊢
      obtain ⟨⟨hp, hτ⟩, ⟨hσ, hγ⟩⟩ := hy
      have hγ_le : natWeight γ ≤ natWeight τ := Finset.sum_le_sum fun r _ => hγ r
      have hsub_w : natWeight (τ - γ) = natWeight τ - natWeight γ := by
        have hadd : τ - γ + γ = τ := by
          funext r; simp only [Pi.add_apply, Pi.sub_apply]; exact Nat.sub_add_cancel (hγ r)
        have := congrArg natWeight hadd
        rw [natWeight_add] at this
        omega
      refine ⟨⟨⟨natWeight γ, γ⟩, ⟨τ - γ + σ, τ - γ⟩⟩, ?_, ?_⟩
      · refine ⟨⟨by dsimp only; omega, rfl⟩,
          ⟨by dsimp only; rw [natWeight_add, hsub_w]; omega, fun r => by simp⟩⟩
      · have hsum1 : γ + (τ - γ) = τ := by
          funext r; simp only [Pi.add_apply, Pi.sub_apply]; exact Nat.add_sub_of_le (hγ r)
        have hsub2 : τ - γ + σ - (τ - γ) = σ := by
          funext r; simp only [Pi.add_apply, Pi.sub_apply]; omega
        simp [hsum1, hsub2, hτ]
    · intro x hx
      rcases x with ⟨⟨p, γ⟩, ⟨η, μ⟩⟩
      simp only [S₁, Finset.mem_sigma, mem_multiIdxLeCoord] at hx
      have h1 : γ + μ - γ + (η - μ) = η := by
        funext r
        simp only [Pi.add_apply, Pi.sub_apply]
        have := hx.2.2 r
        omega
      simp only [Pi.add_apply, h1]
  -- The general case follows, because both sides are linear in each of `S`, `T` and `U`.
  rw [← RawSymbol.sum_single S, ← RawSymbol.sum_single T, ← RawSymbol.sum_single U]
  have hL :
      ∑ p ∈ Finset.range (M + 1),
          symMulDrop D (M - p)
            (symMulDrop D p (∑ α ∈ S.coeff.support, AddMonoidAlgebra.single α (S.coeff α))
              (∑ β ∈ T.coeff.support, AddMonoidAlgebra.single β (T.coeff β)))
            (∑ δ ∈ U.coeff.support, AddMonoidAlgebra.single δ (U.coeff δ)) =
        ∑ α ∈ S.coeff.support, ∑ β ∈ T.coeff.support, ∑ δ ∈ U.coeff.support,
          ∑ p ∈ Finset.range (M + 1),
            symMulDrop D (M - p)
              (symMulDrop D p (AddMonoidAlgebra.single α (S.coeff α)) (AddMonoidAlgebra.single β (T.coeff β)))
              (AddMonoidAlgebra.single δ (U.coeff δ)) := by
    have hstep : ∀ p ∈ Finset.range (M + 1),
        symMulDrop D (M - p)
            (symMulDrop D p (∑ α ∈ S.coeff.support, AddMonoidAlgebra.single α (S.coeff α))
              (∑ β ∈ T.coeff.support, AddMonoidAlgebra.single β (T.coeff β)))
            (∑ δ ∈ U.coeff.support, AddMonoidAlgebra.single δ (U.coeff δ)) =
          ∑ α ∈ S.coeff.support, ∑ β ∈ T.coeff.support, ∑ δ ∈ U.coeff.support,
            symMulDrop D (M - p)
              (symMulDrop D p (AddMonoidAlgebra.single α (S.coeff α)) (AddMonoidAlgebra.single β (T.coeff β)))
              (AddMonoidAlgebra.single δ (U.coeff δ)) := by
      intro p _
      change symMulDropBilin D (M - p)
        (symMulDropBilin D p (∑ α ∈ S.coeff.support, AddMonoidAlgebra.single α (S.coeff α))
          (∑ β ∈ T.coeff.support, AddMonoidAlgebra.single β (T.coeff β)))
        (∑ δ ∈ U.coeff.support, AddMonoidAlgebra.single δ (U.coeff δ)) = _
      simp only [map_sum, LinearMap.sum_apply]
      calc ∑ x ∈ U.coeff.support, ∑ x_1 ∈ T.coeff.support, ∑ d ∈ S.coeff.support,
              symMulDrop D (M - p)
                (symMulDrop D p (AddMonoidAlgebra.single d (S.coeff d)) (AddMonoidAlgebra.single x_1 (T.coeff x_1)))
                (AddMonoidAlgebra.single x (U.coeff x))
          = ∑ x ∈ U.coeff.support, ∑ d ∈ S.coeff.support, ∑ x_1 ∈ T.coeff.support,
              symMulDrop D (M - p)
                (symMulDrop D p (AddMonoidAlgebra.single d (S.coeff d)) (AddMonoidAlgebra.single x_1 (T.coeff x_1)))
                (AddMonoidAlgebra.single x (U.coeff x)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ d ∈ S.coeff.support, ∑ x ∈ U.coeff.support, ∑ x_1 ∈ T.coeff.support,
              symMulDrop D (M - p)
                (symMulDrop D p (AddMonoidAlgebra.single d (S.coeff d)) (AddMonoidAlgebra.single x_1 (T.coeff x_1)))
                (AddMonoidAlgebra.single x (U.coeff x)) := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_comm
  have hR :
      ∑ p ∈ Finset.range (M + 1),
          symMulDrop D p (∑ α ∈ S.coeff.support, AddMonoidAlgebra.single α (S.coeff α))
            (symMulDrop D (M - p) (∑ β ∈ T.coeff.support, AddMonoidAlgebra.single β (T.coeff β))
              (∑ δ ∈ U.coeff.support, AddMonoidAlgebra.single δ (U.coeff δ))) =
        ∑ α ∈ S.coeff.support, ∑ β ∈ T.coeff.support, ∑ δ ∈ U.coeff.support,
          ∑ p ∈ Finset.range (M + 1),
            symMulDrop D p (AddMonoidAlgebra.single α (S.coeff α))
              (symMulDrop D (M - p) (AddMonoidAlgebra.single β (T.coeff β))
                (AddMonoidAlgebra.single δ (U.coeff δ))) := by
    have hstep : ∀ p ∈ Finset.range (M + 1),
        symMulDrop D p (∑ α ∈ S.coeff.support, AddMonoidAlgebra.single α (S.coeff α))
            (symMulDrop D (M - p) (∑ β ∈ T.coeff.support, AddMonoidAlgebra.single β (T.coeff β))
              (∑ δ ∈ U.coeff.support, AddMonoidAlgebra.single δ (U.coeff δ))) =
          ∑ α ∈ S.coeff.support, ∑ β ∈ T.coeff.support, ∑ δ ∈ U.coeff.support,
            symMulDrop D p (AddMonoidAlgebra.single α (S.coeff α))
              (symMulDrop D (M - p) (AddMonoidAlgebra.single β (T.coeff β))
                (AddMonoidAlgebra.single δ (U.coeff δ))) := by
      intro p _
      change symMulDropBilin D p (∑ α ∈ S.coeff.support, AddMonoidAlgebra.single α (S.coeff α))
        (symMulDropBilin D (M - p) (∑ β ∈ T.coeff.support, AddMonoidAlgebra.single β (T.coeff β))
          (∑ δ ∈ U.coeff.support, AddMonoidAlgebra.single δ (U.coeff δ))) = _
      simp only [map_sum, LinearMap.sum_apply]
      calc ∑ x ∈ U.coeff.support, ∑ x_1 ∈ T.coeff.support, ∑ d ∈ S.coeff.support,
              symMulDrop D p (AddMonoidAlgebra.single d (S.coeff d))
                (symMulDrop D (M - p) (AddMonoidAlgebra.single x_1 (T.coeff x_1))
                  (AddMonoidAlgebra.single x (U.coeff x)))
          = ∑ x ∈ U.coeff.support, ∑ d ∈ S.coeff.support, ∑ x_1 ∈ T.coeff.support,
              symMulDrop D p (AddMonoidAlgebra.single d (S.coeff d))
                (symMulDrop D (M - p) (AddMonoidAlgebra.single x_1 (T.coeff x_1))
                  (AddMonoidAlgebra.single x (U.coeff x))) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ d ∈ S.coeff.support, ∑ x ∈ U.coeff.support, ∑ x_1 ∈ T.coeff.support,
              symMulDrop D p (AddMonoidAlgebra.single d (S.coeff d))
                (symMulDrop D (M - p) (AddMonoidAlgebra.single x_1 (T.coeff x_1))
                  (AddMonoidAlgebra.single x (U.coeff x))) :=
            Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_comm
  rw [hL, hR]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
    Finset.sum_congr rfl fun δ _ => hmon α β δ (S.coeff α) (T.coeff β) (U.coeff δ)

end SymbolOperators

end VertexAlgebraTools
