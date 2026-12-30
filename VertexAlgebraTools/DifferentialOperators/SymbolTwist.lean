module

public import VertexAlgebraTools.DifferentialOperators.SymbolProduct
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conjugation of symbols by powers with arbitrary exponents

Let `ξ^a = ξ₁^a₁ ⋯ ξₙ^aₙ` be a product of powers of the formal derivatives, whose exponents `a = (a₁, …, aₙ)` are
arbitrary elements of a commutative `ℚ`-algebra `𝕜`. The Leibniz rule gives a meaning to the conjugation by `ξ^a`:

`ξ^a (f ξ^β) ξ^(-a) = ∑_{γ ∈ ℕⁿ} C(a, γ) ∂^γ(f) ξ^(β-γ)`,   `β ∈ ℤⁿ`.

Here `f` belongs to an associative `𝕜`-algebra `R` with commuting derivations `∂₁, …, ∂ₙ`, `∂^γ` is `∂₁^γ₁ ⋯ ∂ₙ^γₙ`, and
`C(a, γ)` is the product of the binomial coefficients `C(aᵣ, γᵣ)`. This file proves the rules for the conjugation of
Laurent polynomials in the `ξᵣ` (`RawSymbol` in `VertexAlgebraTools.DifferentialOperators.Symbols`), one degree at a
time. The full sums are in `VertexAlgebraTools.DifferentialOperators.Conjugation`.

* `symShiftDeriv D γ` is the linear map `f ξ^β ↦ ∂^γ(f) ξ^(β-γ)`, and `symTauDrop D a m` is the sum of the terms with
  `γ₁ + ⋯ + γₙ = m`, below written `τₘ` or `τₘ(a)`. It lowers the degree by `m` (`symTauDrop_isHomog`), and `τ₀` is the
  identity (`symTauDrop_zero`).
* `symTauDrop_comp`: `∑_{p ≤ M} τₚ(a) τ_{M-p}(b) = τ_M(a+b)` for two lists `a`, `b` of exponents. So the conjugations by
  `ξ^b` and by `ξ^a`, one after the other, are the conjugation by `ξ^(a+b)`. The proof is the Chu–Vandermonde identity.
* `symTauDrop_mul`: `∑_{p ≤ M} τₚ(S ∘_{M-p} T) = ∑_{p+q+r=M} τₚ(S) ∘ᵣ τ_q(T)`, where `∘ᵣ` is the part of the composition
  that lowers the degree by `r` (`symMulDrop` in `VertexAlgebraTools.DifferentialOperators.SymbolProduct`). So the
  conjugation respects the composition.

*Proof of the last rule.* For `S = x ξ^α` and `T = y ξ^β` both sides are
`∑ C(a, γ) C(a+α-γ, η) ∂^γ(x) ∂^η(y) ξ^(α+β-γ-η)`, summed over `|γ| + |η| = M`, by the Leibniz rule and the identities
in `VertexAlgebraTools.Algebra.MultiIndices`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

section SymbolOperators

variable {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] {n : ℕ} {R : Type*} [Ring R] [Algebra 𝕜 R]

/-! ### Conjugation of Laurent polynomials, degree by degree -/

/-- The `𝕜`-linear map `f ξ^β ↦ ∂^γ(f) ξ^(β-γ)` on Laurent polynomials in `ξ₁, …, ξₙ`, for a list `γ` of `n` natural
numbers. Here `∂^γ` is `∂₁^γ₁ ⋯ ∂ₙ^γₙ`, with the derivations of the family `D`. -/
def symShiftDeriv (D : CommDerivFamily 𝕜 n R) (γ : Fin n → ℕ) : RawSymbol n R →ₗ[𝕜] RawSymbol n R where
  toFun S := S.coeff.sum fun α a => AddMonoidAlgebra.single (α - natToInt γ) (D.iterMulti γ a)
  map_add' S T := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index']
    · intro _; simp
    · intro _ _ _; rw [map_add, AddMonoidAlgebra.single_add]
  map_smul' c S := by
    simp only [RingHom.id_apply, AddMonoidAlgebra.coeff_smul]
    rw [Finsupp.sum_smul_index' (by intro _; simp), Finsupp.smul_sum]
    refine Finsupp.sum_congr fun α _ => ?_
    rw [map_smul, RawSymbol.single_smul]

omit [Algebra ℚ 𝕜] in
@[simp]
theorem symShiftDeriv_single (D : CommDerivFamily 𝕜 n R) (γ : Fin n → ℕ) (α : Fin n → ℤ) (a : R) :
    symShiftDeriv D γ (AddMonoidAlgebra.single α a) =
      AddMonoidAlgebra.single (α - natToInt γ) (D.iterMulti γ a) := by
  unfold symShiftDeriv
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]

omit [Algebra ℚ 𝕜] in
theorem symShiftDeriv_add (D : CommDerivFamily 𝕜 n R) (γ δ : Fin n → ℕ) (S : RawSymbol n R) :
    symShiftDeriv D γ (symShiftDeriv D δ S) = symShiftDeriv D (γ + δ) S := by
  rw [← RawSymbol.sum_single S]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [symShiftDeriv_single, symShiftDeriv_single, symShiftDeriv_single, D.iterMulti_add,
    natToInt_add]
  congr 1; abel

/-- The part `τₘ(a)` of the conjugation by `ξ^a = ξ₁^a₁ ⋯ ξₙ^aₙ` that lowers the degree by `m`. The exponents `aᵣ`
(`lam r` in Lean) are arbitrary elements of the commutative `ℚ`-algebra `𝕜`. It is the `𝕜`-linear map
`f ξ^β ↦ ∑_{|γ| = m} C(a, γ) ∂^γ(f) ξ^(β-γ)` on Laurent polynomials. The sum is over all lists `γ` of `n` natural
numbers with `γ₁ + ⋯ + γₙ = m`, and `C(a, γ)` is the product of the binomial coefficients `C(aᵣ, γᵣ)`. -/
def symTauDrop (D : CommDerivFamily 𝕜 n R) (lam : Fin n → 𝕜) (m : ℕ) :
    RawSymbol n R →ₗ[𝕜] RawSymbol n R :=
  ∑ γ ∈ multiIdxOfSum n m, multiGenChooseVec lam γ • symShiftDeriv D γ

/-- The part of the conjugation by `ξ^a` that preserves the degree (`symTauDrop` for `m = 0`) is the identity, for every
list `a` of exponents. -/
@[simp]
theorem symTauDrop_zero (D : CommDerivFamily 𝕜 n R) (lam : Fin n → 𝕜) (S : RawSymbol n R) :
    symTauDrop D lam 0 S = S := by
  unfold symTauDrop
  rw [multiIdxOfSum_zero, Finset.sum_singleton, LinearMap.smul_apply, multiGenChooseVec_zero,
    one_smul]
  rw [← RawSymbol.sum_single S, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp

theorem symTauDrop_zero_param (D : CommDerivFamily 𝕜 n R) (m : ℕ) (S : RawSymbol n R) :
    symTauDrop D 0 m S = if m = 0 then S else 0 := by
  cases m with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    unfold symTauDrop
    rw [LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun γ hγ => ?_
    have hne : γ ≠ 0 := fun h0 => by
      have := mem_multiIdxOfSum.mp hγ
      rw [h0, natWeight_zero] at this; omega
    rw [LinearMap.smul_apply, multiGenChooseVec_zero_left_eq_zero hne, zero_smul]

/-- The part `τₘ(a)` of the conjugation by `ξ^a` (`symTauDrop`) lowers the degree by `m`: if `S` is homogeneous of
degree `d`, then its image under `τₘ(a)` is homogeneous of degree `d - m`. -/
theorem symTauDrop_isHomog (D : CommDerivFamily 𝕜 n R) (lam : Fin n → 𝕜) (m : ℕ)
    {d : ℤ} {S : RawSymbol n R} (hS : RawSymbol.IsHomog d S) :
    RawSymbol.IsHomog (d - (m : ℤ)) (symTauDrop D lam m S) := by
  unfold symTauDrop
  rw [LinearMap.sum_apply]
  refine RawSymbol.IsHomog.sum fun γ hγ => ?_
  have hw : natWeight γ = m := mem_multiIdxOfSum.mp hγ
  rw [LinearMap.smul_apply]
  refine RawSymbol.IsHomog.smul _ ?_
  change RawSymbol.IsHomog (d - (m : ℤ))
    (S.coeff.sum fun α a => AddMonoidAlgebra.single (α - natToInt γ) (D.iterMulti γ a))
  rw [Finsupp.sum]
  refine RawSymbol.IsHomog.sum fun α hα => ?_
  have hαd : totalDegZ α = d := by
    by_contra hne; exact Finsupp.mem_support_iff.mp hα (hS α hne)
  exact RawSymbol.isHomog_single (by rw [totalDegZ_sub, totalDegZ_natToInt, hαd, hw]) _

/-- Let `τₘ(a)` be the part of the conjugation by `ξ^a` that lowers the degree by `m` (`symTauDrop`). Then
`∑_{p ≤ M} τₚ(a) τ_{M-p}(b) = τ_M(a+b)` for all lists `a`, `b` of exponents and every natural number `M`. So the
conjugation by `ξ^b`, followed by the conjugation by `ξ^a`, is the conjugation by `ξ^(a+b)`. -/
theorem symTauDrop_comp (D : CommDerivFamily 𝕜 n R) (a b : Fin n → 𝕜) (M : ℕ) (S : RawSymbol n R) :
    ∑ p ∈ Finset.range (M + 1), symTauDrop D a p (symTauDrop D b (M - p) S) =
      symTauDrop D (a + b) M S := by
  unfold symTauDrop
  have hLHS :
      ∑ p ∈ Finset.range (M + 1),
          (∑ γ ∈ multiIdxOfSum n p, multiGenChooseVec a γ • symShiftDeriv D γ)
            ((∑ δ ∈ multiIdxOfSum n (M - p), multiGenChooseVec b δ • symShiftDeriv D δ) S) =
        ∑ p ∈ Finset.range (M + 1), ∑ γ ∈ multiIdxOfSum n p, ∑ δ ∈ multiIdxOfSum n (M - p),
          (multiGenChooseVec a γ * multiGenChooseVec b δ) • symShiftDeriv D (γ + δ) S := by
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
    rw [smul_smul, mul_comm, symShiftDeriv_add]
  have hRHS :
      (∑ η ∈ multiIdxOfSum n M, multiGenChooseVec (a + b) η • symShiftDeriv D η) S =
        ∑ η ∈ multiIdxOfSum n M, ∑ γ ∈ multiIdxLeCoord η,
          (multiGenChooseVec a γ * multiGenChooseVec b (η - γ)) • symShiftDeriv D η S := by
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [LinearMap.smul_apply, ← multiGenChooseVec_add, Finset.sum_smul]
  rw [hLHS, hRHS]
  let S₁ : Finset (Σ x : (Σ _ : ℕ, Fin n → ℕ), Fin n → ℕ) :=
    ((Finset.range (M + 1)).sigma (fun p => multiIdxOfSum n p)).sigma (fun pg => multiIdxOfSum n (M - pg.1))
  let S₂ : Finset (Σ _ : Fin n → ℕ, Fin n → ℕ) :=
    (multiIdxOfSum n M).sigma fun η => multiIdxLeCoord η
  have h1 :
      ∑ p ∈ Finset.range (M + 1), ∑ γ ∈ multiIdxOfSum n p, ∑ δ ∈ multiIdxOfSum n (M - p),
        (multiGenChooseVec a γ * multiGenChooseVec b δ) • symShiftDeriv D (γ + δ) S =
      ∑ x ∈ S₁, (multiGenChooseVec a x.1.2 * multiGenChooseVec b x.2) • symShiftDeriv D (x.1.2 + x.2) S := by
    dsimp only [S₁]; rw [Finset.sum_sigma, Finset.sum_sigma]
  have h2 :
      ∑ η ∈ multiIdxOfSum n M, ∑ γ ∈ multiIdxLeCoord η,
        (multiGenChooseVec a γ * multiGenChooseVec b (η - γ)) • symShiftDeriv D η S =
      ∑ y ∈ S₂, (multiGenChooseVec a y.2 * multiGenChooseVec b (y.1 - y.2)) • symShiftDeriv D y.1 S := by
    dsimp only [S₂]; rw [Finset.sum_sigma]
  rw [h1, h2]
  refine Finset.sum_bij (fun x _ => ⟨x.1.2 + x.2, x.1.2⟩) ?_ ?_ ?_ ?_
  · intro x hx
    rcases x with ⟨⟨p, γ⟩, δ⟩
    simp only [S₁, S₂, Finset.mem_sigma, Finset.mem_range, mem_multiIdxOfSum,
      mem_multiIdxLeCoord] at hx ⊢
    exact ⟨by rw [natWeight_add]; omega, fun r => by simp⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    rcases x₁ with ⟨⟨p₁, γ₁⟩, δ₁⟩
    rcases x₂ with ⟨⟨p₂, γ₂⟩, δ₂⟩
    simp only [S₁, Finset.mem_sigma, mem_multiIdxOfSum] at hx₁ hx₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    obtain ⟨hsum, hγ⟩ := heq
    subst hγ
    have hδ : δ₁ = δ₂ := add_left_cancel hsum
    subst hδ
    have hp : p₁ = p₂ := by omega
    subst hp; rfl
  · intro y hy
    rcases y with ⟨η, γ⟩
    simp only [S₁, S₂, Finset.mem_sigma, Finset.mem_range, mem_multiIdxOfSum,
      mem_multiIdxLeCoord] at hy ⊢
    obtain ⟨hη, hγ⟩ := hy
    have hle : natWeight γ ≤ natWeight η := Finset.sum_le_sum fun r _ => hγ r
    have hsub_w : natWeight (η - γ) = natWeight η - natWeight γ := by
      have hadd : η - γ + γ = η := by
        funext r; simp only [Pi.add_apply, Pi.sub_apply]; exact Nat.sub_add_cancel (hγ r)
      have := congrArg natWeight hadd
      rw [natWeight_add] at this; omega
    refine ⟨⟨⟨natWeight γ, γ⟩, η - γ⟩, ⟨⟨by dsimp only; omega, rfl⟩, by dsimp only; rw [hsub_w]; omega⟩, ?_⟩
    have hadd : γ + (η - γ) = η := by
      funext r; simp only [Pi.add_apply, Pi.sub_apply]; exact Nat.add_sub_of_le (hγ r)
    simp [hadd]
  · intro x _
    rcases x with ⟨⟨p, γ⟩, δ⟩
    have hsub : γ + δ - γ = δ := by funext r; simp
    simp [hsub]

/-- The conjugation by `ξ^a` respects the composition. For every natural number `M` the parts that lower the degree by
`M` satisfy `∑_{p ≤ M} τₚ(S ∘_{M-p} T) = ∑_{p+q+r=M} τₚ(S) ∘ᵣ τ_q(T)`. Here `τₚ` is the part of the conjugation that
lowers the degree by `p` (`symTauDrop`), and `∘ᵣ` is the part of the composition that lowers it by `r`
(`symMulDrop`). -/
theorem symTauDrop_mul (D : CommDerivFamily 𝕜 n R) (a : Fin n → 𝕜) (M : ℕ) (S T : RawSymbol n R) :
    ∑ p ∈ Finset.range (M + 1), symTauDrop D a p (symMulDrop D (M - p) S T) =
      ∑ p ∈ Finset.range (M + 1), ∑ q ∈ Finset.range (M - p + 1),
        symMulDrop D (M - p - q) (symTauDrop D a p S) (symTauDrop D a q T) := by
  -- First let `S` and `T` be the monomials `x ξ^α` and `y ξ^β`.
  have hmon : ∀ (α β : Fin n → ℤ) (x y : R),
      ∑ p ∈ Finset.range (M + 1),
          symTauDrop D a p (symMulDrop D (M - p) (AddMonoidAlgebra.single α x) (AddMonoidAlgebra.single β y)) =
        ∑ p ∈ Finset.range (M + 1), ∑ q ∈ Finset.range (M - p + 1),
          symMulDrop D (M - p - q)
            (symTauDrop D a p (AddMonoidAlgebra.single α x))
            (symTauDrop D a q (AddMonoidAlgebra.single β y)) := by
    intro α β x y
    let term (γ η : Fin n → ℕ) : RawSymbol n R :=
      AddMonoidAlgebra.single (α + β - natToInt γ - natToInt η)
        (D.iterMulti γ x * D.iterMulti η y)
    -- Expand the left side with the Leibniz rule `iterMulti_leibniz`. Its terms are multiples of `term γ η` with
    -- `|γ| + |η| = M`, where `η = τ - γ + σ`.
    have hLHS :
        ∑ p ∈ Finset.range (M + 1),
            symTauDrop D a p (symMulDrop D (M - p) (AddMonoidAlgebra.single α x) (AddMonoidAlgebra.single β y)) =
          ∑ p ∈ Finset.range (M + 1), ∑ τ ∈ multiIdxOfSum n p, ∑ σ ∈ multiIdxOfSum n (M - p),
            ∑ γ ∈ multiIdxLeCoord τ,
              (multiGenChooseVec a τ * (∏ r : Fin n, (Nat.choose (τ r) (γ r) : 𝕜)) *
                multiGenChoose (𝕜 := 𝕜) α σ) • term γ (τ - γ + σ) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      unfold symTauDrop symMulDrop
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ => ?_
      rw [symPair_single_single, map_smul, symShiftDeriv_single,
        D.iterMulti_leibniz, RawSymbol.single_sum, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun γ hγ => ?_
      rw [RawSymbol.single_nsmul, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul, smul_smul,
        ← D.iterMulti_add]
      have hle : ∀ r, γ r ≤ τ r := mem_multiIdxLeCoord.mp hγ
      have hexp : α + β - natToInt σ - natToInt τ = α + β - natToInt γ - natToInt (τ - γ + σ) := by
        funext r; simp only [Pi.add_apply, Pi.sub_apply, natToInt]; have := hle r; omega
      rw [hexp, Nat.cast_prod]
      congr 1; ring
    -- Expand the right side. Its terms are multiples of `term γ η` with `|γ| + |η| = M`, where `η = σ + δ`.
    have hRHS :
        ∑ p ∈ Finset.range (M + 1), ∑ q ∈ Finset.range (M - p + 1),
            symMulDrop D (M - p - q)
              (symTauDrop D a p (AddMonoidAlgebra.single α x))
              (symTauDrop D a q (AddMonoidAlgebra.single β y)) =
          ∑ p ∈ Finset.range (M + 1), ∑ γ ∈ multiIdxOfSum n p,
            ∑ q ∈ Finset.range (M - p + 1), ∑ δ ∈ multiIdxOfSum n q,
              ∑ σ ∈ multiIdxOfSum n (M - p - q),
                (multiGenChooseVec a γ *
                  (multiGenChooseVec a δ * multiGenChoose (𝕜 := 𝕜) (α - natToInt γ) σ)) •
                  term γ (σ + δ) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      have hinner : ∀ q ∈ Finset.range (M - p + 1),
          symMulDrop D (M - p - q)
              (symTauDrop D a p (AddMonoidAlgebra.single α x))
              (symTauDrop D a q (AddMonoidAlgebra.single β y)) =
            ∑ γ ∈ multiIdxOfSum n p, ∑ δ ∈ multiIdxOfSum n q,
              ∑ σ ∈ multiIdxOfSum n (M - p - q),
                (multiGenChooseVec a γ *
                  (multiGenChooseVec a δ * multiGenChoose (𝕜 := 𝕜) (α - natToInt γ) σ)) •
                  term γ (σ + δ) := by
        intro q _
        unfold symTauDrop symMulDrop
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, symShiftDeriv_single]
        have hbil : ∀ (σ : Fin n → ℕ),
            symPair D σ
              (∑ γ ∈ multiIdxOfSum n p, multiGenChooseVec a γ •
                AddMonoidAlgebra.single (α - natToInt γ) (D.iterMulti γ x))
              (∑ δ ∈ multiIdxOfSum n q, multiGenChooseVec a δ •
                AddMonoidAlgebra.single (β - natToInt δ) (D.iterMulti δ y)) =
            ∑ γ ∈ multiIdxOfSum n p, ∑ δ ∈ multiIdxOfSum n q,
              (multiGenChooseVec a γ *
                (multiGenChooseVec a δ * multiGenChoose (𝕜 := 𝕜) (α - natToInt γ) σ)) •
                term γ (σ + δ) := by
          intro σ
          change symPairBilin D σ _ _ = _
          simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
          change multiGenChooseVec a δ • (multiGenChooseVec a γ •
            symPair D σ (AddMonoidAlgebra.single (α - natToInt γ) (D.iterMulti γ x))
              (AddMonoidAlgebra.single (β - natToInt δ) (D.iterMulti δ y))) = _
          dsimp only [term]
          rw [symPair_single_single, smul_smul, smul_smul, ← D.iterMulti_add, natToInt_add]
          have hexp : α - natToInt γ + (β - natToInt δ) - natToInt σ =
              α + β - natToInt γ - (natToInt σ + natToInt δ) := by abel
          rw [hexp]
          congr 1; ring
        simp_rw [hbil]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun γ _ => Finset.sum_comm
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    -- Both sides are equal to the sum `MID` over the pairs `(γ, η)` with `|γ| + |η| = M`.
    let MID : RawSymbol n R :=
      ∑ p ∈ Finset.range (M + 1), ∑ γ ∈ multiIdxOfSum n p, ∑ η ∈ multiIdxOfSum n (M - p),
        (multiGenChooseVec a γ * multiGenChooseVec (fun r => a r + (α r : 𝕜) - (γ r : 𝕜)) η) • term γ η
    have hLHS_eq_MID :
        ∑ p ∈ Finset.range (M + 1), ∑ τ ∈ multiIdxOfSum n p, ∑ σ ∈ multiIdxOfSum n (M - p),
          ∑ γ ∈ multiIdxLeCoord τ,
            (multiGenChooseVec a τ * (∏ r : Fin n, (Nat.choose (τ r) (γ r) : 𝕜)) *
              multiGenChoose (𝕜 := 𝕜) α σ) • term γ (τ - γ + σ) = MID := by
      -- Expand `MID` with `multiGenChooseVec_add` and `multiGenChooseVec_mul_choose`.
      have hMID_exp : MID =
          ∑ p ∈ Finset.range (M + 1), ∑ γ ∈ multiIdxOfSum n p, ∑ η ∈ multiIdxOfSum n (M - p),
            ∑ μ ∈ multiIdxLeCoord η,
              (multiGenChooseVec a (γ + μ) * (∏ r : Fin n, (Nat.choose (γ r + μ r) (γ r) : 𝕜)) *
                multiGenChoose (𝕜 := 𝕜) α (η - μ)) • term γ η := by
        dsimp only [MID]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun γ _ =>
          Finset.sum_congr rfl fun η _ => ?_
        have hcv : multiGenChooseVec (fun r => a r + (α r : 𝕜) - (γ r : 𝕜)) η =
            ∑ μ ∈ multiIdxLeCoord η,
              multiGenChooseVec (fun r => a r - (γ r : 𝕜)) μ * multiGenChoose (𝕜 := 𝕜) α (η - μ) := by
          unfold multiGenChoose
          rw [multiGenChooseVec_add]
          congr 1; funext r; simp only [Pi.add_apply]; ring
        rw [hcv, Finset.mul_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [← mul_assoc, ← multiGenChooseVec_mul_choose]
      rw [hMID_exp]
      -- The bijection of the index sets is the one from the proof of `symMulDrop_assoc`.
      let S₁ : Finset (Σ x : (Σ _ : ℕ, Fin n → ℕ), Σ _ : Fin n → ℕ, Fin n → ℕ) :=
        ((Finset.range (M + 1)).sigma (fun p => multiIdxOfSum n p)).sigma
          (fun pt => (multiIdxOfSum n (M - pt.1)).sigma (fun _ => multiIdxLeCoord pt.2))
      let S₂ : Finset (Σ x : (Σ _ : ℕ, Fin n → ℕ), Σ _ : Fin n → ℕ, Fin n → ℕ) :=
        ((Finset.range (M + 1)).sigma (fun p => multiIdxOfSum n p)).sigma
          (fun pg => (multiIdxOfSum n (M - pg.1)).sigma (fun η => multiIdxLeCoord η))
      have hS₁ :
          ∑ p ∈ Finset.range (M + 1), ∑ τ ∈ multiIdxOfSum n p, ∑ σ ∈ multiIdxOfSum n (M - p),
            ∑ γ ∈ multiIdxLeCoord τ,
              (multiGenChooseVec a τ * (∏ r : Fin n, (Nat.choose (τ r) (γ r) : 𝕜)) *
                multiGenChoose (𝕜 := 𝕜) α σ) • term γ (τ - γ + σ) =
          ∑ y ∈ S₁,
            (multiGenChooseVec a y.1.2 * (∏ r : Fin n, (Nat.choose (y.1.2 r) (y.2.2 r) : 𝕜)) *
              multiGenChoose (𝕜 := 𝕜) α y.2.1) • term y.2.2 (y.1.2 - y.2.2 + y.2.1) := by
        dsimp only [S₁]; rw [Finset.sum_sigma, Finset.sum_sigma]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun τ _ => by rw [Finset.sum_sigma]
      have hS₂ :
          ∑ p ∈ Finset.range (M + 1), ∑ γ ∈ multiIdxOfSum n p, ∑ η ∈ multiIdxOfSum n (M - p),
            ∑ μ ∈ multiIdxLeCoord η,
              (multiGenChooseVec a (γ + μ) * (∏ r : Fin n, (Nat.choose (γ r + μ r) (γ r) : 𝕜)) *
                multiGenChoose (𝕜 := 𝕜) α (η - μ)) • term γ η =
          ∑ x ∈ S₂,
            (multiGenChooseVec a (x.1.2 + x.2.2) *
              (∏ r : Fin n, (Nat.choose (x.1.2 r + x.2.2 r) (x.1.2 r) : 𝕜)) *
              multiGenChoose (𝕜 := 𝕜) α (x.2.1 - x.2.2)) • term x.1.2 x.2.1 := by
        dsimp only [S₂]; rw [Finset.sum_sigma, Finset.sum_sigma]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun γ _ => by rw [Finset.sum_sigma]
      rw [hS₁, hS₂]
      symm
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
          have := congrArg natWeight hadd; rw [natWeight_add] at this; omega
        exact ⟨⟨by rw [natWeight_add]; omega, trivial⟩, ⟨by rw [hsub_w, natWeight_add]; omega, fun r => by simp⟩⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        rcases x₁ with ⟨⟨p₁, γ₁⟩, ⟨η₁, μ₁⟩⟩
        rcases x₂ with ⟨⟨p₂, γ₂⟩, ⟨η₂, μ₂⟩⟩
        simp only [S₂, Finset.mem_sigma, mem_multiIdxOfSum, mem_multiIdxLeCoord] at hx₁ hx₂
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        obtain ⟨⟨_, hτ⟩, ⟨hσ, hγ⟩⟩ := heq
        subst hγ
        have hμ : μ₁ = μ₂ := add_left_cancel hτ
        subst hμ
        have hη : η₁ = η₂ := by
          funext r
          have h1 := hx₁.2.2 r; have h2 := hx₂.2.2 r
          have h3 := congrFun hσ r; simp only [Pi.sub_apply] at h3; omega
        subst hη
        have hp : p₁ = p₂ := by omega
        subst hp; rfl
      · intro y hy
        rcases y with ⟨⟨p, τ⟩, ⟨σ, γ⟩⟩
        simp only [S₁, S₂, Finset.mem_sigma, Finset.mem_range, mem_multiIdxOfSum,
          mem_multiIdxLeCoord] at hy ⊢
        obtain ⟨⟨hp, hτ⟩, ⟨hσ, hγ⟩⟩ := hy
        have hγ_le : natWeight γ ≤ natWeight τ := Finset.sum_le_sum fun r _ => hγ r
        have hsub_w : natWeight (τ - γ) = natWeight τ - natWeight γ := by
          have hadd : τ - γ + γ = τ := by
            funext r; simp only [Pi.add_apply, Pi.sub_apply]; exact Nat.sub_add_cancel (hγ r)
          have := congrArg natWeight hadd; rw [natWeight_add] at this; omega
        refine ⟨⟨⟨natWeight γ, γ⟩, ⟨τ - γ + σ, τ - γ⟩⟩,
          ⟨⟨by dsimp only; omega, rfl⟩, ⟨by dsimp only; rw [natWeight_add, hsub_w]; omega, fun r => by simp⟩⟩, ?_⟩
        have hsum1 : γ + (τ - γ) = τ := by
          funext r; simp only [Pi.add_apply, Pi.sub_apply]; exact Nat.add_sub_of_le (hγ r)
        have hsub2 : τ - γ + σ - (τ - γ) = σ := by
          funext r; simp only [Pi.add_apply, Pi.sub_apply]; omega
        simp [hsum1, hsub2, hτ]
      · intro x hx
        rcases x with ⟨⟨p, γ⟩, ⟨η, μ⟩⟩
        simp only [S₂, Finset.mem_sigma, mem_multiIdxLeCoord] at hx
        have h1 : γ + μ - γ + (η - μ) = η := by
          funext r; simp only [Pi.add_apply, Pi.sub_apply]; have := hx.2.2 r; omega
        simp only [Pi.add_apply, h1]
    have hRHS_eq_MID :
        ∑ p ∈ Finset.range (M + 1), ∑ γ ∈ multiIdxOfSum n p,
          ∑ q ∈ Finset.range (M - p + 1), ∑ δ ∈ multiIdxOfSum n q,
            ∑ σ ∈ multiIdxOfSum n (M - p - q),
              (multiGenChooseVec a γ *
                (multiGenChooseVec a δ * multiGenChoose (𝕜 := 𝕜) (α - natToInt γ) σ)) •
                term γ (σ + δ) = MID := by
      dsimp only [MID]
      refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun γ _ => ?_
      have hM_exp :
          ∑ η ∈ multiIdxOfSum n (M - p),
            (multiGenChooseVec a γ * multiGenChooseVec (fun r => a r + (α r : 𝕜) - (γ r : 𝕜)) η) • term γ η =
          ∑ η ∈ multiIdxOfSum n (M - p), ∑ δ ∈ multiIdxLeCoord η,
            (multiGenChooseVec a γ *
              (multiGenChooseVec a δ * multiGenChoose (𝕜 := 𝕜) (α - natToInt γ) (η - δ))) • term γ η := by
        refine Finset.sum_congr rfl fun η _ => ?_
        have hcv : multiGenChooseVec (fun r => a r + (α r : 𝕜) - (γ r : 𝕜)) η =
            ∑ δ ∈ multiIdxLeCoord η,
              multiGenChooseVec a δ * multiGenChoose (𝕜 := 𝕜) (α - natToInt γ) (η - δ) := by
          unfold multiGenChoose
          rw [multiGenChooseVec_add]
          congr 1; funext r
          simp only [Pi.add_apply, Pi.sub_apply, natToInt, Int.cast_sub, Int.cast_natCast]; ring
        rw [hcv, Finset.mul_sum, Finset.sum_smul]
      rw [hM_exp]
      let T₁ : Finset (Σ x : (Σ _ : ℕ, Fin n → ℕ), Fin n → ℕ) :=
        ((Finset.range (M - p + 1)).sigma (fun q => multiIdxOfSum n q)).sigma
          (fun qd => multiIdxOfSum n (M - p - qd.1))
      let T₂ : Finset (Σ _ : Fin n → ℕ, Fin n → ℕ) :=
        (multiIdxOfSum n (M - p)).sigma fun η => multiIdxLeCoord η
      have hT₁ :
          ∑ q ∈ Finset.range (M - p + 1), ∑ δ ∈ multiIdxOfSum n q,
            ∑ σ ∈ multiIdxOfSum n (M - p - q),
              (multiGenChooseVec a γ *
                (multiGenChooseVec a δ * multiGenChoose (𝕜 := 𝕜) (α - natToInt γ) σ)) •
                term γ (σ + δ) =
          ∑ x ∈ T₁,
            (multiGenChooseVec a γ *
              (multiGenChooseVec a x.1.2 * multiGenChoose (𝕜 := 𝕜) (α - natToInt γ) x.2)) •
              term γ (x.2 + x.1.2) := by
        dsimp only [T₁]; rw [Finset.sum_sigma, Finset.sum_sigma]
      have hT₂ :
          ∑ η ∈ multiIdxOfSum n (M - p), ∑ δ ∈ multiIdxLeCoord η,
            (multiGenChooseVec a γ *
              (multiGenChooseVec a δ * multiGenChoose (𝕜 := 𝕜) (α - natToInt γ) (η - δ))) • term γ η =
          ∑ y ∈ T₂,
            (multiGenChooseVec a γ *
              (multiGenChooseVec a y.2 * multiGenChoose (𝕜 := 𝕜) (α - natToInt γ) (y.1 - y.2))) •
              term γ y.1 := by
        dsimp only [T₂]; rw [Finset.sum_sigma]
      rw [hT₁, hT₂]
      refine Finset.sum_bij (fun x _ => ⟨x.2 + x.1.2, x.1.2⟩) ?_ ?_ ?_ ?_
      · intro x hx
        rcases x with ⟨⟨q, δ⟩, σ⟩
        simp only [T₁, T₂, Finset.mem_sigma, Finset.mem_range, mem_multiIdxOfSum,
          mem_multiIdxLeCoord] at hx ⊢
        exact ⟨by rw [natWeight_add]; omega, fun r => by simp⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        rcases x₁ with ⟨⟨q₁, δ₁⟩, σ₁⟩
        rcases x₂ with ⟨⟨q₂, δ₂⟩, σ₂⟩
        simp only [T₁, Finset.mem_sigma, mem_multiIdxOfSum] at hx₁ hx₂
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        obtain ⟨hsum, hδ⟩ := heq
        subst hδ
        have hσ : σ₁ = σ₂ := add_right_cancel hsum
        subst hσ
        have hq : q₁ = q₂ := by omega
        subst hq; rfl
      · intro y hy
        rcases y with ⟨η, δ⟩
        simp only [T₁, T₂, Finset.mem_sigma, Finset.mem_range, mem_multiIdxOfSum,
          mem_multiIdxLeCoord] at hy ⊢
        obtain ⟨hη, hδ⟩ := hy
        have hle : natWeight δ ≤ natWeight η := Finset.sum_le_sum fun r _ => hδ r
        have hsub_w : natWeight (η - δ) = natWeight η - natWeight δ := by
          have hadd : η - δ + δ = η := by
            funext r; simp only [Pi.add_apply, Pi.sub_apply]; exact Nat.sub_add_cancel (hδ r)
          have := congrArg natWeight hadd; rw [natWeight_add] at this; omega
        refine ⟨⟨⟨natWeight δ, δ⟩, η - δ⟩, ⟨⟨by dsimp only; omega, rfl⟩, by dsimp only; rw [hsub_w]; omega⟩, ?_⟩
        have hadd : η - δ + δ = η := by
          funext r; simp only [Pi.add_apply, Pi.sub_apply]; exact Nat.sub_add_cancel (hδ r)
        simp [hadd]
      · intro x _
        rcases x with ⟨⟨q, δ⟩, σ⟩
        have hsub : σ + δ - δ = σ := by funext r; simp
        simp [hsub]
    rw [hLHS, hRHS, hLHS_eq_MID, hRHS_eq_MID]
  -- The general case follows, because both sides are linear in `S` and in `T`.
  rw [← RawSymbol.sum_single S, ← RawSymbol.sum_single T]
  have hL :
      ∑ p ∈ Finset.range (M + 1),
          symTauDrop D a p (symMulDrop D (M - p) (∑ α ∈ S.coeff.support, AddMonoidAlgebra.single α (S.coeff α))
            (∑ β ∈ T.coeff.support, AddMonoidAlgebra.single β (T.coeff β))) =
        ∑ α ∈ S.coeff.support, ∑ β ∈ T.coeff.support, ∑ p ∈ Finset.range (M + 1),
          symTauDrop D a p (symMulDrop D (M - p) (AddMonoidAlgebra.single α (S.coeff α))
            (AddMonoidAlgebra.single β (T.coeff β))) := by
    have hstep : ∀ p ∈ Finset.range (M + 1),
        symTauDrop D a p (symMulDrop D (M - p) (∑ α ∈ S.coeff.support, AddMonoidAlgebra.single α (S.coeff α))
            (∑ β ∈ T.coeff.support, AddMonoidAlgebra.single β (T.coeff β))) =
          ∑ α ∈ S.coeff.support, ∑ β ∈ T.coeff.support,
            symTauDrop D a p (symMulDrop D (M - p) (AddMonoidAlgebra.single α (S.coeff α))
              (AddMonoidAlgebra.single β (T.coeff β))) := by
      intro p _
      change symTauDrop D a p (symMulDropBilin D (M - p) _ _) = _
      simp only [map_sum, LinearMap.sum_apply]
      rw [Finset.sum_comm]; rfl
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
  have hR :
      ∑ p ∈ Finset.range (M + 1), ∑ q ∈ Finset.range (M - p + 1),
          symMulDrop D (M - p - q)
            (symTauDrop D a p (∑ α ∈ S.coeff.support, AddMonoidAlgebra.single α (S.coeff α)))
            (symTauDrop D a q (∑ β ∈ T.coeff.support, AddMonoidAlgebra.single β (T.coeff β))) =
        ∑ α ∈ S.coeff.support, ∑ β ∈ T.coeff.support,
          ∑ p ∈ Finset.range (M + 1), ∑ q ∈ Finset.range (M - p + 1),
            symMulDrop D (M - p - q)
              (symTauDrop D a p (AddMonoidAlgebra.single α (S.coeff α)))
              (symTauDrop D a q (AddMonoidAlgebra.single β (T.coeff β))) := by
    have hstep : ∀ p ∈ Finset.range (M + 1),
        ∑ q ∈ Finset.range (M - p + 1),
            symMulDrop D (M - p - q)
              (symTauDrop D a p (∑ α ∈ S.coeff.support, AddMonoidAlgebra.single α (S.coeff α)))
              (symTauDrop D a q (∑ β ∈ T.coeff.support, AddMonoidAlgebra.single β (T.coeff β))) =
          ∑ α ∈ S.coeff.support, ∑ β ∈ T.coeff.support,
            ∑ q ∈ Finset.range (M - p + 1),
              symMulDrop D (M - p - q)
                (symTauDrop D a p (AddMonoidAlgebra.single α (S.coeff α)))
                (symTauDrop D a q (AddMonoidAlgebra.single β (T.coeff β))) := by
      intro p _
      have hinner : ∀ q ∈ Finset.range (M - p + 1),
          symMulDrop D (M - p - q)
              (symTauDrop D a p (∑ α ∈ S.coeff.support, AddMonoidAlgebra.single α (S.coeff α)))
              (symTauDrop D a q (∑ β ∈ T.coeff.support, AddMonoidAlgebra.single β (T.coeff β))) =
            ∑ α ∈ S.coeff.support, ∑ β ∈ T.coeff.support,
              symMulDrop D (M - p - q)
                (symTauDrop D a p (AddMonoidAlgebra.single α (S.coeff α)))
                (symTauDrop D a q (AddMonoidAlgebra.single β (T.coeff β))) := by
        intro q _
        change symMulDropBilin D (M - p - q) _ _ = _
        simp only [map_sum, LinearMap.sum_apply]
        rw [Finset.sum_comm]; rfl
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
  rw [hL, hR]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => hmon α β (S.coeff α) (T.coeff β)

end SymbolOperators

end VertexAlgebraTools
