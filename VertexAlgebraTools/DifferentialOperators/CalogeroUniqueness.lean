module

public import VertexAlgebraTools.DifferentialOperators.CalogeroHamiltonians
public import VertexAlgebraTools.Series.InverseDifferences

import VertexAlgebraTools.DifferentialOperators.MatrixUniqueness

/-!
# Uniqueness of the operators that commute with a Calogero Hamiltonian

An operator `A ∂^λ` with `A = 1 + ⋯` is *normalized* if the coefficient of `∂^(-s)` in `A` is a homogeneous polynomial
of degree `|s| = s₁ + ⋯ + sₙ` in the inverse differences `1/(xᵢ - xⱼ)` (`IsNormalized`).

`eq_of_commutesWith`: for given exponents `λ₁, …, λₙ` at most one normalized operator commutes with the Hamiltonian
`∑ᵢ eᵢ ∂ᵢ² - ∑_{i≠j} cᵢⱼ (xᵢ - xⱼ)⁻²`, if the `eᵢ` are invertible. The couplings `cᵢⱼ` are arbitrary. This is the case
of matrices of size one in the theorem of `VertexAlgebraTools.DifferentialOperators.MatrixUniqueness`, where the proof
is explained.

*Sources.* For differential operators and equal particles see P. Etingof and V. Ginzburg, *Symplectic reflection
algebras, Calogero-Moser space, and deformed Harish-Chandra homomorphism*, arXiv:math/0011114v6, Section 1, before
Theorem 1.17. Their Lemma 14.6 on symbols that are constant along the free motion has another proof here. For
pseudo-differential operators that intertwine two representations of an algebra which contains the Hamiltonian the
uniqueness is stated in D. Gaiotto and K. Zeng, arXiv:2603.08783v2, Section 3.3, after (3.26).
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Calogero

open PsiDS

variable {𝕜 : Type*} [CommRing 𝕜] {n : ℕ}

/-! ### Polynomials in the inverse differences -/

/-- An iterated derivative raises the degree by its order. -/
theorem iterMulti_mem_invSpan (r : Fin n → ℕ) : ∀ {d : ℕ} {f : ConfigRing n 𝕜}, f ∈ invSpan 𝕜 n ^ d →
    (CommDerivFamily.configRing n 𝕜).iterMulti r f ∈ invSpan 𝕜 n ^ (d + natWeight r) := by
  obtain ⟨m, hm⟩ : ∃ m, natWeight r = m := ⟨_, rfl⟩
  induction m generalizing r with
  | zero =>
    intro d f hf
    rw [natWeight_eq_zero_iff] at hm
    subst hm
    rwa [CommDerivFamily.iterMulti_zero, natWeight_zero, add_zero]
  | succ m ih =>
    intro d f hf
    obtain ⟨i, hi⟩ : ∃ i, r i ≠ 0 := by
      by_contra! h
      rw [natWeight_eq_zero_iff.mpr (funext h)] at hm
      omega
    have h1 : r = (r - Pi.single i 1) + Pi.single i 1 := funext fun j => by
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [Pi.single_eq_of_ne hj]
    have h2 : natWeight (r - Pi.single i 1) = m := by
      have := congrArg natWeight h1
      rw [natWeight_add, natWeight_single] at this
      omega
    rw [h1, CommDerivFamily.iterMulti_add, CommDerivFamily.iterMulti_single_one, natWeight_add, natWeight_single, h2,
      show d + (m + 1) = d + 1 + m by omega, ← h2]
    exact ih _ h2 (pderiv_mem_invSpan i hf)

variable [Algebra ℚ 𝕜]

/-! ### Normalized operators -/

/-- **Normalized operators** `A = 1 + ∑_{s≠0} Jₛ ∂₁^(-s₁) ⋯ ∂ₙ^(-sₙ)`: the coefficient `Jₛ` is a homogeneous polynomial
of degree `s₁ + ⋯ + sₙ` in the inverse differences `1/(xᵢ - xⱼ)`. -/
structure IsNormalized (A : MultivarPsiDO n 𝕜) : Prop where
  /-- There are no positive powers of the derivatives. -/
  nonPos : NonPos A
  /-- The leading coefficient is one. -/
  leading : coeffFam A 0 = 1
  /-- The coefficient of `∂^(-s)` is a homogeneous polynomial of degree `|s|` in the inverse differences. -/
  mem : ∀ s, coeffFam A s ∈ invSpan 𝕜 n ^ natWeight s

omit [Algebra ℚ 𝕜] in
/-- The operator `1` is normalized. -/
theorem isNormalized_one : IsNormalized (1 : MultivarPsiDO n 𝕜) := by
  have h (s : Fin n → ℕ) : coeffFam (1 : MultivarPsiDO n 𝕜) s = if s = 0 then 1 else 0 := by
    unfold coeffFam
    rw [coeffMono_one]
    refine if_congr ⟨fun h => funext fun i => ?_, fun h => ?_⟩ rfl rfl
    · have h1 : -(s i : ℤ) = 0 := congrFun h i
      change s i = 0
      omega
    · rw [h]; funext i; simp
  refine ⟨fun β k hk => ?_, by rw [h, ite_eq_left rfl], fun s => ?_⟩
  · rw [coeffMono_one, ite_eq_right]
    rintro rfl
    exact lt_irrefl _ hk
  · rw [h]
    split
    · rename_i hs
      rw [hs, natWeight_zero, pow_zero]
      exact Submodule.one_le.mp le_rfl
    · exact zero_mem _

/-- The leading coefficient of a composition. -/
theorem coeffFam_mul_tauVec_zero {A B : MultivarPsiDO n 𝕜} (hA : NonPos A) (hB : NonPos B) (lam : Fin n → 𝕜) :
    coeffFam (A * tauVec lam B) 0 = coeffFam A 0 * coeffFam B 0 := by
  have h0 : multiIdxLeCoord (0 : Fin n → ℕ) = {0} := by
    ext a
    rw [mem_multiIdxLeCoord, Finset.mem_singleton]
    exact ⟨fun h => funext fun i => Nat.le_zero.mp (h i), fun h i => by rw [h]⟩
  have h1 : (0 : Fin n → ℕ) - 0 = 0 := rfl
  rw [coeffFam_mul_tauVec hA hB, h0, Finset.sum_singleton, h1, h0, Finset.sum_singleton, multiGenChooseVec_zero,
    one_smul, CommDerivFamily.iterMulti_zero, h1]

/-- If the coefficients of two operators are homogeneous polynomials in the inverse differences, of the degree of the
index, then the same holds for their composition. -/
theorem coeffFam_mul_tauVec_mem {A B : MultivarPsiDO n 𝕜} (hA : NonPos A) (hB : NonPos B)
    (hA' : ∀ s, coeffFam A s ∈ invSpan 𝕜 n ^ natWeight s)
    (hB' : ∀ s, coeffFam B s ∈ invSpan 𝕜 n ^ natWeight s) (lam : Fin n → 𝕜) (s : Fin n → ℕ) :
    coeffFam (A * tauVec lam B) s ∈ invSpan 𝕜 n ^ natWeight s := by
  rw [coeffFam_mul_tauVec hA hB]
  refine sum_mem fun a ha => sum_mem fun r hr => Submodule.smul_mem _ _ ?_
  rw [mem_multiIdxLeCoord] at ha hr
  have h1 := natWeight_sub ha
  have h2 := natWeight_sub hr
  rw [show natWeight s = natWeight a + (natWeight (s - a - r) + natWeight r) by omega, pow_add]
  exact Submodule.mul_mem_mul (hA' a) (iterMulti_mem_invSpan r (hB' _))

/-- **The composition of normalized operators is normalized.** -/
theorem IsNormalized.comp {A B : MultivarPsiDO n 𝕜} (hA : IsNormalized A) (hB : IsNormalized B) (lam : Fin n → 𝕜) :
    IsNormalized (A * tauVec lam B) where
  nonPos := NonPos.mul hA.nonPos (NonPos.tauVec hB.nonPos lam)
  leading := by rw [coeffFam_mul_tauVec_zero hA.nonPos hB.nonPos, hA.leading, hB.leading, one_mul]
  mem := coeffFam_mul_tauVec_mem hA.nonPos hB.nonPos hA.mem hB.mem lam

/-! ### The uniqueness theorem -/

/-- **Uniqueness.** At most one normalized operator with the exponents `λ₁, …, λₙ` commutes with the Hamiltonian
`∑ᵢ eᵢ ∂ᵢ² - ∑_{i≠j} cᵢⱼ (xᵢ - xⱼ)⁻²`, if all `eᵢ` are invertible. -/
theorem eq_of_commutesWith {e lam : Fin n → 𝕜} {c : Fin n → Fin n → 𝕜} (he : ∀ i, IsUnit (e i))
    {A B : MultivarPsiDO n 𝕜} (hA : IsNormalized A) (hB : IsNormalized B)
    (h : CommutesWith (hamiltonian e c) lam A) (h' : CommutesWith (hamiltonian e c) lam B) : A = B := by
  -- the case of matrices of size one
  let M (A : MultivarPsiDO n 𝕜) : Matrix Unit Unit (MultivarPsiDO n 𝕜) := Matrix.of fun _ _ => A
  have hM {A : MultivarPsiDO n 𝕜} (hA : IsNormalized A) : IsNormalizedMatrix (M A) :=
    ⟨fun _ _ => hA.nonPos, fun _ _ => hA.leading.trans (ite_eq_left (Subsingleton.elim _ _)).symm, fun _ _ => hA.mem⟩
  have hH : matrixSecondOrder e (Matrix.of fun _ _ => potential c) = M (hamiltonian e c) := by
    ext x y : 2
    simp [M, hamiltonian, matrixSecondOrder]
  have hc {A : MultivarPsiDO n 𝕜} (h : CommutesWith (hamiltonian e c) lam A) :
      MatrixCommutesWith (M (hamiltonian e c)) lam (M A) := Matrix.ext fun x y => by
    simpa [M, Matrix.mul_apply, CommutesWith] using h
  have h1 := eq_of_matrixCommutesWith he _ (hM hA) (hM hB) (hH ▸ hc h) (hH ▸ hc h')
  exact congrFun (congrFun h1 ()) ()

end VertexAlgebraTools.Calogero
