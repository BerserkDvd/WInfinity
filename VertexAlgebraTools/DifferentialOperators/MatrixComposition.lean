module

public import VertexAlgebraTools.DifferentialOperators.MatrixUniqueness

import VertexAlgebraTools.DifferentialOperators.CalogeroUniqueness

/-!
# Composition of matrices of pseudo-differential operators

Let `A` and `B` be matrices of pseudo-differential operators in the variables `z₀, …, z_{n-1}`, together with exponents
`λ` and `μ`. They stand for the operators `A ∂^λ` and `B ∂^μ`. The composition of these is `C ∂^{λ+μ}` with
`C = A (∂^λ B ∂^(-λ))`, in Lean `A * B.map (tauVec lam)`.

* `MatrixCommutesWith.comp`: if `A ∂^λ` and `B ∂^μ` commute with a matrix `H`, so does their composition.
* `IsNormalizedMatrix.comp`: the composition of normalized matrices is normalized.
* `matrixCommutesWith_one`, `isNormalizedMatrix_one`: the identity matrix with the exponents zero.
* `leftComposition A λ`: the composition with `A ∂^λ` from the left, as a linear map `m`. For a normalized matrix `A`
  the coefficient of `∏ᵢ ∂ᵢ^(-sᵢ)` in `(m - 1)^j(1)` vanishes for `s₀ + ⋯ + s_{n-1} < j`
  (`IsNormalizedMatrix.coeffFam_leftComposition_sub_one_pow`). So in the binomial theorem for the `N`-fold composition
  `m^N(1)` only the terms with `j ≤ s₀ + ⋯ + s_{n-1}` contribute to this coefficient
  (`IsNormalizedMatrix.coeffFam_leftComposition_pow`).

For normalized matrices the coefficients of `C` are sums of products of a coefficient of `A` with a derivative of a
coefficient of `B`. A derivative of a homogeneous polynomial in the inverse differences `1/(zᵢ - zⱼ)` is a homogeneous
polynomial, and every derivative raises the degree by one.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open PsiDS Calogero
open Finset (range)

variable {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ} {m : Type*} [Fintype m]

/-- **The composition of matrices that commute with `H` commutes with `H`.** -/
theorem MatrixCommutesWith.comp {H A B : Matrix m m (MultivarPsiDO n R)} {lam mu : Fin n → R}
    (hA : MatrixCommutesWith H lam A) (hB : MatrixCommutesWith H mu B) :
    MatrixCommutesWith H (lam + mu) (A * B.map (tauVec lam)) := by
  have h (P Q : Matrix m m (MultivarPsiDO n R)) : (P * Q).map (tauVec lam) = P.map (tauVec lam) * Q.map (tauVec lam) :=
    Matrix.map_mul
  have h1 : (H.map (tauVec mu)).map (tauVec lam) = H.map (tauVec (lam + mu)) := Matrix.ext fun x y => by
    simp only [Matrix.map_apply, tauVec_comp]
  unfold MatrixCommutesWith at *
  rw [← mul_assoc, hA, mul_assoc, ← h, hB, h, h1, mul_assoc]

/-! ### Normalized matrices -/

variable [DecidableEq m]

/-- The identity matrix with the exponents zero commutes with every matrix. -/
theorem matrixCommutesWith_one (H : Matrix m m (MultivarPsiDO n R)) : MatrixCommutesWith H 0 1 := by
  have h : H.map (tauVec 0) = H := Matrix.ext fun x y => by rw [Matrix.map_apply, tauVec_zero]
  rw [MatrixCommutesWith, h, one_mul, mul_one]

omit [Algebra ℚ R] [Fintype m] in
/-- The identity matrix is normalized. -/
theorem isNormalizedMatrix_one : IsNormalizedMatrix (1 : Matrix m m (MultivarPsiDO n R)) := by
  have h := isNormalized_one (n := n) (𝕜 := R)
  have h0 (α : Fin n → ℤ) : (0 : MultivarPsiDO n R).coeffMono α = 0 := coeffMono_zero α
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y s => ?_⟩ <;> rw [Matrix.one_apply] <;> split_ifs
  · exact h.nonPos
  · exact fun β _ _ => h0 β
  · exact h.leading
  · exact h0 _
  · exact h.mem s
  · exact (congrArg (· ∈ invSpan R n ^ natWeight s) (h0 _)).mpr (zero_mem _)

/-- **The composition of normalized matrices is normalized.** -/
theorem IsNormalizedMatrix.comp {A B : Matrix m m (MultivarPsiDO n R)} (hA : IsNormalizedMatrix A)
    (hB : IsNormalizedMatrix B) (lam : Fin n → R) : IsNormalizedMatrix (A * B.map (tauVec lam)) := by
  have h (x y : m) (s : Fin n → ℕ) : coeffFam ((A * B.map (tauVec lam)) x y) s =
      ∑ z, coeffFam (A x z * tauVec lam (B z y)) s := coeffMono_sum _ _ _
  refine ⟨fun x y β k hk => ?_, fun x y => ?_, fun x y s => ?_⟩
  · refine (coeffMono_sum _ _ _).trans (Finset.sum_eq_zero fun z _ => ?_)
    exact (NonPos.mul (hA.nonPos x z) (NonPos.tauVec (hB.nonPos z y) lam)) β k hk
  · rw [h, Finset.sum_congr rfl fun z _ => coeffFam_mul_tauVec_zero (hA.nonPos x z) (hB.nonPos z y) lam]
    simp only [hA.leading, hB.leading, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · rw [h]
    exact sum_mem fun z _ =>
      coeffFam_mul_tauVec_mem (hA.nonPos x z) (hB.nonPos z y) (hA.mem x z) (hB.mem z y) lam s

/-! ### Iterated compositions -/

section LeftComposition

variable {ι : Type*} [Fintype ι]

/-- **Composition with `A ∂^λ` from the left**, for a matrix `A` of pseudo-differential operators in `n` variables and
exponents `λ₀, …, λ_{n-1}`: the linear map `X ↦ A (∂^λ X ∂^(-λ))`. For all exponents `μ` the composition of `A ∂^λ`
and `X ∂^μ` is `A (∂^λ X ∂^(-λ)) ∂^{λ+μ}`. -/
def leftComposition (A : Matrix ι ι (MultivarPsiDO n R)) (lam : Fin n → R) :
    Module.End R (Matrix ι ι (MultivarPsiDO n R)) where
  toFun X := A * X.map (tauVec lam)
  map_add' X Y := by rw [Matrix.map_add _ (map_add _), mul_add]
  map_smul' r X := by rw [Matrix.map_smul _ r (map_smul _ r), Matrix.mul_smul]; rfl

/-- The definition of the composition from the left. -/
theorem leftComposition_apply (A X : Matrix ι ι (MultivarPsiDO n R)) (lam : Fin n → R) :
    leftComposition A lam X = A * X.map (tauVec lam) := rfl

variable [DecidableEq ι] {A : Matrix ι ι (MultivarPsiDO n R)}

/-- Let `m` be the composition with `A ∂^λ` from the left, where `A` is normalized. If `X` contains no positive powers
of the derivatives, neither does `(m - 1)(X)`. -/
private theorem nonPos_leftComposition_sub_one (hA : IsNormalizedMatrix A) (lam : Fin n → R)
    {X : Matrix ι ι (MultivarPsiDO n R)} (hX : ∀ a b, NonPos (X a b)) (a b : ι) :
    NonPos ((leftComposition A lam - 1) X a b) := fun β k hk => by
  have h : (leftComposition A lam X a b).coeffMono β = 0 := (coeffMono_sum _ _ _).trans (Finset.sum_eq_zero fun z _ =>
    NonPos.mul (hA.nonPos a z) (NonPos.tauVec (hX z b) lam) β k hk)
  refine (coeffMono_sub _ _ _).trans ?_
  rw [h, zero_sub, neg_eq_zero]
  exact hX a b β k hk

/-- Let `m` be the composition with `A ∂^λ` from the left, where `A` is normalized. If the coefficients of `X` with the
indices `|s| < d` vanish, then those of `(m - 1)(X)` with `|s| ≤ d` vanish, because the leading coefficient of `A` is
the identity matrix. -/
private theorem coeffFam_leftComposition_sub_one (hA : IsNormalizedMatrix A) (lam : Fin n → R)
    {X : Matrix ι ι (MultivarPsiDO n R)} (hX : ∀ a b, NonPos (X a b)) {d : ℕ}
    (h : ∀ a b s, natWeight s < d → coeffFam (X a b) s = 0) (a b : ι) {s : Fin n → ℕ} (hs : natWeight s ≤ d) :
    coeffFam ((leftComposition A lam - 1) X a b) s = 0 := by
  have h0 : s - 0 = s := funext fun i => Nat.sub_zero _
  have hz : (0 : Fin n → ℕ) ∈ multiIdxLeCoord s := mem_multiIdxLeCoord.mpr fun i => Nat.zero_le _
  have hle (p r : Fin n → ℕ) : natWeight (p - r) ≤ natWeight p := Finset.sum_le_sum fun i _ => Nat.sub_le _ _
  have hlt {p : Fin n → ℕ} (hp : p ∈ multiIdxLeCoord s) (hp0 : p ≠ 0) : natWeight (s - p) < d := by
    have h1 := natWeight_sub (mem_multiIdxLeCoord.mp hp)
    have h2 : natWeight p ≠ 0 := fun h => hp0 (natWeight_eq_zero_iff.mp h)
    omega
  -- only the leading coefficient of `A` contributes
  have h1 (z : ι) : coeffFam (A a z * tauVec lam (X z b)) s = if a = z then coeffFam (X z b) s else 0 := by
    rw [coeffFam_mul_tauVec (hA.nonPos a z) (hX z b), Finset.sum_eq_single 0, h0, Finset.sum_eq_single 0, h0,
      multiGenChooseVec_zero, one_smul, CommDerivFamily.iterMulti_zero, hA.leading, ite_mul, one_mul, zero_mul]
    · exact fun r hr hr0 => by rw [h z b _ (hlt hr hr0), map_zero, mul_zero, smul_zero]
    · exact fun h => absurd hz h
    · exact fun p hp hp0 => Finset.sum_eq_zero fun r _ => by
        rw [h z b _ ((hle _ _).trans_lt (hlt hp hp0)), map_zero, mul_zero, smul_zero]
    · exact fun h => absurd hz h
  have h2 : coeffFam (leftComposition A lam X a b) s = ∑ z, coeffFam (A a z * tauVec lam (X z b)) s :=
    coeffMono_sum _ _ _
  have h3 : coeffFam ((leftComposition A lam - 1) X a b) s =
      coeffFam (leftComposition A lam X a b) s - coeffFam (X a b) s := coeffMono_sub _ _ _
  rw [h3, h2, Finset.sum_congr rfl fun z _ => h1 z, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ a), sub_self]

/-- **The iterated differences contain only terms of low order.** Let `m` be the composition with `A ∂^λ` from the left,
where `A` is normalized. The coefficient of `∏ᵢ ∂ᵢ^(-sᵢ)` in `(m - 1)^j(1)` vanishes for `s₀ + ⋯ + s_{n-1} < j`. -/
theorem IsNormalizedMatrix.coeffFam_leftComposition_sub_one_pow (hA : IsNormalizedMatrix A) (lam : Fin n → R) {j : ℕ}
    (a b : ι) {s : Fin n → ℕ} (hs : natWeight s < j) :
    coeffFam (((leftComposition A lam - 1) ^ j) 1 a b) s = 0 := by
  suffices h : (∀ a b, NonPos (((leftComposition A lam - 1) ^ j) 1 a b)) ∧ ∀ a b s, natWeight s < j →
      coeffFam (((leftComposition A lam - 1) ^ j) 1 a b) s = 0 from h.2 a b s hs
  clear hs a b s
  induction j with
  | zero => exact ⟨isNormalizedMatrix_one.nonPos, fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact ⟨nonPos_leftComposition_sub_one hA lam ih.1, fun a b s hs =>
      coeffFam_leftComposition_sub_one hA lam ih.1 ih.2 a b (Nat.lt_succ_iff.mp hs)⟩

/-- **The binomial theorem for the `N`-fold composition.** Let `m` be the composition with `A ∂^λ` from the left, where
`A` is normalized. The coefficient of `∏ᵢ ∂ᵢ^(-sᵢ)` in `m^N(1)` is the sum over `0 ≤ j ≤ s₀ + ⋯ + s_{n-1}` of `C(N, j)`
times the coefficient in `(m - 1)^j(1)`. -/
theorem IsNormalizedMatrix.coeffFam_leftComposition_pow (hA : IsNormalizedMatrix A) (lam : Fin n → R) (N : ℕ)
    (a b : ι) (s : Fin n → ℕ) : coeffFam ((leftComposition A lam ^ N) 1 a b) s =
      ∑ j ∈ range (natWeight s + 1), genChoose (N : R) j • coeffFam (((leftComposition A lam - 1) ^ j) 1 a b) s := by
  -- the coefficient as a linear function of the matrix
  let L : Matrix ι ι (MultivarPsiDO n R) →ₗ[R] ConfigRing n R :=
    { toFun := fun X => coeffFam (X a b) s
      map_add' := fun X Y => coeffMono_add _ _ _
      map_smul' := fun r X => coeffMono_smul _ _ _ }
  have h1 : (leftComposition A lam ^ N) 1 = ∑ j ∈ range (N + 1),
      genChoose (N : R) j • ((leftComposition A lam - 1) ^ j) 1 := by
    conv_lhs => rw [← sub_add_cancel (leftComposition A lam) 1, (Commute.one_right (leftComposition A lam - 1)).add_pow]
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, ← Nat.cast_comm, ← nsmul_eq_mul, genChoose_natCast, Nat.cast_smul_eq_nsmul]
    rfl
  change L _ = ∑ j ∈ _, _ • L _
  rw [h1, map_sum]
  simp only [map_smul]
  -- both sums can be extended to a common range
  rw [Finset.sum_subset (Finset.subset_union_left (s₂ := range (natWeight s + 1))) fun j _ hj => ?_,
    ← Finset.sum_subset (Finset.subset_union_right (s₁ := range (N + 1))) fun j _ hj => ?_]
  · rw [show L _ = 0 from hA.coeffFam_leftComposition_sub_one_pow lam a b (by simpa using hj), smul_zero]
  · rw [genChoose_natCast, Nat.choose_eq_zero_of_lt (by simpa using hj), Nat.cast_zero, zero_smul]

end LeftComposition

end VertexAlgebraTools
