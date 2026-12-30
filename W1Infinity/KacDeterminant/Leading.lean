module

public import W1Infinity.KacDeterminant.Polynomial
public import W1Infinity.KacDeterminant.GramTop

/-!
# The leading coefficient of the vacuum Kac determinant

Write the vacuum Kac determinant `D_d = vacDet d` as a polynomial in `ψ` with coefficients in `ℚ[ε₁, ε₂]`
(`vacDetPoly d`).

* `vacDetPoly_eq_det`: `vacDetPoly d` is the determinant of the Gram matrix over `ℚ[ε₁, ε₂][ψ]`, with `ε₁`, `ε₂`
  constants and `ψ` the variable.
* `natDegree_vacDetPoly`, `coeff_vacDetPoly_kacTop`: **the degree of `D_d` in `ψ` is `kacTop d = ∑_m δ_m`, and its
  leading coefficient is `c_d σ₃^{e_d}`** with the rational number `c_d = kacConst d ≠ 0` and `e_d = kacExp d`.
* `leadingCoeff_vacDetPoly`: **the leading coefficient is a nonzero rational number times a power of
  `σ₃ = ε₁ε₂ε₃`.**
* `lcPsi_vacDet`, `paramHom_lcPsi_vacDet_ne_zero`: the same statement in `ℚ[ε₁, ε₂, ψ]`; so the leading coefficient
  does not vanish at any point with `σ₃ ≠ 0`.

*Proof.* Apply `gram_det_top` (file `GramTop`) to `K = ℚ[ε₁, ε₂]`, `a = ε₁` and `b = ε₂`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open VertexAlgebraTools VertexSuperAlgebra

/-- `σ₃ = ε₁ε₂ε₃` is not zero in `ℚ[ε₁, ε₂]`: its value at `ε₁ = ε₂ = 1` is `-2`. -/
theorem sigma₃_biPar_ne_zero : sigma₃ BiPar.e₁ BiPar.e₂ ≠ 0 := by
  intro h
  have h1 := congrArg (MvPolynomial.eval ![(1 : ℚ), 1]) h
  norm_num [sigma₃, eps₃, BiPar.e₁, BiPar.e₂] at h1

/-- The vacuum Kac determinant as a polynomial in `ψ` is the determinant of the Gram matrix over `ℚ[ε₁, ε₂][ψ]`, with
`ε₁`, `ε₂` constants and `ψ` the variable. -/
theorem vacDetPoly_eq_det (d : ℕ) :
    vacDetPoly d =
      (gram (Polynomial BiPar) (Polynomial.C BiPar.e₁) (Polynomial.C BiPar.e₂) Polynomial.X d).det := by
  -- the evaluation at `(ε₁, ε₂, ψ)` is the identification `psiEquiv`
  have h : biParHom (Polynomial.C BiPar.e₁) (Polynomial.C BiPar.e₂) = (Polynomial.C : BiPar →+* Polynomial BiPar) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [biParHom, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
    · fin_cases i
      · exact biParHom_e₁ _ _
      · exact biParHom_e₂ _ _
  rw [← paramHom_vacDet, paramHom_eq_eval₂, h, Polynomial.eval₂_C_X, vacDetPoly]

/-- The coefficient of `ψ^{kacTop d}` in the vacuum Kac determinant is `c_d σ₃^{e_d}`. -/
theorem coeff_vacDetPoly_kacTop (d : ℕ) :
    (vacDetPoly d).coeff (kacTop d) = MvPolynomial.C (kacConst d) * sigma₃ BiPar.e₁ BiPar.e₂ ^ kacExp d := by
  have hab : BiPar.e₁ * BiPar.e₂ ≠ 0 := mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)
  rw [vacDetPoly_eq_det, (gram_det_top hab d).2, MvPolynomial.algebraMap_eq]

/-- **The degree of the vacuum Kac determinant in `ψ`** is `kacTop d = ∑_m δ_m`. -/
theorem natDegree_vacDetPoly (d : ℕ) : (vacDetPoly d).natDegree = kacTop d := by
  have hab : BiPar.e₁ * BiPar.e₂ ≠ 0 := mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)
  refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun t ht => ?_)
    (Polynomial.le_natDegree_of_ne_zero ?_)
  · rw [vacDetPoly_eq_det]
    exact (gram_det_top hab d).1 t ht
  · rw [coeff_vacDetPoly_kacTop]
    refine mul_ne_zero ?_ (pow_ne_zero _ sigma₃_biPar_ne_zero)
    exact (map_ne_zero (MvPolynomial.C : ℚ →+* BiPar)).mpr (kacConst_ne_zero d)

/-- **The leading coefficient of the vacuum Kac determinant in `ψ` is a nonzero rational number times a power of
`σ₃`.** -/
theorem leadingCoeff_vacDetPoly (d : ℕ) : ∃ (c : ℚ) (e : ℕ), c ≠ 0 ∧
    (vacDetPoly d).leadingCoeff = MvPolynomial.C c * sigma₃ BiPar.e₁ BiPar.e₂ ^ e :=
  ⟨kacConst d, kacExp d, kacConst_ne_zero d, by
    rw [Polynomial.leadingCoeff, natDegree_vacDetPoly, coeff_vacDetPoly_kacTop]⟩

/-- The leading coefficient of the vacuum Kac determinant in `ψ`, as an element of `ℚ[ε₁, ε₂, ψ]`. -/
theorem lcPsi_vacDet (d : ℕ) : ∃ (c : ℚ) (e : ℕ), c ≠ 0 ∧
    lcPsi (vacDet d) = MvPolynomial.C c * sigma₃ Par.e₁ Par.e₂ ^ e := by
  obtain ⟨c, e, hc, h⟩ := leadingCoeff_vacDetPoly d
  refine ⟨c, e, hc, psiEquiv.injective ?_⟩
  have h1 : psiEquiv (lcPsi (vacDet d)) = Polynomial.C (vacDetPoly d).leadingCoeff := by
    rw [lcPsi, AlgEquiv.apply_symm_apply]
    rfl
  have h2 : psiEquiv (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
    simpa [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply] using psiEquiv.commutes c
  rw [h1, h]
  conv_rhs => rw [map_mul, map_pow, psiEquiv_sigma₃, h2]
  rw [Polynomial.C_mul, Polynomial.C_pow]

/-- The leading coefficient in `ψ` of the vacuum Kac determinant does not vanish at any point with `σ₃ ≠ 0`. -/
theorem paramHom_lcPsi_vacDet_ne_zero {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ : K} (h : sigma₃ ε₁ ε₂ ≠ 0)
    (ψ : K) (d : ℕ) : paramHom ε₁ ε₂ ψ (lcPsi (vacDet d)) ≠ 0 := by
  obtain ⟨c, e, hc, h'⟩ := lcPsi_vacDet d
  rw [h', map_mul, map_pow, map_sigma₃, paramHom_e₁, paramHom_e₂]
  refine mul_ne_zero ?_ (pow_ne_zero _ h)
  rw [show paramHom ε₁ ε₂ ψ (MvPolynomial.C c) = algebraMap ℚ K c by simp [paramHom]]
  exact (map_ne_zero (algebraMap ℚ K)).mpr hc

end W1Infinity.W1Inf
