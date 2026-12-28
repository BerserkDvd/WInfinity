module

public import W1Infinity.KacDeterminant.GenericRoots
public import W1Infinity.KacDeterminant.Leading
public import W1Infinity.Triality

/-!
# The vacuum Kac determinant as a product of the factors of the boxes

For a box `b` the polynomial `σ₃ψ + h_b` has a content `g_b` in `ℚ[ε₁, ε₂]` and a primitive part `f_b`
(`boxContent`, `boxFactor`, `boxContent_mul_boxFactor`). Let `{i, j, k} = {1, 2, 3}`.

* If `b₁ = b₂ = b₃`, then `g_b = σ₃` and `f_b = ψ`.
* If `bⱼ = bₖ ≠ bᵢ`, then `h_b = (bᵢ - bⱼ) εᵢ`, `g_b = εᵢ` and `f_b = εⱼεₖψ + (bᵢ - bⱼ)`.
* Otherwise `g_b = 1` and `f_b = σ₃ψ + h_b`.

* `exists_vacDet_eq`: **the vacuum Kac determinant is `D_d = c_d ∏_{b ∈ S} f_b`**, with a rational number `c_d ≠ 0` and
  a finite multiset `S` of boxes with a zero coordinate and `(b₁+1)(b₂+1)(b₃+1) ≤ d` that contains every such box. So
  a box with a zero coordinate occurs in `S` if and only if `(b₁+1)(b₂+1)(b₃+1) ≤ d`. Each `f_b` has degree one in
  `ψ` and is primitive (not proved here), so no factor of `D_d` depends on `ε₁, ε₂` alone.
* `exists_unit_paramHom_vacDet_perm`: the permutations of `ε₁, ε₂, ε₃` change `D_d` by a unit, because the triality
  isomorphisms preserve the conformal weights and the vacuum functional (`exists_unit_det_gram_eq`).
* `not_univEps_dvd_vacDet`: no `εᵢ` divides `D_d`. For `ε₃` this holds because `D_d(1, -1, d) ≠ 0`; for `ε₁`, `ε₂` it
  follows by triality.

*Proof of the product formula.* By the splitting (`exists_sigma₃_pow_mul_vacDet`) and the leading coefficient
(`lcPsi_vacDet`), `σ₃^{|S|} D_d = c σ₃^e ∏_{b ∈ S} g_b f_b`. The `εᵢ` are prime, and none of them divides `D_d` or one
of the `f_b` (`not_univEps_dvd_boxFactor`). Comparing the powers of `ε₁`, `ε₂`, `ε₃` on both sides leaves
`D_d = c ∏ f_b`. Procházka, arXiv:1411.7697, §4.2, computed the determinant for `d ≤ 8` and found these factors.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra

/-! ### Isomorphisms and the Gram matrix -/

section Iso

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ ε₁' ε₂' ψ' : R}

/-- `L₀` multiplies the coordinate of a monomial by its weight. -/
theorem coeff_stress_one (y : W1Inf R ε₁ ε₂ ψ) (m : WMonomial) :
    (prod (𝕜 := R) 1 (stress ε₁ ε₂ ψ) y).coeff m = (wMonWeight m : R) * y.coeff m := by
  induction y using homogeneous_induction with
  | h0 => simp
  | hadd x y hx hy => rw [map_add, coeff_add, Finsupp.add_apply, hx, hy, coeff_add, Finsupp.add_apply, mul_add]
  | hhom e x hx =>
    rw [stress_one ε₁ ε₂ ψ hx, coeff_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases hm : x.coeff m = 0
    · rw [hm, mul_zero, mul_zero]
    · rw [show wMonWeight m = e by exact_mod_cast mem_wt.mp hx m hm]

/-- A vector with `L₀y = d y` has the weight `d`. -/
theorem mem_wt_of_stress_one {d : ℕ} {y : W1Inf R ε₁ ε₂ ψ}
    (h : prod (𝕜 := R) 1 (stress ε₁ ε₂ ψ) y = (d : R) • y) : y ∈ wt R ε₁ ε₂ ψ d := by
  refine mem_wt.mpr fun m hm => ?_
  have h1 := congrArg (fun z : W1Inf R ε₁ ε₂ ψ => z.coeff m) h
  simp only [coeff_smul, Finsupp.smul_apply, smul_eq_mul] at h1
  rw [coeff_stress_one] at h1
  by_contra hne
  -- the difference of the weights is a nonzero integer, hence a unit
  have hu : IsUnit ((wMonWeight m : R) - d) := by
    rcases lt_or_gt_of_ne (show wMonWeight m ≠ d by omega) with hlt | hlt
    · rw [show (wMonWeight m : R) - d = -((d - wMonWeight m : ℕ) : R) by rw [Nat.cast_sub hlt.le]; ring]
      exact (isUnit_natCast_of_pos (by omega)).neg
    · rw [show (wMonWeight m : R) - d = ((wMonWeight m - d : ℕ) : R) by rw [Nat.cast_sub hlt.le]]
      exact isUnit_natCast_of_pos (by omega)
  exact hm (hu.mul_right_eq_zero.mp (by rw [sub_mul, h1, sub_self]))

/-- A homomorphism that maps the stress tensor to the stress tensor preserves the conformal weights. -/
theorem map_mem_wt_of_stress {φ : VertexAlgHom R (W1Inf R ε₁ ε₂ ψ) (W1Inf R ε₁' ε₂' ψ')}
    (hφ : φ (stress ε₁ ε₂ ψ) = stress ε₁' ε₂' ψ') {d : ℕ} {x : W1Inf R ε₁ ε₂ ψ} (hx : x ∈ wt R ε₁ ε₂ ψ d) :
    φ x ∈ wt R ε₁' ε₂' ψ' d := by
  refine mem_wt_of_stress_one ?_
  rw [← hφ, ← VertexAlgHom.map_prod, stress_one ε₁ ε₂ ψ hx, map_smul]

/-- A homomorphism that maps the stress tensor to the stress tensor preserves the vacuum coefficient. -/
theorem vacCoeff_map_of_stress {φ : VertexAlgHom R (W1Inf R ε₁ ε₂ ψ) (W1Inf R ε₁' ε₂' ψ')}
    (hφ : φ (stress ε₁ ε₂ ψ) = stress ε₁' ε₂' ψ') (x : W1Inf R ε₁ ε₂ ψ) :
    vacCoeff R ε₁' ε₂' ψ' (φ x) = vacCoeff R ε₁ ε₂ ψ x := by
  induction x using homogeneous_induction with
  | h0 => rw [map_zero, map_zero, map_zero]
  | hadd x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | hhom e x hx =>
    by_cases he : e = 0
    · subst he
      conv_lhs => rw [eq_smul_vac hx]
      rw [map_smul, VertexAlgHom.map_vac, map_smul, vacCoeff_vac, smul_eq_mul, mul_one]
    · rw [vacCoeff_of_wt (by exact_mod_cast he) hx,
        vacCoeff_of_wt (by exact_mod_cast he) (map_mem_wt_of_stress hφ hx)]

/-- **Isomorphic algebras have the same Gram determinants up to a unit.** If an isomorphism maps the stress tensor to
the stress tensor, the Gram matrices of weight `d` are congruent, `G = A G' Aᵀ`, with an invertible matrix `A`. -/
theorem exists_unit_det_gram_eq (φ : VertexAlgEquiv R (W1Inf R ε₁ ε₂ ψ) (W1Inf R ε₁' ε₂' ψ'))
    (hφ : φ (stress ε₁ ε₂ ψ) = stress ε₁' ε₂' ψ') (d : ℕ) :
    ∃ u : Rˣ, (gram R ε₁ ε₂ ψ d).det = u * (gram R ε₁' ε₂' ψ' d).det := by
  classical
  have hφs : φ.symm (stress ε₁' ε₂' ψ') = stress ε₁ ε₂ ψ := by rw [← hφ, VertexAlgEquiv.symm_apply_apply]
  have hbw : ∀ {a b c : R} (m : WtIndex d), (basis m.1 : W1Inf R a b c) ∈ wt R a b c d := fun {a b c} m => by
    have h' := basis_mem_wt (R := R) (ε₁ := a) (ε₂ := b) (ψ := c) m.1
    rwa [m.2] at h'
  -- the matrices of `φ` and of its inverse on the spaces of weight `d`
  let A : Matrix (WtIndex d) (WtIndex d) R := Matrix.of fun m k => (φ (basis m.1)).coeff k.1
  let B : Matrix (WtIndex d) (WtIndex d) R := Matrix.of fun m k => (φ.symm (basis m.1)).coeff k.1
  have hA : ∀ m : WtIndex d, φ (basis m.1) = ∑ k, A m k • basis k.1 := fun m =>
    eq_sum_wtIndex (map_mem_wt_of_stress (φ := φ.hom) hφ (hbw m))
  have hB : ∀ m : WtIndex d, φ.symm (basis m.1) = ∑ k, B m k • basis k.1 := fun m =>
    eq_sum_wtIndex (map_mem_wt_of_stress (φ := φ.symm.hom) hφs (hbw m))
  -- the Gram matrices are congruent
  have hG : gram R ε₁ ε₂ ψ d = A * gram R ε₁' ε₂' ψ' d * A.transpose := by
    ext m m'
    have e1 : gram R ε₁ ε₂ ψ d m m' = vacCoeff R ε₁' ε₂' ψ'
        (prod (𝕜 := R) (2 * (d : ℤ) - 1) (φ (basis m.1)) (φ (basis m'.1))) := by
      rw [gram_apply, ← vacCoeff_map_of_stress (φ := φ.hom) hφ, VertexAlgHom.map_prod]
      rfl
    rw [e1, hA m, hA m']
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.transpose_apply, gram_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => by ring
  -- `B A = 1`
  have hBA : B * A = 1 := by
    ext m j
    have e2 : (basis m.1 : W1Inf R ε₁' ε₂' ψ') = ∑ k, (∑ i, B m i * A i k) • basis k.1 := by
      have h' := congrArg φ.toLinearEquiv (hB m)
      change φ (φ.symm (basis m.1)) = _ at h'
      rw [VertexAlgEquiv.apply_symm_apply, map_sum] at h'
      rw [h']
      simp only [map_smul]
      change ∑ i, B m i • φ (basis i.1) = _
      simp only [hA, Finset.smul_sum, smul_smul, Finset.sum_smul]
      rw [Finset.sum_comm]
    have e3 := congrArg (fun z : W1Inf R ε₁' ε₂' ψ' => z.coeff j.1) e2
    simp only [coeff_sum_wtIndex] at e3
    rw [Matrix.mul_apply, ← e3, coeff_basis, Matrix.one_apply, Finsupp.single_apply]
    by_cases hmj : m = j
    · subst hmj
      simp
    · rw [ite_eq_right (fun e => hmj (Subtype.ext e)), ite_eq_right hmj]
  have hu : IsUnit A.det := IsUnit.of_mul_eq_one_right B.det (by rw [← Matrix.det_mul, hBA, Matrix.det_one])
  refine ⟨hu.unit ^ 2, ?_⟩
  rw [hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
  ring

end Iso

/-! ### Triality -/

/-- If `p` vanishes at a point where `P` does not vanish, then `p` does not divide `P`. -/
private theorem not_dvd_of_paramHom {p P : Par} {a b c : ℚ} (hp : paramHom a b c p = 0) (hP : paramHom a b c P ≠ 0) :
    ¬ p ∣ P := fun ⟨q, hq⟩ => hP (by rw [hq, map_mul, hp, zero_mul])

/-- The involution `ε₁ ↦ ε₃ = -ε₁ - ε₂` of `ℚ[ε₁, ε₂, ψ]` that fixes `ε₂` and `ψ`. -/
def epsInvolution : Par ≃ₐ[ℚ] Par :=
  AlgEquiv.ofAlgHom (MvPolynomial.aeval ![-MvPolynomial.X 0 - MvPolynomial.X 1, MvPolynomial.X 1, MvPolynomial.X 2])
    (MvPolynomial.aeval ![-MvPolynomial.X 0 - MvPolynomial.X 1, MvPolynomial.X 1, MvPolynomial.X 2])
    (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp)

/-- The three parameters `ε₁`, `ε₂`, `ε₃ = -ε₁ - ε₂` are prime elements of `ℚ[ε₁, ε₂, ψ]`. -/
theorem prime_univEps (i : Fin 3) : Prime (univEps i) := by
  fin_cases i
  · exact Par.e₁_prime
  · exact Par.e₂_prime
  · -- the involution maps `ε₁` to `ε₃`
    have h : epsInvolution Par.e₁ = univEps 2 := by
      simp [epsInvolution, Par.e₁, univEps, Par.e₂]
    exact h ▸ (MulEquiv.prime_iff epsInvolution).mpr Par.e₁_prime

/-- No two of `ε₁`, `ε₂`, `ε₃` are associated. -/
theorem not_univEps_dvd_univEps {i j : Fin 3} (hij : i ≠ j) : ¬ univEps i ∣ univEps j := by
  -- evaluate at a point where `εᵢ = 0` and `εⱼ ≠ 0`
  fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij
  · exact not_dvd_of_paramHom (a := 0) (b := 1) (c := 0) (by simp [univEps]) (by simp [univEps])
  · exact not_dvd_of_paramHom (a := 0) (b := 1) (c := 0) (by simp [univEps])
      (by simp [univEps])
  · exact not_dvd_of_paramHom (a := 1) (b := 0) (c := 0) (by simp [univEps]) (by simp [univEps])
  · exact not_dvd_of_paramHom (a := 1) (b := 0) (c := 0) (by simp [univEps])
      (by simp [univEps])
  · exact not_dvd_of_paramHom (a := 1) (b := -1) (c := 0) (by simp [univEps])
      (by simp [univEps])
  · exact not_dvd_of_paramHom (a := 1) (b := -1) (c := 0) (by simp [univEps])
      (by simp [univEps])

/-- **The vacuum Kac determinant is symmetric up to a unit** under the permutations of `ε₁, ε₂, ε₃`. -/
theorem exists_unit_paramHom_vacDet_perm (π : Equiv.Perm (Fin 3)) (d : ℕ) :
    ∃ u : Parˣ, paramHom (univEps (π 0)) (univEps (π 1)) Par.ψ (vacDet d) = u * vacDet d := by
  rw [paramHom_vacDet]
  -- the triality isomorphism fixes the stress tensor
  have hφ := triality_lowSpin univEps sum_univEps π Par.ψ 1
  exact exists_unit_det_gram_eq (triality univEps sum_univEps π Par.ψ) hφ d

/-- **No `εᵢ` divides the vacuum Kac determinant.** -/
theorem not_univEps_dvd_vacDet (i : Fin 3) (d : ℕ) : ¬ univEps i ∣ vacDet d := by
  -- `ε₃` vanishes at `(1, -1, d)`, where `D_d` does not
  have h2 : ¬ univEps 2 ∣ vacDet d := not_dvd_of_paramHom (a := ((1 : ℚˣ) : ℚ)) (b := ((-1 : ℚˣ) : ℚ))
    (c := d * level₃ 1 (-1)) (by simp [univEps]) (paramHom_special_vacDet_ne_zero d)
  -- a permutation that maps `εᵢ` to `ε₃` changes `D_d` by a unit
  have hperm : ∀ π : Equiv.Perm (Fin 3), paramHom (univEps (π 0)) (univEps (π 1)) Par.ψ (univEps i) = univEps 2 →
      ¬ univEps i ∣ vacDet d := fun π hπ h => by
    obtain ⟨u, hu⟩ := exists_unit_paramHom_vacDet_perm π d
    have h' := map_dvd (paramHom (univEps (π 0)) (univEps (π 1)) Par.ψ) h
    rw [hπ, hu] at h'
    exact h2 (Units.dvd_mul_left.mp h')
  fin_cases i
  · exact hperm (Equiv.swap 0 2) (by simp [univEps, Equiv.swap_apply_of_ne_of_ne])
  · exact hperm (Equiv.swap 1 2) (by simp [univEps, Equiv.swap_apply_of_ne_of_ne])
  · exact h2

/-! ### The factors of the boxes -/

/-- The exponents of `ε₁`, `ε₂`, `ε₃` in the content of `σ₃ψ + h_b`: `(1,1,1)` if `b₁ = b₂ = b₃`; the unit vector `eᵢ`
if `bⱼ = bₖ ≠ bᵢ`; and `0` otherwise. -/
def boxContentExp (b : Box) : Fin 3 → ℕ :=
  if b 0 = b 1 ∧ b 1 = b 2 then fun _ => 1
  else if b 1 = b 2 then Pi.single 0 1
  else if b 0 = b 2 then Pi.single 1 1
  else if b 0 = b 1 then Pi.single 2 1
  else 0

/-- The content `g_b` of `σ₃ψ + h_b`: `σ₃`, one of `ε₁`, `ε₂`, `ε₃`, or `1`. -/
def boxContent (b : Box) : Par := ∏ i, univEps i ^ boxContentExp b i

/-- The primitive part `f_b` of `σ₃ψ + h_b`: `ψ` if `b₁ = b₂ = b₃`; `εⱼεₖψ + (bᵢ - bⱼ)` if `bⱼ = bₖ ≠ bᵢ`; and
`σ₃ψ + h_b` otherwise. It depends only on the line of `b` in the direction `(1,1,1)`. -/
def boxFactor (b : Box) : Par :=
  if b 0 = b 1 ∧ b 1 = b 2 then Par.ψ
  else if b 1 = b 2 then Par.e₂ * eps₃ Par.e₁ Par.e₂ * Par.ψ + (((b 0 : ℤ) - b 1 : ℤ) : Par)
  else if b 0 = b 2 then eps₃ Par.e₁ Par.e₂ * Par.e₁ * Par.ψ + (((b 1 : ℤ) - b 0 : ℤ) : Par)
  else if b 0 = b 1 then Par.e₁ * Par.e₂ * Par.ψ + (((b 2 : ℤ) - b 0 : ℤ) : Par)
  else sigma₃ Par.e₁ Par.e₂ * Par.ψ + boxWeight Par.e₁ Par.e₂ b

/-- `σ₃ψ + h_b = g_b f_b`. -/
theorem boxContent_mul_boxFactor (b : Box) :
    boxContent b * boxFactor b = sigma₃ Par.e₁ Par.e₂ * Par.ψ + boxWeight Par.e₁ Par.e₂ b := by
  simp only [boxContent, boxContentExp, boxFactor, boxWeight, sigma₃, Fin.prod_univ_three]
  by_cases h1 : b 0 = b 1 ∧ b 1 = b 2
  · simp only [ite_eq_left h1]
    obtain ⟨e1, e2⟩ := h1
    rw [← e2, ← e1]
    simp [univEps, eps₃]
    ring
  simp only [ite_eq_right h1]
  by_cases h2 : b 1 = b 2
  · simp only [ite_eq_left h2]
    rw [← h2]
    simp [univEps, eps₃]
    ring
  simp only [ite_eq_right h2]
  by_cases h3 : b 0 = b 2
  · simp only [ite_eq_left h3]
    rw [← h3]
    simp [univEps, eps₃]
    ring
  simp only [ite_eq_right h3]
  by_cases h4 : b 0 = b 1
  · simp only [ite_eq_left h4]
    rw [← h4]
    simp [univEps, eps₃]
    ring
  simp only [ite_eq_right h4]
  simp [univEps, eps₃]

/-- **No `εᵢ` divides `f_b`.** There is a point with `εᵢ = 0` at which the value of `f_b` is a nonzero number. -/
theorem not_univEps_dvd_boxFactor (i : Fin 3) (b : Box) : ¬ univEps i ∣ boxFactor b := by
  -- the value at a point with `εᵢ = 0`, and `ψ = 1` if `b₁ = b₂ = b₃`, else `ψ = 0`
  by_cases h1 : b 0 = b 1 ∧ b 1 = b 2
  · have hf : ∀ x y : ℚ, paramHom x y 1 (boxFactor b) = 1 := fun x y => by
      simp [boxFactor, ite_eq_left h1]
    fin_cases i
    · exact not_dvd_of_paramHom (a := 0) (b := 1) (c := 1) (by simp [univEps]) (by rw [hf]; exact one_ne_zero)
    · exact not_dvd_of_paramHom (a := 1) (b := 0) (c := 1) (by simp [univEps]) (by rw [hf]; exact one_ne_zero)
    · exact not_dvd_of_paramHom (a := 1) (b := -1) (c := 1) (by simp [univEps]) (by rw [hf]; exact one_ne_zero)
  fin_cases i
  · refine not_dvd_of_paramHom (a := 0) (b := 1) (c := 0) (by simp [univEps]) ?_
    unfold boxFactor
    split_ifs <;> simp [eps₃, boxWeight, ← sub_eq_add_neg, sub_eq_zero] <;> omega
  · refine not_dvd_of_paramHom (a := 1) (b := 0) (c := 0) (by simp [univEps]) ?_
    unfold boxFactor
    split_ifs <;> simp [eps₃, boxWeight, ← sub_eq_add_neg, sub_eq_zero] <;> omega
  · refine not_dvd_of_paramHom (a := 1) (b := -1) (c := 0) (by simp [univEps]) ?_
    unfold boxFactor
    split_ifs <;> simp [eps₃, boxWeight, ← sub_eq_add_neg, sub_eq_zero] <;> omega

/-! ### The product formula -/

/-- Cancellation of the powers of a prime `p` that divides neither `x` nor `y`: `p^a x = p^b y` implies `x = y`. -/
private theorem eq_of_prime_pow_mul_eq {A : Type*} [CommRing A] [IsDomain A] {p x y : A} (hp : Prime p)
    (hx : ¬ p ∣ x) (hy : ¬ p ∣ y) {a b : ℕ} (h : p ^ a * x = p ^ b * y) : x = y := by
  rcases le_total a b with hab | hab
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [pow_add, mul_assoc] at h
    have h' := mul_left_cancel₀ (pow_ne_zero a hp.ne_zero) h
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rwa [pow_zero, one_mul] at h'
    · exact absurd (h' ▸ Dvd.dvd.mul_right (dvd_pow_self p hk.ne') y) hx
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [pow_add, mul_assoc] at h
    have h' := mul_left_cancel₀ (pow_ne_zero b hp.ne_zero) h
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rwa [pow_zero, one_mul] at h'
    · exact absurd (h' ▸ Dvd.dvd.mul_right (dvd_pow_self p hk.ne') x) hy

/-- The product of the contents of a multiset of boxes is a product of powers of `ε₁`, `ε₂`, `ε₃`. -/
theorem prod_boxContent (S : Multiset Box) :
    (S.map boxContent).prod = ∏ i, univEps i ^ (S.map fun b => boxContentExp b i).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons b S ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, boxContent, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [Multiset.map_cons, Multiset.sum_cons, pow_add]

/-- A prime that divides neither `q` nor `r` does not divide `qⁿ r`. -/
private theorem not_dvd_pow_mul {A : Type*} [CommRing A] {p q r : A} (hp : Prime p) (hq : ¬ p ∣ q) (hr : ¬ p ∣ r)
    (n : ℕ) : ¬ p ∣ q ^ n * r := fun h =>
  (hp.dvd_mul.mp h).elim (fun h' => hq (hp.dvd_of_dvd_pow h')) hr

/-- **The vacuum Kac determinant as a product.** `D_d = c_d ∏_{b ∈ S} f_b`, with a rational number `c_d ≠ 0` and a
finite multiset `S` of boxes with a zero coordinate and `(b₁+1)(b₂+1)(b₃+1) ≤ d` that contains every such box. -/
theorem exists_vacDet_eq (d : ℕ) : ∃ (c : ℚ) (S : Multiset Box), c ≠ 0 ∧
    (∀ b ∈ S, (∃ i, b i = 0) ∧ (b 0 + 1) * (b 1 + 1) * (b 2 + 1) ≤ d) ∧
    (∀ b : Box, (∃ i, b i = 0) → (b 0 + 1) * (b 1 + 1) * (b 2 + 1) ≤ d → b ∈ S) ∧
    vacDet d = MvPolynomial.C c * (S.map boxFactor).prod := by
  obtain ⟨S, hS, hS', hD⟩ := exists_sigma₃_pow_mul_vacDet d
  obtain ⟨c, e, hc, hlc⟩ := lcPsi_vacDet d
  refine ⟨c, S, hc, hS, hS', ?_⟩
  set F := (S.map boxFactor).prod with hF
  have hp := prime_univEps
  -- no `εᵢ` divides `D_d` or `c ∏ f_b`
  have hpD : ∀ i, ¬ univEps i ∣ vacDet d := fun i => not_univEps_dvd_vacDet i d
  have hpF : ∀ i, ¬ univEps i ∣ MvPolynomial.C c * F := fun i h => by
    rcases (hp i).dvd_mul.mp h with h' | h'
    · exact (hp i).not_isUnit (isUnit_of_dvd_unit h' ((Ne.isUnit hc).map MvPolynomial.C))
    · obtain ⟨b, _, hb⟩ := (hp i).exists_mem_multiset_map_dvd h'
      exact not_univEps_dvd_boxFactor i b hb
  -- the contents of the boxes are powers of `ε₁`, `ε₂`, `ε₃`
  have hG := prod_boxContent S
  have h1 : (S.map fun b => sigma₃ Par.e₁ Par.e₂ * Par.ψ + boxWeight Par.e₁ Par.e₂ b).prod =
      (S.map boxContent).prod * F := by
    rw [hF, ← Multiset.prod_map_mul]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun b _ => (boxContent_mul_boxFactor b).symm)
  have hσ : sigma₃ Par.e₁ Par.e₂ = ∏ i, univEps i := sigma₃_eq_prod univEps sum_univEps
  rw [hlc, h1, hG, hσ] at hD
  -- `∏ εᵢ^K D = ∏ εᵢ^(e + aᵢ) (c ∏ f_b)`; cancel `ε₁`, `ε₂`, `ε₃` one after the other
  have hD' : univEps 0 ^ Multiset.card S * (univEps 1 ^ Multiset.card S * (univEps 2 ^ Multiset.card S *
      vacDet d)) = univEps 0 ^ (e + (S.map fun b => boxContentExp b 0).sum) *
      (univEps 1 ^ (e + (S.map fun b => boxContentExp b 1).sum) *
        (univEps 2 ^ (e + (S.map fun b => boxContentExp b 2).sum) * (MvPolynomial.C c * F))) := by
    simp only [Fin.prod_univ_three, pow_add, mul_pow] at hD ⊢
    linear_combination hD
  have hne : ∀ i j : Fin 3, i ≠ j → ¬ univEps i ∣ univEps j := fun i j h => not_univEps_dvd_univEps h
  have e0 := eq_of_prime_pow_mul_eq (hp 0)
    (not_dvd_pow_mul (hp 0) (hne 0 1 (by decide)) (not_dvd_pow_mul (hp 0) (hne 0 2 (by decide)) (hpD 0) _) _)
    (not_dvd_pow_mul (hp 0) (hne 0 1 (by decide)) (not_dvd_pow_mul (hp 0) (hne 0 2 (by decide)) (hpF 0) _) _)
    hD'
  have e1 := eq_of_prime_pow_mul_eq (hp 1) (not_dvd_pow_mul (hp 1) (hne 1 2 (by decide)) (hpD 1) _)
    (not_dvd_pow_mul (hp 1) (hne 1 2 (by decide)) (hpF 1) _) e0
  exact eq_of_prime_pow_mul_eq (hp 2) (hpD 2) (hpF 2) e1

end W1Infinity.W1Inf
