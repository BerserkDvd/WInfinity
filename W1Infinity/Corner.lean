module

public import W1Infinity.Triality

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three kinds of free bosons and corner truncations

Let `ε₁, ε₂, ε₃` be units with `ε₁ + ε₂ + ε₃ = 0`. A boson of kind `i` has level
`κᵢ = -εᵢ/(ε₁ε₂ε₃)`. By triality `W_{1+∞}` has a realization in `N` bosons of any one kind at
`ψ = N κᵢ` (`toBosons₁`, `toBosons₂`, `toBosons₃`). The coproduct combines them into

`corner N₁ N₂ N₃ : W_{1+∞}(N₁κ₁ + N₂κ₂ + N₃κ₃) → H_{N₁}(κ₁) ⊗ H_{N₂}(κ₂) ⊗ H_{N₃}(κ₃)`.

The condition on the level is `σ₃ψ = -(N₁ε₁ + N₂ε₂ + N₃ε₃)` (`sigma₃_mul_cornerLevel`). The image is taken here as the
definition of the corner algebra `Y_{N₁N₂N₃}` (`cornerAlgebra`); compare Procházka and Rapčák, arXiv:1808.08837, §3. For
the original definition by reduction (Gaiotto and Rapčák, arXiv:1703.00982, §5) see `W1Infinity.BRST.Hook.Triality`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact
open scoped TensorProduct

namespace W1Inf

variable {R : Type*} [CommRing R] [Algebra ℚ R]

section Cyclic

variable (ε₁ ε₂ ε₃ : R) (h : ε₁ + ε₂ + ε₃ = 0) (ψ : R)

include h in
omit [Algebra ℚ R] in
theorem sum_three : ∑ i, (![ε₁, ε₂, ε₃] : Fin 3 → R) i = 0 := by
  rw [Fin.sum_univ_three]; exact h

/-- The rotation `(ε₂, ε₃) ↦ (ε₁, ε₂)` of the parameters. -/
def rotate₁ : VertexAlgEquiv R (W1Inf R ε₂ ε₃ ψ) (W1Inf R ε₁ ε₂ ψ) :=
  triality ![ε₁, ε₂, ε₃] (sum_three ε₁ ε₂ ε₃ h) (finRotate 3) ψ

/-- The rotation `(ε₃, ε₁) ↦ (ε₁, ε₂)` of the parameters. -/
def rotate₂ : VertexAlgEquiv R (W1Inf R ε₃ ε₁ ψ) (W1Inf R ε₁ ε₂ ψ) :=
  triality ![ε₁, ε₂, ε₃] (sum_three ε₁ ε₂ ε₃ h) (finRotate 3)⁻¹ ψ

/-- The exchange `(ε₂, ε₁) ↦ (ε₁, ε₂)` of the parameters. -/
def exchange : VertexAlgEquiv R (W1Inf R ε₂ ε₁ ψ) (W1Inf R ε₁ ε₂ ψ) :=
  triality ![ε₁, ε₂, -ε₁ - ε₂] (sum_three ε₁ ε₂ _ (by ring)) (Equiv.swap 0 1) ψ

end Cyclic

section CyclicValues

variable (ε₁ ε₂ ε₃ : R) (h : ε₁ + ε₂ + ε₃ = 0) (ψ : R) (i : Fin 3)

theorem rotate₁_lowSpin :
    rotate₁ ε₁ ε₂ ε₃ h ψ (lowSpin ε₂ ε₃ ψ i) = lowSpin ε₁ ε₂ ψ i :=
  triality_lowSpin ![ε₁, ε₂, ε₃] (sum_three ε₁ ε₂ ε₃ h) (finRotate 3) ψ i

theorem rotate₂_lowSpin :
    rotate₂ ε₁ ε₂ ε₃ h ψ (lowSpin ε₃ ε₁ ψ i) = lowSpin ε₁ ε₂ ψ i :=
  triality_lowSpin ![ε₁, ε₂, ε₃] (sum_three ε₁ ε₂ ε₃ h) (finRotate 3)⁻¹ ψ i

theorem exchange_lowSpin :
    exchange ε₁ ε₂ ψ (lowSpin ε₂ ε₁ ψ i) = lowSpin ε₁ ε₂ ψ i :=
  triality_lowSpin ![ε₁, ε₂, -ε₁ - ε₂] (sum_three ε₁ ε₂ _ (by ring)) (Equiv.swap 0 1) ψ i

theorem rotate₁_symm_lowSpin :
    (rotate₁ ε₁ ε₂ ε₃ h ψ).symm (lowSpin ε₁ ε₂ ψ i) = lowSpin ε₂ ε₃ ψ i := by
  rw [← rotate₁_lowSpin ε₁ ε₂ ε₃ h ψ i, VertexAlgEquiv.symm_apply_apply]

theorem rotate₂_symm_lowSpin :
    (rotate₂ ε₁ ε₂ ε₃ h ψ).symm (lowSpin ε₁ ε₂ ψ i) = lowSpin ε₃ ε₁ ψ i := by
  rw [← rotate₂_lowSpin ε₁ ε₂ ε₃ h ψ i, VertexAlgEquiv.symm_apply_apply]

end CyclicValues

/-! ### The exchange of `ε₁` and `ε₂` fixes all generators -/

section Exchange

/-- Fock spaces of equal level are identified. -/
def castFock {N : ℕ} {κ κ' : R} (h : κ = κ') :
    VertexAlgHom R (MultiHeisenbergVOA R N κ) (MultiHeisenbergVOA R N κ') :=
  h ▸ VertexAlgHom.id (𝕜 := R) (MultiHeisenbergVOA R N κ)

theorem castFock_miura {N : ℕ} {κ κ' : R} (h : κ = κ') (p q : R) (s : ℕ) :
    castFock h (miura p q κ N s) = miura p q κ' N s := by
  subst h; rfl

omit [Algebra ℚ R] in
theorem level₃_symm (a b : Rˣ) : level₃ a b = level₃ b a := by
  unfold level₃; rw [mul_comm]

theorem gen_satisfiesOPE_exchange_univ :
    SatisfiesOPE Par.e₂ Par.e₁ Par.ψ (gen Par.e₁ Par.e₂ Par.ψ) := by
  intro s t n
  refine eq_of_fock fun a b N => ?_
  have hψ : paramHom (a : ℚ) b (N * level₃ a b) Par.ψ = N * level₃ b a := by
    rw [paramHom_ψ, level₃_symm]
  let φ : W1Inf Par Par.e₂ Par.e₁ Par.ψ →ₛₗ[paramHom (a : ℚ) b (N * level₃ a b)]
      MultiHeisenbergVOA ℚ N (level₃ a b) :=
    ((castFock (level₃_symm b a)).comp (toFock b a N)).toLinearMap ∘ₛₗ
      map _ (paramHom_e₂ _ _ _) (paramHom_e₁ _ _ _) hψ
  let Θ : Univ →ₛₗ[paramHom (a : ℚ) b (N * level₃ a b)] MultiHeisenbergVOA ℚ N (level₃ a b) :=
    (toFock a b N).toLinearMap ∘ₛₗ ofUniv _ _ _
  have hφ : IsVertexHom φ := (isVertexHom_of_hom _).comp (map_isVertexHom _ _ _ _)
  have hΘ : IsVertexHom Θ := (isVertexHom_of_hom _).comp (ofUniv_isVertexHom _ _ _)
  refine ope_image hΘ hφ (fun s => ?_) s t n
  change castFock (level₃_symm b a) (toFock b a N (map _ _ _ _ (gen _ _ _ s))) =
    toFock a b N (ofUniv _ _ _ (gen _ _ _ s))
  rw [map_gen, map_gen, toFock_gen, toFock_gen, castFock_miura]
  congr 1
  · ring
  · ring

theorem gen_satisfiesOPE_exchange (ε₁ ε₂ ψ : R) : SatisfiesOPE ε₂ ε₁ ψ (gen ε₁ ε₂ ψ) := by
  let E := lift _ gen_satisfiesOPE_exchange_univ
  have h := satisfiesOPE_of_semilinear (paramHom_e₂ ε₁ ε₂ ψ) (paramHom_e₁ ε₁ ε₂ ψ)
    (paramHom_ψ ε₁ ε₂ ψ) (φ := ofUniv ε₁ ε₂ ψ ∘ₛₗ E.toLinearMap)
    ((ofUniv_isVertexHom ε₁ ε₂ ψ).comp (isVertexHom_of_hom E))
  have e : (fun s => (ofUniv ε₁ ε₂ ψ ∘ₛₗ E.toLinearMap) (gen Par.e₂ Par.e₁ Par.ψ s)) =
      gen ε₁ ε₂ ψ := by
    funext s
    change ofUniv ε₁ ε₂ ψ (E (gen Par.e₂ Par.e₁ Par.ψ s)) = _
    rw [lift_gen, map_gen]
  rwa [e] at h

/-- The exchange of `ε₁` and `ε₂` fixes every generator `u_s`. -/
theorem exchange_gen (ε₁ ε₂ ψ : R) (s : ℕ) :
    exchange ε₁ ε₂ ψ (gen ε₂ ε₁ ψ s) = gen ε₁ ε₂ ψ s := by
  let E := lift _ (gen_satisfiesOPE_exchange ε₁ ε₂ ψ)
  have h3 : eps₃ ε₂ ε₁ = eps₃ ε₁ ε₂ := by unfold eps₃; ring
  have h4 : sigma₃ ε₂ ε₁ = sigma₃ ε₁ ε₂ := by unfold sigma₃; rw [h3]; ring
  have hJ : E (J ε₂ ε₁ ψ) = J ε₁ ε₂ ψ := lift_gen _ _ 0
  have hT : E (stress ε₂ ε₁ ψ) = stress ε₁ ε₂ ψ := by
    unfold stress
    rw [map_sub, map_sub, map_smul, map_smul, VertexAlgHom.map_prod, VertexAlgHom.map_T, hJ,
      lift_gen, h3, h4, mul_comm ε₂ ε₁]
  have hV : E (spin3 ε₂ ε₁ ψ) = spin3 ε₁ ε₂ ψ := by
    unfold spin3
    rw [map_sub, map_sub, map_sub, map_add, map_sub, map_smul, map_smul, map_smul, map_smul,
      map_smul, VertexAlgHom.map_prod, VertexAlgHom.map_prod, VertexAlgHom.map_prod,
      VertexAlgHom.map_prod, VertexAlgHom.map_T, VertexAlgHom.map_T, VertexAlgHom.map_T,
      VertexAlgHom.map_T, hT, hJ, lift_gen, lift_gen, h3, h4, mul_comm ε₂ ε₁]
  have h : E = (exchange ε₁ ε₂ ψ).hom := hom_ext_lowSpin fun i => by
    refine Eq.trans ?_ (exchange_lowSpin ε₁ ε₂ ψ i).symm
    fin_cases i
    · exact hJ
    · exact hT
    · exact hV
  exact (DFunLike.congr_fun h (gen ε₂ ε₁ ψ s)).symm.trans (lift_gen _ _ s)

end Exchange

/-! ### Bosons of the three kinds -/

section Bosons

variable (ε₁ ε₂ ε₃ : Rˣ) (h : (ε₁ : R) + ε₂ + ε₃ = 0)

/-- `N` bosons of the third kind, level `-1/(ε₁ε₂)`. -/
def toBosons₃ (N : ℕ) : VertexAlgHom R (W1Inf R ε₁ ε₂ (N * level₃ ε₁ ε₂))
    (MultiHeisenbergVOA R N (level₃ ε₁ ε₂)) := toFock ε₁ ε₂ N

/-- `N` bosons of the first kind, level `-1/(ε₂ε₃)`. -/
def toBosons₁ (N : ℕ) : VertexAlgHom R (W1Inf R ε₁ ε₂ (N * level₃ ε₂ ε₃))
    (MultiHeisenbergVOA R N (level₃ ε₂ ε₃)) :=
  (toFock ε₂ ε₃ N).comp (rotate₁ (ε₁ : R) ε₂ ε₃ h _).symm.hom

/-- `N` bosons of the second kind, level `-1/(ε₃ε₁)`. -/
def toBosons₂ (N : ℕ) : VertexAlgHom R (W1Inf R ε₁ ε₂ (N * level₃ ε₃ ε₁))
    (MultiHeisenbergVOA R N (level₃ ε₃ ε₁)) :=
  (toFock ε₃ ε₁ N).comp (rotate₂ (ε₁ : R) ε₂ ε₃ h _).symm.hom

theorem toBosons₁_lowSpin (N : ℕ) (i : Fin 3) :
    toBosons₁ ε₁ ε₂ ε₃ h N (lowSpin (ε₁ : R) ε₂ _ i) =
      toFock ε₂ ε₃ N (lowSpin (ε₂ : R) ε₃ _ i) :=
  congrArg (toFock ε₂ ε₃ N) (rotate₁_symm_lowSpin (ε₁ : R) ε₂ ε₃ h _ i)

theorem toBosons₂_lowSpin (N : ℕ) (i : Fin 3) :
    toBosons₂ ε₁ ε₂ ε₃ h N (lowSpin (ε₁ : R) ε₂ _ i) =
      toFock ε₃ ε₁ N (lowSpin (ε₃ : R) ε₁ _ i) :=
  congrArg (toFock ε₃ ε₁ N) (rotate₂_symm_lowSpin (ε₁ : R) ε₂ ε₃ h _ i)

/-- The level `N₁κ₁ + N₂κ₂ + N₃κ₃`. -/
def cornerLevel (N₁ N₂ N₃ : ℕ) : R :=
  N₁ * level₃ ε₂ ε₃ + (N₂ * level₃ ε₃ ε₁ + N₃ * level₃ ε₁ ε₂)

include h in
omit [Algebra ℚ R] in
/-- The truncation condition `σ₃ψ = -(N₁ε₁ + N₂ε₂ + N₃ε₃)`. -/
theorem sigma₃_mul_cornerLevel (N₁ N₂ N₃ : ℕ) :
    sigma₃ (ε₁ : R) ε₂ * cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃ = -(N₁ * ε₁ + N₂ * ε₂ + N₃ * ε₃) := by
  have h1 := mul_level₃ ε₂ ε₃
  have h2 := mul_level₃ ε₃ ε₁
  have h3 := mul_level₃ ε₁ ε₂
  have h4 : eps₃ (ε₁ : R) ε₂ = ε₃ := by unfold eps₃; linear_combination -h
  unfold sigma₃ cornerLevel
  rw [h4]
  linear_combination (N₁ * (ε₁ : R)) * h1 + (N₂ * (ε₂ : R)) * h2 + (N₃ * (ε₃ : R)) * h3

/-- **Mixed free-field realization**: `N₁`, `N₂`, `N₃` bosons of the three kinds. -/
def corner (N₁ N₂ N₃ : ℕ) :
    VertexAlgHom R (W1Inf R ε₁ ε₂ (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃))
      (MultiHeisenbergVOA R N₁ (level₃ ε₂ ε₃) ⊗[R] (MultiHeisenbergVOA R N₂ (level₃ ε₃ ε₁) ⊗[R]
        MultiHeisenbergVOA R N₃ (level₃ ε₁ ε₂))) :=
  (tensorHom (toBosons₁ ε₁ ε₂ ε₃ h N₁) (tensorHom (toBosons₂ ε₁ ε₂ ε₃ h N₂)
    (toBosons₃ ε₁ ε₂ N₃))).comp
    ((tensorHom (VertexAlgHom.id (𝕜 := R) _) (coprod (ε₁ : R) ε₂ (N₂ * level₃ ε₃ ε₁)
      (N₃ * level₃ ε₁ ε₂))).comp (coprod (ε₁ : R) ε₂ (N₁ * level₃ ε₂ ε₃) _))

/-- The current of the mixed realization is the sum of the three total currents. -/
theorem corner_J (N₁ N₂ N₃ : ℕ) : corner ε₁ ε₂ ε₃ h N₁ N₂ N₃ (J (ε₁ : R) ε₂ _) =
    (∑ i, MultiHeisenbergVOA.J i) ⊗ₜ (vac (𝕜 := R) ⊗ₜ vac (𝕜 := R)) +
      vac (𝕜 := R) ⊗ₜ ((∑ i, MultiHeisenbergVOA.J i) ⊗ₜ vac (𝕜 := R)) +
      vac (𝕜 := R) ⊗ₜ (vac (𝕜 := R) ⊗ₜ ∑ i, MultiHeisenbergVOA.J i) := by
  have e1 := toBosons₁_lowSpin ε₁ ε₂ ε₃ h N₁ 0
  have e2 := toBosons₂_lowSpin ε₁ ε₂ ε₃ h N₂ 0
  have e1' : toBosons₁ ε₁ ε₂ ε₃ h N₁ (J (ε₁ : R) ε₂ _) = ∑ i, MultiHeisenbergVOA.J i :=
    e1.trans ((toFock_J ε₂ ε₃ N₁).trans (miura_one_eq (mul_level₃ ε₂ ε₃) N₁))
  have e2' : toBosons₂ ε₁ ε₂ ε₃ h N₂ (J (ε₁ : R) ε₂ _) = ∑ i, MultiHeisenbergVOA.J i :=
    e2.trans ((toFock_J ε₃ ε₁ N₂).trans (miura_one_eq (mul_level₃ ε₃ ε₁) N₂))
  have e3' : toBosons₃ ε₁ ε₂ N₃ (J (ε₁ : R) ε₂ _) = ∑ i, MultiHeisenbergVOA.J i :=
    (toFock_J ε₁ ε₂ N₃).trans (miura_one_eq (mul_level₃ ε₁ ε₂) N₃)
  unfold corner cornerLevel
  rw [hom_comp_apply, hom_comp_apply, coprod_J, map_add, tensorHom_tmul, tensorHom_tmul,
    hom_id_apply, hom_id_apply, coprod_J, VertexAlgHom.map_vac, vac_tensor, TensorProduct.tmul_add,
    map_add, map_add]
  simp only [tensorHom_tmul, VertexAlgHom.map_vac, e1', e2', e3']
  abel

/-- The corner algebra `Y_{N₁N₂N₃}`: the image of `W_{1+∞}` in the bosons of the three kinds, as in Bershtein, Feigin,
Merzon, arXiv:1512.08779, Remark 5.1 (`q`-deformed). Litvinov, Spodyneiko, arXiv:1609.06271, use screening operators. -/
def cornerAlgebra (N₁ N₂ N₃ : ℕ) : VertexSubalgebra R
    (MultiHeisenbergVOA R N₁ (level₃ ε₂ ε₃) ⊗[R] (MultiHeisenbergVOA R N₂ (level₃ ε₃ ε₁) ⊗[R]
      MultiHeisenbergVOA R N₃ (level₃ ε₁ ε₂))) :=
  VertexSubalgebra.map (corner ε₁ ε₂ ε₃ h N₁ N₂ N₃) (VertexSubalgebra.top _)

end Bosons

/-- The truncation curves `N₁/λ₁ + N₂/λ₂ + N₃/λ₃ = 1` in the parameters `λᵢ = -ψσ₃/εᵢ` of Procházka and Rapčák,
arXiv:1808.08837, (3.2) and (3.6), are the condition `σ₃ψ = -(N₁ε₁ + N₂ε₂ + N₃ε₃)`, if `ψ` and the `εᵢ` are not zero. -/
theorem truncation_curve {K : Type*} [Field K] {ε₁ ε₂ ε₃ ψ : K} (h₁ : ε₁ ≠ 0) (h₂ : ε₂ ≠ 0)
    (h₃ : ε₃ ≠ 0) (hψ : ψ ≠ 0) (N₁ N₂ N₃ : ℕ) :
    (N₁ / (-(ψ * (ε₁ * ε₂ * ε₃)) / ε₁) + N₂ / (-(ψ * (ε₁ * ε₂ * ε₃)) / ε₂) +
      N₃ / (-(ψ * (ε₁ * ε₂ * ε₃)) / ε₃) : K) = 1 ↔
      ε₁ * ε₂ * ε₃ * ψ = -(N₁ * ε₁ + N₂ * ε₂ + N₃ * ε₃) := by
  have h0 : ψ * (ε₁ * ε₂ * ε₃) ≠ 0 := mul_ne_zero hψ (mul_ne_zero (mul_ne_zero h₁ h₂) h₃)
  have e : (N₁ / (-(ψ * (ε₁ * ε₂ * ε₃)) / ε₁) + N₂ / (-(ψ * (ε₁ * ε₂ * ε₃)) / ε₂) +
      N₃ / (-(ψ * (ε₁ * ε₂ * ε₃)) / ε₃) : K) =
      -(N₁ * ε₁ + N₂ * ε₂ + N₃ * ε₃) / (ψ * (ε₁ * ε₂ * ε₃)) := by
    field_simp
    ring
  rw [e, div_eq_one_iff_eq h0]
  constructor
  · intro h; rw [h]; ring
  · intro h; rw [← h]; ring

end W1Inf

end W1Infinity
