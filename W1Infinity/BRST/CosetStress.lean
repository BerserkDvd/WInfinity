module

public import VertexAlgebraTools.Conformal.Cosets
public import W1Infinity.BRST.CosetCohomology
public import W1Infinity.BRST.MatterStress
public import W1Infinity.LowSpin

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The conformal vectors of the cosets and of the BRST reductions

Let `A` be the matter algebra of the BRST reduction, that is `V^Ψ(𝔤𝔩(N|L)) ⊗ Sb` for `N = M` and `V^Ψ(𝔤𝔩(M+1|L))` for
`N = M + 1`. Let `ω` be its conformal vector, `matterStress p Ψ` in the first case and `glStress (oneParity p) Ψ` in the
second case. The currents of `𝔤𝔩(M|L)` in `A` have the level `Ψ - 1`. Let `Ω` be their Sugawara vector. The vectors
`T = cosetT p Ψ` and `T = oneT p Ψ` in the cosets are defined by explicit formulas in `W1Infinity.BRST.Fields`. For
irrational `Ψ` they are the images of the conformal vector of `W_{1+∞}` (`W1Infinity.BRST.CosetQuotients`). In this file
`Ψ` is only assumed to be different from `0` and `1`.

* `cosetT_eq`, `oneT_eq`: `T = ω - Ω`. So `T` is given by the construction of Goddard, Kent and Olive.
* `cosetVirasoro`, `oneVirasoro`: `T` is a conformal vector of the coset, and its central charge is the difference of
  the central charges of `ω` and `Ω`. It agrees with the central charge of `W_{1+∞}`
  (`cosetVirasoro_centralCharge`, `oneVirasoro_centralCharge`).
* `matterCurrents_matterStress`, `oneCurrents_glStress`: the currents of `𝔤𝔩(M|L)` are primary fields of the weight one
  for `ω`.
* `totalStress p Ψ ω` is the total conformal vector of the BRST complex `A ⊗ V^{1-Ψ}(𝔤𝔩(M|L)) ⊗ ghosts`, the sum of the
  conformal vectors of the three factors (`totalVirasoro`). It has the same central charge as `T`
  (`totalVirasoro_centralCharge`).
* `matterCosetHom_cosetT`, `oneCosetHom_oneT`: the total conformal vector is a cocycle relative to every set of matrix
  units, and its class is the class of `T ⊗ 1 ⊗ 1`. So for irrational `Ψ` the isomorphisms from the cosets to the BRST
  cohomology (`matterCosetEquiv`, `oneCosetEquiv`) map `T` to the class of the total conformal vector.

The case `N = M - 1` is the case `N = M + 1` at the level `1 - Ψ`. For `N = M + n` with any `n ≥ 1` the matter algebra
is a Drinfeld–Sokolov reduction. The corresponding statements are in `W1Infinity.BRST.Hook.HookCosetStress`.

*Proof.* The first statement is an identity between normal ordered products (`W1Infinity.BRST.StressFormulas`). The
second one follows from it, because `T` commutes with the currents (`cosetT_mem`, `oneT_mem`). For the same reason the
currents have the same products with `ω` as with `Ω`, so they are primary. The last statement holds for every matter
algebra with a vector `ω` for which the currents are primary (`MatterEmbedding.class_conformalVector`): the sum of
`Ω` and of the conformal vectors of the other two factors is a coboundary.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open VertexAlgebraTools VertexSuperAlgebra LinearOPE
open GeneralLinear (gl glForm glData glForm_add_glForm_neg)
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I]

/-! ### The construction of Goddard, Kent and Olive -/

section Identities

variable (p : I → Parity) {Ψ : K} (h0 : Ψ ≠ 0)
include h0

/-- **The currents of `𝔤𝔩(M|L)` are primary fields of the weight one** for the conformal vector `ω` of the matter
algebra `V^Ψ(𝔤𝔩(M+1|L))`: `X₍₁₎ω = X`, and `X₍ₙ₎ω = 0` for all other `n ≥ 0`, for every current `X`. -/
theorem oneCurrents_glStress (a : I × I) (n : ℕ) :
    prod (𝕜 := K) (n : ℤ) ((oneCurrents p Ψ).X a) (glStress (oneParity p) Ψ) =
      if n = 1 then (oneCurrents p Ψ).X a else 0 := by
  rw [glStress_eq _ h0]
  exact (vglCurrents (oneParity p) Ψ).X_Ω _ (GeneralLinear.isSugawaraForm_glForm _ _ Ψ) (some a.1, some a.2) n

variable (h1 : Ψ ≠ 1)

/-- **`T` is the difference of two conformal vectors for `N = M`**: `T = ω - Ω`, where `ω` is the conformal vector of
`V^Ψ(𝔤𝔩(N|L)) ⊗ Sb`, and `Ω` is the Sugawara vector of the total currents, which have the level `Ψ - 1`. -/
theorem cosetT_eq : cosetT p Ψ =
    matterStress p Ψ - (matterCurrents p Ψ).Ω (levelInverse p (sub_ne_zero.mpr h1)) := by
  have : CharZero K := algebraRat.charZero K
  have h2 := sub_ne_zero.mpr h1
  rw [cosetT, StressFormulas.matterT'_eq (matter_hasOPE p Ψ), matterStress_eq p h0, Ω_levelInverse,
    show (matterCurrents p Ψ).X = _ from funext (totalCurrent_eq p Ψ), smul_sub, smul_smul, smul_smul]
  congr 2 <;> field_simp

/-- **`T` is the difference of two conformal vectors for `N = M + 1`**: `T = ω - Ω`, where `ω` is the conformal vector
of `V^Ψ(𝔤𝔩(M+1|L))`, and `Ω` is the Sugawara vector of the currents of `𝔤𝔩(M|L)`, which have the level `Ψ - 1`. -/
theorem oneT_eq : oneT p Ψ =
    glStress (oneParity p) Ψ - (oneCurrents p Ψ).Ω (levelInverse p (sub_ne_zero.mpr h1)) := by
  have : CharZero K := algebraRat.charZero K
  have h2 := sub_ne_zero.mpr h1
  rw [oneT, StressFormulas.oneT'_eq (gen_hasOPE _), glStress, Ω_levelInverse, smul_sub, smul_smul, smul_smul]
  congr 2 <;> field_simp

include h1

/-- **The total currents of `𝔤𝔩(N|L)` are primary fields of the weight one** for the conformal vector `ω` of the matter
algebra `V^Ψ(𝔤𝔩(N|L)) ⊗ Sb`: `X₍₁₎ω = X`, and `X₍ₙ₎ω = 0` for all other `n ≥ 0`, for every total current `X`. -/
theorem matterCurrents_matterStress (a : I × I) (n : ℕ) :
    prod (𝕜 := K) (n : ℤ) ((matterCurrents p Ψ).X a) (matterStress p Ψ) =
      if n = 1 then (matterCurrents p Ψ).X a else 0 :=
  (matterCurrents p Ψ).primary_of_sub_mem _ (GeneralLinear.isSugawaraForm_glForm _ _ (Ψ - 1))
      (cosetT_eq p h0 h1 ▸ cosetT_mem p) a n

end Identities

/-! ### The conformal vectors of the cosets -/

/-- **The conformal vector of a commutant.** Let `φ` be a family of vectors with the operator products `D` in a vertex
superalgebra `W`, let `v` be a conformal vector of `W`, and let `u` be a conformal vector of the vertex superalgebra of
`D`, with the image `u'` in `W`. If `t = v - u'` belongs to the commutant of the family, then `t` is a conformal vector
of the commutant. Its central charge is the difference of the central charges of `v` and `u`. -/
def commutantVirasoro {G W : Type*} [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W] {D : LinearOPE K G}
    {φ : G → W} (h : HasOPE D φ) (v : VirasoroElement K W) (u : VirasoroElement K D.Voa) {t : W}
    (ht : t ∈ (commutant K h.homog).carrier) (e : t = v.omega - h.lift u.omega) :
    VirasoroElement K (commutant K h.homog).carrier :=
  -- the commutant of the family is the commutant of the image of the vertex superalgebra of `D`
  have hc : ∀ w, w ∈ commutantOfSubalgebra K (VertexAlgHom.rangeSubva h.lift) ↔
      w ∈ (commutant K h.homog).carrier := fun w => by
    rw [mem_commutant_iff_lift]
    exact ⟨fun hw v n => hw _ ⟨v, rfl⟩ n, by rintro hw _ ⟨v, rfl⟩ n; exact hw v n⟩
  let g := VertexAlgebraTools.gkoCosetVirasoro h.lift v u (e ▸ (hc t).mpr ht)
  have hg : ∀ a b : (commutantOfSubalgebra K (VertexAlgHom.rangeSubva h.lift)).carrier, a = b →
    a.1 = b.1 := fun _ _ => congrArg Subtype.val
  { omega := ⟨t, ht⟩
    centralCharge := v.centralCharge - u.centralCharge
    omega_even := by subst e; exact Subtype.ext (hg _ _ g.omega_even)
    L_neg_one_eq_T := by subst e; exact fun a => Subtype.ext (hg _ _ (g.L_neg_one_eq_T ⟨a.1, (hc _).mpr a.2⟩))
    omega_zero := by subst e; exact Subtype.ext (hg _ _ g.omega_zero)
    omega_one := by subst e; exact Subtype.ext (hg _ _ g.omega_one)
    omega_two := by subst e; exact Subtype.ext (hg _ _ g.omega_two)
    omega_three := by subst e; exact Subtype.ext (hg _ _ g.omega_three)
    omega_ge_four := by subst e; exact fun n hn => Subtype.ext (hg _ _ (g.omega_ge_four n hn)) }

/-- The homomorphism that is defined by a family of currents maps the conformal vector of `V^k(𝔤𝔩(N|L))` to the Sugawara
vector of the currents. -/
private theorem lift_glStress {p : I → Parity} {W : Type*} [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W]
    {k : K} (hk : k ≠ 0) {φ : I × I → W} (h : HasOPE (glOPE p (k - sdim K p) 1) φ)
      {κ : VertexAlgebraTools.InvariantForm (gl K p)}
    (X : AffineCurrents κ W) (hX : X.X = φ) : h.lift (glStress p k) = X.Ω (levelInverse p hk) := by
  rw [Ω_levelInverse, hX, glStress]
  simp only [casimirVector, map_smul, map_sum, VertexAlgHom.map_prod, HasOPE.lift_gen]

section Cosets

variable (p : I → Parity) {Ψ : K} (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1)

/-- **`T` is a conformal vector of the coset for `N = M`.** Its central charge is the difference of the central charges
of `V^Ψ(𝔤𝔩(N|L)) ⊗ Sb` and `V^{Ψ-1}(𝔤𝔩(N|L))`. -/
def cosetVirasoro : VirasoroElement K (cornerCoset p Ψ).carrier :=
  commutantVirasoro (totalCurrent_hasOPE p Ψ) (matterVirasoro p h0) (glVirasoro p (sub_ne_zero.mpr h1))
    (cosetT_mem p) (by
      rw [cosetT_eq p h0 h1, ← lift_glStress _ (totalCurrent_hasOPE p Ψ) (matterCurrents p Ψ) rfl]
      rfl)

/-- **`T` is a conformal vector of the coset for `N = M + 1`.** Its central charge is the difference of the central
charges of `V^Ψ(𝔤𝔩(M+1|L))` and `V^{Ψ-1}(𝔤𝔩(M|L))`. -/
def oneVirasoro : VirasoroElement K (oneCoset p Ψ).carrier :=
  commutantVirasoro (oneCurr_hasOPE p Ψ) (glVirasoro (oneParity p) h0) (glVirasoro p (sub_ne_zero.mpr h1))
    (oneT_mem p) (by
      rw [oneT_eq p h0 h1, ← lift_glStress _ (oneCurr_hasOPE p Ψ) (oneCurrents p Ψ) rfl]
      rfl)

/-- The central charge of the coset for `N = M` is `d(d² - 1)/(Ψ(Ψ - 1)) - d` with `d = N - L`. This is the central
charge of `W_{1+∞}` for the parameters `ε₁ = 1`, `ε₂ = -Ψ` and the level `-d/(Ψ(Ψ - 1))`, which is the level of the
current `J` of the coset. -/
theorem cosetVirasoro_centralCharge :
    (cosetVirasoro p h0 h1).centralCharge = sdim K p * (sdim K p ^ 2 - 1) / (Ψ * (Ψ - 1)) - sdim K p ∧
      (cosetVirasoro p h0 h1).centralCharge = centralCharge 1 (-Ψ) (-(sdim K p) / (Ψ * (Ψ - 1))) := by
  have h2 := sub_ne_zero.mpr h1
  rw [show (cosetVirasoro p h0 h1).centralCharge = sdim K p ^ 2 - sdim K p * (sdim K p ^ 2 - 1) / Ψ - sdim K p -
    (sdim K p ^ 2 - sdim K p * (sdim K p ^ 2 - 1) / (Ψ - 1)) from rfl]
  unfold W1Infinity.centralCharge sigma₂ sigma₃ eps₃
  constructor <;> field_simp <;> ring

/-- The central charge of the coset for `N = M + 1` is `2d + 1 - d(d + 1)(d + 2)/Ψ + d(d² - 1)/(Ψ - 1)` with
`d = M - L`. This is the central charge of `W_{1+∞}` for the parameters `ε₁ = 1`, `ε₂ = -Ψ` and the level
`1/Ψ - d/(Ψ(Ψ - 1))`, which is the level of the current `J` of the coset. -/
theorem oneVirasoro_centralCharge :
    (oneVirasoro p h0 h1).centralCharge = 2 * sdim K p + 1 - sdim K p * (sdim K p + 1) * (sdim K p + 2) / Ψ +
        sdim K p * (sdim K p ^ 2 - 1) / (Ψ - 1) ∧
      (oneVirasoro p h0 h1).centralCharge = centralCharge 1 (-Ψ) (Ψ⁻¹ + -(sdim K p) / (Ψ * (Ψ - 1))) := by
  have h2 := sub_ne_zero.mpr h1
  rw [show (oneVirasoro p h0 h1).centralCharge = sdim K (oneParity p) ^ 2 -
    sdim K (oneParity p) * (sdim K (oneParity p) ^ 2 - 1) / Ψ -
    (sdim K p ^ 2 - sdim K p * (sdim K p ^ 2 - 1) / (Ψ - 1)) from rfl, sdim_oneParity]
  unfold W1Infinity.centralCharge sigma₂ sigma₃ eps₃
  constructor <;> field_simp <;> ring

end Cosets

/-! ### The total conformal vector of the BRST complex -/

section Total

variable (p : I → Parity) {A : Type*} [AddCommGroup A] [Module K A] [VertexSuperAlgebra K A]

/-- **The total conformal vector of the BRST complex** `A ⊗ V^{1-Ψ}(𝔤𝔩(M|L)) ⊗ ghosts`, where `ω` is the conformal
vector of the matter algebra `A`. It is the sum of `ω`, of the Sugawara vector of the affine algebra
`V^{1-Ψ}(𝔤𝔩(M|L))`, and of the conformal vector `-∑ b_ab ∂c^ab` of the ghosts. -/
def totalStress (Ψ : K) (ω : A) : A ⊗[K] (VGl p (1 - Ψ) ⊗[K] Ghosts K p) :=
  ω ⊗ₜ vac (𝕜 := K) (V := VGl p (1 - Ψ) ⊗[K] Ghosts K p) + vac (𝕜 := K) (V := A) ⊗ₜ
    (glStress p (1 - Ψ) ⊗ₜ vac (𝕜 := K) (V := Ghosts K p) +
      vac (𝕜 := K) (V := VGl p (1 - Ψ)) ⊗ₜ (ghostFields (gl K p)).Ω)

/-- The zero mode of the vector `-∑ b_ab ∂c^ab` is the translation operator of the algebra of the ghosts. -/
private theorem ghost_zeroMode (v : Ghosts K p) :
    prod (𝕜 := K) 0 (ghostFields (gl K p)).Ω v = T (𝕜 := K) v := by
  refine zeroMode_eq_T (f := VertexAlgHom.id _) (ghostFields (gl K p)).Ω_even (fun a => ?_) Function.surjective_id v
  rcases a with a | a
  · exact (ghostFields (gl K p)).Ω_c a 0
  · exact (ghostFields (gl K p)).Ω_b a 0

/-- **The vector `-∑ b_ab ∂c^ab` is a conformal vector** of the algebra of the ghosts of `𝔤𝔩(M|L)`. Its central charge
is `-2d²` with `d = M - L`. -/
def ghostVirasoro : VirasoroElement K (Ghosts K p) :=
  let v := (ghostFields (gl K p)).virasoro (by exact ghost_zeroMode p)
  have hc : v.centralCharge = -2 * sdim K p ^ 2 := by
    have h : ∀ x : I × I, (gl K p).s x = sgn K (p x.1) * sgn K (p x.2) := fun x =>
      (sgn_eq _).symm.trans (sgn_add _ _)
    change -2 * ∑ x, (gl K p).s x = _
    rw [Fintype.sum_prod_type]
    simp only [h, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← sdim, sq]
  { v with
    centralCharge := -2 * sdim K p ^ 2
    omega_three := hc ▸ v.omega_three }

/-- **The total conformal vector is a conformal vector** of the BRST complex, if `ω` is a conformal vector of the matter
algebra. -/
def totalVirasoro {Ψ : K} (h1 : Ψ ≠ 1) (v : VirasoroElement K A) :
    VirasoroElement K (A ⊗[K] (VGl p (1 - Ψ) ⊗[K] Ghosts K p)) :=
  VertexAlgebraTools.tensorVirasoro v
    (VertexAlgebraTools.tensorVirasoro (glVirasoro p (sub_ne_zero.mpr h1.symm)) (ghostVirasoro p))

/-- The conformal vector of `totalVirasoro` is the total conformal vector `totalStress`. -/
theorem totalVirasoro_omega {Ψ : K} (h1 : Ψ ≠ 1) (v : VirasoroElement K A) :
    (totalVirasoro p h1 v).omega = totalStress p Ψ v.omega := rfl

/-- **The central charge of the total conformal vector** is the difference of the central charges of the matter algebra
and of `V^{Ψ-1}(𝔤𝔩(M|L))`. So for `N = M` and for `N = M + 1` it is the central charge of the coset. -/
theorem totalVirasoro_centralCharge {Ψ : K} (h1 : Ψ ≠ 1) (v : VirasoroElement K A) :
    (totalVirasoro p h1 v).centralCharge = v.centralCharge - (glVirasoro p (sub_ne_zero.mpr h1)).centralCharge := by
  have h2 := sub_ne_zero.mpr h1
  have h3 := sub_ne_zero.mpr h1.symm
  change v.centralCharge + (sdim K p ^ 2 - sdim K p * (sdim K p ^ 2 - 1) / (1 - Ψ) + -2 * sdim K p ^ 2) =
    v.centralCharge - (sdim K p ^ 2 - sdim K p * (sdim K p ^ 2 - 1) / (Ψ - 1))
  field_simp
  ring

variable {p} {Ψ : K} (h1 : Ψ ≠ 1) (X : AffineCurrents (glForm K p (Ψ - 1 - sdim K p) 1) A)

/-- The inverse of the difference of the forms of the two families of currents in the BRST complex. -/
private def diffInverse : VertexAlgebraTools.InverseForm ((glForm K p (Ψ - 1 - sdim K p) 1).sub
    (glForm K p (-(Ψ - 1) - sdim K p) 1)) :=
  (levelInverse p (sub_ne_zero.mpr h1)).congr fun a b => by
    simp only [InvariantForm.sub, GeneralLinear.glForm]; ring

/-- The total conformal vector in the form in which it occurs in `MatterEmbedding.class_conformalVector`. -/
private theorem totalStress_eq (ω : A) : totalStress p Ψ ω = VertexAlgebraTools.tensorInlHom ω +
    (glData X (auxCurrents p Ψ)).X₂.Ω (diffInverse h1).neg + (glData X (auxCurrents p Ψ)).F.Ω := by
  have h2 : (auxCurrents p Ψ).Ω (diffInverse h1).neg = glStress p (1 - Ψ) := by
    have h3 : (auxCurrents p Ψ).Ω (diffInverse h1).neg =
        -(auxCurrents p Ψ).Ω (levelInverse p (sub_ne_zero.mpr h1)) := by
      simp only [AffineCurrents.Ω, InverseForm.neg, neg_smul, Finset.sum_neg_distrib]
      rfl
    rw [h3, Ω_levelInverse, ← neg_smul, glStress, show (2 * (1 - Ψ))⁻¹ = -(2 * (Ψ - 1))⁻¹ by rw [← inv_neg]; ring]
    rfl
  have h3 : (glData X (auxCurrents p Ψ)).X₂.Ω (diffInverse h1).neg =
      VertexAlgebraTools.tensorInrHom (VertexAlgebraTools.tensorInlHom (glStress p (1 - Ψ))) := by
    rw [← h2]
    simp only [AffineCurrents.Ω, map_sum, map_smul, VertexAlgHom.map_prod]
    rfl
  have h4 : (glData X (auxCurrents p Ψ)).F.Ω =
      VertexAlgebraTools.tensorInrHom (VertexAlgebraTools.tensorInrHom (ghostFields (gl K p)).Ω) := by
    simp only [GhostFields.Ω, map_neg, map_sum, VertexAlgHom.map_prod, VertexAlgHom.map_T]
    rfl
  rw [h3, h4]
  exact (congrArg (VertexAlgebraTools.tensorInlHom ω + ·) (map_add VertexAlgebraTools.tensorInrHom _ _)).trans
    (add_assoc _ _ _).symm

variable {ω : A} (hω : ∀ (a : I × I) (n : ℕ), prod (𝕜 := K) (n : ℤ) (X.X a) ω = if n = 1 then X.X a else 0)
  (J : Set (I × I))

include h1 X hω

/-- **The total conformal vector is a cocycle.** Let the matter algebra `A` have currents of `𝔤𝔩(M|L)` of the level
`Ψ - 1` that are primary fields of the weight one for the vector `ω`. Then the total conformal vector for `ω` is a
cocycle of the BRST complex relative to every set `J` of matrix units. -/
theorem totalStress_mem_cocycles : totalStress p Ψ ω ∈ (glData X (auxCurrents p Ψ)).matter.cocycles J 0 := by
  obtain ⟨-, hz, -⟩ :=
    (complexEmbedding X (auxCurrents p Ψ) (glForm_add_glForm_neg K p (Ψ - 1)) (glOPE_isLie p _ _).vac_ne_zero
    (auxCurrents_gen p Ψ)).class_conformalVector (diffInverse h1) J (fun a => hω a 0) (fun a => hω a 1)
    fun a n hn => (hω a n).trans (ite_eq_right (by omega))
  rw [totalStress_eq h1 X]
  exact hz

/-- **The class of the total conformal vector.** Let the matter algebra `A` have currents of `𝔤𝔩(M|L)` of the level
`Ψ - 1` that are primary fields of the weight one for the vector `ω`, let `Ω` be their Sugawara vector, and let
`t = ω - Ω`. Then the homomorphism from the commutant of the currents to the BRST cohomology relative to `J` maps `t` to
the class of the total conformal vector for `ω`. -/
theorem toCohomology_eq_class_totalStress {t : A} (ht : t ∈ (commutant K X.par).carrier)
    (e : t = ω - X.Ω (levelInverse p (sub_ne_zero.mpr h1))) :
    (complexEmbedding X (auxCurrents p Ψ) (glForm_add_glForm_neg K p (Ψ - 1)) (glOPE_isLie p _ _).vac_ne_zero
      (auxCurrents_gen p Ψ)).toCohomology J ⟨t, ht⟩ = (glData X (auxCurrents p Ψ)).matter.cohomologyClass J
        ⟨totalStress p Ψ ω, totalStress_mem_cocycles h1 X hω J⟩ := by
  obtain ⟨_, _, h⟩ :=
    (complexEmbedding X (auxCurrents p Ψ) (glForm_add_glForm_neg K p (Ψ - 1)) (glOPE_isLie p _ _).vac_ne_zero
    (auxCurrents_gen p Ψ)).class_conformalVector (diffInverse h1) J (fun a => hω a 0) (fun a => hω a 1)
    fun a n hn => (hω a n).trans (ite_eq_right (by omega))
  subst e
  exact h.symm.trans (congrArg _ (Subtype.ext (totalStress_eq h1 X ω).symm))

end Total

/-! ### The conformal vectors of the BRST reductions -/

section Reductions

variable (p : I → Parity) {Ψ : K} (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1) (J : Set (I × I))
include h0 h1

/-- **The total conformal vector of the BRST complex for `N = M` is a cocycle** relative to every set `J` of matrix
units. -/
theorem totalStress_matterStress_mem :
    totalStress p Ψ (matterStress p Ψ) ∈ (gaugeData (matterCurrents p Ψ)).matter.cocycles J 0 :=
  totalStress_mem_cocycles h1 (matterCurrents p Ψ) (matterCurrents_matterStress p h0 h1) J

/-- **The conformal vector of the BRST reduction for `N = M`.** The homomorphism `v ↦ [v ⊗ 1 ⊗ 1]` from the coset to the
BRST cohomology relative to `J` maps `T` to the class of the total conformal vector. -/
theorem matterCosetHom_cosetT : matterCosetHom p Ψ J ⟨cosetT p Ψ, cosetT_mem p⟩ =
    (gaugeData (matterCurrents p Ψ)).matter.cohomologyClass J
      ⟨totalStress p Ψ (matterStress p Ψ), totalStress_matterStress_mem p h0 h1 J⟩ :=
  toCohomology_eq_class_totalStress h1 (matterCurrents p Ψ) (matterCurrents_matterStress p h0 h1) J
    (cosetT_mem p) (cosetT_eq p h0 h1)

/-- **The total conformal vector of the BRST complex for `N = M + 1` is a cocycle** relative to every set `J` of matrix
units. -/
theorem totalStress_glStress_mem :
    totalStress p Ψ (glStress (oneParity p) Ψ) ∈ (gaugeData (oneCurrents p Ψ)).matter.cocycles J 0 :=
  totalStress_mem_cocycles h1 (oneCurrents p Ψ) (oneCurrents_glStress p h0) J

/-- **The conformal vector of the BRST reduction for `N = M + 1`.** The homomorphism `v ↦ [v ⊗ 1 ⊗ 1]` from the coset to
the BRST cohomology relative to `J` maps `T` to the class of the total conformal vector. -/
theorem oneCosetHom_oneT : oneCosetHom p Ψ J ⟨oneT p Ψ, oneT_mem p⟩ =
    (gaugeData (oneCurrents p Ψ)).matter.cohomologyClass J
      ⟨totalStress p Ψ (glStress (oneParity p) Ψ), totalStress_glStress_mem p h0 h1 J⟩ :=
  toCohomology_eq_class_totalStress h1 (oneCurrents p Ψ) (oneCurrents_glStress p h0) J (oneT_mem p)
    (oneT_eq p h0 h1)

end Reductions

end W1Infinity.BRST
