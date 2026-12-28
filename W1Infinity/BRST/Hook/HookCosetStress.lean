module

public import W1Infinity.BRST.CosetStress
public import W1Infinity.BRST.Hook.Corner
public import W1Infinity.BRST.Hook.HookVirasoro

import W1Infinity.BRST.Hook.ColumnStress

/-!
# The conformal vector of the coset of the Drinfeld–Sokolov reduction

Let `W` be the Drinfeld–Sokolov reduction of `V^Ψ(𝔤𝔩(M+n|L))` for the nilpotent element with one Jordan block of the
size `n ≥ 1` (`HookReduction p q Ψ`). It has the conformal vector `[ω]` (`reductionStress`), the class of the vector `ω`
of `HookStress`. Let `Ω` be the Sugawara vector of the currents of `𝔤𝔩(M|L)` in `W`, which have the level `Ψ - 1`. The
commutant of these currents in `W` is realized as the algebra `hookCoset p q Ψ` of vectors in the affine algebra of `𝔭`.
The vector `T = hookField p q Ψ 1` in this algebra is defined by an explicit formula. For irrational `Ψ` it is the image
of the conformal vector of `W_{1+∞}` (`exists_hook_hom`). In this file `Ψ` is only assumed to be different from `0` and
`1`, except for the last statement.

* `cosetClass_hookField_one`: the class of `T` in `W` is `[ω] - Ω`. So `T` is given by the construction of Goddard, Kent
  and Olive.
* `hookCosetVirasoro`: `T` is a conformal vector of the coset. Its central charge is the central charge of `W_{1+∞}` for
  the parameters `ε₁ = 1`, `ε₂ = -Ψ` and the level of the corner algebra `Y_{L,M,M+n}`
  (`hookCosetVirasoro_centralCharge`).
* `hookCosetHom_hookField_one`: consider the BRST complex `W ⊗ V^{1-Ψ}(𝔤𝔩(M|L)) ⊗ ghosts`. Its total conformal vector is
  the sum of the conformal vectors of the three factors (`totalStress p Ψ [ω]`). It is a cocycle relative to every set
  `J` of matrix units, and its class is the class of `[T] ⊗ 1 ⊗ 1`. It has the same central charge as `T`
  (`totalVirasoro_reductionVirasoro_centralCharge`).
* `exists_YAlgebra_equiv_totalStress`: for irrational `Ψ = -ε₂/ε₁` the isomorphism from the corner algebra
  `Y_{L,M,M+n}` to the BRST reduction maps the conformal vector to the class of the total conformal vector.

The corresponding statements for the cases `N = M` and `N = M + 1`, in which there is no Drinfeld–Sokolov reduction, are
in `W1Infinity.BRST.CosetStress`.

*Proof.* A class in `W` is determined by its representative in the affine algebra of `𝔭`. The representative of `[ω]` is
calculated in `StressRepresentative`, and `T` is expressed by the currents in `ColumnStress`. The difference is the
Sugawara vector of the currents of `𝔤𝔩(M|L)`. The other statements follow from this by general theorems. A difference of
two conformal vectors that belongs to the commutant is a conformal vector of the commutant (`commutantVirasoro`). The
statement on the BRST complex holds for every matter algebra with a conformal vector for which the currents of
`𝔤𝔩(M|L)` are primary fields of the weight one (`toCohomology_eq_class_totalStress`). For `[ω]` this is
`reductionCurr_reductionStress`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra W1Infinity.Fock VertexSuperAlgebra LinearOPE W1Inf
open Cohomology (virasoroOfInjective)

universe u

/-! ### The field `T` as a difference of two conformal vectors -/

section Main

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (p : I → Parity)
  (q : Fin n) {Ψ : K} (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1)

/-- The representative of the Sugawara vector of the currents of `𝔤𝔩(M|L)`. -/
private theorem representative_Ω : representative p q Ψ
    ((reductionCurrents p q Ψ).Ω (levelInverse p (sub_ne_zero.mpr h1))) =
      (2 * (Ψ - 1))⁻¹ • casimirVector K p (innerCurr p q Ψ) := by
  rw [Ω_levelInverse, map_smul, casimirVector, casimirVector, map_sum]
  simp only [map_sum, map_smul, VertexAlgHom.map_prod]
  refine congrArg _ (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => congrArg _ (congrArg₂
    (fun x y => prod (𝕜 := K) (-1) x y) ?_ ?_))
  exacts [representative_reductionCurr p q Ψ (a, b), representative_reductionCurr p q Ψ (b, a)]

/-- **The field `T` is the difference of two conformal vectors**: the class of `T` in the reduction is `[ω] - Ω`, where
`[ω]` is the conformal vector of the reduction, and `Ω` is the Sugawara vector of the currents of `𝔤𝔩(M|L)`, which have
the level `Ψ - 1`. -/
theorem cosetClass_hookField_one : (cosetClass p q Ψ ⟨hookField p q Ψ 1, hookField_mem p q h0 h1 1⟩).1 =
    reductionStress p q h0 - (reductionCurrents p q Ψ).Ω (levelInverse p (sub_ne_zero.mpr h1)) := by
  refine representative_injective p q Ψ ((representative_hookClass p q Ψ _).trans ?_)
  rw [map_sub, representative_reductionStress p q h0, representative_Ω p q h1]
  exact hookField_one_eq p q h0 h1

/-! ### The conformal vector of the coset -/

/-- The homomorphism from `V^{Ψ-1}(𝔤𝔩(M|L))` to the reduction that is defined by the currents maps the conformal vector
to the Sugawara vector of the currents. -/
theorem lift_glStress_reductionCurr : (reductionCurr_hasOPE p q Ψ).lift (glStress p (Ψ - 1)) =
    (reductionCurrents p q Ψ).Ω (levelInverse p (sub_ne_zero.mpr h1)) := by
  rw [Ω_levelInverse, glStress]
  simp only [casimirVector, map_smul, map_sum, VertexAlgHom.map_prod, HasOPE.lift_gen]
  rfl

/-- **`T` is a conformal vector of the coset** `Com(𝔤𝔩(M|L), W)`, for `Ψ ≠ 0, 1`. Its central charge is the difference
of the central charges of `W` and of `V^{Ψ-1}(𝔤𝔩(M|L))`. -/
def hookCosetVirasoro : VirasoroElement K (hookCoset p q Ψ).carrier :=
  virasoroOfInjective (f := cosetClass p q Ψ) (cosetClass_bijective p q Ψ).1
    (commutantVirasoro (reductionCurr_hasOPE p q Ψ) (reductionVirasoro p q h0) (glVirasoro p (sub_ne_zero.mpr h1))
      (cosetClass p q Ψ ⟨hookField p q Ψ 1, hookField_mem p q h0 h1 1⟩).2 (by
        refine (cosetClass_hookField_one p q h0 h1).trans ?_
        rw [← lift_glStress_reductionCurr p q h1]
        rfl))
    (ω := ⟨hookField p q Ψ 1, hookField_mem p q h0 h1 1⟩) rfl

/-- The conformal vector of `hookCosetVirasoro` is `T`. -/
theorem hookCosetVirasoro_omega : (hookCosetVirasoro p q h0 h1).omega.1 = hookField p q Ψ 1 := rfl

/-- **The central charge of the coset** is the central charge of `W_{1+∞}` for the parameters `ε₁ = 1`, `ε₂ = -Ψ` and
the level `hookLevel p n Ψ` of the corner algebra `Y_{L,M,M+n}`. -/
theorem hookCosetVirasoro_centralCharge :
    (hookCosetVirasoro p q h0 h1).centralCharge = centralCharge 1 (-Ψ) (hookLevel p n Ψ) :=
  reductionVirasoro_centralCharge_sub p q h0 h1

/-! ### The class of the total conformal vector -/

include h1 in
/-- **The total conformal vector of the BRST complex** `W ⊗ V^{1-Ψ}(𝔤𝔩(M|L)) ⊗ ghosts` is a cocycle relative to every
set `J` of matrix units. -/
theorem totalStress_reductionStress_mem (J : Set (I × I)) :
    totalStress p Ψ (reductionStress p q h0) ∈ (gaugeData (reductionCurrents p q Ψ)).matter.cocycles J 0 :=
  totalStress_mem_cocycles h1 (reductionCurrents p q Ψ) (reductionCurr_reductionStress p q h0) J

/-- **The total conformal vector of the BRST complex has the same central charge as the coset.** It is the conformal
vector `totalVirasoro` for the conformal vector `[ω]` of the matter algebra `W`. -/
theorem totalVirasoro_reductionVirasoro_centralCharge :
    (totalVirasoro p h1 (reductionVirasoro p q h0)).centralCharge = (hookCosetVirasoro p q h0 h1).centralCharge :=
  totalVirasoro_centralCharge p h1 _

/-- **The conformal vector of the BRST reduction for `N = M + n`.** The homomorphism `v ↦ [[v] ⊗ 1 ⊗ 1]` from the coset
to the BRST cohomology relative to `J` maps `T` to the class of the total conformal vector of the complex
`W ⊗ V^{1-Ψ}(𝔤𝔩(M|L)) ⊗ ghosts`, where `W` is the Drinfeld–Sokolov reduction with its conformal vector `[ω]`. -/
theorem hookCosetHom_hookField_one (J : Set (I × I)) :
    hookCosetHom p q Ψ J ⟨hookField p q Ψ 1, hookField_mem p q h0 h1 1⟩ =
        (gaugeData (reductionCurrents p q Ψ)).matter.cohomologyClass J
      ⟨totalStress p Ψ (reductionStress p q h0), totalStress_reductionStress_mem p q h0 h1 J⟩ :=
  toCohomology_eq_class_totalStress h1 (reductionCurrents p q Ψ) (reductionCurr_reductionStress p q h0) J
    (cosetClass p q Ψ ⟨hookField p q Ψ 1, hookField_mem p q h0 h1 1⟩).2 (cosetClass_hookField_one p q h0 h1)

end Main

/-! ### The conformal vector of the corner algebra -/

/-- **The conformal vector of `Y_{L,M,M+n}` is the class of the total conformal vector.** Let `Ψ = -ε₂/ε₁` be
irrational, and let `W` be the Drinfeld–Sokolov reduction of `V^Ψ(𝔤𝔩(M+n|L))`. The isomorphism of
`exists_YAlgebra_equiv_hookBRSTH0` from `Y_{L,M,M+n}` to the BRST cohomology of `W ⊗ V^{1-Ψ}(𝔤𝔩(M|L))` relative to
`𝔤𝔩(M|L)` maps the conformal vector of `Y_{L,M,M+n}` to the class of the sum of the conformal vectors of `W`, of
`V^{1-Ψ}(𝔤𝔩(M|L))` and of the ghosts. -/
theorem exists_YAlgebra_equiv_totalStress {K : Type u} [Field K] [Algebra ℚ K] {Ψ : K} {ε₁ ε₂ ε₃ : Kˣ}
    (h : (ε₁ : K) + ε₂ + ε₃ = 0) (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) (e : Ψ = -ε₂ / ε₁) {k n : ℕ}
    (p : Fin k → Parity) (q : Fin n) :
    ∃ f : VertexAlgEquiv K (YAlgebra ε₁ ε₂ ε₃ h (oddCount p) (evenCount p) (evenCount p + n)) (hookBRSTH0 p q Ψ),
      f (toY ε₁ ε₂ ε₃ h _ _ _ (J (ε₁ : K) ε₂ _)) = (ε₁ : K)⁻¹ • hookCosetHom p q Ψ Set.univ
        ⟨_, hookField_mem p q (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 0⟩ ∧
      f (toY ε₁ ε₂ ε₃ h _ _ _ (stress (ε₁ : K) ε₂ _)) =
          (gaugeData (reductionCurrents p q Ψ)).matter.cohomologyClass Set.univ
        ⟨totalStress p Ψ (reductionStress p q (ne_zero_of_irrational hΨ)), totalStress_reductionStress_mem p q
          (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) Set.univ⟩ ∧
      f (toY ε₁ ε₂ ε₃ h _ _ _ (spin3 (ε₁ : K) ε₂ _)) = (ε₁ : K) • hookCosetHom p q Ψ Set.univ
        ⟨_, hookField_mem p q (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 2⟩ := by
  obtain ⟨f, fJ, fT, fV⟩ := exists_YAlgebra_equiv_hookBRSTH0 h hΨ e p q
  exact ⟨f, fJ, fT.trans (hookCosetHom_hookField_one p q (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) Set.univ),
    fV⟩

end W1Infinity.BRST.Hook
