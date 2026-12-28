module

public import W1Infinity.Triality

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The duality automorphism

Over every base ring and for all parameters, `W_{1+∞}` has an involutive automorphism `duality` with

`J ↦ -J`, `T ↦ T`, `V ↦ -V`.

In `N` free bosons it is the composition of the sign change of the bosons with the reversal of
their order. Accordingly it exchanges the two factors of the coproduct (`coprod_duality`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact
open scoped TensorProduct

namespace W1Inf

section Fock

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The sign change of all bosons. -/
def bosonSign (N : ℕ) (φ : K) :
    VertexAlgHom K (MultiHeisenbergVOA K N φ) (MultiHeisenbergVOA K N φ) :=
  (scaleBoson_isVertexHom (L := N) (u := (-1 : K)) (κ := φ) (κ' := φ) (by ring)).toHom

theorem bosonSign_J {N : ℕ} (φ : K) (i : Fin N) :
    bosonSign N φ (MultiHeisenbergVOA.J i) = -MultiHeisenbergVOA.J i := by
  apply MultiHeisenbergVOA.ext
  change scalePoly N (-1 : K) (MultiHeisenbergVOA.J (κ := φ) i).val = _
  rw [MultiHeisenbergVOA.neg_val, MultiHeisenbergVOA.J_val, scalePoly, MvPolynomial.aeval_X,
    map_neg, map_one, neg_one_mul]

variable (a b : Kˣ)

/-- One boson of opposite sign. -/
def dualOne : VertexAlgHom K (W1Inf K (a : K) b (((1 : ℕ) : K) * level₃ a b))
    (MultiHeisenbergVOA K 1 (level₃ a b)) := (bosonSign 1 _).comp (toFock a b 1)

theorem dualOne_J : dualOne a b (J (a : K) b _) = -toFock a b 1 (J (a : K) b _) := by
  unfold dualOne
  rw [hom_comp_apply, toFock_one_J, bosonSign_J]

theorem dualOne_stress : dualOne a b (stress (a : K) b _) = toFock a b 1 (stress (a : K) b _) := by
  unfold dualOne
  rw [hom_comp_apply, toFock_one_stress, map_smul, VertexAlgHom.map_prod, bosonSign_J, map_neg,
    map_neg, LinearMap.neg_apply, neg_neg]

theorem dualOne_spin3 : dualOne a b (spin3 (a : K) b _) = -toFock a b 1 (spin3 (a : K) b _) := by
  unfold dualOne
  rw [hom_comp_apply, toFock_one_spin3, map_smul, VertexAlgHom.map_prod, VertexAlgHom.map_prod,
    bosonSign_J]
  simp only [map_neg, LinearMap.neg_apply, neg_neg, smul_neg]

/-- `n + 1` bosons of opposite sign in the opposite order. -/
def dualFock : (n : ℕ) → VertexAlgHom K (W1Inf K (a : K) b (((n + 1 : ℕ) : K) * level₃ a b))
    (MultiHeisenbergVOA K (n + 1) (level₃ a b))
  | 0 => dualOne a b
  | n + 1 => (bosonJoin (n + 1) 1 (level₃ a b)).comp ((tensorHom (dualFock n) (dualOne a b)).comp
      ((tensorComm K _ _).comp ((coprod (a : K) b (((1 : ℕ) : K) * level₃ a b)
        (((n + 1 : ℕ) : K) * level₃ a b)).comp (castLevel (a : K) b
          (show ((n + 1 + 1 : ℕ) : K) * level₃ a b =
            ((1 : ℕ) : K) * level₃ a b + ((n + 1 : ℕ) : K) * level₃ a b by push_cast; ring)))))

theorem dualFock_succ_apply (n : ℕ)
    (x : W1Inf K (a : K) b (((n + 1 + 1 : ℕ) : K) * level₃ a b)) :
    dualFock a b (n + 1) x = bosonJoin (n + 1) 1 (level₃ a b)
      (tensorHom (dualFock a b n) (dualOne a b) (tensorComm K _ _
        (coprod (a : K) b (((1 : ℕ) : K) * level₃ a b) (((n + 1 : ℕ) : K) * level₃ a b)
          (castLevel (a : K) b (show ((n + 1 + 1 : ℕ) : K) * level₃ a b =
            ((1 : ℕ) : K) * level₃ a b + ((n + 1 : ℕ) : K) * level₃ a b by push_cast; ring) x)))) :=
  rfl

theorem dualFock_eq (n : ℕ) :
    dualFock a b n (J (a : K) b _) = -toFock a b (n + 1) (J (a : K) b _) ∧
    dualFock a b n (stress (a : K) b _) = toFock a b (n + 1) (stress (a : K) b _) ∧
    dualFock a b n (spin3 (a : K) b _) = -toFock a b (n + 1) (spin3 (a : K) b _) := by
  have h1 := dualOne_J a b
  have h2 := dualOne_stress a b
  have h3 := dualOne_spin3 a b
  induction n with
  | zero => exact ⟨h1, h2, h3⟩
  | succ n ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · rw [dualFock_succ_apply, toFock_succ_apply, castLevel_gen, castLevel_gen, coprod_J, coprod_J,
        ← map_neg]
      refine congrArg (bosonJoin (n + 1) 1 (level₃ a b)) ?_
      simp only [map_add, tensorHom_tmul, tensorComm_tmul, VertexAlgHom.map_vac, i1, h1,
        TensorProduct.neg_tmul, TensorProduct.tmul_neg]
      module
    · rw [dualFock_succ_apply, toFock_succ_apply, castLevel_stress, castLevel_stress, coprod_stress,
        coprod_stress]
      refine congrArg (bosonJoin (n + 1) 1 (level₃ a b)) ?_
      simp only [map_add, map_sub, map_smul, map_neg, tensorHom_tmul, tensorComm_tmul,
        VertexAlgHom.map_vac, VertexAlgHom.map_T, i1, i2, h1, h2, TensorProduct.neg_tmul,
        TensorProduct.tmul_neg]
      module
    · rw [dualFock_succ_apply, toFock_succ_apply, castLevel_spin3, castLevel_spin3, coprod_spin3,
        coprod_spin3, ← map_neg]
      refine congrArg (bosonJoin (n + 1) 1 (level₃ a b)) ?_
      simp only [map_add, map_sub, map_smul, map_neg, tensorHom_tmul, tensorComm_tmul,
        VertexAlgHom.map_vac, VertexAlgHom.map_T, i1, i2, i3, h1, h2, h3, TensorProduct.neg_tmul,
        TensorProduct.tmul_neg]
      module

end Fock

/-! ### The automorphism over any base ring -/

section Aut

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The triple `-J, T, -V`. -/
def dualLowSpin (ε₁ ε₂ ψ : R) : Fin 3 → W1Inf R ε₁ ε₂ ψ :=
  ![-J ε₁ ε₂ ψ, stress ε₁ ε₂ ψ, -spin3 ε₁ ε₂ ψ]

theorem map_dualLowSpin {S : Type*} [CommRing S] [Algebra ℚ S] {ε₁ ε₂ ψ : R} {ε₁' ε₂' ψ' : S}
    (f : R →+* S) (h₁ : f ε₁ = ε₁') (h₂ : f ε₂ = ε₂') (h₃ : f ψ = ψ') (i : Fin 3) :
    map f h₁ h₂ h₃ (dualLowSpin ε₁ ε₂ ψ i) = dualLowSpin ε₁' ε₂' ψ' i := by
  fin_cases i
  · exact (map_neg _ _).trans (congrArg _ (map_gen f h₁ h₂ h₃ 0))
  · exact map_stress f h₁ h₂ h₃
  · exact (map_neg _ _).trans (congrArg _ (map_spin3 f h₁ h₂ h₃))

theorem eq_zero_of_mem_dualPairs (y : Univ) (hy : ((0 : Univ), y) ∈ vertexClosure Par
    (Set.range fun i => (lowSpin Par.e₁ Par.e₂ Par.ψ i, dualLowSpin Par.e₁ Par.e₂ Par.ψ i))) :
    y = 0 := by
  refine eq_zero_of_fock_ge 1 fun a b N hN => ?_
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  let f : Univ →ₛₗ[paramHom (a : ℚ) b (((n + 1 : ℕ) : ℚ) * level₃ a b)]
      MultiHeisenbergVOA ℚ (n + 1) (level₃ a b) :=
    (dualFock a b n).toLinearMap ∘ₛₗ ofUniv _ _ _
  let f' : Univ →ₛₗ[paramHom (a : ℚ) b (((n + 1 : ℕ) : ℚ) * level₃ a b)]
      MultiHeisenbergVOA ℚ (n + 1) (level₃ a b) :=
    (toFock a b (n + 1)).toLinearMap ∘ₛₗ ofUniv _ _ _
  have hf : IsVertexHom f := (isVertexHom_of_hom _).comp (ofUniv_isVertexHom _ _ _)
  have hf' : IsVertexHom f' := (isVertexHom_of_hom _).comp (ofUniv_isVertexHom _ _ _)
  obtain ⟨h1, h2, h3⟩ := dualFock_eq a b n
  have h := vertexClosure_le_equalizer hf hf' (fun i => ?_) hy
  · exact h.symm.trans (map_zero f)
  · change dualFock a b n (ofUniv _ _ _ (lowSpin Par.e₁ Par.e₂ Par.ψ i)) =
      toFock a b (n + 1) (ofUniv _ _ _ (dualLowSpin Par.e₁ Par.e₂ Par.ψ i))
    rw [map_lowSpin, map_dualLowSpin]
    fin_cases i
    · exact h1.trans (map_neg _ _).symm
    · exact h2
    · exact h3.trans (map_neg _ _).symm

/-- The duality homomorphism over the universal parameters. -/
def dualUniv : VertexAlgHom Par Univ Univ :=
  homOfClosure (g := lowSpin Par.e₁ Par.e₂ Par.ψ) (g' := dualLowSpin Par.e₁ Par.e₂ Par.ψ)
    (vertexClosure_lowSpin _ _ _) eq_zero_of_mem_dualPairs

/-- The duality homomorphism. -/
def dualHom (ε₁ ε₂ ψ : R) : VertexAlgHom R (W1Inf R ε₁ ε₂ ψ) (W1Inf R ε₁ ε₂ ψ) :=
  liftOfSemilinear (paramHom_e₁ ε₁ ε₂ ψ) (paramHom_e₂ ε₁ ε₂ ψ) (paramHom_ψ ε₁ ε₂ ψ)
    (ofUniv ε₁ ε₂ ψ ∘ₛₗ dualUniv.toLinearMap)
    ((ofUniv_isVertexHom ε₁ ε₂ ψ).comp (isVertexHom_of_hom _))

theorem dualHom_lowSpin (ε₁ ε₂ ψ : R) (i : Fin 3) :
    dualHom ε₁ ε₂ ψ (lowSpin ε₁ ε₂ ψ i) = dualLowSpin ε₁ ε₂ ψ i := by
  have h := liftOfSemilinear_map (paramHom_e₁ ε₁ ε₂ ψ) (paramHom_e₂ ε₁ ε₂ ψ) (paramHom_ψ ε₁ ε₂ ψ)
    (ofUniv ε₁ ε₂ ψ ∘ₛₗ dualUniv.toLinearMap)
    ((ofUniv_isVertexHom ε₁ ε₂ ψ).comp (isVertexHom_of_hom _)) (lowSpin Par.e₁ Par.e₂ Par.ψ i)
  rw [map_lowSpin] at h
  refine h.trans ?_
  change ofUniv ε₁ ε₂ ψ (dualUniv (lowSpin Par.e₁ Par.e₂ Par.ψ i)) = _
  have h1 : dualUniv (lowSpin Par.e₁ Par.e₂ Par.ψ i) = dualLowSpin Par.e₁ Par.e₂ Par.ψ i :=
    homOfClosure_gen _ _ i
  rw [h1, map_dualLowSpin]

theorem dualHom_J (ε₁ ε₂ ψ : R) : dualHom ε₁ ε₂ ψ (J ε₁ ε₂ ψ) = -J ε₁ ε₂ ψ :=
  dualHom_lowSpin ε₁ ε₂ ψ 0

theorem dualHom_stress (ε₁ ε₂ ψ : R) : dualHom ε₁ ε₂ ψ (stress ε₁ ε₂ ψ) = stress ε₁ ε₂ ψ :=
  dualHom_lowSpin ε₁ ε₂ ψ 1

theorem dualHom_spin3 (ε₁ ε₂ ψ : R) : dualHom ε₁ ε₂ ψ (spin3 ε₁ ε₂ ψ) = -spin3 ε₁ ε₂ ψ :=
  dualHom_lowSpin ε₁ ε₂ ψ 2

theorem dualHom_dualHom (ε₁ ε₂ ψ : R) (x : W1Inf R ε₁ ε₂ ψ) :
    dualHom ε₁ ε₂ ψ (dualHom ε₁ ε₂ ψ x) = x := by
  have h : (dualHom ε₁ ε₂ ψ).comp (dualHom ε₁ ε₂ ψ) = VertexAlgHom.id (𝕜 := R) _ := by
    refine hom_ext_JTV ?_ ?_ ?_
    · rw [hom_comp_apply, dualHom_J, map_neg, dualHom_J, neg_neg, hom_id_apply]
    · rw [hom_comp_apply, dualHom_stress, dualHom_stress, hom_id_apply]
    · rw [hom_comp_apply, dualHom_spin3, map_neg, dualHom_spin3, neg_neg, hom_id_apply]
  exact DFunLike.congr_fun h x

/-- **The duality automorphism** `J ↦ -J`, `T ↦ T`, `V ↦ -V`. It is an involution. -/
def duality (ε₁ ε₂ ψ : R) : VertexAlgEquiv R (W1Inf R ε₁ ε₂ ψ) (W1Inf R ε₁ ε₂ ψ) :=
  VertexAlgEquiv.ofHoms (dualHom ε₁ ε₂ ψ) (dualHom ε₁ ε₂ ψ) (dualHom_dualHom ε₁ ε₂ ψ)
    (dualHom_dualHom ε₁ ε₂ ψ)

/-- Duality exchanges the factors of the coproduct. -/
theorem coprod_duality (ε₁ ε₂ ψ χ : R) :
    (coprod ε₁ ε₂ ψ χ).comp (dualHom ε₁ ε₂ (ψ + χ)) =
      (tensorHom (dualHom ε₁ ε₂ ψ) (dualHom ε₁ ε₂ χ)).comp ((tensorComm R _ _).comp
        ((coprod ε₁ ε₂ χ ψ).comp (castLevel ε₁ ε₂ (add_comm ψ χ)))) := by
  refine hom_ext_JTV ?_ ?_ ?_
  · simp only [hom_comp_apply, castLevel_gen, dualHom_J, map_neg]
    rw [coprod_J, coprod_J]
    simp only [map_add, tensorComm_tmul, tensorHom_tmul, VertexAlgHom.map_vac, dualHom_J,
      TensorProduct.neg_tmul, TensorProduct.tmul_neg]
    module
  · simp only [hom_comp_apply, castLevel_stress, dualHom_stress]
    rw [coprod_stress, coprod_stress]
    simp only [map_add, map_sub, map_smul, map_neg, tensorComm_tmul, tensorHom_tmul,
      VertexAlgHom.map_vac, VertexAlgHom.map_T, dualHom_J, dualHom_stress, TensorProduct.neg_tmul,
      TensorProduct.tmul_neg]
    module
  · simp only [hom_comp_apply, castLevel_spin3, dualHom_spin3, map_neg]
    rw [coprod_spin3, coprod_spin3]
    simp only [map_add, map_sub, map_smul, map_neg, tensorComm_tmul, tensorHom_tmul,
      VertexAlgHom.map_vac, VertexAlgHom.map_T, dualHom_J, dualHom_stress, dualHom_spin3,
      TensorProduct.neg_tmul, TensorProduct.tmul_neg]
    module

end Aut

end W1Inf

end W1Infinity
