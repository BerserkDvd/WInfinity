module

public import W1Infinity.BRST.TensorHom
public import W1Infinity.BRST.Fields
public import W1Infinity.BRST.Lines
public import W1Infinity.Boxes.CornerCoproduct
public import W1Infinity.OneBoson

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The coproduct with values in vertex superalgebras

Let `f : W(ψ) → A` and `g : W(χ) → B` be homomorphisms from `W_{1+∞}` to vertex superalgebras. This file contains the
properties of the homomorphism `(f ⊗ g)Δ : W(ψ+χ) → A ⊗ B`.

* The images of `J`, `T`, `V` are given by the formulas `copJ`, `copT`, `copV`.
* `ker_superTensorHom_coprod`: let `ε₁`, `ε₂` be linearly independent over `ℚ`. If the kernels of `f` and `g` are the
  ideals of the boxes `b` and `b'`, then the kernel of `(f ⊗ g)Δ` is the ideal of the box `b + b'`. For even vertex
  algebras this is `ker_tensorHom_coprod_add`. The general case follows, because only the kernels of `f` and `g` matter.
* `exists_boson_hom`: the realization in one free boson `j` of level `1/Ψ`, for `ε₁ = 1`, `ε₂ = -Ψ` and irrational `Ψ`.
  Here `J`, `T`, `V` are mapped to `j`, `Ψjj/2`, `Ψ²jjj/3`, and the kernel is the ideal of the box `(0, 0, 1)`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra W1Infinity.Fock VertexSuperAlgebra LinearOPE W1Inf
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K]

section Coproduct

variable {ε₁ ε₂ ψ χ : K} {A B : Type*} [AddCommGroup A] [Module K A] [VertexSuperAlgebra K A] [AddCommGroup B]
  [Module K B] [VertexSuperAlgebra K B] (f : VertexAlgHom K (W1Inf K ε₁ ε₂ ψ) A)
  (g : VertexAlgHom K (W1Inf K ε₁ ε₂ χ) B)

/-- The image of `J` under `(f ⊗ g)Δ`. -/
theorem superTensorHom_coprod_J : superTensorHom f g (coprod ε₁ ε₂ ψ χ (J ε₁ ε₂ (ψ + χ))) =
    copJ K (f (J ε₁ ε₂ ψ)) (g (J ε₁ ε₂ χ)) := by
  rw [coprod_J, map_add, superTensorHom_tmul, superTensorHom_tmul, f.map_vac, g.map_vac]
  rfl

/-- The image of `T` under `(f ⊗ g)Δ`. -/
theorem superTensorHom_coprod_stress : superTensorHom f g (coprod ε₁ ε₂ ψ χ (stress ε₁ ε₂ (ψ + χ))) =
    copT (sigma₃ ε₁ ε₂) ψ χ (f (J ε₁ ε₂ ψ)) (f (stress ε₁ ε₂ ψ)) (g (J ε₁ ε₂ χ)) (g (stress ε₁ ε₂ χ)) := by
  rw [coprod_stress, map_sub, map_add, map_add, map_smul, map_smul, superTensorHom_tmul, superTensorHom_tmul,
    superTensorHom_tmul, superTensorHom_tmul, f.map_vac, g.map_vac, f.map_T, g.map_T]
  rfl

/-- The image of `V` under `(f ⊗ g)Δ`. -/
theorem superTensorHom_coprod_spin3 : superTensorHom f g (coprod ε₁ ε₂ ψ χ (spin3 ε₁ ε₂ (ψ + χ))) =
    copV (sigma₃ ε₁ ε₂) ψ χ (f (J ε₁ ε₂ ψ)) (f (stress ε₁ ε₂ ψ)) (f (spin3 ε₁ ε₂ ψ))
      (g (J ε₁ ε₂ χ)) (g (stress ε₁ ε₂ χ)) (g (spin3 ε₁ ε₂ χ)) := by
  have e : half K * half K * third K = algebraMap ℚ K (1 / 12) := by
    unfold half third
    rw [← map_mul, ← map_mul]
    norm_num
  rw [coprod_spin3, e]
  simp only [map_sub, map_add, map_smul, superTensorHom_tmul, f.map_vac, g.map_vac, f.map_T, g.map_T]
  rfl

variable {f g}

/-- **The kernel of `(f ⊗ g)Δ`.** Let `ε₁`, `ε₂` be linearly independent over `ℚ`. If the kernels of `f` and `g` are the
ideals of the boxes `b` and `b'`, then the kernel of `(f ⊗ g)Δ` is the ideal of the box `b + b'`. -/
theorem ker_superTensorHom_coprod (hε : LinearIndependent ℚ ![ε₁, ε₂]) {b b' : Box}
    (hf : LinearMap.ker f.toLinearMap = boxIdeal hε ψ b) (hg : LinearMap.ker g.toLinearMap = boxIdeal hε χ b') :
    LinearMap.ker ((superTensorHom f g).comp (coprod ε₁ ε₂ ψ χ)).toLinearMap = boxIdeal hε (ψ + χ) (b + b') := by
  -- realizations in even vertex algebras with the same kernels
  obtain ⟨_, _, _, _, φ, -, k⟩ := exists_isEnergyGraded_ker_eq hε
    ((isIdeal_boxIdeal_iff hε).mp (hf ▸ isIdeal_ker f))
  obtain ⟨_, _, _, _, φ', -, k'⟩ := exists_isEnergyGraded_ker_eq hε
    ((isIdeal_boxIdeal_iff hε).mp (hg ▸ isIdeal_ker g))
  rw [← ker_tensorHom_coprod_add hε k k']
  exact congrArg (Submodule.comap (coprod ε₁ ε₂ ψ χ).toLinearMap)
    (ker_map_eq_of_ker_eq (hf.trans k.symm) (hg.trans k'.symm))

omit [AddCommGroup B] [Module K B] [VertexSuperAlgebra K B] in
/-- The inclusion of a vertex subalgebra does not change the kernel of a homomorphism. -/
theorem ker_valHom_comp {S : VertexSubalgebra K A} (φ : VertexAlgHom K (W1Inf K ε₁ ε₂ ψ) S.carrier) :
    LinearMap.ker (S.valHom.comp φ).toLinearMap = LinearMap.ker φ.toLinearMap :=
  LinearMap.ker_comp_of_ker_eq_bot _ (Submodule.ker_subtype _)

end Coproduct

/-! ### One boson of the third kind -/

section Boson

/-- The free boson of level `κ`. -/
theorem boson_hasOPE {κ : K} :
    HasOPE (heisOPE fun _ : Unit => κ) fun _ => MultiHeisenbergVOA.J (κ := κ) (0 : Fin 1) where
  homog _ := VertexAlgebra.proj_even_eq _
  zero _ _ := by
    rw [MultiHeisenbergVOA.J_prod_zero]
    change (0 : MultiHeisenbergVOA K 1 κ) = Finsupp.linearCombination K _ 0 + (0 : K) • _
    rw [map_zero, zero_smul, add_zero]
  one _ _ := MultiHeisenbergVOA.J_prod_one (𝕜 := K) (κ := κ) 0 0
  ge_two _ _ n hn := MultiHeisenbergVOA.J_prod_ge_two 0 0 hn

/-- The vector `T - JJ/(2ψ)` is not zero. -/
theorem coStress_ne_zero (ε₁ ε₂ ψ : K) : coStress ε₁ ε₂ ψ ≠ 0 := fun h => by
  -- compare the coefficients of the generator of spin two
  let m₁ : WMonomial := Finsupp.single (1, 0) 1
  have key : ∀ l : List (ℕ × ℕ), (∀ l', l'.Perm l → l' = l) → l ≠ [(1, 0)] →
      (derivWord K (gen ε₁ ε₂ ψ) l).coeff m₁ = 0 := fun l hl h1 => by
    obtain ⟨m, hm⟩ := exists_perm_wMonList l
    have e := hl _ hm
    rw [← e, ← basis_eq_derivWord, coeff_basis, Finsupp.single_eq_of_ne]
    rintro rfl
    exact h1 (e.symm.trans (wMonList_single_one _))
  have e1 : (prod (𝕜 := K) (-1) (J ε₁ ε₂ ψ) (J ε₁ ε₂ ψ)).coeff m₁ = 0 := by
    have h1 := key [(0, 0), (0, 0)] (fun l' hl' => (List.perm_replicate (n := 2) (a := ((0, 0) : ℕ × ℕ))).mp hl')
      (by simp)
    rwa [derivWord_cons, derivWord_cons, derivWord_nil, prod_neg_one_vac] at h1
  have e2 : (T (𝕜 := K) (J ε₁ ε₂ ψ)).coeff m₁ = 0 := by
    have h1 := key [(0, 1)] (fun l' hl' => List.perm_singleton.mp hl') (by simp)
    rwa [derivWord_cons, derivWord_nil, prod_neg_one_vac] at h1
  have e3 : (gen ε₁ ε₂ ψ 1).coeff m₁ = 1 := by rw [gen_eq_basis, coeff_basis, Finsupp.single_eq_same]
  have h1 : (coStress ε₁ ε₂ ψ).coeff m₁ = 0 := by rw [h]; rfl
  unfold coStress stress at h1
  have h2 : ∀ (x y : W1Inf K ε₁ ε₂ ψ) (c : K), (x - c • y).coeff m₁ = x.coeff m₁ - c * y.coeff m₁ := fun _ _ _ => rfl
  rw [h2, h2, h2, e1, e2, e3, mul_zero, mul_zero, mul_zero, sub_zero, sub_zero, sub_zero] at h1
  exact one_ne_zero h1

/-- **One boson of the third kind.** Let `Ψ` be irrational. For `ε₁ = 1`, `ε₂ = -Ψ` there is a homomorphism from
`W_{1+∞}` to a free boson `j` of the level `1/Ψ` that maps `J`, `T`, `V` to `j`, `Ψjj/2`, `Ψ²jjj/3`. Its kernel is the
ideal of the box `(0, 0, 1)`. -/
theorem exists_boson_hom {Ψ : K} (hε : LinearIndependent ℚ ![(1 : K), -Ψ]) :
    ∃ f : VertexAlgHom K (W1Inf K 1 (-Ψ) Ψ⁻¹) (MultiHeisenbergVOA K 1 Ψ⁻¹),
      f (J 1 (-Ψ) _) = MultiHeisenbergVOA.J 0 ∧
      f (stress 1 (-Ψ) _) = (Ψ / 2) • prod (𝕜 := K) (-1) (MultiHeisenbergVOA.J 0) (MultiHeisenbergVOA.J 0) ∧
      f (spin3 1 (-Ψ) _) = (Ψ ^ 2 / 3) • prod (𝕜 := K) (-1) (MultiHeisenbergVOA.J 0)
        (prod (𝕜 := K) (-1) (MultiHeisenbergVOA.J 0) (MultiHeisenbergVOA.J 0)) ∧
      LinearMap.ker f.toLinearMap = boxIdeal hε _ ![0, 0, 1] := by
  have h0 : Ψ ≠ 0 := neg_ne_zero.mp (hε.ne_zero 1)
  have hψ : Ψ⁻¹ ≠ 0 := inv_ne_zero h0
  have hc : centralCharge (1 : K) (-Ψ) Ψ⁻¹ = 1 := by
    unfold centralCharge sigma₂ sigma₃ eps₃
    field_simp
    ring
  have h2 : half K = 1 / 2 := by unfold half; rw [map_div₀, map_one, map_ofNat]
  have h3 : third K = 1 / 3 := by unfold third; rw [map_div₀, map_one, map_ofNat]
  refine ⟨oneBoson hψ hc, oneBoson_J hψ hc, ?_, ?_, ?_⟩
  · rw [oneBoson_stress, h2, inv_inv]
    congr 1; ring
  · rw [oneBoson_spin3, h3, inv_inv]
    congr 1; ring
  · refine ker_eq_boxIdeal _ hε ?_ ⟨0, rfl⟩ (x := coStress 1 (-Ψ) Ψ⁻¹) ?_ (coStress_ne_zero _ _ _) ?_
    · simp only [sigma₃, eps₃, boxWeight, Matrix.cons_val]
      field_simp
      push_cast
      ring
    · simpa using coStress_mem_wt (1 : K) (-Ψ) Ψ⁻¹
    · unfold coStress
      rw [map_sub, map_smul, VertexAlgHom.map_prod, oneBoson_stress, oneBoson_J, sub_self]

end Boson

end W1Infinity.BRST
