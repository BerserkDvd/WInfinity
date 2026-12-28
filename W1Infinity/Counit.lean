module

public import W1Infinity.CoproductLowSpin

/-!
# The counit

At level `ψ = 0` there is a homomorphism `counit` from `W_{1+∞}` to the trivial vertex algebra (free bosons of rank
zero) that maps all generators to zero. It is a counit for the coproduct (`counit_left`, `counit_right`): the algebras
`W1Inf R ε₁ ε₂ ψ`, for fixed `ε₁, ε₂` and `ψ` in the additive group of `R`, form a coassociative counital coalgebra in
vertex algebras, graded by `ψ`. Compare Gaiotto, Rapčák and Zhou, arXiv:2309.16929, (4.27) and (4.28).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact
open scoped TensorProduct

namespace W1Inf

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The vertex algebra of rank zero: the ground ring. -/
abbrev Trivial (R : Type*) [CommRing R] : Type _ := MultiHeisenbergVOA R 0 (0 : R)

/-- The vacuum of the vertex algebra of rank zero is linearly independent. -/
private theorem smul_vac_trivial_eq_zero {κ c : R}
    (h : c • vac (𝕜 := R) (V := MultiHeisenbergVOA R 0 κ) = 0) : c = 0 := by
  have h1 := congrArg MultiHeisenbergVOA.counit h
  rwa [map_smul, MultiHeisenbergVOA.vac_eq, MultiHeisenbergVOA.counit_vac, smul_eq_mul, mul_one,
    map_zero] at h1

/-- A normal ordered word in fields that are all zero is the vacuum, if the word is empty, and zero otherwise. -/
private theorem derivWord_zero_eq {V : Type*} [AddCommGroup V] [Module R V] [VertexAlgebra R V]
    (m : WMonomial) : derivWord R (fun _ : ℕ => (0 : V)) (wMonList m) =
      if m = 0 then vac (𝕜 := R) else 0 := by
  by_cases hm : m = 0
  · subst hm; rw [wMonList_zero, derivWord_nil, ite_eq_left rfl]
  · rw [ite_eq_right hm]
    cases hl : wMonList m with
    | nil => exact absurd (wMonList_eq_nil hl) hm
    | cons p l =>
      have hT : ∀ r : ℕ, ((T (𝕜 := R))^[r]) (0 : V) = 0 := by
        intro r
        induction r with
        | zero => rfl
        | succ r ih => rw [Function.iterate_succ_apply', ih, map_zero]
      rw [derivWord_cons, hT, map_zero, LinearMap.zero_apply]

/-- A vertex homomorphism killing the generators extracts the vacuum coefficient. -/
theorem map_eq_vacCoeff_smul_of_gen_eq_zero {V : Type*} [AddCommGroup V] [Module R V]
    [VertexAlgebra R V] {ε₁ ε₂ ψ : R} (φ : VertexAlgHom R (W1Inf R ε₁ ε₂ ψ) V)
    (h : ∀ s, φ (gen ε₁ ε₂ ψ s) = 0) (x : W1Inf R ε₁ ε₂ ψ) :
    φ x = vacCoeff R ε₁ ε₂ ψ x • vac (𝕜 := R) := by
  rw [vacCoeff_apply]
  conv_lhs => rw [eq_sum_basis x, map_sum]
  have h5 : ∀ m ∈ x.coeff.support, φ (x.coeff m • basis m) =
      if m = 0 then x.coeff 0 • vac (𝕜 := R) else 0 := by
    intro m _
    rw [map_smul, basis_eq_derivWord]
    have h6 := (isVertexHom_of_hom φ).map_derivWord (gen ε₁ ε₂ ψ) (wMonList m)
    have h7 : (fun s => φ.toLinearMap (gen ε₁ ε₂ ψ s)) = fun _ => 0 := funext h
    rw [h7, derivWord_zero_eq] at h6
    refine (congrArg (x.coeff m • ·) h6).trans ?_
    by_cases hm : m = 0
    · rw [ite_eq_left hm, ite_eq_left hm, hm]
    · rw [ite_eq_right hm, ite_eq_right hm, smul_zero]
  rw [Finset.sum_congr rfl h5, Finset.sum_ite_eq']
  split
  · rfl
  · rename_i h8; rw [Finsupp.notMem_support_iff.mp h8, zero_smul]

/-- The vacuum component of a product of generators is compatible with the specialization of the parameters. -/
private theorem paramHom_vacCoeff (a b c : R) (s t n : ℕ) :
    paramHom a b c ((prod (𝕜 := Par) (n : ℤ) (gen Par.e₁ Par.e₂ Par.ψ s)
      (gen Par.e₁ Par.e₂ Par.ψ t)).coeff 0) =
      (prod (𝕜 := R) (n : ℤ) (gen a b c s) (gen a b c t)).coeff 0 := by
  have h := congrArg (fun y => y.coeff 0) ((ofUniv_isVertexHom a b c).map_prod n
    (gen Par.e₁ Par.e₂ Par.ψ s) (gen Par.e₁ Par.e₂ Par.ψ t))
  rw [map_gen, map_gen] at h
  exact h

/-- At `ψ = 0` a singular product of generators has no vacuum component. -/
theorem vacCoeff_prod_gen (ε₁ ε₂ : R) (s t n : ℕ) :
    (prod (𝕜 := R) (n : ℤ) (gen ε₁ ε₂ 0 s) (gen ε₁ ε₂ 0 t)).coeff 0 = 0 := by
  set P : Par := (prod (𝕜 := Par) (n : ℤ) (gen Par.e₁ Par.e₂ Par.ψ s)
    (gen Par.e₁ Par.e₂ Par.ψ t)).coeff 0 with hP
  -- for units, compare in rank zero
  have h1 : ∀ a b : ℚˣ, paramHom (a : ℚ) b 0 P = 0 := by
    intro a b
    have h2 : paramHom (a : ℚ) b (((0 : ℕ) : ℚ) * level₃ a b) P = 0 := by
      rw [hP, paramHom_vacCoeff]
      set x := prod (𝕜 := ℚ) (n : ℤ) (gen (a : ℚ) b (((0 : ℕ) : ℚ) * level₃ a b) s)
        (gen (a : ℚ) b (((0 : ℕ) : ℚ) * level₃ a b) t) with hx
      have h3 : toFock a b 0 x = 0 := by
        rw [hx, VertexAlgHom.map_prod, toFock_gen, toFock_gen, miura_rank_zero, map_zero,
          LinearMap.zero_apply]
      have h4 := map_eq_vacCoeff_smul_of_gen_eq_zero (toFock a b 0)
        (fun s => (toFock_gen a b 0 s).trans (miura_rank_zero _ _ _ s)) x
      exact smul_vac_trivial_eq_zero (h4.symm.trans h3)
    rwa [Nat.cast_zero, zero_mul] at h2
  have h2 : paramHom Par.e₁ Par.e₂ 0 P = 0 := by
    refine par_eq_zero 0 fun a b N _ => ?_
    have h3 := RingHom.congr_fun (ringHom_comp_paramHom Par.e₁ Par.e₂ (0 : Par)
      (paramHom (a : ℚ) b ((N : ℚ) * level₃ a b))) P
    rw [paramHom_e₁, paramHom_e₂, map_zero] at h3
    exact h3.trans (h1 a b)
  have h3 := congrArg (paramHom ε₁ ε₂ (0 : R)) h2
  have h4 := RingHom.congr_fun (ringHom_comp_paramHom Par.e₁ Par.e₂ (0 : Par)
    (paramHom ε₁ ε₂ (0 : R))) P
  rw [paramHom_e₁, paramHom_e₂, map_zero] at h4
  rw [map_zero] at h3
  rw [← paramHom_vacCoeff]
  exact h4.symm.trans h3

/-- At the level zero the generators can be set to zero: in every vertex algebra the family of the zero vectors
satisfies the operator products of `W_{1+∞}`. -/
theorem zero_satisfiesOPE {V : Type*} [AddCommGroup V] [Module R V] [VertexAlgebra R V] (ε₁ ε₂ : R) :
    SatisfiesOPE ε₁ ε₂ 0 fun _ => (0 : V) := by
  intro s t n
  rw [map_zero, Finsupp.sum]
  refine (Finset.sum_eq_zero fun m _ => ?_).symm
  rw [derivWord_zero_eq]
  by_cases hm : m = 0
  · rw [ite_eq_left hm, hm, vacCoeff_prod_gen, zero_smul]
  · rw [ite_eq_right hm, smul_zero]

/-- **The counit** at `ψ = 0`. -/
def counit (ε₁ ε₂ : R) : VertexAlgHom R (W1Inf R ε₁ ε₂ 0) (Trivial R) :=
  lift _ (zero_satisfiesOPE ε₁ ε₂)

/-- The counit maps the generators to zero. -/
theorem counit_gen (ε₁ ε₂ : R) (s : ℕ) : counit ε₁ ε₂ (gen ε₁ ε₂ 0 s) = 0 := lift_gen _ _ s

/-- At level zero the counit reads off the coefficient of the empty word. -/
theorem counit_apply (ε₁ ε₂ : R) (x : W1Inf R ε₁ ε₂ 0) :
    counit ε₁ ε₂ x = vacCoeff R ε₁ ε₂ 0 x • vac (𝕜 := R) :=
  map_eq_vacCoeff_smul_of_gen_eq_zero _ (counit_gen ε₁ ε₂) x

/-- The counit maps the stress tensor `T` to zero. -/
theorem counit_stress (ε₁ ε₂ : R) : counit ε₁ ε₂ (stress ε₁ ε₂ 0) = 0 := by
  unfold stress
  rw [map_sub, map_sub, map_smul, map_smul, VertexAlgHom.map_prod, VertexAlgHom.map_T, counit_gen,
    counit_gen]
  simp

/-- The counit maps the field `V` of spin three to zero. -/
theorem counit_spin3 (ε₁ ε₂ : R) : counit ε₁ ε₂ (spin3 ε₁ ε₂ 0) = 0 := by
  unfold spin3
  rw [map_sub, map_sub, map_sub, map_add, map_sub, map_smul, map_smul, map_smul, map_smul, map_smul,
    VertexAlgHom.map_prod, VertexAlgHom.map_prod, VertexAlgHom.map_prod, VertexAlgHom.map_prod,
    VertexAlgHom.map_T, VertexAlgHom.map_T, VertexAlgHom.map_T, VertexAlgHom.map_T, counit_stress,
    counit_gen, counit_gen, counit_gen]
  simp

/-- The counit on the right factor. -/
theorem counit_right (ε₁ ε₂ ψ : R) :
    (tensorHom (VertexAlgHom.id (𝕜 := R) (W1Inf R ε₁ ε₂ ψ)) (counit ε₁ ε₂)).comp
      (coprod ε₁ ε₂ ψ 0) =
      (tensorInl R (W1Inf R ε₁ ε₂ ψ) (Trivial R)).comp (castLevel ε₁ ε₂ (add_zero ψ)) := by
  refine hom_ext_JTV ?_ ?_ ?_
  · rw [hom_comp_apply, hom_comp_apply, castLevel_gen, coprod_J]
    simp only [map_add, tensorHom_tmul, hom_id_apply, VertexAlgHom.map_vac, counit_gen,
      TensorProduct.tmul_zero, add_zero, tensorInl_apply]
  · rw [hom_comp_apply, hom_comp_apply, castLevel_stress, coprod_stress]
    simp only [map_add, map_smul, tensorHom_tmul, hom_id_apply, VertexAlgHom.map_vac,
      VertexAlgHom.map_T, counit_gen, counit_stress, map_zero, TensorProduct.tmul_zero, add_zero,
      smul_zero, mul_zero, zero_smul, sub_zero, tensorInl_apply]
  · rw [hom_comp_apply, hom_comp_apply, castLevel_spin3, coprod_spin3]
    simp only [map_add, map_sub, map_smul, tensorHom_tmul, hom_id_apply, VertexAlgHom.map_vac,
      VertexAlgHom.map_T, counit_gen, counit_stress, counit_spin3, map_zero,
      TensorProduct.tmul_zero, add_zero, smul_zero, mul_zero, zero_mul, zero_smul, sub_zero,
      tensorInl_apply]

/-- The counit on the left factor. -/
theorem counit_left (ε₁ ε₂ ψ : R) :
    (tensorHom (counit ε₁ ε₂) (VertexAlgHom.id (𝕜 := R) (W1Inf R ε₁ ε₂ ψ))).comp
      (coprod ε₁ ε₂ 0 ψ) =
      (tensorInr R (Trivial R) (W1Inf R ε₁ ε₂ ψ)).comp (castLevel ε₁ ε₂ (zero_add ψ)) := by
  refine hom_ext_JTV ?_ ?_ ?_
  · rw [hom_comp_apply, hom_comp_apply, castLevel_gen, coprod_J]
    simp only [map_add, tensorHom_tmul, hom_id_apply, VertexAlgHom.map_vac, counit_gen,
      TensorProduct.zero_tmul, zero_add, tensorInr_apply]
  · rw [hom_comp_apply, hom_comp_apply, castLevel_stress, coprod_stress]
    simp only [map_add, map_sub, map_smul, tensorHom_tmul, hom_id_apply, VertexAlgHom.map_vac,
      VertexAlgHom.map_T, counit_gen, counit_stress, map_zero, TensorProduct.zero_tmul, zero_add,
      add_zero, smul_zero, mul_zero, zero_smul, sub_zero, tensorInr_apply]
  · rw [hom_comp_apply, hom_comp_apply, castLevel_spin3, coprod_spin3]
    simp only [map_add, map_sub, map_smul, tensorHom_tmul, hom_id_apply, VertexAlgHom.map_vac,
      VertexAlgHom.map_T, counit_gen, counit_stress, counit_spin3, map_zero,
      TensorProduct.zero_tmul, zero_add, add_zero, smul_zero, mul_zero, zero_mul, zero_smul,
      sub_zero, tensorInr_apply]

end W1Inf

end W1Infinity
