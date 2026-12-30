module

public import W1Infinity.InvariantRing
public import VertexAlgebraTools.Constructions.Specialization

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# `W_{1+∞}` over `ℚ[σ₂, σ₃, ψ]`

In the basis of ordered monomials in the triality-invariant generators `w_s` the structure constants
of `W_{1+∞}` are invariant under permutations of `ε₁, ε₂, ε₃`, hence polynomials in
`σ₂ = ε₁ε₂ + ε₂ε₃ + ε₃ε₁`, `σ₃ = ε₁ε₂ε₃` and `ψ` (`exists_invConst`). They define a vertex algebra
`W1Sym R s₂ s₃ ψ` for every commutative `ℚ`-algebra `R` and all `s₂, s₃, ψ` in `R`, also if
`x³ + s₂x - s₃` has no roots in `R`. It is conformal with central charge `-s₂ψ - s₃²ψ³`
(`W1Sym.virasoro`), and

`W1Sym R σ₂(ε) σ₃(ε) ψ ≅ W1Inf R ε₁ ε₂ ψ` (`symmetricForm`).

In particular `W1Inf R ε₁ ε₂ ψ` depends on `ε₁`, `ε₂` only through `σ₂` and `σ₃` (`equivOfSigma`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools W1Infinity.Fock VertexSuperAlgebra

namespace W1Inf

/-! ### Symmetry of the structure constants -/

section Constants

theorem repr_map_invBasis {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    {ε₁ ε₂ ψ : R} {ε₁' ε₂' ψ' : S} (f : R →+* S) (h₁ : f ε₁ = ε₁') (h₂ : f ε₂ = ε₂')
    (h₃ : f ψ = ψ') (x : W1Inf R ε₁ ε₂ ψ) (m : WMonomial) :
    (invBasis ε₁' ε₂' ψ').repr (map f h₁ h₂ h₃ x) m = f ((invBasis ε₁ ε₂ ψ).repr x m) := by
  classical
  have hx := (invBasis ε₁ ε₂ ψ).linearCombination_repr x
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hx
  have h := congrArg (map f h₁ h₂ h₃) hx
  rw [map_sum] at h
  rw [← h, map_sum, Finsupp.finsetSum_apply]
  have h4 : ∀ i ∈ ((invBasis ε₁ ε₂ ψ).repr x).support, ((invBasis ε₁' ε₂' ψ').repr
      (map f h₁ h₂ h₃ ((invBasis ε₁ ε₂ ψ).repr x i • invBasis ε₁ ε₂ ψ i))) m =
      if i = m then f ((invBasis ε₁ ε₂ ψ).repr x m) else 0 := by
    intro i _
    rw [map_smulₛₗ, map_invBasis, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul]
    by_cases hi : i = m
    · subst hi; rw [Finsupp.single_eq_same, mul_one, ite_eq_left rfl]
    · rw [Finsupp.single_eq_of_ne (Ne.symm hi), mul_zero, ite_eq_right hi]
  rw [Finset.sum_congr rfl h4, Finset.sum_ite_eq']
  split
  · rfl
  · rename_i h5; rw [Finsupp.notMem_support_iff.mp h5, map_zero]

theorem repr_hom_invBasis {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ ε₁' ε₂' ψ' : R}
    (f : W1Inf R ε₁ ε₂ ψ →ₗ[R] W1Inf R ε₁' ε₂' ψ')
    (hf : ∀ m, f (invBasis ε₁ ε₂ ψ m) = invBasis ε₁' ε₂' ψ' m) (x : W1Inf R ε₁ ε₂ ψ) :
    (invBasis ε₁' ε₂' ψ').repr (f x) = (invBasis ε₁ ε₂ ψ).repr x := by
  have h : (invBasis ε₁' ε₂' ψ').repr.toLinearMap ∘ₗ f = (invBasis ε₁ ε₂ ψ).repr.toLinearMap := by
    refine (invBasis ε₁ ε₂ ψ).ext fun m => ?_
    rw [LinearMap.comp_apply, hf]
    exact ((invBasis ε₁' ε₂' ψ').repr_self m).trans ((invBasis ε₁ ε₂ ψ).repr_self m).symm
  exact LinearMap.congr_fun h x

/-- The structure constants of the invariant basis over `ℚ[ε₁, ε₂, ψ]`. -/
def invConst (n : ℤ) (m₁ m₂ m : WMonomial) : Par :=
  (invBasis Par.e₁ Par.e₂ Par.ψ).repr (prod (𝕜 := Par) n (invBasis Par.e₁ Par.e₂ Par.ψ m₁)
    (invBasis Par.e₁ Par.e₂ Par.ψ m₂)) m

theorem permRing_e₁ (π : Equiv.Perm (Fin 3)) : permRing π Par.e₁ = univEps (π 0) :=
  paramHom_e₁ _ _ _

theorem permRing_e₂ (π : Equiv.Perm (Fin 3)) : permRing π Par.e₂ = univEps (π 1) :=
  paramHom_e₂ _ _ _

theorem permRing_ψ (π : Equiv.Perm (Fin 3)) : permRing π Par.ψ = Par.ψ := paramHom_ψ _ _ _

/-- **The structure constants are invariant under permutations of `ε₁, ε₂, ε₃`.** -/
theorem permRing_invConst (π : Equiv.Perm (Fin 3)) (n : ℤ) (m₁ m₂ m : WMonomial) :
    permRing π (invConst n m₁ m₂ m) = invConst n m₁ m₂ m := by
  -- change the parameters, then apply triality
  have h := map_isVertexHom (permRing π) (permRing_e₁ π) (permRing_e₂ π) (permRing_ψ π)
  have h1 := repr_map_invBasis (permRing π) (permRing_e₁ π) (permRing_e₂ π)
    (permRing_ψ π) (prod (𝕜 := Par) n (invBasis Par.e₁ Par.e₂ Par.ψ m₁)
      (invBasis Par.e₁ Par.e₂ Par.ψ m₂)) m
  have h2 := repr_hom_invBasis (triality univEps sum_univEps π Par.ψ).hom.toLinearMap
    (triality_invBasis univEps sum_univEps π Par.ψ) (prod (𝕜 := Par) n
      (invBasis (univEps (π 0)) (univEps (π 1)) Par.ψ m₁)
      (invBasis (univEps (π 0)) (univEps (π 1)) Par.ψ m₂))
  have h3 := (isVertexHom_of_hom (triality univEps sum_univEps π Par.ψ).hom).map_prod n
    (invBasis (univEps (π 0)) (univEps (π 1)) Par.ψ m₁)
    (invBasis (univEps (π 0)) (univEps (π 1)) Par.ψ m₂)
  have e1 := triality_invBasis univEps sum_univEps π Par.ψ m₁
  have e2 := triality_invBasis univEps sum_univEps π Par.ψ m₂
  rw [h.map_prod, map_invBasis, map_invBasis] at h1
  refine h1.symm.trans ?_
  rw [← h2, h3]
  change (invBasis (univEps 0) (univEps 1) Par.ψ).repr (prod (𝕜 := Par) n
    (triality univEps sum_univEps π Par.ψ _) (triality univEps sum_univEps π Par.ψ _)) m = _
  rw [e1, e2]
  rfl

/-- **The structure constants are polynomials in `σ₂`, `σ₃`, `ψ`.** -/
theorem exists_invConst (n : ℤ) (m₁ m₂ m : WMonomial) :
    ∃ q : Par, symInc q = invConst n m₁ m₂ m :=
  exists_symInc_eq fun π => permRing_invConst π n m₁ m₂ m

end Constants

/-! ### The form over `ℚ[σ₂, σ₃, ψ]` -/

section Lattice

/-- The inclusion of the form over `ℚ[σ₂, σ₃, ψ]`, in coordinates, into the algebra over `ℚ[ε₁, ε₂, ψ]`. -/
def symLattice : (WMonomial →₀ Par) →ₛₗ[symInc] Univ :=
  (invBasis Par.e₁ Par.e₂ Par.ψ).repr.symm.toLinearMap ∘ₛₗ specMap WMonomial symInc

theorem repr_symLattice (x : WMonomial →₀ Par) (m : WMonomial) :
    (invBasis Par.e₁ Par.e₂ Par.ψ).repr (symLattice x) m = symInc (x m) := by
  unfold symLattice
  change (invBasis Par.e₁ Par.e₂ Par.ψ).repr ((invBasis Par.e₁ Par.e₂ Par.ψ).repr.symm
    (specMap WMonomial symInc x)) m = _
  rw [LinearEquiv.apply_symm_apply, specMap_apply]

theorem symLattice_single (m : WMonomial) :
    symLattice (Finsupp.single m 1) = invBasis Par.e₁ Par.e₂ Par.ψ m := by
  unfold symLattice
  change (invBasis Par.e₁ Par.e₂ Par.ψ).repr.symm
    (specMap WMonomial symInc (Finsupp.single m 1)) = _
  rw [specMap_single, map_one, Module.Basis.repr_symm_single_one]

theorem symLattice_injective : Function.Injective symLattice := by
  intro x y h
  ext1 m
  refine symInc_injective ?_
  rw [← repr_symLattice, ← repr_symLattice, h]

/-- A vector whose coordinates are polynomials in `σ₂`, `σ₃`, `ψ` lies in the lattice. -/
theorem exists_symLattice_eq {v : Univ}
    (h : ∀ m, (invBasis Par.e₁ Par.e₂ Par.ψ).repr v m ∈ symInc.range) : ∃ z, symLattice z = v := by
  classical
  choose q hq using h
  refine ⟨∑ m ∈ ((invBasis Par.e₁ Par.e₂ Par.ψ).repr v).support, Finsupp.single m (q m), ?_⟩
  apply (invBasis Par.e₁ Par.e₂ Par.ψ).repr.injective
  ext1 m
  rw [repr_symLattice, Finsupp.finsetSum_apply]
  have h1 : ∀ i ∈ ((invBasis Par.e₁ Par.e₂ Par.ψ).repr v).support,
      (Finsupp.single i (q i)) m = if i = m then q m else 0 := by
    intro i _
    by_cases hi : i = m
    · subst hi; rw [Finsupp.single_eq_same, ite_eq_left rfl]
    · rw [Finsupp.single_eq_of_ne (Ne.symm hi), ite_eq_right hi]
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
  split
  · exact hq m
  · rename_i h2; rw [map_zero, Finsupp.notMem_support_iff.mp h2]

theorem exists_symLattice_prod (n : ℤ) (x y : WMonomial →₀ Par) :
    ∃ z, symLattice z = prod (𝕜 := Par) n (symLattice x) (symLattice y) := by
  have hsingle : ∀ (m : WMonomial) (c : Par),
      (Finsupp.single m c : WMonomial →₀ Par) = c • Finsupp.single m 1 := by
    intro m c; rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp only [map_zero, LinearMap.zero_apply]⟩
  | add f g hf hg =>
    obtain ⟨u, hu⟩ := hf
    obtain ⟨v, hv⟩ := hg
    exact ⟨u + v, by simp only [map_add, LinearMap.add_apply, hu, hv]⟩
  | single m₁ c₁ =>
    induction y using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp only [map_zero]⟩
    | add f g hf hg =>
      obtain ⟨u, hu⟩ := hf
      obtain ⟨v, hv⟩ := hg
      exact ⟨u + v, by simp only [map_add, hu, hv]⟩
    | single m₂ c₂ =>
      obtain ⟨z, hz⟩ := exists_symLattice_eq (v := prod (𝕜 := Par) n
        (invBasis Par.e₁ Par.e₂ Par.ψ m₁) (invBasis Par.e₁ Par.e₂ Par.ψ m₂)) fun m => by
          obtain ⟨q, hq⟩ := exists_invConst n m₁ m₂ m
          exact ⟨q, hq⟩
      refine ⟨c₂ • c₁ • z, ?_⟩
      rw [hsingle m₁, hsingle m₂]
      simp only [map_smulₛₗ, LinearMap.smul_apply, symLattice_single, hz, RingHom.id_apply]

/-- The products of the form over `ℚ[σ₂, σ₃, ψ]`, as functions. -/
def symOp (n : ℤ) (x y : WMonomial →₀ Par) : WMonomial →₀ Par :=
  Classical.choose (exists_symLattice_prod n x y)

theorem symLattice_op (n : ℤ) (x y : WMonomial →₀ Par) :
    symLattice (symOp n x y) = prod (𝕜 := Par) n (symLattice x) (symLattice y) :=
  Classical.choose_spec (exists_symLattice_prod n x y)

/-- The products of the form over `ℚ[σ₂, σ₃, ψ]`. -/
def symProd (n : ℤ) :
    (WMonomial →₀ Par) →ₗ[Par] (WMonomial →₀ Par) →ₗ[Par] (WMonomial →₀ Par) :=
  LinearMap.mk₂ Par (symOp n)
    (fun x y z => symLattice_injective (by
      rw [map_add, symLattice_op, symLattice_op, symLattice_op, map_add, map_add,
        LinearMap.add_apply]))
    (fun c x y => symLattice_injective (by
      rw [map_smulₛₗ, symLattice_op, symLattice_op, map_smulₛₗ, map_smul, LinearMap.smul_apply]))
    (fun x y z => symLattice_injective (by
      rw [map_add, symLattice_op, symLattice_op, symLattice_op, map_add, map_add]))
    (fun c x y => symLattice_injective (by
      rw [map_smulₛₗ, symLattice_op, symLattice_op, map_smulₛₗ, map_smul]))

theorem symLattice_vac : symLattice (Finsupp.single 0 1) = vac (𝕜 := Par) := by
  rw [symLattice_single, invBasis_apply]
  have h : wMonList 0 = [] := wMonList_zero
  rw [h, derivWord_nil]

/-- **`W_{1+∞}` over `ℚ[σ₂, σ₃, ψ]`.** -/
@[instance_reducible]
def symVertexAlgebra : VertexAlgebra Par (WMonomial →₀ Par) :=
  VertexAlgebra.ofInjective symLattice symLattice_injective (Finsupp.single 0 1) symProd symLattice_vac
    symLattice_op

theorem symLattice_isVertexHom :
    letI := symVertexAlgebra
    IsVertexHom symLattice :=
  letI := symVertexAlgebra
  ⟨symLattice_vac, symLattice_op⟩

end Lattice

/-! ### The algebra over any base ring -/

/-- **`W_{1+∞}` with parameters `σ₂ = s₂`, `σ₃ = s₃`** over a commutative `ℚ`-algebra. -/
def _root_.W1Infinity.W1Sym (R : Type*) [CommRing R] (_s₂ _s₃ _ψ : R) : Type _ := WMonomial →₀ R

end W1Inf

namespace W1Sym

variable {R : Type*} [CommRing R] {s₂ s₃ ψ : R}

instance : AddCommGroup (W1Sym R s₂ s₃ ψ) := inferInstanceAs (AddCommGroup (WMonomial →₀ R))

instance : Module R (W1Sym R s₂ s₃ ψ) := inferInstanceAs (Module R (WMonomial →₀ R))

variable [Algebra ℚ R]

instance instVertexAlgebra : VertexAlgebra R (W1Sym R s₂ s₃ ψ) :=
  letI := W1Inf.symVertexAlgebra
  VertexAlgebra.specialize (β := WMonomial) (paramHom s₂ s₃ ψ)

variable (s₂ s₃ ψ) in
/-- Specialization of the form over `ℚ[σ₂, σ₃, ψ]`. -/
def spec : (WMonomial →₀ Par) →ₛₗ[paramHom s₂ s₃ ψ] W1Sym R s₂ s₃ ψ :=
  specMap WMonomial (paramHom s₂ s₃ ψ)

theorem spec_isVertexHom :
    letI := W1Inf.symVertexAlgebra
    IsVertexHom (spec s₂ s₃ ψ) :=
  letI := W1Inf.symVertexAlgebra
  specMap_isVertexHom (β := WMonomial) (paramHom s₂ s₃ ψ)

omit [Algebra ℚ R] in
/-- The basis of ordered monomials in the generators `w_s`. -/
def basis : Module.Basis WMonomial R (W1Sym R s₂ s₃ ψ) := Finsupp.basisSingleOne

theorem spec_single (m : WMonomial) :
    spec s₂ s₃ ψ (Finsupp.single m 1) = (basis m : W1Sym R s₂ s₃ ψ) := by
  refine (specMap_single (β := WMonomial) (paramHom s₂ s₃ ψ) m 1).trans ?_
  rw [map_one]
  exact (congrFun Finsupp.coe_basisSingleOne m).symm

theorem span_spec : Submodule.span R (Set.range (spec s₂ s₃ ψ)) = ⊤ :=
  span_specMap (β := WMonomial) (paramHom s₂ s₃ ψ)

/-! ### Comparison with `W1Inf` -/

section Compare

variable (ε₁ ε₂ ψ : R)

theorem paramHom_symInc (q : Par) :
    paramHom ε₁ ε₂ ψ (W1Inf.symInc q) = paramHom (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) ψ q := by
  have h : (paramHom ε₁ ε₂ ψ).comp W1Inf.symInc = paramHom (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) ψ := by
    unfold W1Inf.symInc
    rw [ringHom_comp_paramHom, map_sigma₂, map_sigma₃, paramHom_e₁, paramHom_e₂, paramHom_ψ]
  exact RingHom.congr_fun h q

/-- The linear isomorphism that identifies the bases. -/
def toW1Linear : W1Sym R (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) ψ ≃ₗ[R] W1Inf R ε₁ ε₂ ψ :=
  basis.equiv (W1Inf.invBasis ε₁ ε₂ ψ) (Equiv.refl _)

theorem toW1Linear_basis (m : WMonomial) :
    toW1Linear ε₁ ε₂ ψ (basis m) = W1Inf.invBasis ε₁ ε₂ ψ m := by
  unfold toW1Linear
  rw [Module.Basis.equiv_apply]; rfl

/-- The comparison map is the specialization of the inclusion over `ℚ[σ₂, σ₃, ψ]`. -/
theorem toW1Linear_spec (x : WMonomial →₀ Par) :
    toW1Linear ε₁ ε₂ ψ (spec (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) ψ x) =
      W1Inf.ofUniv ε₁ ε₂ ψ (W1Inf.symLattice x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add f g hf hg => simp only [map_add, hf, hg]
  | single m c =>
    have h : (Finsupp.single m c : WMonomial →₀ Par) = c • Finsupp.single m 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h, map_smulₛₗ (spec _ _ _), map_smul (toW1Linear ε₁ ε₂ ψ), spec_single, toW1Linear_basis,
      map_smulₛₗ W1Inf.symLattice, map_smulₛₗ (W1Inf.ofUniv ε₁ ε₂ ψ), W1Inf.symLattice_single,
      W1Inf.map_invBasis, paramHom_symInc]

theorem toW1Linear_isVertexHom : IsVertexHom (toW1Linear ε₁ ε₂ ψ :
    W1Sym R (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) ψ →ₗ[R] W1Inf R ε₁ ε₂ ψ) := by
  let _ := W1Inf.symVertexAlgebra
  have h1 := W1Inf.symLattice_isVertexHom
  have h2 := W1Inf.ofUniv_isVertexHom ε₁ ε₂ ψ
  refine isVertexHom_of_spanning span_spec spec_isVertexHom ?_ fun n a b => ?_
  · refine (toW1Linear_spec ε₁ ε₂ ψ _).trans ?_
    rw [h1.map_vac, h2.map_vac]
  · refine (toW1Linear_spec ε₁ ε₂ ψ _).trans ?_
    rw [h1.map_prod, h2.map_prod, ← toW1Linear_spec, ← toW1Linear_spec]
    rfl

/-- **The symmetric form.** `W1Sym` at `σ₂(ε)`, `σ₃(ε)` is `W1Inf` at `ε`. -/
def _root_.W1Infinity.W1Inf.symmetricForm :
    VertexAlgEquiv R (W1Sym R (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) ψ) (W1Inf R ε₁ ε₂ ψ) where
  toLinearEquiv := toW1Linear ε₁ ε₂ ψ
  map_vac' := (toW1Linear_isVertexHom ε₁ ε₂ ψ).map_vac
  map_prod' := (toW1Linear_isVertexHom ε₁ ε₂ ψ).map_prod

theorem _root_.W1Infinity.W1Inf.symmetricForm_basis (m : WMonomial) :
    W1Inf.symmetricForm ε₁ ε₂ ψ (basis m) = W1Inf.invBasis ε₁ ε₂ ψ m := toW1Linear_basis ε₁ ε₂ ψ m

end Compare

end W1Sym

namespace W1Inf

section Sigma

variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem equivOfSigma_aux {ε₁ ε₂ ε₁' ε₂' ψ : R} (h₂ : sigma₂ ε₁ ε₂ = sigma₂ ε₁' ε₂')
    (h₃ : sigma₃ ε₁ ε₂ = sigma₃ ε₁' ε₂') : ∃ E : VertexAlgEquiv R (W1Inf R ε₁ ε₂ ψ)
      (W1Inf R ε₁' ε₂' ψ), ∀ m, E (invBasis ε₁ ε₂ ψ m) = invBasis ε₁' ε₂' ψ m := by
  have key : ∀ (s₂ s₃ : R) (e₂ : s₂ = sigma₂ ε₁' ε₂') (e₃ : s₃ = sigma₃ ε₁' ε₂'),
      ∃ E : VertexAlgEquiv R (W1Sym R s₂ s₃ ψ) (W1Inf R ε₁' ε₂' ψ),
        ∀ m, E (W1Sym.basis m) = invBasis ε₁' ε₂' ψ m := by
    rintro _ _ rfl rfl
    exact ⟨symmetricForm ε₁' ε₂' ψ, symmetricForm_basis ε₁' ε₂' ψ⟩
  obtain ⟨E, hE⟩ := key _ _ h₂ h₃
  have hs : ∀ m, (symmetricForm ε₁ ε₂ ψ).symm (invBasis ε₁ ε₂ ψ m) = W1Sym.basis m := fun m => by
    rw [← symmetricForm_basis, VertexAlgEquiv.symm_apply_apply]
  refine ⟨VertexAlgEquiv.ofHoms (E.hom.comp (symmetricForm ε₁ ε₂ ψ).symm.hom)
    ((symmetricForm ε₁ ε₂ ψ).hom.comp E.symm.hom) (fun x => ?_) (fun x => ?_), fun m => ?_⟩
  · change symmetricForm ε₁ ε₂ ψ (E.symm (E ((symmetricForm ε₁ ε₂ ψ).symm x))) = x
    rw [VertexAlgEquiv.symm_apply_apply, VertexAlgEquiv.apply_symm_apply]
  · change E ((symmetricForm ε₁ ε₂ ψ).symm (symmetricForm ε₁ ε₂ ψ (E.symm x))) = x
    rw [VertexAlgEquiv.symm_apply_apply, VertexAlgEquiv.apply_symm_apply]
  · change E ((symmetricForm ε₁ ε₂ ψ).symm (invBasis ε₁ ε₂ ψ m)) = _
    rw [hs, hE]

/-- **`W_{1+∞}` depends on `ε₁`, `ε₂` only through `σ₂` and `σ₃`**, over every base ring. -/
def equivOfSigma {ε₁ ε₂ ε₁' ε₂' : R} (ψ : R) (h₂ : sigma₂ ε₁ ε₂ = sigma₂ ε₁' ε₂')
    (h₃ : sigma₃ ε₁ ε₂ = sigma₃ ε₁' ε₂') :
    VertexAlgEquiv R (W1Inf R ε₁ ε₂ ψ) (W1Inf R ε₁' ε₂' ψ) :=
  Classical.choose (equivOfSigma_aux h₂ h₃)

theorem equivOfSigma_invBasis {ε₁ ε₂ ε₁' ε₂' : R} (ψ : R) (h₂ : sigma₂ ε₁ ε₂ = sigma₂ ε₁' ε₂')
    (h₃ : sigma₃ ε₁ ε₂ = sigma₃ ε₁' ε₂') (m : WMonomial) :
    equivOfSigma ψ h₂ h₃ (invBasis ε₁ ε₂ ψ m) = invBasis ε₁' ε₂' ψ m :=
  Classical.choose_spec (equivOfSigma_aux h₂ h₃) m

theorem invBasis_single {ε₁ ε₂ ψ : R} (s : ℕ) :
    invBasis ε₁ ε₂ ψ (Finsupp.single (s, 0) 1) = invGen ε₁ ε₂ ψ s := by
  rw [invBasis_apply, wMonList_single_one, derivWord_cons, derivWord_nil, prod_neg_one_vac]
  rfl

theorem equivOfSigma_lowSpin {ε₁ ε₂ ε₁' ε₂' : R} (ψ : R) (h₂ : sigma₂ ε₁ ε₂ = sigma₂ ε₁' ε₂')
    (h₃ : sigma₃ ε₁ ε₂ = sigma₃ ε₁' ε₂') (i : Fin 3) :
    equivOfSigma ψ h₂ h₃ (lowSpin ε₁ ε₂ ψ i) = lowSpin ε₁' ε₂' ψ i := by
  have h := equivOfSigma_invBasis ψ h₂ h₃ (Finsupp.single (i.1, 0) 1)
  rw [invBasis_single, invBasis_single] at h
  fin_cases i
  · exact h
  · exact h
  · exact h

end Sigma

end W1Inf

/-! ### Conformal structure of `W1Sym` -/

namespace W1Sym

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The generators `w_{s+1}` of `W1Sym`. -/
def gen (s₂ s₃ ψ : R) (s : ℕ) : W1Sym R s₂ s₃ ψ := basis (Finsupp.single (s, 0) 1)

/-- The central charge as a polynomial in `σ₂`, `σ₃`, `ψ`. -/
def symCharge (s₂ s₃ ψ : R) : R := -(s₂ * ψ) - s₃ ^ 2 * ψ ^ 3

omit [Algebra ℚ R] in
theorem map_symCharge {S : Type*} [CommRing S] (f : R →+* S) (s₂ s₃ ψ : R) :
    f (symCharge s₂ s₃ ψ) = symCharge (f s₂) (f s₃) (f ψ) := by simp [symCharge]

/-- The conformal vector over `ℚ[σ₂, σ₃, ψ]`. -/
def symStress : WMonomial →₀ Par := Finsupp.single (Finsupp.single (1, 0) 1) 1

theorem symLattice_stress :
    W1Inf.symLattice symStress = W1Inf.stress Par.e₁ Par.e₂ Par.ψ := by
  unfold symStress
  rw [W1Inf.symLattice_single, W1Inf.invBasis_single]; rfl

theorem symStress_prod (n : ℤ) (c : Par)
    (h : prod (𝕜 := Par) n (W1Inf.stress Par.e₁ Par.e₂ Par.ψ) (W1Inf.stress Par.e₁ Par.e₂ Par.ψ) =
      W1Inf.symInc c • vac (𝕜 := Par)) :
    letI := W1Inf.symVertexAlgebra
    prod (𝕜 := Par) n symStress symStress = c • vac (𝕜 := Par) := by
  let _ := W1Inf.symVertexAlgebra
  have h1 := W1Inf.symLattice_isVertexHom
  apply W1Inf.symLattice_injective
  rw [h1.map_prod, symLattice_stress, h, map_smulₛₗ, h1.map_vac]

theorem spec_symStress (s₂ s₃ ψ : R) : spec s₂ s₃ ψ symStress = gen s₂ s₃ ψ 1 := spec_single _

/-- **`W1Sym` is conformal**, with conformal vector `w₂ = T` and central charge `-s₂ψ - s₃²ψ³`. -/
def virasoro (s₂ s₃ ψ : R) : VirasoroElement R (W1Sym R s₂ s₃ ψ) :=
  letI := W1Inf.symVertexAlgebra
  have hs : IsVertexHom (spec s₂ s₃ ψ) := spec_isVertexHom
  have hl : IsVertexHom W1Inf.symLattice := W1Inf.symLattice_isVertexHom
  have h0 : ∀ x : WMonomial →₀ Par, prod (𝕜 := Par) 0 symStress x = T (𝕜 := Par) x := fun x => by
    apply W1Inf.symLattice_injective
    rw [hl.map_prod, hl.map_T, symLattice_stress, W1Inf.stress_zero]
  have hzero : ∀ v : W1Sym R s₂ s₃ ψ, prod (𝕜 := R) 0 (gen s₂ s₃ ψ 1) v = T (𝕜 := R) v := fun v => by
    induction v using span_range_induction (span_spec (s₂ := s₂) (s₃ := s₃) (ψ := ψ)) with
    | h0 => rw [map_zero, map_zero]
    | hadd x y hx hy => rw [map_add, map_add, hx, hy]
    | hsmul c x hx => rw [map_smul, map_smul, hx]
    | hφ u =>
      have h1 := hs.map_prod 0 symStress u
      rw [h0, hs.map_T, spec_symStress] at h1
      exact h1.symm
  { omega := gen s₂ s₃ ψ 1
    centralCharge := symCharge s₂ s₃ ψ
    omega_even := VertexAlgebra.proj_even_eq _
    L_neg_one_eq_T := hzero
    omega_zero := hzero _
    omega_one := by
      have h1 : prod (𝕜 := Par) 1 symStress symStress = (2 : Par) • symStress := by
        apply W1Inf.symLattice_injective
        have h2 := W1Inf.stress_one Par.e₁ Par.e₂ Par.ψ (d := 2)
          (W1Inf.stress_mem_wt Par.e₁ Par.e₂ Par.ψ)
        rw [hl.map_prod, map_smulₛₗ, symLattice_stress, h2, map_ofNat]
        rfl
      have h3 := congrArg (spec s₂ s₃ ψ) h1
      rwa [hs.map_prod, map_smulₛₗ, spec_symStress, map_ofNat] at h3
    omega_two := by
      have h1 := symStress_prod 2 0 (by rw [W1Inf.stress_two, map_zero, zero_smul])
      have h3 := congrArg (spec s₂ s₃ ψ) h1
      rwa [hs.map_prod, zero_smul, map_zero, spec_symStress] at h3
    omega_three := by
      have h1 := symStress_prod 3 (ratHalf Par * symCharge Par.e₁ Par.e₂ Par.ψ) (by
        rw [W1Inf.stress_three, map_mul, map_ratHalf, map_symCharge]
        unfold W1Inf.symInc
        rw [paramHom_e₁, paramHom_e₂, paramHom_ψ]; rfl)
      have h3 := congrArg (spec s₂ s₃ ψ) h1
      rwa [hs.map_prod, map_smulₛₗ, spec_symStress, hs.map_vac, map_mul, map_ratHalf, map_symCharge,
        paramHom_e₁, paramHom_e₂, paramHom_ψ] at h3
    omega_ge_four := fun n hn => by
      have h1 := symStress_prod n 0 (by
        rw [map_zero, zero_smul]
        exact W1Inf.prod_eq_zero_of_wt (by omega) (W1Inf.stress_mem_wt _ _ _)
          (W1Inf.stress_mem_wt _ _ _))
      have h3 := congrArg (spec s₂ s₃ ψ) h1
      rwa [hs.map_prod, zero_smul, map_zero, spec_symStress] at h3 }

end W1Sym

end W1Infinity
