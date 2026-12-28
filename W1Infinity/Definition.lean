module

public import W1Infinity.Integral.Lattice

/-!
# `W_{1+∞}` as a vertex algebra with parameters `ε₁, ε₂, ψ`

For every commutative `ℚ`-algebra `R` and all `ε₁ ε₂ ψ : R`, `W1Inf R ε₁ ε₂ ψ` is a vertex algebra
over `R`. No parameter has to be invertible. Put `ε₃ = -ε₁ - ε₂`.

* It is free with basis `W1Inf.basis`, indexed by finite multisets of pairs `(s, r)`; the pair
  `(s, r)` stands for `Tʳ (gen s)`.
* `gen s` is the generator `u_{s+1}` of conformal weight `s + 1`. The current `J = gen 0` has level
  `ψ`.
* If `ε₁, ε₂` are invertible, `gen s = ε₁^s ε₂⁻¹ U_{s+1}` (`W1Infinity.Compare`). Here `α = ε₃/ε₁`, `λ = -ε₁ε₂ψ`, and
  in `λ` free bosons `Jᵢ` of level `α + 1` the `U_s` are given by `∏ (α∂ - Jᵢ) = ∑ₛ (-1)^s U_s (α∂)^(λ-s)`. Their
  structure constants are polynomials in `α` and `λ`, so `λ` need not be a natural number.
* A ring homomorphism maps `W1Inf R ε₁ ε₂ ψ` to the algebra with the image parameters
  (`W1Inf.map`).

The definition is a base change of the integral form over `ℚ[ε₁, ε₂, ψ]` constructed in
`W1Infinity.Integral.Lattice`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

/-- The vertex algebra `W_{1+∞}` with parameters `ε₁, ε₂` and level `ψ`, as a free module. -/
@[ext]
structure W1Inf (R : Type*) [CommRing R] [Algebra ℚ R] (ε₁ ε₂ ψ : R) where
  /-- The coordinates in the basis of ordered words. -/
  coeff : WMonomial →₀ R

/-- Specialization of the parameters: the homomorphism `ℚ[ε₁, ε₂, ψ] → R`. -/
def paramHom {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₂ ψ : R) : Par →+* R :=
  MvPolynomial.eval₂Hom (algebraMap ℚ R) ![ε₁, ε₂, ψ]

section ParamHom

variable {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₂ ψ : R)

@[simp] theorem paramHom_e₁ : paramHom ε₁ ε₂ ψ Par.e₁ = ε₁ := by
  simp [paramHom, Par.e₁]

@[simp] theorem paramHom_e₂ : paramHom ε₁ ε₂ ψ Par.e₂ = ε₂ := by
  simp [paramHom, Par.e₂]

@[simp] theorem paramHom_ψ : paramHom ε₁ ε₂ ψ Par.ψ = ψ := by
  simp [paramHom, Par.ψ]

theorem ringHom_comp_paramHom {R' : Type*} [CommRing R'] [Algebra ℚ R'] (f : R →+* R') :
    f.comp (paramHom ε₁ ε₂ ψ) = paramHom (f ε₁) (f ε₂) (f ψ) := by
  apply MvPolynomial.ringHom_ext
  · intro q
    simp only [paramHom, RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
    exact map_ratAlgebraMap f q
  · intro i
    simp only [paramHom, RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
    fin_cases i <;> rfl

theorem paramHom_univ : paramHom Par.e₁ Par.e₂ Par.ψ = RingHom.id Par := by
  apply MvPolynomial.ringHom_ext
  · intro q
    simp only [paramHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, RingHom.id_apply]; rfl
  · intro i
    simp only [paramHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, RingHom.id_apply]
    fin_cases i <;> rfl

end ParamHom

namespace W1Inf

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ : R}

instance : Zero (W1Inf R ε₁ ε₂ ψ) := ⟨⟨0⟩⟩
instance : Add (W1Inf R ε₁ ε₂ ψ) := ⟨fun x y => ⟨x.coeff + y.coeff⟩⟩
instance : Neg (W1Inf R ε₁ ε₂ ψ) := ⟨fun x => ⟨-x.coeff⟩⟩
instance : Sub (W1Inf R ε₁ ε₂ ψ) := ⟨fun x y => ⟨x.coeff - y.coeff⟩⟩
instance : SMul R (W1Inf R ε₁ ε₂ ψ) := ⟨fun c x => ⟨c • x.coeff⟩⟩

instance : AddCommGroup (W1Inf R ε₁ ε₂ ψ) where
  add_assoc _ _ _ := W1Inf.ext (add_assoc _ _ _)
  zero_add _ := W1Inf.ext (zero_add _)
  add_zero _ := W1Inf.ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := W1Inf.ext (neg_add_cancel _)
  add_comm _ _ := W1Inf.ext (add_comm _ _)
  sub_eq_add_neg _ _ := W1Inf.ext (sub_eq_add_neg _ _)

instance : Module R (W1Inf R ε₁ ε₂ ψ) where
  one_smul _ := W1Inf.ext (one_smul R _)
  mul_smul r s _ := W1Inf.ext (mul_smul r s _)
  smul_zero r := W1Inf.ext (smul_zero r)
  smul_add r _ _ := W1Inf.ext (smul_add r _ _)
  add_smul r s _ := W1Inf.ext (add_smul r s _)
  zero_smul _ := W1Inf.ext (zero_smul R _)

/-- The coordinates as a linear equivalence. -/
def coeffLinear : W1Inf R ε₁ ε₂ ψ ≃ₗ[R] (WMonomial →₀ R) where
  toFun := coeff
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coeff_add (x y : W1Inf R ε₁ ε₂ ψ) : (x + y).coeff = x.coeff + y.coeff := rfl
@[simp] theorem coeff_smul (c : R) (x : W1Inf R ε₁ ε₂ ψ) : (c • x).coeff = c • x.coeff := rfl
@[simp] theorem coeff_zero : (0 : W1Inf R ε₁ ε₂ ψ).coeff = 0 := rfl

/-- The basis of ordered words in the generators and their derivatives. -/
def basis : Module.Basis WMonomial R (W1Inf R ε₁ ε₂ ψ) := .ofRepr coeffLinear

theorem basis_apply (m : WMonomial) :
    (basis m : W1Inf R ε₁ ε₂ ψ) = ⟨Finsupp.single m 1⟩ := rfl

@[simp] theorem coeff_basis (m : WMonomial) :
    (basis m : W1Inf R ε₁ ε₂ ψ).coeff = Finsupp.single m 1 := rfl

/-- Specialization of the integral form. -/
def spec (ε₁ ε₂ ψ : R) : (WMonomial →₀ Par) →ₛₗ[paramHom ε₁ ε₂ ψ] W1Inf R ε₁ ε₂ ψ where
  toFun x := ⟨x.mapRange (paramHom ε₁ ε₂ ψ) (map_zero _)⟩
  map_add' x y := W1Inf.ext (Finsupp.mapRange_add (hf := map_zero _) (map_add _) x y)
  map_smul' c x := W1Inf.ext (by
    ext m
    change paramHom ε₁ ε₂ ψ (c * x m) = paramHom ε₁ ε₂ ψ c * paramHom ε₁ ε₂ ψ (x m)
    exact map_mul _ _ _)

theorem spec_coeff (x : WMonomial →₀ Par) (m : WMonomial) :
    (spec ε₁ ε₂ ψ x).coeff m = paramHom ε₁ ε₂ ψ (x m) := rfl

@[simp] theorem spec_single (m : WMonomial) :
    spec ε₁ ε₂ ψ (Finsupp.single m 1) = basis m := by
  apply W1Inf.ext
  change (Finsupp.single m 1).mapRange (paramHom ε₁ ε₂ ψ) (map_zero _) = _
  rw [Finsupp.mapRange_single, map_one]; rfl

theorem span_spec : Submodule.span R (Set.range (spec ε₁ ε₂ ψ)) = ⊤ := by
  refine top_unique ?_
  rw [← basis.span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨m, rfl⟩
  exact ⟨Finsupp.single m 1, spec_single m⟩

/-- The `n`-th product, on the basis. -/
def product (n : ℤ) : W1Inf R ε₁ ε₂ ψ →ₗ[R] W1Inf R ε₁ ε₂ ψ →ₗ[R] W1Inf R ε₁ ε₂ ψ :=
  basis.constr R fun m₁ => basis.constr R fun m₂ =>
    spec ε₁ ε₂ ψ (latticeProd n (Finsupp.single m₁ 1) (Finsupp.single m₂ 1))

theorem product_basis (n : ℤ) (m₁ m₂ : WMonomial) :
    product n (basis m₁) (basis m₂) =
      spec ε₁ ε₂ ψ (latticeProd n (Finsupp.single m₁ 1) (Finsupp.single m₂ 1)) := by
  unfold product
  rw [Module.Basis.constr_basis, Module.Basis.constr_basis]

theorem product_spec (n : ℤ) (x y : WMonomial →₀ Par) :
    product n (spec ε₁ ε₂ ψ x) (spec ε₁ ε₂ ψ y) = spec ε₁ ε₂ ψ (latticeProd n x y) := by
  have hsingle : ∀ (m : WMonomial) (c : Par),
      (Finsupp.single m c : WMonomial →₀ Par) = c • Finsupp.single m 1 := by
    intro m c; rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg]
  | single m₁ c₁ =>
    induction y using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add f g hf hg => simp only [map_add, hf, hg]
    | single m₂ c₂ =>
      rw [hsingle m₁, hsingle m₂]
      simp only [map_smulₛₗ, LinearMap.smul_apply, spec_single, product_basis, RingHom.id_apply]

/-- **The vertex algebra `W_{1+∞}`** over an arbitrary commutative `ℚ`-algebra. -/
instance instVertexAlgebra : VertexAlgebra R (W1Inf R ε₁ ε₂ ψ) :=
  letI := latticeVertexAlgebra
  ofSpanning (spec ε₁ ε₂ ψ) span_spec product product_spec

theorem spec_isVertexHom :
    letI := latticeVertexAlgebra
    IsVertexHom (spec ε₁ ε₂ ψ) :=
  let _ := latticeVertexAlgebra
  ofSpanning_isVertexHom (spec ε₁ ε₂ ψ) span_spec product product_spec

theorem prod_eq_product (n : ℤ) (x y : W1Inf R ε₁ ε₂ ψ) : prod (𝕜 := R) n x y = product n x y := rfl

theorem vac_eq_basis : vac (𝕜 := R) = (basis 0 : W1Inf R ε₁ ε₂ ψ) := spec_single 0

variable (ε₁ ε₂ ψ) in
/-- The generator `u_{s+1}` of conformal weight `s + 1`. -/
def gen (s : ℕ) : W1Inf R ε₁ ε₂ ψ := basis (Finsupp.single (s, 0) 1)

theorem gen_eq_basis (s : ℕ) : gen ε₁ ε₂ ψ s = basis (Finsupp.single (s, 0) 1) := rfl

/-! ### Words -/

theorem lattice_single_eq (m : WMonomial) :
    letI := latticeVertexAlgebra
    (Finsupp.single m 1 : WMonomial →₀ Par) =
      derivWord Par (fun s => Finsupp.single (Finsupp.single (s, 0) 1) 1) (wMonList m) := by
  let _ := latticeVertexAlgebra
  apply latticeMap_injective
  rw [latticeMap_isVertexHom.map_derivWord, latticeMap_single, map_one, one_smul, locBasis_eq]
  congr 1
  funext s
  rw [latticeMap_single, map_one, one_smul, locGen_eq_locBasis]

/-- Every basis vector is the ordered creation word of its monomial. -/
theorem basis_eq_derivWord (m : WMonomial) :
    basis m = derivWord R (gen ε₁ ε₂ ψ) (wMonList m) := by
  let _ := latticeVertexAlgebra
  rw [← spec_single, lattice_single_eq, (spec_isVertexHom (R := R)).map_derivWord]
  congr 1
  funext s
  exact spec_single _

variable (ε₁ ε₂ ψ) in
/-- The generators strongly generate. -/
theorem allWords_gen : allWords R (gen ε₁ ε₂ ψ) = ⊤ := by
  refine top_unique ?_
  rw [← basis.span_eq]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨m, rfl⟩
  rw [basis_eq_derivWord, derivWord_eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- A homomorphism out of `W1Inf` is determined by the images of the generators. -/
theorem hom_ext {V : Type*} [AddCommGroup V] [Module R V] [VertexAlgebra R V]
    {f g : VertexAlgHom R (W1Inf R ε₁ ε₂ ψ) V} (h : ∀ s, f (gen ε₁ ε₂ ψ s) = g (gen ε₁ ε₂ ψ s)) :
    f = g := by
  have h1 := (isVertexHom_of_hom f).ext_of_words (isVertexHom_of_hom g) (allWords_gen ε₁ ε₂ ψ) h
  exact VertexAlgHom.ext fun a => LinearMap.congr_fun h1 a

/-! ### Change of base ring and of parameters -/

section Map

variable {R' : Type*} [CommRing R'] [Algebra ℚ R'] {ε₁' ε₂' ψ' : R'}

/-- The map induced by a ring homomorphism that carries the parameters to the parameters. -/
def map (f : R →+* R') (_h₁ : f ε₁ = ε₁') (_h₂ : f ε₂ = ε₂') (_h₃ : f ψ = ψ') :
    W1Inf R ε₁ ε₂ ψ →ₛₗ[f] W1Inf R' ε₁' ε₂' ψ' where
  toFun x := ⟨x.coeff.mapRange f (map_zero f)⟩
  map_add' x y := W1Inf.ext (Finsupp.mapRange_add (hf := map_zero f) (map_add f) x.coeff y.coeff)
  map_smul' c x := W1Inf.ext (by
    ext m
    change f (c * x.coeff m) = f c * f (x.coeff m)
    exact map_mul _ _ _)

variable (f : R →+* R') (h₁ : f ε₁ = ε₁') (h₂ : f ε₂ = ε₂') (h₃ : f ψ = ψ')

theorem map_coeff (x : W1Inf R ε₁ ε₂ ψ) (m : WMonomial) :
    (map f h₁ h₂ h₃ x).coeff m = f (x.coeff m) := rfl

@[simp] theorem map_basis (m : WMonomial) : map f h₁ h₂ h₃ (basis m) = basis m := by
  apply W1Inf.ext
  change (Finsupp.single m 1).mapRange f (map_zero f) = _
  rw [Finsupp.mapRange_single, map_one]; rfl

/-- The image of the map induced by a ring homomorphism spans the algebra. -/
theorem span_range_map : Submodule.span R' (Set.range (map f h₁ h₂ h₃)) = ⊤ := by
  refine top_unique ?_
  rw [← basis.span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨m, rfl⟩
  exact ⟨basis m, map_basis f h₁ h₂ h₃ m⟩

@[simp] theorem map_gen (s : ℕ) :
    map f h₁ h₂ h₃ (gen ε₁ ε₂ ψ s) = gen ε₁' ε₂' ψ' s := map_basis f h₁ h₂ h₃ _

theorem map_spec (x : WMonomial →₀ Par) :
    map f h₁ h₂ h₃ (spec ε₁ ε₂ ψ x) = spec ε₁' ε₂' ψ' x := by
  apply W1Inf.ext
  ext m
  rw [map_coeff, spec_coeff, spec_coeff]
  subst h₁ h₂ h₃
  rw [← ringHom_comp_paramHom]; rfl

theorem map_isVertexHom : IsVertexHom (map f h₁ h₂ h₃) := by
  refine ⟨by rw [vac_eq_basis, map_basis, ← vac_eq_basis], fun n a b => ?_⟩
  induction a using span_range_induction span_spec with
  | h0 => simp only [map_zero, LinearMap.zero_apply]
  | hadd x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | hsmul c x hx => simp only [map_smulₛₗ, LinearMap.smul_apply, hx, RingHom.id_apply]
  | hφ x =>
    induction b using span_range_induction span_spec with
    | h0 => simp only [map_zero]
    | hadd y z hy hz => simp only [map_add, hy, hz]
    | hsmul c y hy => simp only [map_smulₛₗ, hy, RingHom.id_apply]
    | hφ y =>
      rw [prod_eq_product, prod_eq_product, product_spec, map_spec, map_spec, map_spec,
        product_spec]

end Map

end W1Inf

end W1Infinity
