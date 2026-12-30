module

public import RectangularW.Points
public import VertexAlgebraTools.Conformal.EnergyOperators
public import VertexAlgebraTools.OperatorProducts.ProductWeights

import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The grading by the conformal weight

The generator `uₛ` of `W_{1+∞}` with matrix coefficients has the conformal weight `s + 1`, and every derivative raises
the weight by one. So the basis vector of a monomial `m`, a finite multiset of letters `((s, a, b), r)`, has the weight
`monWeight m = ∑ (s + 1 + r)`. This file shows that the products respect these weights, for all parameters in every
commutative `ℚ`-algebra, if there are at least two matrix indices.

* `MatW1Inf.energy`: the operator `E` that multiplies the basis vector of `m` by `monWeight m`.
* `MatW1Inf.energy_prod`: `E(x₍ₙ₎y) = (Ex)₍ₙ₎y + x₍ₙ₎(Ey) - (n + 1) x₍ₙ₎y`.
* `MatW1Inf.wt I ε₁ ε₃ c d`: the space of the vectors of weight `d ∈ ℤ`, spanned by the basis vectors of weight `d`. It
  is the eigenspace of `E` for the eigenvalue `d` (`MatW1Inf.mem_wt_iff_energy`).
* `MatW1Inf.prod_mem_wt`: the product `x₍ₙ₎y` of vectors of the weights `a` and `b` has the weight `a + b - n - 1`. So a
  structure constant vanishes, unless the weights match (`MatW1Inf.coeff_prod_basis_eq_zero`).
* `MatW1Inf.weightGrading`: the algebra is the direct sum of these spaces. They are free
  (`MatW1Inf.weightGrading_free`) and finitely generated (`MatW1Inf.weightGrading_finiteType`), there are no vectors of
  negative weight, and the vacuum spans the space of weight zero (`MatW1Inf.weightGrading_cftType`).
* `MatW1Inf.weightGrading_isCompatible`: if `ω` is a conformal vector and `L₀uₛ = (s + 1)uₛ` for all generators, then
  the space of weight `d` consists of vectors with `L₀x = d x`.

The same grading for the algebras with `L` factors is in `RectangularW.TruncationWeights`.

## Proofs

A linear operator `E` with `E(x₍ₙ₎y) = (Ex)₍ₙ₎y + x₍ₙ₎(Ey) - (n + 1) x₍ₙ₎y` is called an energy operator here. An energy
operator with a basis of eigenvectors, whose eigenvalues are natural numbers, defines a grading (`eigenGrading` in
`VertexAlgebraTools.Conformal.EnergyOperators`).

The copies of the affine vertex algebra of `𝔤𝔩(I)` have an energy operator for which all currents have the eigenvalue
one (`copiesEnergy`). By the recursion for the Miura operator its coefficient `Uₛ` has the eigenvalue `s`
(`copiesEnergy_miura`). So the ordered word of the monomial `m` in the Miura fields has the eigenvalue `monWeight m`.

Over the polynomial ring of the parameters `W_{1+∞}` has homomorphisms to the points `c = L/ε₁`, which map the basis
vectors to the ordered words in the Miura fields. They intertwine the two energy operators
(`MatW1Inf.pointHom_energy`). An identity can be checked at these points, so `MatW1Inf.energy` is an energy operator.
The case of arbitrary parameters follows by specialization, because the basis vectors go to the basis vectors.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

/-- The weight of a monomial is the weight of its ordered word. -/
theorem wordWt_ordered {I : Type*} (m : MatMonomial I) : wordWt matWt (ordered m) = monWeight m := by
  conv_rhs => rw [← coe_ordered m]
  rfl

/-! ### The energy operator on the copies of the affine vertex algebra -/

section Copies

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I]

variable (I) in
/-- All currents have the conformal weight one. -/
def currentWeight (α : R) : LinearOPE.Weight (copies ℕ (currentOPE I α)) where
  scale := 1
  wt _ := 1
  lin _ _ _ _ := rfl
  simple _ _ _ := ite_self _
  double _ _ h := absurd rfl h

/-- **The energy operator on the copies of the affine vertex algebra** of `𝔤𝔩(I)`: the energy operator for which all
currents have the eigenvalue one. -/
def copiesEnergy (α : R) : AffineCopies I α →ₗ[R] AffineCopies I α := (currentWeight I α).energy

/-- The operator `copiesEnergy` is an energy operator. -/
theorem isEnergyOperator_copiesEnergy (α : R) : IsEnergyOperator (copiesEnergy (I := I) α) := fun n x y => by
  rw [copiesEnergy, Weight.energy_prod]
  simp [currentWeight]

omit [Algebra ℚ R] in
/-- The currents have the energy one. -/
theorem copiesEnergy_cur (α : R) (i : ℕ) (a b : I) : copiesEnergy α (cur α i a b) = (1 : R) • cur α i a b := by
  rw [copiesEnergy, cur, Weight.energy_gen]
  simp [currentWeight]

variable [Fintype I]

/-- **The coefficient `Uₛ` of the matrix Miura operator has the energy `s`**, for every number of factors. -/
theorem copiesEnergy_miura (α : R) (L s : ℕ) (a b : I) :
    copiesEnergy α (miura α L s a b) = (s : R) • miura α L s a b := by
  have hE := isEnergyOperator_copiesEnergy (I := I) α
  have h0 : ∀ (L : ℕ) (a b : I), copiesEnergy α (miura α L 0 a b) = ((0 : ℕ) : R) • miura α L 0 a b :=
    fun L a b => by rw [miura_zero, map_smul, hE.map_vac, smul_zero, Nat.cast_zero, zero_smul]
  induction L generalizing s a b with
  | zero =>
    cases s with
    | zero => exact h0 _ _ _
    | succ s => rw [miura_zero_succ, map_zero, smul_zero]
  | succ L ih =>
    cases s with
    | zero => exact h0 _ _ _
    | succ s =>
      -- all three terms of the recursion have the energy `s + 1`
      have h1 : ∀ e, copiesEnergy α (prod (𝕜 := R) (-1) (cur α L a e) (miura α L s e b)) =
          ((s + 1 : ℕ) : R) • prod (𝕜 := R) (-1) (cur α L a e) (miura α L s e b) := fun e => by
        rw [hE.prod_eq (copiesEnergy_cur α L a e) (ih s e b)]
        congr 1
        push_cast
        ring
      rw [miura_succ, map_sub, map_add, map_sum, map_smul, hE.map_T, ih, ih, Finset.sum_congr rfl fun e _ => h1 e,
        ← Finset.smul_sum]
      simp only [map_smul]
      push_cast
      module

/-- The ordered word of the monomial `m` in the normalized Miura fields has the energy `monWeight m`. -/
theorem copiesEnergy_scaledWord (α x : R) (L : ℕ) (m : MatMonomial I) :
    copiesEnergy α (scaledWord α x L m) = (monWeight m : R) • scaledWord α x L m := by
  rw [← wordWt_ordered]
  exact (isEnergyOperator_copiesEnergy α).map_modeWord
    (fun i => by rw [map_smul, miuraGen, copiesEnergy_miura, smul_comm]; rfl) _

end Copies

/-! ### The energy operator and the weight spaces of `W_{1+∞}` -/

namespace MatW1Inf

variable {I R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₃ c : R}

/-- **The energy operator** multiplies the basis vector of the monomial `m` by the conformal weight of `m`. -/
def energy : MatW1Inf I R ε₁ ε₃ c →ₗ[R] MatW1Inf I R ε₁ ε₃ c :=
  basis.constr R fun m => (monWeight m : R) • basis m

/-- The energy operator on the basis vectors. -/
@[simp] theorem energy_basis (m : MatMonomial I) :
    energy (basis m : MatW1Inf I R ε₁ ε₃ c) = (monWeight m : R) • basis m := Module.Basis.constr_basis _ _ _ _

/-- The energy operator multiplies the coordinate at a monomial by the weight of the monomial. -/
theorem coeff_energy (x : MatW1Inf I R ε₁ ε₃ c) (m : MatMonomial I) :
    (energy x).coeff m = monWeight m * x.coeff m := by
  have h : (Finsupp.lapply m).comp (coeffLinear.toLinearMap.comp energy) =
      (monWeight m : R) • (Finsupp.lapply m).comp (coeffLinear (I := I) (ε₁ := ε₁) (ε₃ := ε₃) (c := c)).toLinearMap :=
    basis.ext fun m' => by
      change (energy (basis m')).coeff m = _ * (Finsupp.single m' (1 : R)) m
      rw [energy_basis]
      change _ * (Finsupp.single m' (1 : R)) m = _
      by_cases hm : m = m'
      · rw [hm]
      · rw [Finsupp.single_eq_of_ne hm, mul_zero, mul_zero]
  exact LinearMap.congr_fun h x

/-- The generator `uₛ` has the energy `s + 1`. -/
theorem energy_gen (s : ℕ) (a b : I) : energy (gen ε₁ ε₃ c s a b) = ((s + 1 : ℕ) : R) • gen ε₁ ε₃ c s a b := by
  rw [gen, energy_basis, monWeight_singleton]
  rfl

/-- The energy operator commutes with a change of the parameters. -/
theorem map_energy {R' : Type*} [CommRing R'] [Algebra ℚ R'] {ε₁' ε₃' c' : R'} (f : R →+* R') (h₁ : f ε₁ = ε₁')
    (h₃ : f ε₃ = ε₃') (hc : f c = c') (x : MatW1Inf I R ε₁ ε₃ c) :
    map f h₁ h₃ hc (energy x) = energy (map f h₁ h₃ hc x) := by
  refine LinearMap.congr_fun (f := (map f h₁ h₃ hc).comp energy)
    (g := (energy.comp (map f h₁ h₃ hc) : MatW1Inf I R ε₁ ε₃ c →ₛₗ[f] _)) (basis.ext fun m => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, energy_basis, map_smulₛₗ, map_basis, energy_basis, map_natCast]

variable (I ε₁ ε₃ c) in
/-- **The space of the vectors of conformal weight `d`**, spanned by the basis vectors of the monomials of weight
`d`. -/
def wt (d : ℤ) : Submodule R (MatW1Inf I R ε₁ ε₃ c) := basisWt basis monWeight d

/-- A vector has the weight `d` if and only if only monomials of weight `d` occur in it. -/
theorem mem_wt {d : ℤ} {x : MatW1Inf I R ε₁ ε₃ c} :
    x ∈ wt I ε₁ ε₃ c d ↔ ∀ m, x.coeff m ≠ 0 → (monWeight m : ℤ) = d := mem_basisWt

/-- The vectors of weight `d` are the eigenvectors of the energy operator with the eigenvalue `d`. -/
theorem mem_wt_iff_energy {d : ℤ} {x : MatW1Inf I R ε₁ ε₃ c} : x ∈ wt I ε₁ ε₃ c d ↔ energy x = (d : R) • x :=
  mem_basisWt_iff_eigen energy_basis

/-- The basis vector of the monomial `m` has the weight `monWeight m`. -/
theorem basis_mem_wt (m : MatMonomial I) : basis m ∈ wt I ε₁ ε₃ c (monWeight m) :=
  Submodule.subset_span ⟨m, rfl, rfl⟩

/-- The generator `uₛ` has the weight `s + 1`. -/
theorem gen_mem_wt (s : ℕ) (a b : I) : gen ε₁ ε₃ c s a b ∈ wt I ε₁ ε₃ c (s + 1) := by
  rw [mem_wt_iff_energy, energy_gen]
  push_cast
  rfl

variable [DecidableEq I] [Fintype I]

/-- At the points `c = L/ε₁` the energy operator becomes the one of the copies of the affine vertex algebra. -/
theorem pointHom_energy (L : ℕ) (x : MatW1Inf I MatPar MatPar.e₁ MatPar.e₃ MatPar.c) :
    pointHom I L (energy x) = copiesEnergy _ (pointHom I L x) := by
  refine LinearMap.congr_fun (f := (pointHom I L).comp energy)
    (g := ((copiesEnergy _).comp (pointHom I L) : MatW1Inf I MatPar MatPar.e₁ MatPar.e₃ MatPar.c →ₛₗ[genPt L] _))
    (basis.ext fun m => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, energy_basis, map_smulₛₗ, pointHom_basis, copiesEnergy_scaledWord,
    map_natCast]

variable [Nontrivial I]

/-- **The energy of a product**: `E(x₍ₙ₎y) = (Ex)₍ₙ₎y + x₍ₙ₎(Ey) - (n + 1) x₍ₙ₎y`, for all parameters in every
commutative `ℚ`-algebra. -/
theorem energy_prod (n : ℤ) (x y : MatW1Inf I R ε₁ ε₃ c) : energy (prod (𝕜 := R) n x y) =
    prod (𝕜 := R) n (energy x) y + prod (𝕜 := R) n x (energy y) - ((n : R) + 1) • prod (𝕜 := R) n x y := by
  -- over the polynomial ring of the parameters the identity can be checked at the points `c = L/ε₁`
  have key : IsEnergyOperator (energy : MatW1Inf I MatPar MatPar.e₁ MatPar.e₃ MatPar.c →ₗ[MatPar] _) := fun n x y =>
    ext_of_points fun L => by
      simp only [map_sub, map_add, map_smulₛₗ, map_intCast, map_one, (pointHom_isVertexHom (I := I) L).map_prod,
        pointHom_energy, isEnergyOperator_copiesEnergy _ n]
  -- the basis vectors are the images of the basis vectors over the polynomial ring
  refine IsEnergyOperator.of_basis basis (fun n m₁ m₂ => ?_) n x y
  have h₁ := matParHom_e₁ ε₁ ε₃ c
  have h₃ := matParHom_e₃ ε₁ ε₃ c
  have hc := matParHom_c ε₁ ε₃ c
  have h := congrArg (map _ h₁ h₃ hc) (key n (basis m₁) (basis m₂))
  simpa only [map_sub, map_add, map_smulₛₗ, map_intCast, map_one, (map_isVertexHom _ h₁ h₃ hc).map_prod, map_energy,
    map_basis] using h

/-! ### The grading of `W_{1+∞}` -/

variable (I ε₁ ε₃ c) in
/-- **The grading of `W_{1+∞}` with matrix coefficients by the conformal weight**, for all parameters in every
commutative `ℚ`-algebra. The space of weight `d` is `MatW1Inf.wt I ε₁ ε₃ c d`. -/
def weightGrading : WeightGrading R (MatW1Inf I R ε₁ ε₃ c) := eigenGrading energy_prod basis monWeight energy_basis

/-- The spaces of the grading are the spaces `MatW1Inf.wt I ε₁ ε₃ c d`. -/
@[simp] theorem weightGrading_wt : (weightGrading I ε₁ ε₃ c).wt = wt I ε₁ ε₃ c := rfl

variable (I ε₁ ε₃ c) in
/-- The spaces of fixed weight are free. -/
theorem weightGrading_free : (weightGrading I ε₁ ε₃ c).Free := eigenGrading_free _ _ _ _

variable (I ε₁ ε₃ c) in
/-- The spaces of fixed weight are finitely generated. -/
theorem weightGrading_finiteType : (weightGrading I ε₁ ε₃ c).FiniteType :=
  eigenGrading_finiteType _ _ _ _ finite_monWeight_eq

variable (I ε₁ ε₃ c) in
/-- The vacuum spans the space of weight zero, and there are no vectors of negative weight. -/
theorem weightGrading_cftType : (weightGrading I ε₁ ε₃ c).CFTType :=
  eigenGrading_cftType _ _ _ _ vac_eq_basis.symm fun _ => monWeight_eq_zero

/-- The vacuum has the weight zero. -/
theorem vac_mem_wt : vac (𝕜 := R) ∈ wt I ε₁ ε₃ c 0 := (weightGrading I ε₁ ε₃ c).vac_mem

/-- The translation operator raises the weight by one. -/
theorem T_mem_wt {d : ℤ} {x : MatW1Inf I R ε₁ ε₃ c} (hx : x ∈ wt I ε₁ ε₃ c d) :
    T (𝕜 := R) x ∈ wt I ε₁ ε₃ c (d + 1) := (weightGrading I ε₁ ε₃ c).T_mem hx

/-- **The weight of a product**: `x₍ₙ₎y` has the weight `a + b - n - 1`, if `x` and `y` have the weights `a` and
`b`. -/
theorem prod_mem_wt {a b : ℤ} {x y : MatW1Inf I R ε₁ ε₃ c} (hx : x ∈ wt I ε₁ ε₃ c a) (hy : y ∈ wt I ε₁ ε₃ c b)
    (n : ℤ) : prod (𝕜 := R) n x y ∈ wt I ε₁ ε₃ c (a + b - n - 1) := (weightGrading I ε₁ ε₃ c).prod_mem hx hy n

/-- **The structure constants respect the weight.** The coefficient of the monomial `m₃` in the `n`-th product of the
basis vectors of `m₁` and `m₂` vanishes, unless the weight of `m₃` is the sum of the weights of `m₁` and `m₂` minus
`n + 1`. -/
theorem coeff_prod_basis_eq_zero {n : ℤ} {m₁ m₂ m₃ : MatMonomial I}
    (h : (monWeight m₃ : ℤ) ≠ monWeight m₁ + monWeight m₂ - n - 1) :
    (prod (𝕜 := R) n (basis m₁ : MatW1Inf I R ε₁ ε₃ c) (basis m₂)).coeff m₃ = 0 := by
  by_contra h'
  exact h (mem_wt.mp (prod_mem_wt (basis_mem_wt m₁) (basis_mem_wt m₂) n) m₃ h')

/-- **The conformal weight is the eigenvalue of `L₀`** for every conformal vector `ω` with `L₀uₛ = (s + 1)uₛ` for all
generators `uₛ`: then `ω` has the weight two, and `L₀ = ω₍₁₎` acts on the space of weight `d` as multiplication by
`d`. -/
theorem weightGrading_isCompatible {ω : VirasoroElement R (MatW1Inf I R ε₁ ε₃ c)}
    (hω : ∀ s a b, prod (𝕜 := R) 1 ω.omega (gen ε₁ ε₃ c s a b) = ((s + 1 : ℕ) : R) • gen ε₁ ε₃ c s a b) :
    (weightGrading I ε₁ ε₃ c).IsCompatible ω := by
  refine eigenGrading_isCompatible _ _ _ _
    ((isEnergyOperator_prod_one ω.L_neg_one_eq_T).ext_of_closure energy_prod (vertexClosure_gen ε₁ ε₃ c) ?_)
  rintro _ ⟨i, rfl⟩
  exact (hω _ _ _).trans (energy_gen _ _ _).symm

end MatW1Inf

end RectangularW
