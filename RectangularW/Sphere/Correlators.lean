module

public import RectangularW.Sphere.MiuraOperators
public import RectangularW.Sphere.FirstKind
public import VertexAlgebraTools.Correlators.Rationality

import RectangularW.Correlators.Universal
import RectangularW.VacuumWeights
import VertexAlgebraTools.DifferentialOperators.MatrixComposition
import Mathlib.Tactic.Ring

/-!
# The correlators of the two Miura operators

Let `K ≥ 2` be the number of matrix indices, let `Kε₁ + ε₂ + ε₃ = 0`, and let `ε₂` and `ε₃` be units in a commutative
`ℚ`-algebra. The algebra `W_{1+∞}` with matrix coefficients and the parameters `ε₁, ε₃, c` contains two Miura operators

`M⁽ᵏ⁾(x) = ∑ₛ t⁽ᵏ⁾ₛ(x) (-e_k ∂)^{λ_k-s}`,

see `RectangularW.Sphere.MiuraOperators`. For the first kind the mass `e_k` is `ε₃` and the exponent `λ_k` is `ε₁c`. For
the second kind they are `ε₂` and `ε₁ε₃c/ε₂`. For a sequence `k₀, …, k_{n-1}` of kinds let

`⟨M⁽ᵏ⁰⁾(x₀) ⋯ M⁽ᵏⁿ⁻¹⁾(x_{n-1})⟩ = A ∏ᵢ (-eᵢ∂ᵢ)^{λᵢ}`

be the vacuum correlator, a matrix with rows and columns in `Iⁿ`. The pseudo-differential operator `A` is
`miuraCorrelator`, and its coefficients are rational functions of the points.

* `isNormalizedMatrix_miuraCorrelator`: `A = 1 + ∑_{s≠0} J(s) ∏ᵢ ∂ᵢ^(-sᵢ)`, where the matrix elements of `J(s)` are
  homogeneous polynomials of degree `|s|` in the inverse differences `1/(xᵢ - xⱼ)`.
* `commutesWith_miuraCorrelator`: **the correlator commutes with the spin Calogero Hamiltonian** (`miuraHamiltonian`)

  `H = ∑ᵢ eᵢ∂ᵢ² - ∑_{i≠j} (xᵢ - xⱼ)⁻² W_{ij}`,

  where `W_{ij} = ε₁²/eᵢ + ε₁P_{ij}` for two points of the same kind and `W_{ij} = -ε₁P_{ij}^t` for points of different
  kinds. Here `P_{ij}` is the operator that exchanges the matrix indices at the two points, and `P_{ij}^t` is its
  transpose in the index at one of them.
* `eq_miuraCorrelator_iff`: **it is the only normalized matrix with the exponents `λᵢ` that commutes with `H`.**
* `commutesWith_charge_miuraCorrelator`, `eq_miuraCorrelator_iff_charge`: the same two statements for the operators of
  first order `Q^{ab}`, `a ≠ b`, of `VertexAlgebraTools.DifferentialOperators.TwoKinds` instead of `H`.
* `miuraCorrelator_const_true`: if all operators are of the first kind, the correlator is the power `𝒟ₙ^λ` of the matrix
  of differential operators of `RectangularW.Correlators.SphereOperator`.
* `miuraCorrelator_exchange`: the exchange of `ε₂` and `ε₃` exchanges the two kinds and changes nothing else.
* `miuraCorrelator_add`: the correlators for the parameters `c₁` and `c₂` compose to the correlator for `c₁ + c₂`. At
  `c = 0` the correlator is the identity (`miuraCorrelator_level_zero`).
* `map_expand_miuraCorrelator`: the correlators are compatible with homomorphisms of the base rings.

`H` does not depend on `c`, and the exponents are linear in `c`. The statements on the exchange and on the composition
follow from the uniqueness.

*Proof.* The coefficients `t⁽ᵏ⁾ₛ` have the weight `s`, because the duality and the conjugation preserve the conformal
vector. So the correlators are homogeneous rational functions. The operators `M⁽ᵏ⁾` are Miura families for the same
vectors `u₀^{ab}` and `u₁^{ab}`, and the vacuum functional vanishes on the images of the zero modes of the `u₁^{ab}` and
of the creation modes of the `u₀^{ab}`. This gives the commutation with the operators of first order, and these
determine a normalized matrix and imply the equation with `H` (`RectangularW.Calogero.KindFamilies`).

*Sources.* For operators of one kind the correlators were computed by D. Gaiotto, M. Rapčák and Y. Zhou,
arXiv:2309.16929v3, Corollary 9, and the commutation with the Hamiltonian is a part of the proof. For matrices of size
one and operators of three kinds the Hamiltonian is (2.15) of D. Gaiotto and M. Rapčák, arXiv:2012.04118v1. For
operators of one kind D. Gaiotto and K. Zeng, arXiv:2603.08783v2, §3.3, state that a symmetry which contains the
Hamiltonian and the global conformal transformations determines the correlators.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra Calogero Ser
open PsiDS

namespace MatW1Inf

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I]
variable (ε₁ : R) (ε₂ ε₃ : Rˣ) (hε : (Fintype.card I : R) * ε₁ + ε₂ + ε₃ = 0) (c : R)

/-! ### The correlators -/

variable {n : ℕ} (kind : Fin n → Bool)

/-- **The correlator of the Miura operators** `M⁽ᵏⁱ⁾(xᵢ)`, `kᵢ = kind i`: the matrix of operators `A` such that
`⟨M⁽ᵏ⁰⁾(x₀) ⋯ M⁽ᵏⁿ⁻¹⁾(x_{n-1})⟩ = A ∏ᵢ (-eᵢ∂ᵢ)^{λᵢ}`. The coefficients are the correlators of the fields `t⁽ᵏ⁾ₛ^{ab}` as
rational functions. -/
def miuraCorrelator : Matrix (Fin n → I) (Fin n → I) (MultivarPsiDO n R) :=
  familyOperator (fun i => kindMass ε₂ ε₃ (kind i)) fun s x y =>
    ratCor (vacExp I ε₁ (ε₃ : R) c) fun i => miuraField ε₁ ε₂ ε₃ hε c (kind i) (s i) (x i) (y i)

variable (I) in
/-- **The spin Calogero Hamiltonian** for particles of the kinds `kᵢ = kind i`:
`H = ∑ᵢ eᵢ∂ᵢ² - ∑_{i≠j} (xᵢ - xⱼ)⁻² W_{ij}` with `W_{ij} = ε₁²/eᵢ + ε₁P_{ij}` for the same kind and
`W_{ij} = -ε₁P_{ij}^t` for different kinds. -/
def miuraHamiltonian : Matrix (Fin n → I) (Fin n → I) (MultivarPsiDO n R) :=
  kindCalogero (fun i => kindMass ε₂ ε₃ (kind i)) ε₁ kind

/-- **The two Miura operators have spin Calogero correlators.** The masses are `ε₃` and `ε₂`, and the exponents are
`ε₁c` and `ε₁ε₃c/ε₂`. -/
theorem hasSpinCalogeroCorrelators_miuraField : HasSpinCalogeroCorrelators (vacExp I ε₁ (ε₃ : R) c) ε₁ (fun k => k)
    (kindMass ε₂ ε₃) (kindExponent ε₁ ε₂ ε₃ c) (miuraField ε₁ ε₂ ε₃ hε c) :=
  hasSpinCalogeroCorrelators_of_isMatrixMiura (weightGrading_cftType I ε₁ (ε₃ : R) c)
    (fun _ hd _ hx => vacExp_eq_zero_of_mem_wt hd hx) vacExp_vac (miuraField_zero ε₁ ε₂ ε₃ hε c)
    (miuraField_mem_wt ε₁ ε₂ ε₃ hε c) (gen_mem_wt 0) (fun a b _ => gen_mem_wt 1 a b)
    (isMatrixMiura_miuraField ε₁ ε₂ ε₃ hε c) (fun _ _ h => by rw [h]) fun _ _ h => kindMass_add ε₁ ε₂ ε₃ hε h

/-- The rational functions in the definition of `miuraCorrelator` have the correlators of the fields as expansions. -/
private theorem expand_ratCor_miuraField (s : Fin n → ℕ) (x y : Fin n → I) :
    expand R n (ratCor (vacExp I ε₁ (ε₃ : R) c) fun i => miuraField ε₁ ε₂ ε₃ hε c (kind i) (s i) (x i) (y i)) =
      cor (vacExp I ε₁ (ε₃ : R) c) (fun i => miuraField ε₁ ε₂ ε₃ hε c (kind i) (s i) (x i) (y i)) (vac (𝕜 := R)) := by
  obtain ⟨f, -, hf⟩ := exists_rational_cor (weightGrading_cftType I ε₁ (ε₃ : R) c)
    (fun _ hd _ hx => vacExp_eq_zero_of_mem_wt hd hx)
    fun i => miuraField_mem_wt ε₁ ε₂ ε₃ hε c (kind i) (s i) (x i) (y i)
  exact expand_ratCor ⟨f, hf⟩

/-- The correlator `miuraCorrelator` is normalized and commutes with the Hamiltonian. -/
private theorem miuraCorrelator_spec : IsNormalizedMatrix (miuraCorrelator (I := I) ε₁ ε₂ ε₃ hε c kind) ∧
    MatrixCommutesWith (miuraHamiltonian I ε₁ ε₂ ε₃ kind) (fun i => kindExponent ε₁ ε₂ ε₃ c (kind i))
      (miuraCorrelator ε₁ ε₂ ε₃ hε c kind) := by
  obtain ⟨F, h1, h2⟩ := hasSpinCalogeroCorrelators_miuraField (I := I) ε₁ ε₂ ε₃ hε c n kind
  have h3 : miuraCorrelator ε₁ ε₂ ε₃ hε c kind = familyOperator (fun i => kindMass ε₂ ε₃ (kind i)) F :=
    congrArg _ (funext fun s => Matrix.ext fun x y => ratCor_eq (h1 s x y))
  rw [h3]
  exact h2

/-- **The correlator is a normalized matrix of operators.** -/
theorem isNormalizedMatrix_miuraCorrelator : IsNormalizedMatrix (miuraCorrelator (I := I) ε₁ ε₂ ε₃ hε c kind) :=
  (miuraCorrelator_spec ε₁ ε₂ ε₃ hε c kind).1

/-- **The correlators of the two Miura operators commute with the spin Calogero Hamiltonian**, for every sequence of
kinds. -/
theorem commutesWith_miuraCorrelator : MatrixCommutesWith (miuraHamiltonian I ε₁ ε₂ ε₃ kind)
    (fun i => kindExponent ε₁ ε₂ ε₃ c (kind i)) (miuraCorrelator (I := I) ε₁ ε₂ ε₃ hε c kind) :=
  (miuraCorrelator_spec ε₁ ε₂ ε₃ hε c kind).2

/-- **The spin Calogero Hamiltonian determines the correlators.** The correlator of the Miura operators of the kinds
`k₀, …, k_{n-1}` is the only normalized matrix with the exponents `λ_{k₀}, …, λ_{k_{n-1}}` that commutes with the
Hamiltonian. -/
theorem eq_miuraCorrelator_iff {A : Matrix (Fin n → I) (Fin n → I) (MultivarPsiDO n R)} :
    A = miuraCorrelator ε₁ ε₂ ε₃ hε c kind ↔ IsNormalizedMatrix A ∧
      MatrixCommutesWith (miuraHamiltonian I ε₁ ε₂ ε₃ kind) (fun i => kindExponent ε₁ ε₂ ε₃ c (kind i)) A := by
  refine ⟨?_, fun h => ?_⟩
  · rintro rfl
    exact ⟨isNormalizedMatrix_miuraCorrelator ε₁ ε₂ ε₃ hε c kind, commutesWith_miuraCorrelator ε₁ ε₂ ε₃ hε c kind⟩
  · exact eq_of_twoKindCalogero (fun i => (kindMass ε₂ ε₃ (kind i)).isUnit) h.1
      (isNormalizedMatrix_miuraCorrelator ε₁ ε₂ ε₃ hε c kind) h.2 (commutesWith_miuraCorrelator ε₁ ε₂ ε₃ hε c kind)

/-! ### The coefficients -/

/-- **The coefficients are the correlators** of the fields `t⁽ᵏ⁾ₛ^{ab}`, divided by the numbers `(-e_k)ˢ`, because the
operator `A` contains powers of `∂ᵢ` and not of `-eᵢ∂ᵢ`. The correlators are expanded in the region
`|x₀| < |x₁| < ⋯`. -/
theorem expand_miuraCorrelator (s : Fin n → ℕ) (x y : Fin n → I) :
    expand R n (coeffFam (miuraCorrelator ε₁ ε₂ ε₃ hε c kind x y) s) = cor (vacExp I ε₁ (ε₃ : R) c)
      (fun i => (((-kindMass ε₂ ε₃ (kind i))⁻¹ : Rˣ) : R) ^ s i • miuraField ε₁ ε₂ ε₃ hε c (kind i) (s i) (x i) (y i))
        (vac (𝕜 := R)) := by
  rw [cor_smul_all]
  change expand R n (coeffFam (ofFam fun s => invPow (fun i => -kindMass ε₂ ε₃ (kind i)) s • ratCor _ _) s) = _
  rw [coeffFam_ofFam, expand_smul, expand_ratCor_miuraField]
  rfl

/-- **The correlators are compatible with every homomorphism `f` of the base rings** that maps the parameters to the
parameters. The statement compares the expansions of the coefficients in the region `|x₀| < |x₁| < ⋯`. -/
theorem map_expand_miuraCorrelator {R' : Type*} [CommRing R'] [Algebra ℚ R'] {ε₁ c : R} {ε₂ ε₃ : Rˣ} {ε₁' c' : R'}
    {ε₂' ε₃' : R'ˣ} (f : R →+* R') (h₁ : f ε₁ = ε₁') (h₂ : f ε₂ = ε₂') (h₃ : f ε₃ = ε₃') (hc : f c = c')
    (hε : (Fintype.card I : R) * ε₁ + ε₂ + ε₃ = 0) (hε' : (Fintype.card I : R') * ε₁' + ε₂' + ε₃' = 0)
    (a b : Fin n → I) (s : Fin n → ℕ) :
    Ser.map f n (expand R n (coeffFam (miuraCorrelator ε₁ ε₂ ε₃ hε c kind a b) s)) =
      expand R' n (coeffFam (miuraCorrelator ε₁' ε₂' ε₃' hε' c' kind a b) s) := by
  have hu (k : Bool) : f ((-kindMass ε₂ ε₃ k)⁻¹ : Rˣ) = ((-kindMass ε₂' ε₃' k)⁻¹ : R'ˣ) := by
    have h : Units.map (f : R →* R') (-kindMass ε₂ ε₃ k) = -kindMass ε₂' ε₃' k :=
      Units.ext ((map_neg f _).trans (congrArg _ (map_kindMass f h₂ h₃ k)))
    rw [← h, ← map_inv]
    rfl
  have hφ := map_isVertexHom (I := I) f h₁ h₃ hc
  have h := map_cor hφ (ε := vacExp I _ _ _) (ε' := vacExp I _ _ _) (fun _ => rfl) (fun i =>
    (((-kindMass ε₂ ε₃ (kind i))⁻¹ : Rˣ) : R) ^ s i • miuraField ε₁ ε₂ ε₃ hε c (kind i) (s i) (a i) (b i))
      (vac (𝕜 := R))
  simp only [hφ.map_vac, map_smulₛₗ, map_pow, hu, map_miuraField f h₁ h₂ h₃ hc hε hε'] at h
  rw [expand_miuraCorrelator, expand_miuraCorrelator]
  exact h

/-! ### The operators of first order -/

/-- **The correlators commute with the operators of first order** `twoKindCharge`, for `a ≠ b`. -/
theorem commutesWith_charge_miuraCorrelator {a b : I} (hab : a ≠ b) :
    MatrixCommutesWith (twoKindCharge (fun i => (kindMass ε₂ ε₃ (kind i) : R)) ε₁ kind a b)
      (fun i => kindExponent ε₁ ε₂ ε₃ c (kind i)) (miuraCorrelator ε₁ ε₂ ε₃ hε c kind) :=
  commutesWith_twoKindCharge (fun i => isMatrixMiura_miuraField ε₁ ε₂ ε₃ hε c (kind i))
    (killsCreation_gen_zero ε₁ (ε₃ : R) c) (fun a b _ => vacExp_gen_one_zero ε₁ (ε₃ : R) c a b)
      (expand_ratCor_miuraField ε₁ ε₂ ε₃ hε c kind) hab

/-- **The operators of first order determine the correlators.** -/
theorem eq_miuraCorrelator_iff_charge {A : Matrix (Fin n → I) (Fin n → I) (MultivarPsiDO n R)} :
    A = miuraCorrelator ε₁ ε₂ ε₃ hε c kind ↔ IsNormalizedMatrix A ∧ ∀ a b : I, a ≠ b →
      MatrixCommutesWith (twoKindCharge (fun i => (kindMass ε₂ ε₃ (kind i) : R)) ε₁ kind a b)
        (fun i => kindExponent ε₁ ε₂ ε₃ c (kind i)) A := by
  refine ⟨?_, fun h => ?_⟩
  · rintro rfl
    exact ⟨isNormalizedMatrix_miuraCorrelator ε₁ ε₂ ε₃ hε c kind, fun _ _ hab =>
      commutesWith_charge_miuraCorrelator ε₁ ε₂ ε₃ hε c kind hab⟩
  · exact eq_of_twoKindCharge (fun i => (kindMass ε₂ ε₃ (kind i)).isUnit) h.1
      (isNormalizedMatrix_miuraCorrelator ε₁ ε₂ ε₃ hε c kind) h.2 fun _ _ hab =>
        commutesWith_charge_miuraCorrelator ε₁ ε₂ ε₃ hε c kind hab

/-! ### Operators of the first kind only -/

/-- **The correlator of operators of the first kind** is the power `𝒟ₙ^λ`, `λ = ε₁c`, of the matrix of differential
operators `𝒟ₙ` of `RectangularW.Correlators.SphereOperator`. -/
theorem miuraCorrelator_const_true :
    miuraCorrelator ε₁ ε₂ ε₃ hε c (fun _ : Fin n => true) = spherePow (n := n) (I := I) ε₁ ε₃ (ε₁ * c) := by
  have h (s : ℕ) (a b : I) : miuraField ε₁ ε₂ ε₃ hε c true s a b = tgen ε₁ (ε₃ : R) c s a b := by
    cases s <;> rfl
  refine Matrix.ext fun x y => congrArg ofFam (funext fun s => congrArg _ (ratCor_eq ?_))
  simp only [h]
  exact (cor_tgen ε₁ (ε₃ : R) c s x y).symm

/-! ### The exchange of the parameters `ε₂` and `ε₃` -/

/-- **The exchange of `ε₂` and `ε₃` exchanges the two kinds** of Miura operators and changes nothing else. -/
theorem miuraCorrelator_exchange {c' : R} (hc : (ε₂ : R) * c' = ε₃ * c)
    (hε' : (Fintype.card I : R) * ε₁ + ε₃ + ε₂ = 0) :
    miuraCorrelator ε₁ ε₃ ε₂ hε' c' (fun i => !kind i) = miuraCorrelator (I := I) ε₁ ε₂ ε₃ hε c kind := by
  have hm (k : Bool) : kindMass ε₃ ε₂ (!k) = kindMass ε₂ ε₃ k := by cases k <;> rfl
  have h := (eq_miuraCorrelator_iff ε₁ ε₃ ε₂ hε' c' fun i => !kind i).mp rfl
  have h1 : miuraHamiltonian I ε₁ ε₃ ε₂ (fun i => !kind i) = miuraHamiltonian I ε₁ ε₂ ε₃ kind := by
    simp only [miuraHamiltonian, hm, kindCalogero_not]
  have h2 (i : Fin n) : kindExponent ε₁ ε₃ ε₂ c' (!kind i) = kindExponent ε₁ ε₂ ε₃ c (kind i) := by
    rw [kindExponent, kindExponent, hm, hc]
  simp only [h1, h2] at h
  exact (eq_miuraCorrelator_iff ε₁ ε₂ ε₃ hε c kind).mpr h

/-! ### The composition of the levels -/

/-- **The correlators for the parameters `c₁` and `c₂` compose to the correlator for `c₁ + c₂`.** This is the coproduct
of `W_{1+∞}` with matrix coefficients. -/
theorem miuraCorrelator_add (c₁ c₂ : R) : miuraCorrelator (I := I) ε₁ ε₂ ε₃ hε (c₁ + c₂) kind =
    miuraCorrelator ε₁ ε₂ ε₃ hε c₁ kind *
      (miuraCorrelator ε₁ ε₂ ε₃ hε c₂ kind).map (tauVec fun i => kindExponent ε₁ ε₂ ε₃ c₁ (kind i)) := by
  refine ((eq_miuraCorrelator_iff ε₁ ε₂ ε₃ hε (c₁ + c₂) kind).mpr
    ⟨(isNormalizedMatrix_miuraCorrelator ε₁ ε₂ ε₃ hε c₁ kind).comp
      (isNormalizedMatrix_miuraCorrelator ε₁ ε₂ ε₃ hε c₂ kind) _, ?_⟩).symm
  have h := (commutesWith_miuraCorrelator (I := I) ε₁ ε₂ ε₃ hε c₁ kind).comp
    (commutesWith_miuraCorrelator ε₁ ε₂ ε₃ hε c₂ kind)
  have h1 : (fun i => kindExponent ε₁ ε₂ ε₃ c₁ (kind i)) + (fun i => kindExponent ε₁ ε₂ ε₃ c₂ (kind i)) =
      fun i => kindExponent ε₁ ε₂ ε₃ (c₁ + c₂) (kind i) := funext fun i => by
    simp only [Pi.add_apply, kindExponent]; ring
  rwa [h1] at h

/-- **At the level `0` the correlators are trivial.** -/
theorem miuraCorrelator_level_zero : miuraCorrelator (I := I) ε₁ ε₂ ε₃ hε 0 kind = 1 := by
  refine ((eq_miuraCorrelator_iff ε₁ ε₂ ε₃ hε 0 kind).mpr ⟨isNormalizedMatrix_one, ?_⟩).symm
  have h : (fun i => kindExponent ε₁ ε₂ ε₃ 0 (kind i)) = 0 := funext fun i => by simp [kindExponent]
  rw [h]
  exact matrixCommutesWith_one _

end MatW1Inf

end RectangularW
