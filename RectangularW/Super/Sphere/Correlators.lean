module

public import RectangularW.Super.Sphere.MiuraOperators
public import RectangularW.Super.Sphere.FirstKind
public import VertexAlgebraTools.Correlators.Rationality

import RectangularW.Super.VacuumWeights
import VertexAlgebraTools.DifferentialOperators.MatrixComposition
import Mathlib.Tactic.Ring

/-!
# The correlators of the two Miura operators for even and odd indices

This is the version of `RectangularW.Sphere.Correlators` for matrices whose indices can be even or odd. Let `K₁` be the
number of the even matrix indices and `K₂` the number of the odd ones, `K₁ + K₂ ≥ 2`, let `(K₁ - K₂)ε₁ + ε₂ + ε₃ = 0`,
and let `ε₂` and `ε₃` be units in a commutative `ℚ`-algebra. The algebra `W_{1+∞}` with matrix coefficients and the
parameters `ε₁, ε₃, c` contains two Miura operators

`M⁽ᵏ⁾(x) = ∑ₛ t⁽ᵏ⁾ₛ(x) (-e_k ∂)^{λ_k-s}`,

see `RectangularW.Super.Sphere.MiuraOperators`. For the first kind the mass `e_k` is `ε₃` and the exponent `λ_k` is
`ε₁c`. For the second kind they are `ε₂` and `ε₁ε₃c/ε₂`. For a sequence `k₀, …, k_{n-1}` of kinds let `eᵢ`, `λᵢ` and
`t⁽ⁱ⁾ₛ` be the mass, the exponent and the coefficients of the operator of the kind `kᵢ`. The correlators

`G(s)(a, b) = ∏_{i<j} (-1)^{(|aᵢ|+|bᵢ|)|bⱼ|} ⟨t⁽ⁿ⁻¹⁾_{s_{n-1}}(x_{n-1}) ⋯ t⁽⁰⁾_{s₀}(x₀)⟩`

with the sign for the order of the points (`elementSign`), where the field at the point `xᵢ` is the entry `(aᵢ, bᵢ)`,
are rational functions of the points. They are the coefficients of a matrix of pseudo-differential operators with rows
and columns in `Iⁿ`,

`∑ₛ G(s) ∏ᵢ (-eᵢ∂ᵢ)^{λᵢ-sᵢ} = A ∏ᵢ (-eᵢ∂ᵢ)^{λᵢ}`   (`A` is `miuraCorrelator`).

* `isNormalizedMatrix_miuraCorrelator`: `A = 1 + ∑_{s≠0} J(s) ∏ᵢ ∂ᵢ^(-sᵢ)`, where the matrix elements of `J(s)` are
  homogeneous polynomials of degree `|s|` in the inverse differences `1/(xᵢ - xⱼ)`.
* `commutesWith_miuraCorrelator`: **the correlator commutes with the spin Calogero Hamiltonian** (`miuraHamiltonian`)

  `H = ∑ᵢ eᵢ∂ᵢ² - ∑_{i≠j} (xᵢ - xⱼ)⁻² W_{ij}`,

  where `W_{ij} = ε₁²/eᵢ + ε₁P_{ij}` for two points of the same kind and `W_{ij} = -ε₁P_{ij}^t` for points of different
  kinds. Here `P_{ij}` is the graded exchange of the matrix indices at the two points, and `P_{ij}^t` is the contraction
  with signs (`superTwoKindPotential_kindCoupling`). Their squares are `P_{ij}² = 1` and
  `(P_{ij}^t)² = (K₁ - K₂)P_{ij}^t` (`superExchangeAt_mul_self`, `superContractionAt_mul_self`).
* `eq_miuraCorrelator_iff`: **it is the only normalized matrix with the exponents `λᵢ` that commutes with `H`.**
* `commutesWith_charge_miuraCorrelator`, `eq_miuraCorrelator_iff_charge`: the same two statements for the operators of
  first order `Q^{ab}`, `a ≠ b`, of `VertexAlgebraTools.DifferentialOperators.TwoKinds` instead of `H`.
* `charge_anticommutator`: if there are only one even index `a` and one odd index `b`, then
  `Q^{ab} Q^{ba} + Q^{ba} Q^{ab} = -ε₃H`.
* `miuraCorrelator_const_true`: if all operators are of the first kind, the correlator is the power `𝒟ₙ^λ` of
  `RectangularW.Super.Sphere.FirstKind`, a signed sum over permutations of correlators for ordinary matrices.
* `miuraCorrelator_exchange`: the exchange of `ε₂` and `ε₃` exchanges the two kinds and multiplies the matrix element
  `(a, b)` by the sign `∏ᵢ (-1)^{|aᵢ|+|bᵢ|}`, where `i` runs over the points with an operator of the first kind.
* `miuraCorrelator_add`: the correlators for the parameters `c₁` and `c₂` compose to the correlator for `c₁ + c₂`,
  without signs. At `c = 0` the correlator is the identity (`miuraCorrelator_level_zero`).
* `map_expand_miuraCorrelator`: the correlators are compatible with homomorphisms of the base rings.

`H` does not depend on `c`, and the exponents are linear in `c`. The statements on the exchange and on the composition
follow from the uniqueness.

*Proof.* As for even indices. The coefficients `t⁽ᵏ⁾ₛ^{ab}` have the weight `s` and the parity `|a| + |b|`, so the
correlators are homogeneous rational functions. The operators `M⁽ᵏ⁾` are Miura families for the same vectors `u₀^{ab}`
and `u₁^{ab}`, and the vacuum functional vanishes on the odd vectors, on the images of the zero modes of the `u₁^{ab}`
and on those of the creation modes of the `u₀^{ab}`. This gives the commutation with the operators of first order, and
these determine a normalized matrix and imply the equation with `H` (`RectangularW.Super.Calogero.KindFamilies`).

*Sources.* For even indices see `RectangularW.Sphere.Correlators`. For even and odd indices and particles of one kind
the Hamiltonian and the operators of first order are in C. Ahn and W. M. Koo, arXiv:hep-th/9505060, section 4, and in
G. Ju, S. Wang and K. Wu, arXiv:q-alg/9710005, (2.1), (2.9) and (3.8).
-/

@[expose] public section

noncomputable section

namespace RectangularW.Super

open VertexAlgebraTools VertexSuperAlgebra Calogero Ser
open PsiDS
open RectangularW.MatW1Inf (kindMass kindMass_add kindExponent kindExponent_true map_kindMass)

namespace MatW1Inf

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I]
variable (p : I → Parity) (ε₁ : R) (ε₂ ε₃ : Rˣ) (hε : sdim R p * ε₁ + ε₂ + ε₃ = 0) (c : R)

/-! ### The correlators -/

variable {n : ℕ} (kind : Fin n → Bool)

/-- **The correlator of the Miura operators** `M⁽ᵏⁱ⁾(xᵢ)`, `kᵢ = kind i`, for the parities `p` of the matrix indices:
the matrix of operators `A` such that the correlator is `A ∏ᵢ (-eᵢ∂ᵢ)^{λᵢ}`. The coefficients are the correlators of the
fields `t⁽ᵏ⁾ₛ^{ab}` as rational functions, with the sign for the order of the points (`elementSign`). -/
def miuraCorrelator : Matrix (Fin n → I) (Fin n → I) (MultivarPsiDO n R) :=
  familyOperator (fun i => kindMass ε₂ ε₃ (kind i)) fun s x y => elementSign p R x y •
    ratCor (vacExp p ε₁ (ε₃ : R) c) fun i => miuraField p ε₁ ε₂ ε₃ hε c (kind i) (s i) (x i) (y i)

/-- **The spin Calogero Hamiltonian** for particles of the kinds `kᵢ = kind i` and the parities `p` of the matrix
indices: `H = ∑ᵢ eᵢ∂ᵢ² - ∑_{i≠j} (xᵢ - xⱼ)⁻² W_{ij}` with `W_{ij} = ε₁²/eᵢ + ε₁P_{ij}` for the same kind and
`W_{ij} = -ε₁P_{ij}^t` for different kinds. Here `P_{ij}` is the graded exchange and `P_{ij}^t` the contraction with
signs. -/
def miuraHamiltonian : Matrix (Fin n → I) (Fin n → I) (MultivarPsiDO n R) :=
  superKindCalogero p (fun i => kindMass ε₂ ε₃ (kind i)) ε₁ kind

/-- **The two Miura operators have spin Calogero correlators**, for all parities of the matrix indices. The masses are
`ε₃` and `ε₂`, and the exponents are `ε₁c` and `ε₁ε₃c/ε₂`. -/
theorem hasSpinCalogeroCorrelators_miuraField : HasSpinCalogeroCorrelators p (vacExp p ε₁ (ε₃ : R) c) ε₁ (fun k => k)
    (kindMass ε₂ ε₃) (kindExponent ε₁ ε₂ ε₃ c) (miuraField p ε₁ ε₂ ε₃ hε c) :=
  hasSpinCalogeroCorrelators_of_isMatrixMiura (weightGrading_cftType p ε₁ (ε₃ : R) c)
    (fun _ hd _ hx => vacExp_eq_zero_of_mem_wt hd hx) vacExp_vac (miuraField_zero p ε₁ ε₂ ε₃ hε c)
    (miuraField_mem_wt p ε₁ ε₂ ε₃ hε c) (miuraField_homog p ε₁ ε₂ ε₃ hε c) vacExp_odd (gen_mem_wt 0) (gen_homog 0)
    (fun a b _ => gen_mem_wt 1 a b) (fun a b _ => gen_homog 1 a b) (isMatrixMiura_miuraField p ε₁ ε₂ ε₃ hε c)
    (fun _ _ h => by rw [h]) fun _ _ h => kindMass_add ε₁ ε₂ ε₃ hε h

/-- The rational functions in the definition of `miuraCorrelator` have the correlators of the fields as expansions. -/
private theorem expand_ratCor_miuraField (s : Fin n → ℕ) (x y : Fin n → I) :
    expand R n (elementSign p R x y • ratCor (vacExp p ε₁ (ε₃ : R) c) fun i =>
      miuraField p ε₁ ε₂ ε₃ hε c (kind i) (s i) (x i) (y i)) =
        famCor p (vacExp p ε₁ (ε₃ : R) c) (fun i => miuraField p ε₁ ε₂ ε₃ hε c (kind i)) s x y := by
  obtain ⟨f, -, hf⟩ := exists_rational_cor_of_homogeneous (weightGrading_cftType p ε₁ (ε₃ : R) c)
    (fun _ hd _ hx => vacExp_eq_zero_of_mem_wt hd hx)
    (fun i => miuraField_homog p ε₁ ε₂ ε₃ hε c (kind i) (s i) (x i) (y i))
    fun i => miuraField_mem_wt p ε₁ ε₂ ε₃ hε c (kind i) (s i) (x i) (y i)
  rw [expand_smul, expand_ratCor ⟨f, hf⟩, famCor]

/-- The correlator `miuraCorrelator` is normalized and commutes with the Hamiltonian. -/
private theorem miuraCorrelator_spec : IsNormalizedMatrix (miuraCorrelator p ε₁ ε₂ ε₃ hε c kind) ∧
    MatrixCommutesWith (miuraHamiltonian p ε₁ ε₂ ε₃ kind) (fun i => kindExponent ε₁ ε₂ ε₃ c (kind i))
      (miuraCorrelator p ε₁ ε₂ ε₃ hε c kind) := by
  obtain ⟨F, h1, h2⟩ := hasSpinCalogeroCorrelators_miuraField p ε₁ ε₂ ε₃ hε c n kind
  have h3 : miuraCorrelator p ε₁ ε₂ ε₃ hε c kind = familyOperator (fun i => kindMass ε₂ ε₃ (kind i)) F :=
    congrArg _ (funext fun s => Matrix.ext fun x y =>
      expand_injective ((expand_ratCor_miuraField p ε₁ ε₂ ε₃ hε c kind s x y).trans (h1 s x y).symm))
  rw [h3]
  exact h2

/-- **The correlator is a normalized matrix of operators.** -/
theorem isNormalizedMatrix_miuraCorrelator : IsNormalizedMatrix (miuraCorrelator p ε₁ ε₂ ε₃ hε c kind) :=
  (miuraCorrelator_spec p ε₁ ε₂ ε₃ hε c kind).1

/-- **The correlators of the two Miura operators commute with the spin Calogero Hamiltonian**, for every sequence of
kinds and all parities of the matrix indices. -/
theorem commutesWith_miuraCorrelator : MatrixCommutesWith (miuraHamiltonian p ε₁ ε₂ ε₃ kind)
    (fun i => kindExponent ε₁ ε₂ ε₃ c (kind i)) (miuraCorrelator p ε₁ ε₂ ε₃ hε c kind) :=
  (miuraCorrelator_spec p ε₁ ε₂ ε₃ hε c kind).2

/-- **The spin Calogero Hamiltonian determines the correlators.** The correlator of the Miura operators of the kinds
`k₀, …, k_{n-1}` is the only normalized matrix with the exponents `λ_{k₀}, …, λ_{k_{n-1}}` that commutes with the
Hamiltonian. -/
theorem eq_miuraCorrelator_iff {A : Matrix (Fin n → I) (Fin n → I) (MultivarPsiDO n R)} :
    A = miuraCorrelator p ε₁ ε₂ ε₃ hε c kind ↔ IsNormalizedMatrix A ∧
      MatrixCommutesWith (miuraHamiltonian p ε₁ ε₂ ε₃ kind) (fun i => kindExponent ε₁ ε₂ ε₃ c (kind i)) A := by
  refine ⟨?_, fun h => ?_⟩
  · rintro rfl
    exact miuraCorrelator_spec p ε₁ ε₂ ε₃ hε c kind
  · exact eq_of_superTwoKindCalogero (fun i => (kindMass ε₂ ε₃ (kind i)).isUnit) h.1
      (isNormalizedMatrix_miuraCorrelator p ε₁ ε₂ ε₃ hε c kind) h.2 (commutesWith_miuraCorrelator p ε₁ ε₂ ε₃ hε c kind)

/-! ### The coefficients -/

/-- **The coefficients are the correlators** of the fields `t⁽ᵏ⁾ₛ^{ab}` with the sign for the order of the points,
divided by the numbers `(-e_k)ˢ`, because the operator `A` contains powers of `∂ᵢ` and not of `-eᵢ∂ᵢ`. The correlators
are expanded in the region `|x₀| < |x₁| < ⋯`. -/
theorem expand_miuraCorrelator (s : Fin n → ℕ) (x y : Fin n → I) :
    expand R n (coeffFam (miuraCorrelator p ε₁ ε₂ ε₃ hε c kind x y) s) = const R n (elementSign p R x y) *
      cor (vacExp p ε₁ (ε₃ : R) c) (fun i => (((-kindMass ε₂ ε₃ (kind i))⁻¹ : Rˣ) : R) ^ s i •
        miuraField p ε₁ ε₂ ε₃ hε c (kind i) (s i) (x i) (y i)) (vac (𝕜 := R)) := by
  rw [cor_smul_all, mul_left_comm]
  change expand R n (coeffFam (ofFam fun s => invPow (fun i => -kindMass ε₂ ε₃ (kind i)) s • _) s) = _
  rw [coeffFam_ofFam, expand_smul, expand_ratCor_miuraField]
  rfl

variable {p} in
/-- **The correlators are compatible with every homomorphism `f` of the base rings** that maps the parameters to the
parameters. The statement compares the expansions of the coefficients in the region `|x₀| < |x₁| < ⋯`. -/
theorem map_expand_miuraCorrelator {R' : Type*} [CommRing R'] [Algebra ℚ R'] {ε₁ c : R} {ε₂ ε₃ : Rˣ} {ε₁' c' : R'}
    {ε₂' ε₃' : R'ˣ} (f : R →+* R') (h₁ : f ε₁ = ε₁') (h₂ : f ε₂ = ε₂') (h₃ : f ε₃ = ε₃') (hc : f c = c')
    (hε : sdim R p * ε₁ + ε₂ + ε₃ = 0) (hε' : sdim R' p * ε₁' + ε₂' + ε₃' = 0) (a b : Fin n → I) (s : Fin n → ℕ) :
    Ser.map f n (expand R n (coeffFam (miuraCorrelator p ε₁ ε₂ ε₃ hε c kind a b) s)) =
      expand R' n (coeffFam (miuraCorrelator p ε₁' ε₂' ε₃' hε' c' kind a b) s) := by
  have hu (k : Bool) : f ((-kindMass ε₂ ε₃ k)⁻¹ : Rˣ) = ((-kindMass ε₂' ε₃' k)⁻¹ : R'ˣ) :=
    map_inv_unit f ((map_neg f _).trans (congrArg _ (map_kindMass f h₂ h₃ k)))
  have hφ := map_isVertexHom (p := p) f h₁ h₃ hc
  have h := map_cor hφ (ε := vacExp p _ _ _) (ε' := vacExp p _ _ _) (fun _ => rfl) (fun i =>
    (((-kindMass ε₂ ε₃ (kind i))⁻¹ : Rˣ) : R) ^ s i • miuraField p ε₁ ε₂ ε₃ hε c (kind i) (s i) (a i) (b i))
      (vac (𝕜 := R))
  simp only [hφ.map_vac, map_smulₛₗ, map_pow, hu, map_miuraField f h₁ h₂ h₃ hc hε hε'] at h
  rw [expand_miuraCorrelator, expand_miuraCorrelator, map_mul, Ser.map_const, map_orderSign]
  exact congrArg _ h

/-! ### The operators of first order -/

/-- **The correlators commute with the operators of first order** `superTwoKindCharge`, for `a ≠ b`. -/
theorem commutesWith_charge_miuraCorrelator {a b : I} (hab : a ≠ b) :
    MatrixCommutesWith (superTwoKindCharge p (fun i => (kindMass ε₂ ε₃ (kind i) : R)) ε₁ kind a b)
      (fun i => kindExponent ε₁ ε₂ ε₃ c (kind i)) (miuraCorrelator p ε₁ ε₂ ε₃ hε c kind) :=
  commutesWith_twoKindCharge (fun i => isMatrixMiura_miuraField p ε₁ ε₂ ε₃ hε c (kind i)) vacExp_odd (gen_homog 0)
    (fun a b _ => gen_homog 1 a b) (vacExp_gen 0) (fun a b _ => vacExp_zero_mode 1 a b)
      (expand_ratCor_miuraField p ε₁ ε₂ ε₃ hε c kind) hab

/-- **The operators of first order determine the correlators**, for all parities of the matrix indices. -/
theorem eq_miuraCorrelator_iff_charge {A : Matrix (Fin n → I) (Fin n → I) (MultivarPsiDO n R)} :
    A = miuraCorrelator p ε₁ ε₂ ε₃ hε c kind ↔ IsNormalizedMatrix A ∧ ∀ a b : I, a ≠ b →
      MatrixCommutesWith (superTwoKindCharge p (fun i => (kindMass ε₂ ε₃ (kind i) : R)) ε₁ kind a b)
        (fun i => kindExponent ε₁ ε₂ ε₃ c (kind i)) A := by
  refine ⟨?_, fun h => ?_⟩
  · rintro rfl
    exact ⟨isNormalizedMatrix_miuraCorrelator p ε₁ ε₂ ε₃ hε c kind, fun _ _ hab =>
      commutesWith_charge_miuraCorrelator p ε₁ ε₂ ε₃ hε c kind hab⟩
  · exact eq_of_superTwoKindCharge (fun i => (kindMass ε₂ ε₃ (kind i)).isUnit) h.1
      (isNormalizedMatrix_miuraCorrelator p ε₁ ε₂ ε₃ hε c kind) h.2 fun _ _ hab =>
        commutesWith_charge_miuraCorrelator p ε₁ ε₂ ε₃ hε c kind hab

omit [Nontrivial I] in
include hε in
/-- **The Hamiltonian for one even and one odd index** `a` and `b`, for particles of both kinds in any mixture, is up to
a factor the anticommutator of the two operators of first order: `Q^{ab} Q^{ba} + Q^{ba} Q^{ab} = -ε₃H`. In this case
`ε₂ = -ε₃`. -/
theorem charge_anticommutator {a b : I} (ha : p a = .even) (hb : p b = .odd) (hI : ∀ c, c = a ∨ c = b) :
    let Q := superTwoKindCharge p (fun i => (kindMass ε₂ ε₃ (kind i) : R)) ε₁ kind
    Q a b * Q b a + Q b a * Q a b = -(ε₃ : R) • miuraHamiltonian p ε₁ ε₂ ε₃ kind := by
  have hab : a ≠ b := by rintro rfl; cases ha.symm.trans hb
  have h : sdim R p = 0 := by
    rw [sdim, show (Finset.univ : Finset I) = {a, b} by ext c; simpa using hI c, Finset.sum_pair hab, ha, hb]
    simp [sgn, Parity.koszulSign]
  have h0 : (ε₂ : R) = -ε₃ := by linear_combination hε - ε₁ * h
  exact superTwoKindCharge_anticommutator
    (isTwoKinds_kindCoupling (fun _ _ h => by rw [h]) fun _ _ h => kindMass_add ε₁ ε₂ ε₃ hε h)
    (fun i => by cases kind i <;> simp [kindMass, h0]) ha hb hI

/-! ### Operators of the first kind only -/

/-- **The correlator of operators of the first kind** is the power `𝒟ₙ^λ`, `λ = ε₁c`, for even and odd indices
(`spherePow`), a signed sum over permutations of correlators for ordinary matrices. -/
theorem miuraCorrelator_const_true :
    miuraCorrelator p ε₁ ε₂ ε₃ hε c (fun _ : Fin n => true) = spherePow p ε₁ ε₃ (ε₁ * c) := by
  have h := commutesWith_miuraCorrelator p ε₁ ε₂ ε₃ hε c fun _ : Fin n => true
  simp only [kindExponent_true] at h
  exact eq_spherePow_iff.mpr ⟨isNormalizedMatrix_miuraCorrelator p ε₁ ε₂ ε₃ hε c _, h⟩

/-! ### The exchange of the parameters `ε₂` and `ε₃` -/

/-- **The exchange of `ε₂` and `ε₃` exchanges the two kinds** of Miura operators and conjugates the correlators with the
diagonal matrix of the signs `∏ᵢ (-1)^{|xᵢ|}`, where `i` runs over the points with `kind i = true` (`kindSignMatrix`).
So it multiplies the matrix element `(x, y)` by the sign `∏ᵢ (-1)^{|xᵢ| + |yᵢ|}`. -/
theorem miuraCorrelator_exchange {c' : R} (hc : (ε₂ : R) * c' = ε₃ * c) (hε' : sdim R p * ε₁ + ε₃ + ε₂ = 0) :
    miuraCorrelator p ε₁ ε₃ ε₂ hε' c' (fun i => !kind i) =
      kindSignMatrix p _ kind * miuraCorrelator p ε₁ ε₂ ε₃ hε c kind * kindSignMatrix p _ kind := by
  have hm (k : Bool) : kindMass ε₃ ε₂ (!k) = kindMass ε₂ ε₃ k := by cases k <;> rfl
  have h := (commutesWith_miuraCorrelator p ε₁ ε₂ ε₃ hε c kind).kindSignMatrix_conj p kind
  have h1 : miuraHamiltonian p ε₁ ε₃ ε₂ (fun i => !kind i) =
      kindSignMatrix p _ kind * miuraHamiltonian p ε₁ ε₂ ε₃ kind * kindSignMatrix p _ kind := by
    simp only [miuraHamiltonian, hm, superKindCalogero_not]
  have h2 (i : Fin n) : kindExponent ε₁ ε₃ ε₂ c' (!kind i) = kindExponent ε₁ ε₂ ε₃ c (kind i) := by
    rw [kindExponent, kindExponent, hm, hc]
  refine ((eq_miuraCorrelator_iff p ε₁ ε₃ ε₂ hε' c' fun i => !kind i).mpr
    ⟨(isNormalizedMatrix_miuraCorrelator p ε₁ ε₂ ε₃ hε c kind).kindSignMatrix_conj p kind, ?_⟩).symm
  simpa only [h1, h2] using h

/-! ### The composition of the levels -/

/-- **The correlators for the parameters `c₁` and `c₂` compose to the correlator for `c₁ + c₂`.** This is the coproduct
of `W_{1+∞}` with matrix coefficients. The composition of the matrices contains no signs. -/
theorem miuraCorrelator_add (c₁ c₂ : R) : miuraCorrelator p ε₁ ε₂ ε₃ hε (c₁ + c₂) kind =
    miuraCorrelator p ε₁ ε₂ ε₃ hε c₁ kind *
      (miuraCorrelator p ε₁ ε₂ ε₃ hε c₂ kind).map (tauVec fun i => kindExponent ε₁ ε₂ ε₃ c₁ (kind i)) := by
  refine ((eq_miuraCorrelator_iff p ε₁ ε₂ ε₃ hε (c₁ + c₂) kind).mpr
    ⟨(isNormalizedMatrix_miuraCorrelator p ε₁ ε₂ ε₃ hε c₁ kind).comp
      (isNormalizedMatrix_miuraCorrelator p ε₁ ε₂ ε₃ hε c₂ kind) _, ?_⟩).symm
  have h := (commutesWith_miuraCorrelator p ε₁ ε₂ ε₃ hε c₁ kind).comp
    (commutesWith_miuraCorrelator p ε₁ ε₂ ε₃ hε c₂ kind)
  have h1 : (fun i => kindExponent ε₁ ε₂ ε₃ c₁ (kind i)) + (fun i => kindExponent ε₁ ε₂ ε₃ c₂ (kind i)) =
      fun i => kindExponent ε₁ ε₂ ε₃ (c₁ + c₂) (kind i) := funext fun i => by
    simp only [Pi.add_apply, kindExponent]; ring
  rwa [h1] at h

/-- **At the level `0` the correlators are trivial.** -/
theorem miuraCorrelator_level_zero : miuraCorrelator p ε₁ ε₂ ε₃ hε 0 kind = 1 := by
  refine ((eq_miuraCorrelator_iff p ε₁ ε₂ ε₃ hε 0 kind).mpr ⟨isNormalizedMatrix_one, ?_⟩).symm
  have h : (fun i => kindExponent ε₁ ε₂ ε₃ 0 (kind i)) = 0 := funext fun i => by simp [kindExponent]
  rw [h]
  exact matrixCommutesWith_one _

end MatW1Inf

end RectangularW.Super
