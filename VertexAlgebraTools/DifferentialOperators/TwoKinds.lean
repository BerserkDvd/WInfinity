module

public import VertexAlgebraTools.DifferentialOperators.FirstOrderUniqueness

import VertexAlgebraTools.DifferentialOperators.CalogeroUniqueness
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# The spin Calogero Hamiltonian for particles of two kinds, and first-order operators

Consider `n` particles on a line with the coordinates `x₀, …, x_{n-1}`. The spin of a particle is the fundamental
representation of `𝔤𝔩(I)` (`s i = true`) or its dual (`s i = false`), with the matrices `e_ab^{(i)}` (`spinUnit`), and
the masses are `mᵢ`. For numbers `ε` and `w_{ij}` let

* `Q^{ab} = ∑ᵢ mᵢ e_ab^{(i)} ∂ᵢ + ε ∑_{i≠j} (xᵢ - xⱼ)⁻¹ ∑_c e_ac^{(i)} e_cb^{(j)}` (`twoKindCharge`),
* `H = ∑ᵢ mᵢ ∂ᵢ² - ∑_{i≠j} (xᵢ - xⱼ)⁻² (w_{ij} + ε ω_{ij})` (`twoKindCalogero`), where
  `ω_{ij} = ∑_{a,b} e_ab^{(i)} e_ba^{(j)}`.

Let `K` be the number of elements of `I`. Suppose that particles of the same kind have the same mass, with
`mᵢ w_{ij} = ε²`, and that `mᵢ + mⱼ + Kε = 0` and `w_{ij} = 0` for particles of different kinds (`IsTwoKinds`). Then `H`
commutes with `Q^{ab}` for `a ≠ b` (`commute_twoKindCalogero_twoKindCharge`).

**Theorem** (`MatrixCommutesWith.twoKindCalogero`). Let `I` have at least two elements, and let the masses be units. If
a normalized matrix of operators `A ∂^λ` commutes with `Q^{ab}` for all `a ≠ b`, then it commutes with `H`.

**Theorem** (`eq_of_twoKindCharge`). If `I` has at least two elements and the masses are units, there is at most one
normalized matrix `A` such that `A ∂^λ` commutes with `Q^{ab}` for all `a ≠ b`.

**Even and odd indices.** Let the indices `a` have the parities `|a| = p a`, and take the spins of the Lie superalgebra
`𝔤𝔩(I)` (`superSpinUnit`) and `ω_{ij} = ∑_{a,b} (-1)^{|a|} e_ab^{(i)} e_ba^{(j)}`. With these operators
(`superTwoKindCharge`, `superTwoKindCalogero`), and with the superdimension `∑ₐ (-1)^{|a|}` in the place of `K`, all
statements hold for all parities (`commute_superTwoKindCalogero_superTwoKindCharge`,
`MatrixCommutesWith.superTwoKindCalogero`, `eq_of_superTwoKindCharge`). The statements above are the case of even
indices.

* For particles of the same kind `ω_{ij}` is the graded exchange of the two spins, and for particles of different kinds
  it is minus a contraction (`superTwoKindPotential_kindCoupling`).
* If all fundamental spins are replaced by dual ones and vice versa, `H` is conjugated with a diagonal matrix of signs
  (`superTwoKindCalogero_not`). For even indices `H` does not change (`twoKindCalogero_not`). The conjugation of a
  normalized matrix that commutes with `H` is normalized and commutes with the conjugation of `H`
  (`IsNormalizedMatrix.kindSignMatrix_conj`, `MatrixCommutesWith.kindSignMatrix_conj`).
* If there are only one even index `a` and one odd index `b`, the masses of the two kinds are `μ` and `-μ`, and
  `Q^{ab} Q^{ba} + Q^{ba} Q^{ab} = -μH` (`superTwoKindCharge_anticommutator`).

*Proof of the theorems.* Let `U` be the commutator of `H` with `A ∂^λ`, or the difference of two such matrices. In both
cases `U` commutes with all `Q^{ab}`, `a ≠ b`, and its coefficients are homogeneous polynomials of positive degree in
the inverse differences. If two different indices have the same parity, it follows that `U = 0`
(`eq_zero_of_superFirstOrder`). Otherwise there are only one even index `a` and one odd index `b`. Then use that a
matrix which commutes with `Q^{ab}` and with `Q^{ba}` commutes with `Q^{ab} Q^{ba} + Q^{ba} Q^{ab}`. For the first
theorem this is `-μH`. For the second one it is, for all masses, a differential operator of second order without terms
of first order, and at most one normalized matrix commutes with such an operator (`eq_of_matrixCommutesWith`).

*Sources.* For particles of one kind the Hamiltonian with exchange of the spins is in J. A. Minahan and A. P.
Polychronakos, arXiv:hep-th/9206046v1, (11), and, with a trigonometric potential, in Z. N. C. Ha and F. D. M. Haldane,
arXiv:cond-mat/9204017v1, (2.1). The operators `Q^{ab}` are the operators `J₁^{ab}` of D. Bernard, K. Hikami and M.
Wadati, arXiv:hep-th/9412194v1, (5), which commute with the Hamiltonian by (10) there. They are the rational limit of
operators of D. Bernard, M. Gaudin, F. D. M. Haldane and V. Pasquier, arXiv:hep-th/9301084, (2.6). See also K. Hikami
and M. Wadati, J. Phys. Soc. Jpn. 62 (1993) 4203. Hamiltonians for two types of particles with spin, at the couplings
`1/k`, are in M. Feigin, M. Vasilev and M. Vrabec, arXiv:2509.14099v2, (3.12). For all masses with `μ + ν + Kε = 0` the
operators `H` and `Q^{ab}` can be obtained from the coproduct in Proposition 5.0.2 of D. Gaiotto, M. Rapčák and Y. Zhou,
arXiv:2309.16929v3, and the representations (2.23) and (2.33) there.

For even and odd indices and particles of one kind `H` and `Q^{ab}` are in section 4 of C. Ahn and W. M. Koo,
arXiv:hep-th/9505060; see also G. Ju, S. Wang and K. Wu, arXiv:q-alg/9710005, (2.1), (2.9) and (3.8). Ahn and Koo write
`H` as a sum of anticommutators, if there are as many even as odd indices, and they
explain that for one even and one odd index it is the Hamiltonian of D. Z. Freedman and P. F. Mende, Nucl. Phys. B 344
(1990) 317, without the harmonic potential, where `Q^{ab}` and `Q^{ba}` are the supercharges. A classical Hamiltonian
for particles of two kinds, with the masses `1` and `-1` and with spins of `SU(p|q)`, is in section 3.1 of T. Okazaki
and D. J. Smith, arXiv:1712.01370v3.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open Calogero
open PsiDS

variable {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

variable (R n) in
/-- The derivatives `∂ᵢ` and the functions `1/(xᵢ - xⱼ)`, as pseudo-differential operators, have the relations of
`IsInverseDifferences`. -/
theorem isInverseDifferences_psi :
    IsInverseDifferences (A := MultivarPsiDO n R) (fun i => xi i) fun i j => ofCoeff (ConfigRing.invDiff0 i j) where
  self i := by rw [ConfigRing.invDiff0_self, ofCoeff_zero]
  swap i j := by rw [ConfigRing.invDiff0_swap]; exact map_neg ofCoeffAlgHom _
  comm i j k l := by rw [commute_iff_eq, ← ofCoeff_mul, ← ofCoeff_mul, mul_comm]
  cyclic {i j k} hij hjk hki := by
    have h := ConfigRing.invDiff0_arnold_common (𝕜 := R) hij hjk hki
    rw [ConfigRing.invDiff0_swap k i, ConfigRing.invDiff0_swap i j, ConfigRing.invDiff0_swap j k] at h
    rw [← ofCoeff_mul, ← ofCoeff_mul, ← ofCoeff_mul, ← ofCoeff_add, ← ofCoeff_add, ← ofCoeff_zero]
    exact congrArg ofCoeff (by linear_combination -h)
  deriv_comm i j := by
    rw [commute_iff_eq, xi, xi, xiPow_mul_xiPow, xiPow_mul_xiPow, add_comm]
  deriv i j := by
    have h : (xi i * ofCoeff (ConfigRing.invDiff0 i j) : MultivarPsiDO n R) = ofCoeff (ConfigRing.invDiff0 i j) * xi i +
        ofCoeff (ConfigRing.pderiv i (ConfigRing.invDiff0 i j)) := xi_mul_ofCoeff i _
    rw [h, ConfigRing.pderiv_invDiff0, ite_eq_left rfl, sub_eq_add_neg, pow_two, pow_two, ← ofCoeff_mul]
    exact congrArg (_ + ·) (map_neg ofCoeffAlgHom _)
  deriv_of_ne {i j k} hj hk := by
    have h : (xi i * ofCoeff (ConfigRing.invDiff0 j k) : MultivarPsiDO n R) = ofCoeff (ConfigRing.invDiff0 j k) * xi i +
        ofCoeff (ConfigRing.pderiv i (ConfigRing.invDiff0 j k)) := xi_mul_ofCoeff i _
    rw [commute_iff_eq, h, ConfigRing.pderiv_invDiff0, ite_eq_right hj, ite_eq_right hk, ofCoeff_zero, add_zero]

/-! ### The operators -/

/-- The potential of `Q^{ab}`: the matrix of functions `ε ∑_{i≠j} (xᵢ - xⱼ)⁻¹ ∑_c e_ac^{(i)} e_cb^{(j)}`. -/
def chargePotential (ε : R) (s : Fin n → Bool) (a b : I) : Matrix (Fin n → I) (Fin n → I) (ConfigRing n R) :=
  ε • ∑ i, ∑ j, Matrix.scalar (Fin n → I) (ConfigRing.invDiff0 i j) * spinPairProd (spinUnit (ConfigRing n R) s) a b i j

/-- The potential of `H`: the matrix of functions `∑_{i≠j} (xᵢ - xⱼ)⁻² (w_{ij} + ε ω_{ij})`. -/
def twoKindPotential (ε : R) (w : Fin n → Fin n → R) (s : Fin n → Bool) :
    Matrix (Fin n → I) (Fin n → I) (ConfigRing n R) :=
  ∑ i, ∑ j, Matrix.scalar (Fin n → I) (ConfigRing.invDiff0 i j) ^ 2 *
    (w i j • 1 + ε • casimir (spinUnit (ConfigRing n R) s) i j)

/-- **The first-order operator** `Q^{ab} = ∑ᵢ mᵢ e_ab^{(i)} ∂ᵢ + ε ∑_{i≠j} (xᵢ - xⱼ)⁻¹ ∑_c e_ac^{(i)} e_cb^{(j)}` for
particles of two kinds. -/
def twoKindCharge (m : Fin n → R) (ε : R) (s : Fin n → Bool) (a b : I) :
    Matrix (Fin n → I) (Fin n → I) (MultivarPsiDO n R) :=
  spinFirstOrder m s (chargePotential ε s a b) a b

/-- **The spin Calogero Hamiltonian** `H = ∑ᵢ mᵢ ∂ᵢ² - ∑_{i≠j} (xᵢ - xⱼ)⁻² (w_{ij} + ε ω_{ij})` for particles of two
kinds, where `ω_{ij} = ∑_{a,b} e_ab^{(i)} e_ba^{(j)}`. -/
def twoKindCalogero (m : Fin n → R) (ε : R) (w : Fin n → Fin n → R) (s : Fin n → Bool) :
    Matrix (Fin n → I) (Fin n → I) (MultivarPsiDO n R) :=
  matrixSecondOrder m (twoKindPotential ε w s)

/-- **The couplings for given masses**: the number `ε²/mᵢ` for two particles of the same kind, and zero for particles of
different kinds. -/
def kindCoupling (m : Fin n → Rˣ) (ε : R) (s : Fin n → Bool) (i j : Fin n) : R :=
  if s i = s j then ((m i)⁻¹ : Rˣ) * ε ^ 2 else 0

omit [Algebra ℚ R] in
/-- If the masses satisfy the conditions of `IsTwoKinds`, the couplings `kindCoupling` do as well. -/
theorem isTwoKinds_kindCoupling {K : R} {m : Fin n → Rˣ} {ε : R} {s : Fin n → Bool} (h : ∀ i j, s i = s j → m i = m j)
    (h' : ∀ i j, s i ≠ s j → (m i : R) + m j + K * ε = 0) :
    IsTwoKinds K s (fun i => (m i : R)) ε (kindCoupling m ε s) where
  mass_eq i j hs := by rw [h i j hs]
  coupling i j hs := by rw [kindCoupling, ite_eq_left hs, Units.mul_inv_cancel_left]
  mass_add := h'
  coupling_of_ne _ _ hs := ite_eq_right hs

/-- **The spin Calogero Hamiltonian for given masses** `mᵢ`: the operator `twoKindCalogero` with the couplings
`kindCoupling`. So the potential of two particles is `(xᵢ - xⱼ)⁻² (ε²/mᵢ + εω_{ij})` for the same kind and
`ε(xᵢ - xⱼ)⁻² ω_{ij}` for different kinds. -/
def kindCalogero (m : Fin n → Rˣ) (ε : R) (s : Fin n → Bool) : Matrix (Fin n → I) (Fin n → I) (MultivarPsiDO n R) :=
  twoKindCalogero (fun i => (m i : R)) ε (kindCoupling m ε s) s

/-! ### The operators for even and odd indices -/

variable (p : I → Parity)

/-- The potential of `Q^{ab}` for even and odd indices with the parities `p`: the matrix of functions
`ε ∑_{i≠j} (xᵢ - xⱼ)⁻¹ ∑_c e_ac^{(i)} e_cb^{(j)}`. -/
def superChargePotential (ε : R) (s : Fin n → Bool) (a b : I) : Matrix (Fin n → I) (Fin n → I) (ConfigRing n R) :=
  ε • ∑ i, ∑ j, Matrix.scalar (Fin n → I) (ConfigRing.invDiff0 i j) *
    spinPairProd (superSpinUnit (ConfigRing n R) p s) a b i j

/-- The potential of `H` for even and odd indices with the parities `p`: the matrix of functions
`∑_{i≠j} (xᵢ - xⱼ)⁻² (w_{ij} + ε ω_{ij})`. -/
def superTwoKindPotential (ε : R) (w : Fin n → Fin n → R) (s : Fin n → Bool) :
    Matrix (Fin n → I) (Fin n → I) (ConfigRing n R) :=
  ∑ i, ∑ j, Matrix.scalar (Fin n → I) (ConfigRing.invDiff0 i j) ^ 2 *
    (w i j • 1 + ε • superCasimir p (superSpinUnit (ConfigRing n R) p s) i j)

/-- **The first-order operator** `Q^{ab} = ∑ᵢ mᵢ e_ab^{(i)} ∂ᵢ + ε ∑_{i≠j} (xᵢ - xⱼ)⁻¹ ∑_c e_ac^{(i)} e_cb^{(j)}` for
particles of two kinds, for even and odd indices with the parities `p`. -/
def superTwoKindCharge (m : Fin n → R) (ε : R) (s : Fin n → Bool) (a b : I) :
    Matrix (Fin n → I) (Fin n → I) (MultivarPsiDO n R) :=
  superSpinFirstOrder p m s (superChargePotential p ε s a b) a b

/-- **The spin Calogero Hamiltonian** `H = ∑ᵢ mᵢ ∂ᵢ² - ∑_{i≠j} (xᵢ - xⱼ)⁻² (w_{ij} + ε ω_{ij})` for particles of two
kinds, for even and odd indices with the parities `p`. Here `ω_{ij} = ∑_{a,b} (-1)^{|a|} e_ab^{(i)} e_ba^{(j)}`. -/
def superTwoKindCalogero (m : Fin n → R) (ε : R) (w : Fin n → Fin n → R) (s : Fin n → Bool) :
    Matrix (Fin n → I) (Fin n → I) (MultivarPsiDO n R) :=
  matrixSecondOrder m (superTwoKindPotential p ε w s)

/-- **The spin Calogero Hamiltonian for given masses** `mᵢ`, for even and odd indices with the parities `p`: the
operator `superTwoKindCalogero` with the couplings `kindCoupling`. -/
def superKindCalogero (m : Fin n → Rˣ) (ε : R) (s : Fin n → Bool) :
    Matrix (Fin n → I) (Fin n → I) (MultivarPsiDO n R) :=
  superTwoKindCalogero p (fun i => (m i : R)) ε (kindCoupling m ε s) s

omit [Algebra ℚ R] in
/-- If all indices are even, `superChargePotential` is `chargePotential`. -/
theorem superChargePotential_even (ε : R) (s : Fin n → Bool) (a b : I) :
    superChargePotential (fun _ => .even) ε s a b = chargePotential ε s a b := by
  simp only [superChargePotential, chargePotential, spinPairProd, superSpinUnit_even]

omit [Algebra ℚ R] in
/-- If all indices are even, `superTwoKindPotential` is `twoKindPotential`. -/
theorem superTwoKindPotential_even (ε : R) (w : Fin n → Fin n → R) (s : Fin n → Bool) :
    superTwoKindPotential (I := I) (fun _ => .even) ε w s = twoKindPotential ε w s := by
  simp only [superTwoKindPotential, twoKindPotential, superCasimir_even, casimir, superSpinUnit_even]

/-- If all indices are even, `superTwoKindCharge` is `twoKindCharge`. -/
theorem superTwoKindCharge_even (m : Fin n → R) (ε : R) (s : Fin n → Bool) (a b : I) :
    superTwoKindCharge (fun _ => .even) m ε s a b = twoKindCharge m ε s a b := by
  rw [superTwoKindCharge, superChargePotential_even, superSpinFirstOrder_even, twoKindCharge]

/-- If all indices are even, `superTwoKindCalogero` is `twoKindCalogero`. -/
theorem superTwoKindCalogero_even (m : Fin n → R) (ε : R) (w : Fin n → Fin n → R) (s : Fin n → Bool) :
    superTwoKindCalogero (I := I) (fun _ => .even) m ε w s = twoKindCalogero m ε w s := by
  rw [superTwoKindCalogero, superTwoKindPotential_even, twoKindCalogero]

/-- If all indices are even, `superKindCalogero` is `kindCalogero`. -/
theorem superKindCalogero_even (m : Fin n → Rˣ) (ε : R) (s : Fin n → Bool) :
    superKindCalogero (I := I) (fun _ => .even) m ε s = kindCalogero m ε s :=
  superTwoKindCalogero_even _ _ _ _

/-! ### The form of the potential -/

omit [Algebra ℚ R] in
/-- **The potential for given masses**, explicitly, for even and odd indices: `ε²/mᵢ + εP_{ij}` for two particles of the
same kind, with the graded exchange `P_{ij}`, and `-εP_{ij}^t` for particles of different kinds, with the contraction
`P_{ij}^t` (`superContractionAt`), times `(xᵢ - xⱼ)⁻²`. -/
theorem superTwoKindPotential_kindCoupling (m : Fin n → Rˣ) (ε : R) (s : Fin n → Bool) :
    superTwoKindPotential p ε (kindCoupling m ε s) s =
      ∑ i, ∑ j, (ConfigRing.invDiff0 i j ^ 2 : ConfigRing n R) •
        if s i = s j then (((m i)⁻¹ : Rˣ) * ε ^ 2) • 1 + ε • superExchangeAt (ConfigRing n R) p i j else
          -(ε • superContractionAt (ConfigRing n R) p (s i) i j) := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← map_pow, Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul]
  by_cases hij : i = j
  · subst hij; rw [ConfigRing.invDiff0_self, zero_pow two_ne_zero, zero_smul, zero_smul]
  · by_cases hs : s i = s j
    · rw [ite_eq_left hs, superCasimir_superSpinUnit_same p hij hs, kindCoupling, ite_eq_left hs]
    · rw [ite_eq_right hs, superCasimir_superSpinUnit_of_ne p hs, kindCoupling, ite_eq_right hs, zero_smul, zero_add,
        smul_neg]

omit [Algebra ℚ R] in
/-- **The potential for given masses**, explicitly: `ε²/mᵢ + εP_{ij}` for two particles of the same kind and
`-εP_{ij}^t` for particles of different kinds, times `(xᵢ - xⱼ)⁻²`. -/
theorem twoKindPotential_kindCoupling (m : Fin n → Rˣ) (ε : R) (s : Fin n → Bool) :
    twoKindPotential (I := I) ε (kindCoupling m ε s) s = ∑ i, ∑ j, (ConfigRing.invDiff0 i j ^ 2 : ConfigRing n R) •
      if s i = s j then (((m i)⁻¹ : Rˣ) * ε ^ 2) • 1 + ε • exchangeAt (ConfigRing n R) i j else
        -(ε • contractionAt (ConfigRing n R) i j) := by
  simpa only [superTwoKindPotential_even, superExchangeAt_even, superContractionAt_even] using
    superTwoKindPotential_kindCoupling (I := I) (fun _ => .even) m ε s

/-! ### Exchange of the two kinds -/

/-- **The diagonal matrix of the signs** `∏ₖ (-1)^{|xₖ|}`, where `k` runs over the points with spins of the first kind
(`s k = true`). -/
def kindSignMatrix (E : Type*) [Ring E] (s : Fin n → Bool) : Matrix (Fin n → I) (Fin n → I) E :=
  Matrix.diagonal fun x => ((∏ k, if s k then sgn ℤ (p (x k)) else 1 : ℤ) : E)

omit [Fintype I] in
/-- If all indices are even, the matrix of the signs is the identity matrix. -/
theorem kindSignMatrix_even (E : Type*) [Ring E] (s : Fin n → Bool) :
    kindSignMatrix (I := I) (fun _ => .even) E s = 1 := by
  simp [kindSignMatrix, sgn_even]

omit [Fintype I] in
/-- Homomorphisms of rings preserve the matrix of the signs. -/
theorem kindSignMatrix_map {E E' : Type*} [Ring E] [Ring E'] (f : E →+* E') (s : Fin n → Bool) :
    (kindSignMatrix p E s).map f = kindSignMatrix p E' s := by
  rw [kindSignMatrix, Matrix.diagonal_map (map_zero f)]
  simp only [map_intCast]
  rfl

/-- The square of the matrix of the signs is one. -/
theorem kindSignMatrix_mul_self (E : Type*) [Ring E] (s : Fin n → Bool) :
    kindSignMatrix p E s * kindSignMatrix p E s = 1 := by
  rw [kindSignMatrix, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  refine congrArg _ (funext fun x => ?_)
  rw [← Int.cast_mul, ← Finset.prod_mul_distrib, Finset.prod_eq_one fun k _ => ?_, Int.cast_one]
  split_ifs
  exacts [sgn_mul_self _, one_mul 1]

/-- The matrix units, conjugated with the signs. -/
private theorem kindSignMatrix_conj (E : Type*) [Ring E] (s : Fin n → Bool) (i : Fin n) (a b : I) :
    kindSignMatrix p E s * superUnitAt E p i a b * kindSignMatrix p E s =
      (if s i then sgn ℤ (p a + p b) else 1) • superUnitAt E p i a b := by
  -- only the sign at the point `i` changes
  have h1 (x : Fin n → I) (c : I) : (∏ k, if s k then sgn ℤ (p (x k)) else 1) *
      ∏ k, (if s k then sgn ℤ (p (Function.update x i c k)) else 1) = if s i then sgn ℤ (p (x i) + p c) else 1 := by
    rw [← Finset.prod_mul_distrib, Finset.prod_eq_single_of_mem i (Finset.mem_univ i) fun k _ hk => ?_]
    · rw [Function.update_self]
      split_ifs
      exacts [(sgn_add _ _).symm, one_mul 1]
    · rw [Function.update_of_ne hk]
      split_ifs
      exacts [sgn_mul_self _, one_mul 1]
  ext x y
  rw [kindSignMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, superUnitAt_apply, unitAt]
  by_cases h : x i = a ∧ y = Function.update x i b
  · obtain ⟨rfl, rfl⟩ := h
    rw [ite_eq_left ⟨rfl, rfl⟩, ← h1, zsmul_one, ← Int.cast_mul, ← Int.cast_mul, zsmul_eq_mul, ← Int.cast_mul]
    exact congrArg _ (mul_right_comm _ _ _)
  · rw [ite_eq_right h, smul_zero, mul_zero, zero_mul, smul_zero]

/-- **The spins of the other kind**: if fundamental and dual spins are exchanged, `e_ab^{(i)}` is replaced by
`-(-1)^{|a|(1+|b|)} D e_ba^{(i)} D`, where `D` is the matrix of the signs. -/
theorem superSpinUnit_not (E : Type*) [Ring E] (s : Fin n → Bool) (i : Fin n) (a b : I) :
    superSpinUnit E p (fun k => !s k) i a b =
      -(transposeSign ℤ p a b • (kindSignMatrix p E s * superSpinUnit E p s i b a * kindSignMatrix p E s)) := by
  cases hs : s i
  · rw [superSpinUnit_of_true p (by simp [hs]), superSpinUnit_of_false p hs, mul_neg, neg_mul, smul_neg, neg_neg,
      mul_smul_comm, smul_mul_assoc, kindSignMatrix_conj, hs, ite_eq_right Bool.false_ne_true, one_smul, smul_smul]
    congr 1
    simp only [transposeSign, sgn]; cases p a <;> cases p b <;> rfl
  · rw [superSpinUnit_of_false p (by simp [hs]), superSpinUnit_of_true p hs, mul_smul_comm, smul_mul_assoc,
      kindSignMatrix_conj, hs, ite_eq_left rfl, smul_smul, smul_smul]
    congr 2
    simp only [transposeSign, sgn]; cases p a <;> cases p b <;> rfl

/-- **The invariant of two spins, if the two kinds are exchanged**: it is conjugated with the matrix of the signs. -/
theorem superCasimir_superSpinUnit_not (E : Type*) [Ring E] (s : Fin n → Bool) (i j : Fin n) :
    superCasimir p (superSpinUnit E p fun k => !s k) i j =
      kindSignMatrix p E s * superCasimir p (superSpinUnit E p s) i j * kindSignMatrix p E s := by
  have h (a c : I) : superSpinUnit E p (fun k => !s k) i a c * superSpinUnit E p (fun k => !s k) j c a =
      sgn ℤ (p a + p c) •
        (kindSignMatrix p E s * (superSpinUnit E p s i c a * superSpinUnit E p s j a c) * kindSignMatrix p E s) := by
    rw [superSpinUnit_not, superSpinUnit_not, neg_mul_neg, smul_mul_smul_comm, transposeSign_mul_symm]
    refine congrArg _ ?_
    rw [mul_assoc, ← mul_assoc _ _ (kindSignMatrix p E s), ← mul_assoc _ _ (kindSignMatrix p E s),
      ← mul_assoc (kindSignMatrix p E s) (kindSignMatrix p E s), kindSignMatrix_mul_self, one_mul]
    simp only [mul_assoc]
  have h' (a c : I) : sgn ℤ (p a) * sgn ℤ (p a + p c) = sgn ℤ (p c) := by
    rw [sgn_add, ← mul_assoc, sgn_mul_self, one_mul]
  simp only [superCasimir, spinPairProd, h, Finset.smul_sum, smul_smul, h', Finset.mul_sum, Finset.sum_mul,
    mul_smul_comm, smul_mul_assoc]
  exact Finset.sum_comm

/-- Multiples of the identity matrix commute with the matrix of the signs. -/
private theorem kindSignMatrix_mul_scalar_mul {E : Type*} [Ring E] (s : Fin n → Bool) (r : E)
    (M : Matrix (Fin n → I) (Fin n → I) E) :
    kindSignMatrix p E s * (Matrix.scalar (Fin n → I) r * M) * kindSignMatrix p E s =
      Matrix.scalar (Fin n → I) r * (kindSignMatrix p E s * M * kindSignMatrix p E s) := by
  have h : kindSignMatrix p E s * Matrix.scalar (Fin n → I) r = Matrix.scalar (Fin n → I) r * kindSignMatrix p E s := by
    simp only [kindSignMatrix, Matrix.scalar_apply, Matrix.diagonal_mul_diagonal, (Int.cast_commute _ r).eq]
  rw [← mul_assoc, h, mul_assoc, mul_assoc, ← mul_assoc _ M]

omit [Algebra ℚ R] in
/-- The potential of the Hamiltonian, if the two kinds are exchanged. -/
private theorem superTwoKindPotential_not (ε : R) (w : Fin n → Fin n → R) (s : Fin n → Bool) :
    superTwoKindPotential p ε w (fun k => !s k) =
      kindSignMatrix p _ s * superTwoKindPotential p ε w s * kindSignMatrix p _ s := by
  simp only [superTwoKindPotential, superCasimir_superSpinUnit_not, Finset.mul_sum, Finset.sum_mul, ← map_pow,
    kindSignMatrix_mul_scalar_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg _ ?_
  rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_one, kindSignMatrix_mul_self]

/-- **The Hamiltonian, if the two kinds are exchanged.** If all fundamental spins are replaced by dual ones and vice
versa, the Hamiltonian is conjugated with the matrix of the signs. -/
theorem superTwoKindCalogero_not (m : Fin n → R) (ε : R) (w : Fin n → Fin n → R) (s : Fin n → Bool) :
    superTwoKindCalogero p m ε w (fun k => !s k) =
      kindSignMatrix p _ s * superTwoKindCalogero p m ε w s * kindSignMatrix p _ s := by
  let φ := (ofCoeffAlgHom (𝕜 := R) (D := CommDerivFamily.configRing n R)).toRingHom
  have h1 (W : Matrix (Fin n → I) (Fin n → I) (ConfigRing n R)) :
      (kindSignMatrix p _ s * W * kindSignMatrix p _ s).map ofCoeff =
        kindSignMatrix p (MultivarPsiDO n R) s * W.map ofCoeff * kindSignMatrix p _ s := by
    change φ.mapMatrix _ = _ * φ.mapMatrix W * _
    rw [map_mul, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, kindSignMatrix_map]
  have h2 (κ : MultivarPsiDO n R) := kindSignMatrix_mul_scalar_mul p s κ 1
  simp only [mul_one, kindSignMatrix_mul_self] at h2
  rw [superTwoKindCalogero, superTwoKindCalogero, matrixSecondOrder, matrixSecondOrder, superTwoKindPotential_not, h1,
    mul_sub, sub_mul, h2]

/-- **The Hamiltonian for given masses, if the two kinds are exchanged**: it is conjugated with the matrix of the
signs. -/
theorem superKindCalogero_not (m : Fin n → Rˣ) (ε : R) (s : Fin n → Bool) :
    superKindCalogero p m ε (fun k => !s k) =
      kindSignMatrix p _ s * superKindCalogero p m ε s * kindSignMatrix p _ s := by
  have h : kindCoupling m ε (fun k => !s k) = kindCoupling m ε s := by
    funext i j
    simp only [kindCoupling, Bool.not_inj_iff]
  rw [superKindCalogero, h, superTwoKindCalogero_not, superKindCalogero]

/-- **The conjugation with the matrix of the signs** multiplies the matrix element `(x, y)` by `∏ₖ (-1)^{|xₖ| + |yₖ|}`,
where `k` runs over the points with spins of the first kind (`s k = true`). -/
theorem kindSignMatrix_mul_mul_apply {E : Type*} [Ring E] (s : Fin n → Bool) (A : Matrix (Fin n → I) (Fin n → I) E)
    (x y : Fin n → I) : (kindSignMatrix p E s * A * kindSignMatrix p E s) x y =
      (∏ k, if s k then sgn ℤ (p (x k) + p (y k)) else 1) • A x y := by
  rw [kindSignMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul, ← (Int.cast_commute _ _).eq, ← mul_assoc,
    ← Int.cast_mul, ← zsmul_eq_mul, ← Finset.prod_mul_distrib]
  refine congrArg (· • A x y) (Finset.prod_congr rfl fun k _ => ?_)
  split_ifs
  exacts [by rw [sgn_add, mul_comm], one_mul 1]

/-- If a matrix of operators is normalized, then so is its conjugation with the matrix of the signs. -/
theorem IsNormalizedMatrix.kindSignMatrix_conj {A : Matrix (Fin n → I) (Fin n → I) (MultivarPsiDO n R)}
    (hA : IsNormalizedMatrix A) (s : Fin n → Bool) :
    IsNormalizedMatrix (kindSignMatrix p _ s * A * kindSignMatrix p _ s) := by
  let D := kindSignMatrix p (MultivarPsiDO n R) s
  have h (x y : Fin n → I) (α : Fin n → ℤ) : ((D * A * D) x y).coeffMono α =
      ((∏ k, if s k then sgn ℤ (p (x k) + p (y k)) else 1 : ℤ) : R) • (A x y).coeffMono α := by
    rw [kindSignMatrix_mul_mul_apply, ← Int.cast_smul_eq_zsmul R, coeffMono_smul]
  refine ⟨fun x y β k hk => by rw [h, hA.nonPos x y β k hk, smul_zero], fun x y => ?_, fun x y t => ?_⟩
  · refine (h x y _).trans ((congrArg _ (hA.leading x y)).trans ?_)
    split_ifs with hxy
    · simp [hxy, Parity.add_self, sgn_even]
    · exact smul_zero _
  · exact (congrArg (· ∈ _) (h x y _)).mpr (Submodule.smul_mem _ _ (hA.mem x y t))

/-- If a matrix of operators `A ∂^λ` commutes with `H`, then the conjugation of `A` with the matrix of the signs
commutes with the conjugation of `H`. -/
theorem MatrixCommutesWith.kindSignMatrix_conj {H A : Matrix (Fin n → I) (Fin n → I) (MultivarPsiDO n R)}
    {lam : Fin n → R} (h : MatrixCommutesWith H lam A) (s : Fin n → Bool) :
    MatrixCommutesWith (kindSignMatrix p _ s * H * kindSignMatrix p _ s) lam
      (kindSignMatrix p _ s * A * kindSignMatrix p _ s) := by
  let D := kindSignMatrix p (MultivarPsiDO n R) s
  have h1 (X Y : Matrix (Fin n → I) (Fin n → I) (MultivarPsiDO n R)) : D * X * D * (D * Y * D) = D * (X * Y) * D := by
    rw [mul_assoc (D * X), ← mul_assoc D (D * Y), ← mul_assoc D D, kindSignMatrix_mul_self, one_mul]
    simp only [mul_assoc]
  have h2 : D.map (tauVec lam) = D := kindSignMatrix_map p (tauVec lam).toRingHom s
  have h3 : (D * H * D).map (tauVec lam) = D * H.map (tauVec lam) * D := by rw [Matrix.map_mul, Matrix.map_mul, h2]
  exact (h1 H A).trans ((congrArg (D * · * D) h).trans ((h1 A _).symm.trans (congrArg _ h3.symm)))

/-- If the two kinds of spins are exchanged, the invariant `ω_{ij} = ∑_{a,b} e_ab^{(i)} e_ba^{(j)}` does not change. -/
theorem casimir_spinUnit_not (E : Type*) [Ring E] (s : Fin n → Bool) (i j : Fin n) :
    casimir (spinUnit (I := I) E fun k => !s k) i j = casimir (spinUnit E s) i j := by
  have h (s : Fin n → Bool) : superSpinUnit (I := I) E (fun _ => .even) s = spinUnit E s :=
    funext fun i => funext fun a => funext fun b => superSpinUnit_even s i a b
  simpa only [superCasimir_even, h, kindSignMatrix_even, one_mul, mul_one] using
    superCasimir_superSpinUnit_not (I := I) (fun _ => .even) E s i j

/-- **The Hamiltonian does not distinguish the two kinds**: it does not change if all fundamental spins are replaced by
dual ones and vice versa. -/
theorem twoKindCalogero_not (m : Fin n → R) (ε : R) (w : Fin n → Fin n → R) (s : Fin n → Bool) :
    twoKindCalogero (I := I) m ε w (fun k => !s k) = twoKindCalogero m ε w s := by
  simpa only [superTwoKindCalogero_even, kindSignMatrix_even, one_mul, mul_one] using
    superTwoKindCalogero_not (I := I) (fun _ => .even) m ε w s

/-- The Hamiltonian for given masses does not distinguish the two kinds. -/
theorem kindCalogero_not (m : Fin n → Rˣ) (ε : R) (s : Fin n → Bool) :
    kindCalogero (I := I) m ε (fun k => !s k) = kindCalogero m ε s := by
  simpa only [superKindCalogero_even, kindSignMatrix_even, one_mul, mul_one] using
    superKindCalogero_not (I := I) (fun _ => .even) m ε s

/-! ### The operators in the algebra of `VertexAlgebraTools.DifferentialOperators.SpinHamiltonians` -/

variable {p}

/-- Functions as operators: multiples of the identity matrix. -/
private theorem map_scalar_ofCoeff (f : ConfigRing n R) :
    (ofCoeffAlgHom (𝕜 := R) (D := CommDerivFamily.configRing n R)).mapMatrix (Matrix.scalar (Fin n → I) f) =
      Matrix.scalar (Fin n → I) (ofCoeff f) := by
  ext x y
  rw [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.scalar_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    Matrix.diagonal_apply, apply_ite (ofCoeffAlgHom (𝕜 := R) (D := CommDerivFamily.configRing n R)), map_zero]
  rfl

/-- The spins as operators. -/
private theorem map_superSpinUnit (s : Fin n → Bool) (i : Fin n) (a b : I) :
    (ofCoeffAlgHom (𝕜 := R) (D := CommDerivFamily.configRing n R)).mapMatrix
      (superSpinUnit (ConfigRing n R) p s i a b) = superSpinUnit (MultivarPsiDO n R) p s i a b :=
  superSpinUnit_map p (ofCoeffAlgHom (𝕜 := R) (D := CommDerivFamily.configRing n R)).toRingHom s i a b

/-- `Q^{ab}` as the operator of `VertexAlgebraTools.DifferentialOperators.SpinHamiltonians`, for even and odd indices.
-/
theorem superTwoKindCharge_eq (m : Fin n → R) (ε : R) (s : Fin n → Bool) (a b : I) : superTwoKindCharge p m ε s a b =
    spinCharge m ε (fun i => Matrix.scalar (Fin n → I) (xi i : MultivarPsiDO n R))
      (fun i j => Matrix.scalar (Fin n → I) (ofCoeff (ConfigRing.invDiff0 i j))) (superSpinUnit _ p s) a b := by
  rw [superTwoKindCharge, superSpinFirstOrder, matrixFirstOrder, spinCharge]
  refine congrArg₂ _ (Finset.sum_congr rfl fun i _ => by rw [smul_superSpinUnit_map, smul_mul_assoc]) ?_
  change (ofCoeffAlgHom (𝕜 := R)).mapMatrix (superChargePotential p ε s a b) = _
  simp only [superChargePotential, spinPairProd, map_smul, map_sum, map_mul, map_scalar_ofCoeff, map_superSpinUnit]

/-- A second-order operator in the algebra of matrices of operators. -/
private theorem matrixSecondOrder_eq (m : Fin n → R) (W : Matrix (Fin n → I) (Fin n → I) (ConfigRing n R)) :
    matrixSecondOrder m W = ∑ i, m i • Matrix.scalar (Fin n → I) (xi i : MultivarPsiDO n R) ^ 2 -
      (ofCoeffAlgHom (𝕜 := R) (D := CommDerivFamily.configRing n R)).mapMatrix W := by
  refine congrArg (· - _) ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => Matrix.ext fun x y => ?_
  rw [← map_pow, Matrix.smul_apply, Matrix.scalar_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    Matrix.diagonal_apply, smul_ite, smul_zero]

/-- `H` as the operator of `VertexAlgebraTools.DifferentialOperators.SpinHamiltonians`, for even and odd indices. -/
theorem superTwoKindCalogero_eq (m : Fin n → R) (ε : R) (w : Fin n → Fin n → R) (s : Fin n → Bool) :
    superTwoKindCalogero p m ε w s =
      invariantHamiltonian m ε w (fun i => Matrix.scalar (Fin n → I) (xi i : MultivarPsiDO n R))
        (fun i j => Matrix.scalar (Fin n → I) (ofCoeff (ConfigRing.invDiff0 i j)))
          (superCasimir p (superSpinUnit _ p s)) := by
  rw [superTwoKindCalogero, matrixSecondOrder_eq, invariantHamiltonian]
  simp only [superTwoKindPotential, superCasimir, spinPairProd, map_smul, map_zsmul, map_sum, map_add, map_mul, map_pow,
    map_one, map_scalar_ofCoeff, map_superSpinUnit]

/-- `Q^{ab}` as the operator of `VertexAlgebraTools.DifferentialOperators.SpinHamiltonians`. -/
theorem twoKindCharge_eq (m : Fin n → R) (ε : R) (s : Fin n → Bool) (a b : I) : twoKindCharge m ε s a b =
    spinCharge m ε (fun i => Matrix.scalar (Fin n → I) (xi i : MultivarPsiDO n R))
      (fun i j => Matrix.scalar (Fin n → I) (ofCoeff (ConfigRing.invDiff0 i j))) (spinUnit _ s) a b := by
  rw [← superTwoKindCharge_even, superTwoKindCharge_eq]
  simp only [spinCharge, spinPairProd, superSpinUnit_even]

/-- `H` as the operator of `VertexAlgebraTools.DifferentialOperators.SpinHamiltonians`. -/
theorem twoKindCalogero_eq (m : Fin n → R) (ε : R) (w : Fin n → Fin n → R) (s : Fin n → Bool) :
    twoKindCalogero (I := I) m ε w s =
      spinHamiltonianOf m ε w (fun i => Matrix.scalar (Fin n → I) (xi i : MultivarPsiDO n R))
        (fun i j => Matrix.scalar (Fin n → I) (ofCoeff (ConfigRing.invDiff0 i j))) (spinUnit _ s) := by
  rw [← superTwoKindCalogero_even, superTwoKindCalogero_eq, superCasimir_even]
  simp only [spinHamiltonianOf, invariantHamiltonian, casimir, superSpinUnit_even]

variable {m : Fin n → R} {ε : R} {w : Fin n → Fin n → R} {s : Fin n → Bool}

/-- **The spin Calogero Hamiltonian commutes with the first-order operators** `Q^{ab}`, `a ≠ b`, for even and odd
indices. In the condition on the masses `K` is the superdimension `∑ₐ (-1)^{|a|}`. -/
theorem commute_superTwoKindCalogero_superTwoKindCharge (H : IsTwoKinds (sdim R p) s m ε w) {a b : I} (hab : a ≠ b) :
    Commute (superTwoKindCalogero p m ε w s) (superTwoKindCharge p m ε s a b) := by
  rw [superTwoKindCalogero_eq, superTwoKindCharge_eq]
  exact (isSuperSpinSystem_superSpinUnit p _ _ s).commute_invariantHamiltonian_of_kinds
    ((isInverseDifferences_psi R n).map (Matrix.scalar (Fin n → I))) (fun _ => isSuperFundamental_superSpinUnit p)
      (fun _ => isSuperDual_superSpinUnit p) H hab

omit [Algebra ℚ R] [DecidableEq I] in
/-- If all indices are even, the superdimension is the number of the indices. -/
private theorem sdim_even : sdim R (fun _ : I => Parity.even) = Fintype.card I := by simp [sdim, sgn_even]

/-- **The spin Calogero Hamiltonian commutes with the first-order operators** `Q^{ab}`, `a ≠ b`. -/
theorem commute_twoKindCalogero_twoKindCharge (H : IsTwoKinds (Fintype.card I : R) s m ε w) {a b : I} (hab : a ≠ b) :
    Commute (twoKindCalogero (I := I) m ε w s) (twoKindCharge m ε s a b) := by
  rw [← sdim_even] at H
  simpa only [superTwoKindCalogero_even, superTwoKindCharge_even] using
    commute_superTwoKindCalogero_superTwoKindCharge H hab

/-- **The Hamiltonian as an anticommutator.** Let there be only one even index `a` and one odd index `b`, and let the
masses of the two kinds be `μ` and `-μ`. Then `Q^{ab} Q^{ba} + Q^{ba} Q^{ab} = -μ H`. -/
theorem superTwoKindCharge_anticommutator (H : IsTwoKinds (sdim R p) s m ε w) {μ : R}
    (hμ : ∀ i, m i = if s i then μ else -μ) {a b : I} (ha : p a = .even) (hb : p b = .odd) (hI : ∀ c, c = a ∨ c = b) :
    superTwoKindCharge p m ε s a b * superTwoKindCharge p m ε s b a +
      superTwoKindCharge p m ε s b a * superTwoKindCharge p m ε s a b = -μ • superTwoKindCalogero p m ε w s := by
  rw [superTwoKindCalogero_eq, superTwoKindCharge_eq, superTwoKindCharge_eq]
  exact (isSuperSpinSystem_superSpinUnit p _ _ s).spinCharge_anticommutator_of_kinds
    ((isInverseDifferences_psi R n).map (Matrix.scalar (Fin n → I))) (fun _ => isSuperFundamental_superSpinUnit p)
      (fun _ => isSuperDual_superSpinUnit p) H hμ ha hb hI

/-! ### Homogeneity -/

omit [Algebra ℚ R] in
/-- The coefficients of an operator without positive powers of the derivatives. -/
private theorem coeffMono_mem {F : MultivarPsiDO n R} (h : NonPos F) {e : ℕ}
    (h' : ∀ t, coeffFam F t ∈ invSpan R n ^ (natWeight t + e)) (β : Fin n → ℤ) {d : ℕ} (hd : -totalDegZ β = d) :
    F.coeffMono β ∈ invSpan R n ^ (d + e) := by
  by_cases hp : ∃ k, 0 < β k
  · obtain ⟨k, hk⟩ := hp
    rw [h β k hk]; exact zero_mem _
  · push Not at hp
    have h1 : negExp (fun i => (-β i).toNat) = β := funext fun i => by
      change -(((-β i).toNat : ℕ) : ℤ) = _
      rw [Int.toNat_of_nonneg (neg_nonneg.mpr (hp i)), neg_neg]
    have h2 := totalDegZ_negExp fun i => (-β i).toNat
    rw [h1] at h2
    have h3 := h' fun i => (-β i).toNat
    rw [← h1, show d = natWeight fun i => (-β i).toNat by omega]
    exact h3

omit [Algebra ℚ R] in
/-- The coefficients of positive degree vanish. -/
private theorem coeffMono_eq_zero {F : MultivarPsiDO n R} (h : NonPos F) {β : Fin n → ℤ} (hβ : 0 < totalDegZ β) :
    F.coeffMono β = 0 := by
  obtain ⟨k, -, hk⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℤ)) (g := β)
    (by rw [Finset.sum_const_zero]; exact hβ)
  exact h β k hk

/-- **The commutator of a normalized operator with a Hamiltonian.** Let the matrix elements of `W` be homogeneous of
degree two. The coefficients of the commutator of `∑ᵢ mᵢ ∂ᵢ² - W` with a normalized matrix are homogeneous of positive
degree. -/
theorem commutator_mem {W : Matrix (Fin n → I) (Fin n → I) (ConfigRing n R)} (hW : ∀ x y, W x y ∈ invSpan R n ^ 2)
    {A : Matrix (Fin n → I) (Fin n → I) (MultivarPsiDO n R)} (hA : IsNormalizedMatrix A) (lam : Fin n → R)
    (x y : Fin n → I) (α : Fin n → ℤ) :
    ∃ k : ℕ, ((matrixSecondOrder m W * A - A * (matrixSecondOrder m W).map (tauVec lam)) x y).coeffMono α ∈
      invSpan R n ^ (k + 1) := by
  have h3 (z : Fin n → I) : NonPos (A x z * tauVec lam (ofCoeff (W z y))) :=
    NonPos.mul (hA.nonPos x z) (NonPos.tauVec (nonPos_ofCoeff _) lam)
  rw [matrixSecondOrder_commutator_apply, coeffMono_add, coeffMono_sub, coeffMono_kinetic_commutator, coeffMono_sum,
    coeffMono_sum]
  simp only [coeffMono_ofCoeff_mul]
  have hs (i : Fin n) : totalDegZ (α - Pi.single i 1) = totalDegZ α - 1 := by rw [totalDegZ_sub, totalDegZ_single]
  rcases lt_trichotomy (totalDegZ α) 1 with hα | hα | hα
  · -- the degree is at most zero
    obtain ⟨d, hd⟩ : ∃ d : ℕ, -totalDegZ α = d := Int.eq_ofNat_of_zero_le (by omega)
    have hA' (β : Fin n → ℤ) {d : ℕ} (hd : -totalDegZ β = d) (x y : Fin n → I) :
      (A x y).coeffMono β ∈ invSpan R n ^ d :=
      coeffMono_mem (e := 0) (hA.nonPos x y) (hA.mem x y) β hd
    refine ⟨d + 1, add_mem (sub_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (add_mem ?_ ?_))
      (sum_mem fun z _ => ?_)) (sum_mem fun z _ => ?_)⟩
    · rw [two_mul]
      exact add_mem (pderiv_mem_invSpan i (hA' _ (by rw [hs]; push_cast; omega) x y))
        (pderiv_mem_invSpan i (hA' _ (by rw [hs]; push_cast; omega) x y))
    · exact pderiv_mem_invSpan i (pderiv_mem_invSpan i (hA' α hd x y))
    · rw [show d + 1 + 1 = 2 + d by omega, pow_add]
      exact Submodule.mul_mem_mul (hW x z) (hA' α hd z y)
    · refine coeffMono_mem (e := 2) (h3 z) (fun t => ?_) α (d := d) hd
      rw [coeffFam_mul_tauVec_ofCoeff (hA.nonPos x z)]
      refine sum_mem fun r hr => Submodule.smul_mem _ _ ?_
      have h6 := natWeight_sub (mem_multiIdxLeCoord.mp hr)
      rw [show natWeight t + 2 = natWeight (t - r) + (2 + natWeight r) by omega, pow_add]
      exact Submodule.mul_mem_mul (hA.mem x z _) (iterMulti_mem_invSpan r (hW z y))
  · -- the degree is one: only the first derivatives of the leading coefficient occur
    have h4 (x y : Fin n → I) : (A x y).coeffMono α = 0 := coeffMono_eq_zero (hA.nonPos x y) (by omega)
    have h5 (z : Fin n → I) : (A x z * tauVec lam (ofCoeff (W z y))).coeffMono α = 0 :=
      coeffMono_eq_zero (h3 z) (by omega)
    refine ⟨0, ?_⟩
    simp only [h4, h5, map_zero, mul_zero, Finset.sum_const_zero, sub_zero, add_zero, two_mul]
    refine sum_mem fun i _ => Submodule.smul_mem _ _ ?_
    have h6 := pderiv_mem_invSpan i (coeffMono_mem (e := 0) (hA.nonPos x y) (hA.mem x y) (α - Pi.single i 1) (d := 0)
      (by rw [hs, hα]; rfl))
    exact add_mem h6 h6
  · -- the coefficients of higher degree vanish
    have h4 (x y : Fin n → I) : (A x y).coeffMono α = 0 := coeffMono_eq_zero (hA.nonPos x y) (by omega)
    have h5 (z : Fin n → I) : (A x z * tauVec lam (ofCoeff (W z y))).coeffMono α = 0 :=
      coeffMono_eq_zero (h3 z) (by omega)
    have h6 (i : Fin n) : (A x y).coeffMono (α - Pi.single i 1) = 0 :=
      coeffMono_eq_zero (hA.nonPos x y) (by rw [hs]; omega)
    refine ⟨0, ?_⟩
    simp only [h4, h5, h6, map_zero, mul_zero, Finset.sum_const_zero, sub_zero, add_zero, smul_zero]
    exact zero_mem _

omit [Algebra ℚ R] in
/-- The matrix elements of the potential of `H` are homogeneous of degree two, for even and odd indices. -/
theorem superTwoKindPotential_mem (x y : Fin n → I) : superTwoKindPotential p ε w s x y ∈ invSpan R n ^ 2 := by
  -- the matrices of the spins have elements in the base ring
  have h1 (i j : Fin n) : w i j • 1 + ε • superCasimir p (superSpinUnit (ConfigRing n R) p s) i j =
      (algebraMap R (ConfigRing n R)).mapMatrix (w i j • 1 + ε • superCasimir p (superSpinUnit R p s) i j) := by
    have h2 (i : Fin n) (a b : I) : (algebraMap R (ConfigRing n R)).mapMatrix (superSpinUnit R p s i a b) =
        superSpinUnit (ConfigRing n R) p s i a b := superSpinUnit_map p (algebraMap R (ConfigRing n R)) s i a b
    have h3 (c : R) (M : Matrix (Fin n → I) (Fin n → I) R) : (algebraMap R (ConfigRing n R)).mapMatrix (c • M) =
        c • (algebraMap R (ConfigRing n R)).mapMatrix M := map_smul (Algebra.linearMap R (ConfigRing n R)).mapMatrix c M
    simp only [map_add, h3, map_one, superCasimir, spinPairProd, map_sum, map_zsmul, map_mul, h2]
  rw [superTwoKindPotential, Matrix.sum_apply]
  refine sum_mem fun i _ => ?_
  rw [Matrix.sum_apply]
  refine sum_mem fun j _ => ?_
  rw [h1, ← map_pow, Matrix.scalar_apply, Matrix.diagonal_mul, RingHom.mapMatrix_apply, Matrix.map_apply, mul_comm,
    ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.pow_mem_pow _ (invDiff_mem_invSpan i j) 2)

omit [Algebra ℚ R] in
/-- The matrix elements of the potential of `H` are homogeneous of degree two. -/
theorem twoKindPotential_mem (x y : Fin n → I) : twoKindPotential (I := I) ε w s x y ∈ invSpan R n ^ 2 := by
  simpa only [superTwoKindPotential_even] using superTwoKindPotential_mem (p := fun _ => .even) x y

/-! ### The theorems -/

omit [Fintype I] [DecidableEq I] in
/-- For at least two indices either two of them have the same parity, or there are only one even and one odd index. -/
private theorem exists_pair (p : I → Parity) [Nontrivial I] : (∃ a b, a ≠ b ∧ p a = p b) ∨
    ∃ a b, p a = .even ∧ p b = .odd ∧ ∀ c, c = a ∨ c = b := by
  by_cases h : Function.Injective p
  · right
    obtain ⟨a, b, hab⟩ := exists_pair_ne I
    have h1 := h.ne hab
    cases ha : p a <;> cases hb : p b
    · exact absurd (ha.trans hb.symm) h1
    · refine ⟨a, b, ha, hb, fun c => ?_⟩
      cases hc : p c
      exacts [.inl (h (hc.trans ha.symm)), .inr (h (hc.trans hb.symm))]
    · refine ⟨b, a, hb, ha, fun c => ?_⟩
      cases hc : p c
      exacts [.inl (h (hc.trans hb.symm)), .inr (h (hc.trans ha.symm))]
    · exact absurd (ha.trans hb.symm) h1
  · obtain ⟨a, b, h1, h2⟩ := Function.not_injective_iff.mp h
    exact .inl ⟨a, b, h2, h1⟩

/-- For one even and one odd index and arbitrary masses the anticommutator of the two operators of first order is an
operator of second order without terms of first order. -/
private theorem exists_anticommutator_eq (m : Fin n → R) (ε : R) (s : Fin n → Bool) {a b : I} (ha : p a = .even)
    (hb : p b = .odd) (hI : ∀ c, c = a ∨ c = b) : ∃ W, superTwoKindCharge p m ε s a b * superTwoKindCharge p m ε s b a +
      superTwoKindCharge p m ε s b a * superTwoKindCharge p m ε s a b =
        matrixSecondOrder (fun i => -((if s i then 1 else -1) * m i * m i)) W := by
  let σ (i : Fin n) : R := if s i then 1 else -1
  let e : Fin n → I → I → Matrix (Fin n → I) (Fin n → I) (ConfigRing n R) := superSpinUnit (ConfigRing n R) p s
  refine ⟨-∑ i, ∑ j, ((ε ^ 2 * σ i) • 1 + (ε * (σ i * m i) * σ j) • (e i a a + e i b b) +
    (ε * (σ i * m i + σ j * m j)) • (e i a b * e j b a)) *
      Matrix.scalar (Fin n → I) (ConfigRing.invDiff0 i j) ^ 2, ?_⟩
  rw [superTwoKindCharge_eq, superTwoKindCharge_eq, (isSuperSpinSystem_superSpinUnit p _ _ s).spinCharge_anticommutator
    ((isInverseDifferences_psi R n).map (Matrix.scalar (Fin n → I))) (σ := σ) (fun i => ?_) m ε ha hb hI,
    matrixSecondOrder_eq, map_neg, sub_neg_eq_add]
  · simp only [e, map_sum, map_mul, map_add, map_smul, map_one, map_pow, map_scalar_ofCoeff, map_superSpinUnit, σ]
  · simp only [σ]
    cases hs : s i
    exacts [.inr ⟨isSuperDual_superSpinUnit p hs, by simp⟩, .inl ⟨isSuperFundamental_superSpinUnit p hs, by simp⟩]

/-- A matrix that commutes with `P` and `Q` commutes with `PQ + QP`. -/
private theorem MatrixCommutesWith.mul_add_mul {P Q A : Matrix (Fin n → I) (Fin n → I) (MultivarPsiDO n R)}
    {lam : Fin n → R} (hP : MatrixCommutesWith P lam A) (hQ : MatrixCommutesWith Q lam A) :
    MatrixCommutesWith (P * Q + Q * P) lam A := by
  have h : (P * Q + Q * P).map (tauVec lam) =
      P.map (tauVec lam) * Q.map (tauVec lam) + Q.map (tauVec lam) * P.map (tauVec lam) := by
    change (tauVec lam).mapMatrix _ = _
    rw [map_add, map_mul, map_mul]
    rfl
  unfold MatrixCommutesWith at *
  rw [h, add_mul, mul_add, mul_assoc, hQ, ← mul_assoc, hP, mul_assoc Q, hP, ← mul_assoc Q, hQ, mul_assoc, mul_assoc]

/-- **First-order equations imply the equation with the Hamiltonian, for even and odd indices.** Let `I` have at least
two elements, and let the masses be units. If a normalized matrix of operators `A ∂^λ` commutes with `Q^{ab}` for all
`a ≠ b`, then it commutes with the spin Calogero Hamiltonian. All parities of the indices are allowed. -/
theorem MatrixCommutesWith.superTwoKindCalogero [Nontrivial I] (H : IsTwoKinds (sdim R p) s m ε w)
    (hm : ∀ i, IsUnit (m i)) {lam : Fin n → R} {A : Matrix (Fin n → I) (Fin n → I) (MultivarPsiDO n R)}
    (hA : IsNormalizedMatrix A) (h : ∀ a b, a ≠ b → MatrixCommutesWith (superTwoKindCharge p m ε s a b) lam A) :
    MatrixCommutesWith (VertexAlgebraTools.superTwoKindCalogero p m ε w s) lam A := by
  set P := VertexAlgebraTools.superTwoKindCalogero p m ε w s
  obtain ⟨a₀, b₀, h₀, hp⟩ | ⟨a, b, ha, hb, hI⟩ := exists_pair p
  · refine sub_eq_zero.mp (eq_zero_of_superFirstOrder (s := s) (V := superChargePotential p ε s) (lam := lam) h₀ hp hm
      (fun a b hab => ?_) fun x y α => commutator_mem superTwoKindPotential_mem hA lam x y α)
    -- the commutator with `H` commutes with the first-order operators
    have h1 : superTwoKindCharge p m ε s a b * P = P * superTwoKindCharge p m ε s a b :=
      (commute_superTwoKindCalogero_superTwoKindCharge H hab).eq.symm
    have h2 : (superTwoKindCharge p m ε s a b).map (tauVec lam) * P.map (tauVec lam) =
        P.map (tauVec lam) * (superTwoKindCharge p m ε s a b).map (tauVec lam) := by
      have h3 := congrArg (tauVec lam).mapMatrix h1
      rwa [map_mul, map_mul] at h3
    have h4 : superTwoKindCharge p m ε s a b * A = A * (superTwoKindCharge p m ε s a b).map (tauVec lam) := h a b hab
    change superTwoKindCharge p m ε s a b * (P * A - A * P.map (tauVec lam)) =
      (P * A - A * P.map (tauVec lam)) * (superTwoKindCharge p m ε s a b).map (tauVec lam)
    rw [mul_sub, sub_mul, ← mul_assoc, h1, mul_assoc, h4, ← mul_assoc, ← mul_assoc, h4, mul_assoc A, h2, ← mul_assoc]
  · -- for one even and one odd index the Hamiltonian is a multiple of an anticommutator
    have hab : a ≠ b := fun h => by rw [h, hb] at ha; exact Parity.noConfusion ha
    have hK : sdim R p = 0 := by
      have hu : (Finset.univ : Finset I) = {a, b} := Finset.ext fun c => by simpa using hI c
      rw [sdim, hu, Finset.sum_pair hab, ha, hb, sgn_even, sgn_odd, add_neg_cancel]
    obtain ⟨μ, hμ, h1⟩ : ∃ μ : R, IsUnit μ ∧ ∀ i, m i = if s i then μ else -μ := by
      rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i₀⟩⟩
      · exact ⟨1, isUnit_one, fun i => hn.elim i⟩
      · refine ⟨if s i₀ then m i₀ else -m i₀, by split_ifs; exacts [hm i₀, (hm i₀).neg], fun i => ?_⟩
        by_cases hi : s i = s i₀
        · rw [H.mass_eq i i₀ hi, hi]; split_ifs <;> simp
        · have h2 := H.mass_add i i₀ hi
          rw [hK, zero_mul, add_zero] at h2
          rw [eq_neg_of_add_eq_zero_left h2, Bool.eq_not_of_ne hi]
          cases s i₀ <;> simp
    have h2 := (h a b hab).mul_add_mul (h b a hab.symm)
    rw [superTwoKindCharge_anticommutator H h1 ha hb hI] at h2
    have h3 : (-μ • P).map (tauVec lam) = -μ • P.map (tauVec lam) := map_smul (tauVec lam).mapMatrix (-μ) P
    rw [MatrixCommutesWith, h3, smul_mul_assoc, mul_smul_comm] at h2
    exact hμ.neg.smul_left_cancel.mp h2

/-- **Uniqueness for the first-order operators, for even and odd indices.** Let `I` have at least two elements, and let
the masses be units. At most one normalized matrix with given exponents commutes with `Q^{ab}` for all `a ≠ b`. All
parities of the indices are allowed. -/
theorem eq_of_superTwoKindCharge [Nontrivial I] (hm : ∀ i, IsUnit (m i)) {lam : Fin n → R}
    {A B : Matrix (Fin n → I) (Fin n → I) (MultivarPsiDO n R)} (hA : IsNormalizedMatrix A) (hB : IsNormalizedMatrix B)
    (h : ∀ a b, a ≠ b → MatrixCommutesWith (superTwoKindCharge p m ε s a b) lam A)
    (h' : ∀ a b, a ≠ b → MatrixCommutesWith (superTwoKindCharge p m ε s a b) lam B) : A = B := by
  obtain ⟨a₀, b₀, h₀, hp⟩ | ⟨a, b, ha, hb, hI⟩ := exists_pair p
  · refine sub_eq_zero.mp (eq_zero_of_superFirstOrder (s := s) (V := superChargePotential p ε s) (lam := lam) h₀ hp hm
      (fun a b hab => ?_) fun x y α => ?_)
    · have h1 : superTwoKindCharge p m ε s a b * A = _ := h a b hab
      have h2 : superTwoKindCharge p m ε s a b * B = _ := h' a b hab
      change superTwoKindCharge p m ε s a b * (A - B) = (A - B) * (superTwoKindCharge p m ε s a b).map (tauVec lam)
      rw [mul_sub, sub_mul, h1, h2]
    · rw [Matrix.sub_apply, coeffMono_sub]
      rcases lt_trichotomy (totalDegZ α) 0 with hα | hα | hα
      · -- negative degree
        obtain ⟨d, hd⟩ : ∃ d : ℕ, -totalDegZ α = (d + 1 : ℕ) := ⟨(-totalDegZ α - 1).toNat, by omega⟩
        exact ⟨d, sub_mem (coeffMono_mem (e := 0) (hA.nonPos x y) (hA.mem x y) α hd)
          (coeffMono_mem (e := 0) (hB.nonPos x y) (hB.mem x y) α hd)⟩
      · -- the leading coefficients are equal
        refine ⟨0, ?_⟩
        by_cases hp : ∃ k, 0 < α k
        · obtain ⟨k, hk⟩ := hp
          rw [hA.nonPos x y α k hk, hB.nonPos x y α k hk, sub_zero]; exact zero_mem _
        · push Not at hp
          obtain rfl : α = negExp 0 := funext fun k => by
            rw [(Finset.sum_eq_zero_iff_of_nonpos fun k _ => hp k).mp hα k (Finset.mem_univ k)]; simp
          have h1 : (A x y).coeffMono (negExp 0) = (B x y).coeffMono (negExp 0) :=
            (hA.leading x y).trans (hB.leading x y).symm
          rw [h1, sub_self]; exact zero_mem _
      · refine ⟨0, ?_⟩
        rw [coeffMono_eq_zero (hA.nonPos x y) hα, coeffMono_eq_zero (hB.nonPos x y) hα, sub_zero]; exact zero_mem _
  · -- for one even and one odd index the anticommutator is an operator of second order
    have hab : a ≠ b := fun h => by rw [h, hb] at ha; exact Parity.noConfusion ha
    obtain ⟨W, hW⟩ := exists_anticommutator_eq m ε s ha hb hI
    refine eq_of_matrixCommutesWith (fun i => ?_) W hA hB
      (hW ▸ (h a b hab).mul_add_mul (h b a hab.symm)) (hW ▸ (h' a b hab).mul_add_mul (h' b a hab.symm))
    refine IsUnit.neg (IsUnit.mul (IsUnit.mul ?_ (hm i)) (hm i))
    split_ifs
    exacts [isUnit_one, isUnit_one.neg]

/-- **Uniqueness for the Hamiltonian, for even and odd indices.** Let the masses be units. At most one normalized matrix
with given exponents commutes with the spin Calogero Hamiltonian. Here `I` can have any number of elements. -/
theorem eq_of_superTwoKindCalogero (hm : ∀ i, IsUnit (m i)) {lam : Fin n → R}
    {A B : Matrix (Fin n → I) (Fin n → I) (MultivarPsiDO n R)} (hA : IsNormalizedMatrix A) (hB : IsNormalizedMatrix B)
    (h : MatrixCommutesWith (superTwoKindCalogero p m ε w s) lam A)
    (h' : MatrixCommutesWith (superTwoKindCalogero p m ε w s) lam B) : A = B :=
  eq_of_matrixCommutesWith hm (superTwoKindPotential p ε w s) hA hB h h'

/-- **First-order equations imply the equation with the Hamiltonian.** Let `I` have at least two elements, and let the
masses be units. If a normalized matrix of operators `A ∂^λ` commutes with `Q^{ab}` for all `a ≠ b`, then it commutes
with the spin Calogero Hamiltonian. -/
theorem MatrixCommutesWith.twoKindCalogero [Nontrivial I] (H : IsTwoKinds (Fintype.card I : R) s m ε w)
    (hm : ∀ i, IsUnit (m i)) {lam : Fin n → R} {A : Matrix (Fin n → I) (Fin n → I) (MultivarPsiDO n R)}
    (hA : IsNormalizedMatrix A) (h : ∀ a b, a ≠ b → MatrixCommutesWith (twoKindCharge m ε s a b) lam A) :
    MatrixCommutesWith (VertexAlgebraTools.twoKindCalogero m ε w s) lam A := by
  rw [← sdim_even] at H
  simp only [← superTwoKindCalogero_even, ← superTwoKindCharge_even] at h ⊢
  exact .superTwoKindCalogero H hm hA h

/-- **Uniqueness for the first-order operators.** Let `I` have at least two elements, and let the masses be units. At
most one normalized matrix with given exponents commutes with `Q^{ab}` for all `a ≠ b`. -/
theorem eq_of_twoKindCharge [Nontrivial I] (hm : ∀ i, IsUnit (m i)) {lam : Fin n → R}
    {A B : Matrix (Fin n → I) (Fin n → I) (MultivarPsiDO n R)} (hA : IsNormalizedMatrix A) (hB : IsNormalizedMatrix B)
    (h : ∀ a b, a ≠ b → MatrixCommutesWith (twoKindCharge m ε s a b) lam A)
    (h' : ∀ a b, a ≠ b → MatrixCommutesWith (twoKindCharge m ε s a b) lam B) : A = B := by
  simp only [← superTwoKindCharge_even] at h h'
  exact eq_of_superTwoKindCharge hm hA hB h h'

/-- **Uniqueness for the Hamiltonian.** Let the masses be units. At most one normalized matrix with given exponents
commutes with the spin Calogero Hamiltonian. Here `I` can have any number of elements. -/
theorem eq_of_twoKindCalogero (hm : ∀ i, IsUnit (m i)) {lam : Fin n → R}
    {A B : Matrix (Fin n → I) (Fin n → I) (MultivarPsiDO n R)} (hA : IsNormalizedMatrix A) (hB : IsNormalizedMatrix B)
    (h : MatrixCommutesWith (twoKindCalogero m ε w s) lam A) (h' : MatrixCommutesWith (twoKindCalogero m ε w s) lam B) :
    A = B :=
  eq_of_matrixCommutesWith hm (twoKindPotential ε w s) hA hB h h'

end VertexAlgebraTools
