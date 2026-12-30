module

public import VertexAlgebraTools.DifferentialOperators.MatrixKernels
public import VertexAlgebraTools.DifferentialOperators.TwoKinds

/-!
# Matrices of functions of pairs of points

This file continues `VertexAlgebraTools.DifferentialOperators.MatrixKernels`. It is about matrices of functions of `n`
pairs of points

`G(x, x') = ∏ᵢ (x'ᵢ - xᵢ)^{-1-λᵢ} ∑ₛ Kₛ(x) ∏ᵢ (x'ᵢ - xᵢ)^{sᵢ}`

that satisfy `H_x G = G H_{x'}` for an operator `H = ∑ᵢ eᵢ∂ᵢ² - W` with a matrix `W` of functions.

* `IsNormalizedPairMatrix`: `K₀` is the identity matrix, and the matrix elements of `Kₛ` are homogeneous polynomials of
  degree `|s|` in the inverse differences `1/(xᵢ - xⱼ)`.
* `eq_of_isMatrixPairSolution`: **at most one normalized matrix solves the equation**, if the `eᵢ` and all numbers
  `1 + λᵢ - m`, `m = 0, 1, 2, …`, are units.
* `isMatrixPairSolution_of_projections`: if `W` is a combination of commuting projections with functions as
  coefficients, solutions of the scalar equations for these functions give a solution of the matrix equation.

*Source.* For functions without spin that intertwine two representations of an algebra which contains the Hamiltonian
the uniqueness is stated in D. Gaiotto and K. Zeng, arXiv:2603.08783v2, Section 3.3, after (3.26).
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open PsiDS Calogero

variable {R : Type*} [CommRing R] {n : ℕ} {m : Type*} [DecidableEq m]

/-! ### Normalized matrices of functions -/

/-- **Normalized matrices of functions of pairs of points.** The matrix
`∏ᵢ (x'ᵢ - xᵢ)^{-1-λᵢ} ∑ₛ Kₛ(x) ∏ᵢ (x'ᵢ - xᵢ)^{sᵢ}` is normalized if `K₀` is the identity matrix, and the matrix
elements of `Kₛ` are homogeneous polynomials of degree `s₀ + ⋯ + s_{n-1}` in the inverse differences `1/(xᵢ - xⱼ)`. -/
structure IsNormalizedPairMatrix (K : (Fin n → ℕ) → Matrix m m (ConfigRing n R)) : Prop where
  /-- The leading coefficient is the identity matrix. -/
  leading : K 0 = 1
  /-- The coefficients are homogeneous polynomials in the inverse differences. -/
  mem : ∀ s x y, K s x y ∈ invSpan R n ^ natWeight s

/-- The operator with a normalized kernel is normalized. -/
theorem IsNormalizedPairMatrix.isNormalizedMatrix {K : (Fin n → ℕ) → Matrix m m (ConfigRing n R)}
    (h : IsNormalizedPairMatrix K) (lam : Fin n → R) :
    IsNormalizedMatrix (fun x y => ofFam fun s => multiDescPoch lam s • K s x y) where
  nonPos _ _ := nonPos_ofFam _
  leading x y := by rw [coeffFam_ofFam, multiDescPoch_zero, one_smul, h.leading, Matrix.one_apply]
  mem x y s := by rw [coeffFam_ofFam]; exact Submodule.smul_mem _ _ (h.mem s x y)

omit [DecidableEq m] in
/-- If all `1 + λᵢ - m`, `m ∈ ℕ`, are units, the operator determines its kernel. -/
theorem eq_of_ofFam_eq {lam : Fin n → R} (h0 : ∀ i (m : ℕ), IsUnit (1 + lam i - m))
    {K K' : (Fin n → ℕ) → Matrix m m (ConfigRing n R)} (h : (fun x y => ofFam fun s => multiDescPoch lam s • K s x y) =
      fun x y => ofFam fun s => multiDescPoch lam s • K' s x y) : K = K' := funext fun s => Matrix.ext fun x y => by
  refine (isUnit_multiDescPoch h0 s).smul_left_cancel.mp ?_
  have h2 := congrArg (fun A => coeffFam A s) (congrFun (congrFun h x) y)
  simpa only [coeffFam_ofFam] using h2

variable [Algebra ℚ R] [Fintype m]

/-- **Uniqueness.** Let the `eᵢ` and all numbers `1 + λᵢ - m`, `m = 0, 1, 2, …`, be units, and let `W` be any matrix of
functions. At most one normalized matrix `G(x, x')` with the exponents `λ₀, …, λ_{n-1}` satisfies `H_x G = G H_{x'}` for
`H = ∑ᵢ eᵢ∂ᵢ² - W`. -/
theorem eq_of_isMatrixPairSolution {e lam : Fin n → R} (he : ∀ i, IsUnit (e i))
    (h0 : ∀ i (m : ℕ), IsUnit (1 + lam i - m)) {W : Matrix m m (ConfigRing n R)}
    {K K' : (Fin n → ℕ) → Matrix m m (ConfigRing n R)} (hK : IsNormalizedPairMatrix K) (hK' : IsNormalizedPairMatrix K')
    (h : IsMatrixPairSolution e W lam K) (h' : IsMatrixPairSolution e W lam K') : K = K' :=
  eq_of_ofFam_eq h0 (eq_of_matrixCommutesWith he W (hK.isNormalizedMatrix lam) (hK'.isNormalizedMatrix lam)
    ((matrixCommutesWith_ofFam_iff h0).mpr h) ((matrixCommutesWith_ofFam_iff h0).mpr h'))

/-! ### Reduction to scalar functions -/

omit [Algebra ℚ R] [DecidableEq m] [Fintype m] in
/-- The multiplication by a combination of functions of `x`. -/
theorem mulUnprimed_sum_smul {κ : Type*} [Fintype κ] (r : κ → R) (w : κ → ConfigRing n R) (G : PairFunction n R) :
    mulUnprimed (∑ a, r a • w a) G = ∑ a, r a • mulUnprimed (w a) G := funext fun s => by
  rw [Finset.sum_apply]
  change (∑ a, r a • w a) * G s = ∑ a, r a • (w a * G s)
  simp only [Finset.sum_mul, smul_mul_assoc]

omit [DecidableEq m] [Fintype m] in
/-- The multiplication by a combination of functions of `x'`. -/
theorem mulPrimed_sum_smul {κ : Type*} [Fintype κ] (r : κ → R) (w : κ → ConfigRing n R) (G : PairFunction n R) :
    mulPrimed (∑ a, r a • w a) G = ∑ a, r a • mulPrimed (w a) G := funext fun s => by
  simp only [Finset.sum_apply, Pi.smul_apply, mulPrimed, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
    Finset.sum_mul, Finset.smul_sum, smul_mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r' _ => smul_comm _ _ _

omit [DecidableEq m] in
/-- **Commuting projections.** Let the constant matrices `π_a`, `a ∈ κ`, satisfy `π_a² = π_a` and `π_a π_b = 0` for
`a ≠ b`. Let `W = ∑_a π_a w_a` and `Kₛ = ∑_a π_a k_{a,s}` for scalar functions `w_a` and `k_{a,s}`. If for every `a` the
scalar function with the coefficients `k_{a,s}` solves the equation with the potential `w_a`, then the matrix with the
coefficients `Kₛ` solves `H_x G = G H_{x'}` for `H = ∑ᵢ eᵢ∂ᵢ² - W`. -/
theorem isMatrixPairSolution_of_projections {κ : Type*} [Fintype κ] [DecidableEq κ] {e lam : Fin n → R}
    {c : κ → Fin n → Fin n → R} {k : κ → (Fin n → ℕ) → ConfigRing n R} (hk : ∀ a, IsPairSolution e (c a) lam (k a))
    {π : κ → Matrix m m R} (hπ : ∀ a b, π a * π b = if a = b then π a else 0) :
    IsMatrixPairSolution e (fun x y => ∑ a, π a x y • potential (c a)) lam fun s x y => ∑ a, π a x y • k a s := by
  have hG (x y : m) : (pairFunction fun s => ∑ a, π a x y • k a s) = ∑ a, π a x y • pairFunction (k a) :=
    funext fun s => by
      rw [Finset.sum_apply]
      simp only [pairFunction, Pi.smul_apply]
      split_ifs
      · rfl
      · simp only [smul_zero, Finset.sum_const_zero]
  have hL (M : κ → Module.End R (PairFunction n R)) (g : κ → PairFunction n R) (x y : m) :
      ∑ z, ∑ a, π a x z • M a (∑ b, π b z y • g b) = ∑ a, π a x y • M a (g a) := by
    simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Matrix.mul_apply, hπ, apply_ite (fun N : Matrix m m R => N x y), Matrix.zero_apply,
      ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hR (M : κ → Module.End R (PairFunction n R)) (g : κ → PairFunction n R) (x y : m) :
      ∑ z, ∑ a, π a z y • M a (∑ b, π b x z • g b) = ∑ a, π a x y • M a (g a) := by
    simp only [map_sum, map_smul, Finset.smul_sum, smul_smul, mul_comm (π _ _ y)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Matrix.mul_apply, hπ, apply_ite (fun N : Matrix m m R => N x y), Matrix.zero_apply,
      ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hD (D : Module.End R (PairFunction n R)) (x y : m) :
      D (∑ a, π a x y • pairFunction (k a)) = ∑ a, π a x y • D (pairFunction (k a)) := by
    simp only [map_sum, map_smul]
  refine funext fun x => funext fun y => ?_
  have h1 : ∑ a, π a x y • hamiltonianUnprimed e (c a) lam (pairFunction (k a)) =
      ∑ a, π a x y • hamiltonianPrimed e (c a) lam (pairFunction (k a)) :=
    Finset.sum_congr rfl fun a _ => congrArg _ (hk a)
  have hL' := hL (fun a => mulUnprimed (potential (c a))) (fun a => pairFunction (k a)) x y
  have hR' := hR (fun a => mulPrimed (potential (c a))) (fun a => pairFunction (k a)) x y
  simp only [secondOrderLeft, secondOrderRight, hG, mulUnprimed_sum_smul, mulPrimed_sum_smul]
  rw [hL', hR']
  simp only [hD]
  simp only [hamiltonianUnprimed, hamiltonianPrimed, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_sub, Finset.sum_sub_distrib, Finset.smul_sum] at h1
  have h2 (D : Fin n → Module.End R (PairFunction n R)) :
      ∑ i, e i • ∑ a, π a x y • D i (pairFunction (k a)) = ∑ a, ∑ i, π a x y • e i • D i (pairFunction (k a)) := by
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  rw [h2, h2]
  exact h1

end VertexAlgebraTools
