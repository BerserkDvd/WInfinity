module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.Module.BigOperators

/-!
# Constant matrices, and matrices with entries in a module

Let `R` be a commutative ring and `V` a module over `R`. In this file a *constant matrix* is a matrix with entries in
`R`, and a *matrix of vectors* is a family `B_{fg}` of elements of `V`, for example of fields with two indices. All
index sets over which a sum is taken are finite.

* `dl R a b`: **the Kronecker symbol** `δ_{ab}` with values in `R`, and the rules for sums with it. For the matrix units
  `E_ab` this gives `E_ab E_cd = δ_bc E_ad` (`single_mul_single`) and `tr E_ab = δ_ab` (`trace_single`).
* `constMul X B` and `mulConst B X`: **the products** `X B` and `B X` of a constant matrix with a matrix of vectors.
  They are associative: `(Y Z) B = Y (Z B)`, `B (Y Z) = (B Y) Z` and `Y (B Z) = (Y B) Z` (`constMul_mul`,
  `mulConst_mul`, `constMul_mulConst`). As linear maps in `B` they are `matrixMulLeft X` and `matrixMulRight X`, and
  `onEntries A` applies a linear map `A` to all entries.
* `traceMul Z B`: **the trace** `tr (Z B)`. It has the usual properties `tr (Z (Y B)) = tr ((Z Y) B)` and
  `tr (Z (B Y)) = tr ((Y Z) B)` (`traceMul_constMul`, `traceMul_mulConst`).
* `scalarMat x`: the matrix `x · 1` for a vector `x`. It commutes with constant matrices (`constMul_scalarMat`), and
  `tr (Z (x · 1)) = tr(Z) x` (`traceMul_scalarMat`).
* `IsIrreducibleSpin`: **the matrices of an irreducible representation of `𝔤𝔩(I)`**. These are matrices `X^{ab}`,
  `a, b ∈ I`, with the commutation relations `[X^{ab}, X^{cd}] = δ_ad X^{cb} - δ_cb X^{ad}` and with the trace form
  `tr (X^{ab} X^{cd}) = ζ δ_ad δ_cb + η δ_ab δ_cd`, where `ζ` is a unit, such that the `X^{ab}` with `a ≠ b` generate
  the algebra of all matrices. Examples are `X^{ab} = E_ba + κ δ_ab` and `X^{ab} = -E_ab + κ δ_ab`, for `|I| ≥ 2` and
  any number `κ`.
* `IsIrreducibleSpin.eq_scalarMat`: **Schur's lemma** for a matrix of vectors: if `B` commutes with the `X^{ab}`,
  `a ≠ b`, then `B = x · 1` with an element `x` of the module.

*Proof of Schur's lemma.* The constant matrices `Y` with `Y B = B Y` form an algebra. It contains the `X^{ab}` with
`a ≠ b`, so it contains all matrices. For the matrix units the equation says that `B` is a multiple of the identity.

For a column of vectors, `X B` is the action of matrices on the powers of a module in
`Mathlib.LinearAlgebra.Matrix.Module`. Operators that act on a family of vectors by matrices are in
`VertexAlgebraTools.Algebra.MatrixActions`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

/-! ### The Kronecker symbol -/

section Delta

variable (R : Type*) [CommRing R] {I : Type*} [DecidableEq I]

/-- The Kronecker symbol with values in `R`. -/
def dl (a b : I) : R := if a = b then 1 else 0

variable {R}

/-- The Kronecker symbol of equal indices is one. -/
@[simp] theorem dl_self (a : I) : dl R a a = 1 := ite_eq_left rfl

/-- The Kronecker symbol of different indices is zero. -/
theorem dl_ne {a b : I} (h : a ≠ b) : dl R a b = 0 := ite_eq_right h

/-- The Kronecker symbol is symmetric. -/
theorem dl_comm (a b : I) : dl R a b = dl R b a := by simp only [dl, eq_comm]

/-- A sum with a Kronecker symbol has one term. -/
theorem sum_dl_smul {M : Type*} [AddCommGroup M] [Module R M] [Fintype I] (a : I) (f : I → M) :
    ∑ e, dl R a e • f e = f a := by
  rw [Finset.sum_eq_single a (fun e _ h => by rw [dl_ne (Ne.symm h), zero_smul]) fun h => absurd (Finset.mem_univ a) h,
    dl_self, one_smul]

/-- A sum with a Kronecker symbol has one term. -/
theorem sum_dl_smul' {M : Type*} [AddCommGroup M] [Module R M] [Fintype I] (a : I) (f : I → M) :
    ∑ e, dl R e a • f e = f a := by
  simp only [dl_comm _ a, sum_dl_smul]

/-- A sum over the diagonal. -/
theorem sum_dl_self {M : Type*} [AddCommGroup M] [Module R M] [Fintype I] (x : M) :
    ∑ e : I, dl R e e • x = (Fintype.card I : R) • x := by
  simp only [dl_self, one_smul, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]

/-- A ring homomorphism preserves the Kronecker symbol. -/
theorem map_dl {S : Type*} [CommRing S] (f : R →+* S) (a b : I) : f (dl R a b) = dl S a b := by
  rw [dl, dl]; split_ifs <;> simp

/-- An injective map preserves the Kronecker symbol. -/
theorem dl_embedding {J : Type*} [DecidableEq J] (ι : J ↪ I) (a b : J) : dl R (ι a) (ι b) = dl R a b := by
  simp only [dl, ι.apply_eq_iff_eq]

/-- **The product of two matrix units**, with coefficients: `(r E_ab)(s E_cd) = δ_bc rs E_ad`. -/
theorem single_mul_single [Fintype I] (a b c d : I) (r s : R) :
    Matrix.single a b r * Matrix.single c d s = dl R b c • Matrix.single a d (r * s) := by
  by_cases h : b = c
  · subst h; rw [Matrix.single_mul_single_same, dl_self, one_smul]
  · rw [Matrix.single_mul_single_of_ne _ _ _ _ h, dl_ne h, zero_smul]

/-- **The trace of a matrix unit**, with a coefficient: `tr (r E_ab) = r δ_ab`. -/
theorem trace_single [Fintype I] (a b : I) (r : R) : (Matrix.single a b r).trace = r * dl R a b := by
  by_cases h : a = b
  · subst h; rw [Matrix.trace_single_eq_same, dl_self, mul_one]
  · rw [Matrix.trace_single_eq_of_ne _ _ _ h, dl_ne h, mul_zero]

end Delta

/-! ### Products of constant matrices and matrices of vectors -/

section Products

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {I J K L : Type*}

/-- The product `X B` of a constant matrix and a matrix of vectors. -/
def constMul [Fintype J] (X : Matrix I J R) (B : J → K → V) (c : I) (d : K) : V := ∑ f, X c f • B f d

/-- The product `B X` of a matrix of vectors and a constant matrix. -/
def mulConst [Fintype J] (B : I → J → V) (X : Matrix J K R) (c : I) (d : K) : V := ∑ f, X f d • B c f

variable (V K) in
/-- The product `X B` as a linear map in `B`. -/
def matrixMulLeft [Fintype J] (X : Matrix I J R) : (J → K → V) →ₗ[R] I → K → V where
  toFun := constMul X
  map_add' B B' := by ext c d; simp only [constMul, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' r B := by ext c d; simp only [constMul, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_comm r]

variable (V I) in
/-- The product `B X` as a linear map in `B`. -/
def matrixMulRight [Fintype J] (X : Matrix J K R) : (I → J → V) →ₗ[R] I → K → V where
  toFun B := mulConst B X
  map_add' B B' := by ext c d; simp only [mulConst, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' r B := by ext c d; simp only [mulConst, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_comm r]

/-- The entries of the product `X B`. -/
@[simp] theorem matrixMulLeft_apply [Fintype J] (X : Matrix I J R) (B : J → K → V) (c : I) (d : K) :
    matrixMulLeft V K X B c d = ∑ f, X c f • B f d := rfl

/-- The entries of the product `B X`. -/
@[simp] theorem matrixMulRight_apply [Fintype J] (X : Matrix J K R) (B : I → J → V) (c : I) (d : K) :
    matrixMulRight V I X B c d = ∑ f, X f d • B c f := rfl

variable (I J) in
/-- The application of a linear map to all entries of a matrix of vectors. -/
def onEntries {W : Type*} [AddCommGroup W] [Module R W] (A : V →ₗ[R] W) : (I → J → V) →ₗ[R] I → J → W :=
  (A.compLeft J).compLeft I

/-- The entries of a matrix of vectors after the application of a linear map. -/
@[simp] theorem onEntries_apply {W : Type*} [AddCommGroup W] [Module R W] (A : V →ₗ[R] W) (B : I → J → V) (c : I)
    (d : J) : onEntries I J A B c d = A (B c d) := rfl

section Rules

variable [Fintype J] (B : J → K → V) (B' : I → J → V) (c : I) (d : K)

/-- `(X + Y) B = X B + Y B`. -/
theorem constMul_add (X Y : Matrix I J R) : constMul (X + Y) B c d = constMul X B c d + constMul Y B c d := by
  simp only [constMul, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

/-- `B (X + Y) = B X + B Y`. -/
theorem mulConst_add (X Y : Matrix J K R) : mulConst B' (X + Y) c d = mulConst B' X c d + mulConst B' Y c d := by
  simp only [mulConst, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

/-- `(-X) B = -(X B)`. -/
theorem constMul_neg (X : Matrix I J R) : constMul (-X) B c d = -constMul X B c d := by
  simp only [constMul, Matrix.neg_apply, neg_smul, Finset.sum_neg_distrib]

/-- `B (-X) = -(B X)`. -/
theorem mulConst_neg (X : Matrix J K R) : mulConst B' (-X) c d = -mulConst B' X c d := by
  simp only [mulConst, Matrix.neg_apply, neg_smul, Finset.sum_neg_distrib]

/-- Linear maps, for example homomorphisms of vertex algebras, commute with the multiplication by a constant matrix from
the left. -/
theorem map_constMul {W T : Type*} [AddCommGroup W] [Module R W] [FunLike T V W] [LinearMapClass T R V W] (φ : T)
    (X : Matrix I J R) : φ (constMul X B c d) = constMul X (fun f g => φ (B f g)) c d := by
  simp only [constMul, map_sum, map_smul]

/-- Linear maps, for example homomorphisms of vertex algebras, commute with the multiplication by a constant matrix from
the right. -/
theorem map_mulConst {W T : Type*} [AddCommGroup W] [Module R W] [FunLike T V W] [LinearMapClass T R V W] (φ : T)
    (X : Matrix J K R) : φ (mulConst B' X c d) = mulConst (fun f g => φ (B' f g)) X c d := by
  simp only [mulConst, map_sum, map_smul]

/-- `(Y Z) B = Y (Z B)`. -/
theorem constMul_mul [Fintype L] (Y : Matrix I L R) (Z : Matrix L J R) (B : J → K → V) :
    constMul (Y * Z) B = constMul Y (constMul Z B) := by
  funext f g
  simp only [constMul, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

/-- `B (Y Z) = (B Y) Z`. -/
theorem mulConst_mul [Fintype L] (Y : Matrix J L R) (Z : Matrix L K R) (B : I → J → V) :
    mulConst B (Y * Z) = mulConst (mulConst B Y) Z := by
  funext f g
  simp only [mulConst, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [mul_comm]

/-- `Y (B Z) = (Y B) Z`. -/
theorem constMul_mulConst [Fintype L] (Y : Matrix I J R) (Z : Matrix L K R) (B : J → L → V) :
    constMul Y (mulConst B Z) = mulConst (constMul Y B) Z := by
  funext f g
  simp only [constMul, mulConst, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => smul_comm _ _ _

end Rules

/-- The product of a matrix unit with a matrix of vectors: `(E_ab B)_{cd} = δ_ca B_{bd}`. -/
theorem constMul_single [DecidableEq I] [Fintype J] [DecidableEq J] (B : J → K → V) (c : I) (d : K) (a : I) (b : J) :
    constMul (Matrix.single a b (1 : R)) B c d = dl R c a • B b d := by
  rw [constMul, Finset.sum_eq_single_of_mem b (Finset.mem_univ b) fun f _ hf => by
    rw [Matrix.single_apply_of_col_ne _ _ hf.symm, zero_smul], dl_comm, Matrix.single_apply]
  simp only [and_true, dl]

/-- The product of a matrix of vectors with a matrix unit: `(B E_ab)_{cd} = δ_bd B_{ca}`. -/
theorem mulConst_single [Fintype J] [DecidableEq J] [DecidableEq K] (B : I → J → V) (c : I) (d : K) (a : J) (b : K) :
    mulConst B (Matrix.single a b (1 : R)) c d = dl R b d • B c a := by
  rw [mulConst, Finset.sum_eq_single_of_mem a (Finset.mem_univ a) fun f _ hf => by
    rw [Matrix.single_apply_of_row_ne hf.symm, zero_smul], Matrix.single_apply]
  simp only [true_and, dl]

/-- The product of a multiple of the identity matrix with a matrix of vectors. -/
theorem constMul_smul_one [Fintype I] [DecidableEq I] (B : I → K → V) (c : I) (d : K) (r : R) :
    constMul (r • (1 : Matrix I I R)) B c d = r • B c d := by
  rw [constMul, Finset.sum_eq_single_of_mem c (Finset.mem_univ c) fun f _ hf => by
    rw [Matrix.smul_apply, Matrix.one_apply_ne hf.symm, smul_zero, zero_smul], Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one]

/-- The product of a matrix of vectors with a multiple of the identity matrix. -/
theorem mulConst_smul_one [Fintype K] [DecidableEq K] (B : I → K → V) (c : I) (d : K) (r : R) :
    mulConst B (r • (1 : Matrix K K R)) c d = r • B c d := by
  rw [mulConst, Finset.sum_eq_single_of_mem d (Finset.mem_univ d) fun f _ hf => by
    rw [Matrix.smul_apply, Matrix.one_apply_ne hf, smul_zero, zero_smul], Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one]

end Products

/-! ### Traces with constant matrices -/

section Trace

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {F G H : Type*} [Fintype F] [Fintype G]

/-- **The trace** `tr (Z B)` of the product of a constant matrix `Z` and a matrix `B` with entries in a module. It is
linear in both arguments. -/
def traceMul : Matrix F G R →ₗ[R] (G → F → V) →ₗ[R] V :=
  LinearMap.mk₂ R (fun Z B => ∑ f, constMul Z B f f)
    (fun Z Z' B => by simp only [constMul, Matrix.add_apply, add_smul, Finset.sum_add_distrib])
    (fun r Z B => by simp only [constMul, Matrix.smul_apply, smul_assoc, Finset.smul_sum])
    (fun Z B B' => by simp only [constMul, Pi.add_apply, smul_add, Finset.sum_add_distrib])
    fun r Z B => by simp only [constMul, Pi.smul_apply, Finset.smul_sum, smul_comm r]

/-- The trace as a sum of diagonal entries. -/
theorem traceMul_apply (Z : Matrix F G R) (B : G → F → V) : traceMul Z B = ∑ f, constMul Z B f f := rfl

/-- A linear map commutes with the trace. -/
theorem map_traceMul {W : Type*} [AddCommGroup W] [Module R W] (T : V →ₗ[R] W) (Z : Matrix F G R) (B : G → F → V) :
    T (traceMul Z B) = traceMul Z fun f g => T (B f g) := by
  simp only [traceMul_apply, map_sum, map_constMul]

/-- `tr (Z (Y B)) = tr ((Z Y) B)`. -/
theorem traceMul_constMul [Fintype H] (Z : Matrix F G R) (Y : Matrix G H R) (B : H → F → V) :
    traceMul Z (constMul Y B) = traceMul (Z * Y) B := by
  rw [traceMul_apply, traceMul_apply, constMul_mul]

/-- `tr (Z (B Y)) = tr ((Y Z) B)`. -/
theorem traceMul_mulConst [Fintype H] (Z : Matrix F G R) (Y : Matrix H F R) (B : G → H → V) :
    traceMul Z (mulConst B Y) = traceMul (Y * Z) B := by
  rw [traceMul_apply, traceMul_apply, constMul_mulConst, constMul_mul]
  exact Finset.sum_comm

/-- The trace with a matrix unit is an entry: `tr (E_ab B) = B_{ba}`. -/
theorem traceMul_single [DecidableEq F] [DecidableEq G] (a : F) (b : G) (B : G → F → V) :
    traceMul (Matrix.single a b (1 : R)) B = B b a := by
  simp only [traceMul_apply, constMul_single, sum_dl_smul']

end Trace

/-! ### Multiples of the identity matrix -/

section Scalar

variable {V F : Type*} [AddCommGroup V] [DecidableEq F]

/-- The multiple `x · 1` of the identity matrix, for a vector `x` of a module. -/
def scalarMat (x : V) (f g : F) : V := if f = g then x else 0

variable {R : Type*} [CommRing R] [Module R V] [Fintype F]

/-- `tr (Z (x · 1)) = tr(Z) x`. -/
theorem traceMul_scalarMat (Z : Matrix F F R) (x : V) : traceMul Z (scalarMat x) = Z.trace • x := by
  simp only [traceMul_apply, constMul, scalarMat, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Matrix.trace, Matrix.diag_apply, Finset.sum_smul]

/-- Constant matrices commute with the multiples of the identity matrix. -/
theorem constMul_scalarMat (Y : Matrix F F R) (x : V) : constMul Y (scalarMat x) = mulConst (scalarMat x) Y := by
  funext f g
  simp only [constMul, mulConst, scalarMat, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

end Scalar

/-! ### The matrices of an irreducible representation -/

section Spin

variable {R : Type*} [CommRing R] {I F : Type*} [DecidableEq I] [Fintype F] [DecidableEq F]

/-- **The matrices of an irreducible spin**, that is, of an irreducible representation of `𝔤𝔩(I)`: matrices `X^{ab}`,
`a, b ∈ I`, with

`[X^{ab}, X^{cd}] = δ_ad X^{cb} - δ_cb X^{ad}`,   `tr (X^{ab} X^{cd}) = ζ δ_ad δ_cb + η δ_ab δ_cd`,

where `ζ` is a unit, such that the `X^{ab}` with `a ≠ b` generate the algebra of all matrices. If `I` has at least two
elements, the one-dimensional representations are excluded, because for them `ζ = 0`. -/
structure IsIrreducibleSpin (ζ η : R) (X : I → I → Matrix F F R) : Prop where
  /-- The commutation relations. -/
  comm : ∀ a b c d, X a b * X c d - X c d * X a b = dl R a d • X c b - dl R c b • X a d
  /-- The trace form. -/
  trace_mul : ∀ a b c d, (X a b * X c d).trace = ζ * (dl R a d * dl R c b) + η * (dl R a b * dl R c d)
  /-- The number `ζ` is a unit. -/
  isUnit : IsUnit ζ
  /-- The matrices with `a ≠ b` generate all matrices. -/
  adjoin : Algebra.adjoin R {Y | ∃ a b, a ≠ b ∧ X a b = Y} = ⊤

namespace IsIrreducibleSpin

variable {ζ η : R} {X : I → I → Matrix F F R} (hX : IsIrreducibleSpin ζ η X)
include hX

/-- `[X^{ba}, X^{ab}] = X^{aa} - X^{bb}`. -/
theorem comm_swap (a b : I) : X b a * X a b - X a b * X b a = X a a - X b b := by
  rw [hX.comm, dl_self, dl_self, one_smul, one_smul]

/-- `[X^{aa}, X^{ba}] = X^{ba}` for `a ≠ b`. -/
theorem comm_diag {a b : I} (hab : a ≠ b) : X a a * X b a - X b a * X a a = X b a := by
  rw [hX.comm, dl_self, dl_ne hab.symm, one_smul, zero_smul, sub_zero]

/-- `X^{ap} X^{ab} = X^{ab} X^{ap} - δ_ap X^{ab}` for `a ≠ b`. -/
theorem mul_row {a b : I} (hab : a ≠ b) (p : I) : X a p * X a b = X a b * X a p - dl R a p • X a b := by
  have h := hX.comm a p a b
  rw [dl_ne hab, zero_smul, zero_sub] at h
  rw [sub_eq_iff_eq_add'.mp h, sub_eq_add_neg]

/-- `X^{pb} X^{ab} = X^{ab} X^{pb} + δ_pb X^{ab}` for `a ≠ b`. -/
theorem mul_col {a b : I} (hab : a ≠ b) (p : I) : X p b * X a b = X a b * X p b + dl R p b • X a b := by
  have h := hX.comm p b a b
  rw [dl_ne hab, zero_smul, sub_zero] at h
  exact sub_eq_iff_eq_add'.mp h

/-- All matrices `X^{ab}` together also generate the algebra of all matrices. -/
theorem adjoin_range : Algebra.adjoin R (Set.range fun p : I × I => X p.1 p.2) = ⊤ :=
  top_unique (hX.adjoin ▸ Algebra.adjoin_mono (by rintro _ ⟨a, b, -, rfl⟩; exact ⟨(a, b), rfl⟩))

/-- The matrices off the diagonal have trace zero, and the diagonal ones have the same trace. -/
theorem trace_eq (a b c : I) : (X a b).trace = dl R a b * (X c c).trace := by
  by_cases hab : a = b
  · subst hab
    have h := congrArg Matrix.trace (hX.comm_swap a c)
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, Matrix.trace_sub, eq_comm, sub_eq_zero] at h
    rw [dl_self, one_mul, h]
  · have h := congrArg Matrix.trace (hX.comm_diag (Ne.symm hab))
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self] at h
    rw [dl_ne hab, zero_mul, ← h]

/-- **Schur's lemma**: a matrix with entries in a module that commutes with the matrices `X^{ab}`, `a ≠ b`, is a
multiple of the identity matrix. -/
theorem eq_scalarMat {V : Type*} [AddCommGroup V] [Module R V] {B : F → F → V}
    (h : ∀ a b, a ≠ b → constMul (X a b) B = mulConst B (X a b)) (f₀ : F) : B = scalarMat (B f₀ f₀) := by
  have h1 : ∀ Y : Matrix F F R, constMul Y B = mulConst B Y := fun Y => by
    have hY : Y ∈ Algebra.adjoin R {Y | ∃ a b, a ≠ b ∧ X a b = Y} := hX.adjoin ▸ Algebra.mem_top
    induction hY using Algebra.adjoin_induction with
    | mem Y hY =>
      obtain ⟨a, b, hab, rfl⟩ := hY
      exact h a b hab
    | algebraMap r =>
      funext f g
      rw [Algebra.algebraMap_eq_smul_one, constMul_smul_one, mulConst_smul_one]
    | add Y Z _ _ hY hZ =>
      funext f g
      rw [constMul_add, mulConst_add, hY, hZ]
    | mul Y Z _ _ hY hZ =>
      rw [constMul_mul, hZ, constMul_mulConst, hY, mulConst_mul]
  funext f g
  have h2 := congrFun (congrFun (h1 (Matrix.single f₀ f 1)) f₀) g
  rw [constMul_single, mulConst_single, dl_self, one_smul] at h2
  rw [h2, scalarMat, dl]
  split_ifs <;> simp

end IsIrreducibleSpin

end Spin

end VertexAlgebraTools
