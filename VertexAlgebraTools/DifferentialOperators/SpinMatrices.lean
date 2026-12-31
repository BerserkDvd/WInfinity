module

public import VertexAlgebraTools.Algebra.PassingSigns
public import VertexAlgebraTools.DifferentialOperators.SpinKinds
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic.LinearCombination

/-!
# Matrix units on a tensor product

Let `I` and `ι` be finite sets and `E` a ring. The matrices with rows and columns in `I^ι` act on the tensor product of
copies of `E^I`, one for every point `i ∈ ι`.

* `unitAt E i a b` is the matrix unit `E_ab^{(i)}` in the factor for the point `i`. The matrix units at one point have
  the relations of matrix units (`unitAt_mul_unitAt_same`, `sum_unitAt`), and those at different points commute
  (`unitAt_mul_unitAt_comm`). `siteMatrix i M` is a matrix `M` in this factor.
* `spinUnit E s i a b` is `E_ab^{(i)}` if `s i` is true, and `-E_ba^{(i)}` otherwise: the fundamental representation of
  `𝔤𝔩(I)` at the points with `s i = true`, and its dual at the other points (`isFundamental_spinUnit`,
  `isDual_spinUnit`). Together with derivatives and inverse differences in `E` these matrices form a system of particles
  with spin (`isSpinSystem_spinUnit`).
* The invariant of two spins is the exchange `P_{ij}` of the matrix indices for the same kind, and minus its partial
  transpose for different kinds (`casimir_spinUnit_same`, `casimir_spinUnit_of_ne`).
* `eq_scalar_of_commute`: a matrix that commutes with all matrix units is a multiple of the identity matrix.

**Even and odd indices.** Let the elements of `I` have the parities `|a| = p a`, and let the points be `0, …, n-1`.

* `superSiteMatrix p i M` is the matrix `M` at the point `i`. If `x` and `y` agree at the other points, its element
  `(x, y)` is `∏_{k > i} (-1)^{(|xᵢ| + |yᵢ|) |xₖ|} M_{xᵢ yᵢ}`, and otherwise it is zero. The sign is that of an
  operator which passes the indices at the points `n-1, …, i+1` (`passSign`). This is a homomorphism of rings in `M`,
  and matrices at different points supercommute (`superSiteMatrix_mul_superSiteMatrix_comm`).
* `superUnitAt E p i a b` is the matrix unit `E_ab^{(i)}` with these signs. The spins `superSpinUnit E p s i a b` are
  `(-1)^{|a|} E_ab^{(i)}` if `s i` is true, and `-(-1)^{|a||b|} E_ba^{(i)}` otherwise. They are the fundamental
  representation of the Lie superalgebra `𝔤𝔩(I)` and its dual (`isSuperFundamental_superSpinUnit`,
  `isSuperDual_superSpinUnit`, `isSuperSpinSystem_superSpinUnit`).
* **The invariants of two spins.** Let `∑ₖ` be the sum over the points between `i` and `j`. For two spins of the same
  kind the invariant is the graded exchange (`superCasimir_superSpinUnit_same`). If `y` arises from `x` by the exchange
  of `xᵢ` and `xⱼ`, its element `(x, y)` is

  `(-1)^{|xᵢ||xⱼ| + (|xᵢ|+|xⱼ|) ∑ₖ |xₖ|}`,

  and otherwise it is zero. For different kinds let `i < j`, and let the spin at `i` be of the first kind and that at
  `j` of the second kind. If `xᵢ = xⱼ = a` and `yᵢ = yⱼ = b`, and if `x` and `y` agree at the other points, the element
  `(x, y)` is

  `-(-1)^{|a| + (|a|+|b|) ∑ₖ |xₖ|}`,

  and otherwise it is zero. If the two kinds are exchanged, the first term `|a|` in the exponent is replaced by `|b|`
  (`superCasimir_superSpinUnit_of_ne`).
* A matrix that commutes with all `E_ab^{(i)}`, `a ≠ b`, or with all spins with `a ≠ b`, is a multiple of the identity
  matrix (`eq_scalar_of_commute_superUnitAt`, `eq_scalar_of_commute_superSpinUnit`). This holds for all parities of at
  least two indices, so also for one even and one odd index.
-/

@[expose] public section

namespace VertexAlgebraTools

open Function (update)

variable {E ι I : Type*} [Ring E] [Fintype ι] [DecidableEq ι] [DecidableEq I]

variable (E) in
/-- **The matrix unit `E_ab^{(i)}` in the tensor factor for the point `i`.** It is a matrix with rows and columns in
`I^ι`. It changes the index `b` at the point `i` to `a`, and it annihilates the basis vectors with another index than
`b` at this point. -/
def unitAt (i : ι) (a b : I) : Matrix (ι → I) (ι → I) E := fun x y => if x i = a ∧ y = update x i b then 1 else 0

/-- The matrix elements of a matrix unit in terms of the column. -/
theorem unitAt_apply' (i : ι) (a b : I) (x y : ι → I) :
    unitAt E i a b x y = if y i = b ∧ x = update y i a then 1 else 0 := by
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨rfl, rfl⟩
    rw [Function.update_self, Function.update_idem, Function.update_eq_self]; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rw [Function.update_self, Function.update_idem, Function.update_eq_self]; exact ⟨rfl, rfl⟩

variable [Fintype I]

/-- A matrix unit acts on the rows of a matrix. -/
theorem unitAt_mul {κ : Type*} (i : ι) (a b : I) (M : Matrix (ι → I) κ E) (x : ι → I) (y : κ) :
    (unitAt E i a b * M) x y = if x i = a then M (update x i b) y else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (update x i b) (Finset.mem_univ _) fun z _ hz => by
    rw [unitAt, ite_eq_right fun h => hz h.2, zero_mul], unitAt]
  by_cases h : x i = a <;> simp [h]

/-- A matrix unit acts on the columns of a matrix. -/
theorem mul_unitAt {κ : Type*} (i : ι) (a b : I) (M : Matrix κ (ι → I) E) (x : κ) (y : ι → I) :
    (M * unitAt E i a b) x y = if y i = b then M x (update y i a) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (update y i a) (Finset.mem_univ _) fun z _ hz => by
    rw [unitAt_apply', ite_eq_right fun h => hz h.2, mul_zero], unitAt_apply']
  by_cases h : y i = b <;> simp [h]

/-- The product of two matrix units at the same point. -/
theorem unitAt_mul_unitAt_same (i : ι) (a b c c' : I) :
    unitAt E i a b * unitAt E i c c' = if b = c then unitAt E i a c' else 0 := by
  ext x y
  rw [unitAt_mul, unitAt, Function.update_self, Function.update_idem]
  by_cases h1 : b = c <;> by_cases h2 : x i = a <;> simp [h1, h2, unitAt]

/-- The matrix units at different points commute. -/
theorem unitAt_mul_unitAt_comm {i j : ι} (hij : i ≠ j) (a b c c' : I) :
    unitAt E i a b * unitAt E j c c' = unitAt E j c c' * unitAt E i a b := by
  ext x y
  rw [unitAt_mul, unitAt_mul, unitAt, unitAt, Function.update_of_ne hij.symm, Function.update_of_ne hij,
    Function.update_comm hij]
  by_cases h1 : x i = a <;> by_cases h2 : x j = c <;> simp [h1, h2]

/-- If the matrix element `(x, y)` of a product `E_ab^{(i)} E_cc'^{(j)}`, `i ≠ j`, is not zero, then `xᵢ = a`, `yᵢ = b`
and `xⱼ = c`. -/
theorem eq_of_unitAt_mul_unitAt_ne_zero {i j : ι} (hij : i ≠ j) {a b c c' : I} {x y : ι → I}
    (h : (unitAt E i a b * unitAt E j c c') x y ≠ 0) : x i = a ∧ y i = b ∧ x j = c := by
  rw [unitAt_mul, unitAt, Function.update_of_ne hij.symm] at h
  split_ifs at h with h1 h2
  · exact ⟨h1, by rw [h2.2, Function.update_of_ne hij, Function.update_self], h2.1⟩
  · exact absurd rfl h
  · exact absurd rfl h

/-- The sum of the diagonal matrix units at one point is the identity matrix. -/
theorem sum_unitAt (i : ι) : ∑ a : I, unitAt E i a a = 1 := by
  ext x y
  rw [Matrix.sum_apply, Finset.sum_eq_single_of_mem (x i) (Finset.mem_univ _) fun a _ ha => by
    rw [unitAt, ite_eq_right fun h => ha h.1.symm], unitAt, Function.update_eq_self, Matrix.one_apply]
  exact if_congr ⟨fun h => h.2.symm, fun h => ⟨rfl, h.symm⟩⟩ rfl rfl

/-- The trace of a diagonal matrix unit is a natural number different from zero, the number of the basis vectors with
the given index at the point `i`. -/
theorem trace_unitAt_self (i : ι) (a : I) : ∃ k : ℕ, k ≠ 0 ∧ Matrix.trace (unitAt E i a a) = k := by
  refine ⟨(Finset.univ.filter fun x : ι → I => x i = a).card, Finset.card_ne_zero.mpr ⟨fun _ => a, by simp⟩, ?_⟩
  rw [Matrix.trace, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.diag_apply, unitAt, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact if_congr ⟨fun h => h.1, fun h => ⟨h, by rw [← h, Function.update_eq_self]⟩⟩ rfl rfl

/-- The trace of the product of two matrix units at different points vanishes, if the first one is not diagonal. -/
theorem trace_unitAt_mul_unitAt {i j : ι} (hij : i ≠ j) {a b : I} (hab : a ≠ b) (c c' : I) :
    Matrix.trace (unitAt E i a b * unitAt E j c c') = 0 := by
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [Matrix.diag_apply, unitAt_mul]
  refine ite_eq_right_iff.mpr fun h1 => ite_eq_right fun h2 => hab ?_
  have h3 := congrFun h2.2 i
  rw [Function.update_of_ne hij, Function.update_self, h1] at h3
  exact h3

/-- The matrix units commute with the multiples of the identity matrix. -/
theorem scalar_commute_unitAt (r : E) (i : ι) (a b : I) : Commute (Matrix.scalar (ι → I) r) (unitAt E i a b) := by
  refine Matrix.ext fun x y => ?_
  rw [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, unitAt]
  split_ifs <;> simp

/-! ### Matrices that act at one point -/

omit [Fintype I] in
/-- **The matrix `M` in the tensor factor for the point `i`.** The matrix units are the case `M = E_ab`
(`unitAt_eq_siteMatrix`). -/
def siteMatrix (i : ι) (M : Matrix I I E) : Matrix (ι → I) (ι → I) E := fun x y =>
  if y = update x i (y i) then M (x i) (y i) else 0

/-- A matrix at the point `i` acts on the rows of a matrix. -/
theorem siteMatrix_mul {κ : Type*} (i : ι) (M : Matrix I I E) (G : Matrix (ι → I) κ E) (x : ι → I) (y : κ) :
    (siteMatrix i M * G) x y = ∑ c, M (x i) c * G (update x i c) y := by
  rw [Matrix.mul_apply]
  refine (Finset.sum_of_injOn (fun c => update x i c) (fun c _ c' _ h => by simpa using congrFun h i)
    (fun c _ => Finset.mem_coe.mpr (Finset.mem_univ _)) (fun z _ hz => ?_) fun c _ => ?_).symm
  · rw [siteMatrix, ite_eq_right, zero_mul]
    exact fun h => hz ⟨z i, Finset.mem_coe.mpr (Finset.mem_univ _), h.symm⟩
  · rw [siteMatrix, Function.update_self, ite_eq_left rfl]

/-- A matrix at the point `i` acts on the columns of a matrix. -/
theorem mul_siteMatrix {κ : Type*} (i : ι) (M : Matrix I I E) (G : Matrix κ (ι → I) E) (x : κ) (y : ι → I) :
    (G * siteMatrix i M) x y = ∑ c, G x (update y i c) * M c (y i) := by
  rw [Matrix.mul_apply]
  refine (Finset.sum_of_injOn (fun c => update y i c) (fun c _ c' _ h => by simpa using congrFun h i)
    (fun c _ => Finset.mem_coe.mpr (Finset.mem_univ _)) (fun z _ hz => ?_) fun c _ => ?_).symm
  · rw [siteMatrix, ite_eq_right, mul_zero]
    exact fun h => hz ⟨z i, Finset.mem_coe.mpr (Finset.mem_univ _), by rw [h]; simp⟩
  · rw [siteMatrix, Function.update_self, Function.update_idem, Function.update_eq_self, ite_eq_left rfl]

omit [Fintype I] in
/-- The matrix units at a point. -/
theorem unitAt_eq_siteMatrix (i : ι) (a b : I) : unitAt E i a b = siteMatrix i (Matrix.single a b 1) := by
  ext x y
  rw [unitAt, siteMatrix, Matrix.single_apply, ← ite_and]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · obtain ⟨rfl, rfl⟩ := h; simp
  · obtain ⟨h1, rfl, h2⟩ := h; exact ⟨rfl, by rw [h2]; exact h1⟩

omit [Fintype I] in
/-- The matrix at one point is additive. -/
theorem siteMatrix_add (i : ι) (M N : Matrix I I E) : siteMatrix i (M + N) = siteMatrix i M + siteMatrix i N := by
  ext x y
  rw [Matrix.add_apply, siteMatrix, siteMatrix, siteMatrix]
  split_ifs <;> simp

omit [Fintype I] in
/-- The negative of a matrix at one point. -/
theorem siteMatrix_neg (i : ι) (M : Matrix I I E) : siteMatrix i (-M) = -siteMatrix i M := by
  ext x y
  rw [Matrix.neg_apply, siteMatrix, siteMatrix]
  split_ifs <;> simp

omit [Fintype I] in
/-- A multiple of a matrix at one point. -/
theorem siteMatrix_smul (i : ι) (r : E) (M : Matrix I I E) : siteMatrix i (r • M) = r • siteMatrix i M := by
  ext x y
  rw [Matrix.smul_apply, siteMatrix, siteMatrix]
  split_ifs <;> simp

omit [Fintype I] in
/-- The identity matrix at one point is the identity matrix. -/
theorem siteMatrix_one (i : ι) : siteMatrix i (1 : Matrix I I E) = 1 := by
  ext x y
  rw [siteMatrix, Matrix.one_apply, Matrix.one_apply, ← ite_and]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · rw [h.1, ← h.2, Function.update_eq_self]
  · subst h; simp

/-- The matrix at one point is multiplicative. -/
theorem siteMatrix_mul_siteMatrix_same (i : ι) (M N : Matrix I I E) :
    siteMatrix i M * siteMatrix i N = siteMatrix i (M * N) := by
  ext x y
  rw [siteMatrix_mul, siteMatrix, Matrix.mul_apply]
  simp only [siteMatrix, Function.update_self, Function.update_idem, mul_ite, mul_zero]
  split_ifs <;> simp

/-! ### Two kinds of spins -/

variable (E) in
/-- **The spins of particles of two kinds**: the matrix unit `E_ab^{(i)}` for `s i = true`, and `-E_ba^{(i)}` for
`s i = false`. -/
def spinUnit (s : ι → Bool) (i : ι) (a b : I) : Matrix (ι → I) (ι → I) E :=
  if s i then unitAt E i a b else -unitAt E i b a

omit [Fintype I] in
/-- The spins are matrices with integer elements, so homomorphisms of rings preserve them. -/
theorem spinUnit_map {E' : Type*} [Ring E'] (f : E →+* E') (s : ι → Bool) (i : ι) (a b : I) :
    (spinUnit E s i a b).map f = spinUnit E' s i a b := by
  have h (a b : I) (x y : ι → I) : f (unitAt E i a b x y) = unitAt E' i a b x y := by
    rw [unitAt, unitAt, apply_ite f, map_one, map_zero]
  ext x y
  unfold spinUnit
  split_ifs
  · exact h a b x y
  · rw [Matrix.map_apply, Matrix.neg_apply, Matrix.neg_apply, map_neg, h]

/-! ### The invariants of two spins -/

variable (E) in
/-- **The exchange `P_{ij}`** of the matrix indices at the points `i` and `j`. -/
def exchangeAt (i j : ι) : Matrix (ι → I) (ι → I) E := fun x y => if y = x ∘ Equiv.swap i j then 1 else 0

variable (E) in
/-- **The partial transpose `P_{ij}^t`** of the exchange in the index at the point `j`. The matrix element `(x, y)` is
one if `x i = x j`, `y i = y j`, and `x` and `y` agree at the other points. Otherwise it is zero. -/
def contractionAt (i j : ι) : Matrix (ι → I) (ι → I) E := fun x y =>
  if x i = x j ∧ y i = y j ∧ ∀ l, l ≠ i → l ≠ j → x l = y l then 1 else 0

omit [Fintype I] in
/-- The exchange is symmetric in the two points. -/
theorem exchangeAt_swap (i j : ι) : exchangeAt (I := I) E i j = exchangeAt E j i := by
  unfold exchangeAt; rw [Equiv.swap_comm]

/-- `P_{ij}² = 1`. -/
theorem exchangeAt_mul_self (i j : ι) : exchangeAt (I := I) E i j * exchangeAt E i j = 1 := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (x ∘ Equiv.swap i j) (Finset.mem_univ _) fun z _ hz => by
    rw [exchangeAt, ite_eq_right hz, zero_mul], exchangeAt, ite_eq_left rfl, one_mul, exchangeAt, Matrix.one_apply]
  refine if_congr ?_ rfl rfl
  rw [Function.comp_assoc, ← Equiv.coe_trans, Equiv.swap_swap, Equiv.coe_refl, Function.comp_id, eq_comm]

omit [Fintype I] in
/-- The partial transpose of the exchange is symmetric in the two points. -/
theorem contractionAt_swap (i j : ι) : contractionAt (I := I) E i j = contractionAt E j i := by
  ext x y
  exact if_congr ⟨fun h => ⟨h.1.symm, h.2.1.symm, fun l hj hi => h.2.2 l hi hj⟩,
    fun h => ⟨h.1.symm, h.2.1.symm, fun l hi hj => h.2.2 l hj hi⟩⟩ rfl rfl

/-- `(P_{ij}^t)² = K P_{ij}^t` for `i ≠ j`, where `K` is the number of elements of `I`. -/
theorem contractionAt_mul_self {i j : ι} (hij : i ≠ j) :
    contractionAt (I := I) E i j * contractionAt E i j = (Fintype.card I : E) • contractionAt E i j := by
  ext x y
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hx : x i = x j
  · -- the vectors `z` that agree with `x` at the other points
    have h1 : ∑ z, contractionAt E i j x z * contractionAt E i j z y =
        ∑ a : I, contractionAt E i j (update (update x i a) j a) y := by
      refine (Finset.sum_of_injOn (fun a : I => update (update x i a) j a) (fun a _ b _ h => ?_)
        (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) (fun z _ hz => ?_) fun a _ => ?_).symm
      · have h2 := congrFun h j
        simpa using h2
      · refine mul_eq_zero_of_left (ite_eq_right fun h2 => hz ⟨z j, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩) _
        funext l
        change update (update x i (z j)) j (z j) l = z l
        by_cases hj : l = j
        · subst hj; exact Function.update_self _ _ _
        by_cases hi : l = i
        · subst hi; rw [Function.update_of_ne hj, Function.update_self, h2.2.1]
        · rw [Function.update_of_ne hj, Function.update_of_ne hi, h2.2.2 l hi hj]
      · have h2 : contractionAt E i j x (update (update x i a) j a) = 1 := ite_eq_left
          ⟨hx, by rw [Function.update_of_ne hij, Function.update_self, Function.update_self], fun l hi hj => by
            rw [Function.update_of_ne hj, Function.update_of_ne hi]⟩
        rw [h2, one_mul]
    have h2 (a : I) : contractionAt E i j (update (update x i a) j a) y = contractionAt E i j x y := by
      refine if_congr ⟨fun h => ⟨hx, h.2.1, fun l hi hj => ?_⟩, fun h => ⟨?_, h.2.1, fun l hi hj => ?_⟩⟩ rfl rfl
      · rw [← h.2.2 l hi hj, Function.update_of_ne hj, Function.update_of_ne hi]
      · rw [Function.update_of_ne hij, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hj, Function.update_of_ne hi, h.2.2 l hi hj]
    rw [h1, Finset.sum_congr rfl fun a _ => h2 a, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · have h (z : ι → I) : contractionAt E i j x z = 0 := ite_eq_right fun h => hx h.1
    simp only [h, zero_mul, Finset.sum_const_zero, mul_zero]

/-- The exchange in terms of the matrix units: `∑_{a,b} E_ab^{(i)} E_ba^{(j)} = P_{ij}`. -/
theorem sum_unitAt_mul_unitAt {i j : ι} (hij : i ≠ j) :
    ∑ a : I, ∑ b, unitAt E i a b * unitAt E j b a = exchangeAt E i j := by
  ext x y
  simp only [Matrix.sum_apply, unitAt_mul, unitAt, Function.update_of_ne hij.symm]
  rw [Finset.sum_eq_single_of_mem (x i) (Finset.mem_univ _) fun a _ ha => Finset.sum_eq_zero fun b _ =>
    ite_eq_right ha.symm, Finset.sum_eq_single_of_mem (x j) (Finset.mem_univ _) fun b _ hb => by
      rw [ite_eq_left rfl, ite_eq_right fun h => hb h.1.symm], ite_eq_left rfl, exchangeAt]
  refine if_congr ?_ rfl rfl
  rw [Equiv.swap_comm, Equiv.comp_swap_eq_update]
  exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

/-- The partial transpose of the exchange in terms of the matrix units: `∑_{a,b} E_ab^{(i)} E_ab^{(j)} = P_{ij}^t`. -/
theorem sum_unitAt_mul_unitAt_transpose {i j : ι} (hij : i ≠ j) :
    ∑ a : I, ∑ b, unitAt E i a b * unitAt E j a b = contractionAt E i j := by
  ext x y
  simp only [Matrix.sum_apply, unitAt_mul, unitAt, Function.update_of_ne hij.symm]
  rw [Finset.sum_eq_single_of_mem (x i) (Finset.mem_univ _) fun a _ ha => Finset.sum_eq_zero fun b _ =>
    ite_eq_right ha.symm, contractionAt]
  simp only [ite_true]
  -- the index `b` is the value of `y` at both points
  rw [Finset.sum_eq_single_of_mem (y i) (Finset.mem_univ _) fun b _ hb => ite_eq_right fun h => hb ?_]
  · refine if_congr ⟨fun h => ⟨h.1.symm, ?_, fun l hi hj => ?_⟩, fun h => ⟨h.1.symm, funext fun l => ?_⟩⟩ rfl rfl
    · have h1 := congrFun h.2 j
      rw [Function.update_self] at h1
      exact h1.symm
    · have h1 := congrFun h.2 l
      rw [Function.update_of_ne hj, Function.update_of_ne hi] at h1
      exact h1.symm
    · by_cases hj : l = j
      · subst hj; rw [Function.update_self, h.2.1]
      by_cases hi : l = i
      · subst hi; rw [Function.update_of_ne hj, Function.update_self]
      · rw [Function.update_of_ne hj, Function.update_of_ne hi, h.2.2 l hi hj]
  · have h1 := congrFun h.2 i
    rw [Function.update_of_ne hij, Function.update_self] at h1
    exact h1.symm

/-- **The invariant of two spins of the same kind** is the exchange: `∑_{a,b} e_ab^{(i)} e_ba^{(j)} = P_{ij}`. -/
theorem casimir_spinUnit_same {s : ι → Bool} {i j : ι} (hij : i ≠ j) (hs : s i = s j) :
    casimir (spinUnit (I := I) E s) i j = exchangeAt E i j := by
  rw [← sum_unitAt_mul_unitAt hij, casimir]
  cases hi : s i
  · simp only [spinUnit, hi, ← hs, Bool.false_eq_true, ite_false, neg_mul_neg]
    exact Finset.sum_comm
  · simp only [spinUnit, hi, ← hs, ite_true]

/-- **The invariant of two spins of different kinds** is minus the partial transpose of the exchange:
`∑_{a,b} e_ab^{(i)} e_ba^{(j)} = -P_{ij}^t`. -/
theorem casimir_spinUnit_of_ne {s : ι → Bool} {i j : ι} (hs : s i ≠ s j) :
    casimir (spinUnit (I := I) E s) i j = -contractionAt E i j := by
  have hij : i ≠ j := fun h => hs (h ▸ rfl)
  rw [← sum_unitAt_mul_unitAt_transpose hij, casimir]
  cases hi : s i
  · have hj : s j = true := (Bool.eq_false_or_eq_true (s j)).resolve_right fun hj => hs (hi.trans hj.symm)
    simp only [spinUnit, hi, hj, Bool.false_eq_true, ite_false, ite_true, neg_mul, Finset.sum_neg_distrib]
    exact congrArg _ Finset.sum_comm
  · have hj : s j = false := (Bool.eq_false_or_eq_true (s j)).resolve_left fun hj => hs (hi.trans hj.symm)
    simp only [spinUnit, hi, hj, Bool.false_eq_true, ite_false, ite_true, mul_neg, Finset.sum_neg_distrib]

/-! ### The kinds of the spins -/

/-- The spin at a point with `s i = true` is fundamental. -/
theorem isFundamental_spinUnit {s : ι → Bool} {i : ι} (h : s i = true) : IsFundamental (spinUnit E (I := I) s) i where
  mul a b c c' := by simp only [spinUnit, h, ite_true]; exact unitAt_mul_unitAt_same i a b c c'
  sum := by simp only [spinUnit, h, ite_true]; exact sum_unitAt i

/-- The spin at a point with `s i = false` is dual. -/
theorem isDual_spinUnit {s : ι → Bool} {i : ι} (h : s i = false) : IsDual (spinUnit E (I := I) s) i where
  mul a b c c' := by
    simp only [spinUnit, h, Bool.false_eq_true, ite_false, neg_mul_neg, neg_neg]
    rw [unitAt_mul_unitAt_same]
  sum := by simp only [spinUnit, h, Bool.false_eq_true, ite_false, Finset.sum_neg_distrib, sum_unitAt]

/-- **Particles with spins of two kinds.** The derivatives and the functions act as multiples of the identity matrix. -/
theorem isSpinSystem_spinUnit (d : ι → E) (q : ι → ι → E) (s : ι → Bool) :
    IsSpinSystem (fun i => Matrix.scalar (ι → I) (d i)) (fun i j => Matrix.scalar (ι → I) (q i j)) (spinUnit E s) where
  comm {i j} hij a b c c' := by
    have h (a b c c' : I) : Commute (unitAt E i a b) (unitAt E j c c') := unitAt_mul_unitAt_comm hij a b c c'
    unfold spinUnit
    split_ifs
    · exact h _ _ _ _
    · exact (h _ _ _ _).neg_right
    · exact (h _ _ _ _).neg_left
    · exact (h _ _ _ _).neg_left.neg_right
  bracket i := by
    cases h : s i
    · exact (isDual_spinUnit h).bracket
    · exact (isFundamental_spinUnit h).bracket
  deriv_comm i j a b := by
    unfold spinUnit
    split_ifs
    · exact scalar_commute_unitAt _ _ _ _
    · exact (scalar_commute_unitAt _ _ _ _).neg_right
  inv_comm i j k a b := by
    unfold spinUnit
    split_ifs
    · exact scalar_commute_unitAt _ _ _ _
    · exact (scalar_commute_unitAt _ _ _ _).neg_right

/-! ### Matrices that commute with matrix units -/

/-- **A matrix that commutes with the matrix units `E_ab^{(i)}`, `a ≠ b`, at all points is a multiple of the identity
matrix.** -/
theorem eq_scalar_of_commute [Nontrivial I] {C : Matrix (ι → I) (ι → I) E}
    (h : ∀ i a b, a ≠ b → unitAt E i a b * C = C * unitAt E i a b) (x₀ : ι → I) :
    C = Matrix.scalar (ι → I) (C x₀ x₀) := by
  have h1 (i : ι) {a b : I} (hab : a ≠ b) (x y : ι → I) :
      (if x i = a then C (update x i b) y else 0) = if y i = b then C x (update y i a) else 0 := by
    rw [← unitAt_mul, h i a b hab, mul_unitAt]
  -- the matrix elements off the diagonal vanish
  have h2 (x y : ι → I) (hxy : x ≠ y) : C x y = 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    obtain ⟨a, ha⟩ := exists_ne (x i)
    have h3 := h1 i ha (update x i a) y
    rw [ite_eq_left (Function.update_self _ _ _), Function.update_idem, Function.update_eq_self,
      ite_eq_right (Ne.symm hi)] at h3
    exact h3
  -- the matrix elements on the diagonal do not change if one index changes
  have h4 (x : ι → I) (i : ι) (a : I) : C (update x i a) (update x i a) = C x x := by
    by_cases ha : a = x i
    · rw [ha, Function.update_eq_self]
    have h3 := h1 i ha (update x i a) x
    rw [ite_eq_left (Function.update_self _ _ _), Function.update_idem, Function.update_eq_self, ite_eq_left rfl] at h3
    exact h3.symm
  have h5 (x : ι → I) (s : Finset ι) : C (s.piecewise x x₀) (s.piecewise x x₀) = C x₀ x₀ := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.piecewise_empty]
    | insert i s _ ih => rw [Finset.piecewise_insert, h4, ih]
  ext x y
  rw [Matrix.scalar_apply, Matrix.diagonal_apply]
  split_ifs with hxy
  · subst hxy
    rw [← h5 x Finset.univ, Finset.piecewise_univ]
  · exact h2 x y hxy

/-! ### Matrices at one point, for even and odd indices -/

section Super

variable {n : ℕ} (p : I → Parity)

omit [DecidableEq I] [Fintype I] in
variable {p} in
/-- The sign at the point `i` does not depend on the index at this point. -/
private theorem passSign_comp_of_eq_update {x z : Fin n → I} {i : Fin n} {a : I} (h : z = update x i a) (r : Parity) :
    passSign ℤ r (p ∘ z) i = passSign ℤ r (p ∘ x) i := by
  rw [h, Function.comp_update, passSign_update_of_le _ _ le_rfl]

/-- **The matrix `M` in the tensor factor for the point `i`, for even and odd indices**, as a homomorphism of rings. If
`x` and `y` agree at the other points, the matrix element `(x, y)` is `M_{xᵢ yᵢ}` with the sign
`∏_{k > i} (-1)^{(|xᵢ| + |yᵢ|) |xₖ|}` for passing the indices at the points after `i`. Otherwise it is zero. -/
def superSiteMatrix (i : Fin n) : Matrix I I E →+* Matrix (Fin n → I) (Fin n → I) E where
  toFun M := fun x y => passSign ℤ (p (x i) + p (y i)) (p ∘ x) i • siteMatrix i M x y
  map_one' := by
    ext x y
    rw [siteMatrix_one, Matrix.one_apply]
    split_ifs with h
    · subst h; rw [Parity.add_self, passSign_even_left, one_smul]
    · exact smul_zero _
  map_zero' := by
    ext x y
    rw [siteMatrix, Matrix.zero_apply, ite_self, smul_zero, Matrix.zero_apply]
  map_add' M N := by
    ext x y
    rw [siteMatrix_add, Matrix.add_apply, smul_add]; rfl
  map_mul' M N := by
    ext x y
    rw [← siteMatrix_mul_siteMatrix_same, Matrix.mul_apply, Finset.smul_sum]
    change _ = ∑ z, passSign ℤ (p (x i) + p (z i)) (p ∘ x) i • siteMatrix i M x z *
      passSign ℤ (p (z i) + p (y i)) (p ∘ z) i • siteMatrix i N z y
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : z = update x i (z i)
    · have h : p (x i) + p (y i) = p (x i) + p (z i) + (p (z i) + p (y i)) := by
        cases p (x i) <;> cases p (y i) <;> cases p (z i) <;> rfl
      rw [passSign_comp_of_eq_update hz, h, passSign_add_left, smul_mul_smul_comm]
    · rw [siteMatrix, ite_eq_right hz, zero_mul, smul_zero, smul_zero, zero_mul]

/-- The matrix elements of a matrix at the point `i`. -/
theorem superSiteMatrix_apply (i : Fin n) (M : Matrix I I E) (x y : Fin n → I) : superSiteMatrix p i M x y =
    passSign ℤ (p (x i) + p (y i)) (p ∘ x) i • if y = update x i (y i) then M (x i) (y i) else 0 := rfl

/-- A matrix at the point `i` acts on the rows of a matrix. -/
theorem superSiteMatrix_mul {κ : Type*} (i : Fin n) (M : Matrix I I E) (G : Matrix (Fin n → I) κ E) (x : Fin n → I)
    (y : κ) : (superSiteMatrix p i M * G) x y =
      ∑ c, passSign ℤ (p (x i) + p c) (p ∘ x) i • (M (x i) c * G (update x i c) y) := by
  -- for one row the signs can be absorbed in `M`
  have h := siteMatrix_mul i (fun a b => passSign ℤ (p a + p b) (p ∘ x) i • M a b) G x y
  simp only [smul_mul_assoc] at h
  rw [← h, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ => congrArg (· * _) ?_
  rw [superSiteMatrix_apply, smul_ite, smul_zero]
  rfl

/-- A matrix at the point `i` acts on the columns of a matrix. -/
theorem mul_superSiteMatrix {κ : Type*} (i : Fin n) (M : Matrix I I E) (G : Matrix κ (Fin n → I) E) (x : κ)
    (y : Fin n → I) : (G * superSiteMatrix p i M) x y =
      ∑ c, passSign ℤ (p c + p (y i)) (p ∘ y) i • (G x (update y i c) * M c (y i)) := by
  have h := mul_siteMatrix i (fun a b => passSign ℤ (p a + p b) (p ∘ y) i • M a b) G x y
  simp only [mul_smul_comm] at h
  rw [← h, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ => congrArg (_ * ·) ?_
  rw [superSiteMatrix_apply, smul_ite, smul_zero]
  exact ite_congr rfl (fun hz => congrArg (· • _) (passSign_comp_of_eq_update hz _).symm) fun _ => rfl

/-- **The product of matrices at two different points.** -/
theorem superSiteMatrix_mul_superSiteMatrix_apply {i j : Fin n} (hij : i ≠ j) (M N : Matrix I I E) (x y : Fin n → I) :
    (superSiteMatrix p i M * superSiteMatrix p j N) x y =
      if y = update (update x i (y i)) j (y j) then
        (passSign ℤ (p (x i) + p (y i)) (p ∘ x) i *
          passSign ℤ (p (x j) + p (y j)) (update (p ∘ x) i (p (y i))) j) • (M (x i) (y i) * N (x j) (y j)) else 0 := by
  rw [superSiteMatrix_mul, Finset.sum_eq_single_of_mem (y i) (Finset.mem_univ _) fun c _ hc => ?_]
  · rw [superSiteMatrix_apply, Function.update_of_ne hij.symm, Function.comp_update]
    split_ifs
    · rw [mul_smul_comm, smul_smul]
    · rw [smul_zero, mul_zero, smul_zero]
  · rw [superSiteMatrix_apply, ite_eq_right fun h => hc ?_, smul_zero, mul_zero, smul_zero]
    have h1 := congrFun h i
    rw [Function.update_of_ne hij, Function.update_self] at h1
    exact h1.symm

/-- **Matrices at different points supercommute.** Let the matrix elements `(a, b)` of `M` with `|a| + |b| ≠ r` vanish,
and those of `N` with `|a| + |b| ≠ r'`, and let the matrix elements of `M` commute with those of `N`. -/
theorem superSiteMatrix_mul_superSiteMatrix_comm {i j : Fin n} (hij : i ≠ j) {r r' : Parity} {M N : Matrix I I E}
    (hM : ∀ a b, p a + p b ≠ r → M a b = 0) (hN : ∀ a b, p a + p b ≠ r' → N a b = 0)
    (h : ∀ a b c c', Commute (M a b) (N c c')) : superSiteMatrix p i M * superSiteMatrix p j N =
      Parity.koszulSign ℤ r r' • (superSiteMatrix p j N * superSiteMatrix p i M) := by
  ext x y
  rw [Matrix.smul_apply, superSiteMatrix_mul_superSiteMatrix_apply p hij,
    superSiteMatrix_mul_superSiteMatrix_apply p hij.symm, Function.update_comm hij.symm, (h _ _ _ _).eq]
  split_ifs
  · by_cases h1 : p (x i) + p (y i) = r
    · by_cases h2 : p (x j) + p (y j) = r'
      · rw [smul_smul]
        refine congrArg (· • _) ?_
        rw [h1, h2]
        rcases lt_or_gt_of_ne hij with h3 | h3
        · rw [passSign_update_of_le _ _ h3.le, passSign_update_of_lt _ _ h3, Function.comp_apply, h2]
          linear_combination -passSign ℤ r (p ∘ x) i * passSign ℤ r' (p ∘ x) j * Parity.koszulSign_mul_self ℤ r r'
        · rw [passSign_update_of_le _ _ h3.le, passSign_update_of_lt _ _ h3, Function.comp_apply, h1,
            Parity.koszulSign_comm]
          ring
      · rw [hN _ _ h2, zero_mul, smul_zero, smul_zero, smul_zero]
    · rw [hM _ _ h1, mul_zero, smul_zero, smul_zero, smul_zero]
  · rw [smul_zero]

/-- A homomorphism of rings acts on the matrix elements. -/
theorem superSiteMatrix_map {E' : Type*} [Ring E'] (f : E →+* E') (i : Fin n) (M : Matrix I I E) :
    (superSiteMatrix p i M).map f = superSiteMatrix p i (M.map f) := by
  ext x y
  rw [Matrix.map_apply, superSiteMatrix_apply, superSiteMatrix_apply, map_zsmul, apply_ite f, map_zero,
    Matrix.map_apply]

/-- A multiple of a matrix at one point. -/
theorem superSiteMatrix_smul (i : Fin n) (r : E) (M : Matrix I I E) :
    superSiteMatrix p i (r • M) = r • superSiteMatrix p i M := by
  ext x y
  change passSign ℤ _ _ i • siteMatrix i (r • M) x y = r • passSign ℤ _ _ i • siteMatrix i M x y
  rw [siteMatrix_smul, Matrix.smul_apply, smul_comm]

/-- If all indices are even, there are no signs. -/
theorem superSiteMatrix_even (i : Fin n) (M : Matrix I I E) :
    superSiteMatrix (fun _ => .even) i M = siteMatrix i M := by
  ext x y
  exact (congrArg (· • _) (passSign_even_left _ i)).trans (one_smul ℤ _)

variable (E) in
/-- **The matrix unit `E_ab^{(i)}` in the tensor factor for the point `i`, for even and odd indices.** Its elements are
those of `unitAt E i a b` with the sign `∏_{k > i} (-1)^{(|a| + |b|) |xₖ|}`. -/
def superUnitAt (i : Fin n) (a b : I) : Matrix (Fin n → I) (Fin n → I) E := superSiteMatrix p i (Matrix.single a b 1)

/-- The matrix elements of the matrix units. -/
theorem superUnitAt_apply (i : Fin n) (a b : I) (x y : Fin n → I) :
    superUnitAt E p i a b x y = passSign ℤ (p a + p b) (p ∘ x) i • unitAt E i a b x y := by
  rw [superUnitAt, superSiteMatrix_apply, unitAt_eq_siteMatrix, siteMatrix, Matrix.single_apply]
  split_ifs with h1 h2
  · rw [h2.1, h2.2]
  · rw [smul_zero, smul_zero]
  · rw [smul_zero, smul_zero]

/-- A matrix unit acts on the rows of a matrix. -/
theorem superUnitAt_mul {κ : Type*} (i : Fin n) (a b : I) (M : Matrix (Fin n → I) κ E) (x : Fin n → I) (y : κ) :
    (superUnitAt E p i a b * M) x y =
      if x i = a then passSign ℤ (p a + p b) (p ∘ x) i • M (update x i b) y else 0 := by
  simp only [Matrix.mul_apply, superUnitAt_apply, smul_mul_assoc, ← Finset.smul_sum]
  rw [← Matrix.mul_apply, unitAt_mul, smul_ite, smul_zero]

/-- A matrix unit acts on the columns of a matrix. -/
theorem mul_superUnitAt {κ : Type*} (i : Fin n) (a b : I) (M : Matrix κ (Fin n → I) E) (x : κ) (y : Fin n → I) :
    (M * superUnitAt E p i a b) x y =
      if y i = b then passSign ℤ (p a + p b) (p ∘ y) i • M x (update y i a) else 0 := by
  have h (z : Fin n → I) : superUnitAt E p i a b z y = passSign ℤ (p a + p b) (p ∘ y) i • unitAt E i a b z y := by
    rw [superUnitAt_apply, unitAt]
    split_ifs with h
    · rw [passSign_comp_of_eq_update h.2]
    · rw [smul_zero, smul_zero]
  simp only [Matrix.mul_apply, h, mul_smul_comm, ← Finset.smul_sum]
  rw [← Matrix.mul_apply, mul_unitAt, smul_ite, smul_zero]

/-- The product of two matrix units at the same point has no signs. -/
theorem superUnitAt_mul_superUnitAt_same (i : Fin n) (a b c c' : I) :
    superUnitAt E p i a b * superUnitAt E p i c c' = if b = c then superUnitAt E p i a c' else 0 := by
  rw [superUnitAt, superUnitAt, superUnitAt, ← map_mul]
  split_ifs with h
  · subst h; rw [Matrix.single_mul_single_same, one_mul]
  · rw [Matrix.single_mul_single_of_ne _ _ _ _ h, map_zero]

/-- **The matrix units at different points supercommute.** -/
theorem superUnitAt_mul_superUnitAt_comm {i j : Fin n} (hij : i ≠ j) (a b c c' : I) :
    superUnitAt E p i a b * superUnitAt E p j c c' =
      Parity.koszulSign ℤ (p a + p b) (p c + p c') • (superUnitAt E p j c c' * superUnitAt E p i a b) := by
  refine superSiteMatrix_mul_superSiteMatrix_comm p hij (fun f g h => Matrix.single_apply_of_ne _ _ _ _ _ ?_)
    (fun f g h => Matrix.single_apply_of_ne _ _ _ _ _ ?_) fun f g f' g' => ?_
  · rintro ⟨rfl, rfl⟩; exact h rfl
  · rintro ⟨rfl, rfl⟩; exact h rfl
  · rw [Matrix.single_apply]; split_ifs
    · exact Commute.one_left _
    · exact Commute.zero_left _

/-- For two indices of the same parity there are no signs. -/
theorem superUnitAt_of_parity_eq (i : Fin n) {a b : I} (h : p a = p b) : superUnitAt E p i a b = unitAt E i a b := by
  ext x y
  rw [superUnitAt_apply, h, Parity.add_self, passSign_even_left, one_smul]

/-- The sum of the diagonal matrix units at one point is the identity matrix. -/
theorem sum_superUnitAt (i : Fin n) : ∑ a : I, superUnitAt E p i a a = 1 := by
  simp only [superUnitAt_of_parity_eq p i rfl, sum_unitAt]

/-! ### Two kinds of spins, for even and odd indices -/

variable (E) in
/-- **The matrices of the spins of two kinds**, for even and odd indices: `(-1)^{|a|} E_ab` for `k = true`, and
`-(-1)^{|a||b|} E_ba` for `k = false`. -/
def superKindMatrix (k : Bool) (a b : I) : Matrix I I E :=
  if k then sgn E (p a) • Matrix.single a b 1 else -(Parity.koszulSign E (p a) (p b) • Matrix.single b a 1)

variable (E) in
/-- **The spins of particles of two kinds, for even and odd indices**: `(-1)^{|a|} E_ab^{(i)}` for `s i = true`, and
`-(-1)^{|a||b|} E_ba^{(i)}` for `s i = false`. -/
def superSpinUnit (s : Fin n → Bool) (i : Fin n) (a b : I) : Matrix (Fin n → I) (Fin n → I) E :=
  superSiteMatrix p i (superKindMatrix E p (s i) a b)

/-- The spin of the first kind in terms of the matrix units. -/
theorem superSpinUnit_of_true {s : Fin n → Bool} {i : Fin n} (h : s i = true) (a b : I) :
    superSpinUnit E p s i a b = sgn ℤ (p a) • superUnitAt E p i a b := by
  rw [superSpinUnit, superKindMatrix, h, ite_eq_left rfl, ← sgn_zsmul E, map_zsmul]; rfl

/-- The spin of the second kind in terms of the matrix units. -/
theorem superSpinUnit_of_false {s : Fin n → Bool} {i : Fin n} (h : s i = false) (a b : I) :
    superSpinUnit E p s i a b = -(Parity.koszulSign ℤ (p a) (p b) • superUnitAt E p i b a) := by
  rw [superSpinUnit, superKindMatrix, h, ite_eq_right Bool.false_ne_true, ← koszulSign_zsmul E, map_neg, map_zsmul]
  rfl

omit [Fintype I] in
/-- A homomorphism of rings preserves the matrices of the spins. -/
theorem superKindMatrix_map {E' : Type*} [Ring E'] (f : E →+* E') (k : Bool) (a b : I) :
    (superKindMatrix E p k a b).map f = superKindMatrix E' p k a b := by
  have h (q : ℤ) (a b : I) : (q • Matrix.single a b (1 : E)).map f = q • Matrix.single a b 1 := by
    rw [Matrix.map_smul _ _ fun x => map_zsmul f q x, Matrix.map_single, map_one]
  simp only [superKindMatrix, ← sgn_zsmul E, ← sgn_zsmul E', ← koszulSign_zsmul E, ← koszulSign_zsmul E']
  split_ifs
  · exact h _ a b
  · rw [Matrix.map_neg _ (map_neg f), h]

/-- The spins are matrices with integer elements, so homomorphisms of rings preserve them. -/
theorem superSpinUnit_map {E' : Type*} [Ring E'] (f : E →+* E') (s : Fin n → Bool) (i : Fin n) (a b : I) :
    (superSpinUnit E p s i a b).map f = superSpinUnit E' p s i a b := by
  rw [superSpinUnit, superSiteMatrix_map, superKindMatrix_map, superSpinUnit]

/-- For two indices of the same parity the spins are those without signs, times `(-1)^{|a|}`. -/
theorem superSpinUnit_of_parity_eq (s : Fin n → Bool) (i : Fin n) {a b : I} (h : p a = p b) :
    superSpinUnit E p s i a b = sgn ℤ (p a) • spinUnit E s i a b := by
  cases hs : s i
  · rw [superSpinUnit_of_false p hs, superUnitAt_of_parity_eq p i h.symm, ← h, ← sgn_eq, spinUnit, hs,
      ite_eq_right Bool.false_ne_true, smul_neg]
  · rw [superSpinUnit_of_true p hs, superUnitAt_of_parity_eq p i h, spinUnit, hs, ite_eq_left rfl]

/-- If all indices are even, the spins are those without signs. -/
theorem superSpinUnit_even (s : Fin n → Bool) (i : Fin n) (a b : I) :
    superSpinUnit E (fun _ => .even) s i a b = spinUnit E s i a b :=
  (superSpinUnit_of_parity_eq (fun _ => .even) s i (a := a) (b := b) rfl).trans (one_smul ℤ _)

/-- The spin at a point with `s i = true` is fundamental. -/
theorem isSuperFundamental_superSpinUnit {s : Fin n → Bool} {i : Fin n} (h : s i = true) :
    IsSuperFundamental p (superSpinUnit E p s) i where
  mul a b c c' := by
    simp only [superSpinUnit_of_true p h, smul_mul_smul_comm, superUnitAt_mul_superUnitAt_same]
    split_ifs with h1
    · subst h1; rw [triSign_self_right, smul_smul, mul_comm]
    · exact smul_zero _
  sum := by
    simp only [superSpinUnit_of_true p h, smul_smul, sgn_mul_self, one_smul, sum_superUnitAt]

/-- The spin at a point with `s i = false` is dual. -/
theorem isSuperDual_superSpinUnit {s : Fin n → Bool} {i : Fin n} (h : s i = false) :
    IsSuperDual p (superSpinUnit E p s) i where
  mul a b c c' := by
    simp only [superSpinUnit_of_false p h, neg_mul_neg, smul_mul_smul_comm, superUnitAt_mul_superUnitAt_same]
    split_ifs with h1
    · subst h1
      rw [smul_neg, neg_neg, smul_smul, triSign]
      congr 1
      rw [Parity.koszulSign_comm ℤ (p c) (p b)]
      linear_combination -(Parity.koszulSign ℤ (p a) (p b) * Parity.koszulSign ℤ (p c) (p a)) *
        Parity.koszulSign_mul_self ℤ (p b) (p c)
    · exact smul_zero _
  sum := by
    simp only [superSpinUnit_of_false p h, smul_neg, smul_smul, sgn_eq, Parity.koszulSign_mul_self, one_smul,
      Finset.sum_neg_distrib, sum_superUnitAt]

/-- Multiples of the identity matrix commute with the spins. -/
theorem scalar_commute_superSpinUnit (r : E) (s : Fin n → Bool) (i : Fin n) (a b : I) :
    Commute (Matrix.scalar (Fin n → I) r) (superSpinUnit E p s i a b) := by
  rw [← superSpinUnit_map p (Int.castRingHom E)]
  refine Matrix.ext fun x y => ?_
  rw [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  exact (Int.cast_commute _ r).symm.eq

omit [Fintype I] in
/-- The matrix elements `(c, c')` of the spin `(a, b)` vanish if `|c| + |c'|` is not the parity of the spin. -/
private theorem superKindMatrix_eq_zero (k : Bool) {a b c c' : I} (h : p c + p c' ≠ p a + p b) :
    superKindMatrix E p k a b c c' = 0 := by
  rw [superKindMatrix]
  split_ifs
  · rw [Matrix.smul_apply, Matrix.single_apply_of_ne _ _ _ _ _ (by rintro ⟨rfl, rfl⟩; exact h rfl), smul_zero]
  · rw [Matrix.neg_apply, Matrix.smul_apply, Matrix.single_apply_of_ne _ _ _ _ _ (by
      rintro ⟨rfl, rfl⟩; exact h (Parity.add_comm _ _)), smul_zero, neg_zero]

/-- **Particles with spins of two kinds, for even and odd indices.** The derivatives and the functions act as multiples
of the identity matrix. -/
theorem isSuperSpinSystem_superSpinUnit (d : Fin n → E) (q : Fin n → Fin n → E) (s : Fin n → Bool) :
    IsSuperSpinSystem p (fun i => Matrix.scalar (Fin n → I) (d i)) (fun i j => Matrix.scalar (Fin n → I) (q i j))
      (superSpinUnit E p s) where
  comm hij a b c c' := superSiteMatrix_mul_superSiteMatrix_comm p hij (fun _ _ => superKindMatrix_eq_zero p _)
    (fun _ _ => superKindMatrix_eq_zero p _) fun _ _ _ _ => by
      rw [← superKindMatrix_map p (Int.castRingHom E)]
      exact Int.cast_commute _ _
  bracket i := by
    cases h : s i
    · exact (isSuperDual_superSpinUnit p h).bracket
    · exact (isSuperFundamental_superSpinUnit p h).bracket
  deriv_comm i j a b := scalar_commute_superSpinUnit p _ s j a b
  inv_comm i j k a b := scalar_commute_superSpinUnit p _ s k a b

/-! ### The invariants of two spins, for even and odd indices -/

variable (E) in
/-- **The graded exchange** of the matrix indices at the points `i` and `j`. If `y` arises from `x` by the exchange of
`xᵢ` and `xⱼ`, the matrix element `(x, y)` is `(-1)^{|xᵢ||xⱼ| + (|xᵢ|+|xⱼ|) ∑ₖ |xₖ|}`, where `k` runs over the points
between `i` and `j`. Otherwise it is zero. -/
def superExchangeAt (i j : Fin n) : Matrix (Fin n → I) (Fin n → I) E := fun x y =>
  if y = x ∘ Equiv.swap i j then
    ((Parity.koszulSign ℤ (p (x i)) (p (x j)) * betweenSign ℤ (p (x i) + p (x j)) (p ∘ x) i j : ℤ) : E) else 0

variable (E) in
/-- **The contraction of the matrix indices at the points `i` and `j`, with signs**, for two spins of different kinds.
For `k = true` the spin at `i` is of the first kind, and for `k = false` the one at `j`. Let `xᵢ = xⱼ = a` and
`yᵢ = yⱼ = b`, and let `x` and `y` agree at the other points. Then the matrix element `(x, y)` is
`(-1)^{|a| + (|a|+|b|) ∑ₗ |xₗ|}`, if the spin of the first kind is at the smaller one of the two points, and
`(-1)^{|b| + (|a|+|b|) ∑ₗ |xₗ|}` otherwise. Here `l` runs over the points between `i` and `j`. All other matrix elements
are zero. -/
def superContractionAt (k : Bool) (i j : Fin n) : Matrix (Fin n → I) (Fin n → I) E := fun x y =>
  if x i = x j ∧ y i = y j ∧ ∀ l, l ≠ i → l ≠ j → x l = y l then
    ((sgn ℤ (if i < j ↔ k then p (x i) else p (y i)) * betweenSign ℤ (p (x i) + p (y i)) (p ∘ x) i j : ℤ) : E) else 0

/-- The product of two matrix units at different points, compared with the product without signs. -/
theorem superUnitAt_mul_superUnitAt_apply (i j : Fin n) (a b c c' : I) (x y : Fin n → I) :
    (superUnitAt E p i a b * superUnitAt E p j c c') x y =
      (passSign ℤ (p a + p b) (p ∘ x) i * passSign ℤ (p c + p c') (update (p ∘ x) i (p b)) j) •
        (unitAt E i a b * unitAt E j c c') x y := by
  rw [superUnitAt_mul, superUnitAt_apply, unitAt_mul, Function.comp_update]
  split_ifs
  · rw [smul_smul]
  · rw [smul_zero]

/-- **The invariant of two spins of the same kind** is the graded exchange. -/
theorem superCasimir_superSpinUnit_same {s : Fin n → Bool} {i j : Fin n} (hij : i ≠ j) (hs : s i = s j) :
    superCasimir p (superSpinUnit E p s) i j = superExchangeAt E p i j := by
  have h1 : superCasimir p (superSpinUnit E p s) i j =
      ∑ a, ∑ c, sgn ℤ (p c) • (superUnitAt E p i a c * superUnitAt E p j c a) := by
    simp only [superCasimir, spinPairProd, Finset.smul_sum]
    cases h : s i
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
      rw [superSpinUnit_of_false p h, superSpinUnit_of_false p (hs.symm.trans h), neg_mul_neg, smul_mul_smul_comm,
        Parity.koszulSign_comm ℤ (p c), Parity.koszulSign_mul_self, one_smul]
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
      rw [superSpinUnit_of_true p h, superSpinUnit_of_true p (hs.symm.trans h), smul_mul_smul_comm, smul_smul,
        ← mul_assoc, sgn_mul_self, one_mul]
  have h2 (q r : Parity) (z : ℤ) : sgn ℤ r * (z * Parity.koszulSign ℤ (q + r) r) = Parity.koszulSign ℤ q r * z := by
    cases q <;> cases r <;> simp [sgn]
  ext x y
  -- the sign of a nonzero term depends only on the row
  have h3 (a c : I) : (sgn ℤ (p c) • (superUnitAt E p i a c * superUnitAt E p j c a)) x y =
      (Parity.koszulSign ℤ (p (x i)) (p (x j)) * betweenSign ℤ (p (x i) + p (x j)) (p ∘ x) i j) •
        (unitAt E i a c * unitAt E j c a) x y := by
    rw [Matrix.smul_apply, superUnitAt_mul_superUnitAt_apply, smul_smul]
    by_cases h : (unitAt E i a c * unitAt E j c a) x y = 0
    · rw [h, smul_zero, smul_zero]
    · obtain ⟨rfl, -, rfl⟩ := eq_of_unitAt_mul_unitAt_ne_zero hij h
      rw [Parity.add_comm (p (x j)), passSign_mul_passSign_update _ _ hij, Function.comp_apply, ite_self, h2]
  rw [h1, superExchangeAt]
  simp only [Matrix.sum_apply, h3, ← Finset.smul_sum]
  simp only [← Matrix.sum_apply, sum_unitAt_mul_unitAt hij, exchangeAt, smul_ite, zsmul_one, smul_zero]

/-- **The invariant of two spins of different kinds** is minus the contraction. -/
theorem superCasimir_superSpinUnit_of_ne {s : Fin n → Bool} {i j : Fin n} (hs : s i ≠ s j) :
    superCasimir p (superSpinUnit E p s) i j = -superContractionAt E p (s i) i j := by
  have hij : i ≠ j := fun h => hs (h ▸ rfl)
  have h1 : superCasimir p (superSpinUnit E p s) i j = -∑ a, ∑ c,
      ((if s i then 1 else sgn ℤ (p a + p c)) * Parity.koszulSign ℤ (p a) (p c)) •
        (superUnitAt E p i a c * superUnitAt E p j a c) := by
    simp only [superCasimir, spinPairProd, Finset.smul_sum, ← Finset.sum_neg_distrib]
    cases h : s i
    · have hj : s j = true := (Bool.eq_false_or_eq_true (s j)).resolve_right fun hj => hs (h.trans hj.symm)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
      rw [superSpinUnit_of_false p h, superSpinUnit_of_true p hj, neg_mul, smul_mul_smul_comm, smul_neg, smul_smul,
        ite_eq_right Bool.false_ne_true, sgn_add, Parity.koszulSign_comm ℤ (p c)]
      congr 2
      ring
    · have hj : s j = false := (Bool.eq_false_or_eq_true (s j)).resolve_left fun hj => hs (h.trans hj.symm)
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
      rw [superSpinUnit_of_true p h, superSpinUnit_of_false p hj, mul_neg, smul_mul_smul_comm, smul_neg, smul_smul,
        ite_eq_left rfl, one_mul, ← mul_assoc, sgn_mul_self, one_mul, Parity.koszulSign_comm]
  have h2 (q r : Parity) (z : ℤ) : (if s i then 1 else sgn ℤ (q + r)) * Parity.koszulSign ℤ q r *
      (z * Parity.koszulSign ℤ (q + r) (if i < j then q else r)) = sgn ℤ (if i < j ↔ s i then q else r) * z := by
    by_cases h : i < j <;> cases s i <;> cases q <;> cases r <;> simp [h, sgn]
  ext x y
  -- the sign of a nonzero term depends only on the row and the column
  have h3 (a c : I) : (((if s i then 1 else sgn ℤ (p a + p c)) * Parity.koszulSign ℤ (p a) (p c)) •
      (superUnitAt E p i a c * superUnitAt E p j a c)) x y =
        (sgn ℤ (if i < j ↔ s i then p (x i) else p (y i)) * betweenSign ℤ (p (x i) + p (y i)) (p ∘ x) i j) •
          (unitAt E i a c * unitAt E j a c) x y := by
    rw [Matrix.smul_apply, superUnitAt_mul_superUnitAt_apply, smul_smul]
    by_cases h : (unitAt E i a c * unitAt E j a c) x y = 0
    · rw [h, smul_zero, smul_zero]
    · obtain ⟨rfl, rfl, h4⟩ := eq_of_unitAt_mul_unitAt_ne_zero hij h
      rw [passSign_mul_passSign_update _ _ hij, Function.comp_apply, h4, h2]
  rw [h1, Matrix.neg_apply, Matrix.neg_apply, superContractionAt]
  simp only [Matrix.sum_apply, h3, ← Finset.smul_sum]
  simp only [← Matrix.sum_apply, sum_unitAt_mul_unitAt_transpose hij, contractionAt, smul_ite, zsmul_one, smul_zero]

omit [Fintype I] in
/-- The graded exchange is symmetric in the two points. -/
theorem superExchangeAt_swap (i j : Fin n) : superExchangeAt E p i j = superExchangeAt E p j i := by
  ext x y
  rw [superExchangeAt, superExchangeAt, Equiv.swap_comm, Parity.koszulSign_comm, Parity.add_comm, betweenSign_comm]

omit [Fintype I] in
/-- The contraction with the points exchanged. -/
theorem superContractionAt_swap (k : Bool) {i j : Fin n} (hij : i ≠ j) :
    superContractionAt E p k i j = superContractionAt E p (!k) j i := by
  have h1 : (i < j ↔ k) ↔ (j < i ↔ !k) := by cases k <;> simp <;> omega
  ext x y
  refine ite_congr (propext ⟨fun h => ⟨h.1.symm, h.2.1.symm, fun l hj hi => h.2.2 l hi hj⟩,
    fun h => ⟨h.1.symm, h.2.1.symm, fun l hi hj => h.2.2 l hj hi⟩⟩) (fun h => ?_) fun _ => rfl
  rw [betweenSign_comm, h.1, h.2.1, if_congr h1 rfl rfl]

omit [Fintype I] in
/-- If all indices are even, the graded exchange is the exchange. -/
theorem superExchangeAt_even (i j : Fin n) : superExchangeAt (I := I) E (fun _ => .even) i j = exchangeAt E i j := by
  ext x y
  rw [superExchangeAt, exchangeAt, Parity.koszulSign_even_right, one_mul]
  exact if_congr Iff.rfl ((congrArg _ (betweenSign_even_right _ i j)).trans Int.cast_one) rfl

omit [Fintype I] in
/-- If all indices are even, the contraction is the partial transpose of the exchange. -/
theorem superContractionAt_even (k : Bool) (i j : Fin n) :
    superContractionAt (I := I) E (fun _ => .even) k i j = contractionAt E i j := by
  ext x y
  rw [superContractionAt, contractionAt, ite_self, sgn_even, one_mul]
  split_ifs
  · exact (congrArg _ (betweenSign_even_right _ i j)).trans Int.cast_one
  · rfl

omit [Fintype I] in
/-- Homomorphisms of rings preserve the graded exchange. -/
theorem superExchangeAt_map {E' : Type*} [Ring E'] (f : E →+* E') (i j : Fin n) :
    (superExchangeAt E p i j).map f = superExchangeAt E' p i j := by
  ext x y
  rw [Matrix.map_apply, superExchangeAt, superExchangeAt, apply_ite f, map_intCast, map_zero]

omit [Fintype I] in
/-- Homomorphisms of rings preserve the contraction. -/
theorem superContractionAt_map {E' : Type*} [Ring E'] (f : E →+* E') (k : Bool) (i j : Fin n) :
    (superContractionAt E p k i j).map f = superContractionAt E' p k i j := by
  ext x y
  rw [Matrix.map_apply, superContractionAt, superContractionAt, apply_ite f, map_intCast, map_zero]

/-- `P_{ij}² = 1` for the graded exchange `P_{ij}`, `i ≠ j`. -/
theorem superExchangeAt_mul_self {i j : Fin n} (hij : i ≠ j) :
    superExchangeAt E p i j * superExchangeAt E p i j = 1 := by
  rw [← superCasimir_superSpinUnit_same p (s := fun _ => true) hij rfl]
  exact ((isSuperSpinSystem_superSpinUnit p 0 0 _).isSpinExchange_of_kinds hij
    (fun _ => isSuperFundamental_superSpinUnit p) (fun _ => isSuperDual_superSpinUnit p) rfl).sq

/-- The square of the contraction is its multiple with the superdimension `∑ₐ (-1)^{|a|}`, `i ≠ j`. -/
theorem superContractionAt_mul_self (k : Bool) {i j : Fin n} (hij : i ≠ j) :
    superContractionAt E p k i j * superContractionAt E p k i j = sdim ℤ p • superContractionAt E p k i j := by
  let s (l : Fin n) : Bool := if l = i then k else !k
  have h1 : s i = k := ite_eq_left rfl
  have h2 : s i ≠ s j := by rw [h1, show s j = !k from ite_eq_right hij.symm]; cases k <;> decide
  have h := ((isSuperSpinSystem_superSpinUnit (E := E) p 0 0 _).isSpinContraction_of_kinds ℤ
    (fun _ => isSuperFundamental_superSpinUnit p) (fun _ => isSuperDual_superSpinUnit p) h2).sq
  rwa [superCasimir_superSpinUnit_of_ne p h2, h1, neg_mul_neg, neg_smul, smul_neg, neg_neg] at h

/-! ### Matrices that commute with the spins, for even and odd indices -/

/-- **A matrix that commutes with the matrix units `E_ab^{(i)}`, `a ≠ b`, at all points is a multiple of the identity
matrix**, for even and odd indices. There are at least two indices, and all parities are allowed. -/
theorem eq_scalar_of_commute_superUnitAt [Nontrivial I] {C : Matrix (Fin n → I) (Fin n → I) E}
    (h : ∀ i a b, a ≠ b → superUnitAt E p i a b * C = C * superUnitAt E p i a b) (x₀ : Fin n → I) :
    C = Matrix.scalar (Fin n → I) (C x₀ x₀) := by
  -- the diagonal matrix units, which have no signs, commute with `C`
  have h1 (i : Fin n) (a : I) : unitAt E i a a * C = C * unitAt E i a a := by
    obtain ⟨b, hb⟩ := exists_ne a
    have h2 := superUnitAt_mul_superUnitAt_same (E := E) p i a b b a
    rw [ite_eq_left rfl, superUnitAt_of_parity_eq p i rfl] at h2
    rw [← h2, mul_assoc, h i b a hb, ← mul_assoc, h i a b hb.symm, mul_assoc]
  -- so `C` is diagonal
  obtain ⟨c, rfl⟩ : ∃ c, C = Matrix.diagonal c := ⟨fun x => C x x, Matrix.ext fun x y => by
    rw [Matrix.diagonal_apply]
    split_ifs with hxy
    · rw [hxy]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
      have h2 := congrFun (congrFun (h1 i (x i)) x) y
      rwa [unitAt_mul, mul_unitAt, ite_eq_left rfl, Function.update_eq_self, ite_eq_right (Ne.symm hi)] at h2⟩
  -- and the signs cancel
  refine eq_scalar_of_commute (fun i a b hab => Matrix.ext fun x y => ?_) x₀
  have h2 := congrFun (congrFun (h i a b hab) x) y
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, superUnitAt_apply, smul_mul_assoc, mul_smul_comm] at h2
  have h3 := congrArg (passSign ℤ (p a + p b) (p ∘ x) i • ·) h2
  simp only [smul_smul, passSign_mul_self, one_smul] at h3
  rwa [Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- **A matrix that commutes with the spins `e_ab^{(i)}`, `a ≠ b`, at all points is a multiple of the identity
matrix**, for even and odd indices and for both kinds of spins. -/
theorem eq_scalar_of_commute_superSpinUnit [Nontrivial I] {s : Fin n → Bool} {C : Matrix (Fin n → I) (Fin n → I) E}
    (h : ∀ i a b, a ≠ b → superSpinUnit E p s i a b * C = C * superSpinUnit E p s i a b) (x₀ : Fin n → I) :
    C = Matrix.scalar (Fin n → I) (C x₀ x₀) := by
  refine eq_scalar_of_commute_superUnitAt p (fun i a b hab => ?_) x₀
  cases hs : s i
  · have h1 := congrArg (Parity.koszulSign ℤ (p b) (p a) • ·) (h i b a hab.symm)
    simp only [superSpinUnit_of_false p hs, neg_mul, mul_neg, smul_neg, smul_mul_assoc, mul_smul_comm, smul_smul,
      Parity.koszulSign_mul_self, one_smul, neg_inj] at h1
    exact h1
  · have h1 := congrArg (sgn ℤ (p a) • ·) (h i a b hab)
    simp only [superSpinUnit_of_true p hs, smul_mul_assoc, mul_smul_comm, smul_smul, sgn_mul_self, one_smul] at h1
    exact h1

end Super

end VertexAlgebraTools
