module

public import VertexAlgebraTools.DifferentialOperators.SpinMatrices
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Matrix.Basic

/-!
# Permutations of even and odd vectors

A permutation of the `n` factors of a tensor power of a space with even and odd vectors gets a sign: `-1` for every two
odd vectors whose order changes. Let the vectors have the parities `πₖ`, and let `σ` be a permutation of the points
`0, …, n-1`. The sign for the passage from the order `π₀, …, π_{n-1}` to the order `π_{σ(0)}, …, π_{σ(n-1)}` is

`permSign R π σ = ∏_{k < l, σ(k) > σ(l)} (-1)^{π_{σ(k)} π_{σ(l)}}`.

* `permSign_mul`: `permSign (σ τ) = permSign σ · permSign τ`, where the second sign belongs to the permuted parities.
* `permSign_swap`: the sign of a transposition.
* `superPermMatrix p σ`: **the matrix of the permutation `σ`** with rows and columns in `Iⁿ`, where the index `a ∈ I`
  has the parity `p a`. Its matrix element `(x, y)` is the sign if `y = x ∘ σ`, and zero otherwise. These matrices are a
  representation of the symmetric group (`superPermMatrix_mul`). If all indices are even, they are the ordinary
  permutation matrices. The matrix of a transposition is the graded exchange (`superPermMatrix_swap`).
* `superPermRep p`: the representation of the group algebra of the symmetric group by matrices, with coefficients in any
  ring `D`, for example a ring of differential operators.

**From even indices to all parities.** Let `H` and `H'` be elements of the group algebra, for example a Hamiltonian that
contains the matrix indices only through permutations of the points. Suppose that for `n` or more even indices a matrix
`F` satisfies `H F = F H'`, and that `F` does not change under permutations of the values of the indices. The matrix
elements of `F` in a row `ι` with `n` different indices define the element `∑_σ F(ι, ι ∘ σ) σ` of the group algebra
(`rowElement`). Then this element satisfies the same equation, and so do its matrices for all parities
(`superPermRep_rowElement_comm`).

*Sources.* This representation of the symmetric group on the tensor powers of a superspace is in A. Sergeev, Mat. Sb.
123 (1984) 422, see arXiv:math/9904079, (0.3), and in A. Berele and A. Regev, Adv. Math. 64 (1987) 118. The same signed
permutations, as rules for products of operators, are in `VertexAlgebraTools.FreePairs.SignedTensors`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open Equiv

variable (R : Type*) [CommRing R] {n : ℕ}

/-- The product of a symmetric function over the pairs of points does not change under a permutation of the points. -/
theorem prod_Ioi_perm {M : Type*} [CommMonoid M] {F : Fin n → Fin n → M} (hF : ∀ i j, F i j = F j i)
    (τ : Perm (Fin n)) : ∏ k, ∏ l ∈ Finset.Ioi k, F (τ k) (τ l) = ∏ k, ∏ l ∈ Finset.Ioi k, F k l := by
  have key : ∀ (ρ : Perm (Fin n)) (z : Σ _ : Fin n, Fin n), z.1 < z.2 →
      (if ρ z.1 < ρ z.2 then (⟨ρ z.1, ρ z.2⟩ : Σ _ : Fin n, Fin n) else ⟨ρ z.2, ρ z.1⟩).1 <
        (if ρ z.1 < ρ z.2 then (⟨ρ z.1, ρ z.2⟩ : Σ _ : Fin n, Fin n) else ⟨ρ z.2, ρ z.1⟩).2 := fun ρ z hz => by
    split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (not_lt.mp h) fun h' => hz.ne (ρ.injective h').symm
  have inv : ∀ (ρ : Perm (Fin n)) (z : Σ _ : Fin n, Fin n), z.1 < z.2 →
      (fun w : Σ _ : Fin n, Fin n => if ρ.symm w.1 < ρ.symm w.2 then (⟨ρ.symm w.1, ρ.symm w.2⟩ : Σ _ : Fin n, Fin n)
        else ⟨ρ.symm w.2, ρ.symm w.1⟩)
        (if ρ z.1 < ρ z.2 then (⟨ρ z.1, ρ z.2⟩ : Σ _ : Fin n, Fin n) else ⟨ρ z.2, ρ z.1⟩) = z := fun ρ z hz => by
    by_cases h : ρ z.1 < ρ z.2
    · simp [h, hz]
    · simp [h, hz.not_gt]
  rw [Finset.prod_sigma', Finset.prod_sigma']
  refine Finset.prod_nbij' (fun z => if τ z.1 < τ z.2 then ⟨τ z.1, τ z.2⟩ else ⟨τ z.2, τ z.1⟩)
    (fun z => if τ.symm z.1 < τ.symm z.2 then ⟨τ.symm z.1, τ.symm z.2⟩ else ⟨τ.symm z.2, τ.symm z.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    rw [Finset.mem_sigma] at hz ⊢
    exact ⟨Finset.mem_univ _, Finset.mem_Ioi.mpr (key τ z (Finset.mem_Ioi.mp hz.2))⟩
  · intro z hz
    rw [Finset.mem_sigma] at hz ⊢
    exact ⟨Finset.mem_univ _, Finset.mem_Ioi.mpr (key τ.symm z (Finset.mem_Ioi.mp hz.2))⟩
  · intro z hz
    exact inv τ z (Finset.mem_Ioi.mp (Finset.mem_sigma.mp hz).2)
  · intro z hz
    exact inv τ.symm z (Finset.mem_Ioi.mp (Finset.mem_sigma.mp hz).2)
  · intro z _
    split_ifs
    · rfl
    · exact hF _ _

/-! ### The sign of a permutation -/

/-- **The sign for a permutation of even and odd vectors** of the parities `πₖ`:
`∏_{k < l, σ(k) > σ(l)} (-1)^{π_{σ(k)} π_{σ(l)}}`. -/
def permSign (π : Fin n → Parity) (σ : Perm (Fin n)) : R :=
  ∏ k, ∏ l ∈ Finset.Ioi k, if σ l < σ k then Parity.koszulSign R (π (σ k)) (π (σ l)) else 1

variable {R} (π : Fin n → Parity)

/-- The identity has the sign one. -/
@[simp] theorem permSign_one : permSign R π 1 = 1 :=
  Finset.prod_eq_one fun _ _ => Finset.prod_eq_one fun _ hl => ite_eq_right (Finset.mem_Ioi.mp hl).not_gt

/-- Permutations of even vectors have the sign one. -/
@[simp] theorem permSign_even (σ : Perm (Fin n)) : permSign R (fun _ => .even) σ = 1 :=
  Finset.prod_eq_one fun _ _ => Finset.prod_eq_one fun _ _ => by rw [Parity.koszulSign_even_left, ite_self]

/-- **The sign of a product of permutations.** The second sign belongs to the parities in the order after the first
permutation. -/
theorem permSign_mul (σ τ : Perm (Fin n)) : permSign R π (σ * τ) = permSign R π σ * permSign R (π ∘ σ) τ := by
  -- the factor for two points, and its symmetric form
  let t : Fin n → Fin n → R := fun i j => if σ j < σ i then Parity.koszulSign R (π (σ i)) (π (σ j)) else 1
  let t' : Fin n → Fin n → R := fun i j => if i < j then t i j else t j i
  have hsymm : ∀ i j, t' i j = t' j i := fun i j => by
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [t', ite_eq_left h, ite_eq_right h.not_gt]
    · rfl
    · simp only [t', ite_eq_left h, ite_eq_right h.not_gt]
  have ht : ∀ i j, i ≠ j → t i j = t' i j * if j < i then Parity.koszulSign R (π (σ i)) (π (σ j)) else 1 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · simp only [t', ite_eq_left h, ite_eq_right h.not_gt, mul_one]
    · simp only [t', ite_eq_right h.not_gt, ite_eq_left h, t]
      rcases lt_or_gt_of_ne (σ.injective.ne hij) with h' | h'
      · rw [ite_eq_right h'.not_gt, ite_eq_left h', Parity.koszulSign_comm, Parity.koszulSign_mul_self]
      · rw [ite_eq_left h', ite_eq_right h'.not_gt, one_mul]
  calc permSign R π (σ * τ) = ∏ k, ∏ l ∈ Finset.Ioi k, (t' (τ k) (τ l) *
        if τ l < τ k then Parity.koszulSign R (π (σ (τ k))) (π (σ (τ l))) else 1) :=
        Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun l hl =>
          ht _ _ (τ.injective.ne (Finset.mem_Ioi.mp hl).ne)
    _ = (∏ k, ∏ l ∈ Finset.Ioi k, t' (τ k) (τ l)) * permSign R (π ∘ σ) τ := by
        simp only [Finset.prod_mul_distrib]
        rfl
    _ = permSign R π σ * permSign R (π ∘ σ) τ := by
        rw [prod_Ioi_perm hsymm]
        refine congrArg (· * _) (Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun l hl => ?_)
        exact ite_eq_left (Finset.mem_Ioi.mp hl)

/-- The square of the sign is one. -/
@[simp] theorem permSign_mul_self (σ : Perm (Fin n)) : permSign R π σ * permSign R π σ = 1 := by
  simp only [permSign, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun k _ => Finset.prod_eq_one fun l _ => ?_
  split_ifs
  · exact Parity.koszulSign_mul_self _ _ _
  · exact one_mul 1

/-- The signs are compatible with homomorphisms of rings. -/
theorem map_permSign {S : Type*} [CommRing S] (f : R →+* S) (σ : Perm (Fin n)) :
    f (permSign R π σ) = permSign S π σ := by
  have h : ∀ q q', f (Parity.koszulSign R q q') = Parity.koszulSign S q q' := fun q q' => by
    cases q <;> cases q' <;> simp
  simp only [permSign, map_prod, apply_ite f, h, map_one]

/-- **The sign of a transposition**: the two vectors pass each other and all vectors between them. -/
theorem permSign_swap {i j : Fin n} (h : i < j) : permSign R π (swap i j) =
    Parity.koszulSign R (π i) (π j) * ∏ k ∈ Finset.Ioo i j, Parity.koszulSign R (π i + π j) (π k) := by
  -- the first factor of a pair whose order changes lies in `[i, j)`
  have hout : ∀ k ∈ Finset.univ, k ∉ Finset.Ico i j → ∏ l ∈ Finset.Ioi k,
      (if swap i j l < swap i j k then Parity.koszulSign R (π (swap i j k)) (π (swap i j l)) else 1) = 1 := by
    intro k _ hk
    refine Finset.prod_eq_one fun l hl => ite_eq_right ?_
    rw [Finset.mem_Ioi] at hl
    rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hk
    rcases hk with hk | hk
    · rw [swap_apply_of_ne_of_ne hk.ne (hk.trans h).ne, not_lt]
      rcases eq_or_ne l i with rfl | hli
      · rw [swap_apply_left]
        exact (hk.trans h).le
      · rcases eq_or_ne l j with rfl | hlj
        · rw [swap_apply_right]
          exact hk.le
        · rw [swap_apply_of_ne_of_ne hli hlj]
          exact hl.le
    · have hl' : j < l := lt_of_le_of_lt hk hl
      rw [swap_apply_of_ne_of_ne (h.trans hl').ne' hl'.ne', not_lt]
      rcases eq_or_lt_of_le hk with rfl | hk
      · rw [swap_apply_right]
        exact (h.trans hl).le
      · rw [swap_apply_of_ne_of_ne (h.trans hk).ne' hk.ne']
        exact hl.le
  -- the pairs with the point `i`
  have hi : ∏ l ∈ Finset.Ioi i, (if swap i j l < swap i j i then
      Parity.koszulSign R (π (swap i j i)) (π (swap i j l)) else 1) =
      Parity.koszulSign R (π i) (π j) * ∏ l ∈ Finset.Ioo i j, Parity.koszulSign R (π j) (π l) := by
    have hsub : Finset.Ioc i j ⊆ Finset.Ioi i := fun l hl => Finset.mem_Ioi.mpr (Finset.mem_Ioc.mp hl).1
    rw [← Finset.prod_subset hsub fun l hl hl' => ?_, ← Finset.insert_right_Ioo h,
      Finset.prod_insert Finset.right_notMem_Ioo]
    · rw [swap_apply_left, swap_apply_right, ite_eq_left h, Parity.koszulSign_comm]
      refine congrArg (_ * ·) (Finset.prod_congr rfl fun l hl => ?_)
      have hl := Finset.mem_Ioo.mp hl
      rw [swap_apply_of_ne_of_ne hl.1.ne' hl.2.ne, ite_eq_left hl.2]
    · rw [Finset.mem_Ioi] at hl
      rw [Finset.mem_Ioc, not_and, not_le] at hl'
      rw [swap_apply_left, swap_apply_of_ne_of_ne hl.ne' (hl' hl).ne', ite_eq_right (hl' hl).not_gt]
  -- the pairs of a point between them with the point `j`
  have hb : ∀ k ∈ Finset.Ioo i j, ∏ l ∈ Finset.Ioi k, (if swap i j l < swap i j k then
      Parity.koszulSign R (π (swap i j k)) (π (swap i j l)) else 1) = Parity.koszulSign R (π i) (π k) := by
    intro k hk
    have hk := Finset.mem_Ioo.mp hk
    rw [swap_apply_of_ne_of_ne hk.1.ne' hk.2.ne, Finset.prod_eq_single j]
    · rw [swap_apply_right, ite_eq_left hk.1, Parity.koszulSign_comm]
    · intro l hl hlj
      rw [Finset.mem_Ioi] at hl
      rw [swap_apply_of_ne_of_ne (hk.1.trans hl).ne' hlj, ite_eq_right hl.not_gt]
    · exact fun h => absurd (Finset.mem_Ioi.mpr hk.2) h
  rw [permSign, ← Finset.prod_subset (Finset.subset_univ (Finset.Ico i j)) hout, ← Finset.insert_left_Ioo h,
    Finset.prod_insert Finset.left_notMem_Ioo, hi, Finset.prod_congr rfl hb, mul_assoc, ← Finset.prod_mul_distrib]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun k _ => ?_)
  rw [Parity.koszulSign_add_left, mul_comm]

/-- The sign of a transposition for points in any order. -/
theorem permSign_swap_of_ne {i j : Fin n} (h : i ≠ j) : permSign R π (swap i j) =
    Parity.koszulSign R (π i) (π j) * betweenSign R (π i + π j) π i j := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [permSign_swap π h, betweenSign, min_eq_left h.le, max_eq_right h.le]
  · rw [swap_comm, permSign_swap π h, betweenSign, min_eq_right h.le, max_eq_left h.le, Parity.koszulSign_comm,
      Parity.add_comm]

/-! ### The matrices of the permutations -/

section Matrices

variable {I : Type*} [DecidableEq I] (p : I → Parity)

variable (R) in
/-- **The matrix of the permutation `σ`** for even and odd indices: the matrix element `(x, y)` is the sign `permSign`
for the parities of `x`, if `y = x ∘ σ`, and zero otherwise. -/
def superPermMatrix (σ : Perm (Fin n)) : Matrix (Fin n → I) (Fin n → I) R := fun x y =>
  if y = x ∘ σ then permSign R (p ∘ x) σ else 0

/-- The matrix of the identity. -/
@[simp] theorem superPermMatrix_one : superPermMatrix R p (1 : Perm (Fin n)) = 1 := by
  ext x y
  rw [superPermMatrix, permSign_one, Matrix.one_apply]
  exact if_congr eq_comm rfl rfl

/-- **The matrices of the permutations are a representation of the symmetric group.** -/
theorem superPermMatrix_mul [Fintype I] (σ τ : Perm (Fin n)) :
    superPermMatrix R p σ * superPermMatrix R p τ = superPermMatrix R p (σ * τ) := by
  ext x z
  rw [Matrix.mul_apply, Finset.sum_eq_single (x ∘ σ)]
  · simp only [superPermMatrix, ite_true]
    rw [mul_ite, mul_zero, permSign_mul]
    rfl
  · intro y _ hy
    rw [superPermMatrix, ite_eq_right hy, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- **The matrix of a transposition** is the graded exchange of the indices at the two points. -/
theorem superPermMatrix_swap {i j : Fin n} (h : i ≠ j) :
    superPermMatrix R p (swap i j) = superExchangeAt R p i j := by
  ext x y
  rw [superPermMatrix, superExchangeAt]
  refine ite_congr rfl (fun _ => ?_) fun _ => rfl
  rw [permSign_swap_of_ne _ h, ← map_betweenSign _ _ _ (Int.castRingHom R), Int.cast_mul]
  refine congrArg (· * _) ?_
  simp only [Function.comp_apply]
  cases p (x i) <;> cases p (x j) <;> simp

end Matrices

/-! ### The representation of the group algebra -/

section GroupAlgebra

variable {D : Type*} [Ring D] [Algebra R D] {I : Type*} [DecidableEq I] [Fintype I] (p : I → Parity)

variable (R D) in
/-- The matrices of the permutations with entries in a ring `D`. -/
def superPermHom : Perm (Fin n) →* Matrix (Fin n → I) (Fin n → I) D where
  toFun σ := (superPermMatrix R p σ).map (algebraMap R D)
  map_one' := by rw [superPermMatrix_one, Matrix.map_one _ (map_zero _) (map_one _)]
  map_mul' σ τ := by rw [← superPermMatrix_mul, Matrix.map_mul]

/-- The matrices of the permutations commute with the multiples of the identity by elements of `D`. -/
theorem commute_scalar_superPermHom (d : D) (σ : Perm (Fin n)) :
    Commute (Matrix.scalar (Fin n → I) d) (superPermHom R D p σ) := by
  rw [commute_iff_eq]
  ext x y
  rw [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  exact (Algebra.commutes _ d).symm

variable (R) in
/-- **The representation of the group algebra** of the symmetric group with coefficients in the ring `D` by matrices
with rows and columns in `Iⁿ`. The coefficients act by multiplication from the left on all matrix elements. -/
def superPermRep : MonoidAlgebra D (Perm (Fin n)) →+* Matrix (Fin n → I) (Fin n → I) D :=
  MonoidAlgebra.liftNCRingHom (Matrix.scalar (Fin n → I)) (superPermHom R D p) (commute_scalar_superPermHom p)

/-- The matrix elements: `∑_σ ± A(σ)`, where the sum runs over the permutations with `y = x ∘ σ`. -/
theorem superPermRep_apply (A : MonoidAlgebra D (Perm (Fin n))) (x y : Fin n → I) :
    superPermRep R p A x y =
      ∑ σ : Perm (Fin n), if y = x ∘ σ then permSign R (p ∘ x) σ • A.coeff σ else 0 := by
  induction A using MonoidAlgebra.induction_linear with
  | zero => simp
  | add A B hA hB =>
    rw [map_add, Matrix.add_apply, hA, hB, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs
    · rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, smul_add]
    · exact add_zero 0
  | single σ d =>
    rw [superPermRep, MonoidAlgebra.liftNCRingHom_single, Finset.sum_eq_single σ]
    · rw [Matrix.scalar_apply, Matrix.diagonal_mul, MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      change d * algebraMap R D (superPermMatrix R p σ x y) = _
      rw [superPermMatrix, apply_ite (algebraMap R D), map_zero, mul_ite, mul_zero, Algebra.smul_def, Algebra.commutes]
    · intro τ _ h
      rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne h, smul_zero, ite_self]
    · exact fun h => absurd (Finset.mem_univ _) h

variable {J : Type*} [DecidableEq J] [Fintype J] {ι : Fin n → J}

/-- The matrix elements of `F` in the row `ι` as an element of the group algebra: `∑_σ F(ι, ι ∘ σ) σ`. -/
def rowElement (ι : Fin n → J) (F : Matrix (Fin n → J) (Fin n → J) D) : MonoidAlgebra D (Perm (Fin n)) :=
  .ofCoeff (Finsupp.equivFunOnFinite.symm fun σ => F ι (ι ∘ σ))

omit [DecidableEq J] [Fintype J] in
/-- The coefficients of `rowElement`. -/
@[simp] theorem coeff_rowElement (F : Matrix (Fin n → J) (Fin n → J) D) (σ : Perm (Fin n)) :
    (rowElement ι F).coeff σ = F ι (ι ∘ σ) := rfl

variable (R) in
/-- **From even indices to all parities.** Let `ι` be a row, and let `F` be a matrix with the property
`F(ι ∘ σ, ι ∘ τ) = F(ι, ι ∘ σ⁻¹τ)` for all permutations `σ`, `τ`. This holds if the `n` indices in `ι` are different and
`F` does not change under permutations of the values of the indices. If `H F = F H'` for the matrices of two elements
`H`, `H'` of the group algebra, all indices being even, then `∑_σ F(ι, ι ∘ σ) σ` satisfies the same equation in the
representations for all parities. -/
theorem superPermRep_rowElement_comm {F : Matrix (Fin n → J) (Fin n → J) D}
    (hF : ∀ σ τ : Perm (Fin n), F (ι ∘ σ) (ι ∘ τ) = F ι (ι ∘ (σ⁻¹ * τ : Perm (Fin n))))
    {H H' : MonoidAlgebra D (Perm (Fin n))}
    (h : superPermRep R (fun _ => .even) H * F = F * superPermRep R (fun _ => .even) H') :
    superPermRep R p H * superPermRep R p (rowElement ι F) =
      superPermRep R p (rowElement ι F) * superPermRep R p H' := by
  rw [← map_mul, ← map_mul]
  refine congrArg (superPermRep R p) (MonoidAlgebra.ext (Finsupp.ext fun τ => ?_))
  have hl : (superPermRep R (fun _ => .even) H * F : Matrix (Fin n → J) (Fin n → J) D) ι (ι ∘ τ) =
      (H * rowElement ι F).coeff τ := by
    rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype _ _ fun _ => zero_mul _, Matrix.mul_apply]
    simp only [superPermRep_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_eq_single (ι ∘ σ)]
    · rw [ite_eq_left rfl, coeff_rowElement, ← hF, show (fun _ : J => Parity.even) ∘ ι = fun _ => .even from rfl,
        permSign_even, one_smul]
    · intro w _ hw
      rw [ite_eq_right hw, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  have hr : (F * superPermRep R (fun _ => .even) H' : Matrix (Fin n → J) (Fin n → J) D) ι (ι ∘ τ) =
      (rowElement ι F * H').coeff τ := by
    rw [MonoidAlgebra.coeff_mul_apply_right, Finsupp.sum_fintype _ _ fun _ => mul_zero _, Matrix.mul_apply]
    simp only [superPermRep_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_eq_single (ι ∘ (τ * σ⁻¹ : Perm (Fin n)))]
    · rw [ite_eq_left, coeff_rowElement]
      · rw [show (fun _ : J => Parity.even) ∘ (ι ∘ (τ * σ⁻¹ : Perm (Fin n))) = fun _ => .even from rfl, permSign_even,
          one_smul]
      · funext k
        simp
    · intro w _ hw
      rw [ite_eq_right, mul_zero]
      rintro hw'
      refine hw (funext fun k => ?_)
      have := congrFun hw' (σ⁻¹ k)
      simpa using this.symm
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [← hl, ← hr, h]

end GroupAlgebra

end VertexAlgebraTools
