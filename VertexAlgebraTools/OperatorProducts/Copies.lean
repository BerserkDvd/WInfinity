module

public import VertexAlgebraTools.OperatorProducts.BaseChange
public import VertexAlgebraTools.OperatorProducts.EvenGenerators

/-!
# Commuting copies of a list of operator products

A list of linear operator products (`LinearOPE`) consists of generators with parities, their brackets and their
central terms. If it satisfies skew-symmetry and the Jacobi identity, then its vertex superalgebra `Voa D` has a basis
of ordered words in the generators and their derivatives.

* `copies J D`: one copy of the list `D` for every element of `J`. Generators of different copies have regular operator
  products. If `D` satisfies skew-symmetry and the Jacobi identity, then so does `copies J D`
  (`IsLie.copies`). So its vertex algebra has a basis of ordered words. The copies are compatible
  with a change of the base ring (`VertexAlgebraTools.copies_baseChange`).
* A family of vectors in a vertex superalgebra has the operator products `copies J D` if and only if the vectors of each
  copy have the operator products `D` (`VertexAlgebraTools.hasOPE_copy`) and the vectors of different copies commute
  (`VertexAlgebraTools.hasOPE_of_copies`).
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra LinearOPE

/-! ### Copies -/

section Copies

variable {R G J : Type*} [CommRing R] [DecidableEq J]

variable (J) in
/-- One copy of the operator products `D` for every element of `J`. Different copies commute. -/
def LinearOPE.copies (D : LinearOPE R G) : LinearOPE R (J × G) where
  par x := D.par x.2
  lin x y := if x.1 = y.1 then (D.lin x.2 y.2).mapDomain (Prod.mk x.1) else 0
  simple x y := if x.1 = y.1 then D.simple x.2 y.2 else 0
  double x y := if x.1 = y.1 then D.double x.2 y.2 else 0
  lin_par x y c hc := by
    classical
    split_ifs at hc with h
    · obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
      exact D.lin_par _ _ _ hc'
    · simp at hc
  simple_par x y h := by
    split_ifs
    · exact D.simple_par _ _ h
    · rfl
  double_par x y h := by
    split_ifs
    · exact D.double_par _ _ h
    · rfl

instance (D : LinearOPE R G) [IsEven D] : IsEven (copies J D) where
  par_eq x := IsEven.par_eq (D := D) x.2

variable {D : LinearOPE R G}

/-- The simple pole of two generators of the same copy. -/
theorem LinearOPE.copies_lin_self (i : J) (x y : G) :
    (copies J D).lin (i, x) (i, y) = (D.lin x y).mapDomain (Prod.mk i) := ite_eq_left rfl

/-- Generators of different copies have no linear term in the simple pole. -/
theorem LinearOPE.copies_lin_ne {i j : J} (h : i ≠ j) (x y : G) : (copies J D).lin (i, x) (j, y) = 0 := ite_eq_right h

/-- The central term in the simple pole of two generators of the same copy. -/
theorem LinearOPE.copies_simple_self (i : J) (x y : G) : (copies J D).simple (i, x) (i, y) = D.simple x y :=
    ite_eq_left rfl

/-- Generators of different copies have no central term in the simple pole. -/
theorem LinearOPE.copies_simple_ne {i j : J} (h : i ≠ j) (x y : G) : (copies J D).simple (i, x) (j, y) = 0 :=
    ite_eq_right h

/-- The double pole of two generators of the same copy. -/
theorem LinearOPE.copies_double_self (i : J) (x y : G) : (copies J D).double (i, x) (i, y) = D.double x y :=
    ite_eq_left rfl

/-- Generators of different copies have no double pole. -/
theorem LinearOPE.copies_double_ne {i j : J} (h : i ≠ j) (x y : G) : (copies J D).double (i, x) (j, y) = 0 :=
    ite_eq_right h

omit [DecidableEq J] in
/-- A linear combination of generators of one copy. -/
private theorem linComb_copy {M : Type*} [AddCommGroup M] [Module R M] (i : J) (l : G →₀ R) (v : J × G → M) :
    Finsupp.linearCombination R v (l.mapDomain (Prod.mk i)) = Finsupp.linearCombination R (fun x => v (i, x)) l := by
  rw [Finsupp.linearCombination_mapDomain]; rfl

omit [DecidableEq J] in
/-- The embedding of a copy commutes with linear combinations. -/
private theorem mapDomain_linComb (i : J) (l : G →₀ R) (v : G → G →₀ R) :
    Finsupp.linearCombination R (fun x => (v x).mapDomain (Prod.mk i)) l =
      (Finsupp.linearCombination R v l).mapDomain (Prod.mk i) :=
  (map_linComb (Finsupp.lmapDomain R R (Prod.mk i)) v l).symm

/-- The copies of a list of operator products with skew-symmetry and the Jacobi identity have these properties. -/
theorem LinearOPE.IsLie.copies (h : IsLie D) : IsLie (copies J D) where
  lin_skew := by
    rintro ⟨i, x⟩ ⟨j, y⟩
    by_cases e : i = j
    · subst e
      rw [copies_lin_self, copies_lin_self, h.lin_skew x y]
      exact Finsupp.mapDomain_smul _ _
    · rw [copies_lin_ne e, copies_lin_ne (Ne.symm e), smul_zero]
  simple_skew := by
    rintro ⟨i, x⟩ ⟨j, y⟩
    by_cases e : i = j
    · subst e
      rw [copies_simple_self, copies_simple_self, h.simple_skew x y]; rfl
    · rw [copies_simple_ne e, copies_simple_ne (Ne.symm e), mul_zero]
  double_symm := by
    rintro ⟨i, x⟩ ⟨j, y⟩
    by_cases e : i = j
    · subst e
      rw [copies_double_self, copies_double_self, h.double_symm x y]; rfl
    · rw [copies_double_ne e, copies_double_ne (Ne.symm e), mul_zero]
  lin_jacobi := by
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩
    by_cases e : i = j <;> by_cases e' : j = k
    · subst e e'
      simp only [copies_lin_self, linComb_copy, mapDomain_linComb]
      rw [← Finsupp.mapDomain_smul, ← Finsupp.mapDomain_add, ← Finsupp.mapDomain_smul]
      exact congrArg _ (h.lin_jacobi x y z)
    · subst e
      simp only [copies_lin_self, linComb_copy, copies_lin_ne e', map_zero, smul_zero, linComb_eq_zero fun _ => rfl,
        add_zero]
    · subst e'
      simp only [copies_lin_self, linComb_copy, copies_lin_ne e, copies_lin_ne (Ne.symm e), map_zero, smul_zero,
        linComb_eq_zero fun _ => rfl, add_zero]
    · by_cases e'' : i = k
      · subst e''
        simp only [copies_lin_self, linComb_copy, copies_lin_ne e, copies_lin_ne e', map_zero, smul_zero,
          linComb_eq_zero fun _ => rfl, add_zero]
      · simp only [copies_lin_ne e, copies_lin_ne e', copies_lin_ne e'', map_zero, smul_zero, add_zero]
  simple_jacobi := by
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩
    by_cases e : i = j <;> by_cases e' : j = k
    · subst e e'
      simp only [copies_lin_self, linComb_copy, copies_simple_self]
      exact h.simple_jacobi x y z
    · subst e
      simp only [copies_lin_self, linComb_copy, copies_lin_ne e', copies_simple_ne e', map_zero, mul_zero,
        linComb_eq_zero fun _ => rfl, add_zero]
    · subst e'
      simp only [copies_lin_self, linComb_copy, copies_lin_ne e, copies_simple_ne (Ne.symm e), map_zero, mul_zero,
        linComb_eq_zero fun _ => rfl, add_zero]
    · by_cases e'' : i = k
      · subst e''
        simp only [copies_lin_self, linComb_copy, copies_lin_ne e, copies_lin_ne e', copies_simple_ne e, map_zero,
          mul_zero, linComb_eq_zero fun _ => rfl, add_zero]
      · simp only [copies_lin_ne e, copies_lin_ne e', copies_lin_ne e'', map_zero, mul_zero, add_zero]
  double_inv := by
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩
    by_cases e : i = j <;> by_cases e' : j = k
    · subst e e'
      simp only [copies_lin_self, linComb_copy, copies_double_self]
      exact h.double_inv x y z
    · subst e
      simp only [copies_lin_self, linComb_copy, copies_lin_ne e', copies_double_ne e', map_zero, mul_zero,
        linComb_eq_zero fun _ => rfl]
    · subst e'
      simp only [copies_lin_self, linComb_copy, copies_lin_ne e, copies_double_ne (Ne.symm e), map_zero, mul_zero,
        linComb_eq_zero fun _ => rfl]
    · simp only [copies_lin_ne e, copies_lin_ne e', map_zero, mul_zero]

/-- The copies are compatible with a change of the base ring. -/
theorem copies_baseChange {S : Type*} [CommRing S] {f : R →+* S} {D' : LinearOPE S G} (h : IsBaseChangeOf f D D') :
    IsBaseChangeOf f (copies J D) (copies J D') where
  par := funext fun x => congrFun h.par x.2
  lin := by
    rintro ⟨i, x⟩ ⟨j, y⟩
    by_cases e : i = j
    · subst e
      rw [copies_lin_self, copies_lin_self, h.lin]
      exact Finsupp.mapDomain_mapRange _ _ _ (map_zero f) (map_add f)
    · rw [copies_lin_ne e, copies_lin_ne e, Finsupp.mapRange_zero]
  simple := by
    rintro ⟨i, x⟩ ⟨j, y⟩
    by_cases e : i = j
    · subst e; rw [copies_simple_self, copies_simple_self, h.simple]
    · rw [copies_simple_ne e, copies_simple_ne e, map_zero]
  double := by
    rintro ⟨i, x⟩ ⟨j, y⟩
    by_cases e : i = j
    · subst e; rw [copies_double_self, copies_double_self, h.double]
    · rw [copies_double_ne e, copies_double_ne e, map_zero]

/-- **The vectors of one copy** have the operator products `D`. -/
theorem hasOPE_copy [Algebra ℚ R] {W : Type*} [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W] {φ : J × G → W}
    (h : HasOPE (copies J D) φ) (i : J) : HasOPE D fun x => φ (i, x) :=
  h.restrict_of (Prod.mk i) (fun _ => rfl) (copies_lin_self i) (fun x y => (copies_simple_self i x y).symm)
    fun x y => (copies_double_self i x y).symm

/-- **Commuting copies.** If the vectors of each copy have the operator products `D` and the vectors of different copies
commute, then all vectors together have the operator products `copies J D`. -/
theorem hasOPE_of_copies [Algebra ℚ R] {W : Type*} [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W]
    {φ : J × G → W} (h : ∀ i, HasOPE D fun x => φ (i, x))
    (hne : ∀ {i j}, i ≠ j → ∀ x y (n : ℕ), prod (𝕜 := R) (n : ℤ) (φ (i, x)) (φ (j, y)) = 0) :
    HasOPE (copies J D) φ where
  homog x := (h x.1).homog x.2
  zero := by
    rintro ⟨i, x⟩ ⟨j, y⟩
    by_cases e : i = j
    · subst e
      rw [copies_lin_self, copies_simple_self, linComb_copy]
      exact (h i).zero x y
    · rw [copies_lin_ne e, copies_simple_ne e, map_zero, zero_smul, add_zero]
      exact hne e x y 0
  one := by
    rintro ⟨i, x⟩ ⟨j, y⟩
    by_cases e : i = j
    · subst e
      rw [copies_double_self]
      exact (h i).one x y
    · rw [copies_double_ne e, zero_smul]
      exact hne e x y 1
  ge_two := by
    rintro ⟨i, x⟩ ⟨j, y⟩ n hn
    by_cases e : i = j
    · subst e; exact (h i).ge_two x y n hn
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
      exact hne e x y n

end Copies

end VertexAlgebraTools
