module

public import VertexAlgebraTools.DifferentialOperators.SignedPermutations
public import VertexAlgebraTools.DifferentialOperators.TwoKinds

import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Second-order operators with exchange interactions, for all numbers of even and odd indices

Let `P_{ij}` be the graded exchange of the matrix indices at the points `xᵢ` and `xⱼ`, for a set `I` of even and odd
indices (`superExchangeAt`). Consider the operators

`H = ∑ᵢ mᵢ∂ᵢ² - ∑_{i≠j} (xᵢ - xⱼ)⁻² (w_{ij} + ε P_{ij})`

with numbers `mᵢ`, `ε`, `w_{ij}` (`matrixSecondOrder m (exchangePotential p ε w)`), for example the spin Calogero
Hamiltonian for particles of one kind (`superTwoKindPotential_true`). They contain the matrix indices only through
permutations of the points: `H` is the image of an element of the group algebra of the symmetric group, with
differential operators as coefficients (`superPermRep_exchangeElement`).

**From even indices to all parities** (`isNormalizedMatrix_rowElement`, `matrixCommutesWith_rowElement`). Let the `mᵢ`
be units. Let `F` be the normalized matrix with the exponents `λᵢ` that commutes with `H`, for a set `J` of even indices
with at least `n` elements. Take a row `ι` with `n` different indices. For all sets `I` of even and odd indices the
matrix with the elements

`∑_σ ± F(ι, ι ∘ σ)`,

where the sum runs over the permutations `σ` with `y = x ∘ σ`, and `±` is the sign of `σ` for the parities of `x`, is
normalized and commutes with the operator `H` for `I`. If there is only one such matrix, this gives an explicit formula
for it in terms of even indices. For the spin Calogero Hamiltonian the second statement is
`superKindCalogero_rowElement`.

*Proof.* The matrix `F` does not change under permutations of the values of the indices, because there is only one such
matrix (`eq_of_matrixCommutesWith`). So the equation for `F` is an equation in the group algebra
(`superPermRep_rowElement_comm`).

*Sources.* That only the relations of the operators `P_{ij}` matter, and not their representation, is observed for the
Calogero–Sutherland model with spin by B. Basu-Mallick, arXiv:hep-th/9602107, section 1. For even and odd spins it is
used by B. Basu-Mallick, H. Ujino and M. Wadati, arXiv:hep-th/9904167, section 2.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open Calogero Equiv
open PsiDS

variable {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ} {I : Type*} [DecidableEq I] [Fintype I] (p : I → Parity)

/-- The matrix of functions `∑_{i≠j} (xᵢ - xⱼ)⁻² (w_{ij} + ε P_{ij})` with the graded exchange `P_{ij}`. -/
def exchangePotential (ε : R) (w : Fin n → Fin n → R) : Matrix (Fin n → I) (Fin n → I) (ConfigRing n R) :=
  ∑ i, ∑ j, Matrix.scalar (Fin n → I) (ConfigRing.invDiff0 i j) ^ 2 *
    (w i j • 1 + ε • superExchangeAt (ConfigRing n R) p i j)

/-- The element `∑ᵢ mᵢ∂ᵢ² - ∑_{i≠j} (xᵢ - xⱼ)⁻² (w_{ij} + ε (i j))` of the group algebra of the symmetric group, where
`(i j)` is the transposition of the points `i` and `j`. -/
def exchangeElement (m : Fin n → R) (ε : R) (w : Fin n → Fin n → R) :
    MonoidAlgebra (MultivarPsiDO n R) (Perm (Fin n)) :=
  .single 1 (∑ i, m i • xi i ^ 2 - ∑ i, ∑ j, w i j • ofCoeff (ConfigRing.invDiff0 i j ^ 2)) -
    ∑ i, ∑ j, .single (swap i j) (ε • ofCoeff (ConfigRing.invDiff0 i j ^ 2))

/-- **The operator with exchange interactions is the image of an element of the group algebra**, for all parities. -/
theorem superPermRep_exchangeElement (m : Fin n → R) (ε : R) (w : Fin n → Fin n → R) :
    superPermRep R p (exchangeElement m ε w) = matrixSecondOrder m (exchangePotential p ε w) := by
  let φ : ConfigRing n R →ₐ[R] MultivarPsiDO n R := ofCoeffAlgHom (𝕜 := R) (D := CommDerivFamily.configRing n R)
  let S := Matrix.scalar (α := MultivarPsiDO n R) (Fin n → I)
  have hS (f : ConfigRing n R) : φ.mapMatrix (Matrix.scalar (Fin n → I) f) = S (φ f) := by
    ext x y
    rw [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.scalar_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      Matrix.diagonal_apply, apply_ite φ, map_zero]
  have hsingle (σ : Perm (Fin n)) (d : MultivarPsiDO n R) :
      superPermRep R p (.single σ d) = S d * superPermHom R _ p σ := MonoidAlgebra.liftNCRingHom_single _ _ _ _ _
  -- the interaction of two particles
  have h (i j : Fin n) : φ.mapMatrix (Matrix.scalar (Fin n → I) (ConfigRing.invDiff0 i j) ^ 2 *
      (w i j • 1 + ε • superExchangeAt (ConfigRing n R) p i j)) =
        S (w i j • φ (ConfigRing.invDiff0 i j ^ 2)) +
          S (ε • φ (ConfigRing.invDiff0 i j ^ 2)) * superPermHom R _ p (swap i j) := by
    by_cases hij : i = j
    · subst hij
      rw [ConfigRing.invDiff0_self, map_zero, zero_pow two_ne_zero, zero_mul, map_zero, zero_pow two_ne_zero, map_zero,
        smul_zero, smul_zero, map_zero, zero_mul, add_zero]
    · have h1 : superPermHom R (MultivarPsiDO n R) p (swap i j) = superExchangeAt (MultivarPsiDO n R) p i j := by
        change (superPermMatrix R p (swap i j)).map (algebraMap R (MultivarPsiDO n R)) = _
        rw [superPermMatrix_swap p hij, superExchangeAt_map]
      have h2 : φ.mapMatrix (superExchangeAt (ConfigRing n R) p i j) = superExchangeAt (MultivarPsiDO n R) p i j :=
        superExchangeAt_map p (φ : ConfigRing n R →+* MultivarPsiDO n R) i j
      have h3 (r : R) (d : MultivarPsiDO n R) : S (r • d) = r • S d := by
        ext x y
        rw [Matrix.smul_apply, Matrix.scalar_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.diagonal_apply,
          smul_ite, smul_zero]
      rw [map_mul, map_pow, hS, map_add, map_smul, map_smul, map_one, h2, h1, h3, h3, map_pow φ, map_pow S, mul_add,
        mul_smul_comm, mul_smul_comm, mul_one, smul_mul_assoc]
  have h4 : (exchangePotential p ε w).map ofCoeff = φ.mapMatrix (exchangePotential p ε w) := rfl
  rw [matrixSecondOrder, h4, exchangePotential]
  simp only [exchangeElement, map_sub, map_sum, hsingle, h, map_one, mul_one, Finset.sum_add_distrib]
  rw [← sub_sub]
  rfl

/-- **The coefficients of the matrix elements** of an element of the group algebra. -/
theorem coeffMono_superPermRep (A : MonoidAlgebra (MultivarPsiDO n R) (Perm (Fin n))) (x y : Fin n → I)
    (α : Fin n → ℤ) : (superPermRep R p A x y).coeffMono α =
      ∑ σ : Perm (Fin n), if y = x ∘ σ then permSign R (p ∘ x) σ • (A.coeff σ).coeffMono α else 0 := by
  rw [superPermRep_apply, coeffMono_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs
  · exact coeffMono_smul _ _ _
  · rfl

/-- An endomorphism of the ring of coefficients acts on the matrices of the group algebra. -/
private theorem map_superPermRep (f : MultivarPsiDO n R →ₐ[R] MultivarPsiDO n R)
    (A : MonoidAlgebra (MultivarPsiDO n R) (Perm (Fin n))) :
    (superPermRep R p A).map f = superPermRep R p (.ofCoeff (A.coeff.mapRange f (map_zero f))) := by
  refine Matrix.ext fun x y => ?_
  rw [Matrix.map_apply, superPermRep_apply, superPermRep_apply]
  refine (map_sum f _ _).trans (Finset.sum_congr rfl fun σ _ => ?_)
  rw [apply_ite f, map_zero, map_smul]
  rfl

/-! ### From even indices to all parities -/

section Even

variable {J : Type*} [DecidableEq J] [Fintype J] (ι : Fin n ↪ J)
  {F : Matrix (Fin n → J) (Fin n → J) (MultivarPsiDO n R)}

omit [Fintype J] in
/-- **The matrix for even and odd indices is normalized**, if `F` is normalized: it has the elements
`∑_σ ± F(ι, ι ∘ σ)`, where the sum runs over the permutations with `y = x ∘ σ`. -/
theorem isNormalizedMatrix_rowElement (hF : IsNormalizedMatrix F) :
    IsNormalizedMatrix (superPermRep R p (rowElement ι F)) := by
  have hc := coeffMono_superPermRep p (rowElement ι F)
  refine ⟨fun x y β k hk => ?_, fun x y => ?_, fun x y s => ?_⟩
  · rw [hc]
    exact Finset.sum_eq_zero fun σ _ => by rw [coeff_rowElement, hF.nonPos _ _ β k hk, smul_zero, ite_self]
  · -- only the identity contributes to the leading coefficient
    have h1 (σ : Perm (Fin n)) : coeffFam (F ι (ι ∘ σ)) 0 = if σ = 1 then 1 else 0 := by
      rw [hF.leading]
      refine if_congr ⟨fun h => Equiv.ext fun k => (ι.injective (congrFun h k)).symm, ?_⟩ rfl rfl
      rintro rfl; rfl
    refine (hc x y _).trans ((Finset.sum_eq_single 1 (fun σ _ hσ => ?_) fun h => absurd (Finset.mem_univ _) h).trans ?_)
    · refine ite_eq_right_iff.mpr fun _ => ?_
      exact (congrArg _ ((h1 σ).trans (ite_eq_right hσ))).trans (smul_zero _)
    · refine (if_congr eq_comm ?_ rfl : _ = if x = y then (1 : ConfigRing n R) else 0)
      rw [permSign_one, one_smul]
      exact (h1 1).trans (ite_eq_left rfl)
  · refine (congrArg (· ∈ _) (hc x y _)).mpr (Submodule.sum_mem _ fun σ _ => ?_)
    split_ifs
    · exact Submodule.smul_mem _ _ (hF.mem _ _ s)
    · exact Submodule.zero_mem _

/-- **The matrix for even and odd indices commutes with the operator with the graded exchange.** Here `F` is the
normalized matrix for even indices that commutes with the operator with the exchange, and the `mᵢ` are units. -/
theorem matrixCommutesWith_rowElement {m lam : Fin n → R} (hm : ∀ i, IsUnit (m i)) {ε : R} {w : Fin n → Fin n → R}
    (hF : IsNormalizedMatrix F)
    (hC : MatrixCommutesWith (matrixSecondOrder m (exchangePotential (fun _ => .even) ε w)) lam F) :
    MatrixCommutesWith (matrixSecondOrder m (exchangePotential p ε w)) lam (superPermRep R p (rowElement ι F)) := by
  -- the matrix `F` does not change under permutations of the values of the indices
  have hinv (g : Perm J) : F.submatrix (g ∘ ·) (g ∘ ·) = F := by
    let e : (Fin n → J) ≃ (Fin n → J) := Equiv.arrowCongr (Equiv.refl _) g
    have he (x : Fin n → J) : e x = g ∘ x := rfl
    have hH (A : MonoidAlgebra (MultivarPsiDO n R) (Perm (Fin n))) :
        (superPermRep R (fun _ : J => .even) A).submatrix e e = superPermRep R (fun _ => .even) A := by
      refine Matrix.ext fun x y => ?_
      rw [Matrix.submatrix_apply, superPermRep_apply, superPermRep_apply]
      refine Finset.sum_congr rfl fun σ _ => if_congr ?_ rfl rfl
      rw [he, he, Function.comp_assoc]
      exact g.injective.comp_left.eq_iff
    refine eq_of_matrixCommutesWith hm (exchangePotential (fun _ => .even) ε w) (lam := lam)
      ⟨fun x y => hF.nonPos _ _, fun x y => ?_, fun x y s => hF.mem _ _ s⟩ hF ?_ hC
    · rw [Matrix.submatrix_apply, hF.leading]
      exact if_congr g.injective.comp_left.eq_iff rfl rfl
    · rw [← superPermRep_exchangeElement, MatrixCommutesWith, map_superPermRep] at hC ⊢
      have h1 := congrArg (fun A => A.submatrix e e) hC
      simp only [← Matrix.submatrix_mul_equiv _ _ _ e _, hH] at h1
      exact h1
  rw [← superPermRep_exchangeElement, MatrixCommutesWith, map_superPermRep] at hC ⊢
  refine superPermRep_rowElement_comm R p (fun σ τ => ?_) hC
  have h1 := congrFun (congrFun (hinv ((σ⁻¹).viaEmbedding ι)) (ι ∘ σ)) (ι ∘ τ)
  rw [Matrix.submatrix_apply] at h1
  rw [← h1]
  refine congrArg₂ F (funext fun k => ?_) (funext fun k => ?_)
  · simp [Equiv.Perm.viaEmbedding_apply]
  · simp [Equiv.Perm.viaEmbedding_apply]

end Even

/-! ### The spin Calogero Hamiltonian for particles of one kind -/

omit [Algebra ℚ R] in
/-- For particles of one kind the interaction of the spin Calogero Hamiltonian is the graded exchange. -/
theorem superTwoKindPotential_true (ε : R) (w : Fin n → Fin n → R) :
    superTwoKindPotential p ε w (fun _ => true) = exchangePotential p ε w := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij; rw [ConfigRing.invDiff0_self, map_zero, zero_pow two_ne_zero, zero_mul, zero_mul]
  · rw [superCasimir_superSpinUnit_same p hij rfl]

omit [Algebra ℚ R] in
/-- The same for even indices. -/
theorem twoKindPotential_true (ε : R) (w : Fin n → Fin n → R) :
    twoKindPotential (I := I) ε w (fun _ => true) = exchangePotential (fun _ => .even) ε w := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij; rw [ConfigRing.invDiff0_self, map_zero, zero_pow two_ne_zero, zero_mul, zero_mul]
  · rw [casimir_spinUnit_same hij rfl, superExchangeAt_even]

/-- **The spin Calogero Hamiltonian for particles of one kind, from even indices to all parities.** Let the normalized
matrix `F` commute with the Hamiltonian for the even indices `J`, and let `ι` be a row with `n` different indices. Then
the matrix with the elements `∑_σ ± F(ι, ι ∘ σ)` commutes with the Hamiltonian for the indices `I` with the parities
`p`. -/
theorem superKindCalogero_rowElement {J : Type*} [DecidableEq J] [Fintype J] (ι : Fin n ↪ J)
    {F : Matrix (Fin n → J) (Fin n → J) (MultivarPsiDO n R)} {m : Fin n → Rˣ} {ε : R} {lam : Fin n → R}
    (hF : IsNormalizedMatrix F) (hC : MatrixCommutesWith (kindCalogero m ε fun _ => true) lam F) :
    MatrixCommutesWith (superKindCalogero p m ε fun _ => true) lam (superPermRep R p (rowElement ι F)) := by
  rw [kindCalogero, twoKindCalogero, twoKindPotential_true] at hC
  rw [superKindCalogero, superTwoKindCalogero, superTwoKindPotential_true]
  exact matrixCommutesWith_rowElement p ι (fun i => (m i).isUnit) hF hC

end VertexAlgebraTools
