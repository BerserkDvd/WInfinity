module

public import RectangularW.Sphere.FirstKind
public import RectangularW.Super.Calogero.CalogeroCorrelators
public import RectangularW.Super.Vacuum
public import VertexAlgebraTools.DifferentialOperators.SignedPermutations

import RectangularW.Correlators.Universal
import RectangularW.Sphere.Submatrices
import RectangularW.Super.MiuraSequence
import RectangularW.Super.VacuumWeights
import VertexAlgebraTools.Series.Hahn
import VertexAlgebraTools.DifferentialOperators.ExchangeOperators
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The correlators of `W_{1+∞}` with matrix coefficients for even and odd indices

Let `p` be the parities of the matrix indices, with at least two indices. This file contains the vacuum correlators of
the coefficients `t₀ = 1`, `tₛ₊₁ = ε₁uₛ` of the Miura operator for `𝔤𝔩(K₁|K₂)`.

**The correlators are those of ordinary matrices, summed over permutations** (`MatW1Inf.famCor_miuraSeq_eq_sum`). Let
`G(s)(x, y)` be the correlator of the fields `t_{sᵢ}^{xᵢyᵢ}(zᵢ)`, `i = 0, …, n-1`, with the sign for the order of the
points (`famCor`). Then for all parameters `ε₁`, `ε₃`, `c`

`G(s)(x, y) = ∑_σ sign_x(σ) A_σ(s)`,

where the sum runs over the permutations `σ` of the points with `y = x ∘ σ`. Here `A_σ(s)` is the correlator of the
fields `t_{sᵢ}^{i,σ(i)}(zᵢ)` for ordinary matrices, with `n` or more even indices and the same parameters. The sign
contains a factor `-1` for every two odd indices in `x` whose order is changed by `σ` (`permSign`). So `A_σ(s)` does not
depend on the numbers of the even and odd indices, and the explicit formula for ordinary matrices, a power `𝒟ₙ^λ`,
`λ = ε₁c`, of a sum over permutations (`RectangularW.Correlators.Universal`), gives the correlators for all `K₁|K₂`
(`sphereCor`, `MatW1Inf.famCor_miuraSeq`). The same formula holds for the generators `uₛ` in the place of the fields
`tₛ₊₁` (`MatW1Inf.famCor_gen_eq_sum`), also for `ε₁ = 0`.

* `MatW1Inf.hasSpinCalogeroCorrelators_miuraSeq`: for a unit `ε₃` the correlators are normalized and commute with the
  spin Calogero Hamiltonian

  `H = ε₃ ∑ᵢ ∂ᵢ² - ∑_{i≠j} (ε₁²/ε₃ + ε₁P_{ij}) (xᵢ - xⱼ)⁻²`

  with the graded exchange `P_{ij}` of the matrix indices.
* `eq_spherePow_iff`: the operator `spherePow` with the coefficients `sphereCor` is the only normalized matrix of
  operators with the exponents `λ` that commutes with `H`.

*Proof.* The operator `H` contains the matrix indices only through permutations of the points. So the equation for `n`
even indices is an equation in the group algebra of the symmetric group, and it holds for the matrices of the
permutations with the graded sign (`VertexAlgebraTools.DifferentialOperators.ExchangeOperators`). This gives a
normalized matrix that commutes with `H`, and there is only one. For arbitrary parameters one compares both sides over
the field of rational functions of `ε₁`, `ε₃`, `c`, where `ε₃` is a unit, and specializes. The correlators for ordinary
matrices do not depend on their size (`RectangularW.Sphere.Submatrices`). The formula for the generators follows over
the ring of polynomials in `ε₁`, `ε₃`, `c`, where the common factor `ε₁ⁿ` can be removed.

*Sources.* For even indices see `RectangularW.Sphere.FirstKind`. For even and odd indices the Hamiltonian is in C. Ahn
and W. M. Koo, arXiv:hep-th/9505060, section 4.
-/

@[expose] public section

noncomputable section

namespace RectangularW.Super

open VertexAlgebraTools VertexSuperAlgebra Calogero Ser
open PsiDS

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] (p : I → Parity) {n : ℕ}

/-! ### The Miura operator of the first kind -/

section Correlators

variable [Nontrivial I]

/-- **The Miura operator of `W_{1+∞}` with matrix coefficients has spin Calogero correlators**, for all parities of the
matrix indices, all `ε₁`, all units `ε₃` and all `c` in a commutative `ℚ`-algebra. The mass is `ε₃`, and the exponent is
`ε₁c`. -/
theorem MatW1Inf.hasSpinCalogeroCorrelators_miuraSeq (ε₁ : R) (ε₃ : Rˣ) (c : R) :
    HasSpinCalogeroCorrelators p (vacExp p ε₁ (ε₃ : R) c) ε₁ (fun _ : Unit => true) (fun _ => ε₃) (fun _ => ε₁ * c)
      fun _ => miuraSeq ε₁ (gen p ε₁ (ε₃ : R) c) :=
  hasSpinCalogeroCorrelators_of_isMatrixMiura (weightGrading_cftType p ε₁ (ε₃ : R) c)
    (fun _ hd _ hx => vacExp_eq_zero_of_mem_wt hd hx) vacExp_vac (fun _ _ _ => rfl)
    (fun _ s a b => by
      cases s with
      | zero => exact Submodule.smul_mem _ _ vac_mem_wt
      | succ s => exact Submodule.smul_mem _ _ (by exact_mod_cast gen_mem_wt s a b))
    (fun _ => gen_matrixOPE.miuraSeq_homog) vacExp_odd (gen_mem_wt 0) (gen_homog 0) (fun a b _ => gen_mem_wt 1 a b)
    (fun a b _ => gen_homog 1 a b)
    (fun _ => gen_matrixOPE.isMatrixMiura (Units.inv_mul_cancel_right ε₁ ε₃)) (fun _ _ _ => rfl) fun _ _ h =>
      absurd rfl h

end Correlators

/-! ### The correlators as sums over permutations -/

/-- **The correlators of one kind of Miura operators for even and odd indices**, as rational functions: the sum over the
permutations `σ` of the points with `y = x ∘ σ` of the coefficients of the power `𝒟ₙ^λ` for ordinary matrices, with
different matrix indices `0, …, n-1` in the rows and `σ(0), …, σ(n-1)` in the columns, multiplied by the sign of `σ` for
the parities of `x`. -/
def sphereCor (ε₁ ε₃ lam : R) (s : Fin n → ℕ) (x y : Fin n → I) : ConfigRing n R :=
  ∑ σ : Equiv.Perm (Fin n), if y = x ∘ σ then permSign R (p ∘ x) σ •
    RectangularW.sphereCor ε₁ ε₃ lam s (Sum.inl : Fin n → Fin n ⊕ Bool) (Sum.inl ∘ σ) else 0

omit [DecidableEq I] [Fintype I] in
/-- The expansion of these functions under a homomorphism of the base rings. -/
theorem map_expand_sphereCor [DecidableEq I] {R' : Type*} [CommRing R'] [Algebra ℚ R'] (f : R →+* R') (ε₁ ε₃ lam : R)
    (s : Fin n → ℕ) (x y : Fin n → I) : Ser.map f n (expand R n (sphereCor p ε₁ ε₃ lam s x y)) =
      expand R' n (sphereCor p (f ε₁) (f ε₃) (f lam) s x y) := by
  rw [sphereCor, sphereCor, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs
  · rw [expand_smul, expand_smul, map_mul, Ser.map_const, map_permSign, expand_sphereCor, expand_sphereCor,
      map_serCor]
  · simp only [map_zero]

/-- **The power `𝒟ₙ^λ` for even and odd indices**, divided by `∏ᵢ (-ε₃∂ᵢ)^λ`: the matrix
`∑ₛ sphereCor p ε₁ ε₃ λ s x y ∏ᵢ (-ε₃∂ᵢ)^(-sᵢ)` of pseudo-differential operators. -/
def spherePow (ε₁ : R) (ε₃ : Rˣ) (lam : R) : Matrix (Fin n → I) (Fin n → I) (MultivarPsiDO n R) :=
  familyOperator (fun _ => ε₃) fun s x y => sphereCor p ε₁ (ε₃ : R) lam s x y

/-- The inclusion of the points into a set with two more elements. -/
private def rowIndex (n : ℕ) : Fin n ↪ Fin n ⊕ Bool := ⟨Sum.inl, Sum.inl_injective⟩

/-- The matrix for even and odd indices is the image of an element of the group algebra. -/
theorem spherePow_eq_superPermRep (ε₁ : R) (ε₃ : Rˣ) (lam : R) : spherePow (n := n) p ε₁ ε₃ lam =
    superPermRep R p (rowElement Sum.inl (RectangularW.spherePow (I := Fin n ⊕ Bool) ε₁ ε₃ lam)) := by
  let J (σ : Equiv.Perm (Fin n)) (s : Fin n → ℕ) : ConfigRing n R := invPow (fun _ => -ε₃) s •
    RectangularW.sphereCor ε₁ (ε₃ : R) lam s (Sum.inl : Fin n → Fin n ⊕ Bool) (Sum.inl ∘ σ)
  have h (σ : Equiv.Perm (Fin n)) : (rowElement (Sum.inl : Fin n → Fin n ⊕ Bool)
      (RectangularW.spherePow ε₁ ε₃ lam)).coeff σ = ofFam (J σ) := rfl
  refine Matrix.ext fun x y => NonPos.ext (nonPos_ofFam _) (fun β k hk => ?_) fun s => ?_
  · rw [coeffMono_superPermRep]
    exact Finset.sum_eq_zero fun σ _ => by rw [h, nonPos_ofFam _ β k hk, smul_zero, ite_self]
  · refine (congrFun (coeffFam_ofFam _) s).trans (Eq.trans ?_ (coeffMono_superPermRep p _ x y _).symm)
    change invPow (fun _ => -ε₃) s • ∑ σ : Equiv.Perm (Fin n), _ = _
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [h, smul_ite, smul_zero]
    refine ite_congr rfl (fun _ => ?_) fun _ => rfl
    rw [smul_comm]
    exact congrArg _ (coeffMono_ofFam (J σ) s).symm

/-! ### The Hamiltonian -/

/-- The power `𝒟ₙ^λ`, `λ = ε₁c`, for even and odd indices is normalized and commutes with the spin Calogero
Hamiltonian. -/
private theorem spherePow_spec (ε₁ : R) (ε₃ : Rˣ) (c : R) :
    IsNormalizedMatrix (spherePow (n := n) p ε₁ ε₃ (ε₁ * c)) ∧
      MatrixCommutesWith (superKindCalogero p (fun _ : Fin n => ε₃) ε₁ fun _ => true) (fun _ => ε₁ * c)
        (spherePow p ε₁ ε₃ (ε₁ * c)) := by
  have : Nontrivial (Fin n ⊕ Bool) := Sum.inr_injective.nontrivial
  have h := (eq_spherePow_iff (n := n) (I := Fin n ⊕ Bool) (ε₁ := ε₁) (c := c) (ε₃ := ε₃)).mp rfl
  rw [spherePow_eq_superPermRep]
  exact ⟨isNormalizedMatrix_rowElement p (rowIndex n) h.1, superKindCalogero_rowElement p (rowIndex n) h.1 h.2⟩

/-- **The power `𝒟ₙ^λ` for even and odd indices commutes with the spin Calogero Hamiltonian** with the graded exchange,
for `λ = ε₁c`. -/
theorem commutesWith_spherePow (ε₁ : R) (ε₃ : Rˣ) (c : R) :
    MatrixCommutesWith (superKindCalogero p (fun _ : Fin n => ε₃) ε₁ fun _ => true) (fun _ => ε₁ * c)
      (spherePow p ε₁ ε₃ (ε₁ * c)) := (spherePow_spec p ε₁ ε₃ c).2

variable {p}

/-- **The spin Calogero Hamiltonian determines the correlators.** For `λ = ε₁c` the power `𝒟ₙ^λ` for even and odd
indices is the only normalized matrix of operators with the exponents `λ` that commutes with the Hamiltonian. -/
theorem eq_spherePow_iff {ε₁ c : R} {ε₃ : Rˣ} {A : Matrix (Fin n → I) (Fin n → I) (MultivarPsiDO n R)} :
    A = spherePow p ε₁ ε₃ (ε₁ * c) ↔ IsNormalizedMatrix A ∧
      MatrixCommutesWith (superKindCalogero p (fun _ : Fin n => ε₃) ε₁ fun _ => true) (fun _ => ε₁ * c) A := by
  refine ⟨?_, fun h => ?_⟩
  · rintro rfl
    exact spherePow_spec p ε₁ ε₃ c
  · exact eq_of_superTwoKindCalogero (fun _ => ε₃.isUnit) h.1 (spherePow_spec p ε₁ ε₃ c).1 h.2
      (spherePow_spec p ε₁ ε₃ c).2

variable (p) [Nontrivial I]

namespace MatW1Inf

/-- Change of the parameters in correlators. -/
private theorem map_famCor {R' : Type*} [CommRing R'] [Algebra ℚ R'] (f : R →+* R') {ε₁ ε₃ c : R} {ε₁' ε₃' c' : R'}
    (h₁ : f ε₁ = ε₁') (h₃ : f ε₃ = ε₃') (hc : f c = c') {t : ℕ → I → I → MatW1Inf p R ε₁ ε₃ c}
    {t' : ℕ → I → I → MatW1Inf p R' ε₁' ε₃' c'} (ht : ∀ s a b, map f h₁ h₃ hc (t s a b) = t' s a b) (s : Fin n → ℕ)
    (x y : Fin n → I) : Ser.map f n (famCor p (vacExp p ε₁ ε₃ c) (fun _ => t) s x y) =
      famCor p (vacExp p ε₁' ε₃' c') (fun _ => t') s x y := by
  have h := map_isVertexHom (p := p) f h₁ h₃ hc
  rw [famCor, famCor, map_mul, Ser.map_const, map_orderSign, map_cor h (ε' := vacExp p ε₁' ε₃' c') (fun _ => rfl),
    h.map_vac]
  simp only [ht]

/-- Change of the parameters in the correlators of the coefficients of the Miura operator. -/
private theorem map_famCor_miuraSeq {R' : Type*} [CommRing R'] [Algebra ℚ R'] (f : R →+* R') {ε₁ ε₃ c : R}
    {ε₁' ε₃' c' : R'} (h₁ : f ε₁ = ε₁') (h₃ : f ε₃ = ε₃') (hc : f c = c') (s : Fin n → ℕ) (x y : Fin n → I) :
    Ser.map f n (famCor p (vacExp p ε₁ ε₃ c) (fun _ => miuraSeq ε₁ (gen p ε₁ ε₃ c)) s x y) =
      famCor p (vacExp p ε₁' ε₃' c') (fun _ => miuraSeq ε₁' (gen p ε₁' ε₃' c')) s x y :=
  map_famCor p f h₁ h₃ hc (fun s a b => by
    rw [map_miuraSeq (map_isVertexHom f h₁ h₃ hc), h₁]
    simp only [map_gen]) s x y

/-- The formula for a unit `ε₃`. -/
private theorem famCor_miuraSeq_of_unit (ε₁ : R) (ε₃ : Rˣ) (c : R) (s : Fin n → ℕ) (x y : Fin n → I) :
    famCor p (vacExp p ε₁ (ε₃ : R) c) (fun _ => miuraSeq ε₁ (gen p ε₁ (ε₃ : R) c)) s x y =
      expand R n (sphereCor p ε₁ (ε₃ : R) (ε₁ * c) s x y) := by
  obtain ⟨F, h1, h2⟩ := MatW1Inf.hasSpinCalogeroCorrelators_miuraSeq p ε₁ ε₃ c n fun _ => ()
  have h3 : F = sphereCor p ε₁ (ε₃ : R) (ε₁ * c) := familyOperator_injective (eq_spherePow_iff.mpr h2)
  rw [← h1, h3]

/-- **The correlators of the Miura operator for even and odd matrix indices**, for all parameters in every commutative
`ℚ`-algebra. With the sign for the order of the points (`famCor`) the vacuum correlator of the fields `t_{sᵢ}^{xᵢyᵢ}` is
a sum over the permutations `σ` of the points with `y = x ∘ σ`. The terms are the correlators for ordinary matrices with
the rows `0, …, n-1` and the columns `σ(0), …, σ(n-1)`, multiplied by the sign of `σ` for the parities of `x`
(`sphereCor`). -/
theorem famCor_miuraSeq (ε₁ ε₃ c : R) (s : Fin n → ℕ) (x y : Fin n → I) :
    famCor p (vacExp p ε₁ ε₃ c) (fun _ => miuraSeq ε₁ (gen p ε₁ ε₃ c)) s x y =
      expand R n (sphereCor p ε₁ ε₃ (ε₁ * c) s x y) := by
  -- the formula over the field of rational functions of the parameters
  let K := FractionRing MatPar
  let j : MatPar →+* K := algebraMap MatPar K
  have hj : Function.Injective j := IsFractionRing.injective MatPar K
  have h3 : j MatPar.e₃ ≠ 0 := fun h => MvPolynomial.X_ne_zero (R := ℚ) (1 : Fin 3) (hj (h.trans (map_zero j).symm))
  have hK := famCor_miuraSeq_of_unit p (j MatPar.e₁) (Units.mk0 _ h3) (j MatPar.c) s x y
  rw [Units.val_mk0, ← map_famCor_miuraSeq p j rfl rfl rfl, ← map_mul, ← map_expand_sphereCor] at hK
  -- the formula over the ring of polynomials
  have hP : famCor p (vacExp p MatPar.e₁ MatPar.e₃ MatPar.c) (fun _ => miuraSeq MatPar.e₁ (gen p _ _ _)) s x y =
      expand MatPar n (sphereCor p MatPar.e₁ MatPar.e₃ (MatPar.e₁ * MatPar.c) s x y) := ext_coeff fun e => hj (by
    rw [← coeff_map, hK, coeff_map])
  have h := map_famCor_miuraSeq p (matParHom ε₁ ε₃ c) (matParHom_e₁ ε₁ ε₃ c) (matParHom_e₃ ε₁ ε₃ c)
    (matParHom_c ε₁ ε₃ c) s x y
  rw [hP, map_expand_sphereCor, map_mul, matParHom_e₁, matParHom_e₃, matParHom_c] at h
  exact h.symm

/-- **The correlators for even and odd indices are those of ordinary matrices, summed over permutations.** Let `J` be a
set of at least two even indices, and let `ι` be an embedding of the points `0, …, n-1` into `J`. With the sign for the
order of the points (`famCor`) the correlator of the coefficients `t_{sᵢ}^{xᵢyᵢ}` of the Miura operator for even and odd
indices is

`∑_σ sign_x(σ) ⟨t_{s₀}^{ι(0)ι(σ(0))}(z₀) ⋯ t_{s_{n-1}}^{ι(n-1)ι(σ(n-1))}(z_{n-1})⟩`,

where the correlators are those for the index set `J` and the same parameters. The sum is over the permutations `σ` with
`y = x ∘ σ`, and `sign_x(σ)` is the sign of `σ` for the parities of `x` (`permSign`). -/
theorem famCor_miuraSeq_eq_sum {J : Type*} [DecidableEq J] [Fintype J] [Nontrivial J] (ι : Fin n ↪ J) (ε₁ ε₃ c : R)
    (s : Fin n → ℕ) (x y : Fin n → I) : famCor p (vacExp p ε₁ ε₃ c) (fun _ => miuraSeq ε₁ (gen p ε₁ ε₃ c)) s x y =
      ∑ σ : Equiv.Perm (Fin n), if y = x ∘ σ then const R n (permSign R (p ∘ x) σ) *
        cor (RectangularW.MatW1Inf.vacExp J ε₁ ε₃ c) (fun i => miuraSeq ε₁ (RectangularW.MatW1Inf.gen ε₁ ε₃ c) (s i)
          (ι i) (ι (σ i))) (vac (𝕜 := R)) else 0 := by
  rw [famCor_miuraSeq, sphereCor, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs
  · rw [expand_smul]
    refine congrArg _ ?_
    -- both index sets are subsets of `J ⊕ Bool`
    let κ : Fin n ⊕ Bool ↪ J ⊕ Bool := ι.sumMap (.refl _)
    refine (RectangularW.MatW1Inf.cor_tgen ε₁ ε₃ c s _ _).symm.trans (Eq.trans ?_
      (RectangularW.MatW1Inf.cor_miuraSeq_embedding (.inl : J ↪ J ⊕ Bool) s ι (ι ∘ σ)))
    refine Eq.trans (congrArg (fun b => cor _ b _) (funext fun i => ?_))
      (RectangularW.MatW1Inf.cor_miuraSeq_embedding κ s (Sum.inl : Fin n → Fin n ⊕ Bool) (Sum.inl ∘ σ)).symm
    rcases s i with _ | s <;> rfl
  · exact map_zero _

/-- **The correlators of the generators** `u_{sᵢ}^{xᵢyᵢ}` for even and odd indices are those for ordinary matrices,
summed over permutations. The formula is the one of `famCor_miuraSeq_eq_sum`, without the factors `ε₁` in
`t_{s+1} = ε₁u_s`. So it is a statement about the generators also for `ε₁ = 0`. -/
theorem famCor_gen_eq_sum {J : Type*} [DecidableEq J] [Fintype J] [Nontrivial J] (ι : Fin n ↪ J) (ε₁ ε₃ c : R)
    (s : Fin n → ℕ) (x y : Fin n → I) : famCor p (vacExp p ε₁ ε₃ c) (fun _ => gen p ε₁ ε₃ c) s x y =
      ∑ σ : Equiv.Perm (Fin n), if y = x ∘ σ then const R n (permSign R (p ∘ x) σ) *
        cor (RectangularW.MatW1Inf.vacExp J ε₁ ε₃ c) (fun i => RectangularW.MatW1Inf.gen ε₁ ε₃ c (s i) (ι i) (ι (σ i)))
          (vac (𝕜 := R)) else 0 := by
  -- the formula over the ring of polynomials, where `ε₁ⁿ` is not a zero divisor
  have h : famCor p (vacExp p MatPar.e₁ MatPar.e₃ MatPar.c) (fun _ => gen p _ _ _) s x y =
      ∑ σ : Equiv.Perm (Fin n), if y = x ∘ σ then const MatPar n (permSign MatPar (p ∘ x) σ) *
        cor (RectangularW.MatW1Inf.vacExp J MatPar.e₁ MatPar.e₃ MatPar.c)
          (fun i => RectangularW.MatW1Inf.gen _ _ _ (s i) (ι i) (ι (σ i))) (vac (𝕜 := MatPar)) else 0 := by
    have h1 := famCor_miuraSeq_eq_sum p ι MatPar.e₁ MatPar.e₃ MatPar.c (fun i => s i + 1) x y
    refine ext_coeff fun e => mul_left_cancel₀ (a := ∏ _i : Fin n, MatPar.e₁)
      (Finset.prod_ne_zero_iff.mpr fun _ _ => MvPolynomial.X_ne_zero 0) ?_
    rw [← coeff_const_mul, ← coeff_const_mul]
    refine congrArg (Ser.coeff · e) (Eq.trans ?_ (h1.trans ?_))
    · rw [famCor, famCor, mul_left_comm, ← cor_smul_all]
      rfl
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [mul_ite, mul_zero, mul_left_comm, ← cor_smul_all]
      rfl
  have h' := congrArg (Ser.map (matParHom ε₁ ε₃ c) n) h
  rw [map_famCor p _ (matParHom_e₁ ε₁ ε₃ c) (matParHom_e₃ ε₁ ε₃ c) (matParHom_c ε₁ ε₃ c) (map_gen _ _ _ _), map_sum]
    at h'
  refine h'.trans (Finset.sum_congr rfl fun σ _ => ?_)
  have hφ := RectangularW.MatW1Inf.map_isVertexHom (I := J) (matParHom ε₁ ε₃ c) (matParHom_e₁ ε₁ ε₃ c)
    (matParHom_e₃ ε₁ ε₃ c) (matParHom_c ε₁ ε₃ c)
  rw [apply_ite (Ser.map _ n), map_zero, map_mul, Ser.map_const, map_permSign,
    map_cor hφ (ε' := RectangularW.MatW1Inf.vacExp J ε₁ ε₃ c) (fun _ => rfl), hφ.map_vac]
  simp only [RectangularW.MatW1Inf.map_gen]

end MatW1Inf

end RectangularW.Super
