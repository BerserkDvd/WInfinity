module

public import W1Infinity.SymbolCoeff
public import W1Infinity.WInfty
public import W1Infinity.VertexAlgebra.DecouplingBasis
public import W1Infinity.VertexAlgebra.SpinContent

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The basis of `W_∞`

Let `ψ` be invertible and let `W_∞` be the commutant of `J` in `W1Inf R ε₁ ε₂ ψ`. The fields
`T', W, W₄, W₅, …` with `W_{s+1} = W₍₁₎W_s/(s+1)` (`wGen`) are free strong generators of `W_∞`: the ordered
monomials in their derivatives form a basis over `R` (`wInftyBasis`). Together with `J` they are free
strong generators of `W_{1+∞}` (`fullGen_isGenerating`). For the recursion see Linshaw, arXiv:1710.02275, §1.2.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

namespace W1Inf

variable {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₂ : R) (ψ : Rˣ)

/-- The algebra `W_∞` as a type. -/
abbrev WInf : Type _ := (wInfty ε₁ ε₂ ψ).carrier

/-- The conformal vector `T'` of `W_∞`. -/
def wT : WInf ε₁ ε₂ ψ := ⟨stressW ε₁ ε₂ ψ, stressW_mem ε₁ ε₂ ψ⟩

/-- The primary field `W` of spin three. -/
def wW : WInf ε₁ ε₂ ψ := ⟨primaryW ε₁ ε₂ ψ, primaryW_mem ε₁ ε₂ ψ⟩

/-- The generators `T', W, W₄, W₅, …` of `W_∞`. -/
def wGen : ℕ → WInf ε₁ ε₂ ψ := spinGen R (wT ε₁ ε₂ ψ) (wW ε₁ ε₂ ψ)

/-- The commutant has a Virasoro vector of charge `c - 1` and a primary field of spin three. -/
theorem primaryThree_wInfty :
    PrimaryThree R (centralCharge ε₁ ε₂ (ψ : R) - 1) (wT ε₁ ε₂ ψ) (wW ε₁ ε₂ ψ) where
  T_zero := (virasoroW ε₁ ε₂ ψ).L_neg_one_eq_T
  TT_one := (virasoroW ε₁ ε₂ ψ).omega_one
  TT_two := (virasoroW ε₁ ε₂ ψ).omega_two
  TT_three := by
    refine (virasoroW ε₁ ε₂ ψ).omega_three.trans ?_
    congr 2
    unfold ratInv; norm_num
  TT_ge n hn := (virasoroW ε₁ ε₂ ψ).omega_ge_four n (by exact_mod_cast hn)
  TW_one := Subtype.ext (primaryW_one ε₁ ε₂ ψ)
  TW_ge n hn := by
    apply Subtype.ext
    change prod (𝕜 := R) (n : ℤ) (stressW ε₁ ε₂ ψ) (primaryW ε₁ ε₂ ψ) = 0
    rcases Nat.lt_or_ge n 5 with h5 | h5
    · have hc : n = 2 ∨ n = 3 ∨ n = 4 := by omega
      rcases hc with rfl | rfl | rfl
      · exact primaryW_two ε₁ ε₂ ψ
      · exact primaryW_three ε₁ ε₂ ψ
      · exact primaryW_four ε₁ ε₂ ψ
    · exact prod_eq_zero_of_wt (by omega) (stressW_mem_wt ε₁ ε₂ ψ) (primaryW_mem_wt ε₁ ε₂ ψ)

/-- The generator indexed by `s` in the commutant has ambient weight `s + 2`. -/
theorem wGen_mem_wt (s : ℕ) : (wGen ε₁ ε₂ ψ s).1 ∈ wt R ε₁ ε₂ (ψ : R) (s + 2) := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    rcases s with _ | _ | s
    · have h := stressW_mem_wt ε₁ ε₂ ψ; norm_num; exact h
    · have h := primaryW_mem_wt ε₁ ε₂ ψ; norm_num; exact h
    · have h := prod_mem_wt (primaryW_mem_wt ε₁ ε₂ ψ) (ih (s + 1) (by omega)) 1
      have e : (3 : ℤ) + (((s + 1 : ℕ) : ℤ) + 2) - 1 - 1 = ((s + 1 + 1 : ℕ) : ℤ) + 2 := by
        push_cast; ring
      rw [e] at h
      exact Submodule.smul_mem _ (ratInv R (s + 4)) h

/-! ### The generators of `W_{1+∞}` adapted to the decoupling -/

/-- The generators `J, T', W, W₄, …` of `W_{1+∞}`. -/
def fullGen : ℕ → W1Inf R ε₁ ε₂ (ψ : R)
  | 0 => J ε₁ ε₂ (ψ : R)
  | s + 1 => (wGen ε₁ ε₂ ψ s).1

section Coefficients

variable {ε₁ ε₂ ψ}

/-- The current has zero coefficient on every single undifferentiated generator of higher spin. -/
theorem J_coeff_succ (s : ℕ) :
    (J ε₁ ε₂ (ψ : R)).coeff (Finsupp.single (s + 1, 0) 1) = 0 := by
  change (gen ε₁ ε₂ (ψ : R) 0).coeff _ = 0
  rw [gen_eq_basis, coeff_basis, Finsupp.single_eq_of_ne]
  intro h
  have h1 := congrArg (fun f : WMonomial => f (0, 0)) h
  simp at h1

/-- The current has no vacuum component in the PBW basis. -/
theorem J_coeff_zero : (J ε₁ ε₂ (ψ : R)).coeff 0 = 0 := by
  change (gen ε₁ ε₂ (ψ : R) 0).coeff _ = 0
  rw [gen_eq_basis, coeff_basis, Finsupp.single_eq_of_ne]
  intro h
  have h1 := congrArg (fun f : WMonomial => f (0, 0)) h
  simp at h1

/-- The coefficient of `u_{s+1}` as a linear functional. -/
def genCoeff (s : ℕ) : W1Inf R ε₁ ε₂ (ψ : R) →ₗ[R] R :=
  (Finsupp.lapply (Finsupp.single (s, 0) 1)) ∘ₗ coeffLinear.toLinearMap

/-- Read the PBW coefficient of the undifferentiated generator of spin `s + 1`. -/
theorem genCoeff_apply (s : ℕ) (x : W1Inf R ε₁ ε₂ (ψ : R)) :
    genCoeff s x = x.coeff (Finsupp.single (s, 0) 1) := rfl

/-- Creation modes of `J` produce no other generator. -/
theorem genCoeff_J (s j : ℕ) (x : W1Inf R ε₁ ε₂ (ψ : R)) :
    genCoeff (s + 1) (prod (𝕜 := R) (-1 - (j : ℤ)) (J ε₁ ε₂ (ψ : R)) x) = 0 := by
  rw [genCoeff_apply]
  rcases j with _ | j
  · rw [Nat.cast_zero, sub_zero, coeff_gen_mul, J_coeff_succ, J_coeff_zero, zero_mul, zero_mul,
      add_zero]
  · exact coeff_gen_prod (by omega) (by push_cast; omega) _ _ _

/-- When a mode of `:J a:` acts on the commutant, the coefficient of each undifferentiated
generator of spin at least two vanishes. -/
theorem genCoeff_normal (s : ℕ) (a : W1Inf R ε₁ ε₂ (ψ : R)) {y : W1Inf R ε₁ ε₂ (ψ : R)}
    (hy : y ∈ (wInfty ε₁ ε₂ ψ).carrier) (n : ℤ) :
    genCoeff (s + 1) (prod (𝕜 := R) n (prod (𝕜 := R) (-1) (J ε₁ ε₂ (ψ : R)) a) y) = 0 := by
  rw [normal_formula, ← LinearMap.mem_ker]
  refine finiteSum_mem _ fun j => ?_
  rw [hy j, map_zero, add_zero, LinearMap.mem_ker]
  exact genCoeff_J s j _

/-- For `y` in the commutant, the coefficient of `u_{s+2}` in `W₍₁₎y` is `s + 2` times that of `u_{s+1}` in `y`. -/
theorem genCoeff_primaryW (s : ℕ) {y : W1Inf R ε₁ ε₂ (ψ : R)}
    (hy : y ∈ (wInfty ε₁ ε₂ ψ).carrier) :
    genCoeff (s + 1) (prod (𝕜 := R) 1 (primaryW ε₁ ε₂ ψ) y) = ((s : R) + 2) * genCoeff s y := by
  unfold primaryW
  rw [map_sub, map_sub, map_smul, map_smul, LinearMap.sub_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, map_sub, map_sub, map_smul, map_smul,
    genCoeff_normal s _ hy, genCoeff_normal s _ hy, smul_zero, smul_zero, sub_zero, sub_zero,
    genCoeff_apply, coeff_gen_spin3, genCoeff_apply]

/-- In the ambient PBW basis each member of the enlarged family has leading generator coefficient one. -/
theorem genCoeff_fullGen (s : ℕ) : genCoeff s (fullGen ε₁ ε₂ ψ s) = 1 := by
  rcases s with _ | s
  · change (gen ε₁ ε₂ (ψ : R) 0).coeff _ = 1
    rw [gen_eq_basis, coeff_basis, Finsupp.single_eq_same]
  · change genCoeff (s + 1) (wGen ε₁ ε₂ ψ s).1 = 1
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      rcases s with _ | _ | s
      · change genCoeff 1 (stressW ε₁ ε₂ ψ) = 1
        unfold stressW
        have h := genCoeff_J (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) 0 0 (J ε₁ ε₂ (ψ : R))
        rw [Nat.cast_zero, sub_zero] at h
        rw [map_sub, map_smul, h, smul_zero, sub_zero]
        exact invGen_coeff ε₁ ε₂ (ψ : R) 1
      · change genCoeff 2 (primaryW ε₁ ε₂ ψ) = 1
        unfold primaryW
        have h1 := genCoeff_J (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) 1 0 (stressW ε₁ ε₂ ψ)
        have h2 := genCoeff_J (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) 1 0
          (prod (𝕜 := R) (-1) (J ε₁ ε₂ (ψ : R)) (J ε₁ ε₂ (ψ : R)))
        rw [Nat.cast_zero, sub_zero] at h1 h2
        rw [map_sub, map_sub, map_smul, map_smul, h1, h2, smul_zero, smul_zero, sub_zero, sub_zero]
        exact invGen_coeff ε₁ ε₂ (ψ : R) 2
      · change genCoeff (s + 1 + 1 + 1) (ratInv R (s + 4) • prod (𝕜 := R) 1 (primaryW ε₁ ε₂ ψ)
          (wGen ε₁ ε₂ ψ (s + 1)).1) = 1
        rw [map_smul, genCoeff_primaryW (s + 1 + 1) (wGen ε₁ ε₂ ψ (s + 1)).2, ih (s + 1) (by omega),
          mul_one, smul_eq_mul]
        have h := mul_ratInv R (n := s + 4) (by omega)
        push_cast at h ⊢
        linear_combination h

end Coefficients

/-- The current together with the commutant generators satisfies the triangular generation criterion. -/
theorem fullGen_isGenerating : IsGenerating (fullGen ε₁ ε₂ ψ) := by
  refine ⟨fun s => ?_, fun s => ?_⟩
  · rcases s with _ | s
    · have h := J_mem_wt (R := R) (ε₁ := ε₁) (ε₂ := ε₂) (ψ := (ψ : R))
      norm_num
      exact h
    · have h := wGen_mem_wt ε₁ ε₂ ψ s
      have e : ((s + 1 : ℕ) : ℤ) + 1 = (s : ℤ) + 2 := by push_cast; ring
      rw [e]; exact h
  · have h := genCoeff_fullGen (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) s
    rw [genCoeff_apply] at h
    rw [h]; exact isUnit_one

/-! ### The basis -/

/-- Identify the enlarged generating family with the result of adjoining the current to `wGen`. -/
theorem fullGen_eq : fullGen ε₁ ε₂ ψ = withCurrent (J ε₁ ε₂ (ψ : R)) (wGen ε₁ ε₂ ψ) :=
  funext fun s => by cases s <;> rfl

/-- The ambient generator basis consists of ordered derivative words in the current and `wGen`. -/
theorem generatorBasis_word (m : WMonomial) :
    generatorBasis (fullGen_isGenerating ε₁ ε₂ ψ) m =
      derivWord R (withCurrent (J ε₁ ε₂ (ψ : R)) (wGen ε₁ ε₂ ψ)) (wMonList m) := by
  rw [generatorBasis_apply, fullGen_eq]

/-- The word of a monomial without the letter `J`, in the letters `T', W, W₄, …`. -/
abbrev lowList : FreeIndex wMonList → List (ℕ × ℕ) := freeWord

/-- **The basis of `W_∞`** of ordered monomials in the derivatives of `T', W, W₄, W₅, …`. -/
def wInftyBasis : Module.Basis (FreeIndex wMonList) R (WInf ε₁ ε₂ ψ) :=
  commutantBasis (isCurrent_J ε₁ ε₂ (ψ : R)) (current_zero ε₁ ε₂ (ψ : R)) (exists_isNil ε₁ ε₂)
    (wGen ε₁ ε₂ ψ) (generatorBasis_word ε₁ ε₂ ψ)

/-- Read a commutant basis vector as the ordered derivative word indexed by `lowList`. -/
theorem wInftyBasis_apply (m : FreeIndex wMonList) :
    wInftyBasis ε₁ ε₂ ψ m = derivWord R (wGen ε₁ ε₂ ψ) (lowList m) :=
  commutantBasis_apply _ _ _ _ _ m

/-- Every list of derivative labels for the commutant occurs, up to permutation, among the basis words. -/
theorem exists_lowList_perm (l : List (ℕ × ℕ)) : ∃ m, (lowList m).Perm l :=
  exists_freeWord_perm exists_perm_wMonList l

end W1Inf

end W1Infinity
