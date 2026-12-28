module

public import W1Infinity.BRST.Hook.Elimination
public import W1Infinity.BRST.Hook.Vanishing
public import W1Infinity.BRST.Weyl.LettersVanishing

import W1Infinity.BRST.Cohomology.Quotient

/-!
# The data of the Drinfeld–Sokolov complex for Weyl modules

The theorems on complexes of Weyl modules (`LettersElimination`, `LettersVanishing`) are stated for vertex
superalgebras `Voa D` with a differential that satisfies certain hypotheses. This file shows that the BRST complex of
the Drinfeld–Sokolov reduction satisfies them, for every level `Ψ`. The complex is realized as the algebra
`Voa (complexOPE p q Ψ)` of its generators, the currents `E_x` and the ghosts `c^a`, `b_a`.

* `hookGenQ`: the BRST operator on this algebra.
* `extToComplexGen`: the homomorphism from the algebra `ExtAlgebra p q Ψ` of the hatted currents and the ghosts `c`.
* `hookElimination`: the hypotheses for the elimination of the ghosts `b_a` and of the currents `E_a`, `a ∈ 𝔪`. This is
  the content of `Hook/Elimination`: up to lower rank the BRST operator maps `b_a` to `E_a`.
* `hookExactness`: the hypotheses for the exactness of the closed vectors of a nonzero ghost number in
  `ExtAlgebra p q Ψ`. This is the content of `Hook/Vanishing`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE CosetBound
open Cohomology (inverseHom apply_inverseHom)

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (p : I → Parity)
  (q : Fin n) (Ψ : K)

/-! ### The algebra of the generators -/

/-- The homomorphism from the algebra of the hatted currents and the ghosts `c` to the vertex superalgebra of the
generators of the complex. -/
def extToComplexGen : VertexAlgHom K (ExtAlgebra p q Ψ) (complexOPE p q Ψ).Voa :=
  (inverseHom (complexHom p q Ψ) (complexHom_bijective p q Ψ)).comp (extToComplex p q Ψ)

/-- The identification with the complex maps `extToComplexGen` to the homomorphism to the complex. -/
theorem complexHom_extToComplexGen (v : ExtAlgebra p q Ψ) :
    complexHom p q Ψ (extToComplexGen p q Ψ v) = extToComplex p q Ψ v :=
  apply_inverseHom _ (complexHom_bijective p q Ψ) _

/-- **The BRST operator** on the vertex superalgebra of the generators of the complex: the zero mode of the BRST
vector. -/
def hookGenQ : Module.End K (complexOPE p q Ψ).Voa :=
  prod (𝕜 := K) (V := (complexOPE p q Ψ).Voa) 0
    (inverseHom (complexHom p q Ψ) (complexHom_bijective p q Ψ) (hookMatter p q Ψ).q)

/-- The identification with the complex maps the operator `hookGenQ` to the BRST operator. -/
theorem complexHom_hookGenQ (v : (complexOPE p q Ψ).Voa) :
    complexHom p q Ψ (hookGenQ p q Ψ v) = (hookMatter p q Ψ).Q (complexHom p q Ψ v) := by
  rw [hookGenQ, VertexAlgHom.map_prod, apply_inverseHom]; rfl

/-- The homomorphism `extToComplexGen` maps the differential to the BRST operator. -/
theorem extToComplexGen_extDiff (v : ExtAlgebra p q Ψ) :
    extToComplexGen p q Ψ (extDiff p q Ψ v) = hookGenQ p q Ψ (extToComplexGen p q Ψ v) :=
  (complexHom_bijective p q Ψ).1 <| by
    rw [complexHom_extToComplexGen, extToComplex_extDiff, complexHom_hookGenQ, complexHom_extToComplexGen]

/-! ### The hypotheses of the general theorems -/

/-- **The hypotheses for the elimination of the ghosts `b_a` and of the currents `E_a`, `a ∈ 𝔪`.** -/
def hookElimination : EliminationData (complexOPE p q Ψ) (extOPE p q Ψ) (extToComplexGen p q Ψ) (hookGenQ p q Ψ) where
  r := complexRank q
  j := leadL q
  H := homotopy p q Ψ
  lie := complexOPE_isLie p q Ψ
  lie₁ := extOPE_isLie p q Ψ
  rank := complexRank_isRank p q Ψ
  rank₁ := leadL_isRank p q Ψ
  j_inj := leadL_injective q
  par := by rintro (x | a) <;> rfl
  lead a := by
    refine mem_rankLT_of_lowRank p q Ψ ?_
    rw [map_sub, complexHom_extToComplexGen, extToComplex, HasOPE.lift_gen]
    rcases a with x | a
    · rw [show leadL q (.inl x) = .inl x.1 from rfl, complexHom_curr]
      exact hat_sub_curr_mem p q Ψ x.1
    · rw [show leadL q (.inr a) = .inr (.inl a) from rfl, complexHom_c, Sum.elim_inr, sub_self]
      exact zero_mem _
  der := ⟨prod_vac_nonneg 0 _ le_rfl, fun a m v => by
    rw [← Voa.prod_gen, ← Voa.prod_gen]
    exact prod_zero_deriv (𝕜 := K) _ m (by rw [← VertexAlgHom.map_proj, (hookMatter p q Ψ).q_par])
      (Voa.gen_homog _ a)⟩
  sq v := (complexHom_bijective p q Ψ).1 (by rw [complexHom_hookGenQ, complexHom_hookGenQ, hookQ_sq, map_zero])
  lead_Q a := by
    refine mem_rankLT_of_lowRank p q Ψ ?_
    rw [map_sub, complexHom_hookGenQ]
    rcases a with x | a | a
    · rw [complexHom_curr, show (homotopy p q Ψ).d (.inl x) = 0 from rfl, map_zero, map_zero, sub_zero]
      exact Q_curr_mem p q Ψ x
    · rw [complexHom_c, show (homotopy p q Ψ).d (.inr (.inl a)) = 0 from rfl, map_zero, map_zero, sub_zero]
      exact Q_c_mem p q Ψ a
    · rw [complexHom_b, show (homotopy p q Ψ).d (.inr (.inr a)) = Finsupp.single (.inl a.1) 1 from rfl,
        Finsupp.linearCombination_single, one_smul, complexHom_curr]
      exact Q_b_sub_curr_mem p q Ψ a
  n_zero := homotopy_n_leadL p q Ψ
  n_one _ := homotopy_n_of_notMem p q Ψ
  range v := ⟨extDiff p q Ψ v, (extToComplexGen_extDiff p q Ψ v).symm⟩

/-- **The hypotheses for the exactness of the closed vectors of a nonzero ghost number** in the algebra of the hatted
currents and the ghosts `c`. -/
def hookExactness : ExactnessData (extOPE p q Ψ) (extDiff p q Ψ) where
  r := extRank I q
  H := extHomotopy p q Ψ
  g := ghostDeg I q
  lie := extOPE_isLie p q Ψ
  rank := extOPE_isRank p q Ψ
  der := ⟨extDiff_vac p q Ψ, extDiff_op p q Ψ⟩
  sq := extDiff_extDiff p q Ψ
  lead_Q := extDiff_letter
  degree := ghostDeg_isDegree p q Ψ
  degree_Q a := extDiff_mem_extGhost (Submodule.subset_span ⟨[(a, -1)], by simp, by simp, rfl⟩)
  degree_d := by
    classical
    rintro (x | a) c hc
    · obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
      rfl
    · exact absurd hc (Finset.notMem_empty _)
  degree_k := by
    classical
    rintro (x | a) c hc
    · exact absurd hc (Finset.notMem_empty _)
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
      rfl
  n_one := by
    rintro (x | a) ha
    · exact absurd rfl ha
    · exact extHomotopy_n p q Ψ a

end W1Infinity.BRST.Hook
