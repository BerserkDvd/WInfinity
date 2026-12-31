module

public import RectangularW.Super.Currents
public import RectangularW.Super.Stress
public import RectangularW.Super.VacuumWeights
public import VertexAlgebraTools.SimpleQuotients.Quotients

import VertexAlgebraTools.SimpleQuotients.Simplicity
import VertexAlgebraTools.Constructions.GeneratedImages

/-!
# Null vectors and the simple quotient for even and odd indices

Let `p` be the parities of the matrix indices, with at least two indices, and let `K₁` be the number of the even and
`K₂` the number of the odd ones. A vector `x` of the vertex superalgebra `MatW1Inf p R ε₁ ε₃ c` is a *null vector* if
`⟨0|b₍ₙ₎x⟩ = 0` for all vectors `b` and all integers `n`, where `⟨0|x⟩` is the vacuum expectation value
(`MatW1Inf.vacExp`). The null vectors are the elements of `rad (vacExp p ε₁ ε₃ c)`. An *ideal* is a subspace that is
stable under all operators `a₍ₙ₎` (`MatW1Inf.IsIdeal`). It need not be compatible with the parity.

Let the base ring be a field, and let `ε₂ = -((K₁ - K₂)ε₁ + ε₃)`.

* `MatW1Inf.isSimple_iff`: the algebra has no ideals except zero and itself if and only if zero is its only null vector.
* `MatW1Inf.simpleQuotient_simple`: **the quotient by the null vectors is simple**, for all parameters.
* `MatW1Inf.IsIdeal.le_rad`: if `ε₂ ≠ 0`, the null vectors are the largest proper ideal, so this is the only simple
  quotient.
* `MatW1Inf.not_isSimple`: if `ε₂ = 0`, the algebra is not simple. The trace current `∑ₐ (-1)^{|a|} u₀^{aa}` is a null
  vector different from zero.

The statements and the proofs are those for even indices (`RectangularW.NullVectors`). That the algebra is simple for
generic parameters is proved there for even indices only.
-/

@[expose] public section

noncomputable section

namespace RectangularW.Super

open VertexAlgebraTools VertexSuperAlgebra

namespace MatW1Inf

variable {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I] {p : I → Parity}

/-! ### Ideals -/

section Ideals

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₃ c : R}

/-- An **ideal** of `W_{1+∞}` with matrix coefficients: a subspace that is stable under all operators `a₍ₙ₎`. -/
def IsIdeal (J : Submodule R (MatW1Inf p R ε₁ ε₃ c)) : Prop :=
  ∀ (a : MatW1Inf p R ε₁ ε₃ c) (n : ℤ) (x : MatW1Inf p R ε₁ ε₃ c), x ∈ J → prod (𝕜 := R) n a x ∈ J

variable (p ε₁ ε₃ c) in
/-- The null vectors form an ideal. -/
theorem rad_isIdeal : IsIdeal (rad (vacExp p ε₁ ε₃ c)) := fun a n _ hx => prod_mem_rad_left hx a n

/-- An ideal that contains the vacuum is the whole algebra. -/
theorem IsIdeal.eq_top {J : Submodule R (MatW1Inf p R ε₁ ε₃ c)} (hJ : IsIdeal J) (hvac : vac (𝕜 := R) ∈ J) : J = ⊤ :=
  eq_top_iff.mpr fun x _ => by
    have h := hJ x (-1) _ hvac
    rwa [prod_vac_neg_one] at h

/-- For `ε₂ = 0` the trace current commutes with all fields, and so it is a null vector. -/
theorem traceCurrent_mem_rad (he : eps₂ p ε₁ ε₃ = 0) :
    traceCurrent R p (gen p ε₁ ε₃ c) ∈ rad (vacExp p ε₁ ε₃ c) := by
  have he' : ε₃ + sdim R p * ε₁ = 0 := by
    rw [eps₂, neg_eq_zero, add_comm] at he
    exact he
  have H := gen_matrixOPE (p := p) (ε₁ := ε₁) (ε₃ := ε₃) (c := c)
  have h0 : ∀ (i : ℕ × I × I) (n : ℕ),
      prod (𝕜 := R) (n : ℤ) (traceCurrent R p (gen p ε₁ ε₃ c)) (matGen (gen p ε₁ ε₃ c) i) = 0 := by
    rintro ⟨s, a, b⟩ n
    rcases n with _ | n
    · exact H.trace_zero s a b
    · rcases lt_trichotomy n s with h | rfl | h
      · obtain ⟨r, rfl⟩ : ∃ r, s = r + n + 1 := ⟨s - n - 1, by omega⟩
        exact (H.trace_succ r n a b).trans (by rw [he', zero_mul, zero_mul, zero_smul])
      · exact (H.trace_top n a b).trans (by simp only [he', zero_mul, zero_smul])
      · exact H.trace_gt (by omega) a b
  have h1 := allWords_le_carrier (wInfty p ε₁ ε₃ c) h0
  refine mem_rad_of_left vacExp_T fun b n => ?_
  rcases lt_or_ge n 0 with hn | hn
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = -1 - (r : ℤ) := ⟨(-1 - n).toNat, by omega⟩
    rw [traceCurrent, map_sum, LinearMap.sum_apply, map_sum]
    exact Finset.sum_eq_zero fun a _ => by
      rw [map_smul, LinearMap.smul_apply, map_smul, vacExp_gen 0 a a r b, smul_zero]
  · lift n to ℕ using hn
    have h2 : b ∈ allWords R (matGen (gen p ε₁ ε₃ c)) := allWords_gen (p := p) ε₁ ε₃ c ▸ Submodule.mem_top
    rw [h1 h2 n, map_zero]

end Ideals

/-! ### Simplicity -/

section Field

variable {𝕜 : Type*} [Field 𝕜] [Algebra ℚ 𝕜] {ε₁ ε₃ c : 𝕜}

omit [DecidableEq I] in
/-- Over a field the trace current is not zero. -/
theorem traceCurrent_ne_zero : traceCurrent 𝕜 p (gen p ε₁ ε₃ c) ≠ 0 := fun h => by
  obtain ⟨a⟩ := (inferInstance : Nonempty I)
  have hinj : Function.Injective fun a : I => (.single ((0, a, a), 0) : MatMonomial p) := fun a b hab => by
    simpa using Multiset.singleton_inj.mp (congrArg Subtype.val hab)
  have h1 := Fintype.linearIndependent_iff.mp
    ((basis (p := p) (R := 𝕜) (ε₁ := ε₁) (ε₃ := ε₃) (c := c)).linearIndependent.comp _ hinj) (fun a => sgn 𝕜 (p a)) h a
  exact one_ne_zero ((sgn_mul_self (R := 𝕜) (p a)).symm.trans (by rw [h1, zero_mul]))

/-- Over a field the vacuum is not a null vector. -/
theorem vac_notMem_rad : vac (𝕜 := 𝕜) ∉ rad (vacExp p ε₁ ε₃ c) := fun h => by
  have h1 := apply_eq_zero_of_mem_rad h
  rw [vacExp_vac] at h1
  exact one_ne_zero h1

/-- **The null vectors form the largest proper ideal**, if `ε₂ ≠ 0`. -/
theorem IsIdeal.le_rad (he : eps₂ p ε₁ ε₃ ≠ 0) {J : Submodule 𝕜 (MatW1Inf p 𝕜 ε₁ ε₃ c)} (hJ : IsIdeal J)
    (hvac : vac (𝕜 := 𝕜) ∉ J) : J ≤ rad (vacExp p ε₁ ε₃ c) :=
  le_rad_of_conformal (weightGrading_cftType p ε₁ ε₃ c) (fun _ hd _ => vacExp_eq_zero_of_mem_wt hd)
    (fun _ _ hx => (weightGrading_isCompatible (virasoro_prod_one c (mul_inv_cancel₀ he))).mode_zero hx) hJ hvac

variable (p ε₁ ε₃ c) in
/-- The algebra is **simple**: it has no ideals except zero and the whole algebra. -/
def IsSimple : Prop := ∀ J : Submodule 𝕜 (MatW1Inf p 𝕜 ε₁ ε₃ c), IsIdeal J → J = ⊥ ∨ J = ⊤

/-- **The algebra is simple if and only if zero is its only null vector**, for all parameters in a field. -/
theorem isSimple_iff : IsSimple p ε₁ ε₃ c ↔ ∀ x ∈ rad (vacExp p ε₁ ε₃ c), x = 0 := by
  refine ⟨fun h x hx => ?_, fun h J hJ => ?_⟩
  · rcases h _ (rad_isIdeal p ε₁ ε₃ c) with h1 | h1
    · rwa [h1, Submodule.mem_bot] at hx
    · exact absurd (h1 ▸ Submodule.mem_top) (vac_notMem_rad (p := p) (ε₁ := ε₁) (ε₃ := ε₃) (c := c))
  · by_cases hvac : vac (𝕜 := 𝕜) ∈ J
    · exact Or.inr (hJ.eq_top hvac)
    · refine Or.inl (eq_bot_iff.mpr fun x hx => (Submodule.mem_bot 𝕜).mpr (h x ?_))
      exact le_rad_of_cftType (weightGrading_cftType p ε₁ ε₃ c) (fun _ hd _ => vacExp_eq_zero_of_mem_wt hd)
        (fun y hy => h y hy ▸ zero_mem J) hJ hvac hx

/-- For `ε₂ = 0` the algebra is not simple: the trace current is a null vector different from zero. -/
theorem not_isSimple (he : eps₂ p ε₁ ε₃ = 0) : ¬ IsSimple p ε₁ ε₃ c := fun h =>
  traceCurrent_ne_zero (isSimple_iff.mp h _ (traceCurrent_mem_rad he))

variable (p) in
/-- The quotient of the algebra by its null vectors. It is simple (`simpleQuotient_simple`). If `ε₂ ≠ 0`, it is the only
simple quotient, because the null vectors are the largest proper ideal. -/
abbrev SimpleQuotient (ε₁ ε₃ c : 𝕜) : Type _ := NullQuotient (χ := vacExp p ε₁ ε₃ c) vacExp_T

/-- **The quotient by the null vectors is simple**: a subspace that is stable under all operators `a₍ₙ₎` is zero or the
whole quotient. -/
theorem simpleQuotient_simple {J : Submodule 𝕜 (SimpleQuotient p ε₁ ε₃ c)}
    (hJ : ∀ (a : SimpleQuotient p ε₁ ε₃ c) (n : ℤ), ∀ x ∈ J, prod (𝕜 := 𝕜) n a x ∈ J) : J = ⊥ ∨ J = ⊤ :=
  nullQuotient_simple (weightGrading_cftType p ε₁ ε₃ c) (fun _ hd _ => vacExp_eq_zero_of_mem_wt hd) vacExp_T hJ

end Field

end MatW1Inf

end RectangularW.Super
