module

public import RectangularW.TruncationWeights
public import RectangularW.Vacuum
public import VertexAlgebraTools.SimpleQuotients.Quotients

import RectangularW.Miura.Stress
import VertexAlgebraTools.SimpleQuotients.Simplicity
import RectangularW.VacuumWeights

/-!
# The simple quotients of the algebras with `L` factors

Let `K ≥ 2` be the number of matrix indices, `α` an element of a field that contains `ℚ`, and `L` a natural number. A
null vector of the algebra `miuraW I α L` is a vector `x` with `⟨0|b₍ₙ₎x⟩ = 0` for all vectors `b` and all `n`.

* `miuraW.vacExp`: the vacuum expectation value on `miuraW I α L`. The algebra is the image of the universal algebra
  with `ε₁ = 1`, `ε₃ = α`, `c = L` under a truncation, which preserves the vacuum expectation value
  (`miuraW.exists_truncation`).
* `miuraW.simpleQuotient_simple`: the quotient by the null vectors is simple, for every `α`. It is not zero, because the
  vacuum is not a null vector (`miuraW.vac_notMem_rad`).
* `miuraW.le_rad`: if `α + K ≠ 0`, then every proper ideal consists of null vectors. So the quotient by the null
  vectors is the only simple quotient.

*Proof.* The vacuum expectation value vanishes on the vectors of positive weight, so the general statements of
`VertexAlgebraTools.SimpleQuotients.Simplicity` apply. For `α + K ≠ 0` the algebra has a conformal vector
(`miuraVirasoro`).
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra

variable {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I]

/-! ### The truncations -/

section Truncation

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₃ c α : R} {L : ℕ}

/-- The truncations preserve the vacuum expectation value. -/
theorem copiesVacExp_truncation (hε : IsUnit ε₁) (hα : ε₁ * α = ε₃) (hc : ε₁ * c = L) (x : MatW1Inf I R ε₁ ε₃ c) :
    copiesVacExp α (MatW1Inf.truncation hε hα hc x) = MatW1Inf.vacExp I ε₁ ε₃ c x := by
  refine LinearMap.congr_fun (MatW1Inf.vacExp_unique
    (ε := (copiesVacExp α).comp (MatW1Inf.truncation hε hα hc).toLinearMap) ?_ fun s a b r x => ?_) x
  · exact (congrArg _ (VertexAlgHom.map_vac _)).trans (copiesVacExp_vac α)
  · change copiesVacExp α (MatW1Inf.truncation hε hα hc _) = 0
    rw [VertexAlgHom.map_prod, MatW1Inf.truncation_gen, map_smul, LinearMap.smul_apply, map_smul,
      copiesVacExp_miura _ _ (by omega), smul_zero]

variable (I α L) in
/-- **The vacuum expectation value** on the algebra `miuraW I α L` with `L` factors. -/
def miuraW.vacExp : (miuraW I α L).carrier →ₗ[R] R := (copiesVacExp α).comp (miuraW I α L).carrier.subtype

variable (I α L) in
/-- The algebra with `L` factors is the image of a truncation: a surjective homomorphism from the universal algebra
with the parameters `ε₁ = 1`, `ε₃ = α`, `c = L`, which preserves the vacuum expectation value and maps generators to
generators. -/
theorem miuraW.exists_truncation : ∃ f : VertexAlgHom R (MatW1Inf I R 1 α L) (miuraW I α L).carrier,
    Function.Surjective f ∧ (∀ x, miuraW.vacExp I α L (f x) = MatW1Inf.vacExp I 1 α L x) ∧
      ∀ s a b, f (MatW1Inf.gen 1 α L s a b) = miuraW.gen I α L s a b := by
  let t := MatW1Inf.truncation (I := I) (ε₁ := (1 : R)) (ε₃ := α) (c := (L : R)) isUnit_one (one_mul α) (one_mul _)
  have h : LinearMap.range t.toLinearMap = (miuraW I α L).carrier := MatW1Inf.range_truncation _ _ _
  let f : MatW1Inf I R 1 α L →ₗ[R] (miuraW I α L).carrier :=
    t.toLinearMap.codRestrict _ fun x => h.le (LinearMap.mem_range_self _ x)
  have hf : IsVertexHom f := ⟨Subtype.ext t.map_vac, fun n x y => Subtype.ext (t.map_prod n x y)⟩
  refine ⟨hf.toHom, fun y => ?_, copiesVacExp_truncation isUnit_one (one_mul α) (one_mul _), fun s a b =>
    Subtype.ext ((MatW1Inf.truncation_gen _ _ _ s a b).trans (by rw [one_pow, one_smul]; rfl))⟩
  obtain ⟨x, hx⟩ := LinearMap.mem_range.mp (h.ge y.2)
  exact ⟨x, Subtype.ext hx⟩

/-- The vacuum expectation value vanishes on derivatives. -/
theorem miuraW.vacExp_T (x : (miuraW I α L).carrier) : miuraW.vacExp I α L (T (𝕜 := R) x) = 0 := by
  obtain ⟨f, hf, h, -⟩ := miuraW.exists_truncation I α L
  obtain ⟨y, rfl⟩ := hf x
  rw [← VertexAlgHom.map_T, h, MatW1Inf.vacExp_T]

/-- The vacuum expectation value of a word with at least one letter is zero. -/
theorem miuraW.vacExp_basis {m : {m : MatMonomial I // ∀ p ∈ m, p.1.1 < L}} (hm : m.1 ≠ 0) :
    miuraW.vacExp I α L (miuraWBasis I α L m) = 0 := by
  obtain ⟨p, l, hl⟩ := List.exists_cons_of_ne_nil fun h0 : ordered m.1 = [] => hm (by
    rw [← coe_ordered m.1, h0]; rfl)
  change copiesVacExp α (miuraWBasis I α L m).1 = 0
  rw [miuraWBasis_apply, hl, modeWord_cons]
  exact copiesVacExp_miura _ _ (by omega) _ _ _

variable (I α L) in
/-- **The quotient of the algebra** `miuraW I α L` by its null vectors. Over a field it is simple, for every `α`
(`miuraW.simpleQuotient_simple`). If `α + K ≠ 0`, it is the only simple quotient (`miuraW.le_rad`). -/
abbrev miuraW.SimpleQuotient : Type _ := NullQuotient (χ := miuraW.vacExp I α L) miuraW.vacExp_T

end Truncation

/-! ### The simple quotient -/

namespace miuraW

/-- The vacuum expectation value vanishes on the vectors of every weight `d ≠ 0`. -/
theorem vacExp_eq_zero_of_mem_wt {R : Type*} [CommRing R] [Algebra ℚ R] {α : R} {L : ℕ} {d : ℤ} (hd : d ≠ 0)
    {x : (miuraW I α L).carrier} (hx : x ∈ wt I α L d) : vacExp I α L x = 0 := by
  refine (Submodule.span_le (p := LinearMap.ker (vacExp I α L))).mpr ?_ hx
  rintro _ ⟨m, hm, rfl⟩
  exact vacExp_basis fun h => hd (hm.symm.trans ((congrArg Nat.cast (monWeight_eq_zero.mpr h)).trans Nat.cast_zero))

variable {𝕜 : Type*} [Field 𝕜] [Algebra ℚ 𝕜] {α : 𝕜} {L : ℕ}

omit [Nontrivial I] in
variable (I α L) in
/-- The vacuum is not a null vector. So the quotient by the null vectors is not zero. -/
theorem vac_notMem_rad : vac (𝕜 := 𝕜) ∉ rad (vacExp I α L) := fun h => by
  have h1 : vacExp I α L (vac (𝕜 := 𝕜)) = 0 := apply_eq_zero_of_mem_rad h
  exact one_ne_zero ((copiesVacExp_vac (I := I) α).symm.trans h1)

/-- **The quotient of the algebra by its null vectors is simple**, for every `α`: a subspace that is stable under all
operators `a₍ₙ₎` is zero or the whole quotient. -/
theorem simpleQuotient_simple {J : Submodule 𝕜 (SimpleQuotient I α L)}
    (hJ : ∀ (a : SimpleQuotient I α L) (n : ℤ), ∀ x ∈ J, prod (𝕜 := 𝕜) n a x ∈ J) : J = ⊥ ∨ J = ⊤ :=
  nullQuotient_simple (weightGrading_cftType I α L) (fun _ hd _ => vacExp_eq_zero_of_mem_wt hd) _ hJ

/-- **The null vectors are the largest proper ideal**, if `α + K ≠ 0` for the number `K = |I|` of matrix indices: a
subspace that is stable under all operators `a₍ₙ₎` and does not contain the vacuum consists of null vectors. -/
theorem le_rad (h0 : α + Fintype.card I ≠ 0) {J : Submodule 𝕜 (miuraW I α L).carrier}
    (hJ : ∀ (a : (miuraW I α L).carrier) (n : ℤ), ∀ x ∈ J, prod (𝕜 := 𝕜) n a x ∈ J) (hvac : vac (𝕜 := 𝕜) ∉ J) :
    J ≤ rad (vacExp I α L) :=
  have h := weightGrading_isCompatible (miuraVirasoro_prod_one I α L (mul_inv_cancel₀ h0))
  le_rad_of_conformal (weightGrading_cftType I α L) (fun _ hd _ => vacExp_eq_zero_of_mem_wt hd)
    (fun _ _ hx => h.mode_zero hx) hJ hvac

end miuraW

end RectangularW
