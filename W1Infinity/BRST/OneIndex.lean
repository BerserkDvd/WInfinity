module

public import W1Infinity.BRST.LineEvenHom

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import VertexAlgebraTools.OperatorProducts.AffineGlAndPairsBasis
import W1Infinity.BRST.LineOdd

/-!
# One index: the homomorphism from `W_{1+∞}`

The free fields for one index of the parity `q` are a current `h` of the level `∓ε₁ε₂` and a pair `y`, `x` of the
parity `q` (`linesOPE`). The upper sign belongs to an even index, for which `y`, `x` are symplectic bosons, and the
lower sign to an odd index, for which they are fermions. Let `ε₁ + ε₂ + ε₃ = 0`.

* `exists_line_hom`: there is a homomorphism from `W_{1+∞}(ε₁, ε₂, ψ)`, `ψ = ±1/(ε₂ε₃)`, to the even part of the
  algebra of these fields that maps `J`, `T`, `V` to the explicit fields `lineJ`, `lineT`, `lineV`. For linearly
  independent `ε₁`, `ε₂` its kernel is the ideal of the box `(0, 1, 1)` for an even index and `(1, 0, 0)` for an odd
  index. The two cases are proved in `W1Infinity.BRST.LineEvenHom` and `W1Infinity.BRST.LineOdd`.
* `exists_matter_line_hom`: for irrational `Ψ` there is a homomorphism from `W_{1+∞}(1, -Ψ, ∓1/(Ψ(Ψ-1)))` to
  `V^Ψ(𝔤𝔩) ⊗ Sb` for one index with the same kernel that maps `J`, `T`, `V` to the elements `cosetJ`, `cosetT`,
  `cosetV`. In this case `h` is the current `A` of the affine algebra, and for `ε₁ = 1`, `ε₂ = -Ψ`, `ε₃ = Ψ - 1` the
  explicit fields are these elements.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open VertexAlgebraTools VertexSuperAlgebra LinearOPE GeneratingFunctions W1Infinity.W1Inf
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K]

/-! ### The homomorphism -/

section Hom

omit [Algebra ℚ K] in
/-- The superdimension for one index is its sign. -/
private theorem sdim_unit (q : Parity) : sdim K (fun _ : Unit => q) = sgn K q := by simp [sdim]

/-- The box for one index: `(0, 1, 1)` for an even index and `(1, 0, 0)` for an odd index. -/
private theorem cosetBox_unit : cosetBox (fun _ : Unit => Parity.even) = ![0, 1, 1] ∧
    cosetBox (fun _ : Unit => Parity.odd) = ![1, 0, 0] := by
  constructor <;> simp [cosetBox, evenCount, oddCount]

/-- **One index.** Let `φ` be the free fields for one index of the parity `q` in a vertex superalgebra `W` with
`|0⟩ ≠ 0`: a current `h` of the level `∓ε₁ε₂` and a pair `y`, `x` of the parity `q`. Let `ε₁ + ε₂ + ε₃ = 0`, where
`ε₁`, `ε₂` are linearly independent over `ℚ`, and let `e = 1/(ε₂ε₃)`. Then there is a homomorphism from
`W_{1+∞}(ε₁, ε₂, ψ)`, `ψ = ±e`, to the even part of `W` that maps `J`, `T`, `V` to the explicit fields `lineJ`, `lineT`,
`lineV`. Its kernel is the ideal of the box `(0, 1, 1)` for an even index and `(1, 0, 0)` for an odd index. -/
theorem exists_line_hom {W : Type*} [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W] (q : Parity)
    {ε₁ ε₂ ε₃ e ψ : K} (hs : ε₁ + ε₂ + ε₃ = 0) (he : e * (ε₂ * ε₃) = 1) (hψ : ψ = sdim K (fun _ : Unit => q) * e)
    (hε : LinearIndependent ℚ ![ε₁, ε₂]) {φ : Unit ⊕ (Unit ⊕ Unit) → W}
    (hφ : HasOPE (linesOPE (fun _ : Unit => q) (-(ε₁ * ε₂))) φ) (hv : vac (𝕜 := K) (V := W) ≠ 0) :
    ∃ f : VertexAlgHom K (W1Inf K ε₁ ε₂ ψ) (evenPart K W).carrier,
      (f (J ε₁ ε₂ ψ)).1 = lineJ ε₂ e (φ (.inl ())) (φ (.inr (.inr ()))) (φ (.inr (.inl ()))) ∧
      (f (stress ε₁ ε₂ ψ)).1 = lineT q ε₁ ε₂ e (φ (.inl ())) (φ (.inr (.inr ()))) (φ (.inr (.inl ()))) ∧
      (f (spin3 ε₁ ε₂ ψ)).1 = lineV q ε₁ ε₂ e (φ (.inl ())) (φ (.inr (.inr ()))) (φ (.inr (.inl ()))) ∧
      LinearMap.ker f.toLinearMap = boxIdeal hε ψ (cosetBox fun _ : Unit => q) := by
  cases q with
  | even =>
    obtain rfl : ψ = e := by rw [hψ, sdim_unit, sgn_even, one_mul]
    obtain ⟨f, f1, f2, f3, f4⟩ := Line.exists_even_hom hs he hφ
    exact ⟨f, f1, f2, f3, (f4 hv hε).trans (by rw [cosetBox_unit.1])⟩
  | odd =>
    obtain rfl : ψ = -e := by rw [hψ, sdim_unit, sgn_odd, neg_one_mul]
    obtain ⟨f, f1, f2, f3, f4⟩ := Line.exists_odd_hom hs he hφ
    exact ⟨f, f1, f2, f3, (f4 hv hε).trans (by rw [cosetBox_unit.2])⟩

end Hom

/-! ### The fields of the coset for one index -/

section Unit

variable (q : Parity) (Ψ : K)

/-- The free fields in `V^Ψ(𝔤𝔩) ⊗ Sb` for one index: the current `A ⊗ 1` and the pair `1 ⊗ y`, `1 ⊗ x`. -/
private def unitFields : Unit ⊕ (Unit ⊕ Unit) → Matter (fun _ : Unit => q) Ψ :=
  Sum.elim (fun _ => matterCurr (fun _ : Unit => q) Ψ ((), ())) (matterPair (fun _ : Unit => q) Ψ)

/-- The current `A` has the level `±Ψ`, which is `∓ε₁ε₂` for `ε₁ = 1`, `ε₂ = -Ψ`. -/
private theorem unitFields_hasOPE : HasOPE (linesOPE (fun _ : Unit => q) Ψ) (unitFields q Ψ) := by
  have hA := (gen_hasOPE (glOPE (fun _ : Unit => q) (Ψ - sdim K fun _ : Unit => q) 1)).map
    (VertexAlgebraTools.tensorInlHom (𝕜 := K) (V := VGl (fun _ : Unit => q) Ψ) (W := FreePairs K fun _ : Unit => q))
  have hP := (gen_hasOPE (pairOPE K fun _ : Unit => q)).map
    (VertexAlgebraTools.tensorInrHom (𝕜 := K) (V := VGl (fun _ : Unit => q) Ψ) (W := FreePairs K fun _ : Unit => q))
  refine HasOPE.sum (φ₁ := fun _ => matterCurr (fun _ : Unit => q) Ψ ((), ())) ⟨fun _ => ?_, fun _ _ => ?_,
    fun _ _ => ?_, fun _ _ n hn => hA.ge_two ((), ()) ((), ()) n hn⟩ hP
    fun _ _ n => VertexAlgebraTools.tensor_prod_left_right_nonneg (Int.natCast_nonneg n) _ _
  · have e := hA.homog ((), ())
    rwa [show (glOPE (fun _ : Unit => q) (Ψ - sdim K fun _ : Unit => q) 1).par ((), ()) = Parity.even from
      Parity.add_self q] at e
  · refine (hA.zero ((), ()) ((), ())).trans ?_
    change Finsupp.linearCombination K _ (glBracket _ _ _) + (0 : K) • _ =
      Finsupp.linearCombination K _ 0 + (0 : K) • _
    rw [linComb_glBracket]
    simp
  · refine (hA.one ((), ()) ((), ())).trans ?_
    congr 1
    simp only [glOPE, strForm, strace, heisOPE, sdim_unit, and_self, ite_true]
    ring

variable {W : Type*} [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W] (A : Unit × Unit → W) (φ : Unit ⊕ Unit → W)

/- For one index the explicit fields `matterJ'`, `matterT'`, `matterV'` of the coset are multiples of `lineJ`, `lineT`,
`lineV` for the parameters `ε₁ = 1`, `ε₂ = -Ψ`, `ε₃ = Ψ - 1`. -/

private theorem matterJ_unit : (Ψ * (Ψ - 1))⁻¹ • matterJ' K Ψ A φ =
    lineJ (-Ψ) (-(Ψ * (Ψ - 1))⁻¹) (A ((), ())) (φ (.inr ())) (φ (.inl ())) := by
  rw [matterJ', lineJ]
  simp only [Fintype.sum_unique, PUnit.default_eq_unit]
  module

private theorem matterT_unit : (2 * (Ψ * (Ψ - 1)))⁻¹ • matterT' K (fun _ => q) Ψ A φ =
    lineT q 1 (-Ψ) (-(Ψ * (Ψ - 1))⁻¹) (A ((), ())) (φ (.inr ())) (φ (.inl ())) := by
  have _ : CharZero K := algebraRat.charZero K
  have c1 : ratHalf K = 1 / 2 := by simp [ratHalf]
  have c2 : ∀ u : Unit, ∀ v : Unit, sg K (fun _ : Unit => q) u v = sgn K q := fun _ _ => (sgn_eq q).symm
  rw [matterT', lineT, mul_inv, c1]
  simp only [Fintype.sum_unique, PUnit.default_eq_unit, c2, sdim_unit]
  generalize (Ψ * (Ψ - 1))⁻¹ = i
  cases q <;> simp only [sgn_even, sgn_odd] <;> match_scalars <;> ring

private theorem matterV_unit : (6 * (Ψ * (Ψ - 1)))⁻¹ • matterV' K (fun _ => q) Ψ A φ =
    lineV q 1 (-Ψ) (-(Ψ * (Ψ - 1))⁻¹) (A ((), ())) (φ (.inr ())) (φ (.inl ())) := by
  have _ : CharZero K := algebraRat.charZero K
  have c1 : ratHalf K = 1 / 2 := by simp [ratHalf]
  have c2 : ∀ u : Unit, ∀ v : Unit, sg K (fun _ : Unit => q) u v = sgn K q := fun _ _ => (sgn_eq q).symm
  have c3 : algebraMap ℚ K (1 / 6) = 1 / 6 := by simp
  rw [matterV', lineV, mul_inv, c1, c3]
  simp only [Fintype.sum_unique, PUnit.default_eq_unit, c2, sdim_unit]
  generalize (Ψ * (Ψ - 1))⁻¹ = i
  cases q <;> simp only [sgn_even, sgn_odd] <;> match_scalars <;> ring

/-- The vacuum of `V^Ψ(𝔤𝔩(N|L)) ⊗ Sb` is not zero. -/
theorem matter_vac_ne_zero {I : Type*} [Fintype I] [DecidableEq I] (p : I → Parity) :
    vac (𝕜 := K) (V := Matter p Ψ) ≠ 0 := fun e => by
  obtain ⟨ε, h1, -⟩ := (glOPE_isLie p (Ψ - sdim K p) (1 : K)).exists_counit
  obtain ⟨ε', h2, -⟩ := (pairOPE_isLie (R := K) p).exists_counit
  have h3 := congrArg ((TensorProduct.lid K K).toLinearMap ∘ₗ TensorProduct.map ε ε') e
  change (TensorProduct.lid K K) (TensorProduct.map ε ε' (Voa.vac _ ⊗ₜ Voa.vac _)) = _ at h3
  rw [TensorProduct.map_tmul, h1, h2, map_zero, TensorProduct.lid_tmul, smul_eq_mul, mul_one] at h3
  exact one_ne_zero h3

/-- **One index in `V^Ψ(𝔤𝔩) ⊗ Sb`.** Let `Ψ` be irrational, in the form that `1` and `-Ψ` are linearly independent
over `ℚ`. There is a homomorphism from `W_{1+∞}(1, -Ψ, ψ)`, `ψ = ∓1/(Ψ(Ψ-1))`, to the even part of `V^Ψ(𝔤𝔩) ⊗ Sb` for
one index that maps `J`, `T`, `V` to the elements `cosetJ`, `cosetT`, `cosetV`. Its kernel is the ideal of the box
`(0, 1, 1)` for an even index and `(1, 0, 0)` for an odd index. -/
theorem exists_matter_line_hom {Ψ : K} (hε : LinearIndependent ℚ ![(1 : K), -Ψ]) :
    ∃ f : VertexAlgHom K (W1Inf K 1 (-Ψ) (-(sdim K fun _ : Unit => q) / (Ψ * (Ψ - 1))))
        (evenPart K (Matter (fun _ : Unit => q) Ψ)).carrier,
      (f (J 1 (-Ψ) _)).1 = cosetJ (fun _ : Unit => q) Ψ ∧ (f (stress 1 (-Ψ) _)).1 = cosetT (fun _ : Unit => q) Ψ ∧
      (f (spin3 1 (-Ψ) _)).1 = cosetV (fun _ : Unit => q) Ψ ∧
      LinearMap.ker f.toLinearMap = boxIdeal hε _ (cosetBox fun _ : Unit => q) := by
  have h0 : Ψ ≠ 0 := fun e => by simpa using (LinearIndependent.pair_iff.mp hε 0 1 (by rw [e]; simp)).2
  have h1 : Ψ - 1 ≠ 0 := fun e => by
    simpa using (LinearIndependent.pair_iff.mp hε 1 1 (by simp only [one_smul]; linear_combination -e)).2
  have hφ : HasOPE (linesOPE (fun _ : Unit => q) (-(1 * -Ψ))) (unitFields q Ψ) := by
    rw [one_mul, neg_neg]
    exact unitFields_hasOPE q Ψ
  obtain ⟨f, f1, f2, f3, f4⟩ := exists_line_hom q (ε₃ := Ψ - 1) (e := -(Ψ * (Ψ - 1))⁻¹) (by ring)
    (by linear_combination inv_mul_cancel₀ (mul_ne_zero h0 h1))
    (show -(sdim K fun _ : Unit => q) / (Ψ * (Ψ - 1)) = _ by ring) hε hφ (matter_vac_ne_zero _ _)
  exact ⟨f, f1.trans (matterJ_unit Ψ (matterCurr _ Ψ) (matterPair _ Ψ)).symm,
    f2.trans (matterT_unit q Ψ (matterCurr _ Ψ) (matterPair _ Ψ)).symm,
    f3.trans (matterV_unit q Ψ (matterCurr _ Ψ) (matterPair _ Ψ)).symm, f4⟩

end Unit

end W1Infinity.BRST
