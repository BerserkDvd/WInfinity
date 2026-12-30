module

public import RectangularW.Degenerate.MiuraInsertions
public import VertexAlgebraTools.DifferentialOperators.FiniteOrder
public import VertexAlgebraTools.Modules.InsertionComposition

import RectangularW.Degenerate.MiuraUniqueness
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Lines with matrix indices that cross one surface and end on another one

Take modules `M₁`, `N₁` of `W_{1+∞}` with matrix coefficients and with the parameter `c₁`, and modules `M₂`, `N₂` with
the parameter `c₂`. There are at least two matrix indices. The tensor products `M₁ ⊗ M₂` and `N₁ ⊗ N₂` are modules with
the parameter `c₁ + c₂`. We think of the two values of the parameter as two surfaces, and of the lines of
`RectangularW.Degenerate.Lines` as operators that depend on a point `x` and on matrix indices.

Let `O = ∑_{s ≤ n} O_s(x) (-e∂)^{n-s}` be a line that crosses the first surface: a matrix of differential operators of
finite order `n ∈ ℕ`, whose coefficients are operators from `M₁` to `N₁`. Let `φ⁻(x) = x^{s₀} ∑ᵢ φᵢ xⁱ` be a line that
ends on the second surface from the left: a column of fields from `M₂` to `N₂`. Together they are one line, the column

`(O φ⁻)_f(x) = ∑_g ∑_s O_{s,fg}(x) ⊗ (-e∂)^{n-s} φ⁻_g(x)`   (`composeLeft`)

of fields from `M₁ ⊗ M₂` to `N₁ ⊗ N₂`. In the same way a line `φ⁺` that ends on the first surface from the right, a row
of fields, and a line `O` that crosses the second surface give the row

`(φ⁺ O)_f(x) = ∑_g ∑_s (e∂)^{n-s} (φ⁺_g(x) ⊗ O_{s,gf}(x))`   (`composeRight`),

in which `O` acts on `φ⁺` from the right.

**Theorem** (`MatW1Inf.isInsertion_composeLeft`, `MatW1Inf.isInsertion_composeRight`). Let the two lines have the same
constant matrices `X^{ab}` and the same mass `e`, and let the exponent of `O` be `n`. Then `O φ⁻` is a line that ends
from the left, and `φ⁺ O` is a line that ends from the right, on modules with the parameter `c₁ + c₂` and with the same
matrices, mass and power `x^{s₀}`. The matrices and the mass can be arbitrary. The leading coefficient `O₀(x)` has to
commute with the matrices `X^{ab}`, `a ≠ b`.

* For the matrices and the mass of one of the two kinds of `RectangularW.Sphere.MiuraOperators`, that is, for degenerate
  fields, the condition on the leading coefficient follows from the others (`MatW1Inf.isInsertion_composeLeft_of_kind`,
  `MatW1Inf.isInsertion_composeRight_of_kind`).
* For Miura operators the leading coefficient is the identity matrix. So the theorem applies to every Miura family with
  the exponent `n` on a module on which its coefficients beyond the order `n` act by zero
  (`MatW1Inf.isInsertion_miuraOp_composeLeft`, `MatW1Inf.isInsertion_miuraOp_composeRight`). Examples are the modules of
  `n` copies of the affine vertex algebra of `𝔤𝔩(I)`, for the Miura operator of the first kind
  (`MatW1Inf.act_miuraSeq_eq_zero`).
* The compositions are again lines that end from one side, and their powers of `x` are bounded below on every vector
  (`exists_composeLeft_eq_zero`, `exists_composeRight_eq_zero`). So they can be composed with lines on further surfaces.
* A power `(-e∂)^{λ-s}` whose exponent is not a natural number does not act on Laurent series. Therefore the order of
  `O` has to be finite. For two lines that cross, the composition is defined for all exponents. For Miura operators it
  is the coproduct (`RectangularW.Sphere.Coproduct`).

*Proof.* This is a case of the general theorem on compositions of insertions at the same point, in
`VertexAlgebraTools.Modules.InsertionComposition`: it is enough that the actions on `O` from the right agree with the
actions on `φ⁻` from the left, and that the kinetic terms add up to the kinetic term of `O φ⁻`. For a power `xʳ` and a
constant matrix `X`

`(xʳ X O) φ⁻ = xʳ X (O φ⁻)`,   `(O X xʳ) φ⁻ = O (X xʳ φ⁻)`,   `(∂O - O∂) φ⁻ + O (∂φ⁻) = ∂(O φ⁻)`.

So the kinetic terms `-e (X ∂O - O X ∂)` of `O` and `-e X ∂φ⁻` of `φ⁻` add up to `-e X ∂(O φ⁻)`. In this step the power
`(-e∂)^{n+1}` appears, with the coefficient `X O₀ - O₀ X`. It vanishes for `X = X^{ab}`, `a ≠ b`. For `φ⁺ O` the
argument is the same, with the transposed operators.

## Sources

For matrices of size one see `W1Infinity.Degenerate.LineComposition`. There the composition is a case of the description
of general junctions by D. Gaiotto and M. Rapčák, *Miura operators, degenerate fields and the M2-M5 intersection*,
arXiv:2012.04118, (3.23): the operators that act from the right on the first junction are those that act from the left
on the second one, and the surfaces are combined by the coproduct. -/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra FormalCalculus
open TensorProduct (map₂)
open scoped TensorProduct

/-! ### The actions on lines in terms of Laurent series -/

section Series

variable {R : Type*} [CommRing R] {I F : Type*} [Fintype F] {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (ε₂ e : R) (X : I → I → Matrix F F R)

section Ends

variable (s₀ : R) {φ : F × ℤ → M →ₗ[R] N} {v : M} {Φ : F → HahnSeries ℤ N} (h : ∀ f i, φ (f, i) v = (Φ f).coeff i)
  (f : F) (i : ℤ)
include h

/-- The column `xʳ X^{ab} φ(x) v` for a line `φ` that ends from the left, in terms of the column `Φ(x) = φ(x) v` of
Laurent series. -/
theorem leftEnd_left (a b : I) (r : ℤ) :
    fieldOp φ ((leftEnd ε₂ e s₀ X).left (a, b) r (Finsupp.single (f, i) 1)) v =
      (∑ g, X a b f g • mulX (R := R) r (Φ g)).coeff i := by
  simp only [leftEnd, Finsupp.linearCombination_single, one_smul, map_sum, LinearMap.sum_apply, fieldOp_single,
    LinearMap.smul_apply, h, HahnSeries.coeff_sum, HahnSeries.coeff_smul, coeff_mulX]

/-- The term `ε₂ ∂φ` in the commutator of `P₍₀₎` with a line `φ` that ends from the left. -/
theorem leftEnd_translation : fieldOp φ ((leftEnd ε₂ e s₀ X).kinetic .translation (Finsupp.single (f, i) 1)) v =
    (ε₂ • derivX s₀ (Φ f)).coeff i := by
  simp only [leftEnd, Finsupp.linearCombination_single, one_smul, fieldOp_single, LinearMap.smul_apply, h, mul_smul,
    HahnSeries.coeff_smul, coeff_derivX]

/-- The kinetic term `-e X^{ab} ∂φ` of a line `φ` that ends from the left. -/
theorem leftEnd_charge {a b : I} (hab : a ≠ b) :
    fieldOp φ ((leftEnd ε₂ e s₀ X).kinetic (.charge a b hab) (Finsupp.single (f, i) 1)) v =
      (-e • ∑ g, X a b f g • derivX s₀ (Φ g)).coeff i := by
  simp only [leftEnd, Finsupp.linearCombination_single, one_smul, map_sum, LinearMap.sum_apply, fieldOp_single,
    LinearMap.smul_apply, h, HahnSeries.coeff_sum, HahnSeries.coeff_smul, coeff_derivX, Finset.smul_sum]
  exact Finset.sum_congr rfl fun g _ => by module

/-- The row `φ(x) v X^{ab} xʳ` for a line `φ` that ends from the right, in terms of the row `Φ(x) = φ(x) v` of Laurent
series. -/
theorem rightEnd_right (a b : I) (r : ℤ) :
    fieldOp φ ((rightEnd ε₂ e s₀ X).right (a, b) r (Finsupp.single (f, i) 1)) v =
      (∑ g, X a b g f • mulX (R := R) r (Φ g)).coeff i := by
  simp only [rightEnd, Finsupp.linearCombination_single, one_smul, map_sum, LinearMap.sum_apply, fieldOp_single,
    LinearMap.smul_apply, h, HahnSeries.coeff_sum, HahnSeries.coeff_smul, coeff_mulX]

/-- The term `ε₂ ∂φ` in the commutator of `P₍₀₎` with a line `φ` that ends from the right. -/
theorem rightEnd_translation : fieldOp φ ((rightEnd ε₂ e s₀ X).kinetic .translation (Finsupp.single (f, i) 1)) v =
    (ε₂ • derivX s₀ (Φ f)).coeff i := by
  simp only [rightEnd, Finsupp.linearCombination_single, one_smul, fieldOp_single, LinearMap.smul_apply, h, mul_smul,
    HahnSeries.coeff_smul, coeff_derivX]

/-- The kinetic term `-e ∂φ X^{ab}` of a line `φ` that ends from the right. -/
theorem rightEnd_charge {a b : I} (hab : a ≠ b) :
    fieldOp φ ((rightEnd ε₂ e s₀ X).kinetic (.charge a b hab) (Finsupp.single (f, i) 1)) v =
      (-e • ∑ g, X a b g f • derivX s₀ (Φ g)).coeff i := by
  simp only [rightEnd, Finsupp.linearCombination_single, one_smul, map_sum, LinearMap.sum_apply, fieldOp_single,
    LinearMap.smul_apply, h, HahnSeries.coeff_sum, HahnSeries.coeff_smul, coeff_derivX, Finset.smul_sum]
  exact Finset.sum_congr rfl fun g _ => by module

end Ends

section Crossing

/-- **The entry `(f, g)` of a line that crosses**, with the coefficients `O_{fg,i,s}`, as a symbol: the map that sends a
vector `v` to the operator `∑_{i,s} O_{fg,i,s}(v) xⁱ (-e∂)^{λ-s}`, a Laurent series in `(-e∂)⁻¹`. -/
def crossingSymbol (O : F × F × ℤ × ℕ → M →ₗ[R] N) (hO : ∀ f g s v, ∃ K : ℤ, ∀ i < K, O (f, g, i, s) v = 0) (f g : F) :
    M →ₗ[R] HahnSeries ℤ (HahnSeries ℤ N) := laurentSymbol (fun x => O (f, g, x)) (hO f g)

variable [Algebra ℚ R] (lam : R) (O : F × F × ℤ × ℕ → M →ₗ[R] N)
  (hO : ∀ f g s v, ∃ K : ℤ, ∀ i < K, O (f, g, i, s) v = 0) (f g : F) (i : ℤ) (s : ℕ) (v : M)

omit [Fintype F] [Algebra ℚ R] in
/-- The coefficients of a line that crosses, as coefficients of its symbol. -/
theorem coeffMat_fieldOp : coeffMat (fieldOp O) i s v f g = ((crossingSymbol O hO f g v).coeff s).coeff i := by
  rw [coeffMat, fieldOp_single, one_smul, crossingSymbol, coeff_laurentSymbol]

omit [Algebra ℚ R] in
/-- If the leading coefficient of a line that crosses commutes with a constant matrix, then so does the leading
coefficient of the matrix of the symbols. -/
theorem crossingSymbol_leading {Y : Matrix F F R} (lead : ∀ i f g, constMul Y (coeffMat (fieldOp O) i 0 v) f g =
    mulConst (coeffMat (fieldOp O) i 0 v) Y f g) (f g : F) : ∑ h, Y f h • (crossingSymbol O hO h g v).coeff 0 =
      ∑ h, Y h g • (crossingSymbol O hO f h v).coeff 0 := HahnSeries.ext (funext fun i => by
  have h := lead i f g
  simp only [constMul, mulConst, coeffMat_fieldOp O hO, Nat.cast_zero] at h
  simpa only [HahnSeries.coeff_sum, HahnSeries.coeff_smul] using h)

/-- The matrix `xʳ X^{ab} O` for a line `O` that crosses, in terms of the symbols of its entries. -/
theorem fieldOp_crossing_left (a b : I) (r : ℤ) :
    fieldOp O ((crossing ε₂ e lam X).left (a, b) r (Finsupp.single (f, g, i, s) 1)) v =
      ((∑ h, X a b f h • mapCoeff (mulX (R := R) r) (crossingSymbol O hO h g v)).coeff s).coeff i := by
  simp only [crossing_left, constMul, coeffMat_fieldOp O hO, HahnSeries.coeff_sum, HahnSeries.coeff_smul,
    coeff_mapCoeff, coeff_mulX]

/-- The matrix `O X^{ab} xʳ` for a line `O` that crosses, in terms of the symbols of its entries. -/
theorem fieldOp_crossing_right (a b : I) (r : ℤ) :
    fieldOp O ((crossing ε₂ e lam X).right (a, b) r (Finsupp.single (f, g, i, s) 1)) v =
      ((∑ h, X a b h g • symbolHom (-e) lam (derivX 0) (mulX r) (crossingSymbol O hO f h v)).coeff s).coeff i := by
  simp only [crossing_right, mulConst, coeffMat_fieldOp O hO, HahnSeries.coeff_sum, HahnSeries.coeff_smul,
    coeff_symbolHom_mulX _ _ _ fun s hs => coeff_laurentSymbol_neg _ _ v hs, crossingSymbol, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun k hk => ?_
  rw [poleNum, Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), ← invFact_mul_descPoch,
    ← invFact_mul_descPoch, show lam - ((s : R) - k) = lam - s + k by ring]
  module

/-- The term `ε₂ (∂O - O∂)` in the commutator of `P₍₀₎` with a line `O` that crosses. -/
theorem fieldOp_crossing_translation :
    fieldOp O ((crossing ε₂ e lam X).kinetic .translation (Finsupp.single (f, g, i, s) 1)) v =
      ((ε₂ • mapCoeff (derivX (0 : R)) (crossingSymbol O hO f g v)).coeff s).coeff i := by
  rw [crossing_translation, coeffMat_fieldOp O hO, HahnSeries.coeff_smul, HahnSeries.coeff_smul, coeff_mapCoeff,
    coeff_derivX, add_zero, smul_smul]

/-- The kinetic term `-e (X^{ab} ∂O - O X^{ab} ∂)` of a line `O` that crosses. -/
theorem fieldOp_crossing_charge {a b : I} (hab : a ≠ b) :
    fieldOp O ((crossing ε₂ e lam X).kinetic (.charge a b hab) (Finsupp.single (f, g, i, s) 1)) v =
      ((derivCommutator (-e) (X a b) (fun f g => crossingSymbol O hO f g v) f g).coeff s).coeff i := by
  simp only [crossing_charge, constMul, mulConst, coeffMat_fieldOp O hO, derivCommutator, HahnSeries.coeff_sum,
    HahnSeries.coeff_smul, HahnSeries.coeff_add, HahnSeries.coeff_sub, coeff_mapCoeff, coeff_derivX, coeff_mulX,
    Finset.smul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [show (s : ℤ) - -1 = ((s + 1 : ℕ) : ℤ) by push_cast; ring]
  module

end Crossing

end Series

/-! ### A line that crosses and a line that ends from the left -/

section Left

variable {R : Type*} [CommRing R] {F : Type*} [Fintype F] {M₁ N₁ M₂ N₂ : Type*} [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup N₁] [Module R N₁] [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂] (e s₀ : R) (n : ℕ)
  (O : F × F × ℤ × ℕ → M₁ →ₗ[R] N₁) (hO : ∀ f g s v, ∃ K : ℤ, ∀ i < K, O (f, g, i, s) v = 0)
  (φ : F × ℤ → M₂ →ₗ[R] N₂) (hφ : ∀ f w, ∃ K : ℤ, ∀ i < K, φ (f, i) w = 0)

/-- **The composition at the same point** of the matrix of differential operators `O = ∑ O_{fg,i,s} xⁱ (-e∂)^{n-s}`,
which acts on the first factor, with the column of fields `φ_f(x) = x^{s₀} ∑ φ_{f,i} xⁱ`, which acts on the second
factor: the coefficients of the column `v ⊗ w ↦ ∑_g ∑_{i,s} xⁱ O_{fg,i,s} v ⊗ (-e∂)^{n-s} φ_g(x) w`. -/
def composeLeft (y : F × ℤ) : M₁ ⊗[R] M₂ →ₗ[R] N₁ ⊗[R] N₂ :=
  ∑ g, coeffHom R _ y.2 ∘ₗ TensorProduct.lift ((symbolApply (TensorProduct.mk R N₁ N₂) (-e) s₀ n).compl₁₂
    (crossingSymbol O hO y.1 g) (laurentField (fun i => φ (g, i)) (hφ g)))

/-- The composition on a pure tensor. -/
theorem composeLeft_tmul (f : F) (i : ℤ) (v : M₁) (w : M₂) : composeLeft e s₀ n O hO φ hφ (f, i) (v ⊗ₜ w) =
    (∑ g, symbolApply (TensorProduct.mk R N₁ N₂) (-e) s₀ n (crossingSymbol O hO f g v)
      (laurentField (fun i => φ (g, i)) (hφ g) w)).coeff i := by
  rw [composeLeft, LinearMap.sum_apply, HahnSeries.coeff_sum]
  rfl

/-- The powers of `x` in the composition are bounded below on every vector. -/
theorem exists_composeLeft_eq_zero (f : F) (u : M₁ ⊗[R] M₂) :
    ∃ K : ℤ, ∀ i < K, composeLeft e s₀ n O hO φ hφ (f, i) u = 0 := exists_eq_zero_of_tmul (fun v w =>
  (exists_coeff_eq_zero _).imp fun _ hK i hi => (composeLeft_tmul e s₀ n O hO φ hφ f i v w).trans (hK i hi)) u

variable [Algebra ℚ R] {I : Type*} {X : I → I → Matrix F F R}

/-- The column `O φ` is a composition of `O` and `φ` at the same point, in the sense of the general theorem on
insertions, for the data of a line that ends from the left. The order of `O` is at most `n`, and the leading coefficient
of `O` commutes with the matrices `X^{ab}`, `a ≠ b`. -/
theorem isComposition_composeLeft (ε₂ : R) (order : ∀ f g i s, n < s → O (f, g, i, s) = 0)
    (lead : ∀ a b, a ≠ b → ∀ i v f g, constMul (X a b) (coeffMat (fieldOp O) i 0 v) f g =
      mulConst (coeffMat (fieldOp O) i 0 v) (X a b) f g) (y : F × ℤ) :
    IsComposition (crossing ε₂ e n X) (leftEnd ε₂ e s₀ X) (leftEnd ε₂ e s₀ X) (fieldOp O) (fieldOp φ)
      (fieldOp (composeLeft e s₀ n O hO φ hφ)) (Finsupp.single y 1) := by
  obtain ⟨f, l⟩ := y
  intro S S' hS hS' n₀
  -- common bounds, and the finite sum `θ` for them
  obtain ⟨K₁, hK₁⟩ := exists_laurentSymbol_mem hS (c := fun (p : F × F) x => O (p.1, p.2, x)) (fun p => hO p.1 p.2) n
  obtain ⟨K₂, hK₂⟩ := exists_laurentField_mem hS' (φ := fun g i => φ (g, i)) hφ
  obtain ⟨θ, hθ⟩ := exists_kernel_symbolApply (M := M₁) (N := N₁) (M' := M₂) (N' := N₂) (-e) s₀ n
    (K₁ + min n₀ 0 - n - 1) (K₂ + min n₀ 0 - 1) l (fun (g : F) y => Finsupp.single (f, g, y) (1 : R))
      fun g i => Finsupp.single (g, i) (1 : R)
  refine ⟨θ, fun v hv w hw => ?_⟩
  let C := fun f g => crossingSymbol O hO f g v
  let Ψ := fun g => laurentField (fun i => φ (g, i)) (hφ g) w
  let Λ := symbolApply (TensorProduct.mk R N₁ N₂) (-e) s₀ n
  have hC : ∀ f g, C f g ∈ boundedSymbols R N₁ n K₁ := fun f g => hK₁ v hv (f, g)
  have hΨ : ∀ g, Ψ g ∈ boundedSeries R N₂ K₂ := hK₂ w hw
  have hn : ∀ f g (s : ℤ), (n : ℤ) < s → (C f g).coeff s = 0 := fun f g s =>
    coeff_laurentSymbol_of_order _ _ v (order f g)
  have eΨ : ∀ g i, φ (g, i) w = (Ψ g).coeff i := fun g i => rfl
  have eG : ∀ f i, composeLeft e s₀ n O hO φ hφ (f, i) (v ⊗ₜ w) = (∑ g, Λ (C f g) (Ψ g)).coeff i :=
    fun f i => composeLeft_tmul e s₀ n O hO φ hφ f i v w
  -- the value on `θ`, without operators, and with an operator on the first or on the second test function
  have aC : ∀ g, C f g ∈ boundedSymbols R N₁ n (K₁ + min n₀ 0 - n - 1) := fun g =>
    boundedSymbols_antitone (by omega) (hC f g)
  have aΨ : ∀ g, Ψ g ∈ boundedSeries R N₂ (K₂ + min n₀ 0 - 1) := fun g => boundedSeries_antitone (by omega) (hΨ g)
  have bC : ∀ g i (s : ℕ), fieldOp O (Finsupp.single (f, g, i, s) 1) v = ((C f g).coeff s).coeff i := fun g i s =>
    coeffMat_fieldOp O hO f g i s v
  have bΨ : ∀ g i, fieldOp φ (Finsupp.single (g, i) 1) w = (Ψ g).coeff i := fun g i => by
    rw [fieldOp_single, one_smul, eΨ]
  have h0 := hθ (fieldOp O) (fieldOp φ) v w LinearMap.id LinearMap.id (C f) Ψ aC aΨ bC bΨ
  have h1 : ∀ (D : Module.End R (F × F × ℤ × ℕ →₀ R)) (C' : F → HahnSeries ℤ (HahnSeries ℤ N₁)),
      (∀ g, C' g ∈ boundedSymbols R N₁ n (K₁ + min n₀ 0 - n - 1)) →
        (∀ g i (s : ℕ), fieldOp O (D (Finsupp.single (f, g, i, s) 1)) v = ((C' g).coeff s).coeff i) →
          map₂ (fieldOp O) (fieldOp φ) (D.rTensor _ θ) (v ⊗ₜ w) = (∑ g, Λ (C' g) (Ψ g)).coeff l :=
    fun D C' hC' h => hθ (fieldOp O) (fieldOp φ) v w D LinearMap.id C' Ψ hC' aΨ h bΨ
  have h2 : ∀ (D : Module.End R (F × ℤ →₀ R)) (Ψ' : F → HahnSeries ℤ N₂),
      (∀ g, Ψ' g ∈ boundedSeries R N₂ (K₂ + min n₀ 0 - 1)) →
        (∀ g i, fieldOp φ (D (Finsupp.single (g, i) 1)) w = (Ψ' g).coeff i) →
          map₂ (fieldOp O) (fieldOp φ) (D.lTensor _ θ) (v ⊗ₜ w) = (∑ g, Λ (C f g) (Ψ' g)).coeff l :=
    fun D Ψ' hΨ' h => hθ (fieldOp O) (fieldOp φ) v w LinearMap.id D (C f) Ψ' aC hΨ' bC h
  constructor
  case value => rw [fieldOp_single, one_smul, eG, ← h0, TensorProduct.map_id, LinearMap.id_apply]
  case left =>
    rintro ⟨a, b⟩ r hr
    rw [leftEnd_left ε₂ e X s₀ eG, symbolApply_matrix_left, h1 _ _ (fun g => sum_mem fun h _ =>
      Submodule.smul_mem _ _ (mulX_left_mem_boundedSymbols (hC h g) (by omega))) fun g i s =>
        fieldOp_crossing_left ε₂ e X n O hO f g i s v a b r]
  case right =>
    intro p r _
    simp only [leftEnd, Pi.zero_apply, LinearMap.zero_apply, LinearMap.lTensor_zero, map_zero]
  case middle =>
    rintro ⟨a, b⟩ r hr
    rw [h1 _ _ (fun g => sum_mem fun h _ => Submodule.smul_mem _ _ (mulX_right_mem_boundedSymbols (hC f h) _ _
      (by omega))) fun g i s => fieldOp_crossing_right ε₂ e X n O hO f g i s v a b r, symbolApply_matrix_middle,
      h2 _ _ (fun g => sum_mem fun h _ => Submodule.smul_mem _ _ (mulX_mem_boundedSeries (hΨ h) (by omega)))
        fun g i => leftEnd_left ε₂ e X s₀ eΨ g i a b r]
  case kinetic =>
    rintro (_ | ⟨a, b, hab⟩)
    · rw [map_add, LinearMap.add_apply, leftEnd_translation ε₂ e X s₀ eG, ← derivX_symbolApply_sum,
        HahnSeries.coeff_add, h1 _ _ (fun g => Submodule.smul_mem _ _ (derivX_mem_boundedSymbols (hC f g) 0
          (by omega))) fun g i s => fieldOp_crossing_translation ε₂ e X n O hO f g i s v,
        h2 _ _ (fun g => Submodule.smul_mem _ _ (derivX_mem_boundedSeries (hΨ g) s₀ (by omega)))
          fun g i => leftEnd_translation ε₂ e X s₀ eΨ g i]
    · rw [map_add, LinearMap.add_apply, leftEnd_charge ε₂ e X s₀ eG, ← symbolApply_derivCommutator _ _ _ _ _ hn,
        HahnSeries.coeff_add, h1 _ _ (derivCommutator_mem _ hn hC (crossingSymbol_leading O hO v fun i =>
          lead a b hab i v) (by omega) f) fun g i s => fieldOp_crossing_charge ε₂ e X n O hO f g i s v hab,
        h2 _ _ (fun g => Submodule.smul_mem _ _ (sum_mem fun h _ => Submodule.smul_mem _ _
          (derivX_mem_boundedSeries (hΨ h) s₀ (by omega)))) fun g i => leftEnd_charge ε₂ e X s₀ eΨ g i hab]
  case potential =>
    intro b m
    simp only [crossing, leftEnd, Pi.zero_apply, LinearMap.zero_apply, LinearMap.lTensor_zero, LinearMap.rTensor_zero,
      add_zero, map_zero]

end Left

/-! ### A line that ends from the right and a line that crosses -/

section Right

variable {R : Type*} [CommRing R] {F : Type*} [Fintype F] {M₁ N₁ M₂ N₂ : Type*} [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup N₁] [Module R N₁] [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂] (e s₀ : R) (n : ℕ)
  (φ : F × ℤ → M₁ →ₗ[R] N₁) (hφ : ∀ f v, ∃ K : ℤ, ∀ i < K, φ (f, i) v = 0)
  (O : F × F × ℤ × ℕ → M₂ →ₗ[R] N₂) (hO : ∀ f g s w, ∃ K : ℤ, ∀ i < K, O (f, g, i, s) w = 0)

/-- **The composition at the same point** of the row of fields `φ_f(x) = x^{s₀} ∑ φ_{f,i} xⁱ`, which acts on the first
factor, with the matrix of differential operators `O = ∑ O_{fg,i,s} xⁱ (-e∂)^{n-s}`, which acts on the second factor and
on the functions `φ_f(x)` from the right: the coefficients of the row
`v ⊗ w ↦ ∑_g ∑_{i,s} (e∂)^{n-s} (φ_g(x) v ⊗ xⁱ O_{gf,i,s} w)`. -/
def composeRight (y : F × ℤ) : M₁ ⊗[R] M₂ →ₗ[R] N₁ ⊗[R] N₂ :=
  ∑ g, coeffHom R _ y.2 ∘ₗ TensorProduct.lift ((transposeApply (TensorProduct.mk R N₁ N₂).flip (-e) s₀ n).compl₁₂
    (crossingSymbol O hO g y.1) (laurentField (fun i => φ (g, i)) (hφ g))).flip

/-- The composition on a pure tensor. -/
theorem composeRight_tmul (f : F) (i : ℤ) (v : M₁) (w : M₂) : composeRight e s₀ n φ hφ O hO (f, i) (v ⊗ₜ w) =
    (∑ g, transposeApply (TensorProduct.mk R N₁ N₂).flip (-e) s₀ n (crossingSymbol O hO g f w)
      (laurentField (fun i => φ (g, i)) (hφ g) v)).coeff i := by
  rw [composeRight, LinearMap.sum_apply, HahnSeries.coeff_sum]
  rfl

/-- The powers of `x` in the composition are bounded below on every vector. -/
theorem exists_composeRight_eq_zero (f : F) (u : M₁ ⊗[R] M₂) :
    ∃ K : ℤ, ∀ i < K, composeRight e s₀ n φ hφ O hO (f, i) u = 0 := exists_eq_zero_of_tmul (fun v w =>
  (exists_coeff_eq_zero _).imp fun _ hK i hi => (composeRight_tmul e s₀ n φ hφ O hO f i v w).trans (hK i hi)) u

variable [Algebra ℚ R] {I : Type*} {X : I → I → Matrix F F R}

/-- The row `φ O` is a composition of `φ` and `O` at the same point, in the sense of the general theorem on
insertions, for the data of a line that ends from the right. The order of `O` is at most `n`, and the leading
coefficient of `O` commutes with the matrices `X^{ab}`, `a ≠ b`. -/
theorem isComposition_composeRight (ε₂ : R) (order : ∀ f g i s, n < s → O (f, g, i, s) = 0)
    (lead : ∀ a b, a ≠ b → ∀ i w f g, constMul (X a b) (coeffMat (fieldOp O) i 0 w) f g =
      mulConst (coeffMat (fieldOp O) i 0 w) (X a b) f g) (y : F × ℤ) :
    IsComposition (rightEnd ε₂ e s₀ X) (crossing ε₂ e n X) (rightEnd ε₂ e s₀ X) (fieldOp φ) (fieldOp O)
      (fieldOp (composeRight e s₀ n φ hφ O hO)) (Finsupp.single y 1) := by
  obtain ⟨f, l⟩ := y
  intro S S' hS hS' n₀
  -- common bounds, and the finite sum `θ` for them
  obtain ⟨K₁, hK₁⟩ := exists_laurentSymbol_mem hS' (c := fun (p : F × F) x => O (p.1, p.2, x)) (fun p => hO p.1 p.2) n
  obtain ⟨K₂, hK₂⟩ := exists_laurentField_mem hS (φ := fun g i => φ (g, i)) hφ
  obtain ⟨θ, hθ⟩ := exists_kernel_transposeApply (M := M₁) (N := N₁) (M' := M₂) (N' := N₂) (-e) s₀ n
    (K₁ + min n₀ 0 - n - 1) (K₂ + min n₀ 0 - 1) l (fun (g : F) i => Finsupp.single (g, i) (1 : R))
      fun g y => Finsupp.single (g, f, y) (1 : R)
  refine ⟨θ, fun v hv w hw => ?_⟩
  let C := fun f g => crossingSymbol O hO f g w
  let Ψ := fun g => laurentField (fun i => φ (g, i)) (hφ g) v
  let Λ := transposeApply (TensorProduct.mk R N₁ N₂).flip (-e) s₀ n
  have hC : ∀ f g, C f g ∈ boundedSymbols R N₂ n K₁ := fun f g => hK₁ w hw (f, g)
  have hΨ : ∀ g, Ψ g ∈ boundedSeries R N₁ K₂ := hK₂ v hv
  have hn : ∀ f g (s : ℤ), (n : ℤ) < s → (C f g).coeff s = 0 := fun f g s =>
    coeff_laurentSymbol_of_order _ _ w (order f g)
  have eΨ : ∀ g i, φ (g, i) v = (Ψ g).coeff i := fun g i => rfl
  have eG : ∀ f i, composeRight e s₀ n φ hφ O hO (f, i) (v ⊗ₜ w) = (∑ g, Λ (C g f) (Ψ g)).coeff i :=
    fun f i => composeRight_tmul e s₀ n φ hφ O hO f i v w
  -- the value on `θ`, without operators, and with an operator on the first or on the second test function
  have aC : ∀ g, C g f ∈ boundedSymbols R N₂ n (K₁ + min n₀ 0 - n - 1) := fun g =>
    boundedSymbols_antitone (by omega) (hC g f)
  have aΨ : ∀ g, Ψ g ∈ boundedSeries R N₁ (K₂ + min n₀ 0 - 1) := fun g => boundedSeries_antitone (by omega) (hΨ g)
  have bC : ∀ g i (s : ℕ), fieldOp O (Finsupp.single (g, f, i, s) 1) w = ((C g f).coeff s).coeff i := fun g i s =>
    coeffMat_fieldOp O hO g f i s w
  have bΨ : ∀ g i, fieldOp φ (Finsupp.single (g, i) 1) v = (Ψ g).coeff i := fun g i => by
    rw [fieldOp_single, one_smul, eΨ]
  have h0 := hθ (fieldOp φ) (fieldOp O) v w LinearMap.id LinearMap.id Ψ (fun g => C g f) aC aΨ bΨ bC
  have h1 : ∀ (D : Module.End R (F × ℤ →₀ R)) (Ψ' : F → HahnSeries ℤ N₁),
      (∀ g, Ψ' g ∈ boundedSeries R N₁ (K₂ + min n₀ 0 - 1)) →
        (∀ g i, fieldOp φ (D (Finsupp.single (g, i) 1)) v = (Ψ' g).coeff i) →
          map₂ (fieldOp φ) (fieldOp O) (D.rTensor _ θ) (v ⊗ₜ w) = (∑ g, Λ (C g f) (Ψ' g)).coeff l :=
    fun D Ψ' hΨ' h => hθ (fieldOp φ) (fieldOp O) v w D LinearMap.id Ψ' (fun g => C g f) aC hΨ' h bC
  have h2 : ∀ (D : Module.End R (F × F × ℤ × ℕ →₀ R)) (C' : F → HahnSeries ℤ (HahnSeries ℤ N₂)),
      (∀ g, C' g ∈ boundedSymbols R N₂ n (K₁ + min n₀ 0 - n - 1)) →
        (∀ g i (s : ℕ), fieldOp O (D (Finsupp.single (g, f, i, s) 1)) w = ((C' g).coeff s).coeff i) →
          map₂ (fieldOp φ) (fieldOp O) (D.lTensor _ θ) (v ⊗ₜ w) = (∑ g, Λ (C' g) (Ψ g)).coeff l :=
    fun D C' hC' h => hθ (fieldOp φ) (fieldOp O) v w LinearMap.id D Ψ C' hC' aΨ bΨ h
  constructor
  case value => rw [fieldOp_single, one_smul, eG, ← h0, TensorProduct.map_id, LinearMap.id_apply]
  case left =>
    intro p r _
    simp only [rightEnd, Pi.zero_apply, LinearMap.zero_apply, LinearMap.rTensor_zero, map_zero]
  case right =>
    rintro ⟨a, b⟩ r hr
    rw [rightEnd_right ε₂ e X s₀ eG, transposeApply_matrix_right, h2 _ _ (fun g => sum_mem fun h _ =>
      Submodule.smul_mem _ _ (mulX_right_mem_boundedSymbols (hC g h) _ _ (by omega))) fun g i s =>
        fieldOp_crossing_right ε₂ e X n O hO g f i s w a b r]
  case middle =>
    rintro ⟨a, b⟩ r hr
    rw [h2 _ _ (fun g => sum_mem fun h _ => Submodule.smul_mem _ _ (mulX_left_mem_boundedSymbols (hC h f)
      (by omega))) fun g i s => fieldOp_crossing_left ε₂ e X n O hO g f i s w a b r, transposeApply_matrix_middle,
      h1 _ _ (fun g => sum_mem fun h _ => Submodule.smul_mem _ _ (mulX_mem_boundedSeries (hΨ h) (by omega)))
        fun g i => rightEnd_right ε₂ e X s₀ eΨ g i a b r]
  case kinetic =>
    rintro (_ | ⟨a, b, hab⟩)
    · rw [map_add, LinearMap.add_apply, rightEnd_translation ε₂ e X s₀ eG, ← derivX_transposeApply_sum,
        HahnSeries.coeff_add, h1 _ _ (fun g => Submodule.smul_mem _ _ (derivX_mem_boundedSeries (hΨ g) s₀ (by omega)))
          fun g i => rightEnd_translation ε₂ e X s₀ eΨ g i,
        h2 _ _ (fun g => Submodule.smul_mem _ _ (derivX_mem_boundedSymbols (hC g f) 0 (by omega)))
          fun g i s => fieldOp_crossing_translation ε₂ e X n O hO g f i s w]
    · rw [map_add, LinearMap.add_apply, rightEnd_charge ε₂ e X s₀ eG, ← transposeApply_derivCommutator _ _ _ _ _ hn,
        HahnSeries.coeff_add, h1 _ _ (fun g => Submodule.smul_mem _ _ (sum_mem fun h _ => Submodule.smul_mem _ _
          (derivX_mem_boundedSeries (hΨ h) s₀ (by omega)))) fun g i => rightEnd_charge ε₂ e X s₀ eΨ g i hab,
        h2 _ _ (fun g => derivCommutator_mem _ hn hC (crossingSymbol_leading O hO w fun i => lead a b hab i w)
          (by omega) g f) fun g i s => fieldOp_crossing_charge ε₂ e X n O hO g f i s w hab]
  case potential =>
    intro b m
    simp only [crossing, rightEnd, Pi.zero_apply, LinearMap.zero_apply, LinearMap.lTensor_zero, LinearMap.rTensor_zero,
      add_zero, map_zero]

end Right

/-! ### The compositions are lines on both surfaces -/

namespace MatW1Inf

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I]
  {M₁ N₁ M₂ N₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup N₁] [Module R N₁] [AddCommGroup M₂] [Module R M₂]
  [AddCommGroup N₂] [Module R N₂] {s₀ : R} {n : ℕ}

attribute [local instance] tensorModule

section Lines

variable {ε₁ ε₂ ε₃ c₁ c₂ e : R} {F : Type*} [Fintype F] {X : I → I → Matrix F F R}
  [VertexModule R (MatW1Inf I R ε₁ ε₃ c₁) M₁] [VertexModule R (MatW1Inf I R ε₁ ε₃ c₁) N₁]
  [VertexModule R (MatW1Inf I R ε₁ ε₃ c₂) M₂] [VertexModule R (MatW1Inf I R ε₁ ε₃ c₂) N₂]

/-- **A line that crosses the first surface and ends on the second one from the left.** Let `O` be a line of finite
order `n` that crosses the surface with the parameter `c₁`, and let `φ` be a line that ends from the left on the surface
with the parameter `c₂`, with the same constant matrices `X^{ab}` and the same mass `e`. If the leading coefficient of
`O` commutes with the matrices `X^{ab}`, `a ≠ b`, then the column `O φ` of fields between the tensor products is a line
that ends from the left on the surface with the parameter `c₁ + c₂`, with the same data. -/
theorem isInsertion_composeLeft {O : F × F × ℤ × ℕ → M₁ →ₗ[R] N₁} {φ : F × ℤ → M₂ →ₗ[R] N₂}
    (hO : ∀ f g s v, ∃ K : ℤ, ∀ i < K, O (f, g, i, s) v = 0) (hφ : ∀ f w, ∃ K : ℤ, ∀ i < K, φ (f, i) w = 0)
    (order : ∀ f g i s, n < s → O (f, g, i, s) = 0)
    (lead : ∀ a b, a ≠ b → ∀ i v f g, constMul (X a b) (coeffMat (fieldOp O) i 0 v) f g =
      mulConst (coeffMat (fieldOp O) i 0 v) (X a b) f g)
    (h : IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c₁ M₁) (modeOperators ε₁ ε₃ c₁ N₁)
      (crossing ε₂ e n X) (fieldOp O))
    (h' : IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c₂ M₂) (modeOperators ε₁ ε₃ c₂ N₂)
      (leftEnd ε₂ e s₀ X) (fieldOp φ)) :
    IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ (c₁ + c₂) (M₁ ⊗[R] M₂))
      (modeOperators ε₁ ε₃ (c₁ + c₂) (N₁ ⊗[R] N₂)) (leftEnd ε₂ e s₀ X) (fieldOp (composeLeft e s₀ n O hO φ hφ)) :=
  isInsertion_fieldOp_of_isComposition h h' (actsByCoproduct ε₁ ε₃ c₁ c₂) (actsByCoproduct ε₁ ε₃ c₁ c₂)
    (fun p => smooth_modeJ ε₁ ε₃ c₁ M₁ p.1 p.2) (fun p => smooth_modeJ ε₁ ε₃ c₂ M₂ p.1 p.2)
      (isComposition_composeLeft e s₀ n O hO φ hφ ε₂ order lead)

/-- **A line that ends on the first surface from the right and crosses the second one.** Let `φ` be a line that ends
from the right on the surface with the parameter `c₁`, and let `O` be a line of finite order `n` that crosses the
surface with the parameter `c₂`, with the same constant matrices `X^{ab}` and the same mass `e`. If the leading
coefficient of `O` commutes with the matrices `X^{ab}`, `a ≠ b`, then the row `φ O` of fields between the tensor
products is a line that ends from the right on the surface with the parameter `c₁ + c₂`, with the same data. -/
theorem isInsertion_composeRight {φ : F × ℤ → M₁ →ₗ[R] N₁} {O : F × F × ℤ × ℕ → M₂ →ₗ[R] N₂}
    (hφ : ∀ f v, ∃ K : ℤ, ∀ i < K, φ (f, i) v = 0) (hO : ∀ f g s w, ∃ K : ℤ, ∀ i < K, O (f, g, i, s) w = 0)
    (order : ∀ f g i s, n < s → O (f, g, i, s) = 0)
    (lead : ∀ a b, a ≠ b → ∀ i w f g, constMul (X a b) (coeffMat (fieldOp O) i 0 w) f g =
      mulConst (coeffMat (fieldOp O) i 0 w) (X a b) f g)
    (h : IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c₁ M₁) (modeOperators ε₁ ε₃ c₁ N₁)
      (rightEnd ε₂ e s₀ X) (fieldOp φ))
    (h' : IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c₂ M₂) (modeOperators ε₁ ε₃ c₂ N₂)
      (crossing ε₂ e n X) (fieldOp O)) :
    IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ (c₁ + c₂) (M₁ ⊗[R] M₂))
      (modeOperators ε₁ ε₃ (c₁ + c₂) (N₁ ⊗[R] N₂)) (rightEnd ε₂ e s₀ X) (fieldOp (composeRight e s₀ n φ hφ O hO)) :=
  isInsertion_fieldOp_of_isComposition h h' (actsByCoproduct ε₁ ε₃ c₁ c₂) (actsByCoproduct ε₁ ε₃ c₁ c₂)
    (fun p => smooth_modeJ ε₁ ε₃ c₁ M₁ p.1 p.2) (fun p => smooth_modeJ ε₁ ε₃ c₂ M₂ p.1 p.2)
      (isComposition_composeRight e s₀ n φ hφ O hO ε₂ order lead)

end Lines

/-! ### Lines of the two kinds -/

section Kinds

variable (ε₁ : R) (ε₂ ε₃ : Rˣ) (c₁ c₂ : R) (k : Bool)
  [VertexModule R (MatW1Inf I R ε₁ (ε₃ : R) c₁) M₁] [VertexModule R (MatW1Inf I R ε₁ (ε₃ : R) c₁) N₁]
  [VertexModule R (MatW1Inf I R ε₁ (ε₃ : R) c₂) M₂] [VertexModule R (MatW1Inf I R ε₁ (ε₃ : R) c₂) N₂]

/-- **Degenerate fields `φ⁻` at other values of the parameter.** Let `O` be a line of the kind `k` and of finite order
`n` that crosses the surface with the parameter `c₁`, and let `φ` be a degenerate field of the same kind, a line that
ends from the left, for the parameter `c₂`. Then `O φ` is a degenerate field of the kind `k` for the parameter
`c₁ + c₂`. -/
theorem isInsertion_composeLeft_of_kind {O : I × I × ℤ × ℕ → M₁ →ₗ[R] N₁} {φ : I × ℤ → M₂ →ₗ[R] N₂}
    (hO : ∀ f g s v, ∃ K : ℤ, ∀ i < K, O (f, g, i, s) v = 0) (hφ : ∀ f w, ∃ K : ℤ, ∀ i < K, φ (f, i) w = 0)
    (order : ∀ f g i s, n < s → O (f, g, i, s) = 0)
    (h : IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ (ε₃ : R) c₁ M₁) (modeOperators ε₁ (ε₃ : R) c₁ N₁)
      (crossing (ε₂ : R) (kindMass ε₂ ε₃ k : R) n (kindData k (kindShift ε₁ ε₃ k))) (fieldOp O))
    (h' : IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ (ε₃ : R) c₂ M₂)
      (modeOperators ε₁ (ε₃ : R) c₂ N₂) (leftEnd (ε₂ : R) (kindMass ε₂ ε₃ k : R) s₀ (kindData k (kindShift ε₁ ε₃ k)))
        (fieldOp φ)) :
    IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ (ε₃ : R) (c₁ + c₂) (M₁ ⊗[R] M₂))
      (modeOperators ε₁ (ε₃ : R) (c₁ + c₂) (N₁ ⊗[R] N₂))
        (leftEnd (ε₂ : R) (kindMass ε₂ ε₃ k : R) s₀ (kindData k (kindShift ε₁ ε₃ k)))
          (fieldOp (composeLeft (kindMass ε₂ ε₃ k : R) s₀ n O hO φ hφ)) :=
  isInsertion_composeLeft hO hφ order (fun a b _ i v f g => commute_leading_of_kind ε₁ ε₂ ε₃ c₁ k
    (by simpa using isUnit_natCast_of_pos (R := R) (Nat.succ_pos n)) h _ i v f g) h h'

/-- **Degenerate fields `φ⁺` at other values of the parameter.** Let `φ` be a degenerate field of the kind `k`, a line
that ends from the right, for the parameter `c₁`, and let `O` be a line of the same kind and of finite order `n` that
crosses the surface with the parameter `c₂`. Then `φ O` is a degenerate field of the kind `k` for the parameter
`c₁ + c₂`. -/
theorem isInsertion_composeRight_of_kind {φ : I × ℤ → M₁ →ₗ[R] N₁} {O : I × I × ℤ × ℕ → M₂ →ₗ[R] N₂}
    (hφ : ∀ f v, ∃ K : ℤ, ∀ i < K, φ (f, i) v = 0) (hO : ∀ f g s w, ∃ K : ℤ, ∀ i < K, O (f, g, i, s) w = 0)
    (order : ∀ f g i s, n < s → O (f, g, i, s) = 0)
    (h : IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ (ε₃ : R) c₁ M₁) (modeOperators ε₁ (ε₃ : R) c₁ N₁)
      (rightEnd (ε₂ : R) (kindMass ε₂ ε₃ k : R) s₀ (kindData k (kindShift ε₁ ε₃ k))) (fieldOp φ))
    (h' : IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ (ε₃ : R) c₂ M₂)
      (modeOperators ε₁ (ε₃ : R) c₂ N₂) (crossing (ε₂ : R) (kindMass ε₂ ε₃ k : R) n (kindData k (kindShift ε₁ ε₃ k)))
        (fieldOp O)) :
    IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ (ε₃ : R) (c₁ + c₂) (M₁ ⊗[R] M₂))
      (modeOperators ε₁ (ε₃ : R) (c₁ + c₂) (N₁ ⊗[R] N₂))
        (rightEnd (ε₂ : R) (kindMass ε₂ ε₃ k : R) s₀ (kindData k (kindShift ε₁ ε₃ k)))
          (fieldOp (composeRight (kindMass ε₂ ε₃ k : R) s₀ n φ hφ O hO)) :=
  isInsertion_composeRight hφ hO order (fun a b _ i w f g => commute_leading_of_kind ε₁ ε₂ ε₃ c₂ k
    (by simpa using isUnit_natCast_of_pos (R := R) (Nat.succ_pos n)) h' _ i w f g) h h'

end Kinds

/-! ### Miura operators of finite order -/

section Miura

variable {ε₁ ε₂ ε₃ c c₁ c₂ e : R} {X : I → I → Matrix I I R}

section Coefficients

variable (M : Type*) [AddCommGroup M] [Module R M] [VertexModule R (MatW1Inf I R ε₁ ε₃ c) M]
  (t : ℕ → I → I → MatW1Inf I R ε₁ ε₃ c)

/-- The coefficients of the Miura operator `miuraOp M t`: the mode `(t_s^{fg})₍₋ᵢ₋₁₎` is the coefficient of
`xⁱ (-e∂)^{λ-s}` in the entry `(f, g)`. -/
def miuraCoeff (y : I × I × ℤ × ℕ) : M →ₗ[R] M := VertexModule.act (R := R) (-y.2.2.1 - 1) (t y.2.2.2 y.1 y.2.1)

/-- The Miura operator is the operator with these coefficients. -/
theorem fieldOp_miuraCoeff : fieldOp (miuraCoeff M t) = miuraOp M t := rfl

/-- The powers of `x` in the coefficients of a Miura operator are bounded below on every vector. -/
theorem exists_miuraCoeff_eq_zero (f g : I) (s : ℕ) (v : M) :
    ∃ K : ℤ, ∀ i < K, miuraCoeff M t (f, g, i, s) v = 0 := by
  obtain ⟨N, hN⟩ := VertexModule.truncation (R := R) (t s f g) v
  exact ⟨-N, fun i hi => hN (-i - 1) (by omega)⟩

variable {M t} {lam : R}

/-- The leading coefficient of a Miura operator is the identity matrix, so it commutes with all constant matrices. -/
theorem constMul_miuraCoeff_zero (ht : IsMatrixMiura ε₁ (gen ε₁ ε₃ c 0) (gen ε₁ ε₃ c 1) X e lam t) (Y : Matrix I I R)
    (i : ℤ) (v : M) (f g : I) : constMul Y (coeffMat (fieldOp (miuraCoeff M t)) i 0 v) f g =
      mulConst (coeffMat (fieldOp (miuraCoeff M t)) i 0 v) Y f g := by
  have h (f g : I) : coeffMat (fieldOp (miuraCoeff M t)) i 0 v f g = if f = g then (if i = 0 then v else 0) else 0 := by
    rw [coeffMat, fieldOp_miuraCoeff, miuraOp_zero ht]
    by_cases hfg : f = g <;> by_cases hi : i = 0 <;> simp [hfg, hi]
  simp only [constMul, mulConst, h, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

end Coefficients

/-- **A Miura operator of finite order, applied to a line that ends from the left.** Let `t₀, t₁, …` be a Miura family
with the matrices `X^{ab}`, the mass `e` and the exponent `n ∈ ℕ`, and let its coefficients `t_s`, `s > n`, act by zero
on the module `M₁`. If `φ` is a line that ends from the left on the surface with the parameter `c₂`, with the same
matrices and the same mass, then the composition of the Miura operator with `φ` is such a line for the parameter
`c₁ + c₂`. -/
theorem isInsertion_miuraOp_composeLeft [VertexModule R (MatW1Inf I R ε₁ ε₃ c₁) M₁]
    [VertexModule R (MatW1Inf I R ε₁ ε₃ c₂) M₂] [VertexModule R (MatW1Inf I R ε₁ ε₃ c₂) N₂]
    (hε : (Fintype.card I : R) * ε₁ + ε₂ + ε₃ = 0) {t : ℕ → I → I → MatW1Inf I R ε₁ ε₃ c₁}
    (ht : IsMatrixMiura ε₁ (gen ε₁ ε₃ c₁ 0) (gen ε₁ ε₃ c₁ 1) X e n t)
    (order : ∀ s, n < s → ∀ f g i, VertexModule.act (R := R) i (t s f g) = (0 : Module.End R M₁))
    {φ : I × ℤ → M₂ →ₗ[R] N₂} (hφ : ∀ f w, ∃ K : ℤ, ∀ i < K, φ (f, i) w = 0)
    (h : IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c₂ M₂) (modeOperators ε₁ ε₃ c₂ N₂)
      (leftEnd ε₂ e s₀ X) (fieldOp φ)) :
    IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ (c₁ + c₂) (M₁ ⊗[R] M₂))
      (modeOperators ε₁ ε₃ (c₁ + c₂) (M₁ ⊗[R] N₂)) (leftEnd ε₂ e s₀ X)
        (fieldOp (composeLeft e s₀ n (miuraCoeff M₁ t) (exists_miuraCoeff_eq_zero M₁ t) φ hφ)) :=
  isInsertion_composeLeft (exists_miuraCoeff_eq_zero M₁ t) hφ (fun f g _ s hs => order s hs f g _)
    (fun a b _ => constMul_miuraCoeff_zero ht (X a b)) (isInsertion_miuraOp hε ht) h

/-- **A line that ends from the right, composed with a Miura operator of finite order.** Let `t₀, t₁, …` be a Miura
family with the matrices `X^{ab}`, the mass `e` and the exponent `n ∈ ℕ`, and let its coefficients `t_s`, `s > n`, act
by zero on the module `M₂`. If `φ` is a line that ends from the right on the surface with the parameter `c₁`, with the
same matrices and the same mass, then the composition of `φ` with the Miura operator, which acts on `φ` from the right,
is such a line for the parameter `c₁ + c₂`. -/
theorem isInsertion_miuraOp_composeRight [VertexModule R (MatW1Inf I R ε₁ ε₃ c₁) M₁]
    [VertexModule R (MatW1Inf I R ε₁ ε₃ c₁) N₁] [VertexModule R (MatW1Inf I R ε₁ ε₃ c₂) M₂]
    (hε : (Fintype.card I : R) * ε₁ + ε₂ + ε₃ = 0) {t : ℕ → I → I → MatW1Inf I R ε₁ ε₃ c₂}
    (ht : IsMatrixMiura ε₁ (gen ε₁ ε₃ c₂ 0) (gen ε₁ ε₃ c₂ 1) X e n t)
    (order : ∀ s, n < s → ∀ f g i, VertexModule.act (R := R) i (t s f g) = (0 : Module.End R M₂))
    {φ : I × ℤ → M₁ →ₗ[R] N₁} (hφ : ∀ f v, ∃ K : ℤ, ∀ i < K, φ (f, i) v = 0)
    (h : IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ c₁ M₁) (modeOperators ε₁ ε₃ c₁ N₁)
      (rightEnd ε₂ e s₀ X) (fieldOp φ)) :
    IsInsertion (chargeCoproduct ε₁) (modeOperators (I := I) ε₁ ε₃ (c₁ + c₂) (M₁ ⊗[R] M₂))
      (modeOperators ε₁ ε₃ (c₁ + c₂) (N₁ ⊗[R] M₂)) (rightEnd ε₂ e s₀ X)
        (fieldOp (composeRight e s₀ n φ hφ (miuraCoeff M₂ t) (exists_miuraCoeff_eq_zero M₂ t))) :=
  isInsertion_composeRight hφ (exists_miuraCoeff_eq_zero M₂ t) (fun f g _ s hs => order s hs f g _)
    (fun a b _ => constMul_miuraCoeff_zero ht (X a b)) h (isInsertion_miuraOp hε ht)

/-- **Miura operators of finite order.** Take a module of the copies of the affine vertex algebra of `𝔤𝔩(I)`, and
consider it as a module of `W_{1+∞}` with matrix coefficients through the truncation to `L` factors. Then the exponent
`ε₁c` of the Miura operator of the first kind is `L`, and its coefficients `t_s`, `s > L`, act by zero. -/
theorem act_miuraSeq_eq_zero {L : ℕ} {α : R} (hε₁ : IsUnit ε₁) (hα : ε₁ * α = ε₃) (hc : ε₁ * c = L) (M : Type*)
    [AddCommGroup M] [Module R M] [VertexModule R (AffineCopies I α) M] {s : ℕ} (hs : L < s) (f g : I) (i : ℤ) :
    letI : VertexModule R (MatW1Inf I R ε₁ ε₃ c) M := VertexModule.comap (truncation hε₁ hα hc)
    VertexModule.act (R := R) i (miuraSeq ε₁ (gen ε₁ ε₃ c) s f g) = (0 : Module.End R M) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hs)
  change VertexModule.act (R := R) (V := AffineCopies I α) i (truncation hε₁ hα hc (ε₁ • gen ε₁ ε₃ c s f g)) = 0
  rw [map_smul, truncation_gen, miura_eq_zero α hs, smul_zero, smul_zero, map_zero]

end Miura

end MatW1Inf

end RectangularW
