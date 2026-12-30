module

public import W1Infinity.BRST.MatterStress

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Two commuting families of currents at irrational level

Let `X` be currents of `𝔤𝔩(I)` at an irrational level `Ψ`, with a graded action on a vertex superalgebra
(`GeneralLinear.Graded`). The Sugawara operator is `L = C/(2Ψ)`, where `C` is the mode `₍₁₎` of the normal ordered
Casimir vector `∑ (-1)^{|b|} X_ab X_ba` (`casimirMode`, `casimirMode_eq`). By `GeneralLinear.no_negative'` the
operator `C` has no eigenvalues `c - mΨ` with integers `c` and `m ≥ 1`. This file proves the same statement for two
families of currents `X₁`, `X₂` of `𝔤𝔩(I₁)` and `𝔤𝔩(I₂)` that commute with each other, for the operator

    C₁ + C₂ + a₁ tr₁ + a₂ tr₂      (`twoCasimir`),

where `tr₁`, `tr₂` are the zero modes of the traces `∑ X₁_bb`, `∑ X₂_ii` (`traceMode`), and `a₁`, `a₂` are integers.

* `twoCasimir_eq_zero`: **there are no eigenvectors with the eigenvalues `c - mΨ`**, `m ≥ 1`. It is assumed that both
  actions are graded with the same weight spaces.

*Proof.* The positive modes `X₍ₙ₎` of both families lower the eigenvalue by `2nΨ` (`twoCasimir_prod`). They also lower
the conformal weight. So by induction one can assume that they annihilate the eigenvector `v`. Consider the vectors with
the properties of `v` in one of the finite dimensional subspaces of the grading. They form a space that is stable under
the zero modes of both families. It contains a highest vector `x` for `𝔤𝔩(I₁)`. The operators `C₁` and `tr₁` act on `x`
as integers, and they commute with the currents `X₂`. So the space contains also a highest vector `y` for `𝔤𝔩(I₂)` on
which `C₁`, `tr₁`, `C₂` and `tr₂` act as integers. Then `mΨ` is an integer, which is not true.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open VertexAlgebraTools VertexSuperAlgebra LinearOPE
open GeneralLinear (gl glForm glInverse two_mul_ne Graded matrixUnitZeroMode wtSpace mem_wtSpace exists_highest
  casimir_int diagWt)

/-! ### The Casimir vector -/

section Vector

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] {p : I → Parity}

/-- A homomorphism maps the Casimir vector of a family of vectors to the Casimir vector of the images. -/
theorem map_casimirVector {W W' : Type*} [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W] [AddCommGroup W']
    [Module K W'] [VertexSuperAlgebra K W'] (f : VertexAlgHom K W W') (X : I × I → W) :
    f (casimirVector K p X) = casimirVector K p fun x => f (X x) := by
  simp only [casimirVector, map_sum, map_smul, VertexAlgHom.map_prod]

/-- The Casimir vector of currents is even. -/
theorem casimirVector_even [DecidableEq I] {A : Type*} [AddCommGroup A] [Module K A] [VertexSuperAlgebra K A]
    {κ : InvariantForm (gl K p)} (X : AffineCurrents κ A) :
    proj (𝕜 := K) Parity.even (casimirVector K p X.X) = casimirVector K p X.X := by
  simp only [casimirVector, map_sum, map_smul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => congrArg _ ?_
  have h := isHomog_prod (𝕜 := K) (-1) (X.par (a, b)) (X.par (b, a))
  rwa [show (gl K p).par (a, b) + (gl K p).par (b, a) = Parity.even from by
    change p a + p b + (p b + p a) = Parity.even
    rw [Parity.add_comm (p b), Parity.add_self]] at h

end Vector

/-! ### One family of currents -/

section One

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {p : I → Parity} {A : Type*}
  [AddCommGroup A] [Module K A] [VertexSuperAlgebra K A] {κ : InvariantForm (gl K p)} (X : AffineCurrents κ A)

/-- **The mode `₍₁₎` of the normal ordered Casimir vector** `∑ (-1)^{|b|} X_ab X_ba`. -/
def casimirMode : Module.End K A := prod (𝕜 := K) 1 (casimirVector K p X.X)

/-- **The zero mode of the trace** `∑ X_ii`. -/
def traceMode : Module.End K A := ∑ i, prod (𝕜 := K) 0 (X.X (i, i))

/-- The value of the zero mode of the trace. -/
theorem traceMode_apply (v : A) : traceMode X v = ∑ i, prod (𝕜 := K) 0 (X.X (i, i)) v := LinearMap.sum_apply _ _ _

/-- The zero mode of the trace commutes with the modes of the currents. -/
theorem traceMode_prod (a : I × I) (n : ℤ) (v : A) :
    traceMode X (prod (𝕜 := K) n (X.X a) v) = prod (𝕜 := K) n (X.X a) (traceMode X v) := by
  have h : ∀ i, prod (𝕜 := K) 0 (X.X (i, i)) (prod (𝕜 := K) n (X.X a) v) =
      prod (𝕜 := K) n (X.X a) (prod (𝕜 := K) 0 (X.X (i, i)) v) + (diagWt i a : K) • prod (𝕜 := K) n (X.X a) v :=
    fun i => by
      have hp : proj (𝕜 := K) Parity.even (X.X (i, i)) = X.X (i, i) := by
        have h := X.par (i, i)
        rwa [show (gl K p).par (i, i) = Parity.even from Parity.add_self _] at h
      have h := VertexAlgebraTools.comm_two hp (X.par a) (X.high (i, i) a) 0 n v
      rw [Parity.koszulSign_even_left, one_smul, Int.cast_zero, zero_smul, add_zero, zero_add, X.diag, map_smul,
        LinearMap.smul_apply] at h
      exact h
  have h1 : ∑ i, diagWt i a = 0 := by simp [diagWt, Finset.sum_sub_distrib]
  simp only [traceMode_apply, h, Finset.sum_add_distrib, ← Finset.sum_smul, map_sum]
  rw [← Int.cast_sum, h1, Int.cast_zero, zero_smul, add_zero]

/-- The zero mode of the trace commutes with the modes of a homogeneous vector that commutes with the currents. -/
theorem traceMode_commute {r : Parity} {w : A} (hw : proj (𝕜 := K) r w = w)
    (h : ∀ a (n : ℕ), prod (𝕜 := K) (n : ℤ) w (X.X a) = 0) (m : ℤ) (v : A) :
    traceMode X (prod (𝕜 := K) m w v) = prod (𝕜 := K) m w (traceMode X v) := by
  simp only [traceMode_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : proj (𝕜 := K) Parity.even (X.X (i, i)) = X.X (i, i) := by
    have h := X.par (i, i)
    rwa [show (gl K p).par (i, i) = Parity.even from Parity.add_self _] at h
  have h1 := super_modes_comm hw hp (h (i, i)) m 0 v
  rw [Parity.koszulSign_even_right, one_smul] at h1
  exact h1.symm

/-- On a vector of the weight `l` the zero mode of the trace is the sum of the weights. -/
theorem traceMode_of_weight {l : I → ℤ} {x : A} (hx : x ∈ wtSpace X l) : traceMode X x = ((∑ i, l i : ℤ) : K) • x := by
  rw [traceMode_apply, Int.cast_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => (mem_wtSpace X).mp hx i

/-- The operator `C` is `2k` times the Sugawara operator for the level `k`, for every number `k ≠ 0`. The currents do
not have to have the level `k`. -/
theorem casimirMode_eq {k : K} (hk : k ≠ 0) : casimirMode X = (2 * k) • X.L (levelInverse p hk) := by
  have : CharZero K := algebraRat.charZero K
  refine Eq.trans ?_ (congrArg (fun u => (2 * k) • prod (𝕜 := K) 1 u) (Ω_levelInverse hk X).symm)
  rw [map_smul, smul_smul, mul_inv_cancel₀ (mul_ne_zero two_ne_zero hk), one_smul]
  rfl

/-- The modes `X₍ₙ₎` of the currents change the eigenvalue of `C` by `-2nk`, if the currents have the level `k ≠ 0`. -/
theorem casimirMode_prod {k : K} (hk : k ≠ 0) (hs : IsSugawaraForm κ (glForm K p (2 * k) 0)) (a : I × I) (n : ℤ) (v : A)
    :
    casimirMode X (prod (𝕜 := K) n (X.X a) v) =
      prod (𝕜 := K) n (X.X a) (casimirMode X v) - (2 * n * k) • prod (𝕜 := K) n (X.X a) v := by
  rw [casimirMode_eq X hk, LinearMap.smul_apply, LinearMap.smul_apply, X.L_X _ hs, map_smul]
  module

/-- The operator `C` commutes with the modes of a homogeneous vector that commutes with the currents. -/
theorem casimirMode_commute {r : Parity} {w : A} (hw : proj (𝕜 := K) r w = w)
    (h : ∀ a (n : ℕ), prod (𝕜 := K) (n : ℤ) w (X.X a) = 0) (m : ℤ) (v : A) :
    casimirMode X (prod (𝕜 := K) m w v) = prod (𝕜 := K) m w (casimirMode X v) := by
  rw [casimirMode_eq X one_ne_zero, LinearMap.smul_apply, LinearMap.smul_apply, X.L_commute _ hw h, map_smul]

/-- On a vector that is annihilated by the positive modes of the currents the operator `C` is the Casimir operator of
the zero modes. -/
theorem casimirMode_of_singular {x : A} (hx : ∀ a (n : ℕ), prod (𝕜 := K) ((n : ℤ) + 1) (X.X a) x = 0) :
    casimirMode X x = ∑ i, ∑ j, sgn K (p j) • matrixUnitZeroMode X (i, j) (matrixUnitZeroMode X (j, i) x) := by
  have : CharZero K := algebraRat.charZero K
  rw [casimirMode_eq X one_ne_zero, LinearMap.smul_apply, GeneralLinear.L_primary X _ hx]
  refine (congrArg _ (GlRep.sum_strForm (p := p) (2 * 1)⁻¹ fun a b => matrixUnitZeroMode X a
    (matrixUnitZeroMode X b x))).trans ?_
  rw [smul_smul, mul_inv_cancel₀ (mul_ne_zero two_ne_zero one_ne_zero), one_smul]

end One

/-! ### Two families of currents -/

section Two

variable {K : Type*} [Field K] [Algebra ℚ K] {I₁ I₂ : Type*} [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
  {p₁ : I₁ → Parity} {p₂ : I₂ → Parity} {A : Type*} [AddCommGroup A] [Module K A] [VertexSuperAlgebra K A]
  {κ₁ : InvariantForm (gl K p₁)} {κ₂ : InvariantForm (gl K p₂)} (X₁ : AffineCurrents κ₁ A) (X₂ : AffineCurrents κ₂ A)

/-- **The operator `C₁ + C₂ + a₁ tr₁ + a₂ tr₂`** for two families of currents. -/
def twoCasimir (a₁ a₂ : ℤ) : Module.End K A :=
  casimirMode X₁ + casimirMode X₂ + ((a₁ : K) • traceMode X₁ + (a₂ : K) • traceMode X₂)

/-- The value of this operator. -/
theorem twoCasimir_apply (a₁ a₂ : ℤ) (v : A) : twoCasimir X₁ X₂ a₁ a₂ v =
    casimirMode X₁ v + casimirMode X₂ v + ((a₁ : K) • traceMode X₁ v + (a₂ : K) • traceMode X₂ v) := rfl

/-- The two families can be exchanged. -/
theorem twoCasimir_symm (a₁ a₂ : ℤ) : twoCasimir X₁ X₂ a₁ a₂ = twoCasimir X₂ X₁ a₂ a₁ := by
  rw [twoCasimir, twoCasimir, add_comm (casimirMode X₁), add_comm ((a₁ : K) • traceMode X₁)]

variable {X₁ X₂} {Ψ : K} {a₁ a₂ : ℤ}

/-- The modes `X₍ₙ₎` of the first family of currents change the eigenvalue of the operator by `-2nΨ`, if this family has
the level `Ψ ≠ 0`. By symmetry the same is true for the second family (`twoCasimir_symm`). -/
theorem twoCasimir_prod (h0 : Ψ ≠ 0) (hs₁ : IsSugawaraForm κ₁ (glForm K p₁ (2 * Ψ) 0))
    (hc : ∀ a b (n : ℕ), prod (𝕜 := K) (n : ℤ) (X₁.X a) (X₂.X b) = 0) (a : I₁ × I₁) (n : ℤ) (v : A) :
    twoCasimir X₁ X₂ a₁ a₂ (prod (𝕜 := K) n (X₁.X a) v) = prod (𝕜 := K) n (X₁.X a) (twoCasimir X₁ X₂ a₁ a₂ v) -
      (2 * n * Ψ) • prod (𝕜 := K) n (X₁.X a) v := by
  rw [twoCasimir_apply, twoCasimir_apply, casimirMode_prod X₁ h0 hs₁, casimirMode_commute X₂ (X₁.par a) (hc a),
    traceMode_prod, traceMode_commute X₂ (X₁.par a) (hc a)]
  simp only [map_add, map_smul]
  abel

/-- The space of the eigenvectors that are annihilated by the positive modes of the first family is stable under the
zero modes of the first family. -/
private theorem two_stable (h0 : Ψ ≠ 0) (hs₁ : IsSugawaraForm κ₁ (glForm K p₁ (2 * Ψ) 0))
    (hc : ∀ a b (n : ℕ), prod (𝕜 := K) (n : ℤ) (X₁.X a) (X₂.X b) = 0) {c : K} {x : A} (a : I₁ × I₁)
    (h₁ : ∀ b (n : ℕ), prod (𝕜 := K) ((n : ℤ) + 1) (X₁.X b) x = 0)
    (h₂ : ∀ b (n : ℕ), prod (𝕜 := K) ((n : ℤ) + 1) (X₂.X b) x = 0) (h : twoCasimir X₁ X₂ a₁ a₂ x = c • x) :
    (∀ b (n : ℕ), prod (𝕜 := K) ((n : ℤ) + 1) (X₁.X b) (prod (𝕜 := K) 0 (X₁.X a) x) = 0) ∧
      (∀ b (n : ℕ), prod (𝕜 := K) ((n : ℤ) + 1) (X₂.X b) (prod (𝕜 := K) 0 (X₁.X a) x) = 0) ∧
        twoCasimir X₁ X₂ a₁ a₂ (prod (𝕜 := K) 0 (X₁.X a) x) = c • prod (𝕜 := K) 0 (X₁.X a) x := by
  refine ⟨fun b n => ?_, fun b n => ?_, ?_⟩
  · exact zero_singular a h₁ b n
  · have h3 := super_modes_comm (X₁.par a) (X₂.par b) (hc a b) 0 ((n : ℤ) + 1) x
    rw [h₂, map_zero] at h3
    have h4 := congrArg (Parity.koszulSign K ((gl K p₁).par a) ((gl K p₂).par b) • ·) h3
    simpa only [smul_smul, Parity.koszulSign_mul_self, one_smul, smul_zero] using h4.symm
  · rw [twoCasimir_prod h0 hs₁ hc, h, map_smul, Int.cast_zero, mul_zero, zero_mul, zero_smul, sub_zero]

/-- There is an injective function on the indices with integral values. -/
private theorem exists_height (I : Type*) [Finite I] : ∃ ht : I → ℤ, Function.Injective ht :=
  let ⟨f, hf⟩ := Countable.exists_injective_nat I
  ⟨fun i => f i, Nat.cast_injective.comp hf⟩

variable (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ) (hs₁ : IsSugawaraForm κ₁ (glForm K p₁ (2 * Ψ) 0))
  (hs₂ : IsSugawaraForm κ₂ (glForm K p₂ (2 * Ψ) 0))
  (hc : ∀ a b (n : ℕ), prod (𝕜 := K) (n : ℤ) (X₁.X a) (X₂.X b) = 0) (G₁ : Graded X₁) (G₂ : Graded X₂)
  (hG : G₁.gr = G₂.gr)
include hΨ hs₁ hs₂ hc G₁ G₂ hG

/-- The case of a vector that is annihilated by all positive modes. -/
private theorem two_singular {c₀ m : ℤ} (hm : m ≠ 0) {v : A}
    (h₁ : ∀ b (n : ℕ), prod (𝕜 := K) ((n : ℤ) + 1) (X₁.X b) v = 0)
    (h₂ : ∀ b (n : ℕ), prod (𝕜 := K) ((n : ℤ) + 1) (X₂.X b) v = 0)
    (h : twoCasimir X₁ X₂ a₁ a₂ v = ((c₀ : K) - m * Ψ) • v) : v = 0 := by
  have : CharZero K := algebraRat.charZero K
  have h0 : Ψ ≠ 0 := fun h => hΨ 0 (by rw [map_zero, h])
  have hc' : ∀ b a (n : ℕ), prod (𝕜 := K) (n : ℤ) (X₂.X b) (X₁.X a) = 0 := fun b a =>
    super_prod_nonneg_symm (X₁.par a) (X₂.par b) (hc a b)
  -- the finite dimensional subspaces that are stable under the zero modes of both families
  have hF : ∀ w, G₁.F w = G₂.F w := fun w => by simp only [Graded.F, hG]
  have hfin : ∀ w, FiniteDimensional K (G₁.F w) := (G₁.integrable (glInverse K p₁ (two_mul_ne hΨ))).fin
  have hz₁ : ∀ a w, ∀ x ∈ G₁.F w, prod (𝕜 := K) 0 (X₁.X a) x ∈ G₁.F w :=
    (G₁.integrable (glInverse K p₁ (two_mul_ne hΨ))).zero
  have hz₂ : ∀ a w, ∀ x ∈ G₁.F w, prod (𝕜 := K) 0 (X₂.X a) x ∈ G₁.F w := fun a w x hx => by
    rw [hF] at hx ⊢
    exact (G₂.integrable (glInverse K p₂ (two_mul_ne hΨ))).zero a w x hx
  by_contra hv0
  obtain ⟨w, hw⟩ := (Submodule.mem_iSup_of_directed _
    (G₁.integrable (glInverse K p₁ (two_mul_ne hΨ))).mono.directed_le).mp
      ((G₁.integrable (glInverse K p₁ (two_mul_ne hΨ))).exh ▸ Submodule.mem_top : v ∈ _)
  have := hfin w
  set c : K := (c₀ : K) - m * Ψ with hcdef
  -- the space of the vectors with the properties of `v`
  let P : Submodule K A :=
    { carrier := {x | x ∈ G₁.F w ∧ (∀ b (n : ℕ), prod (𝕜 := K) ((n : ℤ) + 1) (X₁.X b) x = 0) ∧
        (∀ b (n : ℕ), prod (𝕜 := K) ((n : ℤ) + 1) (X₂.X b) x = 0) ∧ twoCasimir X₁ X₂ a₁ a₂ x = c • x}
      add_mem' := fun hx hy => ⟨add_mem hx.1 hy.1, fun b n => by rw [map_add, hx.2.1, hy.2.1, add_zero],
        fun b n => by rw [map_add, hx.2.2.1, hy.2.2.1, add_zero], by rw [map_add, hx.2.2.2, hy.2.2.2, smul_add]⟩
      zero_mem' := ⟨zero_mem _, fun b n => map_zero _, fun b n => map_zero _, by rw [map_zero, smul_zero]⟩
      smul_mem' := fun r x hx => ⟨Submodule.smul_mem _ r hx.1, fun b n => by rw [map_smul, hx.2.1, smul_zero],
        fun b n => by rw [map_smul, hx.2.2.1, smul_zero], by rw [map_smul, hx.2.2.2, smul_comm]⟩ }
  have hP₁ : ∀ a, ∀ x ∈ P, matrixUnitZeroMode X₁ a x ∈ P := fun a x hx =>
    ⟨hz₁ a w x hx.1, two_stable h0 hs₁ hc a hx.2.1 hx.2.2.1 hx.2.2.2⟩
  have hP₂ : ∀ a, ∀ x ∈ P, matrixUnitZeroMode X₂ a x ∈ P := fun a x hx => by
    obtain ⟨h3, h4, h5⟩ := two_stable h0 hs₂ hc' a hx.2.2.1 hx.2.1 ((twoCasimir_symm X₂ X₁ a₂ a₁ ▸ hx.2.2.2 :
      twoCasimir X₂ X₁ a₂ a₁ x = c • x))
    exact ⟨hz₂ a w x hx.1, h4, h3, twoCasimir_symm X₂ X₁ a₂ a₁ ▸ h5⟩
  have : FiniteDimensional K P := Submodule.finiteDimensional_of_le fun x hx => hx.1
  have hP0 : P ≠ ⊥ := P.ne_bot_iff.mpr ⟨v, ⟨hw, h₁, h₂, h⟩, hv0⟩
  -- a highest vector for the first family
  obtain ⟨ht₁, hinj₁⟩ := exists_height I₁
  obtain ⟨x, hx, hx0, ⟨l₁, hl₁⟩, hhw₁⟩ := exists_highest X₁ G₁.wt hP0 hP₁ ht₁
  obtain ⟨c₁, hc₁⟩ := casimir_int X₁ hinj₁ hl₁ hhw₁
  -- the vectors on which the operators `C₁` and `tr₁` have the same values as on `x`
  let P' : Submodule K A := P ⊓ (LinearMap.ker (casimirMode X₁ - (c₁ : K) • LinearMap.id) ⊓
    LinearMap.ker (traceMode X₁ - ((∑ i, l₁ i : ℤ) : K) • LinearMap.id))
  have hP'mem : ∀ y, y ∈ P' ↔ y ∈ P ∧ casimirMode X₁ y = (c₁ : K) • y ∧
      traceMode X₁ y = ((∑ i, l₁ i : ℤ) : K) • y := fun y => by
    simp only [P', Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero]
  have : FiniteDimensional K P' := Submodule.finiteDimensional_of_le inf_le_left
  have hP'0 : P' ≠ ⊥ := P'.ne_bot_iff.mpr ⟨x, (hP'mem x).mpr ⟨hx, (casimirMode_of_singular X₁ hx.2.1).trans hc₁,
    traceMode_of_weight X₁ hl₁⟩, hx0⟩
  obtain ⟨ht₂, hinj₂⟩ := exists_height I₂
  obtain ⟨y, hy, hy0, ⟨l₂, hl₂⟩, hhw₂⟩ := exists_highest X₂ G₂.wt hP'0 (fun a y hy => by
    obtain ⟨h3, h4, h5⟩ := (hP'mem y).mp hy
    refine (hP'mem _).mpr ⟨hP₂ a y h3, ?_, ?_⟩
    · exact (casimirMode_commute X₁ (X₂.par a) (hc' a) 0 y).trans ((congrArg _ h4).trans (map_smul _ _ _))
    · exact (traceMode_commute X₁ (X₂.par a) (hc' a) 0 y).trans ((congrArg _ h5).trans (map_smul _ _ _))) ht₂
  obtain ⟨c₂, hc₂⟩ := casimir_int X₂ hinj₂ hl₂ hhw₂
  obtain ⟨h3, h4, h5⟩ := (hP'mem y).mp hy
  -- on the vector `y` all operators are integers
  have h6 : c = ((c₁ + c₂ + (a₁ * ∑ i, l₁ i + a₂ * ∑ i, l₂ i) : ℤ) : K) := by
    have h7 := h3.2.2.2
    rw [twoCasimir_apply, h4, h5, casimirMode_of_singular X₂ h3.2.2.1, hc₂, traceMode_of_weight X₂ hl₂] at h7
    refine sub_eq_zero.mp ((smul_eq_zero.mp ?_).resolve_right hy0)
    rw [sub_smul, ← h7]
    push_cast
    module
  refine hΨ (((c₀ - (c₁ + c₂ + (a₁ * ∑ i, l₁ i + a₂ * ∑ i, l₂ i)) : ℤ) : ℚ) / m) ?_
  rw [map_div₀, map_intCast, map_intCast, div_eq_iff (Int.cast_ne_zero.mpr hm), Int.cast_sub, ← h6, hcdef]
  ring

/-- **No eigenvalues `c₀ - mΨ` with `m ≥ 1`.** Let `X₁`, `X₂` be two families of currents of the irrational level `Ψ` in
a vertex superalgebra. Suppose that they commute with each other, and that both actions are graded with the same weight
spaces. Then the operator `C₁ + C₂ + a₁ tr₁ + a₂ tr₂` with integers `a₁`, `a₂` has no eigenvalue `c₀ - mΨ` with integers
`c₀` and `m ≥ 1`. -/
theorem twoCasimir_eq_zero {c₀ : ℤ} {m : ℕ} (hm : 1 ≤ m) {v : A}
    (h : twoCasimir X₁ X₂ a₁ a₂ v = ((c₀ : K) - m * Ψ) • v) : v = 0 := by
  have h0 : Ψ ≠ 0 := fun h => hΨ 0 (by rw [map_zero, h])
  have hc' : ∀ b a (n : ℕ), prod (𝕜 := K) (n : ℤ) (X₂.X b) (X₁.X a) = 0 := fun b a =>
    super_prod_nonneg_symm (X₁.par a) (X₂.par b) (hc a b)
  have hF : ∀ w, G₁.F w = G₂.F w := fun w => by simp only [Graded.F, hG]
  have H₁ : ∀ b (n : ℕ), ∀ x ∈ G₁.F 0, prod (𝕜 := K) ((n : ℤ) + 1) (X₁.X b) x = 0 :=
    (G₁.integrable (glInverse K p₁ (two_mul_ne hΨ))).pos_zero
  have H₁' : ∀ b (n w : ℕ), ∀ x ∈ G₁.F (w + 1), prod (𝕜 := K) ((n : ℤ) + 1) (X₁.X b) x ∈ G₁.F w :=
    (G₁.integrable (glInverse K p₁ (two_mul_ne hΨ))).pos
  have H₂ : ∀ b (n : ℕ), ∀ x ∈ G₂.F 0, prod (𝕜 := K) ((n : ℤ) + 1) (X₂.X b) x = 0 :=
    (G₂.integrable (glInverse K p₂ (two_mul_ne hΨ))).pos_zero
  have H₂' : ∀ b (n w : ℕ), ∀ x ∈ G₂.F (w + 1), prod (𝕜 := K) ((n : ℤ) + 1) (X₂.X b) x ∈ G₂.F w :=
    (G₂.integrable (glInverse K p₂ (two_mul_ne hΨ))).pos
  have hS : ∀ m : ℕ, 1 ≤ m → ∀ v, (∀ b (n : ℕ), prod (𝕜 := K) ((n : ℤ) + 1) (X₁.X b) v = 0) →
      (∀ b (n : ℕ), prod (𝕜 := K) ((n : ℤ) + 1) (X₂.X b) v = 0) →
        twoCasimir X₁ X₂ a₁ a₂ v = ((c₀ : K) - m * Ψ) • v → v = 0 := fun m hm v h1 h2 h3 =>
    two_singular (c₀ := c₀) (m := m) hΨ hs₁ hs₂ hc G₁ G₂ hG (by omega) h1 h2 (by rw [h3, Int.cast_natCast])
  -- induction along the sequence of subspaces
  have hall : ∀ w m : ℕ, 1 ≤ m → ∀ v ∈ G₁.F w, twoCasimir X₁ X₂ a₁ a₂ v = ((c₀ : K) - m * Ψ) • v → v = 0 := by
    intro w
    induction w with
    | zero =>
      exact fun m hm v hv h => hS m hm v (fun b n => H₁ b n v hv) (fun b n => H₂ b n v (hF 0 ▸ hv)) h
    | succ w ih =>
      intro m hm v hv h
      -- the positive modes lower the eigenvalue
      have key : ∀ (n : ℕ) (u : A), u ∈ G₁.F w → twoCasimir X₁ X₂ a₁ a₂ u = ((c₀ : K) - m * Ψ) • u -
          (2 * (((n : ℤ) + 1 : ℤ) : K) * Ψ) • u → u = 0 := fun n u hu h1 =>
        ih (m + 2 * (n + 1)) (by omega) u hu (by rw [h1]; push_cast; module)
      refine hS m hm v (fun b n => key n _ (H₁' b n w v hv) ?_)
        (fun b n => key n _ (by rw [hF]; exact H₂' b n w v (hF (w + 1) ▸ hv)) ?_) h
      · rw [twoCasimir_prod h0 hs₁ hc, h, map_smul]
      · rw [twoCasimir_symm, twoCasimir_prod h0 hs₂ hc', twoCasimir_symm, h, map_smul]
  obtain ⟨w, hw⟩ := (Submodule.mem_iSup_of_directed _
    (G₁.integrable (glInverse K p₁ (two_mul_ne hΨ))).mono.directed_le).mp
      ((G₁.integrable (glInverse K p₁ (two_mul_ne hΨ))).exh ▸ Submodule.mem_top : v ∈ _)
  exact hall w m hm v hw h

end Two

end W1Infinity.BRST
