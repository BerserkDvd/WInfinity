module

public import VertexAlgebraTools.AffineAlgebras.Sugawara
public import VertexAlgebraTools.OperatorProducts.AffineGlAndPairsBasis

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Lie superalgebra `𝔤𝔩(M|L)`, its Killing form and its invariant forms

Let `ι` be a finite set of indices with parities `p`, with `M` even and `L` odd ones, and let `d = M - L` be the
superdimension (`sdim 𝕜 p`).

* `gl`: the Lie superalgebra `𝔤𝔩(M|L)` with the basis of the matrix units `E_ij`. The structure constants are the
  coordinates of the bracket `glBracket p` in the operator products `glOPE p α β` of the currents (`glBracket_apply`),
  so the Jacobi identity is that of `glOPE_isLie`.
* `killing_eq`: the Killing form is `2d str(xy) - 2 str(x) str(y)`.
* `glForm α β`: the invariant form `α str(xy) + β str(x) str(y)`.
* `glCurrents`: a family of vectors with the operator products `glOPE p α β`, as currents of `gl` with the form
  `glForm α β`.
* `glForm_add_glForm_neg`: the forms `(Ψ - d) str(xy) + str(x) str(y)` and `(-Ψ - d) str(xy) + str(x) str(y)` add up to
  the negative of the Killing form. So currents of the levels `Ψ` and `-Ψ`, together with the ghosts, have the total
  level zero.
* `glInverse`: the inverse of the form `2Ψ str(xy)`, if `2Ψ` is a unit. With this inverse the Sugawara operator of
  currents of the level `Ψ` is `1/(2Ψ) ∑ (-1)^{|j|} E_ij E_ji` (`isSugawaraForm_glForm`, `GlRep.sum_strForm`).

The Killing form is calculated with the structure constants `matrixUnitMul` of the product of matrix units,
`E_a E_b = ∑_c matrixUnitMul a b c E_c`.

*Sources.* The convention for the level is that of D. Gaiotto and M. Rapčák, arXiv:1703.00982, (A.57) and (A.65). The
form of the critical level, which is minus one half of the Killing form, is in A. I. Molev and E. E. Mukhin,
arXiv:1502.03511, (1.1).
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.GeneralLinear

open LinearOPE
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (𝕜 : Type*) [CommRing 𝕜] (p : ι → Parity)

/-! ### Products of matrix units -/

/-- The parity of the matrix unit `E_ij`. -/
def matrixUnitParity (a : ι × ι) : Parity := p a.1 + p a.2

/-- The structure constants of the product of matrix units: `E_a E_b = ∑_c matrixUnitMul a b c E_c`. -/
def matrixUnitMul (a b c : ι × ι) : 𝕜 := if a.2 = b.1 ∧ a.1 = c.1 ∧ b.2 = c.2 then 1 else 0

variable {𝕜 p}

/-- The product of the matrix units `E_a` and `E_b` as a sum over the basis. -/
private theorem sum_m {M : Type*} [AddCommGroup M] [Module 𝕜 M] (a b : ι × ι) (y : ι × ι → M) :
    ∑ l, matrixUnitMul 𝕜 a b l • y l = if a.2 = b.1 then y (a.1, b.2) else 0 := by
  rw [Finset.sum_eq_single (a.1, b.2)]
  · unfold matrixUnitMul; by_cases h1 : a.2 = b.1 <;> simp [h1]
  · intro x _ hx
    have : matrixUnitMul 𝕜 a b x = 0 := by
      unfold matrixUnitMul; rw [ite_eq_right]; rintro ⟨-, h1, h2⟩; exact hx (Prod.ext h1.symm h2.symm)
    rw [this, zero_smul]
  · exact fun h => absurd (Finset.mem_univ _) h

omit [Fintype ι] in
private theorem m_mul_congr {a b c : ι × ι} {x y : 𝕜} (h : matrixUnitParity p c = matrixUnitParity p a +
    matrixUnitParity p b → x = y) :
    matrixUnitMul 𝕜 a b c * x = matrixUnitMul 𝕜 a b c * y := by
  unfold matrixUnitMul
  split_ifs with h'
  · obtain ⟨h1, h2, h3⟩ := h'
    rw [h (by unfold matrixUnitParity; rw [← h2, ← h3, h1, parity_cancel])]
  · rw [zero_mul, zero_mul]

/-- The structure constants of the product of three matrix units. -/
private def t (a b c d : ι × ι) : 𝕜 := if a.2 = b.1 ∧ b.2 = c.1 ∧ a.1 = d.1 ∧ c.2 = d.2 then 1 else 0

private theorem m_m_left (a b c d : ι × ι) : ∑ x, matrixUnitMul 𝕜 a b x * matrixUnitMul 𝕜 x c d = t a b c d := by
  refine (sum_m (𝕜 := 𝕜) a b fun x => matrixUnitMul 𝕜 x c d).trans ?_
  unfold matrixUnitMul t
  by_cases h1 : a.2 = b.1 <;> simp [h1]

private theorem m_m_right (a b c d : ι × ι) : ∑ x, matrixUnitMul 𝕜 b c x * matrixUnitMul 𝕜 a x d = t a b c d := by
  refine (sum_m (𝕜 := 𝕜) b c fun x => matrixUnitMul 𝕜 a x d).trans ?_
  unfold matrixUnitMul t
  by_cases h1 : b.2 = c.1 <;> by_cases h2 : a.2 = b.1 <;> simp [h1, h2]

/-! ### The Lie superalgebra -/

variable (𝕜 p)

omit [Fintype ι] in
/-- The coordinates of the bracket of two matrix units. -/
theorem glBracket_apply (a b c : ι × ι) :
    glBracket (R := 𝕜) p a b c = matrixUnitMul 𝕜 a b c - glSign 𝕜 p a b * matrixUnitMul 𝕜 b a c := by
  have h : ∀ a b : ι × ι, (if a.2 = b.1 then Finsupp.single (a.1, b.2) (1 : 𝕜) else 0) c = matrixUnitMul 𝕜 a b c :=
    fun a b => by
    unfold matrixUnitMul
    by_cases h1 : a.2 = b.1
    · rw [ite_eq_left h1, Finsupp.single_apply]
      simp only [h1, true_and, Prod.ext_iff]
    · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 h2.1, Finsupp.zero_apply]
  rw [glBracket, Finsupp.sub_apply, Finsupp.smul_apply, h, h, smul_eq_mul]
  rfl

/-- **The Lie superalgebra `𝔤𝔩(M|L)`** with the basis of the matrix units:
`[E_ij, E_kl] = δ_jk E_il - (-1)^{|E_ij||E_kl|} δ_li E_kj`. -/
def gl : SuperLie (ι × ι) 𝕜 where
  par := matrixUnitParity p
  f a b c := matrixUnitMul 𝕜 a b c - glSign 𝕜 p a b * matrixUnitMul 𝕜 b a c
  hom a b c h := (glOPE p (0 : 𝕜) 0).lin_par a b c (Finsupp.mem_support_iff.mpr (glBracket_apply 𝕜 p a b c ▸ h))
  skew a b c := by
    have h := DFunLike.congr_fun ((glOPE_isLie p (0 : 𝕜) 0).lin_skew b a) c
    change glBracket p a b c = -Parity.koszulSign 𝕜 (matrixUnitParity p b) (matrixUnitParity p a) *
      glBracket p b a c at h
    rw [glBracket_apply, glBracket_apply, Parity.koszulSign_comm] at h
    rw [h, neg_mul]
  jacobi a b k d := by
    have h := DFunLike.congr_fun ((glOPE_isLie p (0 : 𝕜) 0).lin_jacobi a b k) d
    -- exchange the arguments of the outer bracket
    have h1 : ∀ a b k : ι × ι, ∑ l, glBracket (R := 𝕜) p b k l * glBracket p l a d =
        -(glSign 𝕜 p a b * glSign 𝕜 p a k) * ∑ l, glBracket p b k l * glBracket p a l d := fun a b k => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases h2 : glBracket (R := 𝕜) p b k l = 0
      · rw [h2]; ring
      · have h3 := DFunLike.congr_fun ((glOPE_isLie p (0 : 𝕜) 0).lin_skew a l) d
        have h4 : (glOPE p (0 : 𝕜) 0).sg a l = glSign 𝕜 p a b * glSign 𝕜 p a k := by
          rw [sg, (glOPE p (0 : 𝕜) 0).lin_par b k l (Finsupp.mem_support_iff.mpr h2), Parity.koszulSign_add_right]
          rfl
        rw [h4] at h3
        rw [show glBracket (R := 𝕜) p l a d = -(glSign 𝕜 p a b * glSign 𝕜 p a k) * glBracket p a l d from h3]
        ring
    simp only [linComb_univ, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply, smul_eq_mul] at h
    change ∑ l, glBracket p a b l * glBracket p l k d + glSign 𝕜 p a b * glSign 𝕜 p a k * ∑ l, glBracket p b k l *
      glBracket p l a d = glSign 𝕜 p b k * ∑ l, glBracket p a k l * glBracket p l b d at h
    simp only [← glBracket_apply]
    have h2 : ∀ a b : ι × ι, glSign 𝕜 p a b * glSign 𝕜 p a b = 1 := glSign_mul_self p
    rw [h1 a b k, h1 b a k, glSign_comm p b a] at h
    change _ - glSign 𝕜 p a b * _ = _
    linear_combination -h - (∑ l, glBracket (R := 𝕜) p b k l * glBracket p a l d) *
      (h2 a b * glSign 𝕜 p a k * glSign 𝕜 p a k + h2 a k) +
        glSign 𝕜 p a b * (∑ l, glBracket (R := 𝕜) p a k l * glBracket p b l d) * h2 b k

/-- The bracket of two matrix units as a sum over the basis. -/
theorem sum_bracket {M : Type*} [AddCommGroup M] [Module 𝕜 M] (a b : ι × ι) (y : ι × ι → M) :
    ∑ l, (gl 𝕜 p).f a b l • y l = (if a.2 = b.1 then y (a.1, b.2) else 0) -
      glSign 𝕜 p a b • (if b.2 = a.1 then y (b.1, a.2) else 0) := by
  refine Eq.trans ?_ (linComb_glBracket p a b y)
  rw [linComb_univ]
  exact Finset.sum_congr rfl fun l _ => congrArg (· • y l) (glBracket_apply 𝕜 p a b l).symm

/-- The eigenvalue `δ_ik - δ_il` of `ad E_ii` on the matrix unit `E_kl`. -/
def diagWt (i : ι) (a : ι × ι) : ℤ := (if i = a.1 then 1 else 0) - if a.2 = i then 1 else 0

variable {𝕜 p}

/-- The matrix unit `E_ii` acts diagonally in the adjoint representation. -/
theorem f_diag (i : ι) (a c : ι × ι) : (gl 𝕜 p).f (i, i) a c = if a = c then (diagWt i a : 𝕜) else 0 := by
  change matrixUnitMul 𝕜 (i, i) a c - glSign 𝕜 p (i, i) a * matrixUnitMul 𝕜 a (i, i) c = _
  rw [glSign_of_eq p rfl, one_mul]
  obtain ⟨k, l⟩ := a
  obtain ⟨r, s⟩ := c
  unfold matrixUnitMul diagWt
  by_cases h1 : k = r <;> by_cases h2 : l = s <;> by_cases h3 : i = k <;> by_cases h4 : l = i <;> simp_all [eq_comm]

/-- The sign `(-1)^{|E_ij|}` is the product of the signs `(-1)^{|i|}` and `(-1)^{|j|}`. -/
theorem gl_s (a : ι × ι) : (gl 𝕜 p).s a = sgn 𝕜 (p a.1) * sgn 𝕜 (p a.2) := by
  change Parity.koszulSign 𝕜 (p a.1 + p a.2) (p a.1 + p a.2) = _
  rw [← sgn_eq, sgn_add]

/-- The supertrace of the map `x ↦ E_b x E_a`. -/
private theorem trace_two_sided (a b : ι × ι) {w : ι × ι → 𝕜} (hw : a.1 = a.2 → b.1 = b.2 → ∀ y, w y = 1) :
    ∑ y, (gl 𝕜 p).s y * w y * t (𝕜 := 𝕜) b y a y = strace p a * strace p b := by
  rw [Finset.sum_eq_single (b.2, a.1)]
  · simp only [t, strace, true_and]
    by_cases h1 : a.1 = a.2 <;> by_cases h2 : b.1 = b.2
    · rw [hw h1 h2, gl_s, ite_eq_left ⟨h2, h1.symm⟩, ite_eq_left h1, ite_eq_left h2, h2]; ring
    · rw [ite_eq_right fun h => h2 h.1, ite_eq_right h2]; ring
    · rw [ite_eq_right fun h => h1 h.2.symm, ite_eq_right h1]; ring
    · rw [ite_eq_right fun h => h1 h.2.symm, ite_eq_right h1]; ring
  · intro y _ hy
    rw [t, ite_eq_right (by rintro ⟨h1, h2, -⟩; exact hy (Prod.ext h1.symm h2)), mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- **The Killing form of `𝔤𝔩(M|L)`** is `2d str(xy) - 2 str(x) str(y)`. -/
theorem killing_eq (a b : ι × ι) :
    (gl 𝕜 p).killing a b = 2 * sdim 𝕜 p * strForm p a b - 2 * strace p a * strace p b := by
  -- the supertrace of `ad E_a ad E_b` is a sum of four supertraces
  have h1 : ∀ x y : ι × ι, (gl 𝕜 p).s y *
      ((matrixUnitMul 𝕜 b y x - glSign 𝕜 p b y * matrixUnitMul 𝕜 y b x) *
        (matrixUnitMul 𝕜 a x y - glSign 𝕜 p a x * matrixUnitMul 𝕜 x a y)) =
      (gl 𝕜 p).s y * (matrixUnitMul 𝕜 b y x * matrixUnitMul 𝕜 a x y) -
        (gl 𝕜 p).s y * (glSign 𝕜 p a b * glSign 𝕜 p a y) * (matrixUnitMul 𝕜 b y x * matrixUnitMul 𝕜 x a y) -
        (gl 𝕜 p).s y * glSign 𝕜 p b y * (matrixUnitMul 𝕜 y b x * matrixUnitMul 𝕜 a x y) +
        (gl 𝕜 p).s y * glSign 𝕜 p b y * (glSign 𝕜 p a y * glSign 𝕜 p a b) *
          (matrixUnitMul 𝕜 y b x * matrixUnitMul 𝕜 x a y) := fun x y => by
    have h3 := m_mul_congr (𝕜 := 𝕜) (p := p) (a := b) (b := y) (c := x) (x := glSign 𝕜 p a x)
      (y := glSign 𝕜 p a b * glSign 𝕜 p a y) fun h => (congrArg _ h).trans (Parity.koszulSign_add_right 𝕜 _ _ _)
    have h4 := m_mul_congr (𝕜 := 𝕜) (p := p) (a := y) (b := b) (c := x) (x := glSign 𝕜 p a x)
      (y := glSign 𝕜 p a y * glSign 𝕜 p a b) fun h => (congrArg _ h).trans (Parity.koszulSign_add_right 𝕜 _ _ _)
    linear_combination -((gl 𝕜 p).s y * matrixUnitMul 𝕜 x a y) * h3 +
      ((gl 𝕜 p).s y * glSign 𝕜 p b y * matrixUnitMul 𝕜 x a y) * h4
  have h2 : (gl 𝕜 p).killing a b = ∑ y, ((gl 𝕜 p).s y * t a b y y -
      (gl 𝕜 p).s y * (glSign 𝕜 p a b * glSign 𝕜 p a y) * t b y a y - (gl 𝕜 p).s y * glSign 𝕜 p b y * t a y b y +
      (gl 𝕜 p).s y * glSign 𝕜 p b y * (glSign 𝕜 p a y * glSign 𝕜 p a b) * t y b a y) := by
    rw [SuperLie.killing, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    refine (Finset.sum_congr rfl fun x _ => h1 x y).trans ?_
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, m_m_left, m_m_right]
  have t2 := trace_two_sided (𝕜 := 𝕜) (p := p) a b (w := fun y => glSign 𝕜 p a b * glSign 𝕜 p a y)
    fun h _ y => by rw [glSign_of_eq p h, glSign_of_eq p h, one_mul]
  have t3 := trace_two_sided (𝕜 := 𝕜) (p := p) b a (w := fun y => glSign 𝕜 p b y) fun h _ y => glSign_of_eq p h y
  -- left and right multiplication with `E_a E_b`
  have t1 : ∑ y, (gl 𝕜 p).s y * t (𝕜 := 𝕜) a b y y = sdim 𝕜 p * strForm p a b := by
    by_cases h : a.2 = b.1 ∧ a.1 = b.2
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single b.2]
      · simp only [gl_s, t, strForm, h, and_self, ite_true, mul_one, sdim, Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ => mul_comm _ _
      · intro r _ hr
        refine Finset.sum_eq_zero fun s _ => ?_
        rw [t, ite_eq_right (by rintro ⟨-, h1, -⟩; exact hr h1.symm), mul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    · rw [strForm, ite_eq_right h, mul_zero]
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [t, ite_eq_right (by rintro ⟨h1, h2, h3, -⟩; exact h ⟨h1, h3.trans h2.symm⟩), mul_zero]
  have t4 : ∑ y, (gl 𝕜 p).s y * glSign 𝕜 p b y * (glSign 𝕜 p a y * glSign 𝕜 p a b) * t (𝕜 := 𝕜) y b a y =
      sdim 𝕜 p * strForm p a b := by
    by_cases h : a.2 = b.1 ∧ a.1 = b.2
    · obtain ⟨i, j⟩ := a
      obtain ⟨k, l⟩ := b
      obtain ⟨rfl, rfl⟩ : j = k ∧ i = l := h
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single j]
      · simp only [gl_s, t, strForm, and_self, ite_true, mul_one, sdim, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        unfold glSign sgn
        cases p r <;> cases p i <;> cases p j <;> simp
      · intro r _ hr
        refine Finset.sum_eq_zero fun s _ => ?_
        rw [t, ite_eq_right (by rintro ⟨h1, -⟩; exact hr h1), mul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    · rw [strForm, ite_eq_right h, mul_zero]
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [t, ite_eq_right (by rintro ⟨h1, h2, -, h3⟩; exact h ⟨h3.trans h1, h2.symm⟩), mul_zero]
  rw [h2]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [t1, t2, t3, t4]
  ring

/-! ### Invariant forms -/

variable (𝕜 p)

/-- **The invariant form** `α str(xy) + β str(x) str(y)` on `𝔤𝔩(M|L)`. -/
def glForm (α β : 𝕜) : InvariantForm (gl 𝕜 p) where
  B a b := α * strForm p a b + β * (strace p a * strace p b)
  even a b h := by
    by_contra h1
    refine h ((glOPE p α β).double_par a b ?_)
    change matrixUnitParity p a + matrixUnitParity p b = Parity.odd
    change ¬ matrixUnitParity p a = matrixUnitParity p b at h1
    revert h1; cases matrixUnitParity p a <;> cases matrixUnitParity p b <;> simp
  symm a b := by
    refine ((glOPE_isLie p α β).double_symm b a).trans (congrArg (· * _) ?_)
    exact Parity.koszulSign_comm _ _ _
  inv a b c := by
    have h := (glOPE_isLie p α β).double_inv a b c
    rw [linComb_univ, linComb_univ, Finset.mul_sum] at h
    refine Eq.trans ?_ (h.trans ?_) <;> refine Finset.sum_congr rfl fun l _ => ?_
    · exact congrArg (· * _) (glBracket_apply 𝕜 p a b l).symm
    · refine Eq.trans ?_ (congrArg (· * _) (glBracket_apply 𝕜 p b c l))
      by_cases h2 : glBracket (R := 𝕜) p b c l = 0
      · rw [h2, zero_mul, show (glOPE p α β).lin b c l = 0 from h2, zero_smul, mul_zero]
      · rw [show (glOPE p α β).sg a b * (glOPE p α β).sg a c = (glOPE p α β).sg a l by
          rw [sg, sg, sg, (glOPE p α β).lin_par b c l (Finsupp.mem_support_iff.mpr h2), Parity.koszulSign_add_right],
          smul_eq_mul, mul_left_comm, sg, Parity.koszulSign_comm]
        exact congrArg _ ((glOPE_isLie p α β).double_symm l a).symm

/-- **Currents of `𝔤𝔩(M|L)`**: a family of vectors with the operator products `glOPE p α β`, as currents of the Lie
superalgebra `gl` with the form `glForm α β`. -/
def glCurrents {𝕜 : Type*} [CommRing 𝕜] {p : ι → Parity} [Algebra ℚ 𝕜] {W : Type*} [AddCommGroup W] [Module 𝕜 W]
    [VertexSuperAlgebra 𝕜 W] {α β : 𝕜} {φ : ι × ι → W} (h : HasOPE (glOPE p α β) φ) :
    AffineCurrents (glForm 𝕜 p α β) W where
  X := φ
  par := h.homog
  zero a b := by
    rw [h.zero, linComb_univ, show (glOPE p α β).simple a b = 0 from rfl, zero_smul, add_zero]
    exact Finset.sum_congr rfl fun l _ => congrArg (· • φ l) (glBracket_apply 𝕜 p a b l)
  one := h.one
  high a b n hn := h.ge_two a b n (by exact_mod_cast hn)

/-- **The levels of the two families of currents and of the ghosts add up to zero**: the sum of the forms
`(Ψ - d) str(xy) + str(x) str(y)` and `(-Ψ - d) str(xy) + str(x) str(y)` is the negative of the Killing form. -/
theorem glForm_add_glForm_neg (Ψ : 𝕜) (a b : ι × ι) :
    (glForm 𝕜 p (Ψ - sdim 𝕜 p) 1).B a b + (glForm 𝕜 p (-Ψ - sdim 𝕜 p) 1).B a b =
    -(gl 𝕜 p).killing a b := by
  rw [killing_eq]; simp only [glForm]; ring

/-- For the form `(Ψ - d) str(xy) + str(x) str(y)` of the currents the form in the Sugawara operator is `2Ψ str(xy)`. -/
theorem isSugawaraForm_glForm (Ψ : 𝕜) : IsSugawaraForm (glForm 𝕜 p (Ψ - sdim 𝕜 p) 1) (glForm 𝕜 p (2 * Ψ) 0) :=
    fun a b => by
  rw [killing_eq]; simp only [glForm]; ring

/-- The inverse of the form `c str(xy)`. -/
def glInverse {c c' : 𝕜} (h : c' * c = 1) : InverseForm (glForm 𝕜 p c 0) where
  Y a b := c' * strForm p b a
  left a b := by
    rw [Finset.sum_eq_single (a.2, a.1)]
    · simp only [glForm, strForm, and_self, ite_true, zero_mul, add_zero, Prod.ext_iff]
      split_ifs
      · linear_combination sgn 𝕜 (p a.2) * sgn 𝕜 (p a.2) * h + sgn_mul_self (R := 𝕜) (p a.2)
      · ring
    · intro x _ hx
      rw [strForm, ite_eq_right (by rintro ⟨h1, h2⟩; exact hx (Prod.ext h2 h1))]; ring
    · exact fun h => absurd (Finset.mem_univ _) h

variable {𝕜 p} in
/-- **Sums with the inverse form.** A sum over all pairs of matrix units `E_a`, `E_b` with the coefficients
`c str(E_b E_a)` is `c` times the sum over the pairs `E_ij`, `E_ji` with the signs `(-1)^{|j|}`. -/
theorem _root_.VertexAlgebraTools.GlRep.sum_strForm {M : Type*} [AddCommGroup M] [Module 𝕜 M] (c : 𝕜)
    (F : ι × ι → ι × ι → M) :
    ∑ a, ∑ b, (c * strForm p b a) • F a b = c • ∑ i, ∑ j, sgn 𝕜 (p j) • F (i, j) (j, i) := by
  rw [Finset.smul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (j, i)]
  · simp only [strForm, and_self, ite_true, smul_smul]
  · intro b _ hb
    rw [strForm, ite_eq_right fun h => hb (Prod.ext h.2 h.1), mul_zero, zero_smul]
  · exact fun h => absurd (Finset.mem_univ _) h

end VertexAlgebraTools.GeneralLinear
