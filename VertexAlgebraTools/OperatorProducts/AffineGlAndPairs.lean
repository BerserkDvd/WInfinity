module

public import VertexAlgebraTools.OperatorProducts.UniversalAlgebra

import Mathlib.Tactic.Ring

/-!
# The affine vertex superalgebra of `gl(I)` and systems of free pairs

* `glOPE p α β`: the currents of `gl(I)`, for a parity function `p` on the index set, with the invariant form
  `α str(xy) + β str(x) str(y)`. `AffineGl p α β` is the universal affine vertex superalgebra.
* `pairOPE q`: pairs `xⱼ, yⱼ`, both of parity `q j`, with `xᵢ(z)yⱼ(w) ~ δᵢⱼ/(z-w)`. For even `j` this is a
  symplectic boson, for odd `j` a complex fermion. The ghosts of `gl(I)` are the case `q (i, j) = p i + p j + 1`.
* The bilinears `yᵢ₍₋₁₎xⱼ` are currents of `gl(J)` with the form `-str(xy)` (`bilinear_hasOPE`).
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra LinearOPE

variable {R : Type*} [CommRing R]

/-! ### The two lists of operator products -/

section Data

variable {I J : Type*} [DecidableEq I] [DecidableEq J]

/-- The supertrace form `str(E_{ij} E_{kl})`. -/
def strForm (p : I → Parity) (x y : I × I) : R := if x.2 = y.1 ∧ x.1 = y.2 then sgn R (p x.1) else 0

/-- The supertrace `str(E_{ij})`. -/
def strace (p : I → Parity) (x : I × I) : R := if x.1 = x.2 then sgn R (p x.1) else 0

/-- The coordinates of the superbracket `[E_{ij}, E_{kl}] = δ_{jk} E_{il} - (-1)^{|E_{ij}||E_{kl}|} δ_{li} E_{kj}`. -/
def glBracket (p : I → Parity) (x y : I × I) : I × I →₀ R :=
  (if x.2 = y.1 then Finsupp.single (x.1, y.2) 1 else 0) -
    Parity.koszulSign R (p x.1 + p x.2) (p y.1 + p y.2) •
      (if y.2 = x.1 then Finsupp.single (y.1, x.2) 1 else 0)

/-- A parity that occurs twice cancels. -/
theorem parity_cancel (a b c : Parity) : a + b + (b + c) = a + c := by
  cases a <;> cases b <;> cases c <;> rfl

/-- A parity that occurs twice cancels (second form). -/
private theorem parity_cancel' (a b c : Parity) : a + b + (c + a) = c + b := by
  cases a <;> cases b <;> cases c <;> rfl

/-- The linear combination of vectors `v` with the coefficients of the bracket of two matrix units. -/
theorem linComb_glBracket {M : Type*} [AddCommGroup M] [Module R M] (p : I → Parity) (x y : I × I)
    (v : I × I → M) : Finsupp.linearCombination R v (glBracket p x y) =
      (if x.2 = y.1 then v (x.1, y.2) else 0) - Parity.koszulSign R (p x.1 + p x.2) (p y.1 + p y.2) •
        (if y.2 = x.1 then v (y.1, x.2) else 0) := by
  rw [glBracket, map_sub, map_smul]
  split_ifs <;> simp

/-- The matrix units that occur in the bracket of two matrix units. -/
theorem mem_support_glBracket {p : I → Parity} {x y c : I × I} (h : c ∈ (glBracket (R := R) p x y).support) :
    (x.2 = y.1 ∧ c = (x.1, y.2)) ∨ (y.2 = x.1 ∧ c = (y.1, x.2)) := by
  rcases Finset.mem_union.mp (Finsupp.support_sub h) with h | h
  · split_ifs at h with h1
    · exact Or.inl ⟨h1, Finset.mem_singleton.mp (Finsupp.support_single_subset h)⟩
    · simp at h
  · have h' := Finsupp.support_smul h
    split_ifs at h' with h1
    · exact Or.inr ⟨h1, Finset.mem_singleton.mp (Finsupp.support_single_subset h')⟩
    · simp at h'

/-- The currents of `gl(I)` with the form `α str(xy) + β str(x) str(y)`. -/
def glOPE (p : I → Parity) (α β : R) : LinearOPE R (I × I) where
  par x := p x.1 + p x.2
  lin := glBracket p
  simple _ _ := 0
  double x y := α * strForm p x y + β * (strace p x * strace p y)
  lin_par x y c hc := by
    rcases mem_support_glBracket hc with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · rw [← h]
      exact (parity_cancel _ _ _).symm
    · rw [h]
      exact (parity_cancel' _ _ _).symm
  simple_par _ _ _ := rfl
  double_par x y h := by
    obtain ⟨i, j⟩ := x
    obtain ⟨k, l⟩ := y
    have h1 : (strForm p (i, j) (k, l) : R) = 0 := by
      rw [strForm, ite_eq_right]
      rintro ⟨rfl, rfl⟩
      dsimp only at h
      rw [parity_cancel, Parity.add_self] at h
      exact Parity.noConfusion h
    have h2 : (strace p (i, j) : R) * strace p (k, l) = 0 := by
      rw [strace, strace]
      split_ifs with e1 e2 <;> simp only [mul_zero, zero_mul]
      dsimp only at e1 e2 h
      rw [e1, e2, Parity.add_self, Parity.add_self] at h
      exact Parity.noConfusion h
    rw [h1, h2, mul_zero, mul_zero, add_zero]

/-- The pairs `xⱼ = inl j`, `yⱼ = inr j` with `xᵢ(z)yⱼ(w) ~ δᵢⱼ/(z-w)`. -/
def pairOPE (R : Type*) [CommRing R] (q : J → Parity) : LinearOPE R (J ⊕ J) where
  par := Sum.elim q q
  lin _ _ := 0
  simple
    | .inl i, .inr j => if i = j then 1 else 0
    | .inr i, .inl j => if i = j then -sgn R (q i) else 0
    | _, _ => 0
  double _ _ := 0
  lin_par _ _ _ h := by simp at h
  simple_par a b h := by
    rcases a with i | i <;> rcases b with j | j
    · rfl
    · refine ite_eq_right ?_
      rintro rfl
      simp at h
    · refine ite_eq_right ?_
      rintro rfl
      simp at h
    · rfl
  double_par _ _ _ := rfl

variable [Algebra ℚ R]

/-- **The universal affine vertex superalgebra of `gl(I)`** with the form `α str(xy) + β str(x) str(y)`. -/
abbrev AffineGl (p : I → Parity) (α β : R) : Type _ := (glOPE p α β).Voa

/-- The current `J(E_{ij})`. -/
abbrev curr (p : I → Parity) (α β : R) (x : I × I) : AffineGl p α β := Voa.gen (glOPE p α β) x

/-- **The free pairs** with parities `q`. -/
abbrev FreePairs (R : Type*) [CommRing R] [Algebra ℚ R] (q : J → Parity) : Type _ := (pairOPE R q).Voa

omit [Algebra ℚ R] in
/-- The commutators of the modes of the free pairs are numbers, given by the simple poles. -/
theorem pair_const (q : J → Parity) (a b : J ⊕ J) (m n : ℤ) :
    (pairOPE R q).const a b m n = if m + n = -1 then (pairOPE R q).simple a b else 0 := by
  rw [LinearOPE.const, show (pairOPE R q).double a b = 0 from rfl, mul_zero, ite_self, add_zero]

omit [Algebra ℚ R] in
/-- The number in the commutator of `x_i₍ₘ₎` and `y_j₍ₙ₎` is `δ_ij δ_{m+n,-1}`. -/
theorem pair_const_inl_inr {q : J → Parity} (i j : J) (m n : ℤ) :
    (pairOPE R q).const (.inl i) (.inr j) m n = if m + n = -1 ∧ i = j then 1 else 0 := by
  rw [pair_const]
  change (if m + n = -1 then (if i = j then (1 : R) else 0) else 0) = _
  by_cases h1 : m + n = -1 <;> by_cases h2 : i = j <;> simp [h1, h2]

omit [Algebra ℚ R] in
/-- The number in the commutator of `y_i₍ₘ₎` and `y_j₍ₙ₎` is zero: the modes of the fields `y` supercommute. -/
theorem pair_const_inr_inr {q : J → Parity} (i j : J) (m n : ℤ) : (pairOPE R q).const (.inr i) (.inr j) m n = 0 := by
  rw [pair_const, show (pairOPE R q).simple (.inr i) (.inr j) = 0 from rfl, ite_self]

omit [Algebra ℚ R] in
/-- **The commutation relations of the modes of the free pairs**, with the numbers `const`. -/
theorem pair_op_op_const {q : J → Parity} (a b : J ⊕ J) (m n : ℤ) (v : (pairOPE R q).Voa) :
    Voa.op (pairOPE R q) a m (Voa.op (pairOPE R q) b n v) =
      Parity.koszulSign R ((pairOPE R q).par a) ((pairOPE R q).par b) •
        Voa.op (pairOPE R q) b n (Voa.op (pairOPE R q) a m v) + (pairOPE R q).const a b m n • v := by
  rw [Voa.op_op, show (pairOPE R q).lin a b = 0 from rfl, map_zero, add_zero]

omit [Algebra ℚ R] in
/-- **The commutation relations of the modes of the free pairs.** -/
theorem pair_op_op (q : J → Parity) (a b : J ⊕ J) (m n : ℤ) (v : (pairOPE R q).Voa) :
    Voa.op (pairOPE R q) a m (Voa.op (pairOPE R q) b n v) =
      Parity.koszulSign R ((pairOPE R q).par a) ((pairOPE R q).par b) • Voa.op _ b n (Voa.op _ a m v) +
        (if m + n = -1 then (pairOPE R q).simple a b else 0) • v := by
  rw [pair_op_op_const, pair_const]

/-- The ghosts of `gl(I)`: a pair `b_{ij}, c_{ij}` of parity `|i| + |j| + 1` for every matrix unit. -/
abbrev Ghosts (R : Type*) [CommRing R] [Algebra ℚ R] (p : I → Parity) : Type _ :=
  FreePairs R fun x : I × I => p x.1 + p x.2 + Parity.odd

end Data

/-! ### Bilinears in free pairs -/

section Bilinear

/-- The sign `(-1)^p` is `(-1)^{pp}`. -/
theorem sgn_eq (p : Parity) : sgn R p = Parity.koszulSign R p p := by cases p <;> rfl

variable [Algebra ℚ R] {J : Type*} [DecidableEq J] {q : J → Parity} {W : Type*} [AddCommGroup W]
  [Module R W] [VertexSuperAlgebra R W] {φ : J ⊕ J → W}

/-- The bilinear `yᵢ₍₋₁₎xⱼ`. -/
def bilinear (R : Type*) [CommRing R] [Algebra ℚ R] [Module R W] [VertexSuperAlgebra R W] (φ : J ⊕ J → W)
    (x : J × J) : W := prod (𝕜 := R) (-1) (φ (.inr x.1)) (φ (.inl x.2))

variable (h : HasOPE (pairOPE R q) φ)

include h

/-- The products of `x_i` with `y_j`. -/
theorem pair_xy (i j : J) (n : ℕ) : prod (𝕜 := R) (n : ℤ) (φ (.inl i)) (φ (.inr j)) =
    if n = 0 ∧ i = j then vac (𝕜 := R) else 0 := by
  rcases n with _ | _ | n
  · rw [Nat.cast_zero, h.zero]
    simp only [pairOPE, map_zero, zero_add, true_and]
    split_ifs <;> simp
  · rw [zero_add, Nat.cast_one, h.one]
    simp [pairOPE]
  · rw [h.ge_two _ _ _ (by push_cast; omega)]
    simp

/-- The products of `y_i` with `x_j`. -/
theorem pair_yx (i j : J) (n : ℕ) : prod (𝕜 := R) (n : ℤ) (φ (.inr i)) (φ (.inl j)) =
    if n = 0 ∧ i = j then -sgn R (q i) • vac (𝕜 := R) else 0 := by
  rcases n with _ | _ | n
  · rw [Nat.cast_zero, h.zero]
    simp only [pairOPE, map_zero, zero_add, true_and]
    split_ifs <;> simp
  · rw [zero_add, Nat.cast_one, h.one]
    simp [pairOPE]
  · rw [h.ge_two _ _ _ (by push_cast; omega)]
    simp

/-- The products of `x_i` with `x_j` are regular. -/
theorem pair_xx (i j : J) (n : ℕ) : prod (𝕜 := R) (n : ℤ) (φ (.inl i)) (φ (.inl j)) = 0 := by
  rcases n with _ | _ | n
  · rw [Nat.cast_zero, h.zero]; simp [pairOPE]
  · rw [zero_add, Nat.cast_one, h.one]; simp [pairOPE]
  · exact h.ge_two _ _ _ (by push_cast; omega)

/-- The products of `y_i` with `y_j` are regular. -/
theorem pair_yy (i j : J) (n : ℕ) : prod (𝕜 := R) (n : ℤ) (φ (.inr i)) (φ (.inr j)) = 0 := by
  rcases n with _ | _ | n
  · rw [Nat.cast_zero, h.zero]; simp [pairOPE]
  · rw [zero_add, Nat.cast_one, h.one]; simp [pairOPE]
  · exact h.ge_two _ _ _ (by push_cast; omega)

/-- The bilinear `y_i x_j` has the parity `|i| + |j|`. -/
theorem bilinear_homog (x : J × J) :
    proj (𝕜 := R) (q x.1 + q x.2) (bilinear R φ x) = bilinear R φ x :=
  isHomog_prod _ (h.homog (.inr x.1)) (h.homog (.inl x.2))

/-- `yₖ` spans the fundamental representation. -/
theorem bilinear_y (x : J × J) (k : J) (n : ℕ) : prod (𝕜 := R) (n : ℤ) (bilinear R φ x) (φ (.inr k)) =
    if n = 0 ∧ x.2 = k then φ (.inr x.1) else 0 := by
  rw [bilinear, borcherds_normal_order (𝕜 := R) _ _ (h.homog (.inr x.1)) (h.homog (.inl x.2)),
    finiteSum_eq_single 0]
  · rw [pair_yy h, map_zero, smul_zero, add_zero, Nat.cast_zero, add_zero, pair_xy h]
    split_ifs
    · rw [sub_zero, prod_vac_neg_one]
    · rw [map_zero]
  · intro s hs
    rw [pair_yy h, map_zero, smul_zero, add_zero, ← Nat.cast_add, pair_xy h, ite_eq_right (by omega), map_zero]

/-- `xₗ` spans the dual representation. -/
theorem bilinear_x (x : J × J) (l : J) (n : ℕ) : prod (𝕜 := R) (n : ℤ) (bilinear R φ x) (φ (.inl l)) =
    if n = 0 ∧ x.1 = l then -Parity.koszulSign R (q x.1 + q x.2) (q l) • φ (.inl x.2) else 0 := by
  rw [bilinear, borcherds_normal_order (𝕜 := R) _ _ (h.homog (.inr x.1)) (h.homog (.inl x.2)),
    finiteSum_eq_single 0]
  · rw [← Nat.cast_add, pair_xx h, map_zero, zero_add, pair_yx h]
    by_cases e : x.1 = l
    · rw [ite_eq_left ⟨rfl, e⟩, map_smul]
      by_cases hn : n = 0
      · subst hn
        rw [ite_eq_left ⟨rfl, e⟩, Nat.cast_zero, zero_sub, sub_zero, prod_vac_neg_one, smul_smul, ← e,
          Parity.koszulSign_add_left, sgn_eq, Parity.koszulSign_comm R (q x.2) (q x.1)]
        simp only [pairOPE, Sum.elim_inl, Sum.elim_inr]
        ring_nf
      · rw [ite_eq_right (by tauto), prod_vac_nonneg _ _ (by omega), smul_zero, smul_zero]
    · rw [ite_eq_right (by tauto), ite_eq_right (by tauto), map_zero, smul_zero]
  · intro s hs
    rw [← Nat.cast_add, pair_xx h, map_zero, zero_add, pair_yx h, ite_eq_right (by tauto), map_zero, smul_zero]

/-- The modes of a bilinear of positive index on a bilinear. -/
theorem bilinear_pos (x y : J × J) (n : ℕ) : prod (𝕜 := R) ((n + 1 : ℕ) : ℤ) (bilinear R φ x) (bilinear R φ y) =
    if n = 0 ∧ x.2 = y.1 ∧ x.1 = y.2 then -sgn R (q x.1) • vac (𝕜 := R) else 0 := by
  have h1 := borcherds_comm (𝕜 := R) (φ (.inl y.2)) ((n + 1 : ℕ) : ℤ) (-1) (bilinear_homog h x)
    (h.homog (.inr y.1))
  rw [bilinear_x h, ite_eq_right (by omega), map_zero, smul_zero, sub_zero, finiteSum_eq_single 0] at h1
  · change prod (𝕜 := R) _ (bilinear R φ x) (prod (𝕜 := R) (-1) (φ (.inr y.1)) (φ (.inl y.2))) = _
    rw [h1, genChoose_zero_right, one_smul, bilinear_y h,
      show ((n + 1 : ℕ) : ℤ) + -1 - ((0 : ℕ) : ℤ) = (n : ℤ) by push_cast; ring]
    by_cases e : x.2 = y.1
    · rw [ite_eq_left ⟨rfl, e⟩, pair_yx h]
      simp only [e, true_and]
    · rw [ite_eq_right (by tauto), map_zero, LinearMap.zero_apply, ite_eq_right (by tauto)]
  · intro s hs
    rw [bilinear_y h, ite_eq_right (by tauto), map_zero, LinearMap.zero_apply, smul_zero]

/-- **The bilinears `yᵢ₍₋₁₎xⱼ` are currents of `gl(J)`** with the form `-str(xy)`. -/
theorem bilinear_hasOPE : HasOPE (glOPE q (-1 : R) 0) (bilinear R φ) where
  homog := bilinear_homog h
  zero x y := by
    have h1 := prod_zero_deriv (𝕜 := R) (φ (.inl y.2)) (-1) (bilinear_homog h x) (h.homog (.inr y.1))
    have h2 := bilinear_y h x y.1 0
    have h3 := bilinear_x h x y.2 0
    rw [Nat.cast_zero] at h2 h3
    change prod (𝕜 := R) 0 (bilinear R φ x) (bilinear R φ y) = _ at h1
    rw [h1, h2, h3]
    change _ = Finsupp.linearCombination R (bilinear R φ) (glBracket q x y) + (0 : R) • vac (𝕜 := R)
    rw [linComb_glBracket, zero_smul, add_zero, Parity.koszulSign_add_right]
    simp only [true_and, eq_comm (a := y.2), pairOPE, Sum.elim_inr]
    split_ifs <;> simp only [bilinear, map_zero, LinearMap.zero_apply, smul_zero, map_smul, map_neg, smul_neg,
      smul_smul, neg_smul, sub_eq_add_neg, neg_zero]
  one x y := by
    have h1 := bilinear_pos h x y 0
    rw [zero_add, Nat.cast_one] at h1
    rw [h1]
    simp only [glOPE, strForm, zero_mul, add_zero, true_and]
    split_ifs <;> simp
  ge_two x y n hn := by
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = ((k + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by omega⟩
    rw [bilinear_pos h, ite_eq_right (by omega)]

end Bilinear

end VertexAlgebraTools
