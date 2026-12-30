module

public import W1Infinity.BRST.Hook.Reduction

/-!
# Hatted currents and ghosts in the BRST complex

The BRST complex contains the hatted currents `Ê_rs` of degree `≤ 0` (`hatC`) and the ghosts `c^{rs}` of positive degree
(`ghostC`), where `r` and `s` are rows. This file contains their operator products and a notation that is convenient for
sums over the rows of the block.

* `hatC_ghostC`: under the hatted currents the ghosts transform in the coadjoint representation,

      Ê_rs₍₀₎c^{tu} = -(-1)^{(|r|+|s|)(|t|+|u|)} ( δ_rt c^{su} - (-1)^{(|r|+|s|)(|t|+|r|)} δ_su c^{tr} ),

  and there are no higher poles (`hatC_ghostC_pos`). `ghostC_hatC` are the products in the other order, and
  `hatC_ghostC_swap` compares the normal ordered products in the two orders.
* `currB i j`, `currR i a`, `currL a i`, `currA a b` are the hatted currents `Ê_ij`, `Ê_ia`, `Ê_ai`, `Ê_ab`, where
  `i`, `j` are natural numbers and stand for the rows of the block, and `a`, `b` are elements of `I`. `ghostB i j`,
  `ghostR i a`, `ghostL a i` are the ghosts `c^{ij}`, `c^{ia}`, `c^{ai}`. All of them are zero, if the row `i` or `j`
  does not exist, or if the degree has the wrong sign. With this convention sums over neighbouring rows need no
  boundary terms.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook.Closed

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (p : I → Parity)
  (q : Fin n) (Ψ : K)

local infixr:75 " ⊙ " => prod (𝕜 := K) (V := HookComplex p q Ψ) (-1)
local notation "∂" => T (𝕜 := K) (V := HookComplex p q Ψ)

/-! ### Operator products -/

/-- The image of a current in the complex is the hatted current. -/
theorem toComplex_neg (r s : Row n I) : toComplex p q Ψ (neg p q Ψ r s) = hatC p q Ψ r s := by
  unfold neg hatC
  split_ifs with h
  · exact (hat_hasOPE p q Ψ).lift_gen ⟨(r, s), h⟩
  · exact map_zero _

/-- The ghost `c^{rs}` has the parity `|r| + |s| + 1`. -/
theorem ghostC_homog (r s : Row n I) :
    proj (𝕜 := K) (rowParity p r + rowParity p s + .odd) (ghostC p q Ψ r s) = ghostC p q Ψ r s := by
  unfold ghostC
  split_ifs with h
  · exact (hookGhosts p q Ψ).c_par ⟨(r, s), h⟩
  · exact map_zero _

/-- The hatted current `Ê_rs` has the parity `|r| + |s|`. -/
theorem hatC_homog (r s : Row n I) :
    proj (𝕜 := K) (rowParity p r + rowParity p s) (hatC p q Ψ r s) = hatC p q Ψ r s := by
  rw [← toComplex_neg, ← VertexAlgHom.map_proj, neg_homog]

/-- The ghosts `c` have regular products with each other. -/
theorem ghostC_ghostC (r s t u : Row n I) (m : ℕ) :
    prod (𝕜 := K) (m : ℤ) (ghostC p q Ψ r s) (ghostC p q Ψ t u) = 0 := by
  unfold ghostC
  split_ifs
  · exact (hookGhosts p q Ψ).cc _ _ m
  · rw [map_zero]
  · rw [map_zero, LinearMap.zero_apply]
  · rw [map_zero]

/-- **The products of a hatted current with a ghost** `c`: there is only a simple pole, and the ghosts transform in the
coadjoint representation. -/
theorem hatC_ghostC {r s t u : Row n I} (h : deg q (r, s) ≤ 0) (h' : 0 < deg q (t, u)) :
    prod (𝕜 := K) 0 (hatC p q Ψ r s) (ghostC p q Ψ t u) =
      -Parity.koszulSign K (rowParity p r + rowParity p s) (rowParity p t + rowParity p u) •
        ((if r = t then ghostC p q Ψ s u else 0) -
          Parity.koszulSign K (rowParity p r + rowParity p s) (rowParity p t + rowParity p r) •
            (if s = u then ghostC p q Ψ t r else 0)) := by
  -- the product is a sum over all ghosts, with the structure constants as coefficients
  have h1 : ∀ (f : Neg I q ⊕ Pos I q → K) (v : Neg I q ⊕ Pos I q → HookComplex p q Ψ),
      Finsupp.linearCombination K v (Finsupp.equivFunOnFinite.symm f) = ∑ i, f i • v i := fun f v => by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ fun i => zero_smul K (v i)]; rfl
  have h2 := (ext_hasOPE p q Ψ).zero (.inl ⟨(r, s), h⟩) (.inr ⟨(t, u), h'⟩)
  rw [show (extOPE p q Ψ).lin (.inl ⟨(r, s), h⟩) (.inr ⟨(t, u), h'⟩) = Finsupp.equivFunOnFinite.symm _ from rfl, h1,
    Fintype.sum_sum_type, show (extOPE p q Ψ).simple _ _ = 0 from rfl] at h2
  simp only [Sum.elim_inl, Sum.elim_inr, zero_smul, Finset.sum_const_zero, zero_add, add_zero] at h2
  -- a sum with the structure constants of the product of matrix units
  have h3 : ∑ z : Row n I × Row n I, GeneralLinear.matrixUnitMul K (r, s) z (t, u) • ghostC p q Ψ z.1 z.2 =
      if r = t then ghostC p q Ψ s u else 0 := by
    rw [Finset.sum_eq_single (s, u)]
    · simp [GeneralLinear.matrixUnitMul]
    · intro z _ hz
      rw [GeneralLinear.matrixUnitMul, ite_eq_right fun h => hz (Prod.ext h.1.symm h.2.2), zero_smul]
    · exact fun h => absurd (Finset.mem_univ _) h
  have h4 : ∑ z : Row n I × Row n I, (glSign K (rowParity (n := n) p) (r, s) z *
      GeneralLinear.matrixUnitMul K z (r, s) (t, u)) • ghostC p q Ψ z.1 z.2 =
      Parity.koszulSign K (rowParity p r + rowParity p s) (rowParity p t + rowParity p r) •
        if s = u then ghostC p q Ψ t r else 0 := by
    rw [Finset.sum_eq_single (t, r)]
    · by_cases e : s = u <;> simp [GeneralLinear.matrixUnitMul, glSign, e]
    · intro z _ hz
      rw [GeneralLinear.matrixUnitMul, ite_eq_right fun h => hz (Prod.ext h.2.1 h.1), mul_zero, zero_smul]
    · exact fun h => absurd (Finset.mem_univ _) h
  refine (congrArg₂ (fun a b => prod (𝕜 := K) 0 a b) (ite_eq_left h) (dite_eq_left h')).trans (h2.trans ?_)
  rw [← h3, ← h4, ← Finset.sum_sub_distrib, Finset.smul_sum, ← sum_pos q _ fun z hz => by
    rw [show ghostC p q Ψ z.1 z.2 = 0 from dite_eq_right hz, smul_zero, smul_zero, sub_zero, smul_zero]]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [show ghostC p q Ψ z.1.1 z.1.2 = (hookGhosts p q Ψ).c z from dite_eq_left z.2, ← sub_smul, smul_smul, neg_mul]
  rfl

/-- The products of a hatted current with a ghost `c` have no poles of higher order. -/
theorem hatC_ghostC_pos (r s t u : Row n I) {m : ℕ} (hm : 1 ≤ m) :
    prod (𝕜 := K) (m : ℤ) (hatC p q Ψ r s) (ghostC p q Ψ t u) = 0 := by
  by_cases h : deg q (r, s) ≤ 0
  · by_cases h' : 0 < deg q (t, u)
    · refine (congrArg₂ (fun a b => prod (𝕜 := K) (m : ℤ) a b) (ite_eq_left h) (dite_eq_left h')).trans ?_
      rcases hm.eq_or_lt with rfl | hm
      · exact ((ext_hasOPE p q Ψ).one (.inl ⟨(r, s), h⟩) (.inr ⟨(t, u), h'⟩)).trans (zero_smul K _)
      · exact (ext_hasOPE p q Ψ).ge_two (.inl ⟨(r, s), h⟩) (.inr ⟨(t, u), h'⟩) m (by omega)
    · rw [show ghostC p q Ψ t u = 0 from dite_eq_right h', map_zero]
  · rw [show hatC p q Ψ r s = 0 from ite_eq_right h, map_zero, LinearMap.zero_apply]

/-- **The products of a ghost** `c` **with a hatted current**:
`c^{tu}₍₀₎Ê_rs = (-1)^{|r|+|s|} (δ_rt c^{su} - (-1)^{(|r|+|s|)(|t|+|r|)} δ_su c^{tr})`. -/
theorem ghostC_hatC {r s t u : Row n I} (h : deg q (r, s) ≤ 0) (h' : 0 < deg q (t, u)) :
    prod (𝕜 := K) 0 (ghostC p q Ψ t u) (hatC p q Ψ r s) = sgn K (rowParity p r + rowParity p s) •
      ((if r = t then ghostC p q Ψ s u else 0) -
        Parity.koszulSign K (rowParity p r + rowParity p s) (rowParity p t + rowParity p r) •
          (if s = u then ghostC p q Ψ t r else 0)) := by
  have h1 := VertexAlgebraTools.simple_symm (hatC_homog p q Ψ r s) (ghostC_homog p q Ψ t u)
    (fun m hm => hatC_ghostC_pos p q Ψ r s t u hm) 0
  rw [Nat.cast_zero, ite_eq_left rfl, hatC_ghostC p q Ψ h h', smul_smul, ← neg_smul] at h1
  rw [h1]
  congr 1
  cases rowParity p r <;> cases rowParity p s <;> cases rowParity p t <;> cases rowParity p u <;> simp [sgn]

/-- The normal ordered products of a current and a ghost in the two orders differ by a derivative. -/
theorem hatC_ghostC_swap {r s t u : Row n I} : hatC p q Ψ r s ⊙ ghostC p q Ψ t u =
    Parity.koszulSign K (rowParity p r + rowParity p s) (rowParity p t + rowParity p u + .odd) •
      ghostC p q Ψ t u ⊙ hatC p q Ψ r s + ∂ (prod (𝕜 := K) 0 (hatC p q Ψ r s) (ghostC p q Ψ t u)) := by
  have h := VertexAlgebraTools.comm_one (hatC_homog p q Ψ r s) (ghostC_homog p q Ψ t u)
    (fun m hm => hatC_ghostC_pos p q Ψ r s t u hm) (-1) (-1) (vac (𝕜 := K))
  rwa [prod_vac_neg_one, prod_vac_neg_one, show (-1 : ℤ) + -1 = -2 by norm_num, prod_neg_two_vac] at h

/-! ### Currents and ghosts with natural numbers as indices -/

/-- The hatted current `Ê_ij` in the complex for two rows of the block, and zero if `i` or `j` is not smaller than
`n`. -/
def currB (i j : ℕ) : HookComplex p q Ψ := toComplex p q Ψ (entC p q Ψ i j)

/-- The hatted current `Ê_ia` in the complex for a row `i` of the block and `a ∈ I`. -/
def currR (i : ℕ) (a : I) : HookComplex p q Ψ := toComplex p q Ψ (entR p q Ψ i a)

/-- The hatted current `Ê_ai` in the complex for a row `i` of the block and `a ∈ I`. -/
def currL (a : I) (i : ℕ) : HookComplex p q Ψ := toComplex p q Ψ (entL p q Ψ a i)

/-- The hatted current `Ê_ab` of `𝔤𝔩(M|L)` in the complex. -/
def currA (a b : I) : HookComplex p q Ψ := toComplex p q Ψ (innerCurr p q Ψ (a, b))

/-- The ghost `c^{ij}` for two rows of the block, and zero if `i` or `j` is not smaller than `n`. -/
def ghostB (i j : ℕ) : HookComplex p q Ψ :=
  if h : i < n ∧ j < n then ghostC p q Ψ (.inl ⟨i, h.1⟩) (.inl ⟨j, h.2⟩) else 0

/-- The ghost `c^{ia}` for a row `i` of the block and `a ∈ I`. -/
def ghostR (i : ℕ) (a : I) : HookComplex p q Ψ := if h : i < n then ghostC p q Ψ (.inl ⟨i, h⟩) (.inr a) else 0

/-- The ghost `c^{ai}` for a row `i` of the block and `a ∈ I`. -/
def ghostL (a : I) (i : ℕ) : HookComplex p q Ψ := if h : i < n then ghostC p q Ψ (.inr a) (.inl ⟨i, h⟩) else 0

section Values

variable {i j : ℕ}

/-- The current `currB i j` for two rows that exist. -/
theorem currB_eq (hi : i < n) (hj : j < n) : currB p q Ψ i j = hatC p q Ψ (.inl ⟨i, hi⟩) (.inl ⟨j, hj⟩) := by
  rw [currB, entC, dite_eq_left ⟨hi, hj⟩, toComplex_neg]

/-- The current `currR i a` for a row that exists. -/
theorem currR_eq (hi : i < n) (a : I) : currR p q Ψ i a = hatC p q Ψ (.inl ⟨i, hi⟩) (.inr a) := by
  rw [currR, entR, dite_eq_left hi, toComplex_neg]

/-- The current `currL a i` for a row that exists. -/
theorem currL_eq (a : I) (hi : i < n) : currL p q Ψ a i = hatC p q Ψ (.inr a) (.inl ⟨i, hi⟩) := by
  rw [currL, entL, dite_eq_left hi, toComplex_neg]

/-- The current `currA a b` is a hatted current. -/
theorem currA_eq (a b : I) : currA p q Ψ a b = hatC p q Ψ (.inr a) (.inr b) := toComplex_neg p q Ψ _ _

/-- The ghost `ghostB i j` for two rows that exist. -/
theorem ghostB_eq (hi : i < n) (hj : j < n) : ghostB p q Ψ i j = ghostC p q Ψ (.inl ⟨i, hi⟩) (.inl ⟨j, hj⟩) :=
  dite_eq_left ⟨hi, hj⟩

/-- The ghost `ghostR i a` for a row that exists. -/
theorem ghostR_eq (hi : i < n) (a : I) : ghostR p q Ψ i a = ghostC p q Ψ (.inl ⟨i, hi⟩) (.inr a) := dite_eq_left hi

/-- The ghost `ghostL a i` for a row that exists. -/
theorem ghostL_eq (a : I) (hi : i < n) : ghostL p q Ψ a i = ghostC p q Ψ (.inr a) (.inl ⟨i, hi⟩) := dite_eq_left hi

/-- `Ê_ij` vanishes for `i < j` and for rows that do not exist. -/
theorem currB_eq_zero (h : i < j ∨ n ≤ i) : currB p q Ψ i j = 0 := by
  by_cases h1 : i < n ∧ j < n
  · rw [currB_eq p q Ψ h1.1 h1.2]
    refine ite_eq_right fun h2 => ?_
    change ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) ≤ 0 at h2
    omega
  · rw [currB, entC, dite_eq_right h1, map_zero]

/-- `Ê_ia` vanishes for `i < q` and for rows that do not exist. -/
theorem currR_eq_zero (a : I) (h : i < q ∨ n ≤ i) : currR p q Ψ i a = 0 := by
  by_cases h1 : i < n
  · rw [currR_eq p q Ψ h1]
    refine ite_eq_right fun h2 => ?_
    change ((q : ℕ) : ℤ) - ((i : ℕ) : ℤ) ≤ 0 at h2
    omega
  · rw [currR, entR, dite_eq_right h1, map_zero]

/-- `Ê_ai` vanishes for `i > q`. -/
theorem currL_eq_zero (a : I) (h : (q : ℕ) < i) : currL p q Ψ a i = 0 := by
  by_cases h1 : i < n
  · rw [currL_eq p q Ψ a h1]
    refine ite_eq_right fun h2 => ?_
    change ((i : ℕ) : ℤ) - ((q : ℕ) : ℤ) ≤ 0 at h2
    omega
  · rw [currL, entL, dite_eq_right h1, map_zero]

/-- `c^{ij}` vanishes for `j ≤ i` and for rows that do not exist. -/
theorem ghostB_eq_zero (h : j ≤ i ∨ n ≤ j) : ghostB p q Ψ i j = 0 := by
  by_cases h1 : i < n ∧ j < n
  · rw [ghostB_eq p q Ψ h1.1 h1.2]
    refine dite_eq_right fun h2 => ?_
    change 0 < ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) at h2
    omega
  · exact dite_eq_right h1

/-- `c^{ia}` vanishes for `i ≥ q`. -/
theorem ghostR_eq_zero (a : I) (h : (q : ℕ) ≤ i) : ghostR p q Ψ i a = 0 := by
  by_cases h1 : i < n
  · rw [ghostR_eq p q Ψ h1]
    refine dite_eq_right fun h2 => ?_
    change 0 < ((q : ℕ) : ℤ) - ((i : ℕ) : ℤ) at h2
    omega
  · exact dite_eq_right h1

/-- `c^{ai}` vanishes for `i ≤ q` and for rows that do not exist. -/
theorem ghostL_eq_zero (a : I) (h : i ≤ q ∨ n ≤ i) : ghostL p q Ψ a i = 0 := by
  by_cases h1 : i < n
  · rw [ghostL_eq p q Ψ a h1]
    refine dite_eq_right fun h2 => ?_
    change 0 < ((i : ℕ) : ℤ) - ((q : ℕ) : ℤ) at h2
    omega
  · exact dite_eq_right h1

end Values

end W1Infinity.BRST.Hook.Closed
