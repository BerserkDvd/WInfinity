module

public import RectangularW.Reduction.Basic

import VertexAlgebraTools.GeneralLinear.TraceForm
import Mathlib.Tactic.Ring

/-!
# The operator products of the hatted currents and the ghosts `c`

In the BRST complex `V^Ψ(𝔤) ⊗ ghosts(𝔪)` every matrix unit `x` has the hatted current
`Ê_x = E_x + (-1)^{|x|} ∑_i b_{[x,i]} c^i` (`hat`). Let `𝔭` be the subalgebra of the matrix units of degree `≤ 0`, and
let `d` be the superdimension of `I`.

* `hat_hasOPE`: the hatted currents of `𝔭` have the operator products `negOPE p L Ψ`,

      Ê_x(z)Ê_y(w) ~ k(x,y)/(z-w)² + Ê_{[x,y]}(w)/(z-w).

  The form `k` is `columnForm`: it is `(Ψ - d) str(xy) + str(x) str(y)` for two matrix units whose four indices belong
  to the same column, and zero otherwise. So there is a homomorphism `toComplex p L Ψ` from the affine algebra
  `NegAlgebra p L Ψ` of `𝔭` to the complex that maps the generators to the hatted currents.
* `extOPE`, `ext_hasOPE`: the operator products of the hatted currents of `𝔭` and of the ghosts `c`. The ghosts `c`
  transform in the representation of `𝔭` that is dual to `𝔤/𝔭`.
* `hat_one`: for two arbitrary matrix units `Ê_x₍₁₎Ê_y` is the multiple `hatForm x y` of the vacuum. This number is
  `(Ψ - (|deg x| + 1) d) str(xy) + str(x) str(y)`, where the second term is present only if the first indices of `x` and
  `y` belong to the same column.

For calculations the generators are also written with two rows `r`, `s` as indices: `negE r s` is the generator `Ê_rs`
of `NegAlgebra p L Ψ`, and `hatC r s` and `ghostC r s` are the hatted current `Ê_rs` and the ghost `c^{rs}` in the
complex. These vectors are zero if the degree of `E_rs` has the wrong sign. Their products are `negE_zero`, `negE_one`,
`negE_ge_two` and `hatC_ghostC`. With natural numbers `n`, `i` as columns one has the blocks

    E^{ni}_{ab} = Ê_{(n,a),(i,b)}   (`blockE`),        c^{in}_{ab} = c^{(i,b),(n,a)}   (`blockC`).

They are zero for columns that do not exist. The blocks `E^{nk}` and `E^{lj}` commute for `l < k` (`blockE_blockE`), and
`blockE_blockC` are the products of the hatted currents and the ghosts for even `I`.

*Proof.* The matrix units of positive degree are a basis of the module `𝔤/𝔭` of `𝔭`, and the second term of `Ê_x` is
the ghost current of this module. So the complex is a special case of the general construction of hatted currents in
`VertexAlgebraTools.BRST.DrinfeldSokolovCurrents` (`rectData`). It gives the simple poles, and the double poles up to
the calculation of the supertrace of `ad x ad y` on `𝔤/𝔭`. This calculation is done in
`VertexAlgebraTools.GeneralLinear.TraceForm`. For `x = E_rs` the supertrace is `N str(xy) - str(x) str(y)`, where the
second term is present only for different columns, and where `N` is the superdimension of the space of the rows on one
side of both columns `col r` and `col s`. The other rows are those in the `|deg x| + 1` columns from `col r` to `col s`,
so `N = (L - |deg x| - 1) d`, and the form `(Ψ - Ld) str(xy) + str(x) str(y)` of the level `Ψ` is replaced by `hatForm`.
-/

@[expose] public section

noncomputable section

namespace RectangularW.Reduction

open VertexAlgebraTools VertexSuperAlgebra LinearOPE
open GeneralLinear (gl glForm glCurrents)
open DrinfeldSokolov (HatData posTrace posTrace_gl)

variable {I : Type*} [Fintype I] [DecidableEq I] {𝕜 : Type*} [CommRing 𝕜]

/-! ### The form -/

section Form

variable (p : I → Parity) (L : ℕ) (Ψ : 𝕜)

/-- **The form of the hatted currents** for two matrix units `x` and `y`: the number
`(Ψ - (|deg x| + 1) d) str(xy) + str(x) str(y)`, where `d` is the superdimension of `I`, and where the second term is
present only if the first indices of `x` and `y` belong to the same column. -/
def hatForm (x y : Row L I × Row L I) : 𝕜 :=
  (Ψ - ((deg x).natAbs + 1) * sdim 𝕜 p) * strForm (rowParity p L) x y +
    if x.1.1 = y.1.1 then strace (rowParity p L) x * strace (rowParity p L) y else 0

/-- The number `hatForm x y` is the sum of the form `(Ψ - Ld) str(xy) + str(x) str(y)` of the level `Ψ` and of the
supertrace of `ad x ad y` on the matrix units of positive degree, where only the components of positive degree of the
intermediate vectors are taken (`DrinfeldSokolov.posTrace`). -/
theorem glForm_add_posTrace (x y : Row L I × Row L I) :
    (glForm 𝕜 (rowParity p L) (Ψ - sdim 𝕜 (rowParity p L)) 1).B x y + posTrace (gl 𝕜 (rowParity p L)) deg x y =
      hatForm p L Ψ x y := by
  have h1 := posTrace_gl (𝕜 := 𝕜) (p := rowParity p L) (fun r => ((r.1 : ℕ) : ℤ)) x y
  simp only [Nat.cast_lt, Nat.cast_inj, Fin.val_inj] at h1
  -- the rows in the columns between those of `x`, and the rows on one side of both columns of `x`
  have h2 : ((deg x).natAbs + 1 : 𝕜) * sdim 𝕜 p =
      ∑ r : Row L I, if r.1 ∈ Finset.uIcc x.1.1 x.2.1 then sgn 𝕜 (p r.2) else 0 := by
    rw [sum_columns, Finset.filter_univ_mem, Fin.card_uIcc, Nat.cast_add_one]
    rfl
  have h3 : sdim 𝕜 (rowParity p L) = (∑ r : Row L I, if ((x.1.1 : ℕ) < r.1 ∧ (x.2.1 : ℕ) < r.1) ∨
      ((r.1 : ℕ) < x.1.1 ∧ (r.1 : ℕ) < x.2.1) then sgn 𝕜 (p r.2) else 0) + ((deg x).natAbs + 1) * sdim 𝕜 p := by
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Finset.mem_uIcc', Fin.le_def]
    split_ifs <;> first | omega | simp
  change (Ψ - _) * _ + 1 * (_ * _) + _ = _
  rw [h3, hatForm]
  refine (congrArg _ h1).trans ?_
  split_ifs <;> ring

/-- **The form of the hatted currents** of two matrix units of degree `≤ 0` is `columnForm`. -/
theorem hatForm_eq_columnForm {x y : Row L I × Row L I} (hx : deg x ≤ 0) (hy : deg y ≤ 0) :
    hatForm p L Ψ x y = columnForm p L Ψ x y := by
  rw [hatForm, columnForm]
  by_cases h : deg x = 0 ∧ deg y = 0
  · obtain ⟨h1, h2⟩ := h
    by_cases h3 : x.1.1 = y.1.1
    · simp [h1, h2, h3]
    · -- two matrix units in different columns
      have h4 : (strForm (rowParity p L) x y : 𝕜) = 0 := ite_eq_right fun h4 => h3 (Fin.ext (by
        unfold deg at h2; rw [h4.2]; omega))
      simp [h3, h4]
  · have h1 : (strForm (rowParity p L) x y : 𝕜) = 0 := strForm_eq_zero p (by omega)
    have h2 : (strace (rowParity p L) x * strace (rowParity p L) y : 𝕜) = 0 := by
      rcases not_and_or.mp h with h | h
      · rw [strace_eq_zero p h, zero_mul]
      · rw [strace_eq_zero p h, mul_zero]
    simp [h1, h2]

/-- The form of the hatted currents for a matrix unit `a` of positive degree and a matrix unit `E_rs` of degree `≤ 0`.
It is zero except for `a = E_sr`. Then it is `(-1)^{|s|} (Ψ - (col r - col s + 1) d)`. Here `(col r - col s + 1) d` is
the superdimension of the space of the rows in the columns from `col s` to `col r`. -/
theorem hatForm_pos {r s : Row L I} (h : deg (r, s) ≤ 0) (a : Pos L I) : hatForm p L Ψ a.1 (r, s) =
    if a.1 = (s, r) then sgn 𝕜 (p s.2) * (Ψ - ((r.1 : ℕ) - (s.1 : ℕ) + 1) * sdim 𝕜 p) else 0 := by
  rw [hatForm, strace_eq_zero p a.2.ne', zero_mul, ite_self, add_zero]
  by_cases h1 : a.1 = (s, r)
  · have h2 : ((deg (s, r)).natAbs : 𝕜) = (r.1 : ℕ) - (s.1 : ℕ) := by
      unfold deg at h ⊢
      rw [Nat.cast_natAbs, abs_of_nonneg (by dsimp only at h ⊢; omega)]
      push_cast
      rfl
    rw [ite_eq_left h1, h1, h2, strForm, ite_eq_left ⟨rfl, rfl⟩, mul_comm]
  · rw [ite_eq_right h1, strForm, ite_eq_right fun h2 => h1 (Prod.ext h2.2 h2.1), mul_zero]

end Form

/-! ### The operator products of the hatted currents -/

variable [Algebra ℚ 𝕜] (p : I → Parity) (L : ℕ) (Ψ : 𝕜)

/-- The currents and the ghosts in the BRST complex as an instance of the general construction of hatted currents in
`VertexAlgebraTools.BRST.DrinfeldSokolovCurrents`. By definition the hatted currents of this instance are the vectors
`hat p L Ψ x`. -/
def rectData : HatData (glForm 𝕜 (rowParity p L) (Ψ - sdim 𝕜 (rowParity p L)) 1) deg (fun _ _ _ => deg_of_ne_zero p)
    (RectComplex p L Ψ) where
  F := rectGhosts p L Ψ
  Y := glCurrents (rectCurr_hasOPE p L Ψ)
  bY := b_rectCurr p L Ψ
  cY := c_rectCurr p L Ψ

/-- **The double poles of the hatted currents** for two arbitrary matrix units: `Ê_x₍₁₎Ê_y` is the multiple
`hatForm x y` of the vacuum. -/
theorem hat_one (x y : Row L I × Row L I) :
    prod (𝕜 := 𝕜) 1 (hat p L Ψ x) (hat p L Ψ y) = hatForm p L Ψ x y • vac (𝕜 := 𝕜) := by
  rw [← glForm_add_posTrace]
  exact ((rectData p L Ψ).hat_pos x y 1 le_rfl).trans (ite_eq_left rfl)

/-- **The operator products of the hatted currents** of the matrix units of degree `≤ 0` are those of the list `negOPE`.
The brackets are those of `𝔭`, and the form is `columnForm`. -/
theorem hat_hasOPE : HasOPE (negOPE p L Ψ) fun x : Neg L I => hat p L Ψ x.1 where
  homog x := (rectData p L Ψ).hat_par x.1
  zero x y := by
    rw [linComb_negOPE p L Ψ x y (hat p L Ψ), show (negOPE p L Ψ).simple x y = 0 from rfl, zero_smul, add_zero]
    exact ((rectData p L Ψ).hat_zero x.2 y.2).trans (GeneralLinear.sum_bracket 𝕜 (rowParity p L) x.1 y.1 _)
  one x y := (hat_one p L Ψ x.1 y.1).trans (congrArg (· • _) (hatForm_eq_columnForm p L Ψ x.2 y.2))
  ge_two x y m hm := by
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
    exact ((rectData p L Ψ).hat_pos x.1 y.1 k (by omega)).trans (ite_eq_right (by omega))

/-- **The homomorphism from the affine algebra of `𝔭` to the complex** that maps the generators to the hatted
currents. -/
def toComplex : VertexAlgHom 𝕜 (NegAlgebra p L Ψ) (RectComplex p L Ψ) := (hat_hasOPE p L Ψ).lift

/-! ### The ghosts `c` -/

omit [Algebra ℚ 𝕜] in
/-- The coefficients in the products of the hatted currents and the ghosts preserve the parity. -/
private theorem ghost_par {x : Neg L I} {a i : Pos L I} (h : (gl 𝕜 (rowParity p L)).f x.1 i.1 a.1 ≠ 0) :
    (posLie 𝕜 p L).ghostPar i = (negOPE p L Ψ).par x + (posLie 𝕜 p L).ghostPar a := by
  have h1 := (gl 𝕜 (rowParity p L)).hom _ _ _ h
  change (gl 𝕜 (rowParity p L)).par i.1 + Parity.odd = (gl 𝕜 (rowParity p L)).par x.1 +
    ((gl 𝕜 (rowParity p L)).par a.1 + Parity.odd)
  rw [h1]
  cases (gl 𝕜 (rowParity p L)).par x.1 <;> cases (gl 𝕜 (rowParity p L)).par i.1 <;> rfl

/-- **The operator products of the hatted currents `Ê_x`, `x ∈ 𝔭`, and of the ghosts `c^a`, `a ∈ 𝔪`.** The ghosts have
regular products with each other, and `Ê_x₍₀₎c^a = -(-1)^{|x||a|} ∑_i f_xi^a c^i`, where `i` runs over `𝔪` and where
`f_xi^a` is the coefficient of `E_a` in `[E_x, E_i]`. So the ghosts `c` transform in the representation of `𝔭` that is
dual to `𝔤/𝔭`. -/
def extOPE : LinearOPE 𝕜 (Neg L I ⊕ Pos L I) where
  par := Sum.elim (negOPE p L Ψ).par (posLie 𝕜 p L).ghostPar
  lin
    | .inl x, .inl y => ((negOPE p L Ψ).lin x y).mapDomain .inl
    | .inl x, .inr a => Finsupp.equivFunOnFinite.symm fun i => i.elim (fun _ => 0) fun i =>
        -(Parity.koszulSign 𝕜 ((negOPE p L Ψ).par x) ((posLie 𝕜 p L).par a) *
          (gl 𝕜 (rowParity p L)).f x.1 i.1 a.1)
    | .inr a, .inl x => Finsupp.equivFunOnFinite.symm fun i => i.elim (fun _ => 0) fun i =>
        sgn 𝕜 ((negOPE p L Ψ).par x) * (gl 𝕜 (rowParity p L)).f x.1 i.1 a.1
    | .inr _, .inr _ => 0
  simple _ _ := 0
  double
    | .inl x, .inl y => (negOPE p L Ψ).double x y
    | _, _ => 0
  lin_par x y z hz := by
    classical
    rcases x with x | a <;> rcases y with y | b
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hz)
      exact (negOPE p L Ψ).lin_par x y w hw
    · rcases z with z | i
      · exact absurd rfl (Finsupp.mem_support_iff.mp hz)
      · exact ghost_par p L Ψ fun h => Finsupp.mem_support_iff.mp hz <| by
          change -(_ * _) = (0 : 𝕜)
          rw [h, mul_zero, neg_zero]
    · rcases z with z | i
      · exact absurd rfl (Finsupp.mem_support_iff.mp hz)
      · refine (ghost_par p L Ψ fun h => Finsupp.mem_support_iff.mp hz <| ?_).trans (Parity.add_comm _ _)
        change _ * _ = (0 : 𝕜)
        rw [h, mul_zero]
    · exact absurd rfl (Finsupp.mem_support_iff.mp hz)
  simple_par _ _ _ := rfl
  double_par x y h := by
    rcases x with x | a <;> rcases y with y | b
    · exact (negOPE p L Ψ).double_par x y h
    · rfl
    · rfl
    · rfl

omit [DecidableEq I] [Algebra ℚ 𝕜] in
/-- A combination of the hatted currents and the ghosts that contains only ghosts. -/
private theorem linComb_ghost {M : Type*} [AddCommGroup M] [Module 𝕜 M] (u : Pos L I → 𝕜) (v : Neg L I → M)
    (w : Pos L I → M) : Finsupp.linearCombination 𝕜 (Sum.elim v w)
      (Finsupp.equivFunOnFinite.symm fun i : Neg L I ⊕ Pos L I => i.elim (fun _ => 0) u) = ∑ i, u i • w i := by
  rw [linComb_univ, Fintype.sum_sum_type]
  simp

/-- **The hatted currents of `𝔭` and the ghosts `c`** in the BRST complex have the operator products `extOPE`. -/
theorem ext_hasOPE : HasOPE (extOPE p L Ψ) (Sum.elim (fun x : Neg L I => hat p L Ψ x.1) (rectGhosts p L Ψ).c) where
  homog := by
    rintro (x | a)
    · exact (hat_hasOPE p L Ψ).homog x
    · exact (rectGhosts p L Ψ).c_par a
  zero := by
    rintro (x | a) (y | b)
    · refine ((hat_hasOPE p L Ψ).zero x y).trans ?_
      change _ = Finsupp.linearCombination 𝕜 _ (Finsupp.mapDomain _ _) + _
      rw [Finsupp.linearCombination_mapDomain]
      rfl
    · refine ((rectData p L Ψ).hat_c x.1 b 0).trans ?_
      change _ = Finsupp.linearCombination 𝕜 _ (Finsupp.equivFunOnFinite.symm _) + (0 : 𝕜) • _
      rw [ite_eq_left rfl, zero_smul, add_zero, linComb_ghost, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, neg_mul]
      rfl
    · refine ((rectData p L Ψ).c_hat y.1 a 0).trans ?_
      change _ = Finsupp.linearCombination 𝕜 _ (Finsupp.equivFunOnFinite.symm _) + (0 : 𝕜) • _
      rw [ite_eq_left rfl, zero_smul, add_zero, linComb_ghost, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, sgn_eq]
      rfl
    · refine ((rectGhosts p L Ψ).cc a b 0).trans ?_
      change _ = Finsupp.linearCombination 𝕜 _ 0 + (0 : 𝕜) • _
      rw [map_zero, zero_smul, add_zero]
  one := by
    rintro (x | a) (y | b)
    · exact (hat_hasOPE p L Ψ).one x y
    · exact ((rectData p L Ψ).hat_c x.1 b 1).trans (zero_smul 𝕜 _).symm
    · exact ((rectData p L Ψ).c_hat y.1 a 1).trans (zero_smul 𝕜 _).symm
    · exact ((rectGhosts p L Ψ).cc a b 1).trans (zero_smul 𝕜 _).symm
  ge_two := by
    rintro (x | a) (y | b) m hm
    · exact (hat_hasOPE p L Ψ).ge_two x y m hm
    all_goals obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
    · exact ((rectData p L Ψ).hat_c x.1 b k).trans (ite_eq_right (by omega))
    · exact ((rectData p L Ψ).c_hat y.1 a k).trans (ite_eq_right (by omega))
    · exact (rectGhosts p L Ψ).cc a b k

/-! ### The generators with two rows as indices -/

/-- The generator `Ê_rs` of the affine algebra of `𝔭`. It is zero if the degree of `E_rs` is positive. -/
def negE (r s : Row L I) : NegAlgebra p L Ψ := if h : deg (r, s) ≤ 0 then Voa.gen _ ⟨(r, s), h⟩ else 0

/-- The hatted current `Ê_rs` in the complex for a matrix unit of degree `≤ 0`, and zero otherwise. -/
def hatC (r s : Row L I) : RectComplex p L Ψ := if deg (r, s) ≤ 0 then hat p L Ψ (r, s) else 0

/-- The ghost `c^{rs}` in the complex for a matrix unit of positive degree, and zero otherwise. -/
def ghostC (r s : Row L I) : RectComplex p L Ψ :=
  if h : 0 < deg (r, s) then (rectGhosts p L Ψ).c ⟨(r, s), h⟩ else 0

omit [Algebra ℚ 𝕜] in
/-- For a matrix unit in `𝔭` the vector `negE` is a generator. -/
theorem negE_eq (x : Neg L I) : negE p L Ψ x.1.1 x.1.2 = Voa.gen (negOPE p L Ψ) x := dite_eq_left x.2

/-- The ghost `c^a` for `a = E_rs` is `ghostC r s`. -/
theorem ghostC_eq (a : Pos L I) : ghostC p L Ψ a.1.1 a.1.2 = (rectGhosts p L Ψ).c a := dite_eq_left a.2

/-- The vector `ghostC r s` is zero if the degree of `E_rs` is not positive. -/
theorem ghostC_eq_zero {r s : Row L I} (h : ¬ 0 < deg (r, s)) : ghostC p L Ψ r s = 0 := dite_eq_right h

/-- The image of the generator `Ê_rs` in the complex is the hatted current. -/
theorem toComplex_negE (r s : Row L I) : toComplex p L Ψ (negE p L Ψ r s) = hatC p L Ψ r s := by
  unfold negE hatC
  split_ifs with h
  · exact (hat_hasOPE p L Ψ).lift_gen ⟨(r, s), h⟩
  · exact map_zero _

/-- The generator `Ê_rs` of the affine algebra of `𝔭` has the parity `|r| + |s|`. -/
theorem negE_homog (r s : Row L I) : proj (𝕜 := 𝕜) (p r.2 + p s.2) (negE p L Ψ r s) = negE p L Ψ r s := by
  unfold negE
  split_ifs with h
  · exact Voa.gen_homog (negOPE p L Ψ) ⟨(r, s), h⟩
  · exact map_zero _

/-- The ghost `c^{rs}` has the parity `|r| + |s| + 1`. -/
theorem ghostC_homog (r s : Row L I) :
    proj (𝕜 := 𝕜) (p r.2 + p s.2 + .odd) (ghostC p L Ψ r s) = ghostC p L Ψ r s := by
  unfold ghostC
  split_ifs with h
  · exact (rectGhosts p L Ψ).c_par ⟨(r, s), h⟩
  · exact map_zero _

/-- **The simple poles** in the products of the generators of the affine algebra of `𝔭`, for two matrix units of degree
`≤ 0`: `Ê_rs₍₀₎Ê_tu = δ_st Ê_ru - (-1)^{(|r|+|s|)(|t|+|u|)} δ_ur Ê_ts`. -/
theorem negE_zero {r s t u : Row L I} (h : deg (r, s) ≤ 0) (h' : deg (t, u) ≤ 0) :
    prod (𝕜 := 𝕜) 0 (negE p L Ψ r s) (negE p L Ψ t u) = (if s = t then negE p L Ψ r u else 0) -
      Parity.koszulSign 𝕜 (p r.2 + p s.2) (p t.2 + p u.2) • if u = r then negE p L Ψ t s else 0 := by
  rw [negE_eq p L Ψ ⟨(r, s), h⟩, negE_eq p L Ψ ⟨(t, u), h'⟩, (gen_hasOPE (negOPE p L Ψ)).zero,
    show (negOPE p L Ψ).simple _ _ = 0 from rfl, zero_smul, add_zero]
  exact (congrArg (fun v => Finsupp.linearCombination 𝕜 v _) (funext fun z => (negE_eq p L Ψ z).symm)).trans
    (linComb_negOPE p L Ψ ⟨(r, s), h⟩ ⟨(t, u), h'⟩ fun z => negE p L Ψ z.1 z.2)

/-- **The double poles** in the products of the generators of the affine algebra of `𝔭`, for two matrix units of degree
`≤ 0`. They are given by the form `columnForm`. -/
theorem negE_one {r s t u : Row L I} (h : deg (r, s) ≤ 0) (h' : deg (t, u) ≤ 0) :
    prod (𝕜 := 𝕜) 1 (negE p L Ψ r s) (negE p L Ψ t u) = columnForm p L Ψ (r, s) (t, u) • vac (𝕜 := 𝕜) := by
  rw [negE_eq p L Ψ ⟨(r, s), h⟩, negE_eq p L Ψ ⟨(t, u), h'⟩, (gen_hasOPE (negOPE p L Ψ)).one]
  rfl

/-- There are no higher poles in the products of the generators of the affine algebra of `𝔭`. -/
theorem negE_ge_two (r s t u : Row L I) {m : ℤ} (hm : 2 ≤ m) :
    prod (𝕜 := 𝕜) m (negE p L Ψ r s) (negE p L Ψ t u) = 0 := by
  unfold negE
  split_ifs
  · exact (gen_hasOPE (negOPE p L Ψ)).ge_two _ _ _ hm
  · rw [map_zero]
  · rw [map_zero, LinearMap.zero_apply]
  · rw [map_zero]

/-- A sum over the ghosts `c^a`, `a ∈ 𝔪`, as a sum over all matrix units. -/
theorem sum_ghostC {M : Type*} [AddCommMonoid M] (u : Row L I × Row L I → RectComplex p L Ψ → M)
    (hu : ∀ x, u x 0 = 0) :
    ∑ a : Pos L I, u a.1 ((rectGhosts p L Ψ).c a) = ∑ x, u x (ghostC p L Ψ x.1 x.2) := by
  refine (Finset.sum_congr rfl fun a _ => by rw [← ghostC_eq p L Ψ a]).trans
    (sum_pos (fun x => u x (ghostC p L Ψ x.1 x.2)) fun x hx => ?_)
  rw [ghostC_eq_zero p L Ψ hx, hu]

/-- The sum of the ghosts `c^i`, `i ∈ 𝔪`, with the coefficients of `E_ru` in the brackets `[E_e, E_i]`. -/
theorem sum_bracket_ghostC (e : Row L I × Row L I) (r u : Row L I) :
    ∑ i : Pos L I, (gl 𝕜 (rowParity p L)).f e i.1 (r, u) • (rectGhosts p L Ψ).c i =
      (if e.1 = r then ghostC p L Ψ e.2 u else 0) - if e.2 = u then
        Parity.koszulSign 𝕜 (p e.1.2 + p e.2.2) (p r.2 + p e.1.2) • ghostC p L Ψ r e.1 else 0 := by
  obtain ⟨j, k⟩ := e
  have h1 : ∑ x : Row L I × Row L I, GeneralLinear.matrixUnitMul 𝕜 (j, k) x (r, u) • ghostC p L Ψ x.1 x.2 =
      if j = r then ghostC p L Ψ k u else 0 := by
    rw [Finset.sum_eq_single (k, u)]
    · by_cases h : j = r <;> simp [GeneralLinear.matrixUnitMul, h]
    · intro x _ hx
      rw [GeneralLinear.matrixUnitMul, ite_eq_right fun h => hx (Prod.ext h.1.symm h.2.2), zero_smul]
    · exact fun h => absurd (Finset.mem_univ _) h
  have h2 : ∑ x : Row L I × Row L I, (glSign 𝕜 (rowParity p L) (j, k) x *
      GeneralLinear.matrixUnitMul 𝕜 x (j, k) (r, u)) • ghostC p L Ψ x.1 x.2 = if k = u then
        Parity.koszulSign 𝕜 (p j.2 + p k.2) (p r.2 + p j.2) • ghostC p L Ψ r j else 0 := by
    rw [Finset.sum_eq_single (r, j)]
    · by_cases h : k = u
      · subst h
        simp only [GeneralLinear.matrixUnitMul, and_self, ite_true, mul_one]
        rfl
      · simp [GeneralLinear.matrixUnitMul, h]
    · intro x _ hx
      rw [GeneralLinear.matrixUnitMul, ite_eq_right fun h => hx (Prod.ext h.2.1 h.1), mul_zero, zero_smul]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [sum_ghostC p L Ψ (fun x w => (gl 𝕜 (rowParity p L)).f (j, k) x (r, u) • w) fun x => smul_zero _,
    ← h1, ← h2, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => sub_smul _ _ _

/-- **The products of a hatted current with a ghost** `c`. There is only a simple pole,

    Ê_rs₍₀₎c^{tu} = -(-1)^{(|r|+|s|)(|t|+|u|)} ( δ_rt c^{su} - (-1)^{(|r|+|s|)(|t|+|r|)} δ_su c^{tr} ). -/
theorem hatC_ghostC {r s t u : Row L I} (h : deg (r, s) ≤ 0) (h' : 0 < deg (t, u)) (m : ℕ) :
    prod (𝕜 := 𝕜) (m : ℤ) (hatC p L Ψ r s) (ghostC p L Ψ t u) = if m = 0 then
      -Parity.koszulSign 𝕜 (p r.2 + p s.2) (p t.2 + p u.2) • ((if r = t then ghostC p L Ψ s u else 0) -
        if s = u then Parity.koszulSign 𝕜 (p r.2 + p s.2) (p t.2 + p r.2) • ghostC p L Ψ t r else 0) else 0 := by
  rw [← sum_bracket_ghostC p L Ψ (r, s) t u, hatC, ite_eq_left h, ghostC_eq p L Ψ ⟨(t, u), h'⟩]
  exact (rectData p L Ψ).hat_c (r, s) ⟨(t, u), h'⟩ m

/-! ### Blocks with natural numbers as columns -/

/-- The entry `E^{ni}_{ab} = Ê_{(n,a),(i,b)}` of a block of generators of the affine algebra of `𝔭`, where the columns
`n` and `i` are natural numbers. It is zero unless `i ≤ n < L`. -/
def blockE (n i : ℕ) (a b : I) : NegAlgebra p L Ψ :=
  if h : n < L ∧ i < L then negE p L Ψ (⟨n, h.1⟩, a) (⟨i, h.2⟩, b) else 0

/-- The entry `c^{in}_{ab} = c^{(i,b),(n,a)}` of a block of ghosts in the complex, where the columns `i` and `n` are
natural numbers. It is zero unless `i < n < L`. -/
def blockC (i n : ℕ) (a b : I) : RectComplex p L Ψ :=
  if h : i < L ∧ n < L then ghostC p L Ψ (⟨i, h.1⟩, b) (⟨n, h.2⟩, a) else 0

omit [Algebra ℚ 𝕜] in
/-- The entries of a block of generators for two columns that exist. -/
theorem blockE_eq {n i : ℕ} (hn : n < L) (hi : i < L) (a b : I) :
    blockE p L Ψ n i a b = negE p L Ψ (⟨n, hn⟩, a) (⟨i, hi⟩, b) := dite_eq_left ⟨hn, hi⟩

/-- The entries of a block of ghosts for two columns that exist. -/
theorem blockC_eq {i n : ℕ} (hi : i < L) (hn : n < L) (a b : I) :
    blockC p L Ψ i n a b = ghostC p L Ψ (⟨i, hi⟩, b) (⟨n, hn⟩, a) := dite_eq_left ⟨hi, hn⟩

omit [Algebra ℚ 𝕜] in
/-- `E^{ni}` is zero for `n < i` and for `n ≥ L`. -/
theorem blockE_eq_zero {n i : ℕ} (h : n < i ∨ L ≤ n) (a b : I) : blockE p L Ψ n i a b = 0 := by
  unfold blockE negE
  split_ifs with h1 h2
  · unfold deg at h2; dsimp only at h2; omega
  · rfl
  · rfl

/-- `c^{in}` is zero for `n ≤ i` and for `n ≥ L`. -/
theorem blockC_eq_zero {i n : ℕ} (h : n ≤ i ∨ L ≤ n) (a b : I) : blockC p L Ψ i n a b = 0 := by
  unfold blockC
  split_ifs with h1
  · exact ghostC_eq_zero p L Ψ (by unfold deg; dsimp only; omega)
  · rfl

/-- The entry `E^{ni}_{ab}` has the parity `|a| + |b|`. -/
theorem blockE_homog (n i : ℕ) (a b : I) :
    proj (𝕜 := 𝕜) (p a + p b) (blockE p L Ψ n i a b) = blockE p L Ψ n i a b := by
  unfold blockE
  split_ifs with h
  · exact negE_homog p L Ψ (⟨n, h.1⟩, a) (⟨i, h.2⟩, b)
  · exact map_zero _

/-- The entry `c^{in}_{ab}` has the parity `|a| + |b| + 1`. -/
theorem blockC_homog (i n : ℕ) (a b : I) :
    proj (𝕜 := 𝕜) (p a + p b + .odd) (blockC p L Ψ i n a b) = blockC p L Ψ i n a b := by
  unfold blockC
  split_ifs with h
  · rw [Parity.add_comm (p a)]
    exact ghostC_homog p L Ψ (⟨i, h.1⟩, b) (⟨n, h.2⟩, a)
  · exact map_zero _

/-- **Blocks with different columns commute**: the products of `E^{nk}` and `E^{lj}`, `k ≤ n` and `j ≤ l`, are regular
if `l < k`. -/
theorem blockE_blockE {n k l j : ℕ} (h : l < k) (a b c d : I) (m : ℕ) :
    prod (𝕜 := 𝕜) (m : ℤ) (blockE p L Ψ n k a b) (blockE p L Ψ l j c d) = 0 := by
  by_cases h1 : k ≤ n ∧ n < L
  · by_cases h2 : j ≤ l
    · have h3 : deg ((⟨n, h1.2⟩, a), (⟨k, by omega⟩, b)) ≤ 0 := by unfold deg; dsimp only; omega
      have h4 : deg ((⟨l, by omega⟩, c), (⟨j, by omega⟩, d)) ≤ 0 := by unfold deg; dsimp only; omega
      rw [blockE_eq p L Ψ h1.2 (by omega), blockE_eq p L Ψ (by omega) (by omega)]
      rcases m with _ | _ | m
      · rw [Nat.cast_zero, negE_zero p L Ψ h3 h4, ite_eq_right fun e => ?_, ite_eq_right fun e => ?_, smul_zero,
          sub_zero]
        all_goals have := congrArg (fun r : Row L I => (r.1 : ℕ)) e; dsimp only at this; omega
      · rw [zero_add, Nat.cast_one, negE_one p L Ψ h3 h4, columnForm, ite_eq_right fun e => ?_, zero_smul]
        have := congrArg Fin.val e.2.2; dsimp only at this; omega
      · exact negE_ge_two p L Ψ _ _ _ _ (by push_cast; omega)
    · rw [blockE_eq_zero p L Ψ (n := l) (by omega), map_zero]
  · rw [blockE_eq_zero p L Ψ (n := n) (by omega), map_zero, LinearMap.zero_apply]

/-- **The products of a block of hatted currents with a block of ghosts**, if all elements of `I` are even. For
`k ≤ n < L` and `i < j < L` there is only a simple pole,

    E^{nk}_{ab}₍₀₎c^{ij}_{cd} = δ_{kj} δ_{bc} c^{in}_{ad} - δ_{ni} δ_{ad} c^{kj}_{cb}. -/
theorem blockE_blockC {n k i j : ℕ} (hk : k ≤ n) (hn : n < L) (hi : i < j) (hj : j < L) (a b c d : I) (m : ℕ) :
    prod (𝕜 := 𝕜) (m : ℤ) (toComplex (fun _ => .even) L Ψ (blockE _ L Ψ n k a b)) (blockC _ L Ψ i j c d) =
      if m = 0 then (if k = j ∧ b = c then blockC _ L Ψ i n a d else 0) -
        (if n = i ∧ a = d then blockC _ L Ψ k j c b else 0) else 0 := by
  rw [blockE_eq _ L Ψ hn (hk.trans_lt hn), toComplex_negE, blockC_eq _ L Ψ (hi.trans hj) hj,
    hatC_ghostC _ L Ψ (by unfold deg; dsimp only; omega) (by unfold deg; dsimp only; omega),
    blockC_eq _ L Ψ (hi.trans hj) hn, blockC_eq _ L Ψ (hk.trans_lt hn) hj]
  simp only [Parity.koszulSign_even_left, Parity.even_add, one_smul, neg_smul, neg_sub, Prod.mk.injEq, Fin.mk.injEq]

end RectangularW.Reduction
