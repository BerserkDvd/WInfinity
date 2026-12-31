module

public import VertexAlgebraTools.AffineAlgebras.FreeGhosts
public import VertexAlgebraTools.GeneralLinear.Definition
public import VertexAlgebraTools.BRST.RelativeCohomology
public import VertexAlgebraTools.BRST.DrinfeldSokolovCurrents

import Mathlib.Tactic.Ring

/-!
# The Drinfeld–Sokolov reduction for a nilpotent matrix with blocks of equal size

Let `I` be a finite set of indices with the parities `p a`, `a ∈ I`, and `L` a natural number. Place the basis vectors
of a vector space in a rectangle with `L` columns and one row for every `a ∈ I`, such that the nilpotent matrix `f`
below moves every vector to the next column. This picture is called the pyramid of `f`. So a row of the large matrices
is a pair `(i, a)` of a column `i = 0, …, L-1` of the rectangle and an index `a ∈ I` (`Row`). It has the parity `p a`.
This file defines the BRST complex of the quantum Drinfeld–Sokolov reduction of the affine vertex superalgebra of the
general linear superalgebra `𝔤` of these rows, for the nilpotent matrix

    f = ∑_{i, a} E_{(i+1,a),(i,a)},

which has one Jordan block of size `L` for every element of `I`. If `I` has `K` elements and all of them are even, then
`𝔤` is `𝔤𝔩_{KL}`. For the reduction of affine vertex superalgebras see Kac, Roan and Wakimoto, arXiv:math-ph/0302015,
§2.1, and for this nilpotent matrix Arakawa and Molev, arXiv:1403.1017.

The matrix unit `E_rs` has the degree `deg E_rs = col s - col r`, the difference of the columns of `s` and `r`. This is
one half of the grading that belongs to an `𝔰𝔩₂`-triple with the nilpotent element `f`. All degrees are integers, and
`f` has the degree `-1`.

* `Pos L I` are the matrix units of positive degree. They span a nilpotent subalgebra `𝔪` (`posLie`), and `character` is
  the character `x ↦ str(fx)` of `𝔪`. It has the value `(-1)^{|a|}` on `E_{(i,a),(i+1,a)}` and is zero on the other
  matrix units. So a sum over the rows with the values of the character has at most one term, that of the same index `a`
  in the next or in the preceding column (`sum_character_left`, `sum_character_right`, `sum_character_sub`).
* `RectComplex p L Ψ = V^Ψ(𝔤) ⊗ ghosts(𝔪)` is the BRST complex. The ghosts are pairs `b_a`, `c^a` for the matrix units
  `a` of `𝔪`, of the parity `|a| + 1`, with `c^a(z)b_e(w) ~ δ/(z-w)`. The ghost number is `1` for `c^a` and `-1` for
  `b_a`. The differential `Q` is the zero mode of

      ∑_a c^a (E_a + character a) + ½ ∑_{a,i,j} (-1)^{|a|} f_{ai}^j c^a b_j c^i,      [E_a, E_i] = ∑_j f_{ai}^j E_j,

  where the indices run over `𝔪` (`rectMatter`, and the general construction `MatterCurrents.Q`). In the notation
  of Kac, Roan and Wakimoto `φ_a = b_a` and `φ*_a = (-1)^{|a|} c^a`, and the ghost number is minus their charge. All
  degrees are integers, so there are no neutral fields.
* `rectCohomology p L Ψ m` is the cohomology in the ghost number `m`. In the ghost number zero it is a vertex
  superalgebra, the reduction `RectReduction p L Ψ`.
* `Neg L I` are the matrix units of degree `≤ 0`. They span a complementary subalgebra `𝔭`. `hat x` are the hatted
  currents `E_x + (-1)^{|x|} ∑_i b_{[x,i]} c^i`, where `i` runs over `𝔪` and only the part of `[x,i]` in `𝔪` is taken.
  For `x ∈ 𝔭` their operator products are those of a list `negOPE p L Ψ`: the brackets are those of `𝔭`, and the form is
  zero except for two matrix units whose four indices belong to the same column. This is proved in
  `RectangularW.Reduction.Hat`.

*The level.* Let `d` be the superdimension of `I`. The space of all rows has the superdimension `Ld` (`sdim_rowParity`),
and the currents of `V^Ψ(𝔤)` have the form `(Ψ - Ld) str(xy) + str(x) str(y)`. So `Ψ = 0` is the critical level. The
hatted currents of one column have the form `(Ψ - d) str(xy) + str(x) str(y)` (`columnForm`). For even `I` one has
`d = K`, and with `Ψ = α + K` this is the form `α tr(xy) + tr(x) tr(y)` of the currents in the matrix Miura operator.

The definitions make sense over every commutative `ℚ`-algebra `𝕜`.
-/

@[expose] public section

noncomputable section

namespace RectangularW.Reduction

open VertexAlgebraTools VertexSuperAlgebra LinearOPE
open GeneralLinear (gl glCurrents glBracket_apply)
open scoped TensorProduct

/-! ### Rows and columns -/

section Rows

variable {L : ℕ} {I : Type*}

/-- The rows of the large matrices: the pairs `(i, a)` of a column `i` and an index `a ∈ I`. -/
abbrev Row (L : ℕ) (I : Type*) : Type _ := Fin L × I

/-- The parity of the row `(i, a)` is the parity of `a`. -/
abbrev rowParity (p : I → Parity) (L : ℕ) (r : Row L I) : Parity := p r.2

/-- The degree `col s - col r` of the matrix unit `E_rs`. -/
def deg (x : Row L I × Row L I) : ℤ := ((x.2.1 : ℕ) : ℤ) - ((x.1.1 : ℕ) : ℤ)

variable (L I) in
/-- The matrix units of positive degree, a basis of the nilpotent subalgebra `𝔪`. -/
abbrev Pos : Type _ := {x : Row L I × Row L I // 0 < deg x}

variable (L I) in
/-- The matrix units of degree `≤ 0`, a basis of the complementary subalgebra `𝔭`. -/
abbrev Neg : Type _ := {x : Row L I × Row L I // deg x ≤ 0}

section Sums

variable [Fintype I] {𝕜 : Type*} [CommRing 𝕜] (p : I → Parity)

/-- A sum over `𝔪` is a sum over all matrix units, if the other terms vanish. -/
theorem sum_pos {M : Type*} [AddCommMonoid M] (g : Row L I × Row L I → M) (h : ∀ x, ¬ 0 < deg x → g x = 0) :
    ∑ l : Pos L I, g l.1 = ∑ x, g x := DrinfeldSokolov.sum_pos g h

/-- The superdimension of the space of the rows in a set of columns is the number of these columns times the
superdimension of `I`. -/
theorem sum_columns (P : Fin L → Prop) [DecidablePred P] :
    (∑ r : Row L I, if P r.1 then sgn 𝕜 (p r.2) else 0) = (Finset.univ.filter P).card * sdim 𝕜 p := by
  rw [Fintype.sum_prod_type, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by split_ifs; exacts [rfl, Finset.sum_const_zero]

/-- The space of all rows has the superdimension `Ld`, where `d` is the superdimension of `I`. -/
theorem sdim_rowParity (L : ℕ) : sdim 𝕜 (rowParity p L) = L * sdim 𝕜 p := by
  simpa [sdim] using sum_columns (𝕜 := 𝕜) p fun _ : Fin L => True

/-- If all elements of `I` are even, the superdimension of `I` is the number of its elements. -/
theorem sdim_even : sdim 𝕜 (fun _ : I => Parity.even) = Fintype.card I := by simp [sdim, sgn_even]

end Sums

/-! ### Degrees and the character -/

variable [DecidableEq I] {𝕜 : Type*} [CommRing 𝕜] (p : I → Parity)

/-- The bracket of two matrix units adds the degrees. -/
theorem deg_of_mem_support {x y c : Row L I × Row L I}
    (h : c ∈ (glBracket (R := 𝕜) (rowParity p L) x y).support) : deg c = deg x + deg y := by
  rcases mem_support_glBracket h with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> unfold deg <;> rw [e] <;> ring

/-- The supertrace of a matrix unit vanishes, if its degree is not zero. -/
theorem strace_eq_zero {x : Row L I × Row L I} (h : deg x ≠ 0) : (strace (rowParity p L) x : 𝕜) = 0 :=
  ite_eq_right fun h1 => h (by unfold deg; rw [h1, sub_self])

/-- The form `str(xy)` of two matrix units vanishes, if the sum of their degrees is not zero. -/
theorem strForm_eq_zero {x y : Row L I × Row L I} (h : deg x + deg y ≠ 0) :
    (strForm (rowParity p L) x y : 𝕜) = 0 :=
  ite_eq_right fun h1 => h (by unfold deg; rw [h1.1, h1.2]; ring)

variable (𝕜) in
/-- The character `x ↦ str(fx)`: it is `(-1)^{|a|}` on the matrix units `E_{(i,a),(i+1,a)}` and zero on the others. -/
def character (x : Row L I × Row L I) : 𝕜 :=
  if (x.1.1 : ℕ) + 1 = x.2.1 ∧ x.1.2 = x.2.2 then sgn 𝕜 (p x.1.2) else 0

/-- The character vanishes on the matrix units whose degree is not one. -/
theorem character_eq_zero {x : Row L I × Row L I} (h : deg x ≠ 1) : character 𝕜 p x = 0 :=
  ite_eq_right fun h1 => h (by unfold deg; omega)

/-- The character vanishes on the odd matrix units. -/
theorem character_par (x : Row L I × Row L I) : character 𝕜 p x = 0 ∨ p x.1.2 + p x.2.2 = Parity.even := by
  by_cases h : (x.1.1 : ℕ) + 1 = x.2.1 ∧ x.1.2 = x.2.2
  · exact Or.inr (by rw [h.2, Parity.add_self])
  · exact Or.inl (ite_eq_right h)

variable [Fintype I]

section CharacterSums

variable {M : Type*} [AddCommGroup M] [Module 𝕜 M] (f : Row L I → M)

/-- A sum over the rows `t` with the values of the character on the matrix units `E_{r,t}`, `r = (i,a)`, contains only
the term with the row `t = (i+1,a)` in the next column. -/
theorem sum_character_left (r : Row L I) : ∑ t, character 𝕜 p (r, t) • f t =
    if h : (r.1 : ℕ) + 1 < L then sgn 𝕜 (p r.2) • f (⟨r.1 + 1, h⟩, r.2) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨r.1 + 1, h⟩, r.2) (fun t _ ht => ?_) fun h => absurd (Finset.mem_univ _) h]
    · exact congrArg (· • _) (ite_eq_left ⟨rfl, rfl⟩)
    · rw [character, ite_eq_right fun h1 => ht (Prod.ext (Fin.ext h1.1.symm) h1.2.symm), zero_smul]
  · refine Finset.sum_eq_zero fun t _ => ?_
    rw [character, ite_eq_right fun h1 => h (h1.1.trans_lt t.1.2), zero_smul]

/-- A sum over the rows `t` with the values of the character on the matrix units `E_{t,s}`, `s = (i,a)`, contains only
the term with the row `t = (i-1,a)` in the preceding column. -/
theorem sum_character_right (s : Row L I) : ∑ t, character 𝕜 p (t, s) • f t =
    if 0 < (s.1 : ℕ) then sgn 𝕜 (p s.2) • f (⟨s.1 - 1, by omega⟩, s.2) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨s.1 - 1, by omega⟩, s.2) (fun t _ ht => ?_) fun h => absurd (Finset.mem_univ _) h]
    · exact congrArg (· • _) (ite_eq_left ⟨Nat.sub_add_cancel h, rfl⟩)
    · rw [character, ite_eq_right fun h1 => ht (Prod.ext (Fin.ext (Nat.eq_sub_of_add_eq h1.1)) h1.2), zero_smul]
  · refine Finset.sum_eq_zero fun t _ => ?_
    rw [character, ite_eq_right fun h1 : (t.1 : ℕ) + 1 = s.1 ∧ t.2 = s.2 => h (by omega), zero_smul]

/-- **The two sums with the character in the formula for the BRST operator**, for a function `F` of two rows. For
`r = (i,a)` and `s = (j,b)` their difference is `(-1)^{|b|} (F((j,b),(i+1,a)) - F((j-1,b),(i,a)))`. The first term is
present only for `i + 1 < L`, and the second one only for `j > 0`. -/
theorem sum_character_sub (F : Row L I → Row L I → M) (r s : Row L I) :
    sgn 𝕜 (p r.2 + p s.2) • ∑ t, character 𝕜 p (r, t) • F s t - ∑ t, character 𝕜 p (t, s) • F t r =
      sgn 𝕜 (p s.2) • ((if h : (r.1 : ℕ) + 1 < L then F s (⟨r.1 + 1, h⟩, r.2) else 0) -
        if 0 < (s.1 : ℕ) then F (⟨s.1 - 1, by omega⟩, s.2) r else 0) := by
  have h : sgn 𝕜 (p r.2 + p s.2) * sgn 𝕜 (p r.2) = sgn 𝕜 (p s.2) := by
    rw [sgn_add, mul_right_comm, sgn_mul_self, one_mul]
  rw [sum_character_left p (F s), sum_character_right p fun t => F t r, smul_sub, smul_dite, smul_ite, smul_dite,
    smul_zero, smul_zero]
  simp only [smul_smul, h]

end CharacterSums

/-! ### The nilpotent subalgebra -/

/-- The bracket of two matrix units adds the degrees, in terms of the structure constants. -/
theorem deg_of_ne_zero {a b c : Row L I × Row L I} (h : (gl 𝕜 (rowParity p L)).f a b c ≠ 0) :
    deg c = deg a + deg b :=
  deg_of_mem_support p (Finsupp.mem_support_iff.mpr ((glBracket_apply 𝕜 (rowParity p L) a b c).trans_ne h))

/-- **The nilpotent subalgebra** `𝔪` of the matrix units of positive degree. -/
def posLie (𝕜 : Type*) [CommRing 𝕜] (p : I → Parity) (L : ℕ) : SuperLie (Pos L I) 𝕜 :=
  DrinfeldSokolov.posPart (gl 𝕜 (rowParity p L)) deg fun _ _ _ => deg_of_ne_zero p

/-- The Killing form of the nilpotent subalgebra vanishes. -/
private theorem posLie_killing (a b : Pos L I) : (posLie 𝕜 p L).killing a b = 0 := by
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  change _ * ((gl 𝕜 (rowParity p L)).f b.1 j.1 i.1 * (gl 𝕜 (rowParity p L)).f a.1 i.1 j.1) = 0
  by_contra h
  have h1 := deg_of_ne_zero p (left_ne_zero_of_mul (right_ne_zero_of_mul h))
  have h2 := deg_of_ne_zero p (right_ne_zero_of_mul (right_ne_zero_of_mul h))
  have h3 := a.2
  have h4 := b.2
  omega

end Rows

/-! ### The complex and its cohomology -/

variable {I : Type*} [Fintype I] [DecidableEq I] {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] (p : I → Parity) (L : ℕ) (Ψ : 𝕜)

/-- **The BRST complex of `𝔪`**: `V^Ψ(𝔤) ⊗ ghosts(𝔪)`. -/
abbrev RectComplex : Type _ := VGl (rowParity p L) Ψ ⊗[𝕜] FreePairs 𝕜 (posLie 𝕜 p L).ghostPar

/-- The ghosts of `𝔪` in the complex. -/
def rectGhosts : GhostFields (posLie 𝕜 p L) (RectComplex p L Ψ) := (ghostFields (posLie 𝕜 p L)).map tensorInrHom

/-- The current `E_x ⊗ 1` in the complex. -/
def rectCurr (x : Row L I × Row L I) : RectComplex p L Ψ :=
  tensorInlHom (𝕜 := 𝕜) (curr (rowParity p L) (Ψ - sdim 𝕜 (rowParity p L)) 1 x)

/-- The currents `E_x ⊗ 1` in the complex have the operator products of `V^Ψ(𝔤)`. -/
theorem rectCurr_hasOPE :
    HasOPE (glOPE (rowParity p L) (Ψ - sdim 𝕜 (rowParity p L)) 1) (rectCurr p L Ψ) := (gen_hasOPE _).map tensorInlHom

/-- The ghosts `b` commute with the currents `E_x`. -/
theorem b_rectCurr (a : Pos L I) (x : Row L I × Row L I) (m : ℕ) :
    prod (𝕜 := 𝕜) (m : ℤ) ((rectGhosts p L Ψ).b a) (rectCurr p L Ψ x) = 0 :=
  super_prod_nonneg_symm ((rectCurr_hasOPE p L Ψ).homog x) ((rectGhosts p L Ψ).b_par a)
    (fun m => tensor_prod_left_right_nonneg (Int.natCast_nonneg m) _ _) m

/-- The ghosts `c` commute with the currents `E_x`. -/
theorem c_rectCurr (a : Pos L I) (x : Row L I × Row L I) (m : ℕ) :
    prod (𝕜 := 𝕜) (m : ℤ) ((rectGhosts p L Ψ).c a) (rectCurr p L Ψ x) = 0 :=
  super_prod_nonneg_symm ((rectCurr_hasOPE p L Ψ).homog x) ((rectGhosts p L Ψ).c_par a)
    (fun m => tensor_prod_left_right_nonneg (Int.natCast_nonneg m) _ _) m

/-- The constants in the currents of `𝔪` do not contribute to the products. -/
private theorem prod_add_vac {m : ℤ} (hm : 0 ≤ m) (u v : RectComplex p L Ψ) (a b : 𝕜) :
    prod (𝕜 := 𝕜) m (u + a • vac (𝕜 := 𝕜)) (v + b • vac (𝕜 := 𝕜)) = prod (𝕜 := 𝕜) m u v := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, prod_vac_nonneg m _ hm,
    vac_prod_ne m _ (by omega), smul_zero, add_zero]

/-- The matrix units of `𝔪` have the currents `E_x + character x`. They satisfy the relations of `𝔪` with the form zero,
because the form of the currents vanishes on two matrix units of positive degree and `character` is a character. The
structure `MatterCurrents` asks for minus the Killing form of `𝔪`, which is zero because `𝔪` is nilpotent. -/
def rectMatter : MatterCurrents (rectGhosts p L Ψ) where
  K a := rectCurr p L Ψ a.1 + character 𝕜 p a.1 • vac (𝕜 := 𝕜)
  par a := by
    rw [map_add, map_smul, show proj (𝕜 := 𝕜) ((posLie 𝕜 p L).par a) (rectCurr p L Ψ a.1) = rectCurr p L Ψ a.1 from
      (rectCurr_hasOPE p L Ψ).homog a.1]
    rcases character_par (𝕜 := 𝕜) p a.1 with h | h
    · rw [h, zero_smul, zero_smul]
    · rw [show (posLie 𝕜 p L).par a = Parity.even from h, proj_vac]
  bK a e m := by
    rw [map_add, map_smul, prod_vac_nonneg _ _ (Int.natCast_nonneg m), smul_zero, add_zero, b_rectCurr]
  cK a e m := by
    rw [map_add, map_smul, prod_vac_nonneg _ _ (Int.natCast_nonneg m), smul_zero, add_zero, c_rectCurr]
  zero a e := by
    -- the matrix units in the bracket have a degree `≥ 2`, and the character vanishes on them
    have h : ∀ x, (gl 𝕜 (rowParity p L)).f a.1 e.1 x ≠ 0 → 2 ≤ deg x := fun x hx => by
      have := deg_of_ne_zero p hx
      have := a.2
      have := e.2
      omega
    rw [prod_add_vac p L Ψ le_rfl]
    refine ((glCurrents (rectCurr_hasOPE p L Ψ)).zero a.1 e.1).trans
      ((sum_pos _ fun x hx => ?_).symm.trans (Finset.sum_congr rfl fun l _ => ?_))
    · rw [show (gl 𝕜 (rowParity p L)).f a.1 e.1 x = 0 by by_contra h1; have := h x h1; omega, zero_smul]
    · change _ = (gl 𝕜 (rowParity p L)).f a.1 e.1 l.1 • (rectCurr p L Ψ l.1 + _)
      by_cases h1 : (gl 𝕜 (rowParity p L)).f a.1 e.1 l.1 = 0
      · rw [h1, zero_smul, zero_smul]
      · rw [character_eq_zero p (by have := h _ h1; omega), zero_smul, add_zero]
        rfl
  one a e := by
    rw [prod_add_vac p L Ψ zero_le_one, posLie_killing, neg_zero, zero_smul, (rectCurr_hasOPE p L Ψ).one]
    simp only [glOPE, strForm_eq_zero p (add_pos a.2 e.2).ne', strace_eq_zero p a.2.ne', zero_mul, mul_zero, add_zero,
      zero_smul]
  high a e m hm := by
    rw [prod_add_vac p L Ψ (Int.natCast_nonneg m), (rectCurr_hasOPE p L Ψ).ge_two _ _ _ (by exact_mod_cast hm)]

/-- **The cohomology of the complex** in the ghost number `m`. The argument `∅` says that the cohomology is not
relative to any zero modes: it is the cohomology of the whole complex. -/
abbrev rectCohomology (m : ℤ) : Type _ := (rectMatter p L Ψ).H ∅ m

/-- **The Drinfeld–Sokolov reduction** of `V^Ψ(𝔤)`: the cohomology in the ghost number zero. It is a vertex
superalgebra. -/
abbrev RectReduction : Type _ := rectCohomology p L Ψ 0

/-- **The hatted current** `Ê_x = E_x + (-1)^{|x|} ∑_i b_{[x,i]} c^i`, where the sum runs over the matrix units `i` of
positive degree, and only the part of `[x,i]` of positive degree is taken. -/
def hat (x : Row L I × Row L I) : RectComplex p L Ψ := rectCurr p L Ψ x + (gl 𝕜 (rowParity p L)).s x •
  ∑ i : Pos L I, ∑ j : Pos L I, (gl 𝕜 (rowParity p L)).f x i.1 j.1 • (rectGhosts p L Ψ).E j i

/-! ### The subalgebra `𝔭` -/

/-- The form for the hatted currents: it is zero except for two matrix units whose four indices belong to the same
column, where it is the form `(Ψ - d) str(xy) + str(x) str(y)` of the level `Ψ` for the general linear superalgebra of
the column. Here `d` is the superdimension of `I`, that is of the space of the rows in one column. -/
def columnForm (x y : Row L I × Row L I) : 𝕜 :=
  if deg x = 0 ∧ deg y = 0 ∧ x.1.1 = y.1.1 then
    (Ψ - sdim 𝕜 p) * strForm (rowParity p L) x y + strace (rowParity p L) x * strace (rowParity p L) y
  else 0

/-- **The operator products of the hatted currents** of `𝔭`: the brackets of `𝔭` and the form `columnForm`. -/
def negOPE : LinearOPE 𝕜 (Neg L I) where
  par x := p x.1.1.2 + p x.1.2.2
  lin x y := (glBracket (rowParity p L) x.1 y.1).subtypeDomain fun z => deg z ≤ 0
  simple _ _ := 0
  double x y := columnForm p L Ψ x.1 y.1
  lin_par x y c hc := (glOPE (rowParity p L) (0 : 𝕜) 0).lin_par x.1 y.1 c.1 <| by
    have h := Finsupp.mem_support_iff.mp hc
    rw [Finsupp.subtypeDomain_apply] at h
    exact Finsupp.mem_support_iff.mpr h
  simple_par _ _ _ := rfl
  double_par x y h := by
    have h1 := (glOPE (rowParity p L) (1 : 𝕜) 0).double_par x.1 y.1 h
    have h2 := (glOPE (rowParity p L) (0 : 𝕜) 1).double_par x.1 y.1 h
    simp only [glOPE, one_mul, zero_mul, add_zero, zero_add] at h1 h2
    unfold columnForm
    rw [h1, h2, mul_zero, add_zero, ite_self]

omit [Algebra ℚ 𝕜] in
/-- A combination of vectors with the coefficients of the bracket of two matrix units of degree `≤ 0`. -/
theorem linComb_negOPE {M : Type*} [AddCommGroup M] [Module 𝕜 M] (x y : Neg L I) (v : Row L I × Row L I → M) :
    Finsupp.linearCombination 𝕜 (fun z : Neg L I => v z.1) ((negOPE p L Ψ).lin x y) =
      (if x.1.2 = y.1.1 then v (x.1.1, y.1.2) else 0) -
        Parity.koszulSign 𝕜 (p x.1.1.2 + p x.1.2.2) (p y.1.1.2 + p y.1.2.2) •
          if y.1.2 = x.1.1 then v (y.1.1, x.1.2) else 0 := by
  rw [← linComb_glBracket (rowParity p L) x.1 y.1 v, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  refine Finsupp.sum_subtypeDomain_index (p := fun z => deg z ≤ 0) (h := fun z a => a • v z) fun z hz => ?_
  rw [deg_of_mem_support p hz]
  exact add_nonpos x.2 y.2

/-- The affine vertex superalgebra of `𝔭`. -/
abbrev NegAlgebra : Type _ := (negOPE p L Ψ).Voa

end RectangularW.Reduction
