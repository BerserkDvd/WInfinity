module

public import VertexAlgebraTools.AffineAlgebras.FreeGhosts
public import VertexAlgebraTools.GeneralLinear.Definition
public import VertexAlgebraTools.BRST.RelativeCohomology
public import VertexAlgebraTools.BRST.DrinfeldSokolovCurrents

import VertexAlgebraTools.BRST.Complex
import Mathlib.Tactic.Ring

/-!
# The Drinfeld–Sokolov reduction for a nilpotent element with one block

Let `I` be a finite set of indices with the parities `p`, `M` of them even and `L` odd, and `n ≥ 1`. This file defines
the reduction of `V^Ψ(𝔤𝔩(M+n|L))` for the nilpotent element `f = ∑ E_{i+1,i}` in a block `𝔤𝔩(n)`, whose centralizer
contains `𝔤𝔩(M|L)`. For the reduction of affine superalgebras see Kac, Roan and Wakimoto, arXiv:math-ph/0302015, §2.1.

The rows of the matrices are the `n` rows of the block and the rows of `I` (`Row`). Every row has a column: the row `i`
of the block has the column `i`, and the rows of `I` have a fixed column `q` (`col`). This defines the grading
`deg E_rs = col s - col r` of `𝔤𝔩(M+n|L)`. For every `q` it is a good grading for `f`. In the definition of the corner
algebras by Gaiotto and Rapčák (arXiv:1703.00982, §5) `q` is the middle column, or one of the two middle columns if `n`
is even. They use the Dynkin grading and, for even `n`, a Lagrangian subspace of `𝔤_{1/2}`; the two subspaces stable
under `𝔤𝔩(M|L)` give the two middle columns. The sign of the character is opposite: the constraint is `E_{i,i+1} = -1`
here and `+1` there. Conjugation with the diagonal matrix with the entries `(-1)^i` in the block exchanges the two.

* `Pos I q` are the matrix units of positive degree. They span a nilpotent subalgebra `𝔪` (`posLie`), and
  `character` is the character `x ↦ str(fx)` of `𝔪`, with the value one on `E_{i,i+1}` and zero on the other matrix
  units.
* `HookComplex p q Ψ = V^Ψ(𝔤𝔩(M+n|L)) ⊗ ghosts(𝔪)` is the BRST complex of `𝔪` for the currents `E_x + character x`
  (`hookMatter`). Its cohomology in the ghost number `m` is `hookCohomology p q Ψ m`. In the ghost number zero it is a
  vertex superalgebra, the reduction `HookReduction p q Ψ`.
* `Neg I q` are the matrix units of degree `≤ 0`. They span a complementary subalgebra `𝔭`. `hat x` are the hatted
  currents `E_x + (-1)^{|x|} ∑_i b_{[x,i]} c^i`, where `i` runs over `𝔪` and only the part of `[x,i]` in `𝔪` is taken.
  For `x ∈ 𝔭` their operator products are those of a list `negOPE p q Ψ`: the brackets are those of `𝔭`, and the
  form is zero except for two matrix units in the same column, where it belongs to the level `Ψ`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools VertexSuperAlgebra LinearOPE
open GeneralLinear (gl glCurrents glBracket_apply)
open scoped TensorProduct

variable {I : Type*} {n : ℕ}

/-! ### Rows and columns -/

/-- The rows: `n` rows of the block, and the rows of `I`. -/
abbrev Row (n : ℕ) (I : Type*) : Type _ := Fin n ⊕ I

/-- The parities of the rows. The rows of the block are even. -/
def rowParity (p : I → Parity) : Row n I → Parity := Sum.elim (fun _ => Parity.even) p

/-- The columns of the rows. The rows of `I` belong to the column `q`. -/
def col (q : Fin n) : Row n I → Fin n := Sum.elim id fun _ => q

/-- The degree `col s - col r` of the matrix unit `E_rs`. -/
def deg (q : Fin n) (x : Row n I × Row n I) : ℤ := (col q x.2 : ℤ) - (col q x.1 : ℤ)

variable (I) in
/-- The matrix units of positive degree, a basis of the nilpotent subalgebra `𝔪`. -/
abbrev Pos (q : Fin n) : Type _ := {x : Row n I × Row n I // 0 < deg q x}

variable (I) in
/-- The matrix units of degree `≤ 0`, a basis of the complementary subalgebra `𝔭`. -/
abbrev Neg (q : Fin n) : Type _ := {x : Row n I × Row n I // deg q x ≤ 0}

variable [Fintype I] [DecidableEq I]

section Bracket

variable {K : Type*} [CommRing K] (p : I → Parity) (q : Fin n)

omit [Fintype I] in
/-- The bracket of two matrix units adds the degrees. -/
theorem deg_of_mem_support {x y c : Row n I × Row n I}
    (h : c ∈ (glBracket (R := K) (rowParity (n := n) p) x y).support) : deg q c = deg q x + deg q y := by
  rcases mem_support_glBracket h with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> unfold deg <;> rw [e] <;> ring

/-- The bracket of two matrix units adds the degrees, in terms of the structure constants. -/
theorem deg_of_ne_zero {a b c : Row n I × Row n I} (h : (gl K (rowParity (n := n) p)).f a b c ≠ 0) :
    deg q c = deg q a + deg q b :=
  deg_of_mem_support p q (Finsupp.mem_support_iff.mpr ((glBracket_apply K (rowParity p) a b c).trans_ne h))

omit [DecidableEq I] in
/-- A sum over `𝔪` is a sum over all matrix units, if the other terms vanish. -/
theorem sum_pos {M : Type*} [AddCommMonoid M] (g : Row n I × Row n I → M) (h : ∀ x, ¬ 0 < deg q x → g x = 0) :
    ∑ l : Pos I q, g l.1 = ∑ x, g x := DrinfeldSokolov.sum_pos g h

variable (K) in
/-- **The nilpotent subalgebra** `𝔪` of the matrix units of positive degree. -/
def posLie : SuperLie (Pos I q) K :=
  DrinfeldSokolov.posPart (gl K (rowParity (n := n) p)) (deg q) fun _ _ _ => deg_of_ne_zero p q

/-- The Killing form of the nilpotent subalgebra vanishes. -/
private theorem posLie_killing (a b : Pos I q) : (posLie K p q).killing a b = 0 := by
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  change _ * ((gl K (rowParity p)).f b.1 j.1 i.1 * (gl K (rowParity p)).f a.1 i.1 j.1) = 0
  by_contra h
  have h1 := deg_of_ne_zero p q (left_ne_zero_of_mul (right_ne_zero_of_mul h))
  have h2 := deg_of_ne_zero p q (right_ne_zero_of_mul (right_ne_zero_of_mul h))
  have h3 := a.2
  have h4 := b.2
  omega

variable (K) in
/-- The character `x ↦ str(fx)`: it is one on the matrix units `E_{i,i+1}` of the block and zero on the others. -/
def character : Row n I × Row n I → K
  | (.inl i, .inl j) => if (i : ℕ) + 1 = j then 1 else 0
  | _ => 0

omit [Fintype I] [DecidableEq I] in
/-- The character vanishes on the matrix units whose degree is not one. -/
theorem character_eq_zero {x : Row n I × Row n I} (h : deg q x ≠ 1) : character K x = 0 := by
  obtain ⟨i | a, j | b⟩ := x
  · refine ite_eq_right fun h1 => h ?_
    change ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = 1
    omega
  · rfl
  · rfl
  · rfl

omit [Fintype I] [DecidableEq I] in
/-- The character vanishes on the odd matrix units. -/
theorem character_par (x : Row n I × Row n I) :
    character K x = 0 ∨ rowParity p x.1 + rowParity p x.2 = Parity.even := by
  obtain ⟨i | a, j | b⟩ := x
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl

end Bracket

/-! ### The complex and its cohomology -/

section Complex

variable {K : Type*} [Field K] [Algebra ℚ K] (p : I → Parity) (q : Fin n) (Ψ : K)

/-- **The BRST complex of `𝔪`**: `V^Ψ(𝔤𝔩(M+n|L)) ⊗ ghosts(𝔪)`. -/
abbrev HookComplex : Type _ := VGl (rowParity (n := n) p) Ψ ⊗[K] FreePairs K (posLie K p q).ghostPar

/-- The ghosts of `𝔪` in the complex. -/
def hookGhosts : GhostFields (posLie K p q) (HookComplex p q Ψ) := (ghostFields (posLie K p q)).map tensorInrHom

/-- The current `E_x ⊗ 1` in the complex. -/
def hookCurr (x : Row n I × Row n I) : HookComplex p q Ψ :=
  tensorInlHom (𝕜 := K) (curr (rowParity (n := n) p) (Ψ - sdim K (rowParity (n := n) p)) 1 x)

/-- The currents `E_x ⊗ 1` in the complex have the operator products of `V^Ψ(𝔤𝔩(M+n|L))`. -/
theorem hookCurr_hasOPE :
    HasOPE (glOPE (rowParity (n := n) p) (Ψ - sdim K (rowParity (n := n) p)) 1) (hookCurr p q Ψ) :=
  (gen_hasOPE _).map tensorInlHom

/-- The ghosts `b` commute with the currents `E_x`. -/
theorem b_hookCurr (a : Pos I q) (x : Row n I × Row n I) (m : ℕ) :
    prod (𝕜 := K) (m : ℤ) ((hookGhosts p q Ψ).b a) (hookCurr p q Ψ x) = 0 :=
  VertexAlgebraTools.prod_inr_inl ((ghostFields (posLie K p q)).b_par a) _ m

/-- The ghosts `c` commute with the currents `E_x`. -/
theorem c_hookCurr (a : Pos I q) (x : Row n I × Row n I) (m : ℕ) :
    prod (𝕜 := K) (m : ℤ) ((hookGhosts p q Ψ).c a) (hookCurr p q Ψ x) = 0 :=
  VertexAlgebraTools.prod_inr_inl ((ghostFields (posLie K p q)).c_par a) _ m

/-- The constants in the currents of `𝔪` do not contribute to the products. -/
private theorem prod_add_vac {m : ℤ} (hm : 0 ≤ m) (u v : HookComplex p q Ψ) (a b : K) :
    prod (𝕜 := K) m (u + a • vac (𝕜 := K)) (v + b • vac (𝕜 := K)) = prod (𝕜 := K) m u v := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, prod_vac_nonneg m _ hm,
    vac_prod_ne m _ (by omega), smul_zero, add_zero]

/-- The matrix units of `𝔪` have the currents `E_x + character x`. They satisfy the relations of `𝔪` with the form zero,
because `𝔪` is nilpotent and `character` is a character. -/
def hookMatter : MatterCurrents (hookGhosts p q Ψ) where
  K a := hookCurr p q Ψ a.1 + character K a.1 • vac (𝕜 := K)
  par a := by
    rw [map_add, map_smul, show proj (𝕜 := K) ((posLie K p q).par a) (hookCurr p q Ψ a.1) = hookCurr p q Ψ a.1 from
      (hookCurr_hasOPE p q Ψ).homog a.1]
    rcases character_par (K := K) p a.1 with h | h
    · rw [h, zero_smul, zero_smul]
    · rw [show (posLie K p q).par a = Parity.even from h, proj_vac]
  bK a e m := by
    rw [map_add, map_smul, prod_vac_nonneg _ _ (Int.natCast_nonneg m), smul_zero, add_zero, b_hookCurr]
  cK a e m := by
    rw [map_add, map_smul, prod_vac_nonneg _ _ (Int.natCast_nonneg m), smul_zero, add_zero, c_hookCurr]
  zero a e := by
    -- the matrix units in the bracket have a degree `≥ 2`, and the character vanishes on them
    have h : ∀ x, (gl K (rowParity (n := n) p)).f a.1 e.1 x ≠ 0 → 2 ≤ deg q x := fun x hx => by
      have := deg_of_ne_zero p q hx
      have := a.2
      have := e.2
      omega
    rw [prod_add_vac p q Ψ le_rfl]
    refine ((glCurrents (hookCurr_hasOPE p q Ψ)).zero a.1 e.1).trans
      ((sum_pos q _ fun x hx => ?_).symm.trans (Finset.sum_congr rfl fun l _ => ?_))
    · rw [show (gl K (rowParity (n := n) p)).f a.1 e.1 x = 0 by by_contra h1; have := h x h1; omega, zero_smul]
    · change _ = (gl K (rowParity (n := n) p)).f a.1 e.1 l.1 • (hookCurr p q Ψ l.1 + _)
      by_cases h1 : (gl K (rowParity (n := n) p)).f a.1 e.1 l.1 = 0
      · rw [h1, zero_smul, zero_smul]
      · rw [character_eq_zero q (by have := h _ h1; omega), zero_smul, add_zero]
        rfl
  one a e := by
    have ha := a.2
    have he := e.2
    unfold deg at ha he
    have h1 : (strForm (rowParity (n := n) p) a.1 e.1 : K) = 0 := ite_eq_right fun h => by
      rw [h.1, h.2] at ha; omega
    have h2 : (strace (rowParity (n := n) p) a.1 : K) = 0 := ite_eq_right fun h => by rw [h] at ha; omega
    rw [prod_add_vac p q Ψ zero_le_one, posLie_killing, neg_zero, zero_smul, (hookCurr_hasOPE p q Ψ).one]
    simp only [glOPE, h1, h2, zero_mul, mul_zero, add_zero, zero_smul]
  high a e m hm := by
    rw [prod_add_vac p q Ψ (Int.natCast_nonneg m), (hookCurr_hasOPE p q Ψ).ge_two _ _ _ (by exact_mod_cast hm)]

/-- **The cohomology of the complex** in the ghost number `m`. -/
abbrev hookCohomology (m : ℤ) : Type _ := (hookMatter p q Ψ).H ∅ m

/-- **The Drinfeld–Sokolov reduction** of `V^Ψ(𝔤𝔩(M+n|L))`: the cohomology in the ghost number zero. It is a vertex
superalgebra. -/
abbrev HookReduction : Type _ := hookCohomology p q Ψ 0

/-- **The hatted current** `Ê_x = E_x + (-1)^{|x|} ∑_i b_{[x,i]} c^i`, where the sum runs over the matrix units `i` of
positive degree, and only the part of `[x,i]` of positive degree is taken. -/
def hat (x : Row n I × Row n I) : HookComplex p q Ψ := hookCurr p q Ψ x + (gl K (rowParity (n := n) p)).s x •
  ∑ i : Pos I q, ∑ j : Pos I q, (gl K (rowParity p)).f x i.1 j.1 • (hookGhosts p q Ψ).E j i

/-! ### The subalgebra `𝔭` -/

/-- The superdimension of the space of the rows in one column: one, or `1 + M - L` for the column `q`. -/
def columnDim (i : Fin n) : K := if i = q then 1 + sdim K p else 1

omit [Algebra ℚ K] [DecidableEq I] in
/-- The superdimension of the space of the rows in the column `i` is the sum of the signs `(-1)^{|r|}` of these rows. -/
theorem columnDim_eq_sum (i : Fin n) :
    columnDim (K := K) p q i = ∑ r : Row n I, if col q r = i then sgn K (rowParity p r) else 0 := by
  have h1 : (∑ j : Fin n, if col q (.inl j : Row n I) = i then sgn K (rowParity (n := n) p (.inl j)) else 0) = 1 := by
    change (∑ j : Fin n, if j = i then sgn K Parity.even else 0) = 1
    rw [Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i), sgn_even]
  rw [Fintype.sum_sum_type, h1, columnDim]
  change _ = 1 + ∑ a : I, if q = i then sgn K (p a) else 0
  by_cases h : i = q
  · simp only [h, ite_true, sdim]
  · simp only [h, Ne.symm h, ite_false, Finset.sum_const_zero, add_zero]

/-- The form for the hatted currents: it is zero except for two matrix units in the same column, where it is the form of
the level `Ψ` for the general linear superalgebra of the column. -/
def columnForm (x y : Row n I × Row n I) : K :=
  if deg q x = 0 ∧ deg q y = 0 ∧ col q x.1 = col q y.1 then
    (Ψ - columnDim p q (col q x.1)) * strForm (rowParity (n := n) p) x y +
      strace (rowParity (n := n) p) x * strace (rowParity (n := n) p) y
  else 0

/-- **The operator products of the hatted currents** of `𝔭`: the brackets of `𝔭` and the form `columnForm`. -/
def negOPE : LinearOPE K (Neg I q) where
  par x := rowParity p x.1.1 + rowParity p x.1.2
  lin x y := (glBracket (rowParity (n := n) p) x.1 y.1).subtypeDomain fun z => deg q z ≤ 0
  simple _ _ := 0
  double x y := columnForm p q Ψ x.1 y.1
  lin_par x y c hc := (glOPE (rowParity (n := n) p) (0 : K) 0).lin_par x.1 y.1 c.1 <| by
    have h := Finsupp.mem_support_iff.mp hc
    rw [Finsupp.subtypeDomain_apply] at h
    exact Finsupp.mem_support_iff.mpr h
  simple_par _ _ _ := rfl
  double_par x y h := by
    have h1 := (glOPE (rowParity (n := n) p) (1 : K) 0).double_par x.1 y.1 h
    have h2 := (glOPE (rowParity (n := n) p) (0 : K) 1).double_par x.1 y.1 h
    simp only [glOPE, one_mul, zero_mul, add_zero, zero_add] at h1 h2
    unfold columnForm
    rw [h1, h2, mul_zero, add_zero, ite_self]

omit [Algebra ℚ K] in
/-- A combination of vectors with the coefficients of the bracket of two matrix units of degree `≤ 0`. -/
theorem linComb_negOPE {M : Type*} [AddCommGroup M] [Module K M] (x y : Neg I q) (v : Row n I × Row n I → M) :
    Finsupp.linearCombination K (fun z : Neg I q => v z.1) ((negOPE p q Ψ).lin x y) =
      (if x.1.2 = y.1.1 then v (x.1.1, y.1.2) else 0) -
        Parity.koszulSign K (rowParity p x.1.1 + rowParity p x.1.2) (rowParity p y.1.1 + rowParity p y.1.2) •
          if y.1.2 = x.1.1 then v (y.1.1, x.1.2) else 0 := by
  rw [← linComb_glBracket (rowParity (n := n) p) x.1 y.1 v, Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply]
  refine Finsupp.sum_subtypeDomain_index (p := fun z => deg q z ≤ 0) (h := fun z a => a • v z) fun z hz => ?_
  rw [deg_of_mem_support p q hz]
  exact add_nonpos x.2 y.2

/-- The affine vertex superalgebra of `𝔭`. -/
abbrev NegAlgebra : Type _ := (negOPE p q Ψ).Voa

end Complex

end W1Infinity.BRST.Hook
