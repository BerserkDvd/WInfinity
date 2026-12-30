module

public import RectangularW.Miura.Operator
public import RectangularW.Reduction.ExtAlgebra

import RectangularW.Reduction.HatCharge
import VertexAlgebraTools.LeadingTerms.FreeGeneration
import VertexAlgebraTools.OperatorProducts.ProductWeights
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# Closed lifts of the coefficients of the matrix Miura operator

Let `I` be a finite set with `K` elements, all of them even, let `α` be an element of a commutative `ℚ`-algebra, and let
`Ψ = α + K`. For two columns `i ≤ n` let `E^{ni}` be the `K × K` matrix of hatted currents with the entries
`E^{ni}_{ab} = Ê_{(n,a),(i,b)}` (`blockE`). The matrices `E^{nn}` of different columns commute, and they have the
operator products of the currents `J_n` in the matrix Miura operator

    (α∂ - J_{L-1}) ⋯ (α∂ - J₁)(α∂ - J₀) = ∑ₛ (-1)ˢ Uₛ (α∂)^{L-s}.

This file constructs vectors `Ûₛ` in the affine algebra of `𝔭` that are closed under the BRST operator `Q` of the
Drinfeld–Sokolov reduction, and whose projections to the columns are the coefficients `Uₛ`.

*Definition.* Let `S` be a variable with `S X = X S - α ∂X` for all vectors `X`. Define polynomials in `S`, whose
coefficients are `K × K` matrices of vectors and stand to the left of the powers of `S`, by

    R₀ = 1,        R_{n+1} = S R_n + ∑_{i ≤ n} E^{ni} R_i.

All products of vectors are normal ordered products `x₍₋₁₎y`, nested to the right. The coefficient of `S^k` in `R_n` is
`liftCoeff α L n k`, and `Ûₛ = closedLift α L s` is the coefficient of `S^{L-s}` in `R_L`. For example, for `L = 2`

    Û₁ = E^{00} + E^{11},        Û₂ = E^{10} + E^{11} E^{00} - α ∂E^{00}.

* `Q_liftCoeff`: `Q R_n = ∑_{i < n} c^{in} R_i` for `n ≤ L`, where `c^{in}` is the matrix of ghosts with the entries
  `c^{in}_{ab} = c^{(i,b),(n,a)}` (`blockC`). There is no column `L`, so `c^{iL} = 0` and `Q R_L = 0`. Hence the vectors
  `Ûₛ` are closed (`Q_closedLift`). For these two statements the base ring is a field that contains `ℚ`.
* `toColumns α L`: the homomorphism from the affine algebra of `𝔭` to the commuting copies of the affine vertex algebra
  of `𝔤𝔩_K` that maps the entries of `E^{nn}` to the currents of the copy `n`, and the entries of `E^{ni}`, `i < n`, to
  zero. It maps `Ûₛ` to `Uₛ` (`toColumns_closedLift`).
* `energy_closedLift`: the vector `Ûₛ` has the conformal weight `s`. Here `Ê_rs` has the weight `1 + col r - col s`
  (`rectWeight`).
* `closedLift_sub_mem_rankLT`: the leading term of `Ûₛ`, `s ≥ 1`, is `t^{(s)} = ∑_j E^{j+s-1,j}`. If a generator of the
  weight `h` has the rank `2h - 1` (`extRank`), then the letters of `t^{(s)}` have the rank `2s - 1`, and the rank of
  `Ûₛ - t^{(s)}` is smaller than `2s - 1`.

Up to an automorphism and signs these are the generators of Arakawa and Molev, arXiv:1403.1017, Theorem 3.1. They
construct them as the coefficients of the column-determinant of a matrix of currents. The recursion is the expansion of
this determinant along its first column, and the induction below is the one in their proof.

*Proof of the first statement*, by induction on `n`. The polynomial `R_i` contains only currents of the columns smaller
than `i`. So its operator products with `E^{nl}` and `c^{ln}`, `l ≥ i`, are regular, and the products of three factors
with `R_i` on the right are associative. By definition

    Q R_{n+1} = S (Q R_n) + ∑_{i ≤ n} (Q E^{ni}) R_i + ∑_{l ≤ n} E^{nl} (Q R_l),

    Q E^{ni} = ∑_{l < n} c^{ln} E^{li} - ∑_{l ≤ n} ⟨E^{nl} c^{il}⟩ + (Ψ - K(n - i + 1)) ∂c^{in} + c^{i,n+1} - c^{i-1,n}

with `⟨E c⟩_{ab} = ∑_e c_{eb} E_{ae}` (`Q_blockE`). The induction hypothesis for `R_l`, `l ≤ n`, gives the following
terms.

1. `S (Q R_n) = ∑_{l < n} c^{ln} S R_l - α ∑_{l < n} ∂c^{ln} R_l`.
2. The terms `c^{ln} E^{li}` give `∑_{l < n} c^{ln} ∑_{i ≤ l} E^{li} R_i = ∑_{l < n} c^{ln} (R_{l+1} - S R_l)`, and the
   terms `-c^{i-1,n}` give `-∑_{l < n} c^{ln} R_{l+1}`. Of the first two items only `-α ∑_{l < n} ∂c^{ln} R_l` is left.
3. The terms `⟨E^{nl} c^{il}⟩ R_i` and `E^{nl} (c^{il} R_i)`, `i < l ≤ n`, differ in the order of the two factors on the
   left. The commutator of `E^{nl}` and `c^{il}` is `c^{in}`, and after the sum over the index between the two matrices
   the difference is `K ∂c^{in} R_i`. The sum over `l` is `K(n - i) ∂c^{in} R_i`.
4. The coefficient of `∂c^{in} R_i` is `-α + K(n - i) + Ψ - K(n - i + 1) = 0`, because `Ψ = α + K`. There remain the
   terms `∑_{i ≤ n} c^{i,n+1} R_i`.

*Proof of the other statements*, by induction on `n`. The projection to the columns turns the recursion into
`R_{n+1} = (S + J_n) R_n`. For `S = -α∂` this is the recursion for the Miura operator, up to the sign `(-1)^{n+1}`. All
terms in the recursion have the same conformal weight. A word with `k` letters, `m` derivatives and the weight `s` has
the rank `2(s - m) - k`, which is smaller than `2s - 1` unless `k = 1` and `m = 0`.
-/

@[expose] public section

noncomputable section

namespace RectangularW.Reduction

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

variable {I : Type*} [Fintype I] [DecidableEq I]

/-! ### Definition -/

section Definition

variable {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] (α : 𝕜) (L : ℕ)

omit [Fintype I] [Algebra ℚ 𝕜] in
/-- If all elements of `I` are even, all generators of the affine algebra of `𝔭` are even. So this algebra is a vertex
algebra, and not only a vertex superalgebra. -/
instance negOPE_isEven (Ψ : 𝕜) : IsEven (negOPE (fun _ : I => Parity.even) L Ψ) where
  par_eq _ := rfl

/-- **The polynomials `R_n`** in the variable `S`, where `S X = X S - α ∂X`. They are defined by `R₀ = 1` and
`R_{n+1} = S R_n + ∑_{i ≤ n} E^{ni} R_i`. The vector `liftCoeff α L n k a b` is the matrix entry `(a, b)` of the
coefficient of `S^k` in `R_n`, where the coefficients stand to the left of the powers of `S`. Only the polynomials with
`n ≤ L` are of interest, because the blocks `E^{ni}` are zero for `n ≥ L`. -/
def liftCoeff : ℕ → ℕ → I → I → NegAlgebra (fun _ : I => Parity.even) L (α + Fintype.card I)
  | 0, k, a, b => if k = 0 then dl 𝕜 a b • vac (𝕜 := 𝕜) else 0
  | n + 1, k, a, b => (if k = 0 then 0 else liftCoeff n (k - 1) a b) - α • T (𝕜 := 𝕜) (liftCoeff n k a b) +
      ∑ i : Fin (n + 1), ∑ e, prod (𝕜 := 𝕜) (-1) (blockE _ L _ n i a e) (liftCoeff i k e b)
termination_by n => n

/-- **The closed lift `Ûₛ`** of the coefficient `Uₛ` of the matrix Miura operator with `L` factors: the matrix entry
`(a, b)` of the coefficient of `S^{L-s}` in the polynomial `R_L`. It is zero for `s > L`. -/
def closedLift (s : ℕ) (a b : I) : NegAlgebra (fun _ : I => Parity.even) L (α + Fintype.card I) :=
  if s ≤ L then liftCoeff α L L (L - s) a b else 0

/-- `R₀ = 1`. -/
theorem liftCoeff_zero (k : ℕ) (a b : I) :
    liftCoeff α L 0 k a b = if k = 0 then dl 𝕜 a b • vac (𝕜 := 𝕜) else 0 := by
  rw [liftCoeff]

/-- **The recursion** `R_{n+1} = S R_n + ∑_{i ≤ n} E^{ni} R_i`. -/
theorem liftCoeff_succ (n k : ℕ) (a b : I) :
    liftCoeff α L (n + 1) k a b = (if k = 0 then 0 else liftCoeff α L n (k - 1) a b) -
      α • T (𝕜 := 𝕜) (liftCoeff α L n k a b) +
      ∑ i ∈ Finset.range (n + 1), ∑ e, prod (𝕜 := 𝕜) (-1) (blockE _ L _ n i a e) (liftCoeff α L i k e b) := by
  rw [liftCoeff, Finset.sum_range]

/-- The degree of `R_n` is at most `n`. -/
theorem liftCoeff_eq_zero {n k : ℕ} (h : n < k) (a b : I) : liftCoeff α L n k a b = 0 := by
  induction n using Nat.strong_induction_on generalizing k a b with
  | _ n ih =>
    rcases n with _ | n
    · rw [liftCoeff_zero, ite_eq_right (by omega)]
    · rw [liftCoeff_succ, ite_eq_right (by omega), ih n (by omega) (by omega), ih n (by omega) (by omega), map_zero,
        smul_zero, sub_zero, zero_add]
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun e _ => ?_
      have := Finset.mem_range.mp hi
      rw [ih i (by omega) (by omega), map_zero]

/-- The coefficient of `S^n` in `R_n` is the identity matrix. -/
theorem liftCoeff_self (n : ℕ) (a b : I) : liftCoeff α L n n a b = dl 𝕜 a b • vac (𝕜 := 𝕜) := by
  induction n with
  | zero => rw [liftCoeff_zero, ite_eq_left rfl]
  | succ n ih =>
    rw [liftCoeff_succ, ite_eq_right n.succ_ne_zero, Nat.add_sub_cancel, ih, liftCoeff_eq_zero α L (Nat.lt_succ_self n),
      map_zero, smul_zero, sub_zero, add_eq_left]
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun e _ => ?_
    rw [liftCoeff_eq_zero α L (Finset.mem_range.mp hi), map_zero]

/-- `Û₀ = 1`. -/
theorem closedLift_zero (a b : I) : closedLift α L 0 a b = dl 𝕜 a b • vac (𝕜 := 𝕜) := by
  rw [closedLift, ite_eq_left (Nat.zero_le L), Nat.sub_zero, liftCoeff_self]

/-- `Ûₛ = 0` for `s > L`. -/
theorem closedLift_eq_zero {s : ℕ} (h : L < s) (a b : I) : closedLift α L s a b = 0 :=
  ite_eq_right (not_le.mpr h)

end Definition

/-! ### The BRST operator -/

section Closed

variable {𝕜 : Type*} [Field 𝕜] [Algebra ℚ 𝕜] (α : 𝕜) (L : ℕ)

/-- The entries of the matrix `E^{ni}` in the complex. -/
private def currentBlock (n i : ℕ) (a b : I) : RectComplex (fun _ : I => Parity.even) L (α + Fintype.card I) :=
  toComplex _ L _ (blockE _ L _ n i a b)

/-- The entries of the matrix `c^{in}`. -/
private def ghostBlock (i n : ℕ) (a b : I) : RectComplex (fun _ : I => Parity.even) L (α + Fintype.card I) :=
  blockC _ L _ i n a b

/-- The matrix entries of the coefficient of `S^k` in the polynomial `R_n`, in the complex. -/
private def polyCoeff (k n : ℕ) (a b : I) : RectComplex (fun _ : I => Parity.even) L (α + Fintype.card I) :=
  toComplex _ L _ (liftCoeff α L n k a b)

local infixr:75 " ⊙ " => prod (𝕜 := 𝕜) (V := RectComplex (fun _ => Parity.even) L _) (-1)
local notation "∂" => T (𝕜 := 𝕜) (V := RectComplex (fun _ : I => Parity.even) L (α + Fintype.card I))
local notation "𝐐" => MatterCurrents.Q (rectMatter (fun _ : I => Parity.even) L (α + Fintype.card I))
local notation "𝐄" => currentBlock α L
local notation "𝐜" => ghostBlock α L
local notation "𝐑" => polyCoeff α L

variable {α L}

/-- The hatted currents are even. -/
private theorem E_homog (n i : ℕ) (a b : I) : proj (𝕜 := 𝕜) Parity.even (𝐄 n i a b) = 𝐄 n i a b := by
  rw [currentBlock, ← VertexAlgHom.map_proj]
  exact congrArg _ (blockE_homog (fun _ : I => .even) L _ n i a b)

/-- The ghosts are odd. -/
private theorem c_homog (i n : ℕ) (a b : I) : proj (𝕜 := 𝕜) Parity.odd (𝐜 i n a b) = 𝐜 i n a b :=
  blockC_homog (fun _ : I => .even) L _ i n a b

/-- `E^{ni} = 0` for `n < i`. -/
private theorem E_eq_zero {n i : ℕ} (h : n < i) (a b : I) : 𝐄 n i a b = 0 := by
  rw [currentBlock, blockE_eq_zero _ L _ (Or.inl h), map_zero]

/-- `c^{in} = 0` for `n ≤ i`. -/
private theorem c_eq_zero {i n : ℕ} (h : n ≤ i) (a b : I) : 𝐜 i n a b = 0 := blockC_eq_zero _ L _ (Or.inl h) a b

/-- The recursion for the polynomials `R_n` in the complex. -/
private theorem R_succ (k n : ℕ) (a b : I) : 𝐑 k (n + 1) a b =
    (if k = 0 then 0 else 𝐑 (k - 1) n a b) - α • ∂ (𝐑 k n a b) +
      ∑ i ∈ Finset.range (n + 1), ∑ e, 𝐄 n i a e ⊙ 𝐑 k i e b := by
  rw [polyCoeff, liftCoeff_succ, map_add, map_sub, map_smul, VertexAlgHom.map_T, map_sum, apply_ite (toComplex _ L _),
    map_zero]
  simp only [map_sum, VertexAlgHom.map_prod]
  rfl

/-! #### Regular products -/

/-- Let the operator products of a vector `x` with the blocks `E^{lj}`, `l < i`, be regular. Then its operator products
with the coefficients of `R_i` are regular, because `R_i` contains only currents of the columns `l < i`. -/
private theorem prod_R {q : Parity} {i : ℕ} {x : RectComplex (fun _ : I => Parity.even) L (α + Fintype.card I)}
    (hx : proj (𝕜 := 𝕜) q x = x)
    (h : ∀ l < i, ∀ (j : ℕ) (a b : I) (m : ℕ), prod (𝕜 := 𝕜) (m : ℤ) x (𝐄 l j a b) = 0) (k : ℕ) (a b : I) (m : ℕ) :
    prod (𝕜 := 𝕜) (m : ℤ) x (𝐑 k i a b) = 0 := by
  induction i using Nat.strong_induction_on generalizing k a b m with
  | _ i ih =>
    rcases i with _ | n
    · rw [polyCoeff, liftCoeff_zero]
      split_ifs
      · rw [map_smul, VertexAlgHom.map_vac, map_smul, prod_vac_nonneg _ _ (Int.natCast_nonneg m), smul_zero]
      · rw [map_zero, map_zero]
    · have h1 : ∀ i ≤ n, ∀ (k : ℕ) (a b : I) (m : ℕ), prod (𝕜 := 𝕜) (m : ℤ) x (𝐑 k i a b) = 0 := fun i hi =>
        ih i (Nat.lt_succ_of_le hi) fun l hl => h l (hl.trans (Nat.lt_succ_of_le hi))
      rw [R_succ, map_add, map_sub, map_smul, VertexAlgebraTools.prod_T_right_of_killed (h1 n le_rfl k a b), smul_zero,
        apply_ite (prod (𝕜 := 𝕜) (m : ℤ) x), map_zero, h1 n le_rfl, ite_self, sub_zero, zero_add, map_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [map_sum]
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [super_modes_comm hx (E_homog n i a e) (h n (Nat.lt_succ_self n) i a e),
        h1 i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), map_zero, smul_zero]

/-- The operator products of `E^{nl}` and `R_i` are regular for `i ≤ l`. -/
private theorem E_R {n l i : ℕ} (hi : i ≤ l) (k : ℕ) (a b c d : I) (m : ℕ) :
    prod (𝕜 := 𝕜) (m : ℤ) (𝐄 n l a b) (𝐑 k i c d) = 0 :=
  prod_R (E_homog n l a b) (fun l' hl' j c d m => by
    rw [currentBlock, currentBlock, ← VertexAlgHom.map_prod, blockE_blockE _ L _ (hl'.trans_le hi), map_zero]) k c d m

/-- The operator products of the ghosts `c^{ln}` and `R_i` are regular for `i ≤ l`. -/
private theorem c_R {l n i : ℕ} (hi : i ≤ l) (k : ℕ) (a b c d : I) (m : ℕ) :
    prod (𝕜 := 𝕜) (m : ℤ) (𝐜 l n a b) (𝐑 k i c d) = 0 := by
  refine prod_R (c_homog l n a b) (fun l' hl' j c d => ?_) k c d m
  refine super_prod_nonneg_symm (E_homog l' j c d) (c_homog l n a b) fun m => ?_
  by_cases h : (l < n ∧ n < L) ∧ j ≤ l'
  · rw [currentBlock, ghostBlock, blockE_blockC L _ h.2 (by omega) h.1.1 h.1.2,
      ite_eq_right (c := j = n ∧ _) fun h => by omega, ite_eq_right (c := l' = l ∧ _) fun h => by omega, sub_zero,
      ite_self]
  · rcases not_and_or.mp h with h | h
    · rw [ghostBlock, blockC_eq_zero _ L _ (by omega), map_zero]
    · rw [E_eq_zero (not_le.mp h), map_zero, LinearMap.zero_apply]

/-- **Associativity**: `(c E) R_i = c (E R_i)` for ghosts `c^{jm}` and hatted currents `E^{nl}` with `j, l ≥ i`. -/
private theorem c_E_R {i j m n l : ℕ} (hj : i ≤ j) (hl : i ≤ l) (k : ℕ) (a b c d e f : I) :
    (𝐜 j m a b ⊙ 𝐄 n l c d) ⊙ 𝐑 k i e f = 𝐜 j m a b ⊙ 𝐄 n l c d ⊙ 𝐑 k i e f := by
  rw [borcherds_normal_order (𝕜 := 𝕜) _ (-1) (c_homog j m a b) (E_homog n l c d),
    finiteSum_eq_single 0 fun r hr => ?_]
  · rw [Nat.cast_zero, show prod (𝕜 := 𝕜) 0 (𝐜 j m a b) (𝐑 k i e f) = 0 from c_R hj k a b e f 0, map_zero, smul_zero,
      add_zero, sub_zero, add_zero]
  · rw [c_R hj, map_zero, smul_zero, add_zero, show (-1 : ℤ) + r = ((r - 1 : ℕ) : ℤ) by omega, E_R hl, map_zero]

/-- **The commutator** of the hatted currents `E^{nl}` and the ghosts `c^{il}`, for `l ≤ n < L`. -/
private theorem E_c {n l : ℕ} (hn : n < L) (hl : l ≤ n) (i : ℕ) (a e f : I)
    (x : RectComplex (fun _ : I => Parity.even) L (α + Fintype.card I)) :
    𝐄 n l a f ⊙ 𝐜 i l f e ⊙ x = 𝐜 i l f e ⊙ 𝐄 n l a f ⊙ x + if i < l then ∂ (𝐜 i n a e) ⊙ x else 0 := by
  split_ifs with hi
  · have h := fun m => blockE_blockC (𝕜 := 𝕜) L (α + Fintype.card I) hl hn hi (hl.trans_lt hn) a f f e m
    have h0 : prod (𝕜 := 𝕜) 0 (𝐄 n l a f) (𝐜 i l f e) = 𝐜 i n a e := by
      refine (h 0).trans ?_
      rw [ite_eq_left rfl, ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (c := n = i ∧ a = e) fun h => by omega, sub_zero]
      rfl
    rw [VertexAlgebraTools.comm_one (E_homog n l a f) (c_homog i l f e)
      (fun r hr => (h r).trans (ite_eq_right (by omega))), h0, Parity.koszulSign_even_left, one_smul, prod_T_left]
    norm_num
  · rw [c_eq_zero (not_lt.mp hi), map_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero, add_zero]

/-! #### The terms in `Q R_{n+1}` -/

/-- The BRST operator commutes with the derivative. -/
private theorem Q_T (x : RectComplex (fun _ : I => Parity.even) L (α + Fintype.card I)) : 𝐐 (∂ x) = ∂ (𝐐 x) := by
  rw [MatterCurrents.Q, VertexAlgebraTools.prod_T_right, Int.cast_zero, zero_smul, add_zero]

/-- The BRST operator is a derivation of the products with the hatted currents. -/
private theorem Q_E (n i : ℕ) (a b : I) (x : RectComplex (fun _ : I => Parity.even) L (α + Fintype.card I)) :
    𝐐 (𝐄 n i a b ⊙ x) = 𝐐 (𝐄 n i a b) ⊙ x + 𝐄 n i a b ⊙ 𝐐 x := by
  have h := prod_zero_deriv (𝕜 := 𝕜) x (-1) (MatterCurrents.q_par (rectMatter (fun _ : I => .even) L _))
    (E_homog (α := α) n i a b)
  rwa [Parity.koszulSign_even_right, one_smul] at h

omit [DecidableEq I] in
/-- A triple sum in another order. -/
private theorem sum_rotate {W : Type*} [AddCommMonoid W] (s : Finset ℕ) (g : I → ℕ → I → W) :
    ∑ e, ∑ l ∈ s, ∑ f, g e l f = ∑ l ∈ s, ∑ f, ∑ e, g e l f := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The terms `(Q E^{ni}) R_i`. -/
private theorem sum_Q_E_R {n i : ℕ} (hn : n < L) (hi : i ≤ n) (k : ℕ) (a b : I) :
    ∑ e, 𝐐 (𝐄 n i a e) ⊙ 𝐑 k i e b =
      ∑ l ∈ Finset.range n, ∑ f, 𝐜 l n a f ⊙ (∑ e, 𝐄 l i f e ⊙ 𝐑 k i e b) -
        ∑ l ∈ Finset.range (n + 1), ∑ f, ∑ e, 𝐜 i l f e ⊙ 𝐄 n l a f ⊙ 𝐑 k i e b +
        (α + Fintype.card I - (n - i + 1) * Fintype.card I) • ∑ e, ∂ (𝐜 i n a e) ⊙ 𝐑 k i e b +
        ∑ e, 𝐜 i (n + 1) a e ⊙ 𝐑 k i e b - if 0 < i then ∑ e, 𝐜 (i - 1) n a e ⊙ 𝐑 k i e b else 0 := by
  have h1 : ∀ l f e, (𝐜 l n a f ⊙ 𝐄 l i f e) ⊙ 𝐑 k i e b = 𝐜 l n a f ⊙ 𝐄 l i f e ⊙ 𝐑 k i e b := fun l f e => by
    by_cases h : i ≤ l
    · exact c_E_R h le_rfl k a f f e e b
    · simp only [E_eq_zero (not_le.mp h), map_zero, LinearMap.zero_apply]
  have h2 : ∀ l f e, (𝐜 i l f e ⊙ 𝐄 n l a f) ⊙ 𝐑 k i e b = 𝐜 i l f e ⊙ 𝐄 n l a f ⊙ 𝐑 k i e b := fun l f e => by
    by_cases h : i ≤ l
    · exact c_E_R le_rfl h k f e a f e b
    · simp only [c_eq_zero (not_le.mp h).le, map_zero, LinearMap.zero_apply]
  have h3 : ∀ e, 𝐐 (𝐄 n i a e) = ∑ l ∈ Finset.range n, ∑ f, 𝐜 l n a f ⊙ 𝐄 l i f e -
      ∑ l ∈ Finset.range (n + 1), ∑ f, 𝐜 i l f e ⊙ 𝐄 n l a f +
      (α + Fintype.card I - (n - i + 1) * Fintype.card I) • ∂ (𝐜 i n a e) + 𝐜 i (n + 1) a e -
      if 0 < i then 𝐜 (i - 1) n a e else 0 := fun e => Q_blockE L (α + (Fintype.card I : 𝕜)) hi hn a e
  simp only [h3, map_sub, map_add, map_smul, map_sum, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, h1, h2, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [sum_rotate, sum_rotate]
  split_ifs
  · rfl
  · simp only [map_zero, LinearMap.zero_apply, Finset.sum_const_zero]

/-- The terms `E^{nl} (Q R_l)`, if `Q R_l = ∑_{i < l} c^{il} R_i`. -/
private theorem sum_E_Q_R {n l : ℕ} (hn : n < L) (hl : l ≤ n) (k : ℕ) (a b : I)
    (h : ∀ f, 𝐐 (𝐑 k l f b) = ∑ i ∈ Finset.range l, ∑ e, 𝐜 i l f e ⊙ 𝐑 k i e b) :
    ∑ f, 𝐄 n l a f ⊙ 𝐐 (𝐑 k l f b) = ∑ i ∈ Finset.range (n + 1),
      (∑ f, ∑ e, 𝐜 i l f e ⊙ 𝐄 n l a f ⊙ 𝐑 k i e b +
        if i < l then (Fintype.card I : 𝕜) • ∑ e, ∂ (𝐜 i n a e) ⊙ 𝐑 k i e b else 0) := by
  -- the ghosts `c^{il}` vanish for `i ≥ l`
  have h1 : ∀ f, 𝐐 (𝐑 k l f b) = ∑ i ∈ Finset.range (n + 1), ∑ e, 𝐜 i l f e ⊙ 𝐑 k i e b := fun f => by
    rw [h]
    refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun i _ hi => Finset.sum_eq_zero fun e _ => ?_
    rw [c_eq_zero (not_lt.mp fun h => hi (Finset.mem_range.mpr h)), map_zero, LinearMap.zero_apply]
  simp only [h1, map_sum, E_c hn hl]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.sum_add_distrib]
  split_ifs
  · rw [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  · simp only [Finset.sum_const_zero]

omit [Algebra ℚ 𝕜] in
/-- There are `n - i` numbers `l` with `i < l ≤ n`. -/
private theorem sum_lt {W : Type*} [AddCommGroup W] [Module 𝕜 W] {n i : ℕ} (hi : i ≤ n) (x : W) :
    ∑ l ∈ Finset.range (n + 1), (if i < l then x else 0) = ((n : 𝕜) - i) • x := by
  have h : (Finset.range (n + 1)).filter (fun l => i < l) = Finset.Ioc i n := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    omega
  rw [← Finset.sum_filter, h, Finset.sum_const, Nat.card_Ioc, ← Nat.cast_smul_eq_nsmul 𝕜, Nat.cast_sub hi]

/-- The terms `c^{ln} (E^{li} R_i)` add up to `∑_{l < n} c^{ln} (R_{l+1} - S R_l)`, by the recursion for `R_{l+1}`. -/
private theorem sum_c_E_R (k n : ℕ) (a b : I) :
    ∑ i ∈ Finset.range (n + 1), ∑ l ∈ Finset.range n, ∑ f, 𝐜 l n a f ⊙ (∑ e, 𝐄 l i f e ⊙ 𝐑 k i e b) =
      ∑ l ∈ Finset.range n, ∑ f, 𝐜 l n a f ⊙ 𝐑 k (l + 1) f b -
        ∑ l ∈ Finset.range n, ∑ f, 𝐜 l n a f ⊙ (if k = 0 then 0 else 𝐑 (k - 1) l f b) +
        α • ∑ l ∈ Finset.range n, ∑ f, 𝐜 l n a f ⊙ ∂ (𝐑 k l f b) := by
  rw [Finset.sum_comm]
  simp only [Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l hl => Finset.sum_comm.trans (Finset.sum_congr rfl fun f _ => ?_)
  have hl := Finset.mem_range.mp hl
  -- the blocks `E^{li}` vanish for `i > l`
  rw [← map_sum, ← map_smul, ← map_sub, ← map_add, R_succ, Finset.sum_subset
    (Finset.range_subset_range.mpr (by omega : l + 1 ≤ n + 1)) fun i _ hi => Finset.sum_eq_zero fun e _ => by
      rw [E_eq_zero (not_le.mp fun h => hi (Finset.mem_range.mpr (Nat.lt_succ_of_le h))), map_zero,
        LinearMap.zero_apply]]
  exact congrArg _ (by abel)

/-- The coefficients of `∂c^{in} R_i` in the terms `(Q E^{ni}) R_i` and `E^{nl} (Q R_l)`, `l ≤ n`, add up to
`(Ψ - K(n - i + 1)) + K(n - i) = α`. -/
private theorem sum_derivative (k n : ℕ) (a b : I) :
    ∑ i ∈ Finset.range (n + 1), (α + Fintype.card I - (n - i + 1) * Fintype.card I) •
        ∑ e, ∂ (𝐜 i n a e) ⊙ 𝐑 k i e b +
      ∑ l ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1),
        (if i < l then (Fintype.card I : 𝕜) • ∑ e, ∂ (𝐜 i n a e) ⊙ 𝐑 k i e b else 0) =
      α • ∑ i ∈ Finset.range n, ∑ e, ∂ (𝐜 i n a e) ⊙ 𝐑 k i e b := by
  have h : ∑ i ∈ Finset.range (n + 1), ∑ e, ∂ (𝐜 i n a e) ⊙ 𝐑 k i e b =
      ∑ i ∈ Finset.range n, ∑ e, ∂ (𝐜 i n a e) ⊙ 𝐑 k i e b := by
    rw [Finset.sum_range_succ, add_eq_left]
    simp only [c_eq_zero (le_refl n), map_zero, LinearMap.zero_apply, Finset.sum_const_zero]
  rw [← h, Finset.smul_sum, Finset.sum_comm (s := Finset.range (n + 1)) (t := Finset.range (n + 1)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [sum_lt (𝕜 := 𝕜) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  module

/-- `Q R_n = ∑_{i < n} c^{in} R_i` for `n ≤ L`. -/
private theorem Q_R {n : ℕ} (hn : n ≤ L) (k : ℕ) (a b : I) :
    𝐐 (𝐑 k n a b) = ∑ i ∈ Finset.range n, ∑ e, 𝐜 i n a e ⊙ 𝐑 k i e b := by
  induction n using Nat.strong_induction_on generalizing k a b with
  | _ n ih =>
    rcases n with _ | n
    · rw [polyCoeff, liftCoeff_zero, Finset.sum_range_zero]
      split_ifs
      · rw [map_smul, VertexAlgHom.map_vac, map_smul, MatterCurrents.Q, prod_vac_nonneg _ _ le_rfl,
          smul_zero]
      · rw [map_zero, map_zero]
    have hi : ∀ i ∈ Finset.range (n + 1), i ≤ n := fun i hi => Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h0 := ih n (Nat.lt_succ_self n) (Nat.le_of_succ_le hn)
    -- the two terms of `S (Q R_n)`
    have h1 : 𝐐 (if k = 0 then 0 else 𝐑 (k - 1) n a b) =
        ∑ i ∈ Finset.range n, ∑ e, 𝐜 i n a e ⊙ (if k = 0 then 0 else 𝐑 (k - 1) i e b) := by
      split_ifs
      · simp only [map_zero, Finset.sum_const_zero]
      · exact h0 _ _ _
    have h2 : 𝐐 (∂ (𝐑 k n a b)) = ∑ i ∈ Finset.range n, ∑ e, ∂ (𝐜 i n a e) ⊙ 𝐑 k i e b +
        ∑ i ∈ Finset.range n, ∑ e, 𝐜 i n a e ⊙ ∂ (𝐑 k i e b) := by
      rw [Q_T, h0]
      simp only [map_sum, T_prod, Finset.sum_add_distrib]
    -- the terms `(Q E^{ni}) R_i` and `E^{nl} (Q R_l)`
    have h3 := Finset.sum_congr rfl fun i h => sum_Q_E_R (α := α) hn (hi i h) k a b
    have h4 := Finset.sum_congr rfl fun l h => sum_E_Q_R hn (hi l h) k a b fun f =>
      ih l (Finset.mem_range.mp h) ((hi l h).trans (Nat.le_of_succ_le hn)) k f b
    -- the terms `c^{i-1,n} R_i`
    have h5 : ∑ i ∈ Finset.range (n + 1), (if 0 < i then ∑ e, 𝐜 (i - 1) n a e ⊙ 𝐑 k i e b else 0) =
        ∑ i ∈ Finset.range n, ∑ e, 𝐜 i n a e ⊙ 𝐑 k (i + 1) e b := by
      rw [Finset.sum_range_succ']
      simp only [Nat.succ_pos, ite_true, lt_irrefl, ite_false, add_zero, Nat.add_sub_cancel]
    rw [R_succ, map_add, map_sub, map_smul, h1, h2, map_sum]
    simp only [map_sum, Q_E, Finset.sum_add_distrib]
    rw [h3, h4]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [sum_c_E_R, h5, Finset.sum_comm (s := Finset.range (n + 1)) (t := Finset.range (n + 1))]
    linear_combination (norm := module) sum_derivative (α := α) (L := L) k n a b

variable (α L)

/-- **The BRST operator on the polynomials `R_n`**: `Q R_n = ∑_{i < n} c^{in} R_i` for `n ≤ L`, as an equation for
polynomials in `S` whose coefficients are matrices. For `n = L` the right side is zero, because there are no ghosts
`c^{iL}`. -/
theorem Q_liftCoeff {n : ℕ} (hn : n ≤ L) (k : ℕ) (a b : I) :
    (rectMatter (fun _ : I => .even) L (α + Fintype.card I)).Q (toComplex _ L _ (liftCoeff α L n k a b)) =
      ∑ i ∈ Finset.range n, ∑ e, blockC _ L _ i n a e ⊙ toComplex _ L _ (liftCoeff α L i k e b) := Q_R hn k a b

/-- **The vectors `Ûₛ` are closed**: at the level `Ψ = α + K` the BRST operator annihilates their images in the complex.
This holds for every `α`, also at the critical level `Ψ = 0`. -/
theorem Q_closedLift (s : ℕ) (a b : I) :
    (rectMatter (fun _ : I => .even) L (α + Fintype.card I)).Q (toComplex _ L _ (closedLift α L s a b)) = 0 := by
  unfold closedLift
  split_ifs
  · rw [Q_liftCoeff α L le_rfl]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun e _ => ?_
    rw [blockC_eq_zero _ L _ (Or.inr le_rfl), map_zero, LinearMap.zero_apply]
  · rw [map_zero, map_zero]

end Closed

/-! ### The projection to the columns -/

section Columns

variable {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] (α : 𝕜) (L : ℕ)

omit [Fintype I] in
/-- The image of the matrix unit `x = E_{(n,a),(i,b)}` under the projection to the columns: the current of `E_ab` in the
copy `n` for `n = i`, and zero for `n ≠ i`. -/
def columnCur (x : Row L I × Row L I) : AffineCopies I α := if x.1.1 = x.2.1 then cur α x.1.1 x.1.2 x.2.2 else 0

omit [Fintype I] in
/-- The products of the images vanish, if one of the matrix units belongs to two different columns. -/
private theorem prod_columnCur {x y : Row L I × Row L I} (h : ¬ (x.1.1 = x.2.1 ∧ y.1.1 = y.2.1)) (m : ℤ) :
    prod (𝕜 := 𝕜) m (columnCur α L x) (columnCur α L y) = 0 := by
  unfold columnCur
  rcases not_and_or.mp h with h | h
  · rw [ite_eq_right h, map_zero, LinearMap.zero_apply]
  · rw [ite_eq_right h, map_zero]

/-- **The projection of `𝔭` to its columns** is a homomorphism of Lie algebras that is compatible with the forms, for
the level `Ψ = α + K`. So the vectors `columnCur` have the operator products of the hatted currents. -/
theorem columnCur_hasOPE :
    HasOPE (negOPE (fun _ : I => Parity.even) L (α + Fintype.card I)) fun x : Neg L I => columnCur α L x.1 where
  homog x := VertexAlgebra.proj_even_eq (𝕜 := 𝕜) (columnCur α L x.1)
  zero x y := by
    rw [linComb_negOPE _ L _ x y (columnCur α L)]
    change _ = _ + (0 : 𝕜) • _
    rw [zero_smul, add_zero]
    obtain ⟨⟨⟨i, a⟩, ⟨i', b⟩⟩, hx⟩ := x
    obtain ⟨⟨⟨j, c⟩, ⟨j', d⟩⟩, hy⟩ := y
    unfold deg at hx hy
    by_cases h : i = i' ∧ j = j'
    · obtain ⟨rfl, rfl⟩ := h
      simp only [columnCur, ite_true, Prod.mk.injEq, Parity.even_add, Parity.koszulSign_even_left, one_smul]
      by_cases h : i = j
      · subst h
        simp only [ite_true, true_and, cur_zero, dl, ite_smul, one_smul, zero_smul, eq_comm (a := b), eq_comm (a := d)]
      · simp only [h, Ne.symm h, false_and, ite_false, sub_zero]
        exact cur_ne α (fun e => h (Fin.ext e)) a b c d 0
    · -- if one of the matrix units belongs to two different columns, then so do the matrix units in the bracket
      rw [prod_columnCur α L h]
      simp only [columnCur, Prod.mk.injEq, Parity.even_add, Parity.koszulSign_even_left, one_smul]
      dsimp only at hx hy
      rw [ite_eq_right_iff.mpr fun e1 => ite_eq_right fun e2 => h ?_,
        ite_eq_right_iff.mpr fun e1 => ite_eq_right fun e2 => h ?_, sub_zero]
      all_goals
        have e1 := congrArg Fin.val e1.1
        have e2 := congrArg Fin.val e2
        exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  one x y := by
    change _ = columnForm (fun _ : I => Parity.even) L (α + (Fintype.card I : 𝕜)) x.1 y.1 • _
    obtain ⟨⟨⟨i, a⟩, ⟨i', b⟩⟩, hx⟩ := x
    obtain ⟨⟨⟨j, c⟩, ⟨j', d⟩⟩, hy⟩ := y
    dsimp only [columnForm]
    by_cases h : i = i' ∧ j = j'
    · obtain ⟨rfl, rfl⟩ := h
      simp only [columnCur, ite_true]
      by_cases h : i = j
      · subst h
        rw [cur_one, ite_eq_left ⟨sub_self _, sub_self _, rfl⟩, sdim_even, add_sub_cancel_right]
        simp only [strForm, strace, sgn_even, dl, Prod.mk.injEq, true_and, eq_comm (a := c) (b := b),
          and_comm (a := b = c), ite_and, mul_ite, mul_one, mul_zero]
      · rw [ite_eq_right fun e => h e.2.2, zero_smul]
        exact cur_ne α (fun e => h (Fin.ext e)) a b c d 1
    · rw [prod_columnCur α L h, ite_eq_right fun e => ?_, zero_smul]
      obtain ⟨e1, e2, -⟩ := e
      unfold deg at e1 e2
      dsimp only at e1 e2
      exact h ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  ge_two x y m hm := by
    unfold columnCur
    split_ifs
    · exact cur_ge_two α _ _ _ _ _ _ hm
    · rw [map_zero]
    · rw [map_zero, LinearMap.zero_apply]
    · rw [map_zero]

/-- **The projection to the columns**: the homomorphism from the affine algebra of `𝔭` to the commuting copies of the
affine vertex algebra of `𝔤𝔩_K` that maps the generator `Ê_{(n,a),(i,b)}` to the current of `E_ab` in the copy `n` for
`n = i`, and to zero for `i < n`. -/
def toColumns : VertexAlgHom 𝕜 (NegAlgebra (fun _ : I => Parity.even) L (α + Fintype.card I)) (AffineCopies I α) :=
  (columnCur_hasOPE α L).lift

/-- The images of the blocks `E^{ni}` under the projection to the columns. -/
theorem toColumns_blockE {n : ℕ} (hn : n < L) (i : ℕ) (a b : I) :
    toColumns α L (blockE _ L _ n i a b) = if n = i then cur α n a b else 0 := by
  by_cases hi : i ≤ n
  · have h : deg (((⟨n, hn⟩, a), (⟨i, hi.trans_lt hn⟩, b)) : Row L I × Row L I) ≤ 0 := by
      unfold deg; dsimp only; omega
    rw [blockE_eq _ L _ hn (hi.trans_lt hn), negE_eq _ L _ ⟨_, h⟩, toColumns, HasOPE.lift_gen, columnCur]
    simp only [Fin.mk.injEq]
  · rw [blockE_eq_zero _ L _ (by omega), map_zero, ite_eq_right (by omega)]

/-- The projection to the columns maps the coefficient of `S^k` in `R_n`, `n ≤ L`, to the coefficient `U_{n-k}` of the
Miura operator with `n` factors. -/
theorem toColumns_liftCoeff {n k s : ℕ} (hn : n ≤ L) (h : k + s = n) (a b : I) :
    toColumns α L (liftCoeff α L n k a b) = miura α n s a b := by
  induction n generalizing k s a b with
  | zero =>
    obtain ⟨rfl, rfl⟩ : k = 0 ∧ s = 0 := by omega
    rw [liftCoeff_self, map_smul, VertexAlgHom.map_vac, miura_zero]
  | succ n ih =>
    rcases s with _ | s
    · obtain rfl : k = n + 1 := by omega
      rw [liftCoeff_self, map_smul, VertexAlgHom.map_vac, miura_zero]
    · have ih : ∀ {k s : ℕ}, k + s = n → ∀ a b, toColumns α L (liftCoeff α L n k a b) = miura α n s a b :=
        fun h => ih (Nat.le_of_succ_le hn) h
      have h1 : toColumns α L (if k = 0 then 0 else liftCoeff α L n (k - 1) a b) = miura α n (s + 1) a b := by
        split_ifs with hk
        · rw [map_zero, miura_eq_zero α (by omega)]
        · exact ih (by omega) a b
      -- only the diagonal block `E^{nn}` contributes to the sum
      have h2 : ∀ i ∈ Finset.range (n + 1), i ≠ n → toColumns α L (∑ e, prod (𝕜 := 𝕜) (-1) (blockE _ L _ n i a e)
          (liftCoeff α L i k e b)) = 0 := fun i _ hi => by
        simp only [map_sum, VertexAlgHom.map_prod, toColumns_blockE α L hn, ite_eq_right (Ne.symm hi), map_zero,
          LinearMap.zero_apply, Finset.sum_const_zero]
      rw [liftCoeff_succ, map_add, map_sub, map_smul, VertexAlgHom.map_T, h1, ih (by omega : k + s = n), map_sum,
        Finset.sum_eq_single_of_mem n (Finset.self_mem_range_succ n) h2, miura_succ, map_sum, sub_add_eq_add_sub]
      simp only [VertexAlgHom.map_prod, toColumns_blockE α L hn, ite_true, ih (by omega : k + s = n)]

/-- **The projection to the columns maps `Ûₛ` to the coefficient `Uₛ`** of the matrix Miura operator with `L`
factors. -/
theorem toColumns_closedLift (s : ℕ) (a b : I) : toColumns α L (closedLift α L s a b) = miura α L s a b := by
  unfold closedLift
  split_ifs with h
  · exact toColumns_liftCoeff α L le_rfl (Nat.sub_add_cancel h) a b
  · rw [map_zero, miura_eq_zero α (not_le.mp h)]

end Columns

/-! ### The conformal weight -/

section Weight

variable {𝕜 : Type*} [CommRing 𝕜]

/-- **The conformal weights** in the affine algebra of `𝔭`: the weight of `Ê_rs` is `1 + col r - col s`. -/
def rectWeight (p : I → Parity) (L : ℕ) (Ψ : 𝕜) : Weight (negOPE p L Ψ) where
  scale := 1
  wt x := 1 + ((x.1.1.1 : ℕ) - (x.1.2.1 : ℕ))
  lin x y z hz := by
    have h := Finsupp.mem_support_iff.mp hz
    have h := deg_of_mem_support (𝕜 := 𝕜) p (x := x.1) (y := y.1) (c := z.1) (Finsupp.mem_support_iff.mpr h)
    have hx := x.2
    have hy := y.2
    have hz := z.2
    unfold deg at h hx hy hz
    omega
  simple _ _ _ := rfl
  double x y h := ite_eq_right fun ⟨hx, hy, _⟩ => h <| by
    unfold deg at hx hy
    omega

/-- The block `E^{ni}` has the conformal weight `1 + n - i`. -/
theorem energy_blockE (p : I → Parity) (L : ℕ) (Ψ : 𝕜) (n i : ℕ) (a b : I) :
    (rectWeight p L Ψ).energy (blockE p L Ψ n i a b) = (1 + n - i : 𝕜) • blockE p L Ψ n i a b := by
  unfold blockE negE
  split_ifs with h h1
  · unfold deg at h1
    dsimp only at h1
    rw [Weight.energy_gen]
    change ((1 + (n - i) : ℕ) : 𝕜) • _ = _
    rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one, add_sub_assoc]
  · rw [map_zero, smul_zero]
  · rw [map_zero, smul_zero]

variable [Algebra ℚ 𝕜] (α : 𝕜) (L : ℕ)

/-- The coefficient of `S^k` in `R_n` has the conformal weight `n - k`. -/
theorem energy_liftCoeff (n k : ℕ) (a b : I) :
    (rectWeight _ L _).energy (liftCoeff α L n k a b) = ((n : 𝕜) - k) • liftCoeff α L n k a b := by
  set w := rectWeight (fun _ : I => Parity.even) L (α + (Fintype.card I : 𝕜))
  have hvac : w.energy (vac (𝕜 := 𝕜)) = 0 := w.energy_vac
  induction n using Nat.strong_induction_on generalizing k a b with
  | _ n ih =>
    rcases n with _ | n
    · rw [liftCoeff_zero]
      split_ifs with hk
      · rw [hk, map_smul, hvac, sub_self, smul_zero, zero_smul]
      · rw [map_zero, smul_zero]
    · -- the three terms of the recursion
      have h1 : w.energy (if k = 0 then 0 else liftCoeff α L n (k - 1) a b) =
          (((n + 1 : ℕ) : 𝕜) - k) • if k = 0 then 0 else liftCoeff α L n (k - 1) a b := by
        split_ifs with hk
        · rw [map_zero, smul_zero]
        · rw [ih n (Nat.lt_succ_self n), Nat.cast_pred (Nat.pos_of_ne_zero hk)]
          push_cast
          module
      have h2 : w.energy (T (𝕜 := 𝕜) (liftCoeff α L n k a b)) =
          (((n + 1 : ℕ) : 𝕜) - k) • T (𝕜 := 𝕜) (liftCoeff α L n k a b) := by
        rw [← prod_neg_two_vac, Weight.energy_prod, ih n (Nat.lt_succ_self n), hvac, map_zero, map_smul,
          LinearMap.smul_apply, show w.scale = 1 from rfl]
        push_cast
        module
      have h3 : ∀ i ∈ Finset.range (n + 1), ∀ e, w.energy (prod (𝕜 := 𝕜) (-1) (blockE _ L _ n i a e)
          (liftCoeff α L i k e b)) = (((n + 1 : ℕ) : 𝕜) - k) •
            prod (𝕜 := 𝕜) (-1) (blockE _ L _ n i a e) (liftCoeff α L i k e b) := fun i hi e => by
        rw [Weight.energy_prod, ih i (Finset.mem_range.mp hi), energy_blockE, map_smul, map_smul, LinearMap.smul_apply]
        push_cast
        module
      rw [liftCoeff_succ, map_add, map_sub, map_smul, h1, h2, map_sum, smul_add, smul_sub, Finset.smul_sum, smul_comm α]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [map_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun e _ => h3 i hi e

/-- **The vector `Ûₛ` has the conformal weight `s`.** -/
theorem energy_closedLift (s : ℕ) (a b : I) :
    (rectWeight _ L _).energy (closedLift α L s a b) = (s : 𝕜) • closedLift α L s a b := by
  unfold closedLift
  split_ifs with h
  · rw [energy_liftCoeff, Nat.cast_sub h, sub_sub_cancel]
  · rw [map_zero, smul_zero]

end Weight

/-! ### The leading term -/

section Leading

variable {𝕜 : Type*} [CommRing 𝕜]

/-- The block `E^{ni}`, `i ≤ n`, has the rank `2(n - i) + 1`. -/
theorem blockE_mem_rankLT (p : I → Parity) (L : ℕ) (Ψ : 𝕜) (n i : ℕ) (a b : I) :
    blockE p L Ψ n i a b ∈ rankLT (negOPE p L Ψ) (fun x => extRank L I (.inl x)) (2 * (n - i) + 2) := by
  unfold blockE negE
  split_ifs with h h1
  · exact word_mem_rankLT (D := negOPE p L Ψ) (l := [(⟨((⟨n, h.1⟩, a), (⟨i, h.2⟩, b)), h1⟩, -1)]) (by simp)
      (by simp [extRank])
  · exact zero_mem _
  · exact zero_mem _

variable [Algebra ℚ 𝕜] (α : 𝕜) (L : ℕ)

/-- **The leading terms of the coefficients of `R_n`.** For `n = k + s + 1` the coefficient of `S^k` in `R_n` is the sum
of the generators `∑_{j ≤ k} E^{s+j,j}`, which have the rank `2s + 1`, and of a vector of lower rank. -/
theorem liftCoeff_sub_mem_rankLT {n k s : ℕ} (h : k + (s + 1) = n) (a b : I) :
    liftCoeff α L n k a b - ∑ j ∈ Finset.range (k + 1), blockE _ L _ (s + j) j a b ∈
      rankLT (negOPE _ L _) (fun x => extRank L I (.inl x)) (2 * s + 1) := by
  have hρ := extRank_inl_isRank (fun _ : I => Parity.even) L (α + (Fintype.card I : 𝕜))
  induction n using Nat.strong_induction_on generalizing k s a b with
  | _ n ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨k + s, by omega⟩
    -- the rank of the coefficient of `S^k` in `R_i`, `i ≤ n`
    have h1 : ∀ i, k ≤ i → i ≤ n → ∀ a b, liftCoeff α L i k a b ∈
        rankLT (negOPE _ L _) (fun x => extRank L I (.inl x)) (2 * (i - k) - 1 + 1) := by
      intro i hk hi a b
      rcases eq_or_lt_of_le hk with rfl | hk
      · rw [liftCoeff_self, Nat.sub_self]
        exact Submodule.smul_mem _ _ (word_mem_rankLT (l := []) (by simp) Nat.zero_lt_one)
      · refine rankLT_mono (by omega) ((Submodule.sub_mem_iff_left _ (Submodule.sum_mem _ fun j _ => ?_)).mp
          (rankLT_mono (Nat.le_succ _) (ih i (by omega) (k := k) (s := i - k - 1) (by omega) a b)))
        have h2 := blockE_mem_rankLT (fun _ : I => Parity.even) L (α + (Fintype.card I : 𝕜)) (i - k - 1 + j) j a b
        rwa [Nat.add_sub_cancel] at h2
    -- the coefficient of `S^{k-1}` in `R_n`
    have h2 : (if k = 0 then 0 else liftCoeff α L n (k - 1) a b) - ∑ j ∈ Finset.range k, blockE _ L _ (s + j) j a b ∈
        rankLT (negOPE _ L _) (fun x => extRank L I (.inl x)) (2 * s + 1) := by
      split_ifs with hk
      · rw [hk, Finset.sum_range_zero, sub_zero]; exact zero_mem _
      · have h3 := ih n (Nat.lt_succ_self n) (k := k - 1) (s := s) (by omega) a b
        rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)] at h3
    -- the derivative of the coefficient of `S^k` in `R_n`
    have h3 : T (𝕜 := 𝕜) (liftCoeff α L n k a b) ∈ rankLT (negOPE _ L _) (fun x => extRank L I (.inl x)) (2 * s + 1) :=
      T_mem_rankLT hρ (rankLT_mono (by omega) (h1 n (by omega) le_rfl a b))
    -- the products `E^{ni} R_i`; the term with `i = k` is `E^{nk}`
    have h4 : ∑ i ∈ Finset.range (n + 1), ∑ e, prod (𝕜 := 𝕜) (-1) (blockE _ L _ n i a e) (liftCoeff α L i k e b) -
        blockE _ L _ (s + k) k a b ∈ rankLT (negOPE _ L _) (fun x => extRank L I (.inl x)) (2 * s + 1) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_range.mpr (by omega : k < n + 1)), add_sub_assoc]
      simp only [liftCoeff_self, map_smul, prod_vac_neg_one, sum_dl_smul']
      rw [show n = s + k by omega, sub_self, add_zero]
      refine Submodule.sum_mem _ fun i hi => Submodule.sum_mem _ fun e _ => ?_
      obtain ⟨hi, hi'⟩ := Finset.mem_erase.mp hi
      have hi' := Finset.mem_range.mp hi'
      rcases lt_or_gt_of_ne hi with hi | hi
      · rw [liftCoeff_eq_zero α L hi, map_zero]; exact zero_mem _
      · exact rankLT_mono (by omega) (prod_mem_rankLT hρ (blockE_mem_rankLT _ L _ (s + k) i a e)
          (h1 i hi.le (by omega) e b) (-1))
    rw [liftCoeff_succ, Finset.sum_range_succ (fun j => blockE _ L _ (s + j) j a b)]
    convert add_mem (sub_mem h2 (Submodule.smul_mem _ α h3)) h4 using 1
    abel

/-- **The leading term of `Û_{s+1}`** is `t^{(s+1)} = ∑_j E^{s+j,j}`, a sum of generators of the rank `2s + 1`: the
difference has a lower rank. In the sum `j` runs over the columns with `s + j < L`. The other terms are zero. -/
theorem closedLift_sub_mem_rankLT (s : ℕ) (a b : I) :
    closedLift α L (s + 1) a b - ∑ j ∈ Finset.range L, blockE _ L _ (s + j) j a b ∈
      rankLT (negOPE _ L _) (fun x => extRank L I (.inl x)) (2 * s + 1) := by
  unfold closedLift
  split_ifs with h
  · rw [← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : L - (s + 1) + 1 ≤ L)) fun j _ hj =>
      blockE_eq_zero _ L _ (Or.inr (by have := Finset.mem_range.not.mp hj; omega)) a b]
    exact liftCoeff_sub_mem_rankLT α L (Nat.sub_add_cancel h) a b
  · rw [Finset.sum_eq_zero fun j _ => blockE_eq_zero _ L _ (Or.inr (by omega)) a b, sub_zero]
    exact zero_mem _

end Leading

end RectangularW.Reduction
