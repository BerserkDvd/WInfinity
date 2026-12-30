module

public import VertexAlgebraTools.FreePairs.InvariantBilinears
public import VertexAlgebraTools.FreePairs.FockSpace

import VertexAlgebraTools.OperatorProducts.AffineGlAndPairsBasis
import VertexAlgebraTools.FreePairs.InvariantTensors
import VertexAlgebraTools.FreePairs.TaylorFormula
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The first fundamental theorem of invariant theory for `𝔤𝔩(M|L)`

Let `y_a, x_a`, `a ∈ I`, be the free pairs with parities `p`. The field `y_a` transforms like the basis vectors of the
defining representation of `𝔤𝔩(M|L)`, and `x_a` like the dual basis. The operators

    `biOp p m n = ∑_a y_a₍₋ₘ₋₁₎ x_a₍₋ₙ₋₁₎`

commute with `𝔤𝔩(M|L)`. The theorem says that the invariant vectors in the algebra of the pairs are the combinations of
the products of these operators, applied to the vacuum (`pairInv_eq_span`). The field `K` has characteristic zero, and
`M` and `L` are arbitrary, possibly equal. Over `ℂ` the theorem is due to Sergeev, arXiv:math/9810113, Corollary 1.1.1.

*Proof.* Let `f` be an invariant vector. One can assume that `f` has a fixed number `s` of letters `y`
(`FreePairs.pairInv_le_iSup`). Then it also has `s` letters `x`, because the central element of `𝔤𝔩(M|L)` is the
difference of the two numbers.

1. By Taylor's formula, used for the letters `x` and then for the letters `y`, a nonzero multiple of `f` is a sum of
   vectors

       `∑_{a, b} ± T_{ba} X_0 ⋯ X_{s-1} Y_{s-1} ⋯ Y_0 |0⟩`,

   where `X_i` is a creation operator of the field `x_{a_i}`, and `Y_i` one of the field `y_{b_i}`. The modes of these
   operators do not depend on `a` and `b`. The coefficients `T_{ba}` are obtained from `f` with `2s` annihilation
   operators.
2. The matrix `T` commutes with `𝔤𝔩(M|L)`, because `f` is invariant. So it is a combination of signed permutations
   (`SignedTensors.Oscillators.exists_sum_perm`). The sum over `b` replaces the indices `b_i` by `a_i` and permutes
   the modes of the operators `Y_i` (`coeff_perm`).
3. In the sum over `a` the two innermost factors `X_{s-1} Y_{s-1}` form an operator `biOp`, up to a sign. It commutes
   with all creation operators. Then the next two factors form such an operator, and so on (`sum_asc_mul_desc`).
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra LinearOPE

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I]

/-- The operator `∑_a y_a₍₋₁₋ₘ₎x_a₍₋₁₋ₙ₎` on the algebra of the pairs. -/
def biOp (p : I → Parity) (m n : ℕ) : Module.End K (FreePairs K p) :=
  FreePairs.biModes K (Voa.gen (pairOPE K p)) (-1 - m) (-1 - n)

namespace FreePairs

open SignedTensors

variable {p : I → Parity}

/-! ### Products of the operators `biOp` -/

/-- The operators `biOp` are sums of products of two creation operators. -/
private theorem biOp_eq (m n : ℕ) : biOp (K := K) p m n = ∑ a, yCre K p m a * xCre K p n a := by
  refine Finset.sum_congr rfl fun a _ => LinearMap.ext fun v => ?_
  rw [LinearMap.comp_apply, Voa.prod_gen, Voa.prod_gen, show (-1 : ℤ) - m = -m - 1 by ring,
    show (-1 : ℤ) - n = -n - 1 by ring]
  rfl

/-- The operators `biOp` commute with the creation operators. -/
private theorem biOp_mul_yCre (m n j : ℕ) (e : I) : biOp (K := K) p m n * yCre K p j e = yCre K p j e * biOp p m n := by
  rw [biOp_eq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_assoc, xCre_yCre, mul_smul_comm, ← mul_assoc, yCre_yCre K p m j, smul_mul_assoc, smul_smul,
    Parity.koszulSign_mul_self, one_smul, mul_assoc]

/-- The contraction of a product of creation operators for the letters `x` with a product for the letters `y` is, up
to a sign, a product of the operators `biOp`. -/
private theorem sum_asc_mul_desc : ∀ {k : ℕ} (n m : Fin k → ℕ), ∃ l : List (ℕ × ℕ),
    ∑ a : Fin k → I, (∏ i, -sgn K (p (a i))) • (asc (fun j => xCre K p (n j)) a * desc (fun j => yCre K p (m j)) a) =
      (-1 : K) ^ k • (l.map fun x => biOp p x.1 x.2).prod := by
  intro k
  induction k with
  | zero => exact fun n m => ⟨[], by simp [asc, desc]⟩
  | succ k ih =>
    intro n m
    obtain ⟨l, hl⟩ := ih (fun j => n j.succ) fun j => m j.succ
    refine ⟨(m 0, n 0) :: l, ?_⟩
    set B := (l.map fun x => biOp (K := K) p x.1 x.2).prod with hB
    -- the products of the operators `biOp` commute with the creation operators
    have h1 : ∀ e, B * yCre K p (m 0) e = yCre K p (m 0) e * B := fun e => by
      rw [hB]
      clear hl hB
      induction l with
      | nil => simp
      | cons x l ih => rw [List.map_cons, List.prod_cons, mul_assoc, ih, ← mul_assoc, biOp_mul_yCre, mul_assoc]
    have h2 : ∀ a₀, ∑ a : Fin k → I, (∏ i : Fin (k + 1), -sgn K (p ((Fin.cons a₀ a : Fin (k + 1) → I) i))) •
        (asc (fun j => xCre K p (n j)) (Fin.cons a₀ a) * desc (fun j => yCre K p (m j)) (Fin.cons a₀ a)) =
        (-1 : K) ^ (k + 1) • (yCre K p (m 0) a₀ * xCre K p (n 0) a₀ * B) := fun a₀ => by
      have h3 := congrArg (fun X => (-sgn K (p a₀)) • (xCre K p (n 0) a₀ * X * yCre K p (m 0) a₀)) hl
      simp only [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum] at h3
      refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) (h3.trans ?_)
      · rw [Fin.prod_univ_succ, mul_smul, mul_smul_comm, smul_mul_assoc]
        simp only [asc_cons, desc_cons, Fin.cons_zero, Fin.cons_succ, mul_assoc]
      · rw [mul_smul_comm, smul_mul_assoc, mul_assoc, h1, ← mul_assoc, xCre_yCre, smul_mul_assoc, smul_smul, smul_smul,
          ← sgn_eq, pow_succ]
        congr 1
        linear_combination -(-1 : K) ^ k * sgn_mul_self (R := K) (p a₀)
    rw [sum_cons, Finset.sum_congr rfl fun a₀ _ => h2 a₀, ← Finset.smul_sum, ← Finset.sum_mul, List.map_cons,
      List.prod_cons, biOp_eq]

/-! ### The theorem -/

/-- The span of the products of the operators `biOp`, applied to the vacuum. -/
private def spanBi (p : I → Parity) : Submodule K (FreePairs K p) := Submodule.span K
  (Set.range fun l : List (ℕ × ℕ) => l.foldr (fun mn v => biOp p mn.1 mn.2 v) (vac (𝕜 := K)))

/-- The contractions of products of creation operators lie in the span of the products of the operators `biOp`. -/
private theorem sum_mem_spanBi {k : ℕ} (n m : Fin k → ℕ) : ∑ a : Fin k → I, (∏ i, -sgn K (p (a i))) •
    asc (fun j => xCre K p (n j)) a (desc (fun j => yCre K p (m j)) a (Voa.vac (pairOPE K p))) ∈ spanBi p := by
  obtain ⟨l, hl⟩ := sum_asc_mul_desc (K := K) (p := p) n m
  have h1 := LinearMap.congr_fun hl (Voa.vac (pairOPE K p))
  rw [LinearMap.sum_apply] at h1
  refine (show _ = _ from h1) ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, ?_⟩)
  clear hl h1
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    exact congrArg _ ih

/-- The coefficients `T` in Taylor's formula for an invariant vector `f` with `s` letters of each kind commute with
`𝔤𝔩(M|L)`. So they are a combination of signed permutations. -/
private theorem coeff_perm {s M : ℕ} {f : FreePairs K p} (hf : f ∈ pairInv K p) (hs : numY K p f = (s : K) • f)
    (n m : Fin s → Fin M) : ∃ (T : (Fin s → I) → (Fin s → I) → K) (t : Equiv.Perm (Fin s) → K),
      (∀ b a, asc (fun j => xAnn K p (m j)) b (desc (fun j => yAnn K p (n j)) a f) = T b a • Voa.vac (pairOPE K p)) ∧
      ∀ a, ∑ b, T b a • desc (fun j => yCre K p (m j)) b = ∑ σ, t σ • desc (fun j => yCre K p (m (σ j))) a := by
  have hc : CharZero K := algebraRat.charZero K
  have hX : numX K p f = (s : K) • f := (numX_eq_numY hf).trans hs
  obtain ⟨ε, hε, -⟩ := (pairOPE_isLie (R := K) p).exists_counit
  -- after `s` annihilation operators of each kind no letter is left
  have h1 : ∀ b a, ∃ c : K, c • Voa.vac (pairOPE K p) =
      asc (fun j => xAnn K p (m j)) b (desc (fun j => yAnn K p (n j)) a f) := fun b a => by
    have e1 := desc_eigen (o := fun j => yAnn K p (n j)) (fun j e w => numY_yAnn (n j) e w) a hs
    have e2 := desc_eigen (o := fun j => yAnn K p (n j)) (fun j e w => numX_yAnn (n j) e w) a hX
    have e3 := asc_eigen (o := fun j => xAnn K p (m j)) (fun j e w => numY_xAnn (m j) e w) b e1
    have e4 := asc_eigen (o := fun j => xAnn K p (m j)) (fun j e w => numX_xAnn (m j) e w) b e2
    refine exists_eq_smul_vac (e3.trans ?_) (e4.trans ?_)
    · rw [show (s : K) + s * 0 + s * -1 = 0 by ring, zero_smul]
    · rw [show (s : K) + s * -1 + s * 0 = 0 by ring, zero_smul]
  choose T hT using h1
  have hTε : ∀ b a, ε (asc (fun j => xAnn K p (m j)) b (desc (fun j => yAnn K p (n j)) a f)) = T b a := fun b a => by
    rw [← hT, map_smul, hε, smul_eq_mul, mul_one]
  -- the tensor is invariant
  have hcomm : ∀ c d, Matrix.of T * unitAction K p c d s = unitAction K p c d s * Matrix.of T := fun c d => by
    ext b a
    have e1 := LinearMap.congr_fun (mul_desc (o := fun j => yAnn K p (n j)) (fun j e => zeroMode_y K p c d (n j) e) a) f
    have e2 := LinearMap.congr_fun (asc_mul (o := fun j => xAnn K p (m j)) (fun j e => x_zeroMode K p c d (m j) e) b)
      (desc (fun j => yAnn K p (n j)) a f)
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, mul_apply_eq_comp, ← hT, map_smul,
      zeroMode_vac, mem_pairInv_iff.mp hf, map_zero, smul_zero, add_zero] at e1 e2
    have e3 := congrArg ε e2
    rw [e1] at e3
    simp only [map_sum, map_smul, hTε, hε, smul_eq_mul, mul_one] at e3
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact (Finset.sum_congr rfl fun e _ => mul_comm _ _).trans e3
  obtain ⟨t, ht⟩ := ((osc K p).comap (fun j : Fin s => (j : ℕ)) Fin.val_injective).exists_sum_perm
    ((pairOPE_isLie (R := K) p).vac_ne_zero) (fun j a => Voa.op_vac _ _ (Int.natCast_nonneg _)) hcomm
  exact ⟨T, t, fun b a => (hT b a).symm, fun a => ht (fun j => yCre K p (m j)) (fun i j => yCre_yCre K p _ _) a⟩

/-- The theorem for an invariant vector with a fixed number of letters. -/
private theorem mem_spanBi {s : ℕ} {f : FreePairs K p} (hf : f ∈ pairInv K p) (hs : numY K p f = (s : K) • f) :
    f ∈ spanBi p := by
  have hc : CharZero K := algebraRat.charZero K
  obtain ⟨M, hM⟩ := Voa.exists_bound (pairOPE K p) f
  -- the factor `s!` in Taylor's formula
  set c := ∏ j ∈ Finset.range s, ((s : K) - j) with hc'
  have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr fun e => (Finset.mem_range.mp hj).ne' (Nat.cast_injective e)
  choose T t hT ht using fun n m : Fin s → Fin M => coeff_perm hf hs n m
  -- Taylor's formula for the letters `y`
  have h1 : ∀ (n : Fin s → Fin M) a, c • desc (fun j => yAnn K p (n j)) a f = ∑ m : Fin s → Fin M, ∑ σ, t n m σ •
      desc (fun j => yCre K p (m (σ j))) a (Voa.vac (pairOPE K p)) := fun n a => by
    have e1 : Voa.Bound (pairOPE K p) M (desc (fun j => yAnn K p (n j)) a f) :=
      desc_induction (P := Voa.Bound (pairOPE K p) M) (fun i e w hw => bound_op K p hw _ (Int.natCast_nonneg _)) a hM
    have e2 := desc_eigen (o := fun j => yAnn K p (n j)) (fun j e w => numY_yAnn (n j) e w) a hs
    rw [mul_zero, add_zero] at e2
    rw [hc', ← taylor_y e1 e2 s]
    refine Finset.sum_congr rfl fun m _ => ?_
    have e3 := LinearMap.congr_fun (ht n m a) (Voa.vac (pairOPE K p))
    simp only [LinearMap.sum_apply, LinearMap.smul_apply] at e3
    rw [← e3]
    exact Finset.sum_congr rfl fun b _ => by rw [hT, map_smul]
  -- Taylor's formula for the letters `x`
  have h2 : c • c • f ∈ spanBi p := by
    have e1 := taylor_x s hM ((numX_eq_numY hf).trans hs)
    rw [← hc'] at e1
    rw [← e1, Finset.smul_sum]
    refine sum_mem fun n _ => ?_
    have e2 : c • ∑ a : Fin s → I, (∏ i, -sgn K (p (a i))) •
        asc (fun j => xCre K p (n j)) a (desc (fun j => yAnn K p (n j)) a f) = ∑ m : Fin s → Fin M, ∑ σ, t n m σ •
          ∑ a : Fin s → I, (∏ i, -sgn K (p (a i))) •
            asc (fun j => xCre K p (n j)) a (desc (fun j => yCre K p (m (σ j))) a (Voa.vac (pairOPE K p))) := by
      simp only [Finset.smul_sum]
      rw [Finset.sum_congr rfl fun a _ => (smul_comm c _ _).trans
        (congrArg _ ((map_smul _ c _).symm.trans (congrArg _ (h1 n a))))]
      simp only [map_sum, map_smul, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun a _ => smul_comm _ _ _
    rw [e2]
    exact sum_mem fun m _ => sum_mem fun σ _ => Submodule.smul_mem _ _
      (sum_mem_spanBi (fun j => (n j : ℕ)) fun j => (m (σ j) : ℕ))
  have h3 := Submodule.smul_mem (spanBi p) (c⁻¹ * c⁻¹) h2
  rwa [smul_smul, smul_smul, show c⁻¹ * c⁻¹ * c * c = 1 by field_simp, one_smul] at h3

/-- The operators `biOp` commute with `𝔤𝔩(M|L)`. -/
private theorem zeroMode_biOp (c d : I) (m n : ℕ) (v : FreePairs K p) :
    zeroMode K p c d (biOp p m n v) = biOp p m n (zeroMode K p c d v) := by
  have h : ∀ a, zeroMode K p c d * (yCre K p m a * xCre K p n a) = yCre K p m a * xCre K p n a * zeroMode K p c d +
        ((if a = d then yCre K p m c * xCre K p n d else 0) -
          if a = c then yCre K p m c * xCre K p n d else 0) := fun a => by
    have h1 : zeroMode K p c d * yCre K p m a = _ := zeroMode_y K p c d (-(m : ℤ) - 1) a
    have h2 : xCre K p n a * zeroMode K p c d = _ := x_zeroMode K p c d (-(n : ℤ) - 1) a
    rw [mul_assoc, h2, ← mul_assoc, h1, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc]
    split_ifs with h3 h4 h4
    · subst h3; subst h4; simp [yCre, xCre]
    all_goals simp [yCre, xCre, h3, h4]
  have h1 : zeroMode K p c d * biOp p m n = biOp p m n * zeroMode K p c d := by
    simp only [biOp_eq, Finset.mul_sum, Finset.sum_mul, h, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self, add_zero]
  exact LinearMap.congr_fun h1 v

end FreePairs

/-- **The first fundamental theorem for `𝔤𝔩(M|L)`.** The invariant vectors in the algebra of the free pairs are exactly
the combinations of products of the operators `∑_a y_a₍₋₁₋ₘ₎x_a₍₋₁₋ₙ₎`, applied to the vacuum. -/
theorem pairInv_eq_span (p : I → Parity) : pairInv K p = Submodule.span K
    (Set.range fun l : List (ℕ × ℕ) => l.foldr (fun mn v => biOp p mn.1 mn.2 v) (vac (𝕜 := K))) := by
  refine le_antisymm (FreePairs.pairInv_le_iSup.trans (iSup_le fun _ _ hf =>
    FreePairs.mem_spanBi hf.1 (Module.End.mem_eigenspace_iff.mp hf.2))) (Submodule.span_le.mpr ?_)
  -- the operators commute with the zero modes of the bilinears
  rintro _ ⟨l, rfl⟩
  refine FreePairs.mem_pairInv_iff.mpr fun c d => ?_
  induction l with
  | nil => exact FreePairs.zeroMode_vac K p c d
  | cons x l ih => exact (FreePairs.zeroMode_biOp c d x.1 x.2 _).trans (by rw [ih, map_zero])

end VertexAlgebraTools
