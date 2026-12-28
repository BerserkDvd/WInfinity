module

public import W1Infinity.BRST.GlLie
public import W1Infinity.BRST.Sum

import W1Infinity.BRST.Invariants.PairOperators
import Mathlib.Algebra.CharP.Algebra

/-!
# The projection along a system of free pairs

Let `x_j`, `y_j` be free pairs with `x_i(z)y_j(w) ~ δ_ij/(z-w)`, and let `T` be a vertex superalgebra. The map

    π : Pairs ⊗ T → T,   v ⊗ t ↦ ε(v) t                                                        (`killPairs`)

annihilates all vectors with a creation operator of a pair on the left (`killPairs_gen`). It commutes with the modes
of `T` (`killPairs_prod_inr`), but it is not a homomorphism of vertex superalgebras. The main result is
`killPairs_prod`:

*`π(u₍ₙ₎v) = π(u)₍ₙ₎π(v)`, if `u` and `v` are annihilated by all modes `x_j₍ₙ₎`, `n ≥ 0`.*

*Proof.* The operator `∑ₙ ∑ⱼ y_j₍₋ₙ₋₁₎ x_j₍ₙ₎` counts the letters `y` of a word (`PairOps.exists_numY`). It annihilates
`u`, so `u` is a combination of words without letters `y` (`mem_yWords_zero`). If such a word contains a letter `x`, it
has the form `x_j₍ₘ₎w`, `m < 0`. In the iterate formula for `(x_j₍ₘ₎w)₍ₙ₎v` the terms have the form `x_j₍ₘ₋ᵢ₎(…)` or
contain `x_j₍ᵢ₎v = 0`, so `π` annihilates the product (`killPairs_iterate`). The remaining words are the vectors
`|0⟩ ⊗ t`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open PairOps (yDeg wordDeg_yDeg_nonneg numY exists_numY)
open scoped TensorProduct

namespace Restriction

variable {K : Type*} [Field K] [Algebra ℚ K] {J : Type*} [DecidableEq J] (q : J → Parity)

variable {T : Type*} [AddCommGroup T] [Module K T] [VertexSuperAlgebra K T]

/-- The functional on the free pairs that is one on the vacuum and zero on the image of all creation operators. -/
def pairCounit : Pairs K q →ₗ[K] K := (pairOPE_isLie (R := K) q).exists_counit.choose

/-- The functional is one on the vacuum. -/
private theorem pairCounit_vac : pairCounit (K := K) q (vac (𝕜 := K)) = 1 :=
  (pairOPE_isLie (R := K) q).exists_counit.choose_spec.1

/-- The functional is zero on the image of the creation operators. -/
private theorem pairCounit_prod (a : J ⊕ J) {m : ℤ} (hm : m < 0) (v : Pairs K q) :
    pairCounit q (prod (𝕜 := K) m (Voa.gen (pairOPE K q) a) v) = 0 := by
  rw [Voa.prod_gen]
  exact (pairOPE_isLie (R := K) q).exists_counit.choose_spec.2 a m v hm

/-- **The projection** `v ⊗ t ↦ ε(v) t`. It annihilates all vectors with a creation operator of a pair. -/
def killPairs : Pairs K q ⊗[K] T →ₗ[K] T := TensorProduct.lid K T ∘ₗ (pairCounit q).rTensor T

omit [VertexSuperAlgebra K T] in
/-- The definition of the projection. -/
private theorem killPairs_tmul (v : Pairs K q) (t : T) : killPairs q (v ⊗ₜ t) = pairCounit q v • t := rfl

omit [VertexSuperAlgebra K T] in
/-- The projection is the identity on the second factor. -/
theorem killPairs_inr (t : T) : killPairs q (vac (𝕜 := K) ⊗ₜ[K] t) = t := by
  rw [killPairs_tmul, pairCounit_vac, one_smul]

/-- The projection annihilates the image of the creation operators of the pairs. -/
theorem killPairs_gen (a : J ⊕ J) {m : ℤ} (hm : m < 0) (x : Pairs K q ⊗[K] T) :
    killPairs q (prod (𝕜 := K) m (Voa.gen (pairOPE K q) a ⊗ₜ vac (𝕜 := K)) x) = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul v t => rw [CosetInvariants.tensor_prod_vac_right_tmul, killPairs_tmul, pairCounit_prod q a hm, zero_smul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

/-- The functional is zero on odd vectors. -/
private theorem pairCounit_odd (v : Pairs K q) : pairCounit q (proj (𝕜 := K) Parity.odd v) = 0 := by
  have hv : v ∈ Submodule.span K {v | ∃ l : List ((J ⊕ J) × ℤ), (∀ p ∈ l, p.2 < 0) ∧ v = Voa.word (pairOPE K q) l} :=
    Voa.span_word (pairOPE K q) ▸ Submodule.mem_top
  induction hv using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, map_smul, hx, smul_zero]
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    cases l with
    | nil => rw [Voa.word_nil, ← Voa.vac_eq, proj_odd_vac, map_zero]
    | cons c l =>
      have h := Voa.word_homog (pairOPE K q) (c :: l)
      by_cases e : Parity.odd = Voa.wordPar (pairOPE K q) (c :: l)
      · rw [e, h, Voa.word_cons, ← Voa.prod_gen, pairCounit_prod q _ (hl c List.mem_cons_self)]
      · rw [proj_eq_zero_of_homog e h, map_zero]

/-- The projection commutes with the modes of the second factor. -/
theorem killPairs_prod_inr (t : T) (m : ℤ) (x : Pairs K q ⊗[K] T) :
    killPairs q (prod (𝕜 := K) m (vac (𝕜 := K) ⊗ₜ t) x) = prod (𝕜 := K) m t (killPairs q x) := by
  have key : ∀ (r r' : Parity) (v : Pairs K q) (u : T), killPairs q (prod (𝕜 := K) m
      (vac (𝕜 := K) ⊗ₜ proj (𝕜 := K) r t) (proj (𝕜 := K) r' v ⊗ₜ u)) =
        prod (𝕜 := K) m (proj (𝕜 := K) r t) (killPairs q (proj (𝕜 := K) r' v ⊗ₜ[K] u)) := by
    intro r r' v u
    rw [CosetInvariants.tensor_prod_vac_left_homog_tmul m (proj_self r t) (proj_self r' v), map_smul, killPairs_tmul,
      killPairs_tmul, map_smul]
    cases r' with
    | even => rw [Parity.koszulSign_even_right, one_smul]
    | odd => rw [pairCounit_odd, zero_smul, smul_zero]
  induction x using TensorProduct.inductionOn with
  | tmul v u =>
    rw [← proj_add (𝕜 := K) v, ← proj_add (𝕜 := K) t]
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, LinearMap.add_apply, key]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The projection preserves the parity. -/
theorem killPairs_proj (r : Parity) (z : Pairs K q ⊗[K] T) :
    killPairs q (proj (𝕜 := K) r z) = proj (𝕜 := K) r (killPairs q z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v t =>
    have h : pairCounit q (proj (𝕜 := K) Parity.even v) = pairCounit q v := by
      conv_rhs => rw [← proj_add (𝕜 := K) v, map_add, pairCounit_odd, add_zero]
    cases r with
    | even =>
      change killPairs q (tensorProj Parity.even (v ⊗ₜ[K] t)) = _
      rw [tensorProj_even_tmul, map_add, killPairs_tmul, killPairs_tmul, killPairs_tmul, pairCounit_odd, h, zero_smul,
        add_zero, map_smul]
    | odd =>
      change killPairs q (tensorProj Parity.odd (v ⊗ₜ[K] t)) = _
      rw [tensorProj_odd_tmul, map_add, killPairs_tmul, killPairs_tmul, killPairs_tmul, pairCounit_odd, h, zero_smul,
        add_zero, map_smul]

/-- The projection annihilates `(ab)₍ₘ₎z` for `m ≤ 0`, where `ab` is the normal ordered product of two generators of the
pairs. -/
theorem killPairs_normal (a b : J ⊕ J) {m : ℤ} (hm : m ≤ 0) (z : Pairs K q ⊗[K] T) :
    killPairs q (prod (𝕜 := K) m (prod (𝕜 := K) (-1) (Voa.gen (pairOPE K q) a ⊗ₜ vac (𝕜 := K))
      (Voa.gen (pairOPE K q) b ⊗ₜ vac (𝕜 := K))) z) = 0 := by
  have hg : ∀ c : J ⊕ J, proj (𝕜 := K) ((pairOPE K q).par c)
      (Voa.gen (pairOPE K q) c ⊗ₜ[K] vac (𝕜 := K) (V := T)) = Voa.gen (pairOPE K q) c ⊗ₜ[K] vac (𝕜 := K) := fun c =>
    ((CosetInvariants.tensorInlHom (𝕜 := K) (V := Pairs K q) (W := T)).map_proj _ _).symm.trans
      (congrArg CosetInvariants.tensorInlHom (Voa.gen_homog (pairOPE K q) c))
  rw [borcherds_normal_order (𝕜 := K) z m (hg a) (hg b)]
  obtain ⟨M, hM⟩ := truncation_nat (𝕜 := K) (Voa.gen (pairOPE K q) b ⊗ₜ[K] vac (𝕜 := K) (V := T)) z m
  obtain ⟨N, hN⟩ := truncation_nat (𝕜 := K) (Voa.gen (pairOPE K q) a ⊗ₜ[K] vac (𝕜 := K) (V := T)) z 0
  rw [finiteSum_eq_sum_range (N := max M N) fun i hi => ?_, map_sum]
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_add, map_smul, killPairs_gen q a (by omega), killPairs_gen q b (by omega), smul_zero, add_zero]
  · have h := hN i (le_trans (le_max_right _ _) hi)
    rw [zero_add] at h
    rw [hM i (le_trans (le_max_left _ _) hi), h, map_zero, map_zero, smul_zero, add_zero]

/-- A product `(x₍ₘ₎y)₍ₙ₎v` with `m < 0` is annihilated by the projection if `v` commutes with the field `x`. -/
private theorem killPairs_iterate (j : J) {m : ℤ} (hm : m < 0) (y : Pairs K q ⊗[K] T) {v : Pairs K q ⊗[K] T}
    (hv : ∀ (n : ℕ), prod (𝕜 := K) (n : ℤ) (Voa.gen (pairOPE K q) (.inl j) ⊗ₜ[K] vac (𝕜 := K)) v = 0) (n : ℤ) :
    killPairs q (prod (𝕜 := K) n (prod (𝕜 := K) m (Voa.gen (pairOPE K q) (.inl j) ⊗ₜ[K] vac (𝕜 := K)) y) v) = 0 := by
  have hx : proj (𝕜 := K) (q j) (Voa.gen (pairOPE K q) (.inl j) ⊗ₜ[K] vac (𝕜 := K) (V := T)) =
      Voa.gen (pairOPE K q) (.inl j) ⊗ₜ[K] vac (𝕜 := K) :=
    ((CosetInvariants.tensorInlHom (𝕜 := K) (V := Pairs K q) (W := T)).map_proj (q j)
      (Voa.gen (pairOPE K q) (.inl j))).symm.trans
        (congrArg CosetInvariants.tensorInlHom (Voa.gen_homog (pairOPE K q) (.inl j)))
  have key : ∀ r : Parity, killPairs q (prod (𝕜 := K) n (prod (𝕜 := K) m
      (Voa.gen (pairOPE K q) (.inl j) ⊗ₜ[K] vac (𝕜 := K)) (proj (𝕜 := K) r y)) v) = 0 := by
    intro r
    rw [borcherds_iterate (𝕜 := K) v m n hx (proj_self r y)]
    simp only [hv, map_zero, smul_zero, sub_zero]
    obtain ⟨N, hN⟩ := truncation_nat (𝕜 := K) (proj (𝕜 := K) r y) v n
    rw [finiteSum_eq_sum_range (N := N) fun i hi => by rw [hN i hi, map_zero, smul_zero], map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul, killPairs_gen q _ (by omega), smul_zero]
  rw [← proj_add (𝕜 := K) y, map_add, map_add, LinearMap.add_apply, map_add, key, key, add_zero]

/-! ### The commutant of the fields `x` -/

variable [Fintype J]

/-- **Euler's formula for the letters `y`** on the tensor product: the operator that counts the letters `y` of a word in
the first factor is the sum of the operators `y_j₍₋ₙ₋₁₎x_j₍ₙ₎`. -/
private theorem numY_tensor (z : Pairs K q ⊗[K] T) : ∃ M₀, ∀ M, M₀ ≤ M → (numY K q).rTensor T z =
    ∑ n ∈ Finset.range M, ∑ j, prod (𝕜 := K) (-(n : ℤ) - 1) (Voa.gen (pairOPE K q) (.inr j) ⊗ₜ[K] vac (𝕜 := K))
      (prod (𝕜 := K) n (Voa.gen (pairOPE K q) (.inl j) ⊗ₜ[K] vac (𝕜 := K)) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul v t =>
    obtain ⟨M₀, h⟩ := exists_numY K q v
    refine ⟨M₀, fun M hM => ?_⟩
    rw [LinearMap.rTensor_tmul, h M hM, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [CosetInvariants.tensor_prod_vac_right_tmul, CosetInvariants.tensor_prod_vac_right_tmul, Voa.prod_gen,
      Voa.prod_gen]
    rfl
  | add x y hx hy =>
    obtain ⟨M, hM⟩ := hx
    obtain ⟨N, hN⟩ := hy
    refine ⟨max M N, fun L hL => ?_⟩
    rw [map_add, hM L (le_trans (le_max_left _ _) hL), hN L (le_trans (le_max_right _ _) hL)]
    simp only [map_add, Finset.sum_add_distrib]

/-- The words with `k` letters `y`, tensored with vectors of `T`. -/
private def yWords (T : Type*) [AddCommGroup T] [Module K T] (k : ℕ) : Submodule K (Pairs K q ⊗[K] T) :=
  Submodule.span K {z | ∃ (l : List ((J ⊕ J) × ℤ)) (t : T), (∀ c ∈ l, c.2 < 0) ∧ wordDeg yDeg l = k ∧
    z = Voa.word (pairOPE K q) l ⊗ₜ t}

/-- A vector that is annihilated by the modes `xⱼ₍ₙ₎`, `n ≥ 0`, is a combination of words without the letters `y`. -/
private theorem mem_yWords_zero {z : Pairs K q ⊗[K] T} (h : ∀ (j : J) (n : ℕ),
    prod (𝕜 := K) (n : ℤ) (Voa.gen (pairOPE K q) (.inl j) ⊗ₜ[K] vac (𝕜 := K)) z = 0) : z ∈ yWords q T 0 := by
  have : CharZero K := algebraRat.charZero K
  have h0 : (numY K q).rTensor T z = 0 := by
    obtain ⟨M, hM⟩ := numY_tensor q z
    rw [hM M le_rfl]
    exact Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun j _ => by rw [h, map_zero]
  have e := eigenspace_eq_of_iSup (f := (numY K q).rTensor T) (μ := fun k : ℕ => (k : K)) Nat.cast_injective
    (S := yWords q T) (fun k => ?_) ?_ 0
  · rw [← e, Module.End.mem_eigenspace_iff, h0, Nat.cast_zero, zero_smul]
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨l, t, -, hk, rfl⟩
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, LinearMap.rTensor_tmul, numY, degOp_word, hk,
      TensorProduct.smul_tmul', Int.cast_natCast]
  · rw [eq_top_iff]
    rintro z -
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => exact add_mem hx hy
    | tmul v t =>
      have hv : v ∈ Submodule.span K {v | ∃ l : List ((J ⊕ J) × ℤ), (∀ p ∈ l, p.2 < 0) ∧
          v = Voa.word (pairOPE K q) l} := Voa.span_word (pairOPE K q) ▸ Submodule.mem_top
      induction hv using Submodule.span_induction with
      | zero => rw [TensorProduct.zero_tmul]; exact zero_mem _
      | add x y _ _ hx hy => rw [TensorProduct.add_tmul]; exact add_mem hx hy
      | smul c x _ hx => rw [← TensorProduct.smul_tmul']; exact Submodule.smul_mem _ _ hx
      | mem x hx =>
        obtain ⟨l, hl, rfl⟩ := hx
        obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (wordDeg_yDeg_nonneg hl)
        exact Submodule.mem_iSup_of_mem k (Submodule.subset_span ⟨l, t, hl, hk, rfl⟩)

/-- **The projection respects the products of vectors that commute with the fields `x`.** -/
theorem killPairs_prod {u v : Pairs K q ⊗[K] T}
    (hu : ∀ (j : J) (n : ℕ), prod (𝕜 := K) (n : ℤ) (Voa.gen (pairOPE K q) (.inl j) ⊗ₜ[K] vac (𝕜 := K)) u = 0)
    (hv : ∀ (j : J) (n : ℕ), prod (𝕜 := K) (n : ℤ) (Voa.gen (pairOPE K q) (.inl j) ⊗ₜ[K] vac (𝕜 := K)) v = 0) (n : ℤ) :
    killPairs q (prod (𝕜 := K) n u v) = prod (𝕜 := K) n (killPairs q u) (killPairs q v) := by
  have h := mem_yWords_zero q hu
  clear hu
  induction h using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | smul c x _ hx => simp only [map_smul, LinearMap.smul_apply, hx]
  | mem x hx =>
    obtain ⟨l, t, hl, h0, rfl⟩ := hx
    cases l with
    | nil =>
      rw [Voa.word_nil, ← Voa.vac_eq, killPairs_prod_inr, killPairs_inr]
    | cons c l =>
      -- the first letter is a creation operator of a field `x`
      have hl' : ∀ d ∈ l, d.2 < 0 := fun d hd => hl d (List.mem_cons_of_mem _ hd)
      have hc := hl c List.mem_cons_self
      obtain ⟨a | j, m⟩ := c
      · have e : Voa.word (pairOPE K q) ((.inl a, m) :: l) ⊗ₜ[K] t =
            prod (𝕜 := K) m (Voa.gen (pairOPE K q) (.inl a) ⊗ₜ[K] vac (𝕜 := K)) (Voa.word (pairOPE K q) l ⊗ₜ t) := by
          rw [CosetInvariants.tensor_prod_vac_right_tmul, Voa.prod_gen]; rfl
        rw [e, killPairs_gen q _ hc, map_zero, LinearMap.zero_apply]
        exact killPairs_iterate q a hc _ (hv a) n
      · exfalso
        have h1 := wordDeg_yDeg_nonneg hl'
        rw [wordDeg_cons] at h0
        simp only [yDeg] at h0 hc
        rw [ite_eq_left hc] at h0
        omega

end Restriction

end W1Infinity.BRST
