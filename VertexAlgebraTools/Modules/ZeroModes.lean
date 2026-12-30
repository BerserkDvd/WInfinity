module

public import VertexAlgebraTools.OperatorProducts.Commutants

import Mathlib.Tactic.Ring

/-!
# Zero modes of normally ordered products on lowest vectors

Let `A` be a vertex superalgebra and let `S ⊆ A` be a subspace of vectors of the lowest weight, for a grading in which
the field of a vector `a` has the weight `h`. Then the modes `a₍ₙ₎`, `n ≥ h`, annihilate `S`, and the zero mode `a₍ₕ₋₁₎`
maps `S` to itself. This file contains the rules for the zero modes of normally ordered products.

* `HasZeroMode S a h E`: `a` is even, `a₍ₙ₎v = 0` for `v ∈ S` and `n ≥ h`, and `a₍ₕ₋₁₎v = Ev` for `v ∈ S`.
* `HasOnlyZeroMode S a h E`: in addition `a₍ₙ₎v = 0` for `0 ≤ n < h - 1`. This holds for fields of the weight zero and
  one, and for their derivatives (`HasOnlyZeroMode.derivative`): the zero mode of `∂a` is `-h E`.
* `HasOnlyZeroMode.mul`: let `a` satisfy the stronger condition with `h` and `E`, and let `b` satisfy the first
  condition with `k` and `F`. Then `a₍₋₁₎b` satisfies the first condition with `h + k`. If `h = 0`, its zero mode is
  `E F`, and otherwise it is `F E`. The two operators have different orders, because for `h = 0` the zero mode `a₍₋₁₎`
  of `a` is a creation operator.

*Proof.* `(a₍₋₁₎b)₍ₙ₎v = ∑_{j ≥ 0} (a₍₋₁₋ⱼ₎b₍ₙ₊ⱼ₎v + b₍ₙ₋₁₋ⱼ₎a₍ⱼ₎v)`, and at most one term is different from zero.

*Source.* On lowest vectors the zero modes satisfy `o(a * b) = o(a)o(b)` for the product `a * b` of Zhu, *Modular
invariance of characters of vertex operator algebras*, J. Amer. Math. Soc. 9 (1996), 237–302; see Dong, Li and Mason,
arXiv:q-alg/9612010v2, proof of Theorem 3.2. The rules of this file are for `a₍₋₁₎b` in place of `a * b`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

variable {K A : Type*} [CommRing K] [Algebra ℚ K] [AddCommGroup A] [Module K A] [VertexSuperAlgebra K A]
  {S : Submodule K A} {a b : A} {h k : ℕ} {E F : Module.End K A}

/-- **The zero mode of a field on lowest vectors.** The vector `a` is even, the modes `a₍ₙ₎`, `n ≥ h`, annihilate the
subspace `S`, and `a₍ₕ₋₁₎` acts on `S` by the operator `E`, which maps `S` to itself. -/
structure HasZeroMode (S : Submodule K A) (a : A) (h : ℕ) (E : Module.End K A) : Prop where
  /-- The vector is even. -/
  even : proj (𝕜 := K) Parity.even a = a
  /-- The modes that lower the weight annihilate the lowest vectors. -/
  zero : ∀ v ∈ S, ∀ n : ℕ, h ≤ n → prod (𝕜 := K) (n : ℤ) a v = 0
  /-- The zero mode acts by the operator `E`. -/
  top : ∀ v ∈ S, prod (𝕜 := K) ((h : ℤ) - 1) a v = E v
  /-- The operator `E` preserves the subspace. -/
  mem : ∀ v ∈ S, E v ∈ S

/-- **Fields without other nonnegative modes on lowest vectors.** In addition to the conditions of `HasZeroMode` all
modes `a₍ₙ₎`, `n ≥ 0`, except `a₍ₕ₋₁₎` annihilate `S`. -/
structure HasOnlyZeroMode (S : Submodule K A) (a : A) (h : ℕ) (E : Module.End K A) : Prop where
  /-- The vector is even. -/
  even : proj (𝕜 := K) Parity.even a = a
  /-- All nonnegative modes except the zero mode annihilate the lowest vectors. -/
  zero : ∀ v ∈ S, ∀ n : ℕ, n + 1 ≠ h → prod (𝕜 := K) (n : ℤ) a v = 0
  /-- The zero mode acts by the operator `E`. -/
  top : ∀ v ∈ S, prod (𝕜 := K) ((h : ℤ) - 1) a v = E v
  /-- The operator `E` preserves the subspace. -/
  mem : ∀ v ∈ S, E v ∈ S

/-- The stronger condition implies the weaker one. -/
theorem HasOnlyZeroMode.hasZeroMode (ha : HasOnlyZeroMode S a h E) : HasZeroMode S a h E :=
  ⟨ha.even, fun v hv n hn => ha.zero v hv n (by omega), ha.top, ha.mem⟩

/-- **The derivative**: the zero mode of `∂a` is `-h E`. -/
theorem HasOnlyZeroMode.derivative (ha : HasOnlyZeroMode S a h E) :
    HasOnlyZeroMode S (T (𝕜 := K) a) (h + 1) ((-(h : K)) • E) where
  even := isHomog_T ha.even
  zero v hv n hn := by
    rw [prod_T_left]
    rcases n with _ | n
    · simp
    · rw [Nat.cast_succ, add_sub_cancel_right, ha.zero v hv n (by omega), smul_zero]
  top v hv := by
    rw [prod_T_left, Nat.cast_succ, add_sub_cancel_right, ha.top v hv]
    push_cast
    rfl
  mem v hv := S.smul_mem _ (ha.mem v hv)

/-- **The zero mode of a normally ordered product** `a₍₋₁₎b`: it is `E F` if `a` has the weight zero, and `F E`
otherwise. -/
theorem HasOnlyZeroMode.mul (ha : HasOnlyZeroMode S a h E) (hb : HasZeroMode S b k F) :
    HasZeroMode S (prod (𝕜 := K) (-1) a b) (h + k) (if h = 0 then E * F else F * E) := by
  have hn : ∀ (n : ℤ) (v : A), prod (𝕜 := K) n (prod (𝕜 := K) (-1) a b) v = finiteSum fun j : ℕ =>
      prod (𝕜 := K) (-1 - j) a (prod (𝕜 := K) (n + j) b v) + prod (𝕜 := K) (n - 1 - j) b (prod (𝕜 := K) j a v) :=
    fun n v => by
      rw [borcherds_normal_order v n ha.even hb.even]
      exact finiteSum_congr fun j => by rw [Parity.koszulSign_even_left, one_smul]
  have heven : proj (𝕜 := K) Parity.even (prod (𝕜 := K) (-1) a b) = prod (𝕜 := K) (-1) a b :=
    isHomog_prod (𝕜 := K) (-1) ha.even hb.even
  rcases h with _ | h
  · -- `a` has the weight zero
    have h1 : ∀ v ∈ S, ∀ j : ℕ, prod (𝕜 := K) (j : ℤ) a v = 0 := fun v hv j => ha.zero v hv j (Nat.succ_ne_zero j)
    refine ⟨heven, fun v hv n hkn => ?_, fun v hv => ?_, fun v hv => ha.mem _ (hb.mem v hv)⟩
    · rw [hn]
      refine finiteSum_eq_zero fun j => ?_
      rw [h1 v hv, ← Nat.cast_add, hb.zero v hv (n + j) (by omega), map_zero, map_zero, add_zero]
    · rw [hn, finiteSum_eq_single 0]
      · rw [h1 v hv, map_zero, add_zero, Nat.cast_zero, sub_zero, add_zero, zero_add, hb.top v hv]
        exact ha.top _ (hb.mem v hv)
      · intro j hj
        have h2 : ((0 + k : ℕ) : ℤ) - 1 + j = ((k + (j - 1) : ℕ) : ℤ) := by omega
        rw [h1 v hv, h2, hb.zero v hv _ (by omega), map_zero, map_zero, add_zero]
  · -- `a` has a positive weight
    refine ⟨heven, fun v hv n hkn => ?_, fun v hv => ?_, fun v hv => hb.mem _ (ha.mem v hv)⟩
    · rw [hn]
      refine finiteSum_eq_zero fun j => ?_
      rw [← Nat.cast_add, hb.zero v hv (n + j) (by omega), map_zero, zero_add]
      by_cases hj : j = h
      · subst hj
        have h2 : prod (𝕜 := K) (j : ℤ) a v = E v := by simpa using ha.top v hv
        rw [h2, show (n : ℤ) - 1 - j = ((n - 1 - j : ℕ) : ℤ) by omega, hb.zero _ (ha.mem v hv) _ (by omega)]
      · rw [ha.zero v hv j (by omega), map_zero]
    · have h2 : prod (𝕜 := K) (h : ℤ) a v = E v := by simpa using ha.top v hv
      have h3 : ∀ j : ℕ, prod (𝕜 := K) (((h + 1 + k : ℕ) : ℤ) - 1 + j) b v = 0 := fun j => by
        rw [show ((h + 1 + k : ℕ) : ℤ) - 1 + j = ((h + k + j : ℕ) : ℤ) by push_cast; ring]
        exact hb.zero v hv _ (by omega)
      rw [hn, finiteSum_eq_single h]
      · rw [h3, map_zero, zero_add, h2, show ((h + 1 + k : ℕ) : ℤ) - 1 - 1 - h = (k : ℤ) - 1 by push_cast; ring,
          hb.top _ (ha.mem v hv)]
        rfl
      · intro j hj
        rw [h3, ha.zero v hv j (by omega), map_zero, map_zero, add_zero]

/-- The weight can be written in a different form. -/
theorem HasZeroMode.cast (ha : HasZeroMode S a h E) (e : h = k) : HasZeroMode S a k E := e ▸ ha

/-- Sums of fields. -/
theorem HasZeroMode.add (ha : HasZeroMode S a h E) (hb : HasZeroMode S b h F) : HasZeroMode S (a + b) h (E + F) where
  even := by rw [map_add, ha.even, hb.even]
  zero v hv n hn := by rw [map_add, LinearMap.add_apply, ha.zero v hv n hn, hb.zero v hv n hn, add_zero]
  top v hv := by rw [map_add, LinearMap.add_apply, ha.top v hv, hb.top v hv]; rfl
  mem v hv := S.add_mem (ha.mem v hv) (hb.mem v hv)

/-- Multiples of fields. -/
theorem HasZeroMode.smul (ha : HasZeroMode S a h E) (c : K) : HasZeroMode S (c • a) h (c • E) where
  even := by rw [map_smul, ha.even]
  zero v hv n hn := by rw [map_smul, LinearMap.smul_apply, ha.zero v hv n hn, smul_zero]
  top v hv := by rw [map_smul, LinearMap.smul_apply, ha.top v hv]; rfl
  mem v hv := S.smul_mem c (ha.mem v hv)

/-- Differences of fields. -/
theorem HasZeroMode.sub (ha : HasZeroMode S a h E) (hb : HasZeroMode S b h F) : HasZeroMode S (a - b) h (E - F) where
  even := by rw [map_sub, ha.even, hb.even]
  zero v hv n hn := by rw [map_sub, LinearMap.sub_apply, ha.zero v hv n hn, hb.zero v hv n hn, sub_zero]
  top v hv := by rw [map_sub, LinearMap.sub_apply, ha.top v hv, hb.top v hv]; rfl
  mem v hv := S.sub_mem (ha.mem v hv) (hb.mem v hv)

/-- **Lowest vectors that are given by a family** `Ω_i`: the conditions of `HasOnlyZeroMode` can be checked for the
vectors `Ω_i`. The operator `E` is the mode `a₍ₕ₋₁₎`. -/
theorem HasOnlyZeroMode.of_span {ι : Type*} {Ω : ι → A} (he : proj (𝕜 := K) Parity.even a = a)
    (h0 : ∀ i, ∀ n : ℕ, n + 1 ≠ h → prod (𝕜 := K) (n : ℤ) a (Ω i) = 0)
    (hm : ∀ i, prod (𝕜 := K) ((h : ℤ) - 1) a (Ω i) ∈ Submodule.span K (Set.range Ω)) :
    HasOnlyZeroMode (Submodule.span K (Set.range Ω)) a h (prod (𝕜 := K) ((h : ℤ) - 1) a) where
  even := he
  zero v hv n hn := by
    refine LinearMap.mem_ker.mp ((Submodule.span_le (p := LinearMap.ker (prod (𝕜 := K) (n : ℤ) a))).mpr ?_ hv)
    rintro _ ⟨i, rfl⟩
    exact h0 i n hn
  top _ _ := rfl
  mem v hv := by
    refine (Submodule.span_le (p := (Submodule.span K (Set.range Ω)).comap
      (prod (𝕜 := K) ((h : ℤ) - 1) a))).mpr ?_ hv
    rintro _ ⟨i, rfl⟩
    exact hm i

end VertexAlgebraTools
