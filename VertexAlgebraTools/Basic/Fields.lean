module

public import VertexAlgebraTools.Basic.Definition
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Formal fields and locality of their products

This file contains the calculus of fields on a module `V` over a commutative `ℚ`-algebra `𝕜`. It does not presuppose a
vertex algebra; it is used to construct one in `VertexAlgebraTools.Basic.Reconstruction`.

* `VField 𝕜 V`: a field is a series `A(z) = ∑ₙ A₍ₙ₎ z^{-n-1}`, `n ∈ ℤ`, of linear operators on `V` such that for every
  vector `v` the vectors `A₍ₙ₎v` vanish for large `n`. The derivative is `VField.derivField`.
* `VField.prodField p q k A B`: the product `A₍ₖ₎B` of two fields for the parities `p, q ∈ {0,1}` and an integer `k`,
  `(A₍ₖ₎B)₍ₙ₎ = ∑ⱼ (-1)ʲ C(k,j) (A₍ₖ₋ⱼ₎B₍ₙ₊ⱼ₎ - (-1)^{k+pq} B₍ₙ₊ₖ₋ⱼ₎A₍ⱼ₎)`, `j ≥ 0`.
  For `k = -1` it is the normally ordered product (`VField.normalOrderField`). Here `C(k,j)` is a binomial coefficient.
* `VField.MutuallyLocal p q A B`: locality, `(z-w)ᴺ (A(z)B(w) - (-1)^{pq} B(w)A(z)) = 0` for some number `N`. This
  relation is symmetric (`VField.mutuallyLocal_symm`) and stable under sums, multiples and derivatives.
* `VField.dongs_lemma`: Dong's lemma. If `A`, `B`, `C` are pairwise local for the parities `p`, `q`, `r`, then `A₍ₖ₎B`
  and `C` are local for the parities `p + q` and `r`, for all integers `k`.
* `VField.goddard_uniqueness`: Goddard's uniqueness theorem. Let `A` be local to every field of a family, and let the
  words in the modes of the family, applied to a vector `v₀`, span `V`. If `A₍ₙ₎v₀ = 0` for all `n`, then `A = 0`.

A field does not carry a parity: the parities are arguments, and they enter only through signs. The two theorems need no
translation operator. The structure `SuperSpaceData 𝕜 V` is for the reconstruction theorem: it consists of a parity on
`V`, an even vacuum `|0⟩`, and an operator `T` that preserves the parity, with `T|0⟩ = 0`.

*Proof of Dong's lemma.* Let `z`, `w`, `x` be the coordinates of `A`, `B`, `C`, and expand a high power of
`w-x = (w-z) + (z-x)`. A factor `w-z` raises the index `k` by one, up to a sign, and `A₍ₖ₎B = 0` for large `k` because
`A` and `B` are local. A high power of `z-x`, together with a power of `w-x`, gives zero because `A` and `B` are local
to `C`. The uniqueness theorem is proved by induction on the length of the words. If `A₍ₙ₎v = 0` for all `n` and `B` is
a field of the family, then by locality, for every integer `s`, the vectors `A₍ₛ₋ₘ₎B₍ₘ₎v` satisfy a linear difference
equation in `m`. They vanish for large `m`, hence for all `m`.

*Sources.* Dong's lemma is Proposition 3.2.7 of H. Li, arXiv:hep-th/9406185. The uniqueness theorem is due to
P. Goddard, *Meromorphic conformal field theory* (1989). A form in which the field is local only to a generating family
is in the proof of Theorem 2.6 of A. Meurman and M. Primc, arXiv:math/9806105.
-/

@[expose] public section

noncomputable section

open scoped Polynomial

namespace VertexAlgebraTools

section Reconstruction

variable (𝕜 : Type*) (V : Type*) [CommRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- A parity, a vacuum and a translation operator on a module `V` over a commutative ring `𝕜`. These are the projections
`proj` to an even and an odd part, of which `V` is the direct sum, an even vector `|0⟩` (`vac`), and a linear
operator `T` that preserves the parity, with `T|0⟩ = 0`. The data of the reconstruction theorem
(`StrongGeneratorsData`) contain in addition a family of fields. -/
structure SuperSpaceData where
  proj : Parity → (V →ₗ[𝕜] V)
  proj_add : ∀ v : V, proj Parity.even v + proj Parity.odd v = v
  proj_comp : ∀ (p q : Parity) (v : V), proj p (proj q v) = if p = q then proj p v else 0
  vac : V
  proj_vac : proj Parity.even vac = vac
  T : V →ₗ[𝕜] V
  proj_T : ∀ (p : Parity) (v : V), proj p (T v) = T (proj p v)
  T_vac : T vac = 0

/-- A field on a module `V` over a commutative ring `𝕜`: a `𝕜`-linear operator `A₍ₙ₎` on `V` (`mode n`) for every
integer `n`, such that for every vector `v` the vectors `A₍ₙ₎v` vanish for all sufficiently large `n`. The operators
are the coefficients of the series `A(z) = ∑ₙ A₍ₙ₎ z^{-n-1}`. -/
@[ext]
structure VField where
  mode : ℤ → V →ₗ[𝕜] V
  trunc : ∀ v : V, ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) ≤ n → mode n v = 0

variable {𝕜 V}

namespace VField

instance : Zero (VField 𝕜 V) := ⟨⟨0, fun _ => ⟨0, fun _ _ => rfl⟩⟩⟩
instance : Add (VField 𝕜 V) :=
  ⟨fun A B =>
    ⟨fun n => A.mode n + B.mode n, fun v => by
      obtain ⟨N₁, h₁⟩ := A.trunc v
      obtain ⟨N₂, h₂⟩ := B.trunc v
      exact ⟨max N₁ N₂, fun n hn => by
        change A.mode n v + B.mode n v = 0
        rw [h₁ n (by omega), h₂ n (by omega), add_zero]⟩⟩⟩
instance : Neg (VField 𝕜 V) :=
  ⟨fun A =>
    ⟨fun n => -A.mode n, fun v => by
      obtain ⟨N, hN⟩ := A.trunc v
      exact ⟨N, fun n hn => by change -(A.mode n v) = 0; rw [hN n hn, neg_zero]⟩⟩⟩
instance : Sub (VField 𝕜 V) :=
  ⟨fun A B =>
    ⟨fun n => A.mode n - B.mode n, fun v => by
      obtain ⟨N₁, h₁⟩ := A.trunc v
      obtain ⟨N₂, h₂⟩ := B.trunc v
      exact ⟨max N₁ N₂, fun n hn => by
        change A.mode n v - B.mode n v = 0
        rw [h₁ n (by omega), h₂ n (by omega), sub_zero]⟩⟩⟩
instance : SMul 𝕜 (VField 𝕜 V) :=
  ⟨fun c A =>
    ⟨fun n => c • A.mode n, fun v => by
      obtain ⟨N, hN⟩ := A.trunc v
      exact ⟨N, fun n hn => by change c • A.mode n v = 0; rw [hN n hn, smul_zero]⟩⟩⟩

omit [Algebra ℚ 𝕜] in
@[simp] theorem zero_mode (n : ℤ) : (0 : VField 𝕜 V).mode n = 0 := rfl
omit [Algebra ℚ 𝕜] in
@[simp] theorem add_mode (A B : VField 𝕜 V) (n : ℤ) : (A + B).mode n = A.mode n + B.mode n := rfl
omit [Algebra ℚ 𝕜] in
@[simp] theorem neg_mode (A : VField 𝕜 V) (n : ℤ) : (-A).mode n = -A.mode n := rfl
omit [Algebra ℚ 𝕜] in
@[simp] theorem sub_mode (A B : VField 𝕜 V) (n : ℤ) : (A - B).mode n = A.mode n - B.mode n := rfl
omit [Algebra ℚ 𝕜] in
@[simp] theorem smul_mode (c : 𝕜) (A : VField 𝕜 V) (n : ℤ) : (c • A).mode n = c • A.mode n := rfl

instance : AddCommGroup (VField 𝕜 V) where
  add_assoc _ _ _ := by ext n v; simp [add_assoc]
  zero_add _ := by ext n v; simp
  add_zero _ := by ext n v; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext n v; simp
  add_comm _ _ := by ext n v; simp [add_comm]
  sub_eq_add_neg _ _ := by ext n v; simp [sub_eq_add_neg]

instance : Module 𝕜 (VField 𝕜 V) where
  one_smul _ := by ext n v; simp
  mul_smul _ _ _ := by ext n v; simp [mul_smul]
  smul_zero _ := by ext n v; simp
  smul_add _ _ _ := by ext n v; simp [smul_add]
  add_smul _ _ _ := by ext n v; simp [add_smul]
  zero_smul _ := by ext n v; simp

/-- The field `id(z)` that is the identity of `V`: the mode with the index `-1` is the identity, and all other modes are
zero. -/
def idField : VField 𝕜 V where
  mode n := if n = -1 then LinearMap.id else 0
  trunc _ := ⟨0, fun n hn => by rw [ite_eq_right (by omega)]; rfl⟩

omit [Algebra ℚ 𝕜] in
@[simp] theorem idField_neg_one (v : V) : (idField : VField 𝕜 V).mode (-1) v = v := by
  simp [idField]

omit [Algebra ℚ 𝕜] in
theorem idField_ne (n : ℤ) (hn : n ≠ -1) (v : V) : (idField : VField 𝕜 V).mode n v = 0 := by
  simp [idField, hn]

/-- The derivative `∂A` of a field `A`, with the modes `(∂A)₍ₙ₎ = -n A₍ₙ₋₁₎`. -/
def derivField (A : VField 𝕜 V) : VField 𝕜 V where
  mode n := -(n : 𝕜) • A.mode (n - 1)
  trunc v := by
    obtain ⟨N, hN⟩ := A.trunc v
    exact ⟨N + 1, fun n hn => by
      change -(n : 𝕜) • A.mode (n - 1) v = 0
      rw [hN (n - 1) (by omega), smul_zero]⟩

omit [Algebra ℚ 𝕜] in
@[simp]
theorem derivField_mode (A : VField 𝕜 V) (n : ℤ) (v : V) :
    (derivField A).mode n v = -(n : 𝕜) • A.mode (n - 1) v := rfl

/-- The mode with the index `-1` of an iterated derivative: `(∂ʳA)₍₋₁₎v = r! A₍₋₁₋ᵣ₎v` for every field `A`, every vector
`v` and all `r ≥ 0`. -/
theorem iter_derivField_neg_one (r : ℕ) (A : VField 𝕜 V) (v : V) :
    ((derivField^[r]) A).mode (-1) v = (r.factorial : 𝕜) • A.mode (-1 - r) v := by
  have hgen : ∀ (k : ℕ) (m : ℤ),
      ((derivField^[k]) A).mode m v =
        ((-1 : 𝕜) ^ k * (k.factorial : 𝕜) * genChoose (m : 𝕜) k) • A.mode (m - k) v := by
    intro k
    induction k with
    | zero => intro m; simp [genChoose_zero_right]
    | succ k ih =>
      intro m
      rw [Function.iterate_succ_apply', derivField_mode, ih (m - 1), smul_smul]
      have h1 : genChoose (m : 𝕜) (k + 1) * ((k + 1 : ℕ) : 𝕜) =
          (m : 𝕜) * genChoose ((m - 1 : ℤ) : 𝕜) k := by
        have hm := genChoose_mul_choose (𝕜 := 𝕜) (m : 𝕜) 1 k
        rw [Nat.add_comm 1 k, Nat.choose_one_right, genChoose_one_right, Nat.cast_one] at hm
        rw [Int.cast_sub, Int.cast_one]
        exact hm
      have hsc : -(m : 𝕜) * ((-1 : 𝕜) ^ k * (k.factorial : 𝕜) * genChoose ((m - 1 : ℤ) : 𝕜) k) =
          (-1 : 𝕜) ^ (k + 1) * ((k + 1).factorial : 𝕜) * genChoose (m : 𝕜) (k + 1) := by
        rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
        calc -(m : 𝕜) * ((-1 : 𝕜) ^ k * (k.factorial : 𝕜) * genChoose ((m - 1 : ℤ) : 𝕜) k)
            = (-1 : 𝕜) ^ k * (-1 : 𝕜) * (k.factorial : 𝕜) *
                ((m : 𝕜) * genChoose ((m - 1 : ℤ) : 𝕜) k) := by ring
          _ = (-1 : 𝕜) ^ k * (-1 : 𝕜) * (k.factorial : 𝕜) *
                (genChoose (m : 𝕜) (k + 1) * ((k + 1 : ℕ) : 𝕜)) := by rw [← h1]
          _ = _ := by ring
      rw [hsc, show m - 1 - (k : ℤ) = m - ((k + 1 : ℕ) : ℤ) by omega]
  rw [hgen r (-1), Int.cast_neg, Int.cast_one, genChoose_neg_one]
  congr 1
  have hsq : (-1 : 𝕜) ^ r * (-1 : 𝕜) ^ r = 1 := by rw [← mul_pow]; norm_num
  calc (-1 : 𝕜) ^ r * (r.factorial : 𝕜) * (-1 : 𝕜) ^ r
      = ((-1 : 𝕜) ^ r * (-1 : 𝕜) ^ r) * (r.factorial : 𝕜) := by ring
    _ = (r.factorial : 𝕜) := by rw [hsq, one_mul]

/-- The product `A₍ₖ₎B` of two fields on a module over a commutative `ℚ`-algebra, for an integer `k`. For the parities
`p` of `A` and `q` of `B` its modes are

    (A₍ₖ₎B)₍ₙ₎v = ∑ⱼ (-1)ʲ C(k,j) (A₍ₖ₋ⱼ₎(B₍ₙ₊ⱼ₎v) - (-1)^{k+pq} B₍ₙ₊ₖ₋ⱼ₎(A₍ⱼ₎v)),   j ≥ 0.

The sum is finite for every vector `v`, and `C(k,j)` is the binomial coefficient `genChoose k j`. The parities are
arguments of the definition, and only the sign depends on them. In a vertex superalgebra this is the formula for the
field of the product `a₍ₖ₎b` (`VertexSuperAlgebra.borcherds_iterate`). -/
def prodField (p q : Parity) (k : ℤ) (A B : VField 𝕜 V) : VField 𝕜 V where
  mode n :=
    { toFun := fun v =>
        finiteSum (fun j => ((-1 : 𝕜) ^ j * genChoose (k : 𝕜) j) •
          (A.mode (k - j) (B.mode (n + j) v) -
            (intSign 𝕜 k * Parity.koszulSign 𝕜 p q) • B.mode (n + k - j) (A.mode j v)))
      map_add' := fun v w => by
        have hsupp : ∀ x : V, ∃ M : ℕ, ∀ j : ℕ, M ≤ j →
            ((-1 : 𝕜) ^ j * genChoose (k : 𝕜) j) •
              (A.mode (k - j) (B.mode (n + j) x) -
                (intSign 𝕜 k * Parity.koszulSign 𝕜 p q) • B.mode (n + k - j) (A.mode j x)) = 0 := by
          intro x
          obtain ⟨N₁, h₁⟩ := B.trunc x
          obtain ⟨N₂, h₂⟩ := A.trunc x
          refine ⟨max (Int.toNat (max ((N₁ : ℤ) - n) 0)) N₂, fun j hj => ?_⟩
          rw [h₁ (n + j) (by omega), h₂ j (by omega), map_zero, map_zero, smul_zero, sub_self,
            smul_zero]
        rw [← finiteSum_add (hsupp v) (hsupp w)]
        refine finiteSum_congr fun j => ?_
        simp only [map_add, smul_add, smul_sub]
        abel
      map_smul' := fun c v => by
        have hsupp : ∃ M : ℕ, ∀ j : ℕ, M ≤ j →
            ((-1 : 𝕜) ^ j * genChoose (k : 𝕜) j) •
              (A.mode (k - j) (B.mode (n + j) v) -
                (intSign 𝕜 k * Parity.koszulSign 𝕜 p q) • B.mode (n + k - j) (A.mode j v)) = 0 := by
          obtain ⟨N₁, h₁⟩ := B.trunc v
          obtain ⟨N₂, h₂⟩ := A.trunc v
          refine ⟨max (Int.toNat (max ((N₁ : ℤ) - n) 0)) N₂, fun j hj => ?_⟩
          rw [h₁ (n + j) (by omega), h₂ j (by omega), map_zero, map_zero, smul_zero, sub_self,
            smul_zero]
        rw [RingHom.id_apply, ← finiteSum_smul c hsupp]
        refine finiteSum_congr fun j => ?_
        simp only [map_smul, smul_sub, smul_comm c] }
  trunc v := by
    obtain ⟨N₁, h₁⟩ := B.trunc v
    obtain ⟨N₂, h₂⟩ := A.trunc v
    choose f hf using fun j : Fin N₂ => B.trunc (A.mode (j : ℤ) v)
    let M₂ : ℕ := (Finset.univ : Finset (Fin N₂)).sup f
    refine ⟨max N₁ (Int.toNat (max ((M₂ : ℤ) - k + (N₂ : ℤ)) 0)), fun n hn => ?_⟩
    change finiteSum _ = 0
    apply finiteSum_eq_zero
    intro j
    rw [h₁ (n + j) (by omega), map_zero]
    by_cases hj : j < N₂
    · have hle : f ⟨j, hj⟩ ≤ M₂ := Finset.le_sup (f := f) (Finset.mem_univ (⟨j, hj⟩ : Fin N₂))
      rw [hf ⟨j, hj⟩ (n + k - j) (by omega), smul_zero, sub_self, smul_zero]
    · rw [h₂ j (by omega), map_zero, smul_zero, sub_self, smul_zero]

/-- The normally ordered product `:A(z)B(z):` of two fields for the parities `p` of `A` and `q` of `B`, that is, the
product `A₍₋₁₎B`. -/
abbrev normalOrderField (p q : Parity) (A B : VField 𝕜 V) : VField 𝕜 V :=
  prodField p q (-1) A B

theorem normalOrderField_mode (p q : Parity) (A B : VField 𝕜 V) (n : ℤ) (v : V) :
    (normalOrderField p q A B).mode n v =
      finiteSum (fun j =>
        A.mode (-1 - j) (B.mode (n + j) v) +
          Parity.koszulSign 𝕜 p q • B.mode (n - 1 - j) (A.mode j v)) := by
  change finiteSum _ = _
  refine finiteSum_congr fun j => ?_
  rw [Int.cast_neg, Int.cast_one, genChoose_neg_one, ← mul_pow, neg_one_mul, neg_neg, one_pow,
    one_smul, intSign_neg_one, neg_one_mul, neg_smul, sub_neg_eq_add,
    show n + -1 - (j : ℤ) = n - 1 - (j : ℤ) by omega]

/-- Two fields `A` and `B` are local of order `N` for the parities `p` of `A` and `q` of `B` if
`(z-w)ᴺ (A(z)B(w) - (-1)^{pq} B(w)A(z)) = 0`. In Lean this is an equation for each coefficient of the series,
applied to an arbitrary vector `v`. -/
def MutuallyLocalOrder (p q : Parity) (N : ℕ) (A B : VField 𝕜 V) : Prop :=
  ∀ (m n : ℤ) (v : V),
    ∑ j ∈ Finset.range (N + 1), ((-1 : 𝕜) ^ j * (Nat.choose N j : 𝕜)) •
      (A.mode (m + N - j) (B.mode (n + j) v) -
        Parity.koszulSign 𝕜 p q • B.mode (n + j) (A.mode (m + N - j) v)) = 0

/-- Two fields `A` and `B` are local for the parities `p` of `A` and `q` of `B` if
`(z-w)ᴺ (A(z)B(w) - (-1)^{pq} B(w)A(z)) = 0` for some number `N ≥ 0`. -/
def MutuallyLocal (p q : Parity) (A B : VField 𝕜 V) : Prop :=
  ∃ N : ℕ, MutuallyLocalOrder p q N A B

omit [Algebra ℚ 𝕜] in
theorem mutuallyLocalOrder_mono {p q : Parity} {A B : VField 𝕜 V} {N M : ℕ} (hNM : N ≤ M)
    (h : MutuallyLocalOrder p q N A B) : MutuallyLocalOrder p q M A B := by
  induction M, hNM using Nat.le_induction with
  | base => exact h
  | succ M _ ih =>
    intro m n v
    let F : ℤ → ℤ → V := fun u w =>
      A.mode u (B.mode w v) - Parity.koszulSign 𝕜 p q • B.mode w (A.mode u v)
    have h1 := ih (m + 1) n v
    have h2 := ih m (n + 1) v
    have hdiff : (∑ j ∈ Finset.range (M + 1), ((-1 : 𝕜) ^ j * (Nat.choose M j : 𝕜)) •
        F (m + 1 + M - j) (n + j)) -
      (∑ j ∈ Finset.range (M + 1), ((-1 : 𝕜) ^ j * (Nat.choose M j : 𝕜)) •
        F (m + M - j) (n + 1 + j)) = 0 := by
      rw [h1, h2, sub_self]
    change ∑ j ∈ Finset.range (M + 2), ((-1 : 𝕜) ^ j * (Nat.choose (M + 1) j : 𝕜)) •
      F (m + (M + 1 : ℕ) - j) (n + j) = 0
    rw [← hdiff]
    have hL :
        ∑ j ∈ Finset.range (M + 2), ((-1 : 𝕜) ^ j * (Nat.choose (M + 1) j : 𝕜)) •
          F (m + (M + 1 : ℕ) - j) (n + j) =
        F (m + (M + 1 : ℕ)) n +
          ∑ j ∈ Finset.range (M + 1),
            ((-1 : 𝕜) ^ (j + 1) * ((Nat.choose M j : 𝕜) + (Nat.choose M (j + 1) : 𝕜))) •
              F (m + (M + 1 : ℕ) - (j + 1 : ℕ)) (n + (j + 1 : ℕ)) := by
      rw [Finset.sum_range_succ', add_comm]
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_smul,
        Nat.cast_zero, sub_zero, add_zero]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by rw [Nat.choose_succ_succ', Nat.cast_add]
    have hR1 :
        ∑ j ∈ Finset.range (M + 1), ((-1 : 𝕜) ^ j * (Nat.choose M j : 𝕜)) •
          F (m + 1 + M - j) (n + j) =
        F (m + (M + 1 : ℕ)) n +
          ∑ j ∈ Finset.range (M + 1),
            ((-1 : 𝕜) ^ (j + 1) * (Nat.choose M (j + 1) : 𝕜)) •
              F (m + (M + 1 : ℕ) - (j + 1 : ℕ)) (n + (j + 1 : ℕ)) := by
      rw [Finset.sum_range_succ', add_comm]
      have htop : ((-1 : 𝕜) ^ (M + 1) * (Nat.choose M (M + 1) : 𝕜)) •
          F (m + (M + 1 : ℕ) - (M + 1 : ℕ)) (n + (M + 1 : ℕ)) = 0 := by
        rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self M), Nat.cast_zero, mul_zero, zero_smul]
      rw [Finset.sum_range_succ, htop, add_zero]
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_smul,
        Nat.cast_zero, sub_zero, add_zero]
      congr 1
      · congr 1; omega
      · refine Finset.sum_congr rfl fun j _ => by congr 2; omega
    have hR2 :
        -(∑ j ∈ Finset.range (M + 1), ((-1 : 𝕜) ^ j * (Nat.choose M j : 𝕜)) •
          F (m + M - j) (n + 1 + j)) =
        ∑ j ∈ Finset.range (M + 1),
          ((-1 : 𝕜) ^ (j + 1) * (Nat.choose M j : 𝕜)) •
            F (m + (M + 1 : ℕ) - (j + 1 : ℕ)) (n + (j + 1 : ℕ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← neg_smul, pow_succ]
      congr 1
      · ring
      · congr 1 <;> omega
    rw [hL, sub_eq_add_neg, hR1, hR2, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by rw [← add_smul]; congr 1; ring

omit [Algebra ℚ 𝕜] in
/-- Locality is a symmetric relation: if `A` and `B` are local for the parities `p` of `A` and `q` of `B`, then `B` and
`A` are local for the parities `q` of `B` and `p` of `A`. The proof gives the same order. The base ring can be any
commutative ring. -/
theorem mutuallyLocal_symm {p q : Parity} {A B : VField 𝕜 V}
    (h : MutuallyLocal p q A B) : MutuallyLocal q p B A := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun m n v => ?_⟩
  have h1 := hN n m v
  have hmul := congrArg (fun x : V => -((-1 : 𝕜) ^ N * Parity.koszulSign 𝕜 q p) • x) h1
  rw [smul_zero, Finset.smul_sum] at hmul
  rw [← hmul, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hidx : N + 1 - 1 - j = N - j := by omega
  rw [hidx, Nat.choose_symm hjN, smul_smul, smul_sub, smul_sub, smul_smul, smul_smul,
    Parity.koszulSign_comm 𝕜 p q]
  have hpow : (-1 : 𝕜) ^ N * (-1 : 𝕜) ^ j = (-1 : 𝕜) ^ (N - j) := by
    rw [← pow_add, show N + j = 2 * j + (N - j) by omega, pow_add, pow_mul]; norm_num
  have hks : Parity.koszulSign 𝕜 q p * Parity.koszulSign 𝕜 q p = 1 :=
    Parity.koszulSign_mul_self 𝕜 q p
  have h1c : -((-1 : 𝕜) ^ N * Parity.koszulSign 𝕜 q p) *
      ((-1 : 𝕜) ^ j * (Nat.choose N j : 𝕜)) =
      -((-1 : 𝕜) ^ (N - j) * (Nat.choose N j : 𝕜) * Parity.koszulSign 𝕜 q p) := by
    calc -((-1 : 𝕜) ^ N * Parity.koszulSign 𝕜 q p) * ((-1 : 𝕜) ^ j * (Nat.choose N j : 𝕜))
        = -(((-1 : 𝕜) ^ N * (-1 : 𝕜) ^ j) * (Nat.choose N j : 𝕜) * Parity.koszulSign 𝕜 q p) := by ring
      _ = _ := by rw [hpow]
  have h2c : -((-1 : 𝕜) ^ N * Parity.koszulSign 𝕜 q p) *
      ((-1 : 𝕜) ^ j * (Nat.choose N j : 𝕜)) * Parity.koszulSign 𝕜 q p =
      -((-1 : 𝕜) ^ (N - j) * (Nat.choose N j : 𝕜)) := by
    rw [h1c]
    calc -((-1 : 𝕜) ^ (N - j) * (Nat.choose N j : 𝕜) * Parity.koszulSign 𝕜 q p) * Parity.koszulSign 𝕜 q p
        = -((-1 : 𝕜) ^ (N - j) * (Nat.choose N j : 𝕜) * (Parity.koszulSign 𝕜 q p * Parity.koszulSign 𝕜 q p)) := by ring
      _ = _ := by rw [hks, mul_one]
  rw [h2c, h1c, show m + (N : ℤ) - ((N - j : ℕ) : ℤ) = m + (j : ℤ) by omega,
    show n + ((N - j : ℕ) : ℤ) = n + (N : ℤ) - (j : ℤ) by omega]
  simp only [neg_smul]
  abel

omit [Algebra ℚ 𝕜] in
theorem mutuallyLocal_id_left (q : Parity) (B : VField 𝕜 V) :
    MutuallyLocal Parity.even q (idField : VField 𝕜 V) B := by
  refine ⟨0, fun m n v => ?_⟩
  simp only [Nat.cast_zero, add_zero, one_smul, Parity.koszulSign_even_left]
  by_cases hm : m = -1
  · subst hm; simp
  · simp [idField_ne m hm]

omit [Algebra ℚ 𝕜] in
theorem mutuallyLocal_zero_left (p q : Parity) (B : VField 𝕜 V) :
    MutuallyLocal p q (0 : VField 𝕜 V) B :=
  ⟨0, fun _ _ _ => by simp⟩

omit [Algebra ℚ 𝕜] in
theorem mutuallyLocal_add_left {p q : Parity} {A₁ A₂ B : VField 𝕜 V}
    (h₁ : MutuallyLocal p q A₁ B) (h₂ : MutuallyLocal p q A₂ B) :
    MutuallyLocal p q (A₁ + A₂) B := by
  obtain ⟨N₁, hN₁⟩ := h₁
  obtain ⟨N₂, hN₂⟩ := h₂
  let N := max N₁ N₂
  have h1 := mutuallyLocalOrder_mono (le_max_left N₁ N₂) hN₁
  have h2 := mutuallyLocalOrder_mono (le_max_right N₁ N₂) hN₂
  refine ⟨N, fun m n v => ?_⟩
  have hsum :
      ∑ j ∈ Finset.range (N + 1), ((-1 : 𝕜) ^ j * (Nat.choose N j : 𝕜)) •
        ((A₁ + A₂).mode (m + N - j) (B.mode (n + j) v) -
          Parity.koszulSign 𝕜 p q • B.mode (n + j) ((A₁ + A₂).mode (m + N - j) v)) =
      (∑ j ∈ Finset.range (N + 1), ((-1 : 𝕜) ^ j * (Nat.choose N j : 𝕜)) •
        (A₁.mode (m + N - j) (B.mode (n + j) v) -
          Parity.koszulSign 𝕜 p q • B.mode (n + j) (A₁.mode (m + N - j) v))) +
      (∑ j ∈ Finset.range (N + 1), ((-1 : 𝕜) ^ j * (Nat.choose N j : 𝕜)) •
        (A₂.mode (m + N - j) (B.mode (n + j) v) -
          Parity.koszulSign 𝕜 p q • B.mode (n + j) (A₂.mode (m + N - j) v))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [add_mode, LinearMap.add_apply, map_add, smul_add, smul_sub]
    abel
  rw [hsum, h1 m n v, h2 m n v, add_zero]

omit [Algebra ℚ 𝕜] in
theorem mutuallyLocal_smul_left {p q : Parity} (c : 𝕜) {A B : VField 𝕜 V}
    (h : MutuallyLocal p q A B) : MutuallyLocal p q (c • A) B := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun m n v => ?_⟩
  have hsm :
      ∑ j ∈ Finset.range (N + 1), ((-1 : 𝕜) ^ j * (Nat.choose N j : 𝕜)) •
        ((c • A).mode (m + N - j) (B.mode (n + j) v) -
          Parity.koszulSign 𝕜 p q • B.mode (n + j) ((c • A).mode (m + N - j) v)) =
      c • ∑ j ∈ Finset.range (N + 1), ((-1 : 𝕜) ^ j * (Nat.choose N j : 𝕜)) •
        (A.mode (m + N - j) (B.mode (n + j) v) -
          Parity.koszulSign 𝕜 p q • B.mode (n + j) (A.mode (m + N - j) v)) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [smul_mode, LinearMap.smul_apply, map_smul, smul_comm c, smul_sub]
  rw [hsm, hN m n v, smul_zero]

omit [Algebra ℚ 𝕜] in
/-- If `A` and `B` are local for the parities `p` and `q`, then so are the derivative `∂A` and `B`. The proof raises the
order by one: if `A` and `B` are local of order `N`, then `∂A` and `B` are local of order `N + 1`. -/
theorem mutuallyLocal_deriv_left {p q : Parity} {A B : VField 𝕜 V}
    (h : MutuallyLocal p q A B) : MutuallyLocal p q (derivField A) B := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N + 1, fun m n v => ?_⟩
  let F : ℤ → ℤ → V := fun u w =>
    A.mode u (B.mode w v) - Parity.koszulSign 𝕜 p q • B.mode w (A.mode u v)
  have h2 := hN (m - 1) (n + 1) v
  have hN1 := mutuallyLocalOrder_mono (Nat.le_succ N) hN (m - 1) n v
  have hcomb :
      -((m + (N + 1 : ℕ) : ℤ) : 𝕜) •
        (∑ j ∈ Finset.range (N + 2), ((-1 : 𝕜) ^ j * (Nat.choose (N + 1) j : 𝕜)) •
          F (m - 1 + (N + 1 : ℕ) - j) (n + j)) -
      ((N + 1 : ℕ) : 𝕜) •
        (∑ j ∈ Finset.range (N + 1), ((-1 : 𝕜) ^ j * (Nat.choose N j : 𝕜)) •
          F (m - 1 + N - j) (n + 1 + j)) = 0 := by
    rw [hN1, h2, smul_zero, smul_zero, sub_self]
  rw [← hcomb]
  -- Write the second sum as a sum over `j < N + 2`: shift the index by one and use `(j+1) C(N+1,j+1) = (N+1) C(N,j)`.
  have hpad :
      -((N + 1 : ℕ) : 𝕜) •
        (∑ j ∈ Finset.range (N + 1), ((-1 : 𝕜) ^ j * (Nat.choose N j : 𝕜)) •
          F (m - 1 + N - j) (n + 1 + j)) =
      ∑ j ∈ Finset.range (N + 2),
        ((j : 𝕜) * ((-1 : 𝕜) ^ j * (Nat.choose (N + 1) j : 𝕜))) •
          F (m - 1 + (N + 1 : ℕ) - j) (n + j) := by
    conv_rhs =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, zero_smul, add_zero]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, pow_succ]
    have hch : ((j + 1 : ℕ) : 𝕜) * (Nat.choose (N + 1) (j + 1) : 𝕜) =
        ((N + 1 : ℕ) : 𝕜) * (Nat.choose N j : 𝕜) := by
      have hnat : (j + 1) * Nat.choose (N + 1) (j + 1) = (N + 1) * Nat.choose N j := by
        simpa [mul_comm] using (Nat.add_one_mul_choose_eq N j).symm
      simpa only [Nat.cast_mul] using congrArg (Nat.cast (R := 𝕜)) hnat
    have hsc : -((N + 1 : ℕ) : 𝕜) * ((-1 : 𝕜) ^ j * (Nat.choose N j : 𝕜)) =
        ((j + 1 : ℕ) : 𝕜) * ((-1 : 𝕜) ^ j * (-1 : 𝕜) * (Nat.choose (N + 1) (j + 1) : 𝕜)) := by
      calc -((N + 1 : ℕ) : 𝕜) * ((-1 : 𝕜) ^ j * (Nat.choose N j : 𝕜))
          = -((-1 : 𝕜) ^ j * (((N + 1 : ℕ) : 𝕜) * (Nat.choose N j : 𝕜))) := by ring
        _ = -((-1 : 𝕜) ^ j * (((j + 1 : ℕ) : 𝕜) * (Nat.choose (N + 1) (j + 1) : 𝕜))) := by
            rw [← hch]
        _ = _ := by ring
    rw [hsc, show m - 1 + (N : ℤ) - (j : ℤ) = m - 1 + ((N + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) by omega,
      show n + 1 + (j : ℤ) = n + ((j + 1 : ℕ) : ℤ) by omega]
  rw [sub_eq_add_neg, ← neg_smul, hpad, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, ← add_smul]
  change ((-1 : 𝕜) ^ j * (Nat.choose (N + 1) j : 𝕜)) •
    (-((m + (N + 1 : ℕ) - j : ℤ) : 𝕜) • A.mode (m + (N + 1 : ℕ) - j - 1) (B.mode (n + j) v) -
      Parity.koszulSign 𝕜 p q • B.mode (n + j)
        (-((m + (N + 1 : ℕ) - j : ℤ) : 𝕜) • A.mode (m + (N + 1 : ℕ) - j - 1) v)) = _
  rw [map_smul, smul_comm (Parity.koszulSign 𝕜 p q), ← smul_sub, smul_smul]
  have hidx : m + (N + 1 : ℕ) - (j : ℤ) - 1 = m - 1 + (N + 1 : ℕ) - (j : ℤ) := by omega
  rw [hidx]
  congr 1
  push_cast; ring

/-- Dong's lemma. If the fields `A`, `B`, `C` are pairwise local for the parities `p`, `q`, `r`, then the product
`A₍ₖ₎B` (`prodField p q k A B`) and `C` are local for the parities `p + q` and `r`, for every integer `k`. The base
ring is a commutative `ℚ`-algebra. -/
theorem dongs_lemma {p q r : Parity} {A B C : VField 𝕜 V} (k : ℤ)
    (hAB : MutuallyLocal p q A B) (hAC : MutuallyLocal p r A C) (hBC : MutuallyLocal q r B C) :
    MutuallyLocal (p + q) r (prodField p q k A B) C := by
  obtain ⟨N₁, h₁⟩ := hAB
  obtain ⟨N₂, h₂⟩ := hAC
  obtain ⟨N₃, h₃⟩ := hBC
  let R : ℕ := Int.toNat (max ((N₁ : ℤ) - k) 0)
  refine ⟨R + N₂ + N₃, fun n t v => ?_⟩
  -- `P k' m n' x` is the formula for the mode with the index `n'` of the product of `A` and `B` with the index `k'`,
  -- applied to `x`, where the indices of all modes of `A` are raised by `m`.
  let P : ℤ → ℤ → ℤ → V → V := fun k' m n' x =>
    finiteSum (fun i => ((-1 : 𝕜) ^ i * genChoose (k' : 𝕜) i) •
      (A.mode (k' + m - i) (B.mode (n' + i) x) -
        (intSign 𝕜 k' * Parity.koszulSign 𝕜 p q) • B.mode (n' + k' - i) (A.mode (m + i) x)))
  have hP0 : ∀ n' x, P k 0 n' x = (prodField p q k A B).mode n' x := fun n' x => by
    change finiteSum _ = finiteSum _
    refine finiteSum_congr fun i => by simp
  -- `Q k' m n' t'` is the supercommutator of the operator `P k' m n'` and the mode of `C` with the index `t'`, applied
  -- to the vector `v`.
  let Q : ℤ → ℤ → ℤ → ℤ → V := fun k' m n' t' =>
    P k' m n' (C.mode t' v) - Parity.koszulSign 𝕜 (p + q) r • C.mode t' (P k' m n' v)
  -- Three commuting difference operators on the functions of `(m, n', t')`: `Δ₁` is the shift of `n'` minus the shift
  -- of `m`, `Δ₂` is the shift of `m` minus the shift of `t'`, and `Δ₃` is the shift of `n'` minus the shift of `t'`. So
  -- `Δ₃ = Δ₁ + Δ₂`. In terms of the coordinates `z`, `w`, `x` of `A`, `B`, `C` they are the factors `w-z`, `z-x` and
  -- `w-x`.
  let Δ₁ : (ℤ → ℤ → ℤ → V) →ₗ[𝕜] (ℤ → ℤ → ℤ → V) :=
    { toFun := fun f m n' t' => f m (n' + 1) t' - f (m + 1) n' t'
      map_add' := fun f g => by ext m n' t'; dsimp; abel
      map_smul' := fun c f => by ext m n' t'; dsimp; rw [smul_sub] }
  let Δ₂ : (ℤ → ℤ → ℤ → V) →ₗ[𝕜] (ℤ → ℤ → ℤ → V) :=
    { toFun := fun f m n' t' => f (m + 1) n' t' - f m n' (t' + 1)
      map_add' := fun f g => by ext m n' t'; dsimp; abel
      map_smul' := fun c f => by ext m n' t'; dsimp; rw [smul_sub] }
  let Δ₃ : (ℤ → ℤ → ℤ → V) →ₗ[𝕜] (ℤ → ℤ → ℤ → V) :=
    { toFun := fun f m n' t' => f m (n' + 1) t' - f m n' (t' + 1)
      map_add' := fun f g => by ext m n' t'; dsimp; abel
      map_smul' := fun c f => by ext m n' t'; dsimp; rw [smul_sub] }
  have hΔ_add : Δ₃ = Δ₁ + Δ₂ := by
    ext f m n' t'; change f m (n' + 1) t' - f m n' (t' + 1) =
      (f m (n' + 1) t' - f (m + 1) n' t') + (f (m + 1) n' t' - f m n' (t' + 1))
    abel
  have hΔ_comm12 : Commute Δ₁ Δ₂ := by
    rw [Commute, SemiconjBy]; ext f m n' t'
    change (f (m + 1) (n' + 1) t' - f m (n' + 1) (t' + 1)) -
        (f (m + 1 + 1) n' t' - f (m + 1) n' (t' + 1)) =
      (f (m + 1) (n' + 1) t' - f (m + 1 + 1) n' t') -
        (f m (n' + 1) (t' + 1) - f (m + 1) n' (t' + 1))
    abel
  -- The powers of `Δ₃` and `Δ₂` are alternating sums of shifts with binomial coefficients.
  have hΔ₃_pow : ∀ (M : ℕ) (f : ℤ → ℤ → ℤ → V) (m n' t' : ℤ),
      ((Δ₃ ^ M) f) m n' t' =
        ∑ j ∈ Finset.range (M + 1), ((-1 : 𝕜) ^ j * (Nat.choose M j : 𝕜)) •
          f m (n' + M - j) (t' + j) := by
    intro M
    induction M with
    | zero => intro f m n' t'; simp
    | succ M ih =>
      intro f m n' t'
      rw [pow_succ, mul_apply_eq_comp, ih (Δ₃ f) m n' t']
      have h1 : ∑ j ∈ Finset.range (M + 1), ((-1 : 𝕜) ^ j * (Nat.choose M j : 𝕜)) •
          (f m (n' + M - j + 1) (t' + j) - f m (n' + M - j) (t' + j + 1)) =
        (∑ j ∈ Finset.range (M + 1), ((-1 : 𝕜) ^ j * (Nat.choose M j : 𝕜)) •
          f m (n' + M - j + 1) (t' + j)) -
        (∑ j ∈ Finset.range (M + 1), ((-1 : 𝕜) ^ j * (Nat.choose M j : 𝕜)) •
          f m (n' + M - j) (t' + j + 1)) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => smul_sub _ _ _
      change ∑ j ∈ Finset.range (M + 1), ((-1 : 𝕜) ^ j * (Nat.choose M j : 𝕜)) •
        (f m (n' + M - j + 1) (t' + j) - f m (n' + M - j) (t' + j + 1)) = _
      rw [h1]
      -- Combine the two sums with Pascal's rule, as in the proof of `mutuallyLocalOrder_mono`.
      symm
      rw [Finset.sum_range_succ', add_comm]
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_smul,
        Nat.cast_zero, sub_zero, add_zero]
      have hA : ∑ j ∈ Finset.range (M + 1), ((-1 : 𝕜) ^ j * (Nat.choose M j : 𝕜)) •
          f m (n' + M - j + 1) (t' + j) =
        f m (n' + (M + 1 : ℕ)) t' +
          ∑ j ∈ Finset.range (M + 1), ((-1 : 𝕜) ^ (j + 1) * (Nat.choose M (j + 1) : 𝕜)) •
            f m (n' + (M + 1 : ℕ) - (j + 1 : ℕ)) (t' + (j + 1 : ℕ)) := by
        rw [Finset.sum_range_succ', add_comm]
        have htop : ((-1 : 𝕜) ^ (M + 1) * (Nat.choose M (M + 1) : 𝕜)) •
            f m (n' + (M + 1 : ℕ) - (M + 1 : ℕ)) (t' + (M + 1 : ℕ)) = 0 := by
          rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self M), Nat.cast_zero, mul_zero, zero_smul]
        rw [Finset.sum_range_succ, htop, add_zero]
        simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_smul,
          Nat.cast_zero, sub_zero, add_zero]
        congr 1
        · congr 1; omega
        · refine Finset.sum_congr rfl fun j _ => by
            rw [show n' + (M : ℤ) - ((j + 1 : ℕ) : ℤ) + 1 = n' + ((M + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) by omega]
      have hB : -(∑ j ∈ Finset.range (M + 1), ((-1 : 𝕜) ^ j * (Nat.choose M j : 𝕜)) •
          f m (n' + M - j) (t' + j + 1)) =
        ∑ j ∈ Finset.range (M + 1), ((-1 : 𝕜) ^ (j + 1) * (Nat.choose M j : 𝕜)) •
          f m (n' + (M + 1 : ℕ) - (j + 1 : ℕ)) (t' + (j + 1 : ℕ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← neg_smul, pow_succ]
        congr 1
        · ring
        · rw [show n' + (M : ℤ) - (j : ℤ) = n' + ((M + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) by omega,
            show t' + (j : ℤ) + 1 = t' + ((j + 1 : ℕ) : ℤ) by omega]
      rw [sub_eq_add_neg, hA, hB, add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.choose_succ_succ', Nat.cast_add, ← add_smul]
      congr 1; ring
  have hΔ₂_pow : ∀ (M : ℕ) (f : ℤ → ℤ → ℤ → V) (m n' t' : ℤ),
      ((Δ₂ ^ M) f) m n' t' =
        ∑ j ∈ Finset.range (M + 1), ((-1 : 𝕜) ^ j * (Nat.choose M j : 𝕜)) •
          f (m + M - j) n' (t' + j) := by
    intro M
    induction M with
    | zero => intro f m n' t'; simp
    | succ M ih =>
      intro f m n' t'
      rw [pow_succ, mul_apply_eq_comp, ih (Δ₂ f) m n' t']
      have h1 : ∑ j ∈ Finset.range (M + 1), ((-1 : 𝕜) ^ j * (Nat.choose M j : 𝕜)) •
          (f (m + M - j + 1) n' (t' + j) - f (m + M - j) n' (t' + j + 1)) =
        (∑ j ∈ Finset.range (M + 1), ((-1 : 𝕜) ^ j * (Nat.choose M j : 𝕜)) •
          f (m + M - j + 1) n' (t' + j)) -
        (∑ j ∈ Finset.range (M + 1), ((-1 : 𝕜) ^ j * (Nat.choose M j : 𝕜)) •
          f (m + M - j) n' (t' + j + 1)) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => smul_sub _ _ _
      change ∑ j ∈ Finset.range (M + 1), ((-1 : 𝕜) ^ j * (Nat.choose M j : 𝕜)) •
        (f (m + M - j + 1) n' (t' + j) - f (m + M - j) n' (t' + j + 1)) = _
      rw [h1]
      symm
      rw [Finset.sum_range_succ', add_comm]
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_smul,
        Nat.cast_zero, sub_zero, add_zero]
      have hA : ∑ j ∈ Finset.range (M + 1), ((-1 : 𝕜) ^ j * (Nat.choose M j : 𝕜)) •
          f (m + M - j + 1) n' (t' + j) =
        f (m + (M + 1 : ℕ)) n' t' +
          ∑ j ∈ Finset.range (M + 1), ((-1 : 𝕜) ^ (j + 1) * (Nat.choose M (j + 1) : 𝕜)) •
            f (m + (M + 1 : ℕ) - (j + 1 : ℕ)) n' (t' + (j + 1 : ℕ)) := by
        rw [Finset.sum_range_succ', add_comm]
        have htop : ((-1 : 𝕜) ^ (M + 1) * (Nat.choose M (M + 1) : 𝕜)) •
            f (m + (M + 1 : ℕ) - (M + 1 : ℕ)) n' (t' + (M + 1 : ℕ)) = 0 := by
          rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self M), Nat.cast_zero, mul_zero, zero_smul]
        rw [Finset.sum_range_succ, htop, add_zero]
        simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_smul,
          Nat.cast_zero, sub_zero, add_zero]
        congr 1
        · congr 1; omega
        · refine Finset.sum_congr rfl fun j _ => by
            rw [show m + (M : ℤ) - ((j + 1 : ℕ) : ℤ) + 1 = m + ((M + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) by omega]
      have hB : -(∑ j ∈ Finset.range (M + 1), ((-1 : 𝕜) ^ j * (Nat.choose M j : 𝕜)) •
          f (m + M - j) n' (t' + j + 1)) =
        ∑ j ∈ Finset.range (M + 1), ((-1 : 𝕜) ^ (j + 1) * (Nat.choose M j : 𝕜)) •
          f (m + (M + 1 : ℕ) - (j + 1 : ℕ)) n' (t' + (j + 1 : ℕ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← neg_smul, pow_succ]
        congr 1
        · ring
        · rw [show m + (M : ℤ) - (j : ℤ) = m + ((M + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) by omega,
            show t' + (j : ℤ) + 1 = t' + ((j + 1 : ℕ) : ℤ) by omega]
      rw [sub_eq_add_neg, hA, hB, add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.choose_succ_succ', Nat.cast_add, ← add_smul]
      congr 1; ring
  -- Pascal's rule for the binomial coefficients gives a recursion for `P`. It implies `Δ₁ (Q k') = -Q (k' + 1)`.
  have hP_rec : ∀ (k' m n' : ℤ) (x : V),
      P k' m (n' + 1) x - P k' (m + 1) n' x = - P (k' + 1) m n' x := by
    intro k' m n' x
    have hP_pos : P (k' + 1) m n' x = P k' (m + 1) n' x - P k' m (n' + 1) x := by
      dsimp only [P]
      -- Write `P` as the difference of two sums, one with the products `A B` and one with the products `B A`.
      have h1supp : ∀ (a b c : ℤ), ∃ M : ℕ, ∀ i : ℕ, M ≤ i →
          ((-1 : 𝕜) ^ i * genChoose (c : 𝕜) i) • A.mode (c + a - i) (B.mode (b + i) x) = 0 := by
        intro a b c; obtain ⟨Mb, hMb⟩ := B.trunc x
        exact ⟨Int.toNat (max ((Mb : ℤ) - b) 0), fun i hi => by
          rw [hMb (b + i) (by omega), map_zero, smul_zero]⟩
      have h2supp : ∀ (a b c : ℤ), ∃ M : ℕ, ∀ i : ℕ, M ≤ i →
          ((-1 : 𝕜) ^ i * genChoose (c : 𝕜) i) •
            ((intSign 𝕜 c * Parity.koszulSign 𝕜 p q) • B.mode (b + c - i) (A.mode (a + i) x)) = 0 := by
        intro a b c; obtain ⟨Ma, hMa⟩ := A.trunc x
        exact ⟨Int.toNat (max ((Ma : ℤ) - a) 0), fun i hi => by
          rw [hMa (a + i) (by omega), map_zero, smul_zero, smul_zero]⟩
      have hsplit : ∀ a b c : ℤ,
          finiteSum (fun i => ((-1 : 𝕜) ^ i * genChoose (c : 𝕜) i) •
            (A.mode (c + a - i) (B.mode (b + i) x) -
              (intSign 𝕜 c * Parity.koszulSign 𝕜 p q) • B.mode (b + c - i) (A.mode (a + i) x))) =
          finiteSum (fun i => ((-1 : 𝕜) ^ i * genChoose (c : 𝕜) i) •
            A.mode (c + a - i) (B.mode (b + i) x)) -
          finiteSum (fun i => ((-1 : 𝕜) ^ i * genChoose (c : 𝕜) i) •
            ((intSign 𝕜 c * Parity.koszulSign 𝕜 p q) • B.mode (b + c - i) (A.mode (a + i) x))) := by
        intro a b c
        rw [← finiteSum_sub (h1supp a b c) (h2supp a b c)]
        exact finiteSum_congr fun i => smul_sub _ _ _
      rw [hsplit, hsplit, hsplit]
      have hp1 :
          finiteSum (fun i => ((-1 : 𝕜) ^ i * genChoose ((k' + 1 : ℤ) : 𝕜) i) •
            A.mode (k' + 1 + m - i) (B.mode (n' + i) x)) =
          finiteSum (fun i => ((-1 : 𝕜) ^ i * genChoose (k' : 𝕜) i) •
            A.mode (k' + (m + 1) - i) (B.mode (n' + i) x)) -
          finiteSum (fun i => ((-1 : 𝕜) ^ i * genChoose (k' : 𝕜) i) •
            A.mode (k' + m - i) (B.mode (n' + 1 + i) x)) := by
        have hsh :
            finiteSum (fun i => ((-1 : 𝕜) ^ i * genChoose (k' : 𝕜) i) •
              A.mode (k' + m - i) (B.mode (n' + 1 + i) x)) =
            finiteSum (fun i => if i = 0 then 0 else
              ((-1 : 𝕜) ^ (i - 1) * genChoose (k' : 𝕜) (i - 1)) •
                A.mode (k' + 1 + m - i) (B.mode (n' + i) x)) := by
          symm
          rw [finiteSum_shift (by simp)]
          · refine finiteSum_congr fun i => ?_
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
            rw [show k' + 1 + m - ((i + 1 : ℕ) : ℤ) = k' + m - (i : ℤ) by omega,
              show n' + ((i + 1 : ℕ) : ℤ) = n' + 1 + (i : ℤ) by omega]
          · obtain ⟨Mb, hMb⟩ := B.trunc x
            refine ⟨Int.toNat (max ((Mb : ℤ) - n') 0) + 1, fun i hi => ?_⟩
            cases i with
            | zero => simp
            | succ i' =>
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
              rw [hMb (n' + (i' + 1 : ℕ)) (by omega), map_zero, smul_zero]
        rw [hsh, ← finiteSum_sub (h1supp (m + 1) n' k')]
        · refine finiteSum_congr fun i => ?_
          cases i with
          | zero =>
            simp only [↓reduceIte, sub_zero, pow_zero, genChoose_zero_right, mul_one, one_smul,
              Nat.cast_zero, add_zero]
            rw [show k' + 1 + m = k' + (m + 1) by omega]
          | succ i' =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
            rw [show k' + (m + 1) - ((i' + 1 : ℕ) : ℤ) = k' + 1 + m - ((i' + 1 : ℕ) : ℤ) by omega,
              ← sub_smul, Int.cast_add, Int.cast_one, ← genChoose_succ_succ]
            congr 1; rw [pow_succ]; ring
        · obtain ⟨Mb, hMb⟩ := B.trunc x
          refine ⟨Int.toNat (max ((Mb : ℤ) - n') 0) + 1, fun i hi => ?_⟩
          cases i with
          | zero => simp
          | succ i' =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
            rw [hMb (n' + (i' + 1 : ℕ)) (by omega), map_zero, smul_zero]
      have hp2 :
          finiteSum (fun i => ((-1 : 𝕜) ^ i * genChoose ((k' + 1 : ℤ) : 𝕜) i) •
            ((intSign 𝕜 (k' + 1) * Parity.koszulSign 𝕜 p q) • B.mode (n' + (k' + 1) - i) (A.mode (m + i) x))) =
          finiteSum (fun i => ((-1 : 𝕜) ^ i * genChoose (k' : 𝕜) i) •
            ((intSign 𝕜 k' * Parity.koszulSign 𝕜 p q) • B.mode (n' + k' - i) (A.mode (m + 1 + i) x))) -
          finiteSum (fun i => ((-1 : 𝕜) ^ i * genChoose (k' : 𝕜) i) •
            ((intSign 𝕜 k' * Parity.koszulSign 𝕜 p q) • B.mode (n' + 1 + k' - i) (A.mode (m + i) x))) := by
        have hsh :
            finiteSum (fun i => ((-1 : 𝕜) ^ i * genChoose (k' : 𝕜) i) •
              ((intSign 𝕜 k' * Parity.koszulSign 𝕜 p q) • B.mode (n' + k' - i) (A.mode (m + 1 + i) x))) =
            finiteSum (fun i => if i = 0 then 0 else
              ((-1 : 𝕜) ^ (i - 1) * genChoose (k' : 𝕜) (i - 1)) •
                ((intSign 𝕜 k' * Parity.koszulSign 𝕜 p q) •
                  B.mode (n' + (k' + 1) - i) (A.mode (m + i) x))) := by
          symm
          rw [finiteSum_shift (by simp)]
          · refine finiteSum_congr fun i => ?_
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
            rw [show n' + (k' + 1) - ((i + 1 : ℕ) : ℤ) = n' + k' - (i : ℤ) by omega,
              show m + ((i + 1 : ℕ) : ℤ) = m + 1 + (i : ℤ) by omega]
          · obtain ⟨Ma, hMa⟩ := A.trunc x
            refine ⟨Int.toNat (max ((Ma : ℤ) - m) 0) + 1, fun i hi => ?_⟩
            cases i with
            | zero => simp
            | succ i' =>
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
              rw [hMa (m + (i' + 1 : ℕ)) (by omega), map_zero, smul_zero, smul_zero]
        rw [hsh, ← finiteSum_sub]
        · refine finiteSum_congr fun i => ?_
          cases i with
          | zero =>
            simp only [↓reduceIte, zero_sub, pow_zero, genChoose_zero_right, mul_one, one_smul,
              Nat.cast_zero, sub_zero, add_zero, intSign_add, intSign_one, mul_neg_one, neg_mul,
              neg_smul]
            rw [show n' + (k' + 1) = n' + 1 + k' by omega]
          | succ i' =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
            rw [show n' + 1 + k' - ((i' + 1 : ℕ) : ℤ) = n' + (k' + 1) - ((i' + 1 : ℕ) : ℤ) by omega,
              smul_smul, smul_smul, smul_smul, ← sub_smul, Int.cast_add, Int.cast_one,
              ← genChoose_succ_succ, intSign_add, intSign_one]
            congr 1; rw [pow_succ]; ring
        · obtain ⟨Ma, hMa⟩ := A.trunc x
          refine ⟨Int.toNat (max ((Ma : ℤ) - m) 0) + 1, fun i hi => ?_⟩
          cases i with
          | zero => simp
          | succ i' =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
            rw [hMa (m + (i' + 1 : ℕ)) (by omega), map_zero, smul_zero, smul_zero]
        · exact h2supp m (n' + 1) k'
      rw [hp1, hp2]; abel
    rw [hP_pos]; abel
  have hΔ₁_Q : ∀ (s : ℕ) (k' : ℤ), (Δ₁ ^ s) (Q k') = ((-1 : 𝕜) ^ s) • Q (k' + s) := by
    intro s
    induction s with
    | zero => intro k'; simp
    | succ s ih =>
      intro k'
      rw [pow_succ, mul_apply_eq_comp]
      have h1 : Δ₁ (Q k') = - Q (k' + 1) := by
        ext m n' t'
        change Q k' m (n' + 1) t' - Q k' (m + 1) n' t' = - Q (k' + 1) m n' t'
        dsimp only [Q]
        have hstep1 := hP_rec k' m n' (C.mode t' v)
        have hstep2 := hP_rec k' m n' v
        calc (P k' m (n' + 1) (C.mode t' v) - Parity.koszulSign 𝕜 (p + q) r • C.mode t' (P k' m (n' + 1) v)) -
              (P k' (m + 1) n' (C.mode t' v) - Parity.koszulSign 𝕜 (p + q) r • C.mode t' (P k' (m + 1) n' v))
            = (P k' m (n' + 1) (C.mode t' v) - P k' (m + 1) n' (C.mode t' v)) -
                Parity.koszulSign 𝕜 (p + q) r • C.mode t' (P k' m (n' + 1) v - P k' (m + 1) n' v) := by
              rw [map_sub, smul_sub]; abel
          _ = -P (k' + 1) m n' (C.mode t' v) -
                Parity.koszulSign 𝕜 (p + q) r • C.mode t' (-P (k' + 1) m n' v) := by
              rw [hstep1, hstep2]
          _ = -(P (k' + 1) m n' (C.mode t' v) - Parity.koszulSign 𝕜 (p + q) r • C.mode t' (P (k' + 1) m n' v)) := by
              rw [map_neg, smul_neg]; abel
      rw [h1, map_neg, ih (k' + 1), ← neg_smul, pow_succ, mul_neg_one]
      congr 1; ext m n' t'; rw [show k' + 1 + (s : ℤ) = k' + ((s + 1 : ℕ) : ℤ) by omega]
  -- If `k' ≥ N₁`, then `P k' m n' x = 0` by the locality of `A` and `B`, so `Q k' = 0`.
  have hQ_large : ∀ k' : ℤ, (N₁ : ℤ) ≤ k' → Q k' = 0 := by
    intro k' hk'
    lift k' to ℕ using (by omega)
    have hP0' : ∀ (m n' : ℤ) (x : V), P (k' : ℤ) m n' x = 0 := by
      intro m n' x
      have hloc_k := mutuallyLocalOrder_mono (by omega : N₁ ≤ k') h₁ m n' x
      dsimp only [P]
      rw [finiteSum_eq_sum_range (N := k' + 1) (fun i hi => by
        rw [Int.cast_natCast, genChoose_natCast, Nat.choose_eq_zero_of_lt (by omega),
          Nat.cast_zero, mul_zero, zero_smul])]
      have hsplit :
          ∑ i ∈ Finset.range (k' + 1), ((-1 : 𝕜) ^ i * genChoose ((k' : ℤ) : 𝕜) i) •
            (A.mode (k' + m - i) (B.mode (n' + i) x) -
              (intSign 𝕜 (k' : ℤ) * Parity.koszulSign 𝕜 p q) • B.mode (n' + k' - i) (A.mode (m + i) x)) =
          (∑ i ∈ Finset.range (k' + 1), ((-1 : 𝕜) ^ i * (Nat.choose k' i : 𝕜)) •
            A.mode (m + k' - i) (B.mode (n' + i) x)) -
          (∑ i ∈ Finset.range (k' + 1), ((-1 : 𝕜) ^ i * (Nat.choose k' i : 𝕜)) •
            ((intSign 𝕜 (k' : ℤ) * Parity.koszulSign 𝕜 p q) • B.mode (n' + k' - i) (A.mode (m + i) x))) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Int.cast_natCast, genChoose_natCast, smul_sub, add_comm (k' : ℤ) m]
      have hrev :
          ∑ i ∈ Finset.range (k' + 1), ((-1 : 𝕜) ^ i * (Nat.choose k' i : 𝕜)) •
            ((intSign 𝕜 (k' : ℤ) * Parity.koszulSign 𝕜 p q) • B.mode (n' + k' - i) (A.mode (m + i) x)) =
          ∑ i ∈ Finset.range (k' + 1), ((-1 : 𝕜) ^ i * (Nat.choose k' i : 𝕜)) •
            (Parity.koszulSign 𝕜 p q • B.mode (n' + i) (A.mode (m + k' - i) x)) := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hik : i ≤ k' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hidx : k' + 1 - 1 - i = k' - i := by omega
        rw [hidx, Nat.choose_symm hik, smul_smul, smul_smul, intSign_natCast]
        have hpow : (-1 : 𝕜) ^ (k' - i) * (-1 : 𝕜) ^ k' = (-1 : 𝕜) ^ i := by
          rw [← pow_add, show k' - i + k' = 2 * (k' - i) + i by omega, pow_add, pow_mul]; norm_num
        have hsc : (-1 : 𝕜) ^ (k' - i) * (Nat.choose k' i : 𝕜) *
            ((-1 : 𝕜) ^ k' * Parity.koszulSign 𝕜 p q) =
            (-1 : 𝕜) ^ i * (Nat.choose k' i : 𝕜) * Parity.koszulSign 𝕜 p q := by
          calc (-1 : 𝕜) ^ (k' - i) * (Nat.choose k' i : 𝕜) * ((-1 : 𝕜) ^ k' * Parity.koszulSign 𝕜 p q)
              = ((-1 : 𝕜) ^ (k' - i) * (-1 : 𝕜) ^ k') * ((Nat.choose k' i : 𝕜) * Parity.koszulSign 𝕜 p q) := by ring
            _ = (-1 : 𝕜) ^ i * ((Nat.choose k' i : 𝕜) * Parity.koszulSign 𝕜 p q) := by rw [hpow]
            _ = _ := by ring
        rw [hsc, show n' + (k' : ℤ) - ((k' - i : ℕ) : ℤ) = n' + (i : ℤ) by omega,
          show m + ((k' - i : ℕ) : ℤ) = m + (k' : ℤ) - (i : ℤ) by omega]
      rw [hsplit, hrev, ← Finset.sum_sub_distrib]
      have hcomb : ∑ i ∈ Finset.range (k' + 1),
          (((-1 : 𝕜) ^ i * (Nat.choose k' i : 𝕜)) • A.mode (m + k' - i) (B.mode (n' + i) x) -
            ((-1 : 𝕜) ^ i * (Nat.choose k' i : 𝕜)) •
              (Parity.koszulSign 𝕜 p q • B.mode (n' + i) (A.mode (m + k' - i) x))) = 0 := by
        rw [← hloc_k]; refine Finset.sum_congr rfl fun i _ => (smul_sub _ _ _).symm
      exact hcomb
    ext m n' t'
    change P (k' : ℤ) m n' (C.mode t' v) - Parity.koszulSign 𝕜 (p + q) r • C.mode t' (P (k' : ℤ) m n' v) = 0
    rw [hP0', hP0', map_zero, smul_zero, sub_self]
  -- If `a ≥ N₂`, then `(Δ₂^a * Δ₃^N₃) (Q k') = 0` by the locality of `A` and `C` and the locality of `B` and `C`.
  have hQ_small : ∀ (a : ℕ) (k' : ℤ), N₂ ≤ a → ((Δ₂ ^ a * Δ₃ ^ N₃) (Q k')) = 0 := by
    intro a k' ha
    have hAC_a := mutuallyLocalOrder_mono ha h₂
    ext m n' t'
    rw [mul_apply_eq_comp, hΔ₂_pow]
    -- There is a number `I` such that the terms with `i ≥ I` are zero in all sums `P` that occur below, for all
    -- `j₁ ≤ a` and all `j₂ ≤ N₃`.
    let Tset := Finset.Icc t' (t' + (a : ℤ) + (N₃ : ℤ))
    have hI_ex : ∃ I : ℕ, ∀ t'' ∈ Tset, ∀ i : ℕ, I ≤ i →
        (∀ j₂ ≤ N₃, B.mode (n' + N₃ - j₂ + i) (C.mode t'' v) = 0 ∧ B.mode (n' + N₃ - j₂ + i) v = 0) ∧
        (∀ j₁ ≤ a, A.mode (m + a - j₁ + i) (C.mode t'' v) = 0 ∧ A.mode (m + a - j₁ + i) v = 0) := by
      choose fB hfB using fun t'' : ℤ => B.trunc (C.mode t'' v)
      choose fA hfA using fun t'' : ℤ => A.trunc (C.mode t'' v)
      obtain ⟨NBv, hNBv⟩ := B.trunc v
      obtain ⟨NAv, hNAv⟩ := A.trunc v
      let MB := max (Tset.sup fB) NBv
      let MA := max (Tset.sup fA) NAv
      refine ⟨max (Int.toNat (max ((MB : ℤ) - n') 0)) (Int.toNat (max ((MA : ℤ) - m) 0)) + 1,
        fun t'' ht'' i hi => ⟨fun j₂ hj₂ => ⟨?_, ?_⟩, fun j₁ hj₁ => ⟨?_, ?_⟩⟩⟩
      · exact hfB t'' _ (by have := Finset.le_sup (f := fB) ht''; omega)
      · exact hNBv _ (by omega)
      · exact hfA t'' _ (by have := Finset.le_sup (f := fA) ht''; omega)
      · exact hNAv _ (by omega)
    obtain ⟨I, hI⟩ := hI_ex
    -- The value of `(Δ₃^N₃) (Q k')` at `(m + a - j₁, n', t' + j₁)` is the following sum over `i < I`.
    have hexpand : ∀ j₁ ∈ Finset.range (a + 1),
        ((Δ₃ ^ N₃) (Q k')) (m + a - j₁) n' (t' + j₁) =
        ∑ i ∈ Finset.range I, ((-1 : 𝕜) ^ i * genChoose (k' : 𝕜) i) •
          ((∑ j₂ ∈ Finset.range (N₃ + 1), ((-1 : 𝕜) ^ j₂ * (Nat.choose N₃ j₂ : 𝕜)) •
            (A.mode (k' + (m + a - j₁) - i) (B.mode (n' + N₃ - j₂ + i) (C.mode (t' + j₁ + j₂) v)) -
              Parity.koszulSign 𝕜 (p + q) r •
                C.mode (t' + j₁ + j₂) (A.mode (k' + (m + a - j₁) - i) (B.mode (n' + N₃ - j₂ + i) v)))) -
          (intSign 𝕜 k' * Parity.koszulSign 𝕜 p q) •
            (∑ j₂ ∈ Finset.range (N₃ + 1), ((-1 : 𝕜) ^ j₂ * (Nat.choose N₃ j₂ : 𝕜)) •
              (B.mode (n' + N₃ - j₂ + k' - i) (A.mode (m + a - j₁ + i) (C.mode (t' + j₁ + j₂) v)) -
                Parity.koszulSign 𝕜 (p + q) r •
                  C.mode (t' + j₁ + j₂) (B.mode (n' + N₃ - j₂ + k' - i) (A.mode (m + a - j₁ + i) v))))) := by
      intro j₁ hj₁
      have hj₁' : j₁ ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)
      rw [hΔ₃_pow]
      have hQ_step : ∀ j₂ ∈ Finset.range (N₃ + 1),
          Q k' (m + a - j₁) (n' + N₃ - j₂) (t' + j₁ + j₂) =
          ∑ i ∈ Finset.range I, ((-1 : 𝕜) ^ i * genChoose (k' : 𝕜) i) •
            ((A.mode (k' + (m + a - j₁) - i) (B.mode (n' + N₃ - j₂ + i) (C.mode (t' + j₁ + j₂) v)) -
              Parity.koszulSign 𝕜 (p + q) r •
                C.mode (t' + j₁ + j₂) (A.mode (k' + (m + a - j₁) - i) (B.mode (n' + N₃ - j₂ + i) v))) -
            (intSign 𝕜 k' * Parity.koszulSign 𝕜 p q) •
              (B.mode (n' + N₃ - j₂ + k' - i) (A.mode (m + a - j₁ + i) (C.mode (t' + j₁ + j₂) v)) -
                Parity.koszulSign 𝕜 (p + q) r •
                  C.mode (t' + j₁ + j₂) (B.mode (n' + N₃ - j₂ + k' - i) (A.mode (m + a - j₁ + i) v)))) := by
        intro j₂ hj₂
        have hj₂' : j₂ ≤ N₃ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₂)
        have ht_in : t' + j₁ + j₂ ∈ Tset := by simp only [Tset, Finset.mem_Icc]; omega
        dsimp only [Q, P]
        rw [finiteSum_eq_sum_range (N := I) (fun i hi => by
              rw [((hI _ ht_in i hi).1 j₂ hj₂').1, ((hI _ ht_in i hi).2 j₁ hj₁').1,
                map_zero, map_zero, smul_zero, sub_self, smul_zero]),
          finiteSum_eq_sum_range (N := I) (fun i hi => by
              rw [((hI _ ht_in i hi).1 j₂ hj₂').2, ((hI _ ht_in i hi).2 j₁ hj₁').2,
                map_zero, map_zero, smul_zero, sub_self, smul_zero]),
          map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [map_smul, map_sub, smul_sub, smul_comm (Parity.koszulSign 𝕜 (p + q) r)]
        abel
      rw [Finset.sum_congr rfl fun j₂ hj₂ => by rw [hQ_step j₂ hj₂]]
      have hswap :
          ∑ j₂ ∈ Finset.range (N₃ + 1), ((-1 : 𝕜) ^ j₂ * (Nat.choose N₃ j₂ : 𝕜)) •
            ∑ i ∈ Finset.range I, ((-1 : 𝕜) ^ i * genChoose (k' : 𝕜) i) •
              ((A.mode (k' + (m + a - j₁) - i) (B.mode (n' + N₃ - j₂ + i) (C.mode (t' + j₁ + j₂) v)) -
                Parity.koszulSign 𝕜 (p + q) r •
                  C.mode (t' + j₁ + j₂) (A.mode (k' + (m + a - j₁) - i) (B.mode (n' + N₃ - j₂ + i) v))) -
              (intSign 𝕜 k' * Parity.koszulSign 𝕜 p q) •
                (B.mode (n' + N₃ - j₂ + k' - i) (A.mode (m + a - j₁ + i) (C.mode (t' + j₁ + j₂) v)) -
                  Parity.koszulSign 𝕜 (p + q) r •
                    C.mode (t' + j₁ + j₂) (B.mode (n' + N₃ - j₂ + k' - i) (A.mode (m + a - j₁ + i) v)))) =
          ∑ i ∈ Finset.range I, ((-1 : 𝕜) ^ i * genChoose (k' : 𝕜) i) •
            ∑ j₂ ∈ Finset.range (N₃ + 1), ((-1 : 𝕜) ^ j₂ * (Nat.choose N₃ j₂ : 𝕜)) •
              ((A.mode (k' + (m + a - j₁) - i) (B.mode (n' + N₃ - j₂ + i) (C.mode (t' + j₁ + j₂) v)) -
                Parity.koszulSign 𝕜 (p + q) r •
                  C.mode (t' + j₁ + j₂) (A.mode (k' + (m + a - j₁) - i) (B.mode (n' + N₃ - j₂ + i) v))) -
              (intSign 𝕜 k' * Parity.koszulSign 𝕜 p q) •
                (B.mode (n' + N₃ - j₂ + k' - i) (A.mode (m + a - j₁ + i) (C.mode (t' + j₁ + j₂) v)) -
                  Parity.koszulSign 𝕜 (p + q) r •
                    C.mode (t' + j₁ + j₂) (B.mode (n' + N₃ - j₂ + k' - i) (A.mode (m + a - j₁ + i) v)))) := by
        simp only [Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j₂ _ => smul_comm _ _ _
      rw [hswap]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j₂ _ => ?_
      rw [smul_sub, smul_smul, smul_smul]; congr 2; ring
    -- Take the sum over `i` to the outside. Each of its terms is zero by locality, because
    -- `ABC - CAB = A(BC - CB) + (AC - CA)B` up to signs, and the same holds with `A` and `B` exchanged.
    rw [Finset.sum_congr rfl fun j₁ hj₁ => by rw [hexpand j₁ hj₁, Finset.smul_sum]]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hpull :
        ∑ j₁ ∈ Finset.range (a + 1), ((-1 : 𝕜) ^ j₁ * (Nat.choose a j₁ : 𝕜)) •
          (((-1 : 𝕜) ^ i * genChoose (k' : 𝕜) i) •
            ((∑ j₂ ∈ Finset.range (N₃ + 1), ((-1 : 𝕜) ^ j₂ * (Nat.choose N₃ j₂ : 𝕜)) •
              (A.mode (k' + (m + a - j₁) - i) (B.mode (n' + N₃ - j₂ + i) (C.mode (t' + j₁ + j₂) v)) -
                Parity.koszulSign 𝕜 (p + q) r •
                  C.mode (t' + j₁ + j₂) (A.mode (k' + (m + a - j₁) - i) (B.mode (n' + N₃ - j₂ + i) v)))) -
            (intSign 𝕜 k' * Parity.koszulSign 𝕜 p q) •
              (∑ j₂ ∈ Finset.range (N₃ + 1), ((-1 : 𝕜) ^ j₂ * (Nat.choose N₃ j₂ : 𝕜)) •
                (B.mode (n' + N₃ - j₂ + k' - i) (A.mode (m + a - j₁ + i) (C.mode (t' + j₁ + j₂) v)) -
                  Parity.koszulSign 𝕜 (p + q) r •
                    C.mode (t' + j₁ + j₂) (B.mode (n' + N₃ - j₂ + k' - i) (A.mode (m + a - j₁ + i) v)))))) =
        ((-1 : 𝕜) ^ i * genChoose (k' : 𝕜) i) •
          ((∑ j₁ ∈ Finset.range (a + 1), ((-1 : 𝕜) ^ j₁ * (Nat.choose a j₁ : 𝕜)) •
            ∑ j₂ ∈ Finset.range (N₃ + 1), ((-1 : 𝕜) ^ j₂ * (Nat.choose N₃ j₂ : 𝕜)) •
              (A.mode (k' + (m + a - j₁) - i) (B.mode (n' + N₃ - j₂ + i) (C.mode (t' + j₁ + j₂) v)) -
                Parity.koszulSign 𝕜 (p + q) r •
                  C.mode (t' + j₁ + j₂) (A.mode (k' + (m + a - j₁) - i) (B.mode (n' + N₃ - j₂ + i) v)))) -
          (intSign 𝕜 k' * Parity.koszulSign 𝕜 p q) •
            (∑ j₁ ∈ Finset.range (a + 1), ((-1 : 𝕜) ^ j₁ * (Nat.choose a j₁ : 𝕜)) •
              ∑ j₂ ∈ Finset.range (N₃ + 1), ((-1 : 𝕜) ^ j₂ * (Nat.choose N₃ j₂ : 𝕜)) •
                (B.mode (n' + N₃ - j₂ + k' - i) (A.mode (m + a - j₁ + i) (C.mode (t' + j₁ + j₂) v)) -
                  Parity.koszulSign 𝕜 (p + q) r •
                    C.mode (t' + j₁ + j₂) (B.mode (n' + N₃ - j₂ + k' - i) (A.mode (m + a - j₁ + i) v))))) := by
      rw [smul_sub, Finset.smul_sum, smul_comm ((-1 : 𝕜) ^ i * genChoose (k' : 𝕜) i),
        Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      simp only [smul_sub, smul_smul]
      congr 1 <;> congr 1 <;> ring
    rw [hpull]
    have hpiece1 :
        ∑ j₁ ∈ Finset.range (a + 1), ((-1 : 𝕜) ^ j₁ * (Nat.choose a j₁ : 𝕜)) •
          ∑ j₂ ∈ Finset.range (N₃ + 1), ((-1 : 𝕜) ^ j₂ * (Nat.choose N₃ j₂ : 𝕜)) •
            (A.mode (k' + (m + a - j₁) - i) (B.mode (n' + N₃ - j₂ + i) (C.mode (t' + j₁ + j₂) v)) -
              Parity.koszulSign 𝕜 (p + q) r •
                C.mode (t' + j₁ + j₂) (A.mode (k' + (m + a - j₁) - i) (B.mode (n' + N₃ - j₂ + i) v))) = 0 := by
      have hsp : ∀ (j₁ j₂ : ℕ),
          A.mode (k' + (m + a - j₁) - i) (B.mode (n' + N₃ - j₂ + i) (C.mode (t' + j₁ + j₂) v)) -
            Parity.koszulSign 𝕜 (p + q) r •
              C.mode (t' + j₁ + j₂) (A.mode (k' + (m + a - j₁) - i) (B.mode (n' + N₃ - j₂ + i) v)) =
          A.mode (k' + (m + a - j₁) - i)
            (B.mode (n' + N₃ - j₂ + i) (C.mode (t' + j₁ + j₂) v) -
              Parity.koszulSign 𝕜 q r • C.mode (t' + j₁ + j₂) (B.mode (n' + N₃ - j₂ + i) v)) +
          Parity.koszulSign 𝕜 q r •
            (A.mode (k' + (m + a - j₁) - i) (C.mode (t' + j₁ + j₂) (B.mode (n' + N₃ - j₂ + i) v)) -
              Parity.koszulSign 𝕜 p r • C.mode (t' + j₁ + j₂)
                (A.mode (k' + (m + a - j₁) - i) (B.mode (n' + N₃ - j₂ + i) v))) := by
        intro j₁ j₂
        rw [map_sub, map_smul, smul_sub, smul_smul, Parity.koszulSign_add_left,
          mul_comm (Parity.koszulSign 𝕜 q r)]
        abel
      have htot :
          ∑ j₁ ∈ Finset.range (a + 1), ((-1 : 𝕜) ^ j₁ * (Nat.choose a j₁ : 𝕜)) •
            ∑ j₂ ∈ Finset.range (N₃ + 1), ((-1 : 𝕜) ^ j₂ * (Nat.choose N₃ j₂ : 𝕜)) •
              (A.mode (k' + (m + a - j₁) - i) (B.mode (n' + N₃ - j₂ + i) (C.mode (t' + j₁ + j₂) v)) -
                Parity.koszulSign 𝕜 (p + q) r •
                  C.mode (t' + j₁ + j₂) (A.mode (k' + (m + a - j₁) - i) (B.mode (n' + N₃ - j₂ + i) v))) =
          (∑ j₁ ∈ Finset.range (a + 1), ((-1 : 𝕜) ^ j₁ * (Nat.choose a j₁ : 𝕜)) •
            A.mode (k' + (m + a - j₁) - i)
              (∑ j₂ ∈ Finset.range (N₃ + 1), ((-1 : 𝕜) ^ j₂ * (Nat.choose N₃ j₂ : 𝕜)) •
                (B.mode (n' + i + N₃ - j₂) (C.mode (t' + j₁ + j₂) v) -
                  Parity.koszulSign 𝕜 q r • C.mode (t' + j₁ + j₂) (B.mode (n' + i + N₃ - j₂) v)))) +
          Parity.koszulSign 𝕜 q r •
            (∑ j₂ ∈ Finset.range (N₃ + 1), ((-1 : 𝕜) ^ j₂ * (Nat.choose N₃ j₂ : 𝕜)) •
              ∑ j₁ ∈ Finset.range (a + 1), ((-1 : 𝕜) ^ j₁ * (Nat.choose a j₁ : 𝕜)) •
                (A.mode (k' + m - i + a - j₁) (C.mode (t' + j₂ + j₁) (B.mode (n' + N₃ - j₂ + i) v)) -
                  Parity.koszulSign 𝕜 p r • C.mode (t' + j₂ + j₁)
                    (A.mode (k' + m - i + a - j₁) (B.mode (n' + N₃ - j₂ + i) v)))) := by
        simp only [hsp, smul_add, Finset.sum_add_distrib, map_sum, map_smul]
        congr 1
        · refine Finset.sum_congr rfl fun j₁ _ => ?_
          congr 1; refine Finset.sum_congr rfl fun j₂ _ => ?_
          rw [show n' + (N₃ : ℤ) - (j₂ : ℤ) + (i : ℤ) = n' + (i : ℤ) + (N₃ : ℤ) - (j₂ : ℤ) by omega]
        · simp only [Finset.smul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j₂ _ => Finset.sum_congr rfl fun j₁ _ => ?_
          rw [smul_smul, smul_smul, smul_smul, smul_smul,
            show k' + (m + (a : ℤ) - (j₁ : ℤ)) - (i : ℤ) = k' + m - (i : ℤ) + (a : ℤ) - (j₁ : ℤ) by omega,
            show t' + (j₁ : ℤ) + (j₂ : ℤ) = t' + (j₂ : ℤ) + (j₁ : ℤ) by omega]
          congr 1; ring
      rw [htot]
      have hz1 : ∑ j₁ ∈ Finset.range (a + 1), ((-1 : 𝕜) ^ j₁ * (Nat.choose a j₁ : 𝕜)) •
          A.mode (k' + (m + a - j₁) - i)
            (∑ j₂ ∈ Finset.range (N₃ + 1), ((-1 : 𝕜) ^ j₂ * (Nat.choose N₃ j₂ : 𝕜)) •
              (B.mode (n' + i + N₃ - j₂) (C.mode (t' + j₁ + j₂) v) -
                Parity.koszulSign 𝕜 q r • C.mode (t' + j₁ + j₂) (B.mode (n' + i + N₃ - j₂) v))) = 0 :=
        Finset.sum_eq_zero fun j₁ _ => by rw [h₃ (n' + i) (t' + j₁) v, map_zero, smul_zero]
      have hz2 : ∑ j₂ ∈ Finset.range (N₃ + 1), ((-1 : 𝕜) ^ j₂ * (Nat.choose N₃ j₂ : 𝕜)) •
          ∑ j₁ ∈ Finset.range (a + 1), ((-1 : 𝕜) ^ j₁ * (Nat.choose a j₁ : 𝕜)) •
            (A.mode (k' + m - i + a - j₁) (C.mode (t' + j₂ + j₁) (B.mode (n' + N₃ - j₂ + i) v)) -
              Parity.koszulSign 𝕜 p r • C.mode (t' + j₂ + j₁)
                (A.mode (k' + m - i + a - j₁) (B.mode (n' + N₃ - j₂ + i) v))) = 0 :=
        Finset.sum_eq_zero fun j₂ _ => by
          rw [hAC_a (k' + m - i) (t' + j₂) (B.mode (n' + N₃ - j₂ + i) v), smul_zero]
      rw [hz1, hz2, smul_zero, add_zero]
    have hpiece2 :
        ∑ j₁ ∈ Finset.range (a + 1), ((-1 : 𝕜) ^ j₁ * (Nat.choose a j₁ : 𝕜)) •
          ∑ j₂ ∈ Finset.range (N₃ + 1), ((-1 : 𝕜) ^ j₂ * (Nat.choose N₃ j₂ : 𝕜)) •
            (B.mode (n' + N₃ - j₂ + k' - i) (A.mode (m + a - j₁ + i) (C.mode (t' + j₁ + j₂) v)) -
              Parity.koszulSign 𝕜 (p + q) r •
                C.mode (t' + j₁ + j₂) (B.mode (n' + N₃ - j₂ + k' - i) (A.mode (m + a - j₁ + i) v))) = 0 := by
      have hsp : ∀ (j₁ j₂ : ℕ),
          B.mode (n' + N₃ - j₂ + k' - i) (A.mode (m + a - j₁ + i) (C.mode (t' + j₁ + j₂) v)) -
            Parity.koszulSign 𝕜 (p + q) r •
              C.mode (t' + j₁ + j₂) (B.mode (n' + N₃ - j₂ + k' - i) (A.mode (m + a - j₁ + i) v)) =
          B.mode (n' + N₃ - j₂ + k' - i)
            (A.mode (m + a - j₁ + i) (C.mode (t' + j₁ + j₂) v) -
              Parity.koszulSign 𝕜 p r • C.mode (t' + j₁ + j₂) (A.mode (m + a - j₁ + i) v)) +
          Parity.koszulSign 𝕜 p r •
            (B.mode (n' + N₃ - j₂ + k' - i) (C.mode (t' + j₁ + j₂) (A.mode (m + a - j₁ + i) v)) -
              Parity.koszulSign 𝕜 q r • C.mode (t' + j₁ + j₂)
                (B.mode (n' + N₃ - j₂ + k' - i) (A.mode (m + a - j₁ + i) v))) := by
        intro j₁ j₂
        rw [map_sub, map_smul, smul_sub, smul_smul, Parity.koszulSign_add_left]
        abel
      have htot :
          ∑ j₁ ∈ Finset.range (a + 1), ((-1 : 𝕜) ^ j₁ * (Nat.choose a j₁ : 𝕜)) •
            ∑ j₂ ∈ Finset.range (N₃ + 1), ((-1 : 𝕜) ^ j₂ * (Nat.choose N₃ j₂ : 𝕜)) •
              (B.mode (n' + N₃ - j₂ + k' - i) (A.mode (m + a - j₁ + i) (C.mode (t' + j₁ + j₂) v)) -
                Parity.koszulSign 𝕜 (p + q) r •
                  C.mode (t' + j₁ + j₂) (B.mode (n' + N₃ - j₂ + k' - i) (A.mode (m + a - j₁ + i) v))) =
          (∑ j₂ ∈ Finset.range (N₃ + 1), ((-1 : 𝕜) ^ j₂ * (Nat.choose N₃ j₂ : 𝕜)) •
            B.mode (n' + N₃ - j₂ + k' - i)
              (∑ j₁ ∈ Finset.range (a + 1), ((-1 : 𝕜) ^ j₁ * (Nat.choose a j₁ : 𝕜)) •
                (A.mode (m + i + a - j₁) (C.mode (t' + j₂ + j₁) v) -
                  Parity.koszulSign 𝕜 p r • C.mode (t' + j₂ + j₁) (A.mode (m + i + a - j₁) v)))) +
          Parity.koszulSign 𝕜 p r •
            (∑ j₁ ∈ Finset.range (a + 1), ((-1 : 𝕜) ^ j₁ * (Nat.choose a j₁ : 𝕜)) •
              ∑ j₂ ∈ Finset.range (N₃ + 1), ((-1 : 𝕜) ^ j₂ * (Nat.choose N₃ j₂ : 𝕜)) •
                (B.mode (n' + k' - i + N₃ - j₂) (C.mode (t' + j₁ + j₂) (A.mode (m + a - j₁ + i) v)) -
                  Parity.koszulSign 𝕜 q r • C.mode (t' + j₁ + j₂)
                    (B.mode (n' + k' - i + N₃ - j₂) (A.mode (m + a - j₁ + i) v)))) := by
        simp only [hsp, smul_add, Finset.sum_add_distrib, map_sum, map_smul]
        congr 1
        · simp only [Finset.smul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j₂ _ => Finset.sum_congr rfl fun j₁ _ => ?_
          rw [smul_smul, smul_smul,
            show m + (a : ℤ) - (j₁ : ℤ) + (i : ℤ) = m + (i : ℤ) + (a : ℤ) - (j₁ : ℤ) by omega,
            show t' + (j₁ : ℤ) + (j₂ : ℤ) = t' + (j₂ : ℤ) + (j₁ : ℤ) by omega]
          congr 1; ring
        · simp only [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
          rw [smul_smul, smul_smul, smul_smul, smul_smul,
            show n' + (N₃ : ℤ) - (j₂ : ℤ) + k' - (i : ℤ) = n' + k' - (i : ℤ) + (N₃ : ℤ) - (j₂ : ℤ) by omega]
          congr 1; ring
      rw [htot]
      have hz1 : ∑ j₂ ∈ Finset.range (N₃ + 1), ((-1 : 𝕜) ^ j₂ * (Nat.choose N₃ j₂ : 𝕜)) •
          B.mode (n' + N₃ - j₂ + k' - i)
            (∑ j₁ ∈ Finset.range (a + 1), ((-1 : 𝕜) ^ j₁ * (Nat.choose a j₁ : 𝕜)) •
              (A.mode (m + i + a - j₁) (C.mode (t' + j₂ + j₁) v) -
                Parity.koszulSign 𝕜 p r • C.mode (t' + j₂ + j₁) (A.mode (m + i + a - j₁) v))) = 0 :=
        Finset.sum_eq_zero fun j₂ _ => by rw [hAC_a (m + i) (t' + j₂) v, map_zero, smul_zero]
      have hz2 : ∑ j₁ ∈ Finset.range (a + 1), ((-1 : 𝕜) ^ j₁ * (Nat.choose a j₁ : 𝕜)) •
          ∑ j₂ ∈ Finset.range (N₃ + 1), ((-1 : 𝕜) ^ j₂ * (Nat.choose N₃ j₂ : 𝕜)) •
            (B.mode (n' + k' - i + N₃ - j₂) (C.mode (t' + j₁ + j₂) (A.mode (m + a - j₁ + i) v)) -
              Parity.koszulSign 𝕜 q r • C.mode (t' + j₁ + j₂)
                (B.mode (n' + k' - i + N₃ - j₂) (A.mode (m + a - j₁ + i) v))) = 0 :=
        Finset.sum_eq_zero fun j₁ _ => by
          rw [h₃ (n' + k' - i) (t' + j₁) (A.mode (m + a - j₁ + i) v), smul_zero]
      rw [hz1, hz2, smul_zero, add_zero]
    rw [hpiece1, hpiece2, smul_zero, sub_self, smul_zero]
  -- Expand `Δ₃^(R + N₂ + N₃) = (Δ₁ + Δ₂)^(R + N₂) * Δ₃^N₃` with the binomial theorem. Every term, applied to `Q k`, is
  -- zero by `hQ_large` or by `hQ_small`.
  have hfinal : ((Δ₃ ^ (R + N₂ + N₃)) (Q k)) 0 n t = 0 := by
    have hexp : Δ₃ ^ (R + N₂ + N₃) =
        ∑ s ∈ Finset.range (R + N₂ + 1),
          ((Nat.choose (R + N₂) s : 𝕜) • (Δ₂ ^ (R + N₂ - s) * Δ₃ ^ N₃)) * Δ₁ ^ s := by
      have hcomm13 : Commute Δ₁ Δ₃ := by
        rw [hΔ_add]; exact (Commute.refl Δ₁).add_right hΔ_comm12
      rw [pow_add]
      conv_lhs => arg 1; rw [hΔ_add]
      rw [hΔ_comm12.add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hcomm_s : Commute (Δ₁ ^ s) (Δ₂ ^ (R + N₂ - s) * Δ₃ ^ N₃) :=
        ((hΔ_comm12.pow_right (R + N₂ - s)).mul_right (hcomm13.pow_right N₃)).pow_left s
      have hcast : ((Nat.choose (R + N₂) s : ℕ) : Module.End 𝕜 (ℤ → ℤ → ℤ → V)) =
          (Nat.choose (R + N₂) s : 𝕜) • (1 : Module.End 𝕜 (ℤ → ℤ → ℤ → V)) := by
        rw [← map_natCast (algebraMap 𝕜 _), Algebra.algebraMap_eq_smul_one]
      calc Δ₁ ^ s * Δ₂ ^ (R + N₂ - s) * (Nat.choose (R + N₂) s : Module.End 𝕜 _) * Δ₃ ^ N₃
          = (Nat.choose (R + N₂) s : 𝕜) • (Δ₁ ^ s * (Δ₂ ^ (R + N₂ - s) * Δ₃ ^ N₃)) := by
            rw [hcast]; simp only [mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc]
        _ = (Nat.choose (R + N₂) s : 𝕜) • ((Δ₂ ^ (R + N₂ - s) * Δ₃ ^ N₃) * Δ₁ ^ s) := by
            rw [hcomm_s.eq]
        _ = ((Nat.choose (R + N₂) s : 𝕜) • (Δ₂ ^ (R + N₂ - s) * Δ₃ ^ N₃)) * Δ₁ ^ s := by
            rw [smul_mul_assoc]
    have hzero : (Δ₃ ^ (R + N₂ + N₃)) (Q k) = 0 := by
      rw [hexp, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun s hs => ?_
      have hs' : s ≤ R + N₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      rw [mul_apply_eq_comp, hΔ₁_Q s k, LinearMap.smul_apply, map_smul]
      by_cases hR : R ≤ s
      · rw [hQ_large (k + s) (by omega), map_zero, smul_zero, smul_zero]
      · rw [hQ_small (R + N₂ - s) (k + s) (by omega), smul_zero, smul_zero]
    rw [hzero]; rfl
  rw [hΔ₃_pow] at hfinal
  rw [← hfinal]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [Q]
  rw [hP0, hP0]

omit [Algebra ℚ 𝕜] in
/-- Goddard's uniqueness theorem. Let `A` be a field on `V`, and let `v₀` be a vector (`vac`) with `A₍ₙ₎v₀ = 0` for all
integers `n`. Suppose that `A` is local to every field `gen i` of a family, for given parities of `A` and of these
fields, and that the words in the modes of the family, applied to `v₀`, span `V`. All modes are allowed in the
words, not only those with negative index. Then `A = 0`. The base ring can be any commutative ring. -/
theorem goddard_uniqueness {I : Type*} (vac : V) (pA : Parity) (A : VField 𝕜 V)
    (pG : I → Parity) (gen : I → VField 𝕜 V)
    (hvac : ∀ n : ℤ, A.mode n vac = 0)
    (hloc : ∀ i : I, MutuallyLocal pA (pG i) A (gen i))
    (hspan : Submodule.span 𝕜 { v : V | ∃ (l : List (I × ℤ)),
      v = l.foldr (fun im w => (gen im.1).mode im.2 w) vac } = ⊤) :
    A = 0 := by
  -- Let `g : ℤ → V` satisfy `∑ⱼ (-1)ʲ C(N,j) g(m+j) = 0` for all `m`. If `g(m) = 0` for all large `m`, then `g = 0`.
  have hdiff_vanish : ∀ (N : ℕ) (g : ℤ → V),
      (∃ M : ℤ, ∀ m : ℤ, M ≤ m → g m = 0) →
      (∀ m : ℤ, ∑ j ∈ Finset.range (N + 1), ((-1 : 𝕜) ^ j * (Nat.choose N j : 𝕜)) • g (m + j) = 0) →
      ∀ m : ℤ, g m = 0 := by
    intro N
    induction N with
    | zero =>
      intro g _ hg m
      simpa using hg m
    | succ N ih =>
      intro g ⟨M, hM⟩ hg
      let dg : ℤ → V := fun m => g m - g (m + 1)
      have hdg_trunc : ∃ M' : ℤ, ∀ m : ℤ, M' ≤ m → dg m = 0 :=
        ⟨M, fun m hm => by dsimp only [dg]; rw [hM m hm, hM (m + 1) (by omega), sub_self]⟩
      have hdg_sum : ∀ m : ℤ,
          ∑ j ∈ Finset.range (N + 1), ((-1 : 𝕜) ^ j * (Nat.choose N j : 𝕜)) • dg (m + j) = 0 := by
        intro m
        have hrel :
            ∑ j ∈ Finset.range (N + 1), ((-1 : 𝕜) ^ j * (Nat.choose N j : 𝕜)) • dg (m + j) =
            ∑ j ∈ Finset.range (N + 2), ((-1 : 𝕜) ^ j * (Nat.choose (N + 1) j : 𝕜)) • g (m + j) := by
          dsimp only [dg]
          simp only [smul_sub, Finset.sum_sub_distrib]
          symm
          rw [Finset.sum_range_succ', add_comm]
          simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_smul,
            Nat.cast_zero, add_zero]
          have hA : ∑ j ∈ Finset.range (N + 1), ((-1 : 𝕜) ^ j * (Nat.choose N j : 𝕜)) • g (m + j) =
              g m + ∑ j ∈ Finset.range (N + 1),
                ((-1 : 𝕜) ^ (j + 1) * (Nat.choose N (j + 1) : 𝕜)) • g (m + (j + 1 : ℕ)) := by
            rw [Finset.sum_range_succ', add_comm]
            have htop : ((-1 : 𝕜) ^ (N + 1) * (Nat.choose N (N + 1) : 𝕜)) • g (m + (N + 1 : ℕ)) = 0 := by
              rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self N), Nat.cast_zero, mul_zero, zero_smul]
            rw [Finset.sum_range_succ, htop, add_zero]
            simp
          have hB : -(∑ j ∈ Finset.range (N + 1), ((-1 : 𝕜) ^ j * (Nat.choose N j : 𝕜)) • g (m + j + 1)) =
              ∑ j ∈ Finset.range (N + 1),
                ((-1 : 𝕜) ^ (j + 1) * (Nat.choose N j : 𝕜)) • g (m + (j + 1 : ℕ)) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← neg_smul, pow_succ]
            congr 1
            · ring
            · congr 1; omega
          rw [sub_eq_add_neg, hA, hB, add_assoc, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Nat.choose_succ_succ', Nat.cast_add, ← add_smul]
          congr 1; ring
        rw [hrel, hg m]
      have hdg0 : ∀ m : ℤ, dg m = 0 := ih dg hdg_trunc hdg_sum
      -- So `g m = g (m + 1)` for all `m`, and `g m = 0` for `m ≥ M`.
      have hconst : ∀ (k : ℕ) (m : ℤ), g m = g (m + k) := by
        intro k
        induction k with
        | zero => intro m; simp
        | succ k ihk =>
          intro m
          rw [ihk m]
          have hstep : g (m + k) - g (m + k + 1) = 0 := hdg0 (m + k)
          rw [sub_eq_zero.mp hstep]
          congr 1; omega
      intro m
      let k : ℕ := Int.toNat (max (M - m) 0)
      rw [hconst k m]
      exact hM (m + k) (by omega)
  -- The vectors `v` with `A₍ₙ₎v = 0` for all `n` form a submodule `K`. It contains all words in the modes of the fields
  -- `gen i`, applied to `vac`.
  let K : Submodule 𝕜 V :=
    { carrier := { v : V | ∀ n : ℤ, A.mode n v = 0 }
      add_mem' := fun ha hb n => by rw [map_add, ha n, hb n, add_zero]
      zero_mem' := fun n => map_zero _
      smul_mem' := fun c _ ha n => by rw [map_smul, ha n, smul_zero] }
  have hwords : ∀ (l : List (I × ℤ)), l.foldr (fun im w => (gen im.1).mode im.2 w) vac ∈ K := by
    intro l
    induction l with
    | nil => exact hvac
    | cons im l ih =>
      rcases im with ⟨i, m₀⟩
      set w := l.foldr (fun p u => (gen p.1).mode p.2 u) vac
      obtain ⟨N, hN⟩ := hloc i
      obtain ⟨M, hM⟩ := (gen i).trunc w
      intro n₀
      -- Apply `hdiff_vanish` to `g(m) = A₍ₛ₋ₘ₎B₍ₘ₎w`, where `B = gen i` and `s = n₀ + m₀`.
      let s : ℤ := n₀ + m₀
      let g : ℤ → V := fun m => A.mode (s - m) ((gen i).mode m w)
      have hg0 : ∀ m : ℤ, g m = 0 := hdiff_vanish N g
        ⟨(M : ℤ), fun m hm => by dsimp only [g]; rw [hM m hm, map_zero]⟩
        (fun m => by
          have hloc_spec := hN (s - m - N) m w
          have hidx : ∀ j : ℕ, s - m - (N : ℤ) + (N : ℤ) - (j : ℤ) = s - (m + (j : ℤ)) := by
            intro j; omega
          have hloc' : ∑ j ∈ Finset.range (N + 1), ((-1 : 𝕜) ^ j * (Nat.choose N j : 𝕜)) •
              A.mode (s - (m + j)) ((gen i).mode (m + j) w) = 0 := by
            rw [← hloc_spec]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hidx j, ih (s - (m + j)), map_zero, smul_zero, sub_zero]
          exact hloc')
      have := hg0 m₀
      simpa [g, s] using this
  have hKtop : K = ⊤ := by
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    rintro v ⟨l, rfl⟩
    exact hwords l
  ext n v
  have hv : v ∈ K := by rw [hKtop]; trivial
  exact hv n

end VField

end Reconstruction

end VertexAlgebraTools
