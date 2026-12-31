module

public import RectangularW.Super.MatrixWords
public import RectangularW.WordSpans
public import VertexAlgebraTools.Algebra.ConstantMatrices
public import VertexAlgebraTools.Algebra.IndexSigns

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The closure theorem for matrix-valued fields with even and odd indices

Let `p` be the parities of the elements of a set `I` with at least two elements. Let `u₀, u₁, u₂, …` be matrices of
vectors of a vertex superalgebra, with rows and columns in `I`. The entry `(a, b)` of `uₛ` has the parity `|a| + |b|`,
and its weight is `s + 1` by definition; no grading of the vertex superalgebra is assumed. This file is the counterpart
of `RectangularW.Closure` for all parities. As there,
a word is a vector `(∂ʳ¹x₁)₍₋₁₎(∂ʳ²x₂)₍₋₁₎⋯|0⟩` in matrix entries `xᵢ` of these fields, and a structure
`SpinTwoData p t h u` describes only a part of the operator products. With the sign
`σ(a,b,c) = (-1)^{|a||b| + |b||c| + |c||a|}` (`triSign`) it says:

* `u₀^{ab}₍₀₎uₛ^{cd} = σ(a,b,c) (δ_{cb} uₛ^{ad} - δ_{ad} uₛ^{cb})`, and the positive modes of `u₀` map the entries of
  `uₛ` to combinations of matrix entries of the fields and of the vacuum, of at most the expected weight;
* for `a ≠ b` the operator `u₁^{ab}₍₀₎` maps `uₛ^{cd}` to
  `σ(a,b,c) (δ_{cb} uₛ₊₁^{ad} - δ_{ad} uₛ₊₁^{cb} - t δ_{cb} ∂uₛ^{ad} + h u₀^{cb}uₛ^{ad}) - h σ(b,c,d) u₀^{ad}uₛ^{cb}`,
  up to words that contain a derivative of `u₀`.

**Theorem** (`SpinTwoData.wtBound_of_isUnit`). If `t` is a unit, then all products `uₛ^{ab}₍ₙ₎uᵣ^{cd}`, `n ≥ 0`, are
combinations of words of at most the expected weight. So the words span a vertex subalgebra. It is enough that `t` can
be divided out: if `t z` is a combination of ordered words of bounded weight in which no odd letter is repeated, then so
is `z` (`SpinTwoData.wtBound`).

*Proof.* Induction on the total weight of the two fields. Let the theorem hold for all pairs of fields of total weight
at most `Δ`. A vector `x` has *known products* (`knownProducts`) if the products `x₍ₙ₎y`, `n ∈ ℤ`, with all matrix
entries `y` of the fields and with the vacuum are combinations of words of at most the expected weight, whenever the
expected weight is at most `Δ`. The weight of `y` is not bounded. We show by induction on `s` that all entries of `uₛ`
have known products (`SpinTwoData.known`). For two fields of total weight `Δ + 1` and `n ≥ 0` the expected weight is at
most `Δ`, so this contains the theorem for the total weight `Δ + 1`.

1. The entries of `u₀` have known products. If `x` has known products, then so have `∂x` and the normally ordered
   products of `u₀` and its derivatives with `x`, because the modes `u₀₍ⱼ₎`, `j ≥ 0`, map matrix entries to combinations
   of matrix entries and of the vacuum.
2. For `a ≠ b` the operator `D^{ab} = u₁^{ab}₍₀₎` is a derivation of all products, up to signs, and it maps words of
   weight less than `Δ` to words (`SpinTwoData.two_act`).
3. If the products of `x` and of all vectors `u₀₍ⱼ₎x`, `j ≥ 0`, are known, then so are those of `D^{ab}x`
   (`SpinTwoData.two_known`). For `(D^{ab}x)₍ₙ₎y` is the difference of `D^{ab}(x₍ₙ₎y)`, which is known by 2, and of
   `x₍ₙ₎(D^{ab}y)`, up to a sign. Here `D^{ab}y` consists of matrix entries of larger weight, of `∂y`, and of products
   of `u₀` and its derivatives with matrix entries. The products of `x` with the latter are known by the commutator
   formula and by skew-symmetry.
4. Let all entries of `u₀, …, uₛ` have known products. By 3 the products of `D^{ab}uₛ^{cd}` are known, and by 1 this
   holds for all its terms except for the leading one, `δ_{cb} uₛ₊₁^{ad} - δ_{ad} uₛ₊₁^{cb}`. So it holds for the
   leading term as well. For `c = d = b` this is the entry `uₛ₊₁^{ab}` off the diagonal, and for `c = b`, `d = a` it is
   the difference `uₛ₊₁^{aa} - uₛ₊₁^{bb}`.
5. The zero modes of `u₀` map the entries of `uₛ₊₁` off the diagonal to multiples of such leading terms. So by 3 the
   products of `D^{ab}uₛ₊₁^{ba}` and of `D^{ba}uₛ₊₁^{ab}` are known. Multiply them by `(-1)^{|b|}` and `(-1)^{|a|}`. In
   the sum the terms with `uₛ₊₂` and with `u₀uₛ₊₁` cancel, and it is equal to `-t ∂(uₛ₊₁^{aa} + uₛ₊₁^{bb})` up to words
   with a derivative of `u₀` (`SpinTwoData.two_add_mem`). By the assumption on `t`, and because of
   `(∂x)₍ₙ₊₁₎ = -(n + 1) x₍ₙ₎`, the products `x₍ₙ₎y` of `x = uₛ₊₁^{aa} + uₛ₊₁^{bb}` are known for `n ≠ -1`, and for
   `n < 0` they are words. Together with the differences in 4 this gives the diagonal entries.

For even indices this proof differs from the one in `RectangularW.Closure`. There one uses that
`D^{ab}(uₛ^{bb} - uₛ^{aa})` is equal to `2uₛ₊₁^{ab}` up to known terms. In general the factor is
`(-1)^{|a|} + (-1)^{|b|}`, and this is zero if `a` and `b` have different parities. The present proof does not
distinguish the parities, and it applies also to one even and one odd index. It uses products with fields of arbitrary
weight. For this reason the positive modes of `u₀` have to map matrix entries to combinations of matrix entries and of
the vacuum, while in `RectangularW.Closure` their values can be combinations of arbitrary words.

For matrices of size one there are no entries off the diagonal, and the theorem does not hold.
-/

@[expose] public section

noncomputable section

namespace RectangularW.Super

open VertexAlgebraTools VertexSuperAlgebra

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V] {I : Type*}

/-! ### Matrix entries and vectors with known products -/

variable (R) in
/-- The combinations of the matrix entries of weight at most `k` of the fields, and of the vacuum if `k ≥ 0`. -/
def entrySpan (u : ℕ → I → I → V) (k : ℤ) : Submodule R V :=
  Submodule.span R ({x | ∃ (r : ℕ) (c d : I), (r : ℤ) + 1 ≤ k ∧ x = u r c d} ∪ {x | 0 ≤ k ∧ x = vac (𝕜 := R)})

variable (R) in
/-- **The vectors of weight `m` with known products**: the vectors `x` for which all products `x₍ₙ₎y`, `n ∈ ℤ`, with the
matrix entries `y` of the fields and with the vacuum are combinations of words of at most the expected weight, as far as
this weight is at most `Δ`. The weight of `y` is not bounded. -/
def knownProducts (u : ℕ → I → I → V) (Δ : ℕ) (m : ℤ) : Submodule R V where
  carrier := {x | ∀ k n w : ℤ, m + k - n - 1 ≤ w → w ≤ Δ → ∀ y ∈ entrySpan R u k,
    prod (𝕜 := R) n x y ∈ matSpan R u w Δ}
  add_mem' hx hy k n w hm hw z hz := by
    rw [map_add, LinearMap.add_apply]; exact add_mem (hx k n w hm hw z hz) (hy k n w hm hw z hz)
  zero_mem' k n w _ _ z _ := by rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
  smul_mem' c x hx k n w hm hw z hz := by
    rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c (hx k n w hm hw z hz)

section Known

variable {u : ℕ → I → I → V} {Δ : ℕ}

/-- The matrix entries of `uᵣ` have the weight `r + 1`. -/
theorem mem_entrySpan {r : ℕ} {k : ℤ} (hr : (r : ℤ) + 1 ≤ k) (c d : I) : u r c d ∈ entrySpan R u k :=
  Submodule.subset_span (Or.inl ⟨r, c, d, hr, rfl⟩)

/-- The vacuum has the weight zero. -/
theorem vac_mem_entrySpan {k : ℤ} (hk : 0 ≤ k) : vac (𝕜 := R) ∈ entrySpan R u k :=
  Submodule.subset_span (Or.inr ⟨hk, rfl⟩)

private theorem entrySpan_le {k : ℤ} {M : Submodule R V} (h : ∀ r : ℕ, (r : ℤ) + 1 ≤ k → ∀ c d, u r c d ∈ M)
    (h' : 0 ≤ k → vac (𝕜 := R) ∈ M) : entrySpan R u k ≤ M := by
  refine Submodule.span_le.mpr ?_
  rintro _ (⟨r, c, d, hr, rfl⟩ | ⟨hk, rfl⟩)
  · exact h r hr c d
  · exact h' hk

/-- For the words of weight at most `Δ` the bound `Δ` for the sum of the weights of the generators is no condition. -/
private theorem entrySpan_le_matSpan {k w : ℤ} (h : k ≤ w) (hw : w ≤ Δ) : entrySpan R u k ≤ matSpan R u w Δ :=
  entrySpan_le (fun _ hr c d => SpinTwoData.gen_mem c d (by omega) (by omega)) fun hk => vac_mem_wtSpan (by omega)

/-- A creation operator on words, as long as the weight is at most `Δ`. -/
private theorem create_mem {s d : ℕ} {w w' n : ℤ} (a b : I) (hn : n < 0) (h : s + w - n ≤ w') (hw : w' ≤ Δ) {x : V}
    (hx : x ∈ matSpan R u w d) : prod (𝕜 := R) n (u s a b) x ∈ matSpan R u w' Δ :=
  wtSpan_le_weight hw (wtSpan_mono (by omega) le_rfl (SpinTwoData.create a b hn hx))

private theorem known_mono {m m' : ℤ} (hm : m ≤ m') {x : V} (hx : x ∈ knownProducts R u Δ m) :
    x ∈ knownProducts R u Δ m' := fun k n w hm' hw y hy => hx k n w (by omega) hw y hy

/-- The vacuum has known products. -/
private theorem vac_known : vac (𝕜 := R) ∈ knownProducts R u Δ 0 := fun k n w hm hw y hy => by
  by_cases hn : n = -1
  · rw [hn, vac_neg_one]; exact entrySpan_le_matSpan (by omega) hw hy
  · rw [vac_prod_ne _ _ hn]; exact zero_mem _

/-- The derivatives of a vector with known products have known products. -/
private theorem iter_T_known {m : ℤ} {x : V} (hx : x ∈ knownProducts R u Δ m) (r : ℕ) :
    ((T (𝕜 := R))^[r]) x ∈ knownProducts R u Δ (m + r) := by
  induction r with
  | zero => simpa using hx
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    intro k n w hm hw y hy
    rw [prod_T_left]
    exact Submodule.smul_mem _ _ (ih k (n - 1) w (by push_cast at hm; omega) hw y hy)

/-- If the entries of the fields `uᵣ` with `r < s` have known products, then so have their combinations. -/
private theorem entrySpan_le_known {s : ℕ} (hs : ∀ r < s, ∀ a b, u r a b ∈ knownProducts R u Δ ((r : ℤ) + 1)) {k : ℤ}
    (hk : k ≤ s) : entrySpan R u k ≤ knownProducts R u Δ k :=
  entrySpan_le (fun r hr c d => known_mono hr (hs r (by omega) c d)) fun h => known_mono h vac_known

end Known

/-! ### The theorem -/

variable [DecidableEq I]

/-- **The operator products of the fields of weight one and two with all fields**, for the parities `p` of the matrix
indices. The fields `uₛ`, `s = 0, 1, 2, …`, are matrices of vectors of weight `s + 1`, and `σ(a,b,c)` is the sign
`triSign R p a b c`.

* `u₀` consists of currents of `𝔤𝔩(I)`: their zero modes act by the adjoint action on all `uₛ`, and the positive modes
  map the matrix entries of the fields to combinations of matrix entries of smaller weight and of the vacuum.
* The operator `u₁^{ab}₍₀₎`, `a ≠ b`, maps `uₛ` to `uₛ₊₁`, up to `t ∂uₛ`, products `h u₀uₛ` without derivatives, and
  words with derivatives of `u₀`. -/
structure SpinTwoData (p : I → Parity) (t h : R) (u : ℕ → I → I → V) : Prop where
  /-- The entry `(a, b)` of every field has the parity `|a| + |b|`. -/
  homog : ∀ (s : ℕ) (a b : I), proj (𝕜 := R) (p a + p b) (u s a b) = u s a b
  /-- The zero modes of `u₀`. -/
  one_zero : ∀ (s : ℕ) (a b c d : I),
    prod (𝕜 := R) 0 (u 0 a b) (u s c d) = triSign R p a b c • (dl R c b • u s a d - dl R a d • u s c b)
  /-- The positive modes of `u₀`. -/
  one_pos : ∀ (n s : ℕ) (a b c d : I),
    prod (𝕜 := R) ((n + 1 : ℕ) : ℤ) (u 0 a b) (u s c d) ∈ entrySpan R u ((s : ℤ) - n)
  /-- The zero modes of the entries of `u₁` off the diagonal. -/
  two_zero : ∀ (a b : I), a ≠ b → ∀ (s : ℕ) (c d : I),
    prod (𝕜 := R) 0 (u 1 a b) (u s c d) -
      (triSign R p a b c • (dl R c b • u (s + 1) a d - dl R a d • u (s + 1) c b -
          (t * dl R c b) • T (𝕜 := R) (u s a d) + h • prod (𝕜 := R) (-1) (u 0 c b) (u s a d)) -
        (h * triSign R p b c d) • prod (𝕜 := R) (-1) (u 0 a d) (u s c b)) ∈ lowSpan R u s

namespace SpinTwoData

variable {p : I → Parity} {t h : R} {u : ℕ → I → I → V} {Δ : ℕ}

variable (H : SpinTwoData p t h u)
include H

/-- The matrix entries are even or odd. -/
private theorem isHomogeneous (s : ℕ) (a b : I) : IsHomogeneous R (u s a b) := ⟨_, H.homog s a b⟩

/-! ### The modes of `u₀` -/

/-- The modes `u₀₍ₙ₎`, `n ≥ 0`, map combinations of matrix entries and of the vacuum to such combinations, and lower the
weight by `n`. -/
theorem one_mem (n : ℕ) (a b : I) {k : ℤ} {y : V} (hy : y ∈ entrySpan R u k) :
    prod (𝕜 := R) (n : ℤ) (u 0 a b) y ∈ entrySpan R u (k - n) := by
  refine (entrySpan_le (M := (entrySpan R u (k - n)).comap (prod (𝕜 := R) (n : ℤ) (u 0 a b)))
    (fun r hr c d => ?_) fun _ => ?_) hy
  · rw [Submodule.mem_comap]
    rcases n with _ | n
    · rw [Nat.cast_zero, H.one_zero]
      exact Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ _ (mem_entrySpan (by omega) _ _))
        (Submodule.smul_mem _ _ (mem_entrySpan (by omega) _ _)))
    · exact entrySpan_le (fun _ hq => mem_entrySpan (by push_cast; omega))
        (fun hk => vac_mem_entrySpan (by push_cast; omega)) (H.one_pos n r a b c d)
  · rw [Submodule.mem_comap, prod_vac_nonneg _ _ (Int.natCast_nonneg n)]; exact zero_mem _

/-- The entries of `u₀` have known products. -/
private theorem zero_known (a b : I) : u 0 a b ∈ knownProducts R u Δ 1 := fun k n w hm hw y hy => by
  rcases lt_or_ge n 0 with h0 | h0
  · exact create_mem a b h0 (by push_cast; omega) hw (entrySpan_le_matSpan (Δ := Δ) le_rfl (by omega) hy)
  · lift n to ℕ using h0
    exact entrySpan_le_matSpan (by omega) hw (H.one_mem n a b hy)

/-- The product of a derivative of `u₀` with a vector with known products has known products. -/
private theorem left_known {m : ℤ} {x : V} (hx : IsHomogeneous R x) (hx' : x ∈ knownProducts R u Δ m) {i : ℤ}
    (hi : i < 0) (a b : I) : prod (𝕜 := R) i (u 0 a b) x ∈ knownProducts R u Δ (m - i) := fun k n w hm hw y hy => by
  obtain ⟨κ, -, hκ⟩ := (H.isHomogeneous 0 a b).exists_iterate_sign hx
  rw [hκ]
  refine finiteSum_mem _ fun j => Submodule.smul_mem _ _ (sub_mem ?_ (Submodule.smul_mem _ _ ?_))
  · exact create_mem a b (by omega) (by push_cast; omega) hw (hx' k (n + j) _ le_rfl (by omega) y hy)
  · exact hx' (k - j) _ w (by omega) hw _ (H.one_mem j a b hy)

/-- The words with a derivative of `u₀` have known products. -/
private theorem low_known {s : ℕ} (hs : ∀ r < s, ∀ a b, u r a b ∈ knownProducts R u Δ ((r : ℤ) + 1)) :
    lowSpan R u s ≤ knownProducts R u Δ ((s : ℤ) + 2) := by
  refine Submodule.span_le.mpr ?_
  rintro _ (⟨k, r, a, b, c, d, hk, rfl⟩ | ⟨a, b, rfl⟩)
  · exact known_mono (by push_cast; omega) (H.left_known (H.isHomogeneous r c d) (hs r (by omega) c d) (by omega) a b)
  · exact known_mono (by push_cast; omega) (H.left_known isHomogeneous_vac vac_known (by omega) a b)

/-- **Skew-symmetry**: if the vectors `u₀₍ⱼ₎x`, `j ≥ 0`, have known products, then so have the vectors `x₍ⱼ₎u₀`. -/
private theorem skew_known {m : ℤ} {x : V} (hx : IsHomogeneous R x)
    (h₀ : ∀ (j : ℕ) (a b : I), prod (𝕜 := R) (j : ℤ) (u 0 a b) x ∈ knownProducts R u Δ (m - j)) (j : ℕ) (a b : I) :
    prod (𝕜 := R) (j : ℤ) x (u 0 a b) ∈ knownProducts R u Δ (m - j) := by
  obtain ⟨κ, -, hκ⟩ := hx.exists_skew_sign (H.isHomogeneous 0 a b)
  rw [hκ]
  refine Submodule.smul_mem _ _ (finiteSum_mem _ fun i => Submodule.smul_mem _ _ ?_)
  have h1 := h₀ (j + i) a b
  rw [Nat.cast_add] at h1
  exact known_mono (by omega) (iter_T_known h1 i)

/-- The products with `x` on the left and a product of a derivative of `u₀` with a matrix entry `y` on the right, if the
products of `x` and of the vectors `u₀₍ⱼ₎x`, `j ≥ 0`, are known. -/
private theorem right_mem {m : ℤ} {x : V} (hx : IsHomogeneous R x) (hx' : x ∈ knownProducts R u Δ m)
    (h₀ : ∀ (j : ℕ) (a b : I), prod (𝕜 := R) (j : ℤ) (u 0 a b) x ∈ knownProducts R u Δ (m - j)) {i : ℤ} (hi : i < 0)
    (a b : I) {k n w : ℤ} (hm : m + (k - i) - n - 1 ≤ w) (hw : w ≤ Δ) {y : V} (hy : y ∈ entrySpan R u k) :
    prod (𝕜 := R) n x (prod (𝕜 := R) i (u 0 a b) y) ∈ matSpan R u w Δ := by
  obtain ⟨κ, -, hκ⟩ := hx.exists_comm_sign (H.isHomogeneous 0 a b)
  rw [hκ]
  refine add_mem (Submodule.smul_mem _ _ ?_) (finiteSum_mem _ fun j => Submodule.smul_mem _ _ ?_)
  · exact create_mem a b hi (by push_cast; omega) hw (hx' k n _ le_rfl (by omega) y hy)
  · exact H.skew_known hx h₀ j a b k _ w (by omega) hw y hy

/-! ### The operators `u₁^{ab}₍₀₎` -/

/-- **The leading term** of `u₁^{ab}₍₀₎uₛ^{cd}`, `a ≠ b`, is `δ_{cb} uₛ₊₁^{ad} - δ_{ad} uₛ₊₁^{cb}`, up to a sign: if a
subspace contains `∂uₛ`, the products `u₀uₛ`, and the words with a derivative of `u₀`, then it contains
`u₁^{ab}₍₀₎uₛ^{cd}` if and only if it contains the leading term. -/
private theorem two_mem_iff {N : Submodule R V} {s : ℕ} (hT : ∀ c d, T (𝕜 := R) (u s c d) ∈ N)
    (hq : ∀ a b c d, prod (𝕜 := R) (-1) (u 0 a b) (u s c d) ∈ N) (hl : lowSpan R u s ≤ N) {a b : I} (hab : a ≠ b)
    (c d : I) : prod (𝕜 := R) 0 (u 1 a b) (u s c d) ∈ N ↔
      dl R c b • u (s + 1) a d - dl R a d • u (s + 1) c b ∈ N := by
  have h1 := add_mem (hl (H.two_zero a b hab s c d)) (sub_mem (Submodule.smul_mem _ (triSign R p a b c)
    (sub_mem (Submodule.smul_mem _ h (hq c b a d)) (Submodule.smul_mem _ (t * dl R c b) (hT a d))))
    (Submodule.smul_mem _ (h * triSign R p b c d) (hq a d c b)))
  have h2 : prod (𝕜 := R) 0 (u 1 a b) (u s c d) -
      triSign R p a b c • (dl R c b • u (s + 1) a d - dl R a d • u (s + 1) c b) ∈ N := by
    refine (congrArg (· ∈ N) ?_).mp h1
    module
  rw [← sub_add_cancel (prod (𝕜 := R) 0 (u 1 a b) (u s c d)) (triSign R p a b c • _), N.add_mem_iff_right h2]
  exact N.smul_mem_iff_of_isUnit (.of_mul_eq_one _ (triSign_mul_self a b c))

/-- **The sum** `σ(a,b,b) u₁^{ab}₍₀₎uₛ^{ba} + σ(b,a,a) u₁^{ba}₍₀₎uₛ^{ab}` is equal to `-t ∂(uₛ^{aa} + uₛ^{bb})`, up to
words with a derivative of `u₀`. The signs are `σ(a,b,b) = (-1)^{|b|}` and `σ(b,a,a) = (-1)^{|a|}`. -/
theorem two_add_mem {a b : I} (hab : a ≠ b) (s : ℕ) : triSign R p a b b • prod (𝕜 := R) 0 (u 1 a b) (u s b a) +
    triSign R p b a a • prod (𝕜 := R) 0 (u 1 b a) (u s a b) + t • T (𝕜 := R) (u s a a + u s b b) ∈ lowSpan R u s := by
  have h1 := add_mem (Submodule.smul_mem _ (triSign R p a b b) (H.two_zero a b hab s b a))
    (Submodule.smul_mem _ (triSign R p b a a) (H.two_zero b a hab.symm s a b))
  refine (congrArg (· ∈ lowSpan R u s) ?_).mp h1
  rw [← triSign_rotate a b b, ← triSign_rotate b a a, dl_self, dl_self, map_add]
  linear_combination (norm := module)
    -(triSign_mul_self (R := R) (p := p) a b b • (u (s + 1) a a - u (s + 1) b b - t • T (𝕜 := R) (u s a a) +
      h • prod (𝕜 := R) (-1) (u 0 b b) (u s a a) - h • prod (𝕜 := R) (-1) (u 0 a a) (u s b b))) -
    triSign_mul_self (R := R) (p := p) b a a • (u (s + 1) b b - u (s + 1) a a - t • T (𝕜 := R) (u s b b) +
      h • prod (𝕜 := R) (-1) (u 0 a a) (u s b b) - h • prod (𝕜 := R) (-1) (u 0 b b) (u s a a))

/-- The operator `u₁^{ab}₍₀₎`, `a ≠ b`, maps the entries of `uₛ` to words of weight `s + 2`. -/
theorem two_mem {a b : I} (hab : a ≠ b) (s : ℕ) (c d : I) :
    prod (𝕜 := R) 0 (u 1 a b) (u s c d) ∈ matSpan R u ((s : ℤ) + 2) (s + 2) := by
  have hu : ∀ c d : I, u s c d ∈ matSpan R u ((s : ℤ) + 1) (s + 1) := fun c d => SpinTwoData.gen_mem c d le_rfl le_rfl
  have hs : ∀ c d : I, u (s + 1) c d ∈ matSpan R u ((s : ℤ) + 2) (s + 2) := fun c d =>
    SpinTwoData.gen_mem c d (by push_cast; omega) le_rfl
  exact (H.two_mem_iff (fun c d => wtSpan_mono (by omega) (by omega) (T_mem_wtSpan (hu c d)))
    (fun a b c d => wtSpan_mono (by push_cast; omega) (by omega) (SpinTwoData.create (s := 0) a b (by omega) (hu c d)))
    ((SpinTwoData.lowSpan_le s).trans (wtSpan_mono le_rfl (by omega))) hab c d).mpr
      (sub_mem (Submodule.smul_mem _ _ (hs a d)) (Submodule.smul_mem _ _ (hs c b)))

/-- **The operator `u₁^{ab}₍₀₎`, `a ≠ b`, maps words of weight `w < Δ` to words of weight `w + 1`**, if the singular
products of all pairs of fields of total weight at most `Δ` are words. -/
theorem two_act (hb : WtBound R (matGen u) matWt Δ) {a b : I} (hab : a ≠ b) {w : ℤ} {d : ℕ} (hw : w + 1 ≤ Δ) {x : V}
    (hx : x ∈ matSpan R u w d) : prod (𝕜 := R) 0 (u 1 a b) x ∈ matSpan R u (w + 1) Δ := by
  have key : ∀ l : List ((ℕ × I × I) × ℕ), (wordWt matWt l : ℤ) + 1 ≤ Δ →
      prod (𝕜 := R) 0 (u 1 a b) (modeWord R (matGen u) l) ∈ matSpan R u (wordWt matWt l + 1) Δ := by
    intro l
    induction l with
    | nil => intro _; rw [modeWord_nil, prod_vac_nonneg 0 _ le_rfl]; exact zero_mem _
    | cons q l ih =>
      intro hl
      have e1 : (wordWt matWt (q :: l) : ℤ) = q.1.1 + 1 + q.2 + wordWt matWt l := by
        rw [wordWt_cons, matWt]; push_cast; ring
      have h1 := listDeg_le_wordWt matWt l
      rw [e1] at hl ⊢
      obtain ⟨κ, -, hκ⟩ := (H.isHomogeneous 1 a b).exists_leibniz_sign (H.isHomogeneous q.1.1 q.1.2.1 q.1.2.2)
      rw [modeWord_cons, matGen, hκ]
      refine add_mem ?_ (Submodule.smul_mem _ _ (create_mem _ _ (by omega) (by omega) hl (ih (by omega))))
      exact wtSpan_mono (by omega) (by omega) (hb.prod_mem_of_homogeneous (fun i => H.isHomogeneous i.1 i.2.1 i.2.2)
        (by omega) (H.two_mem hab q.1.1 q.1.2.1 q.1.2.2) (word_mem_wtSpan (l := l) le_rfl le_rfl) _)
  exact (wtSpan_le (M := (matSpan R u (w + 1) Δ).comap (prod (𝕜 := R) 0 (u 1 a b))) fun l hl _ =>
    wtSpan_mono (by omega) le_rfl (key l (by omega))) hx

/-- **The operator `u₁^{ab}₍₀₎`, `a ≠ b`, preserves the property of known products**: if the products of the vector `x`
and of all `u₀₍ⱼ₎x`, `j ≥ 0`, are known, then so are the products of `u₁^{ab}₍₀₎x`. -/
theorem two_known (hb : WtBound R (matGen u) matWt Δ) {a b : I} (hab : a ≠ b) {m : ℤ} {x : V} (hx : IsHomogeneous R x)
    (hx' : x ∈ knownProducts R u Δ m)
    (h₀ : ∀ (j : ℕ) (a b : I), prod (𝕜 := R) (j : ℤ) (u 0 a b) x ∈ knownProducts R u Δ (m - j)) :
    prod (𝕜 := R) 0 (u 1 a b) x ∈ knownProducts R u Δ (m + 1) := fun k n w hm hw y hy => by
  obtain ⟨κ, -, hκ⟩ := (H.isHomogeneous 1 a b).exists_leibniz_sign hx
  have h1 := hκ y n
  rw [← sub_eq_iff_eq_add] at h1
  rw [← h1]
  refine sub_mem ?_ (Submodule.smul_mem _ _ ?_)
  · have h2 := H.two_act hb hab (by omega) (hx' k n (w - 1) (by omega) (by omega) y hy)
    rwa [sub_add_cancel] at h2
  · refine (entrySpan_le (M := (matSpan R u w Δ).comap (prod (𝕜 := R) n x ∘ₗ prod (𝕜 := R) 0 (u 1 a b)))
      (fun r hr c d => ?_) fun _ => ?_) hy
    · have h2 : ∀ c d, u (r + 1) c d ∈ (matSpan R u w Δ).comap (prod (𝕜 := R) n x) := fun c d =>
        hx' (k + 1) n w (by omega) hw _ (mem_entrySpan (by push_cast; omega) c d)
      refine (H.two_mem_iff (fun c d => ?_) (fun a b c d => ?_) (Submodule.span_le.mpr ?_) hab c d).mpr
        (sub_mem (Submodule.smul_mem _ _ (h2 a d)) (Submodule.smul_mem _ _ (h2 c b)))
      · rw [Submodule.mem_comap, prod_T_right]
        have h3 := T_mem_wtSpan (hx' k n (w - 1) (by omega) (by omega) _ (mem_entrySpan hr c d))
        rw [sub_add_cancel] at h3
        exact add_mem h3 (Submodule.smul_mem _ _ (hx' k (n - 1) w (by omega) hw _ (mem_entrySpan hr c d)))
      · exact H.right_mem hx hx' h₀ (by omega) a b (by omega) hw (mem_entrySpan hr c d)
      · rintro _ (⟨j, q, a, b, c, d, hj, rfl⟩ | ⟨a, b, rfl⟩)
        · exact H.right_mem hx hx' h₀ (by omega) a b (by push_cast; omega) hw (mem_entrySpan le_rfl c d)
        · exact H.right_mem hx hx' h₀ (by omega) a b (by push_cast; omega) hw (vac_mem_entrySpan le_rfl)
    · rw [Submodule.mem_comap, LinearMap.comp_apply, prod_vac_nonneg 0 _ le_rfl, map_zero]; exact zero_mem _

/-! ### The induction -/

/-- **All matrix entries have known products**, if the singular products of all pairs of fields of total weight at most
`Δ` are words, and if `t` can be divided out. -/
theorem known [Nontrivial I] (hb : WtBound R (matGen u) matWt Δ)
    (hsat : ∀ (w : ℤ) (z : V), t • z ∈ matSpan R u w Δ → z ∈ matSpan R u w Δ) (s : ℕ) :
    ∀ a b : I, u s a b ∈ knownProducts R u Δ ((s : ℤ) + 1) := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    rcases s with _ | s
    · intro a b; simpa using H.zero_known a b
    have hs := ih s (Nat.lt_succ_self s)
    -- the leading terms of `u₁^{ab}₍₀₎uₛ`
    have h1 : ∀ a b, a ≠ b → ∀ c d, dl R c b • u (s + 1) a d - dl R a d • u (s + 1) c b ∈
        knownProducts R u Δ ((s + 1 : ℕ) + 1) := fun a b hab c d => by
      refine (H.two_mem_iff (fun c d => ?_) (fun a b c d => ?_) (fun x hx => ?_) hab c d).mp ?_
      · exact known_mono (by push_cast; omega) (iter_T_known (hs c d) 1)
      · exact known_mono (by push_cast; omega) (H.left_known (H.isHomogeneous s c d) (hs c d) (by omega) a b)
      · exact known_mono (by push_cast; omega) (H.low_known (fun r hr => ih r (by omega)) hx)
      · exact known_mono (by push_cast; omega) (H.two_known hb hab (H.isHomogeneous s c d) (hs c d) fun j a b =>
          entrySpan_le_known ih (by push_cast; omega) (H.one_mem j a b (mem_entrySpan le_rfl c d)))
    -- the entries off the diagonal
    have hoff : ∀ a b, a ≠ b → u (s + 1) a b ∈ knownProducts R u Δ ((s + 1 : ℕ) + 1) := fun a b hab => by
      simpa [dl_ne hab] using h1 a b hab b b
    -- their images under the operators `u₁^{ab}₍₀₎`
    have h2 : ∀ a b, a ≠ b → prod (𝕜 := R) 0 (u 1 a b) (u (s + 1) b a) ∈ knownProducts R u Δ ((s + 1 : ℕ) + 2) :=
      fun a b hab => by
        refine known_mono (by omega) (H.two_known hb hab (H.isHomogeneous _ b a) (hoff b a hab.symm) fun j c d => ?_)
        rcases j with _ | j
        · rw [Nat.cast_zero, sub_zero, H.one_zero, ← neg_sub]
          exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (h1 b a hab.symm c d))
        · exact known_mono (by push_cast; omega) (entrySpan_le_known ih (by omega) (H.one_pos j (s + 1) c d b a))
    -- the derivatives of the sums of two diagonal entries
    have h3 : ∀ a b, a ≠ b → T (𝕜 := R) (u (s + 1) a a + u (s + 1) b b) ∈ knownProducts R u Δ ((s + 1 : ℕ) + 2) :=
      fun a b hab k n w hm hw y hy => by
        have h4 := sub_mem (H.low_known ih (H.two_add_mem hab (s + 1))) (add_mem
          (Submodule.smul_mem _ (triSign R p a b b) (h2 a b hab))
          (Submodule.smul_mem _ (triSign R p b a a) (h2 b a hab.symm)))
        rw [add_sub_cancel_left] at h4
        have h5 := h4 k n w hm hw y hy
        rw [map_smul, LinearMap.smul_apply] at h5
        exact hsat w _ h5
    -- the sums of two diagonal entries
    have hsum : ∀ a b, a ≠ b → u (s + 1) a a + u (s + 1) b b ∈ knownProducts R u Δ ((s + 1 : ℕ) + 1) :=
      fun a b hab k n w hm hw y hy => by
        by_cases hn : n = -1
        · have h4 : ∀ a, prod (𝕜 := R) n (u (s + 1) a a) y ∈ matSpan R u w Δ := fun a =>
            create_mem a a (by omega) (by omega) hw (entrySpan_le_matSpan (Δ := Δ) le_rfl (by omega) hy)
          rw [map_add, LinearMap.add_apply]
          exact add_mem (h4 a) (h4 b)
        · have h4 := h3 a b hab k (n + 1) w (by omega) hw y hy
          rw [prod_T_left, add_sub_cancel_right, ← Int.cast_neg] at h4
          exact (Submodule.smul_mem_iff_of_isUnit _ (isUnit_intCast R (by omega))).mp h4
    intro a b
    by_cases hab : a = b
    · obtain ⟨c, hc⟩ := exists_ne a
      have h4 := add_mem (hsum a c hc.symm) (h1 a c hc.symm c a)
      rw [dl_self, dl_self, one_smul, one_smul, add_add_sub_cancel] at h4
      rw [← hab]
      exact mem_of_natCast_smul_mem (R := R) (n := 2) two_ne_zero (by rwa [Nat.cast_ofNat, two_smul])
    · exact hoff a b hab

/-- **Closure theorem.** Let `I` have at least two elements, and suppose that the fields `u₀, u₁, u₂, …` have the
operator products `SpinTwoData p t h` of the fields of weight one and two with all fields, for the parities `p` of the
matrix indices. Suppose also that `t • z` is a combination of ordered words of bounded weight without repeated odd
letters only if `z` is, for example that `t` is invertible. Then all singular products `uₛ₍ₙ₎uᵣ` are combinations of
words in the derivatives of the fields, of at most the expected weight. -/
theorem wtBound [Nontrivial I] {can : List ((ℕ × I × I) × ℕ) → List ((ℕ × I × I) × ℕ)} (hcan : ∀ l, (can l).Perm l)
    (hsat : ∀ (w : ℤ) (d : ℕ) (z : V), t • z ∈ oddNodupSpan R (matPar p) (matGen u) matWt can w d →
      z ∈ oddNodupSpan R (matPar p) (matGen u) matWt can w d) (Δ : ℕ) : WtBound R (matGen u) matWt Δ := by
  induction Δ with
  | zero => exact ⟨fun _ => Nat.succ_pos _, fun i j n hij => absurd hij (by simp [matWt])⟩
  | succ Δ ih =>
    have h1 := H.known ih fun w z hz => oddNodupSpan_le hcan
      (hsat w Δ z (ih.le_oddNodup (fun i => H.homog i.1 i.2.1 i.2.2) hcan le_rfl hz))
    refine ⟨ih.pos, ?_⟩
    rintro ⟨s, a, b⟩ ⟨r, c, d⟩ n hsr
    simp only [matWt] at hsr ⊢
    exact wtSpan_le_weight (by push_cast; omega) (h1 s a b (r + 1) n _ (by push_cast; omega) (by push_cast; omega) _
      (mem_entrySpan le_rfl c d))

/-- The closure theorem for an invertible parameter `t`. -/
theorem wtBound_of_isUnit [Nontrivial I] (ht : IsUnit t) (Δ : ℕ) : WtBound R (matGen u) matWt Δ :=
  H.wtBound (can := id) (fun _ => List.Perm.refl _) (fun _ _ _ => (Submodule.smul_mem_iff_of_isUnit _ ht).mp) Δ

end SpinTwoData

end RectangularW.Super
