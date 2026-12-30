module

public import RectangularW.MatrixWords
public import VertexAlgebraTools.Algebra.ConstantMatrices
public import VertexAlgebraTools.Basic.WeightedWords

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The closure theorem for matrix-valued fields

Let `u₀, u₁, u₂, …` be matrices of vectors of a vertex algebra `V`, with rows and columns in a finite set `I` with at
least two elements. The field `uₛ` has the weight `s + 1`. A word is a vector `(∂ʳ¹x₁)₍₋₁₎(∂ʳ²x₂)₍₋₁₎⋯|0⟩` in matrix
entries `xᵢ` of these fields. The structure `SpinTwoData t h u` describes only a part of the operator products:

* the zero modes of `u₀` act on the matrix indices of all fields, and the positive modes of `u₀` map `uₛ` to words of
  the expected weight;
* for `a ≠ b` the operator `u₁^{ab}₍₀₎` maps `uₛ^{cd}` to `δ_{cb}uₛ₊₁^{ad} - δ_{ad}uₛ₊₁^{cb} - t δ_{cb}∂uₛ^{ad}`
  `+ h(u₀^{cb}uₛ^{ad} - u₀^{ad}uₛ^{cb})`, up to words that contain a derivative of `u₀`.

**Theorem** (`SpinTwoData.wtBound_of_isUnit`). If `t` is a unit, then all products `uₛ^{ab}₍ₙ₎uᵣ^{cd}`, `n ≥ 0`, are
combinations of words of at most the expected weight. So the words span a vertex subalgebra. It is enough that `t` can
be divided out: if `t z` is a combination of ordered words of bounded weight, then so is `z` (`SpinTwoData.wtBound`).

*Proof.* Induction on the total weight of the two fields. Let the theorem hold for smaller total weights, and call a
vector known if it is a combination of words of at most the expected weight. The operator `D^{ab} = (u₁^{ab})₍₀₎`,
`a ≠ b`, is a derivation of all products, and it maps words to words, as long as the total weight is not too large.

1. *The first field is off the diagonal* (`SpinTwoData.off_diag`). Induction on its weight. With
   `v = uₛ^{bb} - uₛ^{aa}` the vector `D^{ab}v` is `2uₛ₊₁^{ab}` up to known terms. For `y = uᵣ^{cd}` one has
   `(D^{ab}v)₍ₙ₎y = D^{ab}(v₍ₙ₎y) - v₍ₙ₎(D^{ab}y)`. The first term is known. In the second one the first field `v` has
   a smaller weight, and it is the image of `uₛ^{ab}` under the zero mode of `u₀^{ba}`, which preserves words.
2. *Differences of diagonal entries* are images of entries off the diagonal under zero modes of `u₀`, because
   `u₀^{ab}₍₀₎uₛ^{ba} = uₛ^{aa} - uₛ^{bb}`. If the second field has this form, or is off the diagonal, one uses
   skew-symmetry.
3. *Two diagonal entries* (`SpinTwoData.trace_mem`). Let `X = uₛ^{aa} + uₛ^{bb}` and `Y = uᵣ^{aa} + uᵣ^{bb}`. In the sum
   `D^{ab}uₛ^{ba} + D^{ba}uₛ^{ab}` the terms with `uₛ₊₁` cancel, and it is equal to `-t ∂X` up to words with a
   derivative of `u₀`. So `t(n + 1) X₍ₙ₎Y = -t (∂X)₍ₙ₊₁₎Y` is known, because `D^{ab}Y` does not contain `uᵣ₊₁`. By the
   assumption on `t` the product `X₍ₙ₎Y` is known.

For matrices of size one there are no entries off the diagonal, and the theorem does not hold.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V] {I : Type*}

variable (R) in
/-- The words of weight at most `w` in the matrix entries of the fields `uₛ`, for which the sum of the weights of the
letters without their derivatives is at most `d`. -/
abbrev matSpan (u : ℕ → I → I → V) (w : ℤ) (d : ℕ) : Submodule R V := wtSpan R (matGen u) matWt w d

variable (R) in
/-- The words of weight `s + 2` in `u₀` and one other field that contain at least one derivative of `u₀`:
`∂ᵏ⁺¹u₀ u_{s-k-1}` and `∂ˢ⁺¹u₀`. -/
def lowSpan (u : ℕ → I → I → V) (s : ℕ) : Submodule R V :=
  Submodule.span R ({x | ∃ (k r : ℕ) (a b c d : I), r + k + 1 = s ∧
      x = prod (𝕜 := R) (-1 - ((k + 1 : ℕ) : ℤ)) (u 0 a b) (u r c d)} ∪
    {x | ∃ a b : I, x = prod (𝕜 := R) (-1 - ((s + 1 : ℕ) : ℤ)) (u 0 a b) (vac (𝕜 := R))})

variable [DecidableEq I]

/-- **The operator products of the fields of weight one and two with all fields.** The fields `uₛ`, `s = 0, 1, 2, …`,
are matrices of vectors of weight `s + 1`.

* `u₀` consists of currents of `𝔤𝔩(I)`: their zero modes act by the adjoint action on all `uₛ`, and the positive modes
  lower the weight.
* The operator `u₁^{ab}₍₀₎`, `a ≠ b`, maps `uₛ` to `uₛ₊₁`, up to `t ∂uₛ`, products `h u₀uₛ` without
  derivatives, and words with derivatives of `u₀`. -/
structure SpinTwoData (t h : R) (u : ℕ → I → I → V) : Prop where
  /-- The zero modes of `u₀`. -/
  one_zero : ∀ (s : ℕ) (a b c d : I),
    prod (𝕜 := R) 0 (u 0 a b) (u s c d) = dl R c b • u s a d - dl R a d • u s c b
  /-- The positive modes of `u₀`. -/
  one_pos : ∀ (n s : ℕ) (a b c d : I),
    prod (𝕜 := R) ((n + 1 : ℕ) : ℤ) (u 0 a b) (u s c d) ∈ matSpan R u ((s : ℤ) - n) s
  /-- The zero modes of the entries of `u₁` off the diagonal. -/
  two_zero : ∀ (a b : I), a ≠ b → ∀ (s : ℕ) (c d : I),
    prod (𝕜 := R) 0 (u 1 a b) (u s c d) - (dl R c b • u (s + 1) a d - dl R a d • u (s + 1) c b -
      (t * dl R c b) • T (𝕜 := R) (u s a d) + h • (prod (𝕜 := R) (-1) (u 0 c b) (u s a d) -
        prod (𝕜 := R) (-1) (u 0 a d) (u s c b))) ∈ lowSpan R u s

namespace SpinTwoData

variable {t h : R} {u : ℕ → I → I → V} {Δ : ℕ}

omit [DecidableEq I] in
/-- The matrix entries of `uₛ` are words of weight `s + 1`. -/
theorem gen_mem {s d : ℕ} {w : ℤ} (a b : I) (hw : (s : ℤ) + 1 ≤ w) (hd : s + 1 ≤ d) : u s a b ∈ matSpan R u w d :=
  gen_mem_wtSpan (R := R) (g := matGen u) (wt := matWt) (s, a, b) (by simpa [matWt] using hw) hd

omit [DecidableEq I] in
/-- A creation operator of the field `uₛ`. -/
theorem create {s d : ℕ} {w : ℤ} (a b : I) {n : ℤ} (hn : n < 0) {x : V} (hx : x ∈ matSpan R u w d) :
    prod (𝕜 := R) n (u s a b) x ∈ matSpan R u ((s : ℤ) + 1 + w - n - 1) (s + 1 + d) := by
  refine wtSpan_mono ?_ le_rfl (creation_mem_wtSpan (R := R) (g := matGen u) (wt := matWt) (s, a, b) hn hx)
  simp [matWt]

omit [DecidableEq I] in
/-- The condition on the pairs of the total weight at most `Δ`. -/
theorem pole (hb : WtBound R (matGen u) matWt Δ) {s r : ℕ} (hsr : s + r + 2 ≤ Δ) (n : ℕ) (a b c d : I) :
    prod (𝕜 := R) (n : ℤ) (u s a b) (u r c d) ∈ matSpan R u ((s : ℤ) + r + 1 - n) (s + r + 1) := by
  have h1 := hb.pole (s, a, b) (r, c, d) n (by simp only [matWt]; omega)
  refine wtSpan_mono ?_ ?_ h1 <;> simp only [matWt] <;> push_cast <;> omega

omit [DecidableEq I] in
/-- The words with a derivative of `u₀` are words. -/
theorem lowSpan_le (s : ℕ) : lowSpan R u s ≤ matSpan R u ((s : ℤ) + 2) (s + 1) := by
  refine Submodule.span_le.mpr ?_
  rintro _ (⟨k, r, a, b, c, d, hk, rfl⟩ | ⟨a, b, rfl⟩)
  · refine wtSpan_mono ?_ ?_ (create (s := 0) a b (by omega) (gen_mem (R := R) (u := u) c d le_rfl le_rfl))
    · push_cast; omega
    · omega
  · refine wtSpan_mono ?_ ?_ (create (s := 0) a b (by omega) (vac_mem_wtSpan (d := 0) le_rfl))
    · push_cast; omega
    · omega

omit [DecidableEq I] in
/-- Products with a derivative on the right. -/
theorem T_right_mem (hb : WtBound R (matGen u) matWt Δ) {s r : ℕ} (hsr : s + r + 2 ≤ Δ) (n : ℕ) (a b c d : I) :
    prod (𝕜 := R) (n : ℤ) (u s a b) (T (𝕜 := R) (u r c d)) ∈ matSpan R u ((s : ℤ) + r + 2 - n) (s + r + 1) := by
  rw [prod_T_right]
  refine add_mem (wtSpan_mono (by omega) le_rfl (T_mem_wtSpan (pole hb hsr n a b c d))) ?_
  rcases n with _ | n
  · rw [Nat.cast_zero, Int.cast_zero, zero_smul]; exact zero_mem _
  · refine Submodule.smul_mem _ _ ?_
    rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring]
    exact wtSpan_mono (by push_cast; omega) le_rfl (pole hb hsr n a b c d)

omit [DecidableEq I] in
/-- Products with a derivative on the left. -/
theorem T_left_mem (hb : WtBound R (matGen u) matWt Δ) {s r : ℕ} (hsr : s + r + 2 ≤ Δ) (n : ℕ) (a b c d : I) :
    prod (𝕜 := R) (n : ℤ) (T (𝕜 := R) (u s a b)) (u r c d) ∈ matSpan R u ((s : ℤ) + r + 2 - n) (s + r + 1) := by
  rw [prod_T_left]
  rcases n with _ | n
  · rw [Nat.cast_zero, Int.cast_zero, neg_zero, zero_smul]; exact zero_mem _
  · refine Submodule.smul_mem _ _ ?_
    rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring]
    exact wtSpan_mono (by push_cast; omega) le_rfl (pole hb hsr n a b c d)

variable (H : SpinTwoData t h u)
include H

/-- The modes `u₀₍ₙ₎`, `n ≥ 0`, on the fields. -/
theorem one_mem (n s : ℕ) (a b c d : I) :
    prod (𝕜 := R) (n : ℤ) (u 0 a b) (u s c d) ∈ matSpan R u ((s : ℤ) + 1 - n) (s + 1) := by
  rcases n with _ | n
  · rw [Nat.cast_zero, H.one_zero]
    exact sub_mem (Submodule.smul_mem _ _ (gen_mem _ _ (by omega) le_rfl))
      (Submodule.smul_mem _ _ (gen_mem _ _ (by omega) le_rfl))
  · exact wtSpan_mono (by push_cast; omega) (by omega) (H.one_pos n s a b c d)

/-- The products `uₛ₍ₙ₎u₀`, up to the zero mode of `u₀`. -/
theorem mem_one_low (n s : ℕ) (a b c d : I) :
    prod (𝕜 := R) (n : ℤ) (u s a b) (u 0 c d) +
      (if n = 0 then prod (𝕜 := R) 0 (u 0 c d) (u s a b) else 0) ∈ matSpan R u ((s : ℤ) + 1 - n) s := by
  have h1 : ∀ j : ℕ, 0 < n + j → ((T (𝕜 := R))^[j]) (prod (𝕜 := R) ((n : ℤ) + j) (u 0 c d) (u s a b)) ∈
      matSpan R u ((s : ℤ) + 1 - n) s := by
    intro j hj
    obtain ⟨m, hm⟩ : ∃ m, n + j = m + 1 := ⟨n + j - 1, by omega⟩
    have h2 := iter_T_mem_wtSpan j (H.one_pos m s c d a b)
    rw [← hm, Nat.cast_add] at h2
    exact wtSpan_mono (by omega) le_rfl h2
  rw [skew_formula]
  rcases n with _ | n
  · obtain ⟨N, hN⟩ := VertexSuperAlgebra.truncation (𝕜 := R) (u 0 c d) (u s a b)
    rw [finiteSum_split 0 (fun l hl => absurd hl (Nat.not_lt_zero l)) ⟨N, fun l hl => by
      rw [hN _ (by omega), Function.iterate_fixed (map_zero _), smul_zero]⟩, ite_eq_left rfl]
    have e : (intSign R (((0 : ℕ) : ℤ) + 1 + ((0 : ℕ) : ℤ)) * invFact R 0) •
        ((T (𝕜 := R))^[0]) (prod (𝕜 := R) (((0 : ℕ) : ℤ) + ((0 : ℕ) : ℤ)) (u 0 c d) (u s a b)) =
          -prod (𝕜 := R) 0 (u 0 c d) (u s a b) := by
      rw [show intSign R (((0 : ℕ) : ℤ) + 1 + ((0 : ℕ) : ℤ)) = -1 by simp [intSign], invFact_zero, mul_one,
        neg_one_smul]
      rfl
    rw [e, add_right_comm, neg_add_cancel, zero_add]
    exact finiteSum_mem _ fun j => Submodule.smul_mem _ _ (h1 _ (by omega))
  · rw [ite_eq_right (by omega), add_zero]
    exact finiteSum_mem _ fun j => Submodule.smul_mem _ _ (h1 j (by omega))

/-- The products `uₛ₍ₙ₎u₀`. -/
theorem mem_one (n s : ℕ) (a b c d : I) :
    prod (𝕜 := R) (n : ℤ) (u s a b) (u 0 c d) ∈ matSpan R u ((s : ℤ) + 1 - n) (s + 1) := by
  have h1 := wtSpan_mono le_rfl (Nat.le_succ s) (H.mem_one_low n s a b c d)
  have h2 : (if n = 0 then prod (𝕜 := R) 0 (u 0 c d) (u s a b) else 0) ∈
      matSpan R u ((s : ℤ) + 1 - n) (s + 1) := by
    split_ifs with hn
    · subst hn; exact H.one_mem 0 s c d a b
    · exact zero_mem _
  simpa using sub_mem h1 h2

/-- The zero modes of `u₀` preserve the weight of words. -/
theorem zero_mode_mem (a b : I) {w : ℤ} {d : ℕ} {x : V} (hx : x ∈ matSpan R u w d) :
    prod (𝕜 := R) 0 (u 0 a b) x ∈ matSpan R u w d := by
  have key : ∀ l : List ((ℕ × I × I) × ℕ), prod (𝕜 := R) 0 (u 0 a b) (modeWord R (matGen u) l) ∈
      matSpan R u (wordWt matWt l) (listDeg matWt l) := by
    intro l
    induction l with
    | nil => rw [modeWord_nil, prod_vac_nonneg 0 _ le_rfl]; exact zero_mem _
    | cons p l ih =>
      have hc : ∀ (c d : I) {y : V}, y ∈ matSpan R u (wordWt matWt l) (listDeg matWt l) →
          prod (𝕜 := R) (-1 - (p.2 : ℤ)) (u p.1.1 c d) y ∈
            matSpan R u (wordWt matWt (p :: l)) (listDeg matWt (p :: l)) := fun c d y hy => by
        refine wtSpan_mono ?_ ?_ (create c d (by omega) hy)
        · rw [wordWt_cons, matWt]; push_cast; omega
        · rw [listDeg_cons, matWt]
      have hl := word_mem_wtSpan (R := R) (g := matGen u) (wt := matWt) (l := l) le_rfl le_rfl
      rw [modeWord_cons, prod_zero_leibniz]
      refine add_mem ?_ (hc _ _ ih)
      rw [matGen, H.one_zero, map_sub, map_smul, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.smul_apply]
      exact sub_mem (Submodule.smul_mem _ _ (hc _ _ hl)) (Submodule.smul_mem _ _ (hc _ _ hl))
  have h1 : matSpan R u w d ≤ (matSpan R u w d).comap (prod (𝕜 := R) 0 (u 0 a b)) :=
    wtSpan_le fun l hl hl' => wtSpan_mono hl hl' (key l)
  exact h1 hx

/-- The zero mode of an entry of `u₁` off the diagonal raises the weight by one. -/
theorem two_mem {a b : I} (hab : a ≠ b) (s : ℕ) (c d : I) :
    prod (𝕜 := R) 0 (u 1 a b) (u s c d) ∈ matSpan R u ((s : ℤ) + 2) (s + 2) := by
  have h1 := wtSpan_mono le_rfl (Nat.le_succ (s + 1)) (lowSpan_le s (H.two_zero a b hab s c d))
  have hu : ∀ c d : I, u (s + 1) c d ∈ matSpan R u ((s : ℤ) + 2) (s + 2) := fun c d =>
    gen_mem c d (by push_cast; omega) le_rfl
  have hT : T (𝕜 := R) (u s a d) ∈ matSpan R u ((s : ℤ) + 2) (s + 2) :=
    wtSpan_mono (by omega) (by omega) (T_mem_wtSpan (gen_mem (R := R) (u := u) a d le_rfl le_rfl))
  have hq : ∀ c d c' d' : I, prod (𝕜 := R) (-1) (u 0 c d) (u s c' d') ∈ matSpan R u ((s : ℤ) + 2) (s + 2) :=
    fun c d c' d' => wtSpan_mono (by push_cast; omega) (by omega)
      (create (s := 0) c d (by omega) (gen_mem (R := R) (u := u) c' d' le_rfl le_rfl))
  have h2 := add_mem h1 (add_mem (sub_mem (sub_mem (Submodule.smul_mem _ (dl R c b) (hu a d))
    (Submodule.smul_mem _ (dl R a d) (hu c b))) (Submodule.smul_mem _ (t * dl R c b) hT))
    (Submodule.smul_mem _ h (sub_mem (hq c b a d) (hq a d c b))))
  rwa [sub_add_cancel] at h2

/-- The zero mode of an entry of `u₁` off the diagonal on words, up to the bound `Δ`. -/
theorem two_act (hb : WtBound R (matGen u) matWt Δ) {a b : I} (hab : a ≠ b) {w : ℤ} {d : ℕ} (hd : d + 1 ≤ Δ) {x : V}
    (hx : x ∈ matSpan R u w d) : prod (𝕜 := R) 0 (u 1 a b) x ∈ matSpan R u (w + 1) (d + 1) := by
  have key : ∀ l : List ((ℕ × I × I) × ℕ), listDeg matWt l + 1 ≤ Δ →
      prod (𝕜 := R) 0 (u 1 a b) (modeWord R (matGen u) l) ∈
        matSpan R u (wordWt matWt l + 1) (listDeg matWt l + 1) := by
    intro l
    induction l with
    | nil => intro _; rw [modeWord_nil, prod_vac_nonneg 0 _ le_rfl]; exact zero_mem _
    | cons p l ih =>
      intro hl
      have e1 : (wordWt matWt (p :: l) : ℤ) = p.1.1 + 1 + p.2 + wordWt matWt l := by
        rw [wordWt_cons, matWt]; push_cast; ring
      have e2 : listDeg matWt (p :: l) = p.1.1 + 1 + listDeg matWt l := by rw [listDeg_cons, matWt]
      rw [e2] at hl
      rw [modeWord_cons, prod_zero_leibniz, e1, e2]
      refine add_mem ?_ ?_
      · refine wtSpan_mono ?_ ?_ (hb.prod_mem (by omega) (H.two_mem hab p.1.1 p.1.2.1 p.1.2.2)
          (word_mem_wtSpan (R := R) (g := matGen u) (wt := matWt) (l := l) le_rfl le_rfl) _)
        · omega
        · omega
      · refine wtSpan_mono ?_ ?_ (create (R := R) (u := u) p.1.2.1 p.1.2.2 (by omega) (ih (by omega)))
        · omega
        · omega
  have h1 : matSpan R u w d ≤ (matSpan R u (w + 1) (d + 1)).comap (prod (𝕜 := R) 0 (u 1 a b)) :=
    wtSpan_le fun l hl hl' => wtSpan_mono (by omega) (by omega) (key l (by omega))
  exact h1 hx

/-! ### Products with words of two letters -/

/-- Products of `∂ᵏu₀ uₛ` with a field. -/
theorem left_mem (hb : WtBound R (matGen u) matWt Δ) {s r : ℕ} (hsr : s + r + 2 ≤ Δ) (k n : ℕ) (a b c d c' d' : I) :
    prod (𝕜 := R) (n : ℤ) (prod (𝕜 := R) (-1 - (k : ℤ)) (u 0 a b) (u s c d)) (u r c' d') ∈
      matSpan R u ((s : ℤ) + r + 2 + k - n) (s + r + 2) := by
  rw [iterate_formula]
  refine finiteSum_mem _ fun j => Submodule.smul_mem _ _ (sub_mem ?_ (Submodule.smul_mem _ _ ?_))
  · refine wtSpan_mono ?_ ?_ (create (R := R) (u := u) (s := 0) a b (by omega) (pole hb hsr (n + j) c d c' d'))
    · push_cast; omega
    · omega
  · refine wtSpan_mono ?_ ?_ (hb.prod_mem (by omega) (gen_mem (R := R) (u := u) c d le_rfl le_rfl)
      (H.one_mem j r a b c' d') _)
    · omega
    · omega

/-- Products of a field with `∂ᵏu₀ u_r`. -/
theorem right_mem (hb : WtBound R (matGen u) matWt Δ) {s r : ℕ} (hsr : s + r + 2 ≤ Δ) (k n : ℕ) (a b c d c' d' : I) :
    prod (𝕜 := R) (n : ℤ) (u s a b) (prod (𝕜 := R) (-1 - (k : ℤ)) (u 0 c d) (u r c' d')) ∈
      matSpan R u ((s : ℤ) + r + 2 + k - n) (s + r + 2) := by
  rw [comm_formula]
  refine add_mem ?_ (finiteSum_mem _ fun j => Submodule.smul_mem _ _ ?_)
  · refine wtSpan_mono ?_ ?_ (create (R := R) (u := u) (s := 0) c d (by omega) (pole hb hsr n a b c' d'))
    · push_cast; omega
    · omega
  · refine wtSpan_mono ?_ ?_ (hb.prod_mem (by omega) (H.mem_one j s a b c d)
      (gen_mem (R := R) (u := u) c' d' le_rfl le_rfl) _)
    · omega
    · omega

/-- Products of the words with a derivative of `u₀` with a field. -/
theorem low_left (hb : WtBound R (matGen u) matWt Δ) {s r : ℕ} (hsr : s + r + 1 ≤ Δ) (n : ℕ) (c d : I) {y : V}
    (hy : y ∈ lowSpan R u s) :
    prod (𝕜 := R) (n : ℤ) y (u r c d) ∈ matSpan R u ((s : ℤ) + r + 2 - n) (s + r + 1) := by
  have h1 : lowSpan R u s ≤ (matSpan R u ((s : ℤ) + r + 2 - n) (s + r + 1)).comap
      ((prod (𝕜 := R) (n : ℤ)).flip (u r c d)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ (⟨k, q, a, b, c', d', hk, rfl⟩ | ⟨a, b, rfl⟩)
    · refine wtSpan_mono ?_ ?_ (H.left_mem hb (s := q) (r := r) (by omega) (k + 1) n a b c' d' c d)
      · push_cast; omega
      · omega
    · rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.flip_apply, iterate_formula]
      refine finiteSum_mem _ fun j => Submodule.smul_mem _ _ (sub_mem ?_ (Submodule.smul_mem _ _ ?_))
      · rw [vac_prod_ne _ _ (by omega), map_zero]; exact zero_mem _
      · refine wtSpan_mono ?_ ?_ (hb.prod_mem (by omega) (vac_mem_wtSpan (d := 0) le_rfl)
          (H.one_mem j r a b c d) _)
        · push_cast; omega
        · omega
  exact h1 hy

/-- Products of a field with the words with a derivative of `u₀`. -/
theorem low_right (hb : WtBound R (matGen u) matWt Δ) {s r : ℕ} (hsr : s + r + 1 ≤ Δ) (n : ℕ) (a b : I) {y : V}
    (hy : y ∈ lowSpan R u r) :
    prod (𝕜 := R) (n : ℤ) (u s a b) y ∈ matSpan R u ((s : ℤ) + r + 2 - n) (s + r + 1) := by
  have h1 : lowSpan R u r ≤ (matSpan R u ((s : ℤ) + r + 2 - n) (s + r + 1)).comap
      (prod (𝕜 := R) (n : ℤ) (u s a b)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ (⟨k, q, c, d, c', d', hk, rfl⟩ | ⟨c, d, rfl⟩)
    · refine wtSpan_mono ?_ ?_ (H.right_mem hb (s := s) (r := q) (by omega) (k + 1) n a b c d c' d')
      · push_cast; omega
      · omega
    · rw [SetLike.mem_coe, Submodule.mem_comap, comm_formula, prod_vac_nonneg _ _ (Int.natCast_nonneg n), map_zero,
        zero_add]
      refine finiteSum_mem _ fun j => Submodule.smul_mem _ _ ?_
      refine wtSpan_mono ?_ ?_ (hb.prod_mem (by omega) (H.mem_one j s a b c d) (vac_mem_wtSpan (d := 0) le_rfl) _)
      · push_cast; omega
      · omega
  exact h1 hy

/-! ### The induction step -/

/-- The product of `uₛ` with the image of `u_r` under a zero mode of `u₁`: only the terms with `u_{r+1}` are not covered
by the bound `Δ`. -/
theorem act_right (hb : WtBound R (matGen u) matWt Δ) {s r : ℕ} (hsr : s + r + 2 ≤ Δ) {a b : I} (hab : a ≠ b) (n : ℕ)
    (p q c d : I) :
    prod (𝕜 := R) (n : ℤ) (u s p q) (prod (𝕜 := R) 0 (u 1 a b) (u r c d)) -
        (dl R c b • prod (𝕜 := R) (n : ℤ) (u s p q) (u (r + 1) a d) -
          dl R a d • prod (𝕜 := R) (n : ℤ) (u s p q) (u (r + 1) c b)) ∈
      matSpan R u ((s : ℤ) + r + 2 - n) (s + r + 2) := by
  have h1 := wtSpan_mono le_rfl (Nat.le_succ _) (H.low_right hb (s := s) (r := r) (by omega) n p q
    (H.two_zero a b hab r c d))
  have h2 := wtSpan_mono le_rfl (Nat.le_succ _) (T_right_mem hb hsr n p q a d)
  have h3 : ∀ x y x' y' : I, prod (𝕜 := R) (n : ℤ) (u s p q) (prod (𝕜 := R) (-1) (u 0 x y) (u r x' y')) ∈
      matSpan R u ((s : ℤ) + r + 2 - n) (s + r + 2) := fun x y x' y' => by
    have := H.right_mem hb hsr 0 n p q x y x' y'
    rw [Nat.cast_zero, sub_zero, add_zero] at this
    exact this
  have h4 := add_mem h1 (add_mem (Submodule.neg_mem _ (Submodule.smul_mem _ (t * dl R c b) h2))
    (Submodule.smul_mem _ h (sub_mem (h3 c b a d) (h3 a d c b))))
  refine (congrArg (· ∈ matSpan R u ((s : ℤ) + r + 2 - n) (s + r + 2)) ?_).mp h4
  simp only [map_sub, map_add, map_smul]
  abel

/-- A zero mode of `u₀` in front of `uₛ`, if the products of `uₛ^{ab}` with all entries of `u_r` are words. -/
theorem zero_left {s r : ℕ} {a b : I} (hod : ∀ (n : ℕ) (c d : I),
      prod (𝕜 := R) (n : ℤ) (u s a b) (u r c d) ∈ matSpan R u ((s : ℤ) + r + 1 - n) Δ) (n : ℕ) (x y c d : I) :
    prod (𝕜 := R) (n : ℤ) (prod (𝕜 := R) 0 (u 0 x y) (u s a b)) (u r c d) ∈
      matSpan R u ((s : ℤ) + r + 1 - n) Δ := by
  have h1 := H.zero_mode_mem x y (hod n c d)
  rw [prod_zero_leibniz, H.one_zero r x y c d, map_sub, map_smul, map_smul] at h1
  have h2 := sub_mem h1 (sub_mem (Submodule.smul_mem _ (dl R c y) (hod n x d))
    (Submodule.smul_mem _ (dl R x d) (hod n c y)))
  rwa [add_sub_cancel_right] at h2

/-- The difference of two diagonal entries is the image of an entry off the diagonal. -/
theorem diag_sub (s : ℕ) (a b : I) : prod (𝕜 := R) 0 (u 0 a b) (u s b a) = u s a a - u s b b := by
  rw [H.one_zero, dl_self, dl_self, one_smul, one_smul]

/-- **Entries off the diagonal in the first factor.** If the singular products of all pairs of total weight at most `Δ`
are words, then so are the products `uₛ^{ab}₍ₙ₎u_r`, `a ≠ b`, of total weight `s + r + 2 = Δ + 1`.

Induction on `s`: `2uₛ₊₁^{ab}` is the image of `uₛ^{bb} - uₛ^{aa}` under the zero mode of `u₁^{ab}`, up to words in
fields of smaller weight. This zero mode is a derivation of all products. -/
theorem off_diag (hb : WtBound R (matGen u) matWt Δ) {s : ℕ} : ∀ {r : ℕ}, s + r + 1 = Δ → ∀ {a b : I}, a ≠ b →
    ∀ (n : ℕ) (c d : I), prod (𝕜 := R) (n : ℤ) (u s a b) (u r c d) ∈ matSpan R u ((s : ℤ) + r + 1 - n) Δ := by
  induction s with
  | zero =>
    intro r hr a b _ n c d
    exact wtSpan_mono (by push_cast; omega) (by omega) (H.one_mem n r a b c d)
  | succ s ih =>
    intro r hr a b hab n c d
    have hsr : s + r + 2 ≤ Δ := by omega
    -- the products with the difference of two diagonal entries, for the next field
    have hd : ∀ x y : I, prod (𝕜 := R) (n : ℤ) (u s b b) (u (r + 1) x y) -
        prod (𝕜 := R) (n : ℤ) (u s a a) (u (r + 1) x y) ∈ matSpan R u ((s : ℤ) + r + 2 - n) Δ := fun x y => by
      have h1 := H.zero_left (ih (r := r + 1) (by omega) (Ne.symm hab.symm)) n b a x y
      rw [H.diag_sub, map_sub, LinearMap.sub_apply] at h1
      exact wtSpan_mono (by push_cast; omega) le_rfl h1
    -- the zero mode of `u₁^{ab}` on the right factor
    have h1 : prod (𝕜 := R) (n : ℤ) (u s b b - u s a a) (prod (𝕜 := R) 0 (u 1 a b) (u r c d)) ∈
        matSpan R u ((s : ℤ) + r + 2 - n) Δ := by
      have e1 := sub_mem (wtSpan_mono le_rfl hsr (H.act_right hb hsr hab n b b c d))
        (wtSpan_mono le_rfl hsr (H.act_right hb hsr hab n a a c d))
      have e2 := add_mem e1 (sub_mem (Submodule.smul_mem _ (dl R c b) (hd a d))
        (Submodule.smul_mem _ (dl R a d) (hd c b)))
      refine (congrArg (· ∈ matSpan R u ((s : ℤ) + r + 2 - n) Δ) ?_).mp e2
      rw [map_sub, LinearMap.sub_apply]
      module
    -- the zero mode of `u₁^{ab}` on the product
    have h2 : prod (𝕜 := R) 0 (u 1 a b) (prod (𝕜 := R) (n : ℤ) (u s b b - u s a a) (u r c d)) ∈
        matSpan R u ((s : ℤ) + r + 2 - n) Δ := by
      rw [map_sub (prod (𝕜 := R) (n : ℤ)), LinearMap.sub_apply]
      exact wtSpan_mono (by omega) (by omega) (H.two_act hb hab (d := s + r + 1) (by omega)
        (sub_mem (pole hb hsr n b b c d) (pole hb hsr n a a c d)))
    rw [prod_zero_leibniz] at h2
    have h3 := sub_mem h2 h1
    rw [add_sub_cancel_right] at h3
    -- the words with fields of smaller weight
    have h4 := wtSpan_mono le_rfl (by omega : s + r + 1 ≤ Δ) (T_left_mem hb hsr n a b c d)
    have h5 : ∀ x y x' y' : I, prod (𝕜 := R) (n : ℤ) (prod (𝕜 := R) (-1) (u 0 x y) (u s x' y')) (u r c d) ∈
        matSpan R u ((s : ℤ) + r + 2 - n) Δ := fun x y x' y' => by
      have := wtSpan_mono le_rfl hsr (H.left_mem hb hsr 0 n x y x' y' c d)
      rw [Nat.cast_zero, sub_zero, add_zero] at this
      exact this
    have h6 := wtSpan_mono le_rfl (by omega : s + r + 1 ≤ Δ) (H.low_left hb (s := s) (r := r) (by omega) n c d
      (sub_mem (H.two_zero a b hab s b b) (H.two_zero a b hab s a a)))
    refine mem_of_natCast_smul_mem (R := R) (n := 2) two_ne_zero ?_
    have h7 := add_mem (sub_mem (add_mem h3 (Submodule.smul_mem _ t h4)) (Submodule.smul_mem _ h
      (add_mem (sub_mem (sub_mem (h5 b b a b) (h5 a b b b)) (h5 a b a a)) (h5 a a a b)))) (Submodule.neg_mem _ h6)
    refine wtSpan_mono (by push_cast; omega) le_rfl
      ((congrArg (· ∈ matSpan R u ((s : ℤ) + r + 2 - n) Δ) ?_).mp h7)
    rw [dl_self, dl_self, dl_ne hab]
    simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply]
    push_cast
    module

omit [DecidableEq I] H in
/-- Skew-symmetry: bounds for the products `y₍ₘ₎x` give bounds for `x₍ₙ₎y`. -/
theorem skew_mem {x y : V} {w : ℤ} {d : ℕ} (hyx : ∀ m : ℕ, prod (𝕜 := R) (m : ℤ) y x ∈ matSpan R u (w - m) d) (n : ℕ) :
    prod (𝕜 := R) (n : ℤ) x y ∈ matSpan R u (w - n) d := by
  rw [skew_formula]
  refine finiteSum_mem _ fun j => Submodule.smul_mem _ _ ?_
  have h1 := iter_T_mem_wtSpan j (hyx (n + j))
  rw [Nat.cast_add] at h1
  exact wtSpan_mono (by omega) le_rfl h1

/-- An entry of `uₛ` off the diagonal and a product `u₀u_r` of total weight `Δ + 2`. -/
theorem off_right (hb : WtBound R (matGen u) matWt Δ) {s r : ℕ} (hr : s + r + 1 = Δ) {a b : I} (hab : a ≠ b) (n : ℕ)
    (x y c d : I) :
    prod (𝕜 := R) ((n + 1 : ℕ) : ℤ) (u s a b) (prod (𝕜 := R) (-1) (u 0 x y) (u r c d)) ∈
      matSpan R u ((s : ℤ) + r + 1 - n) Δ := by
  rw [comm_formula]
  refine add_mem ?_ (finiteSum_mem _ fun j => Submodule.smul_mem _ _ ?_)
  · have h1 := wtSpan_le_weight (d' := s + r) (by push_cast; omega) (H.off_diag hb hr hab (n + 1) c d)
    refine wtSpan_mono ?_ ?_ (create (R := R) (u := u) (s := 0) x y (by omega) h1)
    · push_cast; omega
    · omega
  · have h1 := hb.prod_mem (by omega) (H.mem_one_low j s a b x y)
      (gen_mem (R := R) (u := u) (s := r) c d le_rfl le_rfl) (((n + 1 : ℕ) : ℤ) + -1 - j)
    rw [map_add, LinearMap.add_apply] at h1
    have h2 := wtSpan_mono (w' := (s : ℤ) + r + 1 - n) (d' := Δ) (by push_cast; omega) (by omega) h1
    rcases j with _ | j
    · rw [ite_eq_left rfl] at h2
      have h3 := H.zero_left (H.off_diag hb hr hab) n x y c d
      rw [show ((n + 1 : ℕ) : ℤ) + -1 - ((0 : ℕ) : ℤ) = n by push_cast; ring] at h2 ⊢
      have h4 := sub_mem h2 h3
      rwa [add_sub_cancel_right] at h4
    · rw [ite_eq_right (by omega), map_zero, LinearMap.zero_apply, add_zero] at h2
      exact h2

/-- The zero mode of `u₁^{ab}` on `uₛ^{ba}`, multiplied with the trace of the block `{a, b}` of `u_r`. -/
theorem two_off (hb : WtBound R (matGen u) matWt Δ) {s r : ℕ} (hr : s + r + 1 = Δ) {a b : I} (hab : a ≠ b) (n : ℕ) :
    prod (𝕜 := R) ((n + 1 : ℕ) : ℤ) (prod (𝕜 := R) 0 (u 1 a b) (u s b a)) (u r a a + u r b b) ∈
      matSpan R u ((s : ℤ) + r + 1 - n) Δ := by
  have h1 : prod (𝕜 := R) 0 (u 1 a b) (prod (𝕜 := R) ((n + 1 : ℕ) : ℤ) (u s b a) (u r a a + u r b b)) ∈
      matSpan R u ((s : ℤ) + r + 1 - n) Δ := by
    have e1 := wtSpan_le_weight (d' := s + r) (by push_cast; omega)
      (add_mem (H.off_diag hb hr hab.symm (n + 1) a a) (H.off_diag hb hr hab.symm (n + 1) b b))
    rw [← map_add] at e1
    exact wtSpan_mono (by push_cast; omega) (by omega) (H.two_act hb hab (by omega) e1)
  have h2 : prod (𝕜 := R) ((n + 1 : ℕ) : ℤ) (u s b a) (prod (𝕜 := R) 0 (u 1 a b) (u r a a + u r b b)) ∈
      matSpan R u ((s : ℤ) + r + 1 - n) Δ := by
    have e1 := wtSpan_mono (w' := (s : ℤ) + r + 1 - n) (d' := Δ) (by push_cast; omega) (by omega)
      (H.low_right hb (s := s) (r := r) (by omega) (n + 1) b a
        (add_mem (H.two_zero a b hab r a a) (H.two_zero a b hab r b b)))
    have e2 : prod (𝕜 := R) ((n + 1 : ℕ) : ℤ) (u s b a) (T (𝕜 := R) (u r a b)) ∈
        matSpan R u ((s : ℤ) + r + 1 - n) Δ := by
      rw [prod_T_right, show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring]
      exact add_mem (wtSpan_mono (by push_cast; omega) le_rfl (T_mem_wtSpan (H.off_diag hb hr hab.symm (n + 1) a b)))
        (Submodule.smul_mem _ _ (H.off_diag hb hr hab.symm n a b))
    have e3 := H.off_right hb hr hab.symm n
    have e4 := add_mem (sub_mem e1 (Submodule.smul_mem _ t e2)) (Submodule.smul_mem _ h
      (sub_mem (add_mem (sub_mem (e3 a b a a) (e3 a a a b)) (e3 b b a b)) (e3 a b b b)))
    refine (congrArg (· ∈ matSpan R u ((s : ℤ) + r + 1 - n) Δ) ?_).mp e4
    rw [dl_self, dl_self, dl_ne hab]
    simp only [map_sub, map_add, map_smul]
    module
  rw [prod_zero_leibniz] at h1
  have h3 := sub_mem h1 h2
  rwa [add_sub_cancel_right] at h3

/-- **Traces of blocks.** The product of the traces of the block `{a, b}` in both factors. The derivative of the trace
of `uₛ`, multiplied by `-t`, is the sum of the images of `uₛ^{ba}` and `uₛ^{ab}` under the zero modes of `u₁^{ab}` and
`u₁^{ba}`, up to words with derivatives of `u₀`. -/
theorem trace_mem (hb : WtBound R (matGen u) matWt Δ)
    (hsat : ∀ (w : ℤ) (z : V), t • z ∈ matSpan R u w Δ → z ∈ matSpan R u w Δ) {s r : ℕ} (hr : s + r + 1 = Δ) {a b : I}
    (hab : a ≠ b) (n : ℕ) :
    prod (𝕜 := R) (n : ℤ) (u s a a + u s b b) (u r a a + u r b b) ∈ matSpan R u ((s : ℤ) + r + 1 - n) Δ := by
  have h1 := H.two_off hb hr hab n
  have h2 := H.two_off hb hr hab.symm n
  rw [add_comm (u r b b)] at h2
  have h0 := add_mem (H.two_zero a b hab s b a) (H.two_zero b a hab.symm s a b)
  have h3 := wtSpan_mono (w' := (s : ℤ) + r + 1 - n) (d' := Δ) (by push_cast; omega) (by omega)
    (add_mem (H.low_left hb (s := s) (r := r) (by omega) (n + 1) a a h0)
      (H.low_left hb (s := s) (r := r) (by omega) (n + 1) b b h0))
  rw [← map_add] at h3
  have h4 := sub_mem (add_mem h1 h2) h3
  refine hsat _ _ (mem_of_natCast_smul_mem (R := R) (n := n + 1) (Nat.succ_ne_zero n) ?_)
  have e : prod (𝕜 := R) ((n + 1 : ℕ) : ℤ) (T (𝕜 := R) (u s a a + u s b b)) (u r a a + u r b b) =
      -((n + 1 : ℕ) : R) • prod (𝕜 := R) (n : ℤ) (u s a a + u s b b) (u r a a + u r b b) := by
    rw [prod_T_left, show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring, Int.cast_natCast]
  refine (congrArg (· ∈ matSpan R u ((s : ℤ) + r + 1 - n) Δ) ?_).mp h4
  rw [smul_comm, ← neg_neg (((n + 1 : ℕ) : R) • _), ← neg_smul, ← e, dl_self, dl_self]
  simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply]
  module

/-- **The induction step**: from the pairs of total weight at most `Δ` to those of total weight `Δ + 1`. -/
theorem step [Nontrivial I] (hb : WtBound R (matGen u) matWt Δ)
    (hsat : ∀ (w : ℤ) (z : V), t • z ∈ matSpan R u w Δ → z ∈ matSpan R u w Δ) :
    WtBound R (matGen u) matWt (Δ + 1) where
  pos _ := Nat.succ_pos _
  pole := by
    rintro ⟨s, a, b⟩ ⟨r, c, d⟩ n hsr
    by_cases hlt : matWt (s, a, b) + matWt (r, c, d) ≤ Δ
    · exact hb.pole _ _ n hlt
    simp only [matWt] at hsr hlt ⊢
    have hr : s + r + 1 = Δ := by omega
    suffices h : prod (𝕜 := R) (n : ℤ) (u s a b) (u r c d) ∈ matSpan R u ((s : ℤ) + r + 1 - n) Δ from
      wtSpan_mono (by push_cast; omega) (by omega) h
    by_cases hab : a ≠ b
    · exact H.off_diag hb hr hab n c d
    obtain rfl : a = b := not_not.mp hab
    by_cases hcd : c ≠ d
    · refine skew_mem (fun m => ?_) n
      exact wtSpan_mono (by omega) le_rfl (H.off_diag hb (s := r) (r := s) (by omega) hcd m a a)
    obtain rfl : c = d := not_not.mp hcd
    obtain ⟨x, y, hxy⟩ := exists_pair_ne I
    -- diagonal entries of `uₛ` may be exchanged
    have h1 : ∀ (s r : ℕ), s + r + 1 = Δ → ∀ (p q e : I) (m : ℕ), prod (𝕜 := R) (m : ℤ) (u s p p) (u r e e) -
        prod (𝕜 := R) (m : ℤ) (u s q q) (u r e e) ∈ matSpan R u ((s : ℤ) + r + 1 - m) Δ := by
      intro s r hr p q e m
      by_cases hpq : p = q
      · rw [hpq, sub_self]; exact zero_mem _
      · have h2 := H.zero_left (H.off_diag hb hr (Ne.symm hpq)) m p q e e
        rwa [H.diag_sub, map_sub, LinearMap.sub_apply] at h2
    -- and those of `u_r`
    have h2 : ∀ p q e : I, prod (𝕜 := R) (n : ℤ) (u s e e) (u r p p) - prod (𝕜 := R) (n : ℤ) (u s e e) (u r q q) ∈
        matSpan R u ((s : ℤ) + r + 1 - n) Δ := fun p q e => by
      rw [← map_sub]
      refine skew_mem (fun m => ?_) n
      rw [map_sub, LinearMap.sub_apply]
      exact wtSpan_mono (by omega) le_rfl (h1 r s (by omega) p q e m)
    have h3 := H.trace_mem hb hsat hr hxy n
    refine mem_of_natCast_smul_mem (R := R) (n := 4) four_ne_zero ?_
    have h4 := add_mem h3 (add_mem (add_mem (add_mem (h1 s r hr a x x n) (h1 s r hr a x y n))
      (add_mem (h1 s r hr a y x n) (h1 s r hr a y y n)))
      (add_mem (Submodule.smul_mem _ (2 : R) (h2 c x a)) (Submodule.smul_mem _ (2 : R) (h2 c y a))))
    refine (congrArg (· ∈ matSpan R u ((s : ℤ) + r + 1 - n) Δ) ?_).mp h4
    simp only [map_add, LinearMap.add_apply]
    push_cast
    module

/-- **Closure theorem.** Let `I` have at least two elements, and suppose that the fields `u₀, u₁, u₂, …` have the
operator products `SpinTwoData t h` of the fields of weight one and two with all fields. Suppose also that `t • z` is a
combination of ordered words of bounded weight only if `z` is, for example that `t` is invertible. Then all singular
products `uₛ₍ₙ₎u_r` are combinations of words in the derivatives of the fields, of at most the expected weight. -/
theorem wtBound [Nontrivial I] {can : List ((ℕ × I × I) × ℕ) → List ((ℕ × I × I) × ℕ)} (hcan : ∀ l, (can l).Perm l)
    (hsat : ∀ (w : ℤ) (d : ℕ) (z : V), t • z ∈ sortedSpan R (matGen u) matWt can w d →
      z ∈ sortedSpan R (matGen u) matWt can w d) (Δ : ℕ) : WtBound R (matGen u) matWt Δ := by
  induction Δ with
  | zero => exact ⟨fun _ => Nat.succ_pos _, fun i j n hij => absurd hij (by simp [matWt])⟩
  | succ Δ ih =>
    exact H.step ih fun w z hz => sortedSpan_le hcan (hsat w Δ z (ih.le_sorted hcan le_rfl hz))

/-- The closure theorem for an invertible parameter `t`. -/
theorem wtBound_of_isUnit [Nontrivial I] (ht : IsUnit t) (Δ : ℕ) : WtBound R (matGen u) matWt Δ :=
  H.wtBound (can := id) (fun _ => List.Perm.refl _) (fun w d z hz => by
    obtain ⟨t', rfl⟩ := ht
    have h1 := Submodule.smul_mem _ (↑t'⁻¹ : R) hz
    rwa [smul_smul, Units.inv_mul, one_smul] at h1) Δ

end SpinTwoData

end RectangularW
