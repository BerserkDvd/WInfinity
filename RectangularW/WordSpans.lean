module

public import RectangularW.MatrixWords
public import VertexAlgebraTools.Basic.WeightedWords

/-!
# The words of bounded weight in the entries of matrices of fields

Let `u₀, u₁, u₂, …` be matrices of vectors of a vertex superalgebra with rows and columns in a set `I`. The field `uₛ`
has the weight `s + 1`. This file fixes the names for two spaces of words, and has the lemmas on them that need no
condition on the operator products and no signs.

* `matSpan R u w d`: the words of weight at most `w` for which the sum of the weights of the letters, without their
  derivatives, is at most `d`. If this holds for the singular products of all pairs of fields up to a total weight
  (`WtBound`), it holds for products with derivatives, too (`SpinTwoData.T_right_mem`, `SpinTwoData.T_left_mem`).
* `lowSpan R u s`: the words of weight `s + 2` in `u₀` and one other field that contain a derivative of `u₀`. These
  words are not made explicit in the hypotheses of the closure theorems `RectangularW.SpinTwoData.wtBound` and
  `RectangularW.Super.SpinTwoData.wtBound`.
* `lt_of_listDeg_le`: the letters of an ordered word of bounded weight.
* `wordWt_ordered`: the weight of an ordered word is the weight of the monomial.
* `modeWord_mapLetter`: a word in the letters with other matrix indices.
* `mem_span_image_of_smul_mem`: division by a common factor of the coefficients in a space that is spanned by some
  vectors.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra

/-- **Division by a common factor.** Let `e z` be a combination of the vectors `v m`, `m ∈ T`. If the coefficients of
every such combination are divisible by `e`, and `e` is not a zero divisor on `M`, then `z` is a combination of the
vectors `v m`, `m ∈ T`. -/
theorem mem_span_image_of_smul_mem {A M ι : Type*} [CommRing A] [AddCommGroup M] [Module A M] {e : A}
    (he : ∀ x : M, e • x = 0 → x = 0) {v : ι → M} {T : Set ι} (hdvd : ∀ (l : ι →₀ A) (z : M), ↑l.support ⊆ T →
      e • z = Finsupp.linearCombination A v l → ∀ m ∈ l.support, e ∣ l m)
    {z : M} (hz : e • z ∈ Submodule.span A (v '' T)) : z ∈ Submodule.span A (v '' T) := by
  obtain ⟨l, hl, hlz⟩ := (Finsupp.mem_span_image_iff_linearCombination _).mp hz
  choose! q hq using hdvd l z ((Finsupp.mem_supported _ _).mp hl) hlz.symm
  -- `z` is the combination of the same vectors with the quotients
  have h : z = ∑ m ∈ l.support, q m • v m := by
    refine sub_eq_zero.mp (he _ ?_)
    rw [smul_sub, ← hlz, Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum, sub_eq_zero]
    exact Finset.sum_congr rfl fun m hm => by rw [smul_smul, ← hq m hm]
  rw [h]
  exact Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, hl hm, rfl⟩)

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V] {I : Type*}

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

namespace SpinTwoData

variable {u : ℕ → I → I → V} {Δ : ℕ}

/-- The matrix entries of `uₛ` are words of weight `s + 1`. -/
theorem gen_mem {s d : ℕ} {w : ℤ} (a b : I) (hw : (s : ℤ) + 1 ≤ w) (hd : s + 1 ≤ d) : u s a b ∈ matSpan R u w d :=
  gen_mem_wtSpan (R := R) (g := matGen u) (wt := matWt) (s, a, b) (by simpa [matWt] using hw) hd

/-- A creation operator of the field `uₛ`. -/
theorem create {s d : ℕ} {w : ℤ} (a b : I) {n : ℤ} (hn : n < 0) {x : V} (hx : x ∈ matSpan R u w d) :
    prod (𝕜 := R) n (u s a b) x ∈ matSpan R u ((s : ℤ) + 1 + w - n - 1) (s + 1 + d) := by
  refine wtSpan_mono ?_ le_rfl (creation_mem_wtSpan (R := R) (g := matGen u) (wt := matWt) (s, a, b) hn hx)
  simp [matWt]

/-- The condition on the pairs of the total weight at most `Δ`. -/
theorem pole (hb : WtBound R (matGen u) matWt Δ) {s r : ℕ} (hsr : s + r + 2 ≤ Δ) (n : ℕ) (a b c d : I) :
    prod (𝕜 := R) (n : ℤ) (u s a b) (u r c d) ∈ matSpan R u ((s : ℤ) + r + 1 - n) (s + r + 1) := by
  have h1 := hb.pole (s, a, b) (r, c, d) n (by simp only [matWt]; omega)
  refine wtSpan_mono ?_ ?_ h1 <;> simp only [matWt] <;> push_cast <;> omega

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

/-- Products with a derivative on the left. -/
theorem T_left_mem (hb : WtBound R (matGen u) matWt Δ) {s r : ℕ} (hsr : s + r + 2 ≤ Δ) (n : ℕ) (a b c d : I) :
    prod (𝕜 := R) (n : ℤ) (T (𝕜 := R) (u s a b)) (u r c d) ∈ matSpan R u ((s : ℤ) + r + 2 - n) (s + r + 1) := by
  rw [prod_T_left]
  rcases n with _ | n
  · rw [Nat.cast_zero, Int.cast_zero, neg_zero, zero_smul]; exact zero_mem _
  · refine Submodule.smul_mem _ _ ?_
    rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring]
    exact wtSpan_mono (by push_cast; omega) le_rfl (pole hb hsr n a b c d)

end SpinTwoData

/-- The weight of every letter is at most the sum of the weights. -/
theorem lt_of_listDeg_le {I : Type*} {m : Multiset (MatLetter I)} {L : ℕ} (hm : listDeg matWt (ordered m) ≤ L)
    {p : MatLetter I} (hp : p ∈ m) : p.1.1 < L := by
  have h1 : p ∈ ordered m := by rw [← Multiset.mem_coe, coe_ordered]; exact hp
  have h2 : matWt p.1 ≤ listDeg matWt (ordered m) :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem h1)
  simp only [matWt] at h2
  omega

/-- The weight of a monomial is the weight of its ordered word. -/
theorem wordWt_ordered {I : Type*} (m : MatMonomial I) : wordWt matWt (ordered m) = monWeight m := by
  conv_rhs => rw [← coe_ordered m]
  rfl

/-- A word in the letters with changed indices is a word in the matrices with the entries `uₛ^{f(a)g(b)}`. -/
theorem modeWord_mapLetter {J : Type*} (u : ℕ → I → I → V) (f g : J → I) (l : List (MatLetter J)) :
    modeWord R (matGen u) (l.map (mapLetter f g)) = modeWord R (matGen fun s a b => u s (f a) (g b)) l := by
  rw [modeWord, List.foldr_map]
  rfl

end RectangularW
