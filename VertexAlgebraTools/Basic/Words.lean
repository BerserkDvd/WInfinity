module

public import VertexAlgebraTools.Basic.EvenAlgebras

/-!
# Creation words and strong generation

Let `g : ι → V` be a family in a vertex superalgebra. A *creation word* is `g i₁ ₍₋₁₋ᵣ₁₎ (g i₂ ₍₋₁₋ᵣ₂₎ (⋯ |0⟩))`
(`modeWord`). Assign a positive degree to every generator and filter the span of the creation words by the total degree
(`wordSpan`). Now let `V` be an algebra without odd vectors, and suppose that every singular product `g i ₍ₙ₎ g j`,
`n ≥ 0`, lies in the part of degree at most `deg i + deg j - 1` (`PoleBound`). Then

* the span of the creation words is closed under all products (`PoleBound.prod_mem`), and
* two adjacent letters can be exchanged up to words of smaller degree, so every word is a combination of words in any
  chosen order (`PoleBound.wordSpan_le_sorted`).

The base ring is any commutative `ℚ`-algebra. No basis and no grading is needed. For generators that can be odd see
`VertexAlgebraTools.Basic.WeightedWords`.

If the words span the vertex superalgebra (`allWords R g = ⊤`), then a homomorphism is determined by its values on the
`g i` (`IsVertexHom.ext_of_words`). It preserves the parity, if every `g i` is even or odd and its image has the same
parity (`IsVertexHom.map_proj_of_words`). A semilinear map that preserves the vacuum and intertwines the modes of the
`g i` with the modes of vectors `g' i` is a homomorphism, if `g i` and `g' i` are both even or both odd, for every `i`
(`isVertexHom_of_modes_of_homogeneous`). For algebras without odd vectors this is no condition (`isVertexHom_of_modes`).

*Sources.* `PoleBound.prod_mem` and `PoleBound.wordSpan_le_sorted` are contained in Theorems 4.6 and 4.8 of H. Li,
*Vertex algebras and vertex Poisson algebras*, arXiv:math/0209310v2, and in Lemmas 6.5 and 6.6 of A. De Sole and V. Kac,
*Freely generated vertex algebras and non-linear Lie conformal algebras*, arXiv:math-ph/0312042. For vertex operator
algebras the order of the letters is treated in Theorem 3.10 of M. Karel and H. Li, arXiv:math/9807111.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

/-! ### Words in a vertex superalgebra -/

section Words

variable {R V ι : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]
  [VertexSuperAlgebra R V]

variable (R) in
/-- The creation word `g i₁ ₍₋₁₋ᵣ₁₎ (g i₂ ₍₋₁₋ᵣ₂₎ (⋯ |0⟩))` of a list of pairs `(i, r)`. -/
def modeWord (g : ι → V) (l : List (ι × ℕ)) : V :=
  l.foldr (fun p acc => prod (𝕜 := R) (-1 - (p.2 : ℤ)) (g p.1) acc) (vac (𝕜 := R))

@[simp] theorem modeWord_nil (g : ι → V) : modeWord R g [] = vac (𝕜 := R) := rfl

@[simp] theorem modeWord_cons (g : ι → V) (p : ι × ℕ) (l : List (ι × ℕ)) :
    modeWord R g (p :: l) = prod (𝕜 := R) (-1 - (p.2 : ℤ)) (g p.1) (modeWord R g l) := rfl

variable (R) in
/-- The word with divided powers removed: `(Tʳ¹ g i₁)₍₋₁₎ ((Tʳ² g i₂)₍₋₁₎ (⋯ |0⟩))`. -/
def derivWord (g : ι → V) (l : List (ι × ℕ)) : V :=
  l.foldr (fun p acc => prod (𝕜 := R) (-1) (((T (𝕜 := R))^[p.2]) (g p.1)) acc) (vac (𝕜 := R))

@[simp] theorem derivWord_nil (g : ι → V) : derivWord R g [] = vac (𝕜 := R) := rfl

@[simp] theorem derivWord_cons (g : ι → V) (p : ι × ℕ) (l : List (ι × ℕ)) :
    derivWord R g (p :: l) =
      prod (𝕜 := R) (-1) (((T (𝕜 := R))^[p.2]) (g p.1)) (derivWord R g l) := rfl

/-- The product of factorials that relates the two normalizations of words. -/
def wordFactorial (l : List (ι × ℕ)) : ℕ := (l.map fun p => p.2.factorial).prod

theorem derivWord_eq (g : ι → V) (l : List (ι × ℕ)) :
    derivWord R g l = (wordFactorial l : R) • modeWord R g l := by
  induction l with
  | nil => simp [wordFactorial]
  | cons p l ih =>
    rw [derivWord_cons, ih, prod_neg_one_iter_T, map_smul, modeWord_cons, smul_smul]
    congr 1
    simp [wordFactorial]

theorem modeWord_eq (g : ι → V) (l : List (ι × ℕ)) :
    modeWord R g l = algebraMap ℚ R ((wordFactorial l : ℚ)⁻¹) • derivWord R g l := by
  have h : (wordFactorial l : ℚ) ≠ 0 := by
    have : wordFactorial l ≠ 0 := by
      refine List.prod_ne_zero fun h => ?_
      obtain ⟨p, _, hp⟩ := List.mem_map.mp h
      exact Nat.factorial_ne_zero _ hp
    exact_mod_cast this
  rw [derivWord_eq, smul_smul, ← map_natCast (algebraMap ℚ R), ← map_mul, inv_mul_cancel₀ h,
    map_one, one_smul]

/-- Rescaling the generators rescales a word by the product of the factors. -/
theorem derivWord_smul (c : ι → R) (g : ι → V) (l : List (ι × ℕ)) :
    derivWord R (fun i => c i • g i) l = (l.map fun p => c p.1).prod • derivWord R g l := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hT : ∀ r : ℕ, ((T (𝕜 := R))^[r]) (c p.1 • g p.1) = c p.1 • ((T (𝕜 := R))^[r]) (g p.1) := by
      intro r
      induction r with
      | zero => rfl
      | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul]
    rw [derivWord_cons, derivWord_cons, hT, ih, map_smul, map_smul, LinearMap.smul_apply,
      List.map_cons, List.prod_cons, smul_smul, mul_comm]

/-- Total degree of a list of letters. -/
def listDeg (deg : ι → ℕ) (l : List (ι × ℕ)) : ℕ := (l.map fun p => deg p.1).sum

@[simp] theorem listDeg_nil (deg : ι → ℕ) : listDeg deg [] = 0 := rfl

@[simp] theorem listDeg_cons (deg : ι → ℕ) (p : ι × ℕ) (l : List (ι × ℕ)) :
    listDeg deg (p :: l) = deg p.1 + listDeg deg l := by simp [listDeg]

theorem listDeg_perm (deg : ι → ℕ) {l l' : List (ι × ℕ)} (h : l.Perm l') :
    listDeg deg l = listDeg deg l' := (h.map _).sum_eq

variable (R) in
/-- The span of the creation words of degree at most `d`. -/
def wordSpan (g : ι → V) (deg : ι → ℕ) (d : ℕ) : Submodule R V :=
  Submodule.span R {x | ∃ l, listDeg deg l ≤ d ∧ x = modeWord R g l}

section WordSpan

variable {g : ι → V} {deg : ι → ℕ} {d e : ℕ}

theorem modeWord_mem {l : List (ι × ℕ)} (h : listDeg deg l ≤ d) :
    modeWord R g l ∈ wordSpan R g deg d := Submodule.subset_span ⟨l, h, rfl⟩

theorem derivWord_mem {l : List (ι × ℕ)} (h : listDeg deg l ≤ d) :
    derivWord R g l ∈ wordSpan R g deg d := by
  rw [derivWord_eq]
  exact Submodule.smul_mem _ _ (modeWord_mem h)

theorem vac_mem_wordSpan : vac (𝕜 := R) ∈ wordSpan R g deg d :=
  modeWord_mem (l := []) (Nat.zero_le d)

theorem gen_mem_wordSpan (i : ι) (h : deg i ≤ d) : g i ∈ wordSpan R g deg d := by
  have h1 := modeWord_mem (R := R) (g := g) (deg := deg) (d := d) (l := [(i, 0)])
    (by simpa [listDeg] using h)
  rwa [modeWord_cons, modeWord_nil, Nat.cast_zero, sub_zero, prod_vac_neg_one] at h1

theorem wordSpan_mono (h : d ≤ e) : wordSpan R g deg d ≤ wordSpan R g deg e :=
  Submodule.span_mono fun _ ⟨l, hl, hx⟩ => ⟨l, hl.trans h, hx⟩

theorem creation_mem (i : ι) {n : ℤ} (hn : n < 0) {x : V} (hx : x ∈ wordSpan R g deg d) :
    prod (𝕜 := R) n (g i) x ∈ wordSpan R g deg (deg i + d) := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = -1 - (r : ℤ) := ⟨(-1 - n).toNat, by omega⟩
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, hl, rfl⟩ := hy
    exact modeWord_mem (l := (i, r) :: l) (by rw [listDeg_cons]; exact Nat.add_le_add_left hl _)
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ c hy

end WordSpan

variable (R) in
/-- Generators of positive degree whose singular products have lower degree. -/
structure PoleBound (g : ι → V) (deg : ι → ℕ) : Prop where
  pos : ∀ i, 0 < deg i
  pole : ∀ (i j : ι) (n : ℕ),
    prod (𝕜 := R) (n : ℤ) (g i) (g j) ∈ wordSpan R g deg (deg i + deg j - 1)

variable {g : ι → V} {deg : ι → ℕ}

/-! ### The span of all words -/

variable (R) in
/-- The span of all creation words. -/
def allWords (g : ι → V) : Submodule R V := Submodule.span R (Set.range (modeWord R g))

theorem wordSpan_le_allWords (d : ℕ) : wordSpan R g deg d ≤ allWords R g :=
  Submodule.span_mono fun _ ⟨l, _, h⟩ => ⟨l, h.symm⟩

theorem exists_wordSpan (deg : ι → ℕ) {x : V} (hx : x ∈ allWords R g) :
    ∃ d, x ∈ wordSpan R g deg d := by
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨l, rfl⟩ := hy; exact ⟨listDeg deg l, modeWord_mem le_rfl⟩
  | zero => exact ⟨0, zero_mem _⟩
  | add y z _ _ hy hz =>
    obtain ⟨a, ha⟩ := hy
    obtain ⟨b, hb⟩ := hz
    exact ⟨max a b, add_mem (wordSpan_mono (le_max_left _ _) ha) (wordSpan_mono (le_max_right _ _) hb)⟩
  | smul c y _ hy => obtain ⟨a, ha⟩ := hy; exact ⟨a, Submodule.smul_mem _ c ha⟩

theorem gen_mem_allWords (g : ι → V) (i : ι) : g i ∈ allWords R g :=
  wordSpan_le_allWords (deg := fun _ => 0) 0 (gen_mem_wordSpan i le_rfl)

theorem vac_mem_allWords (g : ι → V) : vac (𝕜 := R) ∈ allWords R g :=
  Submodule.subset_span ⟨[], rfl⟩

theorem creation_mem_allWords (i : ι) (r : ℕ) {x : V} (hx : x ∈ allWords R g) :
    prod (𝕜 := R) (-1 - (r : ℤ)) (g i) x ∈ allWords R g := by
  obtain ⟨d, hd⟩ := exists_wordSpan (fun _ => 0) hx
  exact wordSpan_le_allWords _ (creation_mem i (by omega) hd)

/-- A subspace that contains the vacuum and is stable under creation modes contains all words. -/
theorem allWords_le {M : Submodule R V} (hvac : vac (𝕜 := R) ∈ M)
    (hmode : ∀ (i : ι) (r : ℕ) (x : V), x ∈ M → prod (𝕜 := R) (-1 - (r : ℤ)) (g i) x ∈ M) :
    allWords R g ≤ M := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨l, rfl⟩
  induction l with
  | nil => exact hvac
  | cons p l ih => exact hmode p.1 p.2 _ ih

end Words

/-! ### Products of words in an algebra without odd vectors -/

section Closure

variable {R V ι : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]
  {g : ι → V} {deg : ι → ℕ}

/-- Generators act with the expected degree on words, up to total degree `k`. -/
private def GenActs (g : ι → V) (deg : ι → ℕ) (k : ℕ) : Prop :=
  ∀ (i : ι) (n : ℤ) (e : ℕ) (x : V), x ∈ wordSpan R g deg e → deg i + e ≤ k →
    prod (𝕜 := R) n (g i) x ∈ wordSpan R g deg (deg i + e)

private theorem word_acts {k : ℕ} (h : GenActs (R := R) g deg k) (l : List (ι × ℕ)) :
    ∀ (n : ℤ) (e : ℕ) (x : V), x ∈ wordSpan R g deg e → listDeg deg l + e ≤ k →
      prod (𝕜 := R) n (modeWord R g l) x ∈ wordSpan R g deg (listDeg deg l + e) := by
  induction l with
  | nil =>
    intro n e x hx _
    rw [listDeg_nil, zero_add, modeWord_nil]
    by_cases hn : n = -1
    · rw [hn, vac_neg_one]; exact hx
    · rw [vac_prod_ne n x hn]; exact zero_mem _
  | cons p l ih =>
    intro n e x hx hk
    rw [listDeg_cons] at hk ⊢
    rw [modeWord_cons, iterate_formula]
    refine finiteSum_mem _ fun j => Submodule.smul_mem _ _ (sub_mem ?_ (Submodule.smul_mem _ _ ?_))
    · have h1 := creation_mem (R := R) (g := g) (deg := deg) p.1
        (n := -1 - (p.2 : ℤ) - j) (by omega) (ih (n + j) e x hx (by omega))
      rwa [← add_assoc] at h1
    · have h1 := ih (n + (-1 - (p.2 : ℤ)) - j) _ _ (h p.1 j e x hx (by omega)) (by omega)
      rwa [← add_assoc, add_comm (listDeg deg l)] at h1

private theorem span_acts {k : ℕ} (h : GenActs (R := R) g deg k) {d e : ℕ} (hk : d + e ≤ k)
    {z x : V} (hz : z ∈ wordSpan R g deg d) (hx : x ∈ wordSpan R g deg e) (n : ℤ) :
    prod (𝕜 := R) n z x ∈ wordSpan R g deg (d + e) := by
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, hl, rfl⟩ := hy
    exact wordSpan_mono (by omega) (word_acts h l n e x hx (by omega))
  | zero => rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add, LinearMap.add_apply]; exact add_mem hy hz
  | smul c y _ hy => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c hy

private theorem gen_acts (hb : PoleBound R g deg) (k : ℕ) : GenActs (R := R) g deg k := by
  induction k with
  | zero => intro i n e x _ hk; have := hb.pos i; omega
  | succ k ih =>
    have key : ∀ (i : ι) (l : List (ι × ℕ)) (n : ℤ), deg i + listDeg deg l ≤ k + 1 →
        prod (𝕜 := R) n (g i) (modeWord R g l) ∈ wordSpan R g deg (deg i + listDeg deg l) := by
      intro i l
      induction l with
      | nil =>
        intro n _
        by_cases hn : n < 0
        · exact creation_mem i hn vac_mem_wordSpan
        · rw [modeWord_nil, prod_vac_nonneg n _ (by omega)]; exact zero_mem _
      | cons p l ihl =>
        intro n hk
        by_cases hn : n < 0
        · exact creation_mem i hn (modeWord_mem le_rfl)
        · rw [listDeg_cons] at hk ⊢
          rw [modeWord_cons, comm_formula]
          refine add_mem ?_ (finiteSum_mem _ fun t => Submodule.smul_mem _ _ ?_)
          · have h1 := creation_mem (R := R) (g := g) (deg := deg) p.1
              (n := -1 - (p.2 : ℤ)) (by omega) (ihl n (by omega))
            rwa [← add_assoc, add_comm (deg p.1), add_assoc] at h1
          · have h1 := hb.pos i
            exact wordSpan_mono (by omega) (span_acts ih (by omega) (hb.pole i p.1 t)
              (modeWord_mem (R := R) (g := g) (l := l) le_rfl) _)
    intro i n e x hx hk
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨l, hl, rfl⟩ := hy
      exact wordSpan_mono (by omega) (key i l n (by omega))
    | zero => rw [map_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ c hy

/-- **Closure.** The span of creation words is closed under all products, with additive degree. -/
theorem PoleBound.prod_mem (hb : PoleBound R g deg) {d e : ℕ} {x y : V}
    (hx : x ∈ wordSpan R g deg d) (hy : y ∈ wordSpan R g deg e) (n : ℤ) :
    prod (𝕜 := R) n x y ∈ wordSpan R g deg (d + e) :=
  span_acts (gen_acts hb (d + e)) le_rfl hx hy n

/-- Adjacent letters may be exchanged modulo smaller degree. -/
theorem PoleBound.exchange (hb : PoleBound R g deg) (p q : ι × ℕ) (l : List (ι × ℕ)) :
    modeWord R g (p :: q :: l) - modeWord R g (q :: p :: l) ∈
      wordSpan R g deg (listDeg deg (p :: q :: l) - 1) := by
  rw [modeWord_cons, modeWord_cons, modeWord_cons, modeWord_cons, comm_formula, add_sub_cancel_left]
  refine finiteSum_mem _ fun t => Submodule.smul_mem _ _ ?_
  have h1 := hb.pos p.1
  exact wordSpan_mono (by simp only [listDeg_cons]; omega)
    (hb.prod_mem (hb.pole p.1 q.1 t) (modeWord_mem (R := R) (g := g) (l := l) le_rfl) _)

theorem PoleBound.perm (hb : PoleBound R g deg) {l l' : List (ι × ℕ)} (h : l.Perm l') :
    modeWord R g l - modeWord R g l' ∈ wordSpan R g deg (listDeg deg l - 1) := by
  induction h with
  | nil => rw [sub_self]; exact zero_mem _
  | @cons p l l' h ih =>
    rw [modeWord_cons, modeWord_cons, ← map_sub]
    cases l with
    | nil => rw [List.nil_perm.mp h, sub_self, map_zero]; exact zero_mem _
    | cons q t =>
      have h1 := hb.pos q.1
      exact wordSpan_mono (by simp only [listDeg_cons]; omega)
        (creation_mem p.1 (n := -1 - (p.2 : ℤ)) (by omega) ih)
  | swap p q l => exact hb.exchange q p l
  | @trans l₁ l₂ l₃ h₁ _ ih₁ ih₂ =>
    rw [← sub_add_sub_cancel _ (modeWord R g l₂)]
    rw [← listDeg_perm deg h₁] at ih₂
    exact add_mem ih₁ ih₂

/-- **Sorting.** Let `can l` be any rearrangement of `l`. Words of the form `can l` already span. -/
theorem PoleBound.wordSpan_le_sorted (hb : PoleBound R g deg)
    (can : List (ι × ℕ) → List (ι × ℕ)) (hcan : ∀ l, (can l).Perm l) (d : ℕ) :
    wordSpan R g deg d ≤
      Submodule.span R {x | ∃ l, listDeg deg l ≤ d ∧ x = modeWord R g (can l)} := by
  induction d with
  | zero =>
    refine Submodule.span_le.mpr ?_
    rintro x ⟨l, hl, rfl⟩
    have hnil : l = [] := by
      cases l with
      | nil => rfl
      | cons p t => rw [listDeg_cons] at hl; have := hb.pos p.1; omega
    subst hnil
    have h0 : can [] = [] := List.perm_nil.mp (hcan [])
    exact Submodule.subset_span ⟨[], hl, by rw [h0]⟩
  | succ d ih =>
    refine Submodule.span_le.mpr ?_
    rintro x ⟨l, hl, rfl⟩
    have h1 := hb.perm (hcan l).symm
    have h2 := ih (wordSpan_mono (by omega) h1)
    have h3 : modeWord R g l =
        (modeWord R g l - modeWord R g (can l)) + modeWord R g (can l) := by abel
    rw [h3]
    refine add_mem (Submodule.span_mono ?_ h2) (Submodule.subset_span ⟨l, hl, rfl⟩)
    rintro y ⟨l', hl', rfl⟩
    exact ⟨l', by omega, rfl⟩

/-- The span of all creation words is closed under all products. -/
theorem PoleBound.allWords_prod_mem (hb : PoleBound R g deg) {x y : V} (hx : x ∈ allWords R g)
    (hy : y ∈ allWords R g) (n : ℤ) : prod (𝕜 := R) n x y ∈ allWords R g := by
  obtain ⟨d, hd⟩ := exists_wordSpan deg hx
  obtain ⟨e, he⟩ := exists_wordSpan deg hy
  exact wordSpan_le_allWords _ (hb.prod_mem hd he n)

end Closure

/-! ### Words under homomorphisms -/

section Hom

variable {R V ι : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]
  {S W : Type*} [CommRing S] [Algebra ℚ S] {σ : R →+* S} [AddCommGroup W] [Module S W] [VertexSuperAlgebra S W]
  {φ : V →ₛₗ[σ] W}

theorem IsVertexHom.map_modeWord (h : IsVertexHom φ) (g : ι → V) (l : List (ι × ℕ)) :
    φ (modeWord R g l) = modeWord S (fun i => φ (g i)) l := by
  induction l with
  | nil => exact h.map_vac
  | cons p l ih => rw [modeWord_cons, modeWord_cons, h.map_prod, ih]

theorem IsVertexHom.map_derivWord (h : IsVertexHom φ) (g : ι → V) (l : List (ι × ℕ)) :
    φ (derivWord R g l) = derivWord S (fun i => φ (g i)) l := by
  induction l with
  | nil => exact h.map_vac
  | cons p l ih => rw [derivWord_cons, derivWord_cons, h.map_prod, h.map_iter_T, ih]

/-- Two homomorphisms that agree on a generating family are equal. -/
theorem IsVertexHom.ext_of_words {φ ψ : V →ₛₗ[σ] W} (hφ : IsVertexHom φ) (hψ : IsVertexHom ψ)
    {g : ι → V} (htop : allWords R g = ⊤) (h : ∀ i, φ (g i) = ψ (g i)) : φ = ψ := by
  ext a
  have ha : a ∈ allWords R g := htop ▸ Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    rw [hφ.map_modeWord, hψ.map_modeWord, funext h]
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul c x _ hx => rw [map_smulₛₗ, map_smulₛₗ, hx]

/-- Let the vectors `g i` and `g' i` be both even or both odd, for every `i`. Then the words with the same letters in
these two families are both even or both odd. -/
private theorem exists_proj_modeWord {g : ι → V} {g' : ι → W}
    (hg : ∀ i, ∃ q, proj (𝕜 := R) q (g i) = g i ∧ proj (𝕜 := S) q (g' i) = g' i) (l : List (ι × ℕ)) :
    ∃ q, proj (𝕜 := R) q (modeWord R g l) = modeWord R g l ∧
      proj (𝕜 := S) q (modeWord S g' l) = modeWord S g' l := by
  induction l with
  | nil => exact ⟨.even, proj_vac, proj_vac⟩
  | cons x l ih =>
    obtain ⟨p, hp, hp'⟩ := hg x.1
    obtain ⟨q, hq, hq'⟩ := ih
    exact ⟨p + q, isHomog_prod _ hp hq, isHomog_prod _ hp' hq'⟩

/-- **A homomorphism preserves the parity if this holds on generators**: if the words in the vectors `g i` span the
vertex superalgebra, and if `g i` and `φ (g i)` are both even or both odd, for every `i`, then `φ` maps the even and the
odd part of a vector to the even and the odd part of its image. -/
theorem IsVertexHom.map_proj_of_words (h : IsVertexHom φ) {g : ι → V} (htop : allWords R g = ⊤)
    (hg : ∀ i, ∃ q, proj (𝕜 := R) q (g i) = g i ∧ proj (𝕜 := S) q (φ (g i)) = φ (g i)) (q : Parity) (v : V) :
    φ (proj (𝕜 := R) q v) = proj (𝕜 := S) q (φ v) := by
  have hv : v ∈ allWords R g := htop ▸ Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    obtain ⟨r, h1, h2⟩ := exists_proj_modeWord hg l
    rw [← h.map_modeWord] at h2
    by_cases e : q = r
    · rw [e, h1, h2]
    · rw [proj_eq_zero_of_homog e h1, proj_eq_zero_of_homog e h2, map_zero]
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul c x _ hx => simp only [map_smul, map_smulₛₗ, hx]

/-- **A criterion for homomorphisms.** Let the words in the vectors `g i` span the vertex superalgebra, and let the
semilinear map `φ` preserve the vacuum and intertwine the modes of `g i` with the modes of vectors `g' i`. If `g i` and
`g' i` are both even or both odd, for every `i`, then `φ` is a homomorphism. -/
theorem isVertexHom_of_modes_of_homogeneous {g : ι → V} {g' : ι → W} (htop : allWords R g = ⊤)
    (hg : ∀ i, ∃ q, proj (𝕜 := R) q (g i) = g i ∧ proj (𝕜 := S) q (g' i) = g' i)
    (hvac : φ (vac (𝕜 := R)) = vac (𝕜 := S)) (hmode : ∀ (i : ι) (n : ℤ) (v : V),
      φ (prod (𝕜 := R) n (g i) v) = prod (𝕜 := S) n (g' i) (φ v)) : IsVertexHom φ := by
  have hw : ∀ l, φ (modeWord R g l) = modeWord S g' l := fun l => by
    induction l with
    | nil => exact hvac
    | cons p l ih => rw [modeWord_cons, modeWord_cons, hmode, ih]
  refine ⟨hvac, fun n a b => ?_⟩
  have key : ∀ (l : List (ι × ℕ)) (n : ℤ) (b : V), φ (prod (𝕜 := R) n (modeWord R g l) b) =
      prod (𝕜 := S) n (modeWord S g' l) (φ b) := by
    intro l
    induction l with
    | nil =>
      intro n b
      rw [modeWord_nil, modeWord_nil]
      by_cases hn : n = -1
      · rw [hn, vac_neg_one, vac_neg_one]
      · rw [vac_prod_ne n b hn, vac_prod_ne n _ hn, map_zero]
    | cons p l ih =>
      intro n b
      obtain ⟨r, hr, hr'⟩ := hg p.1
      obtain ⟨q, hq, hq'⟩ := exists_proj_modeWord hg l
      rw [modeWord_cons, modeWord_cons, borcherds_iterate _ _ _ hr hq, borcherds_iterate _ _ _ hr' hq',
        map_finiteSum_add φ]
      · refine finiteSum_congr fun j => ?_
        rw [map_smulₛₗ, map_sub, map_smulₛₗ, hmode, ih, ih, hmode, map_mul, map_pow, map_neg,
          map_one, map_genChoose, map_intCast, map_mul, map_intSign, LinearOPE.map_koszulSign]
      · obtain ⟨N, hN⟩ := truncation (𝕜 := R) (modeWord R g l) b
        obtain ⟨M, hM⟩ := truncation (𝕜 := R) (g p.1) b
        exact ⟨max ((N : ℤ) - n).toNat M, fun j hj => by
          rw [hN _ (by omega), hM _ (by omega), map_zero, map_zero, smul_zero, sub_zero,
            smul_zero]⟩
  have ha : a ∈ allWords R g := htop ▸ Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem x hx => obtain ⟨l, rfl⟩ := hx; rw [key, hw]
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x y _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | smul c x _ hx => simp only [map_smul, map_smulₛₗ, LinearMap.smul_apply, hx]

/-- A semilinear map that preserves the vacuum and intertwines all modes of a generating family is a homomorphism, for
algebras without odd vectors. -/
theorem isVertexHom_of_modes [AllEven R V] [AllEven S W] {g : ι → V} {g' : ι → W} (htop : allWords R g = ⊤)
    (hvac : φ (vac (𝕜 := R)) = vac (𝕜 := S))
    (hmode : ∀ (i : ι) (n : ℤ) (v : V),
      φ (prod (𝕜 := R) n (g i) v) = prod (𝕜 := S) n (g' i) (φ v)) : IsVertexHom φ :=
  isVertexHom_of_modes_of_homogeneous htop (fun _ => ⟨.even, AllEven.proj_even_eq _, AllEven.proj_even_eq _⟩) hvac hmode

end Hom

end VertexAlgebraTools
