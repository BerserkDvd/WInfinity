module

public import VertexAlgebraTools.WeylModules.Elimination

import VertexAlgebraTools.Basic.EvenAlgebras
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The cohomology of complexes of Weyl modules

The theorem `exists_apply_eq_of_closed` says that the closed vectors of a degree different from zero in a complex
`Voa D` are exact. In this file it is transferred to the Weyl modules over `Voa D`. Together with the elimination of
generators for Weyl modules (`WeylModules.Elimination`) it determines the cohomology of a complex of Weyl modules.

*Degrees.* Let every generator `a` have an integral degree `g(a)` that is compatible with the operator products.

* `degOp_prod`, `prod_mem_degSpan`: the degrees add up in the products `x₍ₙ₎y`.
* `ModeAlg.IsDegree.extend`: the degree extends to the letters. In the theorems below the letters have the degree zero.
* `IsDerivation.mem_degSpan`: a derivation raises the degree by `c` if it does so on the generators.

*Exactness.*

* `ExactnessData D Q₀` contains the hypotheses of the theorem for `Voa D`. `ExactnessData.Letters` contains the
  additional data for the letters, and `ExactnessData.Letters.extend` shows that the hypotheses hold for the algebra
  with letters.
* `ExactnessData.Letters.exists_weyl_apply_eq`: **an element `v` of the Weyl module with `Qv = 0` and with a degree
  `e ≠ 0` is equal to `Qu` for an element `u` of the Weyl module of the degree `e - 1`.**

*The cohomology.* Let `Voa D₁` be the complex that remains after the elimination of generators from `Voa D`, and let
`ρ₁`, `ρ` be the representations on the letters. Suppose that `Voa D₁` satisfies the hypotheses of the theorem on
exactness (`ExactnessData`), so that its closed vectors of a degree different from zero are exact, and that all
generators of `D₁` have a degree `≥ 0`. These data are collected in `WeylComplex`.

* `WeylComplex.exact`: the cohomology of the complex `weyl ρ` vanishes in all degrees `m ≠ 0`.
* `WeylComplex.exists_closed`, `WeylComplex.eq_zero_of_exact`: in the degree zero every class has a unique
  representative that is the image of a closed vector of the degree zero in the Weyl module `weyl ρ₁`.

*Proofs.* The theorems hold for the algebras with letters. The differential preserves the number of letters, and the
projection to the Weyl module commutes with the differential. The rest is a comparison of components: a vector of a
given degree in `weyl ρ` that has the form `f(u) + Qy` with `u ∈ weyl ρ₁`, `y ∈ weyl ρ` also has this form with vectors
`u` and `y` of the right degrees (`WeylComplex.exists_representative`).

*Sources.* For algebras without letters compare Lemma 4.18 of De Sole and Kac, *Finite vs. affine W-algebras*,
arXiv:math-ph/0511055v3. For the quantum Drinfeld-Sokolov reduction of induced modules the vanishing is Theorem 6.2 of
Kac and Wakimoto, arXiv:math-ph/0304011v2, and, for Weyl modules at every level, Theorem 2.1 of Arakawa and Frenkel,
arXiv:1807.01536v3.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.LinearOPE

open VertexSuperAlgebra

/-! ### Degrees -/

section Degree

variable {R G : Type*} [CommRing R] [Algebra ℚ R] {D : LinearOPE R G} {g : G → ℤ}

/-- The operator that multiplies a word by its degree, applied to a mode of a word. -/
private theorem degOp_prod_word (hg : ModeAlg.IsDegree R D fun a _ => ((g a : ℤ) : R)) (l : List (G × ℤ)) :
    ∀ (n : ℤ) (y : D.Voa), degOp (δ := fun a _ => g a) hg (prod (𝕜 := R) n (Voa.word D l) y) =
      (((l.map fun x => g x.1).sum : ℤ) : R) • prod (𝕜 := R) n (Voa.word D l) y +
        prod (𝕜 := R) n (Voa.word D l) (degOp (δ := fun a _ => g a) hg y) := by
  set N : Module.End R D.Voa := degOp (δ := fun a _ => g a) hg with hN
  induction l with
  | nil =>
    intro n y
    rw [Voa.word_nil, ← Voa.vac_eq, List.map_nil, List.sum_nil, Int.cast_zero, zero_smul, zero_add]
    by_cases h : n = -1
    · rw [h, vac_neg_one, vac_neg_one]
    · rw [vac_prod_ne _ _ h, vac_prod_ne _ _ h, map_zero]
  | cons c l ih =>
    intro n y
    obtain ⟨a, m⟩ := c
    set x := Voa.word D l
    set d : ℤ := (l.map fun x => g x.1).sum
    have ha : ∀ (k : ℤ) (v : D.Voa), N (prod (𝕜 := R) k (Voa.gen D a) v) =
        (g a : R) • prod (𝕜 := R) k (Voa.gen D a) v + prod (𝕜 := R) k (Voa.gen D a) (N v) := fun k v => by
      rw [Voa.prod_gen, Voa.prod_gen, hN, degOp_op]
    -- the terms of the iterate formula
    let t : D.Voa → ℕ → D.Voa := fun z j => ((-1 : R) ^ j * genChoose (m : R) j) •
      (prod (𝕜 := R) (m - j) (Voa.gen D a) (prod (𝕜 := R) (n + j) x z) -
        (intSign R m * Parity.koszulSign R (D.par a) (Voa.wordPar D l)) •
          prod (𝕜 := R) (n + m - j) x (prod (𝕜 := R) (j : ℤ) (Voa.gen D a) z))
    have ht : ∀ z, prod (𝕜 := R) n (prod (𝕜 := R) m (Voa.gen D a) x) z = finiteSum (t z) := fun z =>
      borcherds_iterate (𝕜 := R) z m n (Voa.gen_homog D a) (Voa.word_homog D l)
    have h0 : ∀ z, ∃ N₀ : ℕ, ∀ j, N₀ ≤ j → t z j = 0 := fun z => by
      obtain ⟨N₁, h₁⟩ := truncation_nat (𝕜 := R) x z n
      obtain ⟨N₂, h₂⟩ := truncation_nat (𝕜 := R) (Voa.gen D a) z 0
      refine ⟨max N₁ N₂, fun j hj => ?_⟩
      have h3 := h₂ j (le_trans (le_max_right _ _) hj)
      rw [zero_add] at h3
      simp only [t]
      rw [h₁ j (le_trans (le_max_left _ _) hj), h3, map_zero, map_zero, smul_zero, sub_zero, smul_zero]
    have h1 : ∀ j, N (t y j) = ((g a + d : ℤ) : R) • t y j + t (N y) j := fun j => by
      simp only [t]
      rw [map_smul, map_sub, map_smul, ha, ih, ih, ha]
      simp only [map_add, map_smul]
      push_cast
      module
    rw [Voa.word_cons, ← Voa.prod_gen, ht, ht, map_finiteSum_add N (h0 y), finiteSum_congr h1,
      finiteSum_add ((h0 y).imp fun _ h j hj => by rw [h j hj, smul_zero]) (h0 (N y)), finiteSum_smul _ (h0 y),
      List.map_cons, List.sum_cons]

/-- **The operator that multiplies a word by its degree is a derivation of all products**, for a degree that does not
depend on the modes. -/
theorem degOp_prod (hg : ModeAlg.IsDegree R D fun a _ => ((g a : ℤ) : R)) (n : ℤ) (x y : D.Voa) :
    degOp (δ := fun a _ => g a) hg (prod (𝕜 := R) n x y) =
      prod (𝕜 := R) n (degOp (δ := fun a _ => g a) hg x) y + prod (𝕜 := R) n x (degOp (δ := fun a _ => g a) hg y) := by
  have hx : x ∈ Submodule.span R {v | ∃ l : List (G × ℤ), (∀ c ∈ l, c.2 < 0) ∧ v = Voa.word D l} :=
    Voa.span_word D ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]; abel
  | smul c x _ hx => simp only [map_smul, LinearMap.smul_apply, hx, smul_add]
  | mem x hx =>
    obtain ⟨l, -, rfl⟩ := hx
    rw [degOp_prod_word, degOp_word, map_smul, LinearMap.smul_apply]
    rfl

/-- **The degrees add up in the products** `x₍ₙ₎y`. -/
theorem prod_mem_degSpan (hg : ModeAlg.IsDegree R D fun a _ => ((g a : ℤ) : R)) {d e : ℤ} {x y : D.Voa}
    (hx : x ∈ degSpan D g d) (hy : y ∈ degSpan D g e) (n : ℤ) : prod (𝕜 := R) n x y ∈ degSpan D g (d + e) := by
  rw [mem_degSpan_iff hg] at hx hy ⊢
  rw [degOp_prod, hx, hy, map_smul, map_smul, LinearMap.smul_apply, Int.cast_add, add_smul]

omit [Algebra ℚ R] in
/-- If all generators have a degree `≥ 0`, then there are no vectors of a negative degree. -/
theorem degSpan_eq_bot (h : ∀ a, 0 ≤ g a) {e : ℤ} (he : e < 0) : degSpan D g e = ⊥ := by
  rw [degSpan, Submodule.span_eq_bot]
  rintro _ ⟨l, -, hl, -⟩
  have h1 : 0 ≤ (l.map fun x => g x.1).sum := List.sum_nonneg fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; exact h _
  omega

/-- The sum of the spaces of the vectors of a given degree is direct. -/
theorem iSupIndep_degSpan {K : Type*} [Field K] [Algebra ℚ K] {D : LinearOPE K G}
    (hg : ModeAlg.IsDegree K D fun a _ => ((g a : ℤ) : K)) : iSupIndep (degSpan D g) := by
  have : CharZero K := algebraRat.charZero K
  have h : degSpan D g = fun e : ℤ => Module.End.eigenspace (degOp (δ := fun a _ => g a) hg) (e : K) :=
    funext fun e => Submodule.ext fun v => (mem_degSpan_iff hg).trans Module.End.mem_eigenspace_iff.symm
  rw [h]
  exact (Module.End.eigenspaces_iSupIndep _).comp Int.cast_injective

end Degree

/-! ### Degrees with letters -/

section Letters

variable {R G J : Type*} [CommRing R] {D : LinearOPE R G}

/-- **Degrees extend to the letters.** The letter `m_j` gets the degree `g' j`, and a field `a` has to change these
degrees by its own degree. -/
theorem ModeAlg.IsDegree.extend {g : G → ℤ} (hg : ModeAlg.IsDegree R D fun a _ => ((g a : ℤ) : R)) (ρ : LetterRep D J)
    {g' : J → ℤ} (h : ∀ a j i, i ∈ (ρ.act a j).support → g' i = g a + g' j) :
    ModeAlg.IsDegree R (D.extend ρ) fun x _ => ((Sum.elim g g' x : ℤ) : R) where
  lin x y z m n hz := by
    rcases of_mem_support_extend_lin ρ hz with ⟨a, b, rfl, rfl, c, hc, rfl⟩ | ⟨a, j, h1, i, hi, rfl⟩
    · exact hg.lin a b c m n hc
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [Sum.elim_inl, Sum.elim_inr]
        rw [h a j i hi, Int.cast_add]
      · simp only [Sum.elim_inl, Sum.elim_inr]
        rw [h a j i hi, Int.cast_add, add_comm]
  const x y m n := by
    rcases x with a | i <;> rcases y with b | j
    · exact hg.const a b m n
    all_goals simp [LinearOPE.const, LinearOPE.extend]

/-- If only the fields of the degree zero act on the letters, then the letters can have the degree zero. -/
theorem ModeAlg.IsDegree.extend_zero {g : G → ℤ} (hg : ModeAlg.IsDegree R D fun a _ => ((g a : ℤ) : R))
    {ρ : LetterRep D J} (h : ∀ a j, ρ.act a j ≠ 0 → g a = 0) :
    ModeAlg.IsDegree R (D.extend ρ) fun x _ => ((Sum.elim g (fun _ => 0) x : ℤ) : R) :=
  hg.extend ρ fun a j i hi => by rw [h a j fun h0 => by rw [h0] at hi; simp at hi, add_zero]

variable {M : Type*} [AddCommMonoid M]

/-- The Weyl module is the sum of the spaces of its elements of a given degree. -/
theorem weyl_le_iSup_degSpan (ρ : LetterRep D J) (g : G ⊕ J → M) :
    weyl ρ ≤ ⨆ e, weyl ρ ⊓ degSpan (D.extend ρ) g e := by
  conv_lhs => rw [weyl, letterWords]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨l, j, hl, rfl⟩
  refine Submodule.mem_iSup_of_mem _ ⟨Submodule.subset_span ⟨l, j, hl, rfl⟩,
    Submodule.subset_span ⟨_, fun x hx => ?_, rfl, rfl⟩⟩
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact hl y hy
  · rw [List.mem_singleton.mp hx]; exact neg_one_lt_zero

/-- The same statement with a shift of the degrees. -/
theorem weyl_le_iSup_degSpan' (ρ : LetterRep D J) (g : G ⊕ J → ℤ) (c : ℤ) :
    weyl ρ ≤ ⨆ e, weyl ρ ⊓ degSpan (D.extend ρ) g (e - c) :=
  (weyl_le_iSup_degSpan ρ g).trans (iSup_le fun e => le_iSup_of_le (e + c) (by rw [add_sub_cancel_right]))

/-- The inclusion of `Voa D` preserves the degrees. -/
theorem extendHom_mem_degSpan [Algebra ℚ R] (ρ : LetterRep D J) {g : G → M} (g' : J → M) {e : M} {v : D.Voa}
    (hv : v ∈ degSpan D g e) : extendHom ρ v ∈ degSpan (D.extend ρ) (Sum.elim g g') e := by
  refine (Submodule.span_le (p := (degSpan (D.extend ρ) (Sum.elim g g') e).comap (extendHom ρ).toLinearMap)).mpr ?_ hv
  rintro _ ⟨l, hl, he, rfl⟩
  change extendHom ρ (Voa.word D l) ∈ degSpan (D.extend ρ) (Sum.elim g g') e
  rw [Voa.hom_word (extendHom_gen ρ)]
  refine Submodule.subset_span ⟨_, fun y hy => ?_, ?_, rfl⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact hl x hx
  · rw [List.map_map]; exact he

end Letters

/-- A homomorphism preserves the degrees, if the images of the generators have the right degrees. -/
theorem hom_mem_degSpan {K G G₁ : Type*} [Field K] [Algebra ℚ K] {D : LinearOPE K G} {D₁ : LinearOPE K G₁}
    {g : G → ℤ} (hg : ModeAlg.IsDegree K D fun a _ => ((g a : ℤ) : K)) {g₁ : G₁ → ℤ} {F : VertexAlgHom K D₁.Voa D.Voa}
    (hF : ∀ a, F (Voa.gen D₁ a) ∈ degSpan D g (g₁ a)) {e : ℤ} {v : D₁.Voa} (hv : v ∈ degSpan D₁ g₁ e) :
    F v ∈ degSpan D g e := by
  refine (Submodule.span_le (p := (degSpan D g e).comap F.toLinearMap)).mpr ?_ hv
  rintro _ ⟨l, -, rfl, rfl⟩
  change F (Voa.word D₁ l) ∈ degSpan D g _
  clear hv
  induction l with
  | nil => rw [Voa.word_nil, ← Voa.vac_eq, VertexAlgHom.map_vac]; exact vac_mem_degSpan
  | cons x l ih =>
    rw [Voa.word_cons, ← Voa.prod_gen, VertexAlgHom.map_prod, List.map_cons, List.sum_cons]
    exact prod_mem_degSpan hg (hF x.1) ih x.2

/-- A derivation raises the degree by `c`, if it does so on the generators. -/
theorem IsDerivation.mem_degSpan {K G : Type*} [Field K] [Algebra ℚ K] {D : LinearOPE K G} {g : G → ℤ}
    (hg : ModeAlg.IsDegree K D fun a _ => ((g a : ℤ) : K)) {π : Parity} {Q : Module.End K D.Voa}
    (hQ : IsDerivation D π Q) {c : ℤ} (h : ∀ a, Q (Voa.gen D a) ∈ degSpan D g (g a + c)) {e : ℤ} {v : D.Voa}
    (hv : v ∈ degSpan D g e) : Q v ∈ degSpan D g (e + c) := by
  refine (Submodule.span_le (p := (degSpan D g (e + c)).comap Q)).mpr ?_ hv
  rintro _ ⟨l, hl, rfl, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap]
  clear hv
  induction l with
  | nil => rw [Voa.word_nil, hQ.vac]; exact zero_mem _
  | cons x l ih =>
    have hl' : ∀ y ∈ l, y.2 < 0 := fun y hy => hl y (List.mem_cons_of_mem _ hy)
    rw [Voa.word_cons, hQ.op, List.map_cons, List.sum_cons]
    refine add_mem ?_ (Submodule.smul_mem _ _ ?_)
    · have h1 := prod_mem_degSpan hg (h x.1) (Submodule.subset_span ⟨l, hl', rfl, rfl⟩ :
        Voa.word D l ∈ degSpan D g _) x.2
      rwa [add_right_comm] at h1
    · have h1 := creation_mem_degSpan x.1 (hl x List.mem_cons_self) (ih hl')
      rwa [← add_assoc] at h1

/-! ### Closed vectors of a degree different from zero -/

section Exactness

variable {K G J : Type*} [Field K] [Algebra ℚ K] {D : LinearOPE K G} {Q₀ : Module.End K D.Voa}

/-- **The hypotheses for the exactness of the closed vectors of a degree different from zero.** Up to vectors of lower
rank the odd derivation `Q` of `Voa D` is given on the generators by a linear map `d` with a homotopy `k`. The
generators have integral degrees `g(a)` that are compatible with the operator products. The operators `Q` and `d` raise
the degree by one, and `k` lowers it by one. The anticommutator `n = dk + kd` is one on all generators of a degree
different from zero. These are the hypotheses of the theorem `exists_apply_eq_of_closed`. -/
structure ExactnessData (D : LinearOPE K G) (Q : Module.End K D.Voa) where
  /-- The ranks of the generators. -/
  r : G → ℕ
  /-- The leading part of the differential, with a homotopy. -/
  H : LetterHomotopy K D.par r
  /-- The degrees of the generators. -/
  g : G → ℤ
  /-- The list `D` satisfies skew-symmetry and the Jacobi identity. -/
  lie : IsLie D
  /-- The ranks are compatible with the operator products. -/
  rank : IsRank D r
  /-- The operator `Q` is an odd derivation. -/
  der : IsDerivation D Parity.odd Q
  /-- The square of `Q` is zero. -/
  sq : ∀ v, Q (Q v) = 0
  /-- The values of `Q` on the generators are given by `d`, up to lower rank. -/
  lead_Q : ∀ a, Q (Voa.gen D a) - Finsupp.linearCombination K (Voa.gen D) (H.d a) ∈ rankLT D r (r a)
  /-- The degrees are compatible with the operator products. -/
  degree : ModeAlg.IsDegree K D fun a _ => ((g a : ℤ) : K)
  /-- The operator `Q` raises the degrees of the generators by one. -/
  degree_Q : ∀ a, Q (Voa.gen D a) ∈ degSpan D g (g a + 1)
  /-- The leading part of `Q` raises the degree by one. -/
  degree_d : ∀ a, ∀ c ∈ (H.d a).support, g c = g a + 1
  /-- The homotopy lowers the degree by one. -/
  degree_k : ∀ a, ∀ c ∈ (H.k a).support, g c = g a - 1
  /-- The anticommutator `n = dk + kd` is the identity on the generators of a degree different from zero. -/
  n_one : ∀ a, g a ≠ 0 → H.n a = Finsupp.single a 1

namespace ExactnessData

/-- **Closed vectors of a degree different from zero are exact.** -/
theorem exists_apply_eq (X : ExactnessData D Q₀) {e : ℤ} (he : e ≠ 0) {v : D.Voa} (hv : v ∈ degSpan D X.g e)
    (h0 : Q₀ v = 0) : ∃ u ∈ degSpan D X.g (e - 1), Q₀ u = v :=
  exists_apply_eq_of_closed X.lie X.rank X.der X.sq X.H X.lead_Q X.degree
    (fun _ _ hv => X.der.mem_degSpan X.degree X.degree_Q hv) X.degree_d X.degree_k X.n_one he hv h0

/-- **The additional data for the letters.** The differential `Q` extends `Q₀`. The letters have the degree zero, so
only the fields of the degree zero may act on them, and `Q m_j` has the degree one. The letters have ranks `r' j` such
that the action of a field raises them by less than the rank of the field, and `Q m_j` has a lower rank than `m_j`. -/
structure Letters (X : ExactnessData D Q₀) (ρ : LetterRep D J) (Q : Module.End K (D.extend ρ).Voa) where
  /-- The differential extends `Q₀`. -/
  diff : IsLetterDifferential ρ Q₀ Q
  /-- The ranks of the letters. -/
  r' : J → ℕ
  /-- The action of the fields of `D` on the ranks. -/
  rank : ∀ a j i, i ∈ (ρ.act a j).support → r' i < X.r a + r' j
  /-- The vector `Q m_j` has a lower rank than the letter `m_j`. -/
  lower : ∀ j, Q (letterVec ρ j) ∈ rankLT (D.extend ρ) (Sum.elim X.r r') (r' j)
  /-- Only the fields of the degree zero act on the letters. -/
  degree : ∀ a j, ρ.act a j ≠ 0 → X.g a = 0
  /-- The vector `Q m_j` has the degree one. -/
  degree_Q : ∀ j, Q (letterVec ρ j) ∈ degSpan (D.extend ρ) (Sum.elim X.g fun _ => 0) 1

/-- **The hypotheses hold for the algebra with letters.** -/
def Letters.extend {X : ExactnessData D Q₀} {ρ : LetterRep D J} {Q : Module.End K (D.extend ρ).Voa}
    (L : X.Letters ρ Q) : ExactnessData (D.extend ρ) Q where
  r := Sum.elim X.r L.r'
  H := X.H.extend ρ.par L.r'
  g := Sum.elim X.g fun _ => 0
  lie := X.lie.extend ρ
  rank := X.rank.extend ρ L.rank
  der := L.diff.isDerivation
  sq := L.diff.sq
  lead_Q := by
    rintro (a | i)
    · rw [LetterHomotopy.extend_d_inl, L.diff.apply_gen, ← extendHom_linComb, ← map_sub]
      exact extendHom_mem_rankLT ρ L.r' (X.lead_Q a)
    · rw [LetterHomotopy.extend_d_inr, map_zero, sub_zero]; exact L.lower i
  degree := X.degree.extend_zero L.degree
  degree_Q := by
    rintro (a | i)
    · rw [L.diff.apply_gen]; exact extendHom_mem_degSpan ρ _ (X.degree_Q a)
    · exact L.degree_Q i
  degree_d := by
    classical
    rintro (a | j) c hc
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
      exact X.degree_d a b hb
    · exact absurd hc (Finset.notMem_empty _)
  degree_k := by
    classical
    rintro (a | j) c hc
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
      exact X.degree_k a b hb
    · exact absurd hc (Finset.notMem_empty _)
  n_one := by
    rintro (a | j) ha
    · exact (X.H.extend_n_inl ρ.par L.r' a).trans (by rw [X.n_one a ha, Finsupp.mapDomain_single])
    · exact absurd rfl ha

/-- **Closed vectors of a degree different from zero are exact, for the Weyl modules.** Let `v` be an element of the
Weyl module with `Qv = 0` and with a degree `e ≠ 0`. Then `v = Qu` for an element `u` of the Weyl module of the degree
`e - 1`. -/
theorem Letters.exists_weyl_apply_eq {X : ExactnessData D Q₀} {ρ : LetterRep D J} {Q : Module.End K (D.extend ρ).Voa}
    (L : X.Letters ρ Q) {e : ℤ} (he : e ≠ 0) {v : (D.extend ρ).Voa} (hv : v ∈ weyl ρ)
    (hve : v ∈ degSpan (D.extend ρ) (Sum.elim X.g fun _ => 0) e) (h0 : Q v = 0) :
    ∃ u ∈ weyl ρ, u ∈ degSpan (D.extend ρ) (Sum.elim X.g fun _ => 0) (e - 1) ∧ Q u = v := by
  have : CharZero K := algebraRat.charZero K
  obtain ⟨u, -, rfl⟩ := L.extend.exists_apply_eq he hve h0
  -- the part of `u` with one letter, and its projection to the Weyl module
  obtain ⟨u₁, hu₁, e₁⟩ := exists_component (iSupIndep_letterPart ρ) (S := letterPart ρ) (Q := Q)
    (fun _ _ => L.diff.mem_letterPart) (iSup_letterPart.ge (Submodule.mem_top (x := u))) (i := 1) (weyl_le_oneLetter hv)
  obtain ⟨u₂, hu₂, e₂⟩ := exists_weyl_of_eq L.diff.commute_transl L.diff.commute_letterShift hv hu₁ e₁
  -- its part of the degree `e - 1`
  obtain ⟨u₃, hu₃, e₃⟩ := exists_component (iSupIndep_degSpan L.extend.degree) (Q := Q)
    (S := fun e => weyl ρ ⊓ degSpan (D.extend ρ) (Sum.elim X.g fun _ => 0) (e - 1))
    (fun e v hv => by
      have h := L.extend.der.mem_degSpan L.extend.degree L.extend.degree_Q hv.2
      rwa [sub_add_cancel] at h)
    (weyl_le_iSup_degSpan' ρ _ 1 hu₂) (i := e) (e₂ ▸ hve)
  exact ⟨u₃, hu₃.1, hu₃.2, e₃.trans e₂⟩

end ExactnessData

end Exactness

/-! ### The cohomology of a complex of Weyl modules -/

section Cohomology

variable {K G G₁ J : Type*} [Field K] [Algebra ℚ K] {D : LinearOPE K G} {D₁ : LinearOPE K G₁}
  {f : VertexAlgHom K D₁.Voa D.Voa} {Q₀ : Module.End K D.Voa} {Q₁₀ : Module.End K D₁.Voa}

/-- **The data for a complex of Weyl modules.** The complex `Voa D₁` with the differential `Q₁₀` remains after the
elimination of generators from the complex `Voa D` with the differential `Q₀` (`E`), and it satisfies the hypotheses of
the theorem on exactness (`X`), so its closed vectors of a degree different from zero are exact. The data contain the
additional information for the letters, the differentials `Q` and `Q₁` on the algebras with letters, and degrees of the
generators of `D`. The degrees of the generators of `D₁` are not negative. -/
structure WeylComplex (E : EliminationData D D₁ f Q₀) (X : ExactnessData D₁ Q₁₀) (ρ : LetterRep D J)
    (ρ₁ : LetterRep D₁ J) (Q : Module.End K (D.extend ρ).Voa) (Q₁ : Module.End K (D₁.extend ρ₁).Voa) where
  /-- The letters in the elimination of generators. -/
  L : E.Letters ρ ρ₁ Q
  /-- The letters in the theorem on exactness. -/
  M : X.Letters ρ₁ Q₁
  /-- The homomorphism maps the differential `Q₁` to the differential `Q`. -/
  hom_diff : ∀ v, L.hom (Q₁ v) = Q (L.hom v)
  /-- The degrees of the generators of `D`. -/
  g : G → ℤ
  /-- The degrees are compatible with the operator products of `D`. -/
  degree : ModeAlg.IsDegree K D fun a _ => ((g a : ℤ) : K)
  /-- Only the fields of the degree zero act on the letters. -/
  degree_act : ∀ a j, ρ.act a j ≠ 0 → g a = 0
  /-- The homomorphism `f` preserves the degrees. -/
  degree_f : ∀ a, f (Voa.gen D₁ a) ∈ degSpan D g (X.g a)
  /-- The differential raises the degrees of the generators by one. -/
  degree_Q : ∀ a, Q₀ (Voa.gen D a) ∈ degSpan D g (g a + 1)
  /-- The vector `Q m_j` has the degree one. -/
  degree_letter : ∀ j, Q (letterVec ρ j) ∈ degSpan (D.extend ρ) (Sum.elim g fun _ => 0) 1
  /-- The degrees of the generators of `D₁` are not negative. -/
  nonneg : ∀ a, 0 ≤ X.g a

namespace WeylComplex

variable {E : EliminationData D D₁ f Q₀} {X : ExactnessData D₁ Q₁₀} {ρ : LetterRep D J} {ρ₁ : LetterRep D₁ J}
  {Q : Module.End K (D.extend ρ).Voa} {Q₁ : Module.End K (D₁.extend ρ₁).Voa} (C : WeylComplex E X ρ ρ₁ Q Q₁)

/-- The elements of the Weyl module `weyl ρ` of the degree `m`. -/
def gr (m : ℤ) : Submodule K (D.extend ρ).Voa := weyl ρ ⊓ degSpan (D.extend ρ) (Sum.elim C.g fun _ => 0) m

/-- The elements of the Weyl module `weyl ρ₁` of the degree `m`. -/
def gr₁ (_ : WeylComplex E X ρ ρ₁ Q Q₁) (m : ℤ) : Submodule K (D₁.extend ρ₁).Voa :=
  weyl ρ₁ ⊓ degSpan (D₁.extend ρ₁) (Sum.elim X.g fun _ => 0) m

/-- The differential raises the degree by one. -/
theorem Q_mem_gr {m : ℤ} {x : (D.extend ρ).Voa} (hx : x ∈ C.gr m) : Q x ∈ C.gr (m + 1) := by
  refine ⟨C.L.diff.mem_weyl hx.1, C.L.diff.isDerivation.mem_degSpan (C.degree.extend_zero C.degree_act) ?_ hx.2⟩
  rintro (a | j)
  · rw [C.L.diff.apply_gen]; exact extendHom_mem_degSpan ρ _ (C.degree_Q a)
  · exact C.degree_letter j

/-- The homomorphism preserves the degrees. -/
theorem hom_mem_gr {m : ℤ} {u : (D₁.extend ρ₁).Voa} (hu : u ∈ C.gr₁ m) : C.L.hom u ∈ C.gr m := by
  refine ⟨letterLift_mem_weyl _ hu.1, hom_mem_degSpan (C.degree.extend_zero C.degree_act) ?_ hu.2⟩
  rintro (a | j)
  · rw [← extendHom_gen, letterLift_extendHom]; exact extendHom_mem_degSpan ρ _ (C.degree_f a)
  · rw [show C.L.hom (Voa.gen _ (.inr j)) = _ from letterLift_letterVec C.L.hasOPE j]
    exact Submodule.subset_span ⟨[(.inr j, -1)], by simp, by simp, rfl⟩

/-- **Elimination of generators with degrees.** Let `x` be an element of the Weyl module of the degree `m` such that
`Qx` belongs to the image of the homomorphism. Then `x` is the sum of the image of an element of `weyl ρ₁` of the degree
`m` and of a vector `Qy`, where `y` is an element of `weyl ρ` of the degree `m - 1`. -/
theorem exists_representative {m : ℤ} {x : (D.extend ρ).Voa} (hx : x ∈ C.gr m) (h : ∃ w, Q x = C.L.hom w) :
    ∃ u ∈ C.gr₁ m, ∃ y ∈ C.gr (m - 1), x = C.L.hom u + Q y := by
  obtain ⟨u, hu, y, hy, rfl⟩ := C.L.exists_weyl_eq_add hx.1 h
  exact exists_component_add (iSupIndep_degSpan (C.degree.extend_zero C.degree_act)) (S₁ := C.gr₁)
    (S₂ := fun m => C.gr (m - 1)) (F := C.L.hom.toLinearMap) (Q := Q) (fun _ _ hv => (C.hom_mem_gr hv).2)
    (fun m v hv => by have h := (C.Q_mem_gr hv).2; rwa [sub_add_cancel] at h) (weyl_le_iSup_degSpan ρ₁ _ hu)
    (weyl_le_iSup_degSpan' ρ _ 1 hy) hx.2

/-- **The cohomology of the complex of Weyl modules vanishes in the degrees `m ≠ 0`**: a closed element of the degree
`m` of the Weyl module `weyl ρ` is equal to `Qy` for an element `y` of `weyl ρ` of the degree `m - 1`. -/
theorem exact {m : ℤ} (hm : m ≠ 0) {x : (D.extend ρ).Voa} (hx : x ∈ C.gr m) (h : Q x = 0) :
    ∃ y ∈ C.gr (m - 1), Q y = x := by
  obtain ⟨u, hu, y, hy, rfl⟩ := C.exists_representative hx ⟨0, by rw [h, map_zero]⟩
  -- the representative is closed, so it is exact
  have h1 : Q₁ u = 0 := C.L.hom_injective <| by
    rwa [map_add, C.L.diff.sq, add_zero, ← C.hom_diff, ← map_zero C.L.hom] at h
  obtain ⟨w, hw, hw', rfl⟩ := C.M.exists_weyl_apply_eq hm hu.1 hu.2 h1
  exact ⟨C.L.hom w + y, add_mem (C.hom_mem_gr ⟨hw, hw'⟩) hy, by rw [map_add, C.hom_diff]⟩

/-- **Representatives in the degree zero**: a closed element of the degree zero of the Weyl module `weyl ρ` is the sum
of the image of a closed element of the degree zero of the Weyl module `weyl ρ₁` and of an exact vector. -/
theorem exists_closed {x : (D.extend ρ).Voa} (hx : x ∈ C.gr 0) (h : Q x = 0) :
    ∃ u ∈ C.gr₁ 0, Q₁ u = 0 ∧ ∃ y ∈ C.gr (-1), x = C.L.hom u + Q y := by
  obtain ⟨u, hu, y, hy, rfl⟩ := C.exists_representative hx ⟨0, by rw [h, map_zero]⟩
  refine ⟨u, hu, C.L.hom_injective ?_, y, by rwa [zero_sub] at hy, rfl⟩
  rwa [map_add, C.L.diff.sq, add_zero, ← C.hom_diff, ← map_zero C.L.hom] at h

/-- **The representatives in the degree zero are unique**: if the image of an element of the degree zero of the Weyl
module `weyl ρ₁` is exact, then the element is zero. -/
theorem eq_zero_of_exact {u : (D₁.extend ρ₁).Voa} {y : (D.extend ρ).Voa} (hy : y ∈ C.gr (-1))
    (h : C.L.hom u = Q y) : u = 0 := by
  -- there are no vectors of the degree `-1` in `weyl ρ₁`, so `y` is exact
  obtain ⟨w, hw, z, -, rfl⟩ := C.exists_representative hy ⟨u, h.symm⟩
  have h1 : w = 0 := by
    have h2 : w ∈ degSpan (D₁.extend ρ₁) (Sum.elim X.g fun _ => 0) (-1) := hw.2
    rwa [degSpan_eq_bot (fun x => by rcases x with a | j; exacts [C.nonneg a, le_rfl]) (by norm_num),
      Submodule.mem_bot] at h2
  exact C.L.hom_injective (by rw [h, h1, map_zero, zero_add, C.L.diff.sq])

end WeylComplex

end Cohomology

end VertexAlgebraTools.LinearOPE
