module

public import W1Infinity.BRST.CreationOperators
public import W1Infinity.BRST.Weyl.WeylWords

import Mathlib.Tactic.Abel

/-!
# Elimination of generators for perturbed differentials

The file `LettersElimination` contains a theorem on the elimination of generators from a complex of Weyl modules. Let
`D` and `D₁` be lists of operator products with letters `m_j`, let `f : Voa D₁ → Voa D` be a homomorphism that extends
to the letters (`hom`), and let `Q` be a differential on `Voa (D.extend ρ)`. Up to lower rank `Q` maps some of the
generators to other generators, and these pairs of generators can be eliminated: if `x` belongs to the Weyl module
`weyl ρ` and `Qx` belongs to the image of the homomorphism, then `x = hom u + Qy` for elements `u ∈ weyl ρ₁` and
`y ∈ weyl ρ`. This file shows that the same is true for every operator `Q'` with `Q'² = 0` that differs from `Q` only by
terms that lower the rank, if `Q'` preserves the Weyl module and the image of the homomorphism. The operator `Q'` does
not have to be a derivation.

* `op_nonneg_mem_rankLT_of_lin_eq_zero`: let `a` be a generator whose operator products with all generators are
  multiples of the vacuum, and let the generators for which this multiple is not zero have a positive rank. Then the
  annihilation operators `a₍ₘ₎`, `m ≥ 0`, lower the rank. These are examples of terms that can be added to the
  differential.
* `EliminationData.Letters.exists_weyl_eq_add_of_lower`: **the theorem on the elimination of generators for `Q'`.**

*Proof.* The operators `Q` and `Q'` have the same leading part. So one can repeat the induction on the rank. Let `x` be
an element of the Weyl module with the symbol `s` of rank `k`, such that `Q'x` belongs to the image of the homomorphism.
Then the differential of `s` is a polynomial in the letters that are not eliminated. So `s = pr(s) + d(κu)`, where `pr`
sets the eliminated letters equal to zero (`LetterHomotopy.exists_eq_pr_add`). All these polynomials are combinations of
monomials with exactly one letter `m_j`, and this letter has the mode `-1`. Hence `pr(s)` is the symbol of `hom z` with
`z ∈ weyl ρ₁`, and `κu` is the symbol of an element `y` of `weyl ρ`. The vector `x - hom z - Q'y` has a smaller rank.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.LinearOPE

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra

/-! ### Annihilation operators that lower the rank -/

/-- **Annihilation operators that lower the rank.** Let `a` be a generator whose operator products with all generators
are multiples of the vacuum, and let the generators `b` for which this multiple is not zero have a positive rank. Then
the operators `a₍ₘ₎` with `m ≥ 0` map the vectors of rank `≤ k` to vectors of rank smaller than `k`. -/
theorem op_nonneg_mem_rankLT_of_lin_eq_zero {R G : Type*} [CommRing R] {D : LinearOPE R G} {r : G → ℕ} {a : G}
    (h0 : ∀ b, D.lin a b = 0) (h1 : ∀ b, D.simple a b ≠ 0 ∨ D.double a b ≠ 0 → 0 < r b) {m : ℤ} (hm : 0 ≤ m) {k : ℕ}
    {v : D.Voa} (hv : v ∈ rankLT D r (k + 1)) : Voa.op D a m v ∈ rankLT D r k := by
  have key : ∀ l : List (G × ℤ), (∀ x ∈ l, x.2 < 0) → Voa.op D a m (Voa.word D l) ∈ rankLT D r (wordRank r l) := by
    intro l
    induction l with
    | nil => intro _; rw [Voa.word_nil, Voa.op_vac D a hm]; exact zero_mem _
    | cons x l ih =>
      intro hl
      obtain ⟨hx, hl'⟩ := List.forall_mem_cons.mp hl
      rw [Voa.word_cons, Voa.op_op, h0, map_zero, add_zero, wordRank_cons]
      refine add_mem (Submodule.smul_mem _ _ (creation_mem_rankLT x.1 hx (ih hl'))) ?_
      by_cases h2 : D.const a x.1 m x.2 = 0
      · rw [h2, zero_smul]; exact zero_mem _
      · refine Submodule.smul_mem _ _ (word_mem_rankLT hl' (Nat.lt_add_of_pos_left (h1 x.1 ?_)))
        by_contra h3
        push Not at h3
        exact h2 (by simp [LinearOPE.const, h3.1, h3.2])
  refine (Submodule.span_le (p := (rankLT D r k).comap (Voa.op D a m))).mpr ?_ hv
  rintro _ ⟨l, hl, hk, rfl⟩
  exact rankLT_mono (Nat.lt_succ_iff.mp hk) (key l hl)

variable {K G G₁ J : Type*} [Field K] [Algebra ℚ K]

/-! ### Derivations of the polynomials and words with one letter -/

/-- Let `A` be a linear map of the generators that maps every field of `D` to a combination of fields of the same rank,
and the letters `m_j` to zero. The derivation of the polynomials that extends `A` preserves the space of the
combinations of monomials `a₁₍ₘ₁₎ ⋯ aᵣ₍ₘᵣ₎ m_j₍₋₁₎` of a given rank. -/
private theorem letterDer_mem_weylSpan {par : G ⊕ J → Parity} {π : Parity} {A : G ⊕ J → G ⊕ J →₀ K} {r : G ⊕ J → ℕ}
    (hA : ∀ a, ∀ c ∈ (A a).support, par c = par a + π) (hl : ∀ a, ∀ c ∈ (A (.inl a)).support, ∃ b, c = .inl b)
    (hr : ∀ a, ∀ c ∈ (A (.inl a)).support, r c = r (.inl a)) (hj : ∀ j, A (.inr j) = 0) {k : ℕ}
    {s : SymbolAlgebra K par} (hs : s ∈ weylSpan (commOPE K par) fun w => wordRank r w = k ∧ True) :
    letterDer par π A s ∈ weylSpan (commOPE K par) fun w => wordRank r w = k ∧ True := by
  refine (Submodule.span_le (p := (weylSpan (commOPE K par) fun w => wordRank r w = k ∧ True).comap
    (letterDer par π A))).mpr ?_ hs
  rintro _ ⟨l, j, hl0, ⟨rfl, -⟩, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap]
  clear hs
  induction l with
  | nil =>
    change letterDer par π A (Voa.op _ (.inr j) (-1) (Voa.vac _)) ∈ _
    rw [letterDer_op hA, hj, (isDerivation_letterDer hA).vac, map_zero, map_zero, map_zero, LinearMap.zero_apply,
      smul_zero, add_zero]
    exact zero_mem _
  | cons x l ih =>
    obtain ⟨hx, hl'⟩ := List.forall_mem_cons.mp hl0
    have e : weylList (x :: l) j = (.inl x.1, x.2) :: weylList l j := rfl
    rw [e, Voa.word_cons, letterDer_op hA, ← opl_eq_prod, opl_apply, Finsupp.linearCombination_apply]
    refine add_mem (Submodule.finsuppSum_mem _ _ _ _ fun c hc => Submodule.smul_mem _ _ ?_)
      (Submodule.smul_mem _ _ (creation_mem_weylSpan hx (fun w hw => ?_) (ih hl')))
    · have hc' := Finsupp.mem_support_iff.mpr hc
      obtain ⟨b, rfl⟩ := hl _ c hc'
      refine word_mem_weylSpan (l := (b, x.2) :: l) (List.forall_mem_cons.mpr ⟨hx, hl'⟩) ⟨?_, trivial⟩
      rw [show weylList ((b, x.2) :: l) j = (.inl b, x.2) :: weylList l j from rfl, wordRank_cons, wordRank_cons]
      exact congrArg (· + _) (hr _ _ hc')
    · rw [wordRank_cons, wordRank_cons, hw.1]; exact ⟨rfl, trivial⟩

/-! ### Symbols of the images of the homomorphism -/

variable {D : LinearOPE K G} {D₁ : LinearOPE K G₁} {f : VertexAlgHom K D₁.Voa D.Voa} {Q₀ : Module.End K D.Voa}

namespace EliminationData

variable (E : EliminationData D D₁ f Q₀) {σ : ℕ → D.Voa →ₗ[K] SymbolAlgebra K D.par} (hσ : IsSymbol D E.r σ)
include hσ

/-- The homomorphism maps the generator `a` to `j(a)` up to lower rank. So the symbol of `f(a₍ₘ₎v)` is the symbol of
`f(v)`, multiplied by `j(a)₍ₘ₎`. -/
private theorem symbol_hom_op (a : G₁) {m : ℤ} (hm : m < 0) {k : ℕ} {v : D₁.Voa} (hv : f v ∈ rankLT D E.r (k + 1)) :
    f (Voa.op D₁ a m v) ∈ rankLT D E.r (E.r (E.j a) + (k + 1)) ∧
      σ (E.r (E.j a) + k) (f (Voa.op D₁ a m v)) = Voa.op _ (E.j a) m (σ k (f v)) := by
  have e : f (Voa.op D₁ a m v) = prod (𝕜 := K) m (f (Voa.gen D₁ a) - Voa.gen D (E.j a)) (f v) +
      Voa.op D (E.j a) m (f v) := by
    rw [← Voa.prod_gen, VertexAlgHom.map_prod, map_sub, LinearMap.sub_apply, ← Voa.prod_gen, sub_add_cancel]
  have h1 := prod_mem_rankLT E.rank (E.lead a) hv m
  rw [e]
  refine ⟨add_mem (rankLT_mono (Nat.add_le_add_left (Nat.le_succ k) _) h1) (creation_mem_rankLT _ hm hv), ?_⟩
  rw [map_add, hσ.low _ _ h1, zero_add, hσ.op _ hm hv]

/-- The symbols of the elements of the image of the homomorphism are polynomials in the letters that are not eliminated,
that is, in the letters with `n = 0`. -/
private theorem count_symbol_hom {k : ℕ} {w : D₁.Voa} (hw : w ∈ rankLT D₁ (fun a => E.r (E.j a)) (k + 1)) :
    E.H.count (σ k (f w)) = 0 := by
  have hn : ∀ a, ∀ c ∈ (E.H.n a).support, D.par c = D.par a + Parity.even := E.H.isLetterProj.par_add_even
  have key : ∀ l : List (G₁ × ℤ), (∀ x ∈ l, x.2 < 0) →
      f (Voa.word D₁ l) ∈ rankLT D E.r (wordRank (fun a => E.r (E.j a)) l + 1) ∧
        E.H.count (σ (wordRank (fun a => E.r (E.j a)) l) (f (Voa.word D₁ l))) = 0 := by
    intro l
    induction l with
    | nil =>
      intro _
      have h1 : f (Voa.word D₁ []) = Voa.word D [] := f.map_vac
      rw [h1]
      refine ⟨word_mem_rankLT (l := []) (by simp) Nat.zero_lt_one, ?_⟩
      rw [wordRank_nil, Voa.word_nil, hσ.vac, LetterHomotopy.count, (isDerivation_letterDer hn).vac]
    | cons x l ih =>
      intro hl
      obtain ⟨hx, hl'⟩ := List.forall_mem_cons.mp hl
      obtain ⟨ih1, ih2⟩ := ih hl'
      obtain ⟨h1, h2⟩ := E.symbol_hom_op hσ x.1 hx ih1
      rw [Voa.word_cons, wordRank_cons, add_assoc]
      refine ⟨h1, ?_⟩
      rw [h2, LetterHomotopy.count, letterDer_op hn, E.n_zero, map_zero, map_zero, LinearMap.zero_apply, zero_add]
      change _ • Voa.op _ _ _ (E.H.count _) = 0
      rw [ih2, map_zero, smul_zero]
  refine LinearMap.mem_ker.mp ((Submodule.span_le (p := LinearMap.ker (E.H.count ∘ₗ σ k ∘ₗ f.toLinearMap))).mpr ?_ hw)
  rintro _ ⟨l, hl, hk, rfl⟩
  change E.H.count (σ k (f (Voa.word D₁ l))) = 0
  rcases (Nat.lt_succ_iff.mp hk).lt_or_eq with h | rfl
  · rw [hσ.low k _ (rankLT_mono h (key l hl).1), map_zero]
  · exact (key l hl).2

end EliminationData

/-! ### The theorem -/

namespace EliminationData.Letters

variable {E : EliminationData D D₁ f Q₀} {ρ : LetterRep D J} {ρ₁ : LetterRep D₁ J} {Q : Module.End K (D.extend ρ).Voa}
  (L : E.Letters ρ ρ₁ Q)
include L

/-- **Lifts of the polynomials in the letters that are not eliminated.** Let `s` be a combination of monomials
`a₁₍ₘ₁₎ ⋯ aᵣ₍ₘᵣ₎ m_j₍₋₁₎` of rank `k`. Then `pr(s)` is the symbol of the image of an element of the Weyl module
`weyl ρ₁`. -/
private theorem exists_lift_pr {σ : ℕ → (D.extend ρ).Voa →ₗ[K] SymbolAlgebra K (D.extend ρ).par}
    (hσ : IsSymbol (D.extend ρ) (Sum.elim E.r L.r') σ) {k : ℕ} {s : SymbolAlgebra K (D.extend ρ).par}
    (hs : s ∈ weylSpan (commOPE K (D.extend ρ).par) fun w => wordRank (Sum.elim E.r L.r') w = k ∧ True) :
    ∃ z ∈ weyl ρ₁, L.hom z ∈ rankLT (D.extend ρ) (Sum.elim E.r L.r') (k + 1) ∧
      σ k (L.hom z) = L.extend.H.pr s := by
  -- the polynomials with this property form a subspace, so it is enough to consider monomials
  let P : Submodule K (SymbolAlgebra K (D.extend ρ).par) := ((weyl ρ₁ ⊓ (rankLT (D.extend ρ) (Sum.elim E.r L.r')
    (k + 1)).comap L.hom.toLinearMap).map (σ k ∘ₗ L.hom.toLinearMap)).comap L.extend.H.pr.toLinearMap
  suffices h : s ∈ P by
    obtain ⟨z, ⟨h1, h2⟩, h3⟩ := h
    exact ⟨z, h1, h2, h3⟩
  refine (Submodule.span_le (p := P)).mpr ?_ hs
  rintro _ ⟨l, j, hl, ⟨rfl, -⟩, rfl⟩
  suffices h : ∃ z ∈ weyl ρ₁, L.hom z ∈ rankLT (D.extend ρ) (Sum.elim E.r L.r')
      (wordRank (Sum.elim E.r L.r') (weylList l j) + 1) ∧ σ (wordRank (Sum.elim E.r L.r') (weylList l j))
        (L.hom z) = L.extend.H.pr (Voa.word _ (weylList l j)) by
    obtain ⟨z, h1, h2, h3⟩ := h
    exact ⟨z, ⟨h1, h2⟩, h3⟩
  clear hs P
  induction l with
  | nil =>
    have e : L.hom (letterVec ρ₁ j) = Voa.word (D.extend ρ) (weylList [] j) := letterLift_letterVec L.hasOPE j
    refine ⟨letterVec ρ₁ j, letterVec_mem_weyl ρ₁ j, ?_, ?_⟩
    · rw [e]; exact word_mem_rankLT (weylList_neg (by simp) j) (Nat.lt_succ_self _)
    · rw [e, hσ.word _ (weylList_neg (by simp) j)]
      have h1 : L.extend.H.n (.inr j) = 0 := L.extend.n_zero (.inr j)
      have h2 := L.extend.H.pr_gen (.inr j)
      rw [h1, sub_zero, Finsupp.linearCombination_single, one_smul] at h2
      exact h2.symm
  | cons x l ih =>
    obtain ⟨hx, hl'⟩ := List.forall_mem_cons.mp hl
    obtain ⟨z, hz, h1, h2⟩ := ih hl'
    have e : weylList (x :: l) j = (.inl x.1, x.2) :: weylList l j := rfl
    rw [e, Voa.word_cons, wordRank_cons, add_assoc, ← Voa.prod_gen, VertexAlgHom.map_prod, L.extend.H.pr_gen]
    by_cases ha : x.1 ∈ Set.range E.j
    · -- a letter that is not eliminated
      obtain ⟨a, ha⟩ := ha
      obtain ⟨h3, h4⟩ := L.extend.symbol_hom_op hσ (.inl a) hx h1
      have h5 : L.extend.H.n (.inl (E.j a)) = 0 := L.extend.n_zero (.inl a)
      refine ⟨Voa.op _ (.inl a) x.2 z, op_mem_weyl ρ₁ a x.2 hz, ?_, ?_⟩
      · rw [← ha]; exact h3
      · rw [← ha]
        refine h4.trans ?_
        rw [h2]
        dsimp only
        rw [h5, sub_zero, Finsupp.linearCombination_single, one_smul, Voa.prod_gen]
        rfl
    · -- the homomorphism `pr` annihilates the other letters
      have h5 : L.extend.H.n (.inl x.1) = Finsupp.single (.inl x.1) 1 := L.extend.n_one _ (by
        rintro ⟨a | i, h⟩
        · exact ha ⟨a, Sum.inl_injective h⟩
        · exact Sum.inr_ne_inl h)
      refine ⟨0, zero_mem _, by rw [map_zero]; exact zero_mem _, ?_⟩
      dsimp only
      rw [h5, sub_self, map_zero, map_zero, map_zero, map_zero, LinearMap.zero_apply]

/-- **Elimination of generators for a perturbed differential.** Let the assumptions of the theorem on the elimination of
generators for Weyl modules hold for the differential `Q`. Let `Q'` be an operator with `Q'² = 0` that differs from `Q`
by terms that lower the rank. Let `Q'` preserve the Weyl module `weyl ρ` and the image of the homomorphism. If `x` is an
element of the Weyl module `weyl ρ` such that `Q'x` belongs to the image of the homomorphism, then `x` is the sum of the
image of an element of the Weyl module `weyl ρ₁` and of a vector `Q'y` with `y ∈ weyl ρ`. -/
theorem exists_weyl_eq_add_of_lower {Q' : Module.End K (D.extend ρ).Voa}
    (h1 : ∀ k, ∀ v ∈ rankLT (D.extend ρ) (Sum.elim E.r L.r') (k + 1),
      Q' v - Q v ∈ rankLT (D.extend ρ) (Sum.elim E.r L.r') k)
    (h2 : ∀ v, Q' (Q' v) = 0) (h3 : ∀ v ∈ weyl ρ, Q' v ∈ weyl ρ) (h4 : ∀ v, ∃ w, Q' (L.hom v) = L.hom w)
    {x : (D.extend ρ).Voa} (hx : x ∈ weyl ρ) (h : ∃ w, Q' x = L.hom w) :
    ∃ u ∈ weyl ρ₁, ∃ y ∈ weyl ρ, x = L.hom u + Q' y := by
  obtain ⟨σ, hσ⟩ := exists_isSymbol (E.lie.extend ρ) L.extend.rank
  set r : G ⊕ J → ℕ := Sum.elim E.r L.r'
  set H := L.extend.H with hH
  -- the two operators have the same leading part
  have hQ : ∀ {k v}, v ∈ rankLT (D.extend ρ) r (k + 1) →
      Q' v ∈ rankLT (D.extend ρ) r (k + 1) ∧ σ k (Q' v) = H.diff (σ k v) := fun {k v} hv => by
    obtain ⟨h5, h6⟩ := hσ.apply_derivation L.extend.rank L.extend.der H.d_mem L.extend.lead_Q hv
    have h7 := h1 k v hv
    rw [← sub_add_cancel (Q' v) (Q v)]
    refine ⟨add_mem (rankLT_mono (Nat.le_succ _) h7) h5, ?_⟩
    rw [map_add, hσ.low _ _ h7, h6, zero_add]; rfl
  -- the homotopy maps the fields of `D` to combinations of fields of `D`
  have hinl : ∀ {A : G → G →₀ K} {a : G} {c : G ⊕ J}, c ∈ ((A a).mapDomain (Sum.inl : G → G ⊕ J)).support →
      ∃ b, c = .inl b := fun hc => by
    classical
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
    exact ⟨b, rfl⟩
  suffices key : ∀ k, ∀ x ∈ weyl ρ, x ∈ rankLT (D.extend ρ) r k → (∃ w, Q' x = L.hom w) →
      ∃ u ∈ weyl ρ₁, ∃ y ∈ weyl ρ, x = L.hom u + Q' y by
    obtain ⟨k, hk⟩ := exists_mem_rankLT (ρ := r) x
    exact key k x hx hk h
  clear hx h x
  intro k
  induction k with
  | zero =>
    intro x _ hx _
    rw [rankLT_zero, Submodule.mem_bot] at hx
    exact ⟨0, zero_mem _, 0, zero_mem _, by rw [hx, map_zero, map_zero, add_zero]⟩
  | succ k ih =>
    rintro x hxw hx ⟨w, hw⟩
    have hs := hσ.mem_weylSpan (S := fun _ => True)
      (weylSpan_mono (fun _ h => ⟨h, trivial⟩) (mem_weylSpan_of_mem_rankLT L.extend.rank hxw hx))
    -- the symbol of `Q'x` is a polynomial in the letters that are not eliminated
    have e2 : H.count (H.diff (σ k x)) = 0 := by
      rw [← (hQ hx).2, hw]
      refine L.extend.count_symbol_hom hσ ?_
      exact ((hom_injective_of_symbol L.extend.lie L.extend.lie₁ L.extend.rank L.extend.j_inj L.extend.rank₁
        L.extend.par L.extend.lead).2 _ w).mp (hw ▸ (hQ hx).1)
    obtain ⟨u, hu, e3⟩ := H.exists_eq_pr_add
      (P := weylSpan (commOPE K (D.extend ρ).par) fun w => wordRank r w = k ∧ True)
      (fun y hy => letterDer_mem_weylSpan (A := H.n) H.isLetterProj.par_add_even
        (fun a c hc => hinl (A := E.H.n) (by rw [← E.H.extend_n_inl ρ.par L.r' a]; exact hc))
        (fun a c hc => (H.n_mem _ c hc).2) (E.H.extend_n_inr ρ.par L.r') hy) hs e2
    -- lifts of the two terms
    obtain ⟨z, hz, hz1, hz2⟩ := L.exists_lift_pr hσ hs
    obtain ⟨y, hy, ey⟩ := hσ.exists_weylSpan (letterDer_mem_weylSpan (A := H.k) (π := Parity.odd)
      (fun a c hc => (H.k_mem a c hc).1) (fun a c hc => hinl (A := E.H.k) hc) (fun a c hc => (H.k_mem _ c hc).2)
      (fun j => rfl) hu)
    have hyw : y ∈ weyl ρ := weylSpan_le_weyl ρ hy
    have hyr := weylSpan_le_rankLT hy
    have hzw : L.hom z ∈ weyl ρ := letterLift_mem_weyl L.hasOPE hz
    obtain ⟨w', hw'⟩ := h4 z
    obtain ⟨u', hu', y', hy', e6⟩ := ih (x - L.hom z - Q' y) (sub_mem (sub_mem hxw hzw) (h3 y hyw))
      (hσ.ker k _ (sub_mem (sub_mem hx hz1) (hQ hyr).1) (by
        rw [map_sub, map_sub, hz2, (hQ hyr).2, ey, sub_sub, ← hH]
        exact sub_eq_zero.mpr e3))
      ⟨w - w', by rw [map_sub, map_sub, h2, sub_zero, hw, hw', map_sub]⟩
    refine ⟨z + u', add_mem hz hu', y + y', add_mem hyw hy', ?_⟩
    rw [map_add, map_add, show x = x - L.hom z - Q' y + (L.hom z + Q' y) by abel, e6]
    abel

end EliminationData.Letters

end W1Infinity.BRST.LinearOPE
