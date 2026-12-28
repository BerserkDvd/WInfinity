module

public import W1Infinity.BRST.SymbolsBasic

import W1Infinity.VertexAlgebra.Basic

/-!
# Leading parts of products, derivations and homomorphisms

Let `ρ` be a rank of the generators of `D`, and let `σ` be symbols of the vectors of `Voa D` (`IsSymbol D ρ σ`).

* `IsSymbol.prod`: the symbol of a product `x₍ₙ₎y` is the product of the symbols.
* `IsSymbol.apply_derivation`: let `Q` be a derivation of `Voa D` with `Qa = ∑_c A_ac c` up to vectors of rank smaller
  than `ρ(a)`, where `c` runs over generators of the rank `ρ(a)`. Then the symbol of `Qv` is the image of the symbol
  of `v` under the derivation `letterDer D.par π A` of the algebra of symbols.
* `IsSymbol.apply_hom`: the corresponding statement for a homomorphism and a linear substitution of the letters.

*Proofs.* It is enough to consider words, and one can use induction on the length. For the product of a word `a₍ₘ₎x`
with a vector `y` one applies the iterate formula in `Voa D` and in the algebra of symbols. The terms `x₍ᵢ₎(a₍ⱼ₎y)`
with `j ≥ 0` have a lower rank, and they vanish in the algebra of symbols.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra

namespace LinearOPE

variable {R G : Type*} [CommRing R] [Algebra ℚ R] {D : LinearOPE R G} {ρ : G → ℕ}

namespace IsSymbol

variable {σ : ℕ → D.Voa →ₗ[R] SymbolAlgebra R D.par} (hσ : IsSymbol D ρ σ)
include hσ

/-- The symbol of the product of a word and a vector. -/
private theorem prod_word (hρ : IsRank D ρ) {l : ℕ} {y : D.Voa} (hy : y ∈ rankLT D ρ (l + 1)) (w : List (G × ℤ))
    (hw : ∀ x ∈ w, x.2 < 0) : ∀ n : ℤ, σ (wordRank ρ w + l) (VertexSuperAlgebra.prod (𝕜 := R) n (Voa.word D w) y) =
      VertexSuperAlgebra.prod (𝕜 := R) n (σ (wordRank ρ w) (Voa.word D w)) (σ l y) := by
  induction w with
  | nil =>
    intro n
    rw [wordRank_nil, Nat.zero_add, Voa.word_nil, hσ.vac, ← Voa.vac_eq, ← Voa.vac_eq]
    by_cases h : n = -1
    · rw [h, vac_neg_one, vac_neg_one]
    · rw [vac_prod_ne _ _ h, vac_prod_ne _ _ h, map_zero]
  | cons c w ih =>
    intro n
    obtain ⟨a, m⟩ := c
    have hm : m < 0 := hw (a, m) (by simp)
    have hw' : ∀ x ∈ w, x.2 < 0 := fun x hx => hw x (by simp [hx])
    have hx := word_mem_rankLT (D := D) hw' (Nat.lt_succ_self (wordRank ρ w))
    -- the terms `x₍ᵢ₎(a₍ⱼ₎y)` of the iterate formula
    have h1 : ∀ j : ℕ, σ (ρ a + wordRank ρ w + l) (VertexSuperAlgebra.prod (𝕜 := R) (n + m - j) (Voa.word D w)
        (VertexSuperAlgebra.prod (𝕜 := R) (j : ℤ) (Voa.gen D a) y)) = 0 := fun j => by
      refine hσ.low _ _ ?_
      have h2 := op_nonneg_mem_rankLT hρ a (Int.natCast_nonneg j) hy
      rw [Voa.prod_gen]
      rcases h3 : ρ a + l with _ | k
      · rw [h3, rankLT_zero, Submodule.mem_bot] at h2
        rw [h2, map_zero]; exact zero_mem _
      · rw [h3] at h2
        exact rankLT_mono (by omega) (prod_mem_rankLT hρ hx h2 _)
    obtain ⟨N₁, hN₁⟩ := truncation_nat (𝕜 := R) (Voa.word D w) y n
    obtain ⟨N₂, hN₂⟩ := truncation_nat (𝕜 := R) (Voa.gen D a) y 0
    have h2 : σ (ρ a + wordRank ρ w) (VertexSuperAlgebra.prod (𝕜 := R) m (Voa.gen D a) (Voa.word D w)) =
        VertexSuperAlgebra.prod (𝕜 := R) m (Voa.gen (commOPE R D.par) a) (σ (wordRank ρ w) (Voa.word D w)) := by
      rw [Voa.prod_gen, Voa.prod_gen]; exact hσ.op a hm hx
    rw [show wordRank ρ ((a, m) :: w) = ρ a + wordRank ρ w from wordRank_cons ρ _ _, Voa.word_cons, ← Voa.prod_gen, h2,
      borcherds_iterate (𝕜 := R) y m n (Voa.gen_homog D a) (Voa.word_homog D w), map_finiteSum_add (σ _)
        ⟨max N₁ N₂, fun j hj => by
          rw [hN₁ j (le_trans (le_max_left _ _) hj), show (j : ℤ) = 0 + j by omega,
            hN₂ j (le_trans (le_max_right _ _) hj), map_zero, map_zero, smul_zero, sub_zero, smul_zero]⟩,
      borcherds_iterate (𝕜 := R) _ m n (Voa.gen_homog (commOPE R D.par) a) (hσ.word_homog hw')]
    refine finiteSum_congr fun j => ?_
    rw [map_smul, map_sub, map_smul, h1, prod_nonneg_eq_zero _ (σ l y) (Int.natCast_nonneg j), map_zero,
      ← ih hw' (n + j), Voa.prod_gen, Voa.prod_gen, Nat.add_assoc,
      hσ.op a (by omega) (rankLT_mono (by omega) (prod_mem_rankLT hρ hx hy _))]
    rfl

/-- **The symbol of a product is the product of the symbols.** -/
theorem prod (hρ : IsRank D ρ) {k l : ℕ} {x y : D.Voa} (hx : x ∈ rankLT D ρ (k + 1)) (hy : y ∈ rankLT D ρ (l + 1))
    (n : ℤ) :
    σ (k + l) (VertexSuperAlgebra.prod (𝕜 := R) n x y) = VertexSuperAlgebra.prod (𝕜 := R) n (σ k x) (σ l y) := by
  refine hσ.eq_of_word (f := σ (k + l) ∘ₗ (VertexSuperAlgebra.prod (𝕜 := R) n).flip y)
    (g := (VertexSuperAlgebra.prod (𝕜 := R) n).flip (σ l y)) (fun v hv => hσ.low _ _ (prod_mem_rankLT hρ hv hy n))
    (fun w hw hk => ?_) hx
  subst hk
  exact hσ.prod_word hρ hy w hw n

/-! ### Leading parts of derivations and homomorphisms -/

/-- The rank and the symbol of a vector that is a linear combination of generators of the rank `k` up to vectors of
lower rank. -/
private theorem of_sub_mem {k : ℕ} {l : G →₀ R} (hl : ∀ c ∈ l.support, ρ c = k) {v : D.Voa}
    (hv : v - Finsupp.linearCombination R (Voa.gen D) l ∈ rankLT D ρ k) :
    v ∈ rankLT D ρ (k + 1) ∧ σ k v = Finsupp.linearCombination R (Voa.gen (commOPE R D.par)) l := by
  refine ⟨?_, ?_⟩
  · rw [← sub_add_cancel v (Finsupp.linearCombination R (Voa.gen D) l)]
    exact add_mem (rankLT_mono (Nat.le_succ _) hv) (linComb_mem_rankLT hl)
  · rw [← hσ.linComb hl, ← sub_eq_zero, ← map_sub]
    exact hσ.low _ _ hv

/-- **The leading part of a derivation.** Let `Q` be a derivation of `Voa D` with `Qa = ∑_c A_ac c` up to vectors of
rank smaller than `ρ(a)`, where `c` runs over generators of the rank `ρ(a)`. Then `Q` does not raise the rank, and the
symbol of `Qv` is the image of the symbol of `v` under the derivation `letterDer D.par π A` of the algebra of
symbols. -/
theorem apply_derivation (hρ : IsRank D ρ) {π : Parity} {Q : Module.End R D.Voa} (hQ : IsDerivation D π Q)
    {A : G → G →₀ R} (hA : ∀ a, ∀ c ∈ (A a).support, D.par c = D.par a + π ∧ ρ c = ρ a)
    (hQA : ∀ a, Q (Voa.gen D a) - Finsupp.linearCombination R (Voa.gen D) (A a) ∈ rankLT D ρ (ρ a)) {k : ℕ} {v : D.Voa}
    (hv : v ∈ rankLT D ρ (k + 1)) : Q v ∈ rankLT D ρ (k + 1) ∧ σ k (Q v) = letterDer D.par π A (σ k v) := by
  have hA' : ∀ a, ∀ c ∈ (A a).support, D.par c = D.par a + π := fun a c hc => (hA a c hc).1
  have h1 := fun a => hσ.of_sub_mem (fun c hc => (hA a c hc).2) (hQA a)
  have hQk : ∀ {k : ℕ} {v : D.Voa}, v ∈ rankLT D ρ k → Q v ∈ rankLT D ρ k := hQ.mem_rankLT hρ fun a => (h1 a).1
  have key : ∀ w : List (G × ℤ), (∀ x ∈ w, x.2 < 0) →
      σ (wordRank ρ w) (Q (Voa.word D w)) = letterDer D.par π A (σ (wordRank ρ w) (Voa.word D w)) := by
    intro w
    induction w with
    | nil => intro _; rw [Voa.word_nil, hQ.vac, wordRank_nil, hσ.vac, map_zero, (isDerivation_letterDer hA').vac]
    | cons c w ih =>
      intro hw
      obtain ⟨a, m⟩ := c
      have hm : m < 0 := hw (a, m) (by simp)
      have hw' : ∀ x ∈ w, x.2 < 0 := fun x hx => hw x (by simp [hx])
      have hx := word_mem_rankLT (D := D) hw' (Nat.lt_succ_self (wordRank ρ w))
      rw [show wordRank ρ ((a, m) :: w) = ρ a + wordRank ρ w from wordRank_cons ρ _ _, Voa.word_cons, hQ.op, map_add,
        map_smul, hσ.prod hρ (h1 a).1 hx, (h1 a).2, hσ.op a hm (hQk hx), hσ.op a hm hx, ih hw', letterDer_op hA']
  refine ⟨hQk hv, hσ.eq_of_word (f := σ k ∘ₗ Q) (g := letterDer D.par π A) (fun v hv => hσ.low k _ (hQk hv))
    (fun w hw hk => ?_) hv⟩
  subst hk
  exact key w hw

omit hσ in
/-- **The leading part of a homomorphism.** Let `f : Voa D₁ → Voa D` be a homomorphism with `f(a) = ∑_c A_ac c` up to
vectors of rank smaller than `ρ₁(a)`, where `c` runs over generators of the rank `ρ₁(a)`. Then `f` does not raise the
rank, and the symbol of `f(v)` is the image of the symbol of `v` under the linear substitution `A`. -/
theorem apply_hom {G₁ : Type*} {D₁ : LinearOPE R G₁} {ρ₁ : G₁ → ℕ} {σ₁ : ℕ → D₁.Voa →ₗ[R] SymbolAlgebra R D₁.par}
    (hσ₁ : IsSymbol D₁ ρ₁ σ₁) (hσ : IsSymbol D ρ σ) (hρ : IsRank D ρ) {f : VertexAlgHom R D₁.Voa D.Voa}
    {A : G₁ → G →₀ R} (hA : ∀ a, ∀ c ∈ (A a).support, D.par c = D₁.par a)
    (hA' : ∀ a, ∀ c ∈ (A a).support, ρ c = ρ₁ a)
    (hf : ∀ a, f (Voa.gen D₁ a) - Finsupp.linearCombination R (Voa.gen D) (A a) ∈ rankLT D ρ (ρ₁ a)) {k : ℕ}
    {v : D₁.Voa} (hv : v ∈ rankLT D₁ ρ₁ (k + 1)) :
    f v ∈ rankLT D ρ (k + 1) ∧ σ k (f v) = letterHom A hA (σ₁ k v) := by
  have h1 := fun a => hσ.of_sub_mem (hA' a) (hf a)
  have key : ∀ w : List (G₁ × ℤ), (∀ x ∈ w, x.2 < 0) → f (Voa.word D₁ w) ∈ rankLT D ρ (wordRank ρ₁ w + 1) ∧
      σ (wordRank ρ₁ w) (f (Voa.word D₁ w)) = letterHom A hA (σ₁ (wordRank ρ₁ w) (Voa.word D₁ w)) := by
    intro w
    induction w with
    | nil =>
      intro _
      rw [Voa.word_nil, wordRank_nil, hσ₁.vac, ← Voa.vac_eq, ← Voa.vac_eq, f.map_vac, VertexAlgHom.map_vac]
      exact ⟨word_mem_rankLT (l := []) (by simp) Nat.zero_lt_one, hσ.vac⟩
    | cons c w ih =>
      intro hw
      obtain ⟨a, m⟩ := c
      have hm : m < 0 := hw (a, m) (by simp)
      have hw' : ∀ x ∈ w, x.2 < 0 := fun x hx => hw x (by simp [hx])
      have hx := word_mem_rankLT (D := D₁) hw' (Nat.lt_succ_self (wordRank ρ₁ w))
      obtain ⟨ih1, ih2⟩ := ih hw'
      have e : f (Voa.op D₁ a m (Voa.word D₁ w)) =
          VertexSuperAlgebra.prod (𝕜 := R) m (f (Voa.gen D₁ a)) (f (Voa.word D₁ w)) := by
        rw [← Voa.prod_gen, f.map_prod]
      rw [show wordRank ρ₁ ((a, m) :: w) = ρ₁ a + wordRank ρ₁ w from wordRank_cons ρ₁ _ _, Voa.word_cons, e]
      refine ⟨rankLT_mono (by omega) (prod_mem_rankLT hρ (h1 a).1 ih1 m), ?_⟩
      rw [hσ.prod hρ (h1 a).1 ih1, (h1 a).2, hσ₁.op a hm hx, ih2, letterHom_op]
  have h3 : ∀ {k : ℕ} {v : D₁.Voa}, v ∈ rankLT D₁ ρ₁ k → f v ∈ rankLT D ρ k := fun {k v} hv => by
    refine (Submodule.span_le (p := (rankLT D ρ k).comap f.toLinearMap)).mpr ?_ hv
    rintro _ ⟨w, hw, hk, rfl⟩
    exact rankLT_mono hk (key w hw).1
  refine ⟨h3 hv, hσ₁.eq_of_word (f := σ k ∘ₗ f.toLinearMap) (g := (letterHom A hA).toLinearMap)
    (fun v hv => hσ.low k _ (h3 hv)) (fun w hw hk => ?_) hv⟩
  subst hk
  exact (key w hw).2

end IsSymbol

end LinearOPE

end W1Infinity.BRST
