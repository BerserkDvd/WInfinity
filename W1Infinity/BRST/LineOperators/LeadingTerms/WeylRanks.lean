module

public import W1Infinity.BRST.Weyl.LettersVanishing
public import W1Infinity.BRST.LineOperators.Spaces.HookExactness

import Mathlib.Algebra.CharP.Algebra

/-!
# Exactness with ranks for Weyl modules

Let `D.extend ρ` be a list of linear operator products with letters `m_j`, and let the generators have ranks. The Weyl
module `weyl ρ` is spanned by the words `a₁₍ₘ₁₎ ⋯ aᵣ₍ₘᵣ₎ m_j` in creation operators. Let `Q` be a differential such
that the closed vectors of a degree different from zero are exact (`ExactnessData`). This file contains the
corresponding statement for Weyl modules, with bounds for the ranks.

* `transl_mem_rankLT`, `letterShift_mem_rankLT`, `weylProj_mem_rankLT`: the translation operator, the shift of the
  modes of the letters, and the projection to the Weyl module do not raise the rank. This can be checked on words
  (`map_rankLT_of_word`).
* `prod_mem_rankLT_of_le`: a bound for the rank of a product.
* `ExactnessData.Letters.exists_weyl_apply_eq_rankLT`: **let `v` be an element of the Weyl module with `Qv = 0`, with
  a degree `e ≠ 0` and with a rank smaller than `k`. Then `v = Qu` for an element `u` of the Weyl module of the degree
  `e - 1` whose rank is smaller than `k`.**

*Proof.* In the algebra with letters there is a vector `u` of rank smaller than `k` with `v = Qu`
(`ExactnessData.exists_apply_eq_rankLT`). The part of `u` with exactly one letter, its projection to the Weyl module
and its component of the degree `e - 1` have the same image under `Q`, and all these operations do not raise the rank.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.LinearOPE

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra

/-! ### Operators that do not raise the rank -/

section Rank

variable {R G J : Type*} [CommRing R]

/-- A linear map does not raise the rank, if this is true for the words in creation operators. -/
theorem map_rankLT_of_word {G' : Type*} {D : LinearOPE R G} {D' : LinearOPE R G'} {r : G → ℕ} {r' : G' → ℕ}
    {F : D.Voa →ₗ[R] D'.Voa} (hF : ∀ l : List (G × ℤ), (∀ x ∈ l, x.2 < 0) →
      F (Voa.word D l) ∈ rankLT D' r' (wordRank r l + 1)) {k : ℕ} {v : D.Voa} (hv : v ∈ rankLT D r k) :
    F v ∈ rankLT D' r' k := by
  refine (Submodule.span_le (p := (rankLT D' r' k).comap F)).mpr ?_ hv
  rintro _ ⟨l, hl, hk, rfl⟩
  exact rankLT_mono hk (hF l hl)

/-- **The translation operator does not raise the rank.** -/
theorem transl_mem_rankLT {D : LinearOPE R G} {r : G → ℕ} {k : ℕ} {v : D.Voa} (hv : v ∈ rankLT D r k) :
    Voa.transl D v ∈ rankLT D r k := by
  refine map_rankLT_of_word (F := Voa.transl D) (fun l => ?_) hv
  induction l with
  | nil => intro _; rw [Voa.word_nil, Voa.transl_vac]; exact zero_mem _
  | cons x l ih =>
    intro hl
    obtain ⟨hx, hl'⟩ := List.forall_mem_cons.mp hl
    rw [Voa.word_cons, sub_eq_iff_eq_add.mp (Voa.transl_op D x.1 x.2 (Voa.word D l)), wordRank_cons, add_assoc]
    refine add_mem (Submodule.smul_mem _ _ ?_) (creation_mem_rankLT x.1 hx (ih hl'))
    exact creation_mem_rankLT x.1 (by omega) (word_mem_rankLT hl' (Nat.lt_succ_self _))

/-- The rank of a product `x₍ₙ₎y`, if the rank of `x` is at most `a` and the rank of `y` is smaller than `k`. -/
theorem prod_mem_rankLT_of_le [Algebra ℚ R] {D : LinearOPE R G} {r : G → ℕ} (hr : IsRank D r) {a k : ℕ} {x y : D.Voa}
    (hx : x ∈ rankLT D r (a + 1)) (hy : y ∈ rankLT D r k) (n : ℤ) : prod (𝕜 := R) n x y ∈ rankLT D r (a + k) := by
  rcases k with _ | k
  · rw [rankLT_zero, Submodule.mem_bot] at hy
    rw [hy, map_zero]; exact zero_mem _
  · have h := prod_mem_rankLT hr hx hy n
    rwa [add_right_comm] at h

variable {D : LinearOPE R G} {ρ : LetterRep D J} {r : G ⊕ J → ℕ}

/-- **The shift of the modes of the letters does not raise the rank.** -/
theorem letterShift_mem_rankLT (hr : IsRank (D.extend ρ) r) {k : ℕ} {v : (D.extend ρ).Voa}
    (hv : v ∈ rankLT (D.extend ρ) r k) : letterShift ρ v ∈ rankLT (D.extend ρ) r k := by
  refine map_rankLT_of_word (F := letterShift ρ) (fun l => ?_) hv
  induction l with
  | nil => intro _; rw [Voa.word_nil, letterShift_vac]; exact word_mem_rankLT (l := []) (by simp) (by simp)
  | cons x l ih =>
    intro hl
    obtain ⟨-, hl'⟩ := List.forall_mem_cons.mp hl
    obtain ⟨a | j, m⟩ := x
    · rw [Voa.word_cons, letterShift_inl, wordRank_cons, add_assoc]
      exact op_mem_rankLT hr _ _ (ih hl')
    · rw [Voa.word_cons, letterShift_inr, wordRank_cons, add_assoc]
      exact op_mem_rankLT hr _ _ (ih hl')

/-- **The projection to the Weyl module does not raise the rank.** -/
theorem weylProj_mem_rankLT [Algebra ℚ R] (hr : IsRank (D.extend ρ) r) (N : ℕ) {k : ℕ} {v : (D.extend ρ).Voa}
    (hv : v ∈ rankLT (D.extend ρ) r k) : weylProj ρ N v ∈ rankLT (D.extend ρ) r k := by
  have hpow : ∀ {F : Module.End R (D.extend ρ).Voa}, (∀ v ∈ rankLT (D.extend ρ) r k, F v ∈ rankLT (D.extend ρ) r k) →
      ∀ (i : ℕ), ∀ v ∈ rankLT (D.extend ρ) r k, (F ^ i) v ∈ rankLT (D.extend ρ) r k := fun {F} hF i => by
    induction i with
    | zero => exact fun v hv => hv
    | succ i ih => exact fun v hv => by rw [pow_succ', mul_apply_eq_comp]; exact hF _ (ih v hv)
  rw [weylProj, LinearMap.sum_apply]
  refine sum_mem fun i _ => Submodule.smul_mem _ _ ?_
  rw [mul_apply_eq_comp]
  exact hpow (fun v hv => transl_mem_rankLT hv) i _ (hpow (fun v hv => letterShift_mem_rankLT hr hv) i v hv)

end Rank

/-! ### Exactness -/

variable {K G J : Type*} [Field K] [Algebra ℚ K] {D : LinearOPE K G} {Q₀ : Module.End K D.Voa}

/-- **Closed vectors of a degree different from zero are exact, for the Weyl modules, with ranks.** Let `v` be an
element of the Weyl module with `Qv = 0`, with a degree `e ≠ 0` and with a rank smaller than `k`. Then `v = Qu` for an
element `u` of the Weyl module of the degree `e - 1` whose rank is smaller than `k`. -/
theorem ExactnessData.Letters.exists_weyl_apply_eq_rankLT {X : ExactnessData D Q₀} {ρ : LetterRep D J}
    {Q : Module.End K (D.extend ρ).Voa} (L : X.Letters ρ Q) {e : ℤ} (he : e ≠ 0) {k : ℕ} {v : (D.extend ρ).Voa}
    (hv : v ∈ weyl ρ) (hk : v ∈ rankLT (D.extend ρ) (Sum.elim X.r L.r') k)
    (hve : v ∈ degSpan (D.extend ρ) (Sum.elim X.g fun _ => 0) e) (h0 : Q v = 0) :
    ∃ u ∈ weyl ρ, u ∈ rankLT (D.extend ρ) (Sum.elim X.r L.r') k ∧
      u ∈ degSpan (D.extend ρ) (Sum.elim X.g fun _ => 0) (e - 1) ∧ Q u = v := by
  have : CharZero K := algebraRat.charZero K
  obtain ⟨u, huk, -, rfl⟩ := L.extend.exists_apply_eq_rankLT he k hk hve h0
  have huk' : u ∈ rankLT (D.extend ρ) (Sum.elim X.r L.r') k := huk
  -- the part of `u` with one letter
  have h1 : rankLT (D.extend ρ) (Sum.elim X.r L.r') k ≤
      ⨆ i, letterPart ρ i ⊓ rankLT (D.extend ρ) (Sum.elim X.r L.r') k := by
    conv_lhs => rw [rankLT]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨l, hl, hk, rfl⟩
    exact Submodule.mem_iSup_of_mem _ ⟨Submodule.subset_span ⟨l, rfl, rfl⟩, word_mem_rankLT hl hk⟩
  obtain ⟨u₁, hu₁, e₁⟩ := exists_component (iSupIndep_letterPart ρ)
    (S := fun i => letterPart ρ i ⊓ rankLT (D.extend ρ) (Sum.elim X.r L.r') k) (Q := Q)
    (fun _ _ hv => L.diff.mem_letterPart hv.1) (h1 huk') (i := 1) (weyl_le_oneLetter hv)
  -- its projection to the Weyl module
  obtain ⟨N, hN⟩ := exists_weylProj_mem hu₁.1
  set u₂ := weylProj ρ (N + 1) u₁
  have hu₂ : u₂ ∈ weyl ρ ⊓ rankLT (D.extend ρ) (Sum.elim X.r L.r') k :=
    ⟨hN _ (by omega), weylProj_mem_rankLT L.extend.rank _ hu₁.2⟩
  have e₂ : Q u₂ = Q u := by
    rw [← mul_apply_eq_comp, (commute_weylProj L.diff.commute_transl L.diff.commute_letterShift _).eq,
      mul_apply_eq_comp, e₁, weylProj_of_mem hv]
  -- its part of the degree `e - 1`
  have hg : ModeAlg.IsDegree K (D.extend ρ) fun x _ => ((Sum.elim X.g (fun _ => 0) x : ℤ) : K) := L.extend.degree
  have h2 : weyl ρ ⊓ rankLT (D.extend ρ) (Sum.elim X.r L.r') k ≤ ⨆ e : ℤ,
      (weyl ρ ⊓ rankLT (D.extend ρ) (Sum.elim X.r L.r') k) ⊓ degSpan (D.extend ρ) (Sum.elim X.g fun _ => 0) e := by
    refine Cohomology.le_iSup_inf (D := fun _ : Unit => degOp (δ := fun a _ => Sum.elim X.g (fun _ => 0) a) hg)
      (μ := fun (e : ℤ) _ => (e : K)) (fun _ _ h => Int.cast_injective (congrFun h ()))
      (fun e x hx _ => (mem_degSpan_iff hg).mp hx) ?_ fun _ x hx => ⟨?_, ?_⟩
    · rw [eq_top_iff, ← Voa.span_word (D.extend ρ), Submodule.span_le]
      rintro _ ⟨l, hl, rfl⟩
      exact Submodule.mem_iSup_of_mem _ (Submodule.subset_span ⟨l, hl, rfl, rfl⟩)
    · refine (iSup_le fun e y hy => ?_ : ⨆ e, weyl ρ ⊓ degSpan (D.extend ρ) (Sum.elim X.g fun _ => 0) e ≤
        (weyl ρ).comap (degOp (δ := fun a _ => Sum.elim X.g (fun _ => 0) a) hg)) (weyl_le_iSup_degSpan ρ _ hx.1)
      rw [Submodule.mem_comap, (mem_degSpan_iff hg).mp hy.2]
      exact Submodule.smul_mem _ _ hy.1
    · refine map_rankLT_of_word (F := degOp (δ := fun a _ => Sum.elim X.g (fun _ => 0) a) hg) (fun l hl => ?_) hx.2
      rw [degOp_word]
      exact Submodule.smul_mem _ _ (word_mem_rankLT hl (Nat.lt_succ_self _))
  obtain ⟨u₃, hu₃, e₃⟩ := exists_component (iSupIndep_degSpan hg) (Q := Q)
    (S := fun e => (weyl ρ ⊓ rankLT (D.extend ρ) (Sum.elim X.r L.r') k) ⊓
      degSpan (D.extend ρ) (Sum.elim X.g fun _ => 0) (e - 1))
    (fun e v hv => by
      have h := L.extend.der.mem_degSpan L.extend.degree L.extend.degree_Q hv.2
      rwa [sub_add_cancel] at h)
    ((h2.trans (iSup_le fun e => le_iSup_of_le (e + 1) (by rw [add_sub_cancel_right]))) hu₂) (i := e) (e₂ ▸ hve)
  exact ⟨u₃, hu₃.1.1, hu₃.1.2, hu₃.2, e₃.trans e₂⟩

end W1Infinity.BRST.LinearOPE
