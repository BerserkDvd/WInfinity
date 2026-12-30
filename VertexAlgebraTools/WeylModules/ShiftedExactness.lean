module

public import VertexAlgebraTools.LeadingTerms.ModeHomotopies
public import VertexAlgebraTools.WeylModules.Words

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Abel

/-!
# Exactness for operators whose leading part shifts the modes

Let `D` be a list of linear operator products with skew-symmetry and the Jacobi identity (`IsLie D`), let `D.extend ρ`
be this list with letters `m_j`, and let the generators have ranks `r`. The file `LeadingTerms.LinearComplexes` contains
a theorem on odd derivations `Q` with `Q² = 0` (`exists_apply_eq_of_closed`). There `Q` maps `a₍ₘ₎` to a combination of
modes `c₍ₘ₎` with the same `m`, up to terms of lower rank. This file contains a version of the theorem for operators `Q`
that shift the modes. Such an operator does not have to be a derivation or to commute with the translation operator.

*The assumptions* (`PairedLeading`). Some of the creation operators `x = a₍ₘ₎` of the fields of `D` have a partner
`δ(x)`, which is a creation operator of the same rank and of the opposite parity. Different operators have different
partners, and the partners do not have partners. For an element `v` of the Weyl module

    Q(xv) = ε_x δ(x)v + (-1)^{|x|} x(Qv) + (terms of lower rank)

with numbers `ε_x ≠ 0`, and the first term is absent if `x` does not have a partner. Moreover `Q m_j` has a lower rank
than `m_j`. The generators have degrees such that the partner of an operator of the degree `g` has the degree `g + 1`.
Every creation operator of a degree different from zero has a partner or is a partner.

* `PairedLeading.exists_weyl_apply_eq`: **let `Q² = 0`, let `Q` preserve the Weyl module and raise the degree by one,
  and let the degree be compatible with the operator products. Let `v` be in the Weyl module, with `Qv = 0`, a degree
  `e ≠ 0` and a rank `< k`. Then `v = Qu` for a `u` in the Weyl module, with the degree `e - 1` and a rank `< k`.**

*Proof.* The symbol of `Qv` is `d(σ(v))`, where `σ(v)` is the symbol of `v` and `d` is the derivation of the polynomials
with `d(x) = ε_x δ(x)`. So `dσ(v) = 0`. A monomial of a degree different from zero contains a paired letter. So
`σ(v) = d(κs)`, where `κ` is the homotopy of the file `LeadingTerms.ModeHomotopies` and `s` is a combination of
monomials of the same rank and degree. The polynomial `κs` is the symbol of an element `y` of the Weyl module, and the
rank of `v - Qy` is smaller than the rank of `v`. The statement follows by induction on the rank.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.LinearOPE

open VertexSuperAlgebra

variable {K G J : Type*} [Field K] [Algebra ℚ K] {D : LinearOPE K G}

/-- **Operators whose leading part pairs the creation operators.** The partial function `δ` assigns partners to some of
the creation operators `x = a₍ₘ₎` of the fields of `D`. The partners are creation operators of the opposite parity and
of the same rank, and their degree is larger by one. For the elements `v` of the Weyl module `Q(xv)` is equal to
`ε_x δ(x)v + (-1)^{|x|} x(Qv)` up to terms of lower rank, and `Q m_j` has a lower rank than the letter `m_j`. Every
creation operator of a degree different from zero has a partner or is a partner. -/
structure PairedLeading (ρ : LetterRep D J) (r : G ⊕ J → ℕ) (g : G ⊕ J → ℤ)
    (δ : (G ⊕ J) × ℤ → Option ((G ⊕ J) × ℤ)) (ε : (G ⊕ J) × ℤ → K) (Q : Module.End K (D.extend ρ).Voa) : Prop where
  /-- The partners are creation operators of the opposite parity, and different operators have different partners. -/
  pairing : ModePairing (D.extend ρ).par δ
  /-- The coefficients are not zero. -/
  ne_zero : ∀ x, ε x ≠ 0
  /-- The letters `m_j` do not have partners. -/
  source : ∀ j m, δ (.inr j, m) = none
  /-- The partners are operators of fields of `D`. They have the same rank, and their degree is larger by one. -/
  target : ∀ a m y, m < 0 → δ (.inl a, m) = some y →
    (∃ b, y.1 = .inl b) ∧ r y.1 = r (.inl a) ∧ g y.1 = g (.inl a) + 1
  /-- The creation operators of a degree different from zero are paired. -/
  paired : ∀ a m, m < 0 → g a ≠ 0 → IsPaired δ (a, m)
  /-- The leading part of the supercommutator of `Q` with a creation operator. -/
  lead : ∀ a m k v, m < 0 → v ∈ weyl ρ → v ∈ rankLT (D.extend ρ) r (k + 1) → Q (Voa.op _ (.inl a) m v) -
    ((δ (.inl a, m)).elim 0 fun y => ε (.inl a, m) • Voa.op _ y.1 y.2 v) -
      sgn K (D.par a) • Voa.op _ (.inl a) m (Q v) ∈ rankLT (D.extend ρ) r (r (.inl a) + k)
  /-- The vector `Q m_j` has a lower rank than `m_j`. -/
  letter : ∀ j, Q (letterVec ρ j) ∈ rankLT (D.extend ρ) r (r (.inr j))

namespace PairedLeading

variable {ρ : LetterRep D J} {r : G ⊕ J → ℕ} {g : G ⊕ J → ℤ} {δ : (G ⊕ J) × ℤ → Option ((G ⊕ J) × ℤ)}
  {ε : (G ⊕ J) × ℤ → K} {Q : Module.End K (D.extend ρ).Voa} (h : PairedLeading ρ r g δ ε Q)
  {d κ : Module.End K (SymbolAlgebra K (D.extend ρ).par)} (H : IsPairHomotopy (D.extend ρ).par δ ε d κ)
include h H

/-- The symbol of `Qv` for an element `v` of the Weyl module is the image of the symbol of `v` under the derivation `d`
that maps `x` to `ε_x δ(x)`. The operator `Q` does not raise the rank. -/
private theorem symbol {σ : ℕ → (D.extend ρ).Voa →ₗ[K] SymbolAlgebra K (D.extend ρ).par}
    (hσ : IsSymbol (D.extend ρ) r σ) {k : ℕ} {v : (D.extend ρ).Voa}
    (hv : v ∈ weylSpan (D.extend ρ) fun w => wordRank r w < k + 1) :
    Q v ∈ rankLT (D.extend ρ) r (k + 1) ∧ σ k (Q v) = d (σ k v) := by
  -- the statement for a word
  have key : ∀ (l : List (G × ℤ)) (j : J), (∀ x ∈ l, x.2 < 0) →
      Q (Voa.word (D.extend ρ) (weylList l j)) ∈ rankLT (D.extend ρ) r (wordRank r (weylList l j) + 1) ∧
        σ (wordRank r (weylList l j)) (Q (Voa.word (D.extend ρ) (weylList l j))) =
          d (Voa.word _ (weylList l j)) := by
    intro l j
    induction l with
    | nil =>
      intro _
      have e : wordRank r (weylList ([] : List (G × ℤ)) j) = r (.inr j) := by simp [weylList]
      have h1 : Q (Voa.word (D.extend ρ) (weylList [] j)) ∈ rankLT (D.extend ρ) r (r (.inr j)) := h.letter j
      rw [e]
      refine ⟨rankLT_mono (Nat.le_succ _) h1, (hσ.low _ _ h1).trans ?_⟩
      change 0 = d (Voa.op _ (.inr j) (-1) (Voa.vac _))
      rw [H.d_op _ _ _ (by norm_num), h.source, H.d_vac, map_zero, smul_zero]
      exact (add_zero _).symm
    | cons x l ih =>
      intro hl
      obtain ⟨hx, hl'⟩ := List.forall_mem_cons.mp hl
      obtain ⟨a, m⟩ := x
      have hm : m < 0 := hx
      obtain ⟨ih1, ih2⟩ := ih hl'
      have hw := weylList_neg hl' j
      have e : weylList ((a, m) :: l) j = (.inl a, m) :: weylList l j := rfl
      rw [e, wordRank_cons, Voa.word_cons, Voa.word_cons, add_assoc]
      dsimp only
      set w := weylList l j
      have hw' := word_mem_rankLT (D := D.extend ρ) hw (Nat.lt_succ_self (wordRank r w))
      -- the three terms in the formula for `Q(a₍ₘ₎z)`
      have h1 := h.lead a m (wordRank r w) _ hm (weylSpan_le_weyl (S := fun _ => True) ρ
        (word_mem_weylSpan hl' trivial)) hw'
      set z := Voa.word (D.extend ρ) w
      set A := Q (Voa.op _ (.inl a) m z) - ((δ (.inl a, m)).elim 0 fun y => ε (.inl a, m) • Voa.op _ y.1 y.2 z) -
        sgn K (D.par a) • Voa.op _ (.inl a) m (Q z) with hA
      have e1 : Q (Voa.op _ (.inl a) m z) = A + ((δ (.inl a, m)).elim 0 fun y => ε (.inl a, m) • Voa.op _ y.1 y.2 z) +
        sgn K (D.par a) • Voa.op _ (.inl a) m (Q z) := by rw [hA]; abel
      have h2 : ((δ (.inl a, m)).elim 0 fun y => ε (.inl a, m) • Voa.op (D.extend ρ) y.1 y.2 z) ∈
          rankLT (D.extend ρ) r (r (.inl a) + (wordRank r w + 1)) ∧
          σ (r (.inl a) + wordRank r w) ((δ (.inl a, m)).elim 0 fun y => ε (.inl a, m) • Voa.op _ y.1 y.2 z) =
            (δ (.inl a, m)).elim 0 fun y => ε (.inl a, m) • Voa.op _ y.1 y.2 (Voa.word _ w) := by
        rcases hy : δ (.inl a, m) with _ | y
        · exact ⟨zero_mem _, map_zero _⟩
        · have hy2 := h.pairing.neg _ _ hm hy
          rw [← (h.target _ _ _ hm hy).2.1]
          refine ⟨Submodule.smul_mem _ _ (creation_mem_rankLT _ hy2 hw'), ?_⟩
          simp only [Option.elim_some]
          rw [map_smul, hσ.op _ hy2 hw', hσ.word w hw]
      rw [e1]
      refine ⟨add_mem (add_mem (rankLT_mono (by omega) h1) h2.1)
        (Submodule.smul_mem _ _ (creation_mem_rankLT _ hm ih1)), ?_⟩
      rw [map_add, map_add, hσ.low _ _ h1, h2.2, map_smul, hσ.op _ hm ih1, ih2, H.d_op _ _ _ hm, zero_add]
      rfl
  have h1 : Q v ∈ rankLT (D.extend ρ) r (k + 1) := by
    refine (Submodule.span_le (p := (rankLT (D.extend ρ) r (k + 1)).comap Q)).mpr ?_ hv
    rintro _ ⟨l, j, hl, hk, rfl⟩
    exact rankLT_mono hk (key l j hl).1
  refine ⟨h1, LinearMap.mem_eqLocus.mp ((Submodule.span_le (p := LinearMap.eqLocus (σ k ∘ₗ Q) (d ∘ₗ σ k))).mpr ?_ hv)⟩
  rintro _ ⟨l, j, hl, hk, rfl⟩
  change σ k (Q (Voa.word _ _)) = d (σ k (Voa.word _ _))
  have hw := weylList_neg hl j
  rcases (Nat.lt_succ_iff.mp hk).lt_or_eq with h2 | rfl
  · rw [hσ.low k _ (rankLT_mono h2 (key l j hl).1), hσ.low k _ (word_mem_rankLT hw h2), map_zero]
  · rw [(key l j hl).2, hσ.word _ hw]

/-- The homotopy maps a monomial `a₁₍ₘ₁₎ ⋯ aᵣ₍ₘᵣ₎ m_j₍₋₁₎` of the degree `e` to a combination of monomials of this form
of the same rank and of the degree `e - 1`. -/
private theorem homotopy_mem {k : ℕ} {e : ℤ} {s : SymbolAlgebra K (D.extend ρ).par}
    (hs : s ∈ weylSpan (commOPE K (D.extend ρ).par) fun w => wordRank r w = k ∧ (w.map fun x => g x.1).sum = e) :
    κ s ∈ weylSpan (commOPE K (D.extend ρ).par) fun w => wordRank r w = k ∧ (w.map fun x => g x.1).sum = e - 1 := by
  refine (Submodule.span_le (p := (weylSpan (commOPE K (D.extend ρ).par) fun w => wordRank r w = k ∧
    (w.map fun x => g x.1).sum = e - 1).comap κ)).mpr ?_ hs
  rintro _ ⟨l, j, hl, ⟨rfl, rfl⟩, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap]
  clear hs
  induction l with
  | nil =>
    -- the letter `m_j` is not a partner
    have h1 : pairingInv δ ((.inr j : G ⊕ J), -1) = none := by
      rcases h1 : pairingInv δ ((.inr j : G ⊕ J), -1) with _ | x
      · rfl
      · obtain ⟨hx, h2⟩ := of_pairingInv h1
        obtain ⟨a | i, m⟩ := x
        · obtain ⟨⟨b, hb⟩, -⟩ := h.target _ _ _ hx h2
          exact absurd hb Sum.inr_ne_inl
        · rw [h.source] at h2; exact absurd h2.symm (Option.some_ne_none _)
    change κ (Voa.op _ (.inr j) (-1) (Voa.vac _)) ∈ _
    rw [H.κ_op _ _ _ (by norm_num), h1, H.κ_vac, map_zero, smul_zero, add_zero]
    exact zero_mem _
  | cons x l ih =>
    obtain ⟨hx, hl'⟩ := List.forall_mem_cons.mp hl
    obtain ⟨a, m⟩ := x
    have hm : m < 0 := hx
    have e : weylList ((a, m) :: l) j = (.inl a, m) :: weylList l j := rfl
    rw [e, Voa.word_cons, H.κ_op _ _ _ hm]
    refine add_mem ?_ (Submodule.smul_mem _ _ (creation_mem_weylSpan hm (fun w hw => ?_) (ih hl')))
    · rcases h1 : pairingInv δ (.inl a, m) with _ | x
      · exact zero_mem _
      · obtain ⟨hx, h2⟩ := of_pairingInv h1
        obtain ⟨b | i, n⟩ := x
        · obtain ⟨-, h3, h4⟩ := h.target _ _ _ hx h2
          refine Submodule.smul_mem _ _ (word_mem_weylSpan (l := (b, n) :: l) (List.forall_mem_cons.mpr ⟨hx, hl'⟩) ?_)
          rw [show weylList ((b, n) :: l) j = (.inl b, n) :: weylList l j from rfl]
          simp only [wordRank_cons, List.map_cons, List.sum_cons]
          dsimp only at h3 h4
          omega
        · rw [h.source] at h2; exact absurd h2.symm (Option.some_ne_none _)
    · simp only [wordRank_cons, List.map_cons, List.sum_cons]
      omega

omit H in
/-- **Closed vectors of a degree different from zero are exact.** Let the leading part of `Q` pair the creation
operators (`PairedLeading`), let the degree be compatible with the operator products, and let `Q² = 0`. Let `Q` preserve
the Weyl module and raise the degree by one. Let `v` be in the Weyl module, with `Qv = 0`, a degree `e ≠ 0` and a rank
smaller than `k`. Then `v = Qu` for a `u` in the Weyl module, with the degree `e - 1` and a rank smaller than `k`. -/
theorem exists_weyl_apply_eq (hD : IsLie D) (hr : IsRank (D.extend ρ) r)
    (hg : ModeAlg.IsDegree K (D.extend ρ) fun a _ => ((g a : ℤ) : K)) (hQ : ∀ v ∈ weyl ρ, Q v ∈ weyl ρ)
    (hQQ : ∀ v, Q (Q v) = 0) (hQg : ∀ e, ∀ v ∈ degSpan (D.extend ρ) g e, Q v ∈ degSpan (D.extend ρ) g (e + 1))
    {e : ℤ} (he : e ≠ 0) (k : ℕ) {v : (D.extend ρ).Voa} (hv : v ∈ weyl ρ) (hk : v ∈ rankLT (D.extend ρ) r k)
    (hve : v ∈ degSpan (D.extend ρ) g e) (h0 : Q v = 0) :
    ∃ u ∈ weyl ρ, u ∈ rankLT (D.extend ρ) r k ∧ u ∈ degSpan (D.extend ρ) g (e - 1) ∧ Q u = v := by
  classical
  have : CharZero K := algebraRat.charZero K
  obtain ⟨σ, hσ⟩ := exists_isSymbol (hD.extend ρ) hr
  obtain ⟨d, κ, H⟩ := h.pairing.exists_homotopy h.ne_zero
  induction k generalizing v with
  | zero =>
    rw [rankLT_zero, Submodule.mem_bot] at hk
    exact ⟨0, zero_mem _, zero_mem _, zero_mem _, by rw [hk, map_zero]⟩
  | succ k ih =>
    have hv' := mem_weylSpan_of_mem_degSpan hr hg hv hk hve
    have hsym : ∀ {e}, ∀ v ∈ weylSpan (D.extend ρ) (fun w => wordRank r w < k + 1 ∧ (w.map fun x => g x.1).sum = e),
        Q v ∈ rankLT (D.extend ρ) r (k + 1) ∧ σ k (Q v) = d (σ k v) := fun v hv =>
      h.symbol H hσ (weylSpan_mono (fun _ h => h.1) hv)
    -- the symbol of `v` is exact
    obtain ⟨s, hs, e1⟩ := H.exists_eq_of_closed (S := {w | ∃ l j, (∀ x ∈ l, x.2 < 0) ∧
        (wordRank r w = k ∧ (w.map fun x => g x.1).sum = e) ∧ w = weylList l j}) (by
      rintro _ ⟨l, j, hl, ⟨-, h2⟩, rfl⟩
      refine ⟨weylList_neg hl j, ?_⟩
      -- a word of a degree different from zero contains a paired letter
      by_contra h3
      refine he (h2 ▸ List.sum_eq_zero fun x hx => ?_)
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      by_contra h4
      exact h3 (List.countP_pos_iff.mpr ⟨y, hy, decide_eq_true (h.paired y.1 y.2 (weylList_neg hl j y hy) h4)⟩))
      (W := weylSpan (commOPE K (D.extend ρ).par) fun w => wordRank r w = k ∧ (w.map fun x => g x.1).sum = e) (by
        refine congrArg _ (Set.ext fun v => ⟨?_, ?_⟩)
        · rintro ⟨l, j, hl, hS, rfl⟩; exact ⟨_, ⟨l, j, hl, hS, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨l, j, hl, hS, rfl⟩, rfl⟩; exact ⟨l, j, hl, hS, rfl⟩)
      (hσ.mem_weylSpan hv') (by rw [← (hsym v hv').2, h0, map_zero])
    -- the image under the homotopy is the symbol of an element of the Weyl module
    obtain ⟨y, hy, ey⟩ := hσ.exists_weylSpan (h.homotopy_mem H hs)
    have hyw : y ∈ weyl ρ := weylSpan_le_weyl ρ hy
    have hye : y ∈ degSpan (D.extend ρ) g (e - 1) := weylSpan_le_degSpan hy
    have hQy : Q y ∈ degSpan (D.extend ρ) g e := by
      have h1 := hQg _ y hye
      rwa [sub_add_cancel] at h1
    obtain ⟨w, hw, hwr, hwe, e4⟩ := ih (v := v - Q y) (sub_mem hv (hQ y hyw))
      (hσ.ker k _ (sub_mem hk (hsym y hy).1) (by rw [map_sub, (hsym y hy).2, ey, e1, sub_self])) (sub_mem hve hQy)
      (by rw [map_sub, h0, hQQ, sub_zero])
    exact ⟨w + y, add_mem hw hyw, add_mem (rankLT_mono (Nat.le_succ k) hwr) (weylSpan_le_rankLT hy), add_mem hwe hye,
      by rw [map_add, e4, sub_add_cancel]⟩

end PairedLeading

end VertexAlgebraTools.LinearOPE
