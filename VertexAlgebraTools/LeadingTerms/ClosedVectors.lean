module

public import VertexAlgebraTools.LeadingTerms.RelativeRanks

import VertexAlgebraTools.LeadingTerms.LinearComplexes
import Mathlib.Tactic.Abel

/-!
# The leading part of a closed vector

This file contains an upper bound for the space of the vectors `v` of a vertex superalgebra `V₀` that are closed, that
is `dv = 0`, for the first differential `d : V₀ → V₁` of a complex. The leading part of a closed vector is determined by
a part of it.

Let `V₀ = Voa D₀` be a subalgebra of `V₁ = Voa D₁`, where `D₁` has additional generators `c`, the ghosts. Let `d` be an
odd derivation of `V₁`. The generators have ranks `ρ`, and they are divided into blocks, where the block `0` consists of
generators `x` with `dx = 0`. The assumptions are collected in the structure `LeadingData`:

* `dx = ∑ δ(x)_c c + (terms of lower rank)` for the other generators `x` of `V₀`;
* there is a linear map `κ` from the ghosts to the generators of `V₀` such that `κδ = 1 - π`, where `π` is a projection
  of the space of the generators, `π² = π`. All these maps preserve the rank.

Let `Λ₀` be the leading part of the vectors in `V₀`, a polynomial in the generators outside of the block `0`. Its
kernel is the span of the vectors `x₍ₘ₎v`, where `x` belongs to the block `0` and `m < 0`.

* `mem_blockZero_of_closed`: let `v ∈ V₀` be closed, `dv = 0`. **If the substitution `x ↦ πx` annihilates the leading
  part of `v`, then the leading part of `v` vanishes.**

*Proof.* The linear map `κ` extends to an odd derivation of the polynomials in the letters of `D₁`. Let `H` be this
derivation, followed by the projection to the polynomials without ghosts (`ghostHtpy`). So `H` replaces one ghost `c` by
`κ(c)` in the polynomials of degree one in the ghosts. Let `N` be the derivation of the polynomials in the letters of
`D₀` that extends `1 - π`. Then `H(leading part of dv) = N(Λ₀v)` up to lower rank (`homotopy_near`): for a word this
follows by induction on the length. If `dv = 0`, the component `s` of the highest rank in `Λ₀v` satisfies `N s = 0`. So
it is a polynomial in the letters `πx` (`IsLetterProj.letterDer_eq_zero_iff`), and it does not change under the
substitution `x ↦ πx`. By assumption the substitution annihilates it. So `s = 0`, and this contradicts the choice of the
highest rank.

*Relation to symbols.* This is the argument of the file `LeadingTerms.LinearComplexes` for the leading part relative to
the block `0`. It is formulated for the complex `V₀ → V₁` alone, so that it is not necessary to know the values of `d`
on the ghosts.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.LinearOPE

open VertexSuperAlgebra

variable {K G₀ G₁ : Type*} [Field K] [Algebra ℚ K]

/-! ### Polynomials -/

/-- The value of a projection on the component of highest rank: let `π` be a projection of the letters that preserves
the rank. If the derivation that extends `1 - π` and the substitution of the letters by `π` lower the rank of a
polynomial `s`, then its rank is smaller than `k`. -/
private theorem mem_rankLT_of_proj {G : Type*} {par : G → Parity} {ρ : G → ℕ} {π : G → G →₀ K} (hπ : IsLetterProj par π)
    (hπρ : ∀ a, ∀ c ∈ (π a).support, ρ c = ρ a) {k : ℕ} {s : SymbolAlgebra K par}
    (hs : s ∈ rankLT (commOPE K par) ρ (k + 1))
    (h1 : letterDer par Parity.even (letterCompl π) s ∈ rankLT (commOPE K par) ρ k)
    (h2 : hπ.compl.pr s ∈ rankLT (commOPE K par) ρ k) : s ∈ rankLT (commOPE K par) ρ k := by
  have hρ := commOPE_isRank (R := K) par ρ
  have hp := hπ.compl.par_add_even
  have hr : ∀ a, ∀ c ∈ (letterCompl π a).support, ρ c = ρ a := fun a c hc => by
    classical
    rcases Finset.mem_union.mp (Finsupp.support_sub hc) with hc | hc
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hc)]
    · exact hπρ a c hc
  -- the symbol `σ k` is the projection to the component of rank `k`; it commutes with the two maps
  obtain ⟨σ, hσ⟩ := exists_isSymbol (commOPE_isLie (R := K) par) hρ
  have e1 := (hσ.apply_derivation hρ (isDerivation_letterDer hp) (fun a c hc => ⟨hp a c hc, hr a c hc⟩)
    (fun a => by rw [letterDer_gen hp, sub_self]; exact zero_mem _) hs).2
  have e2 := (IsSymbol.apply_hom hσ hσ hρ (f := hπ.compl.pr) hπ.compl.compl.par_eq
    (by rw [letterCompl_letterCompl]; exact hπρ)
    (fun a => by rw [IsLetterProj.pr_gen, sub_self]; exact zero_mem _) hs).2
  rw [hσ.low k _ h1] at e1
  rw [hσ.low k _ h2] at e2
  exact hσ.ker k s hs ((hπ.compl.letterDer_eq_zero_iff.mp e1.symm).symm.trans e2.symm)

section Ghosts

variable {p₀ : G₀ → Parity} {p₁ : G₀ ⊕ G₁ → Parity} {κ : G₁ → G₀ →₀ K}

/-- The linear map of the letters that is the identity on the letters `x`, and zero on the ghosts. -/
private def freeL : G₀ ⊕ G₁ → G₀ →₀ K := Sum.elim (fun x => Finsupp.single x 1) fun _ => 0

omit [Algebra ℚ K] in
private theorem of_mem_freeL {a : G₀ ⊕ G₁} {c : G₀} (hc : c ∈ (freeL (K := K) a).support) : a = .inl c := by
  rcases a with x | a
  · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hc)]
  · exact absurd hc (Finset.notMem_empty _)

variable (κ) in
/-- The linear map `κ` as a map of all letters: it is zero on the letters `x`. -/
private def htpyL : G₀ ⊕ G₁ → G₀ ⊕ G₁ →₀ K := Sum.elim (fun _ => 0) fun a => (κ a).mapDomain .inl

omit [Algebra ℚ K] in
private theorem of_mem_htpyL {b c : G₀ ⊕ G₁} (hc : c ∈ (htpyL κ b).support) :
    ∃ a, ∃ x ∈ (κ a).support, b = .inr a ∧ c = .inl x := by
  classical
  rcases b with x | a
  · exact absurd hc (Finset.notMem_empty _)
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
    exact ⟨a, x, hx, rfl, rfl⟩

variable (hp : ∀ x, p₁ (.inl x) = p₀ x)

/-- The projection to the polynomials without ghosts. -/
private def ghostFree : VertexAlgHom K (SymbolAlgebra K p₁) (SymbolAlgebra K p₀) :=
  letterHom freeL fun a c hc => by rw [of_mem_freeL hc, hp]

/-- The projection commutes with the letters `x`. -/
private theorem ghostFree_inl (x : G₀) (m : ℤ) (s : SymbolAlgebra K p₁) :
    ghostFree hp (Voa.op _ (.inl x) m s) = Voa.op _ x m (ghostFree hp s) := by
  rw [ghostFree, letterHom_op, show freeL (K := K) (.inl x : G₀ ⊕ G₁) = Finsupp.single x 1 from rfl,
    Finsupp.linearCombination_single, one_smul, Voa.prod_gen]

/-- The projection annihilates the polynomials that contain ghosts. -/
private theorem ghostFree_inr (a : G₁) (m : ℤ) (s : SymbolAlgebra K p₁) :
    ghostFree hp (Voa.op _ (.inr a) m s) = 0 := by
  rw [ghostFree, letterHom_op, show freeL (K := K) (.inr a : G₀ ⊕ G₁) = 0 from rfl, map_zero, map_zero,
    LinearMap.zero_apply]

/-- The projection of a word without ghosts is the same word. -/
private theorem ghostFree_word (l : List (G₀ × ℤ)) :
    ghostFree hp (Voa.word (commOPE K p₁) (l.map fun x => (.inl x.1, x.2))) = Voa.word _ l := by
  induction l with
  | nil => exact (ghostFree hp).map_vac
  | cons x l ih => rw [List.map_cons, Voa.word_cons, ghostFree_inl, ih]; rfl

variable (κ) in
/-- **The homotopy.** The odd derivation of the polynomials that extends `κ`, followed by the projection to the
polynomials without ghosts. So one ghost is replaced by its image under `κ`, if there are no further ghosts. -/
private def ghostHtpy : SymbolAlgebra K p₁ →ₗ[K] SymbolAlgebra K p₀ :=
  (ghostFree hp).toLinearMap ∘ₗ letterDer p₁ Parity.odd (htpyL κ)

variable (hκ : ∀ a, ∀ x ∈ (κ a).support, p₀ x = Parity.odd + p₁ (.inr a))
include hκ

omit [Algebra ℚ K] in
include hp in
private theorem htpyL_par (b : G₀ ⊕ G₁) : ∀ c ∈ (htpyL κ b).support, p₁ c = p₁ b + Parity.odd := fun c hc => by
  obtain ⟨a, x, hx, rfl, rfl⟩ := of_mem_htpyL hc
  rw [hp, hκ a x hx, Parity.add_comm]

/-- The homotopy supercommutes with the letters `x`. -/
private theorem ghostHtpy_inl (x : G₀) (m : ℤ) (s : SymbolAlgebra K p₁) :
    ghostHtpy κ hp (Voa.op _ (.inl x) m s) = sgn K (p₀ x) • Voa.op _ x m (ghostHtpy κ hp s) := by
  change ghostFree hp (letterDer _ _ _ _) = _ • Voa.op _ x m (ghostFree hp _)
  rw [letterDer_op (htpyL_par hp hκ), htpyL, Sum.elim_inl, map_zero, map_zero, LinearMap.zero_apply, zero_add, map_smul,
    ghostFree_inl, ← hp]
  rfl

/-- The homotopy replaces a combination `l` of ghosts by its image under `κ`, if there are no further ghosts. -/
private theorem ghostHtpy_opl (l : G₁ →₀ K) (m : ℤ) (s : SymbolAlgebra K p₁) :
    ghostHtpy κ hp (opl _ m (l.mapDomain .inr) s) =
      opl _ m (Finsupp.linearCombination K κ l) (ghostFree hp s) := by
  have h1 : ∀ a, ghostHtpy κ hp (Voa.op _ (.inr a) m s) = opl _ m (κ a) (ghostFree hp s) := fun a => by
    change ghostFree hp (letterDer _ _ _ _) = _
    rw [letterDer_op (htpyL_par hp hκ), map_add, map_smul, ghostFree_inr, smul_zero, add_zero, VertexAlgHom.map_prod,
      ghostFree, letterHom_linComb, htpyL, Sum.elim_inr, Finsupp.linearCombination_mapDomain, opl_eq_prod]
    congr 3
    exact (Finsupp.linearCombination_apply _ _).trans
      ((Finset.sum_congr rfl fun x _ => Finsupp.smul_single_one x _).trans (Finsupp.sum_single (κ a)))
  rw [opl_apply, Finsupp.linearCombination_mapDomain, map_linComb]
  refine (congrArg (Finsupp.linearCombination K · l) (funext h1)).trans ?_
  exact (map_linComb (LinearMap.applyₗ (R := K) (ghostFree hp s) ∘ₗ opl (commOPE K p₀) m) κ l).symm

/-- The homotopy does not raise the rank, if `κ` preserves the rank. -/
private theorem ghostHtpy_mem {ρ : G₀ ⊕ G₁ → ℕ} (hκρ : ∀ a, ∀ x ∈ (κ a).support, ρ (.inl x) = ρ (.inr a)) {k : ℕ}
    {s : SymbolAlgebra K p₁} (hs : s ∈ rankLT (commOPE K p₁) ρ k) :
    ghostHtpy κ hp s ∈ rankLT (commOPE K p₀) (fun x => ρ (.inl x)) k := by
  refine map_mem_rankLT (F := ghostHtpy κ hp) (fun j v hv => letterHom_mem_degSpan (g := ρ)
    (fun a c hc => by rw [of_mem_freeL hc, hp]) (fun a c hc => by rw [of_mem_freeL hc])
    (letterDer_mem_degSpan (j := 0) (htpyL_par hp hκ) (fun b c hc => ?_) hv)) hs
  obtain ⟨a, x, hx, rfl, rfl⟩ := of_mem_htpyL hc
  exact hκρ a x hx

end Ghosts

/-! ### The assumptions -/

variable {D₀ : LinearOPE K G₀} {D₁ : LinearOPE K (G₀ ⊕ G₁)} {kind₀ : G₀ → ℕ} {kind₁ : G₀ ⊕ G₁ → ℕ} {ρ : G₀ ⊕ G₁ → ℕ}
  {d : Module.End K D₁.Voa} {δ : G₀ → G₁ →₀ K} {κ : G₁ → G₀ →₀ K} {π : G₀ → G₀ →₀ K}

variable (D₀ D₁ kind₀ kind₁ ρ d δ κ π) in
/-- **The assumptions.** `D₁` contains the generators of `D₀` and ghosts, `kind₀` and `kind₁` are the numbers of the
blocks, `ρ` is a rank, `d` is an odd derivation, `δ` is its leading part, `κ` is a homotopy, and `π` is a projection
with `κδ = 1 - π`. -/
structure LeadingData : Prop where
  /-- The generators of `D₀` have the same parities in `D₁`. -/
  par : ∀ x, D₁.par (.inl x) = D₀.par x
  /-- `D₁` satisfies the Jacobi identity. -/
  lie : IsLie D₁
  /-- `ρ` is a rank. -/
  rank : IsRank D₁ ρ
  /-- The blocks of `D₁`. -/
  blocks : Blocks D₁ (commOPE K D₁.par) kind₁ id
  /-- The generators of the block `0` of `D₀` belong to the block `0` of `D₁`. -/
  kind_zero : ∀ x, kind₀ x = 0 → kind₁ (.inl x) = 0
  /-- The other generators of `D₀` do not belong to the block `0` of `D₁`. -/
  kind_ne : ∀ x, kind₀ x ≠ 0 → kind₁ (.inl x) ≠ 0
  /-- The order of the blocks is the same. -/
  kind_le : ∀ x y, kind₀ x ≤ kind₀ y → kind₁ (.inl x) ≤ kind₁ (.inl y)
  /-- The ghosts do not belong to the block `0`. -/
  kind_ghost : ∀ a, kind₁ (.inr a) ≠ 0
  /-- The derivation annihilates the vacuum. -/
  d_vac : d (Voa.vac D₁) = 0
  /-- The derivation is odd. -/
  d_op : ∀ a m v, d (Voa.op D₁ a m v) =
    prod (𝕜 := K) m (d (Voa.gen D₁ a)) v + sgn K (D₁.par a) • Voa.op D₁ a m (d v)
  /-- The derivation does not raise the rank. -/
  d_rank : ∀ a, d (Voa.gen D₁ a) ∈ rankLT D₁ ρ (ρ a + 1)
  /-- The generators of the block `0` are closed. -/
  d_zero : ∀ x, kind₀ x = 0 → d (Voa.gen D₁ (.inl x)) = 0
  /-- `δ` is the leading part of the derivation. -/
  d_lead : ∀ x, kind₀ x ≠ 0 → d (Voa.gen D₁ (.inl x)) -
    Finsupp.linearCombination K (fun a => Voa.gen D₁ (.inr a)) (δ x) ∈ rankLT D₁ ρ (ρ (.inl x))
  /-- `δ` preserves the rank. -/
  δ_rank : ∀ x, ∀ a ∈ (δ x).support, ρ (.inr a) = ρ (.inl x)
  /-- `κ` changes the parity. -/
  κ_par : ∀ a, ∀ x ∈ (κ a).support, D₀.par x = Parity.odd + D₁.par (.inr a)
  /-- `κ` preserves the rank. -/
  κ_rank : ∀ a, ∀ x ∈ (κ a).support, ρ (.inl x) = ρ (.inr a)
  /-- `π` preserves the parity. -/
  π_par : ∀ x, ∀ y ∈ (π x).support, D₀.par y = D₀.par x
  /-- `π` preserves the rank. -/
  π_rank : ∀ x, ∀ y ∈ (π x).support, ρ (.inl y) = ρ (.inl x)
  /-- `π` is a projection. -/
  π_proj : ∀ x, Finsupp.linearCombination K π (π x) = π x
  /-- `κδ = 1 - π`. -/
  κδ : ∀ x, kind₀ x ≠ 0 → Finsupp.linearCombination K κ (δ x) = Finsupp.single x 1 - π x

namespace LeadingData

variable (h : LeadingData D₀ D₁ kind₀ kind₁ ρ d δ κ π)
include h

/-- The derivation does not raise the rank. -/
private theorem d_mem_rankLT {k : ℕ} {v : D₁.Voa} (hv : v ∈ rankLT D₁ ρ k) : d v ∈ rankLT D₁ ρ k :=
  IsDerivation.mem_rankLT h.rank (π := Parity.odd) ⟨h.d_vac, h.d_op⟩ h.d_rank hv

/-- A block word of `D₀` is a block word of `D₁`. -/
private theorem block_map {l : List (G₀ × ℤ)} (hl : IsBlockWord kind₀ l) :
    IsBlockWord kind₁ (l.map fun x => ((.inl x.1 : G₀ ⊕ G₁), x.2)) := by
  refine ⟨fun y hy => ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact ⟨(hl.1 x hx).1, h.kind_ne _ (hl.1 x hx).2⟩
  · rw [List.map_map, List.pairwise_map]
    exact (List.pairwise_map.mp hl.2).imp (h.kind_le _ _)

/-- The projection `π` as a projection of the letters. -/
private theorem isLetterProj : IsLetterProj D₀.par π := ⟨h.π_par, h.π_proj⟩

/-! ### The homotopy and the derivation -/

section Homotopy

variable {ι : VertexAlgHom K D₀.Voa D₁.Voa} (hι : ∀ x, ι (Voa.gen D₀ x) = Voa.gen D₁ (.inl x))
  {Λ₁ : D₁.Voa →ₗ[K] (commOPE K D₁.par).Voa} (h₁ : IsLeading kind₁ id Λ₁)
include hι h₁

/-- **The homotopy and the derivation.** Let `N` be the derivation of the polynomials that extends `1 - π`. The homotopy
maps the leading part of `dv` to `N(v)` up to lower rank, if `v` is a block word. -/
private theorem homotopy_near : ∀ l, IsBlockWord kind₀ l → ghostHtpy κ h.par (Λ₁ (d (ι (Voa.word D₀ l)))) -
    letterDer D₀.par Parity.even (letterCompl π) (Voa.word _ l) ∈
      rankLT (commOPE K D₀.par) (fun x => ρ (.inl x)) (wordRank (fun x => ρ (.inl x)) l) := by
  have hN := h.isLetterProj.compl.par_add_even
  intro l
  induction l with
  | nil =>
    intro _
    rw [Voa.word_nil, Voa.word_nil, ← Voa.vac_eq, ι.map_vac, Voa.vac_eq, h.d_vac, map_zero, map_zero,
      (isDerivation_letterDer hN).vac, sub_zero]
    exact zero_mem _
  | cons x l ih =>
    intro hl'
    obtain ⟨y, m⟩ := x
    obtain ⟨hm, hy⟩ : m < 0 ∧ kind₀ y ≠ 0 := hl'.1 (y, m) (by simp)
    have hl : IsBlockWord kind₀ l := ⟨fun x hx => hl'.1 x (by simp [hx]), (List.pairwise_cons.mp hl'.2).2⟩
    -- the rest `u` of the word
    have hu : ι (Voa.word D₀ l) ∈ rankLT D₁ ρ (wordRank (fun x => ρ (.inl x)) l + 1) := by
      rw [Voa.hom_word hι]
      refine word_mem_rankLT (fun y hy => ?_) (by rw [wordRank, List.map_map]; exact Nat.lt_succ_self _)
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact (hl.1 x hx).1
    have hu' : ghostFree h.par (Λ₁ (ι (Voa.word D₀ l))) = Voa.word _ l := by
      rw [Voa.hom_word hι, leading_block h₁ (h.block_map hl), ghostFree_word]
    set u := ι (Voa.word D₀ l)
    have hH : ∀ {k s}, s ∈ rankLT (commOPE K D₁.par) ρ k → ghostHtpy κ h.par s ∈ _ :=
      ghostHtpy_mem h.par h.κ_par h.κ_rank
    -- the term with `dy`: its leading part is `δ(y)₍ₘ₎u`, and `κδ = 1 - π`
    have e1 := hH (leading_prod_mod h₁ h.rank (l := (δ y).mapDomain .inr) (r := ρ (.inl y)) (fun c hc => by
      classical
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
      exact ⟨h.δ_rank y a ha, h.kind_ghost a⟩)
      (by rw [Finsupp.linearCombination_mapDomain]; exact h.d_lead y hy) hm hu)
    rw [map_sub, ghostHtpy_opl h.par h.κ_par, h.κδ y hy, hu'] at e1
    -- the term with `du`
    have e2 := hH (leading_op_mod h₁ h.rank (h.kind_ne y hy) hm (h.d_mem_rankLT hu))
    rw [map_sub, ghostHtpy_inl h.par h.κ_par y m] at e2
    have e3 := creation_mem_rankLT y hm (ih hl)
    rw [Voa.word_cons, Voa.word_cons, letterDer_op hN, ← opl_eq_prod, Parity.koszulSign_even_left, one_smul,
      Voa.hom_op hι, h.d_op, wordRank_cons]
    convert add_mem (add_mem e1 (Submodule.smul_mem _ (sgn K (D₀.par y)) e2)) e3 using 1
    simp only [map_add, map_sub, map_smul, h.par, smul_sub, smul_smul, sgn_mul_self, one_smul, letterCompl]
    abel

end Homotopy

/-! ### Closed vectors -/

variable {ι : VertexAlgHom K D₀.Voa D₁.Voa} (hι : ∀ x, ι (Voa.gen D₀ x) = Voa.gen D₁ (.inl x))
  {Λ₀ : D₀.Voa →ₗ[K] (commOPE K D₀.par).Voa} (h₀ : IsLeading kind₀ id Λ₀)
include hι h₀

/-- **The leading part of a closed vector.** Let `v ∈ V₀` be closed, `dv = 0`, and let the substitution `P` of the
letters by `π` annihilate the leading part of `v`. Then the leading part of `v` vanishes, that is, `v` is a
combination of vectors `x₍ₘ₎u`, where `x` belongs to the block `0` and `m < 0`. -/
theorem mem_blockZero_of_closed {P : Module.End K (commOPE K D₀.par).Voa} (hP0 : P (Voa.vac _) = Voa.vac _)
    (hP : ∀ x m s, m < 0 → P (Voa.op _ x m s) = opl _ m (π x) (P s)) {v : D₀.Voa} (hv : d (ι v) = 0)
    (hPv : P (Λ₀ v) = 0) : v ∈ blockZero D₀ kind₀ := by
  set ρ₀ : G₀ → ℕ := fun x => ρ (.inl x)
  obtain ⟨Λ₁, h₁⟩ := exists_leading h.lie (commOPE_isLie D₁.par) h.blocks
  -- the difference `X` of the homotopy, applied to the leading part of `dv`, and of `N(Λ₀v)` lowers the rank
  let X : D₀.Voa →ₗ[K] (commOPE K D₀.par).Voa := ghostHtpy κ h.par ∘ₗ Λ₁ ∘ₗ d ∘ₗ ι.toLinearMap -
    letterDer D₀.par Parity.even (letterCompl π) ∘ₗ Λ₀
  have hX0 : blockZero D₀ kind₀ ≤ LinearMap.ker X := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, m, u, hx, hm, rfl⟩
    change ghostHtpy κ h.par (Λ₁ (d (ι (Voa.op D₀ x m u)))) - letterDer _ _ _ (Λ₀ (Voa.op D₀ x m u)) = 0
    rw [Voa.hom_op hι, h.d_op, h.d_zero x hx, map_zero, LinearMap.zero_apply, zero_add, map_smul,
      leading_op_zero h₁ (h.kind_zero x hx) hm, leading_op_zero h₀ hx hm, smul_zero, map_zero, map_zero, sub_zero]
  have hX : ∀ {k v}, Λ₀ v ∈ rankLT (commOPE K D₀.par) ρ₀ (k + 1) → X v ∈ rankLT (commOPE K D₀.par) ρ₀ k := by
    intro k v hv
    refine (sup_le (fun u hu => ?_) (Submodule.span_le.mpr ?_) :
      _ ≤ (rankLT (commOPE K D₀.par) ρ₀ k).comap X) (mem_sup_of_leading_mem h₀ hv)
    · rw [Submodule.mem_comap, LinearMap.mem_ker.mp (hX0 hu)]
      exact zero_mem _
    · rintro _ ⟨l, hl, hr, rfl⟩
      refine rankLT_mono (Nat.lt_succ_iff.mp hr) ?_
      change _ - letterDer _ _ _ (Λ₀ _) ∈ _
      rw [leading_block h₀ hl]
      exact h.homotopy_near hι h₁ l hl
  have hP' : ∀ s, P s = h.isLetterProj.compl.pr s :=
    Voa.linearMap_ext (g := h.isLetterProj.compl.pr.toLinearMap) (hP0.trans h.isLetterProj.compl.pr.map_vac.symm)
      fun x m s hm hs => by
        change P s = h.isLetterProj.compl.pr s at hs
        change _ = h.isLetterProj.compl.pr _
        rw [hP x m s hm, hs, IsLetterProj.pr_op, letterCompl_letterCompl, opl_eq_prod]
  -- induction on the rank of the leading part
  have key : ∀ k, Λ₀ v ∈ rankLT (commOPE K D₀.par) ρ₀ k → Λ₀ v = 0 := by
    intro k
    induction k with
    | zero => exact fun h0 => by rwa [rankLT_zero, Submodule.mem_bot] at h0
    | succ k ih =>
      refine fun hk => ih (mem_rankLT_of_proj h.isLetterProj h.π_rank hk ?_ ?_)
      · have h2 : ghostHtpy κ h.par (Λ₁ (d (ι v))) - letterDer _ _ _ (Λ₀ v) ∈ _ := hX hk
        rwa [hv, map_zero, map_zero, zero_sub, Submodule.neg_mem_iff] at h2
      · rw [← hP', hPv]
        exact zero_mem _
  obtain ⟨k, hk⟩ := exists_mem_rankLT (ρ := ρ₀) (Λ₀ v)
  exact h₀.ker ▸ (key k hk : v ∈ LinearMap.ker Λ₀)

end LeadingData

end VertexAlgebraTools.LinearOPE
