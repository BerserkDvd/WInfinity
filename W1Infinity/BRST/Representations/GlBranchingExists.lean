module

public import W1Infinity.BRST.Representations.GlRow

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The existence half of the branching rule and of the Pieri rule for one cell

Let `I'` be an index set with `M` even and `L` odd indices, and let `I` consist of the image of an injective map
`e : I' → I` and of one more even index `z`. The branching rule of `GlBranching` says that the restriction of a
representation `ρ` of `𝔤𝔩(I)` of covariant type `t` to `𝔤𝔩(I')` is a direct sum of representations of covariant types
`k`, without repetition, where `t/k` is a horizontal strip. The Pieri rule of `GlPieri` says the same for `ρ ⊗ V`, where
`V` is the defining representation, with the diagrams `s ⊇ t` with one cell more. This file shows that **every such
diagram in the hook occurs**, if the field has characteristic zero:

* `IsCovariant.mem_of_restrict`: **the existence half of the branching rule.** If `t/k` is a horizontal strip and `k`
  belongs to the hook of `I'`, then `k` is one of the types of every decomposition of the restriction.
* `IsCovariant.mem_of_tensor_vector`: **the existence half of the Pieri rule for one cell.** If `s` arises from `t` by
  adding one cell and belongs to the hook of `I`, then `s` is one of the types of every decomposition of `ρ ⊗ V`.
* `IsContravariant.mem_of_restrict`: the branching rule for contravariant types.

The tools are the spaces of highest vectors `hwSpace ρ o w` (the vectors of the weight `w` that are annihilated by the
matrix units `E_ab` with `a` before `b` in the order `o`) and their dimensions `mult ρ o k` for the weights that are
readings of diagrams. In a direct sum of representations of covariant types `mult ρ o k` is the number of the summands
of the type `k` (`mult_sigma_of_mem`, `mult_sigma_of_notMem`).

*Proof.* Both statements are proved together, by induction on the number of the even indices, and for a fixed index set
by induction on the number of the cells. Let `ρ` have the covariant type `t`, and count the summands of the type `k` of
the restriction of `ρ ⊗ V` to `𝔤𝔩(I')` in two ways (`k` in the hook of `I'`).

1. By the Pieri rule `ρ ⊗ V` is the direct sum of representations `X_s`, `s ∈ T`, where `s` has one cell more than `t`.
   By the branching rule every summand `X_s` contributes at most one summand of the type `k`, and only if `s/k` is a
   horizontal strip.
2. The restriction of `V` is `V' ⊕ K e_z`, where `V'` is the defining representation of `𝔤𝔩(I')`. So the
   restriction of `ρ ⊗ V` is `ρ|' ⊗ V' ⊕ ρ|'` (`mult_tensor_vector_restrict`). By the induction on the cells the
   restriction `ρ|'` is the direct sum of the representations of all types `k'` in the hook such that `t/k'` is a
   horizontal strip, and by the induction on the index sets `X_{k'} ⊗ V'` contains every diagram of the hook with one
   cell more. So the number of the summands of the type `k` is the number of the diagrams `k' ⊆ k` with one cell less
   such that `t/k'` is a horizontal strip, plus one if `t/k` is a horizontal strip.

A combinatorial identity says that the second number is at least the number of all diagrams `s ⊇ t` with one cell more
such that `s/k` is a horizontal strip (`card_le_of_isHorizontalStrip`, `card_le_of_not_isHorizontalStrip`; in terms of
symmetric functions it is `h^⊥(s_t p_1) = h^⊥(s_t)(p_1 + 1)`, where `h^⊥` removes horizontal strips). So all these
diagrams `s` are in `T`, and every summand `X_s` contains the type `k`. For the index sets without even indices the
Pieri rule for one cell follows from the case of the index sets without odd indices: a representation of `𝔤𝔩(0|L)` is a
representation of `𝔤𝔩(L|0)` with the same operators (`changeParity`), the covariant type `t` becomes the type `tᵗ`, and
the defining representations have the same operators. In this way no count of standard tableaux and no character is
needed.
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST

open W1Infinity.VOA LinearOPE

/-! ### Diagrams with one cell more or less -/

section Cells

/-- **The diagram without the last cell of the row `r`**, if this cell is a corner, that is, if `k_{r+1} < k_r`;
otherwise the diagram itself. -/
def eraseCorner (k : YoungDiagram) (r : ℕ) : YoungDiagram where
  cells := k.cells.filter fun x => x ≠ (r, k.rowLen r - 1) ∨ k.rowLen r ≤ k.rowLen (r + 1)
  isLowerSet := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨h1, h2⟩ h
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h
    dsimp only at h1 h2
    refine Finset.mem_filter.mpr ⟨k.up_left_mem h1 h2 h3, ?_⟩
    by_cases h5 : k.rowLen r ≤ k.rowLen (r + 1)
    · exact .inr h5
    refine .inl fun h6 => ?_
    -- a cell `(a, b) ≥ (r, k_r - 1)` of `k` other than this corner does not exist
    have h6a : a' = r := (Prod.ext_iff.mp h6).1
    have h6b : b' = k.rowLen r - 1 := (Prod.ext_iff.mp h6).2
    have h7 : b < k.rowLen a := YoungDiagram.mem_iff_lt_rowLen.mp h3
    rcases Nat.lt_or_ge r a with h8 | h8
    · have h9 := k.rowLen_anti (r + 1) a h8
      omega
    · have h9 : a = r := by omega
      subst h9
      rcases h4 with h4 | h4
      · exact h4 (Prod.ext rfl (by omega))
      · exact h5 h4

variable {k t s : YoungDiagram} {r : ℕ}

/-- The cells of the diagram without a corner. -/
theorem mem_eraseCorner {x : ℕ × ℕ} :
    x ∈ eraseCorner k r ↔ x ∈ k ∧ (x ≠ (r, k.rowLen r - 1) ∨ k.rowLen r ≤ k.rowLen (r + 1)) :=
  Finset.mem_filter

/-- The diagram without a corner is contained in the diagram. -/
theorem eraseCorner_le : eraseCorner k r ≤ k := fun _ hx => (mem_eraseCorner.mp hx).1

/-- **Removing a corner removes one cell.** -/
theorem card_eraseCorner (h : k.rowLen (r + 1) < k.rowLen r) : (eraseCorner k r).card + 1 = k.card := by
  have h1 : (r, k.rowLen r - 1) ∈ k := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
  have h2 : (eraseCorner k r).cells = k.cells.erase (r, k.rowLen r - 1) := by
    ext x
    rw [Finset.mem_erase, YoungDiagram.mem_cells, mem_eraseCorner]
    constructor
    · rintro ⟨h3, h4 | h4⟩
      · exact ⟨h4, h3⟩
      · omega
    · exact fun ⟨h3, h4⟩ => ⟨h4, .inl h3⟩
  change (eraseCorner k r).cells.card + 1 = k.cells.card
  rw [h2, Finset.card_erase_add_one ((YoungDiagram.mem_cells _).mpr h1)]

/-- Removing two different corners gives two different diagrams. -/
theorem eraseCorner_injective {r r' : ℕ} (h : k.rowLen (r + 1) < k.rowLen r)
    (he : eraseCorner k r = eraseCorner k r') : r = r' := by
  by_contra hrr
  have h1 : (r, k.rowLen r - 1) ∈ eraseCorner k r' :=
    mem_eraseCorner.mpr ⟨YoungDiagram.mem_iff_lt_rowLen.mpr (by omega), .inl fun h2 => hrr (Prod.ext_iff.mp h2).1⟩
  rw [← he, mem_eraseCorner] at h1
  rcases h1.2 with h2 | h2
  · exact h2 rfl
  · omega

/-- **A diagram with one cell more.** If `t ⊆ s` and `s` has one cell more than `t`, then there is a cell `(i, j)` of
`s` outside of `t` such that every other cell of `s` belongs to `t`, and `j = t_i`. -/
theorem exists_cell_of_card (h : t ≤ s) (hc : s.card = t.card + 1) :
    ∃ i, (i, t.rowLen i) ∈ s ∧ (i, t.rowLen i) ∉ t ∧ ∀ x ∈ s, x ∈ t ∨ x = (i, t.rowLen i) := by
  have h1 : (s.cells \ t.cells).card = 1 := by
    rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr h)]
    change s.card - t.card = 1
    omega
  obtain ⟨⟨i, j⟩, h2⟩ := Finset.card_eq_one.mp h1
  have h3 : (i, j) ∈ s.cells \ t.cells := h2 ▸ Finset.mem_singleton_self _
  obtain ⟨h4, h5⟩ := Finset.mem_sdiff.mp h3
  have h6 : ∀ x ∈ s, x ∈ t ∨ x = (i, j) := fun x hx => by
    by_cases hx' : x ∈ t
    · exact .inl hx'
    · refine .inr (Finset.mem_singleton.mp (h2 ▸ Finset.mem_sdiff.mpr ⟨hx, hx'⟩))
  -- the cell is the first one of its row outside of `t`
  have h7 : j = t.rowLen i := by
    have h8 : t.rowLen i ≤ j := Nat.le_of_not_lt fun h9 => h5 (YoungDiagram.mem_iff_lt_rowLen.mpr h9)
    refine le_antisymm (Nat.le_of_not_lt fun h9 => ?_) h8
    have h10 : (i, t.rowLen i) ∈ s := s.up_left_mem le_rfl h8 h4
    rcases h6 _ h10 with h11 | h11
    · exact lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.mp h11)
    · exact (ne_of_lt h9) (Prod.ext_iff.mp h11).2
  subst h7
  exact ⟨i, h4, h5, h6⟩

/-- A diagram `s ⊇ t` with one cell more is determined by the row of this cell. -/
theorem eq_of_cell {s' : YoungDiagram} {i : ℕ} (hs : t ≤ s) (hs' : t ≤ s') (h1 : (i, t.rowLen i) ∈ s)
    (h2 : ∀ x ∈ s, x ∈ t ∨ x = (i, t.rowLen i)) (h1' : (i, t.rowLen i) ∈ s')
    (h2' : ∀ x ∈ s', x ∈ t ∨ x = (i, t.rowLen i)) : s = s' := by
  refine YoungDiagram.ext (Finset.ext fun x => ?_)
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells]
  constructor
  · intro hx
    rcases h2 x hx with h | rfl
    · exact hs' h
    · exact h1'
  · intro hx
    rcases h2' x hx with h | rfl
    · exact hs h
    · exact h1

/-- **The combinatorial identity, first case.** Let `t/k` be a horizontal strip, and let `A` contain all diagrams
`k' ⊆ k` with one cell less such that `t/k'` is a horizontal strip. Every set `C` of diagrams `s ⊇ t` with one cell
more such that `s/k` is a horizontal strip has at most one element more than `A`. The diagram `s` that adds a cell in
the row `i ≥ 1` corresponds to `k` without the last cell of the row `i - 1`. -/
theorem card_le_of_isHorizontalStrip (hkt : IsHorizontalStrip k t) {A C : Finset YoungDiagram}
    (hA : ∀ k', k' ≤ k → k'.card + 1 = k.card → IsHorizontalStrip k' t → k' ∈ A)
    (hC : ∀ s ∈ C, t ≤ s ∧ s.card = t.card + 1 ∧ IsHorizontalStrip k s) : C.card ≤ A.card + 1 := by
  classical
  have hrow : ∀ s : YoungDiagram, ∃ i : ℕ, (t ≤ s ∧ s.card = t.card + 1) →
      (i, t.rowLen i) ∈ s ∧ (i, t.rowLen i) ∉ t ∧ ∀ x ∈ s, x ∈ t ∨ x = (i, t.rowLen i) := fun s => by
    by_cases h : t ≤ s ∧ s.card = t.card + 1
    · obtain ⟨i, hi⟩ := exists_cell_of_card h.1 h.2
      exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose i hi using hrow
  -- for a cell in the row `i ≥ 1` the row `i - 1` of `k` ends with a corner
  have hcorner : ∀ s ∈ C, 1 ≤ i s → k.rowLen (i s - 1 + 1) < k.rowLen (i s - 1) ∧
      t.rowLen (i s) < k.rowLen (i s - 1) := fun s hs h1 => by
    obtain ⟨h2, h3, -⟩ := hi s ⟨(hC s hs).1, (hC s hs).2.1⟩
    have h4 := (isHorizontalStrip_iff_mem.mp (hC s hs).2.2).2 (i s - 1) (t.rowLen (i s)) (by
      rwa [Nat.sub_add_cancel h1])
    have h5 : t.rowLen (i s) < k.rowLen (i s - 1) := YoungDiagram.mem_iff_lt_rowLen.mp h4
    refine ⟨Nat.lt_of_le_of_lt (Nat.le_of_not_lt fun h6 => h3 ?_) h5, h5⟩
    rw [Nat.sub_add_cancel h1] at h6
    exact hkt.1 (YoungDiagram.mem_iff_lt_rowLen.mpr h6)
  let f : YoungDiagram → Option YoungDiagram := fun s => if i s = 0 then none else some (eraseCorner k (i s - 1))
  refine (Finset.card_le_card_of_injOn f (fun s hs => ?_) (fun s hs s' hs' h => ?_)).trans
    (Finset.card_insertNone A).le
  · -- the diagram without the corner belongs to `A`
    rw [Finset.mem_coe, Finset.mem_insertNone]
    intro k' hk'
    by_cases h0 : i s = 0
    · simp [f, h0] at hk'
    · simp only [f, h0, ite_false, Option.mem_def, Option.some.injEq] at hk'
      subst hk'
      obtain ⟨h1, h2⟩ := hcorner s hs (Nat.one_le_iff_ne_zero.mpr h0)
      refine hA _ eraseCorner_le (card_eraseCorner h1) (isHorizontalStrip_iff_mem.mpr
        ⟨eraseCorner_le.trans hkt.1, fun a b hab => mem_eraseCorner.mpr ⟨(isHorizontalStrip_iff_mem.mp hkt).2 a b hab,
          .inl fun h3 => ?_⟩⟩)
      -- the corner itself has no cell of `t` below it
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h3
      have h4 := YoungDiagram.mem_iff_lt_rowLen.mp hab
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h0)] at h4
      omega
  · -- the map is injective
    have hs1 := hi s ⟨(hC s hs).1, (hC s hs).2.1⟩
    have hs1' := hi s' ⟨(hC s' hs').1, (hC s' hs').2.1⟩
    suffices hii : i s = i s' by
      exact eq_of_cell (hC s hs).1 (hC s' hs').1 hs1.1 hs1.2.2 (hii ▸ hs1'.1) (hii ▸ hs1'.2.2)
    by_cases h0 : i s = 0 <;> by_cases h0' : i s' = 0
    · rw [h0, h0']
    · simp [f, h0, h0'] at h
    · simp [f, h0, h0'] at h
    · simp only [f, h0, h0', ite_false, Option.some.injEq] at h
      have h1 := eraseCorner_injective (hcorner s hs (Nat.one_le_iff_ne_zero.mpr h0)).1 h
      omega

/-- **The combinatorial identity, second case.** Let `t/k` not be a horizontal strip, and let `A` contain all diagrams
`k' ⊆ k` with one cell less such that `t/k'` is a horizontal strip. Every set `C` of diagrams `s ⊇ t` with one cell
more such that `s/k` is a horizontal strip has at most as many elements as `A`. If `k ⊆ t`, there is no such `s`;
otherwise `s = t ∪ k` is the only possible one, and if it occurs, then `t ∩ k` belongs to `A`. -/
theorem card_le_of_not_isHorizontalStrip (hkt : ¬IsHorizontalStrip k t) {A C : Finset YoungDiagram}
    (hA : ∀ k', k' ≤ k → k'.card + 1 = k.card → IsHorizontalStrip k' t → k' ∈ A)
    (hC : ∀ s ∈ C, t ≤ s ∧ s.card = t.card + 1 ∧ IsHorizontalStrip k s) : C.card ≤ A.card := by
  classical
  by_cases hC0 : C = ∅
  · rw [hC0, Finset.card_empty]
    exact Nat.zero_le _
  obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr hC0
  obtain ⟨h1, h2, h3⟩ := hC s hs
  -- a cell of `t` below a cell `(a, b)` forces `(a, b) ∈ k`
  have h4 : ∀ a b, (a + 1, b) ∈ t → (a, b) ∈ k := fun a b h => (isHorizontalStrip_iff_mem.mp h3).2 a b (h1 h)
  have hkt' : ¬k ≤ t := fun h => hkt (isHorizontalStrip_iff_mem.mpr ⟨h, h4⟩)
  -- every element of `C` is `t ∪ k`
  have h5 : ∀ s ∈ C, s = t ⊔ k := fun s hs => by
    obtain ⟨h6, h7, h8⟩ := hC s hs
    have h9 : t ⊔ k ≤ s := sup_le h6 h8.1
    have h10 : t < t ⊔ k := lt_of_le_of_ne le_sup_left fun h => hkt' (h ▸ le_sup_right)
    have h11 : (t ⊔ k).cells.card ≥ t.cells.card + 1 :=
      Finset.card_lt_card (YoungDiagram.cells_ssubset_iff.mpr h10)
    refine (YoungDiagram.ext (Finset.eq_of_subset_of_card_le (YoungDiagram.cells_subset_iff.mpr h9) ?_)).symm
    change s.card ≤ (t ⊔ k).cells.card
    have h12 : t.card = t.cells.card := rfl
    omega
  have h6 : C.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => (h5 a ha).trans (h5 b hb).symm
  -- `t ∩ k` belongs to `A`
  have h7 : t ⊓ k ∈ A := by
    refine hA _ inf_le_right ?_ (isHorizontalStrip_iff_mem.mpr ⟨inf_le_left, fun a b h => YoungDiagram.mem_inf.mpr
      ⟨t.up_left_mem (Nat.le_succ a) le_rfl h, h4 a b h⟩⟩)
    have h8 := Finset.card_union_add_card_inter t.cells k.cells
    rw [← YoungDiagram.cells_sup, ← YoungDiagram.cells_inf, ← h5 s hs] at h8
    change s.card + (t ⊓ k).card = t.card + k.card at h8
    omega
  exact h6.trans (Finset.one_le_card.mpr ⟨_, h7⟩)

end Cells

namespace GlRep

/-! ### Spaces of highest vectors -/

section Highest

variable {K : Type*} [Field K] {I : Type*} [DecidableEq I] {p : I → Parity} {J J' : Type*}

variable (ρ : GlRep K p J) in
/-- **The highest vectors of the weight `w`**, together with zero: the vectors of the weight `w` that are annihilated
by all matrix units `E_ab` with `a` before `b` in the list `o`. -/
def hwSpace (o : List I) (w : I → ℤ) : Submodule K (J →₀ K) where
  carrier := {v | ρ.HasWeight w v ∧ o.Pairwise fun a b => ρ.op (a, b) v = 0}
  add_mem' := by
    rintro v v' ⟨h1, h2⟩ ⟨h1', h2'⟩
    refine ⟨fun i => by rw [map_add, h1 i, h1' i, smul_add], (h2.and h2').imp fun h => ?_⟩
    rw [map_add, h.1, h.2, add_zero]
  zero_mem' := ⟨fun i => by rw [map_zero, smul_zero], List.pairwise_of_forall fun _ _ => map_zero _⟩
  smul_mem' := by
    rintro c v ⟨h1, h2⟩
    refine ⟨fun i => by rw [map_smul, h1 i, smul_comm], h2.imp fun h => ?_⟩
    rw [map_smul, h, smul_zero]

variable {ρ : GlRep K p J} {σ : GlRep K p J'} {o : List I} {w : I → ℤ}

/-- The elements of the space of highest vectors. -/
theorem mem_hwSpace {v : J →₀ K} :
    v ∈ ρ.hwSpace o w ↔ ρ.HasWeight w v ∧ o.Pairwise fun a b => ρ.op (a, b) v = 0 := Iff.rfl

/-- The nonzero elements of the space are the highest vectors of the weight `w`. -/
theorem mem_hwSpace_iff {v : J →₀ K} : v ∈ ρ.hwSpace o w ↔ v = 0 ∨ ρ.IsHighest o w v := by
  constructor
  · rintro ⟨h1, h2⟩
    by_cases h : v = 0
    · exact .inl h
    · exact .inr ⟨h, h1, h2⟩
  · rintro (rfl | ⟨-, h1, h2⟩)
    · exact zero_mem _
    · exact ⟨h1, h2⟩

/-- A linear map that commutes with the matrix units maps highest vectors to highest vectors. -/
theorem map_mem_hwSpace {f : (J →₀ K) →ₗ[K] (J' →₀ K)} (hf : ∀ x v, f (ρ.op x v) = σ.op x (f v)) {v : J →₀ K}
    (hv : v ∈ ρ.hwSpace o w) : f v ∈ σ.hwSpace o w :=
  ⟨hv.1.map hf, hv.2.imp fun h => by rw [← hf, h, map_zero]⟩

/-- **Isomorphic representations have spaces of highest vectors of the same dimension.** The isomorphism only has to
commute with the matrix units. -/
theorem finrank_hwSpace_of_equiv (f : (J →₀ K) ≃ₗ[K] (J' →₀ K)) (hf : ∀ x v, f (ρ.op x v) = σ.op x (f v)) :
    Module.finrank K (ρ.hwSpace o w) = Module.finrank K (σ.hwSpace o w) := by
  have hf' : ∀ x v, f.symm (σ.op x v) = ρ.op x (f.symm v) := fun x v => f.injective (by
    rw [LinearEquiv.apply_symm_apply, hf, LinearEquiv.apply_symm_apply])
  have h : (ρ.hwSpace o w).map (f : (J →₀ K) →ₗ[K] (J' →₀ K)) = σ.hwSpace o w := by
    ext v
    refine ⟨?_, fun hv => ⟨f.symm v, map_mem_hwSpace (f := (f.symm : (J' →₀ K) →ₗ[K] (J →₀ K))) hf' hv,
      f.apply_symm_apply v⟩⟩
    rintro ⟨u, hu, rfl⟩
    exact map_mem_hwSpace (f := (f : (J →₀ K) →ₗ[K] (J' →₀ K))) hf hu
  rw [← h, LinearEquiv.finrank_map_eq]


/-- The space of highest vectors of a direct sum of finitely many representations is the product of the spaces of the
summands. -/
def hwSpaceSigmaEquiv {κ : Type*} [Fintype κ] {L : κ → Type*} (X : ∀ k, GlRep K p (L k)) (o : List I) (w : I → ℤ) :
    (sigma X).hwSpace o w ≃ₗ[K] ∀ k, (X k).hwSpace o w where
  toFun v k := ⟨sigmaProj K L k v, map_mem_hwSpace (isHom_sigmaProj X k).map_op v.2⟩
  invFun u := ⟨∑ k, sigmaIncl K L k (u k), Submodule.sum_mem _ fun k _ =>
    map_mem_hwSpace (isHom_sigmaIncl X k).map_op (u k).2⟩
  map_add' u v := by
    funext k
    exact Subtype.ext (map_add _ _ _)
  map_smul' c v := by
    funext k
    exact Subtype.ext (map_smul _ _ _)
  left_inv v := Subtype.ext (sum_sigmaProj v.1)
  right_inv u := by
    classical
    funext k
    refine Subtype.ext ?_
    change sigmaProj K L k (∑ k', sigmaIncl K L k' (u k').1) = (u k).1
    rw [map_sum, Finset.sum_eq_single k (fun k' _ h => sigmaProj_sigmaIncl_of_ne h _)
      (fun h => absurd (Finset.mem_univ k) h), sigmaProj_sigmaIncl]

/-- **Dimensions of spaces of highest vectors add up** in a finite direct sum, if the summands have finite bases. -/
theorem finrank_hwSpace_sigma {κ : Type*} [Fintype κ] {L : κ → Type*} [∀ k, Finite (L k)]
    (X : ∀ k, GlRep K p (L k)) (o : List I) (w : I → ℤ) :
    Module.finrank K ((sigma X).hwSpace o w) = ∑ k, Module.finrank K ((X k).hwSpace o w) := by
  have : ∀ k, Module.Free K ((X k).hwSpace o w) := fun k =>
    let := Module.addCommMonoidToAddCommGroup K (M := (X k).hwSpace o w)
    Module.Free.of_divisionRing K _
  rw [(hwSpaceSigmaEquiv X o w).finrank_eq, Module.finrank_pi_fintype]

/-- **Two pieces.** Let the linear maps `f₁`, `f₂` from the representations `A` and `B` to `ρ` commute with the matrix
units, and let `(a, b) ↦ f₁ a + f₂ b` be bijective. Then the dimension of the space of highest vectors of `ρ` is the sum
of the dimensions for `A` and `B`, if `A` and `B` have finite bases. -/
theorem finrank_hwSpace_of_coprod {J₁ J₂ : Type*} [Finite J₁] [Finite J₂] {A : GlRep K p J₁} {B : GlRep K p J₂}
    {f₁ : (J₁ →₀ K) →ₗ[K] (J →₀ K)} {f₂ : (J₂ →₀ K) →ₗ[K] (J →₀ K)} (h₁ : ∀ x v, f₁ (A.op x v) = ρ.op x (f₁ v))
    (h₂ : ∀ x v, f₂ (B.op x v) = ρ.op x (f₂ v)) (hF : Function.Bijective (f₁.coprod f₂)) :
    Module.finrank K (ρ.hwSpace o w) = Module.finrank K (A.hwSpace o w) + Module.finrank K (B.hwSpace o w) := by
  let F := LinearEquiv.ofBijective (f₁.coprod f₂) hF
  have hFv : ∀ a b, F (a, b) = f₁ a + f₂ b := fun a b => rfl
  -- the operators act on the two pieces separately
  have hop : ∀ x a b, ρ.op x (F (a, b)) = F (A.op x a, B.op x b) := fun x a b => by
    rw [hFv, hFv, map_add, h₁, h₂]
  have h : ((A.hwSpace o w).prod (B.hwSpace o w)).map (F : ((J₁ →₀ K) × (J₂ →₀ K)) →ₗ[K] (J →₀ K)) =
      ρ.hwSpace o w := by
    ext v
    constructor
    · rintro ⟨⟨a, b⟩, ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, rfl⟩
      refine ⟨fun i => ?_, (ha2.and hb2).imp fun hab => ?_⟩
      · change ρ.op (i, i) (F (a, b)) = (w i : K) • F (a, b)
        rw [hop, ha1 i, hb1 i, ← map_smul, Prod.smul_mk]
      · change ρ.op _ (F (a, b)) = 0
        rw [hop, hab.1, hab.2]
        exact map_zero F
    · intro hv
      obtain ⟨⟨a, b⟩, rfl⟩ := F.surjective v
      refine ⟨(a, b), ⟨⟨fun i => ?_, hv.2.imp fun h => ?_⟩, ⟨fun i => ?_, hv.2.imp fun h => ?_⟩⟩, rfl⟩
      · have h1 := hv.1 i
        rw [hop, ← map_smul, Prod.smul_mk] at h1
        exact (Prod.ext_iff.mp (F.injective h1)).1
      · rw [hop, ← map_zero F] at h
        exact (Prod.ext_iff.mp (F.injective h)).1
      · have h1 := hv.1 i
        rw [hop, ← map_smul, Prod.smul_mk] at h1
        exact (Prod.ext_iff.mp (F.injective h1)).2
      · rw [hop, ← map_zero F] at h
        exact (Prod.ext_iff.mp (F.injective h)).2
  have : Module.Free K (A.hwSpace o w) :=
    let := Module.addCommMonoidToAddCommGroup K (M := A.hwSpace o w)
    Module.Free.of_divisionRing K _
  have : Module.Free K (B.hwSpace o w) :=
    let := Module.addCommMonoidToAddCommGroup K (M := B.hwSpace o w)
    Module.Free.of_divisionRing K _
  rw [← h, LinearEquiv.finrank_map_eq, (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod]

end Highest

/-! ### Multiplicities of types -/

section Types

variable {K : Type*} [Field K] [CharZero K] {I : Type*} [DecidableEq I] [Fintype I] {p : I → Parity} {J J' : Type*}
  {ρ : GlRep K p J} {σ : GlRep K p J'} {o : List I} {l k : YoungDiagram}

variable (ρ) in
/-- **The multiplicity of the type `k`**: the dimension of the space of the highest vectors whose weight is the reading
of `k` along the order `o`. In a direct sum of representations of covariant types it is the number of the summands of
the type `k` (`mult_sigma_of_mem`, `mult_sigma_of_notMem`). -/
def mult (o : List I) (k : YoungDiagram) : ℕ := Module.finrank K (ρ.hwSpace o fun i => (reading p k o i : ℤ))

omit [CharZero K] [Fintype I] in
/-- Isomorphic representations have the same multiplicities. The isomorphism only has to commute with the matrix
units. -/
theorem mult_of_equiv (f : (J →₀ K) ≃ₗ[K] (J' →₀ K)) (hf : ∀ x v, f (ρ.op x v) = σ.op x (f v)) :
    ρ.mult o k = σ.mult o k :=
  finrank_hwSpace_of_equiv f hf

omit [CharZero K] [Fintype I] in
/-- Equivalent representations have the same multiplicities. -/
theorem Equivalent.mult_eq (h : ρ.Equivalent σ) : ρ.mult o k = σ.mult o k := by
  obtain ⟨f, hf⟩ := h
  exact mult_of_equiv f hf.map_op

omit [Fintype I] in
/-- In a representation of covariant type `l` the highest vectors whose weight is the reading of `l` are the multiples
of one highest vector. -/
theorem IsCovariant.hwSpace_eq (hρ : ρ.IsCovariant l) (ho : IsOrder o) {v : J →₀ K}
    (hv : ρ.IsHighest o (fun i => reading p l o i) v) : ρ.hwSpace o (fun i => reading p l o i) = K ∙ v := by
  ext u
  rw [mem_hwSpace_iff, Submodule.mem_span_singleton]
  constructor
  · rintro (rfl | hu)
    · exact ⟨0, zero_smul _ _⟩
    · obtain ⟨-, c, -, hc⟩ := hv.unique hρ.1 ho hu
      exact ⟨c, hc.symm⟩
  · rintro ⟨c, rfl⟩
    by_cases hc : c = 0
    · exact .inl (by rw [hc, zero_smul])
    · exact .inr ⟨smul_ne_zero hc hv.ne_zero, fun i => by rw [map_smul, hv.weight i, smul_comm],
        hv.raise.imp fun h => by rw [map_smul, h, smul_zero]⟩

omit [Fintype I] in
/-- **A representation of covariant type `l` contains the type `l` once.** -/
theorem IsCovariant.mult_self (hρ : ρ.IsCovariant l) (ho : IsOrder o) : ρ.mult o l = 1 := by
  obtain ⟨-, v, hv⟩ := hρ.exists_isHighest ho
  rw [mult, hρ.hwSpace_eq ho hv, finrank_span_singleton hv.ne_zero]

/-- **A representation of covariant type `l` does not contain other types** of the hook. -/
theorem IsCovariant.mult_of_ne (hρ : ρ.IsCovariant l) (ho : IsOrder o) (hk : InHook p k) (h : k ≠ l) :
    ρ.mult o k = 0 := by
  obtain ⟨hl, v, hv⟩ := hρ.exists_isHighest ho
  have h0 : ρ.hwSpace o (fun i => (reading p k o i : ℤ)) = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun u hu => ?_
    rcases mem_hwSpace_iff.mp hu with h1 | h1
    · exact h1
    · -- a highest vector of another weight would give the same reading
      refine absurd (eq_of_reading_eq ho.nodup (fun i _ => ?_) ((rest_eq_bot_iff_inHook ho).mpr hk) hl) h
      exact_mod_cast congrFun (hv.unique hρ.1 ho h1).1 i
  rw [mult, h0, finrank_bot]

/-- **The multiplicity in a direct sum**: a type of the decomposition occurs once. -/
theorem mult_sigma_of_mem {T : Finset YoungDiagram} {d : T → ℕ} {X : ∀ s : T, GlRep K p (Fin (d s))}
    (hX : ∀ s, (X s).IsCovariant s) (ho : IsOrder o) (hk : k ∈ T) : (sigma X).mult o k = 1 := by
  rw [mult, finrank_hwSpace_sigma, Finset.sum_eq_single ⟨k, hk⟩ (fun s _ h => ?_) (fun h => absurd
    (Finset.mem_univ _) h)]
  · exact (hX ⟨k, hk⟩).mult_self ho
  · exact (hX s).mult_of_ne ho (hX ⟨k, hk⟩).inHook fun h' => h (Subtype.ext h'.symm)

/-- **The multiplicity in a direct sum**: a diagram of the hook that is not a type of the decomposition does not
occur. -/
theorem mult_sigma_of_notMem {T : Finset YoungDiagram} {d : T → ℕ} {X : ∀ s : T, GlRep K p (Fin (d s))}
    (hX : ∀ s, (X s).IsCovariant s) (ho : IsOrder o) (hk' : InHook p k) (hk : k ∉ T) : (sigma X).mult o k = 0 := by
  rw [mult, finrank_hwSpace_sigma]
  exact Finset.sum_eq_zero fun s _ => (hX s).mult_of_ne ho hk' fun h => hk (h ▸ s.2)

/-- In a direct sum of representations of covariant types the multiplicity is at most one, and a type with
multiplicity one belongs to the decomposition. -/
theorem mult_sigma_le_one {T : Finset YoungDiagram} {d : T → ℕ} {X : ∀ s : T, GlRep K p (Fin (d s))}
    (hX : ∀ s, (X s).IsCovariant s) (ho : IsOrder o) (hk' : InHook p k) :
    (sigma X).mult o k ≤ 1 ∧ ((sigma X).mult o k ≠ 0 → k ∈ T) := by
  by_cases hk : k ∈ T
  · rw [mult_sigma_of_mem hX ho hk]
    exact ⟨le_rfl, fun _ => hk⟩
  · rw [mult_sigma_of_notMem hX ho hk' hk]
    exact ⟨zero_le_one, fun h => absurd rfl h⟩

end Types

/-! ### The defining representation -/

section Vector

variable {K : Type*} [Field K] {I : Type*} [DecidableEq I] {p : I → Parity}

omit [DecidableEq I] in
/-- The matrix unit `E_ab` maps `c e_d` to `c e_a` if `b = d`, and to zero otherwise. -/
theorem vectorRep_op_single [DecidableEq I] (x : I × I) (d : I) (c : K) :
    (vectorRep K p).op x (Finsupp.single d c) = if x.2 = d then Finsupp.single x.1 c else 0 := by
  rw [op_single]
  change c • (if x.2 = d then Finsupp.single x.1 (1 : K) else 0) = _
  split_ifs
  · rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  · rw [smul_zero]

/-- A row of a Young diagram has the length `n` if its cells are those in the columns `j < n`. -/
theorem rowLen_eq_of_mem_iff {μ : YoungDiagram} {i n : ℕ} (h : ∀ j, (i, j) ∈ μ ↔ j < n) : μ.rowLen i = n :=
  Nat.le_antisymm (Nat.le_of_not_lt fun h1 => lt_irrefl n ((h n).mp (YoungDiagram.mem_iff_lt_rowLen.mpr h1)))
    (Nat.le_of_not_lt fun h1 => lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.mp ((h _).mpr h1)))

/-- A column of a Young diagram has the length `n` if its cells are those in the rows `i < n`. -/
theorem colLen_eq_of_mem_iff {μ : YoungDiagram} {j n : ℕ} (h : ∀ i, (i, j) ∈ μ ↔ i < n) : μ.colLen j = n :=
  Nat.le_antisymm (Nat.le_of_not_lt fun h1 => lt_irrefl n ((h n).mp (YoungDiagram.mem_iff_lt_colLen.mpr h1)))
    (Nat.le_of_not_lt fun h1 => lt_irrefl _ (YoungDiagram.mem_iff_lt_colLen.mp ((h _).mpr h1)))

/-- **The defining representation has the covariant type of one cell**, if there is at least one index. -/
theorem isCovariant_vectorRep [Fintype I] [Nonempty I] : (vectorRep K p).IsCovariant (rowDiagram 1) := by
  classical
  obtain ⟨a⟩ := ‹Nonempty I›
  let o : List I := a :: (Finset.univ.erase a).toList
  have ho : IsOrder o := ⟨List.nodup_cons.mpr ⟨fun h => (Finset.mem_erase.mp (Finset.mem_toList.mp h)).1 rfl,
    Finset.nodup_toList _⟩, fun i => by
      by_cases h : i = a
      · exact h ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩))⟩
  -- the reading of one cell along `o`: one for `a`, zero for the other indices
  have h1 : strip (p a) (rowDiagram 1) = ⊥ := by
    rw [eq_bot_iff_notMem]
    cases p a <;> simp [strip, mem_innerPart, mem_rowDiagram]
  have h2 : ∀ i, (reading p (rowDiagram 1) o i : ℤ) = if i = a then 1 else 0 := fun i => by
    by_cases h : i = a
    · subst h
      rw [reading_cons_self, ite_eq_left rfl]
      cases p i
      · change (((rowDiagram 1).rowLen 0 : ℕ) : ℤ) = 1
        rw [rowLen_eq_of_mem_iff (n := 1) fun j => by rw [mem_rowDiagram]; omega]
        rfl
      · change (((rowDiagram 1).colLen 0 : ℕ) : ℤ) = 1
        rw [colLen_eq_of_mem_iff (n := 1) fun j => by rw [mem_rowDiagram]; omega]
        rfl
    · rw [reading_cons_of_ne p h, h1, ite_eq_right h, reading_bot]
      rfl
  have h3 : ∀ x : I × I, o.idxOf x.1 < o.idxOf x.2 → x.2 ≠ a := fun x hx h => by
    rw [h, List.idxOf_cons_self] at hx
    exact Nat.not_lt_zero _ hx
  refine ⟨⟨⟨a⟩, fun S hS => ?_⟩, o, ho, ?_, Finsupp.single a 1, ?_, fun i => ?_, ?_⟩
  · -- a nonzero invariant subspace contains a basis vector, and then all basis vectors
    by_cases h0 : S = ⊥
    · exact .inl h0
    refine .inr (Submodule.eq_top_iff'.mpr fun v => ?_)
    obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).mp h0
    obtain ⟨b, hb⟩ := Finsupp.ne_iff.mp hu0
    have h4 : (vectorRep K p).op (b, b) u = Finsupp.single b (u b) := by
      conv_lhs => rw [← Finsupp.sum_single u]
      rw [Finsupp.sum, map_sum, Finset.sum_eq_single b (fun d _ h => by
        rw [vectorRep_op_single, ite_eq_right (Ne.symm h)]) (fun h => by
          rw [Finsupp.notMem_support_iff.mp h, Finsupp.single_zero, map_zero]), vectorRep_op_single,
        ite_eq_left rfl]
    have h5 : ∀ d, Finsupp.single d (1 : K) ∈ S := fun d => by
      have h6 := hS (d, b) _ (hS (b, b) u hu)
      rw [h4, vectorRep_op_single, ite_eq_left rfl] at h6
      have h7 := S.smul_mem (u b)⁻¹ h6
      rwa [Finsupp.smul_single, smul_eq_mul, inv_mul_cancel₀ (by simpa using hb)] at h7
    rw [← Finsupp.sum_single v]
    exact Submodule.finsuppSum_mem _ _ _ _ fun d _ => by
      rw [← mul_one (v d), ← smul_eq_mul, ← Finsupp.smul_single]
      exact S.smul_mem _ (h5 d)
  · change rest p (strip (p a) (rowDiagram 1)) _ = ⊥
    rw [h1, rest_eq]
    exact (parts_bot _ _).1
  · exact fun h => one_ne_zero (Finsupp.single_eq_zero.mp h)
  · rw [vectorRep_op_single, h2]
    dsimp only
    by_cases h4 : i = a
    · subst h4
      simp
    · rw [ite_eq_right h4, ite_eq_right h4, Int.cast_zero, zero_smul]
  · refine ho.pairwise_iff.mpr fun x y hxy => ?_
    rw [vectorRep_op_single, ite_eq_right (h3 (x, y) hxy)]

end Vector

/-! ### Tensor products of direct sums -/

section SigmaTensor

variable {K : Type*} [Field K] {I : Type*} [DecidableEq I] {p : I → Parity} {J : Type*} {κ : Type*}
  {L : κ → Type*}

variable (K L J) in
/-- The isomorphism of the vector spaces `(⊕_k Y_k) ⊗ σ ≅ ⊕_k (Y_k ⊗ σ)`. -/
def sigmaTensorEquiv : ((Σ k, L k) × J →₀ K) ≃ₗ[K] ((Σ k, L k × J) →₀ K) :=
  Finsupp.domLCongr (Equiv.sigmaProdDistrib L J)

/-- The isomorphism `(⊕_k Y_k) ⊗ σ ≅ ⊕_k (Y_k ⊗ σ)` on a tensor product of a vector of a summand and a vector. -/
private theorem domLCongr_pair (k : κ) (u : L k →₀ K) (y : J →₀ K) :
    sigmaTensorEquiv K J L (pair (sigmaIncl K L k u) y) = sigmaIncl K _ k (pair u y) := by
  ext ⟨k', j, a⟩
  rw [sigmaTensorEquiv, Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
  change pair (sigmaIncl K L k u) y (⟨k', j⟩, a) = _
  rw [pair_apply]
  by_cases h : k' = k
  · subst h
    rw [sigmaIncl_apply, sigmaIncl_apply, pair_apply]
  · rw [sigmaIncl_apply_of_ne (Ne.symm h), sigmaIncl_apply_of_ne (Ne.symm h), zero_mul]

/-- **The tensor product of a direct sum** with a representation `σ` is the direct sum of the tensor products. -/
theorem sigma_tensor_op (Y : ∀ k, GlRep K p (L k)) (σ : GlRep K p J) (x : I × I) (v : (Σ k, L k) × J →₀ K) :
    sigmaTensorEquiv K J L (((sigma Y).tensor σ).op x v) =
      (sigma fun k => (Y k).tensor σ).op x (sigmaTensorEquiv K J L v) := by
  refine LinearMap.congr_fun (Finsupp.lhom_ext (φ := (sigmaTensorEquiv K J L).toLinearMap ∘ₗ
    ((sigma Y).tensor σ).op x) (ψ := (sigma fun k => (Y k).tensor σ).op x ∘ₗ
      (sigmaTensorEquiv K J L).toLinearMap) fun ⟨⟨k, j⟩, a⟩ c => ?_) v
  have h1 : Finsupp.single ((⟨k, j⟩ : Σ k, L k), a) c = pair (sigmaIncl K L k (Finsupp.single j c))
      (Finsupp.single a 1) := by
    rw [sigmaIncl_single, pair_single, mul_one]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [h1, tensor_op, map_add, ← (isHom_sigmaIncl Y k).map_op, ← (isHom_sigmaIncl Y k).map_signOp, domLCongr_pair,
    domLCongr_pair, domLCongr_pair, ← map_add, ← tensor_op]
  exact (isHom_sigmaIncl (fun k => (Y k).tensor σ) k).map_op x _

end SigmaTensor

/-! ### The restriction of `ρ ⊗ V` -/

section Restriction

variable {K : Type*} [Field K] {I I' : Type*} [DecidableEq I] [DecidableEq I'] {p : I → Parity} {J : Type*}
  {e : I' → I} (he : Function.Injective e) {z : I} (hz : ∀ i, i ≠ z ↔ i ∈ Set.range e)
include he

omit [DecidableEq I] [DecidableEq I'] in
/-- The coordinates of the inclusion of `ρ ⊗ V'`: the basis vector `(j, c)` goes to `(j, e(c))`. -/
private theorem mapDomain_prodMap_apply (a : J × I' →₀ K) (j : J) (c : I') :
    Finsupp.mapDomain (Prod.map id e) a (j, e c) = a (j, c) :=
  Finsupp.mapDomain_apply_of_injective (Function.injective_id.prodMap he) a (j, c)

omit [DecidableEq I] [DecidableEq I'] he in
include hz in
/-- The inclusion of `ρ ⊗ V'` has no coordinates for the basis vectors `(j, z)`. -/
private theorem mapDomain_prodMap_z (a : J × I' →₀ K) (j : J) : Finsupp.mapDomain (Prod.map id e) a (j, z) = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ fun ⟨⟨_, c⟩, h⟩ => (hz _).mpr ⟨c, rfl⟩ (Prod.ext_iff.mp h).2

omit [DecidableEq I] [DecidableEq I'] he in
/-- The coordinates of the inclusion of `ρ ⊗ e_z`. -/
private theorem mapDomain_z_apply (b : J →₀ K) (j : J) : Finsupp.mapDomain (fun j : J => (j, z)) b (j, z) = b j :=
  Finsupp.mapDomain_apply_of_injective (fun _ _ h => (Prod.ext_iff.mp h).1) b j

omit [DecidableEq I] [DecidableEq I'] he in
include hz in
/-- The inclusion of `ρ ⊗ e_z` has no coordinates for the basis vectors `(j, e(c))`. -/
private theorem mapDomain_z_prodMap (b : J →₀ K) (j : J) (c : I') :
    Finsupp.mapDomain (fun j : J => (j, z)) b (j, e c) = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ fun ⟨_, h⟩ => (hz _).mpr ⟨c, rfl⟩ (Prod.ext_iff.mp h).2.symm

omit [DecidableEq I] [DecidableEq I'] in
/-- The inclusion of `ρ ⊗ V'` on a tensor product of two vectors. -/
private theorem mapDomain_prodMap_pair (u : J →₀ K) (y : I' →₀ K) :
    Finsupp.mapDomain (Prod.map id e) (pair u y) = pair u (Finsupp.mapDomain e y) := by
  ext ⟨j, i⟩
  by_cases hi : i ∈ Set.range e
  · obtain ⟨c, rfl⟩ := hi
    rw [mapDomain_prodMap_apply he, pair_apply, pair_apply, Finsupp.mapDomain_apply_of_injective he]
  · have h1 : (j, i) ∉ Set.range (Prod.map id e) := fun h' => hi (by
      obtain ⟨⟨_, c⟩, h⟩ := h'
      exact ⟨c, (Prod.ext_iff.mp h).2⟩)
    rw [Finsupp.mapDomain_of_notMem_range _ _ h1, pair_apply, Finsupp.mapDomain_of_notMem_range _ _ hi, mul_zero]

omit [DecidableEq I'] he in
/-- The inclusion of `ρ ⊗ e_z` on a vector. -/
private theorem mapDomain_z_eq (u : J →₀ K) :
    Finsupp.mapDomain (fun j : J => (j, z)) u = pair u (Finsupp.single z 1) := by
  ext ⟨j, i⟩
  by_cases hi : i = z
  · subst hi
    rw [mapDomain_z_apply, pair_apply, Finsupp.single_eq_same, mul_one]
  · rw [Finsupp.mapDomain_of_notMem_range _ _ fun ⟨_, h⟩ => hi (Prod.ext_iff.mp h).2.symm, pair_apply,
      Finsupp.single_eq_of_ne hi, mul_zero]

/-- The matrix units of `𝔤𝔩(I')` on the defining representation of `𝔤𝔩(I)` restricted to the span of the `e_{e(c)}`. -/
private theorem vectorRep_op_mapDomain (x : I' × I') (y : I' →₀ K) :
    (vectorRep K p).op (e x.1, e x.2) (Finsupp.mapDomain e y) =
      Finsupp.mapDomain e ((vectorRep K (p ∘ e)).op x y) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y y' h h' => rw [Finsupp.mapDomain_add, map_add, h, h', map_add, Finsupp.mapDomain_add]
  | single c a =>
    rw [Finsupp.mapDomain_single, vectorRep_op_single, vectorRep_op_single]
    by_cases h : x.2 = c
    · rw [ite_eq_left (congrArg e h), ite_eq_left h, Finsupp.mapDomain_single]
    · rw [ite_eq_right (fun h' => h (he h')), ite_eq_right h, Finsupp.mapDomain_zero]

omit [DecidableEq I'] he in
include hz in
/-- The matrix units of `𝔤𝔩(I')` annihilate `e_z`. -/
private theorem vectorRep_op_z (x : I' × I') : (vectorRep K p).op (e x.1, e x.2) (Finsupp.single z 1) = 0 := by
  rw [vectorRep_op_single, ite_eq_right ((hz (e x.2)).mpr ⟨x.2, rfl⟩)]

include hz in
/-- **The restriction of `ρ ⊗ V` to `𝔤𝔩(I')`** is `ρ|' ⊗ V' ⊕ ρ|'`, where `V'` is the defining representation of
`𝔤𝔩(I')`: the multiplicities add up, if `ρ` has a finite basis. -/
theorem mult_tensor_vector_restrict [Finite J] [Finite I'] (ρ : GlRep K p J) (o : List I') (k : YoungDiagram) :
    ((ρ.tensor (vectorRep K p)).restrict he).mult o k =
      ((ρ.restrict he).tensor (vectorRep K (p ∘ e))).mult o k + (ρ.restrict he).mult o k := by
  refine finrank_hwSpace_of_coprod (f₁ := Finsupp.lmapDomain K K (Prod.map id e))
    (f₂ := Finsupp.lmapDomain K K fun j => (j, z)) (fun x v => ?_) (fun x v => ?_) ⟨?_, fun y => ?_⟩
  · -- the inclusion of `ρ|' ⊗ V'` commutes with the matrix units
    refine LinearMap.congr_fun (linearMap_ext_pair (f := Finsupp.lmapDomain K K (Prod.map id e) ∘ₗ
      ((ρ.restrict he).tensor (vectorRep K (p ∘ e))).op x) (g := ((ρ.tensor (vectorRep K p)).restrict he).op x ∘ₗ
        Finsupp.lmapDomain K K (Prod.map id e)) fun u y => ?_) v
    simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply, restrict_op, tensor_op, Finsupp.mapDomain_add,
      mapDomain_prodMap_pair he, vectorRep_op_mapDomain he]
    rfl
  · -- the inclusion of `ρ|' ⊗ e_z` commutes with the matrix units
    simp only [Finsupp.lmapDomain_apply, mapDomain_z_eq, restrict_op, tensor_op, vectorRep_op_z hz, pair_zero_right,
      add_zero]
  · rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ h
    have h1 : ∀ i, Finsupp.mapDomain (Prod.map id e) a i + Finsupp.mapDomain (fun j : J => (j, z)) b i = 0 := fun i =>
      by simpa using congrArg (fun f => f i) h
    refine Prod.ext (Finsupp.ext fun ⟨j, c⟩ => ?_) (Finsupp.ext fun j => ?_)
    · have h2 := h1 (j, e c)
      rwa [mapDomain_prodMap_apply he, mapDomain_z_prodMap hz, add_zero] at h2
    · have h2 := h1 (j, z)
      rwa [mapDomain_prodMap_z hz, mapDomain_z_apply, zero_add] at h2
  · refine ⟨(Finsupp.comapDomain (Prod.map id e) y (Function.injective_id.prodMap he).injOn,
      Finsupp.comapDomain (fun j : J => (j, z)) y fun _ _ _ _ h => (Prod.ext_iff.mp h).1), ?_⟩
    ext ⟨j, i⟩
    change Finsupp.mapDomain (Prod.map id e) _ (j, i) + Finsupp.mapDomain (fun j : J => (j, z)) _ (j, i) = y (j, i)
    by_cases hi : i = z
    · subst hi
      rw [mapDomain_prodMap_z hz, mapDomain_z_apply, zero_add]
      rfl
    · obtain ⟨c, rfl⟩ := (hz i).mp hi
      rw [mapDomain_prodMap_apply he, mapDomain_z_prodMap hz, add_zero]
      rfl

end Restriction

/-! ### The count -/

section Count

variable {K : Type*} [Field K] [CharZero K]

omit [Field K] [CharZero K] in
/-- A diagram contained in a diagram of the hook belongs to the hook. -/
theorem InHook.of_le {I₀ : Type*} [Fintype I₀] {q : I₀ → Parity} {k k' : YoungDiagram} (hk : InHook q k)
    (h : k' ≤ k) : InHook q k' := fun h' => hk (h h')

/-- **The upper half of the Pieri rule for one cell, as a statement on multiplicities**: the type `s` occurs at most
once in `ρ ⊗ V`, and only if `s` has one cell more than `r`. -/
theorem IsCovariant.mult_tensor_vector_le {I₀ : Type u} [DecidableEq I₀] [Fintype I₀] {q : I₀ → Parity}
    {o : List I₀} (ho : IsOrder o) {J : Type*} {ρ : GlRep K q J} {r s : YoungDiagram} (hρ : ρ.IsCovariant r)
    (hs : InHook q s) : (ρ.tensor (vectorRep K q)).mult o s ≤ 1 ∧
      ((ρ.tensor (vectorRep K q)).mult o s ≠ 0 → IsHorizontalStrip r s ∧ s.card = r.card + 1) := by
  rcases isEmpty_or_nonempty I₀ with hI | hI
  · -- without indices the tensor product is zero
    have h0 : (ρ.tensor (vectorRep K q)).hwSpace o (fun i => (reading q s o i : ℤ)) = ⊥ :=
      (Submodule.eq_bot_iff _).mpr fun v _ => Subsingleton.elim v 0
    rw [mult, h0, finrank_bot]
    exact ⟨zero_le_one, fun h => absurd rfl h⟩
  · obtain ⟨T, hT, d, X, hX, f, hf⟩ := hρ.tensor_row (isCovariant_vectorRep (K := K) (p := q))
    rw [mult_of_equiv f hf.map_op]
    obtain ⟨h1, h2⟩ := mult_sigma_le_one hX ho hs
    exact ⟨h1, fun h => hT s (h2 h)⟩

variable {I I' : Type u} [DecidableEq I] [Fintype I] [DecidableEq I'] [Fintype I'] {p : I → Parity}
  {e : I' → I} (he : Function.Injective e) {z : I} (hz : ∀ i, i ≠ z ↔ i ∈ Set.range e) (hpz : p z = .even)
  {o' : List I'} (ho' : IsOrder o')

include hz hpz ho' in
/-- **The upper half of the branching rule, as a statement on multiplicities**: the type `k` occurs at most once in
the restriction of a representation of covariant type `l`, and only if `l/k` is a horizontal strip. -/
theorem IsCovariant.mult_restrict_le {J : Type*} {σ : GlRep K p J} {l k : YoungDiagram} (hσ : σ.IsCovariant l)
    (hk : InHook (p ∘ e) k) :
    (σ.restrict he).mult o' k ≤ 1 ∧ ((σ.restrict he).mult o' k ≠ 0 → IsHorizontalStrip k l) := by
  obtain ⟨T, hT, d, X, Φ, hX, hΦ, -⟩ := hσ.restrict he hz hpz
  rw [mult_of_equiv Φ hΦ.map_op]
  obtain ⟨h1, h2⟩ := mult_sigma_le_one hX ho' hk
  exact ⟨h1, fun h => hT k (h2 h)⟩

include hz hpz ho' in
/-- **The count.** Let `ρ` have the covariant type `t`, and suppose that its restriction to `𝔤𝔩(I')` contains every
type `k'` of the hook with `t/k'` a horizontal strip, and that the Pieri rule for one cell holds for `𝔤𝔩(I')`. Let
`ρ ⊗ V` be the direct sum of the representations `X_s`, `s ∈ T`. If `s ⊇ t` has one cell more and `s/k` is a horizontal
strip for a diagram `k` of the hook of `I'`, then `s ∈ T`, and the restriction of `X_s` contains the type `k`.

*Proof.* The number of the summands of the type `k` of the restriction of `ρ ⊗ V` is the number of the `s ∈ T` whose
summand `X_s` contains `k` (decomposition of `ρ ⊗ V`), and it is the number of the diagrams `k' ⊆ k` with one cell less
such that `t/k'` is a horizontal strip, plus one if `t/k` is a horizontal strip (`mult_tensor_vector_restrict`). By the
combinatorial bounds no diagram `s` can be missing. -/
theorem exists_mem_of_count {d : ℕ} {ρ : GlRep K p (Fin d)} {t : YoungDiagram} (hρ : ρ.IsCovariant t)
    (hBE : ∀ k, InHook (p ∘ e) k → IsHorizontalStrip k t → (ρ.restrict he).mult o' k ≠ 0)
    (hPE : ∀ (d : ℕ) (σ : GlRep K (p ∘ e) (Fin d)) (r s : YoungDiagram), σ.IsCovariant r → InHook (p ∘ e) s →
      r ≤ s → s.card = r.card + 1 → (σ.tensor (vectorRep K (p ∘ e))).mult o' s ≠ 0)
    {T : Finset YoungDiagram} (hT : ∀ s ∈ T, IsHorizontalStrip t s ∧ s.card = t.card + 1) {dX : T → ℕ}
    {X : ∀ s : T, GlRep K p (Fin (dX s))} (hX : ∀ s, (X s).IsCovariant s)
    (hiso : (ρ.tensor (vectorRep K p)).Equivalent (sigma X)) {s : YoungDiagram} (hst : t ≤ s)
    (hs : s.card = t.card + 1) {k : YoungDiagram} (hk : InHook (p ∘ e) k) (hks : IsHorizontalStrip k s) :
    ∃ h : s ∈ T, ((X ⟨s, h⟩).restrict he).mult o' k ≠ 0 := by
  classical
  -- the branching decomposition of `ρ`
  obtain ⟨Tt, hTt, dY, Y, Φ, hY, hΦ, -⟩ := hρ.restrict he hz hpz
  -- the summands `X_s` that contain the type `k`
  let C : Finset YoungDiagram := (Finset.univ.filter fun s : T => ((X s).restrict he).mult o' k ≠ 0).map
    (Function.Embedding.subtype _)
  -- the diagrams `k' ⊆ k` with one cell less in the decomposition of `ρ|'`
  let A : Finset YoungDiagram := (Finset.univ.filter fun k' : Tt => (k' : YoungDiagram) ≤ k ∧
    k.card = (k' : YoungDiagram).card + 1).map (Function.Embedding.subtype _)
  -- the first count, by the decomposition of `ρ ⊗ V`
  have h1 : ((ρ.tensor (vectorRep K p)).restrict he).mult o' k = C.card := by
    obtain ⟨f, hf⟩ := hiso
    rw [mult_of_equiv f (hf.restrict he).map_op,
      mult_of_equiv (ρ := (sigma X).restrict he) (σ := sigma fun s => (X s).restrict he) (LinearEquiv.refl K _)
        fun x v => rfl, mult,
      finrank_hwSpace_sigma, Finset.card_map, Finset.card_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h2 := ((hX s).mult_restrict_le he hz hpz ho' hk).1
    change ((X s).restrict he).mult o' k = _
    split_ifs with h3
    · omega
    · omega
  -- the second count, by `ρ|' ⊗ V' ⊕ ρ|'`
  have h2 : ((ρ.tensor (vectorRep K p)).restrict he).mult o' k = A.card + if IsHorizontalStrip k t then 1 else 0 := by
    rw [mult_tensor_vector_restrict he hz]
    congr 1
    · rw [(Equivalent.tensor ⟨Φ, hΦ⟩ (Equivalent.refl (vectorRep K (p ∘ e)))).mult_eq,
        mult_of_equiv (sigmaTensorEquiv K I' fun k : Tt => Fin (dY k)) (sigma_tensor_op Y (vectorRep K (p ∘ e))), mult,
        finrank_hwSpace_sigma, Finset.card_map, Finset.card_filter]
      refine Finset.sum_congr rfl fun k' _ => ?_
      obtain ⟨h3, h4⟩ := (hY k').mult_tensor_vector_le ho' hk
      change ((Y k').tensor (vectorRep K (p ∘ e))).mult o' k = _
      split_ifs with h5
      · have h6 := hPE _ (Y k') k' k (hY k') hk h5.1 h5.2
        omega
      · by_contra h6
        exact h5 ⟨(h4 (by omega)).1.1, (h4 (by omega)).2⟩
    · rw [mult_of_equiv Φ hΦ.map_op]
      split_ifs with h3
      · exact mult_sigma_of_mem hY ho' ((mult_sigma_le_one hY ho' hk).2 (by
          rw [← mult_of_equiv Φ hΦ.map_op]
          exact hBE k hk h3))
      · exact mult_sigma_of_notMem hY ho' hk fun h4 => h3 (hTt k h4)
  have hA : ∀ k', k' ≤ k → k'.card + 1 = k.card → IsHorizontalStrip k' t → k' ∈ A := by
    intro k' h3 h4 h5
    have h6 : k' ∈ Tt := by
      have h7 := hBE k' (InHook.of_le hk h3) h5
      rw [mult_of_equiv Φ hΦ.map_op] at h7
      exact (mult_sigma_le_one hY ho' (InHook.of_le hk h3)).2 h7
    exact Finset.mem_map.mpr ⟨⟨k', h6⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3, h4.symm⟩, rfl⟩
  have hC : ∀ s ∈ C, t ≤ s ∧ s.card = t.card + 1 ∧ IsHorizontalStrip k s := by
    intro s hs
    obtain ⟨⟨s, hsT⟩, hs1, rfl⟩ := Finset.mem_map.mp hs
    obtain ⟨-, hs2⟩ := Finset.mem_filter.mp hs1
    exact ⟨(hT s hsT).1.1, (hT s hsT).2, ((hX ⟨s, hsT⟩).mult_restrict_le he hz hpz ho' hk).2 hs2⟩
  -- if `s` were missing, then `C ∪ {s}` would violate the bound
  by_contra hne
  have hsC : s ∉ C := fun hs' => by
    obtain ⟨⟨s', hsT⟩, hs1, hs2⟩ := Finset.mem_map.mp hs'
    change s' = s at hs2
    subst hs2
    exact hne ⟨hsT, (Finset.mem_filter.mp hs1).2⟩
  have hC' : ∀ s' ∈ insert s C, t ≤ s' ∧ s'.card = t.card + 1 ∧ IsHorizontalStrip k s' := fun s' hs' => by
    rcases Finset.mem_insert.mp hs' with rfl | hs'
    · exact ⟨hst, hs, hks⟩
    · exact hC s' hs'
  have h3 := Finset.card_insert_of_notMem hsC
  by_cases hkt : IsHorizontalStrip k t
  · have h4 := card_le_of_isHorizontalStrip hkt hA hC'
    rw [ite_eq_left hkt] at h2
    omega
  · have h4 := card_le_of_not_isHorizontalStrip hkt hA hC'
    rw [ite_eq_right hkt] at h2
    omega

end Count

/-! ### The induction on the cells -/

section Induction

variable {K : Type*} [Field K] [CharZero K]

variable (K) in
/-- **The Pieri rule for one cell, for the order `o`**: for every representation `σ` of covariant type `r` with the
basis `Fin d` and every diagram `s` of the hook with one cell more than `r`, the type `s` occurs in `σ ⊗ V`. -/
def PieriOne {I₀ : Type u} [DecidableEq I₀] [Fintype I₀] (q : I₀ → Parity) (o : List I₀) : Prop :=
  ∀ (d : ℕ) (σ : GlRep K q (Fin d)) (r s : YoungDiagram), σ.IsCovariant r → InHook q s → r ≤ s →
    s.card = r.card + 1 → (σ.tensor (vectorRep K q)).mult o s ≠ 0

omit [Field K] [CharZero K] in
/-- If `z` is even, then `I` contains one even index more than `I'` and the same number of odd indices. -/
theorem count_add_one {I I' : Type*} [Fintype I] [Fintype I'] {p : I → Parity} {e : I' → I}
    (he : Function.Injective e) {z : I} (hz : ∀ i, i ≠ z ↔ i ∈ Set.range e) (hpz : p z = .even) :
    evenCount p = evenCount (p ∘ e) + 1 ∧ oddCount p = oddCount (p ∘ e) := by
  classical
  have hzr : z ∉ Set.range e := fun h => (hz z).mpr h rfl
  have h1 : ∀ q : Parity, (Finset.univ.filter fun i => p i = q) =
      ((Finset.univ.filter fun a => p (e a) = q).map ⟨e, he⟩) ∪ if q = .even then {z} else ∅ := fun q => by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    by_cases hi : i = z
    · subst hi
      have : ¬∃ a, p (e a) = q ∧ e a = i := fun ⟨a, _, h⟩ => hzr ⟨a, h⟩
      cases q <;> simp [hpz, this]
    · obtain ⟨a, rfl⟩ := (hz i).mp hi
      cases q <;> simp [he.eq_iff, hi]
  have h2 : Disjoint ((Finset.univ.filter fun a => p (e a) = Parity.even).map ⟨e, he⟩) {z} :=
    Finset.disjoint_singleton_right.mpr fun h => by
      obtain ⟨a, -, ha⟩ := Finset.mem_map.mp h
      exact hzr ⟨a, ha⟩
  refine ⟨?_, ?_⟩
  · rw [evenCount, evenCount, h1, ite_eq_left rfl, Finset.card_union_of_disjoint h2, Finset.card_map,
      Finset.card_singleton]
    rfl
  · rw [oddCount, oddCount, h1, ite_eq_right (by decide), Finset.union_empty, Finset.card_map]
    rfl

/-- The diagram without its first row belongs to the hook of `I'`, if the diagram belongs to the hook of `I`. -/
theorem inHook_innerPart_one {I I' : Type*} [Fintype I] [Fintype I'] {p : I → Parity} {e : I' → I}
    (hc : evenCount p = evenCount (p ∘ e) + 1 ∧ oddCount p = oddCount (p ∘ e)) {s : YoungDiagram}
    (hs : InHook p s) : InHook (p ∘ e) (innerPart s 1 0) := fun h => hs (by
  rw [hc.1, hc.2]
  exact mem_innerPart.mp h)

/-- The diagram without its first row differs from the diagram by a horizontal strip. -/
theorem isHorizontalStrip_innerPart_one (s : YoungDiagram) : IsHorizontalStrip (innerPart s 1 0) s :=
  isHorizontalStrip_iff_rowLen.mpr fun i => by
    simp only [rowLen_innerPart, Nat.sub_zero]
    exact ⟨s.rowLen_anti i (i + 1) (Nat.le_succ i), le_rfl⟩

/-- **Every nonempty diagram has a corner**: the last cell of its last row. -/
theorem exists_corner {s : YoungDiagram} (hs : s ≠ ⊥) : ∃ r, s.rowLen (r + 1) < s.rowLen r := by
  have h1 : (0, 0) ∈ s := by
    by_contra h
    exact hs (eq_bot_iff_notMem.mpr h)
  have h2 : 0 < s.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp h1
  refine ⟨s.colLen 0 - 1, ?_⟩
  have h3 : s.rowLen (s.colLen 0 - 1 + 1) = 0 := by
    rw [Nat.sub_add_cancel h2]
    exact Nat.eq_zero_of_not_pos fun h => lt_irrefl _
      (YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr h))
  rw [h3]
  exact YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))

variable {I I' : Type u} [DecidableEq I] [Fintype I] [DecidableEq I'] [Fintype I'] {p : I → Parity}
  {e : I' → I} (he : Function.Injective e) {z : I} (hz : ∀ i, i ≠ z ↔ i ∈ Set.range e) (hpz : p z = .even)
  {o' : List I'} (ho' : IsOrder o')

include hz hpz ho' in
/-- **The existence half of the branching rule, by induction on the cells**, if the Pieri rule for one cell holds for
`𝔤𝔩(I')`. -/
theorem mult_restrict_ne_zero (hPE : PieriOne K (p ∘ e) o') (N : ℕ) :
    ∀ (d : ℕ) (ρ : GlRep K p (Fin d)) (t : YoungDiagram), ρ.IsCovariant t → t.card = N →
      ∀ k, InHook (p ∘ e) k → IsHorizontalStrip k t → (ρ.restrict he).mult o' k ≠ 0 := by
  induction N with
  | zero =>
    intro d ρ t hρ ht k hk hkt
    -- `t` and `k` are empty, and the restriction is not zero
    have ht0 : t = ⊥ := YoungDiagram.ext (Finset.card_eq_zero.mp ht)
    subst ht0
    have hk0 : k = ⊥ := le_bot_iff.mp hkt.1
    subst hk0
    obtain ⟨T, hT, dY, Y, Φ, hY, hΦ, -⟩ := hρ.restrict he hz hpz
    rw [mult_of_equiv Φ hΦ.map_op]
    by_cases hT0 : (⊥ : YoungDiagram) ∈ T
    · rw [mult_sigma_of_mem hY ho' hT0]
      exact one_ne_zero
    · exfalso
      have hE : IsEmpty (Σ k : T, Fin (dY k)) := ⟨fun x => hT0 (by
        have h1 := x.1.2
        rwa [le_bot_iff.mp (hT _ h1).1] at h1)⟩
      obtain ⟨j⟩ := hρ.1.1
      have h2 : Φ (Finsupp.single j 1) = Φ 0 := Subsingleton.elim _ _
      exact Finsupp.single_ne_zero.mpr one_ne_zero (Φ.injective h2)
  | succ N ih =>
    intro d'' ρ'' s hρ'' hs k hk hks
    -- a diagram `t` with one cell less, a representation of the type `t`, and the count for `t ⊗ V`
    have hs0 : s ≠ ⊥ := fun h => by
      rw [h] at hs
      exact Nat.succ_ne_zero N (hs.symm.trans (Finset.card_empty))
    obtain ⟨r, hr⟩ := exists_corner hs0
    have htc := card_eraseCorner hr
    obtain ⟨n, ρ, hρ⟩ := exists_isCovariant K (InHook.of_le hρ''.inHook (eraseCorner_le (r := r)))
    have : Nonempty I := ⟨z⟩
    obtain ⟨T, hT, dX, X, hX, hiso⟩ := hρ.tensor_row (isCovariant_vectorRep (K := K) (p := p))
    obtain ⟨hsT, hmult⟩ := exists_mem_of_count he hz hpz ho' hρ
      (fun k hk hkt => ih n ρ _ hρ (by omega) k hk hkt) hPE hT hX hiso eraseCorner_le htc.symm hk hks
    -- `ρ''` is equivalent to the summand `X_s` up to a shift of the parities
    obtain ⟨q, f, hf⟩ := hρ''.exists_equivalent (hX ⟨s, hsT⟩)
    rwa [mult_of_equiv f (hf.restrict he).map_op, mult_of_equiv (ρ := ((X ⟨s, hsT⟩).shift q).restrict he)
      (σ := (X ⟨s, hsT⟩).restrict he) (LinearEquiv.refl K _) fun x v => rfl]

include he hz hpz ho' in
/-- **The Pieri rule for one cell for `𝔤𝔩(I)`**, if it holds for `𝔤𝔩(I')`. -/
theorem pieriOne_of_pieriOne (hPE : PieriOne K (p ∘ e) o') {o : List I} (ho : IsOrder o) : PieriOne K p o := by
  intro d ρ r s hρ hs hrs hsc
  have : Nonempty I := ⟨z⟩
  obtain ⟨T, hT, dX, X, hX, hiso⟩ := hρ.tensor_row (isCovariant_vectorRep (K := K) (p := p))
  obtain ⟨hsT, -⟩ := exists_mem_of_count he hz hpz ho' hρ
    (fun k hk hkt => mult_restrict_ne_zero he hz hpz ho' hPE _ d ρ r hρ rfl k hk hkt) hPE hT hX hiso hrs hsc
    (inHook_innerPart_one (count_add_one he hz hpz) hs) (isHorizontalStrip_innerPart_one s)
  rw [hiso.mult_eq, mult_sigma_of_mem hX ho hsT]
  exact one_ne_zero

end Induction

/-! ### The induction on the index sets -/

section IndexSets

variable {K : Type*} [Field K] [CharZero K]

omit [Field K] [CharZero K] in
/-- For the opposite parities the first row of the transposed diagram is the first column of the diagram, and
conversely. -/
theorem firstLen_transpose (q : Parity) (l : YoungDiagram) : firstLen (q + .odd) l.transpose = firstLen q l := by
  cases q
  · exact YoungDiagram.colLen_transpose l 0
  · exact YoungDiagram.rowLen_transpose l 0

omit [Field K] [CharZero K] in
/-- For the opposite parities removing the first row of the transposed diagram is removing the first column of the
diagram, and conversely. -/
theorem strip_transpose (q : Parity) (l : YoungDiagram) : strip (q + .odd) l.transpose = (strip q l).transpose := by
  cases q
  · exact innerPart_transpose l 0 1
  · exact innerPart_transpose l 1 0

omit [Field K] [CharZero K] in
/-- **The reading of the transposed diagram for the opposite parities** is the reading of the diagram, and the rest is
the transposed rest. -/
theorem reading_transpose {I : Type*} [DecidableEq I] {p p' : I → Parity} (hp : ∀ i, p' i = p i + .odd)
    (o : List I) : ∀ l : YoungDiagram, (∀ j, reading p' l.transpose o j = reading p l o j) ∧
      rest p' l.transpose o = (rest p l o).transpose := by
  induction o with
  | nil => exact fun l => ⟨fun j => rfl, rfl⟩
  | cons i o ih =>
    intro l
    have h1 : strip (p' i) l.transpose = (strip (p i) l).transpose := by rw [hp, strip_transpose]
    refine ⟨fun j => ?_, ?_⟩
    · by_cases hj : j = i
      · subst hj
        rw [reading_cons_self, reading_cons_self, hp, firstLen_transpose]
      · rw [reading_cons_of_ne p' hj, reading_cons_of_ne p hj, h1, (ih _).1]
    · change rest p' (strip (p' i) l.transpose) o = (rest p (strip (p i) l) o).transpose
      rw [h1, (ih _).2]

omit [Field K] [CharZero K] in
/-- For the opposite parities the even and the odd indices are exchanged. -/
theorem count_opposite {I : Type*} [Fintype I] {p p' : I → Parity} (hp : ∀ i, p' i = p i + .odd) :
    evenCount p' = oddCount p ∧ oddCount p' = evenCount p := by
  have h : ∀ q, (Finset.univ.filter fun i => p' i = q) = Finset.univ.filter fun i => p i = q + .odd := fun q => by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hp]
    cases p i <;> cases q <;> decide
  exact ⟨by rw [evenCount, h]; rfl, by rw [oddCount, h]; rfl⟩

omit [CharZero K] in
/-- **The covariant type for the opposite parities.** A representation of covariant type `l` for the parities `p` is a
representation of covariant type `lᵗ` for the opposite parities, with the same operators. -/
theorem IsCovariant.changeParity {I : Type*} [DecidableEq I] {p p' : I → Parity} (hp : ∀ i, p' i = p i + .odd)
    (h : ∀ a b, p a + p b = p' a + p' b) {J : Type*} {σ : GlRep K p J} {l : YoungDiagram} (hσ : σ.IsCovariant l) :
    (σ.changeParity h).IsCovariant l.transpose := by
  obtain ⟨⟨h1, h2⟩, o, ho, h3, v, hv1, hv2, hv3⟩ := hσ
  refine ⟨⟨h1, fun S hS => h2 S hS⟩, o, ho, by rw [(reading_transpose hp o l).2, h3, transpose_bot], v, hv1,
    fun i => ?_, hv3⟩
  rw [(reading_transpose hp o l).1 i]
  exact hv2 i

omit [CharZero K] in
/-- The multiplicities in `σ ⊗ V` for the opposite parities: the type `s` becomes the type `sᵗ`. -/
theorem mult_tensor_changeParity {I : Type*} [DecidableEq I] [Fintype I] {p p' : I → Parity}
    (hp : ∀ i, p' i = p i + .odd) (h : ∀ a b, p a + p b = p' a + p' b) {J : Type*} (σ : GlRep K p J) (o : List I)
    (s : YoungDiagram) :
    ((σ.changeParity h).tensor (vectorRep K p')).mult o s.transpose = (σ.tensor (vectorRep K p)).mult o s := by
  have hop : ∀ x, ((σ.changeParity h).tensor (vectorRep K p')).op x = (σ.tensor (vectorRep K p)).op x := fun x => by
    rw [tensor_op_eq, tensor_op_eq, ← h x.1 x.2]
    rfl
  have hw : (fun i => (reading p' s.transpose o i : ℤ)) = fun i => (reading p s o i : ℤ) :=
    funext fun i => by rw [(reading_transpose hp o s).1 i]
  have hsub : ((σ.changeParity h).tensor (vectorRep K p')).hwSpace o (fun i => (reading p s o i : ℤ)) =
      (σ.tensor (vectorRep K p)).hwSpace o (fun i => (reading p s o i : ℤ)) := by
    ext v
    simp only [mem_hwSpace, HasWeight, hop]
  unfold mult
  rw [hw, hsub]

omit [CharZero K] in
/-- **The Pieri rule for one cell for the opposite parities** gives the Pieri rule for one cell. -/
theorem pieriOne_changeParity {I : Type u} [DecidableEq I] [Fintype I] {p p' : I → Parity}
    (hp : ∀ i, p' i = p i + .odd) {o : List I} (h' : PieriOne K p' o) : PieriOne K p o := by
  intro d σ r s hσ hs hrs hsc
  have h : ∀ a b, p a + p b = p' a + p' b := fun a b => by
    rw [hp, hp]
    cases p a <;> cases p b <;> rfl
  have hs' : InHook p' s.transpose := fun h1 => hs (by
    rw [(count_opposite hp).1, (count_opposite hp).2, YoungDiagram.mem_transpose] at h1
    exact h1)
  have h1 := h' d (σ.changeParity h) r.transpose s.transpose (hσ.changeParity hp h) hs'
    (YoungDiagram.transpose_mono hrs) (by rw [YoungDiagram.card_transpose, YoungDiagram.card_transpose, hsc])
  rwa [mult_tensor_changeParity hp h] at h1

/-- **The Pieri rule for one cell without odd indices**, by induction on the number of the even indices. -/
theorem pieriOne_of_oddCount_eq_zero (M : ℕ) : ∀ (I : Type u) [Fintype I] [DecidableEq I] (p : I → Parity),
    evenCount p = M → oddCount p = 0 → ∀ o, IsOrder o → PieriOne K p o := by
  induction M with
  | zero =>
    intro I _ _ p h0 h1 o _ d σ r s _ hs _ hsc
    -- without indices only the empty diagram belongs to the hook
    exfalso
    refine hs ?_
    rw [h0, h1]
    by_contra h2
    have h3 : s = ⊥ := eq_bot_iff_notMem.mpr h2
    rw [h3] at hsc
    exact Nat.succ_ne_zero _ (hsc.symm.trans Finset.card_empty)
  | succ M ih =>
    intro I _ _ p h0 h1 o ho
    obtain ⟨z, hz⟩ : ∃ z, p z = .even := by
      by_contra h2
      push Not at h2
      have h3 : evenCount p = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ => h2 i)
      omega
    have hzz : ∀ i, i ≠ z ↔ i ∈ Set.range (Subtype.val : {i // i ≠ z} → I) :=
      fun i => ⟨fun h => ⟨⟨i, h⟩, rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.2⟩
    obtain ⟨hc1, hc2⟩ := count_add_one Subtype.val_injective hzz hz
    exact pieriOne_of_pieriOne Subtype.val_injective hzz hz (isOrder_evenOdd (p ∘ Subtype.val))
      (ih {i // i ≠ z} (p ∘ Subtype.val) (by omega) (by omega) _ (isOrder_evenOdd _)) ho

/-- **The Pieri rule for one cell for every index set**, by induction on the number of the even indices. Without even
indices it follows from the case without odd indices by `pieriOne_changeParity`. -/
theorem pieriOne (M : ℕ) : ∀ (I : Type u) [Fintype I] [DecidableEq I] (p : I → Parity),
    evenCount p = M → ∀ o, IsOrder o → PieriOne K p o := by
  induction M with
  | zero =>
    intro I _ _ p h0 o ho
    have hp : ∀ i, (fun i => p i + .odd) i = p i + .odd := fun _ => rfl
    obtain ⟨h1, h2⟩ := count_opposite hp
    exact pieriOne_changeParity hp (pieriOne_of_oddCount_eq_zero _ I _ h1 (h2.trans h0) o ho)
  | succ M ih =>
    intro I _ _ p h0 o ho
    obtain ⟨z, hz⟩ : ∃ z, p z = .even := by
      by_contra h2
      push Not at h2
      have h3 : evenCount p = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ => h2 i)
      omega
    have hzz : ∀ i, i ≠ z ↔ i ∈ Set.range (Subtype.val : {i // i ≠ z} → I) :=
      fun i => ⟨fun h => ⟨⟨i, h⟩, rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.2⟩
    obtain ⟨hc1, -⟩ := count_add_one Subtype.val_injective hzz hz
    exact pieriOne_of_pieriOne Subtype.val_injective hzz hz (isOrder_evenOdd (p ∘ Subtype.val))
      (ih {i // i ≠ z} (p ∘ Subtype.val) (by omega) _ (isOrder_evenOdd _)) ho

end IndexSets

/-! ### The theorems -/

section Theorems

variable {K : Type*} [Field K] [CharZero K] {I I' : Type u} [DecidableEq I] [Fintype I] [DecidableEq I'] [Fintype I']
  {p : I → Parity} {J : Type*} {ρ : GlRep K p J}

/-- A representation of covariant type is isomorphic to a representation with the basis `0, …, d - 1`. -/
theorem IsCovariant.exists_fin_basis {l : YoungDiagram} (hρ : ρ.IsCovariant l) :
    ∃ (d : ℕ) (ρ' : GlRep K p (Fin d)) (g : (Fin d →₀ K) ≃ₗ[K] (J →₀ K)), ρ'.IsHom ρ g ∧ ρ'.IsCovariant l := by
  have := hρ.finite
  obtain ⟨d, ρ', f, hf, hr, hhom, -⟩ := hρ.1.isBalanced.exists_subrep (S := ⊤) fun _ _ _ => Submodule.mem_top
  let g := LinearEquiv.ofBijective f ⟨hf, LinearMap.range_eq_top.mp hr⟩
  have hg : ρ'.IsHom ρ g := hhom
  exact ⟨d, ρ', g, hg, (Equivalent.isCovariant_iff ⟨g, hg⟩).mpr hρ⟩

/-- **The existence half of the Pieri rule for one cell.** Let `ρ` have the covariant type `r`, and let `s` be a
diagram of the hook with one cell more than `r`. Then `s` is one of the types of every decomposition of `ρ ⊗ V`, where
`V` is the defining representation. -/
theorem IsCovariant.mem_of_tensor_vector {r s : YoungDiagram} (hρ : ρ.IsCovariant r) {T : Finset YoungDiagram}
    (hT : (ρ.tensor (vectorRep K p)).IsSumCovariant fun s : T => (s : YoungDiagram)) (hrs : r ≤ s)
    (hsc : s.card = r.card + 1) (hs : InHook p s) : s ∈ T := by
  obtain ⟨d, ρ', g, hg, hρ'⟩ := hρ.exists_fin_basis
  have h1 := pieriOne _ I p rfl _ (isOrder_evenOdd p) d ρ' r s hρ' hs hrs hsc
  obtain ⟨dX, X, hX, f, hf⟩ := hT
  rw [(Equivalent.tensor ⟨g, hg⟩ (Equivalent.refl (vectorRep K p))).mult_eq, mult_of_equiv f hf.map_op] at h1
  exact (mult_sigma_le_one hX (isOrder_evenOdd p) hs).2 h1

/-- **The existence half of the branching rule.** Let the index set `I` consist of the image of `I'` and of one more
even index `z`, let `ρ` be a representation of `𝔤𝔩(I)` of covariant type `r`, and let `k` be a diagram of the hook of
`I'` such that `r/k` is a horizontal strip. Then `k` is one of the types of every decomposition of the restriction of
`ρ` to `𝔤𝔩(I')`. -/
theorem IsCovariant.mem_of_restrict {r k : YoungDiagram} (hρ : ρ.IsCovariant r) {e : I' → I}
    (he : Function.Injective e) {z : I} (hz : ∀ i, i ≠ z ↔ i ∈ Set.range e) (hpz : p z = .even)
    {T : Finset YoungDiagram} {d : T → ℕ} {X : ∀ k : T, GlRep K (p ∘ e) (Fin (d k))}
    {Φ : (J →₀ K) ≃ₗ[K] ((Σ k, Fin (d k)) →₀ K)} (hX : ∀ k, (X k).IsCovariant k)
    (hΦ : (ρ.restrict he).IsHom (sigma X) Φ) (hk : IsHorizontalStrip k r) (hh : InHook (p ∘ e) k) : k ∈ T := by
  obtain ⟨n, ρ', g, hg, hρ'⟩ := hρ.exists_fin_basis
  have h1 := mult_restrict_ne_zero he hz hpz (isOrder_evenOdd (p ∘ e))
    (pieriOne _ I' (p ∘ e) rfl _ (isOrder_evenOdd (p ∘ e))) _ n ρ' r hρ' rfl k hh hk
  rw [mult_of_equiv g (hg.restrict he).map_op, mult_of_equiv Φ hΦ.map_op] at h1
  exact (mult_sigma_le_one hX (isOrder_evenOdd (p ∘ e)) hh).2 h1

/-- **The existence half of the branching rule for contravariant types.** Let `ρ` have the contravariant type `r`,
and let `k` be a diagram of the hook of `I'` such that `r/k` is a horizontal strip. Then `k` is one of the types of
every decomposition of the restriction of `ρ` into representations of contravariant types. -/
theorem IsContravariant.mem_of_restrict {r k : YoungDiagram} (hρ : ρ.IsContravariant r) {e : I' → I}
    (he : Function.Injective e) {z : I} (hz : ∀ i, i ≠ z ↔ i ∈ Set.range e) (hpz : p z = .even)
    {T : Finset YoungDiagram} {d : T → ℕ} {X : ∀ k : T, GlRep K (p ∘ e) (Fin (d k))}
    {Φ : (J →₀ K) ≃ₗ[K] ((Σ k, Fin (d k)) →₀ K)} (hX : ∀ k, (X k).IsContravariant k)
    (hΦ : (ρ.restrict he).IsHom (sigma X) Φ) (hk : IsHorizontalStrip k r) (hh : InHook (p ∘ e) k) : k ∈ T := by
  -- the twist by the supertranspose exchanges the covariant and the contravariant types
  have h1 : (ρ.twist.restrict he).IsHom (sigma fun k => (X k).twist) Φ :=
    (twist_sigma X).comp (f := (Φ : (J →₀ K) →ₗ[K] _)) hΦ.twist
  exact (isContravariant_iff.mp hρ).mem_of_restrict he hz hpz (fun k => isContravariant_iff.mp (hX k)) h1 hk hh

end Theorems

end GlRep

end W1Infinity.BRST
