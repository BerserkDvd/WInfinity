module

public import VertexAlgebraTools.LeadingTerms.RelativeRanks

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The leading part of a closed vector, for a differential that shifts the modes

Let `V₀ = Voa D₀` be a subalgebra of `V₁ = Voa D₁`, where `D₁` has additional generators `c`, the ghosts. The generators
have ranks, and they are divided into blocks (`LeadingTerms.RelativeLeadingParts`). The file
`LeadingTerms.ClosedVectors` contains a theorem on the leading parts of the vectors `v ∈ V₀` with `dv = 0` for an odd
derivation `d` of `V₁`. There the leading term in the commutator of `d` with a creation operator `x₍ₘ₎` contains ghosts
in the same mode `m`. This file contains the corresponding theorem for operators `d` for which the leading term is a
ghost in another mode. Such an operator does not have to be the zero mode of a vector or a derivation of `V₁`. Only its
commutators with the creation operators matter.

* `LeadingModes`: **the assumptions.** Some of the creation operators `x₍ₘ₎` of `V₀` have a *partner*, which is a
  creation operator `c₍ₘ'₎` of a ghost. Different operators have different partners. Up to terms of lower rank the
  supercommutator of `d` with `x₍ₘ₎` is a multiple of the partner of `x₍ₘ₎`, with a coefficient different from zero, and
  it is zero if `x₍ₘ₎` does not have a partner. The operator `d` supercommutes with the creation operators of the block
  `0`.
* `LeadingModes.mem_blockZero_of_closed`: **let `v ∈ V₀` with `dv = 0`. If the leading part of `v` vanishes after all
  creation operators with a partner are set equal to zero, then the leading part of `v` vanishes.** So a closed vector
  is determined by the terms of its leading part that contain only operators without a partner, up to vectors `x₍ₘ₎u`
  with a generator `x` of the block `0` and `m < 0`.

*Proof.* Let `Λ₀` and `Λ₁` be the leading parts for `V₀` and `V₁`. Let `H` be the linear map that replaces a ghost
`c₍ₘ'₎` by the operator `x₍ₘ₎` whose partner it is, in the terms that contain exactly one ghost, with the inverse of the
coefficient. Let `N` multiply every monomial by the number of its letters with a partner. Then `H(Λ₁(dv)) = N(Λ₀v)` up
to lower rank (`homotopy_near`). For a word this follows by induction on the length: the commutator of `d` with the
first letter is the partner of this letter, if there is one, and `H` maps it back to the letter. Now let `dv = 0`. The
component `s` of the highest rank in `Λ₀v` satisfies `N s = 0`, so it contains only letters without a partner. By
assumption these terms vanish. So `s = 0`, and this contradicts the choice of the highest rank.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.LinearOPE


/-! ### The assumptions -/

variable {K G₀ G₁ G : Type*} [Field K]

variable {D₀ : LinearOPE K G₀} {D₁ : LinearOPE K G} {e : G₀ ⊕ G₁ ≃ G} {kind₀ : G₀ → ℕ} {kind₁ : G → ℕ} {ρ : G → ℕ}
  {d : Module.End K D₁.Voa} {δ : G₀ → ℤ → Option (G₁ × ℤ)} {ε : G₀ → K}

variable (D₀ D₁ e kind₀ kind₁ ρ d δ ε) in
/-- **The assumptions.** The bijection `e` divides the generators of `D₁` into the generators `x` of `D₀` and the ghosts
`c`. The functions `kind₀` and `kind₁` are the numbers of the blocks, `ρ` is a rank, and `d` is an odd operator. Some of
the creation operators `x₍ₘ₎` have a partner, which is a creation operator `c₍ₘ'₎` of a ghost, and different operators
have different partners. This is the function `δ`. Up to lower rank the commutator of `d` with `x₍ₘ₎` is `ε_x c₍ₘ'₎`, or
zero if `x₍ₘ₎` does not have a partner. -/
structure LeadingModes : Prop where
  /-- The generators of `D₀` have the same parities in `D₁`. -/
  par : ∀ x, D₁.par (e (.inl x)) = D₀.par x
  /-- `D₁` satisfies the Jacobi identity. -/
  lie : IsLie D₁
  /-- `ρ` is a rank. -/
  rank : IsRank D₁ ρ
  /-- The blocks of `D₁`. -/
  blocks : Blocks D₁ (commOPE K D₁.par) kind₁ id
  /-- The generators of the block `0` of `D₀` belong to the block `0` of `D₁`. -/
  kind_zero : ∀ x, kind₀ x = 0 → kind₁ (e (.inl x)) = 0
  /-- The other generators of `D₀` do not belong to the block `0` of `D₁`. -/
  kind_ne : ∀ x, kind₀ x ≠ 0 → kind₁ (e (.inl x)) ≠ 0
  /-- The order of the blocks is the same. -/
  kind_le : ∀ x y, kind₀ x ≤ kind₀ y → kind₁ (e (.inl x)) ≤ kind₁ (e (.inl y))
  /-- The ghosts do not belong to the block `0`. -/
  kind_ghost : ∀ c, kind₁ (e (.inr c)) ≠ 0
  /-- The operator annihilates the vacuum. -/
  d_vac : d (Voa.vac D₁) = 0
  /-- The operator supercommutes with the creation operators of the block `0`. -/
  d_zero : ∀ x m v, kind₀ x = 0 → m < 0 →
    d (Voa.op D₁ (e (.inl x)) m v) = sgn K (D₀.par x) • Voa.op D₁ (e (.inl x)) m (d v)
  /-- The leading term in the commutator with the other creation operators. -/
  d_lead : ∀ x m k v, kind₀ x ≠ 0 → m < 0 → v ∈ rankLT D₁ ρ (k + 1) → d (Voa.op D₁ (e (.inl x)) m v) -
    ((δ x m).elim 0 fun c => ε x • Voa.op D₁ (e (.inr c.1)) c.2 v) -
      sgn K (D₀.par x) • Voa.op D₁ (e (.inl x)) m (d v) ∈ rankLT D₁ ρ (ρ (e (.inl x)) + k)
  /-- The partners are creation operators of ghosts of the opposite parity and of the same rank. -/
  partner : ∀ x m c, m < 0 → δ x m = some c →
    c.2 < 0 ∧ D₀.par x = Parity.odd + D₁.par (e (.inr c.1)) ∧ ρ (e (.inr c.1)) = ρ (e (.inl x))
  /-- Different creation operators have different partners. -/
  inj : ∀ x y l m c, l < 0 → m < 0 → δ x l = some c → δ y m = some c → x = y ∧ l = m
  /-- The coefficients of the leading terms are not zero. -/
  ne_zero : ∀ x, ε x ≠ 0

/-! ### The homotopy -/

open Classical in
variable (δ) in
/-- The creation operator with the partner `c₍ₘ₎`, if there is one. -/
private def unpair (c : G₁) (m : ℤ) : Option (G₀ × ℤ) :=
  if h : ∃ z : G₀ × ℤ, z.2 < 0 ∧ δ z.1 z.2 = some (c, m) then some h.choose else none

private theorem of_unpair {c : G₁} {m : ℤ} {z : G₀ × ℤ} (h : unpair δ c m = some z) :
    z.2 < 0 ∧ δ z.1 z.2 = some (c, m) := by
  unfold unpair at h
  split_ifs at h with h1
  obtain rfl := Option.some_injective _ h
  exact h1.choose_spec

variable (D₀ e δ ε) in
/-- The operators for the homotopy, on pairs `(u, w)` of polynomials. The letter `x₍ₘ₎` of `D₀` acts by
`(x₍ₘ₎u, (-1)^{|x|} x₍ₘ₎w)`, and the ghost `c₍ₘ'₎` that is the partner of `x₍ₘ₎` acts by `(0, ε_x⁻¹ x₍ₘ₎u)`. The other
ghosts act by zero. -/
private def htpyOp (a : G) (m : ℤ) : Module.End K ((commOPE K D₀.par).Voa × (commOPE K D₀.par).Voa) :=
  Sum.elim (fun x => (Voa.op _ x m).prodMap (sgn K (D₀.par x) • Voa.op _ x m))
    (fun c => (unpair δ c m).elim 0 fun z =>
      LinearMap.prod 0 ((ε z.1)⁻¹ • Voa.op _ z.1 z.2 ∘ₗ LinearMap.fst K _ _)) (e.symm a)

private theorem htpyOp_inl (x : G₀) (m : ℤ) (z : (commOPE K D₀.par).Voa × (commOPE K D₀.par).Voa) :
    htpyOp D₀ e δ ε (e (.inl x)) m z = (Voa.op _ x m z.1, sgn K (D₀.par x) • Voa.op _ x m z.2) := by
  rw [htpyOp, Equiv.symm_apply_apply]; rfl

private theorem htpyOp_inr (c : G₁) (m : ℤ) (z : (commOPE K D₀.par).Voa × (commOPE K D₀.par).Voa) :
    htpyOp D₀ e δ ε (e (.inr c)) m z =
      (0, (unpair δ c m).elim 0 fun y => (ε y.1)⁻¹ • Voa.op _ y.1 y.2 z.1) := by
  rw [htpyOp, Equiv.symm_apply_apply]
  change (unpair δ c m).elim (0 : Module.End K _) _ z = _
  rcases unpair δ c m with _ | y <;> rfl

namespace LeadingModes

variable (h : LeadingModes D₀ D₁ e kind₀ kind₁ ρ d δ ε)
include h

/-- The operators for the homotopy supercommute. -/
private theorem htpyOp_comm (a b : G) (l m : ℤ) (z : (commOPE K D₀.par).Voa × (commOPE K D₀.par).Voa) :
    htpyOp D₀ e δ ε a l (htpyOp D₀ e δ ε b m z) =
      Parity.koszulSign K (D₁.par a) (D₁.par b) • htpyOp D₀ e δ ε b m (htpyOp D₀ e δ ε a l z) := by
  -- a letter of `D₀` and a ghost
  have h1 : ∀ x c l m, htpyOp D₀ e δ ε (e (.inl x)) l (htpyOp D₀ e δ ε (e (.inr c)) m z) =
      Parity.koszulSign K (D₀.par x) (D₁.par (e (.inr c))) •
        htpyOp D₀ e δ ε (e (.inr c)) m (htpyOp D₀ e δ ε (e (.inl x)) l z) := fun x c l m => by
    rw [htpyOp_inr, htpyOp_inl, htpyOp_inr, htpyOp_inl, map_zero, Prod.smul_mk, smul_zero]
    refine congrArg (Prod.mk 0) ?_
    rcases hy : unpair δ c m with _ | y
    · simp only [Option.elim_none, map_zero, smul_zero]
    · obtain ⟨hm, hc⟩ := of_unpair hy
      have h2 : Parity.koszulSign K (D₀.par x) (D₀.par y.1) =
          sgn K (D₀.par x) * Parity.koszulSign K (D₀.par x) (D₁.par (e (.inr c))) := by
        rw [(h.partner _ _ _ hm hc).2.1, Parity.koszulSign_add_right, Parity.koszulSign_comm K _ Parity.odd]
        rfl
      simp only [Option.elim_some, map_smul]
      rw [comm_op_op, h2]
      simp only [smul_smul]
      congr 1
      linear_combination (ε y.1)⁻¹ * Parity.koszulSign K (D₀.par x) (D₁.par (e (.inr c))) *
        sgn_mul_self (R := K) (D₀.par x)
  obtain ⟨a | a, rfl⟩ := e.surjective a <;> obtain ⟨b | b, rfl⟩ := e.surjective b
  · simp only [htpyOp_inl, map_smul, Prod.smul_mk, h.par]
    rw [comm_op_op a b, comm_op_op a b]
    refine Prod.ext rfl ?_
    simp only [smul_smul]
    congr 1
    ring
  · rw [h1, h.par]
  · rw [h1, h.par, smul_smul, Parity.koszulSign_comm K (D₁.par _), Parity.koszulSign_mul_self, one_smul]
  · simp only [htpyOp_inr, map_zero, smul_zero, Prod.smul_mk]
    congr 1
    rcases unpair δ a l with _ | y <;> rcases unpair δ b m with _ | y' <;> simp

/-- **The homotopy.** There is a linear map from the polynomials in all letters to the pairs of polynomials in the
letters of `D₀`. The first component sets the ghosts equal to zero. The second component replaces one ghost by the
creation operator `x₍ₘ₎` whose partner it is, if there are no further ghosts. -/
private theorem exists_htpy : ∃ H : (commOPE K D₁.par).Voa →ₗ[K] (commOPE K D₀.par).Voa × (commOPE K D₀.par).Voa,
    H (Voa.vac _) = (Voa.vac _, 0) ∧
    (∀ x m s, m < 0 →
      H (Voa.op _ (e (.inl x)) m s) = (Voa.op _ x m (H s).1, sgn K (D₀.par x) • Voa.op _ x m (H s).2)) ∧
    (∀ x m c s, m < 0 → δ x m = some c →
      H (Voa.op _ (e (.inr c.1)) c.2 s) = (0, (ε x)⁻¹ • Voa.op _ x m (H s).1)) ∧
    ∀ k, ∀ s ∈ rankLT (commOPE K D₁.par) ρ k,
      (H s).2 ∈ rankLT (commOPE K D₀.par) (fun x => ρ (e (.inl x))) k := by
  obtain ⟨H, h1, h2⟩ := exists_freeLift (par := D₁.par) (htpyOp D₀ e δ ε)
    (fun a b l m _ _ z => h.htpyOp_comm a b l m z) (Voa.vac _, 0)
  refine ⟨H, h1, fun x m s hm => (h2 _ _ _ hm).trans (htpyOp_inl _ _ _), fun x m c s hm hc => ?_, fun k s hs => ?_⟩
  · have h3 : unpair δ c.1 c.2 = some (x, m) := by
      rcases h4 : unpair δ c.1 c.2 with _ | z
      · unfold unpair at h4
        rw [dite_eq_left (⟨(x, m), hm, hc⟩ : ∃ z : G₀ × ℤ, z.2 < 0 ∧ δ z.1 z.2 = some (c.1, c.2))] at h4
        exact absurd h4 (Option.some_ne_none _)
      · obtain ⟨h5, h6⟩ := of_unpair h4
        obtain ⟨h7, h8⟩ := h.inj _ _ _ _ _ h5 hm h6 hc
        exact congrArg some (Prod.ext h7 h8)
    rw [h2 _ _ _ (h.partner _ _ _ hm hc).1, htpyOp_inr, h3]
    rfl
  · suffices h3 : ∀ l : List (G × ℤ), (∀ x ∈ l, x.2 < 0) →
        (H (Voa.word _ l)).1 ∈ rankLT (commOPE K D₀.par) (fun x => ρ (e (.inl x))) (wordRank ρ l + 1) ∧
        (H (Voa.word _ l)).2 ∈ rankLT (commOPE K D₀.par) (fun x => ρ (e (.inl x))) (wordRank ρ l + 1) by
      refine (Submodule.span_le (p := (rankLT (commOPE K D₀.par) (fun x => ρ (e (.inl x))) k).comap
        (LinearMap.snd K _ _ ∘ₗ H))).mpr ?_ hs
      rintro _ ⟨l, hl, hk, rfl⟩
      exact rankLT_mono hk (h3 l hl).2
    intro l
    induction l with
    | nil =>
      intro _
      rw [Voa.word_nil, h1]
      exact ⟨word_mem_rankLT (l := []) (by simp) (by simp), zero_mem _⟩
    | cons x l ih =>
      intro hl
      obtain ⟨hx, hl'⟩ := List.forall_mem_cons.mp hl
      obtain ⟨h3, h4⟩ := ih hl'
      obtain ⟨a, m⟩ := x
      rw [Voa.word_cons, h2 _ _ _ hx, wordRank_cons, add_assoc]
      obtain ⟨a | a, rfl⟩ := e.surjective a
      · rw [htpyOp_inl]
        exact ⟨creation_mem_rankLT a hx h3, Submodule.smul_mem _ _ (creation_mem_rankLT a hx h4)⟩
      · rw [htpyOp_inr]
        refine ⟨zero_mem _, ?_⟩
        rcases h5 : unpair δ a m with _ | z
        · exact zero_mem _
        · obtain ⟨h6, h7⟩ := of_unpair h5
          refine Submodule.smul_mem _ _ ?_
          change _ ∈ rankLT _ _ (ρ (e (.inr a)) + _)
          rw [(h.partner _ _ _ h6 h7).2.2]
          exact creation_mem_rankLT z.1 h6 h3

/-! ### The homotopy and the differential -/

/-- A block word of `D₀` is a block word of `D₁`. -/
private theorem block_map {l : List (G₀ × ℤ)} (hl : IsBlockWord kind₀ l) :
    IsBlockWord kind₁ (l.map fun x => (e (.inl x.1), x.2)) := by
  refine ⟨fun y hy => ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact ⟨(hl.1 x hx).1, h.kind_ne _ (hl.1 x hx).2⟩
  · rw [List.map_map, List.pairwise_map]
    exact (List.pairwise_map.mp hl.2).imp (h.kind_le _ _)

open Classical in
variable (kind₀ δ) in
omit h in
/-- The number of the letters that belong to the block `0` or have a partner. -/
private def paired (μ : Multiset (G₀ × ℤ)) : ℕ := μ.countP fun x => ¬(kind₀ x.1 ≠ 0 ∧ δ x.1 x.2 = none)

omit h in
/-- An additional letter outside of the block `0`. -/
private theorem paired_cons {y : G₀} (hy : kind₀ y ≠ 0) (m : ℤ) (μ : Multiset (G₀ × ℤ)) :
    paired kind₀ δ ((y, m) ::ₘ μ) = paired kind₀ δ μ + if (δ y m).isSome then 1 else 0 := by
  rw [paired, Multiset.countP_cons, paired]
  refine congrArg _ (if_congr ?_ rfl rfl)
  rcases δ y m with _ | c <;> simp [hy]

section Near

variable [Algebra ℚ K] {ι : VertexAlgHom K D₀.Voa D₁.Voa} (hι : ∀ x, ι (Voa.gen D₀ x) = Voa.gen D₁ (e (.inl x)))
  {Λ₁ : D₁.Voa →ₗ[K] (commOPE K D₁.par).Voa} (h₁ : IsLeading kind₁ id Λ₁)
  {H : (commOPE K D₁.par).Voa →ₗ[K] (commOPE K D₀.par).Voa × (commOPE K D₀.par).Voa}
  (hH0 : H (Voa.vac _) = (Voa.vac _, 0))
  (hH1 : ∀ x m s, m < 0 →
    H (Voa.op _ (e (.inl x)) m s) = (Voa.op _ x m (H s).1, sgn K (D₀.par x) • Voa.op _ x m (H s).2))
  (hH2 : ∀ x m c s, m < 0 → δ x m = some c →
    H (Voa.op _ (e (.inr c.1)) c.2 s) = (0, (ε x)⁻¹ • Voa.op _ x m (H s).1))
  (hH3 : ∀ k, ∀ s ∈ rankLT (commOPE K D₁.par) ρ k,
    (H s).2 ∈ rankLT (commOPE K D₀.par) (fun x => ρ (e (.inl x))) k)
include hι h₁ hH0 hH1 hH2 hH3

/-- **The homotopy and the differential.** Let `v` be a block word. The homotopy maps the leading part of `dv` to the
word `v`, multiplied by the number of its letters with a partner, up to lower rank. -/
private theorem homotopy_near : ∀ l, IsBlockWord kind₀ l →
    d (ι (Voa.word D₀ l)) ∈ rankLT D₁ ρ (wordRank (fun x => ρ (e (.inl x))) l + 1) ∧
    (H (Λ₁ (d (ι (Voa.word D₀ l))))).2 - (paired kind₀ δ l : K) • Voa.word (commOPE K D₀.par) l ∈
      rankLT (commOPE K D₀.par) (fun x => ρ (e (.inl x))) (wordRank (fun x => ρ (e (.inl x))) l) := by
  intro l
  induction l with
  | nil =>
    intro _
    rw [Voa.word_nil, Voa.word_nil, ← Voa.vac_eq, ι.map_vac, Voa.vac_eq, h.d_vac, map_zero, map_zero]
    refine ⟨zero_mem _, ?_⟩
    rw [show paired kind₀ δ (([] : List (G₀ × ℤ)) : Multiset (G₀ × ℤ)) = 0 from rfl, Nat.cast_zero, zero_smul]
    exact (sub_self (0 : (commOPE K D₀.par).Voa)).symm ▸ zero_mem _
  | cons x l ih =>
    intro hl'
    obtain ⟨y, m⟩ := x
    obtain ⟨hm, hy⟩ : m < 0 ∧ kind₀ y ≠ 0 := hl'.1 (y, m) (by simp)
    have hl : IsBlockWord kind₀ l := ⟨fun x hx => hl'.1 x (by simp [hx]), (List.pairwise_cons.mp hl'.2).2⟩
    obtain ⟨ih1, ih2⟩ := ih hl
    set k := wordRank (fun x => ρ (e (.inl x))) l
    -- the rest `u` of the word
    have hu : ι (Voa.word D₀ l) ∈ rankLT D₁ ρ (k + 1) := by
      rw [Voa.hom_word hι]
      refine word_mem_rankLT (fun y hy => ?_) (by rw [wordRank, List.map_map]; exact Nat.lt_succ_self _)
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact (hl.1 x hx).1
    have hu' : (H (Λ₁ (ι (Voa.word D₀ l)))).1 = Voa.word _ l := by
      rw [Voa.hom_word hι, leading_block h₁ (h.block_map hl)]
      have hl0 : ∀ x ∈ l, x.2 < 0 := fun x hx => (hl.1 x hx).1
      clear_value k
      clear ih ih1 ih2 hu hl hl'
      induction l with
      | nil => exact congrArg Prod.fst hH0
      | cons x l ih =>
        obtain ⟨hx, hl1⟩ := List.forall_mem_cons.mp hl0
        rw [List.map_cons, Voa.word_cons, hH1 _ _ _ hx, ih hl1]
        rfl
    have e0 : ι (Voa.word D₀ ((y, m) :: l)) = Voa.op D₁ (e (.inl y)) m (ι (Voa.word D₀ l)) := by
      rw [Voa.word_cons, Voa.hom_op hι]
    rw [e0, wordRank_cons, add_assoc]
    set u := ι (Voa.word D₀ l)
    -- the commutator of `d` with the first letter
    have e1 := h.d_lead y m k u hy hm hu
    set A := d (Voa.op D₁ (e (.inl y)) m u) - ((δ y m).elim 0 fun c => ε y • Voa.op D₁ (e (.inr c.1)) c.2 u) -
      sgn K (D₀.par y) • Voa.op D₁ (e (.inl y)) m (d u) with hA
    have e2 : d (Voa.op D₁ (e (.inl y)) m u) = A + ((δ y m).elim 0 fun c => ε y • Voa.op D₁ (e (.inr c.1)) c.2 u) +
        sgn K (D₀.par y) • Voa.op D₁ (e (.inl y)) m (d u) := by rw [hA]; abel
    refine ⟨?_, ?_⟩
    · rw [e2]
      refine add_mem (add_mem (rankLT_mono (Nat.le_succ _) e1) ?_)
        (Submodule.smul_mem _ _ (creation_mem_rankLT _ hm ih1))
      rcases hc : δ y m with _ | c
      · exact zero_mem _
      · obtain ⟨h2, -, h3⟩ := h.partner _ _ _ hm hc
        rw [← h3]
        exact Submodule.smul_mem _ _ (creation_mem_rankLT _ h2 hu)
    · -- the homotopy of the leading part
      let F : D₁.Voa →ₗ[K] (commOPE K D₀.par).Voa := LinearMap.snd K _ _ ∘ₗ H ∘ₗ Λ₁
      have hF : ∀ {j v}, v ∈ rankLT D₁ ρ j → F v ∈ rankLT (commOPE K D₀.par) (fun x => ρ (e (.inl x))) j :=
        fun hv => hH3 _ _ (leading_mem_rankLT h₁ h.rank hv)
      change F (d (Voa.op D₁ (e (.inl y)) m u)) - (paired kind₀ δ ((y, m) ::ₘ (l : Multiset (G₀ × ℤ))) : K) •
        Voa.op _ y m (Voa.word _ l) ∈ _
      -- the term with the partner
      have f2 : F ((δ y m).elim 0 fun c => ε y • Voa.op D₁ (e (.inr c.1)) c.2 u) -
          ((if (δ y m).isSome then 1 else 0 : ℕ) : K) • Voa.op _ y m (Voa.word _ l) ∈
            rankLT (commOPE K D₀.par) (fun x => ρ (e (.inl x))) (ρ (e (.inl y)) + k) := by
        rcases hc : δ y m with _ | c
        · simp only [Option.elim_none, map_zero, Option.isSome_none, Bool.false_eq_true, ite_false, Nat.cast_zero,
            zero_smul, sub_zero]
          exact zero_mem _
        · obtain ⟨h2, -, h3⟩ := h.partner _ _ _ hm hc
          have h4 := hH3 _ _ (leading_op_mod h₁ h.rank (h.kind_ghost c.1) h2 hu)
          rw [map_sub, hH2 _ _ _ _ hm hc, hu', h3] at h4
          have h5 := Submodule.smul_mem _ (ε y) h4
          simp only [Option.elim_some, map_smul, Option.isSome_some, ite_true, Nat.cast_one, one_smul]
          rw [Prod.snd_sub, smul_sub, smul_smul, mul_inv_cancel₀ (h.ne_zero y), one_smul] at h5
          exact h5
      -- the term with `du`
      have f3 : sgn K (D₀.par y) • F (Voa.op D₁ (e (.inl y)) m (d u)) - Voa.op _ y m (F (d u)) ∈
          rankLT (commOPE K D₀.par) (fun x => ρ (e (.inl x))) (ρ (e (.inl y)) + k) := by
        have h4 := hH3 _ _ (leading_op_mod h₁ h.rank (h.kind_ne y hy) hm ih1)
        rw [map_sub, hH1 _ _ _ hm] at h4
        have h5 := Submodule.smul_mem _ (sgn K (D₀.par y)) h4
        rw [Prod.snd_sub, smul_sub, smul_smul, sgn_mul_self, one_smul] at h5
        exact h5
      have f4 := creation_mem_rankLT y hm ih2
      rw [e2, paired_cons hy, Nat.cast_add]
      convert add_mem (add_mem (add_mem (hF e1) f2) f3) f4 using 1
      simp only [map_add, map_sub, map_smul]
      change _ = _ + _ + _ + (Voa.op _ y m (F (d u)) - _)
      module

end Near

/-! ### Closed vectors -/

variable [Algebra ℚ K] {ι : VertexAlgHom K D₀.Voa D₁.Voa} (hι : ∀ x, ι (Voa.gen D₀ x) = Voa.gen D₁ (e (.inl x)))
  {Λ₀ : D₀.Voa →ₗ[K] (commOPE K D₀.par).Voa} (h₀ : IsLeading kind₀ id Λ₀)
include hι h₀

/-- **The leading part of a closed vector.** Let `P` be the linear map of the polynomials that sets the creation
operators of the block `0` and those with a partner equal to zero, and keeps the other ones. Let `v` be a vector of
`Voa D₀` with `dv = 0`. If `P` annihilates the leading part of `v`, then the leading part of `v` vanishes, that is, `v`
is a combination of vectors `x₍ₘ₎u`, where `x` belongs to the block `0` and `m < 0`. -/
theorem mem_blockZero_of_closed {P : Module.End K (commOPE K D₀.par).Voa} (hP0 : P (Voa.vac _) = Voa.vac _)
    (hP1 : ∀ x m s, m < 0 → kind₀ x ≠ 0 → δ x m = none → P (Voa.op _ x m s) = Voa.op _ x m (P s))
    (hP2 : ∀ x m s, m < 0 → ¬(kind₀ x ≠ 0 ∧ δ x m = none) → P (Voa.op _ x m s) = 0) {v : D₀.Voa}
    (hv : d (ι v) = 0) (hPv : P (Λ₀ v) = 0) : v ∈ blockZero D₀ kind₀ := by
  have : CharZero K := algebraRat.charZero K
  set ρ₀ : G₀ → ℕ := fun x => ρ (e (.inl x))
  obtain ⟨Λ₁, h₁⟩ := exists_leading h.lie (commOPE_isLie D₁.par) h.blocks
  obtain ⟨H, hH0, hH1, hH2, hH3⟩ := h.exists_htpy
  -- `N` multiplies a word by the number of the letters with a partner, and `M` divides it by this number
  obtain ⟨N, hN⟩ := exists_diagonal (par := D₀.par) fun μ : Multiset (G₀ × ℤ) => (paired kind₀ δ μ : K)
  obtain ⟨M, hM⟩ := exists_diagonal (par := D₀.par) fun μ : Multiset (G₀ × ℤ) => (paired kind₀ δ μ : K)⁻¹
  have hext : ∀ {f g : Module.End K (commOPE K D₀.par).Voa}, (∀ l : List (G₀ × ℤ), (∀ x ∈ l, x.2 < 0) →
      f (Voa.word _ l) = g (Voa.word _ l)) → ∀ s, f s = g s := fun {f g} hfg s => by
    have hs : s ∈ Submodule.span K {v | ∃ l : List (G₀ × ℤ), (∀ x ∈ l, x.2 < 0) ∧ v = Voa.word (commOPE K D₀.par) l} :=
      Voa.span_word (commOPE K D₀.par) ▸ Submodule.mem_top
    refine LinearMap.mem_eqLocus.mp ((Submodule.span_le (p := LinearMap.eqLocus f g)).mpr ?_ hs)
    rintro _ ⟨l, hl, rfl⟩
    exact hfg l hl
  -- every polynomial is the sum of `P s` and of `M N s`
  have hMN : ∀ s, s = P s + M (N s) := by
    have h2 : ∀ l : List (G₀ × ℤ), (∀ x ∈ l, x.2 < 0) →
        P (Voa.word _ l) = if paired kind₀ δ l = 0 then Voa.word _ l else 0 := by
      classical
      intro l
      induction l with
      | nil => exact fun _ => hP0
      | cons x l ih =>
        intro hl
        obtain ⟨hx, hl'⟩ := List.forall_mem_cons.mp hl
        have h3 : paired kind₀ δ ((x :: l : List (G₀ × ℤ)) : Multiset (G₀ × ℤ)) =
            paired kind₀ δ (l : Multiset (G₀ × ℤ)) + if ¬(kind₀ x.1 ≠ 0 ∧ δ x.1 x.2 = none) then 1 else 0 := by
          rw [← Multiset.cons_coe, paired, Multiset.countP_cons]; rfl
        rw [Voa.word_cons, h3]
        by_cases h4 : kind₀ x.1 ≠ 0 ∧ δ x.1 x.2 = none
        · rw [hP1 _ _ _ hx h4.1 h4.2, ih hl', ite_eq_right (not_not_intro h4), add_zero]
          split_ifs
          · rfl
          · exact map_zero _
        · rw [hP2 _ _ _ hx h4, ite_eq_left h4, ite_eq_right (Nat.succ_ne_zero _)]
    refine hext (f := LinearMap.id) (g := P + M ∘ₗ N) fun l hl => ?_
    rw [LinearMap.id_apply, LinearMap.add_apply, LinearMap.comp_apply, hN l hl, map_smul, hM l hl, h2 l hl, smul_smul]
    by_cases h3 : paired kind₀ δ (l : Multiset (G₀ × ℤ)) = 0
    · rw [ite_eq_left h3, h3, Nat.cast_zero, zero_mul, zero_smul, add_zero]
    · rw [ite_eq_right h3, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr h3), one_smul, zero_add]
  have hMr : ∀ {k s}, s ∈ rankLT (commOPE K D₀.par) ρ₀ k → M s ∈ rankLT (commOPE K D₀.par) ρ₀ k := fun {k s} hs => by
    refine (Submodule.span_le (p := (rankLT (commOPE K D₀.par) ρ₀ k).comap M)).mpr ?_ hs
    rintro _ ⟨l, hl, hk, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, hM l hl]
    exact Submodule.smul_mem _ _ (word_mem_rankLT hl hk)
  -- the difference `X` of the homotopy, applied to the leading part of `dv`, and of `N(Λ₀v)` lowers the rank
  let X : D₀.Voa →ₗ[K] (commOPE K D₀.par).Voa := LinearMap.snd K _ _ ∘ₗ H ∘ₗ Λ₁ ∘ₗ d ∘ₗ ι.toLinearMap - N ∘ₗ Λ₀
  have hX0 : blockZero D₀ kind₀ ≤ LinearMap.ker X := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, m, u, hx, hm, rfl⟩
    change (H (Λ₁ (d (ι (Voa.op D₀ x m u))))).2 - N (Λ₀ (Voa.op D₀ x m u)) = 0
    rw [Voa.hom_op hι, h.d_zero _ _ _ hx hm, map_smul, leading_op_zero h₁ (h.kind_zero x hx) hm,
      leading_op_zero h₀ hx hm, smul_zero, map_zero, map_zero]
    exact sub_self _
  have hX : ∀ {k v}, Λ₀ v ∈ rankLT (commOPE K D₀.par) ρ₀ (k + 1) → X v ∈ rankLT (commOPE K D₀.par) ρ₀ k := by
    intro k v hv
    refine (sup_le (fun u hu => ?_) (Submodule.span_le.mpr ?_) :
      _ ≤ (rankLT (commOPE K D₀.par) ρ₀ k).comap X) (mem_sup_of_leading_mem h₀ hv)
    · rw [Submodule.mem_comap, LinearMap.mem_ker.mp (hX0 hu)]
      exact zero_mem _
    · rintro _ ⟨l, hl, hr, rfl⟩
      refine rankLT_mono (Nat.lt_succ_iff.mp hr) ?_
      change _ - N (Λ₀ _) ∈ _
      rw [leading_block h₀ hl, hN l fun x hx => (hl.1 x hx).1]
      exact (h.homotopy_near hι h₁ hH0 hH1 hH2 hH3 l hl).2
  -- induction on the rank of the leading part
  have key : ∀ k, Λ₀ v ∈ rankLT (commOPE K D₀.par) ρ₀ k → Λ₀ v = 0 := by
    intro k
    induction k with
    | zero => exact fun h0 => by rwa [rankLT_zero, Submodule.mem_bot] at h0
    | succ k ih =>
      intro hk
      have h2 : (H (Λ₁ (d (ι v)))).2 - N (Λ₀ v) ∈ rankLT (commOPE K D₀.par) ρ₀ k := hX hk
      rw [hv, map_zero, map_zero, Prod.snd_zero, zero_sub, Submodule.neg_mem_iff] at h2
      refine ih ?_
      rw [hMN (Λ₀ v), hPv, zero_add]
      exact hMr h2
  obtain ⟨k, hk⟩ := exists_mem_rankLT (ρ := ρ₀) (Λ₀ v)
  exact h₀.ker ▸ (key k hk : v ∈ LinearMap.ker Λ₀)

end LeadingModes

end VertexAlgebraTools.LinearOPE
