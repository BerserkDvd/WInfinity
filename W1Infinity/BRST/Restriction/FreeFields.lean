module

public import W1Infinity.BRST.MatterFields

/-!
# The free fields for the restriction to two blocks

Let the set of indices be the union of two blocks `I₁` and `I₂`. The restriction homomorphism uses the following fields,
with `b, c ∈ I₁` and `i, j ∈ I₂`:

* the currents `A¹_bc` of the level `Ψ` and the pairs `y¹_b`, `x¹_b` for the first block,
* the currents `A²_ij` of the level `Ψ` and the pairs `y²_i`, `x²_i` for the second block,
* free pairs `a_ib`, `s_bi` of the parity `|i| + |b|` with `a_ib(z)s_cj(w) ~ δ_ij δ_bc/(z-w)`; `a` has the weight one
  and `s` the weight zero.

In the calculus for operator products the indices of the first block have the sort one and those of the second block the
sort two. The variables of the polynomials are `Ψ`, `d₁`, `d₂`, where `d₁` and `d₂` are the superdimensions of the
blocks.

* `blockSig` is the signature of the fields of the two blocks, and `freeSig` contains also the free pairs.
* `blockReal`, `freeReal`: every family of vectors with the operator products `blockOPE p₁ p₂ Ψ` or `freeOPE p₁ p₂ Ψ` is
  a realization of these signatures.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Restriction

open VertexAlgebraTools VertexSuperAlgebra LinearOPE IndexCalculus W1Infinity.Calc IndexCalculus.Poly MatterFields

/-! ### The signatures -/

/-- The signature of the fields of the two blocks. The types are `3 = A¹_bc`, `4 = A²_ij`, `5 = y¹_b`, `6 = x¹_b`,
`7 = y²_i`, `8 = x²_i`. The other types are not used; they have indices of the sort `3`, which does not exist. -/
def blockSig : Sig where
  ls t := [3, 3, 3, 1, 2, 1, 0, 2, 0].getD t 3
  rs t := [3, 3, 3, 1, 2, 0, 1, 0, 2].getD t 3
  od _ := false
  hw t := if t ≤ 4 then 2 else 1
  ope0 t u :=
    if t = 3 ∧ u = 3 then glPole (fun _ _ => 3) 1 1 1 1 else if t = 4 ∧ u = 4 then glPole (fun _ _ => 4) 2 2 2 2
    else if t = 6 ∧ u = 5 then xyPole 0 1 else if t = 5 ∧ u = 6 then yxPole 0 1
    else if t = 8 ∧ u = 7 then xyPole 0 2 else if t = 7 ∧ u = 8 then yxPole 0 2 else []
  ope1 t u :=
    if t = 3 ∧ u = 3 then glForm (pΨ - pd) 1 1 1 1 else if t = 4 ∧ u = 4 then glForm (pΨ - pd') 2 2 2 2 else []
  dv s := if s = 1 then pd else if s = 2 then pd' else []

/-- The signature of the free fields: the fields of the two blocks and the pairs `a_ib` (type 1), `s_bi` (type 2). -/
def freeSig : Sig where
  ls t := if t = 1 then 2 else if t = 2 then 1 else blockSig.ls t
  rs t := if t = 1 then 1 else if t = 2 then 2 else blockSig.rs t
  od _ := false
  hw t := if t = 2 then 0 else blockSig.hw t
  ope0 t u := if t = 1 ∧ u = 2 then xyPole 2 1 else if t = 2 ∧ u = 1 then yxPole 2 1 else blockSig.ope0 t u
  ope1 := blockSig.ope1
  dv := blockSig.dv

/-- The operator products in `blockSig` respect the sorts of the labels and the conformal weights. -/
theorem blockSig_wf : blockSig.WF :=
  Sig.WF.of_types [3, 4, 5, 6, 7, 8]
    (fun t u h => by constructor <;> simp only [blockSig] <;> split_ifs <;> simp_all) rfl

/-- The operator products in `freeSig` respect the sorts of the labels and the conformal weights. -/
theorem freeSig_wf : freeSig.WF :=
  Sig.WF.of_types [1, 2, 3, 4, 5, 6, 7, 8]
    (fun t u h => by constructor <;> simp only [freeSig, blockSig] <;> split_ifs <;> simp_all) rfl

/-! ### The names of the fields -/

section Names

variable {I₁ I₂ : Type*}

/-- The sort of an index: one for the first block, two for the second. -/
def blockSort : I₁ ⊕ I₂ → ℕ := Sum.elim (fun _ => 1) fun _ => 2

/-- The indices of the sort one are the indices of the first block. -/
theorem goodIx_one {a : Ix (I₁ ⊕ I₂)} (h : GoodIx blockSort 1 a) : ∃ b, a = .idx (.inl b) := by
  obtain ⟨x | x, rfl, hx⟩ := h
  · exact ⟨x, rfl⟩
  · exact absurd (show (2 : ℕ) = 1 from hx) (by decide)

/-- The indices of the sort two are the indices of the second block. -/
theorem goodIx_two {a : Ix (I₁ ⊕ I₂)} (h : GoodIx blockSort 2 a) : ∃ i, a = .idx (.inr i) := by
  obtain ⟨x | x, rfl, hx⟩ := h
  · exact absurd (show (1 : ℕ) = 2 from hx) (by decide)
  · exact ⟨x, rfl⟩

/-- There are no indices of the sort three. -/
theorem not_goodIx_three {a : Ix (I₁ ⊕ I₂)} (h : GoodIx blockSort 3 a) : False := by
  obtain ⟨x | x, -, hx⟩ := h
  · exact absurd (show (1 : ℕ) = 3 from hx) (by decide)
  · exact absurd (show (2 : ℕ) = 3 from hx) (by decide)

/-- The set of the currents and pairs of the two blocks. -/
abbrev BlockGen (I₁ I₂ : Type*) := ((I₁ × I₁) ⊕ (I₁ ⊕ I₁)) ⊕ ((I₂ × I₂) ⊕ (I₂ ⊕ I₂))

/-- The set of the free fields: the pairs `a_ib`, `s_bi`, and the currents and pairs of the two blocks. -/
abbrev FreeGen (I₁ I₂ : Type*) := ((I₂ × I₁) ⊕ (I₂ × I₁)) ⊕ BlockGen I₁ I₂

/-- The names of the currents and pairs of the two blocks. -/
def blockLab : BlockGen I₁ I₂ → Name (I₁ ⊕ I₂) := Sum.elim (matterLab 3 5 6 .inl) (matterLab 4 7 8 .inr)

/-- The names of the free fields. -/
def freeLab : FreeGen I₁ I₂ → Name (I₁ ⊕ I₂) :=
  Sum.elim (Sum.elim (fun x => (1, .idx (.inr x.1), .idx (.inl x.2))) fun x => (2, .idx (.inl x.2), .idx (.inr x.1)))
    blockLab

/-- The field of the two blocks with a given name. -/
def blockField {C : Type*} [Zero C] (τ : BlockGen I₁ I₂ → C) : ℕ → Ix (I₁ ⊕ I₂) → Ix (I₁ ⊕ I₂) → C
  | 3, .idx (.inl b), .idx (.inl c) => τ (.inl (.inl (b, c)))
  | 4, .idx (.inr i), .idx (.inr j) => τ (.inr (.inl (i, j)))
  | 5, .idx (.inl b), _ => τ (.inl (.inr (.inr b)))
  | 6, _, .idx (.inl b) => τ (.inl (.inr (.inl b)))
  | 7, .idx (.inr i), _ => τ (.inr (.inr (.inr i)))
  | 8, _, .idx (.inr i) => τ (.inr (.inr (.inl i)))
  | _, _, _ => 0

/-- The free field with a given name. -/
def freeField {B : Type*} [Zero B] (φ : FreeGen I₁ I₂ → B) : ℕ → Ix (I₁ ⊕ I₂) → Ix (I₁ ⊕ I₂) → B
  | 1, .idx (.inr i), .idx (.inl b) => φ (.inl (.inl (i, b)))
  | 2, .idx (.inl b), .idx (.inr i) => φ (.inl (.inr (i, b)))
  | t, a, b => blockField (fun x => φ (.inr x)) t a b

/-- Every admissible name in `blockSig` is the name of a field. -/
theorem exists_blockLab {t : ℕ} {a b : Ix (I₁ ⊕ I₂)} (ha : GoodIx blockSort (blockSig.ls t) a)
    (hb : GoodIx blockSort (blockSig.rs t) b) : ∃ x, blockLab x = (t, a, b) := by
  match t with
  | 3 =>
    obtain ⟨x, rfl⟩ := goodIx_one ha; obtain ⟨y, rfl⟩ := goodIx_one hb
    exact ⟨.inl (.inl (x, y)), rfl⟩
  | 4 =>
    obtain ⟨x, rfl⟩ := goodIx_two ha; obtain ⟨y, rfl⟩ := goodIx_two hb
    exact ⟨.inr (.inl (x, y)), rfl⟩
  | 5 =>
    obtain ⟨x, rfl⟩ := goodIx_one ha; obtain rfl : b = .none := hb
    exact ⟨.inl (.inr (.inr x)), rfl⟩
  | 6 =>
    obtain rfl : a = .none := ha; obtain ⟨x, rfl⟩ := goodIx_one hb
    exact ⟨.inl (.inr (.inl x)), rfl⟩
  | 7 =>
    obtain ⟨x, rfl⟩ := goodIx_two ha; obtain rfl : b = .none := hb
    exact ⟨.inr (.inr (.inr x)), rfl⟩
  | 8 =>
    obtain rfl : a = .none := ha; obtain ⟨x, rfl⟩ := goodIx_two hb
    exact ⟨.inr (.inr (.inl x)), rfl⟩
  | 0 | 1 | 2 | n + 9 => exact (not_goodIx_three ha).elim

/-- Every admissible name in `freeSig` is the name of a free field. -/
theorem exists_freeLab {t : ℕ} {a b : Ix (I₁ ⊕ I₂)} (ha : GoodIx blockSort (freeSig.ls t) a)
    (hb : GoodIx blockSort (freeSig.rs t) b) : ∃ x, freeLab x = (t, a, b) := by
  match t with
  | 1 =>
    obtain ⟨x, rfl⟩ := goodIx_two ha; obtain ⟨y, rfl⟩ := goodIx_one hb
    exact ⟨.inl (.inl (x, y)), rfl⟩
  | 2 =>
    obtain ⟨x, rfl⟩ := goodIx_one ha; obtain ⟨y, rfl⟩ := goodIx_two hb
    exact ⟨.inl (.inr (y, x)), rfl⟩
  | 0 => exact (not_goodIx_three ha).elim
  | n + 3 =>
    have h : ∀ k, (if n + 3 = 1 then 2 else if n + 3 = 2 then 1 else k) = k := fun k =>
      (ite_eq_right (by omega)).trans (ite_eq_right (by omega))
    have h' : ∀ k, (if n + 3 = 1 then 1 else if n + 3 = 2 then 2 else k) = k := fun k =>
      (ite_eq_right (by omega)).trans (ite_eq_right (by omega))
    rw [show freeSig.ls (n + 3) = blockSig.ls (n + 3) from h _] at ha
    rw [show freeSig.rs (n + 3) = blockSig.rs (n + 3) from h' _] at hb
    obtain ⟨x, hx⟩ := exists_blockLab ha hb
    exact ⟨.inr x, hx⟩

end Names

/-! ### The operator products -/

section Products

variable {K : Type*} [CommRing K] {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] [DecidableEq I₁] [DecidableEq I₂]
  (p₁ : I₁ → Parity) (p₂ : I₂ → Parity) (Ψ : K)

/-- The parity of the pair `(i, b)`. -/
def pairPar (x : I₂ × I₁) : Parity := p₂ x.1 + p₁ x.2

/-- The operator products of the currents and pairs of the two blocks. The blocks commute with each other. -/
abbrev blockOPE : LinearOPE K (BlockGen I₁ I₂) := (matterOPE p₁ Ψ).sum (matterOPE p₂ Ψ)

/-- **The operator products of the free fields.** -/
abbrev freeOPE : LinearOPE K (FreeGen I₁ I₂) := (pairOPE K (pairPar p₁ p₂)).sum (blockOPE p₁ p₂ Ψ)

/-- The values of the variables `Ψ`, `d₁`, `d₂`. -/
abbrev blockVal : ℕ → K := vals Ψ (sdim K p₁) (sdim K p₂)

omit [Fintype I₁] [Fintype I₂] [DecidableEq I₁] [DecidableEq I₂] in
/-- The truth values `pab` describe the parities of the indices of the two blocks. -/
theorem elim_eq_toPar (a : I₁ ⊕ I₂) : Sum.elim p₁ p₂ a = toPar (pab (Sum.elim p₁ p₂) a) := (toPar_pab _ a).symm

omit [DecidableEq I₁] [DecidableEq I₂] in
/-- The variables `d₁` and `d₂` are the superdimensions of the blocks. -/
theorem block_dims (s : ℕ) : ev (blockVal p₁ p₂ Ψ) (blockSig.dv s) =
    ∑ i with blockSort i = s, if pab (Sum.elim p₁ p₂) i then (-1 : K) else 1 := by
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  by_cases h1 : s = 1
  · subst h1
    simp [blockSig, ev_pd, sdim_pab, blockSort]
    rfl
  by_cases h2 : s = 2
  · subst h2
    simp [blockSig, ev_pd', sdim_pab, blockSort]
    rfl
  · simp [blockSig, h1, h2, blockSort, Ne.symm h1, Ne.symm h2]

private theorem models_block : Models blockSig (blockOPE p₁ p₂ Ψ) blockSort (pab (Sum.elim p₁ p₂))
    (blockVal p₁ p₂ Ψ) blockLab :=
  (models_matter (p := p₁) (κ := pΨ - pd) Sum.inl_injective (fun a => elim_eq_toPar p₁ p₂ (.inl a)) one_ne_zero
    (by rw [ev_hSub, ev_pΨ, ev_pd]) rfl rfl rfl (by simp [blockSig]) rfl (by simp [blockSig]) ⟨rfl, rfl, rfl⟩).sum
    (models_matter (p := p₂) (κ := pΨ - pd') Sum.inr_injective (fun a => elim_eq_toPar p₁ p₂ (.inr a)) two_ne_zero
      (by rw [ev_hSub, ev_pΨ, ev_pd']) rfl rfl rfl (by simp [blockSig]) rfl (by simp [blockSig]) ⟨rfl, rfl, rfl⟩)
    (by rintro (x | x | x) (y | y | y) <;> exact ⟨rfl, rfl, rfl, rfl⟩)

private theorem models_free : Models freeSig (freeOPE p₁ p₂ Ψ) blockSort (pab (Sum.elim p₁ p₂)) (blockVal p₁ p₂ Ψ)
    freeLab := by
  have h := models_block p₁ p₂ Ψ
  -- the entries of `freeSig` for two fields of the blocks are the ones of `blockSig`
  have key : ∀ x y : BlockGen I₁ I₂, freeSig.ope0 (blockLab x).1 (blockLab y).1 =
      blockSig.ope0 (blockLab x).1 (blockLab y).1 := by
    rintro ((x | x | x) | (x | x | x)) ((y | y | y) | (y | y | y)) <;> rfl
  refine (models_pair (l := fun x => .idx (.inr x.1)) (r := fun x => .idx (.inl x.2)) (fun x y h h' =>
    Prod.ext (Sum.inr_injective (Ix.idx.inj h)) (Sum.inl_injective (Ix.idx.inj h'))) (fun x => ?_) (s₁ := fun _ => 2)
    (s₂ := fun _ => 1) (fun _ h => absurd h two_ne_zero) (fun _ h => absurd h one_ne_zero) (tx := fun _ => 1)
    (ty := fun _ => 2) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩)
    (fun _ _ => by simp [freeSig, blockSig]) fun _ => ⟨rfl, rfl⟩).sum (S := freeSig)
    ⟨h.par, fun x y => key x y ▸ h.lin x y, fun x y => key x y ▸ h.simple x y, h.lin_one, h.double⟩ ?_
  · rw [toPar_xor]
    exact congrArg₂ _ (elim_eq_toPar p₁ p₂ (.inr x.1)) (elim_eq_toPar p₁ p₂ (.inl x.2))
  · rintro (x | x) ((y | y | y) | (y | y | y)) <;> exact ⟨rfl, rfl, rfl, rfl⟩

end Products

/-! ### The realizations -/

section Real

variable {K : Type*} [CommRing K] [Algebra ℚ K] {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] [DecidableEq I₁]
  [DecidableEq I₂] {B : Type*} [AddCommGroup B] [Module K B] [VertexSuperAlgebra K B] {p₁ : I₁ → Parity}
  {p₂ : I₂ → Parity} {Ψ : K}

/-- **The realization of `blockSig`** by the currents and pairs of the two blocks. -/
def blockReal {τ : BlockGen I₁ I₂ → B} (h : HasOPE (blockOPE p₁ p₂ Ψ) τ) : Realization blockSig K B (I₁ ⊕ I₂) :=
  Realization.ofHasOPE (by exact models_block p₁ p₂ Ψ) (blockField τ)
    (by rintro ((_ | _ | _) | (_ | _ | _)) <;> rfl) (fun _ _ _ => exists_blockLab) (block_dims p₁ p₂ Ψ) h

/-- **The realization of `freeSig`** by a family of vectors with the operator products of the free fields. -/
def freeReal {φ : FreeGen I₁ I₂ → B} (h : HasOPE (freeOPE p₁ p₂ Ψ) φ) : Realization freeSig K B (I₁ ⊕ I₂) :=
  Realization.ofHasOPE (by exact models_free p₁ p₂ Ψ) (freeField φ)
    (by rintro ((_ | _) | (_ | _ | _) | (_ | _ | _)) <;> rfl) (fun _ _ _ => exists_freeLab) (block_dims p₁ p₂ Ψ) h

end Real

end W1Infinity.BRST.Restriction
