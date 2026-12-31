module

public import W1Infinity.BRST.SpectralFlow.Reduction.FlowRanks

import W1Infinity.BRST.LineOperators.Spaces.HookWeyl
import W1Infinity.BRST.SpectralFlow.Reduction.FlowComplex
import VertexAlgebraTools.WeylModules.ShiftedExactness
import VertexAlgebraTools.WeylModules.PerturbedElimination

/-!
# Exactness for the Drinfeld–Sokolov reduction with a flow

Let `ρ` be a representation of `𝔤𝔩(M+n|L)` with a finite weight basis `m_j`, and let `Q^g` be the BRST operator of the
Drinfeld–Sokolov reduction with a flow `g(0) ≤ ⋯ ≤ g(n-1)` (`flowQ`). It acts on the complex `V^Ψ_ρ ⊗ ghosts(𝔪)`, which
is the Weyl module of the letters `m_j` in `ComplexExt q Ψ ρ`. The hatted currents `Ê_x`, `x ∈ 𝔭`, the ghosts `c^a`,
`a ∈ 𝔪`, and the letters generate the subalgebra `ExtExt q Ψ ρ` with the differential `extFlowQ`. This file contains the
statements that determine the cohomology of the complex. They hold for every level `Ψ` and for all flows with `IsFlow`.

* `exists_weyl_eq_add_flow`: **elimination of the ghosts `b_a` and of the currents `E_a`, `a ∈ 𝔪`.** Let `x` be an
  element of the complex such that `Q^g x` belongs to the image of `ExtExt q Ψ ρ`. Then `x` is the sum of the image of
  an element of the Weyl module of `ExtExt q Ψ ρ` and of a vector `Q^g y`, where `y` belongs to the complex.
* `exists_weyl_apply_eq_flow`: **exactness.** Let `v` be an element of the Weyl module of `ExtExt q Ψ ρ` with a number
  `e ≠ 0` of ghosts and with a rank smaller than `k`. If the differential with a flow annihilates `v`, then `v` is the
  image of an element of the Weyl module with `e - 1` ghosts whose rank is smaller than `k`. The ranks are those of the
  file `FlowRankNumbers`.
* `eq_zero_of_toComplexExt_eq_flow`: an element of the affine algebra of `𝔭` with letters is zero, if its image in the
  complex is `Q^g y` for an element `y` of `V^Ψ_ρ ⊗ ghosts(𝔪)`.
* `mem_closedFlow_iff_extFlowQ`: an element of the Weyl module of `𝔭` is closed for `Q^g` if and only if the
  differential `extFlowQ` annihilates its image in `ExtExt q Ψ ρ`.

*Proof of the elimination.* The BRST operator `Q` without a flow maps `b_a` to `E_a` up to lower rank, and `Q^g - Q`
lowers the rank (`flowQ_sub_mem_rankLT`). So the general theorem on the elimination of generators for perturbed
differentials applies (`EliminationData.Letters.exists_weyl_eq_add_of_lower`).

*Proof of the exactness.* Up to lower rank the differential with a flow maps the creation operator `Ê_x₍ₘ₎` to the ghost
`c₍ₘ₊ₛ₎`, where `c = partner x` and `s = pairShift x ≥ 0`, if `m + s < 0`, and to zero otherwise
(`extFlowQ_creation_inl`). So the creation operators `Ê_x₍ₘ₎` with `m + s < 0` have a partner, and different operators
have different partners. Every creation operator `c₍ₖ₎` of a ghost is a partner: `c^{r,i+1}₍ₖ₎` is the partner of
`Ê_{i,r}₍ₖ₋ₛ₎` for a row `i` of the block, and `c^{i,a}₍ₖ₎` is the partner of `Ê_{a,i+1}₍ₖ₎` for `a ∈ I`. Hence the
general theorem on operators whose leading part pairs the creation operators applies
(`PairedLeading.exists_weyl_apply_eq`).

*Proof that exact vectors without ghosts vanish.* Let `v` be an element of the affine algebra of `𝔭` with letters whose
image in the complex is `Q^g y`. By the elimination of generators `y` is the sum of the image of an element `u` of
`ExtExt q Ψ ρ` and of an exact vector. So the image of `v` in `ExtExt q Ψ ρ` is the image of `u` under the differential.
It contains no ghosts, and the image of `u` is a sum of vectors with at least one ghost. So both are zero.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

variable {K : Type*} [Field K] [Algebra ℚ K] {I J : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  (q : Fin n) (g : Fin n → ℕ) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J)

/-! ### Pairs of creation operators -/

section Pairs

variable {q}

variable (J q) in
/-- **The partner of a creation operator** of the hatted currents, the ghosts and the letters: for `Ê_x₍ₘ₎` it is the
ghost `creationPartner I q g x m`. The ghosts and the letters have no partners. -/
private def flowPartner : ((Neg I q ⊕ Pos I q) ⊕ J) × ℤ → Option (((Neg I q ⊕ Pos I q) ⊕ J) × ℤ)
  | (.inl (.inl x), m) => (creationPartner I q g x m).map fun c => (.inl (.inr c.1), c.2)
  | _ => none

omit [Fintype I] [DecidableEq I] in
/-- The creation operators with a partner. -/
private theorem flowPartner_eq_some_iff {x y : ((Neg I q ⊕ Pos I q) ⊕ J) × ℤ} : flowPartner J q g x = some y ↔
    ∃ z c, x.1 = .inl (.inl z) ∧ partner I q z = some c ∧ x.2 + pairShift I q g z < 0 ∧
      y = (.inl (.inr c), x.2 + pairShift I q g z) := by
  obtain ⟨(z | c) | j, m⟩ := x
  · refine Option.map_eq_some_iff.trans ⟨?_, ?_⟩
    · rintro ⟨⟨c, k⟩, h, rfl⟩
      obtain ⟨h1, rfl, h2⟩ := creationPartner_eq_some_iff.mp h
      exact ⟨z, c, rfl, h1, h2, rfl⟩
    · rintro ⟨z', c, h1, h2, h3, rfl⟩
      obtain rfl := Sum.inl_injective (Sum.inl_injective h1)
      exact ⟨(c, _), creationPartner_eq_some_iff.mpr ⟨h2, rfl, h3⟩, rfl⟩
  · exact ⟨fun h => absurd h (Option.some_ne_none _).symm, fun ⟨_, _, h, _⟩ => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h (Option.some_ne_none _).symm, fun ⟨_, _, h, _⟩ => absurd h (by simp)⟩

variable (p J q K) in
/-- The coefficient of the partner of `Ê_x₍ₘ₎` in the differential is the sign `pairSign x`. -/
private def flowCoeff (x : ((Neg I q ⊕ Pos I q) ⊕ J) × ℤ) : K :=
  Sum.elim (Sum.elim (pairSign p q K) fun _ => 1) (fun _ => 1) x.1

end Pairs

/-! ### The leading part of the differential with a flow -/

variable {g} [Finite J]

/-- **The leading part of the differential with a flow pairs the creation operators**, with the partners `flowPartner`
and the coefficients `flowCoeff`. -/
private theorem flow_pairedLeading (hg : IsFlow p q g) : PairedLeading (extRep q Ψ ρ) (extFlowRank q ρ)
    (Sum.elim (ghostDeg I q) fun _ => 0) (flowPartner J q g) (flowCoeff K J p q) (extFlowQ q g Ψ ρ) where
  pairing := {
    neg := fun x y _ h => by
      obtain ⟨z, c, -, -, h3, rfl⟩ := (flowPartner_eq_some_iff g).mp h
      exact h3
    par := fun x y _ h => by
      obtain ⟨z, c, h1, h2, -, rfl⟩ := (flowPartner_eq_some_iff g).mp h
      rw [h1]
      exact congrArg (· + Parity.odd) (partner_par p h2)
    partner_none := fun x y _ h => by
      obtain ⟨z, c, -, -, -, rfl⟩ := (flowPartner_eq_some_iff g).mp h
      rfl
    inj := fun x x' y _ _ h h' => by
      obtain ⟨z, c, h1, h2, -, rfl⟩ := (flowPartner_eq_some_iff g).mp h
      obtain ⟨z', c', h1', h2', -, e⟩ := (flowPartner_eq_some_iff g).mp h'
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      obtain rfl := Sum.inr_injective (Sum.inl_injective e1)
      obtain rfl := partner_injective h2 h2'
      exact Prod.ext (h1.trans h1'.symm) (add_right_cancel e2) }
  ne_zero := by
    have h : ∀ r : Parity, sgn K r ≠ 0 := fun r => by cases r <;> simp [sgn]
    rintro ⟨(⟨⟨i | a, s⟩, hx⟩ | c) | j, m⟩
    · exact h _
    · exact neg_ne_zero.mpr one_ne_zero
    · exact one_ne_zero
    · exact one_ne_zero
  source _ _ := rfl
  target a m y _ h := by
    obtain ⟨z, c, h1, h2, -, rfl⟩ := (flowPartner_eq_some_iff g).mp h
    obtain rfl := Sum.inl_injective h1
    exact ⟨⟨.inr c, rfl⟩, partner_rank h2, rfl⟩
  paired := by
    rintro ((x | c) | j) m hm h
    · exact absurd rfl h
    · -- every ghost is a partner
      obtain ⟨x, hx⟩ := exists_partner c
      have h1 := pairShift_nonneg hg x
      refine Or.inr ⟨(.inl (.inl x), m - pairShift I q g x), by dsimp only; omega,
        (flowPartner_eq_some_iff g).mpr ⟨x, c, rfl, hx, ?_, ?_⟩⟩
      · dsimp only; omega
      · dsimp only; rw [sub_add_cancel]
    · exact absurd rfl h
  lead a m k v _ _ hv := by
    rcases a with x | c
    · have h1 := extFlowQ_creation_inl q Ψ ρ hg x m hv
      change extFlowQ q g Ψ ρ (Voa.op _ (.inl (.inl x)) m v) -
        (((creationPartner I q g x m).map fun c => ((.inl (.inr c.1), c.2) : ((Neg I q ⊕ Pos I q) ⊕ J) × ℤ)).elim 0
          fun y => pairSign p q K x • Voa.op _ y.1 y.2 v) - _ ∈ _
      rwa [Option.elim_map]
    · have h1 := extFlowQ_op_inr q g Ψ ρ c m hv
      change extFlowQ q g Ψ ρ (Voa.op _ (.inl (.inr c)) m v) - 0 - _ ∈ _
      rwa [sub_zero]
  letter j := by
    have h1 := extFlowQ_op_letter q g Ψ ρ j (-1) (k := 0) (v := Voa.vac _)
      (word_mem_rankLT (l := []) (by simp) Nat.zero_lt_one)
    rwa [extFlowQ_vac q g Ψ ρ hg, map_zero, smul_zero, sub_zero] at h1

/-! ### The theorems -/

variable (g) in
/-- **Closed vectors in terms of the differential on the hatted currents, the ghosts and the letters**: an element `v`
of the Weyl module of `𝔭` is closed for the BRST operator with a flow if and only if the differential with a flow
annihilates the image of `v` in the algebra of the hatted currents, the ghosts and the letters. -/
theorem mem_closedFlow_iff_extFlowQ {v : NegExt q Ψ ρ} : v ∈ closedFlow q g Ψ ρ ↔
    v ∈ weyl (negRep q Ψ ρ) ∧ extFlowQ q g Ψ ρ (negToExtExt q Ψ ρ v) = 0 := by
  refine and_congr_right fun _ => ?_
  change flowQ q g Ψ ρ (toComplexExt q Ψ ρ v) = 0 ↔ _
  rw [toComplexExt_eq, ← extToComplexExt_extFlowQ, map_eq_zero_iff _ (extToComplexExt_injective q Ψ ρ)]

variable (hg : IsFlow p q g)
include hg

/-- **Elimination of the ghosts `b_a` and of the currents `E_a`, `a ∈ 𝔪`.** Let `x` be an element of the complex
`V^Ψ_ρ ⊗ ghosts(𝔪)` such that `Q^g x` belongs to the image of the algebra of the hatted currents, the ghosts `c` and the
letters. Then `x` is the sum of the image of an element of the Weyl module of this algebra and of a vector `Q^g y`,
where `y` is an element of the complex. -/
theorem exists_weyl_eq_add_flow {x : ComplexExt q Ψ ρ} (hx : x ∈ weyl (complexRep q Ψ ρ))
    (h : ∃ w, flowQ q g Ψ ρ x = extToComplexExt q Ψ ρ w) : ∃ u ∈ weyl (extRep q Ψ ρ),
      ∃ y ∈ weyl (complexRep q Ψ ρ), x = extToComplexExt q Ψ ρ u + flowQ q g Ψ ρ y :=
  (hookLetters q Ψ ρ).exists_weyl_eq_add_of_lower (fun _ _ hv => flowQ_sub_mem_rankLT Ψ ρ hg hv)
    (flowQ_flowQ q g Ψ ρ) (fun _ hv => flowQ_mem_weyl q g Ψ ρ hv)
    (fun v => ⟨extFlowQ q g Ψ ρ v, (extToComplexExt_extFlowQ q g Ψ ρ v).symm⟩) hx h

/-- **Closed vectors with a number `e ≠ 0` of ghosts are exact, with ranks.** Let `v` be an element of the Weyl module
of the algebra of the hatted currents, the ghosts `c` and the letters. Let `v` have `e ≠ 0` ghosts and a rank smaller
than `k`. If the differential with a flow annihilates `v`, then `v` is the image of an element of the Weyl module with
`e - 1` ghosts whose rank is smaller than `k`. -/
theorem exists_weyl_apply_eq_flow {e : ℤ} (he : e ≠ 0) (k : ℕ) {v : ExtExt q Ψ ρ} (hv : v ∈ weyl (extRep q Ψ ρ))
    (hk : v ∈ rankLT ((extOPE p q Ψ).extend (extRep q Ψ ρ)) (extFlowRank q ρ) k)
    (hd : v ∈ degSpan ((extOPE p q Ψ).extend (extRep q Ψ ρ)) (Sum.elim (ghostDeg I q) fun _ => 0) e)
    (h0 : extFlowQ q g Ψ ρ v = 0) : ∃ u ∈ weyl (extRep q Ψ ρ),
      u ∈ rankLT ((extOPE p q Ψ).extend (extRep q Ψ ρ)) (extFlowRank q ρ) k ∧
      u ∈ degSpan ((extOPE p q Ψ).extend (extRep q Ψ ρ)) (Sum.elim (ghostDeg I q) fun _ => 0) (e - 1) ∧
      extFlowQ q g Ψ ρ u = v :=
  (flow_pairedLeading q Ψ ρ hg).exists_weyl_apply_eq (extOPE_isLie p q Ψ) (isRank_extFlowRank q Ψ ρ)
    (hookExactnessLetters q Ψ ρ).extend.degree (fun _ hv => extFlowQ_mem_weyl q g Ψ ρ hv) (extFlowQ_extFlowQ q g Ψ ρ)
    (fun _ _ hv => extFlowQ_mem_degSpan q g Ψ ρ hv) he k hv hk hd h0

/-- **Exact vectors without ghosts vanish**: let `v` be an element of the affine algebra of `𝔭` with letters whose image
in the complex with letters is equal to `Q^g y` for an element `y` of `V^Ψ_ρ ⊗ ghosts(𝔪)`. Then `v = 0`. -/
theorem eq_zero_of_toComplexExt_eq_flow {v : NegExt q Ψ ρ} {y : ComplexExt q Ψ ρ}
    (hy : y ∈ weyl (complexRep q Ψ ρ)) (h : toComplexExt q Ψ ρ v = flowQ q g Ψ ρ y) : v = 0 := by
  -- the vector `y` is the sum of the image of an element `u` of the smaller algebra and of an exact vector
  obtain ⟨u, hu, y', -, rfl⟩ := exists_weyl_eq_add_flow q Ψ ρ hg hy ⟨negToExtExt q Ψ ρ v, by rw [← h, toComplexExt_eq]⟩
  have h1 : extFlowQ q g Ψ ρ u = negToExtExt q Ψ ρ v := extToComplexExt_injective q Ψ ρ <| by
    rw [extToComplexExt_extFlowQ, ← toComplexExt_eq, h, map_add, flowQ_flowQ, add_zero]
  -- so one can replace `u` by its component with `-1` ghosts, which is zero
  obtain ⟨u', hu', e⟩ := exists_component (iSupIndep_degSpan (hookExactnessLetters q Ψ ρ).extend.degree)
    (Q := extFlowQ q g Ψ ρ)
    (S := fun e : ℤ => weyl (extRep q Ψ ρ) ⊓
      degSpan ((extOPE p q Ψ).extend (extRep q Ψ ρ)) (Sum.elim (ghostDeg I q) fun _ => 0) (e - 1))
    (fun e x hx => by
      have h2 := extFlowQ_mem_degSpan q g Ψ ρ hx.2
      rwa [sub_add_cancel] at h2)
    (weyl_le_iSup_degSpan' _ _ 1 hu) (i := 0) (h1 ▸ negToExtExt_mem_degSpan q Ψ ρ v)
  have h2 : u' = 0 := by
    have h3 : u' ∈ degSpan ((extOPE p q Ψ).extend (extRep q Ψ ρ)) (Sum.elim (ghostDeg I q) fun _ => 0) (0 - 1) := hu'.2
    rwa [degSpan_eq_bot (by rintro ((x | c) | j); exacts [le_rfl, zero_le_one, le_rfl]) (by norm_num),
      Submodule.mem_bot] at h3
  refine negToExtExt_injective q Ψ ρ ?_
  rw [← h1, ← e, h2, map_zero, map_zero]

end W1Infinity.BRST.Hook
