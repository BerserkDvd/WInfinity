module

public import VertexAlgebraTools.Representations.ZeroWeightPart
public import W1Infinity.BRST.LineOperators.Spaces.HookDifferential
public import VertexAlgebraTools.BRST.OddChargeElimination
public import W1Infinity.BRST.LineOperators.OddElement.OddGenerators

import Mathlib.Tactic.Module

/-!
# The odd derivation that removes pairs of an even and an odd index

Let `WithPairs I T` be the index set `I` with additional pairs of an even index `i_t` and an odd index `o_t`, `t ∈ T`,
where `T` has `k` elements. The matrix units `E_{i_t o_t}` are odd, and the element `x = ∑_t E_{i_t o_t}` of
`𝔤𝔩(M+k|L+k)` satisfies `x² = 0`.

* `oddCurr T p q Ψ`: the current `∑_t Ê_{i_t o_t}` in the affine algebra of `𝔭`.
* `oddCurr_neg`, `oddCurr_extE`, `oddCurr_extC`: the zero mode `D` of this current on the hatted currents and on the
  ghosts. Let `up` be the shift `o_t ↦ i_t` of the rows, and `down` its inverse. Then

      D Ê_rs = Ê_{up r, s} - (-1)^{|r|+|s|} Ê_{r, down s},     D c^{rs} = -(-1)^{|s|} c^{down r, s} - c^{r, up s}.

  A term is zero if the shifted row does not exist.
* `hookZeroPart ρ`: the *zero part* of a representation `ρ` of `𝔤𝔩(M+k+n|L+k)`. It is the representation of `𝔤𝔩(M+n|L)`
  on the span of the basis vectors whose weights are zero for all additional indices.
* `negAlgebra_isReduction`, `extAlgebra_isReduction`: **the cohomology of `D`** on the affine algebra of `𝔭`, and on the
  algebra of the hatted currents and the ghosts `c`, is the algebra of the same kind for the index set `I`.
* `negExt_isReduction`, `extExt_isReduction`: the same for the algebras with the letters of `ρ`. The cohomology is the
  algebra for the index set `I` with the letters of the zero part of `ρ`. Here all weights of `ρ` have to be `≤ 0`.

The statements hold for every level `Ψ`.

*Proof.* On the generators `D` is given by a linear map. The homotopies `negPosHomotopy` for the hatted currents and the
ghosts and `GlRep.pairHomotopy` for the letters show that all generators with an additional row and all letters outside
of the zero part can be eliminated (`AddHomotopy.isZeroModeCohomology`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools VertexSuperAlgebra LinearOPE
open GeneralLinear (gl)

variable {K : Type*} [Field K] [Algebra ℚ K] {I T : Type*} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]
  {n : ℕ} (p : I → Parity) (q : Fin n) (Ψ : K)

/-! ### The current -/

variable (T) in
/-- **The odd current** `∑_t Ê_{i_t o_t}` in the affine algebra of `𝔭` for the index set with additional pairs. -/
def oddCurr : NegAlgebra (pairsParity (T := T) p) q Ψ :=
  ∑ t : T, innerCurr (pairsParity p) q Ψ (.inr (.inl t), .inr (.inr t))

/-- The current is odd. -/
theorem oddCurr_par : proj (𝕜 := K) Parity.odd (oddCurr T p q Ψ) = oddCurr T p q Ψ := by
  rw [oddCurr, map_sum]
  exact Finset.sum_congr rfl fun t _ => neg_homog (pairsParity p) q Ψ (evenRow t) (oddRow t)

omit [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T] in
/-- The matrix units `E_{i_t o_t}` have the degree zero. -/
private theorem deg_evenRow_oddRow (t : T) : deg q ((evenRow t : Row n (WithPairs I T)), oddRow t) = 0 := sub_self _

/-- **The odd derivation on the hatted currents**: `D Ê_rs = Ê_{up r, s} - (-1)^{|r|+|s|} Ê_{r, down s}`. -/
theorem oddCurr_neg (r s : Row n (WithPairs I T)) :
    prod (𝕜 := K) 0 (oddCurr T p q Ψ) (neg (pairsParity p) q Ψ r s) =
      (rowShift.up r).elim 0 (fun r' => neg (pairsParity p) q Ψ r' s) -
        Parity.koszulSign K .odd (rowParity (pairsParity p) r + rowParity (pairsParity p) s) •
          (rowShift.down s).elim 0 fun s' => neg (pairsParity p) q Ψ r s' := by
  by_cases h : deg q (r, s) ≤ 0
  · rw [oddCurr, map_sum, LinearMap.sum_apply]
    refine (Finset.sum_congr rfl fun t _ => neg_zero (pairsParity p) q Ψ (x := (evenRow t, oddRow t)) (y := (r, s))
      (deg_evenRow_oddRow q t).le h).trans ?_
    dsimp only
    rw [Finset.sum_sub_distrib, sum_ite_up fun r' => neg (pairsParity p) q Ψ r' s,
      ← sum_ite_down fun s' => neg (pairsParity p) q Ψ r s', Finset.smul_sum]
    rfl
  · rw [neg, dite_eq_right h, map_zero]
    have h1 : (rowShift.up r).elim 0 (fun r' => neg (K := K) (pairsParity p) q Ψ r' s) = 0 := by
      rcases hr : rowShift.up r with _ | r'
      · rfl
      · refine dite_eq_right fun h1 => h ?_
        unfold deg at h1 ⊢
        rwa [col_up q hr] at h1
    have h2 : (rowShift.down s).elim 0 (fun s' => neg (K := K) (pairsParity p) q Ψ r s') = 0 := by
      rcases hs : rowShift.down s with _ | s'
      · rfl
      · refine dite_eq_right fun h1 => h ?_
        unfold deg at h1 ⊢
        rwa [col_down q hs] at h1
    rw [h1, h2, smul_zero, sub_zero]

/-- The zero mode of the odd current annihilates the odd current. -/
theorem oddCurr_oddCurr : prod (𝕜 := K) 0 (oddCurr T p q Ψ) (oddCurr T p q Ψ) = 0 := by
  conv_lhs => rw [show oddCurr T p q Ψ = ∑ t : T, neg (pairsParity p) q Ψ (evenRow t) (oddRow t) from rfl]
  rw [map_sum]
  refine Finset.sum_eq_zero fun t _ => ?_
  have h := oddCurr_neg p q Ψ (evenRow t) (oddRow t : Row n (WithPairs I T))
  rw [show rowShift.up (evenRow t : Row n (WithPairs I T)) = none from rfl,
    show rowShift.down (oddRow t : Row n (WithPairs I T)) = none from rfl, Option.elim_none, Option.elim_none,
    smul_zero, sub_zero] at h
  exact h

/-! ### The ghosts -/

/-- The odd derivation on the hatted currents in the algebra with ghosts. -/
theorem oddCurr_extE (r s : Row n (WithPairs I T)) :
    prod (𝕜 := K) 0 (negToExt _ q Ψ (oddCurr T p q Ψ)) (extE (pairsParity p) q Ψ r s) =
      (rowShift.up r).elim 0 (fun r' => extE (pairsParity p) q Ψ r' s) -
        Parity.koszulSign K .odd (rowParity (pairsParity p) r + rowParity (pairsParity p) s) •
          (rowShift.down s).elim 0 fun s' => extE (pairsParity p) q Ψ r s' := by
  rw [← negToExt_neg, ← VertexAlgHom.map_prod, oddCurr_neg, map_sub, map_smul]
  congr 1
  · cases rowShift.up r <;> simp [negToExt_neg]
  · cases rowShift.down s <;> simp [negToExt_neg]

/-- The zero mode of a hatted current `Ê_jk` with `col j = col k` on a ghost: `Ê_jk₍₀₎c^{ru}` is, up to signs, the
difference of `δ_ku c^{rj}` and `δ_jr c^{ku}`. -/
private theorem extE_zero_extC {I : Type*} [Fintype I] [DecidableEq I] (p : I → Parity) {j k : Row n I}
    (h : deg q (j, k) = 0) (r u : Row n I) : prod (𝕜 := K) 0 (extE p q Ψ j k) (extC p q Ψ r u) =
      (if k = u then Parity.koszulSign K (rowParity p j + rowParity p k) (rowParity p j + rowParity p u) •
        extC p q Ψ r j else 0) -
      if j = r then Parity.koszulSign K (rowParity p j + rowParity p k) (rowParity p r + rowParity p u) •
        extC p q Ψ k u else 0 := by
  by_cases h1 : 0 < deg q (r, u)
  · rw [extE, dite_eq_left h.le, extC, dite_eq_left h1, (gen_hasOPE (extOPE p q Ψ)).zero,
      show (extOPE p q Ψ).simple _ _ = 0 from rfl, zero_smul, add_zero]
    have h2 : Finsupp.linearCombination K (Voa.gen (extOPE p q Ψ))
        ((extOPE p q Ψ).lin (.inl ⟨(j, k), h.le⟩) (.inr ⟨(r, u), h1⟩)) = ∑ i : Pos I q,
          (-(glSign K (rowParity p) (j, k) (r, u) * (gl K (rowParity (n := n) p)).f (j, k) i.1 (r, u))) •
            extC p q Ψ i.1.1 i.1.2 := by
      rw [linComb_univ, Fintype.sum_sum_type]
      refine Eq.trans (congrArg₂ _ (Finset.sum_eq_zero fun x _ => zero_smul K _) rfl) ?_
      rw [zero_add]
      exact Finset.sum_congr rfl fun i _ => congrArg _ (extC_eq p q Ψ i).symm
    rw [h2, sum_pos q (fun i => (-(glSign K (rowParity p) (j, k) (r, u) *
      (gl K (rowParity (n := n) p)).f (j, k) i (r, u))) • extC p q Ψ i.1 i.2) fun x hx => by
        rw [extC, dite_eq_right hx, smul_zero]]
    -- only two matrix units contribute
    have h3 : ∀ i : Row n I × Row n I, (-(glSign K (rowParity p) (j, k) (r, u) *
        (gl K (rowParity (n := n) p)).f (j, k) i (r, u))) • extC p q Ψ i.1 i.2 =
          (if i = (r, j) then (if k = u then Parity.koszulSign K (rowParity p j + rowParity p k)
            (rowParity p j + rowParity p u) • extC p q Ψ r j else 0) else 0) -
          if i = (k, u) then (if j = r then Parity.koszulSign K (rowParity p j + rowParity p k)
            (rowParity p r + rowParity p u) • extC p q Ψ k u else 0) else 0 := by
      rintro ⟨a, b⟩
      change (-(glSign K (rowParity p) (j, k) (r, u) * (GeneralLinear.matrixUnitMul K (j, k) (a, b) (r, u) -
        glSign K (rowParity p) (j, k) (a, b) * GeneralLinear.matrixUnitMul K (a, b) (j, k) (r, u)))) • _ = _
      unfold GeneralLinear.matrixUnitMul glSign
      dsimp only
      have e1 : ((a, b) = (r, j)) = (b = j ∧ a = r) := by rw [Prod.mk.injEq, and_comm]
      have e2 : ((a, b) = (k, u)) = (k = a ∧ b = u) := by rw [Prod.mk.injEq, eq_comm (a := a)]
      simp only [e1, e2]
      by_cases c1 : k = a ∧ b = u <;> by_cases c2 : b = j ∧ a = r
      · obtain ⟨rfl, rfl⟩ := c1
        obtain ⟨rfl, rfl⟩ := c2
        unfold deg at h h1
        dsimp only at h h1
        omega
      · obtain ⟨rfl, rfl⟩ := c1
        have c3 : ¬(b = j ∧ k = r ∧ k = b) := fun h => c2 ⟨h.1, h.2.1⟩
        simp only [true_and, and_true, ite_true, ite_eq_right c2, ite_eq_right c3, mul_zero, sub_zero, zero_sub]
        by_cases c4 : j = r
        · rw [ite_eq_left c4, ite_eq_left c4, mul_one, neg_smul]
        · rw [ite_eq_right c4, ite_eq_right c4, mul_zero, _root_.neg_zero, zero_smul, _root_.neg_zero]
      · obtain ⟨rfl, rfl⟩ := c2
        have c3 : ¬(k = a ∧ b = a ∧ b = u) := fun h => c1 ⟨h.1, h.2.2⟩
        simp only [true_and, ite_true, ite_eq_right c1, ite_eq_right c3, zero_sub, sub_zero]
        by_cases c4 : k = u
        · subst c4
          rw [ite_eq_left rfl, ite_eq_left rfl, mul_one, mul_neg, neg_neg, ← Parity.koszulSign_add_right]
          congr 2
          generalize rowParity p a = x
          generalize rowParity p k = y
          generalize rowParity p b = z
          cases x <;> cases y <;> cases z <;> rfl
        · rw [ite_eq_right c4, ite_eq_right c4, mul_zero, _root_.neg_zero, mul_zero, _root_.neg_zero, zero_smul]
      · have c3 : ¬(k = a ∧ j = r ∧ b = u) := fun h => c1 ⟨h.1, h.2.2⟩
        have c4 : ¬(b = j ∧ a = r ∧ k = u) := fun h => c2 ⟨h.1, h.2.1⟩
        simp only [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, mul_zero, sub_self,
          _root_.neg_zero, zero_smul]
    rw [Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _)]
  · -- all ghosts in the formula vanish
    have h2 : ∀ a b : Row n I, deg q (a, b) = deg q (r, u) → extC p q Ψ a b = 0 := fun a b h2 =>
      dite_eq_right (h2 ▸ h1)
    rw [h2 r u rfl, map_zero]
    unfold deg at h h2
    dsimp only at h h2
    by_cases c1 : k = u <;> by_cases c2 : j = r
    · rw [ite_eq_left c1, ite_eq_left c2, h2 r j (by rw [← c1, ← c2]; omega), h2 k u (by rw [← c1, ← c2]; omega),
        smul_zero, smul_zero, sub_zero]
    · rw [ite_eq_left c1, ite_eq_right c2, h2 r j (by rw [← c1]; omega), smul_zero, sub_zero]
    · rw [ite_eq_right c1, ite_eq_left c2, h2 k u (by rw [← c2]; omega), smul_zero, sub_zero]
    · rw [ite_eq_right c1, ite_eq_right c2, sub_zero]

/-- **The odd derivation on the ghosts**: `D c^{rs} = -(-1)^{|s|} c^{down r, s} - c^{r, up s}`. -/
theorem oddCurr_extC (r s : Row n (WithPairs I T)) :
    prod (𝕜 := K) 0 (negToExt _ q Ψ (oddCurr T p q Ψ)) (extC (pairsParity p) q Ψ r s) =
      -(Parity.koszulSign K .odd (rowParity (pairsParity p) s) •
        (rowShift.down r).elim 0 fun r' => extC (pairsParity p) q Ψ r' s) -
          (rowShift.up s).elim 0 fun s' => extC (pairsParity p) q Ψ r s' := by
  have h1 : negToExt _ q Ψ (oddCurr T p q Ψ) = ∑ t : T, extE (pairsParity p) q Ψ (evenRow t) (oddRow t) := by
    rw [oddCurr, map_sum]
    exact Finset.sum_congr rfl fun t _ => negToExt_neg (pairsParity p) q Ψ _ _
  rw [h1, map_sum, LinearMap.sum_apply]
  refine (Finset.sum_congr rfl fun t _ => extE_zero_extC q Ψ (pairsParity p) (deg_evenRow_oddRow q t) r s).trans ?_
  rw [Finset.sum_sub_distrib, ← sum_ite_up fun s' => extC (pairsParity p) q Ψ r s',
    ← sum_ite_down fun r' => extC (pairsParity p) q Ψ r' s, Finset.smul_sum, neg_sub_left, add_comm, ← neg_sub_left]
  congr 1
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : (oddRow t : Row n (WithPairs I T)) = s
    · subst h
      rw [ite_eq_left rfl, ite_eq_left rfl]
      exact neg_one_smul K _
    · rw [ite_eq_right h, ite_eq_right h, _root_.neg_zero]
  · refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : r = (evenRow t : Row n (WithPairs I T))
    · subst h
      rw [ite_eq_left rfl, ite_eq_left rfl]
      rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), smul_zero]

/-! ### The zero part, and the sublists with letters -/

section Letters

variable {J : Type*} (ρ : GlRep K (rowParity (n := n) (pairsParity (T := T) p)) J)

variable {p} in
/-- **The zero part of a representation of `𝔤𝔩(M+k+n|L+k)`**: the representation of `𝔤𝔩(M+n|L)` on the span of the basis
vectors whose weights are zero for all additional indices. -/
abbrev hookZeroPart : GlRep K (rowParity (n := n) p) {j // ρ.IsZeroAt (rowEquiv I T n) j} :=
  ρ.zeroPart (rowEquiv I T n) (rowParity_oldRow p)

/-- The operator products of the hatted currents for the index set `I` and of the letters of the zero part are a sublist
of those for the larger index set and the letters of `ρ`. -/
theorem negExt_isSublist : IsSublist ((negOPE p q Ψ).extend (negRep q Ψ (hookZeroPart ρ)))
    ((negOPE (pairsParity p) q Ψ).extend (negRep q Ψ ρ)) (Sum.map (negMap q) Subtype.val) :=
  (negOPE_isSublist p q Ψ).extend (fun _ => rfl) fun x j =>
    (ρ.mapDomain_zeroPart_act (rowEquiv I T n) (rowParity_oldRow p) x.1 j).symm

/-- The operator products of the hatted currents and the ghosts for the index set `I` and of the letters of the zero
part are a sublist of those for the larger index set and the letters of `ρ`. -/
theorem extExt_isSublist : IsSublist ((extOPE p q Ψ).extend (extRep q Ψ (hookZeroPart ρ)))
    ((extOPE (pairsParity p) q Ψ).extend (extRep q Ψ ρ)) (Sum.map (Sum.map (negMap q) (posMap q)) Subtype.val) :=
  (extOPE_isSublist p q Ψ).extend (fun _ => rfl) <| by
    rintro (x | a) j
    · exact (ρ.mapDomain_zeroPart_act (rowEquiv I T n) (rowParity_oldRow p) x.1 j).symm
    · exact Finsupp.mapDomain_zero.symm

variable {p} in
/-- **The inclusion** of the affine algebra of `𝔭` for the index set `I`, with the letters of the zero part, in the
affine algebra for the index set with additional pairs, with the letters of `ρ`. -/
abbrev negExtIncl : VertexAlgHom K (NegExt q Ψ (hookZeroPart ρ)) (NegExt q Ψ ρ) := (negExt_isSublist p q Ψ ρ).hom

variable {p} in
/-- **The inclusion** for the algebras with the ghosts `c`. -/
abbrev extExtIncl : VertexAlgHom K (ExtExt q Ψ (hookZeroPart ρ)) (ExtExt q Ψ ρ) := (extExt_isSublist p q Ψ ρ).hom

/-! ### The cohomology -/

omit [Fintype I] [Fintype T] [Algebra ℚ K] in
/-- The basis vectors outside of the zero part are those with a weight that is not zero for an additional index. -/
private theorem notMem_range_val (j : J) :
    ¬ρ.IsZeroAt (rowEquiv I T n) j ↔ j ∉ Set.range (Subtype.val : {j // ρ.IsZeroAt (rowEquiv I T n) j} → J) :=
  not_congr ⟨fun h => ⟨⟨j, h⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.2⟩

/-- The odd derivation on the generators of the affine algebra of `𝔭`. -/
private theorem oddCurr_gen (x : Neg (WithPairs I T) q) : prod (𝕜 := K) 0 (oddCurr T p q Ψ) (Voa.gen _ x) =
    Finsupp.linearCombination K (Voa.gen (negOPE (pairsParity p) q Ψ)) ((negHomotopy p q Ψ).d x) := by
  have h : Voa.gen (negOPE (pairsParity (T := T) p) q Ψ) =
      fun c : Neg (WithPairs I T) q => (fun z => neg (pairsParity p) q Ψ z.1 z.2) c.1 :=
    funext fun c => (neg_eq_gen (pairsParity p) q Ψ c.2).symm
  rw [h, negHomotopy_d p q Ψ fun z => neg (pairsParity p) q Ψ z.1 z.2]
  exact oddCurr_neg p q Ψ x.1.1 x.1.2

/-- **The cohomology of the odd derivation on the affine algebra of `𝔭`** is the affine algebra for the index set
`I`. -/
theorem negAlgebra_isReduction : IsZeroModeCohomology (negOPE_isSublist (T := T) p q Ψ).hom (oddCurr T p q Ψ) :=
  (negHomotopy p q Ψ).isZeroModeCohomology (negOPE_isLie _ q Ψ) (negOPE_isLie p q Ψ) (negOPE_isSublist p q Ψ)
    (negMap_injective q) (fun _ => Iff.rfl) (oddCurr_par p q Ψ) (oddCurr_oddCurr p q Ψ) (oddCurr_gen p q Ψ)
    (negHomotopy_d_negMap p q Ψ)

omit [Algebra ℚ K] in
/-- The odd current as a sum of generators. -/
private theorem oddCurr_eq_sum : oddCurr T p q Ψ =
    ∑ t : T, Voa.gen (negOPE (pairsParity p) q Ψ) ⟨(evenRow t, oddRow t), (deg_evenRow_oddRow q t).le⟩ :=
  Finset.sum_congr rfl fun t _ =>
    neg_eq_gen (pairsParity p) q Ψ (z := (evenRow t, oddRow t)) (deg_evenRow_oddRow q t).le

omit [DecidableEq T] in
/-- The zero mode of a sum of generators on a letter. -/
private theorem sum_gen_letterVec {G : Type*} {D : LinearOPE K G} (τ : LetterRep D J) (x : T → G) (j : J) :
    prod (𝕜 := K) 0 (extendHom τ (∑ t, Voa.gen D (x t))) (letterVec τ j) = letterMap τ (∑ t, τ.act (x t) j) := by
  rw [map_sum, map_sum, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun t _ => by rw [extendHom_gen, Voa.prod_gen, op_letterVec_zero]

/-- The odd derivation on the letters of the affine algebra of `𝔭`: `D m = x m`. -/
private theorem oddCurr_letterVec (j : J) :
    prod (𝕜 := K) 0 (negIncl q Ψ ρ (oddCurr T p q Ψ)) (letterVec (negRep q Ψ ρ) j) =
      letterMap (negRep q Ψ ρ) (ρ.pairOp (rowEquiv I T n) (Finsupp.single j 1)) := by
  rw [oddCurr_eq_sum, GlRep.pairOp_single, one_smul]
  exact sum_gen_letterVec (negRep q Ψ ρ) _ j

/-- The odd derivation on the letters of the algebra with the ghosts `c`: `D m = x m`. -/
private theorem oddCurr_letterVec_ext (j : J) :
    prod (𝕜 := K) 0 (extendHom (extRep q Ψ ρ) (negToExt _ q Ψ (oddCurr T p q Ψ))) (letterVec (extRep q Ψ ρ) j) =
      letterMap (extRep q Ψ ρ) (ρ.pairOp (rowEquiv I T n) (Finsupp.single j 1)) := by
  rw [oddCurr_eq_sum, GlRep.pairOp_single, one_smul, map_sum]
  refine Eq.trans ?_ (sum_gen_letterVec (extRep q Ψ ρ)
    (fun t => .inl ⟨(evenRow t, oddRow t), (deg_evenRow_oddRow q t).le⟩) j)
  exact congrArg (fun u => prod (𝕜 := K) 0 (extendHom (extRep q Ψ ρ) u) (letterVec (extRep q Ψ ρ) j))
    (Finset.sum_congr rfl fun t _ => negToExt_gen _ q Ψ _)

/-- **The odd derivation on the combinations of the letters** in the algebra with the ghosts `c`: `D m = x m` for the
odd element `x = ∑_t E_{i_t o_t}`. -/
theorem oddCurr_letterMap_ext (u : J →₀ K) :
    prod (𝕜 := K) 0 (extendHom (extRep q Ψ ρ) (negToExt _ q Ψ (oddCurr T p q Ψ))) (letterMap (extRep q Ψ ρ) u) =
      letterMap (extRep q Ψ ρ) (ρ.pairOp (rowEquiv I T n) u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add u v hu hv => simp only [map_add, hu, hv]
  | single j c =>
    rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single]
    simp only [map_smul]
    rw [letterMap_single, oddCurr_letterVec_ext]

variable {ρ} (hw : ∀ j r, ρ.wt j r ≤ 0)
include hw

/-- **The cohomology of the odd derivation on the affine algebra of `𝔭` with letters** is the affine algebra for the
index set `I` with the letters of the zero part. The weights of `ρ` have to be `≤ 0`. -/
theorem negExt_isReduction : IsZeroModeCohomology (negExtIncl q Ψ ρ) (negIncl q Ψ ρ (oddCurr T p q Ψ)) := by
  refine (negHomotopy p q Ψ).isZeroModeCohomology_extend (GlRep.pairHomotopy (rowParity_even p) (rowParity_odd p) hw)
    (negOPE_isLie _ q Ψ) (negOPE_isLie p q Ψ) (negExt_isSublist p q Ψ ρ) (negMap_injective q) Subtype.val_injective
    (fun _ => Iff.rfl) (notMem_range_val p ρ) (oddCurr_par p q Ψ) (oddCurr_oddCurr p q Ψ) (oddCurr_gen p q Ψ)
    (negHomotopy_d_negMap p q Ψ) (fun j => ?_) fun j => ?_
  · rw [GlRep.pairHomotopy_d]; exact oddCurr_letterVec p q Ψ ρ j
  · exact GlRep.pairHomotopy_d_of_isZeroAt _ _ hw j

omit hw

/-- The odd derivation on the generators of the algebra with the ghosts `c`. -/
private theorem oddCurr_gen_ext (x : Neg (WithPairs I T) q ⊕ Pos (WithPairs I T) q) :
    prod (𝕜 := K) 0 (negToExt (pairsParity (T := T) p) q Ψ (oddCurr T p q Ψ))
      (Voa.gen (extOPE (pairsParity (T := T) p) q Ψ) x) =
        Finsupp.linearCombination K (Voa.gen (extOPE (pairsParity p) q Ψ)) ((negPosHomotopy T p q Ψ).d x) := by
  rcases x with x | a
  · have h := congrArg (negToExt (pairsParity (T := T) p) q Ψ) (oddCurr_gen p q Ψ x)
    rw [VertexAlgHom.map_prod, negToExt_gen, map_linComb (negToExt (pairsParity (T := T) p) q Ψ)] at h
    refine h.trans (Eq.trans ?_ (Finsupp.linearCombination_mapDomain K _ _).symm)
    exact congrArg (fun F => Finsupp.linearCombination K F _) (funext fun c => negToExt_gen _ q Ψ c)
  · have h := oddCurr_extC p q Ψ a.1.1 a.1.2
    rw [extC_eq, ← posHomotopy_d p q (fun z => extC (pairsParity p) q Ψ z.1 z.2) a] at h
    refine h.trans (Eq.trans ?_ (Finsupp.linearCombination_mapDomain K _ _).symm)
    exact congrArg (fun F => Finsupp.linearCombination K F _) (funext fun c => extC_eq _ q Ψ c)

/-- **The cohomology of the odd derivation on the algebra of the hatted currents and the ghosts `c`** is the algebra of
the same kind for the index set `I`. -/
theorem extAlgebra_isReduction :
    IsZeroModeCohomology (extOPE_isSublist (T := T) p q Ψ).hom (negToExt _ q Ψ (oddCurr T p q Ψ)) :=
  (negPosHomotopy T p q Ψ).isZeroModeCohomology (extOPE_isLie _ q Ψ) (extOPE_isLie p q Ψ) (extOPE_isSublist p q Ψ)
    ((negMap_injective q).sumMap (posMap_injective q)) (fun _ => Iff.rfl)
    (by rw [← VertexAlgHom.map_proj, oddCurr_par]) (by rw [← VertexAlgHom.map_prod, oddCurr_oddCurr, map_zero])
    (oddCurr_gen_ext p q Ψ) (negPosHomotopy_d_map p q Ψ)

include hw in
/-- **The cohomology of the odd derivation on the algebra of the hatted currents, the ghosts `c` and the letters** is
the algebra of the same kind for the index set `I` and the zero part. The weights of `ρ` have to be `≤ 0`. -/
theorem extExt_isReduction :
    IsZeroModeCohomology (extExtIncl q Ψ ρ) (extendHom (extRep q Ψ ρ) (negToExt _ q Ψ (oddCurr T p q Ψ))) := by
  refine (negPosHomotopy T p q Ψ).isZeroModeCohomology_extend
    (GlRep.pairHomotopy (rowParity_even p) (rowParity_odd p) hw) (extOPE_isLie _ q Ψ) (extOPE_isLie p q Ψ)
    (extExt_isSublist p q Ψ ρ) ((negMap_injective q).sumMap (posMap_injective q)) Subtype.val_injective
    (fun _ => Iff.rfl) (notMem_range_val p ρ) (by rw [← VertexAlgHom.map_proj, oddCurr_par])
    (by rw [← VertexAlgHom.map_prod, oddCurr_oddCurr, map_zero]) (oddCurr_gen_ext p q Ψ) (negPosHomotopy_d_map p q Ψ)
    (fun j => ?_) fun j => ?_
  · rw [GlRep.pairHomotopy_d]; exact oddCurr_letterVec_ext p q Ψ ρ j
  · exact GlRep.pairHomotopy_d_of_isZeroAt _ _ hw j

end Letters

end W1Infinity.BRST.Hook
