module

public import W1Infinity.BRST.LineOperators.OddElement.OddDerivation

import Mathlib.Tactic.Module
import W1Infinity.BRST.LineOperators.OddElement.OddMatrices

/-!
# The odd derivation and the differential of the Drinfeld–Sokolov reduction

Let `WithPairs I T` be the index set `I` with additional pairs of an even and an odd index, and let `D` be the zero mode
of the odd current `oddCurr T p q Ψ`. Let `ρ` be a representation of `𝔤𝔩(M+k+n|L+k)` with a finite weight basis, for
which all weights are `≤ 0`. The cohomology of `D` on the algebras with the letters of `ρ` consists of the algebras for
the index set `I` with the letters of the zero part of `ρ` (`negExt_isReduction`, `extExt_isReduction`). This file shows
that this is compatible with the differential `d` of the Drinfeld–Sokolov reduction. Let `f` be the inclusion of the
algebra for the index set `I`. A vector `x` *reduces* to a vector `u` of the algebra for `I` if `x = f(u) + Dy` for some
`y`.

* `reduces_extExtDiff`: **the vector `d f(u)` reduces to `du`** for every vector `u` of the algebra of the hatted
  currents, the ghosts `c` and the letters for the index set `I`.
* `mem_closedWeyl_of_reduces`: **if a closed vector of the Weyl module of `ρ` reduces to `u`, then `u` is a closed
  vector of the Weyl module** of the zero part of `ρ`.

*Proof.* Let `r`, `s` be old rows, and `m_j` a letter of the zero part. The formulas for `dÊ_rs`, `dc^{rs}` and `dm_j`
contain matrix products of the hatted currents, the ghosts and the vectors `E_rs m_j`, with sums over all rows. So
`MatrixReduces.loop`, `MatrixReduces.oppLoop` and `MatrixReduces.trace` apply. The other terms are the same for the two
index sets. This proves the first statement for the generators. The general case follows, because `d` is a derivation.
For the second statement let `v = f(u) + Dy` and `dv = 0`. The operators `d` and `D` anticommute, because the odd
current is closed for the differential. So `d f(u) = D(dy)`. This vector reduces to `0` and to `du`. Therefore `du = 0`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

variable {K : Type*} [Field K] [Algebra ℚ K] {I T : Type*} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]
  {n : ℕ} (p : I → Parity) (q : Fin n) (Ψ : K)

/-! ### The matrices of the hatted currents and of the ghosts -/

/-- The inclusion maps the hatted currents to the hatted currents with the same rows. -/
private theorem extAlgebra_hom_extE (r s : Row n I) :
    (extOPE_isSublist (T := T) p q Ψ).hom (extE p q Ψ r s) = extE (pairsParity p) q Ψ (oldRow r) (oldRow s) := by
  unfold extE
  by_cases h : deg q (r, s) ≤ 0
  · rw [dite_eq_left h, dite_eq_left ((deg_oldRow q r s).trans_le h)]
    exact (extOPE_isSublist p q Ψ).hom_gen _
  · rw [dite_eq_right h, dite_eq_right fun h1 => h ((deg_oldRow q r s).symm.trans_le h1), map_zero]

/-- The inclusion maps the ghosts to the ghosts with the same rows. -/
private theorem extAlgebra_hom_extC (r s : Row n I) :
    (extOPE_isSublist (T := T) p q Ψ).hom (extC p q Ψ r s) = extC (pairsParity p) q Ψ (oldRow r) (oldRow s) := by
  unfold extC
  by_cases h : 0 < deg q (r, s)
  · rw [dite_eq_left h, dite_eq_left (h.trans_eq (deg_oldRow q r s).symm)]
    exact (extOPE_isSublist p q Ψ).hom_gen _
  · rw [dite_eq_right h, dite_eq_right fun h1 => h (h1.trans_eq (deg_oldRow q r s)), map_zero]

/-- The hatted currents form a matrix that reduces to the matrix of the hatted currents for the smaller index set. -/
private theorem extE_matrixReduces : MatrixReduces (extOPE_isSublist (T := T) p q Ψ).hom
    (negToExt _ q Ψ (oddCurr T p q Ψ)) p .even .even (extE (pairsParity p) q Ψ) (extE p q Ψ) where
  par := extE_homog (pairsParity p) q Ψ
  zeroMode := oddCurr_extE p q Ψ
  reduces r s := extAlgebra_hom_extE (T := T) p q Ψ r s ▸ ReducesModExact.of_hom _

/-- **The matrix of the ghosts**: the entries are the ghosts `c^{sr}` with a sign. The order of the indices is reversed,
because the ghosts transform in the dual representation. -/
private def ghostMatrix {I : Type*} [Fintype I] [DecidableEq I] (p : I → Parity) (r s : Row n I) : ExtAlgebra p q Ψ :=
  Parity.koszulSign K .odd (rowParity p r + rowParity p s) • extC p q Ψ s r

omit [Algebra ℚ K] in
/-- A ghost in terms of the matrix of the ghosts. -/
private theorem extC_eq_ghostMatrix {I : Type*} [Fintype I] [DecidableEq I] (p : I → Parity) (r s : Row n I) :
    extC p q Ψ r s = Parity.koszulSign K .odd (rowParity p r + rowParity p s) • ghostMatrix q Ψ p s r := by
  rw [ghostMatrix, smul_smul, Parity.add_comm (rowParity p s), Parity.koszulSign_mul_self, one_smul]

/-- The matrix of the ghosts reduces to the matrix of the ghosts for the smaller index set. -/
private theorem ghostMatrix_matrixReduces : MatrixReduces (extOPE_isSublist (T := T) p q Ψ).hom
    (negToExt _ q Ψ (oddCurr T p q Ψ)) p .odd .odd (ghostMatrix q Ψ (pairsParity p)) (ghostMatrix q Ψ p) where
  par r s := by
    rw [ghostMatrix, map_smul]
    have h := extC_homog (pairsParity (T := T) p) q Ψ s r
    rw [Parity.add_comm (rowParity _ s), Parity.add_comm _ Parity.odd] at h
    rw [h]
  zeroMode r s := by
    unfold ghostMatrix
    rw [map_smul, oddCurr_extC, smul_sub, sub_eq_add_neg, sub_eq_add_neg, add_comm]
    congr 1
    · rcases hr : rowShift.up r with _ | r'
      · simp
      · simp only [Option.elim_some]
        rw [(rowParity_up p hr).1, (rowParity_up p hr).2, ← smul_neg]
        cases rowParity (pairsParity p) s <;> simp
    · rcases hs : rowShift.down s with _ | s'
      · simp
      · simp only [Option.elim_some]
        rw [(rowParity_down p hs).1, (rowParity_down p hs).2]
        cases rowParity (pairsParity p) r <;> simp
  reduces r s := by
    unfold ghostMatrix
    rw [rowParity_oldRow, rowParity_oldRow, ← extAlgebra_hom_extC]
    exact (ReducesModExact.of_hom _).smul _

/-! ### The differentials of the generators -/

section Generators

/-- The first sum in the differential of a hatted current as a matrix product. -/
private theorem sum_extC_extE {I : Type*} [Fintype I] [DecidableEq I] (p : I → Parity) (r s : Row n I) :
    ∑ t, prod (𝕜 := K) (-1) (extC p q Ψ t r) (extE p q Ψ t s) = Parity.koszulSign K .odd (rowParity p r) •
      ∑ t, Parity.koszulSign K .odd (rowParity p t) • prod (𝕜 := K) (-1) (ghostMatrix q Ψ p r t) (extE p q Ψ t s) := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [extC_eq_ghostMatrix, map_smul, LinearMap.smul_apply, smul_smul]
  congr 1
  cases rowParity p r <;> cases rowParity p t <;> simp

/-- The second sum in the differential of a hatted current as a matrix product in the opposite order. -/
private theorem sum_extC_extE' {I : Type*} [Fintype I] [DecidableEq I] (p : I → Parity) (r s : Row n I) :
    ∑ u, Parity.koszulSign K (rowParity p s + rowParity p u) (rowParity p r + rowParity p s) •
      prod (𝕜 := K) (-1) (extC p q Ψ s u) (extE p q Ψ r u) = Parity.koszulSign K .odd (rowParity p r) •
        ∑ u, (Parity.koszulSign K .odd (rowParity p u) * Parity.koszulSign K (.even + (rowParity p r + rowParity p u))
          (.odd + (rowParity p u + rowParity p s))) •
            prod (𝕜 := K) (-1) (ghostMatrix q Ψ p u s) (extE p q Ψ r u) := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [extC_eq_ghostMatrix, map_smul, LinearMap.smul_apply, smul_smul, smul_smul]
  congr 1
  cases rowParity p r <;> cases rowParity p s <;> cases rowParity p u <;> simp

/-- The sum in the differential of a ghost as a matrix product in the opposite order. -/
private theorem sum_extC_extC {I : Type*} [Fintype I] [DecidableEq I] (p : I → Parity) (r u : Row n I) :
    ∑ t, Parity.koszulSign K (rowParity p r + rowParity p t) (rowParity p t + rowParity p u + .odd) •
      prod (𝕜 := K) (-1) (extC p q Ψ r t) (extC p q Ψ t u) = -Parity.koszulSign K .odd (rowParity p r) •
        ∑ t, (Parity.koszulSign K .odd (rowParity p t) * Parity.koszulSign K (.odd + (rowParity p u + rowParity p t))
          (.odd + (rowParity p t + rowParity p r))) •
            prod (𝕜 := K) (-1) (ghostMatrix q Ψ p t r) (ghostMatrix q Ψ p u t) := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [extC_eq_ghostMatrix q Ψ p r t, extC_eq_ghostMatrix q Ψ p t u, map_smul, map_smul, LinearMap.smul_apply, smul_smul,
    smul_smul, smul_smul]
  congr 1
  cases rowParity p r <;> cases rowParity p u <;> cases rowParity p t <;> simp

omit [Algebra ℚ K] [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T] in
/-- The signs of the additional rows. -/
private theorem sign_add (t : T) :
    Parity.koszulSign K .odd (rowParity (pairsParity p) (oddRow t : Row n (WithPairs I T))) =
      -Parity.koszulSign K .odd (rowParity (pairsParity p) (evenRow t : Row n (WithPairs I T))) := by
  change Parity.koszulSign K .odd .odd = -Parity.koszulSign K .odd .even
  simp

/-- **The differential of a hatted current with two old rows** reduces to the differential of the hatted current for the
smaller index set. -/
private theorem reduces_extDiff_extE {r s : Row n I} (h : deg q (r, s) ≤ 0) :
    ReducesModExact (extOPE_isSublist (T := T) p q Ψ).hom (negToExt _ q Ψ (oddCurr T p q Ψ))
      (extDiff (pairsParity p) q Ψ (extE (pairsParity p) q Ψ (oldRow r) (oldRow s)))
        (extDiff p q Ψ (extE p q Ψ r s)) := by
  have h0 := (extAlgebra_isReduction (T := T) p q Ψ).toIsOddCharge
  have hE := extE_matrixReduces (T := T) p q Ψ
  have hC := ghostMatrix_matrixReduces (T := T) p q Ψ
  have hc : ∀ r s : Row n I, ReducesModExact (extOPE_isSublist (T := T) p q Ψ).hom (negToExt _ q Ψ (oddCurr T p q Ψ))
      (extC (pairsParity p) q Ψ (oldRow r) (oldRow s)) (extC p q Ψ r s) := fun r s =>
    extAlgebra_hom_extC (T := T) p q Ψ r s ▸ ReducesModExact.of_hom _
  have hs : ∀ a : Row n I, Parity.koszulSign K .odd (rowParity (pairsParity p) (oldRow (T := T) a)) =
      Parity.koszulSign K .odd (rowParity p a) := fun a => by rw [rowParity_oldRow]
  rw [extDiff_extE _ q Ψ ((deg_oldRow q r s).trans_le h), extDiff_extE p q Ψ h, sum_extC_extE, sum_extC_extE,
    sum_extC_extE', sum_extC_extE', rowParity_oldRow, rowParity_oldRow]
  refine ((((ReducesModExact.smul _ ?_).sub (ReducesModExact.smul _ ?_)).add ?_).add (ReducesModExact.smul _ ?_)).sub ?_
  -- the two matrix products of ghosts and hatted currents
  · have h1 := (hC.loop h0 hE (c := fun a => Parity.koszulSign K .odd (rowParity (pairsParity p) a)) (sign_add p)
      (-1)).reduces r s
    simpa only [hs] using h1
  · have h1 := (hE.oppLoop h0 hC (c := fun a => Parity.koszulSign K .odd (rowParity (pairsParity p) a)) (sign_add p)
      (-1)).reduces r s
    simpa only [hs, rowParity_oldRow] using h1
  · -- the coefficient of the derivative of the ghost
    have h1 : ∑ t, (if deg q ((oldRow r : Row n (WithPairs I T)), t) ≤ 0 ∧ deg q (t, oldRow s) ≤ 0 then
        sgn K (rowParity (pairsParity p) t) else 0) =
          ∑ t, if deg q (r, t) ≤ 0 ∧ deg q (t, s) ≤ 0 then sgn K (rowParity p t) else 0 := by
      rw [sum_rows, Finset.sum_eq_zero (s := (Finset.univ : Finset T)) fun t _ => ?_, add_zero]
      · exact Finset.sum_congr rfl fun t _ => by rw [deg_oldRow, deg_oldRow, rowParity_oldRow]
      · have h2 : ∀ x y : Row n (WithPairs I T), deg q (x, oddRow t) = deg q (x, evenRow t) ∧
            deg q (oddRow t, y) = deg q (evenRow t, y) := fun _ _ => ⟨rfl, rfl⟩
        rw [(h2 _ (oldRow s)).1, (h2 (oldRow r) _).2]
        change (if _ then sgn K Parity.even else 0) + (if _ then sgn K Parity.odd else 0) = (0 : K)
        split_ifs <;> simp [sgn_even, sgn_odd]
    rw [h1]
    exact (hc s r).T.smul _
  -- the terms with the character, which vanishes on the matrix units with an additional row
  · rw [sum_rows, Finset.sum_eq_zero (s := (Finset.univ : Finset T)) fun t _ => ?_, add_zero]
    · refine ReducesModExact.sum _ fun t _ => ?_
      rw [show character K ((oldRow r : Row n (WithPairs I T)), oldRow t) = character K (r, t) by
        rcases r with r | r <;> rcases t with t | t <;> rfl]
      exact (hc s t).smul _
    · have h2 : ∀ x : T ⊕ T, character K ((oldRow r : Row n (WithPairs I T)), .inr (.inr x)) = 0 := fun x => by
        rcases r with r | r <;> rfl
      rw [h2, h2, zero_smul, zero_smul, add_zero]
  · rw [sum_rows, Finset.sum_eq_zero (s := (Finset.univ : Finset T)) fun t _ => ?_, add_zero]
    · refine ReducesModExact.sum _ fun t _ => ?_
      rw [show character K ((oldRow t : Row n (WithPairs I T)), oldRow s) = character K (t, s) by
        rcases s with s | s <;> rcases t with t | t <;> rfl]
      exact (hc t r).smul _
    · have h2 : ∀ x : T ⊕ T, character K ((.inr (.inr x) : Row n (WithPairs I T)), oldRow s) = 0 := fun x => by
        rcases s with s | s <;> rfl
      rw [h2, h2, zero_smul, zero_smul, add_zero]

/-- **The differential of a ghost with two old rows** reduces to the differential of the ghost for the smaller index
set. -/
private theorem reduces_extDiff_extC (r u : Row n I) : ReducesModExact (extOPE_isSublist (T := T) p q Ψ).hom
    (negToExt _ q Ψ (oddCurr T p q Ψ)) (extDiff (pairsParity p) q Ψ (extC (pairsParity p) q Ψ (oldRow r) (oldRow u)))
      (extDiff p q Ψ (extC p q Ψ r u)) := by
  have h0 := (extAlgebra_isReduction (T := T) p q Ψ).toIsOddCharge
  have hC := ghostMatrix_matrixReduces (T := T) p q Ψ
  have h1 := (hC.oppLoop h0 hC (c := fun a => Parity.koszulSign K .odd (rowParity (pairsParity p) a)) (sign_add p)
    (-1)).reduces u r
  rw [extDiff_extC, extDiff_extC, sum_extC_extC, sum_extC_extC, rowParity_oldRow]
  refine (ReducesModExact.smul _ ?_).neg
  simpa only [rowParity_oldRow] using h1

end Generators

/-! ### The letters -/

section Letters

variable {p} {J : Type*}

/-- The homomorphisms from the algebras without letters are compatible with the inclusions. -/
private theorem extExtIncl_extendHom (ρ : GlRep K (rowParity (n := n) (pairsParity (T := T) p)) J)
    (u : ExtAlgebra p q Ψ) : extendHom (extRep q Ψ ρ) ((extOPE_isSublist (T := T) p q Ψ).hom u) =
      extExtIncl q Ψ ρ (extendHom (extRep q Ψ (hookZeroPart ρ)) u) :=
  ((extExt_isSublist p q Ψ ρ).hom_extendHom (extOPE_isSublist p q Ψ) u).symm

/-- A combination of letters with the same parity is homogeneous. -/
private theorem letterMap_homog {G : Type*} {D : LinearOPE K G} (τ : LetterRep D J) {π : Parity} {v : J →₀ K}
    (h : ∀ i ∈ v.support, τ.par i = π) : proj (𝕜 := K) π (letterMap τ v) = letterMap τ v := by
  rw [letterMap, Finsupp.linearCombination_apply, map_finsuppSum]
  refine Finsupp.sum_congr fun i hi => ?_
  rw [map_smul]
  have h1 : proj (𝕜 := K) (τ.par i) (letterVec τ i) = letterVec τ i := Voa.gen_homog (D.extend τ) (.inr i)
  rw [h i hi] at h1
  rw [h1]

/-- **The matrix of the vectors `E_rs m_j`** for a letter `m_j` of the zero part reduces to the matrix of these vectors
for the smaller index set. -/
private theorem letter_matrixReduces (ρ : GlRep K (rowParity (n := n) (pairsParity (T := T) p)) J)
    (hw : ∀ j r, ρ.wt j r ≤ 0) (j : {j // ρ.IsZeroAt (rowEquiv I T n) j}) : MatrixReduces (extExtIncl q Ψ ρ)
      (extendHom (extRep q Ψ ρ) (negToExt _ q Ψ (oddCurr T p q Ψ))) p (ρ.par j) .even
      (fun r s => letterMap (extRep q Ψ ρ) (ρ.act (r, s) j))
      fun r s => letterMap (extRep q Ψ (hookZeroPart ρ)) ((hookZeroPart ρ).act (r, s) j) where
  par r s := letterMap_homog _ fun i hi => (ρ.act_par (r, s) j i hi).trans (Parity.add_comm _ _)
  zeroMode r s := by
    rw [oddCurr_letterMap_ext]
    have h1 : ρ.pairOp (rowEquiv I T n) (ρ.act (r, s) j) =
        (rowShift.up r).elim 0 (fun r' => ρ.act (r', s) j) - Parity.koszulSign K .odd (.even +
          (rowParity (pairsParity p) r + rowParity (pairsParity p) s)) •
            (rowShift.down s).elim 0 fun s' => ρ.act (r, s') j := by
      have h2 : ∀ x, ρ.op x (Finsupp.single j.1 1) = ρ.act x j := fun x => by rw [GlRep.op_single, one_smul]
      -- the commutator of `E_{i_t o_t}` and `E_rs`
      have h3 : ∀ t : T, ρ.op (rowEquiv I T n (.inr (.inl t)), rowEquiv I T n (.inr (.inr t))) (ρ.act (r, s) j) =
          (if (oddRow t : Row n (WithPairs I T)) = r then ρ.act (evenRow t, s) j else 0) -
            Parity.koszulSign K .odd (.even + (rowParity (pairsParity p) r + rowParity (pairsParity p) s)) •
              if s = (evenRow t : Row n (WithPairs I T)) then ρ.act (r, oddRow t) j else 0 := fun t => by
        rw [← h2 (r, s), ρ.op_op, h2, ρ.act_inr_of_isZeroAt _ hw j.2, map_zero, smul_zero, zero_add, h2, h2]
        rfl
      rw [GlRep.pairOp, LinearMap.sum_apply, Finset.sum_congr rfl fun t _ => h3 t, Finset.sum_sub_distrib,
        ← Finset.smul_sum, sum_ite_up fun r' => ρ.act (r', s) j.1, sum_ite_down fun s' => ρ.act (r, s') j.1]
    rw [h1, map_sub, map_smul]
    congr 1
    · cases rowShift.up r <;> simp
    · cases rowShift.down s <;> simp
  reduces r s := by
    have h1 := (extExt_isSublist p q Ψ ρ).hom_letterMap ((hookZeroPart ρ).act (r, s) j)
    rw [ρ.mapDomain_zeroPart_act (rowEquiv I T n) (rowParity_oldRow p) (r, s) j] at h1
    exact h1 ▸ ReducesModExact.of_hom _

/-- The differential of a letter as a trace of a matrix product. -/
private theorem extExtDiff_letterVec_eq {I : Type*} [Fintype I] [DecidableEq I] {p : I → Parity} [Finite J]
    (ρ : GlRep K (rowParity (n := n) p) J) (j : J) : extExtDiff q Ψ ρ (letterVec (extRep q Ψ ρ) j) =
      ∑ s, Parity.koszulSign K .odd (rowParity p s) • ∑ r, Parity.koszulSign K .odd (rowParity p r) •
        prod (𝕜 := K) (-1) (extendHom (extRep q Ψ ρ) (ghostMatrix q Ψ p s r))
          (letterMap (extRep q Ψ ρ) (ρ.act (r, s) j)) := by
  have h1 := extExtDiff_letterMap q Ψ ρ (Finsupp.single j 1)
  rw [letterMap_single] at h1
  have h2 : ∀ a : Pos I q, Voa.op ((extOPE p q Ψ).extend (extRep q Ψ ρ)) (.inl (.inr a)) (-1)
      (letterMap (extRep q Ψ ρ) (ρ.op a.1 (Finsupp.single j 1))) =
        prod (𝕜 := K) (-1) (extendHom (extRep q Ψ ρ) (extC p q Ψ a.1.1 a.1.2))
          (letterMap (extRep q Ψ ρ) (ρ.act a.1 j)) := fun a => by
    rw [extC_eq, extendHom_gen, Voa.prod_gen, GlRep.op_single, one_smul]
  rw [h1, Finset.sum_congr rfl fun a _ => h2 a, sum_pos q (fun x => prod (𝕜 := K) (-1)
    (extendHom (extRep q Ψ ρ) (extC p q Ψ x.1 x.2)) (letterMap (extRep q Ψ ρ) (ρ.act x j))) fun x hx => by
      rw [extC, dite_eq_right hx, map_zero, map_zero, LinearMap.zero_apply], Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  dsimp only
  rw [extC_eq_ghostMatrix, map_smul, map_smul, LinearMap.smul_apply, smul_smul]
  congr 1
  cases rowParity p r <;> cases rowParity p s <;> simp

variable {ρ : GlRep K (rowParity (n := n) (pairsParity (T := T) p)) J} [Finite J] (hw : ∀ j r, ρ.wt j r ≤ 0)
include hw

/-- **The differential of a letter of the zero part** reduces to the differential of the letter for the smaller index
set. -/
private theorem reduces_extExtDiff_letterVec (j : {j // ρ.IsZeroAt (rowEquiv I T n) j}) :
    ReducesModExact (extExtIncl q Ψ ρ)
    (extendHom (extRep q Ψ ρ) (negToExt _ q Ψ (oddCurr T p q Ψ))) (extExtDiff q Ψ ρ (letterVec (extRep q Ψ ρ) j))
      (extExtDiff q Ψ (hookZeroPart ρ) (letterVec (extRep q Ψ (hookZeroPart ρ)) j)) := by
  have h0 := (extExt_isReduction p q Ψ hw).toIsOddCharge
  have hC := (ghostMatrix_matrixReduces (T := T) p q Ψ).map (extExtIncl_extendHom q Ψ ρ)
  have h1 := (hC.loop h0 (letter_matrixReduces q Ψ ρ hw j)
    (c := fun a => Parity.koszulSign K .odd (rowParity (pairsParity p) a)) (sign_add p) (-1)).trace
      (c := fun a => Parity.koszulSign K .odd (rowParity (pairsParity p) a)) fun t => by
        rw [sign_add]; exact (neg_one_mul _).symm
  rw [extExtDiff_letterVec_eq, extExtDiff_letterVec_eq]
  simpa only [rowParity_oldRow] using h1

/-- **The inclusion and the differential.** Let all weights of `ρ` be `≤ 0`. For every vector `u` of the algebra of the
hatted currents, the ghosts `c` and the letters for the index set `I` the differential of `f(u)` reduces to `du`, that
is `d f(u) = f(du) + Dy` for some `y`. Here `f` is the inclusion in the algebra for the larger index set, and `D` is the
zero mode of the odd current. -/
theorem reduces_extExtDiff (u : ExtExt q Ψ (hookZeroPart ρ)) : ReducesModExact (extExtIncl q Ψ ρ)
    (extendHom (extRep q Ψ ρ) (negToExt _ q Ψ (oddCurr T p q Ψ))) (extExtDiff q Ψ ρ (extExtIncl q Ψ ρ u))
      (extExtDiff q Ψ (hookZeroPart ρ) u) := by
  have h0 := (extExt_isReduction p q Ψ hw).toIsOddCharge
  have hd := (isLetterDifferential_extExtDiff q Ψ ρ).isDerivation
  have hd' := (isLetterDifferential_extExtDiff q Ψ (hookZeroPart ρ)).isDerivation
  -- the generators
  have hg : ∀ a, ReducesModExact (extExtIncl q Ψ ρ) (extendHom (extRep q Ψ ρ) (negToExt _ q Ψ (oddCurr T p q Ψ)))
      (extExtDiff q Ψ ρ (extExtIncl q Ψ ρ (Voa.gen _ a))) (extExtDiff q Ψ (hookZeroPart ρ) (Voa.gen _ a)) := by
    have key : ∀ u :
        ExtAlgebra p q Ψ, ReducesModExact (extOPE_isSublist (T := T) p q Ψ).hom (negToExt _ q Ψ (oddCurr T p q Ψ))
        (extDiff (pairsParity p) q Ψ ((extOPE_isSublist (T := T) p q Ψ).hom u)) (extDiff p q Ψ u) →
          ReducesModExact (extExtIncl q Ψ ρ) (extendHom (extRep q Ψ ρ) (negToExt _ q Ψ (oddCurr T p q Ψ)))
            (extExtDiff q Ψ ρ (extExtIncl q Ψ ρ (extendHom (extRep q Ψ (hookZeroPart ρ)) u)))
              (extExtDiff q Ψ (hookZeroPart ρ) (extendHom (extRep q Ψ (hookZeroPart ρ)) u)) := fun u h => by
      rw [← extExtIncl_extendHom, extExtDiff_extendHom, extExtDiff_extendHom]
      exact h.map (extExtIncl_extendHom q Ψ ρ)
    rintro ((x | a) | j)
    · rw [← extendHom_gen]
      refine key _ ?_
      rw [← extE_eq, extAlgebra_hom_extE]
      exact reduces_extDiff_extE p q Ψ x.2
    · rw [← extendHom_gen]
      refine key _ ?_
      rw [← extC_eq, extAlgebra_hom_extC]
      exact reduces_extDiff_extC p q Ψ _ _
    · exact (extExt_isSublist p q Ψ ρ).hom_letterVec j ▸ reduces_extExtDiff_letterVec q Ψ hw j
  -- the statement is linear, and it is compatible with the modes of the generators
  let S : Submodule K (ExtExt q Ψ (hookZeroPart ρ)) :=
    { carrier := {u | ReducesModExact (extExtIncl q Ψ ρ) (extendHom (extRep q Ψ ρ) (negToExt _ q Ψ (oddCurr T p q Ψ)))
        (extExtDiff q Ψ ρ (extExtIncl q Ψ ρ u)) (extExtDiff q Ψ (hookZeroPart ρ) u)}
      add_mem' := fun {u v} hu hv => by
        change ReducesModExact _ _ (extExtDiff q Ψ ρ (extExtIncl q Ψ ρ (u + v))) _
        rw [map_add, map_add, map_add]
        exact ReducesModExact.add hu hv
      zero_mem' := by
        change ReducesModExact _ _ (extExtDiff q Ψ ρ (extExtIncl q Ψ ρ 0)) _
        rw [map_zero, map_zero, map_zero]
        exact ReducesModExact.zero
      smul_mem' := fun c u hu => by
        change ReducesModExact _ _ (extExtDiff q Ψ ρ (extExtIncl q Ψ ρ (c • u))) _
        rw [map_smul, map_smul, map_smul]
        exact ReducesModExact.smul c hu }
  have hS : S = ⊤ := by
    refine Voa.eq_top_of_mem _ ?_ fun a m v hv => ?_
    · change ReducesModExact _ _ (extExtDiff q Ψ ρ (extExtIncl q Ψ ρ (vac (𝕜 := K)))) (extExtDiff q Ψ _ (Voa.vac _))
      rw [VertexAlgHom.map_vac, hd'.vac, show extExtDiff q Ψ ρ (vac (𝕜 := K)) = 0 from hd.vac]
      exact ReducesModExact.zero
    · have hv' : ReducesModExact _ _ (extExtDiff q Ψ ρ (extExtIncl q Ψ ρ v)) (extExtDiff q Ψ (hookZeroPart ρ) v) := hv
      change ReducesModExact _ _ (extExtDiff q Ψ ρ (extExtIncl q Ψ ρ (Voa.op _ a m v))) _
      have h1 : proj (𝕜 := K) (((extOPE p q Ψ).extend (extRep q Ψ (hookZeroPart ρ))).par a)
          (extExtIncl q Ψ ρ (Voa.gen _ a)) = extExtIncl q Ψ ρ (Voa.gen _ a) := by
        rw [← VertexAlgHom.map_proj, Voa.gen_homog]
      rw [hd'.op, ← Voa.prod_gen, VertexAlgHom.map_prod, extExtDiff_prod q Ψ ρ h1, ← Voa.prod_gen]
      exact (h0.reduces_prod (hg a) (ReducesModExact.of_hom v) m).add
        ((h0.reduces_prod (ReducesModExact.of_hom _) hv' m).smul _)
  exact (hS ▸ Submodule.mem_top : u ∈ S)

/-! ### Closed vectors of the Weyl module -/

omit hw [Finite J] in
/-- The odd current is closed for the differential of the Drinfeld–Sokolov reduction. -/
private theorem oddCurr_mem_hookClosed : oddCurr T p q Ψ ∈ (hookClosed (pairsParity p) q Ψ).carrier :=
  sum_mem fun _ _ => innerCurr_mem (pairsParity p) q Ψ _

omit hw [Finite J] in
/-- The inclusions of the affine algebras of `𝔭` and of the algebras with the ghosts `c` are compatible. -/
private theorem negToExtExt_negExtIncl (u : NegExt q Ψ (hookZeroPart ρ)) :
    negToExtExt q Ψ ρ (negExtIncl q Ψ ρ u) = extExtIncl q Ψ ρ (negToExtExt q Ψ (hookZeroPart ρ) u) := by
  have h : (negToExtExt q Ψ ρ).comp (negExtIncl q Ψ ρ) =
      (extExtIncl q Ψ ρ).comp (negToExtExt q Ψ (hookZeroPart ρ)) := Voa.hom_ext fun a => by
    change negToExtExt q Ψ ρ (negExtIncl q Ψ ρ (Voa.gen _ a)) =
      extExtIncl q Ψ ρ (negToExtExt q Ψ (hookZeroPart ρ) (Voa.gen _ a))
    rw [IsSublist.hom_gen, negToExtExt_gen, negToExtExt_gen, IsSublist.hom_gen]
    rcases a with x | j <;> rfl
  exact DFunLike.congr_fun h u

omit [Finite J] hw in
/-- A reduction in the affine algebra of `𝔭` with letters is a reduction in the algebra with the ghosts `c`. -/
theorem reduces_negToExtExt {v : NegExt q Ψ ρ} {u : NegExt q Ψ (hookZeroPart ρ)}
    (h : ReducesModExact (negExtIncl q Ψ ρ) (negIncl q Ψ ρ (oddCurr T p q Ψ)) v u) : ReducesModExact (extExtIncl q Ψ ρ)
      (extendHom (extRep q Ψ ρ) (negToExt _ q Ψ (oddCurr T p q Ψ))) (negToExtExt q Ψ ρ v)
        (negToExtExt q Ψ (hookZeroPart ρ) u) := by
  rw [← negToExtExt_negIncl]
  exact h.map (negToExtExt_negExtIncl q Ψ)

/-- **The closed vectors of the Weyl module reduce to closed vectors of the Weyl module.** Let all weights of `ρ` be
`≤ 0`, and let `v = f(u) + Dy` be a closed vector of the Weyl module of `ρ`. Then `u` is a closed vector of the Weyl
module of the zero part of `ρ`. -/
theorem mem_closedWeyl_of_reduces {v : NegExt q Ψ ρ} {u : NegExt q Ψ (hookZeroPart ρ)} (hv : v ∈ closedWeyl q Ψ ρ)
    (hu : ReducesModExact (negExtIncl q Ψ ρ) (negIncl q Ψ ρ (oddCurr T p q Ψ)) v u) :
    u ∈ closedWeyl q Ψ (hookZeroPart ρ) := by
  rw [mem_closedWeyl_iff_extExtDiff] at hv ⊢
  refine ⟨(negExt_isReduction p q Ψ hw).mem_weyl hv.1 hu, ?_⟩
  have h0 := extExt_isReduction p q Ψ hw
  obtain ⟨y, hy⟩ := reduces_negToExtExt q Ψ hu
  -- the differential anticommutes with the odd derivation
  have h1 : extExtDiff q Ψ ρ (prod (𝕜 := K) 0 (extendHom (extRep q Ψ ρ) (negToExt _ q Ψ (oddCurr T p q Ψ))) y) =
      prod (𝕜 := K) 0 (extendHom (extRep q Ψ ρ) (negToExt _ q Ψ (oddCurr T p q Ψ))) (-extExtDiff q Ψ ρ y) := by
    rw [extExtDiff_prod q Ψ ρ h0.odd, extExtDiff_extendHom,
      (extDiff_negToExt (pairsParity p) q Ψ).mpr (oddCurr_mem_hookClosed q Ψ), map_zero, map_zero, LinearMap.zero_apply,
      zero_add, Parity.koszulSign_odd_odd, neg_one_smul, map_neg]
  have h2 := hv.2
  rw [hy, map_add, h1, map_neg, add_neg_eq_zero] at h2
  exact h0.unique (h2 ▸ reduces_extExtDiff q Ψ hw _) (ReducesModExact.of_exact _)

end Letters

end W1Infinity.BRST.Hook
