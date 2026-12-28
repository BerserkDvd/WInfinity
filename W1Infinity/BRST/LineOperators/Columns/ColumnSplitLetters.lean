module

public import W1Infinity.BRST.LineOperators.Columns.ColumnSplitOPE
public import W1Infinity.BRST.LineOperators.Spaces.HookDifferential
public import W1Infinity.BRST.Weyl.LetterPairs

import W1Infinity.BRST.LineOperators.Spaces.InducedMaps
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Tactic.Ring

/-!
# The projection to two groups of columns for the algebras with letters

Let the columns be divided into two groups (`ColumnSplit`), and let `𝔭₁`, `𝔭₂` be the algebras of the matrix units of
degree `≤ 0` for the two groups. Let `ρ`, `ρ₁`, `ρ₂` be representations of the general linear superalgebras of the rows
of all columns, of the first group and of the second group, with weight bases. Let `pr : ρ → ρ₁ ⊗ ρ₂` be a linear map
that preserves the parity, commutes with the matrix units of the two groups and annihilates the images of the matrix
units `E_rs` with `r` in the first and `s` in the second group (`IsLetterSplit`). Then the projection `𝔭 → 𝔭₁ ⊕ 𝔭₂`
extends to the algebras that contain the basis vectors of the representations as letters. A letter `m` is mapped to
`pr(m)`, a combination of pairs of letters (`letterPair`).

* `ColumnSplit.IsLetterSplit`: the properties of the map `pr`.
* `ColumnSplit.splitNeg`: **the homomorphism from the affine algebra of `𝔭` with the letters of `ρ` to the tensor
  product of the corresponding algebras for the two groups.** Its values on the hatted currents and on the letters are
  `splitNeg_neg_inl`, `splitNeg_neg_inr`, `splitNeg_neg_eq_zero` and `splitNeg_letterMap`.
* `ColumnSplit.splitExt`: the same homomorphism for the algebras that also contain the ghosts `c`. The two homomorphisms
  are compatible (`superTensorHom_splitNeg`).

*Proof.* It is enough to check the operator products of the images. For the hatted currents and the ghosts this is
`ColumnSplit.hasOPE`. The zero modes of the images of these fields act on the vector `pr(m)` by the representation `ρ`,
because `pr` commutes with the matrix units, and the positive modes annihilate it. For `splitNeg` the operator products
are checked after the injective homomorphism to the algebras with the ghosts `c`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open W1Infinity.VOA.CosetInvariants
open scoped TensorProduct

namespace Hook

variable {K : Type*} [Field K] [Algebra ℚ K] {I I₁ I₂ J J₁ J₂ : Type*} [Fintype I] [DecidableEq I] [Fintype I₁]
  [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] {n n₁ n₂ : ℕ} {p : I → Parity} {q : Fin n} {p₁ : I₁ → Parity}
  {q₁ : Fin n₁} {p₂ : I₂ → Parity} {q₂ : Fin n₂}

namespace ColumnSplit

/-! ### The projection of the representation -/

/-- **A projection of a representation of `𝔤𝔩(M+n|L)` for the two groups of columns.** Let `ρ₁`, `ρ₂` be representations
of the general linear superalgebras of the rows of the two groups. The linear map `pr : ρ → ρ₁ ⊗ ρ₂` commutes with the
matrix units with both rows in the same group, it annihilates the images of the matrix units `E_rs` with `r` in the
first group and `s` in the second group, and it preserves the parity. So it factors through the quotient of `ρ` by the
images of these `E_rs`. They have a negative degree. -/
structure IsLetterSplit (S : ColumnSplit p q p₁ q₁ p₂ q₂) (ρ : GlRep K (rowParity (n := n) p) J)
    (ρ₁ : GlRep K (rowParity (n := n₁) p₁) J₁) (ρ₂ : GlRep K (rowParity (n := n₂) p₂) J₂)
    (pr : (J →₀ K) →ₗ[K] (J₁ × J₂ →₀ K)) : Prop where
  /-- The map commutes with the matrix units of the first group. -/
  left : ∀ a b v, pr (ρ.op (S.rows (.inl a), S.rows (.inl b)) v) = mapPair (ρ₁.op (a, b)) LinearMap.id (pr v)
  /-- The map commutes with the matrix units of the second group. -/
  right : ∀ a b v, pr (ρ.op (S.rows (.inr a), S.rows (.inr b)) v) =
    mapPair (ρ₁.signOp (rowParity p₂ a + rowParity p₂ b)) (ρ₂.op (a, b)) (pr v)
  /-- The map annihilates the images of the matrix units `E_rs` with `r` in the first and `s` in the second group. -/
  cross : ∀ a b v, pr (ρ.op (S.rows (.inl a), S.rows (.inr b)) v) = 0
  /-- The map preserves the parity. -/
  sign : ∀ v, pr (ρ.signOp .odd v) = mapPair (ρ₁.signOp .odd) (ρ₂.signOp .odd) (pr v)

variable {S : ColumnSplit p q p₁ q₁ p₂ q₂} {ρ : GlRep K (rowParity (n := n) p) J}
  {ρ₁ : GlRep K (rowParity (n := n₁) p₁) J₁} {ρ₂ : GlRep K (rowParity (n := n₂) p₂) J₂}
  {pr : (J →₀ K) →ₗ[K] (J₁ × J₂ →₀ K)}

namespace IsLetterSplit

omit [Algebra ℚ K] [Fintype I] [Fintype I₁] [Fintype I₂] in
/-- The coordinates of the tensor product of two sign operators. -/
private theorem mapPair_signOp_apply (r : Parity) (u : J₁ × J₂ →₀ K) (j : J₁ × J₂) :
    mapPair (ρ₁.signOp r) (ρ₂.signOp r) u j =
      Parity.koszulSign K r (ρ₁.par j.1) * Parity.koszulSign K r (ρ₂.par j.2) * u j := by
  refine LinearMap.congr_fun (linearMap_ext_pair (f := Finsupp.lapply j ∘ₗ mapPair (ρ₁.signOp r) (ρ₂.signOp r))
    (g := (Parity.koszulSign K r (ρ₁.par j.1) * Parity.koszulSign K r (ρ₂.par j.2)) • Finsupp.lapply j)
    fun u v => ?_) u
  rw [LinearMap.comp_apply, mapPair_pair, LinearMap.smul_apply, Finsupp.lapply_apply, Finsupp.lapply_apply, pair_apply,
    pair_apply, GlRep.signOp_apply, GlRep.signOp_apply, smul_eq_mul]
  ring

omit [Fintype I] [Fintype I₁] [Fintype I₂] in
/-- The parities of the basis vectors that occur in the image of a basis vector. -/
private theorem par_eq (h : S.IsLetterSplit ρ ρ₁ ρ₂ pr) (j : J) :
    ∀ i ∈ (pr (Finsupp.single j 1)).support, ρ₁.par i.1 + ρ₂.par i.2 = ρ.par j := fun i hi => by
  have : CharZero K := algebraRat.charZero K
  have h1 := DFunLike.congr_fun (h.sign (Finsupp.single j 1)) i
  rw [mapPair_signOp_apply, GlRep.signOp_single, mul_one, ← mul_one (Parity.koszulSign K _ _), ← smul_eq_mul,
    ← Finsupp.smul_single, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
  have h2 := mul_right_cancel₀ (Finsupp.mem_support_iff.mp hi) h1
  revert h2
  cases ρ₁.par i.1 <;> cases ρ₂.par i.2 <;> cases ρ.par j <;> simp [Parity.koszulSign] <;> norm_num

omit [Algebra ℚ K] [Fintype I₂] in
/-- The projection and the action of the generators of the first group. -/
private theorem pr_act_inl (h : S.IsLetterSplit ρ ρ₁ ρ₂ pr) (Ψ : K) (a : Neg I₁ q₁ ⊕ Pos I₁ q₁) (j : J) :
    pr ((extRep q Ψ ρ).act (S.gen (.inl a)) j) =
      mapPair (Finsupp.linearCombination K ((extRep q₁ Ψ ρ₁).act a)) LinearMap.id (pr (Finsupp.single j 1)) := by
  rcases a with a | a
  · refine Eq.trans ?_ (h.left a.1.1 a.1.2 (Finsupp.single j 1))
    rw [GlRep.op_single, one_smul]
    rfl
  · refine (map_zero pr).trans (Eq.symm ?_)
    rw [show Finsupp.linearCombination K ((extRep q₁ Ψ ρ₁).act (.inr a)) = 0 from
      LinearMap.ext (linComb_eq_zero fun _ => rfl), mapPair, TensorProduct.map_zero_left]
    simp

omit [Algebra ℚ K] [Fintype I₁] in
/-- The projection and the action of the generators of the second group. -/
private theorem pr_act_inr (h : S.IsLetterSplit ρ ρ₁ ρ₂ pr) (Ψ : K) (b : Neg I₂ q₂ ⊕ Pos I₂ q₂) (j : J) :
    pr ((extRep q Ψ ρ).act (S.gen (.inr b)) j) = mapPair (ρ₁.signOp ((extOPE p₂ q₂ Ψ).par b))
      (Finsupp.linearCombination K ((extRep q₂ Ψ ρ₂).act b)) (pr (Finsupp.single j 1)) := by
  rcases b with b | b
  · refine Eq.trans ?_ (h.right b.1.1 b.1.2 (Finsupp.single j 1))
    rw [GlRep.op_single, one_smul]
    rfl
  · refine (map_zero pr).trans (Eq.symm ?_)
    rw [show Finsupp.linearCombination K ((extRep q₂ Ψ ρ₂).act (.inr b)) = 0 from
      LinearMap.ext (linComb_eq_zero fun _ => rfl), mapPair, TensorProduct.map_zero_right]
    simp

omit [Algebra ℚ K] [Fintype I₁] [Fintype I₂] in
/-- The projection annihilates the images of the generators with rows in different groups. -/
private theorem pr_act_eq_zero (h : S.IsLetterSplit ρ ρ₁ ρ₂ pr) (Ψ : K) {x : Neg I q ⊕ Pos I q}
    (hx : x ∉ Set.range S.gen) (j : J) : pr ((extRep q Ψ ρ).act x j) = 0 := by
  rcases x with ⟨⟨r, s⟩, h1⟩ | x
  · obtain ⟨a | a, rfl⟩ := S.rows.surjective r <;> obtain ⟨b | b, rfl⟩ := S.rows.surjective s
    · exact absurd ⟨.inl (.inl ⟨(a, b), (S.deg_inl a b).symm.trans_le h1⟩), rfl⟩ hx
    · have h2 := h.cross a b (Finsupp.single j 1)
      rw [GlRep.op_single, one_smul] at h2
      exact h2
    · exact absurd (S.deg_inr_inl a b) (not_lt.mpr h1)
    · exact absurd ⟨.inr (.inl ⟨(a, b), (S.deg_inr a b).symm.trans_le h1⟩), rfl⟩ hx
  · exact map_zero pr

end IsLetterSplit

/-! ### The homomorphisms -/

variable (Ψ : K) (h : S.IsLetterSplit ρ ρ₁ ρ₂ pr)
include h

/-- The images of the generators and of the letters under the projection to the two groups have the right operator
products. -/
theorem splitExt_hasOPE : HasOPE ((extOPE p q Ψ).extend (extRep q Ψ ρ))
    (Sum.elim (S.family (K := K) (fun a => Voa.gen ((extOPE p₁ q₁ Ψ).extend (extRep q₁ Ψ ρ₁)) (.inl a))
      fun b => Voa.gen ((extOPE p₂ q₂ Ψ).extend (extRep q₂ Ψ ρ₂)) (.inl b))
      fun j => letterPair (extRep q₁ Ψ ρ₁) (extRep q₂ Ψ ρ₂) (pr (Finsupp.single j 1))) := by
  -- the linear extension of the family of the images of the letters
  have hL : ∀ l : J →₀ K, Finsupp.linearCombination K
      (fun j => letterPair (extRep q₁ Ψ ρ₁) (extRep q₂ Ψ ρ₂) (pr (Finsupp.single j 1))) l =
        letterPair (extRep q₁ Ψ ρ₁) (extRep q₂ Ψ ρ₂) (pr l) := LinearMap.congr_fun (Finsupp.lhom_ext' fun j =>
    LinearMap.ext_ring (by simp) : _ = letterPair (extRep q₁ Ψ ρ₁) (extRep q₂ Ψ ρ₂) ∘ₗ pr)
  refine HasOPE.extend (S.hasOPE (extend_inl_hasOPE _) (extend_inl_hasOPE _))
    (fun j => letterPair_homog _ _ (h.par_eq j)) (fun x j => ?_) (fun x j n => ?_)
    fun i j n => letterPair_prod _ _ _ _ n
  · rw [hL]
    by_cases hx : x ∈ Set.range S.gen
    · obtain ⟨a | b, rfl⟩ := hx
      · rw [S.family_inl, prod_inl_letterPair_zero, h.pr_act_inl]
      · rw [S.family_inr, prod_inr_letterPair_zero _ (ρ₁ := ρ₁) (fun _ => rfl), h.pr_act_inr]
    · rw [S.family_eq_zero hx, h.pr_act_eq_zero Ψ hx, map_zero, map_zero, LinearMap.zero_apply]
  · by_cases hx : x ∈ Set.range S.gen
    · obtain ⟨a | b, rfl⟩ := hx
      · rw [S.family_inl, prod_inl_letterPair_pos _ _ _ (by omega)]
      · rw [S.family_inr, prod_inr_letterPair_pos _ (ρ₁ := ρ₁) (fun _ => rfl) _ (by omega)]
    · rw [S.family_eq_zero hx, map_zero, LinearMap.zero_apply]

/-- **The projection to the two groups of columns** for the algebra of the hatted currents, the ghosts `c` and the
letters: the homomorphism to the tensor product of the algebras of the two groups that maps the hatted currents and the
ghosts with two rows in the same group to those of this group, the other ones to zero, and the letters `m` to
`pr(m)`. -/
def splitExt : VertexAlgHom K (ExtExt q Ψ ρ) (ExtExt q₁ Ψ ρ₁ ⊗[K] ExtExt q₂ Ψ ρ₂) := (splitExt_hasOPE Ψ h).lift

/-- The values on the hatted currents and the ghosts. -/
theorem splitExt_gen (x : Neg I q ⊕ Pos I q) : splitExt Ψ h (Voa.gen _ (.inl x)) =
    S.family (K := K) (fun a => Voa.gen ((extOPE p₁ q₁ Ψ).extend (extRep q₁ Ψ ρ₁)) (.inl a))
      (fun b => Voa.gen ((extOPE p₂ q₂ Ψ).extend (extRep q₂ Ψ ρ₂)) (.inl b)) x :=
  (splitExt_hasOPE Ψ h).lift_gen (.inl x)

/-- **The values on the letters**: the letter that belongs to a vector `v` of `ρ` is mapped to the pair of letters that
belongs to `pr(v)`. -/
theorem splitExt_letterMap (v : J →₀ K) : splitExt Ψ h (letterMap (extRep q Ψ ρ) v) =
    letterPair (extRep q₁ Ψ ρ₁) (extRep q₂ Ψ ρ₂) (pr v) := by
  have h1 : (splitExt Ψ h).toLinearMap ∘ₗ letterMap (extRep q Ψ ρ) =
      letterPair (extRep q₁ Ψ ρ₁) (extRep q₂ Ψ ρ₂) ∘ₗ pr := Finsupp.lhom_ext' fun j => LinearMap.ext_ring (by
    change splitExt Ψ h (letterMap (extRep q Ψ ρ) (Finsupp.single j 1)) = _
    rw [letterMap_single]
    exact (splitExt_hasOPE Ψ h).lift_gen (.inr j))
  exact LinearMap.congr_fun h1 v

/-- The images of the generators and of the letters of the affine algebra of `𝔭`. -/
private theorem splitNeg_aux (x : Neg I q ⊕ J) :
    superTensorHom (negToExtExt q₁ Ψ ρ₁) (negToExtExt q₂ Ψ ρ₂) (Sum.elim (fun x => S.family (K := K)
      (Sum.elim (fun a => Voa.gen ((negOPE p₁ q₁ Ψ).extend (negRep q₁ Ψ ρ₁)) (.inl a)) fun _ => 0)
      (Sum.elim (fun b => Voa.gen ((negOPE p₂ q₂ Ψ).extend (negRep q₂ Ψ ρ₂)) (.inl b)) fun _ => 0) (.inl x))
      (fun j => letterPair (negRep q₁ Ψ ρ₁) (negRep q₂ Ψ ρ₂) (pr (Finsupp.single j 1))) x) =
        splitExt Ψ h (negToExtExt q Ψ ρ (Voa.gen _ x)) := by
  rw [negToExtExt_gen]
  rcases x with x | j
  · refine (S.map_family _ _ _).trans (Eq.trans ?_ (splitExt_gen Ψ h (.inl x)).symm)
    by_cases hx : (.inl x : Neg I q ⊕ Pos I q) ∈ Set.range S.gen
    · obtain ⟨(a | a) | (b | b), hx⟩ := hx
      · rw [← hx, S.family_inl, S.family_inl]
        exact congrArg _ (negToExtExt_gen q₁ Ψ ρ₁ (.inl a))
      · exact absurd hx Sum.inr_ne_inl
      · rw [← hx, S.family_inr, S.family_inr]
        exact congrArg _ (negToExtExt_gen q₂ Ψ ρ₂ (.inl b))
      · exact absurd hx Sum.inr_ne_inl
    · rw [S.family_eq_zero hx, S.family_eq_zero hx]
  · change superTensorHom _ _ (letterPair _ _ (pr (Finsupp.single j 1))) = splitExt Ψ h (letterVec (extRep q Ψ ρ) j)
    rw [← letterMap_single, splitExt_letterMap]
    have h1 : (superTensorHom (negToExtExt q₁ Ψ ρ₁) (negToExtExt q₂ Ψ ρ₂)).toLinearMap ∘ₗ
        letterPair (negRep q₁ Ψ ρ₁) (negRep q₂ Ψ ρ₂) = letterPair (extRep q₁ Ψ ρ₁) (extRep q₂ Ψ ρ₂) :=
      linearMap_ext_pair fun u v => by
        change superTensorHom _ _ (letterPair _ _ (pair u v)) = _
        rw [tmulMap_pair, tmulMap_pair, superTensorHom_tmul, negToExtExt_letterMap, negToExtExt_letterMap]
    exact LinearMap.congr_fun h1 _

omit h in
/-- The tensor product of the homomorphisms from the affine algebras of `𝔭₁` and `𝔭₂` is injective. -/
private theorem superTensorHom_negToExtExt_injective :
    Function.Injective (superTensorHom (negToExtExt q₁ Ψ ρ₁) (negToExtExt q₂ Ψ ρ₂)) :=
  TensorProduct.map_injective_of_flat_flat _ _ (negToExtExt_injective q₁ Ψ ρ₁) (negToExtExt_injective q₂ Ψ ρ₂)

/-- The images of the generators and of the letters of the affine algebra of `𝔭` have the right operator products. -/
theorem splitNeg_hasOPE : HasOPE ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (Sum.elim (fun x => S.family (K := K)
      (Sum.elim (fun a => Voa.gen ((negOPE p₁ q₁ Ψ).extend (negRep q₁ Ψ ρ₁)) (.inl a)) fun _ => 0)
      (Sum.elim (fun b => Voa.gen ((negOPE p₂ q₂ Ψ).extend (negRep q₂ Ψ ρ₂)) (.inl b)) fun _ => 0) (.inl x))
      fun j => letterPair (negRep q₁ Ψ ρ₁) (negRep q₂ Ψ ρ₂) (pr (Finsupp.single j 1))) :=
  .of_injective (superTensorHom_negToExtExt_injective Ψ (ρ₁ := ρ₁) (ρ₂ := ρ₂)) (by
    simp only [splitNeg_aux Ψ h]
    exact (gen_hasOPE _).map ((splitExt Ψ h).comp (negToExtExt q Ψ ρ)))

/-- **The projection to the two groups of columns** for the affine algebra of `𝔭` with letters: the homomorphism to the
tensor product of the algebras of the two groups that maps the hatted currents with two rows in the same group to the
hatted currents of this group, the other hatted currents to zero, and the letters `m` to `pr(m)`. -/
def splitNeg : VertexAlgHom K (NegExt q Ψ ρ) (NegExt q₁ Ψ ρ₁ ⊗[K] NegExt q₂ Ψ ρ₂) := (splitNeg_hasOPE Ψ h).lift

/-- The projections for the affine algebra of `𝔭` and for the algebra with the ghosts `c` are compatible. -/
theorem superTensorHom_splitNeg (v : NegExt q Ψ ρ) : superTensorHom (negToExtExt q₁ Ψ ρ₁) (negToExtExt q₂ Ψ ρ₂)
    (splitNeg Ψ h v) = splitExt Ψ h (negToExtExt q Ψ ρ v) := by
  have h1 : (superTensorHom (negToExtExt q₁ Ψ ρ₁) (negToExtExt q₂ Ψ ρ₂)).comp (splitNeg Ψ h) =
      (splitExt Ψ h).comp (negToExtExt q Ψ ρ) := Voa.hom_ext fun x =>
    (congrArg _ ((splitNeg_hasOPE Ψ h).lift_gen x)).trans (splitNeg_aux Ψ h x)
  exact DFunLike.congr_fun h1 v

/-- **The values on the letters**: the letter that belongs to a vector `v` of `ρ` is mapped to the pair of letters that
belongs to `pr(v)`. -/
theorem splitNeg_letterMap (v : J →₀ K) : splitNeg Ψ h (letterMap (negRep q Ψ ρ) v) =
    letterPair (negRep q₁ Ψ ρ₁) (negRep q₂ Ψ ρ₂) (pr v) := by
  have h1 : (splitNeg Ψ h).toLinearMap ∘ₗ letterMap (negRep q Ψ ρ) =
      letterPair (negRep q₁ Ψ ρ₁) (negRep q₂ Ψ ρ₂) ∘ₗ pr := Finsupp.lhom_ext' fun j => LinearMap.ext_ring (by
    change splitNeg Ψ h (letterMap (negRep q Ψ ρ) (Finsupp.single j 1)) = _
    rw [letterMap_single]
    exact (splitNeg_hasOPE Ψ h).lift_gen (.inr j))
  exact LinearMap.congr_fun h1 v

/-- The value on a hatted current with a degree `≤ 0`. -/
private theorem splitNeg_neg {r s : Row n I} (hd : deg q (r, s) ≤ 0) :
    splitNeg Ψ h (negIncl q Ψ ρ (neg p q Ψ r s)) = S.family (K := K)
      (Sum.elim (fun a => Voa.gen ((negOPE p₁ q₁ Ψ).extend (negRep q₁ Ψ ρ₁)) (.inl a)) fun _ => 0)
      (Sum.elim (fun b => Voa.gen ((negOPE p₂ q₂ Ψ).extend (negRep q₂ Ψ ρ₂)) (.inl b)) fun _ => 0)
      (.inl ⟨(r, s), hd⟩) := by
  rw [neg_eq_gen p q Ψ (z := (r, s)) hd, extendHom_gen]
  exact (splitNeg_hasOPE Ψ h).lift_gen (.inl ⟨(r, s), hd⟩)

/-- **The values on the hatted currents with two rows in the first group.** -/
theorem splitNeg_neg_inl (a b : Row n₁ I₁) :
    splitNeg Ψ h (negIncl q Ψ ρ (neg p q Ψ (S.rows (.inl a)) (S.rows (.inl b)))) =
      tensorInlHom (𝕜 := K) (negIncl q₁ Ψ ρ₁ (neg p₁ q₁ Ψ a b)) := by
  by_cases hd : deg q₁ (a, b) ≤ 0
  · rw [splitNeg_neg Ψ h ((S.deg_inl a b).trans_le hd), neg_eq_gen p₁ q₁ Ψ (z := (a, b)) hd, extendHom_gen]
    exact S.family_inl (.inl ⟨(a, b), hd⟩)
  · rw [neg, neg, dite_eq_right hd, dite_eq_right ((S.deg_inl a b).symm ▸ hd), map_zero, map_zero, map_zero, map_zero]

/-- **The values on the hatted currents with two rows in the second group.** -/
theorem splitNeg_neg_inr (a b : Row n₂ I₂) :
    splitNeg Ψ h (negIncl q Ψ ρ (neg p q Ψ (S.rows (.inr a)) (S.rows (.inr b)))) =
      tensorInrHom (𝕜 := K) (negIncl q₂ Ψ ρ₂ (neg p₂ q₂ Ψ a b)) := by
  by_cases hd : deg q₂ (a, b) ≤ 0
  · rw [splitNeg_neg Ψ h ((S.deg_inr a b).trans_le hd), neg_eq_gen p₂ q₂ Ψ (z := (a, b)) hd, extendHom_gen]
    exact S.family_inr (.inl ⟨(a, b), hd⟩)
  · rw [neg, neg, dite_eq_right hd, dite_eq_right ((S.deg_inr a b).symm ▸ hd), map_zero, map_zero, map_zero, map_zero]

/-- **The hatted currents with rows in different groups are mapped to zero.** -/
theorem splitNeg_neg_eq_zero {r s : Row n I} (hrs : ¬ (n₂ ≤ col q r ↔ n₂ ≤ col q s)) :
    splitNeg Ψ h (negIncl q Ψ ρ (neg p q Ψ r s)) = 0 := by
  by_cases hd : deg q (r, s) ≤ 0
  · rw [splitNeg_neg Ψ h hd]
    refine S.family_eq_zero fun hx => hrs ?_
    exact S.mem_range_gen_iff.mp hx
  · rw [neg, dite_eq_right hd, map_zero, map_zero]

end ColumnSplit

end Hook

end W1Infinity.BRST
