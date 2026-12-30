module

public import VertexAlgebraTools.Representations.Definition

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The parity operator, shifts of the parities, and the twist by the supertranspose

Let `ρ` be a representation of `𝔤𝔩(I)` on the space with the basis `J`, where the basis vector `j` has the parity `|j|`.

* `GlRep.signOp ρ q`: the operator that multiplies a basis vector `j` by `(-1)^(q |j|)`. For the odd parity `q` this is
  the parity operator, and for the even parity `q` it is the identity. The matrix units commute with it up to a sign
  (`GlRep.op_signOp`).
* `GlRep.shift ρ q`: the same representation with the parities `|j| + q`.
* `GlRep.twist ρ`: the representation `E_ab ↦ -(-1)^(|a|(|a|+|b|)) E_ba` on the same space. The map
  `E_ab ↦ -(-1)^(|a|(|a|+|b|)) E_ba`, minus the supertranspose, is an automorphism of the Lie superalgebra `𝔤𝔩(I)`. The
  weights change the sign, and the invariant subspaces are the same. The twist of the twist is the representation
  `E_ab ↦ (-1)^(|a|+|b|) E_ab` (`GlRep.twist_twist_op`).

The twist exchanges the highest and the lowest vectors, and the covariant and the contravariant types
(`GlRep.isContravariant_iff` in `Representations.Morphisms`). In this way the theorems on one type give those on the
other type.

*Source.* The automorphism is used for the same purpose in T. Heidersdorf and R. Weissauer, arXiv:1406.0321, §2.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open LinearOPE

namespace GlRep

variable {K : Type*} [CommRing K] {I : Type*} [DecidableEq I] {p : I → Parity} {J : Type*} (ρ : GlRep K p J)

/-! ### Signs -/

/-- **The sign operators**: the operator `ρ.signOp q` multiplies the basis vector `j` by `(-1)^(q |j|)`. For the odd
parity `q` this is the parity operator, and for the even parity `q` it is the identity. -/
def signOp (q : Parity) : Module.End K (J →₀ K) :=
  Finsupp.linearCombination K fun j => Finsupp.single j (Parity.koszulSign K q (ρ.par j))

/-- The sign operator for `q` multiplies the basis vector `j` by `(-1)^(q |j|)`. -/
theorem signOp_single (q : Parity) (j : J) (c : K) :
    ρ.signOp q (Finsupp.single j c) = Finsupp.single j (Parity.koszulSign K q (ρ.par j) * c) := by
  rw [signOp, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul, mul_comm]

/-- The sign operator for `q` multiplies the coordinate of the basis vector `j` by `(-1)^(q |j|)`. -/
theorem signOp_apply (q : Parity) (v : J →₀ K) (j : J) :
    ρ.signOp q v j = Parity.koszulSign K q (ρ.par j) * v j := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, Finsupp.add_apply, hu, hv, Finsupp.add_apply, mul_add]
  | single k c =>
    rw [signOp_single]
    by_cases h : k = j
    · subst h; simp
    · rw [Finsupp.single_eq_of_ne (Ne.symm h), Finsupp.single_eq_of_ne (Ne.symm h), mul_zero]

/-- The sign operator of the even parity is the identity. -/
theorem signOp_even (v : J →₀ K) : ρ.signOp .even v = v := by
  ext j
  rw [signOp_apply, Parity.koszulSign_even_left, one_mul]

/-- The product of the sign operators for `q` and `q'` is the sign operator for `q + q'`. -/
theorem signOp_signOp (q q' : Parity) (v : J →₀ K) : ρ.signOp q (ρ.signOp q' v) = ρ.signOp (q + q') v := by
  ext j
  rw [signOp_apply, signOp_apply, signOp_apply, Parity.koszulSign_add_left, mul_assoc]

/-- The square of a sign operator is the identity. -/
theorem signOp_self (q : Parity) (v : J →₀ K) : ρ.signOp q (ρ.signOp q v) = v := by
  rw [signOp_signOp, Parity.add_self, signOp_even]

/-- A matrix unit `E_ab` commutes with the sign operator for `q` up to the sign `(-1)^(q(|a|+|b|))`. -/
theorem op_signOp (x : I × I) (q : Parity) (v : J →₀ K) :
    ρ.op x (ρ.signOp q v) = Parity.koszulSign K q (p x.1 + p x.2) • ρ.signOp q (ρ.op x v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv, smul_add]
  | single j c =>
    ext i
    rw [signOp_single, op_single, op_single, Finsupp.smul_apply, Finsupp.smul_apply, signOp_apply, Finsupp.smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    by_cases h : ρ.act x j i = 0
    · rw [h, mul_zero, mul_zero, mul_zero, mul_zero]
    · have h1 := Parity.koszulSign_mul_self K q (p x.1 + p x.2)
      rw [ρ.act_par x j i (Finsupp.mem_support_iff.mpr h), Parity.koszulSign_add_right K q (p x.1 + p x.2)]
      linear_combination -(Parity.koszulSign K q (ρ.par j) * c * ρ.act x j i) * h1

/-- **Shift of the parities**: the same representation with the parities `|j| + q` of the basis vectors. -/
def shift (q : Parity) : GlRep K p J where
  par j := ρ.par j + q
  act := ρ.act
  act_par x j i hi := by rw [ρ.act_par x j i hi, Parity.add_assoc]
  act_lin := ρ.act_lin
  wt := ρ.wt
  act_diag := ρ.act_diag

/-- The operators of the matrix units do not change if the parities are shifted. -/
theorem shift_op (q : Parity) (x : I × I) : (ρ.shift q).op x = ρ.op x := rfl

/-- If the parities are shifted by `q`, the sign operator for `q'` changes by the sign `(-1)^(q'q)`. -/
theorem shift_signOp (q q' : Parity) (v : J →₀ K) :
    (ρ.shift q).signOp q' v = Parity.koszulSign K q' q • ρ.signOp q' v := by
  ext j
  rw [Finsupp.smul_apply, signOp_apply, signOp_apply, smul_eq_mul, shift, Parity.koszulSign_add_right]
  ring

/-! ### The supertranspose -/

/-- An identity for the signs in the supertranspose: `a(a + b) + b(b + d) = (a + b)(b + d) + a(a + d)` modulo two. -/
private theorem st_sign (a b d : Parity) : Parity.koszulSign K a (a + b) * Parity.koszulSign K b (b + d) =
    Parity.koszulSign K (a + b) (b + d) * Parity.koszulSign K a (a + d) := by
  cases a <;> cases b <;> cases d <;> simp [Parity.koszulSign]

/-- **The twist by the supertranspose**: the representation `E_ab ↦ -(-1)^(|a|(|a|+|b|)) E_ba` on the same space. The
parities of the basis vectors do not change, and the weights change the sign. -/
def twist : GlRep K p J where
  par := ρ.par
  act x j := -Parity.koszulSign K (p x.1) (p x.1 + p x.2) • ρ.act (x.2, x.1) j
  act_par x j i hi := by
    rw [ρ.act_par (x.2, x.1) j i (Finsupp.support_smul hi), Parity.add_comm (p x.2)]
  act_lin x y j := by
    obtain ⟨a, b⟩ := x
    obtain ⟨c, d⟩ := y
    have h1 := ρ.op_op (b, a) (d, c) (Finsupp.single j 1)
    have h2 : ∀ x : I × I, ∀ v : J →₀ K, Finsupp.linearCombination K
        (fun j => -Parity.koszulSign K (p x.1) (p x.1 + p x.2) • ρ.act (x.2, x.1) j) v =
        -Parity.koszulSign K (p x.1) (p x.1 + p x.2) • ρ.op (x.2, x.1) v := fun x v => by
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv, smul_add]
      | single k r => rw [Finsupp.linearCombination_single, op_single, smul_comm]
    have h3 : glSign K p (b, a) (d, c) = glSign K p (a, b) (c, d) := by
      unfold glSign
      dsimp only
      rw [Parity.add_comm (p b), Parity.add_comm (p d)]
    have h4 : ∀ x, ρ.op x (Finsupp.single j 1) = ρ.act x j := fun x => by rw [op_single, one_smul]
    -- the relation for `E_ab`, `E_cd` is the one for `E_ba`, `E_dc` with other signs
    rw [linComb_glBracket, h2, h2]
    dsimp only at h1 ⊢
    rw [h3, h4, h4] at h1
    simp only [h4] at h1
    rw [map_smul, map_smul, h1]
    change _ - glSign K p (a, b) (c, d) • _ = _
    have h5 := glSign_mul_self p (a, b) (c, d) (R := K)
    by_cases hbc : b = c <;> by_cases hda : d = a
    · subst hbc; subst hda
      simp only [ite_true]
      have e1 := st_sign (K := K) (p d) (p b) (p d)
      have e2 := st_sign (K := K) (p b) (p d) (p b)
      have e3 : glSign K p (d, b) (b, d) = Parity.koszulSign K (p d + p b) (p b + p d) := rfl
      have e4 : Parity.koszulSign K (p b + p d) (p d + p b) = Parity.koszulSign K (p d + p b) (p b + p d) :=
        Parity.koszulSign_comm K _ _
      rw [e4] at e2
      rw [e3] at h5 ⊢
      linear_combination (norm := module) (e1 • Parity.koszulSign K (p d + p b) (p b + p d) • ρ.act (d, d) j) -
        e2 • ρ.act (b, b) j + Parity.koszulSign K (p d) (p d + p d) • h5 • ρ.act (d, d) j
    · subst hbc
      simp only [ite_true, ite_eq_right hda, ite_eq_right (Ne.symm hda)]
      have e1 := st_sign (K := K) (p a) (p b) (p d)
      have e3 : glSign K p (a, b) (b, d) = Parity.koszulSign K (p a + p b) (p b + p d) := rfl
      rw [e3] at h5 ⊢
      linear_combination (norm := module) (e1 • Parity.koszulSign K (p a + p b) (p b + p d) • ρ.act (d, a) j) +
        Parity.koszulSign K (p a) (p a + p d) • h5 • ρ.act (d, a) j
    · subst hda
      simp only [ite_true, ite_eq_right hbc, ite_eq_right (Ne.symm hbc)]
      have e2 := st_sign (K := K) (p c) (p d) (p b)
      have e3 : glSign K p (d, b) (c, d) = Parity.koszulSign K (p c + p d) (p d + p b) := Parity.koszulSign_comm K _ _
      rw [e3] at h5 ⊢
      linear_combination (norm := module) -(e2 • ρ.act (b, c) j)
    · simp only [ite_eq_right hda, ite_eq_right (Ne.symm hda), ite_eq_right hbc, ite_eq_right (Ne.symm hbc)]
      module
  wt j i := -ρ.wt j i
  act_diag i j := by
    rw [Parity.add_self, Parity.koszulSign_even_right, ρ.act_diag, neg_one_smul, ← Finsupp.single_neg]
    push_cast
    rfl

/-- The operators of the twisted representation: `E_ab` acts by `-(-1)^(|a|(|a|+|b|)) E_ba`. -/
theorem twist_op (x : I × I) (v : J →₀ K) :
    ρ.twist.op x v = -Parity.koszulSign K (p x.1) (p x.1 + p x.2) • ρ.op (x.2, x.1) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv, smul_add]
  | single k r => rw [op_single, op_single, twist, smul_comm]

/-- The operator of `E_ab` in the twisted representation annihilates the same vectors as the operator of `E_ba` in the
representation. -/
theorem twist_op_eq_zero_iff {a b : I} {v : J →₀ K} : ρ.twist.op (a, b) v = 0 ↔ ρ.op (b, a) v = 0 := by
  rw [twist_op]
  constructor
  · intro h
    have h1 := congrArg (Parity.koszulSign K (p a) (p a + p b) • ·) h
    simp only [smul_smul, mul_neg, Parity.koszulSign_mul_self, smul_zero] at h1
    simpa using h1
  · intro h
    dsimp only
    rw [h, smul_zero]

/-- The twisted representation has the same invariant subspaces. -/
theorem isInvariant_twist {S : Submodule K (J →₀ K)} : ρ.twist.IsInvariant S ↔ ρ.IsInvariant S := by
  constructor
  · rintro h ⟨a, b⟩ v hv
    have h1 := S.smul_mem (-Parity.koszulSign K (p b) (p b + p a)) (h (b, a) v hv)
    rw [twist_op, smul_smul, neg_mul_neg, Parity.koszulSign_mul_self, one_smul] at h1
    exact h1
  · intro h x v hv
    rw [twist_op]
    exact S.smul_mem _ (h _ v hv)

/-- The twisted representation is irreducible if and only if the representation is irreducible. -/
theorem isIrreducible_twist : ρ.twist.IsIrreducible ↔ ρ.IsIrreducible := by
  simp only [IsIrreducible, isInvariant_twist]

/-- The twist of the twist differs from the representation by the sign of the odd matrix units: `E_ab` acts by
`(-1)^(|a|+|b|) E_ab`. (So the parity operator is an isomorphism of the two representations, see
`twist_twist_equivalent` in `Representations.ContravariantTypes`.) -/
theorem twist_twist_op (x : I × I) (v : J →₀ K) :
    ρ.twist.twist.op x v = Parity.koszulSign K (p x.1 + p x.2) .odd • ρ.op x v := by
  rw [twist_op, twist_op, smul_smul]
  congr 1
  dsimp only
  generalize p x.1 = a
  generalize p x.2 = b
  cases a <;> cases b <;> simp [Parity.koszulSign]

end GlRep

end VertexAlgebraTools
