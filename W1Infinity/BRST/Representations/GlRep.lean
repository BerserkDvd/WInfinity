module

public import W1Infinity.BRST.GradedCurrents
public import W1Infinity.BRST.Weyl.Letters
public import W1Infinity.BRST.Representations.GlModule

import Mathlib.Algebra.CharP.Algebra

/-!
# Representations of `𝔤𝔩(M|L)` as letters, and the Casimir operator

Let `ρ` be a representation of `𝔤𝔩(M|L)` on the vector space with the basis `J`, where the basis vectors have integral
weights (`GlRep`, see `Representations/GlModule`). The operators `E_ab` of the matrix units are `ρ.op (a, b)`.

* `GlRep.letters`: the basis vectors of `ρ` as letters `m_j` for the currents of `𝔤𝔩(M|L)` with the form
  `α str(xy) + β str(x) str(y)`. The operator products are `E_x(z) m_j(w) ~ (E_x m_j)(w)/(z - w)` and
  `m_i(z) m_j(w) ~ 0` (see `Letters`). `GlRep.Ext ρ α β` is the affine vertex superalgebra with these letters.
* `GlRep.currents`, `GlRep.weight`: the currents in this algebra, and the conformal weights. All letters have the
  conformal weight one. If `J` is finite, then the algebra is graded with respect to the currents (`GlRep.graded`), so
  the theorems on graded actions of the currents hold for it.
* `GlRep.casimir`: the Casimir operator `C = ∑_{i,j} (-1)^{|j|} E_ij E_ji`. It commutes with the representation
  (`casimir_op`). On the letters the Sugawara operator of the currents is a multiple of `C` (`sugawara_letterMap`).
* `GlRep.exists_int_of_casimir`: over a field of characteristic zero, if `J` is finite, the eigenvalues of the Casimir
  operator are integers. So if the Casimir operator is multiplication by a number, then it is multiplication by an
  integer (`GlRep.exists_casimir_of_scalar`).
* `GlRep.IsIrreducible.exists_casimir`: **over such a field the Casimir operator is multiplication by an integer on an
  irreducible representation with a finite basis.** For the representations that are labelled by Young diagrams the
  integer is calculated in `Representations/CasimirType`.

*Proofs.* The zero modes of the currents act on the letters by `ρ`, so the statements on the Casimir operator follow
from the properties of the Sugawara operator `L` in the algebra with letters: `L` commutes with the zero modes of the
currents, and on vectors that are annihilated by the positive modes it is a multiple of `C`. A nonzero invariant
subspace of a representation with a finite basis contains a highest weight vector, and on this vector `C` is an integer
(`exists_highest` and `casimir_int` in `Cohomology/Irrational`). The eigenspaces of `C` are invariant. So every
eigenvalue is an integer, and for an irreducible representation there is only one eigenspace.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.GlRep

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open Cohomology (Currents Form Inverse)
open Cohomology.GlSuper (gl glForm glCurrents glInverse isShift_glForm diagWt Graded z wtSpace)

/-! ### Letters -/

section Letters

variable {K : Type*} [CommRing K] {I : Type*} [DecidableEq I] {p : I → Parity} {J : Type*}

/-- **The basis vectors of a representation of `𝔤𝔩(M|L)` as letters** for the currents with the form
`α str(xy) + β str(x) str(y)`. The zero modes of the currents act on the letters by the representation. The numbers
`α`, `β` do not enter in this action. -/
def letters (ρ : GlRep K p J) (α β : K) : LetterRep (glOPE p α β) J where
  par := ρ.par
  act := ρ.act
  act_par x j i hi := ρ.act_par x j i hi
  act_lin := ρ.act_lin

variable (ρ : GlRep K p J) (α β : K)

variable [Algebra ℚ K]

/-- **The affine vertex superalgebra with letters** that carry the representation `ρ`. -/
abbrev Ext : Type _ := ((glOPE p α β).extend (ρ.letters α β)).Voa

/-- The weights of the generators: the currents and the letters have the conformal weight one (two units of `1/2`). -/
def weight : Weight ((glOPE p α β).extend (ρ.letters α β)) :=
  (glWeight p α β).extend (ρ.letters α β) (fun _ => 2) fun _ _ _ _ => rfl

variable [Fintype I]

/-- **The currents of `𝔤𝔩(M|L)`** in the algebra with letters. -/
def currents : Currents (glForm K p α β) (ρ.Ext α β) := glCurrents (extend_inl_hasOPE (ρ.letters α β))

/-- The currents are generators of the algebra with letters. -/
theorem currents_X (a : I × I) :
    (ρ.currents α β).X a = Voa.gen ((glOPE p α β).extend (ρ.letters α β)) (.inl a) := rfl

/-- The products `X_a₍ₙ₎v` with a current are given by the operators of the corresponding generator. -/
theorem currents_prod (a : I × I) (n : ℤ) (v : ρ.Ext α β) :
    prod (𝕜 := K) n ((ρ.currents α β).X a) v = Voa.op ((glOPE p α β).extend (ρ.letters α β)) (.inl a) n v := by
  rw [currents_X, Voa.prod_gen]

/-- The positive modes of the currents annihilate the combinations of the letters. -/
theorem currents_pos_letterMap (a : I × I) (n : ℕ) (v : J →₀ K) :
    prod (𝕜 := K) ((n : ℤ) + 1) ((ρ.currents α β).X a) (letterMap (ρ.letters α β) v) = 0 := by
  rw [currents_prod]; exact op_letterMap_pos _ a (by omega) v

/-- The zero modes of the currents act on the combinations of the letters by the representation. -/
theorem currents_zero_letterMap (a : I × I) (v : J →₀ K) :
    prod (𝕜 := K) 0 ((ρ.currents α β).X a) (letterMap (ρ.letters α β) v) = letterMap (ρ.letters α β) (ρ.op a v) :=
  (ρ.currents_prod α β a 0 _).trans (op_letterMap_zero _ a v)

end Letters

/-! ### The grading and the Casimir operator -/

section Casimir

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {p : I → Parity} {J : Type*}
  (ρ : GlRep K p J)

/-- The zero modes `z` of the currents act on the combinations of the letters by the representation. -/
private theorem z_letterMap (α β : K) (a : I × I) (v : J →₀ K) : z (ρ.currents α β) a (letterMap (ρ.letters α β) v) =
    letterMap (ρ.letters α β) (ρ.op a v) := ρ.currents_zero_letterMap α β a v

/-- The currents have the conformal weight one. -/
theorem currents_mem_wtSpace (α β : K) (a : I × I) : (ρ.currents α β).X a ∈ (ρ.weight α β).wtSpace 2 :=
  (ρ.weight α β).mem_wtSpace.mpr ((ρ.weight α β).energy_gen (.inl a))

/-- **The algebra with letters is graded** with respect to the currents, if the basis `J` is finite. -/
def graded [Finite J] (α β : K) : Graded (ρ.currents α β) :=
  gradedOfHom (ρ.weight α β) rfl (by rintro (a | a) <;> exact Nat.zero_lt_two) (VertexAlgHom.id _)
    Function.surjective_id (ρ.weight α β).wtSpace (fun _ => (Submodule.map_id _).symm) (ρ.currents α β)
    (ρ.currents_mem_wtSpace α β) (fun i => Sum.elim (diagWt i) fun j => ρ.wt j i) (by
      rintro i (a | j)
      · exact (ρ.currents α β).diag i a
      · have h := ρ.currents_zero_letterMap α β (i, i) (Finsupp.single j 1)
        rw [op_single, one_smul, ρ.act_diag, ← mul_one ((ρ.wt j i : ℤ) : K), ← smul_eq_mul, ← Finsupp.smul_single,
          map_smul, letterMap_single] at h
        exact h)

/-- **The Casimir operator** `C = ∑_{i,j} (-1)^{|j|} E_ij E_ji`. -/
def casimir : Module.End K (J →₀ K) := ∑ i, ∑ j, sgn K (p j) • (ρ.op (i, j) * ρ.op (j, i))

omit [Algebra ℚ K] in
/-- The value of the Casimir operator on a vector. -/
theorem casimir_apply (v : J →₀ K) :
    ρ.casimir v = ∑ i, ∑ j, sgn K (p j) • ρ.op (i, j) (ρ.op (j, i) v) := by
  simp only [casimir, LinearMap.sum_apply, LinearMap.smul_apply, mul_apply_eq_comp]

omit [Algebra ℚ K] in
/-- A sum over all pairs of matrix units `E_a`, `E_b` with the coefficients `c str(E_b E_a)` is `c` times the sum over
the pairs `E_ij`, `E_ji` with the signs `(-1)^{|j|}`. -/
theorem sum_strForm {M : Type*} [AddCommGroup M] [Module K M] (c : K) (F : I × I → I × I → M) :
    ∑ a, ∑ b, (c * strForm p b a) • F a b = c • ∑ i, ∑ j, sgn K (p j) • F (i, j) (j, i) := by
  rw [Finset.smul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (j, i)]
  · simp only [strForm, and_self, ite_true, smul_smul]
  · intro b _ hb
    rw [strForm, ite_eq_right fun h => hb (Prod.ext h.2 h.1), mul_zero, zero_smul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- **The Sugawara operator on the letters.** Let `Y` be the inverse of a multiple of the form `str(xy)`, so that
`Y(x, y) = c str(yx)`. Then the Sugawara operator of the currents is `c C` on the combinations of the letters, where `C`
is the Casimir operator. -/
theorem sugawara_letterMap (α β : K) {κ : Form (gl K p)} (Y : Inverse κ) {c : K}
    (hY : ∀ a b, Y.Y a b = c * strForm p b a) (v : J →₀ K) :
    (ρ.currents α β).L Y (letterMap (ρ.letters α β) v) = c • letterMap (ρ.letters α β) (ρ.casimir v) := by
  rw [Cohomology.GlSuper.L_primary _ Y fun a n => ρ.currents_pos_letterMap α β a n v, casimir_apply]
  simp only [hY, z_letterMap]
  rw [sum_strForm]
  simp only [map_sum, map_smul]

/-- **The Casimir operator commutes with the representation.** -/
theorem casimir_op (x : I × I) (v : J →₀ K) : ρ.casimir (ρ.op x v) = ρ.op x (ρ.casimir v) := by
  have : CharZero K := algebraRat.charZero K
  have h2 : (2 * (1 : K))⁻¹ * (2 * 1) = 1 := inv_mul_cancel₀ (by norm_num)
  -- the Sugawara operator at the level one commutes with the zero modes
  have h := (ρ.currents (1 - sdim K p) 1).L_X (glInverse K p h2) (isShift_glForm K p 1) x 0
    (letterMap (ρ.letters _ _) v)
  rw [Int.cast_zero, zero_smul, sub_zero] at h
  have h3 := ρ.sugawara_letterMap (1 - sdim K p) 1 (glInverse K p h2) fun _ _ => rfl
  have h4 := ρ.currents_zero_letterMap (1 - sdim K p) 1 x
  rw [h4, h3, h3, map_smul, h4] at h
  exact letterMap_injective _ (glOPE_isLie p _ _) (smul_right_injective _ (left_ne_zero_of_mul_eq_one h2) h)

/-- The eigenspaces of the Casimir operator are invariant subspaces. -/
private theorem isInvariant_eigenspace_casimir (a : K) : ρ.IsInvariant (Module.End.eigenspace ρ.casimir a) :=
  fun x w hw => by
    rw [Module.End.mem_eigenspace_iff] at hw ⊢
    rw [casimir_op, hw, map_smul]

/-- If the basis `J` is finite, every nonzero invariant subspace contains an eigenvector of the Casimir operator with an
integral eigenvalue. -/
private theorem exists_casimir_eq [Finite J] {S : Submodule K (J →₀ K)} (hS : ρ.IsInvariant S) (h0 : S ≠ ⊥) :
    ∃ v ∈ S, v ≠ 0 ∧ ∃ c : ℤ, ρ.casimir v = (c : K) • v := by
  set F := letterMap (ρ.letters 0 0) with hF
  have hinj : Function.Injective F := letterMap_injective _ (glOPE_isLie p _ _)
  have : FiniteDimensional K (S.map F) := inferInstance
  -- an order of the indices
  obtain ⟨ht, hht⟩ : ∃ ht : I → ℤ, Function.Injective ht :=
    ⟨fun i => ((Fintype.equivFin I i : ℕ) : ℤ),
      Nat.cast_injective.comp (Fin.val_injective.comp (Fintype.equivFin I).injective)⟩
  -- a highest weight vector
  obtain ⟨_, ⟨v, hv, rfl⟩, hv0, ⟨l, hl⟩, hhw⟩ := Cohomology.GlSuper.exists_highest (ρ.currents 0 0) (ρ.graded 0 0).wt
    (P := S.map F) (fun h => h0 (Submodule.map_injective_of_injective hinj (h.trans (Submodule.map_bot F).symm))) (by
      rintro a _ ⟨v, hv, rfl⟩
      exact ⟨ρ.op a v, hS a v hv, (ρ.currents_zero_letterMap 0 0 a v).symm⟩) ht
  obtain ⟨c, hc⟩ := Cohomology.GlSuper.casimir_int (ρ.currents 0 0) hht hl hhw
  refine ⟨v, hv, fun h => hv0 (by rw [h, map_zero]), c, hinj ?_⟩
  rw [casimir_apply, map_smul, ← hc]
  simp only [map_sum, map_smul, hF, z_letterMap]

/-- **The eigenvalues of the Casimir operator are integers**, if the basis `J` is finite. -/
theorem exists_int_of_casimir [Finite J] {a : K} {v : J →₀ K} (hv : v ≠ 0) (h : ρ.casimir v = a • v) :
    ∃ c : ℤ, a = c := by
  -- the eigenspace contains an eigenvector with an integral eigenvalue
  obtain ⟨w, hw, hw0, c, hc⟩ := ρ.exists_casimir_eq (ρ.isInvariant_eigenspace_casimir a)
    (Submodule.ne_bot_iff _ |>.mpr ⟨v, Module.End.mem_eigenspace_iff.mpr h, hv⟩)
  refine ⟨c, sub_eq_zero.mp ((smul_eq_zero.mp ?_).resolve_right hw0)⟩
  rw [sub_smul, ← hc, Module.End.mem_eigenspace_iff.mp hw, sub_self]

/-- **If the Casimir operator is multiplication by a number, then it is multiplication by an integer**, for a finite
basis `J`. -/
theorem exists_casimir_of_scalar [Finite J] {a : K} (h : ∀ v, ρ.casimir v = a • v) :
    ∃ c : ℤ, ∀ v, ρ.casimir v = (c : K) • v := by
  rcases isEmpty_or_nonempty J with h0 | ⟨⟨j⟩⟩
  · exact ⟨0, fun v => by rw [Subsingleton.elim v 0, map_zero, smul_zero]⟩
  · obtain ⟨c, rfl⟩ := ρ.exists_int_of_casimir (Finsupp.single_ne_zero.mpr one_ne_zero) (h (Finsupp.single j 1))
    exact ⟨c, h⟩

variable {ρ} in
/-- On an irreducible representation the Casimir operator is multiplication by the number `c`, if it multiplies one
vector different from zero by `c`. -/
theorem IsIrreducible.casimir_eq_smul (h : ρ.IsIrreducible) {v : J →₀ K} (hv : v ≠ 0) {c : K}
    (hc : ρ.casimir v = c • v) (u : J →₀ K) : ρ.casimir u = c • u := by
  -- the eigenspace is invariant and not zero, so it is the whole space
  have h1 := (h.2 _ (ρ.isInvariant_eigenspace_casimir c)).resolve_left
    ((Submodule.ne_bot_iff _).mpr ⟨v, Module.End.mem_eigenspace_iff.mpr hc, hv⟩)
  exact Module.End.mem_eigenspace_iff.mp (h1 ▸ Submodule.mem_top)

variable {ρ} in
/-- **On an irreducible representation the Casimir operator is multiplication by an integer**, if the basis `J` is
finite. -/
theorem IsIrreducible.exists_casimir [Finite J] (h : ρ.IsIrreducible) :
    ∃ c : ℤ, ∀ v, ρ.casimir v = (c : K) • v := by
  have : Nonempty J := h.1
  obtain ⟨v, -, hv0, c, hc⟩ := ρ.exists_casimir_eq (S := ⊤) (fun _ _ _ => Submodule.mem_top) top_ne_bot
  exact ⟨c, h.casimir_eq_smul hv0 hc⟩

end Casimir

end W1Infinity.BRST.GlRep
