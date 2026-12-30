module

public import VertexAlgebraTools.GeneralLinear.GradingsFromWeights
public import VertexAlgebraTools.Representations.Casimir
public import VertexAlgebraTools.WeylModules.Definition

/-!
# Representations of `𝔤𝔩(M|L)` as letters

Let `ρ` be a representation of `𝔤𝔩(M|L)` on the vector space with the basis `J`, where the basis vectors have integral
weights (`GlRep`, see `VertexAlgebraTools.Representations.Definition`). The operators `E_ab` of the matrix units are
`ρ.op (a, b)`.

* `GlRep.letters`: the basis vectors of `ρ` as letters `m_j` for the currents of `𝔤𝔩(M|L)` with the form
  `α str(xy) + β str(x) str(y)`. The operator products are `E_x(z) m_j(w) ~ (E_x m_j)(w)/(z - w)` and
  `m_i(z) m_j(w) ~ 0` (see `VertexAlgebraTools.WeylModules.Definition`). `GlRep.Ext ρ α β` is the affine vertex
  superalgebra with these letters.
* `GlRep.currents`, `GlRep.weight`: the currents in this algebra, and the conformal weights. All letters have the
  conformal weight one. If `J` is finite, then the algebra is graded with respect to the currents (`GlRep.graded`), so
  the theorems on graded actions of the currents hold for it.
* `GlRep.sugawara_letterMap`: on the letters the Sugawara operator of the currents is a multiple of the Casimir operator
  `C = ∑_{i,j} (-1)^{|j|} E_ij E_ji` of the representation (`GlRep.casimir`).

The Weyl modules of `VertexAlgebraTools.MultiplicitySpaces.IrreducibleWeylModules` are subspaces of these algebras.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.GlRep

open VertexSuperAlgebra LinearOPE
open GeneralLinear (gl glForm glCurrents diagWt Graded matrixUnitZeroMode wtSpace)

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
def currents : AffineCurrents (glForm K p α β) (ρ.Ext α β) := glCurrents (extend_inl_hasOPE (ρ.letters α β))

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

/-! ### The grading and the Sugawara operator -/

section Grading

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {p : I → Parity} {J : Type*}
  (ρ : GlRep K p J)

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

/-- **The Sugawara operator on the letters.** Let `Y` be the inverse of a multiple of the form `str(xy)`, so that
`Y(x, y) = c str(yx)`. Then the Sugawara operator of the currents is `c C` on the combinations of the letters, where `C`
is the Casimir operator. -/
theorem sugawara_letterMap (α β : K) {κ : InvariantForm (gl K p)} (Y : InverseForm κ) {c : K}
    (hY : ∀ a b, Y.Y a b = c * strForm p b a) (v : J →₀ K) :
    (ρ.currents α β).L Y (letterMap (ρ.letters α β) v) = c • letterMap (ρ.letters α β) (ρ.casimir v) := by
  rw [GeneralLinear.L_primary _ Y fun a n => ρ.currents_pos_letterMap α β a n v, casimir_apply]
  simp only [hY, matrixUnitZeroMode, currents_zero_letterMap]
  rw [sum_strForm]
  simp only [map_sum, map_smul]

end Grading

end VertexAlgebraTools.GlRep
