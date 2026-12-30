module

public import VertexAlgebraTools.OperatorProducts.AffineGlAndPairsBasis

/-!
# Representations of `𝔤𝔩(M|L)` with a weight basis

Let `I` be a set of indices with parities `p : I → Parity`. The Lie superalgebra `𝔤𝔩(I)` has the basis of the matrix
units `E_ab`, `a, b ∈ I`, with the parities `p a + p b`. If `I` has `M` even and `L` odd elements, this is `𝔤𝔩(M|L)`. In
the Lean statements the matrix unit `E_ab` is the pair `(a, b)`. In the defining representation it maps the basis vector
`e_b` to `e_a`.

A `GlRep K p J` is a representation of `𝔤𝔩(I)` on the space `J →₀ K` of the finite linear combinations of the elements
of a set `J`. The basis vectors `j ∈ J` are homogeneous, and they are weight vectors with integral weights:
`E_ii j = (wt j i) j`.

* `GlRep.op ρ x`: the operator of the matrix unit `x` on `J →₀ K`. `GlRep.op_op` is the commutation relation.
* `GlRep.restrict`: the representation of `𝔤𝔩(I')` for an injective map `I' → I`.
* `GlRep.IsIrreducible`: there are no invariant subspaces except zero and the whole space. Here invariant subspaces are
  not assumed to be sums of their even and odd parts. If the parity of the basis vectors is determined by their weights,
  this holds for every invariant subspace (`GlRep.IsBalanced.signOp_mem` in `Representations.Morphisms`).
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools


/-- **A representation of `𝔤𝔩(I)`** on the space with the basis `J`. All basis vectors are homogeneous, and they are
weight vectors with integral weights. The matrix unit `E_x`, `x = (a, b)`, maps the basis vector `j` to
`∑_i (act x j i) i`. -/
@[ext] structure GlRep (K : Type*) [CommRing K] {I : Type*} [DecidableEq I] (p : I → Parity) (J : Type*) where
  /-- The parity of a basis vector. -/
  par : J → Parity
  /-- The action of the matrix units on the basis vectors. -/
  act : I × I → J → J →₀ K
  /-- The matrix unit `E_ab` changes the parity by `p a + p b`. -/
  act_par : ∀ x j, ∀ i ∈ (act x j).support, par i = p x.1 + p x.2 + par j
  /-- The bracket `[E_x, E_y]` acts as the supercommutator of the operators of `E_x` and `E_y`. -/
  act_lin : ∀ x y j, Finsupp.linearCombination K (fun c => act c j) (glBracket p x y) =
    Finsupp.linearCombination K (act x) (act y j) - glSign K p x y • Finsupp.linearCombination K (act y) (act x j)
  /-- The weight of a basis vector. -/
  wt : J → I → ℤ
  /-- The diagonal matrix unit `E_ii` multiplies the basis vector `j` by its weight. -/
  act_diag : ∀ i j, act (i, i) j = Finsupp.single j (wt j i : K)

namespace GlRep

variable {K : Type*} [CommRing K] {I : Type*} [DecidableEq I] {p : I → Parity} {J : Type*} (ρ : GlRep K p J)

/-- **The operator of a matrix unit** on the space of the representation. It is the linear extension of the action on
the basis vectors. -/
def op (x : I × I) : Module.End K (J →₀ K) := Finsupp.linearCombination K (ρ.act x)

/-- The operator of a matrix unit on a multiple of a basis vector. -/
theorem op_single (x : I × I) (j : J) (c : K) : ρ.op x (Finsupp.single j c) = c • ρ.act x j :=
  Finsupp.linearCombination_single K c j

/-- **The commutation relation**: `E_x E_y = ± E_y E_x + [E_x, E_y]`, where the sign is negative if `E_x` and `E_y` are
odd. The bracket is written with its coordinates `glBracket p x y`. -/
theorem op_op' (x y : I × I) (v : J →₀ K) : ρ.op x (ρ.op y v) =
    glSign K p x y • ρ.op y (ρ.op x v) + Finsupp.linearCombination K (fun c => ρ.op c v) (glBracket p x y) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [Finsupp.linearCombination_apply]
  | add u v hu hv =>
    simp only [map_add, hu, hv, smul_add, Finsupp.linearCombination_apply, Finsupp.sum_add]
    abel
  | single j c =>
    have h := ρ.act_lin x y j
    have e : Finsupp.linearCombination K (fun z => ρ.op z (Finsupp.single j c)) (glBracket p x y) =
        c • Finsupp.linearCombination K (fun z => ρ.act z j) (glBracket p x y) := by
      simp only [op_single, Finsupp.linearCombination_apply, Finsupp.smul_sum, smul_comm c]
    rw [e, h, op_single, op_single, map_smul, map_smul, op, op, smul_sub, smul_comm c]
    abel

/-- **The commutation relation**: `E_ab E_cd = ± E_cd E_ab + δ_bc E_ad ∓ δ_da E_cb`. The lower signs hold if both matrix
units are odd. -/
theorem op_op (x y : I × I) (v : J →₀ K) : ρ.op x (ρ.op y v) = glSign K p x y • ρ.op y (ρ.op x v) +
    ((if x.2 = y.1 then ρ.op (x.1, y.2) v else 0) -
      glSign K p x y • if y.2 = x.1 then ρ.op (y.1, x.2) v else 0) := by
  rw [op_op', linComb_glBracket]
  rfl

/-- The operator of the diagonal matrix unit `E_ii` multiplies the coordinate of the basis vector `j` by `wt j i`. -/
theorem op_diag_apply (i : I) (v : J →₀ K) (j : J) : ρ.op (i, i) v j = ρ.wt j i * v j := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, Finsupp.add_apply, hu, hv, Finsupp.add_apply, mul_add]
  | single k c =>
    rw [op_single, act_diag, Finsupp.smul_apply, smul_eq_mul]
    by_cases h : k = j
    · subst h; simp [mul_comm]
    · rw [Finsupp.single_eq_of_ne (Ne.symm h), Finsupp.single_eq_of_ne (Ne.symm h), mul_zero, mul_zero]

/-- **Restriction of the index set.** The representation of `𝔤𝔩(I')` on the same space for an injective map
`e : I' → I`: the matrix unit `E_ab` acts by `E_{e(a) e(b)}`. -/
def restrict {I' : Type*} [DecidableEq I'] {e : I' → I} (he : Function.Injective e) : GlRep K (p ∘ e) J where
  par := ρ.par
  act x := ρ.act (e x.1, e x.2)
  act_par x := ρ.act_par (e x.1, e x.2)
  act_lin x y j := by
    refine Eq.trans ?_ (ρ.act_lin (e x.1, e x.2) (e y.1, e y.2) j)
    rw [linComb_glBracket, linComb_glBracket]
    simp only [he.eq_iff, Function.comp_apply]
  wt j i := ρ.wt j (e i)
  act_diag i := ρ.act_diag (e i)

/-- The matrix unit `E_ab` of `𝔤𝔩(I')` acts on the restricted representation by `E_{e(a) e(b)}`. -/
theorem restrict_op {I' : Type*} [DecidableEq I'] {e : I' → I} (he : Function.Injective e) (x : I' × I') :
    (ρ.restrict he).op x = ρ.op (e x.1, e x.2) := rfl

/-- A subspace is invariant if all matrix units map it to itself. -/
def IsInvariant (S : Submodule K (J →₀ K)) : Prop := ∀ x, ∀ v ∈ S, ρ.op x v ∈ S

/-- **Irreducible representations**: the basis is not empty, and zero and the whole space are the only invariant
subspaces. -/
def IsIrreducible : Prop := Nonempty J ∧ ∀ S : Submodule K (J →₀ K), ρ.IsInvariant S → S = ⊥ ∨ S = ⊤

end GlRep

end VertexAlgebraTools
