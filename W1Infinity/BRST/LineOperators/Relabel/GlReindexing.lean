module

public import W1Infinity.BRST.Representations.GlRelabel
public import W1Infinity.BRST.LineOperators.Relabel.Reindexing

/-!
# The currents of `𝔤𝔩(M|L)` and the free pairs with other names for the indices

Let `e : I' ≃ I` be a bijection of two sets of indices that respects the parities, `p'(a) = p(e(a))`. Then the lists of
operator products that belong to the two sets of indices are the same up to the names of the generators
(`LinearOPE.IsReindexing`), and the vertex superalgebras are isomorphic (`LinearOPE.IsReindexing.hom`).

* `isReindexing_glOPE`: the currents of `𝔤𝔩(M|L)` for the form `α str(xy) + β str(x) str(y)`. The numbers `α` and `β`
  are the same for both sets of indices. `isReindexing_level` is the statement for the level `Ψ`.
* `isReindexing_pairOPE`: the free pairs `x_a`, `y_a`.
* `glBracket_comp_equiv`, `strForm_comp_equiv`, `strace_comp_equiv`: the structure constants, the supertrace form and
  the supertrace have the same values on the corresponding matrix units.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE

variable {R I I' : Type*} [CommRing R] [DecidableEq I] [DecidableEq I'] {p : I → Parity} {p' : I' → Parity}
  (e : I' ≃ I) (hp : ∀ a, p' a = p (e a))
include hp

/-- The structure constants of `𝔤𝔩(I')` for the matrix units `E_ab` are those of `𝔤𝔩(I)` for the matrix units
`E_{e(a) e(b)}`. -/
theorem glBracket_comp_equiv (x y z : I' × I') :
    glBracket (R := R) p' x y z = glBracket p (e x.1, e x.2) (e y.1, e y.2) (e z.1, e z.2) := by
  have h : ∀ a b c d : I', (if a = b then Finsupp.single (c, d) (1 : R) else 0) z =
      (if e a = e b then Finsupp.single (e c, e d) (1 : R) else 0) (e z.1, e z.2) := fun a b c d => by
    simp only [e.injective.eq_iff]
    split_ifs
    · simp only [Finsupp.single_apply, Prod.ext_iff, e.injective.eq_iff]
    · rfl
  rw [glBracket, glBracket, Finsupp.sub_apply, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.smul_apply, h, h, hp, hp,
    hp, hp]

/-- The supertrace form `str(xy)` has the same values on the corresponding matrix units. -/
theorem strForm_comp_equiv (x y : I' × I') :
    (strForm p' x y : R) = strForm p (e x.1, e x.2) (e y.1, e y.2) := by
  simp only [strForm, e.injective.eq_iff, hp]

/-- The supertrace has the same values on the corresponding matrix units. -/
theorem strace_comp_equiv (x : I' × I') : (strace p' x : R) = strace p (e x.1, e x.2) := by
  simp only [strace, e.injective.eq_iff, hp]

/-- **The currents of `𝔤𝔩(I')` and of `𝔤𝔩(I)`** for the form `α str(xy) + β str(x) str(y)`, with the same numbers `α`
and `β`, have the same operator products. The current of `E_ab` corresponds to the current of `E_{e(a) e(b)}`. -/
theorem isReindexing_glOPE {α α' β : R} (hα : α' = α) :
    IsReindexing (glOPE p' α' β) (glOPE p α β) (e.prodCongr e) where
  par x := by
    change p' x.1 + p' x.2 = p (e x.1) + p (e x.2)
    rw [hp, hp]
  lin := glBracket_comp_equiv e hp
  simple _ _ := rfl
  double x y := by
    change α' * strForm p' x y + β * (strace p' x * strace p' y) = _
    rw [strForm_comp_equiv e hp, strace_comp_equiv e hp, strace_comp_equiv e hp, hα]
    rfl

/-- **The currents of `𝔤𝔩(I')` and of `𝔤𝔩(I)` of the level `Ψ`** have the same operator products. Here `β = 1`, and `α`
is `Ψ` minus the superdimension, which is the same for both sets of indices. -/
theorem isReindexing_level [Fintype I] [Fintype I'] (Ψ : R) :
    IsReindexing (glOPE p' (Ψ - sdim R p') 1) (glOPE p (Ψ - sdim R p) 1) (e.prodCongr e) :=
  isReindexing_glOPE e hp (by rw [sdim_comp_equiv R e hp])

/-- **The free pairs** `x_a`, `y_a` for the two sets of indices have the same operator products. -/
theorem isReindexing_pairOPE : IsReindexing (pairOPE R p') (pairOPE R p) (e.sumCongr e) where
  par := by rintro (a | a) <;> exact hp a
  lin _ _ _ := rfl
  simple := by rintro (a | a) (b | b) <;> simp [pairOPE, hp]
  double _ _ := rfl

end W1Infinity.BRST
