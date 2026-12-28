module

public import W1Infinity.BRST.Corner
public import W1Infinity.BRST.Hook.Basic
public import W1Infinity.BRST.Representations.GlConstructions
public import W1Infinity.BRST.Representations.GlOrders
public import W1Infinity.BRST.Representations.YoungHooks

import Mathlib.Algebra.CharP.Algebra
import W1Infinity.BRST.Representations.GlExistence
import W1Infinity.BRST.Representations.GlPairing
import W1Infinity.BRST.LineOperators.Weights.LineLevels

/-!
# Representations for given Young diagrams

The labels of the line operators are Young diagrams. The definition of the modules needs representations of the Lie
superalgebras `𝔤𝔩(M|L)`. This file chooses, for every finite set of indices with the parities `p` and for every Young
diagram `l`, two irreducible representations with finite bases.

* `coRep K p l`: a representation of covariant type `l` (`isCovariant_coRep`). Up to a change of all parities it is
  isomorphic to a submodule of the tensor power with `|l|` factors of the defining representation
  (`GlRep.IsCovariant.exists_hom_tensorPower`).
* `contraRep K p l`: the dual representation of `coRep K p l`. It is of contravariant type `l`
  (`isContravariant_contraRep`), so it is, up to a change of all parities, isomorphic to a submodule of the tensor power
  with `|l|` factors of the dual of the defining representation.

Such representations exist if and only if `l` belongs to the hook of `𝔤𝔩(M|L)` (`InHook p l`), that is, if `l` does not
contain the cell (row `M`, column `L`), counted from zero. For all other `l` the definitions give some irreducible
representation that has nothing to do with `l`. Two representations of the same type are isomorphic up to a change of
the parities (`GlRep.IsCovariant.exists_equivalent`), so the modules of the line operators do not depend on the choice
(`LineIndependence`, `LineChoices`).

For every pair of numbers `M`, `L` there is the list `blockParity M L` of `M` even and `L` odd indices. The conditions
on the labels are explicit in this case.

* `inHook_blockParity`: `l` belongs to the hook of `𝔤𝔩(M|L)` if and only if `(M, L)` is not a cell of `l`.
* `inHook_rowParity`: `l` belongs to the hook of `𝔤𝔩(M+n|L)`, with `n` additional even rows, if and only if `(M + n, L)`
  is not a cell of `l`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA LinearOPE

universe u

/-! ### The hooks -/

/-- The Young diagram `l` belongs to the hook of `𝔤𝔩(M|L)` if and only if `(M, L)` is not a cell of `l`. Here `M` and
`L` are the numbers of the even and odd indices. -/
theorem inHook_iff {I : Type*} [Fintype I] {p : I → Parity} {l : YoungDiagram} :
    InHook p l ↔ (evenCount p, oddCount p) ∉ l := Iff.rfl

/-- **The hook of `𝔤𝔩(M|L)`**: the Young diagram `l` belongs to it if and only if `(M, L)` is not a cell of `l`. -/
theorem inHook_blockParity {M L : ℕ} {l : YoungDiagram} : InHook (blockParity M L) l ↔ (M, L) ∉ l := by
  rw [inHook_iff, evenCount_blockParity, oddCount_blockParity]

/-- **The hook of `𝔤𝔩(M+n|L)`**, where the additional `n` indices are the rows of the block of the Drinfeld–Sokolov
reduction: the Young diagram `l` belongs to it if and only if `(M + n, L)` is not a cell of `l`. -/
theorem inHook_rowParity {M L n : ℕ} {l : YoungDiagram} :
    InHook (Hook.rowParity (n := n) (blockParity M L)) l ↔ (M + n, L) ∉ l := by
  rw [inHook_iff, (count_rowParity _ n).1, (count_rowParity _ n).2, evenCount_blockParity, oddCount_blockParity]

/-! ### The representations -/

variable (K : Type*) [Field K] [Algebra ℚ K] {I : Type u} [DecidableEq I] [Fintype I] (p : I → Parity)
  (l : YoungDiagram)

/-- For every Young diagram `l` there is an irreducible representation of `𝔤𝔩(M|L)` with a finite basis that is of
covariant type `l`, if `l` belongs to the hook. For the other diagrams one can take the trivial representation. -/
theorem exists_coRep : ∃ (d : ℕ) (μ : GlRep K p (Fin d)), μ.IsIrreducible ∧ (InHook p l → μ.IsCovariant l) := by
  have : CharZero K := algebraRat.charZero K
  by_cases hl : InHook p l
  · obtain ⟨d, μ, hμ⟩ := GlRep.exists_isCovariant K hl
    exact ⟨d, μ, hμ.1, fun _ => hμ⟩
  · obtain ⟨d, μ, hμ⟩ := GlRep.exists_isCovariant K (p := p) (l := ⊥) (YoungDiagram.notMem_bot _)
    exact ⟨d, μ, hμ.1, fun h => absurd h hl⟩

/-- The dimension of the representations `coRep K p l` and `contraRep K p l`. -/
def coRepDim : ℕ := (exists_coRep K p l).choose

/-- **The representation of covariant type `l`** of `𝔤𝔩(M|L)`, where `p` are the parities of the indices. It is
irreducible, with a finite basis. Up to a change of all parities it is isomorphic to a submodule of a tensor power of
the defining representation. The Young diagram `l` has to belong to the hook of `𝔤𝔩(M|L)`. For all other `l` this is an
irreducible representation without any relation to `l`. -/
def coRep : GlRep K p (Fin (coRepDim K p l)) := (exists_coRep K p l).choose_spec.choose

/-- **The representation of contravariant type `l`** of `𝔤𝔩(M|L)`, where `p` are the parities of the indices: the dual
representation of `coRep K p l`. Up to a change of all parities it is isomorphic to a submodule of a tensor power of the
dual of the defining representation. The Young diagram `l` has to belong to the hook of `𝔤𝔩(M|L)`. -/
def contraRep : GlRep K p (Fin (coRepDim K p l)) := (coRep K p l).dual

/-- The representation `coRep K p l` is irreducible, for every Young diagram `l`, also if `l` does not belong to the
hook. -/
theorem isIrreducible_coRep : (coRep K p l).IsIrreducible := (exists_coRep K p l).choose_spec.choose_spec.1

variable {p l}

/-- **The type of `coRep`.** If the Young diagram `l` belongs to the hook, then the representation `coRep K p l` is of
covariant type `l`. -/
theorem isCovariant_coRep (hl : InHook p l) : (coRep K p l).IsCovariant l :=
  (exists_coRep K p l).choose_spec.choose_spec.2 hl

/-- **The type of `contraRep`**: if the Young diagram `l` belongs to the hook, then `contraRep K p l` is of
contravariant type `l`. -/
theorem isContravariant_contraRep (hl : InHook p l) : (contraRep K p l).IsContravariant l :=
  have : CharZero K := algebraRat.charZero K
  (isCovariant_coRep K hl).dual

end W1Infinity.BRST
