module

public import W1Infinity.Boxes.ModuleIsomorphisms
public import W1Infinity.BRST.LineOperators.Relabel.LineIndependence
public import W1Infinity.BRST.LineOperators.LineRepresentations

import W1Infinity.BRST.CornerQuotient
import W1Infinity.BRST.LineOperators.Weights.LineLevels
import W1Infinity.BRST.OneIndex

/-!
# The family of the line spaces

Let `Ψ` be irrational. The line spaces `matterLine Ψ ρ σ` for `N = M` and `hookLine q Ψ ρ σ` for `N = M + n`, `n ≥ 1`,
are modules of `W_{1+∞}`. They depend on a set of indices, on two representations `ρ`, `σ`, and on a homomorphism `φ`
from `W_{1+∞}` to a coset. This file chooses one line space for all numbers `M`, `L`, `n`, for every column `q`, and for
all Young diagrams `l`, `m`. The result is a family of modules to which the induction in `W1Infinity.Boxes.LineAssembly`
can be applied.

**The family.** The indices are `blockParity M L`, that is `M` even indices, followed by `L` odd indices. The first
representation is `contraRep _ l`, and the second one is `contraRep _ m`.

* `lineSpace₀ hΨ M L l m`: **the line space for `N = M`.** It is a module of the level `lineLevel₀ Ψ M L`, the level
  that belongs to the box `(L, M, M)`.
* `lineSpace hΨ n q M L l m`: **the line space for `N = M + n + 1` and the column `q ≤ n`.** It is a module of the level
  `lineLevel Ψ n M L`, the level that belongs to the box `(L, M, M + n + 1)`.
* `lineHom₀ hΨ M L`, `lineHom hΨ n q M L`: the homomorphisms from `W_{1+∞}` to the cosets that map `J`, `T`, `V` to the
  explicit fields (`isCosetHom_lineHom₀`, `lineHom_lowSpin`). They define the module structures.

The labels have to satisfy the hook conditions: `(M, L)` is not a cell of `m`, and `(M, L)` or `(M + n + 1, L)`,
respectively, is not a cell of `l`.

**Every line space belongs to the family, up to an isomorphism.**

* `isomorphicModules_lineSpace₀`: let `ρ` and `σ` be representations of the contravariant types `l` and `m` with finite
  bases, for any set of `M` even and `L` odd indices. Let `φ` be a homomorphism from `W_{1+∞}` to the coset that maps
  `J`, `T`, `V` to the explicit fields. Then the line space `matterLine Ψ ρ σ` is isomorphic to `lineSpace₀ hΨ M L l m`.
* `isomorphicModules_lineSpace`: the same statement for `hookLine q Ψ ρ σ`.
* `IsCosetHom.level_eq`, `Hook.level_eq_hookLevel`: the level of `W_{1+∞}` is determined by the values of `φ`, because
  the level is the coefficient in the operator product of `J` with itself.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra LinearOPE W1Inf
open W1Infinity.Algebra hiding invFact
open Hook (hookLine hookLineAct hookCoset hookField hookLevel hookBox rowParity NegAlgebra)

/-! ### The levels -/

section Levels

/-- **The level is determined by the image of `J`.** Let `φ` and `φ'` be homomorphisms from the algebras `W_{1+∞}` of
the levels `ψ` and `ψ'` to the same vertex algebra, whose vacuum is not zero, and suppose that `φ(J) = φ'(J)`. Then
`ψ = ψ'`, because `J(z)J(w) ~ ψ/(z - w)²`. -/
private theorem level_eq_of_map_J {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ ψ' : K} {A : Type*} [AddCommGroup A]
    [Module K A] [VertexAlgebra K A] (h0 : vac (𝕜 := K) (V := A) ≠ 0) {φ : VertexAlgHom K (W1Inf K ε₁ ε₂ ψ) A}
    {φ' : VertexAlgHom K (W1Inf K ε₁ ε₂ ψ') A} (h : φ (W1Inf.J ε₁ ε₂ ψ) = φ' (W1Inf.J ε₁ ε₂ ψ')) : ψ = ψ' := by
  have h1 := congrArg φ (current_one ε₁ ε₂ ψ)
  have h2 := congrArg φ' (current_one ε₁ ε₂ ψ')
  rw [VertexAlgHom.map_prod, map_smul, VertexAlgHom.map_vac] at h1 h2
  rw [h, h2] at h1
  exact (smul_left_injective K h0 h1).symm

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {p : I → Parity} {Ψ ψ : K}
  (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ)
include hΨ

/-- **The level for `N = M`.** Let `Ψ` be irrational. If there is a homomorphism from `W_{1+∞}` of the level `ψ` to the
coset that maps `J`, `T`, `V` to the explicit fields, then `ψ = -(M - L)/(Ψ(Ψ - 1))`. -/
theorem IsCosetHom.level_eq {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (cornerCoset p Ψ).carrier} (hφ : IsCosetHom φ) :
    ψ = -(sdim K p) / (Ψ * (Ψ - 1)) := by
  obtain ⟨φ', hφ', -⟩ := exists_cosetHom_ker p hΨ (linearIndependent_of_irrational hΨ) rfl
  exact level_eq_of_map_J (fun h => matter_vac_ne_zero Ψ p (congrArg Subtype.val h)) (hφ.1.trans hφ'.1.symm)

/-- **The level for `N = M + n`.** Let `Ψ` be irrational. If there is a homomorphism from `W_{1+∞}` of the level `ψ` to
the coset that maps `J`, `T`, `V` to the explicit fields, then `ψ = n/Ψ - (M - L)/(Ψ(Ψ - 1))`. -/
theorem Hook.level_eq_hookLevel {n : ℕ} {q : Fin n}
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p q Ψ).carrier}
    (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p q Ψ i) : ψ = hookLevel p n Ψ := by
  obtain ⟨φ', hφ', -⟩ := Hook.exists_hookHom p q hΨ (linearIndependent_of_irrational hΨ) rfl
  exact level_eq_of_map_J (fun h => (Hook.negOPE_isLie p q Ψ).vac_ne_zero (congrArg Subtype.val h))
    (Subtype.ext ((hφ 0).trans (hφ' 0).symm))

omit hΨ

/-- The box of the coset for `N = M`, for `M` even and `L` odd indices. -/
theorem cosetBox_blockParity (M L : ℕ) : cosetBox (blockParity M L) = ![L, M, M] := by
  rw [cosetBox, evenCount_blockParity, oddCount_blockParity]

/-- The box of the coset for `N = M + n`, for `M` even and `L` odd indices. -/
theorem hookBox_blockParity (M L n : ℕ) : hookBox (blockParity M L) n = ![L, M, M + n] := by
  rw [hookBox, evenCount_blockParity, oddCount_blockParity]

end Levels

/-! ### The family -/

section Family

variable {K : Type*} [Field K] [Algebra ℚ K] {Ψ : K}

/-- **The level for `N = M`**: the level of `W_{1+∞}` that belongs to the box `(L, M, M)`. For `Ψ ≠ 0, 1` it is the
number `-(M - L)/(Ψ(Ψ - 1))`. -/
def lineLevel₀ (Ψ : K) (M L : ℕ) : K := boxLevel 1 (-Ψ) ![L, M, M]

/-- **The level for `N = M + n + 1`**: the level of `W_{1+∞}` that belongs to the box `(L, M, M + n + 1)`. For
`Ψ ≠ 0, 1` it is the number `(n + 1)/Ψ - (M - L)/(Ψ(Ψ - 1))`. -/
def lineLevel (Ψ : K) (n M L : ℕ) : K := boxLevel 1 (-Ψ) ![L, M, M + (n + 1)]

variable (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ)

include hΨ in
/-- The level of the coset for `N = M` and an arbitrary set of `M` even and `L` odd indices belongs to the box
`(L, M, M)`. -/
theorem cosetLevel_eq_lineLevel₀ {I : Type*} [Fintype I] {p : I → Parity} {M L : ℕ} (hM : evenCount p = M)
    (hL : oddCount p = L) : -(sdim K p) / (Ψ * (Ψ - 1)) = lineLevel₀ Ψ M L := by
  subst hM hL
  exact eq_boxLevel (linearIndependent_of_irrational hΨ)
    (sigma₃_mul_level (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) rfl)

include hΨ in
/-- The level of the coset for `N = M + n + 1` and an arbitrary set of `M` even and `L` odd indices belongs to the box
`(L, M, M + n + 1)`. -/
theorem hookLevel_eq_lineLevel {I : Type*} [Fintype I] {p : I → Parity} {M L : ℕ} (hM : evenCount p = M)
    (hL : oddCount p = L) (n : ℕ) : hookLevel p (n + 1) Ψ = lineLevel Ψ n M L := by
  subst hM hL
  exact eq_boxLevel (linearIndependent_of_irrational hΨ)
    (Hook.sigma₃_mul_hookLevel p (n + 1) (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ))

/-- **The homomorphism from `W_{1+∞}` to the coset for `N = M`** with `M` even and `L` odd indices that maps `J`, `T`,
`V` to the explicit fields (`isCosetHom_lineHom₀`). -/
def lineHom₀ (M L : ℕ) : VertexAlgHom K (W1Inf K 1 (-Ψ) (lineLevel₀ Ψ M L)) (cornerCoset (blockParity M L) Ψ).carrier :=
  (exists_cosetHom_ker (blockParity M L) hΨ (linearIndependent_of_irrational hΨ)
    (cosetLevel_eq_lineLevel₀ hΨ (evenCount_blockParity M L) (oddCount_blockParity M L)).symm).choose

/-- The homomorphism `lineHom₀` maps `J`, `T`, `V` to the explicit fields. -/
theorem isCosetHom_lineHom₀ (M L : ℕ) : IsCosetHom (lineHom₀ hΨ M L) :=
  (exists_cosetHom_ker (blockParity M L) hΨ (linearIndependent_of_irrational hΨ)
    (cosetLevel_eq_lineLevel₀ hΨ (evenCount_blockParity M L) (oddCount_blockParity M L)).symm).choose_spec.1

/-- **The homomorphism from `W_{1+∞}` to the coset for `N = M + n + 1`** with `M` even and `L` odd indices in the column
`q` that maps `J`, `T`, `V` to the explicit fields (`lineHom_lowSpin`). -/
def lineHom (n : ℕ) (q : Fin (n + 1)) (M L : ℕ) :
    VertexAlgHom K (W1Inf K 1 (-Ψ) (lineLevel Ψ n M L)) (hookCoset (blockParity M L) q Ψ).carrier :=
  (Hook.exists_hookHom (blockParity M L) q hΨ (linearIndependent_of_irrational hΨ)
    (hookLevel_eq_lineLevel hΨ (evenCount_blockParity M L) (oddCount_blockParity M L) n).symm).choose

/-- The homomorphism `lineHom` maps `J`, `T`, `V` to the explicit fields. -/
theorem lineHom_lowSpin (n : ℕ) (q : Fin (n + 1)) (M L : ℕ) (i : Fin 3) :
    (lineHom hΨ n q M L (W1Inf.lowSpin 1 (-Ψ) (lineLevel Ψ n M L) i)).1 = hookField (blockParity M L) q Ψ i :=
  (Hook.exists_hookHom (blockParity M L) q hΨ (linearIndependent_of_irrational hΨ)
    (hookLevel_eq_lineLevel hΨ (evenCount_blockParity M L) (oddCount_blockParity M L) n).symm).choose_spec.1 i

/-- **The line space for `N = M`** with the labels `l` and `m`: the space `matterLine Ψ ρ σ` for `M` even and `L` odd
indices and for the chosen representations `ρ`, `σ` of `𝔤𝔩(M|L)` of the contravariant types `l` and `m`. The first
argument says that `Ψ` is irrational. The space does not depend on it, but it is needed for the action of `W_{1+∞}`. -/
def lineSpace₀ (_ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) (M L : ℕ) (l m : YoungDiagram) : Type _ :=
  matterLine Ψ (contraRep K (blockParity M L) l) (contraRep K (blockParity M L) m)

/-- **The line space for `N = M + n + 1` and the column `q`** with the labels `l` and `m`: the space `hookLine q Ψ ρ σ`
for `M` even and `L` odd indices and for the chosen representations `ρ` of `𝔤𝔩(M+n+1|L)` of the contravariant type `l`
and `σ` of `𝔤𝔩(M|L)` of the contravariant type `m`. The first argument says that `Ψ` is irrational, as for
`lineSpace₀`. -/
def lineSpace (_ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) (n : ℕ) (q : Fin (n + 1)) (M L : ℕ) (l m : YoungDiagram) : Type _ :=
  hookLine q Ψ (contraRep K (rowParity (n := n + 1) (blockParity M L)) l) (contraRep K (blockParity M L) m)

variable (M L : ℕ) (l m : YoungDiagram) (n : ℕ) (q : Fin (n + 1))

/-- The addition on the line space for `N = M`. -/
instance : AddCommGroup (lineSpace₀ hΨ M L l m) := inferInstanceAs (AddCommGroup (matterLine Ψ _ _))

/-- The multiplication with scalars on the line space for `N = M`. -/
instance : Module K (lineSpace₀ hΨ M L l m) := inferInstanceAs (Module K (matterLine Ψ _ _))

/-- **The line space for `N = M` is a module of `W_{1+∞}`** through the homomorphism `lineHom₀` to the coset. -/
instance : VertexModule K (W1Inf K 1 (-Ψ) (lineLevel₀ Ψ M L)) (lineSpace₀ hΨ M L l m) :=
  matterLineAct (contraRep K (blockParity M L) l) (contraRep K (blockParity M L) m) (lineHom₀ hΨ M L)

/-- The addition on the line space for `N = M + n + 1`. -/
instance : AddCommGroup (lineSpace hΨ n q M L l m) := inferInstanceAs (AddCommGroup (hookLine q Ψ _ _))

/-- The multiplication with scalars on the line space for `N = M + n + 1`. -/
instance : Module K (lineSpace hΨ n q M L l m) := inferInstanceAs (Module K (hookLine q Ψ _ _))

/-- **The line space for `N = M + n + 1` is a module of `W_{1+∞}`** through the homomorphism `lineHom` to the coset. -/
instance : VertexModule K (W1Inf K 1 (-Ψ) (lineLevel Ψ n M L)) (lineSpace hΨ n q M L l m) :=
  hookLineAct (contraRep K (rowParity (n := n + 1) (blockParity M L)) l) (lineHom hΨ n q M L)
    (contraRep K (blockParity M L) m)

end Family

/-! ### Every line space belongs to the family -/

section Isomorphisms

variable {K : Type*} [Field K] [Algebra ℚ K] {Ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) {M L : ℕ}
  {l m : YoungDiagram} {I J J' : Type*} [Fintype I] [DecidableEq I] [Finite J'] {p : I → Parity} {ψ : K}

/-- **The line spaces for `N = M`.** Let `ρ` and `σ` be representations of the contravariant types `l` and `m`, for a
set of `M` even and `L` odd indices, and let `φ` be the homomorphism from `W_{1+∞}` to the coset that maps `J`, `T`, `V`
to the explicit fields. Then the line space `matterLine Ψ ρ σ`, on which `W_{1+∞}` acts through `φ`, is isomorphic to
the member `lineSpace₀ hΨ M L l m` of the family. -/
theorem isomorphicModules_lineSpace₀ (hM : evenCount p = M) (hL : oddCount p = L) {ρ : GlRep K p J} {σ : GlRep K p J'}
    (hρ : ρ.IsContravariant l) (hσ : σ.IsContravariant m)
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (cornerCoset p Ψ).carrier} (hφ : IsCosetHom φ) :
    letI := matterLineAct ρ σ φ
    IsomorphicModules 1 (-Ψ) ψ (lineLevel₀ Ψ M L) (matterLine Ψ ρ σ) (lineSpace₀ hΨ M L l m) := by
  obtain rfl : ψ = lineLevel₀ Ψ M L := (hφ.level_eq hΨ).trans (cosetLevel_eq_lineLevel₀ hΨ hM hL)
  subst hM hL
  obtain ⟨E, hE⟩ := exists_matterLine_equiv (evenCount_blockParity _ _).symm (oddCount_blockParity _ _).symm hρ
    (isContravariant_contraRep K (inHook_blockParity.mpr hρ.notMem)) hσ
    (isContravariant_contraRep K (inHook_blockParity.mpr hσ.notMem)) hφ (isCosetHom_lineHom₀ hΨ _ _)
  let := matterLineAct ρ σ φ
  exact .of_isHom (A := lineSpace₀ hΨ (evenCount p) (oddCount p) l m) (E := E) hE

/-- **The line spaces for `N = M + n + 1`.** Let `ρ` be a representation of `𝔤𝔩(M+n+1|L)` of the contravariant type `l`,
and `σ` a representation of `𝔤𝔩(M|L)` of the contravariant type `m`, for a set of `M` even and `L` odd indices. Let `φ`
be the homomorphism from `W_{1+∞}` to the coset that maps `J`, `T`, `V` to the explicit fields. Then the line space
`hookLine q Ψ ρ σ`, on which `W_{1+∞}` acts through `φ`, is isomorphic to the member `lineSpace hΨ n q M L l m` of the
family. -/
theorem isomorphicModules_lineSpace {n : ℕ} {q : Fin (n + 1)} (hM : evenCount p = M) (hL : oddCount p = L)
    {ρ : GlRep K (rowParity (n := n + 1) p) J} {σ : GlRep K p J'} (hρ : ρ.IsContravariant l) (hσ : σ.IsContravariant m)
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p q Ψ).carrier}
    (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p q Ψ i) :
    letI := hookLineAct ρ φ σ
    IsomorphicModules 1 (-Ψ) ψ (lineLevel Ψ n M L) (hookLine q Ψ ρ σ) (lineSpace hΨ n q M L l m) := by
  obtain rfl : ψ = lineLevel Ψ n M L := (Hook.level_eq_hookLevel hΨ hφ).trans (hookLevel_eq_lineLevel hΨ hM hL n)
  subst hM hL
  have hl : (evenCount p + (n + 1), oddCount p) ∉ l := hρ.notMem_rows
  obtain ⟨E, hE⟩ := Hook.exists_hookLine_equiv (evenCount_blockParity _ _).symm (oddCount_blockParity _ _).symm hρ
    (isContravariant_contraRep K (inHook_rowParity.mpr hl)) hσ
    (isContravariant_contraRep K (inHook_blockParity.mpr hσ.notMem)) hφ (lineHom_lowSpin hΨ n q _ _)
  let := hookLineAct ρ φ σ
  exact .of_isHom (A := lineSpace hΨ n q (evenCount p) (oddCount p) l m) (E := E) hE

end Isomorphisms

end W1Infinity.BRST
