module

public import W1Infinity.BRST.LineOperators.CornerLines
public import W1Infinity.BRST.LineOperators.CornerPlanePartitions

/-!
# Properties of the modules of the line operators of `Y_{L,M,N}[Ψ]`

Let `K` be a field that contains `ℚ`, let `Ψ ∈ K` be irrational, that is, not a rational number, and let `L`, `M`, `N`
be arbitrary natural numbers. Let `l` and `m` be Young diagrams with `(N, L) ∉ l` and `(M, L) ∉ m`, where the cells are
the pairs (row, column), counted from zero. This file contains the properties of the module `brstLine L M N Ψ l m 0` of
the algebra `Y_{L,M,N}[Ψ]` that belongs to the line operators with the labels `l` and `m`. They are formulated for the
algebra `Y_{L,M,N}[Ψ]` itself, with its conformal vector `brstVirasoro` and its fields `J`, `T`, `V` (`brstField`).
Let `L₀` be the zero mode of the conformal vector (`brstLineEnergy`).

* **The character.** The module has a basis that is labelled by the plane partitions `T` with the asymptotic Young
  diagrams `(∅, l, mᵗ)` that do not contain the box `(L, M, N)`. The operator `L₀` acts on the basis vector of `T` by
  the number `h + |T|`, where `|T|` is the number of the boxes outside of the legs (`exists_basis_brstLine`). So the
  module is the sum of the eigenspaces of `L₀` for the numbers `h + d`, `d = 0, 1, 2, …` (`iSup_eigenspace_brstLine`),
  and the dimension of the eigenspace for `h + d` is the number of these plane partitions with `|T| = d`
  (`finrank_eigenspace_brstLine`).
* **The lowest conformal weight** is `h = brstLineWeight L M N Ψ l m`. This is an explicit formula. It agrees with the
  conformal weight of the legs (`legsWeight_eq_brstLineWeight`).
* **The lowest vector.** The vector of the conformal weight `h` is unique up to a factor, and it generates the module
  (`exists_generator_brstLine`).
* **The charge.** The zero mode of the current `J` acts by the number `|l|/Ψ + |m|/(1 - Ψ)` (`brstLineCharge`,
  `act_brstField_zero`).
* **Irreducibility.** The module is irreducible if and only if one of the numbers `L`, `M`, `N` is zero, or
  `(N - 1, L - 1)` is a cell of `l`, or `(M - 1, L - 1)` is a cell of `m` (`isIrreducible_brstLine_iff`).
* **Classification.** Different labels give modules that are not isomorphic (`exists_brstLine_equiv_iff`). Every module
  of `Y_{L,M,N}[Ψ]` that is, as a module of `W_{1+∞}`, a module of plane partitions for the legs `(∅, l, mᵗ)` and the
  box `(L, M, N)` is isomorphic to `brstLine L M N Ψ l m 0` (`exists_brstLine_equiv`).
* **The trivial labels.** For `l = m = ∅` the module is the algebra `Y_{L,M,N}[Ψ]` itself, on which the algebra acts by
  its products (`exists_brstLine_bot_equiv`).

*Proof.* By the structure theorem `isPlanePartitionModule_brstLine` the module is a module of plane partitions of
`Y_{L,M,N}[Ψ]` with the legs `(∅, l, mᵗ)` (`isCornerPlanePartitionModule_brstLine`). The statements are special cases of
the theorems on such modules for arbitrary legs `(ν, l, mᵗ)`, which are in `CornerPlanePartitions`. The formulas for the
conformal weight and for the charge are the general formulas for `ν = ∅` (`brstCornerWeight_bot`,
`brstCornerCharge_bot`). For the last statement one uses that the algebra `Y_{L,M,N}[Ψ]` itself is the module of plane
partitions for the empty legs (`isCornerPlanePartitionModule_adjoint`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open VertexAlgebraTools VertexSuperAlgebra GeneratingFunctions W1Infinity.W1Inf Hook

universe u

/-! ### The formulas for the conformal weight and for the charge -/

section Weight

/-- **The lowest conformal weight** of the module of the line operators of `Y_{L,M,N}[Ψ]` with the labels `l` and `m`,
for `Ψ ≠ 0, 1`:

    h = ∑_{(r,s) ∈ l} ((1 + M - N)/2 + r + ((N - L)/2 + s - r)/Ψ)
      + ∑_{(r,s) ∈ m} ((1 + N - M)/2 + r + ((M - L)/2 + s - r)/(1 - Ψ) - l'_s),

where `l'_s` is the length of the column `s` of `l`. The terms with `1/Ψ` and `1/(1 - Ψ)` are the conformal weights of
the two Weyl modules, that is, the values of the Casimir operators of the representations of `𝔤𝔩(N|L)` and `𝔤𝔩(M|L)`,
divided by `2Ψ` and by `2(1 - Ψ)` (`GlRep.IsContravariant.casimir_apply`, `GlRep.IsCovariant.casimir_apply`). -/
def brstLineWeight {K : Type*} [Field K] (L M N : ℕ) (Ψ : K) (l m : YoungDiagram) : K :=
  ∑ x ∈ l.cells, (((1 : K) + M - N) / 2 + x.1 + ((N - L) / 2 + x.2 - x.1) / Ψ) +
    ∑ x ∈ m.cells, (((1 : K) + N - M) / 2 + x.1 + ((M - L) / 2 + x.2 - x.1) / (1 - Ψ) - l.colLen x.2)

/-- **The charge** of the module of the line operators with the labels `l` and `m`, for `Ψ ≠ 0, 1`: the number
`|l|/Ψ + |m|/(1 - Ψ)`, by which the zero mode of the current `J` acts. Here `|l|` and `|m|` are the numbers of the
cells. -/
def brstLineCharge {K : Type*} [Field K] (Ψ : K) (l m : YoungDiagram) : K := l.card / Ψ + m.card / (1 - Ψ)

variable {K : Type*} [Field K] {Ψ : K}

/-- For the empty first diagram the conformal weight of the legs `(ν, l, mᵗ)` is the number `brstLineWeight`. -/
theorem brstCornerWeight_bot (L M N : ℕ) (Ψ : K) (l m : YoungDiagram) :
    brstCornerWeight L M N Ψ ⊥ l m = brstLineWeight L M N Ψ l m := by
  simp only [brstCornerWeight, brstLineWeight, legsOverlap_eq_sum, YoungDiagram.cells_bot, Finset.sum_empty, zero_add,
    colLen_bot, rowLen_bot, Finset.sum_const_zero, Nat.zero_max]
  rw [add_sub_assoc, Nat.cast_sum, ← Finset.sum_sub_distrib]

/-- For the empty first diagram the charge of the legs `(ν, l, mᵗ)` is the number `brstLineCharge`. -/
theorem brstCornerCharge_bot (Ψ : K) (l m : YoungDiagram) : brstCornerCharge Ψ ⊥ l m = brstLineCharge Ψ l m := by
  rw [brstCornerCharge, brstLineCharge, YoungDiagram.card, YoungDiagram.cells_bot, Finset.card_empty, Nat.cast_zero,
    _root_.neg_zero, zero_add]

/-- **The conformal weight of the legs** `(∅, l, mᵗ)` at the level of the box `(L, M, N)`, for the parameters
`(1, -Ψ, Ψ - 1)`, is the number `brstLineWeight L M N Ψ l m`. -/
theorem legsWeight_eq_brstLineWeight (h20 : (2 : K) ≠ 0) (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1) (L M N : ℕ) (l m : YoungDiagram) :
    legsWeight 1 (-Ψ) (brstLevel L M N Ψ) ![⊥, l, m.transpose] = brstLineWeight L M N Ψ l m :=
  (legsWeight_eq_brstCornerWeight h20 h0 h1 L M N ⊥ l m).trans (brstCornerWeight_bot L M N Ψ l m)

/-- **The charge of the legs** `(∅, l, mᵗ)` for the parameters `(1, -Ψ, Ψ - 1)` is the number `|l|/Ψ + |m|/(1 - Ψ)`. -/
theorem legsCharge_eq_brstLineCharge (Ψ : K) (l m : YoungDiagram) :
    legsCharge 1 (-Ψ) ![⊥, l, m.transpose] = brstLineCharge Ψ l m :=
  (legsCharge_eq_brstCornerCharge Ψ ⊥ l m).trans (brstCornerCharge_bot Ψ l m)

end Weight

variable {K : Type u} [Field K] [Algebra ℚ K] {Ψ : K}

/-- **The operator `L₀`** on the module of the line operators: the zero mode of the conformal vector `brstVirasoro` of
`Y_{L,M,N}[Ψ]`. Its eigenvalues are the conformal weights. -/
abbrev brstLineEnergy (L M N : ℕ) (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1) (l m : YoungDiagram) (i : ℤ) :
    Module.End K (brstLine L M N Ψ l m i).carrier :=
  VertexModule.act (R := K) 1 (brstVirasoro L M N h0 h1).omega

variable (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ)

/-- The operator `L₀` of `W_{1+∞}` acts on the module of the line operators as the operator `L₀` of `Y_{L,M,N}[Ψ]`. -/
theorem modeL_zero_brstLine (L M N : ℕ) (l m : YoungDiagram) (i : ℤ) :
    (letI := VertexModule.comap (M := (brstLine L M N Ψ l m i).carrier) (brstHom hΨ L M N);
      modeL 1 (-Ψ) (brstLevel L M N Ψ) (brstLine L M N Ψ l m i).carrier 0) =
      brstLineEnergy L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) l m i :=
  modeL_zero_eq_brstEnergy hΨ L M N (brstLine L M N Ψ l m i).carrier

variable {L M N : ℕ} {l m : YoungDiagram}

/-- **The structure theorem**, in the form that is used in this file: the module of the line operators with the labels
`l` and `m` is a module of plane partitions of `Y_{L,M,N}[Ψ]` with the legs `(∅, l, mᵗ)`. -/
theorem isCornerPlanePartitionModule_brstLine (hl : (N, L) ∉ l) (hm : (M, L) ∉ m) :
    IsCornerPlanePartitionModule hΨ L M N ![⊥, l, m.transpose] (brstLine L M N Ψ l m 0).carrier :=
  isPlanePartitionModule_brstLine hΨ hl hm

include hΨ in
/-- The conformal weight of the legs `(∅, l, mᵗ)`, for irrational `Ψ`. -/
private theorem brstLineWeight_eq : brstLineWeight L M N Ψ l m =
    legsWeight 1 (-Ψ) (brstLevel L M N Ψ) ![⊥, l, m.transpose] :=
  ((legsWeight_eq_of_irrational hΨ L M N ⊥ l m).trans (brstCornerWeight_bot L M N Ψ l m)).symm

/-! ### The character -/

section Character

include hΨ in
/-- **The basis of plane partitions.** The module of the line operators has a basis `x_T` that is labelled by the plane
partitions `T` with the asymptotic Young diagrams `(∅, l, mᵗ)` that do not contain the box `(L, M, N)`, and
`L₀ x_T = (h + |T|) x_T`. Here `|T|` is the number of the boxes outside of the legs, and `h` is the number
`brstLineWeight L M N Ψ l m`. The action of the affine Yangian on the basis is described by
`isPlanePartitionModule_brstLine` and `IsPlanePartitionModule.exists_amplitudes`. -/
theorem exists_basis_brstLine (hl : (N, L) ∉ l) (hm : (M, L) ∉ m) :
    ∃ x : Module.Basis (AvoidStates (legs ![⊥, l, m.transpose]) ![L, M, N]) K (brstLine L M N Ψ l m 0).carrier,
      ∀ T, brstLineEnergy L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) l m 0 (x T) =
        (brstLineWeight L M N Ψ l m + T.1.size) • x T := by
  rw [brstLineWeight_eq hΨ]
  exact (isCornerPlanePartitionModule_brstLine hΨ hl hm).exists_basis

/-- **The character.** For every `d ≥ 0` the eigenspace of `L₀` for the eigenvalue `h + d` is finite dimensional. Its
dimension is the number of the plane partitions with the asymptotic Young diagrams `(∅, l, mᵗ)` that do not contain the
box `(L, M, N)` and have `d` boxes outside of the legs. Here `h` is the number `brstLineWeight L M N Ψ l m`. This is the
conjecture on the characters in arXiv:1703.00982, section 9.4, for the modules that are defined by `brstLine`. -/
theorem finrank_eigenspace_brstLine (hl : (N, L) ∉ l) (hm : (M, L) ∉ m) (d : ℕ) :
    FiniteDimensional K ((brstLineEnergy L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) l m 0).eigenspace
      (brstLineWeight L M N Ψ l m + d)) ∧
    Module.finrank K ((brstLineEnergy L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) l m 0).eigenspace
      (brstLineWeight L M N Ψ l m + d)) =
        Nat.card {T : AvoidStates (legs ![⊥, l, m.transpose]) ![L, M, N] // T.1.size = d} := by
  rw [brstLineWeight_eq hΨ]
  exact (isCornerPlanePartitionModule_brstLine hΨ hl hm).finrank_eigenspace d

include hΨ in
/-- The module of the line operators is the sum of the eigenspaces of `L₀` for the numbers `h + d`, `d = 0, 1, 2, …`,
where `h` is the number `brstLineWeight L M N Ψ l m`. -/
theorem iSup_eigenspace_brstLine (hl : (N, L) ∉ l) (hm : (M, L) ∉ m) :
    ⨆ d : ℕ, (brstLineEnergy L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) l m 0).eigenspace
      (brstLineWeight L M N Ψ l m + d) = ⊤ := by
  rw [brstLineWeight_eq hΨ]
  exact (isCornerPlanePartitionModule_brstLine hΨ hl hm).iSup_eigenspace

end Character

/-! ### The lowest vector and the charge -/

section Lowest

/-- **The lowest vector.** The module of the line operators contains a vector `v ≠ 0` that generates it, and the
eigenvectors of `L₀` for the lowest eigenvalue `h = brstLineWeight L M N Ψ l m` are the multiples of `v`. -/
theorem exists_generator_brstLine (hl : (N, L) ∉ l) (hm : (M, L) ∉ m) : ∃ v : (brstLine L M N Ψ l m 0).carrier,
    v ≠ 0 ∧ VertexModule.generated K (brstCorner L M N Ψ).carrier v = ⊤ ∧
      ∀ u, brstLineEnergy L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) l m 0 u =
        brstLineWeight L M N Ψ l m • u ↔ ∃ c : K, u = c • v := by
  rw [brstLineWeight_eq hΨ]
  exact (isCornerPlanePartitionModule_brstLine hΨ hl hm).exists_generator

/-- **The charge.** The zero mode of the current `J` of `Y_{L,M,N}[Ψ]` acts on the module of the line operators with the
labels `l` and `m` by the number `|l|/Ψ + |m|/(1 - Ψ)`. -/
theorem act_brstField_zero (hl : (N, L) ∉ l) (hm : (M, L) ∉ m) :
    VertexModule.act (R := K) (M := (brstLine L M N Ψ l m 0).carrier) 0
      (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 0) = brstLineCharge Ψ l m • 1 :=
  (isCornerPlanePartitionModule_brstLine hΨ hl hm).act_brstField_zero.trans
    (congrArg (· • 1) (legsCharge_eq_brstLineCharge Ψ l m))

end Lowest

/-! ### Irreducibility and classification -/

section Classification

include hΨ in
/-- **Irreducibility.** For irrational `Ψ` the module of the line operators of `Y_{L,M,N}[Ψ]` with the labels `l` and
`m` is irreducible if and only if one of the numbers `L`, `M`, `N` is zero, or `(N - 1, L - 1)` is a cell of `l`, or
`(M - 1, L - 1)` is a cell of `m`. This means that the box `(L - 1, M - 1, N - 1)` does not exist or belongs to the
legs. -/
theorem isIrreducible_brstLine_iff (hl : (N, L) ∉ l) (hm : (M, L) ∉ m) :
    VertexModule.IsIrreducible K (brstCorner L M N Ψ).carrier (brstLine L M N Ψ l m 0).carrier ↔
      L = 0 ∨ M = 0 ∨ N = 0 ∨ (N - 1, L - 1) ∈ l ∨ (M - 1, L - 1) ∈ m :=
  (isCornerPlanePartitionModule_brstLine hΨ hl hm).isIrreducible_iff.trans
    (isTight_corner_iff.trans (and_iff_right ⟨hl, hm⟩))

include hΨ in
/-- **Classification.** The modules of the line operators with the labels `(l, m)` and `(l', m')` are isomorphic as
modules of `Y_{L,M,N}[Ψ]` if and only if `l = l'` and `m = m'`. -/
theorem exists_brstLine_equiv_iff {l' m' : YoungDiagram} (hl : (N, L) ∉ l) (hm : (M, L) ∉ m) (hl' : (N, L) ∉ l')
    (hm' : (M, L) ∉ m') : (∃ e : (brstLine L M N Ψ l m 0).carrier ≃ₗ[K] (brstLine L M N Ψ l' m' 0).carrier,
      VertexModule.IsHom K (brstCorner L M N Ψ).carrier e.toLinearMap) ↔ l = l' ∧ m = m' := by
  refine ((isCornerPlanePartitionModule_brstLine hΨ hl hm).exists_linearEquiv_iff
    (isCornerPlanePartitionModule_brstLine hΨ hl' hm')).trans ⟨fun h => ⟨congrFun h 1, ?_⟩, ?_⟩
  · have h1 : m.transpose = m'.transpose := congrFun h 2
    rw [← m.transpose_transpose, h1, m'.transpose_transpose]
  · rintro ⟨rfl, rfl⟩
    rfl

/-- **Characterization.** Let `U` be a module of `Y_{L,M,N}[Ψ]` that is, as a module of `W_{1+∞}`, a module of plane
partitions for the legs `(∅, l, mᵗ)` and the box `(L, M, N)`. Then `U` is isomorphic to the module of the line operators
with the labels `l` and `m`. -/
theorem exists_brstLine_equiv {U : Type*} [AddCommGroup U] [Module K U] [VertexModule K (brstCorner L M N Ψ).carrier U]
    (hU : letI := VertexModule.comap (M := U) (brstHom hΨ L M N)
      IsPlanePartitionModule 1 (-Ψ) (brstLevel L M N Ψ) ![⊥, l, m.transpose] ![L, M, N] U) :
    ∃ e : (brstLine L M N Ψ l m 0).carrier ≃ₗ[K] U,
      VertexModule.IsHom K (brstCorner L M N Ψ).carrier e.toLinearMap := by
  have hU' : IsCornerPlanePartitionModule hΨ L M N ![⊥, l, m.transpose] U := hU
  obtain ⟨hl, hm⟩ := corner_notMem_legs_iff.mp hU'.notMem
  exact (isCornerPlanePartitionModule_brstLine hΨ hl hm).exists_linearEquiv hU'

include hΨ in
/-- **The trivial labels.** For `l = m = ∅` the module of the line operators is the algebra `Y_{L,M,N}[Ψ]` itself: there
is a linear bijection `e` with `e(a₍ₙ₎u) = a₍ₙ₎e(u)`, where the right hand side is a product of the algebra. -/
theorem exists_brstLine_bot_equiv (L M N : ℕ) :
    ∃ e : (brstLine L M N Ψ ⊥ ⊥ 0).carrier ≃ₗ[K] (brstCorner L M N Ψ).carrier,
      ∀ (n : ℤ) (a : (brstCorner L M N Ψ).carrier) (u : (brstLine L M N Ψ ⊥ ⊥ 0).carrier),
        e (VertexModule.act (R := K) n a u) = prod (𝕜 := K) n a (e u) := by
  let _ := VertexModule.adjoint K (brstCorner L M N Ψ).carrier
  refine exists_brstLine_equiv hΨ (U := (brstCorner L M N Ψ).carrier) ?_
  rw [bot_legs_transpose]
  exact isCornerPlanePartitionModule_adjoint hΨ L M N

end Classification

end W1Infinity.BRST
