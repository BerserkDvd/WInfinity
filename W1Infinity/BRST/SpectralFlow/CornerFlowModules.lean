module

public import W1Infinity.BRST.SpectralFlow.CornerFlowLines

import Mathlib.Tactic.Tauto

/-!
# Properties of the modules of `Y_{L,M,N}[Ψ]` with three labels

Let `K` be a field that contains `ℚ`, let `Ψ ∈ K` be irrational, that is, not a rational number, and let `L`, `M`, `N`
be arbitrary natural numbers. Let `ν`, `l`, `m` be Young diagrams such that `ν` is allowed (`IsFlowLabel M N ν`) and
`(N, L) ∉ l`, `(M, L) ∉ m`. The cells of a Young diagram are the pairs `(r, s)` = (row, column), counted from zero. This
file contains the properties of the module `brstFlowLine hΨ L M N ν l m 0` of the algebra `Y_{L,M,N}[Ψ]`, which is
defined in `CornerFlowLines` by Drinfeld–Sokolov and BRST reduction with the three labels `ν`, `l`, `m`. They are
formulated for the algebra `Y_{L,M,N}[Ψ]` itself, with its conformal vector `brstVirasoro` and its fields `J`, `T`, `V`
(`brstField`). Let `L₀` be the zero mode of the conformal vector (`brstEnergy`).

* **The lowest conformal weight** is the number `h = brstCornerWeight L M N Ψ ν l m`,

      h = ∑_{(r,s) ∈ ν} ((1 + L - N)/2 + s + Ψ((N - M)/2 + r - s))
        + ∑_{(r,s) ∈ l} ((1 + M - N)/2 + r + ((N - L)/2 + s - r)/Ψ)
        + ∑_{(r,s) ∈ m} ((1 + N - M)/2 + r + ((M - L)/2 + s - r)/(1 - Ψ)) - (overlap).

  The overlap of the three legs counts a box that belongs to `k ≥ 2` legs `k - 1` times (`legsOverlap_eq_sum`). For
  `L = M = 0`, `l = m = ∅` and `N = 1, 2` these are the conformal weights of the modules `H_ν` in arXiv:1703.00982. For
  `N = 1` and a column `ν` of the length `a` one gets `h = Ψa²/2` (section 7.1 of the paper). For `N = 2` one gets
  `h = Ψ(a² + a)/2 - a/2 + Ψ(b² - b)/2 + b/2` (section 8.1), where `a ≥ b` are the lengths of the two columns of `ν`.
* **The character** (`exists_basis_brstFlowLine`, `finrank_eigenspace_brstFlowLine`, `iSup_eigenspace_brstFlowLine`).
  The module has a basis that is labelled by the plane partitions `T` with the asymptotic Young diagrams `(ν, l, mᵗ)`
  that do not contain the box `(L, M, N)`. The operator `L₀` acts on the basis vector of `T` by the number `h + |T|`,
  where `|T|` is the number of the boxes outside of the legs. So the dimension of the eigenspace of `L₀` for `h + d` is
  the number of these plane partitions with `|T| = d`. This is the conjecture on the characters of the modules
  `M_{λ,μ,ν}` in arXiv:1703.00982, section 9.4, for irrational `Ψ` and for the modules that are defined here.
* **The lowest vector.** The vector of the conformal weight `h` is unique up to a factor, and it generates the module
  (`exists_generator_brstFlowLine`).
* **The charge.** The zero mode of the current `J` acts by the number `-|ν| + |l|/Ψ + |m|/(1 - Ψ)`
  (`act_brstField_zero_brstFlowLine`). The signs for `ν` and `l` agree with section 8.1 of the paper, not with (7.18).
* **Irreducibility.** The module is irreducible if and only if one of the numbers `L`, `M`, `N` is zero, or
  `(N - 1, L - 1)` is a cell of `l`, or `(M - 1, L - 1)` is a cell of `m` (`isIrreducible_brstFlowLine_iff`). The
  diagram `ν` does not occur in this condition, because an allowed diagram does not contain the cell `(M - 1, N - 1)`.
* **Classification.** Different labels give modules that are not isomorphic (`exists_brstFlowLine_equiv_iff`).
* **The trivial labels.** For `ν = l = m = ∅` the module is the algebra `Y_{L,M,N}[Ψ]` itself, on which the algebra acts
  by its products (`exists_brstFlowLine_adjoint_equiv`).

*Proof.* By the structure theorem `isCornerPlanePartitionModule_brstFlowLine` the module is a module of plane partitions
of `Y_{L,M,N}[Ψ]` with the legs `(ν, l, mᵗ)`. The statements are special cases of the theorems on such modules in
`CornerPlanePartitions`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open VertexAlgebraTools VertexSuperAlgebra GeneratingFunctions W1Infinity.W1Inf Hook

universe u

/-- If `M` and `N` are not zero, then an allowed diagram does not contain the cell `(M - 1, N - 1)`. -/
theorem IsFlowLabel.notMem_pred {M N : ℕ} {ν : YoungDiagram} (hν : IsFlowLabel M N ν) (hM : M ≠ 0) (hN : N ≠ 0) :
    (M - 1, N - 1) ∉ ν := by
  rcases lt_trichotomy M N with h | h | h
  · exact fun h1 => (hν.notMem_of_lt h).2.resolve_right hM (ν.up_left_mem (Nat.zero_le _) (by omega) h1)
  · exact hν.eq_bot h ▸ YoungDiagram.notMem_bot _
  · exact fun h1 => ((isFlowLabel_transpose_iff.mpr hν).notMem_of_lt h).2.resolve_right hN
      (YoungDiagram.mem_transpose.mpr (ν.up_left_mem (by omega) (Nat.zero_le _) h1))

variable {K : Type u} [Field K] [Algebra ℚ K] {Ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) {L M N : ℕ}
  {ν l m : YoungDiagram} (hν : IsFlowLabel M N ν) (hl : (N, L) ∉ l) (hm : (M, L) ∉ m)

section Properties

include hν hl hm

/-! ### The character -/

/-- **The basis of plane partitions.** The module with the three labels `ν`, `l`, `m` has a basis `x_T` that is labelled
by the plane partitions `T` with the asymptotic Young diagrams `(ν, l, mᵗ)` that do not contain the box `(L, M, N)`, and
`L₀ x_T = (h + |T|) x_T`. Here `|T|` is the number of the boxes outside of the legs, and `h` is the number
`brstCornerWeight L M N Ψ ν l m`. The action of the affine Yangian on the basis is described by
`isPlanePartitionModule_brstFlowLine` and `IsPlanePartitionModule.exists_amplitudes`. -/
theorem exists_basis_brstFlowLine :
    ∃ x : Module.Basis (AvoidStates (legs ![ν, l, m.transpose]) ![L, M, N]) K (brstFlowLine hΨ L M N ν l m 0).carrier,
      ∀ T, brstEnergy L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ)
        (brstFlowLine hΨ L M N ν l m 0).carrier (x T) = (brstCornerWeight L M N Ψ ν l m + T.1.size) • x T := by
  rw [← legsWeight_eq_of_irrational hΨ]
  exact (isCornerPlanePartitionModule_brstFlowLine hΨ hν hl hm).exists_basis

/-- **The character.** For every `d ≥ 0` the eigenspace of `L₀` for the eigenvalue `h + d` is finite dimensional. Its
dimension is the number of the plane partitions with the asymptotic Young diagrams `(ν, l, mᵗ)` that do not contain the
box `(L, M, N)` and have `d` boxes outside of the legs. Here `h` is the number `brstCornerWeight L M N Ψ ν l m`. This is
the conjecture on the characters in arXiv:1703.00982, section 9.4, for the modules with three labels that are defined by
`brstFlowLine`. -/
theorem finrank_eigenspace_brstFlowLine (d : ℕ) :
    FiniteDimensional K ((brstEnergy L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ)
      (brstFlowLine hΨ L M N ν l m 0).carrier).eigenspace (brstCornerWeight L M N Ψ ν l m + d)) ∧
    Module.finrank K ((brstEnergy L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ)
      (brstFlowLine hΨ L M N ν l m 0).carrier).eigenspace (brstCornerWeight L M N Ψ ν l m + d)) =
        Nat.card {T : AvoidStates (legs ![ν, l, m.transpose]) ![L, M, N] // T.1.size = d} := by
  rw [← legsWeight_eq_of_irrational hΨ]
  exact (isCornerPlanePartitionModule_brstFlowLine hΨ hν hl hm).finrank_eigenspace d

/-- The module with three labels is the sum of the eigenspaces of `L₀` for the numbers `h + d`, `d = 0, 1, 2, …`, where
`h` is the number `brstCornerWeight L M N Ψ ν l m`. -/
theorem iSup_eigenspace_brstFlowLine :
    ⨆ d : ℕ, (brstEnergy L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ)
      (brstFlowLine hΨ L M N ν l m 0).carrier).eigenspace (brstCornerWeight L M N Ψ ν l m + d) = ⊤ := by
  rw [← legsWeight_eq_of_irrational hΨ]
  exact (isCornerPlanePartitionModule_brstFlowLine hΨ hν hl hm).iSup_eigenspace

/-! ### The lowest vector and the charge -/

/-- **The lowest vector.** The module with three labels contains a vector `v ≠ 0` that generates it, and the
eigenvectors of `L₀` for the lowest eigenvalue `h = brstCornerWeight L M N Ψ ν l m` are the multiples of `v`. -/
theorem exists_generator_brstFlowLine : ∃ v : (brstFlowLine hΨ L M N ν l m 0).carrier,
    v ≠ 0 ∧ VertexModule.generated K (brstCorner L M N Ψ).carrier v = ⊤ ∧
      ∀ u, brstEnergy L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ)
        (brstFlowLine hΨ L M N ν l m 0).carrier u = brstCornerWeight L M N Ψ ν l m • u ↔ ∃ c : K, u = c • v := by
  rw [← legsWeight_eq_of_irrational hΨ]
  exact (isCornerPlanePartitionModule_brstFlowLine hΨ hν hl hm).exists_generator

/-- **The charge.** The zero mode of the current `J` of `Y_{L,M,N}[Ψ]` acts on the module with the three labels `ν`,
`l`, `m` by the number `-|ν| + |l|/Ψ + |m|/(1 - Ψ)`, where `|ν|`, `|l|`, `|m|` are the numbers of the cells. -/
theorem act_brstField_zero_brstFlowLine :
    VertexModule.act (R := K) (M := (brstFlowLine hΨ L M N ν l m 0).carrier) 0
      (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 0) = brstCornerCharge Ψ ν l m • 1 :=
  (isCornerPlanePartitionModule_brstFlowLine hΨ hν hl hm).act_brstField_zero.trans
    (congrArg (· • 1) (legsCharge_eq_brstCornerCharge Ψ ν l m))

/-! ### Irreducibility and classification -/

/-- **Irreducibility.** For irrational `Ψ` the module of `Y_{L,M,N}[Ψ]` with the three labels `ν`, `l`, `m` is
irreducible if and only if one of the numbers `L`, `M`, `N` is zero, or `(N - 1, L - 1)` is a cell of `l`, or
`(M - 1, L - 1)` is a cell of `m`. This means that the box `(L - 1, M - 1, N - 1)` does not exist or belongs to the
legs. -/
theorem isIrreducible_brstFlowLine_iff :
    VertexModule.IsIrreducible K (brstCorner L M N Ψ).carrier (brstFlowLine hΨ L M N ν l m 0).carrier ↔
      L = 0 ∨ M = 0 ∨ N = 0 ∨ (N - 1, L - 1) ∈ l ∨ (M - 1, L - 1) ∈ m := by
  refine (isCornerPlanePartitionModule_brstFlowLine hΨ hν hl hm).isIrreducible_iff_or.trans ?_
  have h1 : M ≠ 0 → N ≠ 0 → (M - 1, N - 1) ∉ ν := hν.notMem_pred
  change _ ∨ _ ∨ _ ∨ _ ∈ ν ∨ _ ∈ l ∨ _ ∈ m.transpose ↔ _
  rw [YoungDiagram.mem_transpose]
  tauto

/-- **Classification.** The modules of `Y_{L,M,N}[Ψ]` with the allowed labels `(ν, l, m)` and `(ν', l', m')` are
isomorphic if and only if `ν = ν'`, `l = l'` and `m = m'`. -/
theorem exists_brstFlowLine_equiv_iff {ν' l' m' : YoungDiagram} (hν' : IsFlowLabel M N ν') (hl' : (N, L) ∉ l')
    (hm' : (M, L) ∉ m') :
    (∃ e : (brstFlowLine hΨ L M N ν l m 0).carrier ≃ₗ[K] (brstFlowLine hΨ L M N ν' l' m' 0).carrier,
      VertexModule.IsHom K (brstCorner L M N Ψ).carrier e.toLinearMap) ↔ ν = ν' ∧ l = l' ∧ m = m' := by
  refine ((isCornerPlanePartitionModule_brstFlowLine hΨ hν hl hm).exists_linearEquiv_iff
    (isCornerPlanePartitionModule_brstFlowLine hΨ hν' hl' hm')).trans ⟨fun h => ⟨congrFun h 0, congrFun h 1, ?_⟩, ?_⟩
  · have h1 : m.transpose = m'.transpose := congrFun h 2
    rw [← m.transpose_transpose, h1, m'.transpose_transpose]
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

end Properties

/-- **The trivial labels.** For `ν = l = m = ∅` the module with three labels is the algebra `Y_{L,M,N}[Ψ]` itself: there
is a linear bijection `e` with `e(a₍ₙ₎u) = a₍ₙ₎e(u)`, where the right hand side is a product of the algebra. -/
theorem exists_brstFlowLine_adjoint_equiv (L M N : ℕ) :
    ∃ e : (brstFlowLine hΨ L M N ⊥ ⊥ ⊥ 0).carrier ≃ₗ[K] (brstCorner L M N Ψ).carrier,
      ∀ (n : ℤ) (a : (brstCorner L M N Ψ).carrier) (u : (brstFlowLine hΨ L M N ⊥ ⊥ ⊥ 0).carrier),
        e (VertexModule.act (R := K) n a u) = prod (𝕜 := K) n a (e u) := by
  let _ := VertexModule.adjoint K (brstCorner L M N Ψ).carrier
  have h := isCornerPlanePartitionModule_brstFlowLine hΨ (L := L) (isFlowLabel_bot M N)
    (YoungDiagram.notMem_bot (N, L)) (YoungDiagram.notMem_bot (M, L))
  rw [bot_legs_transpose] at h
  exact h.exists_linearEquiv (isCornerPlanePartitionModule_adjoint hΨ L M N)

end W1Infinity.BRST
