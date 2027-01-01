module

public import W1Infinity.BRST.LineOperators.CornerFields
public import W1Infinity.Boxes.Modules.PlanePartitionModules

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import W1Infinity.Boxes.Corners.CornerModules
import W1Infinity.Boxes.Corners.CornerVacuum
import W1Infinity.Boxes.Annihilators.PlanePartitionFaithful
import W1Infinity.Boxes.Model.PlanePartitionLabels
import W1Infinity.Boxes.Recognition.StructureTheorem

/-!
# Modules of plane partitions of `Y_{L,M,N}[Ψ]`

Let `K` be a field that contains `ℚ`, let `Ψ ∈ K` be irrational, that is, not a rational number, and let `L`, `M`, `N`
be arbitrary natural numbers. Let `Y_{L,M,N}[Ψ]` be the algebra `brstCorner L M N Ψ` of Gaiotto and Rapčák
(arXiv:1703.00982), defined by Drinfeld–Sokolov and BRST reduction. The algebra `W_{1+∞}` with the parameters
`(ε₁, ε₂, ε₃) = (1, -Ψ, Ψ - 1)` acts on every module of `Y_{L,M,N}[Ψ]` through the homomorphism `brstHom` onto
`Y_{L,M,N}[Ψ]`. Let `Λ = (Λ₁, Λ₂, Λ₃)` be a triple of Young diagrams. This file is about the modules `U` of
`Y_{L,M,N}[Ψ]` that are, as modules of `W_{1+∞}`, modules of plane partitions with the asymptotic Young diagrams `Λ`
that do not contain the box `(L, M, N)` (`IsCornerPlanePartitionModule hΨ L M N Λ U`). All diagrams may be nonempty.

The consequences are formulated for the algebra `Y_{L,M,N}[Ψ]` itself, with its conformal vector `brstVirasoro` and its
fields `J`, `T`, `V` (`brstField`). Let `L₀` be the zero mode of the conformal vector (`brstEnergy`), and let
`h = legsWeight 1 (-Ψ) (brstLevel L M N Ψ) Λ` be the conformal weight of the legs.

* **The character.** `U` has a basis that is labelled by the plane partitions `T` with the asymptotic Young diagrams `Λ`
  that do not contain the box `(L, M, N)`, and `L₀` acts on the basis vector of `T` by the number `h + |T|`, where `|T|`
  is the number of the boxes outside of the legs (`IsCornerPlanePartitionModule.exists_basis`). So `U` is the sum of the
  eigenspaces of `L₀` for `h + d`, `d = 0, 1, 2, …` (`IsCornerPlanePartitionModule.iSup_eigenspace`), and the dimension
  of such an eigenspace is the number of these plane partitions with `|T| = d`
  (`IsCornerPlanePartitionModule.finrank_eigenspace`).
* **The lowest vector.** The vector of the conformal weight `h` is unique up to a factor, and it generates `U`
  (`IsCornerPlanePartitionModule.exists_generator`).
* **The charge.** The zero mode of `J` acts by the charge of the legs, `legsCharge 1 (-Ψ) Λ`
  (`IsCornerPlanePartitionModule.act_brstField_zero`).
* **Irreducibility.** `U` is irreducible if and only if the box `(L, M, N)` is tight, that is, if the box
  `(L - 1, M - 1, N - 1)` does not exist or belongs to the legs (`IsCornerPlanePartitionModule.isIrreducible_iff`,
  `IsCornerPlanePartitionModule.isIrreducible_iff_or`).
* **Faithfulness.** Only the element zero of `Y_{L,M,N}[Ψ]` acts by zero on `U`
  (`IsCornerPlanePartitionModule.annihilator_eq_bot`).
* **Classification.** Two such modules are isomorphic if and only if they have the same legs
  (`IsCornerPlanePartitionModule.exists_linearEquiv_iff`). Such a module exists if and only if the box `(L, M, N)` lies
  outside of the legs (`exists_isCornerPlanePartitionModule_iff`). For the empty legs it is the algebra `Y_{L,M,N}[Ψ]`
  itself, on which the algebra acts by its products (`isCornerPlanePartitionModule_adjoint`).

**Explicit formulas.** For the line operators the three Young diagrams are written as `Λ = (ν, l, mᵗ)`. The cells of a
Young diagram are the pairs `(r, s)` = (row, column), counted from zero. The box `(b₁, b₂, b₃)` belongs to the legs if
and only if `(b₂, b₃) ∈ ν` or `(b₃, b₁) ∈ l` or `(b₂, b₁) ∈ m`.

* `legsWeight_eq_brstCornerWeight`, `legsWeight_eq_of_irrational`: the conformal weight of the legs is the number
  `brstCornerWeight L M N Ψ ν l m`,

      h = ∑_{(r,s) ∈ ν} ((1 + L - N)/2 + s + Ψ((N - M)/2 + r - s))
        + ∑_{(r,s) ∈ l} ((1 + M - N)/2 + r + ((N - L)/2 + s - r)/Ψ)
        + ∑_{(r,s) ∈ m} ((1 + N - M)/2 + r + ((M - L)/2 + s - r)/(1 - Ψ)) - (overlap).

  A box that belongs to `k ≥ 2` of the three legs contributes `k - 1` to the overlap. The overlap is the sum of the
  numbers `ν'_r` over the cells `(r, s)` of `l` and of the numbers `max(ν_r, l'_s)` over the cells `(r, s)` of `m`,
  where `ν_r` is the length of the row `r` of `ν`, and `ν'_r` and `l'_s` are lengths of columns (`legsOverlap_eq_sum`).
* `legsCharge_eq_brstCornerCharge`: the charge of the legs is `-|ν| + |l|/Ψ + |m|/(1 - Ψ)`.

*Proof.* These are consequences of the theorems on modules of plane partitions of `W_{1+∞}`
(`W1Infinity.Boxes.Modules.PlanePartitionModules`, `W1Infinity.Boxes.Model.PlanePartitionLabels`,
`W1Infinity.Boxes.Annihilators.PlanePartitionFaithful`). The homomorphism from `W_{1+∞}` to `Y_{L,M,N}[Ψ]` is
surjective, so both algebras have the same submodules and the same homomorphisms, and its kernel is the ideal of the box
`(L, M, N)`. This ideal annihilates every module of plane partitions for this box, so such a module of `W_{1+∞}` is a
module of `Y_{L,M,N}[Ψ]`. For the explicit formulas one inserts the parameters into the definitions of `legsWeight` and
`legsCharge`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open VertexAlgebraTools GeneratingFunctions W1Infinity.W1Inf BoxSet

universe u

/-! ### Explicit formulas for the conformal weight and the charge -/

section Weight

variable {K : Type*} [Field K]

/-- **The conformal weight of the legs** `(ν, l, mᵗ)` for the algebra `Y_{L,M,N}[Ψ]` and `Ψ ≠ 0, 1`:

    h = ∑_{(r,s) ∈ ν} ((1 + L - N)/2 + s + Ψ((N - M)/2 + r - s))
      + ∑_{(r,s) ∈ l} ((1 + M - N)/2 + r + ((N - L)/2 + s - r)/Ψ)
      + ∑_{(r,s) ∈ m} ((1 + N - M)/2 + r + ((M - L)/2 + s - r)/(1 - Ψ)) - (overlap).

A box that belongs to `k ≥ 2` of the three legs contributes `k - 1` to the overlap (`legsOverlap_eq_sum`). -/
def brstCornerWeight (L M N : ℕ) (Ψ : K) (ν l m : YoungDiagram) : K :=
  ∑ x ∈ ν.cells, (((1 : K) + L - N) / 2 + x.2 + Ψ * ((N - M) / 2 + x.1 - x.2)) +
    ∑ x ∈ l.cells, (((1 : K) + M - N) / 2 + x.1 + ((N - L) / 2 + x.2 - x.1) / Ψ) +
      ∑ x ∈ m.cells, (((1 : K) + N - M) / 2 + x.1 + ((M - L) / 2 + x.2 - x.1) / (1 - Ψ)) -
        legsOverlap ![ν, l, m.transpose]

/-- **The charge of the legs** `(ν, l, mᵗ)` for `Ψ ≠ 0, 1`: the number `-|ν| + |l|/Ψ + |m|/(1 - Ψ)`, where `|ν|`, `|l|`,
`|m|` are the numbers of the cells. -/
def brstCornerCharge (Ψ : K) (ν l m : YoungDiagram) : K := -ν.card + l.card / Ψ + m.card / (1 - Ψ)

variable {Ψ : K}

/-- **The conformal weight of the legs.** The conformal weight `legsWeight` of the legs `(ν, l, mᵗ)` for the parameters
`(1, -Ψ, Ψ - 1)` and the level of the box `(L, M, N)` is the number `brstCornerWeight L M N Ψ ν l m`. -/
theorem legsWeight_eq_brstCornerWeight (h20 : (2 : K) ≠ 0) (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1) (L M N : ℕ)
    (ν l m : YoungDiagram) :
    legsWeight 1 (-Ψ) (brstLevel L M N Ψ) ![ν, l, m.transpose] = brstCornerWeight L M N Ψ ν l m := by
  have h2 : Ψ - 1 ≠ 0 := sub_ne_zero.mpr h1
  have h3 : 1 - Ψ ≠ 0 := sub_ne_zero.mpr h1.symm
  have h4 : eps₃ (1 : K) (-Ψ) = Ψ - 1 := by unfold eps₃; ring
  have hs : brstLevel L M N Ψ * sigma₃ 1 (-Ψ) = (N : K) - L + (M - N) * Ψ := by
    rw [brstLevel, sigma₃, h4]
    field_simp
    ring
  -- the sums over the three diagrams, with the parameters inserted
  have h5 : legsWeight 1 (-Ψ) (brstLevel L M N Ψ) ![ν, l, m.transpose] =
      ∑ x ∈ ν.cells, ((1 - brstLevel L M N Ψ * sigma₃ 1 (-Ψ) / 1) / 2 - (x.1 * -Ψ + x.2 * eps₃ 1 (-Ψ)) / 1) +
      ∑ x ∈ l.cells, ((1 - brstLevel L M N Ψ * sigma₃ 1 (-Ψ) / -Ψ) / 2 - (x.1 * eps₃ 1 (-Ψ) + x.2 * 1) / -Ψ) +
      ∑ x ∈ m.transpose.cells, ((1 - brstLevel L M N Ψ * sigma₃ 1 (-Ψ) / eps₃ 1 (-Ψ)) / 2 -
        (x.1 * 1 + x.2 * -Ψ) / eps₃ 1 (-Ψ)) - legsOverlap ![ν, l, m.transpose] := by
    rw [legsWeight, Fin.sum_univ_three]
    rfl
  rw [h5, sum_cells_transpose, brstCornerWeight, hs, h4]
  refine congrArg (· - _) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) <;>
    refine Finset.sum_congr rfl fun x _ => ?_
  · ring
  · field_simp
    ring
  · simp only [Prod.fst_swap, Prod.snd_swap]
    field_simp
    ring

/-- The conformal weight of the legs `(ν, l, mᵗ)` for irrational `Ψ`, without further assumptions on `K` and `Ψ`. -/
theorem legsWeight_eq_of_irrational [Algebra ℚ K] (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) (L M N : ℕ)
    (ν l m : YoungDiagram) :
    legsWeight 1 (-Ψ) (brstLevel L M N Ψ) ![ν, l, m.transpose] = brstCornerWeight L M N Ψ ν l m :=
  have : CharZero K := algebraRat.charZero K
  legsWeight_eq_brstCornerWeight two_ne_zero (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) L M N ν l m

/-- **The charge of the legs.** The charge `legsCharge` of the legs `(ν, l, mᵗ)` for the parameters `(1, -Ψ, Ψ - 1)` is
the number `-|ν| + |l|/Ψ + |m|/(1 - Ψ)`. -/
theorem legsCharge_eq_brstCornerCharge (Ψ : K) (ν l m : YoungDiagram) :
    legsCharge 1 (-Ψ) ![ν, l, m.transpose] = brstCornerCharge Ψ ν l m := by
  have h4 : eps₃ (1 : K) (-Ψ) = Ψ - 1 := by unfold eps₃; ring
  have h5 : legsCharge 1 (-Ψ) ![ν, l, m.transpose] = -((ν.card : K) / 1 + l.card / -Ψ +
      m.transpose.card / eps₃ 1 (-Ψ)) := by
    rw [legsCharge, Fin.sum_univ_three]
    rfl
  rw [h5, h4, YoungDiagram.card_transpose, brstCornerCharge, ← neg_sub Ψ 1, div_neg, div_neg]
  ring

end Weight

/-! ### Modules of plane partitions of `Y_{L,M,N}[Ψ]` -/

variable {K : Type u} [Field K] [Algebra ℚ K] {Ψ : K}

/-- **The operator `L₀`** on a module `U` of `Y_{L,M,N}[Ψ]`: the zero mode of the conformal vector `brstVirasoro`. Its
eigenvalues are the conformal weights. -/
abbrev brstEnergy (L M N : ℕ) (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1) (U : Type*) [AddCommGroup U] [Module K U]
    [VertexModule K (brstCorner L M N Ψ).carrier U] : Module.End K U :=
  VertexModule.act (R := K) 1 (brstVirasoro L M N h0 h1).omega

section Definition

variable (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) (L M N : ℕ) (Λ : Fin 3 → YoungDiagram) (U : Type*) [AddCommGroup U]
  [Module K U] [VertexModule K (brstCorner L M N Ψ).carrier U]

/-- **Modules of plane partitions of `Y_{L,M,N}[Ψ]`**, for irrational `Ψ`. The module `U` of `Y_{L,M,N}[Ψ]` is, as a
module of `W_{1+∞}` through the homomorphism `brstHom`, a module of plane partitions with the asymptotic Young diagrams
`Λ` that do not contain the box `(L, M, N)`. This means that the box lies outside of the legs, that `U` is generated by
a highest weight vector with the function of the legs, and that `U` has a basis of joint eigenvectors of the Cartan
elements `ψ_n` of the affine Yangian that is labelled by these plane partitions (`IsPlanePartitionModule`). -/
def IsCornerPlanePartitionModule : Prop :=
  letI := VertexModule.comap (M := U) (brstHom hΨ L M N)
  IsPlanePartitionModule 1 (-Ψ) (brstLevel L M N Ψ) Λ ![L, M, N] U

/-- The operator `L₀` of `W_{1+∞}` acts on a module of `Y_{L,M,N}[Ψ]` as the operator `L₀` of `Y_{L,M,N}[Ψ]`. -/
theorem modeL_zero_eq_brstEnergy : (letI := VertexModule.comap (M := U) (brstHom hΨ L M N)
    modeL 1 (-Ψ) (brstLevel L M N Ψ) U 0) =
      brstEnergy L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) U :=
  congrArg (VertexModule.act (R := K) (M := U) 1) (brstHom_stress hΨ L M N)

end Definition

namespace IsCornerPlanePartitionModule

variable {hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ} {L M N : ℕ} {Λ Λ' : Fin 3 → YoungDiagram} {U U' : Type*} [AddCommGroup U]
  [Module K U] [VertexModule K (brstCorner L M N Ψ).carrier U] [AddCommGroup U'] [Module K U']
  [VertexModule K (brstCorner L M N Ψ).carrier U'] (hU : IsCornerPlanePartitionModule hΨ L M N Λ U)

include hU

/-- The box `(L, M, N)` lies outside of the legs. -/
theorem notMem : ![L, M, N] ∉ (legs Λ).boxes :=
  letI := VertexModule.comap (M := U) (brstHom hΨ L M N)
  IsPlanePartitionModule.notMem hU

/-- The box `(L, M, N)` lies outside of the legs, in terms of the three diagrams: `(M, N) ∉ Λ₁`, `(N, L) ∉ Λ₂` and
`(L, M) ∉ Λ₃`. -/
theorem notMem_diagrams : (M, N) ∉ Λ 0 ∧ (N, L) ∉ Λ 1 ∧ (L, M) ∉ Λ 2 := notMem_legs_iff.mp hU.notMem

/-! #### The character -/

/-- **The basis of plane partitions.** A module of plane partitions of `Y_{L,M,N}[Ψ]` with the legs `Λ` has a basis
`x_T` that is labelled by the plane partitions `T` with the asymptotic Young diagrams `Λ` that do not contain the box
`(L, M, N)`, and `L₀ x_T = (h + |T|) x_T`. Here `|T|` is the number of the boxes outside of the legs, and `h` is the
conformal weight of the legs. The action of the affine Yangian on the basis is described by
`IsPlanePartitionModule.exists_amplitudes`. -/
theorem exists_basis : ∃ x : Module.Basis (AvoidStates (legs Λ) ![L, M, N]) K U, ∀ T,
    brstEnergy L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) U (x T) =
      (legsWeight 1 (-Ψ) (brstLevel L M N Ψ) Λ + T.1.size) • x T := by
  have hε := linearIndependent_of_irrational hΨ
  let _ := VertexModule.comap (M := U) (brstHom hΨ L M N)
  rw [← modeL_zero_eq_brstEnergy hΨ]
  obtain ⟨v, hv, -, y, hy⟩ := IsPlanePartitionModule.exists_basis hU
  have hL := hv.modeL_zero (sigma₃_ne_zero_of_independent hε)
  obtain ⟨hv0, ω, hw, hω⟩ := hv
  exact ⟨y, (modeL_zero_of_basis hε hw hv0 hω y hy hL).1⟩

/-- **The character.** For every `d ≥ 0` the eigenspace of `L₀` for the eigenvalue `h + d` is finite dimensional. Its
dimension is the number of the plane partitions with the asymptotic Young diagrams `Λ` that do not contain the box
`(L, M, N)` and have `d` boxes outside of the legs. Here `h` is the conformal weight of the legs. -/
theorem finrank_eigenspace (d : ℕ) :
    FiniteDimensional K ((brstEnergy L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) U).eigenspace
      (legsWeight 1 (-Ψ) (brstLevel L M N Ψ) Λ + d)) ∧
    Module.finrank K ((brstEnergy L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) U).eigenspace
      (legsWeight 1 (-Ψ) (brstLevel L M N Ψ) Λ + d)) =
        Nat.card {T : AvoidStates (legs Λ) ![L, M, N] // T.1.size = d} := by
  let _ := VertexModule.comap (M := U) (brstHom hΨ L M N)
  rw [← modeL_zero_eq_brstEnergy hΨ]
  exact IsPlanePartitionModule.finrank_eigenspace (linearIndependent_of_irrational hΨ) hU d

/-- A module of plane partitions of `Y_{L,M,N}[Ψ]` is the sum of the eigenspaces of `L₀` for the numbers `h + d`,
`d = 0, 1, 2, …`, where `h` is the conformal weight of the legs. -/
theorem iSup_eigenspace :
    ⨆ d : ℕ, (brstEnergy L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) U).eigenspace
      (legsWeight 1 (-Ψ) (brstLevel L M N Ψ) Λ + d) = ⊤ := by
  let _ := VertexModule.comap (M := U) (brstHom hΨ L M N)
  rw [← modeL_zero_eq_brstEnergy hΨ]
  exact IsPlanePartitionModule.iSup_eigenspace (linearIndependent_of_irrational hΨ) hU

/-! #### The lowest vector and the charge -/

/-- **The lowest vector.** A module of plane partitions of `Y_{L,M,N}[Ψ]` contains a vector `v ≠ 0` that generates it,
and the eigenvectors of `L₀` for the lowest eigenvalue `h` are the multiples of `v`. Here `h` is the conformal weight of
the legs. -/
theorem exists_generator : ∃ v : U, v ≠ 0 ∧ VertexModule.generated K (brstCorner L M N Ψ).carrier v = ⊤ ∧
    ∀ u, brstEnergy L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) U u =
      legsWeight 1 (-Ψ) (brstLevel L M N Ψ) Λ • u ↔ ∃ c : K, u = c • v := by
  have hε := linearIndependent_of_irrational hΨ
  let _ := VertexModule.comap (M := U) (brstHom hΨ L M N)
  obtain ⟨v, hv⟩ := IsPlanePartitionModule.hasLowest hU
  have hgen := IsPlanePartitionModule.generated_eq_top hε hU hv
  have hL := hv.modeL_zero (sigma₃_ne_zero_of_independent hε)
  rw [← modeL_zero_eq_brstEnergy hΨ]
  refine ⟨v, hv.ne_zero, ?_, fun u => ⟨fun hu => ?_, ?_⟩⟩
  · refine top_le_iff.mp (hgen.ge.trans (VertexModule.generated_le ?_ (VertexModule.self_mem_generated v)))
    exact (VertexModule.isSubmodule_comap_iff _ (brstHom_surjective hΨ L M N)).mpr
      (VertexModule.isSubmodule_generated v)
  · obtain ⟨-, ω, hw, -⟩ := hv
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hw.mem_span_of_modeL_zero hL (hgen ▸ Submodule.mem_top) hu)
    exact ⟨c, hc.symm⟩
  · rintro ⟨c, rfl⟩
    rw [map_smul, hL, smul_comm]

/-- **The charge.** The zero mode of the current `J` of `Y_{L,M,N}[Ψ]` acts on a module of plane partitions by the
charge of the legs. For the legs `(ν, l, mᵗ)` this is the number `-|ν| + |l|/Ψ + |m|/(1 - Ψ)`
(`legsCharge_eq_brstCornerCharge`). -/
theorem act_brstField_zero : VertexModule.act (R := K) (M := U) 0
    (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 0) = legsCharge 1 (-Ψ) Λ • 1 := by
  let _ := VertexModule.comap (M := U) (brstHom hΨ L M N)
  rw [← brstHom_lowSpin hΨ]
  exact IsPlanePartitionModule.modeJ_zero (linearIndependent_of_irrational hΨ) hU

/-! #### Irreducibility, faithfulness and classification -/

/-- **Irreducibility.** A module of plane partitions of `Y_{L,M,N}[Ψ]` with the legs `Λ` is irreducible if and only if
the box `(L, M, N)` is tight, that is, if the box `(L - 1, M - 1, N - 1)` does not exist or belongs to the legs
(`isTight_box_iff`). -/
theorem isIrreducible_iff :
    VertexModule.IsIrreducible K (brstCorner L M N Ψ).carrier U ↔ IsTight Λ ![L, M, N] := by
  rw [← VertexModule.isIrreducible_comap_iff _ (brstHom_surjective hΨ L M N)]
  let _ := VertexModule.comap (M := U) (brstHom hΨ L M N)
  exact IsPlanePartitionModule.isIrreducible_iff (linearIndependent_of_irrational hΨ) hU

/-- **Irreducibility, explicit form.** A module of plane partitions of `Y_{L,M,N}[Ψ]` with the legs `Λ` is irreducible
if and only if one of the numbers `L`, `M`, `N` is zero, or `(M - 1, N - 1) ∈ Λ₁`, or `(N - 1, L - 1) ∈ Λ₂`, or
`(L - 1, M - 1) ∈ Λ₃`. For the legs `(ν, l, mᵗ)` the last three conditions are `(M - 1, N - 1) ∈ ν`,
`(N - 1, L - 1) ∈ l` and `(M - 1, L - 1) ∈ m`. -/
theorem isIrreducible_iff_or : VertexModule.IsIrreducible K (brstCorner L M N Ψ).carrier U ↔
    L = 0 ∨ M = 0 ∨ N = 0 ∨ (M - 1, N - 1) ∈ Λ 0 ∨ (N - 1, L - 1) ∈ Λ 1 ∨ (L - 1, M - 1) ∈ Λ 2 :=
  hU.isIrreducible_iff.trans (isTight_box_iff.trans (and_iff_right hU.notMem))

/-- **The algebra `Y_{L,M,N}[Ψ]` acts faithfully** on every module of plane partitions: only the element zero of the
algebra acts by zero. The module need not be irreducible. -/
theorem annihilator_eq_bot : VertexModule.annihilator K (brstCorner L M N Ψ).carrier U = ⊥ :=
  IsPlanePartitionModule.annihilator_eq_bot (linearIndependent_of_irrational hΨ) (brstHom_surjective hΨ L M N)
    (ker_brstHom hΨ L M N).ge hU

/-- **Uniqueness.** Two modules of plane partitions of `Y_{L,M,N}[Ψ]` with the same legs are isomorphic. -/
theorem exists_linearEquiv (hU' : IsCornerPlanePartitionModule hΨ L M N Λ U') :
    ∃ e : U ≃ₗ[K] U', VertexModule.IsHom K (brstCorner L M N Ψ).carrier e.toLinearMap := by
  let _ := VertexModule.comap (M := U) (brstHom hΨ L M N)
  let _ := VertexModule.comap (M := U') (brstHom hΨ L M N)
  obtain ⟨e, he⟩ := IsPlanePartitionModule.exists_linearEquiv (linearIndependent_of_irrational hΨ) hU hU'
  exact ⟨e, (VertexModule.isHom_comap_iff _ (brstHom_surjective hΨ L M N)).mp he⟩

/-- **Classification.** Two modules of plane partitions of `Y_{L,M,N}[Ψ]` with the legs `Λ` and `Λ'` are isomorphic if
and only if `Λ = Λ'`. -/
theorem exists_linearEquiv_iff (hU' : IsCornerPlanePartitionModule hΨ L M N Λ' U') :
    (∃ e : U ≃ₗ[K] U', VertexModule.IsHom K (brstCorner L M N Ψ).carrier e.toLinearMap) ↔ Λ = Λ' := by
  refine ⟨fun ⟨e, he⟩ => ?_, fun h => hU.exists_linearEquiv (h ▸ hU')⟩
  let _ := VertexModule.comap (M := U) (brstHom hΨ L M N)
  let _ := VertexModule.comap (M := U') (brstHom hΨ L M N)
  exact ((IsPlanePartitionModule.exists_linearEquiv_iff (linearIndependent_of_irrational hΨ) hU hU').mp
    ⟨e, (VertexModule.isHom_comap_iff _ (brstHom_surjective hΨ L M N)).mpr he⟩).1

/-- **The module determines its legs.** If `U` is a module of plane partitions of `Y_{L,M,N}[Ψ]` for the legs `Λ` and
also for the legs `Λ'`, then `Λ = Λ'`. -/
theorem legs_unique (hU' : IsCornerPlanePartitionModule hΨ L M N Λ' U) : Λ = Λ' :=
  (hU.exists_linearEquiv_iff hU').mp ⟨.refl K U, fun _ _ _ => rfl⟩

/-- A module of `Y_{L,M,N}[Ψ]` that is isomorphic to a module of plane partitions is a module of plane partitions with
the same legs. -/
theorem of_linearEquiv {e : U ≃ₗ[K] U'} (he : VertexModule.IsHom K (brstCorner L M N Ψ).carrier e.toLinearMap) :
    IsCornerPlanePartitionModule hΨ L M N Λ U' := by
  let _ := VertexModule.comap (M := U) (brstHom hΨ L M N)
  let _ := VertexModule.comap (M := U') (brstHom hΨ L M N)
  exact IsPlanePartitionModule.of_linearEquiv hU
    ((VertexModule.isHom_comap_iff _ (brstHom_surjective hΨ L M N)).mpr he)

end IsCornerPlanePartitionModule

/-! ### Existence -/

section Existence

variable (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) (L M N : ℕ)

/-- **Existence.** The algebra `Y_{L,M,N}[Ψ]` has a module of plane partitions with the legs `Λ` if and only if the box
`(L, M, N)` lies outside of the legs, that is `(M, N) ∉ Λ₁`, `(N, L) ∉ Λ₂` and `(L, M) ∉ Λ₃` (`notMem_legs_iff`). By
`IsCornerPlanePartitionModule.exists_linearEquiv` it is unique up to isomorphism. -/
theorem exists_isCornerPlanePartitionModule_iff {Λ : Fin 3 → YoungDiagram} :
    (∃ (U : Type u) (_ : AddCommGroup U) (_ : Module K U) (_ : VertexModule K (brstCorner L M N Ψ).carrier U),
      IsCornerPlanePartitionModule hΨ L M N Λ U) ↔ ![L, M, N] ∉ (legs Λ).boxes := by
  refine ⟨fun ⟨U, _, _, _, hU⟩ => hU.notMem, fun h => ?_⟩
  have hε := linearIndependent_of_irrational hΨ
  obtain ⟨U, _, _, _, hU⟩ := exists_isPlanePartitionModule hε
    (brstLevel_spec (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) L M N) h
  -- the kernel of the homomorphism onto `Y_{L,M,N}[Ψ]` annihilates the module of `W_{1+∞}`
  have hk := (ker_brstHom hΨ L M N).le.trans (hU.boxIdeal_le_annihilator hε)
  refine ⟨U, _, _, VertexModule.descend _ (brstHom_surjective hΨ L M N) hk, ?_⟩
  rw [IsCornerPlanePartitionModule, VertexModule.comap_descend]
  exact hU

/-- **The algebra as a module of itself.** The algebra `Y_{L,M,N}[Ψ]`, on which it acts by its products, is the module
of plane partitions for the empty legs. -/
theorem isCornerPlanePartitionModule_adjoint :
    letI := VertexModule.adjoint K (brstCorner L M N Ψ).carrier
    IsCornerPlanePartitionModule hΨ L M N (fun _ => ⊥) (brstCorner L M N Ψ).carrier :=
  isPlanePartitionModule_homModule (linearIndependent_of_irrational hΨ) (brstHom_surjective hΨ L M N)
    (ker_brstHom hΨ L M N)

end Existence

end W1Infinity.BRST
