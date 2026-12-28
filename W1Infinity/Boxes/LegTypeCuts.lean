module

public import W1Infinity.Boxes.PlanePartitionModules
public import W1Infinity.Yangian.TensorAction

import Mathlib.RingTheory.Flat.Basic
import W1Infinity.Boxes.ExactAnnihilator
import W1Infinity.Boxes.LegTypeTensor
import W1Infinity.Boxes.LowestTensors
import W1Infinity.Boxes.LowestVectors
import W1Infinity.Boxes.StructureTheorem
import W1Infinity.Yangian.IrreducibleModule

/-!
# Modules of plane partitions from restriction maps, for all boxes

Let `K` be a field that contains `ℚ`, let `ε₁`, `ε₂` be linearly independent over `ℚ`, let `Λ` be a triple of Young
diagrams, and let `N` be a box outside of the legs `Λ`. The box `N` need not be tight. Let `U` be a module of `W_{1+∞}`
of the level `ψ` with `σ₃ψ + h_N = 0` that is bounded by `(Λ, N)` (`IsBounded`). This file gives conditions under which
`U` is a module of plane partitions (`IsPlanePartitionModule`).

* `IsBounded.isPlanePartitionModule`: **the criterion.** Let `U` be bounded by `(Λ, N)`. Suppose that `U` contains a
  vector `v ≠ 0` of the leg type `Λ` (`HasLegType`), and that the annihilator of every nonzero submodule of `U` is
  contained in the ideal of the box `N` (`IsBoxFaithful`). Then `U` is a module of plane partitions for `Λ` and `N`.

**Annihilators.**

* `IsTightModule.isBoxFaithful`: the irreducible module for a tight box satisfies the condition on the annihilators.
* `IsBoxFaithful.of_tensor_left`, `IsBoxFaithful.of_tensor_right`: let `U → M ⊗ X` or `U → X ⊗ M` be an injective
  homomorphism, where `M` is the irreducible module for a tight box, and let `X` satisfy the condition for a second box.
  Then `U` satisfies the condition for the sum of the boxes.

**The leg type.** The relations of the legs are the relations between the vectors `e_{j₁} ⋯ e_{jₙ} v₀`, where `v₀` is
the highest weight vector of the module of all plane partitions with the legs `Λ` (`HasLegRelations`).

* `IsBounded.hasLegRelations`: let `v` be a lowest vector of `U`. If every plane partition that contains a box
  `c = N + k(1,1,1)` outside of the legs has more than `d` boxes outside of the legs, then `v` satisfies the relations
  up to the degree `d`. This holds if one coordinate of `N` is large and another one is fixed
  (`lt_size_boxExtension_legs`).
* `IsBounded.exists_hasLegRelations_of_tensor`: **one step.** Let `U'` be a module with a lowest vector for the legs `Λ`
  that satisfies the relations up to the degree `d`. Let `U' → U ⊗ P` be an injective homomorphism, where `P` is the
  irreducible module for the empty legs and a box `N'`. Then `U` contains a lowest vector that satisfies the relations
  up to the degree `d`.
* `hasLegType_of_family`: **the leg type from larger boxes.** Let `U_s`, `s = 0, 1, 2, …`, be modules at the levels of
  the boxes `N + sN'` that are bounded by `(Λ, N + sN')`, with lowest vectors, where `N'` has a zero coordinate and a
  coordinate different from zero. Let there be injective homomorphisms `U_{s+1} → U_s ⊗ P_s`, where `P_s` is the
  irreducible module for the empty legs and the box `N'`. Then the lowest vectors of `U₀` have the leg type `Λ`.

*Proof.* The criterion is the structure theorem `structure_of_hasLegType`. The statements on annihilators follow from
`annihilator_legs` and from the theorems on tensor products in `W1Infinity.Boxes.FaithfulTensor`. The first statement on
the leg type is `hasLegRelations_of_finrank`. For the step let `Ω'` be the lowest vector of `U'`. Its image in `U ⊗ P`
has the form `x ⊗ w`, where `x` is a lowest vector of `U` and `w` the highest weight vector of `P`
(`IsBounded.exists_eq_tmul_left`), because `N` cuts the legs `Λ` without missing boxes. The relations for `x ⊗ w` imply
those for `x` (`HasLegRelations.of_tmul`). For the last statement let `d` be given. For large `s` the relations up to
the degree `d` hold in `U_s`. By descending induction they hold in `U₀`. All lowest vectors of `U₀` are proportional, so
the relations of all degrees hold.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA W1Inf BoxSet
open VertexModule (IsSubmodule IsHom IsIrreducible)
open scoped TensorProduct

universe u

attribute [local instance] tensorModule

/-! ### Annihilators -/

section Faithful

variable {K : Type u} [Field K] [Algebra ℚ K] {ε₁ ε₂ : K} {hε : LinearIndependent ℚ ![ε₁, ε₂]} {ψ χ κ : K}
  {Λ : Fin 3 → YoungDiagram} {N N₁ N₂ : Box} {M X U : Type*} [AddCommGroup M] [Module K M] [AddCommGroup X] [Module K X]
  [AddCommGroup U] [Module K U]

/-- **The annihilator of the irreducible module for a tight box** `N` is the ideal of `N`. So every element that
annihilates a vector different from zero belongs to this ideal. -/
theorem IsTightModule.isBoxFaithful [VertexModule K (W1Inf K ε₁ ε₂ ψ) M] (hM : IsTightModule ε₁ ε₂ ψ Λ N M) :
    IsBoxFaithful hε ψ N M := by
  obtain ⟨hN, hNt, hirr, v, hv0, ω, hv, hω⟩ := hM
  refine .of_isIrreducible hirr ?_
  rw [annihilator_legs hε hN hirr hv hv0 hω, show (legs Λ).firstOutside N = N from hNt]

/-- **Homomorphisms to a tensor product, with an irreducible first factor.** Let `M` be the irreducible module of level
`ψ` for a tight box `N₁`. Let `X` be a module of level `χ`, let `σ₃χ + h_{N₂} = 0`, and let the annihilator of every
nonzero submodule of `X` be contained in the ideal of the box `N₂`. If a module `U` of level `κ = ψ + χ` has an
injective homomorphism to `M ⊗ X`, then the annihilator of every nonzero submodule of `U` is contained in the ideal of
the box `N₁ + N₂`. -/
theorem IsBoxFaithful.of_tensor_left (hκ : κ = ψ + χ) (hN : N₁ + N₂ = N) [VertexModule K (W1Inf K ε₁ ε₂ ψ) M]
    [VertexModule K (W1Inf K ε₁ ε₂ χ) X] [VertexModule K (W1Inf K ε₁ ε₂ κ) U] (hM : IsTightModule ε₁ ε₂ ψ Λ N₁ M)
    (hχ : sigma₃ ε₁ ε₂ * χ + boxWeight ε₁ ε₂ N₂ = 0) (hX : IsBoxFaithful hε χ N₂ X) {g : U →ₗ[K] M ⊗[K] X}
    (hg : letI := castModule ε₁ ε₂ hκ (M ⊗[K] X); IsHom K (W1Inf K ε₁ ε₂ κ) g) (hi : Function.Injective g) :
    IsBoxFaithful hε κ N U := by
  subst hκ hN
  obtain ⟨hψ, hNt, hirr, v, hv0, ω, hv, hω⟩ := hM
  exact (hX.tensor_left hψ hχ hirr hv hv0 (by
    rw [annihilator_legs hε hψ hirr hv hv0 hω, show (legs Λ).firstOutside N₁ = N₁ from hNt])).of_injective hg hi

/-- **Homomorphisms to a tensor product, with an irreducible second factor.** Let `P` be the irreducible module of level
`χ` for a tight box `N₂`. Let `X` be a module of level `ψ`, let `σ₃ψ + h_{N₁} = 0`, and let the annihilator of every
nonzero submodule of `X` be contained in the ideal of the box `N₁`. If a module `U` of level `κ = ψ + χ` has an
injective homomorphism to `X ⊗ P`, then the annihilator of every nonzero submodule of `U` is contained in the ideal of
the box `N₁ + N₂`. -/
theorem IsBoxFaithful.of_tensor_right (hκ : κ = ψ + χ) (hN : N₁ + N₂ = N) [VertexModule K (W1Inf K ε₁ ε₂ ψ) X]
    [VertexModule K (W1Inf K ε₁ ε₂ χ) M] [VertexModule K (W1Inf K ε₁ ε₂ κ) U]
    (hψ : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ N₁ = 0) (hX : IsBoxFaithful hε ψ N₁ X)
    (hM : IsTightModule ε₁ ε₂ χ Λ N₂ M) {g : U →ₗ[K] X ⊗[K] M}
    (hg : letI := castModule ε₁ ε₂ hκ (X ⊗[K] M); IsHom K (W1Inf K ε₁ ε₂ κ) g) (hi : Function.Injective g) :
    IsBoxFaithful hε κ N U := by
  subst hκ hN
  obtain ⟨hχ, hNt, hirr, v, hv0, ω, hv, hω⟩ := hM
  exact (hX.tensor_right hψ hχ hirr hv hv0 (by
    rw [annihilator_legs hε hχ hirr hv hv0 hω, show (legs Λ).firstOutside N₂ = N₂ from hNt])).of_injective hg hi

end Faithful

/-! ### The size of the plane partitions that contain a box on the line of `N` -/

/-- **Large boxes.** Let the box `c` lie outside of the legs `Λ` and on the line of the box `N`, and suppose that
`Nᵢ ≥ d + Nⱼ + max(A, B)` for two directions `i` and `j`. Here `A` is the length of the first row of `Λ (i + 1)`, and
`B` is the length of the first column of `Λ (i + 2)`. Then every plane partition with the legs `Λ` that contains `c` has
more than `d` boxes outside of the legs. -/
theorem lt_size_boxExtension_legs {Λ : Fin 3 → YoungDiagram} {N c : Box} {i j : Fin 3} {d : ℕ}
    (hc : c ∉ (legs Λ).boxes) (hNc : SameLine N c)
    (hd : d + N j + max ((Λ (i + 1)).rowLen 0) ((Λ (i + 2)).colLen 0) ≤ N i) : d < (boxExtension (legs Λ) c).size := by
  rw [size_boxExtension]
  obtain ⟨k, hk⟩ := sameLine_iff.mp hNc
  have h1 := le_ncard_Iic_sdiff_legs hc i
  have h2 := hk i
  have h3 := hk j
  omega

/-! ### Relations of the legs -/

section Relations

variable {K : Type u} [Field K] [Algebra ℚ K] {ε₁ ε₂ : K} {hε : LinearIndependent ℚ ![ε₁, ε₂]} {ψ χ κ : K}
  {Λ : Fin 3 → YoungDiagram} {N N' : Box}

/-- **Relations in a bounded module.** Let `U` be bounded by `(Λ, N)`, and let `v` be a lowest vector of `U`. Suppose
that every plane partition with the legs `Λ` that contains a box `c` outside of the legs with `σ₃ψ + h_c = 0` has more
than `d` boxes outside of the legs. Then `v` satisfies the relations of the legs up to the degree `d`. -/
theorem IsBounded.hasLegRelations {U : Type*} [AddCommGroup U] [Module K U] [VertexModule K (W1Inf K ε₁ ε₂ ψ) U]
    (hU : IsBounded ε₁ ε₂ ψ Λ N U) {v : U} (hv : IsLowestVector ε₁ ε₂ ψ Λ v) {d : ℕ}
    (hline : ∀ c ∉ (legs Λ).boxes, sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ c = 0 → d < (boxExtension (legs Λ) c).size) :
    HasLegRelations hε ψ Λ d v := by
  have h1 := hv.modeL_zero (sigma₃_ne_zero_of_independent hε)
  obtain ⟨hv0, ω, hv, hω⟩ := hv
  refine hasLegRelations_of_finrank hv hv0 hω h1 hline fun n _ => (hU.2 n).imp_right fun h => h.trans ?_
  -- there are at most as many plane partitions without the box `N` as there are plane partitions
  exact Nat.card_le_card_of_injective (β := {T : SkewPartition (legs Λ) // T.size = n}) (fun T => ⟨T.1.1, T.2⟩)
    fun T T' e => Subtype.ext (Subtype.ext (congrArg (fun t : {T : SkewPartition (legs Λ) // T.size = n} => t.1) e))

/-- **One step to a smaller box.** Let `N` be a box outside of the legs `Λ`, and let `σ₃ψ + h_N = 0`. Let `U` be a
module of level `ψ` that is bounded by `(Λ, N)`. Let `P` be the irreducible module of level `χ` for the empty legs and a
box `N'`. Let `U'` be a module of level `κ = ψ + χ`, let `u'` be a lowest vector of `U'` for the legs `Λ` that satisfies
the relations of the legs up to the degree `d`, and let `g : U' → U ⊗ P` be an injective homomorphism. Then `U` contains
a lowest vector that satisfies the relations of the legs up to the degree `d`. -/
theorem IsBounded.exists_hasLegRelations_of_tensor (hκ : κ = ψ + χ) (hN : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ N = 0)
    (hNΛ : N ∉ (legs Λ).boxes) {U U' P : Type*} [AddCommGroup U] [Module K U] [AddCommGroup U'] [Module K U']
    [AddCommGroup P] [Module K P] [VertexModule K (W1Inf K ε₁ ε₂ ψ) U] [VertexModule K (W1Inf K ε₁ ε₂ κ) U']
    [VertexModule K (W1Inf K ε₁ ε₂ χ) P] (hU : IsBounded ε₁ ε₂ ψ Λ N U)
    (hP : IsTightModule ε₁ ε₂ χ (fun _ => ⊥) N' P) {u' : U'} (hu' : IsLowestVector ε₁ ε₂ κ Λ u') {d : ℕ}
    (h : HasLegRelations hε κ Λ d u') {g : U' →ₗ[K] U ⊗[K] P}
    (hg : letI := castModule ε₁ ε₂ hκ (U ⊗[K] P); IsHom K (W1Inf K ε₁ ε₂ κ) g) (hi : Function.Injective g) :
    ∃ u : U, IsLowestVector ε₁ ε₂ ψ Λ u ∧ HasLegRelations hε ψ Λ d u := by
  subst hκ
  obtain ⟨w, hw⟩ := hP.hasLowest
  have hgen := hP.generated_eq_top hw
  -- the cut of the legs `Λ` at `N` is trivial
  rw [← outerLegs_of_notMem hNΛ] at hU
  rw [← innerLegs_of_notMem hNΛ] at hw
  obtain ⟨u, hu, e⟩ := hU.exists_eq_tmul_left hε hN (missingBoxes_of_notMem hNΛ) hw hgen
    (hu'.map hg fun h0 => hu'.1 (hi (h0.trans (map_zero g).symm)))
  rw [outerLegs_of_notMem hNΛ] at hu
  refine ⟨u, hu, ?_⟩
  obtain ⟨-, ω, hu, -⟩ := hu
  obtain ⟨hw0, θ, hw, -⟩ := hw
  exact .of_tmul hu hw hw0 hgen (e ▸ h.map hg.map_yangianE)

/-- A multiple of a vector that satisfies the relations of the legs up to the degree `d` satisfies them, too. -/
theorem HasLegRelations.smul {U : Type*} [AddCommGroup U] [Module K U] [VertexModule K (W1Inf K ε₁ ε₂ ψ) U] {d : ℕ}
    {u : U} (h : HasLegRelations hε ψ Λ d u) (c : K) : HasLegRelations hε ψ Λ d (c • u) := by
  have h1 := h.map (ψ' := ψ) (U' := U) (g := c • LinearMap.id) fun j x => by
    rw [LinearMap.smul_apply, LinearMap.id_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul]
  rwa [LinearMap.smul_apply, LinearMap.id_apply] at h1

section Family

/-! In this section `N'` is a box with `N'ⱼ = 0` and `N'ᵢ ≠ 0` for some directions `i` and `j`, for example a unit
vector, and `N_s`, `s = 0, 1, 2, …`, are boxes with `N_{s+1} = N_s + N'`. The modules `U_s` have the levels `ψ_s` with
`σ₃ψ_s + h_{N_s} = 0`. They are bounded by `(Λ, N_s)` and contain lowest vectors. -/

variable {N : ℕ → Box} (hN : ∀ s, N s + N' = N (s + 1)) {i j : Fin 3} (hi : N' i ≠ 0) (hj : N' j = 0) {ψ : ℕ → K}
  (hlev : ∀ s, sigma₃ ε₁ ε₂ * ψ s + boxWeight ε₁ ε₂ (N s) = 0) {U P : ℕ → Type*} [∀ s, AddCommGroup (U s)]
  [∀ s, Module K (U s)] [∀ s, VertexModule K (W1Inf K ε₁ ε₂ (ψ s)) (U s)]
  (hU : ∀ s, IsBounded ε₁ ε₂ (ψ s) Λ (N s) (U s))

include hN hi hj hlev hU in
/-- **Relations for large boxes.** For every degree `d` there is a number `s` such that `U_s` contains a lowest vector
that satisfies the relations of the legs up to the degree `d`. For if `s` is large, then every plane partition that
contains a box on the line of `N_s` outside of the legs has more than `d` boxes outside of the legs. -/
private theorem exists_hasLegRelations_of_family (hU' : ∀ s, HasLowest ε₁ ε₂ (ψ s) Λ (U s)) (d : ℕ) :
    ∃ s, ∃ u : U s, IsLowestVector ε₁ ε₂ (ψ s) Λ u ∧ HasLegRelations hε (ψ s) Λ d u := by
  have h1 : ∀ s k, N s k = N 0 k + s * N' k := fun s k => by
    induction s with
    | zero => rw [Nat.zero_mul, Nat.add_zero]
    | succ s ih => rw [← hN, Pi.add_apply, ih, Nat.succ_mul, Nat.add_assoc]
  obtain ⟨s, hs⟩ : ∃ s, s = d + N 0 j + max ((Λ (i + 1)).rowLen 0) ((Λ (i + 2)).colLen 0) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ := hU' s
  refine ⟨s, u, hu, (hU s).hasLegRelations hu fun c hc hcψ => lt_size_boxExtension_legs (N := N s) (i := i) (j := j) hc
    ((boxWeight_eq_iff_sameLine hε).mp (add_left_cancel (hcψ.trans (hlev s).symm))) ?_⟩
  rw [h1 s i, h1 s j, hj, Nat.mul_zero, Nat.add_zero, ← hs]
  exact (Nat.le_mul_of_pos_right s (Nat.pos_of_ne_zero hi)).trans (Nat.le_add_left _ _)

variable [∀ s, AddCommGroup (P s)] [∀ s, Module K (P s)] [∀ s, VertexModule K (W1Inf K ε₁ ε₂ χ) (P s)]
  (hψ : ∀ s, ψ (s + 1) = ψ s + χ) (hP : ∀ s, IsTightModule ε₁ ε₂ χ (fun _ => ⊥) N' (P s))
  (hg : ∀ s, ∃ g : U (s + 1) →ₗ[K] U s ⊗[K] P s, (letI := castModule ε₁ ε₂ (hψ s) (U s ⊗[K] P s)
    IsHom K (W1Inf K ε₁ ε₂ (ψ (s + 1))) g) ∧ Function.Injective g)

include hlev hU hP hg in
/-- **Descent.** Let `P_s` be the irreducible modules for the empty legs and the box `N'`, and suppose that there are
injective homomorphisms `U_{s+1} → U_s ⊗ P_s` for all `s`. If some `U_s` contains a lowest vector that satisfies the
relations of the legs up to the degree `d`, then so does `U₀`. -/
private theorem exists_hasLegRelations_zero (hNΛ : ∀ s, N s ∉ (legs Λ).boxes) {d : ℕ} (s : ℕ) :
    (∃ u : U s, IsLowestVector ε₁ ε₂ (ψ s) Λ u ∧ HasLegRelations hε (ψ s) Λ d u) →
      ∃ u : U 0, IsLowestVector ε₁ ε₂ (ψ 0) Λ u ∧ HasLegRelations hε (ψ 0) Λ d u := by
  induction s with
  | zero => exact id
  | succ s ih =>
    rintro ⟨u, hu, hd⟩
    obtain ⟨g, hg, hgi⟩ := hg s
    exact ih ((hU s).exists_hasLegRelations_of_tensor (hψ s) (hlev s) (hNΛ s) (hP s) hu hd hg hgi)

include hN hi hj hlev hU hP hg in
/-- **The leg type from larger boxes.** Let `N'` be a box with `N'ⱼ = 0` and `N'ᵢ ≠ 0` for some directions `i` and `j`,
for example a unit vector, and let `N_s`, `s = 0, 1, 2, …`, be boxes with `N_{s+1} = N_s + N'`, where `N₀` lies outside
of the legs `Λ`. Let `U_s` be modules of the levels `ψ_s` with `σ₃ψ_s + h_{N_s} = 0` that are bounded by `(Λ, N_s)` and
contain lowest vectors. Let `P_s` be the irreducible modules for the empty legs and the box `N'`. Suppose that there are
injective homomorphisms `U_{s+1} → U_s ⊗ P_s` for all `s`. Then every lowest vector of `U₀` has the leg type `Λ`. -/
theorem hasLegType_of_family (hNΛ : N 0 ∉ (legs Λ).boxes) (hU' : ∀ s, HasLowest ε₁ ε₂ (ψ s) Λ (U s)) {v : U 0}
    (hv : IsLowestVector ε₁ ε₂ (ψ 0) Λ v) : HasLegType hε (ψ 0) Λ v := by
  have hσ := sigma₃_ne_zero_of_independent hε
  refine hasLegType_iff.mpr ⟨hv.2, fun d => ?_⟩
  have h1 : ∀ s, N s ∉ (legs Λ).boxes := fun s => by
    induction s with
    | zero => exact hNΛ
    | succ s ih => exact fun h => ih ((legs Λ).isLowerSet (hN s ▸ le_add_of_nonneg_right zero_le) h)
  obtain ⟨s, hs⟩ := exists_hasLegRelations_of_family (hε := hε) hN hi hj hlev hU hU' d
  obtain ⟨u, hu, hd⟩ := exists_hasLegRelations_zero hlev hU hψ hP hg h1 s hs
  -- the lowest vectors of `U₀` are proportional
  obtain ⟨c, rfl⟩ := (hU 0).exists_eq_smul_of_modeL_zero hu.1 (hu.modeL_zero hσ) (hv.modeL_zero hσ)
  exact hd.smul c

end Family

/-- **The criterion for modules of plane partitions.** Let `N` be a box outside of the legs `Λ`, and let
`σ₃ψ + h_N = 0`. Let `U` be a module of level `ψ` that is bounded by the numbers of the plane partitions with the legs
`Λ` that do not contain `N`. Suppose that the annihilator of every nonzero submodule of `U` is contained in the ideal of
the box `N`, and that `U` contains a vector `v ≠ 0` of the leg type `Λ`. Then `U` is generated by `v`, and it has a
basis that is labelled by these plane partitions. -/
theorem IsBounded.isPlanePartitionModule {U : Type*} [AddCommGroup U] [Module K U] [VertexModule K (W1Inf K ε₁ ε₂ ψ) U]
    (hU : IsBounded ε₁ ε₂ ψ Λ N U) (hN : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ N = 0) (hNΛ : N ∉ (legs Λ).boxes)
    (hf : IsBoxFaithful hε ψ N U) {v : U} (hv0 : v ≠ 0) (hv : HasLegType hε ψ Λ v) :
    IsPlanePartitionModule ε₁ ε₂ ψ Λ N U := by
  have h1 : IsLowestVector ε₁ ε₂ ψ Λ v := ⟨hv0, _, hv.isHighestWeight, highestPsi_legsModule hε ψ Λ⟩
  obtain ⟨h2, h3, -⟩ := structure_of_hasLegType hε hN hNΛ hv (hf v hv0)
    (h1.modeL_zero (sigma₃_ne_zero_of_independent hε)) hU.1 hU.2
  exact ⟨hN, hNΛ, v, h1, h2, h3⟩

end Relations

end W1Infinity
