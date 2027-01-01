module

public import W1Infinity.Boxes.Legs.LegWeights

import Mathlib.Algebra.CharP.Algebra
import W1Infinity.Boxes.Annihilators.ExactAnnihilator
import W1Infinity.Yangian.HighestWeight.Classification

/-!
# The degenerate modules of the corner algebras

Let `K` be a field that contains `ℚ`, let `ε₁ + ε₂ + ε₃ = 0`, and let `Ψ = -ε₂/ε₁` be irrational. Modules of the corner
algebra `Y_{N₁N₂N₃}` are regarded as modules of `W_{1+∞}` through the homomorphism `toY` from `W_{1+∞}` onto
`Y_{N₁N₂N₃}`. Let `Λ` be a triple of Young diagrams, and let `N = (N₁, N₂, N₃)`.

* `exists_corner_module_iff`: `Y_{N₁N₂N₃}` has an irreducible module with a highest weight vector and with the
  function of `legs Λ` if and only if the box `N` does not belong to `legs Λ`. This means that `(N₂, N₃) ∉ Λ₁`,
  `(N₃, N₁) ∉ Λ₂` and `(N₁, N₂) ∉ Λ₃` (`notMem_legs_iff`).
* `exists_linearEquiv_corner_iff`: an irreducible module of `Y_{N₁N₂N₃}` with a highest weight vector is determined by
  the eigenvalues of the `ψ_n`, up to isomorphism. This holds for every `Ψ`.
* `exists_basis_corner_module`: every irreducible module of `Y_{N₁N₂N₃}` with the function of `legs Λ` has a basis
  labelled by the plane partitions with the asymptotic Young diagrams `Λ` that do not contain the first box on the
  line of `N` in the direction `(1,1,1)` outside of the legs. The conformal weight of the highest weight vector is
  `legsWeight`, and the dimension of the `n`-th eigenspace of `L₀` is the number of these plane partitions with `n`
  boxes outside of the legs. For the quantum toroidal algebra see Feigin, Jimbo, Miwa and Mukhin, arXiv:1110.5310, §3.4.
* `exists_basis_corner_module_of_eq_zero`: if one of the numbers `Nᵢ` is zero, this first box is `N`. So the labels are
  the plane partitions with the asymptotic Young diagrams `Λ` that do not contain the box `N`.
* `annihilator_corner_eq_bot`: the module is a faithful module of `Y_{N₁N₂N₃}`, if `N` is the first box on its line
  outside of the legs. In general, it is a faithful module of the corner algebra of this first box
  (`boxIdeal_le_annihilator_legs`, `annihilator_legs`).

If one of the numbers `Nᵢ` is zero, the dimensions of the eigenspaces are the numbers that D. Gaiotto and M. Rapčák
conjectured in arXiv:1703.00982, Section 9.4, for the characters of the degenerate modules of `Y_{N₁N₂N₃}`. They define
the modules by line operators, for several nonempty diagrams as fusion products. If at least one of the three diagrams
is empty, `W1Infinity.BRST.brstLine` defines the module, up to triality, as a BRST cohomology with coefficients in Weyl
modules. It is the module of the plane partitions with the asymptotic Young diagrams `Λ` that do not contain the box `N`
(`W1Infinity.BRST.exists_YAlgebra_equiv_brstLine` for `Λ₁ = ∅`, in general `W1Infinity.BRST.exists_brstLine_of_legs`).
So, if some `Nᵢ` is zero, it is the irreducible module of this file. For three nonempty diagrams
`W1Infinity.BRST.brstFlowLine` is such a definition for some `Λ`, and, up to triality, for all `Λ` if some `Nᵢ` is zero
(`W1Infinity.BRST.exists_brstFlowLine_of_mul_eq_zero`). That these modules are the fusion products is not proved.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools VertexSuperAlgebra GeneratingFunctions W1Infinity.W1Inf BoxSet
open VertexModule (IsIrreducible IsHom annihilator)

universe u

section Corner

variable {K : Type u} [Field K] [Algebra ℚ K] {ε₁ ε₂ ε₃ : Kˣ} (h : (ε₁ : K) + ε₂ + ε₃ = 0) {N₁ N₂ N₃ : ℕ}

/-- **Uniqueness.** Two irreducible modules of `Y_{N₁N₂N₃}` with highest weight vectors `v ≠ 0` and `v' ≠ 0` are
isomorphic if and only if the `ψ_n` have the same eigenvalues on `v` and `v'`. Here modules of `Y_{N₁N₂N₃}` are regarded
as modules of `W_{1+∞}`. -/
theorem exists_linearEquiv_corner_iff {M M' : Type*} [AddCommGroup M] [Module K M]
    [VertexModule K (YAlgebra ε₁ ε₂ ε₃ h N₁ N₂ N₃) M] [AddCommGroup M'] [Module K M']
    [VertexModule K (YAlgebra ε₁ ε₂ ε₃ h N₁ N₂ N₃) M'] {ω ω' : ℕ → K} {v : M} {v' : M'}
    (hv : letI := VertexModule.comap (M := M) (toY ε₁ ε₂ ε₃ h N₁ N₂ N₃)
      IsHighestWeight (ε₁ : K) ε₂ (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃) M ω v) (hv0 : v ≠ 0)
    (hM : IsIrreducible K (YAlgebra ε₁ ε₂ ε₃ h N₁ N₂ N₃) M)
    (hv' : letI := VertexModule.comap (M := M') (toY ε₁ ε₂ ε₃ h N₁ N₂ N₃)
      IsHighestWeight (ε₁ : K) ε₂ (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃) M' ω' v') (hv0' : v' ≠ 0)
    (hM' : IsIrreducible K (YAlgebra ε₁ ε₂ ε₃ h N₁ N₂ N₃) M') :
    (∃ e : M ≃ₗ[K] M', IsHom K (YAlgebra ε₁ ε₂ ε₃ h N₁ N₂ N₃) (e : M →ₗ[K] M')) ↔
      highestPsi (ε₁ : K) ε₂ (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃) ω =
        highestPsi (ε₁ : K) ε₂ (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃) ω' := by
  have hφ := toY_surjective ε₁ ε₂ ε₃ h N₁ N₂ N₃
  let := VertexModule.comap (M := M) (toY ε₁ ε₂ ε₃ h N₁ N₂ N₃)
  let := VertexModule.comap (M := M') (toY ε₁ ε₂ ε₃ h N₁ N₂ N₃)
  rw [← hv.exists_linearEquiv_iff_highestPsi hv0 ((VertexModule.isIrreducible_comap_iff _ hφ).mpr hM) hv' hv0'
    ((VertexModule.isIrreducible_comap_iff _ hφ).mpr hM')]
  exact exists_congr fun e => (VertexModule.isHom_comap_iff _ hφ).symm

variable (hε : LinearIndependent ℚ ![(ε₁ : K), ε₂]) {Λ : Fin 3 → YoungDiagram}

section Module

variable {M : Type*} [AddCommGroup M] [Module K M] [VertexModule K (YAlgebra ε₁ ε₂ ε₃ h N₁ N₂ N₃) M]
  (hM : IsIrreducible K (YAlgebra ε₁ ε₂ ε₃ h N₁ N₂ N₃) M) {ω : ℕ → K} {v : M}
  (hv : letI := VertexModule.comap (M := M) (toY ε₁ ε₂ ε₃ h N₁ N₂ N₃)
    IsHighestWeight (ε₁ : K) ε₂ (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃) M ω v) (hv0 : v ≠ 0)
  (hω : highestPsi (ε₁ : K) ε₂ (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃) ω =
    legsSeq (ε₁ : K) ε₂ (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃) Λ)

include h hε hM hv hv0 hω

/-- If `Y_{N₁N₂N₃}` has an irreducible module with the function of `legs Λ`, then the box `(N₁, N₂, N₃)` does not
belong to `legs Λ`. For the kernel of `W_{1+∞} → Y_{N₁N₂N₃}` acts by zero on such a module
(`boxIdeal_le_annihilator_legs_iff`). -/
theorem notMem_legs_of_corner_module : ![N₁, N₂, N₃] ∉ (legs Λ).boxes := by
  let := VertexModule.comap (M := M) (toY ε₁ ε₂ ε₃ h N₁ N₂ N₃)
  refine (boxIdeal_le_annihilator_legs_iff hε (sigma₃_mul_cornerLevel_add ε₁ ε₂ ε₃ h N₁ N₂ N₃)
    ((VertexModule.isIrreducible_comap_iff _ (toY_surjective ε₁ ε₂ ε₃ h N₁ N₂ N₃)).mpr hM) hv hv0 hω).mp ?_
  rw [← ker_corner ε₁ ε₂ ε₃ h hε, ← ker_toY]
  exact VertexModule.ker_le_annihilator_comap _

/-- **Faithful modules.** Let `Ψ = -ε₂/ε₁` be irrational, and let `(N₁, N₂, N₃)` be the first box on its line in the
direction `(1,1,1)` outside of the legs. Then every irreducible module of `Y_{N₁N₂N₃}` with the function of `legs Λ` is
faithful: no field of `Y_{N₁N₂N₃}` except zero acts by zero. -/
theorem annihilator_corner_eq_bot (hN : (legs Λ).firstOutside ![N₁, N₂, N₃] = ![N₁, N₂, N₃]) :
    annihilator K (YAlgebra ε₁ ε₂ ε₃ h N₁ N₂ N₃) M = ⊥ := by
  have hφ := toY_surjective ε₁ ε₂ ε₃ h N₁ N₂ N₃
  let := VertexModule.comap (M := M) (toY ε₁ ε₂ ε₃ h N₁ N₂ N₃)
  refine (Submodule.eq_bot_iff _).mpr fun y hy => ?_
  obtain ⟨a, rfl⟩ := hφ y
  have h1 : a ∈ annihilator K (W1Inf K (ε₁ : K) ε₂ (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃)) M :=
    VertexModule.mem_annihilator.mpr fun n => VertexModule.mem_annihilator.mp hy n
  rw [annihilator_legs hε (sigma₃_mul_cornerLevel_add ε₁ ε₂ ε₃ h N₁ N₂ N₃)
    ((VertexModule.isIrreducible_comap_iff _ hφ).mpr hM) hv hv0 hω, hN, ← ker_corner ε₁ ε₂ ε₃ h hε, ← ker_toY] at h1
  exact h1

/-- **The basis and the character of the degenerate modules.** Let `Ψ = -ε₂/ε₁` be irrational. Let `M` be an irreducible
module of `Y_{N₁N₂N₃}` with a highest weight vector `v ≠ 0` on which the `ψ_n` have the eigenvalues `legsSeq` for the
Young diagrams `Λ`. Then `M` has a basis `x_S`, labelled by the plane partitions `S = legs Λ ∪ T` with the asymptotic
Young diagrams `Λ` that do not contain the first box on the line of `(N₁, N₂, N₃)` in the direction `(1,1,1)` outside of
the legs.

The function of `x_S` is that of `v`, multiplied by `φ(u - h_b)` for every box `b` that is added to the legs. The
operator `L₀` has the eigenvalue `h + n` on `x_S`, where `n` is the number of these boxes, and `h` is the conformal
weight of `v` (`legsWeight`). So the dimension of its eigenspace for `h + n` is the number of the plane partitions of
this kind with `n` boxes outside of the legs. The action of the `e_j` and `f_j` is described in `exists_basis_legs`,
applied to `M` as a module of `W_{1+∞}`. -/
theorem exists_basis_corner_module :
    letI := VertexModule.comap (M := M) (toY ε₁ ε₂ ε₃ h N₁ N₂ N₃)
    ∃ x : Module.Basis {T : SkewPartition (legs Λ) // (legs Λ).firstOutside ![N₁, N₂, N₃] ∉ T.toBoxSet.boxes} K M,
      (∀ hT, x ⟨∅, hT⟩ = v) ∧
        (∀ T n, yangianPsi (ε₁ : K) ε₂ (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃) M n (x T) = Yangian.boxPsi (ε₁ : K) ε₂
          (legsSeq (ε₁ : K) ε₂ (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃) Λ) (T.1.weights (ε₁ : K) ε₂) n • x T) ∧
        (∀ T, modeL (ε₁ : K) ε₂ (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃) M 0 (x T) =
          (legsWeight (ε₁ : K) ε₂ (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃) Λ + T.1.size) • x T) ∧
        ∀ n : ℕ, Module.finrank K ((modeL (ε₁ : K) ε₂ (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃) M 0).eigenspace
          (legsWeight (ε₁ : K) ε₂ (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃) Λ + n)) =
            Nat.card {T : SkewPartition (legs Λ) //
              (legs Λ).firstOutside ![N₁, N₂, N₃] ∉ T.toBoxSet.boxes ∧ T.size = n} := by
  let := VertexModule.comap (M := M) (toY ε₁ ε₂ ε₃ h N₁ N₂ N₃)
  have _ : CharZero K := algebraRat.charZero K
  obtain ⟨x, _, _, h1, h2, -, -, -, -, h3⟩ := exists_basis_legs hε
    ((VertexModule.isIrreducible_comap_iff _ (toY_surjective ε₁ ε₂ ε₃ h N₁ N₂ N₃)).mpr hM) hv hv0 hω
  have hc := modeL_zero_legs (sigma₃_ne_zero_of_independent hε) hv hω
  let e : SkewStates (legs Λ) (ε₁ : K) ε₂ (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃) ≃
      {T : SkewPartition (legs Λ) // (legs Λ).firstOutside ![N₁, N₂, N₃] ∉ T.toBoxSet.boxes} :=
    Equiv.subtypeEquivRight fun T =>
      SkewPartition.forall_added_iff hε (sigma₃_mul_cornerLevel_add ε₁ ε₂ ε₃ h N₁ N₂ N₃)
  have he : ∀ T, x.reindex e T = x (e.symm T) := x.reindex_apply e
  have h4 : ∀ T, modeL (ε₁ : K) ε₂ (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃) M 0 (x.reindex e T) =
      (legsWeight (ε₁ : K) ε₂ (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃) Λ + T.1.size) • x.reindex e T := fun T =>
    he T ▸ h3 _ hc _
  refine ⟨x.reindex e, fun hT => (he _).trans (h1 _), fun T n => he T ▸ h2 _ n, h4, fun n => ?_⟩
  rw [finrank_eigenspace_of_basis _ h4]
  simp only [add_right_inj, Nat.cast_inj]
  exact Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ fun T : SkewPartition (legs Λ) => T.size = n)

/-- **The simple corner algebras.** Let moreover one of the numbers `N₁`, `N₂`, `N₃` be zero. Then the labels of the
basis in `exists_basis_corner_module` are the plane partitions with the asymptotic Young diagrams `Λ` that do not
contain the box `(N₁, N₂, N₃)`. -/
theorem exists_basis_corner_module_of_eq_zero (h0 : N₁ = 0 ∨ N₂ = 0 ∨ N₃ = 0) :
    letI := VertexModule.comap (M := M) (toY ε₁ ε₂ ε₃ h N₁ N₂ N₃)
    ∃ x : Module.Basis {T : SkewPartition (legs Λ) // ![N₁, N₂, N₃] ∉ T.toBoxSet.boxes} K M,
      (∀ hT, x ⟨∅, hT⟩ = v) ∧
        (∀ T n, yangianPsi (ε₁ : K) ε₂ (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃) M n (x T) = Yangian.boxPsi (ε₁ : K) ε₂
          (legsSeq (ε₁ : K) ε₂ (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃) Λ) (T.1.weights (ε₁ : K) ε₂) n • x T) ∧
        (∀ T, modeL (ε₁ : K) ε₂ (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃) M 0 (x T) =
          (legsWeight (ε₁ : K) ε₂ (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃) Λ + T.1.size) • x T) ∧
        ∀ n : ℕ, Module.finrank K ((modeL (ε₁ : K) ε₂ (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃) M 0).eigenspace
          (legsWeight (ε₁ : K) ε₂ (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃) Λ + n)) =
            Nat.card {T : SkewPartition (legs Λ) // ![N₁, N₂, N₃] ∉ T.toBoxSet.boxes ∧ T.size = n} := by
  have key := exists_basis_corner_module h hε hM hv hv0 hω
  rwa [firstOutside_eq_self (notMem_legs_of_corner_module h hε hM hv hv0 hω)
    (by simpa [Fin.exists_fin_succ] using h0)] at key

end Module

include hε in
/-- **The degenerate modules of the corner algebras.** Let `Ψ = -ε₂/ε₁` be irrational, and let `Λ` be a triple of
Young diagrams. The algebra `Y_{N₁N₂N₃}` has an irreducible module `M` with a highest weight vector on which the `ψ_n`
have the eigenvalues `legsSeq` for `Λ` if and only if the box `(N₁, N₂, N₃)` does not belong to `legs Λ`. The module
is unique up to isomorphism by `exists_linearEquiv_corner_iff`. For its basis and its character see
`exists_basis_corner_module`. -/
theorem exists_corner_module_iff :
    (∃ (M : Type u) (_ : AddCommGroup M) (_ : Module K M) (_ : VertexModule K (YAlgebra ε₁ ε₂ ε₃ h N₁ N₂ N₃) M)
      (ω : ℕ → K) (v : M), IsIrreducible K (YAlgebra ε₁ ε₂ ε₃ h N₁ N₂ N₃) M ∧ v ≠ 0 ∧
        letI := VertexModule.comap (M := M) (toY ε₁ ε₂ ε₃ h N₁ N₂ N₃)
        IsHighestWeight (ε₁ : K) ε₂ (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃) M ω v ∧
          highestPsi (ε₁ : K) ε₂ (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃) ω =
            legsSeq (ε₁ : K) ε₂ (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃) Λ) ↔ ![N₁, N₂, N₃] ∉ (legs Λ).boxes := by
  refine ⟨fun ⟨M, _, _, _, ω, v, hM, hv0, hv, hω⟩ => notMem_legs_of_corner_module h hε hM hv hv0 hω, fun hN => ?_⟩
  -- the irreducible module of `W_{1+∞}` is a module of the quotient `Y_{N₁N₂N₃}`
  obtain ⟨M, _, _, _, ω, v, hM, hv0, hv, hω⟩ := exists_irreducible_legs hε (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃) Λ
  have hφ := toY_surjective ε₁ ε₂ ε₃ h N₁ N₂ N₃
  have hk : LinearMap.ker (toY ε₁ ε₂ ε₃ h N₁ N₂ N₃).toLinearMap ≤ annihilator K (W1Inf K (ε₁ : K) ε₂ _) M := by
    rw [ker_toY, ker_corner ε₁ ε₂ ε₃ h hε]
    exact boxIdeal_le_annihilator_legs hε hN (sigma₃_mul_cornerLevel_add ε₁ ε₂ ε₃ h N₁ N₂ N₃) hM hv hv0 hω
  refine ⟨M, _, _, VertexModule.descend _ hφ hk, ω, v, VertexModule.isIrreducible_descend _ hφ hk hM, hv0, ?_⟩
  rw [VertexModule.comap_descend _ hφ hk]
  exact ⟨hv, hω⟩

end Corner

/-- The box `(N₁, N₂, N₃)` lies outside of the legs if and only if the Young diagrams do not contain the corresponding
corners. -/
theorem notMem_legs_iff {Λ : Fin 3 → YoungDiagram} {N₁ N₂ N₃ : ℕ} : ![N₁, N₂, N₃] ∉ (legs Λ).boxes ↔
    (N₂, N₃) ∉ Λ 0 ∧ (N₃, N₁) ∉ Λ 1 ∧ (N₁, N₂) ∉ Λ 2 := by
  simp [mem_legs_iff]

end W1Infinity
