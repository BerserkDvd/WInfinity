module

public import W1Infinity.BRST.LineOperators.CornerPlanePartitions
public import W1Infinity.Boxes.Modules.PlanePartitionTriality

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import W1Infinity.Boxes.Modules.ModuleTriality

/-!
# Triality for the modules of plane partitions of `Y_{L,M,N}[Ψ]`

Let `K` be a field that contains `ℚ`, and let `Ψ ∈ K` be irrational, that is, not a rational number. The algebra
`Y_{L,M,N}[Ψ]` (`brstCorner L M N Ψ`) of Gaiotto and Rapčák (arXiv:1703.00982) does not change under the permutations of
the numbers `L`, `M`, `N`, if `Ψ` is changed appropriately: the parameters `(ε₁, ε₂, ε₃) = (1, -Ψ, Ψ - 1)` are permuted
and multiplied by a common factor `t`. This file describes what happens to the modules of plane partitions
(`IsCornerPlanePartitionModule`) with arbitrary asymptotic Young diagrams `Λ = (Λ₁, Λ₂, Λ₃)`: **the permutation of the
three directions permutes the three diagrams.** A transposition of two directions also transposes all three diagrams,
because the two coordinates in every cross section are exchanged (`permLegs`).

**The general theorem.** Let `π` be a permutation of `{1, 2, 3}`, let the parameters `(1, -Ψ', Ψ' - 1)` be the numbers
`ε'ᵢ = tε_{π(i)}`, and let `(L', M', N')` be the permuted numbers. For every `π` there are such numbers `Ψ'` and `t`,
and `Ψ'` is irrational (`exists_permuted_parameters`).

* `exists_brstCorner_equiv_permLegs`: there is an isomorphism `g` from `Y_{L,M,N}[Ψ]` to `Y_{L',M',N'}[Ψ']` with
  `g(J) = tJ`, `g(T) = T`, `g(V) = t⁻¹V` and the following property. For all legs `Λ`, for every module `U` of plane
  partitions of `Y_{L,M,N}[Ψ]` with the legs `Λ`, and for every module `U'` of plane partitions of `Y_{L',M',N'}[Ψ']`
  with the permuted legs there is a linear bijection `e` from `U` to `U'` with `e(a₍ₙ₎u) = g(a)₍ₙ₎e(u)`. The isomorphism
  `g` is the same for all modules.
* `IsCornerPlanePartitionModule.exists_semilinearEquiv`: every isomorphism `g` with these values on `J`, `T`, `V` has
  this property.
* `IsCornerPlanePartitionModule.permute`: for such an isomorphism `g` every module of plane partitions with the legs `Λ`
  is, through `g⁻¹`, a module of plane partitions of `Y_{L',M',N'}[Ψ']` with the permuted legs.

**The transpositions.** For the line operators the three diagrams are written as `Λ = (ν, l, mᵗ)`. In each case there is
one isomorphism `g` of the algebras for all modules.

* `exists_brstCorner_equiv_legs_one_sub`, **the exchange of `M` and `N`**: `Y_{L,M,N}[Ψ] ≅ Y_{L,N,M}[1-Ψ]` with
  `g(J) = J`. The labels `(ν, l, m)` are mapped to `(νᵗ, m, l)`, so the legs `(ν, l, mᵗ)` are mapped to `(νᵗ, m, lᵗ)`.
* `exists_brstCorner_equiv_legs_inv`, **the exchange of `L` and `M`**: `Y_{L,M,N}[Ψ] ≅ Y_{M,L,N}[1/Ψ]` with
  `g(J) = -J/Ψ`. The labels `(ν, l, m)` are mapped to `(lᵗ, νᵗ, mᵗ)`, so the legs `(ν, l, mᵗ)` are mapped to
  `(lᵗ, νᵗ, m)`.
* `exists_brstCorner_equiv_legs_div_sub_one`, **the exchange of `L` and `N`**: `Y_{L,M,N}[Ψ] ≅ Y_{N,M,L}[Ψ/(Ψ-1)]` with
  `g(J) = J/(Ψ - 1)`. The labels `(ν, l, m)` are mapped to `(m, lᵗ, ν)`, so the legs `(ν, l, mᵗ)` are mapped to
  `(m, lᵗ, νᵗ)`.

*Proof.* The algebra `Y_{L,M,N}[Ψ]` is the quotient of `W_{1+∞}` for the parameters `(1, -Ψ, Ψ - 1)` by the ideal of the
box `(L, M, N)`, and `W_{1+∞}` depends only on the symmetric functions of the parameters, up to a common factor
(`exists_equiv_of_permute`). A permutation of the parameters permutes the legs and the box of a module of plane
partitions (`IsPlanePartitionModule.permute`). A module of plane partitions is determined by its legs and its box.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open VertexAlgebraTools GeneratingFunctions W1Infinity.W1Inf

universe u v w

variable {K : Type u} [Field K] [Algebra ℚ K]

/-! ### All permutations -/

/-- **Every permutation occurs.** Let `Ψ` be irrational, let `ε = (1, -Ψ, Ψ - 1)`, and let `π` be a permutation of
`{1, 2, 3}`. There are an irrational number `Ψ'` and a factor `t ≠ 0` such that the parameters `(1, -Ψ', Ψ' - 1)` are
the numbers `tε_{π(i)}`, namely `Ψ' = -ε_{π(2)}/ε_{π(1)}` and `t = 1/ε_{π(1)}`. -/
theorem exists_permuted_parameters {Ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) (π : Equiv.Perm (Fin 3)) :
    ∃ Ψ' t : K, (∀ r : ℚ, algebraMap ℚ K r ≠ Ψ') ∧ t ≠ 0 ∧
      ∀ i, ![1, -Ψ', eps₃ 1 (-Ψ')] i = t * ![1, -Ψ, eps₃ 1 (-Ψ)] (π i) := by
  have hε := linearIndependent_of_irrational hΨ
  set ε : Fin 3 → K := ![1, -Ψ, eps₃ 1 (-Ψ)] with h
  have h0 : ∀ i, ε i ≠ 0 := fun i h1 => sigma₃_ne_zero_of_independent hε (by
    rw [← prod_eps_eq 1 (-Ψ) i, ← h, h1, zero_mul, zero_mul])
  have hsum : ε (π 0) + ε (π 1) + ε (π 2) = 0 := by
    rw [← Fin.sum_univ_three (fun i => ε (π i)), Equiv.sum_comp π ε, Fin.sum_univ_three]
    change 1 + -Ψ + (-1 - -Ψ) = 0
    ring
  have ht : (ε (π 0))⁻¹ ≠ 0 := inv_ne_zero (h0 _)
  obtain ⟨Ψ', hΨ'⟩ : ∃ Ψ', -Ψ' = (ε (π 0))⁻¹ * ε (π 1) := ⟨_, neg_neg _⟩
  have hπ : ∀ i, ![1, -Ψ', eps₃ 1 (-Ψ')] i = (ε (π 0))⁻¹ * ε (π i) :=
    (BoxSet.forall_fin_three 0).mpr ⟨(inv_mul_cancel₀ (h0 _)).symm, hΨ', by
      change -1 - -Ψ' = (ε (π 0))⁻¹ * ε (π 2)
      linear_combination -hΨ' - (ε (π 0))⁻¹ * hsum + inv_mul_cancel₀ (h0 (π 0))⟩
  refine ⟨Ψ', _, fun r hr => ?_, ht, hπ⟩
  -- the parameters `1` and `-Ψ'` are linearly independent over `ℚ`
  have h1 := LinearIndependent.pair_iff.mp (linearIndependent_permute hπ ht hε) r 1 (by
    rw [one_smul, ← hr, Algebra.smul_def, mul_one, add_neg_cancel])
  exact one_ne_zero h1.2

namespace IsCornerPlanePartitionModule

variable {Ψ Ψ' t : K} {hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ} (hΨ' : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ') (ht : t ≠ 0)
  {π : Equiv.Perm (Fin 3)} (hπ : ∀ i, ![1, -Ψ', eps₃ 1 (-Ψ')] i = t * ![1, -Ψ, eps₃ 1 (-Ψ)] (π i)) {L M N L' M' N' : ℕ}
  (hN : (![L, M, N] : Box) ∘ π = ![L', M', N'])
  {g : VertexAlgEquiv K (brstCorner L M N Ψ).carrier (brstCorner L' M' N' Ψ').carrier}
  (hJ : g (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 0) =
    t • brstField L' M' N' (ne_zero_of_irrational hΨ') (ne_one_of_irrational hΨ') 0)
  (hT : g (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 1) =
    brstField L' M' N' (ne_zero_of_irrational hΨ') (ne_one_of_irrational hΨ') 1)
  (hV : g (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 2) =
    t⁻¹ • brstField L' M' N' (ne_zero_of_irrational hΨ') (ne_one_of_irrational hΨ') 2)
  {Λ : Fin 3 → YoungDiagram} {U U' : Type*} [AddCommGroup U] [Module K U]
  [VertexModule K (brstCorner L M N Ψ).carrier U] [AddCommGroup U'] [Module K U']
  [VertexModule K (brstCorner L' M' N' Ψ').carrier U']

include ht hπ hN hJ hT hV

/-- **Triality permutes the legs.** Let `ε = (1, -Ψ, Ψ - 1)`, and let the parameters `(1, -Ψ', Ψ' - 1)` be the numbers
`tε_{π(i)}` for a permutation `π`. Let the numbers `(L', M', N')` arise from `(L, M, N)` by the same permutation, and
let `g` be an isomorphism from `Y_{L,M,N}[Ψ]` to `Y_{L',M',N'}[Ψ']` with `g(J) = tJ`, `g(T) = T` and `g(V) = t⁻¹V`. Let
`U` be a module of plane partitions of `Y_{L,M,N}[Ψ]` with the legs `Λ`. The algebra `Y_{L',M',N'}[Ψ']` acts on `U`
through `g⁻¹`, and this is a module of plane partitions with the permuted legs. -/
theorem permute (hU : IsCornerPlanePartitionModule hΨ L M N Λ U) :
    letI := VertexModule.comap (M := U) g.symm.hom
    IsCornerPlanePartitionModule hΨ' L' M' N' (permLegs π Λ) U := by
  have hε := linearIndependent_of_irrational hΨ
  let _ := VertexModule.comap (M := U) (brstHom hΨ L M N)
  let _ := VertexModule.comap (M := U) (g.symm.hom.comp (brstHom hΨ' L' M' N'))
  -- the images of `J`, `T`, `V` under the homomorphism from `W_{1+∞}` for the permuted parameters to `Y_{L,M,N}[Ψ]`
  have hχ : ∀ i, g.symm.hom.comp (brstHom hΨ' L' M' N') (W1Inf.lowSpin 1 (-Ψ') _ i) =
      g.symm (brstField L' M' N' (ne_zero_of_irrational hΨ') (ne_one_of_irrational hΨ') i) := fun i =>
    congrArg g.symm (brstHom_lowSpin hΨ' L' M' N' i)
  have hr : IsRescaled t 1 (-Ψ) (brstLevel L M N Ψ) 1 (-Ψ') (brstLevel L' M' N' Ψ') U := by
    refine isRescaled_comap (φ := brstHom hΨ L M N) (φ' := g.symm.hom.comp (brstHom hΨ' L' M' N')) ht
      (sigma₃_permute hπ) (level_permute hπ ht (sigma₃_ne_zero_of_independent hε)
        (brstLevel_spec (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) L M N)
        (hN ▸ brstLevel_spec (ne_zero_of_irrational hΨ') (ne_one_of_irrational hΨ') L' M' N')) ?_ ?_ ?_
    · refine (congrArg (t • ·) (hχ 0)).trans (Eq.trans ?_ (brstHom_lowSpin hΨ L M N 0).symm)
      exact (map_smul _ _ _).symm.trans ((congrArg g.symm hJ.symm).trans (g.symm_apply_apply _))
    · refine (hχ 1).trans (Eq.trans ?_ (brstHom_lowSpin hΨ L M N 1).symm)
      exact (congrArg g.symm hT.symm).trans (g.symm_apply_apply _)
    · refine (hχ 2).trans (Eq.trans ?_ (congrArg (t • ·) (brstHom_lowSpin hΨ L M N 2).symm))
      have h1 : brstField L' M' N' (ne_zero_of_irrational hΨ') (ne_one_of_irrational hΨ') 2 =
          g (t • brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 2) := by
        rw [map_smul, hV, smul_inv_smul₀ ht]
      exact (congrArg g.symm h1).trans (g.symm_apply_apply _)
  have h2 := IsPlanePartitionModule.permute hε hπ hU hr
  rw [hN] at h2
  exact h2

/-- **Triality for modules of plane partitions.** Let `ε = (1, -Ψ, Ψ - 1)`, and let the parameters `(1, -Ψ', Ψ' - 1)` be
the numbers `tε_{π(i)}` for a permutation `π`. Let the numbers `(L', M', N')` arise from `(L, M, N)` by the same
permutation, and let `g` be an isomorphism from `Y_{L,M,N}[Ψ]` to `Y_{L',M',N'}[Ψ']` with `g(J) = tJ`, `g(T) = T` and
`g(V) = t⁻¹V`. Let `U` be a module of plane partitions of `Y_{L,M,N}[Ψ]` with the legs `Λ`, and let `U'` be a module of
plane partitions of `Y_{L',M',N'}[Ψ']` with the permuted legs. Then there is a linear bijection `e` from `U` to `U'`
with `e(a₍ₙ₎u) = g(a)₍ₙ₎e(u)`. -/
theorem exists_semilinearEquiv (hU : IsCornerPlanePartitionModule hΨ L M N Λ U)
    (hU' : IsCornerPlanePartitionModule hΨ' L' M' N' (permLegs π Λ) U') :
    ∃ e : U ≃ₗ[K] U', ∀ (n : ℤ) (a : (brstCorner L M N Ψ).carrier) (u : U),
      e (VertexModule.act (R := K) n a u) = VertexModule.act (R := K) n (g a) (e u) := by
  let _ := VertexModule.comap (M := U) g.symm.hom
  obtain ⟨e, he⟩ := (hU.permute hΨ' ht hπ hN hJ hT hV).exists_linearEquiv hU'
  refine ⟨e, fun n a u => Eq.trans ?_ (he n (g a) u)⟩
  exact congrArg (fun b => e (VertexModule.act (R := K) n b u)) (g.symm_apply_apply a).symm

end IsCornerPlanePartitionModule

/-- **Triality, general form.** Let `Ψ` and `Ψ'` be irrational, and let `π` be a permutation of `{1, 2, 3}` such that
the parameters `(1, -Ψ', Ψ' - 1)` arise from the parameters `ε = (1, -Ψ, Ψ - 1)` by the permutation and a common factor
`t`, that is `ε'ᵢ = tε_{π(i)}`. Let the numbers `(L', M', N')` arise from `(L, M, N)` by the same permutation. Then
there is an isomorphism `g` from `Y_{L,M,N}[Ψ]` to `Y_{L',M',N'}[Ψ']` with `g(J) = tJ`, `g(T) = T` and `g(V) = t⁻¹V`
such that the following holds. Let `U` be a module of plane partitions of `Y_{L,M,N}[Ψ]` with arbitrary legs `Λ`, and
let `U'` be a module of plane partitions of `Y_{L',M',N'}[Ψ']` with the permuted legs. Then there is a linear bijection
`e` from `U` to `U'` with `e(a₍ₙ₎u) = g(a)₍ₙ₎e(u)`. The isomorphism `g` does not depend on `U`, `U'` and `Λ`. -/
theorem exists_brstCorner_equiv_permLegs {Ψ Ψ' t : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ)
    (hΨ' : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ') (ht : t ≠ 0) {π : Equiv.Perm (Fin 3)}
    (hπ : ∀ i, ![1, -Ψ', eps₃ 1 (-Ψ')] i = t * ![1, -Ψ, eps₃ 1 (-Ψ)] (π i)) {L M N L' M' N' : ℕ}
    (hN : (![L, M, N] : Box) ∘ π = ![L', M', N']) :
    ∃ g : VertexAlgEquiv K (brstCorner L M N Ψ).carrier (brstCorner L' M' N' Ψ').carrier,
      (g (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 0) =
        t • brstField L' M' N' (ne_zero_of_irrational hΨ') (ne_one_of_irrational hΨ') 0 ∧
      g (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 1) =
        brstField L' M' N' (ne_zero_of_irrational hΨ') (ne_one_of_irrational hΨ') 1 ∧
      g (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 2) =
        t⁻¹ • brstField L' M' N' (ne_zero_of_irrational hΨ') (ne_one_of_irrational hΨ') 2) ∧
      ∀ {Λ : Fin 3 → YoungDiagram} {U : Type v} {U' : Type w} [AddCommGroup U] [Module K U]
        [VertexModule K (brstCorner L M N Ψ).carrier U] [AddCommGroup U'] [Module K U']
        [VertexModule K (brstCorner L' M' N' Ψ').carrier U'], IsCornerPlanePartitionModule hΨ L M N Λ U →
          IsCornerPlanePartitionModule hΨ' L' M' N' (permLegs π Λ) U' →
            ∃ e : U ≃ₗ[K] U', ∀ (n : ℤ) (a : (brstCorner L M N Ψ).carrier) (u : U),
              e (VertexModule.act (R := K) n a u) = VertexModule.act (R := K) n (g a) (e u) := by
  obtain ⟨g, hJ, hT, hV⟩ := exists_equiv_of_permute hπ (linearIndependent_of_irrational hΨ)
    (linearIndependent_of_irrational hΨ') ht (brstHom_surjective hΨ L M N) (ker_brstHom hΨ L M N)
    (brstHom_surjective hΨ' L' M' N') (hN ▸ ker_brstHom hΨ' L' M' N')
  have hg : g (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 0) =
        t • brstField L' M' N' (ne_zero_of_irrational hΨ') (ne_one_of_irrational hΨ') 0 ∧
      g (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 1) =
        brstField L' M' N' (ne_zero_of_irrational hΨ') (ne_one_of_irrational hΨ') 1 ∧
      g (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 2) =
        t⁻¹ • brstField L' M' N' (ne_zero_of_irrational hΨ') (ne_one_of_irrational hΨ') 2 := by
    rw [← brstHom_lowSpin hΨ, ← brstHom_lowSpin hΨ, ← brstHom_lowSpin hΨ, ← brstHom_lowSpin hΨ',
      ← brstHom_lowSpin hΨ', ← brstHom_lowSpin hΨ']
    exact ⟨hJ, hT, hV⟩
  exact ⟨g, hg, fun hU hU' => hU.exists_semilinearEquiv hΨ' ht hπ hN hg.1 hg.2.1 hg.2.2 hU'⟩

/-! ### The three transpositions -/

section Transpositions

variable {Ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) (L M N : ℕ)

/-- **The exchange of `M` and `N`.** Let `Ψ` be irrational. There is an isomorphism `g` from `Y_{L,M,N}[Ψ]` to
`Y_{L,N,M}[1-Ψ]` that maps the fields `J`, `T`, `V` to `J`, `T`, `V` and has the following property. Let `U` be a module
of plane partitions of `Y_{L,M,N}[Ψ]` with the legs `(ν, l, mᵗ)`, and let `U'` be a module of plane partitions of
`Y_{L,N,M}[1-Ψ]` with the legs `(νᵗ, m, lᵗ)`. Then there is a linear bijection `e` from `U` to `U'` with
`e(a₍ₙ₎u) = g(a)₍ₙ₎e(u)`. So the labels `(ν, l, m)` are mapped to `(νᵗ, m, l)`. The isomorphism `g` is the same for all
modules. -/
theorem exists_brstCorner_equiv_legs_one_sub :
    ∃ g : VertexAlgEquiv K (brstCorner L M N Ψ).carrier (brstCorner L N M (1 - Ψ)).carrier,
      (∀ i, g (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) i) = brstField L N M
        (ne_zero_of_irrational (one_sub_irrational hΨ)) (ne_one_of_irrational (one_sub_irrational hΨ)) i) ∧
      ∀ {ν l m : YoungDiagram} {U : Type v} {U' : Type w} [AddCommGroup U] [Module K U]
        [VertexModule K (brstCorner L M N Ψ).carrier U] [AddCommGroup U'] [Module K U']
        [VertexModule K (brstCorner L N M (1 - Ψ)).carrier U'],
        IsCornerPlanePartitionModule hΨ L M N ![ν, l, m.transpose] U →
          IsCornerPlanePartitionModule (one_sub_irrational hΨ) L N M ![ν.transpose, m, l.transpose] U' →
            ∃ e : U ≃ₗ[K] U', ∀ (n : ℤ) (a : (brstCorner L M N Ψ).carrier) (u : U),
              e (VertexModule.act (R := K) n a u) = VertexModule.act (R := K) n (g a) (e u) := by
  have hπ : ∀ i, ![1, -(1 - Ψ), eps₃ 1 (-(1 - Ψ))] i = 1 * ![1, -Ψ, eps₃ 1 (-Ψ)] (Equiv.swap 1 2 i) := fun i => by
    fin_cases i
    · exact (one_mul _).symm
    · change -(1 - Ψ) = 1 * (-1 - -Ψ)
      ring
    · change -1 - -(1 - Ψ) = 1 * -Ψ
      ring
  obtain ⟨g, ⟨hJ, hT, hV⟩, h⟩ := exists_brstCorner_equiv_permLegs hΨ (one_sub_irrational hΨ) one_ne_zero hπ
    (show (![L, M, N] : Box) ∘ Equiv.swap 1 2 = ![L, N, M] from funext fun i => by fin_cases i <;> rfl)
  refine ⟨g, fun i => ?_, fun {ν l m} U U' _ _ _ _ _ _ hU hU' => h hU ?_⟩
  · rw [one_smul] at hJ
    rw [inv_one, one_smul] at hV
    fin_cases i
    exacts [hJ, hT, hV]
  · rw [permLegs_swap_one_two]
    change IsCornerPlanePartitionModule _ L N M ![ν.transpose, m.transpose.transpose, l.transpose] U'
    rwa [YoungDiagram.transpose_transpose]

/-- **The exchange of `L` and `M`.** Let `Ψ` be irrational. There is an isomorphism `g` from `Y_{L,M,N}[Ψ]` to
`Y_{M,L,N}[1/Ψ]` with `g(J) = -J/Ψ`, `g(T) = T` and `g(V) = -ΨV` and with the following property. Let `U` be a module of
plane partitions of `Y_{L,M,N}[Ψ]` with the legs `(ν, l, mᵗ)`, and let `U'` be a module of plane partitions of
`Y_{M,L,N}[1/Ψ]` with the legs `(lᵗ, νᵗ, m)`. Then there is a linear bijection `e` from `U` to `U'` with
`e(a₍ₙ₎u) = g(a)₍ₙ₎e(u)`. So the labels `(ν, l, m)` are mapped to `(lᵗ, νᵗ, mᵗ)`. The isomorphism `g` is the same for
all modules. -/
theorem exists_brstCorner_equiv_legs_inv :
    ∃ g : VertexAlgEquiv K (brstCorner L M N Ψ).carrier (brstCorner M L N Ψ⁻¹).carrier,
      (g (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 0) = -Ψ⁻¹ • brstField M L N
          (ne_zero_of_irrational (inv_irrational hΨ)) (ne_one_of_irrational (inv_irrational hΨ)) 0 ∧
        g (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 1) = brstField M L N
          (ne_zero_of_irrational (inv_irrational hΨ)) (ne_one_of_irrational (inv_irrational hΨ)) 1 ∧
        g (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 2) = -Ψ • brstField M L N
          (ne_zero_of_irrational (inv_irrational hΨ)) (ne_one_of_irrational (inv_irrational hΨ)) 2) ∧
      ∀ {ν l m : YoungDiagram} {U : Type v} {U' : Type w} [AddCommGroup U] [Module K U]
        [VertexModule K (brstCorner L M N Ψ).carrier U] [AddCommGroup U'] [Module K U']
        [VertexModule K (brstCorner M L N Ψ⁻¹).carrier U'],
        IsCornerPlanePartitionModule hΨ L M N ![ν, l, m.transpose] U →
          IsCornerPlanePartitionModule (inv_irrational hΨ) M L N ![l.transpose, ν.transpose, m] U' →
            ∃ e : U ≃ₗ[K] U', ∀ (n : ℤ) (a : (brstCorner L M N Ψ).carrier) (u : U),
              e (VertexModule.act (R := K) n a u) = VertexModule.act (R := K) n (g a) (e u) := by
  have h0 := ne_zero_of_irrational hΨ
  -- the parameters `(1, -(1/Ψ), 1/Ψ - 1)` are the parameters `(-Ψ, 1, Ψ - 1)`, multiplied by `-1/Ψ`
  have hπ : ∀ i, ![1, -Ψ⁻¹, eps₃ 1 (-Ψ⁻¹)] i = -Ψ⁻¹ * ![1, -Ψ, eps₃ 1 (-Ψ)] (Equiv.swap 0 1 i) := fun i => by
    fin_cases i
    · change (1 : K) = -Ψ⁻¹ * -Ψ
      field_simp
    · exact (mul_one _).symm
    · change -1 - -Ψ⁻¹ = -Ψ⁻¹ * (-1 - -Ψ)
      field_simp
      ring
  obtain ⟨g, hg, h⟩ := exists_brstCorner_equiv_permLegs hΨ (inv_irrational hΨ) (neg_ne_zero.mpr (inv_ne_zero h0)) hπ
    (show (![L, M, N] : Box) ∘ Equiv.swap 0 1 = ![M, L, N] from funext fun i => by fin_cases i <;> rfl)
  rw [inv_neg, inv_inv] at hg
  refine ⟨g, hg, fun {ν l m} U U' _ _ _ _ _ _ hU hU' => h hU ?_⟩
  rw [permLegs_swap_zero_one]
  change IsCornerPlanePartitionModule _ M L N ![l.transpose, ν.transpose, m.transpose.transpose] U'
  rwa [YoungDiagram.transpose_transpose]

/-- **The exchange of `L` and `N`.** Let `Ψ` be irrational, and let `Ψ' = Ψ/(Ψ - 1)`. There is an isomorphism `g` from
`Y_{L,M,N}[Ψ]` to `Y_{N,M,L}[Ψ']` with `g(J) = J/(Ψ - 1)`, `g(T) = T` and `g(V) = (Ψ - 1)V` and with the following
property. Let `U` be a module of plane partitions of `Y_{L,M,N}[Ψ]` with the legs `(ν, l, mᵗ)`, and let `U'` be a module
of plane partitions of `Y_{N,M,L}[Ψ']` with the legs `(m, lᵗ, νᵗ)`. Then there is a linear bijection `e` from `U` to
`U'` with `e(a₍ₙ₎u) = g(a)₍ₙ₎e(u)`. So the labels `(ν, l, m)` are mapped to `(m, lᵗ, ν)`. The isomorphism `g` is the
same for all modules. -/
theorem exists_brstCorner_equiv_legs_div_sub_one :
    ∃ g : VertexAlgEquiv K (brstCorner L M N Ψ).carrier (brstCorner N M L (Ψ / (Ψ - 1))).carrier,
      (g (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 0) = (Ψ - 1)⁻¹ • brstField N M L
          (ne_zero_of_irrational (div_sub_one_irrational hΨ)) (ne_one_of_irrational (div_sub_one_irrational hΨ)) 0 ∧
        g (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 1) = brstField N M L
          (ne_zero_of_irrational (div_sub_one_irrational hΨ)) (ne_one_of_irrational (div_sub_one_irrational hΨ)) 1 ∧
        g (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 2) = (Ψ - 1) • brstField N M L
          (ne_zero_of_irrational (div_sub_one_irrational hΨ)) (ne_one_of_irrational (div_sub_one_irrational hΨ)) 2) ∧
      ∀ {ν l m : YoungDiagram} {U : Type v} {U' : Type w} [AddCommGroup U] [Module K U]
        [VertexModule K (brstCorner L M N Ψ).carrier U] [AddCommGroup U'] [Module K U']
        [VertexModule K (brstCorner N M L (Ψ / (Ψ - 1))).carrier U'],
        IsCornerPlanePartitionModule hΨ L M N ![ν, l, m.transpose] U →
          IsCornerPlanePartitionModule (div_sub_one_irrational hΨ) N M L ![m, l.transpose, ν.transpose] U' →
            ∃ e : U ≃ₗ[K] U', ∀ (n : ℤ) (a : (brstCorner L M N Ψ).carrier) (u : U),
              e (VertexModule.act (R := K) n a u) = VertexModule.act (R := K) n (g a) (e u) := by
  have h1 := sub_ne_zero.mpr (ne_one_of_irrational hΨ)
  -- the parameters `(1, -Ψ', Ψ' - 1)` for `Ψ' = Ψ/(Ψ - 1)` are the parameters `(Ψ - 1, -Ψ, 1)`, divided by `Ψ - 1`
  have hπ : ∀ i, ![1, -(Ψ / (Ψ - 1)), eps₃ 1 (-(Ψ / (Ψ - 1)))] i =
      (Ψ - 1)⁻¹ * ![1, -Ψ, eps₃ 1 (-Ψ)] (Equiv.swap 0 2 i) := fun i => by
    fin_cases i
    · change (1 : K) = (Ψ - 1)⁻¹ * (-1 - -Ψ)
      field_simp
      ring
    · change -(Ψ / (Ψ - 1)) = (Ψ - 1)⁻¹ * -Ψ
      field_simp
    · change -1 - -(Ψ / (Ψ - 1)) = (Ψ - 1)⁻¹ * 1
      field_simp
      ring
  obtain ⟨g, hg, h⟩ := exists_brstCorner_equiv_permLegs hΨ (div_sub_one_irrational hΨ) (inv_ne_zero h1) hπ
    (show (![L, M, N] : Box) ∘ Equiv.swap 0 2 = ![N, M, L] from funext fun i => by fin_cases i <;> rfl)
  rw [inv_inv] at hg
  refine ⟨g, hg, fun {ν l m} U U' _ _ _ _ _ _ hU hU' => h hU ?_⟩
  rw [permLegs_swap_zero_two]
  change IsCornerPlanePartitionModule _ N M L ![m.transpose.transpose, l.transpose, ν.transpose] U'
  rwa [YoungDiagram.transpose_transpose]

end Transpositions

end W1Infinity.BRST
