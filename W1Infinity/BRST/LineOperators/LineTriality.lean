module

public import W1Infinity.BRST.LineOperators.CornerLines
public import W1Infinity.Boxes.BoxPermutations

import Mathlib.Tactic.FinCases
import W1Infinity.BRST.LineOperators.CornerLineModules
import W1Infinity.BRST.LineOperators.CornerPermutations

/-!
# Triality for the modules of the line operators

Let `K` be a field that contains `ℚ`, and let `Ψ ∈ K` be irrational, that is, not a rational number. In the gauge theory
of Gaiotto and Rapčák (arXiv:1703.00982) three regions with the gauge groups `U(L)`, `U(M)`, `U(N)` meet at a corner.
The algebra `Y_{L,M,N}[Ψ]` (`brstCorner L M N Ψ`) does not change under the permutations of the three regions, if `Ψ` is
changed appropriately: the parameters `(ε₁, ε₂, ε₃) = (1, -Ψ, Ψ - 1)` are permuted and multiplied by a common factor.
This file shows that the permutations also map the modules of the line operators to each other, as conjectured in the
paper (sections 1.1 and 6.1). There are three families of line operators, one for every interface between two regions:

* the line operators on the interface between `U(N)` and `U(L)`, with the label `l` of `brstLine L M N Ψ l m 0`,
* the line operators on the interface between `U(M)` and `U(L)`, with the label `m` of `brstLine L M N Ψ l m 0`,
* the line operators on the interface between `U(M)` and `U(N)`. The paper does not give a general definition of their
  modules by a reduction. In this file they are obtained from the first two families by triality. For suitable
  diagrams one can also use Drinfeld–Sokolov reduction with spectral flow, including both labels `l` and `m`.
  See `W1Infinity.BRST.SpectralFlow.FlowLineTriality` for the conditions on the labels.

In the plane partitions the three families are the legs in the directions 2, 3 and 1.

**The transpositions.** In each case there is one isomorphism `g` of the algebras for all labels. It maps the conformal
vector `T` to the conformal vector, and the modules are isomorphic with respect to it: there is a linear bijection `e`
with `e(a₍ₙ₎u) = g(a)₍ₙ₎e(u)`.

* `exists_brstLine_equiv_one_sub`, **the exchange of `M` and `N`**: `Y_{L,M,N}[Ψ] ≅ Y_{L,N,M}[1-Ψ]`. The interfaces of
  the first two families are exchanged, so the module with the labels `(l, m)` is mapped to the one with the labels
  `(m, l)`.
* `exists_brstLine_equiv_inv`, **the exchange of `L` and `M`**: `Y_{L,M,N}[Ψ] ≅ Y_{M,L,N}[1/Ψ]`. The interface between
  `U(M)` and `U(L)` is mapped to itself. The module with the label `m` in this family and `l = ∅` is mapped to the
  module with the transposed label `mᵗ` and `l = ∅`. The diagram is transposed, because the even and the odd indices
  are exchanged: `𝔤𝔩(M|L)` is replaced by `𝔤𝔩(L|M)`.
* `exists_brstLine_equiv_div_sub_one`, **the exchange of `L` and `N`**: `Y_{L,M,N}[Ψ] ≅ Y_{N,M,L}[Ψ/(Ψ-1)]`. The
  interface between `U(N)` and `U(L)` is mapped to itself. The module with the label `l` and `m = ∅` is mapped to the
  module with the label `lᵗ` and `m = ∅`.

**The general case.**

* `exists_brstCorner_equiv_permute`: for every permutation there is an isomorphism of the algebras with the following
  property. A module of plane partitions whose legs have the form `(∅, l, mᵗ)` after the permutation corresponds to the
  module of the line operators with the labels `l` and `m` for the permuted numbers.
* `exists_brstLine_of_legs`: **every pair of families.** Let `Λ` be a triple of Young diagrams, at least one of which is
  empty. Then every module of plane partitions of `Y_{L,M,N}[Ψ]` for the legs `Λ` and the box `(L, M, N)` is the module
  of a pair of line operators, defined by Drinfeld–Sokolov and BRST reduction, for `Y_{L,M,N}[Ψ]`, `Y_{M,L,N}[1/Ψ]` or
  `Y_{N,M,L}[Ψ/(Ψ-1)]`. This includes the line operators on the interface between `U(M)` and `U(N)`, which belong to the
  diagram `Λ₁`, together with those on one of the other interfaces. The case of three diagrams that are not empty is not
  treated in this file.

*Proof.* By `isPlanePartitionModule_brstLine` all these modules are modules of plane partitions of `Y_{L,M,N}[Ψ]`. The
statements are special cases of the theorems on such modules with three arbitrary Young diagrams, which are in
`CornerPermutations` (`exists_brstCorner_equiv_permLegs` and its three special cases for the transpositions): a
permutation of the parameters permutes the legs and the box, a transposition also transposes the three diagrams, and a
module of plane partitions is determined by its legs and its box.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open VertexAlgebraTools GeneratingFunctions W1Infinity.W1Inf

universe u v

variable {K : Type u} [Field K] [Algebra ℚ K]

/-! ### All permutations -/

/-- **Triality, general form.** Let `Ψ` and `Ψ'` be irrational, and let `π` be a permutation of `{1, 2, 3}` such that
the parameters `(1, -Ψ', Ψ' - 1)` arise from the parameters `ε = (1, -Ψ, Ψ - 1)` by the permutation and a common factor
`t`, that is `ε'ᵢ = tε_{π(i)}`. Let the numbers `(L', M', N')` arise from `(L, M, N)` by the same permutation. Then
there is an isomorphism `g` from `Y_{L,M,N}[Ψ]` to `Y_{L',M',N'}[Ψ']` with `g(J) = tJ`, `g(T) = T` and `g(V) = t⁻¹V`.
Let `U` be a module of `Y_{L,M,N}[Ψ]` that is a module of plane partitions for the legs `Λ` and the box `(L, M, N)`, and
suppose that the permuted legs have the form `(∅, l, mᵗ)`. Then there is a linear bijection `e` from `U` to the module
of the line operators of `Y_{L',M',N'}[Ψ']` with the labels `l` and `m` such that `e(a₍ₙ₎u) = g(a)₍ₙ₎e(u)`. The
isomorphism `g` does not depend on `U`, `Λ`, `l` and `m`. -/
theorem exists_brstCorner_equiv_permute {Ψ Ψ' t : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ)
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
      ∀ {Λ : Fin 3 → YoungDiagram} {l m : YoungDiagram}, permLegs π Λ = ![⊥, l, m.transpose] → ∀ {U : Type v}
        [AddCommGroup U] [Module K U] [VertexModule K (brstCorner L M N Ψ).carrier U],
        (letI := VertexModule.comap (M := U) (brstHom hΨ L M N);
          IsPlanePartitionModule 1 (-Ψ) (brstLevel L M N Ψ) Λ ![L, M, N] U) →
        ∃ e : U ≃ₗ[K] (brstLine L' M' N' Ψ' l m 0).carrier,
          ∀ (n : ℤ) (a : (brstCorner L M N Ψ).carrier) (u : U),
            e (VertexModule.act (R := K) n a u) = VertexModule.act (R := K) n (g a) (e u) := by
  obtain ⟨g, hg, h⟩ := exists_brstCorner_equiv_permLegs hΨ hΨ' ht hπ hN
  refine ⟨g, hg, fun {Λ l m} hΛ {U} _ _ _ hU => ?_⟩
  have hU' : IsCornerPlanePartitionModule hΨ L M N Λ U := hU
  -- the box `(L', M', N')` lies outside of the permuted legs
  have h1 : ![L', M', N'] ∉ (legs ![⊥, l, m.transpose]).boxes := by
    rw [← hN, ← hΛ, comp_mem_legs_iff]
    exact hU'.notMem
  obtain ⟨hl, hm⟩ := corner_notMem_legs_iff.mp h1
  exact h hU' (hΛ ▸ isCornerPlanePartitionModule_brstLine hΨ' hl hm)

/-! ### The three transpositions -/

section Transpositions

variable {Ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) (L M N : ℕ)

/-- **The exchange of `M` and `N`.** Let `Ψ` be irrational. There is an isomorphism `g` from `Y_{L,M,N}[Ψ]` to
`Y_{L,N,M}[1-Ψ]` that maps the fields `J`, `T`, `V` to `J`, `T`, `V`. For all labels there is a linear bijection `e`
from the module of `Y_{L,M,N}[Ψ]` with the labels `(l, m)` to the module of `Y_{L,N,M}[1-Ψ]` with the labels `(m, l)`
such that `e(a₍ₙ₎u) = g(a)₍ₙ₎e(u)`. The isomorphism `g` is the same for all labels. For `M ≠ N` this can be read off
from the definitions. -/
theorem exists_brstLine_equiv_one_sub :
    ∃ g : VertexAlgEquiv K (brstCorner L M N Ψ).carrier (brstCorner L N M (1 - Ψ)).carrier,
      (∀ i, g (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) i) = brstField L N M
        (ne_zero_of_irrational (one_sub_irrational hΨ)) (ne_one_of_irrational (one_sub_irrational hΨ)) i) ∧
      ∀ {l m : YoungDiagram}, (N, L) ∉ l → (M, L) ∉ m →
        ∃ e : (brstLine L M N Ψ l m 0).carrier ≃ₗ[K] (brstLine L N M (1 - Ψ) m l 0).carrier,
          ∀ (n : ℤ) (a : (brstCorner L M N Ψ).carrier) (u : (brstLine L M N Ψ l m 0).carrier),
            e (VertexModule.act (R := K) n a u) = VertexModule.act (R := K) n (g a) (e u) := by
  obtain ⟨g, hg, h⟩ := exists_brstCorner_equiv_legs_one_sub hΨ L M N
  refine ⟨g, hg, fun {l m} hl hm => h (isCornerPlanePartitionModule_brstLine hΨ hl hm) ?_⟩
  rw [transpose_bot]
  exact isCornerPlanePartitionModule_brstLine (one_sub_irrational hΨ) hm hl

/-- **Triality for the line operators on the interface between `U(M)` and `U(L)`.** Let `Ψ` be irrational. There is an
isomorphism `g` from `Y_{L,M,N}[Ψ]` to `Y_{M,L,N}[1/Ψ]` with `g(J) = -J/Ψ`, `g(T) = T` and `g(V) = -ΨV`. For every Young
diagram `m` with `(M, L) ∉ m` there is a linear bijection `e` from the module of `Y_{L,M,N}[Ψ]` with the labels `(∅, m)`
to the module of `Y_{M,L,N}[1/Ψ]` with the labels `(∅, mᵗ)` such that `e(a₍ₙ₎u) = g(a)₍ₙ₎e(u)`. The isomorphism `g` is
the same for all `m`. -/
theorem exists_brstLine_equiv_inv :
    ∃ g : VertexAlgEquiv K (brstCorner L M N Ψ).carrier (brstCorner M L N Ψ⁻¹).carrier,
      (g (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 0) = -Ψ⁻¹ • brstField M L N
          (ne_zero_of_irrational (inv_irrational hΨ)) (ne_one_of_irrational (inv_irrational hΨ)) 0 ∧
        g (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 1) = brstField M L N
          (ne_zero_of_irrational (inv_irrational hΨ)) (ne_one_of_irrational (inv_irrational hΨ)) 1 ∧
        g (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 2) = -Ψ • brstField M L N
          (ne_zero_of_irrational (inv_irrational hΨ)) (ne_one_of_irrational (inv_irrational hΨ)) 2) ∧
      ∀ {m : YoungDiagram}, (M, L) ∉ m →
        ∃ e : (brstLine L M N Ψ ⊥ m 0).carrier ≃ₗ[K] (brstLine M L N Ψ⁻¹ ⊥ m.transpose 0).carrier,
          ∀ (n : ℤ) (a : (brstCorner L M N Ψ).carrier) (u : (brstLine L M N Ψ ⊥ m 0).carrier),
            e (VertexModule.act (R := K) n a u) = VertexModule.act (R := K) n (g a) (e u) := by
  obtain ⟨g, hg, h⟩ := exists_brstCorner_equiv_legs_inv hΨ L M N
  refine ⟨g, hg, fun {m} hm => h (isCornerPlanePartitionModule_brstLine hΨ (YoungDiagram.notMem_bot _) hm) ?_⟩
  have h1 := isCornerPlanePartitionModule_brstLine (l := ⊥) (m := m.transpose) (inv_irrational hΨ)
    (YoungDiagram.notMem_bot (N, M)) (mt YoungDiagram.mem_transpose.mp hm)
  rwa [YoungDiagram.transpose_transpose, ← transpose_bot] at h1

/-- **Triality for the line operators on the interface between `U(N)` and `U(L)`.** Let `Ψ` be irrational, and let
`Ψ' = Ψ/(Ψ - 1)`. There is an isomorphism `g` from `Y_{L,M,N}[Ψ]` to `Y_{N,M,L}[Ψ']` with `g(J) = J/(Ψ - 1)`, `g(T) = T`
and `g(V) = (Ψ - 1)V`. For every Young diagram `l` with `(N, L) ∉ l` there is a linear bijection `e` from the module of
`Y_{L,M,N}[Ψ]` with the labels `(l, ∅)` to the module of `Y_{N,M,L}[Ψ']` with the labels `(lᵗ, ∅)` such that
`e(a₍ₙ₎u) = g(a)₍ₙ₎e(u)`. The isomorphism `g` is the same for all `l`. -/
theorem exists_brstLine_equiv_div_sub_one :
    ∃ g : VertexAlgEquiv K (brstCorner L M N Ψ).carrier (brstCorner N M L (Ψ / (Ψ - 1))).carrier,
      (g (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 0) = (Ψ - 1)⁻¹ • brstField N M L
          (ne_zero_of_irrational (div_sub_one_irrational hΨ)) (ne_one_of_irrational (div_sub_one_irrational hΨ)) 0 ∧
        g (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 1) = brstField N M L
          (ne_zero_of_irrational (div_sub_one_irrational hΨ)) (ne_one_of_irrational (div_sub_one_irrational hΨ)) 1 ∧
        g (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 2) = (Ψ - 1) • brstField N M L
          (ne_zero_of_irrational (div_sub_one_irrational hΨ)) (ne_one_of_irrational (div_sub_one_irrational hΨ)) 2) ∧
      ∀ {l : YoungDiagram}, (N, L) ∉ l →
        ∃ e : (brstLine L M N Ψ l ⊥ 0).carrier ≃ₗ[K] (brstLine N M L (Ψ / (Ψ - 1)) l.transpose ⊥ 0).carrier,
          ∀ (n : ℤ) (a : (brstCorner L M N Ψ).carrier) (u : (brstLine L M N Ψ l ⊥ 0).carrier),
            e (VertexModule.act (R := K) n a u) = VertexModule.act (R := K) n (g a) (e u) := by
  obtain ⟨g, hg, h⟩ := exists_brstCorner_equiv_legs_div_sub_one hΨ L M N
  exact ⟨g, hg, fun {l} hl => h (isCornerPlanePartitionModule_brstLine hΨ hl (YoungDiagram.notMem_bot _))
    (isCornerPlanePartitionModule_brstLine (div_sub_one_irrational hΨ) (mt YoungDiagram.mem_transpose.mp hl)
      (YoungDiagram.notMem_bot _))⟩

variable {L M N}

/-- **Every pair of families of line operators.** Let `Ψ` be irrational, and let `Λ = (Λ₁, Λ₂, Λ₃)` be a triple of Young
diagrams, at least one of which is empty. Let `U` be a module of `Y_{L,M,N}[Ψ]` that is, as a module of `W_{1+∞}`, a
module of plane partitions for the legs `Λ` and the box `(L, M, N)`. Then `U` is the module of a pair of line operators
that is defined by Drinfeld–Sokolov and BRST reduction:

* for `Λ₁ = ∅` the module of `Y_{L,M,N}[Ψ]` with the labels `(Λ₂, Λ₃ᵗ)`,
* for `Λ₂ = ∅` the module of `Y_{M,L,N}[1/Ψ]` with the labels `(Λ₁ᵗ, Λ₃)`,
* for `Λ₃ = ∅` the module of `Y_{N,M,L}[Ψ/(Ψ-1)]` with the labels `(Λ₂ᵗ, Λ₁)`.

This means that there are an isomorphism `g` from `Y_{L,M,N}[Ψ]` to the algebra in the list, which maps the conformal
vector to the conformal vector, and a linear bijection `e` from `U` to the module in the list such that
`e(a₍ₙ₎u) = g(a)₍ₙ₎e(u)`. -/
theorem exists_brstLine_of_legs {Λ : Fin 3 → YoungDiagram} (hΛ : ∃ i, Λ i = ⊥) {U : Type*} [AddCommGroup U] [Module K U]
    [VertexModule K (brstCorner L M N Ψ).carrier U]
    (hU : letI := VertexModule.comap (M := U) (brstHom hΨ L M N)
      IsPlanePartitionModule 1 (-Ψ) (brstLevel L M N Ψ) Λ ![L, M, N] U) :
    ∃ (L' M' N' : ℕ) (Ψ' : K) (h0 : Ψ' ≠ 0) (h1 : Ψ' ≠ 1) (l m : YoungDiagram)
      (g : VertexAlgEquiv K (brstCorner L M N Ψ).carrier (brstCorner L' M' N' Ψ').carrier)
      (e : U ≃ₗ[K] (brstLine L' M' N' Ψ' l m 0).carrier),
      ((Λ 0 = ⊥ ∧ (L', M', N', Ψ') = (L, M, N, Ψ) ∧ l = Λ 1 ∧ m = (Λ 2).transpose) ∨
        (Λ 1 = ⊥ ∧ (L', M', N', Ψ') = (M, L, N, Ψ⁻¹) ∧ l = (Λ 0).transpose ∧ m = Λ 2) ∨
          (Λ 2 = ⊥ ∧ (L', M', N', Ψ') = (N, M, L, Ψ / (Ψ - 1)) ∧ l = (Λ 1).transpose ∧ m = Λ 0)) ∧
      g (brstVirasoro L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ)).omega =
        (brstVirasoro L' M' N' h0 h1).omega ∧
      ∀ (n : ℤ) (a : (brstCorner L M N Ψ).carrier) (u : U),
        e (VertexModule.act (R := K) n a u) = VertexModule.act (R := K) n (g a) (e u) := by
  have hU' : IsCornerPlanePartitionModule hΨ L M N Λ U := hU
  obtain ⟨hM, hL, hN⟩ := hU'.notMem_diagrams
  obtain ⟨i, hi⟩ := hΛ
  fin_cases i
  · -- the first diagram is empty: the numbers and `Ψ` do not change
    obtain ⟨g, hg, h⟩ := exists_brstCorner_equiv_permute hΨ hΨ one_ne_zero (π := 1) (fun i => (one_mul _).symm)
      (L := L) (M := M) (N := N) rfl
    obtain ⟨e, he⟩ := h (Λ := Λ) (l := Λ 1) (m := (Λ 2).transpose) (funext fun i => by
      fin_cases i
      exacts [hi, rfl, ((Λ 2).transpose_transpose).symm]) hU
    exact ⟨L, M, N, Ψ, _, _, _, _, g, e, .inl ⟨hi, rfl, rfl, rfl⟩, by simpa only [brstField_one] using hg.2.1, he⟩
  · -- the second diagram is empty: the exchange of `L` and `M`
    obtain ⟨g, hg, h⟩ := exists_brstCorner_equiv_legs_inv hΨ L M N
    have hΛ : Λ = ![Λ 0, ⊥, (Λ 2).transpose.transpose] := funext fun i => by
      fin_cases i
      exacts [rfl, hi, ((Λ 2).transpose_transpose).symm]
    have h1 := isCornerPlanePartitionModule_brstLine (l := (Λ 0).transpose) (m := Λ 2) (inv_irrational hΨ)
      (mt YoungDiagram.mem_transpose.mp hM) hN
    obtain ⟨e, he⟩ := h (hΛ ▸ hU') (by rwa [← transpose_bot] at h1)
    exact ⟨M, L, N, Ψ⁻¹, _, _, _, _, g, e, .inr (.inl ⟨hi, rfl, rfl, rfl⟩),
      by simpa only [brstField_one] using hg.2.1, he⟩
  · -- the third diagram is empty: the exchange of `L` and `N`
    obtain ⟨g, hg, h⟩ := exists_brstCorner_equiv_legs_div_sub_one hΨ L M N
    have hΛ : Λ = ![Λ 0, Λ 1, (⊥ : YoungDiagram).transpose] := funext fun i => by
      fin_cases i
      exacts [rfl, rfl, hi.trans transpose_bot.symm]
    obtain ⟨e, he⟩ := h (hΛ ▸ hU') (isCornerPlanePartitionModule_brstLine (l := (Λ 1).transpose) (m := Λ 0)
      (div_sub_one_irrational hΨ) (mt YoungDiagram.mem_transpose.mp hL) hM)
    exact ⟨N, M, L, Ψ / (Ψ - 1), _, _, _, _, g, e, .inr (.inr ⟨hi, rfl, rfl, rfl⟩),
      by simpa only [brstField_one] using hg.2.1, he⟩

end Transpositions

end W1Infinity.BRST
