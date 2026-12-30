module

public import W1Infinity.BRST.SpectralFlow.CornerFlowLines
public import W1Infinity.Boxes.BoxPermutations

import Mathlib.Tactic.FinCases
import W1Infinity.BRST.LineOperators.CornerPermutations

/-!
# Triality for the modules with three labels, and completeness

Let `K` be a field that contains `ℚ`, and let `Ψ ∈ K` be irrational, that is, not a rational number. The algebra
`Y_{L,M,N}[Ψ]` (`brstCorner L M N Ψ`) of Gaiotto and Rapčák (arXiv:1703.00982) does not change under the permutations of
the three regions with the gauge groups `U(L)`, `U(M)`, `U(N)`, if `Ψ` is changed appropriately: the parameters
`(ε₁, ε₂, ε₃) = (1, -Ψ, Ψ - 1)` are permuted and multiplied by a common factor. The modules
`brstFlowLine hΨ L M N ν l m 0` with the three labels `ν`, `l`, `m` are defined by Drinfeld–Sokolov and BRST reduction
(`CornerFlowLines`). The labels belong to the three interfaces: `ν` to the interface between `U(M)` and `U(N)`, `l` to
the one between `U(N)` and `U(L)`, and `m` to the one between `U(M)` and `U(L)`. In the definition the three labels
play different roles, and only some diagrams `ν` are allowed (`IsFlowLabel M N ν`). This file shows that **the
permutations of the regions map the modules to each other**, and it answers the question which modules of plane
partitions are obtained in this way. The paper conjectures the first statement (sections 1.1 and 6.1).

**The permutations.** For every permutation there is one isomorphism `g` of the algebras for all labels. It maps the
conformal vector to the conformal vector, and the modules are isomorphic with respect to it: there is a linear bijection
`e` with `e(a₍ₙ₎u) = g(a)₍ₙ₎e(u)`. In the following list the module of `Y_{L,M,N}[Ψ]` with the labels `(ν, l, m)`
corresponds to the module of the second algebra with the labels in the third column, if both triples of labels are
allowed.

| Theorem | algebra | labels |
|---|---|---|
| `exists_brstFlowLine_equiv_one_sub` | `Y_{L,N,M}[1-Ψ]` | `(νᵗ, m, l)` |
| `exists_brstFlowLine_equiv_inv` | `Y_{M,L,N}[1/Ψ]` | `(lᵗ, νᵗ, mᵗ)` |
| `exists_brstFlowLine_equiv_div_sub_one` | `Y_{N,M,L}[Ψ/(Ψ-1)]` | `(m, lᵗ, ν)` |
| `exists_brstFlowLine_equiv_permute` for a cyclic permutation | `Y_{M,N,L}[1-1/Ψ]` | `(l, mᵗ, νᵗ)` |
| `exists_brstFlowLine_equiv_permute` for a cyclic permutation | `Y_{N,L,M}[1/(1-Ψ)]` | `(mᵗ, ν, lᵗ)` |

`exists_brstFlowLine_equiv_permute` is the general statement in terms of the permuted legs `permLegs`. For the cyclic
permutations the legs `(Λ₁, Λ₂, Λ₃)` become `(Λ₂, Λ₃, Λ₁)` and `(Λ₃, Λ₁, Λ₂)` (`permLegs_finRotate`,
`permLegs_finRotate_symm`). In the first line of the table the second triple of labels is always allowed if the first
one is. In the second and in the fourth line there is the additional condition `IsFlowLabel L N lᵗ` for the labels
`(ν, l, m)`, and in the third and in the last line the condition `IsFlowLabel M L m`.

**The duality of Feigin and Frenkel.** For `L = M = 0` the algebra `Y_{0,0,N}[Ψ]` is the principal W-algebra of `𝔤𝔩_N`,
that is, the W-algebra of `𝔰𝔩_N` and a Heisenberg algebra, and the isomorphism from `Y_{0,0,N}[Ψ]` to `Y_{0,0,N}[1/Ψ]`
is the duality of Feigin and Frenkel. The label `m` is empty. The diagrams `l` and `νᵗ` have at most `N` rows. Up to
duals, `l` is the highest weight of the representation of `𝔤𝔩_N` in the Weyl module, and `νᵗ` is the dominant coweight
in the modified Drinfeld–Sokolov reduction.

* `exists_brstFlowLine_equiv_dual`: **the duality exchanges the weights and the coweights**: for all `ν` and `l` with
  `(0, N) ∉ ν` and `(N, 0) ∉ l` the module with the labels `(ν, l)` corresponds to the module with the labels
  `(lᵗ, νᵗ)`. For the W-algebras of simple Lie algebras this is Theorem 2.2 of Arakawa and Frenkel, arXiv:1807.01536.

**Which modules of plane partitions are modules with three labels?** Let `U` be a module of plane partitions of
`Y_{L,M,N}[Ψ]` with arbitrary legs `Λ = (Λ₁, Λ₂, Λ₃)` (`IsCornerPlanePartitionModule`). Such a module exists if and only
if `(M, N) ∉ Λ₁`, `(N, L) ∉ Λ₂` and `(L, M) ∉ Λ₃`, and it is unique up to isomorphism.

* `exists_brstFlowLine_equiv`, `exists_brstFlowLine_equiv_iff_isFlowLabel`: `U` is isomorphic to a module with three
  labels of the same algebra if and only if `Λ₁` is allowed as the third label, that is `IsFlowLabel M N Λ₁`. Then the
  labels are `(Λ₁, Λ₂, Λ₃ᵗ)`. Here only labels with an allowed diagram `ν` are considered. For `L = 0` the statement
  holds also without this condition on `ν` (`exists_brstFlowLine_zero_equiv_iff_isFlowLabel` in `ConstantFlowLabels`).
* `exists_brstCorner_equiv_flow_inv`: if `IsFlowLabel L N Λ₂ᵗ`, then `U` corresponds to the module of `Y_{M,L,N}[1/Ψ]`
  with the labels `(Λ₂ᵗ, Λ₁ᵗ, Λ₃)`.
* `exists_brstCorner_equiv_flow_div_sub_one`: if `IsFlowLabel M L Λ₃ᵗ`, then `U` corresponds to the module of
  `Y_{N,M,L}[Ψ/(Ψ-1)]` with the labels `(Λ₃ᵗ, Λ₂ᵗ, Λ₁)`.
* `exists_brstFlowLine_of_mul_eq_zero`: **completeness. If one of the numbers `L`, `M`, `N` is zero, then every module
  of plane partitions of `Y_{L,M,N}[Ψ]` is a module with three labels.** For `M = 0` or `N = 0` it is a module with the
  labels `(Λ₁, Λ₂, Λ₃ᵗ)` of the same algebra (`exists_brstFlowLine_equiv_of_eq_zero`), and for `L = 0` it corresponds to
  the module of `Y_{M,0,N}[1/Ψ]` with the labels `(Λ₂ᵗ, Λ₁ᵗ, Λ₃)`.

The empty diagram is always allowed. So the three conditions include all modules for which one of the three diagrams is
empty. If `L`, `M` and `N` are all different from zero, then there are modules of plane partitions for which none of the
three conditions is satisfied, for example those of `Y_{1,1,1}[Ψ]` with three diagrams that are not empty.

*Proof.* By `isCornerPlanePartitionModule_brstFlowLine` the modules with three labels are modules of plane partitions
with the legs `(ν, l, mᵗ)`. A permutation of the parameters permutes the legs and the box, a transposition also
transposes the three diagrams, and a module of plane partitions is determined by its legs and its box
(`CornerPermutations`). If `M` or `N` is zero, then every diagram without the cell `(M, N)` is allowed as the third
label (`isFlowLabel_iff_of_eq_zero`). This gives the completeness.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools GeneratingFunctions W1Infinity.W1Inf

/-- The permuted legs for the cyclic permutation `1 ↦ 2 ↦ 3 ↦ 1`: `(Λ₂, Λ₃, Λ₁)`. -/
theorem permLegs_finRotate (Λ : Fin 3 → YoungDiagram) : permLegs (finRotate 3) Λ = ![Λ 1, Λ 2, Λ 0] :=
  funext fun i => by fin_cases i <;> rfl

/-- The permuted legs for the cyclic permutation `1 ↦ 3 ↦ 2 ↦ 1`: `(Λ₃, Λ₁, Λ₂)`. -/
theorem permLegs_finRotate_symm (Λ : Fin 3 → YoungDiagram) : permLegs (finRotate 3).symm Λ = ![Λ 2, Λ 0, Λ 1] :=
  funext fun i => by fin_cases i <;> rfl

namespace BRST

universe u v

variable {K : Type u} [Field K] [Algebra ℚ K]

/-- **If `M = 0` or `N = 0`, then every diagram without the cell `(M, N)` is allowed** as the third label. -/
theorem isFlowLabel_iff_of_eq_zero {M N : ℕ} (h : M = 0 ∨ N = 0) {ν : YoungDiagram} :
    IsFlowLabel M N ν ↔ (M, N) ∉ ν := by
  refine ⟨IsFlowLabel.notMem, fun hν => ?_⟩
  rcases lt_trichotomy M N with h1 | rfl | h1
  · obtain rfl : M = 0 := h.resolve_right (by omega)
    exact .inl ⟨h1, .inr ⟨rfl, hν⟩⟩
  · obtain rfl : M = 0 := h.elim id id
    exact .inr (.inr ⟨rfl, eq_bot_iff.mpr fun x hx => (hν (ν.up_left_mem (Nat.zero_le _) (Nat.zero_le _) hx)).elim⟩)
  · obtain rfl : N = 0 := h.resolve_left (by omega)
    exact .inr (.inl ⟨h1, .inr ⟨rfl, hν⟩⟩)

/-- The cells of the transposed diagram. -/
private theorem notMem_transpose {μ : YoungDiagram} {i j : ℕ} : (i, j) ∉ μ.transpose ↔ (j, i) ∉ μ :=
  YoungDiagram.mem_transpose.not

/-! ### Modules of plane partitions as modules with three labels -/

/-- Three diagrams `Λ`, written as the legs of the labels `(Λ₁, Λ₂, Λ₃ᵗ)`. -/
theorem legs_labels (Λ : Fin 3 → YoungDiagram) : ![Λ 0, Λ 1, (Λ 2).transpose.transpose] = Λ :=
  funext fun i => by
    fin_cases i
    exacts [rfl, rfl, (Λ 2).transpose_transpose]

section Characterization

variable {Ψ : K} {hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ} {L M N : ℕ} {Λ : Fin 3 → YoungDiagram} {U : Type*}
  [AddCommGroup U] [Module K U] [VertexModule K (brstCorner L M N Ψ).carrier U]
  (hU : IsCornerPlanePartitionModule hΨ L M N Λ U)

include hU

/-- **Characterization.** Let `U` be a module of plane partitions of `Y_{L,M,N}[Ψ]` with the legs `Λ = (Λ₁, Λ₂, Λ₃)`,
and suppose that the diagram `Λ₁` is allowed as the third label. Then `U` is isomorphic to the module
`brstFlowLine hΨ L M N Λ₁ Λ₂ Λ₃ᵗ 0`, which is defined by Drinfeld–Sokolov and BRST reduction. -/
theorem exists_brstFlowLine_equiv (hΛ : IsFlowLabel M N (Λ 0)) :
    ∃ e : U ≃ₗ[K] (brstFlowLine hΨ L M N (Λ 0) (Λ 1) (Λ 2).transpose 0).carrier,
      VertexModule.IsHom K (brstCorner L M N Ψ).carrier e.toLinearMap := by
  obtain ⟨-, hl, hm⟩ := hU.notMem_diagrams
  have h := isCornerPlanePartitionModule_brstFlowLine hΨ hΛ hl (notMem_transpose.mpr hm)
  rw [legs_labels] at h
  exact hU.exists_linearEquiv h

/-- **Which modules of plane partitions are modules with three labels of the same algebra?** Let `U` be a module of
plane partitions of `Y_{L,M,N}[Ψ]` with the legs `Λ = (Λ₁, Λ₂, Λ₃)`. Then `U` is isomorphic to a module
`brstFlowLine hΨ L M N ν l m 0` with allowed labels if and only if the diagram `Λ₁` is allowed as the third label. For
`N > M` this means that `Λ₁` has at most `N - M - 1` columns, or, if `M = 0`, at most `N` columns. -/
theorem exists_brstFlowLine_equiv_iff_isFlowLabel :
    (∃ ν l m : YoungDiagram, IsFlowLabel M N ν ∧ (N, L) ∉ l ∧ (M, L) ∉ m ∧
      ∃ e : U ≃ₗ[K] (brstFlowLine hΨ L M N ν l m 0).carrier,
        VertexModule.IsHom K (brstCorner L M N Ψ).carrier e.toLinearMap) ↔ IsFlowLabel M N (Λ 0) := by
  refine ⟨fun ⟨ν, l, m, hν, hl, hm, h⟩ => ?_, fun hΛ => ?_⟩
  · rw [(hU.exists_linearEquiv_iff (isCornerPlanePartitionModule_brstFlowLine hΨ hν hl hm)).mp h]
    exact hν
  · obtain ⟨-, hl, hm⟩ := hU.notMem_diagrams
    exact ⟨_, _, _, hΛ, hl, notMem_transpose.mpr hm, exists_brstFlowLine_equiv hU hΛ⟩

end Characterization

/-! ### All permutations -/

/-- **Triality, general form.** Let `Ψ` and `Ψ'` be irrational, and let `π` be a permutation of `{1, 2, 3}` such that
the parameters `(1, -Ψ', Ψ' - 1)` arise from the parameters `ε = (1, -Ψ, Ψ - 1)` by the permutation and a common factor
`t`, that is `ε'ᵢ = tε_{π(i)}`. Let the numbers `(L', M', N')` arise from `(L, M, N)` by the same permutation. (For
every `π` there are such `Ψ'` and `t`, see `exists_permuted_parameters`.) Then there is an isomorphism `g` from
`Y_{L,M,N}[Ψ]` to `Y_{L',M',N'}[Ψ']` with `g(J) = tJ`, `g(T) = T` and `g(V) = t⁻¹V` and with the following property. Let
`(ν, l, m)` be allowed labels for `(L, M, N)`. Suppose that the permuted legs have the form `(ν', l', m'ᵗ)`, where `ν'`
is allowed as the third label for `(L', M', N')`. Then there is a linear bijection `e` from the module of `Y_{L,M,N}[Ψ]`
with the labels `(ν, l, m)` to the module of `Y_{L',M',N'}[Ψ']` with the labels `(ν', l', m')` such that
`e(a₍ₙ₎u) = g(a)₍ₙ₎e(u)`. The isomorphism `g` is the same for all labels. -/
theorem exists_brstFlowLine_equiv_permute {Ψ Ψ' t : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ)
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
      ∀ {ν l m ν' l' m' : YoungDiagram}, permLegs π ![ν, l, m.transpose] = ![ν', l', m'.transpose] →
        IsFlowLabel M N ν → (N, L) ∉ l → (M, L) ∉ m → IsFlowLabel M' N' ν' →
        ∃ e : (brstFlowLine hΨ L M N ν l m 0).carrier ≃ₗ[K] (brstFlowLine hΨ' L' M' N' ν' l' m' 0).carrier,
          ∀ (n : ℤ) (a : (brstCorner L M N Ψ).carrier) (u : (brstFlowLine hΨ L M N ν l m 0).carrier),
            e (VertexModule.act (R := K) n a u) = VertexModule.act (R := K) n (g a) (e u) := by
  obtain ⟨g, hg, h⟩ := exists_brstCorner_equiv_permLegs hΨ hΨ' ht hπ hN
  refine ⟨g, hg, fun {ν l m ν' l' m'} hΛ hν hl hm hν' => h (isCornerPlanePartitionModule_brstFlowLine hΨ hν hl hm) ?_⟩
  -- the box `(L', M', N')` lies outside of the permuted legs
  have h1 : ![L', M', N'] ∉ (legs ![ν', l', m'.transpose]).boxes := by
    rw [← hN, ← hΛ, comp_mem_legs_iff]
    exact notMem_legs_transpose_iff.mpr ⟨hν.notMem, hl, hm⟩
  obtain ⟨-, hl', hm'⟩ := notMem_legs_transpose_iff.mp h1
  exact hΛ ▸ isCornerPlanePartitionModule_brstFlowLine hΨ' hν' hl' hm'

/-! ### The three transpositions -/

section Transpositions

variable {Ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) (L M N : ℕ)

/-- **The exchange of `M` and `N`.** Let `Ψ` be irrational. There is an isomorphism `g` from `Y_{L,M,N}[Ψ]` to
`Y_{L,N,M}[1-Ψ]` that maps the fields `J`, `T`, `V` to `J`, `T`, `V`. For all allowed labels there is a linear bijection
`e` from the module of `Y_{L,M,N}[Ψ]` with the labels `(ν, l, m)` to the module of `Y_{L,N,M}[1-Ψ]` with the labels
`(νᵗ, m, l)` such that `e(a₍ₙ₎u) = g(a)₍ₙ₎e(u)`. The isomorphism `g` is the same for all labels. For `M ≠ N` this can be
read off from the definitions. -/
theorem exists_brstFlowLine_equiv_one_sub :
    ∃ g : VertexAlgEquiv K (brstCorner L M N Ψ).carrier (brstCorner L N M (1 - Ψ)).carrier,
      (∀ i, g (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) i) = brstField L N M
        (ne_zero_of_irrational (one_sub_irrational hΨ)) (ne_one_of_irrational (one_sub_irrational hΨ)) i) ∧
      ∀ {ν l m : YoungDiagram}, IsFlowLabel M N ν → (N, L) ∉ l → (M, L) ∉ m →
        ∃ e : (brstFlowLine hΨ L M N ν l m 0).carrier ≃ₗ[K]
            (brstFlowLine (one_sub_irrational hΨ) L N M ν.transpose m l 0).carrier,
          ∀ (n : ℤ) (a : (brstCorner L M N Ψ).carrier) (u : (brstFlowLine hΨ L M N ν l m 0).carrier),
            e (VertexModule.act (R := K) n a u) = VertexModule.act (R := K) n (g a) (e u) := by
  obtain ⟨g, hg, h⟩ := exists_brstCorner_equiv_legs_one_sub hΨ L M N
  exact ⟨g, hg, fun hν hl hm => h (isCornerPlanePartitionModule_brstFlowLine hΨ hν hl hm)
    (isCornerPlanePartitionModule_brstFlowLine (one_sub_irrational hΨ) (isFlowLabel_transpose_iff.mpr hν) hm hl)⟩

/-- **The exchange of `L` and `M` for arbitrary modules of plane partitions.** Let `Ψ` be irrational. There is an
isomorphism `g` from `Y_{L,M,N}[Ψ]` to `Y_{M,L,N}[1/Ψ]` with `g(J) = -J/Ψ`, `g(T) = T` and `g(V) = -ΨV` and with the
following property. Let `U` be a module of plane partitions of `Y_{L,M,N}[Ψ]` with the legs `Λ = (Λ₁, Λ₂, Λ₃)`, and
suppose that `Λ₂ᵗ` is allowed as the third label for `(M, L, N)`. Then there is a linear bijection `e` from `U` to the
module of `Y_{M,L,N}[1/Ψ]` with the labels `(Λ₂ᵗ, Λ₁ᵗ, Λ₃)` such that `e(a₍ₙ₎u) = g(a)₍ₙ₎e(u)`. The isomorphism `g` is
the same for all `U` and `Λ`. -/
theorem exists_brstCorner_equiv_flow_inv :
    ∃ g : VertexAlgEquiv K (brstCorner L M N Ψ).carrier (brstCorner M L N Ψ⁻¹).carrier,
      (g (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 0) = -Ψ⁻¹ • brstField M L N
          (ne_zero_of_irrational (inv_irrational hΨ)) (ne_one_of_irrational (inv_irrational hΨ)) 0 ∧
        g (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 1) = brstField M L N
          (ne_zero_of_irrational (inv_irrational hΨ)) (ne_one_of_irrational (inv_irrational hΨ)) 1 ∧
        g (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 2) = -Ψ • brstField M L N
          (ne_zero_of_irrational (inv_irrational hΨ)) (ne_one_of_irrational (inv_irrational hΨ)) 2) ∧
      ∀ {Λ : Fin 3 → YoungDiagram} {U : Type v} [AddCommGroup U] [Module K U]
        [VertexModule K (brstCorner L M N Ψ).carrier U], IsCornerPlanePartitionModule hΨ L M N Λ U →
          IsFlowLabel L N (Λ 1).transpose →
            ∃ e : U ≃ₗ[K] (brstFlowLine (inv_irrational hΨ) M L N (Λ 1).transpose (Λ 0).transpose (Λ 2) 0).carrier,
              ∀ (n : ℤ) (a : (brstCorner L M N Ψ).carrier) (u : U),
                e (VertexModule.act (R := K) n a u) = VertexModule.act (R := K) n (g a) (e u) := by
  obtain ⟨g, hg, h⟩ := exists_brstCorner_equiv_legs_inv hΨ L M N
  refine ⟨g, hg, fun {Λ U} _ _ _ hU hΛ => ?_⟩
  obtain ⟨h1, -, h3⟩ := hU.notMem_diagrams
  exact h ((legs_labels Λ).symm ▸ hU) (isCornerPlanePartitionModule_brstFlowLine (inv_irrational hΨ) hΛ
    (notMem_transpose.mpr h1) h3)

/-- **The exchange of `L` and `N` for arbitrary modules of plane partitions.** Let `Ψ` be irrational, and let
`Ψ' = Ψ/(Ψ - 1)`. There is an isomorphism `g` from `Y_{L,M,N}[Ψ]` to `Y_{N,M,L}[Ψ']` with `g(J) = J/(Ψ - 1)`, `g(T) = T`
and `g(V) = (Ψ - 1)V` and with the following property. Let `U` be a module of plane partitions of `Y_{L,M,N}[Ψ]` with
the legs `Λ = (Λ₁, Λ₂, Λ₃)`, and suppose that `Λ₃ᵗ` is allowed as the third label for `(N, M, L)`. Then there is a
linear bijection `e` from `U` to the module of `Y_{N,M,L}[Ψ']` with the labels `(Λ₃ᵗ, Λ₂ᵗ, Λ₁)` such that
`e(a₍ₙ₎u) = g(a)₍ₙ₎e(u)`. The isomorphism `g` is the same for all `U` and `Λ`. -/
theorem exists_brstCorner_equiv_flow_div_sub_one :
    ∃ g : VertexAlgEquiv K (brstCorner L M N Ψ).carrier (brstCorner N M L (Ψ / (Ψ - 1))).carrier,
      (g (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 0) = (Ψ - 1)⁻¹ • brstField N M L
          (ne_zero_of_irrational (div_sub_one_irrational hΨ)) (ne_one_of_irrational (div_sub_one_irrational hΨ)) 0 ∧
        g (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 1) = brstField N M L
          (ne_zero_of_irrational (div_sub_one_irrational hΨ)) (ne_one_of_irrational (div_sub_one_irrational hΨ)) 1 ∧
        g (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 2) = (Ψ - 1) • brstField N M L
          (ne_zero_of_irrational (div_sub_one_irrational hΨ)) (ne_one_of_irrational (div_sub_one_irrational hΨ)) 2) ∧
      ∀ {Λ : Fin 3 → YoungDiagram} {U : Type v} [AddCommGroup U] [Module K U]
        [VertexModule K (brstCorner L M N Ψ).carrier U], IsCornerPlanePartitionModule hΨ L M N Λ U →
          IsFlowLabel M L (Λ 2).transpose →
            ∃ e : U ≃ₗ[K]
                (brstFlowLine (div_sub_one_irrational hΨ) N M L (Λ 2).transpose (Λ 1).transpose (Λ 0) 0).carrier,
              ∀ (n : ℤ) (a : (brstCorner L M N Ψ).carrier) (u : U),
                e (VertexModule.act (R := K) n a u) = VertexModule.act (R := K) n (g a) (e u) := by
  obtain ⟨g, hg, h⟩ := exists_brstCorner_equiv_legs_div_sub_one hΨ L M N
  refine ⟨g, hg, fun {Λ U} _ _ _ hU hΛ => ?_⟩
  obtain ⟨h1, h2, -⟩ := hU.notMem_diagrams
  exact h ((legs_labels Λ).symm ▸ hU) (isCornerPlanePartitionModule_brstFlowLine (div_sub_one_irrational hΨ) hΛ
    (notMem_transpose.mpr h2) h1)

/-- **The exchange of `L` and `M`.** Let `Ψ` be irrational. There is an isomorphism `g` from `Y_{L,M,N}[Ψ]` to
`Y_{M,L,N}[1/Ψ]` with `g(J) = -J/Ψ`, `g(T) = T` and `g(V) = -ΨV`. Let `(ν, l, m)` be labels such that `ν` is allowed as
the third label for `(L, M, N)`, `lᵗ` is allowed as the third label for `(M, L, N)`, and `(M, L) ∉ m`. Then there is a
linear bijection `e` from the module of `Y_{L,M,N}[Ψ]` with the labels `(ν, l, m)` to the module of `Y_{M,L,N}[1/Ψ]`
with the labels `(lᵗ, νᵗ, mᵗ)` such that `e(a₍ₙ₎u) = g(a)₍ₙ₎e(u)`. The isomorphism `g` is the same for all labels. -/
theorem exists_brstFlowLine_equiv_inv :
    ∃ g : VertexAlgEquiv K (brstCorner L M N Ψ).carrier (brstCorner M L N Ψ⁻¹).carrier,
      (g (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 0) = -Ψ⁻¹ • brstField M L N
          (ne_zero_of_irrational (inv_irrational hΨ)) (ne_one_of_irrational (inv_irrational hΨ)) 0 ∧
        g (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 1) = brstField M L N
          (ne_zero_of_irrational (inv_irrational hΨ)) (ne_one_of_irrational (inv_irrational hΨ)) 1 ∧
        g (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 2) = -Ψ • brstField M L N
          (ne_zero_of_irrational (inv_irrational hΨ)) (ne_one_of_irrational (inv_irrational hΨ)) 2) ∧
      ∀ {ν l m : YoungDiagram}, IsFlowLabel M N ν → IsFlowLabel L N l.transpose → (M, L) ∉ m →
        ∃ e : (brstFlowLine hΨ L M N ν l m 0).carrier ≃ₗ[K]
            (brstFlowLine (inv_irrational hΨ) M L N l.transpose ν.transpose m.transpose 0).carrier,
          ∀ (n : ℤ) (a : (brstCorner L M N Ψ).carrier) (u : (brstFlowLine hΨ L M N ν l m 0).carrier),
            e (VertexModule.act (R := K) n a u) = VertexModule.act (R := K) n (g a) (e u) := by
  obtain ⟨g, hg, h⟩ := exists_brstCorner_equiv_legs_inv hΨ L M N
  refine ⟨g, hg, fun {ν l m} hν hl hm => h (isCornerPlanePartitionModule_brstFlowLine hΨ hν
    (notMem_transpose.mp hl.notMem) hm) ?_⟩
  have h1 := isCornerPlanePartitionModule_brstFlowLine (inv_irrational hΨ) (m := m.transpose) hl
    (notMem_transpose.mpr hν.notMem) (notMem_transpose.mpr hm)
  rwa [YoungDiagram.transpose_transpose] at h1

/-- **The exchange of `L` and `N`.** Let `Ψ` be irrational, and let `Ψ' = Ψ/(Ψ - 1)`. There is an isomorphism `g` from
`Y_{L,M,N}[Ψ]` to `Y_{N,M,L}[Ψ']` with `g(J) = J/(Ψ - 1)`, `g(T) = T` and `g(V) = (Ψ - 1)V`. Let `(ν, l, m)` be labels
such that `ν` is allowed as the third label for `(L, M, N)`, `m` is allowed as the third label for `(N, M, L)`, and
`(N, L) ∉ l`. Then there is a linear bijection `e` from the module of `Y_{L,M,N}[Ψ]` with the labels `(ν, l, m)` to the
module of `Y_{N,M,L}[Ψ']` with the labels `(m, lᵗ, ν)` such that `e(a₍ₙ₎u) = g(a)₍ₙ₎e(u)`. The isomorphism `g` is the
same for all labels. -/
theorem exists_brstFlowLine_equiv_div_sub_one :
    ∃ g : VertexAlgEquiv K (brstCorner L M N Ψ).carrier (brstCorner N M L (Ψ / (Ψ - 1))).carrier,
      (g (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 0) = (Ψ - 1)⁻¹ • brstField N M L
          (ne_zero_of_irrational (div_sub_one_irrational hΨ)) (ne_one_of_irrational (div_sub_one_irrational hΨ)) 0 ∧
        g (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 1) = brstField N M L
          (ne_zero_of_irrational (div_sub_one_irrational hΨ)) (ne_one_of_irrational (div_sub_one_irrational hΨ)) 1 ∧
        g (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 2) = (Ψ - 1) • brstField N M L
          (ne_zero_of_irrational (div_sub_one_irrational hΨ)) (ne_one_of_irrational (div_sub_one_irrational hΨ)) 2) ∧
      ∀ {ν l m : YoungDiagram}, IsFlowLabel M N ν → (N, L) ∉ l → IsFlowLabel M L m →
        ∃ e : (brstFlowLine hΨ L M N ν l m 0).carrier ≃ₗ[K]
            (brstFlowLine (div_sub_one_irrational hΨ) N M L m l.transpose ν 0).carrier,
          ∀ (n : ℤ) (a : (brstCorner L M N Ψ).carrier) (u : (brstFlowLine hΨ L M N ν l m 0).carrier),
            e (VertexModule.act (R := K) n a u) = VertexModule.act (R := K) n (g a) (e u) := by
  obtain ⟨g, hg, h⟩ := exists_brstCorner_equiv_legs_div_sub_one hΨ L M N
  exact ⟨g, hg, fun hν hl hm => h (isCornerPlanePartitionModule_brstFlowLine hΨ hν hl hm.notMem)
    (isCornerPlanePartitionModule_brstFlowLine (div_sub_one_irrational hΨ) hm (notMem_transpose.mpr hl)
      hν.notMem)⟩

end Transpositions

/-! ### The duality of Feigin and Frenkel -/

/-- **The duality of Feigin and Frenkel for the modules of the principal W-algebra of `𝔤𝔩_N`.** Let `Ψ` be irrational.
There is an isomorphism `g` from `Y_{0,0,N}[Ψ]` to `Y_{0,0,N}[1/Ψ]` with `g(J) = -J/Ψ`, `g(T) = T` and `g(V) = -ΨV`. Let
`ν` be a Young diagram with at most `N` columns, and `l` a Young diagram with at most `N` rows. Then there is a linear
bijection `e` from the module of `Y_{0,0,N}[Ψ]` with the labels `(ν, l, ∅)` to the module of `Y_{0,0,N}[1/Ψ]` with the
labels `(lᵗ, νᵗ, ∅)` such that `e(a₍ₙ₎u) = g(a)₍ₙ₎e(u)`. The isomorphism `g` is the same for all labels.

Up to duals, the first module is the Drinfeld–Sokolov reduction of the Weyl module for the weight `l`, modified by the
spectral flow with the coweight `νᵗ`. So the duality exchanges the weight and the coweight. For the W-algebras of simple
Lie algebras this is Theorem 2.2 of Arakawa and Frenkel, arXiv:1807.01536. -/
theorem exists_brstFlowLine_equiv_dual {Ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) (N : ℕ) :
    ∃ g : VertexAlgEquiv K (brstCorner 0 0 N Ψ).carrier (brstCorner 0 0 N Ψ⁻¹).carrier,
      (g (brstField 0 0 N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 0) = -Ψ⁻¹ • brstField 0 0 N
          (ne_zero_of_irrational (inv_irrational hΨ)) (ne_one_of_irrational (inv_irrational hΨ)) 0 ∧
        g (brstField 0 0 N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 1) = brstField 0 0 N
          (ne_zero_of_irrational (inv_irrational hΨ)) (ne_one_of_irrational (inv_irrational hΨ)) 1 ∧
        g (brstField 0 0 N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 2) = -Ψ • brstField 0 0 N
          (ne_zero_of_irrational (inv_irrational hΨ)) (ne_one_of_irrational (inv_irrational hΨ)) 2) ∧
      ∀ {ν l : YoungDiagram}, (0, N) ∉ ν → (N, 0) ∉ l →
        ∃ e : (brstFlowLine hΨ 0 0 N ν l ⊥ 0).carrier ≃ₗ[K]
            (brstFlowLine (inv_irrational hΨ) 0 0 N l.transpose ν.transpose ⊥ 0).carrier,
          ∀ (n : ℤ) (a : (brstCorner 0 0 N Ψ).carrier) (u : (brstFlowLine hΨ 0 0 N ν l ⊥ 0).carrier),
            e (VertexModule.act (R := K) n a u) = VertexModule.act (R := K) n (g a) (e u) := by
  obtain ⟨g, hg, h⟩ := exists_brstFlowLine_equiv_inv hΨ 0 0 N
  refine ⟨g, hg, fun {ν l} hν hl => ?_⟩
  have h1 := h (m := ⊥) ((isFlowLabel_iff_of_eq_zero (.inl rfl)).mpr hν)
    ((isFlowLabel_iff_of_eq_zero (.inl rfl)).mpr (notMem_transpose.mpr hl)) (YoungDiagram.notMem_bot _)
  rwa [transpose_bot] at h1

/-! ### Completeness -/

section Completeness

variable {Ψ : K} {hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ} {L M N : ℕ} {Λ : Fin 3 → YoungDiagram} {U : Type*}
  [AddCommGroup U] [Module K U] [VertexModule K (brstCorner L M N Ψ).carrier U]
  (hU : IsCornerPlanePartitionModule hΨ L M N Λ U)

include hU

/-- **Completeness for `M = 0` and for `N = 0`.** Let `Ψ` be irrational, and let `M = 0` or `N = 0`. Let `U` be a module
of plane partitions of `Y_{L,M,N}[Ψ]` with arbitrary legs `Λ = (Λ₁, Λ₂, Λ₃)`. Then `U` is isomorphic to the module of
`Y_{L,M,N}[Ψ]` with the three labels `(Λ₁, Λ₂, Λ₃ᵗ)`, and these labels are allowed. -/
theorem exists_brstFlowLine_equiv_of_eq_zero (h0 : M = 0 ∨ N = 0) : IsFlowLabel M N (Λ 0) ∧
    ∃ e : U ≃ₗ[K] (brstFlowLine hΨ L M N (Λ 0) (Λ 1) (Λ 2).transpose 0).carrier,
      VertexModule.IsHom K (brstCorner L M N Ψ).carrier e.toLinearMap :=
  have h := (isFlowLabel_iff_of_eq_zero h0).mpr hU.notMem_diagrams.1
  ⟨h, exists_brstFlowLine_equiv hU h⟩

/-- **Completeness: if one of the numbers `L`, `M`, `N` is zero, then all modules of plane partitions of `Y_{L,M,N}[Ψ]`
are modules with three labels**, which are defined by Drinfeld–Sokolov and BRST reduction. Let `Ψ` be irrational, let
`LMN = 0`, and let `U` be a module of plane partitions of `Y_{L,M,N}[Ψ]` with arbitrary legs `Λ = (Λ₁, Λ₂, Λ₃)`. Then
one of the following two statements holds.

* `M = 0` or `N = 0`, and `U` is isomorphic to the module of `Y_{L,M,N}[Ψ]` with the allowed labels `(Λ₁, Λ₂, Λ₃ᵗ)`.
* `L = 0`, and there are an isomorphism `g` from `Y_{L,M,N}[Ψ]` to `Y_{M,L,N}[1/Ψ]`, which maps the conformal vector to
  the conformal vector, and a linear bijection `e` from `U` to the module of `Y_{M,L,N}[1/Ψ]` with the allowed labels
  `(Λ₂ᵗ, Λ₁ᵗ, Λ₃)` such that `e(a₍ₙ₎u) = g(a)₍ₙ₎e(u)`. -/
theorem exists_brstFlowLine_of_mul_eq_zero (h0 : L * M * N = 0) :
    ((M = 0 ∨ N = 0) ∧ IsFlowLabel M N (Λ 0) ∧
      ∃ e : U ≃ₗ[K] (brstFlowLine hΨ L M N (Λ 0) (Λ 1) (Λ 2).transpose 0).carrier,
        VertexModule.IsHom K (brstCorner L M N Ψ).carrier e.toLinearMap) ∨
    (L = 0 ∧ IsFlowLabel L N (Λ 1).transpose ∧
      ∃ (g : VertexAlgEquiv K (brstCorner L M N Ψ).carrier (brstCorner M L N Ψ⁻¹).carrier)
        (e : U ≃ₗ[K] (brstFlowLine (inv_irrational hΨ) M L N (Λ 1).transpose (Λ 0).transpose (Λ 2) 0).carrier),
        g (brstVirasoro L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ)).omega = (brstVirasoro M L N
          (ne_zero_of_irrational (inv_irrational hΨ)) (ne_one_of_irrational (inv_irrational hΨ))).omega ∧
        ∀ (n : ℤ) (a : (brstCorner L M N Ψ).carrier) (u : U),
          e (VertexModule.act (R := K) n a u) = VertexModule.act (R := K) n (g a) (e u)) := by
  rw [mul_assoc, mul_eq_zero, mul_eq_zero] at h0
  rcases h0 with hL | h0
  · have h1 := (isFlowLabel_iff_of_eq_zero (.inl hL)).mpr (notMem_transpose.mpr hU.notMem_diagrams.2.1)
    obtain ⟨g, hg, h⟩ := exists_brstCorner_equiv_flow_inv hΨ L M N
    obtain ⟨e, he⟩ := h hU h1
    exact .inr ⟨hL, h1, g, e, by simpa only [brstField_one] using hg.2.1, he⟩
  · exact .inl ⟨h0, exists_brstFlowLine_equiv_of_eq_zero hU h0⟩

end Completeness

end BRST

end W1Infinity
