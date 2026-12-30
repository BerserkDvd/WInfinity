module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistLineCohomology

import Mathlib.Tactic.FinCases
import W1Infinity.BRST.LineOperators.CornerPermutations
import W1Infinity.BRST.SpectralFlow.FlowLineTriality

/-!
# The modules with the twist in nonzero ghost numbers, and triality

Let `K` be a field that contains `ℚ`, and let `Ψ ∈ K` be irrational. For `M < N` the modules
`twistFlowLine hΨ L M N ν l m i` of `Y_{L,M,N}[Ψ]` with the twist (`TwistModules`) are the line cohomology with the
twist in the ghost number `i`; for `N ≤ M` they are the modules `brstFlowLine`. The fields `J`, `T`, `V` of
the corner algebra are `brstField … 0`, `brstField … 1`, `brstField … 2`.

* `subsingleton_twistFlowLine`: **for `M < N` the cohomology with the twist vanishes in all ghost numbers except
  zero**, for all labels `ν`, `l`, `m`.
* `exists_brstCorner_equiv_twist_inv`, `exists_brstCorner_equiv_twist_div_sub_one`: **triality**. Let `U` be a module of
  plane partitions of `Y_{L,M,N}[Ψ]` with the legs `Λ = (Λ₁, Λ₂, Λ₃)`. The isomorphism of `Y_{L,M,N}[Ψ]` with
  `Y_{M,L,N}[1/Ψ]` maps `U` to the module with the twist for the labels `(Λ₂ᵗ, Λ₁ᵗ, Λ₃)`, and the isomorphism with
  `Y_{N,M,L}[Ψ/(Ψ-1)]` maps `U` to the module with the twist for the labels `(Λ₃ᵗ, Λ₂ᵗ, Λ₁)`, whenever that module is a
  module of plane partitions with the permuted legs. The isomorphisms of the algebras do not depend on `U` and `Λ`.

*Proof.* For `M < N` the module with the twist is the line cohomology with the twist for the flow of `ν`
(`twistFlowLine_of_lt`). It vanishes outside of the ghost number zero for every flow with the conditions `IsFlowShape`
and every irreducible representation of `𝔤𝔩(M|L)` (`subsingleton_twistFlowLineCohomology`). The flow of every Young
diagram has these conditions (`isFlowShape_columnFlow`), and the representation of the type `m` is irreducible
(`isIrreducible_coRep`). For triality, the isomorphisms of the corner algebras
(`exists_brstCorner_equiv_legs_inv`, `exists_brstCorner_equiv_legs_div_sub_one`) map every module of plane partitions
to every module of plane partitions with the permuted legs and the permuted box, because a module of plane partitions is
unique up to isomorphism. The legs of the labels `(ν, l, m)` are `(ν, l, mᵗ)`, so `U` is the module with the legs of the
labels `(Λ₁, Λ₂, Λ₃ᵗ)`.
-/

@[expose] public section

noncomputable section

universe u v

namespace W1Infinity.BRST

open VertexAlgebraTools VertexSuperAlgebra LinearOPE GeneratingFunctions W1Infinity.W1Inf Hook

section Corner

variable {K : Type u} [Field K] [Algebra ℚ K] {Ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ)

variable {L M N : ℕ} {ν l m : YoungDiagram}

include hΨ

/-- **The modules with the twist vanish in all ghost numbers except zero.** Let `Ψ` be irrational and `M < N`. Then the
module with the twist for the labels `(ν, l, m)` in the ghost number `i ≠ 0` is zero, for every diagram `ν`. -/
theorem subsingleton_twistFlowLine (h : M < N) (l m : YoungDiagram) {i : ℤ} (hi : i ≠ 0) :
    Subsingleton (twistFlowLine hΨ L M N ν l m i).carrier := by
  -- the line cohomology with the twist, for the flow of `ν` and the irreducible representation of the type `m`
  rw [twistFlowLine_of_lt hΨ L ν l m i h]
  exact subsingleton_twistFlowLineCohomology rfl hΨ _ (isFlowShape_columnFlow _ ν) (isIrreducible_coRep K _ _) hi

variable (L M N)

/-- **Triality with `Y_{M,L,N}[1/Ψ]` for the modules with the twist.** Let `Ψ` be irrational. There is an isomorphism
`g` from `Y_{L,M,N}[Ψ]` to `Y_{M,L,N}[1/Ψ]` with `g(J) = -J/Ψ`, `g(T) = T` and `g(V) = -ΨV` and with the following
property. Let `U` be a module of plane partitions of `Y_{L,M,N}[Ψ]` with the legs `Λ = (Λ₁, Λ₂, Λ₃)`, and suppose that
the module with the twist of `Y_{M,L,N}[1/Ψ]` for the labels `(Λ₂ᵗ, Λ₁ᵗ, Λ₃)` is a module of plane partitions with the
legs `(Λ₂ᵗ, Λ₁ᵗ, Λ₃ᵗ)`. Then there is a linear bijection `e` from `U` to this module such that `e(a₍ₙ₎u) = g(a)₍ₙ₎e(u)`.
The isomorphism `g` is the same for all `U` and `Λ`. -/
theorem exists_brstCorner_equiv_twist_inv :
    ∃ g : VertexAlgEquiv K (brstCorner L M N Ψ).carrier (brstCorner M L N Ψ⁻¹).carrier,
      (g (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 0) = -Ψ⁻¹ • brstField M L N
          (ne_zero_of_irrational (inv_irrational hΨ)) (ne_one_of_irrational (inv_irrational hΨ)) 0 ∧
        g (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 1) = brstField M L N
          (ne_zero_of_irrational (inv_irrational hΨ)) (ne_one_of_irrational (inv_irrational hΨ)) 1 ∧
        g (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 2) = -Ψ • brstField M L N
          (ne_zero_of_irrational (inv_irrational hΨ)) (ne_one_of_irrational (inv_irrational hΨ)) 2) ∧
      ∀ {Λ : Fin 3 → YoungDiagram} {U : Type v} [AddCommGroup U] [Module K U]
        [VertexModule K (brstCorner L M N Ψ).carrier U], IsCornerPlanePartitionModule hΨ L M N Λ U →
          IsCornerPlanePartitionModule (inv_irrational hΨ) M L N ![(Λ 1).transpose, (Λ 0).transpose, (Λ 2).transpose]
            (twistFlowLine (inv_irrational hΨ) M L N (Λ 1).transpose (Λ 0).transpose (Λ 2) 0).carrier →
            ∃ e : U ≃ₗ[K] (twistFlowLine (inv_irrational hΨ) M L N (Λ 1).transpose (Λ 0).transpose (Λ 2) 0).carrier,
              ∀ (n : ℤ) (a : (brstCorner L M N Ψ).carrier) (u : U),
                e (VertexModule.act (R := K) n a u) = VertexModule.act (R := K) n (g a) (e u) := by
  -- `U` and the module with the twist are modules of plane partitions with the legs and the box exchanged by `g`
  obtain ⟨g, hg, h⟩ := exists_brstCorner_equiv_legs_inv hΨ L M N
  exact ⟨g, hg, fun {Λ U} _ _ _ hU hU' => h ((legs_labels Λ).symm ▸ hU) hU'⟩

/-- **Triality with `Y_{N,M,L}[Ψ/(Ψ-1)]` for the modules with the twist.** Let `Ψ` be irrational, and let
`Ψ' = Ψ/(Ψ - 1)`. There is an isomorphism `g` from `Y_{L,M,N}[Ψ]` to `Y_{N,M,L}[Ψ']` with `g(J) = J/(Ψ - 1)`, `g(T) = T`
and `g(V) = (Ψ - 1)V` and with the following property. Let `U` be a module of plane partitions of `Y_{L,M,N}[Ψ]` with
the legs `Λ = (Λ₁, Λ₂, Λ₃)`, and suppose that the module with the twist of `Y_{N,M,L}[Ψ']` for the labels
`(Λ₃ᵗ, Λ₂ᵗ, Λ₁)` is a module of plane partitions with the legs `(Λ₃ᵗ, Λ₂ᵗ, Λ₁ᵗ)`. Then there is a linear bijection `e`
from `U` to this module such that `e(a₍ₙ₎u) = g(a)₍ₙ₎e(u)`. The isomorphism `g` is the same for all `U` and `Λ`. -/
theorem exists_brstCorner_equiv_twist_div_sub_one :
    ∃ g : VertexAlgEquiv K (brstCorner L M N Ψ).carrier (brstCorner N M L (Ψ / (Ψ - 1))).carrier,
      (g (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 0) = (Ψ - 1)⁻¹ • brstField N M L
          (ne_zero_of_irrational (div_sub_one_irrational hΨ)) (ne_one_of_irrational (div_sub_one_irrational hΨ)) 0 ∧
        g (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 1) = brstField N M L
          (ne_zero_of_irrational (div_sub_one_irrational hΨ)) (ne_one_of_irrational (div_sub_one_irrational hΨ)) 1 ∧
        g (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 2) = (Ψ - 1) • brstField N M L
          (ne_zero_of_irrational (div_sub_one_irrational hΨ)) (ne_one_of_irrational (div_sub_one_irrational hΨ)) 2) ∧
      ∀ {Λ : Fin 3 → YoungDiagram} {U : Type v} [AddCommGroup U] [Module K U]
        [VertexModule K (brstCorner L M N Ψ).carrier U], IsCornerPlanePartitionModule hΨ L M N Λ U →
          IsCornerPlanePartitionModule (div_sub_one_irrational hΨ) N M L
            ![(Λ 2).transpose, (Λ 1).transpose, (Λ 0).transpose]
            (twistFlowLine (div_sub_one_irrational hΨ) N M L (Λ 2).transpose (Λ 1).transpose (Λ 0) 0).carrier →
            ∃ e : U ≃ₗ[K]
                (twistFlowLine (div_sub_one_irrational hΨ) N M L (Λ 2).transpose (Λ 1).transpose (Λ 0) 0).carrier,
              ∀ (n : ℤ) (a : (brstCorner L M N Ψ).carrier) (u : U),
                e (VertexModule.act (R := K) n a u) = VertexModule.act (R := K) n (g a) (e u) := by
  -- `U` and the module with the twist are modules of plane partitions with the legs and the box exchanged by `g`
  obtain ⟨g, hg, h⟩ := exists_brstCorner_equiv_legs_div_sub_one hΨ L M N
  exact ⟨g, hg, fun {Λ U} _ _ _ hU hU' => h ((legs_labels Λ).symm ▸ hU) hU'⟩

end Corner

end W1Infinity.BRST
