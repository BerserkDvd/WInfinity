module

public import W1Infinity.BRST.SpectralFlow.CornerFlowLines

import W1Infinity.Boxes.CornerQuotients
import W1Infinity.BRST.SpectralFlow.FlowLineTheorem
import W1Infinity.Boxes.ModuleTriality

/-!
# Independence of the choices in the definition of the modules with three labels

Let `K` be a field that contains `ℚ`, and let `Ψ ∈ K` be irrational, that is, not a rational number. The modules
`brstFlowLine hΨ L M N ν l m 0` of the algebra `Y_{L,M,N}[Ψ]` with the three labels `ν`, `l`, `m` are defined with
special choices: an ordered set of indices, first the even and then the odd ones, one representation of `𝔤𝔩(N|L)` and
one of `𝔤𝔩(M|L)` for every label, and the first column of the good grading. This file shows that the module does not
depend on these choices, as long as the flow that belongs to `ν` is allowed for the column. Let `p` be the parities of
an arbitrary finite set of indices, let `n ≥ 1`, and let `q = 0, …, n - 1` be one of the columns.

* `exists_hookBRSTH0_equiv_brstFlowLine`, for `N = M + n`: there is an isomorphism `g` from the BRST reduction for the
  indices `p` and the column `q` to `Y_{L,M,M+n}[Ψ]` that maps the fields `J`, `T`, `V` to `J`, `T`, `V` and has the
  following property. Let `f` be a flow of the Drinfeld–Sokolov reduction that is allowed for the column `q`
  (`IsFlow p q f`): the numbers `f_0 ≤ ⋯ ≤ f_{n-1}` are equal for the columns `0, …, q`, and `f_q = 0` or `M = 0`. Let
  `ν` be the Young diagram with the columns `f_{n-1}, …, f_0`. For all representations of the contravariant type `l` and
  of the covariant type `m` there is a linear bijection `e` from the line cohomology in the ghost number zero to
  `brstFlowLine hΨ L M (M + n) ν l m 0` with `e(a₍ₖ₎u) = g(a)₍ₖ₎e(u)`.
* `exists_hookBRSTH0_one_sub_equiv_brstFlowLine`: the same for `M = N + n`. Here `ν` is the Young diagram with the rows
  `f_{n-1}, …, f_0`.
* `Hook.IsFlow.isFlowLabel`: the Young diagram of such a flow is allowed as the third label.

For `N = M` the module with three labels is the module with two labels, and the corresponding statement is
`exists_matterH0_equiv_brstCorner` in `LineChoices`.

*Proof.* The BRST reductions are quotients of `W_{1+∞}` by the ideal of the same box, and the line cohomologies are
modules of plane partitions with the same legs and the same box (`isPlanePartitionModule_flowLineCohomology`,
`isPlanePartitionModule_brstFlowLine`). Such modules are unique up to isomorphism (`exists_semilinearEquiv`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra W1Inf Hook

universe u v w

/-- **The Young diagram of an allowed flow is allowed as the third label.** Let `f` be a flow of the Drinfeld–Sokolov
reduction from `𝔤𝔩(M+n|L)` that is allowed for the column `q`. Then the Young diagram with the columns
`f_{n-1}, …, f_0` is an allowed third label for `(M, M + n)`. -/
theorem Hook.IsFlow.isFlowLabel {I : Type*} [Fintype I] {p : I → Parity} {n : ℕ} {q : Fin n} {f : Fin n → ℕ}
    (hf : IsFlow p q f) : IsFlowLabel (evenCount p) (evenCount p + n) (flowDiagram f) := by
  have hn := q.pos
  refine .inl ⟨Nat.lt_add_of_pos_right hn, ?_⟩
  rw [Nat.add_sub_cancel_left]
  rcases hf.inner with h | h
  · -- the column `n - 1` is empty, because its length is not larger than `f_q = 0`
    refine .inl fun h1 => ?_
    have h2 := (mem_flowDiagram.mp h1).2 q (by simp only; omega)
    rw [h] at h2
    exact Nat.not_lt_zero _ h2
  · exact .inr ⟨evenCount_eq_zero_iff.mpr h, fun h2 => absurd (mem_flowDiagram.mp h2).1 (by simp only; omega)⟩

variable {K : Type u} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] (p : I → Parity) {Ψ : K}
  (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) {n : ℕ} (q : Fin n)

/-- **The choices in the definition for `N = M + n`.** Let `p` be the parities of an arbitrary finite set of indices,
`M` even and `L` odd ones, and let `q` be one of the `n` columns. For irrational `Ψ` there is an isomorphism `g` from
the BRST reduction `hookBRSTH0 p q Ψ` to `Y_{L,M,M+n}[Ψ]` that maps the fields `J`, `T`, `V` to the fields `J`, `T`,
`V`. For all flows `f` that are allowed for the column `q`, all representations `ρ` of `𝔤𝔩(M+n|L)` of the contravariant
type `l` and `μ` of `𝔤𝔩(M|L)` of the covariant type `m` there is a linear bijection `e` from the line cohomology in the
ghost number zero to the module `brstFlowLine hΨ L M (M + n) ν l m 0` with `e(a₍ₖ₎u) = g(a)₍ₖ₎e(u)`. Here `ν` is the
Young diagram with the columns `f_{n-1}, …, f_0`. The isomorphism `g` does not depend on the flow, the labels and the
representations. -/
theorem exists_hookBRSTH0_equiv_brstFlowLine :
    ∃ g : VertexAlgEquiv K (hookBRSTH0 p q Ψ) (brstCorner (oddCount p) (evenCount p) (evenCount p + n) Ψ).carrier,
      (∀ i, g (hookBRSTField p q (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) i) =
        brstField _ _ _ (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) i) ∧
      ∀ {f : Fin n → ℕ} {l m : YoungDiagram} {J : Type v} {J' : Type w} {ρ : GlRep K (rowParity (n := n) p) J}
        {μ : GlRep K p J'}, IsFlow p q f → ρ.IsContravariant l → μ.IsCovariant m →
        letI := flowLineCohomologyModule q f Ψ ρ μ 0
        ∃ e : flowLineCohomology q f Ψ ρ μ 0 ≃ₗ[K]
            (brstFlowLine hΨ (oddCount p) (evenCount p) (evenCount p + n) (flowDiagram f) l m 0).carrier,
          ∀ (k : ℤ) (a : hookBRSTH0 p q Ψ) (u : flowLineCohomology q f Ψ ρ μ 0),
            e (VertexModule.act (R := K) k a u) = VertexModule.act (R := K) k (g a) (e u) := by
  obtain ⟨φ, hφ, hs, hk⟩ := exists_hookBRSTHom p hΨ q rfl
  obtain ⟨g, hg⟩ := exists_equiv_of_ker_eq hs (brstHom_surjective hΨ _ _ _) (hk.trans (ker_brstHom hΨ _ _ _).symm)
  refine ⟨g, fun i => by rw [← hφ, hg, brstHom_lowSpin], fun {f l m J J' ρ μ} hf hρ hμ => ?_⟩
  let _ := flowLineCohomologyModule q f Ψ ρ μ 0
  have hU := isPlanePartitionModule_flowLineCohomology hΨ hf hρ hμ hφ
  have h1 : ![oddCount p, evenCount p, evenCount p + n] ∉ (legs ![flowDiagram f, l, m.transpose]).boxes :=
    letI := flowLineCohomologyAct f ρ μ φ 0
    hU.notMem
  have h2 := notMem_legs_transpose_iff.mp h1
  exact exists_semilinearEquiv (linearIndependent_of_irrational hΨ) hs hg hU
    (isPlanePartitionModule_brstFlowLine hΨ hf.isFlowLabel h2.2.1 h2.2.2)

/-- **The choices in the definition for `M = N + n`.** Let `p` be the parities of an arbitrary finite set of indices,
`N` even and `L` odd ones, and let `q` be one of the `n` columns. For irrational `Ψ` there is an isomorphism `g` from
the BRST reduction `hookBRSTH0 p q (1 - Ψ)` to `Y_{L,N+n,N}[Ψ]` that maps the fields `J`, `T`, `V` to the fields `J`,
`T`, `V`. For all flows `f` that are allowed for the column `q`, all representations `ρ` of `𝔤𝔩(N+n|L)` of the
contravariant type `m` and `μ` of `𝔤𝔩(N|L)` of the covariant type `l` there is a linear bijection `e` from the line
cohomology in the ghost number zero to the module `brstFlowLine hΨ L (N + n) N ν l m 0` with
`e(a₍ₖ₎u) = g(a)₍ₖ₎e(u)`. Here `ν` is the Young diagram with the rows `f_{n-1}, …, f_0`. The isomorphism `g` does not
depend on the flow, the labels and the representations. -/
theorem exists_hookBRSTH0_one_sub_equiv_brstFlowLine :
    ∃ g : VertexAlgEquiv K (hookBRSTH0 p q (1 - Ψ)) (brstCorner (oddCount p) (evenCount p + n) (evenCount p) Ψ).carrier,
      (∀ i, g (hookBRSTField p q (ne_zero_of_irrational (one_sub_irrational hΨ))
        (ne_one_of_irrational (one_sub_irrational hΨ)) i) =
          brstField _ _ _ (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) i) ∧
      ∀ {f : Fin n → ℕ} {l m : YoungDiagram} {J : Type v} {J' : Type w} {ρ : GlRep K (rowParity (n := n) p) J}
        {μ : GlRep K p J'}, IsFlow p q f → ρ.IsContravariant m → μ.IsCovariant l →
        letI := flowLineCohomologyModule q f (1 - Ψ) ρ μ 0
        ∃ e : flowLineCohomology q f (1 - Ψ) ρ μ 0 ≃ₗ[K]
            (brstFlowLine hΨ (oddCount p) (evenCount p + n) (evenCount p) (flowDiagram f).transpose l m 0).carrier,
          ∀ (k : ℤ) (a : hookBRSTH0 p q (1 - Ψ)) (u : flowLineCohomology q f (1 - Ψ) ρ μ 0),
            e (VertexModule.act (R := K) k a u) = VertexModule.act (R := K) k (g a) (e u) := by
  obtain ⟨φ, hφ, hs, hk⟩ := exists_hookBRSTHom_one_sub p hΨ q rfl
  obtain ⟨g, hg⟩ := exists_equiv_of_ker_eq hs (brstHom_surjective hΨ _ _ _) (hk.trans (ker_brstHom hΨ _ _ _).symm)
  refine ⟨g, fun i => by rw [← hφ, hg, brstHom_lowSpin], fun {f l m J J' ρ μ} hf hρ hμ => ?_⟩
  let _ := flowLineCohomologyModule q f (1 - Ψ) ρ μ 0
  have hU := isPlanePartitionModule_flowLineCohomology_one_sub hΨ hf hρ hμ hφ
  have h1 : ![oddCount p, evenCount p + n, evenCount p] ∉ (legs ![(flowDiagram f).transpose, l, m.transpose]).boxes :=
    letI := flowLineCohomologyAct f ρ μ φ 0
    hU.notMem
  have h2 := notMem_legs_transpose_iff.mp h1
  exact exists_semilinearEquiv (linearIndependent_of_irrational hΨ) hs hg hU (isPlanePartitionModule_brstFlowLine hΨ
    (isFlowLabel_transpose_iff.mpr hf.isFlowLabel) h2.2.1 h2.2.2)

end W1Infinity.BRST
