module

public import W1Infinity.BRST.LineOperators.CornerLines

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import W1Infinity.BRST.CornerQuotient
import W1Infinity.BRST.LineOperators.CornerLineModules
import W1Infinity.BRST.LineOperators.LineTheorem
import W1Infinity.Boxes.ModuleTriality

/-!
# Independence of the choices in the definition of the modules of the line operators

Let `K` be a field that contains `ℚ`, and let `Ψ ∈ K` be irrational, that is, not a rational number. The algebra
`Y_{L,M,N}[Ψ]` (`brstCorner L M N Ψ`) and its modules `brstLine L M N Ψ l m 0` for the line operators with the labels
`l` and `m` are defined with special choices: an ordered set of indices, first the even and then the odd ones, the
column in the middle for the Drinfeld–Sokolov reduction, and one representation of `𝔤𝔩(N|L)` and one of `𝔤𝔩(M|L)` for
every label. This file shows that these choices do not matter. Let `p` be the parities of an arbitrary finite set of
indices.

* `exists_matterH0_equiv_brstCorner`, for `N = M`: there is an isomorphism `g` from the BRST reduction for the indices
  `p` to `Y_{L,M,M}[Ψ]` that maps the fields `J`, `T`, `V` to `J`, `T`, `V`. For all representations of the
  contravariant type `l` and of the covariant type `m` there is a linear bijection `e` from the line cohomology in the
  ghost number zero to `brstLine L M M Ψ l m 0` with `e(a₍ₙ₎u) = g(a)₍ₙ₎e(u)`.
* `exists_hookBRSTH0_equiv_brstCorner`: the same for `N = M + n` and an arbitrary column `q = 0, …, n - 1`. The choice
  of the column is the choice of a good grading for the nilpotent element with a Jordan block of the size `n`.
* `exists_hookBRSTH0_one_sub_equiv_brstCorner`: the same for `M = N + n`.

There is also the definition of the algebra by free fields: `YAlgebra ε₁ ε₂ ε₃ h L M N` is the image of `W_{1+∞}` in the
algebra of `L + M + N` free bosons. For `Ψ = -ε₂/ε₁` it is isomorphic to `Y_{L,M,N}[Ψ]`.

* `exists_YAlgebra_equiv_brstLine`: **the modules of the line operators as modules of the free field algebra.** They are
  the modules of plane partitions with the legs `(∅, l, mᵗ)` that do not contain the box `(L, M, N)`, for the parameters
  `ε₁, ε₂, ε₃`. So the irreducible ones among them are the degenerate modules of `W1Infinity.Boxes.CornerModules` for
  these Young diagrams.

*Proof.* The BRST reductions are quotients of `W_{1+∞}` by the ideal of the same box, and the line cohomologies are
modules of plane partitions with the same legs and the same box. Such modules are unique up to isomorphism
(`exists_semilinearEquiv`). For the free field algebra one rescales the parameters by `ε₁`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra W1Inf Hook

universe u v w

variable {K : Type u} [Field K] [Algebra ℚ K]

/-! ### Independence of the choices -/

section Choices

variable {I : Type*} [Fintype I] [DecidableEq I] (p : I → Parity) {Ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ)

/-- **The choices in the definition for `N = M`.** Let `p` be the parities of an arbitrary finite set of indices, `M`
even and `L` odd ones. For irrational `Ψ` there is an isomorphism `g` from the BRST reduction `matterH0 p Ψ` to
`Y_{L,M,M}[Ψ]` that maps the fields `J`, `T`, `V` to the fields `J`, `T`, `V`. For all representations `ρ` of the
contravariant type `l` and `μ` of the covariant type `m` there is a linear bijection `e` from the line cohomology in the
ghost number zero to the module `brstLine L M M Ψ l m 0` with `e(a₍ₙ₎u) = g(a)₍ₙ₎e(u)`. The isomorphism `g` does not
depend on the labels and the representations. -/
theorem exists_matterH0_equiv_brstCorner :
    ∃ g : VertexAlgEquiv K (matterH0 p Ψ) (brstCorner (oddCount p) (evenCount p) (evenCount p) Ψ).carrier,
      (∀ i, g (matterBRSTField p Ψ i) =
        brstField _ _ _ (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) i) ∧
      ∀ {l m : YoungDiagram} {J : Type v} {J' : Type w} {ρ : GlRep K p J} {μ : GlRep K p J'}, ρ.IsContravariant l →
        μ.IsCovariant m → letI := matterLineCohomologyModule Ψ ρ μ 0
        ∃ e : matterLineCohomology Ψ ρ μ 0 ≃ₗ[K]
            (brstLine (oddCount p) (evenCount p) (evenCount p) Ψ l m 0).carrier,
          ∀ (n : ℤ) (a : matterH0 p Ψ) (u : matterLineCohomology Ψ ρ μ 0),
            e (VertexModule.act (R := K) n a u) = VertexModule.act (R := K) n (g a) (e u) := by
  have hε := linearIndependent_of_irrational hΨ
  obtain ⟨φ, hφ, hs, hk⟩ := exists_matterBRSTHom p hΨ rfl
  obtain ⟨g, hg⟩ := exists_equiv_of_ker_eq hs (brstHom_surjective hΨ _ _ _) (hk.trans (ker_brstHom hΨ _ _ _).symm)
  refine ⟨g, fun i => by rw [← hφ, hg, brstHom_lowSpin], fun {l m J J' ρ μ} hρ hμ => ?_⟩
  let _ := matterLineCohomologyModule Ψ ρ μ 0
  have hU := isPlanePartitionModule_matterLineCohomology hΨ hρ hμ hφ
  obtain ⟨hl, hm⟩ := corner_notMem_legs_iff.mp (letI := matterLineCohomologyAct ρ μ φ 0; hU.notMem)
  exact exists_semilinearEquiv hε hs hg hU (isPlanePartitionModule_brstLine hΨ hl hm)

variable {n : ℕ} (q : Fin n)

/-- **The choices in the definition for `N = M + n`.** Let `p` be the parities of an arbitrary finite set of indices,
`M` even and `L` odd ones, and let `q` be one of the `n` columns. For irrational `Ψ` there is an isomorphism `g` from
the BRST reduction `hookBRSTH0 p q Ψ` to `Y_{L,M,M+n}[Ψ]` that maps the fields `J`, `T`, `V` to the fields `J`, `T`,
`V`. For all representations `ρ` of `𝔤𝔩(M+n|L)` of the contravariant type `l` and `μ` of `𝔤𝔩(M|L)` of the covariant type
`m` there is a linear bijection `e` from the line cohomology in the ghost number zero to the module
`brstLine L M (M + n) Ψ l m 0` with `e(a₍ₖ₎u) = g(a)₍ₖ₎e(u)`. The isomorphism `g` does not depend on the labels and the
representations. -/
theorem exists_hookBRSTH0_equiv_brstCorner :
    ∃ g : VertexAlgEquiv K (hookBRSTH0 p q Ψ) (brstCorner (oddCount p) (evenCount p) (evenCount p + n) Ψ).carrier,
      (∀ i, g (hookBRSTField p q (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) i) =
        brstField _ _ _ (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) i) ∧
      ∀ {l m : YoungDiagram} {J : Type v} {J' : Type w} {ρ : GlRep K (rowParity (n := n) p) J} {μ : GlRep K p J'},
        ρ.IsContravariant l → μ.IsCovariant m → letI := hookLineCohomologyModule q Ψ ρ μ 0
        ∃ e : hookLineCohomology q Ψ ρ μ 0 ≃ₗ[K]
            (brstLine (oddCount p) (evenCount p) (evenCount p + n) Ψ l m 0).carrier,
          ∀ (k : ℤ) (a : hookBRSTH0 p q Ψ) (u : hookLineCohomology q Ψ ρ μ 0),
            e (VertexModule.act (R := K) k a u) = VertexModule.act (R := K) k (g a) (e u) := by
  have hε := linearIndependent_of_irrational hΨ
  obtain ⟨φ, hφ, hs, hk⟩ := exists_hookBRSTHom p hΨ q rfl
  obtain ⟨g, hg⟩ := exists_equiv_of_ker_eq hs (brstHom_surjective hΨ _ _ _) (hk.trans (ker_brstHom hΨ _ _ _).symm)
  refine ⟨g, fun i => by rw [← hφ, hg, brstHom_lowSpin], fun {l m J J' ρ μ} hρ hμ => ?_⟩
  let _ := hookLineCohomologyModule q Ψ ρ μ 0
  have hU := isPlanePartitionModule_hookLineCohomology hΨ hρ hμ hφ
  obtain ⟨hl, hm⟩ := corner_notMem_legs_iff.mp (letI := hookLineCohomologyAct ρ μ φ 0; hU.notMem)
  exact exists_semilinearEquiv hε hs hg hU (isPlanePartitionModule_brstLine hΨ hl hm)

/-- **The choices in the definition for `M = N + n`.** Let `p` be the parities of an arbitrary finite set of indices,
`N` even and `L` odd ones, and let `q` be one of the `n` columns. For irrational `Ψ` there is an isomorphism `g` from
the BRST reduction `hookBRSTH0 p q (1 - Ψ)` to `Y_{L,N+n,N}[Ψ]` that maps the fields `J`, `T`, `V` to the fields `J`,
`T`, `V`. For all representations `ρ` of `𝔤𝔩(N+n|L)` of the contravariant type `m` and `μ` of `𝔤𝔩(N|L)` of the covariant
type `l` there is a linear bijection `e` from the line cohomology in the ghost number zero to the module
`brstLine L (N + n) N Ψ l m 0` with `e(a₍ₖ₎u) = g(a)₍ₖ₎e(u)`. The isomorphism `g` does not depend on the labels and the
representations. -/
theorem exists_hookBRSTH0_one_sub_equiv_brstCorner :
    ∃ g : VertexAlgEquiv K (hookBRSTH0 p q (1 - Ψ)) (brstCorner (oddCount p) (evenCount p + n) (evenCount p) Ψ).carrier,
      (∀ i, g (hookBRSTField p q (ne_zero_of_irrational (one_sub_irrational hΨ))
        (ne_one_of_irrational (one_sub_irrational hΨ)) i) =
          brstField _ _ _ (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) i) ∧
      ∀ {l m : YoungDiagram} {J : Type v} {J' : Type w} {ρ : GlRep K (rowParity (n := n) p) J} {μ : GlRep K p J'},
        ρ.IsContravariant m → μ.IsCovariant l →
        letI := hookLineCohomologyModule q (1 - Ψ) ρ μ 0
        ∃ e : hookLineCohomology q (1 - Ψ) ρ μ 0 ≃ₗ[K]
            (brstLine (oddCount p) (evenCount p + n) (evenCount p) Ψ l m 0).carrier,
          ∀ (k : ℤ) (a : hookBRSTH0 p q (1 - Ψ)) (u : hookLineCohomology q (1 - Ψ) ρ μ 0),
            e (VertexModule.act (R := K) k a u) = VertexModule.act (R := K) k (g a) (e u) := by
  have hε := linearIndependent_of_irrational hΨ
  obtain ⟨φ, hφ, hs, hk⟩ := exists_hookBRSTHom_one_sub p hΨ q rfl
  obtain ⟨g, hg⟩ := exists_equiv_of_ker_eq hs (brstHom_surjective hΨ _ _ _) (hk.trans (ker_brstHom hΨ _ _ _).symm)
  refine ⟨g, fun i => by rw [← hφ, hg, brstHom_lowSpin], fun {l m J J' ρ μ} hρ hμ => ?_⟩
  let _ := hookLineCohomologyModule q (1 - Ψ) ρ μ 0
  have hU := isPlanePartitionModule_hookLineCohomology_one_sub hΨ hρ hμ hφ
  obtain ⟨hl, hm⟩ := corner_notMem_legs_iff.mp (letI := hookLineCohomologyAct ρ μ φ 0; hU.notMem)
  exact exists_semilinearEquiv hε hs hg hU (isPlanePartitionModule_brstLine hΨ hl hm)

end Choices

/-! ### The free field definition of the algebra -/

section FreeFields

variable {Ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) {ε₁ ε₂ ε₃ : Kˣ} (h : (ε₁ : K) + ε₂ + ε₃ = 0) (e : Ψ = -ε₂ / ε₁)
  (L M N : ℕ)

include e in
/-- **The modules of the line operators and the free field algebra.** Let `ε₁ + ε₂ + ε₃ = 0`, and let `Ψ = -ε₂/ε₁` be
irrational. There is an isomorphism `f` from the algebra `Y_{L,M,N}` that is defined by free fields to the algebra
`Y_{L,M,N}[Ψ]` that is defined by Drinfeld–Sokolov and BRST reduction, with `f(J) = J/ε₁`, `f(T) = T` and `f(V) = ε₁V`.
For all labels `l`, `m` with `(N, L) ∉ l` and `(M, L) ∉ m` the module of the line operators is through `f` a module of
the free field algebra. As a module of `W_{1+∞}` for the parameters `ε₁, ε₂, ε₃` it is the module of plane partitions
for the legs `(∅, l, mᵗ)` and the box `(L, M, N)`. -/
theorem exists_YAlgebra_equiv_brstLine :
    ∃ f : VertexAlgEquiv K (YAlgebra ε₁ ε₂ ε₃ h L M N) (brstCorner L M N Ψ).carrier,
      (f (toY ε₁ ε₂ ε₃ h L M N (J (ε₁ : K) ε₂ _)) =
          (ε₁ : K)⁻¹ • brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 0 ∧
        f (toY ε₁ ε₂ ε₃ h L M N (stress (ε₁ : K) ε₂ _)) =
          brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 1 ∧
        f (toY ε₁ ε₂ ε₃ h L M N (spin3 (ε₁ : K) ε₂ _)) =
          (ε₁ : K) • brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 2) ∧
      ∀ {l m : YoungDiagram}, (N, L) ∉ l → (M, L) ∉ m →
        letI := VertexModule.comap (M := (brstLine L M N Ψ l m 0).carrier) (f.hom.comp (toY ε₁ ε₂ ε₃ h L M N))
        IsPlanePartitionModule (ε₁ : K) ε₂ (cornerLevel ε₁ ε₂ ε₃ L M N) ![⊥, l, m.transpose] ![L, M, N]
          (brstLine L M N Ψ l m 0).carrier := by
  have ht : (ε₁ : K) ≠ 0 := ε₁.ne_zero
  have hε := linearIndependent_of_irrational hΨ
  obtain ⟨f, hJ, hT, hV⟩ := exists_YAlgebra_equiv_of_hom h e hε (brstHom hΨ L M N) (brstHom_surjective hΨ L M N)
    (ker_brstHom hΨ L M N)
  refine ⟨f, ⟨hJ.trans ?_, hT.trans ?_, hV.trans ?_⟩, fun {l m} hl hm => ?_⟩
  · exact congrArg _ (brstHom_lowSpin hΨ L M N 0)
  · exact brstHom_lowSpin hΨ L M N 1
  · exact congrArg _ (brstHom_lowSpin hΨ L M N 2)
  · let _ := VertexModule.comap (M := (brstLine L M N Ψ l m 0).carrier) (brstHom hΨ L M N)
    let _ := VertexModule.comap (M := (brstLine L M N Ψ l m 0).carrier) (f.hom.comp (toY ε₁ ε₂ ε₃ h L M N))
    -- the parameters `(ε₁, ε₂, ε₃)` are the parameters `(1, -Ψ, Ψ - 1)`, multiplied by `ε₁`
    have h₂ : (ε₂ : K) = ε₁ * -Ψ := by rw [e]; field_simp
    have hπ : ∀ i, ![(ε₁ : K), ε₂, eps₃ (ε₁ : K) ε₂] i = ε₁ * ![1, -Ψ, eps₃ 1 (-Ψ)] ((1 : Equiv.Perm (Fin 3)) i) :=
      (BoxSet.forall_fin_three 0).mpr ⟨(mul_one _).symm, h₂, by
        change -(ε₁ : K) - ε₂ = ε₁ * (-1 - -Ψ)
        rw [h₂]
        ring⟩
    have hr : IsRescaled (ε₁ : K) 1 (-Ψ) (brstLevel L M N Ψ) ε₁ ε₂ (cornerLevel ε₁ ε₂ ε₃ L M N)
        (brstLine L M N Ψ l m 0).carrier :=
      isRescaled_comap (φ := brstHom hΨ L M N) (φ' := f.hom.comp (toY ε₁ ε₂ ε₃ h L M N)) ht (sigma₃_permute hπ)
        (level_permute hπ ht (sigma₃_ne_zero_of_independent hε)
          (brstLevel_spec (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) L M N)
          (sigma₃_mul_cornerLevel_add ε₁ ε₂ ε₃ h L M N))
        ((congrArg ((ε₁ : K) • ·) hJ).trans (smul_inv_smul₀ ht _)) hT hV
    have h1 := (isPlanePartitionModule_brstLine hΨ hl hm).permute hε hπ hr
    rwa [show permLegs 1 ![⊥, l, m.transpose] = ![⊥, l, m.transpose] from funext fun i => ite_eq_left rfl] at h1

end FreeFields

end W1Infinity.BRST
