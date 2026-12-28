module

public import W1Infinity.BRST.LineOperators.Spaces.HomSpace
public import W1Infinity.BRST.LineOperators.LeadingTerms.ZeroModeCasimir
public import W1Infinity.BRST.Weyl.WeylModules
public import Mathlib.LinearAlgebra.Projection

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Singular vectors as a direct summand

Let `A` be a vertex superalgebra with a graded action of currents `X_x` of `𝔤 = 𝔤𝔩(M|L)` of an irrational level `Ψ`. A
vector is called singular if the modes `X_x₍ₘ₎`, `m ≥ 1`, of all currents annihilate it. Let `N ⊆ A` be a subspace that
is stable under all modes of the currents. This file shows that

    N = N^sing ⊕ span{X_x₍ₘ₎u : x ∈ 𝔤, m < 0, u ∈ N},

where `N^sing` is the space of the singular vectors in `N`.

The condition on the level is `IsShift κ (glForm K p (2Ψ) 0)` for the form `κ` of the currents: it says that `2κ` plus
the Killing form is `2Ψ str(xy)`. The form `κ(x, y) = (Ψ - d) str(xy) + str(x) str(y)`, `d = M - L`, of the affine
algebra `V^Ψ(𝔤)` satisfies it (`isShift_glForm`).

* `singularVectors X`, `creationSpan X N`: the space of the singular vectors in `A`, and the span of the vectors
  `X_x₍ₘ₎u` with `m < 0` and `u ∈ N`. For `N = A` the latter is `creationImage X`.
* `exists_singular_add`: **every vector of a stable subspace `N` is the sum of a singular vector in `N` and of an
  element of `creationSpan X N`** (`singularVectors_sup_creationSpan`). The sum is direct (`disjoint_singularVectors`),
  and `singularVectors X` and `creationImage X` are complementary subspaces of `A` (`isCompl_singularVectors`).
* `singularProj X`: **the projection** of `A` to the singular vectors along `creationImage X`. It maps every stable
  subspace `N` to itself (`singularProj_mem`), and `v - singularProj X v` belongs to `creationSpan X N` for `v ∈ N`
  (`sub_singularProj_mem_creationSpan`). So `creationSpan X N` is the intersection of `N` with `creationImage X`
  (`inf_creationImage`). The projection commutes with the zero modes of the currents (`singularProj_zeroMode`) and
  preserves the parity (`singularProj_proj`).
* `singularProj_map`: **functoriality.** Let `f` be a linear map to a second vertex superalgebra with currents `X'`, for
  which the singular vectors are also a complement of the image of the creation modes. If `f(X_x₍ₘ₎v) = c_x X'_x₍ₘ₎f(v)`
  with numbers `c_x ≠ 0`, for all vectors `v` of the stable subspace `N` and all `m`, then `f` commutes with the
  projections on `N`. The `c_x` can be signs, so this applies to odd operators that supercommute with the currents.
* `singularProj_mem_homSpace`: the projection of an equivariant family of vectors of `N` is an element of the space
  `homSpace X N σ` of the homomorphisms.

*Proof.* Let `L` be the Sugawara operator and `C = ∑_{i,j} (-1)^{|j|} E_ij E_ji` the Casimir operator of the zero modes
(`casimirOp`). It commutes with the zero modes. All terms in the formula for `L` contain a mode `X_x₍ₘ₎` with `m < 0` on
the left, except the terms with two zero modes. So the operator `D = 2ΨL - C` maps `N` to `creationSpan X N`
(`two_sugawara_sub_casimirOp_mem`).

The kernel of `D` consists of singular vectors (`mem_singularVectors_of_sugawara_eq`). To see this, let `V` be the
intersection of the kernel with one of the finite dimensional subspaces of the grading. It is stable under the zero
modes, so a product of factors `C - c` with integers `c` annihilates it (`exists_casimir_factors`). On `V` one has
`C = 2ΨL`. If the product of the factors `2ΨL - c` annihilates `s`, then the product of the factors `2ΨL + 2Ψm - c`
annihilates `X_x₍ₘ₎s`. For `m ≥ 1` these factors are injective, because `Ψ` is irrational. So `X_x₍ₘ₎s = 0`.

A singular vector in `creationImage X` is zero (`eq_zero_of_singular`). So `D` is injective on `creationSpan X N`, and
it is bijective on the intersection of this space with the finite dimensional subspaces of the grading. For `v ∈ N`
choose `t ∈ creationSpan X N` with `Dt = Dv`. Then `v - t` is singular.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open Cohomology (Currents Form IsShift prod_sum_left stab)
open Cohomology.GlSuper (gl glForm glInverse two_mul_ne Graded z no_negative')

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {p : I → Parity} {Ψ : K}
  {A : Type*} [AddCommGroup A] [Module K A] [VertexSuperAlgebra K A] {κ : Form (gl K p)} (X : Currents κ A)

/-! ### Singular vectors and images of creation modes -/

/-- **The space of the singular vectors**: the vectors that are annihilated by the modes `X_x₍ₘ₎`, `m ≥ 1`, of all
currents. -/
def singularVectors : Submodule K A := ⨅ (a : I × I) (n : ℕ), LinearMap.ker (prod (𝕜 := K) ((n : ℤ) + 1) (X.X a))

/-- **The span of the vectors `X_x₍ₘ₎u`** with currents `X_x`, `m < 0` and vectors `u` of the subspace `N`. -/
def creationSpan (N : Submodule K A) : Submodule K A :=
  Submodule.span K {v | ∃ a, ∃ m : ℤ, ∃ u ∈ N, m < 0 ∧ v = prod (𝕜 := K) m (X.X a) u}

variable {X}

/-- The singular vectors. -/
theorem mem_singularVectors {v : A} :
    v ∈ singularVectors X ↔ ∀ a (n : ℕ), prod (𝕜 := K) ((n : ℤ) + 1) (X.X a) v = 0 := by
  simp only [singularVectors, Submodule.mem_iInf, LinearMap.mem_ker]

/-- The vectors `X_x₍ₘ₎u` with `m < 0` and `u ∈ N` belong to `creationSpan X N`. -/
theorem prod_mem_creationSpan {N : Submodule K A} (a : I × I) {m : ℤ} (hm : m < 0) {u : A} (hu : u ∈ N) :
    prod (𝕜 := K) m (X.X a) u ∈ creationSpan X N := Submodule.subset_span ⟨a, m, u, hu, hm, rfl⟩

/-- An inclusion `creationSpan X N ⊆ S` can be checked on the vectors `X_x₍ₘ₎u`. -/
theorem creationSpan_le {N S : Submodule K A}
    (h : ∀ a, ∀ m : ℤ, m < 0 → ∀ u ∈ N, prod (𝕜 := K) m (X.X a) u ∈ S) : creationSpan X N ≤ S := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a, m, u, hu, hm, rfl⟩
  exact h a m hm u hu

/-- The space `creationSpan X N` grows with `N`. -/
theorem creationSpan_mono {N N' : Submodule K A} (h : N ≤ N') : creationSpan X N ≤ creationSpan X N' :=
  creationSpan_le fun a _ hm _ hu => prod_mem_creationSpan a hm (h hu)

/-- For `N = A` one gets the image of the creation modes. -/
theorem creationSpan_top : creationSpan X ⊤ = creationImage X := by
  refine le_antisymm (creationSpan_le fun a m hm u _ => Submodule.subset_span ⟨a, m, u, hm, rfl⟩) ?_
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a, m, u, hm, rfl⟩
  exact prod_mem_creationSpan a hm Submodule.mem_top

/-- The space `creationSpan X N` is contained in the image of the creation modes. -/
theorem creationSpan_le_creationImage (N : Submodule K A) : creationSpan X N ≤ creationImage X :=
  creationSpan_top (X := X) ▸ creationSpan_mono le_top

/-- If `N` is stable under the modes of the currents, then `creationSpan X N` is contained in `N`. -/
theorem creationSpan_le_self {N : Submodule K A} (hN : ∀ a, X.X a ∈ stab N) : creationSpan X N ≤ N :=
  creationSpan_le fun a m _ u hu => hN a m u hu

/-! ### The Sugawara operator and the Casimir operator -/

/-- **The Sugawara operator and the Casimir operator.** The operator `2ΨL - C` maps a stable subspace `N` to the span of
the vectors `X_x₍ₘ₎u` with `m < 0` and `u ∈ N`. -/
theorem two_sugawara_sub_casimirOp_mem (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ) {N : Submodule K A}
    (hN : ∀ a, X.X a ∈ stab N) {x : A} (hx : x ∈ N) :
    (2 * Ψ) • X.L (glInverse K p (two_mul_ne hΨ)) x - casimirOp X x ∈ creationSpan X N := by
  set Y := glInverse K p (two_mul_ne hΨ) with hY
  -- a normal ordered product of two currents: all terms except one have a creation mode on the left
  have h : ∀ a c, prod (𝕜 := K) 1 (prod (𝕜 := K) (-1) (X.X a) (X.X c)) x - glSign K p a c • z X c (z X a x) ∈
      creationSpan X N := fun a c => by
    rw [borcherds_normal_order (𝕜 := K) _ 1 (X.par a) (X.par c)]
    obtain ⟨M₁, h₁⟩ := truncation_nat (𝕜 := K) (X.X c) x 1
    obtain ⟨M₂, h₂⟩ := truncation_nat (𝕜 := K) (X.X a) x 0
    rw [finiteSum_eq_sum_range (N := max M₁ M₂ + 1) fun j hj => by
      have h3 := h₂ j (by omega)
      rw [zero_add] at h3
      rw [h₁ j (by omega), h3, map_zero, map_zero, smul_zero, add_zero], Finset.sum_range_succ', add_sub_assoc]
    refine add_mem (sum_mem fun j _ => add_mem (prod_mem_creationSpan a (by omega) (hN c _ x hx))
      (Submodule.smul_mem _ _ (prod_mem_creationSpan c (by push_cast; omega) (hN a _ x hx)))) ?_
    have e : prod (𝕜 := K) (1 - 1 - ((0 : ℕ) : ℤ)) (X.X c) (prod (𝕜 := K) ((0 : ℕ) : ℤ) (X.X a) x) =
        z X c (z X a x) := by simp [z]
    rw [e]
    change _ + glSign K p a c • z X c (z X a x) - glSign K p a c • z X c (z X a x) ∈ _
    rw [add_sub_cancel_right]
    exact prod_mem_creationSpan a (by norm_num) (hN c _ x hx)
  -- the sum of the remaining terms is the Casimir operator
  have h1 : X.L Y x = ∑ a, ∑ c, Y.Y a c • prod (𝕜 := K) 1 (prod (𝕜 := K) (-1) (X.X a) (X.X c)) x := by
    simp only [Currents.L, Currents.Ω, prod_sum_left, map_smul, LinearMap.smul_apply]
  have h2 : ∑ a, ∑ c, Y.Y a c • glSign K p a c • z X c (z X a x) = (2 * Ψ)⁻¹ • casimirOp X x := by
    rw [casimirOp_apply, ← GlRep.sum_strForm (p := p) (2 * Ψ)⁻¹ fun a b => z X a (z X b x), Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    rw [smul_smul, Y.symm c a, show (gl K p).ε c a = glSign K p c a from rfl]
    congr 1
    change glSign K p c a * ((2 * Ψ)⁻¹ * strForm p c a) * glSign K p c a = (2 * Ψ)⁻¹ * strForm p c a
    linear_combination (2 * Ψ)⁻¹ * strForm p c a * glSign_mul_self (R := K) p c a
  have h3 : X.L Y x - (2 * Ψ)⁻¹ • casimirOp X x ∈ creationSpan X N := by
    rw [h1, ← h2, ← Finset.sum_sub_distrib]
    refine sum_mem fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact sum_mem fun c _ => by rw [← smul_sub]; exact Submodule.smul_mem _ _ (h a c)
  have h4 := Submodule.smul_mem _ (2 * Ψ) h3
  rwa [smul_sub, smul_smul, mul_comm (2 * Ψ), two_mul_ne hΨ, one_smul] at h4

/-! ### The kernel of `2ΨL - C` -/

section Irrational

variable (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ) (hs : IsShift κ (glForm K p (2 * Ψ) 0)) (G : Graded X)
include hs G

/-- **Generalized eigenvectors with integral eigenvalues are singular**: if a product of factors `2ΨL - c` with integers
`c` annihilates a vector, then the vector is singular. -/
theorem mem_singularVectors_of_factors {l : List ℤ} {s : A}
    (h : (l.map fun c : ℤ => (2 * Ψ) • X.L (glInverse K p (two_mul_ne hΨ)) - (c : K) • 1).prod s = 0) :
    s ∈ singularVectors X := by
  set L := X.L (glInverse K p (two_mul_ne hΨ)) with hL
  rw [mem_singularVectors]
  intro a n
  -- move the mode `X_a₍ₙ₊₁₎` through the factors
  have key : ∀ (l : List ℤ), prod (𝕜 := K) ((n : ℤ) + 1) (X.X a)
      ((l.map fun c : ℤ => (2 * Ψ) • L - (c : K) • 1).prod s) = 0 → prod (𝕜 := K) ((n : ℤ) + 1) (X.X a) s = 0 := by
    intro l
    induction l with
    | nil => exact id
    | cons c l ih =>
      intro h0
      refine ih ?_
      rw [List.map_cons, List.prod_cons, mul_apply_eq_comp] at h0
      set u := (l.map fun c : ℤ => (2 * Ψ) • L - (c : K) • 1).prod s
      have hΨ0 : Ψ ≠ 0 := fun h => hΨ 0 (by rw [map_zero, h])
      refine no_negative' X hΨ (G.integrable _) hs (-c) (2 * (n + 1)) (by omega) _ ?_
      have h1 := X.L_X (glInverse K p (two_mul_ne hΨ)) hs a ((n : ℤ) + 1) u
      rw [← hL] at h1 ⊢
      rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub, map_smul,
        map_smul, eq_add_of_sub_eq h1.symm] at h0
      have h2 := congrArg (fun v => Ψ⁻¹ • v) h0
      simp only [smul_zero, smul_sub, smul_add, smul_smul] at h2
      rw [← h2]
      have h3 : Ψ⁻¹ * Ψ = 1 := inv_mul_cancel₀ hΨ0
      push_cast
      linear_combination (norm := module) (-(2 : K)) • h3 •
        (L (prod (𝕜 := K) ((n : ℤ) + 1) (X.X a) u) + ((n : K) + 1) • prod (𝕜 := K) ((n : ℤ) + 1) (X.X a) u)
  exact key l (by rw [h, map_zero])

/-- **The kernel of `2ΨL - C` consists of singular vectors.** -/
theorem mem_singularVectors_of_sugawara_eq {s : A}
    (h : (2 * Ψ) • X.L (glInverse K p (two_mul_ne hΨ)) s = casimirOp X s) : s ∈ singularVectors X := by
  set Y := glInverse K p (two_mul_ne hΨ) with hY
  have hint := G.integrable Y
  obtain ⟨w, hw⟩ := (Submodule.mem_iSup_of_directed _ hint.mono.directed_le).mp (hint.exh ▸ Submodule.mem_top : s ∈ _)
  have : FiniteDimensional K (hint.F w) := hint.fin w
  -- the kernel in the finite dimensional subspace is stable under the zero modes
  let V : Submodule K A := hint.F w ⊓ LinearMap.ker ((2 * Ψ) • X.L Y - casimirOp X)
  have hV : ∀ x, x ∈ V ↔ x ∈ hint.F w ∧ (2 * Ψ) • X.L Y x = casimirOp X x := fun x => by
    rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, sub_eq_zero]
  have hz : ∀ a, ∀ x ∈ V, z X a x ∈ V := fun a x hx => by
    rw [hV] at hx ⊢
    refine ⟨hint.zero a w x hx.1, ?_⟩
    have h1 := X.L_X Y hs a 0 x
    rw [Int.cast_zero, zero_smul, sub_zero] at h1
    rw [casimirOp_z, ← hx.2, map_smul]
    exact congrArg _ h1
  have : FiniteDimensional K V := Submodule.finiteDimensional_of_le inf_le_left
  obtain ⟨l, hl⟩ := exists_casimir_factors G.wt V hz
  refine mem_singularVectors_of_factors hΨ hs G (l := l) ?_
  -- on this space the two products agree
  have hC : ∀ x ∈ V, casimirOp X x ∈ V := fun x hx => by
    rw [casimirOp_apply]
    exact sum_mem fun i _ => sum_mem fun j _ => V.smul_mem _ (hz _ _ (hz _ _ hx))
  have key : ∀ l : List ℤ, ∀ x ∈ V, (l.map fun c : ℤ => casimirOp X - (c : K) • 1).prod x ∈ V ∧
      (l.map fun c : ℤ => (2 * Ψ) • X.L Y - (c : K) • 1).prod x =
        (l.map fun c : ℤ => casimirOp X - (c : K) • 1).prod x := by
    intro l
    induction l with
    | nil => exact fun x hx => ⟨hx, rfl⟩
    | cons c l ih =>
      intro x hx
      obtain ⟨h1, h2⟩ := ih x hx
      rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, List.map_cons, List.prod_cons, mul_apply_eq_comp, h2]
      refine ⟨sub_mem (hC _ h1) (V.smul_mem _ h1), ?_⟩
      rw [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply, ((hV _).mp h1).2]
  have hs' : s ∈ V := (hV s).mpr ⟨hw, h⟩
  rw [(key l s hs').2, hl s hs']

include hΨ

/-! ### The decomposition -/

/-- The sum of the space of the singular vectors and of the image of the creation modes is direct. -/
theorem disjoint_singularVectors : Disjoint (singularVectors X) (creationImage X) :=
  Submodule.disjoint_def.mpr fun _ hx h => eq_zero_of_singular hΨ hs G (mem_singularVectors.mp hx) h

/-- **The decomposition of a stable subspace.** Let the subspace `N` be stable under all modes of the currents. Then
every vector of `N` is the sum of a singular vector in `N` and of a combination of vectors `X_x₍ₘ₎u` with `m < 0` and
`u ∈ N`. -/
theorem exists_singular_add {N : Submodule K A} (hN : ∀ a, X.X a ∈ stab N) {v : A} (hv : v ∈ N) :
    ∃ s ∈ N, s ∈ singularVectors X ∧ ∃ t ∈ creationSpan X N, v = s + t := by
  set Y := glInverse K p (two_mul_ne hΨ) with hY
  have hint := G.integrable Y
  obtain ⟨w, hw⟩ := (Submodule.mem_iSup_of_directed _ hint.mono.directed_le).mp (hint.exh ▸ Submodule.mem_top : v ∈ _)
  have : FiniteDimensional K (hint.F w) := hint.fin w
  set D : Module.End K A := (2 * Ψ) • X.L Y - casimirOp X with hD
  have hD1 : ∀ x ∈ N, D x ∈ creationSpan X N := fun x hx => two_sugawara_sub_casimirOp_mem hΨ hN hx
  have hD2 : ∀ x ∈ hint.F w, D x ∈ hint.F w := fun x hx => by
    refine sub_mem (Submodule.smul_mem _ _ (hint.L_mem w x hx)) ?_
    rw [casimirOp_apply]
    exact sum_mem fun i _ => sum_mem fun j _ => Submodule.smul_mem _ _ (hint.zero _ w _ (hint.zero _ w _ hx))
  have hD3 : ∀ x, D x = 0 → x ∈ singularVectors X := fun x hx =>
    mem_singularVectors_of_sugawara_eq hΨ hs G (sub_eq_zero.mp hx)
  -- `D` is bijective on the finite dimensional space `C`
  let C : Submodule K A := creationSpan X N ⊓ hint.F w
  have : FiniteDimensional K C := Submodule.finiteDimensional_of_le inf_le_right
  have hle := creationSpan_le_self hN
  let D' : Module.End K C := D.restrict fun x hx => ⟨hD1 x (hle hx.1), hD2 x hx.2⟩
  have hinj : Function.Injective D' := (injective_iff_map_eq_zero _).mpr fun x hx => Subtype.ext <|
    Submodule.disjoint_def.mp (disjoint_singularVectors hΨ hs G) _ (hD3 _ (congrArg Subtype.val hx))
      (creationSpan_le_creationImage N x.2.1)
  obtain ⟨t, ht⟩ := LinearMap.injective_iff_surjective.mp hinj ⟨D v, hD1 v hv, hD2 v hw⟩
  have ht' : D t.1 = D v := congrArg Subtype.val ht
  exact ⟨v - t.1, sub_mem hv (hle t.2.1), hD3 _ (by rw [map_sub, ht', sub_self]), t.1, t.2.1, (sub_add_cancel _ _).symm⟩

/-- **A stable subspace is the sum of the space of its singular vectors and of `creationSpan X N`.** -/
theorem singularVectors_sup_creationSpan {N : Submodule K A} (hN : ∀ a, X.X a ∈ stab N) :
    N ⊓ singularVectors X ⊔ creationSpan X N = N := by
  refine le_antisymm (sup_le inf_le_left (creationSpan_le_self hN)) fun v hv => ?_
  obtain ⟨s, hsN, hs, t, ht, rfl⟩ := exists_singular_add hΨ hs G hN hv
  exact Submodule.add_mem_sup ⟨hsN, hs⟩ ht

/-- **The singular vectors are a complement of the image of the creation modes.** -/
theorem isCompl_singularVectors : IsCompl (singularVectors X) (creationImage X) := by
  refine ⟨disjoint_singularVectors hΨ hs G, codisjoint_iff.mpr (eq_top_iff.mpr fun v _ => ?_)⟩
  obtain ⟨s, -, hs, t, ht, rfl⟩ := exists_singular_add hΨ hs G (N := ⊤) (fun _ _ _ _ => Submodule.mem_top)
    (Submodule.mem_top (x := v))
  exact Submodule.add_mem_sup hs (creationSpan_le_creationImage _ ht)

end Irrational

/-! ### The projection to the singular vectors -/

section Projection

open Classical in
variable (X) in
/-- **The projection to the singular vectors** along the image of the creation modes. For graded actions of currents of
an irrational level these two subspaces are complementary (`isCompl_singularVectors`). If they are not complementary,
the operator is defined as zero. -/
def singularProj : Module.End K A :=
  if h : IsCompl (singularVectors X) (creationImage X) then (singularVectors X).projection (creationImage X) h else 0

section Compl

variable (h : IsCompl (singularVectors X) (creationImage X))
include h

private theorem singularProj_eq : singularProj X = (singularVectors X).projection (creationImage X) h :=
  dite_eq_left h

/-- The values of the projection are singular vectors. -/
theorem singularProj_mem_singularVectors (v : A) : singularProj X v ∈ singularVectors X := by
  rw [singularProj_eq h]; exact Submodule.projection_apply_mem h v

/-- The projection is the identity on the singular vectors. -/
theorem singularProj_of_singular {s : A} (hs : s ∈ singularVectors X) : singularProj X s = s := by
  rw [singularProj_eq h]; exact Submodule.projection_apply_of_mem_left h hs

/-- The kernel of the projection is the image of the creation modes. -/
theorem singularProj_eq_zero_iff {v : A} : singularProj X v = 0 ↔ v ∈ creationImage X := by
  rw [singularProj_eq h]; exact Submodule.projection_apply_eq_zero_iff h

/-- The difference of a vector and of its projection belongs to the image of the creation modes. -/
theorem sub_singularProj_mem (v : A) : v - singularProj X v ∈ creationImage X := by
  rw [singularProj_eq h]; exact Submodule.sub_projection_mem h v

/-- The projection of the sum of a singular vector `s` and of an element of the image of the creation modes is `s`. -/
theorem singularProj_add {s t : A} (hs : s ∈ singularVectors X) (ht : t ∈ creationImage X) :
    singularProj X (s + t) = s := by
  rw [map_add, singularProj_of_singular h hs, (singularProj_eq_zero_iff h).mpr ht, add_zero]

/-- A linear map that maps singular vectors to singular vectors and the image of the creation modes to the image of the
creation modes commutes with the projection. -/
theorem singularProj_comm {f : Module.End K A} (h1 : ∀ s ∈ singularVectors X, f s ∈ singularVectors X)
    (h2 : ∀ t ∈ creationImage X, f t ∈ creationImage X) (v : A) : f (singularProj X v) = singularProj X (f v) := by
  conv_rhs => rw [← add_sub_cancel (singularProj X v) v, map_add]
  exact (singularProj_add h (h1 _ (singularProj_mem_singularVectors h v)) (h2 _ (sub_singularProj_mem h v))).symm

/-- **The projection commutes with the zero modes of the currents.** -/
theorem singularProj_zeroMode (a : I × I) (v : A) :
    singularProj X (prod (𝕜 := K) 0 (X.X a) v) = prod (𝕜 := K) 0 (X.X a) (singularProj X v) :=
  (singularProj_comm h (f := prod (𝕜 := K) 0 (X.X a)) (fun _ hs => mem_singularVectors.mpr
    (zero_singular a (mem_singularVectors.mp hs))) (fun _ ht => zero_mem_creationImage a ht) v).symm

/-- **The projection commutes with operators that count the modes of the currents**, for example with the operators of
the conformal weight: the commutator of the operator `E` with `X_x₍ₘ₎` is a multiple of `X_x₍ₘ₎`. -/
theorem singularProj_energy {E : Module.End K A} {c : I × I → ℤ → K} (hE : ∀ a m v, E (prod (𝕜 := K) m (X.X a) v) =
    c a m • prod (𝕜 := K) m (X.X a) v + prod (𝕜 := K) m (X.X a) (E v)) (v : A) :
    E (singularProj X v) = singularProj X (E v) := by
  refine singularProj_comm h (fun s hs => mem_singularVectors.mpr fun a n => ?_) (fun t ht => ?_) v
  · have h1 := hE a ((n : ℤ) + 1) s
    rwa [mem_singularVectors.mp hs a n, map_zero, smul_zero, zero_add, eq_comm] at h1
  · refine (Submodule.span_le (p := (creationImage X).comap E)).mpr ?_ ht
    rintro _ ⟨a, m, u, hm, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, hE]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, m, u, hm, rfl⟩))
      (Submodule.subset_span ⟨a, m, E u, hm, rfl⟩)

/-- The projection preserves the parity. -/
theorem singularProj_proj (q : Parity) (v : A) :
    proj (𝕜 := K) q (singularProj X v) = singularProj X (proj (𝕜 := K) q v) := by
  -- the modes of a homogeneous vector, applied to a homogeneous component
  have key : ∀ (q : Parity) (a : I × I) (m : ℤ) (x : A), prod (𝕜 := K) m (X.X a) (proj (𝕜 := K) q x) =
      proj (𝕜 := K) ((gl K p).par a + q) (prod (𝕜 := K) m (X.X a) x) := fun q a m x => by
    have h1 : ∀ r, proj (𝕜 := K) ((gl K p).par a + r) (prod (𝕜 := K) m (X.X a) (proj (𝕜 := K) r x)) =
        prod (𝕜 := K) m (X.X a) (proj (𝕜 := K) r x) := fun r => isHomog_prod (𝕜 := K) m (X.par a) (proj_self r x)
    conv_rhs => rw [← proj_add (𝕜 := K) x, map_add, map_add]
    generalize (gl K p).par a = b at h1
    cases q
    · rw [h1, proj_eq_zero_of_homog (by cases b <;> decide) (h1 Parity.odd), add_zero]
    · rw [h1, proj_eq_zero_of_homog (by cases b <;> decide) (h1 Parity.even), zero_add]
  refine singularProj_comm h (f := proj (𝕜 := K) q) (fun s hs => mem_singularVectors.mpr fun a n => ?_)
    (fun t ht => ?_) v
  · rw [key, mem_singularVectors.mp hs, map_zero]
  · refine (Submodule.span_le (p := (creationImage X).comap (proj (𝕜 := K) (V := A) q))).mpr ?_ ht
    rintro _ ⟨a, m, u, hm, rfl⟩
    refine Submodule.subset_span ⟨a, m, proj (𝕜 := K) ((gl K p).par a + q) u, hm, ?_⟩
    rw [key, ← Parity.add_assoc, Parity.add_self, Parity.even_add]

end Compl

/-! ### Stable subspaces and functoriality -/

section Stable

variable (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ) (hs : IsShift κ (glForm K p (2 * Ψ) 0)) (G : Graded X)
  {N : Submodule K A} (hN : ∀ a, X.X a ∈ stab N)
include hΨ hs G hN

/-- **The projection maps every stable subspace to itself.** -/
theorem singularProj_mem {v : A} (hv : v ∈ N) : singularProj X v ∈ N := by
  obtain ⟨s, hsN, hs', t, ht, rfl⟩ := exists_singular_add hΨ hs G hN hv
  rwa [singularProj_add (isCompl_singularVectors hΨ hs G) hs' (creationSpan_le_creationImage N ht)]

/-- For a vector `v` of a stable subspace `N` the difference of `v` and of its projection is a combination of vectors
`X_x₍ₘ₎u` with `m < 0` and `u ∈ N`. -/
theorem sub_singularProj_mem_creationSpan {v : A} (hv : v ∈ N) : v - singularProj X v ∈ creationSpan X N := by
  obtain ⟨s, hsN, hs', t, ht, rfl⟩ := exists_singular_add hΨ hs G hN hv
  rwa [singularProj_add (isCompl_singularVectors hΨ hs G) hs' (creationSpan_le_creationImage N ht), add_sub_cancel_left]

/-- An element of a stable subspace `N` that belongs to the image of the creation modes is a combination of vectors
`X_x₍ₘ₎u` with `m < 0` and `u ∈ N`, and conversely. -/
theorem inf_creationImage : N ⊓ creationImage X = creationSpan X N := by
  refine le_antisymm (fun v hv => ?_) (le_inf (creationSpan_le_self hN) (creationSpan_le_creationImage N))
  have h := sub_singularProj_mem_creationSpan hΨ hs G hN hv.1
  rwa [(singularProj_eq_zero_iff (isCompl_singularVectors hΨ hs G)).mpr hv.2, sub_zero] at h

/-- **The projection of an equivariant family.** Let the zero modes of the currents act on the vectors `Φ_j` of the
stable subspace `N` as on the basis vectors of the representation `σ`. Then the projections of the vectors `Φ_j` to the
singular vectors form an element of the space of the homomorphisms from `σ` to `N`. -/
theorem singularProj_mem_homSpace {J : Type*} {σ : GlRep K p J} {Φ : J → A} (h1 : ∀ j, Φ j ∈ N)
    (h2 : ∀ x j, prod (𝕜 := K) 0 (X.X x) (Φ j) = Finsupp.linearCombination K Φ (σ.act x j)) :
    (fun j => singularProj X (Φ j)) ∈ homSpace X N σ := by
  have h := isCompl_singularVectors hΨ hs G
  refine ⟨fun j => singularProj_mem hΨ hs G hN (h1 j), fun x n j => ?_⟩
  rcases n with _ | n
  · rw [ite_eq_left rfl, Nat.cast_zero, ← singularProj_zeroMode h, h2, Finsupp.linearCombination_apply,
      Finsupp.linearCombination_apply, map_finsuppSum]
    exact Finsupp.sum_congr fun i _ => map_smul _ _ _
  · rw [ite_eq_right (Nat.succ_ne_zero n), Nat.cast_succ]
    exact mem_singularVectors.mp (singularProj_mem_singularVectors h (Φ j)) x n

variable {A' : Type*} [AddCommGroup A'] [Module K A'] [VertexSuperAlgebra K A'] {κ' : Form (gl K p)}
  {X' : Currents κ' A'} (h' : IsCompl (singularVectors X') (creationImage X')) (f : A →ₗ[K] A')
include h'

/-- **Functoriality of the projection.** Let `f` be a linear map to a second vertex superalgebra with currents `X'`, for
which the singular vectors are also a complement of the image of the creation modes. Let `f(X_x₍ₘ₎v) = c_x X'_x₍ₘ₎f(v)`
for all vectors `v` of the stable subspace `N`, all matrix units `x` and all integers `m`, with numbers `c_x ≠ 0`. Then
`f` commutes with the projections on `N`. For odd operators that supercommute with the currents the `c_x` are signs. -/
theorem singularProj_map (hf : ∀ a, ∃ c : K, c ≠ 0 ∧ ∀ (m : ℤ), ∀ v ∈ N,
    f (prod (𝕜 := K) m (X.X a) v) = c • prod (𝕜 := K) m (X'.X a) (f v)) {v : A} (hv : v ∈ N) :
    f (singularProj X v) = singularProj X' (f v) := by
  obtain ⟨s, hsN, hs', t, ht, rfl⟩ := exists_singular_add hΨ hs G hN hv
  rw [singularProj_add (isCompl_singularVectors hΨ hs G) hs' (creationSpan_le_creationImage N ht), map_add]
  refine (singularProj_add h' (mem_singularVectors.mpr fun a n => ?_) ?_).symm
  · obtain ⟨c, hc, h1⟩ := hf a
    have h2 := h1 ((n : ℤ) + 1) s hsN
    rw [mem_singularVectors.mp hs' a n, map_zero] at h2
    exact (smul_eq_zero.mp h2.symm).resolve_left hc
  · refine (creationSpan_le (S := (creationImage X').comap f) fun a m hm u hu => ?_) ht
    obtain ⟨c, -, h1⟩ := hf a
    rw [Submodule.mem_comap, h1 m u hu]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, m, f u, hm, rfl⟩)

end Stable

end Projection

end W1Infinity.BRST
