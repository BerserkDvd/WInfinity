module

public import W1Infinity.BRST.LineOperators.LeadingTerms.SingularDecomposition

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Singular vectors as a direct summand, for an integrable action

The decomposition `N = N^sing ⊕ creationSpan X N` of `SingularDecomposition` and the vanishing of singular vectors in
the image of the creation modes (`eq_zero_of_singular`) assume a grading `G : Graded X` of the vertex superalgebra, and
they use it only through the integrable action `G.integrable _` and its weights. This file states them for an integrable
action of the currents (`Integrable X L`, `L` the Sugawara operator, which contains the integrality of the weights).
They apply to the square-zero extension `A₀ ⋉ T(A)` of the modules with the twist, which is not graded by finite
dimensional pieces of the conformal weight. As in `SingularDecomposition` the level `Ψ` is irrational.

* `eq_zero_of_singular_of_integrable`: **a singular vector in the image of the creation modes is zero.**
* `mem_singularVectors_of_sugawara_eq_of_integrable`: the kernel of `2ΨL - C` consists of singular vectors.
* `disjoint_singularVectors_of_integrable`, `exists_singular_add_of_integrable`,
  `isCompl_singularVectors_of_integrable`: **the decomposition of a stable subspace**
  `N = N ⊓ singularVectors X ⊕ creationSpan X N`, and `singularVectors X ⊕ creationImage X = A`.
* `inf_creationImage_of_integrable`: `N ⊓ creationImage X = creationSpan X N`.

*Proof.* The proofs for a grading `G` apply, with the integrable action in place of `G.integrable _`. A combination `f`
of vectors `X_x₍ₘ₎u`, `m < 0`, with `2Lf = (c₀/Ψ)f` for an integer `c₀` is zero: every vector is annihilated by a
polynomial in `L`, because the subspaces `F w` of the integrable action are finite dimensional, and this polynomial can
be chosen without the zeros `c₀/(2Ψ) + m`, `m < 0`, because `2L` has none of the eigenvalues `c₀/Ψ - m`, `m ≥ 1`. A
singular vector in the image of the creation modes is zero: otherwise the space of these vectors in one of the `F w`
contains a highest weight vector, on which the Casimir operator `C = 2ΨL` is an integer.

The operator `D = 2ΨL - C` maps a stable subspace `N` to `creationSpan X N`. Its kernel consists of singular vectors:
on the intersection of the kernel with one of the `F w`, which is finite dimensional and stable under the zero modes, a
product of factors `C - c` with integers `c` vanishes (the weights are integral), so a product of factors `2ΨL - c`
annihilates the vector; moving a positive mode `X_x₍ₘ₎` through these factors shifts them by `2Ψm`, and for irrational
`Ψ` the shifted factors are injective. So `D` is injective on `creationSpan X N`, hence bijective on its intersection
with `F w`, and for `v ∈ N` the vector `v - t` with `Dt = Dv` is singular.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open Cohomology (Currents Form IsShift stab)
open Cohomology.GlSuper (gl glForm glInverse two_mul_ne Integrable z no_negative' L_primary exists_highest casimir_int
  locally_finite)

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {p : I → Parity} {Ψ : K}
  {A : Type*} [AddCommGroup A] [Module K A] [VertexSuperAlgebra K A] {κ : Form (gl K p)} {X : Currents κ A}
  (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ) (hs : IsShift κ (glForm K p (2 * Ψ) 0))
  (hI : Integrable X (X.L (glInverse K p (two_mul_ne hΨ))))

include hs hI

omit hs in
/-- Every vector belongs to one of the finite dimensional subspaces of the integrable action. -/
private theorem exists_mem_F (v : A) : ∃ w, v ∈ hI.F w :=
  (Submodule.mem_iSup_of_directed _ hI.mono.directed_le).mp (hI.exh ▸ Submodule.mem_top)

/-- **A combination of images of creation modes with `2Lf = (c₀/Ψ)f` vanishes**, for an integer `c₀` and an
integrable action. -/
private theorem eq_zero_of_mem_image_of_integrable {f : A} {c₀ : ℤ}
    (h0 : (2 : K) • X.L (glInverse K p (two_mul_ne hΨ)) f = ((c₀ : K) * Ψ⁻¹) • f) (hf : f ∈ creationImage X) :
    f = 0 := by
  have : CharZero K := algebraRat.charZero K
  set Y := glInverse K p (two_mul_ne hΨ)
  set L := X.L Y with hL
  set e : K := (c₀ : K) * Ψ⁻¹ / 2 with he
  have hf0 : L f = e • f := by
    have h1 := congrArg (fun v => (2 : K)⁻¹ • v) h0
    simp only [smul_smul, inv_mul_cancel₀ (two_ne_zero (α := K)), one_smul] at h1
    rw [h1, he]; congr 1; ring
  -- every vector is annihilated by a polynomial of the Sugawara operator without the zeros `e + m`, `m < 0`
  have hq : ∀ (u : A) (m : ℤ), m < 0 → ∃ q : Polynomial K, q.eval (e + (m : K)) ≠ 0 ∧ Polynomial.aeval L q u = 0 := by
    intro u m hm
    obtain ⟨q, -, hq, hr⟩ := locally_finite X hI u
    refine ⟨q, fun h => ?_, hq⟩
    obtain ⟨v, hv0, hv⟩ := hr _ h
    refine hv0 (no_negative' X hΨ hI hs (-c₀) (2 * (-m).toNat) (by omega) v ?_)
    have h2 : (((-m).toNat : ℤ) : K) = -(m : K) := by rw [Int.toNat_of_nonneg (by omega), Int.cast_neg]
    rw [Int.cast_natCast] at h2
    change (2 : K) • L v + (((2 * (-m).toNat : ℕ) : K) + ((-c₀ : ℤ) : K) * Ψ⁻¹) • v = 0
    rw [hv, Nat.cast_mul, h2, he]
    push_cast
    module
  -- so every combination of images is annihilated by a polynomial that does not vanish at `e`
  have key : ∀ x ∈ creationImage X, ∃ P : Polynomial K, P.eval e ≠ 0 ∧ Polynomial.aeval L P x = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, m, u, hm, rfl⟩ := hx
      obtain ⟨q, hq1, hq2⟩ := hq u m hm
      refine ⟨q.comp (Polynomial.X + Polynomial.C (m : K)), by simpa using hq1, ?_⟩
      have h1 := Cohomology.aeval_intertwine (E := Polynomial.aeval L (Polynomial.X + Polynomial.C (m : K))) (J := L)
        (i := prod (𝕜 := K) m (X.X a)) (fun v => by
          rw [map_add, Polynomial.aeval_X, Polynomial.aeval_C, LinearMap.add_apply, Module.algebraMap_end_apply, hL,
            X.L_X Y hs a m v, sub_add_cancel]) q u
      rw [Polynomial.aeval_comp, h1, hq2, map_zero]
    | zero => exact ⟨1, by simp, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨P, hP, hx⟩ := hx
      obtain ⟨Q, hQ, hy⟩ := hy
      refine ⟨P * Q, by rw [Polynomial.eval_mul]; exact mul_ne_zero hP hQ, ?_⟩
      rw [map_add, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hy, map_zero, add_zero, ← mul_apply_eq_comp,
        ← map_mul, mul_comm, map_mul, mul_apply_eq_comp, hx, map_zero]
    | smul r x _ hx =>
      obtain ⟨P, hP, hx⟩ := hx
      exact ⟨P, hP, by rw [map_smul, hx, smul_zero]⟩
  obtain ⟨P, hP, h1⟩ := key f hf
  exact (smul_eq_zero.mp ((Module.End.aeval_apply_of_mem_apply_eq_smul hf0).symm.trans h1)).resolve_left hP

/-- **A singular vector in the image of the creation modes is zero**, for an integrable action of currents of an
irrational level. -/
theorem eq_zero_of_singular_of_integrable {f : A} (h0 : ∀ a (n : ℕ), prod (𝕜 := K) ((n : ℤ) + 1) (X.X a) f = 0)
    (hf : f ∈ creationImage X) : f = 0 := by
  have : CharZero K := algebraRat.charZero K
  obtain ⟨w, hw⟩ := exists_mem_F hΨ hI f
  -- the space `P` of all these vectors in the finite dimensional subspace `F w`
  let P : Submodule K A := (hI.F w ⊓ ⨅ (a : I × I) (n : ℕ), LinearMap.ker (prod (𝕜 := K) ((n : ℤ) + 1) (X.X a))) ⊓
    creationImage X
  have hP : ∀ x, x ∈ P ↔ (x ∈ hI.F w ∧ ∀ a (n : ℕ), prod (𝕜 := K) ((n : ℤ) + 1) (X.X a) x = 0) ∧
      x ∈ creationImage X := fun x => by simp only [P, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
  have : FiniteDimensional K (hI.F w) := hI.fin w
  have : FiniteDimensional K P := Submodule.finiteDimensional_of_le (inf_le_left.trans inf_le_left)
  by_contra hne
  -- it contains a highest weight vector, on which the Casimir operator is an integer
  obtain ⟨ht, hinj⟩ : ∃ ht : I → ℤ, Function.Injective ht :=
    ⟨fun i => ((Fintype.equivFin I i : ℕ) : ℤ),
      Nat.cast_injective.comp (Fin.val_injective.comp (Fintype.equivFin I).injective)⟩
  obtain ⟨x, hx, hx0, ⟨l, hl⟩, hhw⟩ := exists_highest X hI.wt (P.ne_bot_iff.mpr ⟨f, (hP f).mpr ⟨⟨hw, h0⟩, hf⟩, hne⟩)
    (fun a x hx => (hP _).mpr ⟨⟨hI.zero a w x ((hP x).mp hx).1.1, zero_singular a ((hP x).mp hx).1.2⟩,
      zero_mem_creationImage a ((hP x).mp hx).2⟩) ht
  obtain ⟨c, hc⟩ := casimir_int X hinj hl hhw
  obtain ⟨⟨-, hx1⟩, hx2⟩ := (hP x).mp hx
  refine hx0 (eq_zero_of_mem_image_of_integrable hΨ hs hI (c₀ := c) ?_ hx2)
  rw [L_primary X _ hx1]
  refine (congrArg _ (GlRep.sum_strForm (p := p) (2 * Ψ)⁻¹ fun a b => z X a (z X b x))).trans ?_
  rw [hc, mul_inv]
  module

/-- **Generalized eigenvectors with integral eigenvalues are singular**, for an integrable action: if a product of
factors `2ΨL - c` with integers `c` annihilates a vector, then the vector is singular. -/
private theorem mem_singularVectors_of_factors_of_integrable {l : List ℤ} {s : A}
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
      refine no_negative' X hΨ hI hs (-c) (2 * (n + 1)) (by omega) _ ?_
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

/-- **The kernel of `2ΨL - C` consists of singular vectors**, for an integrable action. -/
theorem mem_singularVectors_of_sugawara_eq_of_integrable {s : A}
    (h : (2 * Ψ) • X.L (glInverse K p (two_mul_ne hΨ)) s = casimirOp X s) : s ∈ singularVectors X := by
  set Y := glInverse K p (two_mul_ne hΨ) with hY
  obtain ⟨w, hw⟩ := exists_mem_F hΨ hI s
  have : FiniteDimensional K (hI.F w) := hI.fin w
  -- the kernel in the finite dimensional subspace is stable under the zero modes
  let V : Submodule K A := hI.F w ⊓ LinearMap.ker ((2 * Ψ) • X.L Y - casimirOp X)
  have hV : ∀ x, x ∈ V ↔ x ∈ hI.F w ∧ (2 * Ψ) • X.L Y x = casimirOp X x := fun x => by
    rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, sub_eq_zero]
  have hz : ∀ a, ∀ x ∈ V, z X a x ∈ V := fun a x hx => by
    rw [hV] at hx ⊢
    refine ⟨hI.zero a w x hx.1, ?_⟩
    have h1 := X.L_X Y hs a 0 x
    rw [Int.cast_zero, zero_smul, sub_zero] at h1
    rw [casimirOp_z, ← hx.2, map_smul]
    exact congrArg _ h1
  have : FiniteDimensional K V := Submodule.finiteDimensional_of_le inf_le_left
  obtain ⟨l, hl⟩ := exists_casimir_factors hI.wt V hz
  refine mem_singularVectors_of_factors_of_integrable hΨ hs hI (l := l) ?_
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

/-- The sum of the space of the singular vectors and of the image of the creation modes is direct, for an integrable
action. -/
theorem disjoint_singularVectors_of_integrable : Disjoint (singularVectors X) (creationImage X) :=
  Submodule.disjoint_def.mpr fun _ hx h =>
    eq_zero_of_singular_of_integrable hΨ hs hI (mem_singularVectors.mp hx) h

/-- **The decomposition of a stable subspace**, for an integrable action: every vector of `N` is the sum of a singular
vector in `N` and of a combination of vectors `X_x₍ₘ₎u` with `m < 0` and `u ∈ N`. -/
theorem exists_singular_add_of_integrable {N : Submodule K A} (hN : ∀ a, X.X a ∈ stab N) {v : A} (hv : v ∈ N) :
    ∃ s ∈ N, s ∈ singularVectors X ∧ ∃ t ∈ creationSpan X N, v = s + t := by
  set Y := glInverse K p (two_mul_ne hΨ) with hY
  obtain ⟨w, hw⟩ := exists_mem_F hΨ hI v
  have : FiniteDimensional K (hI.F w) := hI.fin w
  set D : Module.End K A := (2 * Ψ) • X.L Y - casimirOp X with hD
  have hD1 : ∀ x ∈ N, D x ∈ creationSpan X N := fun x hx => two_sugawara_sub_casimirOp_mem hΨ hN hx
  have hD2 : ∀ x ∈ hI.F w, D x ∈ hI.F w := fun x hx => by
    refine sub_mem (Submodule.smul_mem _ _ (hI.L_mem w x hx)) ?_
    rw [casimirOp_apply]
    exact sum_mem fun i _ => sum_mem fun j _ => Submodule.smul_mem _ _ (hI.zero _ w _ (hI.zero _ w _ hx))
  have hD3 : ∀ x, D x = 0 → x ∈ singularVectors X := fun x hx =>
    mem_singularVectors_of_sugawara_eq_of_integrable hΨ hs hI (sub_eq_zero.mp hx)
  -- `D` is bijective on the finite dimensional space `C`
  let C : Submodule K A := creationSpan X N ⊓ hI.F w
  have : FiniteDimensional K C := Submodule.finiteDimensional_of_le inf_le_right
  have hle := creationSpan_le_self hN
  let D' : Module.End K C := D.restrict fun x hx => ⟨hD1 x (hle hx.1), hD2 x hx.2⟩
  have hinj : Function.Injective D' := (injective_iff_map_eq_zero _).mpr fun x hx => Subtype.ext <|
    Submodule.disjoint_def.mp (disjoint_singularVectors_of_integrable hΨ hs hI) _ (hD3 _ (congrArg Subtype.val hx))
      (creationSpan_le_creationImage N x.2.1)
  obtain ⟨t, ht⟩ := LinearMap.injective_iff_surjective.mp hinj ⟨D v, hD1 v hv, hD2 v hw⟩
  have ht' : D t.1 = D v := congrArg Subtype.val ht
  exact ⟨v - t.1, sub_mem hv (hle t.2.1), hD3 _ (by rw [map_sub, ht', sub_self]), t.1, t.2.1, (sub_add_cancel _ _).symm⟩

/-- **The singular vectors are a complement of the image of the creation modes**, for an integrable action. -/
theorem isCompl_singularVectors_of_integrable : IsCompl (singularVectors X) (creationImage X) := by
  refine ⟨disjoint_singularVectors_of_integrable hΨ hs hI, codisjoint_iff.mpr (eq_top_iff.mpr fun v _ => ?_)⟩
  obtain ⟨s, -, hs, t, ht, rfl⟩ := exists_singular_add_of_integrable hΨ hs hI (N := ⊤)
    (fun _ _ _ _ => Submodule.mem_top) (Submodule.mem_top (x := v))
  exact Submodule.add_mem_sup hs (creationSpan_le_creationImage _ ht)

/-- An element of a stable subspace `N` that belongs to the image of the creation modes is a combination of vectors
`X_x₍ₘ₎u` with `m < 0` and `u ∈ N`, and conversely, for an integrable action. -/
theorem inf_creationImage_of_integrable {N : Submodule K A} (hN : ∀ a, X.X a ∈ stab N) :
    N ⊓ creationImage X = creationSpan X N := by
  refine le_antisymm (fun v hv => ?_) (le_inf (creationSpan_le_self hN) (creationSpan_le_creationImage N))
  -- the singular part of `v` is a singular vector in the image of the creation modes
  obtain ⟨s, -, hs', t, ht, rfl⟩ := exists_singular_add_of_integrable hΨ hs hI hN hv.1
  have h0 : s = 0 := eq_zero_of_singular_of_integrable hΨ hs hI (mem_singularVectors.mp hs')
    (by simpa using sub_mem hv.2 (creationSpan_le_creationImage N ht))
  rwa [h0, zero_add]

end W1Infinity.BRST
