module

public import W1Infinity.BRST.Cohomology.Graded
public import W1Infinity.BRST.CosetEven
public import W1Infinity.BRST.Lines

import Mathlib.Tactic.Ring

/-!
# The graded actions of `𝔤𝔩(N|L)` on the matter algebras

The theorems on relative BRST cohomology and on singular vectors in `Cohomology/` need a grading of the matter algebra
by conformal weights for which the currents of `𝔤𝔩(N|L)` have the weight one, and the zero modes of the currents `E_ii`
have to be diagonalizable with integral eigenvalues (`Cohomology.GlSuper.Graded`). This file provides such gradings.
The weights are in units of `1/2`, and the field has characteristic zero.

* `gradedOfHom`: let the matter algebra be the image of the vertex superalgebra of a list of linear operator products
  with finitely many generators of positive weights. If the currents have weight one and the zero modes of the currents
  `E_ii` multiply the generators by integers, then the action is graded.
* `vglCurrents`, `vglGraded`: the currents in `V^Ψ(𝔤𝔩(N|L))`.
* `matterGraded`: the total currents `matterCurrents` in `V^Ψ(𝔤𝔩(N|L)) ⊗ Sb`, with the grading `matterWt`.
* `oneCurrents`, `oneGraded`: the currents of `𝔤𝔩(M|L)` in `V^Ψ(𝔤𝔩(M+1|L))`. The parity of the vectors is the parity of
  their charge (`one_charged`).
* `LinearOPE.Weight.le_iSup_inf_wtSpace`: a subspace that is stable under the energy operator is the sum of its
  intersections with the weight spaces.

*Idea of the proof.* The zero mode of an even current is a derivation of all products. So every word in the generators
is a simultaneous eigenvector of the zero modes of the currents `E_ii`, and the eigenvalues are integers.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open Cohomology.GlSuper (glForm glCurrents diagWt)
open scoped TensorProduct

/-- A subspace that is stable under the energy operator is the sum of its intersections with the weight spaces. -/
theorem LinearOPE.Weight.le_iSup_inf_wtSpace {K G : Type*} [Field K] [CharZero K] {D : LinearOPE K G} (w : Weight D)
    {C : Submodule K D.Voa} (hC : ∀ v ∈ C, w.energy v ∈ C) : C ≤ ⨆ n, C ⊓ w.wtSpace n :=
  Cohomology.le_iSup_inf (D := fun _ : Unit => w.energy) (μ := fun (n : ℕ) _ => (n : K))
    (fun _ _ h => Nat.cast_injective (congrFun h ())) (fun _ _ hx _ => w.mem_wtSpace.mp hx) w.iSup_wtSpace fun _ => hC

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I]

/-- If `Ψ` is irrational, then so is the level `Ψ - 1` of the currents of `𝔤𝔩(M|L)` in the matter algebras. -/
theorem sub_one_irrational {Ψ : K} (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ) (q : ℚ) : algebraMap ℚ K q ≠ Ψ - 1 := fun h =>
  hΨ (q + 1) (by rw [map_add, h, map_one, sub_add_cancel])

/-! ### Gradings -/

section Graded

variable {p : I → Parity} {W : Type*} [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W]

/-- **A graded action.** The matter algebra `W` is the image of the vertex superalgebra of a list `D` of operator
products with finitely many generators of positive weights, the currents have weight one, and the zero mode of the
current `E_ii` multiplies the generator `a` by the integer `c i a`. The space `gr n` is the image of the vectors of the
weight `n/2`. -/
def gradedOfHom {G : Type*} [Finite G] {D : LinearOPE K G} (w : Weight D) (hs : w.scale = 2) (hw : ∀ a, 0 < w.wt a)
    (f : VertexAlgHom K D.Voa W) (hf : Function.Surjective f) (gr : ℕ → Submodule K W)
    (hgr : ∀ n, gr n = (w.wtSpace n).map f.toLinearMap) {κ : Cohomology.Form (Cohomology.GlSuper.gl K p)}
    (X : Cohomology.Currents κ W) (hX : ∀ a, X.X a ∈ gr 2) (c : I → G → ℤ)
    (hc : ∀ i a, prod (𝕜 := K) 0 (X.X (i, i)) (f (Voa.gen D a)) = (c i a : K) • f (Voa.gen D a)) :
    Cohomology.GlSuper.Graded X where
  gr := gr
  fin n := by
    have : CharZero K := algebraRat.charZero K
    have := w.finite_wtSpace hw (by omega) n
    rw [hgr]
    exact inferInstance
  top := by
    simp only [hgr]
    rw [← Submodule.map_iSup, w.iSup_wtSpace, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr hf
  prod_mem d e n x y hx hy k hk := by
    rw [hgr] at hx hy ⊢
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := hy
    exact ⟨prod (𝕜 := K) n x y, w.prod_mem_wtSpace hx hy (by rw [hk, hs]; push_cast; ring), f.map_prod n x y⟩
  prod_zero d e n x y hx hy hn := by
    rw [hgr] at hx hy
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := hy
    have h := f.map_prod n x y
    rw [w.prod_eq_zero_of_lt hx hy (by rw [hs]; push_cast; linarith), map_zero] at h
    exact h.symm
  curr := hX
  wt := by
    have key : ∀ l : List (G × ℤ), f (Voa.word D l) ∈
        Cohomology.GlSuper.wtSpace X fun i => (l.map fun y => c i y.1).sum := by
      intro l
      rw [Cohomology.GlSuper.mem_wtSpace]
      intro i
      change prod (𝕜 := K) 0 (X.X (i, i)) _ = _
      induction l with
      | nil =>
        rw [Voa.word_nil, ← Voa.vac_eq, f.map_vac, prod_vac_nonneg _ _ le_rfl, List.map_nil, List.sum_nil,
          Int.cast_zero, zero_smul]
      | cons y l ih =>
        have hg : proj (𝕜 := K) (D.par y.1) (f (Voa.gen D y.1)) = f (Voa.gen D y.1) := by
          rw [← f.map_proj, Voa.gen_homog]
        have hp : proj (𝕜 := K) Parity.even (X.X (i, i)) = X.X (i, i) := by
          have h := X.par (i, i)
          rwa [show (Cohomology.GlSuper.gl K p).par (i, i) = Parity.even from Parity.add_self _] at h
        rw [Voa.word_cons, ← Voa.prod_gen, f.map_prod, prod_zero_deriv (𝕜 := K) _ _ hp hg, hc, ih, map_smul,
          LinearMap.smul_apply, map_smul, Parity.koszulSign_even_left, one_smul, ← add_smul, List.map_cons,
          List.sum_cons, Int.cast_add]
    rw [eq_top_iff]
    intro x _
    obtain ⟨v, rfl⟩ := hf x
    have hv : v ∈ Submodule.span K {v | ∃ l : List (G × ℤ), (∀ x ∈ l, x.2 < 0) ∧ v = Voa.word D l} :=
      Voa.span_word D ▸ Submodule.mem_top
    refine (Submodule.span_le (p := (⨆ l, Cohomology.GlSuper.wtSpace X l).comap f.toLinearMap)).mpr ?_ hv
    rintro _ ⟨l, -, rfl⟩
    exact Submodule.mem_iSup_of_mem _ (key l)

end Graded

/-! ### The affine algebra -/

/-- The currents in `V^Ψ(𝔤𝔩(N|L))`, for the BRST complex. -/
def vglCurrents (p : I → Parity) (Ψ : K) : Cohomology.Currents (glForm K p (Ψ - sdim K p) 1) (VGl p Ψ) :=
  glCurrents (gen_hasOPE (glOPE p (Ψ - sdim K p) 1))

/-- `V^Ψ(𝔤𝔩(N|L))` is graded by the conformal weights. -/
def vglGraded (p : I → Parity) (Ψ : K) : Cohomology.GlSuper.Graded (vglCurrents p Ψ) :=
  gradedOfHom (glWeight p (Ψ - sdim K p) 1) rfl (fun _ => Nat.zero_lt_two) (VertexAlgHom.id _)
    Function.surjective_id (glWeight p (Ψ - sdim K p) 1).wtSpace (fun _ => (Submodule.map_id _).symm) _
    (fun x => (Weight.mem_wtSpace _).mpr (Weight.energy_gen _ x)) diagWt (vglCurrents p Ψ).diag

/-! ### The case `N = M` -/

/-- The total currents have weight one. -/
theorem totalCurrent_mem (p : I → Parity) (Ψ : K) (x : I × I) : totalCurrent p Ψ x ∈ matterWt p Ψ 2 := by
  have hA : curr p (Ψ - sdim K p) 1 x ⊗ₜ[K] vac (𝕜 := K) (V := Pairs K p) ∈ matterWt p Ψ 2 :=
    ⟨Voa.gen _ (.inl x), (Weight.mem_wtSpace _).mpr (Weight.energy_gen _ _), toTensor_inl _ _ x⟩
  have hs : ∀ a, vac (𝕜 := K) (V := VGl p Ψ) ⊗ₜ[K] Voa.gen (pairOPE K p) a ∈ matterWt p Ψ 1 := fun a =>
    ⟨Voa.gen _ (.inr a), (Weight.mem_wtSpace _).mpr (Weight.energy_gen _ _), toTensor_inr _ _ a⟩
  refine add_mem hA ?_
  have e : vac (𝕜 := K) (V := VGl p Ψ) ⊗ₜ[K] bilinear K (Voa.gen (pairOPE K p)) x =
      prod (𝕜 := K) (-1) (vac (𝕜 := K) ⊗ₜ[K] Voa.gen (pairOPE K p) (.inr x.1))
        (vac (𝕜 := K) ⊗ₜ[K] Voa.gen (pairOPE K p) (.inl x.2)) :=
    (CosetInvariants.tensorInrHom (𝕜 := K) (V := VGl p Ψ) (W := Pairs K p)).map_prod (-1) _ _
  rw [e]
  exact prod_mem_matterWt (hs (.inr x.1)) (hs (.inl x.2)) (by norm_num)

/-- `V^Ψ(𝔤𝔩(N|L)) ⊗ Sb` is graded by the conformal weights `matterWt`. -/
def matterGraded (p : I → Parity) (Ψ : K) : Cohomology.GlSuper.Graded (matterCurrents p Ψ) :=
  gradedOfHom (matterWeight p Ψ) rfl (by rintro (a | a); exacts [Nat.zero_lt_two, Nat.one_pos]) (toTensor _ _)
    (tensorEquiv _ _).surjective (matterWt p Ψ) (fun _ => rfl) _ (totalCurrent_mem p Ψ) matterDiag
    (totalCurrent_diag p Ψ)

/-! ### The case `N = M + 1` -/

/-- The currents of `𝔤𝔩(M|L)` in `V^Ψ(𝔤𝔩(M+1|L))`, for the BRST complex. Their level is `Ψ - 1`. -/
def oneCurrents (p : I → Parity) (Ψ : K) :
    Cohomology.Currents (glForm K p (Ψ - 1 - sdim K p) 1) (VGl (oneParity p) Ψ) := glCurrents (oneCurr_hasOPE p Ψ)

/-- `V^Ψ(𝔤𝔩(M+1|L))` is graded by the conformal weights, with respect to the currents of `𝔤𝔩(M|L)`. -/
def oneGraded (p : I → Parity) (Ψ : K) : Cohomology.GlSuper.Graded (oneCurrents p Ψ) :=
  gradedOfHom (glWeight (oneParity p) (Ψ - sdim K (oneParity p)) 1) rfl (fun _ => Nat.zero_lt_two)
    (VertexAlgHom.id _) Function.surjective_id (glWeight (oneParity p) (Ψ - sdim K (oneParity p)) 1).wtSpace
    (fun _ => (Submodule.map_id _).symm) _
    (fun x => (Weight.mem_wtSpace _).mpr (Weight.energy_gen _ (some x.1, some x.2)))
    (fun i => diagWt (some i)) fun i => (vglCurrents (oneParity p) Ψ).diag (some i)

/-- The parity of a vector of `V^Ψ(𝔤𝔩(M+1|L))` is the parity of its charge, that is of its eigenvalue for the zero mode
of `∑_{p(i) odd} E_ii`, where `i` runs over the indices of `𝔤𝔩(M|L)`. -/
theorem one_charged (p : I → Parity) (Ψ : K) (v : VGl (oneParity p) Ψ) :
    v ∈ Submodule.span K (chargedSet K (oddCharge (oneCurrents p Ψ))) := by
  refine charged_of_generators (X := oneCurrents p Ψ) (D := glOPE (oneParity p) (Ψ - sdim K (oneParity p)) 1)
    (f := VertexAlgHom.id _) Function.surjective_id (fun i => diagWt (some i))
    (fun i => (vglCurrents (oneParity p) Ψ).diag (some i)) (fun y => ?_) v
  -- the additional index is even, so it does not contribute
  have h : ∑ i, oddDeg (p i) * diagWt (some i) y = oddWt (oneParity p) y := by
    rw [← sum_oddDeg_diagWt, Fintype.sum_option]
    simp [oneParity, oddDeg]
  exact (congrArg intPar h).trans (intPar_oddWt _ y)

end W1Infinity.BRST
