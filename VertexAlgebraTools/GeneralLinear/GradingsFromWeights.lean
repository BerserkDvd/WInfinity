module

public import VertexAlgebraTools.GeneralLinear.ChargeParity
public import VertexAlgebraTools.GeneralLinear.Gradings
public import VertexAlgebraTools.OperatorProducts.ProductWeights

import Mathlib.Tactic.Ring

/-!
# Gradings of vertex superalgebras with currents of `𝔤𝔩(M|L)`

Theorems on singular vectors and on BRST cohomology for currents of `𝔤𝔩(M|L)` in a vertex superalgebra need a grading by
conformal weights for which the currents have the weight one, and the zero modes of the currents `E_ii` have to be
diagonalizable with integral eigenvalues (`GeneralLinear.Graded`). This file constructs such gradings. The weights
are in units of `1/2`, and the field has characteristic zero.

* `gradedOfHom`: let the vertex superalgebra be the image of the vertex superalgebra of a list of linear operator
  products with finitely many generators of positive weights. If the currents have weight one and the zero modes of the
  currents `E_ii` multiply the generators by integers, then the action is graded.
* `vglCurrents`, `vglGraded`: the example of the currents in the affine algebra `V^Ψ(𝔤𝔩(M|L))`.
* `LinearOPE.Weight.le_iSup_inf_wtSpace`: a subspace that is stable under the energy operator is the sum of its
  intersections with the weight spaces.

*Idea of the proof.* The zero mode of an even current is a derivation of all products. So every word in the generators
is a simultaneous eigenvector of the zero modes of the currents `E_ii`, and the eigenvalues are integers.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra LinearOPE
open GeneralLinear (glForm glCurrents diagWt)

/-- A subspace that is stable under the energy operator is the sum of its intersections with the weight spaces. -/
theorem LinearOPE.Weight.le_iSup_inf_wtSpace {K G : Type*} [Field K] [CharZero K] {D : LinearOPE K G} (w : Weight D)
    {C : Submodule K D.Voa} (hC : ∀ v ∈ C, w.energy v ∈ C) : C ≤ ⨆ n, C ⊓ w.wtSpace n :=
  VertexAlgebraTools.le_iSup_inf_eigenspace w.iSup_wtSpace hC

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I]

/-- If `Ψ` is irrational, that is not a rational number in the field `K`, then so is `Ψ - 1`. -/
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
    (hgr : ∀ n, gr n = (w.wtSpace n).map f.toLinearMap) {κ : VertexAlgebraTools.InvariantForm (GeneralLinear.gl K p)}
    (X : VertexAlgebraTools.AffineCurrents κ W) (hX : ∀ a, X.X a ∈ gr 2) (c : I → G → ℤ)
    (hc : ∀ i a, prod (𝕜 := K) 0 (X.X (i, i)) (f (Voa.gen D a)) = (c i a : K) • f (Voa.gen D a)) :
    GeneralLinear.Graded X where
  gr := gr
  fin n := by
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
        GeneralLinear.wtSpace X fun i => (l.map fun y => c i y.1).sum := by
      intro l
      rw [GeneralLinear.mem_wtSpace]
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
          rwa [show (GeneralLinear.gl K p).par (i, i) = Parity.even from Parity.add_self _] at h
        rw [Voa.word_cons, ← Voa.prod_gen, f.map_prod, prod_zero_deriv (𝕜 := K) _ _ hp hg, hc, ih, map_smul,
          LinearMap.smul_apply, map_smul, Parity.koszulSign_even_left, one_smul, ← add_smul, List.map_cons,
          List.sum_cons, Int.cast_add]
    rw [eq_top_iff]
    intro x _
    obtain ⟨v, rfl⟩ := hf x
    have hv : v ∈ Submodule.span K {v | ∃ l : List (G × ℤ), (∀ x ∈ l, x.2 < 0) ∧ v = Voa.word D l} :=
      Voa.span_word D ▸ Submodule.mem_top
    refine (Submodule.span_le (p := (⨆ l, GeneralLinear.wtSpace X l).comap f.toLinearMap)).mpr ?_ hv
    rintro _ ⟨l, -, rfl⟩
    exact Submodule.mem_iSup_of_mem _ (key l)

end Graded

/-! ### The affine algebra -/

/-- The currents in `V^Ψ(𝔤𝔩(M|L))`, for the BRST complex. -/
def vglCurrents (p : I → Parity) (Ψ : K) : VertexAlgebraTools.AffineCurrents (glForm K p (Ψ - sdim K p) 1) (VGl p Ψ) :=
  glCurrents (gen_hasOPE (glOPE p (Ψ - sdim K p) 1))

/-- `V^Ψ(𝔤𝔩(M|L))` is graded by the conformal weights. -/
def vglGraded (p : I → Parity) (Ψ : K) : GeneralLinear.Graded (vglCurrents p Ψ) :=
  gradedOfHom (glWeight p (Ψ - sdim K p) 1) rfl (fun _ => Nat.zero_lt_two) (VertexAlgHom.id _)
    Function.surjective_id (glWeight p (Ψ - sdim K p) 1).wtSpace (fun _ => (Submodule.map_id _).symm) _
    (fun x => (Weight.mem_wtSpace _).mpr (Weight.energy_gen _ x)) diagWt (vglCurrents p Ψ).diag

end VertexAlgebraTools
