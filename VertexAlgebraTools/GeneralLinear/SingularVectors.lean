module

public import VertexAlgebraTools.GeneralLinear.GradingsFromWeights
import Mathlib.Tactic.Module

/-!
# Singular vectors, and images of the creation modes, at irrational level

Consider an integrable action of currents `J_ab` of `𝔤𝔩(M|L)` with the form `(Ψ - d) str(xy) + str x str y`, where
`d = M - L` and `Ψ` is not a rational number. Let `L` be the Sugawara operator, so that `[L, J₍ₘ₎] = -m J₍ₘ₎` for
every current `J`. This file contains two consequences of the fact that the eigenvalues of the Casimir operator are
integers.

* `vgl_singular`: a vector in `V^Ψ(𝔤𝔩(M|L))` that is annihilated by all modes `J₍ₘ₎`, `m ≥ 1`, is a multiple of the
  vacuum.
* `eq_zero_of_mem_image_of_integrable`: let `2Lf = (c₀/Ψ)f` with an integer `c₀`. If `f` is a combination of vectors
  `J₍₋ₘ₎u`, `m ≥ 1`, then `f = 0`. The case of a graded action is `eq_zero_of_mem_image'`. In particular a vector that
  commutes with the currents and is a combination of such vectors vanishes (`eq_zero_of_mem_image`).

*Proof of the first statement.* In `V^Ψ(𝔤𝔩(M|L))` the operator `L` is the conformal weight (`two_sugawara`). On the
space `S` of the vectors that are annihilated by all `J₍ₘ₎`, `m ≥ 1`, it is the Casimir operator divided by `2Ψ`. So
`S` contains no nonzero vector of a weight `n ≠ 0` (`GeneralLinear.no_singular`). The space `S` is stable under
`L`, so it is the sum of its intersections with the weight spaces, and it consists of multiples of the vacuum.

*Proof of the second statement.* Let `e = c₀/(2Ψ)`. Every vector `u` is annihilated by a polynomial `q(L)`, because it
belongs to a finite dimensional subspace that is stable under `L`, and one can choose the polynomial such that
`q(e - m) ≠ 0` for `m ≥ 1`, because `L` has none of the eigenvalues `e - m` (`GeneralLinear.no_negative'`). Then
`q(L - m)` annihilates `J₍₋ₘ₎u`. So every combination `f` of such vectors is annihilated by a polynomial `P(L)` with
`P(e) ≠ 0`. If `Lf = ef`, then `P(e)f = 0`. The operator `L` annihilates the vectors that commute with the currents, so
for these vectors `c₀ = 0`.

*Source.* The first statement implies that `V^Ψ(𝔤𝔩(M|L))` is simple for irrational `Ψ`. This is also a consequence of
Corollary 3.2.2 of M. Gorelik and V. Kac, arXiv:math-ph/0606002, which has another proof.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra LinearOPE
open GeneralLinear (Graded Integrable glForm glInverse two_mul_ne isSugawaraForm_glForm)

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {p : I → Parity} {Ψ : K}

/-! ### Singular vectors of the affine algebra -/

section Singular

variable (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ)
include hΨ

/-- In `V^Ψ(𝔤𝔩(M|L))` the Sugawara operator is the operator of the conformal weight. (The operator `energy` gives the
weight in units of `1/2`.) -/
theorem two_sugawara (v : VGl p Ψ) : (2 : K) • (vglCurrents p Ψ).L (glInverse K p (two_mul_ne hΨ)) v =
    (glWeight p (Ψ - sdim K p) 1).energy v := by
  set Y := glInverse K p (two_mul_ne hΨ)
  set w := glWeight p (Ψ - sdim K p) (1 : K)
  refine Voa.linearMap_ext (f := (2 : K) • (vglCurrents p Ψ).L Y) (g := w.energy) ?_ (fun a m v _ hv => ?_) v
  · change (2 : K) • prod (𝕜 := K) 1 ((vglCurrents p Ψ).Ω Y) (vac (𝕜 := K)) = _
    rw [prod_vac_nonneg _ _ zero_le_one, smul_zero]
    exact w.energy_vac.symm
  · change (2 : K) • (vglCurrents p Ψ).L Y v = w.energy v at hv
    change (2 : K) • (vglCurrents p Ψ).L Y (Voa.op _ a m v) = w.energy (Voa.op _ a m v)
    have h : (vglCurrents p Ψ).L Y (Voa.op _ a m v) = Voa.op _ a m ((vglCurrents p Ψ).L Y v) -
        (m : K) • Voa.op _ a m v := by
      simp only [← Voa.prod_gen]
      exact (vglCurrents p Ψ).L_X Y (isSugawaraForm_glForm K p Ψ) a m v
    rw [h, w.energy_op, ← hv, map_smul, Weight.deg]
    change _ = (((2 : ℕ) - (2 : ℕ) * (m + 1) : ℤ) : K) • _ + _
    push_cast
    module

/-- **`V^Ψ(𝔤𝔩(M|L))` has no singular vectors for irrational `Ψ`**: a vector that is annihilated by all positive modes of
the currents is a multiple of the vacuum. -/
theorem vgl_singular {v : VGl p Ψ}
    (hv : ∀ x (n : ℕ), prod (𝕜 := K) ((n : ℤ) + 1) (curr p (Ψ - sdim K p) 1 x) v = 0) :
    v ∈ Submodule.span K {Voa.vac (glOPE p (Ψ - sdim K p) 1)} := by
  have : CharZero K := algebraRat.charZero K
  set w := glWeight p (Ψ - sdim K p) (1 : K)
  let S : Submodule K (VGl p Ψ) :=
    ⨅ (x : I × I) (n : ℕ), LinearMap.ker (prod (𝕜 := K) ((n : ℤ) + 1) (curr p (Ψ - sdim K p) 1 x))
  have hS : ∀ u, u ∈ S ↔ ∀ x (n : ℕ), prod (𝕜 := K) ((n : ℤ) + 1) (curr p (Ψ - sdim K p) 1 x) u = 0 := fun u => by
    simp [S, Submodule.mem_iInf]
  -- the energy operator preserves the space of these vectors
  have hE : ∀ u ∈ S, w.energy u ∈ S := fun u hu => by
    rw [hS] at hu ⊢
    intro x n
    have h1 := w.energy_op x ((n : ℤ) + 1) u
    have h2 := hu x n
    rw [Voa.prod_gen] at h2 ⊢
    rwa [h2, map_zero, smul_zero, zero_add, eq_comm] at h1
  refine (w.le_iSup_inf_wtSpace hE).trans (iSup_le fun n => ?_) ((hS v).mpr hv)
  rintro u ⟨hu, hn⟩
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rwa [← w.wtSpace_zero fun _ => Nat.zero_lt_two]
  · -- the vectors of positive weight with this property vanish
    have h := GeneralLinear.no_singular _ hΨ ((vglGraded p Ψ).integrable (glInverse K p (two_mul_ne hΨ)))
      (isSugawaraForm_glForm K p Ψ) (n : ℤ) (by omega) u ((hS u).mp hu) (by
        rw [two_sugawara hΨ, Int.cast_natCast]; exact w.mem_wtSpace.mp hn)
    exact h ▸ zero_mem _

end Singular

/-! ### Images of the creation operators -/

section Image

variable {A : Type*} [AddCommGroup A] [Module K A] [VertexSuperAlgebra K A]
  {κ : VertexAlgebraTools.InvariantForm (GeneralLinear.gl K p)} {X : VertexAlgebraTools.AffineCurrents κ A}

/-- **An eigenvector of the Sugawara operator `L` with an eigenvalue `c₀/(2Ψ)`, `c₀ ∈ ℤ`, is no combination of images of
creation operators.** Consider an integrable action of the currents of `𝔤𝔩(M|L)` of an irrational level `Ψ`, and let
`2Lf = (c₀/Ψ)f` with an integer `c₀`. If `f` is a combination of vectors `J₍ₘ₎u` with currents `J` and `m < 0`, then
`f = 0`. The condition `hs` says that the form of the currents belongs to the level `Ψ`. -/
theorem eq_zero_of_mem_image_of_integrable (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ)
    (hs : VertexAlgebraTools.IsSugawaraForm κ (glForm K p (2 * Ψ) 0))
      (hI : Integrable X (X.L (glInverse K p (two_mul_ne hΨ))))
    {f : A} {c₀ : ℤ} (h0 : (2 : K) • X.L (glInverse K p (two_mul_ne hΨ)) f = ((c₀ : K) * Ψ⁻¹) • f)
    (hf : f ∈ Submodule.span K {v | ∃ a, ∃ m : ℤ, ∃ u, m < 0 ∧ v = prod (𝕜 := K) m (X.X a) u}) : f = 0 := by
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
    obtain ⟨q, -, hq, hr⟩ := GeneralLinear.locally_finite X hI u
    refine ⟨q, fun h => ?_, hq⟩
    obtain ⟨v, hv0, hv⟩ := hr _ h
    refine hv0 (GeneralLinear.no_negative' X hΨ hI hs (-c₀) (2 * (-m).toNat) (by omega) v ?_)
    have h2 : (((-m).toNat : ℤ) : K) = -(m : K) := by rw [Int.toNat_of_nonneg (by omega), Int.cast_neg]
    rw [Int.cast_natCast] at h2
    change (2 : K) • L v + (((2 * (-m).toNat : ℕ) : K) + ((-c₀ : ℤ) : K) * Ψ⁻¹) • v = 0
    rw [hv, Nat.cast_mul, h2, he]
    push_cast
    module
  -- so every combination of images is annihilated by a polynomial that does not vanish at `e`
  have key : ∀ x ∈ Submodule.span K {v | ∃ a, ∃ m : ℤ, ∃ u, m < 0 ∧ v = prod (𝕜 := K) m (X.X a) u},
      ∃ P : Polynomial K, P.eval e ≠ 0 ∧ Polynomial.aeval L P x = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, m, u, hm, rfl⟩ := hx
      obtain ⟨q, hq1, hq2⟩ := hq u m hm
      refine ⟨q.comp (Polynomial.X + Polynomial.C (m : K)), by simpa using hq1, ?_⟩
      have h1 := VertexAlgebraTools.aeval_intertwine (E := Polynomial.aeval L (Polynomial.X + Polynomial.C (m : K)))
        (J := L)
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

/-- The statement of `eq_zero_of_mem_image_of_integrable` for a graded action of the currents. -/
theorem eq_zero_of_mem_image' (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ)
    (hs : VertexAlgebraTools.IsSugawaraForm κ (glForm K p (2 * Ψ) 0)) (G : Graded X) {f : A} {c₀ : ℤ}
    (h0 : (2 : K) • X.L (glInverse K p (two_mul_ne hΨ)) f = ((c₀ : K) * Ψ⁻¹) • f)
    (hf : f ∈ Submodule.span K {v | ∃ a, ∃ m : ℤ, ∃ u, m < 0 ∧ v = prod (𝕜 := K) m (X.X a) u}) : f = 0 :=
  eq_zero_of_mem_image_of_integrable hΨ hs (G.integrable _) h0 hf

/-- **The commutant contains no images of creation operators.** Consider a graded action of the currents of `𝔤𝔩(M|L)`
of an irrational level `Ψ`. If a vector commutes with the currents and is a combination of vectors `J₍ₘ₎u` with currents
`J` and `m < 0`, then it is zero. The condition `hs` says that the form of the currents belongs to the level `Ψ`. -/
theorem eq_zero_of_mem_image (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ)
    (hs : VertexAlgebraTools.IsSugawaraForm κ (glForm K p (2 * Ψ) 0)) (G : Graded X) {f : A}
    (h0 : ∀ a (n : ℕ), prod (𝕜 := K) (n : ℤ) (X.X a) f = 0)
    (hf : f ∈ Submodule.span K {v | ∃ a, ∃ m : ℤ, ∃ u, m < 0 ∧ v = prod (𝕜 := K) m (X.X a) u}) : f = 0 :=
  eq_zero_of_mem_image' hΨ hs G (c₀ := 0) (by rw [X.L_eq_zero _ h0, smul_zero, Int.cast_zero, zero_mul, zero_smul]) hf

end Image

end VertexAlgebraTools
