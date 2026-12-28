module

public import W1Infinity.BRST.Representations.GlRep
public import W1Infinity.BRST.IrrationalLevel
public import W1Infinity.BRST.TensorEvaluations

import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Weyl modules of `𝔤𝔩(M|L)` at irrational level

Let `Ψ` be irrational, that is not a rational number in the field `K`.

*Graded actions of the currents.* Let `A` be a vertex superalgebra with a graded action of currents `J` of `𝔤𝔩(M|L)` of
the level `Ψ`. A vector is called *singular* if the modes `J₍ₘ₎`, `m ≥ 1`, of all currents annihilate it. Let
`creationImage X` be the span of the vectors `J₍ₘ₎u` with currents `J`, vectors `u` and `m < 0`.

* `eq_zero_of_singular`: **a singular vector in `creationImage X` vanishes.**
* `eq_zero_of_singular_tensor`: let `A₂` be a second vertex superalgebra with fields `B_x` of the conformal weight one,
  for example currents, and consider the sums `J_x ⊗ 1 + 1 ⊗ B_x` in `A ⊗ A₂`. A vector that is annihilated by their
  modes with `m ≥ 1` vanishes if it belongs to `creationImage X ⊗ A₂`. So these vectors are determined by their images
  in `(A / creationImage X) ⊗ A₂`.
* `exists_singular`: a nonzero subspace that is stable under the modes `J₍ₘ₎`, `m ≥ 1`, contains a singular vector
  different from zero.

*Weyl modules.* Let `ρ` be a representation of `𝔤𝔩(M|L)` with integral weights and with a finite basis (`GlRep`). The
Weyl module `ρ.weylModule Ψ` is induced from `ρ`: the zero modes of the currents act on the letters `m_j` by `ρ`, and
the positive modes annihilate them.

* `GlRep.weyl_singular`: **the singular vectors of the Weyl module are the combinations of the letters.** Here `ρ` does
  not have to be irreducible.
* `GlRep.two_sugawara_weyl`: let the Casimir operator of `ρ` be a number `c`, and let `L` be the Sugawara operator. On
  the Weyl module `2L` is `c/Ψ` plus twice the conformal weight above the letters.
* `GlRep.IsIrreducible.eq_weylModule`: **if `ρ` is irreducible, then the Weyl module is irreducible**: a nonzero
  subspace that is stable under all modes of the currents is the whole Weyl module.

*Proofs.* For the first statement consider the singular vectors in `creationImage X` that belong to one of the finite
dimensional subspaces of the grading. They form a finite dimensional space that is stable under the zero modes. If it is
not zero, then it contains a highest weight vector `x`. On `x` the Casimir operator is an integer `c`, so
`2Lx = (c/Ψ)x`, and `x = 0` by `eq_zero_of_mem_image'`. The second statement follows from the first one by
`eq_zero_of_evalSnd_singular`: the partial evaluations of a tensor in `creationImage X ⊗ A₂` belong to
`creationImage X`.

Every element of the Weyl module is the sum of a combination of letters and of an element of `creationImage X`. If it is
singular, then the second summand is singular, and it vanishes. This gives the singular vectors of the Weyl module. A
nonzero stable subspace of the Weyl module contains a singular vector different from zero, so its intersection with the
space of the letters is a nonzero invariant subspace. If `ρ` is irreducible, then it contains all letters, and these
generate the Weyl module.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open Cohomology (Currents Form Inverse IsShift comm_two prod_sum_left)
open Cohomology.GlSuper (gl glForm glInverse two_mul_ne isShift_glForm Graded Integrable z L_primary exists_highest
  casimir_int)
open scoped TensorProduct

/-! ### Graded actions of the currents -/

section Singular

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {p : I → Parity} {Ψ : K}
  {A : Type*} [AddCommGroup A] [Module K A] [VertexSuperAlgebra K A] {κ : Form (gl K p)} (X : Currents κ A)

/-- **The image of the creation modes**: the span of the vectors `J₍ₘ₎u` with currents `J`, vectors `u` and `m < 0`. -/
abbrev creationImage : Submodule K A :=
  Submodule.span K {v | ∃ a, ∃ m : ℤ, ∃ u, m < 0 ∧ v = prod (𝕜 := K) m (X.X a) u}

variable {X}

/-- The zero modes of the currents map the image of the creation modes to itself. -/
theorem zero_mem_creationImage (a : I × I) {x : A} (hx : x ∈ creationImage X) :
    prod (𝕜 := K) 0 (X.X a) x ∈ creationImage X := by
  refine (Submodule.span_le (p := (creationImage X).comap (prod (𝕜 := K) 0 (X.X a)))).mpr ?_ hx
  rintro _ ⟨b, m, u, hm, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, comm_two (X.par a) (X.par b) (X.high a b), X.zero, Int.cast_zero, zero_smul,
    add_zero, zero_add, prod_sum_left]
  refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, m, _, hm, rfl⟩)) (sum_mem fun l _ => ?_)
  rw [map_smul, LinearMap.smul_apply]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, m, u, hm, rfl⟩)

/-- The zero modes of the currents map singular vectors to singular vectors. -/
theorem zero_singular (a : I × I) {x : A} (hx : ∀ b (n : ℕ), prod (𝕜 := K) ((n : ℤ) + 1) (X.X b) x = 0) (b : I × I)
    (n : ℕ) : prod (𝕜 := K) ((n : ℤ) + 1) (X.X b) (prod (𝕜 := K) 0 (X.X a) x) = 0 := by
  have h1 := comm_two (X.par b) (X.par a) (X.high b a) ((n : ℤ) + 1) 0 x
  rw [hx, map_zero, smul_zero, zero_add, X.zero, X.one, prod_sum_left, map_smul, LinearMap.smul_apply,
    vac_prod_ne _ _ (by omega), smul_zero, smul_zero, add_zero] at h1
  refine h1.trans (Finset.sum_eq_zero fun l _ => ?_)
  rw [map_smul, LinearMap.smul_apply, add_zero, hx, smul_zero]

/-- **Singular vectors are no combinations of images of creation modes.** Consider a graded action of currents of
`𝔤𝔩(M|L)` of an irrational level `Ψ`. If a vector is annihilated by all positive modes of the currents and is a
combination of vectors `J₍ₘ₎u` with currents `J` and `m < 0`, then it is zero. The condition `hs` says that the form of
the currents belongs to the level `Ψ`. -/
theorem eq_zero_of_singular (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ) (hs : IsShift κ (glForm K p (2 * Ψ) 0))
    (G : Graded X) {f : A} (h0 : ∀ a (n : ℕ), prod (𝕜 := K) ((n : ℤ) + 1) (X.X a) f = 0)
    (hf : f ∈ creationImage X) : f = 0 := by
  have : CharZero K := algebraRat.charZero K
  set Y := glInverse K p (two_mul_ne hΨ) with hY
  have h := G.integrable Y
  obtain ⟨w, hw⟩ := (Submodule.mem_iSup_of_directed _ h.mono.directed_le).mp (h.exh ▸ Submodule.mem_top : f ∈ _)
  -- the space `P` of all these vectors in the finite dimensional subspace `F w`
  let P : Submodule K A := (h.F w ⊓ ⨅ (a : I × I) (n : ℕ), LinearMap.ker (prod (𝕜 := K) ((n : ℤ) + 1) (X.X a))) ⊓
    creationImage X
  have hP : ∀ x, x ∈ P ↔ (x ∈ h.F w ∧ ∀ a (n : ℕ), prod (𝕜 := K) ((n : ℤ) + 1) (X.X a) x = 0) ∧
      x ∈ creationImage X := fun x => by simp only [P, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
  have : FiniteDimensional K (h.F w) := h.fin w
  have : FiniteDimensional K P := Submodule.finiteDimensional_of_le (inf_le_left.trans inf_le_left)
  by_contra hne
  -- it contains a highest weight vector, on which the Casimir operator is an integer
  obtain ⟨ht, hinj⟩ : ∃ ht : I → ℤ, Function.Injective ht :=
    ⟨fun i => ((Fintype.equivFin I i : ℕ) : ℤ),
      Nat.cast_injective.comp (Fin.val_injective.comp (Fintype.equivFin I).injective)⟩
  obtain ⟨x, hx, hx0, ⟨l, hl⟩, hhw⟩ := exists_highest X h.wt (P.ne_bot_iff.mpr ⟨f, (hP f).mpr ⟨⟨hw, h0⟩, hf⟩, hne⟩)
    (fun a x hx => (hP _).mpr ⟨⟨h.zero a w x ((hP x).mp hx).1.1, zero_singular a ((hP x).mp hx).1.2⟩,
      zero_mem_creationImage a ((hP x).mp hx).2⟩) ht
  obtain ⟨c, hc⟩ := casimir_int X hinj hl hhw
  obtain ⟨⟨-, hx1⟩, hx2⟩ := (hP x).mp hx
  refine hx0 (eq_zero_of_mem_image' hΨ hs G (c₀ := c) ?_ hx2)
  rw [L_primary X _ hx1]
  refine (congrArg _ (GlRep.sum_strForm (p := p) (2 * Ψ)⁻¹ fun a b => z X a (z X b x))).trans ?_
  rw [hc, mul_inv]
  module

/-- **A nonzero subspace contains a singular vector**: let the action of the currents be integrable, for example graded,
and let `N` be a nonzero subspace that is stable under the modes `J₍ₘ₎`, `m ≥ 1`. Then `N` contains a vector different
from zero that is annihilated by all these modes. -/
theorem exists_singular {L : Module.End K A} (h : Integrable X L) {N : Submodule K A}
    (hN : ∀ a (n : ℕ), ∀ x ∈ N, prod (𝕜 := K) ((n : ℤ) + 1) (X.X a) x ∈ N) (h0 : N ≠ ⊥) :
    ∃ x ∈ N, x ≠ 0 ∧ ∀ a (n : ℕ), prod (𝕜 := K) ((n : ℤ) + 1) (X.X a) x = 0 := by
  classical
  have hex : ∃ w, ∃ x ∈ N, x ≠ 0 ∧ x ∈ h.F w := by
    obtain ⟨x, hx, hx0⟩ := N.ne_bot_iff.mp h0
    obtain ⟨w, hw⟩ := (Submodule.mem_iSup_of_directed _ h.mono.directed_le).mp (h.exh ▸ Submodule.mem_top : x ∈ _)
    exact ⟨w, x, hx, hx0, hw⟩
  -- take a vector in the first possible subspace of the increasing sequence
  obtain ⟨x, hx, hx0, hw⟩ := Nat.find_spec hex
  refine ⟨x, hx, hx0, fun a n => ?_⟩
  rcases hf : Nat.find hex with _ | w
  · rw [hf] at hw; exact h.pos_zero a n x hw
  · rw [hf] at hw
    by_contra hne
    exact Nat.find_min hex (hf ▸ Nat.lt_succ_self w) ⟨_, hN a n x hx, hne, h.pos a n w x hw⟩

end Singular

/-! ### Tensor products -/

section Tensor

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {p : I → Parity} {Ψ : K}
  {G₁ G₂ : Type*} {D₁ : LinearOPE K G₁} {D₂ : LinearOPE K G₂} {κ : Form (gl K p)} {X : Currents κ D₁.Voa}

/-- **Singular vectors of a tensor product.** Let `Voa D₁` be graded with currents `X_x` of `𝔤𝔩(M|L)` of an irrational
level, and let `B_x` be fields of the conformal weight one in a second vertex superalgebra `Voa D₂` with a grading by
conformal weights. (The weights are given in units of `1/2`.) If `t` is annihilated by the positive modes of the sums
`X_x ⊗ 1 + 1 ⊗ B_x`, and if the image of `t` in `(Voa D₁ / creationImage X) ⊗ Voa D₂` is zero, then `t = 0`. -/
theorem eq_zero_of_singular_tensor (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ) (hs : IsShift κ (glForm K p (2 * Ψ) 0))
    (G : Graded X) (w : Weight D₂) (hw : w.scale = 2) {B : I × I → D₂.Voa} {q : I × I → Parity}
    (hBq : ∀ x, proj (𝕜 := K) (q x) (B x) = B x) (hB : ∀ x, B x ∈ w.wtSpace 2) {t : D₁.Voa ⊗[K] D₂.Voa}
    (ht : ∀ x (n : ℕ), prod (𝕜 := K) ((n : ℤ) + 1) (X.X x ⊗ₜ[K] vac (𝕜 := K) + vac (𝕜 := K) ⊗ₜ[K] B x) t = 0)
    (h0 : (creationImage X).mkQ.rTensor D₂.Voa t = 0) : t = 0 := by
  refine eq_zero_of_evalSnd_singular w hw hBq hB ht fun μ hμ => eq_zero_of_singular hΨ hs G hμ ?_
  -- the partial evaluations commute with the map to the quotient
  have h : ∀ t : D₁.Voa ⊗[K] D₂.Voa, (creationImage X).mkQ (evalSnd μ t) =
      evalSnd μ ((creationImage X).mkQ.rTensor D₂.Voa t) := fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul a b => rw [evalSnd_tmul, map_smul, LinearMap.rTensor_tmul, evalSnd_tmul]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [← Submodule.ker_mkQ (creationImage X), LinearMap.mem_ker, h, h0, map_zero]

end Tensor

/-! ### Weyl modules -/

namespace GlRep

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {p : I → Parity} {J : Type*}
  (ρ : GlRep K p J) (Ψ : K)

/-- **The Weyl module** `V^Ψ_ρ` of the affine Lie superalgebra of `𝔤𝔩(M|L)` at the level `Ψ`: the span of the vectors
that are obtained from the letters `m_j` by the creation modes of the currents. It is a subspace of the affine vertex
superalgebra with letters. -/
def weylModule : Submodule K (ρ.Ext (Ψ - sdim K p) 1) := weyl (ρ.letters (Ψ - sdim K p) 1)

/-- **The representation in the Weyl module**: the linear map from `ρ` to the affine vertex superalgebra with letters
that maps the basis vector `m_j` to the letter `m_j`. Its image is the subspace of the lowest conformal weight of the
Weyl module, the top of the module. -/
def top : (J →₀ K) →ₗ[K] ρ.Ext (Ψ - sdim K p) 1 := letterMap (ρ.letters (Ψ - sdim K p) 1)

/-- The map from the representation to the Weyl module is injective. -/
theorem top_injective : Function.Injective (ρ.top Ψ) := letterMap_injective _ (glOPE_isLie p _ _)

omit [Algebra ℚ K] in
/-- The vectors of the representation belong to the Weyl module. -/
theorem top_mem_weylModule (v : J →₀ K) : ρ.top Ψ v ∈ ρ.weylModule Ψ := letterMap_mem_weyl _ v

/-- The positive modes of the currents annihilate the vectors of the representation. -/
theorem currents_pos_top (a : I × I) (n : ℕ) (v : J →₀ K) :
    prod (𝕜 := K) ((n : ℤ) + 1) ((ρ.currents (Ψ - sdim K p) 1).X a) (ρ.top Ψ v) = 0 :=
  ρ.currents_pos_letterMap _ _ a n v

/-- The zero modes of the currents act on the vectors of the representation by the representation. -/
theorem currents_zero_top (a : I × I) (v : J →₀ K) :
    prod (𝕜 := K) 0 ((ρ.currents (Ψ - sdim K p) 1).X a) (ρ.top Ψ v) = ρ.top Ψ (ρ.op a v) :=
  ρ.currents_zero_letterMap _ _ a v

/-- **The Sugawara operator on the representation.** Let `Y` be the inverse of a multiple of the form `str(xy)`, so that
`Y(x, y) = c' str(yx)`, and let the Casimir operator of the representation be the number `c`. Then the Sugawara operator
of the currents is the number `c' c` on the vectors of the representation. -/
theorem sugawara_top {κ : Form (gl K p)} (Y : Inverse κ) {c' c : K} (hY : ∀ a b, Y.Y a b = c' * strForm p b a)
    (hc : ∀ v, ρ.casimir v = c • v) (v : J →₀ K) :
    (ρ.currents (Ψ - sdim K p) 1).L Y (ρ.top Ψ v) = (c' * c) • ρ.top Ψ v := by
  rw [top, sugawara_letterMap ρ _ _ Y hY, hc, map_smul, smul_smul]

/-- The Weyl module contains with a vector its even and its odd part. -/
theorem proj_mem_weylModule (q : Parity) {v : ρ.Ext (Ψ - sdim K p) 1} (hv : v ∈ ρ.weylModule Ψ) :
    proj (𝕜 := K) q v ∈ ρ.weylModule Ψ := proj_mem_weyl _ q hv

/-- The space of the vectors of the representation contains with a vector its even and its odd part. -/
theorem proj_mem_range_top (q : Parity) {v : ρ.Ext (Ψ - sdim K p) 1} (hv : v ∈ LinearMap.range (ρ.top Ψ)) :
    proj (𝕜 := K) q v ∈ LinearMap.range (ρ.top Ψ) := proj_mem_range_letterMap _ q hv

/-- The Weyl module is stable under all modes of the currents. -/
theorem currents_mem_weylModule (a : I × I) (n : ℤ) {v : ρ.Ext (Ψ - sdim K p) 1} (hv : v ∈ ρ.weylModule Ψ) :
    prod (𝕜 := K) n ((ρ.currents (Ψ - sdim K p) 1).X a) v ∈ ρ.weylModule Ψ := by
  rw [currents_prod]; exact op_mem_weyl _ a n hv

variable {ρ Ψ}

/-- **The Weyl module is generated by the representation**: a subspace that contains the vectors of the representation
and is stable under the creation modes of the currents contains the Weyl module. -/
theorem weylModule_le {S : Submodule K (ρ.Ext (Ψ - sdim K p) 1)} (h0 : ∀ v, ρ.top Ψ v ∈ S)
    (hS : ∀ a (m : ℤ), m < 0 → ∀ v ∈ S, prod (𝕜 := K) m ((ρ.currents (Ψ - sdim K p) 1).X a) v ∈ S) :
    ρ.weylModule Ψ ≤ S :=
  weyl_le _ (fun j => by rw [← letterMap_single]; exact h0 _) fun a m v hm hv => by
    rw [← currents_prod]; exact hS a m hm v hv

/-- Every element of the Weyl module is the sum of a vector of the representation and of a combination of vectors in the
image of the creation modes of the currents. -/
theorem weylModule_le_sup :
    ρ.weylModule Ψ ≤ LinearMap.range (ρ.top Ψ) ⊔ creationImage (ρ.currents (Ψ - sdim K p) 1) :=
  weylModule_le (fun v => Submodule.mem_sup_left ⟨v, rfl⟩) fun a m hm v _ =>
    Submodule.mem_sup_right (Submodule.subset_span ⟨a, m, v, hm, rfl⟩)

/-- **The Sugawara operator on a Weyl module.** Let the Casimir operator of the representation be the number `c`. Then
on the Weyl module `2L`, where `L` is the Sugawara operator, is the energy operator plus `c/Ψ - 2`. The energy operator
is twice the conformal weight, and the letters have the energy `2`. So on the letters `2L` is `c/Ψ`. -/
theorem two_sugawara_weyl (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ) {c : K} (hc : ∀ v, ρ.casimir v = c • v)
    {v : ρ.Ext (Ψ - sdim K p) 1} (hv : v ∈ ρ.weylModule Ψ) :
    (2 : K) • (ρ.currents (Ψ - sdim K p) 1).L (glInverse K p (two_mul_ne hΨ)) v =
      (ρ.weight (Ψ - sdim K p) 1).energy v + (c * Ψ⁻¹ - 2) • v := by
  have : CharZero K := algebraRat.charZero K
  set Y := glInverse K p (two_mul_ne hΨ)
  set w := ρ.weight (Ψ - sdim K p) 1
  set X := ρ.currents (Ψ - sdim K p) 1
  -- both sides have the same commutators with the currents, and they agree on the letters
  refine LinearMap.mem_eqLocus.mp (weylModule_le (S := LinearMap.eqLocus ((2 : K) • X.L Y)
    (w.energy + (c * Ψ⁻¹ - 2) • LinearMap.id)) (fun v => ?_) (fun a m _ v hv => ?_) hv)
  · have h1 : X.L Y (ρ.top Ψ v) = ((2 * Ψ)⁻¹ * c) • ρ.top Ψ v := ρ.sugawara_top Ψ Y (fun _ _ => rfl) hc v
    have h2 : w.energy (ρ.top Ψ v) = (2 : K) • ρ.top Ψ v := by
      have h3 : w.energy ∘ₗ ρ.top Ψ = (2 : K) • ρ.top Ψ := Finsupp.lhom_ext fun j r => by
        have h4 := w.energy_gen (.inr j)
        rw [LinearMap.comp_apply, LinearMap.smul_apply, ← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, map_smul,
          map_smul, top, letterMap_single, smul_comm]
        exact congrArg _ (h4.trans (by rw [show ((w.wt (.inr j) : ℕ) : K) = 2 from Nat.cast_ofNat]))
      exact LinearMap.congr_fun h3 v
    change (2 : K) • X.L Y (ρ.top Ψ v) = w.energy (ρ.top Ψ v) + (c * Ψ⁻¹ - 2) • ρ.top Ψ v
    rw [h1, h2, mul_inv]
    module
  · have hv' : (2 : K) • X.L Y v = w.energy v + (c * Ψ⁻¹ - 2) • v := hv
    change (2 : K) • X.L Y (prod (𝕜 := K) m (X.X a) v) =
      w.energy (prod (𝕜 := K) m (X.X a) v) + (c * Ψ⁻¹ - 2) • prod (𝕜 := K) m (X.X a) v
    have h2 := w.energy_op (.inl a) m v
    have h3 : ((w.deg (.inl a) m : ℤ) : K) = -2 * m := by
      change (((2 : ℕ) - (2 : ℕ) * (m + 1) : ℤ) : K) = _
      push_cast; ring
    rw [← ρ.currents_prod, ← ρ.currents_prod, h3] at h2
    rw [X.L_X Y (isShift_glForm K p Ψ) a m v, h2, smul_sub, ← map_smul, hv', map_add, map_smul]
    module

variable [Finite J]

/-- **The singular vectors of a Weyl module at irrational level** are the vectors of the representation from which it is
induced: an element of the Weyl module that is annihilated by all positive modes of the currents is a combination of the
letters. The representation does not have to be irreducible. -/
theorem weyl_singular (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ) {v : ρ.Ext (Ψ - sdim K p) 1} (hv : v ∈ ρ.weylModule Ψ)
    (h0 : ∀ a (n : ℕ), prod (𝕜 := K) ((n : ℤ) + 1) ((ρ.currents (Ψ - sdim K p) 1).X a) v = 0) : ∃ u, ρ.top Ψ u = v := by
  obtain ⟨_, ⟨u, rfl⟩, y, hy, rfl⟩ := Submodule.mem_sup.mp (weylModule_le_sup hv)
  -- the second summand is singular
  have hy0 : y = 0 := eq_zero_of_singular hΨ (isShift_glForm K p Ψ) (ρ.graded _ _) (fun a n => by
    have h := h0 a n
    rwa [map_add, currents_pos_top, zero_add] at h) hy
  exact ⟨u, by rw [hy0, add_zero]⟩

/-- **The Weyl module of an irreducible representation is irreducible** at irrational level: a nonzero subspace of the
Weyl module that is stable under all modes of the currents is the whole Weyl module. -/
theorem IsIrreducible.eq_weylModule (hρ : ρ.IsIrreducible) (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ)
    {N : Submodule K (ρ.Ext (Ψ - sdim K p) 1)} (hN : N ≤ ρ.weylModule Ψ) (h0 : N ≠ ⊥)
    (hs : ∀ a (n : ℤ), ∀ v ∈ N, prod (𝕜 := K) n ((ρ.currents (Ψ - sdim K p) 1).X a) v ∈ N) : N = ρ.weylModule Ψ := by
  refine le_antisymm hN (weylModule_le (fun v => ?_) fun a m _ v hv => hs a m v hv)
  -- a singular vector in `N`
  obtain ⟨_, hx, hx0, hsing⟩ := exists_singular ((ρ.graded (Ψ - sdim K p) 1).integrable (glInverse K p (two_mul_ne hΨ)))
    (fun a n x hx => hs a _ x hx) h0
  obtain ⟨u, rfl⟩ := weyl_singular hΨ (hN hx) hsing
  -- the vectors of the representation that belong to `N` form an invariant subspace
  rcases hρ.2 (N.comap (ρ.top Ψ)) (fun a v hv => by
    rw [Submodule.mem_comap, ← currents_zero_top]; exact hs a 0 _ hv) with h | h
  · have h1 : u ∈ N.comap (ρ.top Ψ) := hx
    rw [h, Submodule.mem_bot] at h1
    exact absurd (by rw [h1, map_zero]) hx0
  · exact (h ▸ Submodule.mem_top : v ∈ N.comap (ρ.top Ψ))

end GlRep

end W1Infinity.BRST
