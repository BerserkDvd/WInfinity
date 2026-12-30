module

public import VertexAlgebraTools.BRST.MatterEmbedding
public import VertexAlgebraTools.BRST.SubspaceCohomology

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The BRST cohomology with coefficients is the space of invariants

Let `W` be the vertex superalgebra of a BRST complex with the ghosts `b`, `c`, the currents `X₁` of the matter algebra
and the auxiliary currents `X₂` (`BRSTData`), and let `Y` be the inverse of the form `κ₁ - κ₂`. Let `N ⊆ W` be a
subspace that is stable under all modes of the ghosts and of the currents, and let `B ⊆ N` be the subspace of the
vectors that contain no ghosts and no creation modes of `X₂` (`BRSTCoefficients`). The Sugawara operator of `X₂` has to
be a number `h` on `B`. The main example is `N = M ⊗ V_μ ⊗ ghosts` with `B = M ⊗ μ`, where `M` is a module of the matter
algebra and `V_μ` is the Weyl module that is induced from a representation `μ` of `𝔤`. Then the zero modes of `X₂` act
on `μ`.

Let `L₁` be the Sugawara operator of the currents `X₁`. Assume

* that the energy of the ghosts is diagonalizable on `W` with the eigenvalues `0, 1, 2, …` (`hF`),
* that `L₁` is locally finite on `B`, that is, every vector of `B` is killed by a nonzero polynomial in `L₁` (`hfin`),
  and
* that `L₁` has none of the eigenvalues `-h - 1/2, -h - 1, -h - 3/2, …` on `N` (`hneg`).

Then, for every set `J` of basis elements of `𝔤`,

* `toH_bijective`: the cohomology `C.H J 0` in the ghost number zero is the space of the invariants `C.inv`, that is of
  the vectors `v ∈ B` with `(X₁_a + X₂_a)₍ₙ₎v = 0` for `n ≥ 0`. For `B = M ⊗ μ` these are the invariants of `𝔤` in
  `M' ⊗ μ`, where `M' ⊆ M` is the subspace of the vectors that are annihilated by the positive modes of the currents;
* `subsingleton_H_neg`: the cohomology `C.H J n` vanishes in the negative ghost numbers;
* `subsingleton_H`: the cohomology relative to all zero modes vanishes in all ghost numbers except zero.

The case `N = W`, `h = 0`, where all modes `X₂_a₍ₙ₎`, `n ≥ 0`, annihilate `B`, is the theorem on the commutant in
`BRST.Commutant`.

*Proof.* The operator `E = QG + GQ = L₁ + L_osc` is locally finite on `N` and commutes with `Q`. If `x` is a cocycle,
then `x = x₀ + E r(E)x` with a polynomial `r` and a vector `x₀` that is killed by a power of `E`. Because `r(E)x` is a
cocycle, the second term is `Q G r(E)x`. So `x` and `x₀` have the same class (`exists_representative`), and one has to
find the vectors of `N` that are killed by a power of `E`.

1. *Ghost number `-d ≤ 0`* (`kernel_nonpos`). Let `num` be the ghost number. The operator `2(L_osc - h) + num`
   annihilates `B`, and the creation modes `X₂₍₋ₘ₋₁₎`, `b₍₋ₘ₋₁₎`, `c₍₋ₘ₋₁₎` raise its eigenvalue by `2m + 2`, `2m + 1`,
   `2m + 1`. So its eigenvalues on `N` are natural numbers, and the eigenspace of zero is `B`. On the vectors with the
   eigenvalue `k` the operator `2E` is `2L₁ + 2h + k + d`. It is injective if `k + d ≥ 1`. So the vectors in question
   are zero for `d ≥ 1`, and for `d = 0` they belong to `B`.
2. *Ghost number `d > 0`, relative to all zero modes* (`kernel_pos`). For `m ≥ 1` the operator `E + m` is injective on
   `N`, because `L_osc - h` has only eigenvalues `≥ 0`. So the modes `b_a₍ₘ₎` annihilate the vector, and `b_a₍₀₎`
   annihilates it by the definition of the relative complex. By `GhostFields.detect` the vector is zero.
3. *The vectors of `B`.* For `v ∈ B` one has `Qv = 0` if and only if `v` is an invariant (`Q_B`).
4. *Injectivity.* Let `v = Qy` with an invariant `v` and `y ∈ N` of the ghost number `-1`. By 1. and by the splitting of
   `y`, `y = E r(E)y`. So `v = Qy = r(E)Ev`. The positive modes of `X₁` and of `X₂` annihilate `v`, so `Gv = 0`, and
   `Ev = QGv + GQv = 0`.

In 1. nothing is assumed about the zero modes. This is the reason why the result in ghost numbers `≤ 0` does not depend
on `J`.

*Sources.* For two Weyl modules of a simple Lie algebra at generic level see B. Feigin, Russian Math. Surveys 39:2
(1984) 155, I. B. Frenkel, H. Garland and G. J. Zuckerman, Proc. Natl. Acad. Sci. USA 83 (1986) 8442, Theorem 1.12, and
T. Creutzig, B. Feigin and A. R. Linshaw, arXiv:1910.01228, §2; for reductive Lie algebras and `osp(1|2m)` at irrational
level T. Creutzig, A. R. Linshaw, S. Nakatsuka and R. Sato, arXiv:2203.01843, Theorem 3.3.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra LinearOPE
open Module.End (eigenspace mem_eigenspace_iff)

variable {I 𝕜 W : Type*} [Fintype I] [DecidableEq I] [Field 𝕜] [Algebra ℚ 𝕜]
  [AddCommGroup W] [Module 𝕜 W] [VertexSuperAlgebra 𝕜 W] {g : SuperLie I 𝕜} {κ₁ κ₂ : InvariantForm g}

/-- **Coefficients for the BRST complex**: a subspace `N` of the vertex superalgebra of the complex that is stable under
all modes of the currents and of the ghosts, and a subspace `B ⊆ N` that generates `N` by the creation modes of the
auxiliary currents `X₂` and of the ghosts. The vectors of `B` contain no ghosts, the positive modes of `X₂` annihilate
them, and the Sugawara operator of `X₂` is a number `h` on `B`. The zero modes of `X₂` may act on `B`. The main example
is `N = M ⊗ V_μ ⊗ ghosts` with `B = M ⊗ μ`, for a module `M` of the matter algebra and a Weyl module `V_μ`. -/
structure BRSTCoefficients (S : BRSTData κ₁ κ₂ W) (Y : InverseForm (κ₁.sub κ₂)) where
  /-- The complex with coefficients. -/
  N : Submodule 𝕜 W
  /-- The vectors without ghosts and without creation modes of the auxiliary currents. -/
  B : Submodule 𝕜 W
  /-- The value of the Sugawara operator of the auxiliary currents on `B`. -/
  h : 𝕜
  /-- The vectors of `B` belong to the complex. -/
  B_le : B ≤ N
  /-- All modes of the matter currents preserve the complex. -/
  X₁_mem : ∀ a, S.X₁.X a ∈ stab N
  /-- All modes of the auxiliary currents preserve the complex. -/
  X₂_mem : ∀ a, S.X₂.X a ∈ stab N
  /-- All modes of the ghosts `b` preserve the complex. -/
  b_mem : ∀ a, S.F.b a ∈ stab N
  /-- All modes of the ghosts `c` preserve the complex. -/
  c_mem : ∀ a, S.F.c a ∈ stab N
  /-- All modes of the matter currents preserve `B`. -/
  X₁_B : ∀ a, S.X₁.X a ∈ stab B
  /-- The nonnegative modes of the ghosts `b` annihilate `B`. -/
  b_B : ∀ a (n : ℕ), ∀ v ∈ B, prod (𝕜 := 𝕜) (n : ℤ) (S.F.b a) v = 0
  /-- The nonnegative modes of the ghosts `c` annihilate `B`. -/
  c_B : ∀ a (n : ℕ), ∀ v ∈ B, prod (𝕜 := 𝕜) (n : ℤ) (S.F.c a) v = 0
  /-- The positive modes of the auxiliary currents annihilate `B`. -/
  X₂_B : ∀ a (n : ℕ), 1 ≤ n → ∀ v ∈ B, prod (𝕜 := 𝕜) (n : ℤ) (S.X₂.X a) v = 0
  /-- The Sugawara operator of the auxiliary currents is the number `h` on `B`. -/
  L₂_B : ∀ v ∈ B, S.X₂.L Y.neg v = h • v
  /-- `N` is generated from `B` by the creation modes of the auxiliary currents and of the ghosts. -/
  gen : ∀ U : Submodule 𝕜 W, B ≤ U →
    (∀ (a : I) (m : ℕ), ∀ x ∈ U, prod (𝕜 := 𝕜) (-(m : ℤ) - 1) (S.X₂.X a) x ∈ U) →
    (∀ (a : I) (m : ℕ), ∀ x ∈ U, prod (𝕜 := 𝕜) (-(m : ℤ) - 1) (S.F.b a) x ∈ U) →
    (∀ (a : I) (m : ℕ), ∀ x ∈ U, prod (𝕜 := 𝕜) (-(m : ℤ) - 1) (S.F.c a) x ∈ U) → N ≤ U

namespace BRSTCoefficients

variable {S : BRSTData κ₁ κ₂ W} {Y : InverseForm (κ₁.sub κ₂)} (C : BRSTCoefficients S Y)

/-! ### The cohomology and the invariants -/

/-- The cocycles with coefficients: the cocycles of the complex that belong to `N`. -/
abbrev cocycles (J : Set I) (n : ℤ) : Submodule 𝕜 W := S.matter.coeffCocycles C.N J n

/-- The coboundaries with coefficients: the vectors `Qy`, where `y ∈ N` is in the complex relative to `J` and has the
ghost number `n - 1`. -/
abbrev coboundaries (J : Set I) (n : ℤ) : Submodule 𝕜 W := S.matter.coeffCoboundaries C.N J n

/-- **The BRST cohomology with coefficients**, relative to `J`, in the ghost number `n`. -/
abbrev H (J : Set I) (n : ℤ) : Type _ := S.matter.coeffH C.N J n

/-- **The invariants**: the vectors `v ∈ B` with `(X₁_a + X₂_a)₍ₙ₎v = 0` for `n ≥ 0`. For `B = M ⊗ μ` these are the
invariants of `𝔤` in the tensor product of `μ` with the space of the vectors of `M` that are annihilated by the positive
modes of the currents. -/
def inv : Submodule 𝕜 W := C.B ⊓ ⨅ (a : I) (n : ℕ), LinearMap.ker (prod (𝕜 := 𝕜) (n : ℤ) (S.X₁.X a + S.X₂.X a))

/-- The invariants. -/
theorem mem_inv {v : W} : v ∈ C.inv ↔ v ∈ C.B ∧ ∀ (a : I) (n : ℕ),
    prod (𝕜 := 𝕜) (n : ℤ) (S.X₁.X a + S.X₂.X a) v = 0 := by
  simp only [inv, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]

/-! ### The operators preserve the complex with coefficients -/

/-- The modes of the BRST vector preserve `N`. -/
theorem q_mem : S.matter.q ∈ stab C.N :=
  MatterCurrents.q_mem_stab C.b_mem C.c_mem fun a => add_mem (C.X₁_mem a) (C.X₂_mem a)

/-- The BRST operator preserves `N`. -/
theorem Q_mem {x : W} (hx : x ∈ C.N) : S.matter.Q x ∈ C.N := C.q_mem 0 x hx

/-- The operator of the ghost number preserves `N`. -/
theorem num_mem {x : W} (hx : x ∈ C.N) : S.F.num x ∈ C.N := GhostFields.num_mem C.b_mem C.c_mem hx

/-- The vector of the homotopy as a sum of products of ghosts and currents. -/
private theorem gst_eq (S : BRSTData κ₁ κ₂ W) (Y : InverseForm (κ₁.sub κ₂)) : S.gst Y =
    ∑ a, ∑ c, Y.Y a c • prod (𝕜 := 𝕜) (-1) (S.F.b a) (S.X₁.X c - S.X₂.X c) := by
  simp only [BRSTData.gst, BRSTData.P, map_sum, map_smul]

private theorem sub_par (S : BRSTData κ₁ κ₂ W) (c : I) :
    proj (𝕜 := 𝕜) (g.par c) (S.X₁.X c - S.X₂.X c) = S.X₁.X c - S.X₂.X c := by
  rw [map_sub, S.X₁.par, S.X₂.par]

/-- The homotopy preserves `N`. -/
theorem G_mem {x : W} (hx : x ∈ C.N) : S.G Y x ∈ C.N := by
  have h : S.gst Y ∈ stab C.N := by
    rw [gst_eq]
    exact sum_mem fun a _ => sum_mem fun c _ => Submodule.smul_mem _ _
      (prod_mem_stab (S.F.b_par a) (sub_par S c) (C.b_mem a) (sub_mem (C.X₁_mem c) (C.X₂_mem c)) _)
  exact h 1 x hx

/-- The operator `E` preserves `N`. -/
theorem energy_mem {x : W} (hx : x ∈ C.N) : S.energy Y x ∈ C.N := by
  rw [S.energy_eq]
  exact add_mem (C.Q_mem (C.G_mem hx)) (C.G_mem (C.Q_mem hx))

/-- The Sugawara operator of a family of currents preserves every subspace that is stable under the currents. -/
private theorem L_mem {κ κ' : InvariantForm g} (X : AffineCurrents κ W) (Y : InverseForm κ') {N : Submodule 𝕜 W}
    (hX : ∀ a, X.X a ∈ stab N) {x : W} (hx : x ∈ N) : X.L Y x ∈ N := by
  have h : X.Ω Y ∈ stab N := sum_mem fun a _ => sum_mem fun c _ => Submodule.smul_mem _ _
    (prod_mem_stab (X.par a) (X.par c) (hX a) (hX c) _)
  exact h 1 x hx

/-- The operator `L_osc` preserves `N`. -/
private theorem osc_mem {x : W} (hx : x ∈ C.N) : S.oscillatorEnergy Y x ∈ C.N := by
  have h := sub_mem (C.energy_mem hx) (L_mem S.X₁ Y C.X₁_mem hx)
  rwa [S.energy_eq_add, add_sub_cancel_left] at h

/-! ### The vectors of `B` -/

/-- The vectors of `B` have the ghost number zero. -/
theorem num_B {v : W} (hv : v ∈ C.B) : S.F.num v = 0 :=
  S.F.num_eq_zero (fun a n => C.b_B a n v hv) fun a n => C.c_B a n v hv

/-- The operator `L_osc` is the number `h` on `B`. -/
private theorem osc_B {v : W} (hv : v ∈ C.B) : S.oscillatorEnergy Y v = C.h • v := by
  rw [BRSTData.oscillatorEnergy, LinearMap.add_apply, C.L₂_B v hv,
    S.F.L_eq_zero (fun a n => C.b_B a n v hv) (fun a n => C.c_B a n v hv), add_zero]

/-- **The BRST operator annihilates a vector `v` of `B` if and only if `v` is an invariant**, that is, if the modes
`(X₁_a + X₂_a)₍ₙ₎`, `n ≥ 0`, annihilate `v`. -/
theorem Q_B {v : W} (hv : v ∈ C.B) : S.matter.Q v = 0 ↔
    ∀ a (n : ℕ), prod (𝕜 := 𝕜) (n : ℤ) (S.X₁.X a + S.X₂.X a) v = 0 :=
  S.matter.Q_eq_zero_iff (fun a n => C.b_B a n v hv) fun a n => C.c_B a n v hv

/-- The invariants are the vectors of `B` that the BRST operator annihilates. -/
theorem mem_inv_iff {v : W} : v ∈ C.inv ↔ v ∈ C.B ∧ S.matter.Q v = 0 :=
  C.mem_inv.trans (and_congr_right fun h => (C.Q_B h).symm)

/-- The invariants are cocycles relative to every set `J`. -/
theorem inv_le_cocycles (J : Set I) : C.inv ≤ C.cocycles J 0 := fun v hv =>
  ⟨C.B_le hv.1, S.matter.mem_cocycles_of_no_ghosts J (fun a n => C.b_B a n v hv.1) (fun a n => C.c_B a n v hv.1)
    (C.mem_inv.mp hv).2⟩

/-- **The natural map** `v ↦ [v]` from the invariants to the cohomology in the ghost number zero. -/
def toH (J : Set I) : C.inv →ₗ[𝕜] C.H J 0 :=
  (S.matter.coeffClass C.N J 0).comp (Submodule.inclusion (C.inv_le_cocycles J))

/-- The value of the natural map `v ↦ [v]`. -/
theorem toH_apply (J : Set I) (v : C.inv) :
    C.toH J v = S.matter.coeffClass C.N J 0 ⟨v.1, C.inv_le_cocycles J v.2⟩ := rfl

/-- The homotopy annihilates the invariants. -/
private theorem G_inv {v : W} (hv : v ∈ C.inv) : S.G Y v = 0 := by
  obtain ⟨hB, hinv⟩ := C.mem_inv.mp hv
  -- the positive modes of both families of currents annihilate `v`
  have h : ∀ c (j : ℕ), prod (𝕜 := 𝕜) (1 + j : ℤ) (S.X₁.X c - S.X₂.X c) v = 0 := fun c j => by
    have h1 := hinv c (1 + j)
    have h2 := C.X₂_B c (1 + j) (by omega) v hB
    push_cast at h1 h2
    rw [map_add, LinearMap.add_apply, h2, add_zero] at h1
    rw [map_sub, LinearMap.sub_apply, h1, h2, sub_zero]
  simp only [BRSTData.G, gst_eq, prod_sum_left, map_smul, LinearMap.smul_apply]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ => ?_
  rw [borcherds_normal_order (𝕜 := 𝕜) v 1 (S.F.b_par a) (sub_par S c), finiteSum_eq_zero fun j => ?_, smul_zero]
  rw [h, map_zero, C.b_B a j v hB, map_zero, smul_zero, add_zero]

/-! ### The vectors that are killed by a power of `E` -/

/-- The operator `E` is locally finite on `N`, if the Sugawara operator of the matter currents is locally finite on
`B`. -/
private theorem le_locFin_energy (hfin : C.B ≤ locallyFinitePart (S.X₁.L Y)) : C.N ≤ locallyFinitePart (S.energy Y) :=
    by
  refine C.gen _ (fun v hv => ?_) (fun a m => locallyFinitePart_le_comap (S.energy_X Y a _))
    (fun a m => locallyFinitePart_le_comap (S.energy_b Y a _)) fun a m => locallyFinitePart_le_comap (S.energy_c Y a _)
  -- on `B` the operator `E` is `L₁ + h`, and `L₁` preserves `B`
  let LB : Module.End 𝕜 C.B := (S.X₁.L Y).restrict fun x hx => L_mem S.X₁ Y C.X₁_B hx
  obtain ⟨p, hp, h0⟩ := hfin hv
  exact locallyFinitePart_le_comap (E := S.energy Y) (J := LB) (i := C.B.subtype) (k := C.h)
    (fun w => (S.energy_eq_add Y w).trans (congrArg _ (C.osc_B w.2))) (x := ⟨v, hv⟩)
    ⟨p, hp, Subtype.ext ((aeval_intertwine (E := S.X₁.L Y) (J := LB) (i := C.B.subtype) (fun _ => rfl) p
      ⟨v, hv⟩).symm.trans h0)⟩

section Kernel

variable (hneg : ∀ m : ℕ, 1 ≤ m → ∀ x ∈ C.N, (2 : 𝕜) • S.X₁.L Y x + ((m : 𝕜) + 2 * C.h) • x = 0 → x = 0)

include hneg

/-- Step 1: in the ghost number `-d ≤ 0` the vectors of `N` that are killed by a power of `E` belong to `B`, and they
vanish for `d ≥ 1`. -/
private theorem kernel_nonpos (d n : ℕ) {x : W} (hxN : x ∈ C.N) (hx : S.F.num x = -(d : 𝕜) • x)
    (hn : (S.energy Y ^ n) x = 0) : x ∈ C.B ∧ (1 ≤ d → x = 0) := by
  have : CharZero 𝕜 := algebraRat.charZero 𝕜
  -- the operator `D = 2(L_osc - h) + num` and its eigenspaces
  let D : Module.End 𝕜 W := (2 : 𝕜) • S.oscillatorEnergy Y + S.F.num - (2 * C.h) • LinearMap.id
  have hD : ∀ x, D x = (2 : 𝕜) • S.oscillatorEnergy Y x + S.F.num x - (2 * C.h) • x := fun x => rfl
  have hDB : ∀ v ∈ C.B, D v = 0 := fun v hv => by rw [hD, C.osc_B hv, C.num_B hv]; module
  let V : ℕ → Submodule 𝕜 W := fun k => if k = 0 then C.B else eigenspace D (k : 𝕜)
  have hV : ∀ k, ∀ x ∈ V k, D x = (k : 𝕜) • x := fun k x hx => by
    by_cases hk : k = 0
    · subst hk
      rw [Nat.cast_zero, zero_smul]
      exact hDB x hx
    · have h : V k = eigenspace D (k : 𝕜) := ite_eq_right hk
      exact mem_eigenspace_iff.mp (h ▸ hx)
  have htop : C.N ≤ ⨆ k, V k := by
    refine (S.le_sup_iSup_eigenspace C.gen hDB (kX := fun m => 2 * m + 2) (kb := fun m => 2 * m + 1)
      (kc := fun m => 2 * m + 1) (fun a m x => ?_) (fun a m x => ?_) (fun a m x => ?_) (1 ≤ ·) (fun m => by omega)
      fun j k _ _ => by omega).trans (sup_le (le_iSup V 0) (iSup_le fun k => iSup_le fun hk => ?_))
    · rw [hD, hD, S.osc_X, MatterEmbedding.num_X, map_sub, map_add, map_smul, map_smul]; push_cast; module
    · rw [hD, hD, S.osc_b, S.F.num_prod, S.F.num_b, map_sub, map_add, map_smul, map_smul, map_neg, LinearMap.neg_apply]
      push_cast; module
    · rw [hD, hD, S.osc_c, S.F.num_prod, S.F.num_c, map_sub, map_add, map_smul, map_smul]; push_cast; module
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (zero_le_one.trans hk)
      have h : V n = eigenspace D (n : 𝕜) := ite_eq_right (by omega)
      rw [Int.cast_natCast, ← h]
      exact le_iSup V n
  -- the space `P` of the vectors in question is stable under `D`, so it is the sum of its intersections with the `V k`
  have hED : ∀ x, S.energy Y (D x) = D (S.energy Y x) := fun x => by
    rw [hD, hD, map_sub, map_add, map_smul, map_smul, S.energy_osc, S.num_energy]
  let P : Submodule 𝕜 W := C.N ⊓ (eigenspace S.F.num (-(d : 𝕜)) ⊓ LinearMap.ker (S.energy Y ^ n))
  have hP : P ≤ ⨆ k, P ⊓ V k := by
    refine le_iSup_inf_of_le (D := fun _ : Unit => D) (μ := fun (k : ℕ) _ => (k : 𝕜))
      (fun j k h => Nat.cast_injective (congrFun h ())) (fun k x hx _ => hV k x hx) (inf_le_left.trans htop)
      fun _ x hx => ⟨?_, ?_, ?_⟩
    · exact sub_mem (add_mem (C.N.smul_mem _ (C.osc_mem hx.1)) (C.num_mem hx.1)) (C.N.smul_mem _ hx.1)
    · have h := mem_eigenspace_iff.mp hx.2.1
      refine mem_eigenspace_iff.mpr ?_
      rw [hD, map_sub, map_add, map_smul, map_smul, S.num_osc]
      simp only [h, map_smul]
      module
    · have h : ∀ (n : ℕ) (y : W), (S.energy Y ^ n) (D y) = D ((S.energy Y ^ n) y) := fun n => by
        induction n with
        | zero => exact fun _ => rfl
        | succ n ih => exact fun y => by rw [pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, hED, ih]
      refine LinearMap.mem_ker.mpr ?_
      rw [h, LinearMap.mem_ker.mp hx.2.2, map_zero]
  -- the intersections with `V k` are zero for `k + d ≥ 1`, because `2E = 2L₁ + 2h + k + d` is injective on them
  have hzero : ∀ k, 1 ≤ k + d → P ⊓ V k ≤ ⊥ := by
    rintro k hk x ⟨⟨hxN, hx, hn⟩, hxV⟩
    have key : ∀ (n : ℕ) (y : W), y ∈ C.N → S.F.num y = -(d : 𝕜) • y → D y = (k : 𝕜) • y → (S.energy Y ^ n) y = 0 →
        y = 0 := by
      intro n
      induction n with
      | zero => exact fun y _ _ _ h => h
      | succ n ih =>
        intro y hyN h1 h2 h3
        rw [pow_succ, mul_apply_eq_comp] at h3
        have h4 := ih _ (C.energy_mem hyN) (by rw [S.num_energy, h1, map_smul]) (by rw [← hED, h2, map_smul]) h3
        refine hneg (k + d) hk y hyN ?_
        rw [S.energy_eq_add] at h4
        rw [hD, h1] at h2
        push_cast
        linear_combination (norm := module) (2 : 𝕜) • h4 - h2
    exact (Submodule.mem_bot 𝕜).mpr (key n x hxN (mem_eigenspace_iff.mp hx) (hV k x hxV) hn)
  have hxP : x ∈ P := ⟨hxN, mem_eigenspace_iff.mpr hx, hn⟩
  refine ⟨?_, fun hd => (Submodule.mem_bot 𝕜).mp ((hP.trans (iSup_le fun k => hzero k (by omega))) hxP)⟩
  refine (hP.trans (iSup_le fun k => ?_) : P ≤ V 0) hxP
  by_cases hk : k = 0
  · subst hk; exact inf_le_right
  · exact (hzero k (by omega)).trans bot_le

/-- For `m ≥ 1` the operator `E + m` is injective on `N`. -/
private theorem energy_add_injective {m : ℕ} (hm : 1 ≤ m) {x : W} (hx : x ∈ C.N)
    (h : S.energy Y x + (m : 𝕜) • x = 0) : x = 0 := by
  have : CharZero 𝕜 := algebraRat.charZero 𝕜
  -- the eigenvalues of `D = L_osc - h` on `N` are natural numbers
  let D : Module.End 𝕜 W := S.oscillatorEnergy Y - C.h • LinearMap.id
  have hD : ∀ x, D x = S.oscillatorEnergy Y x - C.h • x := fun x => rfl
  have hDB : ∀ v ∈ C.B, D v = 0 := fun v hv => by rw [hD, C.osc_B hv, sub_self]
  have htop : C.N ≤ ⨆ k : ℕ, eigenspace D (k : 𝕜) := by
    refine (S.le_sup_iSup_eigenspace C.gen hDB (kX := fun m => m + 1) (kb := fun m => m + 1) (kc := fun m => m)
      (fun a m x => ?_) (fun a m x => ?_) (fun a m x => ?_) (0 ≤ ·) (fun m => by omega)
      fun j k hj hk => add_nonneg hj hk).trans (sup_le ?_ (iSup_le fun k => iSup_le fun hk => ?_))
    · rw [hD, hD, S.osc_X, map_sub, map_smul]; push_cast; module
    · rw [hD, hD, S.osc_b, map_sub, map_smul]; push_cast; module
    · rw [hD, hD, S.osc_c, map_sub, map_smul]; push_cast; module
    · intro v hv
      exact Submodule.mem_iSup_of_mem 0 (mem_eigenspace_iff.mpr (by rw [Nat.cast_zero, zero_smul]; exact hDB v hv))
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      rw [Int.cast_natCast]
      exact le_iSup (fun n : ℕ => eigenspace D (n : 𝕜)) n
  let P : Submodule 𝕜 W := C.N ⊓ LinearMap.ker (S.energy Y + (m : 𝕜) • LinearMap.id)
  have hP : P ≤ ⨆ k : ℕ, P ⊓ eigenspace D (k : 𝕜) := by
    refine le_iSup_inf_of_le (D := fun _ : Unit => D) (μ := fun (k : ℕ) _ => (k : 𝕜))
      (fun j k h => Nat.cast_injective (congrFun h ())) (fun k x hx _ => mem_eigenspace_iff.mp hx)
      (inf_le_left.trans htop) fun _ x hx => ⟨sub_mem (C.osc_mem hx.1) (C.N.smul_mem _ hx.1), ?_⟩
    have h2 : S.energy Y x + (m : 𝕜) • x = 0 := hx.2
    change S.energy Y (D x) + (m : 𝕜) • D x = 0
    have h3 := congrArg D h2
    rw [map_zero, map_add, map_smul] at h3
    rw [← h3, hD, hD, map_sub, map_smul, S.energy_osc]
  refine (Submodule.mem_bot 𝕜).mp ((hP.trans (iSup_le ?_)) ⟨hx, h⟩)
  rintro k y ⟨⟨hyN, h1⟩, h2⟩
  refine (Submodule.mem_bot 𝕜).mpr (hneg (2 * (k + m)) (by omega) y hyN ?_)
  have h1' : S.energy Y y + (m : 𝕜) • y = 0 := h1
  have h2' := mem_eigenspace_iff.mp h2
  rw [hD, sub_eq_iff_eq_add] at h2'
  rw [S.energy_eq_add, h2'] at h1'
  push_cast
  linear_combination (norm := module) (2 : 𝕜) • h1'

/-- Step 2: in positive ghost numbers the complex relative to all zero modes contains no vectors of `N` that are killed
by a power of `E`. -/
private theorem kernel_pos (hF : S.F.Positive) (d n : ℕ) {x : W} (hxN : x ∈ C.N)
    (hr : x ∈ (S.matter.Rel Set.univ).carrier) (hx : S.F.num x = ((d + 1 : ℕ) : 𝕜) • x)
    (hn : (S.energy Y ^ n) x = 0) : x = 0 := by
  refine S.F.detect hF hx fun a m => ?_
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0; exact (S.matter.mem_Rel.mp hr a trivial).1
  · clear hr hx
    induction n generalizing x with
    | zero => rw [show x = 0 from hn, map_zero]
    | succ n ih =>
      rw [pow_succ, mul_apply_eq_comp] at hn
      refine C.energy_add_injective hneg h0 (C.b_mem a _ _ hxN) ?_
      rw [S.energy_b, ih (C.energy_mem hxN) hn]
      push_cast
      module

end Kernel

/-! ### Representatives -/

variable (hF : S.F.Positive)

include hF in
/-- The operator `E` commutes with the BRST operator. -/
private theorem Q_energy (x : W) : S.matter.Q (S.energy Y x) = S.energy Y (S.matter.Q x) := by
  rw [S.energy_eq, S.energy_eq, map_add, S.matter.Q_sq hF, S.matter.Q_sq hF, map_zero, zero_add, add_zero]

variable (hfin : C.B ≤ locallyFinitePart (S.X₁.L Y))

include hF hfin in
/-- **Every class has a representative that is killed by a power of `E`.** -/
theorem exists_representative {J : Set I} {n : ℤ} {x : W} (hx : x ∈ C.cocycles J n) :
    ∃ x₀ ∈ C.cocycles J n, x - x₀ ∈ C.coboundaries J n ∧ ∃ k : ℕ, (S.energy Y ^ k) x₀ = 0 := by
  -- the operator `E` maps cocycles to cocycles
  have hE : C.cocycles J n ≤ (C.cocycles J n).comap (S.energy Y) := by
    rintro x ⟨hxN, hx⟩
    obtain ⟨h1, h2, h3⟩ := S.matter.mem_cocycles.mp hx
    refine ⟨C.energy_mem hxN, S.matter.mem_cocycles.mpr
      ⟨?_, by rw [S.num_energy, h2, map_smul], by rw [Q_energy hF, h3, map_zero]⟩⟩
    rw [S.energy_eq]
    exact add_mem (S.matter.Q_mem_Rel hF (S.G_mem_Rel Y h1)) (S.G_mem_Rel Y (S.matter.Q_mem_Rel hF h1))
  obtain ⟨p, hp, h⟩ := C.le_locFin_energy hfin hx.1
  obtain ⟨r, k, hk⟩ := exists_split (S.energy Y) hp h
  set z := Polynomial.aeval (S.energy Y) r x with hz
  have hzc : z ∈ C.cocycles J n := Polynomial.aeval_apply_smul_mem_of_le_comap hx r _ hE
  obtain ⟨h1, h2, h3⟩ := S.matter.mem_cocycles.mp hzc.2
  refine ⟨x - S.energy Y z, sub_mem hx (hE hzc), S.matter.mem_coeffCoboundaries.mpr
    ⟨S.G Y z, C.G_mem hzc.1, S.G_mem_Rel Y h1, ?_, ?_⟩, k, hk⟩
  · rw [S.num_G, h2, map_smul]; push_cast; module
  · rw [sub_sub_cancel, S.energy_eq, h3, map_zero, add_zero]

/-! ### The theorems -/

variable (hneg : ∀ m : ℕ, 1 ≤ m → ∀ x ∈ C.N, (2 : 𝕜) • S.X₁.L Y x + ((m : 𝕜) + 2 * C.h) • x = 0 → x = 0)

include hF hfin hneg

/-- In the negative ghost numbers every cocycle with coefficients is a coboundary. -/
theorem cocycles_le_coboundaries_of_neg (J : Set I) {n : ℤ} (hn : n < 0) : C.cocycles J n ≤ C.coboundaries J n := by
  intro x hx
  obtain ⟨x₀, hx₀, hb, k, hk⟩ := C.exists_representative hF hfin hx
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = -((d + 1 : ℕ) : ℤ) := ⟨(-n - 1).toNat, by omega⟩
  have h0 := (C.kernel_nonpos hneg (d + 1) k hx₀.1 (by
    rw [(S.matter.mem_cocycles.mp hx₀.2).2.1, Int.cast_neg, Int.cast_natCast]) hk).2 (by omega)
  rwa [h0, sub_zero] at hb

/-- In all ghost numbers except zero every cocycle with coefficients of the complex relative to all zero modes is a
coboundary. -/
theorem cocycles_le_coboundaries {n : ℤ} (hn : n ≠ 0) : C.cocycles Set.univ n ≤ C.coboundaries Set.univ n := by
  rcases lt_or_gt_of_ne hn with h | h
  · exact C.cocycles_le_coboundaries_of_neg hF hfin hneg Set.univ h
  · intro x hx
    obtain ⟨x₀, hx₀, hb, k, hk⟩ := C.exists_representative hF hfin hx
    obtain ⟨h1, h2, -⟩ := S.matter.mem_cocycles.mp hx₀.2
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = ((d + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by omega⟩
    rwa [C.kernel_pos hneg hF d k hx₀.1 h1 (by rw [h2, Int.cast_natCast]) hk, sub_zero] at hb

/-- An invariant that is a coboundary with coefficients vanishes. -/
theorem eq_zero_of_mem_coboundaries {J : Set I} {v : W} (hv : v ∈ C.inv) (h : v ∈ C.coboundaries J 0) : v = 0 := by
  obtain ⟨y, hyN, -, hn, hy⟩ := S.matter.mem_coeffCoboundaries.mp h
  -- `y = E r(E) y`, because there is nothing killed by a power of `E` in the ghost number `-1`
  obtain ⟨p, hp, h⟩ := C.le_locFin_energy hfin hyN
  obtain ⟨r, k, hk⟩ := exists_split (S.energy Y) hp h
  have hrN : Polynomial.aeval (S.energy Y) r y ∈ C.N :=
    Polynomial.aeval_apply_smul_mem_of_le_comap hyN r _ fun x hx => C.energy_mem hx
  have hnum : S.F.num (y - S.energy Y (Polynomial.aeval (S.energy Y) r y)) =
      -((1 : ℕ) : 𝕜) • (y - S.energy Y (Polynomial.aeval (S.energy Y) r y)) := by
    rw [map_sub, S.num_energy, ← aeval_intertwine (i := S.F.num) (fun v => (S.num_energy Y v).symm), hn]
    simp only [map_smul]
    push_cast
    module
  have hy0 := sub_eq_zero.mp ((C.kernel_nonpos hneg 1 k (sub_mem hyN (C.energy_mem hrN)) hnum hk).2 le_rfl)
  have hE : S.energy Y v = 0 := by
    rw [S.energy_eq, C.G_inv hv, (C.mem_inv_iff.mp hv).2, map_zero, map_zero, add_zero]
  rw [← hy, hy0, Q_energy hF, ← aeval_intertwine (i := S.matter.Q) (fun v => (Q_energy hF v).symm), hy,
    ← aeval_intertwine (i := S.energy Y) (fun _ => rfl), hE, map_zero]

/-- Every cocycle with coefficients of the ghost number zero is the sum of an invariant and of a coboundary. -/
theorem exists_inv_sub_mem_coboundaries {J : Set I} {x : W} (hx : x ∈ C.cocycles J 0) :
    ∃ v ∈ C.inv, x - v ∈ C.coboundaries J 0 := by
  obtain ⟨x₀, hx₀, hb, k, hk⟩ := C.exists_representative hF hfin hx
  obtain ⟨-, h2, h3⟩ := S.matter.mem_cocycles.mp hx₀.2
  exact ⟨x₀, C.mem_inv_iff.mpr ⟨(C.kernel_nonpos hneg 0 k hx₀.1 (by rw [h2]; simp) hk).1, h3⟩, hb⟩

/-- **The cohomology with coefficients vanishes in the negative ghost numbers**, relative to every set of zero modes. -/
theorem subsingleton_H_neg (J : Set I) {n : ℤ} (hn : n < 0) : Subsingleton (C.H J n) :=
  S.matter.subsingleton_coeffH (C.cocycles_le_coboundaries_of_neg hF hfin hneg J hn)

/-- **The cohomology with coefficients relative to all zero modes vanishes in all ghost numbers except zero.** -/
theorem subsingleton_H {n : ℤ} (hn : n ≠ 0) : Subsingleton (C.H Set.univ n) :=
  S.matter.subsingleton_coeffH (C.cocycles_le_coboundaries hF hfin hneg hn)

/-- **The cohomology with coefficients in the ghost number zero is the space of the invariants**: the map `v ↦ [v]` is
bijective, for every set `J`. -/
theorem toH_bijective (J : Set I) : Function.Bijective (C.toH J) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun v hv => Subtype.ext ?_
    exact C.eq_zero_of_mem_coboundaries hF hfin hneg v.2 (S.matter.coeffClass_eq_zero.mp hv)
  · intro c
    obtain ⟨x, rfl⟩ := S.matter.coeffClass_surjective C.N J 0 c
    obtain ⟨v, hv, hb⟩ := C.exists_inv_sub_mem_coboundaries hF hfin hneg x.2
    exact ⟨⟨v, hv⟩, (S.matter.coeffClass_eq_iff.mpr hb).symm⟩

end BRSTCoefficients

end VertexAlgebraTools
