module

public import VertexAlgebraTools.BRST.Energy

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# The matter algebra in the BRST complex

Let `A` be a vertex superalgebra with currents `X` of the form `κ₁`, and let `W` be the vertex superalgebra of the
BRST complex, `W = A ⊗ U ⊗ ghosts`. The comparison of the cohomology with the commutant uses only the following
properties of `W` (`MatterEmbedding`): there is an injective homomorphism `i : A → W` whose image contains no ghosts and
no auxiliary currents, and `W` is generated from the image by the creation modes `X₂_a₍₋ₘ₋₁₎`, `b_a₍₋ₘ₋₁₎`, `c^a₍₋ₘ₋₁₎`,
`m ≥ 0`.

* `MatterCurrents.mem_cocycles_of_no_ghosts`: a vector is a cocycle of the ghost number zero if the nonnegative modes of
  the ghosts and of the matter currents annihilate it.
* `BRSTData.le_sup_iSup_eigenspace`, `iSup_eigenspace`: let the creation modes change the eigenvalues of an operator `D`
  by fixed numbers, and let `N` be the subspace that they generate from a space `B` of vectors with the eigenvalue zero.
  Then `N` is contained in the sum of `B` and of eigenspaces of `D`, whose eigenvalues are sums of these numbers.
* `positive`: the energy of the ghosts is diagonalizable on `W` with the eigenvalues `0, 1, 2, …`. So the BRST operator
  is nilpotent.
* `Rel_graded`: the relative complex is the sum of its subspaces of the ghost numbers `n ∈ ℤ`.
* `Q_i`: `Q(i v) = 0` if and only if `v` is in the commutant of the currents.
* `toCohomology`: `v ↦ [i v]` is a homomorphism of vertex superalgebras from the commutant of the currents to the
  cohomology in the ghost number zero.
* `class_conformalVector`: let `ω` be a conformal vector of `A` for which the currents are primary of the weight one.
  Then the total conformal vector `i ω + Ω₂ + Ω_gh` of the complex and the conformal vector `ω - Ω_X` of the commutant
  have the same class, where `Ω_X`, `Ω₂`, `Ω_gh` are the Sugawara vectors of the two families of currents and the
  conformal vector of the ghosts. The reason is that `Ω₁ + Ω₂ + Ω_gh = Qg` (`BRSTData.Q_gst`).

The last statement uses the inverse of the form `κ₁ - κ₂`. The other ones hold for every level.

*Sources.* For the statement on the conformal vectors see S. Hwang and H. Rhedin, arXiv:hep-th/9305174, (2.14), and
J. M. Figueroa-O'Farrill and S. Stanciu, arXiv:hep-th/9506151, §5.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra LinearOPE
open Module.End (eigenspace mem_eigenspace_iff)

variable {I 𝕜 A W : Type*} [Fintype I] [DecidableEq I] [Field 𝕜] [Algebra ℚ 𝕜] [AddCommGroup A] [Module 𝕜 A]
  [VertexSuperAlgebra 𝕜 A] [AddCommGroup W] [Module 𝕜 W] [VertexSuperAlgebra 𝕜 W] {g : SuperLie I 𝕜}
    {κ₁ κ₂ : InvariantForm g}

/-! ### Vectors without ghosts -/

/-- **Cocycles without ghosts.** If the nonnegative modes of the ghosts and of the matter currents annihilate `x`, then
`x` is a cocycle of the ghost number zero of the complex relative to every set `J`. -/
theorem MatterCurrents.mem_cocycles_of_no_ghosts {F : GhostFields g W} (M : MatterCurrents F) (J : Set I) {x : W}
    (hb : ∀ (a : I) (n : ℕ), prod (𝕜 := 𝕜) (n : ℤ) (F.b a) x = 0)
    (hc : ∀ (a : I) (n : ℕ), prod (𝕜 := 𝕜) (n : ℤ) (F.c a) x = 0)
    (hK : ∀ (a : I) (n : ℕ), prod (𝕜 := 𝕜) (n : ℤ) (M.K a) x = 0) : x ∈ M.cocycles J 0 := by
  have hQ := (M.Q_eq_zero_iff hb hc).mpr hK
  refine M.mem_cocycles.mpr ⟨M.mem_Rel.mpr fun a _ => ⟨hb a 0, ?_⟩, ?_, hQ⟩
  · -- by the Cartan relation
    have h := M.cartan a 0 x
    have hb0 := hb a 0
    rw [Nat.cast_zero] at hb0
    rw [hQ, hb0, map_zero, map_zero, smul_zero, neg_zero, zero_add] at h
    have h2 := congrArg (fun y => g.s a • y) h
    simpa only [smul_smul, g.s_mul_s, one_smul, smul_zero] using h2.symm
  · rw [F.num_eq_zero hb hc, Int.cast_zero, zero_smul]

/-! ### Operators that count creation modes -/

/-- **Operators that count creation modes.** Let the subspace `N` of the complex be generated from the subspace `B` by
the creation modes `X₂_a₍₋ₘ₋₁₎`, `b_a₍₋ₘ₋₁₎`, `c^a₍₋ₘ₋₁₎`, `m ≥ 0`, that is, every subspace that contains `B` and is
stable under these operators contains `N`. Let the operator `D` annihilate `B`, and let the creation modes change `D` by
numbers with the property `P`, which is stable under addition. Then `N` is contained in the sum of `B` and of the
eigenspaces of `D` whose eigenvalues have the property `P`. -/
theorem BRSTData.le_sup_iSup_eigenspace (S : BRSTData κ₁ κ₂ W) {B N : Submodule 𝕜 W}
    (gen : ∀ U : Submodule 𝕜 W, B ≤ U →
      (∀ (a : I) (m : ℕ), ∀ x ∈ U, prod (𝕜 := 𝕜) (-(m : ℤ) - 1) (S.X₂.X a) x ∈ U) →
      (∀ (a : I) (m : ℕ), ∀ x ∈ U, prod (𝕜 := 𝕜) (-(m : ℤ) - 1) (S.F.b a) x ∈ U) →
      (∀ (a : I) (m : ℕ), ∀ x ∈ U, prod (𝕜 := 𝕜) (-(m : ℤ) - 1) (S.F.c a) x ∈ U) → N ≤ U)
    {D : Module.End 𝕜 W} (hB : ∀ v ∈ B, D v = 0) {kX kb kc : ℕ → ℤ}
    (hX : ∀ a (m : ℕ) x, D (prod (𝕜 := 𝕜) (-(m : ℤ) - 1) (S.X₂.X a) x) =
      prod (𝕜 := 𝕜) (-(m : ℤ) - 1) (S.X₂.X a) (D x) + (kX m : 𝕜) • prod (𝕜 := 𝕜) (-(m : ℤ) - 1) (S.X₂.X a) x)
    (hb : ∀ a (m : ℕ) x, D (prod (𝕜 := 𝕜) (-(m : ℤ) - 1) (S.F.b a) x) =
      prod (𝕜 := 𝕜) (-(m : ℤ) - 1) (S.F.b a) (D x) + (kb m : 𝕜) • prod (𝕜 := 𝕜) (-(m : ℤ) - 1) (S.F.b a) x)
    (hc : ∀ a (m : ℕ) x, D (prod (𝕜 := 𝕜) (-(m : ℤ) - 1) (S.F.c a) x) =
      prod (𝕜 := 𝕜) (-(m : ℤ) - 1) (S.F.c a) (D x) + (kc m : 𝕜) • prod (𝕜 := 𝕜) (-(m : ℤ) - 1) (S.F.c a) x)
    (P : ℤ → Prop) (hP : ∀ m, P (kX m) ∧ P (kb m) ∧ P (kc m)) (hadd : ∀ j k, P j → P k → P (j + k)) :
    N ≤ B ⊔ ⨆ (k : ℤ) (_ : P k), eigenspace D (k : 𝕜) := by
  set U := B ⊔ ⨆ (k : ℤ) (_ : P k), eigenspace D (k : 𝕜) with hU
  have step : ∀ {M : Module.End 𝕜 W} {k : ℤ}, P k → (∀ x, D (M x) = M (D x) + (k : 𝕜) • M x) → U ≤ U.comap M := by
    intro M k hk h
    refine sup_le (fun v hv => ?_) (iSup_le fun j => iSup_le fun hj x hx => ?_)
    · refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem k (Submodule.mem_iSup_of_mem hk ?_))
      rw [mem_eigenspace_iff, h, hB v hv, map_zero, zero_add]
    · refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem (j + k) (Submodule.mem_iSup_of_mem (hadd j k hj hk) ?_))
      rw [mem_eigenspace_iff] at hx ⊢
      rw [h, hx, map_smul, Int.cast_add, add_smul]
  exact gen _ le_sup_left (fun a m => step (hP m).1 (hX a m)) (fun a m => step (hP m).2.1 (hb a m))
    fun a m => step (hP m).2.2 (hc a m)

/-! ### The embedding -/

/-- **The matter algebra in the complex.** An injective homomorphism `i` from the vertex superalgebra `A` with the
currents `X` to the vertex superalgebra `W` of the BRST complex. The vectors `i v` are annihilated by the nonnegative
modes of the ghosts and of the auxiliary currents, and `W` is generated from them by the creation modes. In the
complex `A ⊗ U ⊗ ghosts` the vector `i v` is `v ⊗ 1 ⊗ 1`. -/
structure MatterEmbedding (S : BRSTData κ₁ κ₂ W) (X : AffineCurrents κ₁ A) where
  /-- The homomorphism. -/
  i : VertexAlgHom 𝕜 A W
  /-- It is injective. -/
  inj : Function.Injective i
  /-- It maps the currents of `A` to the first family of currents in the complex. -/
  X_eq : ∀ a, S.X₁.X a = i (X.X a)
  /-- The nonnegative modes of the auxiliary currents annihilate the image. -/
  x_i : ∀ (v : A) (a : I) (n : ℕ), prod (𝕜 := 𝕜) (n : ℤ) (S.X₂.X a) (i v) = 0
  /-- The nonnegative modes of the ghosts `b` annihilate the image. -/
  b_i : ∀ (v : A) (a : I) (n : ℕ), prod (𝕜 := 𝕜) (n : ℤ) (S.F.b a) (i v) = 0
  /-- The nonnegative modes of the ghosts `c` annihilate the image. -/
  c_i : ∀ (v : A) (a : I) (n : ℕ), prod (𝕜 := 𝕜) (n : ℤ) (S.F.c a) (i v) = 0
  /-- The complex is generated from the image by the creation modes of the auxiliary currents and of the ghosts. -/
  gen : ∀ U : Submodule 𝕜 W, (∀ v, i v ∈ U) →
    (∀ (a : I) (m : ℕ), ∀ x ∈ U, prod (𝕜 := 𝕜) (-(m : ℤ) - 1) (S.X₂.X a) x ∈ U) →
    (∀ (a : I) (m : ℕ), ∀ x ∈ U, prod (𝕜 := 𝕜) (-(m : ℤ) - 1) (S.F.b a) x ∈ U) →
    (∀ (a : I) (m : ℕ), ∀ x ∈ U, prod (𝕜 := 𝕜) (-(m : ℤ) - 1) (S.F.c a) x ∈ U) → U = ⊤

namespace MatterEmbedding

variable {S : BRSTData κ₁ κ₂ W} {X : AffineCurrents κ₁ A} (R : MatterEmbedding S X)

/-! ### Eigenspaces and ghost numbers -/

include R in
/-- Let `D` annihilate the vectors `i v`, and let the creation modes change `D` by numbers with the property `P`,
which is stable under addition. Then `W` is the sum of the image of `i` and of the eigenspaces of `D` whose
eigenvalues have the property `P`. -/
theorem iSup_eigenspace {D : Module.End 𝕜 W} (hi : ∀ v, D (R.i v) = 0) {kX kb kc : ℕ → ℤ}
    (hX : ∀ a (m : ℕ) x, D (prod (𝕜 := 𝕜) (-(m : ℤ) - 1) (S.X₂.X a) x) =
      prod (𝕜 := 𝕜) (-(m : ℤ) - 1) (S.X₂.X a) (D x) + (kX m : 𝕜) • prod (𝕜 := 𝕜) (-(m : ℤ) - 1) (S.X₂.X a) x)
    (hb : ∀ a (m : ℕ) x, D (prod (𝕜 := 𝕜) (-(m : ℤ) - 1) (S.F.b a) x) =
      prod (𝕜 := 𝕜) (-(m : ℤ) - 1) (S.F.b a) (D x) + (kb m : 𝕜) • prod (𝕜 := 𝕜) (-(m : ℤ) - 1) (S.F.b a) x)
    (hc : ∀ a (m : ℕ) x, D (prod (𝕜 := 𝕜) (-(m : ℤ) - 1) (S.F.c a) x) =
      prod (𝕜 := 𝕜) (-(m : ℤ) - 1) (S.F.c a) (D x) + (kc m : 𝕜) • prod (𝕜 := 𝕜) (-(m : ℤ) - 1) (S.F.c a) x)
    (P : ℤ → Prop) (hP : ∀ m, P (kX m) ∧ P (kb m) ∧ P (kc m)) (hadd : ∀ j k, P j → P k → P (j + k)) :
    LinearMap.range R.i.toLinearMap ⊔ ⨆ (k : ℤ) (_ : P k), eigenspace D (k : 𝕜) = ⊤ :=
  eq_top_iff.mpr (S.le_sup_iSup_eigenspace (B := LinearMap.range R.i.toLinearMap)
    (fun U hU h₁ h₂ h₃ => (R.gen U (fun v => hU ⟨v, rfl⟩) h₁ h₂ h₃).ge) (by rintro _ ⟨v, rfl⟩; exact hi v)
    hX hb hc P hP hadd)

include R in
/-- If `D` annihilates the vectors `i v` and the creation modes change `D` by natural numbers, then `W` is the sum of
the eigenspaces of `D` with the eigenvalues `0, 1, 2, …`. -/
theorem iSup_eigenspace_nat {D : Module.End 𝕜 W} (hi : ∀ v, D (R.i v) = 0) {kX kb kc : ℕ → ℤ}
    (hX : ∀ a (m : ℕ) x, D (prod (𝕜 := 𝕜) (-(m : ℤ) - 1) (S.X₂.X a) x) =
      prod (𝕜 := 𝕜) (-(m : ℤ) - 1) (S.X₂.X a) (D x) + (kX m : 𝕜) • prod (𝕜 := 𝕜) (-(m : ℤ) - 1) (S.X₂.X a) x)
    (hb : ∀ a (m : ℕ) x, D (prod (𝕜 := 𝕜) (-(m : ℤ) - 1) (S.F.b a) x) =
      prod (𝕜 := 𝕜) (-(m : ℤ) - 1) (S.F.b a) (D x) + (kb m : 𝕜) • prod (𝕜 := 𝕜) (-(m : ℤ) - 1) (S.F.b a) x)
    (hc : ∀ a (m : ℕ) x, D (prod (𝕜 := 𝕜) (-(m : ℤ) - 1) (S.F.c a) x) =
      prod (𝕜 := 𝕜) (-(m : ℤ) - 1) (S.F.c a) (D x) + (kc m : 𝕜) • prod (𝕜 := 𝕜) (-(m : ℤ) - 1) (S.F.c a) x)
    (hP : ∀ m, 0 ≤ kX m ∧ 0 ≤ kb m ∧ 0 ≤ kc m) : ⨆ k : ℕ, eigenspace D (k : 𝕜) = ⊤ := by
  refine eq_top_iff.mpr ((R.iSup_eigenspace hi hX hb hc (0 ≤ ·) hP fun _ _ => add_nonneg).ge.trans
    (sup_le ?_ (iSup_le fun k => iSup_le fun hk => ?_)))
  · rintro _ ⟨v, rfl⟩
    exact Submodule.mem_iSup_of_mem 0 (mem_eigenspace_iff.mpr (by rw [Nat.cast_zero, zero_smul]; exact hi v))
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [Int.cast_natCast]
    exact le_iSup (fun n : ℕ => eigenspace D (n : 𝕜)) n

include R in
/-- The energy of the ghosts is diagonalizable on the complex with the eigenvalues `0, 1, 2, …`. -/
theorem positive : S.F.Positive := by
  refine R.iSup_eigenspace_nat (D := S.F.L) (fun v => S.F.L_eq_zero (R.b_i v) (R.c_i v)) (kX := fun _ => 0)
    (kb := fun m => m + 1) (kc := fun m => m) (fun a m x => ?_) (fun a m x => ?_) (fun a m x => ?_) fun m => by omega
  · rw [S.F.L_commute (S.X₂.par a) (fun e => super_prod_nonneg_symm (S.F.b_par e) (S.X₂.par a) (S.b₂ e a))
      (fun e => super_prod_nonneg_symm (S.F.c_par e) (S.X₂.par a) (S.c₂ e a)), Int.cast_zero, zero_smul, add_zero]
  · rw [S.F.L_b]; push_cast; module
  · rw [S.F.L_c]; push_cast; module

/-- The vectors `i v` have the ghost number zero. -/
theorem num_i (v : A) : S.F.num (R.i v) = 0 := S.F.num_eq_zero (R.b_i v) (R.c_i v)

/-- The auxiliary currents have the ghost number zero. -/
theorem num_X (S : BRSTData κ₁ κ₂ W) (a : I) (m : ℤ) (x : W) :
    S.F.num (prod (𝕜 := 𝕜) m (S.X₂.X a) x) = prod (𝕜 := 𝕜) m (S.X₂.X a) (S.F.num x) := by
  rw [S.F.num_prod, S.F.num_eq_zero (fun e => S.b₂ e a) (fun e => S.c₂ e a), map_zero, LinearMap.zero_apply, zero_add]

include R in
/-- **The complex relative to `J` is the sum of its subspaces of the ghost numbers `n ∈ ℤ`.** -/
theorem Rel_graded (J : Set I) :
    ⨆ n : ℤ, (S.matter.Rel J).carrier ⊓ eigenspace S.F.num (n : 𝕜) = (S.matter.Rel J).carrier := by
  have : CharZero 𝕜 := algebraRat.charZero 𝕜
  have htop : ⨆ n : ℤ, eigenspace S.F.num (n : 𝕜) = ⊤ := by
    refine eq_top_iff.mpr ((R.iSup_eigenspace (D := S.F.num) R.num_i (kX := fun _ => 0) (kb := fun _ => -1)
      (kc := fun _ => 1) (fun a m x => ?_) (fun a m x => ?_) (fun a m x => ?_) (fun _ => True)
      (fun _ => ⟨trivial, trivial, trivial⟩) fun _ _ _ _ => trivial).ge.trans (sup_le ?_ (iSup_le fun k =>
        iSup_le fun _ => le_iSup (fun n : ℤ => eigenspace S.F.num (n : 𝕜)) k)))
    · rw [num_X, Int.cast_zero, zero_smul, add_zero]
    · rw [S.F.num_prod, S.F.num_b, map_neg, LinearMap.neg_apply]; push_cast; module
    · rw [S.F.num_prod, S.F.num_c]; push_cast; module
    · rintro _ ⟨v, rfl⟩
      exact Submodule.mem_iSup_of_mem 0 (mem_eigenspace_iff.mpr (by rw [Int.cast_zero, zero_smul]; exact R.num_i v))
  refine le_antisymm (iSup_le fun n => inf_le_left) (le_iSup_inf (D := fun _ : Unit => S.F.num)
    (μ := fun (n : ℤ) _ => (n : 𝕜)) (S := fun n => eigenspace S.F.num (n : 𝕜))
    (fun j k h => Int.cast_injective (congrFun h ())) (fun n x hx _ => mem_eigenspace_iff.mp hx) htop fun _ x hx => ?_)
  -- the ghost number acts on the relative complex
  rw [MatterCurrents.mem_Rel] at hx ⊢
  refine fun a ha => ⟨?_, ?_⟩
  · have h := S.F.num_prod 0 (S.F.b a) x
    rw [(hx a ha).1, map_zero, S.F.num_b, map_neg, LinearMap.neg_apply, (hx a ha).1, neg_zero, zero_add] at h
    exact h.symm
  · have h := S.F.num_prod 0 (S.matter.tot a) x
    rw [(hx a ha).2, map_zero, S.matter.num_tot, map_zero, LinearMap.zero_apply, zero_add] at h
    exact h.symm

/-! ### The map from the commutant to the cohomology -/

/-- The BRST operator annihilates `i v` if and only if `v` is in the commutant of the currents. -/
theorem Q_i {v : A} : S.matter.Q (R.i v) = 0 ↔ v ∈ (commutant 𝕜 X.par).carrier := by
  rw [S.matter.Q_eq_zero_iff (R.b_i v) (R.c_i v), mem_commutant]
  refine forall_congr' fun a => forall_congr' fun n => ?_
  change prod (𝕜 := 𝕜) (n : ℤ) (S.X₁.X a + S.X₂.X a) (R.i v) = 0 ↔ _
  rw [map_add, LinearMap.add_apply, R.x_i, add_zero, R.X_eq, ← R.i.map_prod]
  exact map_eq_zero_iff R.i R.inj

/-- For `v` in the commutant the vector `i v` is a cocycle of the complex relative to every set `J`. -/
theorem i_mem_cocycles (J : Set I) {v : A} (hv : v ∈ (commutant 𝕜 X.par).carrier) :
    R.i v ∈ S.matter.cocycles J 0 :=
  S.matter.mem_cocycles_of_no_ghosts J (R.b_i v) (R.c_i v)
    ((S.matter.Q_eq_zero_iff (R.b_i v) (R.c_i v)).mp (R.Q_i.mpr hv))

/-- **The homomorphism `v ↦ [i v]`** from the commutant of the currents in `A` to the cohomology relative to `J` in the
ghost number zero. -/
def toCohomology (J : Set I) : VertexAlgHom 𝕜 (commutant 𝕜 X.par).carrier (S.matter.H J 0) :=
  (S.matter.cohomologyClass J).comp (subalgebraHom R.i fun _ => R.i_mem_cocycles J)

/-- The value of the homomorphism `v ↦ [i v]`. -/
theorem toCohomology_apply (J : Set I) (v : (commutant 𝕜 X.par).carrier) :
    R.toCohomology J v = S.matter.cohomologyClass J ⟨R.i v.1, R.i_mem_cocycles J v.2⟩ := rfl

/-! ### The conformal vector -/

/-- **The total conformal vector represents the conformal vector of the commutant.** Let `ω` be a vector of `A` for
which the currents are primary fields of the weight one. Then `ω - Ω_X`, where `Ω_X` is the Sugawara vector of the
currents, is in the commutant, the vector `i ω + Ω₂ + Ω_gh` is a cocycle, and its class is the image of `ω - Ω_X`. -/
theorem class_conformalVector (Y : InverseForm (κ₁.sub κ₂)) (J : Set I) {ω : A} (h0 : ∀ a, prod (𝕜 := 𝕜) 0 (X.X a) ω =
    0)
    (h1 : ∀ a, prod (𝕜 := 𝕜) 1 (X.X a) ω = X.X a)
    (h2 : ∀ (a : I) (n : ℕ), 2 ≤ n → prod (𝕜 := 𝕜) (n : ℤ) (X.X a) ω = 0) :
    ∃ (hω : ω - X.Ω Y ∈ (commutant 𝕜 X.par).carrier) (hz : R.i ω + S.X₂.Ω Y.neg + S.F.Ω ∈ S.matter.cocycles J 0),
      S.matter.cohomologyClass J ⟨_, hz⟩ = R.toCohomology J ⟨_, hω⟩ := by
  have hω : ω - X.Ω Y ∈ (commutant 𝕜 X.par).carrier := by
    refine mem_commutant.mpr fun a n => ?_
    rw [map_sub]
    rcases n with _ | _ | n
    · rw [Nat.cast_zero, h0, X.X_Ω_zero, sub_zero]
    · rw [zero_add, Nat.cast_one, h1, X.X_Ω_one Y (isSugawaraForm_sub S.level), sub_self]
    · rw [h2 a _ (by omega), X.X_Ω_high Y a _ (by omega), sub_zero]
  -- the difference of the two vectors is `Qg`
  have h : R.i ω + S.X₂.Ω Y.neg + S.F.Ω = R.i (ω - X.Ω Y) + S.matter.Q (S.gst Y) := by
    have hΩ : R.i (X.Ω Y) = S.X₁.Ω Y := by
      simp only [AffineCurrents.Ω, R.X_eq, map_sum, map_smul, VertexAlgHom.map_prod]
    rw [S.Q_gst, map_sub, hΩ]; abel
  have hb : S.matter.Q (S.gst Y) ∈ S.matter.coboundaries J 0 :=
    S.matter.mem_coboundaries.mpr ⟨_, S.gst_mem_Rel Y J, by rw [S.num_gst]; simp, rfl⟩
  have hz : R.i ω + S.X₂.Ω Y.neg + S.F.Ω ∈ S.matter.cocycles J 0 := by
    rw [h]; exact add_mem (R.i_mem_cocycles J hω) (S.matter.coboundaries_le_cocycles R.positive 0 hb)
  refine ⟨hω, hz, ?_⟩
  rw [R.toCohomology_apply, ← sub_eq_zero, ← map_sub, S.matter.cohomologyClass_eq_zero]
  change R.i ω + S.X₂.Ω Y.neg + S.F.Ω - R.i (ω - X.Ω Y) ∈ _
  rwa [h, add_sub_cancel_left]

end MatterEmbedding

end VertexAlgebraTools
