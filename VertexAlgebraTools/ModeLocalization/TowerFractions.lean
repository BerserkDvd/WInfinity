module

public import VertexAlgebraTools.ModeLocalization.Towers

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Abel

/-!
# Fractions that are not zero in a tower of twists

The *twist* of a module `M` at a mode `e` is the quotient `M[e⁻¹]/M` of its localization by the image of `M`
(`VertexAlgebraTools.ModeLocalization.Definition`). A *tower of twists* repeats this for several modes `e_1, …, e_n`
(`VertexAlgebraTools.ModeLocalization.Towers`). The base ring is a field of characteristic zero.

* `exists_towerDiv`: every vector of a tower is a vector `e^{-k} x`.
* `towerDiv_one_ne_zero`: **the vector `e^{-1} u` is not zero** if there are locally nilpotent modes `D_i` with
  `[D_i, e_j] = δ_ij` and `D_i u = 0`, `u ≠ 0`.
* `twDiv_one_ne_zero`: this statement for one twist. It is a statement on two linear operators `D`, `e` with
  `[D, e] = 1`, where `D` is locally nilpotent.

*Proof.* From `D^{n+1} e = e D^{n+1} + (n+1) D^n` it follows that a vector `e w` that is annihilated by `D` is zero. So
a nonzero vector that is annihilated by `D` is not divisible by `e`, and `e^l u = e^{l+1} m` implies `u = 0`. For a
tower one uses this at every step; the relations of the other operators pass to the next step.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.ModeLocalization

open VertexSuperAlgebra

section Weyl

variable {K M : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M] {e D : Module.End K M}

omit [CharZero K] in
/-- If `[D, e] = 1`, then `[D^{n+1}, e] = (n+1) D^n`. -/
theorem pow_succ_mul_of_comm_one (h : D * e = e * D + 1) (n : ℕ) :
    D ^ (n + 1) * e = e * D ^ (n + 1) + ((n + 1 : ℕ) : K) • D ^ n := by
  induction n with
  | zero => rw [zero_add, pow_one, pow_zero, Nat.cast_one, one_smul, h]
  | succ n ih =>
    calc D ^ (n + 1 + 1) * e = D * (D ^ (n + 1) * e) := by rw [pow_succ' D (n + 1), mul_assoc]
      _ = D * (e * D ^ (n + 1)) + ((n + 1 : ℕ) : K) • (D * D ^ n) := by rw [ih, mul_add, mul_smul_comm]
      _ = (e * D + 1) * D ^ (n + 1) + ((n + 1 : ℕ) : K) • D ^ (n + 1) := by
          rw [← mul_assoc, h, ← pow_succ']
      _ = e * D ^ (n + 1 + 1) + ((n + 1 + 1 : ℕ) : K) • D ^ (n + 1) := by
          rw [add_mul, one_mul, mul_assoc, ← pow_succ', Nat.cast_succ (n + 1), add_smul, one_smul]
          abel

/-- **A vector `e w` that is annihilated by `D` is zero**, if `[D, e] = 1` and `D` is locally nilpotent: from
`D^{n+1}(e w) = e D^{n+1} w + (n+1) D^n w` the powers `D^n w` vanish, from large `n` down to `n = 0`. -/
theorem eq_zero_of_apply_mul_eq_zero (h : D * e = e * D + 1) (hnil : ∀ x, ∃ N : ℕ, (D ^ N) x = 0) {w : M}
    (hw : D (e w) = 0) : w = 0 := by
  obtain ⟨N, hN⟩ := hnil w
  have key : ∀ j, j ≤ N → (D ^ (N - j)) w = 0 := by
    intro j
    induction j with
    | zero => intro _; simpa using hN
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      obtain ⟨n, hn⟩ : ∃ n, N - j = n + 1 := ⟨N - j - 1, by omega⟩
      rw [hn] at h1
      rw [show N - (j + 1) = n by omega]
      have h2 := congrArg (fun f => f w) (pow_succ_mul_of_comm_one h n)
      simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply] at h2
      have h3 : (D ^ (n + 1)) (e w) = 0 := by rw [pow_succ, mul_apply_eq_comp, hw, map_zero]
      rw [h3, h1, map_zero, zero_add] at h2
      exact (smul_eq_zero.mp h2.symm).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  simpa using key N le_rfl

/-- **A vector annihilated by `D` is not divisible by `e` in the localization**: if `[D, e] = 1`, `D` is locally
nilpotent, `D u = 0` and `e^l u = e^{l+1} m`, then `u = 0`. -/
theorem eq_zero_of_pow_apply_eq (h : D * e = e * D + 1) (hnil : ∀ x, ∃ N : ℕ, (D ^ N) x = 0) {u : M}
    (hu : D u = 0) : ∀ (l : ℕ) (m : M), (e ^ l) u = (e ^ (l + 1)) m → u = 0 := by
  intro l
  induction l with
  | zero =>
    intro m hm
    rw [pow_zero, one_apply_eq_self, zero_add, pow_one] at hm
    have h0 : m = 0 := eq_zero_of_apply_mul_eq_zero h hnil (by rw [← hm]; exact hu)
    rw [hm, h0, map_zero]
  | succ l ih =>
    intro m hm
    refine ih m (eq_zero_of_apply_mul_eq_zero h hnil (w := (e ^ l) u - (e ^ (l + 1)) m) ?_ |> sub_eq_zero.mp)
    rw [map_sub, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_succ', ← pow_succ', hm, sub_self, map_zero]

/-- **The class `[u/e]` of a vector annihilated by `D` is not zero**, if `[D, e] = 1`, `D` is locally nilpotent, and
`u ≠ 0`. -/
theorem twDiv_one_ne_zero (h : D * e = e * D + 1) (hnil : ∀ x, ∃ N : ℕ, (D ^ N) x = 0) {u : M} (hu : D u = 0)
    (hu0 : u ≠ 0) : twDiv e u 1 ≠ 0 := by
  intro h0
  obtain ⟨m, hm⟩ := (Submodule.Quotient.mk_eq_zero _).mp h0
  have hm' : locDiv e m 0 = locDiv e u 1 := (locDiv_zero m).trans ((locOf_apply e m).trans hm)
  obtain ⟨l, hl⟩ := locDiv_eq_locDiv_iff.mp hm'
  rw [add_zero] at hl
  exact hu0 (eq_zero_of_pow_apply_eq h hnil hu l m hl.symm)

end Weyl

/-! ### Vectors and operators on towers -/

section Towers

universe w

variable {K : Type*} [Field K] [Algebra ℚ K] {V : Type*} [AddCommGroup V] [Module K V] [VertexSuperAlgebra K V]

/-- The successor of an index of a list is not the first index of the list with one more element. -/
theorem succ_ne_first {α : Type*} {a : α} {l : List α} (j : Fin l.length) :
    (j.succ : Fin (a :: l).length) ≠ ⟨0, Nat.succ_pos _⟩ := fun h => Fin.succ_ne_zero j h

/-- **Every vector of a tower is a vector `e^{-k} x`** for some exponents `k` and some `x`. -/
theorem exists_towerDiv : ∀ (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V)
    (z : (twistTower Ds X).carrier), ∃ (k : Fin Ds.length → ℕ) (x : X.carrier), z = towerDiv Ds X k x
  | [], _, z => ⟨fun j => j.elim0, z, rfl⟩
  | d :: Ds, X, z => by
    obtain ⟨k, y, rfl⟩ := exists_towerDiv Ds (twistStep d X) z
    obtain ⟨x, k₀, rfl⟩ := exists_twDiv (e := X.mod.act d.P d.u) y
    exact ⟨Fin.cons k₀ k, x, rfl⟩

/-- **A relation `[a₍ₙ₎, b₍ₘ₎] = c` with a scalar `c` holds on the first step of a tower.** -/
theorem twistStep_comm_central (d : TwistDatum K V) (X : BundledSignedModule.{w} K V) {n m : ℤ} {a b : V} {c : K}
    (h : X.mod.act n a * X.mod.act m b = X.mod.act m b * X.mod.act n a + c • 1) :
    (twistStep d X).mod.act n a * (twistStep d X).mod.act m b =
      (twistStep d X).mod.act m b * (twistStep d X).mod.act n a + c • 1 := by
  have h1 : actAdNil X.mod d.even d.P d.nil n a * actAdNil X.mod d.even d.P d.nil m b =
      actAdNil X.mod d.even d.P d.nil m b * actAdNil X.mod d.even d.P d.nil n a + c • 1 := Subtype.ext h
  have h2 := congrArg (twAct (X.mod.act d.P d.u)) h1
  rw [twAct_add_smul, twAct_one, twAct_mul, twAct_mul] at h2
  rw [twistStep_act, twistStep_act]
  exact h2

/-- **The vector `e^{-1} u` of a tower is not zero** if there are modes `D_i` with `[D_i, e_j] = δ_ij` on `X`, which
are locally nilpotent on `X` and annihilate `u ≠ 0`. At every step `[u/e] ≠ 0` (`twDiv_one_ne_zero`), and the
relations pass to the next step. -/
theorem towerDiv_one_ne_zero : ∀ (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V)
    (n : Fin Ds.length → ℤ) (a : Fin Ds.length → V) (c : Fin Ds.length → Fin Ds.length → K),
    (∀ i j, X.mod.act (n i) (a i) * towerE Ds X j = towerE Ds X j * X.mod.act (n i) (a i) + c i j • 1) →
    (∀ i, c i i = 1) → (∀ i j, i ≠ j → c i j = 0) →
    (∀ i (x : X.carrier), ∃ N : ℕ, (X.mod.act (n i) (a i) ^ N) x = 0) →
    ∀ (u : X.carrier), (∀ i, X.mod.act (n i) (a i) u = 0) → u ≠ 0 → towerDiv Ds X 1 u ≠ 0
  | [], _, _, _, _, _, _, _, _, _, _, hu0 => hu0
  | d :: Ds, X, n, a, c, hD, hc1, hc0, hnil, u, hu, hu0 => by
    have : CharZero K := algebraRat.charZero K
    have h00 := hD ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩
    rw [hc1, one_smul] at h00
    -- the modes of the other data commute with the operator of the first datum
    have hcomm : ∀ i : Fin Ds.length, Commute (X.mod.act d.P d.u) (X.mod.act (n i.succ) (a i.succ)) := fun i => by
      have h := hD i.succ ⟨0, Nat.succ_pos _⟩
      rw [hc0 i.succ ⟨0, Nat.succ_pos _⟩ (succ_ne_first (a := d) i), zero_smul, add_zero] at h
      exact h.symm
    refine towerDiv_one_ne_zero Ds (twistStep d X) (fun i => n i.succ) (fun i => a i.succ)
      (fun i j => c i.succ j.succ) (fun i j => twistStep_comm_central d X (hD i.succ j.succ)) (fun i => hc1 _)
      (fun i j hij => hc0 _ _ (fun h => hij (Fin.succ_injective _ h))) (fun i y => ?_) _ (fun i => ?_)
      (twDiv_one_ne_zero h00 (hnil _) (hu _) hu0)
    · obtain ⟨x, k₀, rfl⟩ := exists_twDiv (e := X.mod.act d.P d.u) y
      obtain ⟨N, hN⟩ := hnil i.succ x
      refine ⟨N, ?_⟩
      have h1 : ((twistStep d X).mod.act (n i.succ) (a i.succ)) ^ N =
          twistStepAct d X (actAdNil X.mod d.even d.P d.nil (n i.succ) (a i.succ) ^ N) := by
        rw [twistStep_act, map_pow]
      rw [h1]
      refine (twistStepAct_twistStepDiv_of_commute d X _ ?_ k₀ x).trans ?_
      · rw [SubmonoidClass.coe_pow, coe_actAdNil]
        exact (hcomm i).pow_right N
      · rw [SubmonoidClass.coe_pow, coe_actAdNil, hN, map_zero]
    · show (twistStep d X).mod.act (n i.succ) (a i.succ) (twistStepDiv d X 1 u) = 0
      rw [twistStep_act, twistStepAct_twistStepDiv_of_commute d X
        (actAdNil X.mod d.even d.P d.nil (n i.succ) (a i.succ)) (hcomm i), coe_actAdNil, hu, map_zero]

end Towers

end VertexAlgebraTools.ModeLocalization
