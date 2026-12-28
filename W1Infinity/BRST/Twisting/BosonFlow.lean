module

public import W1Infinity.BRST.Twisting.Towers
public import W1Infinity.BRST.SpectralFlow.Modules.PairFlow

import W1Infinity.BRST.Invariants.PairDegrees

/-!
# The twist of the flowed vacuum module of free pairs

In characteristic zero let `x_a`, `y_a` be finitely many free pairs with `x_a(z)y_b(w) ~ δ_ab/(z-w)`, and let `k_a ≥ 0`.
The spectral flow with the charges `k_a` for `x_a` and `-k_a` for `y_a` (`pairFlow`) replaces `x_a₍ₙ₎` by `x_a₍ₙ₊ₖ₎` and
`y_a₍ₙ₎` by `y_a₍ₙ₋ₖ₎`. For odd pairs the flowed vacuum module is the vacuum module (`exists_pairFlowEquiv`); for even
pairs (symplectic bosons) it is not, but its twist at the modes `y_a(-m)`, `1 ≤ m ≤ k_a`, is.

* `pairFlowModule`: the flowed vacuum module of the pairs, with the sign operator of the vacuum module.
* `proj_gen_y`, `isAdNilpotent_gen_y`: the fields `y_a` of even pairs are even, and every field `y_a` is
  ad-nilpotent; `yData`: the twist data `(y_a, k_a - m)` for the even `a` and `1 ≤ m ≤ k_a`, which invert the unflowed
  modes `y_a(-m)`.
* `exists_bosonFlowEquiv_one`: **the twist of the flowed bosons, one step**: the twist at `y_{a₀}(-1)` of the vacuum
  module flowed with the charge one at `a₀` is the vacuum module.
* `exists_bosonFlowEquiv`: **the twist of the flowed bosons**: for even pairs the tower of twists for `yData k` of the
  flowed vacuum module is isomorphic to the vacuum module, as a module over the pairs; the vacuum goes to the class of
  `∏_{a, m} y_a(-m)^{-1} |0⟩`.
* `exists_pairFlowEquiv_mixed`: **the same for pairs of all parities**: the even pairs are twisted, the odd pairs are
  only flowed; the vacuum goes to a nonzero multiple of the class of
  `∏_{a, m} y_a(-m)^{-1} ∏_{a odd, 1 ≤ i ≤ k_a} y_a(-i) |0⟩`.
* `exists_pairTowerEquiv`: the common statement, for any list of twist data that inverts every mode `y_a(-i-1)`, `a`
  even, `i < k_a`, exactly once (`IsPairTower`, for `yData`: `yTower`), and the word `w₀` of the letters `y_b(-i-1)`,
  `b` odd, `i < k_b` (`IsOddWord`, for `oddYWord`: `isOddWord_oddYWord`).

Statements of general use on the way:

* towers of twists: every vector of a tower is a vector `e^{-k} x` (`exists_towerDiv`); a mode that commutes with the
  operators `e_j` acts on the numerators (`twistTower_act_towerDiv_of_commute`); `e^{-k}(e_j x) = 0` if `k_j = 1`
  (`towerDiv_towerE`); a mode with scalar commutators `[a₍ₙ₎, e_j] = c_j` acts by
  `a₍ₙ₎(e^{-k} x) = e^{-k}(a₍ₙ₎ x) - ∑_j k_j c_j e^{-k-δ_j} x` (`twistTower_act_towerDiv_of_comm_central`);
  `e^{-1} u ≠ 0` if there are locally nilpotent modes `D_i` with `[D_i, e_j] = δ_ij` and `D_i u = 0`, `u ≠ 0`
  (`towerDiv_one_ne_zero`, from the one-step statement `twDiv_one_ne_zero`);
* free fields: the annihilation operators lower the number of letters of the words in creation operators
  (`LinearOPE.op_mem_wordSpanLE`) if the operator products have no linear terms; so they are locally nilpotent
  (`LinearOPE.exists_pow_op_eq_zero`), and **every nonzero subspace of the free pairs that is stable under the modes of
  the generators contains the vacuum** (`pair_vac_mem_of_stable`).

*Proof.* Let `X` be the flowed module, `e_j = y_{c_j}(-m_j-1)` the operators of the data and `D_j = x_{c_j}(m_j)`; then
`[D_i, e_j] = δ_ij`. (1) The vector `Ω = e^{-1} w₀` is annihilated by the nonnegative modes of the tower
(`IsPairTower.act_towerDiv_word_eq_zero`). The nonnegative flowed modes `x_b(n + k_b)` and `y_b(n - k_b)` commute with
the `e_j` and act on the numerator. There `x_b(n + k_b)` passes the letters of `w₀` and annihilates the vacuum, and
`y_b(n - k_b)` is an annihilation operator, or one of the `e_j` (then `e^{-1}(e_j w₀) = 0`), or a letter of `w₀`, whose
square is zero. (2) `VertexSuperModule.exists_vacuumMap` gives a map `θ` with `θ|0⟩ = Ω` that intertwines the modes.
(3) `θ` is surjective (`IsPairTower.surjective`): the vectors `x` with `e^{-k-1} x` in the image for all `k` form a
subspace that is stable under the modes commuting with the `e_j`, in particular under the creation operators. It
contains `w₀`, because `D_j w₀ = 0`, so `D_j(e^{-k-1} w₀) = -(k_j + 1) e^{-k-1-δ_j} w₀`; and it contains the vacuum,
which the operators `x_b(i)`, `b` odd, obtain from `w₀`. Every vector of the tower is a vector `e^{-k} x`, and it is
zero if an exponent is zero. (4) `θ` is injective: its kernel is stable under all modes, so if it is not zero it
contains the vacuum (`pair_vac_mem_of_stable`); but `θ|0⟩ = Ω ≠ 0` by `towerDiv_one_ne_zero` with the operators
`D_j`: at each step `[u/e] ≠ 0`, because `[D, e] = 1` with a locally nilpotent `D` implies that `e` is injective and
that no nonzero vector annihilated by `D` lies in the image of `e`. No ideal and no simplicity of the vacuum module is
used.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Twisting

open W1Infinity.VOA VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact
open W1Infinity.BRST.Cohomology (VertexSuperModule ModuleSign)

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

/-- The vectors `e^{-k} 0` of a tower are zero. -/
theorem towerDiv_zero_right (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V)
    (k : Fin Ds.length → ℕ) : towerDiv Ds X k 0 = 0 :=
  (towerDivLin_apply Ds X k 0).symm.trans (map_zero _)

/-- **Every vector of a tower is a vector `e^{-k} x`** for some exponents `k` and some `x`. -/
theorem exists_towerDiv : ∀ (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V)
    (z : (twistTower Ds X).carrier), ∃ (k : Fin Ds.length → ℕ) (x : X.carrier), z = towerDiv Ds X k x
  | [], _, z => ⟨fun j => j.elim0, z, rfl⟩
  | d :: Ds, X, z => by
    obtain ⟨k, y, rfl⟩ := exists_towerDiv Ds (twistStep d X) z
    obtain ⟨x, k₀, rfl⟩ := exists_twDiv (e := X.mod.act d.P d.u) y
    exact ⟨Fin.cons k₀ k, x, rfl⟩

/-- A vector `e^{-k} x` of a tower with an exponent `k_j = 0` is zero. -/
theorem towerDiv_eq_zero_of_eq_zero : ∀ (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V)
    (k : Fin Ds.length → ℕ) (x : X.carrier) (j : Fin Ds.length), k j = 0 → towerDiv Ds X k x = 0
  | [], _, _, _, j, _ => j.elim0
  | d :: Ds, X, k, x, ⟨0, h0⟩, hj => by
    show towerDiv Ds (twistStep d X) _ (twDiv (X.mod.act d.P d.u) x (k ⟨0, h0⟩)) = 0
    rw [hj, twDiv_zero]
    exact towerDiv_zero_right Ds (twistStep d X) _
  | d :: Ds, X, k, x, ⟨j + 1, hj'⟩, hj =>
    towerDiv_eq_zero_of_eq_zero Ds (twistStep d X) (fun i => k i.succ) _ ⟨j, Nat.lt_of_succ_lt_succ hj'⟩ hj

/-- **An operator that commutes with the operators `e_j` acts on the numerators** of the vectors of a tower: if the
mode `a₍ₙ₎` commutes with all `e_j` on `X`, then `a₍ₙ₎ (e^{-k} x) = e^{-k} (a₍ₙ₎ x)`. -/
theorem twistTower_act_towerDiv_of_commute : ∀ (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V)
    {n : ℤ} {a : V}, (∀ j, Commute (towerE Ds X j) (X.mod.act n a)) → ∀ (k : Fin Ds.length → ℕ) (x : X.carrier),
    (twistTower Ds X).mod.act n a (towerDiv Ds X k x) = towerDiv Ds X k (X.mod.act n a x)
  | [], _, _, _, _, _, _ => rfl
  | d :: Ds, X, n, a, hc, k, x => by
    have hY : ∀ j, Commute (towerE Ds (twistStep d X) j) ((twistStep d X).mod.act n a) := fun j => by
      have h1 : Commute (actAdNil X.mod d.even d.P d.nil (Ds.get j).P (Ds.get j).u)
          (actAdNil X.mod d.even d.P d.nil n a) := Subtype.ext (hc j.succ).eq
      have h2 := h1.map (twistStepAct d X)
      rw [← twistStep_act, ← twistStep_act] at h2
      exact h2
    refine (twistTower_act_towerDiv_of_commute Ds (twistStep d X) hY (fun j => k j.succ)
      (twistStepDiv d X (k ⟨0, Nat.succ_pos _⟩) x)).trans (congrArg _ ?_)
    rw [twistStep_act, twistStepAct_twistStepDiv_of_commute d X (actAdNil X.mod d.even d.P d.nil n a)
      (hc ⟨0, Nat.succ_pos _⟩)]
    rfl

/-- **A vector `e^{-k} (e_j x)` with `k_j = 1` is zero**, if the operators `e_i` commute. -/
theorem towerDiv_towerE : ∀ (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V),
    (∀ i j, Commute (towerE Ds X i) (towerE Ds X j)) → ∀ (k : Fin Ds.length → ℕ) (x : X.carrier)
    (j : Fin Ds.length), k j = 1 → towerDiv Ds X k (towerE Ds X j x) = 0
  | [], _, _, _, _, j, _ => j.elim0
  | d :: Ds, X, _, k, x, ⟨0, h0⟩, hj => by
    -- `[e x/e] = [x/e⁰] = 0`
    show towerDiv Ds (twistStep d X) _ (twDiv (X.mod.act d.P d.u) (X.mod.act d.P d.u x) (k ⟨0, h0⟩)) = 0
    have h1 : twDiv (X.mod.act d.P d.u) (X.mod.act d.P d.u x) (k ⟨0, h0⟩) = 0 := by
      have h2 := locDiv_pow (e := X.mod.act d.P d.u) x 1 0
      rw [pow_one] at h2
      rw [hj, twDiv, h2, ← twDiv, twDiv_zero]
    rw [h1]
    exact towerDiv_zero_right Ds (twistStep d X) _
  | d :: Ds, X, hc, k, x, ⟨j + 1, hj'⟩, hj => by
    -- `e_j` commutes with the operator of the first datum and acts on the numerator
    have h1 : twistStepDiv d X (k ⟨0, Nat.succ_pos _⟩) (towerE Ds X ⟨j, Nat.lt_of_succ_lt_succ hj'⟩ x) =
        towerE Ds (twistStep d X) ⟨j, Nat.lt_of_succ_lt_succ hj'⟩ (twistStepDiv d X (k ⟨0, Nat.succ_pos _⟩) x) := by
      show _ = (twistStep d X).mod.act (Ds.get ⟨j, Nat.lt_of_succ_lt_succ hj'⟩).P
        (Ds.get ⟨j, Nat.lt_of_succ_lt_succ hj'⟩).u _
      rw [twistStep_act, twistStepAct_twistStepDiv_of_commute d X
        (actAdNil X.mod d.even d.P d.nil (Ds.get ⟨j, Nat.lt_of_succ_lt_succ hj'⟩).P
          (Ds.get ⟨j, Nat.lt_of_succ_lt_succ hj'⟩).u) (hc ⟨0, Nat.succ_pos _⟩ ⟨j + 1, hj'⟩)]
      rfl
    show towerDiv Ds (twistStep d X) _ (twistStepDiv d X _ (towerE Ds X ⟨j, Nat.lt_of_succ_lt_succ hj'⟩ x)) = 0
    rw [h1]
    exact towerDiv_towerE Ds (twistStep d X) (fun i i' => commute_towerE_twistStep d Ds X (hc i.succ i'.succ))
      (fun i => k i.succ) _ ⟨j, Nat.lt_of_succ_lt_succ hj'⟩ hj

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

/-- **A mode with scalar commutators with the operators `e_j`**: if `[a₍ₙ₎, e_j] = c_j` on `X` for all `j`, then
`a₍ₙ₎ (e^{-k} x) = e^{-k} (a₍ₙ₎ x) - ∑_j k_j c_j e^{-k-δ_j} x` on the tower. -/
theorem twistTower_act_towerDiv_of_comm_central : ∀ (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V)
    {n : ℤ} {a : V} (c : Fin Ds.length → K),
    (∀ j, X.mod.act n a * towerE Ds X j = towerE Ds X j * X.mod.act n a + c j • 1) →
    ∀ (k : Fin Ds.length → ℕ) (x : X.carrier), (twistTower Ds X).mod.act n a (towerDiv Ds X k x) =
      towerDiv Ds X k (X.mod.act n a x) - ∑ j, ((k j : K) * c j) • towerDiv Ds X (k + Pi.single j 1) x
  | [], _, _, _, _, _, _, _ => by
    show _ = _ - ∑ j : Fin 0, _
    rw [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    rfl
  | d :: Ds, X, n, a, c, hc, k, x => by
    have : CharZero K := algebraRat.charZero K
    have hY : ∀ j, (twistStep d X).mod.act n a * towerE Ds (twistStep d X) j =
        towerE Ds (twistStep d X) j * (twistStep d X).mod.act n a + c j.succ • 1 := fun j =>
      twistStep_comm_central d X (hc j.succ)
    -- one step: `a₍ₙ₎ [x/e^{k₀}] = [a₍ₙ₎ x/e^{k₀}] - k₀ c₀ [x/e^{k₀+1}]`, from the Ore formula with two terms
    have hc0 : X.mod.act n a * X.mod.act d.P d.u = X.mod.act d.P d.u * X.mod.act n a + c ⟨0, Nat.succ_pos _⟩ • 1 :=
      hc ⟨0, Nat.succ_pos _⟩
    have had : adOp (X.mod.act d.P d.u) (X.mod.act n a) = -(c ⟨0, Nat.succ_pos _⟩ • 1) := by
      rw [adOp_apply, hc0]
      abel
    have hN : (adOp (X.mod.act d.P d.u) ^ 2) ((actAdNil X.mod d.even d.P d.nil n a : adNil _) :
        Module.End K X.carrier) = 0 := by
      rw [coe_actAdNil, pow_two, mul_apply_eq_comp, had, map_neg, map_smul, adOp_apply, mul_one, one_mul, sub_self,
        smul_zero, neg_zero]
    have hstep : (twistStep d X).mod.act n a (twistStepDiv d X (k ⟨0, Nat.succ_pos _⟩) x) =
        twistStepDiv d X (k ⟨0, Nat.succ_pos _⟩) (X.mod.act n a x) -
          ((k ⟨0, Nat.succ_pos _⟩ : K) * c ⟨0, Nat.succ_pos _⟩) •
            twistStepDiv d X (k ⟨0, Nat.succ_pos _⟩ + 1) x := by
      rw [twistStep_act, twistStepAct_twistStepDiv d X _ hN, Finset.sum_range_succ, Finset.sum_range_one,
        pow_zero, pow_one, one_apply_eq_self, coe_actAdNil, had, add_zero, Nat.choose_zero_right, Nat.cast_one,
        one_smul, add_tsub_cancel_right, Nat.choose_one_right, LinearMap.neg_apply, LinearMap.smul_apply,
        one_apply_eq_self, map_neg, map_smul, smul_neg, smul_smul, sub_eq_add_neg]
    -- the exponents of the tower with one more power of `e_j`
    have hk0 : (fun j : Fin Ds.length =>
        (k + Pi.single (⟨0, Nat.succ_pos _⟩ : Fin (d :: Ds).length) 1 : Fin (d :: Ds).length → ℕ) j.succ) =
          fun j => k j.succ :=
      funext fun j => by
        rw [Pi.add_apply, Pi.single_apply, ite_eq_right (succ_ne_first (a := d) j), add_zero]
    have hk0' : (k + Pi.single (⟨0, Nat.succ_pos _⟩ : Fin (d :: Ds).length) 1 : Fin (d :: Ds).length → ℕ)
        ⟨0, Nat.succ_pos _⟩ = k ⟨0, Nat.succ_pos _⟩ + 1 := by
      rw [Pi.add_apply, Pi.single_eq_same]
    have hkj : ∀ j : Fin Ds.length, (fun i : Fin Ds.length =>
        (k + Pi.single (j.succ : Fin (d :: Ds).length) 1 : Fin (d :: Ds).length → ℕ) i.succ) =
          (fun i => k i.succ) + Pi.single j 1 := fun j => funext fun i => by
      rw [Pi.add_apply, Pi.add_apply, Pi.single_apply, Pi.single_apply]
      exact congrArg _ (if_congr (Fin.succ_inj) rfl rfl)
    have hkj' : ∀ j : Fin Ds.length, (k + Pi.single (j.succ : Fin (d :: Ds).length) 1 : Fin (d :: Ds).length → ℕ)
        ⟨0, Nat.succ_pos _⟩ = k ⟨0, Nat.succ_pos _⟩ :=
      fun j => by rw [Pi.add_apply, Pi.single_apply, ite_eq_right (succ_ne_first (a := d) j).symm, add_zero]
    have hsum : ∑ j : Fin (d :: Ds).length, ((k j : K) * c j) • towerDiv (d :: Ds) X (k + Pi.single j 1) x =
        ((k ⟨0, Nat.succ_pos _⟩ : K) * c ⟨0, Nat.succ_pos _⟩) •
          towerDiv (d :: Ds) X (k + Pi.single (⟨0, Nat.succ_pos _⟩ : Fin (d :: Ds).length) 1) x +
        ∑ j : Fin Ds.length, ((k j.succ : K) * c j.succ) •
          towerDiv (d :: Ds) X (k + Pi.single (j.succ : Fin (d :: Ds).length) 1) x :=
      Fin.sum_univ_succ (n := Ds.length) _
    have hsum' : ∀ j : Fin Ds.length,
        towerDiv (d :: Ds) X (k + Pi.single (j.succ : Fin (d :: Ds).length) 1) x =
          towerDiv Ds (twistStep d X) ((fun i => k i.succ) + Pi.single j 1)
            (twistStepDiv d X (k ⟨0, Nat.succ_pos _⟩) x) := fun j => by
      rw [towerDiv_cons, hkj, hkj']
    have h0 : towerDiv (d :: Ds) X (k + Pi.single (⟨0, Nat.succ_pos _⟩ : Fin (d :: Ds).length) 1) x =
        towerDiv Ds (twistStep d X) (fun j => k j.succ) (twistStepDiv d X (k ⟨0, Nat.succ_pos _⟩ + 1) x) := by
      rw [towerDiv_cons, hk0, hk0']
    rw [hsum, h0, Finset.sum_congr rfl fun j _ => by rw [hsum' j]]
    refine (twistTower_act_towerDiv_of_comm_central Ds (twistStep d X) (fun j => c j.succ) hY (fun j => k j.succ)
      (twistStepDiv d X (k ⟨0, Nat.succ_pos _⟩) x)).trans ?_
    rw [hstep, towerDiv_sub, towerDiv_smul, sub_sub]
    rfl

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

end W1Infinity.BRST.Twisting

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open Cohomology (VertexSuperModule ModuleSign)

/-! ### Words in free fields -/

namespace LinearOPE

section Words

variable {R G : Type*} [CommRing R] (D : LinearOPE R G)

/-- **The span of the words in at most `d` creation operators** `a₍ₘ₎`, `m < 0`, applied to the vacuum. -/
def wordSpanLE (d : ℕ) : Submodule R D.Voa :=
  Submodule.span R {v | ∃ l : List (G × ℤ), (∀ x ∈ l, x.2 < 0) ∧ l.length ≤ d ∧ v = Voa.word D l}

variable {D}

/-- The spans of the words of bounded length increase with the bound. -/
theorem wordSpanLE_mono {d d' : ℕ} (h : d ≤ d') : wordSpanLE D d ≤ wordSpanLE D d' :=
  Submodule.span_mono fun _ ⟨l, hl, hd, hv⟩ => ⟨l, hl, hd.trans h, hv⟩

/-- A word in creation operators lies in the span of the words of its length. -/
theorem word_mem_wordSpanLE {l : List (G × ℤ)} (hl : ∀ x ∈ l, x.2 < 0) : Voa.word D l ∈ wordSpanLE D l.length :=
  Submodule.subset_span ⟨l, hl, le_rfl, rfl⟩

/-- A creation operator raises the number of letters by one. -/
theorem op_mem_wordSpanLE_succ {a : G} {m : ℤ} (hm : m < 0) {d : ℕ} {v : D.Voa} (hv : v ∈ wordSpanLE D d) :
    Voa.op D a m v ∈ wordSpanLE D (d + 1) := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨l, hl, hd, rfl⟩ := hv
    refine Submodule.subset_span ⟨(a, m) :: l, fun x hx => ?_, by simpa using hd, rfl⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hm
    · exact hl x hx
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- The annihilation operators annihilate the vacuum and its multiples. -/
theorem op_eq_zero_of_mem_wordSpanLE_zero {a : G} {m : ℤ} (hm : 0 ≤ m) {v : D.Voa} (hv : v ∈ wordSpanLE D 0) :
    Voa.op D a m v = 0 := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨l, -, hd, rfl⟩ := hv
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hd), Voa.word_nil, Voa.op_vac D a hm]
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, hx, smul_zero]

/-- On words: an annihilation operator maps a word with at most `d + 1` letters into the span of the words with at most
`d` letters, if the operator products have no linear terms. -/
theorem op_word_mem_wordSpanLE (hlin : ∀ a b, D.lin a b = 0) {a : G} {m : ℤ} (hm : 0 ≤ m) :
    ∀ (l : List (G × ℤ)), (∀ x ∈ l, x.2 < 0) → ∀ d, l.length ≤ d + 1 →
      Voa.op D a m (Voa.word D l) ∈ wordSpanLE D d
  | [], _, d, _ => by rw [Voa.word_nil, Voa.op_vac D a hm]; exact zero_mem _
  | x :: l, hl, d, hd => by
    have hl' : ∀ y ∈ l, y.2 < 0 := fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have hd' : l.length ≤ d := by simp only [List.length_cons] at hd; omega
    -- the commutator with the first letter is a scalar
    rw [Voa.word_cons, Voa.op_op, hlin, map_zero, add_zero]
    refine add_mem (Submodule.smul_mem _ _ ?_)
      (Submodule.smul_mem _ _ ((wordSpanLE_mono hd') (word_mem_wordSpanLE hl')))
    rcases d with _ | d
    · rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hd'), Voa.word_nil, Voa.op_vac D a hm, map_zero]
      exact zero_mem _
    · exact op_mem_wordSpanLE_succ (hl x List.mem_cons_self) (op_word_mem_wordSpanLE hlin hm l hl' d hd')

/-- **An annihilation operator lowers the number of letters by one**, if the operator products have no linear
terms. -/
theorem op_mem_wordSpanLE (hlin : ∀ a b, D.lin a b = 0) {a : G} {m : ℤ} (hm : 0 ≤ m) {d : ℕ} {v : D.Voa}
    (hv : v ∈ wordSpanLE D (d + 1)) : Voa.op D a m v ∈ wordSpanLE D d := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨l, hl, hd, rfl⟩ := hv
    exact op_word_mem_wordSpanLE hlin hm l hl d hd
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

variable (D) in
/-- **Every vector is a combination of words of bounded length.** -/
theorem exists_mem_wordSpanLE (v : D.Voa) : ∃ d, v ∈ wordSpanLE D d := by
  have hv : v ∈ Submodule.span R {v | ∃ l : List (G × ℤ), (∀ p ∈ l, p.2 < 0) ∧ v = Voa.word D l} := by
    rw [Voa.span_word]; exact Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨l, hl, rfl⟩ := hv
    exact ⟨l.length, word_mem_wordSpanLE hl⟩
  | zero => exact ⟨0, zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨d, hd⟩ := hx
    obtain ⟨d', hd'⟩ := hy
    exact ⟨max d d', add_mem (wordSpanLE_mono (le_max_left _ _) hd) (wordSpanLE_mono (le_max_right _ _) hd')⟩
  | smul c x _ hx =>
    obtain ⟨d, hd⟩ := hx
    exact ⟨d, Submodule.smul_mem _ c hd⟩

/-- **Products of `r` annihilation operators of one generator map words with at most `r + e` letters to combinations of
words with at most `e` letters**, if the operator products have no linear terms. -/
theorem foldr_op_mem_wordSpanLE (hlin : ∀ a b, D.lin a b = 0) (a : G) :
    ∀ (l : List ℕ) (e : ℕ) {v : D.Voa}, v ∈ wordSpanLE D (l.length + e) →
      l.foldr (fun (j : ℕ) w => Voa.op D a j w) v ∈ wordSpanLE D e
  | [], _, _, hv => by simpa using hv
  | j :: l, e, v, hv => by
    rw [List.foldr_cons]
    exact op_mem_wordSpanLE hlin (Int.natCast_nonneg j)
      (foldr_op_mem_wordSpanLE hlin a l (e + 1) (by simpa [Nat.add_assoc, Nat.add_comm 1 e] using hv))

/-- **An annihilation operator is locally nilpotent**, if the operator products have no linear terms. -/
theorem exists_pow_op_eq_zero (hlin : ∀ a b, D.lin a b = 0) {a : G} {m : ℤ} (hm : 0 ≤ m) (v : D.Voa) :
    ∃ N : ℕ, (Voa.op D a m ^ N) v = 0 := by
  obtain ⟨d, hd⟩ := exists_mem_wordSpanLE D v
  have h : ∀ N e, v ∈ wordSpanLE D (N + e) → (Voa.op D a m ^ N) v ∈ wordSpanLE D e := by
    intro N
    induction N with
    | zero => intro e h; simpa using h
    | succ N ih =>
      intro e h
      rw [pow_succ', mul_apply_eq_comp]
      exact op_mem_wordSpanLE hlin hm (ih (e + 1) (by rwa [show N + (e + 1) = N + 1 + e by omega]))
  refine ⟨d + 1, ?_⟩
  rw [pow_succ', mul_apply_eq_comp]
  exact op_eq_zero_of_mem_wordSpanLE_zero hm (h d 0 hd)

end Words

end LinearOPE

/-! ### The free pairs -/

section Pairs

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [DecidableEq I] {p : I → Parity}

/-- **The commutation relations of the free pairs**: the commutator of two modes is a scalar. -/
theorem pair_op_op_const (g h : I ⊕ I) (m n : ℤ) (v : Pairs K p) :
    Voa.op (pairOPE K p) g m (Voa.op (pairOPE K p) h n v) =
      Parity.koszulSign K ((pairOPE K p).par g) ((pairOPE K p).par h) •
        Voa.op (pairOPE K p) h n (Voa.op (pairOPE K p) g m v) + (pairOPE K p).const g h m n • v := by
  rw [Voa.op_op, show (pairOPE K p).lin g h = 0 from rfl, map_zero, add_zero]

omit [Algebra ℚ K] in
/-- The scalar in the commutator of `x_i₍ₘ₎` and `y_j₍ₙ₎` is `δ_ij δ_{m+n,-1}`. -/
theorem pair_const_inl_inr (i j : I) (m n : ℤ) :
    (pairOPE K p).const (.inl i) (.inr j) m n = if m + n = -1 ∧ i = j then 1 else 0 := by
  rw [LinearOPE.const, show (pairOPE K p).double (.inl i) (.inr j) = 0 from rfl, mul_zero, ite_self, add_zero]
  change (if m + n = -1 then (if i = j then (1 : K) else 0) else 0) = _
  by_cases h1 : m + n = -1 <;> by_cases h2 : i = j <;> simp [h1, h2]

omit [Algebra ℚ K] in
/-- The scalar in the commutator of `y_i₍ₘ₎` and `y_j₍ₙ₎` is zero: the modes of the fields `y` supercommute. -/
theorem pair_const_inr_inr (i j : I) (m n : ℤ) : (pairOPE K p).const (.inr i) (.inr j) m n = 0 := by
  rw [LinearOPE.const, show (pairOPE K p).double (.inr i) (.inr j) = 0 from rfl,
    show (pairOPE K p).simple (.inr i) (.inr j) = 0 from rfl, mul_zero, ite_self, ite_self, add_zero]

/-- **A mode that supercommutes with all letters of a word and annihilates the vacuum annihilates the word.** -/
theorem pair_op_word_eq_zero {g : I ⊕ I} {m : ℤ} (hm : Voa.op (pairOPE K p) g m (Voa.vac (pairOPE K p)) = 0) :
    ∀ (l : List ((I ⊕ I) × ℤ)), (∀ x ∈ l, (pairOPE K p).const g x.1 m x.2 = 0) →
      Voa.op (pairOPE K p) g m (Voa.word (pairOPE K p) l) = 0
  | [], _ => hm
  | x :: l, hl => by
    rw [Voa.word_cons, pair_op_op_const, pair_op_word_eq_zero hm l (fun y hy => hl y (List.mem_cons_of_mem _ hy)),
      map_zero, smul_zero, hl x List.mem_cons_self, zero_smul, add_zero]

/-- **The square of an odd creation operator `y_b₍ₙ₎` vanishes**, so it annihilates a word of letters `y` in which it
occurs. -/
theorem pair_op_word_eq_zero_of_mem {b : I} (hb : p b = Parity.odd) {n : ℤ} :
    ∀ (l : List ((I ⊕ I) × ℤ)), (∀ x ∈ l, ∃ b', x.1 = .inr b') → ((.inr b : I ⊕ I), n) ∈ l →
      Voa.op (pairOPE K p) (.inr b) n (Voa.word (pairOPE K p) l) = 0
  | [], _, h => absurd h List.not_mem_nil
  | x :: l, hl, h => by
    have hc : CharZero K := algebraRat.charZero K
    rw [Voa.word_cons]
    rcases List.mem_cons.mp h with rfl | h
    · -- `y_b₍ₙ₎ y_b₍ₙ₎ = -y_b₍ₙ₎ y_b₍ₙ₎`
      have h1 := pair_op_op_const (K := K) (p := p) (.inr b) (.inr b) n n (Voa.word (pairOPE K p) l)
      rw [pair_const_inr_inr, zero_smul, add_zero,
        show Parity.koszulSign K ((pairOPE K p).par (.inr b)) ((pairOPE K p).par (.inr b)) = -1 by
          change Parity.koszulSign K (p b) (p b) = -1
          rw [hb]; rfl, neg_one_smul] at h1
      have h2 : (2 : K) • Voa.op (pairOPE K p) (.inr b) n (Voa.op (pairOPE K p) (.inr b) n
          (Voa.word (pairOPE K p) l)) = 0 := by
        rw [two_smul]
        nth_rw 1 [h1]
        exact neg_add_cancel _
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    · obtain ⟨b', hb'⟩ := hl x List.mem_cons_self
      rw [pair_op_op_const, pair_op_word_eq_zero_of_mem hb l (fun y hy => hl y (List.mem_cons_of_mem _ hy)) h, map_zero,
        smul_zero, hb', pair_const_inr_inr, zero_smul, add_zero]

/-- **The annihilation operator `x_b₍ᵢ₎` removes the letter `y_b₍₋ᵢ₋₁₎`** at the beginning of a word of letters `y` in
which this letter does not occur again. -/
theorem pair_op_inl_word_cons {b : I} {i : ℕ} (l : List ((I ⊕ I) × ℤ)) (hl : ∀ x ∈ l, ∃ b', x.1 = .inr b')
    (hnot : ((.inr b : I ⊕ I), -((i + 1 : ℕ) : ℤ)) ∉ l) :
    Voa.op (pairOPE K p) (.inl b) i
      (Voa.word (pairOPE K p) (((.inr b : I ⊕ I), -((i + 1 : ℕ) : ℤ)) :: l)) = Voa.word (pairOPE K p) l := by
  have h1 : Voa.op (pairOPE K p) (.inl b) i (Voa.word (pairOPE K p) l) = 0 := by
    refine pair_op_word_eq_zero (Voa.op_vac _ _ (Int.natCast_nonneg i)) l fun x hx => ?_
    obtain ⟨b', hb'⟩ := hl x hx
    rw [hb', pair_const_inl_inr, ite_eq_right]
    rintro ⟨h2, rfl⟩
    refine hnot ?_
    have h3 : x.2 = -((i + 1 : ℕ) : ℤ) := by push_cast; omega
    rw [← hb', ← h3]
    exact hx
  rw [Voa.word_cons, pair_op_op_const, h1, map_zero, smul_zero, zero_add, pair_const_inl_inr,
    ite_eq_left ⟨by push_cast; ring, rfl⟩, one_smul]

/-- **A vector of the free pairs that is annihilated by all annihilation operators is a multiple of the vacuum**: it
has no letters `x` and no letters `y`, by Euler's formulas `numY_eq_sum` and `numX_eq_sum`. -/
theorem pair_exists_smul_vac [Fintype I] {v : Pairs K p}
    (h : ∀ g (m : ℤ), 0 ≤ m → Voa.op (pairOPE K p) g m v = 0) : ∃ c : K, c • Voa.vac (pairOPE K p) = v := by
  obtain ⟨M, hM⟩ := Voa.exists_bound (pairOPE K p) v
  refine PairOps.exists_eq_smul_vac ?_ ?_
  · rw [PairOps.numY_eq_sum hM]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun a _ => ?_
    rw [PairOps.xAnn, h _ _ (Int.natCast_nonneg _), map_zero]
  · rw [PairOps.numX_eq_sum hM]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun a _ => ?_
    rw [PairOps.yAnn, h _ _ (Int.natCast_nonneg _), map_zero, smul_zero]

/-- **Every nonzero subspace of the free pairs that is stable under all modes of the generators contains the
vacuum.** The annihilation operators lower the number of letters (`op_mem_wordSpanLE`); a vector annihilated by all of
them is a multiple of the vacuum (`pair_exists_smul_vac`). -/
theorem pair_vac_mem_of_stable [Fintype I] {S : Submodule K (Pairs K p)}
    (hS : ∀ g (m : ℤ) v, v ∈ S → Voa.op (pairOPE K p) g m v ∈ S) {v : Pairs K p} (hv : v ∈ S) (hv0 : v ≠ 0) :
    Voa.vac (pairOPE K p) ∈ S := by
  have hvac : ∀ {w : Pairs K p}, w ∈ S → w ≠ 0 → (∀ g (m : ℤ), 0 ≤ m → Voa.op (pairOPE K p) g m w = 0) →
      Voa.vac (pairOPE K p) ∈ S := fun {w} hw hw0 h => by
    obtain ⟨c, hc⟩ := pair_exists_smul_vac h
    have hc0 : c ≠ 0 := by rintro rfl; rw [zero_smul] at hc; exact hw0 hc.symm
    rw [← inv_smul_smul₀ hc0 (Voa.vac _), hc]
    exact S.smul_mem _ hw
  obtain ⟨d, hd⟩ := exists_mem_wordSpanLE (pairOPE K p) v
  induction d generalizing v with
  | zero => exact hvac hv hv0 fun g m hm => op_eq_zero_of_mem_wordSpanLE_zero hm hd
  | succ d ih =>
    by_cases h : ∃ g, ∃ m : ℤ, 0 ≤ m ∧ Voa.op (pairOPE K p) g m v ≠ 0
    · obtain ⟨g, m, hm, hne⟩ := h
      exact ih (hS g m v hv) hne (op_mem_wordSpanLE (fun _ _ => rfl) hm hd)
    · exact hvac hv hv0 fun g m hm => by_contra fun hne => h ⟨g, m, hm, hne⟩

end Pairs

/-! ### The flowed pairs and their twists -/

open Twisting (TwistDatum BundledSignedModule IsAdNilpotent twistTower towerDiv towerE)

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [DecidableEq I] (p : I → Parity)

/-- **The flowed vacuum module of the pairs**, with the charges `k_a` for `x_a` and `-k_a` for `y_a`, and with the sign
operator of the vacuum module. -/
def pairFlowModule (k : I → ℤ) : BundledSignedModule K (Pairs K p) :=
  ⟨Pairs K p, (pairFlow (R := K) p k).module (VertexSuperModule.adjoint K (Pairs K p)),
    (ModuleSign.adjoint K (Pairs K p)).flow (pairFlow (R := K) p k)⟩

variable {p}

/-- The field `y_a` of an even pair is even. -/
theorem proj_gen_y {a : I} (ha : p a = Parity.even) :
    proj (𝕜 := K) Parity.even (Voa.gen (pairOPE K p) (.inr a)) = Voa.gen (pairOPE K p) (.inr a) := by
  have h := Voa.gen_homog (pairOPE K p) (.inr a)
  rwa [show (pairOPE K p).par (.inr a) = Parity.even from ha] at h

/-- **The field `y_a` is ad-nilpotent** on the pairs: its nonnegative products lower the degree in the fields `x`. -/
theorem isAdNilpotent_gen_y (a : I) : IsAdNilpotent K (Voa.gen (pairOPE K p) (.inr a)) := by
  intro v
  have h1 : ∀ l : List ℕ, Twisting.iterProd K (Voa.gen (pairOPE K p) (.inr a)) l v =
      l.foldr (fun (j : ℕ) w => Voa.op (pairOPE K p) (.inr a) j w) v := fun l => by
    induction l with
    | nil => rfl
    | cons j l ih => rw [List.foldr_cons, ← ih]; exact Voa.prod_gen _ _ _ _
  obtain ⟨d, hd⟩ := exists_mem_wordSpanLE (pairOPE K p) v
  -- `d + 1` annihilation operators `y_a₍ⱼ₎` annihilate the words with at most `d` letters
  refine ⟨d + 1, fun l hl => ?_⟩
  obtain ⟨j, l, rfl⟩ : ∃ j l', l = j :: l' := List.exists_cons_of_length_eq_add_one hl
  have h2 := foldr_op_mem_wordSpanLE (fun _ _ => rfl) (.inr a) l 0 (v := v) (by
    simpa [show l.length = d by simpa using hl] using hd)
  change prod (𝕜 := K) (j : ℤ) (Voa.gen (pairOPE K p) (.inr a)) (Twisting.iterProd K _ l v) = 0
  rw [Voa.prod_gen, h1 l]
  exact op_eq_zero_of_mem_wordSpanLE_zero (Int.natCast_nonneg j) h2

/-- The modes of the generators in the flowed vacuum module of the pairs: `a₍ₙ₎ ↦ a₍ₙ₊q_a₎`. -/
theorem pairFlowModule_act (k : I → ℤ) (g : I ⊕ I) (n : ℤ) (v : Pairs K p) :
    (pairFlowModule p k).mod.act n (Voa.gen (pairOPE K p) g) v =
      Voa.op (pairOPE K p) g (n + (pairFlow (R := K) p k).charge g) v := by
  change ((pairFlow (R := K) p k).module (VertexSuperModule.adjoint K (Pairs K p))).act n
    (Voa.gen (pairOPE K p) g) v = _
  rw [LinearOPE.Flow.module_gen, show (pairFlow (R := K) p k).const g = 0 from rfl, zero_smul, ite_self, add_zero]
  exact Voa.prod_gen _ _ _ _

/-- The commutator of a mode with a mode of an even field `y_c` is a scalar. -/
theorem pair_op_mul_op_inr {c : I} (hc : p c = Parity.even) (g : I ⊕ I) (M N : ℤ) :
    Voa.op (pairOPE K p) g M * Voa.op (pairOPE K p) (.inr c) N =
      Voa.op (pairOPE K p) (.inr c) N * Voa.op (pairOPE K p) g M + (pairOPE K p).const g (.inr c) M N • 1 := by
  refine LinearMap.ext fun v => ?_
  rw [mul_apply_eq_comp, pair_op_op_const, show (pairOPE K p).par (.inr c) = Parity.even from hc,
    Parity.koszulSign_even_right, one_smul]
  rfl

section PairTower

variable (p) in
/-- **A tower of twists of the flowed pairs at the even creation modes**: for every datum `j` of the list an even
index `c_j` and a number `m_j < k_{c_j}` such that the operator of the datum is `y_{c_j}₍₋ₘⱼ₋₁₎`, and every such
mode occurs exactly once. -/
structure IsPairTower (k : I → ℤ) (Ds : List (TwistDatum K (Pairs K p))) where
  /-- The index of the datum. -/
  c : Fin Ds.length → I
  /-- The number `m_j`: the operator of the datum is the unflowed mode `-m_j - 1` of `y_{c_j}`. -/
  m : Fin Ds.length → ℕ
  /-- The indices are even. -/
  even : ∀ j, p (c j) = Parity.even
  /-- The number `m_j` is smaller than `k_{c_j}`. -/
  lt : ∀ j, (m j : ℤ) < k (c j)
  /-- The operator of the datum is the mode `y_{c_j}₍₋ₘⱼ₋₁₎`. -/
  op : ∀ j, towerE Ds (pairFlowModule p k) j = Voa.op (pairOPE K p) (.inr (c j)) (-((m j + 1 : ℕ) : ℤ))
  /-- No mode occurs twice. -/
  inj : Function.Injective fun j => (c j, m j)
  /-- Every mode `y_a₍₋ᵢ₋₁₎`, `a` even, `i < k_a`, occurs. -/
  surj : ∀ a, p a = Parity.even → ∀ i : ℕ, (i : ℤ) < k a → ∃ j, c j = a ∧ m j = i

variable (p) in
/-- **The word of the odd pairs**: the letters `y_b₍₋ᵢ₋₁₎` for the odd `b` and `i < k_b`, each once. -/
structure IsOddWord (k : I → ℤ) (l : List ((I ⊕ I) × ℤ)) : Prop where
  /-- The letters are `y_b₍₋ᵢ₋₁₎` with `b` odd and `i < k_b`. -/
  mem : ∀ x ∈ l, ∃ (b : I) (i : ℕ), x = ((.inr b : I ⊕ I), -((i + 1 : ℕ) : ℤ)) ∧ p b = Parity.odd ∧ (i : ℤ) < k b
  /-- No letter occurs twice. -/
  nodup : l.Nodup
  /-- Every letter `y_b₍₋ᵢ₋₁₎`, `b` odd, `i < k_b`, occurs. -/
  all : ∀ b, p b = Parity.odd → ∀ i : ℕ, (i : ℤ) < k b → ((.inr b : I ⊕ I), -((i + 1 : ℕ) : ℤ)) ∈ l

variable {k : I → ℤ} {Ds : List (TwistDatum K (Pairs K p))} {l₀ : List ((I ⊕ I) × ℤ)}

namespace IsOddWord

omit [DecidableEq I] in
/-- The letters of the word of the odd pairs are letters `y`. -/
theorem inr (hl : IsOddWord p k l₀) : ∀ x ∈ l₀, ∃ b', x.1 = .inr b' := fun x hx => by
  obtain ⟨b, i, rfl, -, -⟩ := hl.mem x hx
  exact ⟨b, rfl⟩

/-- **The annihilation operators `x_b₍ᵢ₎` of the odd pairs reduce the word to the vacuum**: a subspace that contains
a word of different letters `y_b₍₋ᵢ₋₁₎`, `b` odd, and is stable under these operators contains the vacuum. -/
theorem vac_mem {S : Submodule K (Pairs K p)}
    (hS : ∀ b (i : ℕ), p b = Parity.odd → ∀ v ∈ S, Voa.op (pairOPE K p) (.inl b) i v ∈ S) :
    ∀ l : List ((I ⊕ I) × ℤ), (∀ x ∈ l, ∃ (b : I) (i : ℕ), x = ((.inr b : I ⊕ I), -((i + 1 : ℕ) : ℤ)) ∧
      p b = Parity.odd) → l.Nodup → Voa.word (pairOPE K p) l ∈ S → Voa.vac (pairOPE K p) ∈ S
  | [], _, _, h => h
  | x :: l, hl, hnd, h => by
    obtain ⟨b, i, rfl, hb⟩ := hl x List.mem_cons_self
    refine vac_mem hS l (fun y hy => hl y (List.mem_cons_of_mem _ hy)) hnd.of_cons ?_
    rw [← pair_op_inl_word_cons l (fun y hy => by
      obtain ⟨b', i', rfl, -⟩ := hl y (List.mem_cons_of_mem _ hy)
      exact ⟨b', rfl⟩) (List.Nodup.notMem hnd)]
    exact hS b i hb _ h

/-- The word of the odd pairs is not zero. -/
theorem word_ne_zero (hl : IsOddWord p k l₀) : Voa.word (pairOPE K p) l₀ ≠ 0 := by
  intro h0
  have h := vac_mem (S := ⊥) (fun b i _ v hv => by
      rw [Submodule.mem_bot] at hv ⊢; rw [hv, map_zero]) l₀
    (fun x hx => by obtain ⟨b, i, h, hb, -⟩ := hl.mem x hx; exact ⟨b, i, h, hb⟩) hl.nodup
    (by rw [h0]; exact zero_mem _)
  exact (pairOPE_isLie (R := K) p).vac_ne_zero ((Submodule.mem_bot K).mp h)

end IsOddWord

namespace IsPairTower

variable (T : IsPairTower p k Ds)
include T

/-- The operators of the data commute. -/
theorem commute_towerE (i j : Fin Ds.length) :
    Commute (towerE Ds (pairFlowModule p k) i) (towerE Ds (pairFlowModule p k) j) := by
  rw [T.op, T.op]
  have h := pair_op_mul_op_inr (K := K) (T.even j) (.inr (T.c i)) (-((T.m i + 1 : ℕ) : ℤ)) (-((T.m j + 1 : ℕ) : ℤ))
  rw [pair_const_inr_inr, zero_smul, add_zero] at h
  exact h

/-- **A mode with vanishing constants with the operators of the data commutes with them.** -/
theorem commute_op {g : I ⊕ I} {M : ℤ}
    (h : ∀ j, (pairOPE K p).const g (.inr (T.c j)) M (-((T.m j + 1 : ℕ) : ℤ)) = 0) (j : Fin Ds.length) :
    Commute (towerE Ds (pairFlowModule p k) j) (Voa.op (pairOPE K p) g M) := by
  rw [T.op]
  have h1 := pair_op_mul_op_inr (K := K) (T.even j) g M (-((T.m j + 1 : ℕ) : ℤ))
  rw [h j, zero_smul, add_zero] at h1
  exact h1.symm

/-- The annihilation operators `D_i = x_{c_i}₍ₘᵢ₎` as modes of the flowed module. -/
theorem act_inl (i : Fin Ds.length) :
    (pairFlowModule p k).mod.act ((T.m i : ℤ) - k (T.c i)) (Voa.gen (pairOPE K p) (.inl (T.c i))) =
      Voa.op (pairOPE K p) (.inl (T.c i)) (T.m i) := by
  refine LinearMap.ext fun v => (pairFlowModule_act k _ _ v).trans ?_
  rw [show (pairFlow (R := K) p k).charge (.inl (T.c i)) = k (T.c i) from rfl, sub_add_cancel]
  rfl

/-- **The annihilation operators `D_i = x_{c_i}₍ₘᵢ₎` are dual to the operators of the data**: `[D_i, e_j] = δ_ij`. -/
theorem act_inl_mul_towerE (i j : Fin Ds.length) :
    (pairFlowModule p k).mod.act ((T.m i : ℤ) - k (T.c i)) (Voa.gen (pairOPE K p) (.inl (T.c i))) *
      towerE Ds (pairFlowModule p k) j = towerE Ds (pairFlowModule p k) j *
        (pairFlowModule p k).mod.act ((T.m i : ℤ) - k (T.c i)) (Voa.gen (pairOPE K p) (.inl (T.c i))) +
          (if i = j then (1 : K) else 0) • 1 := by
  have h := pair_op_mul_op_inr (K := K) (T.even j) (.inl (T.c i)) (T.m i) (-((T.m j + 1 : ℕ) : ℤ))
  have hc : (pairOPE K p).const (.inl (T.c i)) (.inr (T.c j)) (T.m i) (-((T.m j + 1 : ℕ) : ℤ)) =
      if i = j then 1 else 0 := by
    rw [pair_const_inl_inr]
    refine if_congr ⟨fun ⟨h1, h2⟩ => T.inj (Prod.ext h2 ?_), fun h => ?_⟩ rfl rfl
    · show T.m i = T.m j
      push_cast at h1
      omega
    · subst h
      exact ⟨by push_cast; ring, rfl⟩
  rw [hc] at h
  rw [T.act_inl, T.op]
  exact h

/-- **The vector `e^{-1} w₀` is annihilated by the nonnegative modes of the tower**, `w₀` the word of the odd pairs.
The nonnegative flowed modes are `x_b₍ₙ₊ₖ_b₎` and `y_b₍ₙ₋ₖ_b₎`; they commute with the operators `e_j` and act on the
numerator. There `x_b₍ₙ₊ₖ_b₎` passes the letters of `w₀` and annihilates the vacuum; `y_b₍ₙ₋ₖ_b₎` is an annihilation
operator, or one of the `e_j` (`b` even), or a letter of `w₀` (`b` odd), whose square is zero. -/
theorem act_towerDiv_word_eq_zero (hk : ∀ a, 0 ≤ k a) (hl : IsOddWord p k l₀) (g : I ⊕ I) {n : ℤ} (hn : 0 ≤ n) :
    (twistTower Ds (pairFlowModule p k)).mod.act n (Voa.gen (pairOPE K p) g)
      (towerDiv Ds (pairFlowModule p k) 1 (Voa.word (pairOPE K p) l₀)) = 0 := by
  have hcomm : ∀ j, Commute (towerE Ds (pairFlowModule p k) j)
      ((pairFlowModule p k).mod.act n (Voa.gen (pairOPE K p) g)) := fun j => by
    rw [show (pairFlowModule p k).mod.act n (Voa.gen (pairOPE K p) g) =
      Voa.op (pairOPE K p) g (n + (pairFlow (R := K) p k).charge g) from
        LinearMap.ext fun v => pairFlowModule_act k g n v]
    refine T.commute_op (fun j' => ?_) j
    rcases g with b | b
    · rw [pair_const_inl_inr, ite_eq_right]
      rintro ⟨h2, rfl⟩
      have := T.lt j'
      change n + k (T.c j') + -((T.m j' + 1 : ℕ) : ℤ) = -1 at h2
      push_cast at h2
      omega
    · exact pair_const_inr_inr _ _ _ _
  -- the mode acting on the numerator is zero or one of the operators `e_j`
  have hmode : (pairFlowModule p k).mod.act n (Voa.gen (pairOPE K p) g) (Voa.word (pairOPE K p) l₀) = 0 ∨
      ∃ j, (pairFlowModule p k).mod.act n (Voa.gen (pairOPE K p) g) (Voa.word (pairOPE K p) l₀) =
        towerE Ds (pairFlowModule p k) j (Voa.word (pairOPE K p) l₀) := by
    rw [pairFlowModule_act]
    rcases g with b | b
    · -- `x_b₍ₙ₊ₖ_b₎` passes the letters of the word and annihilates the vacuum
      refine Or.inl (pair_op_word_eq_zero (Voa.op_vac _ _ (by have := hk b; change 0 ≤ n + k b; omega)) l₀
        fun x hx => ?_)
      obtain ⟨b', i, rfl, -, hi⟩ := hl.mem x hx
      rw [pair_const_inl_inr, ite_eq_right]
      rintro ⟨h2, rfl⟩
      change n + k b + -((i + 1 : ℕ) : ℤ) = -1 at h2
      push_cast at h2
      omega
    · by_cases hb : 0 ≤ n + (pairFlow (R := K) p k).charge (.inr b)
      · refine Or.inl (pair_op_word_eq_zero (Voa.op_vac _ _ hb) l₀ fun x hx => ?_)
        obtain ⟨b', hb'⟩ := hl.inr x hx
        rw [hb']
        exact pair_const_inr_inr _ _ _ _
      · -- the mode is `y_b₍₋ᵢ₋₁₎` with `i < k_b`
        obtain ⟨i, hi⟩ : ∃ i : ℕ, n + (pairFlow (R := K) p k).charge (.inr b) = -((i + 1 : ℕ) : ℤ) :=
          ⟨(-(n + -k b) - 1).toNat, by
            have hb' : ¬0 ≤ n + -k b := hb
            show n + -k b = _
            push_cast
            omega⟩
        have hik : (i : ℤ) < k b := by
          change n + -k b = _ at hi
          push_cast at hi
          omega
        rw [hi]
        cases hp : p b with
        | even =>
          obtain ⟨j, rfl, rfl⟩ := T.surj b hp i hik
          exact Or.inr ⟨j, by rw [T.op]; rfl⟩
        | odd => exact Or.inl (pair_op_word_eq_zero_of_mem hp l₀ hl.inr (hl.all b hp i hik))
  refine (Twisting.twistTower_act_towerDiv_of_commute Ds _ hcomm 1 _).trans ?_
  rcases hmode with h | ⟨j, h⟩
  · exact (congrArg (towerDiv Ds (pairFlowModule p k) 1) h).trans (Twisting.towerDiv_zero_right Ds _ 1)
  · exact (congrArg (towerDiv Ds (pairFlowModule p k) 1) h).trans
      (Twisting.towerDiv_towerE Ds (pairFlowModule p k) T.commute_towerE 1 _ j rfl)

/-- **The vector `e^{-1} w₀` of the tower is not zero**: the annihilation operators `D_j = x_{c_j}₍ₘⱼ₎` satisfy
`[D_i, e_j] = δ_ij`, are locally nilpotent and annihilate `w₀ ≠ 0` (`towerDiv_one_ne_zero`). -/
theorem towerDiv_word_ne_zero (hl : IsOddWord p k l₀) :
    towerDiv Ds (pairFlowModule p k) 1 (Voa.word (pairOPE K p) l₀) ≠ 0 := by
  refine Twisting.towerDiv_one_ne_zero Ds _ (fun i => (T.m i : ℤ) - k (T.c i))
    (fun i => Voa.gen (pairOPE K p) (.inl (T.c i))) (fun i j => if i = j then 1 else 0) T.act_inl_mul_towerE
    (fun i => ite_eq_left rfl) (fun i j h => ite_eq_right h) (fun i x => ?_) _ (fun i => ?_) hl.word_ne_zero
  · rw [T.act_inl]
    exact exists_pow_op_eq_zero (fun _ _ => rfl) (Int.natCast_nonneg _) x
  · rw [T.act_inl]
    refine pair_op_word_eq_zero (Voa.op_vac _ _ (Int.natCast_nonneg _)) l₀ fun x hx => ?_
    obtain ⟨b, i', rfl, hb, -⟩ := hl.mem x hx
    rw [pair_const_inl_inr, ite_eq_right]
    rintro ⟨-, h⟩
    rw [← h, T.even i] at hb
    exact Parity.noConfusion hb

/-- **The vectors `e^{-k-1} x` of the tower lie in the image of every map from the vacuum module** that intertwines
the modes and maps the vacuum to `e^{-1} w₀`. The vectors `x` with this property form a subspace that is stable under
the modes commuting with the `e_j`, in particular under the creation operators; it contains `w₀`, since
`D_j(e^{-k-1} w₀) = -(k_j + 1) e^{-k-1-δ_j} w₀` (`twistTower_act_towerDiv_of_comm_central`), and so the vacuum
(`IsOddWord.vac_mem`). -/
theorem surjective (hl : IsOddWord p k l₀) {θ : Pairs K p →ₗ[K] (twistTower Ds (pairFlowModule p k)).carrier}
    (hθ : ∀ g (n : ℤ) v, θ (Voa.op (pairOPE K p) g n v) =
      (twistTower Ds (pairFlowModule p k)).mod.act n (Voa.gen (pairOPE K p) g) (θ v))
    (hθ0 : θ (Voa.vac (pairOPE K p)) = towerDiv Ds (pairFlowModule p k) 1 (Voa.word (pairOPE K p) l₀)) :
    Function.Surjective θ := by
  have hc0 : CharZero K := algebraRat.charZero K
  have hR : ∀ g (n : ℤ) z, z ∈ LinearMap.range θ →
      (twistTower Ds (pairFlowModule p k)).mod.act n (Voa.gen (pairOPE K p) g) z ∈ LinearMap.range θ := by
    rintro g n _ ⟨v, rfl⟩
    exact ⟨_, hθ g n v⟩
  -- the vectors `x` with `e^{-k-1} x` in the image for all `k`
  let P : Submodule K (Pairs K p) :=
    { carrier := {x | ∀ k' : Fin Ds.length → ℕ, towerDiv Ds (pairFlowModule p k) (k' + 1) x ∈ LinearMap.range θ}
      add_mem' := fun {x y} hx hy k' => (congrArg (· ∈ LinearMap.range θ)
        (Twisting.towerDiv_add Ds (pairFlowModule p k) (k' + 1) x y)).mpr (add_mem (hx k') (hy k'))
      zero_mem' := fun k' => (congrArg (· ∈ LinearMap.range θ)
        (Twisting.towerDiv_zero_right Ds (pairFlowModule p k) (k' + 1))).mpr (zero_mem _)
      smul_mem' := fun a x hx k' => (congrArg (· ∈ LinearMap.range θ)
        (Twisting.towerDiv_smul Ds (pairFlowModule p k) (k' + 1) a x)).mpr (Submodule.smul_mem _ a (hx k')) }
  -- the modes that commute with the `e_j` preserve `P`
  have hPop : ∀ g (M : ℤ), (∀ j, (pairOPE K p).const g (.inr (T.c j)) M (-((T.m j + 1 : ℕ) : ℤ)) = 0) →
      ∀ x ∈ P, Voa.op (pairOPE K p) g M x ∈ P := by
    intro g M hM x hx k'
    have h1 : (pairFlowModule p k).mod.act (M - (pairFlow (R := K) p k).charge g) (Voa.gen (pairOPE K p) g) =
        Voa.op (pairOPE K p) g M :=
      LinearMap.ext fun v => (pairFlowModule_act k g _ v).trans (by rw [sub_add_cancel]; rfl)
    have h2 := Twisting.twistTower_act_towerDiv_of_commute Ds (pairFlowModule p k)
      (n := M - (pairFlow (R := K) p k).charge g) (a := Voa.gen (pairOPE K p) g)
      (fun j => by rw [h1]; exact T.commute_op hM j) (k' + 1) x
    rw [h1] at h2
    exact (congrArg (· ∈ LinearMap.range θ) h2).mp (hR _ _ _ (hx k'))
  -- `w₀ ∈ P`, by induction on the sum of the exponents
  have hw : ∀ t : ℕ, ∀ k' : Fin Ds.length → ℕ, ∑ j, k' j = t →
      towerDiv Ds (pairFlowModule p k) (k' + 1) (Voa.word (pairOPE K p) l₀) ∈ LinearMap.range θ := by
    intro t
    induction t with
    | zero =>
      intro k' hk'
      obtain rfl : k' = 0 := funext fun j => Finset.sum_eq_zero_iff.mp hk' j (Finset.mem_univ _)
      rw [zero_add, ← hθ0]
      exact ⟨_, rfl⟩
    | succ t ih =>
      intro k' hk'
      obtain ⟨j, hj⟩ : ∃ j, 1 ≤ k' j := by
        by_contra h
        have h' : ∀ j, k' j = 0 := fun j => by
          by_contra h''
          exact h ⟨j, Nat.one_le_iff_ne_zero.mpr h''⟩
        rw [Finset.sum_eq_zero fun j _ => h' j] at hk'
        exact absurd hk' (Nat.succ_ne_zero t).symm
      set k'' := k' - Pi.single j 1 with hk''
      have hk1 : k'' + Pi.single j 1 = k' := funext fun i => by
        rw [Pi.add_apply, hk'', Pi.sub_apply, Pi.single_apply]
        split_ifs with h
        · subst h; omega
        · omega
      have hsum : ∑ i, k'' i = t := by
        have h1 : ∑ i, (k'' + Pi.single j 1 : Fin Ds.length → ℕ) i = ∑ i, k'' i + 1 := by
          simp [Finset.sum_add_distrib]
        rw [hk1, hk'] at h1
        omega
      have h1 := ih k'' hsum
      have h2 := Twisting.twistTower_act_towerDiv_of_comm_central Ds (pairFlowModule p k)
        (n := (T.m j : ℤ) - k (T.c j)) (a := Voa.gen (pairOPE K p) (.inl (T.c j)))
        (fun i => if j = i then 1 else 0) (fun i => T.act_inl_mul_towerE j i) (k'' + 1)
        (Voa.word (pairOPE K p) l₀)
      have hD : (pairFlowModule p k).mod.act ((T.m j : ℤ) - k (T.c j)) (Voa.gen (pairOPE K p) (.inl (T.c j)))
          (Voa.word (pairOPE K p) l₀) = 0 := by
        rw [T.act_inl]
        refine pair_op_word_eq_zero (Voa.op_vac _ _ (Int.natCast_nonneg _)) l₀ fun x hx => ?_
        obtain ⟨b, i', rfl, hb, -⟩ := hl.mem x hx
        rw [pair_const_inl_inr, ite_eq_right]
        rintro ⟨-, h⟩
        rw [← h, T.even j] at hb
        exact Parity.noConfusion hb
      rw [hD, Twisting.towerDiv_zero_right, zero_sub, Finset.sum_eq_single j (fun i _ hij => by
        rw [ite_eq_right (fun h => hij h.symm), mul_zero, zero_smul]) (fun h => absurd (Finset.mem_univ j) h),
        ite_eq_left rfl, mul_one, add_right_comm, hk1] at h2
      have hne : (((k'' + 1) j : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by simp)
      have h3 : towerDiv Ds (pairFlowModule p k) (k' + 1) (Voa.word (pairOPE K p) l₀) =
          (-(((k'' + 1) j : ℕ) : K))⁻¹ • (twistTower Ds (pairFlowModule p k)).mod.act ((T.m j : ℤ) - k (T.c j))
            (Voa.gen (pairOPE K p) (.inl (T.c j))) (towerDiv Ds (pairFlowModule p k) (k'' + 1)
              (Voa.word (pairOPE K p) l₀)) := by
        rw [h2, ← neg_smul, inv_smul_smul₀ (neg_ne_zero.mpr hne)]
      rw [h3]
      exact Submodule.smul_mem _ _ (hR _ _ _ h1)
  have hwP : Voa.word (pairOPE K p) l₀ ∈ P := fun k' => hw _ k' rfl
  -- the vacuum: the operators `x_b₍ᵢ₎`, `b` odd, commute with the `e_j`
  have hvac : Voa.vac (pairOPE K p) ∈ P := by
    refine IsOddWord.vac_mem (fun b i hb v hv => hPop (.inl b) i (fun j => ?_) v hv) l₀
      (fun x hx => by obtain ⟨b, i, h, hb, -⟩ := hl.mem x hx; exact ⟨b, i, h, hb⟩) hl.nodup hwP
    rw [pair_const_inl_inr, ite_eq_right]
    rintro ⟨-, h⟩
    rw [h, T.even j] at hb
    exact Parity.noConfusion hb
  have hP : P = ⊤ := Voa.eq_top_of_creation_mem (pairOPE K p) hvac fun g M v hM hv =>
    hPop g M (fun j => (pairOPE K p).const_eq_zero_of_neg _ _ hM (by push_cast; omega)) v hv
  intro z
  obtain ⟨k', x, rfl⟩ := Twisting.exists_towerDiv Ds (pairFlowModule p k) z
  by_cases h : ∀ j, 1 ≤ k' j
  · have hall : ∀ y : Pairs K p, y ∈ P := fun y => hP ▸ Submodule.mem_top
    have h1 : k' = (k' - 1) + 1 := funext fun j => by
      have := h j
      rw [Pi.add_apply, Pi.sub_apply, Pi.one_apply]
      omega
    rw [h1]
    exact hall x (k' - 1)
  · obtain ⟨j, hj⟩ : ∃ j, k' j = 0 := by
      by_contra h'
      exact h fun j => Nat.one_le_iff_ne_zero.mpr fun h'' => h' ⟨j, h''⟩
    rw [Twisting.towerDiv_eq_zero_of_eq_zero Ds _ k' x j hj]
    exact ⟨0, map_zero θ⟩

end IsPairTower

/-- **The tower of twists of the flowed pairs at the even modes is the vacuum module of the pairs.** Let `k_a ≥ 0`,
let the tower invert the modes `y_a₍₋ᵢ₋₁₎` of the even pairs with `i < k_a` (`IsPairTower`), and let `w₀` be the word
of the letters `y_b₍₋ᵢ₋₁₎` of the odd pairs with `i < k_b` (`IsOddWord`). Then there is an isomorphism of modules over
the pairs from the vacuum module to the tower, which maps the vacuum to `e^{-1} w₀`. -/
theorem exists_pairTowerEquiv [Fintype I] (hk : ∀ a, 0 ≤ k a) (T : IsPairTower p k Ds) (hl : IsOddWord p k l₀) :
    ∃ θ : Pairs K p ≃ₗ[K] (twistTower Ds (pairFlowModule p k)).carrier,
      (∀ x (n : ℤ) v, θ (Voa.op (pairOPE K p) x n v) =
        (twistTower Ds (pairFlowModule p k)).mod.act n (Voa.gen (pairOPE K p) x) (θ v)) ∧
      θ (Voa.vac (pairOPE K p)) = towerDiv Ds (pairFlowModule p k) 1 (Voa.word (pairOPE K p) l₀) := by
  -- the vector `e^{-1} w₀` is a vacuum vector
  obtain ⟨θ, hθ0, hθ⟩ := VertexSuperModule.exists_vacuumMap (twistTower Ds (pairFlowModule p k)).mod
    (fun g n hn => T.act_towerDiv_word_eq_zero hk hl g hn)
  -- injective: the kernel is stable under the modes and does not contain the vacuum
  have hinj : Function.Injective θ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    by_contra hv0
    have h := pair_vac_mem_of_stable (S := LinearMap.ker θ) (fun g M w hw => by
      rw [LinearMap.mem_ker, hθ, LinearMap.mem_ker.mp hw, map_zero]) hv hv0
    rw [LinearMap.mem_ker, hθ0] at h
    exact T.towerDiv_word_ne_zero hl h
  exact ⟨LinearEquiv.ofBijective θ ⟨hinj, T.surjective hl hθ hθ0⟩, hθ, hθ0⟩

end PairTower

variable (p) [Fintype I]

/-- **The twist data of the even pairs**: `(y_a, k_a - m)` for the even indices `a` and `1 ≤ m ≤ k_a`. In the module
with the flow the mode `k_a - m` of `y_a` is the unflowed mode `y_a(-m)`. -/
def yData (k : I → ℕ) : List (TwistDatum K (Pairs K p)) :=
  (Finset.univ : Finset {a : I // p a = Parity.even}).toList.flatMap fun (a : {a : I // p a = Parity.even}) =>
    (List.range (k a.1)).map fun i => ⟨Voa.gen (pairOPE K p) (.inr a.1), (k a.1 : ℤ) - ((i + 1 : ℕ) : ℤ),
      proj_gen_y a.2, isAdNilpotent_gen_y a.1⟩

/-- The word `∏_{a odd} ∏_{1 ≤ i ≤ k_a} y_a(-i)` of the odd pairs. -/
def oddYWord (k : I → ℕ) : List ((I ⊕ I) × ℤ) :=
  (Finset.univ : Finset {a : I // p a = Parity.odd}).toList.flatMap fun (a : {a : I // p a = Parity.odd}) =>
    (List.range (k a.1)).map fun i => ((.inr a.1 : I ⊕ I), -((i + 1 : ℕ) : ℤ))

variable {p}

section Keys

variable (p) in
/-- The keys `(a, i)`, `a` even and `i < k_a`, of the twist data of the even pairs, in the order of `yData`. -/
def yKeys (k : I → ℕ) : List ({a : I // p a = Parity.even} × ℕ) :=
  (Finset.univ : Finset {a : I // p a = Parity.even}).toList.flatMap fun a => (List.range (k a.1)).map fun i => (a, i)

variable (k : I → ℕ)

/-- The twist data of the even pairs are given by their keys. -/
theorem yData_eq_map : yData p k = (yKeys p k).map fun x : {a : I // p a = Parity.even} × ℕ =>
    (⟨Voa.gen (pairOPE K p) (.inr x.1.1),
    (k x.1.1 : ℤ) - ((x.2 + 1 : ℕ) : ℤ), proj_gen_y x.1.2, isAdNilpotent_gen_y x.1.1⟩ : TwistDatum K (Pairs K p)) := by
  simp only [yData, yKeys, List.map_flatMap, List.map_map, Function.comp_def]

omit [DecidableEq I] in
/-- The keys are the pairs `(a, i)` with `i < k_a`. -/
theorem mem_yKeys {x : {a : I // p a = Parity.even} × ℕ} : x ∈ yKeys p k ↔ x.2 < k x.1.1 := by
  simp only [yKeys, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and, List.mem_map, List.mem_range]
  exact ⟨fun ⟨a, i, hi, h⟩ => h ▸ hi, fun h => ⟨x.1, x.2, h, rfl⟩⟩

omit [DecidableEq I] in
/-- No key occurs twice. -/
theorem nodup_yKeys : (yKeys p k).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun a _ => (List.nodup_range).map fun i i' h => (Prod.ext_iff.mp h).2,
    (Finset.nodup_toList _).imp fun {a a'} hne => ?_⟩
  simp only [Function.onFun, List.disjoint_left, List.mem_map, List.mem_range]
  rintro _ ⟨i, -, rfl⟩ ⟨i', -, h⟩
  exact hne (Prod.ext_iff.mp h).1.symm

/-- The numbers of keys and of twist data agree. -/
theorem length_yKeys : (yKeys p k).length = (yData (K := K) p k).length := by
  rw [yData_eq_map, List.length_map]

/-- The key of the twist datum at the position `j` of `yData`. -/
def yKey (j : Fin (yData (K := K) p k).length) : {a : I // p a = Parity.even} × ℕ :=
  (yKeys p k)[j.1]'((length_yKeys (K := K) k).symm ▸ j.2)

/-- The twist datum at the position `j` is given by its key. -/
theorem yData_get (j : Fin (yData (K := K) p k).length) : (yData p k).get j =
    (⟨Voa.gen (pairOPE K p) (.inr (yKey k j).1.1), (k (yKey k j).1.1 : ℤ) - (((yKey k j).2 + 1 : ℕ) : ℤ),
      proj_gen_y (yKey k j).1.2, isAdNilpotent_gen_y _⟩ : TwistDatum K (Pairs K p)) := by
  rw [List.get_eq_getElem]
  exact (List.getElem_of_eq (yData_eq_map k) j.2).trans (List.getElem_map _)

/-- **The twist data of the even pairs form a tower of twists at the even creation modes.** -/
def yTower : IsPairTower p (fun a => (k a : ℤ)) (yData (K := K) p k) where
  c j := (yKey k j).1.1
  m j := (yKey k j).2
  even j := (yKey k j).1.2
  lt j := by exact_mod_cast (mem_yKeys k).mp (List.getElem_mem _)
  op j := by
    show (pairFlowModule p _).mod.act ((yData p k).get j).P ((yData p k).get j).u = _
    rw [yData_get]
    refine LinearMap.ext fun v => (pairFlowModule_act _ _ _ v).trans ?_
    exact congrArg (fun n => Voa.op (pairOPE K p) _ n v) (by
      change (k _ : ℤ) - ((_ + 1 : ℕ) : ℤ) + -(k _ : ℤ) = _
      ring)
  inj j j' h := by
    have h1 : yKey k j = yKey k j' := Prod.ext (Subtype.ext (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2
    exact Fin.ext ((nodup_yKeys k).getElem_inj_iff.mp h1)
  surj a ha i hi := by
    obtain ⟨n, hn, h⟩ := List.mem_iff_getElem.mp ((mem_yKeys k (x := (⟨a, ha⟩, i))).mpr (by exact_mod_cast hi))
    exact ⟨⟨n, length_yKeys (K := K) k ▸ hn⟩, by simp only [yKey, h], by simp only [yKey, h]⟩

omit [DecidableEq I] in
/-- **The word of the odd pairs** `oddYWord` has the letters `y_b₍₋ᵢ₋₁₎`, `b` odd, `i < k_b`, each once. -/
theorem isOddWord_oddYWord : IsOddWord p (fun a => (k a : ℤ)) (oddYWord p k) where
  mem x hx := by
    simp only [oddYWord, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and, List.mem_map,
      List.mem_range] at hx
    obtain ⟨b, i, hi, rfl⟩ := hx
    exact ⟨b.1, i, rfl, b.2, by exact_mod_cast hi⟩
  nodup := by
    refine List.nodup_flatMap.mpr ⟨fun a _ => (List.nodup_range).map fun i i' h => ?_,
      (Finset.nodup_toList _).imp fun {a a'} hne => ?_⟩
    · have h1 := (Prod.ext_iff.mp h).2
      simp only [neg_inj, Nat.cast_inj, Nat.add_right_cancel_iff] at h1
      exact h1
    · simp only [Function.onFun, List.disjoint_left, List.mem_map, List.mem_range]
      rintro _ ⟨i, -, rfl⟩ ⟨i', -, h⟩
      exact hne (Subtype.ext (Sum.inr_injective (Prod.ext_iff.mp h).1).symm)
  all b hb i hi := by
    simp only [oddYWord, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and, List.mem_map,
      List.mem_range]
    exact ⟨⟨b, hb⟩, i, by exact_mod_cast hi, rfl⟩

end Keys

/-- **The twist of the flowed bosons, one step**: the twist of the vacuum module of the even pairs, flowed with the
charge one at `a₀`, at the mode `y_{a₀}(-1)` (the flowed mode `0`) is the vacuum module. -/
theorem exists_bosonFlowEquiv_one (hp : ∀ a, p a = Parity.even) (a₀ : I) :
    ∃ θ : Pairs K p ≃ₗ[K] Twisting.Tw (((pairFlow (R := K) p (Pi.single a₀ 1)).module
        (VertexSuperModule.adjoint K (Pairs K p))).act 0 (Voa.gen (pairOPE K p) (.inr a₀))),
      ∀ x (n : ℤ) v, θ (Voa.op (pairOPE K p) x n v) =
        (Twisting.twistModule ((pairFlow (R := K) p (Pi.single a₀ 1)).module
          (VertexSuperModule.adjoint K (Pairs K p))) (proj_gen_y (hp a₀)) 0 (isAdNilpotent_gen_y a₀)).act n
            (Voa.gen (pairOPE K p) x) (θ v) := by
  -- the tower with the single datum `(y_{a₀}, 0)`
  let d : TwistDatum K (Pairs K p) := ⟨Voa.gen (pairOPE K p) (.inr a₀), 0, proj_gen_y (hp a₀), isAdNilpotent_gen_y a₀⟩
  have T : IsPairTower p (Pi.single a₀ 1) [d] :=
    { c := fun _ => a₀
      m := fun _ => 0
      even := fun _ => hp a₀
      lt := fun _ => by rw [Pi.single_eq_same]; norm_num
      op := fun j => by
        obtain ⟨_ | j, hj⟩ := j
        · refine LinearMap.ext fun v => (pairFlowModule_act _ _ _ v).trans ?_
          exact congrArg (fun n => Voa.op (pairOPE K p) _ n v) (by
            change (0 : ℤ) + -((Pi.single a₀ (1 : ℤ) : I → ℤ) a₀) = _
            rw [Pi.single_eq_same]
            rfl)
        · exact absurd hj (by simp)
      inj := fun i j _ => Fin.ext (by have := i.2; have := j.2; simp only [List.length_singleton] at *; omega)
      surj := fun a _ i hi => by
        by_cases h : a = a₀
        · subst h
          rw [Pi.single_eq_same] at hi
          exact ⟨⟨0, by simp⟩, rfl, by omega⟩
        · rw [Pi.single_eq_of_ne h] at hi
          omega }
  have hl : IsOddWord p (Pi.single a₀ 1) [] :=
    ⟨fun _ h => absurd h List.not_mem_nil, List.nodup_nil, fun b hb => absurd (hp b) (by
      rw [hb]
      exact fun h => Parity.noConfusion h)⟩
  obtain ⟨θ, hθ, -⟩ := exists_pairTowerEquiv (fun a => by
    rw [Pi.single_apply]
    split_ifs <;> norm_num) T hl
  exact ⟨θ, hθ⟩

/-- **The twist of the flowed bosons**: for even pairs the tower of twists of the flowed vacuum module at the modes
`y_a(-m)`, `1 ≤ m ≤ k_a`, is isomorphic to the vacuum module, as a module over the pairs. The vacuum goes to the class
of `∏ y_a(-m)^{-1} |0⟩`. -/
theorem exists_bosonFlowEquiv (hp : ∀ a, p a = Parity.even) (k : I → ℕ) :
    ∃ θ : Pairs K p ≃ₗ[K] (twistTower (yData p k) (pairFlowModule p fun a => (k a : ℤ))).carrier,
      (∀ x (n : ℤ) v, θ (Voa.op (pairOPE K p) x n v) =
        (twistTower (yData p k) (pairFlowModule p fun a => (k a : ℤ))).mod.act n (Voa.gen (pairOPE K p) x) (θ v)) ∧
      θ (Voa.vac (pairOPE K p)) =
        towerDiv (yData p k) (pairFlowModule p fun a => (k a : ℤ)) 1 (Voa.vac (pairOPE K p)) := by
  have hl : IsOddWord p (fun a => (k a : ℤ)) [] :=
    ⟨fun _ h => absurd h List.not_mem_nil, List.nodup_nil, fun b hb => absurd (hp b) (by
      rw [hb]
      exact fun h => Parity.noConfusion h)⟩
  exact exists_pairTowerEquiv (fun a => Int.natCast_nonneg _) (yTower (K := K) k) hl

/-- **The twist of the flowed pairs of all parities**: the even pairs are twisted, the odd pairs are flowed as in
`exists_pairFlowEquiv`. The vacuum goes to a nonzero multiple of the class of
`∏ y_a(-m)^{-1} ∏_{a odd} ∏_{1 ≤ i ≤ k_a} y_a(-i) |0⟩`. -/
theorem exists_pairFlowEquiv_mixed (k : I → ℕ) :
    ∃ θ : Pairs K p ≃ₗ[K] (twistTower (yData p k) (pairFlowModule p fun a => (k a : ℤ))).carrier,
      (∀ x (n : ℤ) v, θ (Voa.op (pairOPE K p) x n v) =
        (twistTower (yData p k) (pairFlowModule p fun a => (k a : ℤ))).mod.act n (Voa.gen (pairOPE K p) x) (θ v)) ∧
      ∃ c : K, c ≠ 0 ∧ θ (Voa.vac (pairOPE K p)) = c • towerDiv (yData p k) (pairFlowModule p fun a => (k a : ℤ)) 1
        (Voa.word (pairOPE K p) (oddYWord p k)) := by
  obtain ⟨θ, hθ, hθ0⟩ :=
    exists_pairTowerEquiv (fun a => Int.natCast_nonneg _) (yTower (K := K) k) (isOddWord_oddYWord k)
  exact ⟨θ, hθ, 1, one_ne_zero, by rw [one_smul]; exact hθ0⟩

end W1Infinity.BRST
