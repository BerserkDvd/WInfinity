module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistBasis
public import W1Infinity.BRST.SpectralFlow.CornerFlowLines
public import W1Infinity.BRST.LineOperators.CornerFields
public import W1Infinity.Boxes.BiCuts

import W1Infinity.BRST.Representations.GlCut
import W1Infinity.BRST.LineOperators.Columns.PlainCharge
import W1Infinity.BRST.Twisting.BosonFlow

/-!
# The lowest vector of the modules with the twist, and the diagonal labels

Let `q = 0`, `g` a flow with `IsFlowShape q g`, `α = g q`, and `ρ` a representation of contravariant type `l` with a
finite basis. A vector `t₀ ∈ ρ` is a top vector (`IsTwistTop`) if it is annihilated by every `E_xy` with `x` before `y`
in the order `I < r₀ < r₁ < ⋯ < r_{n-1}` and not both in `I`. Then

    w₀[t] = ∏_{a ∈ I odd} ∏_{d=1}^{α} Ê_{a,r₀}(-d) · ∏_{u, m} e_{u,m}^{-1} · t       (`lowestTwist`)

is a vector of `T(A)`, the class of the closed vector `∏ Ê_{a,r₀}(-d) · t` divided once by every `e_{u,m}`; for
irrational `Ψ` and `t ≠ 0` it is not zero. It is called the lowest vector because for the diagonal labels these vectors
are the components of an element of the line space of the conformal weight `h_Λ` of the legs, and the line space has
no element of a smaller conformal weight (`twistLineWeight_eq_bot`, `modeL_zero_twistLineWeight`); the theorem for the
diagonal labels takes this element as its vector of the lowest weight (`isPlanePartitionModule_twistLine_diag`).

* `IsTwistDiagonal`: **the diagonal labels** `m = innerPart l n 0`, `l` without its first `n` rows.
* `isTight_twist_iff`, `isTight_one_one`, `isTight_diag_iff`: tightness of the box `(L, M, N)` for the third labels
  with `N - M` columns, and for diagonal labels.
* `rowLen_le_of_diag`: for diagonal labels no step of the induction has missing boxes (`m_α ≤ l_{n-1}`).
* `not_isFlowLabel_of_diag`: for `0 < M < N`, `L ≥ 1`, a third label with exactly `N - M` columns and diagonal labels
  with a tight box, none of the conditions `IsFlowLabel` holds under which the library realizes a module of plane
  partitions by a reduction without the twist, directly or through triality.
* `exists_twistTopMap`, `exists_twistTopMap_weight`: **for `σ` of contravariant type `innerPart l n 0` there is a
  nonzero equivariant map `f` from `σ` to the top vectors of `ρ`**, for the matrix units of `𝔤𝔩(M|L)`. Its values have
  the weight `-l_{n-1-c}` for `E_{r_c r_c}`, where `l_r` is the length of the row `r` of `l`.
* `lowestTwist`, `lowestTwist_ne_zero`: **the lowest vector** `w₀[t]` of a top vector `t`, by the formula above; for
  irrational `Ψ` and `t ≠ 0` it is not zero.

The modes of the currents on `w₀[t]` and its line weight are in `TwistLowest`.

*Proof.* The map `f` is `v ↦ v₁ ⊗ v` for the cut `ρ₁ ⊗ σ → ρ` (`IsContravariant.exists_isCut`), where `v₁` is a lowest
vector of the representation `ρ₁` of `𝔤𝔩(n)` of contravariant type `outerPart l n 0` for the order `n - 1, …, 0`; its
weight is minus the reading of `outerPart l n 0` along this order. The vector `∏ Ê_{a,r₀}(-d) · t` is closed, since the
letters of `𝔟` are closed and so are the letters of a top vector (`letterMap_mem_closedFlow`, `lowestClosed_mem`).

`w₀[t] ≠ 0`: `A` is free over the polynomials in the operators `e_j` of the twist, on vectors `b_i`
(`exists_flowBasis_towerPow`), and `T(A)` has the basis `e^{-(k+1)} b_i`. If `w₀[t] = 0`, the closed vector lies in the
span of the images of the letters of the twist (`lowestClosed_mem_of_lowestTwist_eq_zero`). This is false
(`lowestClosed_not_mem`): in an order of the letters in which the letters of the twist come first, the normal words
of the closed vector contain no letter of the twist, and the images of the letters of the twist are spanned by normal
words that contain one.
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE Hook

/-! ### Tightness and the diagonal labels -/

section Labels

variable {L M N : ℕ} {ν l m : YoungDiagram}

/-- **Tightness for the third labels with `N - M` columns.** Let `0 < M < N`, and let `ν` have at most `N - M` columns.
The box `(L, M, N)` is tight for the legs `(ν, l, mᵗ)` if and only if it lies outside of the legs, and `L = 0`, or
`(N - 1, L - 1)` is a cell of `l`, or `(M - 1, L - 1)` is a cell of `m`. -/
theorem isTight_twist_iff (hM : 0 < M) (h : M < N) (hν : (0, N - M) ∉ ν) :
    IsTight ![ν, l, m.transpose] ![L, M, N] ↔
      ((N, L) ∉ l ∧ (M, L) ∉ m) ∧ (L = 0 ∨ (N - 1, L - 1) ∈ l ∨ (M - 1, L - 1) ∈ m) := by
  -- the cells `(M, N)` and `(M - 1, N - 1)` lie to the right of the cell `(0, N - M)`
  have h1 : (M, N) ∉ ν := fun hc => hν (ν.up_left_mem (Nat.zero_le _) (Nat.sub_le N M) hc)
  have h2 : (M - 1, N - 1) ∉ ν := fun hc => hν (ν.up_left_mem (Nat.zero_le _) (by omega) hc)
  rw [isTight_threeLegs_iff]
  constructor
  · rintro ⟨⟨-, hl, hm⟩, h0 | h0 | h0 | h0 | h0 | h0⟩
    · exact ⟨⟨hl, hm⟩, Or.inl h0⟩
    · exact absurd h0 (by omega)
    · exact absurd h0 (by omega)
    · exact absurd h0 h2
    · exact ⟨⟨hl, hm⟩, Or.inr (Or.inl h0)⟩
    · exact ⟨⟨hl, hm⟩, Or.inr (Or.inr h0)⟩
  · rintro ⟨⟨hl, hm⟩, h0 | h0 | h0⟩
    · exact ⟨⟨h1, hl, hm⟩, Or.inl h0⟩
    · exact ⟨⟨h1, hl, hm⟩, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h0))))⟩
    · exact ⟨⟨h1, hl, hm⟩, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h0))))⟩

/-- **For `L = M = 1` every such box is tight** if `m` is not empty, for example for `Y_{1,1,2}[Ψ]` and
`ν = l = m = (1)`. -/
theorem isTight_one_one (hN : 1 < N) (hν : (0, N - 1) ∉ ν) (hl : (N, 1) ∉ l) (hm : (1, 1) ∉ m)
    (h0 : (0, 0) ∈ m) : IsTight ![ν, l, m.transpose] ![1, 1, N] :=
  (isTight_twist_iff one_pos hN hν).2 ⟨⟨hl, hm⟩, Or.inr (Or.inr h0)⟩

/-- **Diagonal labels**: `m` is the Young diagram `l` without its first `N - M` rows. -/
def IsTwistDiagonal (M N : ℕ) (l m : YoungDiagram) : Prop := m = innerPart l (N - M) 0

/-- **Tightness for diagonal labels.** Let `0 < M < N`, let `ν` have at most `N - M` columns, and let `m` be `l`
without its first `N - M` rows. The box `(L, M, N)` is tight if and only if `(N, L)` is not a cell of `l`, and `L = 0`
or `(N - 1, L - 1)` is a cell of `l`. -/
theorem isTight_diag_iff (hM : 0 < M) (h : M < N) (hν : (0, N - M) ∉ ν) (hd : IsTwistDiagonal M N l m) :
    IsTight ![ν, l, m.transpose] ![L, M, N] ↔ (N, L) ∉ l ∧ (L = 0 ∨ (N - 1, L - 1) ∈ l) := by
  subst hd
  -- the two cells of `m` that enter the condition are cells of `l`, `N - M` rows lower
  have e1 : (M, L) ∈ innerPart l (N - M) 0 ↔ (N, L) ∈ l := by
    rw [mem_innerPart, add_zero, show M + (N - M) = N by omega]
  have e2 : (M - 1, L - 1) ∈ innerPart l (N - M) 0 ↔ (N - 1, L - 1) ∈ l := by
    rw [mem_innerPart, add_zero, show M - 1 + (N - M) = N - 1 by omega]
  rw [isTight_twist_iff hM h hν, e1, e2]
  tauto

/-- **No missing boxes for diagonal labels**: every row of `m` is at most as long as the row `N - M - 1` of `l`. -/
theorem rowLen_le_of_diag (hd : IsTwistDiagonal M N l m) (i : ℕ) : m.rowLen i ≤ l.rowLen (N - M - 1) := by
  subst hd
  rw [rowLen_innerPart, Nat.sub_zero]
  exact l.rowLen_anti _ _ (by omega)

/-- **For diagonal labels with a tight box the reductions without the twist do not apply.** Let `0 < M < N`, `L ≥ 1`,
let `ν` have at least `N - M` columns, and let `m` be `l` without its first `N - M` rows, where `(N - 1, L - 1)`
is a cell of `l`. Then none of the conditions `IsFlowLabel M N ν`, `IsFlowLabel L N lᵗ`, `IsFlowLabel M L m` holds,
under which a reduction without the twist gives the module of plane partitions (directly or through triality). -/
theorem not_isFlowLabel_of_diag (hM : 0 < M) (h : M < N) (hL : 0 < L) (hν : (0, N - M - 1) ∈ ν)
    (hd : IsTwistDiagonal M N l m) (hl : (N - 1, L - 1) ∈ l) :
    ¬IsFlowLabel M N ν ∧ ¬IsFlowLabel L N l.transpose ∧ ¬IsFlowLabel M L m := by
  subst hd
  -- the cell `(M - 1, L - 1)` of `m` comes from the cell `(N - 1, L - 1)` of `l`
  have hm : (M - 1, L - 1) ∈ innerPart l (N - M) 0 := by
    rw [mem_innerPart, add_zero, show M - 1 + (N - M) = N - 1 by omega]
    exact hl
  have hlt : (L - 1, N - 1) ∈ l.transpose := YoungDiagram.mem_transpose.mpr hl
  refine ⟨?_, ?_, ?_⟩
  · rintro (⟨-, h1 | ⟨h1, -⟩⟩ | ⟨h1, -⟩ | ⟨h1, -⟩)
    · exact h1 hν
    · omega
    · omega
    · omega
  · rintro (⟨h1, h2 | ⟨h2, -⟩⟩ | ⟨h1, h2 | ⟨h2, -⟩⟩ | ⟨-, h2⟩)
    · exact h2 (l.transpose.up_left_mem (Nat.zero_le _) (by omega) hlt)
    · omega
    · exact h2 (l.transpose.up_left_mem (by omega) (Nat.zero_le _) hlt)
    · omega
    · rw [h2] at hlt
      exact YoungDiagram.notMem_bot _ hlt
  · rintro (⟨h1, h2 | ⟨h2, -⟩⟩ | ⟨h1, h2 | ⟨h2, -⟩⟩ | ⟨-, h2⟩)
    · exact h2 ((innerPart l (N - M) 0).up_left_mem (Nat.zero_le _) (by omega) hm)
    · omega
    · exact h2 ((innerPart l (N - M) 0).up_left_mem (by omega) (Nat.zero_le _) hm)
    · omega
    · rw [h2] at hm
      exact YoungDiagram.notMem_bot _ hm

end Labels

/-! ### The top vectors -/

namespace GlRep

variable {K : Type*} [Field K] {I₁ J₁ : Type*} [DecidableEq I₁] {p₁ : I₁ → Parity}

/-- **In an irreducible representation with even indices all basis vectors have the same parity**: the matrix units
preserve the parity, so the span of the basis vectors of one parity is invariant. -/
theorem IsIrreducible.par_eq (hp : ∀ i, p₁ i = Parity.even) {ρ₁ : GlRep K p₁ J₁} (h : ρ₁.IsIrreducible)
    (j j' : J₁) : ρ₁.par j = ρ₁.par j' := by
  let S : Submodule K (J₁ →₀ K) := Finsupp.supported K K {i | ρ₁.par i = ρ₁.par j'}
  have hS : ρ₁.IsInvariant S := fun x u hu => by
    refine (Finsupp.mem_supported K _).mpr fun i hi => ?_
    obtain ⟨k, hk, h1⟩ := ρ₁.exists_of_op_apply_ne_zero (Finsupp.mem_support_iff.mp hi)
    have h2 := ρ₁.act_par x k i (Finsupp.mem_support_iff.mpr h1)
    rw [hp, hp, Parity.add_self, Parity.even_add] at h2
    have h3 : ρ₁.par k = ρ₁.par j' := (Finsupp.mem_supported K _).mp hu (Finsupp.mem_support_iff.mpr hk)
    exact h2.trans h3
  rcases h.2 S hS with h1 | h1
  · have h2 : Finsupp.single j' (1 : K) ∈ S :=
      (Finsupp.mem_supported K _).mpr fun i hi => by
        obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset (Finset.mem_coe.mp hi))
        rfl
    rw [h1, Submodule.mem_bot] at h2
    exact absurd h2 (Finsupp.single_ne_zero.mpr one_ne_zero)
  · have h2 : Finsupp.single j (1 : K) ∈ S := h1 ▸ Submodule.mem_top
    exact (Finsupp.mem_supported K _).mp h2 (Finsupp.mem_support_iff.mpr (by simp))

end GlRep

/-! ### The first piece of a tower of twists -/

namespace Twisting

open W1Infinity.VOA VertexSuperAlgebra

/-- **The monomials `e^k x`, `k ≠ 0`, vanish in the first piece of the tower**: if the operators `e_j` of the data
commute on `X`, then `e^{-(1,…,1)} (e^k x) = 0` for every `k ≠ 0`, because `[e x/e] = [x/1] = 0`. -/
theorem towerDiv_one_towerPow_eq_zero {K V : Type*} [Field K] [Algebra ℚ K] [AddCommGroup V] [Module K V]
    [VertexSuperAlgebra K V] : ∀ (Ds : List (TwistDatum K V)) (X : BundledSignedModule K V),
      (∀ i j, Commute (towerE Ds X i) (towerE Ds X j)) → ∀ (k : Fin Ds.length → ℕ), k ≠ 0 → ∀ x : X.carrier,
        towerDiv Ds X 1 (towerPow Ds X k x) = 0
  | [], _, _, k, hk, _ => absurd (funext fun j => j.elim0) hk
  | d :: Ds, X, hcomm, k, hk, x => by
    rw [towerPow_cons, mul_apply_eq_comp, towerDiv_cons]
    by_cases h0 : k ⟨0, Nat.succ_pos _⟩ = 0
    · -- the first exponent is zero: the other operators act on the numerators of the first step
      have hk' : (fun j : Fin Ds.length => k j.succ) ≠ 0 := fun h => hk (funext fun j => by
        refine Fin.cases ?_ (fun j => ?_) j
        · exact h0
        · exact congrFun h j)
      have hc : ∀ j, Commute (X.mod.act d.P d.u) (towerE Ds X j) := fun j => hcomm ⟨0, Nat.succ_pos _⟩ j.succ
      rw [h0, pow_zero, one_apply_eq_self, ← towerPow_twistStepDiv d Ds X hc]
      exact towerDiv_one_towerPow_eq_zero Ds (twistStep d X)
        (fun i j => commute_towerE_twistStep d Ds X (hcomm i.succ j.succ)) _ hk' _
    · -- the first exponent is positive: the class of `e^{k₀} y / e` is zero
      have h1 : twistStepDiv d X 1 ((X.mod.act d.P d.u ^ k ⟨0, Nat.succ_pos _⟩)
          (towerPow Ds X (fun j => k j.succ) x)) = 0 := by
        change twDiv _ _ 1 = 0
        rw [twDiv_pow_apply, ite_eq_right (by omega)]
      refine (congrArg (towerDiv Ds (twistStep d X) (fun j => (1 : Fin (d :: Ds).length → ℕ) j.succ)) h1).trans ?_
      exact (towerDivLin Ds (twistStep d X) _).map_zero

section Ore

variable {K V : Type*} [Field K] [Algebra ℚ K] [AddCommGroup V] [Module K V] [VertexSuperAlgebra K V]

/-- **The operator `e_j` cancels one denominator `e_j`**: `e^{-(k + δ_j)} (e_j x) = e^{-k} x`, when the operators of
the data commute. -/
theorem towerDiv_add_single_towerE : ∀ (Ds : List (TwistDatum K V)) (X : BundledSignedModule K V),
    (∀ i j, Commute (towerE Ds X i) (towerE Ds X j)) → ∀ (k : Fin Ds.length → ℕ) (j : Fin Ds.length)
      (x : X.carrier), towerDiv Ds X (k + Pi.single j 1) (towerE Ds X j x) = towerDiv Ds X k x
  | [], _, _, _, j, _ => j.elim0
  | d :: Ds, X, hc, k, ⟨0, h0⟩, x => by
    rw [towerDiv_cons, towerDiv_cons]
    have e1 : (fun j : Fin Ds.length =>
        (k + Pi.single (⟨0, h0⟩ : Fin (d :: Ds).length) 1 : Fin (d :: Ds).length → ℕ) j.succ) =
        fun j => k j.succ := funext fun j => by
      rw [Pi.add_apply, Pi.single_apply, ite_eq_right (fun h => by simp [Fin.ext_iff] at h), add_zero]
    have e2 : (k + Pi.single (⟨0, h0⟩ : Fin (d :: Ds).length) 1 : Fin (d :: Ds).length → ℕ) ⟨0, Nat.succ_pos _⟩ =
        k ⟨0, Nat.succ_pos _⟩ + 1 := by
      rw [Pi.add_apply, Pi.single_apply, ite_eq_left rfl]
    rw [e1, e2]
    congr 1
    have h := twDiv_pow_apply (e := X.mod.act d.P d.u) x 1 (k ⟨0, Nat.succ_pos _⟩ + 1)
    rw [pow_one, Nat.add_sub_cancel] at h
    change twDiv _ ((X.mod.act d.P d.u) x) (k ⟨0, Nat.succ_pos _⟩ + 1) = twDiv _ x (k ⟨0, Nat.succ_pos _⟩)
    rw [h]
    split_ifs with h1
    · rfl
    · rw [show k ⟨0, Nat.succ_pos _⟩ = 0 by omega, twDiv_zero]
  | d :: Ds, X, hc, k, ⟨i + 1, hi⟩, x => by
    rw [towerDiv_cons, towerDiv_cons]
    have e1 : (fun j : Fin Ds.length =>
        (k + Pi.single (⟨i + 1, hi⟩ : Fin (d :: Ds).length) 1 : Fin (d :: Ds).length → ℕ) j.succ) =
        (fun j => k j.succ) + Pi.single ⟨i, Nat.lt_of_succ_lt_succ hi⟩ 1 := funext fun j => by
      rw [Pi.add_apply, Pi.add_apply, Pi.single_apply, Pi.single_apply]
      congr 1
      refine if_congr ⟨fun h => Fin.ext ?_, fun h => Fin.ext ?_⟩ rfl rfl
      · have := congrArg Fin.val h
        simp only [Fin.val_succ] at this
        simp only
        omega
      · rw [Fin.val_succ, h]
    have e2 : (k + Pi.single (⟨i + 1, hi⟩ : Fin (d :: Ds).length) 1 : Fin (d :: Ds).length → ℕ)
        ⟨0, Nat.succ_pos _⟩ = k ⟨0, Nat.succ_pos _⟩ := by
      rw [Pi.add_apply, Pi.single_apply, ite_eq_right (fun h => by simp [Fin.ext_iff] at h), add_zero]
    rw [e1, e2]
    have h3 : twistStepDiv d X (k ⟨0, Nat.succ_pos _⟩) (towerE (d :: Ds) X ⟨i + 1, hi⟩ x) =
        towerE Ds (twistStep d X) ⟨i, Nat.lt_of_succ_lt_succ hi⟩ (twistStepDiv d X (k ⟨0, Nat.succ_pos _⟩) x) := by
      change twistStepDiv d X _ (X.mod.act (Ds.get ⟨i, Nat.lt_of_succ_lt_succ hi⟩).P
        (Ds.get ⟨i, Nat.lt_of_succ_lt_succ hi⟩).u x) = (twistStep d X).mod.act (Ds.get ⟨i, Nat.lt_of_succ_lt_succ hi⟩).P
          (Ds.get ⟨i, Nat.lt_of_succ_lt_succ hi⟩).u (twistStepDiv d X _ x)
      rw [twistStep_act, twistStepAct_twistStepDiv_of_commute d X
        (actAdNil X.mod d.even d.P d.nil (Ds.get ⟨i, Nat.lt_of_succ_lt_succ hi⟩).P
          (Ds.get ⟨i, Nat.lt_of_succ_lt_succ hi⟩).u) (hc ⟨0, Nat.succ_pos _⟩ ⟨i + 1, hi⟩)]
      rfl
    rw [h3]
    exact towerDiv_add_single_towerE Ds (twistStep d X)
      (fun i' j' => commute_towerE_twistStep d Ds X (hc i'.succ j'.succ)) _ _ _

/-- **The Ore formula along the tower, to the first order.** If the double commutators `[e_i, [e_j, a₍ₙ₎]]` vanish on
`X`, then `a₍ₙ₎ (e^{-k} x) = e^{-k} (a₍ₙ₎ x) + ∑_j k_j e^{-(k + δ_j)} ([e_j, a₍ₙ₎] x)`. -/
theorem twistTower_act_towerDiv_of_adOp : ∀ (Ds : List (TwistDatum K V)) (X : BundledSignedModule K V) (n : ℤ)
    (a : V), (∀ i j, adOp (towerE Ds X i) (adOp (towerE Ds X j) (X.mod.act n a)) = 0) →
    ∀ (k : Fin Ds.length → ℕ) (x : X.carrier), (twistTower Ds X).mod.act n a (towerDiv Ds X k x) =
      towerDiv Ds X k (X.mod.act n a x) +
        ∑ j, (k j : K) • towerDiv Ds X (k + Pi.single j 1) (adOp (towerE Ds X j) (X.mod.act n a) x)
  | [], X, n, a, _, k, x => by
    exact (add_zero _).symm.trans (congrArg _ (Finset.sum_eq_zero fun j _ => j.elim0).symm)
  | d :: Ds, X, n, a, h, k, x => by
    -- the operators of the first step are the extensions of those of `X`
    have hE : ∀ j : Fin Ds.length, towerE Ds (twistStep d X) j =
        twistStepAct d X (actAdNil X.mod d.even d.P d.nil (Ds.get j).P (Ds.get j).u) := fun j =>
      twistStep_act d X _ _
    have hA : (twistStep d X).mod.act n a = twistStepAct d X (actAdNil X.mod d.even d.P d.nil n a) :=
      twistStep_act d X n a
    have hAd : ∀ j : Fin Ds.length, adOp (towerE Ds (twistStep d X) j) ((twistStep d X).mod.act n a) =
        twistStepAct d X (actAdNil X.mod d.even d.P d.nil (Ds.get j).P (Ds.get j).u *
          actAdNil X.mod d.even d.P d.nil n a - actAdNil X.mod d.even d.P d.nil n a *
            actAdNil X.mod d.even d.P d.nil (Ds.get j).P (Ds.get j).u) := fun j => by
      rw [hE, hA, adOp_apply, map_sub, map_mul, map_mul]
    -- the hypothesis for the rest of the tower
    have h' : ∀ i j, adOp (towerE Ds (twistStep d X) i) (adOp (towerE Ds (twistStep d X) j)
        ((twistStep d X).mod.act n a)) = 0 := fun i j => by
      rw [hAd, hE, adOp_apply, ← map_mul, ← map_mul, ← map_sub, ← map_zero (twistStepAct d X)]
      congr 1
      apply Subtype.ext
      have h1 := h i.succ j.succ
      rw [adOp_apply, adOp_apply] at h1
      exact h1
    change (twistTower Ds (twistStep d X)).mod.act n a (towerDiv Ds (twistStep d X) (fun j => k j.succ)
      (twistStepDiv d X (k ⟨0, Nat.succ_pos _⟩) x)) = _
    rw [twistTower_act_towerDiv_of_adOp Ds (twistStep d X) n a h' _ _]
    -- the first step: `a₍ₙ₎ [x/e^K] = [a₍ₙ₎x/e^K] + K [(ad e)(a₍ₙ₎) x/e^{K+1}]`
    have h2 : (twistStep d X).mod.act n a (twistStepDiv d X (k ⟨0, Nat.succ_pos _⟩) x) =
        twistStepDiv d X (k ⟨0, Nat.succ_pos _⟩) (X.mod.act n a x) + (k ⟨0, Nat.succ_pos _⟩ : K) •
          twistStepDiv d X (k ⟨0, Nat.succ_pos _⟩ + 1) (adOp (X.mod.act d.P d.u) (X.mod.act n a) x) := by
      have hN : (adOp (X.mod.act d.P d.u) ^ 2) ((actAdNil X.mod d.even d.P d.nil n a : adNil _) :
          Module.End K X.carrier) = 0 := by
        rw [pow_two, mul_apply_eq_comp]
        exact h ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩
      rw [hA, twistStepAct_twistStepDiv d X _ hN, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
        one_apply_eq_self, Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, one_smul]
      congr 2
      rw [Nat.add_sub_cancel, Nat.choose_one_right]
    -- the other steps: `(ad e_j)(a₍ₙ₎)` commutes with `e`
    have h3 : ∀ j : Fin Ds.length, adOp (towerE Ds (twistStep d X) j) ((twistStep d X).mod.act n a)
        (twistStepDiv d X (k ⟨0, Nat.succ_pos _⟩) x) = twistStepDiv d X (k ⟨0, Nat.succ_pos _⟩)
          (adOp (towerE (d :: Ds) X j.succ) (X.mod.act n a) x) := fun j => by
      have hc : Commute (X.mod.act d.P d.u) (adOp (towerE (d :: Ds) X j.succ) (X.mod.act n a)) := by
        have h1 := h ⟨0, Nat.succ_pos _⟩ j.succ
        rw [adOp_apply, sub_eq_zero] at h1
        exact h1
      rw [hAd]
      exact twistStepAct_twistStepDiv_of_commute d X _ hc _ _
    have hsum := Fin.sum_univ_succ (n := Ds.length) fun j : Fin (d :: Ds).length => (k j : K) •
      towerDiv (d :: Ds) X (k + Pi.single j 1) (adOp (towerE (d :: Ds) X j) (X.mod.act n a) x)
    rw [h2, towerDiv_add, towerDiv_smul]
    refine Eq.trans ?_ (congrArg (towerDiv (d :: Ds) X k (X.mod.act n a x) + ·) hsum.symm)
    rw [← add_assoc]
    have e1 : (fun j : Fin Ds.length => (k + Pi.single (0 : Fin (d :: Ds).length) 1 : Fin (d :: Ds).length → ℕ)
        j.succ) = fun j => k j.succ := funext fun j => by
      rw [Pi.add_apply, Pi.single_apply, ite_eq_right (Fin.succ_ne_zero j), add_zero]
    have e2 : (k + Pi.single (0 : Fin (d :: Ds).length) 1 : Fin (d :: Ds).length → ℕ) ⟨0, Nat.succ_pos _⟩ =
        k ⟨0, Nat.succ_pos _⟩ + 1 := by
      simp
    have e3 : ∀ j : Fin Ds.length, (fun i : Fin Ds.length =>
        (k + Pi.single j.succ 1 : Fin (d :: Ds).length → ℕ) i.succ) = (fun i => k i.succ) + Pi.single j 1 :=
      fun j => funext fun i => by
        simp only [Pi.add_apply, Pi.single_apply, Fin.succ_inj]
    have e4 : ∀ j : Fin Ds.length, (k + Pi.single j.succ 1 : Fin (d :: Ds).length → ℕ) ⟨0, Nat.succ_pos _⟩ =
        k ⟨0, Nat.succ_pos _⟩ := fun j => by
      simp [Fin.ext_iff]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) (Finset.sum_congr rfl fun j _ => ?_)
    · change _ = (k 0 : K) • towerDiv Ds (twistStep d X) _ (twistStepDiv d X _ _)
      rw [e1, e2]
      rfl
    · rw [h3]
      change _ = (k j.succ : K) • towerDiv Ds (twistStep d X) _ (twistStepDiv d X _ _)
      rw [e3, e4]

end Ore

end Twisting

/-! ### The lowest vector -/

namespace Hook

variable {K : Type u} [Field K] [Algebra ℚ K] {I J J' : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}

/-- **Top vectors** of a representation `ρ` of `𝔤𝔩(M+n|L)`: the vectors annihilated by the matrix units `E_{a r_c}`,
`a ∈ I`, and `E_{r_c r_d}`, `c < d`. These are the matrix units `E_xy` with `x` before `y` in the order
`I < r₀ < ⋯ < r_{n-1}` that are not both in `I`. -/
def IsTwistTop (ρ : GlRep K (rowParity (n := n) p) J) (t : J →₀ K) : Prop :=
  (∀ (a : I) (c : Fin n), ρ.op (.inr a, .inl c) t = 0) ∧ ∀ c d : Fin n, c < d → ρ.op (.inl c, .inl d) t = 0

/-- **The top vectors carry the type `innerPart l n 0`, with the weights of the first `n` rows**: for every `σ` of
this contravariant type there is a nonzero equivariant map `f` from `σ` to `ρ`, for the matrix units of `𝔤𝔩(M|L)`,
whose values are top vectors of the weight `-l_{n-1-c}` for the matrix unit `E_{r_c r_c}`, where `l_r` is the length of
the row `r` of `l`. The values are `v₁ ⊗ v` for a lowest vector `v₁` of the representation of `𝔤𝔩(n)` of contravariant
type `outerPart l n 0`, for the order `n - 1, …, 0`. -/
theorem exists_twistTopMap_weight {ρ : GlRep K (rowParity (n := n) p) J} {l : YoungDiagram} (hρ : ρ.IsContravariant l)
    {σ : GlRep K p J'} (hσ : σ.IsContravariant (innerPart l n 0)) :
    ∃ f : (J' →₀ K) →ₗ[K] (J →₀ K), f ≠ 0 ∧ (∀ (x : I × I) v, f (σ.op x v) = ρ.op (.inr x.1, .inr x.2) (f v)) ∧
      (∀ v, IsTwistTop ρ (f v)) ∧
        ∀ v (c : Fin n), ρ.op (.inl c, .inl c) (f v) = (-(l.rowLen (n - 1 - c) : ℤ) : K) • f v := by
  classical
  have : CharZero K := algebraRat.charZero K
  have := hσ.finite
  let e : Fin n ⊕ I ≃ Row n I := Equiv.refl _
  have hp₁ : ∀ i, (rowParity (n := n) p ∘ e ∘ Sum.inl) i = Parity.even := fun _ => rfl
  have hev : evenCount (rowParity (n := n) p ∘ e ∘ Sum.inl) = n := by
    rw [evenCount, Finset.filter_true_of_mem fun i _ => hp₁ i, Finset.card_univ, Fintype.card_fin]
  have hod : oddCount (rowParity (n := n) p ∘ e ∘ Sum.inl) = 0 := by
    rw [oddCount, Finset.filter_false_of_mem fun i _ h => Parity.noConfusion ((hp₁ i).symm.trans h),
      Finset.card_empty]
  -- a representation of `𝔤𝔩(n)` of contravariant type `outerPart l n 0`, all of whose basis vectors are even
  obtain ⟨n₁, ρ₀, h₀⟩ := GlRep.exists_isContravariant K
    (GlRep.inHook_outerPart (rowParity (n := n) p ∘ e ∘ Sum.inl) l)
  obtain ⟨j₀⟩ := h₀.1.1
  set ρ₁ := ρ₀.shift (ρ₀.par j₀) with hρ₁
  have h₁ := (GlRep.isContravariant_shift (ρ := ρ₀) (q := ρ₀.par j₀)).mpr h₀
  rw [← hρ₁] at h₁
  have hsign : ∀ (r : Parity) (v : Fin n₁ →₀ K), ρ₁.signOp r v = v := fun r v => by
    ext j
    rw [GlRep.signOp_apply]
    change Parity.koszulSign K r (ρ₀.par j + ρ₀.par j₀) * v j = v j
    rw [h₀.1.par_eq hp₁ j j₀, Parity.add_self, Parity.koszulSign_even_right, one_mul]
  -- the cut: `ρ₁ ⊗ σ` is a subspace of `ρ` annihilated by the `E_{a r_c}`
  have h₂ : σ.IsContravariant (innerPart l (evenCount (rowParity (n := n) p ∘ e ∘ Sum.inl))
      (oddCount (rowParity (n := n) p ∘ e ∘ Sum.inl))) := by
    rw [hev, hod]
    exact hσ
  obtain ⟨r, pr, incl, hcut, -, hincl⟩ := hρ.exists_isCut e h₁ (ρ₂ := σ) h₂
  -- a vector of `ρ₁` annihilated by the `E_{cd}`, `c < d`: the lowest vector for the order `n - 1, …, 0`
  have ho : IsOrder (List.finRange n).reverse :=
    ⟨List.nodup_reverse.mpr (List.nodup_finRange n), fun i => List.mem_reverse.mpr (List.mem_finRange i)⟩
  obtain ⟨-, v₁, hv₁⟩ := h₁.exists_isLowest ho
  have hv₁' : ∀ c d : Fin n, c < d → ρ₁.op (c, d) v₁ = 0 := by
    have h := List.pairwise_reverse.mp hv₁.lower
    rw [List.finRange_eq_pmap_range, List.pairwise_pmap, List.pairwise_iff_getElem] at h
    intro c d hcd
    have h3 := h c d (by simp) (by simp) (by simpa using hcd)
    simpa using h3
  obtain ⟨j₁, hj₁⟩ := Finsupp.ne_iff.mp hv₁.ne_zero
  obtain ⟨j'⟩ := hσ.1.1
  -- the map `v ↦ incl (v₁ ⊗ v)`
  let f : (J' →₀ K) →ₗ[K] (J →₀ K) := incl ∘ₗ
    { toFun := fun v => pair v₁ v
      map_add' := pair_add_right v₁
      map_smul' := fun c v => pair_smul_right c v₁ v }
  have hf : ∀ v, f v = incl (pair v₁ v) := fun _ => rfl
  refine ⟨f, fun h0 => ?_, fun x v => ?_, fun v => ⟨fun a c => ?_, fun c d hcd => ?_⟩, fun v c => ?_⟩
  · -- `incl` is injective, and `v₁ ⊗ m_j` is not zero
    have h1 := congrArg pr (LinearMap.congr_fun h0 (Finsupp.single j' 1))
    rw [LinearMap.zero_apply, map_zero, hf, hcut.pr_incl] at h1
    have h2 : pair v₁ (Finsupp.single j' (1 : K)) (j₁, j') = 0 := by rw [h1]; rfl
    rw [pair_apply, Finsupp.single_eq_same, mul_one] at h2
    exact hj₁ (by rw [Finsupp.coe_zero, Pi.zero_apply]; exact h2)
  · have h1 := hcut.incl_right x.1 x.2 (pair v₁ v)
    rw [mapPair_pair, hsign] at h1
    exact h1
  · exact hincl a c (pair v₁ v)
  · have h1 := hcut.incl_left c d (pair v₁ v)
    rw [mapPair_pair, hv₁' c d hcd, pair_zero_left, map_zero] at h1
    exact h1.symm
  · -- the weight of `v₁` at `c` is minus the length of the row `n - 1 - c` of `l`
    have h1 := hcut.incl_left c c (pair v₁ v)
    rw [mapPair_pair, hv₁.weight c, pair_smul_left, map_smul] at h1
    refine h1.symm.trans (congrArg (· • f v) ?_)
    have hc : n - 1 - (c : ℕ) < ((List.finRange n).reverse).length := by
      rw [List.length_reverse, List.length_finRange]
      omega
    have h2 : ((List.finRange n).reverse)[n - 1 - (c : ℕ)] = c := by
      rw [List.getElem_reverse]
      exact (List.getElem_finRange _).trans (Fin.ext (by simp only [List.length_finRange, Fin.val_cast]; omega))
    have h3 := reading_getElem_even (rowParity (n := n) p ∘ e ∘ Sum.inl) ho.1 (fun i _ => hp₁ i)
      (outerPart l n 0) hc
    rw [h2] at h3
    have h4 : (outerPart l n 0).rowLen (n - 1 - (c : ℕ)) = l.rowLen (n - 1 - (c : ℕ)) := by
      refine eq_of_forall_lt_iff fun s => ?_
      rw [← YoungDiagram.mem_iff_lt_rowLen, mem_outerPart, ← YoungDiagram.mem_iff_lt_rowLen]
      exact and_iff_left fun h => by omega
    simp only [hev, hod]
    rw [h3, h4, Int.cast_neg]

/-- **The top vectors of a representation of contravariant type `l` carry the type `innerPart l n 0`**: for every `σ` of
this contravariant type there is a nonzero equivariant map from `σ` to `ρ`, for the matrix units of `𝔤𝔩(M|L)`, whose
values are top vectors. -/
theorem exists_twistTopMap {ρ : GlRep K (rowParity (n := n) p) J} {l : YoungDiagram} (hρ : ρ.IsContravariant l)
    {σ : GlRep K p J'} (hσ : σ.IsContravariant (innerPart l n 0)) :
    ∃ f : (J' →₀ K) →ₗ[K] (J →₀ K), f ≠ 0 ∧ (∀ (x : I × I) v, f (σ.op x v) = ρ.op (.inr x.1, .inr x.2) (f v)) ∧
      ∀ v, IsTwistTop ρ (f v) := by
  obtain ⟨f, h0, h1, h2, -⟩ := exists_twistTopMap_weight hρ hσ
  exact ⟨f, h0, h1, h2⟩

variable {q : Fin n} (hq : (q : ℕ) = 0) (Ψ : K) {g : Fin n → ℕ} (ρ : GlRep K (rowParity (n := n) p) J) [Finite J]

/-- The word `∏_{a ∈ I odd} ∏_{d=1}^{α} Ê_{a,r₀}(-d)` of the odd letters of `𝔞` up to the mode `α`. -/
def oddRootWord (p : I → Parity) (α : ℕ) : List (Neg I q × ℤ) :=
  (Finset.univ : Finset {a : I // p a = Parity.odd}).toList.flatMap fun (a : {a : I // p a = Parity.odd}) =>
    (List.range α).map fun d => (⟨((.inr a.1 : Row n I), (.inl q : Row n I)), deg_root q hq a.1⟩, -((d + 1 : ℕ) : ℤ))

/-- **The vector `∏_{a odd} ∏_{d ≤ α} Ê_{a,r₀}(-d) · t`** of the Weyl module; it is closed for a top vector `t`. -/
def lowestClosed (α : ℕ) (t : J →₀ K) : NegExt q Ψ ρ :=
  negWordOp q Ψ ρ (oddRootWord hq p α) (letterMap (negRep q Ψ ρ) t)

omit [Finite J] in
include hq in
/-- **The letters of a top vector are closed**: the matrix units of the nilpotent subalgebra `𝔪` annihilate a top
vector, and the character terms of the BRST operator have nonnegative ghost modes. -/
theorem letterMap_mem_closedFlow (hg : IsFlowShape q g) {t : J →₀ K} (ht : IsTwistTop ρ t) :
    letterMap (negRep q Ψ ρ) t ∈ closedFlow q g Ψ ρ := by
  obtain ⟨g', k, hg', rfl⟩ := hg.exists_add (p := p)
  rw [closedFlow_add]
  refine ⟨letterMap_mem_weyl _ t, ?_⟩
  change flowQ q g' Ψ ρ (toComplexExt q Ψ ρ (letterMap (negRep q Ψ ρ) t)) = 0
  -- the matrix units of positive degree annihilate `t`
  have h0 : plainQ q Ψ ρ (letterMap (complexRep q Ψ ρ) t) = 0 := by
    refine (plainQ_letterMap_eq_zero q Ψ ρ).mpr fun a => ?_
    obtain ⟨⟨r | r, s | s⟩, ha⟩ := a
    · exact ht.2 r s (by simpa [deg, col] using ha)
    · exact absurd ha (by simp [deg, col, hq])
    · exact ht.1 r s
    · exact absurd ha (by simp [deg, col])
  rw [toComplexExt_letterMap, flowQ, LinearMap.add_apply, h0, zero_add, flowCharacterQ, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [LinearMap.smul_apply]
  by_cases ha : character K a.1 = 0
  · rw [ha, zero_smul]
  · -- the shift of the ghost is a natural number, and the nonnegative modes of the ghosts annihilate the letters
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (hg'.ghostShift_nonneg ha)
    rw [hm]
    exact (congrArg _ (ghosts_letterMap q Ψ ρ (.inl _) _ _)).trans (smul_zero _)

omit [Finite J] [DecidableEq I] in
/-- The letters of the word `∏_{a odd} ∏_{d ≤ α} Ê_{a,r₀}(-d)` are letters of `𝔟`. -/
theorem mem_borelLetters_of_mem_oddRootWord {α : ℕ} {y : Neg I q × ℤ} (hy : y ∈ oddRootWord hq p α) :
    y ∈ borelLetters q := by
  obtain ⟨a, -, ha⟩ := List.mem_flatMap.mp hy
  obtain ⟨d, -, rfl⟩ := List.mem_map.mp ha
  exact ⟨by simp only; omega, a.1, Or.inr rfl⟩

omit [Finite J] in
/-- The vector `∏ Ê_{a,r₀}(-d) · t` is closed for a top vector `t`. -/
theorem lowestClosed_mem (hg : IsFlowShape q g) {t : J →₀ K} (ht : IsTwistTop ρ t) :
    lowestClosed hq Ψ ρ (g q) t ∈ closedFlow q g Ψ ρ :=
  negWordOp_mem_closedFlow q Ψ ρ hq (fun _ hy => mem_borelLetters_of_mem_oddRootWord hq hy)
    (letterMap_mem_closedFlow hq Ψ ρ hg ht)

variable (hg : IsFlowShape q g)

/-- **The lowest vector `w₀[t]`** of `T(A)`: the closed vector `∏ Ê_{a,r₀}(-d) · t`, divided by all `e_{u,m}`. -/
def lowestTwist {t : J →₀ K} (ht : IsTwistTop ρ t) : (twistFlowModule q hq Ψ g ρ).carrier :=
  twistVector hq Ψ ρ 1 ⟨lowestClosed hq Ψ ρ (g q) t, lowestClosed_mem hq Ψ ρ hg ht⟩

/-- **The span of the images of the letters of the twist** `e_{u,m} = Ê_{u,r₀}(-m)` in the affine algebra of `𝔭` with
the letters of `ρ`. -/
def twistLetterRange : Submodule K (NegExt q Ψ ρ) :=
  ⨆ j, LinearMap.range (Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (twistLetter (p := p) hq Ψ (g := g) j).1)
    (twistLetter hq Ψ j).2)

omit [Finite J] hg in
/-- **A word `e^k`, `k ≠ 0`, in the letters of the twist maps into the span of their images**: its first letter is a
letter of the twist. -/
theorem negWordOp_rootWord_mem {k : Fin (twistData p q Ψ hq g).length → ℕ} (hk : k ≠ 0) (y : NegExt q Ψ ρ) :
    negWordOp q Ψ ρ (rootWord hq Ψ k) y ∈ twistLetterRange hq Ψ (g := g) ρ := by
  obtain ⟨j, hj⟩ : ∃ j, k j ≠ 0 := by
    by_contra h
    exact hk (funext fun j => not_not.mp fun hj => h ⟨j, hj⟩)
  have hmem : twistLetter hq Ψ j ∈ rootWord hq Ψ k := List.count_pos_iff.mp (by rw [count_rootWord]; omega)
  obtain ⟨z, l, hzl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hmem)
  obtain ⟨j', hj'⟩ := mem_rootWord hq Ψ (show z ∈ rootWord hq Ψ k by rw [hzl]; exact List.mem_cons_self)
  rw [hzl, negWordOp, List.map_cons, List.prod_cons, mul_apply_eq_comp, ← hj']
  exact Submodule.mem_iSup_of_mem j' (LinearMap.mem_range_self _ _)

/-- **For irrational `Ψ`, if the lowest vector of a top vector `t` vanishes, the closed vector `∏ Ê_{a,r₀}(-d) · t` lies
in the span of the images of the letters of the twist.** `A` is free over the polynomials in the operators `e_j` of the
twist, on vectors `b_i`, and `T(A)` has the basis `e^{-(k+1)} b_i`; the vectors `e^{-(1,…,1)} e^k b_i` vanish for
`k ≠ 0`. So a vector `x` with `e^{-(1,…,1)} x = 0` is a combination of the vectors `e^k b_i` with `k ≠ 0`, and these are
the classes of closed vectors in the span of the images of the letters of the twist. -/
theorem lowestClosed_mem_of_lowestTwist_eq_zero (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) {t : J →₀ K}
    (ht : IsTwistTop ρ t) (h : lowestTwist hq Ψ ρ hg ht = 0) :
    lowestClosed hq Ψ ρ (g q) t ∈ twistLetterRange hq Ψ (g := g) ρ := by
  classical
  obtain ⟨ι, b, -, -, hb, hs, -⟩ := exists_flowBasis_towerPow hq Ψ ρ hg hΨ
  have hcomm : ∀ i j, Commute (Twisting.towerE (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) i)
      (Twisting.towerE (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) j) := fun i j => by
    rw [towerE_twistData, towerE_twistData]
    exact commute_act_reductionRoot p Ψ hq (flowModule q g Ψ ρ 0) (twistPair hq Ψ i).1.2 _ _
  -- the basis `e^k b_i` of `A`, the basis `e^{-(k+1)} b_i` of `T(A)`, and closed representatives of the `e^k b_i`
  let Bx := Module.Basis.mk hb hs.ge
  let TB := Twisting.twistTowerBasis hcomm hb hs
  choose y hy using fun i => (hg.closedFlowClass_bijective q Ψ ρ).2 (b i)
  let Θ : (Fin (twistData p q Ψ hq g).length → ℕ) × ι → closedFlow q g Ψ ρ := fun kb =>
    ⟨negWordOp q Ψ ρ (rootWord hq Ψ kb.1) (y kb.2).1, negWordOp_mem_closedFlow q Ψ ρ hq (fun z hz => by
      obtain ⟨j, rfl⟩ := mem_rootWord hq Ψ hz
      exact twistLetter_mem hq Ψ j) (y kb.2).2⟩
  have hΘ : ∀ kb, closedFlowClass q g Ψ ρ (Θ kb) = Bx kb := fun kb => by
    rw [Module.Basis.mk_apply, ← hy, towerPow_closedFlowClass]
  let x : closedFlow q g Ψ ρ := ⟨lowestClosed hq Ψ ρ (g q) t, lowestClosed_mem hq Ψ ρ hg ht⟩
  let τ := Twisting.towerDivLin (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) 1
  set c := Bx.repr (closedFlowClass q g Ψ ρ x) with hc
  -- `τ` maps `e^k b_i` to zero for `k ≠ 0` and to the basis vector `e^{-(1,…,1)} b_i` of `T(A)` for `k = 0`
  have hτ : ∀ kb, τ (Bx kb) = if kb.1 = 0 then TB kb else 0 := fun kb => by
    rw [Module.Basis.mk_apply]
    split_ifs with hk
    · rw [Twisting.twistTowerBasis_apply, hk]
      change Twisting.towerDiv _ _ 1 ((List.ofFn fun j => Twisting.towerE (twistData p q Ψ hq g)
        (flowBundled q g Ψ ρ) j ^ (0 : Fin (twistData p q Ψ hq g).length → ℕ) j).prod (b kb.2)) = _
      simp
    · exact Twisting.towerDiv_one_towerPow_eq_zero _ _ hcomm kb.1 hk (b kb.2)
  -- so the coordinates of `x` at `k = 0` vanish
  have hc0 : ∀ i, c (0, i) = 0 := fun i => by
    have h1 : TB.coord (0, i) ∘ₗ τ = Bx.coord (0, i) := Bx.ext fun kb => by
      rw [LinearMap.comp_apply, hτ, Module.Basis.coord_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply]
      by_cases hk : kb.1 = 0
      · rw [ite_eq_left hk, Module.Basis.repr_self, Finsupp.single_apply]
      · rw [ite_eq_right hk, map_zero, Finsupp.zero_apply, ite_eq_right fun e => hk (by rw [e])]
    have h2 : c (0, i) = TB.coord (0, i) (τ (closedFlowClass q g Ψ ρ x)) := (LinearMap.congr_fun h1 _).symm
    have h3 : τ (closedFlowClass q g Ψ ρ x) = 0 := h
    rw [h2, h3, map_zero]
  -- `x` is the combination of the closed vectors `Θ_kb` with the coordinates `c`
  have hx : x = Finsupp.linearCombination K Θ c := by
    refine (hg.closedFlowClass_bijective q Ψ ρ).1 ?_
    rw [Finsupp.apply_linearCombination]
    simp only [Function.comp_def, hΘ]
    exact (Bx.linearCombination_repr _).symm
  have hx' := congrArg Subtype.val hx
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum] at hx'
  change lowestClosed hq Ψ ρ (g q) t = _ at hx'
  rw [hx']
  refine Submodule.sum_mem _ fun kb hkb => ?_
  rw [Submodule.coe_smul]
  refine Submodule.smul_mem _ _ (negWordOp_rootWord_mem hq Ψ ρ (fun hk => ?_) _)
  exact Finsupp.mem_support_iff.mp hkb (by rw [show kb = (0, kb.2) from Prod.ext hk rfl]; exact hc0 kb.2)

omit [Finite J] [Algebra ℚ K] in
/-- The operator of a word on the letter `m_j` is the word with the letter `m_j` at the end. -/
theorem negWordOp_letterVec (l : List (Neg I q × ℤ)) (j : J) :
    negWordOp q Ψ ρ l (letterVec (negRep q Ψ ρ) j) =
      lword ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (weylLetters l j) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [negWordOp, List.map_cons, List.prod_cons, mul_apply_eq_comp, ← negWordOp, ih]
    rfl

omit [Finite J] in
/-- **The letters of the twist commute in the words**: `Ê_{u,r₀}` and `Ê_{v,r₀}` are even, their bracket vanishes, and
there is no constant term for two creation operators. -/
theorem lword_twistLetter_comm (j j' : Fin (twistData p q Ψ hq g).length)
    (u : List (LinearOPE.Letter (Neg I q ⊕ J))) :
    lword ((negOPE p q Ψ).extend (negRep q Ψ ρ))
      (LinearOPE.letter (.inl (twistLetter hq Ψ j).1) (twistLetter hq Ψ j).2 ::
        LinearOPE.letter (.inl (twistLetter hq Ψ j').1) (twistLetter hq Ψ j').2 :: u) =
    lword ((negOPE p q Ψ).extend (negRep q Ψ ρ))
      (LinearOPE.letter (.inl (twistLetter hq Ψ j').1) (twistLetter hq Ψ j').2 ::
        LinearOPE.letter (.inl (twistLetter hq Ψ j).1) (twistLetter hq Ψ j).2 :: u) := by
  have h := lword_pair (D := (negOPE p q Ψ).extend (negRep q Ψ ρ)) [] u
    (LinearOPE.letter (.inl (twistLetter hq Ψ j).1) (twistLetter hq Ψ j).2)
    (LinearOPE.letter (.inl (twistLetter hq Ψ j').1) (twistLetter hq Ψ j').2)
  have hlin : (negOPE p q Ψ).lin (twistLetter hq Ψ j).1 (twistLetter hq Ψ j').1 = 0 := by
    change (glBracket (rowParity (n := n) p) _ _).subtypeDomain _ = 0
    simp [glBracket, twistLetter]
  have hneg : ∀ i, (twistLetter (p := p) hq Ψ (g := g) i).2 < 0 := fun i => by
    have := (twistPair_bounds hq Ψ i).1
    simp only [twistLetter]
    omega
  have hmode : modeBr ((negOPE p q Ψ).extend (negRep q Ψ ρ))
      (LinearOPE.letter (.inl (twistLetter hq Ψ j).1) (twistLetter hq Ψ j).2)
      (LinearOPE.letter (.inl (twistLetter hq Ψ j').1) (twistLetter hq Ψ j').2) = 0 := by
    refine Prod.ext ?_ (const_eq_zero_of_neg _ _ _ (hneg j) (hneg j'))
    change Finsupp.mapDomain _ (((negOPE p q Ψ).lin _ _).mapDomain Sum.inl) = 0
    rw [hlin, Finsupp.mapDomain_zero, Finsupp.mapDomain_zero]
  have hsg : LinearOPE.sg ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (Sum.inl (twistLetter hq Ψ j).1)
      (Sum.inl (twistLetter hq Ψ j').1) = 1 := by
    change Parity.koszulSign K ((negOPE p q Ψ).par _) ((negOPE p q Ψ).par _) = 1
    rw [par_twistLetter, par_twistLetter, Parity.koszulSign_even_left]
  rw [hmode, map_zero, add_zero] at h
  refine h.trans ?_
  change LinearOPE.sg ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (Sum.inl (twistLetter hq Ψ j).1)
    (Sum.inl (twistLetter hq Ψ j').1) • _ = _
  rw [hsg, one_smul]
  rfl

omit [DecidableEq I] in
/-- The letters of the word `∏_{a odd} ∏_{d ≤ α} Ê_{a,r₀}(-d)` are pairwise different. -/
theorem nodup_oddRootWord (α : ℕ) : (oddRootWord hq p α).Nodup := by
  classical
  rw [oddRootWord, List.nodup_flatMap]
  refine ⟨fun a _ => (List.nodup_range).map fun d d' e => ?_, ?_⟩
  · have e1 := congrArg Prod.snd e
    simp only [neg_inj, Nat.cast_inj] at e1
    omega
  · refine (Finset.nodup_toList _).imp fun {a b} hab y hya hyb => hab ?_
    obtain ⟨d, -, rfl⟩ := List.mem_map.mp hya
    obtain ⟨d', -, e⟩ := List.mem_map.mp hyb
    have e1 := congrArg (fun y : Neg I q × ℤ => y.1.1.1) e
    simp only [Sum.inr.injEq] at e1
    exact Subtype.ext e1.symm

omit [Finite J] in
/-- **The vector `∏ Ê_{a,r₀}(-d) · t` of a vector `t ≠ 0` does not lie in the span of the images of the letters
of the twist.** In an order of the letters in which the letters of the twist come first, then the letters of the word
`∏ Ê_{a,r₀}(-d)` in this word's order, then the other letters, the normal words form a basis of the affine algebra of
`𝔭` with letters. A letter of the twist applied to a normal word gives the normal word with this letter inserted at its
place among the first letters, since these letters commute. So the span of the images of the letters of the twist lies
in the span of the normal words that contain a letter of the twist. The vector `∏ Ê_{a,r₀}(-d) · t` is the combination
`∑_j t_j w_j` of the normal words `w_j = ∏ Ê_{a,r₀}(-d) m_j`, which contain no letter of the twist. -/
theorem lowestClosed_not_mem {t : J →₀ K} (h0 : t ≠ 0) :
    lowestClosed hq Ψ ρ (g q) t ∉ twistLetterRange hq Ψ (g := g) ρ := by
  classical
  intro hmem
  have hD : IsLie ((negOPE p q Ψ).extend (negRep q Ψ ρ)) := (negOPE_isLie p q Ψ).extend (negRep q Ψ ρ)
  -- the letters of the twist and of the word `∏ Ê_{a,r₀}(-d)`
  let tw : Fin (twistData p q Ψ hq g).length → LinearOPE.Letter (Neg I q ⊕ J) := fun j =>
    LinearOPE.letter (.inl (twistLetter hq Ψ j).1) (twistLetter hq Ψ j).2
  let od : List (LinearOPE.Letter (Neg I q ⊕ J)) :=
    (oddRootWord hq p (g q)).map fun y => LinearOPE.letter (.inl y.1) y.2
  have hod : od.Nodup := (nodup_oddRootWord hq (g q)).map letter_inl_injective
  -- the key of the order: creation operators first, then the letters of the twist, then those of `od` in their order
  obtain ⟨γ, _, g₁, hg₁⟩ : ∃ (γ : Type _) (_ : LinearOrder γ) (g₁ : LinearOPE.Letter (Neg I q ⊕ J) → γ),
      Function.Injective g₁ :=
    ⟨LinearOPE.Letter (Neg I q ⊕ J), WellOrderingRel.isWellOrder.linearOrder, id, Function.injective_id⟩
  let cls : LinearOPE.Letter (Neg I q ⊕ J) → ℕ := fun x => if ∃ j, x = tw j then 0 else if x ∈ od then 1 else 2
  let key : LinearOPE.Letter (Neg I q ⊕ J) → Bool ×ₗ ℕ ×ₗ ℕ ×ₗ γ := fun x =>
    toLex (decide (0 ≤ (ofLex x).1), toLex (cls x, toLex (od.idxOf x, g₁ x)))
  have hkey : Function.Injective key := fun x y e => hg₁ (congrArg (fun z => (ofLex (ofLex (ofLex z).2).2).2) e)
  let : LinearOrder (LinearOPE.Letter (Neg I q ⊕ J)) := LinearOrder.lift' key hkey
  have hlt : ∀ x y : LinearOPE.Letter (Neg I q ⊕ J), x < y ↔ key x < key y := fun _ _ => Iff.rfl
  have : CreationFirst (Neg I q ⊕ J) := ⟨fun x y hxy hx => by
    have h1 : decide (0 ≤ (ofLex x).1) ≤ decide (0 ≤ (ofLex y).1) :=
      Prod.Lex.monotone_fst _ _ (show key x ≤ key y from hxy)
    rw [decide_eq_true hx] at h1
    exact of_decide_eq_true (top_le_iff.mp h1)⟩
  -- the modes of the letters
  have htw_neg : ∀ j, (ofLex (tw j)).1 < 0 := fun j => by
    have := (twistPair_bounds hq Ψ j).1
    change -((twistPair hq Ψ j).2 : ℤ) < 0
    omega
  have hod_neg : ∀ x ∈ od, (ofLex x).1 < 0 := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨a, -, ha⟩ := List.mem_flatMap.mp hy
    obtain ⟨d, -, rfl⟩ := List.mem_map.mp ha
    change -((d + 1 : ℕ) : ℤ) < 0
    omega
  -- the letters of `od` and the letters `m_j` are not letters of the twist
  have hod_tw : ∀ x ∈ od, ¬∃ j, x = tw j := fun x hx ⟨j, hj⟩ => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨a, -, ha⟩ := List.mem_flatMap.mp hy
    obtain ⟨d, -, rfl⟩ := List.mem_map.mp ha
    have e1 := congrArg (fun z : LinearOPE.Letter (Neg I q ⊕ J) => (ofLex z).2) hj
    simp only [tw, ofLex_toLex, Sum.inl.injEq] at e1
    have e2 := congrArg (fun z : Neg I q => z.1.1) e1
    simp only [twistLetter, Sum.inr.injEq] at e2
    have e3 := a.2
    rw [e2, (twistPair hq Ψ j).1.2] at e3
    exact Parity.noConfusion e3
  have hm_tw : ∀ i : J, ¬∃ j, (LinearOPE.letter (.inr i) (-1) : LinearOPE.Letter (Neg I q ⊕ J)) = tw j :=
      fun i ⟨j, hj⟩ => by
    have e1 := congrArg (fun z : LinearOPE.Letter (Neg I q ⊕ J) => (ofLex z).2) hj
    simp [tw] at e1
  have hm_od : ∀ i : J, (LinearOPE.letter (.inr i) (-1) : LinearOPE.Letter (Neg I q ⊕ J)) ∉ od := fun i hi => by
    obtain ⟨y, -, e⟩ := List.mem_map.mp hi
    have e1 := congrArg (fun z : LinearOPE.Letter (Neg I q ⊕ J) => (ofLex z).2) e
    simp at e1
  -- (1) a letter before a letter of the twist is a letter of the twist
  have h1 : ∀ j y, y < tw j → ∃ j', y = tw j' := fun j y hy => by
    rw [hlt] at hy
    simp only [key, Prod.Lex.toLex_lt_toLex, decide_eq_false (not_le.mpr (htw_neg j))] at hy
    have hc : cls (tw j) = 0 := by simp only [cls]; rw [ite_eq_left ⟨j, rfl⟩]
    rcases hy with hy | ⟨-, hy | ⟨hy, -⟩⟩
    · exact absurd hy (not_lt.mpr (Bool.false_le _))
    · rw [hc] at hy
      exact absurd hy (Nat.not_lt_zero _)
    · rw [hc] at hy
      by_contra hn
      simp only [cls, ite_eq_right hn] at hy
      split_ifs at hy
  -- the relation of the neighbours in a normal word
  let R : LinearOPE.Letter (Neg I q ⊕ J) → LinearOPE.Letter (Neg I q ⊕ J) → Prop :=
    fun x y => ¬(y < x ∨ x = y ∧ ((negOPE p q Ψ).extend (negRep q Ψ ρ)).par (ofLex x).2 = Parity.odd)
  have hRlt : ∀ x y, x < y → R x y := fun x y h h' => h'.elim (fun h'' => lt_asymm h h'') fun h'' => h.ne h''.1
  have hcls : ∀ x, x ∈ od → cls x = 1 := fun x hx => by
    simp only [cls]
    rw [ite_eq_right (hod_tw x hx), ite_eq_left hx]
  have hcls_m : ∀ i : J, cls (LinearOPE.letter (Sum.inr i : Neg I q ⊕ J) (-1)) = 2 := fun i => by
    simp only [cls]
    rw [ite_eq_right (hm_tw i), ite_eq_right (hm_od i)]
  -- (2) the words `w_i = ∏ Ê_{a,r₀}(-d) m_i` are normal
  have h2 : ∀ i : J, (od ++ [LinearOPE.letter (Sum.inr i : Neg I q ⊕ J) (-1)]).IsChain R := fun i => by
    refine (List.Pairwise.isChain (List.pairwise_append.mpr ⟨?_, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩)).imp
      fun x y h => hRlt x y h
    · refine List.pairwise_iff_getElem.mpr fun a b ha hb hab => (hlt _ _).mpr ?_
      have ea := List.get_idxOf hod ⟨a, ha⟩
      have eb := List.get_idxOf hod ⟨b, hb⟩
      simp only [List.get_eq_getElem] at ea eb
      simp only [key, Prod.Lex.toLex_lt_toLex, decide_eq_false (not_le.mpr (hod_neg _ (List.getElem_mem ha))),
        decide_eq_false (not_le.mpr (hod_neg _ (List.getElem_mem hb))), hcls _ (List.getElem_mem ha),
        hcls _ (List.getElem_mem hb), ea, eb, lt_irrefl, false_or, true_and]
      exact Or.inl hab
    · obtain rfl := List.mem_singleton.mp hy
      have hm_neg : (ofLex (LinearOPE.letter (Sum.inr i : Neg I q ⊕ J) (-1))).1 < 0 := neg_one_lt_zero
      refine (hlt _ _).mpr ?_
      simp only [key, Prod.Lex.toLex_lt_toLex, decide_eq_false (not_le.mpr (hod_neg _ hx)),
        decide_eq_false (not_le.mpr hm_neg), hcls _ hx, hcls_m, lt_irrefl, false_or, true_and]
      exact Or.inl (by decide)
  -- (3) a letter of the twist applied to a normal word gives a normal word that contains this letter
  have h3 : ∀ (j : Fin (twistData p q Ψ hq g).length) (u : List (LinearOPE.Letter (Neg I q ⊕ J))),
      (∀ x ∈ u, (ofLex x).1 < 0) → u.IsChain R → ∃ u' : List (LinearOPE.Letter (Neg I q ⊕ J)),
        (∀ x ∈ u', (ofLex x).1 < 0) ∧ u'.IsChain R ∧ tw j ∈ u' ∧
          lword ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (tw j :: u) =
            lword ((negOPE p q Ψ).extend (negRep q Ψ ρ)) u' ∧
          ∀ z, R z (tw j) → (z :: u).IsChain R → (z :: u').IsChain R := by
    intro j u
    induction u with
    | nil =>
      refine fun _ _ => ⟨[tw j], fun x hx => ?_, List.isChain_singleton _, List.mem_singleton_self _, rfl,
        fun z hz _ => List.isChain_pair.mpr hz⟩
      rw [List.mem_singleton.mp hx]
      exact htw_neg j
    | cons y u ih =>
      intro hu hn
      have hu' : ∀ x ∈ u, (ofLex x).1 < 0 := fun x hx => hu x (List.mem_cons_of_mem _ hx)
      have hn' : u.IsChain R := hn.tail
      by_cases hy : y < tw j
      · obtain ⟨j', rfl⟩ := h1 j y hy
        obtain ⟨u'', hu1, -, hu3, hu4, hu5⟩ := ih hu' hn'
        have hR : R (tw j') (tw j) := hRlt _ _ hy
        refine ⟨tw j' :: u'', fun x hx => ?_, hu5 _ hR hn, List.mem_cons_of_mem _ hu3, ?_, fun z hz hzc => ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact htw_neg j'
          · exact hu1 x hx
        · rw [lword_twistLetter_comm]
          change lop (tw j') (lword ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (tw j :: u)) =
            lop (tw j') (lword ((negOPE p q Ψ).extend (negRep q Ψ ρ)) u'')
          rw [hu4]
        · exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp hzc).1, hu5 _ hR hn⟩
      · have hR : R (tw j) y := fun h => h.elim hy fun h' => by
          have e := h'.2
          change (negOPE p q Ψ).par (twistLetter hq Ψ j).1 = Parity.odd at e
          rw [par_twistLetter] at e
          exact Parity.noConfusion e
        refine ⟨tw j :: y :: u, fun x hx => ?_, List.isChain_cons_cons.mpr ⟨hR, hn⟩, List.mem_cons_self, rfl,
          fun z hz _ => List.isChain_cons_cons.mpr ⟨hz, List.isChain_cons_cons.mpr ⟨hR, hn⟩⟩⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact htw_neg j
        · exact hu x hx
  -- the basis of the normal words, and the coordinate at the word `w_{j₀}`
  let B := Module.Basis.mk (linearIndependent_normalWord hD) (span_normalWord hD)
  obtain ⟨j₀, hj₀⟩ := Finsupp.ne_iff.mp h0
  let w : J → NormalWord hD := fun i => ⟨od ++ [LinearOPE.letter (Sum.inr i : Neg I q ⊕ J) (-1)], fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact hod_neg x hx
    · rw [List.mem_singleton.mp hx]
      exact neg_one_lt_zero, (isNormal_iff hD _).mpr (h2 i)⟩
  -- the coordinate at `w_{j₀}` vanishes on the images of the letters of the twist
  have hcoord : ∀ v ∈ twistLetterRange hq Ψ (g := g) ρ, B.coord (w j₀) v = 0 := by
    intro v hv
    refine Submodule.iSup_induction _ (motive := fun v => B.coord (w j₀) v = 0) hv ?_ (map_zero _)
      fun a b ha hb => by rw [map_add, ha, hb, add_zero]
    rintro j _ ⟨y, rfl⟩
    have h5 : B.coord (w j₀) ∘ₗ Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (twistLetter hq Ψ j).1)
        (twistLetter hq Ψ j).2 = 0 :=
      B.ext fun u => by
        obtain ⟨u', hu1, hu2, hu3, hu4, -⟩ := h3 j u.1 u.2.1 ((isNormal_iff hD _).mp u.2.2)
        have hl : Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (twistLetter hq Ψ j).1)
            (twistLetter hq Ψ j).2 (lword ((negOPE p q Ψ).extend (negRep q Ψ ρ)) u.1) =
              lword ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (tw j :: u.1) := rfl
        let uN : NormalWord hD := ⟨u', hu1, (isNormal_iff hD _).mpr hu2⟩
        have h6 : Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (twistLetter hq Ψ j).1)
            (twistLetter hq Ψ j).2 (B u) = B uN :=
          (congrArg (Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (twistLetter hq Ψ j).1)
            (twistLetter hq Ψ j).2) (Module.Basis.mk_apply (linearIndependent_normalWord hD)
              (span_normalWord hD) u)).trans (hl.trans (hu4.trans (Module.Basis.mk_apply
                (linearIndependent_normalWord hD) (span_normalWord hD) uN).symm))
        rw [LinearMap.comp_apply, LinearMap.zero_apply, h6, Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_apply, ite_eq_right]
        intro e
        -- `u'` contains a letter of the twist, `w_{j₀}` does not
        have h7 : tw j ∈ (w j₀).1 := by rw [← e]; exact hu3
        rcases List.mem_append.mp h7 with h7 | h7
        · exact hod_tw _ h7 ⟨j, rfl⟩
        · exact hm_tw j₀ ⟨j, (List.mem_singleton.mp h7).symm⟩
    exact LinearMap.congr_fun h5 y
  -- the coordinate of `∏ Ê_{a,r₀}(-d) · t` at `w_{j₀}` is `t_{j₀}`
  have hx : lowestClosed hq Ψ ρ (g q) t = t.sum fun i c => c • B (w i) := by
    rw [lowestClosed, letterMap, Finsupp.linearCombination_apply, map_finsuppSum]
    refine Finsupp.sum_congr fun i _ => ?_
    rw [map_smul, negWordOp_letterVec, Module.Basis.mk_apply]
    rfl
  have hw : Function.Injective w := fun i i' e => by
    have e1 : weylLetters (oddRootWord hq p (g q)) i = weylLetters (oddRootWord hq p (g q)) i' :=
      congrArg (fun u : NormalWord hD => u.1) e
    exact congrArg Prod.snd (weylLetters_injective (G := Neg I q) (J := J) (a₁ := (oddRootWord hq p (g q), i))
      (a₂ := (oddRootWord hq p (g q), i')) e1)
  have h6 : B.coord (w j₀) (lowestClosed hq Ψ ρ (g q) t) = t j₀ := by
    rw [hx, map_finsuppSum]
    simp only [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, hw.eq_iff,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finsupp.sum, Finset.sum_ite_eq']
    split_ifs with hj
    · rfl
    · exact (Finsupp.notMem_support_iff.mp hj).symm
  exact hj₀ (h6.symm.trans (hcoord _ hmem))

/-- **For irrational `Ψ` the lowest vector of a top vector `t ≠ 0` is not zero.** -/
theorem lowestTwist_ne_zero (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) {t : J →₀ K} (ht : IsTwistTop ρ t) (h0 : t ≠ 0) :
    lowestTwist hq Ψ ρ hg ht ≠ 0 := fun h =>
  lowestClosed_not_mem hq Ψ ρ h0 (lowestClosed_mem_of_lowestTwist_eq_zero hq Ψ ρ hg hΨ ht h)

end Hook

end W1Infinity.BRST
