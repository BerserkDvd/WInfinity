module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistSingularWords

import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The singular vectors of the module with the twist for one column

Let `n = 1`, so that the affine algebra of `𝔭` is the affine algebra `V^Ψ(𝔤𝔩(1+M|L))`, with the row `r₀` of the block
and the indices `I` of `𝔤𝔩(M|L)`. Let `ρ` be a representation of `𝔤𝔩(1+M|L)` of contravariant type, `α` a natural
number, and `X = T(A)` the module with the twist for the flow `α` (`twistFlowModule`): the twist of the Weyl module
`V_ρ` with the spectral flow by `α Ê_{r₀r₀}`, at the modes `e_{u,m} = Ê_{u,r₀}(-m)`, `u ∈ I` even, `1 ≤ m ≤ α`. The
column-0 form of the affine algebra is `(Ψ - 1 - M + L) str + str·str`. The currents for one column (`oneCurr`) and
their commutation relations are in `TwistOneColumn`, the Sugawara operator and a basis of `X` in `TwistSingularBasis`.

* `IsTwistSingular`: **the singular vectors for an order `o` of `I`**: the vectors that are annihilated by all positive
  modes of all currents (for the module with the flow) and by the zero modes of `Ê_xy` for `x` before `y` in the order
  `o` followed by `r₀`.
* `eq_smul_lowestTwist_of_isTwistSingular`: **every singular weight vector is a multiple of `w₀[t₀]`**,
  for irrational `Ψ` and a top vector `t₀ ≠ 0` that is a highest vector of `𝔤𝔩(M|L)` for the order `o`.
* `exists_isTwistSingular_mem`: **for irrational `Ψ` every nonzero submodule that is stable under the energy `E_T`
  contains a nonzero singular weight vector.**
* `lowestTwist_mem_of_ne_bot`: **for irrational `Ψ` every nonzero submodule that is stable under `E_T` contains
  `w₀[t₀]`**. So the socle of `X` is simple and contains `w₀[t₀]`, and a homomorphism of modules that commutes with the
  energies and does not annihilate `w₀[t₀]` is injective. This gives the injectivity of the column map for one column
  (`twistColumnMapRow_injective`).
* `isTwistSingular_lowestTwist_of_irrational`: **the lowest vector `w₀[t]` is singular** for irrational `Ψ` and `ρ` of
  contravariant type, if `t ≠ 0` is a top vector (annihilated by all `E_{a,r₀}`) that is a highest vector of `𝔤𝔩(M|L)`
  for the order `o`.

*Proof of `exists_isTwistSingular_mem`.* `S` is the sum of its intersections with the joint eigenspaces of `(E_T, C_T)`
(`Cohomology.le_iSup_inf`). Take a nonzero piece `W = S ∩ T(A)_{d,c}` with the least value of `2d - c`, which exists
because `2E - C` is bounded below. A positive mode `X₍ₖ₎` maps `W` into the piece `(d - k, c + c(X))`, where `2E - C`
is smaller by `2k + c(X) ≥ 1`, so it annihilates `W`; the zero modes of `E_{a r₀}` lower `2E - C` by one. `W` is
finite dimensional (`finiteDimensional_twistJointEigen`) and is the sum of its weight spaces
(`iSup_moduleWtSpace_twistFlowModule`). Among the weights of `W` take one of maximal height `-∑_a n(a) l(a)`, `n(a)`
the position of `a` in `o`; the heights are eigenvalues of an operator on `W`, so they are finitely many. A weight
vector `z` of this height is annihilated by the zero modes of `E_ab`, `a` before `b`, which raise the height. The zero
mode of `E_{r₀r₀}` is a number minus `C_T`, which is the number `c` on `W`.

*Proof of `eq_smul_lowestTwist_of_isTwistSingular`.* The flowed modes `E'_{a,r₀}(k) = Ê_{a,r₀}(k - α)`, `0 ≤ k < α`,
are the operators `e_{u,m}` and the odd `θ_{a,d} = Ê_{a,r₀}(-d)`. In the basis `e^{-(k+1)} [b w m_j]` of `X`
(`exists_twistBasis_theta`: `b` a word in the letters of `𝔟` other than the `e_{u,m}`, `w` a word in letters outside of
`𝔟`, `m_j` a basis of `ρ`), a vector that is annihilated by all `e_{u,m}` has only the exponents `k = 0`
(`exponent_eq_zero_of_repr_ne_zero`), and one that is annihilated by all `θ_{a,d}` contains every `θ_{a,d}` in every
word of its support (`mem_word_of_repr_ne_zero`). On a singular weight vector the Sugawara operator gives
`d + αc = -α|l| + twistShift` for its energy `d` and its charge `c`, for irrational `Ψ`
(`energy_add_charge_of_singular`); the energy plus `α` times the charge of a letter is minus its mode
(`flowLineDeg_add_letterCharge`), so `b` is the odd word `Θ` and `w` is empty (`eq_oneOdd_of_repr_ne_zero`). So
`z = e^{-1} [Θ t]` for a vector `t` of `ρ` (`exists_eq_lowestTwistLin`). Then `t` is a top vector and a highest vector
of `𝔤𝔩(M|L)` for the order `o`, as `t₀`, so `t ∈ K t₀` (`eq_smul_of_pairwise_op_eq_zero`).

*Proof of `isTwistSingular_lowestTwist_of_irrational`.* The module has a nonzero singular weight vector
(`exists_isTwistSingular_mem`), and it is a nonzero multiple of `w₀[t]` (`eq_smul_lowestTwist_of_isTwistSingular`).
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE

/-! ### Singular vectors -/

section Singular

open Cohomology.GlSuper (jointEigen moduleWtSpace)

variable {K : Type u} [Field K] [Algebra ℚ K] {I J : Type} [Fintype I] [DecidableEq I] (p : I → Parity) (Ψ : K)
  (α : ℕ) (ρ : GlRep K (rowParity (n := 1) p) J)

/-- **Singular vectors for an order `o` of the indices of `𝔤𝔩(M|L)`**: the vectors of the module with the twist that
are annihilated by the positive modes of all currents `Ê_xy` and by the zero modes of `Ê_xy` for `x` before `y` in the
order `o` followed by the row `r₀` of the block. The modes are those of the module with the flow. -/
def IsTwistSingular (o : List I) (v : (twistFlowModule (0 : Fin 1) rfl Ψ ![α] ρ).carrier) : Prop :=
  (∀ (x : Row 1 I × Row 1 I) (m : ℕ),
      (twistFlowModule (0 : Fin 1) rfl Ψ ![α] ρ).mod.act ((m : ℤ) + 1) (oneCurr p Ψ x) v = 0) ∧
    (o.map (Sum.inr : I → Row 1 I) ++ [Sum.inl 0]).Pairwise fun x y =>
      (twistFlowModule (0 : Fin 1) rfl Ψ ![α] ρ).mod.act 0 (oneCurr p Ψ (x, y)) v = 0

/-- **Weight vectors**: the vectors that are eigenvectors of the zero modes of all currents `Ê_xx`. -/
def IsTwistWeightVector (v : (twistFlowModule (0 : Fin 1) rfl Ψ ![α] ρ).carrier) : Prop :=
  ∀ x : Row 1 I, ∃ c : K, (twistFlowModule (0 : Fin 1) rfl Ψ ![α] ρ).mod.act 0 (oneCurr p Ψ (x, x)) v = c • v

variable {p Ψ α ρ} [Finite J]

variable (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) {l : YoungDiagram} (hρ : ρ.IsContravariant l)
include hΨ hρ

/-- **The singular weight vectors are multiples of the lowest vector.** Let `Ψ` be irrational, `ρ` of
contravariant type, and `t₀ ≠ 0` a top vector that is a highest vector of `𝔤𝔩(M|L)` for the order `o`. Then every
singular weight vector `z` for the order `o` followed by `r₀` is a multiple of `w₀[t₀]`. -/
theorem eq_smul_lowestTwist_of_isTwistSingular {o : List I} (ho : IsOrder o) {t₀ : J →₀ K} (ht₀ : IsTwistTop ρ t₀)
    (h0 : t₀ ≠ 0) (hh : o.Pairwise fun a b => ρ.op (.inr a, .inr b) t₀ = 0)
    {z : (twistFlowModule (0 : Fin 1) rfl Ψ ![α] ρ).carrier} (hz : IsTwistSingular p Ψ α ρ o z)
    (hw : IsTwistWeightVector p Ψ α ρ z) : ∃ c : K, z = c • lowestTwist rfl Ψ ρ (isFlowShape_one α) ht₀ := by
  classical
  have : CharZero K := algebraRat.charZero K
  by_cases hz0 : z = 0
  · exact ⟨0, by rw [hz0, zero_smul]⟩
  -- the nonnegative flowed modes of the roots `Ê_{a,r₀}` annihilate `z`
  have hroot : ∀ (a : I) (n : ℤ), 0 ≤ n →
      (oneTwist Ψ α ρ).mod.act n (reductionRoot p (0 : Fin 1) Ψ rfl a) z = 0 := by
    intro a n hn
    rcases eq_or_lt_of_le hn with rfl | hn'
    · obtain ⟨-, -, h3⟩ := List.pairwise_append.mp hz.2
      exact h3 _ (List.mem_map_of_mem (ho.mem a)) _ (List.mem_singleton_self _)
    · have h := hz.1 (.inr a, .inl 0) (n - 1).toNat
      rwa [show ((n - 1).toNat : ℤ) + 1 = n by omega] at h
  -- the energy and the charge, and the basis adapted to the letters of the twist and of the odd word
  obtain ⟨d, c, hd, hc, hdc⟩ := energy_add_charge_of_singular hΨ hρ ho hz0 hz.1 hz.2 hw
  obtain ⟨lt, hlt, W, B, hW, hpw, horder, hB⟩ := exists_twistBasis_theta (p := p) Ψ α ρ
  -- `z` is a vector `e^{-1} [Θ t]`
  obtain ⟨t, hzt⟩ := exists_eq_lowestTwistLin B hB fun kb hkb =>
    ⟨exponent_eq_zero_of_repr_ne_zero B hB hroot kb hkb,
      eq_oneOdd_of_repr_ne_zero B hB hroot horder hW hpw hd hc hdc hρ.sum_wt kb hkb⟩
  -- `t` is a top vector: the flowed mode `α` of `Ê_{a,r₀}` is its unflowed zero mode
  have htop : IsTwistTop ρ t := by
    refine ⟨fun a i => ?_, fun c' d' h => absurd h (by omega)⟩
    rw [Fin.fin_one_eq_zero i]
    obtain ⟨ε, hε, h⟩ := exists_act_reductionRoot_lowestTwistLin Ψ α ρ a
    have h1 := hroot a α (Nat.cast_nonneg α)
    rw [hzt, h] at h1
    exact lowestTwistLin_injective Ψ α ρ hΨ (((smul_eq_zero.mp h1).resolve_left hε).trans (map_zero _).symm)
  have hzt' : z = lowestTwist rfl Ψ ρ (isFlowShape_one α) htop := hzt.trans (lowestTwistLin_eq Ψ α ρ htop)
  -- `t` is a highest vector for `o`
  have hhigh : o.Pairwise fun a b => ρ.op (.inr a, .inr b) t = 0 := by
    refine ho.pairwise_iff.mpr fun a b hab => ?_
    have hab' : a ≠ b := fun e => by rw [e] at hab; exact lt_irrefl _ hab
    obtain ⟨h1, -, -⟩ := List.pairwise_append.mp hz.2
    have h2 : (oneTwist Ψ α ρ).mod.act 0 (oneCurr p Ψ (.inr a, .inr b)) z = 0 :=
      (ho.pairwise_iff.mp (List.pairwise_map.mp h1)) a b hab
    obtain ⟨ε, hε, e⟩ := act_zero_oneCurr_lowestTwist Ψ α htop hab'
    rw [hzt', e] at h2
    by_contra hne
    exact lowestTwist_ne_zero rfl Ψ ρ (isFlowShape_one α) hΨ (isTwistTop_op htop a b) hne
      ((smul_eq_zero.mp h2).resolve_left hε)
  -- `t` is a multiple of `t₀`
  obtain ⟨c', hc'⟩ := eq_smul_of_pairwise_op_eq_zero hρ.1 (isOrder_rowOrder ho) h0
    (pairwise_rowOrder_of_isTwistTop htop hhigh) (pairwise_rowOrder_of_isTwistTop ht₀ hh)
  refine ⟨c', ?_⟩
  rw [hzt, hc', map_smul, lowestTwistLin_eq Ψ α ρ ht₀]


omit hρ in
/-- **The piece of the least value of `2E - C`.** For irrational `Ψ` a nonzero subspace `S` of `T(A)` that is stable
under the modes of the reduction and under the energy `E_T` has a nonzero piece `S ∩ T(A)_{d₀,c₀}`, `T(A)_{d,c}` the
joint eigenspaces of the energy and the charge, such that the pieces with a smaller value of `2d - c` are zero. -/
private theorem exists_least_twistPiece (S : Submodule K (twistFlowModule (0 : Fin 1) rfl Ψ ![α] ρ).carrier)
    (hS : ∀ (m : ℤ) (c : HookReduction p (0 : Fin 1) Ψ), ∀ v ∈ S,
      (twistFlowModule (0 : Fin 1) rfl Ψ ![α] ρ).mod.act m c v ∈ S)
    (hE : ∀ v ∈ S, twistEnergy rfl Ψ ρ (isFlowShape_one α) v ∈ S) (hS0 : S ≠ ⊥) :
    ∃ d₀ c₀ : ℤ, S ⊓ jointEigen (twistEnergy rfl Ψ ρ (isFlowShape_one α)) (twistCharge (g := ![α]) rfl Ψ ρ) d₀ c₀ ≠ ⊥ ∧
      ∀ d c : ℤ, 2 * d - c < 2 * d₀ - c₀ → ∀ v ∈ S,
        v ∈ jointEigen (twistEnergy rfl Ψ ρ (isFlowShape_one α)) (twistCharge (g := ![α]) rfl Ψ ρ) d c → v = 0 := by
  have : CharZero K := algebraRat.charZero K
  -- `S` is the sum of its pieces for the energy and the charge
  have hdec : S ≤ ⨆ dc : ℤ × ℤ, S ⊓ jointEigen (twistEnergy rfl Ψ ρ (isFlowShape_one α))
      (twistCharge (g := ![α]) rfl Ψ ρ) dc.1 dc.2 := by
    refine Cohomology.le_iSup_inf (D := fun b : Bool => if b then twistEnergy rfl Ψ ρ (isFlowShape_one α) else
      twistCharge (g := ![α]) rfl Ψ ρ) (μ := fun dc b => if b then ((dc.1 : ℤ) : K) else ((dc.2 : ℤ) : K))
      (fun dc dc' h => ?_) (fun dc v hv b => ?_) ?_ (fun b v hv => ?_)
    · have h1 := congrFun h true
      have h2 := congrFun h false
      simp only [ite_true, Bool.false_eq_true, ite_false, Int.cast_inj] at h1 h2
      exact Prod.ext h1 h2
    · obtain ⟨hd, hc⟩ := Submodule.mem_inf.mp hv
      cases b
      · exact Module.End.mem_eigenspace_iff.mp hc
      · exact Module.End.mem_eigenspace_iff.mp hd
    · rw [iSup_prod]
      exact iSup_jointEigen_twistEnergy rfl Ψ ρ (isFlowShape_one α)
    · cases b
      · exact hS 0 _ v hv
      · exact hE v hv
  obtain ⟨dc, hdc⟩ : ∃ dc : ℤ × ℤ, S ⊓ jointEigen (twistEnergy rfl Ψ ρ (isFlowShape_one α))
      (twistCharge (g := ![α]) rfl Ψ ρ) dc.1 dc.2 ≠ ⊥ := by
    by_contra h
    push Not at h
    exact hS0 (eq_bot_iff.mpr (hdec.trans (iSup_le fun dc => (h dc).le)))
  -- the piece with the least value of `2E - C`, which is bounded below
  obtain ⟨E₂, hE₂⟩ := exists_twistJointEigen_two_eq_bot (ρ' := ρ) rfl (isFlowShape_one α) hΨ
  obtain ⟨φ₀, ⟨d₀, c₀, hφ₀, hne⟩, hmin⟩ := Int.exists_least_of_bdd
    (P := fun φ => ∃ d c : ℤ, 2 * d - c = φ ∧ S ⊓ jointEigen (twistEnergy rfl Ψ ρ (isFlowShape_one α))
      (twistCharge (g := ![α]) rfl Ψ ρ) d c ≠ ⊥)
    ⟨E₂, fun φ ⟨d, c, hdc, hne⟩ => by
      by_contra hlt
      exact hne (by rw [hE₂ d c (by omega), inf_bot_eq])⟩ ⟨_, dc.1, dc.2, rfl, hdc⟩
  refine ⟨d₀, c₀, hne, fun d c hlt v hv hv' => ?_⟩
  by_contra h0
  exact absurd (hmin _ ⟨d, c, rfl, (Submodule.ne_bot_iff _).mpr ⟨v, Submodule.mem_inf.mpr ⟨hv, hv'⟩, h0⟩⟩)
    (not_le.mpr (hφ₀ ▸ hlt))

omit hΨ hρ [Finite J] in
/-- The weight spaces of the module with the twist for one column: the common eigenspaces of the zero modes of the
currents `Ê_aa` of `𝔤𝔩(M|L)`. -/
private theorem mem_moduleWtSpace_oneTwist_iff (l : I → ℤ) (v : (oneTwist Ψ α ρ).carrier) :
    v ∈ moduleWtSpace (reductionCurrents p (0 : Fin 1) Ψ) (oneTwist Ψ α ρ).mod l ↔
      ∀ a, (oneTwist Ψ α ρ).mod.act 0 (oneCurr p Ψ (.inr a, .inr a)) v = ((l a : ℤ) : K) • v := by
  simp only [moduleWtSpace, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero]
  rfl

omit hρ in
/-- **A weight vector of the greatest height.** Let `Ψ` be irrational, let `W = S ∩ T(A)_{d₀,c₀}` be a nonzero piece of
a subspace `S` of the module with the twist that is stable under the zero modes of the reduction, and let `n` be a
function on the indices of `𝔤𝔩(M|L)`. Then `W` contains a nonzero weight vector of a weight `l₀` whose height
`∑_a n(a) l₀(a)` is the greatest among the weights of `W`. -/
private theorem exists_twistWeightVector_greatest (n : I → ℤ)
    (S : Submodule K (twistFlowModule (0 : Fin 1) rfl Ψ ![α] ρ).carrier)
    (hS : ∀ c : HookReduction p (0 : Fin 1) Ψ, ∀ v ∈ S, (twistFlowModule (0 : Fin 1) rfl Ψ ![α] ρ).mod.act 0 c v ∈ S)
    {d₀ c₀ : ℤ} (hne : S ⊓
      jointEigen (twistEnergy rfl Ψ ρ (isFlowShape_one α)) (twistCharge (g := ![α]) rfl Ψ ρ) d₀ c₀ ≠ ⊥) :
    ∃ (l₀ : I → ℤ) (z : (oneTwist Ψ α ρ).carrier), z ∈ S ∧
      z ∈ jointEigen (twistEnergy rfl Ψ ρ (isFlowShape_one α)) (twistCharge (g := ![α]) rfl Ψ ρ) d₀ c₀ ∧
      z ∈ moduleWtSpace (reductionCurrents p (0 : Fin 1) Ψ) (oneTwist Ψ α ρ).mod l₀ ∧ z ≠ 0 ∧
      ∀ l : I → ℤ,
        S ⊓ jointEigen (twistEnergy rfl Ψ ρ (isFlowShape_one α)) (twistCharge (g := ![α]) rfl Ψ ρ) d₀ c₀ ⊓
          moduleWtSpace (reductionCurrents p (0 : Fin 1) Ψ) (oneTwist Ψ α ρ).mod l ≠ ⊥ →
        ∑ a, n a * l a ≤ ∑ a, n a * l₀ a := by
  have : CharZero K := algebraRat.charZero K
  -- the piece `W` is finite dimensional and stable under the zero modes of the currents of `𝔤𝔩(M|L)`
  set W := S ⊓ jointEigen (twistEnergy rfl Ψ ρ (isFlowShape_one α)) (twistCharge (g := ![α]) rfl Ψ ρ) d₀ c₀ with hW
  have hWfin : FiniteDimensional K W := by
    have := finiteDimensional_twistJointEigen rfl Ψ ρ (isFlowShape_one α) hΨ d₀ c₀
    exact Submodule.finiteDimensional_of_le inf_le_right
  have hWdiag : ∀ (a : I), ∀ v ∈ W, (oneTwist Ψ α ρ).mod.act 0 (oneCurr p Ψ (.inr a, .inr a)) v ∈ W := fun a v hv => by
    obtain ⟨hv1, hv2⟩ := Submodule.mem_inf.mp hv
    refine Submodule.mem_inf.mpr ⟨hS _ v hv1, ?_⟩
    have h := act_oneCurr_mem_jointEigen (.inr a, .inr a) 0 hv2
    simpa [oneCharge] using h
  -- the weights: `W` is the sum of its weight spaces
  have hWdec : W ≤ ⨆ l : I → ℤ, W ⊓ moduleWtSpace (reductionCurrents p (0 : Fin 1) Ψ) (oneTwist Ψ α ρ).mod l :=
    Cohomology.le_iSup_inf (D := fun a : I => (oneTwist Ψ α ρ).mod.act 0 (oneCurr p Ψ (.inr a, .inr a)))
      (μ := fun l a => ((l a : ℤ) : K)) (fun l l' h => funext fun a => Int.cast_injective (congrFun h a))
      (fun l v hv a => (mem_moduleWtSpace_oneTwist_iff l v).mp hv a)
      (iSup_moduleWtSpace_twistFlowModule (g := ![α]) rfl Ψ ρ) hWdiag
  -- the height `∑_a n(a) l(a)` of a weight is an eigenvalue of an operator on `W`
  let H : Module.End K (oneTwist Ψ α ρ).carrier :=
    ∑ a, ((n a : ℤ) : K) • (oneTwist Ψ α ρ).mod.act 0 (oneCurr p Ψ (.inr a, .inr a))
  have hHW : ∀ v ∈ W, H v ∈ W := fun v hv => by
    simp only [H, LinearMap.sum_apply, LinearMap.smul_apply]
    exact W.sum_mem fun a _ => W.smul_mem _ (hWdiag a v hv)
  have hHwt : ∀ (l : I → ℤ) (v : (oneTwist Ψ α ρ).carrier),
      v ∈ moduleWtSpace (reductionCurrents p (0 : Fin 1) Ψ) (oneTwist Ψ α ρ).mod l →
        H v = ((∑ a, n a * l a : ℤ) : K) • v := fun l v hv => by
    simp only [H, LinearMap.sum_apply, LinearMap.smul_apply, (mem_moduleWtSpace_oneTwist_iff l v).mp hv, smul_smul,
      ← Finset.sum_smul]
    push_cast
    rfl
  -- so the heights of the weights of `W` are finitely many
  obtain ⟨h₀, ⟨l₀, hl₀, hne₀⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun h => ∃ l : I → ℤ, ∑ a, n a * l a = h ∧
      W ⊓ moduleWtSpace (reductionCurrents p (0 : Fin 1) Ψ) (oneTwist Ψ α ρ).mod l ≠ ⊥)
    (by
      have hfin := Module.End.finite_hasEigenvalue (H.restrict hHW)
      obtain ⟨b, hb⟩ := (hfin.preimage (Int.cast_injective (α := K)).injOn).bddAbove
      refine ⟨b, fun h ⟨l, hl, hne⟩ => hb ?_⟩
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      obtain ⟨hvW, hvl⟩ := Submodule.mem_inf.mp hv
      refine Module.End.hasEigenvalue_of_hasEigenvector (x := ⟨v, hvW⟩) ⟨?_, fun h0 => hv0 (congrArg Subtype.val h0)⟩
      refine Module.End.mem_eigenspace_iff.mpr (Subtype.ext ?_)
      rw [← hl]
      exact hHwt l v hvl)
    (by
      obtain ⟨l, hl⟩ : ∃ l : I → ℤ,
          W ⊓ moduleWtSpace (reductionCurrents p (0 : Fin 1) Ψ) (oneTwist Ψ α ρ).mod l ≠ ⊥ := by
        by_contra h
        push Not at h
        exact hne (eq_bot_iff.mpr (hWdec.trans (iSup_le fun l => (h l).le)))
      exact ⟨_, l, rfl, hl⟩)
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne₀
  obtain ⟨hzW, hzl⟩ := Submodule.mem_inf.mp hz
  obtain ⟨hzS, hzJ⟩ := Submodule.mem_inf.mp hzW
  exact ⟨l₀, z, hzS, hzJ, hzl, hz0, fun l hl => hl₀ ▸ hmax _ ⟨l, rfl, hl⟩⟩

/-- **Nonzero submodules contain singular vectors.** Let `Ψ` be irrational and `ρ` of contravariant type. A
nonzero subspace of the module with the twist that is stable under all modes of the reduction and under the energy
`E_T` contains a nonzero singular weight vector, for every order `o`. -/
theorem exists_isTwistSingular_mem {o : List I} (ho : IsOrder o)
    (S : Submodule K (twistFlowModule (0 : Fin 1) rfl Ψ ![α] ρ).carrier)
    (hS : ∀ (m : ℤ) (c : HookReduction p (0 : Fin 1) Ψ), ∀ v ∈ S,
      (twistFlowModule (0 : Fin 1) rfl Ψ ![α] ρ).mod.act m c v ∈ S)
    (hE : ∀ v ∈ S, twistEnergy rfl Ψ ρ (isFlowShape_one α) v ∈ S) (hS0 : S ≠ ⊥) :
    ∃ z ∈ S, z ≠ 0 ∧ IsTwistSingular p Ψ α ρ o z ∧ IsTwistWeightVector p Ψ α ρ z := by
  have : CharZero K := algebraRat.charZero K
  -- the nonzero piece `W = S ∩ T(A)_{d₀,c₀}` with the least value of `2E - C`
  obtain ⟨d₀, c₀, hne, hlow⟩ := exists_least_twistPiece hΨ S hS hE hS0
  -- in `W` a weight vector `z` of the greatest height `-∑_a n(a) l(a)`, `n(a)` the position of `a` in the order
  let n : I → ℤ := fun a => -(o.idxOf a : ℤ)
  obtain ⟨l₀, z, hzS, hzJ, hzl, hz0, hmax⟩ := exists_twistWeightVector_greatest hΨ n S (fun c => hS 0 c) hne
  -- a mode that lowers `2E - C` annihilates `z`
  have hzero : ∀ (x : Row 1 I × Row 1 I) (k : ℤ), 2 * (d₀ - k) - (c₀ + oneCharge x) < 2 * d₀ - c₀ →
      (oneTwist Ψ α ρ).mod.act k (oneCurr p Ψ x) z = 0 := fun x k hk =>
    hlow _ _ hk _ (hS k _ z hzS) (act_oneCurr_mem_jointEigen x k hzJ)
  refine ⟨z, hzS, hz0, ⟨fun x m => ?_, ?_⟩, fun x => ?_⟩
  · -- the positive modes
    refine hzero x _ ?_
    have := neg_one_le_oneCharge x
    omega
  · refine List.pairwise_append.mpr ⟨List.pairwise_map.mpr (ho.pairwise_iff.mpr fun a b hab => ?_),
      List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
    · -- the zero modes of `E_ab`, `a` before `b`: they raise the height
      by_contra h0
      have hv : (oneTwist Ψ α ρ).mod.act 0 (oneCurr p Ψ (.inr a, .inr b)) z ∈
          S ⊓ jointEigen (twistEnergy rfl Ψ ρ (isFlowShape_one α)) (twistCharge (g := ![α]) rfl Ψ ρ) d₀ c₀ ⊓
            moduleWtSpace (reductionCurrents p (0 : Fin 1) Ψ) (oneTwist Ψ α ρ).mod
              (fun c => l₀ c + oneWt c (.inr a, .inr b)) := by
        refine Submodule.mem_inf.mpr ⟨Submodule.mem_inf.mpr ⟨hS 0 _ z hzS, ?_⟩,
          act_oneCurr_mem_moduleWtSpace _ 0 hzl⟩
        have h := act_oneCurr_mem_jointEigen (.inr a, .inr b) 0 hzJ
        simpa [oneCharge] using h
      have h1 := hmax _ ((Submodule.ne_bot_iff _).mpr ⟨_, hv, h0⟩)
      have hab' : a ≠ b := fun h => by rw [h] at hab; exact lt_irrefl _ hab
      have h2 : ∑ c, n c * (l₀ c + oneWt c ((.inr a, .inr b) : Row 1 I × Row 1 I)) =
          ∑ c, n c * l₀ c + (n a - n b) := by
        simp only [mul_add, Finset.sum_add_distrib, oneWt, mul_sub, mul_ite, mul_one, mul_zero,
          Sum.inr.injEq, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [h2] at h1
      simp only [n] at h1
      omega
    · -- the zero modes of `E_{a r₀}`: they lower `2E - C`
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
      rw [List.mem_singleton.mp hy]
      refine hzero _ 0 ?_
      simp only [oneCharge, Sum.elim_inr, Sum.elim_inl]
      omega
  · -- the weights
    rcases x with i | a
    · rw [Fin.fin_one_eq_zero i]
      obtain ⟨-, hc⟩ := Submodule.mem_inf.mp hzJ
      exact ⟨_, eq_sub_smul_of_eq (act_rootRoot_twist hρ.sum_wt z) (Module.End.mem_eigenspace_iff.mp hc)⟩
    · exact ⟨_, (mem_moduleWtSpace_oneTwist_iff l₀ z).mp hzl a⟩


/-- **Every nonzero submodule contains the lowest vector.** Let `Ψ` be irrational, `ρ` of contravariant type, and
`t₀ ≠ 0` a top vector that is a highest vector of `𝔤𝔩(M|L)` for an order `o`. A nonzero subspace of the module with the
twist that is stable under all modes of the reduction and under the energy `E_T` contains `w₀[t₀]`. -/
theorem lowestTwist_mem_of_ne_bot {o : List I} (ho : IsOrder o) {t₀ : J →₀ K} (ht₀ : IsTwistTop ρ t₀) (h0 : t₀ ≠ 0)
    (hh : o.Pairwise fun a b => ρ.op (.inr a, .inr b) t₀ = 0)
    (S : Submodule K (twistFlowModule (0 : Fin 1) rfl Ψ ![α] ρ).carrier)
    (hS : ∀ (m : ℤ) (c : HookReduction p (0 : Fin 1) Ψ), ∀ v ∈ S,
      (twistFlowModule (0 : Fin 1) rfl Ψ ![α] ρ).mod.act m c v ∈ S)
    (hE : ∀ v ∈ S, twistEnergy rfl Ψ ρ (isFlowShape_one α) v ∈ S) (hS0 : S ≠ ⊥) :
    lowestTwist rfl Ψ ρ (isFlowShape_one α) ht₀ ∈ S := by
  -- a nonzero singular weight vector of `S` is a nonzero multiple of `w₀[t₀]`
  obtain ⟨z, hzS, hz0, hz, hw⟩ := exists_isTwistSingular_mem hΨ hρ ho S hS hE hS0
  obtain ⟨c, rfl⟩ := eq_smul_lowestTwist_of_isTwistSingular hΨ hρ ho ht₀ h0 hh hz hw
  have hc : c ≠ 0 := by
    rintro rfl
    exact hz0 (zero_smul K _)
  have h := S.smul_mem c⁻¹ hzS
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h

/-- **The lowest vector is singular, for irrational `Ψ` and `ρ` of contravariant type.** Let `t ≠ 0` be a top vector
that is a highest vector of `𝔤𝔩(M|L)` for the order `o`. Then `w₀[t]` is singular for the order `o` followed by `r₀`:
the module has a nonzero singular weight vector (`exists_isTwistSingular_mem`), and it is a nonzero multiple of `w₀[t]`
(`eq_smul_lowestTwist_of_isTwistSingular`). -/
theorem isTwistSingular_lowestTwist_of_irrational {o : List I} (ho : IsOrder o) {t : J →₀ K} (ht : IsTwistTop ρ t)
    (h0 : t ≠ 0) (hh : o.Pairwise fun a b => ρ.op (.inr a, .inr b) t = 0) :
    IsTwistSingular p Ψ α ρ o (lowestTwist rfl Ψ ρ (isFlowShape_one α) ht) := by
  obtain ⟨z, -, hz0, hz, hw⟩ := exists_isTwistSingular_mem hΨ hρ ho ⊤ (fun _ _ _ _ => Submodule.mem_top)
    (fun _ _ => Submodule.mem_top) ((Submodule.ne_bot_iff _).mpr ⟨_, Submodule.mem_top,
      lowestTwist_ne_zero rfl Ψ ρ (isFlowShape_one α) hΨ ht h0⟩)
  obtain ⟨c, rfl⟩ := eq_smul_lowestTwist_of_isTwistSingular hΨ hρ ho ht h0 hh hz hw
  have hc : c ≠ 0 := by
    rintro rfl
    exact hz0 (zero_smul K _)
  -- the conditions are linear, and `c ≠ 0`
  refine ⟨fun x m => ?_, ?_⟩
  · have h := hz.1 x m
    rwa [map_smul, smul_eq_zero, or_iff_right hc] at h
  · refine hz.2.imp fun {x y} h => ?_
    rwa [map_smul, smul_eq_zero, or_iff_right hc] at h

end Singular

end W1Infinity.BRST.Hook
