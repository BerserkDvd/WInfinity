module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistLowest
public import W1Infinity.BRST.SpectralFlow.Twist.TwistColumns
public import W1Infinity.BRST.SpectralFlow.Twist.TwistWeights

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The currents of the module with the twist for one column

Let `n = 1`, so that the affine algebra of `𝔭` is the affine algebra `V^Ψ(𝔤𝔩(1+M|L))`, with the row `r₀` of the block
and the indices `I` of `𝔤𝔩(M|L)`. Let `ρ` be a representation of `𝔤𝔩(1+M|L)` with a finite basis, `α` a natural number,
and `X = T(A)` the module with the twist for the flow `α` (`twistFlowModule`): the twist of the Weyl module `V_ρ` with
the spectral flow by `α Ê_{r₀r₀}`, at the modes `e_{u,m} = Ê_{u,r₀}(-m)`, `u ∈ I` even, `1 ≤ m ≤ α`. This file collects
the commutation relations of the currents with the energy, the charge and the weights on `X`, which the description of
the singular vectors of `X` needs (`TwistSingularBasis`, `TwistSingularWords`, `TwistSingular`).

* `oneCurr`: for one column there are no ghosts, so every hatted current `Ê_rs` is closed (`mem_hookClosed_of_one`) and
  has a class in the reduction (`oneHom`); the module with the twist is a module over the affine algebra of `𝔤𝔩(1+M|L)`
  with the flow. `prod_zero_oneCurr`: the zero products of the currents are the brackets of the matrix units.
* `twistEnergy_act_oneCurr`, `twistCharge_act_oneCurr`, `act_diag_act_oneCurr`: **`[E_T, X₍ₖ₎] = -k X₍ₖ₎`,
  `[C_T, X₍ₖ₎] = c(X) X₍ₖ₎` and `[E_bb(0), X₍ₖ₎] = w_b(X) X₍ₖ₎` on `T(A)`** for every current `X` of `𝔤𝔩(1+M|L)`, with
  the charge `c(X) = [x₁ ∈ I] - [x₂ ∈ I]` (`oneCharge`) and the weight `w_b(X) = δ_{x₁ b} - δ_{x₂ b}` (`oneWt`).
* `twistEnergy_eq_act`: **the energy `E_T` is a combination of modes** of the conformal vector and of the charge
  vector, for every number of columns, if `ρ` has a Casimir number and all basis vectors have the same total charge.
* `exists_twistJointEigen_two_eq_bot`: **for irrational `Ψ` the operator `2E_T - C_T` is bounded below on `T(A)`**.
* `act_oneTotal_twist`, `act_rootRoot_twist`: if all basis vectors of `ρ` have the same total charge, **the identity
  matrix `∑_x E_xx` acts on `T(A)` by a number**, so the zero mode of `E_{r₀r₀}` is a number minus the charge `C_T`.
* `act_oneCurr_mem_jointEigen`, `act_oneCurr_mem_moduleWtSpace`: the modes of the currents map joint eigenvectors of
  the energy and the charge, and weight vectors, to such vectors.

*Proofs.* On `A` the energy is `flowLineEnergy` on the closed vectors, and the flowed mode `k` of `Ê_rs` is the
unflowed mode `k + f_r - f_s`; for one column the gaps of the rows in `flowLineEnergy` are the flows `f_r`, so
`[E, X₍ₖ₎] = -k X₍ₖ₎` (`flowEnergy_act_oneCurr`), and the relation passes to the tower
(`ModeLocalization.towerOp_comm_act`). The charge and the weights are zero modes of even currents, which act by
derivations. `twistEnergy_eq_act` is `two_act_one_reductionStress` extended along the tower
(`Twisting.towerOp_eq_of_eq_act`). The bound of `2E - C` is the bound of `exists_flowBasis_towerPow` on the basis
`e^{-(k+1)} b_i` of `T(A)`, since every exponent adds `(k_j + 1)(2(α - m_j) + 1) ≥ 0`. The identity matrix acts on the
Weyl module by the total charge `e` of the basis vectors of `ρ` (`sum_prod_neg_weyl`: the currents have the total weight
zero), the flow adds the constants `κ_x`, and the scalar extends along the tower.
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

/-! ### The currents for one column -/

section Currents

variable {K : Type u} [Field K] [Algebra ℚ K] {I : Type} [Fintype I] [DecidableEq I] (p : I → Parity) (Ψ : K)

/-- **The current `Ê_xy` for one column**, as an element of the reduction, which is the affine algebra of
`𝔤𝔩(1+M|L)`. -/
def oneCurr (x : Row 1 I × Row 1 I) : HookReduction p (0 : Fin 1) Ψ :=
  hookClass p 0 Ψ ⟨neg p 0 Ψ x.1 x.2, mem_hookClosed_of_one p Ψ _⟩

/-- **The currents of one column as a homomorphism**: the inclusion of the affine algebra of `𝔤𝔩(1+M|L)` into the
reduction, `v ↦ [v]`. -/
def oneHom : VertexAlgHom K (NegAlgebra p (0 : Fin 1) Ψ) (HookReduction p (0 : Fin 1) Ψ) :=
  (hookClass p (0 : Fin 1) Ψ).comp (closedOne p Ψ)

/-- The current `Ê_xy` is the class of the hatted current. -/
theorem oneCurr_eq (x : Row 1 I × Row 1 I) : oneCurr p Ψ x = oneHom p Ψ (neg p (0 : Fin 1) Ψ x.1 x.2) := rfl

/-- The currents for one column are homogeneous. -/
theorem proj_oneCurr (x : Row 1 I × Row 1 I) :
    proj (𝕜 := K) (rowParity p x.1 + rowParity p x.2) (oneCurr p Ψ x) = oneCurr p Ψ x := by
  rw [oneCurr_eq, ← VertexAlgHom.map_proj, neg_homog]

/-- The zero products of the currents for one column. -/
theorem prod_zero_oneCurr (x y : Row 1 I × Row 1 I) :
    prod (𝕜 := K) 0 (oneCurr p Ψ x) (oneCurr p Ψ y) =
      (if x.2 = y.1 then oneCurr p Ψ (x.1, y.2) else 0) -
        Parity.koszulSign K (rowParity p x.1 + rowParity p x.2) (rowParity p y.1 + rowParity p y.2) •
          (if y.2 = x.1 then oneCurr p Ψ (y.1, x.2) else 0) := by
  rw [oneCurr_eq, oneCurr_eq, ← VertexAlgHom.map_prod, neg_zero p (0 : Fin 1) Ψ (deg_one_column x).le
    (deg_one_column y).le, map_sub, map_smul]
  split_ifs <;> simp [oneCurr_eq]

/-- The currents of `𝔤𝔩(M|L)` are currents for one column. -/
theorem reductionCurr_eq_oneCurr (a b : I) : reductionCurr p (0 : Fin 1) Ψ (a, b) = oneCurr p Ψ (.inr a, .inr b) :=
  rfl

/-- The roots are currents for one column. -/
theorem reductionRoot_eq_oneCurr (u : I) : reductionRoot p (0 : Fin 1) Ψ rfl u = oneCurr p Ψ (.inr u, .inl 0) := rfl

/-- **The charge of a matrix unit** of `𝔤𝔩(1+M|L)` for `J = ∑_{a ∈ I} E_aa`: `[x₁ ∈ I] - [x₂ ∈ I]`. -/
def oneCharge (x : Row 1 I × Row 1 I) : ℤ :=
  Sum.elim (fun _ => 0) (fun _ => 1) x.1 - Sum.elim (fun _ => 0) (fun _ => 1) x.2

/-- The weight of a matrix unit for `E_bb`, `b ∈ I`: `δ_{x₁ b} - δ_{x₂ b}`. -/
def oneWt (b : I) (x : Row 1 I × Row 1 I) : ℤ := (if x.1 = .inr b then 1 else 0) - if x.2 = .inr b then 1 else 0

/-- The zero mode of `E_bb` multiplies the current `E_x` by its weight. -/
theorem prod_diag_oneCurr (b : I) (x : Row 1 I × Row 1 I) :
    prod (𝕜 := K) 0 (oneCurr p Ψ (.inr b, .inr b)) (oneCurr p Ψ x) = (oneWt b x : K) • oneCurr p Ψ x := by
  rw [prod_zero_oneCurr]
  obtain ⟨r, s⟩ := x
  simp only [oneWt, Parity.koszulSign_even_left, Parity.add_self, one_smul]
  by_cases h1 : r = Sum.inr b <;> by_cases h2 : s = Sum.inr b
  · subst h1; subst h2; simp
  · subst h1; simp [h2]
  · have h1' : ¬(Sum.inr b : Row 1 I) = r := fun h => h1 h.symm
    subst h2; simp [h1, h1']
  · have h1' : ¬(Sum.inr b : Row 1 I) = r := fun h => h1 h.symm
    simp [h2, h1, h1']

/-- The charge vector multiplies the current `E_x` by its charge. -/
theorem prod_reductionCharge_oneCurr (x : Row 1 I × Row 1 I) :
    prod (𝕜 := K) 0 (reductionCharge p (0 : Fin 1) Ψ) (oneCurr p Ψ x) = (oneCharge x : K) • oneCurr p Ψ x := by
  rw [reductionCharge, map_sum, LinearMap.sum_apply]
  simp only [reductionCurr_eq_oneCurr, prod_diag_oneCurr, ← Finset.sum_smul]
  congr 1
  obtain ⟨r, s⟩ := x
  rcases r with r | r <;> rcases s with s | s <;> simp [oneWt, oneCharge]

end Currents

/-! ### Commutation relations on `T(A)` -/

section Commutators

variable {K : Type u} [Field K] [Algebra ℚ K] {I J : Type} [Fintype I] [DecidableEq I] {p : I → Parity} {Ψ : K}
  {α : ℕ} {ρ : GlRep K (rowParity (n := 1) p) J} [Finite J]

/-- **The energy and the currents for one column**: `[E, X₍ₖ₎] = -k X₍ₖ₎` on the reduction with the flow, for every
current `X` of `𝔤𝔩(1+M|L)`. -/
theorem flowEnergy_act_oneCurr (x : Row 1 I × Row 1 I) (k : ℤ) (c : flowCohomology (0 : Fin 1) ![α] Ψ ρ 0) :
    flowEnergy Ψ ρ (isFlowShape_one α) ((flowModule (0 : Fin 1) ![α] Ψ ρ 0).act k (oneCurr p Ψ x) c) =
      (flowModule (0 : Fin 1) ![α] Ψ ρ 0).act k (oneCurr p Ψ x) (flowEnergy Ψ ρ (isFlowShape_one α) c) -
        (k : K) • (flowModule (0 : Fin 1) ![α] Ψ ρ 0).act k (oneCurr p Ψ x) c := by
  obtain ⟨v, rfl⟩ := ((isFlowShape_one α).closedFlowClass_bijective (0 : Fin 1) Ψ ρ).2 c
  have h := closedFlowClass_act (0 : Fin 1) ![α] Ψ ρ k ⟨neg p (0 : Fin 1) Ψ x.1 x.2, mem_hookClosed_of_one p Ψ _⟩
  rw [oneCurr, ← h, flowEnergy_closedFlowClass, flowEnergy_closedFlowClass, ← h, ← map_smul, ← map_sub]
  congr 1
  refine Subtype.ext ?_
  have hd : deg (0 : Fin 1) (x.1, x.2) ≤ 0 := (deg_one_column _).le
  change flowLineEnergy (0 : Fin 1) ![α] Ψ ρ ((flowAct (0 : Fin 1) ![α] Ψ ρ).act k (neg p (0 : Fin 1) Ψ x.1 x.2) v.1) =
    (flowAct (0 : Fin 1) ![α] Ψ ρ).act k (neg p (0 : Fin 1) Ψ x.1 x.2) (flowLineEnergy (0 : Fin 1) ![α] Ψ ρ v.1) -
      (k : K) • (flowAct (0 : Fin 1) ![α] Ψ ρ).act k (neg p (0 : Fin 1) Ψ x.1 x.2) v.1
  rw [flowAct_neg (0 : Fin 1) ![α] Ψ ρ hd, flowAct_neg (0 : Fin 1) ![α] Ψ ρ hd, negIncl_neg (0 : Fin 1) Ψ ρ hd,
    Voa.prod_gen, Voa.prod_gen, map_add, flowLineEnergy_inl]
  -- for one column the gaps of the rows are their flows, so the coefficient is `-k`
  have h3 : ((rowGap I ![α] x.1 - rowGap I ![α] x.2 - (k + (rowFlow I ![α] x.1 - rowFlow I ![α] x.2)) : ℤ) : K) =
      -(k : K) := by
    obtain ⟨r, s⟩ := x
    rcases r with r | r <;> rcases s with s | s
    · obtain rfl := Fin.fin_one_eq_zero r
      obtain rfl := Fin.fin_one_eq_zero s
      simp [rowGap, rowFlow]
    · obtain rfl := Fin.fin_one_eq_zero r
      simp [rowGap, rowFlow]
    · obtain rfl := Fin.fin_one_eq_zero s
      simp [rowGap, rowFlow]
    · simp [rowGap, rowFlow]
  rw [h3]
  split_ifs with h4 h5 <;> (try subst h4) <;> simp only [map_smul, map_zero] <;> module

/-- The energy and the currents for one column as an identity of operators on the reduction. -/
theorem flowEnergy_mul_oneCurr (x : Row 1 I × Row 1 I) (k : ℤ) :
    flowEnergy Ψ ρ (isFlowShape_one α) * (flowModule (0 : Fin 1) ![α] Ψ ρ 0).act k (oneCurr p Ψ x) =
      (flowModule (0 : Fin 1) ![α] Ψ ρ 0).act k (oneCurr p Ψ x) * flowEnergy Ψ ρ (isFlowShape_one α) +
        (-(k : K)) • (flowModule (0 : Fin 1) ![α] Ψ ρ 0).act k (oneCurr p Ψ x) := LinearMap.ext fun c => by
  rw [mul_apply_eq_comp, flowEnergy_act_oneCurr, LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply,
    neg_smul, sub_eq_add_neg]

variable (Ψ α ρ) in
/-- The module with the twist for one column. -/
abbrev oneTwist : ModeLocalization.BundledSignedModule K (HookReduction p (0 : Fin 1) Ψ) :=
  twistFlowModule (0 : Fin 1) rfl Ψ ![α] ρ

/-- **`[E_T, X₍ₖ₎] = -k X₍ₖ₎` on `T(A)`** for every current `X` of `𝔤𝔩(1+M|L)`. -/
theorem twistEnergy_act_oneCurr (x : Row 1 I × Row 1 I) (k : ℤ) (v : (oneTwist Ψ α ρ).carrier) :
    twistEnergy rfl Ψ ρ (isFlowShape_one α) ((oneTwist Ψ α ρ).mod.act k (oneCurr p Ψ x) v) =
      (oneTwist Ψ α ρ).mod.act k (oneCurr p Ψ x) (twistEnergy rfl Ψ ρ (isFlowShape_one α) v) -
        (k : K) • (oneTwist Ψ α ρ).mod.act k (oneCurr p Ψ x) v := by
  have h2 := LinearMap.congr_fun (ModeLocalization.towerOp_comm_act (twistData p (0 : Fin 1) Ψ rfl ![α])
    (flowBundled (0 : Fin 1) ![α] Ψ ρ) (flowEnergy Ψ ρ (isFlowShape_one α)) _
    (fun _ hD => flowEnergy_mul_twistDatum Ψ ρ (isFlowShape_one α) rfl hD) (flowEnergy_mul_oneCurr x k)) v
  change twistEnergy rfl Ψ ρ (isFlowShape_one α) ((oneTwist Ψ α ρ).mod.act k (oneCurr p Ψ x) v) =
      (oneTwist Ψ α ρ).mod.act k (oneCurr p Ψ x) (twistEnergy rfl Ψ ρ (isFlowShape_one α) v) +
        (-(k : K)) • (oneTwist Ψ α ρ).mod.act k (oneCurr p Ψ x) v at h2
  rw [h2, neg_smul, ← sub_eq_add_neg]

omit [Finite J] in
/-- **`[C_T, X₍ₖ₎] = c(X) X₍ₖ₎` on `T(A)`**, with the charge `c(X)` of the current. -/
theorem twistCharge_act_oneCurr (x : Row 1 I × Row 1 I) (k : ℤ) (v : (oneTwist Ψ α ρ).carrier) :
    twistCharge (g := ![α]) rfl Ψ ρ ((oneTwist Ψ α ρ).mod.act k (oneCurr p Ψ x) v) =
      (oneTwist Ψ α ρ).mod.act k (oneCurr p Ψ x) (twistCharge (g := ![α]) rfl Ψ ρ v) +
        (oneCharge x : K) • (oneTwist Ψ α ρ).mod.act k (oneCurr p Ψ x) v := by
  rw [twistCharge, act_reductionCharge p Ψ (oneTwist Ψ α ρ).mod (prod_reductionCharge_oneCurr p Ψ x)]

/-- **The weights and the currents on a module**: `[E_bb(0), X₍ₖ₎] = w_b(X) X₍ₖ₎`. -/
theorem act_diag_act_oneCurr {M : Type*} [AddCommGroup M] [Module K M]
    (S : VertexAlgebraTools.VertexSuperModule K (HookReduction p (0 : Fin 1) Ψ) M) (b : I) (x : Row 1 I × Row 1 I)
      (k : ℤ)
    (v : M) : S.act 0 (oneCurr p Ψ (.inr b, .inr b)) (S.act k (oneCurr p Ψ x) v) =
      S.act k (oneCurr p Ψ x) (S.act 0 (oneCurr p Ψ (.inr b, .inr b)) v) +
        (oneWt b x : K) • S.act k (oneCurr p Ψ x) v := by
  have he : proj (𝕜 := K) Parity.even (oneCurr p Ψ (.inr b, .inr b)) = oneCurr p Ψ (.inr b, .inr b) := by
    have h := proj_oneCurr p Ψ (.inr b, .inr b)
    rwa [show rowParity p (.inr b : Row 1 I) + rowParity p (.inr b : Row 1 I) = Parity.even from
      Parity.add_self _] at h
  rw [S.even_zero_act he, prod_diag_oneCurr, map_smul, LinearMap.smul_apply, add_comm]

end Commutators

/-! ### The energy as a combination of modes -/

section Energy

variable {K : Type u} [Field K] [Algebra ℚ K] {I J : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {q : Fin n} (hq : (q : ℕ) = 0) {Ψ : K} {g : Fin n → ℕ} {ρ : GlRep K (rowParity (n := n) p) J} [Finite J]
  (hg : IsFlowShape q g)

/-- **The energy on `T(A)` is a combination of modes**: if `Ψ ≠ 0`, the Casimir operator of `ρ` is the number `c`, and
all basis vectors have the total charge `e`, then `E_T = T₍₁₎ - (n - 1)/2 J₍₀₎ - κ/2` on `T(A)`, where `T` is the
conformal vector of the reduction, `J` the charge vector and `κ = c/Ψ - (n - 1)e - (n - 1) α (M - L) + 2b` the constant
of `two_act_one_reductionStress`. -/
theorem twistEnergy_eq_act {c : K} {e : ℤ} (hc : ∀ v, ρ.casimir v = c • v) (he : ∀ j, ∑ r, ρ.wt j r = e)
    (h0 : Ψ ≠ 0) :
    twistEnergy hq Ψ ρ hg = (1 : K) • (twistFlowModule q hq Ψ g ρ).mod.act 1 (reductionStress p q h0) +
      (-((n : K) - 1) / 2) • (twistFlowModule q hq Ψ g ρ).mod.act 0 (reductionCharge p q Ψ) +
        (-(c * Ψ⁻¹ - ((n : K) - 1) * e - ((n : K) - 1) * ((g q : K) * sdim K p) + 2 * stressConst p q g Ψ) / 2) •
          1 := by
  have : CharZero K := algebraRat.charZero K
  refine Twisting.towerOp_eq_of_eq_act (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) _ _ _ ?_
  refine LinearMap.ext fun x => smul_right_injective _ (two_ne_zero (α := K)) ?_
  have h := two_act_one_reductionStress hq hg hc he h0 x
  change (2 : K) • flowEnergy Ψ ρ hg x =
    (2 : K) • ((1 : K) • (flowModule q g Ψ ρ 0).act 1 (reductionStress p q h0) x +
    (-((n : K) - 1) / 2) • (flowModule q g Ψ ρ 0).act 0 (reductionCharge p q Ψ) x +
      (-(c * Ψ⁻¹ - ((n : K) - 1) * e - ((n : K) - 1) * ((g q : K) * sdim K p) + 2 * stressConst p q g Ψ) / 2) • x)
  linear_combination (norm := module) -h

end Energy

/-! ### The bound of `2E - C` -/

section Bound


/-- **The joint eigenspaces for a basis of joint eigenvectors**, over a field of characteristic zero: the joint
eigenspace of `(D, C)` for `(d, c)` is contained in the span of the basis vectors with these eigenvalues. -/
theorem jointEigen_le_span_basis {K : Type*} [Field K] [CharZero K] {ι V : Type*} [AddCommGroup V] [Module K V]
    (B : Module.Basis ι K V) (D C : Module.End K V) (dd cc : ι → ℤ)
    (h : ∀ i, D (B i) = (dd i : K) • B i ∧ C (B i) = (cc i : K) • B i) (d c : ℤ) :
    jointEigen D C d c ≤ Submodule.span K (B '' {i | dd i = d ∧ cc i = c}) := by
  classical
  -- the coordinates of an operator that is diagonal in the basis
  have key : ∀ (T : Module.End K V) (ee : ι → ℤ), (∀ i, T (B i) = (ee i : K) • B i) → ∀ x i,
      B.repr (T x) i = (ee i : K) * B.repr x i := by
    intro T ee hT x i
    have h1 : (B.coord i).comp T = (ee i : K) • B.coord i := B.ext fun k => by
      rw [LinearMap.comp_apply, hT, map_smul, LinearMap.smul_apply, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, smul_eq_mul]
      split_ifs with hk
      · rw [hk]
      · rw [mul_zero, mul_zero]
    have h2 := LinearMap.congr_fun h1 x
    rwa [LinearMap.comp_apply, LinearMap.smul_apply, Module.Basis.coord_apply, Module.Basis.coord_apply,
      smul_eq_mul] at h2
  intro x hx
  obtain ⟨hxD, hxC⟩ := Submodule.mem_inf.mp hx
  rw [Module.End.mem_eigenspace_iff] at hxD hxC
  rw [← B.linearCombination_repr x, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, ⟨?_, ?_⟩, rfl⟩)
  · have h1 := key D dd (fun i => (h i).1) x i
    rw [hxD, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
    exact_mod_cast (mul_right_cancel₀ (Finsupp.mem_support_iff.mp hi) h1).symm
  · have h1 := key C cc (fun i => (h i).2) x i
    rw [hxC, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
    exact_mod_cast (mul_right_cancel₀ (Finsupp.mem_support_iff.mp hi) h1).symm

variable {K : Type u} [Field K] [Algebra ℚ K] {I J : Type} [Fintype I] [DecidableEq I] {p : I → Parity} {Ψ : K}
  {n : ℕ} {q : Fin n} (hq : (q : ℕ) = 0) {g : Fin n → ℕ} {ρ' : GlRep K (rowParity (n := n) p) J} [Finite J]
  (hg : IsFlowShape q g)

/-- **For irrational `Ψ` the operator `2E_T - C_T` is bounded below on `T(A)`**: there is a number `E₂` such that the
joint eigenspace of the energy and the charge for `(d, c)` is zero if `2d - c < E₂`. -/
theorem exists_twistJointEigen_two_eq_bot (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) :
    ∃ E₂ : ℤ, ∀ d c : ℤ, 2 * d - c < E₂ →
      jointEigen (twistEnergy hq Ψ ρ' hg) (twistCharge hq Ψ ρ') d c = ⊥ := by
  have : CharZero K := algebraRat.charZero K
  obtain ⟨ι, b, dd, cc, hb, hs, hbE, hbC, -, ⟨E₂, hE₂⟩, -⟩ := exists_flowBasis_towerPow hq Ψ ρ' hg hΨ
  have hcomm : ∀ i j, Commute (ModeLocalization.towerE (twistData p q Ψ hq g) (flowBundled q g Ψ ρ') i)
      (ModeLocalization.towerE (twistData p q Ψ hq g) (flowBundled q g Ψ ρ') j) := fun i j => by
    rw [towerE_twistData, towerE_twistData]
    exact commute_act_reductionRoot p Ψ hq (flowModule q g Ψ ρ' 0) (twistPair hq Ψ i).1.2 _ _
  let Pz : Fin (twistData p q Ψ hq g).length → ℤ := fun j => (g q : ℤ) - (twistPair hq Ψ j).2
  have hP : ∀ j, ((twistData p q Ψ hq g).get j).P = Pz j := fun j => by
    rw [twistData_get]
    rfl
  have hPz : ∀ j, 0 ≤ Pz j := fun j => by
    have := (twistPair_bounds hq Ψ j).2
    simp only [Pz]
    omega
  set B := ModeLocalization.twistTowerBasis hcomm hb hs
  have hB : ∀ ki, B ki = ModeLocalization.towerDiv (twistData p q Ψ hq g) (flowBundled q g Ψ ρ') (ki.1 + 1) (b ki.2) :=
    ModeLocalization.twistTowerBasis_apply hcomm hb hs
  have hBE : ∀ ki, twistEnergy hq Ψ ρ' hg (B ki) = ((dd ki.2 + ∑ j, ((ki.1 j + 1 : ℕ) : ℤ) * Pz j : ℤ) : K) • B ki :=
    fun ki => by
      have h1 := towerOp_towerDiv_of_eigenvector (twistData p q Ψ hq g) (flowBundled q g Ψ ρ') (flowEnergy Ψ ρ' hg)
        (fun D => -(D.P : K)) (fun _ hD => flowEnergy_mul_twistDatum Ψ ρ' hg hq hD) (ki.1 + 1) (hbE ki.2)
      have h3 : ((dd ki.2 : ℤ) : K) - ∑ j, (((ki.1 + 1) j : ℕ) : K) * -(((twistData p q Ψ hq g).get j).P : K) =
          ((dd ki.2 + ∑ j, ((ki.1 j + 1 : ℕ) : ℤ) * Pz j : ℤ) : K) := by
        simp only [hP, Pi.add_apply, Pi.one_apply, mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
        push_cast
        ring
      rw [h3] at h1
      rw [hB]
      exact h1
  have hBC : ∀ ki, twistCharge hq Ψ ρ' (B ki) = ((cc ki.2 - ∑ j, ((ki.1 j + 1 : ℕ) : ℤ) : ℤ) : K) • B ki :=
    fun ki => by
      have h1 := towerOp_towerDiv_of_eigenvector (twistData p q Ψ hq g) (flowBundled q g Ψ ρ')
        ((flowModule q g Ψ ρ' 0).act 0 (reductionCharge p q Ψ)) (fun _ => 1)
        (fun _ hD => charge_mul_twistDatum hq Ψ ρ' hD) (ki.1 + 1) (hbC ki.2)
      have h3 : ((cc ki.2 : ℤ) : K) - ∑ j, (((ki.1 + 1) j : ℕ) : K) * 1 =
          ((cc ki.2 - ∑ j, ((ki.1 j + 1 : ℕ) : ℤ) : ℤ) : K) := by
        simp only [Pi.add_apply, Pi.one_apply, mul_one]
        push_cast
        ring
      rw [h3] at h1
      rw [hB, twistCharge_eq_towerOp]
      exact h1
  refine ⟨E₂, fun d c hdc => eq_bot_iff.mpr ((jointEigen_le_span_basis B _ _ _ _ (fun ki => ⟨hBE ki, hBC ki⟩) d
    c).trans (Submodule.span_le.mpr ?_))⟩
  rintro _ ⟨ki, ⟨hd, hc⟩, rfl⟩
  exfalso
  have h1 := hE₂ ki.2
  have h2 : 0 ≤ ∑ j, ((ki.1 j + 1 : ℕ) : ℤ) * (2 * Pz j + 1) := Finset.sum_nonneg fun j _ => by
    have := hPz j
    positivity
  have h3 : ∑ j, ((ki.1 j + 1 : ℕ) : ℤ) * (2 * Pz j + 1) =
      2 * ∑ j, ((ki.1 j + 1 : ℕ) : ℤ) * Pz j + ∑ j, ((ki.1 j + 1 : ℕ) : ℤ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  omega

end Bound

/-! ### The identity matrix -/

section Total

variable {K : Type u} [Field K] [Algebra ℚ K] {I J : Type} [Fintype I] [DecidableEq I] {p : I → Parity} {Ψ : K}
  {α : ℕ} {ρ : GlRep K (rowParity (n := 1) p) J}

variable (p Ψ) in
/-- **The identity matrix of `𝔤𝔩(1+M|L)`** in the reduction for one column: `∑_x E_xx`. -/
def oneTotal : HookReduction p (0 : Fin 1) Ψ := ∑ x : Row 1 I, oneCurr p Ψ (x, x)

omit [Algebra ℚ K] in
/-- The sum of the weights of a matrix unit is zero. -/
private theorem sum_diagWt (x : Row 1 I × Row 1 I) : ∑ r : Row 1 I, GeneralLinear.diagWt r x = 0 := by
  simp [GeneralLinear.diagWt, Finset.sum_sub_distrib]

/-- **The identity matrix on the Weyl module**: if all basis vectors of `ρ` have the total charge `e`, then
`∑_r Ê_rr(0) = e` on the Weyl module. -/
theorem sum_prod_neg_weyl {e : ℤ} (he : ∀ j, ∑ r, ρ.wt j r = e) {v : NegExt (0 : Fin 1) Ψ ρ}
    (hv : v ∈ weyl (negRep (0 : Fin 1) Ψ ρ)) :
    ∑ r : Row 1 I, prod (𝕜 := K) 0 (negIncl (0 : Fin 1) Ψ ρ (neg p (0 : Fin 1) Ψ r r)) v = (e : K) • v := by
  let S : Submodule K (NegExt (0 : Fin 1) Ψ ρ) :=
    { carrier := {w | ∑ r : Row 1 I, prod (𝕜 := K) 0 (negIncl (0 : Fin 1) Ψ ρ (neg p (0 : Fin 1) Ψ r r)) w =
        (e : K) • w}
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq, map_add, Finset.sum_add_distrib, smul_add] at hx hy ⊢
        rw [hx, hy]
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        simp only [Set.mem_ofPred_eq, map_smul, ← Finset.smul_sum] at hx ⊢
        rw [hx, smul_comm] }
  refine weyl_le (negRep (0 : Fin 1) Ψ ρ) (S := S) (fun j => ?_) (fun a m w _ hw => ?_) hv
  · -- a letter: the sum of its weights is its total charge
    change ∑ r : Row 1 I, prod (𝕜 := K) 0 (negIncl (0 : Fin 1) Ψ ρ (neg p (0 : Fin 1) Ψ r r))
      (Voa.word ((negOPE p (0 : Fin 1) Ψ).extend (negRep (0 : Fin 1) Ψ ρ)) [(.inr j, -1)]) =
        (e : K) • Voa.word ((negOPE p (0 : Fin 1) Ψ).extend (negRep (0 : Fin 1) Ψ ρ)) [(.inr j, -1)]
    rw [Finset.sum_congr rfl fun r _ => prod_neg_word (0 : Fin 1) Ψ ρ r _, ← Finset.sum_smul]
    congr 1
    rw [← he j, Int.cast_sum]
    simp [genRowWt]
  · -- a creation mode of a current: the sum of the weights of the current is zero
    change ∑ r : Row 1 I, prod (𝕜 := K) 0 (negIncl (0 : Fin 1) Ψ ρ (neg p (0 : Fin 1) Ψ r r))
      (Voa.op _ (.inl a) m w) = (e : K) • Voa.op _ (.inl a) m w
    have hw' : ∑ r : Row 1 I, prod (𝕜 := K) 0 (negIncl (0 : Fin 1) Ψ ρ (neg p (0 : Fin 1) Ψ r r)) w =
      (e : K) • w := hw
    rw [Finset.sum_congr rfl fun r _ => prod_neg_op (0 : Fin 1) Ψ ρ r (.inl a) m w, Finset.sum_add_distrib, ← map_sum,
      hw', map_smul, ← Finset.sum_smul]
    have h0 : ∑ r : Row 1 I, (genRowWt K (0 : Fin 1) ρ r (.inl a) : K) = 0 := by
      rw [← Int.cast_sum]
      change ((∑ r : Row 1 I, GeneralLinear.diagWt r a.1 : ℤ) : K) = 0
      rw [sum_diagWt, Int.cast_zero]
    rw [h0, zero_smul, add_zero]

/-- The zero products of the identity matrix with the currents vanish. -/
theorem prod_oneTotal_oneCurr (y : Row 1 I × Row 1 I) : prod (𝕜 := K) 0 (oneTotal p Ψ) (oneCurr p Ψ y) = 0 := by
  rw [oneTotal, map_sum, LinearMap.sum_apply]
  simp only [prod_zero_oneCurr, Parity.add_self, Parity.koszulSign_even_left, one_smul]
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  simp

/-- The identity matrix is even. -/
theorem proj_oneTotal : proj (𝕜 := K) Parity.even (oneTotal p Ψ) = oneTotal p Ψ := by
  rw [oneTotal, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h := proj_oneCurr p Ψ (x, x)
  rwa [show rowParity p x + rowParity p x = Parity.even from Parity.add_self _] at h

/-- The identity matrix is the sum of `E_{r₀r₀}` and of the charge vector. -/
theorem oneTotal_eq : oneTotal p Ψ = oneCurr p Ψ (.inl 0, .inl 0) + reductionCharge p (0 : Fin 1) Ψ := by
  rw [oneTotal, Fintype.sum_sum_type, Fin.sum_univ_one, reductionCharge]
  rfl

variable [Finite J]

/-- **The identity matrix on the reduction for one column** is the number `e + ∑_x κ_x`, if all basis vectors of `ρ`
have the total charge `e`; here `κ_x` are the constants of the flow. -/
theorem act_oneTotal_flow {e : ℤ} (he : ∀ j, ∑ r, ρ.wt j r = e) (c : flowCohomology (0 : Fin 1) ![α] Ψ ρ 0) :
    (flowModule (0 : Fin 1) ![α] Ψ ρ 0).act 0 (oneTotal p Ψ) c =
      ((e : K) + ∑ x : Row 1 I, rowConst p (0 : Fin 1) ![α] Ψ x) • c := by
  obtain ⟨v, rfl⟩ := ((isFlowShape_one α).closedFlowClass_bijective (0 : Fin 1) Ψ ρ).2 c
  rw [oneTotal, map_sum, LinearMap.sum_apply]
  have h : ∀ x : Row 1 I, (flowModule (0 : Fin 1) ![α] Ψ ρ 0).act 0 (oneCurr p Ψ (x, x))
      (closedFlowClass (0 : Fin 1) ![α] Ψ ρ v) = closedFlowClass (0 : Fin 1) ![α] Ψ ρ
        ((closedFlowModule (0 : Fin 1) ![α] Ψ ρ).act 0 ⟨neg p (0 : Fin 1) Ψ x x, mem_hookClosed_of_one p Ψ _⟩ v) :=
    fun x => (closedFlowClass_act (0 : Fin 1) ![α] Ψ ρ 0 _ v).symm
  rw [Finset.sum_congr rfl fun x _ => h x, ← map_sum, ← map_smul]
  congr 1
  refine Subtype.ext ?_
  rw [Submodule.coe_sum, Submodule.coe_smul]
  have h2 : ∀ x : Row 1 I, ((closedFlowModule (0 : Fin 1) ![α] Ψ ρ).act 0
      ⟨neg p (0 : Fin 1) Ψ x x, mem_hookClosed_of_one p Ψ _⟩ v : NegExt (0 : Fin 1) Ψ ρ) =
        prod (𝕜 := K) 0 (negIncl (0 : Fin 1) Ψ ρ (neg p (0 : Fin 1) Ψ x x)) v.1 +
          rowConst p (0 : Fin 1) ![α] Ψ x • v.1 := fun x => by
    rw [coe_closedFlowModule_act]
    change (flowAct (0 : Fin 1) ![α] Ψ ρ).act 0 (neg p (0 : Fin 1) Ψ x x) v.1 = _
    rw [flowAct_neg (0 : Fin 1) ![α] Ψ ρ (deg_one_column (x, x)).le, sub_self, add_zero, ite_eq_left rfl,
      ite_eq_left rfl]
  rw [Finset.sum_congr rfl fun x _ => h2 x, Finset.sum_add_distrib, ← Finset.sum_smul, add_smul]
  have hv : v.1 ∈ weyl (negRep (0 : Fin 1) Ψ ρ) := by
    rw [← closedFlow_one (0 : Fin 1) ![α] Ψ ρ]
    exact v.2
  rw [sum_prod_neg_weyl he hv]

/-- **The identity matrix commutes with all modes of the currents**, on every module. -/
theorem act_oneTotal_mul {M : Type*} [AddCommGroup M] [Module K M]
    (S : VertexAlgebraTools.VertexSuperModule K (HookReduction p (0 : Fin 1) Ψ) M) (y : Row 1 I × Row 1 I) (k : ℤ) :
    S.act 0 (oneTotal p Ψ) * S.act k (oneCurr p Ψ y) = S.act k (oneCurr p Ψ y) * S.act 0 (oneTotal p Ψ) +
      (0 : K) • S.act k (oneCurr p Ψ y) := LinearMap.ext fun c => by
  rw [zero_smul, add_zero, mul_apply_eq_comp, mul_apply_eq_comp, S.even_zero_act proj_oneTotal,
    prod_oneTotal_oneCurr, map_zero, LinearMap.zero_apply, zero_add]

/-- **The identity matrix on `T(A)`** is the same number `e + ∑_x κ_x`, if all basis vectors have total charge `e`. -/
theorem act_oneTotal_twist {e : ℤ} (he : ∀ j, ∑ r, ρ.wt j r = e) (v : (oneTwist Ψ α ρ).carrier) :
    (oneTwist Ψ α ρ).mod.act 0 (oneTotal p Ψ) v =
      ((e : K) + ∑ x : Row 1 I, rowConst p (0 : Fin 1) ![α] Ψ x) • v := by
  have hD : ∀ d ∈ twistData p (0 : Fin 1) Ψ rfl ![α],
      (flowBundled (0 : Fin 1) ![α] Ψ ρ).mod.act 0 (oneTotal p Ψ) *
          (flowBundled (0 : Fin 1) ![α] Ψ ρ).mod.act d.P d.u =
        (flowBundled (0 : Fin 1) ![α] Ψ ρ).mod.act d.P d.u *
            (flowBundled (0 : Fin 1) ![α] Ψ ρ).mod.act 0 (oneTotal p Ψ) +
          (fun _ => (0 : K)) d • (flowBundled (0 : Fin 1) ![α] Ψ ρ).mod.act d.P d.u := fun d hd => by
    obtain ⟨u, m, -, -, rfl⟩ := mem_twistData p (0 : Fin 1) Ψ rfl ![α] hd
    exact act_oneTotal_mul (flowBundled (0 : Fin 1) ![α] Ψ ρ).mod (.inr u.1, .inl 0) _
  have hA : (flowBundled (0 : Fin 1) ![α] Ψ ρ).mod.act 0 (oneTotal p Ψ) =
      (0 : K) • (flowBundled (0 : Fin 1) ![α] Ψ ρ).mod.act 0 (oneTotal p Ψ) +
        (0 : K) • (flowBundled (0 : Fin 1) ![α] Ψ ρ).mod.act 0 (oneTotal p Ψ) +
          ((e : K) + ∑ x : Row 1 I, rowConst p (0 : Fin 1) ![α] Ψ x) • 1 := LinearMap.ext fun c => by
    simp only [LinearMap.smul_apply, zero_smul, zero_add, one_apply_eq_self]
    exact act_oneTotal_flow he c
  have hA' : (flowBundled (0 : Fin 1) ![α] Ψ ρ).mod.act 0 (oneTotal p Ψ) =
      (1 : K) • (flowBundled (0 : Fin 1) ![α] Ψ ρ).mod.act 0 (oneTotal p Ψ) +
        (0 : K) • (flowBundled (0 : Fin 1) ![α] Ψ ρ).mod.act 0 (oneTotal p Ψ) + (0 : K) • 1 :=
    LinearMap.ext fun c => by simp only [one_smul, zero_smul, add_zero]
  suffices H : ∀ w : (ModeLocalization.twistTower (twistData p (0 : Fin 1) Ψ rfl ![α])
      (flowBundled (0 : Fin 1) ![α] Ψ ρ)).carrier, (ModeLocalization.twistTower (twistData p (0 : Fin 1) Ψ rfl ![α])
        (flowBundled (0 : Fin 1) ![α] Ψ ρ)).mod.act 0 (oneTotal p Ψ) w =
          ((e : K) + ∑ x : Row 1 I, rowConst p (0 : Fin 1) ![α] Ψ x) • w from H v
  intro w
  have e1 : ModeLocalization.towerOp (twistData p (0 : Fin 1) Ψ rfl ![α]) (flowBundled (0 : Fin 1) ![α] Ψ ρ)
      ((flowBundled (0 : Fin 1) ![α] Ψ ρ).mod.act 0 (oneTotal p Ψ)) (fun _ => 0) hD w =
        (0 : K) • (ModeLocalization.twistTower (twistData p (0 : Fin 1) Ψ rfl ![α])
          (flowBundled (0 : Fin 1) ![α] Ψ ρ)).mod.act 0 (oneTotal p Ψ) w +
        (0 : K) • (ModeLocalization.twistTower (twistData p (0 : Fin 1) Ψ rfl ![α])
          (flowBundled (0 : Fin 1) ![α] Ψ ρ)).mod.act 0 (oneTotal p Ψ) w +
        ((e : K) + ∑ x : Row 1 I, rowConst p (0 : Fin 1) ![α] Ψ x) • w :=
    LinearMap.congr_fun (Twisting.towerOp_eq_of_eq_act (twistData p (0 : Fin 1) Ψ rfl ![α])
      (flowBundled (0 : Fin 1) ![α] Ψ ρ) _ _ hD hA) w
  have e2 : ModeLocalization.towerOp (twistData p (0 : Fin 1) Ψ rfl ![α]) (flowBundled (0 : Fin 1) ![α] Ψ ρ)
      ((flowBundled (0 : Fin 1) ![α] Ψ ρ).mod.act 0 (oneTotal p Ψ)) (fun _ => 0) hD w =
        (1 : K) • (ModeLocalization.twistTower (twistData p (0 : Fin 1) Ψ rfl ![α])
          (flowBundled (0 : Fin 1) ![α] Ψ ρ)).mod.act 0 (oneTotal p Ψ) w +
        (0 : K) • (ModeLocalization.twistTower (twistData p (0 : Fin 1) Ψ rfl ![α])
          (flowBundled (0 : Fin 1) ![α] Ψ ρ)).mod.act 0 (oneTotal p Ψ) w + (0 : K) • w :=
    LinearMap.congr_fun (Twisting.towerOp_eq_of_eq_act (twistData p (0 : Fin 1) Ψ rfl ![α])
      (flowBundled (0 : Fin 1) ![α] Ψ ρ) _ _ hD hA') w
  linear_combination (norm := module) e1 - e2

/-- **The zero mode of `E_{r₀r₀}` on `T(A)`** is the number `e + ∑_x κ_x` of `act_oneTotal_twist` minus the charge. -/
theorem act_rootRoot_twist {e : ℤ} (he : ∀ j, ∑ r, ρ.wt j r = e) (v : (oneTwist Ψ α ρ).carrier) :
    (oneTwist Ψ α ρ).mod.act 0 (oneCurr p Ψ (.inl 0, .inl 0)) v =
      ((e : K) + ∑ x : Row 1 I, rowConst p (0 : Fin 1) ![α] Ψ x) • v - twistCharge (g := ![α]) rfl Ψ ρ v := by
  have h := act_oneTotal_twist he v
  rw [oneTotal_eq, map_add, LinearMap.add_apply] at h
  rw [twistCharge, ← h]
  abel

end Total

/-! ### Shifts of eigenvalues -/

section Shifts

open GeneralLinear (moduleWtSpace)

variable {K : Type u} [Field K] [Algebra ℚ K] {I J : Type} [Fintype I] [DecidableEq I] {p : I → Parity} {Ψ : K}
  {α : ℕ} {ρ : GlRep K (rowParity (n := 1) p) J} [Finite J]

omit [Algebra ℚ K] [Fintype I] [DecidableEq I] [Finite J] in
/-- **An operator with a commutation relation shifts the eigenvalues**: if `C X = X C + q X` and `C v = c v`, then
`C (X v) = (c + q) X v`. -/
theorem apply_eq_add_smul_of_comm {M : Type*} [AddCommGroup M] [Module K M] {C X : Module.End K M}
    {q c : K} (h : ∀ w, C (X w) = X (C w) + q • X w) {v : M} (hv : C v = c • v) : C (X v) = (c + q) • X v := by
  rw [h, hv, map_smul, add_smul]

/-- The modes of the currents map joint eigenvectors of the energy and the charge to joint eigenvectors. -/
theorem act_oneCurr_mem_jointEigen (x : Row 1 I × Row 1 I) (k : ℤ) {d c : ℤ} {v : (oneTwist Ψ α ρ).carrier}
    (hv : v ∈ jointEigen (twistEnergy rfl Ψ ρ (isFlowShape_one α)) (twistCharge (g := ![α]) rfl Ψ ρ) d c) :
    (oneTwist Ψ α ρ).mod.act k (oneCurr p Ψ x) v ∈
      jointEigen (twistEnergy rfl Ψ ρ (isFlowShape_one α)) (twistCharge (g := ![α]) rfl Ψ ρ) (d - k)
        (c + oneCharge x) := by
  obtain ⟨hd, hc⟩ := Submodule.mem_inf.mp hv
  rw [Module.End.mem_eigenspace_iff] at hd hc
  refine Submodule.mem_inf.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_, Module.End.mem_eigenspace_iff.mpr ?_⟩
  · have h := apply_eq_add_smul_of_comm (fun w => (twistEnergy_act_oneCurr x k w).trans
      (sub_eq_add_neg _ _ |>.trans (congrArg _ (neg_smul _ _).symm))) hd
    rw [h]
    push_cast
    ring_nf
  · have h := apply_eq_add_smul_of_comm (fun w => twistCharge_act_oneCurr x k w) hc
    rw [h]
    push_cast
    rfl

omit [Finite J] in
/-- The modes of the currents map weight vectors to weight vectors. -/
theorem act_oneCurr_mem_moduleWtSpace (x : Row 1 I × Row 1 I) (k : ℤ) {l : I → ℤ} {v : (oneTwist Ψ α ρ).carrier}
    (hv : v ∈ moduleWtSpace (reductionCurrents p (0 : Fin 1) Ψ) (oneTwist Ψ α ρ).mod l) :
    (oneTwist Ψ α ρ).mod.act k (oneCurr p Ψ x) v ∈
      moduleWtSpace (reductionCurrents p (0 : Fin 1) Ψ) (oneTwist Ψ α ρ).mod (fun b => l b + oneWt b x) := by
  simp only [moduleWtSpace, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero] at hv ⊢
  intro b
  have h := apply_eq_add_smul_of_comm (fun w => act_diag_act_oneCurr (oneTwist Ψ α ρ).mod b x k w) (hv b)
  refine h.trans ?_
  push_cast
  rfl

omit [Algebra ℚ K] [Fintype I] [DecidableEq I] [Finite J] in
/-- A combination with an eigenvector. -/
theorem eq_sub_smul_of_eq {M : Type*} [AddCommGroup M] [Module K M] {a b w : M} {κ c : K} (h : a = κ • b - w)
    (hw : w = c • b) : a = (κ - c) • b := by
  rw [h, hw, sub_smul]

omit [Fintype I] [DecidableEq I] [Finite J] in
/-- The charge of a matrix unit is at least `-1`. -/
theorem neg_one_le_oneCharge (x : Row 1 I × Row 1 I) : -1 ≤ oneCharge x := by
  obtain ⟨r, s⟩ := x
  rcases r with r | r <;> rcases s with s | s <;> simp [oneCharge]

end Shifts

end W1Infinity.BRST.Hook
