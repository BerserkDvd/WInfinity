module

public import W1Infinity.Degenerate.FockFields
public import W1Infinity.Degenerate.InsertionProducts

import W1Infinity.Degenerate.InverseSquare
import W1Infinity.Degenerate.MiuraInsertions
import W1Infinity.Yangian.ModeTensor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The highest weight vectors of degenerate fields, and the junctions of one boson

**The null vector.** The highest weight vector `w` of a degenerate field for a line with the parameter `ε`, of charge
`q = -1/ε` (for `φ⁻`) or `q = 1/ε` (for `φ⁺`), satisfies (`IsEndVector`)

`J₀w = qw`, `V₋₂w = qε² L₋₁²w - (σ₃/ε) J₋₂w`, `L₀w = ((1 + λ)/2) w`, `λ = -σ₃ψ/ε`,

where `ψ` is the level. The second equation has the same form at every level. For the minimal models of `W_N` see
Estienne and Santachiara, arXiv:0906.1969, (70)–(73).

* `isEndVector_fock`: this holds for the vectors `|q⟩`, `q = ±1/ε`, of the Fock modules, under the condition of
  `isInsertion_fieldLeft`.
* `IsEndVector.tmul_left`, `IsEndVector.tmul_right`: if `w` satisfies the equations, so does `w ⊗ s` for `q = -1/ε`,
  and `s ⊗ w` for `q = 1/ε`, where `s` is a vacuum vector of a module at any level (`IsVacuumVector`). The order of
  the factors matters, because the coproduct of the field of spin three contains `(σ₃/2)(J ⊗ ∂J - ∂J ⊗ J)`.

**Junctions of one boson** (`fock_junction`). Take `n` lines between Fock modules, each of which crosses the surface
or ends on it from the left or from the right, in any order. The correlator `⟨p|O₀(x₀)⋯O_{n-1}(x_{n-1})|0⟩` satisfies
`H_L G = G H_R`. Without lines that cross the surface this is known as a kernel function identity: see Hallnäs and
Langmann, arXiv:math-ph/0703090, Corollary 2.3, and Langmann, arXiv:1003.0857, Corollary 2.2, for the elliptic
version. -/

@[expose] public section

noncomputable section

namespace W1Infinity.Degenerate

open W1Infinity.VOA W1Infinity.Fock W1Inf Exponential Filter
open scoped TensorProduct
open Finset (range)

/-! ### The equations -/

section Equations

variable {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₂ ψ : R) {M : Type*} [AddCommGroup M] [Module R M]
  [VertexModule R (W1Inf R ε₁ ε₂ ψ) M]

/-- **The highest weight vector of a degenerate field** of charge `q` for a line with the parameter `ε` and
`ε' = 1/ε`. -/
structure IsEndVector (ε ε' q : R) (w : M) : Prop where
  /-- The modes `J₁, J₂, …` annihilate `w`. -/
  positive : ∀ m : ℕ, modeJ ε₁ ε₂ ψ M (m + 1) w = 0
  /-- The charge. -/
  charge : modeJ ε₁ ε₂ ψ M 0 w = q • w
  /-- One combination of the vectors at level two vanishes. -/
  null : modeV ε₁ ε₂ ψ M (-2) w = (q * ε ^ 2) • modeL ε₁ ε₂ ψ M (-1) (modeL ε₁ ε₂ ψ M (-1) w) -
    (sigma₃ ε₁ ε₂ * ε') • modeJ ε₁ ε₂ ψ M (-2) w
  /-- The conformal weight is `(1 + λ)/2` with `λ = -σ₃ψ/ε`. -/
  weight : modeL ε₁ ε₂ ψ M 0 w = (half R * (1 - sigma₃ ε₁ ε₂ * ψ * ε')) • w

/-- A vacuum vector: it is annihilated by `J_m`, `m ≥ 0`, by `L₋₁`, `L₀` and by `V₋₂`. -/
structure IsVacuumVector (s : M) : Prop where
  current : ∀ m : ℕ, modeJ ε₁ ε₂ ψ M m s = 0
  translation : modeL ε₁ ε₂ ψ M (-1) s = 0
  weight : modeL ε₁ ε₂ ψ M 0 s = 0
  spin3 : modeV ε₁ ε₂ ψ M (-2) s = 0

variable {ε₁ ε₂ ψ} {χ : R} {S : Type*} [AddCommGroup S] [Module R S] [VertexModule R (W1Inf R ε₁ ε₂ χ) S] {ε ε' : R}
  {w : M} {s : S}

/-- The modes `J₂, J₃, …` of a vector with a charge vanish as well: a bound for the sums in the coproduct. -/
theorem IsEndVector.eq_zero {q : R} (h : IsEndVector ε₁ ε₂ ψ ε ε' q w) (m : ℕ) (hm : 1 ≤ m) :
    modeJ ε₁ ε₂ ψ M m w = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact_mod_cast h.positive m

/-- The charge, with the index of the mode written as a natural number. -/
theorem IsEndVector.charge' {q : R} (h : IsEndVector ε₁ ε₂ ψ ε ε' q w) : modeJ ε₁ ε₂ ψ M ((0 : ℕ) : ℤ) w = q • w := by
  exact_mod_cast h.charge

attribute [local instance] tensorModule

/-- **The vector `w ⊗ s` of `φ⁻ ⊗ 1`**, for the charge `-1/ε`. -/
theorem IsEndVector.tmul_left (h : IsEndVector ε₁ ε₂ ψ ε ε' (-ε') w) (hs : IsVacuumVector ε₁ ε₂ χ s) :
    IsEndVector ε₁ ε₂ (ψ + χ) ε ε' (-ε') (w ⊗ₜ[R] s) where
  positive m := by
    have := hs.current (m + 1)
    push_cast at this
    rw [modeJ_tmul, h.positive, this, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
  charge := by
    have := hs.current 0
    rw [Nat.cast_zero] at this
    rw [modeJ_tmul, h.charge, this, TensorProduct.tmul_zero, add_zero, TensorProduct.smul_tmul']
  null := by
    have h0 := hs.current 0
    have hL : ∀ x : M, modeL ε₁ ε₂ (ψ + χ) (M ⊗[R] S) (-1) (x ⊗ₜ s) = modeL ε₁ ε₂ ψ M (-1) x ⊗ₜ s := fun x => by
      rw [modeL_tmul, hs.translation]
      simp
    rw [modeV_neg_two_tmul ε₁ ε₂ ψ χ (K := 1) h.eq_zero fun m _ => hs.current m, Finset.sum_range_one, h0, hL, hL,
      modeJ_tmul, h.null, hs.spin3, h.charge', show (-((0 : ℕ) : ℤ) - 2) = -2 by norm_num, Nat.cast_zero, zero_add,
          one_smul]
    simp only [TensorProduct.sub_tmul, TensorProduct.tmul_zero, ← TensorProduct.smul_tmul']
    module
  weight := by
    have h0 := hs.current 0
    rw [Nat.cast_zero] at h0
    rw [modeL_tmul, h.weight, hs.weight, h0, h.charge]
    simp only [TensorProduct.tmul_zero, ← TensorProduct.smul_tmul', Int.cast_zero]
    module

/-- **The vector `s ⊗ w` of `1 ⊗ φ⁺`**, for the charge `1/ε`. -/
theorem IsEndVector.tmul_right (h : IsEndVector ε₁ ε₂ ψ ε ε' ε' w) (hs : IsVacuumVector ε₁ ε₂ χ s) :
    IsEndVector ε₁ ε₂ (χ + ψ) ε ε' ε' (s ⊗ₜ[R] w) where
  positive m := by
    have := hs.current (m + 1)
    push_cast at this
    rw [modeJ_tmul, h.positive, this, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
  charge := by
    have := hs.current 0
    rw [Nat.cast_zero] at this
    rw [modeJ_tmul, h.charge, this, TensorProduct.zero_tmul, zero_add, TensorProduct.tmul_smul]
  null := by
    have h0 := hs.current 0
    have hL : ∀ x : M, modeL ε₁ ε₂ (χ + ψ) (S ⊗[R] M) (-1) (s ⊗ₜ x) = s ⊗ₜ modeL ε₁ ε₂ ψ M (-1) x := fun x => by
      rw [modeL_tmul, hs.translation]
      simp
    rw [modeV_neg_two_tmul ε₁ ε₂ χ ψ (K := 1) (fun m _ => hs.current m) h.eq_zero, Finset.sum_range_one, h0, hL, hL,
      modeJ_tmul, h.null, hs.spin3, h.charge', show (-((0 : ℕ) : ℤ) - 2) = -2 by norm_num, Nat.cast_zero, zero_add,
          one_smul]
    simp only [TensorProduct.tmul_sub, TensorProduct.zero_tmul, TensorProduct.tmul_smul]
    module
  weight := by
    have h0 := hs.current 0
    rw [Nat.cast_zero] at h0
    rw [modeL_tmul, h.weight, hs.weight, h0, h.charge]
    simp only [TensorProduct.zero_tmul, TensorProduct.tmul_smul, Int.cast_zero]
    module

end Equations

/-! ### Fock modules -/

section Fock

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ : K} (hψ : ψ ≠ 0) (hc : centralCharge ε₁ ε₂ ψ = 1) (p : K)

/-- A sum over `ℕ` whose terms vanish from `k` on is a finite sum. -/
theorem finsum_nat {G : Type*} [AddCommGroup G] {f : ℕ → G} (k : ℕ) (h : ∀ j, k ≤ j → f j = 0) :
    ∑ᶠ j, f j = ∑ j ∈ range k, f j :=
  finsum_eq_sum_of_support_subset _ fun j hj => by
    by_contra hc
    exact hj (h j (by simpa using hc))

/-- The stress tensor on the Fock module is `J²/(2ψ)`. -/
theorem modeL_fock (n : ℤ) (v : FockSpace hψ hc p) : modeL ε₁ ε₂ ψ (FockSpace hψ hc p) n v =
    (half K * ψ⁻¹) • sqMode (modeJ ε₁ ε₂ ψ (FockSpace hψ hc p)) (n + 1) v := by
  have e : modeJ ε₁ ε₂ ψ (FockSpace hψ hc p) =
      fun n => (heisenbergModule (ψ := ψ) p).act n (MultiHeisenbergVOA.J 0) := funext fun n =>
    congrArg (fun a => (heisenbergModule (ψ := ψ) p).act n a) (oneBoson_J hψ hc)
  rw [e]
  refine (congrArg (fun a => (heisenbergModule (ψ := ψ) p).act (n + 1) a v) (oneBoson_stress hψ hc)).trans ?_
  let := heisenbergModule (ψ := ψ) p
  have h := act_sq (R := K) (M := MultiHeisenbergVOA K 1 ψ) (MultiHeisenbergVOA.J (κ := ψ) (0 : Fin 1)) (n + 1) v
  exact (LinearMap.congr_fun (map_smul ((heisenbergModule (ψ := ψ) p).act (n + 1)) _ _) v).trans
    (congrArg (fun x => (half K * ψ⁻¹) • x) h)

/-- The zero mode of the current on the Fock module is the momentum. -/
theorem modeJ_fock_zero (v : FockSpace hψ hc p) : modeJ ε₁ ε₂ ψ (FockSpace hψ hc p) 0 v = p • v := by
  have h : momentumMode (MultiHeisenbergVOA.J (κ := ψ) (0 : Fin 1)) p 0 = p • 1 := by
    rw [momentumMode, ite_eq_left rfl]
    exact LinearMap.ext fun v => by rw [LinearMap.add_apply, boson_zero, zero_add]
  rw [modeJ_fock, h]
  rfl

/-- The modes `J₁, J₂, …` annihilate `|p⟩`. -/
theorem modeJ_fockVac_pos (m : ℕ) : modeJ ε₁ ε₂ ψ (FockSpace hψ hc p) (m + 1) (fockVac hψ hc p) = 0 := by
  have e : momentumMode (MultiHeisenbergVOA.J (κ := ψ) (0 : Fin 1)) p (m + 1)
      (VertexSuperAlgebra.vac (𝕜 := K)) = 0 := by
    rw [momentumMode, LinearMap.add_apply, VertexSuperAlgebra.prod_vac_nonneg _ _ (by omega), zero_add,
      ite_eq_right (by omega), LinearMap.zero_apply]
  rw [modeJ_fock]
  exact e

/-- **The highest weight vectors `|q⟩`, `q = ±1/ε`,** of the Fock modules satisfy the equations of a degenerate field.
-/
theorem isEndVector_fock {ε : K} (hε : ε ≠ 0) (hk : ψ * ε * (ε - sigma₃ ε₁ ε₂ * ψ) = 1)
    (hp : p ^ 2 * ε ^ 2 = 1) : IsEndVector ε₁ ε₂ ψ ε ε⁻¹ p (fockVac hψ hc p) := by
  set A := modeJ ε₁ ε₂ ψ (FockSpace hψ hc p) with hA
  set v := fockVac hψ hc p with hv
  have pos : ∀ n : ℤ, 0 < n → A n v = 0 := fun n hn => by
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (a := n - 1) (by omega)
    obtain rfl : n = m + 1 := by omega
    exact modeJ_fockVac_pos hψ hc p m
  have zero : ∀ x, A 0 x = p • x := modeJ_fock_zero hψ hc p
  -- `S₍₀₎|p⟩`, `S₍₁₎|p⟩`, `S₍₋₁₎|p⟩` and `S₍₀₎J₋₁|p⟩`
  have pos1 : ∀ n : ℤ, 1 < n → A n (A (-1) v) = 0 := fun n hn => by
    rw [hA, modeJ_comm, ← hA, pos n (by omega), map_zero, ite_eq_right (by omega), add_zero]
  have one1 : A 1 (A (-1) v) = ψ • v := by
    rw [hA, modeJ_comm, ← hA, pos 1 one_pos, map_zero, ite_eq_left (by norm_num), zero_add, Int.cast_one, one_mul]
  have s0 : sqMode A 0 v = (2 * p) • A (-1) v := by
    rw [sqMode, finsum_nat 1 fun j hj => by rw [pos (0 + j) (by omega), pos j (by omega), map_zero, map_zero, add_zero],
      Finset.sum_range_one]
    norm_num [zero]
    module
  have s1 : sqMode A 1 v = (p ^ 2) • v := by
    rw [sqMode, finsum_nat 1 fun j hj => by rw [pos (1 + j) (by omega), pos j (by omega), map_zero, map_zero, add_zero],
      Finset.sum_range_one]
    norm_num [zero, pos]
    module
  have sm : sqMode A (-1) v = A (-1) (A (-1) v) + (2 * p) • A (-2) v := by
    rw [sqMode, finsum_nat 2 fun j hj => by rw [pos (-1 + j) (by omega), pos j (by omega), map_zero, map_zero,
        add_zero],
      Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [zero, pos]
    module
  have s01 : sqMode A 0 (A (-1) v) = (2 * p) • A (-1) (A (-1) v) + (2 * ψ) • A (-2) v := by
    rw [sqMode, finsum_nat 2 fun j hj => by rw [pos1 (0 + j) (by omega), pos1 j (by omega), map_zero, map_zero,
        add_zero],
      Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [zero, one1]
    module
  have sbig : ∀ n : ℤ, 1 < n → sqMode A n v = 0 := fun n hn => by
    rw [sqMode, finsum_nat 1 fun j hj => by rw [pos (n + j) (by omega), pos j (by omega), map_zero, map_zero, add_zero],
      Finset.sum_range_one]
    rw [Nat.cast_zero, pos (n + 0) (by omega), map_zero, zero, map_smul, pos (n - 1 - 0) (by omega), smul_zero,
        add_zero]
  have szero : ∀ n, sqMode A n (0 : FockSpace hψ hc p) = 0 := fun n =>
    finsum_eq_zero_of_forall_eq_zero fun j => by simp only [map_zero, add_zero]
  have ssmul : ∀ n (c : K) (x : FockSpace hψ hc p), sqMode A n (c • x) = c • sqMode A n x := fun n c x => by
    have h := sqMode_add_smul (smooth_modeJ ε₁ ε₂ ψ (FockSpace hψ hc p)) n c 0 x
    rwa [zero_add, ← hA, szero, zero_add] at h
  have cube : cubeMode A v = (3 * p) • A (-1) (A (-1) v) + (3 * p ^ 2) • A (-2) v := by
    rw [cubeMode, finsum_nat 2 fun j hj => by rw [sbig j (by omega), pos j (by omega), map_zero, szero, add_zero],
      Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [zero, pos, s0, s1, sm, ssmul, szero]
    module
  have e2 : (2 : K) * half K = 1 := two_mul_half (R := K)
  have e3 : (3 : K) * third K = 1 := three_mul_third K
  have hψ' : ψ⁻¹ * ψ = 1 := inv_mul_cancel₀ hψ
  have hε' : ε⁻¹ * ε = 1 := inv_mul_cancel₀ hε
  have h4 := parameter_identity hψ' hε' hk
  have hp2 : p ^ 2 = ε⁻¹ ^ 2 := by
    linear_combination ε⁻¹ ^ 2 * hp - p ^ 2 * (ε⁻¹ * ε + 1) * hε'
  refine ⟨modeJ_fockVac_pos hψ hc p, zero v, ?_, ?_⟩
  · have hL : ∀ x, modeL ε₁ ε₂ ψ (FockSpace hψ hc p) (-1) x = (half K * ψ⁻¹) • sqMode A 0 x := fun x => by
      rw [modeL_fock, show (-1 : ℤ) + 1 = 0 by norm_num]
    rw [modeV_fock, ← hA, cube, hL, hL, s0, ssmul, ssmul, s01]
    have k1 : third K * ψ⁻¹ ^ 2 * (3 * p) = p * ε ^ 2 * (half K * ψ⁻¹ * (half K * ψ⁻¹ * (2 * p * (2 * p)))) := by
      linear_combination p * ψ⁻¹ ^ 2 * e3 - p * ψ⁻¹ ^ 2 * hp - p ^ 3 * ε ^ 2 * ψ⁻¹ ^ 2 * (2 * half K + 1) * e2
    have k2 : third K * ψ⁻¹ ^ 2 * (3 * p ^ 2) = p * ε ^ 2 * (half K * ψ⁻¹ * (half K * ψ⁻¹ * (2 * p * (2 * ψ)))) -
        sigma₃ ε₁ ε₂ * ε⁻¹ := by
      linear_combination p ^ 2 * ψ⁻¹ ^ 2 * e3 + ψ⁻¹ ^ 2 * hp2 + h4 -
        p ^ 2 * ε ^ 2 * ψ⁻¹ ^ 2 * ψ * (2 * half K + 1) * e2 - p ^ 2 * ε ^ 2 * ψ⁻¹ * hψ' - ψ⁻¹ * hp
    linear_combination (norm := module) k1 • A (-1) (A (-1) v) + k2 • A (-2) v
  · have h5 := modeL_fock hψ hc p 0 v
    rw [zero_add, ← hA, s1, smul_smul] at h5
    refine h5.trans (congrArg (· • v) ?_)
    linear_combination half K * ψ⁻¹ * hp2 + half K * ψ * h4 + (-(half K * (ψ⁻¹ * ε⁻¹ ^ 2)) + half K) * hψ'

/-- A degenerate field `φ⁻` between Fock modules with given momenta `p` and `p' = p - 1/ε`, with the leading coefficient
`|p⟩ ↦ |p'⟩`. -/
theorem exists_fieldLeft {ε : K} (hε : ε ≠ 0) (hk : ψ * ε * (ε - sigma₃ ε₁ ε₂ * ψ) = 1) {p' : K} (hp : p' = p + -ε⁻¹) :
    ∃ O : (ℤ →₀ K) →ₗ[K] FockSpace hψ hc p →ₗ[K] FockSpace hψ hc p',
      IsInsertion ε₁ ε₂ ψ (leftEnd ε ε⁻¹ (-ε⁻¹ * ψ⁻¹ * p)) O ∧
        O (Finsupp.single 0 1) (fockVac hψ hc p) = fockVac hψ hc p' := by
  subst hp
  exact ⟨_, isInsertion_fieldLeft hψ hc p hε hk, by rw [fieldOp_single, one_smul, fockField_vac]⟩

/-- A degenerate field `φ⁺` between Fock modules with given momenta `p` and `p' = p + 1/ε`, with the leading coefficient
`|p⟩ ↦ |p'⟩`. -/
theorem exists_fieldRight {ε : K} (hε : ε ≠ 0) (hk : ψ * ε * (ε - sigma₃ ε₁ ε₂ * ψ) = 1) {p' : K} (hp : p' = p + ε⁻¹) :
    ∃ O : (ℤ →₀ K) →ₗ[K] FockSpace hψ hc p →ₗ[K] FockSpace hψ hc p',
      IsInsertion ε₁ ε₂ ψ (rightEnd ε ε⁻¹ (ε⁻¹ * ψ⁻¹ * p)) O ∧
        O (Finsupp.single 0 1) (fockVac hψ hc p) = fockVac hψ hc p' := by
  subst hp
  exact ⟨_, isInsertion_fieldRight hψ hc p hε hk, by rw [fieldOp_single, one_smul, fockField_vac]⟩

/-- **Junctions of one boson.** Let `O₀, …, O_{n-1}` be lines between Fock modules with the momenta `p₀, …, p_n`,
where `p_n = 0`. They can be the degenerate fields `φ⁻` and `φ⁺` (`exists_fieldLeft`, `exists_fieldRight`) and the
Miura operators (`isInsertion_miuraOp`), in any order. The correlator `⟨p₀|O₀ f₀ ⋯ O_{n-1} f_{n-1}|0⟩` satisfies
`H_L G = G H_R`. -/
theorem fock_junction {n : ℕ} {P : Fin n → Type*} [∀ i, AddCommGroup (P i)] [∀ i, Module K (P i)] {p : Fin (n + 1) → K}
    (hp : p (Fin.last n) = 0) {d : ∀ i, LineData K (P i)}
    {O : ∀ i : Fin n, P i →ₗ[K] FockSpace hψ hc (p i.succ) →ₗ[K] FockSpace hψ hc (p i.castSucc)}
    (h : ∀ i, IsInsertion ε₁ ε₂ ψ (d i) (O i)) (hd : ∀ i, (d i).potential = 0) (f : ∀ i, P i) :
    letI G : (∀ i, P i) → K := fun f => fockCovac hψ hc (p 0) (chainOp n (M := fun i => FockSpace hψ hc (p i)) O f
      (fockVac hψ hc (p (Fin.last n))))
    ∀ᶠ k : ℕ in atTop, ∑ i, G (Function.update f i ((d i).kinetic (f i))) =
      (2 * sigma₃ ε₁ ε₂) * ∑ m ∈ range k, ((m : K) + 1) *
        (∑ i, ∑ j, (if i < j then G (Function.update (Function.update f i ((d i).left (-(m : ℤ) - 2) (f i))) j
            ((d j).left m (f j))) else 0) -
          ∑ i, ∑ j, if i < j then G (Function.update (Function.update f i ((d i).right (-(m : ℤ) - 2) (f i))) j
            ((d j).right m (f j))) else 0) := by
  have hv : ∀ q : K, q = 0 → energyOp ε₁ ε₂ ψ (FockSpace hψ hc q) (fockVac hψ hc q) = 0 := by
    rintro _ rfl
    exact energyOp_fockVac hψ hc
  have hJ : ∀ q : K, q = 0 → ∀ m : ℕ, modeJ ε₁ ε₂ ψ (FockSpace hψ hc q) m (fockVac hψ hc q) = 0 := by
    rintro _ rfl
    exact modeJ_fockVac hψ hc
  exact correlator_chainOp (M := fun i => FockSpace hψ hc (p i)) h hd (hv _ hp) (hJ _ hp)
    (fockCovac_energyOp hψ hc (p 0)) (fun m u => by
      rw [show (-(m : ℤ) - 2) = -1 - ((m + 1 : ℕ) : ℤ) by push_cast; ring, fockCovac_modeJ]) f

end Fock

end W1Infinity.Degenerate
