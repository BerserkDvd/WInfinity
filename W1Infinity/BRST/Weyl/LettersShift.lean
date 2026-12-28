module

public import W1Infinity.BRST.Weyl.LettersCount

import W1Infinity.VertexAlgebra.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The Weyl module is the kernel of a shift

Let `D.extend ρ` be a list of operator products with the letters `m_j` (see `Letters`). The space `oneLetter ρ` of the
vectors with exactly one letter, in an arbitrary mode and at an arbitrary place of the words, is larger than the Weyl
module `weyl ρ`. This file describes the difference. Then theorems on the algebra `Voa (D.extend ρ)` can be transferred
to the Weyl module.

* `letterShift ρ` is the linear operator `S` with `S|0⟩ = |0⟩`, `S a₍ₘ₎ = a₍ₘ₎ S` for the fields `a` of `D`, and
  `S m_j₍ₘ₎ = m_j₍ₘ₊₁₎ S` for the letters.
* `letterShift_transl`: on the vectors with one letter the shift and the translation operator `T` satisfy `[S, T] = 1`.
* `mem_weyl_iff`: **the Weyl module is the kernel of `S`** on the space of the vectors with one letter.
* `weylProj ρ K` is the partial sum `∑_{k<K} (-1)ᵏ/k! TᵏSᵏ`. For large `K` it maps a vector with one letter to the Weyl
  module (`exists_weylProj_mem`), and for `K ≥ 1` it is the identity on the Weyl module (`weylProj_of_mem`).
* `exists_weyl_of_eq`: **transfer of exactness.** Let the operator `Q` commute with `T` and `S`. If an element of the
  Weyl module is `Qy` for a vector `y` with one letter, then it is `Qy₀` with `y₀` in the Weyl module.
* `letterShift_prod_extendHom`, `letterShift_prod_weyl`: `S` commutes with the modes of the elements of `Voa D`, and
  `S w₍ₙ₎ = w₍ₙ₊₁₎ S` for the elements `w` of the Weyl module.
* `IsDerivation.commute_transl`, `IsDerivation.commute_letterShift`: every derivation of the algebra commutes with `T`.
  It commutes with `S` if it maps the generators of `D` to `Voa D` and the letters to the Weyl module.

There is no condition on the levels. The Weyl module is not stable under the translation operator `T` of the algebra
`Voa (D.extend ρ)`. For example `T m_j = m_j₍₋₂₎|0⟩` does not belong to it.

*Proofs.* The operators `a₍ₘ₎` and `m_j₍ₘ₊₁₎` satisfy the relations of the modes, because the number of letters is
additive in the operator products. So `S` exists by the universal property of the vacuum module. The relation
`[S, T] = 1` follows from `[T, m_j₍ₘ₎] = -m m_j₍ₘ₋₁₎`. The space of the vectors with one letter is the sum of the spaces
`Tᵏ(weyl ρ)`, because `m_j₍₋₁₋ₖ₎|0⟩ = Tᵏm_j/k!` and because the letter can be moved to the right end of a word. The
operator `S` annihilates the Weyl module, and it is locally nilpotent on the vectors with one letter. So for every such
vector the sum `∑ₖ (-1)ᵏ/k! TᵏSᵏ` is finite. It is one on the Weyl module, and it vanishes on the image of `T` (a
telescoping sum).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.LinearOPE

open W1Infinity.VOA VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

/-! ### The shift -/

section Shift

variable {R G J : Type*} [CommRing R] {D : LinearOPE R G} (ρ : LetterRep D J)

/-- The operators `a₍ₘ₎` for the fields of `D` and `m_j₍ₘ₊₁₎` for the letters. -/
def shiftOp (x : G ⊕ J) (m : ℤ) : Module.End R (D.extend ρ).Voa :=
  Voa.op (D.extend ρ) x (m + Sum.elim (fun _ => 0) (fun _ => 1) x)

/-- These operators satisfy the relations of the modes. -/
theorem shiftOp_satisfies : ModeAlg.Satisfies (D.extend ρ) (shiftOp ρ) := by
  intro x y m n
  refine LinearMap.ext fun v => ?_
  have key : ∀ (l : G ⊕ J →₀ R) (k : ℤ), (Finsupp.linearCombination R (fun c => shiftOp ρ c k) l) v =
      Finsupp.linearCombination R (fun c => shiftOp ρ c k v) l :=
    fun l k => map_linComb (LinearMap.applyₗ (R := R) v) _ l
  simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp, Module.algebraMap_end_apply, key]
  rw [show shiftOp ρ x m (shiftOp ρ y n v) = _ from Voa.op_op (D.extend ρ) x y _ _ v]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
  · -- the linear terms: the number of the letters is additive
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun c hc => congrArg _ ?_
    rcases of_mem_support_extend_lin ρ hc with ⟨a, b, rfl, rfl, d, -, rfl⟩ | ⟨a, j, h, i, -, rfl⟩
    · simp [shiftOp]
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [shiftOp, add_assoc]
      · simp [shiftOp, add_right_comm]
  · -- the vacuum terms contain no letters
    congr 1
    rcases x with a | i <;> rcases y with b | j
    · simp [LinearOPE.const]
    all_goals simp [LinearOPE.const, LinearOPE.extend]

/-- **The shift** `S`: the linear operator with `S|0⟩ = |0⟩`, `S a₍ₘ₎ = a₍ₘ₎ S` for the fields `a` of `D`, and
`S m_j₍ₘ₎ = m_j₍ₘ₊₁₎ S` for the letters. -/
def letterShift : Module.End R (D.extend ρ).Voa :=
  Voa.orbitMap (shiftOp_satisfies ρ) (v₀ := Voa.vac _) fun x m hm => by
    rcases x with a | j
    · exact Voa.op_vac _ _ (by simpa using hm)
    · exact Voa.op_vac _ _ (by simp only [Sum.elim_inr]; omega)

/-- The shift preserves the vacuum. -/
theorem letterShift_vac : letterShift ρ (Voa.vac _) = Voa.vac _ := Voa.orbitMap_vac _ _

/-- The shift commutes with the modes of the fields of `D`. -/
theorem letterShift_inl (a : G) (m : ℤ) (v : (D.extend ρ).Voa) :
    letterShift ρ (Voa.op _ (.inl a) m v) = Voa.op _ (.inl a) m (letterShift ρ v) := by
  refine (Voa.orbitMap_op (shiftOp_satisfies ρ) _ (.inl a) m v).trans ?_
  change Voa.op (D.extend ρ) (.inl a) (m + 0) _ = _
  rw [add_zero]; rfl

/-- The shift raises the modes of the letters by one. -/
theorem letterShift_inr (j : J) (m : ℤ) (v : (D.extend ρ).Voa) :
    letterShift ρ (Voa.op _ (.inr j) m v) = Voa.op _ (.inr j) (m + 1) (letterShift ρ v) :=
  Voa.orbitMap_op (shiftOp_satisfies ρ) _ (.inr j) m v

variable {ρ} in
/-- The translation operator on a mode of a field: `T x₍ₘ₎ = x₍ₘ₎ T - m x₍ₘ₋₁₎`. -/
private theorem transl_op' (x : G ⊕ J) (m : ℤ) (v : (D.extend ρ).Voa) : Voa.transl _ (Voa.op (D.extend ρ) x m v) =
    Voa.op _ x m (Voa.transl _ v) - (m : R) • Voa.op _ x (m - 1) v := by
  have h := Voa.transl_op (D.extend ρ) x m v
  rw [sub_eq_iff_eq_add] at h
  rw [h, neg_smul]; abel

/-- The translation operator. -/
local notation "𝒯" => Voa.transl (LinearOPE.extend D ρ)
/-- The shift. -/
local notation "𝒮" => letterShift ρ

variable {ρ}

/-- The shift preserves the number of letters. -/
theorem letterShift_mem_letterPart {k : ℕ} {v : (D.extend ρ).Voa} (hv : v ∈ letterPart ρ k) :
    𝒮 v ∈ letterPart ρ k := by
  refine (Submodule.span_le (p := (letterPart ρ k).comap 𝒮)).mpr ?_ hv
  rintro _ ⟨l, rfl, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap]
  clear hv
  induction l with
  | nil => rw [Voa.word_nil, letterShift_vac]; exact vac_mem_letterPart
  | cons x l ih =>
    obtain ⟨a | j, m⟩ := x
    · rw [Voa.word_cons, letterShift_inl, letterCount_cons_inl]
      exact op_inl_mem_letterPart a m ih
    · rw [Voa.word_cons, letterShift_inr, letterCount_cons_inr]
      exact op_inr_mem_letterPart j _ ih

/-- The shift is the identity on the vectors without letters. -/
theorem letterShift_of_mem_zero {v : (D.extend ρ).Voa} (hv : v ∈ letterPart ρ 0) : 𝒮 v = v := by
  refine LinearMap.mem_eqLocus.mp (letterPart_zero_le (S := LinearMap.eqLocus 𝒮 LinearMap.id)
    (letterShift_vac ρ) (fun a m v hv => ?_) hv)
  have hv' : 𝒮 v = v := hv
  exact (letterShift_inl ρ a m v).trans (congrArg _ hv')

/-- **The shift annihilates the Weyl module.** -/
theorem letterShift_of_mem_weyl {v : (D.extend ρ).Voa} (hv : v ∈ weyl ρ) : 𝒮 v = 0 := by
  refine LinearMap.mem_ker.mp (weyl_le ρ (S := LinearMap.ker 𝒮) (fun j => ?_) (fun a m v _ hv => ?_) hv)
  · change 𝒮 (Voa.op _ (.inr j) (-1) (Voa.vac _)) = 0
    rw [letterShift_inr, letterShift_vac]
    exact Voa.op_vac _ _ (by norm_num)
  · rw [LinearMap.mem_ker] at hv ⊢
    rw [letterShift_inl, hv, map_zero]

/-- **The commutator `[S, T] = 1`** on the vectors with one letter. -/
theorem letterShift_transl {v : (D.extend ρ).Voa} (hv : v ∈ oneLetter ρ) : 𝒮 (𝒯 v) = 𝒯 (𝒮 v) + v := by
  have h : oneLetter ρ ≤ LinearMap.eqLocus (𝒮 ∘ₗ 𝒯) (𝒯 ∘ₗ 𝒮 + LinearMap.id) := by
    refine oneLetter_le (fun j n u hu => ?_) fun a m v _ hv => ?_
    · change 𝒮 (𝒯 (Voa.op _ (.inr j) n u)) = 𝒯 (𝒮 (Voa.op _ (.inr j) n u)) + Voa.op _ (.inr j) n u
      rw [transl_op', map_sub, map_smul, letterShift_inr, letterShift_inr, letterShift_inr, letterShift_of_mem_zero hu,
        letterShift_of_mem_zero (transl_mem_letterPart hu), transl_op', sub_add_cancel, add_sub_cancel_right]
      push_cast; module
    · have hv' : 𝒮 (𝒯 v) = 𝒯 (𝒮 v) + v := hv
      change 𝒮 (𝒯 (Voa.op _ (.inl a) m v)) = 𝒯 (𝒮 (Voa.op _ (.inl a) m v)) + Voa.op _ (.inl a) m v
      rw [transl_op', map_sub, map_smul, letterShift_inl, letterShift_inl, letterShift_inl, hv', transl_op', map_add]
      abel
  exact h hv

/-- The powers of the shift preserve the number of letters. -/
private theorem pow_mem {k : ℕ} (n : ℕ) {v : (D.extend ρ).Voa} (hv : v ∈ letterPart ρ k) :
    (𝒮 ^ n) v ∈ letterPart ρ k := by
  induction n with
  | zero => exact hv
  | succ n ih => rw [pow_succ', mul_apply_eq_comp]; exact letterShift_mem_letterPart ih

/-- The relation `S^(k+1) T = T S^(k+1) + (k+1) S^k` on the vectors with one letter. -/
private theorem pow_transl (k : ℕ) {v : (D.extend ρ).Voa} (hv : v ∈ oneLetter ρ) :
    (𝒮 ^ (k + 1)) (𝒯 v) = 𝒯 ((𝒮 ^ (k + 1)) v) + ((k + 1 : ℕ) : R) • (𝒮 ^ k) v := by
  induction k with
  | zero => simpa using letterShift_transl hv
  | succ k ih =>
    have e : ∀ m, 𝒮 ((𝒮 ^ m) v) = (𝒮 ^ (m + 1)) v := fun m => by rw [pow_succ', mul_apply_eq_comp]
    rw [← e (k + 1), pow_succ' _ (k + 1), mul_apply_eq_comp, ih, map_add, map_smul, letterShift_transl (pow_mem _ hv),
      e, e]
    push_cast; module

/-- **The shift is locally nilpotent** on the vectors with one letter. -/
theorem exists_pow_letterShift_eq_zero {v : (D.extend ρ).Voa} (hv : v ∈ oneLetter ρ) :
    ∃ N, ∀ k, N ≤ k → (𝒮 ^ k) v = 0 := by
  let P : Submodule R (D.extend ρ).Voa :=
    { carrier := {v | ∃ N, ∀ k, N ≤ k → (𝒮 ^ k) v = 0}
      zero_mem' := ⟨0, fun k _ => map_zero _⟩
      add_mem' := by
        rintro x y ⟨N, hN⟩ ⟨L, hL⟩
        exact ⟨max N L, fun k hk => by rw [map_add, hN k (by omega), hL k (by omega), add_zero]⟩
      smul_mem' := by
        rintro c x ⟨N, hN⟩
        exact ⟨N, fun k hk => by rw [map_smul, hN k hk, smul_zero]⟩ }
  refine oneLetter_le (S := P) (fun j n u hu => ?_) (fun a m v _ hv => ?_) hv
  · -- the letter gets a large mode
    obtain ⟨B, hB⟩ := Voa.exists_bound (D.extend ρ) u
    have h : ∀ k : ℕ, (𝒮 ^ k) (Voa.op _ (.inr j) n u) = Voa.op _ (.inr j) (n + k) u := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, letterShift_inr, letterShift_of_mem_zero hu, Nat.cast_succ, add_assoc]
    exact ⟨(B - n).toNat, fun k hk => by rw [h]; exact hB _ _ (by omega)⟩
  · obtain ⟨N, hN⟩ := hv
    have h : ∀ k : ℕ, (𝒮 ^ k) (Voa.op _ (.inl a) m v) = Voa.op _ (.inl a) m ((𝒮 ^ k) v) := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, letterShift_inl, mul_apply_eq_comp]
    exact ⟨N, fun k hk => by rw [h, hN k hk, map_zero]⟩

/-! ### The projection to the Weyl module -/

variable [Algebra ℚ R]

variable (ρ) in
/-- **The projection to the Weyl module**: the partial sums of `∑ₖ (-1)ᵏ/k! TᵏSᵏ`. On a vector with one letter the value
is the same for all large `K`. -/
def weylProj (K : ℕ) : Module.End R (D.extend ρ).Voa :=
  ∑ k ∈ Finset.range K, ((-1 : R) ^ k * invFact R k) • (𝒯 ^ k * 𝒮 ^ k)

/-- The partial sums with one more term. -/
theorem weylProj_succ (K : ℕ) (v : (D.extend ρ).Voa) :
    weylProj ρ (K + 1) v = weylProj ρ K v + ((-1 : R) ^ K * invFact R K) • (𝒯 ^ K) ((𝒮 ^ K) v) := by
  rw [weylProj, Finset.sum_range_succ]; rfl

/-- The projection is the identity on the kernel of the shift. -/
private theorem weylProj_of_shift {v : (D.extend ρ).Voa} (h : 𝒮 v = 0) (K : ℕ) : weylProj ρ (K + 1) v = v := by
  induction K with
  | zero => rw [weylProj_succ]; simp [weylProj]
  | succ K ih => rw [weylProj_succ, ih, pow_succ (𝒮), mul_apply_eq_comp, h, map_zero, map_zero, smul_zero, add_zero]

/-- **The projection is the identity on the Weyl module.** -/
theorem weylProj_of_mem {v : (D.extend ρ).Voa} (hv : v ∈ weyl ρ) (K : ℕ) : weylProj ρ (K + 1) v = v :=
  weylProj_of_shift (letterShift_of_mem_weyl hv) K

/-- The projection of `Tv` is a telescoping sum. -/
private theorem weylProj_transl (K : ℕ) {v : (D.extend ρ).Voa} (hv : v ∈ oneLetter ρ) :
    weylProj ρ (K + 1) (𝒯 v) = ((-1 : R) ^ K * invFact R K) • (𝒯 ^ (K + 1)) ((𝒮 ^ K) v) := by
  induction K with
  | zero => rw [weylProj_succ]; simp [weylProj]
  | succ K ih =>
    have e : ∀ w, (𝒯 ^ (K + 1)) (𝒯 w) = (𝒯 ^ (K + 1 + 1)) w := fun w => by
      rw [pow_succ _ (K + 1), mul_apply_eq_comp]
    have hc : ((-1 : R) ^ (K + 1) * invFact R (K + 1)) * ((K + 1 : ℕ) : R) = -((-1 : R) ^ K * invFact R K) := by
      have h := invFact_succ_mul (𝕜 := R) K
      rw [pow_succ]
      linear_combination -(-1 : R) ^ K * h
    rw [weylProj_succ, ih, pow_transl K hv, map_add, map_smul, smul_add, smul_smul, hc, e]
    module

/-- Every vector with one letter is the sum of an element of the Weyl module and of a derivative. -/
private theorem oneLetter_le_sup : oneLetter ρ ≤ weyl ρ ⊔ (oneLetter ρ).map 𝒯 := by
  -- the sum of the spaces `Tᵏ(weyl ρ)` is stable under `T` and under the modes of the fields of `D`
  set M := ⨆ k : ℕ, (weyl ρ).map (𝒯 ^ k) with hM
  have hT : ∀ v ∈ M, 𝒯 v ∈ M := fun v hv => by
    refine (iSup_le fun k => ?_ : M ≤ M.comap 𝒯) hv
    rintro _ ⟨w, hw, rfl⟩
    refine Submodule.mem_iSup_of_mem (k + 1) ⟨w, hw, ?_⟩
    rw [pow_succ', mul_apply_eq_comp]
  have hop : ∀ a m, ∀ v ∈ M, Voa.op _ (.inl a) m v ∈ M := fun a m v hv => by
    refine (iSup_le fun k => ?_ : M ≤ M.comap (Voa.op _ (.inl a) m)) hv
    rintro _ ⟨w, hw, rfl⟩
    rw [Submodule.mem_comap]
    induction k generalizing m with
    | zero => exact Submodule.mem_iSup_of_mem 0 ⟨_, op_mem_weyl ρ a m hw, rfl⟩
    | succ k ih =>
      have h := transl_op' (ρ := ρ) (.inl a) m ((𝒯 ^ k) w)
      rw [pow_succ', mul_apply_eq_comp, sub_eq_iff_eq_add.mp h.symm]
      exact add_mem (hT _ (ih m)) (M.smul_mem _ (ih (m - 1)))
  -- it contains the vectors `m_j₍ₙ₎|0⟩`
  have hvac : ∀ j (n : ℤ), Voa.op (D.extend ρ) (.inr j) n (Voa.vac _) ∈ M := fun j n => by
    by_cases hn : 0 ≤ n
    · rw [Voa.op_vac _ _ hn]; exact zero_mem _
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -1 - k := ⟨(-1 - n).toNat, by omega⟩
      clear hn
      induction k with
      | zero => exact Submodule.mem_iSup_of_mem 0 ⟨_, letterVec_mem_weyl ρ j, by simp [Voa.gen]⟩
      | succ k ih =>
        have h := transl_op' (ρ := ρ) (.inr j) (-1 - (k : ℤ)) (Voa.vac _)
        rw [Voa.transl_vac, map_zero, zero_sub, ← neg_smul] at h
        have hu : IsUnit (-((-1 - (k : ℤ) : ℤ) : R)) := by rw [← Int.cast_neg]; exact isUnit_intCast (by omega)
        obtain ⟨c, hc⟩ := hu.exists_left_inv
        have h2 := M.smul_mem c (h ▸ hT _ ih)
        rw [smul_smul, hc, one_smul] at h2
        rwa [show (-1 : ℤ) - ((k + 1 : ℕ) : ℤ) = -1 - k - 1 by push_cast; ring]
  -- so it contains all vectors with one letter: move the letter to the right end
  have hle : oneLetter ρ ≤ M := by
    refine oneLetter_le (fun j n u hu => ?_) fun a m v _ hv => hop a m v hv
    let P : Submodule R (D.extend ρ).Voa := ⨅ (j : J) (n : ℤ), M.comap (Voa.op _ (.inr j) n)
    have hP : ∀ u, u ∈ P ↔ ∀ j n, Voa.op (D.extend ρ) (.inr j) n u ∈ M := fun u => by
      simp [P, Submodule.mem_iInf]
    refine (hP u).mp (letterPart_zero_le ((hP _).mpr hvac) (fun a m v hv => (hP _).mpr fun j n => ?_) hu) j n
    rw [hP] at hv
    have h0 : (D.extend ρ).const (.inr j) (.inl a) n m = 0 := by simp [LinearOPE.const, LinearOPE.extend]
    rw [Voa.op_op, h0, zero_smul, add_zero]
    refine add_mem (M.smul_mem _ (hop _ _ _ (hv j n))) ?_
    rw [Finsupp.linearCombination_apply]
    refine Submodule.finsuppSum_mem _ _ _ _ fun c hc => M.smul_mem _ ?_
    rcases of_mem_support_extend_lin ρ (Finsupp.mem_support_iff.mpr hc) with ⟨_, _, h, -⟩ | ⟨_, _, -, i, -, rfl⟩
    · exact absurd h Sum.inr_ne_inl
    · exact hv i _
  refine hle.trans (iSup_le fun k => ?_)
  rintro _ ⟨w, hw, rfl⟩
  have hpow : ∀ k : ℕ, (𝒯 ^ k) w ∈ oneLetter ρ := fun k => by
    induction k with
    | zero => exact weyl_le_oneLetter hw
    | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact transl_mem_letterPart ih
  rcases k with _ | k
  · exact Submodule.mem_sup_left hw
  · exact Submodule.mem_sup_right ⟨_, hpow k, by rw [pow_succ', mul_apply_eq_comp]⟩

/-- **The projection maps to the Weyl module**: for a vector `v` with one letter and all large `K` the partial sum
`weylProj ρ K` maps `v` to the Weyl module. -/
theorem exists_weylProj_mem {v : (D.extend ρ).Voa} (hv : v ∈ oneLetter ρ) :
    ∃ N, ∀ K, N ≤ K → weylProj ρ K v ∈ weyl ρ := by
  obtain ⟨w, hw, _, ⟨y, hy, rfl⟩, rfl⟩ := Submodule.mem_sup.mp (oneLetter_le_sup hv)
  obtain ⟨N, hN⟩ := exists_pow_letterShift_eq_zero hy
  refine ⟨N + 1, fun K hK => ?_⟩
  obtain ⟨K, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  rw [map_add, weylProj_of_mem hw, weylProj_transl K hy, hN K (by omega), map_zero, smul_zero, add_zero]
  exact hw

/-- **The Weyl module is the kernel of the shift** on the space of the vectors with one letter. -/
theorem mem_weyl_iff {v : (D.extend ρ).Voa} : v ∈ weyl ρ ↔ v ∈ oneLetter ρ ∧ letterShift ρ v = 0 := by
  refine ⟨fun h => ⟨weyl_le_oneLetter h, letterShift_of_mem_weyl h⟩, fun ⟨h, hS⟩ => ?_⟩
  obtain ⟨N, hN⟩ := exists_weylProj_mem h
  have h1 := hN (N + 1) (by omega)
  rwa [weylProj_of_shift hS] at h1

/-- An operator that commutes with the translation operator and with the shift commutes with the projections. -/
theorem commute_weylProj {Q : Module.End R (D.extend ρ).Voa} (hT : Commute Q (Voa.transl (D.extend ρ)))
    (hS : Commute Q (letterShift ρ)) (K : ℕ) : Commute Q (weylProj ρ K) :=
  Commute.sum_right _ _ _ fun k _ => ((hT.pow_right k).mul_right (hS.pow_right k)).smul_right _

/-- **Transfer of exactness to the Weyl module.** Let the operator `Q` commute with the translation operator and with
the shift. If an element of the Weyl module is `Qy` for a vector `y` with one letter, then it is `Qy₀` with `y₀` in the
Weyl module. -/
theorem exists_weyl_of_eq {Q : Module.End R (D.extend ρ).Voa} (hT : Commute Q (Voa.transl (D.extend ρ)))
    (hS : Commute Q (letterShift ρ)) {x y : (D.extend ρ).Voa} (hx : x ∈ weyl ρ) (hy : y ∈ oneLetter ρ) (h : Q y = x) :
    ∃ y₀ ∈ weyl ρ, Q y₀ = x := by
  obtain ⟨N, hN⟩ := exists_weylProj_mem hy
  refine ⟨weylProj ρ (N + 1) y, hN _ (by omega), ?_⟩
  rw [← mul_apply_eq_comp, (commute_weylProj hT hS _).eq, mul_apply_eq_comp, h, weylProj_of_mem hx]

end Shift
/-! ### The shift, modes and derivations -/

section Modes

variable {R G J : Type*} [CommRing R] [Algebra ℚ R] {D : LinearOPE R G} {ρ : LetterRep D J}

/-- If `S u₍ₙ₎ = u₍ₙ₊ₖ₎ S` for all `n`, then the same relation holds for `a₍ₘ₎u` in place of `u`. -/
private theorem shift_prod_step {k : ℤ} (a : G) (m : ℤ) {q : Parity} {u : (D.extend ρ).Voa}
    (hu : proj (𝕜 := R) q u = u) (h : ∀ (n : ℤ) (v : (D.extend ρ).Voa),
      letterShift ρ (prod (𝕜 := R) n u v) = prod (𝕜 := R) (n + k) u (letterShift ρ v)) (n : ℤ) (v : (D.extend ρ).Voa) :
    letterShift ρ (prod (𝕜 := R) n (Voa.op _ (.inl a) m u) v) =
      prod (𝕜 := R) (n + k) (Voa.op _ (.inl a) m u) (letterShift ρ v) := by
  have ha := Voa.gen_homog (D.extend ρ) (.inl a)
  rw [← Voa.prod_gen, borcherds_iterate (𝕜 := R) _ _ _ ha hu, borcherds_iterate (𝕜 := R) _ _ _ ha hu]
  obtain ⟨N, hN⟩ := truncation_nat (𝕜 := R) u v n
  obtain ⟨M, hM⟩ := truncation_nat (𝕜 := R) (Voa.gen (D.extend ρ) (.inl a)) v 0
  rw [map_finiteSum_add]
  · refine finiteSum_congr fun i => ?_
    rw [map_smul, map_sub, map_smul]
    simp only [Voa.prod_gen, letterShift_inl, h]
    rw [show n + (i : ℤ) + k = n + k + i by ring, show n + m - (i : ℤ) + k = n + k + m - i by ring]
  · refine ⟨max M N, fun i hi => ?_⟩
    have h3 := hM i (le_trans (le_max_left _ _) hi)
    rw [zero_add] at h3
    rw [hN i (le_trans (le_max_right _ _) hi), h3, map_zero, map_zero, smul_zero, sub_zero, smul_zero]

/-- **The shift commutes with the modes of the elements of `Voa D`.** -/
theorem letterShift_prod_extendHom (u : D.Voa) (n : ℤ) (v : (D.extend ρ).Voa) :
    letterShift ρ (prod (𝕜 := R) n (extendHom ρ u) v) = prod (𝕜 := R) n (extendHom ρ u) (letterShift ρ v) := by
  have hu : u ∈ Submodule.span R {v | ∃ l : List (G × ℤ), (∀ x ∈ l, x.2 < 0) ∧ v = Voa.word D l} :=
    Voa.span_word D ▸ Submodule.mem_top
  induction hu using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | smul c x _ hx => simp only [map_smul, LinearMap.smul_apply, hx]
  | mem x hx =>
    obtain ⟨l, -, rfl⟩ := hx
    induction l generalizing n v with
    | nil =>
      rw [Voa.word_nil, ← Voa.vac_eq, (extendHom ρ).map_vac]
      by_cases hn : n = -1
      · rw [hn, vac_neg_one, vac_neg_one]
      · rw [vac_prod_ne n _ hn, vac_prod_ne n _ hn, map_zero]
    | cons x l ih =>
      have h1 : proj (𝕜 := R) (Voa.wordPar D l) (extendHom ρ (Voa.word D l)) = extendHom ρ (Voa.word D l) := by
        rw [← VertexAlgHom.map_proj, Voa.word_homog]
      have h2 := shift_prod_step (ρ := ρ) (k := 0) x.1 x.2 h1 (fun n v => by rw [add_zero]; exact ih n v) n v
      rwa [add_zero, ← Voa.hom_op (extendHom_gen ρ)] at h2

/-- **The shift and the modes of the elements of the Weyl module**: `S w₍ₙ₎ = w₍ₙ₊₁₎ S`. -/
theorem letterShift_prod_weyl {w : (D.extend ρ).Voa} (hw : w ∈ weyl ρ) (n : ℤ) (v : (D.extend ρ).Voa) :
    letterShift ρ (prod (𝕜 := R) n w v) = prod (𝕜 := R) (n + 1) w (letterShift ρ v) := by
  induction hw using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | smul c x _ hx => simp only [map_smul, LinearMap.smul_apply, hx]
  | mem x hx =>
    obtain ⟨l, j, -, rfl⟩ := hx
    induction l generalizing n v with
    | nil =>
      change letterShift ρ (prod (𝕜 := R) n (letterVec ρ j) v) = prod (𝕜 := R) (n + 1) (letterVec ρ j) _
      rw [Voa.prod_gen, Voa.prod_gen, letterShift_inr]
    | cons x l ih => exact shift_prod_step x.1 x.2 (Voa.word_homog (D.extend ρ) _) (fun n v => ih n v) n v

/-- **A derivation commutes with the translation operator.** -/
theorem IsDerivation.commute_transl {D : LinearOPE R G} {π : Parity} {Q : Module.End R D.Voa}
    (hQ : IsDerivation D π Q) : Commute Q (Voa.transl D) := by
  refine LinearMap.ext fun v => ?_
  refine Voa.linearMap_ext (f := Q ∘ₗ Voa.transl D) (g := Voa.transl D ∘ₗ Q) ?_ (fun a m v _ hv => ?_) v
  · change Q (Voa.transl D (Voa.vac D)) = Voa.transl D (Q (Voa.vac D))
    rw [Voa.transl_vac, hQ.vac, map_zero, map_zero]
  · have hv' : Q (Voa.transl D v) = Voa.transl D (Q v) := hv
    change Q (Voa.transl D (Voa.op D a m v)) = Voa.transl D (Q (Voa.op D a m v))
    have h1 := Voa.transl_op D a m v
    have h2 := Voa.transl_op D a m (Q v)
    have h3 : Voa.transl D (prod (𝕜 := R) m (Q (Voa.gen D a)) v) =
        -(m : R) • prod (𝕜 := R) (m - 1) (Q (Voa.gen D a)) v + prod (𝕜 := R) m (Q (Voa.gen D a)) (Voa.transl D v) := by
      change T (𝕜 := R) (prod (𝕜 := R) m (Q (Voa.gen D a)) v) = _ + prod (𝕜 := R) m _ (T (𝕜 := R) v)
      rw [T_prod, prod_T_left]
    rw [sub_eq_iff_eq_add] at h1 h2
    rw [h1, map_add, map_smul, hQ.op, hQ.op, hQ.op, hv', map_add, map_smul, h2, h3]
    module

/-- **A derivation commutes with the shift**, if it maps the generators of `D` to `Voa D` and the letters to the Weyl
module. -/
theorem IsDerivation.commute_letterShift {π : Parity} {Q : Module.End R (D.extend ρ).Voa}
    (hQ : IsDerivation (D.extend ρ) π Q) (h0 : ∀ a, ∃ u, Q (Voa.gen _ (.inl a)) = extendHom ρ u)
    (h1 : ∀ j, Q (letterVec ρ j) ∈ weyl ρ) : Commute Q (letterShift ρ) := by
  refine LinearMap.ext fun v => ?_
  refine Voa.linearMap_ext (f := Q ∘ₗ letterShift ρ) (g := letterShift ρ ∘ₗ Q) ?_ (fun a m v _ hv => ?_) v
  · change Q (letterShift ρ (Voa.vac _)) = letterShift ρ (Q (Voa.vac _))
    rw [letterShift_vac, hQ.vac, map_zero]
  · have hv' : Q (letterShift ρ v) = letterShift ρ (Q v) := hv
    change Q (letterShift ρ (Voa.op _ a m v)) = letterShift ρ (Q (Voa.op _ a m v))
    rcases a with a | j
    · obtain ⟨u, hu⟩ := h0 a
      rw [letterShift_inl, hQ.op, hQ.op, map_add, map_smul, letterShift_inl, hv', hu, letterShift_prod_extendHom]
    · rw [letterShift_inr, hQ.op, hQ.op, map_add, map_smul, letterShift_inr, hv', letterShift_prod_weyl (h1 j)]

end Modes

end W1Infinity.BRST.LinearOPE
