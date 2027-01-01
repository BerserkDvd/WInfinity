module

public import W1Infinity.Boxes.Annihilators.Bounded

import W1Infinity.Boxes.Recognition.LowestVectors
import W1Infinity.Yangian.HighestWeight.QuasiFinite
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Recognition of bounded modules by finitely many coefficients of the function

Let `ε₁`, `ε₂` be linearly independent over `ℚ`, let `Λ` be a triple of Young diagrams, and let `N` be a box outside of
the legs with a zero coordinate. Let `U` be a module of `W_{1+∞}` at the level with `σ₃ψ = -h_N` that is bounded by
`(Λ, N)` (`IsBounded`). So `L₀` has the eigenvalues `h_Λ + d`, `d = 0, 1, 2, …`, and the dimensions of the eigenspaces
are at most the numbers of the plane partitions with the legs `Λ` that do not contain the box `N` and have `d` boxes
outside of the legs.

* `IsBounded.isIrreducible_of_lowest`: **let `x ≠ 0` be a vector of `U` with `L₀x = h_Λx`, and let `n₀ = N₁ + N₂ + N₃`.
  Suppose that the generators `ψ_n`, `n < 2n₀`, of the affine Yangian act on `x` by the first `2n₀` coefficients of the
  function of the legs.** Then `x` is a highest weight vector with the function of the legs, `x` generates `U`, and `U`
  is irreducible.
* `W1Inf.IsHighestWeight.yangianPsi_three_apply`: the eigenvalue of the generator `ψ₃` on a highest weight vector is a
  polynomial in the eigenvalues of `J₀`, `L₀` and `V₀`. The eigenvalues of `ψ₀`, `ψ₁`, `ψ₂` are `ψ`, `J₀`, `2L₀`.
* `card_avoidStates_one`: there are at most `n₀` plane partitions with the legs `Λ` that do not contain `N` and have one
  box outside of the legs.

*Proof.* The vector `x` is a highest weight vector, because `L₀` has no eigenvalues `h_Λ - n` with `n ≥ 1`, and the
eigenspace for `h_Λ` is one-dimensional (`IsBounded.exists_isHighestWeight_of`). The function `ψ_x(u)` of `x` is a
quotient of polynomials of degree at most the dimension of the eigenspace for `h_Λ + 1` (`levelOneEquiv`). The function
of the legs is a product of `n₀` functions of the form `(u - a)/(u - b)` (`exists_hasZerosPoles_legsSeq`). In particular
there are at most `n₀` plane partitions with one box outside of the legs. So both functions are quotients of polynomials
of degree at most `n₀`. The coefficients of such a function satisfy a linear recurrence relation of the order `n₀`, and
two such functions are equal if the first `2n₀` coefficients agree (`GeneratingFunctions.eq_of_hankelIdeal`). The
irreducibility is the recognition theorem `isIrreducible_of_finrank`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools GeneratingFunctions W1Infinity.W1Inf BoxSet Polynomial

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ : K} (hε : LinearIndependent ℚ ![ε₁, ε₂])
  {Λ : Fin 3 → YoungDiagram} {ψ : K} {N : Box}

/-! ### The numbers of states -/

/-- The number of the bosons of the three kinds in a list is the length of the list. -/
private theorem sum_kinds {α : Type*} (l : List (Fin 3 × α)) : kinds l 0 + kinds l 1 + kinds l 2 = l.length := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    obtain ⟨i, a⟩ := s
    simp only [kinds, List.map_cons, List.count_cons] at ih ⊢
    fin_cases i <;> simp <;> omega

section Function

include hε

/-- **The function of the legs is a quotient of polynomials of degree at most `N₁ + N₂ + N₃`** at the level with
`σ₃ψ = -h_N`, if `N` is outside of the legs: there is a monic polynomial of at most this degree that gives a linear
recurrence relation for the coefficients. -/
theorem exists_mem_hankelIdeal_legsSeq (hN : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ N = 0) (hNΛ : N ∉ (legs Λ).boxes) :
    ∃ f : K[X], f.Monic ∧ f.natDegree ≤ N 0 + N 1 + N 2 ∧ GeneratingFunctions.hankelIdeal (legsSeq ε₁ ε₂ ψ Λ) =
      Ideal.span {f} := by
  obtain ⟨l, rfl, hl⟩ := exists_hasZerosPoles_legsSeq hε hNΛ hN
  obtain ⟨h1, h2⟩ := hl.finrank_le (sigma₃_ne_zero_of_independent hε)
  obtain ⟨f, hf, h3⟩ := GeneratingFunctions.exists_monic_hankelIdeal_eq_span h1
  refine ⟨f, hf, ?_, h3⟩
  rw [← GeneratingFunctions.finrank_quotient h3, sum_kinds]
  exact h2.trans (List.length_map _).le

/-- **The number of the plane partitions with one box outside of the legs** that do not contain `N` is at most
`N₁ + N₂ + N₃`, if `N` is outside of the legs and has a zero coordinate. -/
theorem card_avoidStates_one (hN : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ N = 0) (hNΛ : N ∉ (legs Λ).boxes)
    (h0 : ∃ i, N i = 0) : Nat.card {T : AvoidStates (legs Λ) N // T.1.size = 1} ≤ N 0 + N 1 + N 2 := by
  -- it is the dimension of the space of level one in the irreducible module for the legs
  obtain ⟨M, _, _, _, ω, v, hM, hv0, hv, hω⟩ := exists_irreducible_legs hε ψ Λ
  obtain ⟨h, hh⟩ := hv.exists_modeL_zero
  obtain ⟨f, -, hf, h1⟩ := exists_mem_hankelIdeal_legsSeq hε hN hNΛ
  have hiff : ∀ T : SkewPartition (legs Λ), (∀ b ∈ T.added, sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b ≠ 0) ↔
      ∀ b ∈ T.added, b ≠ N := fun T => by
    rw [SkewPartition.forall_added_iff hε hN, firstOutside_eq_self hNΛ h0]
    exact ⟨fun h1 b hb e => h1 (.inr (e ▸ hb)), fun h1 h2 => h2.elim hNΛ fun h3 => h1 N h3 rfl⟩
  have h2 := finrank_eigenspace_legs hε hM hv hv0 hω hh 1
  rw [Nat.cast_one, ← hv.levelOne_eq_eigenspace hh (hM.generated_eq_top hv0),
    ← (Submodule.quotEquivOfEqBot _ (hv.levelOneNull_eq_bot hv0 hM)).finrank_eq, (levelOneEquiv hv0 hv).finrank_eq, hω,
    GeneratingFunctions.finrank_quotient h1] at h2
  have h3 : Nat.card {T : SkewStates (legs Λ) ε₁ ε₂ ψ // T.1.size = 1} =
      Nat.card {T : AvoidStates (legs Λ) N // T.1.size = 1} :=
    Nat.card_congr ((Equiv.subtypeEquivRight hiff).subtypeEquiv fun T => Iff.rfl)
  rw [← h3, ← h2]
  exact hf

end Function

/-! ### Lowest vectors -/

variable {U : Type*} [AddCommGroup U] [Module K U] [VertexModule K (W1Inf K ε₁ ε₂ ψ) U]

/-- **The eigenvalue of `ψ₃`** on a highest weight vector `x` with `J₀x = jx`, `L₀x = lx` and `V₀x = wx` is
`3w - σ₃ψl + σ₃j²/2`. -/
theorem W1Inf.IsHighestWeight.yangianPsi_three_apply {ω : ℕ → K} {x : U}
    (hx : IsHighestWeight ε₁ ε₂ ψ U ω x) {j l w : K} (hj : modeJ ε₁ ε₂ ψ U 0 x = j • x)
    (hl : modeL ε₁ ε₂ ψ U 0 x = l • x) (hw : modeV ε₁ ε₂ ψ U 0 x = w • x) :
    yangianPsi ε₁ ε₂ ψ U 3 x = (3 * w - sigma₃ ε₁ ε₂ * ψ * l + sigma₃ ε₁ ε₂ * j ^ 2 / 2) • x := by
  have _ : CharZero K := algebraRat.charZero K
  have hB : Yangian.bilocal (modeJ ε₁ ε₂ ψ U) (smooth_modeJ ε₁ ε₂ ψ U) x = 0 := by
    rw [Yangian.bilocal, VertexAlgebraTools.locSum_apply]
    refine finiteSum_eq_zero fun m => ?_
    rw [LinearMap.smul_apply, mul_apply_eq_comp, hx.modeJ_of_pos (by omega), map_zero, smul_zero]
  have h1 : ratHalf K = 1 / 2 := by simp [ratHalf]
  have h2 : ratInv K 6 = 1 / 6 := by simp [ratInv]
  rw [yangianPsi_three, yangianT, Yangian.hamiltonian]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, mul_apply_eq_comp, hj, hl, hw, hB,
    map_smul, h1, h2]
  match_scalars
  field_simp
  ring

include hε in
/-- **Recognition by the lowest vector.** Let `σ₃ψ + h_N = 0`, where the box `N` is outside of the legs `Λ` and has a
zero coordinate, and let `n₀ = N₁ + N₂ + N₃`. Let `U` be bounded by `(Λ, N)`, and let `x ≠ 0` be a vector with
`L₀x = h_Λx` for the conformal weight `h_Λ` of the legs, on which `ψ_n` acts by the coefficient `n` of the function of
the legs for all `n < 2n₀`. Then `x` is a highest weight vector with the function of the legs, `x` generates `U`, and
`U` is irreducible. -/
theorem IsBounded.isIrreducible_of_lowest (hU : IsBounded ε₁ ε₂ ψ Λ N U)
    (hN : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ N = 0) (hNΛ : N ∉ (legs Λ).boxes) (h0 : ∃ i, N i = 0) {x : U}
    (hx0 : x ≠ 0) (hx : modeL ε₁ ε₂ ψ U 0 x = legsWeight ε₁ ε₂ ψ Λ • x)
    (hp : ∀ n < 2 * (N 0 + N 1 + N 2), yangianPsi ε₁ ε₂ ψ U n x = legsSeq ε₁ ε₂ ψ Λ n • x) :
    ∃ ω, IsHighestWeight ε₁ ε₂ ψ U ω x ∧ highestPsi ε₁ ε₂ ψ ω = legsSeq ε₁ ε₂ ψ Λ ∧
      VertexModule.generated K (W1Inf K ε₁ ε₂ ψ) x = ⊤ ∧ VertexModule.IsIrreducible K (W1Inf K ε₁ ε₂ ψ) U := by
  obtain ⟨ω, hω⟩ := hU.exists_isHighestWeight_of hx0 hx
  -- the space of level one of `x` has at most the dimension `n₀`
  have h1 : FiniteDimensional K (levelOne ε₁ ε₂ ψ U x) ∧
      Module.finrank K (levelOne ε₁ ε₂ ψ U x) ≤ N 0 + N 1 + N 2 := by
    obtain ⟨hfin, h2⟩ := hU.2 1
    have h3 : levelOne ε₁ ε₂ ψ U x ≤ (modeL ε₁ ε₂ ψ U 0).eigenspace (legsWeight ε₁ ε₂ ψ Λ + ((1 : ℕ) : K)) :=
      fun y hy => Module.End.mem_eigenspace_iff.mpr (by rw [Nat.cast_one]; exact modeL_zero_of_mem_levelOne hx hy)
    exact ⟨Submodule.finiteDimensional_of_le h3, (Submodule.finrank_mono h3).trans
      (h2.trans (card_avoidStates_one hε hN hNΛ h0))⟩
  obtain ⟨hfin, h2⟩ := h1
  -- so the function of `x` has at most `n₀` poles
  have h3 : GeneratingFunctions.hankelIdeal (highestPsi ε₁ ε₂ ψ ω) ≠ ⊥ :=
    GeneratingFunctions.finiteDimensional_quotient_iff.mp (Module.Finite.equiv (levelOneEquiv hx0 hω))
  obtain ⟨g, hg, h4⟩ := GeneratingFunctions.exists_monic_hankelIdeal_eq_span h3
  have h5 : g.natDegree ≤ N 0 + N 1 + N 2 := by
    rw [← GeneratingFunctions.finrank_quotient h4, ← (levelOneEquiv hx0 hω).finrank_eq]
    exact (Submodule.finrank_quotient_le _).trans h2
  obtain ⟨f, hf, h6, h7⟩ := exists_mem_hankelIdeal_legsSeq hε hN hNΛ
  have h8 : highestPsi ε₁ ε₂ ψ ω = legsSeq ε₁ ε₂ ψ Λ :=
    GeneratingFunctions.eq_of_hankelIdeal hg hf (h4 ▸ Ideal.mem_span_singleton_self g)
      (h7 ▸ Ideal.mem_span_singleton_self f)
      fun n hn => smul_left_injective K hx0 ((hω.yangianPsi_apply n).symm.trans (hp n (by omega)))
  exact ⟨ω, hω, h8, isIrreducible_of_finrank hε hN hNΛ h0 hω hx0 h8 hx hU.1 hU.2⟩

end W1Infinity
