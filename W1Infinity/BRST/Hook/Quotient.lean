module

public import W1Infinity.BRST.CornerQuotient
public import W1Infinity.BRST.Hook.FieldProperties
public import W1Infinity.BRST.Hook.FieldWeights
public import W1Infinity.BRST.Hook.ReductionCurrents
public import W1Infinity.BRST.Hook.Closed

import W1Infinity.BRST.Bounds
import W1Infinity.BRST.Hook.HookBound
import W1Infinity.BRST.Hook.HookLimit
import W1Infinity.BRST.Hook.Miura
import Mathlib.Tactic.FinCases

/-!
# The coset of the Drinfeld-Sokolov reduction is a quotient of `W_{1+∞}`

Let `p` be the parities of `M` even and `L` odd indices, and let `n ≥ 1`, `N = M + n`. Let `W` be the Drinfeld-Sokolov
reduction of `V^Ψ(𝔤𝔩(N|L))` for the nilpotent element with one Jordan block of the size `n` (`HookReduction p q Ψ`).
It contains the currents of `𝔤𝔩(M|L)`, and `hookCoset p q Ψ` is the coset `Com(𝔤𝔩(M|L), W)`, realized in the affine
algebra of the parabolic subalgebra `𝔭`. The number `q` is the column of the indices of `𝔤𝔩(M|L)`; it describes the
choice of the good grading.

* `exists_hook_hom`: for irrational `Ψ` there is a surjective homomorphism from `W_{1+∞}(1, -Ψ)` to `hookCoset p q Ψ`
  that maps `J`, `T`, `V` to the explicit fields `hookField p q Ψ`. Its kernel is the ideal of the box
  `(L, M, M + n)`.

*Proof.* As in the case without a reduction (`W1Infinity.BRST.CosetQuotients`), this follows from three facts. The
explicit fields belong to the coset (`hookField_closed`, `hookField_comm`). The Miura map `r` maps them to the images
of `J`, `T`, `V` under a homomorphism from `W_{1+∞}` whose kernel is the ideal of the box (`exists_miura`). The
character of the coset is not larger than the generating function of the plane partitions that do not contain the box
(`finrank_hookCoset_le`, `finrank_hookInv_le`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra W1Infinity.Fock VertexSuperAlgebra LinearOPE W1Inf

universe u

variable {K : Type u} [Field K] [Algebra ℚ K]

/-- For `Ψ ≠ 0, 1` the explicit fields belong to the coset. -/
theorem hookField_mem {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (p : I → Parity) (q : Fin n) {Ψ : K}
    (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1) (i : Fin 3) : hookField p q Ψ i ∈ (hookCoset p q Ψ).carrier :=
  ⟨(mem_hookClosed p q Ψ).mpr (hookField_closed p q h0 h1 i), mem_commutant.mpr (hookField_comm p q Ψ i)⟩

/-- **The coset of the reduction is a quotient of `W_{1+∞}`.** For irrational `Ψ` there is a surjective homomorphism
from `W_{1+∞}(1, -Ψ)` to the coset with the values `hookField p q Ψ` on `J`, `T`, `V`. Its kernel is the ideal of the
box `(L, M, M + n)`. -/
theorem exists_hook_hom {k n : ℕ} (p : Fin k → Parity) (q : Fin n) {Ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ)
    (hε : LinearIndependent ℚ ![(1 : K), -Ψ]) :
    ∃ φ : VertexAlgHom K (W1Inf K 1 (-Ψ) (hookLevel p n Ψ)) (hookCoset p q Ψ).carrier,
      (∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p q Ψ i) ∧
        LinearMap.ker φ.toLinearMap = boxIdeal hε _ (hookBox p n) ∧ Function.Surjective φ := by
  have h0 := ne_zero_of_irrational hΨ
  have h1 := ne_one_of_irrational hΨ
  obtain ⟨A, _, _, _, r, f, hf, hr⟩ := exists_miura p q hΨ hε
  have hfin : ∀ m, Module.Finite K ((hookWeight p q Ψ).wtSpace m) := fun m => by
    have _ : CharZero K := algebraRat.charZero K
    exact (hookWeight p q Ψ).finite_wtSpace (fun _ => Nat.mul_pos two_pos (Nat.add_pos_left one_pos _)) two_pos m
  obtain ⟨φ, h2, h3, h4, h5, h6⟩ := exists_hom_of_bounds (hookCoset_isGrading p q Ψ) f
    (r.comp (hookCoset p q Ψ).valHom)
    (j := ⟨_, hookField_mem p q h0 h1 0⟩) (t := ⟨_, hookField_mem p q h0 h1 1⟩) (v := ⟨_, hookField_mem p q h0 h1 2⟩)
    (hookField_wt p q Ψ 0) (hookField_wt p q Ψ 1) (hookField_wt p q Ψ 2) (hr 0) (hr 1) (hr 2) hε hf
    (fun w => by
      have := hfin (2 * w)
      exact Module.Finite.of_injective (LinearMap.codRestrict ((hookWeight p q Ψ).wtSpace (2 * w))
        ((hookCoset p q Ψ).carrier.subtype ∘ₗ (Submodule.comap _ _).subtype) fun x => x.2)
        fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : (hookWeight p q Ψ).wtSpace (2 * w) => z.1) h)))
    fun w => by
      have h7 := (finrank_hookInv_le (K := K) (n := n) p w).2
      refine le_trans ?_ ((finrank_hookCoset_le p q hΨ (2 * w)).trans h7)
      rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype]
  refine ⟨φ, fun i => ?_, h5, h6⟩
  fin_cases i
  · exact congrArg Subtype.val h2
  · exact congrArg Subtype.val h3
  · exact congrArg Subtype.val h4

end W1Infinity.BRST.Hook
