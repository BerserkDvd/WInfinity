module

public import W1Infinity.Boxes.Modules.DegenerateModules

import Mathlib.Algebra.Order.Sub.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import W1Infinity.Boxes.Fock.BosonStep
import W1Infinity.Boxes.Legs.LegSteps
import W1Infinity.Yangian.HighestWeight.Existence

/-!
# The annihilator of the modules with three asymptotic Young diagrams

Let `K` be a field that contains `ℚ`, let `ε₁`, `ε₂` be linearly independent over `ℚ`, and let `Λ` be a triple of Young
diagrams. Let `M` be the irreducible module of `W_{1+∞}` of level `ψ` with the function of `legs Λ`
(`exists_irreducible_legs`). This file computes the annihilator of `M`, that is the ideal of all states `a` with
`a₍ₙ₎ = 0` on `M` for all `n`. The boxes `N + k(1,1,1)`, `k ∈ ℤ`, are called the line of `N`. The level with
`σ₃ψ = -h_N` is the same for all of them.

* `annihilator_legs`: at the level with `σ₃ψ = -h_N` the annihilator of `M` is the ideal of the first box on the line of
  `N` that does not belong to `legs Λ`.
* `boxIdeal_le_annihilator_legs_iff`: at this level the ideal of the box `N` itself acts by zero on `M` if and only if
  `N` does not belong to `legs Λ`. For `N = (N₁, N₂, N₃)` this ideal is the kernel of `W_{1+∞} → Y_{N₁N₂N₃}`. So `M` is
  a module of `Y_{N₁N₂N₃}` if and only if `N` does not belong to `legs Λ`.
* `annihilator_eq_bot`: if `-σ₃ψ` is not the weight of a box, then every module different from zero is faithful, because
  `W_{1+∞}` is simple.

*Proof of the first statement.* We may assume that `N` is the first box on its line outside of the legs. That the
ideal of `N` annihilates `M` is `boxIdeal_le_annihilator_legs`. For the other inclusion the bosons are split off one
by one, along the path of `exists_steps_legs`. For `m ≤ N` let `S_m = legs Λ ∪ avoiding m`, where `avoiding m` is the
set of all boxes except those with `b ≥ m`. Let `F_m(u)` be the function with the poles and zeros of `S_m`, so that
`(u + σ₃ψ)F_m(u)` belongs to `S_m`. Let `P_m` be the irreducible module with the function `(u - h_N)F_m(u)`. Since
`S_0 = legs Λ`, we have `P_0 = M`. Since `N` does not belong to the legs, `S_N = avoiding N` and `F_N(u) = 1/(u - h_N)`.
So `P_N` has the function `1`. In general `P_m` has the level that belongs to the box `N - m`. We show by induction on
the sum of the coordinates of `N - m` that the annihilator of `P_m` is contained in the ideal of the box `N - m`
(`annihilator_le_boxIdeal_sup_avoiding`). For `m = 0` this is the statement.

* For `m = N` the ideal of the box `0` is the largest proper ideal, and there is nothing to show.
* For `m ≠ N` there are a direction `i` with `mᵢ < Nᵢ` and a box `c ≥ m` with `cᵢ = mᵢ`, such that the boxes `b ≥ m`
  with `bᵢ = mᵢ` that do not belong to the legs are the boxes `b ≥ c` with `bᵢ = mᵢ` (`exists_direction`). The function
  of `P_m` is the function of `P_{m+eᵢ}`, multiplied by `(u - h_c - εᵢ)/(u - h_c)` (`BoxSet.pole_sup_avoiding`). By
  induction the annihilator of `P_{m+eᵢ}` is contained in the ideal of the box `N - m - eᵢ`. By
  `annihilator_le_boxIdeal_add_single` it is enough to show that the function of `P_{m+eᵢ}` has no zero at the weights
  of the boxes `b ≥ c` with `bᵢ = mᵢ`. The function `F_{m+eᵢ}` has neither a zero nor a pole there
  (`BoxSet.pole_sup_avoiding_eq_zero`). The factor `u - h_N` vanishes there only if `b` lies on the line of `N`. But
  then `N ≤ b`, since `N` is the first box of this line outside of the legs, and `Nᵢ ≤ bᵢ = mᵢ < Nᵢ`, a contradiction.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools VertexSuperAlgebra GeneratingFunctions W1Infinity.W1Inf BoxSet RationalModules
open VertexModule (IsIrreducible annihilator)

universe u

/-! ### The order of the pole next to the legs -/

/-- Let `b` be a box that does not belong to `S`, and let `m ≤ b` with `bᵢ = mᵢ`. Then the function of the set
`S ∪ avoiding (m + eᵢ)` has no pole and no zero at the weight of `b`. -/
theorem BoxSet.pole_sup_avoiding_eq_zero {S : BoxSet} {m b : Box} {i : Fin 3} (hm : m ≤ b) (hi : b i = m i)
    (hb : b ∉ S.boxes) : (S ⊔ avoiding (m + Pi.single i 1)).pole b = 0 := by
  -- a box `c ≥ b` with `cᵢ ≤ mᵢ + 1` has the depth `mᵢ + 1 - cᵢ`; the depth with respect to `S` is not positive
  have h : ∀ c, b ≤ c → c i ≤ m i + 1 → (S ⊔ avoiding (m + Pi.single i 1)).depth c = m i + 1 - c i := fun c hc hci => by
    have h1 : S.depth c ≤ 0 := not_lt.mp fun h => hb (S.isLowerSet hc (S.depth_pos_iff.mp h))
    have h2 : ∀ j, m j ≤ c j := hm.trans hc
    have h3 := h2 0; have h4 := h2 1; have h5 := h2 2
    rw [depth_sup, depth_avoiding]
    fin_cases i <;> simp at hci ⊢ <;> omega
  have h1 : ∀ j, (S ⊔ avoiding (m + Pi.single i 1)).depth (b + (1 - Pi.single j 1)) = if j = i then 1 else 0 :=
    fun j => by
      rw [h _ (le_add_of_nonneg_right zero_le) (by simp [hi])]
      by_cases hj : j = i <;> simp [hi, hj]
  have h2 : ∀ j, (S ⊔ avoiding (m + Pi.single i 1)).depth (b + Pi.single j 1) = 1 - if j = i then 1 else 0 :=
    fun j => by
      rw [h _ (le_add_of_nonneg_right zero_le) (by by_cases hj : j = i <;> simp [hi, hj])]
      by_cases hj : j = i <;> simp [hi, hj]
  simp [pole, h1, h2]

/-! ### The theorem -/

section Modules

variable {K : Type u} [Field K] [Algebra ℚ K] {ε₁ ε₂ : K} (hε : LinearIndependent ℚ ![ε₁, ε₂]) {ψ : K}
  {Λ : Fin 3 → YoungDiagram} {N : Box}

/-- **The induction over the bosons.** Let `N` be the first box on its line outside of the legs, and let `m + d = N`.
At the level with `σ₃ψ = -h_d` let `P` be an irreducible module with a function `∏ (u - aⱼ)/(u - bⱼ)` that has at the
weights of the boxes the zeros and poles of the function `F_m(u)` of the set `legs Λ ∪ avoiding m`, multiplied by
`u - h_N`. Then the annihilator of `P` is contained in the ideal of the box `d`. For `m = 0` this is the statement on
the legs. -/
theorem annihilator_le_boxIdeal_sup_avoiding [DecidableEq K] (hN : N ∉ (legs Λ).boxes)
    (hN' : ∀ b, SameLine b N → b ∉ (legs Λ).boxes → N ≤ b) {m d : Box} (hd : m + d = N)
    (hψ : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ d = 0) {P : PointedModule ε₁ ε₂ ψ}
    (hP : IsIrreducible K (W1Inf K ε₁ ε₂ ψ) P.carrier) {l : List (K × K)}
    (hl : HasZerosPoles (sigma₃ ε₁ ε₂) P.psi l)
    (hc : ∀ b, ((l.map Prod.snd).count (boxWeight ε₁ ε₂ b) : ℤ) - (l.map Prod.fst).count (boxWeight ε₁ ε₂ b) =
      (legs Λ ⊔ avoiding m).pole b - if SameLine b N then 1 else 0) :
    annihilator K (W1Inf K ε₁ ε₂ ψ) P.carrier ≤ boxIdeal hε ψ d := by
  have hσ := sigma₃_ne_zero_of_independent hε
  induction hn : ∑ i, d i generalizing d m ψ l with
  | zero =>
    have : Nontrivial P.carrier := hP.nontrivial
    exact annihilator_le_boxIdeal_of_eq_zero hε hψ ⟨0, Finset.sum_eq_zero_iff.mp hn 0 (Finset.mem_univ 0)⟩
  | succ n ih =>
    obtain ⟨i, c, hi, hmc, hci, h⟩ := exists_direction (m := m) (hd ▸ le_add_of_nonneg_right zero_le) hN fun h => by
      rw [h, add_eq_left] at hd
      simp [hd] at hn
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + Pi.single i 1 := by
      refine ⟨d - Pi.single i 1, (tsub_add_cancel_of_le (update_le_iff.mpr ⟨?_, fun _ _ => zero_le⟩)).symm⟩
      have : m i + d i = N i := congrFun hd i
      omega
    -- the level `χ` of one boson of the kind `i`, and the level `ψ` of the remaining bosons
    obtain ⟨χ, hχ⟩ : ∃ χ, sigma₃ ε₁ ε₂ * χ + boxWeight ε₁ ε₂ (Pi.single i 1) = 0 :=
      ⟨-(boxWeight ε₁ ε₂ (Pi.single i 1) / sigma₃ ε₁ ε₂), by rw [mul_neg, mul_div_cancel₀ _ hσ, neg_add_cancel]⟩
    obtain ⟨ψ, rfl⟩ : ∃ ψ', ψ = ψ' + χ := ⟨ψ - χ, (sub_add_cancel ψ χ).symm⟩
    have hψ' : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ d = 0 := by
      rw [boxWeight_add] at hψ
      linear_combination hψ - hχ
    -- the irreducible module `P'` with the function of `P`, multiplied by `(u - h_c)/(u - h_c - εᵢ)`
    have hq := (hasZerosPoles_ite (sigma₃ ε₁ ε₂) (-χ)).shiftSeq (boxWeight ε₁ ε₂ (c + Pi.single i 1))
    rw [List.map_singleton, zero_add, show -(sigma₃ ε₁ ε₂ * -χ) + boxWeight ε₁ ε₂ (c + Pi.single i 1) =
      boxWeight ε₁ ε₂ c by rw [boxWeight_add]; linear_combination hχ] at hq
    obtain ⟨M, _, _, _, ω, v, hM, hv0, hv, hω⟩ := exists_irreducible_of_psi (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ)
      (p := GeneratingFunctions.mulSeq (sigma₃ ε₁ ε₂) P.psi
        (GeneratingFunctions.shiftSeq (boxWeight ε₁ ε₂ (c + Pi.single i 1)) fun n => if n = 0 then -χ else 0))
      (by simp [GeneratingFunctions.mulSeq, PointedModule.psi, highestPsi_zero])
    let P' : PointedModule ε₁ ε₂ ψ := ⟨M, v, ω, hv0, hv⟩
    let l' := l ++ [(boxWeight ε₁ ε₂ c, boxWeight ε₁ ε₂ (c + Pi.single i 1))]
    have hl' : HasZerosPoles (sigma₃ ε₁ ε₂) P'.psi l' := by
      change HasZerosPoles _ (highestPsi ε₁ ε₂ ψ ω) _
      rw [hω]
      exact hl.mulSeq hq
    -- it belongs to the set `legs Λ ∪ avoiding (m + eᵢ)`
    have hc' : ∀ b, ((l'.map Prod.snd).count (boxWeight ε₁ ε₂ b) : ℤ) - (l'.map Prod.fst).count (boxWeight ε₁ ε₂ b) =
        (legs Λ ⊔ avoiding (m + Pi.single i 1)).pole b - if SameLine b N then 1 else 0 := fun b => by
      have h1 := hc b
      rw [pole_sup_avoiding hmc hci h] at h1
      simp only [l', List.map_append, List.count_append, List.map_singleton, List.count_singleton, beq_iff_eq,
        boxWeight_eq_iff_sameLine hε]
      push_cast
      linear_combination h1
    have h2 := ih (by rw [← hd]; abel) hψ' (P := P') hM hl' hc' (by simpa [Finset.sum_add_distrib] using hn)
    refine annihilator_le_boxIdeal_add_single hε hψ' hM hl' h2 (x := boxWeight ε₁ ε₂ c) (fun c' hc0 => ?_) hP ?_
    · -- its function has no zero at the weights of the boxes `c + c'` with `c'ᵢ = 0`
      have h3 : m ≤ c + c' := hmc.trans (le_add_of_nonneg_right zero_le)
      have h4 : (c + c') i = m i := by simp [hc0, hci]
      have h5 : c + c' ∉ (legs Λ).boxes := (h _ h3 h4).mp (le_add_of_nonneg_right zero_le)
      have h6 : ¬SameLine (c + c') N := fun h6 => by
        have := Pi.le_def.mp (hN' _ h6 h5) i
        omega
      have h7 := hc' (c + c')
      rw [pole_sup_avoiding_eq_zero h3 h4 h5, ite_eq_right h6, boxWeight_add] at h7
      omega
    · -- the function of `P` is the function of `P'`, multiplied by `(u - h_c - εᵢ)/(u - h_c)`
      rw [HasZerosPoles] at hl ⊢
      simp only [l', List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, boxWeight_add]
      linear_combination (1 - PowerSeries.C (boxWeight ε₁ ε₂ c + boxWeight ε₁ ε₂ (Pi.single i 1)) * PowerSeries.X) *
        (1 - PowerSeries.C (boxWeight ε₁ ε₂ c) * PowerSeries.X) * hl

include hε in
/-- If `-σ₃ψ` is not the weight of a box, then every module different from zero is faithful, because the algebra is
simple. -/
theorem annihilator_eq_bot (hψ : ∀ b : Box, sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b ≠ 0) {M : Type*} [AddCommGroup M]
    [Module K M] [VertexModule K (W1Inf K ε₁ ε₂ ψ) M] [Nontrivial M] : annihilator K (W1Inf K ε₁ ε₂ ψ) M = ⊥ :=
  ((isSimple_iff_forall_boxWeight hε).mpr hψ _ fun a n _ hx => VertexModule.prod_mem_annihilator n a hx).resolve_right
    fun h => VertexModule.vac_notMem_annihilator (R := K) (V := W1Inf K ε₁ ε₂ ψ) (M := M) (h ▸ Submodule.mem_top)

variable (hψ : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ N = 0) {M : Type*} [AddCommGroup M] [Module K M]
  [VertexModule K (W1Inf K ε₁ ε₂ ψ) M] (hM : IsIrreducible K (W1Inf K ε₁ ε₂ ψ) M) {ω : ℕ → K} {v : M}
  (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) (hv0 : v ≠ 0) (hω : highestPsi ε₁ ε₂ ψ ω = legsSeq ε₁ ε₂ ψ Λ)

include hψ hM hv hv0 hω

/-- **The annihilator of a module with three asymptotic Young diagrams.** Let `N` be a box. At the level with
`σ₃ψ = -h_N` the annihilator of the irreducible module with the eigenvalues `legsSeq ε₁ ε₂ ψ Λ` is the ideal of the
first box on the line of `N` in the direction `(1,1,1)` that does not belong to the legs. -/
theorem annihilator_legs : annihilator K (W1Inf K ε₁ ε₂ ψ) M = boxIdeal hε ψ ((legs Λ).firstOutside N) := by
  classical
  have hσ := sigma₃_ne_zero_of_independent hε
  -- we may replace `N` by the first box on its line outside of the legs
  have hN := (legs Λ).firstOutside_notMem N
  have hN' : ∀ b, SameLine b ((legs Λ).firstOutside N) → b ∉ (legs Λ).boxes → (legs Λ).firstOutside N ≤ b :=
    fun b hb hb' => by
      obtain ⟨k, hk⟩ := sameLine_iff.mp hb
      exact BoxSet.firstOutside_le (k := (legs Λ).depth N - k) (fun j => by
        have := hk j; have := (legs Λ).coe_firstOutside N j; omega) hb'
  replace hψ : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ ((legs Λ).firstOutside N) = 0 := by
    rw [(boxWeight_eq_iff hε).mpr ⟨_, (legs Λ).coe_firstOutside N⟩, hψ]
  refine le_antisymm ?_ (boxIdeal_le_annihilator_legs hε hN hψ hM hv hv0 hω)
  -- the irreducible module in the universe of `K`
  obtain ⟨M', _, _, _, ω', v', hM', hv0', hv', hω'⟩ := exists_irreducible_legs hε ψ Λ
  obtain rfl : ω = ω' := highestPsi_injective _ _ _ (hω.trans hω'.symm)
  refine (hv.annihilator_le hv0 hv' hv0' hM').trans ?_
  -- the zeros and poles of its function; the pole at `h_N` is cancelled by the factor `u - h_N`
  obtain ⟨l, -, h⟩ := exists_steps_legs hN
  let l' : List (K × K) := l.map fun s => (boxWeight ε₁ ε₂ (s.2 + Pi.single s.1 1), boxWeight ε₁ ε₂ s.2)
  have hl : HasZerosPoles (sigma₃ ε₁ ε₂) (highestPsi ε₁ ε₂ ψ ω) l' := by
    convert hasZerosPoles_divisorSeq hσ ψ l' using 1
    rw [hω, legsSeq_eq hε (h.hasDivisor hε), eq_neg_of_add_eq_zero_left hψ, neg_neg]
    simp [l', Function.comp_def]
  refine annihilator_le_boxIdeal_sup_avoiding hε hN hN' (m := 0) (zero_add _) hψ (P := ⟨M', v', ω, hv0', hv'⟩) hM' hl
    fun b => ?_
  rw [sup_eq_left.mpr fun b hb => (hb zero_le).elim, ← (h.hasDivisor hε).count_boxWeight]
  simp only [l', List.map_map, Function.comp_def, Multiset.map_coe, Multiset.coe_count, List.map_cons, List.count_cons,
    beq_iff_eq, boxWeight_eq_iff_sameLine hε]
  push_cast
  ring

/-- **Which corner algebras act.** Let `N` be a box with `σ₃ψ = -h_N`. The ideal of `N` annihilates the irreducible
module with the eigenvalues `legsSeq ε₁ ε₂ ψ Λ` if and only if `N` does not belong to the legs. For `N = (N₁, N₂, N₃)`
this ideal is the kernel of `W_{1+∞} → Y_{N₁N₂N₃}` (`ker_corner`). -/
theorem boxIdeal_le_annihilator_legs_iff :
    boxIdeal hε ψ N ≤ annihilator K (W1Inf K ε₁ ε₂ ψ) M ↔ N ∉ (legs Λ).boxes := by
  rw [annihilator_legs hε hψ hM hv hv0 hω, boxIdeal_le_iff]
  exact ⟨fun h hN => (legs Λ).firstOutside_notMem N ((legs Λ).isLowerSet h hN),
    BoxSet.firstOutside_le (k := 0) fun i => (add_zero _).symm⟩

end Modules

end W1Infinity
