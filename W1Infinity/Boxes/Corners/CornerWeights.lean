module

public import W1Infinity.Boxes.Modules.DegenerateModules
public import W1Infinity.Boxes.Annihilators.HeightFunction

import Mathlib.Tactic.LinearCombination
import W1Infinity.Boxes.Fock.BosonStep
import W1Infinity.Boxes.Annihilators.ExactAnnihilator
import W1Infinity.Boxes.Annihilators.HeightBound
import W1Infinity.Boxes.Recognition.Matching
import W1Infinity.Boxes.Recognition.RationalWeights
import W1Infinity.Yangian.HighestWeight.Existence

/-!
# The irreducible highest weight modules of the corner algebras

Let `K` be a field that contains `ℚ`, and let `Ψ = -ε₂/ε₁` be irrational. Consider `N₁`, `N₂`, `N₃` bosons of the three
kinds with arbitrary momenta. The function of the highest weight vector of their Fock module is

    ψ(u) = ∏ (u - x - εᵢ)/(u - x),

with one factor for every boson, where `i` is its kind and `x` its position. The Fock module is a module of the corner
algebra `Y_{N₁N₂N₃}` (`exists_fock`). Modules of `Y_{N₁N₂N₃}` are regarded as modules of `W_{1+∞}` through the
homomorphism `W_{1+∞} → Y_{N₁N₂N₃}`. Its kernel is the ideal of the box `N = (N₁, N₂, N₃)` (`ker_corner`). The numbers
`N₁`, `N₂`, `N₃` are arbitrary. For given `ψ(u)` let `bosonNumbers` be the set of all boxes `N` for which `ψ(u)` is a
function of `N₁`, `N₂`, `N₃` bosons.

*Modules of* `Y_{N₁N₂N₃}`.

* `exists_corner_module_of_bosons`: for all positions `x` there is an irreducible module of `Y_{N₁N₂N₃}` with a highest
  weight vector and with this function.
* `exists_bosons_of_corner_module`: let `K` be algebraically closed. **Then there are no other irreducible modules of**
  `Y_{N₁N₂N₃}` **with a highest weight vector.** T. Procházka and M. Rapčák conjectured in arXiv:1808.08837, Section
  4.4, that the highest weights of the modules of the corner algebras are parametrized in this way.

*Modules of* `W_{1+∞}`. Let `M` be an irreducible module of level `ψ` with a highest weight vector, and let `ψ(u)` be
its function.

* `boxIdeal_le_annihilator_iff`: let `K` be algebraically closed, and let `σ₃ψ = -h_N`. The ideal of the box `N`
  annihilates `M` if and only if `ψ(u)` is a function of `N₁`, `N₂`, `N₃` bosons.
* `annihilator_eq_boxIdeal_iff`, `annihilator_eq_bot_iff`: let `K` be algebraically closed. **The annihilator of** `M`
  is the ideal of the box `(N₁, N₂, N₃)`, where `N₁`, `N₂`, `N₃` are the smallest numbers of bosons with the function
  `ψ(u)`. If `ψ(u)` is not a function of bosons, then `M` is faithful.
* `boxIdeal_le_annihilator_tfae`: a criterion for every field `K`. Let `ψ(u) = ∏_{z ∈ Z} (u - z)/∏_{q ∈ Q} (u - q)` with
  zeros `Z` and poles `Q` in `K`, and let `σ₃ψ = -h_N`. The ideal of the box `N` annihilates `M` if and only if `ψ(u)`
  is a function of `N₁`, `N₂`, `N₃` bosons, and if and only if `∑_{z ∈ Z} f(z) - ∑_{q ∈ Q} f(q) ≤ N₁ + N₂ + N₃` for all
  height functions `f`. These are the maps `f : K → ℤ` for which `f(x + εᵢ)` is `f(x) + 1` or `f(x) - 2` for all `x` and
  `i` (`IsHeightFunction`).
* `isLeast_bosonNumbers_legs`: for the modules with three asymptotic Young diagrams at the level with `σ₃ψ = -h_N` the
  smallest numbers of bosons are the coordinates of the first box on the line of `N` that does not belong to the legs.

*The smallest numbers of bosons.*

* `exists_isLeast_bosonNumbers`: if `ψ(u)` is a function of bosons, then there are smallest numbers `N₁`, `N₂`, `N₃` of
  bosons with this function.
* `isGreatest_heightPairing`: their sum `N₁ + N₂ + N₃` is the largest of the numbers `∑_{z ∈ Z} f(z) - ∑_{q ∈ Q} f(q)`
  for height functions `f`.

An irreducible module with a highest weight vector is determined by its function, up to isomorphism
(`IsHighestWeight.exists_linearEquiv_iff_highestPsi` in `W1Infinity.Yangian.HighestWeight.Classification`, and
`exists_linearEquiv_corner_iff` in `W1Infinity.Boxes.Corners.CornerModules` for modules of `Y_{N₁N₂N₃}`).

**Proof of the classification.** An irreducible module with a function of `N₁`, `N₂`, `N₃` bosons is a quotient of a
submodule of the Fock module, so the ideal of the box `N` annihilates it
(`boxIdeal_le_annihilator_of_mem_bosonNumbers`). For the converse let the ideal of `N` annihilate `M`.

1. The function `ψ(u)` is rational (`hankelIdeal_ne_bot_of_boxIdeal_le`). For let the annihilator of `M` be the ideal of
   the box `c`. If `ψ(u)` were not rational, then one could take the tensor product with three bosons of the three kinds
   whose function is `1`, and it would follow that the annihilator of `M` is contained in the smaller ideal of
   `c + (1,1,1)`. So `ψ(u)` has zeros and poles in the algebraically closed field `K`.
2. For every height function `f` one has `∑_{z ∈ Z} f(z) - ∑_{q ∈ Q} f(q) ≤ N₁ + N₂ + N₃`
   (`heightPairing_le_of_boxIdeal_le`). For the height functions with one corner in every class of `K` modulo
   `ℤε₁ + ℤε₂` this follows from the annihilators of irreducible quotients of tensor products (`corner_bound`). The
   general case is reduced to this one by adding boxes and bosons (`boxIdeal_le_annihilator_add_box`). In every step
   both sides increase by one.
3. By the duality theorem of linear programming the poles and the zeros can be connected by bosons, with `Nᵢ` bosons of
   the kind `i` (`exists_bosons_of_heightPairing_le`).

*The annihilator.* The annihilator of `M` is an ideal and does not contain the vacuum. So it is zero or the ideal of a
box `N` with `σ₃ψ = -h_N` (`annihilator_eq_bot_or_eq_boxIdeal`). The ideal of a box `N'` is contained in the ideal of
`N` if and only if `N ≤ N'`. By the classification the annihilator is therefore the ideal of the smallest box in
`bosonNumbers`, and it is zero if this set is empty.

*The smallest numbers.* All boxes `N` in `bosonNumbers` have the same weight `h_N = -σ₃ψ`, where `ψ` is the level
(`level_of_mem_bosonNumbers`). So they lie on one line in the direction `(1,1,1)`, and there is a smallest one. Let
`ψ(u)` be the function of bosons with the positions `x`. Up to cancellation the points `x + εᵢ` are the zeros and the
points `x` are the poles. So `∑_{z ∈ Z} f(z) - ∑_{q ∈ Q} f(q)` is the sum of the differences `f(x + εᵢ) - f(x)`, which
are at most one. Therefore it is at most the number of the bosons (`heightPairing_le_of_mem_bosonNumbers`). By
`exists_matching` and `exists_bosons_of_paths` there are a height function and bosons with the function `ψ(u)` for which
the two numbers are equal. This value is the largest one, and the number of these bosons is the smallest one. For the
legs the smallest numbers follow from the annihilator, which is known (`annihilator_legs`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open VertexAlgebraTools VertexSuperAlgebra GeneratingFunctions W1Infinity.W1Inf.RationalModules
open VertexModule (IsIrreducible annihilator)

universe u

/-! ### Functions of bosons -/

section Bosons

variable {K : Type u} [Field K] {ε₁ ε₂ : K} {p : ℕ → K} {N : Box} {Z Q Z' Q' : Multiset K}

/-- The number `∑_{z ∈ Z} f(z) - ∑_{q ∈ Q} f(q)` depends only on the function with the zeros `Z` and the poles `Q`. For
a common zero and pole does not contribute. -/
theorem heightPairing_eq_of_hasDivisor (f : K → ℤ) {c : K} (h : HasDivisor c p Z Q) (h' : HasDivisor c p Z' Q') :
    heightPairing f Z Q = heightPairing f Z' Q' := by
  have h1 := congrArg (fun S => (S.map f).sum) (h.iff_add_eq_add.mp h')
  simp only [Multiset.map_add, Multiset.sum_add] at h1
  rw [heightPairing, heightPairing]
  linear_combination h1

/-- **The numbers of bosons that belong to a function.** The set of the boxes `N` such that
`ψ(u) = 1 + σ₃ ∑ₙ pₙ u^{-n-1}` is a product `∏ (u - x - εᵢ)/(u - x)` with `N₁`, `N₂`, `N₃` factors of the three kinds.
-/
def bosonNumbers (ε₁ ε₂ : K) (p : ℕ → K) : Set Box := {N | ∃ l : List (Fin 3 × K), kinds l = N ∧
  HasZerosPoles (sigma₃ ε₁ ε₂) p (l.map fun s => (s.2 + ![ε₁, ε₂, eps₃ ε₁ ε₂] s.1, s.2))}

/-- The level of a function of `N₁`, `N₂`, `N₃` bosons is given by `σ₃ψ = -h_N`. -/
theorem level_of_mem_bosonNumbers (h : N ∈ bosonNumbers ε₁ ε₂ p) : sigma₃ ε₁ ε₂ * p 0 + boxWeight ε₁ ε₂ N = 0 := by
  obtain ⟨l, rfl, hl⟩ := h
  rw [(HasZerosPoles.hasDivisor hl).mul_zero_eq, Multiset.sum_coe, Multiset.sum_coe, List.map_map, List.map_map,
    kinds_eq_sum]
  clear hl
  induction l with
  | nil => simp [boxWeight_zero]
  | cons s l ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, boxWeight_add, boxWeight_single] at ih ⊢
    linear_combination ih

/-- Let `Z` and `Q` be the zeros and the poles of `ψ(u)`. Then `ψ(u)` is a function of `N₁`, `N₂`, `N₃` bosons if and
only if there are bosons in these numbers such that `Z` together with the positions `x` of the bosons is the same
multiset as `Q` together with the points `x + εᵢ`. -/
theorem mem_bosonNumbers_iff (hd : HasDivisor (sigma₃ ε₁ ε₂) p Z Q) : N ∈ bosonNumbers ε₁ ε₂ p ↔
    ∃ l : List (Fin 3 × K), kinds l = N ∧ Z + (l.map Prod.snd : Multiset K) =
      Q + (l.map fun s => s.2 + ![ε₁, ε₂, eps₃ ε₁ ε₂] s.1 : Multiset K) := by
  refine exists_congr fun l => and_congr_right fun _ => ?_
  rw [add_comm Q, ← hd.iff_add_eq_add, ← hasDivisor_coe_iff]
  simp [Function.comp_def]

/-- **A bound for the number of bosons.** Let `Z` and `Q` be the zeros and the poles of a function of `N₁`, `N₂`, `N₃`
bosons. Then `∑_{z ∈ Z} f(z) - ∑_{q ∈ Q} f(q) ≤ N₁ + N₂ + N₃` for every height function `f`. For the left side is the
sum over the bosons of the differences `f(x + εᵢ) - f(x) ≤ 1`. -/
theorem heightPairing_le_of_mem_bosonNumbers (hd : HasDivisor (sigma₃ ε₁ ε₂) p Z Q) (hN : N ∈ bosonNumbers ε₁ ε₂ p)
    {f : K → ℤ} (hf : IsHeightFunction ε₁ ε₂ f) : heightPairing f Z Q ≤ (∑ i, N i : ℕ) := by
  obtain ⟨l, rfl, hl⟩ := hN
  rw [heightPairing_eq_of_hasDivisor f hd (HasZerosPoles.hasDivisor hl)]
  clear hl
  induction l with
  | nil => simp [heightPairing, kinds]
  | cons s l ih =>
    have h1 := (IsHeightFunction.iff_le_and_modEq.mp hf s.2 s.1).1
    have h2 : kinds (s :: l) = kinds l + Pi.single s.1 1 := by simp [kinds_eq_sum, add_comm]
    rw [h2, Box.sum_add_single]
    simp only [heightPairing, Multiset.map_coe, Multiset.sum_coe, List.map_map, List.map_cons, List.sum_cons,
      Function.comp_def] at ih ⊢
    omega

variable [Algebra ℚ K] (hε : LinearIndependent ℚ ![ε₁, ε₂])

include hε

/-- **The smallest numbers of bosons exist.** If `ψ(u)` is a function of bosons, then there are smallest numbers `N₁`,
`N₂`, `N₃` of bosons with this function. For all possible boxes `N` have the same weight `-σ₃p₀`. So they lie on a line
in the direction `(1,1,1)`. -/
theorem exists_isLeast_bosonNumbers (h : (bosonNumbers ε₁ ε₂ p).Nonempty) :
    ∃ N, IsLeast (bosonNumbers ε₁ ε₂ p) N := by
  obtain ⟨N, hN, hmin⟩ := wellFounded_lt.has_min _ h
  refine ⟨N, hN, fun N' hN' => ?_⟩
  obtain h1 | h1 | h1 := eq_or_forall_lt_of_boxWeight_eq hε
    (add_left_cancel ((level_of_mem_bosonNumbers hN).trans (level_of_mem_bosonNumbers hN').symm))
  · exact h1.le
  · exact fun i => (h1 i).le
  · exact absurd (Pi.lt_def.mpr ⟨fun i => (h1 i).le, 0, h1 0⟩) (hmin N' hN')

/-- **The smallest number of bosons is the largest value for height functions.** Let `ψ(u)` have the zeros `Z` and the
poles `Q`, and let `N₁`, `N₂`, `N₃` be the smallest numbers of bosons with the function `ψ(u)`. Then `N₁ + N₂ + N₃` is
the largest of the numbers `∑_{z ∈ Z} f(z) - ∑_{q ∈ Q} f(q)`, where `f` is a height function. -/
theorem isGreatest_heightPairing (hd : HasDivisor (sigma₃ ε₁ ε₂) p Z Q) (hN : IsLeast (bosonNumbers ε₁ ε₂ p) N) :
    IsGreatest {m | ∃ f, IsHeightFunction ε₁ ε₂ f ∧ heightPairing f Z Q = m} (∑ i, N i : ℕ) := by
  have h1 := fun f hf => heightPairing_le_of_mem_bosonNumbers hd hN.1 (f := f) hf
  refine ⟨?_, fun m ⟨f, hf, hm⟩ => hm ▸ h1 f hf⟩
  -- a height function and bosons with the same number, which is therefore at least `N₁ + N₂ + N₃`
  obtain ⟨f, l, hf, hQ, hZ, hl⟩ := exists_matching hε hd.card_eq h1
  obtain ⟨l', h2, h3⟩ := exists_bosons_of_paths (ε₁ := ε₁) (ε₂ := ε₂) l
  have h4 := heightPairing_eq_of_matching hl
  rw [hQ, hZ] at h3 h4
  refine ⟨f, hf, le_antisymm (h1 f hf) (h4 ▸ Nat.cast_le.mpr (Finset.sum_le_sum fun i _ => ?_))⟩
  exact hN.2 ((mem_bosonNumbers_iff hd).mpr ⟨l', h2, h3⟩) i

end Bosons

/-! ### Modules of `W_{1+∞}` -/

section Modules

variable {K : Type u} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ : K} (hε : LinearIndependent ℚ ![ε₁, ε₂]) {N : Box}

section Annihilator

variable {M : Type*} [AddCommGroup M] [Module K M] [VertexModule K (W1Inf K ε₁ ε₂ ψ) M]

variable (hM : IsIrreducible K (W1Inf K ε₁ ε₂ ψ) M) {ω : ℕ → K} {v : M} (hv : IsHighestWeight ε₁ ε₂ ψ M ω v)
  (hv0 : v ≠ 0)

include hM hv hv0

/-- **Modules with a function of bosons.** Let the function of an irreducible module with a highest weight vector be a
function of `N₁`, `N₂`, `N₃` bosons. Then the ideal of the box `N` annihilates the module, because it is a quotient of a
submodule of a Fock module. -/
theorem boxIdeal_le_annihilator_of_mem_bosonNumbers (hN : N ∈ bosonNumbers ε₁ ε₂ (highestPsi ε₁ ε₂ ψ ω)) :
    boxIdeal hε ψ N ≤ annihilator K (W1Inf K ε₁ ε₂ ψ) M := by
  have hψ := level_of_mem_bosonNumbers hN
  rw [highestPsi_zero] at hψ
  obtain ⟨l, rfl, hl⟩ := hN
  obtain ⟨F, h1, h2⟩ := exists_fock hε l hψ
  obtain rfl : F.weights = ω :=
    highestPsi_injective ε₁ ε₂ ψ (h1.unique (sigma₃_ne_zero_of_independent hε) hl)
  exact h2.trans (F.isHighestWeight.annihilator_le F.vector_ne_zero hv hv0 hM)

/-- Every irreducible module with a highest weight vector has the same annihilator as an irreducible module in the
universe of `K` with the same weights. -/
theorem IsHighestWeight.exists_pointedModule_annihilator_eq : ∃ P : PointedModule ε₁ ε₂ ψ,
    IsIrreducible K (W1Inf K ε₁ ε₂ ψ) P.carrier ∧ P.weights = ω ∧
      annihilator K (W1Inf K ε₁ ε₂ ψ) P.carrier = annihilator K (W1Inf K ε₁ ε₂ ψ) M := by
  obtain ⟨L, _, _, _, w, hL, hw0, hw⟩ := exists_irreducible_of_weights ε₁ ε₂ ψ ω
  exact ⟨⟨L, w, ω, hw0, hw⟩, hL, rfl, le_antisymm (hw.annihilator_le hw0 hv hv0 hM) (hv.annihilator_le hv0 hw hw0 hL)⟩

end Annihilator

include hε in
/-- **A criterion in terms of the zeros and poles.** Let `P` be an irreducible module with a highest weight vector and
with the function `ψ(u) = ∏_{z ∈ Z} (u - z)/∏_{q ∈ Q} (u - q)`, at the level with `σ₃ψ = -h_N`. The following are
equivalent: the ideal of the box `N` acts by zero on `P`; `∑_{z ∈ Z} f(z) - ∑_{q ∈ Q} f(q) ≤ N₁ + N₂ + N₃` for all
height functions `f`; `ψ(u)` is a function of `N₁`, `N₂`, `N₃` bosons. -/
theorem boxIdeal_le_annihilator_tfae (hψ : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ N = 0)
    {P : PointedModule ε₁ ε₂ ψ} (hP : IsIrreducible K (W1Inf K ε₁ ε₂ ψ) P.carrier) {Z Q : Multiset K}
    (hd : HasDivisor (sigma₃ ε₁ ε₂) P.psi Z Q) :
    [boxIdeal hε ψ N ≤ annihilator K (W1Inf K ε₁ ε₂ ψ) P.carrier,
      ∀ f, IsHeightFunction ε₁ ε₂ f → heightPairing f Z Q ≤ (∑ i, N i : ℕ), N ∈ bosonNumbers ε₁ ε₂ P.psi].TFAE := by
  tfae_have 1 → 2 := fun h f hf => heightPairing_le_of_boxIdeal_le hε hψ hP h hd hf
  tfae_have 2 → 3 := fun h => by
    have h1 := hd.mul_zero_eq
    rw [PointedModule.psi, highestPsi_zero] at h1
    exact (mem_bosonNumbers_iff hd).mpr
      (exists_bosons_of_heightPairing_le hε hd.card_eq (by linear_combination h1 - hψ) h)
  tfae_have 3 → 1 := boxIdeal_le_annihilator_of_mem_bosonNumbers hε hP P.isHighestWeight P.vector_ne_zero
  tfae_finish

section Theorem

variable {M : Type*} [AddCommGroup M] [Module K M] [VertexModule K (W1Inf K ε₁ ε₂ ψ) M]
  (hM : IsIrreducible K (W1Inf K ε₁ ε₂ ψ) M) {ω : ℕ → K} {v : M} (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) (hv0 : v ≠ 0)

include hM hv hv0

/-- **The irreducible highest weight modules of the corner algebras.** Let `Ψ = -ε₂/ε₁` be irrational, let `K` be
algebraically closed, let `N` be a box, and let `σ₃ψ = -h_N`. An irreducible module of `W_{1+∞}` of level `ψ` with a
highest weight vector `v ≠ 0` is annihilated by the ideal of the box `N` if and only if its function is
`ψ(u) = ∏ (u - x - εᵢ)/(u - x)` with `N₁`, `N₂`, `N₃` factors of the three kinds. -/
theorem boxIdeal_le_annihilator_iff [IsAlgClosed K] (hψ : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ N = 0) :
    boxIdeal hε ψ N ≤ annihilator K (W1Inf K ε₁ ε₂ ψ) M ↔ N ∈ bosonNumbers ε₁ ε₂ (highestPsi ε₁ ε₂ ψ ω) := by
  refine ⟨fun h => ?_, boxIdeal_le_annihilator_of_mem_bosonNumbers hε hM hv hv0⟩
  obtain ⟨P, hP, rfl, hPM⟩ := hv.exists_pointedModule_annihilator_eq hM hv0
  rw [← hPM] at h
  obtain ⟨Z, Q, hd⟩ := exists_hasDivisor (sigma₃_ne_zero_of_independent hε)
    (hankelIdeal_ne_bot_of_boxIdeal_le hε hψ hP h)
  exact ((boxIdeal_le_annihilator_tfae hε hψ hP hd).out 1 3).mp h

/-- **The annihilator of an irreducible highest weight module.** Let `Ψ = -ε₂/ε₁` be irrational and `K` algebraically
closed. The annihilator of an irreducible module with a highest weight vector is the ideal of the box `N` if and only if
`N₁`, `N₂`, `N₃` are the smallest numbers of bosons with its function. -/
theorem annihilator_eq_boxIdeal_iff [IsAlgClosed K] : annihilator K (W1Inf K ε₁ ε₂ ψ) M = boxIdeal hε ψ N ↔
    IsLeast (bosonNumbers ε₁ ε₂ (highestPsi ε₁ ε₂ ψ ω)) N := by
  -- if the annihilator is the ideal of a box, then this box belongs to the smallest numbers
  have key : ∀ {N : Box}, sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ N = 0 →
      annihilator K (W1Inf K ε₁ ε₂ ψ) M = boxIdeal hε ψ N → IsLeast (bosonNumbers ε₁ ε₂ (highestPsi ε₁ ε₂ ψ ω)) N :=
    fun hψ h => ⟨(boxIdeal_le_annihilator_iff hε hM hv hv0 hψ).mp h.ge, fun N' hN' => (boxIdeal_le_iff hε).mp
      (h ▸ boxIdeal_le_annihilator_of_mem_bosonNumbers hε hM hv hv0 hN')⟩
  refine ⟨fun h => key ((isIdeal_boxIdeal_iff hε).mp ?_) h, fun hN => ?_⟩
  · exact h ▸ fun x n _ hx => VertexModule.prod_mem_annihilator n x hx
  · have := hM.nontrivial
    obtain h | ⟨N', hψ, h⟩ := annihilator_eq_bot_or_eq_boxIdeal hε (ψ := ψ) (M := M)
    · have h1 := boxIdeal_le_annihilator_of_mem_bosonNumbers hε hM hv hv0 hN.1
      exact absurd (le_bot_iff.mp (h ▸ h1)) (boxIdeal_ne_bot hε N)
    · rw [h, (key hψ h).unique hN]

include hε in
/-- An irreducible module with a highest weight vector is faithful if and only if its function is not a function of
bosons. Here `K` is algebraically closed. -/
theorem annihilator_eq_bot_iff [IsAlgClosed K] :
    annihilator K (W1Inf K ε₁ ε₂ ψ) M = ⊥ ↔ bosonNumbers ε₁ ε₂ (highestPsi ε₁ ε₂ ψ ω) = ∅ := by
  refine ⟨fun h => Set.eq_empty_iff_forall_notMem.mpr fun N hN => boxIdeal_ne_bot (ψ := ψ) hε N ?_, fun h => ?_⟩
  · exact le_bot_iff.mp (h ▸ boxIdeal_le_annihilator_of_mem_bosonNumbers hε hM hv hv0 hN)
  · have := hM.nontrivial
    refine (annihilator_eq_bot_or_eq_boxIdeal hε).resolve_right fun ⟨N, hN, h1⟩ => ?_
    exact Set.notMem_empty N (h ▸ (boxIdeal_le_annihilator_iff hε hM hv hv0 hN).mp h1.ge)

end Theorem

include hε in
/-- **The smallest numbers of bosons for the legs.** Let `σ₃ψ = -h_N`. The function of the modules with the asymptotic
Young diagrams `Λ` is a function of `N'₁`, `N'₂`, `N'₃` bosons for the first box `N'` on the line of `N` that does not
belong to the legs, and these are the smallest numbers. -/
theorem isLeast_bosonNumbers_legs (hψ : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ N = 0) (Λ : Fin 3 → YoungDiagram) :
    IsLeast (bosonNumbers ε₁ ε₂ (legsSeq ε₁ ε₂ ψ Λ)) ((legs Λ).firstOutside N) := by
  refine ⟨exists_hasZerosPoles_legsSeq hε ((legs Λ).firstOutside_notMem N) ?_, fun N' h => ?_⟩
  · rw [(boxWeight_eq_iff hε).mpr ⟨_, (legs Λ).coe_firstOutside N⟩, hψ]
  · -- the ideal of `N'` annihilates the module, and the annihilator is known
    obtain ⟨M, _, _, _, ω, v, hM, hv0, hv, hω⟩ := exists_irreducible_legs hε ψ Λ
    have h1 := boxIdeal_le_annihilator_of_mem_bosonNumbers hε hM hv hv0 (hω ▸ h)
    exact (boxIdeal_le_iff hε).mp (annihilator_legs hε hψ hM hv hv0 hω ▸ h1)

end Modules

/-! ### Modules of the corner algebras -/

section Corner

variable {K : Type u} [Field K] [Algebra ℚ K] {ε₁ ε₂ ε₃ : Kˣ} (h : (ε₁ : K) + ε₂ + ε₃ = 0) {N₁ N₂ N₃ : ℕ}
  (hε : LinearIndependent ℚ ![(ε₁ : K), ε₂])

include hε

/-- **Existence.** Let `Ψ = -ε₂/ε₁` be irrational. For arbitrary positions `x` of `N₁`, `N₂`, `N₃` bosons of the three
kinds the algebra `Y_{N₁N₂N₃}` has an irreducible module with a highest weight vector `v ≠ 0` and with the function
`ψ(u) = ∏ (u - x - εᵢ)/(u - x)`. It is unique up to isomorphism (`exists_linearEquiv_corner_iff`). -/
theorem exists_corner_module_of_bosons (l : List (Fin 3 × K)) (hl : kinds l = ![N₁, N₂, N₃]) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module K M) (_ : VertexModule K (YAlgebra ε₁ ε₂ ε₃ h N₁ N₂ N₃) M)
      (ω : ℕ → K) (v : M), IsIrreducible K (YAlgebra ε₁ ε₂ ε₃ h N₁ N₂ N₃) M ∧ v ≠ 0 ∧
        letI := VertexModule.comap (M := M) (toY ε₁ ε₂ ε₃ h N₁ N₂ N₃)
        IsHighestWeight (ε₁ : K) ε₂ (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃) M ω v ∧
          HasZerosPoles (sigma₃ (ε₁ : K) ε₂) (highestPsi (ε₁ : K) ε₂ (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃) ω)
            (l.map fun s => (s.2 + ![(ε₁ : K), ε₂, eps₃ (ε₁ : K) ε₂] s.1, s.2)) := by
  have hψ := sigma₃_mul_cornerLevel_add ε₁ ε₂ ε₃ h N₁ N₂ N₃
  obtain ⟨P, h1, h2⟩ := exists_fock hε l (hl ▸ hψ)
  -- the irreducible module with the highest weights of the Fock module is a module of the quotient `Y_{N₁N₂N₃}`
  obtain ⟨M, _, _, _, v, hM, hv0, hv⟩ :=
    exists_irreducible_of_weights (ε₁ : K) ε₂ (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃) P.weights
  have hφ := toY_surjective ε₁ ε₂ ε₃ h N₁ N₂ N₃
  have hk : LinearMap.ker (toY ε₁ ε₂ ε₃ h N₁ N₂ N₃).toLinearMap ≤ annihilator K (W1Inf K (ε₁ : K) ε₂ _) M := by
    rw [ker_toY, ker_corner ε₁ ε₂ ε₃ h hε, ← hl]
    exact h2.trans (P.isHighestWeight.annihilator_le P.vector_ne_zero hv hv0 hM)
  refine ⟨M, _, _, VertexModule.descend _ hφ hk, P.weights, v, VertexModule.isIrreducible_descend _ hφ hk hM, hv0, ?_⟩
  rw [VertexModule.comap_descend _ hφ hk]
  exact ⟨hv, h1⟩

/-- **Completeness.** Let `Ψ = -ε₂/ε₁` be irrational, and let `K` be algebraically closed. Then for all `N₁`, `N₂`, `N₃`
every irreducible module of `Y_{N₁N₂N₃}` with a highest weight vector `v ≠ 0` has the function
`ψ(u) = ∏ (u - x - εᵢ)/(u - x)` for some positions `x` of `N₁`, `N₂`, `N₃` bosons of the three kinds. -/
theorem exists_bosons_of_corner_module [IsAlgClosed K] {M : Type*} [AddCommGroup M] [Module K M]
    [VertexModule K (YAlgebra ε₁ ε₂ ε₃ h N₁ N₂ N₃) M]
    (hM : IsIrreducible K (YAlgebra ε₁ ε₂ ε₃ h N₁ N₂ N₃) M) {ω : ℕ → K} {v : M}
    (hv : letI := VertexModule.comap (M := M) (toY ε₁ ε₂ ε₃ h N₁ N₂ N₃)
      IsHighestWeight (ε₁ : K) ε₂ (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃) M ω v) (hv0 : v ≠ 0) :
    ∃ l : List (Fin 3 × K), kinds l = ![N₁, N₂, N₃] ∧
      HasZerosPoles (sigma₃ (ε₁ : K) ε₂) (highestPsi (ε₁ : K) ε₂ (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃) ω)
        (l.map fun s => (s.2 + ![(ε₁ : K), ε₂, eps₃ (ε₁ : K) ε₂] s.1, s.2)) := by
  have hφ := toY_surjective ε₁ ε₂ ε₃ h N₁ N₂ N₃
  let := VertexModule.comap (M := M) (toY ε₁ ε₂ ε₃ h N₁ N₂ N₃)
  have hM' : IsIrreducible K (W1Inf K (ε₁ : K) ε₂ (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃)) M :=
    (VertexModule.isIrreducible_comap_iff _ hφ).mpr hM
  refine (boxIdeal_le_annihilator_iff hε hM' hv hv0 (sigma₃_mul_cornerLevel_add ε₁ ε₂ ε₃ h N₁ N₂ N₃)).mp ?_
  rw [← ker_corner ε₁ ε₂ ε₃ h hε, ← ker_toY]
  exact VertexModule.ker_le_annihilator_comap _

end Corner

end W1Infinity.W1Inf
