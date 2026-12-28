module

public import W1Infinity.Boxes.FockModules
public import W1Infinity.Boxes.Legs
public import W1Infinity.Boxes.SkewStates
public import W1Infinity.Yangian.Divisors

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import W1Infinity.Boxes.LegSteps
import W1Infinity.Yangian.Classification

/-!
# Modules with three asymptotic Young diagrams

Let `K` be a field that contains `ℚ`, and let `ε₁`, `ε₂` be linearly independent over `ℚ`. Let `Λ` be a triple of Young
diagrams, and let `legs Λ` be the smallest set of boxes with these asymptotic Young diagrams in the three directions.
The plane partitions with the asymptotic Young diagrams `Λ` are the sets `S = legs Λ ∪ T` for the finite extensions `T`
of `legs Λ` (`hasAsymptotics_iff`).

**Modules of `W_{1+∞}`.**

* `exists_irreducible_legs`: for every level `ψ` there is an irreducible module of `W_{1+∞}` with a highest weight
  vector and with the function

      ψ(u) = (u + σ₃ψ)/u ∏ Rᵢ(u - h_c),      Rᵢ(z) = z(z + εᵢ)/((z - εⱼ)(z - εₖ)),   {i, j, k} = {1, 2, 3}.

  The product is over the infinite rows of `legs Λ`, where `i` is the direction and `c` the first box of the row. They
  are listed in `legsRows`. The eigenvalues of the `ψ_n` that belong to this function are the sequence `legsSeq`. The
  module is unique up to isomorphism, since it is determined by the function
  (`IsHighestWeight.exists_linearEquiv_iff_highestPsi`). Different triples `Λ` have different functions
  (`legsSeq_injective`), so their modules are not isomorphic.
* `legsSeq_eq`: the function does not depend on the choice of the rows. It can be computed from any description of the
  zeros and poles of the function that belongs to the set `legs Λ`.
* `exists_basis_legs`: the module has a basis of joint eigenvectors of the `ψ_n`, labelled by the plane partitions `S`
  with the asymptotic Young diagrams `Λ` for which `S ∖ legs Λ` contains no box `b` with `σ₃ψ + h_b = 0`. The `e_j` add
  and the `f_j` remove boxes. The eigenvalue of `L₀` exceeds that of the highest weight vector by the number of boxes of
  `S ∖ legs Λ`. So the dimensions of the eigenspaces of `L₀` count these plane partitions (`finrank_eigenspace_legs`).
  For the quantum toroidal algebra of `gl₁` such bases are due to Feigin, Jimbo, Miwa and Mukhin (arXiv:1110.5310, §3).

**The corner algebras.** Let `N = (N₁, N₂, N₃)`.

* `boxIdeal_le_annihilator_legs`: if `N` does not belong to `legs Λ`, then at the level of the corner algebra
  `Y_{N₁N₂N₃}` the kernel of `W_{1+∞} → Y_{N₁N₂N₃}` acts by zero on the module. So the module is a module of
  `Y_{N₁N₂N₃}`. If `N` belongs to `legs Λ`, this applies to the first box `N + k(1,1,1)` that does not belong to
  `legs Λ`, because the corner algebras of all these boxes have the same level.

The modules of the corner algebras are described in `W1Infinity.Boxes.CornerModules`.

*Proof of the statement on corner algebras.* By `exists_steps_legs` the function of the module at the level with
`σ₃ψ = -h_N` is the function of a Fock module with `N₁`, `N₂`, `N₃` bosons of the three kinds. This Fock module is a
module of `Y_{N₁N₂N₃}` (`exists_fock`), and the irreducible module is a quotient of a submodule of it.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA VertexSuperAlgebra W1Inf BoxSet
open VertexModule (IsIrreducible IsHom annihilator)
open PowerSeries (C X)

universe u

/-! ### The function of the legs -/

section Function

variable {K : Type u} [Field K] {ε₁ ε₂ : K}

/-- The eigenvalue of `ψ₀` for the function `(u + σ₃ψ) ∏_{z ∈ Z} (u - z)/∏_{p ∈ P} (u - p)` is
`ψ + (∑_{p ∈ P} p - ∑_{z ∈ Z} z)/σ₃`. -/
theorem divisorSeq_zero (hσ : sigma₃ ε₁ ε₂ ≠ 0) (ψ : K) (Z P : Multiset K) :
    divisorSeq ε₁ ε₂ ψ Z P 0 = ψ + (P.sum - Z.sum) / sigma₃ ε₁ ε₂ := by
  -- the coefficient of `y` in a product of series with the constant term one
  have key : ∀ (M : Multiset K) (f : K → PowerSeries K), (∀ a, PowerSeries.constantCoeff (f a) = 1) →
      PowerSeries.constantCoeff (M.map f).prod = 1 ∧
        PowerSeries.coeff 1 (M.map f).prod = (M.map fun a => PowerSeries.coeff 1 (f a)).sum := fun M f hf => by
    induction M using Multiset.induction_on with
    | empty => simp [PowerSeries.coeff_one]
    | cons a M ih => simp [PowerSeries.coeff_one_mul, hf, ih.1, ih.2]
  obtain ⟨h1, h2⟩ := key Z (fun z => 1 - C z * X) fun a => by simp
  obtain ⟨h3, h4⟩ := key P Yangian.invOneSub fun a => by
    rw [Yangian.invOneSub, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, pow_zero]
  rw [divisorSeq, zero_add, PowerSeries.coeff_one_mul, PowerSeries.coeff_one_mul, map_mul PowerSeries.constantCoeff
    (Multiset.prod _), h1, h2, h3, h4]
  simp [Yangian.invOneSub, PowerSeries.coeff_one, PowerSeries.coeff_succ_mul_X, Multiset.sum_map_neg']
  field_simp
  ring

/-- The function `(u + σ₃ψ) ∏_{z ∈ Z} (u - z)/∏_{p ∈ P} (u - p)` has the zeros `-σ₃ψ` and `z ∈ Z` and the poles
`p ∈ P`. -/
theorem hasDivisor_divisorSeq (hσ : sigma₃ ε₁ ε₂ ≠ 0) (ψ : K) {Z P : Multiset K}
    (hc : Multiset.card P = Multiset.card Z + 1) :
    RationalModules.HasDivisor (sigma₃ ε₁ ε₂) (divisorSeq ε₁ ε₂ ψ Z P) (-(sigma₃ ε₁ ε₂ * ψ) ::ₘ Z) P where
  card_eq := by rw [Multiset.card_cons, hc]
  prod_eq := by
    rw [psiSeries_divisorSeq hσ, Multiset.map_cons, Multiset.prod_cons, map_neg]
    linear_combination (1 + C (sigma₃ ε₁ ε₂ * ψ) * X) * (Z.map fun z => 1 - C z * X).prod *
      Yangian.prod_one_sub_mul_prod_invOneSub P

/-- Let `l` be a list of pairs `(aₙ, xₙ)`. If the zeros are the `aₙ`, and the poles are `-σ₃ψ` and the `xₙ`, then the
factor `u + σ₃ψ` cancels, and the function is `ψ(u) = ∏ (u - aₙ)/(u - xₙ)`. -/
theorem hasZerosPoles_divisorSeq (hσ : sigma₃ ε₁ ε₂ ≠ 0) (ψ : K) (l : List (K × K)) :
    RationalModules.HasZerosPoles (sigma₃ ε₁ ε₂) (divisorSeq ε₁ ε₂ ψ (l.map Prod.fst : List K)
      (-(sigma₃ ε₁ ε₂ * ψ) :: l.map Prod.snd : List K)) l :=
  RationalModules.hasDivisor_coe_iff.mp (RationalModules.hasDivisor_cons.mp (hasDivisor_divisorSeq hσ ψ (by simp)))

/-- The eigenvalues of the `ψ_n` on the highest weight vector for the three asymptotic Young diagrams `Λ`. The function
is `ψ(u) = (u + σ₃ψ)/u ∏ Rᵢ(u - h_c)`, where the product is over the rows `(i, c)` of the legs (`legsRows`), and
`Rᵢ(z) = z(z + εᵢ)/((z - εⱼ)(z - εₖ))`. -/
def legsSeq (ε₁ ε₂ ψ : K) (Λ : Fin 3 → YoungDiagram) : ℕ → K :=
  divisorSeq ε₁ ε₂ ψ ((rowZeros (legsRows Λ)).map (boxWeight ε₁ ε₂)) ((rowPoles (legsRows Λ)).map (boxWeight ε₁ ε₂))

/-- The eigenvalue of `ψ₀` is the level. -/
theorem legsSeq_zero (hσ : sigma₃ ε₁ ε₂ ≠ 0) (ψ : K) (Λ : Fin 3 → YoungDiagram) : legsSeq ε₁ ε₂ ψ Λ 0 = ψ := by
  have h : ∀ M : Multiset Box, (M.map (boxWeight ε₁ ε₂)).sum = boxWeight ε₁ ε₂ M.sum := fun M => by
    induction M using Multiset.induction_on with
    | empty => simp [boxWeight]
    | cons b M ih => rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, ih, boxWeight_add]
  rw [legsSeq, divisorSeq_zero hσ, h, h, sum_rowPoles, sub_self, zero_div, add_zero]

variable [Algebra ℚ K] (hε : LinearIndependent ℚ ![ε₁, ε₂]) {ψ : K} {Λ : Fin 3 → YoungDiagram}

include hε in
/-- **The function of the legs does not depend on the decomposition into rows.** It can be computed from any description
`Z`, `P` of the zeros and poles of the function that belongs to `legs Λ`, for example from another decomposition of
`legs Λ` into rows (`BoxSet.IsUnionOfRows.hasDivisor`). -/
theorem legsSeq_eq {Z P : Multiset K} (h : (legs Λ).HasDivisor ε₁ ε₂ Z P) :
    legsSeq ε₁ ε₂ ψ Λ = divisorSeq ε₁ ε₂ ψ Z P :=
  ((isUnionOfRows_legs Λ).hasDivisor hε).divisorSeq_eq hε h ψ

include hε in
/-- **Different triples of Young diagrams have different functions.** -/
theorem legsSeq_injective (ψ : K) : Function.Injective (legsSeq ε₁ ε₂ ψ) := fun Λ Λ' h =>
  pole_legs_injective (((isUnionOfRows_legs Λ).hasDivisor hε).pole_eq (sigma₃_ne_zero_of_independent hε)
    ((isUnionOfRows_legs Λ').hasDivisor hε) h)

include hε in
/-- **The function of the legs as a product over bosons.** Let `N` be a box that does not belong to the legs. At the
level with `σ₃ψ = -h_N` the function of the legs is a product `ψ(u) = ∏ (u - x - εᵢ)/(u - x)` over a list of pairs
`(i, x)`, in which every kind `i` occurs `Nᵢ` times. This is the function of a Fock module (`W1Inf.exists_fock`). -/
theorem exists_hasZerosPoles_legsSeq {N : Box} (hN : N ∉ (legs Λ).boxes)
    (hψ : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ N = 0) : ∃ l : List (Fin 3 × K), kinds l = N ∧
      RationalModules.HasZerosPoles (sigma₃ ε₁ ε₂) (legsSeq ε₁ ε₂ ψ Λ)
        (l.map fun s => (s.2 + ![ε₁, ε₂, eps₃ ε₁ ε₂] s.1, s.2)) := by
  -- every step `x`, `x + eᵢ` gives a boson of the kind `i` with the position `h_x`
  obtain ⟨l, hl, h⟩ := exists_steps_legs hN
  refine ⟨l.map fun s => (s.1, boxWeight ε₁ ε₂ s.2), by rw [← hl, kinds_eq_sum, List.map_map]; rfl, ?_⟩
  convert hasZerosPoles_divisorSeq (sigma₃_ne_zero_of_independent hε) ψ _ using 1
  rw [legsSeq_eq hε (h.hasDivisor hε), eq_neg_of_add_eq_zero_left hψ, neg_neg]
  simp [Function.comp_def, boxWeight_add_single]

end Function

/-! ### The irreducible modules with three asymptotic Young diagrams -/

section Modules

variable {K : Type u} [Field K] [Algebra ℚ K] {ε₁ ε₂ : K} (hε : LinearIndependent ℚ ![ε₁, ε₂]) {ψ : K}
  {Λ : Fin 3 → YoungDiagram}

include hε in
/-- **The irreducible modules with three asymptotic Young diagrams.** For every level there is an irreducible module
of `W_{1+∞}` with a highest weight vector on which the `ψ_n` have the eigenvalues `legsSeq ε₁ ε₂ ψ Λ`. It is unique up
to isomorphism (`IsHighestWeight.exists_linearEquiv_iff_highestPsi`). -/
theorem exists_irreducible_legs (ψ : K) (Λ : Fin 3 → YoungDiagram) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module K M) (_ : VertexModule K (W1Inf K ε₁ ε₂ ψ) M) (ω : ℕ → K) (v : M),
      IsIrreducible K (W1Inf K ε₁ ε₂ ψ) M ∧ v ≠ 0 ∧ IsHighestWeight ε₁ ε₂ ψ M ω v ∧
        highestPsi ε₁ ε₂ ψ ω = legsSeq ε₁ ε₂ ψ Λ :=
  exists_irreducible_of_psi (legsSeq_zero (sigma₃_ne_zero_of_independent hε) ψ Λ)

include hε in
/-- **The basis of plane partitions with three asymptotic Young diagrams.** The irreducible module with the eigenvalues
`legsSeq ε₁ ε₂ ψ Λ` has a basis `x_T` labelled by the finite extensions `T` of the legs that contain no box `b` outside
of the legs with `σ₃ψ + h_b = 0`. The `x_T` are joint eigenvectors of the `ψ_n`. The `e_j` add a box, and the `f_j`
remove a box: `e_j x_T = ∑_b h_bʲ a(T,b) x_{T+b}`, `f_j x_T = ∑_b h_bʲ c(T,b) x_{T-b}` with numbers `a(T,b) ≠ 0`,
`c(T,b) ≠ 0`. `L₀` acts on `x_T` by `h + |T|`, where `L₀v = hv`. -/
theorem exists_basis_legs {M : Type*} [AddCommGroup M] [Module K M] [VertexModule K (W1Inf K ε₁ ε₂ ψ) M]
    (hM : IsIrreducible K (W1Inf K ε₁ ε₂ ψ) M) {ω : ℕ → K} {v : M} (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) (hv0 : v ≠ 0)
    (hω : highestPsi ε₁ ε₂ ψ ω = legsSeq ε₁ ε₂ ψ Λ) : ∃ (x : Module.Basis (SkewStates (legs Λ) ε₁ ε₂ ψ) K M)
      (a c : SkewStates (legs Λ) ε₁ ε₂ ψ → Box → K), (∀ hT, x ⟨∅, hT⟩ = v) ∧
      (∀ T n, yangianPsi ε₁ ε₂ ψ M n (x T) =
        Yangian.boxPsi ε₁ ε₂ (legsSeq ε₁ ε₂ ψ Λ) (T.1.weights ε₁ ε₂) n • x T) ∧
      (∀ T j, yangianE ε₁ ε₂ ψ M j (x T) = ∑ᶠ (b : Box) (h : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b ≠ 0)
        (hb : T.1.toBoxSet.IsAddable b), (boxWeight ε₁ ε₂ b ^ j * a T b) • x (T.insertBox hb h)) ∧
      (∀ T j, yangianF ε₁ ε₂ ψ M j (x T) = ∑ᶠ (b : Box) (hb : b ∈ T.1.added) (h : T.1.toBoxSet.IsRemovable b),
        (boxWeight ε₁ ε₂ b ^ j * c T b) • x (T.eraseBox hb h)) ∧
      (∀ T b, sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b ≠ 0 → T.1.toBoxSet.IsAddable b → a T b ≠ 0) ∧
      (∀ T, ∀ b ∈ T.1.added, T.1.toBoxSet.IsRemovable b → c T b ≠ 0) ∧
      ∀ h : K, modeL ε₁ ε₂ ψ M 0 v = h • v → ∀ T, modeL ε₁ ε₂ ψ M 0 (x T) = (h + T.1.size) • x T :=
  exists_basis_skewStates hε ((isUnionOfRows_legs Λ).hasDivisor hε) (fun b hb => (not_isRemovable_legs Λ b hb).elim)
    hM hv hv0 hω

include hε in
/-- **The character of the irreducible module with three asymptotic Young diagrams.** Let `L₀v = hv`. The dimension of
the eigenspace of `L₀` for `h + n` is the number of the finite extensions of the legs with `n` boxes that contain no box
`b` outside of the legs with `σ₃ψ + h_b = 0`. -/
theorem finrank_eigenspace_legs {M : Type*} [AddCommGroup M] [Module K M] [VertexModule K (W1Inf K ε₁ ε₂ ψ) M]
    (hM : IsIrreducible K (W1Inf K ε₁ ε₂ ψ) M) {ω : ℕ → K} {v : M} (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) (hv0 : v ≠ 0)
    (hω : highestPsi ε₁ ε₂ ψ ω = legsSeq ε₁ ε₂ ψ Λ) {h : K} (hh : modeL ε₁ ε₂ ψ M 0 v = h • v) (n : ℕ) :
    Module.finrank K ((modeL ε₁ ε₂ ψ M 0).eigenspace (h + n)) =
      Nat.card {T : SkewStates (legs Λ) ε₁ ε₂ ψ // T.1.size = n} :=
  finrank_eigenspace_skewStates hε ((isUnionOfRows_legs Λ).hasDivisor hε)
    (fun b hb => (not_isRemovable_legs Λ b hb).elim) hM hv hv0 hω hh n

/-- **The degenerate modules are modules of the corner algebras.** Let the box `N` lie outside of the legs. At the
level with `σ₃ψ = -h_N` the ideal of the box `N` acts by zero on the irreducible module with the eigenvalues
`legsSeq ε₁ ε₂ ψ Λ`. For `N = (N₁, N₂, N₃)` this ideal is the kernel of `W_{1+∞} → Y_{N₁N₂N₃}` (`ker_corner`). -/
theorem boxIdeal_le_annihilator_legs {N : Box} (hN : N ∉ (legs Λ).boxes)
    (hψ : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ N = 0) {M : Type*} [AddCommGroup M] [Module K M]
    [VertexModule K (W1Inf K ε₁ ε₂ ψ) M] (hM : IsIrreducible K (W1Inf K ε₁ ε₂ ψ) M) {ω : ℕ → K} {v : M}
    (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) (hv0 : v ≠ 0) (hω : highestPsi ε₁ ε₂ ψ ω = legsSeq ε₁ ε₂ ψ Λ) :
    boxIdeal hε ψ N ≤ annihilator K (W1Inf K ε₁ ε₂ ψ) M := by
  -- the module is a quotient of a submodule of a Fock module
  obtain ⟨l, rfl, hl⟩ := exists_hasZerosPoles_legsSeq hε hN hψ
  obtain ⟨P, h1, h2⟩ := exists_fock hε l hψ
  obtain rfl : P.weights = ω :=
    highestPsi_injective _ _ _ ((h1.unique (sigma₃_ne_zero_of_independent hε) hl).trans hω.symm)
  exact h2.trans (P.isHighestWeight.annihilator_le P.vector_ne_zero hv hv0 hM)

end Modules

end W1Infinity
