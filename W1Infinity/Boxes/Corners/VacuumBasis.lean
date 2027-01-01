module

public import W1Infinity.Boxes.Annihilators.LevelChange
public import W1Infinity.Boxes.Model.PlanePartitionModel
public import W1Infinity.Yangian.HighestWeight.SingularVectors
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import W1Infinity.Generic
import W1Infinity.Yangian.HighestWeight.IrreducibleModule

/-!
# The vacuum module has a basis of plane partitions

Let `K` be a field that contains `ℚ`, and let `ε₁, ε₂ ∈ K` be linearly independent over `ℚ`. The vacuum module is the
algebra `W_{1+∞}` of level `ψ` as a module over itself. Let `h_b = b₁ε₁ + b₂ε₂ + b₃ε₃` be the weight of the box `b`.

* `boxBasis`: for every level `ψ` the vacuum module has a basis labelled by the plane partitions `π`. Its elements
  `boxState hε ψ π` are joint eigenvectors of the operators `ψ_n` of the affine Yangian: the eigenvalue of `ψ(u)` is
  `(u + σ₃ψ)/u · ∏_{b ∈ π} φ(u - h_b)` (`yangianPsi_boxState`). The conformal weight is the number of boxes
  (`boxState_mem_wt`). The `e_j` add a box, with coefficients different from zero (`exists_yangianE_boxState`). The
  `f_j` remove a box, and the coefficient of `π - b` is zero if and only if `σ₃ψ + h_b = 0`
  (`exists_yangianF_boxState`). The products of the coefficients for adding and for removing the same box are the
  residues of the eigenvalue of `ψ(u)`, up to a factor (the crystal identity, `exists_crystal_boxState`).
* `map_boxState`: a linear map between the vacuum modules of two levels that preserves the vacuum and commutes with the
  `e_j` maps the state of `π` to the state of `π`.
* `eq_span_boxState`: a subspace that is stable under the `ψ_n` is spanned by the states that it contains.
* `card_planePartition`: MacMahon's formula for the number of plane partitions with `n` boxes.
* `isSimple_of_forall_boxWeight`: if `σ₃ψ + h_b ≠ 0` for all boxes `b`, then `W_{1+∞}` has no null vectors, so it is
  simple. For the quantum toroidal algebra see Feigin, Jimbo, Miwa and Mukhin, arXiv:1110.5310, Theorem 3.1.

## The proof

An irreducible module with a highest weight vector `v ≠ 0` has no singular vectors besides the multiples of `v`
(`IsHighestWeight.eq_zero_of_yangianF`). So `BoxModel.exists_isStates` applies to an irreducible module with the highest
weights of the vacuum if `σ₃ψ + h_b ≠ 0` for all `b`: this is the condition that the residues at the boxes that can be
added are not zero. The module has a system of states labelled by plane partitions (`VacuumBasis.exists_isStates`), and
its space of level `n` has the dimension `#{π : |π| = n}` (`VacuumBasis.finrank_raised`). This is used as follows.

1. In the field `ℚ(g, l)` let `ε₁ = g`, `ε₂ = -1 - g`, `σ₃ψ = -l`. Here the algebra is simple
   (`isSimple_of_algebraicIndependent`), so the vacuum module is irreducible, and `#{π : |π| = n}` is the dimension of
   its space of weight `n`. This is MacMahon's formula.
2. Let `σ₃ψ + h_b ≠ 0` for all `b`. The simple quotient of `W_{1+∞}`, that is the quotient by the null vectors, is an
   irreducible module. By MacMahon's formula the space of weight `n` and its image in the simple quotient have the same
   dimension. So there are no null vectors.
3. Choose a level `ψ₀` as in 2, for example with `σ₃ψ₀ = -ε₁/2`. Its vacuum module is irreducible and has a system of
   states. For every other level `ψ` the isomorphism `exists_levelIso` of the vacuum modules of the levels `ψ` and `ψ₀`
   commutes with the `e_j`. So the inverse images of the states form a system of states for the level `ψ`
   (`BoxModel.exists_isStates_of_e`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools VertexSuperAlgebra

namespace W1Inf

open GeneratingFunctions

open VertexModule (IsIrreducible)

attribute [local instance] VertexModule.adjoint

/-! ### Systems of states labelled by plane partitions -/

namespace VacuumBasis

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ : K} (hε : LinearIndependent ℚ ![ε₁, ε₂]) (ψ : K)

/-- The multiset of the weights of a plane partition is a configuration of the box model. -/
theorem weights_mem (π : PlanePartition) : π.weights ε₁ ε₂ ∈ (planePartitionModel hε ψ).mem := by
  rw [planePartitionModel_mem]
  exact Set.mem_range_self π

/-- The residue at a box `b` is zero if and only if `σ₃ψ + h_b = 0`. -/
theorem res_eq_zero_iff (π : PlanePartition) (b : Box) :
    (planePartitionModel hε ψ).res (π.weights ε₁ ε₂) (boxWeight ε₁ ε₂ b) = 0 ↔
      sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b = 0 := by
  rw [planePartitionModel_res, mul_eq_zero_iff_right (π.residue_ne_zero ε₁ ε₂ _),
    mul_eq_zero_iff_left (inv_ne_zero (sigma₃_ne_zero_of_independent hε)), add_comm]

section States

variable {hε ψ} {M : Type*} [AddCommGroup M] [Module K M] {E F Ψ : ℕ → Module.End K M} {x : Multiset K → M}
  {a b : Multiset K → K → K}

/-- The states of different plane partitions are linearly independent. -/
theorem linearIndependent (hx : (planePartitionModel hε ψ).IsStates E F Ψ x a b) :
    LinearIndependent K fun π : PlanePartition => x (π.weights ε₁ ε₂) :=
  have _ : CharZero K := algebraRat.charZero K
  (hx.linearIndependent (sigma₃_ne_zero_of_independent hε)).comp
    (fun π : PlanePartition => ⟨π.weights ε₁ ε₂, weights_mem hε ψ π⟩)
    fun _ _ h => PlanePartition.weights_injective hε (congrArg Subtype.val h)

/-- The states of the plane partitions with `n` boxes span the space of level `n`. -/
theorem raised_eq (hx : (planePartitionModel hε ψ).IsStates E F Ψ x a b) (n : ℕ) : Yangian.raised E (x 0) n =
    Submodule.span K ((fun π : PlanePartition => x (π.weights ε₁ ε₂)) '' {π | π.size = n}) := by
  have _ : CharZero K := algebraRat.charZero K
  have h : {Λ | Λ ∈ (planePartitionModel hε ψ).mem ∧ Multiset.card Λ = n} =
      PlanePartition.weights ε₁ ε₂ '' {π | π.size = n} := by
    simp_rw [planePartitionModel_mem, ← PlanePartition.card_weights ε₁ ε₂]
    exact (Set.image_preimage_eq_range_inter (t := {Λ | Multiset.card Λ = n})).symm
  rw [Yangian.BoxModel.raised_eq_span hx.e hx.a_ne_zero, h, Set.image_image]

/-- The dimension of the space of level `n` is the number of plane partitions with `n` boxes. -/
theorem finrank_raised (hx : (planePartitionModel hε ψ).IsStates E F Ψ x a b) (n : ℕ) :
    Module.finrank K (Yangian.raised E (x 0) n) = Nat.card {π : PlanePartition // π.size = n} := by
  let := Fintype.ofFinite {π : PlanePartition // π.size = n}
  rw [raised_eq hx, Set.image_eq_range, Nat.card_eq_fintype_card]
  exact finrank_span_eq_card ((linearIndependent hx).comp _ Subtype.val_injective)

end States

variable {ψ}

/-- Let `σ₃ψ + h_b ≠ 0` for the weights `h_b` of all boxes. An irreducible module with a highest weight vector `v ≠ 0`
that has the weights of the vacuum has a system of states labelled by plane partitions. -/
theorem exists_isStates (hψ : ∀ b : Box, sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b ≠ 0) {M : Type*} [AddCommGroup M]
    [Module K M] [VertexModule K (W1Inf K ε₁ ε₂ ψ) M] (hM : IsIrreducible K (W1Inf K ε₁ ε₂ ψ) M) {v : M}
    (hv : IsHighestWeight ε₁ ε₂ ψ M 0 v) (hv0 : v ≠ 0) :
    ∃ (x : Multiset K → M) (a b : Multiset K → K → K), x 0 = v ∧ (planePartitionModel hε ψ).IsStates
      (yangianE ε₁ ε₂ ψ M) (yangianF ε₁ ε₂ ψ M) (yangianPsi ε₁ ε₂ ψ M) x a b := by
  have _ : CharZero K := algebraRat.charZero K
  refine (planePartitionModel hε ψ).exists_isStates (yangian_relations ε₁ ε₂ ψ M)
    (sigma₃_ne_zero_of_independent hε) (fun Λ hΛ s hs => ?_) hv0 (fun n => ?_) hv.yangianF_apply
    fun n w hw hf => hv.eq_zero_of_yangianF hv0 hM n hw hf
  · rw [planePartitionModel_mem] at hΛ
    obtain ⟨π, rfl⟩ := hΛ
    obtain ⟨b, -, rfl⟩ := (planePartitionModel_add hε ψ _ _).mp hs
    exact fun h => hψ b ((res_eq_zero_iff hε ψ π b).mp h)
  · rw [hv.yangianPsi_apply, highestPsi_vac, Yangian.vacSeq]

include hε in
/-- Let `σ₃ψ + h_b ≠ 0` for the weights `h_b` of all boxes. In the simple quotient of `W_{1+∞}` the image of the space
of weight `n` has the dimension `#{π : |π| = n}`. -/
theorem finrank_simpleQuotient (hψ : ∀ b : Box, sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b ≠ 0) (n : ℕ) :
    Module.finrank K ((wt K ε₁ ε₂ ψ n).map (toSimpleQuotient K ε₁ ε₂ ψ).toLinearMap) =
      Nat.card {π : PlanePartition // π.size = n} := by
  let := VertexModule.comap (M := SimpleQuotient K ε₁ ε₂ ψ) (toSimpleQuotient K ε₁ ε₂ ψ)
  have hq : VertexModule.IsHom K (W1Inf K ε₁ ε₂ ψ) (toSimpleQuotient K ε₁ ε₂ ψ).toLinearMap := fun n a x =>
    VertexAlgHom.map_prod _ n a x
  obtain ⟨x, a, b, h0, hx⟩ := exists_isStates hε hψ isIrreducible_simpleQuotient
    ((isHighestWeight_vac ε₁ ε₂ ψ).map hq) fun h => vac_notMem_rad ((VertexIdeal.quot_eq_zero _).mp h)
  rw [← finrank_raised hx, h0, ← raised_vac, Yangian.map_raised fun j x => by
    simpa only [yangianAction_e] using FullyFaithful.map_yangianAction hq (Yangian.AffineYangian.e _ _ j) x]

/-! ### Two algebraically independent parameters -/

section Independent

variable {g l : K} (h : AlgebraicIndependent ℚ ![g, l])

include h

/-- If `g` and `l` are algebraically independent and `p(g, l) = 0`, then all values of the polynomial `p` are zero. -/
theorem eval_eq_zero {p : MvPolynomial (Fin 2) ℚ} (hp : MvPolynomial.aeval ![g, l] p = 0) (x : Fin 2 → ℚ) :
    MvPolynomial.eval x p = 0 := by
  rw [(h : Function.Injective (MvPolynomial.aeval (R := ℚ) ![g, l])) (hp.trans (map_zero _).symm), map_zero]

/-- The parameters `ε₁ = g` and `ε₂ = -1 - g` are linearly independent over `ℚ`. -/
theorem linearIndependent_pair : LinearIndependent ℚ ![g, -1 - g] := by
  refine LinearIndependent.pair_iff.mpr fun s t hst => ?_
  have h1 := eval_eq_zero h
    (p := MvPolynomial.C s * MvPolynomial.X 0 + MvPolynomial.C t * (-1 - MvPolynomial.X 0))
    (by simpa [Algebra.smul_def] using hst)
  have h2 := h1 ![0, 0]
  have h3 := h1 ![1, 0]
  simp at h2 h3
  subst h2
  simpa using h3

/-- For `ε₁ = g`, `ε₂ = -1 - g`, `ε₃ = 1` the number `l` is not the weight of a box. -/
theorem boxWeight_ne (b : Box) : -l + boxWeight g (-1 - g) b ≠ 0 := fun hb => by
  have h1 := eval_eq_zero h (p := -MvPolynomial.X 1 + (MvPolynomial.C (b 0 : ℚ) * MvPolynomial.X 0 +
    MvPolynomial.C (b 1 : ℚ) * (-1 - MvPolynomial.X 0) + MvPolynomial.C (b 2 : ℚ))) (by
      rw [← hb, boxWeight, eps₃]
      simp
      ring) ![0, b 2 - b 1 + 1]
  simp at h1
  exact neg_ne_zero.mpr one_ne_zero (by linear_combination h1 : (-1 : ℚ) = 0)

end Independent

/-- There is a field with two algebraically independent elements, the field `ℚ(g, l)` of rational functions. -/
theorem exists_algebraicIndependent :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (g l : K), AlgebraicIndependent ℚ ![g, l] := by
  have h := (MvPolynomial.algebraicIndependent_X (Fin 2) ℚ).map' (f := IsScalarTower.toAlgHom ℚ
    (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ))) (IsFractionRing.injective _ _)
  refine ⟨FractionRing (MvPolynomial (Fin 2) ℚ), inferInstance, inferInstance,
    algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 0),
    algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 1), ?_⟩
  convert h using 1
  ext i
  fin_cases i <;> rfl

end VacuumBasis

open VacuumBasis

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ : K} (hε : LinearIndependent ℚ ![ε₁, ε₂]) (ψ : K)

/-! ### Levels without null vectors -/

/-- **MacMahon's formula.** The number of plane partitions with `n` boxes is the number of monomials of weight `n` in
letters `u_s^{(r)}` of weight `s + r`, `s ≥ 1`, `r ≥ 0`. In terms of generating functions:
`∑_π q^{|π|} = ∏_{n ≥ 1} (1 - qⁿ)⁻ⁿ` (`macMahon_mul_prod`). -/
theorem card_planePartition (n : ℕ) : Nat.card {π : PlanePartition // π.size = n} = numMonomials n := by
  -- the parameters are `ε₁ = g`, `ε₂ = -1 - g`, `ε₃ = 1` and `ψ` with `σ₃ψ = -l`
  obtain ⟨K, _, _, g, l, h⟩ := exists_algebraicIndependent
  obtain ⟨hg, hg1⟩ := ne_zero_of_independent h
  have h₃ : eps₃ g (-1 - g) = 1 := by unfold eps₃; ring
  obtain ⟨ψ, hψ⟩ : ∃ ψ : K, g * (-1 - g) * ψ = -l :=
    ⟨_, mul_div_cancel₀ _ (mul_ne_zero hg fun h0 => hg1 (by linear_combination -h0))⟩
  have hs : IsSimple K g (-1 - g) ψ := by
    refine isSimple_of_algebraicIndependent (by rw [h₃]; exact one_ne_zero) ?_
    rwa [h₃, div_one, hψ, neg_neg]
  have hb : ∀ b : Box, sigma₃ g (-1 - g) * ψ + boxWeight g (-1 - g) b ≠ 0 := fun b => by
    rw [sigma₃, h₃, mul_one, hψ]
    exact boxWeight_ne h b
  -- both numbers are the dimension of the space of weight `n`
  obtain ⟨x, a, b, h0, hx⟩ := exists_isStates (linearIndependent_pair h) hb hs.isIrreducible
    (isHighestWeight_vac g (-1 - g) ψ) vac_ne_zero
  rw [← finrank_raised hx, h0, raised_vac, finrank_wt]

include hε in
/-- If `σ₃ψ + h_b ≠ 0` for the weights `h_b` of all boxes, then there are no null vectors. -/
theorem isSimple_of_forall_boxWeight (hψ : ∀ b : Box, sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b ≠ 0) :
    IsSimple K ε₁ ε₂ ψ := by
  -- the projection to the simple quotient is injective on the space of weight `n`
  have key : ∀ (n : ℕ), ∀ x ∈ wt K ε₁ ε₂ ψ n, x ∈ rad (vacCoeff K ε₁ ε₂ ψ) → x = 0 := fun n x hx hr => by
    have _ : FiniteDimensional K (wt K ε₁ ε₂ ψ n) := Module.Finite.of_basis (wtBasis K ε₁ ε₂ ψ n)
    let q := (toSimpleQuotient K ε₁ ε₂ ψ).toLinearMap
    have h1 : Function.Injective (q.submoduleMap (wt K ε₁ ε₂ ψ n)) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
        rw [finrank_wt, finrank_simpleQuotient hε hψ, card_planePartition])).mpr (q.submoduleMap_surjective _)
    have h2 : (⟨x, hx⟩ : wt K ε₁ ε₂ ψ n) = 0 := h1 (Subtype.ext ((VertexIdeal.quot_eq_zero _).mpr hr))
    exact congrArg Subtype.val h2
  refine isSimple_iff.mpr fun x hx => ?_
  obtain ⟨S, -, h2⟩ := wt_decomp x
  rw [h2]
  refine Finset.sum_eq_zero fun d _ => ?_
  by_cases hd : 0 ≤ d
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hd
    exact key n _ (wtProj_mem _ _) (wtProj_mem_rad hx _)
  · exact eq_zero_of_wt_neg (by omega) (wtProj_mem d x)

/-! ### The basis for every level -/

namespace VacuumBasis

include hε in
/-- There is a level `ψ` with `σ₃ψ + h_b ≠ 0` for all boxes `b`, for example the one with `σ₃ψ = -ε₁/2`. -/
theorem exists_level : ∃ ψ : K, ∀ b : Box, sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b ≠ 0 := by
  have _ : CharZero K := algebraRat.charZero K
  have hσ := sigma₃_ne_zero_of_independent hε
  refine ⟨-ε₁ / (2 * sigma₃ ε₁ ε₂), fun b hb => ?_⟩
  have h1 : sigma₃ ε₁ ε₂ * (-ε₁ / (2 * sigma₃ ε₁ ε₂)) * 2 = -ε₁ := by field_simp
  have h2 := (int_relation hε (m := 2 * b 0 - 2 * b 2 - 1) (n := 2 * b 1 - 2 * b 2) (by
    rw [boxWeight, eps₃] at hb
    push_cast
    linear_combination 2 * hb - h1)).1
  omega

include hε in
/-- **States for every level.** In the vacuum modules of all levels `ψ` there are vectors `x_ψ(Λ)` that form systems of
states labelled by plane partitions, with `x_ψ(0) = |0⟩`. Every linear map from the vacuum module of level `ψ` to the
one of level `ψ'` that preserves the vacuum and commutes with the `e_j` maps `x_ψ(Λ)` to `x_ψ'(Λ)`. -/
theorem exists_boxStates : ∃ x : (ψ : K) → Multiset K → W1Inf K ε₁ ε₂ ψ,
    (∀ ψ, x ψ 0 = vac (𝕜 := K) ∧ ∃ a b : Multiset K → K → K, (planePartitionModel hε ψ).IsStates
      (yangianE ε₁ ε₂ ψ (W1Inf K ε₁ ε₂ ψ)) (yangianF ε₁ ε₂ ψ (W1Inf K ε₁ ε₂ ψ))
        (yangianPsi ε₁ ε₂ ψ (W1Inf K ε₁ ε₂ ψ)) (x ψ) a b) ∧
    ∀ {ψ ψ' : K} {f : W1Inf K ε₁ ε₂ ψ →ₗ[K] W1Inf K ε₁ ε₂ ψ'}, f (vac (𝕜 := K)) = vac (𝕜 := K) →
      (∀ j y, f (yangianE ε₁ ε₂ ψ _ j y) = yangianE ε₁ ε₂ ψ' _ j (f y)) → ∀ Λ, f (x ψ Λ) = x ψ' Λ := by
  have _ : CharZero K := algebraRat.charZero K
  -- the states for a level `ψ₀` without null vectors
  obtain ⟨ψ₀, hψ₀⟩ := exists_level hε
  obtain ⟨x, a, _, h0, hx⟩ := exists_isStates hε hψ₀ (isSimple_of_forall_boxWeight hε ψ₀ hψ₀).isIrreducible
    (isHighestWeight_vac ε₁ ε₂ ψ₀) vac_ne_zero
  -- the isomorphisms of the vacuum modules of the levels `ψ` and `ψ₀`
  choose θ hθ _ hE _ using fun ψ => exists_levelIso ε₁ ε₂ ψ ψ₀
  have h1 : ∀ ψ, (θ ψ).symm (x 0) = vac (𝕜 := K) := fun ψ => by rw [h0, ← hθ ψ, LinearEquiv.symm_apply_apply]
  refine ⟨fun ψ Λ => (θ ψ).symm (x Λ), fun ψ => ⟨h1 ψ, a, ?_⟩, fun {ψ ψ' f} hf hfE Λ => ?_⟩
  · -- the configurations and the boxes that can be added do not depend on the level
    have hmem : (planePartitionModel hε ψ).mem = (planePartitionModel hε ψ₀).mem := rfl
    have hadd : (planePartitionModel hε ψ).add = (planePartitionModel hε ψ₀).add := rfl
    have hv := isHighestWeight_vac ε₁ ε₂ ψ
    refine (planePartitionModel hε ψ).exists_isStates_of_e (x := fun Λ => (θ ψ).symm (x Λ))
      (yangian_relations ε₁ ε₂ ψ (W1Inf K ε₁ ε₂ ψ)) (sigma₃_ne_zero_of_independent hε) (fun n => ?_)
      (fun j => ?_) (hmem ▸ fun Λ hΛ => (θ ψ).symm.map_ne_zero_iff.mpr (hx.ne_zero Λ hΛ))
      (hmem ▸ fun Λ hΛ j => (θ ψ).injective ?_) (hmem ▸ hadd ▸ hx.a_ne_zero)
    · rw [h1, hv.yangianPsi_apply, highestPsi_vac, Yangian.vacSeq]
    · rw [h1, hv.yangianF_apply]
    · rw [hE, LinearEquiv.apply_symm_apply, hx.e Λ hΛ, map_sum, hadd]
      exact Finset.sum_congr rfl fun s _ => by rw [map_smul, LinearEquiv.apply_symm_apply]
  · -- `θ_ψ' ∘ f = θ_ψ`, because both maps preserve the vacuum and commute with the `e_j`
    have h2 : (θ ψ').toLinearMap ∘ₗ f = (θ ψ).toLinearMap := eq_of_yangianE (E := yangianE ε₁ ε₂ ψ₀ _)
      ((congrArg (θ ψ') hf).trans ((hθ ψ').trans (hθ ψ).symm))
      (fun j y => (congrArg (θ ψ') (hfE j y)).trans (hE ψ' j _)) (hE ψ)
    exact (LinearEquiv.eq_symm_apply _).mpr ((LinearMap.congr_fun h2 _).trans ((θ ψ).apply_symm_apply _))

end VacuumBasis

/-- The state of the vacuum module of level `ψ` with the boxes of the plane partition `π`. The states of different
levels are chosen such that they correspond to each other under the change of the level (`map_boxState`). -/
def boxState (π : PlanePartition) : W1Inf K ε₁ ε₂ ψ := (exists_boxStates hε).choose ψ (π.weights ε₁ ε₂)

/-- The state without boxes is the vacuum. -/
theorem boxState_empty : boxState hε ψ ∅ = vac (𝕜 := K) := by
  rw [boxState, PlanePartition.weights_empty]
  exact ((exists_boxStates hε).choose_spec.1 ψ).1

variable {ψ} in
/-- **The states of different levels.** A linear map from the vacuum module of level `ψ` to the one of level `ψ'` that
preserves the vacuum and commutes with the `e_j` maps the state of `π` to the state of `π`. -/
theorem map_boxState {ψ' : K} {f : W1Inf K ε₁ ε₂ ψ →ₗ[K] W1Inf K ε₁ ε₂ ψ'} (h0 : f (vac (𝕜 := K)) = vac (𝕜 := K))
    (hE : ∀ j x, f (yangianE ε₁ ε₂ ψ _ j x) = yangianE ε₁ ε₂ ψ' _ j (f x)) (π : PlanePartition) :
    f (boxState hε ψ π) = boxState hε ψ' π := (exists_boxStates hε).choose_spec.2 h0 hE _

namespace VacuumBasis

/-- The vectors `boxState hε ψ π` belong to a system of states. -/
theorem isStates : ∃ a b : Multiset K → K → K, (planePartitionModel hε ψ).IsStates
    (yangianE ε₁ ε₂ ψ (W1Inf K ε₁ ε₂ ψ)) (yangianF ε₁ ε₂ ψ (W1Inf K ε₁ ε₂ ψ))
      (yangianPsi ε₁ ε₂ ψ (W1Inf K ε₁ ε₂ ψ)) ((exists_boxStates hε).choose ψ) a b :=
  ((exists_boxStates hε).choose_spec.1 ψ).2

/-- The states with `n` boxes span the space of conformal weight `n`. -/
theorem wt_eq_span (n : ℕ) : wt K ε₁ ε₂ ψ n = Submodule.span K (boxState hε ψ '' {π | π.size = n}) := by
  obtain ⟨a, b, h⟩ := isStates hε ψ
  have h1 := raised_eq h n
  rwa [((exists_boxStates hε).choose_spec.1 ψ).1, raised_vac] at h1

end VacuumBasis

/-- The conformal weight is the number of boxes. -/
theorem boxState_mem_wt (π : PlanePartition) : boxState hε ψ π ∈ wt K ε₁ ε₂ ψ π.size := by
  rw [wt_eq_span hε ψ]
  exact Submodule.subset_span ⟨π, rfl, rfl⟩

/-- `ψ(u)` acts on the state of `π` by `(u + σ₃ψ)/u · ∏_{b ∈ π} φ(u - h_b)`. -/
theorem yangianPsi_boxState (n : ℕ) (π : PlanePartition) : yangianPsi ε₁ ε₂ ψ (W1Inf K ε₁ ε₂ ψ) n (boxState hε ψ π) =
    Yangian.boxPsi ε₁ ε₂ (Yangian.vacSeq ψ) (π.weights ε₁ ε₂) n • boxState hε ψ π := by
  obtain ⟨a, b, h⟩ := isStates hε ψ
  exact h.psi _ (weights_mem hε ψ π) n

/-- **The crystal identity for the vacuum module.** The `e_j` add a box with numbers `a π b ≠ 0`, the `f_j` remove a box
with numbers `c π b`, and `a(π,b) c(π+b,b) = -r_π(h_b)` with `r_π(s) = (s + σ₃ψ)/σ₃ · π.residue s`. Here `σ₃ r_π(s)` is
the residue at `u = s` of the eigenvalue of `ψ(u)` on the state of `π`. -/
theorem exists_crystal_boxState : ∃ a c : PlanePartition → Box → K, (∀ π, ∀ b ∈ π.addable, a π b ≠ 0) ∧
    (∀ j π, yangianE ε₁ ε₂ ψ (W1Inf K ε₁ ε₂ ψ) j (boxState hε ψ π) =
      ∑ b ∈ π.addable, (boxWeight ε₁ ε₂ b ^ j * a π b) • boxState hε ψ (π.insertBox b)) ∧
    (∀ j π, yangianF ε₁ ε₂ ψ (W1Inf K ε₁ ε₂ ψ) j (boxState hε ψ π) =
      ∑ b ∈ π.removable, (boxWeight ε₁ ε₂ b ^ j * c π b) • boxState hε ψ (π.eraseBox b)) ∧
    ∀ π b, π.IsAddable b → a π b * c (π.insertBox b) b =
      -((sigma₃ ε₁ ε₂)⁻¹ * (boxWeight ε₁ ε₂ b + sigma₃ ε₁ ε₂ * ψ) * π.residue ε₁ ε₂ (boxWeight ε₁ ε₂ b)) := by
  classical
  obtain ⟨a, c, h⟩ := isStates hε ψ
  -- the weights of the boxes that can be added to or removed from `π`
  have hA : ∀ π : PlanePartition,
      (planePartitionModel hε ψ).add (π.weights ε₁ ε₂) = π.addable.image (boxWeight ε₁ ε₂) := fun π => by
    ext s
    simp only [planePartitionModel_add, Finset.mem_image, PlanePartition.mem_addable]
  have hR : ∀ π : PlanePartition,
      (planePartitionModel hε ψ).rem (π.weights ε₁ ε₂) = π.removable.image (boxWeight ε₁ ε₂) := fun π => by
    ext s
    simp only [planePartitionModel_rem, Finset.mem_image, PlanePartition.mem_removable]
  refine ⟨fun π b => a (π.weights ε₁ ε₂) (boxWeight ε₁ ε₂ b), fun π b => c (π.weights ε₁ ε₂) (boxWeight ε₁ ε₂ b),
    fun π b hb => h.a_ne_zero _ (weights_mem hε ψ π) _ (hA π ▸ Finset.mem_image_of_mem _ hb),
    fun j π => ?_, fun j π => ?_, fun π b hb => ?_⟩
  · rw [boxState, h.e _ (weights_mem hε ψ π), hA,
      Finset.sum_image ((PlanePartition.boxWeight_injOn hε).mono Set.subset_union_left)]
    exact Finset.sum_congr rfl fun b hb => by rw [boxState, (PlanePartition.mem_addable.mp hb).weights_insertBox]
  · rw [boxState, h.f _ (weights_mem hε ψ π), hR,
      Finset.sum_image ((PlanePartition.boxWeight_injOn hε).mono Set.subset_union_right)]
    refine Finset.sum_congr rfl fun b hb => ?_
    have e : (π.weights ε₁ ε₂).erase (boxWeight ε₁ ε₂ b) = (π.eraseBox b).weights ε₁ ε₂ := by
      rw [← (PlanePartition.mem_removable.mp hb).cons_weights_eraseBox, Multiset.erase_cons_head]
    rw [e, boxState]
  · -- the crystal identity is the field `mul_eq` of the system of states
    have hm := (planePartitionModel_add hε ψ _ _).mpr ⟨b, hb, rfl⟩
    beta_reduce
    rw [hb.weights_insertBox, h.mul_eq _ (weights_mem hε ψ π) _ hm, planePartitionModel_res]

/-- The `e_j` add a box: with numbers `a π b ≠ 0`. -/
theorem exists_yangianE_boxState : ∃ a : PlanePartition → Box → K, (∀ π, ∀ b ∈ π.addable, a π b ≠ 0) ∧
    ∀ j π, yangianE ε₁ ε₂ ψ (W1Inf K ε₁ ε₂ ψ) j (boxState hε ψ π) =
      ∑ b ∈ π.addable, (boxWeight ε₁ ε₂ b ^ j * a π b) • boxState hε ψ (π.insertBox b) :=
  let ⟨a, _, ha, hE, _⟩ := exists_crystal_boxState hε ψ
  ⟨a, ha, hE⟩

/-- The `f_j` remove a box: with numbers `c π b`, which vanish if and only if `σ₃ψ + h_b = 0`. -/
theorem exists_yangianF_boxState : ∃ c : PlanePartition → Box → K,
    (∀ π, ∀ b ∈ π.removable, c π b = 0 ↔ sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b = 0) ∧
    ∀ j π, yangianF ε₁ ε₂ ψ (W1Inf K ε₁ ε₂ ψ) j (boxState hε ψ π) =
      ∑ b ∈ π.removable, (boxWeight ε₁ ε₂ b ^ j * c π b) • boxState hε ψ (π.eraseBox b) := by
  obtain ⟨a, c, ha, -, hF, h⟩ := exists_crystal_boxState hε ψ
  refine ⟨c, fun π b hb => ?_, hF⟩
  have hb' := PlanePartition.mem_removable.mp hb
  have h1 := h _ b hb'.isAddable
  rw [hb'.insertBox_eraseBox, ← planePartitionModel_res hε ψ] at h1
  rw [← mul_eq_zero_iff_left (ha _ b (PlanePartition.mem_addable.mpr hb'.isAddable)), h1, neg_eq_zero,
    res_eq_zero_iff hε ψ]

/-- The states of different plane partitions are linearly independent. -/
theorem linearIndependent_boxState : LinearIndependent K (boxState hε ψ) := by
  obtain ⟨a, b, h⟩ := isStates hε ψ
  exact linearIndependent h

/-- The states span the vacuum module. -/
theorem span_boxState : ⊤ ≤ Submodule.span K (Set.range (boxState hε ψ)) := by
  rw [← iSup_raised_vac]
  exact iSup_le fun n => by
    rw [raised_vac, wt_eq_span hε ψ]
    exact Submodule.span_mono (Set.image_subset_range _ _)

/-- **The basis of plane partitions** of the vacuum module, for every level `ψ`. -/
def boxBasis : Module.Basis PlanePartition K (W1Inf K ε₁ ε₂ ψ) :=
  Module.Basis.mk (v := boxState hε ψ) (linearIndependent_boxState hε ψ) (span_boxState hε ψ)

/-- The elements of the basis are the states `boxState hε ψ π`. -/
theorem coe_boxBasis : ⇑(boxBasis hε ψ) = boxState hε ψ := Module.Basis.coe_mk _ _

/-- The elements of the basis are the states `boxState hε ψ π`. -/
theorem boxBasis_apply (π : PlanePartition) : boxBasis hε ψ π = boxState hε ψ π := Module.Basis.mk_apply _ _ π

section Stable

variable {hε ψ} {N : Submodule K (W1Inf K ε₁ ε₂ ψ)}
  (hN : ∀ n, ∀ x ∈ N, yangianPsi ε₁ ε₂ ψ (W1Inf K ε₁ ε₂ ψ) n x ∈ N)

include hN

/-- Let `N` be a subspace that is stable under the `ψ_n`. If a combination of different states lies in `N`, then so do
the states with nonzero coefficients, because different states have different sequences of eigenvalues. -/
theorem boxState_mem_of_sum_mem {ι : Type*} {s : Finset ι} {g : ι → PlanePartition} (hg : Set.InjOn g s) {c : ι → K}
    (h : ∑ i ∈ s, c i • boxState hε ψ (g i) ∈ N) {i : ι} (hi : i ∈ s) (hc : c i ≠ 0) : boxState hε ψ (g i) ∈ N :=
  have _ : CharZero K := algebraRat.charZero K
  (N.smul_mem_iff hc).mp (VertexAlgebraTools.smul_mem_of_sum_mem (fun i _ n => yangianPsi_boxState hε ψ n (g i))
    (fun _ hi _ hj e => hg hi hj (PlanePartition.weights_injective hε
      (Yangian.boxPsi_injective (sigma₃_ne_zero_of_independent hε) _ e))) hN subset_rfl h i hi)

/-- A subspace that is stable under the `ψ_n` is spanned by the states `boxState hε ψ π` that it contains. -/
theorem eq_span_boxState : N = Submodule.span K (boxState hε ψ '' {π | boxState hε ψ π ∈ N}) := by
  refine le_antisymm (fun x hx => ?_) (Submodule.span_le.mpr (Set.image_subset_iff.mpr fun π hπ => hπ))
  have h := (boxBasis hε ψ).linearCombination_repr x
  rw [Finsupp.linearCombination_apply, Finsupp.sum, coe_boxBasis] at h
  rw [← h] at hx ⊢
  exact sum_mem fun π hπ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨π, boxState_mem_of_sum_mem hN Function.injective_id.injOn hx hπ (Finsupp.mem_support_iff.mp hπ), rfl⟩)

end Stable

end W1Inf

end W1Infinity
