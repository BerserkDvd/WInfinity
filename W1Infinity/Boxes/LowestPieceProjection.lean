module

public import W1Infinity.Boxes.LowestPieceSteps

import Mathlib.RingTheory.Flat.Basic
import Mathlib.Tactic.LinearCombination
import W1Infinity.Boxes.AddBox
import W1Infinity.Boxes.HighestFunctionals
import W1Infinity.Boxes.IrreducibleCuts
import W1Infinity.Boxes.JointEigenbasis
import W1Infinity.Boxes.LegSizes
import W1Infinity.Boxes.StructureTheorem
import W1Infinity.Boxes.TensorAssoc
import W1Infinity.Boxes.TensorCharacter
import W1Infinity.Boxes.TensorProjection
import W1Infinity.Boxes.TightBoxes
import W1Infinity.Yangian.IrreducibleModule

/-!
# The lowest piece at two more cuts: the projection to the first factor

Let `K` be a field that contains `ℚ`, and let `ε₁`, `ε₂` be linearly independent over `ℚ`. Let the box `a` cut the legs
`Λ`, let `R` be the irreducible module for the outer legs and the box `a`, and let `P` be a module of plane partitions
for the inner legs and a box `N₂`. Let `N₀` be the first box on the line of `N₂` outside of the inner legs. The bound of
`W1Infinity.Boxes.LowestPiecePoles` counts the poles of the function of a highest weight vector `v` of `R ⊗ P`. It sees
level one only modulo singular vectors. With one missing box this file adds the pole of the function of the outer legs.

* `W1Inf.IsHighestWeight.natDegree_mul_le_finrank_of_map`: **level one with a projection.** Let `π` commute with the
  operators `e_j` and map the highest weight vector `v ≠ 0` to a highest weight vector `π v ≠ 0`. If the denominators
  `D` of the function of `v` and `D'` of the function of `π v` in lowest terms are coprime, then the vectors `e_j v`
  span a space of dimension at least `deg D + deg D'`.
* `exists_eq_smul_tmul_of_size_one`: **the candidate.** With one missing box and `a + N₀` tight for `Λ`, a highest
  weight vector `v ≠ 0` of `R ⊗ P` with `L₀v = h_Λ v` that is not a lowest vector is a multiple of `x₀ ⊗ y_{S₁}`, where
  `x₀` is the lowest vector of `R` and `y_{S₁}` the element of a basis of `P` for the plane partition `S₁ = {N₀}`.
* `lt_finrank_of_size_one_of_outerPoles`, `IsBounded.isPlanePartitionModule_of_outerPoles`: **the bound and the
  criterion.** The vector `y_{S₁}` is a highest weight vector, and the submodule `N` that it generates has a functional
  `φ₀` with `φ₀(y_{S₁}) = 1` that vanishes on all vectors `e_j z`. So `1 ⊗ φ₀ : R ⊗ N → R` commutes with the `e_j`
  (`applyRight_yangianE`) and maps `x₀ ⊗ y_{S₁}` to `x₀`. Hence the poles of the function of the outer legs count as
  well, if they differ from those of `v` (`outerPoles`).
* `IsBounded.isPlanePartitionModule_312_11_0_211`, `IsBounded.isPlanePartitionModule_312_1_1_22`: **the two cuts.** At
  the cuts `(0,0,1)` of the legs `(1,1)`, `∅`, `(2,1,1)ᵗ` and `(1)`, `(1)`, `(2,2)ᵗ` with `N = (3,1,2)` there are four
  plane partitions with one box, the candidate has four poles and the outer legs one more. So a bounded module `U` with
  an injective homomorphism `g : U → R ⊗ P` and a vector `Ω ≠ 0` with `L₀Ω = h_Λ Ω` is the module of plane partitions
  for `Λ` and `N`. These are the last steps of the induction for the legs and boxes `(3,1,3) 22/k/211`, `k = 1, …, 4`,
  and `(3,1,3) 211/11/22`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA W1Inf BoxSet Polynomial
open Yangian (boxPsi)
open VertexModule (IsSubmodule IsHom)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] tensorModule

/-! ### Level one with a projection -/

section Projection

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ κ ψ : K} {V M : Type*} [AddCommGroup V] [Module K V]
  [VertexModule K (W1Inf K ε₁ ε₂ κ) V] [AddCommGroup M] [Module K M] [VertexModule K (W1Inf K ε₁ ε₂ ψ) M]
  {ω ω' : ℕ → K} {v : V}

/-- **Level one with a projection.** Let `v ≠ 0` be a highest weight vector, and let `π` be a linear map to another
module that commutes with the operators `e_j` and maps `v` to a highest weight vector `π v ≠ 0`. Let `D` and `D'`
generate the radicals of the Hankel forms of the two functions, that is, let them be the denominators of the functions
in lowest terms, and let `D` and `D'` be coprime. If the span of the vectors `e_j v` is finite dimensional, then its
dimension is at least `deg D + deg D'`.

If `∑ⱼ qⱼ e_j v = 0`, then `∑ⱼ qⱼ p_{i+j} = 0` for all `i`, by `f_i e_j v = -p_{i+j} v`, so `D` divides `q`. Applying
`π` gives `∑ⱼ qⱼ e_j (π v) = 0`, so `D'` divides `q` as well. Hence the span is a quotient of `K[X]` by an ideal that is
contained in the ideal of `D D'`. -/
theorem W1Inf.IsHighestWeight.natDegree_mul_le_finrank_of_map (hv : IsHighestWeight ε₁ ε₂ κ V ω v) (hv0 : v ≠ 0)
    {π : V →ₗ[K] M} (hπ : ∀ j z, π (yangianE ε₁ ε₂ κ V j z) = yangianE ε₁ ε₂ ψ M j (π z))
    (hx : IsHighestWeight ε₁ ε₂ ψ M ω' (π v)) (hx0 : π v ≠ 0)
    (hfin : FiniteDimensional K (Submodule.span K (Set.range fun j => yangianE ε₁ ε₂ κ V j v)))
    {D D' : K[X]} (hD : Yangian.hankelIdeal (highestPsi ε₁ ε₂ κ ω) = Ideal.span {D})
    (hD' : Yangian.hankelIdeal (highestPsi ε₁ ε₂ ψ ω') = Ideal.span {D'}) (hco : IsCoprime D D') :
    (D * D').natDegree ≤ Module.finrank K (Submodule.span K (Set.range fun j => yangianE ε₁ ε₂ κ V j v)) := by
  set x : ℕ → V := fun j => yangianE ε₁ ε₂ κ V j v with hxdef
  set T := Yangian.Hankel.toSpan K x
  -- the kernel of `q ↦ ∑ qⱼ e_j v` lies in both Hankel ideals
  have h1 : ∀ i j, yangianF ε₁ ε₂ κ V i (x j) = highestPsi ε₁ ε₂ κ ω (i + j) • -v := fun i j => by
    rw [hxdef, hv.yangianF_yangianE, smul_neg]
  have h2 : ∀ i j, (yangianF ε₁ ε₂ ψ M i ∘ₗ π) (x j) = highestPsi ε₁ ε₂ ψ ω' (i + j) • -π v := fun i j => by
    rw [LinearMap.comp_apply, hxdef, hπ, hx.yangianF_yangianE, smul_neg]
  have hker : LinearMap.ker T ≤ (Ideal.span {D * D'}).restrictScalars K := fun q hq => by
    rw [LinearMap.mem_ker] at hq
    have e1 : q ∈ Yangian.hankelIdeal (highestPsi ε₁ ε₂ κ ω) := Yangian.mem_hankelIdeal_iff_moment.mpr fun n => by
      have := Yangian.Hankel.apply_toSpan h1 n q
      rw [hq, Submodule.coe_zero, map_zero] at this
      exact (smul_eq_zero.mp this.symm).resolve_right (neg_ne_zero.mpr hv0)
    have e2 : q ∈ Yangian.hankelIdeal (highestPsi ε₁ ε₂ ψ ω') := Yangian.mem_hankelIdeal_iff_moment.mpr fun n => by
      have := Yangian.Hankel.apply_toSpan h2 n q
      rw [hq, Submodule.coe_zero, map_zero] at this
      exact (smul_eq_zero.mp this.symm).resolve_right (neg_ne_zero.mpr hx0)
    rw [hD] at e1
    rw [hD'] at e2
    rw [Submodule.restrictScalars_mem, ← Ideal.span_singleton_mul_span_singleton,
      Ideal.mul_eq_inf_of_isCoprime ((Ideal.isCoprime_span_singleton_iff D D').mpr hco)]
    exact ⟨e1, e2⟩
  -- so the span is at least as large as `K[X] ⧸ (D D')`
  have e := (LinearMap.quotKerEquivOfSurjective T (Yangian.Hankel.toSpan_surjective x))
  have : FiniteDimensional K (K[X] ⧸ LinearMap.ker T) := Module.Finite.equiv e.symm
  have h3 := LinearMap.finrank_le_finrank_of_surjective (Submodule.factor_surjective hker)
  rw [← e.finrank_eq]
  calc (D * D').natDegree = Module.finrank K (K[X] ⧸ Ideal.span {D * D'}) :=
        (finrank_quotient_span_eq_natDegree).symm
    _ = Module.finrank K (K[X] ⧸ ((Ideal.span {D * D'}).restrictScalars K)) := rfl
    _ ≤ _ := h3

end Projection

/-- The poles in lowest terms of the function of the outer legs at the level that belongs to the box `a`, as the boxes
with a coordinate zero on their lines. -/
def outerPoles (Λ : Fin 3 → YoungDiagram) (a : Box) : Multiset Box :=
  reducedPoles (a ::ₘ rowZeros (legsRows (outerLegs Λ a))) (rowPoles (legsRows (outerLegs Λ a)))

/-! ### The candidate with one missing box -/

section Candidate

universe u

variable {K : Type u} [Field K] [Algebra ℚ K] {ε₁ ε₂ : K} (hε : LinearIndependent ℚ ![ε₁, ε₂]) {ψ χ : K}
  {Λ : Fin 3 → YoungDiagram} {a N₂ : Box} {R P : Type*} [AddCommGroup R] [Module K R]
  [VertexModule K (W1Inf K ε₁ ε₂ ψ) R] [AddCommGroup P] [Module K P] [VertexModule K (W1Inf K ε₁ ε₂ χ) P]

include hε in
/-- **The candidate with one missing box.** Let `R` be the irreducible module for the outer legs of the cut at `a` and
the box `a`, with a lowest vector `x₀`, and let `P` be a module of plane partitions for the inner legs and `N₂`, with a
basis `y_T` of joint eigenvectors of the `ψ_n` and of eigenvectors of `L₀`, where `y_∅ = y₀` is a lowest vector. Let
there be one missing box, and let `a + N₀` be tight, where `N₀` is the first box on the line of `N₂` outside of the
inner legs. Then every highest weight vector `v ≠ 0` of `R ⊗ P` with `L₀v = h_Λ v` that is not a lowest vector is a
multiple `β (x₀ ⊗ y_{S₁})` with `β ≠ 0`, where `S₁ = {N₀}`.

`L₀` acts on `x_S ⊗ y_T` by `h_Λ - 1 + |S| + |T|`, so `v = r ⊗ y₀ + x₀ ⊗ w` with vectors `r` and `w` of degree one. The
quotient `q : P → P₀` for `N₀` annihilates `v`, since otherwise `v` would be a lowest vector
(`isLowestVector_of_modeL_zero_tensor`). So `r = 0` and `q w = 0`. The joint eigenvectors in the kernel of `q` belong to
plane partitions that contain `N₀`, so `w` is a multiple of `y_{S₁}`. -/
theorem exists_eq_smul_tmul_of_size_one (hR : IsTightModule ε₁ ε₂ ψ (outerLegs Λ a) a R)
    (hP : IsPlanePartitionModule ε₁ ε₂ χ (innerLegs Λ a) N₂ P)
    (hNt : IsTight Λ (a + (legs (innerLegs Λ a)).firstOutside N₂)) (hm : (missingBoxes Λ a).size = 1)
    {x₀ : R} (hx₀ : IsLowestVector ε₁ ε₂ ψ (outerLegs Λ a) x₀)
    (y : Module.Basis (AvoidStates (legs (innerLegs Λ a)) N₂) K P) {y₀ : P}
    (hy₀ : IsLowestVector ε₁ ε₂ χ (innerLegs Λ a) y₀) (hy0 : ∀ h, y ⟨∅, h⟩ = y₀)
    (hyψ : ∀ T n, yangianPsi ε₁ ε₂ χ P n (y T) =
      boxPsi ε₁ ε₂ (legsSeq ε₁ ε₂ χ (innerLegs Λ a)) (T.1.weights ε₁ ε₂) n • y T)
    (hyL : ∀ T, modeL ε₁ ε₂ χ P 0 (y T) = (legsWeight ε₁ ε₂ χ (innerLegs Λ a) + T.1.size) • y T)
    {v : R ⊗[K] P} (hv0 : v ≠ 0) {ω : ℕ → K} (hv : IsHighestWeight ε₁ ε₂ (ψ + χ) (R ⊗[K] P) ω v)
    (hvL : modeL ε₁ ε₂ (ψ + χ) (R ⊗[K] P) 0 v = legsWeight ε₁ ε₂ (ψ + χ) Λ • v)
    (hnot : ¬IsLowestVector ε₁ ε₂ (ψ + χ) Λ v) :
    ∃ (S₀ : AvoidStates (legs (innerLegs Λ a)) N₂) (β : K), β ≠ 0 ∧
      S₀.1.added = {(legs (innerLegs Λ a)).firstOutside N₂} ∧ v = β • (x₀ ⊗ₜ y S₀) := by
  classical
  have _ : CharZero K := algebraRat.charZero K
  have hσ := sigma₃_ne_zero_of_independent hε
  have hRp := hR.isPlanePartitionModule hε
  -- the quotient `q : P → P₀` for the first box `N₀` on the line of `N₂`
  obtain ⟨hw, hle⟩ := boxWeight_firstOutside ε₁ ε₂ (legs (innerLegs Λ a)) hP.notMem
  have hχ₀ : sigma₃ ε₁ ε₂ * χ + boxWeight ε₁ ε₂ ((legs (innerLegs Λ a)).firstOutside N₂) = 0 := by
    rw [hw]
    exact hP.level
  obtain ⟨P₀, _, _, _, hP₀⟩ := exists_isPlanePartitionModule hε hχ₀ ((legs _).firstOutside_notMem N₂)
  obtain ⟨q, hq, -, hql, hker⟩ := hP.exists_surjective_of_le hε hP₀ hle
  have hlq : IsHom K (W1Inf K ε₁ ε₂ (ψ + χ)) (LinearMap.lTensor R q) :=
    isHom_tensorModule_map VertexModule.IsHom.id hq
  -- `(1 ⊗ q)v = 0`, since otherwise `v` is a lowest vector
  have h0 : LinearMap.lTensor R q v = 0 := by
    by_contra h0
    refine hnot ⟨hv0, ω, hv, ?_⟩
    have hd : modeL ε₁ ε₂ (ψ + χ) (R ⊗[K] P₀) 0 (LinearMap.lTensor R q v) =
        (legsWeight ε₁ ε₂ (ψ + χ) Λ + ((0 : ℕ) : K)) • LinearMap.lTensor R q v := by
      rw [Nat.cast_zero, add_zero, ← hlq.map_modeL_zero, hvL, map_smul]
    obtain ⟨-, -, ω', hω', hψ'⟩ := isLowestVector_of_modeL_zero_tensor hε hNt hR
      (hP₀.isTightModule hε (isTight_firstOutside _ N₂)) h0 (hv.map hlq) hd
    rw [(hv.map hlq).weights_unique hω' h0]
    exact hψ'
  -- a basis of `R`, and `L₀` on the tensor products of the elements of the two bases
  obtain ⟨xb, hxb0, -, hxbL⟩ := hRp.exists_basis_modeL hε hx₀
  set c₀ := legsWeight ε₁ ε₂ ψ (outerLegs Λ a) + legsWeight ε₁ ε₂ χ (innerLegs Λ a) -
    half K * sigma₃ ε₁ ε₂ * ψ * legsCharge ε₁ ε₂ (innerLegs Λ a) +
      half K * sigma₃ ε₁ ε₂ * χ * legsCharge ε₁ ε₂ (outerLegs Λ a) with hc₀
  have hbt : ∀ S T, modeL ε₁ ε₂ (ψ + χ) (R ⊗[K] P) 0 (xb S ⊗ₜ y T) =
      (c₀ + ((S.1.size + T.1.size : ℕ) : K)) • (xb S ⊗ₜ y T) := fun S T => by
    rw [modeL_zero_tmul_eq (hRp.modeJ_zero hε) (hP.modeJ_zero hε) (hxbL S) (hyL T), Nat.cast_add]
  have hc : legsWeight ε₁ ε₂ (ψ + χ) Λ = c₀ + ((1 : ℕ) : K) := by
    have hh : half K = 1 / 2 := by simp [half]
    rw [legsWeight_cut hε Λ hR.level χ, hm, hc₀, hh, Nat.cast_one]
    ring
  -- `v` is a combination of the vectors `x_S ⊗ y_T` with `|S| + |T| = 1`
  have h1 : v ∈ Submodule.span K ((xb.tensorProduct y) '' {p | p.1.1.size + p.2.1.size = 1}) := by
    have h2 : v ∈ (modeL ε₁ ε₂ (ψ + χ) (R ⊗[K] P) 0).eigenspace (c₀ + ((1 : ℕ) : K)) :=
      Module.End.mem_eigenspace_iff.mpr (by rw [hvL, hc])
    rw [JointEigenbasis.eigenspace_eq_span (y := xb.tensorProduct y)
      (μ := fun p => c₀ + ((p.1.1.size + p.2.1.size : ℕ) : K))
      (fun p => by rw [Module.Basis.tensorProduct_apply']; exact hbt p.1 p.2)] at h2
    refine Submodule.span_mono ?_ h2
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, Nat.cast_injective (add_left_cancel hp), rfl⟩
  -- so `v = r ⊗ y₀ + x₀ ⊗ w` with `|S| = 1` in `r` and `|T| = 1` in `w`
  obtain ⟨r, hr, w, hw', rfl⟩ : ∃ r ∈ Submodule.span K (xb '' {S | S.1.size = 1}),
      ∃ w ∈ Submodule.span K (y '' {T | T.1.size = 1}), v = r ⊗ₜ y₀ + x₀ ⊗ₜ w := by
    let F : (R × P) →ₗ[K] R ⊗[K] P :=
      (TensorProduct.mk K R P).flip y₀ ∘ₗ LinearMap.fst K R P + TensorProduct.mk K R P x₀ ∘ₗ LinearMap.snd K R P
    have h2 : v ∈ ((Submodule.span K (xb '' {S | S.1.size = 1})).prod
        (Submodule.span K (y '' {T | T.1.size = 1}))).map F := by
      refine (Submodule.span_le.mpr ?_) h1
      rintro _ ⟨⟨S, T⟩, hST, rfl⟩
      change S.1.size + T.1.size = 1 at hST
      rw [Module.Basis.tensorProduct_apply]
      rcases Nat.lt_or_ge T.1.size 1 with hT | hT
      · have hS1 : S.1.size = 1 := by omega
        obtain ⟨T, hT'⟩ := T
        obtain rfl : T = ∅ := SkewPartition.ext (Finset.card_eq_zero.mp (by
          change T.size = 0
          change T.size < 1 at hT
          omega))
        refine ⟨(xb S, 0), ⟨Submodule.subset_span ⟨S, hS1, rfl⟩, zero_mem _⟩, ?_⟩
        simp [F, hy0]
      · have hT1 : T.1.size = 1 := by omega
        obtain ⟨S, hS'⟩ := S
        obtain rfl : S = ∅ := SkewPartition.ext (Finset.card_eq_zero.mp (by
          change S.size = 0
          change S.size + T.1.size = 1 at hST
          omega))
        refine ⟨(0, y T), ⟨zero_mem _, Submodule.subset_span ⟨T, hT1, rfl⟩⟩, ?_⟩
        simp [F, hxb0]
    obtain ⟨⟨r, w⟩, ⟨hr, hw⟩, e⟩ := h2
    exact ⟨r, hr, w, hw, e.symm.trans (by simp [F])⟩
  -- the coordinate of `x₀` in `(1 ⊗ q)v = 0` gives `q w = 0`, and then `r = 0`
  set S₀ : AvoidStates (legs (outerLegs Λ a)) a := ⟨∅, fun _ h => absurd h (Finset.notMem_empty _)⟩
  have hrS : xb.repr r S₀ = 0 := by
    by_contra h
    have h2 : S₀.1.size = 1 := (xb.mem_span_image).mp hr (Finsupp.mem_support_iff.mpr h)
    change (∅ : Finset Box).card = 1 at h2
    simp at h2
  have hx₀S : xb.repr x₀ S₀ = 1 := by rw [← hxb0 S₀.2, Module.Basis.repr_self, Finsupp.single_eq_same]
  have hq0 : LinearMap.lTensor R q (r ⊗ₜ y₀ + x₀ ⊗ₜ w) = r ⊗ₜ q y₀ + x₀ ⊗ₜ q w := by
    simp only [map_add, LinearMap.lTensor_tmul]
  rw [hq0] at h0
  have hqw : q w = 0 := by
    have h2 := congrArg ((TensorProduct.lid K P₀).toLinearMap ∘ₗ TensorProduct.map (xb.coord S₀) LinearMap.id) h0
    simpa [Module.Basis.coord_apply, hrS, hx₀S] using h2
  have hqy₀ : q y₀ ≠ 0 := (hql y₀ hy₀).1
  have hr0 : r = 0 := by
    rw [hqw, TensorProduct.tmul_zero, add_zero] at h0
    by_contra hr0
    exact RationalModules.tmul_ne_zero hr0 hqy₀ h0
  rw [hr0, TensorProduct.zero_tmul, zero_add]
  rw [hr0, TensorProduct.zero_tmul, zero_add] at hv0
  have hw0 : w ≠ 0 := fun h => hv0 (by rw [h, TensorProduct.tmul_zero])
  -- the coordinates of `w` belong to plane partitions that contain `N₀`
  have hξ : Function.Injective fun T : AvoidStates (legs (innerLegs Λ a)) N₂ =>
      boxPsi ε₁ ε₂ (legsSeq ε₁ ε₂ χ (innerLegs Λ a)) (T.1.weights ε₁ ε₂) :=
    Function.Injective.comp (boxPsi_weights_injective hε (innerLegs Λ a) _) Subtype.val_injective
  have hstab : ∀ n, ∀ z ∈ LinearMap.ker q, yangianPsi ε₁ ε₂ χ P n z ∈ LinearMap.ker q := fun n z hz => by
    rw [LinearMap.mem_ker, hq.map_yangianPsi, LinearMap.mem_ker.mp hz, map_zero]
  have hsupp : ∀ T, y.repr w T ≠ 0 → T.1.added = {(legs (innerLegs Λ a)).firstOutside N₂} := fun T hT => by
    have h2 := JointEigenbasis.mem_of_repr_ne_zero hyψ hξ hstab (LinearMap.mem_ker.mpr hqw) hT
    obtain ⟨T', hT'N, hT'e⟩ := hker (y T) (y.ne_zero T) h2 _ (hyψ T)
    obtain rfl : T = T' := hξ hT'e
    have hsize : T.1.size = 1 := (y.mem_span_image).mp hw' (Finsupp.mem_support_iff.mpr hT)
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hsize
    rw [hb, Finset.mem_singleton] at hT'N
    rw [hb, hT'N]
  obtain ⟨S₁, hS₁⟩ : ∃ S₁, y.repr w S₁ ≠ 0 := by
    by_contra h
    push Not at h
    exact hw0 (y.repr.injective (by ext T; simp [h T]))
  have hw_eq : w = y.repr w S₁ • y S₁ := by
    refine y.repr.injective ?_
    rw [map_smul, y.repr_self]
    ext T
    by_cases hT : T = S₁
    · subst hT
      simp
    · have h2 : y.repr w T = 0 := by
        by_contra h
        exact hT (Subtype.ext (SkewPartition.ext ((hsupp T h).trans (hsupp S₁ hS₁).symm)))
      simp [h2, Ne.symm hT]
  refine ⟨S₁, y.repr w S₁, hS₁, hsupp S₁ hS₁, ?_⟩
  calc x₀ ⊗ₜ w = x₀ ⊗ₜ (y.repr w S₁ • y S₁) := congrArg _ hw_eq
    _ = _ := TensorProduct.tmul_smul _ _ _



include hε in
/-- **The bound on the lowest piece with one missing box, with the first factor.** Let `R` and `P` be as in
`lt_finrank_of_cutPolesCondition`, let there be one missing box, let `N₀` be the first box on the line of `N₂` outside
of the inner legs, and let `a + N₀` be tight. Let `k` bound the number of the plane partitions with the legs `Λ` without
`a + N₂` that have one box outside of the legs. Suppose that the poles in lowest terms of the function of the candidate
`W = {a + N₀}` and those of the function of the outer legs are different, and that together they are more than `k`. Then
every highest weight vector `v ≠ 0` of `R ⊗ P` with `L₀v = h_Λ v` that is not a lowest vector generates a submodule
whose eigenspace of `L₀` for `h_Λ + 1` has a dimension larger than the number of these plane partitions.

The vector `v` is a multiple of `x₀ ⊗ s` with `s = y_{S₁}` (`exists_eq_smul_tmul_of_size_one`). The vector `s` is a
highest weight vector, since the amplitude for the removal of `N₀` is zero at the level of `P`
(`exists_isHighestWeight_of_yangianF`). Let `N` be the submodule of `P` generated by `s`, and `φ₀` a functional on `N`
with `φ₀(s) = 1` that vanishes on all vectors `e_j z` (`IsHighestWeight.exists_functional_eq_one`). The projection `1 ⊗
φ₀ : R ⊗ N → R` commutes with the `e_j` (`applyRight_yangianE`) and maps `x₀ ⊗ s` to `x₀`. So the span of the vectors
`e_j v` has at least as many dimensions as there are poles of the two functions together
(`W1Inf.IsHighestWeight.natDegree_mul_le_finrank_of_map`). -/
theorem lt_finrank_of_size_one_of_outerPoles (hR : IsTightModule ε₁ ε₂ ψ (outerLegs Λ a) a R)
    (hP : IsPlanePartitionModule ε₁ ε₂ χ (innerLegs Λ a) N₂ P)
    (hNt : IsTight Λ (a + (legs (innerLegs Λ a)).firstOutside N₂)) (hm : (missingBoxes Λ a).size = 1)
    {N₀ : Box} (hN₀ : (legs (innerLegs Λ a)).firstOutside N₂ = N₀) {k : ℕ}
    (hk : Nat.card {U : AvoidStates (legs Λ) (a + N₂) // U.1.size = 1} ≤ k)
    (hdisj : ∀ z ∈ reducedPoles (cutZeros Λ a N₂ {a + N₀}) (cutPoles Λ a {a + N₀}), z ∉ outerPoles Λ a)
    (hp : k < cutPoleCount Λ a N₂ {a + N₀} + Multiset.card (outerPoles Λ a))
    (v : R ⊗[K] P) (hv0 : v ≠ 0) (hv : ∃ ω, IsHighestWeight ε₁ ε₂ (ψ + χ) (R ⊗[K] P) ω v)
    (hvL : modeL ε₁ ε₂ (ψ + χ) (R ⊗[K] P) 0 v = legsWeight ε₁ ε₂ (ψ + χ) Λ • v)
    (hnot : ¬IsLowestVector ε₁ ε₂ (ψ + χ) Λ v) :
    Nat.card {T : AvoidStates (legs Λ) (a + N₂) // T.1.size = 1} <
      Module.finrank K ↥(VertexModule.generated K (W1Inf K ε₁ ε₂ (ψ + χ)) v ⊓
        (modeL ε₁ ε₂ (ψ + χ) (R ⊗[K] P) 0).eigenspace (legsWeight ε₁ ε₂ (ψ + χ) Λ + 1)) := by
  classical
  have _ : CharZero K := algebraRat.charZero K
  have hσ := sigma₃_ne_zero_of_independent hε
  obtain ⟨ω, hω⟩ := hv
  -- the function of `v` and its denominator `D`
  obtain h | ⟨T, S, hS, hTS, hf⟩ := isLowestVector_or_exists_lower hε hR hP hNt hv0 hω hvL
  · exact absurd h hnot
  rw [hN₀] at hS
  rw [hm] at hTS
  have hS1 : 1 ≤ S.1.size := Finset.card_pos.mpr ⟨_, hS⟩
  have hT0 : T.1.added = ∅ := Finset.card_eq_zero.mp (by unfold SkewPartition.size at hTS hS1; omega)
  have hS' : S.1.added = {N₀} := by
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (show S.1.added.card = 1 by unfold SkewPartition.size at hTS hS1; omega)
    rw [hx, Finset.mem_singleton] at hS
    rw [hx]
    exact (congrArg (fun t => ({t} : Finset Box)) hS).symm
  have hW : T.1.weights ε₁ ε₂ + (S.1.weights ε₁ ε₂).map (· + boxWeight ε₁ ε₂ a) =
      ({a + N₀} : Multiset Box).map (boxWeight ε₁ ε₂) := by
    simp [SkewPartition.weights, hT0, hS', boxWeight_add, add_comm]
  rw [hW] at hf
  have hd := hasDivisor_cut hε hR.level hP.level Λ {a + N₀}
  rw [← hf] at hd
  obtain ⟨hd', hdisjv⟩ := hd.reduce hε
  have hDv := Yangian.hankelIdeal_eq_span_of_isCoprime_one_add hσ hd'.atInfinity (isCoprime_prod_X_sub_C hdisjv)
  -- the lowest vector `x₀` of `R`, its function and its denominator `D'`
  obtain ⟨x₀, hx₀⟩ := hR.hasLowest
  have hRp := hR.isPlanePartitionModule hε
  have hxg := hRp.generated_eq_top hε hx₀
  obtain ⟨hx₀0, ωx, hx₀h, hωx⟩ := id hx₀
  have hdx : RationalModules.HasDivisor (sigma₃ ε₁ ε₂) (highestPsi ε₁ ε₂ ψ ωx)
      ((a ::ₘ rowZeros (legsRows (outerLegs Λ a))).map (boxWeight ε₁ ε₂))
      ((rowPoles (legsRows (outerLegs Λ a))).map (boxWeight ε₁ ε₂)) := by
    have ha : boxWeight ε₁ ε₂ a = -(sigma₃ ε₁ ε₂ * ψ) := by linear_combination hR.level
    rw [hωx, Multiset.map_cons, ha]
    exact hasDivisor_divisorSeq hσ ψ (by simp only [Multiset.card_map, card_rowPoles])
  obtain ⟨hdx', hdisjx⟩ := hdx.reduce hε
  have hDx := Yangian.hankelIdeal_eq_span_of_isCoprime_one_add hσ hdx'.atInfinity (isCoprime_prod_X_sub_C hdisjx)
  -- the two denominators are coprime
  have hco := isCoprime_prod_X_sub_C (Z := (reducedPoles (cutZeros Λ a N₂ {a + N₀}) (cutPoles Λ a {a + N₀})).map
      (boxWeight ε₁ ε₂)) (Q := (reducedPoles (a ::ₘ rowZeros (legsRows (outerLegs Λ a)))
      (rowPoles (legsRows (outerLegs Λ a)))).map (boxWeight ε₁ ε₂)) fun z hz hzx => by
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hz
    obtain ⟨b', hb', hbb'⟩ := Multiset.mem_map.mp hzx
    have hbk : b.minCoord = 0 := by
      obtain ⟨c, -, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le (Multiset.sub_le_self _ _) hb)
      exact Box.minCoord_lineKey c
    have hbk' : b'.minCoord = 0 := by
      obtain ⟨c, -, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le (Multiset.sub_le_self _ _) hb')
      exact Box.minCoord_lineKey c
    have e : b = b' := Box.eq_of_sameLine ((boxWeight_eq_iff_sameLine hε).mp hbb') hbk hbk'
    exact hdisj b hb (e ▸ hb')
  -- a basis of `P` with the operators `ψ_n`, `f_j` and `L₀`
  obtain ⟨y₀, hy₀⟩ := hP.hasLowest
  obtain ⟨y, ac, cc, hy0, hyψ, -, hyf, -, hcc⟩ := hP.exists_amplitudes hε hy₀
  have hyL : ∀ T, modeL ε₁ ε₂ χ P 0 (y T) = (legsWeight ε₁ ε₂ χ (innerLegs Λ a) + T.1.size) • y T := by
    have h1 := hy₀.modeL_zero hσ
    obtain ⟨hy₀0, ωy, hy₀h, hωy⟩ := id hy₀
    exact (modeL_zero_of_basis hε hy₀h hy₀0 hωy y hyψ h1).1
  -- `v` is a multiple of `x₀ ⊗ y_{S₁}` with `S₁ = {N₀}`
  obtain ⟨S₁, β, hβ, hS₁, rfl⟩ := exists_eq_smul_tmul_of_size_one hε hR hP hNt hm hx₀ y hy₀ hy0 hyψ hyL hv0 hω hvL
    hnot
  rw [hN₀] at hS₁
  -- `s = y_{S₁}` is a highest weight vector: the box `N₀` cannot be removed
  obtain ⟨hw, -⟩ := boxWeight_firstOutside ε₁ ε₂ (legs (innerLegs Λ a)) hP.notMem
  have hχ₀ : sigma₃ ε₁ ε₂ * χ + boxWeight ε₁ ε₂ N₀ = 0 := by
    rw [← hN₀, hw]
    exact hP.level
  have hsf : ∀ j, yangianF ε₁ ε₂ χ P j (y S₁) = 0 := fun j => by
    have h1 : ∀ b (hb : b ∈ S₁.1.added) (hr : S₁.1.toBoxSet.IsRemovable b),
        (boxWeight ε₁ ε₂ b ^ j * cc S₁ b) • y (S₁.eraseBox hb hr) = 0 := fun b hb hr => by
      have hbN : b = N₀ := by rwa [hS₁, Finset.mem_singleton] at hb
      rw [(hcc S₁ b hb hr).mpr (by rw [hbN]; exact hχ₀), mul_zero, zero_smul]
    rw [hyf]
    simp only [h1, finsum_zero]
  obtain ⟨ωs, hs, -⟩ := exists_isHighestWeight_of_yangianF (y.ne_zero S₁) hsf (hyψ S₁)
  -- the submodule `N` generated by `y S₁`, and the functional `φ₀` on it
  obtain ⟨N, hNdef⟩ : ∃ N : Submodule K P, N = VertexModule.generated K (W1Inf K ε₁ ε₂ χ) (y S₁) := ⟨_, rfl⟩
  have hNs : IsSubmodule K (W1Inf K ε₁ ε₂ χ) N := hNdef ▸ VertexModule.isSubmodule_generated _
  have hsN : y S₁ ∈ N := hNdef ▸ VertexModule.self_mem_generated _
  let := VertexModule.ofSubmodule hNs
  have hsub : IsHom K (W1Inf K ε₁ ε₂ χ) N.subtype := VertexModule.isHom_subtype hNs
  have hs' : IsHighestWeight ε₁ ε₂ χ N ωs ⟨y S₁, hsN⟩ := IsHighestWeight.of_injective hsub Subtype.val_injective hs
  have hgenN : VertexModule.generated K (W1Inf K ε₁ ε₂ χ) (⟨y S₁, hsN⟩ : N) = ⊤ := by
    have h1 : (VertexModule.generated K (W1Inf K ε₁ ε₂ χ) (⟨y S₁, hsN⟩ : N)).map N.subtype =
        (⊤ : Submodule K N).map N.subtype :=
      ((hsub.map_generated _).trans hNdef.symm).trans (Submodule.map_subtype_top N).symm
    exact Submodule.map_injective_of_injective N.injective_subtype h1
  have hs'0 : (⟨y S₁, hsN⟩ : N) ≠ 0 := fun h => y.ne_zero S₁ (congrArg Subtype.val h)
  obtain ⟨φ₀, hφ₀s, hφ₀⟩ := hs'.exists_functional_eq_one hgenN hs'0
  -- the projection `1 ⊗ φ₀ : R ⊗ N → R` and the inclusion `ι : R ⊗ N → R ⊗ P`
  have hπ : ∀ j u, applyRight φ₀ (yangianE ε₁ ε₂ (ψ + χ) (R ⊗[K] N) j u) =
      yangianE ε₁ ε₂ ψ R j (applyRight φ₀ u) := applyRight_yangianE hx₀h hxg hs' hgenN hφ₀
  have hι : IsHom K (W1Inf K ε₁ ε₂ (ψ + χ)) (LinearMap.lTensor R N.subtype) :=
    isHom_tensorModule_map VertexModule.IsHom.id hsub
  have hιi : Function.Injective (LinearMap.lTensor R N.subtype) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ N.injective_subtype
  have hιv : LinearMap.lTensor R N.subtype (β • (x₀ ⊗ₜ (⟨y S₁, hsN⟩ : N))) = β • (x₀ ⊗ₜ y S₁) := by
    rw [map_smul, LinearMap.lTensor_tmul, Submodule.subtype_apply]
  have hv' : IsHighestWeight ε₁ ε₂ (ψ + χ) (R ⊗[K] N) ω (β • (x₀ ⊗ₜ (⟨y S₁, hsN⟩ : N))) :=
    IsHighestWeight.of_injective hι hιi (by rw [hιv]; exact hω)
  have hv'0 : β • (x₀ ⊗ₜ (⟨y S₁, hsN⟩ : N)) ≠ 0 := fun h => hv0 (by rw [← hιv, h, map_zero])
  have hπv : applyRight φ₀ (β • (x₀ ⊗ₜ (⟨y S₁, hsN⟩ : N))) = β • x₀ := by
    rw [map_smul, applyRight_tmul, hφ₀s, one_smul]
  have hx' : IsHighestWeight ε₁ ε₂ ψ R ωx (applyRight φ₀ (β • (x₀ ⊗ₜ (⟨y S₁, hsN⟩ : N)))) := by
    rw [hπv]
    exact ⟨fun s n hn => by rw [map_smul, hx₀h.raise s n hn, smul_zero],
      fun s => by rw [map_smul, hx₀h.weight s, smul_comm]⟩
  have hπv0 : applyRight φ₀ (β • (x₀ ⊗ₜ (⟨y S₁, hsN⟩ : N))) ≠ 0 := by
    rw [hπv]
    exact smul_ne_zero hβ hx₀0
  -- the vectors `e_j v'` go to the vectors `e_j v`, which lie in the generated submodule
  obtain ⟨G, hGdef⟩ : ∃ G : Submodule K (R ⊗[K] P), G = VertexModule.generated K (W1Inf K ε₁ ε₂ (ψ + χ))
      (β • (x₀ ⊗ₜ y S₁)) ⊓ (modeL ε₁ ε₂ (ψ + χ) (R ⊗[K] P) 0).eigenspace (legsWeight ε₁ ε₂ (ψ + χ) Λ + 1) :=
    ⟨_, rfl⟩
  rw [← hGdef]
  have hfinE := finiteDimensional_eigenspace_tensor_cut hε hR hP 1
  rw [Nat.cast_one] at hfinE
  have hfinG : FiniteDimensional K G := hGdef ▸ Submodule.finiteDimensional_of_le inf_le_right
  have hG : ∀ j, LinearMap.lTensor R N.subtype
      (yangianE ε₁ ε₂ (ψ + χ) (R ⊗[K] N) j (β • (x₀ ⊗ₜ (⟨y S₁, hsN⟩ : N)))) ∈ G := fun j => by
    rw [hι.map_yangianE, hιv, hGdef]
    exact hω.levelOne_le_generated_inf hvL ((hω.span_yangianE).le (Submodule.subset_span ⟨j, rfl⟩))
  obtain ⟨Sp, hSpdef⟩ : ∃ Sp : Submodule K (R ⊗[K] N), Sp = Submodule.span K
      (Set.range fun j => yangianE ε₁ ε₂ (ψ + χ) (R ⊗[K] N) j (β • (x₀ ⊗ₜ (⟨y S₁, hsN⟩ : N)))) := ⟨_, rfl⟩
  have hSp : ∀ x ∈ Sp, LinearMap.lTensor R N.subtype x ∈ G := fun x hx => by
    rw [hSpdef] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact hG j
    | zero => rw [map_zero]; exact zero_mem _
    | add x z _ _ hx hz => rw [map_add]; exact add_mem hx hz
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  let f : Sp →ₗ[K] G :=
    ((LinearMap.lTensor R N.subtype).domRestrict Sp).codRestrict G fun x => hSp x.1 x.2
  have hf : Function.Injective f := fun x z h => Subtype.ext (hιi (congrArg Subtype.val h))
  have hfinSp : FiniteDimensional K Sp := FiniteDimensional.of_injective f hf
  rw [hSpdef] at hfinSp
  have h1 := hv'.natDegree_mul_le_finrank_of_map hv'0 hπ hx' hπv0 hfinSp hDv hDx hco
  have h2 := LinearMap.finrank_le_finrank_of_injective hf
  rw [hSpdef] at h2
  rw [natDegree_mul (monic_multisetProd_X_sub_C _).ne_zero (monic_multisetProd_X_sub_C _).ne_zero,
    natDegree_multiset_prod_X_sub_C_eq_card, natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map,
    Multiset.card_map] at h1
  exact (hk.trans_lt hp).trans_le (h1.trans h2)

include hε in
/-- **The criterion at the cut `(0,0,1)` with one missing box, from the poles of both factors.** Let `N = (0,0,1) + N₂`
with `N₂ 1 ≤ N₂ 2`, let `κ = ψ + χ`, and let `(0,0,1) + N₀` be tight, where `N₀` is the first box on the line of `N₂`
outside of the inner legs. Let there be one missing box. Suppose that the poles in lowest terms of the function of the
candidate `W = {(0,0,1) + N₀}` and of the function of the outer legs are different, and that together they are more than
the plane partitions with the legs `Λ` without `N` with one box outside of the legs. Let `U` be bounded by `(Λ, N)`,
`g : U → R ⊗ P` an injective homomorphism and `Ω ≠ 0` a vector of `U` with `L₀Ω = h_Λ Ω`. Then `U` is the module of
plane partitions for `Λ` and `N`. -/
theorem IsBounded.isPlanePartitionModule_of_outerPoles {κ : K} (hκ : κ = ψ + χ) {N : Box}
    (hN : ![0, 0, 1] + N₂ = N) (hR : IsTightModule ε₁ ε₂ ψ (outerLegs Λ ![0, 0, 1]) ![0, 0, 1] R)
    (hP : IsPlanePartitionModule ε₁ ε₂ χ (innerLegs Λ ![0, 0, 1]) N₂ P) (hN₂ : N₂ 1 ≤ N₂ 2)
    (hNt : IsTight Λ (![0, 0, 1] + (legs (innerLegs Λ ![0, 0, 1])).firstOutside N₂))
    (hm : (missingBoxes Λ ![0, 0, 1]).size = 1) {N₀ : Box}
    (hN₀ : (legs (innerLegs Λ ![0, 0, 1])).firstOutside N₂ = N₀) {k : ℕ}
    (hk : Nat.card {U : AvoidStates (legs Λ) (![0, 0, 1] + N₂) // U.1.size = 1} ≤ k)
    (hdisj : ∀ z ∈ reducedPoles (cutZeros Λ ![0, 0, 1] N₂ {![0, 0, 1] + N₀})
      (cutPoles Λ ![0, 0, 1] {![0, 0, 1] + N₀}), z ∉ outerPoles Λ ![0, 0, 1])
    (hp : k < cutPoleCount Λ ![0, 0, 1] N₂ {![0, 0, 1] + N₀} + Multiset.card (outerPoles Λ ![0, 0, 1]))
    {U : Type*} [AddCommGroup U] [Module K U] [VertexModule K (W1Inf K ε₁ ε₂ κ) U] (hU : IsBounded ε₁ ε₂ κ Λ N U)
    {g : U →ₗ[K] R ⊗[K] P} (hg : letI := castModule ε₁ ε₂ hκ (R ⊗[K] P); IsHom K (W1Inf K ε₁ ε₂ κ) g)
    (hgi : Function.Injective g) {Ω : U} (hΩ0 : Ω ≠ 0) (hΩ : modeL ε₁ ε₂ κ U 0 Ω = legsWeight ε₁ ε₂ κ Λ • Ω) :
    IsPlanePartitionModule ε₁ ε₂ κ Λ N U := by
  subst hN
  exact hU.isPlanePartitionModule_of_injective_missing hε hκ rfl hR hP hNt
    (not_sameLine_missingBoxes_of_le Λ hN₂ hP.notMem) hg hgi hΩ0 hΩ
    fun v hv0 hv hvL hnot => lt_finrank_of_size_one_of_outerPoles hε hR hP hNt hm hN₀ hk hdisj hp v hv0 hv hvL hnot

end Candidate

/-! ### The two cuts -/

section Steps

universe u

variable {K : Type u} [Field K] [Algebra ℚ K] {ε₁ ε₂ : K} (hε : LinearIndependent ℚ ![ε₁, ε₂]) {ψ χ κ : K}
  {R P : Type*} [AddCommGroup R] [Module K R] [VertexModule K (W1Inf K ε₁ ε₂ ψ) R] [AddCommGroup P] [Module K P]
  [VertexModule K (W1Inf K ε₁ ε₂ χ) P] {U : Type*} [AddCommGroup U] [Module K U] [VertexModule K (W1Inf K ε₁ ε₂ κ) U]

include hε in
/-- **The criterion at the cut of the legs `(1,1)`, `∅`, `(2,1,1)ᵗ` with `N = (3,1,2)`.** Let `R` be the irreducible
module for the outer legs and the box `(0,0,1)`, `P` a module of plane partitions for the inner legs and `N₂ = (3,1,1)`,
and let `κ = ψ + χ`. Let `U` be bounded by `(Λ, N)`, `g : U → R ⊗ P` an injective homomorphism, and `Ω ≠ 0` a vector of
`U` with `L₀Ω = h_Λ Ω`. Then `U` is the module of plane partitions for `Λ` and `N`. There are four plane partitions with
one box and four plus one poles. -/
theorem IsBounded.isPlanePartitionModule_312_11_0_211 (hκ : κ = ψ + χ)
    (hR : IsTightModule ε₁ ε₂ ψ (outerLegs (rowLegs [1, 1] [] [2, 1, 1]) ![0, 0, 1]) ![0, 0, 1] R)
    (hP : IsPlanePartitionModule ε₁ ε₂ χ (innerLegs (rowLegs [1, 1] [] [2, 1, 1]) ![0, 0, 1]) ![3, 1, 1] P)
    (hU : IsBounded ε₁ ε₂ κ (rowLegs [1, 1] [] [2, 1, 1]) ![3, 1, 2] U) {g : U →ₗ[K] R ⊗[K] P}
    (hg : letI := castModule ε₁ ε₂ hκ (R ⊗[K] P); IsHom K (W1Inf K ε₁ ε₂ κ) g) (hgi : Function.Injective g)
    {Ω : U} (hΩ0 : Ω ≠ 0) (hΩ : modeL ε₁ ε₂ κ U 0 Ω = legsWeight ε₁ ε₂ κ (rowLegs [1, 1] [] [2, 1, 1]) • Ω) :
    IsPlanePartitionModule ε₁ ε₂ κ (rowLegs [1, 1] [] [2, 1, 1]) ![3, 1, 2] U := by
  have hN₀ : (legs (innerLegs (rowLegs [1, 1] [] [2, 1, 1]) ![0, 0, 1])).firstOutside ![3, 1, 1] = ![2, 0, 0] := by
    rw [show (![3, 1, 1] : Box) = ![2, 0, 0] + 1 by decide]
    exact BoxSet.firstOutside_add_one (by rw [mem_legs_iff_legsMem]; decide +kernel) ⟨1, rfl⟩
  refine hU.isPlanePartitionModule_of_outerPoles hε hκ (by decide) hR hP (by decide) ?_
    (missingBoxes_size_eq [![0, 2, 0]] (by decide) (by decide +kernel) (by decide +kernel)) hN₀ (k := 4)
    (card_states_one_le [![0, 3, 0], ![1, 1, 1], ![1, 2, 0], ![2, 0, 1]] (by decide +kernel))
    (by simp only [outerPoles, reducedPoles, cutZeros, cutPoles, legsRows_eq]; decide +kernel)
    (by simp only [outerPoles, cutPoleCount, reducedPoles, cutZeros, cutPoles, legsRows_eq]; decide +kernel)
    hg hgi hΩ0 hΩ
  rw [hN₀]
  exact isTight_of_eq_zero (by rw [mem_legs_iff_legsMem]; decide +kernel) ⟨1, rfl⟩

include hε in
/-- **The criterion at the cut of the legs `(1)`, `(1)`, `(2,2)ᵗ` with `N = (3,1,2)`.** Let `R` be the irreducible
module for the outer legs and the box `(0,0,1)`, `P` a module of plane partitions for the inner legs and `N₂ = (3,1,1)`,
and let `κ = ψ + χ`. Let `U` be bounded by `(Λ, N)`, `g : U → R ⊗ P` an injective homomorphism, and `Ω ≠ 0` a vector of
`U` with `L₀Ω = h_Λ Ω`. Then `U` is the module of plane partitions for `Λ` and `N`. There are four plane partitions with
one box and four plus one poles. -/
theorem IsBounded.isPlanePartitionModule_312_1_1_22 (hκ : κ = ψ + χ)
    (hR : IsTightModule ε₁ ε₂ ψ (outerLegs (rowLegs [1] [1] [2, 2]) ![0, 0, 1]) ![0, 0, 1] R)
    (hP : IsPlanePartitionModule ε₁ ε₂ χ (innerLegs (rowLegs [1] [1] [2, 2]) ![0, 0, 1]) ![3, 1, 1] P)
    (hU : IsBounded ε₁ ε₂ κ (rowLegs [1] [1] [2, 2]) ![3, 1, 2] U) {g : U →ₗ[K] R ⊗[K] P}
    (hg : letI := castModule ε₁ ε₂ hκ (R ⊗[K] P); IsHom K (W1Inf K ε₁ ε₂ κ) g) (hgi : Function.Injective g)
    {Ω : U} (hΩ0 : Ω ≠ 0) (hΩ : modeL ε₁ ε₂ κ U 0 Ω = legsWeight ε₁ ε₂ κ (rowLegs [1] [1] [2, 2]) • Ω) :
    IsPlanePartitionModule ε₁ ε₂ κ (rowLegs [1] [1] [2, 2]) ![3, 1, 2] U := by
  have hN₀ : (legs (innerLegs (rowLegs [1] [1] [2, 2]) ![0, 0, 1])).firstOutside ![3, 1, 1] = ![2, 0, 0] := by
    rw [show (![3, 1, 1] : Box) = ![2, 0, 0] + 1 by decide]
    exact BoxSet.firstOutside_add_one (by rw [mem_legs_iff_legsMem]; decide +kernel) ⟨1, rfl⟩
  refine hU.isPlanePartitionModule_of_outerPoles hε hκ (by decide) hR hP (by decide) ?_
    (missingBoxes_size_eq [![1, 1, 0]] (by decide) (by decide +kernel) (by decide +kernel)) hN₀ (k := 4)
    (card_states_one_le [![0, 2, 1], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]] (by decide +kernel))
    (by simp only [outerPoles, reducedPoles, cutZeros, cutPoles, legsRows_eq]; decide +kernel)
    (by simp only [outerPoles, cutPoleCount, reducedPoles, cutZeros, cutPoles, legsRows_eq]; decide +kernel)
    hg hgi hΩ0 hΩ
  rw [hN₀]
  exact isTight_of_eq_zero (by rw [mem_legs_iff_legsMem]; decide +kernel) ⟨1, rfl⟩

end Steps

end W1Infinity
