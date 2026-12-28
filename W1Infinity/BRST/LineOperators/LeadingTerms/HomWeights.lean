module

public import W1Infinity.BRST.LineOperators.LeadingTerms.LineFree
public import W1Infinity.BRST.LineOperators.LeadingTerms.SingularDecomposition

import Mathlib.Algebra.CharP.Algebra

/-!
# Weights of homomorphisms, and leading maps

Let `X` be currents of `𝔤𝔩(M|L)` in a vertex superalgebra `A`, let `N ⊆ A` be a subspace, and let `σ` be a
representation of `𝔤𝔩(M|L)` with the basis `J'`. The space `homSpace X N σ` consists of the families `Φ` of vectors of
`N` on which the zero modes of the currents act by `σ`, and which are annihilated by the positive modes. This file
contains the general part of the upper bound for its dimension.

* `IsWeightOperator X N E`: the operator `E` on `A` preserves `N`, its commutator with the mode `X_x₍ₘ₎` is `-m X_x₍ₘ₎`,
  and on `N` it is diagonalizable with integral eigenvalues. The operators of conformal weights have these properties.
* `homWeight X N σ E w`: the homomorphisms `Φ` for which all vectors `Φ_j` are eigenvectors of `E` with the eigenvalue
  `w`. If `E` is a weight operator and `J'` is finite, then the space of the homomorphisms is the direct sum of these
  spaces (`iSup_homWeight`, `iSupIndep_homWeight`). The general statement for families of vectors is
  `le_iSup_eigenfamilies`.
* `IsLeadingMap X N E τ k θ`: the linear map `θ : A → τ ⊗ F` to the tensor product of a representation `τ` and of the
  algebra `F` of the letters `t_k₍₋ᵢ₎`, `x_a₍₋ᵢ₎`, `y_a₍₋ᵢ₎` (see `LineFree`) is injective on the singular vectors of
  `N`, commutes with the action of `𝔤𝔩(M|L)`, and maps the operator `E` to the operator of the weight on `τ ⊗ F`.
* `IsLeadingMap.finrank_homWeight_le`: **if there is a leading map, then the space of the homomorphisms of the weight
  `w` has at most the dimension of the space `lineInv n τ k σ w`** of the equivariant maps from `σ` to `τ ⊗ F` of the
  weight `w`. The bases of `τ` and `σ` are assumed to be finite, and then both dimensions are finite
  (`IsLeadingMap.finite_homWeight`, `finite_lineInv`).

*Proof.* The operator `E` acts on the components of a homomorphism and preserves the space of the homomorphisms, because
it commutes with the zero modes and maps singular vectors to singular vectors. If `Φ` is a homomorphism of the weight
`w`, then the vectors `θ(Φ_j)` form an element of `lineInv n τ k σ w`. If all these vectors are zero, then `Φ = 0`,
because the vectors `Φ_j` are singular.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open Cohomology (Currents Form)
open Cohomology.GlSuper (gl)
open scoped TensorProduct

/-- **Families of vectors as sums of families of eigenvectors.** Let `E` be an operator on a vector space `T` over a
field of characteristic zero, and let `S` be a space of finite families of vectors of `T` that is stable under `E`.
Suppose that the vectors of the families in `S` are sums of eigenvectors of `E` with integral eigenvalues. Then `S` is
the sum of the spaces of the families in `S` that consist of eigenvectors with the same eigenvalue. -/
theorem le_iSup_eigenfamilies {K T J : Type*} [Field K] [CharZero K] [AddCommGroup T] [Module K T] [Finite J]
    {E : Module.End K T} {S : Submodule K (J → T)}
    (hE : ∀ Φ ∈ S, ∀ j, Φ j ∈ ⨆ w : ℤ, Module.End.eigenspace E (w : K)) (hS : ∀ Φ ∈ S, E.compLeft J Φ ∈ S) :
    S ≤ ⨆ w : ℤ, S ⊓ Submodule.pi Set.univ fun _ => Module.End.eigenspace E (w : K) := by
  classical
  have := Fintype.ofFinite J
  let V : ℤ → Submodule K (J → T) := fun w => Submodule.pi Set.univ fun _ => Module.End.eigenspace E (w : K)
  -- a family is the sum of the families with one component
  have h1 : S ≤ ⨆ w, V w := fun Φ hΦ => by
    rw [show Φ = ∑ j, LinearMap.single K (fun _ : J => T) j (Φ j) from
      (LinearMap.sum_single_apply (fun _ : J => T) Φ).symm]
    refine Submodule.sum_mem _ fun j _ => ?_
    refine (iSup_le fun w v hv => Submodule.mem_iSup_of_mem w ?_ :
      ⨆ w : ℤ, Module.End.eigenspace E (w : K) ≤ (⨆ w, V w).comap (LinearMap.single K (fun _ : J => T) j)) (hE Φ hΦ j)
    intro i _
    rw [LinearMap.single_apply]
    by_cases h : i = j
    · subst h; rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h]; exact zero_mem _
  exact Cohomology.le_iSup_inf_of_le (D := fun _ : Unit => E.compLeft J) (μ := fun (w : ℤ) _ => (w : K))
    (fun _ _ h => Int.cast_injective (congrFun h ())) (S := V)
    (fun w Φ hΦ _ => funext fun j => Module.End.mem_eigenspace_iff.mp (hΦ j trivial)) h1 fun _ => hS

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {p : I → Parity} {J J' : Type*}
  {A : Type*} [AddCommGroup A] [Module K A] [VertexSuperAlgebra K A] {κ : Form (gl K p)} (X : Currents κ A)
  (N : Submodule K A)

/-! ### The weight spaces -/

section Weights

/-- **Weight operators.** The operator `E` preserves the subspace `N`, its commutators with the modes of the currents
are those of an operator that counts the conformal weight, where the currents have the weight one, and the subspace `N`
is contained in the sum of the eigenspaces of `E` for the integers. -/
structure IsWeightOperator (E : Module.End K A) : Prop where
  /-- The commutator of `E` with `X_x₍ₘ₎` is `-m X_x₍ₘ₎`. -/
  comm : ∀ a (m : ℤ) v, E (prod (𝕜 := K) m (X.X a) v) =
    prod (𝕜 := K) m (X.X a) (E v) - (m : K) • prod (𝕜 := K) m (X.X a) v
  /-- The operator preserves the subspace. -/
  mem : ∀ v ∈ N, E v ∈ N
  /-- The vectors of the subspace are sums of eigenvectors with integral eigenvalues. -/
  le_iSup : N ≤ ⨆ w : ℤ, Module.End.eigenspace E (w : K)

/-- **The homomorphisms of the weight `w`**: the families `Φ` in `homSpace X N σ` for which all vectors `Φ_j` are
eigenvectors of the operator `E` with the eigenvalue `w`. -/
def homWeight (σ : GlRep K p J') (E : Module.End K A) (w : ℤ) : Submodule K (homSpace X N σ) where
  carrier := {Φ | ∀ j, E (Φ.1 j) = (w : K) • Φ.1 j}
  zero_mem' j := by
    change E 0 = _ • (0 : A)
    rw [map_zero, smul_zero]
  add_mem' {Φ Φ'} h h' j := by
    change E (Φ.1 j + Φ'.1 j) = _ • (Φ.1 j + Φ'.1 j)
    rw [map_add, h j, h' j, smul_add]
  smul_mem' c Φ h j := by
    change E (c • Φ.1 j) = _ • c • Φ.1 j
    rw [map_smul, h j, smul_comm]

variable {X N} {σ : GlRep K p J'} {E : Module.End K A}

/-- The homomorphisms of the weight `w`. -/
theorem mem_homWeight {w : ℤ} {Φ : homSpace X N σ} : Φ ∈ homWeight X N σ E w ↔ ∀ j, E (Φ.1 j) = (w : K) • Φ.1 j :=
  Iff.rfl

/-- The operator `E` acts on the components of the homomorphisms. -/
private theorem compLeft_mem (hE : IsWeightOperator X N E) : ∀ Φ ∈ homSpace X N σ,
    E.compLeft J' Φ ∈ homSpace X N σ := fun Φ hΦ => by
  refine ⟨fun j => hE.mem _ (hΦ.1 j), fun x n j => ?_⟩
  have h1 := hE.comm x n (Φ j)
  change prod (𝕜 := K) (n : ℤ) (X.X x) (E (Φ j)) = _
  rw [eq_add_of_sub_eq h1.symm, hΦ.2]
  split_ifs with h
  · rw [h, Nat.cast_zero, Int.cast_zero, zero_smul, add_zero, Finsupp.linearCombination_apply,
      Finsupp.linearCombination_apply, map_finsuppSum]
    exact Finsupp.sum_congr fun i _ => map_smul _ _ _
  · rw [map_zero, smul_zero, add_zero]

/-- The homomorphisms of the weight `w` are the eigenvectors of an operator on the space of the homomorphisms. -/
private theorem homWeight_eq (hE : IsWeightOperator X N E) (w : ℤ) : homWeight X N σ E w =
    Module.End.eigenspace ((E.compLeft J').restrict (compLeft_mem (σ := σ) hE)) (w : K) := by
  ext Φ
  rw [Module.End.mem_eigenspace_iff]
  exact ⟨fun h => Subtype.ext (funext h), fun h j => congrFun (congrArg Subtype.val h) j⟩

/-- **The sum of the spaces of the homomorphisms of given weights is direct.** -/
theorem iSupIndep_homWeight (hE : IsWeightOperator X N E) : iSupIndep (homWeight X N σ E) := by
  have : CharZero K := algebraRat.charZero K
  rw [funext (homWeight_eq (σ := σ) hE)]
  exact (Module.End.eigenspaces_iSupIndep _).comp Int.cast_injective

/-- **Every homomorphism is a sum of homomorphisms of integral weights**, for a weight operator `E` and finite `J'`. -/
theorem iSup_homWeight [Finite J'] (hE : IsWeightOperator X N E) : ⨆ w, homWeight X N σ E w = ⊤ := by
  have : CharZero K := algebraRat.charZero K
  refine eq_top_iff.mpr fun Φ _ => ?_
  have h : homSpace X N σ ≤ (⨆ w, homWeight X N σ E w).map (homSpace X N σ).subtype :=
    (le_iSup_eigenfamilies (S := homSpace X N σ) (fun _ hΦ j => hE.le_iSup (hΦ.1 j)) (compLeft_mem hE)).trans <|
      iSup_le fun w Φ hΦ => ⟨⟨Φ, hΦ.1⟩, Submodule.mem_iSup_of_mem w fun j =>
        Module.End.mem_eigenspace_iff.mp (hΦ.2 j trivial), rfl⟩
  obtain ⟨Φ', hΦ', e⟩ := h Φ.2
  exact (Subtype.ext e : Φ' = Φ) ▸ hΦ'

end Weights

/-! ### Leading maps -/

section Leading

variable {n : ℕ}

/-- **Leading maps.** The linear map `θ` from `A` to the tensor product of a representation `τ` of `𝔤𝔩(M|L)` and of the
algebra of the letters `t_k₍₋ᵢ₎`, `x_a₍₋ᵢ₎`, `y_a₍₋ᵢ₎` is injective on the singular vectors of `N`, it commutes with the
action of `𝔤𝔩(M|L)` on `N`, which is given by the zero modes of the currents, and it is compatible with the weights.
Here the basis vector `j` of `τ` has the weight `k j`. -/
structure IsLeadingMap (E : Module.End K A) (τ : GlRep K p J) (k : J → ℤ)
    (θ : A →ₗ[K] (J →₀ K) ⊗[K] LineFree K n p) : Prop where
  /-- The map is injective on the singular vectors of `N`. -/
  eq_zero : ∀ v ∈ N, v ∈ singularVectors X → θ v = 0 → v = 0
  /-- The map commutes with the action of `𝔤𝔩(M|L)`. -/
  zeroMode : ∀ v ∈ N, ∀ x, θ (prod (𝕜 := K) 0 (X.X x) v) = lineOp n τ x (θ v)
  /-- The map is compatible with the weights. -/
  energy : ∀ v ∈ N, θ (E v) = lineEnergy n p k (θ v)

variable {X N} {E : Module.End K A} {τ : GlRep K p J} {k : J → ℤ} {θ : A →ₗ[K] (J →₀ K) ⊗[K] LineFree K n p}
  (h : IsLeadingMap X N E τ k θ) (σ : GlRep K p J')
include h

/-- The image of a homomorphism of the weight `w` under a leading map is an equivariant map of the weight `w`. -/
theorem IsLeadingMap.mem_lineInv {w : ℤ} {Φ : homSpace X N σ} (hΦ : Φ ∈ homWeight X N σ E w) :
    (fun j => θ (Φ.1 j)) ∈ lineInv n τ k σ w := by
  refine ⟨fun x j => ?_, fun j => ?_⟩
  · rw [← h.zeroMode _ (Φ.2.1 j), homSpace_zero Φ.2, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
      map_finsuppSum]
    exact Finsupp.sum_congr fun i _ => map_smul _ _ _
  · rw [← h.energy _ (Φ.2.1 j), hΦ j, map_smul]

/-- **The map of the homomorphisms of the weight `w` to the equivariant maps of the weight `w`** that is given by a
leading map. -/
def IsLeadingMap.homLeading (w : ℤ) : homWeight X N σ E w →ₗ[K] lineInv n τ k σ w where
  toFun Φ := ⟨fun j => θ (Φ.1.1 j), h.mem_lineInv σ Φ.2⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add θ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => map_smul θ _ _)

/-- The components of the image of a homomorphism. -/
theorem IsLeadingMap.homLeading_apply (w : ℤ) (Φ : homWeight X N σ E w) (j : J') :
    (h.homLeading σ w Φ).1 j = θ (Φ.1.1 j) := rfl

/-- **The map of the homomorphisms that is given by a leading map is injective.** -/
theorem IsLeadingMap.homLeading_injective (w : ℤ) : Function.Injective (h.homLeading σ w) := fun Φ Φ' e => by
  refine Subtype.ext (Subtype.ext (funext fun j => sub_eq_zero.mp ?_))
  have hs := (Φ.1 - Φ'.1).2
  refine h.eq_zero _ (hs.1 j) (mem_singularVectors.mpr fun a n => homSpace_pos hs a n j) ?_
  refine (map_sub θ _ _).trans (sub_eq_zero.mpr ?_)
  exact congrFun (congrArg Subtype.val e) j

variable [Finite J] [Finite J']

/-- **The spaces of the homomorphisms of given weight are finite dimensional**, if there is a leading map and if the
bases of `τ` and `σ` are finite. -/
theorem IsLeadingMap.finite_homWeight (w : ℤ) : Module.Finite K (homWeight X N σ E w) :=
  Module.Finite.of_injective _ (h.homLeading_injective σ w)

/-- **The upper bound for the dimension**: if there is a leading map and if the bases of `τ` and `σ` are finite, then
the dimension of the space of the homomorphisms of the weight `w` is at most the dimension of the space
`lineInv n τ k σ w`. -/
theorem IsLeadingMap.finrank_homWeight_le (w : ℤ) :
    Module.finrank K (homWeight X N σ E w) ≤ Module.finrank K (lineInv n τ k σ w) :=
  LinearMap.finrank_le_finrank_of_injective (h.homLeading_injective σ w)

omit [Finite J] [Finite J'] in
/-- **There are no homomorphisms of negative weight**, if there is a leading map and if the weights `k j` are not
negative. -/
theorem IsLeadingMap.homWeight_eq_bot (hk : ∀ j, 0 ≤ k j) {w : ℤ} (hw : w < 0) : homWeight X N σ E w = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun Φ hΦ => ?_
  have h1 : h.homLeading σ w ⟨Φ, hΦ⟩ = 0 := Subtype.ext <|
    (Submodule.mem_bot K).mp ((lineInv_eq_bot hk hw).le (h.homLeading σ w ⟨Φ, hΦ⟩).2)
  have h3 := h.homLeading_injective σ w (h1.trans (map_zero _).symm)
  exact congrArg Subtype.val h3

omit [Finite J] in
/-- **Every homomorphism is a sum of homomorphisms of the weights `0, 1, 2, …`**, if `E` is a weight operator, if there
is a leading map, if the weights `k j` are not negative, and if the basis of `σ` is finite. -/
theorem IsLeadingMap.iSup_homWeight_nat (hE : IsWeightOperator X N E) (hk : ∀ j, 0 ≤ k j) :
    ⨆ w : ℕ, homWeight X N σ E w = ⊤ := by
  refine top_unique ((iSup_homWeight (σ := σ) hE).ge.trans (iSup_le fun w => ?_))
  rcases lt_or_ge w 0 with hw | hw
  · rw [h.homWeight_eq_bot σ hk hw]; exact bot_le
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hw
    exact le_iSup (fun m : ℕ => homWeight X N σ E m) m

end Leading

end W1Infinity.BRST
