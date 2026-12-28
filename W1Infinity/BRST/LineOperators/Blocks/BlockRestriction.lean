module

public import W1Infinity.BRST.LineOperators.Blocks.BlockEnergy
public import W1Infinity.BRST.LineOperators.Spaces.HomTensor
public import W1Infinity.BRST.LineOperators.Relabel.MatterRelabel
public import W1Infinity.Yangian.TensorAction

import W1Infinity.BRST.CoproductHom
import W1Infinity.BRST.LineOperators.Columns.ColumnMaps
import W1Infinity.BRST.LineOperators.Spaces.HomChange
import W1Infinity.BRST.LineOperators.Spaces.HomParity
import Mathlib.Tactic.FinCases

/-!
# The restriction of the line spaces for `N = M` to two blocks

Let the set of indices `I` be the union of two blocks `I₁` and `I₂`. Let `ρ`, `ρ₁`, `ρ₂` and `σ`, `σ₁`, `σ₂` be
irreducible representations of `𝔤𝔩(I)`, `𝔤𝔩(I₁)`, `𝔤𝔩(I₂)` with finite bases that belong together
(`GlRep.IsBlockPair`): for an order of the indices in which `I₁` comes before `I₂` the weight of the lowest vector of
`ρ` consists of the weights of the lowest vectors of `ρ₁` and `ρ₂`. Let `Ψ` be irrational. The line space
`matterLine Ψ ρ σ` consists of the homomorphisms `Φ` from `σ` to the matter module `V^Ψ_ρ ⊗ Sb`, and `W_{1+∞}` acts
on it.

* `exists_matterLine_blocks`: **there is an injective homomorphism of modules over `W_{1+∞}`**

      matterLine Ψ ρ σ → matterLine Ψ ρ₁ σ₁ ⊗ matterLine Ψ ρ₂ σ₂.

  On the right side `W_{1+∞}` acts through the coproduct. The levels of the two factors are `-d₁/(Ψ(Ψ-1))` and
  `-d₂/(Ψ(Ψ-1))`, where `d₁`, `d₂` are the superdimensions of the blocks, and the level on the left side is their sum.
  `exists_matterLine_blocks_of_isContravariant` is the theorem for representations that are given by Young diagrams.
* `blockRestriction f ι`: the map `R(Φ)(u) = π(f(Φ(ι(u))))` for `u ∈ σ₁ ⊗ σ₂`. In the application `ι : σ₁ ⊗ σ₂ → σ` is
  an inclusion that commutes with `𝔤𝔩(I₁) ⊕ 𝔤𝔩(I₂)`, and the matrix units `E_ib`, `i ∈ I₂`, `b ∈ I₁`, annihilate its
  values (`GlRep.IsBlockPair.exists_incl`). The map `f` is the free field realization with letters
  (`exists_blockLift`), with values in the tensor product of the free pairs `a_ib`, `s_bi` and of the matter algebras
  with letters of the blocks, and `π` is the projection along the free pairs.
* `exists_blockRestriction`: the properties of `R`. For a homomorphism `Φ` the family `R(Φ)` is covariant under the
  total currents of both blocks (`blockRestriction_mem`), `R` is linear over the coset (`blockRestriction_prod`), and it
  is injective on the homomorphisms (`blockRestriction_eq_zero`).
* `restrict_cosetHom`: the restriction of the elements of the coset corresponds to the coproduct of `W_{1+∞}`.

*Proof.* The images of the total currents are `D_ib ↦ ±a_ib`, `D_bc ↦ D¹_bc + ∑ s_bi a_ic` and
`D_ij ↦ D²_ij - ∑ ±a_ib s_bj`. The matrix units `E_ib` annihilate `ι(u)`, so the modes `a_ib₍ₙ₎`, `n ≥ 0`, annihilate
`f(Φ(ι(u)))`. On such vectors the projection `π` respects the products with elements of the coset, and it annihilates
the terms with free pairs in the images of `D_bc` and `D_ij`. This shows the covariance and the linearity. The proof
that `R` is injective uses the Casimir vector of the total currents. The mode `₍₁₎` of this vector acts on the vectors
`Φ(v)`, `v ∈ σ`, by the eigenvalue of the Casimir operator on `σ`, which is an integer. By `eq_zero_of_killPairs` the
projection `π` is injective on the images `f(Φ(ι(u)))` of such vectors, and `f` is injective on the matter module. So
`R(Φ) = 0` implies that `Φ` vanishes on the image of `ι`, and then `Φ = 0`, because `σ` is irreducible. The homomorphism
to the tensor product of the line spaces is the composition of `R` with the inverse of `homTensorEquiv`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE MatterFields Restriction
open Cohomology (Currents Form tmulSpan)
open Cohomology.GlSuper (gl z)
open scoped TensorProduct

/-! ### General lemmas -/

section General

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The projection along the free pairs maps `Pairs ⊗ N` to `N`. -/
private theorem killPairs_mem {J U : Type*} [DecidableEq J] {q : J → Parity} [AddCommGroup U] [Module K U]
    {N : Submodule K U} {t : Pairs K q ⊗[K] U} (ht : t ∈ tmulSpan ⊤ N) : killPairs q t ∈ N := by
  refine (Submodule.span_le (p := N.comap (killPairs q))).mpr ?_ ht
  rintro _ ⟨v, -, w, hw, rfl⟩
  exact N.smul_mem _ hw

variable {I J : Type*} [Fintype I] [DecidableEq I] {p : I → Parity} {A : Type*} [AddCommGroup A] [Module K A]
  [VertexSuperAlgebra K A] {κ : Form (gl K p)} {X : Currents κ A} {N : Submodule K A} {σ : GlRep K p J}

/-- **The mode `₍₁₎` of the Casimir vector of the currents** acts on the vectors `Φ(u)` of a homomorphism `Φ` from `σ`
by the Casimir operator of the representation `σ`. -/
theorem casimirMode_homSpace {Φ : J → A} (hΦ : Φ ∈ homSpace X N σ) (u : J →₀ K) :
    casimirMode X (Finsupp.linearCombination K Φ u) = Finsupp.linearCombination K Φ (σ.casimir u) := by
  obtain ⟨-, h0, h1⟩ := mem_homSpace_iff_linear.mp hΦ
  rw [casimirMode_of_singular X fun a n => h1 a n u, GlRep.casimir_apply]
  simp only [map_sum, map_smul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg _
    ((congrArg (z X (i, j)) (h0 (j, i) u)).trans (h0 (i, j) _))

omit [Algebra ℚ K] in
/-- The linear extension of a family with two indices on a vector `u ⊗ m_j`. -/
private theorem linearCombination_pair_left {J₁ J₂ M : Type*} [AddCommGroup M] [Module K M] (Φ : J₁ × J₂ → M)
    (u : J₁ →₀ K) (j : J₂) : Finsupp.linearCombination K Φ (pair u (Finsupp.single j 1)) =
      Finsupp.linearCombination K (fun i => Φ (i, j)) u := by
  induction u using Finsupp.induction_linear with
  | zero => rw [pair_zero_left, map_zero, map_zero]
  | add u v hu hv => rw [pair_add_left, map_add, map_add, hu, hv]
  | single i c => rw [pair_single, mul_one, Finsupp.linearCombination_single, Finsupp.linearCombination_single]

omit [Algebra ℚ K] in
/-- The linear extension of a family with two indices on a vector `m_i ⊗ v`. -/
private theorem linearCombination_pair_right {J₁ J₂ M : Type*} [AddCommGroup M] [Module K M] (Φ : J₁ × J₂ → M) (i : J₁)
    (v : J₂ →₀ K) : Finsupp.linearCombination K Φ (pair (Finsupp.single i 1) v) =
      Finsupp.linearCombination K (fun j => Φ (i, j)) v := by
  induction v using Finsupp.induction_linear with
  | zero => rw [pair_zero_right, map_zero, map_zero]
  | add u v hu hv => rw [pair_add_right, map_add, map_add, hu, hv]
  | single j c => rw [pair_single, one_mul, Finsupp.linearCombination_single, Finsupp.linearCombination_single]

end General

/-! ### The restriction map -/

section Restriction

variable {K : Type*} [Field K] [Algebra ℚ K] {I I₁ I₂ J J₁ J₂ J' J₁' J₂' : Type*} [Fintype I] [DecidableEq I]
  [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] {p : I → Parity} {p₁ : I₁ → Parity} {p₂ : I₂ → Parity}
  {Ψ : K} {ρ : GlRep K p J} {ρ₁ : GlRep K p₁ J₁} {ρ₂ : GlRep K p₂ J₂} {σ : GlRep K p J'} {σ₁ : GlRep K p₁ J₁'}
  {σ₂ : GlRep K p₂ J₂'}

/-- **The restriction map** `R(Φ)(u) = π(f(Φ(ι(u))))`. Here `Φ` is a family of vectors of the matter algebra with
letters, labelled by the basis of `σ` and extended to a linear map on the space of `σ`, `ι` is a linear map from the
space of `σ₁ ⊗ σ₂` to the space of `σ`, `f` is a linear map to the algebra with letters for the two blocks, for example
the free field realization with letters, and `π` is the projection along the free pairs. The result is given by its
values on the basis of `σ₁ ⊗ σ₂`. -/
def blockRestriction (f : MatterExt Ψ ρ →ₗ[K] BlockExt Ψ ρ₁ ρ₂) (ι : (J₁' × J₂' →₀ K) →ₗ[K] (J' →₀ K)) :
    (J' → MatterExt Ψ ρ) →ₗ[K] (J₁' × J₂' → MatterExt Ψ ρ₁ ⊗[K] MatterExt Ψ ρ₂) :=
  LinearMap.pi fun j => killPairs (pairPar p₁ p₂) ∘ₗ f ∘ₗ
    (Finsupp.bilinearCombination K K).flip (ι (Finsupp.single j 1))

variable {f : MatterExt Ψ ρ →ₗ[K] BlockExt Ψ ρ₁ ρ₂} {ι : (J₁' × J₂' →₀ K) →ₗ[K] (J' →₀ K)}

/-- The values of `R(Φ)` on the basis vectors of `σ₁ ⊗ σ₂`. -/
theorem blockRestriction_apply (Φ : J' → MatterExt Ψ ρ) (j : J₁' × J₂') : blockRestriction f ι Φ j =
    killPairs (pairPar p₁ p₂) (f (Finsupp.linearCombination K Φ (ι (Finsupp.single j 1)))) := rfl

/-- The formula `R(Φ)(u) = π(f(Φ(ι(u))))` for all vectors `u` of `σ₁ ⊗ σ₂`. -/
theorem linearCombination_blockRestriction (Φ : J' → MatterExt Ψ ρ) (u : J₁' × J₂' →₀ K) :
    Finsupp.linearCombination K (blockRestriction f ι Φ) u =
      killPairs (pairPar p₁ p₂) (f (Finsupp.linearCombination K Φ (ι u))) := by
  refine LinearMap.congr_fun (Finsupp.lhom_ext' fun j => LinearMap.ext_ring ?_ :
    Finsupp.linearCombination K (blockRestriction f ι Φ) =
      killPairs (pairPar p₁ p₂) ∘ₗ f ∘ₗ Finsupp.linearCombination K Φ ∘ₗ ι) u
  change Finsupp.linearCombination K (blockRestriction f ι Φ) (Finsupp.single j 1) = _
  rw [Finsupp.linearCombination_single, one_smul]
  rfl

variable {e : I ≃ I₁ ⊕ I₂} {hp : ∀ a, p a = Sum.elim p₁ p₂ (e a)}
  (hf : ∀ (a : Matter p Ψ) (n : ℤ) v,
    f (prod (𝕜 := K) n (matterIncl Ψ ρ a) v) = prod (𝕜 := K) n (blockExtHom Ψ ρ₁ ρ₂ e hp a) (f v))
  (hι : ∀ x u, ι (σ₁.outerOp σ₂ x u) = σ.op (leviUnit e x) (ι u))
  (hι₀ : ∀ i b u, σ.op (e.symm (.inr i), e.symm (.inl b)) (ι u) = 0) {Φ : J' → MatterExt Ψ ρ}
  (hΦ : Φ ∈ matterLine Ψ ρ σ)
include hf hΦ

/-- The nonnegative modes of the images of the total currents on the images of the vectors of a homomorphism. -/
private theorem image_prod (x : I × I) (n : ℕ) (u : J' →₀ K) :
    prod (𝕜 := K) (n : ℤ) (blockExtHom Ψ ρ₁ ρ₂ e hp (totalCurrent p Ψ x)) (f (Finsupp.linearCombination K Φ u)) =
      if n = 0 then f (Finsupp.linearCombination K Φ (σ.op x u)) else 0 := by
  obtain ⟨-, h0, h1⟩ := mem_homSpace_iff_linear.mp hΦ
  rw [← hf]
  rcases n with _ | n
  · rw [ite_eq_left rfl]
    exact congrArg f (h0 x u)
  · rw [ite_eq_right (Nat.succ_ne_zero n), Nat.cast_succ]
    exact (congrArg f (h1 x n u)).trans (map_zero f)

include hι₀ in
/-- **The modes `a_ib₍ₙ₎`, `n ≥ 0`, annihilate the vectors `f(Φ(ι(u)))`**, because `a_ib` is the image of the total
current `D_ib` up to a sign. -/
private theorem image_killed (j : I₂ × I₁) (n : ℕ) (u : J₁' × J₂' →₀ K) :
    prod (𝕜 := K) (n : ℤ) (Voa.gen (pairOPE K (pairPar p₁ p₂)) (.inl j) ⊗ₜ[K] vac (𝕜 := K))
      (f (Finsupp.linearCombination K Φ (ι u))) = 0 := by
  have h := image_prod hf hΦ (e.symm (.inr j.1), e.symm (.inl j.2)) n (ι u)
  rw [hι₀, map_zero, map_zero, ite_self, blockExtHom_total, map_smul, LinearMap.smul_apply] at h
  have h2 := congrArg (sg K p₂ j.1 j.1 • ·) h
  simpa only [smul_smul, sg, Parity.koszulSign_mul_self, one_smul, smul_zero] using h2

include hι hι₀ in
/-- **The restriction of a homomorphism is covariant** under the total currents of the first block. -/
private theorem restriction_total₁ (x : I₁ × I₁) (n : ℕ) (u : J₁' × J₂' →₀ K) :
    prod (𝕜 := K) (n : ℤ) ((blockCurrents₁ Ψ ρ₁ ρ₂).X x) (Finsupp.linearCombination K (blockRestriction f ι Φ) u) =
      if n = 0 then Finsupp.linearCombination K (blockRestriction f ι Φ) (σ₁.outerOp σ₂ (.inl x) u) else 0 := by
  have h := congrArg (killPairs (pairPar p₁ p₂)) (image_prod hf hΦ (leviUnit e (.inl x)) n (ι u))
  rw [← hι, apply_ite (killPairs (pairPar p₁ p₂)), map_zero, ← linearCombination_blockRestriction] at h
  rw [← h, linearCombination_blockRestriction]
  obtain ⟨b, c⟩ := x
  rw [leviUnit, Sum.elim_inl, blockExtHom_total₁, map_add, LinearMap.add_apply, map_add, killPairs_prod_inr, map_sum,
    LinearMap.sum_apply, map_sum, Finset.sum_eq_zero fun i _ =>
      (killPairs_normal_of_commute (i, c) (i, b) (fun j n => image_killed hf hι₀ hΦ j n u) n).2, add_zero]
  rfl

include hι hι₀ in
/-- **The restriction of a homomorphism is covariant** under the total currents of the second block. -/
private theorem restriction_total₂ (x : I₂ × I₂) (n : ℕ) (u : J₁' × J₂' →₀ K) :
    prod (𝕜 := K) (n : ℤ) ((blockCurrents₂ Ψ ρ₁ ρ₂).X x) (Finsupp.linearCombination K (blockRestriction f ι Φ) u) =
      if n = 0 then Finsupp.linearCombination K (blockRestriction f ι Φ) (σ₁.outerOp σ₂ (.inr x) u) else 0 := by
  have h := congrArg (killPairs (pairPar p₁ p₂)) (image_prod hf hΦ (leviUnit e (.inr x)) n (ι u))
  rw [← hι, apply_ite (killPairs (pairPar p₁ p₂)), map_zero, ← linearCombination_blockRestriction] at h
  rw [← h, linearCombination_blockRestriction]
  obtain ⟨i, j⟩ := x
  rw [leviUnit, Sum.elim_inr, blockExtHom_total₂, map_sub, LinearMap.sub_apply, map_sub, killPairs_prod_inr, map_sum,
    LinearMap.sum_apply, map_sum, Finset.sum_eq_zero fun b _ => ?_, sub_zero]
  · rfl
  · rw [map_smul, LinearMap.smul_apply, map_smul,
      (killPairs_normal_of_commute (i, b) (j, b) (fun j n => image_killed hf hι₀ hΦ j n u) n).1, smul_zero]

include hι hι₀ in
/-- **The restriction of a homomorphism `σ → V_ρ ⊗ Sb` is a homomorphism from `σ₁ ⊗ σ₂`**, for `f` and `ι` as above: a
family in the tensor product of the matter modules of `ρ₁`, `ρ₂`, covariant under the total currents of both blocks. -/
theorem blockRestriction_mem (hfm : ∀ v ∈ matterModule Ψ ρ, f v ∈ blockModule Ψ ρ₁ ρ₂) :
    blockRestriction f ι Φ ∈ homSpace₂ (blockCurrents₁ Ψ ρ₁ ρ₂) (blockCurrents₂ Ψ ρ₁ ρ₂)
      (tmulSpan (matterModule Ψ ρ₁) (matterModule Ψ ρ₂)) σ₁ σ₂ := by
  have h1 : ∀ i j, blockRestriction f ι Φ (i, j) =
      Finsupp.linearCombination K (blockRestriction f ι Φ) (pair (Finsupp.single i 1) (Finsupp.single j 1)) :=
    fun i j => by rw [pair_single, mul_one, Finsupp.linearCombination_single, one_smul]
  refine mem_homSpace₂_iff.mpr ⟨fun j => killPairs_mem (hfm _ ((mem_homSpace_iff_linear.mp hΦ).1 _)),
    fun x n i j => ?_, fun x n i j => ?_⟩
  · rw [h1, restriction_total₁ hf hι hι₀ hΦ, GlRep.outerOp_inl, GlRep.op_single, one_smul, linearCombination_pair_left]
  · rw [h1, restriction_total₂ hf hι hι₀ hΦ, GlRep.outerOp_inr, GlRep.op_single, one_smul, GlRep.signOp_single,
      ← mul_one (Parity.koszulSign K _ (σ₁.par i)), ← smul_eq_mul, ← Finsupp.smul_single, pair_smul_left, map_smul,
      linearCombination_pair_right, Parity.koszulSign_comm, mul_one]

include hι₀ in
/-- **The restriction is linear over the coset**, for `f` and `ι` as above: `R(c₍ₙ₎Φ) = r(c)₍ₙ₎R(Φ)` for the elements
`c` of the coset, where `r` is the restriction of the elements of the coset to the two blocks. -/
theorem blockRestriction_prod {c : Matter p Ψ} (hc : c ∈ (cornerCoset p Ψ).carrier) (n : ℤ) (j : J₁' × J₂') :
    blockRestriction f ι (fun k => prod (𝕜 := K) n (matterIncl Ψ ρ c) (Φ k)) j =
      prod (𝕜 := K) n (superTensorHom (matterIncl Ψ ρ₁) (matterIncl Ψ ρ₂)
        (restrict (twoMatter_hasOPE p₁ p₂ Ψ) e hp c)) (blockRestriction f ι Φ j) := by
  have h1 : ∀ u, Finsupp.linearCombination K (fun k => prod (𝕜 := K) n (matterIncl Ψ ρ c) (Φ k)) u =
      prod (𝕜 := K) n (matterIncl Ψ ρ c) (Finsupp.linearCombination K Φ u) := fun u =>
    ((prod (𝕜 := K) n (matterIncl Ψ ρ c)).map_finsupp_linearCombination u).symm
  -- the projection along the pairs commutes with the inclusion of the algebras without letters
  have h2 : ∀ t, killPairs (pairPar p₁ p₂) (blockIncl Ψ ρ₁ ρ₂ t) =
      superTensorHom (matterIncl Ψ ρ₁) (matterIncl Ψ ρ₂) (killPairs (pairPar p₁ p₂) t) := fun t => by
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul u v => exact (map_smul (superTensorHom (matterIncl Ψ ρ₁) (matterIncl Ψ ρ₂)).toLinearMap _ v).symm
  -- the image of `c` commutes with the fields `a_ib`
  have h3 : ∀ (j : I₂ × I₁) (n : ℕ), prod (𝕜 := K) (n : ℤ)
      (Voa.gen (pairOPE K (pairPar p₁ p₂)) (.inl j) ⊗ₜ[K] vac (𝕜 := K)) (blockExtHom Ψ ρ₁ ρ₂ e hp c) = 0 :=
    fun j n => by
    have h := congrArg (blockExtHom Ψ ρ₁ ρ₂ e hp) (mem_commutant.mp hc (e.symm (.inr j.1), e.symm (.inl j.2)) n)
    rw [VertexAlgHom.map_prod, blockExtHom_total, map_zero, map_smul, LinearMap.smul_apply] at h
    have h2 := congrArg (sg K p₂ j.1 j.1 • ·) h
    simpa only [smul_smul, sg, Parity.koszulSign_mul_self, one_smul, smul_zero] using h2
  rw [blockRestriction_apply, h1, hf, killPairs_prod _ h3 (fun j n => image_killed hf hι₀ hΦ j n _), blockExtHom]
  exact congrArg (fun a => prod (𝕜 := K) n a _) (h2 _)

include hι₀ in
/-- **The restriction is injective** on the homomorphisms from an irreducible representation `σ`, for irrational `Ψ`. It
is assumed that `ρ₁`, `ρ₂` and `σ` have finite bases, that `f` commutes with the modes of the matter algebra and is
injective on the matter module, that `ι ≠ 0`, and that the `E_ib`, `i ∈ I₂`, `b ∈ I₁`, annihilate the image of `ι`.

*Proof.* The mode `₍₁₎` of the Casimir vector of the total currents acts on the vectors `Φ(v)` by an integer
(`casimirMode_homSpace`). So `π(f(Φ(ι(u)))) = 0` implies `f(Φ(ι(u))) = 0` (`eq_zero_of_killPairs`), and `Φ(ι(u)) = 0`.
The vectors `v` of `σ` with `Φ(v) = 0` form an invariant subspace. It contains the image of `ι`, so it is not zero. -/
theorem blockRestriction_eq_zero (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ) [Finite J₁] [Finite J₂] [Finite J']
    (hf₀ : ∀ v ∈ matterModule Ψ ρ, f v = 0 → v = 0) (hσ : σ.IsIrreducible) {u : J₁' × J₂' →₀ K} (hu : ι u ≠ 0)
    (h0 : blockRestriction f ι Φ = 0) : Φ = 0 := by
  obtain ⟨c, hc⟩ := hσ.exists_casimir
  obtain ⟨hN, hz, -⟩ := mem_homSpace_iff_linear.mp hΦ
  have h1 : Finsupp.linearCombination K Φ (ι u) = 0 := by
    refine hf₀ _ (hN _) (eq_zero_of_killPairs Ψ ρ₁ ρ₂ e hp hΨ (c := c) (fun j n => image_killed hf hι₀ hΦ j n u) ?_ ?_)
    · have h2 : prod (𝕜 := K) 1 (matterIncl Ψ ρ (casimirVector K p (totalCurrent p Ψ)))
          (Finsupp.linearCombination K Φ (ι u)) = (c : K) • Finsupp.linearCombination K Φ (ι u) := by
        rw [map_casimirVector]
        exact (casimirMode_homSpace hΦ (ι u)).trans (by rw [hc, map_smul])
      rw [← hf, h2, map_smul]
    · rw [← linearCombination_blockRestriction, h0]
      exact Finset.sum_eq_zero fun _ _ => smul_zero _
  -- the vectors of `σ` with the image zero
  rcases hσ.2 (LinearMap.ker (Finsupp.linearCombination K Φ)) (fun x v hv => by
      rw [LinearMap.mem_ker] at hv ⊢
      rw [← hz, hv, map_zero]) with h | h
  · exact absurd ((Submodule.mem_bot K).mp (h ▸ LinearMap.mem_ker.mpr h1 : ι u ∈ (⊥ : Submodule K (J' →₀ K)))) hu
  · funext j
    have h2 : Finsupp.single j (1 : K) ∈ LinearMap.ker (Finsupp.linearCombination K Φ) := h ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, Finsupp.linearCombination_single, one_smul] at h2
    exact h2

end Restriction

/-! ### The theorem for the line spaces -/

section Lines

variable {K : Type*} [Field K] [Algebra ℚ K] {I I₁ I₂ J J₁ J₂ J' J₁' J₂' : Type*} [Fintype I] [DecidableEq I]
  [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] {p : I → Parity} {p₁ : I₁ → Parity} {p₂ : I₂ → Parity}
  {Ψ : K} {ρ : GlRep K p J} {ρ₁ : GlRep K p₁ J₁} {ρ₂ : GlRep K p₂ J₂} {σ : GlRep K p J'} {σ₁ : GlRep K p₁ J₁'}
  {σ₂ : GlRep K p₂ J₂'} {e : I ≃ I₁ ⊕ I₂}

/-- **The restriction of the homomorphisms to two blocks.** Let `ρ₁`, `ρ₂` and `σ₁`, `σ₂` be the representations of the
blocks that belong to the representations `ρ` and `σ` of `𝔤𝔩(I)`, all with finite bases. For irrational `Ψ` there is a
linear map `R` that maps the homomorphisms from `σ` to the matter module of `ρ` injectively to the homomorphisms from
`σ₁ ⊗ σ₂` to the tensor product of the matter modules of `ρ₁` and `ρ₂`. It is linear over the coset:
`R(c₍ₙ₎Φ) = r(c)₍ₙ₎R(Φ)`, where `r` is the restriction of the elements of the coset to the two blocks. -/
theorem exists_blockRestriction [Finite J] [Finite J₁] [Finite J₂] [Finite J'] [Finite J₁'] [Finite J₂']
    (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ) (hp : ∀ a, p a = Sum.elim p₁ p₂ (e a)) (hρ : ρ.IsBlockPair e ρ₁ ρ₂)
    (hσ : σ.IsBlockPair e σ₁ σ₂) :
    ∃ R : (J' → MatterExt Ψ ρ) →ₗ[K] (J₁' × J₂' → MatterExt Ψ ρ₁ ⊗[K] MatterExt Ψ ρ₂),
      ∀ Φ ∈ matterLine Ψ ρ σ, R Φ ∈ homSpace₂ (blockCurrents₁ Ψ ρ₁ ρ₂) (blockCurrents₂ Ψ ρ₁ ρ₂)
          (tmulSpan (matterModule Ψ ρ₁) (matterModule Ψ ρ₂)) σ₁ σ₂ ∧ (R Φ = 0 → Φ = 0) ∧
        ∀ c ∈ (cornerCoset p Ψ).carrier, ∀ (n : ℤ) j,
          R (fun k => prod (𝕜 := K) n (matterIncl Ψ ρ c) (Φ k)) j =
            prod (𝕜 := K) n (superTensorHom (matterIncl Ψ ρ₁) (matterIncl Ψ ρ₂)
              (restrict (twoMatter_hasOPE p₁ p₂ Ψ) e hp c)) (R Φ j) := by
  have : CharZero K := algebraRat.charZero K
  obtain ⟨f, hf, hfm, hf₀⟩ := exists_blockLift (Ψ := Ψ) (ρ₁ := ρ₁) (ρ₂ := ρ₂) e hp hρ
  obtain ⟨ι, hι, hι₁, hι₀⟩ := hσ.exists_incl hp
  obtain ⟨j₁⟩ := hσ.irreducible₁.1
  obtain ⟨j₂⟩ := hσ.irreducible₂.1
  have hu : ι (Finsupp.single (j₁, j₂) 1) ≠ 0 := fun h =>
    one_ne_zero (Finsupp.single_eq_zero.mp (hι (h.trans (map_zero ι).symm)))
  exact ⟨blockRestriction f ι, fun Φ hΦ => ⟨blockRestriction_mem hf hι₁ hι₀ hΦ hfm,
    blockRestriction_eq_zero hf hι₀ hΦ hΨ (hf₀ inferInstance hΨ) hσ.irreducible hu,
    fun c hc n j => blockRestriction_prod hf hι₀ hΦ hc n j⟩⟩

variable {ψ₁ ψ₂ : K} {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) (ψ₁ + ψ₂)) (cornerCoset p Ψ).carrier}
  {φ₁ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ₁) (cornerCoset p₁ Ψ).carrier}
  {φ₂ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ₂) (cornerCoset p₂ Ψ).carrier}

/-- **The restriction of the coset and the coproduct of `W_{1+∞}`.** Let `φ`, `φ₁`, `φ₂` be the homomorphisms from
`W_{1+∞}` to the cosets for `𝔤𝔩(I)`, `𝔤𝔩(I₁)`, `𝔤𝔩(I₂)` that map `J`, `T`, `V` to the explicit fields. Then the
restriction of `φ(c)` to the two blocks is `(φ₁ ⊗ φ₂)Δ(c)`, where `Δ` is the coproduct of `W_{1+∞}`. -/
theorem restrict_cosetHom (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1) (hp : ∀ a, p a = Sum.elim p₁ p₂ (e a)) (hφ : IsCosetHom φ)
    (hφ₁ : IsCosetHom φ₁) (hφ₂ : IsCosetHom φ₂) (hψ₁ : ψ₁ = -(sdim K p₁) / (Ψ * (Ψ - 1)))
    (hψ₂ : ψ₂ = -(sdim K p₂) / (Ψ * (Ψ - 1))) (c : W1Inf K 1 (-Ψ) (ψ₁ + ψ₂)) :
    restrict (twoMatter_hasOPE p₁ p₂ Ψ) e hp (φ c).1 = superTensorHom ((cornerCoset p₁ Ψ).valHom.comp φ₁)
      ((cornerCoset p₂ Ψ).valHom.comp φ₂) (W1Inf.coprod 1 (-Ψ) ψ₁ ψ₂ c) := by
  subst hψ₁ hψ₂
  have hs : sigma₃ (1 : K) (-Ψ) = -(Ψ * (Ψ - 1)) := by unfold sigma₃ eps₃; ring
  obtain ⟨hJ, hT, hV⟩ := hφ
  have ej₁ : ((cornerCoset p₁ Ψ).valHom.comp φ₁) (W1Inf.J 1 (-Ψ) _) = cosetJ p₁ Ψ := congrArg Subtype.val hφ₁.1
  have et₁ : ((cornerCoset p₁ Ψ).valHom.comp φ₁) (W1Inf.stress 1 (-Ψ) _) = cosetT p₁ Ψ := congrArg Subtype.val hφ₁.2.1
  have ev₁ : ((cornerCoset p₁ Ψ).valHom.comp φ₁) (W1Inf.spin3 1 (-Ψ) _) = cosetV p₁ Ψ := congrArg Subtype.val hφ₁.2.2
  have ej₂ : ((cornerCoset p₂ Ψ).valHom.comp φ₂) (W1Inf.J 1 (-Ψ) _) = cosetJ p₂ Ψ := congrArg Subtype.val hφ₂.1
  have et₂ : ((cornerCoset p₂ Ψ).valHom.comp φ₂) (W1Inf.stress 1 (-Ψ) _) = cosetT p₂ Ψ := congrArg Subtype.val hφ₂.2.1
  have ev₂ : ((cornerCoset p₂ Ψ).valHom.comp φ₂) (W1Inf.spin3 1 (-Ψ) _) = cosetV p₂ Ψ := congrArg Subtype.val hφ₂.2.2
  refine DFunLike.congr_fun (W1Inf.hom_ext_lowSpin (f := (restrictHom (twoMatter_hasOPE p₁ p₂ Ψ) e hp).comp φ)
    (g := (superTensorHom ((cornerCoset p₁ Ψ).valHom.comp φ₁) ((cornerCoset p₂ Ψ).valHom.comp φ₂)).comp
      (W1Inf.coprod 1 (-Ψ) _ _)) fun i => ?_) c
  fin_cases i
  · refine (congrArg (fun z : (cornerCoset p Ψ).carrier => restrict (twoMatter_hasOPE p₁ p₂ Ψ) e hp z.1) hJ).trans ?_
    refine (restrict_J e hp).trans ((superTensorHom_coprod_J _ _).trans ?_).symm
    rw [ej₁, ej₂]
  · refine (congrArg (fun z : (cornerCoset p Ψ).carrier => restrict (twoMatter_hasOPE p₁ p₂ Ψ) e hp z.1) hT).trans ?_
    refine (restrict_T e hp h0 h1).trans ((superTensorHom_coprod_stress _ _).trans ?_).symm
    rw [ej₁, ej₂, et₁, et₂, hs]
  · refine (congrArg (fun z : (cornerCoset p Ψ).carrier => restrict (twoMatter_hasOPE p₁ p₂ Ψ) e hp z.1) hV).trans ?_
    refine (restrict_V e hp h0 h1).trans ((superTensorHom_coprod_spin3 _ _).trans ?_).symm
    rw [ej₁, ej₂, et₁, et₂, ev₁, ev₂, hs]

/-- **The restriction of the line spaces for `N = M` to two blocks.** Let the set of indices `I` be the union of two
blocks `I₁` and `I₂`. Let `ρ₁`, `ρ₂` and `σ₁`, `σ₂` be the representations of `𝔤𝔩(I₁)`, `𝔤𝔩(I₂)` that belong to the
representations `ρ` and `σ` of `𝔤𝔩(I)`, all with finite bases. For irrational `Ψ` there is an injective homomorphism of
modules over `W_{1+∞}` from the line space of `(ρ, σ)` to the tensor product of the line spaces of `(ρ₁, σ₁)` and
`(ρ₂, σ₂)`. The algebra `W_{1+∞}` acts on the line spaces through the homomorphisms `φ`, `φ₁`, `φ₂` to the cosets that
map `J`, `T`, `V` to the explicit fields, and on the tensor product through the coproduct. The level of a factor is
`ψᵢ = -dᵢ/(Ψ(Ψ-1))` for the superdimension `dᵢ` of the block. -/
theorem exists_matterLine_blocks [Finite J] [Finite J₁] [Finite J₂] [Finite J'] [Finite J₁'] [Finite J₂']
    (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ) (hp : ∀ a, p a = Sum.elim p₁ p₂ (e a)) (hρ : ρ.IsBlockPair e ρ₁ ρ₂)
    (hσ : σ.IsBlockPair e σ₁ σ₂) (hφ : IsCosetHom φ) (hφ₁ : IsCosetHom φ₁) (hφ₂ : IsCosetHom φ₂)
    (hψ₁ : ψ₁ = -(sdim K p₁) / (Ψ * (Ψ - 1))) (hψ₂ : ψ₂ = -(sdim K p₂) / (Ψ * (Ψ - 1))) :
    letI := matterLineAct ρ σ φ
    letI := matterLineAct ρ₁ σ₁ φ₁
    letI := matterLineAct ρ₂ σ₂ φ₂
    letI := W1Inf.tensorModule 1 (-Ψ) ψ₁ ψ₂ (matterLine Ψ ρ₁ σ₁) (matterLine Ψ ρ₂ σ₂)
    ∃ g : matterLine Ψ ρ σ →ₗ[K] matterLine Ψ ρ₁ σ₁ ⊗[K] matterLine Ψ ρ₂ σ₂, Function.Injective g ∧
      VertexModule.IsHom K (W1Inf K 1 (-Ψ) (ψ₁ + ψ₂)) (M' := matterLine Ψ ρ₁ σ₁ ⊗[K] matterLine Ψ ρ₂ σ₂) g := by
  have : CharZero K := algebraRat.charZero K
  let := matterLineAct ρ σ φ
  obtain ⟨R, hR⟩ := exists_blockRestriction hΨ hp hρ hσ
  obtain ⟨c, hc⟩ := exists_matterLine_parity (Ψ := Ψ) hρ.irreducible₁.isBalanced hσ.irreducible₁.isBalanced
  let R' := R.restrict (p := matterLine Ψ ρ σ) (q := homSpace₂ (blockCurrents₁ Ψ ρ₁ ρ₂) (blockCurrents₂ Ψ ρ₁ ρ₂)
    (tmulSpan (matterModule Ψ ρ₁) (matterModule Ψ ρ₂)) σ₁ σ₂) fun Φ hΦ => (hR Φ hΦ).1
  have hR' : Function.Injective R' := (injective_iff_map_eq_zero _).mpr fun Φ h =>
    Subtype.ext ((hR Φ.1 Φ.2).2.1 (congrArg Subtype.val h))
  refine ⟨(homTensorEquiv hc).symm.toLinearMap ∘ₗ R', (homTensorEquiv hc).symm.injective.comp hR',
    isHom_homTensorEquiv_symm_comp _ _ (matterIncl_commute ρ₁ φ₁) (matterIncl_commute ρ₂ φ₂)
      (fun _ => matterIncl_mem_stab Ψ ρ₁ _) (fun _ => matterIncl_mem_stab Ψ ρ₂ _) hc (W1Inf.coprod 1 (-Ψ) ψ₁ ψ₂) R'
        fun n a Φ j => ?_⟩
  refine ((hR Φ.1 Φ.2).2.2 (φ a).1 (φ a).2 n j).trans (congrArg (fun x => prod (𝕜 := K) n x (R Φ.1 j)) ?_)
  rw [restrict_cosetHom (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) hp hφ hφ₁ hφ₂ hψ₁ hψ₂]
  -- the composition of two tensor products of homomorphisms
  generalize W1Inf.coprod 1 (-Ψ) ψ₁ ψ₂ a = t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => rfl

/-- **The restriction of the line spaces for `N = M` to two blocks, for representations given by Young diagrams.** Let
`N₁` and `L₁` be the numbers of the even and odd indices of the first block. Let `ρ` and `σ` have the contravariant
types `l` and `m`. Let the types of the representations `ρ₁`, `σ₁` of `𝔤𝔩(I₁)` be the parts of `l` and `m` that consist
of the cells with row `< N₁` or column `< L₁`, and let the types of the representations `ρ₂`, `σ₂` of `𝔤𝔩(I₂)` be the
parts that consist of the other cells, moved by `-(N₁, L₁)`. Then for irrational `Ψ` there is an injective homomorphism
of modules over `W_{1+∞}` from the line space of `(ρ, σ)` to the tensor product of the line spaces of `(ρ₁, σ₁)` and
`(ρ₂, σ₂)`. The actions of `W_{1+∞}` are those of `exists_matterLine_blocks`. -/
theorem exists_matterLine_blocks_of_isContravariant [Finite J] [Finite J₁] [Finite J₂] [Finite J'] [Finite J₁']
    [Finite J₂'] (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ) (hp : ∀ a, p a = Sum.elim p₁ p₂ (e a)) {l m : YoungDiagram}
    (hρ : ρ.IsContravariant l) (hρ₁ : ρ₁.IsContravariant (outerPart l (evenCount p₁) (oddCount p₁)))
    (hρ₂ : ρ₂.IsContravariant (innerPart l (evenCount p₁) (oddCount p₁))) (hσ : σ.IsContravariant m)
    (hσ₁ : σ₁.IsContravariant (outerPart m (evenCount p₁) (oddCount p₁)))
    (hσ₂ : σ₂.IsContravariant (innerPart m (evenCount p₁) (oddCount p₁))) (hφ : IsCosetHom φ) (hφ₁ : IsCosetHom φ₁)
    (hφ₂ : IsCosetHom φ₂) (hψ₁ : ψ₁ = -(sdim K p₁) / (Ψ * (Ψ - 1))) (hψ₂ : ψ₂ = -(sdim K p₂) / (Ψ * (Ψ - 1))) :
    letI := matterLineAct ρ σ φ
    letI := matterLineAct ρ₁ σ₁ φ₁
    letI := matterLineAct ρ₂ σ₂ φ₂
    letI := W1Inf.tensorModule 1 (-Ψ) ψ₁ ψ₂ (matterLine Ψ ρ₁ σ₁) (matterLine Ψ ρ₂ σ₂)
    ∃ g : matterLine Ψ ρ σ →ₗ[K] matterLine Ψ ρ₁ σ₁ ⊗[K] matterLine Ψ ρ₂ σ₂, Function.Injective g ∧
      VertexModule.IsHom K (W1Inf K 1 (-Ψ) (ψ₁ + ψ₂)) (M' := matterLine Ψ ρ₁ σ₁ ⊗[K] matterLine Ψ ρ₂ σ₂) g :=
  have : CharZero K := algebraRat.charZero K
  exists_matterLine_blocks hΨ hp (hρ.isBlockPair hp hρ₁ hρ₂) (hσ.isBlockPair hp hσ₁ hσ₂) hφ hφ₁ hφ₂ hψ₁ hψ₂

end Lines

end W1Infinity.BRST
