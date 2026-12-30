module

public import W1Infinity.BRST.LineOperators.Blocks.BlockLetters
public import W1Infinity.BRST.LineOperators.Blocks.TwoCurrents

import W1Infinity.BRST.LineOperators.Blocks.BlockCasimir
import W1Infinity.BRST.LineOperators.Blocks.EnergyProjections
import W1Infinity.BRST.LineOperators.Blocks.TensorGraded
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The projection along the free pairs is injective on eigenvectors of the Casimir vector

Let the set of indices `I` be the union of two blocks `I₁`, `I₂`, and let `r` be the free field realization of the
matter algebra of `𝔤𝔩(I)` in the algebra of the free pairs `a_ib`, `s_bi` and of the matter algebras of the blocks. Let
`Ψ` be irrational, and let `ρ₁`, `ρ₂` be representations of `𝔤𝔩(I₁)`, `𝔤𝔩(I₂)` with finite bases.

* `blockCurrents₁`, `blockCurrents₂`: the total currents of the two blocks in the tensor product of the matter algebras
  with the letters of `ρ₁` and `ρ₂`.
* `eq_zero_of_killPairs`: let `t` be a vector in the tensor product of the free pairs and of this algebra. Suppose that
  `t` is annihilated by the modes `a_ib₍ₙ₎`, `n ≥ 0`, and that `t` is an eigenvector of the mode `r(C(D))₍₁₎` with an
  integral eigenvalue, where `C(D)` is the normal ordered Casimir vector of the total currents of `𝔤𝔩(I)`. If the
  projection along the free pairs annihilates `t`, then `t = 0`.

*Proof.* Let `E_X` be twice the conformal weight for which `a_ib` has the weight one, `s_bi` the weight zero, and the
elements of the matter algebras of the blocks the weight zero. By `blockHom_casimir`

    r(C(D))₍₁₎ = C₁ + C₂ - d₂ tr₁ + d₁ tr₂ + (Ψ-1) E_X + 2 N,      N = ∑ (-1)^{|i|+|b|} (a_ib y¹_b x²_i)₍₁₎,

where `d₁`, `d₂` are the superdimensions of the blocks, and `C₁`, `C₂`, `tr₁`, `tr₂` are the operators of
`TwoCurrents` for the total currents of the two blocks, which have the level `Ψ - 1` (`blockCasimir_mode`). On vectors
that are annihilated by the modes `a_ib₍ₙ₎`, `n ≥ 0`, the operator `N` raises the energy `E_X`. Let `t ≠ 0`, and let
`t_m` be the component of `t` with the smallest energy `m`. Then `t_m` is an eigenvector of `C₁ + C₂ - d₂ tr₁ + d₁ tr₂`
with the eigenvalue `c - m(Ψ-1)`, where `c` is an integer. By `twoCasimir_eq_zero` this is possible only for `m = 0`.
The component of the energy zero is `|0⟩ ⊗ π(t)`, where `π` is the projection along the free pairs. So `π(t) ≠ 0`.

The vector `t` itself is not equal to `|0⟩ ⊗ π(t)` in general, because of the operator `N`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open VertexAlgebraTools VertexSuperAlgebra LinearOPE MatterFields FreePairs W1Infinity.BRST.Restriction
open GeneralLinear (glForm)
open Module.End (eigenspace mem_eigenspace_iff)
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K] {I I₁ I₂ J₁ J₂ : Type*} [Fintype I] [DecidableEq I] [Fintype I₁]
  [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] {p : I → Parity} {p₁ : I₁ → Parity} {p₂ : I₂ → Parity} (Ψ : K)
  (ρ₁ : GlRep K p₁ J₁) (ρ₂ : GlRep K p₂ J₂)

/-! ### The image of the Casimir vector -/

/-- **The total currents of the first block** in the tensor product of the two matter algebras with letters. -/
def blockCurrents₁ : AffineCurrents (glForm K p₁ (Ψ - 1 - sdim K p₁) 1) (MatterExt Ψ ρ₁ ⊗[K] MatterExt Ψ ρ₂) :=
  (matterExtCurrents Ψ ρ₁).map (VertexAlgebraTools.tensorInlHom (𝕜 := K) (W := MatterExt Ψ ρ₂))

/-- **The total currents of the second block** in the tensor product of the two matter algebras with letters. -/
def blockCurrents₂ : AffineCurrents (glForm K p₂ (Ψ - 1 - sdim K p₂) 1) (MatterExt Ψ ρ₁ ⊗[K] MatterExt Ψ ρ₂) :=
  (matterExtCurrents Ψ ρ₂).map (VertexAlgebraTools.tensorInrHom (𝕜 := K) (V := MatterExt Ψ ρ₁))

/-- The product `y¹_b x²_i` in the tensor product of the two matter algebras with letters. -/
private def blockCross (i : I₂) (b : I₁) : MatterExt Ψ ρ₁ ⊗[K] MatterExt Ψ ρ₂ :=
  superTensorHom (matterIncl Ψ ρ₁) (matterIncl Ψ ρ₂) (prod (𝕜 := K) (-1) (twoMatter p₁ p₂ Ψ (.inl (.inr (.inr b))))
    (twoMatter p₁ p₂ Ψ (.inr (.inr (.inl i)))))

/-- This vector is homogeneous. -/
private theorem blockCross_homog (i : I₂) (b : I₁) :
    proj (𝕜 := K) (p₁ b + p₂ i) (blockCross Ψ ρ₁ ρ₂ i b) = blockCross Ψ ρ₁ ρ₂ i b := by
  have h := twoMatter_hasOPE p₁ p₂ Ψ
  rw [blockCross, ← VertexAlgHom.map_proj]
  exact congrArg _ (isHomog_prod (-1) (h.homog (.inl (.inr (.inr b)))) (h.homog (.inr (.inr (.inl i)))))

variable (e : I ≃ I₁ ⊕ I₂) (hp : ∀ a, p a = Sum.elim p₁ p₂ (e a))

/-- **The image of the Casimir vector of the total currents** in the algebra with letters. -/
private theorem blockExtHom_casimir : blockExtHom Ψ ρ₁ ρ₂ e hp (casimirVector K p (totalCurrent p Ψ)) =
    vac (𝕜 := K) ⊗ₜ[K] (casimirVector K p₁ (blockCurrents₁ Ψ ρ₁ ρ₂).X + casimirVector K p₂ (blockCurrents₂ Ψ ρ₁ ρ₂).X) +
      (2 * (Ψ - 1)) • pairStressX K (pairPar p₁ p₂) (Voa.gen (pairOPE K (pairPar p₁ p₂))) ⊗ₜ[K] vac (𝕜 := K) +
      (2 : K) • ∑ i, ∑ b, (sg K p₂ i i * sg K p₁ b b) • Voa.gen (pairOPE K (pairPar p₁ p₂)) (.inl (i, b)) ⊗ₜ[K]
        blockCross Ψ ρ₁ ρ₂ i b +
      vac (𝕜 := K) ⊗ₜ[K] T (𝕜 := K) (sdim K p₂ • ∑ b, (blockCurrents₁ Ψ ρ₁ ρ₂).X (b, b) -
        sdim K p₁ • ∑ i, (blockCurrents₂ Ψ ρ₁ ρ₂).X (i, i)) := by
  -- the values of the inclusion on pure tensors
  have h0 : ∀ u c, blockIncl Ψ ρ₁ ρ₂ (u ⊗ₜ c) = u ⊗ₜ superTensorHom (matterIncl Ψ ρ₁) (matterIncl Ψ ρ₂) c :=
    fun _ _ => rfl
  have h1 : ∀ b c, superTensorHom (matterIncl Ψ ρ₁) (matterIncl Ψ ρ₂) (blockTotal₁ K (twoMatter p₁ p₂ Ψ) b c) =
      (blockCurrents₁ Ψ ρ₁ ρ₂).X (b, c) := fun b c => by
    rw [blockTotal₁_twoMatter, superTensorHom_tmul, VertexAlgHom.map_vac]
    rfl
  have h2 : ∀ i j, superTensorHom (matterIncl Ψ ρ₁) (matterIncl Ψ ρ₂) (blockTotal₂ K (twoMatter p₁ p₂ Ψ) i j) =
      (blockCurrents₂ Ψ ρ₁ ρ₂).X (i, j) := fun i j => by
    rw [blockTotal₂_twoMatter, superTensorHom_tmul, VertexAlgHom.map_vac]
    rfl
  change blockIncl Ψ ρ₁ ρ₂ (blockHom (twoMatter_hasOPE p₁ p₂ Ψ) e hp _) = _
  rw [blockHom_casimir]
  simp only [map_add, map_sub, map_smul, map_sum, h0, map_casimirVector, h1, h2, VertexAlgHom.map_vac,
    VertexAlgHom.map_T, TensorProduct.tmul_add, TensorProduct.tmul_sub, TensorProduct.tmul_smul, TensorProduct.tmul_sum]
  rfl

/-! ### The mode of the Casimir vector -/

omit [Algebra ℚ K] [DecidableEq I] in
/-- The superdimension is an integer. -/
private theorem exists_sdim_eq (p : I → Parity) : ∃ d : ℤ, sdim K p = d :=
  ⟨(evenCount p : ℤ) - oddCount p, by rw [sdim_eq]; push_cast; rfl⟩

/-- The diagonal currents are even. -/
private theorem trace_even {A : Type*} [AddCommGroup A] [Module K A] [VertexSuperAlgebra K A]
    {κ : VertexAlgebraTools.InvariantForm (GeneralLinear.gl K p)} (X : AffineCurrents κ A) :
    proj (𝕜 := K) Parity.even (∑ i, X.X (i, i)) = ∑ i, X.X (i, i) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := X.par (i, i)
  rwa [show (GeneralLinear.gl K p).par (i, i) = Parity.even from Parity.add_self _] at h

omit [Fintype I] [DecidableEq I] in
/-- The mode `₍₁₎` of a vector `1 ⊗ w + 2c (s ⊗ 1) + 1 ⊗ ∂z`, where `w` and `z` are even and `2 s₍₁₎` is the operator
`E`. -/
private theorem mode_split {V W : Type*} [AddCommGroup V] [Module K V] [VertexSuperAlgebra K V] [AddCommGroup W]
    [Module K W] [VertexSuperAlgebra K W] {E : Module.End K V} {s : V} (hs : ∀ v, (2 : K) • prod (𝕜 := K) 1 s v = E v)
    {w z : W} (hw : proj (𝕜 := K) Parity.even w = w) (hz : proj (𝕜 := K) Parity.even z = z) (c : K) (t : V ⊗[K] W) :
    prod (𝕜 := K) 1 (vac (𝕜 := K) ⊗ₜ[K] w) t + (2 * c) • prod (𝕜 := K) 1 (s ⊗ₜ[K] vac (𝕜 := K)) t +
      prod (𝕜 := K) 1 (vac (𝕜 := K) ⊗ₜ[K] T (𝕜 := K) z) t =
        (prod (𝕜 := K) 1 w - prod (𝕜 := K) 0 z : Module.End K W).lTensor V t +
          c • tensorSum E (0 : Module.End K W) t := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add]
    linear_combination (norm := module) hx + hy
  | tmul v u =>
    rw [VertexAlgebraTools.tensor_prod_vac_left_even_tmul 1 hw, VertexAlgebraTools.tensor_prod_vac_right_tmul,
      VertexAlgebraTools.tensor_prod_vac_left_even_tmul 1 (by rw [proj_T, hz]), LinearMap.lTensor_tmul, tensorSum_tmul,
      LinearMap.zero_apply, TensorProduct.tmul_zero, add_zero, ← hs, prod_T_left, Int.cast_one, sub_self,
      LinearMap.sub_apply, TensorProduct.tmul_sub, neg_one_smul, TensorProduct.tmul_neg, ← TensorProduct.smul_tmul',
      smul_smul]
    module

/-- **The mode `₍₁₎` of the image of the Casimir vector.** It is the sum of the operator `C₁ + C₂ - d₂ tr₁ + d₁ tr₂` of
the two blocks, of `(Ψ-1) E_X`, where `E_X` is the energy for the weights one of `a_ib` and zero of `s_bi`, and of the
operators `2 (-1)^{|i|+|b|} (a_ib y¹_b x²_i)₍₁₎`. -/
private theorem blockCasimir_mode {d₁ d₂ : ℤ} (hd₁ : sdim K p₁ = d₁) (hd₂ : sdim K p₂ = d₂) (t : BlockExt Ψ ρ₁ ρ₂) :
    prod (𝕜 := K) 1 (blockExtHom Ψ ρ₁ ρ₂ e hp (casimirVector K p (totalCurrent p Ψ))) t =
      (twoCasimir (blockCurrents₁ Ψ ρ₁ ρ₂) (blockCurrents₂ Ψ ρ₁ ρ₂) (-d₂) d₁).lTensor (FreePairs K (pairPar p₁ p₂)) t +
        (Ψ - 1) • tensorSum (pairWeightX K (pairPar p₁ p₂)).energy
          (0 : Module.End K (MatterExt Ψ ρ₁ ⊗[K] MatterExt Ψ ρ₂)) t +
        (2 : K) • ∑ i, ∑ b, (sg K p₂ i i * sg K p₁ b b) • prod (𝕜 := K) 1
          (Voa.gen (pairOPE K (pairPar p₁ p₂)) (.inl (i, b)) ⊗ₜ[K] blockCross Ψ ρ₁ ρ₂ i b) t := by
  have h1 : proj (𝕜 := K) Parity.even (casimirVector K p₁ (blockCurrents₁ Ψ ρ₁ ρ₂).X +
      casimirVector K p₂ (blockCurrents₂ Ψ ρ₁ ρ₂).X) = casimirVector K p₁ (blockCurrents₁ Ψ ρ₁ ρ₂).X +
        casimirVector K p₂ (blockCurrents₂ Ψ ρ₁ ρ₂).X := by rw [map_add, casimirVector_even, casimirVector_even]
  have h2 : proj (𝕜 := K) Parity.even (sdim K p₂ • ∑ b, (blockCurrents₁ Ψ ρ₁ ρ₂).X (b, b) -
      sdim K p₁ • ∑ i, (blockCurrents₂ Ψ ρ₁ ρ₂).X (i, i)) = sdim K p₂ • ∑ b, (blockCurrents₁ Ψ ρ₁ ρ₂).X (b, b) -
        sdim K p₁ • ∑ i, (blockCurrents₂ Ψ ρ₁ ρ₂).X (i, i) := by
    rw [map_sub, map_smul, map_smul, trace_even, trace_even]
  have h3 : twoCasimir (blockCurrents₁ Ψ ρ₁ ρ₂) (blockCurrents₂ Ψ ρ₁ ρ₂) (-d₂) d₁ =
      prod (𝕜 := K) 1 (casimirVector K p₁ (blockCurrents₁ Ψ ρ₁ ρ₂).X + casimirVector K p₂ (blockCurrents₂ Ψ ρ₁ ρ₂).X) -
        prod (𝕜 := K) 0 (sdim K p₂ • ∑ b, (blockCurrents₁ Ψ ρ₁ ρ₂).X (b, b) -
          sdim K p₁ • ∑ i, (blockCurrents₂ Ψ ρ₁ ρ₂).X (i, i)) := by
    rw [twoCasimir, traceMode, traceMode, casimirMode, casimirMode, Int.cast_neg, ← hd₁, ← hd₂]
    simp only [map_add, map_sub, map_smul, map_sum]
    module
  rw [h3, ← mode_split (two_pairStressX_one K (pairPar p₁ p₂)) h1 h2 (Ψ - 1) t, blockExtHom_casimir]
  simp only [map_add, map_smul, map_sum, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply]
  abel

/-! ### The component with the smallest energy -/

section Slices

variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

variable {E : Module.End K V} (h : ⨆ n : ℕ, eigenspace (tensorSum E (0 : Module.End K W)) (n : K) = ⊤)

omit [Algebra ℚ K] in
/-- The components of a vector for the energy `E ⊗ 1` commute with the operators on the second factor. -/
private theorem energyProj_lTensor [CharZero K] (D : Module.End K W) (m : ℕ) (t : V ⊗[K] W) :
    energyProj h m (D.lTensor V t) = D.lTensor V (energyProj h m t) := by
  refine energyProj_comm h h (d := 0) (fun v => ?_) (by ring) t
  rw [Int.cast_zero, zero_smul, add_zero]
  induction v using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul u w =>
    rw [LinearMap.lTensor_tmul, tensorSum_tmul, tensorSum_tmul, LinearMap.zero_apply, LinearMap.zero_apply,
      TensorProduct.tmul_zero, add_zero, add_zero, LinearMap.lTensor_tmul]

variable [VertexSuperAlgebra K V] [VertexSuperAlgebra K W] (hE : IsEnergy E) {a : V} {r r' : Parity} {w : W}
  (har : proj (𝕜 := K) r a = a) (haE : E a = (2 : K) • a) (hw : proj (𝕜 := K) r' w = w) {t : V ⊗[K] W}
  (ht : ∀ n : ℕ, prod (𝕜 := K) (n : ℤ) (a ⊗ₜ[K] vac (𝕜 := K)) t = 0) {m : ℕ}
include hE haE

/-- The modes of a vector `a ⊗ 1` of the energy two change the energy by `-2n`. -/
private theorem energy_inl (n : ℤ) (v : V ⊗[K] W) :
    tensorSum E (0 : Module.End K W) (prod (𝕜 := K) n (a ⊗ₜ[K] vac (𝕜 := K)) v) =
      prod (𝕜 := K) n (a ⊗ₜ[K] vac (𝕜 := K)) (tensorSum E (0 : Module.End K W) v) +
        ((-(2 * n) : ℤ) : K) • prod (𝕜 := K) n (a ⊗ₜ[K] vac (𝕜 := K)) v := by
  rw [tensorSum_prod_inl hE, haE, ← TensorProduct.smul_tmul', map_smul, LinearMap.smul_apply]
  push_cast
  module

include har hw ht in
/-- Let the modes `a₍ₙ₎`, `n ≥ 0`, annihilate `t`, and let the components of `t` of the energies smaller than `m`
vanish. Then the component of the energy `m` of `(a ⊗ w)₍₁₎t` vanishes. -/
private theorem energyProj_cross [CharZero K] (hm : ∀ k < m, energyProj h k t = 0) :
    energyProj h m (prod (𝕜 := K) 1 (a ⊗ₜ[K] w) t) = 0 := by
  have har' : proj (𝕜 := K) r (a ⊗ₜ[K] vac (𝕜 := K) (V := W)) = a ⊗ₜ[K] vac (𝕜 := K) := by
    have h1 := VertexAlgHom.map_proj (VertexAlgebraTools.tensorInlHom (𝕜 := K) (V := V) (W := W)) r a
    rw [har] at h1
    exact h1.symm
  have hw' : proj (𝕜 := K) r' (vac (𝕜 := K) (V := V) ⊗ₜ[K] w) = vac (𝕜 := K) ⊗ₜ[K] w := by
    have h1 := VertexAlgHom.map_proj (VertexAlgebraTools.tensorInrHom (𝕜 := K) (V := V) (W := W)) r' w
    rw [hw] at h1
    exact h1.symm
  have h1 : a ⊗ₜ[K] w = prod (𝕜 := K) (-1) (a ⊗ₜ[K] vac (𝕜 := K)) (vac (𝕜 := K) ⊗ₜ[K] w) := by
    rw [VertexAlgebraTools.tensor_prod_vac_right_tmul, prod_vac_neg_one]
  obtain ⟨N, hN⟩ := truncation_nat (𝕜 := K) (vac (𝕜 := K) (V := V) ⊗ₜ[K] w) t 1
  rw [h1, borcherds_normal_order (𝕜 := K) t 1 har' hw', map_finiteSum]
  · refine finiteSum_eq_zero fun j => ?_
    rw [ht, map_zero, smul_zero, add_zero]
    have hd := energy_inl (W := W) hE haE (-1 - j)
    by_cases hj : 2 + 2 * j ≤ m
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hj
      refine (energyProj_comm h h hd (m := k) (by push_cast [hk]; ring) _).trans ?_
      rw [energyProj_comm h h (G := prod (𝕜 := K) (1 + (j : ℤ)) (vac (𝕜 := K) ⊗ₜ[K] w)) (d := 0) (fun v => by
        rw [tensorSum_zero_prod_inr hE.map_proj _ hw, Int.cast_zero, zero_smul, add_zero]) (m := k) (n := k) (by ring),
        hm k (by omega), map_zero, map_zero]
    · exact energyProj_comm_zero h h hd (by omega) _
  · exact ⟨N, fun j hj => by rw [ht, map_zero, smul_zero, add_zero, hN j hj, map_zero]⟩

end Slices

section Zero

variable {J U : Type*} [DecidableEq J] [Fintype J] {q : J → Parity} [AddCommGroup U] [Module K U]
  [VertexSuperAlgebra K U]
  (h : ⨆ n : ℕ, eigenspace (tensorSum (pairWeightX K q).energy (0 : Module.End K U)) (n : K) = ⊤)

/-- **The component of the energy zero.** If the modes `x_j₍ₙ₎`, `n ≥ 0`, annihilate `t ∈ FreePairs ⊗ U`, then the
component of `t` of the energy zero is `|0⟩ ⊗ π(t)`, where `π` is the projection along the pairs. -/
private theorem energyProj_zero_eq [CharZero K] {t : FreePairs K q ⊗[K] U} (ht : ∀ j (n : ℕ),
    prod (𝕜 := K) (n : ℤ) (Voa.gen (pairOPE K q) (.inl j) ⊗ₜ vac (𝕜 := K)) t = 0) :
    energyProj h 0 t = vac (𝕜 := K) ⊗ₜ killPairs q t := by
  have hE := (pairWeightX K q).isEnergy rfl
  have ha := pairWeightX_energy_inl K q
  have h0 : tensorSum (pairWeightX K q).energy (0 : Module.End K U) (energyProj h 0 t) = 0 := by
    rw [energy_energyProj, Nat.cast_zero, zero_smul]
  -- the projection along the pairs sees only the component of the energy zero
  have h1 : killPairs q (energyProj h 0 t) = killPairs q t := by
    refine LinearMap.congr_fun (linearMap_ext_energy h fun n v hv => ?_ : killPairs q ∘ₗ energyProj h 0 = killPairs q) t
    rw [LinearMap.comp_apply, energyProj_of_eq h hv]
    split_ifs with hn
    · rfl
    · have h2 := killPairs_energy v
      rw [hv, map_smul] at h2
      rw [map_zero, (smul_eq_zero.mp h2).resolve_left (Nat.cast_ne_zero.mpr hn)]
  refine (eq_vac_tmul_of_energy (fun j n => ?_) h0).trans (by rw [h1])
  rcases n with _ | n
  · have h2 := energyProj_comm h h (energy_inl (W := U) hE (ha j) 0) (m := 0) (n := 0) (by ring) t
    have h3 := ht j 0
    rw [Nat.cast_zero] at h3 ⊢
    rw [← h2, h3, map_zero]
  · refine eq_zero_of_energy h (c := -(2 * ((n + 1 : ℕ) : ℤ))) (by push_cast; omega) ?_
    rw [energy_inl hE (ha j), h0, map_zero, zero_add]

end Zero

/-- **The projection along the free pairs is injective** on the vectors `t` of the algebra with letters for two blocks
that are annihilated by the modes `a_ib₍ₙ₎`, `n ≥ 0`, and that are eigenvectors with an integral eigenvalue of the mode
`₍₁₎` of the image of the Casimir vector of the total currents. Here `Ψ` is irrational, and the representations `ρ₁`,
`ρ₂` have finite bases. -/
theorem eq_zero_of_killPairs (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ) [Finite J₁] [Finite J₂] {t : BlockExt Ψ ρ₁ ρ₂}
    (ha : ∀ (j : I₂ × I₁) (n : ℕ),
      prod (𝕜 := K) (n : ℤ) (Voa.gen (pairOPE K (pairPar p₁ p₂)) (.inl j) ⊗ₜ vac (𝕜 := K)) t = 0) {c : ℤ}
    (hc : prod (𝕜 := K) 1 (blockExtHom Ψ ρ₁ ρ₂ e hp (casimirVector K p (totalCurrent p Ψ))) t = (c : K) • t)
    (h0 : killPairs (pairPar p₁ p₂) t = 0) : t = 0 := by
  have : CharZero K := algebraRat.charZero K
  obtain ⟨d₁, hd₁⟩ := exists_sdim_eq (K := K) p₁
  obtain ⟨d₂, hd₂⟩ := exists_sdim_eq (K := K) p₂
  have h : ⨆ n : ℕ, eigenspace (tensorSum (pairWeightX K (pairPar p₁ p₂)).energy
      (0 : Module.End K (MatterExt Ψ ρ₁ ⊗[K] MatterExt Ψ ρ₂))) (n : K) = ⊤ :=
    iSup_eigenspace_tensorSum (pairWeightX K (pairPar p₁ p₂)).iSup_wtSpace iSup_eigenspace_zero
  by_contra ht
  have hex : ∃ m, energyProj h m t ≠ 0 := by
    by_contra hne
    push Not at hne
    exact ht (eq_zero_of_energyProj h hne)
  classical
  obtain ⟨m, hm, hlt⟩ : ∃ m, energyProj h m t ≠ 0 ∧ ∀ k < m, energyProj h k t = 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => not_not.mp (Nat.find_min hex hk)⟩
  -- the operators `(a_ib y¹_b x²_i)₍₁₎` raise the energy
  have hN : ∀ i b, energyProj h m (prod (𝕜 := K) 1 (Voa.gen (pairOPE K (pairPar p₁ p₂)) (.inl (i, b)) ⊗ₜ[K]
      blockCross Ψ ρ₁ ρ₂ i b) t) = 0 := fun i b =>
    energyProj_cross h ((pairWeightX K _).isEnergy rfl) ((gen_hasOPE (pairOPE K (pairPar p₁ p₂))).homog (.inl (i, b)))
      (pairWeightX_energy_inl K _ (i, b))
      (blockCross_homog Ψ ρ₁ ρ₂ i b) (ha (i, b)) hlt
  -- the component with the smallest energy is an eigenvector of the operator of the two blocks
  have hD :
      (twoCasimir (blockCurrents₁ Ψ ρ₁ ρ₂) (blockCurrents₂ Ψ ρ₁ ρ₂) (-d₂) d₁).lTensor (FreePairs K (pairPar p₁ p₂))
      (energyProj h m t) = ((c : K) - m * (Ψ - 1)) • energyProj h m t := by
    have h1 := congrArg (energyProj h m) hc
    rw [blockCasimir_mode Ψ ρ₁ ρ₂ e hp hd₁ hd₂] at h1
    simp only [map_add, map_smul, map_sum, hN, smul_zero, Finset.sum_const_zero, add_zero] at h1
    rw [energyProj_lTensor, energyProj_energy] at h1
    rw [eq_sub_of_add_eq h1]
    module
  -- partial evaluations
  obtain ⟨ξ, hξ⟩ : ∃ ξ, evalFst ξ (energyProj h m t) ≠ 0 := by
    by_contra hne
    push Not at hne
    exact hm (ext_evalFst fun ξ => (hne ξ).trans (map_zero _).symm)
  have h1 : twoCasimir (blockCurrents₁ Ψ ρ₁ ρ₂) (blockCurrents₂ Ψ ρ₁ ρ₂) (-d₂) d₁ (evalFst ξ (energyProj h m t)) =
      ((c : K) - m * (Ψ - 1)) • evalFst ξ (energyProj h m t) := by
    rw [← evalFst_lTensor, hD, map_smul]
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · -- the component of the energy zero is determined by the projection along the pairs
    exact hm (by rw [energyProj_zero_eq h ha, h0, TensorProduct.tmul_zero])
  · exact hξ (twoCasimir_eq_zero (sub_one_irrational hΨ) (GeneralLinear.isSugawaraForm_glForm K p₁ (Ψ - 1))
      (GeneralLinear.isSugawaraForm_glForm K p₂ (Ψ - 1))
      (fun a b n => VertexAlgebraTools.tensor_prod_left_right_nonneg (Int.natCast_nonneg n) _ _) (gradedInl Ψ ρ₁ ρ₂)
      (gradedInr Ψ ρ₁ ρ₂) (gradedInl_gr Ψ ρ₁ ρ₂) hm0 h1)

end W1Infinity.BRST
