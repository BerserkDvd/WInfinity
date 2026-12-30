module

public import VertexAlgebraTools.Representations.BlockTypes
public import VertexAlgebraTools.Representations.SchurLemma

import VertexAlgebraTools.Representations.CasimirValues

/-!
# The cut of a representation of `𝔤𝔩(I)` for a decomposition of the index set

Let `I = I₁ ⊔ I₂`, and let `N₁`, `L₁` be the numbers of the even and odd indices in `I₁`. Let `ρ` be a representation of
`𝔤𝔩(I)` of contravariant type `l`. Let `l''` be the diagram `l` without the first `N₁` rows and `L₁` columns, and let
`l'` consist of the other cells of `l`. The field has characteristic zero.

* `IsContravariant.exists_cut`: **there are a representation `ρ₁` of `𝔤𝔩(I₁)` of contravariant type `l'` and a
  representation `ρ₂` of `𝔤𝔩(I₂)` of contravariant type `l''` such that `ρ₁ ⊗ ρ₂` is a quotient and a subspace of `ρ`.**
* `IsContravariant.exists_isCut`: this holds for every choice of `ρ₁` and `ρ₂` with these types and with finite bases,
  up to a shift of the parities.
* `IsBlockPair.exists_isCut`: the same statement if `ρ₁` and `ρ₂` belong to the irreducible representation `ρ` in the
  sense of `IsBlockPair`.

The statements are formulated in terms of a projection `pr : ρ → ρ₁ ⊗ ρ₂` and an inclusion `incl : ρ₁ ⊗ ρ₂ → ρ` with
`pr ∘ incl = 1` (`IsCut`). Both commute with `𝔤𝔩(I₁) ⊕ 𝔤𝔩(I₂)`. The charge of a basis vector is the sum of its weights
for the indices in `I₁`. The image of the inclusion is the part of `ρ` with the lowest charge. It is annihilated by the
matrix units `E_ab` with `a ∈ I₂`, `b ∈ I₁`, because these matrix units lower the charge. The projection annihilates the
images of the `E_ab` with `a ∈ I₁`, `b ∈ I₂`, because these matrix units raise the charge.

*Proof.* The representations `ρ₁` and `ρ₂` belong to `ρ` in the sense of `IsBlockPair`. So there is an inclusion of
`ρ₁ ⊗ ρ₂` in `ρ`, and its image `W` is annihilated by the matrix units that lower the charge
(`IsBlockPair.exists_incl`). The sum of the weights is a constant `c` on `ρ₁`, so all vectors in `W` have the charge
`c`. Let `U` be the span of the basis vectors with a charge larger than `c`. All matrix units except those that raise
the charge map `W` to itself, and those that raise the charge map `W + U` to `U`. By the triangular decomposition
(`SatisfiesRelations.eq_top`) `ρ = W ⊕ U`. So `W` is the part of `ρ` with the lowest charge, and `pr` is the projection
to `W`.

*Source.* The product `ρ₁ ⊗ ρ₂` is one of the summands in the branching rule for two blocks, see S. T. Lee and
R. B. Zhang, arXiv:2403.11393, Theorem 4.20.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open LinearOPE

namespace GlRep

/-! ### The charge -/

section Charge

variable {K : Type*} [Field K] [CharZero K] {I I₁ I₂ : Type*} [DecidableEq I] [Fintype I₁] {p : I → Parity}
  {J : Type*} (ρ : GlRep K p J) (e : I₁ ⊕ I₂ ≃ I)

/-- The charge of a basis vector: the sum of its weights for the indices in `I₁`. -/
private def charge (j : J) : ℤ := ∑ i : I₁, ρ.wt j (e (.inl i))

/-- The charge of an index: one for the indices in `I₁`, and zero for those in `I₂`. -/
private def side : I₁ ⊕ I₂ → ℤ
  | .inl _ => 1
  | .inr _ => 0

/-- The matrix unit `E_ab` changes the charge by the difference of the charges of `a` and `b`. -/
private theorem charge_eq {x y : I₁ ⊕ I₂} {j k : J} (h : ρ.act (e x, e y) j k ≠ 0) :
    ρ.charge e k = ρ.charge e j + side x - side y := by
  classical
  have h1 : ∀ x : I₁ ⊕ I₂, (∑ i : I₁, if e (.inl i) = e x then (1 : ℤ) else 0) = side x := by
    rintro (x | x)
    · simp only [e.injective.eq_iff, Sum.inl_injective.eq_iff]
      rw [Finset.sum_ite_eq' Finset.univ x, ite_eq_left (Finset.mem_univ x)]
      rfl
    · simp [side]
  simp only [charge, ρ.wt_eq h, Finset.sum_sub_distrib, Finset.sum_add_distrib, h1]

/-- The span of the basis vectors with a charge larger than `c`. -/
private def above (c : ℤ) : Submodule K (J →₀ K) where
  carrier := {u | ∀ j, ρ.charge e j ≤ c → u j = 0}
  add_mem' hu hv j hj := by rw [Finsupp.add_apply, hu j hj, hv j hj, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' r u hu j hj := by rw [Finsupp.smul_apply, hu j hj, smul_zero]

variable {ρ e}

/-- If `u` contains only basis vectors with a charge larger than `c`, then `E_ab u` contains only basis vectors with a
charge larger than `c + |a| - |b|`, where `|a|` and `|b|` are the charges of the indices. -/
private theorem op_mem_above {x y : I₁ ⊕ I₂} {c d : ℤ} (h : d + side y ≤ c + side x) {u : J →₀ K}
    (hu : u ∈ ρ.above e c) : ρ.op (e x, e y) u ∈ ρ.above e d := fun k hk => by
  by_contra h1
  obtain ⟨j, hj, h2⟩ := ρ.exists_of_op_apply_ne_zero h1
  have h3 := ρ.charge_eq e h2
  exact hj (hu j (by omega))

/-- The matrix units of `𝔤𝔩(I₁)` and `𝔤𝔩(I₂)` preserve the charge. -/
private theorem levi_mem_above {c : ℤ} {u : J →₀ K} (hu : u ∈ ρ.above e c) :
    (∀ a b, ρ.op (e (.inl a), e (.inl b)) u ∈ ρ.above e c) ∧ ∀ a b, ρ.op (e (.inr a), e (.inr b)) u ∈ ρ.above e c :=
  ⟨fun _ _ => op_mem_above (by simp only [side]; omega) hu, fun _ _ => op_mem_above (by simp only [side]; omega) hu⟩

/-- The matrix units `E_ab` with `a ∈ I₁`, `b ∈ I₂` raise the charge by one. -/
private theorem raise_mem_above {c : ℤ} {u : J →₀ K} (hu : u ∈ ρ.above e (c - 1)) (a : I₁) (b : I₂) :
    ρ.op (e (.inl a), e (.inr b)) u ∈ ρ.above e c := op_mem_above (by simp only [side]; omega) hu

end Charge

/-! ### Weights and parities of the basis vectors -/

section Weights

variable {K : Type*} [Field K] {I I₁ I₂ : Type*} [DecidableEq I] {p : I → Parity} {J : Type*}

omit [DecidableEq I] in
/-- The parity of the sum of the weights of the odd indices of `I` is the sum of the parities for `I₁` and `I₂`. -/
private theorem weightParity_sum [Fintype I] [Fintype I₁] [Fintype I₂] (e : I₁ ⊕ I₂ ≃ I) (w₁ : I₁ → ℤ) (w₂ : I₂ → ℤ) :
    weightParity p (fun a => Sum.elim w₁ w₂ (e.symm a)) =
      weightParity (p ∘ e ∘ Sum.inl) w₁ + weightParity (p ∘ e ∘ Sum.inr) w₂ := by
  have h1 : (∑ a, if p a = .odd then Sum.elim w₁ w₂ (e.symm a) else 0) =
      (∑ i, if (p ∘ e ∘ Sum.inl) i = .odd then w₁ i else 0) + ∑ i, if (p ∘ e ∘ Sum.inr) i = .odd then w₂ i else 0 := by
    rw [← e.sum_comp, Fintype.sum_sum_type]
    simp only [e.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
  rw [weightParity, weightParity, weightParity, h1]
  generalize (∑ i, if (p ∘ e ∘ Sum.inl) i = .odd then w₁ i else 0) = m
  generalize (∑ i, if (p ∘ e ∘ Sum.inr) i = .odd then w₂ i else 0) = n
  by_cases h2 : Even m <;> by_cases h3 : Even n <;> simp [h2, h3, Int.even_add]

end Weights

/-! ### The definition -/

section Cut

variable {K : Type*} [Field K] {I I₁ I₂ : Type*} [DecidableEq I] [DecidableEq I₁] [DecidableEq I₂] {p : I → Parity}
  {J J₁ J₂ : Type*}

/-- **A tensor product of representations of `𝔤𝔩(I₁)` and `𝔤𝔩(I₂)` as a quotient and a subspace of a representation of
`𝔤𝔩(I₁ ⊔ I₂)`.** The projection `pr` and the inclusion `incl` commute with the matrix units of `𝔤𝔩(I₁)` and `𝔤𝔩(I₂)` and
preserve the parity, and `pr` is a left inverse of `incl`. -/
structure IsCut (ρ : GlRep K p J) (e : I₁ ⊕ I₂ ≃ I) (ρ₁ : GlRep K (p ∘ e ∘ Sum.inl) J₁)
    (ρ₂ : GlRep K (p ∘ e ∘ Sum.inr) J₂) (pr : (J →₀ K) →ₗ[K] (J₁ × J₂ →₀ K)) (incl : (J₁ × J₂ →₀ K) →ₗ[K] (J →₀ K)) :
    Prop where
  /-- The projection is a left inverse of the inclusion. So `pr` is surjective and `incl` is injective. -/
  pr_incl : ∀ u, pr (incl u) = u
  /-- The projection commutes with `𝔤𝔩(I₁)`. -/
  pr_left : ∀ a b v, pr (ρ.op (e (.inl a), e (.inl b)) v) = mapPair (ρ₁.op (a, b)) LinearMap.id (pr v)
  /-- The projection commutes with `𝔤𝔩(I₂)`. -/
  pr_right : ∀ a b v, pr (ρ.op (e (.inr a), e (.inr b)) v) =
    mapPair (ρ₁.signOp (p (e (.inr a)) + p (e (.inr b)))) (ρ₂.op (a, b)) (pr v)
  /-- The inclusion commutes with `𝔤𝔩(I₁)`. -/
  incl_left : ∀ a b u, incl (mapPair (ρ₁.op (a, b)) LinearMap.id u) = ρ.op (e (.inl a), e (.inl b)) (incl u)
  /-- The inclusion commutes with `𝔤𝔩(I₂)`. -/
  incl_right : ∀ a b u, incl (mapPair (ρ₁.signOp (p (e (.inr a)) + p (e (.inr b)))) (ρ₂.op (a, b)) u) =
    ρ.op (e (.inr a), e (.inr b)) (incl u)
  /-- The projection preserves the parity. -/
  pr_sign : ∀ v, pr (ρ.signOp .odd v) = mapPair (ρ₁.signOp .odd) (ρ₂.signOp .odd) (pr v)
  /-- The inclusion preserves the parity. -/
  incl_sign : ∀ u, incl (mapPair (ρ₁.signOp .odd) (ρ₂.signOp .odd) u) = ρ.signOp .odd (incl u)

/-! ### The inclusion for a pair of representations of the two blocks -/

section Inclusion

variable [CharZero K] {ρ : GlRep K p J} {e : I₁ ⊕ I₂ ≃ I} {ρ₁ : GlRep K (p ∘ e ∘ Sum.inl) J₁}
  {ρ₂ : GlRep K (p ∘ e ∘ Sum.inr) J₂} {ι : (J₁ × J₂ →₀ K) →ₗ[K] (J →₀ K)}
  (h1 : ∀ x u, ι (ρ₁.outerOp ρ₂ x u) = ρ.op (leviUnit e.symm x) (ι u))
include h1

omit [CharZero K] in
/-- The images of the basis vectors under a map that commutes with `𝔤𝔩(I₁) ⊕ 𝔤𝔩(I₂)` are weight vectors. -/
private theorem hasWeight_incl (j₁ : J₁) (j₂ : J₂) : ρ.HasWeight
    (fun a => Sum.elim (ρ₁.wt j₁) (ρ₂.wt j₂) (e.symm a))
      (ι (coordTensor (Finsupp.single j₁ 1) (Finsupp.single j₂ 1))) := by
  intro a
  obtain ⟨a | a, rfl⟩ := e.surjective a
  · refine (h1 (.inl (a, a)) _).symm.trans ?_
    simp only [e.symm_apply_apply, Sum.elim_inl]
    rw [outerOp_inl, ρ₁.hasWeight_single j₁ 1 a, coordTensor_smul_left, map_smul]
  · refine (h1 (.inr (a, a)) _).symm.trans ?_
    simp only [e.symm_apply_apply, Sum.elim_inr]
    rw [outerOp_inr, ρ₂.hasWeight_single j₂ 1 a, coordTensor_smul_right, map_smul, Parity.add_self, signOp_even]

/-- All basis vectors that occur in the image have the same charge. -/
private theorem exists_charge [Fintype I₁] (h₁ : ρ₁.IsIrreducible) : ∃ c : ℤ, ∀ u j, ρ.charge e j ≠ c → ι u j = 0 := by
  obtain ⟨j₀⟩ := h₁.1
  refine ⟨∑ i, ρ₁.wt j₀ i, fun u j hj => ?_⟩
  induction u using Finsupp.induction_linear with
  | zero => rw [map_zero]; rfl
  | add u u' hu hu' => rw [map_add, Finsupp.add_apply, hu, hu', add_zero]
  | single i r =>
    obtain ⟨j₁, j₂⟩ := i
    by_contra h3
    have h4 : ι (coordTensor (Finsupp.single j₁ 1) (Finsupp.single j₂ 1)) j ≠ 0 := fun h4 => h3 (by
      have h5 : Finsupp.single (j₁, j₂) r = r • coordTensor (Finsupp.single j₁ 1) (Finsupp.single j₂ 1) := by
        rw [coordTensor_single, Finsupp.smul_single, smul_eq_mul, mul_one, mul_one]
      rw [h5, map_smul, Finsupp.smul_apply, h4, smul_zero])
    refine hj ?_
    rw [← h₁.sum_wt (Finsupp.single_ne_zero.mpr one_ne_zero) (ρ₁.hasWeight_single j₀ 1) j₁, charge,
      hasWeight_iff.mp (hasWeight_incl h1 j₁ j₂) j h4]
    simp only [e.symm_apply_apply, Sum.elim_inl]

/-- The inclusion preserves the parity, after a shift of the parities of `ρ₂`. -/
private theorem exists_shift [Fintype I] [Fintype I₁] [Fintype I₂] (h : ρ.IsIrreducible) (h₁ : ρ₁.IsIrreducible)
    (h₂ : ρ₂.IsIrreducible) : ∃ q : Parity, ∀ u,
      ρ.signOp .odd (ι u) = ι (mapPair (ρ₁.signOp .odd) ((ρ₂.shift q).signOp .odd) u) := by
  obtain ⟨q, hq⟩ := h.isBalanced
  obtain ⟨q₁, hq₁⟩ := h₁.isBalanced
  obtain ⟨q₂, hq₂⟩ := h₂.isBalanced
  refine ⟨q + q₁ + q₂, LinearMap.congr_fun (f := ρ.signOp .odd ∘ₗ ι) (g := ι ∘ₗ mapPair (ρ₁.signOp .odd)
    ((ρ₂.shift (q + q₁ + q₂)).signOp .odd)) (Finsupp.lhom_ext' fun ⟨j₁, j₂⟩ => LinearMap.ext_ring ?_)⟩
  have h3 : Finsupp.single (j₁, j₂) (1 : K) = coordTensor (Finsupp.single j₁ 1) (Finsupp.single j₂ 1) := by
    rw [coordTensor_single, mul_one]
  change ρ.signOp .odd (ι (Finsupp.single (j₁, j₂) 1)) = ι (mapPair _ _ (Finsupp.single (j₁, j₂) 1))
  rw [h3, mapPair_coordTensor, signOp_eq_smul hq (hasWeight_incl h1 j₁ j₂), weightParity_sum,
    signOp_eq_smul hq₁ (ρ₁.hasWeight_single j₁ 1), shift_signOp, signOp_eq_smul hq₂ (ρ₂.hasWeight_single j₂ 1),
    smul_smul, coordTensor_smul_left, coordTensor_smul_right, smul_smul, map_smul]
  congr 1
  generalize weightParity _ (ρ₁.wt j₁) = a
  generalize weightParity _ (ρ₂.wt j₂) = b
  cases q <;> cases q₁ <;> cases q₂ <;> cases a <;> cases b <;> simp [Parity.koszulSign]

/-- **The complement.** The image of the inclusion is annihilated by the matrix units that lower the charge. Then `ρ` is
the direct sum of this image, with the charge `c`, and of the part with a larger charge. -/
private theorem isCompl_range [Fintype I₁] (h : ρ.IsIrreducible) (h0 : LinearMap.range ι ≠ ⊥)
    (h2 : ∀ a b u, ρ.op (e (.inr a), e (.inl b)) (ι u) = 0) {c : ℤ} (hc : ∀ u j, ρ.charge e j ≠ c → ι u j = 0) :
    IsCompl (LinearMap.range ι) (ρ.above e c) := by
  refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr ?_⟩
  · rintro _ ⟨u, rfl⟩ hu
    ext j
    by_cases hj : ρ.charge e j = c
    · exact hu j hj.le
    · exact hc u j hj
  · refine ρ.satisfies_op.eq_top h.family (fun x => ∃ a b, x = (e (.inl a), e (.inr b))) (W := LinearMap.range ι) ?_ ?_
      le_sup_left h0
    · rintro ⟨a, b⟩ hx _ ⟨u, rfl⟩
      obtain ⟨a | a, rfl⟩ := e.surjective a <;> obtain ⟨b | b, rfl⟩ := e.surjective b
      · exact ⟨_, h1 (.inl (a, b)) u⟩
      · exact absurd ⟨a, b, rfl⟩ hx
      · rw [h2]; exact zero_mem _
      · exact ⟨_, h1 (.inr (a, b)) u⟩
    · -- the other matrix units raise the charge by one
      rintro _ ⟨a, b, rfl⟩ u hu
      have h3 : LinearMap.range ι ⊔ ρ.above e c ≤ ρ.above e (c - 1) := by
        refine sup_le ?_ fun u hu j hj => hu j (by omega)
        rintro _ ⟨u, rfl⟩ j hj
        exact hc u j (by omega)
      exact Submodule.mem_sup_right (raise_mem_above (h3 hu) a b)

end Inclusion

/-! ### The theorem -/

variable [CharZero K] [Fintype I] [Fintype I₁] [Fintype I₂] {ρ : GlRep K p J} {l : YoungDiagram}

/-- **The cut for a pair of representations of the two blocks.** Let `ρ₁`, `ρ₂` belong to `ρ` in the sense of
`IsBlockPair`, and let all bases be finite. Up to a shift of the parities of `ρ₂`, the tensor product `ρ₁ ⊗ ρ₂` is a
quotient and a subspace of `ρ` in the sense of `IsCut`. The projection annihilates the images of the `E_ab` with
`a ∈ I₁`, `b ∈ I₂`, and the image of the inclusion is annihilated by the `E_ab` with `a ∈ I₂`, `b ∈ I₁`. -/
theorem IsBlockPair.exists_isCut [Finite J] [Finite J₁] [Finite J₂] {e : I₁ ⊕ I₂ ≃ I}
    {ρ₁ : GlRep K (p ∘ e ∘ Sum.inl) J₁} {ρ₂ : GlRep K (p ∘ e ∘ Sum.inr) J₂} (h : ρ.IsBlockPair e.symm ρ₁ ρ₂) :
    ∃ (q : Parity) (pr : (J →₀ K) →ₗ[K] (J₁ × J₂ →₀ K)) (incl : (J₁ × J₂ →₀ K) →ₗ[K] (J →₀ K)),
      ρ.IsCut e ρ₁ (ρ₂.shift q) pr incl ∧ (∀ a b v, pr (ρ.op (e (.inl a), e (.inr b)) v) = 0) ∧
        ∀ a b u, ρ.op (e (.inr a), e (.inl b)) (incl u) = 0 := by
  obtain ⟨ι, hι, h1, h2⟩ := h.exists_incl fun a => by
    obtain ⟨a | a, rfl⟩ := e.surjective a <;> simp
  obtain ⟨c, hc⟩ := exists_charge h1 h.irreducible₁
  obtain ⟨q, hq⟩ := exists_shift h1 h.irreducible h.irreducible₁ h.irreducible₂
  have h0 : LinearMap.range ι ≠ ⊥ := fun h0 => by
    obtain ⟨j₁⟩ := h.irreducible₁.1
    obtain ⟨j₂⟩ := h.irreducible₂.1
    have h3 : Finsupp.single (j₁, j₂) (1 : K) = 0 := hι ((LinearMap.congr_fun (LinearMap.range_eq_bot.mp h0) _).trans
      (map_zero ι).symm)
    exact one_ne_zero (Finsupp.single_eq_zero.mp h3)
  have hcompl := isCompl_range h1 h.irreducible h0 h2 hc
  have hsum : ∀ v : J →₀ K, ∃ u, ∃ w ∈ ρ.above e c, ι u + w = v := fun v => by
    obtain ⟨_, ⟨u, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.mp (hcompl.sup_eq_top ▸ Submodule.mem_top :
      v ∈ LinearMap.range ι ⊔ ρ.above e c)
    exact ⟨u, w, hw, rfl⟩
  -- the projection to the image
  obtain ⟨pr, hpr, hpr'⟩ : ∃ pr : (J →₀ K) →ₗ[K] (J₁ × J₂ →₀ K), (∀ u, pr (ι u) = u) ∧ ∀ u ∈ ρ.above e c, pr u = 0 :=
    ⟨LinearMap.ofIsCompl hcompl (LinearEquiv.ofInjective ι hι).symm.toLinearMap 0,
      fun u => (LinearMap.ofIsCompl_apply_left hcompl ⟨ι u, u, rfl⟩).trans
        ((LinearEquiv.ofInjective ι hι).symm_apply_apply u),
      fun u hu => LinearMap.ofIsCompl_apply_right hcompl ⟨u, hu⟩⟩
  -- it commutes with all operators that commute with the inclusion and preserve the part with a larger charge
  have key : ∀ (A : Module.End K (J →₀ K)) (A' : Module.End K (J₁ × J₂ →₀ K)), (∀ u, ι (A' u) = A (ι u)) →
      (∀ u ∈ ρ.above e c, A u ∈ ρ.above e c) → ∀ v, pr (A v) = A' (pr v) := fun A A' hA hA' v => by
    obtain ⟨u, w, hw, rfl⟩ := hsum v
    rw [map_add, map_add, map_add, ← hA, hpr, hpr, hpr' w hw, hpr' _ (hA' w hw), add_zero, add_zero]
  refine ⟨q, pr, ι, ⟨hpr, fun a b => key _ _ (h1 (.inl (a, b))) fun u hu => (levi_mem_above hu).1 a b,
    fun a b => key _ _ (h1 (.inr (a, b))) fun u hu => (levi_mem_above hu).2 a b, fun a b => h1 (.inl (a, b)),
    fun a b => h1 (.inr (a, b)), key _ _ (fun u => (hq u).symm) fun u hu j hj => by
      rw [signOp_apply, hu j hj, mul_zero], fun u => (hq u).symm⟩, fun a b v => hpr' _ ?_, h2⟩
  -- the matrix units that raise the charge
  obtain ⟨u, w, hw, rfl⟩ := hsum v
  exact raise_mem_above (add_mem (fun j hj => hc u j (by omega)) fun j hj => hw j (by omega)) a b

/-- **The cut of a representation of contravariant type.** Let `I = I₁ ⊔ I₂`, and let `N₁`, `L₁` be the numbers of
the even and odd indices in `I₁`. Let `ρ` be a representation of `𝔤𝔩(I)` of contravariant type `l`. Let `ρ₁` be a
representation of `𝔤𝔩(I₁)` of contravariant type `l'`, the diagram of the cells of `l` that are not in the quadrant
(row `≥ N₁`, column `≥ L₁`), and `ρ₂` a representation of `𝔤𝔩(I₂)` of contravariant type `l''`, the diagram `l`
without the first `N₁` rows and `L₁` columns. Up to a shift of the parities of `ρ₂`, the tensor product `ρ₁ ⊗ ρ₂` is a
quotient and a subspace of `ρ` in the sense of `IsCut`. The projection annihilates the images of the `E_ab` with
`a ∈ I₁`, `b ∈ I₂`, and the image of the inclusion is annihilated by the `E_ab` with `a ∈ I₂`, `b ∈ I₁`. -/
theorem IsContravariant.exists_isCut (hρ : ρ.IsContravariant l) (e : I₁ ⊕ I₂ ≃ I) [Finite J₁] [Finite J₂]
    {ρ₁ : GlRep K (p ∘ e ∘ Sum.inl) J₁} {ρ₂ : GlRep K (p ∘ e ∘ Sum.inr) J₂}
    (h₁ : ρ₁.IsContravariant (outerPart l (evenCount (p ∘ e ∘ Sum.inl)) (oddCount (p ∘ e ∘ Sum.inl))))
    (h₂ : ρ₂.IsContravariant (innerPart l (evenCount (p ∘ e ∘ Sum.inl)) (oddCount (p ∘ e ∘ Sum.inl)))) :
    ∃ (q : Parity) (pr : (J →₀ K) →ₗ[K] (J₁ × J₂ →₀ K)) (incl : (J₁ × J₂ →₀ K) →ₗ[K] (J →₀ K)),
      ρ.IsCut e ρ₁ (ρ₂.shift q) pr incl ∧ (∀ a b v, pr (ρ.op (e (.inl a), e (.inr b)) v) = 0) ∧
        ∀ a b u, ρ.op (e (.inr a), e (.inl b)) (incl u) = 0 := by
  have := hρ.finite
  exact IsBlockPair.exists_isCut (hρ.isBlockPair (fun a => by obtain ⟨a | a, rfl⟩ := e.surjective a <;> simp) h₁ h₂)

omit [DecidableEq I] [DecidableEq I₁] [DecidableEq I₂] [CharZero K] [Field K] in
/-- The diagram `l'` of the cut belongs to the hook of `I₁`. -/
theorem inHook_outerPart {I₁ : Type*} [Fintype I₁] (p₁ : I₁ → Parity) (l : YoungDiagram) :
    InHook p₁ (outerPart l (evenCount p₁) (oddCount p₁)) := fun h =>
  (mem_outerPart.mp h).2 ⟨le_rfl, le_rfl⟩

omit [DecidableEq I] [DecidableEq I₁] [DecidableEq I₂] in
/-- The diagram `l''` of the cut belongs to the hook of `I₂`, if `l` belongs to the hook of `I`. -/
theorem inHook_innerPart (e : I₁ ⊕ I₂ ≃ I) (hl : InHook p l) : InHook (p ∘ e ∘ Sum.inr)
    (innerPart l (evenCount (p ∘ e ∘ Sum.inl)) (oddCount (p ∘ e ∘ Sum.inl))) := fun h => by
  have hp : ∀ a, Sum.elim (p ∘ e ∘ Sum.inl) (p ∘ e ∘ Sum.inr) a = p (e a) := by rintro (a | a) <;> rfl
  rw [mem_innerPart, add_comm, ← evenCount_sum, evenCount_comp_equiv e hp, add_comm (oddCount _), ← oddCount_sum,
    oddCount_comp_equiv e hp] at h
  exact hl h

/-- **Existence of the cut of a representation of contravariant type.** Let `I = I₁ ⊔ I₂`, and let `N₁`, `L₁` be the
numbers of the even and odd indices in `I₁`. Let `ρ` be a representation of `𝔤𝔩(I)` of contravariant type `l`. There are
a representation `ρ₁` of `𝔤𝔩(I₁)` of contravariant type `l'`, the diagram of the cells of `l` that are not in the
quadrant (row `≥ N₁`, column `≥ L₁`), a representation `ρ₂` of `𝔤𝔩(I₂)` of contravariant type `l''`, the diagram `l`
without the first `N₁` rows and `L₁` columns, and linear maps `pr : ρ → ρ₁ ⊗ ρ₂` and `incl : ρ₁ ⊗ ρ₂ → ρ` with the
properties in `IsCut`. The projection annihilates the images of the `E_ab` with `a ∈ I₁`, `b ∈ I₂`, and the image of
the inclusion is annihilated by the `E_ab` with `a ∈ I₂`, `b ∈ I₁`. -/
theorem IsContravariant.exists_cut (hρ : ρ.IsContravariant l) (e : I₁ ⊕ I₂ ≃ I) :
    ∃ (n₁ n₂ : ℕ) (ρ₁ : GlRep K (p ∘ e ∘ Sum.inl) (Fin n₁)) (ρ₂ : GlRep K (p ∘ e ∘ Sum.inr) (Fin n₂))
      (pr : (J →₀ K) →ₗ[K] (Fin n₁ × Fin n₂ →₀ K)) (incl : (Fin n₁ × Fin n₂ →₀ K) →ₗ[K] (J →₀ K)),
        ρ₁.IsContravariant (outerPart l (evenCount (p ∘ e ∘ Sum.inl)) (oddCount (p ∘ e ∘ Sum.inl))) ∧
        ρ₂.IsContravariant (innerPart l (evenCount (p ∘ e ∘ Sum.inl)) (oddCount (p ∘ e ∘ Sum.inl))) ∧
        ρ.IsCut e ρ₁ ρ₂ pr incl ∧ (∀ a b v, pr (ρ.op (e (.inl a), e (.inr b)) v) = 0) ∧
          ∀ a b u, ρ.op (e (.inr a), e (.inl b)) (incl u) = 0 := by
  obtain ⟨n₁, ρ₁, h₁⟩ := exists_isContravariant K (inHook_outerPart (p ∘ e ∘ Sum.inl) l)
  obtain ⟨n₂, ρ₂, h₂⟩ := exists_isContravariant K (inHook_innerPart e hρ.inHook)
  obtain ⟨q, pr, incl, h3, h4, h5⟩ := hρ.exists_isCut e h₁ h₂
  exact ⟨n₁, n₂, ρ₁, ρ₂.shift q, pr, incl, h₁, isContravariant_shift.mpr h₂, h3, h4, h5⟩

end Cut

end GlRep

end VertexAlgebraTools
