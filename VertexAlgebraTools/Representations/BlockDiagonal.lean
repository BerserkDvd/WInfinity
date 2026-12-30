module

public import VertexAlgebraTools.Representations.FamilyMaps
public import VertexAlgebraTools.Representations.DefiningRepresentation
public import VertexAlgebraTools.OperatorProducts.TensorProducts

/-!
# Representations of a block diagonal subalgebra

Let `I = I₁ ⊔ I₂`. The matrix units `E_ab` with `a`, `b` in the same block span the subalgebra `𝔤𝔩(I₁) ⊕ 𝔤𝔩(I₂)` of
`𝔤𝔩(I)`. In the theorems on irreducible representations the field has characteristic zero.

* `GlRep.outerOp ρ₁ ρ₂`: the operators of `𝔤𝔩(I₁) ⊕ 𝔤𝔩(I₂)` on the tensor product of a representation of `𝔤𝔩(I₁)` and a
  representation of `𝔤𝔩(I₂)`. They satisfy the commutation relations (`GlRep.satisfies_outerOp`). If both
  representations are irreducible and have finite bases, then this family of operators is irreducible
  (`GlRep.outerOp_irreducible`).
* `GlRep.exists_levi_map`: let `σ` be an irreducible representation of `𝔤𝔩(I)`. Suppose that the weight of the lowest
  vector of `σ`, for an order in which `I₁` comes before `I₂`, consists of the weights of the lowest vectors of
  irreducible representations `σ₁` of `𝔤𝔩(I₁)` and `σ₂` of `𝔤𝔩(I₂)`. Then `σ₁ ⊗ σ₂` is isomorphic to a subspace of `σ`
  that is annihilated by all `E_ib`, `i ∈ I₂`, `b ∈ I₁`. All representations have finite bases.
* `joinOrder e o₁ o₂`: the order of `I` in which `I₁` comes before `I₂`.

*Proofs.* Let `S ≠ 0` be an invariant subspace of `ρ₁ ⊗ ρ₂`. As a representation of `𝔤𝔩(I₁)` the tensor product is a
multiple of `ρ₁`, so `S` contains a vector `v ⊗ z ≠ 0`, where `v` is the highest vector of `ρ₁`. The vectors `z'` with
`v ⊗ z' ∈ S` form an invariant subspace of `ρ₂`, so they are all vectors of `ρ₂`. Then for every `z'` the vectors `u`
with `u ⊗ z' ∈ S` form an invariant subspace of `ρ₁` that contains `v`. So `S` is everything.

For the second theorem let `T` be the subspace of the vectors of `σ` that are annihilated by all `E_ib`. It is invariant
under `𝔤𝔩(I₁) ⊕ 𝔤𝔩(I₂)`, and it contains the lowest vector of `σ`. Every nonzero invariant subspace of `T` contains a
lowest vector of `σ`, which is unique up to a factor. So one can apply `SatisfiesRelations.exists_hom`. The subspaces
that are needed there consist of the vectors in which a given basis vector does not occur. One takes a basis vector that
occurs in the lowest vector. In an irreducible representation such a basis vector does not occur in the images of the
matrix units `E_ab` with `a` before `b`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open LinearOPE

/-! ### Tensor products of representations of two algebras -/

section Outer

variable {K : Type*} [Field K] {I I₁ I₂ : Type*} [DecidableEq I] [DecidableEq I₁] [DecidableEq I₂] {p : I → Parity}
  {p₁ : I₁ → Parity} {p₂ : I₂ → Parity} {J J₁ J₂ : Type*}

/-- The brackets of the matrix units of `𝔤𝔩(I₁) ⊕ 𝔤𝔩(I₂)`, as a list of operator products without vacuum terms. -/
abbrev leviOPE (K : Type*) [CommRing K] (p₁ : I₁ → Parity) (p₂ : I₂ → Parity) :
    LinearOPE K ((I₁ × I₁) ⊕ (I₂ × I₂)) := (glOPE p₁ 0 0).sum (glOPE p₂ 0 0)

/-- **The operators of `𝔤𝔩(I₁) ⊕ 𝔤𝔩(I₂)` on the tensor product** of a representation of `𝔤𝔩(I₁)` and a representation of
`𝔤𝔩(I₂)`: `E (u ⊗ v) = E u ⊗ v` for `E ∈ 𝔤𝔩(I₁)`, and `E (u ⊗ v) = (-1)^(|E||u|) u ⊗ E v` for `E ∈ 𝔤𝔩(I₂)`. -/
def GlRep.outerOp (ρ₁ : GlRep K p₁ J₁) (ρ₂ : GlRep K p₂ J₂) :
    (I₁ × I₁) ⊕ (I₂ × I₂) → Module.End K (J₁ × J₂ →₀ K) :=
  Sum.elim (fun x => mapPair (ρ₁.op x) LinearMap.id) fun y => mapPair (ρ₁.signOp (p₂ y.1 + p₂ y.2)) (ρ₂.op y)

variable (ρ₁ : GlRep K p₁ J₁) (ρ₂ : GlRep K p₂ J₂)

/-- The matrix units of `𝔤𝔩(I₁)` on a tensor product. -/
theorem GlRep.outerOp_inl (x : I₁ × I₁) (u : J₁ →₀ K) (v : J₂ →₀ K) :
    ρ₁.outerOp ρ₂ (.inl x) (coordTensor u v) = coordTensor (ρ₁.op x u) v := mapPair_coordTensor ..

/-- The matrix units of `𝔤𝔩(I₂)` on a tensor product. -/
theorem GlRep.outerOp_inr (y : I₂ × I₂) (u : J₁ →₀ K) (v : J₂ →₀ K) :
    ρ₁.outerOp ρ₂ (.inr y) (coordTensor u v) = coordTensor (ρ₁.signOp (p₂ y.1 + p₂ y.2) u) (ρ₂.op y v) :=
      mapPair_coordTensor ..

omit [DecidableEq I₁] [DecidableEq I₂] in
/-- A family of operators on a tensor product satisfies commutation relations, if the relations hold on the vectors
`u ⊗ v`. -/
private theorem satisfies_of_pair {G : Type*} {c : G → G → K} {l : G → G → G →₀ K}
    {e : G → Module.End K (J₁ × J₂ →₀ K)} (h : ∀ x y u v, e x (e y (coordTensor u v)) = c x y •
      e y (e x (coordTensor u v)) +
      Finsupp.linearCombination K (fun z => e z (coordTensor u v)) (l x y)) : SatisfiesRelations c l e := fun x y w =>
        by
  have h1 : ∀ w, Finsupp.linearCombination K (fun z => e z w) (l x y) = Finsupp.linearCombination K e (l x y) w :=
    fun w => (map_linComb (LinearMap.applyₗ w) e (l x y)).symm
  have h2 : e x ∘ₗ e y = c x y • e y ∘ₗ e x + Finsupp.linearCombination K e (l x y) :=
    linearMap_ext_coordTensor fun u v => by
      rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply, h, h1]
  rw [h1]
  exact LinearMap.congr_fun h2 w

/-- The combinations of vectors with the coefficients of a bracket in `𝔤𝔩(I₁) ⊕ 𝔤𝔩(I₂)`. -/
private theorem linComb_leviOPE {M : Type*} [AddCommGroup M] [Module K M] (f : (I₁ × I₁) ⊕ (I₂ × I₂) → M) :
    (∀ x y, Finsupp.linearCombination K f ((leviOPE K p₁ p₂).lin (.inl x) (.inl y)) =
      (if x.2 = y.1 then f (.inl (x.1, y.2)) else 0) - glSign K p₁ x y • if y.2 = x.1 then f (.inl (y.1, x.2)) else 0) ∧
    (∀ x y, Finsupp.linearCombination K f ((leviOPE K p₁ p₂).lin (.inr x) (.inr y)) =
      (if x.2 = y.1 then f (.inr (x.1, y.2)) else 0) -
        glSign K p₂ x y • if y.2 = x.1 then f (.inr (y.1, x.2)) else 0) := by
  constructor <;> intro x y <;> refine (Finsupp.linearCombination_mapDomain K _ _).trans ?_ <;>
    exact linComb_glBracket _ x y _

/-- The operators on the tensor product satisfy the commutation relations of `𝔤𝔩(I₁) ⊕ 𝔤𝔩(I₂)`. -/
theorem GlRep.satisfies_outerOp : SatisfiesRelations (leviOPE K p₁ p₂).sg (leviOPE K p₁ p₂).lin (ρ₁.outerOp ρ₂) := by
  refine satisfies_of_pair ?_
  rintro (x | x) (y | y) u v
  · rw [(linComb_leviOPE _).1, show (leviOPE K p₁ p₂).sg (.inl x) (.inl y) = glSign K p₁ x y from rfl]
    simp only [outerOp_inl]
    rw [op_op]
    split_ifs <;> simp only [coordTensor_add_left, coordTensor_smul_left, coordTensor_zero_left, sub_eq_add_neg,
      ← neg_smul, smul_zero, neg_zero]
  · rw [show (leviOPE K p₁ p₂).lin (.inl x) (.inr y) = 0 from rfl, map_zero, add_zero, outerOp_inr, outerOp_inl,
      outerOp_inl, outerOp_inr, op_signOp, coordTensor_smul_left,
      show (leviOPE K p₁ p₂).sg (.inl x) (.inr y) = Parity.koszulSign K (p₁ x.1 + p₁ x.2) (p₂ y.1 + p₂ y.2) from rfl,
      Parity.koszulSign_comm]
  · rw [show (leviOPE K p₁ p₂).lin (.inr x) (.inl y) = 0 from rfl, map_zero, add_zero, outerOp_inr, outerOp_inl,
      outerOp_inl, outerOp_inr, op_signOp, coordTensor_smul_left,
      show (leviOPE K p₁ p₂).sg (.inr x) (.inl y) = Parity.koszulSign K (p₂ x.1 + p₂ x.2) (p₁ y.1 + p₁ y.2) from rfl,
      smul_smul, Parity.koszulSign_mul_self, one_smul]
  · rw [(linComb_leviOPE _).2, show (leviOPE K p₁ p₂).sg (.inr x) (.inr y) = glSign K p₂ x y from rfl]
    simp only [outerOp_inr, signOp_signOp]
    rw [op_op, Parity.add_comm (p₂ y.1 + p₂ y.2)]
    have h1 : x.2 = y.1 → p₂ x.1 + p₂ y.2 = p₂ x.1 + p₂ x.2 + (p₂ y.1 + p₂ y.2) := fun h => by
      rw [h, parity_cancel]
    have h2 : y.2 = x.1 → p₂ y.1 + p₂ x.2 = p₂ x.1 + p₂ x.2 + (p₂ y.1 + p₂ y.2) := fun h => by
      rw [h, Parity.add_comm (p₂ x.1 + p₂ x.2), parity_cancel]
    split_ifs with h3 h4 h4
    · rw [h1 h3, h2 h4]
      simp only [coordTensor_add_right, coordTensor_smul_right, sub_eq_add_neg, ← neg_smul]
    · rw [h1 h3]
      simp only [coordTensor_add_right, coordTensor_smul_right, smul_zero, sub_zero]
    · rw [h2 h4]
      simp only [coordTensor_add_right, coordTensor_smul_right, zero_sub, ← neg_smul]
    · simp only [coordTensor_add_right, coordTensor_smul_right, coordTensor_zero_right, smul_zero, sub_zero]

variable {ρ₁ ρ₂} [CharZero K] [Finite I₁] [Finite J₁] [Finite J₂]

omit [CharZero K] [Finite I₁] [Finite J₁] [Finite J₂] in
/-- The tensor product of two vectors different from zero is not zero. -/
theorem coordTensor_ne_zero {v₁ : J₁ →₀ K} {v₂ : J₂ →₀ K} (h₁ : v₁ ≠ 0) (h₂ : v₂ ≠ 0) : coordTensor v₁ v₂ ≠ 0 :=
    fun h => by
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp h₁
  obtain ⟨j', hj'⟩ := Finsupp.ne_iff.mp h₂
  have h3 := DFunLike.congr_fun h (j, j')
  rw [coordTensor_apply] at h3
  exact mul_ne_zero hj hj' h3

omit [Finite I₁] in
/-- **Weight vectors of a balanced representation are homogeneous**, in characteristic zero. Let `|j| = q + |wt_j|` hold
for all basis vectors `j`, where `|w|` is the parity of the sum of the weights `w_i` of the odd indices `i`.
(Irreducible representations have this property by `IsIrreducible.isBalanced`.) Then every vector of the weight `w` has
the parity `q + |w|`. In terms of the sign operators: they multiply the vector by the sign for this parity. -/
theorem GlRep.signOp_eq_smul [Fintype I₁] {J : Type*} {ρ : GlRep K p₁ J} {q : Parity}
    (hq : ∀ j, ρ.par j = q + weightParity p₁ (ρ.wt j)) {w : I₁ → ℤ} {v : J →₀ K} (hv : ρ.HasWeight w v) (s : Parity) :
    ρ.signOp s v = Parity.koszulSign K s (q + weightParity p₁ w) • v := by
  ext j
  rw [signOp_apply, Finsupp.smul_apply, smul_eq_mul]
  by_cases hj : v j = 0
  · rw [hj, mul_zero, mul_zero]
  · rw [hq, hasWeight_iff.mp hv j hj]

/-- **The tensor product of irreducible representations** of `𝔤𝔩(I₁)` and `𝔤𝔩(I₂)` with finite bases over a field of
characteristic zero is irreducible, if `I₁` is finite: zero and the whole space are the only subspaces that are stable
under the matrix units of both algebras. -/
theorem GlRep.outerOp_irreducible (h₁ : ρ₁.IsIrreducible) (h₂ : ρ₂.IsIrreducible) :
    IrreducibleFamily (ρ₁.outerOp ρ₂) := by
  intro S hS
  by_cases hS0 : S = ⊥
  · exact Or.inl hS0
  refine Or.inr (eq_top_iff.mpr ?_)
  -- an order of the indices of `I₁` and a highest vector of `ρ₁`
  have := Fintype.ofFinite I₁
  have ho : IsOrder (Finset.univ : Finset I₁).toList :=
    ⟨Finset.nodup_toList _, fun i => Finset.mem_toList.mpr (Finset.mem_univ i)⟩
  set o := (Finset.univ : Finset I₁).toList
  have : Nonempty J₁ := h₁.1
  obtain ⟨w, v, -, hv⟩ := ρ₁.exists_isHighest ho (S := ⊤) top_ne_bot (fun _ _ _ => trivial) fun _ _ _ _ _ => trivial
  -- as a representation of `𝔤𝔩(I₁)` the tensor product is a multiple of `ρ₁`
  let τ : GlRep K p₁ J₂ := zeroAction K p₁ ρ₂.par
  have hτ : ∀ x u, τ.op x u = 0 := zeroAction_op K p₁ _
  have hop : ∀ x u, (ρ₁.tensor τ).op x u = ρ₁.outerOp ρ₂ (.inl x) u := fun x =>
    LinearMap.congr_fun (linearMap_ext_coordTensor fun u v => by
      rw [tensor_op, hτ, coordTensor_zero_right, add_zero, outerOp_inl])
  obtain ⟨w', u, hu, hu'⟩ := (ρ₁.tensor τ).exists_isHighest ho hS0 (fun i u hu => hop _ u ▸ hS _ u hu)
    fun a b _ u hu => hop _ u ▸ hS _ u hu
  -- a highest vector is `v ⊗ z` for a vector `z`
  obtain ⟨z, hz0, rfl⟩ : ∃ z, z ≠ 0 ∧ u = coordTensor v z := by
    obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hv.ne_zero
    set z := sliceR (Finsupp.lapply j) u with hz
    have hz0 : z ≠ 0 := fun h => hu'.ne_zero (hv.eq_zero_of_sliceR h₁ ho hj hu'.weight hu'.raise h)
    have hw : w' = w := by
      rw [← hasWeight_iff.mp hv.weight j hj]
      funext i
      have h1 := hu'.weight.sliceR j i
      rw [hτ] at h1
      have h2 := (smul_eq_zero.mp h1.symm).resolve_right hz0
      exact sub_eq_zero.mp (by exact_mod_cast h2)
    subst hw
    have h3 : ∀ x, (ρ₁.tensor τ).op x (coordTensor v ((v j)⁻¹ • z)) = coordTensor (ρ₁.op x v) ((v j)⁻¹ • z) := fun x =>
      by
      rw [tensor_op, hτ, coordTensor_zero_right, add_zero]
    refine ⟨(v j)⁻¹ • z, smul_ne_zero (inv_ne_zero hj) hz0, sub_eq_zero.mp ?_⟩
    refine hv.eq_zero_of_sliceR h₁ ho hj (σ := τ) (w' := w') (fun i => ?_) (ho.pairwise_iff.mpr fun a b hab => ?_) ?_
    · rw [map_sub, hu'.weight i, h3, hv.weight i, coordTensor_smul_left, smul_sub]
    · rw [map_sub, ho.pairwise_iff.mp hu'.raise a b hab, h3, ho.pairwise_iff.mp hv.raise a b hab, coordTensor_zero_left,
        sub_zero]
    · rw [map_sub, sliceR_coordTensor, ← hz, Finsupp.lapply_apply, smul_smul, mul_inv_cancel₀ hj, one_smul, sub_self]
  -- the vectors `z` with `v ⊗ z ∈ S`, and then the vectors `u` with `u ⊗ z ∈ S`, are everything
  obtain ⟨q, hq⟩ : ∃ q, ∀ s, ρ₁.signOp s v = Parity.koszulSign K s q • v := by
    obtain ⟨q, hq⟩ := h₁.isBalanced
    exact ⟨_, signOp_eq_smul hq hv.weight⟩
  let P : (J₁ →₀ K) →ₗ[K] (J₂ →₀ K) →ₗ[K] (J₁ × J₂ →₀ K) :=
    LinearMap.mk₂ K coordTensor coordTensor_add_left coordTensor_smul_left coordTensor_add_right coordTensor_smul_right
  have h3 : S.comap (P v) = ⊤ := by
    refine (h₂.2 _ fun y z hz => ?_).resolve_left fun h => hz0 ?_
    · have h4 := S.smul_mem (Parity.koszulSign K (p₂ y.1 + p₂ y.2) q) (hS (.inr y) _ hz)
      change _ • ρ₁.outerOp ρ₂ (.inr y) (coordTensor v z) ∈ S at h4
      rwa [outerOp_inr, hq, coordTensor_smul_left, smul_smul, Parity.koszulSign_mul_self, one_smul] at h4
    · have h4 : z ∈ S.comap (P v) := hu
      rwa [h, Submodule.mem_bot] at h4
  have h4 : ∀ z, S.comap (P.flip z) = ⊤ := fun z => by
    refine (h₁.2 _ fun x u hu => ?_).resolve_left fun h => hv.ne_zero ?_
    · have h5 := hS (.inl x) _ hu
      change ρ₁.outerOp ρ₂ (.inl x) (coordTensor u z) ∈ S at h5
      rwa [outerOp_inl] at h5
    · have h5 : z ∈ S.comap (P v) := h3 ▸ Submodule.mem_top
      have h6 : v ∈ S.comap (P.flip z) := h5
      rwa [h, Submodule.mem_bot] at h6
  intro x _
  induction x using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  | single j c =>
    have h5 : Finsupp.single j.1 c ∈ S.comap (P.flip (Finsupp.single j.2 1)) := h4 _ ▸ Submodule.mem_top
    have h6 : coordTensor (Finsupp.single j.1 c) (Finsupp.single j.2 1) ∈ S := h5
    rwa [coordTensor_single, mul_one] at h6

end Outer

/-! ### The block diagonal subalgebra -/

section Levi

variable {K : Type*} [Field K] {I I₁ I₂ : Type*} [DecidableEq I] [DecidableEq I₁] [DecidableEq I₂] {p : I → Parity}
  {p₁ : I₁ → Parity} {p₂ : I₂ → Parity}

/-- The matrix units of the block diagonal subalgebra `𝔤𝔩(I₁) ⊕ 𝔤𝔩(I₂)` of `𝔤𝔩(I)`, for a decomposition
`e : I ≃ I₁ ⊕ I₂` of the set of indices. -/
def leviUnit (e : I ≃ I₁ ⊕ I₂) : (I₁ × I₁) ⊕ (I₂ × I₂) → I × I :=
  Sum.elim (fun x => (e.symm (.inl x.1), e.symm (.inl x.2))) fun y => (e.symm (.inr y.1), e.symm (.inr y.2))

/-- Operators with the commutation relations of the matrix units of `𝔤𝔩(I)` define operators with the commutation
relations of `𝔤𝔩(I₁) ⊕ 𝔤𝔩(I₂)`. -/
theorem SatisfiesRelations.levi {V : Type*} [AddCommGroup V] [Module K V] {f : I × I → Module.End K V}
    (hf : SatisfiesRelations (glSign K p) (glBracket p) f) (e : I ≃ I₁ ⊕ I₂) (hp : ∀ a, p a = Sum.elim p₁ p₂ (e a)) :
    SatisfiesRelations (leviOPE K p₁ p₂).sg (leviOPE K p₁ p₂).lin fun x => f (leviUnit e x) := by
  have hl : ∀ b, p (e.symm (.inl b)) = p₁ b := fun b => by rw [hp, e.apply_symm_apply]; rfl
  have hr : ∀ i, p (e.symm (.inr i)) = p₂ i := fun i => by rw [hp, e.apply_symm_apply]; rfl
  rintro (x | x) (y | y) v
  · rw [(linComb_leviOPE _).1, show (leviOPE K p₁ p₂).sg (.inl x) (.inl y) = glSign K p₁ x y from rfl]
    refine (hf _ _ v).trans ?_
    rw [linComb_glBracket]
    simp only [leviUnit, Sum.elim_inl, glSign, hl, e.symm.injective.eq_iff, Sum.inl_injective.eq_iff]
  · rw [show (leviOPE K p₁ p₂).lin (.inl x) (.inr y) = 0 from rfl, map_zero,
      show (leviOPE K p₁ p₂).sg (.inl x) (.inr y) = Parity.koszulSign K (p₁ x.1 + p₁ x.2) (p₂ y.1 + p₂ y.2) from rfl]
    refine (hf _ _ v).trans ?_
    rw [linComb_glBracket]
    simp only [leviUnit, Sum.elim_inl, Sum.elim_inr, glSign, hl, hr, e.symm.injective.eq_iff, reduceCtorEq, ite_false,
      smul_zero, sub_zero]
  · rw [show (leviOPE K p₁ p₂).lin (.inr x) (.inl y) = 0 from rfl, map_zero,
      show (leviOPE K p₁ p₂).sg (.inr x) (.inl y) = Parity.koszulSign K (p₂ x.1 + p₂ x.2) (p₁ y.1 + p₁ y.2) from rfl]
    refine (hf _ _ v).trans ?_
    rw [linComb_glBracket]
    simp only [leviUnit, Sum.elim_inl, Sum.elim_inr, glSign, hl, hr, e.symm.injective.eq_iff, reduceCtorEq, ite_false,
      smul_zero, sub_zero]
  · rw [(linComb_leviOPE _).2, show (leviOPE K p₁ p₂).sg (.inr x) (.inr y) = glSign K p₂ x y from rfl]
    refine (hf _ _ v).trans ?_
    rw [linComb_glBracket]
    simp only [leviUnit, Sum.elim_inr, glSign, hr, e.symm.injective.eq_iff, Sum.inr_injective.eq_iff]

/-- The order of `I` in which the indices of `I₁` come before those of `I₂`. -/
def joinOrder (e : I ≃ I₁ ⊕ I₂) (o₁ : List I₁) (o₂ : List I₂) : List I :=
  o₁.map (fun b => e.symm (.inl b)) ++ o₂.map fun i => e.symm (.inr i)

omit [DecidableEq I] [DecidableEq I₁] [DecidableEq I₂] in
/-- A relation for the pairs of indices in this order. -/
theorem pairwise_joinOrder {e : I ≃ I₁ ⊕ I₂} {o₁ : List I₁} {o₂ : List I₂} (R : I → I → Prop) :
    (joinOrder e o₁ o₂).Pairwise R ↔ o₁.Pairwise (fun b c => R (e.symm (.inl b)) (e.symm (.inl c))) ∧
      o₂.Pairwise (fun i j => R (e.symm (.inr i)) (e.symm (.inr j))) ∧
        ∀ b ∈ o₁, ∀ i ∈ o₂, R (e.symm (.inl b)) (e.symm (.inr i)) := by
  rw [joinOrder, List.pairwise_append, List.pairwise_map, List.pairwise_map]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

omit [DecidableEq I] [DecidableEq I₁] [DecidableEq I₂] in
/-- The list `joinOrder e o₁ o₂` is an order of `I`. -/
theorem isOrder_joinOrder (e : I ≃ I₁ ⊕ I₂) {o₁ : List I₁} {o₂ : List I₂} (h₁ : IsOrder o₁) (h₂ : IsOrder o₂) :
    IsOrder (joinOrder e o₁ o₂) := by
  constructor
  · rw [List.Nodup, pairwise_joinOrder]
    refine ⟨h₁.nodup.imp fun h => ?_, h₂.nodup.imp fun h => ?_, fun b _ i _ => ?_⟩
    · simpa [e.symm.injective.eq_iff] using h
    · simpa [e.symm.injective.eq_iff] using h
    · simp [e.symm.injective.eq_iff]
  · intro a
    rw [joinOrder, List.mem_append, List.mem_map, List.mem_map]
    rcases h : e a with b | i
    · exact Or.inl ⟨b, h₁.mem b, by rw [← h, e.symm_apply_apply]⟩
    · exact Or.inr ⟨i, h₂.mem i, by rw [← h, e.symm_apply_apply]⟩

/-! ### The subrepresentation of the block diagonal subalgebra -/

variable [CharZero K] {J J₁ J₂ : Type*} [Finite J] [Finite J₁] [Finite J₂] [Finite I₁] {σ : GlRep K p J}
  {σ₁ : GlRep K p₁ J₁} {σ₂ : GlRep K p₂ J₂} {o₁ : List I₁} {o₂ : List I₂} {w₁ : I₁ → ℤ} {w₂ : I₂ → ℤ}
  {v : J →₀ K} {v₁ : J₁ →₀ K} {v₂ : J₂ →₀ K}

omit [Finite J] in
/-- In an irreducible representation the basis vectors in a lowest vector do not occur in the images of the matrix units
`E_ab` with `a` before `b`. -/
private theorem GlRep.IsLowest.op_apply_eq_zero {o : List I} {w : I → ℤ} (hv : σ.IsLowest o w v) (hσ : σ.IsIrreducible)
    (ho : IsOrder o) {j : J} (hj : v j ≠ 0) {a b : I} (hab : o.idxOf a < o.idxOf b) (u : J →₀ K) :
    σ.op (a, b) u j = 0 :=
  (isLowest_iff.mp hv).op_apply_eq_zero hσ ho.reverse hj (ho.reverse_lt hab) u

omit [CharZero K] [Finite I₁] in
/-- The eigenvalues of the matrix units `E_ab` of the two algebras, `a` not before `b`, on a vector that is a lowest
vector for both algebras. -/
private theorem leviOp_eq_smul {V : Type*} [AddCommGroup V] [Module K V]
    {f : (I₁ × I₁) ⊕ (I₂ × I₂) → Module.End K V} {u : V} (h₁ : IsOrder o₁) (h₂ : IsOrder o₂)
    (hw₁ : ∀ b, f (.inl (b, b)) u = (w₁ b : K) • u) (hw₂ : ∀ i, f (.inr (i, i)) u = (w₂ i : K) • u)
    (hl₁ : ∀ a b, o₁.idxOf b < o₁.idxOf a → f (.inl (a, b)) u = 0)
    (hl₂ : ∀ a b, o₂.idxOf b < o₂.idxOf a → f (.inr (a, b)) u = 0) (x : (I₁ × I₁) ⊕ (I₂ × I₂))
    (hx : ¬Sum.elim (fun x => o₁.idxOf x.1 < o₁.idxOf x.2) (fun x => o₂.idxOf x.1 < o₂.idxOf x.2) x) :
    f x u = Sum.elim (fun x : I₁ × I₁ => if x.1 = x.2 then (w₁ x.1 : K) else 0)
      (fun x : I₂ × I₂ => if x.1 = x.2 then (w₂ x.1 : K) else 0) x • u := by
  rcases x with x | y
  · exact lowest_eq_smul (e := fun x => f (.inl x)) h₁ hw₁ hl₁ x hx
  · exact lowest_eq_smul (e := fun x => f (.inr x)) h₂ hw₂ hl₂ y hx

/-- **The part of an irreducible representation that is annihilated by one block.** Let `I = I₁ ⊔ I₂`, and let `σ`,
`σ₁`, `σ₂` be irreducible representations of `𝔤𝔩(I)`, `𝔤𝔩(I₁)`, `𝔤𝔩(I₂)` with finite bases. Suppose that the weight of
the lowest vector of `σ`, for an order in which `I₁` comes before `I₂`, consists of the weights of the lowest vectors of
`σ₁` and `σ₂`. Then there is an injective linear map `ι : σ₁ ⊗ σ₂ → σ` that commutes with `𝔤𝔩(I₁) ⊕ 𝔤𝔩(I₂)`, and all
`E_ib`, `i ∈ I₂`, `b ∈ I₁`, annihilate its values. It maps the product `v₁ ⊗ v₂` of the lowest vectors to the lowest
vector `v` of `σ`. -/
theorem GlRep.exists_levi_map (e : I ≃ I₁ ⊕ I₂) (hp : ∀ a, p a = Sum.elim p₁ p₂ (e a)) (hσ : σ.IsIrreducible)
    (hσ₁ : σ₁.IsIrreducible) (hσ₂ : σ₂.IsIrreducible) (h₁ : IsOrder o₁) (h₂ : IsOrder o₂)
    (hv : σ.IsLowest (joinOrder e o₁ o₂) (fun a => Sum.elim w₁ w₂ (e a)) v) (hv₁ : σ₁.IsLowest o₁ w₁ v₁)
    (hv₂ : σ₂.IsLowest o₂ w₂ v₂) : ∃ ι : (J₁ × J₂ →₀ K) →ₗ[K] (J →₀ K), Function.Injective ι ∧
      (∀ x u, ι (σ₁.outerOp σ₂ x u) = σ.op (leviUnit e x) (ι u)) ∧
        (∀ i b u, σ.op (e.symm (.inr i), e.symm (.inl b)) (ι u) = 0) ∧ ι (coordTensor v₁ v₂) = v := by
  have ho := isOrder_joinOrder e h₁ h₂
  -- the vectors that are annihilated by the block
  let T : Submodule K (J →₀ K) :=
    ⨅ (i : I₂) (b : I₁), LinearMap.ker (σ.op (e.symm (.inr i), e.symm (.inl b)))
  have hT : ∀ u, u ∈ T ↔ ∀ i b, σ.op (e.symm (.inr i), e.symm (.inl b)) u = 0 := fun u => by
    simp only [T, Submodule.mem_iInf, LinearMap.mem_ker]
  have hTinv : IsInvariantUnder (fun x => σ.op (leviUnit e x)) T := fun x u hu => (hT _).mpr fun i b => by
    have hu' := (hT u).mp hu
    rw [op_op, hu', map_zero, smul_zero, zero_add]
    rcases x with x | y <;> simp only [leviUnit, Sum.elim_inl, Sum.elim_inr, e.symm.injective.eq_iff, reduceCtorEq,
      ite_false, smul_zero, sub_zero, hu', ite_self]
  obtain ⟨hl₁, hl₂, hl⟩ := (pairwise_joinOrder _).mp hv.lower
  have hvT : v ∈ T := (hT v).mpr fun i b => hl b (h₁.mem b) i (h₂.mem i)
  -- every nonzero invariant subspace of `T` contains the lowest vector
  have hcyc : ∀ S ≤ T, IsInvariantUnder (fun x => σ.op (leviUnit e x)) S → S ≠ ⊥ → v ∈ S := fun S hST hS hS0 => by
    have h3 : (joinOrder e o₁ o₂).Pairwise fun a b => ∀ u ∈ S, σ.op (b, a) u ∈ S :=
      (pairwise_joinOrder _).mpr ⟨List.pairwise_of_forall fun b c u hu => hS (.inl (c, b)) u hu,
        List.pairwise_of_forall fun i j u hu => hS (.inr (j, i)) u hu,
        fun b _ i _ u hu => by rw [(hT u).mp (hST hu)]; exact zero_mem _⟩
    obtain ⟨w', u, hu, hu'⟩ := σ.exists_isHighest ho.reverse hS0 (fun a u hu => by
      rcases h : e a with b | i
      · have h4 := hS (.inl (b, b)) u hu
        simpa only [leviUnit, Sum.elim_inl, ← h, e.symm_apply_apply] using h4
      · have h4 := hS (.inr (i, i)) u hu
        simpa only [leviUnit, Sum.elim_inr, ← h, e.symm_apply_apply] using h4)
      (ho.reverse.pairwise_iff.mp (List.pairwise_reverse.mpr h3))
    obtain ⟨-, c, hc, rfl⟩ := (isLowest_iff.mp hv).unique hσ ho.reverse hu'
    have h4 := S.smul_mem c⁻¹ hu
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h4
  -- the weights of the two vectors
  have hw₁ : ∀ b, σ.op (leviUnit e (.inl (b, b))) v = (w₁ b : K) • v := fun b => by
    have h3 := hv.weight (e.symm (.inl b))
    rwa [e.apply_symm_apply] at h3
  have hw₂ : ∀ i, σ.op (leviUnit e (.inr (i, i))) v = (w₂ i : K) • v := fun i => by
    have h3 := hv.weight (e.symm (.inr i))
    rwa [e.apply_symm_apply] at h3
  have hu₁ : ∀ b, σ₁.outerOp σ₂ (.inl (b, b)) (coordTensor v₁ v₂) = (w₁ b : K) • coordTensor v₁ v₂ := fun b => by
    rw [outerOp_inl, hv₁.weight b, coordTensor_smul_left]
  have hu₂ : ∀ i, σ₁.outerOp σ₂ (.inr (i, i)) (coordTensor v₁ v₂) = (w₂ i : K) • coordTensor v₁ v₂ := fun i => by
    rw [outerOp_inr, hv₂.weight i, Parity.add_self, signOp_even, coordTensor_smul_right]
  -- the basis vectors that occur in them do not occur in the images of the matrix units `E_ab` with `a` before `b`
  let low : (I₁ × I₁) ⊕ (I₂ × I₂) → Prop :=
    Sum.elim (fun x => o₁.idxOf x.1 < o₁.idxOf x.2) fun x => o₂.idxOf x.1 < o₂.idxOf x.2
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hv.ne_zero
  obtain ⟨j₁, hj₁⟩ := Finsupp.ne_iff.mp hv₁.ne_zero
  obtain ⟨j₂, hj₂⟩ := Finsupp.ne_iff.mp hv₂.ne_zero
  have hlow : ∀ x, low x → ∀ u, σ.op (leviUnit e x) u j = 0 := by
    obtain ⟨h3, h4, -⟩ := (pairwise_joinOrder _).mp (ho.pairwise_iff.mpr fun a b hab =>
      hv.op_apply_eq_zero hσ ho hj hab)
    rintro (x | x) hx
    · exact h₁.pairwise_iff.mp h3 x.1 x.2 hx
    · exact h₂.pairwise_iff.mp h4 x.1 x.2 hx
  have hlow' : ∀ x, low x → ∀ u, σ₁.outerOp σ₂ x u (j₁, j₂) = 0 := fun x hx =>
    LinearMap.congr_fun (linearMap_ext_coordTensor (f := Finsupp.lapply (j₁, j₂) ∘ₗ σ₁.outerOp σ₂ x)
      (g := (0 : _ →ₗ[K] K))
      fun u u' => by
        rw [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lapply_apply]
        rcases x with x | x
        · rw [outerOp_inl, coordTensor_apply, hv₁.op_apply_eq_zero hσ₁ h₁ hj₁ hx, zero_mul]
        · rw [outerOp_inr, coordTensor_apply, hv₂.op_apply_eq_zero hσ₂ h₂ hj₂ hx, mul_zero])
  obtain ⟨ι, h3, h4, h5, h6⟩ := (σ₁.satisfies_outerOp σ₂).exists_hom (σ.satisfies_op.levi e hp)
    (outerOp_irreducible hσ₁ hσ₂) low (leviOp_eq_smul h₁ h₂ hu₁ hu₂
      (fun a b hab => by rw [outerOp_inl, h₁.pairwise_iff.mp hv₁.lower b a hab, coordTensor_zero_left])
      fun a b hab => by rw [outerOp_inr, h₂.pairwise_iff.mp hv₂.lower b a hab, coordTensor_zero_right])
    (leviOp_eq_smul h₁ h₂ hw₁ hw₂ (fun a b hab => h₁.pairwise_iff.mp hl₁ b a hab)
      fun a b hab => h₂.pairwise_iff.mp hl₂ b a hab)
    (N := LinearMap.ker (Finsupp.lapply (j₁, j₂))) (N' := LinearMap.ker (Finsupp.lapply j)) (fun x hx => hlow' x hx _)
    (fun x hx => hlow x hx _) (fun x hx u _ => hlow' x hx u) (fun x hx u _ => hlow x hx u)
    (by rw [LinearMap.mem_ker, Finsupp.lapply_apply, coordTensor_apply]; exact mul_ne_zero hj₁ hj₂) hj hTinv hvT hcyc
  exact ⟨ι, h3, h4, fun i b u => (hT _).mp (h6 u) i b, h5⟩

end Levi

end VertexAlgebraTools
