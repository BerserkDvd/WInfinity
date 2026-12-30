module

public import VertexAlgebraTools.OperatorProducts.Commutants
public import VertexAlgebraTools.OperatorProducts.ConformalWeights
public import VertexAlgebraTools.Constructions.SuperTensorInclusions

import Mathlib.Tactic.Ring

/-!
# Tensor products of vertex superalgebras with linear operator products

`D₁.sum D₂` has the generators of `D₁` and of `D₂`, with trivial operator products between them. Its vertex superalgebra
is the tensor product: `tensorEquiv : (D₁.sum D₂).Voa ≃ D₁.Voa ⊗ D₂.Voa`, and the map to the right is a homomorphism of
vertex superalgebras (`toTensor`). So everything that is proved for `Voa D` (weights, words, bases) holds for tensor
products of affine vertex superalgebras, free pairs and ghosts.

If two families `φ`, `ψ` in two vertex superalgebras have the same generators and the same linear terms in their
operator products, then so does the diagonal family `φ a ⊗ 1 + 1 ⊗ ψ a` (`LinearOPE.HasOPE.total`). The levels are
added. For currents of `𝔤𝔩(M|L)` this is `glOPE_total`.

*Sources.* For tensor products of vertex algebras over commutative rings see Theorem 6.19 of Mason, arXiv:1707.00328. A
related theorem on two commuting subalgebras is Proposition 4.3.6 of Li, arXiv:hep-th/9406185.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra
open scoped TensorProduct

namespace LinearOPE

section Data

variable {R G₁ G₂ : Type*} [CommRing R] (D₁ : LinearOPE R G₁) (D₂ : LinearOPE R G₂)

/-- The union of two lists of operator products, with trivial products between the two families. -/
def sum : LinearOPE R (G₁ ⊕ G₂) where
  par := Sum.elim D₁.par D₂.par
  lin
    | .inl a, .inl b => (D₁.lin a b).mapDomain Sum.inl
    | .inr a, .inr b => (D₂.lin a b).mapDomain Sum.inr
    | _, _ => 0
  simple
    | .inl a, .inl b => D₁.simple a b
    | .inr a, .inr b => D₂.simple a b
    | _, _ => 0
  double
    | .inl a, .inl b => D₁.double a b
    | .inr a, .inr b => D₂.double a b
    | _, _ => 0
  lin_par x y c hc := by
    classical
    rcases x with a | a <;> rcases y with b | b
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
      exact D₁.lin_par a b d hd
    · simp at hc
    · simp at hc
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
      exact D₂.lin_par a b d hd
  simple_par x y h := by
    rcases x with a | a <;> rcases y with b | b
    · exact D₁.simple_par a b h
    · rfl
    · rfl
    · exact D₂.simple_par a b h
  double_par x y h := by
    rcases x with a | a <;> rcases y with b | b
    · exact D₁.double_par a b h
    · rfl
    · rfl
    · exact D₂.double_par a b h

/-- The weights for the union of two lists, if the weights of the two lists have the same unit. -/
def Weight.sum {D₁ : LinearOPE R G₁} {D₂ : LinearOPE R G₂} (w₁ : Weight D₁) (w₂ : Weight D₂)
    (h : w₁.scale = w₂.scale) : Weight (D₁.sum D₂) where
  scale := w₁.scale
  wt := Sum.elim w₁.wt w₂.wt
  lin x y c hc := by
    classical
    rcases x with a | a <;> rcases y with b | b
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
      exact w₁.lin a b d hd
    · simp [LinearOPE.sum] at hc
    · simp [LinearOPE.sum] at hc
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
      rw [h]
      exact w₂.lin a b d hd
  simple x y hxy := by
    rcases x with a | a <;> rcases y with b | b
    · exact w₁.simple a b hxy
    · rfl
    · rfl
    · exact w₂.simple a b (by rwa [h] at hxy)
  double x y hxy := by
    rcases x with a | a <;> rcases y with b | b
    · exact w₁.double a b hxy
    · rfl
    · rfl
    · exact w₂.double a b (by rwa [h] at hxy)

end Data

variable {R G₁ G₂ W : Type*} [CommRing R] [Algebra ℚ R] {D₁ : LinearOPE R G₁} {D₂ : LinearOPE R G₂}
  [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W] {φ₁ : G₁ → W} {φ₂ : G₂ → W}

/-- If two families with the operator products `D₁` and `D₂` commute, their union has the operator products
`D₁.sum D₂`. -/
theorem HasOPE.sum (h₁ : HasOPE D₁ φ₁) (h₂ : HasOPE D₂ φ₂)
    (hc : ∀ a b (n : ℕ), prod (𝕜 := R) (n : ℤ) (φ₁ a) (φ₂ b) = 0) : HasOPE (D₁.sum D₂) (Sum.elim φ₁ φ₂) := by
  have hc' : ∀ a b (n : ℕ), prod (𝕜 := R) (n : ℤ) (φ₂ b) (φ₁ a) = 0 := fun a b n =>
    super_prod_nonneg_symm (h₁.homog a) (h₂.homog b) (hc a b) n
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (a | a)
    · exact h₁.homog a
    · exact h₂.homog a
  · rintro (a | a) (b | b)
    · refine (h₁.zero a b).trans ?_
      change _ = Finsupp.linearCombination R _ (Finsupp.mapDomain _ _) + _
      rw [Finsupp.linearCombination_mapDomain]
      rfl
    · refine (hc a b 0).trans ?_
      change _ = Finsupp.linearCombination R _ 0 + (0 : R) • _
      rw [map_zero, zero_smul, add_zero]
    · refine (hc' b a 0).trans ?_
      change _ = Finsupp.linearCombination R _ 0 + (0 : R) • _
      rw [map_zero, zero_smul, add_zero]
    · refine (h₂.zero a b).trans ?_
      change _ = Finsupp.linearCombination R _ (Finsupp.mapDomain _ _) + _
      rw [Finsupp.linearCombination_mapDomain]
      rfl
  · rintro (a | a) (b | b)
    · exact h₁.one a b
    · exact (hc a b 1).trans (zero_smul R _).symm
    · exact (hc' b a 1).trans (zero_smul R _).symm
    · exact h₂.one a b
  · rintro (a | a) (b | b) n hn
    · exact h₁.ge_two a b n hn
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
      exact hc a b k
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
      exact hc' b a k
    · exact h₂.ge_two a b n hn

/-- The generators of `D₁` in a family with the operator products `D₁.sum D₂` have the operator products `D₁`. -/
theorem HasOPE.inl {φ : G₁ ⊕ G₂ → W} (h : HasOPE (D₁.sum D₂) φ) : HasOPE D₁ fun a => φ (.inl a) :=
  h.restrict_of .inl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

/-- The generators of `D₂` in a family with the operator products `D₁.sum D₂` have the operator products `D₂`. -/
theorem HasOPE.inr {φ : G₁ ⊕ G₂ → W} (h : HasOPE (D₁.sum D₂) φ) : HasOPE D₂ fun a => φ (.inr a) :=
  h.restrict_of .inr (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

/-- The generators of `D₁` and of `D₂` have regular operator products with each other. -/
theorem HasOPE.inl_inr {φ : G₁ ⊕ G₂ → W} (h : HasOPE (D₁.sum D₂) φ) (a : G₁) (b : G₂) (n : ℕ) :
    prod (𝕜 := R) (n : ℤ) (φ (.inl a)) (φ (.inr b)) = 0 := h.comm_of_eq_zero rfl rfl rfl n

/-- If the generators of two families commute, the images of the two algebras commute. -/
theorem lift_comm (h₁ : HasOPE D₁ φ₁) (h₂ : HasOPE D₂ φ₂)
    (hc : ∀ a b (n : ℕ), prod (𝕜 := R) (n : ℤ) (φ₁ a) (φ₂ b) = 0) (u : D₁.Voa) (v : D₂.Voa) (n : ℕ) :
    prod (𝕜 := R) (n : ℤ) (h₁.lift u) (h₂.lift v) = 0 := by
  have key : ∀ (p q : Parity) (n : ℕ), prod (𝕜 := R) (n : ℤ) (h₁.lift (proj (𝕜 := R) p u))
      (h₂.lift (proj (𝕜 := R) q v)) = 0 := by
    intro p q
    have hu : proj (𝕜 := R) p (h₁.lift (proj (𝕜 := R) p u)) = h₁.lift (proj (𝕜 := R) p u) := by
      rw [← VertexAlgHom.map_proj, proj_self]
    have hv : proj (𝕜 := R) q (h₂.lift (proj (𝕜 := R) q v)) = h₂.lift (proj (𝕜 := R) q v) := by
      rw [← VertexAlgHom.map_proj, proj_self]
    refine super_prod_nonneg_symm hv hu fun n => ?_
    refine (mem_commutant_iff_lift h₂).mp (mem_commutant.mpr fun b => ?_) _ n
    exact super_prod_nonneg_symm hu (h₂.homog b) fun n =>
      (mem_commutant_iff_lift h₁).mp (mem_commutant.mpr fun a => hc a b) _ n
  have e1 := proj_add (𝕜 := R) u
  have e2 := proj_add (𝕜 := R) v
  rw [← e1, ← e2]
  simp only [map_add, LinearMap.add_apply, key, add_zero]

/-! ### The isomorphism with the tensor product -/

section Tensor

variable (D₁ D₂)

/-- The homomorphism `Voa (D₁.sum D₂) → Voa D₁ ⊗ Voa D₂`. -/
def toTensor : VertexAlgHom R (D₁.sum D₂).Voa (D₁.Voa ⊗[R] D₂.Voa) :=
  (((gen_hasOPE D₁).map (VertexAlgebraTools.tensorInlHom (𝕜 := R) (V := D₁.Voa) (W := D₂.Voa))).sum
    ((gen_hasOPE D₂).map (VertexAlgebraTools.tensorInrHom (𝕜 := R) (V := D₁.Voa) (W := D₂.Voa)))
    fun _ _ n => VertexAlgebraTools.tensor_prod_left_right_nonneg (Int.natCast_nonneg n) _ _).lift

/-- The generator `a` of `D₁` is mapped to `a ⊗ 1`. -/
theorem toTensor_inl (a : G₁) : toTensor D₁ D₂ (Voa.gen _ (.inl a)) = Voa.gen D₁ a ⊗ₜ vac (𝕜 := R) :=
  HasOPE.lift_gen _ _

/-- The generator `b` of `D₂` is mapped to `1 ⊗ b`. -/
theorem toTensor_inr (b : G₂) : toTensor D₁ D₂ (Voa.gen _ (.inr b)) = vac (𝕜 := R) ⊗ₜ Voa.gen D₂ b :=
  HasOPE.lift_gen _ _

/-- The homomorphism from the algebra of `D₁` to the algebra of `D₁.sum D₂`. -/
def inlHom : VertexAlgHom R D₁.Voa (D₁.sum D₂).Voa := (gen_hasOPE (D₁.sum D₂)).inl.lift

/-- The homomorphism from the algebra of `D₂` to the algebra of `D₁.sum D₂`. -/
def inrHom : VertexAlgHom R D₂.Voa (D₁.sum D₂).Voa := (gen_hasOPE (D₁.sum D₂)).inr.lift

/-- The images of the algebras of `D₁` and `D₂` have regular operator products with each other. -/
theorem inlHom_inrHom_comm (u : D₁.Voa) (v : D₂.Voa) (n : ℕ) :
    prod (𝕜 := R) (n : ℤ) (inlHom D₁ D₂ u) (inrHom D₁ D₂ v) = 0 :=
  lift_comm _ _ (gen_hasOPE (D₁.sum D₂)).inl_inr u v n

/-- The inverse map `u ⊗ v ↦ u₍₋₁₎v`. -/
def ofTensor : D₁.Voa ⊗[R] D₂.Voa →ₗ[R] (D₁.sum D₂).Voa :=
  TensorProduct.lift (((prod (𝕜 := R) (V := (D₁.sum D₂).Voa) (-1)).compl₂ (inrHom D₁ D₂).toLinearMap).comp
    (inlHom D₁ D₂).toLinearMap)

/-- The value of `ofTensor` on `u ⊗ v` is the normally ordered product. -/
theorem ofTensor_tmul (u : D₁.Voa) (v : D₂.Voa) :
    ofTensor D₁ D₂ (u ⊗ₜ v) = prod (𝕜 := R) (-1) (inlHom D₁ D₂ u) (inrHom D₁ D₂ v) := rfl

/-- `toTensor` is a left inverse of `ofTensor`. -/
theorem toTensor_ofTensor (t : D₁.Voa ⊗[R] D₂.Voa) : toTensor D₁ D₂ (ofTensor D₁ D₂ t) = t := by
  have h1 : (toTensor D₁ D₂).comp (inlHom D₁ D₂) = VertexAlgebraTools.tensorInlHom :=
    Voa.hom_ext fun a => by
      change toTensor D₁ D₂ (inlHom D₁ D₂ _) = _
      rw [inlHom, HasOPE.lift_gen, toTensor_inl]; rfl
  have h2 : (toTensor D₁ D₂).comp (inrHom D₁ D₂) = VertexAlgebraTools.tensorInrHom :=
    Voa.hom_ext fun a => by
      change toTensor D₁ D₂ (inrHom D₁ D₂ _) = _
      rw [inrHom, HasOPE.lift_gen, toTensor_inr]; rfl
  induction t using TensorProduct.inductionOn with
  | tmul u v =>
    have e1 : toTensor D₁ D₂ (inlHom D₁ D₂ u) = u ⊗ₜ vac (𝕜 := R) := DFunLike.congr_fun h1 u
    have e2 : toTensor D₁ D₂ (inrHom D₁ D₂ v) = vac (𝕜 := R) ⊗ₜ v := DFunLike.congr_fun h2 v
    rw [ofTensor_tmul, VertexAlgHom.map_prod, e1, e2, VertexAlgebraTools.tensor_prod_vac_right_tmul,
      prod_vac_neg_one]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- `ofTensor` intertwines the modes of the generators of the first factor. -/
theorem ofTensor_inl (a : G₁) (m : ℤ) (t : D₁.Voa ⊗[R] D₂.Voa) :
    ofTensor D₁ D₂ (prod (𝕜 := R) m (Voa.gen D₁ a ⊗ₜ vac (𝕜 := R)) t) =
      Voa.op _ (.inl a) m (ofTensor D₁ D₂ t) := by
  have key : ∀ (q : Parity) (u : D₁.Voa) (v : D₂.Voa), proj (𝕜 := R) q u = u →
      ofTensor D₁ D₂ (prod (𝕜 := R) m (Voa.gen D₁ a ⊗ₜ vac (𝕜 := R)) (u ⊗ₜ v)) =
        Voa.op _ (.inl a) m (ofTensor D₁ D₂ (u ⊗ₜ v)) := by
    intro q u v hu
    have hu' : proj (𝕜 := R) q (inlHom D₁ D₂ u) = inlHom D₁ D₂ u := by rw [← VertexAlgHom.map_proj, hu]
    have hg : inlHom D₁ D₂ (Voa.gen D₁ a) = Voa.gen _ (.inl a) := HasOPE.lift_gen _ _
    rw [VertexAlgebraTools.tensor_prod_vac_right_tmul, ofTensor_tmul, ofTensor_tmul, VertexAlgHom.map_prod, hg,
      borcherds_iterate (𝕜 := R) _ _ _ (Voa.gen_homog (D₁.sum D₂) (.inl a)) hu', finiteSum_eq_single 0]
    · have h0 : prod (𝕜 := R) 0 (Voa.gen (D₁.sum D₂) (.inl a)) (inrHom D₁ D₂ v) = 0 := by
        rw [← hg]; exact inlHom_inrHom_comm D₁ D₂ _ v 0
      rw [Nat.cast_zero, h0, map_zero, smul_zero, sub_zero, sub_zero, add_zero, pow_zero, genChoose_zero_right,
        mul_one, one_smul, Voa.prod_gen]
    · intro j hj
      have h1 : prod (𝕜 := R) (-1 + (j : ℤ)) (inlHom D₁ D₂ u) (inrHom D₁ D₂ v) = 0 := by
        rw [show -1 + (j : ℤ) = ((j - 1 : ℕ) : ℤ) by omega]
        exact inlHom_inrHom_comm D₁ D₂ u v _
      have h2 : prod (𝕜 := R) (j : ℤ) (Voa.gen (D₁.sum D₂) (.inl a)) (inrHom D₁ D₂ v) = 0 := by
        rw [← hg]; exact inlHom_inrHom_comm D₁ D₂ _ v j
      rw [h1, h2, map_zero, map_zero, smul_zero, sub_zero, smul_zero]
  induction t using TensorProduct.inductionOn with
  | tmul u v =>
    rw [← proj_add (𝕜 := R) u]
    simp only [TensorProduct.add_tmul, map_add]
    rw [key _ _ v (proj_self _ u), key _ _ v (proj_self _ u)]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- `ofTensor` intertwines the modes of the generators of the second factor. -/
theorem ofTensor_inr (b : G₂) (m : ℤ) (t : D₁.Voa ⊗[R] D₂.Voa) :
    ofTensor D₁ D₂ (prod (𝕜 := R) m (vac (𝕜 := R) ⊗ₜ Voa.gen D₂ b) t) =
      Voa.op _ (.inr b) m (ofTensor D₁ D₂ t) := by
  have key : ∀ (q : Parity) (u : D₁.Voa) (v : D₂.Voa), proj (𝕜 := R) q u = u →
      ofTensor D₁ D₂ (prod (𝕜 := R) m (vac (𝕜 := R) ⊗ₜ Voa.gen D₂ b) (u ⊗ₜ v)) =
        Voa.op _ (.inr b) m (ofTensor D₁ D₂ (u ⊗ₜ v)) := by
    intro q u v hu
    have hu' : proj (𝕜 := R) q (inlHom D₁ D₂ u) = inlHom D₁ D₂ u := by rw [← VertexAlgHom.map_proj, hu]
    have hg : inrHom D₁ D₂ (Voa.gen D₂ b) = Voa.gen _ (.inr b) := HasOPE.lift_gen _ _
    have hb := Voa.gen_homog (D₁.sum D₂) (.inr b)
    have h0 : ∀ n : ℕ, prod (𝕜 := R) (n : ℤ) (Voa.gen (D₁.sum D₂) (.inr b)) (inlHom D₁ D₂ u) = 0 := fun n =>
      super_prod_nonneg_symm hu' hb (fun n => by rw [← hg]; exact inlHom_inrHom_comm D₁ D₂ u _ n) n
    rw [VertexAlgebraTools.tensor_prod_vac_left_homog_tmul m (Voa.gen_homog D₂ b) hu, map_smul, ofTensor_tmul,
      ofTensor_tmul, VertexAlgHom.map_prod, hg, ← Voa.prod_gen, super_modes_comm hb hu' h0]
    rfl
  induction t using TensorProduct.inductionOn with
  | tmul u v =>
    rw [← proj_add (𝕜 := R) u]
    simp only [TensorProduct.add_tmul, map_add]
    rw [key _ _ v (proj_self _ u), key _ _ v (proj_self _ u)]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- `ofTensor` is a left inverse of `toTensor`. -/
theorem ofTensor_toTensor (v : (D₁.sum D₂).Voa) : ofTensor D₁ D₂ (toTensor D₁ D₂ v) = v := by
  refine Voa.linearMap_ext (f := ofTensor D₁ D₂ ∘ₗ (toTensor D₁ D₂).toLinearMap) (g := LinearMap.id) ?_
    (fun x m w _ hw => ?_) v
  · change ofTensor D₁ D₂ (toTensor D₁ D₂ (vac (𝕜 := R))) = vac (𝕜 := R)
    rw [VertexAlgHom.map_vac]
    change ofTensor D₁ D₂ (vac (𝕜 := R) ⊗ₜ vac (𝕜 := R)) = _
    rw [ofTensor_tmul, VertexAlgHom.map_vac, VertexAlgHom.map_vac, vac_neg_one]
  · change ofTensor D₁ D₂ (toTensor D₁ D₂ w) = w at hw
    change ofTensor D₁ D₂ (toTensor D₁ D₂ (Voa.op _ x m w)) = Voa.op _ x m w
    rw [← Voa.prod_gen, VertexAlgHom.map_prod]
    rcases x with a | b
    · rw [toTensor_inl, ofTensor_inl, hw, Voa.prod_gen]
    · rw [toTensor_inr, ofTensor_inr, hw, Voa.prod_gen]

/-- **The vertex superalgebra of a sum is the tensor product.** -/
def tensorEquiv : (D₁.sum D₂).Voa ≃ₗ[R] D₁.Voa ⊗[R] D₂.Voa where
  toLinearMap := (toTensor D₁ D₂).toLinearMap
  invFun := ofTensor D₁ D₂
  left_inv := ofTensor_toTensor D₁ D₂
  right_inv := toTensor_ofTensor D₁ D₂

/-- The isomorphism `tensorEquiv` is the map `toTensor`. -/
theorem tensorEquiv_apply (v : (D₁.sum D₂).Voa) : tensorEquiv D₁ D₂ v = toTensor D₁ D₂ v := rfl

end Tensor

end LinearOPE

/-! ### The sum of two families with the same generators -/

section Total

open LinearOPE

variable {R V W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]
  [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W]

/-- **The diagonal family** `φ a ⊗ 1 + 1 ⊗ ψ a` in a tensor product. The two families have the same linear terms, and
the terms with the vacuum are added. -/
theorem LinearOPE.HasOPE.total {G : Type*} {D D₁ D₂ : LinearOPE R G} {φ : G → V} {ψ : G → W} (h₁ : HasOPE D₁ φ)
    (h₂ : HasOPE D₂ ψ) (hp₁ : D₁.par = D.par) (hp₂ : D₂.par = D.par) (hl₁ : D₁.lin = D.lin) (hl₂ : D₂.lin = D.lin)
    (hs : ∀ a b, D.simple a b = D₁.simple a b + D₂.simple a b)
    (hd : ∀ a b, D.double a b = D₁.double a b + D₂.double a b) :
    HasOPE D fun a => φ a ⊗ₜ[R] vac (𝕜 := R) (V := W) + vac (𝕜 := R) (V := V) ⊗ₜ[R] ψ a :=
  (h₁.map (VertexAlgebraTools.tensorInlHom (𝕜 := R) (V := V) (W := W))).add
    (h₂.map (VertexAlgebraTools.tensorInrHom (𝕜 := R) (V := V) (W := W))) hp₁ hp₂ hl₁ hl₂ hs hd fun a b n =>
      VertexAlgebraTools.tensor_prod_left_right_nonneg (Int.natCast_nonneg n) (φ a) (ψ b)

/-- If `φ` and `ψ` are currents of `𝔤𝔩(M|L)` for the invariant forms `α₁ str(ab) + β₁ str(a) str(b)` and
`α₂ str(ab) + β₂ str(a) str(b)`, then `φ ⊗ 1 + 1 ⊗ ψ` are currents for the sum of the two forms. -/
theorem glOPE_total {I : Type*} [DecidableEq I] {p : I → Parity} {α₁ β₁ α₂ β₂ : R} {φ : I × I → V} {ψ : I × I → W}
    (h₁ : HasOPE (glOPE p α₁ β₁) φ) (h₂ : HasOPE (glOPE p α₂ β₂) ψ) :
    HasOPE (glOPE p (α₁ + α₂) (β₁ + β₂))
      fun x => φ x ⊗ₜ[R] vac (𝕜 := R) (V := W) + vac (𝕜 := R) (V := V) ⊗ₜ[R] ψ x :=
  h₁.total h₂ rfl rfl rfl rfl (fun _ _ => (add_zero _).symm) fun x y => by simp only [glOPE]; ring

end Total

end VertexAlgebraTools
