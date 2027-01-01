module

public import W1Infinity.Boxes.Corners.CornerQuotients

/-!
# The coproduct of the corner algebras

Let `K` be a field that contains `ℚ`, and let `ε₁`, `ε₂` be linearly independent over `ℚ`.

* `ker_tensorHom_coprod_add`: let the kernels of `φ : W(ψ) → A` and `φ' : W(χ) → B` be the ideals of the boxes `b` and
  `b'`. Then the kernel of `(φ ⊗ φ') ∘ Δ : W(ψ + χ) → A ⊗ B` is the ideal of the box `b + b'`.
* `exists_corner_coprod`: **the coproduct of `W_{1+∞}` induces an injective homomorphism**
  `Y_{N₁+M₁,N₂+M₂,N₃+M₃} → Y_{N₁N₂N₃} ⊗ Y_{M₁M₂M₃}`. Procházka and Rapčák, arXiv:1808.08837, §4.4, expected such a map.

*Proof of the first statement.* If one of the coordinates of `b'` is zero and `A`, `B` are graded by the energy, this is
`ker_tensorHom_coprod`. For the general case note that the kernel of `φ ⊗ φ'` depends only on the kernels of `φ` and
`φ'` (`ker_map_eq_of_ker_eq`), so `φ` and `φ'` may be replaced by other homomorphisms with the same kernels. Write
`b' = c + d` with `c = (b'₁, 0, 0)` and `d = (0, b'₂, b'₃)`, and let `φ₀`, `φ₁`, `φ₂` be the realizations in bosons that
belong to the boxes `b`, `c`, `d`. Replace `φ` by `φ₀`, and `φ'` by `(φ₁ ⊗ φ₂) ∘ Δ`. By coassociativity
(`tensorHom_coprod_assoc`) one can then add `c` and `d` to `b` one after the other, and both have a coordinate zero.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools W1Infinity.Fock VertexSuperAlgebra
open scoped TensorProduct

/-! ### Tensor products of homomorphisms -/

section TensorHom

variable {R : Type*} [CommRing R] [Algebra ℚ R] {V W U V' W' U' V'' W'' : Type*}
  [AddCommGroup V] [Module R V] [VertexAlgebra R V] [AddCommGroup W] [Module R W] [VertexAlgebra R W]
  [AddCommGroup U] [Module R U] [VertexAlgebra R U] [AddCommGroup V'] [Module R V'] [VertexAlgebra R V']
  [AddCommGroup W'] [Module R W'] [VertexAlgebra R W'] [AddCommGroup U'] [Module R U'] [VertexAlgebra R U']
  [AddCommGroup V''] [Module R V''] [VertexAlgebra R V''] [AddCommGroup W''] [Module R W''] [VertexAlgebra R W'']

/-- `(φ ⊗ φ') ∘ (χ ⊗ χ') = (φ ∘ χ) ⊗ (φ' ∘ χ')`. -/
theorem tensorHom_tensorHom (φ : VertexAlgHom R V' V'') (φ' : VertexAlgHom R W' W'') (χ : VertexAlgHom R V V')
    (χ' : VertexAlgHom R W W') (u : V ⊗[R] W) :
    tensorHom φ φ' (tensorHom χ χ' u) = tensorHom (φ.comp χ) (φ'.comp χ') u := TensorProduct.map_map _ _ _ _ u

/-- The associativity isomorphism is natural. -/
theorem tensorAssoc_tensorHom (φ : VertexAlgHom R V V') (φ' : VertexAlgHom R W W') (φ'' : VertexAlgHom R U U')
    (u : (V ⊗[R] W) ⊗[R] U) : tensorAssoc R _ _ _ (tensorHom (tensorHom φ φ') φ'' u) =
      tensorHom φ (tensorHom φ' φ'') (tensorAssoc R _ _ _ u) :=
  (TensorProduct.map_map_assoc φ.toLinearMap φ'.toLinearMap φ''.toLinearMap u).symm

end TensorHom

section Field

variable {K V W U V' W' U' : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U] [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W'] [AddCommGroup U']
  [Module K U']

/-- Over a field a linear map `g` factors through `f` if the kernel of `f` is contained in the kernel of `g`. -/
theorem exists_comp_eq_of_ker_le {f : V →ₗ[K] W} {g : V →ₗ[K] U} (h : LinearMap.ker f ≤ LinearMap.ker g) :
    ∃ m : W →ₗ[K] U, m ∘ₗ f = g := by
  -- extend the map from `V / ker f` to the larger space `W`
  obtain ⟨m, hm⟩ := IsSemisimpleModule.extension_property ((LinearMap.ker f).liftQ f le_rfl)
    (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)) ((LinearMap.ker f).liftQ g h)
  exact ⟨m, LinearMap.ext fun x => LinearMap.congr_fun hm ((LinearMap.ker f).mkQ x)⟩

/-- Over a field the kernel of `f ⊗ f'` depends only on the kernels of `f` and `f'`. -/
theorem ker_map_eq_of_ker_eq {f : V →ₗ[K] W} {f' : V' →ₗ[K] W'} {g : V →ₗ[K] U} {g' : V' →ₗ[K] U'}
    (h : LinearMap.ker f = LinearMap.ker g) (h' : LinearMap.ker f' = LinearMap.ker g') :
    LinearMap.ker (TensorProduct.map f f') = LinearMap.ker (TensorProduct.map g g') := by
  refine le_antisymm ?_ ?_
  · obtain ⟨m, rfl⟩ := exists_comp_eq_of_ker_le h.le
    obtain ⟨m', rfl⟩ := exists_comp_eq_of_ker_le h'.le
    rw [TensorProduct.map_comp]
    exact LinearMap.ker_le_ker_comp _ _
  · obtain ⟨m, rfl⟩ := exists_comp_eq_of_ker_le h.ge
    obtain ⟨m', rfl⟩ := exists_comp_eq_of_ker_le h'.ge
    rw [TensorProduct.map_comp]
    exact LinearMap.ker_le_ker_comp _ _

end Field

namespace W1Inf

open GeneratingFunctions

/-- **Coassociativity** for homomorphisms `φ_i : W(ψ_i) → A_i`: up to the associativity isomorphism of the tensor
product `A₁ ⊗ A₂ ⊗ A₃` the homomorphisms `(φ₁ ⊗ (φ₂ ⊗ φ₃)Δ)Δ` and `((φ₁ ⊗ φ₂)Δ ⊗ φ₃)Δ` are equal. -/
theorem tensorHom_coprod_assoc {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ₁ ψ₂ ψ₃ : R} {A₁ A₂ A₃ : Type*}
    [AddCommGroup A₁] [Module R A₁] [VertexAlgebra R A₁] [AddCommGroup A₂] [Module R A₂] [VertexAlgebra R A₂]
    [AddCommGroup A₃] [Module R A₃] [VertexAlgebra R A₃] (φ₁ : VertexAlgHom R (W1Inf R ε₁ ε₂ ψ₁) A₁)
    (φ₂ : VertexAlgHom R (W1Inf R ε₁ ε₂ ψ₂) A₂) (φ₃ : VertexAlgHom R (W1Inf R ε₁ ε₂ ψ₃) A₃)
    (x : W1Inf R ε₁ ε₂ (ψ₁ + ψ₂ + ψ₃)) :
    tensorHom φ₁ ((tensorHom φ₂ φ₃).comp (coprod ε₁ ε₂ ψ₂ ψ₃))
        (coprod ε₁ ε₂ ψ₁ (ψ₂ + ψ₃) (castLevel ε₁ ε₂ (add_assoc ψ₁ ψ₂ ψ₃) x)) =
      tensorAssoc R A₁ A₂ A₃ (tensorHom ((tensorHom φ₁ φ₂).comp (coprod ε₁ ε₂ ψ₁ ψ₂)) φ₃
        (coprod ε₁ ε₂ (ψ₁ + ψ₂) ψ₃ x)) := by
  have h := DFunLike.congr_fun (coprod_coassoc ε₁ ε₂ ψ₁ ψ₂ ψ₃) x
  rw [hom_comp_apply, hom_comp_apply, hom_comp_apply, hom_comp_apply] at h
  calc
    _ = tensorHom φ₁ (tensorHom φ₂ φ₃) (tensorHom (VertexAlgHom.id (𝕜 := R) _) (coprod ε₁ ε₂ ψ₂ ψ₃)
          (coprod ε₁ ε₂ ψ₁ (ψ₂ + ψ₃) (castLevel ε₁ ε₂ (add_assoc ψ₁ ψ₂ ψ₃) x))) := (tensorHom_tensorHom ..).symm
    _ = tensorAssoc R A₁ A₂ A₃ (tensorHom (tensorHom φ₁ φ₂) φ₃ (tensorHom (coprod ε₁ ε₂ ψ₁ ψ₂)
          (VertexAlgHom.id (𝕜 := R) _) (coprod ε₁ ε₂ (ψ₁ + ψ₂) ψ₃ x))) := by rw [← h, tensorAssoc_tensorHom]
    _ = _ := congrArg _ (tensorHom_tensorHom ..)

universe u

variable {K : Type u} [Field K] [Algebra ℚ K]

/-! ### The kernel of a tensor product -/

section Kernel

variable {ε₁ ε₂ ψ χ : K} (hε : LinearIndependent ℚ ![ε₁, ε₂]) {b b' : Box}

/-- For every box `b` with `σ₃ψ + h_b = 0` the ideal of `b` is the kernel of a homomorphism that is graded by the
energy, namely of the realization in `b₁`, `b₂`, `b₃` bosons of the three kinds. -/
theorem exists_isEnergyGraded_ker_eq (hb : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b = 0) :
    ∃ (A : Type u) (_ : AddCommGroup A) (_ : Module K A) (_ : VertexAlgebra K A)
      (φ : VertexAlgHom K (W1Inf K ε₁ ε₂ ψ) A), IsEnergyGraded φ ∧ LinearMap.ker φ.toLinearMap = boxIdeal hε ψ b := by
  have hσ := sigma₃_ne_zero_of_independent hε
  lift ε₁ to Kˣ using (left_ne_zero_of_mul (left_ne_zero_of_mul hσ)).isUnit
  lift ε₂ to Kˣ using (right_ne_zero_of_mul (left_ne_zero_of_mul hσ)).isUnit
  obtain ⟨ε₃, h₃⟩ : ∃ ε₃ : Kˣ, (ε₃ : K) = eps₃ (ε₁ : K) ε₂ := ⟨Units.mk0 _ (right_ne_zero_of_mul hσ), rfl⟩
  have h : (ε₁ : K) + ε₂ + ε₃ = 0 := by rw [h₃, eps₃]; ring
  have hbox : ![b 0, b 1, b 2] = b := by ext i; fin_cases i <;> rfl
  have h1 := sigma₃_mul_cornerLevel_add ε₁ ε₂ ε₃ h (b 0) (b 1) (b 2)
  rw [hbox] at h1
  obtain rfl : cornerLevel ε₁ ε₂ ε₃ (b 0) (b 1) (b 2) = ψ := mul_left_cancel₀ hσ (by linear_combination h1 - hb)
  exact ⟨_, _, _, _, corner ε₁ ε₂ ε₃ h (b 0) (b 1) (b 2), isEnergyGraded_corner ε₁ ε₂ ε₃ h _ _ _,
    (ker_corner ε₁ ε₂ ε₃ h hε _ _ _).trans (congrArg _ hbox)⟩

variable {A B : Type*} [AddCommGroup A] [Module K A] [VertexAlgebra K A] [AddCommGroup B] [Module K B]
  [VertexAlgebra K B]

/-- The change of the level along an equality `ψ = χ` preserves the ideals of the boxes: if the kernel of a homomorphism
corresponds to the box `b` at the level `ψ`, then also at the level `χ`. -/
theorem ker_eq_boxIdeal_of_castLevel (h : ψ = χ) {φ : VertexAlgHom K (W1Inf K ε₁ ε₂ χ) A}
    (hφ : (LinearMap.ker φ.toLinearMap).comap (castLevel ε₁ ε₂ h).toLinearMap = boxIdeal hε ψ b) :
    LinearMap.ker φ.toLinearMap = boxIdeal hε χ b := by
  subst h
  rw [show castLevel ε₁ ε₂ (rfl : ψ = ψ) = VertexAlgHom.id (𝕜 := K) _ from hom_ext fun s => castLevel_gen ε₁ ε₂ rfl s]
    at hφ
  exact (Submodule.comap_id _).symm.trans hφ

/-- **The kernel of a tensor product.** Let the kernels of `φ : W(ψ) → A` and `φ' : W(χ) → B` be the ideals of the
boxes `b` and `b'`. Then the kernel of `(φ ⊗ φ') ∘ Δ : W(ψ + χ) → A ⊗ B` is the ideal of the box `b + b'`. -/
theorem ker_tensorHom_coprod_add {φ : VertexAlgHom K (W1Inf K ε₁ ε₂ ψ) A} {φ' : VertexAlgHom K (W1Inf K ε₁ ε₂ χ) B}
    (hk : LinearMap.ker φ.toLinearMap = boxIdeal hε ψ b) (hk' : LinearMap.ker φ'.toLinearMap = boxIdeal hε χ b') :
    LinearMap.ker ((tensorHom φ φ').comp (coprod ε₁ ε₂ ψ χ)).toLinearMap = boxIdeal hε (ψ + χ) (b + b') := by
  have hσ := sigma₃_ne_zero_of_independent hε
  have hb := (isIdeal_boxIdeal_iff hε).mp (hk ▸ isIdeal_ker φ)
  have hb' := (isIdeal_boxIdeal_iff hε).mp (hk' ▸ isIdeal_ker φ')
  -- write `b'` as a sum of two boxes with a coordinate zero, and `χ` as the sum of their levels
  obtain ⟨c, d, rfl, hc, hd⟩ : ∃ c d : Box, b' = c + d ∧ (∃ i, c i = 0) ∧ ∃ i, d i = 0 :=
    ⟨![b' 0, 0, 0], ![0, b' 1, b' 2], by ext i; fin_cases i <;> simp, ⟨1, rfl⟩, ⟨0, rfl⟩⟩
  obtain ⟨χ₁, h₁⟩ : ∃ χ₁, sigma₃ ε₁ ε₂ * χ₁ + boxWeight ε₁ ε₂ c = 0 :=
    ⟨-(boxWeight ε₁ ε₂ c / sigma₃ ε₁ ε₂), by rw [mul_neg, mul_div_cancel₀ _ hσ, neg_add_cancel]⟩
  obtain ⟨χ₂, rfl⟩ : ∃ χ₂, χ = χ₁ + χ₂ := ⟨χ - χ₁, (add_sub_cancel χ₁ χ).symm⟩
  have h₂ : sigma₃ ε₁ ε₂ * χ₂ + boxWeight ε₁ ε₂ d = 0 := by
    rw [boxWeight_add] at hb'
    linear_combination hb' - h₁
  -- the realizations in bosons that belong to the boxes `b`, `c`, `d`
  obtain ⟨_, _, _, _, φ₀, g₀, k₀⟩ := exists_isEnergyGraded_ker_eq hε hb
  obtain ⟨_, _, _, _, φ₁, g₁, k₁⟩ := exists_isEnergyGraded_ker_eq hε h₁
  obtain ⟨_, _, _, _, φ₂, g₂, k₂⟩ := exists_isEnergyGraded_ker_eq hε h₂
  -- replace `φ` by `φ₀`, and `φ'` by `(φ₁ ⊗ φ₂)Δ`
  have e : LinearMap.ker ((tensorHom φ φ').comp (coprod ε₁ ε₂ ψ (χ₁ + χ₂))).toLinearMap = LinearMap.ker
      ((tensorHom φ₀ ((tensorHom φ₁ φ₂).comp (coprod ε₁ ε₂ χ₁ χ₂))).comp (coprod ε₁ ε₂ ψ (χ₁ + χ₂))).toLinearMap :=
    congrArg (Submodule.comap (coprod ε₁ ε₂ ψ (χ₁ + χ₂)).toLinearMap)
      (ker_map_eq_of_ker_eq (hk.trans k₀.symm) (hk'.trans (ker_tensorHom_coprod hε g₁ g₂ k₁ k₂ hd).symm))
  -- by coassociativity the boxes `c` and `d` can be added one after the other
  have key := ker_tensorHom_coprod hε (g₀.tensor g₁) g₂ (ker_tensorHom_coprod hε g₀ g₁ k₀ k₁ hc) k₂ hd
  refine e.trans (ker_eq_boxIdeal_of_castLevel hε (add_assoc ψ χ₁ χ₂) ?_)
  rw [← add_assoc b c d, ← key]
  ext x
  exact (Eq.congr_left (tensorHom_coprod_assoc φ₀ φ₁ φ₂ x)).trans
    (map_eq_zero_iff (TensorProduct.assoc K _ _ _) (LinearEquiv.injective _))

end Kernel

/-! ### The coproduct -/

section Coproduct

variable {ε₁ ε₂ ε₃ : Kˣ} (h : (ε₁ : K) + ε₂ + ε₃ = 0) (hε : LinearIndependent ℚ ![(ε₁ : K), ε₂])

include hε in
/-- **The coproduct of the corner algebras**: the coproduct of `W_{1+∞}` induces an injective homomorphism from
`Y_{N₁+M₁,N₂+M₂,N₃+M₃}` to `Y_{N₁N₂N₃} ⊗ Y_{M₁M₂M₃}`. -/
theorem exists_corner_coprod (N₁ N₂ N₃ M₁ M₂ M₃ : ℕ) :
    ∃ Δ : VertexAlgHom K (YAlgebra ε₁ ε₂ ε₃ h (N₁ + M₁) (N₂ + M₂) (N₃ + M₃))
        (YAlgebra ε₁ ε₂ ε₃ h N₁ N₂ N₃ ⊗[K] YAlgebra ε₁ ε₂ ε₃ h M₁ M₂ M₃),
      Function.Injective Δ ∧
      (∀ s, Δ (toY ε₁ ε₂ ε₃ h (N₁ + M₁) (N₂ + M₂) (N₃ + M₃) (gen (ε₁ : K) ε₂ _ s)) =
        tensorHom (toY ε₁ ε₂ ε₃ h N₁ N₂ N₃) (toY ε₁ ε₂ ε₃ h M₁ M₂ M₃)
          (coprod (ε₁ : K) ε₂ _ _ (gen (ε₁ : K) ε₂ _ s))) := by
  have h1 := sigma₃_mul_cornerLevel_add ε₁ ε₂ ε₃ h N₁ N₂ N₃
  have h2 := sigma₃_mul_cornerLevel_add ε₁ ε₂ ε₃ h M₁ M₂ M₃
  have hbox : ![N₁, N₂, N₃] + ![M₁, M₂, M₃] = ![N₁ + M₁, N₂ + M₂, N₃ + M₃] := by simp
  obtain ⟨φ, hφ, hgen, _, hker⟩ := exists_hom_corner h hε (N₁ := N₁ + M₁) (N₂ := N₂ + M₂) (N₃ := N₃ + M₃)
    (ψ := cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃ + cornerLevel ε₁ ε₂ ε₃ M₁ M₂ M₃) (by
      rw [← hbox, boxWeight_add]
      linear_combination h1 + h2)
  have hk := ker_tensorHom_coprod_add hε ((ker_toY ε₁ ε₂ ε₃ h N₁ N₂ N₃).trans (ker_corner ε₁ ε₂ ε₃ h hε N₁ N₂ N₃))
    ((ker_toY ε₁ ε₂ ε₃ h M₁ M₂ M₃).trans (ker_corner ε₁ ε₂ ε₃ h hε M₁ M₂ M₃))
  rw [hbox, ← hker] at hk
  obtain ⟨Δ, hΔ⟩ := exists_hom_of_ker_le hφ hk.ge
  refine ⟨Δ, (injective_iff_map_eq_zero Δ).mpr fun y hy => ?_, fun s => ?_⟩
  · obtain ⟨x, rfl⟩ := hφ y
    exact hk.le ((hΔ x).symm.trans hy)
  · rw [← hgen, hΔ]
    rfl

end Coproduct

end W1Inf

end W1Infinity
