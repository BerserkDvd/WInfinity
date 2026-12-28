module

public import W1Infinity.BRST.Weyl.Letters
public import W1Infinity.BRST.Sum
public import W1Infinity.BRST.TensorHom

/-!
# Lists of operator products with other names for the generators

Let `D` and `D'` be lists of linear operator products with the sets of generators `G` and `G'`, and let `e : G' ≃ G` be
a bijection. The lists are the same up to the names of the generators if `e` respects the parities and all coefficients
of the operator products (`IsReindexing D' D e`). Then the vertex superalgebras of the two lists are isomorphic.

* `IsReindexing.hom`: **the isomorphism** `Voa D' → Voa D`. It maps the generator `a` to the generator `e(a)`
  (`IsReindexing.hom_gen`), and it is bijective (`IsReindexing.hom_bijective`).
* `IsReindexing.sum`: the statement for the union of two lists. The isomorphisms are compatible with the isomorphism
  between the vertex superalgebra of a union and the tensor product (`IsReindexing.superTensorHom_toTensor`).
* `IsReindexing.extend`: the statement for lists with letters. The isomorphism maps the letters to the letters
  (`IsReindexing.hom_letterVec`), it extends the isomorphism without letters (`IsReindexing.hom_extendHom`), and it maps
  the Weyl module onto the Weyl module (`IsReindexing.hom_mem_weyl_iff`).

The examples that come from a bijection of the indices of `𝔤𝔩(M|L)` are in `GlReindexing`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra
open scoped TensorProduct

namespace LinearOPE

/-! ### Lists with the same operator products -/

section Lists

variable {R G G' : Type*} [CommRing R]

/-- **The lists `D'` and `D` are the same up to the names of the generators**: the bijection `e` of the generators
respects the parities and all coefficients of the operator products. -/
structure IsReindexing (D' : LinearOPE R G') (D : LinearOPE R G) (e : G' ≃ G) : Prop where
  /-- The generators `a` and `e(a)` have the same parity. -/
  par : ∀ a, D'.par a = D.par (e a)
  /-- The coefficients of the generators in the simple poles are the same. -/
  lin : ∀ a b c, D'.lin a b c = D.lin (e a) (e b) (e c)
  /-- The multiples of the vacuum in the simple poles are the same. -/
  simple : ∀ a b, D'.simple a b = D.simple (e a) (e b)
  /-- The double poles are the same. -/
  double : ∀ a b, D'.double a b = D.double (e a) (e b)

variable {D' : LinearOPE R G'} {D : LinearOPE R G} {e : G' ≃ G} (h : IsReindexing D' D e)

namespace IsReindexing

include h

/-- The combinations of generators in the simple poles correspond to each other: the bijection `e` maps the combination
in the simple pole of `a` and `b` to the one in the simple pole of `e(a)` and `e(b)`. -/
theorem lin_mapDomain (a b : G') : (D'.lin a b).mapDomain e = D.lin (e a) (e b) := by
  ext c
  rw [Finsupp.mapDomain_equiv_apply, h.lin, e.apply_symm_apply]

/-- Also `D` and `D'` are the same up to the names of the generators, with the inverse bijection. -/
theorem symm : IsReindexing D D' e.symm where
  par a := by rw [h.par, e.apply_symm_apply]
  lin a b c := by rw [h.lin, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]
  simple a b := by rw [h.simple, e.apply_symm_apply, e.apply_symm_apply]
  double a b := by rw [h.double, e.apply_symm_apply, e.apply_symm_apply]

variable [Algebra ℚ R] {W : Type*} [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W]

/-- A family with the operator products `D` has the operator products `D'` after the change of the names. -/
theorem hasOPE {φ : G → W} (hφ : HasOPE D φ) : HasOPE D' fun a => φ (e a) :=
  hφ.restrict_of e h.par (fun a b => (h.lin_mapDomain a b).symm) h.simple h.double

/-- **The isomorphism of the vertex superalgebras** of two lists that are the same up to the names of the generators. It
is defined as the homomorphism that maps the generator `a` to the generator `e(a)`. It is bijective
(`hom_bijective`). -/
def hom : VertexAlgHom R D'.Voa D.Voa := (h.hasOPE (gen_hasOPE D)).lift

/-- The image of a generator. -/
theorem hom_gen (a : G') : h.hom (Voa.gen D' a) = Voa.gen D (e a) := (h.hasOPE (gen_hasOPE D)).lift_gen a

/-- The isomorphism maps the modes of the generator `a` to the modes of the generator `e(a)`. -/
theorem hom_op (a : G') (m : ℤ) (v : D'.Voa) : h.hom (Voa.op D' a m v) = Voa.op D (e a) m (h.hom v) :=
  Voa.hom_op h.hom_gen a m v

/-- The homomorphism for the inverse bijection is a left inverse of `h.hom`. -/
theorem symm_hom_hom (v : D'.Voa) : h.symm.hom (h.hom v) = v := by
  have h1 : h.symm.hom.comp h.hom = VertexAlgHom.id _ := Voa.hom_ext fun a => by
    change h.symm.hom (h.hom (Voa.gen D' a)) = Voa.gen D' a
    rw [hom_gen, hom_gen, e.symm_apply_apply]
  exact DFunLike.congr_fun h1 v

/-- The homomorphism for the inverse bijection is a right inverse of `h.hom`. -/
theorem hom_symm_hom (v : D.Voa) : h.hom (h.symm.hom v) = v := by
  have h1 : h.hom.comp h.symm.hom = VertexAlgHom.id _ := Voa.hom_ext fun a => by
    change h.hom (h.symm.hom (Voa.gen D a)) = Voa.gen D a
    rw [hom_gen, hom_gen, e.apply_symm_apply]
  exact DFunLike.congr_fun h1 v

/-- **The homomorphism is bijective.** -/
theorem hom_bijective : Function.Bijective h.hom :=
  Function.bijective_iff_has_inverse.mpr ⟨h.symm.hom, h.symm_hom_hom, h.hom_symm_hom⟩

end IsReindexing

end Lists

/-! ### Coordinates in a union of two sets of generators -/

section Coordinates

variable {R α β : Type*} [CommRing R]

private theorem inl_apply_inl (l : α →₀ R) (c : α) : l.mapDomain (Sum.inl : α → α ⊕ β) (.inl c) = l c :=
  Finsupp.mapDomain_apply_of_injective Sum.inl_injective _ _

private theorem inr_apply_inr (l : β →₀ R) (c : β) : l.mapDomain (Sum.inr : β → α ⊕ β) (.inr c) = l c :=
  Finsupp.mapDomain_apply_of_injective Sum.inr_injective _ _

private theorem inl_apply_inr (l : α →₀ R) (c : β) : l.mapDomain (Sum.inl : α → α ⊕ β) (.inr c) = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (by simp)

private theorem inr_apply_inl (l : β →₀ R) (c : α) : l.mapDomain (Sum.inr : β → α ⊕ β) (.inl c) = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (by simp)

end Coordinates

/-! ### Letters -/

section Letters

variable {R G G' J : Type*} [CommRing R] {D' : LinearOPE R G'} {D : LinearOPE R G} {e : G' ≃ G}
  (h : IsReindexing D' D e) {ρ' : LetterRep D' J} {ρ : LetterRep D J} (hpar : ∀ j, ρ'.par j = ρ.par j)
  (hact : ∀ a j, ρ'.act a j = ρ.act (e a) j)

namespace IsReindexing

include h hpar hact

/-- **Lists with letters.** If the generators `a` and `e(a)` act on the letters in the same way, then the lists with
letters are the same up to the names of the generators. -/
theorem extend : IsReindexing (D'.extend ρ') (D.extend ρ) (e.sumCongr (Equiv.refl J)) where
  par := by
    rintro (a | j)
    · exact h.par a
    · exact hpar j
  lin := by
    rintro (a | i) (b | j) (c | k)
    · exact (inl_apply_inl _ _).trans ((h.lin a b c).trans (inl_apply_inl _ _).symm)
    · exact (inl_apply_inr _ _).trans (inl_apply_inr _ _).symm
    · exact (inr_apply_inl _ _).trans (inr_apply_inl _ _).symm
    · exact (inr_apply_inr _ _).trans ((DFunLike.congr_fun (hact a j) k).trans (inr_apply_inr _ _).symm)
    · change (-Parity.koszulSign R (D'.par b) (ρ'.par i) • (ρ'.act b i).mapDomain Sum.inr) (.inl c) =
        (-Parity.koszulSign R (D.par (e b)) (ρ.par i) • (ρ.act (e b) i).mapDomain Sum.inr) (.inl (e c))
      rw [Finsupp.smul_apply, Finsupp.smul_apply, inr_apply_inl, inr_apply_inl, smul_zero, smul_zero]
    · change (-Parity.koszulSign R (D'.par b) (ρ'.par i) • (ρ'.act b i).mapDomain Sum.inr) (.inr k) =
        (-Parity.koszulSign R (D.par (e b)) (ρ.par i) • (ρ.act (e b) i).mapDomain Sum.inr) (.inr k)
      rw [Finsupp.smul_apply, Finsupp.smul_apply, inr_apply_inr, inr_apply_inr, h.par, hpar, hact]
    · rfl
    · rfl
  simple := by
    rintro (a | i) (b | j)
    · exact h.simple a b
    all_goals rfl
  double := by
    rintro (a | i) (b | j)
    · exact h.double a b
    all_goals rfl

variable [Algebra ℚ R]

/-- The isomorphism with letters extends the isomorphism without letters. -/
theorem hom_extendHom (u : D'.Voa) : (h.extend hpar hact).hom (extendHom ρ' u) = extendHom ρ (h.hom u) := by
  have h1 : (h.extend hpar hact).hom.comp (extendHom ρ') = (extendHom ρ).comp h.hom := Voa.hom_ext fun a => by
    change (h.extend hpar hact).hom (extendHom ρ' (Voa.gen D' a)) = extendHom ρ (h.hom (Voa.gen D' a))
    rw [extendHom_gen, hom_gen, hom_gen, extendHom_gen]
    rfl
  exact DFunLike.congr_fun h1 u

/-- **The isomorphism maps the letters to the letters.** -/
theorem hom_letterVec (j : J) : (h.extend hpar hact).hom (letterVec ρ' j) = letterVec ρ j :=
  (h.extend hpar hact).hom_gen (.inr j)

/-- The isomorphism maps the combinations of the letters to the same combinations of the letters. -/
theorem hom_letterMap (v : J →₀ R) : (h.extend hpar hact).hom (letterMap ρ' v) = letterMap ρ v := by
  rw [letterMap, map_linComb (h.extend hpar hact).hom]
  exact congrArg (fun F => Finsupp.linearCombination R F v) (funext fun j => h.hom_letterVec hpar hact j)

/-- The isomorphism maps the Weyl module to the Weyl module. -/
theorem hom_mem_weyl {v : (D'.extend ρ').Voa} (hv : v ∈ weyl ρ') : (h.extend hpar hact).hom v ∈ weyl ρ := by
  refine (weyl_le ρ' (S := (weyl ρ).comap (h.extend hpar hact).hom.toLinearMap) (fun j => ?_)
    fun a m w _ hw => ?_) hv
  · change (h.extend hpar hact).hom (letterVec ρ' j) ∈ weyl ρ
    rw [h.hom_letterVec hpar hact]
    exact letterVec_mem_weyl ρ j
  · change (h.extend hpar hact).hom (Voa.op _ (.inl a) m w) ∈ weyl ρ
    rw [hom_op]
    exact op_mem_weyl ρ (e a) m hw

/-- **The isomorphism maps the Weyl module onto the Weyl module**: a vector belongs to the Weyl module if and only if
its image does. -/
theorem hom_mem_weyl_iff {v : (D'.extend ρ').Voa} : (h.extend hpar hact).hom v ∈ weyl ρ ↔ v ∈ weyl ρ' := by
  refine ⟨fun hv => ?_, h.hom_mem_weyl hpar hact⟩
  have hact' : ∀ a j, ρ.act a j = ρ'.act (e.symm a) j := fun a j => by rw [hact, e.apply_symm_apply]
  have h1 := h.symm.hom_mem_weyl (fun j => (hpar j).symm) hact' hv
  rwa [show (h.symm.extend (fun j => (hpar j).symm) hact').hom ((h.extend hpar hact).hom v) = v from
    (h.extend hpar hact).symm_hom_hom v] at h1

end IsReindexing

end Letters

/-! ### Unions of lists -/

section Sum

variable {R G₁ G₁' G₂ G₂' : Type*} [CommRing R] {D₁' : LinearOPE R G₁'} {D₁ : LinearOPE R G₁} {D₂' : LinearOPE R G₂'}
  {D₂ : LinearOPE R G₂} {e₁ : G₁' ≃ G₁} {e₂ : G₂' ≃ G₂} (h₁ : IsReindexing D₁' D₁ e₁) (h₂ : IsReindexing D₂' D₂ e₂)

namespace IsReindexing

include h₁ h₂

/-- **Unions of lists** are the same up to the names of the generators, if the two parts are. -/
theorem sum : IsReindexing (D₁'.sum D₂') (D₁.sum D₂) (e₁.sumCongr e₂) where
  par := by
    rintro (a | a)
    · exact h₁.par a
    · exact h₂.par a
  lin := by
    rintro (a | a) (b | b) (c | c)
    · exact (inl_apply_inl _ _).trans ((h₁.lin a b c).trans (inl_apply_inl _ _).symm)
    · exact (inl_apply_inr _ _).trans (inl_apply_inr _ _).symm
    · rfl
    · rfl
    · rfl
    · rfl
    · exact (inr_apply_inl _ _).trans (inr_apply_inl _ _).symm
    · exact (inr_apply_inr _ _).trans ((h₂.lin a b c).trans (inr_apply_inr _ _).symm)
  simple := by
    rintro (a | a) (b | b)
    · exact h₁.simple a b
    · rfl
    · rfl
    · exact h₂.simple a b
  double := by
    rintro (a | a) (b | b)
    · exact h₁.double a b
    · rfl
    · rfl
    · exact h₂.double a b

variable [Algebra ℚ R]

/-- The isomorphisms for the two parts of a union and for the union correspond to each other under the isomorphism
between the vertex superalgebra of a union and the tensor product. -/
theorem superTensorHom_toTensor (v : (D₁'.sum D₂').Voa) :
    superTensorHom h₁.hom h₂.hom (toTensor D₁' D₂' v) = toTensor D₁ D₂ ((h₁.sum h₂).hom v) := by
  have h : (superTensorHom h₁.hom h₂.hom).comp (toTensor D₁' D₂') = (toTensor D₁ D₂).comp (h₁.sum h₂).hom :=
    Voa.hom_ext fun x => by
      change superTensorHom h₁.hom h₂.hom (toTensor D₁' D₂' _) = toTensor D₁ D₂ ((h₁.sum h₂).hom _)
      rw [hom_gen]
      rcases x with a | a
      · rw [toTensor_inl, superTensorHom_tmul, hom_gen, VertexAlgHom.map_vac]
        exact (toTensor_inl D₁ D₂ (e₁ a)).symm
      · rw [toTensor_inr, superTensorHom_tmul, hom_gen, VertexAlgHom.map_vac]
        exact (toTensor_inr D₁ D₂ (e₂ a)).symm
  exact DFunLike.congr_fun h v

end IsReindexing

end Sum

end LinearOPE

/-! ### Tensor products of isomorphisms -/

/-- The tensor product of two bijective homomorphisms is bijective. -/
theorem superTensorHom_bijective {R V W V' W' : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]
    [VertexSuperAlgebra R V] [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W] [AddCommGroup V'] [Module R V']
    [VertexSuperAlgebra R V'] [AddCommGroup W'] [Module R W'] [VertexSuperAlgebra R W'] {f : VertexAlgHom R V V'}
    {g : VertexAlgHom R W W'} (hf : Function.Bijective f) (hg : Function.Bijective g) :
    Function.Bijective (superTensorHom f g) :=
  (TensorProduct.congr (LinearEquiv.ofBijective f.toLinearMap hf) (LinearEquiv.ofBijective g.toLinearMap hg)).bijective

end W1Infinity.BRST
