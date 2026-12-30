module

public import VertexAlgebraTools.WeylModules.ShiftKernel

/-!
# Sublists of operator products

Let `D` be a list of linear operator products with the generators `G`, let `D₁` be a list with the generators `G₁`, and
let `j : G₁ → G` be a map of the generators. The list `D₁` is a *sublist* of `D` along `j` if the operator products of
the generators `j(a)` in `D` are the images of the operator products in `D₁` (`IsSublist D₁ D j`).

* `IsSublist.hom`: **the homomorphism of vertex superalgebras** `Voa D₁ → Voa D` that maps the generator `a` to the
  generator `j(a)`.
* `IsSublist.extendZero`: **mapping the other generators to zero.** Let `j` be injective. Suppose that the operator
  product of two generators of `D`, of which at least one does not belong to the image of `j`, contains neither the
  vacuum nor generators in the image of `j`. If some fields `φ_a`, `a ∈ G₁`, have the operator products `D₁`, then these
  fields for the generators `j(a)`, together with zero for the other generators, have the operator products `D`.
* `IsSublist.extend`: sublists of lists with letters. Let `ρ` and `ρ₁` be representations for `D` and `D₁` with the
  bases `J` and `J₁`, and let `i : J₁ → J` be a map such that the generators `j(a)` act on the letters `i(m)` as the
  generators `a` on the letters `m`. Then `D₁.extend ρ₁` is a sublist of `D.extend ρ`.
* `IsSublist.hom_mem_weyl`: the homomorphism for the lists with letters maps the Weyl module into the Weyl module.
* `IsSublist.hom_letterShift`, `IsSublist.hom_energy_letterWeight`: the homomorphism for the lists with letters commutes
  with the shift of the letters and with the operator that counts the letters. The Weyl modules are characterized by
  these two operators.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.LinearOPE

open VertexSuperAlgebra

variable {R G G₁ J J₁ : Type*} [CommRing R]

/-- **Sublists of operator products.** The operator products of the generators `j(a)` in the list `D` are the images of
the operator products in the list `D₁`. -/
structure IsSublist (D₁ : LinearOPE R G₁) (D : LinearOPE R G) (j : G₁ → G) : Prop where
  /-- The generators `a` and `j(a)` have the same parity. -/
  par : ∀ a, D₁.par a = D.par (j a)
  /-- The combinations of generators in the simple poles agree. In particular the simple pole of `j(a)` and `j(b)`
  contains only generators in the image of `j`. -/
  lin : ∀ a b, D.lin (j a) (j b) = (D₁.lin a b).mapDomain j
  /-- The multiples of the vacuum in the simple poles agree. -/
  simple : ∀ a b, D₁.simple a b = D.simple (j a) (j b)
  /-- The double poles agree. -/
  double : ∀ a b, D₁.double a b = D.double (j a) (j b)

variable {D : LinearOPE R G} {D₁ : LinearOPE R G₁} {j : G₁ → G}

/-- **Sublists of lists with letters.** Let `D₁` be a sublist of `D` along `j`. Suppose that the letters `m` and `i(m)`
have the same parity, and that the generator `j(a)` acts on the letter `i(m)` as `a` acts on `m`. Then the list `D₁`
with the letters of `ρ₁` is a sublist of the list `D` with the letters of `ρ`. -/
theorem IsSublist.extend (h : IsSublist D₁ D j) {ρ : LetterRep D J} {ρ₁ : LetterRep D₁ J₁} {i : J₁ → J}
    (hp : ∀ m, ρ₁.par m = ρ.par (i m)) (ha : ∀ a m, ρ.act (j a) (i m) = (ρ₁.act a m).mapDomain i) :
    IsSublist (D₁.extend ρ₁) (D.extend ρ) (Sum.map j i) where
  par := by
    rintro (a | m)
    · exact h.par a
    · exact hp m
  lin := by
    rintro (a | m) (b | m')
    · refine (congrArg (Finsupp.mapDomain _) (h.lin a b)).trans ?_
      rw [extend_lin_inl_inl, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
      rfl
    · refine (congrArg (Finsupp.mapDomain _) (ha a m')).trans ?_
      rw [extend_lin_inl_inr, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
      rfl
    · change -Parity.koszulSign R (D.par (j b)) (ρ.par (i m)) • (ρ.act (j b) (i m)).mapDomain _ = _
      rw [ha, extend_lin_inr_inl, Finsupp.mapDomain_smul, h.par, hp, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
      rfl
    · exact Finsupp.mapDomain_zero.symm
  simple := by
    rintro (a | m) (b | m')
    · exact h.simple a b
    all_goals rfl
  double := by
    rintro (a | m) (b | m')
    · exact h.double a b
    all_goals rfl

variable [Algebra ℚ R] (h : IsSublist D₁ D j)
include h

/-! ### Mapping the other generators to zero -/

/-- **Mapping the generators outside of a sublist to zero.** Let `D₁` be a sublist of `D` along an injective map `j`.
Suppose that the operator product of two generators of `D`, of which at least one does not belong to the image of `j`,
contains neither the vacuum nor generators in the image of `j`. If the fields `φ` have the operator products `D₁`, then
the family with the values `φ a` on the generators `j(a)` and zero on the other generators has the operator products
`D`. -/
theorem IsSublist.extendZero {W : Type*} [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W]
    (hj : Function.Injective j) (hl : ∀ x y c, x ∉ Set.range j ∨ y ∉ Set.range j → D.lin x y (j c) = 0)
    (hs : ∀ x y, x ∉ Set.range j ∨ y ∉ Set.range j → D.simple x y = 0)
    (hd : ∀ x y, x ∉ Set.range j ∨ y ∉ Set.range j → D.double x y = 0) {φ : G₁ → W} (hφ : HasOPE D₁ φ) :
    HasOPE D (Function.extend j φ 0) := by
  set f : G → W := Function.extend j φ 0
  have h1 : ∀ a, f (j a) = φ a := fun a => hj.extend_apply _ _ _
  have h2 : ∀ x, x ∉ Set.range j → f x = 0 := fun x hx => Function.extend_apply' _ _ _ hx
  -- the products with a generator that is mapped to zero
  have h3 : ∀ x y (n : ℤ), x ∉ Set.range j ∨ y ∉ Set.range j → prod (𝕜 := R) n (f x) (f y) = 0 := by
    rintro x y n (hx | hy)
    · rw [h2 x hx, map_zero, LinearMap.zero_apply]
    · rw [h2 y hy, map_zero]
  -- it is enough to consider two generators of the sublist, or a pair with a generator that is mapped to zero
  have key : ∀ {P : G → G → Prop}, (∀ a b, P (j a) (j b)) →
      (∀ x y, x ∉ Set.range j ∨ y ∉ Set.range j → P x y) → ∀ x y, P x y := fun {P} hP hP' x y => by
    by_cases hx : x ∈ Set.range j
    · by_cases hy : y ∈ Set.range j
      · obtain ⟨a, rfl⟩ := hx
        obtain ⟨b, rfl⟩ := hy
        exact hP a b
      · exact hP' x y (Or.inr hy)
    · exact hP' x y (Or.inl hx)
  refine ⟨fun x => ?_, key (fun a b => ?_) fun x y hxy => ?_, key (fun a b => ?_) fun x y hxy => ?_,
    fun x y n hn => ?_⟩
  · by_cases hx : x ∈ Set.range j
    · obtain ⟨a, rfl⟩ := hx
      rw [h1, ← h.par, hφ.homog]
    · rw [h2 x hx, map_zero]
  · rw [h1, h1, hφ.zero, h.lin, h.simple, Finsupp.linearCombination_mapDomain]
    exact congrArg (fun F => Finsupp.linearCombination R F _ + _) (funext fun a => (h1 a).symm)
  · rw [h3 x y 0 hxy, hs x y hxy, zero_smul, add_zero, Finsupp.linearCombination_apply]
    refine (Finset.sum_eq_zero fun z hz => ?_).symm
    by_cases hz' : z ∈ Set.range j
    · obtain ⟨c, rfl⟩ := hz'
      exact absurd (hl x y c hxy) (Finsupp.mem_support_iff.mp hz)
    · dsimp only
      rw [h2 z hz', smul_zero]
  · rw [h1, h1, hφ.one, h.double]
  · rw [h3 x y 1 hxy, hd x y hxy, zero_smul]
  · refine key (P := fun x y => prod (𝕜 := R) n (f x) (f y) = 0) (fun a b => ?_) (fun x y hxy => h3 x y n hxy) x y
    rw [h1, h1, hφ.ge_two a b n hn]

/-! ### The homomorphism -/

/-- The generators `j(a)` have the operator products of the sublist. -/
theorem IsSublist.hasOPE : HasOPE D₁ fun a => Voa.gen D (j a) :=
  (gen_hasOPE D).restrict_of j h.par h.lin h.simple h.double

/-- **The homomorphism of a sublist**: it maps the generator `a` to the generator `j(a)`. -/
def IsSublist.hom : VertexAlgHom R D₁.Voa D.Voa := h.hasOPE.lift

/-- The images of the generators. -/
theorem IsSublist.hom_gen (a : G₁) : h.hom (Voa.gen D₁ a) = Voa.gen D (j a) := h.hasOPE.lift_gen a

/-- The homomorphism maps the modes of the generator `a` to the modes of the generator `j(a)`. -/
theorem IsSublist.hom_op (a : G₁) (m : ℤ) (v : D₁.Voa) : h.hom (Voa.op D₁ a m v) = Voa.op D (j a) m (h.hom v) :=
  Voa.hom_op h.hom_gen a m v

omit h

/-! ### The homomorphism for lists with letters -/

variable {ρ : LetterRep D J} {ρ₁ : LetterRep D₁ J₁} {i : J₁ → J}
  (h' : IsSublist (D₁.extend ρ₁) (D.extend ρ) (Sum.map j i))
include h'

/-- On the algebra without letters the homomorphism for the lists with letters is the homomorphism of the sublist. -/
theorem IsSublist.hom_extendHom (h : IsSublist D₁ D j) (v : D₁.Voa) :
    h'.hom (extendHom ρ₁ v) = extendHom ρ (h.hom v) := by
  have e : h'.hom.comp (extendHom ρ₁) = (extendHom ρ).comp h.hom := Voa.hom_ext fun a => by
    change h'.hom (extendHom ρ₁ (Voa.gen D₁ a)) = extendHom ρ (h.hom (Voa.gen D₁ a))
    rw [extendHom_gen, h'.hom_gen, h.hom_gen, extendHom_gen]
    rfl
  exact DFunLike.congr_fun e v

/-- The homomorphism maps the letter `m` to the letter `i(m)`. -/
theorem IsSublist.hom_letterVec (m : J₁) : h'.hom (letterVec ρ₁ m) = letterVec ρ (i m) := h'.hom_gen (.inr m)

/-- The homomorphism maps the combinations of the letters `m` to the combinations of the letters `i(m)` with the same
coefficients. -/
theorem IsSublist.hom_letterMap (u : J₁ →₀ R) : h'.hom (letterMap ρ₁ u) = letterMap ρ (u.mapDomain i) := by
  rw [letterMap, letterMap, map_linComb h'.hom, Finsupp.linearCombination_mapDomain]
  exact congrArg (fun F => Finsupp.linearCombination R F u) (funext h'.hom_letterVec)

/-- The homomorphism maps the Weyl module into the Weyl module. -/
theorem IsSublist.hom_mem_weyl {v : (D₁.extend ρ₁).Voa} (hv : v ∈ weyl ρ₁) : h'.hom v ∈ weyl ρ := by
  refine (weyl_le ρ₁ (S := (weyl ρ).comap h'.hom.toLinearMap) (fun m => ?_) fun a m w _ hw => ?_) hv
  · exact (congrArg (· ∈ weyl ρ) (h'.hom_letterVec m)).mpr (letterVec_mem_weyl ρ (i m))
  · exact (congrArg (· ∈ weyl ρ) (h'.hom_op (.inl a) m w)).mpr (op_mem_weyl ρ (j a) m hw)

/-- **The homomorphism commutes with the shift of the letters.** -/
theorem IsSublist.hom_letterShift (v : (D₁.extend ρ₁).Voa) :
    h'.hom (letterShift ρ₁ v) = letterShift ρ (h'.hom v) := by
  refine Voa.linearMap_ext (f := h'.hom.toLinearMap ∘ₗ letterShift ρ₁) (g := letterShift ρ ∘ₗ h'.hom.toLinearMap) ?_
    (fun a m v _ hv => ?_) v
  · change h'.hom (letterShift ρ₁ (Voa.vac _)) = letterShift ρ (h'.hom (Voa.vac _))
    rw [letterShift_vac, ← Voa.vac_eq, VertexAlgHom.map_vac, Voa.vac_eq, letterShift_vac]
  · have hv' : h'.hom (letterShift ρ₁ v) = letterShift ρ (h'.hom v) := hv
    change h'.hom (letterShift ρ₁ (Voa.op _ a m v)) = letterShift ρ (h'.hom (Voa.op _ a m v))
    rcases a with a | m'
    · rw [letterShift_inl, h'.hom_op, h'.hom_op, hv']
      exact (letterShift_inl ρ (j a) m _).symm
    · rw [letterShift_inr, h'.hom_op, h'.hom_op, hv']
      exact (letterShift_inr ρ (i m') m _).symm

/-- **The homomorphism commutes with the operator that counts the letters.** -/
theorem IsSublist.hom_energy_letterWeight (v : (D₁.extend ρ₁).Voa) :
    (letterWeight ρ).energy (h'.hom v) = h'.hom ((letterWeight ρ₁).energy v) := by
  refine (letterWeight ρ₁).hom_energy (w' := letterWeight ρ) h'.hom rfl (fun a => ?_) v
  rw [h'.hom_gen, Weight.energy_gen]
  rcases a with a | m <;> rfl

end VertexAlgebraTools.LinearOPE
