module

public import RectangularW.Construction.FactorParameters
public import RectangularW.Miura.CoproductFormula
public import RectangularW.Super.Miura.Product
public import RectangularW.Super.ParameterChange
public import RectangularW.Super.Truncation
public import VertexAlgebraTools.Constructions.Coproducts

import RectangularW.Super.Points
import VertexAlgebraTools.Basic.SuperLowPoles
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The coproduct of `W_{1+∞}` with matrix coefficients for even and odd indices

Let `p` be the parities of the elements of a finite set `I` with at least two elements. For all parameters
`ε₁, ε₃, c₁, c₂` in every commutative `ℚ`-algebra `R` there is a homomorphism of vertex superalgebras

`coprod : MatW1Inf p R ε₁ ε₃ (c₁ + c₂) → MatW1Inf p R ε₁ ε₃ c₁ ⊗ MatW1Inf p R ε₁ ε₃ c₂`

with the same values on the generators as for even indices (`coprod_gen`, `deltaGen`),

`Δuₛ^{ab} = uₛ^{ab} ⊗ 1 + ∑_{r+q=s} (-ε₃)ʳ C(ε₁c₁, r) 1 ⊗ ∂ʳu_q^{ab}`
`  + ε₁ ∑_{k+r+q+1=s} (-ε₃)ʳ C(ε₁c₁ - (k + 1), r) ∑ₑ u_k^{ae} ⊗ ∂ʳu_q^{eb}`.

This formula contains no signs. The signs are in the products of the tensor product of two vertex superalgebras,
`(a ⊗ b)₍ₙ₎(c ⊗ d) = (-1)^{|b||c|} ∑ᵣ a₍ᵣ₎c ⊗ b₍ₙ₋₁₋ᵣ₎d` for vectors `b` and `c` that are even or odd
(`VertexAlgebraTools.prod_tmul_of_homogeneous`). The vectors `∑ₑ u_k^{ae} ⊗ ∂ʳu_q^{eb}` have the parity `|a| + |b|`.

* `copiesSplit p α L`: the homomorphism from the copies of the affine vertex superalgebra of `𝔤𝔩(I)` to the tensor
  product of two such algebras that sends the copies `i < L` to the second factor and the copies `i ≥ L` to the first
  factor. It maps the coefficients of the Miura operator with `L₁ + L₂` factors to the coefficients of the product of
  two operators, with `L₁` and with `L₂` factors (`copiesSplit_miura`, `copiesSplit_normMiura`).
* `MatW1Inf.truncation_coprod`: for `ε₁c₁ = L₁` and `ε₁c₂ = L₂` the truncations to `L₁`, `L₂` and `L₁ + L₂` factors
  intertwine the coproduct with this homomorphism.
* `MatW1Inf.coprod_coassoc`: the coproduct is coassociative.
* `MatW1Inf.map_coprod`: it is compatible with a change of the parameters and of the base ring.

*Proof.* As for even indices (`RectangularW.Coproduct`), with the ordered words without repeated odd letters in the
place of all ordered words. Two vectors of a tensor product of the algebras over the polynomial ring of the parameters
are equal, if they have the same values at all points `cᵢ = Lᵢ/ε₁`, where the generators are mapped to the normalized
coefficients of the Miura operator with `Lᵢ` factors (`MatW1Inf.detects_point`). There the formula is the product
formula for Miura operators.

*Sources.* Rapčák, arXiv:1910.00031, §5.1, writes the formula for the weights one, two and three for supermatrices, and
conjectures that it defines a coproduct (Conjecture 2). For integral lengths this is the parabolic induction of Kodera
and Ueda, arXiv:2107.00780, §12, for the rectangular W-superalgebras with `K₁ ≠ K₂` and `K₁, K₂ ≥ 2`; see also Bao,
arXiv:2208.13395, §5.1.
-/

@[expose] public section

noncomputable section

namespace RectangularW.Super

open VertexAlgebraTools VertexSuperAlgebra
open scoped TensorProduct

/-! ### The distribution of the copies to two factors -/

section Split

/-- Two families of copies of the affine vertex superalgebra that commute with each other form one family of copies. -/
theorem CopiesOPE.sumElim {R V ι κ I : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]
    [VertexSuperAlgebra R V] [DecidableEq I] {p : I → Parity} {α : R} {J : ι → I → I → V} {J' : κ → I → I → V}
    (h : CopiesOPE p α J) (h' : CopiesOPE p α J')
    (hc : ∀ i j (a b c d : I) (n : ℕ), prod (𝕜 := R) (n : ℤ) (J i a b) (J' j c d) = 0) :
    CopiesOPE p α (Sum.elim J J') where
  homog := Sum.rec h.homog h'.homog
  zero := Sum.rec h.zero h'.zero
  one := Sum.rec h.one h'.one
  ge_two := Sum.rec h.ge_two h'.ge_two
  ne {i j} hij := by
    rcases i with i | i <;> rcases j with j | j
    · exact h.ne fun e => hij (congrArg _ e)
    · exact hc i j
    · exact fun a b c d => VertexAlgebraTools.super_prod_nonneg_symm (h.homog j c d) (h'.homog i a b) (hc j i c d a b)
    · exact h'.ne fun e => hij (congrArg _ e)

variable {R I : Type*} [CommRing R] [Algebra ℚ R] [DecidableEq I] {p : I → Parity} {α : R}

variable (p α) in
/-- The currents of the first factor (`Sum.inl i`) and of the second factor (`Sum.inr i`) of the tensor product of two
algebras `AffineCopies p α`. -/
def pairCur : ℕ ⊕ ℕ → I → I → AffineCopies p α ⊗[R] AffineCopies p α :=
  Sum.elim (fun i a b => cur p α i a b ⊗ₜ vac (𝕜 := R)) fun i a b => vac (𝕜 := R) ⊗ₜ cur p α i a b

/-- The currents of the two factors have the operator products of currents of commuting copies. -/
theorem pairCur_copiesOPE : CopiesOPE p α (pairCur p α) :=
  have hl := (cur_copiesOPE p α).map (isVertexHom_of_hom (tensorInl R (AffineCopies p α) (AffineCopies p α)))
    (tensorInl R _ _).map_proj'
  have hr := (cur_copiesOPE p α).map (isVertexHom_of_hom (tensorInr R (AffineCopies p α) (AffineCopies p α)))
    (tensorInr R _ _).map_proj'
  CopiesOPE.sumElim hl hr fun i j a b c d n => (prod_tmul_vac_left _ _ _ _).trans (by
    rw [prod_vac_nonneg _ _ (Int.natCast_nonneg n), TensorProduct.zero_tmul])

variable (p α) in
/-- **The distribution of the copies to two factors.** The homomorphism of vertex superalgebras that maps the currents
of the copies `i < L` to the currents of the second factor, and those of the copies `L + i` to the currents of the
copies `i` of the first factor. -/
def copiesSplit (L : ℕ) : VertexAlgHom R (AffineCopies p α) (AffineCopies p α ⊗[R] AffineCopies p α) :=
  copiesLift (pairCur_copiesOPE.comp (splitIndex_injective L))

/-- The images of the currents of the copies `i < L`. -/
theorem copiesSplit_cur_of_lt {L i : ℕ} (h : i < L) (a b : I) :
    copiesSplit p α L (cur p α i a b) = vac (𝕜 := R) ⊗ₜ cur p α i a b := by
  rw [copiesSplit, copiesLift_cur, splitIndex_of_lt h]; rfl

/-- The images of the currents of the other copies. -/
theorem copiesSplit_cur_add (L i : ℕ) (a b : I) :
    copiesSplit p α L (cur p α (L + i) a b) = cur p α i a b ⊗ₜ vac (𝕜 := R) := by
  rw [copiesSplit, copiesLift_cur, splitIndex_add]; rfl

/-- **The distribution of the copies to three factors.** The copies `i < L₃` go to the third factor, the next `L₂`
copies to the second factor, and the other ones to the first factor. This can be done in two steps in two ways. -/
theorem copiesSplit_coassoc (L₂ L₃ : ℕ) : (tensorAssoc R _ _ _).comp
      ((tensorHom (copiesSplit p α L₂) (VertexAlgHom.id (𝕜 := R) _)).comp (copiesSplit p α L₃)) =
    (tensorHom (VertexAlgHom.id (𝕜 := R) _) (copiesSplit p α L₃)).comp (copiesSplit p α (L₂ + L₃)) := by
  refine AffineCopies.hom_ext fun i a b => ?_
  simp only [hom_comp_apply]
  rcases lt_or_ge i L₃ with h | h
  · rw [copiesSplit_cur_of_lt h, copiesSplit_cur_of_lt (by omega : i < L₂ + L₃), tensorHom_tmul, tensorHom_tmul,
      VertexAlgHom.map_vac, copiesSplit_cur_of_lt h]
    rfl
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [copiesSplit_cur_add, tensorHom_tmul]
  rcases lt_or_ge i L₂ with h' | h'
  · rw [copiesSplit_cur_of_lt h', copiesSplit_cur_of_lt (by omega : L₃ + i < L₂ + L₃), tensorHom_tmul,
      copiesSplit_cur_add]
    rfl
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h'
  rw [copiesSplit_cur_add, show L₃ + (L₂ + i) = L₂ + L₃ + i by ring, copiesSplit_cur_add, tensorHom_tmul,
    VertexAlgHom.map_vac (copiesSplit p α L₃)]
  rfl

variable [Fintype I] {ε₁ ε₃ : R}

/-- **The Miura operator with `L₁ + L₂` factors is a product of two operators**, with `L₁` and with `L₂` factors: the
homomorphism that distributes the copies to two factors maps its coefficients to the formula `deltaOf` for the
coefficients of the two operators. -/
theorem copiesSplit_miura (L₁ L₂ s : ℕ) (a b : I) : copiesSplit p α L₂ (miura p α (L₁ + L₂) (s + 1) a b) =
    deltaOf 1 α (L₁ : R) (fun s => miura p α L₁ (s + 1)) (fun s => miura p α L₂ (s + 1)) s a b := by
  -- the coefficients of the two operators
  have hl : ∀ s a b, miuraOf (pairCur p α) α ((List.range L₁).reverse.map .inl) s a b =
      miura p α L₁ s a b ⊗ₜ vac (𝕜 := R) := fun s a b => by
    rw [miuraOf_list_map, miura_eq_miuraOf]
    exact (hom_miuraOf (cur p α) α (tensorInl R (AffineCopies p α) (AffineCopies p α)) _ s a b).symm
  have hr : ∀ s a b, miuraOf (pairCur p α) α ((List.range L₂).reverse.map .inr) s a b =
      vac (𝕜 := R) ⊗ₜ miura p α L₂ s a b := fun s a b => by
    rw [miuraOf_list_map, miura_eq_miuraOf]
    exact (hom_miuraOf (cur p α) α (tensorInr R (AffineCopies p α) (AffineCopies p α)) _ s a b).symm
  have hc : ∀ i ∈ (List.range L₁).reverse.map .inl, ∀ j ∈ (List.range L₂).reverse.map .inr, ∀ (a b c d : I) (n : ℕ),
      prod (𝕜 := R) (n : ℤ) (pairCur p α i a b) (pairCur p α j c d) = 0 := fun i hi j hj => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hi
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hj
    exact pairCur_copiesOPE.ne Sum.inl_ne_inr
  rw [copiesSplit, copiesLift_miura, ← miuraOf_list_map, map_splitIndex,
    miuraOf_append_split_of_homogeneous (p := p) (fun i _ => pairCur_copiesOPE.homog i) hc, deltaOf]
  simp only [hl, hr, List.length_map, List.length_reverse, List.length_range, iter_T_right, prod_tmul_vac_left,
    prod_neg_one_vac, one_mul]

/-- The images of the normalized coefficients `ε₁ˢUₛ₊₁` of the Miura operator with `L₁ + L₂` factors under the
homomorphism that distributes the copies to two factors, for `ε₃ = ε₁α`. -/
theorem copiesSplit_normMiura (hα : ε₁ * α = ε₃) (L₁ L₂ s : ℕ) (a b : I) :
    copiesSplit p α L₂ (normMiura p ε₁ α (L₁ + L₂) s a b) =
      deltaOf ε₁ ε₃ (L₁ : R) (normMiura p ε₁ α L₁) (normMiura p ε₁ α L₂) s a b := by
  rw [normMiura, map_smul, copiesSplit_miura, smul_deltaOf hα]
  rfl

/-- Associativity of the product of three Miura operators, with `L₁`, `L₂` and `L₃` factors. -/
private theorem deltaOf_normMiura_assoc (hα : ε₁ * α = ε₃) (L₁ L₂ L₃ s : ℕ) (a b : I) :
    tensorAssoc R _ _ _ (deltaOf ε₁ ε₃ ((L₁ + L₂ : ℕ) : R)
      (fun s a b => copiesSplit p α L₂ (normMiura p ε₁ α (L₁ + L₂) s a b)) (normMiura p ε₁ α L₃) s a b) =
    deltaOf ε₁ ε₃ (L₁ : R) (normMiura p ε₁ α L₁)
      (fun s a b => copiesSplit p α L₃ (normMiura p ε₁ α (L₂ + L₃) s a b)) s a b := by
  have h := congrArg (fun f => f (normMiura p ε₁ α (L₁ + L₂ + L₃) s a b)) (copiesSplit_coassoc (p := p) (α := α) L₂ L₃)
  simp only [hom_comp_apply] at h
  rwa [copiesSplit_normMiura hα, tensorHom_deltaOf, Nat.add_assoc, copiesSplit_normMiura hα, tensorHom_deltaOf] at h

end Split

namespace MatW1Inf

variable {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I]

/-! ### The images of the generators -/

section DeltaGen

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- **The coproduct of the generator** `uₛ^{ab}`:

`uₛ^{ab} ⊗ 1 + ∑_{r+q=s} (-ε₃)ʳ C(ε₁c₁, r) 1 ⊗ ∂ʳu_q^{ab}`
`  + ε₁ ∑_{k+r+q+1=s} (-ε₃)ʳ C(ε₁c₁ - (k + 1), r) ∑ₑ u_k^{ae} ⊗ ∂ʳu_q^{eb}`. -/
def deltaGen (p : I → Parity) (ε₁ ε₃ c₁ c₂ : R) (s : ℕ) (a b : I) :
    MatW1Inf p R ε₁ ε₃ c₁ ⊗[R] MatW1Inf p R ε₁ ε₃ c₂ :=
  deltaOf ε₁ ε₃ (ε₁ * c₁) (gen p ε₁ ε₃ c₁) (gen p ε₁ ε₃ c₂) s a b

variable {p : I → Parity} {S : Type*} [CommRing S] [Algebra ℚ S] {ε₁ ε₃ c₁ c₂ : R} {ε₁' ε₃' c₁' c₂' : S} (f : R →+* S)
  (h₁ : f ε₁ = ε₁') (h₃ : f ε₃ = ε₃') (hc₁ : f c₁ = c₁') (hc₂ : f c₂ = c₂')

/-- A change of the parameters maps the coproduct of a generator to the coproduct of the generator. -/
theorem map_deltaGen (s : ℕ) (a b : I) : TensorProduct.map (map f h₁ h₃ hc₁) (map f h₁ h₃ hc₂)
    (deltaGen p ε₁ ε₃ c₁ c₂ s a b) = deltaGen p ε₁' ε₃' c₁' c₂' s a b := by
  rw [deltaGen, map_deltaOf (map_isVertexHom f h₁ h₃ hc₁) (map_isVertexHom f h₁ h₃ hc₂), map_mul, h₁, h₃, hc₁]
  simp only [map_gen]
  rfl

/-- The change of the parameters in both factors of a tensor product is a homomorphism. -/
private theorem map_tensor_isVertexHom :
    IsVertexHom (TensorProduct.map (map (p := p) f h₁ h₃ hc₁) (map (p := p) f h₁ h₃ hc₂)) :=
  (map_isVertexHom f h₁ h₃ hc₁).superTensor (map_isVertexHom f h₁ h₃ hc₂) (map_proj f h₁ h₃ hc₁)
    (map_proj f h₁ h₃ hc₂)

end DeltaGen

/-! ### The formula over the polynomial ring of the parameters -/

section Universal

open Filter MatPar₃

variable (p : I → Parity)

/-- The value at the point `cᵢ = Lᵢ/ε₁`, for the algebra with the parameter `cᵢ`: the homomorphism that maps the
generators to the normalized coefficients of the Miura operator with `Lᵢ` factors. -/
def point (i : Fin 3) (L : Fin 3 → ℕ) :
    MatW1Inf p MatPar₃ e₁ e₃ (c i) →ₛₗ[valueAt L] AffineCopies p (GenRing.eps₃ * GenRing.inv) :=
  (truncation GenRing.isUnit_eps₁ GenRing.eps₁_mul_alpha (GenRing.eps₁_mul_charge (L i))).toLinearMap ∘ₛₗ
    map (valueAt L) (valueAt_e₁ L) (valueAt_e₃ L) (valueAt_c L i)

/-- The value at a point is a homomorphism of vertex superalgebras. -/
theorem point_isVertexHom (i : Fin 3) (L : Fin 3 → ℕ) : IsVertexHom (point p i L) :=
  (isVertexHom_of_hom _).comp (map_isVertexHom _ _ _ _)

/-- The value at a point preserves the parity. -/
theorem point_proj (i : Fin 3) (L : Fin 3 → ℕ) (q : Parity) (x : MatW1Inf p MatPar₃ e₁ e₃ (c i)) :
    point p i L (proj (𝕜 := MatPar₃) q x) = proj (𝕜 := GenRing) q (point p i L x) := by
  rw [point, LinearMap.comp_apply, LinearMap.comp_apply, map_proj]
  exact (truncation _ _ _).map_proj' q _

/-- The values of the generators. -/
theorem point_gen (i : Fin 3) (L : Fin 3 → ℕ) (s : ℕ) (a b : I) : point p i L (gen p e₁ e₃ (c i) s a b) =
    normMiura p GenRing.eps₁ (GenRing.eps₃ * GenRing.inv) (L i) s a b := by
  rw [point, LinearMap.comp_apply, map_gen]
  exact truncation_gen _ _ _ s a b

/-- **The values at the points detect the vectors.** With `EventuallyIndependent.tensor` and
`EventuallyIndependent.eq`, an identity in a tensor product of the algebras over the polynomial ring can be checked for
the Miura operators. -/
theorem detects_point (i : Fin 3) : EventuallyIndependent atTop basis (point p i) := fun t => by
  filter_upwards [eventually_ge_atTop fun _ => t.sup fun m => listDeg matWt (ordered m.1)] with L hL
  simp only [point, LinearMap.comp_apply, map_basis]
  refine (((linearIndepOn_scaledWord p (GenRing.eps₃ * GenRing.inv) GenRing.isUnit_eps₁ (L i)).mono
    ?_).comp_of_image (s := (t : Set (MatMonomial p))) (f := Subtype.val) Subtype.val_injective.injOn).congr
      fun m _ => (eval_normMiura_basis m).symm
  rintro _ ⟨m, hm, rfl⟩
  exact ⟨m.2, (Finset.le_sup (f := fun m : MatMonomial p => listDeg matWt (ordered m.1)) hm).trans (hL i)⟩

/-- At the points the coproduct of a generator is the image of a coefficient of the Miura operator with `Lᵢ + Lⱼ`
factors. -/
private theorem map_point_deltaGen (i j : Fin 3) (L : Fin 3 → ℕ) (s : ℕ) (a b : I) :
    TensorProduct.map (point p i L) (point p j L) (deltaGen p e₁ e₃ (c i) (c j) s a b) =
      copiesSplit p _ (L j) (normMiura p GenRing.eps₁ (GenRing.eps₃ * GenRing.inv) (L i + L j) s a b) := by
  rw [deltaGen, map_deltaOf (point_isVertexHom p i L) (point_isVertexHom p j L), map_mul, valueAt_e₁, valueAt_e₃,
    valueAt_c, GenRing.eps₁_mul_charge, copiesSplit_normMiura GenRing.eps₁_mul_alpha]
  simp only [point_gen]

/-- Over the polynomial ring the coproducts of the generators have the operator products of the generators. -/
private theorem deltaGen_matrixOPE_univ : MatrixOPE p e₁ e₃ (c 0 + c 1) (deltaGen p e₁ e₃ (c 0) (c 1)) := by
  have : Module.Free GenRing (AffineCopies p (GenRing.eps₃ * GenRing.inv)) :=
    (LinearOPE.IsLie.copies (currentOPE_isLie p _)).free
  refine MatrixOPE.of_family (φ := fun L => TensorProduct.map (point p 0 L) (point p 1 L))
    (fun L => (point_isVertexHom p 0 L).superTensor (point_isVertexHom p 1 L) (point_proj p 0 L) (point_proj p 1 L))
    (fun L => tensorMap_proj (point_proj p 0 L) (point_proj p 1 L))
    (fun x y h => ((detects_point p 0).tensor (detects_point p 1)).eq (fun _ => eq_zero_of_valueAt) (.of_forall h))
    fun L => ?_
  simp only [map_point_deltaGen, valueAt_e₁, valueAt_e₃, map_add, valueAt_c]
  exact (MatrixOPE.of_miura (p := p) GenRing.eps₁_mul_alpha (GenRing.eps₁_mul_add_charge (L 0) (L 1))).map
    (isVertexHom_of_hom (copiesSplit p _ (L 1))) (copiesSplit p _ (L 1)).map_proj'

/-- Over the polynomial ring the formula for the coproduct is associative. -/
private theorem deltaGen_assoc_univ (s : ℕ) (a b : I) : tensorAssoc MatPar₃ _ _ _
    (deltaOf e₁ e₃ (e₁ * (c 0 + c 1)) (deltaGen p e₁ e₃ (c 0) (c 1)) (gen p e₁ e₃ (c 2)) s a b) =
      deltaOf e₁ e₃ (e₁ * c 0) (gen p e₁ e₃ (c 0)) (deltaGen p e₁ e₃ (c 1) (c 2)) s a b := by
  have : Module.Free GenRing (AffineCopies p (GenRing.eps₃ * GenRing.inv)) :=
    (LinearOPE.IsLie.copies (currentOPE_isLie p _)).free
  refine ((detects_point p 0).tensor ((detects_point p 1).tensor (detects_point p 2))).eq (fun _ => eq_zero_of_valueAt)
    (.of_forall fun L => ?_)
  have h := fun i => point_isVertexHom p i L
  have h' := fun i => point_proj p i L
  rw [map_tensorAssoc, map_deltaOf ((h 0).superTensor (h 1) (h' 0) (h' 1)) (h 2),
    map_deltaOf (h 0) ((h 1).superTensor (h 2) (h' 1) (h' 2))]
  simp only [map_point_deltaGen, point_gen, map_mul, map_add, valueAt_e₁, valueAt_e₃, valueAt_c,
    GenRing.eps₁_mul_add_charge, GenRing.eps₁_mul_charge]
  exact deltaOf_normMiura_assoc GenRing.eps₁_mul_alpha _ _ _ s a b

end Universal

/-! ### The coproduct for all parameters -/

section Coproduct

open MatPar₃

variable {R : Type*} [CommRing R] [Algebra ℚ R] (p : I → Parity) (ε₁ ε₃ c₁ c₂ c₃ : R)

/-- The coproduct of the generator `uₛ^{ab}` has the parity `|a| + |b|`. -/
theorem deltaGen_homog (s : ℕ) (a b : I) :
    proj (𝕜 := R) (p a + p b) (deltaGen p ε₁ ε₃ c₁ c₂ s a b) = deltaGen p ε₁ ε₃ c₁ c₂ s a b := by
  let f := MatPar₃.hom ε₁ ε₃ ![c₁, c₂, 0]
  have hc₁ : f (c 0) = c₁ := hom_c _ _ _ 0
  have hc₂ : f (c 1) = c₂ := hom_c _ _ _ 1
  rw [← map_deltaGen f (hom_e₁ _ _ _) (hom_e₃ _ _ _) hc₁ hc₂, ← tensorMap_proj (map_proj _ _ _ _) (map_proj _ _ _ _),
    (deltaGen_matrixOPE_univ p).homog]

/-- The linear map that maps the ordered words in the generators to the words in the vectors `deltaGen` is a
homomorphism of vertex superalgebras. -/
theorem eval_deltaGen_isVertexHom : IsVertexHom (eval (deltaGen p ε₁ ε₃ c₁ c₂) :
    MatW1Inf p R ε₁ ε₃ (c₁ + c₂) →ₗ[R] MatW1Inf p R ε₁ ε₃ c₁ ⊗[R] MatW1Inf p R ε₁ ε₃ c₂) := by
  have := Module.Free.of_basis (basis (p := p) (ε₁ := e₁) (ε₃ := e₃) (c := c 0))
  have h := eval_isVertexHom isSMulRegular_e₃ (IsSMulRegular.lTensor _ (isSMulRegular isSMulRegular_e₃))
    (deltaGen_matrixOPE_univ p)
  -- specialization of the parameters
  let f := MatPar₃.hom ε₁ ε₃ ![c₁, c₂, 0]
  have h₁ : f e₁ = ε₁ := hom_e₁ _ _ _
  have h₃ : f e₃ = ε₃ := hom_e₃ _ _ _
  have hc₁ : f (c 0) = c₁ := hom_c _ _ _ 0
  have hc₂ : f (c 1) = c₂ := hom_c _ _ _ 1
  have h' := eval_isVertexHom_of_map h₁ h₃ (by rw [map_add, hc₁, hc₂] : f (c 0 + c 1) = c₁ + c₂)
    ((map_tensor_isVertexHom (p := p) f h₁ h₃ hc₁ hc₂).comp h)
  simpa only [LinearMap.comp_apply, eval_gen, map_deltaGen] using h'

/-- **The coproduct**, for all parameters in every commutative `ℚ`-algebra: the homomorphism of vertex superalgebras
with the values `coprod_gen` on the generators. -/
def coprod : VertexAlgHom R (MatW1Inf p R ε₁ ε₃ (c₁ + c₂)) (MatW1Inf p R ε₁ ε₃ c₁ ⊗[R] MatW1Inf p R ε₁ ε₃ c₂) :=
  (eval_deltaGen_isVertexHom p ε₁ ε₃ c₁ c₂).toSuperHom (eval_proj (deltaGen_homog p ε₁ ε₃ c₁ c₂))

/-- **The coproduct of the generators**, given by the formula `deltaGen`. -/
@[simp] theorem coprod_gen (s : ℕ) (a b : I) :
    coprod p ε₁ ε₃ c₁ c₂ (gen p ε₁ ε₃ (c₁ + c₂) s a b) = deltaGen p ε₁ ε₃ c₁ c₂ s a b := eval_gen _ s a b

/-- The coproduct of the currents: `Δu₀^{ab} = u₀^{ab} ⊗ 1 + 1 ⊗ u₀^{ab}`. -/
theorem coprod_gen_zero (a b : I) : coprod p ε₁ ε₃ c₁ c₂ (gen p ε₁ ε₃ (c₁ + c₂) 0 a b) =
    gen p ε₁ ε₃ c₁ 0 a b ⊗ₜ vac (𝕜 := R) + vac (𝕜 := R) ⊗ₜ gen p ε₁ ε₃ c₂ 0 a b := by
  rw [coprod_gen, deltaGen, deltaOf_zero]

/-- The coproduct of the generators of weight two:
`Δu₁^{ab} = u₁^{ab} ⊗ 1 + 1 ⊗ u₁^{ab} - ε₁ε₃c₁ 1 ⊗ ∂u₀^{ab} + ε₁ ∑ₑ u₀^{ae} ⊗ u₀^{eb}`. -/
theorem coprod_gen_one (a b : I) : coprod p ε₁ ε₃ c₁ c₂ (gen p ε₁ ε₃ (c₁ + c₂) 1 a b) =
    gen p ε₁ ε₃ c₁ 1 a b ⊗ₜ vac (𝕜 := R) + vac (𝕜 := R) ⊗ₜ gen p ε₁ ε₃ c₂ 1 a b -
      (ε₁ * ε₃ * c₁) • (vac (𝕜 := R) ⊗ₜ[R] T (𝕜 := R) (gen p ε₁ ε₃ c₂ 0 a b)) +
      ε₁ • ∑ e, gen p ε₁ ε₃ c₁ 0 a e ⊗ₜ[R] gen p ε₁ ε₃ c₂ 0 e b := by
  rw [coprod_gen, deltaGen, deltaOf_one]
  module

section Map

variable {S : Type*} [CommRing S] [Algebra ℚ S] {p ε₁ ε₃ c₁ c₂} {ε₁' ε₃' c₁' c₂' : S} (f : R →+* S)
  (h₁ : f ε₁ = ε₁') (h₃ : f ε₃ = ε₃') (hc₁ : f c₁ = c₁') (hc₂ : f c₂ = c₂')

/-- **The coproduct is compatible with a change of the parameters** and of the base ring. -/
theorem map_coprod (x : MatW1Inf p R ε₁ ε₃ (c₁ + c₂)) :
    TensorProduct.map (map f h₁ h₃ hc₁) (map f h₁ h₃ hc₂) (coprod p ε₁ ε₃ c₁ c₂ x) =
      coprod p ε₁' ε₃' c₁' c₂' (map f h₁ h₃ (by rw [map_add, hc₁, hc₂]) x) := by
  have h := (map_tensor_isVertexHom (p := p) f h₁ h₃ hc₁ hc₂).comp (isVertexHom_of_hom (coprod p ε₁ ε₃ c₁ c₂))
  have h' := (isVertexHom_of_hom (coprod p ε₁' ε₃' c₁' c₂')).comp
    (map_isVertexHom (p := p) f h₁ h₃ (by rw [map_add, hc₁, hc₂] : f (c₁ + c₂) = c₁' + c₂'))
  refine LinearMap.congr_fun (isVertexHom_ext h h' fun s a b => ?_) x
  change TensorProduct.map _ _ (coprod p ε₁ ε₃ c₁ c₂ (gen _ _ _ _ s a b)) =
    coprod _ _ _ _ _ (map f _ _ _ (gen _ _ _ _ s a b))
  rw [map_gen, coprod_gen, coprod_gen, map_deltaGen]

end Map

variable {p ε₁ ε₃ c₁ c₂} in
/-- **Compatibility with the truncations.** Let `ε₁` be a unit, `ε₁α = ε₃`, `ε₁c₁ = L₁` and `ε₁c₂ = L₂`. The coproduct
followed by the truncations to `L₁` and to `L₂` factors is the truncation to `L₁ + L₂` factors followed by the
homomorphism that distributes the copies to two factors. -/
theorem truncation_coprod {α : R} (hε : IsUnit ε₁) (hα : ε₁ * α = ε₃) {L₁ L₂ : ℕ} (hc₁ : ε₁ * c₁ = L₁)
    (hc₂ : ε₁ * c₂ = L₂) :
    (tensorHom (truncation (p := p) hε hα hc₁) (truncation hε hα hc₂)).comp (coprod p ε₁ ε₃ c₁ c₂) =
      (copiesSplit p α L₂).comp (truncation hε hα (L := L₁ + L₂) (by rw [mul_add, hc₁, hc₂, Nat.cast_add])) := by
  refine hom_ext fun s a b => ?_
  rw [hom_comp_apply, hom_comp_apply, coprod_gen, deltaGen, tensorHom_deltaOf, truncation_gen, hc₁]
  simp only [truncation_gen]
  exact (copiesSplit_normMiura hα L₁ L₂ s a b).symm

/-! ### Coassociativity -/

/-- For all parameters the formula for the coproduct is associative. -/
private theorem deltaGen_assoc (s : ℕ) (a b : I) : tensorAssoc R _ _ _
    (deltaOf ε₁ ε₃ (ε₁ * (c₁ + c₂)) (deltaGen p ε₁ ε₃ c₁ c₂) (gen p ε₁ ε₃ c₃) s a b) =
      deltaOf ε₁ ε₃ (ε₁ * c₁) (gen p ε₁ ε₃ c₁) (deltaGen p ε₁ ε₃ c₂ c₃) s a b := by
  let f := MatPar₃.hom ε₁ ε₃ ![c₁, c₂, c₃]
  have h₁ : f e₁ = ε₁ := hom_e₁ _ _ _
  have h₃ : f e₃ = ε₃ := hom_e₃ _ _ _
  have hc₁ : f (c 0) = c₁ := hom_c _ _ _ 0
  have hc₂ : f (c 1) = c₂ := hom_c _ _ _ 1
  have hc₃ : f (c 2) = c₃ := hom_c _ _ _ 2
  have h := congrArg (TensorProduct.map (map f h₁ h₃ hc₁) (TensorProduct.map (map f h₁ h₃ hc₂) (map f h₁ h₃ hc₃)))
    (deltaGen_assoc_univ p s a b)
  rw [map_tensorAssoc, map_deltaOf (map_tensor_isVertexHom f h₁ h₃ hc₁ hc₂) (map_isVertexHom f h₁ h₃ hc₃),
    map_deltaOf (map_isVertexHom f h₁ h₃ hc₁) (map_tensor_isVertexHom f h₁ h₃ hc₂ hc₃)] at h
  simpa only [map_deltaGen, map_gen, map_mul, map_add, h₁, h₃, hc₁, hc₂] using h

variable {p c₁ c₂} in
/-- Change of the parameter `c` along an equality: the homomorphism that maps generators to generators. -/
def castC (h : c₁ = c₂) : VertexAlgHom R (MatW1Inf p R ε₁ ε₃ c₁) (MatW1Inf p R ε₁ ε₃ c₂) :=
  (map_isVertexHom (RingHom.id R) (rfl : RingHom.id R ε₁ = ε₁) (rfl : RingHom.id R ε₃ = ε₃)
    (h : RingHom.id R c₁ = c₂)).toSuperHom (map_proj _ _ _ _)

variable {p c₁ c₂} in
/-- The values of the change of the parameter on the generators. -/
@[simp] theorem castC_gen (h : c₁ = c₂) (s : ℕ) (a b : I) :
    castC ε₁ ε₃ h (gen p ε₁ ε₃ c₁ s a b) = gen p ε₁ ε₃ c₂ s a b := map_gen (RingHom.id R) rfl rfl h s a b

/-- **Coassociativity.** The two homomorphisms from the algebra with the parameter `c₁ + c₂ + c₃` to the tensor product
of the three algebras with the parameters `c₁`, `c₂` and `c₃` are equal. -/
theorem coprod_coassoc : (tensorAssoc R _ _ _).comp ((tensorHom (coprod p ε₁ ε₃ c₁ c₂)
      (VertexAlgHom.id (𝕜 := R) (MatW1Inf p R ε₁ ε₃ c₃))).comp (coprod p ε₁ ε₃ (c₁ + c₂) c₃)) =
    (tensorHom (VertexAlgHom.id (𝕜 := R) (MatW1Inf p R ε₁ ε₃ c₁)) (coprod p ε₁ ε₃ c₂ c₃)).comp
      ((coprod p ε₁ ε₃ c₁ (c₂ + c₃)).comp (castC (p := p) ε₁ ε₃ (add_assoc c₁ c₂ c₃))) := by
  refine hom_ext fun s a b => ?_
  rw [hom_comp_apply, hom_comp_apply, hom_comp_apply, hom_comp_apply, castC_gen, coprod_gen, coprod_gen, deltaGen,
    deltaGen, tensorHom_deltaOf, tensorHom_deltaOf]
  simp only [coprod_gen]
  exact deltaGen_assoc p ε₁ ε₃ c₁ c₂ c₃ s a b

end Coproduct

end MatW1Inf

end RectangularW.Super
