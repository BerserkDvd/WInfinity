module

public import RectangularW.Construction.FactorParameters
public import RectangularW.Miura.CoproductFormula
public import RectangularW.Miura.Product
public import RectangularW.ParameterChange
public import RectangularW.Truncation
public import VertexAlgebraTools.Constructions.Coproducts

import RectangularW.Points
import VertexAlgebraTools.Constructions.Commutants
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The coproduct of `W_{1+∞}` with matrix coefficients

Let `I` be a finite set with at least two elements. For all parameters `ε₁, ε₃, c₁, c₂` in every commutative
`ℚ`-algebra `R` there is a homomorphism of vertex algebras

`coprod : MatW1Inf I R ε₁ ε₃ (c₁ + c₂) → MatW1Inf I R ε₁ ε₃ c₁ ⊗ MatW1Inf I R ε₁ ε₃ c₂`

with the values (`coprod_gen`, `deltaGen`; here `C(x, r) = x(x - 1)⋯(x - r + 1)/r!`)

`Δuₛ^{ab} = uₛ^{ab} ⊗ 1 + ∑_{r+q=s} (-ε₃)ʳ C(ε₁c₁, r) 1 ⊗ ∂ʳu_q^{ab}`
`  + ε₁ ∑_{p+r+q+1=s} (-ε₃)ʳ C(ε₁c₁ - (p + 1), r) ∑ₑ uₚ^{ae} ⊗ ∂ʳu_q^{eb}`.

This is the formula for the coefficients of a product of two matrix-valued differential operators. The right side is
defined for arbitrary families of vectors in place of the generators (`deltaOf` in
`RectangularW.Miura.CoproductFormula`).

* `copiesSplit I α L`: the homomorphism from the copies of the affine vertex algebra of `𝔤𝔩(I)` to the tensor product
  of two such algebras that sends the copies `i < L` to the second factor and the copies `i ≥ L` to the first factor.
  It maps the coefficients of the Miura operator with `L₁ + L₂` factors to the coefficients of the product of two
  operators, with `L₁` and with `L₂` factors (`copiesSplit_miura`, `copiesSplit_normMiura`).
* `MatW1Inf.truncation_coprod`: for `ε₁c₁ = L₁` and `ε₁c₂ = L₂` the truncations to `L₁`, `L₂` and `L₁ + L₂` factors
  intertwine the coproduct with this homomorphism.
* `MatW1Inf.coprod_coassoc`: the coproduct is coassociative.
* `MatW1Inf.map_coprod`: it is compatible with a change of the parameters and of the base ring.

*Proof.* First let the parameters be the variables of the polynomial ring `ℚ[ε₁, ε₃, c₀, c₁, c₂]` (`MatPar₃`), with
one parameter `cᵢ` for each factor of a tensor product. Numbers `L₀, L₁, L₂` define the point `cᵢ = Lᵢ/ε₁`. A
polynomial that vanishes at these points for all large `Lᵢ` is zero (`MatPar₃.eq_zero_of_valueAt`). The value of a
generator at a point is a normalized coefficient of the Miura operator with `Lᵢ` factors. If `Lᵢ` is large, the values
of finitely many ordered words are linearly independent, and in free modules tensor products of linearly independent
families are linearly independent. So two vectors of a tensor product of the algebras are equal if they have the same
values at all points (`EventuallyIndependent.tensor`, `EventuallyIndependent.eq`, `MatW1Inf.detects_point`).

By the product formula for Miura operators, the values of the right sides `Δuₛ^{ab}` of the formula above are the images
of the normalized coefficients of the Miura operator with `L₀ + L₁` factors under `copiesSplit`. So they have the
operator products of the generators at all points, and hence over the polynomial ring. There `ε₃` is not a zero divisor,
and the universal property gives the homomorphism. A change of the base ring gives it for all parameters.

Coassociativity is an identity between the values on the generators. By the same arguments it is enough to verify it at
the points. There both sides distribute `L₀ + L₁ + L₂` copies to three factors (`copiesSplit_coassoc`).

For integral lengths this is the parabolic induction of N. Genra, arXiv:1806.04417, Theorem 6.1, for rectangular
W-algebras; see also R. Kodera and M. Ueda, arXiv:2107.00780, §5.
Eberhardt and Procházka, arXiv:1910.00041, §3.1, observe that this coproduct is a consequence of the product structure
of the Miura operators. Rapčák, arXiv:1910.00031, §5.1, writes the formula for the weights one, two and three, also
for supermatrices, and conjectures that it defines a coproduct. In the formula of Gaiotto, Rapčák and Zhou,
arXiv:2309.16929, §4, the derivatives act on the first factor, because the coefficients of the differential operators
stand on the right of the derivatives there.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra
open scoped TensorProduct

/-! ### The distribution of the copies to two factors -/

section Split

/-- Two families of copies of the affine vertex algebra that commute with each other form one family of copies. -/
theorem CopiesOPE.sumElim {R V ι κ I : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]
    [VertexAlgebra R V] [DecidableEq I] {α : R} {J : ι → I → I → V} {J' : κ → I → I → V} (h : CopiesOPE α J)
    (h' : CopiesOPE α J') (hc : ∀ i j (a b c d : I) (n : ℕ), prod (𝕜 := R) (n : ℤ) (J i a b) (J' j c d) = 0) :
    CopiesOPE α (Sum.elim J J') where
  zero := Sum.rec h.zero h'.zero
  one := Sum.rec h.one h'.one
  ge_two := Sum.rec h.ge_two h'.ge_two
  ne {i j} hij := by
    rcases i with i | i <;> rcases j with j | j
    · exact h.ne fun e => hij (congrArg _ e)
    · exact hc i j
    · exact fun a b c d => prod_nonneg_symm (hc j i c d a b)
    · exact h'.ne fun e => hij (congrArg _ e)

variable {R I : Type*} [CommRing R] [Algebra ℚ R] [DecidableEq I] {α : R}

variable (α) in
/-- The currents of the first factor (`Sum.inl i`) and of the second factor (`Sum.inr i`) of the tensor product of two
algebras `AffineCopies I α`. -/
def pairCur : ℕ ⊕ ℕ → I → I → AffineCopies I α ⊗[R] AffineCopies I α :=
  Sum.elim (fun i a b => cur α i a b ⊗ₜ vac (𝕜 := R)) fun i a b => vac (𝕜 := R) ⊗ₜ cur α i a b

/-- The currents of the two factors have the operator products of currents of commuting copies. -/
theorem pairCur_copiesOPE : CopiesOPE (I := I) α (pairCur α) :=
  have hl := (cur_copiesOPE (I := I) α).map (isVertexHom_of_hom (tensorInl R (AffineCopies I α) (AffineCopies I α)))
  have hr := (cur_copiesOPE (I := I) α).map (isVertexHom_of_hom (tensorInr R (AffineCopies I α) (AffineCopies I α)))
  CopiesOPE.sumElim hl hr fun i j a b c d n => (prod_tmul_vac_left _ _ _ _).trans (by
    rw [prod_vac_nonneg _ _ (Int.natCast_nonneg n), TensorProduct.zero_tmul])

variable (I α) in
/-- **The distribution of the copies to two factors.** The homomorphism of vertex algebras that maps the currents of the
copies `i < L` to the currents of the second factor, and those of the copies `L + i` to the currents of the copies `i`
of the first factor. -/
def copiesSplit (L : ℕ) : VertexAlgHom R (AffineCopies I α) (AffineCopies I α ⊗[R] AffineCopies I α) :=
  copiesLift (pairCur_copiesOPE.comp (splitIndex_injective L))

/-- The images of the currents of the copies `i < L`. -/
theorem copiesSplit_cur_of_lt {L i : ℕ} (h : i < L) (a b : I) :
    copiesSplit I α L (cur α i a b) = vac (𝕜 := R) ⊗ₜ cur α i a b := by
  rw [copiesSplit, copiesLift_cur, splitIndex_of_lt h]; rfl

/-- The images of the currents of the other copies. -/
theorem copiesSplit_cur_add (L i : ℕ) (a b : I) :
    copiesSplit I α L (cur α (L + i) a b) = cur α i a b ⊗ₜ vac (𝕜 := R) := by
  rw [copiesSplit, copiesLift_cur, splitIndex_add]; rfl

/-- **The distribution of the copies to three factors.** The copies `i < L₃` go to the third factor, the next `L₂`
copies to the second factor, and the other ones to the first factor. This can be done in two steps in two ways. -/
theorem copiesSplit_coassoc (L₂ L₃ : ℕ) : (tensorAssoc R _ _ _).comp
      ((tensorHom (copiesSplit I α L₂) (VertexAlgHom.id (𝕜 := R) _)).comp (copiesSplit I α L₃)) =
    (tensorHom (VertexAlgHom.id (𝕜 := R) _) (copiesSplit I α L₃)).comp (copiesSplit I α (L₂ + L₃)) := by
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
    VertexAlgHom.map_vac (copiesSplit I α L₃)]
  rfl

variable [Fintype I] {ε₁ ε₃ : R}

/-- **The Miura operator with `L₁ + L₂` factors is a product of two operators**, with `L₁` and with `L₂` factors: the
homomorphism that distributes the copies to two factors maps its coefficients to the formula `deltaOf` for the
coefficients of the two operators. -/
theorem copiesSplit_miura (L₁ L₂ s : ℕ) (a b : I) : copiesSplit I α L₂ (miura α (L₁ + L₂) (s + 1) a b) =
    deltaOf 1 α (L₁ : R) (fun s => miura α L₁ (s + 1)) (fun s => miura α L₂ (s + 1)) s a b := by
  -- the coefficients of the two operators
  have hl : ∀ s a b, miuraOf (pairCur (I := I) α) α ((List.range L₁).reverse.map .inl) s a b =
      miura α L₁ s a b ⊗ₜ vac (𝕜 := R) := fun s a b => by
    rw [miuraOf_list_map, miura_eq_miuraOf]
    exact (hom_miuraOf (cur α) α (tensorInl R (AffineCopies I α) (AffineCopies I α)) _ s a b).symm
  have hr : ∀ s a b, miuraOf (pairCur (I := I) α) α ((List.range L₂).reverse.map .inr) s a b =
      vac (𝕜 := R) ⊗ₜ miura α L₂ s a b := fun s a b => by
    rw [miuraOf_list_map, miura_eq_miuraOf]
    exact (hom_miuraOf (cur α) α (tensorInr R (AffineCopies I α) (AffineCopies I α)) _ s a b).symm
  have hc : ∀ i ∈ (List.range L₁).reverse.map .inl, ∀ j ∈ (List.range L₂).reverse.map .inr, ∀ (a b c d : I) (n : ℕ),
      prod (𝕜 := R) (n : ℤ) (pairCur α i a b) (pairCur α j c d) = 0 := fun i hi j hj => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hi
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hj
    exact pairCur_copiesOPE.ne Sum.inl_ne_inr
  rw [copiesSplit, copiesLift_miura, ← miuraOf_list_map, map_splitIndex, miuraOf_append_split hc, deltaOf]
  simp only [hl, hr, List.length_map, List.length_reverse, List.length_range, iter_T_right, prod_tmul_vac_left,
    prod_neg_one_vac, one_mul]

/-- The images of the normalized coefficients `ε₁ˢUₛ₊₁` of the Miura operator with `L₁ + L₂` factors under the
homomorphism that distributes the copies to two factors, for `ε₃ = ε₁α`. -/
theorem copiesSplit_normMiura (hα : ε₁ * α = ε₃) (L₁ L₂ s : ℕ) (a b : I) :
    copiesSplit I α L₂ (normMiura ε₁ α (L₁ + L₂) s a b) =
      deltaOf ε₁ ε₃ (L₁ : R) (normMiura ε₁ α L₁) (normMiura ε₁ α L₂) s a b := by
  rw [normMiura, map_smul, copiesSplit_miura, smul_deltaOf hα]
  rfl

/-- Associativity of the product of three Miura operators, with `L₁`, `L₂` and `L₃` factors. -/
private theorem deltaOf_normMiura_assoc (hα : ε₁ * α = ε₃) (L₁ L₂ L₃ s : ℕ) (a b : I) :
    tensorAssoc R _ _ _ (deltaOf ε₁ ε₃ ((L₁ + L₂ : ℕ) : R)
      (fun s a b => copiesSplit I α L₂ (normMiura ε₁ α (L₁ + L₂) s a b)) (normMiura ε₁ α L₃) s a b) =
    deltaOf ε₁ ε₃ (L₁ : R) (normMiura ε₁ α L₁)
      (fun s a b => copiesSplit I α L₃ (normMiura ε₁ α (L₂ + L₃) s a b)) s a b := by
  have h := congrArg (fun f => f (normMiura ε₁ α (L₁ + L₂ + L₃) s a b)) (copiesSplit_coassoc (I := I) (α := α) L₂ L₃)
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
`  + ε₁ ∑_{p+r+q+1=s} (-ε₃)ʳ C(ε₁c₁ - (p + 1), r) ∑ₑ uₚ^{ae} ⊗ ∂ʳu_q^{eb}`. -/
def deltaGen (ε₁ ε₃ c₁ c₂ : R) (s : ℕ) (a b : I) : MatW1Inf I R ε₁ ε₃ c₁ ⊗[R] MatW1Inf I R ε₁ ε₃ c₂ :=
  deltaOf ε₁ ε₃ (ε₁ * c₁) (gen ε₁ ε₃ c₁) (gen ε₁ ε₃ c₂) s a b

variable {S : Type*} [CommRing S] [Algebra ℚ S] {ε₁ ε₃ c₁ c₂ : R} {ε₁' ε₃' c₁' c₂' : S} (f : R →+* S)
  (h₁ : f ε₁ = ε₁') (h₃ : f ε₃ = ε₃') (hc₁ : f c₁ = c₁') (hc₂ : f c₂ = c₂')

/-- A change of the parameters maps the coproduct of a generator to the coproduct of the generator. -/
theorem map_deltaGen (s : ℕ) (a b : I) : TensorProduct.map (map f h₁ h₃ hc₁) (map f h₁ h₃ hc₂)
    (deltaGen ε₁ ε₃ c₁ c₂ s a b) = deltaGen ε₁' ε₃' c₁' c₂' s a b := by
  rw [deltaGen, map_deltaOf (map_isVertexHom f h₁ h₃ hc₁) (map_isVertexHom f h₁ h₃ hc₂), map_mul, h₁, h₃, hc₁]
  simp only [map_gen]
  rfl

end DeltaGen

/-! ### The formula over the polynomial ring of the parameters -/

section Universal

open Filter MatPar₃

/-- The value at the point `cᵢ = Lᵢ/ε₁`, for the algebra with the parameter `cᵢ`: the homomorphism that maps the
generators to the normalized coefficients of the Miura operator with `Lᵢ` factors. -/
def point (I : Type*) [DecidableEq I] [Fintype I] [Nontrivial I] (i : Fin 3) (L : Fin 3 → ℕ) :
    MatW1Inf I MatPar₃ e₁ e₃ (c i) →ₛₗ[valueAt L] AffineCopies I (GenRing.eps₃ * GenRing.inv) :=
  (truncation GenRing.isUnit_eps₁ GenRing.eps₁_mul_alpha (GenRing.eps₁_mul_charge (L i))).toLinearMap ∘ₛₗ
    map (valueAt L) (valueAt_e₁ L) (valueAt_e₃ L) (valueAt_c L i)

/-- The value at a point is a homomorphism of vertex algebras. -/
theorem point_isVertexHom (i : Fin 3) (L : Fin 3 → ℕ) : IsVertexHom (point I i L) :=
  (isVertexHom_of_hom _).comp (map_isVertexHom _ _ _ _)

/-- The values of the generators. -/
theorem point_gen (i : Fin 3) (L : Fin 3 → ℕ) (s : ℕ) (a b : I) : point I i L (gen e₁ e₃ (c i) s a b) =
    normMiura GenRing.eps₁ (GenRing.eps₃ * GenRing.inv) (L i) s a b := by
  rw [point, LinearMap.comp_apply, map_gen]
  exact truncation_gen _ _ _ s a b

/-- **The values at the points detect the vectors.** With `EventuallyIndependent.tensor` and
`EventuallyIndependent.eq`, an identity in a tensor product of the algebras over the polynomial ring can be checked for
the Miura operators. -/
theorem detects_point (i : Fin 3) : EventuallyIndependent atTop basis (point I i) := fun t => by
  filter_upwards [eventually_ge_atTop fun _ => t.sup fun m => listDeg matWt (ordered m)] with L hL
  simp only [point, LinearMap.comp_apply, map_basis]
  exact ((linearIndepOn_scaledWord (GenRing.eps₃ * GenRing.inv) GenRing.isUnit_eps₁ (L i)).congr
    fun m _ => (eval_normMiura_basis m).symm).mono fun m hm =>
      (Finset.le_sup (f := fun m => listDeg matWt (ordered m)) hm).trans (hL i)

/-- At the points the coproduct of a generator is the image of a coefficient of the Miura operator with `Lᵢ + Lⱼ`
factors. -/
private theorem map_point_deltaGen (i j : Fin 3) (L : Fin 3 → ℕ) (s : ℕ) (a b : I) :
    TensorProduct.map (point I i L) (point I j L) (deltaGen e₁ e₃ (c i) (c j) s a b) =
      copiesSplit I _ (L j) (normMiura GenRing.eps₁ (GenRing.eps₃ * GenRing.inv) (L i + L j) s a b) := by
  rw [deltaGen, map_deltaOf (point_isVertexHom i L) (point_isVertexHom j L), map_mul, valueAt_e₁, valueAt_e₃, valueAt_c,
    GenRing.eps₁_mul_charge, copiesSplit_normMiura GenRing.eps₁_mul_alpha]
  simp only [point_gen]

/-- Over the polynomial ring the coproducts of the generators have the operator products of the generators. -/
private theorem deltaGen_matrixOPE_univ : MatrixOPE e₁ e₃ (c 0 + c 1) (deltaGen (I := I) e₁ e₃ (c 0) (c 1)) := by
  have : Module.Free GenRing (AffineCopies I (GenRing.eps₃ * GenRing.inv)) :=
    (LinearOPE.IsLie.copies (currentOPE_isLie _)).free
  refine MatrixOPE.of_family (φ := fun L => TensorProduct.map (point I 0 L) (point I 1 L))
    (fun L => (point_isVertexHom 0 L).tensor (point_isVertexHom 1 L))
    (fun x y h => ((detects_point 0).tensor (detects_point 1)).eq (fun _ => eq_zero_of_valueAt) (.of_forall h))
    fun L => ?_
  simp only [map_point_deltaGen, valueAt_e₁, valueAt_e₃, map_add, valueAt_c]
  exact (MatrixOPE.of_miura (I := I) GenRing.eps₁_mul_alpha (GenRing.eps₁_mul_add_charge (L 0) (L 1))).map
    (isVertexHom_of_hom (copiesSplit I _ (L 1)))

/-- Over the polynomial ring the formula for the coproduct is associative. -/
private theorem deltaGen_assoc_univ (s : ℕ) (a b : I) : tensorAssoc MatPar₃ _ _ _
    (deltaOf e₁ e₃ (e₁ * (c 0 + c 1)) (deltaGen e₁ e₃ (c 0) (c 1)) (gen e₁ e₃ (c 2)) s a b) =
      deltaOf e₁ e₃ (e₁ * c 0) (gen e₁ e₃ (c 0)) (deltaGen e₁ e₃ (c 1) (c 2)) s a b := by
  have : Module.Free GenRing (AffineCopies I (GenRing.eps₃ * GenRing.inv)) :=
    (LinearOPE.IsLie.copies (currentOPE_isLie _)).free
  refine ((detects_point 0).tensor ((detects_point 1).tensor (detects_point 2))).eq (fun _ => eq_zero_of_valueAt)
    (.of_forall fun L => ?_)
  have p := fun i => point_isVertexHom (I := I) i L
  rw [map_tensorAssoc, map_deltaOf ((p 0).tensor (p 1)) (p 2), map_deltaOf (p 0) ((p 1).tensor (p 2))]
  simp only [map_point_deltaGen, point_gen, map_mul, map_add, valueAt_e₁, valueAt_e₃, valueAt_c,
    GenRing.eps₁_mul_add_charge, GenRing.eps₁_mul_charge]
  exact deltaOf_normMiura_assoc GenRing.eps₁_mul_alpha _ _ _ s a b

end Universal

/-! ### The coproduct for all parameters -/

section Coproduct

open MatPar₃

variable {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₃ c₁ c₂ c₃ : R)

/-- The linear map that maps the ordered words in the generators to the words in the vectors `deltaGen` is a
homomorphism of vertex algebras. -/
theorem eval_deltaGen_isVertexHom : IsVertexHom (eval (deltaGen ε₁ ε₃ c₁ c₂) :
    MatW1Inf I R ε₁ ε₃ (c₁ + c₂) →ₗ[R] MatW1Inf I R ε₁ ε₃ c₁ ⊗[R] MatW1Inf I R ε₁ ε₃ c₂) := by
  have := Module.Free.of_basis (basis (I := I) (ε₁ := e₁) (ε₃ := e₃) (c := c 0))
  have h := eval_isVertexHom isSMulRegular_e₃ (IsSMulRegular.lTensor _ (isSMulRegular isSMulRegular_e₃))
    (deltaGen_matrixOPE_univ (I := I))
  -- specialization of the parameters
  let f := MatPar₃.hom ε₁ ε₃ ![c₁, c₂, 0]
  have h₁ : f e₁ = ε₁ := hom_e₁ _ _ _
  have h₃ : f e₃ = ε₃ := hom_e₃ _ _ _
  have hc₁ : f (c 0) = c₁ := hom_c _ _ _ 0
  have hc₂ : f (c 1) = c₂ := hom_c _ _ _ 1
  have h' := eval_isVertexHom_of_map h₁ h₃ (by rw [map_add, hc₁, hc₂] : f (c 0 + c 1) = c₁ + c₂)
    (((map_isVertexHom (I := I) f h₁ h₃ hc₁).tensor (map_isVertexHom (I := I) f h₁ h₃ hc₂)).comp h)
  simpa only [LinearMap.comp_apply, eval_gen, map_deltaGen] using h'

/-- **The coproduct**, for all parameters in every commutative `ℚ`-algebra: the homomorphism of vertex algebras with the
values `coprod_gen` on the generators. -/
def coprod : VertexAlgHom R (MatW1Inf I R ε₁ ε₃ (c₁ + c₂)) (MatW1Inf I R ε₁ ε₃ c₁ ⊗[R] MatW1Inf I R ε₁ ε₃ c₂) :=
  (eval_deltaGen_isVertexHom ε₁ ε₃ c₁ c₂).toHom

/-- **The coproduct of the generators**, given by the formula `deltaGen`. -/
@[simp] theorem coprod_gen (s : ℕ) (a b : I) :
    coprod ε₁ ε₃ c₁ c₂ (gen ε₁ ε₃ (c₁ + c₂) s a b) = deltaGen ε₁ ε₃ c₁ c₂ s a b := eval_gen _ s a b

/-- The coproduct of the currents: `Δu₀^{ab} = u₀^{ab} ⊗ 1 + 1 ⊗ u₀^{ab}`. -/
theorem coprod_gen_zero (a b : I) : coprod ε₁ ε₃ c₁ c₂ (gen ε₁ ε₃ (c₁ + c₂) 0 a b) =
    gen ε₁ ε₃ c₁ 0 a b ⊗ₜ vac (𝕜 := R) + vac (𝕜 := R) ⊗ₜ gen ε₁ ε₃ c₂ 0 a b := by
  rw [coprod_gen, deltaGen, deltaOf_zero]

/-- The coproduct of the generators of weight two:
`Δu₁^{ab} = u₁^{ab} ⊗ 1 + 1 ⊗ u₁^{ab} - ε₁ε₃c₁ 1 ⊗ ∂u₀^{ab} + ε₁ ∑ₑ u₀^{ae} ⊗ u₀^{eb}`. -/
theorem coprod_gen_one (a b : I) : coprod ε₁ ε₃ c₁ c₂ (gen ε₁ ε₃ (c₁ + c₂) 1 a b) =
    gen ε₁ ε₃ c₁ 1 a b ⊗ₜ vac (𝕜 := R) + vac (𝕜 := R) ⊗ₜ gen ε₁ ε₃ c₂ 1 a b -
      (ε₁ * ε₃ * c₁) • (vac (𝕜 := R) ⊗ₜ[R] T (𝕜 := R) (gen ε₁ ε₃ c₂ 0 a b)) +
      ε₁ • ∑ e, gen ε₁ ε₃ c₁ 0 a e ⊗ₜ[R] gen ε₁ ε₃ c₂ 0 e b := by
  rw [coprod_gen, deltaGen, deltaOf_one]
  module

section Map

variable {S : Type*} [CommRing S] [Algebra ℚ S] {ε₁ ε₃ c₁ c₂} {ε₁' ε₃' c₁' c₂' : S} (f : R →+* S)
  (h₁ : f ε₁ = ε₁') (h₃ : f ε₃ = ε₃') (hc₁ : f c₁ = c₁') (hc₂ : f c₂ = c₂')

/-- **The coproduct is compatible with a change of the parameters** and of the base ring. -/
theorem map_coprod (x : MatW1Inf I R ε₁ ε₃ (c₁ + c₂)) :
    TensorProduct.map (map f h₁ h₃ hc₁) (map f h₁ h₃ hc₂) (coprod ε₁ ε₃ c₁ c₂ x) =
      coprod ε₁' ε₃' c₁' c₂' (map f h₁ h₃ (by rw [map_add, hc₁, hc₂]) x) := by
  have h := ((map_isVertexHom (I := I) f h₁ h₃ hc₁).tensor (map_isVertexHom (I := I) f h₁ h₃ hc₂)).comp
    (isVertexHom_of_hom (coprod ε₁ ε₃ c₁ c₂))
  have h' := (isVertexHom_of_hom (coprod (I := I) ε₁' ε₃' c₁' c₂')).comp
    (map_isVertexHom (I := I) f h₁ h₃ (by rw [map_add, hc₁, hc₂] : f (c₁ + c₂) = c₁' + c₂'))
  refine LinearMap.congr_fun (isVertexHom_ext h h' fun s a b => ?_) x
  change TensorProduct.map _ _ (coprod ε₁ ε₃ c₁ c₂ (gen _ _ _ s a b)) = coprod _ _ _ _ (map f _ _ _ (gen _ _ _ s a b))
  rw [map_gen, coprod_gen, coprod_gen, map_deltaGen]

end Map

variable {ε₁ ε₃ c₁ c₂} in
/-- **Compatibility with the truncations.** Let `ε₁` be a unit, `ε₁α = ε₃`, `ε₁c₁ = L₁` and `ε₁c₂ = L₂`. The coproduct
followed by the truncations to `L₁` and to `L₂` factors is the truncation to `L₁ + L₂` factors followed by the
homomorphism that distributes the copies to two factors. -/
theorem truncation_coprod {α : R} (hε : IsUnit ε₁) (hα : ε₁ * α = ε₃) {L₁ L₂ : ℕ} (hc₁ : ε₁ * c₁ = L₁)
    (hc₂ : ε₁ * c₂ = L₂) :
    (tensorHom (truncation (I := I) hε hα hc₁) (truncation hε hα hc₂)).comp (coprod ε₁ ε₃ c₁ c₂) =
      (copiesSplit I α L₂).comp (truncation hε hα (L := L₁ + L₂) (by rw [mul_add, hc₁, hc₂, Nat.cast_add])) := by
  refine hom_ext fun s a b => ?_
  rw [hom_comp_apply, hom_comp_apply, coprod_gen, deltaGen, tensorHom_deltaOf, truncation_gen, hc₁]
  simp only [truncation_gen]
  exact (copiesSplit_normMiura hα L₁ L₂ s a b).symm

/-! ### Coassociativity -/

/-- For all parameters the formula for the coproduct is associative. -/
private theorem deltaGen_assoc (s : ℕ) (a b : I) : tensorAssoc R _ _ _
    (deltaOf ε₁ ε₃ (ε₁ * (c₁ + c₂)) (deltaGen ε₁ ε₃ c₁ c₂) (gen ε₁ ε₃ c₃) s a b) =
      deltaOf ε₁ ε₃ (ε₁ * c₁) (gen ε₁ ε₃ c₁) (deltaGen ε₁ ε₃ c₂ c₃) s a b := by
  let f := MatPar₃.hom ε₁ ε₃ ![c₁, c₂, c₃]
  have h₁ : f e₁ = ε₁ := hom_e₁ _ _ _
  have h₃ : f e₃ = ε₃ := hom_e₃ _ _ _
  have hc₁ : f (c 0) = c₁ := hom_c _ _ _ 0
  have hc₂ : f (c 1) = c₂ := hom_c _ _ _ 1
  have hc₃ : f (c 2) = c₃ := hom_c _ _ _ 2
  have p₁ := map_isVertexHom (I := I) f h₁ h₃ hc₁
  have p₂ := map_isVertexHom (I := I) f h₁ h₃ hc₂
  have p₃ := map_isVertexHom (I := I) f h₁ h₃ hc₃
  have h := congrArg (TensorProduct.map (map f h₁ h₃ hc₁) (TensorProduct.map (map f h₁ h₃ hc₂) (map f h₁ h₃ hc₃)))
    (deltaGen_assoc_univ s a b)
  rw [map_tensorAssoc, map_deltaOf (p₁.tensor p₂) p₃, map_deltaOf p₁ (p₂.tensor p₃)] at h
  simpa only [map_deltaGen, map_gen, map_mul, map_add, h₁, h₃, hc₁, hc₂] using h

variable {c₁ c₂} in
/-- Change of the parameter `c` along an equality: the homomorphism that maps generators to generators. -/
def castC (h : c₁ = c₂) : VertexAlgHom R (MatW1Inf I R ε₁ ε₃ c₁) (MatW1Inf I R ε₁ ε₃ c₂) :=
  (map_isVertexHom (RingHom.id R) (rfl : RingHom.id R ε₁ = ε₁) (rfl : RingHom.id R ε₃ = ε₃)
    (h : RingHom.id R c₁ = c₂)).toHom

variable {c₁ c₂} in
/-- The values of the change of the parameter on the generators. -/
@[simp] theorem castC_gen (h : c₁ = c₂) (s : ℕ) (a b : I) :
    castC ε₁ ε₃ h (gen ε₁ ε₃ c₁ s a b) = gen ε₁ ε₃ c₂ s a b := map_gen (RingHom.id R) rfl rfl h s a b

/-- **Coassociativity.** The two homomorphisms from the algebra with the parameter `c₁ + c₂ + c₃` to the tensor product
of the three algebras with the parameters `c₁`, `c₂` and `c₃` are equal. -/
theorem coprod_coassoc : (tensorAssoc R _ _ _).comp ((tensorHom (coprod (I := I) ε₁ ε₃ c₁ c₂)
      (VertexAlgHom.id (𝕜 := R) (MatW1Inf I R ε₁ ε₃ c₃))).comp (coprod ε₁ ε₃ (c₁ + c₂) c₃)) =
    (tensorHom (VertexAlgHom.id (𝕜 := R) (MatW1Inf I R ε₁ ε₃ c₁)) (coprod ε₁ ε₃ c₂ c₃)).comp
      ((coprod ε₁ ε₃ c₁ (c₂ + c₃)).comp (castC (I := I) ε₁ ε₃ (add_assoc c₁ c₂ c₃))) := by
  refine hom_ext fun s a b => ?_
  rw [hom_comp_apply, hom_comp_apply, hom_comp_apply, hom_comp_apply, castC_gen, coprod_gen, coprod_gen, deltaGen,
    deltaGen, tensorHom_deltaOf, tensorHom_deltaOf]
  simp only [coprod_gen]
  exact deltaGen_assoc ε₁ ε₃ c₁ c₂ c₃ s a b

end Coproduct

end MatW1Inf

end RectangularW
