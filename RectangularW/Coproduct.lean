module

public import RectangularW.Miura.Product
public import RectangularW.ParameterChange
public import VertexAlgebraTools.Constructions.Coproducts
public import RectangularW.Truncation

import RectangularW.Points
import Mathlib.Algebra.MvPolynomial.Funext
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
defined for arbitrary families of vectors in place of the generators (`deltaOf`).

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

/-! ### The product formula in a tensor product -/

section DeltaOf

variable {R V W I : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]
  [AddCommGroup W] [Module R W] [VertexAlgebra R W] [Fintype I]

/-- **The formula for the coproduct**, for families of vectors `uₛ^{ab}` and `vₛ^{ab}` in two vertex algebras:

`uₛ^{ab} ⊗ 1 + ∑_{r+q=s} (-ε₃)ʳ C(x, r) 1 ⊗ ∂ʳv_q^{ab}`
`  + ε₁ ∑_{p+r+q+1=s} (-ε₃)ʳ C(x - (p + 1), r) ∑ₑ uₚ^{ae} ⊗ ∂ʳv_q^{eb}`.

Let `ε₃ = ε₁α`, `uₛ = ε₁ˢUₛ₊₁`, `vₛ = ε₁ˢVₛ₊₁` and `U₀ = V₀ = 1`. Then this is `ε₁ˢWₛ₊₁`, where the `Wₛ` are the
coefficients of the product `∑ₛ (-1)ˢWₛ(α∂)^{x+y-s}` of the operators `∑ₛ (-1)ˢUₛ(α∂)^{x-s}` and
`∑ₛ (-1)ˢVₛ(α∂)^{y-s}`. -/
def deltaOf (ε₁ ε₃ x : R) (u : ℕ → I → I → V) (v : ℕ → I → I → W) (s : ℕ) (a b : I) : V ⊗[R] W :=
  u s a b ⊗ₜ vac (𝕜 := R) +
    ∑ q ∈ Finset.HasAntidiagonal.antidiagonal s, ((-ε₃) ^ q.1 * genChoose x q.1) •
      (vac (𝕜 := R) ⊗ₜ[R] ((T (𝕜 := R))^[q.1]) (v q.2 a b)) +
    ∑ p ∈ Finset.range s, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal (s - (p + 1)),
      (ε₁ * ((-ε₃) ^ q.1 * genChoose (x - ((p + 1 : ℕ) : R)) q.1)) •
        ∑ e, u p a e ⊗ₜ[R] ((T (𝕜 := R))^[q.1]) (v q.2 e b)

section Map

variable {S V' W' : Type*} [CommRing S] [Algebra ℚ S] {σ : R →+* S} [AddCommGroup V'] [Module S V']
  [VertexAlgebra S V'] [AddCommGroup W'] [Module S W'] [VertexAlgebra S W']

/-- The image under the tensor product of two homomorphisms, which may be semilinear over a homomorphism of the base
rings. -/
theorem map_deltaOf {f : V →ₛₗ[σ] V'} {g : W →ₛₗ[σ] W'} (hf : IsVertexHom f) (hg : IsVertexHom g) (ε₁ ε₃ x : R)
    (u : ℕ → I → I → V) (v : ℕ → I → I → W) (s : ℕ) (a b : I) :
    TensorProduct.map f g (deltaOf ε₁ ε₃ x u v s a b) =
      deltaOf (σ ε₁) (σ ε₃) (σ x) (fun s a b => f (u s a b)) (fun s a b => g (v s a b)) s a b := by
  simp only [deltaOf, map_add, map_sum, map_smulₛₗ, TensorProduct.map_tmul, hf.map_vac, hg.map_vac, hg.map_iter_T,
    map_mul, map_pow, map_neg, map_genChoose, map_sub, map_natCast]

end Map

/-- The image under the tensor product of two homomorphisms over the same ring. -/
theorem tensorHom_deltaOf {V' W' : Type*} [AddCommGroup V'] [Module R V'] [VertexAlgebra R V'] [AddCommGroup W']
    [Module R W'] [VertexAlgebra R W'] (f : VertexAlgHom R V V') (g : VertexAlgHom R W W') (ε₁ ε₃ x : R)
    (u : ℕ → I → I → V) (v : ℕ → I → I → W) (s : ℕ) (a b : I) : tensorHom f g (deltaOf ε₁ ε₃ x u v s a b) =
      deltaOf ε₁ ε₃ x (fun s a b => f (u s a b)) (fun s a b => g (v s a b)) s a b :=
  map_deltaOf (isVertexHom_of_hom f) (isVertexHom_of_hom g) ε₁ ε₃ x u v s a b

/-- The normalization of the coefficients: for `ε₁α = ε₃` the formula for the vectors `ε₁ˢuₛ` and `ε₁ˢvₛ` is `ε₁ˢ` times
the formula for the vectors `uₛ` and `vₛ` with the parameters `1` and `α` in place of `ε₁` and `ε₃`. -/
theorem smul_deltaOf {ε₁ ε₃ α : R} (hα : ε₁ * α = ε₃) (x : R) (u : ℕ → I → I → V) (v : ℕ → I → I → W) (s : ℕ)
    (a b : I) : ε₁ ^ s • deltaOf 1 α x u v s a b =
      deltaOf ε₁ ε₃ x (fun s a b => ε₁ ^ s • u s a b) (fun s a b => ε₁ ^ s • v s a b) s a b := by
  have h1 : ∀ r, (-ε₃) ^ r = ε₁ ^ r * (-α) ^ r := fun r => by rw [← hα, ← mul_neg, mul_pow]
  have h2 : ∀ r (y : R) (w : W), ((T (𝕜 := R))^[r]) (y • w) = y • ((T (𝕜 := R))^[r]) w := fun r y w =>
    Function.Commute.iterate_left (f := T (𝕜 := R)) (g := (y • ·)) (fun w => map_smul _ y w) r w
  simp only [deltaOf, h1, h2, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_add, Finset.smul_sum, smul_smul]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hq]
    congr 1; ring
  · refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun e _ => ?_
    have hq' := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    have hp' := Finset.mem_range.mp hp
    obtain rfl : s = p + q.1 + q.2 + 1 := by omega
    congr 1; ring

end DeltaOf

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

/-- The place of the copy `i`: the copies `i < L` go to the second factor, and the copy `L + i` becomes the copy `i` of
the first factor. -/
def splitIndex (L i : ℕ) : ℕ ⊕ ℕ := if i < L then .inr i else .inl (i - L)

private theorem splitIndex_of_lt {L i : ℕ} (h : i < L) : splitIndex L i = .inr i := ite_eq_left h

private theorem splitIndex_add (L i : ℕ) : splitIndex L (L + i) = .inl i := by
  rw [splitIndex, ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- Different copies have different places. -/
theorem splitIndex_injective (L : ℕ) : Function.Injective (splitIndex L) := fun i j h => by
  unfold splitIndex at h
  split_ifs at h with hi hj hj
  · exact Sum.inr_injective h
  · have := Sum.inl_injective h
    omega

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

/-- The factors of the Miura operator with `L₁ + L₂` factors: first those that belong to the first factor of the tensor
product, then those that belong to the second one. -/
private theorem map_splitIndex (L₁ L₂ : ℕ) : (List.range (L₁ + L₂)).reverse.map (splitIndex L₂) =
    (List.range L₁).reverse.map .inl ++ (List.range L₂).reverse.map .inr := by
  rw [Nat.add_comm, List.range_add, List.reverse_append, List.map_append, ← List.map_reverse, List.map_map]
  congr 1
  · exact List.map_congr_left fun i _ => splitIndex_add L₂ i
  · exact List.map_congr_left fun i hi => splitIndex_of_lt (List.mem_range.mp (List.mem_reverse.mp hi))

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

/-! ### The parameters of three factors -/

/-- The polynomial ring `ℚ[ε₁, ε₃, c₀, c₁, c₂]`: the parameters `ε₁`, `ε₃` and one parameter `c` for each of the three
factors of a tensor product. -/
def MatPar₃ : Type := MvPolynomial (Fin 3) (MvPolynomial (Fin 2) ℚ)

namespace MatPar₃

open Filter

instance : CommRing MatPar₃ := inferInstanceAs (CommRing (MvPolynomial (Fin 3) (MvPolynomial (Fin 2) ℚ)))

instance : Algebra ℚ MatPar₃ := inferInstanceAs (Algebra ℚ (MvPolynomial (Fin 3) (MvPolynomial (Fin 2) ℚ)))

/-- The parameter `ε₁`. -/
def e₁ : MatPar₃ := MvPolynomial.C (MvPolynomial.X 0)

/-- The parameter `ε₃`. -/
def e₃ : MatPar₃ := MvPolynomial.C (MvPolynomial.X 1)

/-- The parameter `c` of the factor `i`. -/
def c (i : Fin 3) : MatPar₃ := MvPolynomial.X i

section Hom

variable {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₃ : R) (x : Fin 3 → R)

/-- Specialization of the parameters: the homomorphism `ℚ[ε₁, ε₃, c₀, c₁, c₂] → R` with given values. -/
def hom : MatPar₃ →+* R := MvPolynomial.eval₂Hom (MvPolynomial.eval₂Hom (algebraMap ℚ R) ![ε₁, ε₃]) x

/-- The value of `ε₁` under the specialization. -/
theorem hom_e₁ : hom ε₁ ε₃ x e₁ = ε₁ :=
  (MvPolynomial.eval₂Hom_C _ _ _).trans (MvPolynomial.eval₂Hom_X' _ _ 0)

/-- The value of `ε₃` under the specialization. -/
theorem hom_e₃ : hom ε₁ ε₃ x e₃ = ε₃ :=
  (MvPolynomial.eval₂Hom_C _ _ _).trans (MvPolynomial.eval₂Hom_X' _ _ 1)

/-- The values of the parameters `cᵢ` under the specialization. -/
theorem hom_c (i : Fin 3) : hom ε₁ ε₃ x (c i) = x i := MvPolynomial.eval₂Hom_X' _ _ i

end Hom

/-- The value of a polynomial at the point `cᵢ = Lᵢ/ε₁`, in the ring `ℚ[ε₁, ε₁⁻¹, ε₃]`. -/
def valueAt (L : Fin 3 → ℕ) : MatPar₃ →+* GenRing :=
  MvPolynomial.eval₂Hom (algebraMap (MvPolynomial (Fin 2) ℚ) GenRing) fun i => L i * GenRing.inv

/-- The value of `ε₁` at every point is the variable `ε₁`. -/
theorem valueAt_e₁ (L : Fin 3 → ℕ) : valueAt L e₁ = GenRing.eps₁ := MvPolynomial.eval₂Hom_C _ _ _

/-- The value of `ε₃` at every point is the variable `ε₃`. -/
theorem valueAt_e₃ (L : Fin 3 → ℕ) : valueAt L e₃ = GenRing.eps₃ := MvPolynomial.eval₂Hom_C _ _ _

/-- The value of `cᵢ` is `Lᵢ/ε₁`. -/
theorem valueAt_c (L : Fin 3 → ℕ) (i : Fin 3) : valueAt L (c i) = L i * GenRing.inv :=
  MvPolynomial.eval₂Hom_X' _ _ i

/-- **Polynomials in the parameters are determined by their values at the points** `cᵢ = Lᵢ/ε₁` for large `Lᵢ`. -/
theorem eq_zero_of_valueAt {p : MatPar₃} (h : ∀ᶠ L in atTop, valueAt L p = 0) : p = 0 := by
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp h
  -- the elements `L/ε₁` are different from each other
  refine (map_eq_zero_iff (MvPolynomial.map (algebraMap (MvPolynomial (Fin 2) ℚ) GenRing))
    (MvPolynomial.map_injective _ GenRing.algebraMap_injective)).mp
    (MvPolynomial.funext_set (fun i => (fun L : ℕ => (L : GenRing) * GenRing.inv) '' Set.Ici (L₀ i))
      (fun i => (Set.Ici_infinite _).image GenRing.natCast_mul_inv_injective.injOn) fun x hx => ?_)
  choose L hL hx using fun i => hx i trivial
  rw [← funext hx]
  exact (MvPolynomial.eval_map _ _ _).trans ((hL₀ L hL).trans (map_zero _).symm)

/-- `ε₃` is not a zero divisor in the polynomial ring. -/
theorem isSMulRegular_e₃ : IsSMulRegular MatPar₃ e₃ := by
  have : IsDomain MatPar₃ := inferInstanceAs (IsDomain (MvPolynomial (Fin 3) (MvPolynomial (Fin 2) ℚ)))
  have h : e₃ ≠ 0 := fun h => GenRing.eps₃_ne_zero (by rw [← valueAt_e₃ 0, h, map_zero])
  exact fun _ _ h' => mul_left_cancel₀ h h'

end MatPar₃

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

/-- The copies of the affine vertex algebra form a free module. -/
private theorem free_affineCopies {R : Type*} [CommRing R] [Algebra ℚ R] (I : Type*) [DecidableEq I] (α : R) :
    Module.Free R (AffineCopies I α) := by
  obtain ⟨_, _, _⟩ := LinearOPE.exists_creationFirst (G := ℕ × I × I) (fun _ => (0 : ℕ))
  exact Module.Free.of_basis (LinearOPE.basis (LinearOPE.IsLie.copies (currentOPE_isLie _)))

/-- At the points the coproduct of a generator is the image of a coefficient of the Miura operator with `Lᵢ + Lⱼ`
factors. -/
private theorem map_point_deltaGen (i j : Fin 3) (L : Fin 3 → ℕ) (s : ℕ) (a b : I) :
    TensorProduct.map (point I i L) (point I j L) (deltaGen e₁ e₃ (c i) (c j) s a b) =
      copiesSplit I _ (L j) (normMiura GenRing.eps₁ (GenRing.eps₃ * GenRing.inv) (L i + L j) s a b) := by
  rw [deltaGen, map_deltaOf (point_isVertexHom i L) (point_isVertexHom j L), map_mul, valueAt_e₁, valueAt_e₃, valueAt_c,
    GenRing.eps₁_mul_charge, copiesSplit_normMiura GenRing.eps₁_mul_alpha]
  simp only [point_gen]

/-- The parameter of the tensor product at the points: `ε₁(L/ε₁ + L'/ε₁) = L + L'`. -/
private theorem eps₁_mul_add_charge (L L' : ℕ) :
    GenRing.eps₁ * (L * GenRing.inv + L' * GenRing.inv) = ((L + L' : ℕ) : GenRing) := by
  rw [mul_add, GenRing.eps₁_mul_charge, GenRing.eps₁_mul_charge, Nat.cast_add]

/-- Over the polynomial ring the coproducts of the generators have the operator products of the generators. -/
private theorem deltaGen_matrixOPE_univ : MatrixOPE e₁ e₃ (c 0 + c 1) (deltaGen (I := I) e₁ e₃ (c 0) (c 1)) := by
  have := free_affineCopies I (GenRing.eps₃ * GenRing.inv)
  refine MatrixOPE.of_family (φ := fun L => TensorProduct.map (point I 0 L) (point I 1 L))
    (fun L => (point_isVertexHom 0 L).tensor (point_isVertexHom 1 L))
    (fun x y h => ((detects_point 0).tensor (detects_point 1)).eq (fun _ => eq_zero_of_valueAt) (.of_forall h))
    fun L => ?_
  simp only [map_point_deltaGen, valueAt_e₁, valueAt_e₃, map_add, valueAt_c]
  exact (MatrixOPE.of_miura (I := I) GenRing.eps₁_mul_alpha (eps₁_mul_add_charge (L 0) (L 1))).map
    (isVertexHom_of_hom (copiesSplit I _ (L 1)))

/-- Over the polynomial ring the formula for the coproduct is associative. -/
private theorem deltaGen_assoc_univ (s : ℕ) (a b : I) : tensorAssoc MatPar₃ _ _ _
    (deltaOf e₁ e₃ (e₁ * (c 0 + c 1)) (deltaGen e₁ e₃ (c 0) (c 1)) (gen e₁ e₃ (c 2)) s a b) =
      deltaOf e₁ e₃ (e₁ * c 0) (gen e₁ e₃ (c 0)) (deltaGen e₁ e₃ (c 1) (c 2)) s a b := by
  have := free_affineCopies I (GenRing.eps₃ * GenRing.inv)
  refine ((detects_point 0).tensor ((detects_point 1).tensor (detects_point 2))).eq (fun _ => eq_zero_of_valueAt)
    (.of_forall fun L => ?_)
  have p := fun i => point_isVertexHom (I := I) i L
  rw [map_tensorAssoc, map_deltaOf ((p 0).tensor (p 1)) (p 2), map_deltaOf (p 0) ((p 1).tensor (p 2))]
  simp only [map_point_deltaGen, point_gen, map_mul, map_add, valueAt_e₁, valueAt_e₃, valueAt_c, eps₁_mul_add_charge,
    GenRing.eps₁_mul_charge]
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
  rw [coprod_gen, deltaGen, deltaOf]
  simp

/-- The coproduct of the generators of weight two:
`Δu₁^{ab} = u₁^{ab} ⊗ 1 + 1 ⊗ u₁^{ab} - ε₁ε₃c₁ 1 ⊗ ∂u₀^{ab} + ε₁ ∑ₑ u₀^{ae} ⊗ u₀^{eb}`. -/
theorem coprod_gen_one (a b : I) : coprod ε₁ ε₃ c₁ c₂ (gen ε₁ ε₃ (c₁ + c₂) 1 a b) =
    gen ε₁ ε₃ c₁ 1 a b ⊗ₜ vac (𝕜 := R) + vac (𝕜 := R) ⊗ₜ gen ε₁ ε₃ c₂ 1 a b -
      (ε₁ * ε₃ * c₁) • (vac (𝕜 := R) ⊗ₜ[R] T (𝕜 := R) (gen ε₁ ε₃ c₂ 0 a b)) +
      ε₁ • ∑ e, gen ε₁ ε₃ c₁ 0 a e ⊗ₜ[R] gen ε₁ ε₃ c₂ 0 e b := by
  rw [coprod_gen, deltaGen, deltaOf, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, Finset.sum_range_one, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  simp only [zero_add, pow_zero, pow_one, genChoose_zero_right, genChoose_one_right, mul_one,
    Function.iterate_zero_apply, Function.iterate_one, one_smul]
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
