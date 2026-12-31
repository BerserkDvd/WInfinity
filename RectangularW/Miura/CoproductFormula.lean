module

public import VertexAlgebraTools.Constructions.TensorProducts
public import Mathlib.Algebra.BigOperators.NatAntidiagonal

import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The formula for the coproduct of matrices of generating fields

Let `uₛ^{ab}` and `vₛ^{ab}` be families of vectors in two vertex superalgebras `V` and `W`. The formula for the
coproduct is the family

`uₛ^{ab} ⊗ 1 + ∑_{r+q=s} (-ε₃)ʳ C(x, r) 1 ⊗ ∂ʳv_q^{ab}`
`  + ε₁ ∑_{p+r+q+1=s} (-ε₃)ʳ C(x - (p + 1), r) ∑ₑ uₚ^{ae} ⊗ ∂ʳv_q^{eb}`

of vectors of `V ⊗ W` (`deltaOf`), with the binomial coefficients `C(x, r) = x(x - 1)⋯(x - r + 1)/r!`. Up to a
normalization (`smul_deltaOf`) these are the coefficients of the product of two matrix-valued differential operators
with the coefficients `uₛ` and `vₛ`. The formula is compatible with homomorphisms (`map_deltaOf`, `tensorHom_deltaOf`).
It contains no signs for odd vectors, so it is the same for even matrix indices and for even and odd ones. The cases
`s = 0` and `s = 1` are `deltaOf_zero` and `deltaOf_one`.

`splitIndex L` distributes the factors of a Miura operator to the two factors of a tensor product: the factors with the
numbers `i < L` belong to the second one, the others to the first one (`map_splitIndex`).
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra
open scoped TensorProduct

section DeltaOf

variable {R V W I : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]
  [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W] [Fintype I]

/-- **The formula for the coproduct**, for families of vectors `uₛ^{ab}` and `vₛ^{ab}` in two vertex
superalgebras:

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
  [VertexSuperAlgebra S V'] [AddCommGroup W'] [Module S W'] [VertexSuperAlgebra S W']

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
theorem tensorHom_deltaOf {V' W' : Type*} [AddCommGroup V'] [Module R V'] [VertexSuperAlgebra R V'] [AddCommGroup W']
    [Module R W'] [VertexSuperAlgebra R W'] (f : VertexAlgHom R V V') (g : VertexAlgHom R W W') (ε₁ ε₃ x : R)
    (u : ℕ → I → I → V) (v : ℕ → I → I → W) (s : ℕ) (a b : I) : tensorHom f g (deltaOf ε₁ ε₃ x u v s a b) =
      deltaOf ε₁ ε₃ x (fun s a b => f (u s a b)) (fun s a b => g (v s a b)) s a b :=
  map_deltaOf (isVertexHom_of_hom f) (isVertexHom_of_hom g) ε₁ ε₃ x u v s a b

/-- The normalization of the coefficients: for `ε₁α = ε₃` the formula for the vectors `ε₁ˢuₛ` and `ε₁ˢvₛ` is `ε₁ˢ` times
the formula for the vectors `uₛ` and `vₛ` with the parameters `1` and `α` in place of `ε₁` and `ε₃`. -/
theorem smul_deltaOf {ε₁ ε₃ α : R} (hα : ε₁ * α = ε₃) (x : R) (u : ℕ → I → I → V) (v : ℕ → I → I → W) (s : ℕ)
    (a b : I) : ε₁ ^ s • deltaOf 1 α x u v s a b =
      deltaOf ε₁ ε₃ x (fun s a b => ε₁ ^ s • u s a b) (fun s a b => ε₁ ^ s • v s a b) s a b := by
  have h1 : ∀ r, (-ε₃) ^ r = ε₁ ^ r * (-α) ^ r := fun r => by rw [← hα, ← mul_neg, mul_pow]
  simp only [deltaOf, h1, iter_T_smul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_add, Finset.smul_sum,
    smul_smul]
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

/-- The formula for the fields of weight one: `u₀^{ab} ⊗ 1 + 1 ⊗ v₀^{ab}`. -/
theorem deltaOf_zero (ε₁ ε₃ x : R) (u : ℕ → I → I → V) (v : ℕ → I → I → W) (a b : I) :
    deltaOf ε₁ ε₃ x u v 0 a b = u 0 a b ⊗ₜ vac (𝕜 := R) + vac (𝕜 := R) ⊗ₜ v 0 a b := by
  rw [deltaOf]
  simp

/-- The formula for the fields of weight two:
`u₁^{ab} ⊗ 1 + 1 ⊗ v₁^{ab} - ε₃x 1 ⊗ ∂v₀^{ab} + ε₁ ∑ₑ u₀^{ae} ⊗ v₀^{eb}`. -/
theorem deltaOf_one (ε₁ ε₃ x : R) (u : ℕ → I → I → V) (v : ℕ → I → I → W) (a b : I) :
    deltaOf ε₁ ε₃ x u v 1 a b = u 1 a b ⊗ₜ vac (𝕜 := R) + vac (𝕜 := R) ⊗ₜ v 1 a b -
      (ε₃ * x) • (vac (𝕜 := R) ⊗ₜ[R] T (𝕜 := R) (v 0 a b)) + ε₁ • ∑ e, u 0 a e ⊗ₜ[R] v 0 e b := by
  rw [deltaOf, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    Finset.sum_range_one, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  simp only [zero_add, pow_zero, pow_one, genChoose_zero_right, genChoose_one_right, mul_one,
    Function.iterate_zero_apply, Function.iterate_one, one_smul]
  module

end DeltaOf

/-! ### The distribution of the factors of a Miura operator to two sets -/

/-- The place of the copy `i`: the copies `i < L` go to the second factor, and the copy `L + i` becomes the copy `i` of
the first factor. -/
def splitIndex (L i : ℕ) : ℕ ⊕ ℕ := if i < L then .inr i else .inl (i - L)

/-- The copies `i < L` go to the second factor. -/
theorem splitIndex_of_lt {L i : ℕ} (h : i < L) : splitIndex L i = .inr i := ite_eq_left h

/-- The copy `L + i` becomes the copy `i` of the first factor. -/
theorem splitIndex_add (L i : ℕ) : splitIndex L (L + i) = .inl i := by
  rw [splitIndex, ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- Different copies have different places. -/
theorem splitIndex_injective (L : ℕ) : Function.Injective (splitIndex L) := fun i j h => by
  unfold splitIndex at h
  split_ifs at h with hi hj hj
  · exact Sum.inr_injective h
  · have := Sum.inl_injective h
    omega

/-- The factors of the Miura operator with `L₁ + L₂` factors: first those that belong to the first factor of the tensor
product, then those that belong to the second one. -/
theorem map_splitIndex (L₁ L₂ : ℕ) : (List.range (L₁ + L₂)).reverse.map (splitIndex L₂) =
    (List.range L₁).reverse.map .inl ++ (List.range L₂).reverse.map .inr := by
  rw [Nat.add_comm, List.range_add, List.reverse_append, List.map_append, ← List.map_reverse, List.map_map]
  congr 1
  · exact List.map_congr_left fun i _ => splitIndex_add L₂ i
  · exact List.map_congr_left fun i hi => splitIndex_of_lt (List.mem_range.mp (List.mem_reverse.mp hi))

end RectangularW
