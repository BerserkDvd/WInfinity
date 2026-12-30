module

public import VertexAlgebraTools.Basic.Reconstruction
public import VertexAlgebraTools.Constructions.SuperTensorProducts

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The loop algebra of a vertex superalgebra

* `LaurentVoa R`: **the Laurent polynomials `R[t, t⁻¹]` as a vertex algebra.** A commutative algebra with a derivation
  is a commutative vertex algebra. For the derivation `d/dt` the field of `f` is the multiplication by `f(t + z)`,
  expanded in nonnegative powers of `z`. For the monomials this is

      (t^p)₍ₙ₎ t^q = C(p, -n-1) t^(p+q+n+1)  for `n < 0`,      (t^p)₍ₙ₎ t^q = 0  for `n ≥ 0`

  (`LaurentVoa.prod_mono`), where `C(p, i) = p(p-1)⋯(p-i+1)/i!`.
* `prod_tmul_mono`: **the products in the loop algebra.** Let `V` be a vertex superalgebra. The loop algebra is the
  tensor product `V ⊗ R[t, t⁻¹]` of vertex superalgebras. We write `a t^p` for `a ⊗ t^p`. Then

      (a t^p)₍ₙ₎(b t^q) = ∑_{i ≥ 0} C(p, i) (a₍ₙ₊ᵢ₎b) t^(p+q-i).

*Proof.* The Laurent polynomials are a vertex algebra by the reconstruction theorem. The generating fields are the
fields of the monomials. Their modes are multiples of powers of the shift `t^q ↦ t^(q+1)`, so they commute, and in
particular the fields are local. The compatibility with `d/dt` is the recursion `(i+1) C(p, i+1) = (p-i) C(p, i)`. The
formula for the products in the loop algebra follows from the definition of the products in a tensor product,
`(a ⊗ f)₍ₙ₎(b ⊗ g) = ∑ᵣ a₍ᵣ₎b ⊗ f₍ₙ₋₁₋ᵣ₎g`, because the Laurent polynomials are even.

*Sources.* R. E. Borcherds, Proc. Nat. Acad. Sci. U.S.A. 83 (1986) 3068, section 8; the formula for the products is in
M. Rosellen, arXiv:math/0607270, section 4.3.5.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra
open scoped TensorProduct

/-! ### Laurent polynomials -/

/-- **The Laurent polynomials** `R[t, t⁻¹]`, as a module over `R` with the basis `t^k`, `k ∈ ℤ`. This is a separate name
for the finitely supported functions on `ℤ`, such that the vertex algebra structure below belongs to this type only. -/
def LaurentVoa (R : Type*) [CommRing R] : Type _ := ℤ →₀ R

namespace LaurentVoa

variable (R : Type*) [CommRing R]

/-- The Laurent polynomials are an abelian group. -/
instance : AddCommGroup (LaurentVoa R) := inferInstanceAs (AddCommGroup (ℤ →₀ R))
/-- The Laurent polynomials are a module over `R`. -/
instance : Module R (LaurentVoa R) := inferInstanceAs (Module R (ℤ →₀ R))

/-- The monomial `t^k`. -/
def mono (k : ℤ) : LaurentVoa R := Finsupp.single k 1

/-- The monomials span the Laurent polynomials. -/
theorem span_mono : Submodule.span R (Set.range (mono R)) = ⊤ := by
  refine top_unique fun (x : ℤ →₀ R) _ => ?_
  induction x using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  | single k r =>
    have h : (Finsupp.single k r : ℤ →₀ R) = r • Finsupp.single k 1 := (Finsupp.smul_single_one k r).symm
    rw [h]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨k, rfl⟩)

variable {R} {N : Type*} [AddCommGroup N] [Module R N]

/-- The linear map with the values `v k` on the monomials `t^k`. -/
def lin (v : ℤ → N) : LaurentVoa R →ₗ[R] N := Finsupp.linearCombination R v

/-- The value of `lin v` on a monomial. -/
@[simp] theorem lin_mono (v : ℤ → N) (k : ℤ) : lin v (mono R k) = v k :=
  (Finsupp.linearCombination_single R 1 k).trans (one_smul R _)

/-- Linear maps are equal, if they agree on the monomials. -/
theorem hom_ext {f g : LaurentVoa R →ₗ[R] N} (h : ∀ k, f (mono R k) = g (mono R k)) : f = g :=
  LinearMap.ext_on_range (span_mono R) h

variable [Algebra ℚ R]

variable (R) in
/-- The coefficient in `(t^p)₍ₙ₎t^q`: the number `C(p, -n-1)` for `n < 0`, and zero for `n ≥ 0`. -/
def modeCoeff (p n : ℤ) : R := if n < 0 then genChoose (p : R) (-n - 1).toNat else 0

/-- The recursion `(p + n + 1) C(p, -n-1) = -n C(p, -n)` for the coefficients. -/
private theorem modeCoeff_rec (p n : ℤ) :
    ((p + n + 1 : ℤ) : R) * modeCoeff R p n = -(n : R) * modeCoeff R p (n - 1) := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) - 1 := ⟨(-n - 1).toNat, by omega⟩
    have h := genChoose_succ_mul (𝕜 := R) (p : R) i
    rw [modeCoeff, modeCoeff, ite_eq_left (by omega), ite_eq_left (by omega),
      show (-(-(i : ℤ) - 1) - 1).toNat = i by omega, show (-(-(i : ℤ) - 1 - 1) - 1).toNat = i + 1 by omega]
    push_cast at h ⊢
    linear_combination -h
  · simp [modeCoeff]
  · rw [modeCoeff, modeCoeff, ite_eq_right (by omega), ite_eq_right (by omega), mul_zero, mul_zero]

/-- The derivation `d/dt`. -/
def ddt : LaurentVoa R →ₗ[R] LaurentVoa R := lin fun k => (k : R) • mono R (k - 1)

/-- The field of the monomial `t^p`. Its modes are `(t^p)₍ₙ₎ t^q = C(p, -n-1) t^(p+q+n+1)` for `n < 0`, and zero for
`n ≥ 0`. -/
def field (p : ℤ) : VField R (LaurentVoa R) where
  mode n := modeCoeff R p n • lin (N := LaurentVoa R) fun q => mono R (p + q + n + 1)
  trunc _ := ⟨0, fun n hn => by rw [modeCoeff, ite_eq_right (by omega), zero_smul, LinearMap.zero_apply]⟩

/-- The modes of the field of a monomial. -/
private theorem field_mode (p n q : ℤ) :
    (field (R := R) p).mode n (mono R q) = modeCoeff R p n • mono R (p + q + n + 1) := by
  change modeCoeff R p n • lin (N := LaurentVoa R) (fun q => mono R (p + q + n + 1)) (mono R q) = _
  rw [lin_mono]

/-- The modes of the fields of the monomials commute. -/
private theorem field_comm (p p' m n : ℤ) (x : LaurentVoa R) :
    (field p).mode m ((field p').mode n x) = (field p').mode n ((field p).mode m x) := by
  have h : (field (R := R) p).mode m ∘ₗ (field p').mode n = (field p').mode n ∘ₗ (field p).mode m := by
    refine hom_ext fun q => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, field_mode, field_mode, map_smul, map_smul, field_mode, field_mode,
      smul_smul, smul_smul, mul_comm, show p + (p' + q + n + 1) + m + 1 = p' + (p + q + m + 1) + n + 1 by ring]
  exact LinearMap.congr_fun h x

/-- The mode `(t^p)₍₋₁₎` maps `1` to `t^p`. -/
private theorem field_neg_one (p : ℤ) : (field p).mode (-1) (mono R 0) = mono R p := by
  rw [field_mode, modeCoeff, ite_eq_left (by omega), show (-(-1 : ℤ) - 1).toNat = 0 by omega, genChoose_zero_right,
    one_smul, show p + 0 + -1 + 1 = p by ring]

/-- The Laurent polynomials with the fields of the monomials satisfy the hypotheses of the reconstruction theorem. -/
def strongGenerators : StrongGeneratorsData R (LaurentVoa R) ℤ where
  space := SuperSpaceData.even (mono R 0) ddt (by rw [ddt, lin_mono, Int.cast_zero, zero_smul])
  pG _ := Parity.even
  gen := field
  gen_homog i n q v := by cases q <;> simp [SuperSpaceData.even]
  gen_vac_nonneg i n hn := by
    change (field i).mode n (mono R 0) = 0
    rw [field_mode, modeCoeff, ite_eq_right (by omega), zero_smul]
  gen_T p n v := by
    have h : ddt ∘ₗ (field (R := R) p).mode n - (field p).mode n ∘ₗ ddt = -(n : R) • (field p).mode (n - 1) := by
      refine hom_ext fun q => ?_
      rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply, field_mode,
        field_mode, ddt, lin_mono, map_smul, map_smul, lin_mono, field_mode, smul_smul, smul_smul, smul_smul,
        ← modeCoeff_rec, show p + q + n + 1 - 1 = p + q + n by ring, show p + (q - 1) + n + 1 = p + q + n by ring,
        show p + q + (n - 1) + 1 = p + q + n by ring, ← sub_smul]
      push_cast
      congr 1
      ring
    exact LinearMap.congr_fun h v
  gen_local p p' := ⟨0, fun m n v => by
    rw [Finset.sum_range_one, Parity.koszulSign_even_left, one_smul, field_comm, sub_self, smul_zero]⟩
  gen_span := by
    refine top_unique ((span_mono R).ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨k, rfl⟩
    exact ⟨[(k, -1)], fun y hy => by rw [List.mem_singleton.mp hy]; exact neg_one_lt_zero, (field_neg_one k).symm⟩

/-- **The Laurent polynomials are a commutative vertex algebra** with the translation operator `d/dt` and the vacuum
`1`. -/
instance instVertexSuperAlgebra : VertexSuperAlgebra R (LaurentVoa R) := strongGenerators.reconstruct

/-- The vacuum is the monomial `1 = t^0`. -/
theorem vac_eq : vac (𝕜 := R) (V := LaurentVoa R) = mono R 0 := rfl

/-- All Laurent polynomials are even. -/
theorem proj_even (x : LaurentVoa R) : proj (𝕜 := R) Parity.even x = x := rfl

/-- The odd part of a Laurent polynomial is zero. -/
theorem proj_odd (x : LaurentVoa R) : proj (𝕜 := R) Parity.odd x = 0 := rfl

/-- **The products of the monomials**: `(t^p)₍ₙ₎t^q = C(p, -n-1) t^(p+q+n+1)` for `n < 0`, and zero for `n ≥ 0`. -/
theorem prod_mono (n p q : ℤ) :
    prod (𝕜 := R) n (mono R p) (mono R q) = modeCoeff R p n • mono R (p + q + n + 1) := by
  have e := strongGenerators.reconstruct_prod_gen (𝕜 := R) p n (mono R q)
  change prod (𝕜 := R) n ((field p).mode (-1) (mono R 0)) (mono R q) = (field p).mode n (mono R q) at e
  rwa [field_neg_one, field_mode] at e

end LaurentVoa

/-! ### The loop algebra -/

section Loop

open LaurentVoa

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]

/-- **The products in the loop algebra** `V ⊗ R[t, t⁻¹]`:
`(a t^p)₍ₙ₎(b t^q) = ∑ᵢ C(p,i) (a₍ₙ₊ᵢ₎b) t^(p+q-i)`, a sum over `i ≥ 0` with finitely many nonzero terms. -/
theorem prod_tmul_mono (n p q : ℤ) (a b : V) :
    prod (𝕜 := R) n (a ⊗ₜ[R] mono R p) (b ⊗ₜ[R] mono R q) =
      finiteSum fun i => genChoose (p : R) i • prod (𝕜 := R) (n + i) a b ⊗ₜ[R] mono R (p + q - i) := by
  obtain ⟨N, hN⟩ := VertexSuperAlgebra.truncation_nat (𝕜 := R) a b n
  have e : ∀ r : ℤ, tensorProdTerm (𝕜 := R) n r a (mono R p) b (mono R q) =
      modeCoeff R p (n - 1 - r) • prod (𝕜 := R) r a b ⊗ₜ[R] mono R (p + q + (n - 1 - r) + 1) := fun r => by
    rw [tensorProdTerm, proj_even, proj_odd, sub_zero, ← TensorProduct.add_tmul, ← map_add, proj_add, prod_mono,
      TensorProduct.tmul_smul]
  change tensorProdPure (𝕜 := R) n a (mono R p) b (mono R q) = _
  rw [tensorProdPure_eq_sum_Icc n a (mono R p) b (mono R q) (A := n) (B := n + N) (fun r hr => ?_) (fun r hr => ?_),
    finiteSum_eq_sum_range (N := N + 1) (fun i hi => ?_)]
  · refine Finset.sum_nbij' (fun r => (r - n).toNat) (fun i => n + (i : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_Icc] at hr
      exact Finset.mem_range.mpr (by omega)
    · intro i hi
      have := Finset.mem_range.mp hi
      exact Finset.mem_Icc.mpr (by omega)
    · intro r hr
      rw [Finset.mem_Icc] at hr
      omega
    · intro i _
      omega
    · intro r hr
      rw [Finset.mem_Icc] at hr
      obtain ⟨i, rfl⟩ : ∃ i : ℕ, r = n + i := ⟨(r - n).toNat, by omega⟩
      rw [e, modeCoeff, ite_eq_left (by omega), show (-(n - 1 - (n + (i : ℤ))) - 1).toNat = i by omega,
        show (n + (i : ℤ) - n).toNat = i by omega, show p + q + (n - 1 - (n + (i : ℤ))) + 1 = p + q - i by ring]
  · rw [hN i (by omega), TensorProduct.zero_tmul, smul_zero]
  · rw [e, modeCoeff, ite_eq_right (by omega), zero_smul]
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, r = n + i := ⟨(r - n).toNat, by omega⟩
    rw [e, hN i (by omega), TensorProduct.zero_tmul, smul_zero]

end Loop

end VertexAlgebraTools
