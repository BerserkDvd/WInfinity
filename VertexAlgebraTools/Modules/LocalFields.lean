module

public import VertexAlgebraTools.Basic.Fields
public import VertexAlgebraTools.Modules.Definition

import VertexAlgebraTools.Modules.BorcherdsCriteria
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Local fields and modules of a vertex algebra

Let `V` be an even vertex algebra over a commutative `ℚ`-algebra, and let `M` be a space. A field on `M` is a series
`A(z) = ∑ₙ Aₙ z^{-n-1}` of linear operators such that for every `v ∈ M` we have `Aₙv = 0` if `n` is large. Two fields
have a product `A(z)₍ₖ₎B(z)` for every integer `k` (`fieldProd`), and they are mutually local if
`(z - w)ᴺ [A(z), B(w)] = 0` for some `N` (`AreLocal`).

* **The fields of a module.** If `M` is a module of `V`, then every `a ∈ V` has a field `a(z) = ∑ₙ a₍ₙ₎ z^{-n-1}` on `M`
  (`moduleField`). The field of the vacuum is the identity (`moduleField_vac`), the field of `a₍ₖ₎b` is the product
  `a(z)₍ₖ₎b(z)` of the two fields for every integer `k` (`moduleField_prod`), the field of `Ta` is `∂a(z)`
  (`moduleField_T`), and any two of these fields are mutually local (`areLocal_moduleField`).
* **Modules from fields** (`moduleOfFields`). The first two properties are sufficient: let `Y` be a linear map from `V`
  to the fields on `M` with `Y(|0⟩) = 1` and `Y(a₍ₖ₎b) = Y(a)₍ₖ₎Y(b)` for all integers `k`. Then `M` is a module of `V`
  with the operators `a₍ₙ₎ = Y(a)ₙ`. It is not necessary to check that the fields `Y(a)` are mutually local.
* `AreLocal.borcherds`: for two mutually local fields and their products the Borcherds identity holds. No vertex algebra
  is needed for this statement.

*Proof.* The product of two fields is defined by the iterate formula, which is one case of the Borcherds identity. For
two mutually local fields the other cases follow by `ModeFamily.borcherds_of_iterate_of_local`, in
`VertexAlgebraTools.Modules.BorcherdsCriteria`. For the fields `Y(a)` and `Y(b)` they follow from the skew symmetry
`a₍ₖ₎b = -(-1)ᵏ ∑ⱼ (-1)ʲ Tʲ(b₍ₖ₊ⱼ₎a)/j!` in `V`, by `ModeFamily.borcherds_of_iterate_of_skew` there.

## Sources

H. Li, *Local systems of vertex operators, vertex superalgebras and modules*, arXiv:hep-th/9406185v1. The iterate
formula implies the Borcherds identity for modules (Remark 2.3.4). A space of mutually local fields on `M` that contains
the identity and is closed under the products is a vertex algebra with the module `M` (Corollary 3.2.11), and to give a
module of `V` is the same as to give a homomorphism from `V` to such a space of fields (Proposition 3.2.13).
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra
open Finset (range)

/-! ### Fields, products and locality -/

section Local

variable {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]

/-- **Mutually local fields** `A(z) = ∑ₙ Aₙ z^{-n-1}` and `B(w)` on a space: `(z - w)ᴺ [A(z), B(w)] = 0` for some
`N`. -/
def AreLocal (A B : VField R M) : Prop := VField.MutuallyLocal Parity.even Parity.even A B

omit [Algebra ℚ R] in
/-- Locality does not depend on the order of the two fields. -/
theorem AreLocal.symm {A B : VField R M} (h : AreLocal A B) : AreLocal B A := VField.mutuallyLocal_symm h

/-- The commutator `[D, A(z)]` of an operator and a field, a field with the coefficients `[D, Aₙ]`. -/
def commField (D : Module.End R M) (A : VField R M) : VField R M where
  mode n := D ∘ₗ A.mode n - A.mode n ∘ₗ D
  trunc v := by
    obtain ⟨N, hN⟩ := A.trunc v
    obtain ⟨N', hN'⟩ := A.trunc (D v)
    exact ⟨max N N', fun n hn => by
      rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, hN n (by omega), hN' n (by omega), map_zero,
        sub_zero]⟩

omit [Algebra ℚ R] in
/-- The coefficients of the commutator of an operator and a field. -/
@[simp] theorem commField_mode (D : Module.End R M) (A : VField R M) (n : ℤ) (v : M) :
    (commField D A).mode n v = D (A.mode n v) - A.mode n (D v) := rfl

/-- The product `A₍ₖ₎B` of two fields, for an integer `k`. -/
def fieldProd (k : ℤ) (A B : VField R M) : VField R M := VField.prodField Parity.even Parity.even k A B

/-- The coefficients of the product `A₍ₖ₎B`:
`(A₍ₖ₎B)ₙ = ∑_{j ≥ 0} (-1)ʲ C(k,j) (A₍ₖ₋ⱼ₎B₍ₙ₊ⱼ₎ - (-1)ᵏ B₍ₙ₊ₖ₋ⱼ₎A₍ⱼ₎)`. -/
theorem fieldProd_mode (k n : ℤ) (A B : VField R M) (v : M) : (fieldProd k A B).mode n v =
    finiteSum fun j => ((-1 : R) ^ j * genChoose (k : R) j) •
      (A.mode (k - j) (B.mode (n + j) v) - intSign R k • B.mode (n + k - j) (A.mode j v)) := by
  change finiteSum _ = _
  simp only [Parity.koszulSign_even_left, mul_one]

/-- In the product of two fields only finitely many terms are not zero on a given vector. -/
theorem fieldProd_support (k n : ℤ) (A B : VField R M) (v : M) : ∃ N : ℕ, ∀ j : ℕ, N ≤ j →
    ((-1 : R) ^ j * genChoose (k : R) j) •
      (A.mode (k - j) (B.mode (n + j) v) - intSign R k • B.mode (n + k - j) (A.mode j v)) = 0 := by
  obtain ⟨N, hN⟩ := A.trunc v
  obtain ⟨N', hN'⟩ := B.trunc v
  exact ⟨N + N' + n.natAbs, fun j hj => by
    rw [hN j (by omega), hN' _ (by omega), map_zero, map_zero, smul_zero, sub_zero, smul_zero]⟩

/-- **The products with the identity field** are the derivatives: `A₍₋₁₋ⱼ₎1 = ∂ʲA/j!`, with the coefficients
`(-1)ʲ C(n, j) A₍ₙ₋ⱼ₎`. -/
theorem fieldProd_idField (A : VField R M) (j : ℕ) (n : ℤ) (v : M) :
    (fieldProd (-1 - j) A VField.idField).mode n v = ((-1 : R) ^ j * genChoose (n : R) j) • A.mode (n - j) v := by
  -- a value of the binomial coefficient
  have h (i : ℕ) : (-1 : R) ^ i * genChoose ((-1 - (j : ℤ) : ℤ) : R) i = ((i + j).choose i : R) := by
    rw [genChoose_neg, ← genChoose_natCast]
    congr 1
    push_cast
    ring
  rw [fieldProd_mode]
  rcases lt_or_ge n 0 with hn | hn
  · -- only the coefficient `1₍ₙ₊ᵢ₎` with `i = -1 - n` contributes
    obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = -1 - (r : ℤ) := ⟨(-1 - n).toNat, by omega⟩
    rw [finiteSum_eq_single r fun i hi => by
      rw [VField.idField_ne _ (by omega), VField.idField_ne _ (by omega), map_zero, smul_zero, sub_zero, smul_zero], h,
      show (-1 : ℤ) - r + r = -1 by ring, VField.idField_neg_one, VField.idField_ne _ (by omega), smul_zero, sub_zero,
      genChoose_neg, show (-1 : ℤ) - j - r = -1 - r - j by ring, Nat.choose_symm_add]
    congr 1
    rw [← genChoose_natCast]
    congr 1
    push_cast
    ring
  · -- only the coefficient `1₍ₙ₋₁₋ⱼ₋ᵢ₎` with `i = n - j` contributes
    obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rcases lt_or_ge r j with hr | hr
    · rw [finiteSum_eq_zero fun i => by
        rw [VField.idField_ne _ (by omega), VField.idField_ne _ (by omega), map_zero, smul_zero, sub_zero, smul_zero],
        Int.cast_natCast, genChoose_natCast, Nat.choose_eq_zero_of_lt hr, Nat.cast_zero, mul_zero, zero_smul]
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
      rw [finiteSum_eq_single s fun i hi => by
        rw [VField.idField_ne _ (by omega), VField.idField_ne _ (by omega), map_zero, smul_zero, sub_zero, smul_zero],
        h, VField.idField_ne _ (by omega), map_zero, zero_sub,
        show ((j + s : ℕ) : ℤ) + (-1 - (j : ℤ)) - s = -1 by push_cast; ring, VField.idField_neg_one,
        show ((j + s : ℕ) : ℤ) - j = s by push_cast; ring, Int.cast_natCast, genChoose_natCast, intSign_sub,
        intSign_neg_one, intSign_natCast, add_comm s j, Nat.choose_symm_add]
      module

end Local

/-! ### The Borcherds identity -/

section Borcherds

open ModeFamily

variable {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]

/-- Multiplication by a power of `z + ew` with a natural exponent is a finite sum. -/
private theorem binSum_natCast (e : R) (N : ℕ) (f : ℤ → ℤ → M) (q p : ℤ) :
    binSum e N f q p = ∑ j ∈ range (N + 1), (e ^ j * (N.choose j : R)) • f (q + j) (N + p - j) := by
  rw [binSum, ← MathlibComparison.finiteSum_eq_finsum, finiteSum_eq_sum_range (N := N + 1) fun j hj => by
    rw [Int.cast_natCast, genChoose_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, zero_smul]]
  exact Finset.sum_congr rfl fun j _ => by rw [Int.cast_natCast, genChoose_natCast]

/-- The locality of two families of vectors `F(q, p)` and `G(p, q)` in two forms: as an equation between the products of
the two series with `(z - w)ᴺ`, and as one finite sum. -/
private theorem binSum_eq_iff_sum (N : ℕ) (F G : ℤ → ℤ → M) (m n : ℤ) :
    binSum (-1 : R) N F n m = intSign R N • binSum (-1 : R) N G m n ↔
      ∑ j ∈ range (N + 1), ((-1 : R) ^ j * (N.choose j : R)) • (F (n + j) (m + N - j) - G (m + N - j) (n + j)) = 0 := by
  rw [← sub_eq_zero, binSum_natCast, binSum_natCast]
  refine Eq.congr_left ?_
  simp only [smul_sub, Finset.sum_sub_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by rw [add_comm (N : ℤ) m]
  · rw [Finset.smul_sum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 : (-1 : R) ^ N * (-1) ^ (N - j) = (-1) ^ j := by
      rw [← pow_add, show N + (N - j) = 2 * (N - j) + j by omega, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [show N + 1 - 1 - j = N - j by omega, Nat.choose_symm hj', intSign_natCast, smul_smul, ← mul_assoc, h1,
      show m + ((N - j : ℕ) : ℤ) = m + N - j by omega, show (N : ℤ) + n - ((N - j : ℕ) : ℤ) = n + j by omega]

omit [Algebra ℚ R] in
/-- The definition of locality as a finite sum. -/
theorem areLocal_iff {A B : VField R M} : AreLocal A B ↔ ∃ N : ℕ, ∀ (m n : ℤ) (v : M),
    ∑ j ∈ range (N + 1), ((-1 : R) ^ j * (N.choose j : R)) •
      (A.mode (m + N - j) (B.mode (n + j) v) - B.mode (n + j) (A.mode (m + N - j) v)) = 0 := by
  rw [AreLocal, VField.MutuallyLocal]
  simp only [VField.MutuallyLocalOrder, Parity.koszulSign_even_left, one_smul]

omit [Algebra ℚ R] in
/-- The vectors `AₚB_qv`, for two fields and a vector, vanish for large `q`, and for every `q` for large `p`. -/
private theorem truncated_modes (A B : VField R M) (v : M) : Truncated fun q p => A.mode p (B.mode q v) := by
  obtain ⟨N, hN⟩ := B.trunc v
  refine .of_forall ⟨N, fun q p hq => ?_⟩ fun q => ?_
  · rw [hN q hq, map_zero]
  · obtain ⟨N, hN⟩ := A.trunc (B.mode q v)
    exact ⟨N, hN⟩

/-- The definition of the product of two fields, in terms of the vectors `AₚB_qv` and `B_qAₚv`. -/
private theorem fieldProd_eq_binSum (A B : VField R M) (v : M) (k n : ℤ) : (fieldProd k A B).mode n v =
    binSum (-1 : R) k (fun q p => A.mode p (B.mode q v)) n 0 -
      intSign R k • binSum (-1 : R) k (fun p q => B.mode q (A.mode p v)) 0 n := by
  have h1 := ((truncated_modes A B v).finite n fun j => k + 0 - j).fun_smul_right
    fun j => (-1 : R) ^ j * genChoose (k : R) j
  have h2 := ((truncated_modes B A v).finite 0 fun j => k + n - j).fun_smul_right
    fun j => (-1 : R) ^ j * genChoose (k : R) j
  rw [fieldProd_mode, MathlibComparison.finiteSum_eq_finsum, binSum, binSum, smul_finsum' _ h2,
    ← finsum_sub_distrib h1 (h2.fun_smul_right _)]
  refine finsum_congr fun j => ?_
  rw [smul_sub, smul_comm (intSign R k), add_zero, zero_add, add_comm n k]

/-- **The Borcherds identity for two mutually local fields and their products.** -/
theorem AreLocal.borcherds {A B : VField R M} (h : AreLocal A B) (v : M) (m n k : ℤ) :
    finiteSum (fun j => genChoose (m : R) j • (fieldProd (k + j) A B).mode (m + n - j) v) =
      finiteSum (fun j => ((-1 : R) ^ j * genChoose (k : R) j) •
        (A.mode (m + k - j) (B.mode (n + j) v) - intSign R k • B.mode (n + k - j) (A.mode (m + j) v))) := by
  obtain ⟨N, hN⟩ := h
  have hF := truncated_modes A B v
  have hG := truncated_modes B A v
  have h₂ : ∀ k ≥ (N : ℤ), ∀ m n, binSum (-1 : R) k (fun q p => A.mode p (B.mode q v)) n m =
      intSign R k • binSum (-1 : R) k (fun p q => B.mode q (A.mode p v)) m n := fun k hk m n => by
    obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k by omega)
    refine (binSum_eq_iff_sum l (fun q p => A.mode p (B.mode q v)) (fun p q => B.mode q (A.mode p v)) m n).mpr ?_
    have h1 := VField.mutuallyLocalOrder_mono (show N ≤ l by exact_mod_cast hk) hN m n v
    simpa only [Parity.koszulSign_even_left, one_smul] using h1
  have hH : Truncated fun k q => (fieldProd k A B).mode q v := by
    refine .of_forall ⟨N, fun k q hk => ?_⟩ fun k => ?_
    · rw [fieldProd_eq_binSum, h₂ k hk, sub_self]
    · obtain ⟨N, hN⟩ := (fieldProd k A B).trunc v
      exact ⟨N, hN⟩
  exact (borcherds_iff _ hF hG).mp (borcherds_of_iterate_of_local hF hG hH (fieldProd_eq_binSum A B v) h₂) m n k

end Borcherds

/-! ### Modules and fields -/

section Modules

variable {R V M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]
  [AddCommGroup M] [Module R M]

/-- The coefficient `Aₙ` of a field `A(z) = ∑ₙ Aₙ z^{-n-1}`, as a linear map in `A`. -/
def fieldMode (n : ℤ) : VField R M →ₗ[R] Module.End R M where
  toFun A := A.mode n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section Constructor

variable (Y : V →ₗ[R] VField R M) (hvac : Y (vac (𝕜 := R)) = VField.idField)
  (hprod : ∀ (k : ℤ) (a b : V), Y (prod (𝕜 := R) k a b) = fieldProd k (Y a) (Y b))

/-- The coefficients of the fields of the products `a₍ₖ₎b` vanish on a given vector for large `k`, and for every `k` for
large numbers of the coefficient. -/
private theorem truncated_prod (a b : V) (v : M) :
    ModeFamily.Truncated fun k q => (Y (prod (𝕜 := R) k a b)).mode q v := by
  obtain ⟨N, hN⟩ := VertexSuperAlgebra.truncation (𝕜 := R) a b
  refine .of_forall ⟨N, fun k q hk => by rw [hN k hk, map_zero]; rfl⟩ fun k => ?_
  obtain ⟨N, hN⟩ := (Y (prod (𝕜 := R) k a b)).trunc v
  exact ⟨N, hN⟩

include hvac hprod

/-- **Skew symmetry** `a₍ₖ₎b = -(-1)ᵏ ∑ⱼ (-1)ʲ Tʲ(b₍ₖ₊ⱼ₎a)/j!` for the coefficients of the fields. -/
private theorem mode_skew (a b : V) (v : M) (k n : ℤ) : (Y (prod (𝕜 := R) k a b)).mode n v =
    -(intSign R k • ModeFamily.binSum (1 : R) n (fun k q => (Y (prod (𝕜 := R) k b a)).mode q v) k 0) := by
  obtain ⟨N, hN⟩ := VertexSuperAlgebra.truncation (𝕜 := R) b a
  let L : V →ₗ[R] M := LinearMap.applyₗ v ∘ₗ fieldMode n ∘ₗ Y
  -- the coefficients of the field of `Tʲx/j! = x₍₋₁₋ⱼ₎|0⟩`
  have h1 (x : V) (j : ℕ) : L (invFact R j • (T (𝕜 := R))^[j] x) =
      ((-1 : R) ^ j * genChoose (n : R) j) • (Y x).mode (n - j) v := by
    rw [← prod_neg_succ_vac]
    refine (congrArg (fun A : VField R M => A.mode n v) (hprod _ x _)).trans ?_
    rw [hvac, fieldProd_idField]
  have h2 (j : ℕ) (hj : (N - k).toNat ≤ j) : prod (𝕜 := R) (k + j) b a = 0 := hN _ (by omega)
  change L (prod (𝕜 := R) k a b) = _
  rw [skew_formula, map_finiteSum L ⟨(N - k).toNat, fun j hj => by rw [h2 j hj, iterate_map_zero, smul_zero]⟩,
    finiteSum_eq_sum_range (N := (N - k).toNat) fun j hj => by rw [h2 j hj, iterate_map_zero, smul_zero, map_zero],
    ModeFamily.binSum_eq _ _ (B := N) (fun k q hk => by rw [hN k hk, map_zero]; rfl) (L := (N - k).toNat) (by omega),
    Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (-1 : R) ^ j * (-1) ^ j = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [mul_smul, map_smul, h1, add_zero, one_pow, intSign_add, intSign_add, intSign_one, intSign_natCast]
  linear_combination (norm := module) (-(intSign R k * genChoose (n : R) j)) •
    e • (Y (prod (𝕜 := R) (k + j) b a)).mode (n - j) v

/-- **The iterate formula implies the Borcherds identity.** Let `Y` be a linear map that assigns to every vector `a` of
a vertex algebra a field `Y(a, z)` on a space `M`. If `Y(|0⟩, z) = 1`, and if `Y(a₍ₖ₎b, z)` is the product
`Y(a, z)₍ₖ₎Y(b, z)` of the fields for all `a`, `b` and all integers `k`, then the coefficients of the fields satisfy the
Borcherds identity. -/
theorem borcherds_of_iterate (a b : V) (v : M) (m n k : ℤ) :
    finiteSum (fun j => genChoose (m : R) j • (Y (prod (𝕜 := R) (k + j) a b)).mode (m + n - j) v) =
      finiteSum (fun j => ((-1 : R) ^ j * genChoose (k : R) j) • ((Y a).mode (m + k - j) ((Y b).mode (n + j) v) -
        intSign R k • (Y b).mode (n + k - j) ((Y a).mode (m + j) v))) := by
  have h (a b : V) (k n : ℤ) := (congrArg (fun A : VField R M => A.mode n v) (hprod k a b)).trans
    (fieldProd_eq_binSum (Y a) (Y b) v k n)
  exact (ModeFamily.borcherds_iff _ (truncated_modes _ _ v) (truncated_modes _ _ v)).mp
    (ModeFamily.borcherds_of_iterate_of_skew (truncated_modes _ _ v) (truncated_modes _ _ v) (truncated_prod Y a b v)
      (truncated_prod Y b a v) (h a b) (h b a) (mode_skew Y hvac hprod a b v)) m n k

/-- **Modules from fields.** Let `Y` be a linear map that assigns to every vector `a` of a vertex algebra a field
`Y(a, z)` on a space `M`. If `Y(|0⟩, z) = 1`, and if `Y(a₍ₖ₎b, z)` is the product `Y(a, z)₍ₖ₎Y(b, z)` of the fields for
all `a`, `b` and all integers `k`, then `M` is a module with the operators `a₍ₙ₎ = Y(a)ₙ`. -/
@[reducible] def moduleOfFields : VertexModule R V M :=
  VertexModule.mk (fun n => fieldMode n ∘ₗ Y) (fun a v => (Y a).trunc v)
    (fun v => (congrArg (fun A : VField R M => A.mode (-1) v) hvac).trans (VField.idField_neg_one v))
    (fun n v hn => (congrArg (fun A : VField R M => A.mode n v) hvac).trans (VField.idField_ne n hn v))
    (borcherds_of_iterate Y hvac hprod)

end Constructor

variable [VertexModule R V M]

variable (M) in
/-- **The field of a vector** `a` of a vertex algebra on a module: `a(z) = ∑ₙ a₍ₙ₎ z^{-n-1}`. -/
def moduleField (a : V) : VField R M where
  mode n := VertexModule.act (R := R) n a
  trunc := VertexModule.truncation (R := R) a

/-- The coefficients of the field of `a` are the modes of `a`. -/
@[simp] theorem moduleField_mode (a : V) (n : ℤ) :
    (moduleField (R := R) M a).mode n = VertexModule.act (R := R) n a := rfl

/-- The field of the vacuum is the identity. -/
theorem moduleField_vac : moduleField (R := R) M (vac (𝕜 := R) (V := V)) = VField.idField := by
  ext n v
  by_cases hn : n = -1
  · rw [hn, moduleField_mode, VertexModule.vac_neg_one, VField.idField_neg_one]
  · rw [moduleField_mode, VertexModule.vac_ne n v hn, VField.idField_ne n hn]

/-- The field of `a₍ₖ₎b` is the product of the fields of `a` and `b`. -/
theorem moduleField_prod (k : ℤ) (a b : V) : moduleField (R := R) M (prod (𝕜 := R) k a b) =
    fieldProd k (moduleField M a) (moduleField M b) := by
  ext n v
  rw [fieldProd_mode]
  exact VertexModule.iterate_formula a b v k n

/-- The field of `Ta` is the derivative of the field of `a`. -/
theorem moduleField_T (a : V) : moduleField (R := R) M (T (𝕜 := R) a) = VField.derivField (moduleField M a) := by
  ext n v
  rw [moduleField_mode, VertexModule.act_T, VField.derivField_mode]
  rfl

/-- The fields of two vectors on a module are mutually local. -/
theorem areLocal_moduleField (a b : V) : AreLocal (moduleField (R := R) M a) (moduleField (R := R) M b) := by
  obtain ⟨N, hN⟩ := VertexSuperAlgebra.truncation (𝕜 := R) a b
  refine areLocal_iff.mpr ⟨N, fun m n v => ?_⟩
  let A : VField R M := moduleField M a
  let B : VField R M := moduleField M b
  have h1 := ((ModeFamily.borcherds_iff (fun k q => VertexModule.act (R := R) q (prod (𝕜 := R) k a b) v)
    (truncated_modes A B v) (truncated_modes B A v)).mpr (VertexModule.borcherds (R := R) a b v)).regular (K := N)
      (fun k q hk => by rw [hN k hk, map_zero, LinearMap.zero_apply]) n m
  refine (binSum_eq_iff_sum N (fun q p => A.mode p (B.mode q v)) (fun p q => B.mode q (A.mode p v)) m n).mp ?_
  rw [h1, smul_smul, intSign_mul_self, one_smul]

end Modules

end VertexAlgebraTools
