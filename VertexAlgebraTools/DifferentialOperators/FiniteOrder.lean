module

public import VertexAlgebraTools.DifferentialOperators.ModuleAction
public import VertexAlgebraTools.DifferentialOperators.ModuleTranspose

import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Differential operators of finite order on Laurent series: bounds, finite sums and matrices

Let `C = ∑_{i,s} c_{i,s} zⁱ (a∂)^{n-s}` be a differential operator of finite order `n`, and `z^{s₀} Ψ(z)` a function.
The coefficients of `C` and `Ψ` are elements of two modules, and there is a bilinear map to a third module.

* `boundedSeries` and `boundedSymbols` are the functions and the operators whose coefficients vanish below a given
  index. The products with `zʳ` and the derivatives satisfy similar bounds. A field and an operator that are given by
  their coefficients have such bounds, which are the same for finitely many vectors (`laurentField`, `laurentSymbol`,
  `exists_laurentField_mem`, `exists_laurentSymbol_mem`).
* Each coefficient of the function `CΨ` (`symbolApply`), and of the function that the transposed operator gives
  (`transposeApply`), depends only on finitely many coefficients of `C` and `Ψ`. For all `C` and `Ψ` whose coefficients
  vanish below given indices, it is one fixed finite linear combination of products of a coefficient of `C` and a
  coefficient of `Ψ` (`exists_coeff_symbolApply`, `exists_coeff_transposeApply`). If the coefficients of `C` and `Ψ` are
  given by linear maps on two spaces `P` and `Q` of test functions, then this combination is one element `θ` of `P ⊗ Q`:
  for a row of operators and a column of functions, and for a row of functions and a column of operators that act on
  them from the right (`exists_kernel_symbolApply`, `exists_kernel_transposeApply`).
* The Leibniz rules `∂(CΨ) = (∂C)Ψ + C(∂Ψ)` (`derivX_symbolApply`, `derivX_transposeApply`).
* For matrices `C` of operators, columns or rows `Ψ` of functions and a constant matrix `X`, the products with `zʳ` and
  `X` can be moved through the composition, for example `(C X zʳ)Ψ = C(X zʳΨ)` (`symbolApply_matrix_left`,
  `symbolApply_matrix_middle`, `transposeApply_matrix_middle`, `transposeApply_matrix_right`). The operator
  `a (X ∂C - C X ∂)` (`derivCommutator`) satisfies `a (X ∂C - C X ∂)Ψ + C(a X ∂Ψ) = a X ∂(CΨ)`
  (`symbolApply_derivCommutator`, `transposeApply_derivCommutator`).

The base ring is an arbitrary commutative ring, except where an operator is multiplied by `zʳ` from the right: there it
is a commutative `ℚ`-algebra. There are no signs: all coefficients are even.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open Filter FormalCalculus
open TensorProduct (map₂)
open scoped TensorProduct
open Finset (range)

/-! ### Fields and operators as Laurent series -/

section Series

variable {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

variable (R M) in
/-- The Laurent series whose coefficients vanish below the index `K`. -/
def boundedSeries (K : ℤ) : Submodule R (HahnSeries ℤ M) where
  carrier := {Ψ | ∀ i < K, Ψ.coeff i = 0}
  zero_mem' _ _ := rfl
  add_mem' h h' i hi := by rw [HahnSeries.coeff_add, h i hi, h' i hi, add_zero]
  smul_mem' r _ h i hi := by rw [HahnSeries.coeff_smul, h i hi, smul_zero]

variable (R M) in
/-- The symbols `∑ c_{i,s} zⁱ (a∂)^{n-s}` whose coefficients `c_{i,s}`, `s ≤ n`, vanish for `s < 0` and for `i < K`. -/
def boundedSymbols (n : ℕ) (K : ℤ) : Submodule R (HahnSeries ℤ (HahnSeries ℤ M)) where
  carrier := {C | ∀ s i : ℤ, s ≤ n → s < 0 ∨ i < K → (C.coeff s).coeff i = 0}
  zero_mem' _ _ _ _ := rfl
  add_mem' h h' s i hs hi := by
    rw [HahnSeries.coeff_add, HahnSeries.coeff_add, h s i hs hi, h' s i hs hi, add_zero]
  smul_mem' r _ h s i hs hi := by rw [HahnSeries.coeff_smul, HahnSeries.coeff_smul, h s i hs hi, smul_zero]

variable {n : ℕ} {K K' : ℤ} {Ψ : HahnSeries ℤ M} {C : HahnSeries ℤ (HahnSeries ℤ M)}

/-- A larger bound is a stronger condition. -/
theorem boundedSeries_antitone (hK : K' ≤ K) : boundedSeries R M K ≤ boundedSeries R M K' :=
  fun _ h i hi => h i (hi.trans_le hK)

/-- A larger bound is a stronger condition. -/
theorem boundedSymbols_antitone (hK : K' ≤ K) : boundedSymbols R M n K ≤ boundedSymbols R M n K' :=
  fun _ h s i hs hi => h s i hs (hi.imp_right fun hi => hi.trans_le hK)

/-- The coefficients of a bounded symbol with a negative index vanish. -/
theorem coeff_eq_zero_of_mem_boundedSymbols (h : C ∈ boundedSymbols R M n K) {s : ℤ} (hs : s < 0) : C.coeff s = 0 :=
  HahnSeries.ext (funext fun i => h s i (by omega) (Or.inl hs))

/-- Multiplication of a series by `zʳ`. -/
theorem mulX_mem_boundedSeries (h : Ψ ∈ boundedSeries R M K) {r : ℤ} (hK : K' ≤ K + r) :
    mulX (R := R) r Ψ ∈ boundedSeries R M K' := fun i hi => h (i - r) (by omega)

/-- The derivative of a series. -/
theorem derivX_mem_boundedSeries (h : Ψ ∈ boundedSeries R M K) (t : R) (hK : K' < K) :
    derivX t Ψ ∈ boundedSeries R M K' := fun i hi => by rw [coeff_derivX, h (i + 1) (by omega), smul_zero]

/-- Multiplication of a symbol by `zʳ` from the left. -/
theorem mulX_left_mem_boundedSymbols (h : C ∈ boundedSymbols R M n K) {r : ℤ} (hK : K' ≤ K + r) :
    mapCoeff (mulX (R := R) r) C ∈ boundedSymbols R M n K' :=
  fun s i hs hi => h s (i - r) hs (hi.imp_right fun hi => by omega)

/-- The derivatives of the coefficients of a symbol. -/
theorem derivX_mem_boundedSymbols (h : C ∈ boundedSymbols R M n K) (t : R) (hK : K' < K) :
    mapCoeff (derivX t) C ∈ boundedSymbols R M n K' := fun s i hs hi => by
  rw [coeff_mapCoeff, coeff_derivX, h s (i + 1) hs (hi.imp_right fun hi => by omega), smul_zero]

/-- **The coefficients of the product of an operator with `zʳ` from the right.** -/
theorem coeff_symbolHom_mulX [Algebra ℚ R] (a lam : R) (r : ℤ) (hC : ∀ s < 0, C.coeff s = 0) (s : ℕ) (i : ℤ) :
    ((symbolHom a lam (derivX 0) (mulX r) C).coeff s).coeff i = ∑ k ∈ range (s + 1),
      (a ^ k * genChoose (lam - s + k) k * descPoch (r : R) k) • (C.coeff ((s - k : ℕ) : ℤ)).coeff (i - r + k) := by
  rw [symbolHom_apply, coeff_triangularOp _ (K := 0) hC (k := s + 1) (by push_cast; omega), HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [symbolCoeff, adIter_derivX_mulX, LinearMap.smul_apply, LinearMap.smul_apply, HahnSeries.coeff_smul,
    HahnSeries.coeff_smul, coeff_mulX, ← Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), smul_smul,
    Int.cast_natCast, show i - (r - (k : ℤ)) = i - r + k by ring]

/-- Multiplication of a symbol by `zʳ` from the right. -/
theorem mulX_right_mem_boundedSymbols [Algebra ℚ R] (h : C ∈ boundedSymbols R M n K) (a lam : R) {r : ℤ}
    (hK : K' + n ≤ K + r) : symbolHom a lam (derivX 0) (mulX r) C ∈ boundedSymbols R M n K' := fun s i hs hi => by
  have h0 : ∀ s < 0, C.coeff s = 0 := fun s hs => coeff_eq_zero_of_mem_boundedSymbols h hs
  rcases lt_or_ge s 0 with hs' | hs'
  · rw [symbolHom_apply, coeff_triangularOp_eq_zero _ h0 hs', HahnSeries.coeff_zero]
  · obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le hs'
    rw [coeff_symbolHom_mulX a lam r h0]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [h _ _ (by omega) (Or.inr (by have := Finset.mem_range.mp hk; omega)), smul_zero]

/-- **A field as a Laurent series**: the map `v ↦ ∑ᵢ φᵢ(v) zⁱ`, for a field whose coefficients vanish on every vector
below some index. -/
def laurentField (φ : ℤ → M →ₗ[R] N) (hφ : ∀ v, ∃ K : ℤ, ∀ i < K, φ i v = 0) : M →ₗ[R] HahnSeries ℤ N where
  toFun v := laurentMk (fun i => φ i v) (hφ v)
  map_add' v w := HahnSeries.ext (funext fun i => by simp)
  map_smul' r v := HahnSeries.ext (funext fun i => by simp)

/-- The coefficients of the series of a field. -/
@[simp] theorem coeff_laurentField (φ : ℤ → M →ₗ[R] N) (hφ : ∀ v, ∃ K : ℤ, ∀ i < K, φ i v = 0) (v : M) (i : ℤ) :
    (laurentField φ hφ v).coeff i = φ i v := rfl

/-- **The symbol of an operator** with the coefficients `c_{i,s}`: the map `v ↦ ∑_{i,s} c_{i,s}(v) zⁱ (a∂)^{n-s}`, a
Laurent series in `(a∂)⁻¹`. -/
def laurentSymbol (c : ℤ × ℕ → M →ₗ[R] N) (hc : ∀ s v, ∃ K : ℤ, ∀ i < K, c (i, s) v = 0) :
    M →ₗ[R] HahnSeries ℤ (HahnSeries ℤ N) :=
  laurentField (fun s => if 0 ≤ s then laurentField (fun i => c (i, s.toNat)) (hc s.toNat) else 0) fun v =>
    ⟨0, fun s hs => by rw [ite_eq_right (not_le.mpr hs), LinearMap.zero_apply]⟩

variable (c : ℤ × ℕ → M →ₗ[R] N) (hc : ∀ s v, ∃ K : ℤ, ∀ i < K, c (i, s) v = 0) (v : M)

/-- The coefficients of the symbol. -/
@[simp] theorem coeff_laurentSymbol (s : ℕ) (i : ℤ) : ((laurentSymbol c hc v).coeff s).coeff i = c (i, s) v := by
  rw [laurentSymbol, coeff_laurentField, ite_eq_left (Int.natCast_nonneg s)]
  rfl

/-- The coefficients of the symbol with a negative index vanish. -/
theorem coeff_laurentSymbol_neg {s : ℤ} (hs : s < 0) : (laurentSymbol c hc v).coeff s = 0 := by
  rw [laurentSymbol, coeff_laurentField, ite_eq_right (not_le.mpr hs), LinearMap.zero_apply]

/-- The symbol of an operator of the order `n` has no coefficients beyond `n`. -/
theorem coeff_laurentSymbol_of_order (order : ∀ i s, n < s → c (i, s) = 0) {s : ℤ} (hs : (n : ℤ) < s) :
    (laurentSymbol c hc v).coeff s = 0 := by
  obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ s by omega)
  refine HahnSeries.ext (funext fun i => ?_)
  rw [coeff_laurentSymbol, order i s (by omega), LinearMap.zero_apply, HahnSeries.coeff_zero]

variable {G : Type*} [Finite G] {X : Set M} (hX : X.Finite)
include hX

/-- Finitely many fields have a common bound on finitely many vectors. -/
theorem exists_laurentField_mem {φ : G → ℤ → M →ₗ[R] N} (hφ : ∀ g v, ∃ K : ℤ, ∀ i < K, φ g i v = 0) :
    ∃ K, ∀ v ∈ X, ∀ g, laurentField (φ g) (hφ g) v ∈ boundedSeries R N K := by
  refine ((eventually_all_finite (l := atBot) hX).mpr fun v _ => eventually_all.mpr fun g => ?_).exists
  obtain ⟨K, hK⟩ := hφ g v
  exact (eventually_le_atBot K).mono fun K' hK' i hi => hK i (hi.trans_le hK')

/-- Finitely many operators of the order `n` have a common bound on finitely many vectors. -/
theorem exists_laurentSymbol_mem {c : G → ℤ × ℕ → M →ₗ[R] N} (hc : ∀ g s v, ∃ K : ℤ, ∀ i < K, c g (i, s) v = 0)
    (n : ℕ) : ∃ K, ∀ v ∈ X, ∀ g, laurentSymbol (c g) (hc g) v ∈ boundedSymbols R N n K := by
  obtain ⟨K, hK⟩ := exists_laurentField_mem hX (φ := fun (p : G × Fin (n + 1)) i => c p.1 (i, p.2)) fun p => hc p.1 p.2
  refine ⟨K, fun v hv g s i hs hi => ?_⟩
  rcases lt_or_ge s 0 with hs' | hs'
  · rw [coeff_laurentSymbol_neg _ _ _ hs', HahnSeries.coeff_zero]
  · obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le hs'
    rw [coeff_laurentSymbol]
    exact hK v hv (g, ⟨s, by omega⟩) i (hi.resolve_left (by omega))

omit hX in
/-- If the coefficients of a field between tensor products vanish below some index on every pure tensor, then they do so
on every vector. -/
theorem exists_eq_zero_of_tmul {M' N' : Type*} [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
    {φ : ℤ → M ⊗[R] M' →ₗ[R] N'} (h : ∀ v w, ∃ K : ℤ, ∀ i < K, φ i (v ⊗ₜ w) = 0) (u : M ⊗[R] M') :
    ∃ K : ℤ, ∀ i < K, φ i u = 0 := by
  induction u using TensorProduct.inductionOn with
  | add u u' hu hu' =>
    obtain ⟨K, hK⟩ := hu
    obtain ⟨K', hK'⟩ := hu'
    exact ⟨min K K', fun i hi => by rw [map_add, hK i (by omega), hK' i (by omega), add_zero]⟩
  | tmul v w => exact h v w

end Series

/-! ### Operators of finite order, applied to functions -/

section Pairs

variable {R : Type*} [CommRing R] {P Q M N M' N' : Type*} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup M'] [Module R M'] [AddCommGroup N']
  [Module R N']

/-- The product `O(z) ⊗ O'(z')` of two operators that depend on points, on a pure tensor of vectors. -/
theorem map₂_tmul (O : P →ₗ[R] M →ₗ[R] N) (O' : Q →ₗ[R] M' →ₗ[R] N') (θ : P ⊗[R] Q) (v : M) (w : M') :
    map₂ O O' θ (v ⊗ₜ w) = TensorProduct.map (O.flip v) (O'.flip w) θ := by
  induction θ using TensorProduct.inductionOn with
  | add θ θ' hθ hθ' => rw [map_add, LinearMap.add_apply, hθ, hθ', map_add]
  | tmul f g => rfl

end Pairs

section FiniteOrder

variable {R : Type*} [CommRing R] {M N L : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup L] [Module R L] (B : M →ₗ[R] N →ₗ[R] L) (a s₀ : R) (n : ℕ)

/-- **The value of an operator depends on finitely many coefficients.** A coefficient of the value of an operator of the
order `n` on a function is a fixed finite linear combination of the products of a coefficient of the operator and a
coefficient of the function, for all operators and functions whose coefficients vanish below given indices. -/
theorem exists_coeff_symbolApply (K K' l : ℤ) : ∃ κ : (ℤ × ℕ) × ℤ →₀ R, ∀ C ∈ boundedSymbols R M n K,
    ∀ Ψ ∈ boundedSeries R N K', (symbolApply B a s₀ n C Ψ).coeff l =
      Finsupp.linearCombination R (fun x => B ((C.coeff x.1.2).coeff x.1.1) (Ψ.coeff x.2)) κ := by
  choose r hr using exists_coeff_pow_derivX R N a s₀
  let k : ℕ := (l - K - K' + n + 1).toNat
  refine ⟨∑ q ∈ range (n + 1), ∑ m ∈ range k, Finsupp.single ((K + m, n - q), l - K - m + q) (r q (l - K - m)),
    fun C hC Ψ hΨ => ?_⟩
  rw [symbolApply_eq B a s₀ n (fun s hs => coeff_eq_zero_of_mem_boundedSymbols hC hs) (J := n + 1)
    (by push_cast; omega), HahnSeries.coeff_sum, map_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [← Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)), coeff_laurentProduct B
    (fun i hi => hC _ i (by omega) (Or.inr hi)) (fun j hj => coeff_pow_derivX_eq_zero a s₀ Ψ hΨ q hj) (k := k)
    (by have := Finset.mem_range.mp hq; omega), map_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [Finsupp.linearCombination_single, hr, map_smul]

/-- **The value of a transposed operator depends on finitely many coefficients**, in the same sense. -/
theorem exists_coeff_transposeApply (K K' l : ℤ) : ∃ κ : (ℤ × ℕ) × ℤ →₀ R, ∀ C ∈ boundedSymbols R M n K,
    ∀ Ψ ∈ boundedSeries R N K', (transposeApply B a s₀ n C Ψ).coeff l =
      Finsupp.linearCombination R (fun x => B ((C.coeff x.1.2).coeff x.1.1) (Ψ.coeff x.2)) κ := by
  choose r hr using exists_coeff_pow_derivX R L (-a) s₀
  let k : ℕ := (l - K - K' + n + 1).toNat
  refine ⟨∑ q ∈ range (n + 1), ∑ m ∈ range k, Finsupp.single ((K + m, n - q), l + q - K - m) (r q l),
    fun C hC Ψ hΨ => ?_⟩
  rw [transposeApply_eq B a s₀ n (fun s hs => coeff_eq_zero_of_mem_boundedSymbols hC hs) (J := n + 1)
    (by push_cast; omega), HahnSeries.coeff_sum, map_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [← Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)), hr, coeff_laurentProduct B
    (fun i hi => hC _ i (by omega) (Or.inr hi)) hΨ (k := k) (by have := Finset.mem_range.mp hq; omega),
    Finset.smul_sum, map_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [Finsupp.linearCombination_single]

/-- **The Leibniz rule for the value of an operator** `C` on a function `Ψ`: `∂(CΨ) = (∂C)Ψ + C(∂Ψ)`, where `∂C`
contains the derivatives of the coefficients. -/
theorem derivX_symbolApply (C : HahnSeries ℤ (HahnSeries ℤ M)) (Ψ : HahnSeries ℤ N) :
    derivX s₀ (symbolApply B a s₀ n C Ψ) =
      symbolApply B a s₀ n (mapCoeff (derivX (0 : R)) C) Ψ + symbolApply B a s₀ n C (derivX s₀ Ψ) := by
  obtain ⟨S, J, hS, hJ⟩ := exists_cutoff n C
  have hc : Commute (derivX s₀) (a • derivX s₀ : Module.End R (HahnSeries ℤ N)) := Commute.smul_right rfl a
  rw [symbolApply_eq B a s₀ n hS hJ, symbolApply_eq B a s₀ n hS hJ, symbolApply_eq B a s₀ n (S := S)
    (fun s hs => by rw [coeff_mapCoeff, hS s hs, map_zero]) hJ, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := derivX_laurentProduct B (0 : R) s₀ (C.coeff ((n : ℤ) - j))
    (((a • derivX s₀ : Module.End R (HahnSeries ℤ N)) ^ j) Ψ)
  rw [zero_add] at h
  rw [h, coeff_mapCoeff]
  exact congrArg _ (congrArg _ (LinearMap.congr_fun (hc.pow_right j).eq Ψ))

/-- **The Leibniz rule for the value of a transposed operator.** -/
theorem derivX_transposeApply (C : HahnSeries ℤ (HahnSeries ℤ M)) (Ψ : HahnSeries ℤ N) :
    derivX s₀ (transposeApply B a s₀ n C Ψ) =
      transposeApply B a s₀ n (mapCoeff (derivX (0 : R)) C) Ψ + transposeApply B a s₀ n C (derivX s₀ Ψ) := by
  obtain ⟨S, J, hS, hJ⟩ := exists_cutoff n C
  have hc : Commute (derivX s₀) (-a • derivX s₀ : Module.End R (HahnSeries ℤ L)) := Commute.smul_right rfl (-a)
  rw [transposeApply_eq B a s₀ n hS hJ, transposeApply_eq B a s₀ n hS hJ, transposeApply_eq B a s₀ n (S := S)
    (fun s hs => by rw [coeff_mapCoeff, hS s hs, map_zero]) hJ, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := derivX_laurentProduct B (0 : R) s₀ (C.coeff ((n : ℤ) - j)) Ψ
  rw [zero_add] at h
  rw [coeff_mapCoeff, ← map_add, ← h]
  exact LinearMap.congr_fun (hc.pow_right j).eq _

variable {P Q G : Type*} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q] [Fintype G] {M' N' : Type*}
  [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N'] (K K' l : ℤ)

/-- **Finite sums for a row of operators, applied to a column of functions.** Let the test functions `p g (i, s)` give
the coefficients of a row of operators, and let `q g i` give the coefficients of a column of functions. For given bounds
there is an element `θ` of `P ⊗ Q` with the following property. Let `O` and `O'` be operators that depend on a point,
let `v` and `w` be vectors, and let `D` and `D'` be linear maps on the test functions. If `C_g` are the symbols of
`O(D · )v` and `Ψ_g` the series of `O'(D' · )w`, and if they satisfy the bounds, then the value of `O ⊗ O'` on
`(D ⊗ D')θ` and `v ⊗ w` is the coefficient of `zˡ` in `∑_g C_g(Ψ_g)`. -/
theorem exists_kernel_symbolApply (p : G → ℤ × ℕ → P) (q : G → ℤ → Q) : ∃ θ : P ⊗[R] Q,
    ∀ (O : P →ₗ[R] M →ₗ[R] N) (O' : Q →ₗ[R] M' →ₗ[R] N') (v : M) (w : M') (D : Module.End R P) (D' : Module.End R Q)
      (C : G → HahnSeries ℤ (HahnSeries ℤ N)) (Ψ : G → HahnSeries ℤ N'), (∀ g, C g ∈ boundedSymbols R N n K) →
        (∀ g, Ψ g ∈ boundedSeries R N' K') → (∀ g i (s : ℕ), O (D (p g (i, s))) v = ((C g).coeff s).coeff i) →
          (∀ g i, O' (D' (q g i)) w = (Ψ g).coeff i) → map₂ O O' (TensorProduct.map D D' θ) (v ⊗ₜ w) =
            (∑ g, symbolApply (TensorProduct.mk R N N') a s₀ n (C g) (Ψ g)).coeff l := by
  obtain ⟨κ, hκ⟩ := exists_coeff_symbolApply (TensorProduct.mk R N N') a s₀ n K K' l
  refine ⟨∑ g, Finsupp.linearCombination R (fun y => p g y.1 ⊗ₜ[R] q g y.2) κ, fun O O' v w D D' C Ψ hC hΨ h h' => ?_⟩
  rw [map₂_tmul, map_sum, map_sum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [hκ _ (hC g) _ (hΨ g), LinearMap.map_finsupp_linearCombination, LinearMap.map_finsupp_linearCombination]
  exact congrArg (fun f => Finsupp.linearCombination R f κ) (funext fun y =>
    congrArg₂ (· ⊗ₜ[R] ·) (h g _ _) (h' g _))

/-- **Finite sums for a row of functions and a column of operators that act on it from the right.** Let the test
functions `p g i` give the coefficients of a row of functions, and let `q g (i, s)` give the coefficients of a column of
operators. For given bounds there is an element `θ` of `P ⊗ Q` with the following property. Let `O` and `O'` be
operators that depend on a point, let `v` and `w` be vectors, and let `D` and `D'` be linear maps on the test functions.
If `Ψ_g` are the series of `O(D · )v` and `C_g` the symbols of `O'(D' · )w`, and if they satisfy the bounds, then the
value of `O ⊗ O'` on `(D ⊗ D')θ` and `v ⊗ w` is the coefficient of `zˡ` in the sum over `g` of the transposed operators
`C_g`, applied to the functions `Ψ_g`. -/
theorem exists_kernel_transposeApply (p : G → ℤ → P) (q : G → ℤ × ℕ → Q) : ∃ θ : P ⊗[R] Q,
    ∀ (O : P →ₗ[R] M →ₗ[R] N) (O' : Q →ₗ[R] M' →ₗ[R] N') (v : M) (w : M') (D : Module.End R P) (D' : Module.End R Q)
      (Ψ : G → HahnSeries ℤ N) (C : G → HahnSeries ℤ (HahnSeries ℤ N')), (∀ g, C g ∈ boundedSymbols R N' n K) →
        (∀ g, Ψ g ∈ boundedSeries R N K') → (∀ g i, O (D (p g i)) v = (Ψ g).coeff i) →
          (∀ g i (s : ℕ), O' (D' (q g (i, s))) w = ((C g).coeff s).coeff i) →
            map₂ O O' (TensorProduct.map D D' θ) (v ⊗ₜ w) =
              (∑ g, transposeApply (TensorProduct.mk R N N').flip a s₀ n (C g) (Ψ g)).coeff l := by
  obtain ⟨κ, hκ⟩ := exists_coeff_transposeApply (TensorProduct.mk R N N').flip a s₀ n K K' l
  refine ⟨∑ g, Finsupp.linearCombination R (fun y => p g y.2 ⊗ₜ[R] q g y.1) κ, fun O O' v w D D' Ψ C hC hΨ h h' => ?_⟩
  rw [map₂_tmul, map_sum, map_sum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [hκ _ (hC g) _ (hΨ g), LinearMap.map_finsupp_linearCombination, LinearMap.map_finsupp_linearCombination]
  exact congrArg (fun f => Finsupp.linearCombination R f κ) (funext fun y =>
    congrArg₂ (· ⊗ₜ[R] ·) (h g _) (h' g _ _))

end FiniteOrder

/-! ### Matrices of operators, applied to columns and to rows of functions -/

section Matrices

variable {R : Type*} [CommRing R] {F : Type*} [Fintype F] {M N L : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup L] [Module R L] (B : M →ₗ[R] N →ₗ[R] L) (a s₀ : R) (n : ℕ)
  (X : Matrix F F R) (C : F → F → HahnSeries ℤ (HahnSeries ℤ M)) (Ψ : F → HahnSeries ℤ N) (f : F)

/-- `(zʳ X C)Ψ = zʳ X (CΨ)` for a matrix `C` of operators, a constant matrix `X` and a column `Ψ` of functions. -/
theorem symbolApply_matrix_left (r : ℤ) :
    ∑ h, X f h • mulX (R := R) r (∑ g, symbolApply B a s₀ n (C h g) (Ψ g)) =
      ∑ g, symbolApply B a s₀ n (∑ h, X f h • mapCoeff (mulX (R := R) r) (C h g)) (Ψ g) := by
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, symbolApply_mulX_left, Finset.smul_sum]
  exact Finset.sum_comm

/-- `(C X zʳ)Ψ = C(X zʳΨ)` for a matrix `C` of operators, a constant matrix `X` and a column `Ψ` of functions. -/
theorem symbolApply_matrix_middle [Algebra ℚ R] (r : ℤ) :
    ∑ g, symbolApply B a s₀ n (∑ h, X h g • symbolHom a (n : R) (derivX 0) (mulX r) (C f h)) (Ψ g) =
      ∑ g, symbolApply B a s₀ n (C f g) (∑ h, X g h • mulX (R := R) r (Ψ h)) := by
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, symbolApply_mulX_right]
  exact Finset.sum_comm

/-- `Ψ(X zʳ C) = (Ψ X zʳ)C` for a row `Ψ` of functions, a constant matrix `X` and a matrix `C` of operators that acts
from the right. -/
theorem transposeApply_matrix_middle (r : ℤ) :
    ∑ g, transposeApply B a s₀ n (∑ h, X g h • mapCoeff (mulX (R := R) r) (C h f)) (Ψ g) =
      ∑ g, transposeApply B a s₀ n (C g f) (∑ h, X h g • mulX (R := R) r (Ψ h)) := by
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, transposeApply_mulX_left]
  exact Finset.sum_comm

/-- `Ψ(C X zʳ) = (ΨC) X zʳ` for a row `Ψ` of functions, a constant matrix `X` and a matrix `C` of operators that acts
from the right. -/
theorem transposeApply_matrix_right [Algebra ℚ R] (r : ℤ) :
    ∑ h, X h f • mulX (R := R) r (∑ g, transposeApply B a s₀ n (C g h) (Ψ g)) =
      ∑ g, transposeApply B a s₀ n (∑ h, X h f • symbolHom a (n : R) (derivX 0) (mulX r) (C g h)) (Ψ g) := by
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, transposeApply_mulX_right, Finset.smul_sum]
  exact Finset.sum_comm

omit X C f in
/-- The Leibniz rule for a row of operators and a column of functions, with a constant factor. -/
theorem derivX_symbolApply_sum (r : R) (C : F → HahnSeries ℤ (HahnSeries ℤ M)) :
    ∑ g, symbolApply B a s₀ n (r • mapCoeff (derivX (0 : R)) (C g)) (Ψ g) +
      ∑ g, symbolApply B a s₀ n (C g) (r • derivX s₀ (Ψ g)) =
        r • derivX s₀ (∑ g, symbolApply B a s₀ n (C g) (Ψ g)) := by
  simp only [map_sum, derivX_symbolApply, map_smul, LinearMap.smul_apply, smul_add, Finset.smul_sum,
    Finset.sum_add_distrib]

omit X C f in
/-- The Leibniz rule for a row of functions and a column of operators, with a constant factor. -/
theorem derivX_transposeApply_sum (r : R) (C : F → HahnSeries ℤ (HahnSeries ℤ M)) :
    ∑ g, transposeApply B a s₀ n (C g) (r • derivX s₀ (Ψ g)) +
      ∑ g, transposeApply B a s₀ n (r • mapCoeff (derivX (0 : R)) (C g)) (Ψ g) =
        r • derivX s₀ (∑ g, transposeApply B a s₀ n (C g) (Ψ g)) := by
  simp only [map_sum, derivX_transposeApply, map_smul, LinearMap.smul_apply, smul_add, Finset.smul_sum,
    Finset.sum_add_distrib]
  exact add_comm _ _

/-- **The matrix `a (X ∂C - C X ∂)`** for a constant matrix `X` and a matrix `C` of operators `∑ c_{i,s} zⁱ (a∂)^{n-s}`.
The derivative of the product `∂C` is the sum of the operator with the derivatives of the coefficients and of `C∂`. A
multiplication by `a∂` from the right changes only the index `s`. -/
def derivCommutator (f g : F) : HahnSeries ℤ (HahnSeries ℤ M) :=
  ∑ h, (X f h • (a • mapCoeff (derivX (0 : R)) (C h g) + mulX (R := R) (-1) (C h g)) -
    X h g • mulX (R := R) (-1) (C f h))

variable {n X C} (hn : ∀ f g (s : ℤ), (n : ℤ) < s → (C f g).coeff s = 0)
include hn

/-- If the leading coefficient of `C` commutes with `X`, then the matrix `a (X ∂C - C X ∂)` has the order `n` again. -/
theorem derivCommutator_mem {K K' : ℤ} (hC : ∀ f g, C f g ∈ boundedSymbols R M n K)
    (hX : ∀ f g, ∑ h, X f h • (C h g).coeff 0 = ∑ h, X h g • (C f h).coeff 0) (hK : K' < K) (f g : F) :
    derivCommutator a X C f g ∈ boundedSymbols R M n K' := fun s i hs hi => by
  have h1 : ∀ f g, (mulX (R := R) (-1) (C f g)).coeff s = (C f g).coeff (s + 1) := fun f g => by
    rw [coeff_mulX, sub_neg_eq_add]
  have h2 : ∑ h, (X f h • (C h g).coeff (s + 1) - X h g • (C f h).coeff (s + 1)).coeff i = 0 := by
    rcases eq_or_ne s (-1) with rfl | hs'
    · rw [← HahnSeries.coeff_sum, neg_add_cancel, Finset.sum_sub_distrib, hX, sub_self, HahnSeries.coeff_zero]
    · have h3 : ∀ f g, ((C f g).coeff (s + 1)).coeff i = 0 := fun f g => by
        rcases lt_or_ge (n : ℤ) (s + 1) with h4 | h4
        · rw [hn f g _ h4, HahnSeries.coeff_zero]
        · exact hC f g (s + 1) i h4 (hi.imp (by omega) (by omega))
      simp only [HahnSeries.coeff_sub, HahnSeries.coeff_smul, h3, smul_zero, sub_zero, Finset.sum_const_zero]
  have h4 : ∀ f g, ((mapCoeff (derivX (0 : R)) (C f g)).coeff s).coeff i = 0 := fun f g =>
    derivX_mem_boundedSymbols (hC f g) 0 hK s i hs hi
  rw [derivCommutator, HahnSeries.coeff_sum, HahnSeries.coeff_sum, ← h2]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [HahnSeries.coeff_sub, HahnSeries.coeff_smul, HahnSeries.coeff_add, h1, h4, smul_zero, zero_add]

/-- `a (X ∂C - C X ∂)Ψ + C(a X ∂Ψ) = a X ∂(CΨ)` for a matrix `C` of operators of the order `n`, a constant matrix `X`
and a column `Ψ` of functions. -/
theorem symbolApply_derivCommutator : ∑ g, symbolApply B a s₀ n (derivCommutator a X C f g) (Ψ g) +
    ∑ g, symbolApply B a s₀ n (C f g) (a • ∑ h, X g h • derivX s₀ (Ψ h)) =
      a • ∑ h, X f h • derivX s₀ (∑ g, symbolApply B a s₀ n (C h g) (Ψ g)) := by
  have h1 : ∀ f g Φ, symbolApply B a s₀ n (mulX (R := R) (-1) (C f g)) Φ =
      a • symbolApply B a s₀ n (C f g) (derivX s₀ Φ) := fun f g => symbolApply_deriv_right B a s₀ n (hn f g)
  have h2 : a • ∑ h, X f h • derivX s₀ (∑ g, symbolApply B a s₀ n (C h g) (Ψ g)) =
      ∑ g, ∑ h, X f h • a • derivX s₀ (symbolApply B a s₀ n (C h g) (Ψ g)) := by
    simp only [map_sum, Finset.smul_sum, smul_comm a]
    exact Finset.sum_comm
  have h3 : ∑ g, symbolApply B a s₀ n (C f g) (a • ∑ h, X g h • derivX s₀ (Ψ h)) =
      ∑ g, ∑ h, X h g • a • symbolApply B a s₀ n (C f h) (derivX s₀ (Ψ g)) := by
    simp only [map_sum, map_smul, Finset.smul_sum, smul_comm a]
    exact Finset.sum_comm
  rw [h2, h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [derivCommutator, map_sum, LinearMap.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, h1,
    derivX_symbolApply]
  module

/-- `(a ∂Ψ X)C + Ψ(a (X ∂C - C X ∂)) = a ∂(ΨC) X` for a row `Ψ` of functions, a constant matrix `X` and a matrix `C` of
operators of the order `n` that acts from the right. -/
theorem transposeApply_derivCommutator :
    ∑ g, transposeApply B a s₀ n (C g f) (a • ∑ h, X h g • derivX s₀ (Ψ h)) +
      ∑ g, transposeApply B a s₀ n (derivCommutator a X C g f) (Ψ g) =
        a • ∑ h, X h f • derivX s₀ (∑ g, transposeApply B a s₀ n (C g h) (Ψ g)) := by
  have h1 : ∀ f g Φ, transposeApply B a s₀ n (mulX (R := R) (-1) (C f g)) Φ =
      -a • derivX s₀ (transposeApply B a s₀ n (C f g) Φ) := fun f g =>
    transposeApply_deriv_right B a s₀ n (hn f g)
  have h2 : a • ∑ h, X h f • derivX s₀ (∑ g, transposeApply B a s₀ n (C g h) (Ψ g)) =
      ∑ g, ∑ h, X h f • a • derivX s₀ (transposeApply B a s₀ n (C g h) (Ψ g)) := by
    simp only [map_sum, Finset.smul_sum, smul_comm a]
    exact Finset.sum_comm
  have h3 : ∑ g, transposeApply B a s₀ n (C g f) (a • ∑ h, X h g • derivX s₀ (Ψ h)) =
      ∑ g, ∑ h, X g h • a • transposeApply B a s₀ n (C h f) (derivX s₀ (Ψ g)) := by
    simp only [map_sum, map_smul, Finset.smul_sum, smul_comm a]
    exact Finset.sum_comm
  rw [h2, h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [derivCommutator, map_sum, LinearMap.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, h1,
    derivX_transposeApply]
  module

end Matrices

end VertexAlgebraTools
