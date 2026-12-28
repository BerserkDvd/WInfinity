module

public import Mathlib.RingTheory.Derivation.Basic
public import W1Infinity.Boxes.CornerKernel
public import W1Infinity.Spin3Miura
public import W1Infinity.Symbol
public import W1Infinity.VertexAlgebra.SymbolIdentity

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Evaluation of the corner algebras at constant fields

A *symbol map* on a vertex algebra `A` is a linear map `Φ` to a commutative algebra `B` with `Φ(x₍₋₁₎y) = Φ(x)Φ(y)`,
`Φ(∂x) = 0` and `Φ(x₍₀₎y) = 0` (`SymbolMap`). For boson fields an example is the evaluation at constant currents, which
replaces the currents `J_i` by elements `yᵢ` of `B` and their derivatives by zero (`constantValue`). In this file the
corner algebra `Y_{N₁N₂N₃}` is evaluated at constant currents. The main results are:

* the product `Φ(x)Φ'(y)` of two symbol maps is a symbol map on the tensor product (`tensorSymbol`, `SymbolMap.tensor`),
  and the vacuum functional of `W_{1+∞}` is a symbol map (`symbolMap_vacCoeff`);
* let `φ : W_{1+∞} → A` be a homomorphism, and let `Φ` be a symbol map on `A` with `Φ(|0⟩) = 1` and
  `Φ(V₍₁₎v) = DΦ(v)`, where `V` is the field of spin three and `D` a derivation of `B` (`IsSpin3Symbol`). Then the
  values of the Miura fields `t₀ = 1`, `t_s = ε₁ε₂u_s` satisfy the recursion

  `(s + 1) Φ(t_{s+1}) = DΦ(t_s) + Φ(t₁)Φ(t_s)`

  (`IsSpin3Symbol.map_tgen_succ`), so they are determined by the value of the current;
* this property is stable under tensor products, with the same derivation `D` (`IsSpin3Symbol.tensor`);
* it holds for the realization of `Y_{N₁N₂N₃}` in bosons of the three kinds, if the bosons of the kind `i`, whose level
  is `κᵢ`, have constant values `-κᵢy` with `Dy = -y²` (`isSpin3Symbol_corner`). The value of `t₁` is then
  `(ε₁∑y₁ + ε₂∑y₂ + ε₃∑y₃)/ε₃`, with the sums over the bosons of the three kinds (`cornerValue_tgen_one`).

*Tensor products.* A symbol map vanishes on `x₍ₙ₎y` for `n = 0` and for `n ≤ -2`. So in the sum
`(a ⊗ b)₍ₙ₎(c ⊗ d) = ∑ᵣ a₍ᵣ₎c ⊗ b₍ₙ₋₁₋ᵣ₎d` with `n ≤ 1` only few terms have a value different from zero
(`SymbolMap.tensorSymbol_prod`): the term `r = -1` for `n = -1`, no term for `n = 0`, and the terms `r = 1` and `r = -1`
for `n = 1`. The last case is the Leibniz rule `Φ(a₍₁₎c)Φ'(b)Φ'(d) + Φ(a)Φ(c)Φ'(b₍₁₎d)`. It shows that the terms with
derivatives in the coproduct of `V` do not contribute to the value of `Δ(V)₍₁₎(x ⊗ y)`: only `V ⊗ 1 + 1 ⊗ V` remains.

*Bosons.* On the symbols of the fields of `N` bosons of level `κ = -1/(ε₁ε₂)` the mode `V₍₁₎` acts by `-ε₁ε₂ ∑ xᵢ² ∂ᵢ`
(`symbol_spin3_prod`). If `xᵢ = -κyᵢ`, this is the derivation with `yᵢ ↦ -yᵢ²`, for all values of the parameters. Since
the triality isomorphisms fix `V`, the same holds for the other two kinds of bosons.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open scoped TensorProduct

/-! ### Symbol maps -/

section SymbolMap

variable {R V W A : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]
  [AddCommGroup W] [Module R W] [VertexAlgebra R W] [CommRing A] [Algebra R A]

/-- A symbol map vanishes on the products `x₍ₙ₎y` with `n ≤ -2`. -/
theorem SymbolMap.map_prod_of_le {Φ : V →ₗ[R] A} (hΦ : SymbolMap Φ) {n : ℤ} (hn : n ≤ -2) (x y : V) :
    Φ (prod (𝕜 := R) n x y) = 0 := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = -1 - ((r + 1 : ℕ) : ℤ) := ⟨(-2 - n).toNat, by omega⟩
  refine eq_zero_of_natCast_smul (R := R) (Nat.factorial_ne_zero (r + 1)) ?_
  rw [← map_smul, ← prod_neg_one_iter_T, hΦ.map_mul, Function.iterate_succ_apply', hΦ.map_T, zero_mul]

/-- A symbol map vanishes on the products `(∂x)₍₁₎y = -x₍₀₎y`. -/
theorem SymbolMap.map_one_T_left {Φ : V →ₗ[R] A} (hΦ : SymbolMap Φ) (x y : V) :
    Φ (prod (𝕜 := R) 1 (T (𝕜 := R) x) y) = 0 := by
  rw [prod_T_left, sub_self, map_smul, hΦ.map_zero_prod, smul_zero]

/-- The composition of a symbol map with a homomorphism. -/
theorem SymbolMap.comp {Φ : V →ₗ[R] A} (hΦ : SymbolMap Φ) (φ : VertexAlgHom R W V) :
    SymbolMap (Φ ∘ₗ φ.toLinearMap) where
  map_T x := (congrArg Φ (φ.map_T x)).trans (hΦ.map_T _)
  map_mul x y := (congrArg Φ (φ.map_prod (-1) x y)).trans (hΦ.map_mul _ _)
  map_zero_prod x y := (congrArg Φ (φ.map_prod 0 x y)).trans (hΦ.map_zero_prod _ _)

/-- The composition of a symbol map with a homomorphism of commutative algebras. -/
theorem SymbolMap.algHom_comp {A' : Type*} [CommRing A'] [Algebra R A'] {Φ : V →ₗ[R] A} (hΦ : SymbolMap Φ)
    (f : A →ₐ[R] A') : SymbolMap (f.toLinearMap ∘ₗ Φ) where
  map_T x := by rw [LinearMap.comp_apply, hΦ.map_T, map_zero]
  map_mul x y := (congrArg f (hΦ.map_mul x y)).trans (_root_.map_mul f _ _)
  map_zero_prod x y := by rw [LinearMap.comp_apply, hΦ.map_zero_prod, map_zero]

/-- The map `x ⊗ y ↦ Φ(x)Φ'(y)`. -/
def tensorSymbol (Φ : V →ₗ[R] A) (Φ' : W →ₗ[R] A) : V ⊗[R] W →ₗ[R] A := LinearMap.mul' R A ∘ₗ TensorProduct.map Φ Φ'

omit [Algebra ℚ R] [VertexAlgebra R V] [VertexAlgebra R W] in
/-- The value of `x ⊗ y` is `Φ(x)Φ'(y)`. -/
theorem tensorSymbol_tmul (Φ : V →ₗ[R] A) (Φ' : W →ₗ[R] A) (x : V) (y : W) :
    tensorSymbol Φ Φ' (x ⊗ₜ y) = Φ x * Φ' y := rfl

/-- The value of `(a ⊗ b)₍ₙ₎(c ⊗ d) = ∑ᵣ a₍ᵣ₎c ⊗ b₍ₙ₋₁₋ᵣ₎d` for two symbol maps `Φ`, `Φ'`. In the sum one may omit the
terms for which one of the indices `r`, `n - 1 - r` is `0` or at most `-2`. -/
theorem SymbolMap.tensorSymbol_prod {Φ : V →ₗ[R] A} {Φ' : W →ₗ[R] A} (hΦ : SymbolMap Φ) (hΦ' : SymbolMap Φ') (n : ℤ)
    (a c : V) (b d : W) (s : Finset ℤ) (hs : ∀ r ∉ s, r = 0 ∨ r ≤ -2 ∨ n - 1 - r = 0 ∨ n - 1 - r ≤ -2) :
    tensorSymbol Φ Φ' (prod (𝕜 := R) n (a ⊗ₜ[R] b) (c ⊗ₜ[R] d)) =
      ∑ r ∈ s, Φ (prod (𝕜 := R) r a c) * Φ' (prod (𝕜 := R) (n - 1 - r) b d) := by
  obtain ⟨m, M, hm, hM⟩ := exists_bounds (R := R) n a c b d
  rw [prod_tmul n a c b d hm hM, map_sum]
  refine Finset.sum_congr_of_eq_on_inter (fun r _ hr => ?_) (fun r _ hr => ?_) fun _ _ _ => rfl
  · rw [tensorSymbol_tmul]
    rcases hs r hr with h | h | h | h
    · rw [h, hΦ.map_zero_prod, zero_mul]
    · rw [hΦ.map_prod_of_le h, zero_mul]
    · rw [h, hΦ'.map_zero_prod, mul_zero]
    · rw [hΦ'.map_prod_of_le h, mul_zero]
  · rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hr
    rw [← tensorSymbol_tmul, hr.elim (hm r) (hM r), map_zero]

/-- **The Leibniz rule** for the products `x₍₁₎y`: the value of `(a ⊗ b)₍₁₎(c ⊗ d)` is
`Φ(a₍₁₎c) Φ'(b)Φ'(d) + Φ(a)Φ(c) Φ'(b₍₁₎d)`. -/
theorem SymbolMap.tensorSymbol_prod_one {Φ : V →ₗ[R] A} {Φ' : W →ₗ[R] A} (hΦ : SymbolMap Φ) (hΦ' : SymbolMap Φ')
    (a c : V) (b d : W) : tensorSymbol Φ Φ' (prod (𝕜 := R) 1 (a ⊗ₜ[R] b) (c ⊗ₜ[R] d)) =
      Φ (prod (𝕜 := R) 1 a c) * (Φ' b * Φ' d) + Φ a * Φ c * Φ' (prod (𝕜 := R) 1 b d) := by
  have e : (1 : ℤ) - 1 - 1 = -1 := by norm_num
  have e' : (1 : ℤ) - 1 - -1 = 1 := by norm_num
  rw [hΦ.tensorSymbol_prod hΦ' 1 a c b d {1, -1} fun r hr => by
    rw [Finset.mem_insert, Finset.mem_singleton] at hr; omega, Finset.sum_pair (by norm_num), e, e', hΦ.map_mul,
    hΦ'.map_mul]

/-- **The tensor product of two symbol maps** `Φ`, `Φ'`: the map `x ⊗ y ↦ Φ(x)Φ'(y)` is a symbol map. -/
theorem SymbolMap.tensor {Φ : V →ₗ[R] A} {Φ' : W →ₗ[R] A} (hΦ : SymbolMap Φ) (hΦ' : SymbolMap Φ') :
    SymbolMap (tensorSymbol Φ Φ') where
  map_T z := by
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => rw [map_add, map_add, hz, hw, add_zero]
    | tmul a b =>
      rw [T_tmul, map_add, tensorSymbol_tmul, tensorSymbol_tmul, hΦ.map_T, hΦ'.map_T, zero_mul, mul_zero, add_zero]
  map_mul z w := by
    induction z using TensorProduct.inductionOn with
    | add z z' hz hz' => rw [map_add, LinearMap.add_apply, map_add, map_add, hz, hz', add_mul]
    | tmul a b =>
      induction w using TensorProduct.inductionOn with
      | add w w' hw hw' => rw [map_add, map_add, map_add, hw, hw', mul_add]
      | tmul c d =>
        rw [hΦ.tensorSymbol_prod hΦ' (-1) a c b d {-1} fun r hr => by rw [Finset.mem_singleton] at hr; omega,
          Finset.sum_singleton, sub_sub_cancel_left, tensorSymbol_tmul, tensorSymbol_tmul, hΦ.map_mul, hΦ'.map_mul,
          mul_mul_mul_comm]
  map_zero_prod z w := by
    induction z using TensorProduct.inductionOn with
    | add z z' hz hz' => rw [map_add, LinearMap.add_apply, map_add, hz, hz', add_zero]
    | tmul a b =>
      induction w using TensorProduct.inductionOn with
      | add w w' hw hw' => rw [map_add, map_add, hw, hw', add_zero]
      | tmul c d => rw [hΦ.tensorSymbol_prod hΦ' 0 a c b d ∅ fun r _ => by omega, Finset.sum_empty]

end SymbolMap

namespace W1Inf

/-! ### Symbol maps on which the field of spin three acts by a derivation -/

section Spin3Symbol

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ χ : R} {A A' B : Type*} [AddCommGroup A] [Module R A]
  [VertexAlgebra R A] [AddCommGroup A'] [Module R A'] [VertexAlgebra R A'] [CommRing B] [Algebra R B]

/-- The vacuum functional is a symbol map. -/
theorem symbolMap_vacCoeff (ε₁ ε₂ ψ : R) : SymbolMap (vacCoeff R ε₁ ε₂ ψ) := by
  -- for `n = -1, 0` the value of `x₍ₙ₎y` depends only on the vacuum component of `x`
  have key : ∀ n : ℤ, n = -1 ∨ n = 0 → ∀ x y : W1Inf R ε₁ ε₂ ψ, vacCoeff R ε₁ ε₂ ψ (prod (𝕜 := R) n x y) =
      vacCoeff R ε₁ ε₂ ψ x * vacCoeff R ε₁ ε₂ ψ (prod (𝕜 := R) n (vac (𝕜 := R)) y) := by
    intro n hn x y
    induction x using homogeneous_induction with
    | h0 => rw [map_zero, LinearMap.zero_apply, map_zero, zero_mul]
    | hadd x x' hx hx' => rw [map_add, LinearMap.add_apply, map_add, hx, hx', map_add, add_mul]
    | hhom d x hx =>
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · conv_lhs => rw [eq_smul_vac hx, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul]
      rw [vacCoeff_of_wt (by omega) hx, zero_mul]
      induction y using homogeneous_induction with
      | h0 => rw [map_zero, map_zero]
      | hadd y y' hy hy' => rw [map_add, map_add, hy, hy', add_zero]
      | hhom e y hy =>
        by_cases h : (d : ℤ) + e - n - 1 = 0
        · obtain ⟨rfl, rfl⟩ : n = 0 ∧ e = 0 := by omega
          rw [eq_smul_vac hy, map_smul, prod_vac_nonneg _ _ le_rfl, smul_zero, map_zero]
        · exact vacCoeff_of_wt h (prod_mem_wt hx hy n)
  refine ⟨vacCoeff_T, fun x y => ?_, fun x y => ?_⟩
  · rw [key _ (.inl rfl), vac_neg_one]
  · rw [key _ (.inr rfl), vac_prod_ne _ _ (by norm_num), map_zero, mul_zero]

/-- A symbol map `Φ : A → B` on a vertex algebra with a homomorphism `φ : W_{1+∞} → A`, such that the mode `V₍₁₎` of the
field of spin three acts by a derivation `D` of `B`. -/
structure IsSpin3Symbol (φ : VertexAlgHom R (W1Inf R ε₁ ε₂ ψ) A) (Φ : A →ₗ[R] B) (D : Derivation R B B) : Prop where
  /-- `Φ` is a symbol map. -/
  symbolMap : SymbolMap Φ
  /-- The vacuum has the value `1`. -/
  map_vac : Φ (vac (𝕜 := R)) = 1
  /-- `Φ(V₍₁₎v) = DΦ(v)`. -/
  map_spin3 : ∀ v : A, Φ (prod (𝕜 := R) 1 (φ (spin3 ε₁ ε₂ ψ)) v) = D (Φ v)

/-- The property depends only on the image of the field of spin three, also for two homomorphisms from algebras with
different parameters. -/
theorem IsSpin3Symbol.of_eq {ε₁' ε₂' ψ' : R} {φ : VertexAlgHom R (W1Inf R ε₁ ε₂ ψ) A}
    {φ' : VertexAlgHom R (W1Inf R ε₁' ε₂' ψ') A} {Φ : A →ₗ[R] B} {D : Derivation R B B} (h : IsSpin3Symbol φ Φ D)
    (hV : φ' (spin3 ε₁' ε₂' ψ') = φ (spin3 ε₁ ε₂ ψ)) : IsSpin3Symbol φ' Φ D :=
  ⟨h.symbolMap, h.map_vac, hV ▸ h.map_spin3⟩

/-- **The recursion for the values on the Miura fields** `t₀ = 1`, `t_s = ε₁ε₂ u_s`:
`(s + 1) Φ(t_{s+1}) = D Φ(t_s) + Φ(t₁) Φ(t_s)`. It follows from the formula for `V₍₁₎t_s`. -/
theorem IsSpin3Symbol.map_tgen_succ {φ : VertexAlgHom R (W1Inf R ε₁ ε₂ ψ) A} {Φ : A →ₗ[R] B} {D : Derivation R B B}
    (h : IsSpin3Symbol φ Φ D) (s : ℕ) : ((s : B) + 1) * Φ (φ (tgen ε₁ ε₂ ψ (s + 1))) =
      D (Φ (φ (tgen ε₁ ε₂ ψ s))) + Φ (φ (tgen ε₁ ε₂ ψ 1)) * Φ (φ (tgen ε₁ ε₂ ψ s)) := by
  -- the values of the vectors of `W_{1+∞}`
  let S : W1Inf R ε₁ ε₂ ψ →ₗ[R] B := Φ ∘ₗ φ.toLinearMap
  have hS : SymbolMap S := h.symbolMap.comp φ
  have hV : S (prod (𝕜 := R) 1 (spin3 ε₁ ε₂ ψ) (tgen ε₁ ε₂ ψ s)) = D (S (tgen ε₁ ε₂ ψ s)) :=
    (congrArg Φ (φ.map_prod 1 _ _)).trans (h.map_spin3 _)
  have h1 : S (tgen ε₁ ε₂ ψ 1) = (ε₁ * ε₂) • S (J ε₁ ε₂ ψ) := S.map_smul _ _
  change ((s : B) + 1) * S (tgen ε₁ ε₂ ψ (s + 1)) = D (S (tgen ε₁ ε₂ ψ s)) + S (tgen ε₁ ε₂ ψ 1) * S (tgen ε₁ ε₂ ψ s)
  -- in the formula for `2V₍₁₎t_s` the terms with derivatives have the value zero
  have key := congrArg S (spin3Products_tgen ε₁ ε₂ ψ s).one
  rw [map_sub, map_sub, map_add, map_smul, map_smul, map_smul, map_smul, map_smul, map_sum,
    Finset.sum_eq_zero fun k _ => by
      rw [map_smul, hS.map_mul, Function.iterate_succ_apply', hS.map_T, zero_mul, smul_zero],
    hS.map_T, hS.map_mul, hV, smul_zero, smul_zero, sub_zero, add_zero] at key
  refine eq_of_natCast_smul (R := R) two_ne_zero ?_
  rw [Nat.cast_ofNat, smul_add, key, h1]
  simp only [Algebra.smul_def, map_mul, map_add, map_natCast, map_ofNat, map_one]
  ring

/-- The product of two such maps on a tensor product, on which `W_{1+∞}` acts through its coproduct. -/
theorem IsSpin3Symbol.tensor {φ : VertexAlgHom R (W1Inf R ε₁ ε₂ ψ) A} {φ' : VertexAlgHom R (W1Inf R ε₁ ε₂ χ) A'}
    {Φ : A →ₗ[R] B} {Φ' : A' →ₗ[R] B} {D : Derivation R B B} (h : IsSpin3Symbol φ Φ D) (h' : IsSpin3Symbol φ' Φ' D) :
    IsSpin3Symbol ((tensorHom φ φ').comp (coprod ε₁ ε₂ ψ χ)) (tensorSymbol Φ Φ') D where
  symbolMap := h.symbolMap.tensor h'.symbolMap
  map_vac := by rw [vac_tensor, tensorSymbol_tmul, h.map_vac, h'.map_vac, one_mul]
  map_spin3 v := by
    induction v using TensorProduct.inductionOn with
    | add v w hv hw => rw [map_add, map_add, hv, hw, map_add, map_add]
    | tmul x y =>
      rw [hom_comp_apply, coprod_spin3]
      -- by the Leibniz rule the terms with derivatives have the value zero
      simp only [map_add, map_sub, map_smul, tensorHom_tmul, VertexAlgHom.map_vac, VertexAlgHom.map_T,
        LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, h.symbolMap.tensorSymbol_prod_one h'.symbolMap,
        h.symbolMap.map_T, h'.symbolMap.map_T, h.symbolMap.map_one_T_left, h'.symbolMap.map_one_T_left,
        vac_prod_ne _ _ (show (1 : ℤ) ≠ -1 by norm_num), map_zero, h.map_vac, h'.map_vac, h.map_spin3, h'.map_spin3,
        zero_mul, mul_zero, smul_zero, add_zero, zero_add, sub_zero, one_mul]
      rw [tensorSymbol_tmul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      ring

/-! ### Bosons with constant values -/

/-- The value of a boson field at constant currents `J_i = yᵢ`. -/
def constantValue {N : ℕ} {κ : R} (y : Fin N → B) : MultiHeisenbergVOA R N κ →ₗ[R] B :=
  (MvPolynomial.aeval y).toLinearMap ∘ₗ symbol

omit [Algebra ℚ R] in
/-- The value of a field is the value of its symbol. -/
theorem constantValue_apply {N : ℕ} {κ : R} (y : Fin N → B) (v : MultiHeisenbergVOA R N κ) :
    constantValue y v = MvPolynomial.aeval y (symbol v) := rfl

omit [Algebra ℚ R] in
/-- The value of the current `∑ᵢ J_i` is `∑ᵢ yᵢ`. -/
theorem constantValue_sum_J {N : ℕ} {κ : R} (y : Fin N → B) :
    constantValue (κ := κ) y (∑ i, MultiHeisenbergVOA.J i) = ∑ i, y i := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [constantValue_apply, symbol_J, MvPolynomial.aeval_X]

/-- The value of the vacuum is `1`. -/
theorem constantValue_vac {N : ℕ} {κ : R} (y : Fin N → B) : constantValue (κ := κ) y (vac (𝕜 := R)) = 1 := by
  rw [constantValue_apply, symbol_vac, map_one]

/-- The evaluation of boson fields at constant currents is a symbol map. -/
theorem symbolMap_constantValue {N : ℕ} {κ : R} (y : Fin N → B) : SymbolMap (constantValue (κ := κ) y) where
  map_T v := by rw [constantValue_apply, symbol_T, map_zero]
  map_mul v w := by simp only [constantValue_apply, symbol_mul, map_mul]
  map_zero_prod v w := by
    rw [constantValue_apply, (symbol_prod_aux v w).1 0 le_rfl, ite_eq_right (by norm_num), map_zero]

/-- The symbol of `V₍₁₎v` for a boson field `v` is `-ε₁ε₂ ∑ᵢ xᵢ² ∂ᵢ` applied to the symbol of `v`. -/
theorem symbol_spin3_prod (ε₁ ε₂ : Rˣ) {N : ℕ} (v : MultiHeisenbergVOA R N (level₃ ε₁ ε₂)) :
    symbol (prod (𝕜 := R) 1 (toFock ε₁ ε₂ N (spin3 (ε₁ : R) ε₂ _)) v) =
      (-(ε₁ * ε₂ : R)) • sqDeriv R N (symbol v) := by
  unfold sqDeriv
  rw [symbol_one, symbol_spin3, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.map_smul, pderiv_psum_three, smul_mul_assoc, smul_smul, mul_assoc, ← map_ofNat MvPolynomial.C 3,
    MvPolynomial.C_mul', smul_smul]
  congr 1
  linear_combination (ε₁ * ε₂ : R) * mul_level₃ ε₁ ε₂ + (level₃ ε₁ ε₂ * (ε₁ * ε₂ : R) ^ 2) * three_mul_third (R := R)

omit [Algebra ℚ R] in
/-- If `D xᵢ = c xᵢ²` for a derivation `D`, then the evaluation of polynomials at `x` intertwines `c ∑ᵢ Xᵢ² ∂ᵢ` with
`D`. -/
theorem aeval_sqDeriv {N : ℕ} {x : Fin N → B} {D : Derivation R B B} {c : R} (hx : ∀ i, D (x i) = c • x i ^ 2)
    (f : MvPolynomial (Fin N) R) : MvPolynomial.aeval x (c • sqDeriv R N f) = D (MvPolynomial.aeval x f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    have h : sqDeriv R N (MvPolynomial.C a) = 0 := Finset.sum_eq_zero fun i _ => by rw [MvPolynomial.pderiv_C, mul_zero]
    rw [h, smul_zero, map_zero, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, Derivation.map_algebraMap]
  | add f g hf hg => rw [sqDeriv_add, smul_add, map_add, hf, hg, map_add, map_add]
  | mul_X f i hf =>
    rw [map_smul] at hf
    rw [sqDeriv_mul, sqDeriv_X, map_smul, map_add, map_mul, map_mul, map_mul, map_pow, MvPolynomial.aeval_X,
      Derivation.leibniz, hx, ← hf, smul_eq_mul, smul_eq_mul, mul_smul_comm, mul_smul_comm, ← smul_add, add_comm,
      mul_comm (x i)]

/-- For bosons with the constant values `J_i = -κyᵢ`, where `D yᵢ = -yᵢ²`, the mode `V₍₁₎` acts by `D`. -/
theorem isSpin3Symbol_toFock (ε₁ ε₂ : Rˣ) (N : ℕ) {y : Fin N → B} {D : Derivation R B B}
    (hy : ∀ i, D (y i) = -(y i) ^ 2) :
    IsSpin3Symbol (toFock ε₁ ε₂ N) (constantValue fun i => (-level₃ ε₁ ε₂ : R) • y i) D where
  symbolMap := symbolMap_constantValue _
  map_vac := constantValue_vac _
  map_spin3 v := by
    rw [constantValue_apply, constantValue_apply, symbol_spin3_prod]
    refine aeval_sqDeriv (fun i => ?_) _
    rw [Derivation.map_smul, hy, smul_pow, smul_neg, neg_smul, neg_neg, smul_smul]
    congr 1
    linear_combination (level₃ ε₁ ε₂ : R) * mul_level₃ ε₁ ε₂

/-! ### The corner algebras -/

variable (ε₁ ε₂ ε₃ : Rˣ) (h : (ε₁ : R) + ε₂ + ε₃ = 0) {N₁ N₂ N₃ : ℕ}

/-- The evaluation of the free-field realization of `Y_{N₁N₂N₃}` at constant currents `-κᵢ y`. -/
def cornerValue (y₁ : Fin N₁ → B) (y₂ : Fin N₂ → B) (y₃ : Fin N₃ → B) :
    MultiHeisenbergVOA R N₁ (level₃ ε₂ ε₃) ⊗[R] (MultiHeisenbergVOA R N₂ (level₃ ε₃ ε₁) ⊗[R]
      MultiHeisenbergVOA R N₃ (level₃ ε₁ ε₂)) →ₗ[R] B :=
  tensorSymbol (constantValue fun i => (-level₃ ε₂ ε₃ : R) • y₁ i)
    (tensorSymbol (constantValue fun i => (-level₃ ε₃ ε₁ : R) • y₂ i)
      (constantValue fun i => (-level₃ ε₁ ε₂ : R) • y₃ i))

/-- **The realization of `Y_{N₁N₂N₃}` at constant currents.** Let the bosons of the kind `i` have constant values
`-κᵢy`, where `κᵢ` is their level and `Dy = -y²`. Then the mode `V₍₁₎` of the field of spin three acts by `D`. -/
theorem isSpin3Symbol_corner {y₁ : Fin N₁ → B} {y₂ : Fin N₂ → B} {y₃ : Fin N₃ → B} {D : Derivation R B B}
    (hy₁ : ∀ i, D (y₁ i) = -(y₁ i) ^ 2) (hy₂ : ∀ i, D (y₂ i) = -(y₂ i) ^ 2) (hy₃ : ∀ i, D (y₃ i) = -(y₃ i) ^ 2) :
    IsSpin3Symbol (corner ε₁ ε₂ ε₃ h N₁ N₂ N₃) (cornerValue ε₁ ε₂ ε₃ y₁ y₂ y₃) D := by
  -- triality fixes the field of spin three
  have h₁ := (isSpin3Symbol_toFock ε₂ ε₃ N₁ hy₁).of_eq (toBosons₁_lowSpin ε₁ ε₂ ε₃ h N₁ 2)
  have h₂ := (isSpin3Symbol_toFock ε₃ ε₁ N₂ hy₂).of_eq (toBosons₂_lowSpin ε₁ ε₂ ε₃ h N₂ 2)
  have h₃ : IsSpin3Symbol (toBosons₃ ε₁ ε₂ N₃) _ D := isSpin3Symbol_toFock ε₁ ε₂ N₃ hy₃
  rw [corner_eq]
  exact h₁.tensor (h₂.tensor h₃)

/-- The value of the current: `ε₃ Φ(t₁) = ε₁ ∑ y₁ + ε₂ ∑ y₂ + ε₃ ∑ y₃`. -/
theorem cornerValue_tgen_one (y₁ : Fin N₁ → B) (y₂ : Fin N₂ → B) (y₃ : Fin N₃ → B) :
    (ε₃ : R) • cornerValue ε₁ ε₂ ε₃ y₁ y₂ y₃ (corner ε₁ ε₂ ε₃ h N₁ N₂ N₃ (tgen (ε₁ : R) ε₂ _ 1)) =
      (ε₁ : R) • ∑ i, y₁ i + (ε₂ : R) • ∑ i, y₂ i + (ε₃ : R) • ∑ i, y₃ i := by
  have h1 : corner ε₁ ε₂ ε₃ h N₁ N₂ N₃ (tgen (ε₁ : R) ε₂ _ 1) =
      (ε₁ * ε₂ : R) • corner ε₁ ε₂ ε₃ h N₁ N₂ N₃ (J (ε₁ : R) ε₂ _) := map_smul _ _ _
  unfold cornerValue
  rw [h1, corner_J, map_smul, map_add, map_add]
  simp only [tensorSymbol_tmul, constantValue_sum_J, constantValue_vac, one_mul, mul_one, ← Finset.smul_sum]
  match_scalars
  · linear_combination (-(ε₁ : R)) * mul_level₃ ε₂ ε₃
  · linear_combination (-(ε₂ : R)) * mul_level₃ ε₃ ε₁
  · linear_combination (-(ε₃ : R)) * mul_level₃ ε₁ ε₂

end Spin3Symbol

end W1Inf

end W1Infinity
