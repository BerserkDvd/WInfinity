module

public import Mathlib.Algebra.Polynomial.Derivation
public import W1Infinity.Boxes.Evaluation

import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The values of the states of plane partitions at aligned constant fields

The corner algebra `Y_{N₁N₂N₃}` is the image of `W_{1+∞}` in `N₁ + N₂ + N₃` free bosons of three kinds. Give every boson
of the kind `i`, whose level is `κᵢ`, the constant value `-κᵢy = εᵢy/σ₃`, with the same `y` for all bosons (*aligned
constants*). Then the generator `u_s` has the value `(ε₁ε₂)⁻¹ C(X/ε₃, s) yˢ` with `X = N₁ε₁ + N₂ε₂ + N₃ε₃`, where
`C(λ, s)` is the binomial coefficient. This is a polynomial in `X`. The *aligned value* `Ω(x)` of a state `x` of
`W_{1+∞}` is a polynomial in `X`, which is defined for every level: replace the generators in the ordered monomials by
these polynomials with `y = 1`, and their derivatives by zero (`alignedValue`).

* `alignedValue_eval`: for `X = N₁ε₁ + N₂ε₂ + N₃ε₃` the number `Ω(x)(X)` is the value of the realization of `Y_{N₁N₂N₃}`
  at the constants with `y = 1`. The aligned value does not depend on the level (`alignedValue_levelChange`).
* `symbolMap_alignedValue`: `Ω(x₍₋₁₎y) = Ω(x)Ω(y)`, `Ω(∂x) = 0` and `Ω(x₍₀₎y) = 0`.
* `alignedValue_modeJ`, `alignedValue_T`, `alignedValue_yangianE_two`: for the operators `e₀ = J₋₁`, `e₁ = ∂` and `e₂`
  of the affine Yangian one has `Ω(e₀x) = (X/σ₃)Ω(x)`, `Ω(e₁x) = 0`, and `Ω(e₂x) = -nΩ(x)` if `x` has the conformal
  weight `n`.
* `natDegree_alignedValue_le`, `coeff_one_alignedValue`: if `x` has the weight `n`, then the degree of `Ω(x)` is at most
  `n`, and the coefficient of `X` in `Ω(x)` is `(-1)ⁿ⁻¹/(nσ₃)` times the coefficient of the generator `u_n` in `x`.

Let `ε₁`, `ε₂` be linearly independent over `ℚ`. Then the vacuum module has a basis of states `v_π` that are labelled by
plane partitions `π` (`boxState`). Let `h_b` be the weight of the box `b`.

* `exists_alignedValue_boxState`: if `π` does not contain the box `(1,1,1)`, then `Ω(v_π) = c_π ∏_{b ∈ π} (X - h_b)`
  with a number `c_π`.
* `alignedValue_boxState_cuboid_ne_zero`: `c_π ≠ 0` if `π` is a rectangle, that is the set of all boxes `≤ b` for a box
  `b` with a coordinate `0`.
* `coeff_gen_boxState_cuboid_ne_zero`: in this case the coefficient of the generator `u_S`, `S = |π|`, in the state
  `v_π` is not zero.

## The proof

*Evaluations.* There are infinitely many numbers `h_b`, so it is enough to know the values of the polynomials `Ω(x)` at
these numbers. For every box `b = (N₁, N₂, N₃)` and every level there is a symbol map `S` with values in `K[X]`, such
that `S(x) = Ω(x)(h_b) Xⁿ` for `x` of weight `n`, and `S(V₍₁₎x) = -X² S(x)'` for the field `V` of spin three
(`exists_isAlignedEvaluation`). It is the evaluation of the realization of `Y_{N₁N₂N₃}` at the constants with `y = X`,
composed with the change of the level. In general the change of the level is not a homomorphism, but the coproduct
followed by the vacuum functional on the second factor. The vacuum functional is a symbol map, and therefore the
composition is one, too (`IsSpin3Symbol.comp_levelChange`).

*Zeros.* The realization of `Y_{N₁N₂N₃}` annihilates `v_π` if `π` contains the box `(N₁, N₂, N₃)` (`ker_corner`). So
`Ω(v_π)` vanishes at the numbers `h_b`, `b ∈ π`. If `(1,1,1) ∉ π`, these are `|π|` different numbers, and the degree of
`Ω(v_π)` is at most `|π|`.

*Adding boxes.* Suppose that `(1,1,1)` neither belongs to `π` nor can be added. Let `e_j v_π = ∑_b h_bʲ a_b v_{π+b}`,
with the sum over the boxes `b` that can be added, and `d_b = a_b c_{π+b}`. The values of `e₀v_π`, `e₁v_π`, `e₂v_π` give

`∑ d_b = c_π/σ₃`, `∑ d_b h_b = 0`, `∑ d_b h_b² = 0`, `∑ d_b h_b³ = c_π|π|` (`AlignedValue.exists_moments`).

Suppose that besides `b` at most three boxes can be added, with the weights `x₁`, `x₂`, `x₃`. Then it follows that
`d_b (h_b - x₁)(h_b - x₂)(h_b - x₃) = c_π(|π| - x₁x₂x₃/σ₃)`. So `c_π ≠ 0` implies `c_{π+b} ≠ 0`, provided that
`x₁x₂x₃ ≠ σ₃|π|` (`alignedValue_insertBox_ne_zero`).

*Rectangles.* Let `{i, j, k} = {1, 2, 3}`, and let `π` consist of `q` rows of `m` boxes and of `l < m` boxes in the next
row, that is of the boxes `peⱼ + reₖ` with `p < m`, `r < q` and those with `p < l`, `r = q`. Besides the next box
`leⱼ + qeₖ` one can add at most the boxes `eᵢ`, `meⱼ` and `(q+1)eₖ`. The product of their weights is `m(q+1)σ₃`, and
`|π| = mq + l` is different from `m(q+1)`. So one can add the boxes of a rectangle one by one, and `c_π ≠ 0` holds at
every step (`alignedValue_strip_ne_zero`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open Polynomial (X C)
open scoped Polynomial TensorProduct

/-! ### The aligned value -/

section Definition

variable {K : Type*} [Field K] [Algebra ℚ K] (ε₁ ε₂ ψ : K)

/-- The polynomial `(ε₁ε₂)⁻¹ C(X/ε₃, s+1)`, the value of the generator `u_{s+1}`. -/
def genValue (s : ℕ) : K[X] :=
  C ((ε₁ * ε₂)⁻¹ * ((s + 1).factorial : K)⁻¹) * ∏ i ∈ Finset.range (s + 1), (C (eps₃ ε₁ ε₂)⁻¹ * X - C (i : K))

/-- **The aligned value** of a state of the vacuum module: the linear map with `u_{s+1} ↦ (ε₁ε₂)⁻¹ C(X/ε₃, s+1)` that is
multiplicative on ordered monomials and vanishes on monomials that contain derivatives. For `X = N₁ε₁ + N₂ε₂ + N₃ε₃` it
is the value of the realization in `N₁ + N₂ + N₃` bosons at the constant currents `-κᵢ` (`alignedValue_eval`). -/
def alignedValue : W1Inf K ε₁ ε₂ ψ →ₗ[K] K[X] :=
  basis.constr K fun m => m.prod fun p k => (if p.2 = 0 then genValue ε₁ ε₂ p.1 else 0) ^ k

variable {ε₁ ε₂ ψ}

/-- The value of an ordered monomial is the product of the values of its letters. -/
theorem alignedValue_basis (m : WMonomial) : alignedValue ε₁ ε₂ ψ (basis m) =
    m.prod fun p k => (if p.2 = 0 then genValue ε₁ ε₂ p.1 else 0) ^ k := Module.Basis.constr_basis _ _ _ _

/-- The value of the vacuum is `1`. -/
theorem alignedValue_vac : alignedValue ε₁ ε₂ ψ (vac (𝕜 := K)) = 1 := by
  rw [vac_eq_basis, alignedValue_basis, Finsupp.prod_zero_index]

/-- The value of the generator `u_{s+1}` is `(ε₁ε₂)⁻¹ C(X/ε₃, s+1)`. -/
theorem alignedValue_gen (s : ℕ) : alignedValue ε₁ ε₂ ψ (gen ε₁ ε₂ ψ s) = genValue ε₁ ε₂ s := by
  rw [gen_eq_basis, alignedValue_basis, ← prod_map_wMonList, wMonList_single_one, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, ite_eq_left rfl]

/-- The degree of the value is at most the conformal weight. -/
theorem natDegree_alignedValue_le {n : ℕ} {x : W1Inf K ε₁ ε₂ ψ} (hx : x ∈ wt K ε₁ ε₂ ψ n) :
    (alignedValue ε₁ ε₂ ψ x).natDegree ≤ n := by
  have hg : ∀ s, (genValue ε₁ ε₂ s).natDegree ≤ s + 1 := fun s => by
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => by compute_degree).trans_eq ?_
    rw [Finset.card_range, smul_eq_mul, mul_one]
  refine wt_induction (p := fun x => (alignedValue ε₁ ε₂ ψ x).natDegree ≤ n) ?_ (fun x y hx hy => ?_) (fun c x hx => ?_)
    (fun m hm => ?_) hx
  · rw [map_zero, Polynomial.natDegree_zero]
    exact Nat.zero_le n
  · rw [map_add]
    exact Polynomial.natDegree_add_le_of_degree_le hx hy
  · rw [map_smul]
    exact (Polynomial.natDegree_smul_le c _).trans hx
  · obtain rfl : wMonWeight m = n := by exact_mod_cast hm
    rw [alignedValue_basis]
    refine (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    refine Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ ?_)
    split
    · exact (hg _).trans (by omega)
    · rw [Polynomial.natDegree_zero]
      exact Nat.zero_le _

/-- The linear term of `(ε₁ε₂)⁻¹ C(X/ε₃, s+1)` is `(-1)ˢ/((s+1)σ₃)`. -/
theorem coeff_one_genValue (s : ℕ) :
    (genValue ε₁ ε₂ s).coeff 1 = (-1) ^ s * ((s + 1 : K) * sigma₃ ε₁ ε₂)⁻¹ := by
  have _ : CharZero K := algebraRat.charZero K
  have hs : (s.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero s
  have h : ∏ i ∈ Finset.range s, -((i : K) + 1) = (-1) ^ s * s.factorial := by
    rw [Finset.prod_neg, Finset.card_range, ← Finset.prod_range_add_one_eq_factorial]
    push_cast
    rfl
  -- the factor with `i = 0` is `X/ε₃`
  rw [genValue, Finset.prod_range_succ', Nat.cast_zero, map_zero, sub_zero, ← mul_assoc, ← mul_assoc,
    Polynomial.coeff_mul_X (n := 0), Polynomial.coeff_mul_C, Polynomial.coeff_C_mul, Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_zero, zero_sub,
    Nat.cast_succ, h]
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, sigma₃]
  field_simp

/-- **The linear term** of the value of a state of weight `s + 1` is the coefficient of the generator `u_{s+1}`, up to
the factor `(-1)ˢ/((s+1)σ₃)`. -/
theorem coeff_one_alignedValue {s : ℕ} {x : W1Inf K ε₁ ε₂ ψ} (hx : x ∈ wt K ε₁ ε₂ ψ (s + 1)) :
    (alignedValue ε₁ ε₂ ψ x).coeff 1 =
      (-1) ^ s * ((s + 1 : K) * sigma₃ ε₁ ε₂)⁻¹ * x.coeff (Finsupp.single (s, 0) 1) := by
  refine wt_induction (p := fun x => (alignedValue ε₁ ε₂ ψ x).coeff 1 =
    (-1) ^ s * ((s + 1 : K) * sigma₃ ε₁ ε₂)⁻¹ * x.coeff (Finsupp.single (s, 0) 1)) ?_ (fun x y hx hy => ?_)
    (fun c x hx => ?_) (fun m hm => ?_) hx
  · simp
  · rw [map_add, Polynomial.coeff_add, hx, hy, coeff_add, Finsupp.add_apply, mul_add]
  · rw [map_smul, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, hx, coeff_smul, Finsupp.smul_apply, smul_eq_mul,
      mul_left_comm]
  · have hm' : wMonWeight m = s + 1 := by exact_mod_cast hm
    by_cases h : m (s, 0) = 0
    · -- the constant terms of all letters are zero, so a product of two or more letters has no linear term
      let f : ℕ × ℕ → K[X] := fun p => if p.2 = 0 then genValue ε₁ ε₂ p.1 else 0
      have h0 : ∀ p, (f p).coeff 0 = 0 := fun p => by
        simp only [f]
        split
        · rw [Polynomial.coeff_zero_eq_eval_zero, genValue, Finset.prod_range_succ']
          simp
        · exact Polynomial.coeff_zero 0
      have hs : m ≠ Finsupp.single (s, 0) 1 := fun e => by simp [e] at h
      have h1 : ((wMonList m).map fun p => p.1 + p.2 + 1).sum = s + 1 := (sum_map_wMonList m _).trans hm'
      rw [coeff_basis, Finsupp.single_eq_of_ne hs.symm, mul_zero, alignedValue_basis, ← prod_map_wMonList]
      change ((wMonList m).map f).prod.coeff 1 = 0
      rcases hl : wMonList m with _ | ⟨p, _ | ⟨q, l⟩⟩
      · simp [Polynomial.coeff_one]
      · have h2 : p.2 ≠ 0 := fun h2 => by
          rw [← count_wMonList, hl, show p = (s, 0) by ext <;> simp_all] at h
          simp at h
        simp [f, h2]
      · rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, Polynomial.mul_coeff_one,
          Polynomial.mul_coeff_zero, h0, h0, zero_mul, zero_mul, mul_zero, add_zero]
    · rw [eq_single_of_weight hm' h, ← gen_eq_basis, alignedValue_gen, coeff_one_genValue, gen_eq_basis, coeff_basis,
        Finsupp.single_eq_same, mul_one]

end Definition

/-! ### Symbol maps on the vacuum module -/

section SymbolMaps

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ : R} {B : Type*} [CommRing B] [Algebra R B]
  {D : Derivation R B B}

/-- A symbol map on `W_{1+∞}` with the value `1` on the vacuum is determined by its values on the generators: the value
of an ordered monomial is the product of the values of its letters, and derivatives have the value zero. -/
theorem symbolMap_basis {S : W1Inf R ε₁ ε₂ ψ →ₗ[R] B} (hS : SymbolMap S) (h1 : S (vac (𝕜 := R)) = 1) (m : WMonomial) :
    S (basis m) = m.prod fun p k => (if p.2 = 0 then S (gen ε₁ ε₂ ψ p.1) else 0) ^ k := by
  have hT : ∀ (r : ℕ) (x : W1Inf R ε₁ ε₂ ψ), S ((T (𝕜 := R))^[r] x) = if r = 0 then S x else 0 := fun r x => by
    cases r with
    | zero => rfl
    | succ r => rw [Function.iterate_succ_apply', hS.map_T, ite_eq_right (Nat.succ_ne_zero r)]
  rw [← prod_map_wMonList, basis_eq_derivWord]
  generalize wMonList m = l
  induction l with
  | nil => rw [derivWord_nil, h1, List.map_nil, List.prod_nil]
  | cons p l ih => rw [derivWord_cons, hS.map_mul, hT, ih, List.map_cons, List.prod_cons]

/-- Let `φ : W_{1+∞} → A` be a homomorphism and `Φ : A → B` a symbol map such that `V₍₁₎` acts by the derivation `D`.
Then `Φ ∘ φ` is a symbol map on `W_{1+∞}` with the same property. -/
theorem IsSpin3Symbol.comp_hom {A : Type*} [AddCommGroup A] [Module R A] [VertexAlgebra R A]
    {φ : VertexAlgHom R (W1Inf R ε₁ ε₂ ψ) A} {Φ : A →ₗ[R] B} (h : IsSpin3Symbol φ Φ D) :
    IsSpin3Symbol (VertexAlgHom.id (𝕜 := R) _) (Φ ∘ₗ φ.toLinearMap) D where
  symbolMap := h.symbolMap.comp φ
  map_vac := (congrArg Φ φ.map_vac).trans h.map_vac
  map_spin3 v := (congrArg Φ (φ.map_prod 1 _ v)).trans (h.map_spin3 (φ v))

variable (ε₁ ε₂ ψ D) in
/-- The vacuum functional `ω`, with values in `B`, is a symbol map such that `V₍₁₎` acts by any derivation `D` of `B`.
For `V₍₁₎` raises the weight, so `ω(V₍₁₎x) = 0`, and `D` vanishes on the scalars. -/
theorem isSpin3Symbol_vacCoeff : IsSpin3Symbol (VertexAlgHom.id (𝕜 := R) (W1Inf R ε₁ ε₂ ψ))
    (Algebra.linearMap R B ∘ₗ vacCoeff R ε₁ ε₂ ψ) D where
  symbolMap := (symbolMap_vacCoeff ε₁ ε₂ ψ).algHom_comp (Algebra.ofId R B)
  map_vac := by rw [LinearMap.comp_apply, vacCoeff_vac]; exact map_one (algebraMap R B)
  map_spin3 v := by
    have h : vacCoeff R ε₁ ε₂ ψ (prod (𝕜 := R) 1 (spin3 ε₁ ε₂ ψ) v) = 0 := by
      induction v using homogeneous_induction with
      | h0 => rw [map_zero, map_zero]
      | hadd x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
      | hhom d x hx => exact vacCoeff_of_wt (by omega) (prod_mem_wt (spin3_mem_wt ε₁ ε₂ ψ) hx 1)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hom_id_apply, h, map_zero]
    exact (D.map_algebraMap _).symm

/-- **The change of the level.** Let `S` be a symbol map on `W_{1+∞}` of level `ψ` such that `V₍₁₎` acts by the
derivation `D`. Then its composition with the change of the level from `ψ + χ` to `ψ` is a symbol map with the same
property, although for `χ ≠ 0` the change of the level is not a homomorphism of vertex algebras. It is the coproduct,
followed by the vacuum functional `ω` on the second factor, and `S ⊗ ω` has this property on the tensor product. -/
theorem IsSpin3Symbol.comp_levelChange {S : W1Inf R ε₁ ε₂ ψ →ₗ[R] B}
    (h : IsSpin3Symbol (VertexAlgHom.id (𝕜 := R) _) S D) (χ : R) :
    IsSpin3Symbol (VertexAlgHom.id (𝕜 := R) _) (S ∘ₗ levelChange ε₁ ε₂ ψ χ) D := by
  have key : ∀ z : W1Inf R ε₁ ε₂ ψ ⊗[R] W1Inf R ε₁ ε₂ χ, S (projectLeft ε₁ ε₂ ψ χ z) =
      tensorSymbol S (Algebra.linearMap R B ∘ₗ vacCoeff R ε₁ ε₂ χ)
        (tensorHom (VertexAlgHom.id (𝕜 := R) _) (VertexAlgHom.id (𝕜 := R) _) z) := fun z => by
    induction z using TensorProduct.inductionOn with
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | tmul x y =>
      rw [projectLeft_tmul, map_smul, tensorHom_tmul, Algebra.smul_def, mul_comm]
      rfl
  convert (h.tensor (isSpin3Symbol_vacCoeff ε₁ ε₂ χ D)).comp_hom using 1
  exact LinearMap.ext fun x => key (coprod ε₁ ε₂ ψ χ x)

end SymbolMaps

/-! ### Aligned evaluations -/

section Evaluation

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ : K}

/-- The derivation `-X² d/dX` of `K[X]`. -/
def alignedDerivation (K : Type*) [Field K] : Derivation K K[X] K[X] := Polynomial.mkDerivation K (-X ^ 2)

/-- An *aligned evaluation* at a number `h ∈ K` is a symbol map `S : W_{1+∞} → K[X]` with `S(|0⟩) = 1`, `S(J) = (h/σ₃)X`
and `S(V₍₁₎x) = -X² S(x)'`. For `ε₁, ε₂ ≠ 0` these properties determine `S` (`IsAlignedEvaluation.map_of_mem_wt`). -/
structure IsAlignedEvaluation (h : K) (S : W1Inf K ε₁ ε₂ ψ →ₗ[K] K[X]) : Prop where
  /-- `S` is a symbol map with `S(|0⟩) = 1`, and `V₍₁₎` acts by the derivation `-X² d/dX`. -/
  isSpin3Symbol : IsSpin3Symbol (VertexAlgHom.id (𝕜 := K) _) S (alignedDerivation K)
  /-- The value of the current. -/
  map_J : S (J ε₁ ε₂ ψ) = C ((sigma₃ ε₁ ε₂)⁻¹ * h) * X

namespace AlignedValue

omit [Algebra ℚ K] in
/-- The derivation maps `X` to `-X²`. -/
theorem alignedDerivation_X : alignedDerivation K X = -X ^ 2 := Polynomial.mkDerivation_X K _

omit [Algebra ℚ K] in
/-- The derivation maps `cXⁿ` to `-ncXⁿ⁺¹`. -/
theorem alignedDerivation_C_mul_X_pow (c : K) (n : ℕ) :
    alignedDerivation K (C c * X ^ n) = C (-(n * c)) * X ^ (n + 1) := by
  rw [Derivation.leibniz, Polynomial.derivation_C, smul_zero, add_zero, Derivation.leibniz_pow, alignedDerivation_X]
  cases n with
  | zero => simp
  | succ n =>
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, map_neg, map_mul, map_natCast]
    ring

omit [Algebra ℚ K] in
/-- The values of the polynomials `(ε₁ε₂)⁻¹ C(X/ε₃, s+1)`. -/
theorem eval_genValue (h : K) (s : ℕ) : (genValue ε₁ ε₂ s).eval h =
    (ε₁ * ε₂)⁻¹ * ((s + 1).factorial : K)⁻¹ * ∏ i ∈ Finset.range (s + 1), ((eps₃ ε₁ ε₂)⁻¹ * h - i) := by
  simp [genValue, Polynomial.eval_prod]

/-- The recursion `(s+2) C(λ, s+2) = (λ - (s+1)) C(λ, s+1)` for `λ = h/ε₃`. -/
theorem eval_genValue_succ (h : K) (s : ℕ) : ((s : K) + 2) * (genValue ε₁ ε₂ (s + 1)).eval h =
    ((eps₃ ε₁ ε₂)⁻¹ * h - (s + 1)) * (genValue ε₁ ε₂ s).eval h := by
  have _ : CharZero K := algebraRat.charZero K
  have hs : (s : K) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (s + 1)
  have e : (((s + 1 + 1).factorial : ℕ) : K)⁻¹ = ((s : K) + 2)⁻¹ * (((s + 1).factorial : ℕ) : K)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
    push_cast
    ring
  rw [eval_genValue, eval_genValue, Finset.prod_range_succ _ (s + 1), e, Nat.cast_succ]
  field_simp

end AlignedValue

open AlignedValue

variable {h : K} {S : W1Inf K ε₁ ε₂ ψ →ₗ[K] K[X]}

/-- **The values of the generators.** The recursion for the values of the Miura fields `t_s = ε₁ε₂u_s` gives
`S(u_{s+1}) = (ε₁ε₂)⁻¹ C(h/ε₃, s+1) Xˢ⁺¹`. -/
theorem IsAlignedEvaluation.map_gen (hS : IsAlignedEvaluation h S) (h₁ : ε₁ ≠ 0) (h₂ : ε₂ ≠ 0) (s : ℕ) :
    S (gen ε₁ ε₂ ψ s) = C ((genValue ε₁ ε₂ s).eval h) * X ^ (s + 1) := by
  have _ : CharZero K := algebraRat.charZero K
  have h0 : ε₁ * ε₂ ≠ 0 := mul_ne_zero h₁ h₂
  have ht : ∀ s, S (tgen ε₁ ε₂ ψ (s + 1)) = (ε₁ * ε₂) • S (gen ε₁ ε₂ ψ s) := fun s => map_smul S _ _
  induction s with
  | zero =>
    have e : (genValue ε₁ ε₂ 0).eval h = (sigma₃ ε₁ ε₂)⁻¹ * h := by
      rw [eval_genValue, sigma₃, mul_inv (ε₁ * ε₂)]
      simp [mul_assoc]
    rw [hS.map_J, e, zero_add, pow_one]
  | succ s ih =>
    have hs : (s : K[X]) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (s + 1)
    have h1 : (ε₁ * ε₂) • S (J ε₁ ε₂ ψ) = C ((eps₃ ε₁ ε₂)⁻¹ * h) * X := by
      rw [hS.map_J, Polynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul, sigma₃, mul_inv, ← mul_assoc,
        mul_inv_cancel_left₀ h0]
    have h2 := hS.isSpin3Symbol.map_tgen_succ (s + 1)
    have h3 := congrArg C (eval_genValue_succ (ε₁ := ε₁) (ε₂ := ε₂) h s)
    simp only [hom_id_apply, ht, h1, ih, Derivation.map_smul, alignedDerivation_C_mul_X_pow] at h2
    refine mul_left_cancel₀ hs (smul_right_injective _ h0 ?_)
    simp only [Polynomial.smul_eq_C_mul, map_mul, map_neg, map_sub, map_add, map_natCast, map_ofNat, map_one] at h2 h3 ⊢
    push_cast at h2
    linear_combination h2 - C ε₁ * C ε₂ * X ^ (s + 2) * h3

/-- **An aligned evaluation at `h` is given by the values of the polynomials `Ω(x)` at `h`**: for a state `x` of weight
`n` one has `S(x) = Ω(x)(h) Xⁿ`. -/
theorem IsAlignedEvaluation.map_of_mem_wt (hS : IsAlignedEvaluation h S) (h₁ : ε₁ ≠ 0) (h₂ : ε₂ ≠ 0) {n : ℕ}
    {x : W1Inf K ε₁ ε₂ ψ} (hx : x ∈ wt K ε₁ ε₂ ψ n) : S x = C ((alignedValue ε₁ ε₂ ψ x).eval h) * X ^ n := by
  refine wt_induction (p := fun x => S x = C ((alignedValue ε₁ ε₂ ψ x).eval h) * X ^ n) ?_ (fun x y hx hy => ?_)
    (fun c x hx => ?_) (fun m hm => ?_) hx
  · simp
  · rw [map_add, map_add, hx, hy, Polynomial.eval_add, map_add, add_mul]
  · rw [map_smul, map_smul, hx, Polynomial.eval_smul, smul_eq_mul, map_mul, mul_assoc, Polynomial.smul_eq_C_mul]
  · obtain rfl : wMonWeight m = n := by exact_mod_cast hm
    rw [symbolMap_basis hS.isSpin3Symbol.symbolMap hS.isSpin3Symbol.map_vac, alignedValue_basis, wMonWeight,
      Finsupp.sum, Finsupp.prod, Finsupp.prod, Polynomial.eval_prod, map_prod, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    by_cases hr : p.2 = 0
    · rw [ite_eq_left hr, ite_eq_left hr, hS.map_gen h₁ h₂, hr, add_zero, Polynomial.eval_pow, map_pow, mul_pow,
        ← pow_mul, mul_comm (p.1 + 1)]
    · rw [ite_eq_right hr, ite_eq_right hr, zero_pow (Finsupp.mem_support_iff.mp hp), Polynomial.eval_zero, map_zero,
        zero_mul]

/-- For an aligned evaluation at `h` and all states `x` one has `S(x)(1) = Ω(x)(h)`. -/
theorem IsAlignedEvaluation.eval_one (hS : IsAlignedEvaluation h S) (h₁ : ε₁ ≠ 0) (h₂ : ε₂ ≠ 0) (x : W1Inf K ε₁ ε₂ ψ) :
    (S x).eval 1 = (alignedValue ε₁ ε₂ ψ x).eval h := by
  induction x using homogeneous_induction with
  | h0 => simp
  | hadd x y hx hy => rw [map_add, map_add, Polynomial.eval_add, Polynomial.eval_add, hx, hy]
  | hhom d x hx => simp [hS.map_of_mem_wt h₁ h₂ hx]

/-- The composition of an aligned evaluation with the change of the level is an aligned evaluation at the same number.
-/
theorem IsAlignedEvaluation.comp_levelChange (hS : IsAlignedEvaluation h S) (χ : K) :
    IsAlignedEvaluation h (S ∘ₗ levelChange ε₁ ε₂ ψ χ) where
  isSpin3Symbol := hS.isSpin3Symbol.comp_levelChange χ
  map_J := by
    -- the change of the level commutes with `J₋₁`, and `J = J₋₁|0⟩`
    have hJ := levelChange_modeJ ε₁ ε₂ ψ χ (vac (𝕜 := K))
    rw [levelChange_vac] at hJ
    exact (congrArg S ((congrArg _ (prod_neg_one_vac _).symm).trans (hJ.trans (prod_neg_one_vac _)))).trans hS.map_J

end Evaluation

/-! ### The corner algebras -/

section Corner

open AlignedValue

variable {K : Type*} [Field K] [Algebra ℚ K] (ε₁ ε₂ ε₃ : Kˣ) (h : (ε₁ : K) + ε₂ + ε₃ = 0) (N₁ N₂ N₃ : ℕ)

/-- The realization of `Y_{N₁N₂N₃}` in bosons of the three kinds, followed by the evaluation at the constant currents
`-κᵢX`, is an aligned evaluation at the number `N₁ε₁ + N₂ε₂ + N₃ε₃`. -/
theorem isAlignedEvaluation_corner : IsAlignedEvaluation (boxWeight (ε₁ : K) ε₂ ![N₁, N₂, N₃])
    (cornerValue ε₁ ε₂ ε₃ (fun _ => (X : K[X])) (fun _ => X) (fun _ => X) ∘ₗ
      (corner ε₁ ε₂ ε₃ h N₁ N₂ N₃).toLinearMap) where
  isSpin3Symbol := (isSpin3Symbol_corner ε₁ ε₂ ε₃ h (fun _ => alignedDerivation_X) (fun _ => alignedDerivation_X)
    fun _ => alignedDerivation_X).comp_hom
  map_J := by
    have h₃ : eps₃ (ε₁ : K) ε₂ = ε₃ := by rw [eps₃]; linear_combination -h
    have hσ : sigma₃ (ε₁ : K) ε₂ = ε₃ * (ε₁ * ε₂) := by rw [sigma₃, h₃, mul_comm]
    have h0 : sigma₃ (ε₁ : K) ε₂ ≠ 0 := hσ ▸ mul_ne_zero ε₃.ne_zero (mul_ne_zero ε₁.ne_zero ε₂.ne_zero)
    have h1 := cornerValue_tgen_one ε₁ ε₂ ε₃ h (N₁ := N₁) (N₂ := N₂) (N₃ := N₃) (fun _ => (X : K[X])) (fun _ => X)
      fun _ => X
    have h2 : tgen (ε₁ : K) ε₂ (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃) 1 = ((ε₁ : K) * ε₂) • J (ε₁ : K) ε₂ _ := rfl
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, h2, map_smul, smul_smul, ← hσ] at h1
    rw [LinearMap.comp_apply, map_mul, mul_assoc, ← Polynomial.smul_eq_C_mul, eq_inv_smul_iff₀ h0]
    refine h1.trans ?_
    simp only [boxWeight, h₃, Polynomial.smul_eq_C_mul, nsmul_eq_mul, map_add, map_mul, map_natCast, Matrix.cons_val]
    ring

omit [Algebra ℚ K] in
/-- The evaluation at constant currents is compatible with homomorphisms of algebras. -/
theorem AlignedValue.map_cornerValue {B B' : Type*} [CommRing B] [Algebra K B] [CommRing B'] [Algebra K B']
    (f : B →ₐ[K] B') (y₁ : Fin N₁ → B) (y₂ : Fin N₂ → B) (y₃ : Fin N₃ → B) (v) :
    f (cornerValue ε₁ ε₂ ε₃ y₁ y₂ y₃ v) = cornerValue ε₁ ε₂ ε₃ (f ∘ y₁) (f ∘ y₂) (f ∘ y₃) v := by
  have h1 : ∀ {N : ℕ} {κ : K} (c : K) (y : Fin N → B) (v : MultiHeisenbergVOA K N κ),
      f (constantValue (fun i => c • y i) v) = constantValue (fun i => c • (f ∘ y) i) v := fun c y v => by
    refine (MvPolynomial.comp_aeval_apply _ f (symbol v)).trans ?_
    simp only [map_smul]
    rfl
  induction v using TensorProduct.inductionOn with
  | add v w hv hw => rw [map_add, map_add, map_add, hv, hw]
  | tmul x v =>
    refine (map_mul f _ _).trans (congrArg₂ (· * ·) (h1 _ _ _) ?_)
    induction v using TensorProduct.inductionOn with
    | add v w hv hw => rw [map_add, map_add, map_add, hv, hw]
    | tmul y z => exact (map_mul f _ _).trans (congrArg₂ (· * ·) (h1 _ _ _) (h1 _ _ _))

/-- **The meaning of the aligned value**: for `X = N₁ε₁ + N₂ε₂ + N₃ε₃` it is the value of the realization of
`Y_{N₁N₂N₃}` in bosons at the constant currents `-κᵢ`. -/
theorem alignedValue_eval (x : W1Inf K (ε₁ : K) ε₂ (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃)) :
    (alignedValue (ε₁ : K) ε₂ _ x).eval (boxWeight (ε₁ : K) ε₂ ![N₁, N₂, N₃]) =
      cornerValue ε₁ ε₂ ε₃ (fun _ => (1 : K)) (fun _ => 1) (fun _ => 1) (corner ε₁ ε₂ ε₃ h N₁ N₂ N₃ x) := by
  rw [← (isAlignedEvaluation_corner ε₁ ε₂ ε₃ h N₁ N₂ N₃).eval_one ε₁.ne_zero ε₂.ne_zero, ← Polynomial.coe_aeval_eq_eval]
  refine (map_cornerValue ε₁ ε₂ ε₃ N₁ N₂ N₃ (Polynomial.aeval (1 : K)) _ _ _ _).trans ?_
  simp only [Function.comp_def, Polynomial.aeval_X]
  rfl

end Corner

/-! ### The properties of the aligned value -/

section Properties

open AlignedValue

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ : K}

/-- **Evaluations at the weights of the boxes.** For every level `ψ` and every box `b` there is an aligned evaluation at
`h_b`: the evaluation of the corner algebra of the box `b`, composed with a change of the level. If `ε₁`, `ε₂` are
linearly independent over `ℚ`, it vanishes on the states of the plane partitions that contain `b`, because the
realization of the corner algebra annihilates these states. -/
theorem exists_isAlignedEvaluation (h₁ : ε₁ ≠ 0) (h₂ : ε₂ ≠ 0) (h₃ : eps₃ ε₁ ε₂ ≠ 0) (ψ : K) (b : Box) :
    ∃ S : W1Inf K ε₁ ε₂ ψ →ₗ[K] K[X], IsAlignedEvaluation (boxWeight ε₁ ε₂ b) S ∧
      ∀ (hε : LinearIndependent ℚ ![ε₁, ε₂]) (π : PlanePartition), b ∈ π.boxes → S (boxState hε ψ π) = 0 := by
  lift ε₁ to Kˣ using h₁.isUnit
  lift ε₂ to Kˣ using h₂.isUnit
  obtain ⟨ε₃, h₃⟩ : ∃ ε₃ : Kˣ, (ε₃ : K) = eps₃ (ε₁ : K) ε₂ := ⟨Units.mk0 _ h₃, rfl⟩
  have h : (ε₁ : K) + ε₂ + ε₃ = 0 := by rw [h₃, eps₃]; ring
  obtain ⟨χ, rfl⟩ : ∃ χ, ψ = cornerLevel ε₁ ε₂ ε₃ (b 0) (b 1) (b 2) + χ := ⟨_, (add_sub_cancel _ ψ).symm⟩
  have hb : ![b 0, b 1, b 2] = b := funext fun i => by fin_cases i <;> rfl
  have hS := (isAlignedEvaluation_corner ε₁ ε₂ ε₃ h (b 0) (b 1) (b 2)).comp_levelChange χ
  rw [hb] at hS
  refine ⟨_, hS, fun hε π hπ => ?_⟩
  have h0 : boxState hε (cornerLevel ε₁ ε₂ ε₃ (b 0) (b 1) (b 2)) π ∈
      LinearMap.ker (corner ε₁ ε₂ ε₃ h (b 0) (b 1) (b 2)).toLinearMap := by
    rw [ker_corner ε₁ ε₂ ε₃ h hε, boxState_mem_boxIdeal, hb]
    exact hπ
  -- the change of the level maps the state of `π` to the state of `π`
  rw [LinearMap.comp_apply, LinearMap.comp_apply, map_boxState hε (levelChange_vac _ _ _ χ)
    (levelChange_yangianE _ _ _ χ), LinearMap.mem_ker.mp h0, map_zero]

/-- A polynomial is determined by its values at the weights of the boxes, because there are infinitely many. -/
theorem AlignedValue.eq_of_eval_boxWeight (h₁ : ε₁ ≠ 0) (ε₂ : K) {p q : K[X]}
    (h : ∀ b : Box, p.eval (boxWeight ε₁ ε₂ b) = q.eval (boxWeight ε₁ ε₂ b)) : p = q := by
  have _ : CharZero K := algebraRat.charZero K
  refine Polynomial.eq_of_infinite_eval_eq p q ((Set.infinite_range_of_injective
    (f := fun n : ℕ => boxWeight ε₁ ε₂ (Pi.single 0 n)) fun m n hmn => ?_).mono ?_)
  · simpa [boxWeight, h₁] using hmn
  · rintro _ ⟨n, rfl⟩
    exact h _

/-- **The aligned value does not depend on the level**: it is preserved by the change of the level. -/
theorem alignedValue_levelChange (h₁ : ε₁ ≠ 0) (h₂ : ε₂ ≠ 0) (h₃ : eps₃ ε₁ ε₂ ≠ 0) (χ : K)
    (x : W1Inf K ε₁ ε₂ (ψ + χ)) :
    alignedValue ε₁ ε₂ ψ (levelChange ε₁ ε₂ ψ χ x) = alignedValue ε₁ ε₂ (ψ + χ) x := by
  refine eq_of_eval_boxWeight h₁ ε₂ fun b => ?_
  obtain ⟨S, hS, _⟩ := exists_isAlignedEvaluation h₁ h₂ h₃ ψ b
  rw [← hS.eval_one h₁ h₂, ← (hS.comp_levelChange χ).eval_one h₁ h₂, LinearMap.comp_apply]

/-- **The aligned value is a symbol map**: `Ω(x₍₋₁₎y) = Ω(x)Ω(y)`, `Ω(∂x) = 0` and `Ω(x₍₀₎y) = 0`. -/
theorem symbolMap_alignedValue (h₁ : ε₁ ≠ 0) (h₂ : ε₂ ≠ 0) (h₃ : eps₃ ε₁ ε₂ ≠ 0) :
    SymbolMap (alignedValue ε₁ ε₂ ψ) := by
  have key : ∀ b : Box, ∃ S : W1Inf K ε₁ ε₂ ψ →ₗ[K] K[X], SymbolMap S ∧
      ∀ x, (alignedValue ε₁ ε₂ ψ x).eval (boxWeight ε₁ ε₂ b) = (S x).eval 1 := fun b => by
    obtain ⟨S, hS, _⟩ := exists_isAlignedEvaluation h₁ h₂ h₃ ψ b
    exact ⟨S, hS.isSpin3Symbol.symbolMap, fun x => (hS.eval_one h₁ h₂ x).symm⟩
  refine ⟨fun x => eq_of_eval_boxWeight h₁ ε₂ fun b => ?_, fun x y => eq_of_eval_boxWeight h₁ ε₂ fun b => ?_,
    fun x y => eq_of_eval_boxWeight h₁ ε₂ fun b => ?_⟩
  all_goals obtain ⟨S, hS, h⟩ := key b
  · rw [h, hS.map_T, Polynomial.eval_zero, Polynomial.eval_zero]
  · rw [h, hS.map_mul, Polynomial.eval_mul, Polynomial.eval_mul, h, h]
  · rw [h, hS.map_zero_prod, Polynomial.eval_zero, Polynomial.eval_zero]

/-- The mode `V₍₁₎` of the field of spin three multiplies the value of a state of weight `n` by `-n`. -/
theorem alignedValue_spin3 (h₁ : ε₁ ≠ 0) (h₂ : ε₂ ≠ 0) (h₃ : eps₃ ε₁ ε₂ ≠ 0) {n : ℕ} {x : W1Inf K ε₁ ε₂ ψ}
    (hx : x ∈ wt K ε₁ ε₂ ψ n) : alignedValue ε₁ ε₂ ψ (prod (𝕜 := K) 1 (spin3 ε₁ ε₂ ψ) x) =
      -(n : K[X]) * alignedValue ε₁ ε₂ ψ x := by
  refine eq_of_eval_boxWeight h₁ ε₂ fun b => ?_
  obtain ⟨S, hS, _⟩ := exists_isAlignedEvaluation h₁ h₂ h₃ ψ b
  have hx' : prod (𝕜 := K) 1 (spin3 ε₁ ε₂ ψ) x ∈ wt K ε₁ ε₂ ψ (n + 1 : ℕ) := by
    have h := prod_mem_wt (spin3_mem_wt ε₁ ε₂ ψ) hx 1
    rwa [show (3 : ℤ) + n - 1 - 1 = (n + 1 : ℕ) by push_cast; ring] at h
  -- the derivation `-X² d/dX` maps `cXⁿ` to `-ncXⁿ⁺¹`
  have h := hS.isSpin3Symbol.map_spin3 x
  rw [hom_id_apply, hS.map_of_mem_wt h₁ h₂ hx', hS.map_of_mem_wt h₁ h₂ hx, alignedDerivation_C_mul_X_pow] at h
  rw [Polynomial.C_injective (mul_right_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) h), Polynomial.eval_mul,
    Polynomial.eval_neg, Polynomial.eval_natCast, neg_mul]

/-- The product with the current: `Ω(J₍₋₁₎x) = (X/σ₃)Ω(x)`. -/
theorem alignedValue_modeJ (h₁ : ε₁ ≠ 0) (h₂ : ε₂ ≠ 0) (h₃ : eps₃ ε₁ ε₂ ≠ 0) (x : W1Inf K ε₁ ε₂ ψ) :
    alignedValue ε₁ ε₂ ψ (prod (𝕜 := K) (-1) (J ε₁ ε₂ ψ) x) =
      C (sigma₃ ε₁ ε₂)⁻¹ * X * alignedValue ε₁ ε₂ ψ x := by
  have h : alignedValue ε₁ ε₂ ψ (J ε₁ ε₂ ψ) = C (sigma₃ ε₁ ε₂)⁻¹ * X := by
    rw [alignedValue_gen, genValue, zero_add, Finset.prod_range_one, Nat.factorial_one, Nat.cast_one, inv_one, mul_one,
      Nat.cast_zero, map_zero, sub_zero, ← mul_assoc, ← map_mul, ← mul_inv, sigma₃]
  rw [(symbolMap_alignedValue h₁ h₂ h₃).map_mul, h]

/-- Derivatives have the value zero: `Ω(∂x) = 0`. -/
theorem alignedValue_T (h₁ : ε₁ ≠ 0) (h₂ : ε₂ ≠ 0) (h₃ : eps₃ ε₁ ε₂ ≠ 0) (x : W1Inf K ε₁ ε₂ ψ) :
    alignedValue ε₁ ε₂ ψ (T (𝕜 := K) x) = 0 := (symbolMap_alignedValue h₁ h₂ h₃).map_T x

/-- The operator `e₂` multiplies the value of a state of weight `n` by `-n`. For
`e₂ = V₍₁₎ + (σ₃/2) ∑_{m ≥ 0} (2m+1) J₋ₘ₋₁Jₘ - (σ₃ψ/2) ∂`, and only the first term contributes to the value. -/
theorem alignedValue_yangianE_two (h₁ : ε₁ ≠ 0) (h₂ : ε₂ ≠ 0) (h₃ : eps₃ ε₁ ε₂ ≠ 0) {n : ℕ} {x : W1Inf K ε₁ ε₂ ψ}
    (hx : x ∈ wt K ε₁ ε₂ ψ n) :
    letI := VertexModule.adjoint K (W1Inf K ε₁ ε₂ ψ)
    alignedValue ε₁ ε₂ ψ (yangianE ε₁ ε₂ ψ (W1Inf K ε₁ ε₂ ψ) 2 x) = -(n : K[X]) * alignedValue ε₁ ε₂ ψ x := by
  let := VertexModule.adjoint K (W1Inf K ε₁ ε₂ ψ)
  have hΩ := symbolMap_alignedValue (ψ := ψ) h₁ h₂ h₃
  have hJ : ∀ m : ℕ, alignedValue ε₁ ε₂ ψ (prod (𝕜 := K) (-1 - (m : ℤ)) (J ε₁ ε₂ ψ)
      (prod (𝕜 := K) (0 + (m : ℤ)) (J ε₁ ε₂ ψ) x)) = 0 := fun m => by
    cases m with
    | zero => rw [Nat.cast_zero, add_zero, current_zero, map_zero, map_zero]
    | succ m => exact hΩ.map_prod_of_le (by omega) _ _
  have hq : alignedValue ε₁ ε₂ ψ (Yangian.quadSum (modeJ ε₁ ε₂ ψ (W1Inf K ε₁ ε₂ ψ)) (smooth_modeJ ε₁ ε₂ ψ _)
      (fun m => 2 * (m : K) + 1) (-1) 0 x) = 0 := by
    obtain ⟨N, hN⟩ := (smooth_modeJ ε₁ ε₂ ψ (W1Inf K ε₁ ε₂ ψ)).locFin_quad (fun m => 2 * (m : K) + 1) (-1) 0 x
    rw [Yangian.quadSum, Yangian.locSum_eq_sum _ _ hN, map_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [LinearMap.smul_apply, map_smul]
    exact (congrArg _ (hJ m)).trans (smul_zero _)
  have hL : modeL ε₁ ε₂ ψ (W1Inf K ε₁ ε₂ ψ) (-1) x = T (𝕜 := K) x := stress_zero ε₁ ε₂ ψ x
  have hE : yangianE ε₁ ε₂ ψ (W1Inf K ε₁ ε₂ ψ) 2 x = _ :=
    LinearMap.congr_fun (currentModes ε₁ ε₂ ψ (W1Inf K ε₁ ε₂ ψ)).eMode_two x
  rw [hE, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_sub, map_add,
    map_smul, map_smul, hq, hL, hΩ.map_T, smul_zero, smul_zero, add_zero, sub_zero]
  exact alignedValue_spin3 h₁ h₂ h₃ hx

end Properties

/-! ### The states of plane partitions -/

section States

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ : K} (hε : LinearIndependent ℚ ![ε₁, ε₂]) {π : PlanePartition}

/-- The value of the state of `π` at `X = h_b` vanishes for every box `b` of `π`, because the realization of the corner
algebra of the box `b` annihilates this state. -/
theorem eval_alignedValue_boxState {b : Box} (hb : b ∈ π.boxes) :
    (alignedValue ε₁ ε₂ ψ (boxState hε ψ π)).eval (boxWeight ε₁ ε₂ b) = 0 := by
  have hσ := sigma₃_ne_zero_of_independent hε
  have h₁ := left_ne_zero_of_mul (left_ne_zero_of_mul hσ)
  have h₂ := right_ne_zero_of_mul (left_ne_zero_of_mul hσ)
  obtain ⟨S, hS, h⟩ := exists_isAlignedEvaluation h₁ h₂ (right_ne_zero_of_mul hσ) ψ b
  rw [← hS.eval_one h₁ h₂, h hε π hb, Polynomial.eval_zero]

include hε in
/-- If a plane partition does not contain the box `(1,1,1)`, then its boxes have different weights. -/
theorem boxWeight_injOn_boxes (hπ : (1 : Box) ∉ π.boxes) : Set.InjOn (boxWeight ε₁ ε₂) π.boxes := by
  intro b hb b' hb' h
  obtain ⟨k, hk⟩ := (boxWeight_eq_iff hε).mp h
  obtain hk0 | rfl | hk0 := lt_trichotomy k 0
  · exact absurd (π.isLowerSet (fun i => by have := hk i; change 1 ≤ b' i; omega) hb') hπ
  · exact funext fun i => by have := hk i; omega
  · exact absurd (π.isLowerSet (fun i => by have := hk i; change 1 ≤ b i; omega) hb) hπ

/-- **The value of the state of a plane partition** that does not contain the box `(1,1,1)` is a multiple of
`∏_{b ∈ π} (X - h_b)`. -/
theorem exists_alignedValue_boxState (hπ : (1 : Box) ∉ π.boxes) :
    ∃ c : K, alignedValue ε₁ ε₂ ψ (boxState hε ψ π) = C c * ∏ b ∈ π.boxes, (X - C (boxWeight ε₁ ε₂ b)) := by
  have hdvd : ∏ b ∈ π.boxes, (X - C (boxWeight ε₁ ε₂ b)) ∣ alignedValue ε₁ ε₂ ψ (boxState hε ψ π) :=
    Finset.prod_dvd_of_coprime (fun b hb b' hb' h => Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (sub_ne_zero.mpr ((boxWeight_injOn_boxes hε hπ).ne hb hb' h)).isUnit)
      fun b hb => Polynomial.dvd_iff_isRoot.mpr (eval_alignedValue_boxState hε hb)
  refine ⟨_, Polynomial.eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (Polynomial.monic_prod_X_sub_C _ _) hdvd ?_⟩
  rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card]
  exact natDegree_alignedValue_le (boxState_mem_wt hε ψ π)

/-! ### Adding a box -/

/-- **The values of `e₀v`, `e₁v` and `e₂v`** for the state `v` of `π`. Suppose that the box `(1,1,1)` neither belongs to
`π` nor can be added to `π`, and let `Ω(v) = c ∏_{b ∈ π} (X - h_b)`. Then there are numbers `d_b` for the boxes `b` that
can be added, with `∑ d_b = c/σ₃`, `∑ d_b h_b = 0`, `∑ d_b h_b² = 0` and `∑ d_b h_b³ = c|π|`, such that the value of the
state of `π + b` is not zero if `d_b ≠ 0`. -/
theorem AlignedValue.exists_moments (hπ : (1 : Box) ∉ π.boxes) (h1 : ¬π.IsAddable 1) {c : K}
    (hc : alignedValue ε₁ ε₂ ψ (boxState hε ψ π) = C c * ∏ b ∈ π.boxes, (X - C (boxWeight ε₁ ε₂ b))) :
    ∃ d : Box → K, (∀ b ∈ π.addable, d b ≠ 0 → alignedValue ε₁ ε₂ ψ (boxState hε ψ (π.insertBox b)) ≠ 0) ∧
      ∑ b ∈ π.addable, d b = c * (sigma₃ ε₁ ε₂)⁻¹ ∧ ∑ b ∈ π.addable, d b * boxWeight ε₁ ε₂ b = 0 ∧
      ∑ b ∈ π.addable, d b * boxWeight ε₁ ε₂ b ^ 2 = 0 ∧
      ∑ b ∈ π.addable, d b * boxWeight ε₁ ε₂ b ^ 3 = c * π.size := by
  have hσ := sigma₃_ne_zero_of_independent hε
  have h₁ := left_ne_zero_of_mul (left_ne_zero_of_mul hσ)
  have h₂ := right_ne_zero_of_mul (left_ne_zero_of_mul hσ)
  have h₃ := right_ne_zero_of_mul hσ
  let := VertexModule.adjoint K (W1Inf K ε₁ ε₂ ψ)
  let P := ∏ b ∈ π.boxes, (X - C (boxWeight ε₁ ε₂ b))
  have hP : P ≠ 0 := (Polynomial.monic_prod_X_sub_C _ _).ne_zero
  -- the values of the states of `π + b`
  have hb : ∀ b ∈ π.addable, ∃ c : K, alignedValue ε₁ ε₂ ψ (boxState hε ψ (π.insertBox b)) =
      C c * (X - C (boxWeight ε₁ ε₂ b)) * P := fun b hb => by
    have hb' := PlanePartition.mem_addable.mp hb
    obtain ⟨c, hc⟩ := exists_alignedValue_boxState hε (ψ := ψ) (π := π.insertBox b) (by
      rw [hb'.boxes_insertBox, Finset.mem_insert, not_or]
      exact ⟨fun h => h1 (h ▸ hb'), hπ⟩)
    exact ⟨c, by rw [hc, hb'.boxes_insertBox, Finset.prod_insert hb'.1, mul_assoc]⟩
  choose! c' hc' using hb
  obtain ⟨a, _, hE⟩ := exists_yangianE_boxState hε ψ
  -- the value of `e_j v`, divided by `P`, at `X = x`
  have key : ∀ (j : ℕ) (q : K[X]), alignedValue ε₁ ε₂ ψ (yangianE ε₁ ε₂ ψ _ j (boxState hε ψ π)) = q * (C c * P) →
      ∀ x, ∑ b ∈ π.addable, a π b * c' b * boxWeight ε₁ ε₂ b ^ j * (x - boxWeight ε₁ ε₂ b) = q.eval x * c := by
    intro j q h x
    have h' : ∑ b ∈ π.addable, C (a π b * c' b * boxWeight ε₁ ε₂ b ^ j) * (X - C (boxWeight ε₁ ε₂ b)) = q * C c := by
      refine mul_right_cancel₀ hP ?_
      rw [mul_assoc, ← h, hE, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [map_smul, hc' b hb, Polynomial.smul_eq_C_mul]
      simp only [map_mul]
      ring
    simpa [Polynomial.eval_finsetSum] using congrArg (Polynomial.eval x) h'
  have e0 := key 0 (C (sigma₃ ε₁ ε₂)⁻¹ * X) (by rw [← hc]; exact alignedValue_modeJ h₁ h₂ h₃ _)
  have e1 := key 1 0 (by
    rw [zero_mul, yangianE_one]
    exact (congrArg _ (stress_zero ε₁ ε₂ ψ _)).trans (alignedValue_T h₁ h₂ h₃ _))
  have e2 := key 2 (-(π.size : K[X])) (by
    rw [← hc]
    exact alignedValue_yangianE_two h₁ h₂ h₃ (boxState_mem_wt hε ψ π))
  have m1 : ∑ b ∈ π.addable, a π b * c' b * boxWeight ε₁ ε₂ b = 0 := by simpa using e0 0
  refine ⟨fun b => a π b * c' b, fun b hb hd => ?_, ?_, m1, ?_, ?_⟩
  · rw [hc' b hb]
    exact mul_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr (right_ne_zero_of_mul hd))
      (Polynomial.X_sub_C_ne_zero _)) hP
  · simpa [mul_sub, m1, mul_comm c] using e0 1
  · simpa [pow_two, mul_assoc] using e1 0
  · simpa [pow_succ, mul_assoc, mul_comm c] using e2 0

/-- **Adding a box.** Suppose that the box `(1,1,1)` neither belongs to `π` nor can be added to `π`, and that at most
four boxes can be added to `π`: a box `b`, and boxes with the weights `x₁`, `x₂`, `x₃`. If `x₁x₂x₃ ≠ σ₃|π|` and the
value of the state of `π` is not zero, then the value of the state of `π + b` is not zero. -/
theorem alignedValue_insertBox_ne_zero (hπ : (1 : Box) ∉ π.boxes) (h1 : ¬π.IsAddable 1) {b : Box} (hb : π.IsAddable b)
    {x₁ x₂ x₃ : K} (hx : ∀ b', π.IsAddable b' → b' ≠ b →
      boxWeight ε₁ ε₂ b' = x₁ ∨ boxWeight ε₁ ε₂ b' = x₂ ∨ boxWeight ε₁ ε₂ b' = x₃)
    (hne : x₁ * x₂ * x₃ ≠ sigma₃ ε₁ ε₂ * π.size) (h0 : alignedValue ε₁ ε₂ ψ (boxState hε ψ π) ≠ 0) :
    alignedValue ε₁ ε₂ ψ (boxState hε ψ (π.insertBox b)) ≠ 0 := by
  obtain ⟨c, hc⟩ := exists_alignedValue_boxState hε (ψ := ψ) hπ
  obtain ⟨d, hd, m0, m1, m2, m3⟩ := AlignedValue.exists_moments hε hπ h1 hc
  refine hd b (PlanePartition.mem_addable.mpr hb) fun hd0 => ?_
  -- if `d_b = 0`, then `∑ d_b (h_b - x₁)(h_b - x₂)(h_b - x₃) = 0`
  have h2 : ∑ b' ∈ π.addable, d b' *
      ((boxWeight ε₁ ε₂ b' - x₁) * (boxWeight ε₁ ε₂ b' - x₂) * (boxWeight ε₁ ε₂ b' - x₃)) = 0 := by
    refine Finset.sum_eq_zero fun b' hb1 => ?_
    rcases eq_or_ne b' b with rfl | hb2
    · rw [hd0, zero_mul]
    · rcases hx b' (PlanePartition.mem_addable.mp hb1) hb2 with h | h | h <;> simp [h]
  have h3 : ∀ b' ∈ π.addable, d b' *
      ((boxWeight ε₁ ε₂ b' - x₁) * (boxWeight ε₁ ε₂ b' - x₂) * (boxWeight ε₁ ε₂ b' - x₃)) =
      d b' * boxWeight ε₁ ε₂ b' ^ 3 - (x₁ + x₂ + x₃) * (d b' * boxWeight ε₁ ε₂ b' ^ 2) +
        (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) * (d b' * boxWeight ε₁ ε₂ b') - x₁ * x₂ * x₃ * d b' := fun _ _ => by ring
  rw [Finset.sum_congr rfl h3, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, m0, m1, m2, m3] at h2
  have hσ := sigma₃_ne_zero_of_independent hε
  have hc0 : c ≠ 0 := fun h => h0 (by rw [hc, h, map_zero, zero_mul])
  refine hne (mul_left_cancel₀ hc0 ?_)
  field_simp at h2
  linear_combination -h2

end States

/-! ### Plane partitions in a coordinate plane -/

namespace AlignedValue

variable {i : Fin 3} {m q l : ℕ} {b c : Box}

/-- The order of the boxes in coordinates that start with the coordinate `i`. -/
theorem box_le_iff (i : Fin 3) : b ≤ c ↔ b i ≤ c i ∧ b (i + 1) ≤ c (i + 1) ∧ b (i + 2) ≤ c (i + 2) := by
  have key : ∀ i x : Fin 3, x = i ∨ x = i + 1 ∨ x = i + 2 := by decide
  refine ⟨fun h => ⟨h _, h _, h _⟩, fun ⟨h0, h1, h2⟩ x => ?_⟩
  rcases key i x with rfl | rfl | rfl
  exacts [h0, h1, h2]

/-- The equality of boxes in coordinates that start with the coordinate `i`. -/
theorem box_eq_iff (i : Fin 3) : b = c ↔ b i = c i ∧ b (i + 1) = c (i + 1) ∧ b (i + 2) = c (i + 2) := by
  rw [le_antisymm_iff, box_le_iff i, box_le_iff i]
  omega

/-- The plane partition in the plane `bᵢ = 0` that consists of `q` rows of `m + 1` boxes in the direction `eᵢ₊₁` and of
`l` boxes in the next row: the boxes `peᵢ₊₁ + reᵢ₊₂` with `p ≤ m`, `r < q`, and those with `p ≤ m`, `p < l`, `r = q`. -/
def strip (i : Fin 3) (m q l : ℕ) : PlanePartition where
  boxes := (Finset.Iic fun _ => m + q).filter fun b =>
    b i = 0 ∧ b (i + 1) ≤ m ∧ (b (i + 2) < q ∨ b (i + 2) = q ∧ b (i + 1) < l)
  isLowerSet b c hcb hb := by
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Iic] at hb ⊢
    have h := (box_le_iff i).mp hcb
    exact ⟨hcb.trans hb.1, by omega⟩

/-- The next box `leᵢ₊₁ + qeᵢ₊₂`. -/
def cell (i : Fin 3) (q l : ℕ) : Box := Pi.single (i + 1) l + Pi.single (i + 2) q

/-- The coordinates of the next box. -/
theorem cell_apply : cell i q l i = 0 ∧ cell i q l (i + 1) = l ∧ cell i q l (i + 2) = q := by
  fin_cases i <;> simp [cell]

/-- The boxes of the strip. -/
theorem mem_strip : b ∈ (strip i m q l).boxes ↔
    b i = 0 ∧ b (i + 1) ≤ m ∧ (b (i + 2) < q ∨ b (i + 2) = q ∧ b (i + 1) < l) := by
  rw [strip, Finset.mem_filter, and_iff_right_iff_imp, Finset.mem_Iic, box_le_iff i]
  omega

/-- There are no boxes for `q = l = 0`. -/
theorem strip_zero : strip i m 0 0 = ∅ :=
  PlanePartition.ext (Finset.eq_empty_of_forall_notMem fun b h => by have := mem_strip.mp h; omega)

/-- If the last row has `m + 1` boxes, it is complete. -/
theorem strip_full : strip i m q (m + 1) = strip i m (q + 1) 0 :=
  PlanePartition.ext (Finset.ext fun b => by rw [mem_strip, mem_strip]; omega)

/-- The next box can be added. -/
theorem isAddable_cell (hl : l ≤ m) : (strip i m q l).IsAddable (cell i q l) := by
  have h := cell_apply (i := i) (q := q) (l := l)
  refine ⟨fun h' => by have := mem_strip.mp h'; omega, fun b hb => mem_strip.mpr ?_⟩
  rw [lt_iff_le_not_ge, box_le_iff i, box_le_iff i] at hb
  omega

/-- Adding the next box to a strip. -/
theorem strip_succ (hl : l ≤ m) : strip i m q (l + 1) = (strip i m q l).insertBox (cell i q l) := by
  refine PlanePartition.ext (Finset.ext fun b => ?_)
  have h := cell_apply (i := i) (q := q) (l := l)
  rw [(isAddable_cell hl).boxes_insertBox, Finset.mem_insert, mem_strip, mem_strip, box_eq_iff i]
  omega

/-- Induction over the strips: add the boxes one by one, and start a new row if a row is complete. -/
theorem strip_induction {P : ℕ → ℕ → Prop} (h0 : P 0 0) (hl : ∀ q, ∀ l ≤ m, P q l → P q (l + 1))
    (hq : ∀ q, P q (m + 1) → P (q + 1) 0) (q : ℕ) : ∀ l ≤ m + 1, P q l := by
  have h : ∀ q, P q 0 → ∀ l ≤ m + 1, P q l := fun q h l => by
    induction l with
    | zero => exact fun _ => h
    | succ l ih => exact fun h' => hl q l (by omega) (ih (by omega))
  induction q with
  | zero => exact h 0 h0
  | succ q ih => exact h _ (hq q (ih _ le_rfl))

/-- The number of the boxes of a strip. -/
theorem size_strip (q : ℕ) : ∀ l ≤ m + 1, (strip i m q l).size = (m + 1) * q + l :=
  strip_induction (P := fun q l => (strip i m q l).size = (m + 1) * q + l) (by rw [strip_zero]; rfl)
    (fun q l hl h => by rw [strip_succ hl, (isAddable_cell hl).size_insertBox, h, add_assoc])
    (fun q h => by rw [← strip_full, h]; rfl) q

/-- **The boxes that can be added** to a strip are among the following four: the next box, the box `eᵢ` above the plane,
the first box after the end of the first row, and the first box of the row after the next box. -/
theorem eq_of_isAddable_strip (h : (strip i m q l).IsAddable b) (hl : l ≤ m) : b = cell i q l ∨ b = Pi.single i 1 ∨
    b = Pi.single (i + 1) (m + 1) ∨ b = Pi.single (i + 2) (q + 1) := by
  -- `b` is a minimal box outside the strip
  have key : ∀ c, c ∉ (strip i m q l).boxes → c ≤ b → b = c := fun c hc hcb =>
    (hcb.eq_or_lt.resolve_right fun h' => hc (h.2 c h')).symm
  have hs : ∀ {j : Fin 3} {k : ℕ}, k ≤ b j → Pi.single j k ≤ b := fun hk =>
    update_le_iff.mpr ⟨hk, fun _ _ => Nat.zero_le _⟩
  have h1 := cell_apply (i := i) (q := q) (l := l)
  have h2 := h.1
  rw [mem_strip] at h2
  by_cases h3 : b i = 0
  · by_cases h4 : b (i + 1) ≤ m
    · by_cases h5 : b (i + 2) ≤ q
      · exact .inl (key _ (isAddable_cell hl).1 ((box_le_iff i).mpr (by omega)))
      · exact .inr (.inr (.inr (key _ (fun h' => by simpa using mem_strip.mp h') (hs (by omega)))))
    · exact .inr (.inr (.inl (key _ (fun h' => by simpa using mem_strip.mp h') (hs (by omega)))))
  · exact .inr (.inl (key _ (fun h' => by simpa using mem_strip.mp h') (hs (by omega))))

/-- The box `(1,1,1)` does not lie in the plane. -/
theorem one_notMem_strip : (1 : Box) ∉ (strip i m q l).boxes := fun h => absurd (mem_strip.mp h).1 one_ne_zero

/-- The box `(1,1,1)` cannot be added, because the smaller box `eᵢ` does not lie in the plane. -/
theorem not_isAddable_one_strip : ¬(strip i m q l).IsAddable 1 := fun h => by
  have h1 : (Pi.single i 1 : Box) < 1 := by
    rw [lt_iff_le_not_ge, box_le_iff i, box_le_iff i]
    simp
  simpa using mem_strip.mp (h.2 _ h1)

/-- The cuboid with a corner `b` in the plane `bᵢ = 0` consists of complete rows. -/
theorem cuboid_eq_strip (hb : b i = 0) : PlanePartition.cuboid b = strip i (b (i + 1)) (b (i + 2) + 1) 0 :=
  PlanePartition.ext (Finset.ext fun c => by
    rw [PlanePartition.cuboid, Finset.mem_Iic, mem_strip, box_le_iff i]; omega)

end AlignedValue

/-! ### Rectangles -/

section Rectangles

open AlignedValue

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ : K} (hε : LinearIndependent ℚ ![ε₁, ε₂])

/-- **The value of the state of a strip is not zero**, by induction over the strips. A strip has `(m+1)q + l` boxes. If
`l ≤ m`, then the weights of the boxes that can be added besides the next one have the product `(m+1)(q+1)σ₃`. This is
different from `((m+1)q + l)σ₃`, so `alignedValue_insertBox_ne_zero` applies. -/
theorem alignedValue_strip_ne_zero (i : Fin 3) (m q : ℕ) :
    ∀ l ≤ m + 1, alignedValue ε₁ ε₂ ψ (boxState hε ψ (strip i m q l)) ≠ 0 := by
  have _ : CharZero K := algebraRat.charZero K
  have hw : ∀ (j : Fin 3) (k : ℕ), boxWeight ε₁ ε₂ (Pi.single j k) = k * ![ε₁, ε₂, eps₃ ε₁ ε₂] j := fun j k => by
    fin_cases j <;> simp [boxWeight]
  have hσ : ![ε₁, ε₂, eps₃ ε₁ ε₂] i * ![ε₁, ε₂, eps₃ ε₁ ε₂] (i + 1) * ![ε₁, ε₂, eps₃ ε₁ ε₂] (i + 2) = sigma₃ ε₁ ε₂ := by
    fin_cases i <;> simp [sigma₃] <;> ring
  refine strip_induction (P := fun q l => alignedValue ε₁ ε₂ ψ (boxState hε ψ (strip i m q l)) ≠ 0) ?_
    (fun q l hl h => ?_) (fun q h => by rwa [← strip_full]) q
  · rw [strip_zero, boxState_empty, alignedValue_vac]
    exact one_ne_zero
  · rw [strip_succ hl]
    refine alignedValue_insertBox_ne_zero hε one_notMem_strip not_isAddable_one_strip (isAddable_cell hl)
      (x₁ := boxWeight ε₁ ε₂ (Pi.single i 1)) (x₂ := boxWeight ε₁ ε₂ (Pi.single (i + 1) (m + 1)))
      (x₃ := boxWeight ε₁ ε₂ (Pi.single (i + 2) (q + 1))) (fun b hb hne => ?_) (fun e => ?_) h
    · rcases eq_of_isAddable_strip hb hl with h | rfl | rfl | rfl
      exacts [absurd h hne, .inl rfl, .inr (.inl rfl), .inr (.inr rfl)]
    · rw [hw, hw, hw, size_strip q l (by omega)] at e
      have e' : (m + 1) * q + l = (m + 1) * (q + 1) := by
        refine Nat.cast_injective (R := K) (mul_left_cancel₀ (sigma₃_ne_zero_of_independent hε) (e.symm.trans ?_))
        rw [← hσ]
        push_cast
        ring
      rw [Nat.mul_add_one] at e'
      omega

/-- For a rectangle, that is a cuboid with the corner `b` where one coordinate of `b` is zero, the factor is not zero.
-/
theorem alignedValue_boxState_cuboid_ne_zero {b : Box} (hb : ∃ i, b i = 0) :
    alignedValue ε₁ ε₂ ψ (boxState hε ψ (.cuboid b)) ≠ 0 := by
  obtain ⟨i, hi⟩ := hb
  rw [cuboid_eq_strip hi]
  exact alignedValue_strip_ne_zero hε i _ _ 0 (Nat.zero_le _)

/-- **The singular vector contains a generator**: if one coordinate of `b` is zero, then the coefficient of the
generator `u_S`, `S = (b₁+1)(b₂+1)(b₃+1)`, in the state of the cuboid with the corner `b` is not zero. -/
theorem coeff_gen_boxState_cuboid_ne_zero {b : Box} (hb : ∃ i, b i = 0) :
    (boxState hε ψ (.cuboid b)).coeff (Finsupp.single ((b 0 + 1) * (b 1 + 1) * (b 2 + 1) - 1, 0) 1) ≠ 0 := by
  have h1 : (1 : Box) ∉ (PlanePartition.cuboid b).boxes := fun h => by
    obtain ⟨i, hi⟩ := hb
    have h2 : 1 ≤ b i := Finset.mem_Iic.mp h i
    omega
  have h0 : (0 : Box) ∈ (PlanePartition.cuboid b).boxes := Finset.mem_Iic.mpr fun _ => Nat.zero_le _
  have hw : boxWeight ε₁ ε₂ 0 = 0 := by simp [boxWeight]
  obtain ⟨c, hc⟩ := exists_alignedValue_boxState hε (ψ := ψ) h1
  have hc0 : c ≠ 0 := fun h => alignedValue_boxState_cuboid_ne_zero hε (ψ := ψ) hb (by rw [hc, h, map_zero, zero_mul])
  -- the linear term of the value is `c ∏ (-h_{b'})`, with the product over the boxes `b' ≠ 0`
  have h2 : (alignedValue ε₁ ε₂ ψ (boxState hε ψ (.cuboid b))).coeff 1 ≠ 0 := by
    rw [hc, ← Finset.mul_prod_erase _ _ h0, hw, map_zero, sub_zero, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
      Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    refine mul_ne_zero hc0 (Finset.prod_ne_zero_iff.mpr fun b' hb' => ?_)
    obtain ⟨h3, h4⟩ := Finset.mem_erase.mp hb'
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub, neg_ne_zero, ← hw]
    exact (boxWeight_injOn_boxes hε h1).ne h4 h0 h3
  obtain ⟨s, hs⟩ : ∃ s, (b 0 + 1) * (b 1 + 1) * (b 2 + 1) = s + 1 := Nat.exists_eq_succ_of_ne_zero (by positivity)
  have hx := boxState_mem_wt hε ψ (.cuboid b)
  rw [PlanePartition.size_cuboid, hs, Nat.cast_succ] at hx
  rw [hs, Nat.add_sub_cancel]
  exact right_ne_zero_of_mul (coeff_one_alignedValue hx ▸ h2)

end Rectangles

end W1Infinity.W1Inf
