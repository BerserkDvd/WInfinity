module

public import VertexAlgebraTools.OperatorProducts.AffineGlAndPairs
public import VertexAlgebraTools.OperatorProducts.Copies
public import VertexAlgebraTools.Algebra.Supertraces

import VertexAlgebraTools.Basic.SuperLowPoles
import Mathlib.Tactic.LinearCombination

/-!
# The currents of `𝔤𝔩(I)` for even and odd indices, with signs

Let `p` be the parities of the elements of a set `I`. The list `glOPE p α β` contains the operator products of the
currents `E_ab`, `a, b ∈ I`, of `𝔤𝔩(I)` with the form `α str(xy) + β str(x) str(y)`
(`VertexAlgebraTools.OperatorProducts.AffineGlAndPairs`). This file is about the currents in another normalization,

`J^{ab} = (-1)^{|b|} E_ab`   (`signedCurrent`).

With it products of matrices of fields contain no signs, and the unit matrix is `δ_ab`. This is proved in
`VertexAlgebraTools.Basic.MatrixProducts` for all matrices of vectors on which the zero modes of the currents act in the
same way as on the `J^{ab}`.

All signs in the operator products of the `J^{ab}` come from one function of three indices, the sign

`σ(a,b,c) = (-1)^{|a||b| + |b||c| + |c||a|}`   (`triSign`).

* **The products of the currents**, with the Kronecker symbols `δ` (`dl`), are

  `J^{ab}₍₀₎J^{cd} = σ(a,b,c) (δ_cb J^{ad} - δ_ad J^{cb})`   (`signedCurrent_zero`),

  `J^{ab}₍₁₎J^{cd} = (α σ(a,b,c) δ_cb δ_ad + β δ_ab δ_cd) |0⟩`   (`signedCurrent_one`),

  and there are no poles of higher order (`signedCurrent_ge_two`). The commutator of two modes is `signedCurrent_comm`.
  This holds for all vectors `E_ab` with the operator products `glOPE p α β` in a vertex superalgebra, for example for
  the generators of the universal one, and for each of several commuting copies (`hasOPE_copy`, `signedCurrent_ne`).
  Conversely, vectors `J^{ab}` with these products give vectors `E_ab` with the operator products `glOPE p α β`
  (`hasOPE_of_signed`).
* **The rules for the sign** are in `VertexAlgebraTools.Algebra.IndexSigns`, and those for contracted indices, that is,
  for the products of signs with a Kronecker symbol, in `VertexAlgebraTools.Algebra.Supertraces`.
* **Currents of constant matrices.** For vectors `E_ab` with the operator products `glOPE p α β` and a matrix `x` with
  entries in the base ring let `J(x) = ∑ x_ab E_ab` (`glCurrent`). For matrices of the parities `q` and `r` the simple
  pole of `J(x)` and `J(y)` is the current `J(xy - (-1)^{qr} yx)` of the supercommutator (`glCurrent_zero`). For all
  matrices the double pole is `α str(xy) + β str(x) str(y)` (`glCurrent_one`), with the supertrace
  `str(x) = ∑ₐ (-1)^{|a|} x_aa` (`supertrace`).
* **Change of the base ring.** The lists `glOPE p α β` over different rings are compatible (`glOPE_baseChange`).
* **Even indices.** If all indices are even, then `σ = 1` (`triSign_even`) and `J^{ab} = E_ab` (`signedCurrent_even`),
  and the products are those of `VertexAlgebraTools.OperatorProducts.EvenAffineGl`.

The statements hold for all parities `p`. The base ring is commutative, and for the statements about vertex
superalgebras it is a `ℚ`-algebra.

*Source.* The currents `-J^{ab}` with `β = 1` are those of Rapčák, arXiv:1910.00031, equation (4.1).
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra LinearOPE

/-! ### The currents with signs -/

section Currents

variable {R I : Type*} [CommRing R] (p : I → Parity)

variable (R) in
/-- **The currents with signs**: the matrix `J^{ab} = (-1)^{|b|} E_ab` for a family of vectors `E_ab = v (a, b)`. -/
def signedCurrent {M : Type*} [AddCommGroup M] [Module R M] (v : I × I → M) (a b : I) : M := sgn R (p b) • v (a, b)

/-- If all indices are even, then `J^{ab} = E_ab`. -/
@[simp] theorem signedCurrent_even {M : Type*} [AddCommGroup M] [Module R M] (v : I × I → M) (a b : I) :
    signedCurrent R (fun _ => Parity.even) v a b = v (a, b) := by rw [signedCurrent, sgn_even, one_smul]

variable [DecidableEq I] (α β : R)

/-- **The simple pole of two currents with signs**, in terms of the list `glOPE p α β`. Take the linear combination of
vectors `E_ab` of a module with the coefficients in the simple pole of the currents with the indices `(a, b)` and
`(c, d)`. Multiplied by `(-1)^{|b| + |d|}` it is `σ(a,b,c) (δ_cb J^{ad} - δ_ad J^{cb})`. -/
theorem linComb_glOPE_signed {M : Type*} [AddCommGroup M] [Module R M] (v : I × I → M) (a b c d : I) :
    (sgn R (p b) * sgn R (p d)) • Finsupp.linearCombination R v ((glOPE p α β).lin (a, b) (c, d)) =
      triSign R p a b c • (dl R c b • signedCurrent R p v a d - dl R a d • signedCurrent R p v c b) := by
  have h : ∀ (a b : I) (x : M), (if a = b then x else 0) = dl R a b • x := fun a b x => by
    rw [dl, ite_smul, one_smul, zero_smul]
  have h1 : dl R b c * triSign R p a b c = dl R b c * sgn R (p b) := by rw [triSign_rotate, dl_mul_triSign]
  refine (congrArg _ (linComb_glBracket p (a, b) (c, d) v)).trans ?_
  dsimp only [signedCurrent]
  rw [h, h, dl_comm c b, dl_comm d a]
  linear_combination (norm := module) -(sgn R (p d) • h1 • v (a, d)) -
    (sgn R (p b) * sgn R (p d)) • dl_mul_koszulSign_outer (R := R) (p := p) a b c d • v (c, b) -
    (sgn R (p b) * triSign R p a b c * dl R a d) • sgn_mul_self (R := R) (p d) • v (c, b)

/-- **The double pole of two currents with signs**, in terms of the list `glOPE p α β`: the coefficient in this list,
multiplied by `(-1)^{|b| + |d|}`. -/
theorem glOPE_double_signed (a b c d : I) : sgn R (p b) * sgn R (p d) * (glOPE p α β).double (a, b) (c, d) =
    α * (triSign R p a b c * (dl R c b * dl R a d)) + β * (dl R a b * dl R c d) := by
  have h : ∀ a b : I, sgn R (p b) * (if a = b then sgn R (p a) else 0) = dl R a b := fun a b => by
    rw [dl]
    split_ifs with h
    · rw [h, sgn_mul_self]
    · exact mul_zero _
  have h1 : dl R b c * triSign R p a b c = dl R b c * sgn R (p b) := by rw [triSign_rotate, dl_mul_triSign]
  have h2 : (if b = c ∧ a = d then sgn R (p a) else 0) = dl R b c * if a = d then sgn R (p a) else 0 := by
    rw [dl, ite_mul, one_mul, zero_mul, ite_and]
  change _ * (α * (if b = c ∧ a = d then sgn R (p a) else 0) +
    β * ((if a = b then sgn R (p a) else 0) * if c = d then sgn R (p c) else 0)) = _
  rw [h2, dl_comm c b, ← h a b, ← h a d, ← h c d]
  linear_combination -(α * (sgn R (p d) * if a = d then sgn R (p a) else 0)) * h1

variable {p α β} [Algebra ℚ R] {W : Type*} [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W] {φ : I × I → W}

section Products

variable (h : HasOPE (glOPE p α β) φ)
include h

/-- The current `J^{ab}` has the parity `|a| + |b|`. -/
theorem signedCurrent_homog (a b : I) :
    proj (𝕜 := R) (p a + p b) (signedCurrent R p φ a b) = signedCurrent R p φ a b := by
  rw [signedCurrent, map_smul]; exact congrArg _ (h.homog (a, b))

/-- **The simple pole**: `J^{ab}₍₀₎J^{cd} = σ(a,b,c) (δ_cb J^{ad} - δ_ad J^{cb})`. -/
theorem signedCurrent_zero (a b c d : I) : prod (𝕜 := R) 0 (signedCurrent R p φ a b) (signedCurrent R p φ c d) =
    triSign R p a b c • (dl R c b • signedCurrent R p φ a d - dl R a d • signedCurrent R p φ c b) := by
  rw [← linComb_glOPE_signed p α β, signedCurrent, signedCurrent, map_smul, map_smul, LinearMap.smul_apply, h.zero,
    show (glOPE p α β).simple (a, b) (c, d) = 0 from rfl, zero_smul, add_zero, smul_smul, mul_comm]

/-- **The double pole**: `J^{ab}₍₁₎J^{cd} = (α σ(a,b,c) δ_cb δ_ad + β δ_ab δ_cd) |0⟩`. -/
theorem signedCurrent_one (a b c d : I) : prod (𝕜 := R) 1 (signedCurrent R p φ a b) (signedCurrent R p φ c d) =
    (α * (triSign R p a b c * (dl R c b * dl R a d)) + β * (dl R a b * dl R c d)) • vac (𝕜 := R) := by
  rw [← glOPE_double_signed, signedCurrent, signedCurrent, map_smul, map_smul, LinearMap.smul_apply, h.one, smul_smul,
    smul_smul, mul_comm (sgn R (p d)), mul_assoc]

/-- Two currents have no poles of higher order. -/
theorem signedCurrent_ge_two (a b c d : I) {n : ℤ} (hn : 2 ≤ n) :
    prod (𝕜 := R) n (signedCurrent R p φ a b) (signedCurrent R p φ c d) = 0 := by
  rw [signedCurrent, signedCurrent, map_smul, map_smul, LinearMap.smul_apply, h.ge_two _ _ n hn, smul_zero, smul_zero]

/-- **The commutator of the modes of two currents**:
`J^{ab}₍ₘ₎J^{cd}₍ₙ₎ - (-1)^{(|a|+|b|)(|c|+|d|)} J^{cd}₍ₙ₎J^{ab}₍ₘ₎ = σ(a,b,c) (δ_cb J^{ad}₍ₘ₊ₙ₎ - δ_ad J^{cb}₍ₘ₊ₙ₎)
+ m δ_{m+n,0} (α σ(a,b,c) δ_cb δ_ad + β δ_ab δ_cd)`. -/
theorem signedCurrent_comm (a b c d : I) (m n : ℤ) (x : W) :
    prod (𝕜 := R) m (signedCurrent R p φ a b) (prod (𝕜 := R) n (signedCurrent R p φ c d) x) =
      Parity.koszulSign R (p a + p b) (p c + p d) •
          prod (𝕜 := R) n (signedCurrent R p φ c d) (prod (𝕜 := R) m (signedCurrent R p φ a b) x) +
        triSign R p a b c • (dl R c b • prod (𝕜 := R) (m + n) (signedCurrent R p φ a d) x -
          dl R a d • prod (𝕜 := R) (m + n) (signedCurrent R p φ c b) x) +
        if m + n = 0 then
          ((m : R) * (α * (triSign R p a b c * (dl R c b * dl R a d)) + β * (dl R a b * dl R c d))) • x
        else 0 := by
  rw [VertexAlgebraTools.comm_two (signedCurrent_homog h a b) (signedCurrent_homog h c d)
    fun k hk => signedCurrent_ge_two h a b c d (by exact_mod_cast hk), signedCurrent_zero h, signedCurrent_one h,
    ← add_assoc]
  congr 1
  · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
  · rw [map_smul, LinearMap.smul_apply, smul_smul]
    split_ifs with h0
    · rw [h0, zero_sub, vac_neg_one]
    · rw [vac_prod_ne _ _ (by omega), smul_zero]

end Products

/-- **A criterion for currents.** Let the vectors `J^{ab}` of the parities `|a| + |b|` have the operator products of the
currents with signs. Then the vectors `E_ab = (-1)^{|b|} J^{ab}` have the operator products `glOPE p α β`. -/
theorem hasOPE_of_signed {J : I → I → W} (hJ : ∀ a b, proj (𝕜 := R) (p a + p b) (J a b) = J a b)
    (h0 : ∀ a b c d, prod (𝕜 := R) 0 (J a b) (J c d) = triSign R p a b c • (dl R c b • J a d - dl R a d • J c b))
    (h1 : ∀ a b c d, prod (𝕜 := R) 1 (J a b) (J c d) =
      (α * (triSign R p a b c * (dl R c b * dl R a d)) + β * (dl R a b * dl R c d)) • vac (𝕜 := R))
    (h2 : ∀ a b c d (n : ℤ), 2 ≤ n → prod (𝕜 := R) n (J a b) (J c d) = 0) :
    HasOPE (glOPE p α β) fun x => sgn R (p x.2) • J x.1 x.2 := by
  have e : ∀ a b, J a b = signedCurrent R p (fun x => sgn R (p x.2) • J x.1 x.2) a b := fun a b => by
    rw [signedCurrent, smul_smul, sgn_mul_self, one_smul]
  have e' : ∀ b d : I, sgn R (p d) * sgn R (p b) * (sgn R (p b) * sgn R (p d)) = 1 := fun b d => by
    rw [mul_assoc, ← mul_assoc (sgn R (p b)), sgn_mul_self, one_mul, sgn_mul_self]
  refine ⟨fun x => ?_, fun x y => ?_, fun x y => ?_, fun x y n hn => ?_⟩
  · rw [map_smul]; exact congrArg _ (hJ x.1 x.2)
  · rw [map_smul, map_smul, LinearMap.smul_apply, h0, e x.1 y.2, e y.1 x.2, ← linComb_glOPE_signed p α β, smul_smul,
      smul_smul, e', one_smul, show (glOPE p α β).simple x y = 0 from rfl, zero_smul, add_zero]
  · rw [map_smul, map_smul, LinearMap.smul_apply, h1, ← glOPE_double_signed, smul_smul, smul_smul, ← mul_assoc, e',
      one_mul]
  · rw [map_smul, map_smul, LinearMap.smul_apply, h2 _ _ _ _ n hn, smul_zero, smul_zero]

end Currents

/-! ### Currents of constant matrices -/

section ConstantMatrices

variable {R I : Type*} [CommRing R] [Fintype I]

variable [DecidableEq I]

variable {W : Type*} [AddCommGroup W] [Module R W]

/-- **The current of a constant matrix** `x`: the vector `J(x) = ∑ x_{ab} E_ab` for a family of vectors
`E_ab = φ (a, b)`. -/
def glCurrent (φ : I × I → W) : Matrix I I R →ₗ[R] W :=
  Matrix.liftLinear R fun a b => LinearMap.toSpanSingleton R W (φ (a, b))

/-- The current of a matrix as a sum. -/
theorem glCurrent_apply (φ : I × I → W) (x : Matrix I I R) : glCurrent φ x = ∑ a, ∑ b, x a b • φ (a, b) :=
  Matrix.liftLinear_apply R _ x

/-- The current of a multiple of a matrix unit. -/
@[simp] theorem glCurrent_single (φ : I × I → W) (a b : I) (r : R) :
    glCurrent φ (Matrix.single a b r) = r • φ (a, b) := Matrix.liftLinear_single R _ a b r

variable [Algebra ℚ R] [VertexSuperAlgebra R W] {p : I → Parity} {α β : R} {φ : I × I → W}
  (h : HasOPE (glOPE p α β) φ)
include h

/-- **The simple pole of the currents of two matrices is the current of the supercommutator.** Let the matrix `x` have
the parity `q`, that is `x_{ab} = 0` if `|a| + |b| ≠ q`, and let `y` have the parity `r`. Then
`J(x)₍₀₎J(y) = J(xy - (-1)^{qr} yx)`. -/
theorem glCurrent_zero {q r : Parity} {x y : Matrix I I R} (hx : ∀ a b, p a + p b ≠ q → x a b = 0)
    (hy : ∀ a b, p a + p b ≠ r → y a b = 0) : prod (𝕜 := R) 0 (glCurrent φ x) (glCurrent φ y) =
      glCurrent φ (x * y - Parity.koszulSign R q r • (y * x)) := by
  -- the terms of the sum; if a term does not vanish, the sign for the exchange is `(-1)^{qr}`
  have h1 : ∀ a b a' b', y a' b' • x a b • prod (𝕜 := R) 0 (φ (a, b)) (φ (a', b')) =
      dl R b a' • (x a b * y a' b') • φ (a, b') -
        dl R b' a • Parity.koszulSign R q r • (y a' b' * x a b) • φ (a', b) := fun a b a' b' => by
    by_cases h1 : p a + p b = q
    · by_cases h2 : p a' + p b' = r
      · rw [h.zero, show (glOPE p α β).simple (a, b) (a', b') = 0 from rfl, zero_smul, add_zero]
        refine (congrArg (y a' b' • x a b • ·) (linComb_glBracket p (a, b) (a', b') _)).trans ?_
        dsimp only [dl]
        rw [h1, h2]
        split_ifs <;> module
      · rw [hy _ _ h2]
        simp
    · rw [hx _ _ h1]
      simp
  -- the sum over the contracted index
  have h2 : ∀ a' b', ∑ a, ∑ b, y a' b' • x a b • prod (𝕜 := R) 0 (φ (a, b)) (φ (a', b')) =
      ∑ a, (x a a' * y a' b') • φ (a, b') - Parity.koszulSign R q r • ∑ b, (y a' b' * x b' b) • φ (a', b) :=
    fun a' b' => by
      simp only [h1, Finset.sum_sub_distrib, sum_dl_smul', Finset.smul_sum]
      rw [Finset.sum_comm (f := fun a b => dl R b' a • _)]
      simp only [sum_dl_smul]
  calc prod (𝕜 := R) 0 (glCurrent φ x) (glCurrent φ y)
      = ∑ a', ∑ b', ∑ a, ∑ b, y a' b' • x a b • prod (𝕜 := R) 0 (φ (a, b)) (φ (a', b')) := by
        simp only [glCurrent_apply, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum]
    _ = glCurrent φ (x * y - Parity.koszulSign R q r • (y * x)) := by
        refine (Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => h2 a' b').trans ?_
        simp only [Finset.sum_sub_distrib, ← Finset.smul_sum, map_sub, map_smul, glCurrent_apply, Matrix.mul_apply,
          Finset.sum_smul]
        congr 1
        · rw [Finset.sum_comm_cycle]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        · exact congrArg _ (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)

/-- **The double pole of the currents of two matrices** is the invariant form `α str(xy) + β str(x) str(y)`. -/
theorem glCurrent_one (x y : Matrix I I R) : prod (𝕜 := R) 1 (glCurrent φ x) (glCurrent φ y) =
    (α * supertrace p (x * y) + β * (supertrace p x * supertrace p y)) • vac (𝕜 := R) := by
  induction x using Matrix.induction_on' with
  | h_zero => simp
  | h_add x x' hx hx' =>
    rw [map_add, map_add, LinearMap.add_apply, hx, hx', Matrix.add_mul, map_add, map_add]
    module
  | h_std_basis a b r =>
    induction y using Matrix.induction_on' with
    | h_zero => simp
    | h_add y y' hy hy' =>
      rw [map_add, map_add, hy, hy', Matrix.mul_add, map_add, map_add]
      module
    | h_std_basis a' b' s =>
      rw [glCurrent_single, glCurrent_single, map_smul, map_smul, LinearMap.smul_apply, h.one, smul_smul, smul_smul,
        single_mul_single, map_smul, supertrace_single, supertrace_single, supertrace_single]
      congr 1
      simp only [glOPE, strForm, strace, dl, ite_and, smul_eq_mul]
      split_ifs <;> ring

/-- The currents of constant matrices have no poles of higher order. -/
theorem glCurrent_ge_two (x y : Matrix I I R) {n : ℤ} (hn : 2 ≤ n) :
    prod (𝕜 := R) n (glCurrent φ x) (glCurrent φ y) = 0 := by
  simp only [glCurrent_apply, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, h.ge_two _ _ n hn,
    smul_zero, Finset.sum_const_zero]

end ConstantMatrices

/-! ### Change of the base ring -/

section BaseChange

variable {R S I : Type*} [CommRing R] [CommRing S] [DecidableEq I]

/-- The operator products of the currents are compatible with a change of the base ring. -/
theorem glOPE_baseChange (f : R →+* S) (p : I → Parity) (α β : R) :
    IsBaseChangeOf f (glOPE p α β) (glOPE p (f α) (f β)) where
  par := rfl
  lin x y := by
    ext z
    change (glBracket p x y : I × I →₀ S) z = f ((glBracket p x y : I × I →₀ R) z)
    simp only [glBracket, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, map_sub, map_mul, map_koszulSign]
    congr 1
    · split_ifs <;> simp [Finsupp.single_apply, apply_ite f]
    · congr 1
      split_ifs <;> simp [Finsupp.single_apply, apply_ite f]
  simple _ _ := (map_zero f).symm
  double x y := by
    simp only [glOPE, strForm, strace, map_add, map_mul, apply_ite f, map_sgn, map_zero]

end BaseChange

/-! ### Commuting copies -/

section Copies

variable {R J W : Type*} [CommRing R] [Algebra ℚ R] [DecidableEq J] [AddCommGroup W] [Module R W]
  [VertexSuperAlgebra R W]

variable {I : Type*} [DecidableEq I] {p : I → Parity} {α β : R} {φ : J × I × I → W}

/-- The currents of different copies commute. -/
theorem signedCurrent_ne (h : HasOPE (copies J (glOPE p α β)) φ) {i j : J} (hij : i ≠ j) (a b c d : I) (n : ℕ) :
    prod (𝕜 := R) (n : ℤ) (signedCurrent R p (fun x => φ (i, x)) a b) (signedCurrent R p (fun x => φ (j, x)) c d) =
      0 := by
  rw [signedCurrent, signedCurrent, map_smul, map_smul, LinearMap.smul_apply,
    h.comm_of_eq_zero (copies_lin_ne hij _ _) (copies_simple_ne hij _ _) (copies_double_ne hij _ _), smul_zero,
    smul_zero]

end Copies

end VertexAlgebraTools
