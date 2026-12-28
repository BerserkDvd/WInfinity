module

public import Mathlib.LinearAlgebra.Matrix.SemiringInverse
public import W1Infinity.BRST.Currents

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Lie superalgebras, invariant forms and currents

The input of the BRST construction for a finite-dimensional Lie superalgebra `𝔤` with a homogeneous basis `x_a`:

* `SuperLie`: the parities `|a|` and the structure constants in `[x_a, x_b] = ∑_c f_ab^c x_c`. `SuperLie.killing` is the
  Killing form `str(ad x_a ad x_b)`.
* `Form`: an even, supersymmetric, invariant bilinear form on `𝔤`. `Inverse` is the inverse of a form. It is again even,
  supersymmetric and invariant (`Inverse.even`, `Inverse.symm`, `Inverse.inv`).
* `Currents κ V`: vectors `J_a` in a vertex superalgebra `V` with
  `J_a(z)J_b(w) ~ κ_ab/(z-w)² + ∑_c f_ab^c J_c(w)/(z-w)`.

The first part contains formulas for the modes of fields whose operator product has only poles of low order.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Cohomology

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra
open scoped BigOperators

/-! ### Modes of fields with poles of low order -/

section Modes

variable {𝕜 W : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup W] [Module 𝕜 W] [VertexSuperAlgebra 𝕜 W]
  {p q : Parity} {u v : W}

/-- `2 · 1/2 = 1`. -/
theorem two_mul_oneHalf : (2 : 𝕜) * oneHalf 𝕜 = 1 := by rw [two_mul, oneHalf_add_oneHalf]

/-- The mode of a finite sum of vectors. -/
theorem prod_sum_left {ι : Type*} (s : Finset ι) (n : ℤ) (u : ι → W) (x : W) :
    prod (𝕜 := 𝕜) n (∑ i ∈ s, u i) x = ∑ i ∈ s, prod (𝕜 := 𝕜) n (u i) x := by
  rw [map_sum, LinearMap.sum_apply]

/-- The commutation relation of the modes of two fields whose operator product has no pole of order two or more. -/
theorem comm_one (hu : proj (𝕜 := 𝕜) p u = u) (hv : proj (𝕜 := 𝕜) q v = v)
    (h : ∀ j : ℕ, 1 ≤ j → prod (𝕜 := 𝕜) (j : ℤ) u v = 0) (m n : ℤ) (x : W) :
    prod (𝕜 := 𝕜) m u (prod (𝕜 := 𝕜) n v x) =
      Parity.koszulSign 𝕜 p q • prod (𝕜 := 𝕜) n v (prod (𝕜 := 𝕜) m u x) +
        prod (𝕜 := 𝕜) (m + n) (prod (𝕜 := 𝕜) 0 u v) x := by
  have e := borcherds_comm (𝕜 := 𝕜) x m n hu hv
  rw [finiteSum_eq_single 0 fun j hj => by
    rw [h j (Nat.one_le_iff_ne_zero.mpr hj), map_zero, LinearMap.zero_apply, smul_zero]] at e
  simp only [Nat.cast_zero, genChoose_zero_right, one_smul, sub_zero] at e
  rw [← e]; abel

/-- The commutation relation of the modes of two fields whose operator product has no pole of order three or more. -/
theorem comm_two (hu : proj (𝕜 := 𝕜) p u = u) (hv : proj (𝕜 := 𝕜) q v = v)
    (h : ∀ j : ℕ, 2 ≤ j → prod (𝕜 := 𝕜) (j : ℤ) u v = 0) (m n : ℤ) (x : W) :
    prod (𝕜 := 𝕜) m u (prod (𝕜 := 𝕜) n v x) =
      Parity.koszulSign 𝕜 p q • prod (𝕜 := 𝕜) n v (prod (𝕜 := 𝕜) m u x) +
        (prod (𝕜 := 𝕜) (m + n) (prod (𝕜 := 𝕜) 0 u v) x +
          (m : 𝕜) • prod (𝕜 := 𝕜) (m + n - 1) (prod (𝕜 := 𝕜) 1 u v) x) := by
  have e := borcherds_comm (𝕜 := 𝕜) x m n hu hv
  rw [finiteSum_eq_sum_range (N := 2) fun j hj => by
    rw [h j hj, map_zero, LinearMap.zero_apply, smul_zero]] at e
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
    genChoose_zero_right, genChoose_one_right, one_smul, sub_zero] at e
  rw [← e]; abel

/-- `u₍₋₁₎v = ± v₍₋₁₎u`, if the singular part of the operator product is a multiple of the vacuum in a simple pole. -/
theorem normal_swap (hu : proj (𝕜 := 𝕜) p u = u) (hv : proj (𝕜 := 𝕜) q v = v) {c : 𝕜}
    (h0 : prod (𝕜 := 𝕜) 0 v u = c • vac (𝕜 := 𝕜)) (h : ∀ j : ℕ, 1 ≤ j → prod (𝕜 := 𝕜) (j : ℤ) v u = 0) :
    prod (𝕜 := 𝕜) (-1) u v = Parity.koszulSign 𝕜 p q • prod (𝕜 := 𝕜) (-1) v u := by
  rw [skew_symmetry (𝕜 := 𝕜) (-1) hu hv, finiteSum_eq_single 0]
  · simp
  · intro j hj
    rcases Nat.lt_or_ge j 2 with h1 | h2
    · obtain rfl : j = 1 := by omega
      simp [h0, T_vac (𝕜 := 𝕜)]
    · rw [show (-1 : ℤ) + j = ((j - 1 : ℕ) : ℤ) by omega, h _ (by omega), Function.iterate_fixed (map_zero _),
        smul_zero]

/-- The products in the other order, if the operator product of `u` and `v` has no pole of order two or more. -/
theorem simple_symm (hu : proj (𝕜 := 𝕜) p u = u) (hv : proj (𝕜 := 𝕜) q v = v)
    (h : ∀ j : ℕ, 1 ≤ j → prod (𝕜 := 𝕜) (j : ℤ) u v = 0) (n : ℕ) :
    prod (𝕜 := 𝕜) (n : ℤ) v u = if n = 0 then -(Parity.koszulSign 𝕜 p q • prod (𝕜 := 𝕜) 0 u v) else 0 := by
  rw [skew_symmetry (𝕜 := 𝕜) _ hv hu, finiteSum_eq_single 0 fun j hj => by
    rw [← Nat.cast_add, h _ (by omega), Function.iterate_fixed (map_zero _), smul_zero]]
  split_ifs with hn
  · subst hn
    rw [Parity.koszulSign_comm 𝕜 q p]
    simp
  · rw [← Nat.cast_add, h _ (by omega), Function.iterate_fixed (map_zero _), smul_zero, smul_zero]

/-- If the modes `u₍ₙ₎`, `v₍ₙ₎` with `n ≥ 0` annihilate `x`, then so do the modes of the normal ordered product
`u₍₋₁₎v`. -/
theorem normal_of_killed (hu : proj (𝕜 := 𝕜) p u = u) (hv : proj (𝕜 := 𝕜) q v = v) {x : W}
    (hxu : ∀ j : ℕ, prod (𝕜 := 𝕜) (j : ℤ) u x = 0) (hxv : ∀ j : ℕ, prod (𝕜 := 𝕜) (j : ℤ) v x = 0) (n : ℕ) :
    prod (𝕜 := 𝕜) (n : ℤ) (prod (𝕜 := 𝕜) (-1) u v) x = 0 := by
  rw [borcherds_normal_order (𝕜 := 𝕜) x n hu hv]
  refine finiteSum_eq_zero fun j => ?_
  rw [← Nat.cast_add, hxv, hxu, map_zero, map_zero, smul_zero, add_zero]

/-- The modes of a derivative on the right. -/
theorem prod_T_right (n : ℤ) (u v : W) :
    prod (𝕜 := 𝕜) n u (T (𝕜 := 𝕜) v) = T (𝕜 := 𝕜) (prod (𝕜 := 𝕜) n u v) + (n : 𝕜) • prod (𝕜 := 𝕜) (n - 1) u v := by
  rw [T_prod, prod_T_left, neg_smul]; abel

/-- If the modes `u₍ₙ₎` with `n ≥ 0` annihilate `v`, then they annihilate `∂v`. -/
theorem prod_T_right_of_killed (h : ∀ n : ℕ, prod (𝕜 := 𝕜) (n : ℤ) u v = 0) (n : ℕ) :
    prod (𝕜 := 𝕜) (n : ℤ) u (T (𝕜 := 𝕜) v) = 0 := by
  rw [prod_T_right, h, map_zero, zero_add]
  rcases n with _ | n
  · rw [Nat.cast_zero, Int.cast_zero, zero_smul]
  · rw [show ((n + 1 : ℕ) : ℤ) - 1 = n by omega, h, smul_zero]

/-- If the modes `u₍ₙ₎` with `n ≥ 0` annihilate `v`, then so do the modes `(∂u)₍ₙ₎`. -/
theorem prod_T_left_of_killed (h : ∀ n : ℕ, prod (𝕜 := 𝕜) (n : ℤ) u v = 0) (n : ℕ) :
    prod (𝕜 := 𝕜) (n : ℤ) (T (𝕜 := 𝕜) u) v = 0 := by
  rw [prod_T_left]
  rcases n with _ | n
  · rw [Nat.cast_zero, Int.cast_zero, neg_zero, zero_smul]
  · rw [show ((n + 1 : ℕ) : ℤ) - 1 = n by omega, h, smul_zero]

/-- The zero mode of an even vector is a derivation of all products. -/
theorem even_deriv (hu : proj (𝕜 := 𝕜) Parity.even u = u) (n : ℤ) (x y : W) :
    prod (𝕜 := 𝕜) 0 u (prod (𝕜 := 𝕜) n x y) =
      prod (𝕜 := 𝕜) n (prod (𝕜 := 𝕜) 0 u x) y + prod (𝕜 := 𝕜) n x (prod (𝕜 := 𝕜) 0 u y) := by
  conv_lhs => rw [← proj_add (𝕜 := 𝕜) x]
  conv_rhs => rw [← proj_add (𝕜 := 𝕜) x]
  simp only [map_add, LinearMap.add_apply, prod_zero_deriv (𝕜 := 𝕜) y n hu (proj_self (𝕜 := 𝕜) _ x),
    Parity.koszulSign_even_left, one_smul]
  abel

/-- The zero mode of an odd vector is an odd derivation of all products. -/
theorem odd_deriv (hu : proj (𝕜 := 𝕜) Parity.odd u = u) (n : ℤ) (x y : W) :
    prod (𝕜 := 𝕜) 0 u (prod (𝕜 := 𝕜) n x y) = prod (𝕜 := 𝕜) n (prod (𝕜 := 𝕜) 0 u x) y +
      prod (𝕜 := 𝕜) n (proj (𝕜 := 𝕜) Parity.even x - proj (𝕜 := 𝕜) Parity.odd x) (prod (𝕜 := 𝕜) 0 u y) := by
  conv_lhs => rw [← proj_add (𝕜 := 𝕜) x]
  conv_rhs => arg 1; rw [← proj_add (𝕜 := 𝕜) x]
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
    prod_zero_deriv (𝕜 := 𝕜) y n hu (proj_self (𝕜 := 𝕜) _ x), Parity.koszulSign_even_right, Parity.koszulSign_odd_odd,
    one_smul, neg_smul]
  abel

end Modes

/-! ### Lie superalgebras by structure constants -/

/-- A finite-dimensional Lie superalgebra with a homogeneous basis `x_a`, given by the parities `|a|` of the basis
elements and by the structure constants in `[x_a, x_b] = ∑_c f_ab^c x_c`. -/
structure SuperLie (I 𝕜 : Type*) [Fintype I] [CommRing 𝕜] where
  /-- The parity `|a|` of the basis element `x_a`. -/
  par : I → Parity
  /-- The structure constant `f_ab^c`. -/
  f : I → I → I → 𝕜
  /-- The bracket is even. -/
  hom : ∀ a b c, f a b c ≠ 0 → par c = par a + par b
  /-- The bracket is super skew-symmetric. -/
  skew : ∀ a b c, f a b c = -(Parity.koszulSign 𝕜 (par a) (par b) * f b a c)
  /-- The Jacobi identity: `[ad x_a, ad x_b] = ad [x_a, x_b]`. -/
  jacobi : ∀ a b k m, ∑ l, f b k l * f a l m - Parity.koszulSign 𝕜 (par a) (par b) * ∑ l, f a k l * f b l m =
    ∑ c, f a b c * f c k m

namespace SuperLie

variable {I 𝕜 : Type*} [Fintype I] [CommRing 𝕜] (g : SuperLie I 𝕜)

/-- The sign `(-1)^{|a||b|}`. -/
def ε (a b : I) : 𝕜 := Parity.koszulSign 𝕜 (g.par a) (g.par b)

/-- The sign `(-1)^{|a|}`. -/
def s (a : I) : 𝕜 := Parity.koszulSign 𝕜 (g.par a) (g.par a)

/-- The Killing form `str(ad x_a ad x_b)`. -/
def killing (a b : I) : 𝕜 := ∑ i, ∑ j, g.s j * (g.f b j i * g.f a i j)

/-- The square of the sign `(-1)^{|a|}` is one. -/
@[simp] theorem s_mul_s (a : I) : g.s a * g.s a = 1 := Parity.koszulSign_mul_self _ _ _

/-- The square of the sign `(-1)^{|a||b|}` is one. -/
theorem ε_mul_self (a b : I) : g.ε a b * g.ε a b = 1 := Parity.koszulSign_mul_self _ _ _

/-- The sign `(-1)^{|a||b|}` is symmetric. -/
theorem ε_comm (a b : I) : g.ε a b = g.ε b a := Parity.koszulSign_comm _ _ _

/-- An equation `x = y` that holds under the condition `|c| = |a| + |b|` may be multiplied with `f_ab^c`. -/
theorem f_mul_congr {a b c : I} {x y : 𝕜} (h : g.par c = g.par a + g.par b → x = y) :
    g.f a b c * x = g.f a b c * y := by
  by_cases hf : g.f a b c = 0
  · rw [hf, zero_mul, zero_mul]
  · rw [h (g.hom a b c hf)]

end SuperLie

/-! ### Invariant forms -/

/-- An even, supersymmetric, invariant bilinear form on a Lie superalgebra, given by its values on the basis. -/
structure Form {I 𝕜 : Type*} [Fintype I] [CommRing 𝕜] (g : SuperLie I 𝕜) where
  /-- The value `κ(x_a, x_b)`. -/
  B : I → I → 𝕜
  /-- The form is even. -/
  even : ∀ a b, B a b ≠ 0 → g.par a = g.par b
  /-- The form is supersymmetric. -/
  symm : ∀ a b, B a b = g.ε a b * B b a
  /-- The form is invariant: `κ([x_a, x_b], x_c) = κ(x_a, [x_b, x_c])`. -/
  inv : ∀ a b c, ∑ l, g.f a b l * B l c = ∑ l, g.f b c l * B a l

/-- The inverse of a form: `∑_c Y_ac κ(x_c, x_b) = δ_ab`. -/
structure Inverse {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [CommRing 𝕜] {g : SuperLie I 𝕜} (κ : Form g) where
  /-- The matrix of the inverse. -/
  Y : I → I → 𝕜
  /-- It is a left inverse. -/
  left : ∀ a b, ∑ c, Y a c * κ.B c b = if a = b then 1 else 0

/-- The difference of two invariant forms. -/
def Form.sub {I 𝕜 : Type*} [Fintype I] [CommRing 𝕜] {g : SuperLie I 𝕜} (κ₁ κ₂ : Form g) : Form g where
  B a b := κ₁.B a b - κ₂.B a b
  even a b h := by
    by_cases h1 : κ₁.B a b = 0
    · exact κ₂.even a b fun h2 => h (by rw [h1, h2, sub_zero])
    · exact κ₁.even a b h1
  symm a b := by rw [κ₁.symm a b, κ₂.symm a b]; ring
  inv a b c := by simp only [mul_sub, Finset.sum_sub_distrib, κ₁.inv, κ₂.inv]

namespace Inverse

variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [CommRing 𝕜] {g : SuperLie I 𝕜} {κ : Form g} (Y : Inverse κ)

/-- The inverse of a form depends only on the values of the form. -/
def congr {κ' : Form g} (h : ∀ a b, κ'.B a b = κ.B a b) : Inverse κ' where
  Y := Y.Y
  left a b := by simp only [h, Y.left]

private theorem mul_eq_one : Matrix.of κ.B * Matrix.of Y.Y = 1 := mul_eq_one_comm.mp <| by
  ext a b; rw [Matrix.mul_apply, Matrix.one_apply]; exact Y.left a b

/-- The left inverse is a right inverse. -/
theorem right (a b : I) : ∑ c, κ.B a c * Y.Y c b = if a = b then 1 else 0 := by
  have h := congrFun (congrFun Y.mul_eq_one a) b
  rwa [Matrix.mul_apply, Matrix.one_apply] at h

private theorem unique {Z : I → I → 𝕜} (h : ∀ a b, ∑ c, Z a c * κ.B c b = if a = b then 1 else 0) (a b : I) :
    Z a b = Y.Y a b := by
  have h1 : Matrix.of Z * Matrix.of κ.B = 1 := by
    ext a b; rw [Matrix.mul_apply, Matrix.one_apply]; exact h a b
  have h2 := left_inv_eq_right_inv h1 Y.mul_eq_one
  exact congrFun (congrFun h2 a) b

/-- The inverse of an even form is even. -/
theorem even {a b : I} (hab : Y.Y a b ≠ 0) : g.par a = g.par b := by
  by_contra hne
  refine hab ?_
  -- the even part of the matrix `Y` is another inverse
  have h := Y.unique (Z := fun a b => if g.par a = g.par b then Y.Y a b else 0) (fun a b => by
    by_cases hp : g.par a = g.par b
    · rw [← Y.left a b]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : κ.B c b = 0
      · rw [hc, mul_zero, mul_zero]
      · rw [ite_eq_left (hp.trans (κ.even c b hc).symm)]
    · rw [ite_eq_right fun h => hp (congrArg g.par h)]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hc : κ.B c b = 0
      · rw [hc, mul_zero]
      · rw [ite_eq_right fun h => hp (h.trans (κ.even c b hc)), zero_mul]) a b
  rw [← h, ite_eq_right hne]

/-- A sign `(-1)^{|l||c|}` may be replaced by `(-1)^{|l||a|}` in front of `Y_ac`. -/
theorem ε_mul (l a c : I) : g.ε l c * Y.Y a c = g.ε l a * Y.Y a c := by
  by_cases h : Y.Y a c = 0
  · rw [h, mul_zero, mul_zero]
  · unfold SuperLie.ε; rw [Y.even h]

/-- The inverse of a supersymmetric form is supersymmetric. -/
theorem symm (a b : I) : Y.Y a b = g.ε a b * Y.Y b a := by
  refine (Y.unique (Z := fun a b => g.ε a b * Y.Y b a) (fun a b => ?_) a b).symm
  have h : ∀ c, g.ε a c * Y.Y c a * κ.B c b = κ.B b c * Y.Y c a := fun c => by
    rw [κ.symm c b]
    by_cases h1 : Y.Y c a = 0
    · rw [h1]; ring
    by_cases h2 : κ.B b c = 0
    · rw [h2]; ring
    have h3 : g.ε a c * g.ε c b = 1 := by
      unfold SuperLie.ε; rw [← Y.even h1, κ.even b c h2]; exact Parity.koszulSign_mul_self _ _ _
    linear_combination Y.Y c a * κ.B b c * h3
  simp only [h, Y.right, eq_comm]

/-- The inverse of an invariant form is invariant. -/
theorem inv (l a m : I) : ∑ c, g.ε l c * (Y.Y a c * g.f l c m) = -∑ c, g.f l c a * Y.Y c m := by
  set A : Matrix I I 𝕜 := Matrix.of fun c p => g.f l c p with hA
  set K : Matrix I I 𝕜 := Matrix.of κ.B with hK
  set Z : Matrix I I 𝕜 := Matrix.of Y.Y with hZ
  set E : Matrix I I 𝕜 := Matrix.diagonal fun c => g.ε l c with hE
  have hKZ : K * Z = 1 := Y.mul_eq_one
  have hEE : E * E = 1 := by
    rw [hE, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg _ (funext fun c => g.ε_mul_self l c)
  -- the invariance of the form
  have h1 : A * K = -(E * (K * A.transpose)) := by
    ext c e
    rw [Matrix.neg_apply, hE, Matrix.diagonal_mul, Matrix.mul_apply, Matrix.mul_apply]
    simp only [hA, hK, Matrix.of_apply, Matrix.transpose_apply]
    have h := κ.inv c l e
    simp only [g.skew c l, neg_mul, mul_assoc, Finset.sum_neg_distrib, ← Finset.mul_sum] at h
    have h3 : g.ε l c * Parity.koszulSign 𝕜 (g.par c) (g.par l) = 1 := by
      rw [show Parity.koszulSign 𝕜 (g.par c) (g.par l) = g.ε l c from g.ε_comm c l, g.ε_mul_self]
    rw [Finset.sum_congr rfl fun p _ => mul_comm (κ.B c p) (g.f l e p), ← h]
    linear_combination -(∑ p, g.f l c p * κ.B p e) * h3
  have h2 : Z * E * A = -(A.transpose * Z) := by
    calc Z * E * A = Z * E * (A * K * Z) := by rw [Matrix.mul_assoc A, hKZ, Matrix.mul_one]
      _ = -(Z * (E * E) * K * A.transpose * Z) := by
        rw [h1]; simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]
      _ = -(A.transpose * Z) := by rw [hEE, Matrix.mul_one, mul_eq_one_comm.mp hKZ, Matrix.one_mul]
  have h3 := congrFun (congrFun h2 a) m
  rw [Matrix.mul_apply, Matrix.neg_apply, Matrix.mul_apply] at h3
  simp only [hE, Matrix.mul_diagonal, hA, hZ, Matrix.of_apply, Matrix.transpose_apply] at h3
  rw [← h3]
  exact Finset.sum_congr rfl fun c _ => by ring

end Inverse

/-! ### Currents -/

/-- Currents of a Lie superalgebra with the form `κ` in a vertex superalgebra: vectors `J_a` of the parity `|a|` with
the products `J_a₍₀₎J_b = ∑_c f_ab^c J_c`, `J_a₍₁₎J_b = κ_ab|0⟩` and `J_a₍ₙ₎J_b = 0` for `n ≥ 2`. -/
structure Currents {I 𝕜 : Type*} [Fintype I] [CommRing 𝕜] [Algebra ℚ 𝕜] {g : SuperLie I 𝕜} (κ : Form g)
    (V : Type*) [AddCommGroup V] [Module 𝕜 V] [VertexSuperAlgebra 𝕜 V] where
  /-- The current `J_a`. -/
  X : I → V
  /-- It has the parity `|a|`. -/
  par : ∀ a, proj (𝕜 := 𝕜) (g.par a) (X a) = X a
  /-- The simple poles are given by the bracket. -/
  zero : ∀ a e, prod (𝕜 := 𝕜) 0 (X a) (X e) = ∑ l, g.f a e l • X l
  /-- The double poles are given by the form. -/
  one : ∀ a e, prod (𝕜 := 𝕜) 1 (X a) (X e) = κ.B a e • vac (𝕜 := 𝕜)
  /-- There are no poles of higher order. -/
  high : ∀ (a e : I) (n : ℕ), 2 ≤ n → prod (𝕜 := 𝕜) (n : ℤ) (X a) (X e) = 0

/-- The image of currents under a homomorphism. -/
def Currents.map {I 𝕜 V W : Type*} [Fintype I] [CommRing 𝕜] [Algebra ℚ 𝕜] {g : SuperLie I 𝕜} {κ : Form g}
    [AddCommGroup V] [Module 𝕜 V] [VertexSuperAlgebra 𝕜 V] [AddCommGroup W] [Module 𝕜 W] [VertexSuperAlgebra 𝕜 W]
    (φ : VertexAlgHom 𝕜 V W) (X : Currents κ V) : Currents κ W where
  X a := φ (X.X a)
  par a := by rw [← φ.map_proj, X.par]
  zero a e := by rw [← φ.map_prod, X.zero, map_sum]; exact Finset.sum_congr rfl fun l _ => by rw [map_smul]
  one a e := by rw [← φ.map_prod, X.one, map_smul, φ.map_vac]
  high a e n hn := by rw [← φ.map_prod, X.high a e n hn, map_zero]

end W1Infinity.BRST.Cohomology
