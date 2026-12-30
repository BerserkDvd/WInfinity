module

public import VertexAlgebraTools.AffineAlgebras.GhostCurrents

import Mathlib.Tactic.LinearCombination

/-!
# The hatted currents of a graded Lie superalgebra

Let `𝔤` be a Lie superalgebra with a homogeneous basis `x_a`, `[x_a, x_b] = ∑_c f_ab^c x_c`, and with a grading of the
basis by integers, that is, `deg x_c = deg x_a + deg x_b` if `f_ab^c ≠ 0`. Let `𝔪` be the span of the basis vectors of
positive degree and `𝔭` the span of the basis vectors of degree `≤ 0`. Both are subalgebras. The Lie superalgebra `𝔪` is
`posPart g deg hdeg`. The complex contains currents `Y_x` of `𝔤` with an invariant form `κ`, and ghosts `b_i`, `c^i`
only for the basis of `𝔪`. This situation is described by `HatData`. The hatted currents are

    Ŷ_x = Y_x + (-1)^{|x|} ∑ f_xi^j b_j₍₋₁₎c^i,     where `i` and `j` run over the basis of `𝔪`      (`HatData.hat`).

* `hat_zero`, `hat_pos`: for `x, y ∈ 𝔭` the hatted currents have the operator products of currents of `𝔭`,

      Ŷ_x(z)Ŷ_y(w) ~ (κ(x,y) + str_𝔪(ad x ad y))/(z-w)² + Ŷ_{[x,y]}(w)/(z-w),

  where the supertrace is taken over `𝔤/𝔭 ≅ 𝔪`. With `posTrace x y` in its place the formula for the double pole holds
  for all `x, y ∈ 𝔤`. For `x ∈ 𝔪`, `y ∈ 𝔭` the simple pole contains an additional term (`hat_zero_general`).
* `hat_c`, `c_hat`, `b_hat`: the products with the ghosts. The ghosts `c` transform in the representation of `𝔭` that is
  dual to `𝔤/𝔭`.

*Proof.* The space `𝔤/𝔭` is a module of `𝔭`, and it has the basis of `𝔪`. So the second term of `Ŷ_x` is the ghost
current of this module. The products of such currents are known (`GhostFields.matrixCurrent_zero`,
`GhostFields.matrixCurrent_pos`), and the module property is the Jacobi identity of `𝔤` (`commutator`).

For simple `𝔤` the first statement is in V. Kac, S.-S. Roan, M. Wakimoto, arXiv:math-ph/0302015, Theorem 2.4(c). For
simple Lie algebras it is (2.17) of J. de Boer and T. Tjin, arXiv:hep-th/9302006, where the currents have this name, and
for Lie superalgebras (8) of A. Sevrin and W. Troost, arXiv:hep-th/9306033. The action of the BRST operator of `𝔪` is in
`BRST.DrinfeldSokolovCharge`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.DrinfeldSokolov

open VertexSuperAlgebra LinearOPE

variable {X 𝕜 : Type*} [Fintype X] [CommRing 𝕜] {g : SuperLie X 𝕜} {deg : X → ℤ} [Fintype {x // 0 < deg x}]

/-! ### The part of positive degree -/

/-- A sum over the basis is the sum over the basis vectors of positive degree and the sum over the other ones. -/
theorem sum_split {M : Type*} [AddCommMonoid M] (u : X → M) :
    ∑ l, u l = ∑ l : {x // 0 < deg x}, u l.1 + ∑ l, if deg l ≤ 0 then u l else 0 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l => 0 < deg l) u,
    ← Finset.sum_subtype (Finset.univ.filter fun x => 0 < deg x) (fun x => by simp) u, Finset.sum_filter (s := _)
      (p := fun l => ¬ 0 < deg l)]
  simp only [not_lt]

/-- A sum over the basis vectors of positive degree is the sum over the whole basis, if the other terms vanish. -/
theorem sum_pos {M : Type*} [AddCommMonoid M] (u : X → M) (h : ∀ x, ¬ 0 < deg x → u x = 0) :
    ∑ l : {x // 0 < deg x}, u l.1 = ∑ x, u x := by
  rw [sum_split (deg := deg) u, Finset.sum_eq_zero (s := Finset.univ) (f := fun l => if deg l ≤ 0 then u l else 0)
    fun x _ => ?_, add_zero]
  split_ifs with hx
  · exact h x (not_lt.mpr hx)
  · rfl

variable (g deg) in
/-- **The subalgebra** `𝔪` of the basis vectors of positive degree. -/
def posPart (hdeg : ∀ a b c, g.f a b c ≠ 0 → deg c = deg a + deg b) : SuperLie {x // 0 < deg x} 𝕜 where
  par a := g.par a.1
  f a b c := g.f a.1 b.1 c.1
  hom a b c := g.hom a.1 b.1 c.1
  skew a b c := g.skew a.1 b.1 c.1
  jacobi a b k m := by
    have h : ∀ (a b : {x // 0 < deg x}) x, ¬ 0 < deg x → g.f a.1 b.1 x = 0 := fun a b x hx => by
      by_contra h
      exact hx (by rw [hdeg _ _ _ h]; exact add_pos a.2 b.2)
    rw [sum_pos (fun l => g.f b.1 k.1 l * g.f a.1 l m.1) fun x hx => by rw [h b k x hx, zero_mul],
      sum_pos (fun l => g.f a.1 k.1 l * g.f b.1 l m.1) fun x hx => by rw [h a k x hx, zero_mul],
      sum_pos (fun l => g.f a.1 b.1 l * g.f l k.1 m.1) fun x hx => by rw [h a b x hx, zero_mul]]
    exact g.jacobi a.1 b.1 k.1 m.1

variable (g deg) in
/-- The matrix of `ad x` on the span of the basis vectors of positive degree. Only the components of positive degree of
the bracket are taken. -/
def posMatrix (x : X) (i j : {x // 0 < deg x}) : 𝕜 := g.f x i.1 j.1

variable (g deg) in
/-- The supertrace of the product of the matrices `posMatrix` of `ad x` and `ad y` on the part of positive degree. -/
def posTrace (x y : X) : 𝕜 :=
  ∑ i : {x // 0 < deg x}, ∑ j : {x // 0 < deg x}, g.s j.1 * (g.f y j.1 i.1 * g.f x i.1 j.1)

variable (g deg) in
/-- The matrix of `ad x ad y` on the span of the basis vectors of positive degree, where only the components of degree
`≤ 0` of the intermediate vectors are taken. It vanishes if `x` has a degree `≤ 0`. -/
def lowerMatrix (x y : X) (k m : {x // 0 < deg x}) : 𝕜 := ∑ l, if deg l ≤ 0 then g.f y k.1 l * g.f x l m.1 else 0

/-- **The Jacobi identity on the part of positive degree.** The supercommutator of the matrices of `ad x` and `ad y`,
for `y` of degree `≤ 0`, is the matrix of `ad [x,y]` minus the contribution `lowerMatrix` of the intermediate vectors
of degree `≤ 0`. -/
private theorem commutator (hdeg : ∀ a b c, g.f a b c ≠ 0 → deg c = deg a + deg b) (x : X) {y : X} (hy : deg y ≤ 0)
    (k m : {x // 0 < deg x}) :
    ∑ l, posMatrix g deg y k l * posMatrix g deg x l m -
        Parity.koszulSign 𝕜 (g.par x) (g.par y) * ∑ l, posMatrix g deg x k l * posMatrix g deg y l m =
      ∑ c, g.f x y c * posMatrix g deg c k m - lowerMatrix g deg x y k m := by
  have h := g.jacobi x y k.1 m.1
  rw [sum_split (deg := deg) fun l => g.f y k.1 l * g.f x l m.1,
    sum_split (deg := deg) fun l => g.f x k.1 l * g.f y l m.1,
    Finset.sum_eq_zero (s := Finset.univ) (f := fun l => if deg l ≤ 0 then g.f x k.1 l * g.f y l m.1 else 0)
      fun l _ => ?_, add_zero] at h
  · simp only [posMatrix, lowerMatrix]
    linear_combination h
  · split_ifs with hl
    · by_contra h0
      have h1 := hdeg _ _ _ (right_ne_zero_of_mul h0)
      have h2 := m.2
      omega
    · rfl

/-! ### The hatted currents -/

variable [DecidableEq {x // 0 < deg x}] [Algebra ℚ 𝕜]

/-- **The data for the hatted currents**: currents `Y` of the graded Lie superalgebra `g` in a vertex superalgebra, and
ghosts for the subalgebra of the basis vectors of positive degree that commute with them. -/
structure HatData (κ : InvariantForm g) (deg : X → ℤ) [Fintype {x // 0 < deg x}] [DecidableEq {x // 0 < deg x}]
    (hdeg : ∀ a b c, g.f a b c ≠ 0 → deg c = deg a + deg b) (W : Type*) [AddCommGroup W] [Module 𝕜 W]
    [VertexSuperAlgebra 𝕜 W] where
  /-- The ghosts for the basis vectors of positive degree. -/
  F : GhostFields (posPart g deg hdeg) W
  /-- The currents of `g`. -/
  Y : AffineCurrents κ W
  /-- The ghosts `b` commute with the currents. -/
  bY : ∀ a x (n : ℕ), prod (𝕜 := 𝕜) (n : ℤ) (F.b a) (Y.X x) = 0
  /-- The ghosts `c` commute with the currents. -/
  cY : ∀ a x (n : ℕ), prod (𝕜 := 𝕜) (n : ℤ) (F.c a) (Y.X x) = 0

namespace HatData

variable {W : Type*} [AddCommGroup W] [Module 𝕜 W] [VertexSuperAlgebra 𝕜 W] {κ : InvariantForm g}
  {hdeg : ∀ a b c, g.f a b c ≠ 0 → deg c = deg a + deg b} (S : HatData κ deg hdeg W)

/-- **The hatted current** `Ŷ_x = Y_x + (-1)^{|x|} ∑ f_xi^j b_j₍₋₁₎c^i`, where `i` and `j` run over the basis vectors of
positive degree. -/
def hat (x : X) : W := S.Y.X x + S.F.matrixCurrent (g.par x) (posMatrix g deg x)

omit [DecidableEq {x // 0 < deg x}] [Algebra ℚ 𝕜] in
variable (deg hdeg) in
/-- The matrix of `ad x` has the parity of `x`. -/
private theorem homog (x : X) : (posPart g deg hdeg).IsHomogMatrix (g.par x) (posMatrix g deg x) := fun i j =>
  g.hom x i.1 j.1

/-- The hatted current of `x` has the parity of `x`. -/
theorem hat_par (x : X) : proj (𝕜 := 𝕜) (g.par x) (S.hat x) = S.hat x := by
  rw [hat, map_add, S.Y.par, S.F.matrixCurrent_par (homog deg hdeg x)]

/-- The ghost currents of matrices commute with the currents of `𝔤`. -/
private theorem cross (r : Parity) (R : {x // 0 < deg x} → {x // 0 < deg x} → 𝕜) (x : X) (n : ℕ) :
    prod (𝕜 := 𝕜) (n : ℤ) (S.F.matrixCurrent r R) (S.Y.X x) = 0 :=
  S.F.matrixCurrent_eq_zero r R (fun a => S.bY a x) (fun a => S.cY a x) n

/-- The currents and their ghost parts do not interact. -/
private theorem hat_prod (x y : X) (n : ℕ) : prod (𝕜 := 𝕜) (n : ℤ) (S.hat x) (S.hat y) =
    prod (𝕜 := 𝕜) (n : ℤ) (S.Y.X x) (S.Y.X y) +
      prod (𝕜 := 𝕜) (n : ℤ) (S.F.matrixCurrent (g.par x) (posMatrix g deg x))
        (S.F.matrixCurrent (g.par y) (posMatrix g deg y)) := by
  have h1 := super_prod_nonneg_symm (S.F.matrixCurrent_par (homog deg hdeg y)) (S.Y.par x) (S.cross _ _ x) n
  rw [hat, hat, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, S.cross, h1, zero_add, add_zero]

/-- **The simple poles for `y` of degree `≤ 0` and arbitrary `x`**: `Ŷ_x₍₀₎Ŷ_y` is the hatted current of `[x,y]` minus
the current of the matrix `lowerMatrix g deg x y`. -/
theorem hat_zero_general (x : X) {y : X} (hy : deg y ≤ 0) : prod (𝕜 := 𝕜) 0 (S.hat x) (S.hat y) =
    ∑ c, g.f x y c • S.hat c - S.F.matrixCurrent (g.par x + g.par y) (lowerMatrix g deg x y) := by
  have h1 := S.hat_prod x y 0
  rw [Nat.cast_zero, S.Y.zero, S.F.matrixCurrent_zero (homog deg hdeg x) (homog deg hdeg y)] at h1
  rw [h1, show (fun k m => ∑ l, posMatrix g deg y k l * posMatrix g deg x l m -
      Parity.koszulSign 𝕜 (g.par x) (g.par y) * ∑ l, posMatrix g deg x k l * posMatrix g deg y l m) = fun k m =>
      (∑ c, g.f x y c * posMatrix g deg c k m) - lowerMatrix g deg x y k m from
    funext fun k => funext fun m => commutator hdeg x hy k m, S.F.matrixCurrent_sub, S.F.matrixCurrent_sum,
    ← add_sub_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hat, smul_add]
  congr 1
  by_cases h0 : g.f x y c = 0
  · rw [h0, zero_smul, zero_smul]
  · rw [g.hom x y c h0]

/-- **The simple poles**: for `x`, `y` of degree `≤ 0` one has `Ŷ_x₍₀₎Ŷ_y = ∑ f_xy^c Ŷ_c`. -/
theorem hat_zero {x y : X} (hx : deg x ≤ 0) (hy : deg y ≤ 0) :
    prod (𝕜 := 𝕜) 0 (S.hat x) (S.hat y) = ∑ c, g.f x y c • S.hat c := by
  have h0 : lowerMatrix g deg x y = fun _ _ => 0 := funext fun k => funext fun m => Finset.sum_eq_zero fun l _ => by
    split_ifs with hl
    · by_contra h0
      have h1 := hdeg _ _ _ (right_ne_zero_of_mul h0)
      have h2 := m.2
      omega
    · rfl
  rw [S.hat_zero_general x hy, h0]
  simp [GhostFields.matrixCurrent]

/-- **The double poles**: `Ŷ_x₍₁₎Ŷ_y` is the multiple `κ(x,y) + posTrace x y` of the vacuum. For `x, y` of degree `≤ 0`
the number `posTrace x y` is the supertrace of `ad x ad y` on the part of positive degree. There are no higher poles. -/
theorem hat_pos (x y : X) (n : ℕ) (hn : 1 ≤ n) : prod (𝕜 := 𝕜) (n : ℤ) (S.hat x) (S.hat y) =
    if n = 1 then (κ.B x y + posTrace g deg x y) • vac (𝕜 := 𝕜) else 0 := by
  rw [S.hat_prod, S.F.matrixCurrent_pos (homog deg hdeg x) (homog deg hdeg y) n hn]
  by_cases h1 : n = 1
  · subst h1
    rw [ite_eq_left rfl, ite_eq_left rfl, Nat.cast_one, S.Y.one, add_smul]
    rfl
  · rw [ite_eq_right h1, ite_eq_right h1, S.Y.high x y n (by omega), add_zero]

/-! ### Products with the ghosts -/

/-- The products `Ŷ_x₍ₙ₎c^d`. -/
theorem hat_c (x : X) (d : {x // 0 < deg x}) (n : ℕ) : prod (𝕜 := 𝕜) (n : ℤ) (S.hat x) (S.F.c d) =
    if n = 0 then -Parity.koszulSign 𝕜 (g.par x) (g.par d.1) • ∑ i, g.f x i.1 d.1 • S.F.c i else 0 := by
  rw [hat, map_add, LinearMap.add_apply, super_prod_nonneg_symm (S.F.c_par d) (S.Y.par x) (S.cY d x), zero_add,
    S.F.matrixCurrent_c (homog deg hdeg x)]
  rfl

/-- The products `c^d₍ₙ₎Ŷ_x`. -/
theorem c_hat (x : X) (d : {x // 0 < deg x}) (n : ℕ) : prod (𝕜 := 𝕜) (n : ℤ) (S.F.c d) (S.hat x) =
    if n = 0 then g.s x • ∑ i, g.f x i.1 d.1 • S.F.c i else 0 := by
  rw [hat, map_add, S.cY, zero_add, S.F.c_matrixCurrent (homog deg hdeg x)]
  rfl

/-- The products `b_d₍ₙ₎Ŷ_x`. -/
theorem b_hat (x : X) (d : {x // 0 < deg x}) (n : ℕ) : prod (𝕜 := 𝕜) (n : ℤ) (S.F.b d) (S.hat x) =
    if n = 0 then ∑ l, g.f d.1 x l.1 • S.F.b l else 0 := by
  rw [hat, map_add, S.bY, zero_add, S.F.b_matrixCurrent (homog deg hdeg x), Finset.smul_sum]
  simp only [smul_smul, g.skew d.1 x, Parity.koszulSign_comm 𝕜 (g.par d.1), neg_mul]
  rfl

/-- The hatted currents have the ghost number zero. -/
theorem num_hat (x : X) : S.F.num (S.hat x) = 0 := by
  rw [hat, map_add, S.F.num_matrixCurrent, S.F.num_eq_zero (fun a => S.bY a x) (fun a => S.cY a x), add_zero]

end HatData

end VertexAlgebraTools.DrinfeldSokolov
