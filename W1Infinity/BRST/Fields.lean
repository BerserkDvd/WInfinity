module

public import W1Infinity.BRST.Weights
public import W1Infinity.Boxes.PlanePartition

/-!
# The fields of low spin in the cosets, and the numbers that belong to them

Let `I` be a finite set of indices with parities `p`, let `N` and `L` be the numbers of even and odd indices, and
`d = N - L`. This file contains the definitions that the comparison of the cosets with the corner algebras uses.

* `cosetBox p = (L, N, N)` and `oneBox p = (L, N, N + 1)` are the labels of the corner algebras.
* `matterJ'`, `matterT'`, `matterV'` are explicit elements of spin one, two, three, formed with currents `A_ab` of
  `𝔤𝔩(N|L)` of level `Ψ` and `N` symplectic bosons and `L` fermions `y_a`, `x_a`. They commute with the total currents
  `A_ab + y_a x_b`.
* `oneJ'`, `oneT'`, `oneV'` are explicit elements of the affine algebra of `𝔤𝔩(N+1|L)` that commute with the currents of
  `𝔤𝔩(N|L)`. The additional even index is `none`.
* `cosetJ`, `cosetT`, `cosetV` and `oneJ`, `oneT`, `oneV` are the normalized elements in the universal algebras
  `Matter p Ψ` and `VGl (oneParity p) Ψ`, and `oneCoset p Ψ` is the commutant of `𝔤𝔩(M|L)` in the second one.
* `copJ`, `copT`, `copV` are the formulas for the coproduct of `J`, `T`, `V`.
* `lineJ`, `lineT`, `lineV` are the same elements as `matterJ'`, `matterT'`, `matterV'` for one index, in the
  homogeneous normalization with parameters `ε₁`, `ε₂`. They make sense for `ε₁ = 0`.

In these formulas `⊙` is the normal ordered product `a ⊙ b = a₍₋₁₎b`, and products are nested to the right.

The elements are defined for arbitrary families of vectors `A`, `y`, `x` or `F` in a vertex superalgebra. A homomorphism
maps them to the same expressions in the images of the vectors (`map_matterJ'`, …, `map_oneV'`). The conformal weights
of `T` and `V` are two and three (`IsWeightFamily.matterT'`, …, `IsWeightFamily.oneV'`); that `J` has the weight one is
clear.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open scoped TensorProduct

/-! ### Labels and levels -/

section Labels

variable {I : Type*} [Fintype I]

/-- The box `(L, N, N)` of the coset for `N = M`. -/
def cosetBox (p : I → Parity) : Box := ![oddCount p, evenCount p, evenCount p]

/-- The box `(L, M, M + 1)` of the coset of `𝔤𝔩(M|L)` in `𝔤𝔩(M+1|L)`, where `p` are the parities for `𝔤𝔩(M|L)`. -/
def oneBox (p : I → Parity) : Box := ![oddCount p, evenCount p, evenCount p + 1]

end Labels

variable {R : Type*} [CommRing R] [Algebra ℚ R] {W : Type*} [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W]

/-! ### The elements for `N = M` -/

section Matter

variable {I : Type*} [Fintype I]

local infixr:75 " ⊙ " => prod (𝕜 := R) (V := W) (-1)
local notation "∂" => T (𝕜 := R) (V := W)

/-- The sign `(-1)^{|a||b|}`. -/
def sg (R : Type*) [CommRing R] (p : I → Parity) (a b : I) : R := Parity.koszulSign R (p a) (p b)

variable (R) in
/-- `Ψ(Ψ-1) J = Ψ ∑ y_a x_a + ∑ A_aa`. -/
def matterJ' (Ψ : R) (A : I × I → W) (ψ : I ⊕ I → W) : W :=
  Ψ • ∑ a, ψ (.inr a) ⊙ ψ (.inl a) + ∑ a, A (a, a)

variable (R) in
/-- `2Ψ(Ψ-1) T`. -/
def matterT' (p : I → Parity) (Ψ : R) (A : I × I → W) (ψ : I ⊕ I → W) : W :=
  let y := fun a => ψ (.inr a)
  let x := fun a => ψ (.inl a)
  (Ψ * (Ψ - 1 - sdim R p)) • ∑ a, (∂ (y a) ⊙ x a - y a ⊙ ∂ (x a)) -
    ∑ a, ∑ b, sg R p b b • A (a, b) ⊙ A (b, a) - (2 * Ψ) • ∑ a, ∑ b, sg R p b b • A (a, b) ⊙ y b ⊙ x a -
    Ψ • ∑ a, ∑ b, sg R p a b • y a ⊙ y b ⊙ x a ⊙ x b

variable (R) in
/-- `6Ψ(Ψ-1) V`. -/
def matterV' (p : I → Parity) (Ψ : R) (A : I × I → W) (ψ : I ⊕ I → W) : W :=
  let y := fun a => ψ (.inr a)
  let x := fun a => ψ (.inl a)
  let d := sdim R p
  (2 : R) • ∑ a, ∑ b, ∑ c, (sg R p b b * sg R p c c) • A (a, b) ⊙ A (b, c) ⊙ A (c, a) +
    (6 * Ψ) • ∑ a, ∑ b, ∑ c, (sg R p b b * sg R p c c) • A (a, b) ⊙ A (b, c) ⊙ y c ⊙ x a +
    (3 * Ψ) • ∑ a, ∑ b, ∂ (A (a, a)) ⊙ y b ⊙ x b -
    (3 * d * Ψ) • ∑ a, ∑ b, sg R p b b • ∂ (A (a, b)) ⊙ y b ⊙ x a +
    (6 * Ψ) • ∑ a, ∑ b, ∑ c, (sg R p a c * sg R p b b) • A (a, b) ⊙ y b ⊙ y c ⊙ x a ⊙ x c +
    (3 * Ψ * (2 + d - 2 * Ψ)) • ∑ a, ∑ b, sg R p b b • (A (a, b) ⊙ ∂ (y b) ⊙ x a - A (a, b) ⊙ y b ⊙ ∂ (x a)) +
    (3 * Ψ) • ∑ a, ∑ b, (A (a, a) ⊙ ∂ (y b) ⊙ x b - A (a, a) ⊙ y b ⊙ ∂ (x b)) +
    (2 * Ψ) • ∑ a, ∑ b, ∑ c, (sg R p a b * sg R p a c * sg R p b c) • y a ⊙ y b ⊙ y c ⊙ x a ⊙ x b ⊙ x c +
    (3 * Ψ * (2 + d - Ψ)) • ∑ a, ∑ b, sg R p a b • (∂ (y a) ⊙ y b ⊙ x a ⊙ x b - y a ⊙ y b ⊙ ∂ (x a) ⊙ x b) +
    (oneHalf R * (Ψ * (2 + 3 * d + d ^ 2 - 3 * Ψ - 3 * d * Ψ + 2 * Ψ ^ 2))) •
      ∑ a, (∂ (∂ (y a)) ⊙ x a - (4 : R) • ∂ (y a) ⊙ ∂ (x a) + y a ⊙ ∂ (∂ (x a))) +
    (∑ a, ∑ b, ∂ (A (a, a)) ⊙ A (b, b) - d • ∑ a, ∑ b, sg R p b b • ∂ (A (a, b)) ⊙ A (b, a))

end Matter

/-! ### The elements for one index -/

section Line

local infixr:75 " ⊙ " => prod (𝕜 := R) (V := W) (-1)
local notation "∂" => T (𝕜 := R) (V := W)

/-- `J` for one index with the current `h = ε₁A` and the pair `y`, `x`. Here `e = 1/(ε₂ε₃)`. -/
def lineJ (ε₂ e : R) (h y x : W) : W := e • (ε₂ • y ⊙ x - h)

/-- `T` for one index of the parity `q`. -/
def lineT (q : Parity) (ε₁ ε₂ e : R) (h y x : W) : W :=
  (oneHalf R * e) • (sgn R q • h ⊙ h - (2 * ε₂ * sgn R q) • h ⊙ y ⊙ x - (ε₁ * ε₂ * sgn R q) • y ⊙ y ⊙ x ⊙ x -
    (ε₂ ^ 2 + (1 + sgn R q) * (ε₁ * ε₂)) • (∂ y ⊙ x - y ⊙ ∂ x))

/-- `V` for one index of the parity `q`. -/
def lineV (q : Parity) (ε₁ ε₂ e : R) (h y x : W) : W :=
  (algebraMap ℚ R (1 / 6) * e) • (-((2 : R) • h ⊙ h ⊙ h) + (6 * ε₂) • h ⊙ h ⊙ y ⊙ x +
    (6 * ε₁ * ε₂) • h ⊙ y ⊙ y ⊙ x ⊙ x +
    (6 * (1 + sgn R q) * (ε₁ * ε₂) + 6 * sgn R q * ε₂ ^ 2) • (h ⊙ ∂ y ⊙ x - h ⊙ y ⊙ ∂ x) +
    (2 * sgn R q * (ε₁ ^ 2 * ε₂)) • y ⊙ y ⊙ y ⊙ x ⊙ x ⊙ x +
    ((6 * sgn R q + 3) * (ε₁ ^ 2 * ε₂) + 3 * sgn R q * (ε₁ * ε₂ ^ 2)) • (∂ y ⊙ y ⊙ x ⊙ x - y ⊙ y ⊙ ∂ x ⊙ x) +
    (oneHalf R * (3 * (1 + sgn R q) * (ε₁ ^ 2 * ε₂ + ε₁ * ε₂ ^ 2) + 2 * ε₂ ^ 3)) •
      (∂ (∂ y) ⊙ x - (4 : R) • ∂ y ⊙ ∂ x + y ⊙ ∂ (∂ x)))

end Line

/-! ### The elements for `N = M + 1` -/

section One

variable {I : Type*} [Fintype I]

local infixr:75 " ⊙ " => prod (𝕜 := R) (V := W) (-1)
local notation "∂" => T (𝕜 := R) (V := W)

variable (R) in
/-- `Ψ(Ψ-1) J = ∑ F_ii - (Ψ-1) F_oo` for currents `F` of `𝔤𝔩(M+1|L)` with the additional index `o = none`. -/
def oneJ' (Ψ : R) (F : Option I × Option I → W) : W :=
  ∑ a : I, F (some a, some a) - (Ψ - 1) • F (none, none)

variable (R) in
/-- `2Ψ(Ψ-1) T`. -/
def oneT' (p : I → Parity) (Ψ : R) (F : Option I × Option I → W) : W :=
  let u := F (none, none)
  let P := fun a : I => F (some a, none)
  let Q := fun a : I => F (none, some a)
  let A := fun a b : I => F (some a, some b)
  (Ψ - 1) • u ⊙ u + (2 * (Ψ - 1)) • ∑ a, P a ⊙ Q a - ∑ a, ∑ b, sg R p b b • A a b ⊙ A b a +
    (sdim R p * (Ψ - 1)) • ∂ u - (Ψ - 1) • ∑ a, ∂ (A a a)

variable (R) in
/-- `12Ψ(Ψ-1) V`. -/
def oneV' (p : I → Parity) (Ψ : R) (F : Option I × Option I → W) : W :=
  let u := F (none, none)
  let P := fun a : I => F (some a, none)
  let Q := fun a : I => F (none, some a)
  let A := fun a b : I => F (some a, some b)
  let d := sdim R p
  (4 : R) • ∑ a, ∑ b, ∑ c, (sg R p b b * sg R p c c) • A a b ⊙ A b c ⊙ A c a +
    (2 : R) • ∑ a, ∑ b, ∂ (A a a) ⊙ A b b + (6 * Ψ - 6 - 2 * d) • ∑ a, ∑ b, sg R p b b • ∂ (A a b) ⊙ A b a -
    (4 * (Ψ - 1)) • u ⊙ u ⊙ u - (12 * (Ψ - 1)) • ∑ a, u ⊙ P a ⊙ Q a - (6 * d * (Ψ - 1)) • ∂ u ⊙ u +
    (6 * (Ψ - 1)) • ∑ a, (u ⊙ ∂ (A a a) - ∂ u ⊙ A a a) +
    (6 * (Ψ - 1) * (1 + d - Ψ)) • ∑ a, (P a ⊙ ∂ (Q a) - ∂ (P a) ⊙ Q a) +
    (oneHalf R * (2 * d * (Ψ - 1) * (1 - d - Ψ))) • ∂ (∂ u) +
    (oneHalf R * (2 * (Ψ - 1) * (Ψ - 1 + d))) • ∑ a, ∂ (∂ (A a a)) -
    (12 * (Ψ - 1)) • ∑ a, ∑ b, sg R p b b • P a ⊙ Q b ⊙ A b a

end One

/-! ### Pure tensors -/

section Tensor

variable {W' : Type*} [AddCommGroup W'] [Module R W'] [VertexSuperAlgebra R W']

/-- The derivative of a vector of the first factor of a tensor product. -/
theorem T_tmul_vac (a : W) :
    T (𝕜 := R) (a ⊗ₜ[R] vac (𝕜 := R) (V := W')) = T (𝕜 := R) a ⊗ₜ[R] vac (𝕜 := R) :=
  ((CosetInvariants.tensorInlHom (𝕜 := R) (V := W) (W := W')).map_T a).symm

/-- The derivative of a vector of the second factor of a tensor product. -/
theorem T_vac_tmul (b : W') :
    T (𝕜 := R) (vac (𝕜 := R) (V := W) ⊗ₜ[R] b) = vac (𝕜 := R) ⊗ₜ[R] T (𝕜 := R) b :=
  ((CosetInvariants.tensorInrHom (𝕜 := R) (V := W) (W := W')).map_T b).symm

end Tensor

/-! ### Homomorphisms and weights -/

section Homomorphisms

variable {W' : Type*} [AddCommGroup W'] [Module R W'] [VertexSuperAlgebra R W'] (f : VertexAlgHom R W W') {I : Type*}
  [Fintype I] (p : I → Parity) (Ψ : R)

section Matter

variable (A : I × I → W) (ψ : I ⊕ I → W)

/-- A homomorphism maps `Ψ(Ψ-1) J` for `N = M` to the same expression in the images of the currents and pairs. -/
theorem map_matterJ' : f (matterJ' R Ψ A ψ) = matterJ' R Ψ (fun x => f (A x)) fun a => f (ψ a) := by
  simp only [matterJ', map_add, map_smul, map_sum, VertexAlgHom.map_prod]

/-- A homomorphism maps `2Ψ(Ψ-1) T` for `N = M` to the same expression in the images of the currents and pairs. -/
theorem map_matterT' : f (matterT' R p Ψ A ψ) = matterT' R p Ψ (fun x => f (A x)) fun a => f (ψ a) := by
  simp only [matterT', map_sub, map_smul, map_sum, VertexAlgHom.map_prod, VertexAlgHom.map_T]

/-- A homomorphism maps `6Ψ(Ψ-1) V` for `N = M` to the same expression in the images of the currents and pairs. -/
theorem map_matterV' : f (matterV' R p Ψ A ψ) = matterV' R p Ψ (fun x => f (A x)) fun a => f (ψ a) := by
  simp only [matterV', map_add, map_sub, map_smul, map_sum, VertexAlgHom.map_prod, VertexAlgHom.map_T]

end Matter

variable (F : Option I × Option I → W)

/-- A homomorphism maps `Ψ(Ψ-1) J` for `N = M + 1` to the same expression in the images of the currents. -/
theorem map_oneJ' : f (oneJ' R Ψ F) = oneJ' R Ψ fun x => f (F x) := by
  simp only [oneJ', map_sub, map_sum, map_smul]

/-- A homomorphism maps `2Ψ(Ψ-1) T` for `N = M + 1` to the same expression in the images of the currents. -/
theorem map_oneT' : f (oneT' R p Ψ F) = oneT' R p Ψ fun x => f (F x) := by
  simp only [oneT', map_add, map_sub, map_sum, map_smul, VertexAlgHom.map_prod, VertexAlgHom.map_T]

/-- A homomorphism maps `12Ψ(Ψ-1) V` for `N = M + 1` to the same expression in the images of the currents. -/
theorem map_oneV' : f (oneV' R p Ψ F) = oneV' R p Ψ fun x => f (F x) := by
  simp only [oneV', map_add, map_sub, map_sum, map_smul, VertexAlgHom.map_prod, VertexAlgHom.map_T]

end Homomorphisms

section Weights

/-- The subspaces `w n` behave under normal ordered products and derivatives as the spaces of the vectors of the weight
`n/2`. -/
structure IsWeightFamily (w : ℕ → Submodule R W) : Prop where
  prod : ∀ {a b c : ℕ} {x y : W}, x ∈ w a → y ∈ w b → c = a + b → prod (𝕜 := R) (-1) x y ∈ w c
  T : ∀ {a c : ℕ} {x : W}, x ∈ w a → c = a + 2 → T (𝕜 := R) x ∈ w c

/-- The vectors of the weights `n/2` in the vertex superalgebra of a list of operator products `D`. In units of `1/2`
the translation operator has the weight `2`. -/
theorem LinearOPE.Weight.isWeightFamily {K G : Type*} [Field K] [Algebra ℚ K] {D : LinearOPE K G} (u : Weight D)
    (hu : u.scale = 2) : IsWeightFamily fun n => u.wtSpace n where
  prod hx hy hc := u.prod_mem_wtSpace hx hy (by rw [hc]; push_cast; ring)
  T hx hc := by
    rw [← prod_neg_two_vac]
    exact u.prod_mem_wtSpace hx u.vac_mem_wtSpace (by rw [hc, hu]; push_cast; ring)

namespace IsWeightFamily

variable {w : ℕ → Submodule R W} (hw : IsWeightFamily w) {I : Type*} [Fintype I] (p : I → Parity) (Ψ : R)

include hw

section Matter

variable {A : I × I → W} {ψ : I ⊕ I → W} (hA : ∀ x, A x ∈ w 2) (hψ : ∀ a, ψ a ∈ w 1)

include hA hψ

/-- The element `T` for `N = M` has the weight two, if the currents have the weight one and the pairs `1/2`. -/
theorem matterT' : matterT' R p Ψ A ψ ∈ w 4 := by
  dsimp only [BRST.matterT']
  repeat' first
    | apply Submodule.sub_mem | apply Submodule.smul_mem | refine Submodule.sum_mem _ fun _ _ => ?_
  all_goals
    repeat' first | exact hA _ | exact hψ _ | apply hw.T | apply hw.prod
  all_goals rfl

/-- The element `V` for `N = M` has the weight three, if the currents have the weight one and the pairs `1/2`. -/
theorem matterV' : matterV' R p Ψ A ψ ∈ w 6 := by
  dsimp only [BRST.matterV']
  repeat' first
    | apply Submodule.add_mem | apply Submodule.sub_mem | apply Submodule.smul_mem
    | refine Submodule.sum_mem _ fun _ _ => ?_
  all_goals
    repeat' first | exact hA _ | exact hψ _ | apply hw.T | apply hw.prod
  all_goals rfl

end Matter

variable {F : Option I × Option I → W} (hF : ∀ x, F x ∈ w 2)

include hF

/-- The element `T` for `N = M + 1` has the weight two, if all currents have the weight one. -/
theorem oneT' : oneT' R p Ψ F ∈ w 4 := by
  dsimp only [BRST.oneT']
  repeat' first
    | apply Submodule.add_mem | apply Submodule.sub_mem | apply Submodule.smul_mem
    | refine Submodule.sum_mem _ fun _ _ => ?_
  all_goals
    repeat' first | exact hF _ | apply hw.T | apply hw.prod
  all_goals rfl

/-- The element `V` for `N = M + 1` has the weight three, if all currents have the weight one. -/
theorem oneV' : oneV' R p Ψ F ∈ w 6 := by
  dsimp only [BRST.oneV']
  repeat' first
    | apply Submodule.add_mem | apply Submodule.sub_mem | apply Submodule.smul_mem
    | refine Submodule.sum_mem _ fun _ _ => ?_
  all_goals
    repeat' first | exact hF _ | apply hw.T | apply hw.prod
  all_goals rfl

end IsWeightFamily

end Weights

/-! ### The normalized elements -/

section Normalized

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I]

/-- The currents `A_ab ⊗ 1` in `V^Ψ(𝔤𝔩(N|L)) ⊗ Sb`. -/
def matterCurr (p : I → Parity) (Ψ : K) (x : I × I) : Matter p Ψ :=
  curr p (Ψ - sdim K p) 1 x ⊗ₜ[K] vac (𝕜 := K)

/-- The pairs `1 ⊗ x_a`, `1 ⊗ y_a` in `V^Ψ(𝔤𝔩(N|L)) ⊗ Sb`. -/
def matterPair (p : I → Parity) (Ψ : K) (a : I ⊕ I) : Matter p Ψ :=
  vac (𝕜 := K) ⊗ₜ[K] Voa.gen (pairOPE K p) a

/-- The total current of `𝔤𝔩(N|L)` in terms of the currents and the pairs: `D_ab = A_ab + y_a x_b`. -/
theorem totalCurrent_eq (p : I → Parity) (Ψ : K) (x : I × I) : totalCurrent p Ψ x =
    matterCurr p Ψ x + prod (𝕜 := K) (-1) (matterPair p Ψ (.inr x.1)) (matterPair p Ψ (.inl x.2)) :=
  congrArg (_ + ·) ((CosetInvariants.tensorInrHom (𝕜 := K) (V := VGl p Ψ) (W := Pairs K p)).map_prod (-1) _ _)

/-- The current `J` of the coset for `N = M`. -/
def cosetJ (p : I → Parity) (Ψ : K) : Matter p Ψ :=
  (Ψ * (Ψ - 1))⁻¹ • matterJ' K Ψ (matterCurr p Ψ) (matterPair p Ψ)

/-- The conformal vector `T` of the coset for `N = M`. For `Ψ ≠ 0, 1` it is the difference of the conformal vector of
the matter algebra and the Sugawara vector of the total currents (`cosetT_eq` in `W1Infinity.BRST.CosetStress`). -/
def cosetT (p : I → Parity) (Ψ : K) : Matter p Ψ :=
  (2 * (Ψ * (Ψ - 1)))⁻¹ • matterT' K p Ψ (matterCurr p Ψ) (matterPair p Ψ)

/-- The field `V` of spin three of the coset for `N = M`. -/
def cosetV (p : I → Parity) (Ψ : K) : Matter p Ψ :=
  (6 * (Ψ * (Ψ - 1)))⁻¹ • matterV' K p Ψ (matterCurr p Ψ) (matterPair p Ψ)

/-- The parities for `𝔤𝔩(M+1|L)`: the additional index is even. -/
def oneParity (p : I → Parity) : Option I → Parity := fun o => o.elim Parity.even p

omit [Algebra ℚ K] [DecidableEq I] in
/-- The superdimension of `𝔤𝔩(M+1|L)` is `1 + (M - L)`. -/
theorem sdim_oneParity (p : I → Parity) : sdim K (oneParity p) = 1 + sdim K p := by
  rw [sdim, Fintype.sum_option]
  exact congrArg (· + sdim K p) (sgn_even K)

/-- The currents of `𝔤𝔩(M|L)` in `V^Ψ(𝔤𝔩(M+1|L))`. They have the level `Ψ - 1`. -/
theorem oneCurr_hasOPE (p : I → Parity) (Ψ : K) :
    HasOPE (glOPE p (Ψ - 1 - sdim K p) 1)
      fun x : I × I => curr (oneParity p) (Ψ - sdim K (oneParity p)) 1 (some x.1, some x.2) := by
  have h := HasOPE.restrict (gen_hasOPE (glOPE (oneParity p) (Ψ - sdim K (oneParity p)) (1 : K)))
    (Option.some_injective I)
  rw [sdim_oneParity, ← sub_sub] at h ⊢
  exact h

/-- **The coset** of `𝔤𝔩(M|L)` in `V^Ψ(𝔤𝔩(M+1|L))`. -/
def oneCoset (p : I → Parity) (Ψ : K) : VertexSubalgebra K (VGl (oneParity p) Ψ) :=
  commutant K (oneCurr_hasOPE p Ψ).homog

/-- The current `J` of the coset for `N = M + 1`. -/
def oneJ (p : I → Parity) (Ψ : K) : VGl (oneParity p) Ψ :=
  (Ψ * (Ψ - 1))⁻¹ • oneJ' K Ψ (curr (oneParity p) (Ψ - sdim K (oneParity p)) 1)

/-- The conformal vector `T` of the coset for `N = M + 1`. For `Ψ ≠ 0, 1` it is the difference of the Sugawara vectors
of the currents of `𝔤𝔩(M+1|L)` and of `𝔤𝔩(M|L)` (`oneT_eq` in `W1Infinity.BRST.CosetStress`). -/
def oneT (p : I → Parity) (Ψ : K) : VGl (oneParity p) Ψ :=
  (2 * (Ψ * (Ψ - 1)))⁻¹ • oneT' K p Ψ (curr (oneParity p) (Ψ - sdim K (oneParity p)) 1)

/-- The field `V` of spin three of the coset for `N = M + 1`. -/
def oneV (p : I → Parity) (Ψ : K) : VGl (oneParity p) Ψ :=
  (12 * (Ψ * (Ψ - 1)))⁻¹ • oneV' K p Ψ (curr (oneParity p) (Ψ - sdim K (oneParity p)) 1)

end Normalized

/-! ### The coproduct of `J`, `T`, `V` -/

section Coproduct

variable {W' : Type*} [AddCommGroup W'] [Module R W'] [VertexSuperAlgebra R W']

variable (R) in
/-- `j ⊗ 1 + 1 ⊗ j'`. -/
def copJ (j : W) (j' : W') : W ⊗[R] W' := j ⊗ₜ vac (𝕜 := R) + vac (𝕜 := R) ⊗ₜ j'

/-- The coproduct of the conformal vector, where `s = σ₃` and `ψ`, `χ` are the levels of the two factors. -/
def copT (s ψ χ : R) (j t : W) (j' t' : W') : W ⊗[R] W' :=
  t ⊗ₜ vac (𝕜 := R) + vac (𝕜 := R) ⊗ₜ t' + (oneHalf R * s * ψ) • (vac (𝕜 := R) ⊗ₜ[R] T (𝕜 := R) j') -
    (oneHalf R * s * χ) • (T (𝕜 := R) j ⊗ₜ[R] vac (𝕜 := R))

/-- The coproduct of the field of spin three, where `s = σ₃` and `ψ`, `χ` are the levels of the two factors. -/
def copV (s ψ χ : R) (j t v : W) (j' t' v' : W') : W ⊗[R] W' :=
  v ⊗ₜ vac (𝕜 := R) + vac (𝕜 := R) ⊗ₜ v' +
    (oneHalf R * s) • (j ⊗ₜ[R] T (𝕜 := R) j' - T (𝕜 := R) j ⊗ₜ[R] j') +
    (oneHalf R * s * ψ) • (vac (𝕜 := R) ⊗ₜ[R] T (𝕜 := R) t') -
    (oneHalf R * s * χ) • (T (𝕜 := R) t ⊗ₜ[R] vac (𝕜 := R)) +
    (algebraMap ℚ R (1 / 12) * s ^ 2 * (χ * (χ - ψ))) • (T (𝕜 := R) (T (𝕜 := R) j) ⊗ₜ[R] vac (𝕜 := R)) +
    (algebraMap ℚ R (1 / 12) * s ^ 2 * (ψ * (ψ - χ))) • (vac (𝕜 := R) ⊗ₜ[R] T (𝕜 := R) (T (𝕜 := R) j'))

end Coproduct

end W1Infinity.BRST
