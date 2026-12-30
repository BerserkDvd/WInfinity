module

public import VertexAlgebraTools.Modules.SkewProducts

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The square-zero extension of a vertex superalgebra by a module

Let `S` be a module over a vertex superalgebra `V` on the space `N`, with a sign operator `σ` and an operator `T_N`
with `[T_N, a₍ₙ₎] = -n a₍ₙ₋₁₎` (for example the zero mode of a conformal vector). On `V × N` the products

    (a, x)₍ₙ₎(b, y) = (a₍ₙ₎b, a₍ₙ₎y + x₍ₙ₎b),     x₍ₙ₎b = (-1)^{|x||b|} ∑_{i ≥ 0} (-1)^{n+i+1} T^{(i)}(b₍ₙ₊ᵢ₎x),

with `T^{(i)} = T^i/i!` and `T` the even part of `T_N` (see below), define a vertex superalgebra
`SquareZero S σ T_N hT`, the square-zero extension `V ⋉ N`. This realizes the module `N` as the subspace `0 × N` of a
vertex superalgebra, so theorems on stable subspaces of vertex superalgebras apply to `N`.

* `SquareZero`, `squareZero`: **the square-zero extension** as a vertex superalgebra (`ofLocality`).
* `SquareZero.inl`, `SquareZero.inr`: the homomorphism `a ↦ (a, 0)` and the linear map `x ↦ (0, x)`;
  `SquareZero.prod_inl_inr`: `(a, 0)₍ₙ₎(0, x) = (0, a₍ₙ₎x)`, so the modes of `V` on `0 × N` are those of `S`.
* `squareZeroPreOfComm`: the construction for an operator `T` on `N` that commutes with `σ`. `act_locality`,
  `act_skewProd_locality`, `squareZeroProd_locality`: **locality** of two vectors of `V`, of a vector of `V` and a
  vector of `N`, and of any two vectors of `V × N`.

**The translation operator.** The translation of a vertex superalgebra preserves the parity, so its part on `N` has to
commute with `σ`. The relation `[T_N, a₍ₙ₎] = -n a₍ₙ₋₁₎` does not imply this: it does not change if an operator that
commutes with all modes is added to `T_N`. The square-zero extension therefore uses the even part `(T_N + σT_Nσ)/2` of
`T_N` (`ModuleSign.evenPart`), which satisfies the same relation and commutes with `σ`. It is `T_N` if `T_N` commutes
with `σ` (`ModuleSign.evenPart_eq_self`, `SquareZero.T_inr`), for example if `T_N` is the zero mode of an even vector.

The mixed locality and translation identities are proved in
`VertexAlgebraTools.Modules.SkewProducts`. The locality of two sums in `V × N` follows by bilinearity,
using that two successive fields from `N` have zero product as operators.

*Sources.* For vertex operator algebras this is Proposition 2.10 of H. Li, *Symmetric invariant bilinear forms on vertex
operator algebras*, J. Pure Appl. Algebra 96 (1994), 279–297. For vertex algebras see Adamović and Milas,
arXiv:1202.6667v2, Lemma 3.1, and for the notion of a square-zero extension Huang, arXiv:1008.2351v2, Definition 1.3.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

section Construction

variable {R V N : Type*} [Field R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]
  [AddCommGroup N] [Module R N] (S : VertexSuperModule R V N) (σ : ModuleSign S) (TN : Module.End R N)

variable {S TN}
variable (hT : ∀ (n : ℤ) (a : V) (x : N), TN (S.act n a x) = S.act n a (TN x) - (n : R) • S.act (n - 1) a x)

variable (hσ : ∀ x, σ.sign (TN x) = TN (σ.sign x))

/-! ### The pre-vertex superalgebra on `V × N` -/

omit hT in
include hσ in
/-- The powers of an operator that commutes with `σ` commute with `σ`. -/
theorem sign_pow_comm (i : ℕ) (x : N) : σ.sign ((TN ^ i) x) = (TN ^ i) (σ.sign x) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => rw [pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih, hσ]

omit hT in
include hσ in
/-- The parity projections commute with skew sums, for an operator that commutes with `σ`. -/
theorem signProj_skewSum (r : Parity) {g : ℤ → N} {B : ℤ} (hg : ∀ l, B ≤ l → g l = 0) (l : ℤ) :
    signProj S σ r (skewSum TN g l) = skewSum TN (fun l' => signProj S σ r (g l')) l := by
  have hM : B ≤ l + ((B - l).toNat : ℕ) := by omega
  rw [skewSum_eq_sum hg hM, skewSum_eq_sum (fun l' hl' => by rw [hg l' hl', map_zero]) hM, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, signProj_comm S σ (sign_pow_comm σ hσ i)]

variable (S TN) in
/-- **The products of the square-zero extension**: `(a, x)₍ₙ₎(b, y) = (a₍ₙ₎b, a₍ₙ₎y + x₍ₙ₎b)`. -/
def squareZeroProd (n : ℤ) : (V × N) →ₗ[R] (V × N) →ₗ[R] (V × N) where
  toFun ax :=
    { toFun := fun by_ => (prod (𝕜 := R) n ax.1 by_.1, S.act n ax.1 by_.2 + skewProd S σ TN n ax.2 by_.1)
      map_add' := fun b b' => by
        ext
        · exact map_add _ _ _
        · simp only [Prod.snd_add, Prod.fst_add, map_add]
          abel
      map_smul' := fun c b => by
        ext
        · exact map_smul _ _ _
        · simp only [Prod.smul_snd, Prod.smul_fst, map_smul, RingHom.id_apply, smul_add] }
  map_add' := fun a a' => LinearMap.ext fun b => by
    ext
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.fst_add, map_add]
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.snd_add, Prod.fst_add, map_add]
      abel
  map_smul' := fun c a => LinearMap.ext fun b => by
    ext
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_fst, map_smul, RingHom.id_apply]
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_snd, Prod.smul_fst, map_smul,
        RingHom.id_apply, smul_add]

variable (S TN) in
/-- The value of the products of the square-zero extension. -/
theorem squareZeroProd_apply (n : ℤ) (a b : V × N) :
    squareZeroProd S σ TN n a b = (prod (𝕜 := R) n a.1 b.1, S.act n a.1 b.2 + skewProd S σ TN n a.2 b.1) := rfl

variable (S) in
/-- The parity projections of `V × N` add up to the identity. -/
theorem squareZero_proj_add (a : V × N) :
    LinearMap.prodMap (proj (𝕜 := R) .even) (signProj S σ .even) a +
      LinearMap.prodMap (proj (𝕜 := R) .odd) (signProj S σ .odd) a = a :=
  Prod.ext (proj_add (𝕜 := R) a.1) (signProj_add S σ a.2)

variable (S) in
/-- The parity projections of `V × N` are orthogonal idempotents. -/
theorem squareZero_proj_comp (p q : Parity) (a : V × N) :
    LinearMap.prodMap (proj (𝕜 := R) p) (signProj S σ p) (LinearMap.prodMap (proj (𝕜 := R) q) (signProj S σ q) a) =
      if p = q then LinearMap.prodMap (proj (𝕜 := R) p) (signProj S σ p) a else 0 := by
  by_cases h : p = q
  · rw [ite_eq_left h]
    exact Prod.ext ((proj_comp (𝕜 := R) p q a.1).trans (ite_eq_left h))
      ((signProj_comp S σ p q a.2).trans (ite_eq_left h))
  · rw [ite_eq_right h]
    exact Prod.ext ((proj_comp (𝕜 := R) p q a.1).trans (ite_eq_right h))
      ((signProj_comp S σ p q a.2).trans (ite_eq_right h))

omit hT in
include hσ in
variable (S) in
/-- The translation of `V × N` preserves the parity. -/
theorem squareZero_proj_T (p : Parity) (a : V × N) :
    LinearMap.prodMap (proj (𝕜 := R) p) (signProj S σ p) (LinearMap.prodMap (T (𝕜 := R)) TN a) =
      LinearMap.prodMap (T (𝕜 := R)) TN (LinearMap.prodMap (proj (𝕜 := R) p) (signProj S σ p) a) :=
  Prod.ext (proj_T (𝕜 := R) p a.1) (signProj_comm S σ hσ p a.2)

omit hT in
include hσ in
/-- **The products of the square-zero extension respect the parity.** -/
theorem squareZeroProd_proj (n : ℤ) (p q : Parity) (a b : V × N) :
    LinearMap.prodMap (proj (𝕜 := R) (p + q)) (signProj S σ (p + q))
      (squareZeroProd S σ TN n (LinearMap.prodMap (proj (𝕜 := R) p) (signProj S σ p) a)
        (LinearMap.prodMap (proj (𝕜 := R) q) (signProj S σ q) b)) =
      squareZeroProd S σ TN n (LinearMap.prodMap (proj (𝕜 := R) p) (signProj S σ p) a)
        (LinearMap.prodMap (proj (𝕜 := R) q) (signProj S σ q) b) := by
  have hx : signProj S σ p (signProj S σ p a.2) = signProj S σ p a.2 := by rw [signProj_comp, ite_eq_left rfl]
  have hy : signProj S σ q (signProj S σ q b.2) = signProj S σ q b.2 := by rw [signProj_comp, ite_eq_left rfl]
  obtain ⟨B, hB⟩ := exists_act_eq_zero S (proj (𝕜 := R) q b.1) (signProj S σ p a.2)
  refine Prod.ext (proj_prod (𝕜 := R) n p q a.1 b.1) ?_
  change signProj S σ (p + q) (S.act n (proj (𝕜 := R) p a.1) (signProj S σ q b.2) +
      skewProd S σ TN n (signProj S σ p a.2) (proj (𝕜 := R) q b.1)) =
    S.act n (proj (𝕜 := R) p a.1) (signProj S σ q b.2) + skewProd S σ TN n (signProj S σ p a.2) (proj (𝕜 := R) q b.1)
  -- `a₍ₙ₎y` and `x₍ₙ₎b` have the parity `|a| + |y|` and `|x| + |b|`
  rw [map_add, signProj_act S σ (proj_self (𝕜 := R) p a.1) hy n, skewProd_of_homog S σ TN hx (proj_self (𝕜 := R) q b.1),
    map_smul, signProj_skewSum σ hσ _ hB]
  refine congrArg _ (congrArg _ (skewSum_congr fun l _ => ?_))
  rw [Parity.add_comm, signProj_act S σ (proj_self (𝕜 := R) q b.1) hx l]

variable (TN) in
/-- **Truncation of the products of the square-zero extension.** -/
theorem squareZeroProd_truncation (a b : V × N) :
    ∃ K : ℕ, ∀ n : ℤ, (K : ℤ) ≤ n → squareZeroProd S σ TN n a b = 0 := by
  obtain ⟨K₁, h₁⟩ := VertexSuperAlgebra.truncation (𝕜 := R) a.1 b.1
  obtain ⟨K₂, h₂⟩ := S.truncation a.1 b.2
  obtain ⟨K₃, h₃⟩ := exists_skewProd_eq_zero S σ TN a.2 b.1
  refine ⟨max K₁ (max K₂ K₃), fun n hn => Prod.ext (h₁ n (by omega)) ?_⟩
  change S.act n a.1 b.2 + skewProd S σ TN n a.2 b.1 = 0
  rw [h₂ n (by omega), h₃ n (by omega), add_zero]

variable (TN) in
/-- The vacuum `(|0⟩, 0)` acts by `|0⟩₍₋₁₎ = 1` on the square-zero extension. -/
theorem squareZeroProd_vac_neg_one (b : V × N) : squareZeroProd S σ TN (-1) (vac (𝕜 := R), 0) b = b := by
  refine Prod.ext (vac_neg_one (𝕜 := R) b.1) ?_
  change S.act (-1) (vac (𝕜 := R)) b.2 + skewProd S σ TN (-1) 0 b.1 = b.2
  rw [S.vac_neg_one, map_zero, LinearMap.zero_apply, add_zero]

variable (TN) in
/-- The vacuum `(|0⟩, 0)` acts by `|0⟩₍ₙ₎ = 0`, `n ≠ -1`, on the square-zero extension. -/
theorem squareZeroProd_vac_ne (n : ℤ) (b : V × N) (hn : n ≠ -1) :
    squareZeroProd S σ TN n (vac (𝕜 := R), 0) b = 0 := by
  refine Prod.ext (vac_prod_ne (𝕜 := R) n b.1 hn) ?_
  change S.act n (vac (𝕜 := R)) b.2 + skewProd S σ TN n 0 b.1 = 0
  rw [S.vac_ne n b.2 hn, map_zero, LinearMap.zero_apply, add_zero]

variable (TN) in
/-- The creation property `a₍₋₁₎(|0⟩, 0) = a` of the square-zero extension. -/
theorem squareZeroProd_neg_one_vac (a : V × N) : squareZeroProd S σ TN (-1) a (vac (𝕜 := R), 0) = a := by
  refine Prod.ext (prod_vac_neg_one (𝕜 := R) a.1) ?_
  change S.act (-1) a.1 0 + skewProd S σ TN (-1) a.2 (vac (𝕜 := R)) = a.2
  rw [map_zero, zero_add, skewProd_vac_neg_one]

variable (TN) in
/-- The products `a₍ₙ₎(|0⟩, 0)`, `n ≥ 0`, of the square-zero extension vanish. -/
theorem squareZeroProd_nonneg_vac (n : ℤ) (a : V × N) (hn : 0 ≤ n) :
    squareZeroProd S σ TN n a (vac (𝕜 := R), 0) = 0 := by
  refine Prod.ext (prod_vac_nonneg (𝕜 := R) n a.1 hn) ?_
  change S.act n a.1 0 + skewProd S σ TN n a.2 (vac (𝕜 := R)) = 0
  rw [map_zero, zero_add, skewProd_vac_nonneg S σ TN hn]

include hT hσ in
/-- **The modes of the derivative** in the square-zero extension: `(Ta)₍ₙ₎b = -n a₍ₙ₋₁₎b`. -/
theorem squareZeroProd_T_left (n : ℤ) (a b : V × N) :
    squareZeroProd S σ TN n (LinearMap.prodMap (T (𝕜 := R)) TN a) b = -(n : R) • squareZeroProd S σ TN (n - 1) a b := by
  refine Prod.ext (prod_T_left (𝕜 := R) n a.1 b.1) ?_
  change S.act n (T (𝕜 := R) a.1) b.2 + skewProd S σ TN n (TN a.2) b.1 =
    -(n : R) • (S.act (n - 1) a.1 b.2 + skewProd S σ TN (n - 1) a.2 b.1)
  rw [S.act_T, skewProd_T_left σ hT hσ, smul_add]

include hT hσ in
/-- **The translation is a derivation** of the products of the square-zero extension. -/
theorem squareZeroProd_T (n : ℤ) (a b : V × N) :
    LinearMap.prodMap (T (𝕜 := R)) TN (squareZeroProd S σ TN n a b) =
      squareZeroProd S σ TN n (LinearMap.prodMap (T (𝕜 := R)) TN a) b +
        squareZeroProd S σ TN n a (LinearMap.prodMap (T (𝕜 := R)) TN b) := by
  refine Prod.ext (T_prod (𝕜 := R) n a.1 b.1) ?_
  change TN (S.act n a.1 b.2 + skewProd S σ TN n a.2 b.1) =
    (S.act n (T (𝕜 := R) a.1) b.2 + skewProd S σ TN n (TN a.2) b.1) +
      (S.act n a.1 (TN b.2) + skewProd S σ TN n a.2 (T (𝕜 := R) b.1))
  rw [map_add, hT, skewProd_T σ hT hσ, S.act_T]
  module

omit hσ in
include hT in
/-- **Locality of the square-zero extension.** -/
theorem squareZeroProd_locality {p q : Parity} {a b : V × N}
    (ha : LinearMap.prodMap (proj (𝕜 := R) p) (signProj S σ p) a = a)
    (hb : LinearMap.prodMap (proj (𝕜 := R) q) (signProj S σ q) b = b) :
    ∃ K : ℕ, ∀ (m n : ℤ) (c : V × N), ∑ j ∈ Finset.range (K + 1), ((-1 : R) ^ j * (K.choose j : R)) •
      (squareZeroProd S σ TN (m + K - j) a (squareZeroProd S σ TN (n + j) b c) -
        Parity.koszulSign R p q • squareZeroProd S σ TN (n + j) b (squareZeroProd S σ TN (m + K - j) a c)) = 0 := by
  have ha₁ : proj (𝕜 := R) p a.1 = a.1 := congrArg Prod.fst ha
  have hx : signProj S σ p a.2 = a.2 := congrArg Prod.snd ha
  have hb₁ : proj (𝕜 := R) q b.1 = b.1 := congrArg Prod.fst hb
  have hy : signProj S σ q b.2 = b.2 := congrArg Prod.snd hb
  obtain ⟨K₁, h₁⟩ := VertexSuperAlgebra.truncation (𝕜 := R) a.1 b.1
  obtain ⟨K₂, h₂⟩ := S.truncation a.1 b.2
  obtain ⟨K₃, h₃⟩ := S.truncation b.1 a.2
  refine ⟨max K₁ (max K₂ K₃), fun m n c => ?_⟩
  set K := max K₁ (max K₂ K₃) with hK
  -- the four parts: two vectors of `V` on `V` and on `N`, and the two mixed pairs
  have hV := act_locality (VertexSuperModule.adjoint R V) ha₁ hb₁ (K := K) (fun k hk => h₁ k (by omega)) m n c.1
  have hN := act_locality S ha₁ hb₁ (K := K) (fun k hk => h₁ k (by omega)) m n c.2
  have hM₁ := act_skewProd_locality σ hT ha₁ hy (L := K) (fun k hk => h₂ k (by omega)) m n c.1
  have hM₂ := locality_swap K (Parity.koszulSign_mul_self R q p)
    (fun k l => S.act k b.1 (skewProd S σ TN l a.2 c.1)) (fun l k => skewProd S σ TN l a.2 (prod (𝕜 := R) k b.1 c.1))
    (fun m' n' => act_skewProd_locality σ hT hb₁ hx (L := K) (fun k hk => h₃ k (by omega)) m' n' c.1) m n
  rw [Parity.koszulSign_comm R q p] at hM₂
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sum, Prod.smul_fst, Prod.fst_sub, squareZeroProd_apply, Prod.fst_zero]
    exact hV
  · simp only [Prod.snd_sum, Prod.smul_snd, Prod.snd_sub, squareZeroProd_apply, Prod.snd_zero, map_add]
    have hsum := congrArg₂ (· + ·) (congrArg₂ (· + ·) hN hM₁) hM₂
    simp only [add_zero, ← Finset.sum_add_distrib] at hsum
    rw [← hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    module

variable (S TN) in
include hT hσ in
/-- **The square-zero extension as a pre-vertex superalgebra**, for an operator `T` on the module with
`[T, a₍ₙ₎] = -n a₍ₙ₋₁₎` that commutes with the sign operator `σ`: the parity of `V × N` is that of `V` and the one given
by `σ`, the vacuum is `(|0⟩, 0)`, the translation is `(T_V, T)` and the products are `squareZeroProd`. -/
def squareZeroPreOfComm : PreVertexSuperAlgebra R (V × N) where
  proj p := LinearMap.prodMap (proj (𝕜 := R) p) (signProj S σ p)
  proj_add := squareZero_proj_add S σ
  proj_comp := squareZero_proj_comp S σ
  vac := (vac (𝕜 := R), 0)
  proj_vac := Prod.ext (proj_vac (𝕜 := R)) (map_zero (signProj S σ .even))
  T := LinearMap.prodMap (T (𝕜 := R)) TN
  proj_T := squareZero_proj_T S σ hσ
  T_vac := Prod.ext (T_vac (𝕜 := R)) (map_zero TN)
  prod := squareZeroProd S σ TN
  proj_prod := squareZeroProd_proj σ hσ
  truncation := squareZeroProd_truncation σ TN
  vac_neg_one := squareZeroProd_vac_neg_one σ TN
  vac_prod_ne := squareZeroProd_vac_ne σ TN
  prod_vac_neg_one := squareZeroProd_neg_one_vac σ TN
  prod_vac_nonneg := squareZeroProd_nonneg_vac σ TN
  prod_T_left := squareZeroProd_T_left σ hT hσ
  T_prod := squareZeroProd_T σ hT hσ
  locality := squareZeroProd_locality σ hT

end Construction

/-! ### The square-zero extension -/

section Extension

variable {R V N : Type*} [Field R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]
  [AddCommGroup N] [Module R N] (S : VertexSuperModule R V N) (σ : ModuleSign S) (TN : Module.End R N)

/-- **The square-zero extension** as a pre-vertex superalgebra, for an operator `T_N` with `[T_N, a₍ₙ₎] = -n a₍ₙ₋₁₎`.
Its translation operator on `N` is the even part `(T_N + σT_Nσ)/2` of `T_N` (`ModuleSign.evenPart`), which has the
same commutator with the modes and commutes with `σ`; it is `T_N` if `T_N` commutes with `σ`. -/
def squareZeroPre (hT : ∀ (n : ℤ) (a : V) (x : N), TN (S.act n a x) =
    S.act n a (TN x) - (n : R) • S.act (n - 1) a x) : PreVertexSuperAlgebra R (V × N) :=
  squareZeroPreOfComm S σ (σ.evenPart TN) (ModuleSign.evenPart_act S σ TN hT) (σ.sign_evenPart TN)

/-- **The space of the square-zero extension** `V ⋉ N`: the product `V × N`, with the data of the products in its
name. -/
@[nolint unusedArguments]
def SquareZero (S : VertexSuperModule R V N) (_σ : ModuleSign S) (TN : Module.End R N)
    (_hT : ∀ (n : ℤ) (a : V) (x : N), TN (S.act n a x) = S.act n a (TN x) - (n : R) • S.act (n - 1) a x) :
    Type _ :=
  V × N

variable (hT : ∀ (n : ℤ) (a : V) (x : N), TN (S.act n a x) = S.act n a (TN x) - (n : R) • S.act (n - 1) a x)

/-- The additive group of `V × N`. -/
instance : AddCommGroup (SquareZero S σ TN hT) := inferInstanceAs (AddCommGroup (V × N))

/-- The module structure of `V × N` over `R`. -/
instance : Module R (SquareZero S σ TN hT) := inferInstanceAs (Module R (V × N))

/-- **The square-zero extension is a vertex superalgebra** (`ofLocality`). -/
instance squareZero : VertexSuperAlgebra R (SquareZero S σ TN hT) :=
  VertexSuperAlgebra.ofLocality (squareZeroPre S σ TN hT)

/-- **The homomorphism `a ↦ (a, 0)`** from `V` to the square-zero extension. -/
def SquareZero.inl : VertexAlgHom R V (SquareZero S σ TN hT) where
  toLinearMap := LinearMap.inl R V N
  map_proj' p a := Prod.ext rfl (map_zero (signProj S σ p)).symm
  map_vac' := rfl
  map_T' a := Prod.ext rfl (map_zero (σ.evenPart TN)).symm
  map_prod' n a b := Prod.ext rfl (by
    change (0 : N) = S.act n a 0 + skewProd S σ (σ.evenPart TN) n 0 b
    rw [map_zero, map_zero, LinearMap.zero_apply, add_zero])

/-- The homomorphism `inl` is `a ↦ (a, 0)`. -/
theorem SquareZero.inl_apply (a : V) : SquareZero.inl S σ TN hT a = ((a, 0) : V × N) := rfl

/-- **The linear map `x ↦ (0, x)`** from `N` to the square-zero extension. -/
def SquareZero.inr : N →ₗ[R] SquareZero S σ TN hT := LinearMap.inr R V N

/-- The identification of the square-zero extension with `V × N` as a vector space. -/
def SquareZero.equiv : SquareZero S σ TN hT ≃ₗ[R] V × N := LinearEquiv.refl R (V × N)

/-- **The modes of `V` on the square-zero extension** act componentwise: `(a, 0)₍ₙ₎(b, y) = (a₍ₙ₎b, a₍ₙ₎y)`. -/
theorem SquareZero.equiv_prod_inl (n : ℤ) (a : V) (u : V × N) :
    SquareZero.equiv S σ TN hT
        (prod (𝕜 := R) n (SquareZero.inl S σ TN hT a) ((SquareZero.equiv S σ TN hT).symm u)) =
      (prod (𝕜 := R) n a u.1, S.act n a u.2) := by
  change ((prod (𝕜 := R) n a u.1, S.act n a u.2 + skewProd S σ (σ.evenPart TN) n 0 u.1) : V × N) = _
  rw [map_zero, LinearMap.zero_apply, add_zero]

/-- **The modes of `V` on `0 × N` are those of the module**: `(a, 0)₍ₙ₎(0, x) = (0, a₍ₙ₎x)`. -/
theorem SquareZero.prod_inl_inr (n : ℤ) (a : V) (x : N) :
    prod (𝕜 := R) n (SquareZero.inl S σ TN hT a) (SquareZero.inr S σ TN hT x) =
      SquareZero.inr S σ TN hT (S.act n a x) := by
  change ((prod (𝕜 := R) n a 0, S.act n a x + skewProd S σ (σ.evenPart TN) n 0 0) : V × N) = (0, S.act n a x)
  simp only [map_zero, add_zero]

/-- **The parity of `0 × N` is the parity of `σ`.** -/
theorem SquareZero.signTwist_inr (x : N) :
    signTwist (𝕜 := R) Parity.odd (SquareZero.inr S σ TN hT x) = SquareZero.inr S σ TN hT (σ.sign x) := by
  have : CharZero R := algebraRat.charZero R
  change ((proj (𝕜 := R) .even (0 : V) + Parity.koszulSign R .odd .odd • proj (𝕜 := R) .odd (0 : V),
    signProj S σ .even x + Parity.koszulSign R .odd .odd • signProj S σ .odd x) : V × N) = (0, σ.sign x)
  rw [map_zero, map_zero, smul_zero, add_zero, signProj_even_apply, signProj_odd_apply, Parity.koszulSign_odd_odd]
  refine Prod.ext rfl ?_
  change (1 / 2 : R) • (x + σ.sign x) + (-1 : R) • ((1 / 2 : R) • (x - σ.sign x)) = σ.sign x
  module

/-- If `T_N` commutes with `σ`, then the translation operator of the square-zero extension is `T_N` on `0 × N`. -/
theorem SquareZero.T_inr {hT} (hσ : ∀ x, σ.sign (TN x) = TN (σ.sign x)) (x : N) :
    T (𝕜 := R) (SquareZero.inr S σ TN hT x) = SquareZero.inr S σ TN hT (TN x) := by
  change ((T (𝕜 := R) (0 : V), σ.evenPart TN x) : V × N) = (0, TN x)
  rw [map_zero, σ.evenPart_eq_self hσ]

end Extension

end VertexAlgebraTools
