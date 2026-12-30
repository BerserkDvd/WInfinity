module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Insertions: operators between modules that depend on points

Consider modules `M, N, …` on which the modes `J_{i,n}`, `i ∈ A`, `n ∈ ℤ`, of some currents act, and in addition some
operators `E_b`, `b ∈ B` (`ModeOperators`). On a tensor product the modes of the currents act by
`J ⊗ 1 + 1 ⊗ J`, and the `E_b` by

`E_b ⊗ 1 + 1 ⊗ E_b + ∑_{m ≥ 0} ∑_s c_b(m, s) J_{x(b,s), m} ⊗ J_{y(b,s), -m-p}`   (`ActsByCoproduct`),

with numbers `c_b(m, s)`, a finite set of indices `s`, currents `x(b,s)`, `y(b,s)` and a natural number `p`
(`CoproductData`).

An *insertion* is an operator `O(z)` from `M` to `N` that depends on a point `z`, and on which functions of `z`,
derivatives and constant matrices act from the left, from the right, or from both sides. It is given as a linear map
`O : P → Hom(M, N)`, where `P` is a space of test functions, and `O f` is the integral of `O(z)` against `f`. The
actions on `O(z)` are transposed to `P` and collected in the structure `LineData`:

* `left i n` and `right i n` give the commutators with the currents,
* `kinetic b` is the part of the commutator with `E_b` that contains derivatives,
* `potential b m` are the coefficients of a potential, see below.

The operator `O` is an insertion with these data (`IsInsertion`) if

`[J_{i,n}, O] = left i n O - right i n O`,

`[E_b, O] = kinetic b O + ∑_{m ≥ 0} (potential b m O`
`    + ∑_s c_b(m, s) (J_{y(b,s), -m-p} (left x(b,s) m O) - (right y(b,s) (-m-p) O) J_{x(b,s), m}))`.

All sums are finite on every vector and every test function. The second condition says that `O` intertwines two actions
of `E_b`: in one of them the point acts from the left, as the first tensor factor, and in the other one it acts from the
right, as the second factor.

* **Products** (`IsInsertion.comp`): the product `O₁(z₁)O₂(z₂)` of two insertions is an insertion with the data
  `LineData.prod`. The kinetic terms and the potentials are added, and there is the additional potential
  `-∑_s c_b(m, s) (left₁ y(b,s) (-m-p) left₂ x(b,s) m - right₁ y(b,s) (-m-p) right₂ x(b,s) m)`. So there is an
  interaction between two actions from the left and between two actions from the right, and none between an action from
  the left and one from the right.
* **Correlators** (`IsInsertion.correlator`): between a vector that is annihilated by `E_b` and by `J_{i,m}`, `m ≥ 0`,
  and a functional that vanishes on the images of `E_b` and of `J_{i,-m-p}`, `m ≥ 0`, the sum of the kinetic term and of
  the potential vanishes.
* **Homomorphisms** (`IsModeHom`) are linear maps that commute with the `J_{i,n}` and the `E_b`. An insertion that is
  followed or preceded by a homomorphism is an insertion with the same data (`IsInsertion.compRight`,
  `IsInsertion.lcomp`). If all operators `O f` vanish on a vector, then they vanish on its images under the `J_{i,n}`
  and the `E_b` (`IsInsertion.current_eq_zero`, `IsInsertion.charge_eq_zero`).
* **Coefficients** (`isInsertion_iff_single`): if the test functions are combinations of basis vectors, so that `O` is
  given by coefficients, it is enough to check the conditions for these coefficients.
* **Tensor products** (`IsInsertion.rTensor`, `IsInsertion.lTensor`): if `O` has no action from the right, then `O ⊗ 1`
  is an insertion with the same data, and if it has no action from the left, then `1 ⊗ O` is one.

*Proof of the first statement.* In `[E_b, O₁]O₂ + O₁[E_b, O₂]` move the modes `J_{x,m}` that stand between `O₁` and `O₂`
to the right, and the modes `J_{y,-m-p}` to the left. The commutators give `left₁ left₂ - right₁ left₂` and
`right₁ left₂ - right₁ right₂`, and the mixed terms cancel.

## Sources

For the modes of one current and generators of the algebra of M2 branes the condition is (3.2) in D. Gaiotto and
M. Rapčák, arXiv:2012.04118v1, with the coproduct (2.35) there. For matrices of currents see D. Gaiotto, M. Rapčák and
Y. Zhou, arXiv:2309.16929v3, Theorem 16 and (8.6), with the coproduct (3.46). Products are treated in the first paper
after (2.30) and after (2.40), and in the second one in Section 8.2. The proof here uses only the form of the coproduct.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open Filter
open scoped TensorProduct
open Finset (range)

/-! ### The definitions -/

/-- **Modes of currents and further operators** on a module: the operators `J_{i,n}` and `E_b`. -/
structure ModeOperators (R A B M : Type*) [CommRing R] [AddCommGroup M] [Module R M] where
  /-- The mode `J_{i,n}` of the current `J_i`. -/
  current : A → ℤ → Module.End R M
  /-- The operator `E_b`. -/
  charge : B → Module.End R M

/-- **The coproduct of the operators `E_b`**: the numbers `c_b(m, s)`, the currents `x(b, s)` and `y(b, s)` and the
number `p` in `E_b ⊗ 1 + 1 ⊗ E_b + ∑_{m ≥ 0} ∑_s c_b(m, s) J_{x(b,s), m} ⊗ J_{y(b,s), -m-p}`. -/
structure CoproductData (R A B S : Type*) where
  /-- The coefficients. -/
  coeff : B → ℕ → S → R
  /-- The current in the first factor. -/
  lower : B → S → A
  /-- The current in the second factor. -/
  raise : B → S → A
  /-- The sum of the indices of the two modes is `-p`. -/
  shift : ℕ

/-- **The actions on the test functions** of an insertion. -/
@[ext] structure LineData (R A B P : Type*) [CommRing R] [AddCommGroup P] [Module R P] where
  /-- The action from the left in the commutator with `J_{i,n}`. -/
  left : A → ℤ → Module.End R P
  /-- The action from the right in the commutator with `J_{i,n}`. -/
  right : A → ℤ → Module.End R P
  /-- The kinetic term in the commutator with `E_b`. -/
  kinetic : B → Module.End R P
  /-- The coefficients of the potential in the commutator with `E_b`. -/
  potential : B → ℕ → Module.End R P

variable {R A B S : Type*} [CommRing R] [Fintype S] {P Q : Type*} [AddCommGroup P] [Module R P] [AddCommGroup Q]
  [Module R Q] {M N N' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup N']
  [Module R N']

namespace LineData

/-- **The data of a product** `O₁(z₁)O₂(z₂)`. -/
def prod (c : CoproductData R A B S) (d : LineData R A B P) (d' : LineData R A B Q) : LineData R A B (P ⊗[R] Q) where
  left i n := (d.left i n).rTensor Q + (d'.left i n).lTensor P
  right i n := (d.right i n).rTensor Q + (d'.right i n).lTensor P
  kinetic b := (d.kinetic b).rTensor Q + (d'.kinetic b).lTensor P
  potential b m := (d.potential b m).rTensor Q + (d'.potential b m).lTensor P -
    ∑ s, c.coeff b m s •
      (TensorProduct.map (d.left (c.raise b s) (-(m : ℤ) - c.shift)) (d'.left (c.lower b s) m) -
        TensorProduct.map (d.right (c.raise b s) (-(m : ℤ) - c.shift)) (d'.right (c.lower b s) m))

/-- The data of the identity operator, which depends on no point. -/
def one (R A B : Type*) [CommRing R] : LineData R A B R := ⟨0, 0, 0, 0⟩

end LineData

/-- **An insertion** with the data `d`: an operator `O : M → N` that depends on points, given by its integrals `O f`
against test functions `f`, with the commutators at the beginning of the file. -/
structure IsInsertion (c : CoproductData R A B S) (ρ : ModeOperators R A B M) (ρ' : ModeOperators R A B N)
    (d : LineData R A B P) (O : P →ₗ[R] M →ₗ[R] N) : Prop where
  /-- `[J_{i,n}, O] = left i n O - right i n O`. -/
  current : ∀ (i : A) (n : ℤ) (f : P) (v : M), ρ'.current i n (O f v) =
    O f (ρ.current i n v) + (O (d.left i n f) v - O (d.right i n f) v)
  /-- The commutator with `E_b`. The sum over `m` is finite: its partial sums become constant. -/
  charge : ∀ (b : B) (f : P) (v : M), ∀ᶠ k : ℕ in atTop, ρ'.charge b (O f v) =
    O f (ρ.charge b v) + O (d.kinetic b f) v + ∑ m ∈ range k, (O (d.potential b m f) v +
      ∑ s, c.coeff b m s • (ρ'.current (c.raise b s) (-(m : ℤ) - c.shift) (O (d.left (c.lower b s) m f) v) -
        O (d.right (c.raise b s) (-(m : ℤ) - c.shift) f) (ρ.current (c.lower b s) m v)))

/-! ### Products -/

/-- The product `O₁(z₁)O₂(z₂)`: on `f₁ ⊗ f₂` it is the composition of `O₁ f₁` and `O₂ f₂`. -/
def compOp (O : P →ₗ[R] N →ₗ[R] N') (O' : Q →ₗ[R] M →ₗ[R] N) : P ⊗[R] Q →ₗ[R] M →ₗ[R] N' :=
  TensorProduct.lift ((LinearMap.llcomp R M N N').compl₁₂ O O')

/-- The product of two operators, integrated against `f ⊗ g`, is a composition. -/
@[simp] theorem compOp_tmul (O : P →ₗ[R] N →ₗ[R] N') (O' : Q →ₗ[R] M →ₗ[R] N) (f : P) (g : Q) (v : M) :
    compOp O O' (f ⊗ₜ g) v = O f (O' g v) := rfl

/-- Two finite sums are added term by term. -/
private theorem sum_combine {G : Type*} [AddCommGroup G] {a b c : G} {A B C : ℕ → G} {k : ℕ}
    (h : ∀ m, A m + B m = C m) : a + b + ∑ m ∈ range k, A m + c + ∑ m ∈ range k, B m =
      a + (c + b) + ∑ m ∈ range k, C m := by
  simp only [← h, Finset.sum_add_distrib]
  abel

variable {c : CoproductData R A B S} {ρ : ModeOperators R A B M} {ρ' : ModeOperators R A B N}
  {ρ'' : ModeOperators R A B N'}

/-- **Products of insertions are insertions.** There is an additional potential between the actions from the left of the
two factors, and one between the actions from the right. -/
theorem IsInsertion.comp {d : LineData R A B P} {d' : LineData R A B Q} {O : P →ₗ[R] N →ₗ[R] N'}
    {O' : Q →ₗ[R] M →ₗ[R] N} (h : IsInsertion c ρ' ρ'' d O) (h' : IsInsertion c ρ ρ' d' O') :
    IsInsertion c ρ ρ'' (d.prod c d') (compOp O O') where
  current i n f v := by
    induction f using TensorProduct.inductionOn with
    | add f g hf hg =>
      simp only [map_add, LinearMap.add_apply, hf, hg]
      abel
    | tmul f g =>
      simp only [LineData.prod, LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, map_add,
        compOp_tmul, h.current, h'.current, map_sub]
      abel
  charge b f v := by
    induction f using TensorProduct.inductionOn with
    | add f g hf hg =>
      filter_upwards [hf, hg] with k hf hg
      simp only [map_add, LinearMap.add_apply, hf, hg, smul_add, smul_sub, Finset.sum_add_distrib,
        Finset.sum_sub_distrib]
      abel
    | tmul f g =>
      filter_upwards [h.charge b f (O' g v), h'.charge b g v] with k hk hk'
      -- move the modes that stand between the two operators
      have hr : ∀ i (m : ℕ), ρ'.current i m (O' g v) = _ := fun i m => h'.current i m g v
      have hl : ∀ i (n : ℤ) (w : N), O f (ρ'.current i n w) = ρ''.current i n (O f w) -
          (O (d.left i n f) w - O (d.right i n f) w) := fun i n w => by
        rw [h.current]; abel
      rw [compOp_tmul, compOp_tmul, hk, hk']
      simp only [LineData.prod, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply,
        LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.map_tmul, map_add, map_sub, map_smul, map_sum,
        compOp_tmul, hr, hl]
      refine sum_combine fun m => ?_
      simp only [smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      abel

/-- **Change of the test functions.** If a map `T : Q → P` is compatible with the data, then `O ∘ T` is an insertion. -/
theorem IsInsertion.comap {d : LineData R A B P} {d' : LineData R A B Q} {O : P →ₗ[R] M →ₗ[R] N}
    (h : IsInsertion c ρ ρ' d O) (T : Q →ₗ[R] P) (hl : ∀ i n g, T (d'.left i n g) = d.left i n (T g))
    (hr : ∀ i n g, T (d'.right i n g) = d.right i n (T g)) (hk : ∀ b g, T (d'.kinetic b g) = d.kinetic b (T g))
    (hp : ∀ b m g, T (d'.potential b m g) = d.potential b m (T g)) : IsInsertion c ρ ρ' d' (O.comp T) where
  current i n g v := by simp only [LinearMap.comp_apply, hl, hr, h.current i n (T g) v]
  charge b g v := by simpa only [LinearMap.comp_apply, hl, hr, hk, hp] using h.charge b (T g) v

/-- The identity is an insertion without points. -/
theorem isInsertion_one :
    IsInsertion c ρ ρ (LineData.one R A B) (LinearMap.toSpanSingleton R (M →ₗ[R] M) LinearMap.id) where
  current i n f v := by simp [LineData.one]
  charge b f v := by simp [LineData.one]

/-- The sum of two insertions with the same data is an insertion. -/
theorem IsInsertion.add {d : LineData R A B P} {O O' : P →ₗ[R] M →ₗ[R] N} (h : IsInsertion c ρ ρ' d O)
    (h' : IsInsertion c ρ ρ' d O') : IsInsertion c ρ ρ' d (O + O') where
  current i n f v := by
    simp only [LinearMap.add_apply, map_add, h.current, h'.current]
    abel
  charge b f v := by
    filter_upwards [h.charge b f v, h'.charge b f v] with k hk hk'
    simp only [LinearMap.add_apply, map_add, hk, hk', smul_add, smul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    abel

/-- A multiple of an insertion is an insertion with the same data. -/
theorem IsInsertion.smul {d : LineData R A B P} {O : P →ₗ[R] M →ₗ[R] N} (h : IsInsertion c ρ ρ' d O) (r : R) :
    IsInsertion c ρ ρ' d (r • O) where
  current i n f v := by simp only [LinearMap.smul_apply, map_smul, h.current, smul_add, smul_sub]
  charge b f v := by
    filter_upwards [h.charge b f v] with k hk
    simp only [LinearMap.smul_apply, map_smul, hk, smul_add, Finset.smul_sum, smul_sub, smul_comm r]

/-- The difference of two insertions with the same data is an insertion. -/
theorem IsInsertion.sub {d : LineData R A B P} {O O' : P →ₗ[R] M →ₗ[R] N} (h : IsInsertion c ρ ρ' d O)
    (h' : IsInsertion c ρ ρ' d O') : IsInsertion c ρ ρ' d (O - O') := by
  rw [show O - O' = O + (-1 : R) • O' from LinearMap.ext fun f => LinearMap.ext fun v => by
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, neg_smul, one_smul, ← sub_eq_add_neg]]
  exact h.add (h'.smul (-1))

/-- **The equation for correlators.** Let `v` be annihilated by `E_b` and by the modes `J_{i,m}`, `m ≥ 0`, and let the
functional `w` vanish on the images of `E_b` and of the modes `J_{i,-m-p}`, `m ≥ 0`. Then in the correlator
`G f = w (O f v)` the kinetic term and the potential add up to zero. -/
theorem IsInsertion.correlator {d : LineData R A B P} {O : P →ₗ[R] M →ₗ[R] N} (h : IsInsertion c ρ ρ' d O) {v : M}
    {w : N →ₗ[R] R} {b : B} (hv : ρ.charge b v = 0) (hJ : ∀ s (m : ℕ), ρ.current (c.lower b s) m v = 0)
    (hw : ∀ u, w (ρ'.charge b u) = 0) (hwJ : ∀ s (m : ℕ) u, w (ρ'.current (c.raise b s) (-(m : ℤ) - c.shift) u) = 0)
    (f : P) : ∀ᶠ k : ℕ in atTop,
      w (O (d.kinetic b f) v) + ∑ m ∈ range k, w (O (d.potential b m f) v) = 0 := by
  filter_upwards [h.charge b f v] with k hk
  have := congrArg w hk
  simpa only [hw, hv, hJ, hwJ, map_add, map_sub, map_smul, map_sum, map_zero, zero_add, add_zero, sub_zero, smul_zero,
    Finset.sum_const_zero] using this.symm

/-! ### Homomorphisms -/

section Homomorphisms

omit [Fintype S] in
/-- **Homomorphisms**: linear maps that commute with the modes of the currents and with the operators `E_b`. -/
structure IsModeHom (ρ : ModeOperators R A B M) (ρ' : ModeOperators R A B N) (T : M →ₗ[R] N) : Prop where
  /-- The map commutes with the modes of the currents. -/
  current : ∀ i n v, ρ'.current i n (T v) = T (ρ.current i n v)
  /-- The map commutes with the operators `E_b`. -/
  charge : ∀ b v, ρ'.charge b (T v) = T (ρ.charge b v)

variable {d : LineData R A B P}

/-- An insertion followed by a homomorphism is an insertion with the same data. -/
theorem IsInsertion.compRight {O : P →ₗ[R] M →ₗ[R] N} (h : IsInsertion c ρ ρ' d O) {T : N →ₗ[R] N'}
    (hT : IsModeHom ρ' ρ'' T) : IsInsertion c ρ ρ'' d ((T.compRight R).comp O) where
  current i n f v := by
    simp only [LinearMap.comp_apply, LinearMap.compRight_apply, hT.current, h.current, map_add, map_sub]
  charge b f v := by
    filter_upwards [h.charge b f v] with k hk
    simp only [LinearMap.comp_apply, LinearMap.compRight_apply, hT.current, hT.charge, hk, map_add, map_sub, map_sum,
      map_smul]

/-- A homomorphism followed by an insertion is an insertion with the same data. -/
theorem IsInsertion.lcomp {O : P →ₗ[R] N →ₗ[R] N'} (h : IsInsertion c ρ' ρ'' d O) {T : M →ₗ[R] N}
    (hT : IsModeHom ρ ρ' T) : IsInsertion c ρ ρ'' d ((LinearMap.lcomp R N' T).comp O) where
  current i n f v := by
    simp only [LinearMap.comp_apply, LinearMap.lcomp_apply, h.current, hT.current]
  charge b f v := by
    filter_upwards [h.charge b f (T v)] with k hk
    simp only [LinearMap.comp_apply, LinearMap.lcomp_apply, hk, hT.charge, hT.current]

variable {O : P →ₗ[R] M →ₗ[R] N}

/-- If all operators `O f` of an insertion vanish on `v`, then they vanish on `J_{i,n} v`. -/
theorem IsInsertion.current_eq_zero (h : IsInsertion c ρ ρ' d O) {v : M} (hv : ∀ f, O f v = 0) (i : A) (n : ℤ)
    (f : P) : O f (ρ.current i n v) = 0 := by
  have h1 := h.current i n f v
  rw [hv, hv, hv, map_zero, sub_zero, add_zero] at h1
  exact h1.symm

/-- If all operators `O f` of an insertion vanish on `v`, then they vanish on `E_b v`. -/
theorem IsInsertion.charge_eq_zero (h : IsInsertion c ρ ρ' d O) {v : M} (hv : ∀ f, O f v = 0) (b : B) (f : P) :
    O f (ρ.charge b v) = 0 := by
  obtain ⟨k, hk⟩ := (h.charge b f v).exists
  simpa only [hv, h.current_eq_zero hv, map_zero, sub_zero, smul_zero, Finset.sum_const_zero, add_zero] using hk.symm

end Homomorphisms

/-! ### Fields that are given by their coefficients -/

section Coefficients

variable {κ : Type*}

/-- An operator that is given by coefficients `φ x`, `x ∈ κ`, as a map on test functions. The basis vector `x` is mapped
to the coefficient `φ x`. -/
def fieldOp (φ : κ → M →ₗ[R] N) : (κ →₀ R) →ₗ[R] M →ₗ[R] N := Finsupp.linearCombination R φ

/-- The operator on a multiple of a basis vector is a multiple of a coefficient. -/
@[simp] theorem fieldOp_single (φ : κ → M →ₗ[R] N) (x : κ) (r : R) :
    fieldOp φ (Finsupp.single x r) = r • φ x := Finsupp.linearCombination_single R r x

/-- **The conditions for an insertion can be checked on a basis** of the test functions. -/
theorem isInsertion_iff_single {d : LineData R A B (κ →₀ R)} {O : (κ →₀ R) →ₗ[R] M →ₗ[R] N} :
    IsInsertion c ρ ρ' d O ↔
      (∀ (i : A) (n : ℤ) (x : κ) (v : M), ρ'.current i n (O (Finsupp.single x 1) v) =
        O (Finsupp.single x 1) (ρ.current i n v) +
          (O (d.left i n (Finsupp.single x 1)) v - O (d.right i n (Finsupp.single x 1)) v)) ∧
      ∀ (b : B) (x : κ) (v : M), ∀ᶠ k : ℕ in atTop, ρ'.charge b (O (Finsupp.single x 1) v) =
        O (Finsupp.single x 1) (ρ.charge b v) + O (d.kinetic b (Finsupp.single x 1)) v +
          ∑ m ∈ range k, (O (d.potential b m (Finsupp.single x 1)) v + ∑ s, c.coeff b m s •
            (ρ'.current (c.raise b s) (-(m : ℤ) - c.shift) (O (d.left (c.lower b s) m (Finsupp.single x 1)) v) -
              O (d.right (c.raise b s) (-(m : ℤ) - c.shift) (Finsupp.single x 1)) (ρ.current (c.lower b s) m v))) := by
  refine ⟨fun h => ⟨fun i n x v => h.current i n _ v, fun b x v => h.charge b _ v⟩, fun ⟨h, h'⟩ => ⟨fun i n f v => ?_,
    fun b f v => ?_⟩⟩
  · induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      simp only [map_add, LinearMap.add_apply, hf, hg]
      abel
    | single x r =>
      rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single]
      simp only [map_smul, LinearMap.smul_apply, h, smul_add, smul_sub]
  · induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      filter_upwards [hf, hg] with k hf hg
      simp only [map_add, LinearMap.add_apply, hf, hg, smul_add, smul_sub, Finset.sum_add_distrib,
        Finset.sum_sub_distrib]
      abel
    | single x r =>
      filter_upwards [h' b x v] with k hk
      rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single]
      simp only [map_smul, LinearMap.smul_apply, hk, smul_add, Finset.smul_sum, smul_sub, smul_comm r]

end Coefficients

/-! ### Tensor products -/

section Tensor

variable {W : Type*} [AddCommGroup W] [Module R W]

/-- **The operators on a tensor product** `M ⊗ W`: the modes of the currents act by `J ⊗ 1 + 1 ⊗ J`, and the coproduct
of the `E_b` contains the terms of `CoproductData`. The sum over `m` is finite: its partial sums become constant. -/
structure ActsByCoproduct (c : CoproductData R A B S) (ρ : ModeOperators R A B M) (σ : ModeOperators R A B W)
    (τ : ModeOperators R A B (M ⊗[R] W)) : Prop where
  /-- The modes of the currents. -/
  current : ∀ i n x y, τ.current i n (x ⊗ₜ y) = ρ.current i n x ⊗ₜ y + x ⊗ₜ σ.current i n y
  /-- The coproduct of `E_b`. -/
  charge : ∀ b x y, ∀ᶠ k : ℕ in atTop, τ.charge b (x ⊗ₜ y) = ρ.charge b x ⊗ₜ y + x ⊗ₜ σ.charge b y +
    ∑ m ∈ range k, ∑ s, c.coeff b m s •
      (ρ.current (c.lower b s) m x ⊗ₜ σ.current (c.raise b s) (-(m : ℤ) - c.shift) y)

/-- The operator `O ⊗ 1` on the tensor product with a module `W`. -/
def rTensorOp (O : P →ₗ[R] M →ₗ[R] N) (W : Type*) [AddCommGroup W] [Module R W] :
    P →ₗ[R] M ⊗[R] W →ₗ[R] N ⊗[R] W := (LinearMap.rTensorHom W).comp O

/-- The operator `1 ⊗ O` on the tensor product with a module `W`. -/
def lTensorOp (O : P →ₗ[R] M →ₗ[R] N) (W : Type*) [AddCommGroup W] [Module R W] :
    P →ₗ[R] W ⊗[R] M →ₗ[R] W ⊗[R] N := (LinearMap.lTensorHom W).comp O

/-- The operator `O ⊗ 1` on a pure tensor. -/
@[simp] theorem rTensorOp_tmul (O : P →ₗ[R] M →ₗ[R] N) (f : P) (v : M) (y : W) :
    rTensorOp O W f (v ⊗ₜ y) = O f v ⊗ₜ y := rfl

/-- The operator `1 ⊗ O` on a pure tensor. -/
@[simp] theorem lTensorOp_tmul (O : P →ₗ[R] M →ₗ[R] N) (f : P) (v : M) (y : W) :
    lTensorOp O W f (y ⊗ₜ v) = y ⊗ₜ O f v := rfl

/-- Finite sums on both sides are compared term by term. -/
private theorem sum_combine_tensor {G : Type*} [AddCommGroup G] {a b c : G} {A B C D : ℕ → G} {k : ℕ}
    (h : ∀ m, A m + B m = C m + D m) : a + b + ∑ m ∈ range k, A m + c + ∑ m ∈ range k, B m =
      a + c + ∑ m ∈ range k, C m + b + ∑ m ∈ range k, D m := by
  have e := Finset.sum_congr (rfl : range k = range k) fun m _ => h m
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at e
  linear_combination (norm := abel) e

/-- Finite sums on both sides are compared term by term, with another order of the terms. -/
private theorem sum_combine_tensor' {G : Type*} [AddCommGroup G] {a b c : G} {A B C D : ℕ → G} {k : ℕ}
    (h : ∀ m, A m + B m = C m + D m) : a + b + c + ∑ m ∈ range k, A m + ∑ m ∈ range k, B m =
      a + b + ∑ m ∈ range k, C m + c + ∑ m ∈ range k, D m := by
  have e := Finset.sum_congr (rfl : range k = range k) fun m _ => h m
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at e
  linear_combination (norm := abel) e

variable {σ : ModeOperators R A B W}

/-- **Lines without an action from the right.** If `O` is an insertion without an action from the right, then `O ⊗ 1` is
an insertion with the same data, for every module in the second factor. -/
theorem IsInsertion.rTensor {τ : ModeOperators R A B (M ⊗[R] W)} {τ' : ModeOperators R A B (N ⊗[R] W)}
    {d : LineData R A B P} {O : P →ₗ[R] M →ₗ[R] N} (h : IsInsertion c ρ ρ' d O) (hd : d.right = 0)
    (hτ : ActsByCoproduct c ρ σ τ) (hτ' : ActsByCoproduct c ρ' σ τ') : IsInsertion c τ τ' d (rTensorOp O W) where
  current i n f v := by
    induction v using TensorProduct.inductionOn with
    | add x y hx hy =>
      simp only [map_add, hx, hy]
      abel
    | tmul x y =>
      simp only [hτ.current, hτ'.current, rTensorOp_tmul, map_add, h.current, TensorProduct.sub_tmul,
        TensorProduct.add_tmul]
      abel
  charge b f v := by
    induction v using TensorProduct.inductionOn with
    | add x y hx hy =>
      filter_upwards [hx, hy] with k hx hy
      simp only [map_add, hx, hy, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      abel
    | tmul x y =>
      filter_upwards [h.charge b f x, hτ.charge b x y, hτ'.charge b (O f x) y] with k h1 h2 h3
      have hr : ∀ i (m : ℕ), ρ'.current i m (O f x) = _ := fun i m => h.current i m f x
      simp only [rTensorOp_tmul, h2, h3, h1, hr, hd, Pi.zero_apply, LinearMap.zero_apply, map_zero, sub_zero,
        map_add, map_smul, map_sum, TensorProduct.add_tmul, TensorProduct.sum_tmul, hτ'.current,
        ← TensorProduct.smul_tmul']
      refine sum_combine_tensor fun m => ?_
      simp only [smul_add, Finset.sum_add_distrib]
      abel

/-- **Lines without an action from the left.** If `O` is an insertion without an action from the left, then `1 ⊗ O` is
an insertion with the same data, for every module in the first factor. -/
theorem IsInsertion.lTensor {τ : ModeOperators R A B (W ⊗[R] M)} {τ' : ModeOperators R A B (W ⊗[R] N)}
    {d : LineData R A B P} {O : P →ₗ[R] M →ₗ[R] N} (h : IsInsertion c ρ ρ' d O) (hd : d.left = 0)
    (hτ : ActsByCoproduct c σ ρ τ) (hτ' : ActsByCoproduct c σ ρ' τ') : IsInsertion c τ τ' d (lTensorOp O W) where
  current i n f v := by
    induction v using TensorProduct.inductionOn with
    | add x y hx hy =>
      simp only [map_add, hx, hy]
      abel
    | tmul x y =>
      simp only [hτ.current, hτ'.current, lTensorOp_tmul, map_add, h.current, TensorProduct.tmul_sub,
        TensorProduct.tmul_add]
      abel
  charge b f v := by
    induction v using TensorProduct.inductionOn with
    | add x y hx hy =>
      filter_upwards [hx, hy] with k hx hy
      simp only [map_add, hx, hy, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      abel
    | tmul x y =>
      filter_upwards [h.charge b f y, hτ.charge b x y, hτ'.charge b x (O f y)] with k h1 h2 h3
      have hl : ∀ i (n : ℤ), ρ'.current i n (O f y) = _ := fun i n => h.current i n f y
      simp only [lTensorOp_tmul, h2, h3, h1, hl, hd, Pi.zero_apply, LinearMap.zero_apply, map_zero, zero_sub,
        map_add, map_smul, map_sum, TensorProduct.tmul_add, TensorProduct.tmul_sum, TensorProduct.tmul_neg,
        hτ.current, TensorProduct.tmul_smul]
      rw [← add_assoc, ← add_assoc]
      refine sum_combine_tensor' fun m => ?_
      simp only [smul_add, smul_neg, neg_add, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      abel

end Tensor

end VertexAlgebraTools
