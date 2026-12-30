module

public import VertexAlgebraTools.Modules.Insertions

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# Products of any number of insertions

Let `O₀, …, O_{n-1}` be insertions, `Oᵢ : M_{i+1} → M_i`, in the sense of `VertexAlgebraTools.Modules.Insertions`. The
integral of their product `O₀(z₀)⋯O_{n-1}(z_{n-1})` against a product `f₀(z₀)⋯f_{n-1}(z_{n-1})` of test functions is the
composition of the operators `Oᵢ fᵢ` (`chainOp`).

`IsInsertion.family` says that this product is an insertion for the data `LineData.family`: the actions and the kinetic
terms are the sums over the points, and the potential is the sum of the potentials at the points and, over the pairs
`i < j`, of

`-∑_s c_b(m, s) (leftᵢ y(b,s) (-m-p) leftⱼ x(b,s) m - rightᵢ y(b,s) (-m-p) rightⱼ x(b,s) m)`.

For tuples of test functions the equation for the correlators is `correlator_chainOp`. The potential between two points
is written as a sum over the pairs `i < j` (`pairSum`).

*Proof.* Induction on `n` with `IsInsertion.comp`. The test functions of `LineData.family` are the formal linear
combinations of tuples `(f₀, …, f_{n-1})`, which are mapped to `f₀ ⊗ (f₁, …, f_{n-1})`.

*Sources.* For vertex operators and the algebra of M2 branes see D. Gaiotto and M. Rapčák, arXiv:2012.04118v1, after
(2.30) and after (2.40), and for matrices of currents D. Gaiotto, M. Rapčák and Y. Zhou, arXiv:2309.16929v3,
Section 8.2. There the statement is derived from the compatibility of two coproducts.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open Filter
open scoped TensorProduct
open Finset (range)

universe u v

/-! ### Test functions of several points -/

section Data

variable {R : Type*} [CommRing R]

/-- The linear map on formal combinations of tuples that is given by its values on tuples. -/
abbrev onTuples {X Y : Type*} [AddCommGroup Y] [Module R Y] (F : X → Y) : (X →₀ R) →ₗ[R] Y :=
  Finsupp.linearCombination R F

/-- The tuple `f` as a formal linear combination. -/
abbrev tuple {X : Type*} (f : X) : X →₀ R := Finsupp.single f 1

/-- The value of `onTuples F` on a tuple. -/
theorem onTuples_tuple {X Y : Type*} [AddCommGroup Y] [Module R Y] (F : X → Y) (f : X) :
    onTuples (R := R) F (tuple f) = F f := by
  rw [Finsupp.linearCombination_single, one_smul]

variable {n : ℕ} {P : Fin n → Type v} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]

/-- The sum over the points `i` of an operator on the `i`-th test function. -/
def onePoint (A : ∀ i, Module.End R (P i)) : Module.End R ((∀ i, P i) →₀ R) :=
  onTuples fun f => ∑ i, tuple (Function.update f i (A i (f i)))

/-- The sum over the pairs of points `i < j` of an operator on the `i`-th and one on the `j`-th test function. -/
def twoPoint (A B : ∀ i, Module.End R (P i)) : Module.End R ((∀ i, P i) →₀ R) :=
  onTuples fun f => ∑ i, ∑ j, if i < j then
    tuple (Function.update (Function.update f i (A i (f i))) j (B j (f j))) else 0

/-- The value of `onePoint A` on a tuple. -/
@[simp] theorem onePoint_tuple (A : ∀ i, Module.End R (P i)) (f : ∀ i, P i) :
    onePoint A (tuple f) = ∑ i, tuple (R := R) (Function.update f i (A i (f i))) := by
  simp [onePoint, tuple]

/-- The value of `twoPoint A B` on a tuple. -/
@[simp] theorem twoPoint_tuple (A B : ∀ i, Module.End R (P i)) (f : ∀ i, P i) :
    twoPoint A B (tuple f) = ∑ i, ∑ j, if i < j then
      tuple (R := R) (Function.update (Function.update f i (A i (f i))) j (B j (f j))) else 0 := by
  simp [twoPoint, tuple]

variable {Y : Type*} [AddCommGroup Y] [Module R Y] (F : (∀ i, P i) → Y)

/-- The value of `onTuples F` after the action of operators on one test function: the sum of the values of `F` on the
tuples in which `Aᵢ` acts on `fᵢ`. -/
theorem onTuples_onePoint (A : ∀ i, Module.End R (P i)) (f : ∀ i, P i) :
    onTuples (R := R) F (onePoint A (tuple f)) = ∑ i, F (Function.update f i (A i (f i))) := by
  simp only [onePoint_tuple, map_sum, onTuples_tuple]

/-- The value of `onTuples F` after the action of operators on two test functions: the sum over `i < j` of the values of
`F` on the tuples in which `Aᵢ` acts on `fᵢ` and `Bⱼ` on `fⱼ`. -/
theorem onTuples_twoPoint (A B : ∀ i, Module.End R (P i)) (f : ∀ i, P i) :
    onTuples (R := R) F (twoPoint A B (tuple f)) = ∑ i, ∑ j, if i < j then
      F (Function.update (Function.update f i (A i (f i))) j (B j (f j))) else 0 := by
  simp only [twoPoint_tuple, map_sum, apply_ite (onTuples (R := R) F), onTuples_tuple, map_zero]

end Data

section Split

variable {R : Type*} [CommRing R] {n : ℕ} {P : Fin (n + 1) → Type v} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]

/-- The tuple `(f₀, …, f_n)` as `f₀ ⊗ (f₁, …, f_n)`. -/
def splitFirst : ((∀ i, P i) →₀ R) →ₗ[R] P 0 ⊗[R] ((∀ i : Fin n, P i.succ) →₀ R) :=
  onTuples fun f => f 0 ⊗ₜ tuple (Fin.tail f)

/-- The value of `splitFirst` on a tuple. -/
theorem splitFirst_tuple (f : ∀ i, P i) :
    splitFirst (R := R) (tuple f) = f 0 ⊗ₜ tuple (Fin.tail f) := by
  simp [splitFirst, tuple]

/-- Operators on one test function split into those on the first one and those on the others. -/
theorem splitFirst_onePoint (A : ∀ i, Module.End R (P i)) (x : (∀ i, P i) →₀ R) :
    splitFirst (onePoint A x) = LinearMap.rTensor _ (A 0) (splitFirst x) +
      LinearMap.lTensor (P 0) (onePoint fun i : Fin n => A i.succ) (splitFirst x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel
  | single f c =>
    rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single]
    simp only [map_smul, ← smul_add]
    congr 1
    rw [onePoint_tuple, map_sum, splitFirst_tuple, Fin.sum_univ_succ, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, onePoint_tuple, TensorProduct.tmul_sum]
    simp only [splitFirst_tuple, Function.update_self, Fin.tail_update_zero, Fin.tail_update_succ,
      Function.update_of_ne (Fin.succ_ne_zero _).symm]
    rfl

/-- Operators on two test functions split into those that involve the first one and those that do not. -/
theorem splitFirst_twoPoint (A B : ∀ i, Module.End R (P i)) (x : (∀ i, P i) →₀ R) :
    splitFirst (twoPoint A B x) = TensorProduct.map (A 0) (onePoint fun i : Fin n => B i.succ) (splitFirst x) +
      LinearMap.lTensor (P 0) (twoPoint (fun i : Fin n => A i.succ) fun i => B i.succ) (splitFirst x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel
  | single f c =>
    rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single]
    simp only [map_smul, ← smul_add]
    congr 1
    rw [twoPoint_tuple, map_sum, splitFirst_tuple, Fin.sum_univ_succ, TensorProduct.map_tmul,
      LinearMap.lTensor_tmul, onePoint_tuple, twoPoint_tuple, TensorProduct.tmul_sum, TensorProduct.tmul_sum]
    simp only [Fin.sum_univ_succ, lt_self_iff_false, ite_false, zero_add, Fin.succ_pos, ite_true, Fin.not_lt_zero,
      Fin.succ_lt_succ_iff, map_sum, splitFirst_tuple, Fin.tail_update_succ, Fin.tail_update_zero,
      Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _).symm, apply_ite (splitFirst (R := R)), map_zero,
      TensorProduct.tmul_sum, apply_ite (TensorProduct.tmul R (f 0)), TensorProduct.tmul_zero]
    rfl

/-- The product of an operator for the first point and an operator for the other points. -/
theorem onTuples_comp {M N N' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup N']
    [Module R N'] (O : P 0 →ₗ[R] N →ₗ[R] N') (O' : (∀ i : Fin n, P i.succ) → M →ₗ[R] N) :
    onTuples (R := R) (fun f : ∀ i, P i => (O (f 0)).comp (O' (Fin.tail f))) =
      (compOp O (onTuples O')).comp splitFirst := by
  refine Finsupp.lhom_ext' fun f => LinearMap.ext_ring (LinearMap.ext fun v => ?_)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, splitFirst_tuple,
    compOp_tmul, onTuples_tuple, onTuples_tuple]
  rfl

end Split

/-! ### Products of insertions -/

section Chain

variable {R : Type*} [CommRing R]

/-- **The product of insertions** `Oᵢ : M_{i+1} → M_i`, integrated against the test functions `fᵢ`: the composition
`O₀ f₀ ∘ ⋯ ∘ O_{n-1} f_{n-1}` from `M_n` to `M₀`. -/
def chainOp : (n : ℕ) → {P : Fin n → Type v} → [∀ i, AddCommGroup (P i)] → [∀ i, Module R (P i)] →
    {M : Fin (n + 1) → Type u} → [∀ i, AddCommGroup (M i)] → [∀ i, Module R (M i)] →
    (∀ i : Fin n, P i →ₗ[R] M i.succ →ₗ[R] M i.castSucc) → (∀ i, P i) → M (Fin.last n) →ₗ[R] M 0
  | 0, _, _, _, _, _, _, _, _ => LinearMap.id
  | n + 1, _, _, _, M, _, _, O, f =>
    (O 0 (f 0)).comp (chainOp n (M := fun i => M i.succ) (fun i => O i.succ) fun i => f i.succ)

/-- A product of operators vanishes if one of the test functions is zero. -/
theorem chainOp_eq_zero : {n : ℕ} → {P : Fin n → Type v} → [∀ i, AddCommGroup (P i)] → [∀ i, Module R (P i)] →
    {M : Fin (n + 1) → Type u} → [∀ i, AddCommGroup (M i)] → [∀ i, Module R (M i)] →
    (O : ∀ i : Fin n, P i →ₗ[R] M i.succ →ₗ[R] M i.castSucc) → {f : ∀ i, P i} → (i : Fin n) → f i = 0 →
      chainOp n O f = 0
  | 0, _, _, _, _, _, _, _, _, i, _ => i.elim0
  | n + 1, P, _, _, M, _, _, O, f, i, h => by
    induction i using Fin.cases with
    | zero =>
      rw [chainOp, h, map_zero, LinearMap.zero_comp]
      rfl
    | succ i =>
      rw [chainOp, chainOp_eq_zero (M := fun i => M i.succ) (fun i => O i.succ) (f := fun i => f i.succ) i h,
        LinearMap.comp_zero]
      rfl

variable {A B S : Type*} [Fintype S] {n : ℕ} {P : Fin n → Type v} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]

/-- **The data of a product** of `n` insertions. -/
def LineData.family (c : CoproductData R A B S) (d : ∀ i, LineData R A B (P i)) :
    LineData R A B ((∀ i, P i) →₀ R) where
  left a n := onePoint fun i => (d i).left a n
  right a n := onePoint fun i => (d i).right a n
  kinetic b := onePoint fun i => (d i).kinetic b
  potential b m := onePoint (fun i => (d i).potential b m) - ∑ s, c.coeff b m s •
    (twoPoint (fun i => (d i).left (c.raise b s) (-(m : ℤ) - c.shift)) (fun i => (d i).left (c.lower b s) m) -
      twoPoint (fun i => (d i).right (c.raise b s) (-(m : ℤ) - c.shift)) (fun i => (d i).right (c.lower b s) m))

/-- **Products of `n` insertions are insertions.** -/
theorem IsInsertion.family {c : CoproductData R A B S} : {n : ℕ} → {P : Fin n → Type v} → [∀ i, AddCommGroup (P i)] →
    [∀ i, Module R (P i)] → {M : Fin (n + 1) → Type u} → [∀ i, AddCommGroup (M i)] → [∀ i, Module R (M i)] →
    {ρ : ∀ i, ModeOperators R A B (M i)} → {d : ∀ i, LineData R A B (P i)} →
    {O : ∀ i : Fin n, P i →ₗ[R] M i.succ →ₗ[R] M i.castSucc} →
    (∀ i, IsInsertion c (ρ i.succ) (ρ i.castSucc) (d i) (O i)) →
    IsInsertion c (ρ (Fin.last n)) (ρ 0) (LineData.family c d) (onTuples (chainOp n O))
  | 0, P, _, _, M, _, _, ρ, d, O, h => by
    have e : ∀ x : (∀ i, P i) →₀ R, onTuples (chainOp 0 O) x =
        (Finsupp.linearCombination R (fun _ => (1 : R)) x) • LinearMap.id := fun x => by
      rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, Finset.sum_smul]
      exact Finset.sum_congr rfl fun f _ => by rw [smul_assoc, one_smul]; rfl
    have z : ∀ A : ∀ i, Module.End R (P i), onePoint A = 0 := fun A => by
      ext f; simp [onePoint]
    have z' : ∀ A B : ∀ i, Module.End R (P i), twoPoint A B = 0 := fun A B => by
      ext f; simp [twoPoint]
    constructor
    · intro i n f v
      simp [LineData.family, z, e]
    · intro b f v
      simp [LineData.family, z, z', e]
  | n + 1, P, _, _, M, _, _, ρ, d, O, h => by
    have ih := IsInsertion.family (M := fun i => M i.succ) (ρ := fun i => ρ i.succ) fun i => h i.succ
    have hc := ((h 0).comp ih).comap (d' := LineData.family c d) splitFirst
      (fun i n g => splitFirst_onePoint _ g) (fun i n g => splitFirst_onePoint _ g) (fun b g => splitFirst_onePoint _ g)
      fun b m g => by
        have hs : ∀ F : S → Module.End R ((∀ i : Fin n, P i.succ) →₀ R),
            LinearMap.lTensor (P 0) (∑ s, F s) = ∑ s, LinearMap.lTensor (P 0) (F s) :=
          fun F => map_sum (LinearMap.lTensorHom (P 0)) F _
        simp only [LineData.family, LineData.prod, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply,
          map_sub, map_smul, map_sum, splitFirst_onePoint, splitFirst_twoPoint, LinearMap.add_apply,
          LinearMap.lTensor_sub, LinearMap.lTensor_smul, hs, smul_add, smul_sub, Finset.sum_add_distrib,
          Finset.sum_sub_distrib]
        abel
    rw [← onTuples_comp] at hc
    exact hc

/-- The sum over the pairs of points `i < j` of a function `G` of `n` test functions, with the operator `Aᵢ` on the
`i`-th one and `Bⱼ` on the `j`-th one. -/
def pairSum (G : (∀ i, P i) → R) (A B : ∀ i, Module.End R (P i)) (f : ∀ i, P i) : R :=
  ∑ i, ∑ j, if i < j then G (Function.update (Function.update f i (A i (f i))) j (B j (f j))) else 0

/-- **The equation for correlators of `n` insertions.** Let `v` be annihilated by `E_b` and by the modes `J_{i,m}`,
`m ≥ 0`, and let the functional `w` vanish on the images of `E_b` and of the modes `J_{i,-m-p}`, `m ≥ 0`. Let
`G(f₀, …, f_{n-1}) = w (O₀ f₀ ⋯ O_{n-1} f_{n-1} v)`. Then the sum of the kinetic terms and of the potentials vanishes.
-/
theorem correlator_chainOp {c : CoproductData R A B S} {M : Fin (n + 1) → Type u} [∀ i, AddCommGroup (M i)]
    [∀ i, Module R (M i)] {ρ : ∀ i, ModeOperators R A B (M i)} {d : ∀ i, LineData R A B (P i)}
    {O : ∀ i : Fin n, P i →ₗ[R] M i.succ →ₗ[R] M i.castSucc}
    (h : ∀ i, IsInsertion c (ρ i.succ) (ρ i.castSucc) (d i) (O i)) {b : B} {v : M (Fin.last n)} {w : M 0 →ₗ[R] R}
    (hv : (ρ (Fin.last n)).charge b v = 0) (hJ : ∀ s (m : ℕ), (ρ (Fin.last n)).current (c.lower b s) m v = 0)
    (hw : ∀ u, w ((ρ 0).charge b u) = 0)
    (hwJ : ∀ s (m : ℕ) u, w ((ρ 0).current (c.raise b s) (-(m : ℤ) - c.shift) u) = 0) (f : ∀ i, P i) :
    letI G : (∀ i, P i) → R := fun f => w (chainOp n O f v)
    ∀ᶠ k : ℕ in atTop, ∑ i, G (Function.update f i ((d i).kinetic b (f i))) +
      ∑ m ∈ range k, (∑ i, G (Function.update f i ((d i).potential b m (f i))) - ∑ s, c.coeff b m s *
        (pairSum G (fun i => (d i).left (c.raise b s) (-(m : ℤ) - c.shift)) (fun j => (d j).left (c.lower b s) m) f -
          pairSum G (fun i => (d i).right (c.raise b s) (-(m : ℤ) - c.shift))
            (fun j => (d j).right (c.lower b s) m) f)) = 0 := by
  filter_upwards [(IsInsertion.family h).correlator hv hJ hw hwJ (tuple f)] with k hk
  simpa only [LineData.family, pairSum, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_sum,
    map_sub, map_smul, onTuples_onePoint, onTuples_twoPoint, apply_ite (fun F : M (Fin.last n) →ₗ[R] M 0 => F v),
    LinearMap.zero_apply, apply_ite w, map_zero, smul_eq_mul] using hk

end Chain

end VertexAlgebraTools
