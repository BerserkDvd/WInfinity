module

public import W1Infinity.Degenerate.Insertions

/-!
# Products of any number of insertions

Let `O₀, …, O_{n-1}` be insertions, `Oᵢ : M_{i+1} → M_i`. Their product `O₀(x₀)⋯O_{n-1}(x_{n-1})` is expanded in the
region `|x₀| > ⋯ > |x_{n-1}|`. Its integral against a product `f₀(x₀)⋯f_{n-1}(x_{n-1})` of test functions is the
composition of the operators `Oᵢ fᵢ` (`chainOp`). The lines can be of any kinds and of any of the three sorts: they
cross the surface, end on it from the left, or end on it from the right.

`IsInsertion.family` says that this product is an insertion for the data `LineData.family`: the actions and the kinetic
terms are the sums over the points, and the potential is the sum over the pairs `i < j` of

`-2σ₃ (leftᵢ (-m-2) leftⱼ m - rightᵢ (-m-2) rightⱼ m)`,

the coefficients of the two potentials of the Calogero Hamiltonians. For tuples of test functions the commutators are
`current_chainOp` and `energy_chainOp`, and the equation `H_L G = G H_R` for the correlators is `correlator_chainOp`.

The junction of several lines on one surface is (2.39)–(2.40) of Gaiotto and Rapčák, arXiv:2012.04118.

*Proof.* Induction on `n` with `IsInsertion.comp`. The test functions of `LineData.family` are the formal linear
combinations of tuples `(f₀, …, f_{n-1})`, which are mapped to `f₀ ⊗ (f₁, …, f_{n-1})`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Degenerate

open W1Infinity.VOA W1Inf Filter
open scoped TensorProduct
open Finset (range)

universe u v

section Data

variable {R : Type*} [CommRing R]

/-- The linear map on formal combinations of tuples that is given by its values on tuples. -/
abbrev onTuples {X Y : Type*} [AddCommGroup Y] [Module R Y] (F : X → Y) : (X →₀ R) →ₗ[R] Y :=
  Finsupp.linearCombination R F

/-- The tuple `f` as a formal linear combination. -/
abbrev tuple {X : Type*} (f : X) : X →₀ R := Finsupp.single f 1

variable {n : ℕ} {P : Fin n → Type v} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]

/-- The sum over the points `i` of an operator on the `i`-th test function. -/
def onePoint (A : ∀ i, Module.End R (P i)) : Module.End R ((∀ i, P i) →₀ R) :=
  onTuples fun f => ∑ i, tuple (Function.update f i (A i (f i)))

/-- The sum over the pairs of points `i < j` of an operator on the `i`-th and one on the `j`-th test function. -/
def twoPoint (A B : ∀ i, Module.End R (P i)) : Module.End R ((∀ i, P i) →₀ R) :=
  onTuples fun f => ∑ i, ∑ j, if i < j then
    tuple (Function.update (Function.update f i (A i (f i))) j (B j (f j))) else 0

/-- **The data of a product** of `n` insertions, in the region `|x₀| > ⋯ > |x_{n-1}|`. -/
def LineData.family (σ : R) (d : ∀ i, LineData R (P i)) : LineData R ((∀ i, P i) →₀ R) where
  left n := onePoint fun i => (d i).left n
  right n := onePoint fun i => (d i).right n
  kinetic := onePoint fun i => (d i).kinetic
  potential m := onePoint (fun i => (d i).potential m) -
    (2 * σ) • (twoPoint (fun i => (d i).left (-(m : ℤ) - 2)) (fun i => (d i).left m) -
      twoPoint (fun i => (d i).right (-(m : ℤ) - 2)) (fun i => (d i).right m))

/-- The value of `onePoint A` on a tuple. -/
@[simp] theorem onePoint_tuple (A : ∀ i, Module.End R (P i)) (f : ∀ i, P i) :
    onePoint A (tuple f) = ∑ i, tuple (R := R) (Function.update f i (A i (f i))) := by
  simp [onePoint, tuple]

/-- The value of `twoPoint A B` on a tuple. -/
@[simp] theorem twoPoint_tuple (A B : ∀ i, Module.End R (P i)) (f : ∀ i, P i) :
    twoPoint A B (tuple f) = ∑ i, ∑ j, if i < j then
      tuple (R := R) (Function.update (Function.update f i (A i (f i))) j (B j (f j))) else 0 := by
  simp [twoPoint, tuple]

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
    compOp_tmul, Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul]
  rfl

end Split

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- **The product of insertions** `Oᵢ : M_{i+1} → M_i`, integrated against the test functions `fᵢ`: the composition
`O₀ f₀ ∘ ⋯ ∘ O_{n-1} f_{n-1}` from `M_n` to `M₀`. -/
def chainOp : (n : ℕ) → {P : Fin n → Type v} → [∀ i, AddCommGroup (P i)] → [∀ i, Module R (P i)] →
    {M : Fin (n + 1) → Type u} → [∀ i, AddCommGroup (M i)] → [∀ i, Module R (M i)] →
    (∀ i : Fin n, P i →ₗ[R] M i.succ →ₗ[R] M i.castSucc) → (∀ i, P i) → M (Fin.last n) →ₗ[R] M 0
  | 0, _, _, _, _, _, _, _, _ => LinearMap.id
  | n + 1, _, _, _, M, _, _, O, f =>
    (O 0 (f 0)).comp (chainOp n (M := fun i => M i.succ) (fun i => O i.succ) fun i => f i.succ)

variable {ε₁ ε₂ ψ : R}

/-- **Products of `n` insertions are insertions**, for lines of any kinds that cross the surface or end on it. -/
theorem IsInsertion.family : {n : ℕ} → {P : Fin n → Type v} → [∀ i, AddCommGroup (P i)] → [∀ i, Module R (P i)] →
    {M : Fin (n + 1) → Type u} → [∀ i, AddCommGroup (M i)] → [∀ i, Module R (M i)] →
    [∀ i, VertexModule R (W1Inf R ε₁ ε₂ ψ) (M i)] → {d : ∀ i, LineData R (P i)} →
    {O : ∀ i : Fin n, P i →ₗ[R] M i.succ →ₗ[R] M i.castSucc} → (∀ i, IsInsertion ε₁ ε₂ ψ (d i) (O i)) →
    IsInsertion ε₁ ε₂ ψ (LineData.family (sigma₃ ε₁ ε₂) d) (onTuples (chainOp n O))
  | 0, P, _, _, M, _, _, _, d, O, h => by
    have e : ∀ x : (∀ i, P i) →₀ R, onTuples (chainOp 0 O) x =
        (Finsupp.linearCombination R (fun _ => (1 : R)) x) • LinearMap.id := fun x => by
      rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, Finset.sum_smul]
      exact Finset.sum_congr rfl fun f _ => by rw [smul_assoc, one_smul]; rfl
    have z : ∀ A : ∀ i, Module.End R (P i), onePoint A = 0 := fun A => by
      ext f; simp [onePoint]
    have z' : ∀ A B : ∀ i, Module.End R (P i), twoPoint A B = 0 := fun A B => by
      ext f; simp [twoPoint]
    constructor
    · intro n f v
      simp [LineData.family, z, e]
    · intro f v
      simp [LineData.family, z, z', e]
  | n + 1, P, _, _, M, _, _, _, d, O, h => by
    have ih := IsInsertion.family (M := fun i => M i.succ) fun i => h i.succ
    have hc := ((h 0).comp ih).comap (d' := LineData.family (sigma₃ ε₁ ε₂) d) splitFirst
      (fun n g => splitFirst_onePoint _ g) (fun n g => splitFirst_onePoint _ g) (fun g => splitFirst_onePoint _ g)
      fun m g => by
        simp only [LineData.family, LineData.prod, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul,
          splitFirst_onePoint, splitFirst_twoPoint, LinearMap.add_apply, LinearMap.lTensor_sub, LinearMap.lTensor_smul]
        module
    rw [← onTuples_comp] at hc
    exact hc

end W1Infinity.Degenerate
