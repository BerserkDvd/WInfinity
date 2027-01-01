module

public import Mathlib.Algebra.Algebra.Subalgebra.MulOpposite
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Induction along a noncommutative subalgebra

For an algebra Y over a commutative ring R and a subalgebra B, form the
quotient of the tensor product over R by the balancing relations over B.
Left multiplication gives the induced action. A right basis of Y over B
identifies the quotient with a direct sum of copies of the inducing module.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Induction

open TensorProduct

variable {R Y M I : Type*} [CommRing R] [Ring Y] [Algebra R Y] [AddCommGroup M] [Module R M]
  {B : Subalgebra R Y} (ρ : B →ₐ[R] Module.End R M)

/-- The relations moving a coefficient of the subalgebra across a tensor sign. -/
def relations : Submodule R (Y ⊗[R] M) :=
  Submodule.span R {x | ∃ (y : Y) (b : B) (m : M), (y * b) ⊗ₜ[R] m - y ⊗ₜ[R] (ρ b m) = x}

/-- Induction from a possibly noncommutative subalgebra. -/
abbrev Induced := (Y ⊗[R] M) ⧸ relations ρ

/-- The class of a pure tensor. -/
def pure (y : Y) (m : M) : Induced ρ := (relations ρ).mkQ (y ⊗ₜ[R] m)

/-- The quotient identifies the two actions of the subalgebra. -/
theorem balance (y : Y) (b : B) (m : M) : pure ρ (y * b) m = pure ρ y (ρ b m) := by
  rw [pure, pure, ← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  exact Submodule.subset_span ⟨y, b, m, rfl⟩

/-- Maps out of the induced module are determined on pure tensors. -/
theorem ext {N : Type*} [AddCommGroup N] [Module R N] {f g : Induced ρ →ₗ[R] N}
    (h : ∀ y m, f (pure ρ y m) = g (pure ρ y m)) : f = g := by
  have e : f.comp (relations ρ).mkQ = g.comp (relations ρ).mkQ := TensorProduct.ext' h
  exact LinearMap.ext fun x => by
    obtain ⟨x, rfl⟩ := (relations ρ).mkQ_surjective x
    exact DFunLike.congr_fun e x

/-- Left multiplication by an algebra element on the induced module. -/
def left (x : Y) : Module.End R (Induced ρ) :=
  (relations ρ).mapQ (relations ρ) ((LinearMap.mulLeft R x).rTensor M) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, b, m, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, map_sub, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
    exact Submodule.subset_span ⟨x*y, b, m, by simp only [LinearMap.mulLeft_apply, mul_assoc]⟩)

/-- Left multiplication acts on the first factor. -/
theorem left_pure (x y : Y) (m : M) : left ρ x (pure ρ y m) = pure ρ (x*y) m := rfl

/-- The induced representation. -/
def action : Y →ₐ[R] Module.End R (Induced ρ) where
  toFun := left ρ
  map_zero' := by
    apply ext
    intro y m
    rw [left_pure, zero_mul, pure, zero_tmul, map_zero, LinearMap.zero_apply]
  map_one' := by
    apply ext
    intro y m
    rw [left_pure, one_mul, one_apply_eq_self]
  map_add' x z := by
    apply ext
    intro y m
    rw [LinearMap.add_apply, left_pure, left_pure, left_pure, add_mul]
    simp only [pure, add_tmul, map_add]
  map_mul' x z := by
    apply ext
    intro y m
    rw [mul_apply_eq_comp, left_pure, left_pure, left_pure, mul_assoc]
  commutes' r := by
    apply ext
    intro y m
    rw [left_pure, ← Algebra.smul_def, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self]
    exact (relations ρ).mkQ.map_smul r (y ⊗ₜ[R] m)

/-- The action on a pure class is given by multiplication. -/
@[simp] theorem action_pure (x y : Y) (m : M) : action ρ x (pure ρ y m) = pure ρ (x*y) m := rfl

variable (b : Module.Basis I B.op Y)

/-- Summing the basis tensors with their given module coefficients. -/
def assemble : (I →₀ M) →ₗ[R] Induced ρ :=
  Finsupp.lsum R fun i => (relations ρ).mkQ.comp (TensorProduct.mk R Y M (b i))

/-- A single summand assembles to its pure class. -/
@[simp] theorem assemble_single (i : I) (m : M) :
    assemble ρ b (Finsupp.single i m) = pure ρ (b i) m := by
  rw [assemble, Finsupp.lsum_single]
  rfl

/-- The coefficient of the i-th right basis vector acts on the second tensor factor. -/
def coordinates : Y →ₗ[R] M →ₗ[R] (I →₀ M) where
  toFun y :=
    { toFun := fun m => (b.repr y).mapRange (fun c => ρ (B.linearEquivOp.symm c) m) (by simp)
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  map_add' := by intros; ext; simp
  map_smul' := by
    intro r y
    have h : b.repr (r • y) = r • b.repr y := (b.repr.restrictScalars R).map_smul r y
    ext
    simp [h]

/-- Evaluate the coordinates on a representative. -/
theorem coordinates_apply (y : Y) (m : M) (i : I) :
    coordinates ρ b y m i = ρ (B.linearEquivOp.symm (b.repr y i)) m := rfl

/-- The coordinates respect the balancing relations. -/
theorem coordinates_balance (y : Y) (c : B) (m : M) :
    coordinates ρ b (y * c) m = coordinates ρ b y (ρ c m) := by
  ext i
  rw [coordinates_apply, coordinates_apply]
  change ρ (B.linearEquivOp.symm (b.repr (B.linearEquivOp c • y) i)) m = _
  rw [map_smul, Finsupp.smul_apply]
  change ρ (B.linearEquivOp.symm (b.repr y i) * c) m = _
  rw [map_mul, mul_apply_eq_comp]

/-- The coordinate map on the balanced tensor product. -/
def extract : Induced ρ →ₗ[R] (I →₀ M) :=
  (relations ρ).liftQ (TensorProduct.lift (coordinates ρ b)) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, c, m, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, TensorProduct.lift.tmul, TensorProduct.lift.tmul,
      coordinates_balance, sub_self])

/-- Extracting a pure class uses the right coordinates of its first factor. -/
@[simp] theorem extract_pure (y : Y) (m : M) : extract ρ b (pure ρ y m) = coordinates ρ b y m := rfl

/-- Extraction on a basis vector gives a single summand. -/
theorem extract_basis (i : I) (m : M) :
    extract ρ b (pure ρ (b i) m) = Finsupp.single i m := by
  classical
  ext j
  rw [extract_pure, coordinates_apply, Module.Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply]
  split <;> simp [show B.linearEquivOp.symm 1 = 1 from rfl]

/-- The map `assemble` is injective, because the coordinate map is a left inverse. -/
theorem assemble_injective : Function.Injective (assemble ρ b) := by
  have h : Function.LeftInverse (extract ρ b) (assemble ρ b) := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | single i m => rw [assemble_single, extract_basis]
  exact h.injective

/-- Every class is a sum of classes with basis elements in the first slot. -/
theorem assemble_surjective : Function.Surjective (assemble ρ b) := by
  let N := LinearMap.range (assemble ρ b)
  have h (y : Y) (m : M) : pure ρ y m ∈ N := by
    rw [← b.linearCombination_repr y, Finsupp.linearCombination_apply, Finsupp.sum, pure,
      sum_tmul, map_sum]
    apply Submodule.sum_mem
    intro i _
    change pure ρ (b i * (B.linearEquivOp.symm (b.repr y i) : Y)) m ∈ N
    rw [balance]
    exact ⟨_, assemble_single _ _ _ _⟩
  intro x
  obtain ⟨x, rfl⟩ := (relations ρ).mkQ_surjective x
  change (relations ρ).mkQ x ∈ N
  induction x using TensorProduct.inductionOn with
  | tmul y m => exact h y m
  | add _ _ h k => rw [map_add]; exact add_mem h k

/-- A right basis identifies induction with the direct sum of copies of the original module. -/
def directSum : (I →₀ M) ≃ₗ[R] Induced ρ :=
  LinearEquiv.ofBijective _ ⟨assemble_injective ρ b, assemble_surjective ρ b⟩

/-- The direct sum identification sends each summand to the corresponding pure class. -/
@[simp] theorem directSum_single (i : I) (m : M) :
    directSum ρ b (Finsupp.single i m) = pure ρ (b i) m := assemble_single ρ b i m

end VertexAlgebraTools.Induction
