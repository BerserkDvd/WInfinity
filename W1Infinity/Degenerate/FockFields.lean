module

public import W1Infinity.Degenerate.LineEnds
public import W1Infinity.OneBoson
public import W1Infinity.VertexAlgebra.VertexOperators

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The degenerate fields of one free boson

Let `K` be a field that contains `ℚ`, and let `ψ ≠ 0` be a level at which the central charge of `W_{1+∞}` is one. This
is the level of a free boson of one of the three kinds. Then `W_{1+∞}` acts on the space of one free boson through the
homomorphism `oneBoson`, and by a shift of the zero mode on the same space with any momentum `p`. We denote these
modules by `FockSpace hψ hc p`. The modes of the current are `J_n + p δ_{n,0}` (`modeJ_fock`), and `V₋₂` is the mode
of the cube of the current divided by `3ψ²` (`modeV_fock`).

The vertex operator of charge `q` is a field from `FockSpace p` to `FockSpace (p + q)`. **It gives the two degenerate
fields** `φ⁻` and `φ⁺` of a line with the parameter `ε`:

* `isInsertion_fieldLeft`: for `q = -1/ε` it is a line that ends from the left.
* `isInsertion_fieldRight`: for `q = 1/ε` it is a line that ends from the right.

The condition on `ε` is `ψε(ε - σ₃ψ) = 1`. For three parameters `ε₀ + ε₁ + ε₂ = 0` and a boson of the kind `j`, whose
level is `-ε_j/σ₃`, it holds for the lines of the two kinds `k ≠ j` (`fieldParameters`).

**Every level.** Let `S` be any module of `W_{1+∞}` at a level `χ`. Then `φ⁻ ⊗ 1` is a line end on `FockSpace p ⊗ S`,
and `1 ⊗ φ⁺` is one on `S ⊗ FockSpace p`, at the levels `ψ + χ` and `χ + ψ` (`isInsertion_fieldLeft_tensor`,
`isInsertion_fieldRight_tensor`). The coproduct is ordered, and the factors cannot be exchanged.

The fields are not zero: the coefficient of the leading power of `φ(x)|p⟩` is `|p + q⟩` (`fockField_vac`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Degenerate

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra W1Inf Exponential
open W1Infinity.Algebra hiding invFact
open scoped TensorProduct

/-! ### Modules on which the field of spin three is the cube of the current -/

section Cube

variable {R V M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]
  [AddCommGroup M] [Module R M] [VertexModule R V M]

/-- The modes of the square `a₍₋₁₎a` on a module. -/
theorem act_sq (a : V) (n : ℤ) (v : M) : VertexModule.act (R := R) n (prod (𝕜 := R) (-1) a a) v =
    sqMode (fun n => VertexModule.act (R := R) (M := M) n a) n v := by
  rw [VertexModule.normal_formula, ModeFamily.finiteSum_eq_finsum, sqMode]

/-- The mode with the index zero of the cube `a₍₋₁₎(a₍₋₁₎a)` on a module. -/
theorem act_cube (a : V) (v : M) :
    VertexModule.act (R := R) 0 (prod (𝕜 := R) (-1) a (prod (𝕜 := R) (-1) a a)) v =
      cubeMode (fun n => VertexModule.act (R := R) (M := M) n a) v := by
  rw [VertexModule.normal_formula, ModeFamily.finiteSum_eq_finsum, cubeMode]
  refine finsum_congr fun j => ?_
  rw [act_sq, act_sq, zero_add, show (0 : ℤ) - 1 - j = -1 - j by ring]

end Cube

/-! ### Fock modules -/

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ : K}

/-- **The Fock module** of one free boson with the momentum `p`, at a level at which the central charge is one. -/
def FockSpace (_ : ψ ≠ 0) (_ : centralCharge ε₁ ε₂ ψ = 1) (_ : K) : Type _ := MultiHeisenbergVOA K 1 ψ

variable (hψ : ψ ≠ 0) (hc : centralCharge ε₁ ε₂ ψ = 1) (p : K)

instance : AddCommGroup (FockSpace hψ hc p) := inferInstanceAs (AddCommGroup (MultiHeisenbergVOA K 1 ψ))
instance : Module K (FockSpace hψ hc p) := inferInstanceAs (Module K (MultiHeisenbergVOA K 1 ψ))

/-- The free boson is a current of level `ψ`. -/
theorem boson_isCurrent : IsCurrent (R := K) (MultiHeisenbergVOA.J (κ := ψ) (0 : Fin 1)) ψ := isCurrent_boson ψ 0

/-- The zero mode of the boson vanishes on the vacuum module. -/
theorem boson_zero (x : MultiHeisenbergVOA K 1 ψ) : prod (𝕜 := K) 0 (MultiHeisenbergVOA.J (κ := ψ) (0 : Fin 1)) x =
    0 := by
  rw [MultiHeisenbergVOA.prod_J, MultiHeisenbergVOA.aMode_zero, LinearMap.zero_apply]

/-- The positive modes of the boson are locally nilpotent. -/
theorem boson_isNil (x : MultiHeisenbergVOA K 1 ψ) :
    ∃ N, IsNil K (MultiHeisenbergVOA.J (κ := ψ) (0 : Fin 1)) N x := by
  let S : Submodule K (MultiHeisenbergVOA K 1 ψ) :=
    { carrier := {x | ∃ N, IsNil K (MultiHeisenbergVOA.J (κ := ψ) (0 : Fin 1)) N x}
      add_mem' := by
        rintro x y ⟨N, hN⟩ ⟨M, hM⟩
        exact ⟨max N M, (hN.mono (le_max_left _ _)).add (hM.mono (le_max_right _ _))⟩
      zero_mem' := ⟨0, fun l _ => by simpa using annWord_smul (R := K) l (0 : K) (0 : MultiHeisenbergVOA K 1 ψ)⟩
      smul_mem' := by
        rintro c x ⟨N, hN⟩
        exact ⟨N, hN.smul c⟩ }
  have hS : allWords K (fun i : Fin 1 => MultiHeisenbergVOA.J (κ := ψ) i) ≤ S := by
    refine allWords_le ⟨1, fun l hl => ?_⟩ fun i r x hx => ?_
    · obtain ⟨n, l, rfl⟩ := List.exists_cons_of_length_pos hl
      rw [annWord_cons, prod_vac_nonneg _ _ (by omega)]
      simpa using annWord_smul (R := K) l (0 : K) (0 : MultiHeisenbergVOA K 1 ψ)
    · obtain ⟨N, hN⟩ := hx
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact ⟨N + 1, hN.create boson_isCurrent r⟩
  rw [allWords_J] at hS
  exact hS Submodule.mem_top

/-- The boson with the momentum `p` as a module of the Heisenberg vertex algebra. -/
@[reducible] def heisenbergModule (p : K) : VertexModule K (MultiHeisenbergVOA K 1 ψ) (MultiHeisenbergVOA K 1 ψ) :=
  letI := VertexModule.adjoint K (MultiHeisenbergVOA K 1 ψ)
  VertexModule.shift (ModuleShift.isCurrent_smul (p * ψ⁻¹) (boson_isCurrent (ψ := ψ)))
    (ModuleShift.prod_zero_smul (p * ψ⁻¹) boson_zero) (ModuleShift.exists_isNil_smul (p * ψ⁻¹) boson_isNil)

include hψ in
/-- The modes of the boson with the momentum `p`. -/
theorem heisenbergModule_act (n : ℤ) (v : MultiHeisenbergVOA K 1 ψ) :
    (heisenbergModule (ψ := ψ) p).act n (MultiHeisenbergVOA.J 0) v =
      momentumMode (MultiHeisenbergVOA.J (κ := ψ) (0 : Fin 1)) p n v := by
  let := VertexModule.adjoint K (MultiHeisenbergVOA K 1 ψ)
  refine (VertexModule.shift_smul_act_self (M := MultiHeisenbergVOA K 1 ψ) (boson_isCurrent (ψ := ψ)) boson_zero
    boson_isNil (p * ψ⁻¹) n v).trans ?_
  rw [mul_assoc, inv_mul_cancel₀ hψ, mul_one, momentumMode, LinearMap.add_apply, VertexModule.adjoint_act]
  split_ifs
  · rfl
  · rw [zero_smul, LinearMap.zero_apply]

/-- The cube of the boson, divided by `3ψ²`. -/
theorem heisenbergModule_cube (c : K) (v : MultiHeisenbergVOA K 1 ψ) :
    (heisenbergModule (ψ := ψ) p).act 0 (c • prod (𝕜 := K) (-1) (MultiHeisenbergVOA.J 0)
      (prod (𝕜 := K) (-1) (MultiHeisenbergVOA.J 0) (MultiHeisenbergVOA.J 0))) v =
        c • cubeMode (fun n => (heisenbergModule (ψ := ψ) p).act n (MultiHeisenbergVOA.J 0)) v := by
  let := heisenbergModule (ψ := ψ) p
  rw [map_smul, LinearMap.smul_apply]
  exact congrArg _ (act_cube (M := MultiHeisenbergVOA K 1 ψ) _ v)

instance : VertexModule K (W1Inf K ε₁ ε₂ ψ) (FockSpace hψ hc p) :=
  letI : VertexModule K (MultiHeisenbergVOA K 1 ψ) (FockSpace hψ hc p) := heisenbergModule p
  VertexModule.comap (oneBoson hψ hc)

/-- The modes of the current on the Fock module. -/
theorem modeJ_fock (n : ℤ) : modeJ ε₁ ε₂ ψ (FockSpace hψ hc p) n =
    momentumMode (MultiHeisenbergVOA.J (κ := ψ) (0 : Fin 1)) p n :=
  LinearMap.ext fun v => (congrArg (fun a => (heisenbergModule (ψ := ψ) p).act n a v) (oneBoson_J hψ hc)).trans
    (heisenbergModule_act hψ p n v)

/-- The field of spin three on the Fock module is `J³/(3ψ²)`. -/
theorem modeV_fock (v : FockSpace hψ hc p) : modeV ε₁ ε₂ ψ (FockSpace hψ hc p) (-2) v =
    (third K * ψ⁻¹ ^ 2) • cubeMode (modeJ ε₁ ε₂ ψ (FockSpace hψ hc p)) v := by
  have e : modeJ ε₁ ε₂ ψ (FockSpace hψ hc p) =
      fun n => (heisenbergModule (ψ := ψ) p).act n (MultiHeisenbergVOA.J 0) := funext fun n =>
    congrArg (fun a => (heisenbergModule (ψ := ψ) p).act n a) (oneBoson_J hψ hc)
  rw [e]
  exact (congrArg (fun a => (heisenbergModule (ψ := ψ) p).act 0 a v) (oneBoson_spin3 hψ hc)).trans
    (heisenbergModule_cube p _ v)

/-- **The vertex operator** of charge `q` from the momentum `p` to the momentum `p + q`: the coefficient of the power
`x^{i + qp/ψ}`. -/
def fockField (q : K) (i : ℤ) : FockSpace hψ hc p →ₗ[K] FockSpace hψ hc (p + q) :=
  (vertexOp (V := MultiHeisenbergVOA K 1 ψ) (boson_isCurrent (ψ := ψ)) boson_zero boson_isNil (q * ψ⁻¹) i :
    MultiHeisenbergVOA K 1 ψ →ₗ[K] MultiHeisenbergVOA K 1 ψ)

/-- The vertex operator is an exponential field. -/
theorem isExponential_fockField (q : K) : IsExponential (modeJ ε₁ ε₂ ψ (FockSpace hψ hc p))
    (modeJ ε₁ ε₂ ψ (FockSpace hψ hc (p + q))) ψ q (q * ψ⁻¹ * p) (fockField hψ hc p q) := by
  have e : q * ψ⁻¹ * ψ = q := by rw [mul_assoc, inv_mul_cancel₀ hψ, mul_one]
  have h := isExponential_vertexOp (boson_isCurrent (ψ := ψ)) boson_zero boson_isNil (q * ψ⁻¹) p
  rw [e] at h
  rw [funext (modeJ_fock hψ hc p), funext (modeJ_fock hψ hc (p + q))]
  exact h

variable {ε : K} (hε : ε ≠ 0) (hk : ψ * ε * (ε - sigma₃ ε₁ ε₂ * ψ) = 1)

include hε hk

/-- **The degenerate field `φ⁻`** of one boson: the vertex operator of charge `-1/ε` is a line that ends from the
left. -/
theorem isInsertion_fieldLeft : IsInsertion ε₁ ε₂ ψ (leftEnd ε ε⁻¹ (-ε⁻¹ * ψ⁻¹ * p))
    (fieldOp (fockField hψ hc p (-ε⁻¹))) :=
  isInsertion_leftEnd_of_isExponential (inv_mul_cancel₀ hψ) (inv_mul_cancel₀ hε) hk (modeV_fock hψ hc _)
    (modeV_fock hψ hc _) (isExponential_fockField hψ hc p _)

/-- **The degenerate field `φ⁺`** of one boson: the vertex operator of charge `1/ε` is a line that ends from the
right. -/
theorem isInsertion_fieldRight : IsInsertion ε₁ ε₂ ψ (rightEnd ε ε⁻¹ (ε⁻¹ * ψ⁻¹ * p))
    (fieldOp (fockField hψ hc p ε⁻¹)) :=
  isInsertion_rightEnd_of_isExponential (inv_mul_cancel₀ hψ) (inv_mul_cancel₀ hε) hk (modeV_fock hψ hc _)
    (modeV_fock hψ hc _) (isExponential_fockField hψ hc p _)

section Tensor

attribute [local instance] tensorModule

variable (S : Type*) [AddCommGroup S] [Module K S] {χ : K} [VertexModule K (W1Inf K ε₁ ε₂ χ) S]

/-- **The field `φ⁻ ⊗ 1` at every level.** -/
theorem isInsertion_fieldLeft_tensor : IsInsertion ε₁ ε₂ (ψ + χ) (leftEnd ε ε⁻¹ (-ε⁻¹ * ψ⁻¹ * p))
    (rTensorOp (fieldOp (fockField hψ hc p (-ε⁻¹))) S) :=
  (isInsertion_fieldLeft hψ hc p hε hk).rTensor rfl

/-- **The field `1 ⊗ φ⁺` at every level.** -/
theorem isInsertion_fieldRight_tensor : IsInsertion ε₁ ε₂ (χ + ψ) (rightEnd ε ε⁻¹ (ε⁻¹ * ψ⁻¹ * p))
    (lTensorOp (fieldOp (fockField hψ hc p ε⁻¹)) S) :=
  (isInsertion_fieldRight hψ hc p hε hk).lTensor rfl

end Tensor

omit hε hk

omit [Algebra ℚ K] in
/-- The parameters of the fields. Let `ε₀ + ε₁ + ε₂ = 0`, with all `εᵢ ≠ 0`. The level `ψ = -ε_j/(ε₀ε₁ε₂)` of a boson
of the kind `j` is not zero, the central charge there is one, and the condition for a line end of the kind `k` holds
for `k ≠ j`. -/
theorem fieldParameters {ε : Fin 3 → K} (hs : ∑ i, ε i = 0) (h0 : ∀ i, ε i ≠ 0) (j : Fin 3) :
    -(ε j / ∏ i, ε i) ≠ 0 ∧ centralCharge (ε 0) (ε 1) (-(ε j / ∏ i, ε i)) = 1 ∧ ∀ k, k ≠ j →
      -(ε j / ∏ i, ε i) * ε k * (ε k - sigma₃ (ε 0) (ε 1) * -(ε j / ∏ i, ε i)) = 1 := by
  have h2 : ε 2 = -ε 0 - ε 1 := by rw [Fin.sum_univ_three] at hs; linear_combination hs
  have a := h0 0
  have b := h0 1
  have c := h0 2
  rw [h2] at c
  refine ⟨neg_ne_zero.mpr (div_ne_zero (h0 j) (Finset.prod_ne_zero_iff.mpr fun i _ => h0 i)), ?_, ?_⟩
  · have e := one_sub_centralCharge (ε 0) (ε 1) (-(ε j / ∏ i, ε i))
    have z : (1 + ε 0 * ε 1 * -(ε j / ∏ i, ε i)) * (1 + ε 1 * eps₃ (ε 0) (ε 1) * -(ε j / ∏ i, ε i)) *
        (1 + eps₃ (ε 0) (ε 1) * ε 0 * -(ε j / ∏ i, ε i)) = 0 := by
      rw [Fin.prod_univ_three, h2, eps₃]
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h2] <;> field_simp <;> ring
    rw [z] at e
    linear_combination -e
  · intro k hk
    rw [Fin.prod_univ_three, h2, sigma₃, eps₃]
    fin_cases j <;> fin_cases k <;> first
      | exact absurd rfl hk
      | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h2]; field_simp; ring)

/-! ### The vacuum and the correlators -/

/-- The highest weight vector `|p⟩` of the Fock module. -/
def fockVac : FockSpace hψ hc p := (vac (𝕜 := K) : MultiHeisenbergVOA K 1 ψ)

/-- The functional `⟨p|` on the Fock module: the coefficient of the highest weight vector. -/
def fockCovac : FockSpace hψ hc p →ₗ[K] K :=
  (MultiHeisenbergVOA.counit : MultiHeisenbergVOA K 1 ψ →ₗ[K] K)

/-- `⟨p|p⟩ = 1`. -/
theorem fockCovac_vac : fockCovac hψ hc p (fockVac hψ hc p) = 1 := MultiHeisenbergVOA.counit_vac

/-- The field on the highest weight vector: `φ(x)|p⟩ = x^{qp/ψ} exp((q/ψ) ∑_{n ≥ 1} J₋ₙxⁿ/n)|p + q⟩`. -/
theorem fockField_vac_eq (q : K) (i : ℤ) : fockField hψ hc p q i (fockVac hψ hc p) =
    creationExp (MultiHeisenbergVOA.J (κ := ψ) (0 : Fin 1)) (q * ψ⁻¹) i (vac (𝕜 := K)) := by
  have hS : ∀ k ∉ ({0} : Finset ℤ), annihilationExp (MultiHeisenbergVOA.J (κ := ψ) (0 : Fin 1)) (q * ψ⁻¹) k
      (vac (𝕜 := K)) = 0 := fun k hk => by
    rcases lt_or_ge k 0 with h | h
    · rw [annihilationExp, expSeq_neg h, LinearMap.zero_apply]
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
      have hk0 : 0 < k := by
        rw [Finset.mem_singleton] at hk; omega
      refine (isUnit_natCast_of_pos (R := K) hk0).smul_eq_zero.mp ?_
      have h1 := LinearMap.congr_fun (natCast_smul_expSeq (R := K)
        (annihilation_comm (boson_isCurrent (ψ := ψ)) (q * ψ⁻¹)) (le_refl k)) (vac (𝕜 := K))
      rw [LinearMap.smul_apply, LinearMap.sum_apply] at h1
      refine h1.trans (Finset.sum_eq_zero fun j _ => ?_)
      rw [mul_apply_eq_comp, LinearMap.smul_apply, prod_vac_nonneg _ _ (by omega), smul_zero, map_zero]
  refine (vertexOp_eq_sum (boson_isCurrent (ψ := ψ)) boson_zero boson_isNil (q * ψ⁻¹) i (vac (𝕜 := K)) hS).trans ?_
  rw [Finset.sum_singleton, add_zero, annihilationExp, expSeq_zero]
  rfl

/-- **The leading coefficient**: `φ(x)|p⟩ = x^{qp/ψ}(|p + q⟩ + O(x))`. In particular the field is not zero. -/
theorem fockField_vac (q : K) : fockField hψ hc p q 0 (fockVac hψ hc p) = fockVac hψ hc (p + q) := by
  rw [fockField_vac_eq, creationExp, expSeq_zero]
  rfl

/-- The modes `J_m`, `m ≥ 0`, annihilate the vacuum `|0⟩`. -/
theorem modeJ_fockVac (m : ℕ) : modeJ ε₁ ε₂ ψ (FockSpace hψ hc 0) m (fockVac hψ hc 0) = 0 := by
  have e : momentumMode (MultiHeisenbergVOA.J (κ := ψ) (0 : Fin 1)) (0 : K) m (vac (𝕜 := K)) = 0 := by
    rw [momentumMode, LinearMap.add_apply, prod_vac_nonneg _ _ (Int.natCast_nonneg m), zero_add, zero_smul, ite_self,
      LinearMap.zero_apply]
  rw [modeJ_fock]
  exact e

/-- `energyOp` annihilates the vacuum `|0⟩`. -/
theorem energyOp_fockVac : energyOp ε₁ ε₂ ψ (FockSpace hψ hc 0) (fockVac hψ hc 0) = 0 := by
  have h := modeJ_fockVac hψ hc
  rw [energyOp_apply, modeV_fock, cubeMode, finsum_eq_zero_of_forall_eq_zero, smul_zero, zero_add,
    finsum_eq_zero_of_forall_eq_zero, smul_zero]
  · intro m
    rw [h, map_zero, smul_zero]
  · intro j
    have z : ∀ n : ℕ, sqMode (modeJ ε₁ ε₂ ψ (FockSpace hψ hc 0)) n (fockVac hψ hc 0) = 0 := fun n => by
      refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
      have e : modeJ ε₁ ε₂ ψ (FockSpace hψ hc 0) (n + k) (fockVac hψ hc 0) = 0 := by
        exact_mod_cast h (n + k)
      rw [e, h, map_zero, map_zero, add_zero]
    rw [z, h, map_zero, zero_add]
    exact finsum_eq_zero_of_forall_eq_zero fun k => by rw [map_zero, map_zero, map_zero, map_zero, add_zero]

/-- The functional `⟨p|` vanishes on the images of `J₋₁, J₋₂, …`. -/
theorem fockCovac_modeJ (r : ℕ) (v : FockSpace hψ hc p) :
    fockCovac hψ hc p (modeJ ε₁ ε₂ ψ (FockSpace hψ hc p) (-1 - r) v) = 0 := by
  rw [modeJ_fock, momentumMode, ite_eq_right (by omega), add_zero]
  exact counit_create 0 r v

/-- The functional `⟨p|` vanishes on the image of `energyOp`. -/
theorem fockCovac_energyOp (v : FockSpace hψ hc p) :
    fockCovac hψ hc p (energyOp ε₁ ε₂ ψ (FockSpace hψ hc p) v) = 0 := by
  have h := fockCovac_modeJ hψ hc p
  -- a functional that vanishes on every term vanishes on the sum
  have key : ∀ f : ℕ → FockSpace hψ hc p, (∀ j, fockCovac hψ hc p (f j) = 0) → fockCovac hψ hc p (∑ᶠ j, f j) = 0 :=
    fun f hf => finsum_induction (fun x => fockCovac hψ hc p x = 0) (map_zero _)
      (fun x y hx hy => by rw [map_add, hx, hy, add_zero]) hf
  rw [energyOp_apply, modeV_fock, map_add, map_smul, map_smul, cubeMode, key, key, smul_zero, smul_zero, add_zero]
  · intro m
    rw [map_smul, show (-2 : ℤ) - m = -1 - ((m + 1 : ℕ) : ℤ) by push_cast; ring, h, smul_zero]
  · intro j
    rw [map_add, h, zero_add, sqMode]
    refine key _ fun k => ?_
    rw [map_add, h, zero_add, show (-1 : ℤ) - j - 1 - k = -1 - ((j + 1 + k : ℕ) : ℤ) by push_cast; ring, h]

/-- **The equation `H_L G = G H_R` for one boson.** For every insertion `O` from the Fock module with the momentum `0`
to the one with the momentum `p`, for example for a product of line ends, the correlator `⟨p|O|0⟩` is annihilated by
the sum of the kinetic term and the potential. -/
theorem fock_correlator {P : Type*} [AddCommGroup P] [Module K P] {d : LineData K P}
    {O : P →ₗ[K] FockSpace hψ hc 0 →ₗ[K] FockSpace hψ hc p} (h : IsInsertion ε₁ ε₂ ψ d O) (f : P) :
    ∀ᶠ k : ℕ in Filter.atTop, fockCovac hψ hc p (O (d.kinetic f) (fockVac hψ hc 0)) +
      ∑ m ∈ Finset.range k, ((m : K) + 1) * fockCovac hψ hc p (O (d.potential m f) (fockVac hψ hc 0)) = 0 :=
  h.correlator (energyOp_fockVac hψ hc) (modeJ_fockVac hψ hc) (fockCovac_energyOp hψ hc p) (fun m u => by
    rw [show (-(m : ℤ) - 2) = -1 - ((m + 1 : ℕ) : ℤ) by push_cast; ring, fockCovac_modeJ]) f

end W1Infinity.Degenerate
