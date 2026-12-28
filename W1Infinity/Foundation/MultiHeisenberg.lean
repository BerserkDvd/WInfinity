module

public import W1Infinity.Foundation.Reconstruction
public import W1Infinity.Foundation.DualNumbers
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Independent Heisenberg currents

The polynomial Fock space for `L` bosons of common level `κ` carries a vertex algebra over
a commutative ℚ-algebra. Negative modes multiply by variables and positive modes act by
scaled partial derivatives. At level zero the resulting vertex algebra is commutative.

The construction includes the vacuum functional, the diagonal Shapovalov pairing and
the maps that embed an indexed family into a larger one. The pairing is positive
definite over ℚ at level one. No invertibility hypothesis on the level enters the
construction of the vertex algebra or the embeddings.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open W1Infinity.Algebra
open W1Infinity.VOA

namespace W1Infinity.Fock

/-! ### The polynomial model -/

section MultiBosonVOA

variable (𝕜 : Type*) [CommRing 𝕜] [Algebra ℚ 𝕜]

/-- Concrete $L$-boson Heisenberg VOA $\mathcal{H}_\kappa^{\otimes L}$, realized on the
polynomial Fock space `MvPolynomial (Fin L × ℕ) 𝕜` where `X (i, r)` represents the creation mode
$J^{[i]}_{(-1-r)}$ of the $i$-th free boson ($0 \le i < L$). -/
@[ext]
structure MultiHeisenbergVOA (L : ℕ) (κ : 𝕜) where
  val : MvPolynomial (Fin L × ℕ) 𝕜

namespace MultiHeisenbergVOA

variable {𝕜} {L : ℕ} {κ : 𝕜}

instance : Zero (MultiHeisenbergVOA 𝕜 L κ) := ⟨⟨0⟩⟩
instance : Add (MultiHeisenbergVOA 𝕜 L κ) := ⟨fun a b => ⟨a.val + b.val⟩⟩
instance : Neg (MultiHeisenbergVOA 𝕜 L κ) := ⟨fun a => ⟨-a.val⟩⟩
instance : Sub (MultiHeisenbergVOA 𝕜 L κ) := ⟨fun a b => ⟨a.val - b.val⟩⟩
instance : SMul 𝕜 (MultiHeisenbergVOA 𝕜 L κ) := ⟨fun c a => ⟨c • a.val⟩⟩

omit [Algebra ℚ 𝕜] in
@[simp] theorem zero_val : (0 : MultiHeisenbergVOA 𝕜 L κ).val = 0 := rfl
omit [Algebra ℚ 𝕜] in
@[simp] theorem add_val (a b : MultiHeisenbergVOA 𝕜 L κ) : (a + b).val = a.val + b.val := rfl
omit [Algebra ℚ 𝕜] in
@[simp] theorem neg_val (a : MultiHeisenbergVOA 𝕜 L κ) : (-a).val = -a.val := rfl
omit [Algebra ℚ 𝕜] in
@[simp] theorem sub_val (a b : MultiHeisenbergVOA 𝕜 L κ) : (a - b).val = a.val - b.val := rfl
omit [Algebra ℚ 𝕜] in
@[simp] theorem smul_val (c : 𝕜) (a : MultiHeisenbergVOA 𝕜 L κ) : (c • a).val = c • a.val := rfl

instance : AddCommGroup (MultiHeisenbergVOA 𝕜 L κ) where
  add_assoc a b c := by apply MultiHeisenbergVOA.ext; exact add_assoc a.val b.val c.val
  zero_add a := by apply MultiHeisenbergVOA.ext; exact zero_add a.val
  add_zero a := by apply MultiHeisenbergVOA.ext; exact add_zero a.val
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply MultiHeisenbergVOA.ext; exact neg_add_cancel a.val
  add_comm a b := by apply MultiHeisenbergVOA.ext; exact add_comm a.val b.val
  sub_eq_add_neg a b := by apply MultiHeisenbergVOA.ext; exact sub_eq_add_neg a.val b.val

instance : Module 𝕜 (MultiHeisenbergVOA 𝕜 L κ) where
  one_smul a := by apply MultiHeisenbergVOA.ext; exact one_smul 𝕜 a.val
  mul_smul r s a := by apply MultiHeisenbergVOA.ext; exact mul_smul r s a.val
  smul_zero r := by apply MultiHeisenbergVOA.ext; exact smul_zero r
  smul_add r a b := by apply MultiHeisenbergVOA.ext; exact smul_add r a.val b.val
  add_smul r s a := by apply MultiHeisenbergVOA.ext; exact add_smul r s a.val
  zero_smul a := by apply MultiHeisenbergVOA.ext; exact zero_smul 𝕜 a.val

/-- Linear equivalence between `MultiHeisenbergVOA 𝕜 L κ` and `MvPolynomial (Fin L × ℕ) 𝕜`. -/
def toPolyEquiv : MultiHeisenbergVOA 𝕜 L κ ≃ₗ[𝕜] MvPolynomial (Fin L × ℕ) 𝕜 where
  toFun := MultiHeisenbergVOA.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := MultiHeisenbergVOA.mk
  left_inv _ := rfl
  right_inv _ := rfl

omit [Algebra ℚ 𝕜] in
@[simp] theorem toPolyEquiv_apply (v : MultiHeisenbergVOA 𝕜 L κ) : toPolyEquiv v = v.val := rfl

omit [Algebra ℚ 𝕜] in
@[simp] theorem toPolyEquiv_symm_apply (p : MvPolynomial (Fin L × ℕ) 𝕜) :
    (toPolyEquiv (L := L) (κ := κ)).symm p = ⟨p⟩ := rfl

/-- Vacuum vector `|0⟩ = 1`. -/
def vac : MultiHeisenbergVOA 𝕜 L κ := ⟨1⟩

omit [Algebra ℚ 𝕜] in
@[simp] theorem vac_val : (vac (L := L) (κ := κ)).val = 1 := rfl

/-- Dual vacuum functional `⟨0 | - ⟩ := aeval 0`. -/
def counit : MultiHeisenbergVOA 𝕜 L κ →ₗ[𝕜] 𝕜 :=
  (MvPolynomial.aeval (0 : Fin L × ℕ → 𝕜)).toLinearMap.comp toPolyEquiv.toLinearMap

omit [Algebra ℚ 𝕜] in
@[simp] theorem counit_apply (v : MultiHeisenbergVOA 𝕜 L κ) :
    counit v = MvPolynomial.aeval (0 : Fin L × ℕ → 𝕜) v.val := rfl

omit [Algebra ℚ 𝕜] in
@[simp] theorem counit_vac : counit (L := L) (κ := κ) vac = 1 := by simp [counit, vac]

/-- Lift a `𝕜`-linear endomorphism of `MvPolynomial (Fin L × ℕ) 𝕜` to `MultiHeisenbergVOA 𝕜 L κ`. -/
def liftPolyEnd (f : MvPolynomial (Fin L × ℕ) 𝕜 →ₗ[𝕜] MvPolynomial (Fin L × ℕ) 𝕜) :
    MultiHeisenbergVOA 𝕜 L κ →ₗ[𝕜] MultiHeisenbergVOA 𝕜 L κ :=
  toPolyEquiv.symm.toLinearMap.comp (f.comp toPolyEquiv.toLinearMap)

omit [Algebra ℚ 𝕜] in
@[simp] theorem liftPolyEnd_val (f : MvPolynomial (Fin L × ℕ) 𝕜 →ₗ[𝕜] MvPolynomial (Fin L × ℕ) 𝕜)
    (v : MultiHeisenbergVOA 𝕜 L κ) : (liftPolyEnd (L := L) (κ := κ) f v).val = f v.val := rfl

/-- Oscillator mode $J^{[i]}_{(m)}$ of the `i`-th free boson:
- `m < 0` (`m = -1 - r`): multiplication by `X (i, r)`,
- `m = 0`: `0`,
- `m > 0` (`m = r + 1`): `m * κ • ∂/∂X_{(i, r)}`. -/
def aMode (i : Fin L) (m : ℤ) : MultiHeisenbergVOA 𝕜 L κ →ₗ[𝕜] MultiHeisenbergVOA 𝕜 L κ :=
  if m < 0 then
    liftPolyEnd (LinearMap.mulLeft 𝕜 (MvPolynomial.X (i, Int.toNat (-1 - m))))
  else if m = 0 then
    0
  else
    liftPolyEnd (((m : 𝕜) * κ) • (MvPolynomial.pderiv (i, Int.toNat (m - 1))).toLinearMap)

omit [Algebra ℚ 𝕜] in
theorem aMode_neg_val (i : Fin L) (r : ℕ) (p : MultiHeisenbergVOA 𝕜 L κ) :
    (aMode (κ := κ) i (-1 - (r : ℤ)) p).val = MvPolynomial.X (i, r) * p.val := by
  simp only [aMode, show (-1 - (r : ℤ) < 0) by omega, ↓reduceIte, liftPolyEnd_val,
    LinearMap.mulLeft_apply]
  have h : Int.toNat (-1 - (-1 - (r : ℤ))) = r := by omega
  rw [h]

omit [Algebra ℚ 𝕜] in
@[simp] theorem aMode_zero (i : Fin L) : aMode (L := L) (κ := κ) i 0 = 0 := by simp [aMode]

omit [Algebra ℚ 𝕜] in
theorem aMode_pos_val (i : Fin L) (r : ℕ) (p : MultiHeisenbergVOA 𝕜 L κ) :
    (aMode (κ := κ) i ((r : ℤ) + 1) p).val =
      (((r + 1 : ℕ) : 𝕜) * κ) • MvPolynomial.pderiv (i, r) p.val := by
  simp only [aMode, show ¬((r : ℤ) + 1 < 0) by omega, show ((r : ℤ) + 1 ≠ 0) by omega, ↓reduceIte,
    liftPolyEnd_val, LinearMap.smul_apply, Derivation.coeFn_coe]
  have h : Int.toNat ((r : ℤ) + 1 - 1) = r := by omega
  rw [h]; push_cast; rfl

omit [Algebra ℚ 𝕜] in
theorem aMode_vac_nonneg (i : Fin L) {m : ℤ} (hm : 0 ≤ m) :
    aMode (L := L) (κ := κ) i m vac = 0 := by
  by_cases h0 : m = 0
  · subst h0; simp
  · apply MultiHeisenbergVOA.ext
    have hpos : m = ((Int.toNat (m - 1) : ℤ) + 1) := by omega
    rw [hpos, aMode_pos_val, vac_val, zero_val,
      show (1 : MvPolynomial (Fin L × ℕ) 𝕜) = MvPolynomial.C 1 from (map_one _).symm,
      MvPolynomial.pderiv_C, smul_zero]

omit [Algebra ℚ 𝕜] in
theorem aMode_comm (i j : Fin L) (m n : ℤ) (p : MultiHeisenbergVOA 𝕜 L κ) :
    aMode (κ := κ) i m (aMode (κ := κ) j n p) - aMode (κ := κ) j n (aMode (κ := κ) i m p) =
      (if i = j ∧ m + n = 0 then (m : 𝕜) * κ else 0) • p := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  by_cases hn0 : n = 0
  · subst hn0
    rw [aMode_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero, sub_self,
      ite_eq_right (fun h => hm0 (by omega)), zero_smul]
  apply MultiHeisenbergVOA.ext
  rw [sub_val, smul_val]
  by_cases hmn : m < 0
  · let r := Int.toNat (-1 - m)
    have hmr : m = -1 - (r : ℤ) := by omega
    rw [hmr]
    by_cases hnn : n < 0
    · let s := Int.toNat (-1 - n)
      have hns : n = -1 - (s : ℤ) := by omega
      rw [hns, aMode_neg_val, aMode_neg_val, aMode_neg_val, aMode_neg_val,
        ite_eq_right (fun h => by omega), zero_smul]
      ring
    · let s := Int.toNat (n - 1)
      have hns : n = (s : ℤ) + 1 := by omega
      rw [hns, aMode_neg_val, aMode_pos_val, aMode_pos_val, aMode_neg_val, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X, Pi.single_apply, smul_add,
        mul_smul_comm (((s + 1 : ℕ) : 𝕜) * κ) (MvPolynomial.X (i, r))
          (MvPolynomial.pderiv (j, s) p.val)]
      rw [show (((s + 1 : ℕ) : 𝕜) * κ) • (MvPolynomial.X (i, r) * MvPolynomial.pderiv (j, s) p.val) -
          ((((s + 1 : ℕ) : 𝕜) * κ) • ((if (i, r) = (j, s) then (1 : MvPolynomial (Fin L × ℕ) 𝕜) else 0) * p.val) +
           (((s + 1 : ℕ) : 𝕜) * κ) • (MvPolynomial.X (i, r) * MvPolynomial.pderiv (j, s) p.val)) =
          -((((s + 1 : ℕ) : 𝕜) * κ) •
            ((if (i, r) = (j, s) then (1 : MvPolynomial (Fin L × ℕ) 𝕜) else 0) * p.val)) by abel]
      by_cases hij : i = j ∧ r = s
      · rcases hij with ⟨rfl, hrs⟩
        rw [hrs, ite_eq_left rfl, ite_eq_left ⟨rfl, by omega⟩, one_mul, ← neg_smul]
        congr 1; push_cast; ring
      · have hne1 : ¬(i = j ∧ -1 - (r : ℤ) + ((s : ℤ) + 1) = 0) := by
          intro ⟨h1, h2⟩; exact hij ⟨h1, by omega⟩
        have hne2 : (i, r) ≠ (j, s) := fun h => hij (Prod.mk.inj h)
        rw [ite_eq_right hne1, ite_eq_right hne2, zero_mul, smul_zero, neg_zero, zero_smul]
  · let r := Int.toNat (m - 1)
    have hmr : m = (r : ℤ) + 1 := by omega
    rw [hmr]
    by_cases hnn : n < 0
    · let s := Int.toNat (-1 - n)
      have hns : n = -1 - (s : ℤ) := by omega
      rw [hns, aMode_pos_val, aMode_neg_val, aMode_neg_val, aMode_pos_val, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X, Pi.single_apply, smul_add,
        mul_smul_comm (((r + 1 : ℕ) : 𝕜) * κ) (MvPolynomial.X (j, s))
          (MvPolynomial.pderiv (i, r) p.val)]
      rw [show ((((r + 1 : ℕ) : 𝕜) * κ) •
              ((if (j, s) = (i, r) then (1 : MvPolynomial (Fin L × ℕ) 𝕜) else 0) * p.val) +
            (((r + 1 : ℕ) : 𝕜) * κ) • (MvPolynomial.X (j, s) * MvPolynomial.pderiv (i, r) p.val)) -
          (((r + 1 : ℕ) : 𝕜) * κ) • (MvPolynomial.X (j, s) * MvPolynomial.pderiv (i, r) p.val) =
          (((r + 1 : ℕ) : 𝕜) * κ) •
            ((if (j, s) = (i, r) then (1 : MvPolynomial (Fin L × ℕ) 𝕜) else 0) * p.val) by abel]
      by_cases hij : i = j ∧ r = s
      · rcases hij with ⟨rfl, hrs⟩
        rw [hrs, ite_eq_left rfl, ite_eq_left ⟨rfl, by omega⟩, one_mul]
        congr 1; push_cast; ring
      · have hne1 : ¬(i = j ∧ (r : ℤ) + 1 + (-1 - (s : ℤ)) = 0) := by
          intro ⟨h1, h2⟩; exact hij ⟨h1, by omega⟩
        have hne2 : (j, s) ≠ (i, r) := fun h => hij ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2.symm⟩
        rw [ite_eq_right hne1, ite_eq_right hne2, zero_mul, smul_zero, zero_smul]
    · let s := Int.toNat (n - 1)
      have hns : n = (s : ℤ) + 1 := by omega
      rw [hns, aMode_pos_val, aMode_pos_val, aMode_pos_val, aMode_pos_val,
        (MvPolynomial.pderiv (i, r)).map_smul, (MvPolynomial.pderiv (j, s)).map_smul,
        smul_smul, smul_smul, mul_comm (((r + 1 : ℕ) : 𝕜) * κ),
        MvPolynomial.pderiv_comm (i, r) (j, s), sub_self,
        ite_eq_right (fun h => by omega), zero_smul]

omit [Algebra ℚ 𝕜] in
theorem aMode_trunc (i : Fin L) (p : MultiHeisenbergVOA 𝕜 L κ) :
    ∃ N : ℕ, ∀ m : ℤ, (N : ℤ) ≤ m → aMode (κ := κ) i m p = 0 := by
  let N : ℕ := p.val.vars.sup Prod.snd + 2
  refine ⟨N, fun m hm => ?_⟩
  apply MultiHeisenbergVOA.ext
  let r := Int.toNat (m - 1)
  have hmr : m = (r : ℤ) + 1 := by omega
  rw [hmr, aMode_pos_val, zero_val]
  have hnotmem : (i, r) ∉ p.val.vars := by
    intro hmem
    have hle : r ≤ p.val.vars.sup Prod.snd := Finset.le_sup (f := Prod.snd) hmem
    omega
  rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars hnotmem, smul_zero]

/-- Generating free-boson field $J^{[i]}(z) = \sum_m J^{[i]}_{(m)} z^{-m-1}$. -/
def aField (i : Fin L) : VField 𝕜 (MultiHeisenbergVOA 𝕜 L κ) where
  mode := aMode i
  trunc := aMode_trunc i

/-- Dual-ring algebra homomorphism defining the multi-boson translation derivation `T_poly`. -/
def T_dualHom (L : ℕ) :
    MvPolynomial (Fin L × ℕ) 𝕜 →ₐ[𝕜] DualRing (MvPolynomial (Fin L × ℕ) 𝕜) :=
  MvPolynomial.aeval (R := 𝕜) (S₁ := DualRing (MvPolynomial (Fin L × ℕ) 𝕜))
    (fun p => ⟨MvPolynomial.X p, ((p.2 + 1 : ℕ) : 𝕜) • MvPolynomial.X (p.1, p.2 + 1)⟩)

omit [Algebra ℚ 𝕜] in
private theorem fst_T_dualHom (p : MvPolynomial (Fin L × ℕ) 𝕜) :
    (T_dualHom (𝕜 := 𝕜) L p).fst = p := by
  have h : (DualRing.fstAlgHom (𝕜 := 𝕜)).comp (T_dualHom (𝕜 := 𝕜) L) =
      AlgHom.id 𝕜 (MvPolynomial (Fin L × ℕ) 𝕜) := by
    ext x; simp [DualRing.fstAlgHom, T_dualHom]
  exact AlgHom.congr_fun h p

/-- Polynomial translation derivation
$T_{\mathrm{poly}} = \sum_{i, r} (r + 1) X_{(i, r+1)} \partial/\partial X_{(i, r)}$. -/
def T_poly (L : ℕ) : MvPolynomial (Fin L × ℕ) 𝕜 →ₗ[𝕜] MvPolynomial (Fin L × ℕ) 𝕜 where
  toFun p := (T_dualHom (𝕜 := 𝕜) L p).snd
  map_add' p q := by simp [map_add]
  map_smul' c p := by simp [map_smul]

/-- Translation operator `T` on `MultiHeisenbergVOA 𝕜 L κ`. -/
def T : MultiHeisenbergVOA 𝕜 L κ →ₗ[𝕜] MultiHeisenbergVOA 𝕜 L κ :=
  liftPolyEnd (T_poly (𝕜 := 𝕜) L)

omit [Algebra ℚ 𝕜] in
@[simp] theorem T_val (v : MultiHeisenbergVOA 𝕜 L κ) : (T (κ := κ) v).val = T_poly L v.val := rfl

omit [Algebra ℚ 𝕜] in
@[simp] theorem T_poly_one : T_poly (𝕜 := 𝕜) L 1 = 0 := by
  change (T_dualHom (𝕜 := 𝕜) L 1).snd = 0
  rw [map_one]; rfl

omit [Algebra ℚ 𝕜] in
@[simp] theorem T_vac : T (L := L) (κ := κ) vac = 0 := by
  apply MultiHeisenbergVOA.ext; exact T_poly_one

omit [Algebra ℚ 𝕜] in
theorem T_poly_C (c : 𝕜) : T_poly (𝕜 := 𝕜) L (MvPolynomial.C c) = 0 := by
  change (T_dualHom (𝕜 := 𝕜) L (MvPolynomial.C c)).snd = 0
  rw [T_dualHom, MvPolynomial.aeval_C]; rfl

omit [Algebra ℚ 𝕜] in
theorem T_poly_X (i : Fin L) (r : ℕ) :
    T_poly (𝕜 := 𝕜) L (MvPolynomial.X (i, r)) =
      ((r + 1 : ℕ) : 𝕜) • MvPolynomial.X (i, r + 1) := by
  change (T_dualHom (𝕜 := 𝕜) L (MvPolynomial.X (i, r))).snd = _
  rw [T_dualHom, MvPolynomial.aeval_X]

omit [Algebra ℚ 𝕜] in
theorem T_poly_mul (p q : MvPolynomial (Fin L × ℕ) 𝕜) :
    T_poly (𝕜 := 𝕜) L (p * q) = T_poly L p * q + p * T_poly L q := by
  change (T_dualHom (𝕜 := 𝕜) L (p * q)).snd = _
  rw [map_mul, DualRing.mul_snd, fst_T_dualHom, fst_T_dualHom]; rfl

omit [Algebra ℚ 𝕜] in
theorem T_aMode (i : Fin L) (m : ℤ) (p : MultiHeisenbergVOA 𝕜 L κ) :
    T (κ := κ) (aMode i m p) - aMode i m (T (κ := κ) p) = -(m : 𝕜) • aMode i (m - 1) p := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  apply MultiHeisenbergVOA.ext
  rw [sub_val, smul_val, T_val]
  by_cases hmn : m < 0
  · let r := Int.toNat (-1 - m)
    have hmr : m = -1 - (r : ℤ) := by omega
    rw [hmr, aMode_neg_val, aMode_neg_val, T_val,
      show -1 - (r : ℤ) - 1 = -1 - ((r + 1 : ℕ) : ℤ) by omega,
      aMode_neg_val, T_poly_mul, T_poly_X, add_sub_cancel_right, smul_mul_assoc]
    congr 1; push_cast; ring
  · let r := Int.toNat (m - 1)
    have hmr : m = (r : ℤ) + 1 := by omega
    rw [hmr, aMode_pos_val, aMode_pos_val, T_val, show (r : ℤ) + 1 - 1 = (r : ℤ) by omega]
    have hpderiv : ∀ q : MvPolynomial (Fin L × ℕ) 𝕜,
        T_poly (𝕜 := 𝕜) L (MvPolynomial.pderiv (i, r) q) -
          MvPolynomial.pderiv (i, r) (T_poly (𝕜 := 𝕜) L q) =
          if r = 0 then 0 else -((r : ℕ) : 𝕜) • MvPolynomial.pderiv (i, r - 1) q := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C a => simp [T_poly_C]
      | add f g hf hg =>
        simp only [map_add]
        rw [show (T_poly L (MvPolynomial.pderiv (i, r) f) + T_poly L (MvPolynomial.pderiv (i, r) g)) -
              (MvPolynomial.pderiv (i, r) (T_poly L f) + MvPolynomial.pderiv (i, r) (T_poly L g)) =
            (T_poly L (MvPolynomial.pderiv (i, r) f) - MvPolynomial.pderiv (i, r) (T_poly L f)) +
            (T_poly L (MvPolynomial.pderiv (i, r) g) - MvPolynomial.pderiv (i, r) (T_poly L g)) by abel,
          hf, hg]
        split_ifs <;> simp [smul_add]
      | mul_X f jk hf =>
        rcases jk with ⟨j, k⟩
        simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply, T_poly_mul,
          T_poly_X, map_add, (MvPolynomial.pderiv (i, r)).map_smul, mul_smul_comm]
        have hT0 : T_poly (𝕜 := 𝕜) L
            (if (j, k) = (i, r) then (1 : MvPolynomial (Fin L × ℕ) 𝕜) else 0) = 0 := by
          split_ifs <;> simp [T_poly_one]
        rw [hT0, mul_zero, add_zero]
        have hrearr :
            (T_poly L (MvPolynomial.pderiv (i, r) f) * MvPolynomial.X (j, k) +
              ((k + 1 : ℕ) : 𝕜) • (MvPolynomial.pderiv (i, r) f * MvPolynomial.X (j, k + 1)) +
              T_poly L f * (if (j, k) = (i, r) then (1 : MvPolynomial (Fin L × ℕ) 𝕜) else 0)) -
            ((MvPolynomial.pderiv (i, r) (T_poly L f) * MvPolynomial.X (j, k) +
                T_poly L f * (if (j, k) = (i, r) then (1 : MvPolynomial (Fin L × ℕ) 𝕜) else 0)) +
              (((k + 1 : ℕ) : 𝕜) • (MvPolynomial.pderiv (i, r) f * MvPolynomial.X (j, k + 1) +
                f * (if (j, k + 1) = (i, r) then (1 : MvPolynomial (Fin L × ℕ) 𝕜) else 0)))) =
            (T_poly L (MvPolynomial.pderiv (i, r) f) - MvPolynomial.pderiv (i, r) (T_poly L f)) *
                MvPolynomial.X (j, k) -
              ((k + 1 : ℕ) : 𝕜) •
                (f * (if (j, k + 1) = (i, r) then (1 : MvPolynomial (Fin L × ℕ) 𝕜) else 0)) := by
          rw [smul_add, sub_mul]; abel
        rw [hrearr, hf]
        cases r with
        | zero => simp
        | succ r' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, neg_smul, smul_add,
            neg_mul, smul_mul_assoc]
          by_cases hij : i = j ∧ k = r'
          · rcases hij with ⟨rfl, rfl⟩
            simp only [↓reduceIte, mul_one]
            abel
          · have hne1 : (j, k) ≠ (i, r') := fun h => by cases h; exact hij ⟨rfl, rfl⟩
            have hne2 : (j, k + 1) ≠ (i, r' + 1) := fun h => by cases h; exact hij ⟨rfl, rfl⟩
            simp only [hne1, hne2, ↓reduceIte, mul_zero, smul_zero, sub_zero, neg_zero, add_zero]
    rw [map_smul, ← smul_sub, hpderiv p.val]
    cases r with
    | zero => simp [aMode_zero]
    | succ r' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_succ]
      rw [aMode_pos_val i r' p, smul_smul, smul_smul]
      congr 1; push_cast; ring

/-- `StrongGeneratorsData` for the $L$-boson Heisenberg VOA `MultiHeisenbergVOA 𝕜 L κ`. -/
def strongGeneratorsData : StrongGeneratorsData 𝕜 (MultiHeisenbergVOA 𝕜 L κ) (Fin L) where
  space := SuperSpaceData.even vac T T_vac
  pG _ := Parity.even
  gen := aField
  gen_homog _ _ q _ := by cases q <;> simp [SuperSpaceData.even]
  gen_vac_nonneg i _ hn := aMode_vac_nonneg i hn
  gen_T := T_aMode
  gen_local i j := by
    refine ⟨2, fun m n p => ?_⟩
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Parity.koszulSign_even_left, one_smul, pow_zero, pow_one, Nat.choose_zero_right,
      Nat.choose_one_right, Nat.choose_self, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      sub_zero, add_zero, mul_one, aField]
    rw [aMode_comm, aMode_comm, aMode_comm]
    have h1 : m + 2 - 1 + (n + 1) = m + 2 + n := by omega
    have h2 : m + 2 - 2 + (n + 2) = m + 2 + n := by omega
    rw [h1, h2]
    have hpow2 : (-1 : 𝕜) ^ (2 : ℕ) = 1 := by norm_num
    rw [hpow2, one_smul]
    split_ifs with h0
    · rw [smul_smul, ← add_smul, ← add_smul]
      rw [show ((m + 2 : ℤ) : 𝕜) * κ + (-1 * 2) * (((m + 2 - 1 : ℤ) : 𝕜) * κ) +
        ((m + 2 - 2 : ℤ) : 𝕜) * κ = 0 by push_cast; ring, zero_smul]
    · simp
  gen_span := by
    let S := Submodule.span 𝕜 { v : MultiHeisenbergVOA 𝕜 L κ | ∃ (l : List (Fin L × ℤ)),
      (∀ p ∈ l, p.2 < 0) ∧ v = l.foldr (fun im w => (aField im.1).mode im.2 w) vac }
    rw [eq_top_iff]
    suffices h : ∀ q : MvPolynomial (Fin L × ℕ) 𝕜, (⟨q⟩ : MultiHeisenbergVOA 𝕜 L κ) ∈ S from
      fun ⟨q⟩ _ => h q
    intro q
    induction q using MvPolynomial.induction_on with
    | C c =>
      have hC : (⟨MvPolynomial.C c⟩ : MultiHeisenbergVOA 𝕜 L κ) = c • vac := by
        apply MultiHeisenbergVOA.ext; rw [smul_val, vac_val, Algebra.smul_def, mul_one]; rfl
      rw [hC]
      exact S.smul_mem c (Submodule.subset_span ⟨[], (fun _ h => nomatch h), rfl⟩)
    | add f g hf hg => exact S.add_mem hf hg
    | mul_X f ir hf =>
      rcases ir with ⟨i, r⟩
      have hstep : ∀ w ∈ S,
          (⟨MvPolynomial.X (i, r) * w.val⟩ : MultiHeisenbergVOA 𝕜 L κ) ∈ S := by
        intro w hw
        induction hw using Submodule.span_induction with
        | zero =>
          have h0 : (⟨MvPolynomial.X (i, r) * (0 : MultiHeisenbergVOA 𝕜 L κ).val⟩ :
              MultiHeisenbergVOA 𝕜 L κ) = 0 := by apply MultiHeisenbergVOA.ext; simp
          rw [h0]; exact S.zero_mem
        | add a b _ _ ha hb =>
          have hadd : (⟨MvPolynomial.X (i, r) * (a + b).val⟩ : MultiHeisenbergVOA 𝕜 L κ) =
              ⟨MvPolynomial.X (i, r) * a.val⟩ + ⟨MvPolynomial.X (i, r) * b.val⟩ := by
            apply MultiHeisenbergVOA.ext; simp [mul_add]
          rw [hadd]; exact S.add_mem ha hb
        | smul c a _ ha =>
          have hsm : (⟨MvPolynomial.X (i, r) * (c • a).val⟩ : MultiHeisenbergVOA 𝕜 L κ) =
              c • ⟨MvPolynomial.X (i, r) * a.val⟩ := by
            apply MultiHeisenbergVOA.ext; simp
          rw [hsm]; exact S.smul_mem c ha
        | mem a ha =>
          rcases ha with ⟨l, hl, rfl⟩
          refine Submodule.subset_span ⟨(i, -1 - (r : ℤ)) :: l, fun q hq => ?_, ?_⟩
          · rcases List.mem_cons.mp hq with rfl | hq'
            · omega
            · exact hl q hq'
          · apply MultiHeisenbergVOA.ext; simp only [List.foldr_cons, aField, aMode_neg_val]
      rw [mul_comm]
      exact hstep ⟨f⟩ hf

/-- **Multi-Boson Heisenberg Vertex Algebra Instance** on $\mathcal{H}_\kappa^{\otimes L}$. -/
instance instVertexAlgebra : VertexAlgebra 𝕜 (MultiHeisenbergVOA 𝕜 L κ) :=
  (strongGeneratorsData (L := L) (κ := κ)).reconstructEven (fun _ => rfl)

/-- The `i`-th free-boson generating current $J^{[i]} = a^{[i]}_{(-1)} |0⟩ = X_{(i, 0)}$. -/
def J (i : Fin L) : MultiHeisenbergVOA 𝕜 L κ := aMode i (-1) vac

omit [Algebra ℚ 𝕜] in
@[simp] theorem J_val (i : Fin L) : (J (κ := κ) i).val = MvPolynomial.X (i, 0) := by
  change (aMode i (-1 - (0 : ℕ)) vac).val = _
  rw [aMode_neg_val, vac_val, mul_one]

@[simp]
theorem prod_J (i : Fin L) (m : ℤ) (p : MultiHeisenbergVOA 𝕜 L κ) :
    VertexSuperAlgebra.prod (𝕜 := 𝕜) m (J (κ := κ) i) p = aMode i m p :=
  (strongGeneratorsData (L := L) (κ := κ)).reconstruct_prod_gen i m p

@[simp] theorem J_prod_zero (i j : Fin L) :
    VertexSuperAlgebra.prod (𝕜 := 𝕜) 0 (J (κ := κ) i) (J (κ := κ) j) = 0 := by
  rw [prod_J, aMode_zero]; rfl

theorem vac_eq : (VertexSuperAlgebra.vac (𝕜 := 𝕜) (V := MultiHeisenbergVOA 𝕜 L κ)) = vac := rfl

theorem T_eq : (VertexSuperAlgebra.T (𝕜 := 𝕜) (V := MultiHeisenbergVOA 𝕜 L κ)) = T := rfl

@[simp] theorem J_prod_one (i j : Fin L) :
    VertexSuperAlgebra.prod (𝕜 := 𝕜) 1 (J (κ := κ) i) (J (κ := κ) j) =
      (if i = j then κ else 0) • VertexSuperAlgebra.vac (𝕜 := 𝕜) := by
  apply MultiHeisenbergVOA.ext
  rw [prod_J, show (1 : ℤ) = (0 : ℕ) + 1 by omega, aMode_pos_val, J_val, MvPolynomial.pderiv_X,
    Pi.single_apply, smul_val, vac_eq, vac_val]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : (j, (0 : ℕ)) ≠ (i, 0) := fun h => hij (Prod.mk.inj h).1.symm
    simp [hij, hne]

theorem J_prod_ge_two (i j : Fin L) {n : ℤ} (hn : 2 ≤ n) :
    VertexSuperAlgebra.prod (𝕜 := 𝕜) n (J (κ := κ) i) (J (κ := κ) j) = 0 := by
  apply MultiHeisenbergVOA.ext
  rw [prod_J, show n = ((Int.toNat (n - 1) : ℤ) + 1) by omega, aMode_pos_val, J_val,
    MvPolynomial.pderiv_X_of_ne (by
      intro h; have h2 := (Prod.mk.inj h).2; omega), smul_zero, zero_val]

omit [Algebra ℚ 𝕜] in
/-- Iterated translation on `X (i, 0)`: `(T^r (J i)).val = r! • X (i, r)`. -/
theorem iter_T_J_val (i : Fin L) (r : ℕ) :
    (((T (L := L) (κ := κ))^[r]) (J i)).val = (r.factorial : 𝕜) • MvPolynomial.X (i, r) := by
  induction r with
  | zero => simp [J_val]
  | succ r ih =>
    rw [Function.iterate_succ_apply', T_val, ih, map_smul, T_poly_X, smul_smul,
      Nat.factorial_succ, Nat.cast_mul, mul_comm]

/-! ### Commutativity at level zero -/

omit [Algebra ℚ 𝕜] in
/-- At $\kappa = 0$, every non-negative mode $J^{[i]}_{(m)}$ ($m \ge 0$) vanishes identically. -/
theorem aMode_nonneg_of_kappa_zero (i : Fin L) {m : ℤ} (hm : 0 ≤ m)
    (v : MultiHeisenbergVOA 𝕜 L (0 : 𝕜)) :
    aMode (κ := (0 : 𝕜)) i m v = 0 := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  · apply MultiHeisenbergVOA.ext
    have hpos : m = ((Int.toNat (m - 1) : ℤ) + 1) := by omega
    rw [hpos, aMode_pos_val, mul_zero, zero_smul, zero_val]

/-- **Commutative VOA Theorem at $\kappa = 0$**: for all $u, v \in \mathcal{H}_0^{\otimes L}$:
1. $u_{(n)} v = 0$ for all $n \ge 0$,
2. $(u_{(-1)} v).\mathrm{val} = u.\mathrm{val} \cdot v.\mathrm{val}$ (ordinary polynomial multiplication). -/
theorem prod_of_kappa_zero (u : MultiHeisenbergVOA 𝕜 L (0 : 𝕜)) :
    (∀ (n : ℤ), 0 ≤ n → ∀ v : MultiHeisenbergVOA 𝕜 L (0 : 𝕜),
      VertexSuperAlgebra.prod (𝕜 := 𝕜) n u v = 0) ∧
    (∀ v : MultiHeisenbergVOA 𝕜 L (0 : 𝕜),
      (VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1) u v).val = u.val * v.val) := by
  -- Induct on `u.val : MvPolynomial (Fin L × ℕ) 𝕜`.
  rcases u with ⟨p⟩
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hC : (⟨MvPolynomial.C c⟩ : MultiHeisenbergVOA 𝕜 L (0 : 𝕜)) =
        c • VertexSuperAlgebra.vac (𝕜 := 𝕜) := by
      apply MultiHeisenbergVOA.ext
      rw [smul_val, vac_eq, vac_val, Algebra.smul_def, mul_one]; rfl
    rw [hC]
    constructor
    · intro n hn v
      rw [map_smul, LinearMap.smul_apply, VertexSuperAlgebra.vac_prod_ne n v (by omega), smul_zero]
    · intro v
      rw [map_smul, LinearMap.smul_apply, VertexSuperAlgebra.vac_neg_one, smul_val, smul_val,
        vac_eq, vac_val, Algebra.smul_def, Algebra.smul_def, mul_one]
  | add f g hf hg =>
    have hadd : (⟨f + g⟩ : MultiHeisenbergVOA 𝕜 L (0 : 𝕜)) = ⟨f⟩ + ⟨g⟩ := rfl
    rw [hadd]
    constructor
    · intro n hn v
      rw [map_add, LinearMap.add_apply, hf.1 n hn v, hg.1 n hn v, add_zero]
    · intro v
      rw [map_add, LinearMap.add_apply, add_val, hf.2 v, hg.2 v, add_val, add_mul]
  | mul_X f ir hf =>
    rcases ir with ⟨i, r⟩
    -- Write `⟨f * X (i, r)⟩ = (invFact 𝕜 r • T^r (J i))_{(-1)} ⟨f⟩`.
    have hfac : (⟨f * MvPolynomial.X (i, r)⟩ : MultiHeisenbergVOA 𝕜 L (0 : 𝕜)) =
        VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1 - (r : ℤ)) (J i) ⟨f⟩ := by
      apply MultiHeisenbergVOA.ext
      rw [prod_J, aMode_neg_val, mul_comm]
    rw [hfac]
    -- Use Borcherds iterate formula for `(J i _{(-1-r)} ⟨f⟩)_{(n)} v`.
    have hiter : ∀ (n : ℤ) (v : MultiHeisenbergVOA 𝕜 L (0 : 𝕜)),
        VertexSuperAlgebra.prod (𝕜 := 𝕜) n
          (VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1 - (r : ℤ)) (J i) ⟨f⟩) v =
        finiteSum (fun j => ((-1 : 𝕜) ^ j * genChoose ((-1 - (r : ℤ) : ℤ) : 𝕜) j) •
          aMode i (-1 - (r : ℤ) - j) (VertexSuperAlgebra.prod (𝕜 := 𝕜) (n + j) ⟨f⟩ v)) := by
      intro n v
      rw [VertexSuperAlgebra.borcherds_iterate (𝕜 := 𝕜) v (-1 - (r : ℤ)) n
        (VertexAlgebra.proj_even_eq _) (VertexAlgebra.proj_even_eq _)]
      refine finiteSum_congr fun j => ?_
      rw [prod_J, prod_J, aMode_nonneg_of_kappa_zero i (Int.natCast_nonneg j) v,
        map_zero, smul_zero, sub_zero]
    constructor
    · intro n hn v
      rw [hiter n v]
      apply finiteSum_eq_zero; intro j
      rw [hf.1 (n + j) (by omega) v, map_zero, smul_zero]
    · intro v
      rw [hiter (-1) v]
      rw [finiteSum_eq_single 0]
      · simp only [pow_zero, genChoose_zero_right, mul_one, one_smul, Nat.cast_zero, sub_zero,
          add_zero, aMode_neg_val, hf.2 v, prod_J]
        ring
      · intro j hj
        have hpos : (0 : ℤ) ≤ -1 + (j : ℤ) := by omega
        rw [hf.1 (-1 + j) hpos v, map_zero, smul_zero]

/-! ### Conformal weights and the Shapovalov pairing -/

/-- Conformal weight of a monomial `m : (Fin L × ℕ) →₀ ℕ`:
each variable `X (i, r)` has conformal weight `r + 1`. -/
def monoWeight (m : (Fin L × ℕ) →₀ ℕ) : ℕ :=
  m.sum fun p k => k * (p.2 + 1)

theorem monoWeight_zero : monoWeight (L := L) 0 = 0 := by simp [monoWeight]

theorem monoWeight_single (i : Fin L) (r k : ℕ) :
    monoWeight (Finsupp.single (i, r) k) = k * (r + 1) := by
  simp [monoWeight]

theorem monoWeight_add (m₁ m₂ : (Fin L × ℕ) →₀ ℕ) :
    monoWeight (m₁ + m₂) = monoWeight m₁ + monoWeight m₂ := by
  unfold monoWeight
  rw [Finsupp.sum_add_index']
  · intro _; simp
  · intro _ _ _; ring

/-- Monomial Shapovalov norm $\prod_p m_p! \cdot ((p.2 + 1) \kappa)^{m_p}$. -/
def monoNorm (κ : 𝕜) (m : (Fin L × ℕ) →₀ ℕ) : 𝕜 :=
  m.prod fun p k => (k.factorial : 𝕜) * (((p.2 + 1 : ℕ) : 𝕜) * κ) ^ k

omit [Algebra ℚ 𝕜] in
theorem monoNorm_zero (κ : 𝕜) : monoNorm (L := L) κ 0 = 1 := by simp [monoNorm]

/-- **Shapovalov Bilinear Form** on `MultiHeisenbergVOA 𝕜 L κ`:
$$\langle u, v \rangle_\kappa = \sum_{\mathbf{m}} c_{\mathbf{m}}(u) \, c_{\mathbf{m}}(v) \,
  \prod_{i, r} m_{i, r}! \cdot \bigl((r + 1)\kappa\bigr)^{m_{i, r}}.$$ -/
def shapovalov : MultiHeisenbergVOA 𝕜 L κ →ₗ[𝕜] MultiHeisenbergVOA 𝕜 L κ →ₗ[𝕜] 𝕜 :=
  LinearMap.mk₂ 𝕜
    (fun u v => u.val.support.sum fun m =>
      u.val.coeff m * v.val.coeff m * monoNorm κ m)
    (fun u₁ u₂ v => by
      let S := u₁.val.support ∪ u₂.val.support
      have hsub : ∀ w : MvPolynomial (Fin L × ℕ) 𝕜, w.support ⊆ S →
          w.support.sum (fun m => w.coeff m * v.val.coeff m * monoNorm κ m) =
          S.sum (fun m => w.coeff m * v.val.coeff m * monoNorm κ m) := by
        intro w hw
        refine Finset.sum_subset hw fun m _ hm => ?_
        have h0 : w.coeff m = 0 := by
          simpa [MvPolynomial.mem_support_iff] using hm
        rw [h0, zero_mul, zero_mul]
      rw [add_val, hsub (u₁.val + u₂.val) MvPolynomial.support_add,
        hsub u₁.val Finset.subset_union_left, hsub u₂.val Finset.subset_union_right,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; ring)
    (fun c u v => by
      rw [smul_val, Finset.smul_sum]
      have hsub : (c • u.val).support ⊆ u.val.support := MvPolynomial.support_smul
      rw [Finset.sum_subset hsub (fun m _ hm => by
        have h0 : (c • u.val).coeff m = 0 := by
          simpa [MvPolynomial.mem_support_iff] using hm
        rw [h0, zero_mul, zero_mul])]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [MvPolynomial.coeff_smul, smul_eq_mul, smul_eq_mul]; ring)
    (fun u v₁ v₂ => by
      rw [add_val, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; ring)
    (fun c u v => by
      rw [smul_val, Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [MvPolynomial.coeff_smul, smul_eq_mul, smul_eq_mul]; ring)

omit [Algebra ℚ 𝕜] in
theorem shapovalov_symm (u v : MultiHeisenbergVOA 𝕜 L κ) :
    shapovalov u v = shapovalov v u := by
  let S := u.val.support ∪ v.val.support
  have h1 : shapovalov u v =
      S.sum fun m => u.val.coeff m * v.val.coeff m * monoNorm κ m := by
    change u.val.support.sum _ = _
    refine Finset.sum_subset Finset.subset_union_left fun m _ hm => ?_
    have h0 : u.val.coeff m = 0 := by simpa [MvPolynomial.mem_support_iff] using hm
    rw [h0, zero_mul, zero_mul]
  have h2 : shapovalov v u =
      S.sum fun m => v.val.coeff m * u.val.coeff m * monoNorm κ m := by
    change v.val.support.sum _ = _
    refine Finset.sum_subset Finset.subset_union_right fun m _ hm => ?_
    have h0 : v.val.coeff m = 0 := by simpa [MvPolynomial.mem_support_iff] using hm
    rw [h0, zero_mul, zero_mul]
  rw [h1, h2]
  refine Finset.sum_congr rfl fun m _ => by ring

/-- **Strict Positive Definiteness of `shapovalov` over `ℚ` at $\kappa = 1$**:
every nonzero $v \in \mathcal{H}_1^{\otimes L}$ over `ℚ` satisfies $0 < \langle v, v \rangle_1$. -/
theorem shapovalov_self_pos_of_ne_zero {v : MultiHeisenbergVOA ℚ L 1} (hv : v ≠ 0) :
    0 < shapovalov v v := by
  have hne : v.val.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    apply hv
    apply MultiHeisenbergVOA.ext
    exact MvPolynomial.support_eq_empty.mp hemp
  change 0 < v.val.support.sum fun m =>
    v.val.coeff m * v.val.coeff m * monoNorm (1 : ℚ) m
  refine Finset.sum_pos (fun m hm => ?_) hne
  have hc : v.val.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have hsq : 0 < v.val.coeff m * v.val.coeff m :=
    mul_self_pos.mpr hc
  have hnorm : 0 < monoNorm (1 : ℚ) m := by
    unfold monoNorm
    rw [Finsupp.prod]
    refine Finset.prod_pos fun p _ => ?_
    have hf : (0 : ℚ) < ((m p).factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hp : (0 : ℚ) < (((p.2 + 1 : ℕ) : ℚ) * 1) ^ (m p) := by positivity
    exact mul_pos hf hp
  exact mul_pos hsq hnorm

/-! ### Embedding and joining families of currents -/

/-- Push a polynomial along a map `f : Fin L₁ → Fin L₂` on boson indices. -/
def renameBosons {L₁ L₂ : ℕ} (f : Fin L₁ → Fin L₂) :
    MultiHeisenbergVOA 𝕜 L₁ κ →ₗ[𝕜] MultiHeisenbergVOA 𝕜 L₂ κ :=
  toPolyEquiv.symm.toLinearMap.comp
    ((MvPolynomial.rename (fun p : Fin L₁ × ℕ => (f p.1, p.2))).toLinearMap.comp
      toPolyEquiv.toLinearMap)

omit [Algebra ℚ 𝕜] in
@[simp] theorem renameBosons_val {L₁ L₂ : ℕ} (f : Fin L₁ → Fin L₂) (v : MultiHeisenbergVOA 𝕜 L₁ κ) :
    (renameBosons (κ := κ) f v).val =
      MvPolynomial.rename (fun p : Fin L₁ × ℕ => (f p.1, p.2)) v.val := rfl

omit [Algebra ℚ 𝕜] in
theorem renameBosons_vac {L₁ L₂ : ℕ} (f : Fin L₁ → Fin L₂) :
    renameBosons (κ := κ) f vac = vac := by
  apply MultiHeisenbergVOA.ext; simp [renameBosons_val, vac_val]

omit [Algebra ℚ 𝕜] in
theorem renameBosons_J {L₁ L₂ : ℕ} (f : Fin L₁ → Fin L₂) (i : Fin L₁) :
    renameBosons (κ := κ) f (J i) = J (f i) := by
  apply MultiHeisenbergVOA.ext; simp [renameBosons_val, J_val]

omit [Algebra ℚ 𝕜] in
theorem renameBosons_T {L₁ L₂ : ℕ} (f : Fin L₁ → Fin L₂) (v : MultiHeisenbergVOA 𝕜 L₁ κ) :
    renameBosons (κ := κ) f (T v) = T (renameBosons (κ := κ) f v) := by
  apply MultiHeisenbergVOA.ext
  rw [renameBosons_val, T_val, T_val, renameBosons_val]
  -- Both sides are `T_poly` composed with `MvPolynomial.rename`; prove on polynomials by induction.
  rcases v with ⟨p⟩
  induction p using MvPolynomial.induction_on with
  | C c => simp [T_poly_C]
  | add g h hg hh => simp [map_add, hg, hh]
  | mul_X g ir hg =>
    rcases ir with ⟨i, r⟩
    simp only [map_mul, T_poly_mul, map_add, MvPolynomial.rename_X, T_poly_X, map_smul, hg]

omit [Algebra ℚ 𝕜] in
theorem renameBosons_aMode_of_inj {L₁ L₂ : ℕ} {f : Fin L₁ → Fin L₂} (hf : Function.Injective f)
    (i : Fin L₁) (m : ℤ) (v : MultiHeisenbergVOA 𝕜 L₁ κ) :
    renameBosons (κ := κ) f (aMode i m v) = aMode (f i) m (renameBosons (κ := κ) f v) := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  apply MultiHeisenbergVOA.ext
  by_cases hmn : m < 0
  · let r := Int.toNat (-1 - m)
    have hmr : m = -1 - (r : ℤ) := by omega
    rw [hmr, renameBosons_val, aMode_neg_val, aMode_neg_val, renameBosons_val, map_mul,
      MvPolynomial.rename_X]
  · let r := Int.toNat (m - 1)
    have hmr : m = (r : ℤ) + 1 := by omega
    rw [hmr, renameBosons_val, aMode_pos_val, aMode_pos_val, renameBosons_val, map_smul]
    congr 1
    rcases v with ⟨p⟩
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add g h hg hh => simp [map_add, hg, hh]
    | mul_X g js hg =>
      rcases js with ⟨j, s⟩
      simp only [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply,
        map_add, MvPolynomial.rename_X, hg]
      congr 1
      have hiff : (j, s) = (i, r) ↔ (f j, s) = (f i, r) := by
        simp [Prod.mk.injEq, hf.eq_iff]
      by_cases hij : (j, s) = (i, r)
      · rw [ite_eq_left hij, ite_eq_left (hiff.mp hij), map_one]
      · rw [ite_eq_right hij, ite_eq_right (fun h => hij (hiff.mpr h)), map_zero]

/-- **Injective boson renaming induces a `VertexAlgHom`**:
for any injection `f : Fin L₁ → Fin L₂`, `renameBosons f` is a vertex algebra homomorphism. -/
def renameBosonsHom {L₁ L₂ : ℕ} (f : Fin L₁ → Fin L₂) (hf : Function.Injective f) :
    VertexAlgHom 𝕜 (MultiHeisenbergVOA 𝕜 L₁ κ) (MultiHeisenbergVOA 𝕜 L₂ κ) :=
  vertexAlgHom_of_generators
    (renameBosons (κ := κ) f)
    (J (L := L₁) (κ := κ))
    (fun _ => Parity.even)
    (fun _ => VertexAlgebra.proj_even_eq _)
    (fun p v => by cases p <;> simp [VertexAlgebra.odd_eq_zero, VertexAlgebra.proj_even_eq])
    (renameBosons_vac f)
    (renameBosons_T f)
    (fun i m v => by
      rw [prod_J, renameBosons_J, prod_J]
      exact renameBosons_aMode_of_inj hf i m v)
    (by
      rw [eq_top_iff]
      intro v _
      have hsp := (strongGeneratorsData (𝕜 := 𝕜) (L := L₁) (κ := κ)).gen_span
      have hv : v ∈ Submodule.span 𝕜 { w : MultiHeisenbergVOA 𝕜 L₁ κ | ∃ (l : List (Fin L₁ × ℤ)),
          (∀ p ∈ l, p.2 < 0) ∧ w = l.foldr (fun im u => (aField im.1).mode im.2 u) vac } :=
        hsp.symm ▸ trivial
      refine Submodule.span_mono ?_ hv
      rintro w ⟨l, hl, rfl⟩
      refine ⟨l, ?_⟩
      clear hl
      induction l with
      | nil => rfl
      | cons hd tl ih =>
        simp only [List.foldr_cons]
        rw [ih, prod_J]
        rfl)

@[simp] theorem renameBosonsHom_apply {L₁ L₂ : ℕ} (f : Fin L₁ → Fin L₂)
    (hf : Function.Injective f) (v : MultiHeisenbergVOA 𝕜 L₁ κ) :
    renameBosonsHom (κ := κ) f hf v = renameBosons f v := rfl

/-- The linear map `MultiHeisenbergVOA 𝕜 L₁ κ ⊗ MultiHeisenbergVOA 𝕜 L₂ κ → MultiHeisenbergVOA 𝕜 (L₁ + L₂) κ` that
joins two families of bosons by multiplying the polynomials. The bosons of the first factor become the first `L₁` ones
(`Fin.castAdd L₂`), those of the second factor the last `L₂` ones (`Fin.natAdd L₁`). -/
def joinLinear (L₁ L₂ : ℕ) :
    (MultiHeisenbergVOA 𝕜 L₁ κ ⊗[𝕜] MultiHeisenbergVOA 𝕜 L₂ κ) →ₗ[𝕜]
      MultiHeisenbergVOA 𝕜 (L₁ + L₂) κ :=
  TensorProduct.lift
    { toFun := fun u =>
        { toFun := fun v =>
            ⟨(renameBosons (κ := κ) (Fin.castAdd L₂) u).val *
              (renameBosons (κ := κ) (Fin.natAdd L₁) v).val⟩
          map_add' := fun v₁ v₂ => by
            apply MultiHeisenbergVOA.ext; simp [map_add, mul_add]
          map_smul' := fun c v => by
            apply MultiHeisenbergVOA.ext; simp [map_smul] }
      map_add' := fun u₁ u₂ => by
        refine LinearMap.ext fun v => MultiHeisenbergVOA.ext ?_
        simp [map_add, add_mul]
      map_smul' := fun c u => by
        refine LinearMap.ext fun v => MultiHeisenbergVOA.ext ?_
        simp [map_smul] }

omit [Algebra ℚ 𝕜] in
@[simp] theorem joinLinear_tmul (L₁ L₂ : ℕ) (u : MultiHeisenbergVOA 𝕜 L₁ κ)
    (v : MultiHeisenbergVOA 𝕜 L₂ κ) :
    (joinLinear (κ := κ) L₁ L₂ (u ⊗ₜ[𝕜] v)).val =
      (renameBosons (κ := κ) (Fin.castAdd L₂) u).val *
        (renameBosons (κ := κ) (Fin.natAdd L₁) v).val := rfl

/-- Embedding of `MultiHeisenbergVOA 𝕜 L κ` into the last `L` bosons of `MultiHeisenbergVOA 𝕜 (L + 1) κ`
via `Fin.succ : Fin L → Fin (L + 1)`. -/
def embedSucc : VertexAlgHom 𝕜 (MultiHeisenbergVOA 𝕜 L κ) (MultiHeisenbergVOA 𝕜 (L + 1) κ) :=
  renameBosonsHom Fin.succ (Fin.succ_injective L)

@[simp] theorem embedSucc_apply (v : MultiHeisenbergVOA 𝕜 L κ) :
    embedSucc (κ := κ) v = renameBosons Fin.succ v := rfl

end MultiHeisenbergVOA

end MultiBosonVOA

end W1Infinity.Fock
