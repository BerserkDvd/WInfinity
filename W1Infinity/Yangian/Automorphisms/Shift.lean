module

public import W1Infinity.Yangian.Relations
public import VertexAlgebraTools.Algebra.RationalScalars

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# The affine Yangian of `gl₁`: relations for all indices from the relations of lowest degree

Let `t`, `e₀`, `f₀` be elements of an associative algebra with `Seed σ₂ σ₃ p t e₀ f₀`, and let `e_j = ad(t)ʲ e₀`,
`f_j = (-ad(t))ʲ f₀`, `ψ_n = [e_n, f₀]`. This file proves the relations of `Relations σ₂ σ₃` between two generators,
except `[ψ_i, ψ_j] = 0`. For the quadratic relations and for `[ψ₄, e_j]` the base ring is a `ℚ`-algebra.

* `Seed.ef_all`: `[e_i, f_j] = ψ_{i+j}`;
* `Seed.psi0_e_all`, `Seed.psi0_f_all`, …, `Seed.psi2_f_all`: the brackets of `ψ₀`, `ψ₁`, `ψ₂` with `e_j` and `f_j`;
* `Seed.ee_all`, `Seed.ff_all`: the quadratic relations between the `e_j`, and between the `f_j`;
* `Seed.psie_all`, `Seed.psif_all`: the quadratic relations between the `ψ_i` and the `e_j`, `f_j`.

The brackets of `ψ₃` and `ψ₄` with `e_j` are written out as well (`Seed.psi3_e_all`, `Seed.psi4_e_all`).

The derivation `[t, ·]` shifts the index of `e_j` by one and annihilates the `ψ_n`. The derivation `[ψ₄, ·]` shifts the
index of `e_j` by two, up to terms with a smaller shift. Together with the symmetry in `(i, j)` this gives the relations
`ee` by induction on `i + j` (`Shift.eq_zero_of_shifts`). Their brackets with the `f_k` give the relations `psie`. The
relations of the `f_j` follow by the symmetry `Seed.symm`, which sends `(t, e₀, f₀)` to `(-t, f₀, e₀)`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian

open VertexAlgebraTools

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Shift

/-! ### The quadratic relations of two sequences -/

section Quadratic

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The left side `cubic σ₂ X Y i j - σ₃ (x_i y_j + y_j x_i)` of the quadratic relations between two sequences. -/
def quadRel (σ₂ σ₃ : R) (X Y : ℕ → A) (i j : ℕ) : A := cubic σ₂ X Y i j - σ₃ • anti (X i) (Y j)

variable (σ₂ σ₃ : R)

/-- The quadratic relations of a sequence with itself are symmetric in the two indices. -/
theorem quadRel_symm (X : ℕ → A) (i j : ℕ) : quadRel σ₂ σ₃ X X i j = quadRel σ₂ σ₃ X X j i := by
  simp only [quadRel, cubic, anti]
  rw [← lie_skew (X (i + 3)) (X j), ← lie_skew (X (i + 2)) (X (j + 1)), ← lie_skew (X (i + 1)) (X (j + 2)),
    ← lie_skew (X i) (X (j + 3)), ← lie_skew (X (i + 1)) (X j), ← lie_skew (X i) (X (j + 1))]
  module

/-- If the bracket with `d` shifts the index of both sequences by one, it shifts the quadratic relations. -/
theorem lie_quadRel_of_shift {d : A} {X Y : ℕ → A} (hX : ∀ i, ⁅d, X i⁆ = X (i + 1)) (hY : ∀ j, ⁅d, Y j⁆ = Y (j + 1))
    (i j : ℕ) : ⁅d, quadRel σ₂ σ₃ X Y i j⁆ = quadRel σ₂ σ₃ X Y (i + 1) j + quadRel σ₂ σ₃ X Y i (j + 1) := by
  simp only [quadRel, cubic, anti, lie_add, lie_sub, lie_smul, leibniz_lie, lie_mul_eq, hX, hY, Nat.add_assoc,
    Nat.reduceAdd]
  module

/-- The same for an element whose bracket shifts the index by two, up to a shift by one and the multiplication by an
element `z` that commutes with the sequence. -/
theorem lie_quadRel_of_shift_two {q z : A} {α β : R} {X : ℕ → A} (hz : ∀ i, z * X i = X i * z)
    (hX : ∀ i, ⁅q, X i⁆ = β • X (i + 2) + α • X (i + 1) + z * X i) (i j : ℕ) :
    ⁅q, quadRel σ₂ σ₃ X X i j⁆ = β • (quadRel σ₂ σ₃ X X (i + 2) j + quadRel σ₂ σ₃ X X i (j + 2)) +
      α • (quadRel σ₂ σ₃ X X (i + 1) j + quadRel σ₂ σ₃ X X i (j + 1)) + (2 : R) • (z * quadRel σ₂ σ₃ X X i j) := by
  have hM : ∀ i j, ⁅q, X i * X j⁆ = β • (X (i + 2) * X j + X i * X (j + 2)) +
      α • (X (i + 1) * X j + X i * X (j + 1)) + (2 : R) • (z * (X i * X j)) := fun i j => by
    have h1 : X i * (z * X j) = z * (X i * X j) := by rw [← mul_assoc, ← hz, mul_assoc]
    rw [lie_mul_eq, hX, hX]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h1, mul_assoc]
    module
  have hB : ∀ i j, ⁅q, ⁅X i, X j⁆⁆ = β • (⁅X (i + 2), X j⁆ + ⁅X i, X (j + 2)⁆) +
      α • (⁅X (i + 1), X j⁆ + ⁅X i, X (j + 1)⁆) + (2 : R) • (z * ⁅X i, X j⁆) := fun i j => by
    rw [Ring.lie_def (X i) (X j), lie_sub, hM, hM]
    simp only [Ring.lie_def, mul_sub]
    module
  simp only [quadRel, cubic, anti, lie_add, lie_sub, lie_smul, hM, hB, mul_add, mul_sub, mul_smul_comm, Nat.add_assoc,
    Nat.reduceAdd]
  module

/-- If `[x_i, y_k] = z_{i+k}`, the bracket of a quadratic relation between the `x_i` with `y_k` is a sum of two
quadratic relations between the `z_i` and the `x_j`. -/
theorem quadRel_lie {X Y Z : ℕ → A} (h : ∀ i k, ⁅X i, Y k⁆ = Z (i + k)) (i j k : ℕ) :
    ⁅quadRel σ₂ σ₃ X X i j, Y k⁆ = quadRel σ₂ σ₃ Z X (i + k) j + quadRel σ₂ σ₃ Z X (j + k) i := by
  have hB : ∀ i j, ⁅⁅X i, X j⁆, Y k⁆ = ⁅Z (i + k), X j⁆ - ⁅Z (j + k), X i⁆ := fun i j => by
    rw [lie_lie, h, h, ← lie_skew (X i), ← lie_skew (X j)]
    abel
  have hM : ∀ i j, ⁅X i * X j, Y k⁆ = X i * Z (j + k) + Z (i + k) * X j := fun i j => by
    rw [mul_lie_eq, h, h]
  simp only [quadRel, cubic, anti, add_lie, sub_lie, smul_lie, hM, hB, Nat.add_right_comm _ k _]
  module

end Quadratic

/-! ### The induction -/

/-- Let `r` be a symmetric array with `r(0,0) = 0` in a group without elements of order two. Suppose that
`r(i+1,j) + r(i,j+1) = 0` if `r(i,j) = 0`, and that `r(i+2,j) + r(i,j+2) = 0` if `r(i,j)`, `r(i+1,j)` and `r(i,j+1)`
vanish. Then `r = 0`. -/
theorem eq_zero_of_shifts {M : Type*} [AddCommGroup M] (htwo : ∀ x : M, x = -x → x = 0) {r : ℕ → ℕ → M}
    (hsymm : ∀ i j, r i j = r j i) (h0 : r 0 0 = 0) (h1 : ∀ i j, r i j = 0 → r (i + 1) j + r i (j + 1) = 0)
    (h2 : ∀ i j, r i j = 0 → r (i + 1) j = 0 → r i (j + 1) = 0 → r (i + 2) j + r i (j + 2) = 0) :
    ∀ i j, r i j = 0 := by
  have key : ∀ d, (∀ i j, i + j = d → r i j = 0) ∧ ∀ i j, i + j = d + 1 → r i j = 0 := by
    intro d
    induction d with
    | zero =>
      have h10 : r 1 0 = 0 := htwo _ (by simpa only [hsymm 0 1] using eq_neg_of_add_eq_zero_left (h1 0 0 h0))
      refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
      · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
        exact h0
      · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) := by omega
        · exact h10
        · rw [hsymm, h10]
    | succ d ih =>
      obtain ⟨ih0, ih1⟩ := ih
      have hs : ∀ i j, i + j = d + 1 → r (i + 1) j = -r i (j + 1) := fun i j hij =>
        eq_neg_of_add_eq_zero_left (h1 i j (ih1 i j hij))
      have hd : ∀ i j, i + j = d → r (i + 2) j = 0 := fun i j hij => by
        have h3 := h2 i j (ih0 i j hij) (ih1 _ _ (by omega)) (ih1 _ _ (by omega))
        have h4 : r i (j + 2) = r (i + 2) j := by rw [hs (i + 1) j (by omega), hs i (j + 1) (by omega), neg_neg]
        exact htwo _ (eq_neg_of_add_eq_zero_left (by rwa [h4] at h3))
      refine ⟨ih1, fun i j hij => ?_⟩
      match i, j, hij with
      | i + 2, j, hij => exact hd i j (by omega)
      | 1, j + 1, hij => exact neg_eq_zero.mp ((hs 1 j (by omega)).symm.trans (hd 0 j (by omega)))
      | 0, j + 2, hij => rw [hsymm, hd j 0 (by omega)]
      | 1, 0, hij => omega
      | 0, 0, hij => omega
      | 0, 1, hij => omega
  exact fun i j => (key (i + j)).1 i j rfl

/-- The bracket with an element that commutes with `t` commutes with the shift of the index. -/
theorem lie_eMode_succ {A : Type*} [Ring A] {t : A} (e₀ : A) {y : A} (hy : ⁅t, y⁆ = 0) (j : ℕ) :
    ⁅y, eMode t e₀ (j + 1)⁆ = ⁅t, ⁅y, eMode t e₀ j⁆⁆ := by
  rw [leibniz_lie, hy, zero_lie, zero_add, lie_eMode]

end Shift

open Shift

/-! ### Relations of low degree and the symmetry -/

section Low

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {σ₂ σ₃ p : R} {t e₀ f₀ : A}

/-- **`[e_i, f_j] = ψ_{i+j}`.** -/
theorem Seed.ef_all (h : Seed σ₂ σ₃ p t e₀ f₀) (i j : ℕ) :
    ⁅eMode t e₀ i, fMode t f₀ j⁆ = psiMode t e₀ f₀ (i + j) := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    have h1 : ⁅t, ⁅eMode t e₀ i, fMode t f₀ j⁆⁆ = 0 := by rw [ih, h.conserved]
    rw [leibniz_lie, lie_eMode, lie_fMode, lie_neg, ih, ← sub_eq_add_neg, sub_eq_zero] at h1
    rw [← h1, Nat.add_right_comm, Nat.add_assoc]

/-- The exchange of `e₀` and `f₀` together with `t ↦ -t` changes the sign of every `ψ_n`. -/
theorem Seed.psiMode_symm (h : Seed σ₂ σ₃ p t e₀ f₀) (n : ℕ) :
    psiMode (-t) f₀ e₀ n = -psiMode t e₀ f₀ n := by
  have h1 := h.ef_all 0 n
  rw [Nat.zero_add] at h1
  rw [psiMode, eMode_neg, ← h1, eMode, lie_skew]

/-- **Symmetry.** The relations are preserved by `t ↦ -t`, `e₀ ↔ f₀`, `σ₃ ↦ -σ₃`, `ψ₀ ↦ -ψ₀`. -/
theorem Seed.symm (h : Seed σ₂ σ₃ p t e₀ f₀) : Seed σ₂ (-σ₃) (-p) (-t) f₀ e₀ where
  psi_zero := by rw [h.psiMode_symm, h.psi_zero, map_neg]
  psi_one_e := by rw [h.psiMode_symm, neg_lie, h.psi_one_f, neg_zero]
  psi_one_f := by rw [h.psiMode_symm, neg_lie, h.psi_one_e, neg_zero]
  psi_two_e := by rw [h.psiMode_symm, neg_lie, h.psi_two_f, neg_neg]
  psi_two_f := by rw [h.psiMode_symm, neg_lie, h.psi_two_e]
  psi_three := by rw [h.psiMode_symm, h.psiMode_symm, h.psi_three]; module
  ee := by simp only [eMode_neg, neg_smul, sub_neg_eq_add]; exact h.ff
  ff := by simp only [fMode_neg, neg_smul, ← sub_eq_add_neg]; exact h.ee
  serre_e := by rw [eMode_neg]; exact h.serre_f
  serre_f := by rw [fMode_neg]; exact h.serre_e
  conserved n := by rw [h.psiMode_symm, neg_lie, lie_neg, h.conserved, neg_zero, neg_zero]

/-- `ψ₀` commutes with the `e_j`. -/
theorem Seed.psi0_e_all (h : Seed σ₂ σ₃ p t e₀ f₀) (i : ℕ) : ⁅psiMode t e₀ f₀ 0, eMode t e₀ i⁆ = 0 := by
  rw [h.psi_zero, Ring.lie_def, Algebra.commutes, sub_self]

/-- `ψ₁` commutes with the `e_j`. -/
theorem Seed.psi1_e_all (h : Seed σ₂ σ₃ p t e₀ f₀) (i : ℕ) : ⁅psiMode t e₀ f₀ 1, eMode t e₀ i⁆ = 0 := by
  induction i with
  | zero => exact h.psi_one_e
  | succ i ih => rw [lie_eMode_succ e₀ (h.conserved 1), ih, lie_zero]

/-- `[ψ₂, e_j] = 2 e_j`. -/
theorem Seed.psi2_e_all (h : Seed σ₂ σ₃ p t e₀ f₀) (i : ℕ) :
    ⁅psiMode t e₀ f₀ 2, eMode t e₀ i⁆ = (2 : R) • eMode t e₀ i := by
  induction i with
  | zero => exact h.psi_two_e
  | succ i ih => rw [lie_eMode_succ e₀ (h.conserved 2), ih, lie_smul, lie_eMode]

/-- `[ψ₃, e_j] = 6 e_{j+1} + 2σ₃ψ₀ e_j`. -/
theorem Seed.psi3_e_all (h : Seed σ₂ σ₃ p t e₀ f₀) (i : ℕ) :
    ⁅psiMode t e₀ f₀ 3, eMode t e₀ i⁆ = (6 : R) • eMode t e₀ (i + 1) + (2 * (σ₃ * p)) • eMode t e₀ i := by
  rw [h.psi_three, add_lie, smul_lie, smul_lie, lie_eMode, h.psi2_e_all]
  module

/-- `ψ₀` commutes with the `f_j`. -/
theorem Seed.psi0_f_all (h : Seed σ₂ σ₃ p t e₀ f₀) (i : ℕ) : ⁅psiMode t e₀ f₀ 0, fMode t f₀ i⁆ = 0 := by
  rw [h.psi_zero, Ring.lie_def, Algebra.commutes, sub_self]

/-- `ψ₁` commutes with the `f_j`. -/
theorem Seed.psi1_f_all (h : Seed σ₂ σ₃ p t e₀ f₀) (i : ℕ) : ⁅psiMode t e₀ f₀ 1, fMode t f₀ i⁆ = 0 := by
  have h1 := h.symm.psi1_e_all i
  rwa [h.psiMode_symm, eMode_neg, neg_lie, neg_eq_zero] at h1

/-- `[ψ₂, f_j] = -2 f_j`. -/
theorem Seed.psi2_f_all (h : Seed σ₂ σ₃ p t e₀ f₀) (i : ℕ) :
    ⁅psiMode t e₀ f₀ 2, fMode t f₀ i⁆ = -((2 : R) • fMode t f₀ i) := by
  have h1 := h.symm.psi2_e_all i
  rwa [h.psiMode_symm, eMode_neg, neg_lie, neg_eq_iff_eq_neg] at h1

/-- The relation `ee` at `(0, 0)`. Its left side is twice the left side of the relation in `Seed`. -/
theorem Seed.quadRel_ee_zero (h : Seed σ₂ σ₃ p t e₀ f₀) : quadRel σ₂ σ₃ (eMode t e₀) (eMode t e₀) 0 0 = 0 := by
  have h1 : quadRel σ₂ σ₃ (eMode t e₀) (eMode t e₀) 0 0 = (2 : R) • (⁅eMode t e₀ 3, eMode t e₀ 0⁆ -
      (3 : R) • ⁅eMode t e₀ 2, eMode t e₀ 1⁆ + σ₂ • ⁅eMode t e₀ 1, eMode t e₀ 0⁆ - σ₃ • (e₀ * e₀)) := by
    simp only [quadRel, cubic, anti, Nat.zero_add]
    rw [← lie_skew (eMode t e₀ 0) (eMode t e₀ 3), ← lie_skew (eMode t e₀ 1) (eMode t e₀ 2),
      ← lie_skew (eMode t e₀ 0) (eMode t e₀ 1), show eMode t e₀ 0 = e₀ from rfl]
    module
  rw [h1, h.ee, smul_zero]

/-- The relation `psie` at `(1, j)` is a formula for `[ψ₄, e_j]`. -/
theorem Seed.quadRel_psie_one (h : Seed σ₂ σ₃ p t e₀ f₀) (j : ℕ) :
    quadRel σ₂ σ₃ (psiMode t e₀ f₀) (eMode t e₀) 1 j = ⁅psiMode t e₀ f₀ 4, eMode t e₀ j⁆ -
      ((12 : R) • eMode t e₀ (j + 2) + (6 * (σ₃ * p)) • eMode t e₀ (j + 1) +
        ((2 * σ₃) • (psiMode t e₀ f₀ 1 * eMode t e₀ j) - (2 * σ₂) • eMode t e₀ j)) := by
  have h1 : eMode t e₀ j * psiMode t e₀ f₀ 1 = psiMode t e₀ f₀ 1 * eMode t e₀ j :=
    (sub_eq_zero.mp (h.psi1_e_all j)).symm
  simp only [quadRel, cubic, anti, Nat.reduceAdd, h.psi1_e_all, h.psi2_e_all, h.psi3_e_all, h1, Nat.add_assoc]
  module

end Low

/-! ### All quadratic relations -/

section All

variable {R A : Type*} [CommRing R] [Algebra ℚ R] [Ring A] [Algebra R A] {σ₂ σ₃ p : R} {t e₀ f₀ : A}

/-- `[ψ₄, e_j] = 12 e_{j+2} + 6σ₃ψ₀ e_{j+1} + 2σ₃ψ₁e_j - 2σ₂e_j`. -/
theorem Seed.psi4_e_all (h : Seed σ₂ σ₃ p t e₀ f₀) (i : ℕ) :
    ⁅psiMode t e₀ f₀ 4, eMode t e₀ i⁆ = (12 : R) • eMode t e₀ (i + 2) + (6 * (σ₃ * p)) • eMode t e₀ (i + 1) +
      ((2 * σ₃) • (psiMode t e₀ f₀ 1 * eMode t e₀ i) - (2 * σ₂) • eMode t e₀ i) := by
  induction i with
  | zero =>
    have h1 := quadRel_lie σ₂ σ₃ h.ef_all 0 0 1
    rw [h.quadRel_ee_zero, zero_lie] at h1
    have h2 := eq_zero_of_eq_neg (R := R) (eq_neg_of_add_eq_zero_left h1.symm)
    rwa [Nat.zero_add, h.quadRel_psie_one, sub_eq_zero] at h2
  | succ i ih =>
    rw [lie_eMode_succ e₀ (h.conserved 4), ih]
    simp only [lie_add, lie_sub, lie_smul, lie_mul_eq, h.conserved, zero_mul, zero_add, lie_eMode,
      Nat.add_right_comm i 1 _]

/-- **The quadratic relations between the `e_j`.** -/
theorem Seed.ee_all (h : Seed σ₂ σ₃ p t e₀ f₀) (i j : ℕ) :
    cubic σ₂ (eMode t e₀) (eMode t e₀) i j - σ₃ • anti (eMode t e₀ i) (eMode t e₀ j) = 0 := by
  refine eq_zero_of_shifts (r := quadRel σ₂ σ₃ (eMode t e₀) (eMode t e₀)) (fun _ => eq_zero_of_eq_neg (R := R))
    (quadRel_symm σ₂ σ₃ _) h.quadRel_ee_zero (fun i j h0 => ?_) (fun i j h0 h1 h2 => ?_) i j
  · rw [← lie_quadRel_of_shift σ₂ σ₃ (lie_eMode t e₀) (lie_eMode t e₀), h0, lie_zero]
  · have hz : ∀ i, ((2 * σ₃) • psiMode t e₀ f₀ 1 - algebraMap R A (2 * σ₂)) * eMode t e₀ i =
        eMode t e₀ i * ((2 * σ₃) • psiMode t e₀ f₀ 1 - algebraMap R A (2 * σ₂)) := fun i => by
      rw [sub_mul, mul_sub, Algebra.commutes, smul_mul_assoc, mul_smul_comm, sub_eq_zero.mp (h.psi1_e_all i)]
    have h3 := lie_quadRel_of_shift_two σ₂ σ₃ hz (β := 12) (α := 6 * (σ₃ * p)) (fun i => by
      rw [h.psi4_e_all, sub_mul, smul_mul_assoc, ← Algebra.smul_def]) i j
    rw [h0, h1, h2, lie_zero, add_zero, mul_zero, smul_zero, smul_zero, add_zero, add_zero] at h3
    exact eq_zero_of_natCast_smul (R := R) (n := 12) (by omega) (by rw [Nat.cast_ofNat, h3])

/-- **The quadratic relations between the `ψ_i` and the `e_j`.** -/
theorem Seed.psie_all (h : Seed σ₂ σ₃ p t e₀ f₀) (i j : ℕ) :
    cubic σ₂ (psiMode t e₀ f₀) (eMode t e₀) i j - σ₃ • anti (psiMode t e₀ f₀ i) (eMode t e₀ j) = 0 := by
  have h1 : ∀ i j k, quadRel σ₂ σ₃ (psiMode t e₀ f₀) (eMode t e₀) (i + k) j +
      quadRel σ₂ σ₃ (psiMode t e₀ f₀) (eMode t e₀) (j + k) i = 0 := fun i j k => by
    rw [← quadRel_lie σ₂ σ₃ h.ef_all, show quadRel σ₂ σ₃ (eMode t e₀) (eMode t e₀) i j = 0 from h.ee_all i j,
      zero_lie]
  have h2 : ∀ j k, quadRel σ₂ σ₃ (psiMode t e₀ f₀) (eMode t e₀) (j + k) j = 0 := fun j k =>
    eq_zero_of_eq_neg (R := R) (eq_neg_of_add_eq_zero_left (h1 j j k))
  change quadRel σ₂ σ₃ (psiMode t e₀ f₀) (eMode t e₀) i j = 0
  obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := (Nat.le_total j i).imp Nat.exists_eq_add_of_le Nat.exists_eq_add_of_le
  · exact h2 j k
  · have h3 := h1 i (i + k) 0
    rwa [Nat.add_zero, Nat.add_zero, h2, add_zero] at h3

/-- **The quadratic relations between the `f_j`.** -/
theorem Seed.ff_all (h : Seed σ₂ σ₃ p t e₀ f₀) (i j : ℕ) :
    cubic σ₂ (fMode t f₀) (fMode t f₀) i j + σ₃ • anti (fMode t f₀ i) (fMode t f₀ j) = 0 := by
  have h1 := h.symm.ee_all i j
  rwa [show eMode (-t) f₀ = fMode t f₀ from funext (eMode_neg t f₀), neg_smul, sub_neg_eq_add] at h1

/-- **The quadratic relations between the `ψ_i` and the `f_j`.** -/
theorem Seed.psif_all (h : Seed σ₂ σ₃ p t e₀ f₀) (i j : ℕ) :
    cubic σ₂ (psiMode t e₀ f₀) (fMode t f₀) i j + σ₃ • anti (psiMode t e₀ f₀ i) (fMode t f₀ j) = 0 := by
  have h1 := h.symm.psie_all i j
  simp only [cubic, anti, eMode_neg, h.psiMode_symm, neg_lie, neg_mul, mul_neg] at h1
  rw [← neg_eq_zero, ← h1]
  simp only [cubic, anti]
  module

end All

end W1Infinity.Yangian
