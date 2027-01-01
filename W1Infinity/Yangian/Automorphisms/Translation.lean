module

public import W1Infinity.Yangian.AffineYangian
public import VertexAlgebraTools.Series.GeneratingFunctions
import Mathlib.Tactic.Module

/-!
# Translation of the spectral variable

Simultaneously replace the three families by their binomial transforms.
The cubic relations involve only the difference of two indices. In the
Serre relation the extra term cancels in pairs. This proves the translation
formulas of D. Gaiotto and J. Oh, arXiv:1907.06495, §5, for the abstract
algebra, with arbitrary parameters and before taking a central quotient.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian

open VertexAlgebraTools GeneratingFunctions

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

namespace Translation

private def both (d : R) (g : ℕ → ℕ → A) (i j : ℕ) : A :=
  shiftSeq d (fun u => shiftSeq d (g u) j) i

private def diff (g : ℕ → ℕ → A) (i j : ℕ) : A := g (i + 1) j - g i (j + 1)

private theorem both_diff (d : R) (g : ℕ → ℕ → A) : both d (diff g) = diff (both d g) := by
  funext i j
  simp only [both, diff]
  rw [shiftSeq_succ]
  simp_rw [shiftSeq_succ d (g _) j]
  simp only [shiftSeq, diff, smul_sub, Finset.sum_sub_distrib, smul_add, Finset.sum_add_distrib,
    Finset.smul_sum, smul_comm d]
  abel

private theorem both_bracket (d : R) (X Y : ℕ → A) :
    both d (fun i j => ⁅X i, Y j⁆) = fun i j => ⁅shiftSeq d X i, shiftSeq d Y j⁆ := by
  funext i j
  simp only [both, shiftSeq, sum_lie, smul_lie, lie_sum, lie_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

private theorem both_anti (d : R) (X Y : ℕ → A) (i j : ℕ) :
    both d (fun r t => anti (X r) (Y t)) i j = anti (shiftSeq d X i) (shiftSeq d Y j) := by
  simp only [both, shiftSeq, anti, smul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, Finset.smul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

private theorem cubic_diff (s : R) (X Y : ℕ → A) (i j : ℕ) :
    cubic s X Y i j =
      diff (diff (diff (fun r t => ⁅X r, Y t⁆))) i j + s • diff (fun r t => ⁅X r, Y t⁆) i j := by
  unfold cubic diff
  module

private theorem both_cubic (d s : R) (X Y : ℕ → A) (i j : ℕ) :
    both d (cubic s X Y) i j = cubic s (shiftSeq d X) (shiftSeq d Y) i j := by
  let g := fun r t => ⁅X r, Y t⁆
  have h : both d (cubic s X Y) i j = both d (diff (diff (diff g))) i j + s • both d (diff g) i j := by
    simp only [both, shiftSeq, cubic_diff, g, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_comm s]
  rw [h]
  simp only [both_diff, g, both_bracket, cubic_diff]

private theorem cubic_eq (d s c : R) {X Y : ℕ → A}
    (h : ∀ i j, cubic s X Y i j = c • anti (X i) (Y j)) (i j : ℕ) :
    cubic s (shiftSeq d X) (shiftSeq d Y) i j = c • anti (shiftSeq d X i) (shiftSeq d Y j) := by
  rw [← both_cubic, ← both_anti]
  simp only [both, shiftSeq, h, Finset.smul_sum, smul_comm c]

private theorem both_add (d : R) (Z : ℕ → A) (i j : ℕ) :
    both d (fun r t => Z (r + t)) i j = shiftSeq d Z (i + j) := by
  induction i generalizing Z with
  | zero => simp [both]
  | succ i ih =>
    rw [Nat.succ_add, shiftSeq_succ d Z]
    change shiftSeq d (fun u => shiftSeq d (fun v => Z (u + v)) j) (i + 1) = _
    rw [shiftSeq_succ, ← ih, ← ih]
    simp only [both, Nat.succ_add]

private def triple (u v w a b c : A) : A :=
  ⁅u, ⁅v, c⁆⁆ + ⁅u, ⁅w, b⁆⁆ + ⁅v, ⁅u, c⁆⁆ + ⁅v, ⁅w, a⁆⁆ + ⁅w, ⁅u, b⁆⁆ + ⁅w, ⁅v, a⁆⁆

private theorem rotate (u v w a b c : A) :
    triple u v w a b c = triple v w u b c a := by
  unfold triple
  abel

private theorem triple_first (d : R) (X Y : ℕ → A) (i : ℕ) (v w b c : A)
    (h : ∀ r, triple (X r) v w (Y r) b c = 0) :
    triple (shiftSeq d X i) v w (shiftSeq d Y i) b c = 0 := by
  have e : triple (shiftSeq d X i) v w (shiftSeq d Y i) b c =
      shiftSeq d (fun r => triple (X r) v w (Y r) b c) i := by
    simp only [triple, shiftSeq, sum_lie, lie_sum, smul_lie, lie_smul, smul_add, Finset.sum_add_distrib]
  rw [e]
  simp [h, shiftSeq]

private theorem triple_change (d : R) (u v w a b c : A) :
    triple u v w (a + d • u) (b + d • v) (c + d • w) = triple u v w a b c := by
  simp only [triple, lie_add, lie_smul]
  simp only [Ring.lie_def, mul_sub, sub_mul, smul_sub]
  abel

private theorem serre (d : R) (X : ℕ → A)
    (h : ∀ i j k, sym3 (fun p q r => ⁅X p, ⁅X q, X (r + 1)⁆⁆) i j k = 0) (i j k : ℕ) :
    sym3 (fun p q r => ⁅shiftSeq d X p, ⁅shiftSeq d X q, shiftSeq d X (r + 1)⁆⁆) i j k = 0 := by
  change triple (shiftSeq d X i) (shiftSeq d X j) (shiftSeq d X k)
    (shiftSeq d X (i + 1)) (shiftSeq d X (j + 1)) (shiftSeq d X (k + 1)) = 0
  rw [shiftSeq_succ, shiftSeq_succ d X j, shiftSeq_succ d X k, triple_change]
  apply triple_first
  intro u
  rw [rotate]
  apply triple_first
  intro v
  rw [rotate]
  apply triple_first
  intro w
  exact h w u v

private theorem initial (d : R) {X : ℕ → A} {z : A} {c : R} (h : ∀ i, ⁅z, X i⁆ = c • X i) (i : ℕ) :
    ⁅z, shiftSeq d X i⁆ = c • shiftSeq d X i := by
  simp only [shiftSeq, lie_sum, lie_smul, h, Finset.smul_sum, smul_comm c]

private theorem central (d : R) {X : ℕ → A} {z : A} (h : ∀ i, ⁅z, X i⁆ = 0) (i : ℕ) :
    ⁅z, shiftSeq d X i⁆ = 0 := by
  simp [shiftSeq, lie_sum, lie_smul, h]

end Translation

open Translation

/-- All defining relations survive a common translation of the three currents. -/
theorem Relations.translate {s p : R} {E F Z : ℕ → A} (h : Relations s p E F Z) (d : R) :
    Relations s p (shiftSeq d E) (shiftSeq d F) (shiftSeq d Z) where
  ef i j := by
    have e := both_bracket d E F
    simp only [h.ef] at e
    exact (congrFun (congrFun e i) j).symm.trans (both_add d Z i j)
  psipsi i j := by simp [shiftSeq, sum_lie, lie_sum, smul_lie, lie_smul, h.psipsi]
  ee i j := sub_eq_zero.mpr (cubic_eq d s p (fun r t => sub_eq_zero.mp (h.ee r t)) i j)
  ff i j := by
    rw [cubic_eq d s (-p) (X := F) (Y := F) (by
      intro r t
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left (h.ff r t)), neg_smul, neg_add_cancel]
  psie i j := sub_eq_zero.mpr (cubic_eq d s p (fun r t => sub_eq_zero.mp (h.psie r t)) i j)
  psif i j := by
    rw [cubic_eq d s (-p) (X := Z) (Y := F) (by
      intro r t
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left (h.psif r t)), neg_smul, neg_add_cancel]
  psi0_e i := by rw [shiftSeq_zero, central d h.psi0_e]
  psi0_f i := by rw [shiftSeq_zero, central d h.psi0_f]
  psi1_e i := by
    rw [shiftSeq_succ d Z 0, shiftSeq_zero, shiftSeq_zero, add_lie, smul_lie, central d h.psi0_e,
      central d h.psi1_e, smul_zero, add_zero]
  psi1_f i := by
    rw [shiftSeq_succ d Z 0, shiftSeq_zero, shiftSeq_zero, add_lie, smul_lie, central d h.psi0_f,
      central d h.psi1_f, smul_zero, add_zero]
  psi2_e i := by
    simp only [show (2 : ℕ) = 0 + 1 + 1 from rfl, shiftSeq_succ, shiftSeq_zero, add_lie, smul_lie,
      central d h.psi0_e, central d h.psi1_e, initial d h.psi2_e, smul_zero, add_zero]
  psi2_f i := by
    have ha (i : ℕ) : ⁅Z 2, F i⁆ = -(2 : R) • F i := by rw [h.psi2_f, neg_smul]
    simp only [show (2 : ℕ) = 0 + 1 + 1 from rfl, shiftSeq_succ, shiftSeq_zero, add_lie, smul_lie,
      central d h.psi0_f, central d h.psi1_f, initial d ha, neg_smul, smul_zero, add_zero]
  serre_e := serre d E h.serre_e
  serre_f := serre d F h.serre_f

section Sequences

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- Composition of two spectral translations adds the displacements. -/
theorem shiftSeq_add (d c : R) (x : ℕ → M) (n : ℕ) :
    shiftSeq c (shiftSeq d x) n = shiftSeq (d + c) x n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [shiftSeq_succ, shiftSeq_succ (d + c), ← ih, ← ih, add_smul]
    simp_rw [shiftSeq_succ d x]
    simp only [shiftSeq, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_comm d, add_assoc]

/-- Translation through zero fixes every coefficient. -/
@[simp] theorem shiftSeq_zero_left (x : ℕ → M) (n : ℕ) : shiftSeq (0 : R) x n = x n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [shiftSeq_succ, ih, zero_smul, add_zero]

end Sequences

namespace AffineYangian

variable (s p : R)

/-- Translation of the spectral parameter in the three generating series. -/
def translate (d : R) : AffineYangian s p →ₐ[R] AffineYangian s p :=
  lift ((relations s p).translate d)

/-- Effect on the raising family. -/
@[simp] theorem translate_e (d : R) (j : ℕ) :
    translate s p d (e s p j) = shiftSeq d (e s p) j := lift_e _ _

/-- Effect on the lowering family. -/
@[simp] theorem translate_f (d : R) (j : ℕ) :
    translate s p d (f s p j) = shiftSeq d (f s p) j := lift_f _ _

/-- Effect on the Cartan family. In particular, every level is preserved. -/
@[simp] theorem translate_psi (d : R) (j : ℕ) :
    translate s p d (psi s p j) = shiftSeq d (psi s p) j := lift_psi _ _

private theorem map_shift (d c : R) (X : ℕ → AffineYangian s p)
    (h : ∀ i, translate s p d (X i) = shiftSeq d X i) (n : ℕ) :
    translate s p d (shiftSeq c X n) = shiftSeq (d + c) X n := by
  rw [← shiftSeq_add]
  simp only [shiftSeq, map_sum, map_smul, h]

/-- The additive group of the base ring acts by spectral translations. -/
theorem translate_comp (d c : R) :
    (translate s p d).comp (translate s p c) = translate s p (d + c) := by
  apply hom_ext <;> intro j
  · rw [AlgHom.comp_apply, translate_e, map_shift s p d c _ (translate_e s p d), translate_e]
  · rw [AlgHom.comp_apply, translate_f, map_shift s p d c _ (translate_f s p d), translate_f]
  · rw [AlgHom.comp_apply, translate_psi, map_shift s p d c _ (translate_psi s p d), translate_psi]

/-- The zero translation is the identity. -/
@[simp] theorem translate_zero : translate s p 0 = AlgHom.id R _ := by
  apply hom_ext <;> simp

/-- The automorphisms of (5.10) and (5.12) in the library coordinate.
For the opposite spectral variable use the negative displacement. -/
def translation (d : R) : AffineYangian s p ≃ₐ[R] AffineYangian s p :=
  AlgEquiv.ofAlgHom (translate s p d) (translate s p (-d))
    (by rw [translate_comp, add_neg_cancel, translate_zero])
    (by rw [translate_comp, neg_add_cancel, translate_zero])

end AffineYangian

end W1Infinity.Yangian
