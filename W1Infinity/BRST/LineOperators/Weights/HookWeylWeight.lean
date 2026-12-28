module

public import W1Infinity.BRST.Hook.ExtWeight
public import W1Infinity.BRST.LineOperators.Spaces.HookDifferential

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The conformal weights on the Drinfeld–Sokolov reduction of a Weyl module

Let `ρ` be a representation of `𝔤𝔩(M+n|L)` with a finite weight basis `m_j`. On the affine algebra of `𝔭` with the
letters `m_j` the hatted current `Ê_rs` has the conformal weight `1 + col r - col s`. The matrix unit `E_rs` changes the
number `∑_r col(r) wt_j(r)` by `col r - col s`, where `wt_j` is the weight of `m_j` (`letterCol_act`). So one can give
the letter `m_j` the conformal weight `C₀/2 + ∑_r col(r) wt_j(r)`, with any integer `C₀` for which these numbers are
`≥ 0`. The conformal weights are counted in units of `1/2`: the numbers in the definitions are twice the conformal
weights.

* `hookExtWeight q Ψ ρ k hk`: these weights. Here `k j` is twice the weight of the letter `m_j`. For example one can
  take `k = letterRank q ρ`. `eq_hookExtWeight` characterizes these weights.
* `energy_extExtDiff`: the differential on the algebra of the hatted currents, the ghosts and the letters preserves the
  conformal weights, if the ghost `c^{rs}` has the weight `col s - col r`.
* `energy_mem_closedWeyl`, `closedWeyl_le_iSup`: so the space of the closed vectors in the Weyl module of `𝔭` is the sum
  of its weight spaces.
* `hookExtGraded`: if all letters have a positive weight, then the algebra is graded in the sense of `Graded`, with
  respect to the currents of `𝔤𝔩(M|L)`. In particular the weight spaces are finite dimensional. Such weights exist
  (`nonempty_hookExtGraded`).

The first lemma, `energy_mem_weyl`, says that the energy operator preserves a Weyl module, for all conformal weights of
the generators and of the letters.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE

/-- **The energy operator preserves the Weyl module**, for all conformal weights of the generators and of the letters.
-/
theorem LinearOPE.Weight.energy_mem_weyl {K G J : Type*} [CommRing K] [Algebra ℚ K] {D : LinearOPE K G}
    {τ : LetterRep D J} (w : Weight (D.extend τ)) {v : (D.extend τ).Voa} (hv : v ∈ weyl τ) : w.energy v ∈ weyl τ := by
  refine (weyl_le τ (S := weyl τ ⊓ (weyl τ).comap w.energy) (fun j => ⟨letterVec_mem_weyl τ j, ?_⟩)
    (fun a m v _ hv => ⟨op_mem_weyl τ a m hv.1, ?_⟩) hv).2
  · rw [SetLike.mem_coe, Submodule.mem_comap, letterVec, w.energy_gen]
    exact Submodule.smul_mem _ _ (letterVec_mem_weyl τ j)
  · rw [SetLike.mem_coe, Submodule.mem_comap, w.energy_op]
    exact add_mem (Submodule.smul_mem _ _ (op_mem_weyl τ a m hv.1)) (op_mem_weyl τ a m hv.2)

namespace Hook

open Cohomology.GlSuper (diagWt Graded)

variable {K : Type*} [Field K] [Algebra ℚ K] {I J : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  (q : Fin n) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J)

/-! ### The weights -/

/-- Weights are determined by their values on the generators and on the translation operator. -/
private theorem weight_ext {R G : Type*} [CommRing R] {D : LinearOPE R G} {w w' : Weight D} (h : w.scale = w'.scale)
    (h' : w.wt = w'.wt) : w = w' := by
  cases w; cases w'
  dsimp only at h h'
  subst h; subst h'
  rfl

section Weight

variable {C₀ : ℤ} (k : J → ℕ) (hk : ∀ j, (k j : ℤ) = C₀ + 2 * letterCol q ρ j)

include hk in
/-- The matrix unit `E_x` changes the weights of the letters by `-2 deg x`, in units of `1/2`. -/
private theorem k_act {x : Row n I × Row n I} {i j : J} (h : i ∈ (ρ.act x j).support) :
    (k i : ℤ) = k j - 2 * deg q x := by
  rw [hk, hk, letterCol_act q ρ h]; ring

/-- **The conformal weights on the affine algebra of `𝔭` with letters**, in units of `1/2`: the hatted current `Ê_rs`
has the conformal weight `1 + col r - col s`, and the letter `m_j` has the conformal weight
`k j / 2 = C₀/2 + ∑_r col(r) wt_j(r)`. -/
def hookExtWeight : Weight ((negOPE p q Ψ).extend (negRep q Ψ ρ)) :=
  (hookWeight p q Ψ).extend (negRep q Ψ ρ) k fun x j i hi => by
    have h1 := k_act q ρ k hk (x := x.1) hi
    have h2 := hookWeight_wt p q Ψ x
    change k i + 2 = (hookWeight p q Ψ).wt x + k j
    omega

/-- The conformal weights on the algebra of the hatted currents, the ghosts `c` and the letters: the ghost `c^{rs}` has
the weight `col s - col r`. -/
def extExtWeight : Weight ((extOPE p q Ψ).extend (extRep q Ψ ρ)) :=
  (extWeight p q Ψ).extend (extRep q Ψ ρ) k <| by
    rintro (x | a) j i hi
    · have h1 := k_act q ρ k hk (x := x.1) hi
      have h2 := hookWeight_wt p q Ψ x
      change k i + 2 = (hookWeight p q Ψ).wt x + k j
      omega
    · exact absurd hi (Finset.notMem_empty _)

variable {q Ψ ρ} in
/-- **Characterization of the weights**: weights with these values on the generators are the weights
`hookExtWeight`. -/
theorem eq_hookExtWeight {w : Weight ((negOPE p q Ψ).extend (negRep q Ψ ρ))} (hs : w.scale = 2)
    (hw : ∀ x, w.wt (.inl x) = (hookWeight p q Ψ).wt x) (hC : ∀ j, (w.wt (.inr j) : ℤ) = C₀ + 2 * letterCol q ρ j) :
    w = hookExtWeight q Ψ ρ (fun j => w.wt (.inr j)) hC := by
  refine weight_ext hs (funext fun x => ?_)
  rcases x with x | j
  · exact hw x
  · rfl

/-- The homomorphism from the affine algebra of `𝔭` with letters preserves the weights. -/
theorem energy_negToExtExt (v : NegExt q Ψ ρ) : (extExtWeight q Ψ ρ k hk).energy (negToExtExt q Ψ ρ v) =
    negToExtExt q Ψ ρ ((hookExtWeight q Ψ ρ k hk).energy v) :=
  (hookExtWeight q Ψ ρ k hk).hom_energy (w' := extExtWeight q Ψ ρ k hk) (negToExtExt q Ψ ρ) rfl (fun x => by
    rw [negToExtExt_gen, Weight.energy_gen]
    rcases x with x | j <;> rfl) v

variable [Finite J]

/-- The differential of a generator has the weight of the generator. -/
private theorem energy_extExtDiff_gen (x : (Neg I q ⊕ Pos I q) ⊕ J) :
    (extExtWeight q Ψ ρ k hk).energy (extExtDiff q Ψ ρ (Voa.gen _ x)) =
      ((extExtWeight q Ψ ρ k hk).wt x : K) • extExtDiff q Ψ ρ (Voa.gen _ x) := by
  set w := extExtWeight q Ψ ρ k hk with hw
  rcases x with a | j
  · have h : ∀ u, w.energy (extendHom (extRep q Ψ ρ) u) = extendHom (extRep q Ψ ρ) ((extWeight p q Ψ).energy u) :=
      (extWeight p q Ψ).hom_energy (w' := w) (extendHom _) rfl fun a => by rw [extendHom_gen, w.energy_gen]; rfl
    rw [← extendHom_gen, extExtDiff_extendHom, h, energy_extDiff, Weight.energy_gen, map_smul, map_smul]
    rfl
  · rw [show Voa.gen _ (.inr j) = letterMap (extRep q Ψ ρ) (Finsupp.single j 1) from (letterMap_single _ j).symm,
      extExtDiff_letterMap, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ρ.op_single, one_smul]
    have h1 : w.energy (letterMap (extRep q Ψ ρ) (ρ.act a.1 j)) =
        ((k j : K) - 2 * (deg q a.1 : K)) • letterMap (extRep q Ψ ρ) (ρ.act a.1 j) := by
      rw [letterMap, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have h2 : ((k i : ℤ) : K) = ((k j - 2 * deg q a.1 : ℤ) : K) := congrArg _ (k_act q ρ k hk hi)
      push_cast at h2
      have h3 : w.energy (letterVec (extRep q Ψ ρ) i) = (k i : K) • letterVec (extRep q Ψ ρ) i := w.energy_gen (.inr i)
      rw [map_smul, h3, h2, smul_comm]
    have h2 : ((w.deg (.inl (.inr a)) (-1) : ℤ) : K) = 2 * (deg q a.1 : K) := by
      have h3 := a.2
      have h4 : w.deg (.inl (.inr a)) (-1) = 2 * deg q a.1 := by
        change (((2 * ((col q a.1.2 : ℕ) - (col q a.1.1 : ℕ)) : ℕ) : ℤ)) - 2 * (-1 + 1) = _
        unfold deg at h3 ⊢
        omega
      rw [h4]; push_cast; ring
    rw [w.energy_op, h1, h2, map_smul, ← add_smul, add_sub_cancel]
    rfl

/-- **The differential preserves the conformal weights.** -/
theorem energy_extExtDiff (v : ExtExt q Ψ ρ) : (extExtWeight q Ψ ρ k hk).energy (extExtDiff q Ψ ρ v) =
    extExtDiff q Ψ ρ ((extExtWeight q Ψ ρ k hk).energy v) := by
  set w := extExtWeight q Ψ ρ k hk with hw
  have hd := (isLetterDifferential_extExtDiff q Ψ ρ).isDerivation
  refine Voa.linearMap_ext (f := w.energy ∘ₗ extExtDiff q Ψ ρ) (g := extExtDiff q Ψ ρ ∘ₗ w.energy) ?_
    (fun x m v _ hv => ?_) v
  · change w.energy (extExtDiff q Ψ ρ (Voa.vac _)) = extExtDiff q Ψ ρ (w.energy (Voa.vac _))
    rw [hd.vac, w.energy_vac, map_zero, map_zero]
  · change w.energy (extExtDiff q Ψ ρ v) = extExtDiff q Ψ ρ (w.energy v) at hv
    change w.energy (extExtDiff q Ψ ρ (Voa.op _ x m v)) = extExtDiff q Ψ ρ (w.energy (Voa.op _ x m v))
    rw [hd.op, w.energy_op, map_add, map_add, map_smul, map_smul, hd.op, hd.op, w.energy_prod, w.energy_op, hv,
      energy_extExtDiff_gen, map_smul, LinearMap.smul_apply, Weight.deg]
    push_cast
    module

end Weight

/-! ### The closed vectors -/

section Closed

variable {q Ψ ρ} [Finite J] {w : Weight ((negOPE p q Ψ).extend (negRep q Ψ ρ))} (hs : w.scale = 2)
  (hw : ∀ x, w.wt (.inl x) = (hookWeight p q Ψ).wt x) {C₀ : ℤ}
  (hC : ∀ j, (w.wt (.inr j) : ℤ) = C₀ + 2 * letterCol q ρ j)
include hs hw hC

/-- **The space of the closed vectors in the Weyl module of `𝔭` is stable under the energy operator** of the conformal
weights. The assumptions say that `Ê_rs` has the weight `1 + col r - col s` and that the letter `m_j` has the weight
`C₀/2 + ∑_r col(r) wt_j(r)`, in units of `1/2`. -/
theorem energy_mem_closedWeyl {v : NegExt q Ψ ρ} (hv : v ∈ closedWeyl q Ψ ρ) : w.energy v ∈ closedWeyl q Ψ ρ := by
  rw [mem_closedWeyl_iff_extExtDiff] at hv ⊢
  refine ⟨w.energy_mem_weyl hv.1, ?_⟩
  rw [eq_hookExtWeight hs hw hC, ← energy_negToExtExt, ← energy_extExtDiff, hv.2, map_zero]

/-- **The space of the closed vectors in the Weyl module of `𝔭` is the sum of its weight spaces.** -/
theorem closedWeyl_le_iSup : closedWeyl q Ψ ρ ≤ ⨆ d, closedWeyl q Ψ ρ ⊓ w.wtSpace d := by
  have : CharZero K := algebraRat.charZero K
  exact w.le_iSup_inf_wtSpace fun _ => energy_mem_closedWeyl hs hw hC

omit hC in
/-- **The affine algebra of `𝔭` with letters is graded** by the conformal weights, with respect to the currents of
`𝔤𝔩(M|L)`, if there are finitely many letters and all letters have a positive weight. -/
def hookExtGraded (hpos : ∀ j, 0 < w.wt (.inr j)) : Graded (hookExtCurrents q Ψ ρ) :=
  gradedOfHom w hs (by
      rintro (x | j)
      · rw [hw]; exact Nat.mul_pos two_pos (Nat.add_pos_left one_pos _)
      · exact hpos j)
    (VertexAlgHom.id _) Function.surjective_id w.wtSpace (fun _ => (Submodule.map_id _).symm) _
    (fun x => by
      rw [hookExtCurrents_X, Weight.mem_wtSpace, Weight.energy_gen, hw]
      simp [hookWeight, col])
    (fun a => Sum.elim (fun x => diagWt (.inr a : Row n I) x.1) fun j => ρ.wt j (.inr a)) (by
      rintro a (x | j)
      · have h := congrArg (negIncl q Ψ ρ) (innerCurr_diag p q Ψ a x)
        rw [VertexAlgHom.map_prod, map_smul, extendHom_gen] at h
        exact h
      · change prod (𝕜 := K) 0 ((hookExtCurrents q Ψ ρ).X (a, a)) (letterVec _ j) =
          ((ρ.wt j (.inr a) : ℤ) : K) • letterVec _ j
        rw [hookExtCurrents_prod, op_letterVec_zero]
        refine (congrArg (letterMap _) (ρ.act_diag (.inr a) j)).trans ?_
        rw [← letterMap_single, ← map_smul, Finsupp.smul_single_one])

end Closed

/-- **The affine algebra of `𝔭` with the letters of a finite dimensional representation is graded**, with respect to the
currents of `𝔤𝔩(M|L)`. The constant in the weights of the letters is chosen so that these weights are positive. -/
theorem nonempty_hookExtGraded [Finite J] : Nonempty (Graded (hookExtCurrents q Ψ ρ)) := by
  obtain ⟨C, hC⟩ := exists_letterCol_bound q ρ
  have hk : ∀ j, ((C + 1 + 2 * letterCol q ρ j).toNat : ℤ) = C + 1 + 2 * letterCol q ρ j := fun j =>
    Int.toNat_of_nonneg (by have := hC j; omega)
  refine ⟨hookExtGraded (w := hookExtWeight q Ψ ρ (fun j => (C + 1 + 2 * letterCol q ρ j).toNat) hk) rfl
    (fun _ => rfl) fun j => ?_⟩
  have h1 := hk j
  have h2 := hC j
  change 0 < (C + 1 + 2 * letterCol q ρ j).toNat
  omega

end Hook

end W1Infinity.BRST
