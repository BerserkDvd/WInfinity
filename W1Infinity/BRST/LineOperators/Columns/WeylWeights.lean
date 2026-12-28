module

public import W1Infinity.BRST.LineOperators.Columns.ColumnCurrents
public import W1Infinity.BRST.LineOperators.Spaces.HookSpaces

import W1Infinity.BRST.Representations.GlHighest
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Weights and gradings of the Weyl modules of `𝔭`

Let `ρ` be a representation of `𝔤𝔩(M+n|L)` with a weight basis, and let `NegExt q Ψ ρ` be the affine algebra of `𝔭`, the
subalgebra of the matrix units `E_rs` with `col r ≥ col s`, with the basis vectors of `ρ` as additional letters. This
file contains two gradings of this algebra. The field has characteristic zero.

* `iSup_rowWeight_negIncl`: the zero modes of the hatted currents `Ê_rr` are simultaneously diagonalizable with integral
  eigenvalues.
* `loopWeight q Ψ ρ`: the grading for which all currents and all letters have the conformal weight one. Its energy
  operator counts the modes of the currents: `[E, Ê_rs₍ₘ₎] = -2m Ê_rs₍ₘ₎` (`loopWeight_neg`). As everywhere in this
  development the weights are counted in units of `1/2`, so the letters have the energy `2`.
* `exists_letterMap_of_loopWeight`: **the vectors of the Weyl module of `𝔭` with the energy `2` are the combinations of
  the letters.**
* `loopF w`: the sum of the spaces of the vectors with the energies `0, …, w` for this grading. If the basis of `ρ` is
  finite, these subspaces are finite dimensional and stable under the zero modes of the currents of the columns, and the
  positive modes of these currents map `loopF (w + 1)` to `loopF w`.
* `diagOp_letterVec`: the zero mode of a diagonal current `∑_r y_r Ê_rr` on the letters.
* `diagOp_one_of_mem_weyl`: if all basis vectors of `ρ` have the same total weight `e`, then the zero mode of
  `∑_r Ê_rr` is multiplication by `e` on the Weyl module. By `GlRep.IsIrreducible.exists_sum_wt` this holds for
  irreducible `ρ`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE

/-- **The total weight of an irreducible representation is constant**: the sum of the weights is the same integer for
all basis vectors, because the matrix units do not change it. -/
theorem GlRep.IsIrreducible.exists_sum_wt {K : Type*} [Field K] [CharZero K] {I : Type*} [Fintype I] [DecidableEq I]
    {p : I → Parity} {J : Type*} {ρ : GlRep K p J} (h : ρ.IsIrreducible) : ∃ e : ℤ, ∀ j, ∑ r, ρ.wt j r = e := by
  classical
  obtain ⟨j₀⟩ := h.1
  refine ⟨∑ r, ρ.wt j₀ r, fun j => ?_⟩
  -- the vectors whose basis vectors have the same total weight as `j₀`
  let S : Submodule K (J →₀ K) := Finsupp.supported K K {j | ∑ r, ρ.wt j r = ∑ r, ρ.wt j₀ r}
  have hS : S = ⊤ := by
    refine (h.2 S fun x v hv => ?_).resolve_left fun h0 => ?_
    · refine (Finsupp.mem_supported K _).mpr fun i hi => ?_
      obtain ⟨k, hk, hki⟩ := ρ.exists_of_op_apply_ne_zero (Finsupp.mem_support_iff.mp hi)
      have h1 : ∑ r, ρ.wt k r = ∑ r, ρ.wt j₀ r := (Finsupp.mem_supported K _).mp hv (Finsupp.mem_support_iff.mpr hk)
      have h2 := ρ.wt_eq (a := x.1) (b := x.2) hki
      change ∑ r, ρ.wt i r = _
      rw [Finset.sum_congr rfl fun r _ => h2 r, Finset.sum_sub_distrib, Finset.sum_add_distrib, h1]
      simp
    · have h1 : Finsupp.single j₀ (1 : K) ∈ S := Finsupp.single_mem_supported K _ rfl
      rw [h0, Submodule.mem_bot, Finsupp.single_eq_zero] at h1
      exact one_ne_zero h1
  have h1 : Finsupp.single j (1 : K) ∈ S := hS ▸ Submodule.mem_top
  exact (Finsupp.mem_supported K _).mp h1 (by simp)

namespace Hook

open Cohomology.GlSuper (diagWt)

variable {K : Type*} [Field K] [Algebra ℚ K] {I J : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  (q : Fin n) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J)

/-! ### The currents -/

/-- **The action of the currents on the letters**: the zero modes act by the representation, and the positive modes
annihilate the letters. -/
theorem prod_neg_letterMap {r s : Row n I} (h : deg q (r, s) ≤ 0) (m : ℕ) (v : J →₀ K) :
    prod (𝕜 := K) (m : ℤ) (negIncl q Ψ ρ (neg p q Ψ r s)) (letterMap (negRep q Ψ ρ) v) =
      if m = 0 then letterMap (negRep q Ψ ρ) (ρ.op (r, s) v) else 0 := by
  rw [negIncl_neg q Ψ ρ h, Voa.prod_gen]
  rcases m with _ | m
  · exact op_letterMap_zero _ _ v
  · rw [ite_eq_right (Nat.succ_ne_zero m)]
    exact op_letterMap_pos _ _ (by omega) v

/-! ### Weights -/

/-- The weight of a generator of the algebra with letters for the row `r`. -/
private def genWt (r : Row n I) : Neg I q ⊕ J → ℤ := Sum.elim (fun x => diagWt r x.1) fun j => ρ.wt j r

/-- The zero mode of `Ê_rr` multiplies the generators by integers. -/
private theorem prod_neg_gen (r : Row n I) (x : Neg I q ⊕ J) :
    prod (𝕜 := K) 0 (negIncl q Ψ ρ (neg p q Ψ r r)) (Voa.gen ((negOPE p q Ψ).extend (negRep q Ψ ρ)) x) =
      (genWt q ρ r x : K) • Voa.gen ((negOPE p q Ψ).extend (negRep q Ψ ρ)) x := by
  rcases x with x | j
  · rw [gen_inl, ← VertexAlgHom.map_prod, neg_diag, map_smul]
    congr 1
    simp only [genWt, diagWt, Sum.elim_inl]
    push_cast
    by_cases h : r = x.1.2
    · simp [h]
    · simp [h, Ne.symm h]
  · have h := prod_neg_letterMap q Ψ ρ (r := r) (s := r) (sub_self _).le 0 (Finsupp.single j 1)
    rw [Nat.cast_zero, ite_eq_left rfl, ρ.op_single, one_smul, ρ.act_diag, letterMap_single,
      ← mul_one ((ρ.wt j r : ℤ) : K), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, letterMap_single] at h
    exact h

/-- **The zero modes of the currents `Ê_rr` are simultaneously diagonalizable** with integral eigenvalues. -/
theorem iSup_rowWeight_negIncl : ⨆ l, rowWeight (negIncl q Ψ ρ) l = ⊤ := by
  have key : ∀ l : List ((Neg I q ⊕ J) × ℤ), Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ)) l ∈
      rowWeight (negIncl q Ψ ρ) fun r => (l.map fun y => genWt q ρ r y.1).sum := fun l => by
    rw [mem_rowWeight]
    intro r
    induction l with
    | nil =>
      rw [Voa.word_nil, ← Voa.vac_eq, prod_vac_nonneg _ _ le_rfl, List.map_nil, List.sum_nil, Int.cast_zero, zero_smul]
    | cons y l ih =>
      have h := map_neg_homog (negIncl q Ψ ρ) r r
      rw [Parity.add_self] at h
      rw [Voa.word_cons, ← Voa.prod_gen, Cohomology.even_deriv h, prod_neg_gen, ih, map_smul, LinearMap.smul_apply,
        map_smul, ← add_smul, List.map_cons, List.sum_cons, Int.cast_add]
  rw [eq_top_iff, ← Voa.span_word, Submodule.span_le]
  rintro _ ⟨l, -, rfl⟩
  exact Submodule.mem_iSup_of_mem _ (key l)

/-- **The zero mode of a diagonal current** `∑_r y_r Ê_rr` multiplies the letter `m_j` by the number `∑_r y_r wt_j(r)`.
-/
theorem diagOp_letterVec (y : Row n I → K) (j : J) : diagOp (negIncl q Ψ ρ) y (letterVec (negRep q Ψ ρ) j) =
    (∑ r, y r * (ρ.wt j r : K)) • letterVec (negRep q Ψ ρ) j := by
  rw [diagOp_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_smul]
  exact congrArg (y r • ·) (prod_neg_gen q Ψ ρ r (.inr j))

/-- If all basis vectors of the representation have the total weight `e`, then the zero mode of the current `∑_r Ê_rr`
is multiplication by `e` on the Weyl module. -/
theorem diagOp_one_of_mem_weyl {e : ℤ} (he : ∀ j, ∑ r, ρ.wt j r = e) {v : NegExt q Ψ ρ}
    (hv : v ∈ weyl (negRep q Ψ ρ)) : diagOp (negIncl q Ψ ρ) (fun _ => 1) v = (e : K) • v := by
  refine LinearMap.mem_eqLocus.mp (weyl_le _ (S := LinearMap.eqLocus (diagOp (negIncl q Ψ ρ) fun _ => 1)
    ((e : K) • LinearMap.id)) (fun j => ?_) (fun x m v _ hv => ?_) hv)
  · change diagOp (negIncl q Ψ ρ) (fun _ => 1) (Voa.gen _ (.inr j)) = (e : K) • Voa.gen _ (.inr j)
    rw [diagOp_apply]
    simp only [prod_neg_gen, one_smul, ← Finset.sum_smul]
    rw [← he j]
    push_cast
    rfl
  · have hv' : diagOp (negIncl q Ψ ρ) (fun _ => 1) v = (e : K) • v := hv
    change diagOp (negIncl q Ψ ρ) (fun _ => 1) (Voa.op _ (.inl x) m v) = (e : K) • Voa.op _ (.inl x) m v
    rw [← Voa.prod_gen, gen_inl, diagOp_neg, hv', sub_self, zero_smul, add_zero, map_smul]

/-! ### The energy that counts the modes -/

/-- **The grading for which all generators have the conformal weight one.** The weights are counted in units of `1/2`,
so the generators have the energy `2`. The energy operator counts the modes of the currents (`loopWeight_neg`). -/
def loopWeight : Weight ((negOPE p q Ψ).extend (negRep q Ψ ρ)) where
  scale := 2
  wt _ := 2
  lin _ _ _ _ := rfl
  simple a b _ := by rcases a with a | i <;> rcases b with b | j <;> rfl
  double _ _ h := absurd rfl h

omit [Algebra ℚ K] in
/-- The energy operator on a mode of a generator. -/
private theorem loopWeight_op (x : Neg I q ⊕ J) (m : ℤ) (v : NegExt q Ψ ρ) :
    (loopWeight q Ψ ρ).energy (Voa.op _ x m v) =
      Voa.op _ x m ((loopWeight q Ψ ρ).energy v) - (2 * (m : K)) • Voa.op _ x m v := by
  rw [Weight.energy_op]
  have h : (((loopWeight q Ψ ρ).deg x m : ℤ) : K) = -(2 * (m : K)) := by
    change (((2 : ℕ) - (2 : ℕ) * (m + 1) : ℤ) : K) = _
    push_cast; ring
  rw [h, neg_smul]
  abel

/-- **The energy operator counts the modes of the currents**: `[E, Ê_rs₍ₘ₎] = -2m Ê_rs₍ₘ₎`. -/
theorem loopWeight_neg (r s : Row n I) (m : ℤ) (v : NegExt q Ψ ρ) :
    (loopWeight q Ψ ρ).energy (prod (𝕜 := K) m (negIncl q Ψ ρ (neg p q Ψ r s)) v) =
      prod (𝕜 := K) m (negIncl q Ψ ρ (neg p q Ψ r s)) ((loopWeight q Ψ ρ).energy v) -
        (2 * (m : K)) • prod (𝕜 := K) m (negIncl q Ψ ρ (neg p q Ψ r s)) v := by
  by_cases h : deg q (r, s) ≤ 0
  · rw [negIncl_neg q Ψ ρ h, Voa.prod_gen, Voa.prod_gen, loopWeight_op]
  · rw [show neg p q Ψ r s = 0 from dite_eq_right h, map_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply,
      map_zero, smul_zero, sub_zero]

omit [Algebra ℚ K] in
/-- The combinations of the letters have the energy `2`. -/
theorem loopWeight_letterMap (v : J →₀ K) : (loopWeight q Ψ ρ).energy (letterMap (negRep q Ψ ρ) v) =
    (2 : K) • letterMap (negRep q Ψ ρ) v := by
  have h : (loopWeight q Ψ ρ).energy ∘ₗ letterMap (negRep q Ψ ρ) = (2 : K) • letterMap (negRep q Ψ ρ) :=
    Finsupp.lhom_ext fun j r => by
      have h1 := (loopWeight q Ψ ρ).energy_gen (.inr j)
      rw [LinearMap.comp_apply, LinearMap.smul_apply, ← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, map_smul,
        map_smul, letterMap_single, smul_comm]
      exact congrArg _ (h1.trans (congrArg (· • _) (Nat.cast_ofNat (R := K) (n := 2))))
  exact LinearMap.congr_fun h v

/-- **The vectors of the Weyl module with the energy `2` are the combinations of the letters.** -/
theorem exists_letterMap_of_loopWeight {v : NegExt q Ψ ρ} (hv : v ∈ weyl (negRep q Ψ ρ))
    (h : (loopWeight q Ψ ρ).energy v = (2 : K) • v) : ∃ u, letterMap (negRep q Ψ ρ) u = v := by
  have : CharZero K := algebraRat.charZero K
  -- the words with at least one current have a larger energy
  let W : Set (NegExt q Ψ ρ) := {v | ∃ k : ℕ, (loopWeight q Ψ ρ).energy v = ((k + 4 : ℕ) : K) • v}
  have h1 : weyl (negRep q Ψ ρ) ≤ LinearMap.range (letterMap (negRep q Ψ ρ)) ⊔ Submodule.span K W := by
    conv_lhs => rw [weyl]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨l, j, hl, rfl⟩
    -- the energy of a word
    have h2 : ∀ l : List (Neg I q × ℤ), (∀ x ∈ l, x.2 < 0) → ∃ k : ℕ, 2 * l.length ≤ k ∧
        (loopWeight q Ψ ρ).energy (Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ))
          ((l.map fun x => (.inl x.1, x.2)) ++ [(.inr j, -1)])) = ((k + 2 : ℕ) : K) •
            Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ)) ((l.map fun x => (.inl x.1, x.2)) ++ [(.inr j, -1)]) := by
      intro l hl
      induction l with
      | nil =>
        refine ⟨0, le_rfl, ?_⟩
        have h3 := loopWeight_letterMap q Ψ ρ (Finsupp.single j 1)
        rw [letterMap_single] at h3
        exact h3.trans (congrArg (· • _) (by norm_num))
      | cons x l ih =>
        obtain ⟨k, hk, e⟩ := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
        have hx := hl x List.mem_cons_self
        refine ⟨k + 2 * (-x.2).toNat, by rw [List.length_cons]; omega, ?_⟩
        have h4 : (((-x.2).toNat : ℕ) : K) = -(x.2 : K) := by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_neg]
        rw [List.map_cons, List.cons_append, Voa.word_cons, loopWeight_op, e, map_smul]
        push_cast
        rw [h4]
        module
    rcases l with _ | ⟨x, l⟩
    · exact Submodule.mem_sup_left ⟨Finsupp.single j 1, letterMap_single _ j⟩
    · obtain ⟨k, hk, e⟩ := h2 (x :: l) hl
      rw [List.length_cons] at hk
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨k - 2, by rw [e]; congr 2; omega⟩)
  obtain ⟨_, ⟨u, rfl⟩, t, ht, rfl⟩ := Submodule.mem_sup.mp (h1 hv)
  rw [map_add, loopWeight_letterMap, smul_add] at h
  have h3 : t = 0 := eq_zero_of_eigen (c := (2 : K)) (fun x hx => by
    obtain ⟨k, hk⟩ := hx
    refine ⟨_, ?_, hk⟩
    have h4 : (2 : K) - ((k + 4 : ℕ) : K) = ((-((k : ℤ) + 2) : ℤ) : K) := by push_cast; ring
    rw [h4]
    exact isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr (by omega))) ht (add_left_cancel h)
  exact ⟨u, by rw [h3, add_zero]⟩

/-! ### Finite dimensional subspaces -/

section Filtration

variable [Finite J]

/-- The grading of the algebra with letters by the energy, with respect to the currents of one column. -/
private def loopGraded (i : Fin n) : Cohomology.GlSuper.Graded (columnCurrents (negIncl q Ψ ρ) i) :=
  gradedOfHom (loopWeight q Ψ ρ) rfl (fun _ => Nat.zero_lt_two) (VertexAlgHom.id _) Function.surjective_id
    (loopWeight q Ψ ρ).wtSpace (fun _ => (Submodule.map_id _).symm) _ (fun a => by
      rw [columnCurrents_X, negIncl_neg q Ψ ρ (by unfold deg; rw [a.1.2, a.2.2]; exact (sub_self _).le),
        Weight.mem_wtSpace]
      exact Weight.energy_gen _ _) (fun r x => genWt q ρ r.1 x) fun r x => prod_neg_gen q Ψ ρ r.1 x

/-- **The sum of the spaces of the vectors with the energies `0, 1, …, w`** for the grading `loopWeight`. -/
def loopF (w : ℕ) : Submodule K (NegExt q Ψ ρ) := ⨆ i : Fin (w + 1), (loopWeight q Ψ ρ).wtSpace i

/-- The subspaces `loopF w` are finite dimensional, if the basis of `ρ` is finite. -/
theorem loopF_finite (w : ℕ) : FiniteDimensional K (loopF q Ψ ρ w) := by
  have : CharZero K := algebraRat.charZero K
  have : ∀ i : Fin (w + 1), FiniteDimensional K ((loopWeight q Ψ ρ).wtSpace i) := fun i =>
    (loopWeight q Ψ ρ).finite_wtSpace (fun _ => Nat.zero_lt_two) Nat.zero_lt_two i
  exact Submodule.finiteDimensional_iSup _

omit [Algebra ℚ K] [Finite J] in
/-- The sequence of the subspaces `loopF w` is increasing. -/
theorem loopF_mono : Monotone (loopF q Ψ ρ) := fun w w' h =>
  iSup_le fun i => le_iSup (fun i : Fin (w' + 1) => (loopWeight q Ψ ρ).wtSpace i) ⟨i, by omega⟩

omit [Algebra ℚ K] [Finite J] in
/-- The union of the subspaces `loopF w` is the whole algebra. -/
theorem iSup_loopF : ⨆ w, loopF q Ψ ρ w = ⊤ := by
  refine eq_top_iff.mpr ((loopWeight q Ψ ρ).iSup_wtSpace.ge.trans (iSup_le fun w => ?_))
  exact (le_iSup (fun i : Fin (w + 1) => (loopWeight q Ψ ρ).wtSpace i) ⟨w, Nat.lt_succ_self w⟩).trans
    (le_iSup (loopF q Ψ ρ) w)

variable {r s : Row n I} (h : col q r = col q s)
include h

/-- The zero modes of the currents of the columns preserve the subspaces `loopF w`. -/
theorem prod_zero_mem_loopF {w : ℕ} {v : NegExt q Ψ ρ} (hv : v ∈ loopF q Ψ ρ w) :
    prod (𝕜 := K) 0 (negIncl q Ψ ρ (neg p q Ψ r s)) v ∈ loopF q Ψ ρ w := by
  have hY : (1 : K) * 1 = 1 := one_mul 1
  exact ((loopGraded q Ψ ρ (col q r)).integrable (Cohomology.GlSuper.glInverse K _ hY)).zero
    (⟨r, rfl⟩, ⟨s, h.symm⟩) w v hv

/-- The positive modes of the currents of the columns annihilate the subspace `loopF 0`. -/
theorem prod_pos_loopF_zero (m : ℕ) {v : NegExt q Ψ ρ} (hv : v ∈ loopF q Ψ ρ 0) :
    prod (𝕜 := K) ((m : ℤ) + 1) (negIncl q Ψ ρ (neg p q Ψ r s)) v = 0 := by
  have hY : (1 : K) * 1 = 1 := one_mul 1
  exact ((loopGraded q Ψ ρ (col q r)).integrable (Cohomology.GlSuper.glInverse K _ hY)).pos_zero
    (⟨r, rfl⟩, ⟨s, h.symm⟩) m v hv

/-- The positive modes of the currents of the columns map `loopF (w + 1)` to `loopF w`. -/
theorem prod_pos_mem_loopF (m : ℕ) {w : ℕ} {v : NegExt q Ψ ρ} (hv : v ∈ loopF q Ψ ρ (w + 1)) :
    prod (𝕜 := K) ((m : ℤ) + 1) (negIncl q Ψ ρ (neg p q Ψ r s)) v ∈ loopF q Ψ ρ w := by
  have hY : (1 : K) * 1 = 1 := one_mul 1
  exact ((loopGraded q Ψ ρ (col q r)).integrable (Cohomology.GlSuper.glInverse K _ hY)).pos
    (⟨r, rfl⟩, ⟨s, h.symm⟩) m w v hv

end Filtration

end Hook

end W1Infinity.BRST
