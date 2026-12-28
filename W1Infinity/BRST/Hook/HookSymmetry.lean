module

public import W1Infinity.BRST.Hook.HookSubstitution

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Symmetry and weights of the map to the free fields

The map `Φ` of `exists_substitution` replaces the letters `Ê_x₍₋ₘ₎` of the leading parts by the free fields `c_k`,
`y_a`, `x_a`.

* `IsSubstitution.zeroMode`: `Φ` commutes with the zero modes of `𝔤𝔩(M|L)`. On the free fields the zero mode of `Ê_ab`
  corresponds to the zero mode of the bilinear `y_a x_b` (`bilZero`). The reason is that the hatted currents `Ê_{c,0}`
  transform like the fields `y_c`, the currents `Ê_{n-1,c}` like the fields `x_c`, and the currents `Ê_ij` are
  invariant.
* `IsSubstitution.energy`: `Φ` preserves the conformal weights up to a multiple of the charge. The charge is the number
  of the fields `y_a` minus the number of the fields `x_a` (`chargeOp`), and it is zero for the vectors that are
  invariant under `𝔤𝔩(M|L)`.
* `energy_eq_add_chargeOp`: for the vectors of charge zero one can replace the weights one of `y_a` and zero of `x_a` by
  the weight `1/2` for both (`symmetricWeight`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook.CosetBound

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (p : I → Parity)
  (q : Fin n) (Ψ : K)

/-! ### The zero modes on the free fields -/

section ZeroModes

variable (K n) in
/-- The zero mode of the bilinear `y_a x_b` on the free fields. -/
def bilZero (x : I × I) : Module.End K (hookFree K p n).Voa :=
  prod (𝕜 := K) (V := (hookFree K p n).Voa) 0
    (bilinear K (W := (hookFree K p n).Voa) (fun a => Voa.gen (hookFree K p n) (.inr a)) x)

omit [Fintype I] in
/-- The zero mode of `y_a x_b` on the modes of a generator. -/
private theorem bilZero_op (x : I × I) (g : Fin n ⊕ (I ⊕ I)) (m : ℤ) (v : (hookFree K p n).Voa) :
    bilZero K n p x (Voa.op _ g m v) =
      Parity.koszulSign K (p x.1 + p x.2) ((hookFree K p n).par g) • Voa.op _ g m (bilZero K n p x v) +
        prod (𝕜 := K) m (bilZero K n p x (Voa.gen _ g)) v := by
  have hg := gen_hasOPE (hookFree K p n)
  rw [← Voa.prod_gen, ← Voa.prod_gen, add_comm]
  exact prod_zero_deriv (𝕜 := K) v m (bilinear_homog hg.inr x) (hg.homog g)

omit [Fintype I] in
/-- The fields `c_k` are invariant. -/
private theorem bilZero_c (x : I × I) (k : Fin n) : bilZero K n p x (Voa.gen _ (.inl k)) = 0 := by
  have hg := gen_hasOPE (hookFree K p n)
  refine prod_nonneg_symm (hg.homog (.inl k)) (bilinear_homog hg.inr x) (fun m => ?_) 0
  refine (mode_normal (hg.homog (.inl k)) (hg.homog (.inr (.inr x.1)))
    (fun m _ => hg.inl_inr k (.inr x.1) m) _ m).trans ?_
  have h0 := hg.inl_inr k (.inr x.1) 0
  rw [Nat.cast_zero] at h0
  rw [hg.inl_inr k (.inl x.2) m, h0, map_zero, map_zero, LinearMap.zero_apply, smul_zero, add_zero]

omit [Fintype I] in
/-- The fields `y_c` transform like the basis vectors. -/
private theorem bilZero_y (x : I × I) (c : I) : bilZero K n p x (Voa.gen _ (.inr (.inr c))) =
    if x.2 = c then Voa.gen _ (.inr (.inr x.1)) else 0 := by
  have h := bilinear_y (gen_hasOPE (hookFree K p n)).inr x c 0
  rw [Nat.cast_zero] at h
  exact h.trans (by simp)

omit [Fintype I] in
/-- The fields `x_c` transform like the dual basis vectors. -/
private theorem bilZero_x (x : I × I) (c : I) : bilZero K n p x (Voa.gen _ (.inr (.inl c))) =
    if x.1 = c then -Parity.koszulSign K (p x.1 + p x.2) (p c) • Voa.gen _ (.inr (.inl x.2)) else 0 := by
  have h := bilinear_x (gen_hasOPE (hookFree K p n)).inr x c 0
  rw [Nat.cast_zero] at h
  exact h.trans (by simp)

omit [Fintype I] in
/-- **The zero modes on the operators `freeOp`.** The zero mode of `y_a x_b` acts on the operators that belong to the
hatted currents as the bracket with `E_ab` acts on the matrix units. -/
private theorem bilZero_freeOp (x : I × I) (y : Row n I × Row n I) (m : ℤ) (v : (hookFree K p n).Voa) :
    bilZero K n p x (freeOp K p y m v) =
      Parity.koszulSign K (p x.1 + p x.2) (rowParity p y.1 + rowParity p y.2) • freeOp K p y m (bilZero K n p x v) +
        ((if (.inr x.2 : Row n I) = y.1 then freeOp K p (.inr x.1, y.2) m v else 0) -
          Parity.koszulSign K (p x.1 + p x.2) (rowParity p y.1 + rowParity p y.2) •
            if y.2 = .inr x.1 then freeOp K p (y.1, .inr x.2) m v else 0) := by
  obtain ⟨i | c, j | e⟩ := y
  · rw [ite_eq_right (by simp), ite_eq_right (by simp), smul_zero, sub_zero, add_zero, freeOp_inl_inl,
      freeOp_inl_inl]
    split_ifs
    · rw [bilZero_op, bilZero_c, map_zero, LinearMap.zero_apply, add_zero]
      rfl
    · rw [map_zero, smul_zero]
  · rw [ite_eq_right (by simp), zero_sub, freeOp_inl_inr, freeOp_inl_inr, freeOp_inl_inr]
    by_cases hi : (i : ℕ) + 1 = n
    · rw [ite_eq_left hi, ite_eq_left hi, ite_eq_left hi, bilZero_op, bilZero_x]
      refine congrArg₂ (· + ·) rfl ?_
      by_cases h : x.1 = e
      · subst h
        rw [ite_eq_left rfl, ite_eq_left rfl, map_smul, LinearMap.smul_apply, Voa.prod_gen, neg_smul]
        rfl
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (Sum.inr_injective h').symm), map_zero, LinearMap.zero_apply,
          smul_zero, _root_.neg_zero]
    · simp only [ite_eq_right hi, map_zero, smul_zero, ite_self, _root_.neg_zero, add_zero]
  · rw [ite_eq_right (c := (.inl j : Row n I) = _) (by simp), smul_zero, sub_zero, freeOp_inr_inl, freeOp_inr_inl,
      freeOp_inr_inl]
    by_cases hj : (j : ℕ) = 0
    · rw [ite_eq_left hj, ite_eq_left hj, ite_eq_left hj, bilZero_op, bilZero_y]
      refine congrArg₂ (· + ·) ?_ ?_
      · exact congrArg (· • _) (congrArg (Parity.koszulSign K (p x.1 + p x.2)) (Parity.add_even (p c)).symm)
      · by_cases h : x.2 = c
        · subst h
          rw [ite_eq_left rfl, ite_eq_left rfl, Voa.prod_gen]
        · rw [ite_eq_right h, ite_eq_right (fun h' => h (Sum.inr_injective h')), map_zero, LinearMap.zero_apply]
    · simp only [ite_eq_right hj, map_zero, smul_zero, ite_self, add_zero]
  · simp only [freeOp_inr_inr, map_zero, smul_zero, ite_self, sub_zero, add_zero]

end ZeroModes

/-! ### Conformal weights and charges -/

/-- The conformal weights of the letters `Ê_x`, as weights for the polynomials. -/
def polyWeight : Weight (commOPE K (negOPE p q Ψ).par) where
  scale := 2
  wt := (hookWeight p q Ψ).wt
  lin _ _ _ h := by simp [commOPE] at h
  simple _ _ _ := rfl
  double _ _ _ := rfl

variable (n) in
omit [Fintype I] [DecidableEq I] in
/-- The charges of the free fields: `1` for `y_a`, `-1` for `x_a`, and `0` for `c_k`. -/
private def charge : Fin n ⊕ (I ⊕ I) → ℤ
  | .inl _ => 0
  | .inr (.inl _) => -1
  | .inr (.inr _) => 1

variable (K n) in
/-- The operator of the charge, the sum of the zero modes of the bilinears `y_a x_a`. -/
def chargeOp : Module.End K (hookFree K p n).Voa := ∑ a, bilZero K n p (a, a)

/-- The operator of the charge on the modes of a generator. -/
private theorem chargeOp_op (g : Fin n ⊕ (I ⊕ I)) (m : ℤ) (v : (hookFree K p n).Voa) :
    chargeOp K n p (Voa.op _ g m v) = Voa.op _ g m (chargeOp K n p v) + (charge n g : K) • Voa.op _ g m v := by
  have h1 : ∀ v, chargeOp K n p v = ∑ a, bilZero K n p (a, a) v := fun v => LinearMap.sum_apply _ _ _
  have h2 : ∀ a, bilZero K n p (a, a) (Voa.op _ g m v) = Voa.op _ g m (bilZero K n p (a, a) v) +
      prod (𝕜 := K) m (bilZero K n p (a, a) (Voa.gen _ g)) v := fun a => by
    rw [bilZero_op, Parity.add_self, Parity.koszulSign_even_left, one_smul]
  rw [h1, h1, Finset.sum_congr rfl fun a _ => h2 a, Finset.sum_add_distrib, map_sum]
  refine congrArg (_ + ·) ?_
  rcases g with k | c | c
  · refine (Finset.sum_eq_zero fun a _ => ?_).trans (by simp [charge])
    rw [bilZero_c, map_zero, LinearMap.zero_apply]
  · rw [Finset.sum_eq_single c]
    · rw [bilZero_x, ite_eq_left rfl, Parity.add_self, Parity.koszulSign_even_left, map_smul, LinearMap.smul_apply,
        Voa.prod_gen]
      simp [charge]
    · intro a _ ha
      rw [bilZero_x, ite_eq_right ha, map_zero, LinearMap.zero_apply]
    · exact fun h => absurd (Finset.mem_univ c) h
  · rw [Finset.sum_eq_single c]
    · rw [bilZero_y, ite_eq_left rfl, Voa.prod_gen]
      simp [charge]
    · intro a _ ha
      rw [bilZero_y, ite_eq_right ha, map_zero, LinearMap.zero_apply]
    · exact fun h => absurd (Finset.mem_univ c) h

/-- The operator of the charge annihilates the vacuum. -/
private theorem chargeOp_vac : chargeOp K n p (Voa.vac _) = 0 :=
  (LinearMap.sum_apply _ _ _).trans (Finset.sum_eq_zero fun _ _ => prod_vac_nonneg _ _ le_rfl)

omit [Algebra ℚ K] [Fintype I] in
/-- **The weights of the free fields**, compared with the degree of the hatted currents that belong to them. -/
private theorem hookFreeWeight_wt (g : Fin n ⊕ (I ⊕ I)) : ((hookFreeWeight K p n).wt g : ℤ) + 2 * modeShift n g +
    2 * (q : ℕ) * charge n g = 2 * (1 - freeDeg q g) := by
  rcases g with i | a | a
  · change ((2 * ((i : ℕ) + 1) : ℕ) : ℤ) + 2 * ((0 : ℕ) : ℤ) + 2 * (q : ℕ) * 0 = 2 * (1 - -((i : ℕ) : ℤ))
    push_cast
    ring
  · change ((0 : ℕ) : ℤ) + 2 * (n : ℤ) + 2 * (q : ℕ) * -1 = 2 * (1 - ((q : ℕ) - ((n : ℤ) - 1)))
    push_cast
    ring
  · change ((2 : ℕ) : ℤ) + 2 * ((0 : ℕ) : ℤ) + 2 * (q : ℕ) * 1 = 2 * (1 - -((q : ℕ) : ℤ))
    push_cast
    ring

variable (K n) in
/-- The conformal weights `k + 1` of `c_k` and `1/2` of both `y_a` and `x_a`, counted in units of `1/2`. They are
positive. -/
def symmetricWeight : Weight (hookFree K p n) := (hookCurrentWeight K n).sum (pairWeight p) rfl

/-- The weights `1` of `y_a` and `0` of `x_a` are the symmetric weights plus one half of the charge. -/
theorem energy_eq_add_chargeOp (v : (hookFree K p n).Voa) :
    (hookFreeWeight K p n).energy v = (symmetricWeight K n p).energy v + chargeOp K n p v := by
  set w := hookFreeWeight K p n
  set w' := symmetricWeight K n p
  refine Voa.linearMap_ext (f := w.energy) (g := w'.energy + chargeOp K n p) ?_ (fun g m v _ hv => ?_) v
  · rw [LinearMap.add_apply, w.energy_vac, w'.energy_vac, chargeOp_vac, add_zero]
  · have h : w.deg g m = w'.deg g m + charge n g := by
      have h1 : (w.wt g : ℤ) = w'.wt g + charge n g := by rcases g with k | a | a <;> rfl
      change (w.wt g : ℤ) - (2 : ℕ) * (m + 1) = (w'.wt g : ℤ) - (2 : ℕ) * (m + 1) + charge n g
      rw [h1]; ring
    rw [LinearMap.add_apply] at hv ⊢
    rw [w.energy_op, w'.energy_op, chargeOp_op, h, hv, map_add]
    push_cast
    module

/-! ### The map `Φ`, the zero modes and the weights -/

variable {p q Ψ} {Φ : (commOPE K (negOPE p q Ψ).par).Voa →ₗ[K] (hookFree K p n).Voa}
  {ψ : (hookFree K p n).Voa →ₗ[K] (commOPE K (negOPE p q Ψ).par).Voa}

/-- **`Φ` commutes with the zero modes of `𝔤𝔩(M|L)`.** Here `T` is the derivation of the polynomials that is given by
the bracket with `Ê_ab`. -/
theorem IsSubstitution.zeroMode (h : IsSubstitution Φ ψ) {X : Neg I q} {x : I × I} (hX : X.1 = (.inr x.1, .inr x.2))
    {T : Module.End K (commOPE K (negOPE p q Ψ).par).Voa} (hT0 : T (Voa.vac _) = 0)
    (hT : ∀ y m s, m < 0 → T (Voa.op _ y m s) =
      Parity.koszulSign K ((negOPE p q Ψ).par X) ((negOPE p q Ψ).par y) • Voa.op _ y m (T s) +
        Finsupp.linearCombination K (fun c => Voa.op _ c m s) ((negOPE p q Ψ).lin X y))
    (s : (commOPE K (negOPE p q Ψ).par).Voa) : Φ (T s) = bilZero K n p x (Φ s) := by
  refine Voa.linearMap_ext (f := Φ ∘ₗ T) (g := bilZero K n p x ∘ₗ Φ) ?_ (fun y m s hm hs => ?_) s
  · change Φ (T _) = bilZero K n p x (Φ _)
    rw [hT0, map_zero, h.vac]
    exact (prod_vac_nonneg _ _ le_rfl).symm
  · change Φ (T s) = bilZero K n p x (Φ s) at hs
    change Φ (T _) = bilZero K n p x (Φ _)
    rw [hT y m s hm, map_add, map_smul, h.op y m _ hm, h.op y m _ hm, hs, map_linComb, bilZero_freeOp]
    refine congrArg₂ (· + ·) ?_ ?_
    · change Parity.koszulSign K (rowParity p X.1.1 + rowParity p X.1.2) _ • _ = _
      rw [hX]
      rfl
    · have h1 : (fun c : Neg I q => Φ (Voa.op _ c m s)) = fun c => freeOp K p c.1 m (Φ s) :=
        funext fun c => h.op c m s hm
      rw [h1]
      refine (linComb_negOPE p q Ψ X y fun z => freeOp K p z m (Φ s)).trans ?_
      rw [hX]
      rfl

/-- **The map `Φ` and the conformal weights.** -/
theorem IsSubstitution.energy (h : IsSubstitution Φ ψ) (s : (commOPE K (negOPE p q Ψ).par).Voa) :
    Φ ((polyWeight p q Ψ).energy s) =
      (hookFreeWeight K p n).energy (Φ s) + (2 * (q : ℕ) : K) • chargeOp K n p (Φ s) := by
  set w := polyWeight p q Ψ
  set w' := hookFreeWeight K p n
  refine Voa.linearMap_ext (f := Φ ∘ₗ w.energy) (g := (w'.energy + (2 * (q : ℕ) : K) • chargeOp K n p) ∘ₗ Φ) ?_
    (fun x m s hm hs => ?_) s
  · change Φ (w.energy _) = w'.energy (Φ _) + (2 * (q : ℕ) : K) • chargeOp K n p (Φ _)
    rw [w.energy_vac, h.vac, w'.energy_vac, chargeOp_vac, map_zero, smul_zero, add_zero]
  · change Φ (w.energy s) = w'.energy (Φ s) + (2 * (q : ℕ) : K) • chargeOp K n p (Φ s) at hs
    change Φ (w.energy _) = w'.energy (Φ _) + (2 * (q : ℕ) : K) • chargeOp K n p (Φ _)
    rw [w.energy_op, map_add, map_smul, h.op x m _ hm, h.op x m _ hm, hs]
    unfold freeOp
    rcases hx : toFree x.1 with _ | g
    · simp
    · change ((w.deg x m : ℤ) : K) • Voa.op _ g (m - modeShift n g) (Φ s) + Voa.op _ g (m - modeShift n g)
        (w'.energy (Φ s) + _) = w'.energy (Voa.op _ g (m - modeShift n g) (Φ s)) +
          _ • chargeOp K n p (Voa.op _ g (m - modeShift n g) (Φ s))
      have h1 : w.deg x m = w'.deg g (m - modeShift n g) + 2 * (q : ℕ) * charge n g := by
        have h2 := hookWeight_wt (K := K) p q Ψ x
        have h3 := hookFreeWeight_wt (K := K) p q g
        rw [(toFree_spec (K := K) p q hx).2] at h2
        change ((hookWeight p q Ψ).wt x : ℤ) - (2 : ℕ) * (m + 1) =
          (w'.wt g : ℤ) - (2 : ℕ) * (m - modeShift n g + 1) + 2 * (q : ℕ) * charge n g
        push_cast
        linear_combination h2 - h3
      rw [w'.energy_op, chargeOp_op, h1, map_add, map_smul]
      push_cast
      module

end W1Infinity.BRST.Hook.CosetBound
