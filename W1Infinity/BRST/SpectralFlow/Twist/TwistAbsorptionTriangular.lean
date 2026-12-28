module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistAbsorption

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Unitriangular families in the joint eigenspaces of the energy and the charge

Let `q = 0`, `g` a flow with `IsFlowShape q g`, `ρ` finite dimensional, and `Θ = absorptionMap` the leading map of the
twist `T(V)` of the affine algebra of `𝔭` with the letters, for an order of the letters by blocks. `F` consists of the
polynomials in the letters `biModes` of the two-sided table with `k = 0`. The energy of `ρ ⊗ F` is
`E = modeEnergy (dualTargetDeg) (flowBlockWeight g ρ)`, and its charge is `C = ∑_{a ∈ I} lineOp (a, a)`.

* `absorptionMap_towerDiv_eigen`: **the vectors `Θ(e^{-(K+1)} a y)` are joint eigenvectors of `E` and `C`**, for every
  word `a` of letters and every joint eigenvector `y` of the energy `flowLineEnergy` and of the charge `chargeExt` of
  `V`.
* `finite_absorptionEigen`: **the joint eigenspaces of `E` and `C` in `ρ ⊗ F` are finite dimensional.**
* `linearIndependent_of_leading`: **a family that is unitriangular against a basis of joint eigenvectors with finite
  dimensional joint eigenspaces is a basis of the same space.** Let `b` be linearly independent, with joint
  eigenvectors `b j` of two operators `E`, `C`, and let the joint eigenspaces of `E`, `C` in the span of `b` be finite
  dimensional. Let `w i` be joint eigenvectors, `σ` a bijection of the indices and `r` an integer rank of the indices of
  `b`, such that `w i - u i b(σ i)` is a combination of the vectors `b j` with `r j < r(σ i)`, for numbers `u i ≠ 0`.
  Then `w` is linearly independent and spans the span of `b`.

With the statement of `TwistAbsorptionLeading` these three statements give the basis property `absorptionMap_basis`
(`TwistAbsorptionBasis`).

*Proofs.*
1. `linearIndependent_of_leading`. Write `w i = u i b(σ i) + s`, where `s` is a combination of the vectors `b j` with
   `r j < r(σ i)`. If a combination of the linearly independent joint eigenvectors `b j` is a joint eigenvector, then
   every `b j` with a nonzero coefficient has its eigenvalues (`eigenvalue_eq_of_mem_support`). The coefficient of
   `b(σ i)` in `w i` is `u i ≠ 0`, so the eigenvalues of `w i` are those of `b(σ i)`, and `s` is a combination of
   vectors `b j` of the joint eigenspace of `b(σ i)` (`mem_span_fiber_of_eigen`). A joint eigenspace contains only
   finitely many vectors `b j`, since they are linearly independent in a finite dimensional space
   (`finite_setOf_eigenvalues_eq`). So the number of the vectors `b j'` of the joint eigenspace of `b j` with
   `r j' < r j` is a natural number, it is smaller for `b j'` than for `b j`, and against this degree the vectors
   `u i⁻¹ w i` are unitriangular (`Twisting.linearIndependent_of_unitriangular`, `Twisting.mem_span_of_unitriangular`).
2. `finite_absorptionEigen`. Twice the degree `dualTargetDeg` minus the charge is a positive weight of the letters
   (`absorptionWeight`, `absorptionWeight_energy`): the letters `t₍₋ᵢ₎`, `x₍₋w₋₁₎`, `y₍₋ᵢ₎` get `2i`, `2w + 1`,
   `2i - 1`. On the component `tensorCoord j z` of a joint eigenvector `z` with the eigenvalues `x`, `y` this weight is
   the number `2(x - k_j) - (y - c_j)`, where `k_j` is the weight `flowBlockWeight g ρ j` and `c_j = ∑_a wt_j(a)`. The
   weight spaces of a positive weight in finitely many letters are finite dimensional (`Weight.finite_wtSpace`), and a
   tensor is determined by its finitely many components.
3. `absorptionMap_towerDiv_eigen`. The words of letters preserve the joint eigenvectors of `flowLineEnergy` and
   `chargeExt` (`exists_eigen_negWordOp`). The energy `E_T` of `T(V)` multiplies `e^{-(K+1)} w` by the energy of `w`
   plus `∑_j (K_j + 1)(α - m_j)` (`negEnergy_towerDiv_eigen`, from `towerOp_towerDiv`), and `Θ` transforms `E_T` into
   `E + c₀'` (`absorptionMap_energy`). On `V` the sum of the zero modes `Ê_aa₍₀₎` of the diagonal currents is the
   charge plus the constants of the flow (`sum_act_zero_diag`), and its commutator with an inverted letter `e_j` is
   `-e_j` (`sum_adOp_towerE_act_zero`). So by the Ore formula with two terms (`act_towerDiv_of_ad_ad`) and
   `e^{-(K+1+δ_j)} e_j = e^{-(K+1)}` it multiplies `e^{-(K+1)} w` by the charge of `w` plus the constants, minus
   `∑_j (K_j + 1)` (`sum_act_zero_towerDiv`). `Θ` transforms the zero modes into `lineOp` (`absorptionMap_act_zero`).
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open scoped TensorProduct

/-! ### Unitriangular families of joint eigenvectors -/

section Triangular

variable {K : Type*} [Field K]

/-- **A combination of eigenvectors that is an eigenvector.** Let `b` be linearly independent, and let every `b j` be
an eigenvector of `F` with the eigenvalue `eF j`. If the combination `∑_j l_j b j` is an eigenvector of `F` with the
eigenvalue `z`, then `eF j = z` for every `j` with `l_j ≠ 0`. -/
theorem eigenvalue_eq_of_mem_support {T M : Type*} [AddCommGroup T] [Module K T] {b : M → T}
    (hb : LinearIndependent K b) {F : Module.End K T} {eF : M → K} (hF : ∀ j, F (b j) = eF j • b j)
    {l : M →₀ K} {z : K} (hz : F (Finsupp.linearCombination K b l) = z • Finsupp.linearCombination K b l) :
    ∀ j ∈ l.support, eF j = z := by
  classical
  have e1 : F (Finsupp.linearCombination K b l) = ∑ j ∈ l.support, (eF j * l j) • b j := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, hF, smul_smul, mul_comm]
  have e2 : z • Finsupp.linearCombination K b l = ∑ j ∈ l.support, (z * l j) • b j := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_smul _ _ _
  -- `∑_j (eF j - z) l_j b j = 0`, so every coefficient vanishes
  have h0 : ∑ j ∈ l.support, ((eF j - z) * l j) • b j = 0 := by
    simp only [sub_mul, sub_smul, Finset.sum_sub_distrib, ← e1, ← e2, hz, sub_self]
  intro j hj
  rcases mul_eq_zero.mp (linearIndependent_iff'.mp hb l.support _ h0 j hj) with h | h
  · exact sub_eq_zero.mp h
  · exact absurd h (Finsupp.mem_support_iff.mp hj)

/-- **The leading term of a joint eigenvector.** Let `b` be linearly independent, with joint eigenvectors `b j` of `E`
and `C` with the eigenvalues `eE j`, `eC j`. Let `u ≠ 0`, and let `s` be a combination of vectors `b j` with indices in
a set `L` that does not contain `j₀`. If `u b j₀ + s` is a joint eigenvector with the eigenvalues `x`, `y`, then these
are the eigenvalues of `b j₀`, and `s` is a combination of the vectors `b j`, `j ∈ L`, with the eigenvalues of
`b j₀`. -/
theorem mem_span_fiber_of_eigen {T M : Type*} [AddCommGroup T] [Module K T] {b : M → T}
    (hb : LinearIndependent K b) {E C : Module.End K T} {eE eC : M → K}
    (hbe : ∀ j, E (b j) = eE j • b j ∧ C (b j) = eC j • b j) {L : Set M} {j₀ : M} (hj₀ : j₀ ∉ L)
    {u : K} (hu : u ≠ 0) {s : T} (hs : s ∈ Submodule.span K (b '' L)) {x y : K}
    (hE : E (u • b j₀ + s) = x • (u • b j₀ + s)) (hC : C (u • b j₀ + s) = y • (u • b j₀ + s)) :
    eE j₀ = x ∧ eC j₀ = y ∧ s ∈ Submodule.span K (b '' (L ∩ {j | eE j = eE j₀ ∧ eC j = eC j₀})) := by
  classical
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination K).mp hs
  have hl0 : l j₀ = 0 := Finsupp.notMem_support_iff.mp fun h => hj₀ (hl h)
  have e : u • b j₀ + Finsupp.linearCombination K b l =
      Finsupp.linearCombination K b (Finsupp.single j₀ u + l) := by
    rw [map_add, Finsupp.linearCombination_single]
  rw [e] at hE hC
  have hE' := eigenvalue_eq_of_mem_support hb (fun j => (hbe j).1) hE
  have hC' := eigenvalue_eq_of_mem_support hb (fun j => (hbe j).2) hC
  -- the coefficient of `b j₀` is `u`, and the other coefficients are those of `s`
  have h₀ : j₀ ∈ (Finsupp.single j₀ u + l).support := by
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same, hl0, add_zero]
    exact hu
  have hsupp : ∀ j ∈ l.support, j ∈ (Finsupp.single j₀ u + l).support := fun j hj => by
    have hne : j ≠ j₀ := fun h => hj₀ (h ▸ hl hj)
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne hne, zero_add]
    exact Finsupp.mem_support_iff.mp hj
  refine ⟨hE' j₀ h₀, hC' j₀ h₀, (Finsupp.mem_span_image_iff_linearCombination K).mpr ⟨l, fun j hj => ?_, rfl⟩⟩
  exact ⟨hl hj, (hE' j (hsupp j hj)).trans (hE' j₀ h₀).symm, (hC' j (hsupp j hj)).trans (hC' j₀ h₀).symm⟩

/-- **A joint eigenspace contains finitely many vectors of a linearly independent family**, if the joint eigenspaces
in the span of the family are finite dimensional: for given eigenvalues `x`, `y` there are finitely many indices `j`
with `eE j = x` and `eC j = y`. -/
theorem finite_setOf_eigenvalues_eq {T M : Type*} [AddCommGroup T] [Module K T] {b : M → T}
    (hb : LinearIndependent K b) {E C : Module.End K T} {eE eC : M → K}
    (hbe : ∀ j, E (b j) = eE j • b j ∧ C (b j) = eC j • b j)
    (hfd : ∀ x y : K, Module.Finite K ↥(Submodule.span K (Set.range b) ⊓ LinearMap.eqLocus E (x • LinearMap.id) ⊓
      LinearMap.eqLocus C (y • LinearMap.id))) (x y : K) :
    {j | eE j = x ∧ eC j = y}.Finite := by
  set N := Submodule.span K (Set.range b) ⊓ LinearMap.eqLocus E (x • LinearMap.id) ⊓
    LinearMap.eqLocus C (y • LinearMap.id)
  have : Module.Finite K N := hfd x y
  have : IsNoetherian K N := isNoetherian_of_isNoetherianRing_of_finite K N
  have hmem : ∀ j : {j | eE j = x ∧ eC j = y}, b j ∈ N := fun j => by
    refine ⟨⟨Submodule.subset_span ⟨j, rfl⟩, LinearMap.mem_eqLocus.mpr ?_⟩, LinearMap.mem_eqLocus.mpr ?_⟩
    · rw [LinearMap.smul_apply, LinearMap.id_apply, (hbe j).1, j.2.1]
    · rw [LinearMap.smul_apply, LinearMap.id_apply, (hbe j).2, j.2.2]
  have hli : LinearIndependent K fun j : {j | eE j = x ∧ eC j = y} => (⟨b j, hmem j⟩ : N) :=
    LinearIndependent.of_comp N.subtype (hb.comp _ Subtype.val_injective)
  exact Set.finite_coe_iff.mp hli.finite_of_isNoetherian

/-- **A family that is unitriangular against a basis of joint eigenvectors is a basis of the same space.** Let `b` be a
linearly independent family of joint eigenvectors of two operators `E`, `C`, with the eigenvalues `eE j`, `eC j`, and
let the joint eigenspaces of `E` and `C` in the span of `b` be finite dimensional. Let `w i` be joint eigenvectors of
`E` and `C`, `σ` a bijection from the indices of `w` to the indices of `b`, `r` an integer rank on the indices of `b`
and `u i` nonzero numbers, such that `w i - u i b(σ i)` is a combination of the vectors `b j` with `r j < r(σ i)`.
Then `w` is linearly independent, and it spans the span of `b`. -/
theorem linearIndependent_of_leading {T ι M : Type*} [AddCommMonoid T] [Module K T] {b : M → T}
    (hb : LinearIndependent K b) {E C : Module.End K T} {eE eC : M → K}
    (hbe : ∀ j, E (b j) = eE j • b j ∧ C (b j) = eC j • b j)
    (hfd : ∀ x y : K, Module.Finite K ↥(Submodule.span K (Set.range b) ⊓ LinearMap.eqLocus E (x • LinearMap.id) ⊓
      LinearMap.eqLocus C (y • LinearMap.id)))
    {w : ι → T} (hwe : ∀ i, ∃ x y : K, E (w i) = x • w i ∧ C (w i) = y • w i)
    (r : M → ℤ) (σ : ι ≃ M) (u : ι → K) (hu : ∀ i, u i ≠ 0)
    (hw : ∀ i, ∃ s ∈ Submodule.span K (b '' {j | r j < r (σ i)}), w i = u i • b (σ i) + s) :
    LinearIndependent K w ∧ Submodule.span K (Set.range w) = Submodule.span K (Set.range b) := by
  -- a module over a field is an additive group
  let _ : AddCommGroup T := Module.addCommMonoidToAddCommGroup K
  -- the fiber of an index: the indices with the same eigenvalues; it is finite
  set F : M → Set M := fun j => {j' | eE j' = eE j ∧ eC j' = eC j} with hF
  have hFfin : ∀ j, (F j).Finite := fun j => finite_setOf_eigenvalues_eq hb hbe hfd (eE j) (eC j)
  -- the expansion of `w i` stays in the fiber of `σ i`
  have hw' : ∀ i, ∃ s ∈ Submodule.span K (b '' ({j | r j < r (σ i)} ∩ F (σ i))), w i = u i • b (σ i) + s := by
    intro i
    obtain ⟨s, hs, he⟩ := hw i
    obtain ⟨x, y, hE, hC⟩ := hwe i
    rw [he] at hE hC
    exact ⟨s, (mem_span_fiber_of_eigen hb hbe (lt_irrefl (r (σ i))) (hu i) hs hE hC).2.2, he⟩
  -- the degree: the number of the indices of the fiber of smaller rank
  let deg : M → ℕ := fun j => {j' | j' ∈ F j ∧ r j' < r j}.ncard
  have hdeg : ∀ j, ∀ j' ∈ {j' | r j' < r j} ∩ F j, deg j' < deg j := by
    rintro j j' ⟨hr, hj'⟩
    have hFj : F j' = F j := by
      ext j''
      simp only [hF, Set.mem_ofPred_eq, hj'.1, hj'.2]
    refine Set.ncard_lt_ncard ⟨fun j'' hj'' => ⟨hFj ▸ hj''.1, hj''.2.trans hr⟩, fun h => ?_⟩
      ((hFfin j).subset fun j'' hj'' => hj''.1)
    exact lt_irrefl _ (h ⟨hj', hr⟩).2
  -- the normalized vectors `u⁻¹ w` are unitriangular against `b`
  let w' : M → T := fun j => (u (σ.symm j))⁻¹ • w (σ.symm j)
  have hw'b : ∀ j, w' j - b j ∈ Submodule.span K (b '' {j' | deg j' < deg j}) := fun j => by
    obtain ⟨s, hs, he⟩ := hw' (σ.symm j)
    rw [σ.apply_symm_apply] at hs he
    have e : w' j - b j = (u (σ.symm j))⁻¹ • s := by
      simp only [w', he, smul_add, smul_smul, inv_mul_cancel₀ (hu _), one_smul, add_sub_cancel_left]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.span_mono (Set.image_mono fun j' hj' => hdeg j j' hj') hs)
  have hli' := Twisting.linearIndependent_of_unitriangular deg hb hw'b
  have hww : ∀ i, w i = u i • w' (σ i) := fun i => by
    simp only [w', σ.symm_apply_apply, smul_smul, mul_inv_cancel₀ (hu i), one_smul]
  refine ⟨?_, le_antisymm ?_ ?_⟩
  · have h := (hli'.comp σ σ.injective).units_smul fun i => Units.mk0 (u i) (hu i)
    convert h using 1
    funext i
    rw [Pi.smul_apply', Units.smul_def, Units.val_mk0, Function.comp_apply, hww]
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨s, hs, he⟩ := hw i
    rw [he]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ i, rfl⟩))
      (Submodule.span_mono (Set.image_subset_range _ _) hs)
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine Submodule.span_le.mpr ?_ (Twisting.mem_span_of_unitriangular deg hw'b j)
    rintro _ ⟨j', -, rfl⟩
    exact Submodule.smul_mem (Submodule.span K (Set.range w)) _
      (Submodule.subset_span (Set.mem_range_self (σ.symm j')))

end Triangular

/-! ### The joint eigenspaces of `ρ ⊗ F` -/

section Weight

variable (K : Type u) [Field K] [Algebra ℚ K] {I : Type} [Fintype I] [DecidableEq I] (n : ℕ) (p : I → Parity)

/-- **A positive weight of the letters**: twice the degree `dualTargetDeg` minus the charge. The letters `t_s₍ₘ₎` have
the weight `-2m`, and the letters `x_a₍ₘ₎`, `y_a₍ₘ₎` the weight `-2m - 1`; for the modes `m < 0` all of them are
positive. In the units of the structure `Weight`: the scale `2`, the weight `2` of `t_s` and the weight `1` of `x_a`,
`y_a`. -/
def absorptionWeight : Weight (commOPE K (linePar n p)) where
  scale := 2
  wt := Sum.elim (fun _ => 2) (Sum.elim (fun _ => 1) fun _ => 1)
  lin _ _ _ h := absurd h (Finset.notMem_empty _)
  simple _ _ _ := rfl
  double _ _ _ := rfl

/-- **The energy of the positive weight** is twice the degree operator of the degrees `dualTargetDeg` minus the
operator `∑_a E_aa`, which counts the letters `y` minus the letters `x`. -/
theorem absorptionWeight_energy (v : LineFree K n p) :
    (absorptionWeight K n p).energy v =
      (2 : K) • degOp (commOPE_isDegree (dualTargetDeg I n)) v - ∑ a, lineDer K n p (a, a) v := by
  set w := absorptionWeight K n p
  have e : (2 : K) • degOp (commOPE_isDegree (dualTargetDeg I n)) v - ∑ a, lineDer K n p (a, a) v =
      ((2 : K) • degOp (commOPE_isDegree (dualTargetDeg I n)) - ∑ a, lineDer K n p (a, a) :
        Module.End K (LineFree K n p)) v := by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply]
  rw [e]
  refine Voa.linearMap_ext (f := w.energy)
    (g := ((2 : K) • degOp (commOPE_isDegree (dualTargetDeg I n)) - ∑ a, lineDer K n p (a, a) :
      Module.End K (LineFree K n p))) ?_ (fun g m v _ hv => ?_) v
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply, Weight.energy_vac, degOp_vac,
      lineDer_vac, smul_zero, Finset.sum_const_zero, sub_zero]
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply] at hv ⊢
    rw [w.energy_op, hv, degOp_op]
    have h1 : ∀ a : I, lineDer K n p (a, a) (Voa.op _ g m v) = Voa.op _ g m (lineDer K n p (a, a) v) +
        Finsupp.linearCombination K (fun c => Voa.op _ c m v) (lineAct K n p (a, a) g) := fun a => by
      rw [lineDer_op, Parity.add_self, Parity.koszulSign_even_left, one_smul]
    -- the charge of the letter: `0` for `t`, `-1` for `x`, `1` for `y`
    have h2 : ∑ a, Finsupp.linearCombination K (fun c => Voa.op (commOPE K (linePar n p)) c m v)
        (lineAct K n p (a, a) g) = ((2 * dualTargetDeg I n g m - w.deg g m : ℤ) : K) • Voa.op _ g m v := by
      rcases g with k | c | c
      · have e : 2 * dualTargetDeg I n (.inl k) m - w.deg (.inl k) m = 0 := by
          change 2 * -m - (((2 : ℕ) : ℤ) - (2 : ℕ) * (m + 1)) = 0
          push_cast; ring
        rw [e, Int.cast_zero, zero_smul]
        exact Finset.sum_eq_zero fun a _ => map_zero _
      · have e : 2 * dualTargetDeg I n (.inr (.inl c)) m - w.deg (.inr (.inl c)) m = -1 := by
          change 2 * (-m - 1) - (((1 : ℕ) : ℤ) - (2 : ℕ) * (m + 1)) = -1
          push_cast; ring
        rw [e, Finset.sum_eq_single c]
        · change Finsupp.linearCombination K _ (if c = c then _ else (0 : (Fin n ⊕ (I ⊕ I)) →₀ K)) = _
          rw [ite_eq_left rfl, Parity.add_self, Parity.koszulSign_even_left, map_smul, Finsupp.linearCombination_single]
          push_cast
          module
        · intro a _ ha
          change Finsupp.linearCombination K _ (if a = c then _ else (0 : (Fin n ⊕ (I ⊕ I)) →₀ K)) = _
          rw [ite_eq_right ha, map_zero]
        · exact fun h => absurd (Finset.mem_univ c) h
      · have e : 2 * dualTargetDeg I n (.inr (.inr c)) m - w.deg (.inr (.inr c)) m = 1 := by
          change 2 * -m - (((1 : ℕ) : ℤ) - (2 : ℕ) * (m + 1)) = 1
          push_cast; ring
        rw [e, Finset.sum_eq_single c]
        · change Finsupp.linearCombination K _ (if c = c then _ else (0 : (Fin n ⊕ (I ⊕ I)) →₀ K)) = _
          rw [ite_eq_left rfl, Finsupp.linearCombination_single]
          push_cast
          rfl
        · intro a _ ha
          change Finsupp.linearCombination K _ (if a = c then _ else (0 : (Fin n ⊕ (I ⊕ I)) →₀ K)) = _
          rw [ite_eq_right ha, map_zero]
        · exact fun h => absurd (Finset.mem_univ c) h
    simp only [h1, Finset.sum_add_distrib, h2, map_sub, map_smul, map_sum]
    push_cast
    module

end Weight

variable {K : Type u} [Field K] [Algebra ℚ K] {I J : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {q : Fin n}

omit [Algebra ℚ K] [Fintype I] [DecidableEq I] in
/-- A tensor of `(J →₀ K) ⊗ F` is determined by its components. -/
private theorem eq_of_tensorCoord {F : Type*} [AddCommGroup F] [Module K F] {z z' : (J →₀ K) ⊗[K] F}
    (h : ∀ i, tensorCoord i z = tensorCoord i z') : z = z' := by
  classical
  refine (TensorProduct.finsuppScalarLeft K F J).injective (Finsupp.ext fun i => ?_)
  rw [TensorProduct.finsuppScalarLeft_apply, TensorProduct.finsuppScalarLeft_apply]
  exact h i

section Eigen

variable (g : Fin n → ℕ) (ρ : GlRep K (rowParity (n := n) p) J)

/-- **The joint eigenspaces of the energy and the charge in `ρ ⊗ F` are finite dimensional**, where `F` consists of the
polynomials in the letters `biModes` of the two-sided table with `k = 0`, the energy is `modeEnergy` for the weights
`dualTargetDeg` of the letters and `flowBlockWeight g ρ` of the basis of `ρ`, and the charge is `lineCharge`, the sum
`∑_{a ∈ I} lineOp (a, a)`. -/
theorem finite_absorptionEigen [Finite J] (x y : K) :
    Module.Finite K ↥(tensorIn (J →₀ K) (letterSpan (commOPE K (linePar n p))
        (biModes (k := 0) I g (rightFlow (flowDiagram g) n 0))) ⊓
      LinearMap.eqLocus (modeEnergy n p (dualTargetDeg I n) (flowBlockWeight g ρ)) (x • LinearMap.id) ⊓
      LinearMap.eqLocus (lineCharge n (innerRep ρ)) (y • LinearMap.id)) := by
  have : CharZero K := algebraRat.charZero K
  set N := tensorIn (J →₀ K) (letterSpan (commOPE K (linePar n p))
        (biModes (k := 0) I g (rightFlow (flowDiagram g) n 0))) ⊓
      LinearMap.eqLocus (modeEnergy n p (dualTargetDeg I n) (flowBlockWeight g ρ)) (x • LinearMap.id) ⊓
      LinearMap.eqLocus (lineCharge n (innerRep ρ)) (y • LinearMap.id)
  set w := absorptionWeight K n p
  -- the components of a joint eigenvector are eigenvectors of the energy of the positive weight
  let e : J → K := fun i => 2 * (x - flowBlockWeight g ρ i) - (y - ∑ a, ((innerRep ρ).wt i a : K))
  have h1 : ∀ z ∈ N, ∀ i, tensorCoord i z ∈ Module.End.eigenspace w.energy (e i) := fun z hz i => by
    obtain ⟨⟨-, hE⟩, hC⟩ := hz
    have hE' := congrArg (tensorCoord i) (LinearMap.mem_eqLocus.mp hE)
    have hC' := congrArg (tensorCoord i) (LinearMap.mem_eqLocus.mp hC)
    rw [tensorCoord_modeEnergy, LinearMap.smul_apply, LinearMap.id_apply, map_smul] at hE'
    rw [lineCharge, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, LinearMap.id_apply, map_smul] at hC'
    simp only [tensorCoord_lineOp_diag, Finset.sum_add_distrib, ← Finset.sum_smul] at hC'
    rw [Module.End.mem_eigenspace_iff, absorptionWeight_energy, eq_sub_of_add_eq' hE', eq_sub_of_add_eq' hC']
    simp only [e]
    module
  -- the weight spaces of a positive weight are finite dimensional
  have h2 : ∀ i, Module.Finite K (Module.End.eigenspace w.energy (e i)) := fun i => by
    by_cases h : ∃ m : ℕ, (m : K) = e i
    · obtain ⟨m, hm⟩ := h
      rw [← hm]
      refine w.finite_wtSpace ?_ Nat.two_pos m
      rintro (a | a | a)
      · exact Nat.two_pos
      · exact Nat.one_pos
      · exact Nat.one_pos
    · rw [w.eigenspace_eq_bot fun m hm => h ⟨m, hm⟩]
      infer_instance
  let f : N →ₗ[K] ∀ i, Module.End.eigenspace w.energy (e i) :=
    LinearMap.pi fun i => LinearMap.codRestrict _ (tensorCoord i ∘ₗ N.subtype) fun z => h1 z.1 z.2 i
  exact Module.Finite.of_injective f fun z z' h => Subtype.ext (eq_of_tensorCoord fun i =>
    congrArg Subtype.val (congrFun h i))

end Eigen

/-! ### Joint eigenvectors of `T(V)` -/

section Words

variable (Ψ : K) (g : Fin n → ℕ) (ρ : GlRep K (rowParity (n := n) p) J)

/-- **The words of letters preserve the joint eigenvectors** of the energy `flowLineEnergy` and of the charge
`chargeExt` of the affine algebra of `𝔭` with the letters: every letter shifts both eigenvalues by integers. -/
theorem exists_eigen_negWordOp (a : List (Neg I q × ℤ)) {y : NegExt q Ψ ρ}
    (hy₁ : ∃ d : K, flowLineEnergy q g Ψ ρ y = d • y) (hy₂ : ∃ d : K, chargeExt q Ψ ρ y = d • y) :
    (∃ d : K, flowLineEnergy q g Ψ ρ (negWordOp q Ψ ρ a y) = d • negWordOp q Ψ ρ a y) ∧
      ∃ d : K, chargeExt q Ψ ρ (negWordOp q Ψ ρ a y) = d • negWordOp q Ψ ρ a y := by
  induction a with
  | nil => exact ⟨hy₁, hy₂⟩
  | cons x a ih =>
    obtain ⟨⟨d₁, h₁⟩, ⟨d₂, h₂⟩⟩ := ih
    rw [negWordOp_cons_eq_mul, mul_apply_eq_comp]
    refine ⟨⟨(flowLineDeg q g ρ (.inl x.1) x.2 : K) + d₁, ?_⟩, ⟨(letterCharge K q ρ (.inl x.1) : K) + d₂, ?_⟩⟩
    · rw [flowLineEnergy_op, h₁, map_smul, add_smul, add_comm]
    · rw [chargeExt_op, h₂, map_smul, add_smul, add_comm]

end Words

section Tower

variable (hq : (q : ℕ) = 0) (Ψ : K) (g : Fin n → ℕ) (ρ : GlRep K (rowParity (n := n) p) J)

/-- **The energy `E_T` of `T(V)` on the vectors `e^{-k} w`** for an eigenvector `w` of the energy `flowLineEnergy`
with the eigenvalue `d`: the eigenvalue is `d + ∑_j k_j P_j`, where `P_j = α - m_j` is the flowed mode of the inverted
letter `e_j`. -/
theorem negEnergy_towerDiv_eigen (k : Fin (negTwistData (p := p) q Ψ g).length → ℕ) {w : NegExt q Ψ ρ} {d : K}
    (hw : flowLineEnergy q g Ψ ρ w = d • w) :
    negEnergy hq Ψ g ρ (Twisting.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ) k w) =
      (d - ∑ j, (k j : K) * -((((negTwistData (p := p) q Ψ g).get j).P : ℤ) : K)) •
        Twisting.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ) k w := by
  have hE := Twisting.towerOp_towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ) (flowLineEnergy q g Ψ ρ)
    (fun D => -(D.P : K)) (fun _ hD => flowLineEnergy_mul_negTwistDatum g Ψ ρ hq hD) k w
  change negEnergy hq Ψ g ρ (Twisting.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ) k w) =
    Twisting.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ) k (flowLineEnergy q g Ψ ρ w) -
      (∑ j, (k j : K) * -((((negTwistData (p := p) q Ψ g).get j).P : ℤ) : K)) •
        Twisting.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ) k w at hE
  have h3 : Twisting.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ) k (flowLineEnergy q g Ψ ρ w) =
      d • Twisting.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ) k w := by
    rw [hw]
    exact Twisting.towerDiv_smul (negTwistData q Ψ g) (negBundled q g Ψ ρ) k d w
  rw [hE, h3, sub_smul]

/-- **The sum of the zero modes of the diagonal currents on `V`**: `∑_a Ê_aa₍₀₎` acts as the charge `chargeExt` plus
the sum of the constants `α (-1)^{|a|}` of the flow. -/
theorem sum_act_zero_diag (w : NegExt q Ψ ρ) :
    ∑ a : I, (negBundled q g Ψ ρ).mod.act 0 (innerCurr p q Ψ (a, a)) w =
      chargeExt q Ψ ρ w + (∑ a : I, flowConst K p q g (a, a)) • w := by
  change ∑ a : I, (flowAct q g Ψ ρ).act 0 (innerCurr p q Ψ (a, a)) w = _
  simp only [flowAct_zero_innerCurr, Finset.sum_add_distrib, Finset.sum_smul]
  congr 1
  rw [chargeExt, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [negIncl_neg q Ψ ρ (r := .inr a) (s := .inr a) (sub_self _).le, Voa.prod_gen]

include hq in
/-- **The commutator of an inverted letter with the sum of the zero modes of the diagonal currents** is `-e_j`:
`[e_j, ∑_a Ê_aa₍₀₎] = -e_j` on `V`, since `[e_j, Ê_ab₍₀₎] = -δ_{b u_j} Ê_{a,r₀}₍P_j₎` and `e_j = Ê_{u_j,r₀}₍P_j₎`. -/
theorem sum_adOp_towerE_act_zero (j : Fin (negTwistData (p := p) q Ψ g).length) (v : (negBundled q g Ψ ρ).carrier) :
    ∑ a : I, Twisting.adOp (Twisting.towerE (negTwistData q Ψ g) (negBundled q g Ψ ρ) j)
        ((negBundled q g Ψ ρ).mod.act 0 (innerCurr p q Ψ (a, a))) v =
      -Twisting.towerE (negTwistData q Ψ g) (negBundled q g Ψ ρ) j v := by
  simp only [adOp_towerE_act_zero hq, LinearMap.neg_apply, Finset.sum_neg_distrib]
  congr 1
  rw [Finset.sum_eq_single (twistPair hq Ψ (negCast hq Ψ g j)).1.1 (fun a _ ha => by
    rw [ite_eq_right ha, map_zero, LinearMap.zero_apply]) (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl,
    Twisting.towerE]
  congr 2
  rw [negTwistData_get hq Ψ g j]
  rfl

include hq in
/-- **A denominator with a raised exponent absorbs the inverted letter**: `e^{-(k+1+δ_j)}(e_j v) = e^{-(k+1)} v`. -/
theorem towerDiv_succ_add_single_towerE (k : Fin (negTwistData (p := p) q Ψ g).length → ℕ)
    (j : Fin (negTwistData (p := p) q Ψ g).length) (v : (negBundled q g Ψ ρ).carrier) :
    Twisting.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ) (k + 1 + Pi.single j 1)
        (Twisting.towerE (negTwistData q Ψ g) (negBundled q g Ψ ρ) j v) =
      Twisting.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ) (k + 1) v := by
  have h := towerDiv_towerE (negTwistData q Ψ g) (negBundled q g Ψ ρ) (commute_towerE_negTwistData hq Ψ g ρ)
    (k + Pi.single j 1) j v
  rw [ite_eq_right (by simp)] at h
  rw [show k + 1 + Pi.single j 1 = (k + Pi.single j 1) + 1 by abel, h]
  congr 2
  funext i
  simp

include hq in
/-- **The charge of `T(V)` on the vectors `e^{-(k+1)} w`** for an eigenvector `w` of the charge `chargeExt` with the
eigenvalue `d`: the sum of the zero modes of the diagonal currents multiplies `e^{-(k+1)} w` by `d`, plus the
constants of the flow, minus `∑_j (k_j + 1)`. -/
theorem sum_act_zero_towerDiv (k : Fin (negTwistData (p := p) q Ψ g).length → ℕ) {w : NegExt q Ψ ρ} {d : K}
    (hw : chargeExt q Ψ ρ w = d • w) :
    ∑ a : I, (Twisting.twistTower (negTwistData q Ψ g) (negBundled q g Ψ ρ)).mod.act 0 (innerCurr p q Ψ (a, a))
        (Twisting.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ) (k + 1) w) =
      (d + ∑ a : I, flowConst K p q g (a, a) - ∑ j, (((k + 1) j : ℕ) : K)) •
        Twisting.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ) (k + 1) w := by
  have hcomm := commute_towerE_negTwistData hq Ψ g ρ
  -- the Ore formula with two terms, for every diagonal current
  simp only [act_towerDiv_of_ad_ad _ _ hcomm 0 _ (adOp_adOp_act_zero hq Ψ g ρ _) (k + 1) w]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  -- the terms without commutators: the charge and the constants of the flow
  have h1 : ∑ a : I, Twisting.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ) (k + 1)
      ((negBundled q g Ψ ρ).mod.act 0 (innerCurr p q Ψ (a, a)) w) =
      (d + ∑ a : I, flowConst K p q g (a, a)) •
        Twisting.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ) (k + 1) w := by
    simp only [← Twisting.towerDivLin_apply]
    rw [← map_sum, sum_act_zero_diag, hw, ← add_smul]
    exact map_smul _ _ _
  -- the commutator terms: `-e_j`, absorbed by the denominator
  have h2 : ∀ j, ∑ a : I, (((k + 1) j : ℕ) : K) • Twisting.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ)
      (k + 1 + Pi.single j 1) (Twisting.adOp (Twisting.towerE (negTwistData q Ψ g) (negBundled q g Ψ ρ) j)
        ((negBundled q g Ψ ρ).mod.act 0 (innerCurr p q Ψ (a, a))) w) =
      -((((k + 1) j : ℕ) : K) • Twisting.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ) (k + 1) w) := fun j => by
    rw [← Finset.smul_sum, ← smul_neg, ← towerDiv_succ_add_single_towerE hq Ψ g ρ k j w]
    congr 1
    simp only [← Twisting.towerDivLin_apply]
    rw [← map_neg, ← map_sum, sum_adOp_towerE_act_zero hq Ψ g ρ j w]
  rw [h1, Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_neg_distrib, ← Finset.sum_smul, ← sub_eq_add_neg,
    ← sub_smul]

end Tower

section Map

variable (hq : (q : ℕ) = 0) (Ψ : K) (g : Fin n → ℕ) (ρ : GlRep K (rowParity (n := n) p) J)
  (lt : Neg I q × ℤ → Neg I q × ℤ → Prop) [IsStrictTotalOrder (Neg I q × ℤ) lt]
  {γ : Type} [LinearOrder γ] (g₀ : Letter (Neg I q ⊕ J) → γ) (hg₀ : Function.Injective g₀)

/-- **The leading map of `e^{-(K+1)} a y` is a joint eigenvector of the energy and the charge of `ρ ⊗ F`**, for an
order by blocks `g₀`, every exponent `K`, every word `a` of letters and every vector `y` of `V` that is an eigenvector
of the energy `flowLineEnergy` and of the charge `chargeExt`. The energy of `ρ ⊗ F` is `modeEnergy` for the weights
`dualTargetDeg` of the letters, and the charge is `∑_{a ∈ I} lineOp (a, a)`. -/
theorem absorptionMap_towerDiv_eigen (hb : IsBlockOrder (I := I) J q g₀) (hg : IsFlowShape q g)
    (k : Fin (negTwistData (p := p) q Ψ g).length → ℕ) (a : List (Neg I q × ℤ)) {y : NegExt q Ψ ρ}
    (hy₁ : ∃ d : K, flowLineEnergy q g Ψ ρ y = d • y) (hy₂ : ∃ d : K, chargeExt q Ψ ρ y = d • y) :
    ∃ x z : K,
      modeEnergy n p (dualTargetDeg I n) (flowBlockWeight g ρ) (absorptionMap hq Ψ g ρ lt g₀ hg₀
        (Twisting.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ) (k + 1) (negWordOp q Ψ ρ a y))) =
          x • absorptionMap hq Ψ g ρ lt g₀ hg₀
            (Twisting.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ) (k + 1) (negWordOp q Ψ ρ a y)) ∧
      lineCharge n (innerRep ρ) (absorptionMap hq Ψ g ρ lt g₀ hg₀
        (Twisting.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ) (k + 1) (negWordOp q Ψ ρ a y))) =
          z • absorptionMap hq Ψ g ρ lt g₀ hg₀
            (Twisting.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ) (k + 1) (negWordOp q Ψ ρ a y)) := by
  obtain ⟨⟨d₁, h₁⟩, ⟨d₂, h₂⟩⟩ := exists_eigen_negWordOp Ψ g ρ a hy₁ hy₂
  -- the energy: `Θ` transforms `E_T` into the energy of `ρ ⊗ F` plus a constant
  have hE := absorptionMap_energy hq Ψ g ρ lt g₀ hg₀ hb hg
    (Twisting.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ) (k + 1) (negWordOp q Ψ ρ a y))
  rw [negEnergy_towerDiv_eigen hq Ψ g ρ (k + 1) h₁, map_smul] at hE
  -- the charge: `Θ` transforms the zero modes of the currents into `lineOp`
  have hC : lineCharge n (innerRep ρ) (absorptionMap hq Ψ g ρ lt g₀ hg₀
      (Twisting.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ) (k + 1) (negWordOp q Ψ ρ a y))) =
      absorptionMap hq Ψ g ρ lt g₀ hg₀ (∑ b : I,
        (Twisting.twistTower (negTwistData q Ψ g) (negBundled q g Ψ ρ)).mod.act 0 (innerCurr p q Ψ (b, b))
          (Twisting.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ) (k + 1) (negWordOp q Ψ ρ a y))) := by
    rw [lineCharge, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun b _ => (absorptionMap_act_zero hq Ψ g ρ lt g₀ hg₀ hb (b, b) _).symm
  rw [sum_act_zero_towerDiv hq Ψ g ρ k h₂, map_smul] at hC
  -- generic lemmas on `ρ ⊗ F` need their arguments: the instances of `F` are found only from them
  have key : ∀ {X Y : (J →₀ K) ⊗[K] LineFree K n p} {c s : K}, c • Y = X + s • Y → X = (c - s) • Y :=
    fun {X Y c s} h => by rw [sub_smul c s Y, h, add_sub_cancel_right X (s • Y)]
  exact ⟨_, _, key hE, hC⟩

end Map

end W1Infinity.BRST.Hook
