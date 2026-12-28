module

public import W1Infinity.BRST.SpectralFlow.Columns.FlowMiura
public import W1Infinity.BRST.SpectralFlow.Twist.TwistComplexRange
public import W1Infinity.BRST.SpectralFlow.Twist.TwistLowest
public import W1Infinity.BRST.SpectralFlow.Twist.TwistMiura
public import W1Infinity.BRST.SpectralFlow.Twist.TwistWeights

/-!
# The lowest component of a closed vector outside the span of the letters of the twist

Let `q = 0`, `g` a flow with `IsFlowShape q g`, `α = g q`, and `ρ` finite dimensional. `A = closedFlow` is the space of
the closed vectors in the affine algebra `V` of `𝔭` with the letters of `ρ`. `R₊V` (`twistLetterRange`) and `R₊C`
(`twistComplexRange`) are the spans of the images of the letters `e_{u,m}` of the twist in `V` and in the BRST complex.
The degree of a letter `m_j` of `ρ` is `letterCol q ρ j`, the eigenvalue of the zero mode of `∑_r col(r) Ê_rr`;
`columnSpan k` is the Weyl module of the column algebra induced from the letters of the degree `k`. The BRST operator
with the flow is `Q = Q₀ + Q_χ`, where `Q₀ = plainQ` is the BRST operator without the character and `Q_χ`
(`flowCharacterQ`) the part that contains the character.

* `exists_lowest_twistComponent`: **the lowest component outside `R₊V`**, for irrational `Ψ` and `ρ` of contravariant
  type. Let `x ∉ R₊V` be a closed vector and `k` the smallest degree whose component `x_k` in the Weyl module is not in
  `R₊V`. Then `k` is at least the lowest degree `k₀` of the letters, `Q₀ x_k ∈ R₊C`, and `x_k ∈ columnSpan k + R₊V`.
* `weyl_le_iSup_eigenspace_ge`, `exists_finsupp_eigenspace_col`: the Weyl module has no components below the degree
  `k₀`, and its vectors are finite sums of components.
* `add_component_eq_zero`: **the component equation** for the sum of an operator that preserves the degrees and an
  operator that raises them by one.
* `miuraOp_closedFlow`, `miuraOp_letterVec_lowest`: **the operator `D = miuraOp` on the closed vectors** is
  `κ + (2/Ψ) ∑_i Ê'_{i+1,i}₍₁₎`, and on the letters of the lowest degree it is the number `κ`.
* `miuraOp_mem_twistLetterRange`, `flowAct_entC_mem_twistLetterRange`: `D` and the modes of the currents `Ê_{i+1,i}`
  preserve `R₊V`.
* `plainQ_mem_twistComplexRange`, `flowCharacterQ_mem_twistComplexRange`: `Q₀` and `Q_χ` map `R₊V` into `R₊C`.

*Proof of `exists_lowest_twistComponent`.* Let `D = miuraOp`. On the closed vectors `D = κ + (2/Ψ) ∑_i Ê'_{i+1,i}₍₁₎`
(`miuraOp_closedFlow`, from the formula for the conformal vector `two_flowAct_one_representative`); the
second operator raises the degree by one and preserves `R₊V` (`flowAct_entC_mem_twistLetterRange`: the currents
`Ê_{i+1,i}` commute with the letters of the twist). On the letters of the lowest degree, which are closed, `D` is the
number `κ` (`miuraOp_letterVec_lowest`). The component of the degree `k` of the equation for `x`
(`add_component_eq_zero`) gives `D x_k - κ x_k ∈ R₊V`, since `x_{k-1} ∈ R₊V`. The operator `D` preserves `R₊V`
(`miuraOp_mem_twistLetterRange`), so the product of factors of `exists_prod_miuraOp_mem_columnSpan` acts on `x_k` by a
number modulo `R₊V` (`prod_sub_smul_sub_mem`); this number is not zero, since `Ψ` is irrational. So `x_k` lies in
`columnSpan k + R₊V`. In the same way the component of the degree `k` of `Q x = 0` gives `Q₀ x_k = -Q_χ x_{k-1}`, and
`Q_χ` maps `R₊V` into `R₊C` (`flowCharacterQ_mem_twistComplexRange`: `Q` and `Q₀` commute with the letters of the
twist, `flowQ_prod_twistLetter`, `plainQ_mem_twistComplexRange`). Finally the Weyl module has no components below the
degree `k₀` (`weyl_le_iSup_eigenspace_ge`).
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open Module.End (eigenspace mem_eigenspace_iff)
open scoped TensorProduct

variable {K : Type u} [Field K] [Algebra ℚ K] {I I₀ J J₁ J₂ : Type} [Fintype I] [DecidableEq I] [Fintype I₀]
  [DecidableEq I₀] [IsEmpty I₀] {p : I → Parity} {p₀ : I₀ → Parity}

section General

variable {n : ℕ}

/-! ### The degree -/

section Degree

variable {q : Fin n} {Ψ : K} {ρ : GlRep K (rowParity (n := n) p) J}

/-- The modes of the hatted currents do not lower the degree. -/
theorem op_mem_iSup_eigenspace_ge {k₀ : ℤ} (x : Neg I q) (m : ℤ) {v : NegExt q Ψ ρ}
    (hv : v ∈ ⨆ (i : ℤ) (_ : k₀ ≤ i), eigenspace (diagOp (negIncl q Ψ ρ) fun r => ((col q r : ℕ) : K)) (i : K)) :
    Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl x) m v ∈
      ⨆ (i : ℤ) (_ : k₀ ≤ i), eigenspace (diagOp (negIncl q Ψ ρ) fun r => ((col q r : ℕ) : K)) (i : K) := by
  rw [← Voa.prod_gen, gen_inl]
  refine (iSup₂_le fun i hi y hy => ?_ : _ ≤ (⨆ (i : ℤ) (_ : k₀ ≤ i), eigenspace (diagOp (negIncl q Ψ ρ)
    fun r => ((col q r : ℕ) : K)) (i : K)).comap (prod (𝕜 := K) m (negIncl q Ψ ρ (neg p q Ψ x.1.1 x.1.2)))) hv
  refine Submodule.mem_iSup_of_mem (i - deg q x.1) (Submodule.mem_iSup_of_mem (by have := x.2; omega)
    (mem_eigenspace_iff.mpr ?_))
  rw [diagOp_neg, mem_eigenspace_iff.mp hy, map_smul]
  unfold deg
  push_cast
  module

/-- **The Weyl module has degrees at least the lowest degree `k₀` of the letters.** -/
theorem weyl_le_iSup_eigenspace_ge {k₀ : ℤ} (hmin : ∀ j, k₀ ≤ letterCol q ρ j) : weyl (negRep q Ψ ρ) ≤
    ⨆ (i : ℤ) (_ : k₀ ≤ i), eigenspace (diagOp (negIncl q Ψ ρ) fun r => ((col q r : ℕ) : K)) (i : K) :=
  weyl_le _ (fun j => Submodule.mem_iSup_of_mem (letterCol q ρ j) (Submodule.mem_iSup_of_mem (hmin j)
    (letterVec_mem_eigenspace q ρ j))) fun x m _ _ hv => op_mem_iSup_eigenspace_ge x m hv

/-- **The components of the vectors of the Weyl module**: every vector of the Weyl module is a finite sum of
eigenvectors of the degree in the Weyl module. -/
theorem exists_finsupp_eigenspace_col {v : NegExt q Ψ ρ} (hv : v ∈ weyl (negRep q Ψ ρ)) :
    ∃ f : ℤ →₀ NegExt q Ψ ρ, (∀ i : ℤ, f i ∈ weyl (negRep q Ψ ρ) ⊓
      eigenspace (diagOp (negIncl q Ψ ρ) fun r => ((col q r : ℕ) : K)) (i : K)) ∧ (f.sum fun _ y => y) = v := by
  have : CharZero K := algebraRat.charZero K
  set D := diagOp (negIncl q Ψ ρ) fun r => ((col q r : ℕ) : K) with hD
  have hG : ∀ x ∈ weyl (negRep q Ψ ρ), D x ∈ weyl (negRep q Ψ ρ) := fun x hx => by
    rw [hD, diagOp_apply]
    exact sum_mem fun r _ => Submodule.smul_mem _ _ (prod_mem_weyl _ _ 0 hx)
  have hGP : weyl (negRep q Ψ ρ) ≤ ⨆ i : ℤ, weyl (negRep q Ψ ρ) ⊓ eigenspace D (i : K) :=
    Cohomology.le_iSup_inf (D := fun _ : Unit => D) (μ := fun (i : ℤ) _ => (i : K))
      (fun i j h => Int.cast_injective (congrFun h ())) (fun i x hx _ => mem_eigenspace_iff.mp hx)
      iSup_eigenspace_col fun _ x hx => hG x hx
  exact (Submodule.mem_iSup_iff_exists_finsupp _ v).mp (hGP hv)

omit [Algebra ℚ K] in
/-- **The component equation.** Let `A` preserve the degrees and `B` raise them by one, for independent subspaces `P'`
of the target. If `(A + B) v = 0` for a finite sum `v = ∑_i f i` of components `f i ∈ P i`, then
`A (f k) + B (f (k - 1)) = 0` for every `k`. -/
theorem add_component_eq_zero {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {P : ℤ → Submodule K V} {P' : ℤ → Submodule K W} (hP' : iSupIndep P') {A B : V →ₗ[K] W}
    (hA : ∀ i, ∀ x ∈ P i, A x ∈ P' i) (hB : ∀ i, ∀ x ∈ P i, B x ∈ P' (i + 1)) {f : ℤ →₀ V} (hf : ∀ i, f i ∈ P i)
    (h : A (f.sum fun _ x => x) + B (f.sum fun _ x => x) = 0) (k : ℤ) : A (f k) + B (f (k - 1)) = 0 := by
  classical
  set s := f.support ∪ f.support.image (· + 1) ∪ {k}
  have hs1 : f.support ⊆ s := fun i hi => by simp [s, hi]
  have hs2 : f.support.image (· + 1) ⊆ s := fun i hi => by simp only [s, Finset.mem_union]; exact Or.inl (Or.inr hi)
  have hA' : A (f.sum fun _ x => x) = ∑ i ∈ s, A (f i) := by
    rw [Finsupp.sum, map_sum]
    exact Finset.sum_subset hs1 fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi, map_zero]
  have hB' : B (f.sum fun _ x => x) = ∑ i ∈ s, B (f (i - 1)) := by
    rw [Finsupp.sum, map_sum]
    have e : ∑ i ∈ f.support, B (f i) = ∑ i ∈ f.support.image (· + 1), B (f (i - 1)) := by
      rw [Finset.sum_image fun a _ b _ h => by simpa using h]
      simp
    rw [e]
    refine Finset.sum_subset hs2 fun i _ hi => ?_
    have hi' : i - 1 ∉ f.support := fun h => hi (Finset.mem_image.mpr ⟨i - 1, h, by ring⟩)
    rw [Finsupp.notMem_support_iff.mp hi', map_zero]
  have h1 := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero P').mp hP' s (fun i => A (f i) + B (f (i - 1)))
    (fun i _ => add_mem (hA i _ (hf i)) (by simpa using hB (i - 1) _ (hf (i - 1))))
    (by rw [Finset.sum_add_distrib, ← hA', ← hB', h])
  exact h1 k (by simp [s])

end Degree

/-! ### Commutation with the letters of the twist -/

section Commute

variable {q : Fin n} {Ψ : K} {ρ : GlRep K (rowParity (n := n) p) J}

omit [Algebra ℚ K] in
/-- **Two hatted currents with a vanishing bracket and a vanishing form have commuting modes**, if both are even. -/
theorem op_comm_of_bracket_eq_zero {x y : Neg I q} (hx : (negOPE p q Ψ).par x = Parity.even)
    (hlin : glBracket (R := K) (rowParity (n := n) p) x.1 y.1 = 0) (hform : columnForm p q Ψ x.1 y.1 = 0)
    (m k : ℤ) (v : NegExt q Ψ ρ) :
    Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl x) m
      (Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl y) k v) =
    Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl y) k
      (Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl x) m v) := by
  rw [Voa.op_op, extend_lin_inl_inl]
  have h1 : (negOPE p q Ψ).lin x y = 0 := by
    change (glBracket (rowParity (n := n) p) x.1 y.1).subtypeDomain _ = 0
    rw [hlin, Finsupp.subtypeDomain_zero]
  have h2 : ((negOPE p q Ψ).extend (negRep q Ψ ρ)).const (.inl x) (.inl y) m k = 0 := by
    change (if m + k = -1 then (0 : K) else 0) + (if m + k = 0 then (m : K) * columnForm p q Ψ x.1 y.1 else 0) = 0
    rw [hform]
    simp
  have h3 : Parity.koszulSign K (((negOPE p q Ψ).extend (negRep q Ψ ρ)).par (.inl x))
      (((negOPE p q Ψ).extend (negRep q Ψ ρ)).par (.inl y)) = 1 := by
    change Parity.koszulSign K ((negOPE p q Ψ).par x) _ = 1
    rw [hx, Parity.koszulSign_even_left]
  rw [h1, h2, h3, Finsupp.mapDomain_zero, map_zero, one_smul, zero_smul, add_zero, add_zero]

omit [Algebra ℚ K] [Fintype I] in
/-- The bracket of a matrix unit `E_{i+1,i}` of the block with a matrix unit `E_{u,r₀}` vanishes. -/
theorem glBracket_entC_root {i : Fin n} (hi : (i : ℕ) + 1 < n) (hq : (q : ℕ) = 0) (u : I) :
    glBracket (R := K) (rowParity (n := n) p) ((.inl ⟨i + 1, hi⟩ : Row n I), (.inl i : Row n I))
      ((.inr u : Row n I), (.inl q : Row n I)) = 0 := by
  have h1 : (Sum.inl q : Row n I) ≠ Sum.inl ⟨i + 1, hi⟩ := fun h => by
    have := congrArg Fin.val (Sum.inl.inj h)
    simp only at this
    omega
  simp [glBracket, h1]

end Commute

/-! ### The operator `D` on the closed vectors -/

section Miura

variable {q : Fin n} {g : Fin n → ℕ} {Ψ : K} {ρ : GlRep K (rowParity (n := n) p) J} [Finite J]

/-- **The operator `D` on the closed vectors.** Let `q = 0`, `g` a flow with `IsFlowShape`, `Ψ ≠ 0`, the Casimir
operator of `ρ` the number `c` and all basis vectors of `ρ` of the total weight `e`. On the closed vectors
`D v = κ v + (2/Ψ) (∑_i Ê_{i+1,i})'₍₁₎ v` with the number `κ` of `two_act_one_reductionStress`, where the prime denotes
the module with the flow. -/
theorem miuraOp_closedFlow (hq : (q : ℕ) = 0) (hg : IsFlowShape q g) {c : K} {e : ℤ}
    (hc : ∀ v, ρ.casimir v = c • v) (he : ∀ j, ∑ r, ρ.wt j r = e) (h0 : Ψ ≠ 0) {v : NegExt q Ψ ρ}
    (hv : v ∈ closedFlow q g Ψ ρ) :
    miuraOp q g Ψ ρ v = (c * Ψ⁻¹ - ((n : K) - 1) * e - ((n : K) - 1) * ((g q : K) * sdim K p) +
      2 * stressConst p q g Ψ) • v +
        (2 * Ψ⁻¹) • (flowAct q g Ψ ρ).act 1 (∑ i ∈ Finset.range n, entC p q Ψ (i + 1) i) v := by
  obtain ⟨C₀, hC₀⟩ := exists_letterCol_bound q ρ
  have hk : ∀ j, (((C₀ + 2 * letterCol q ρ j).toNat : ℕ) : ℤ) = C₀ + 2 * letterCol q ρ j := fun j =>
    Int.toNat_of_nonneg (hC₀ j)
  -- the formula for the conformal vector on the closed vectors, with the energy of the line weight
  have h4 := two_flowAct_one_representative hg (hookExtWeight q Ψ ρ _ hk) rfl (fun _ => rfl) hc he hk h0 hv
  have h6 := weight_energy_eq_flow g (w := hookExtWeight q Ψ ρ _ hk) rfl (fun _ => rfl) hk hv.1
  have h7 : ∀ a : I, (flowAct q g Ψ ρ).act 0 (neg p q Ψ (.inr a) (.inr a)) v =
      prod (𝕜 := K) 0 ((hookExtCurrents q Ψ ρ).X (a, a)) v + ((g q : K) * sgn K (p a)) • v := fun a => by
    rw [show neg p q Ψ (.inr a) (.inr a) = innerCurr p q Ψ (a, a) from rfl, flowAct_innerCurr,
      ite_eq_left ⟨rfl, rfl⟩]
  have h8 : ∑ a : I, ((g q : K) * sgn K (p a)) • v = ((g q : K) * sdim K p) • v := by
    rw [← Finset.sum_smul, ← Finset.mul_sum, sdim]
  rw [representative_eq_columnStress, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    weylStress_apply, h6, hq] at h4
  have h9 : (flowAct q g Ψ ρ).act 0 (negCharge p q Ψ) v =
      ∑ a, (flowAct q g Ψ ρ).act 0 (neg p q Ψ (.inr a) (.inr a)) v := by
    rw [negCharge, map_sum, LinearMap.sum_apply]
  rw [miuraOp, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, h9, Finset.sum_congr rfl fun a _ => h7 a, Finset.sum_add_distrib, h8]
  push_cast at h4
  linear_combination (norm := module) h4

omit [Finite J] in
/-- **A combination of letters that is annihilated by the matrix units of positive degree is closed**, for every flow
with `IsFlowShape`: the character terms of the BRST operator have nonnegative ghost modes. -/
theorem letterMap_mem_closedFlow_of_pos (hg : IsFlowShape q g) {t : J →₀ K} (ht : ∀ a : Pos I q, ρ.op a.1 t = 0) :
    letterMap (negRep q Ψ ρ) t ∈ closedFlow q g Ψ ρ := by
  obtain ⟨g', k, hg', rfl⟩ := hg.exists_add (p := p)
  rw [closedFlow_add]
  refine ⟨letterMap_mem_weyl _ t, ?_⟩
  change flowQ q g' Ψ ρ (toComplexExt q Ψ ρ (letterMap (negRep q Ψ ρ) t)) = 0
  have h0 : plainQ q Ψ ρ (letterMap (complexRep q Ψ ρ) t) = 0 := (plainQ_letterMap_eq_zero q Ψ ρ).mpr ht
  rw [toComplexExt_letterMap, flowQ, LinearMap.add_apply, h0, zero_add, flowCharacterQ, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [LinearMap.smul_apply]
  by_cases ha : character K a.1 = 0
  · rw [ha, zero_smul]
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (hg'.ghostShift_nonneg ha)
    rw [hm]
    exact (congrArg _ (ghosts_letterMap q Ψ ρ (.inl _) _ _)).trans (smul_zero _)

omit [Finite J] in
/-- **The matrix units of positive degree annihilate the letters of the lowest degree**, since they lower the degree
of the letters. -/
theorem op_pos_single_eq_zero {k₀ : ℤ} (hmin : ∀ j, k₀ ≤ letterCol q ρ j) {j : J} (hj : letterCol q ρ j = k₀)
    (a : Pos I q) : ρ.op a.1 (Finsupp.single j 1) = 0 := by
  have : CharZero K := algebraRat.charZero K
  rw [GlRep.op_single, one_smul]
  ext i
  by_contra h
  have h1 := ρ.wt_eq (a := a.1.1) (b := a.1.2) (show ρ.act (a.1.1, a.1.2) j i ≠ 0 from h)
  have h2 : letterCol q ρ i = letterCol q ρ j - deg q a.1 := by
    rw [letterCol, letterCol, Finset.sum_congr rfl fun t _ => by rw [h1 t]]
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, deg]
    ring
  have := hmin i
  have := a.2
  omega

/-- **The operator `D` on the letters of the lowest degree** is the number `κ` of `miuraOp_closedFlow`: these letters
are closed, and the positive modes of the currents `Ê_{i+1,i}` annihilate them. -/
theorem miuraOp_letterVec_lowest (hq : (q : ℕ) = 0) (hg : IsFlowShape q g) {c : K} {e : ℤ}
    (hc : ∀ v, ρ.casimir v = c • v) (he : ∀ j, ∑ r, ρ.wt j r = e) (h0 : Ψ ≠ 0) {k₀ : ℤ}
    (hmin : ∀ j, k₀ ≤ letterCol q ρ j) {j : J} (hj : letterCol q ρ j = k₀) :
    miuraOp q g Ψ ρ (letterVec (negRep q Ψ ρ) j) = (c * Ψ⁻¹ - ((n : K) - 1) * e -
      ((n : K) - 1) * ((g q : K) * sdim K p) + 2 * stressConst p q g Ψ) • letterVec (negRep q Ψ ρ) j := by
  have hcl : letterVec (negRep q Ψ ρ) j ∈ closedFlow q g Ψ ρ := by
    rw [← letterMap_single]
    exact letterMap_mem_closedFlow_of_pos hg fun a => op_pos_single_eq_zero hmin hj a
  rw [miuraOp_closedFlow hq hg hc he h0 hcl, flowAct_one_entC, Finset.sum_eq_zero fun i _ => ?_, smul_zero,
    add_zero]
  split_ifs with hi
  · have h1 : g i ≤ g ⟨i + 1, hi⟩ := hg.mono (by rw [Fin.le_def]; exact Nat.le_succ _)
    have hd : deg q ((.inl ⟨i + 1, hi⟩, .inl i) : Row n I × Row n I) ≤ 0 := by
      change ((i : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ) ≤ 0
      omega
    rw [show entC p q Ψ (i + 1) i = neg p q Ψ (.inl ⟨i + 1, hi⟩) (.inl i) from dite_eq_left ⟨hi, i.2⟩,
      show (1 : ℤ) + ((g ⟨i + 1, hi⟩ : ℤ) - g i) = ((1 + (g ⟨i + 1, hi⟩ - g i) : ℕ) : ℤ) by omega,
      ← letterMap_single, prod_neg_letterMap q Ψ ρ hd, ite_eq_right (by omega)]
  · rfl

end Miura

/-! ### The operators and the letters of the twist -/

section TwistRange

variable {q : Fin n} (hq : (q : ℕ) = 0) {Ψ : K} {g : Fin n → ℕ} {ρ : GlRep K (rowParity (n := n) p) J}

/-- The letter `e_j = Ê_{u,r₀}(-m)` of the twist is a mode of the current `Ê_{u,r₀}` of the first column. -/
theorem op_twistLetter_eq_prod (j : Fin (twistData p q Ψ hq g).length) (v : NegExt q Ψ ρ) :
    Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (twistLetter hq Ψ j).1) (twistLetter hq Ψ j).2 v =
      prod (𝕜 := K) (twistLetter hq Ψ j).2
        (negIncl q Ψ ρ (neg p q Ψ (.inr (twistPair hq Ψ j).1.1) (.inl q))) v := by
  rw [negIncl_neg q Ψ ρ ((sub_self _).le : deg q ((.inr (twistPair hq Ψ j).1.1 : Row n I),
    (.inl q : Row n I)) ≤ 0), Voa.prod_gen]
  rfl

/-- **`D` preserves the span `R₊V` of the images of the letters of the twist**, since it commutes with the modes of
the currents of the first column. -/
theorem miuraOp_mem_twistLetterRange (h0 : Ψ ≠ 0) {v : NegExt q Ψ ρ}
    (hv : v ∈ twistLetterRange hq Ψ (g := g) ρ) : miuraOp q g Ψ ρ v ∈ twistLetterRange hq Ψ (g := g) ρ := by
  refine Submodule.iSup_induction _ (motive := fun v => miuraOp q g Ψ ρ v ∈ twistLetterRange hq Ψ (g := g) ρ) hv
    ?_ (by rw [map_zero]; exact zero_mem _) fun a b ha hb => by rw [map_add]; exact add_mem ha hb
  rintro j _ ⟨y, rfl⟩
  have hrs : col q ((.inr (twistPair hq Ψ j).1.1 : Row n I)) = col q ((.inl q : Row n I)) := rfl
  rw [op_twistLetter_eq_prod hq j, miuraOp_prod h0 hrs, ← op_twistLetter_eq_prod hq j]
  exact Submodule.mem_iSup_of_mem j (LinearMap.mem_range_self _ _)

/-- **The modes of the currents `Ê_{i+1,i}` preserve `R₊V`**: they commute with the letters of the twist. -/
theorem flowAct_entC_mem_twistLetterRange {v : NegExt q Ψ ρ} (hv : v ∈ twistLetterRange hq Ψ (g := g) ρ) :
    (flowAct q g Ψ ρ).act 1 (∑ i ∈ Finset.range n, entC p q Ψ (i + 1) i) v ∈ twistLetterRange hq Ψ (g := g) ρ := by
  rw [flowAct_one_entC]
  refine sum_mem fun i _ => ?_
  split_ifs with hi
  · have hd : deg q ((.inl ⟨i + 1, hi⟩, .inl i) : Row n I × Row n I) ≤ 0 := by
      change ((i : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ) ≤ 0
      omega
    rw [show entC p q Ψ (i + 1) i = neg p q Ψ (.inl ⟨i + 1, hi⟩) (.inl i) from dite_eq_left ⟨hi, i.2⟩,
      negIncl_neg q Ψ ρ hd, Voa.prod_gen]
    refine Submodule.iSup_induction _ (motive := fun v => Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ))
      (.inl ⟨_, hd⟩) _ v ∈ twistLetterRange hq Ψ (g := g) ρ) hv ?_ (by rw [map_zero]; exact zero_mem _)
      fun a b ha hb => by rw [map_add]; exact add_mem ha hb
    rintro j _ ⟨y, rfl⟩
    have hform : columnForm p q Ψ ((.inl ⟨i + 1, hi⟩ : Row n I), (.inl i : Row n I))
        ((.inr (twistPair hq Ψ j).1.1 : Row n I), (.inl q : Row n I)) = 0 :=
      ite_eq_right fun h => by
        have h1 := h.1
        change ((i : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ) = 0 at h1
        omega
    rw [op_comm_of_bracket_eq_zero (x := ⟨((.inl ⟨i + 1, hi⟩ : Row n I), (.inl i : Row n I)), hd⟩)
      (y := (twistLetter hq Ψ j).1) rfl (glBracket_entC_root hi hq _) hform]
    exact Submodule.mem_iSup_of_mem j (LinearMap.mem_range_self _ _)
  · exact zero_mem _

/-- The image of the letter `e_j` of the twist in the complex: the mode `(-m)` of the image of `Ê_{u,r₀}`. -/
theorem toComplexExt_op_twistLetter (j : Fin (twistData p q Ψ hq g).length) (v : NegExt q Ψ ρ) :
    toComplexExt q Ψ ρ (Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (twistLetter hq Ψ j).1)
      (twistLetter hq Ψ j).2 v) = prod (𝕜 := K) (twistLetter hq Ψ j).2
        (toComplexExt q Ψ ρ (Voa.gen ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (twistLetter hq Ψ j).1)))
          (toComplexExt q Ψ ρ v) := by
  rw [← Voa.prod_gen, VertexAlgHom.map_prod]

/-- **`Q₀` maps `R₊V` into `R₊C`**: it commutes with the modes of the hatted currents of the first column. -/
theorem plainQ_mem_twistComplexRange {v : NegExt q Ψ ρ} (hv : v ∈ twistLetterRange hq Ψ (g := g) ρ) :
    plainQ q Ψ ρ (toComplexExt q Ψ ρ v) ∈ twistComplexRange hq Ψ (g := g) ρ := by
  refine Submodule.iSup_induction _ (motive := fun v => plainQ q Ψ ρ (toComplexExt q Ψ ρ v) ∈
    twistComplexRange hq Ψ (g := g) ρ) hv ?_ (by rw [map_zero, map_zero]; exact zero_mem _)
      fun a b ha hb => by rw [map_add, map_add]; exact add_mem ha hb
  rintro j _ ⟨y, rfl⟩
  have e : toComplexExt q Ψ ρ (Voa.gen ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (twistLetter hq Ψ j).1)) =
      complexIncl q Ψ ρ (toComplex p q Ψ (neg p q Ψ (.inr (twistPair hq Ψ j).1.1) (.inl q))) := by
    rw [gen_inl, toComplexExt_negIncl]
    rfl
  have hrs : col q ((.inr (twistPair hq Ψ j).1.1 : Row n I)) = col q ((.inl q : Row n I)) := rfl
  rw [toComplexExt_op_twistLetter, e, plainQ_prod q Ψ ρ hrs]
  refine Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem j ⟨plainQ q Ψ ρ (toComplexExt q Ψ ρ y), ?_⟩)
  rw [e]

/-- **The modes of the image of a hatted current off the diagonal for the module with the flow** are its shifted modes
in the complex: `Ê_rs` has the charge `f_r - f_s` and no constant. -/
theorem complexFlowAct_toComplex_gen {x : Neg I q} (hx : x.1.1 ≠ x.1.2) (k : ℤ) (w : ComplexExt q Ψ ρ) :
    (complexFlowAct q g Ψ ρ).act k (toComplex p q Ψ (Voa.gen (negOPE p q Ψ) x)) w =
      prod (𝕜 := K) (k + (rowFlow I g x.1.1 - rowFlow I g x.1.2))
        (complexIncl q Ψ ρ (toComplex p q Ψ (Voa.gen (negOPE p q Ψ) x))) w := by
  have h1 : toComplex p q Ψ (Voa.gen _ x) = hookCurr p q Ψ x.1 + (hookGhosts p q Ψ).matrixCurrent
      ((Cohomology.GlSuper.gl K (rowParity (n := n) p)).par x.1)
        (Hatted.posMatrix (Cohomology.GlSuper.gl K (rowParity (n := n) p)) (deg q) x.1) :=
    (hat_hasOPE p q Ψ).lift_gen x
  -- the matrix of `ad E_x` has no diagonal entries, and the current has no constant
  have h2 : ∀ i : Pos I q, Hatted.posMatrix (Cohomology.GlSuper.gl K (rowParity (n := n) p)) (deg q) x.1 i i = 0 :=
    fun i => by
      by_contra h2
      have h3 := Finsupp.mem_support_iff.mpr
        ((Cohomology.GlSuper.glBracket_apply K (rowParity (n := n) p) x.1 i.1 i.1).trans_ne h2)
      rcases mem_support_glBracket h3 with ⟨e, e1⟩ | ⟨e, e1⟩
      · exact hx ((congrArg Prod.fst e1).symm.trans e.symm)
      · exact hx (e.symm.trans (by simpa using congrArg Prod.snd e1))
  have h3 : (complexFlow p q g Ψ).const (.inl x.1) = 0 := ite_eq_right hx
  rw [h1, map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, complexFlowAct_curr,
    complexFlowAct_matrixCurrent q g Ψ ρ _ (R := Hatted.posMatrix (Cohomology.GlSuper.gl K (rowParity (n := n) p))
      (deg q) x.1) (d := rowFlow I g x.1.1 - rowFlow I g x.1.2) (fun i j h => ghostShift_of_ne_zero g h), h3]
  simp only [h2, zero_mul, Finset.sum_const_zero, mul_zero, zero_smul, ite_self, add_zero, sub_zero]

/-- **The BRST operator with the flow commutes with the letters of the twist in the complex**: `Ê_{u,r₀}` is even and
closed, and its mode `(-m)` is a mode of the module with the flow. -/
theorem flowQ_prod_twistLetter (j : Fin (twistData p q Ψ hq g).length) (w : ComplexExt q Ψ ρ) :
    flowQ q g Ψ ρ (prod (𝕜 := K) (twistLetter hq Ψ j).2
      (toComplexExt q Ψ ρ (Voa.gen ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (twistLetter hq Ψ j).1))) w) =
    prod (𝕜 := K) (twistLetter hq Ψ j).2
      (toComplexExt q Ψ ρ (Voa.gen ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (twistLetter hq Ψ j).1)))
        (flowQ q g Ψ ρ w) := by
  set u := (twistPair hq Ψ j).1.1
  have hd : deg q ((.inr u : Row n I), (.inl q : Row n I)) ≤ 0 := (sub_self _).le
  have e1 : toComplexExt q Ψ ρ (Voa.gen ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (twistLetter hq Ψ j).1)) =
      complexIncl q Ψ ρ (toComplex p q Ψ (Voa.gen (negOPE p q Ψ) ⟨((.inr u : Row n I), (.inl q : Row n I)), hd⟩)) := by
    rw [gen_inl, toComplexExt_negIncl, ← neg_eq_gen p q Ψ (z := ((.inr u : Row n I), (.inl q : Row n I))) hd]
    rfl
  -- the mode `(-m)` is the mode `g q - m` of the module with the flow
  have e2 : ∀ w : ComplexExt q Ψ ρ, prod (𝕜 := K) (twistLetter hq Ψ j).2
      (complexIncl q Ψ ρ (toComplex p q Ψ (Voa.gen (negOPE p q Ψ) ⟨((.inr u : Row n I), (.inl q : Row n I)), hd⟩)))
        w = (complexFlowAct q g Ψ ρ).act ((g q : ℤ) - (twistPair hq Ψ j).2)
          (toComplex p q Ψ (Voa.gen (negOPE p q Ψ) ⟨((.inr u : Row n I), (.inl q : Row n I)), hd⟩)) w := fun w => by
    rw [complexFlowAct_toComplex_gen (Sum.inr_ne_inl : (.inr u : Row n I) ≠ .inl q)]
    refine congrArg (fun m => prod (𝕜 := K) m _ w) ?_
    simp only [twistLetter, rowFlow, Sum.elim_inr, Sum.elim_inl]
    omega
  have hb : Voa.gen (negOPE p q Ψ) ⟨((.inr u : Row n I), (.inl q : Row n I)), hd⟩ = rootCurr p q Ψ u :=
    (neg_eq_gen p q Ψ (z := ((.inr u : Row n I), (.inl q : Row n I))) hd).symm
  have hc : prod (𝕜 := K) 0 (hookMatter p q Ψ).q (toComplex p q Ψ (rootCurr p q Ψ u)) = 0 :=
    (mem_hookClosed p q Ψ).mp (rootCurr_mem p q Ψ hq u)
  have hev : proj (𝕜 := K) Parity.even (toComplex p q Ψ (rootCurr p q Ψ u)) = toComplex p q Ψ (rootCurr p q Ψ u) := by
    rw [← VertexAlgHom.map_proj]
    congr 1
    have h4 := neg_homog p q Ψ (.inr u) (.inl q)
    rwa [show rowParity p (.inr u : Row n I) + rowParity p (.inl q : Row n I) = Parity.even by
      change p u + Parity.even = Parity.even
      rw [(twistPair hq Ψ j).1.2]
      rfl] at h4
  have hod : proj (𝕜 := K) Parity.odd (toComplex p q Ψ (rootCurr p q Ψ u)) = 0 :=
    proj_eq_zero_of_homog (by decide) hev
  rw [e1, e2, e2, hb, ← complexFlowAct_brst, ← complexFlowAct_brst,
    (complexFlowAct q g Ψ ρ).odd_zero_act (hookMatter p q Ψ).q_par, hc, hev, hod, sub_zero, map_zero,
    LinearMap.zero_apply, zero_add]

/-- **`Q_χ` maps `R₊V` into `R₊C`**: the BRST operator with the flow and `Q₀` commute with the letters of the twist,
so does their difference `Q_χ`. -/
theorem flowCharacterQ_mem_twistComplexRange {v : NegExt q Ψ ρ} (hv : v ∈ twistLetterRange hq Ψ (g := g) ρ) :
    flowCharacterQ q g Ψ ρ (toComplexExt q Ψ ρ v) ∈ twistComplexRange hq Ψ (g := g) ρ := by
  refine Submodule.iSup_induction _ (motive := fun v => flowCharacterQ q g Ψ ρ (toComplexExt q Ψ ρ v) ∈
    twistComplexRange hq Ψ (g := g) ρ) hv ?_ (by rw [map_zero, map_zero]; exact zero_mem _)
      fun a b ha hb => by rw [map_add, map_add]; exact add_mem ha hb
  rintro j _ ⟨y, rfl⟩
  have e : toComplexExt q Ψ ρ (Voa.gen ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (twistLetter hq Ψ j).1)) =
      complexIncl q Ψ ρ (toComplex p q Ψ (neg p q Ψ (.inr (twistPair hq Ψ j).1.1) (.inl q))) := by
    rw [gen_inl, toComplexExt_negIncl]
    rfl
  have hrs : col q ((.inr (twistPair hq Ψ j).1.1 : Row n I)) = col q ((.inl q : Row n I)) := rfl
  have h1 : plainQ q Ψ ρ (prod (𝕜 := K) (twistLetter hq Ψ j).2
      (toComplexExt q Ψ ρ (Voa.gen ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (twistLetter hq Ψ j).1)))
        (toComplexExt q Ψ ρ y)) = prod (𝕜 := K) (twistLetter hq Ψ j).2
      (toComplexExt q Ψ ρ (Voa.gen ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (twistLetter hq Ψ j).1)))
        (plainQ q Ψ ρ (toComplexExt q Ψ ρ y)) := by
    have hpar : p (twistPair hq Ψ j).1.1 + Parity.even = Parity.even := by rw [(twistPair hq Ψ j).1.2]; rfl
    rw [e, plainQ_prod q Ψ ρ hrs]
    change Parity.koszulSign K Parity.odd (p (twistPair hq Ψ j).1.1 + Parity.even) • _ = _
    rw [hpar, Parity.koszulSign_even_right, one_smul]
  have h2 := flowQ_prod_twistLetter hq j (toComplexExt q Ψ ρ y)
  rw [flowQ, LinearMap.add_apply, LinearMap.add_apply, map_add, h1] at h2
  rw [toComplexExt_op_twistLetter, add_left_cancel h2]
  exact Submodule.mem_iSup_of_mem j (LinearMap.mem_range_self _ _)

end TwistRange

/-! ### The lowest component outside `R₊V` -/

section LowestComponent

variable {q : Fin n} (hq : (q : ℕ) = 0) {Ψ : K} {g : Fin n → ℕ} {ρ : GlRep K (rowParity (n := n) p) J}

omit [Fintype I] [DecidableEq I] [Algebra ℚ K] in
/-- A product of factors `D - a_d` of an operator `D` that preserves a subspace `R` acts on a vector `z` with
`D z ≡ κ z` modulo `R` by the number `∏_d (κ - a_d)`, modulo `R`. -/
theorem prod_sub_smul_sub_mem {V : Type*} [AddCommGroup V] [Module K V] {D : Module.End K V} {R : Submodule K V}
    (hD : ∀ v ∈ R, D v ∈ R) {κ : K} {z : V} (hz : D z - κ • z ∈ R) {ι : Type*} (a : ι → K) :
    ∀ ds : List ι, (ds.map fun d => D - a d • (1 : Module.End K V)).prod z - (ds.map fun d => κ - a d).prod • z ∈ R
  | [] => by simp
  | d :: ds => by
    have ih := prod_sub_smul_sub_mem hD hz a ds
    set w := (ds.map fun d => D - a d • (1 : Module.End K V)).prod z
    set c := (ds.map fun d => κ - a d).prod
    have e : (List.map (fun d => D - a d • (1 : Module.End K V)) (d :: ds)).prod z -
        (List.map (fun d => κ - a d) (d :: ds)).prod • z = (D - a d • (1 : Module.End K V)) (w - c • z) +
          c • (D z - κ • z) := by
      simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
        one_apply_eq_self, map_sub, map_smul, w, c]
      module
    rw [e, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
    exact add_mem (sub_mem (hD _ ih) (R.smul_mem _ ih)) (R.smul_mem _ hz)

variable [Finite J]

/-- **The lowest component of a closed vector outside `R₊V`.** Let `Ψ` be irrational, `q = 0`, `g` a flow with
`IsFlowShape`, `ρ` of contravariant type, `k₀` the lowest degree of the letters, and `x` a closed vector outside the
span `R₊V` of the images of the letters of the twist. Write `x = ∑_i x_i` with components `x_i` of the degree `i` in the
Weyl module, and let `k` be the smallest degree with `x_k ∉ R₊V`. Then `k ≥ k₀`, `Q₀ x_k ∈ R₊C`, and
`x_k ∈ columnSpan k + R₊V`. -/
theorem exists_lowest_twistComponent (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) (hg : IsFlowShape q g) {l : YoungDiagram}
    (hρ : ρ.IsContravariant l) {k₀ : ℤ} (hk₀ : ∃ j, letterCol q ρ j = k₀) (hmin : ∀ j, k₀ ≤ letterCol q ρ j)
    {x : NegExt q Ψ ρ} (hx : x ∈ closedFlow q g Ψ ρ) (hR : x ∉ twistLetterRange hq Ψ (g := g) ρ) :
    ∃ (k : ℤ) (f : ℤ →₀ NegExt q Ψ ρ), (∀ i : ℤ, f i ∈ weyl (negRep q Ψ ρ) ⊓
      eigenspace (diagOp (negIncl q Ψ ρ) fun r => ((col q r : ℕ) : K)) (i : K)) ∧ (f.sum fun _ y => y) = x ∧
      (∀ i < k, f i ∈ twistLetterRange hq Ψ (g := g) ρ) ∧ f k ∉ twistLetterRange hq Ψ (g := g) ρ ∧ k₀ ≤ k ∧
      plainQ q Ψ ρ (toComplexExt q Ψ ρ (f k)) ∈ twistComplexRange hq Ψ (g := g) ρ ∧
      ∃ y ∈ columnSpan q Ψ ρ k, f k - y ∈ twistLetterRange hq Ψ (g := g) ρ := by
  classical
  have : CharZero K := algebraRat.charZero K
  have h0 : Ψ ≠ 0 := fun h => hΨ 0 (by rw [map_zero, h])
  set D := diagOp (negIncl q Ψ ρ) fun r => ((col q r : ℕ) : K) with hD
  set R := twistLetterRange hq Ψ (g := g) ρ
  have hind : iSupIndep fun i : ℤ => eigenspace D (i : K) :=
    (Module.End.eigenspaces_iSupIndep D).comp Int.cast_injective
  obtain ⟨f, hf, hfx⟩ := exists_finsupp_eigenspace_col hx.1
  -- the smallest degree of a component outside `R₊V`
  have hS : (f.support.filter fun i => f i ∉ R).Nonempty := by
    by_contra hS
    refine hR ?_
    rw [← hfx, Finsupp.sum]
    refine sum_mem fun i hi => ?_
    by_contra hi'
    exact hS ⟨i, Finset.mem_filter.mpr ⟨hi, hi'⟩⟩
  set k := (f.support.filter fun i => f i ∉ R).min' hS
  have hk : f k ∉ R := (Finset.mem_filter.mp ((f.support.filter fun i => f i ∉ R).min'_mem hS)).2
  have hlow : ∀ i < k, f i ∈ R := fun i hi => by
    by_contra h
    by_cases hi' : i ∈ f.support
    · exact absurd (Finset.min'_le _ i (Finset.mem_filter.mpr ⟨hi', h⟩)) (not_le.mpr hi)
    · exact h (by rw [Finsupp.notMem_support_iff.mp hi']; exact zero_mem _)
  refine ⟨k, f, hf, hfx, hlow, hk, ?_, ?_, ?_⟩
  · -- `k ≥ k₀`: the Weyl module has no components below the lowest degree of the letters
    by_contra hlt
    refine hk ?_
    have h1 : f k ∈ ⨆ (i : ℤ) (_ : k₀ ≤ i), eigenspace D (i : K) := weyl_le_iSup_eigenspace_ge hmin (hf k).1
    have h2 := (hind.disjoint_biSup (y := {i | k₀ ≤ i}) (x := k) (by simpa using hlt))
    rw [Submodule.disjoint_def] at h2
    rw [h2 _ (hf k).2 (by simpa using h1)]
    exact zero_mem _
  · -- `Q₀ x_k ∈ R₊C`: the component of the degree `k` of `Q x = 0`
    have h1 := add_component_eq_zero (P := fun i : ℤ => weyl (negRep q Ψ ρ) ⊓ eigenspace D (i : K))
      (P' := fun i : ℤ => eigenspace (gradingMode q Ψ ρ) (i : K))
      ((Module.End.eigenspaces_iSupIndep _).comp Int.cast_injective)
      (A := plainQ q Ψ ρ ∘ₗ (toComplexExt q Ψ ρ).toLinearMap)
      (B := flowCharacterQ q g Ψ ρ ∘ₗ (toComplexExt q Ψ ρ).toLinearMap)
      (fun i y hy => mem_eigenspace_iff.mpr ?_) (fun i y hy => mem_eigenspace_iff.mpr ?_) hf ?_ k
    · rw [← eq_neg_iff_add_eq_zero] at h1
      change plainQ q Ψ ρ (toComplexExt q Ψ ρ (f k)) ∈ _
      rw [show plainQ q Ψ ρ (toComplexExt q Ψ ρ (f k)) = _ from h1]
      exact neg_mem (flowCharacterQ_mem_twistComplexRange hq (hlow _ (by omega)))
    · change gradingMode q Ψ ρ (plainQ q Ψ ρ (toComplexExt q Ψ ρ y)) = (i : K) • plainQ q Ψ ρ (toComplexExt q Ψ ρ y)
      rw [gradingMode_plainQ, gradingMode_toComplexExt, ← hD, mem_eigenspace_iff.mp hy.2, map_smul, map_smul]
    · change gradingMode q Ψ ρ (flowCharacterQ q g Ψ ρ (toComplexExt q Ψ ρ y)) =
        ((i + 1 : ℤ) : K) • flowCharacterQ q g Ψ ρ (toComplexExt q Ψ ρ y)
      rw [gradingMode_flowCharacterQ, gradingMode_toComplexExt, ← hD, mem_eigenspace_iff.mp hy.2, map_smul,
        map_smul]
      push_cast
      module
    · rw [hfx]
      exact hx.2
  · -- `x_k ∈ columnSpan k + R₊V`, by the scalar of `D` on the pieces of the filtration
    obtain ⟨c, hcas⟩ := hρ.1.exists_casimir
    obtain ⟨e, he⟩ := hρ.1.exists_sum_wt
    set κ := c * Ψ⁻¹ - ((n : K) - 1) * e - ((n : K) - 1) * ((g q : K) * sdim K p) + 2 * stressConst p q g Ψ
    -- `D x_k ≡ κ x_k` modulo `R₊V`
    have hDk : miuraOp q g Ψ ρ (f k) - κ • f k ∈ R := by
      have h1 := add_component_eq_zero (P := fun i : ℤ => weyl (negRep q Ψ ρ) ⊓ eigenspace D (i : K))
        (P' := fun i : ℤ => eigenspace D (i : K)) hind (A := miuraOp q g Ψ ρ - κ • LinearMap.id)
        (B := -((2 * Ψ⁻¹) • (flowAct q g Ψ ρ).act 1 (∑ i ∈ Finset.range n, entC p q Ψ (i + 1) i)))
        (fun i y hy => ?_) (fun i y hy => ?_) hf ?_ k
      · rw [← eq_neg_iff_add_eq_zero] at h1
        change miuraOp q g Ψ ρ (f k) - κ • f k ∈ R
        rw [show miuraOp q g Ψ ρ (f k) - κ • f k = _ from h1, LinearMap.neg_apply, neg_neg,
          LinearMap.smul_apply]
        exact R.smul_mem _ (flowAct_entC_mem_twistLetterRange hq (hlow _ (by omega)))
      · rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
        exact sub_mem (miuraOp_mem_eigenspace h0 hy.2) (Submodule.smul_mem _ _ hy.2)
      · have h2 := mem_eigenspace_iff.mp hy.2
        refine mem_eigenspace_iff.mpr ?_
        rw [LinearMap.neg_apply, LinearMap.smul_apply, flowAct_one_entC, map_neg, map_smul, map_sum,
          Finset.smul_sum, Finset.smul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with hi
        · rw [show entC p q Ψ (i + 1) i = neg p q Ψ (.inl ⟨i + 1, hi⟩) (.inl i) from dite_eq_left ⟨hi, i.2⟩,
            hD, diagOp_neg, ← hD, h2]
          simp only [col, Sum.elim_inl, id, map_smul, smul_add, neg_add, smul_smul]
          push_cast
          module
        · simp
      · rw [hfx, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.neg_apply,
          LinearMap.smul_apply, miuraOp_closedFlow hq hg hcas he h0 hx]
        abel
    -- the factors of `exists_prod_miuraOp_mem_columnSpan` act on `x_k` by nonzero numbers modulo `R₊V`
    obtain ⟨ds, hds, hP⟩ := exists_prod_miuraOp_mem_columnSpan ρ hΨ hρ hk₀ (c₁ := κ)
      (fun j hj => miuraOp_letterVec_lowest hq hg hcas he h0 hmin hj) (hf k).1 (hf k).2
    set a : ℚ × ℕ → K := fun d => κ + (d.1 : K) * Ψ⁻¹ - 2 * (d.2 : K)
    have h1 := prod_sub_smul_sub_mem (fun v hv => miuraOp_mem_twistLetterRange hq h0 hv) hDk a ds
    have hne : (ds.map fun d => κ - a d).prod ≠ 0 := by
      refine List.prod_ne_zero fun h => ?_
      obtain ⟨d, hd, e1⟩ := List.mem_map.mp h
      have h2 := hds d hd
      refine hΨ ((d.1 : ℚ) / (2 * d.2)) ?_
      have h3 : (d.1 : K) * Ψ⁻¹ = 2 * (d.2 : K) := by
        simp only [a] at e1
        linear_combination -e1
      have h4 : (2 * (d.2 : K)) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast (by omega : d.2 ≠ 0))
      rw [map_div₀, map_mul, map_ofNat, map_natCast, eq_ratCast (algebraMap ℚ K), div_eq_iff h4]
      have h5 : (d.1 : K) = 2 * (d.2 : K) * Ψ := by
        have h6 := congrArg (· * Ψ) h3
        simp only [mul_assoc, inv_mul_cancel₀ h0, mul_one] at h6
        rw [h6, mul_assoc]
      linear_combination h5
    refine ⟨((ds.map fun d => κ - a d).prod)⁻¹ • (ds.map fun d => miuraOp q g Ψ ρ - a d •
      (1 : Module.End K (NegExt q Ψ ρ))).prod (f k), Submodule.smul_mem _ _ hP, ?_⟩
    have e : f k - ((ds.map fun d => κ - a d).prod)⁻¹ • (ds.map fun d => miuraOp q g Ψ ρ - a d •
        (1 : Module.End K (NegExt q Ψ ρ))).prod (f k) = -(((ds.map fun d => κ - a d).prod)⁻¹ •
          ((ds.map fun d => miuraOp q g Ψ ρ - a d • (1 : Module.End K (NegExt q Ψ ρ))).prod (f k) -
            (ds.map fun d => κ - a d).prod • f k)) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hne, one_smul, neg_sub]
    rw [e]
    exact neg_mem (R.smul_mem _ h1)

end LowestComponent

end General

end W1Infinity.BRST.Hook
