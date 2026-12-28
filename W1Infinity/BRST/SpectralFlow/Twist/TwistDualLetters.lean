module

public import W1Infinity.BRST.SpectralFlow.Twist.DualSubstitution

/-!
# Dual letters on the tensor product and their degrees

The substitution of derivatives for the inverted letters acts first on the polynomial algebra of letters
and then on its tensor product with a representation. The commutation formulas on the generators determine
the action on a word by induction. Adding the degrees of the letters in each block gives the degree shift.

* `dualWord_eq_word`, `sum_map_dualList`: each even dual letter occurs with its assigned multiplicity. This gives
  a formula for any additive weight on the even letters. The odd letters form the final block of the word.
* `lineDer_dualSubst`, `lineOp_comp_dualTensor`: **the matrix units and the substitution**: the formula for `E_ab B_K`
  (`lineDer_dualBase` in `DualSubstitution`) extends to the substitution of every polynomial and to `ρ ⊗ F`
  (`dualTensor`), where the letter `y_a₍₋ₘⱼ₎` carries the sign of `E_ab` on `ρ` (`rootTensor`).
* `dualSubst_root`, `dualTensor_root`: the inverted letter `e_j` maps the substitution for `K` to the one for `K - δ_j`,
  and to zero for `K_j = 0`, because `∂/∂x_j` maps `B_K` to `B_{K - δ_j}` (`freeDeriv_dualBase` in `DualSubstitution`).
* `degOp_dualOp`, `degOp_dualSubst`, `degOp_dualBase`, `wordDeg_oddDualWord`: **the degrees**: the substitution maps
  the degree `dualSourceDeg` of the letters (the degrees of `flowFreeDeg` for the flow constant `α`) to the degree
  `dualTargetDeg` (the degrees of `biFreeDeg`), plus the degree `dualBaseDeg` of `B_K`, which is
  `∑_j K_j (α - m_j)` plus `α(α - 1)/2` for every odd index.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open scoped TensorProduct

/-! ### The word of dual letters -/

section DualLetters

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} {n : ℕ} {p : I → Parity}

omit [Algebra ℚ K] in
/-- The power of the multiplication by a letter on a word. -/
theorem op_pow_word (z : (Fin n ⊕ (I ⊕ I)) × ℤ) (L : List ((Fin n ⊕ (I ⊕ I)) × ℤ)) :
    ∀ k : ℕ, (Voa.op (commOPE K (linePar n p)) z.1 z.2 ^ k) (Voa.word (commOPE K (linePar n p)) L) =
      Voa.word (commOPE K (linePar n p)) (List.replicate k z ++ L)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ', mul_apply_eq_comp, op_pow_word z L k, List.replicate_succ, List.cons_append, Voa.word_cons]

variable [Fintype I] (α : ℕ)

variable (p) in
/-- The dual letter `x_j = x_{u_j}₍ₘⱼ₋α₋₁₎` of the inverted letter at the position `j`. -/
abbrev dualLetter (j : Fin (rootPairs p α).length) : (Fin n ⊕ (I ⊕ I)) × ℤ :=
  (.inr (.inl ((rootPairs p α).get j).1.1), dualMode α ((rootPairs p α).get j).2)

variable (p) in
/-- **The even dual letters with multiplicities**: `x_j` exactly `K_j` times. -/
def dualList (k : Fin (rootPairs p α).length → ℕ) : List ((Fin n ⊕ (I ⊕ I)) × ℤ) :=
  (List.ofFn fun j => List.replicate (k j) (dualLetter (n := n) p α j)).flatten

/-- **`W_K` is the monomial of the dual letters**: the even dual letters with the multiplicities `K` and the odd dual
letters. -/
theorem dualWord_eq_word (k : Fin (rootPairs p α).length → ℕ) :
    dualWord K n p α k = Voa.word (commOPE K (linePar n p)) (dualList p α k ++ oddDualWord n p α) := by
  have key : ∀ l : List (Fin (rootPairs p α).length),
      (l.map fun j => dualRootOp K n p α j ^ k j).prod (Voa.word (commOPE K (linePar n p)) (oddDualWord n p α)) =
        Voa.word (commOPE K (linePar n p))
          ((l.map fun j => List.replicate (k j) (dualLetter (n := n) p α j)).flatten ++ oddDualWord n p α) := by
    intro l
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih, List.map_cons, List.flatten_cons, List.append_assoc]
      exact op_pow_word (dualLetter (n := n) p α j) _ (k j)
  rw [dualWord, dualList, List.ofFn_eq_map, List.ofFn_eq_map, key]

/-- The even dual letters are letters `x_u` with `u` even. -/
theorem mem_dualList {k : Fin (rootPairs p α).length → ℕ} {z : (Fin n ⊕ (I ⊕ I)) × ℤ}
    (hz : z ∈ dualList p α k) : ∃ j, z = dualLetter (n := n) p α j := by
  obtain ⟨l, hl, hzl⟩ := List.mem_flatten.mp hz
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
  exact ⟨j, List.eq_of_mem_replicate hzl⟩

/-- Every letter of the dual word is an `x` with mode `m - α - 1` for some `1 ≤ m ≤ α`. -/
theorem mem_dualWord_letters {k : Fin (rootPairs p α).length → ℕ} {z : (Fin n ⊕ (I ⊕ I)) × ℤ}
    (hz : z ∈ dualList p α k ++ oddDualWord n p α) :
    ∃ (a : I) (m : ℕ), 1 ≤ m ∧ m ≤ α ∧ z = (.inr (.inl a), dualMode α m) := by
  rcases List.mem_append.mp hz with h | h
  · obtain ⟨j, rfl⟩ := mem_dualList α h
    have hj := mem_rootPairs.mp (List.get_mem _ j)
    exact ⟨_, _, hj.1, hj.2, rfl⟩
  · obtain ⟨a, _, i, hi, rfl⟩ := mem_oddDualWord h
    exact ⟨a, i + 1, by omega, hi, rfl⟩

/-- An additive weight on the even dual letters can be summed over positions in the list of inverted letters.
The contribution of position `j` is the weight of its dual letter taken `k j` times. -/
theorem sum_map_dualList {M : Type*} [AddCommMonoid M] (k : Fin (rootPairs p α).length → ℕ)
    (w : (Fin n ⊕ (I ⊕ I)) × ℤ → M) :
    ((dualList p α k).map w).sum = ∑ j, k j • w (dualLetter p α j) := by
  simp only [dualList, List.map_flatten, List.sum_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_apply,
    List.map_replicate, List.sum_replicate]

variable [DecidableEq I]

/-- **The multiplicity of an even dual letter in the even dual list** is its exponent. -/
theorem count_dualList_dualLetter (k : Fin (rootPairs p α).length → ℕ) (j : Fin (rootPairs p α).length) :
    (dualList p α k).count (dualLetter (n := n) p α j) = k j := by
  classical
  rw [dualList, List.count_flatten, List.map_ofFn, List.sum_ofFn]
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    simp only [Function.comp_apply, List.count_replicate, beq_iff_eq]
    rw [ite_eq_right fun h => hj' (dualLetter_inj.mp ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩)]
  · exact fun h => absurd (Finset.mem_univ j) h

end DualLetters

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [DecidableEq I] {n : ℕ} {p : I → Parity}

/-! ### The substitution with the vectors of the inverted letters -/

section SubstBase

variable [Fintype I] {α : ℕ}

omit [Fintype I] in
/-- **The derivative with respect to an even dual letter commutes with the operators of the substitution.** -/
theorem freeDeriv_dualOp_comm {u : I} (hu : p u = Parity.even) {m' : ℕ} (hm' : 1 ≤ m') (g : Fin n ⊕ (I ⊕ I))
    {m : ℤ} (hm : m < 0) (v : LineFree K n p) :
    freeDeriv K n p (.inr (.inl u)) (dualMode α m') (dualOp K n p α g m v) =
      dualOp K n p α g m (freeDeriv K n p (.inr (.inl u)) (dualMode α m') v) := by
  have hμ : -(α : ℤ) ≤ dualMode α m' := by unfold dualMode; omega
  rcases g with s | c | c
  · rw [dualOp_inl, freeDeriv_op_of_ne _ _ _ hm (by simp), linePar_inr_inl, hu, Parity.koszulSign_even_left,
      one_smul]
  · rw [dualOp_inr_inl]
    split_ifs with h
    · rw [freeDeriv_op_of_ne _ _ _ hm (fun e => by omega), linePar_inr_inl, hu, Parity.koszulSign_even_left,
        one_smul]
    · simp
  · rw [dualOp_inr_inr]
    split_ifs with h
    · rw [freeDeriv_op_of_ne _ _ _ (by omega) (by simp), linePar_inr_inl, hu, Parity.koszulSign_even_left,
        one_smul]
    · rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, freeDeriv_comm, linePar_inr_inl, hu,
        Parity.koszulSign_even_left, one_smul]

omit [Fintype I] in
/-- **The derivative with respect to an even dual letter and the substitution**:
`∂ (Λ_{v₀} h) = Λ_{∂ v₀} h`. -/
theorem freeDeriv_dualSubst {u : I} (hu : p u = Parity.even) {m' : ℕ} (hm' : 1 ≤ m') (v₀ v : LineFree K n p) :
    freeDeriv K n p (.inr (.inl u)) (dualMode α m') (dualSubst K n p α v₀ v) =
      dualSubst K n p α (freeDeriv K n p (.inr (.inl u)) (dualMode α m') v₀) v := by
  refine Voa.linearMap_ext (f := freeDeriv K n p (.inr (.inl u)) (dualMode α m') ∘ₗ dualSubst K n p α v₀)
    (g := dualSubst K n p α (freeDeriv K n p (.inr (.inl u)) (dualMode α m') v₀)) ?_ (fun g m v hm hv => ?_) v
  · simp only [LinearMap.comp_apply, dualSubst_vac]
  · have hv' : freeDeriv K n p (.inr (.inl u)) (dualMode α m') (dualSubst K n p α v₀ v) =
        dualSubst K n p α (freeDeriv K n p (.inr (.inl u)) (dualMode α m') v₀) v := hv
    simp only [LinearMap.comp_apply, dualSubst_op _ _ hm, freeDeriv_dualOp_comm hu hm' g hm, hv']

/-- **The letter `e_j` on the substitution of `B_K`**: the letter `y_{u_j}₍₋ₘⱼ₎` of the inverted letter `j` maps the
substitution for `K` to the one for `K - δ_j`, and to zero for `K_j = 0`. -/
theorem dualSubst_root (j : Fin (rootPairs p α).length) (k : Fin (rootPairs p α).length → ℕ) (v : LineFree K n p) :
    dualSubst K n p α (dualBase K n p α k)
        (Voa.op _ (.inr (.inr ((rootPairs p α).get j).1.1)) (-(((rootPairs p α).get j).2 : ℤ)) v) =
      if k j = 0 then 0 else dualSubst K n p α (dualBase K n p α (k - Pi.single j 1)) v := by
  have hj := mem_rootPairs.mp (List.get_mem (rootPairs p α) j)
  have hu := ((rootPairs p α).get j).1.2
  rw [dualSubst_op _ _ (by omega), dualOp_inr_inr, ite_eq_right (by omega), hu, sgn_even, one_smul,
    show -(α : ℤ) - -(((rootPairs p α).get j).2 : ℤ) - 1 = dualMode α ((rootPairs p α).get j).2 by
      unfold dualMode; ring, freeDeriv_dualSubst hu hj.1, freeDeriv_dualBase]
  split_ifs
  · exact dualSubst_zero v
  · rfl

/-- **The matrix units and the substitution of `B_K`**: the image of `E_ab` is
`Λ_K(E_ab h) + δ_ab α (-1)^{|a|} Λ_K h - ∑_{j : u_j = b} (K_j + 1) Λ_{K + δ_j}(y_a₍₋ₘⱼ₎ h)`, where `Λ_K` is the
substitution with the value `B_K` on `1`. It has the form of the action of the zero mode of `E_ab` on the vectors
`e^{-(K+1)} y` of the twist, with the constant of the flow. -/
theorem lineDer_dualSubst (x : I × I) (k : Fin (rootPairs p α).length → ℕ) (h : LineFree K n p) :
    lineDer K n p x (dualSubst K n p α (dualBase K n p α k) h) =
      dualSubst K n p α (dualBase K n p α k) (lineDer K n p x h) +
        (if x.1 = x.2 then (α : K) * sgn K (p x.1) else 0) • dualSubst K n p α (dualBase K n p α k) h -
          ∑ j, if ((rootPairs p α).get j).1.1 = x.2 then ((k j : K) + 1) •
            dualSubst K n p α (dualBase K n p α (k + Pi.single j 1))
              (Voa.op _ (.inr (.inr x.1)) (-(((rootPairs p α).get j).2 : ℤ)) h) else 0 := by
  -- the last sum as a linear map
  let T : Module.End K (LineFree K n p) := ∑ j, if ((rootPairs p α).get j).1.1 = x.2 then ((k j : K) + 1) •
      (dualSubst K n p α (dualBase K n p α (k + Pi.single j 1)) ∘ₗ
        Voa.op _ (.inr (.inr x.1)) (-(((rootPairs p α).get j).2 : ℤ))) else 0
  have hT : ∀ v, T v = ∑ j, if ((rootPairs p α).get j).1.1 = x.2 then ((k j : K) + 1) •
      dualSubst K n p α (dualBase K n p α (k + Pi.single j 1))
        (Voa.op _ (.inr (.inr x.1)) (-(((rootPairs p α).get j).2 : ℤ)) v) else 0 := fun v => by
    simp only [T, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> rfl
  have hS : ∀ g {m : ℤ}, m < 0 → ∀ v, T (Voa.op _ g m v) =
      Parity.koszulSign K (p x.1 + p x.2) (linePar n p g) • dualOp K n p α g m (T v) := fun g m hm v => by
    rw [hT, hT, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · have hb : p x.2 = Parity.even := hj ▸ ((rootPairs p α).get j).1.2
      rw [comm_op_op, map_smul, dualSubst_op _ _ hm, map_smul, linePar_inr_inr, hb, Parity.add_even, smul_comm]
    · rw [map_zero, smul_zero]
  -- the constant of the flow appears only for `a = b`, where the sign is one
  let c : K := if x.1 = x.2 then (α : K) * sgn K (p x.1) else 0
  have hc : ∀ π, Parity.koszulSign K (p x.1 + p x.2) π * c = c := fun π => by
    simp only [c]
    split_ifs with hab
    · rw [hab, Parity.add_self, Parity.koszulSign_even_left, one_mul]
    · rw [mul_zero]
  refine (Voa.linearMap_ext (f := lineDer K n p x ∘ₗ dualSubst K n p α (dualBase K n p α k))
    (g := dualSubst K n p α (dualBase K n p α k) ∘ₗ lineDer K n p x + c • dualSubst K n p α (dualBase K n p α k) - T)
    ?_ ?_ h).trans ?_
  · -- the value on `1` is the identity for `B_K`
    show lineDer K n p x (dualSubst K n p α (dualBase K n p α k) (Voa.vac _)) =
      dualSubst K n p α (dualBase K n p α k) (lineDer K n p x (Voa.vac _)) +
        c • dualSubst K n p α (dualBase K n p α k) (Voa.vac _) - T (Voa.vac _)
    rw [hT, dualSubst_vac, lineDer_vac, map_zero, zero_add, lineDer_dualBase]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj' := mem_rootPairs.mp (List.get_mem (rootPairs p α) j)
    split_ifs
    · rw [dualSubst_op _ _ (by omega), dualSubst_vac]
    · rfl
  · intro g m v hm hv
    have hv' : lineDer K n p x (dualSubst K n p α (dualBase K n p α k) v) =
        dualSubst K n p α (dualBase K n p α k) (lineDer K n p x v) +
          c • dualSubst K n p α (dualBase K n p α k) v - T v := hv
    show lineDer K n p x (dualSubst K n p α (dualBase K n p α k) (Voa.op _ g m v)) =
      dualSubst K n p α (dualBase K n p α k) (lineDer K n p x (Voa.op _ g m v)) +
        c • dualSubst K n p α (dualBase K n p α k) (Voa.op _ g m v) - T (Voa.op _ g m v)
    rw [hS g hm, dualSubst_op _ _ hm, lineDer_dualOp, hv', lineDer_op, map_add, map_smul, dualSubst_op _ _ hm,
      Finsupp.apply_linearCombination]
    have e : (⇑(dualSubst K n p α (dualBase K n p α k)) ∘ fun c' => Voa.op (commOPE K (linePar n p)) c' m v) =
        fun c' => dualOp K n p α c' m (dualSubst K n p α (dualBase K n p α k) v) :=
      funext fun c' => dualSubst_op _ _ hm v
    rw [e, map_sub, map_add, map_smul, smul_sub, smul_add, smul_smul, hc]
    abel
  · simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, hT, c]

end SubstBase

/-! ### The substitution on `ρ ⊗ F` -/

section Tensor

variable [Fintype I] {α : ℕ} {J : Type*}

variable (K n p α) in
/-- **The substitution `Λ_K` on `ρ ⊗ F`**: the identity on the first factor and the substitution with the value `B_K`
on `1` on the second. -/
def dualTensor (k : Fin (rootPairs p α).length → ℕ) : Module.End K ((J →₀ K) ⊗[K] LineFree K n p) :=
  TensorProduct.map LinearMap.id (dualSubst K n p α (dualBase K n p α k))

/-- The substitution on a pure tensor. -/
theorem dualTensor_tmul (k : Fin (rootPairs p α).length → ℕ) (u : J →₀ K) (h : LineFree K n p) :
    dualTensor K n p α k (u ⊗ₜ h) = u ⊗ₜ dualSubst K n p α (dualBase K n p α k) h := rfl

variable (n) in
/-- **The letter `y_a₍ₘ₎` on `ρ ⊗ F`** with the sign of the matrix unit `x = (a, b)` on the first factor. -/
def rootTensor (τ : GlRep K p J) (x : I × I) (m : ℤ) : Module.End K ((J →₀ K) ⊗[K] LineFree K n p) :=
  TensorProduct.map (τ.signOp (p x.1 + p x.2)) (Voa.op (commOPE K (linePar n p)) (.inr (.inr x.1)) m)

/-- **The matrix units and the substitution on `ρ ⊗ F`**: `E_ab Λ_K + ∑_{j : u_j = b} (K_j + 1) Λ_{K + δ_j} y_a₍₋ₘⱼ₎ =
Λ_K E_ab + δ_ab α (-1)^{|a|} Λ_K`, where the letter `y_a₍₋ₘⱼ₎` carries the sign of `E_ab` on the first factor
(`rootTensor`). -/
theorem lineOp_comp_dualTensor (τ : GlRep K p J) (x : I × I) (k : Fin (rootPairs p α).length → ℕ) :
    lineOp n τ x ∘ₗ dualTensor K n p α k +
        ∑ j, (if ((rootPairs p α).get j).1.1 = x.2 then ((k j : K) + 1) •
          (dualTensor K n p α (k + Pi.single j 1) ∘ₗ rootTensor n τ x (-(((rootPairs p α).get j).2 : ℤ)))
          else 0) =
      dualTensor K n p α k ∘ₗ lineOp n τ x +
        (if x.1 = x.2 then (α : K) * sgn K (p x.1) else 0) • dualTensor K n p α k := by
  refine TensorProduct.ext' fun u h => ?_
  rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, dualTensor_tmul,
    lineOp_tmul, lineDer_dualSubst, lineOp_tmul, map_add, dualTensor_tmul, dualTensor_tmul, LinearMap.smul_apply,
    dualTensor_tmul, LinearMap.sum_apply, TensorProduct.tmul_sub, TensorProduct.tmul_add, TensorProduct.tmul_sum]
  -- the constant of the flow: for `a = b` the sign operator is the identity
  have hc : τ.signOp (p x.1 + p x.2) u ⊗ₜ[K] ((if x.1 = x.2 then (α : K) * sgn K (p x.1) else 0) •
      dualSubst K n p α (dualBase K n p α k) h) = (if x.1 = x.2 then (α : K) * sgn K (p x.1) else 0) •
        u ⊗ₜ[K] dualSubst K n p α (dualBase K n p α k) h := by
    split_ifs with hab
    · rw [hab, Parity.add_self, GlRep.signOp_even, TensorProduct.tmul_smul]
    · rw [zero_smul, zero_smul, TensorProduct.tmul_zero]
  -- the terms of the inverted letters
  have hs : (∑ j, τ.signOp (p x.1 + p x.2) u ⊗ₜ[K] (if ((rootPairs p α).get j).1.1 = x.2 then ((k j : K) + 1) •
      dualSubst K n p α (dualBase K n p α (k + Pi.single j 1))
        (Voa.op _ (.inr (.inr x.1)) (-(((rootPairs p α).get j).2 : ℤ)) h) else 0)) =
      ∑ j, (if ((rootPairs p α).get j).1.1 = x.2 then ((k j : K) + 1) •
        (dualTensor K n p α (k + Pi.single j 1) ∘ₗ rootTensor n τ x (-(((rootPairs p α).get j).2 : ℤ)))
        else 0) (u ⊗ₜ[K] h) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [LinearMap.smul_apply, LinearMap.comp_apply, rootTensor, TensorProduct.map_tmul, dualTensor_tmul,
        TensorProduct.tmul_smul]
    · rw [TensorProduct.tmul_zero, LinearMap.zero_apply]
  rw [hc, ← hs]
  abel

/-- **The substitution of `B_K` and the letter of an inverted letter on `ρ ⊗ F`**: it maps `y_{u_j}₍₋ₘⱼ₎ t` to the
substitution of `B_{K - δ_j}`, and to zero for `K_j = 0`. -/
theorem dualTensor_root (j : Fin (rootPairs p α).length) (k : Fin (rootPairs p α).length → ℕ)
    (t : (J →₀ K) ⊗[K] LineFree K n p) :
    dualTensor K n p α k (TensorProduct.map LinearMap.id
        (Voa.op _ (.inr (.inr ((rootPairs p α).get j).1.1)) (-(((rootPairs p α).get j).2 : ℤ))) t) =
      if k j = 0 then 0 else dualTensor K n p α (k - Pi.single j 1) t := by
  induction t using TensorProduct.inductionOn with
  | tmul u h =>
    rw [TensorProduct.map_tmul, LinearMap.id_apply, dualTensor_tmul, dualSubst_root]
    split_ifs
    · rw [TensorProduct.tmul_zero]
    · rfl
  | add t₁ t₂ h₁ h₂ =>
    rw [map_add, map_add, h₁, h₂]
    split_ifs
    · rw [add_zero]
    · rw [map_add]

end Tensor

/-! ### Degrees -/

section Degrees

variable (δ : Fin n ⊕ (I ⊕ I) → ℤ → ℤ)

/-- **The derivative with respect to a letter lowers the degree by the degree of the letter.** -/
theorem degOp_freeDeriv (g : Fin n ⊕ (I ⊕ I)) (μ : ℤ) (w : LineFree K n p) :
    degOp (commOPE_isDegree δ) (freeDeriv K n p g μ w) =
      freeDeriv K n p g μ (degOp (commOPE_isDegree δ) w) - ((δ g μ : ℤ) : K) • freeDeriv K n p g μ w := by
  refine Voa.linearMap_ext (f := degOp (commOPE_isDegree δ) ∘ₗ freeDeriv K n p g μ)
    (g := freeDeriv K n p g μ ∘ₗ degOp (commOPE_isDegree δ) - ((δ g μ : ℤ) : K) • freeDeriv K n p g μ) ?_
    (fun a m v hm hv => ?_) w
  · simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, freeDeriv_vac, degOp_vac, map_zero,
      smul_zero, sub_zero]
  · have hv' : degOp (commOPE_isDegree δ) (freeDeriv K n p g μ v) =
        freeDeriv K n p g μ (degOp (commOPE_isDegree δ) v) - ((δ g μ : ℤ) : K) • freeDeriv K n p g μ v := hv
    show degOp (commOPE_isDegree δ) (freeDeriv K n p g μ (Voa.op _ a m v)) =
      freeDeriv K n p g μ (degOp (commOPE_isDegree δ) (Voa.op _ a m v)) -
        ((δ g μ : ℤ) : K) • freeDeriv K n p g μ (Voa.op _ a m v)
    simp only [freeDeriv_op _ _ _ hm, degOp_op, map_add, map_smul, hv', smul_add, smul_sub, map_sub]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      module
    · simp only [map_zero, smul_zero, zero_add]
      module

variable (n) in
/-- **The degrees of the letters before the substitution**: `t_s₍ₘ₎` has the degree `-m`, `x_a₍ₘ₎` the degree
`-m - 1`, and `y_a₍ₘ₎` the degree `-m - α`. -/
def dualSourceDeg (α : ℕ) : Fin n ⊕ (I ⊕ I) → ℤ → ℤ
  | .inl _, m => -m
  | .inr (.inl _), m => -m - 1
  | .inr (.inr _), m => -m - α

variable (n I) in
/-- **The degrees of the letters after the substitution**: `t_s₍ₘ₎` has the degree `-m`, `x_a₍ₘ₎` the degree `-m - 1`,
and `y_a₍ₘ₎` the degree `-m`. -/
def dualTargetDeg : Fin n ⊕ (I ⊕ I) → ℤ → ℤ
  | .inl _, m => -m
  | .inr (.inl _), m => -m - 1
  | .inr (.inr _), m => -m

variable {α : ℕ}

/-- **The substitution of a letter changes the degree by the degree of the letter**: the degree after the substitution
of `y_a₍ₘ₎` by `y_a₍ₘ₊α₎` or by the derivative with respect to `x_a₍₋α₋ₘ₋₁₎` is the degree `-m - α` before. -/
theorem degOp_dualOp (g : Fin n ⊕ (I ⊕ I)) (m : ℤ) (w : LineFree K n p) :
    degOp (commOPE_isDegree (dualTargetDeg I n)) (dualOp K n p α g m w) =
      ((dualSourceDeg n α g m : ℤ) : K) • dualOp K n p α g m w +
        dualOp K n p α g m (degOp (commOPE_isDegree (dualTargetDeg I n)) w) := by
  rcases g with s | c | c
  · rw [dualOp_inl, degOp_op]
    rfl
  · rw [dualOp_inr_inl]
    split_ifs
    · rw [degOp_op]
      rfl
    · simp only [LinearMap.zero_apply, map_zero, smul_zero, add_zero]
  · rw [dualOp_inr_inr]
    split_ifs
    · rw [degOp_op]
      congr 2
      simp only [dualTargetDeg, dualSourceDeg]
      push_cast
      ring
    · simp only [LinearMap.smul_apply, map_smul, degOp_freeDeriv, dualTargetDeg, dualSourceDeg, smul_sub]
      push_cast
      module

/-- **The degree of a substitution**: if the value `B` on `1` has the degree `d`, the substitution adds `d` to the
degree before the substitution. -/
theorem degOp_dualSubst {B : LineFree K n p} {d : K}
    (hB : degOp (commOPE_isDegree (dualTargetDeg I n)) B = d • B) (v : LineFree K n p) :
    degOp (commOPE_isDegree (dualTargetDeg I n)) (dualSubst K n p α B v) =
      dualSubst K n p α B (degOp (commOPE_isDegree (dualSourceDeg n α)) v) + d • dualSubst K n p α B v := by
  refine Voa.linearMap_ext (f := degOp (commOPE_isDegree (dualTargetDeg I n)) ∘ₗ dualSubst K n p α B)
    (g := dualSubst K n p α B ∘ₗ degOp (commOPE_isDegree (dualSourceDeg n α)) + d • dualSubst K n p α B) ?_
    (fun a m v hm hv => ?_) v
  · simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, dualSubst_vac, degOp_vac, map_zero,
      zero_add, hB]
  · have hv' : degOp (commOPE_isDegree (dualTargetDeg I n)) (dualSubst K n p α B v) =
        dualSubst K n p α B (degOp (commOPE_isDegree (dualSourceDeg n α)) v) + d • dualSubst K n p α B v := hv
    show degOp (commOPE_isDegree (dualTargetDeg I n)) (dualSubst K n p α B (Voa.op _ a m v)) =
      dualSubst K n p α B (degOp (commOPE_isDegree (dualSourceDeg n α)) (Voa.op _ a m v)) +
        d • dualSubst K n p α B (Voa.op _ a m v)
    rw [dualSubst_op _ _ hm, degOp_dualOp, hv', degOp_op, map_add, map_smul, map_add, map_smul, dualSubst_op _ _ hm,
      dualSubst_op _ _ hm]
    abel

end Degrees

section BaseDegree

variable [Fintype I] {α : ℕ}

omit [Algebra ℚ K] [DecidableEq I] in
/-- **The degree of the odd dual letters**: each odd `c` contributes `∑_{m ≤ α} (α - m) = α(α - 1)/2`. -/
theorem wordDeg_oddDualWord :
    wordDeg (dualTargetDeg I n) (oddDualWord n p α) =
      (Fintype.card {c : I // p c = Parity.odd} : ℤ) * ∑ i ∈ Finset.range α, ((α : ℤ) - (i + 1)) := by
  unfold wordDeg oddDualWord oddIndices
  rw [sum_map_flatMap]
  simp only [List.map_map, Function.comp_def, dualTargetDeg, dualMode, sum_map_range_eq]
  rw [Finset.sum_map_toList (Finset.univ : Finset {c : I // p c = Parity.odd})
    (fun _ => ∑ i ∈ Finset.range α, (-(((i + 1 : ℕ) : ℤ) - α - 1) - 1)), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

omit [Algebra ℚ K] [DecidableEq I] in
/-- The degree of the dual letter `x_j` is `α - m_j`. -/
theorem dualTargetDeg_dualMode (j : Fin (rootPairs p α).length) :
    dualTargetDeg I n (.inr (.inl ((rootPairs p α).get j).1.1)) (dualMode α ((rootPairs p α).get j).2) =
      (α : ℤ) - ((rootPairs p α).get j).2 := by
  simp only [dualTargetDeg, dualMode]
  ring

variable (p α) in
/-- **The degree of `B_K`**: `∑_j K_j (α - m_j)` plus the degree of the odd dual letters. -/
def dualBaseDeg (k : Fin (rootPairs p α).length → ℕ) : ℤ :=
  ∑ j, (k j : ℤ) * ((α : ℤ) - ((rootPairs p α).get j).2) + wordDeg (dualTargetDeg I n) (oddDualWord n p α)

omit [DecidableEq I] in
/-- **`W_K` is an eigenvector of the degree** with the eigenvalue `dualBaseDeg`. -/
theorem degOp_dualWord (k : Fin (rootPairs p α).length → ℕ) :
    degOp (commOPE_isDegree (dualTargetDeg I n)) (dualWord K n p α k) =
      ((dualBaseDeg (n := n) p α k : ℤ) : K) • dualWord K n p α k := by
  rw [dualWord_eq_word, degOp_word]
  simp only [wordDeg, List.map_append, List.sum_append, sum_map_dualList, dualTargetDeg_dualMode,
    nsmul_eq_mul, dualBaseDeg]

omit [DecidableEq I] in
/-- **`B_K` is an eigenvector of the degree** with the eigenvalue `dualBaseDeg`. -/
theorem degOp_dualBase (k : Fin (rootPairs p α).length → ℕ) :
    degOp (commOPE_isDegree (dualTargetDeg I n)) (dualBase K n p α k) =
      ((dualBaseDeg (n := n) p α k : ℤ) : K) • dualBase K n p α k := by
  rw [dualBase, map_smul, degOp_dualWord, smul_comm]

end BaseDegree

end W1Infinity.BRST.Hook
