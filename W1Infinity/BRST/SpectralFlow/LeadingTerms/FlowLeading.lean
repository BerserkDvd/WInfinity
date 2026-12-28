module

public import W1Infinity.BRST.SpectralFlow.LeadingTerms.FlowLeadingData
public import W1Infinity.BRST.SpectralFlow.LeadingTerms.FlowSubstitution
public import W1Infinity.BRST.SpectralFlow.Reduction.FlowExactness
public import W1Infinity.BRST.LineOperators.LeadingTerms.HookLeading

/-!
# The leading map for the line spaces with a flow

Let `ρ` be a representation of `𝔤𝔩(M+n|L)` with a finite weight basis `m_j`. This file contains a linear map `θ` from
the affine algebra of `𝔭` with the letters `m_j` to `ρ ⊗ F`, where `F` is the free supercommutative algebra of the
letters `t_k₍₋ᵢ₎`, `x_a₍₋ᵢ₎`, `y_a₍₋ᵢ₎`. It is the analogue of `hookLeading` for the BRST operator with a flow.

* `flowLeading q g Ψ ρ`: **the map `θ`.** Take the terms of the leading part (`hookPoly`) of a vector that contain
  exactly one letter `m_j`, in the mode `-1`. Replace the creation operators `Ê_x₍ₘ₎` by their free letters
  (`flowFree`), the operators without a free letter by zero, and the letter by the basis vector `m_j` of `ρ`.
* `flowLeading_mem`: the values of `θ` belong to `ρ ⊗ F'`, where `F'` consists of the polynomials in the letters
  `flowModes`.
* `flowLeading_zeroMode`, `flowLeading_energy`: **`θ` commutes with the action of `𝔤𝔩(M|L)` and preserves the weights.**
* `flowLeading_of_mem_creationImage`: `θ` annihilates the vectors `X₍ₘ₎u` with currents `X` of `𝔤𝔩(M|L)` and `m < 0`.
* `mem_creationImage_of_flowLeading`: if `θ(v) = 0` for a closed vector `v`, then `v` is a combination of such vectors.
  This holds for every `Ψ`.
* `eq_zero_of_flowLeading`: **for irrational `Ψ` the map `θ` is injective on the closed vectors that are singular** for
  the currents of `𝔤𝔩(M|L)`, that is, annihilated by their positive modes.

*Proof of the injectivity.* The leading part `Λ(v)` of a vector of the Weyl module is a combination of words with one
letter `m_j₍₋₁₎` at the end. Different operators have different free letters, so one can recover from `θ(v)` the terms
of `Λ(v)` that contain only operators with a free letter (`proj_eq_zero`). These are the operators that do not have a
partner for the differential (`flowFree_ne_none_iff`). If `v` is closed and these terms vanish, then `Λ(v) = 0`
(`LeadingModes.mem_blockZero_of_closed`, `flow_leadingModes`). So `v` is a combination of images of the creation modes
of the currents of `𝔤𝔩(M|L)`. Their level `Ψ - 1` is irrational, so a singular vector of this form is zero
(`eq_zero_of_singular`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE CosetBound
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K] {I J : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}

/-! ### The creation operators with a free letter -/

variable (J) in
omit [Fintype I] [DecidableEq I] in
/-- **The creation operators with a free letter** are the operators of the hatted currents outside of `𝔤𝔩(M|L)` that do
not have a partner. -/
theorem flowFree_ne_none_iff {q : Fin n} {g : Fin n → ℕ} {x : Neg I q} {m : ℤ} (hm : m < 0) :
    flowFree g x.1 m ≠ none ↔ lettersKind q (.inl x : Neg I q ⊕ J) ≠ 0 ∧ modePartner J q g (.inl x) m = none := by
  by_cases hx : negKind q x = 0
  · refine iff_of_false (fun h => h ?_) fun h => h.1 hx
    obtain ⟨⟨r, s⟩, h⟩ := x
    obtain ⟨h1, h2⟩ := (negKind_eq_zero q).mp hx
    rcases r with i | a
    · exact absurd h1 (Nat.succ_ne_zero _)
    · rcases s with j | b
      · exact absurd h2 (Nat.succ_ne_zero _)
      · rfl
  · rw [and_iff_right (show lettersKind q (.inl x : Neg I q ⊕ J) ≠ 0 from hx), Ne, flowFree_eq_none_iff hx hm]
    change _ ↔ (partner I q x).bind _ = none
    rcases h : partner I q x with _ | c
    · simp
    · simp

/-! ### The map in the other direction -/

section Back

variable (q : Fin n) {g : Fin n → ℕ} (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J)

/-- There is a linear map that replaces every free letter by the creation operator `Ê_x₍ₘ₎` to which it belongs. -/
private theorem exists_back (hg : IsFlow p q g) : ∃ β : LineFree K n p →ₗ[K] LettersPoly q Ψ ρ,
    β (Voa.vac _) = Voa.vac _ ∧ ∀ (x : Neg I q) m y f, flowFree g x.1 m = some y →
      β (Voa.op _ y.1 y.2 f) = Voa.op _ (.inl x) m (β f) := by
  classical
  let t : Fin n ⊕ (I ⊕ I) → ℤ → Module.End K (LettersPoly q Ψ ρ) := fun a m =>
    if h : ∃ w : Neg I q × ℤ, flowFree g w.1.1 w.2 = some (a, m) then Voa.op _ (.inl h.choose.1) h.choose.2 else 0
  obtain ⟨β, h1, h2⟩ := exists_freeLift (par := linePar n p) t (fun a b l m _ _ v => by
    by_cases h : ∃ w : Neg I q × ℤ, flowFree g w.1.1 w.2 = some (a, l)
    · by_cases h' : ∃ w : Neg I q × ℤ, flowFree g w.1.1 w.2 = some (b, m)
      · simp only [t, dite_eq_left h, dite_eq_left h']
        rw [comm_op_op, (flowFree_spec (p := p) h.choose_spec).2, (flowFree_spec (p := p) h'.choose_spec).2]
        rfl
      · simp only [t, dite_eq_right h', LinearMap.zero_apply, map_zero, smul_zero]
    · simp only [t, dite_eq_right h, LinearMap.zero_apply, map_zero, smul_zero]) (Voa.vac _)
  refine ⟨β, h1, fun x m y f h => ?_⟩
  have h3 : ∃ w : Neg I q × ℤ, flowFree g w.1.1 w.2 = some (y.1, y.2) := ⟨(x, m), h⟩
  rw [h2 _ _ _ (flowFree_mem hg.isFlowShape h).1]
  simp only [t, dite_eq_left h3]
  obtain ⟨h4, h5⟩ := flowFree_inj hg.mono h3.choose_spec h
  rw [Subtype.ext h4, h5]

omit [Algebra ℚ K] in
/-- There is a linear map that sets the creation operators with a partner and the currents of `𝔤𝔩(M|L)` equal to zero,
and keeps the other creation operators. -/
private theorem exists_proj : ∃ P : Module.End K (LettersPoly q Ψ ρ), P (Voa.vac _) = Voa.vac _ ∧
    (∀ a m s, m < 0 → lettersKind q a ≠ 0 → modePartner J q g a m = none →
      P (Voa.op _ a m s) = Voa.op _ a m (P s)) ∧
    ∀ a m s, m < 0 → ¬(lettersKind q a ≠ 0 ∧ modePartner J q g a m = none) → P (Voa.op _ a m s) = 0 := by
  classical
  let t : Neg I q ⊕ J → ℤ → Module.End K (LettersPoly q Ψ ρ) := fun a m =>
    if lettersKind q a ≠ 0 ∧ modePartner J q g a m = none then Voa.op _ a m else 0
  obtain ⟨P, h1, h2⟩ := exists_freeLift (par := ((negOPE p q Ψ).extend (negRep q Ψ ρ)).par) t
    (fun a b l m _ _ v => by
      by_cases h : lettersKind q a ≠ 0 ∧ modePartner J q g a l = none
      · by_cases h' : lettersKind q b ≠ 0 ∧ modePartner J q g b m = none
        · simp only [t, ite_eq_left h, ite_eq_left h']
          exact comm_op_op _ _ _ _ _
        · simp only [t, ite_eq_right h', LinearMap.zero_apply, map_zero, smul_zero]
      · simp only [t, ite_eq_right h, LinearMap.zero_apply, map_zero, smul_zero]) (Voa.vac _)
  refine ⟨P, h1, fun a m s hm h3 h4 => ?_, fun a m s hm h3 => ?_⟩
  · rw [h2 _ _ _ hm]
    simp only [t, ite_eq_left (And.intro h3 h4)]
  · rw [h2 _ _ _ hm]
    simp only [t, ite_eq_right h3, LinearMap.zero_apply]

/-- **The substitution determines the terms without the creation operators with a partner**, for the combinations of
words with one letter `m_j₍₋₁₎` at the end. -/
private theorem proj_eq_zero (hg : IsFlow p q g) {P : Module.End K (LettersPoly q Ψ ρ)}
    (hP0 : P (Voa.vac _) = Voa.vac _)
    (hP1 : ∀ a m s, m < 0 → lettersKind q a ≠ 0 → modePartner J q g a m = none →
      P (Voa.op _ a m s) = Voa.op _ a m (P s))
    (hP2 : ∀ a m s, m < 0 → ¬(lettersKind q a ≠ 0 ∧ modePartner J q g a m = none) → P (Voa.op _ a m s) = 0)
    {s : LettersPoly q Ψ ρ} (hs : s ∈ letterWords (commOPE K ((negOPE p q Ψ).extend (negRep q Ψ ρ)).par))
    (h0 : (flowPoly q g Ψ ρ s).2 = 0) : P s = 0 := by
  obtain ⟨β, hβ0, hβ⟩ := exists_back q Ψ ρ hg
  -- the map in the other direction
  let ψ : (J →₀ K) ⊗[K] LineFree K n p →ₗ[K] LettersPoly q Ψ ρ :=
    TensorProduct.lift (Finsupp.linearCombination K fun j => Voa.op _ (.inr j) (-1) ∘ₗ β)
  have hψ : ∀ j c f, ψ (Finsupp.single j c ⊗ₜ f) = c • Voa.op _ (.inr j) (-1) (β f) := fun j c f => by
    rw [TensorProduct.lift.tmul, Finsupp.linearCombination_single]; rfl
  have h2 : ∀ (x : Neg I q) (m : ℤ) y, flowFree g x.1 m = some y → ∀ z,
      ψ (flowTensorOp g (innerRep ρ) x.1 m z) = Voa.op _ (.inl x) m (ψ z) := fun x m y hy z => by
    induction z using TensorProduct.inductionOn with
    | add z z' h h' => rw [map_add, map_add, h, h', map_add, map_add]
    | tmul u f =>
      induction u using Finsupp.induction_linear with
      | zero => simp only [TensorProduct.zero_tmul, map_zero]
      | add u u' h h' => simp only [TensorProduct.add_tmul, map_add, h, h']
      | single j c =>
        have h3 : (Finsupp.single j c : J →₀ K) = c • Finsupp.single j 1 := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [h3, ← TensorProduct.smul_tmul', map_smul, map_smul, map_smul, map_smul, flowTensorOp_single, map_smul, hψ,
          hψ, flowOp_apply, hy, Option.elim_some, hβ x m y f hy, one_smul, one_smul, comm_op_op]
        congr 1
        rw [smul_smul]
        refine Eq.trans (congrArg (· • _) ?_) (one_smul K _)
        rw [Parity.koszulSign_comm K _ (ρ.par j)]
        exact Parity.koszulSign_mul_self K _ _
  -- the composition is the map `P`
  have h3 : ψ (flowPoly q g Ψ ρ s).2 = P s := by
    refine LinearMap.mem_eqLocus.mp (letterWords_le (S := LinearMap.eqLocus (ψ ∘ₗ LinearMap.snd K _ _ ∘ₗ
      flowPoly q g Ψ ρ) P) (fun j => ?_) (fun x m s hm hs => ?_) hs)
    · change ψ (flowPoly q g Ψ ρ (Voa.op _ (.inr j) (-1) (Voa.vac _))).2 = P (Voa.op _ (.inr j) (-1) (Voa.vac _))
      rw [flowPoly_op _ _ _ _ _ (by norm_num), flowLetter_inr, ite_eq_left rfl, flowPoly_vac, hψ, hβ0,
        hP1 (.inr j) (-1) _ (by norm_num) (pow_pos (Nat.succ_pos n) 2).ne' rfl, hP0, one_smul]
    · have hs' : ψ (flowPoly q g Ψ ρ s).2 = P s := hs
      change ψ (flowPoly q g Ψ ρ (Voa.op _ (.inl x) m s)).2 = P (Voa.op _ (.inl x) m s)
      rw [flowPoly_op _ _ _ _ _ hm, flowLetter_inl]
      change ψ (flowTensorOp g (innerRep ρ) x.1 m (flowPoly q g Ψ ρ s).2) = _
      rcases hy : flowFree g x.1 m with _ | y
      · rw [flowTensorOp_apply, hy, Option.elim_none, map_zero, hP2 _ _ _ hm fun h =>
          (flowFree_ne_none_iff J hm).mpr h hy]
      · obtain ⟨h4, h5⟩ := (flowFree_ne_none_iff J hm).mp (by rw [hy]; exact Option.some_ne_none y)
        rw [h2 x m y hy, hs', hP1 _ _ _ hm h4 h5]
  rw [← h3, h0, map_zero]

end Back

/-! ### The leading map -/

section Leading

variable (q : Fin n) (g : Fin n → ℕ) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J)

/-- **The leading map for the line spaces with a flow**: take the terms of the leading part of a vector that contain
exactly one letter `m_j`, in the mode `-1`, and replace the creation operators `Ê_x₍ₘ₎` with a free letter (`flowFree`)
by this letter, the other ones by zero, and the letter `m_j` by the basis vector `m_j` of `ρ`. -/
def flowLeading : NegExt q Ψ ρ →ₗ[K] (J →₀ K) ⊗[K] LineFree K n p :=
  LinearMap.snd K _ _ ∘ₗ flowPoly q g Ψ ρ ∘ₗ hookPoly q Ψ ρ

/-- The value of the leading map: the second component of the substitution of the leading part. -/
theorem flowLeading_apply (v : NegExt q Ψ ρ) :
    flowLeading q g Ψ ρ v = (flowPoly q g Ψ ρ (hookPoly q Ψ ρ v)).2 := rfl

/-- **The leading map commutes with the zero modes of the currents of `𝔤𝔩(M|L)`**, on all vectors of the affine algebra
of `𝔭` with letters. -/
theorem flowLeading_zeroMode (x : I × I) (v : NegExt q Ψ ρ) :
    flowLeading q g Ψ ρ (prod (𝕜 := K) 0 ((hookExtCurrents q Ψ ρ).X x) v) =
      lineOp n (innerRep ρ) x (flowLeading q g Ψ ρ v) := by
  let X : Neg I q := ⟨(.inr x.1, .inr x.2), (sub_self _).le⟩
  -- the action of the current on the polynomials is a derivation
  obtain ⟨T, hT0, hT⟩ := exists_derivation (par := ((negOPE p q Ψ).extend (negRep q Ψ ρ)).par)
    (((negOPE p q Ψ).extend (negRep q Ψ ρ)).lin (.inl X)) (((negOPE p q Ψ).extend (negRep q Ψ ρ)).par (.inl X))
    fun b c hc => ((negOPE p q Ψ).extend (negRep q Ψ ρ)).lin_par (.inl X) b c hc
  have h1 := (isLeading_hookPoly q Ψ ρ).zeroMode (letters_blocks q Ψ ρ) (a := .inl X)
    (show negKind q X = 0 from (negKind_eq_zero q).mpr ⟨rfl, rfl⟩) (by rintro (y | j) <;> rfl) hT0
    (fun b m v hm _ => hT b m v hm) v
  rw [hookExtCurrents_prod, flowLeading_apply, h1, flowPoly_zeroMode (X := X) rfl hT0 hT]
  rfl

/-- The leading map annihilates the images of the creation modes of the currents of `𝔤𝔩(M|L)`. -/
theorem flowLeading_of_mem_creationImage {v : NegExt q Ψ ρ} (hv : v ∈ creationImage (hookExtCurrents q Ψ ρ)) :
    flowLeading q g Ψ ρ v = 0 := by
  refine (Submodule.span_le (p := LinearMap.ker (flowLeading q g Ψ ρ))).mpr ?_ hv
  rintro _ ⟨x, m, u, hm, rfl⟩
  let X : Neg I q := ⟨(.inr x.1, .inr x.2), (sub_self _).le⟩
  have h0 : negKind q X = 0 := (negKind_eq_zero q).mpr ⟨rfl, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, hookExtCurrents_prod, flowLeading_apply,
    leading_op_zero (isLeading_hookPoly q Ψ ρ) (a := .inl X) h0 hm, map_zero]
  rfl

variable {g}

/-- **The leading map preserves the weights.** -/
theorem flowLeading_energy (hg : IsFlowShape q g) (v : NegExt q Ψ ρ) : flowLeading q g Ψ ρ (flowLineEnergy q g Ψ ρ v) =
    flowFreeEnergy p g q (flowBlockWeight g ρ) (flowLeading q g Ψ ρ v) := by
  rw [flowLeading_apply, flowLineEnergy, (isLeading_hookPoly q Ψ ρ).degOp_apply _ (commOPE_isDegree _),
    flowPoly_energy hg]
  rfl

/-- The substitution has values in the polynomials in the letters `flowModes`. -/
private theorem flowPoly_mem (hg : IsFlowShape q g) (s : LettersPoly q Ψ ρ) :
    (flowPoly q g Ψ ρ s).1 ∈ letterSpan (commOPE K (linePar n p)) (flowModes I g q) ∧
      (flowPoly q g Ψ ρ s).2 ∈ tensorIn (J →₀ K) (letterSpan (commOPE K (linePar n p)) (flowModes I g q)) := by
  set Q := letterSpan (commOPE K (linePar n p)) (flowModes I g q) with hQ
  -- the operators that belong to the hatted currents
  have h1 : ∀ (x : Neg I q) (m : ℤ), ∀ f ∈ Q, flowOp K p g x.1 m f ∈ Q := fun x m f hf => by
    rw [flowOp_apply]
    rcases h : flowFree g x.1 m with _ | y
    · exact zero_mem _
    · exact op_mem_letterSpan (flowFree_mem hg h) hf
  have h2 : ∀ (x : Neg I q) (m : ℤ), ∀ z ∈ tensorIn (J →₀ K) Q,
      flowTensorOp g (innerRep ρ) x.1 m z ∈ tensorIn (J →₀ K) Q := fun x m z hz => by
    rw [flowTensorOp_apply]
    rcases h : flowFree g x.1 m with _ | y
    · exact zero_mem _
    · exact map_mem_tensorIn _ (fun f hf => op_mem_letterSpan (flowFree_mem hg h) hf) hz
  have hs : s ∈ Submodule.span K {v | ∃ l : List ((Neg I q ⊕ J) × ℤ), (∀ x ∈ l, x.2 < 0) ∧
      v = Voa.word (commOPE K ((negOPE p q Ψ).extend (negRep q Ψ ρ)).par) l} :=
    Voa.span_word (commOPE K ((negOPE p q Ψ).extend (negRep q Ψ ρ)).par) ▸ Submodule.mem_top
  refine (Submodule.span_le (p := (Q.prod (tensorIn (J →₀ K) Q)).comap (flowPoly q g Ψ ρ))).mpr ?_ hs
  rintro _ ⟨l, hl, rfl⟩
  change (flowPoly q g Ψ ρ (Voa.word _ l)).1 ∈ Q ∧ (flowPoly q g Ψ ρ (Voa.word _ l)).2 ∈ tensorIn (J →₀ K) Q
  clear hs
  induction l with
  | nil =>
    rw [Voa.word_nil, flowPoly_vac]
    exact ⟨vac_mem_letterSpan, zero_mem _⟩
  | cons x l ih =>
    obtain ⟨hx, hl'⟩ := List.forall_mem_cons.mp hl
    obtain ⟨h3, h4⟩ := ih hl'
    obtain ⟨x | j, m⟩ := x
    · rw [Voa.word_cons, flowPoly_op _ _ _ _ _ hx, flowLetter_inl]
      exact ⟨h1 x m _ h3, h2 x m _ h4⟩
    · rw [Voa.word_cons, flowPoly_op _ _ _ _ _ hx, flowLetter_inr]
      split_ifs
      · exact ⟨zero_mem _, tmul_mem_tensorIn _ h3⟩
      · exact ⟨zero_mem _, zero_mem _⟩

/-- **The leading map has values in the polynomials in the letters** `flowModes`. -/
theorem flowLeading_mem (hg : IsFlowShape q g) (v : NegExt q Ψ ρ) : flowLeading q g Ψ ρ v ∈
    tensorIn (J →₀ K) (letterSpan (commOPE K (linePar n p)) (flowModes I g q)) := (flowPoly_mem q Ψ ρ hg _).2

variable (hg : IsFlow p q g) [Finite J]
include hg

/-- **If the leading map annihilates a closed vector**, then this vector is a combination of images of the creation
modes of the currents of `𝔤𝔩(M|L)`. This holds for every level `Ψ`. -/
theorem mem_creationImage_of_flowLeading {v : NegExt q Ψ ρ} (hv : v ∈ closedFlow q g Ψ ρ)
    (h0 : flowLeading q g Ψ ρ v = 0) : v ∈ creationImage (hookExtCurrents q Ψ ρ) := by
  have hΛ := isLeading_hookPoly q Ψ ρ
  obtain ⟨P, hP0, hP1, hP2⟩ := exists_proj q (g := g) Ψ ρ
  obtain ⟨h1, h2⟩ := (mem_closedFlow_iff_extFlowQ q g Ψ ρ).mp hv
  have h3 : P (hookPoly q Ψ ρ v) = 0 := proj_eq_zero q Ψ ρ hg hP0 hP1 hP2
    (hΛ.apply_mem_letterWords (negOPE_isLie p q Ψ) (pow_pos (Nat.succ_pos n) 2).ne' (negKind_lt q) h1) h0
  have h4 := (flow_leadingModes q Ψ ρ hg).mem_blockZero_of_closed (ι := negToExtExt q Ψ ρ) (fun x => by
    rw [negToExtExt_gen]
    rcases x with x | j <;> rfl) hΛ hP0 hP1 hP2 h2 h3
  refine Submodule.span_mono ?_ h4
  rintro _ ⟨x, m, u, hx, hm, rfl⟩
  obtain ⟨⟨⟨i | a, j | b⟩, hx'⟩, rfl, hy⟩ := lettersKind_eq_zero q hx
  · exact absurd ((negKind_eq_zero q).mp hy).1 (Nat.succ_ne_zero _)
  · exact absurd ((negKind_eq_zero q).mp hy).1 (Nat.succ_ne_zero _)
  · exact absurd ((negKind_eq_zero q).mp hy).2 (Nat.succ_ne_zero _)
  · exact ⟨(a, b), m, u, hm, (hookExtCurrents_prod (a, b) m u).symm⟩

/-- **The leading map is injective on the closed vectors that are singular** for the currents of `𝔤𝔩(M|L)`, if `Ψ` is
irrational. -/
theorem eq_zero_of_flowLeading (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) {v : NegExt q Ψ ρ}
    (hv : v ∈ closedFlow q g Ψ ρ) (hs : v ∈ singularVectors (hookExtCurrents q Ψ ρ)) (h0 : flowLeading q g Ψ ρ v = 0) :
    v = 0 :=
  eq_zero_of_singular (sub_one_irrational hΨ) (Cohomology.GlSuper.isShift_glForm K p (Ψ - 1))
    (nonempty_hookExtGraded q Ψ ρ).some (mem_singularVectors.mp hs)
      (mem_creationImage_of_flowLeading q Ψ ρ hg hv h0)

end Leading

end W1Infinity.BRST.Hook
