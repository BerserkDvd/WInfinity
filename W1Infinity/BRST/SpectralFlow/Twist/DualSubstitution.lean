module

public import W1Infinity.BRST.LineOperators.LeadingTerms.LetterOperators
public import W1Infinity.BRST.SpectralFlow.Twist.IndexLists
public import W1Infinity.BRST.Weyl.RootBasis

/-!
# The inverted letters as derivatives with respect to dual letters

Let `α ≥ 0`, and let `F` be the algebra of the letters `t_s₍₋ᵢ₎`, `x_a₍₋ᵢ₎`, `y_a₍₋ᵢ₎` (`LineFree K n p`). The twist
`T(V)` inverts the even letters `e_{u,m} = y_u₍₋ₘ₎`, `1 ≤ m ≤ α`; the classes of the inverse monomials of one mode `m`
form the top local cohomology of the polynomials in the letters `y_a₍₋ₘ₎`, which is dual to the polynomials in the dual
letters `x_a₍₋₍α₋ₘ₎₋₁₎` (local duality). This file describes this duality by derivatives: the dual letters
`x_a₍ₘ₋α₋₁₎`, `1 ≤ m ≤ α`, generate a polynomial algebra on which the letters `y_a₍₋ₘ₎`, `m ≤ α`, act as the
derivatives `(-1)^{|a|} ∂/∂x_a₍ₘ₋α₋₁₎`, and the class of `∏_j e_j^{-K_j-1}` corresponds to the vector

    B_K = ∏_j x_j^{K_j}/K_j! · ∏_{c odd, m ≤ α} x_c₍ₘ₋α₋₁₎,

where `x_j` is the dual letter of `e_j` (`dualBase`). The letters `y_a₍₋ₖ₎` with `k > α` are renamed to `y_a₍₋₍ₖ₋α₎₎`,
the letters `x_a₍₋w₋₁₎` with `w ≤ α` are set to zero, and the other letters are kept.

* `freeDeriv K n p g k`: the derivative with respect to the letter `g₍ₖ₎`; two derivatives supercommute
  (`freeDeriv_comm`), the matrix units act on them by the bracket (`lineDer_freeDeriv`).
* `dualOp K n p α g m`: the operator of the substitution that belongs to the letter `g₍ₘ₎`; these operators
  supercommute (`dualOp_comm`), so they define the substitution `dualSubst K n p α v₀` with the value `v₀` on `1`
  (`dualSubst_vac`, `dualSubst_op`). The matrix units act on the operators by the bracket (`lineDer_dualOp`).
* `rootPairs p α`, `dualWord`, `dualBase`: the inverted letters `(u, m)` in the order of the twist data, and the vectors
  `W_K = ∏_j x_j^{K_j} · ∏_{c odd, m ≤ α} x_c₍ₘ₋α₋₁₎` and `B_K = W_K / K!`.
* `lineDer_dualWord`, `lineDer_dualWord_eq`, `lineDer_dualBase`: **the matrix units on `B_K`**:
  `E_ab B_K = δ_ab α (-1)^{|a|} B_K - ∑_{j : u_j = b} (K_j + 1) y_a₍₋ₘⱼ₎ B_{K + δ_j}`, where `y_a₍₋ₘⱼ₎` acts by the
  substitution. It has the form of the action of the zero mode of `E_ab` on the class of `∏_j e_j^{-K_j-1}` given by
  the Ore formula, with the constant `α (-1)^{|a|}` of the flow (`absorptionMap_act_zero_towerDiv` compares the two).

*Proof of `lineDer_dualWord_eq`.* On the words in the dual letters the matrix unit `E_ab` acts as the derivation
`-(-1)^{(|a|+|b|)|a|} ∑_μ x_b₍μ₎ ∂/∂x_a₍μ₎` (`dualVector`), since both satisfy the same Leibniz rule
(`lineDer_dualWord`). For even `b` this is the right side, because `∂/∂x_a₍μ₎ (x_b₍μ₎ W) = δ_ab W + x_b₍μ₎ ∂/∂x_a₍μ₎ W`
and the terms `δ_ab W` cancel the constant. For odd `b` and `a ≠ b` the odd letter `x_b₍μ₎` commutes with the derivative
and annihilates `W_K`, which contains it; for `a = b` each mode contributes `x_a₍μ₎ ∂/∂x_a₍μ₎ W_K = W_K`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [DecidableEq I] {n : ℕ} {p : I → Parity}

/-! ### Derivatives -/

section Deriv

omit [Algebra ℚ K] [DecidableEq I] in
/-- The letters `t_s` are even. -/
@[simp] theorem linePar_inl (s : Fin n) : linePar n p (.inl s) = Parity.even := rfl

omit [Algebra ℚ K] [DecidableEq I] in
/-- The letters `x_a` have the parity of `a`. -/
@[simp] theorem linePar_inr_inl (a : I) : linePar n p (.inr (.inl a)) = p a := rfl

omit [Algebra ℚ K] [DecidableEq I] in
/-- The letters `y_a` have the parity of `a`. -/
@[simp] theorem linePar_inr_inr (a : I) : linePar n p (.inr (.inr a)) = p a := rfl

variable (K n p) in
/-- **The derivative with respect to the letter `g₍ₖ₎`** on the polynomials in the letters `t_s`, `x_a`, `y_a`: it
annihilates `1` and satisfies `∂(a₍ₘ₎v) = δ v + (-1)^{|g||a|} a₍ₘ₎ ∂v`, where `δ = 1` for `a₍ₘ₎ = g₍ₖ₎`. -/
def freeDeriv (g : Fin n ⊕ (I ⊕ I)) (k : ℤ) : Module.End K (LineFree K n p) :=
  (exists_letterDeriv (R := K) (par := linePar n p) g k).choose

/-- The derivative annihilates the polynomial `1`. -/
theorem freeDeriv_vac (g : Fin n ⊕ (I ⊕ I)) (k : ℤ) : freeDeriv K n p g k (Voa.vac _) = 0 :=
  (exists_letterDeriv (R := K) (par := linePar n p) g k).choose_spec.1

/-- **The Leibniz rule** for the derivative with respect to a letter. -/
theorem freeDeriv_op (g : Fin n ⊕ (I ⊕ I)) (k : ℤ) (a : Fin n ⊕ (I ⊕ I)) {m : ℤ} (hm : m < 0)
    (v : LineFree K n p) : freeDeriv K n p g k (Voa.op _ a m v) = (if a = g ∧ m = k then v else 0) +
      Parity.koszulSign K (linePar n p g) (linePar n p a) • Voa.op _ a m (freeDeriv K n p g k v) :=
  (exists_letterDeriv (R := K) (par := linePar n p) g k).choose_spec.2 a m v hm

/-- The derivative with respect to a letter commutes with the multiplication by another letter, up to the sign. -/
theorem freeDeriv_op_of_ne (g : Fin n ⊕ (I ⊕ I)) (k : ℤ) (a : Fin n ⊕ (I ⊕ I)) {m : ℤ} (hm : m < 0)
    (h : ¬(a = g ∧ m = k)) (v : LineFree K n p) : freeDeriv K n p g k (Voa.op _ a m v) =
      Parity.koszulSign K (linePar n p g) (linePar n p a) • Voa.op _ a m (freeDeriv K n p g k v) := by
  rw [freeDeriv_op g k a hm, ite_eq_right h, zero_add]

/-- **Two derivatives supercommute.** -/
theorem freeDeriv_comm (g g' : Fin n ⊕ (I ⊕ I)) (k k' : ℤ) (v : LineFree K n p) :
    freeDeriv K n p g k (freeDeriv K n p g' k' v) =
      Parity.koszulSign K (linePar n p g) (linePar n p g') • freeDeriv K n p g' k' (freeDeriv K n p g k v) := by
  refine Voa.linearMap_ext (f := freeDeriv K n p g k ∘ₗ freeDeriv K n p g' k')
    (g := Parity.koszulSign K (linePar n p g) (linePar n p g') • (freeDeriv K n p g' k' ∘ₗ freeDeriv K n p g k))
    ?_ (fun a m v hm hv => ?_) v
  · simp [freeDeriv_vac]
  · have hv' : freeDeriv K n p g k (freeDeriv K n p g' k' v) =
        Parity.koszulSign K (linePar n p g) (linePar n p g') • freeDeriv K n p g' k' (freeDeriv K n p g k v) := hv
    simp only [LinearMap.comp_apply, LinearMap.smul_apply]
    rw [freeDeriv_op _ _ _ hm, freeDeriv_op _ _ _ hm, map_add, map_add, map_smul, map_smul, freeDeriv_op _ _ _ hm,
      freeDeriv_op _ _ _ hm, hv']
    -- the signs, case by case
    split_ifs with h1 h2 h2
    · obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨rfl, rfl⟩ := h2
      generalize linePar n p a = πa at *
      rcases πa with _ | _ <;> simp [Parity.koszulSign]
    · obtain ⟨rfl, rfl⟩ := h1
      generalize linePar n p a = πa at *
      generalize linePar n p g = π at *
      rcases πa with _ | _ <;> rcases π with _ | _ <;> simp [Parity.koszulSign]
    · obtain ⟨rfl, rfl⟩ := h2
      generalize linePar n p a = πa at *
      generalize linePar n p g' = π' at *
      rcases πa with _ | _ <;> rcases π' with _ | _ <;> simp [Parity.koszulSign]
    · generalize linePar n p a = πa at *
      generalize linePar n p g = π at *
      generalize linePar n p g' = π' at *
      rcases πa with _ | _ <;> rcases π with _ | _ <;> rcases π' with _ | _ <;> simp [Parity.koszulSign]

omit [Algebra ℚ K] in
/-- A linear combination of letters of the parity `q` with the signs `(-1)^{r|c|}` is the linear combination times
`(-1)^{rq}`. -/
theorem linComb_koszulSign {G M : Type*} [AddCommGroup M] [Module K M] {par : G → Parity} {l : G →₀ K} {q : Parity}
    (hl : ∀ c ∈ l.support, par c = q) (r : Parity) (F : G → M) :
    Finsupp.linearCombination K (fun c => Parity.koszulSign K r (par c) • F c) l =
      Parity.koszulSign K r q • Finsupp.linearCombination K F l := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.smul_sum]
  exact Finsupp.sum_congr fun c hc => by rw [hl c hc, smul_comm]

omit [Algebra ℚ K] in
/-- A linear combination of a vector that occurs only for one letter. -/
private theorem linComb_ite_eq {G M : Type*} [AddCommGroup M] [Module K M] [DecidableEq G] (l : G →₀ K) (g₀ : G)
    (P : Prop) [Decidable P] (v : M) :
    Finsupp.linearCombination K (fun c => if c = g₀ ∧ P then v else 0) l = if P then l g₀ • v else 0 := by
  rw [Finsupp.linearCombination_apply]
  split_ifs with hP
  · simp only [hP, and_true]
    rw [Finsupp.sum, Finset.sum_eq_single g₀ (fun c _ hc => by rw [ite_eq_right hc, smul_zero])
      (fun h => by rw [Finsupp.notMem_support_iff.mp h, zero_smul]), ite_eq_left rfl]
  · simp [hP]

omit [Algebra ℚ K] in
/-- The coefficient of the letter `x_c` in the image of a letter under a matrix unit. -/
theorem lineAct_apply_inr_inl (x : I × I) (g : Fin n ⊕ (I ⊕ I)) (c : I) :
    lineAct K n p x g (.inr (.inl c)) =
      if g = .inr (.inl x.1) ∧ x.2 = c then -Parity.koszulSign K (p x.1 + p x.2) (p x.1) else 0 := by
  rcases g with s | c' | c'
  · simp [lineAct]
  · simp only [lineAct, Sum.inr.injEq, Sum.inl.injEq]
    by_cases h1 : x.1 = c'
    · subst h1
      by_cases h2 : x.2 = c
      · subst h2; simp
      · rw [ite_eq_left rfl, Finsupp.smul_apply, Finsupp.single_eq_of_ne (by simpa using Ne.symm h2), smul_zero,
          ite_eq_right (fun h => h2 h.2)]
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.1.symm), Finsupp.zero_apply]
  · simp only [lineAct]
    split_ifs <;> simp_all

/-- **The matrix units and the derivatives with respect to the letters `x_c`**: the supercommutator of `E_ab` with
`∂/∂x_c₍μ₎` is `δ_bc (-1)^{|a|+|b|} ∂/∂x_a₍μ₎`. -/
theorem lineDer_freeDeriv (x : I × I) (c : I) (μ : ℤ) (v : LineFree K n p) :
    lineDer K n p x (freeDeriv K n p (.inr (.inl c)) μ v) =
      Parity.koszulSign K (p x.1 + p x.2) (p c) • freeDeriv K n p (.inr (.inl c)) μ (lineDer K n p x v) +
        (if x.2 = c then sgn K (p x.1 + p x.2) else 0) • freeDeriv K n p (.inr (.inl x.1)) μ v := by
  refine Voa.linearMap_ext (f := lineDer K n p x ∘ₗ freeDeriv K n p (.inr (.inl c)) μ)
    (g := Parity.koszulSign K (p x.1 + p x.2) (p c) • (freeDeriv K n p (.inr (.inl c)) μ ∘ₗ lineDer K n p x) +
      (if x.2 = c then sgn K (p x.1 + p x.2) else 0) • freeDeriv K n p (.inr (.inl x.1)) μ) ?_
    (fun g m v hm hv => ?_) v
  · simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, freeDeriv_vac, lineDer_vac, map_zero,
      smul_zero, add_zero]
  · have hv' : lineDer K n p x (freeDeriv K n p (.inr (.inl c)) μ v) =
        Parity.koszulSign K (p x.1 + p x.2) (p c) • freeDeriv K n p (.inr (.inl c)) μ (lineDer K n p x v) +
          (if x.2 = c then sgn K (p x.1 + p x.2) else 0) • freeDeriv K n p (.inr (.inl x.1)) μ v := hv
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply]
    -- expand both sides with the Leibniz rules
    rw [freeDeriv_op _ _ _ hm]
    simp only [map_add, map_smul, lineDer_op, hv', map_linComb, freeDeriv_op _ _ _ hm, linComb_add,
      linComb_koszulSign (lineAct_par K n p x g), linComb_ite_eq, lineAct_apply_inr_inl, linePar_inr_inl,
      apply_ite (lineDer K n p x), map_zero]
    clear hv hv'
    obtain ⟨a, b⟩ := x
    simp only [ite_and, smul_add, smul_ite, smul_zero]
    -- the signs, case by case
    split_ifs <;> subst_vars <;> (try simp only [Sum.inr.injEq, Sum.inl.injEq] at *) <;> (try subst_vars) <;>
      (try simp only [linePar_inr_inl]) <;>
      (try generalize linePar n p g = πg) <;> (try generalize p c = πc) <;> (try generalize p a = πa) <;>
      generalize p b = πb <;> (try rcases πg with _ | _) <;> (try rcases πc with _ | _) <;>
      (try rcases πa with _ | _) <;> rcases πb with _ | _ <;> simp [Parity.koszulSign, sgn] <;> abel

end Deriv

/-! ### The operators of the substitution -/

section Subst

variable (K n p) (α : ℕ)

/-- **The operator of the substitution that belongs to the letter `g₍ₘ₎`.** The letters `t_s` are kept; the letters
`x_a₍₋w₋₁₎` are kept for `w > α` and mapped to zero for `w ≤ α`; the letters `y_a₍₋ₖ₎` are renamed to `y_a₍₋₍ₖ₋α₎₎`
for `k > α`, and for `k ≤ α` the letter `y_a₍₋ₖ₎` acts as the derivative `(-1)^{|a|} ∂/∂x_a₍₋₍α₋ₖ₎₋₁₎` with respect to
the dual letter. -/
def dualOp : Fin n ⊕ (I ⊕ I) → ℤ → Module.End K (LineFree K n p)
  | .inl s, m => Voa.op _ (.inl s) m
  | .inr (.inl a), m => if (α : ℤ) < -m - 1 then Voa.op _ (.inr (.inl a)) m else 0
  | .inr (.inr a), m => if (α : ℤ) < -m then Voa.op _ (.inr (.inr a)) (m + α)
      else sgn K (p a) • freeDeriv K n p (.inr (.inl a)) (-(α : ℤ) - m - 1)

variable {K n p α}

/-- The operator of a letter `t_s`. -/
theorem dualOp_inl (s : Fin n) (m : ℤ) : dualOp K n p α (.inl s) m = Voa.op _ (.inl s) m := rfl

/-- The operator of a letter `x_a`. -/
theorem dualOp_inr_inl (a : I) (m : ℤ) :
    dualOp K n p α (.inr (.inl a)) m = if (α : ℤ) < -m - 1 then Voa.op _ (.inr (.inl a)) m else 0 := rfl

/-- The operator of a letter `y_a`. -/
theorem dualOp_inr_inr (a : I) (m : ℤ) : dualOp K n p α (.inr (.inr a)) m = if (α : ℤ) < -m then
    Voa.op _ (.inr (.inr a)) (m + α) else sgn K (p a) • freeDeriv K n p (.inr (.inl a)) (-(α : ℤ) - m - 1) := rfl

omit [Algebra ℚ K] in
/-- Two signs of the same pair of parities in opposite order multiply to one. -/
theorem koszulSign_mul_comm (π π' : Parity) : Parity.koszulSign K π π' * Parity.koszulSign K π' π = 1 := by
  rw [Parity.koszulSign_comm K π', Parity.koszulSign_mul_self]

/-- A multiplication and a derivative with respect to a different letter supercommute. -/
theorem op_freeDeriv_comm (g g' : Fin n ⊕ (I ⊕ I)) {m : ℤ} (k : ℤ) (hm : m < 0) (h : ¬(g = g' ∧ m = k))
    (v : LineFree K n p) : Voa.op _ g m (freeDeriv K n p g' k v) =
      Parity.koszulSign K (linePar n p g) (linePar n p g') • freeDeriv K n p g' k (Voa.op _ g m v) := by
  rw [freeDeriv_op_of_ne g' k g hm h, smul_smul, koszulSign_mul_comm, one_smul]

/-- A multiplication and a multiple of a derivative with respect to a different letter supercommute. -/
theorem op_smul_freeDeriv_comm (g g' : Fin n ⊕ (I ⊕ I)) (c : K) {m : ℤ} (k : ℤ) (hm : m < 0) (h : ¬(g = g' ∧ m = k))
    (v : LineFree K n p) : Voa.op _ g m ((c • freeDeriv K n p g' k) v) =
      Parity.koszulSign K (linePar n p g) (linePar n p g') • (c • freeDeriv K n p g' k) (Voa.op _ g m v) := by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, op_freeDeriv_comm g g' k hm h, smul_comm]

/-- A multiple of a derivative and a multiplication by a different letter supercommute. -/
theorem smul_freeDeriv_op_comm (g g' : Fin n ⊕ (I ⊕ I)) (c : K) {m : ℤ} (k : ℤ) (hm : m < 0) (h : ¬(g = g' ∧ m = k))
    (v : LineFree K n p) : (c • freeDeriv K n p g' k) (Voa.op _ g m v) =
      Parity.koszulSign K (linePar n p g') (linePar n p g) • Voa.op _ g m ((c • freeDeriv K n p g' k) v) := by
  rw [op_smul_freeDeriv_comm g g' c k hm h, smul_smul, Parity.koszulSign_comm K (linePar n p g'),
    Parity.koszulSign_mul_self, one_smul]

/-- **The operators of the substitution supercommute.** -/
theorem dualOp_comm (g g' : Fin n ⊕ (I ⊕ I)) {m m' : ℤ} (hm : m < 0) (hm' : m' < 0) (v : LineFree K n p) :
    dualOp K n p α g m (dualOp K n p α g' m' v) =
      Parity.koszulSign K (linePar n p g) (linePar n p g') • dualOp K n p α g' m' (dualOp K n p α g m v) := by
  rcases g with s | a | a <;> rcases g' with s' | b | b <;>
    simp only [dualOp_inl, dualOp_inr_inl, dualOp_inr_inr, linePar_inl, linePar_inr_inl, linePar_inr_inr] <;>
    (try split_ifs) <;>
    (try simp only [LinearMap.zero_apply, map_zero, smul_zero])
  -- a multiplication and a derivative: the modes of the dual letters are at least `-α`
  all_goals first
    | exact comm_op_op _ _ _ _ _
    | exact op_smul_freeDeriv_comm _ _ _ _ hm (by
        intro h; simp only [Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, false_and] at h; omega) v
    | exact op_smul_freeDeriv_comm _ _ _ _ (by omega) (by
        intro h; simp only [Sum.inr.injEq, reduceCtorEq, false_and] at h) v
    | exact smul_freeDeriv_op_comm _ _ _ _ hm' (by
        intro h; simp only [Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, false_and] at h; omega) v
    | exact smul_freeDeriv_op_comm _ _ _ _ (by omega) (by
        intro h; simp only [Sum.inr.injEq, reduceCtorEq, false_and] at h) v
    | (rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul,
        freeDeriv_comm, linePar_inr_inl, linePar_inr_inl]; module)

omit [Algebra ℚ K] in
/-- The image of a letter `t_s` under a matrix unit is zero. -/
theorem lineAct_inl (x : I × I) (s : Fin n) : lineAct K n p x (.inl s) = 0 := rfl

omit [Algebra ℚ K] in
/-- The image of a letter `y_c` under a matrix unit. -/
theorem lineAct_inr_inr (x : I × I) (c : I) :
    lineAct K n p x (.inr (.inr c)) = if x.2 = c then Finsupp.single (.inr (.inr x.1)) 1 else 0 := rfl

omit [Algebra ℚ K] in
/-- The image of a letter `x_c` under a matrix unit. -/
theorem lineAct_inr_inl (x : I × I) (c : I) : lineAct K n p x (.inr (.inl c)) =
    if x.1 = c then -Parity.koszulSign K (p x.1 + p x.2) (p c) • Finsupp.single (.inr (.inl x.2)) 1 else 0 := rfl

/-- **The matrix units and the operators of the substitution**: the supercommutator of `E_ab` with the operator of a
letter is the operator of the image of the letter. -/
theorem lineDer_dualOp (x : I × I) (g : Fin n ⊕ (I ⊕ I)) (m : ℤ) (v : LineFree K n p) :
    lineDer K n p x (dualOp K n p α g m v) =
      Parity.koszulSign K (p x.1 + p x.2) (linePar n p g) • dualOp K n p α g m (lineDer K n p x v) +
        Finsupp.linearCombination K (fun c => dualOp K n p α c m v) (lineAct K n p x g) := by
  rcases g with s | c | c
  · rw [dualOp_inl, lineDer_op, lineAct_inl, map_zero, map_zero]
  · rw [dualOp_inr_inl, lineAct_inr_inl]
    split_ifs with h1 h2 h2
    · rw [lineDer_op, lineAct_inr_inl, ite_eq_left h2, map_smul, map_smul, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, dualOp_inr_inl, ite_eq_left h1]
    · rw [lineDer_op, lineAct_inr_inl, ite_eq_right h2, map_zero, map_zero]
    · rw [LinearMap.zero_apply, map_zero, LinearMap.zero_apply, smul_zero, zero_add, map_smul,
        Finsupp.linearCombination_single, dualOp_inr_inl, ite_eq_right h1, LinearMap.zero_apply, smul_zero, smul_zero]
    · rw [LinearMap.zero_apply, map_zero, LinearMap.zero_apply, smul_zero, zero_add, map_zero]
  · rw [dualOp_inr_inr, lineAct_inr_inr]
    split_ifs with h1 h2 h2
    · rw [lineDer_op, lineAct_inr_inr, ite_eq_left h2, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, one_smul, one_smul, dualOp_inr_inr, ite_eq_left h1]
    · rw [lineDer_op, lineAct_inr_inr, ite_eq_right h2, map_zero, map_zero]
    · -- the derivative: the bracket gives the derivative with respect to `x_a`
      subst h2
      rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, lineDer_freeDeriv, ite_eq_left rfl,
        Finsupp.linearCombination_single, one_smul, dualOp_inr_inr, ite_eq_right h1, LinearMap.smul_apply,
        linePar_inr_inr, smul_add, smul_smul, smul_smul, sgn_add, ← mul_assoc,
        mul_comm (sgn K (p x.2)) (sgn K (p x.1)), mul_assoc, sgn_mul_self, mul_one, mul_comm (sgn K (p x.2)),
        ← smul_smul]
    · rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, lineDer_freeDeriv, ite_eq_right h2, zero_smul,
        add_zero, map_zero, add_zero, linePar_inr_inr, smul_comm]

variable (K n p α) in
/-- The substitution exists. -/
theorem exists_dualSubst (v₀ : LineFree K n p) : ∃ Λ : LineFree K n p →ₗ[K] LineFree K n p,
    Λ (Voa.vac _) = v₀ ∧ ∀ g m v, m < 0 → Λ (Voa.op _ g m v) = dualOp K n p α g m (Λ v) :=
  exists_freeLift (dualOp K n p α) (fun a b _ _ hm hm' v => dualOp_comm a b hm hm' v) v₀

variable (K n p α) in
/-- **The substitution with the value `v₀` on `1`**: the linear map that replaces the letters by the operators
`dualOp` and applies them to `v₀`. -/
def dualSubst (v₀ : LineFree K n p) : LineFree K n p →ₗ[K] LineFree K n p := (exists_dualSubst K n p α v₀).choose

/-- The substitution on the polynomial `1`. -/
theorem dualSubst_vac (v₀ : LineFree K n p) : dualSubst K n p α v₀ (Voa.vac _) = v₀ :=
  (exists_dualSubst K n p α v₀).choose_spec.1

/-- The substitution on the product with a letter. -/
theorem dualSubst_op (v₀ : LineFree K n p) (g : Fin n ⊕ (I ⊕ I)) {m : ℤ} (hm : m < 0) (v : LineFree K n p) :
    dualSubst K n p α v₀ (Voa.op _ g m v) = dualOp K n p α g m (dualSubst K n p α v₀ v) :=
  (exists_dualSubst K n p α v₀).choose_spec.2 g m v hm

/-- The substitution depends linearly on its value on `1`. -/
theorem dualSubst_add_smul (v₀ v₁ : LineFree K n p) (c : K) (v : LineFree K n p) :
    dualSubst K n p α (v₀ + c • v₁) v = dualSubst K n p α v₀ v + c • dualSubst K n p α v₁ v := by
  refine Voa.linearMap_ext (f := dualSubst K n p α (v₀ + c • v₁))
    (g := dualSubst K n p α v₀ + c • dualSubst K n p α v₁) ?_ (fun g m v hm hv => ?_) v
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, dualSubst_vac]
  · have hv' : dualSubst K n p α (v₀ + c • v₁) v = dualSubst K n p α v₀ v + c • dualSubst K n p α v₁ v := hv
    simp only [LinearMap.add_apply, LinearMap.smul_apply, dualSubst_op _ _ hm, hv', map_add, map_smul]

/-- The substitution with the value zero on `1` is zero. -/
theorem dualSubst_zero (v : LineFree K n p) : dualSubst K n p α 0 v = 0 := by
  have h := dualSubst_add_smul (α := α) (0 : LineFree K n p) 0 1 v
  simp only [one_smul, add_zero] at h
  exact left_eq_add.mp h

end Subst

/-! ### Words with odd letters -/

section Words

omit [DecidableEq I] in
/-- A word that contains an odd letter is annihilated by the multiplication with this letter. -/
theorem op_word_eq_zero_of_mem (y : (Fin n ⊕ (I ⊕ I)) × ℤ) (hy : linePar n p y.1 = Parity.odd) :
    ∀ {l : List ((Fin n ⊕ (I ⊕ I)) × ℤ)}, y ∈ l →
      Voa.op (commOPE K (linePar n p)) y.1 y.2 (Voa.word (commOPE K (linePar n p)) l) = 0
  | z :: l, h => by
    have : CharZero K := algebraRat.charZero K
    rw [Voa.word_cons]
    rcases List.mem_cons.mp h with rfl | h
    · -- the square of an odd letter vanishes
      have e := comm_op_op (R := K) (par := linePar n p) y.1 y.1 y.2 y.2 (Voa.word _ l)
      rw [hy, Parity.koszulSign_odd_odd, neg_one_smul, eq_neg_iff_add_eq_zero, ← two_smul K] at e
      exact (smul_eq_zero.mp e).resolve_left two_ne_zero
    · rw [comm_op_op, op_word_eq_zero_of_mem y hy h, map_zero, smul_zero]

end Words

/-! ### Exponents -/

section Exponents

/-- **Induction on the exponents**: a property of the families of exponents that holds for `0` and is preserved by
raising one exponent by one holds for all families. -/
theorem exponent_induction {r : ℕ} {P : (Fin r → ℕ) → Prop} (h0 : P 0)
    (hs : ∀ k i, P k → P (k + Pi.single i 1)) : ∀ k, P k := by
  -- induction on the sum of the exponents
  suffices h : ∀ N k, ∑ i, k i = N → P k from fun k => h _ k rfl
  intro N
  induction N with
  | zero =>
    intro k hk
    have : k = 0 := funext fun i => by
      have := Finset.sum_eq_zero_iff.mp hk i (Finset.mem_univ i)
      simpa using this
    exact this ▸ h0
  | succ N ih =>
    intro k hk
    obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
      by_contra h
      push Not at h
      simp [h] at hk
    have e : k = (k - Pi.single i 1) + Pi.single i 1 := funext fun j => by
      by_cases hj : j = i
      · subst hj; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
      · simp [Pi.single_eq_of_ne hj]
    rw [e]
    refine hs _ i (ih _ ?_)
    have h1 := congrArg (fun k : Fin r → ℕ => ∑ j, k j) e
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single'] at h1
    simp only [Finset.mem_univ, ite_true] at h1
    omega

end Exponents

/-! ### The vectors of the inverted letters -/

section Base

variable [Fintype I] (p) (α : ℕ)

/-- The mode `m - α - 1` of the dual letter `x_a₍₋₍α₋ₘ₎₋₁₎` that belongs to the mode `-m` of the letter `y_a`. -/
def dualMode (m : ℕ) : ℤ := (m : ℤ) - α - 1

variable (n) in
/-- The word of the dual letters `x_c₍₋₍α₋ₘ₎₋₁₎` of the odd indices `c` and the modes `1 ≤ m ≤ α`. -/
def oddDualWord : List ((Fin n ⊕ (I ⊕ I)) × ℤ) :=
  (oddIndices p).flatMap fun c => (List.range α).map fun i => (.inr (.inl c.1), dualMode α (i + 1))

variable (K n)

/-- The multiplication by the dual letter `x_j` of the inverted letter `j`. -/
def dualRootOp (j : Fin (rootPairs p α).length) : Module.End K (LineFree K n p) :=
  Voa.op (commOPE K (linePar n p)) (.inr (.inl ((rootPairs p α).get j).1.1)) (dualMode α ((rootPairs p α).get j).2)

/-- **The vector `W_K = ∏_j x_j^{K_j} ∏_{c odd, m ≤ α} x_c₍₋₍α₋ₘ₎₋₁₎`.** -/
def dualWord (k : Fin (rootPairs p α).length → ℕ) : LineFree K n p :=
  (List.ofFn fun j => dualRootOp K n p α j ^ k j).prod (Voa.word _ (oddDualWord n p α))

/-- **The vector `B_K = W_K / K!`**, `K! = ∏_j K_j!`, which corresponds to the class of `∏_j e_j^{-K_j-1}`. -/
def dualBase (k : Fin (rootPairs p α).length → ℕ) : LineFree K n p :=
  (∏ j, ((k j).factorial : K)⁻¹) • dualWord K n p α k

end Base

/-! ### The matrix units on the vectors of the inverted letters -/

section BaseAction

variable [Fintype I] {α : ℕ}

omit [Algebra ℚ K] [DecidableEq I] [Fintype I] in
/-- The modes of the dual letters are negative. -/
theorem dualMode_neg {m : ℕ} (hm : m ≤ α) : dualMode α m < 0 := by
  unfold dualMode; omega

omit [Algebra ℚ K] [DecidableEq I] [Fintype I] in
/-- Different modes have different dual modes. -/
theorem dualMode_inj {m m' : ℕ} : dualMode α m = dualMode α m' ↔ m = m' := by
  unfold dualMode; omega

omit [Algebra ℚ K] [DecidableEq I] in
/-- The inverted letters `(u, m)` have the modes `1 ≤ m ≤ α`. -/
theorem mem_rootPairs {x : {u : I // p u = Parity.even} × ℕ} : x ∈ rootPairs p α ↔ 1 ≤ x.2 ∧ x.2 ≤ α := by
  obtain ⟨u, m⟩ := x
  simp only [rootPairs, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨u', -, i, hi, rfl, rfl⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨u, Finset.mem_toList.mpr (Finset.mem_univ u), m - 1, by omega, rfl, by omega⟩

omit [Algebra ℚ K] [DecidableEq I] in
/-- The inverted letters are pairwise different. -/
theorem nodup_rootPairs : (rootPairs p α).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun u _ => List.nodup_range.map fun i j h => by simpa using h, ?_⟩
  refine (Finset.nodup_toList _).imp fun {u u'} huu' => ?_
  refine List.disjoint_left.mpr fun x hx hx' => huu' ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  obtain ⟨i', -, e⟩ := List.mem_map.mp hx'
  exact (congrArg Prod.fst e).symm

omit [Algebra ℚ K] [DecidableEq I] in
/-- The dual letters of two inverted letters coincide only for the same inverted letter. -/
theorem dualLetter_inj {i j : Fin (rootPairs p α).length} :
    ((.inr (.inl ((rootPairs p α).get i).1.1) : Fin n ⊕ (I ⊕ I)) = .inr (.inl ((rootPairs p α).get j).1.1) ∧
      dualMode α ((rootPairs p α).get i).2 = dualMode α ((rootPairs p α).get j).2) ↔ i = j := by
  constructor
  · rintro ⟨h1, h2⟩
    have e1 : ((rootPairs p α).get i).1 = ((rootPairs p α).get j).1 := Subtype.ext (by simpa using h1)
    have e2 : ((rootPairs p α).get i).2 = ((rootPairs p α).get j).2 := dualMode_inj.mp h2
    exact (nodup_rootPairs (p := p)).get_inj_iff.mp (Prod.ext e1 e2)
  · rintro rfl
    exact ⟨rfl, rfl⟩

omit [DecidableEq I] in
/-- The multiplications by the dual letters of the inverted letters commute: these letters are even. -/
theorem commute_dualRootOp (i j : Fin (rootPairs p α).length) :
    Commute (dualRootOp K n p α i) (dualRootOp K n p α j) := LinearMap.ext fun v => by
  change Voa.op _ _ _ (Voa.op _ _ _ v) = Voa.op _ _ _ (Voa.op _ _ _ v)
  rw [comm_op_op, linePar_inr_inl, ((rootPairs p α).get i).1.2, Parity.koszulSign_even_left, one_smul]

omit [DecidableEq I] in
/-- **The multiplication by `x_j` raises the exponent of `x_j` by one.** -/
theorem dualRootOp_dualWord (j : Fin (rootPairs p α).length) (k : Fin (rootPairs p α).length → ℕ) :
    dualRootOp K n p α j (dualWord K n p α k) = dualWord K n p α (k + Pi.single j 1) := by
  unfold dualWord
  rw [← mul_apply_eq_comp, mul_ofFn_pow_prod _ (fun a b => commute_dualRootOp a b) j k]

omit [Fintype I] in
/-- A derivative annihilates a word in which its letter does not occur. -/
theorem freeDeriv_word_eq_zero (g : Fin n ⊕ (I ⊕ I)) (k : ℤ) :
    ∀ {l : List ((Fin n ⊕ (I ⊕ I)) × ℤ)}, (∀ y ∈ l, y.2 < 0 ∧ y ≠ (g, k)) →
      freeDeriv K n p g k (Voa.word (commOPE K (linePar n p)) l) = 0
  | [], _ => freeDeriv_vac g k
  | y :: l, h => by
    obtain ⟨⟨hy, hne⟩, h'⟩ := List.forall_mem_cons.mp h
    rw [Voa.word_cons, freeDeriv_op_of_ne g k y.1 hy (fun e => hne (Prod.ext e.1 e.2)),
      freeDeriv_word_eq_zero g k h', map_zero, smul_zero]

omit [DecidableEq I] in
/-- The letters of the word of the odd dual letters. -/
theorem mem_oddDualWord {y : (Fin n ⊕ (I ⊕ I)) × ℤ} (hy : y ∈ oddDualWord n p α) :
    ∃ c : I, p c = Parity.odd ∧ ∃ i < α, y = (.inr (.inl c), dualMode α (i + 1)) := by
  obtain ⟨c, -, hc⟩ := List.mem_flatMap.mp hy
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
  exact ⟨c.1, c.2, i, List.mem_range.mp hi, rfl⟩

omit [DecidableEq I] in
/-- The vector `W_0` is the product of the odd dual letters. -/
theorem dualWord_zero : dualWord K n p α 0 = Voa.word _ (oddDualWord n p α) := by
  unfold dualWord
  simp [pow_zero]

/-- **The derivative with respect to `x_j` lowers the exponent of `x_j` by one**: `∂_j W_K = K_j W_{K - δ_j}`. -/
theorem freeDeriv_dualWord (j : Fin (rootPairs p α).length) (k : Fin (rootPairs p α).length → ℕ) :
    freeDeriv K n p (.inr (.inl ((rootPairs p α).get j).1.1)) (dualMode α ((rootPairs p α).get j).2)
      (dualWord K n p α k) = (k j : K) • dualWord K n p α (k - Pi.single j 1) := by
  have hj := mem_rootPairs.mp (List.get_mem (rootPairs p α) j)
  induction k using exponent_induction with
  | h0 =>
    -- the odd dual letters are different from `x_j`
    rw [Pi.zero_apply, Nat.cast_zero, zero_smul, dualWord_zero]
    refine freeDeriv_word_eq_zero (K := K) (n := n) (p := p) _ _ ?_
    intro y hy
    obtain ⟨c, hc, i, hi, rfl⟩ := mem_oddDualWord (n := n) (p := p) (α := α) hy
    refine ⟨dualMode_neg (α := α) (by omega), fun e => ?_⟩
    have e1 : c = ((rootPairs p α).get j).1.1 := by simpa using congrArg Prod.fst e
    rw [e1, ((rootPairs p α).get j).1.2] at hc
    exact Parity.noConfusion hc
  | hs k i ih =>
    have hi := mem_rootPairs.mp (List.get_mem (rootPairs p α) i)
    rw [← dualRootOp_dualWord, dualRootOp, freeDeriv_op _ _ _ (dualMode_neg hi.2), ih, linePar_inr_inl,
      ((rootPairs p α).get j).1.2, Parity.koszulSign_even_left, one_smul, map_smul, ← dualRootOp,
      dualRootOp_dualWord]
    by_cases hij : i = j
    · subst hij
      have e1 : k + Pi.single i 1 - Pi.single i 1 = k := funext fun t => by simp
      rw [ite_eq_left (dualLetter_inj.mpr rfl), e1, Pi.add_apply, Pi.single_eq_same, Nat.cast_add, Nat.cast_one,
        add_smul, one_smul, add_comm]
      rcases Nat.eq_zero_or_pos (k i) with h0 | hpos
      · rw [h0, Nat.cast_zero, zero_smul, zero_smul]
      · have e2 : k - Pi.single i 1 + Pi.single i 1 = k := funext fun t => by
          by_cases ht : t = i
          · subst ht; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
          · simp [Pi.single_eq_of_ne ht]
        rw [e2]
    · rw [ite_eq_right (fun h => hij (dualLetter_inj.mp h)), zero_add, Pi.add_apply,
        Pi.single_eq_of_ne (Ne.symm hij), add_zero]
      congr 2
      funext t
      by_cases ht : t = i
      · subst ht; simp [Pi.single_eq_of_ne hij]
      · by_cases htj : t = j
        · subst htj; simp [Pi.single_eq_of_ne (Ne.symm hij)]
        · simp [Pi.single_eq_of_ne ht, Pi.single_eq_of_ne htj]

omit [DecidableEq I] in
/-- **An odd dual letter annihilates `W_K`**, because `W_K` contains it. -/
theorem op_odd_dualWord {c : I} (hc : p c = Parity.odd) {i : ℕ} (hi : i < α) (k : Fin (rootPairs p α).length → ℕ) :
    Voa.op (commOPE K (linePar n p)) (.inr (.inl c)) (dualMode α (i + 1)) (dualWord K n p α k) = 0 := by
  induction k using exponent_induction with
  | h0 =>
    rw [dualWord_zero]
    refine op_word_eq_zero_of_mem ((.inr (.inl c)), dualMode α (i + 1)) hc ?_
    exact List.mem_flatMap.mpr ⟨⟨c, hc⟩, Finset.mem_toList.mpr (Finset.mem_univ _),
      List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩⟩
  | hs k j ih =>
    rw [← dualRootOp_dualWord, dualRootOp, comm_op_op, ih, map_zero, smul_zero]

variable (K n p α) in
/-- **The matrix unit `E_ab` on the dual letters as a vector field**:
`-(-1)^{(|a|+|b|)|a|} ∑_{m ≤ α} x_b₍μₘ₎ ∂/∂x_a₍μₘ₎`, where `μ_m = m - α - 1` are the modes of the dual letters. -/
def dualVector (x : I × I) : Module.End K (LineFree K n p) :=
  -(Parity.koszulSign K (p x.1 + p x.2) (p x.1)) • ∑ i ∈ Finset.range α,
    Voa.op (commOPE K (linePar n p)) (.inr (.inl x.2)) (dualMode α (i + 1)) ∘ₗ
      freeDeriv K n p (.inr (.inl x.1)) (dualMode α (i + 1))

omit [Fintype I] in
/-- **The vector field `dualVector` on the dual letters** satisfies the Leibniz rule of the matrix unit. -/
theorem dualVector_op (x : I × I) (c : I) {i : ℕ} (hi : i < α) (v : LineFree K n p) :
    dualVector K n p α x (Voa.op _ (.inr (.inl c)) (dualMode α (i + 1)) v) =
      Parity.koszulSign K (p x.1 + p x.2) (p c) •
          Voa.op _ (.inr (.inl c)) (dualMode α (i + 1)) (dualVector K n p α x v) +
        Finsupp.linearCombination K (fun c' => Voa.op (commOPE K (linePar n p)) c' (dualMode α (i + 1)) v)
          (lineAct K n p x (.inr (.inl c))) := by
  have hμ : dualMode α (i + 1) < 0 := dualMode_neg (by omega)
  set s := Parity.koszulSign K (p x.1 + p x.2) (p x.1) with hs
  set sv := ∑ i' ∈ Finset.range α, Voa.op (commOPE K (linePar n p)) (.inr (.inl x.2)) (dualMode α (i' + 1))
    (freeDeriv K n p (.inr (.inl x.1)) (dualMode α (i' + 1)) v)
  have hv : dualVector K n p α x v = -s • sv := by
    simp only [dualVector, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, sv, s]
  -- the left side: the derivative of the letter itself, and the letters supercommute
  have hL : dualVector K n p α x (Voa.op _ (.inr (.inl c)) (dualMode α (i + 1)) v) =
      -s • (if c = x.1 then Voa.op _ (.inr (.inl x.2)) (dualMode α (i + 1)) v else 0) +
        (-s * (Parity.koszulSign K (p x.1) (p c) * Parity.koszulSign K (p x.2) (p c))) •
          Voa.op _ (.inr (.inl c)) (dualMode α (i + 1)) sv := by
    simp only [dualVector, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      freeDeriv_op _ _ _ hμ, map_add, map_smul, Finset.sum_add_distrib, linePar_inr_inl, Sum.inr.injEq,
      Sum.inl.injEq, dualMode_inj, Nat.add_right_cancel_iff, comm_op_op (Sum.inr (Sum.inl x.2)) (Sum.inr (Sum.inl c)),
      smul_add, smul_smul, ← Finset.smul_sum, sv, map_sum, s]
    congr 1
    by_cases hc : c = x.1
    · simp only [hc, true_and, apply_ite, map_zero, ite_true]
      rw [Finset.sum_ite_eq (Finset.range α) i, ite_eq_left (Finset.mem_range.mpr hi)]
    · simp [hc]
  rw [hL, hv, lineAct_inr_inl, map_smul, smul_smul]
  by_cases hc : x.1 = c
  · subst hc
    simp only [ite_true, map_smul, Finsupp.linearCombination_single, one_smul, Parity.koszulSign_add_left]
    rw [hs, Parity.koszulSign_add_left]
    module
  · simp only [Ne.symm hc, hc, ite_false, map_zero, smul_zero, zero_add, add_zero, Parity.koszulSign_add_left]
    module

omit [Fintype I] in
/-- The vector field `dualVector` annihilates `1`. -/
theorem dualVector_vac (x : I × I) : dualVector K n p α x (Voa.vac _) = 0 := by
  simp [dualVector, freeDeriv_vac]

/-- **On `W_K` the matrix unit `E_ab` acts as the vector field `dualVector`**: both satisfy the same Leibniz rule
with respect to the dual letters. -/
theorem lineDer_dualWord (x : I × I) (k : Fin (rootPairs p α).length → ℕ) :
    lineDer K n p x (dualWord K n p α k) = dualVector K n p α x (dualWord K n p α k) := by
  have key : ∀ (c : I) {i : ℕ}, i < α → ∀ w : LineFree K n p, lineDer K n p x w = dualVector K n p α x w →
      lineDer K n p x (Voa.op _ (.inr (.inl c)) (dualMode α (i + 1)) w) =
        dualVector K n p α x (Voa.op _ (.inr (.inl c)) (dualMode α (i + 1)) w) := fun c i hi w hw => by
    rw [lineDer_op, dualVector_op x c hi, hw, linePar_inr_inl]
  induction k using exponent_induction with
  | h0 =>
    rw [dualWord_zero]
    -- the word of the odd dual letters
    have h : ∀ l : List ((Fin n ⊕ (I ⊕ I)) × ℤ), (∀ y ∈ l, y ∈ oddDualWord n p α) →
        lineDer K n p x (Voa.word (commOPE K (linePar n p)) l) =
          dualVector K n p α x (Voa.word (commOPE K (linePar n p)) l) := by
      intro l
      induction l with
      | nil => intro _; rw [Voa.word_nil, lineDer_vac, dualVector_vac]
      | cons y l ih =>
        intro hl
        obtain ⟨hy, hl'⟩ := List.forall_mem_cons.mp hl
        obtain ⟨c, -, i, hi, rfl⟩ := mem_oddDualWord (n := n) (p := p) (α := α) hy
        rw [Voa.word_cons]
        exact key c hi _ (ih hl')
    exact h _ fun y hy => hy
  | hs k j ih =>
    have hj := mem_rootPairs.mp (List.get_mem (rootPairs p α) j)
    rw [← dualRootOp_dualWord, dualRootOp]
    obtain ⟨m, hm⟩ : ∃ m, ((rootPairs p α).get j).2 = m + 1 := ⟨_, (Nat.sub_add_cancel hj.1).symm⟩
    rw [hm]
    exact key _ (by omega) _ ih

omit [Algebra ℚ K] [DecidableEq I] [Fintype I] in
/-- The sum of the values on the list `0, …, α - 1` is the sum over `Finset.range α`. -/
theorem sum_map_range_eq {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

omit [Algebra ℚ K] in
/-- **A sum over the inverted letters with the index `b`**: for even `b` it runs over the modes `1 ≤ m ≤ α`, and for
odd `b` it is empty. -/
theorem sum_rootPairs {M : Type*} [AddCommMonoid M] (b : I) (F : ℕ → M) :
    ∑ j : Fin (rootPairs p α).length, (if ((rootPairs p α).get j).1.1 = b then F ((rootPairs p α).get j).2 else 0) =
      if p b = Parity.even then ∑ i ∈ Finset.range α, F (i + 1) else 0 := by
  have e := Fin.sum_univ_fun_getElem (rootPairs p α)
    (fun x : {u : I // p u = Parity.even} × ℕ => if x.1.1 = b then F x.2 else 0)
  simp only [List.get_eq_getElem] at e ⊢
  rw [e, rootPairs, sum_map_flatMap, evenIndices]
  simp only [List.map_map, Function.comp_def, sum_map_range_eq]
  rw [Finset.sum_map_toList (Finset.univ : Finset {u : I // p u = Parity.even})
    (fun u => ∑ i ∈ Finset.range α, if u.1 = b then F (i + 1) else 0)]
  split_ifs with hb
  · rw [Finset.sum_eq_single ⟨b, hb⟩ (fun u _ hu => ?_) (fun h => absurd (Finset.mem_univ _) h)]
    · simp
    · have : u.1 ≠ b := fun h => hu (Subtype.ext h)
      simp [this]
  · refine Finset.sum_eq_zero fun u _ => ?_
    have : u.1 ≠ b := fun h => hb (h ▸ u.2)
    simp [this]

omit [Algebra ℚ K] [DecidableEq I] [Fintype I] in
/-- The sign of a parity with itself. -/
theorem koszulSign_self (π : Parity) : Parity.koszulSign K π π = sgn K π := by cases π <;> rfl

omit [Fintype I] in
/-- **The Euler identity for an odd letter**: if `x` is odd and `x · W = 0`, then `x ∂_x W = W`. -/
theorem op_freeDeriv_of_odd (g : Fin n ⊕ (I ⊕ I)) (hg : linePar n p g = Parity.odd) {μ : ℤ} (hμ : μ < 0)
    {w : LineFree K n p} (hw : Voa.op _ g μ w = 0) : Voa.op _ g μ (freeDeriv K n p g μ w) = w := by
  have h := freeDeriv_op g μ g hμ w
  rw [hw, map_zero, ite_eq_left ⟨rfl, rfl⟩, hg, Parity.koszulSign_odd_odd, neg_one_smul] at h
  exact (add_neg_eq_zero.mp h.symm).symm

/-- **The matrix units on `W_K`**:
`E_ab W_K = δ_ab α (-1)^{|a|} W_K - ∑_{j : u_j = b} (-1)^{|a|} ∂/∂x_a₍μⱼ₎ (x_j W_K)`. -/
theorem lineDer_dualWord_eq (x : I × I) (k : Fin (rootPairs p α).length → ℕ) :
    lineDer K n p x (dualWord K n p α k) =
      (if x.1 = x.2 then (α : K) * sgn K (p x.1) else 0) • dualWord K n p α k -
        ∑ j, if ((rootPairs p α).get j).1.1 = x.2 then (sgn K (p x.1) • freeDeriv K n p (.inr (.inl x.1))
          (dualMode α ((rootPairs p α).get j).2)) (dualRootOp K n p α j (dualWord K n p α k)) else 0 := by
  obtain ⟨a, b⟩ := x
  -- the sum over the inverted letters with the index `b`
  have hsum : (∑ j, if ((rootPairs p α).get j).1.1 = b then (sgn K (p a) • freeDeriv K n p (.inr (.inl a))
      (dualMode α ((rootPairs p α).get j).2)) (dualRootOp K n p α j (dualWord K n p α k)) else 0) =
      if p b = Parity.even then ∑ i ∈ Finset.range α, sgn K (p a) • freeDeriv K n p (.inr (.inl a))
        (dualMode α (i + 1)) (Voa.op _ (.inr (.inl b)) (dualMode α (i + 1)) (dualWord K n p α k)) else 0 := by
    rw [← sum_rootPairs (p := p) (α := α) b (fun m => sgn K (p a) • freeDeriv K n p (.inr (.inl a))
      (dualMode α m) (Voa.op _ (.inr (.inl b)) (dualMode α m) (dualWord K n p α k)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [dualRootOp, h, LinearMap.smul_apply]
    · rfl
  rw [lineDer_dualWord, hsum]
  simp only [dualVector, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
  have hμ : ∀ i ∈ Finset.range α, dualMode α (i + 1) < 0 := fun i hi =>
    dualMode_neg (by have := Finset.mem_range.mp hi; omega)
  split_ifs with hab hb hb
  · -- `a = b` even: the Euler identity for the even letters
    subst hab
    have h : ∀ i ∈ Finset.range α, sgn K (p a) • freeDeriv K n p (.inr (.inl a)) (dualMode α (i + 1))
        (Voa.op _ (.inr (.inl a)) (dualMode α (i + 1)) (dualWord K n p α k)) = sgn K (p a) • dualWord K n p α k +
          sgn K (p a) • Voa.op _ (.inr (.inl a)) (dualMode α (i + 1))
            (freeDeriv K n p (.inr (.inl a)) (dualMode α (i + 1)) (dualWord K n p α k)) := fun i hi => by
      rw [freeDeriv_op _ _ _ (hμ i hi), ite_eq_left ⟨rfl, rfl⟩, linePar_inr_inl, hb, Parity.koszulSign_even_left,
        one_smul, smul_add]
    rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, ← Finset.smul_sum, hb,
      sgn_even, Parity.add_self, Parity.koszulSign_even_left, ← Nat.cast_smul_eq_nsmul K]
    module
  · -- `a = b` odd: the Euler identity for the odd letters
    subst hab
    have hb' : linePar n p (.inr (.inl a)) = Parity.odd := by
      rw [linePar_inr_inl]; cases h : p a <;> simp_all
    rw [Finset.sum_congr rfl fun i hi => op_freeDeriv_of_odd _ hb' (hμ i hi) (op_odd_dualWord (by simpa using hb')
      (Finset.mem_range.mp hi) k)]
    simp only [Parity.add_self, Parity.koszulSign_even_left, Finset.sum_const, Finset.card_range, sub_zero]
    rw [show p a = Parity.odd by simpa using hb', sgn_odd, ← Nat.cast_smul_eq_nsmul K]
    module
  · -- `a ≠ b`, `b` even
    have h : ∀ i ∈ Finset.range α, sgn K (p a) • freeDeriv K n p (.inr (.inl a)) (dualMode α (i + 1))
        (Voa.op _ (.inr (.inl b)) (dualMode α (i + 1)) (dualWord K n p α k)) = sgn K (p a) •
          Voa.op _ (.inr (.inl b)) (dualMode α (i + 1))
            (freeDeriv K n p (.inr (.inl a)) (dualMode α (i + 1)) (dualWord K n p α k)) := fun i hi => by
      rw [freeDeriv_op _ _ _ (hμ i hi), ite_eq_right (fun h => hab (by simpa using h.1.symm)), zero_add,
        linePar_inr_inl, linePar_inr_inl, hb, Parity.koszulSign_even_right, one_smul]
    rw [Finset.sum_congr rfl h, ← Finset.smul_sum, Parity.koszulSign_add_left, hb, Parity.koszulSign_even_left,
      mul_one, koszulSign_self, zero_smul, zero_sub, neg_smul]
  · -- `a ≠ b`, `b` odd: the odd letter `x_b` annihilates `W_K`
    have hb' : p b = Parity.odd := by cases h : p b <;> simp_all
    rw [Finset.sum_eq_zero fun i hi => by
      rw [op_freeDeriv_comm _ _ _ (hμ i hi) (fun h => hab (by simpa using h.1.symm)),
        op_odd_dualWord hb' (Finset.mem_range.mp hi) k, map_zero, smul_zero]]
    simp

omit [DecidableEq I] in
/-- The factor `1/K!` of the exponents `K + δ_j`, times `K_j + 1`, is the factor of `K`. -/
theorem prod_factorial_add_single (k : Fin (rootPairs p α).length → ℕ) (j : Fin (rootPairs p α).length) :
    ((k j : K) + 1) * ∏ i, (((k + Pi.single j 1 : Fin (rootPairs p α).length → ℕ) i).factorial : K)⁻¹ =
      ∏ i, ((k i).factorial : K)⁻¹ := by
  have : CharZero K := algebraRat.charZero K
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have e : ∏ i ∈ Finset.univ.erase j,
      (((k + Pi.single j 1 : Fin (rootPairs p α).length → ℕ) i).factorial : K)⁻¹ =
      ∏ i ∈ Finset.univ.erase j, ((k i).factorial : K)⁻¹ :=
    Finset.prod_congr rfl fun i hi => by rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), add_zero]
  rw [e, Pi.add_apply, Pi.single_eq_same, Nat.factorial_succ, Nat.cast_mul, mul_inv, ← mul_assoc, ← mul_assoc]
  congr 1
  rw [mul_comm, Nat.cast_add, Nat.cast_one, mul_inv_cancel₀ (by exact_mod_cast Nat.succ_ne_zero (k j)), mul_one]

/-- **The matrix units on `B_K`**: `E_ab B_K = δ_ab α (-1)^{|a|} B_K - ∑_{j : u_j = b} (K_j + 1) y_a₍₋ₘⱼ₎ B_{K + δ_j}`,
where the letter `y_a₍₋ₘⱼ₎` acts by the substitution, that is by `(-1)^{|a|} ∂/∂x_a₍μⱼ₎`. -/
theorem lineDer_dualBase (x : I × I) (k : Fin (rootPairs p α).length → ℕ) :
    lineDer K n p x (dualBase K n p α k) =
      (if x.1 = x.2 then (α : K) * sgn K (p x.1) else 0) • dualBase K n p α k -
        ∑ j, if ((rootPairs p α).get j).1.1 = x.2 then ((k j : K) + 1) • dualOp K n p α (.inr (.inr x.1))
          (-(((rootPairs p α).get j).2 : ℤ)) (dualBase K n p α (k + Pi.single j 1)) else 0 := by
  have hop : ∀ j : Fin (rootPairs p α).length, dualOp K n p α (.inr (.inr x.1)) (-(((rootPairs p α).get j).2 : ℤ)) =
      sgn K (p x.1) • freeDeriv K n p (.inr (.inl x.1)) (dualMode α ((rootPairs p α).get j).2) := fun j => by
    have hj := mem_rootPairs.mp (List.get_mem (rootPairs p α) j)
    rw [dualOp_inr_inr, ite_eq_right (by omega), dualMode]
    congr 3
    ring
  unfold dualBase
  rw [map_smul, lineDer_dualWord_eq, smul_sub, smul_comm, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_ite, smul_zero, hop, dualRootOp_dualWord, map_smul, smul_smul, prod_factorial_add_single,
    ← LinearMap.map_smul_of_tower (sgn K (p x.1) • freeDeriv K n p (.inr (.inl x.1)) _)]

omit [DecidableEq I] in
/-- The factor of `B_K` is not zero. -/
theorem prod_factorial_ne_zero (k : Fin (rootPairs p α).length → ℕ) : ∏ i, ((k i).factorial : K)⁻¹ ≠ 0 := by
  have : CharZero K := algebraRat.charZero K
  exact Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

/-- **The derivative with respect to `x_j` maps `B_K` to `B_{K - δ_j}`**, and to zero for `K_j = 0`. -/
theorem freeDeriv_dualBase (j : Fin (rootPairs p α).length) (k : Fin (rootPairs p α).length → ℕ) :
    freeDeriv K n p (.inr (.inl ((rootPairs p α).get j).1.1)) (dualMode α ((rootPairs p α).get j).2)
      (dualBase K n p α k) = if k j = 0 then 0 else dualBase K n p α (k - Pi.single j 1) := by
  unfold dualBase
  rw [map_smul, freeDeriv_dualWord]
  split_ifs with h
  · rw [h, Nat.cast_zero, zero_smul, smul_zero]
  · -- `K = (K - δ_j) + δ_j`
    have e : k = (k - Pi.single j 1) + Pi.single j 1 := funext fun t => by
      by_cases ht : t = j
      · subst ht; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
      · simp [Pi.single_eq_of_ne ht]
    have h2 := prod_factorial_add_single (K := K) (k - Pi.single j 1) j
    rw [← e] at h2
    have h3 : (((k - Pi.single j 1 : Fin (rootPairs p α).length → ℕ) j : ℕ) : K) + 1 = k j := by
      rw [Pi.sub_apply, Pi.single_eq_same]
      have : 1 ≤ k j := Nat.one_le_iff_ne_zero.mpr h
      push_cast [Nat.cast_sub this]
      ring
    rw [h3] at h2
    rw [smul_smul, mul_comm, h2]

end BaseAction

end W1Infinity.BRST.Hook
