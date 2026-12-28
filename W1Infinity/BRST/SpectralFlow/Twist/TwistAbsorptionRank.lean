module

public import W1Infinity.BRST.SpectralFlow.Count.BiModes
public import W1Infinity.BRST.SpectralFlow.LeadingTerms.FlowSubstitution
public import W1Infinity.BRST.SpectralFlow.Twist.TwistDualLetters
public import W1Infinity.Boxes.BiGaps

/-!
# The rank of the monomials of `ρ ⊗ F`

Let `q = 0`, `g` a monotone flow, `α = g q`, `ρ` finite dimensional, and `F` the polynomials in the letters `biModes` of
the two-sided table with `k = 0`. This file defines a rank of the monomials of `ρ ⊗ F` that is compatible with the
substitution `Λ_K` of the dual letters (`dualTensor`) and with the leading map `θ = flowLeading`.

* `absLetterRank`: **the rank of a letter of `F`**: the rank `flowRank` of the hatted current whose creation operator
  has this letter as its free letter (`flowFree`), and `-1` for the other letters, in particular for the dual letters
  `x_a₍₋w₋₁₎`, `w < α`, of the inverted letters. `absWordRank` is the rank of a word.
* `absRankLT`, `absTensorLT`: the span of the words in the letters of the table of rank smaller than `R` in `F`, and of
  the vectors `m_j ⊗ f` of rank smaller than `R` in `ρ ⊗ F`, where `m_j` has the rank `flowLetterRank`.
* `dualTensor_mem_absTensorLT`: **the substitution `Λ_K` lowers the rank by `|K| + N_odd`**, where `N_odd` is the number
  of the odd dual letters (the length of `oddDualWord`): it maps the elements of `ρ ⊗ F'` of rank smaller than `R`
  (`flowRankLT`) to `absTensorLT (R - |K| - N_odd)`.

*Proof.* `Λ_K` maps `m_j ⊗ f` to `m_j ⊗ f(dualOp) B_K`. The vector `B_K` is a word in `|K| + N_odd` dual letters of
rank `-1` (`dualBase_mem_absRankLT`). A free letter `t_s`, `x_a` or `y_a₍₋ₖ₎` with `k > α` acts by the multiplication
with a letter of the table of the same rank as its hatted current, and a letter `y_a₍₋ₖ₎` with `k ≤ α` by the
derivative with respect to a dual letter of rank `-1`, which raises the rank by `1`, the rank of `Ê_{a,r₀}`
(`dualOp_mem_absRankLT`).
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open scoped TensorProduct

variable {K : Type u} [Field K] [Algebra ℚ K] {I J : Type} {n : ℕ} {p : I → Parity} {q : Fin n}

/-! ### Free modes -/

/-- For a mode `m` without a partner the number `γ_i - m` is not one of the numbers `γ_r`. -/
theorem gap_sub_ne_gap {g : Fin n → ℕ} (hg : Monotone g) {i : Fin n} {m : ℤ} (h : IsFreeMode g i m) (r : Fin n) :
    (gap g i : ℤ) - m ≠ gap g r := by
  have h1 := h.1
  simp only [gap]
  rcases lt_or_ge i r with hr | hr
  · have h2 : (i : ℕ) + 1 ≤ r := hr
    have h3 := h.2 (h2.trans_lt r.2)
    have h4 : g ⟨i + 1, h2.trans_lt r.2⟩ ≤ g r := hg h2
    have h5 : (r : ℕ) ≥ (i : ℕ) + 1 := h2
    push_cast
    omega
  · have h2 : (r : ℕ) ≤ i := hr
    have h3 := hg hr
    push_cast
    omega

/-! ### The rank of the letters -/

section Rank

variable (q) (g : Fin n → ℕ)

open Classical in
/-- **The rank of a letter of `F`**: the rank `flowRank` of the hatted current `Ê_x` whose creation operator `Ê_x₍ₘ₎`
has this letter as its free letter for the flow `g` (`flowFree`), and `-1` for a letter that is not a free letter. The
dual letters `x_a₍₋w₋₁₎`, `w < α`, are of this kind. -/
def absLetterRank (z : (Fin n ⊕ (I ⊕ I)) × ℤ) : ℤ :=
  if h : ∃ w : Neg I q × ℤ, flowFree g w.1.1 w.2 = some z then (flowRank I q (.inl h.choose.1) : ℤ) else -1

/-- The rank of a word of letters of `F`: the sum of the ranks of its letters. -/
def absWordRank (L : List ((Fin n ⊕ (I ⊕ I)) × ℤ)) : ℤ := (L.map (absLetterRank (I := I) q g)).sum

/-- The rank of the empty word is zero. -/
@[simp] theorem absWordRank_nil : absWordRank (I := I) q g [] = 0 := rfl

/-- The rank of a word with a first letter. -/
@[simp] theorem absWordRank_cons (z : (Fin n ⊕ (I ⊕ I)) × ℤ) (L : List ((Fin n ⊕ (I ⊕ I)) × ℤ)) :
    absWordRank q g (z :: L) = absLetterRank q g z + absWordRank q g L := List.sum_cons

/-- The rank of a concatenation is the sum of the ranks. -/
theorem absWordRank_append (L L' : List ((Fin n ⊕ (I ⊕ I)) × ℤ)) :
    absWordRank q g (L ++ L') = absWordRank q g L + absWordRank q g L' := by
  rw [absWordRank, List.map_append, List.sum_append]
  rfl

/-- The rank of a word does not depend on the order of its letters. -/
theorem absWordRank_perm {L L' : List ((Fin n ⊕ (I ⊕ I)) × ℤ)} (h : L.Perm L') :
    absWordRank q g L = absWordRank q g L' :=
  (h.map _).sum_eq

variable {q g}

/-- **The rank of a free letter** is the rank of its hatted current. -/
theorem absLetterRank_of_flowFree (hg : Monotone g) {w : Neg I q × ℤ} {z : (Fin n ⊕ (I ⊕ I)) × ℤ}
    (h : flowFree g w.1.1 w.2 = some z) : absLetterRank q g z = flowRank I q (.inl w.1) := by
  have he : ∃ w : Neg I q × ℤ, flowFree g w.1.1 w.2 = some z := ⟨w, h⟩
  rw [absLetterRank, dite_eq_left he]
  obtain ⟨h1, -⟩ := flowFree_inj hg he.choose_spec h
  rw [Subtype.ext h1]

/-- The flow is at least `α = g q` for `q = 0`. -/
theorem apply_le_of_val_eq_zero (hq : (q : ℕ) = 0) (hg : Monotone g) (i : Fin n) : g q ≤ g i :=
  hg (Fin.le_def.mpr (by rw [hq]; exact Nat.zero_le _))

/-- **The dual letters have the rank `-1`**: a letter `x_a₍μ₎` with `-μ - 1 < α` is not a free letter, since the free
letters `x_a₍ₘ₋γᵢ₋₁₎` have `-μ - 1 = γ_i - m > α`. -/
theorem absLetterRank_dual (hq : (q : ℕ) = 0) (hg : Monotone g) (a : I) {μ : ℤ} (hμ : -μ - 1 < g q) :
    absLetterRank q g (.inr (.inl a), μ) = -1 := by
  rw [absLetterRank, dite_eq_right]
  rintro ⟨⟨⟨⟨r, s⟩, hrs⟩, m⟩, h⟩
  rcases r with i | b <;> rcases s with j | c <;> simp only [flowFree] at h
  · split_ifs at h
    simp at h
  · split_ifs at h with h1
    simp only [Option.some.injEq, Prod.mk.injEq, Sum.inr.injEq, Sum.inl.injEq] at h
    have h2 := apply_le_of_val_eq_zero hq hg i
    have h3 := h1.1
    omega
  · split_ifs at h
    simp at h
  · simp at h

end Rank

/-! ### The spans of the words of a given rank -/

section Spans

variable (q) (g : Fin n → ℕ)

variable (K p) in
/-- **The polynomials of rank smaller than `R`**: the span of the words in the letters of the table `biModes` with
`k = 0` whose rank `absWordRank` is smaller than `R`. -/
def absRankLT (R : ℤ) : Submodule K (LineFree K n p) :=
  Submodule.span K {f | ∃ L : List ((Fin n ⊕ (I ⊕ I)) × ℤ),
    (∀ z ∈ L, z ∈ biModes (k := 0) I g (rightFlow (flowDiagram g) n 0)) ∧ absWordRank q g L < R ∧
      f = Voa.word (commOPE K (linePar n p)) L}

/-- **The elements of `ρ ⊗ F` of rank smaller than `R`**: the span of the vectors `m_j ⊗ f`, `f` a word in the letters
of the table, such that the rank `flowLetterRank` of `m_j` plus the rank of the word is smaller than `R`. -/
def absTensorLT [Fintype I] [DecidableEq I] [Finite J] (ρ : GlRep K (rowParity (n := n) p) J) (R : ℤ) :
    Submodule K ((J →₀ K) ⊗[K] LineFree K n p) :=
  Submodule.span K {z | ∃ (j : J) (L : List ((Fin n ⊕ (I ⊕ I)) × ℤ)),
    (∀ x ∈ L, x ∈ biModes (k := 0) I g (rightFlow (flowDiagram g) n 0)) ∧
      (flowLetterRank q ρ j : ℤ) + absWordRank q g L < R ∧
        z = Finsupp.single j 1 ⊗ₜ Voa.word (commOPE K (linePar n p)) L}

variable {q g}

/-- The spaces `absRankLT` increase with `R`. -/
theorem absRankLT_mono : Monotone (absRankLT K p q g) := fun _ _ h => Submodule.span_mono
  fun _ ⟨L, hL, hr, e⟩ => ⟨L, hL, hr.trans_le h, e⟩

/-- The spaces `absTensorLT` increase with `R`. -/
theorem absTensorLT_mono [Fintype I] [DecidableEq I] [Finite J] (ρ : GlRep K (rowParity (n := n) p) J) :
    Monotone (absTensorLT q g ρ) := fun _ _ h =>
  Submodule.span_mono fun _ ⟨j, L, hL, hr, e⟩ => ⟨j, L, hL, hr.trans_le h, e⟩

/-- A word of rank smaller than `R` belongs to `absRankLT R`. -/
theorem word_mem_absRankLT {L : List ((Fin n ⊕ (I ⊕ I)) × ℤ)}
    (hL : ∀ z ∈ L, z ∈ biModes (k := 0) I g (rightFlow (flowDiagram g) n 0)) {R : ℤ} (hR : absWordRank q g L < R) :
    Voa.word (commOPE K (linePar n p)) L ∈ absRankLT K p q g R :=
  Submodule.subset_span ⟨L, hL, hR, rfl⟩

/-- **The multiplication by a letter of the table raises the rank by the rank of the letter.** -/
theorem op_mem_absRankLT {z : (Fin n ⊕ (I ⊕ I)) × ℤ} (hz : z ∈ biModes (k := 0) I g (rightFlow (flowDiagram g) n 0))
    {R : ℤ} {f : LineFree K n p} (hf : f ∈ absRankLT K p q g R) :
    Voa.op (commOPE K (linePar n p)) z.1 z.2 f ∈ absRankLT K p q g (R + absLetterRank q g z) := by
  refine (Submodule.span_le (p := (absRankLT K p q g (R + absLetterRank q g z)).comap
    (Voa.op (commOPE K (linePar n p)) z.1 z.2))).mpr ?_ hf
  rintro _ ⟨L, hL, hr, rfl⟩
  refine word_mem_absRankLT (L := z :: L) (List.forall_mem_cons.mpr ⟨hz, hL⟩) ?_
  rw [absWordRank_cons]
  omega

/-- **The derivative with respect to a letter `d` raises the rank by `-rank d`**: it removes one letter `d` from a
word. -/
theorem freeDeriv_mem_absRankLT [DecidableEq I] (d : (Fin n ⊕ (I ⊕ I)) × ℤ) {R : ℤ} {f : LineFree K n p}
    (hf : f ∈ absRankLT K p q g R) : freeDeriv K n p d.1 d.2 f ∈ absRankLT K p q g (R - absLetterRank q g d) := by
  -- the statement for one word, by induction on the word
  have key : ∀ L : List ((Fin n ⊕ (I ⊕ I)) × ℤ),
      (∀ z ∈ L, z ∈ biModes (k := 0) I g (rightFlow (flowDiagram g) n 0)) →
      freeDeriv K n p d.1 d.2 (Voa.word (commOPE K (linePar n p)) L) ∈
        absRankLT K p q g (absWordRank q g L - absLetterRank q g d + 1) := by
    intro L
    induction L with
    | nil =>
      intro _
      rw [Voa.word_nil, freeDeriv_vac]
      exact zero_mem _
    | cons z L ih =>
      intro hL
      obtain ⟨hz, hL'⟩ := List.forall_mem_cons.mp hL
      rw [Voa.word_cons, freeDeriv_op _ _ _ hz.1]
      refine add_mem ?_ (Submodule.smul_mem _ _ ?_)
      · split_ifs with h
        · have e : z = d := Prod.ext h.1 h.2
          refine word_mem_absRankLT hL' ?_
          rw [absWordRank_cons, e]
          omega
        · exact zero_mem _
      · have h1 := op_mem_absRankLT hz (ih hL')
        rw [absWordRank_cons]
        convert h1 using 2
        ring
  refine (Submodule.span_le (p := (absRankLT K p q g (R - absLetterRank q g d)).comap
    (freeDeriv K n p d.1 d.2))).mpr ?_ hf
  rintro _ ⟨L, hL, hr, rfl⟩
  exact absRankLT_mono (by omega) (key L hL)

/-- A vector `m_j ⊗ f` with `f` of rank smaller than `R` has a rank smaller than the rank of `m_j` plus `R`. -/
theorem tmul_mem_absTensorLT [Fintype I] [DecidableEq I] [Finite J] (ρ : GlRep K (rowParity (n := n) p) J) (j : J)
    {R : ℤ} {f : LineFree K n p} (hf : f ∈ absRankLT K p q g R) :
    Finsupp.single j 1 ⊗ₜ f ∈ absTensorLT q g ρ (flowLetterRank q ρ j + R) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨L, hL, hr, rfl⟩ := hf
    exact Submodule.subset_span ⟨j, L, hL, by omega, rfl⟩
  | zero => rw [TensorProduct.tmul_zero]; exact zero_mem _
  | add f f' _ _ h h' => rw [TensorProduct.tmul_add]; exact add_mem h h'
  | smul c f _ h => rw [TensorProduct.tmul_smul]; exact Submodule.smul_mem _ c h

omit [Algebra ℚ K] in
/-- A family of operators that lower a filtration by given amounts: their product lowers it by the sum. -/
theorem list_prod_mem_of_forall {M : Type*} [AddCommGroup M] [Module K M] {F : ℤ → Submodule K M} :
    ∀ L : List (Module.End K M × ℤ), (∀ x ∈ L, ∀ R, ∀ f ∈ F R, x.1 f ∈ F (R - x.2)) →
      ∀ R, ∀ f ∈ F R, (L.map Prod.fst).prod f ∈ F (R - (L.map Prod.snd).sum)
  | [], _, R, f, hf => by simpa using hf
  | x :: L, h, R, f, hf => by
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [mul_apply_eq_comp]
    have h1 := h x List.mem_cons_self _ _
      (list_prod_mem_of_forall L (fun y hy => h y (List.mem_cons_of_mem x hy)) R f hf)
    convert h1 using 2
    ring

omit [Algebra ℚ K] in
/-- An operator that lowers a filtration by `1` lowers it by `k` in its `k`-th power. -/
theorem pow_mem_of_forall {M : Type*} [AddCommGroup M] [Module K M] {F : ℤ → Submodule K M} {A : Module.End K M}
    (hA : ∀ R, ∀ f ∈ F R, A f ∈ F (R - 1)) : ∀ (k : ℕ) (R : ℤ), ∀ f ∈ F R, (A ^ k) f ∈ F (R - k)
  | 0, R, f, hf => by simpa using hf
  | k + 1, R, f, hf => by
    rw [pow_succ, mul_apply_eq_comp]
    have h := pow_mem_of_forall hA k (R - 1) (A f) (hA R f hf)
    convert h using 2
    push_cast
    ring

end Spans

/-! ### The substitution of the dual letters -/

section Dual

variable [Fintype I] [DecidableEq I] {g : Fin n → ℕ}

omit [Fintype I] [DecidableEq I] in
/-- A word of letters of rank `-1` has minus its length as its rank. -/
theorem absWordRank_of_forall {L : List ((Fin n ⊕ (I ⊕ I)) × ℤ)} (h : ∀ z ∈ L, absLetterRank q g z = -1) :
    absWordRank q g L = -L.length := by
  induction L with
  | nil => rfl
  | cons z L ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp h
    rw [absWordRank_cons, h1, ih h2, List.length_cons]
    push_cast
    ring

omit [Fintype I] [DecidableEq I] in
/-- **The free letters are letters of the table**: `t_s₍ₘ₋γᵢ₊γₛ₎` and `x_a₍ₘ₋γᵢ₋₁₎` for a mode `m` without a partner,
since `γ_i - m` is not one of the numbers `γ_r`, and `y_a₍ₘ₎`. -/
theorem flowFree_mem_table (hg : Monotone g) {y : Neg I q × ℤ} {z : (Fin n ⊕ (I ⊕ I)) × ℤ}
    (h : flowFree g y.1.1 y.2 = some z) : z ∈ biModes (k := 0) I g (rightFlow (flowDiagram g) n 0) := by
  obtain ⟨⟨⟨r, s⟩, hrs⟩, m⟩ := y
  rcases r with i | b <;> rcases s with j | c <;> simp only [flowFree] at h
  · split_ifs at h with h1
    obtain rfl := Option.some_injective _ h
    have hji : (j : ℕ) ≤ i := by
      change ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) ≤ 0 at hrs
      omega
    have hgji := hg (Fin.le_def.mpr hji)
    refine mem_biModes_castAdd.mpr ⟨by have := h1.1; omega, fun r => ?_⟩
    have h2 := gap_sub_ne_gap hg h1 r
    simp only [gap] at h2 ⊢
    push_cast at h2 ⊢
    omega
  · split_ifs at h with h1
    obtain rfl := Option.some_injective _ h
    have h3 := h1.1
    refine ⟨by dsimp only; omega, fun r => ?_⟩
    have h4 := gap_sub_ne_gap hg h1 r
    simp only [gap] at h4 ⊢
    push_cast at h4 ⊢
    omega
  · split_ifs at h with h1
    obtain rfl := Option.some_injective _ h
    exact ⟨h1.1, fun r => r.elim0⟩
  · simp at h

omit [Fintype I] in
/-- **The substitution of a free letter raises the rank by the rank of its hatted current.** A letter `t_s` or `x_a` is
multiplied, a letter `y_a₍ₘ₎` with `-m > α` is renamed to `y_a₍ₘ₊α₎`, and a letter `y_a₍ₘ₎` with `-m ≤ α` acts as the
derivative with respect to the dual letter `x_a₍₋α₋ₘ₋₁₎` of rank `-1`. -/
theorem dualOp_mem_absRankLT (hq : (q : ℕ) = 0) (hg : Monotone g) {y : Neg I q × ℤ} {z : (Fin n ⊕ (I ⊕ I)) × ℤ}
    (h : flowFree g y.1.1 y.2 = some z) {R : ℤ} {f : LineFree K n p} (hf : f ∈ absRankLT K p q g R) :
    dualOp K n p (g q) z.1 z.2 f ∈ absRankLT K p q g (R + flowRank I q (.inl y.1)) := by
  have hr := absLetterRank_of_flowFree hg h
  have hz := flowFree_mem_table hg h
  obtain ⟨⟨⟨r, s⟩, hrs⟩, m⟩ := y
  rcases r with i | b <;> rcases s with j | c <;> simp only [flowFree] at h
  · -- a letter `t_j`
    split_ifs at h with h1
    obtain rfl := Option.some_injective _ h
    rw [dualOp_inl, ← hr]
    exact op_mem_absRankLT hz hf
  · -- a letter `x_c`
    split_ifs at h with h1
    obtain rfl := Option.some_injective _ h
    have h2 := apply_le_of_val_eq_zero hq hg i
    have h3 := h1.1
    rw [dualOp_inr_inl, ite_eq_left (by dsimp only; omega), ← hr]
    exact op_mem_absRankLT hz hf
  · -- a letter `y_b`
    split_ifs at h with h1
    obtain rfl := Option.some_injective _ h
    have hrank : flowRank I q (.inl ⟨(.inr b, .inl j), hrs⟩) = 1 := by
      simp only [flowRank, hq, h1.2]
      rfl
    rw [hrank, dualOp_inr_inr]
    split_ifs with h2
    · -- the renamed letter `y_b₍ₘ₊α₎`
      have hz' : ((.inr (.inr b), m + g q) : (Fin n ⊕ (I ⊕ I)) × ℤ) ∈
          biModes (k := 0) I g (rightFlow (flowDiagram g) n 0) := ⟨by dsimp only; omega, fun r => r.elim0⟩
      have hf' : flowFree g ((.inr b, .inl q) : Row n I × Row n I) (m + g q) =
          some (.inr (.inr b), m + g q) := by
        simp only [flowFree]
        rw [ite_eq_left ⟨by omega, hq⟩]
      have hr' : absLetterRank q g ((.inr (.inr b), m + g q) : (Fin n ⊕ (I ⊕ I)) × ℤ) = 1 := by
        refine (absLetterRank_of_flowFree (q := q) (w := (⟨(.inr b, .inl q), (sub_self _).le⟩, m + g q)) hg
          hf').trans ?_
        simp only [flowRank, hq]
        rfl
      have h4 := op_mem_absRankLT hz' hf
      rw [hr'] at h4
      exact_mod_cast h4
    · -- the derivative with respect to the dual letter `x_b₍₋α₋ₘ₋₁₎`
      have hd := absLetterRank_dual hq hg b (μ := -(g q : ℤ) - m - 1) (by omega)
      have h4 := freeDeriv_mem_absRankLT (p := p) ((.inr (.inl b), -(g q : ℤ) - m - 1)) hf
      rw [hd] at h4
      refine Submodule.smul_mem _ _ ?_
      convert h4 using 2
      push_cast
      ring
  · simp at h

omit [Fintype I] [DecidableEq I] in
/-- Every dual letter with mode `m - g q - 1` for `1 ≤ m ≤ g q` lies in the table and has rank `-1`.
Indeed, the corresponding number `g q - m` lies strictly below the first gap. -/
theorem dualMode_table (hq : (q : ℕ) = 0) (hg : Monotone g) (c : I) {m : ℕ} (hm : 1 ≤ m) (hm' : m ≤ g q) :
    ((.inr (.inl c), dualMode (g q) m) : (Fin n ⊕ (I ⊕ I)) × ℤ) ∈
      biModes (k := 0) I g (rightFlow (flowDiagram g) n 0) ∧
      absLetterRank q g ((.inr (.inl c), dualMode (g q) m) : (Fin n ⊕ (I ⊕ I)) × ℤ) = -1 := by
  refine ⟨⟨by simp only [dualMode]; omega, fun r => ?_⟩, absLetterRank_dual hq hg c (by simp only [dualMode]; omega)⟩
  have h1 := apply_le_of_val_eq_zero hq hg r
  simp only [dualMode, gap]
  omega

omit [DecidableEq I] in
/-- The odd dual letters are letters of the table, of rank `-1`. -/
theorem mem_oddDualWord_table (hq : (q : ℕ) = 0) (hg : Monotone g) {z : (Fin n ⊕ (I ⊕ I)) × ℤ}
    (hz : z ∈ oddDualWord n p (g q)) : z ∈ biModes (k := 0) I g (rightFlow (flowDiagram g) n 0) ∧
      absLetterRank q g z = -1 := by
  obtain ⟨c, -, i, hi, rfl⟩ := mem_oddDualWord hz
  exact dualMode_table hq hg c (by omega) hi

omit [DecidableEq I] in
/-- The dual letters of the inverted letters are letters of the table, of rank `-1`. -/
theorem dualLetter_table (hq : (q : ℕ) = 0) (hg : Monotone g) (j : Fin (rootPairs p (g q)).length) :
    dualLetter p (g q) j ∈ biModes (k := 0) I g (rightFlow (flowDiagram g) n 0) ∧
      absLetterRank q g (dualLetter p (g q) j) = -1 := by
  have hm := mem_rootPairs.mp (List.get_mem _ j)
  exact dualMode_table hq hg _ hm.1 hm.2

omit [DecidableEq I] in
/-- The even part of the dual word has rank `-∑ j, k j`. Each repetition contributes `-1`. -/
theorem absWordRank_dualList (hq : (q : ℕ) = 0) (hg : Monotone g) (k : Fin (rootPairs p (g q)).length → ℕ) :
    absWordRank q g (dualList p (g q) k) = -∑ j, (k j : ℤ) := by
  rw [absWordRank, sum_map_dualList, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(dualLetter_table hq hg j).2, nsmul_eq_mul, mul_neg_one]

omit [DecidableEq I] in
/-- **The vector `B_K` has the rank `-|K| - N_odd`**: it is a word in the `|K|` even dual letters `x_j` and the
`N_odd` odd dual letters, all of rank `-1`. -/
theorem dualBase_mem_absRankLT (hq : (q : ℕ) = 0) (hg : Monotone g) (k : Fin (rootPairs p (g q)).length → ℕ) :
    dualBase K n p (g q) k ∈
      absRankLT K p q g (1 - ∑ j, (k j : ℤ) - (oddDualWord n p (g q)).length) := by
  rw [dualBase, dualWord_eq_word]
  refine Submodule.smul_mem _ _ (word_mem_absRankLT ?_ ?_)
  · intro z hz
    obtain ⟨c, m, hm, hm', rfl⟩ := mem_dualWord_letters (g q) hz
    exact (dualMode_table hq hg c hm hm').1
  · rw [absWordRank_append, absWordRank_dualList hq hg,
      absWordRank_of_forall fun z hz => (mem_oddDualWord_table hq hg hz).2]
    omega

/-- **The substitution of `B_K` into the polynomial of a word**: its rank is the rank of the word minus
`|K| + N_odd`. -/
theorem dualSubst_flowWord_mem (hq : (q : ℕ) = 0) (hg : Monotone g) (k : Fin (rootPairs p (g q)).length → ℕ) :
    ∀ l : List (Neg I q × ℤ), dualSubst K n p (g q) (dualBase K n p (g q) k) (flowWord K p g l) ∈
      absRankLT K p q g (wordRank (fun x => flowRank I q (.inl x)) l + 1 - ∑ j, (k j : ℤ) -
        (oddDualWord n p (g q)).length)
  | [] => by
    have h := dualBase_mem_absRankLT (K := K) hq hg k
    change dualSubst K n p (g q) (dualBase K n p (g q) k) (Voa.vac _) ∈ _
    rw [dualSubst_vac]
    convert h using 2
    simp
  | y :: l => by
    have ih := dualSubst_flowWord_mem hq hg k l
    change dualSubst K n p (g q) (dualBase K n p (g q) k) (flowOp K p g y.1.1 y.2 (flowWord K p g l)) ∈ _
    rw [flowOp_apply]
    rcases hy : flowFree g y.1.1 y.2 with _ | z
    · rw [Option.elim_none, map_zero]
      exact zero_mem _
    · rw [Option.elim_some, dualSubst_op _ _ (flowFree_mem_table hg hy).1]
      have h := dualOp_mem_absRankLT hq hg hy ih
      convert h using 2
      rw [wordRank_cons]
      push_cast
      ring

/-- **The substitution `Λ_K` lowers the rank by `|K| + N_odd`**: it maps the elements of `ρ ⊗ F'` of rank smaller than
`R` (`flowRankLT`) to elements of `ρ ⊗ F` of rank smaller than `R - |K| - N_odd`. -/
theorem dualTensor_mem_absTensorLT [Finite J] (hq : (q : ℕ) = 0) (hg : Monotone g)
    (ρ : GlRep K (rowParity (n := n) p) J) (k : Fin (rootPairs p (g q)).length → ℕ) {R : ℕ}
    {z : (J →₀ K) ⊗[K] LineFree K n p} (hz : z ∈ flowRankLT q g ρ R) :
    dualTensor K n p (g q) k z ∈ absTensorLT q g ρ (R - ∑ j, (k j : ℤ) - (oddDualWord n p (g q)).length) := by
  refine (Submodule.span_le (p := (absTensorLT q g ρ (R - ∑ j, (k j : ℤ) -
    (oddDualWord n p (g q)).length)).comap (dualTensor K n p (g q) k))).mpr ?_ hz
  rintro _ ⟨j, l, -, hr, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, dualTensor_tmul]
  exact absTensorLT_mono ρ (by omega) (tmul_mem_absTensorLT ρ j (dualSubst_flowWord_mem hq hg k l))

end Dual

end W1Infinity.BRST.Hook
