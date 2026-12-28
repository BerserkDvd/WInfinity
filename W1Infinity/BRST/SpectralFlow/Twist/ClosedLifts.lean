module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistData
public import W1Infinity.BRST.SpectralFlow.Reduction.ConstantFlow
public import W1Infinity.BRST.SpectralFlow.LeadingTerms.FlowLift
public import W1Infinity.BRST.Weyl.RootBasis

import W1Infinity.BRST.LineOperators.Columns.WeylWeights

/-!
# Closed lifts of words of prescribed charge and energy

For `q = 0` the operators from `borelLetters` preserve the closed vectors of the flowed Weyl module
(`negWordOp_mem_closedFlow`). The charge and energy act diagonally on the words.
The lemma `iSup_eigenspace_words` expresses their span as a sum of eigenspaces for an integral grading.

The theorem `exists_closed_lift` lifts a word of free letters to a closed vector of the same charge and energy with the
prescribed leading term. Subtracting the constant part of the flow preserves the space of closed vectors. Projection
onto the two eigenspaces preserves the rank bound. The ranks are defined for a finite basis of the representation `ρ`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE CosetBound
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K] {I J : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  (q : Fin n) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J)

/-- **The letters of `𝔟 = 𝔤̂₋ ⋉ 𝔞`**: the creation modes `Ê_ab(-k)`, `a, b ∈ I`, of the currents of `𝔤𝔩(M|L)` and the
creation modes `Ê_{a,r_q}(-k)`, `a ∈ I`, of the hatted currents from the block row of the column `q`. -/
def borelLetters : Set (Neg I q × ℤ) :=
  {x | x.2 < 0 ∧ ∃ a : I, (∃ b : I, x.1.1 = (.inr a, .inr b)) ∨ x.1.1 = (.inr a, .inl q)}

omit [Algebra ℚ K] in
/-- **The letters of `𝔟` are closed under the brackets**: `[Ê_ab, Ê_{c r₀}] = δ_bc Ê_{a r₀}`,
`[Ê_{a r₀}, Ê_{c r₀}] = 0`, and the currents of `𝔤𝔩(M|L)` close among themselves. -/
theorem isLetterSubalgebra_borelLetters : IsLetterSubalgebra (negOPE p q Ψ) (borelLetters q) where
  neg x hx := hx.1
  lin x hx y hy c hc := by
    refine ⟨add_neg hx.1 hy.1, ?_⟩
    -- the bracket `[E_rs, E_tu]` contains `E_ru` and `E_ts`, whose first row is in `I`
    have hc' : c.1 ∈ (glBracket (R := K) (rowParity (n := n) p) x.1.1 y.1.1).support := by
      have h := Finsupp.mem_support_iff.mp hc
      rw [show (negOPE p q Ψ).lin x.1 y.1 = (glBracket (rowParity (n := n) p) x.1.1 y.1.1).subtypeDomain
        (fun z => deg q z ≤ 0) from rfl, Finsupp.subtypeDomain_apply] at h
      exact Finsupp.mem_support_iff.mpr h
    obtain ⟨a, hxa⟩ := hx.2
    obtain ⟨b, hyb⟩ := hy.2
    have hx1 : x.1.1.1 = .inr a := by rcases hxa with ⟨_, h⟩ | h <;> rw [h]
    have hy1 : y.1.1.1 = .inr b := by rcases hyb with ⟨_, h⟩ | h <;> rw [h]
    rcases mem_support_glBracket hc' with ⟨-, h⟩ | ⟨-, h⟩
    · refine ⟨a, ?_⟩
      rcases hyb with ⟨b', h'⟩ | h'
      · exact Or.inl ⟨b', by simp [h, hx1, h']⟩
      · exact Or.inr (by simp [h, hx1, h'])
    · refine ⟨b, ?_⟩
      rcases hxa with ⟨b', h'⟩ | h'
      · exact Or.inl ⟨b', by simp [h, hy1, h']⟩
      · exact Or.inr (by simp [h, hy1, h'])

/-- **The operator of a word of creation letters** on the affine algebra of `𝔭` with the letters of `ρ`: the product of
the creation operators `Ê_x₍ₖ₎` of the letters of the word. -/
def negWordOp (l : List (Neg I q × ℤ)) : Module.End K (NegExt q Ψ ρ) :=
  (l.map fun x => Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl x.1) x.2).prod

section WordOp

variable {q}

omit [Algebra ℚ K] in
/-- The operator of the empty word. -/
theorem negWordOp_nil (v : NegExt q Ψ ρ) : negWordOp q Ψ ρ [] v = v := rfl

omit [Algebra ℚ K] in
/-- The operator of a word with a first letter. -/
theorem negWordOp_cons (y : Neg I q × ℤ) (L : List (Neg I q × ℤ)) (v : NegExt q Ψ ρ) :
    negWordOp q Ψ ρ (y :: L) v =
      Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl y.1) y.2 (negWordOp q Ψ ρ L v) := by
  rw [negWordOp, List.map_cons, List.prod_cons, mul_apply_eq_comp, ← negWordOp]

omit [Algebra ℚ K] in
/-- The operator of a concatenated word is the product of the operators of the words. -/
theorem negWordOp_append (l₁ l₂ : List (Neg I q × ℤ)) (v : NegExt q Ψ ρ) :
    negWordOp q Ψ ρ (l₁ ++ l₂) v = negWordOp q Ψ ρ l₁ (negWordOp q Ψ ρ l₂ v) := by
  rw [negWordOp, List.map_append, List.prod_append, mul_apply_eq_comp]
  rfl

omit [Algebra ℚ K] in
/-- The word `a₁₍ₘ₁₎ ⋯ aᵣ₍ₘᵣ₎ m_j` is the operator of the word `a₁₍ₘ₁₎ ⋯ aᵣ₍ₘᵣ₎` applied to the letter `m_j`. -/
theorem word_weylList_eq_negWordOp (j : J) : ∀ l : List (Neg I q × ℤ),
    Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (weylList l j) =
      negWordOp q Ψ ρ l (letterVec (negRep q Ψ ρ) j)
  | [] => by rw [negWordOp_nil]; rfl
  | x :: l => by
    rw [negWordOp_cons, ← word_weylList_eq_negWordOp j l]
    rfl

omit [Algebra ℚ K] in
/-- **A word of creation operators raises the rank by the rank of the word.** -/
theorem negWordOp_mem_rankLT [Finite J] : ∀ {b : List (Neg I q × ℤ)}, (∀ y ∈ b, y.2 < 0) → ∀ {k : ℕ} {v : NegExt q Ψ ρ},
    v ∈ rankLT ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (negFlowRank q ρ) k →
      negWordOp q Ψ ρ b v ∈ rankLT ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (negFlowRank q ρ)
        (wordRank (fun x => flowRank I q (.inl x)) b + k)
  | [], _, _, _, hv => by simpa [negWordOp] using hv
  | x :: b, hb, k, v, hv => by
    obtain ⟨hx, hb'⟩ := List.forall_mem_cons.mp hb
    rw [negWordOp_cons, wordRank_cons, add_assoc]
    exact creation_mem_rankLT (D := (negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl x.1) hx
      (negWordOp_mem_rankLT hb' hv)

end WordOp

/-- **For `q = 0` the words in the letters of `𝔟` preserve the closed vectors**, because then the letters are closed. -/
theorem negWordOp_mem_closedFlow (hq : (q : ℕ) = 0) {g : Fin n → ℕ} {l : List (Neg I q × ℤ)}
    (hl : ∀ x ∈ l, x ∈ borelLetters q) {v : NegExt q Ψ ρ} (hv : v ∈ closedFlow q g Ψ ρ) :
    negWordOp q Ψ ρ l v ∈ closedFlow q g Ψ ρ := by
  induction l with
  | nil => simpa [negWordOp] using hv
  | cons x l ih =>
    obtain ⟨hx, hl'⟩ := List.forall_mem_cons.mp hl
    rw [negWordOp, List.map_cons, List.prod_cons, mul_apply_eq_comp]
    have hw := ih hl'
    obtain ⟨⟨xv, hxv⟩, m⟩ := x
    obtain ⟨-, a, ⟨b, hab⟩ | hab⟩ := hx
    · -- a current of `𝔤𝔩(M|L)`: its modes are the modes of the flowed action, up to a constant
      change xv = (.inr a, .inr b) at hab
      subst hab
      have h := flowAct_mem_closedFlow q g Ψ ρ (innerCurr_mem p q Ψ (a, b)) m hw
      rw [flowAct_innerCurr, hookExtCurrents_prod] at h
      have key : Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl ⟨(.inr a, .inr b), hxv⟩) m
          (negWordOp q Ψ ρ l v) ∈ closedFlow q g Ψ ρ := by
        split_ifs at h
        · have h2 := Submodule.sub_mem _ h (Submodule.smul_mem _ ((g q : K) * sgn K (p a)) hw)
          simpa using h2
        · simpa using h
      exact key
    · -- the hatted current `Ê_{a,r₀}` is closed
      change xv = (.inr a, .inl q) at hab
      subst hab
      have h := flowAct_mem_closedFlow q g Ψ ρ (rootCurr_mem p q Ψ hq a) (m + g q) hw
      rw [rootCurr, flowAct_neg q g Ψ ρ hxv, negIncl_neg q Ψ ρ hxv, Voa.prod_gen] at h
      have key : Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl ⟨(.inr a, .inl q), hxv⟩) m
          (negWordOp q Ψ ρ l v) ∈ closedFlow q g Ψ ρ := by
        simpa [rowFlow] using h
      exact key

/-! ### Components in eigenspaces -/

section Components

variable {V : Type*} [AddCommGroup V] [Module K V] {T : Module.End K V}

omit [Fintype I] [DecidableEq I] in
/-- The eigenspaces of an operator for different integral eigenvalues are independent. -/
theorem iSupIndep_eigenspace_int : iSupIndep fun w : ℤ => Module.End.eigenspace T (w : K) := by
  have : CharZero K := algebraRat.charZero K
  exact (Module.End.eigenspaces_iSupIndep T).comp Int.cast_injective

variable (hT : ⨆ w : ℤ, Module.End.eigenspace T (w : K) = ⊤)

omit [Fintype I] [DecidableEq I] in
include hT in
/-- An eigenspace and the sum of the other eigenspaces are complements, if the operator is diagonalizable with
integral eigenvalues. -/
theorem isCompl_eigenspace_int (w : ℤ) : IsCompl (Module.End.eigenspace T (w : K))
    (⨆ (v : ℤ) (_ : v ≠ w), Module.End.eigenspace T (v : K)) := by
  refine ⟨(iSupIndep_def.mp iSupIndep_eigenspace_int) w, codisjoint_iff.mpr (eq_top_iff.mpr (hT ▸ iSup_le fun v => ?_))⟩
  by_cases h : v = w
  · subst h
    exact le_sup_left
  · exact le_sup_of_le_right (le_iSup₂_of_le (f := fun (v : ℤ) (_ : v ≠ w) => Module.End.eigenspace T (v : K)) v h
      le_rfl)

omit [Fintype I] [DecidableEq I] in
/-- **The component of a vector in the eigenspace** of the eigenvalue `w`, for an operator that is diagonalizable with
integral eigenvalues. -/
def eigenComp (w : ℤ) : Module.End K V :=
  (Module.End.eigenspace T (w : K)).subtype ∘ₗ
    Submodule.projectionOnto _ _ (isCompl_eigenspace_int hT w)

omit [Fintype I] [DecidableEq I] in
/-- The component of an eigenvector in its eigenspace is the vector itself. -/
theorem eigenComp_of_mem {w : ℤ} {x : V} (hx : x ∈ Module.End.eigenspace T (w : K)) : eigenComp hT w x = x :=
  congrArg Subtype.val (Submodule.projectionOnto_apply_left (isCompl_eigenspace_int hT w) ⟨x, hx⟩)

omit [Fintype I] [DecidableEq I] in
/-- The component of an eigenvector in another eigenspace is zero. -/
theorem eigenComp_of_mem_ne {v w : ℤ} (h : v ≠ w) {x : V} (hx : x ∈ Module.End.eigenspace T (v : K)) :
    eigenComp hT w x = 0 := by
  have hx' : x ∈ ⨆ (v : ℤ) (_ : v ≠ w), Module.End.eigenspace T (v : K) :=
    le_iSup₂_of_le (f := fun (v : ℤ) (_ : v ≠ w) => Module.End.eigenspace T (v : K)) v h le_rfl hx
  have := Submodule.projectionOnto_apply_right (isCompl_eigenspace_int hT w) ⟨x, hx'⟩
  simp only [eigenComp, LinearMap.comp_apply, Submodule.coe_subtype]
  rw [this, ZeroMemClass.coe_zero]

omit [Fintype I] [DecidableEq I] in
/-- The component lies in the eigenspace. -/
theorem eigenComp_mem_eigenspace (w : ℤ) (x : V) : eigenComp hT w x ∈ Module.End.eigenspace T (w : K) :=
  (Submodule.projectionOnto _ _ (isCompl_eigenspace_int hT w) x).2

omit [Fintype I] [DecidableEq I] in
/-- **A subspace that is stable under the operator contains the components of its vectors.** -/
theorem eigenComp_mem {N : Submodule K V} (hN : ∀ x ∈ N, T x ∈ N) {x : V} (hx : x ∈ N) (w : ℤ) :
    eigenComp hT w x ∈ N := by
  have : CharZero K := algebraRat.charZero K
  have h1 : N ≤ ⨆ v : ℤ, N ⊓ Module.End.eigenspace T (v : K) :=
    Cohomology.le_iSup_inf (D := fun _ : Unit => T) (μ := fun (v : ℤ) _ => (v : K))
      (fun a b h => Int.cast_injective (congrFun h ())) (fun _ _ hx _ => Module.End.mem_eigenspace_iff.mp hx) hT
      fun _ => hN
  refine Submodule.iSup_induction (fun v : ℤ => N ⊓ Module.End.eigenspace T (v : K))
    (motive := fun x => eigenComp hT w x ∈ N) (h1 hx) (fun v y hy => ?_) (by rw [map_zero]; exact zero_mem _)
    fun y z hy hz => by rw [map_add]; exact add_mem hy hz
  by_cases hvw : v = w
  · subst hvw
    rw [eigenComp_of_mem hT hy.2]
    exact hy.1
  · rw [eigenComp_of_mem_ne hT hvw hy.2]
    exact zero_mem _

omit [Fintype I] [DecidableEq I] in
/-- **A graded form of Nakayama's lemma.** Let `T` be diagonalizable with integral eigenvalues, and let `A`, `A''` be
subspaces that are stable under `T`. Let `X i` be operators that raise the eigenvalue of `T` by `d i > 0` and preserve
`A''`. If `A ≤ A'' + ∑_i X i A`, and the eigenvalues of `T` on `A` are bounded below, then `A ≤ A''`. -/
theorem le_of_le_sup_raise {V : Type*} [AddCommGroup V] [Module K V] {T : Module.End K V}
    (hT : ⨆ w : ℤ, Module.End.eigenspace T (w : K) = ⊤) {A A'' : Submodule K V} (hA : ∀ x ∈ A, T x ∈ A)
    (hA'' : ∀ x ∈ A'', T x ∈ A'') {ι : Type*} (X : ι → Module.End K V) (d : ι → ℤ) (hd : ∀ i, 0 < d i)
    (hX : ∀ i v, T (X i v) = X i (T v) + (d i : K) • X i v) (hXA : ∀ i, ∀ v ∈ A'', X i v ∈ A'')
    (hsup : A ≤ A'' ⊔ Submodule.span K {v | ∃ i, ∃ u ∈ A, v = X i u}) (w₀ : ℤ)
    (hlow : ∀ w < w₀, ∀ x ∈ A, x ∈ Module.End.eigenspace T (w : K) → x = 0) : A ≤ A'' := by
  have : CharZero K := algebraRat.charZero K
  have hsplit : A ≤ ⨆ w : ℤ, A ⊓ Module.End.eigenspace T (w : K) :=
    Cohomology.le_iSup_inf (D := fun _ : Unit => T) (μ := fun (v : ℤ) _ => (v : K))
      (fun a b h => Int.cast_injective (congrFun h ())) (fun _ _ hx _ => Module.End.mem_eigenspace_iff.mp hx) hT
      fun _ => hA
  -- induction on the eigenvalue
  have key : ∀ n : ℕ, ∀ w : ℤ, w < w₀ + n → A ⊓ Module.End.eigenspace T (w : K) ≤ A'' := by
    intro n
    induction n with
    | zero =>
      intro w hw x hx
      rw [hlow w (by simpa using hw) x hx.1 hx.2]
      exact zero_mem _
    | succ n ih =>
      intro w hw x hx
      by_cases hlt : w < w₀ + n
      · exact ih w hlt hx
      -- the component of the eigenvalue `w` maps `A'' + ∑_i X i A` to `A''`
      have hgood : A'' ⊔ Submodule.span K {v | ∃ i, ∃ u ∈ A, v = X i u} ≤ A''.comap (eigenComp hT w) := by
        refine sup_le (fun y hy => eigenComp_mem hT hA'' hy w) (Submodule.span_le.mpr ?_)
        rintro _ ⟨i, u, hu, rfl⟩
        refine Submodule.iSup_induction (fun v : ℤ => A ⊓ Module.End.eigenspace T (v : K))
          (motive := fun u => eigenComp hT w (X i u) ∈ A'') (hsplit hu) (fun v y hy => ?_)
          (by rw [map_zero, map_zero]; exact zero_mem _) fun y z hy hz => by
            rw [map_add, map_add]; exact add_mem hy hz
        have hXy : X i y ∈ Module.End.eigenspace T ((v + d i : ℤ) : K) := by
          rw [Module.End.mem_eigenspace_iff, hX, Module.End.mem_eigenspace_iff.mp hy.2, map_smul, ← add_smul,
            Int.cast_add]
        by_cases hvw : v + d i = w
        · subst hvw
          rw [eigenComp_of_mem hT hXy]
          exact hXA i y (ih v (by have := hd i; push_cast at hlt hw ⊢; omega) hy)
        · rw [eigenComp_of_mem_ne hT hvw hXy]
          exact zero_mem _
      have h1 := hgood (hsup hx.1)
      rwa [Submodule.mem_comap, eigenComp_of_mem hT hx.2] at h1
  intro x hx
  refine Submodule.iSup_induction _ (motive := fun x => x ∈ A'') (hsplit hx) (fun w y hy => ?_) (zero_mem _)
    fun _ _ => add_mem
  obtain ⟨n, hn⟩ : ∃ n : ℕ, w < w₀ + n := ⟨(w - w₀ + 1).toNat, by omega⟩
  exact key n w hn hy

end Components

/-! ### Linear independence from symbols -/

omit [Fintype I] [DecidableEq I] [Algebra ℚ K] in
/-- **Vectors whose symbols are linearly independent are linearly independent.** Let `Fil k` be an increasing
filtration and `σ k` linear maps that vanish on `Fil k`. If `F i ∈ Fil (r i + 1)` and, for every `k`, the images
`σ k (F i)` of the vectors with `r i = k` are linearly independent, then the vectors `F i` are linearly independent. -/
theorem linearIndependent_of_symbols {V W ι : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {Fil : ℕ → Submodule K V} (hFil : Monotone Fil) {σ : ℕ → V →ₗ[K] W} (hσ0 : ∀ k, ∀ v ∈ Fil k, σ k v = 0)
    {F : ι → V} {r : ι → ℕ} (hF : ∀ i, F i ∈ Fil (r i + 1))
    (hσ : ∀ k, LinearIndependent K fun i : {i // r i = k} => σ k (F i)) : LinearIndependent K F := by
  classical
  rw [linearIndependent_iff']
  -- induction on a bound for the ranks
  suffices h : ∀ k (s : Finset ι) (c : ι → K), (∀ i ∈ s, r i < k) → ∑ i ∈ s, c i • F i = 0 → ∀ i ∈ s, c i = 0 from
    fun s c hs i hi => h ((s.sup r) + 1) s c (fun i hi => Nat.lt_succ_of_le (Finset.le_sup hi)) hs i hi
  intro k
  induction k with
  | zero => exact fun s c hs _ i hi => absurd (hs i hi) (Nat.not_lt_zero _)
  | succ k ih =>
    intro s c hs hsum
    have hsplit := Finset.sum_filter_add_sum_filter_not s (fun i => r i = k) fun i => c i • F i
    -- the summands of smaller rank do not contribute to the symbol of rank `k`
    have h2 : σ k (∑ i ∈ s.filter fun i => ¬r i = k, c i • F i) = 0 := hσ0 k _ (Submodule.sum_mem _ fun i hi => by
      rw [Finset.mem_filter] at hi
      exact Submodule.smul_mem _ _ (hFil (by have := hs i hi.1; omega) (hF i)))
    have h3 : ∑ i ∈ s.filter (fun i => r i = k), c i • σ k (F i) = 0 := by
      have h4 := congrArg (σ k) (hsplit.trans hsum)
      rw [map_add, h2, add_zero, map_zero, map_sum] at h4
      simpa only [map_smul] using h4
    have h5 : ∀ i ∈ s.filter (fun i => r i = k), c i = 0 := by
      intro i hi
      have h6 := (linearIndependent_iff'.mp (hσ k)) ((s.filter fun i => r i = k).subtype fun i => r i = k)
        (fun x => c x) (by
          rw [Finset.sum_subtype_eq_sum_filter (f := fun j => c j • σ k (F j)), Finset.filter_filter]
          simpa using h3)
        ⟨i, (Finset.mem_filter.mp hi).2⟩ (by simpa using hi)
      exact h6
    have h7 : ∑ i ∈ s.filter (fun i => ¬r i = k), c i • F i = 0 := by
      rw [Finset.sum_congr rfl fun i hi => by rw [h5 i hi, zero_smul], Finset.sum_const_zero, zero_add] at hsplit
      exact hsplit.trans hsum
    intro i hi
    by_cases hik : r i = k
    · exact h5 i (Finset.mem_filter.mpr ⟨hi, hik⟩)
    · exact ih _ c (fun j hj => by
        rw [Finset.mem_filter] at hj
        have := hs j hj.1
        omega) h7 i (Finset.mem_filter.mpr ⟨hi, hik⟩)

/-! ### The charge and the energy on the affine algebra of `𝔭` with letters -/

section Charge

omit [Fintype I] [DecidableEq I] [Algebra ℚ K] in
variable (K) in
/-- The weight of a generator of the algebra with letters for the row `r`. -/
def genRowWt (r : Row n I) : Neg I q ⊕ J → ℤ := Sum.elim (fun x => Cohomology.GlSuper.diagWt r x.1) fun j => ρ.wt j r

/-- The zero mode of `Ê_rr` multiplies the generators by integers. -/
private theorem prod_neg_gen (r : Row n I) (x : Neg I q ⊕ J) :
    prod (𝕜 := K) 0 (negIncl q Ψ ρ (neg p q Ψ r r)) (Voa.gen ((negOPE p q Ψ).extend (negRep q Ψ ρ)) x) =
      (genRowWt K q ρ r x : K) • Voa.gen ((negOPE p q Ψ).extend (negRep q Ψ ρ)) x := by
  rcases x with x | j
  · rw [gen_inl, ← VertexAlgHom.map_prod, neg_diag, map_smul]
    congr 1
    simp only [genRowWt, Cohomology.GlSuper.diagWt, Sum.elim_inl]
    push_cast
    by_cases h : r = x.1.2
    · simp [h]
    · simp [h, Ne.symm h]
  · have h := prod_neg_letterMap q Ψ ρ (r := r) (s := r) (sub_self _).le 0 (Finsupp.single j 1)
    rw [Nat.cast_zero, ite_eq_left rfl, ρ.op_single, one_smul, ρ.act_diag, letterMap_single,
      ← mul_one ((ρ.wt j r : ℤ) : K), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, letterMap_single] at h
    exact h

/-- **The zero mode of `Ê_rr` and the creation operators**: `[Ê_rr(0), a₍ₘ₎] = wt_r(a) a₍ₘ₎`. -/
theorem prod_neg_op (r : Row n I) (x : Neg I q ⊕ J) (m : ℤ) (v : NegExt q Ψ ρ) :
    prod (𝕜 := K) 0 (negIncl q Ψ ρ (neg p q Ψ r r)) (Voa.op _ x m v) =
      Voa.op _ x m (prod (𝕜 := K) 0 (negIncl q Ψ ρ (neg p q Ψ r r)) v) + (genRowWt K q ρ r x : K) • Voa.op _ x m v := by
  have h := map_neg_homog (negIncl q Ψ ρ) r r
  rw [Parity.add_self] at h
  rw [← Voa.prod_gen, Cohomology.even_deriv h, prod_neg_gen, map_smul, LinearMap.smul_apply, Voa.prod_gen,
    Voa.prod_gen, add_comm]

omit [Fintype I] [DecidableEq I] [Algebra ℚ K] in
variable (K) in
/-- **The charge of a generator**: the number `∑_{a ∈ I} wt_a`, so `1` for `Ê_{a,r}`, `-1` for `Ê_{r,a}`, `0` for the
currents of `𝔤𝔩(M|L)` and for `Ê_rs` with two rows of the block, and the sum of the weights of the rows of `I` for a
letter `m_j`. -/
def letterCharge (x : Neg I q ⊕ J) : ℤ := ∑ a : I, genRowWt K q ρ (.inr a) x

/-- **The charge on the affine algebra of `𝔭` with letters**: the zero mode of the current `∑_{a ∈ I} Ê_aa`. -/
def chargeExt : Module.End K (NegExt q Ψ ρ) := ∑ a : I, prod (𝕜 := K) 0 (negIncl q Ψ ρ (neg p q Ψ (.inr a) (.inr a)))

/-- The charge and the creation operators: `[J₍₀₎, a₍ₘ₎] = c(a) a₍ₘ₎`. -/
theorem chargeExt_op (x : Neg I q ⊕ J) (m : ℤ) (v : NegExt q Ψ ρ) :
    chargeExt q Ψ ρ (Voa.op _ x m v) =
      Voa.op _ x m (chargeExt q Ψ ρ v) + (letterCharge K q ρ x : K) • Voa.op _ x m v := by
  rw [chargeExt, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  simp only [prod_neg_op, Finset.sum_add_distrib, letterCharge, Int.cast_sum, Finset.sum_smul]

/-- **The words are eigenvectors of the charge**, with the sum of the charges of the letters. -/
theorem chargeExt_word (l : List ((Neg I q ⊕ J) × ℤ)) :
    chargeExt q Ψ ρ (Voa.word _ l) = (((l.map fun y => letterCharge K q ρ y.1).sum : ℤ) : K) • Voa.word _ l := by
  induction l with
  | nil =>
    rw [Voa.word_nil, List.map_nil, List.sum_nil, Int.cast_zero, zero_smul, chargeExt, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun a _ => by rw [← Voa.vac_eq, prod_vac_nonneg _ _ le_rfl]
  | cons y l ih =>
    rw [Voa.word_cons, chargeExt_op, ih, map_smul, ← add_smul, List.map_cons, List.sum_cons, Int.cast_add, add_comm]

variable {q Ψ ρ} in
/-- The energy operator of the line weight with a flow and the creation operators. -/
theorem flowLineEnergy_op (g : Fin n → ℕ) (x : Neg I q ⊕ J) (m : ℤ) (v : NegExt q Ψ ρ) :
    flowLineEnergy q g Ψ ρ (Voa.op _ x m v) =
      Voa.op _ x m (flowLineEnergy q g Ψ ρ v) + (flowLineDeg q g ρ x m : K) • Voa.op _ x m v := by
  rw [flowLineEnergy, degOp_op, add_comm]

variable {q Ψ ρ} in
/-- **The words are eigenvectors of the energy.** -/
theorem flowLineEnergy_word (g : Fin n → ℕ) (l : List ((Neg I q ⊕ J) × ℤ)) :
    flowLineEnergy q g Ψ ρ (Voa.word _ l) = (wordDeg (flowLineDeg q g ρ) l : K) • Voa.word _ l :=
  degOp_word _ l

omit [Algebra ℚ K] in
/-- The words in creation operators span the affine algebra of `𝔭` with letters. -/
private theorem span_creationWords : Submodule.span K {v | ∃ l : List ((Neg I q ⊕ J) × ℤ), (∀ y ∈ l, y.2 < 0) ∧
    v = Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ)) l} = ⊤ := Voa.span_word _

/-- **The energy and the charge commute.** -/
theorem flowLineEnergy_comp_chargeExt (g : Fin n → ℕ) :
    flowLineEnergy q g Ψ ρ * chargeExt q Ψ ρ = chargeExt q Ψ ρ * flowLineEnergy q g Ψ ρ := by
  refine LinearMap.ext_on (span_creationWords q Ψ ρ) ?_
  rintro _ ⟨l, -, rfl⟩
  rw [mul_apply_eq_comp, mul_apply_eq_comp, chargeExt_word, map_smul, flowLineEnergy_word, map_smul,
    chargeExt_word, smul_comm]

omit [Algebra ℚ K] in
/-- A subspace spanned by words is stable under every operator for which the words are eigenvectors. -/
private theorem span_words_stable {T : Module.End K (NegExt q Ψ ρ)} {f : List ((Neg I q ⊕ J) × ℤ) → K}
    (hT : ∀ l, T (Voa.word _ l) = f l • Voa.word _ l) {S : Set (List ((Neg I q ⊕ J) × ℤ))} :
    ∀ v ∈ Submodule.span K (Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ)) '' S),
      T v ∈ Submodule.span K (Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ)) '' S) := by
  intro v hv
  refine (Submodule.span_le (p := (Submodule.span K (Voa.word _ '' S)).comap T)).mpr ?_ hv
  rintro _ ⟨l, hl, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, hT]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, hl, rfl⟩)

omit [Algebra ℚ K] in
/-- An operator for which all words are eigenvectors with integral eigenvalues is diagonalizable with integral
eigenvalues: the sum of its eigenspaces for the integers is the whole space, because the words span it. -/
theorem iSup_eigenspace_words {T : Module.End K (NegExt q Ψ ρ)} {f : List ((Neg I q ⊕ J) × ℤ) → ℤ}
    (hT : ∀ l, T (Voa.word _ l) = (f l : K) • Voa.word _ l) : ⨆ w : ℤ, Module.End.eigenspace T (w : K) = ⊤ := by
  rw [eq_top_iff, ← span_creationWords q Ψ ρ, Submodule.span_le]
  rintro _ ⟨l, -, rfl⟩
  exact Submodule.mem_iSup_of_mem (f l) (Module.End.mem_eigenspace_iff.mpr (hT l))

/-- The charge is diagonalizable with integral eigenvalues. -/
theorem iSup_eigenspace_chargeExt : ⨆ w : ℤ, Module.End.eigenspace (chargeExt q Ψ ρ) (w : K) = ⊤ :=
  iSup_eigenspace_words q Ψ ρ (chargeExt_word q Ψ ρ)

/-- The energy is diagonalizable with integral eigenvalues. -/
theorem iSup_eigenspace_flowLineEnergy (g : Fin n → ℕ) :
    ⨆ w : ℤ, Module.End.eigenspace (flowLineEnergy q g Ψ ρ) (w : K) = ⊤ :=
  iSup_eigenspace_words q Ψ ρ (flowLineEnergy_word g)

variable [Finite J] in
omit [Algebra ℚ K] in
/-- The spaces of the vectors of rank smaller than `k` are spanned by words. -/
private theorem rankLT_eq_span (k : ℕ) : rankLT ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (negFlowRank q ρ) k =
    Submodule.span K (Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ)) ''
      {l | (∀ y ∈ l, y.2 < 0) ∧ wordRank (negFlowRank q ρ) l < k}) := by
  rw [rankLT]
  congr 1
  ext v
  constructor
  · rintro ⟨l, h1, h2, rfl⟩
    exact ⟨l, ⟨h1, h2⟩, rfl⟩
  · rintro ⟨l, ⟨h1, h2⟩, rfl⟩
    exact ⟨l, h1, h2, rfl⟩

variable [Finite J] in
/-- The charge preserves the spaces of the vectors of rank smaller than `k`. -/
theorem chargeExt_mem_rankLT {k : ℕ} {v : NegExt q Ψ ρ}
    (hv : v ∈ rankLT ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (negFlowRank q ρ) k) :
    chargeExt q Ψ ρ v ∈ rankLT ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (negFlowRank q ρ) k := by
  rw [rankLT_eq_span] at hv ⊢
  exact span_words_stable q Ψ ρ (chargeExt_word q Ψ ρ) v hv

variable [Finite J] in
/-- The energy preserves the spaces of the vectors of rank smaller than `k`. -/
theorem flowLineEnergy_mem_rankLT (g : Fin n → ℕ) {k : ℕ} {v : NegExt q Ψ ρ}
    (hv : v ∈ rankLT ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (negFlowRank q ρ) k) :
    flowLineEnergy q g Ψ ρ v ∈ rankLT ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (negFlowRank q ρ) k := by
  rw [rankLT_eq_span] at hv ⊢
  exact span_words_stable q Ψ ρ (flowLineEnergy_word g) v hv

/-- **The modes of the currents of `𝔤𝔩(M|L)` preserve the closed vectors.** -/
theorem op_curr_mem_closedFlow {g : Fin n → ℕ} (a b : I) (m : ℤ) {v : NegExt q Ψ ρ} (hv : v ∈ closedFlow q g Ψ ρ) :
    Voa.op _ (.inl ⟨(.inr a, .inr b), (sub_self _).le⟩) m v ∈ closedFlow q g Ψ ρ := by
  have h := flowAct_mem_closedFlow q g Ψ ρ (innerCurr_mem p q Ψ (a, b)) m hv
  rw [flowAct_innerCurr, hookExtCurrents_prod] at h
  split_ifs at h
  · have h2 := Submodule.sub_mem _ h (Submodule.smul_mem _ ((g q : K) * sgn K (p a)) hv)
    simpa using h2
  · simpa using h

/-- **The charge preserves the closed vectors.** -/
theorem chargeExt_mem_closedFlow {g : Fin n → ℕ} {v : NegExt q Ψ ρ} (hv : v ∈ closedFlow q g Ψ ρ) :
    chargeExt q Ψ ρ v ∈ closedFlow q g Ψ ρ := by
  rw [chargeExt, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [negIncl_neg q Ψ ρ (sub_self _).le, Voa.prod_gen]
  exact op_curr_mem_closedFlow q Ψ ρ a a 0 hv

end Charge

/-! ### Closed vectors with a given leading word -/

section Lift

variable [Finite J]

omit [Algebra ℚ K] in
/-- The rank of the word `a₁₍ₘ₁₎ ⋯ aᵣ₍ₘᵣ₎ m_j` is the sum of the ranks of the letters and of `m_j`. -/
theorem wordRank_weylList (s : List (Neg I q × ℤ)) (j : J) :
    wordRank (negFlowRank q ρ) (weylList s j) = wordRank (fun x => flowRank I q (.inl x)) s + flowLetterRank q ρ j := by
  simp [weylList, wordRank, Function.comp_def]

/-- **Words in free letters are closed up to lower rank.** Let `s` be a word in creation operators of the hatted
currents that have a free letter, for a flow with `IsFlow`. The differential with the flow of the word `s m_j` has a
smaller rank than the word, and the leading part of the word is `± m_j ⊗ s` up to lower rank. -/
theorem word_free_lift {g : Fin n → ℕ} (hg : IsFlow p q g) (j : J) : ∀ s : List (Neg I q × ℤ),
    (∀ y ∈ s, y.2 < 0 ∧ flowFree g y.1.1 y.2 ≠ none) →
    extFlowQ q g Ψ ρ (negToExtExt q Ψ ρ (Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (weylList s j))) ∈
      rankLT ((extOPE p q Ψ).extend (extRep q Ψ ρ)) (extFlowRank q ρ)
        (wordRank (fun x => flowRank I q (.inl x)) s + flowLetterRank q ρ j) ∧
    ∃ ε : K, ε * ε = 1 ∧ flowLeading q g Ψ ρ (Voa.word _ (weylList s j)) -
      ε • (Finsupp.single j 1 ⊗ₜ flowWord K p g s) ∈
        flowRankLT q g ρ (wordRank (fun x => flowRank I q (.inl x)) s + flowLetterRank q ρ j)
  | [], _ => by
    have hw : Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (weylList [] j) = letterVec (negRep q Ψ ρ) j := rfl
    refine ⟨?_, 1, one_mul 1, ?_⟩
    · have h1 : negToExtExt q Ψ ρ (letterVec (negRep q Ψ ρ) j) = Voa.op _ (.inr j) (-1) (Voa.vac _) :=
        negToExtExt_gen q Ψ ρ (.inr j)
      have h2 := extFlowQ_op_letter q g Ψ ρ j (-1) (k := 0) (v := Voa.vac _)
        (word_mem_rankLT (l := []) (by simp) (by simp))
      rw [extFlowQ_vac _ _ _ _ hg, map_zero, smul_zero, sub_zero] at h2
      rw [hw, h1, wordRank_nil, zero_add]
      exact h2
    · rw [hw, flowLeading_letterVec, one_smul]
      change Finsupp.single j 1 ⊗ₜ Voa.vac _ - Finsupp.single j 1 ⊗ₜ Voa.vac _ ∈ _
      rw [sub_self]
      exact zero_mem _
  | (x, m) :: s, hs => by
    obtain ⟨⟨hm, hfree⟩, hs'⟩ := List.forall_mem_cons.mp hs
    obtain ⟨h1, ε, hε, h2⟩ := word_free_lift hg j s hs'
    obtain ⟨h5, h6⟩ := (flowFree_ne_none_iff J hm).mp hfree
    set k := wordRank (fun x => flowRank I q (.inl x)) s + flowLetterRank q ρ j with hk
    have hk' : wordRank (fun x => flowRank I q (.inl x)) ((x, m) :: s) + flowLetterRank q ρ j =
        flowRank I q (.inl x) + k := by
      rw [wordRank_cons, add_assoc]
    rw [hk']
    have hw : Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (weylList ((x, m) :: s) j) =
        Voa.op _ (.inl x) m (Voa.word _ (weylList s j)) := rfl
    have hv : Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (weylList s j) ∈
        rankLT _ (negFlowRank q ρ) (k + 1) :=
      word_mem_rankLT (weylList_neg (fun y hy => (hs' y hy).1) j) (by rw [wordRank_weylList]; omega)
    set δ := Parity.koszulSign K (rowParity p x.1.1 + rowParity p x.1.2) (ρ.par j) with hδ
    refine ⟨?_, ε * δ, ?_, ?_⟩
    · have h7 := extFlowQ_op_of_modePartner q Ψ ρ hg h5 hm h6 ((negToExtExt_mem_flowRankLT q Ψ ρ).mpr hv)
      have h9 := creation_mem_rankLT (.inl (.inl x) : (Neg I q ⊕ Pos I q) ⊕ J) hm h1
      rw [show extFlowRank q ρ (.inl (.inl x)) = flowRank I q (.inl x) from rfl] at h9
      have h8 := add_mem h7 (Submodule.smul_mem _ (sgn K (rowParity (n := n) p x.1.1 + rowParity p x.1.2)) h9)
      rw [sub_add_cancel] at h8
      rw [hw, Voa.hom_op (negToExtExt_gen q Ψ ρ)]
      exact h8
    · have hδ2 : δ * δ = 1 := Parity.koszulSign_mul_self K _ _
      linear_combination (δ * δ) * hε + hδ2
    · have h3 := flowLeading_op q Ψ ρ (g := g) x h5 hm hv
      have h4 := flowTensorOp_mem_flowRankLT (q := q) (ρ := ρ) x hm h2
      rw [map_sub, map_smul, flowTensorOp_single] at h4
      have h10 := add_mem h3 h4
      rw [sub_add_sub_cancel, smul_smul] at h10
      rw [hw]
      exact h10

variable {q} {g : Fin n → ℕ}

/-- **Closed vectors with a given leading word.** Let `g` be a flow with `IsFlowShape`, `g = g' + c` with `IsFlow g'`,
and let `s` be a word in creation operators that have a free letter for `g'`. There is a closed vector `v` with
`v - s m_j` of a smaller rank, which is an eigenvector of the energy and of the charge, with the eigenvalues of the
word `s m_j`. -/
theorem exists_closed_lift {g' : Fin n → ℕ} (hg' : IsFlow p q g') (c : ℕ) (j : J) (s : List (Neg I q × ℤ))
    (hs : ∀ y ∈ s, y.2 < 0 ∧ flowFree g' y.1.1 y.2 ≠ none) :
    ∃ v ∈ closedFlow q (fun i => g' i + c) Ψ ρ, v - Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (weylList s j) ∈
      rankLT ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (negFlowRank q ρ)
        (wordRank (fun x => flowRank I q (.inl x)) s + flowLetterRank q ρ j) ∧
      flowLineEnergy q (fun i => g' i + c) Ψ ρ v =
        (wordDeg (flowLineDeg q (fun i => g' i + c) ρ) (weylList s j) : K) • v ∧
      chargeExt q Ψ ρ v = ((((weylList s j).map fun y => letterCharge K q ρ y.1).sum : ℤ) : K) • v := by
  obtain ⟨h1, -⟩ := word_free_lift q Ψ ρ hg' j s hs
  set w := Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (weylList s j) with hw_def
  -- the differential of the word is exact, with a bound for the rank
  have hw : w ∈ weyl (negRep q Ψ ρ) := Submodule.subset_span ⟨s, j, fun y hy => (hs y hy).1, rfl⟩
  obtain ⟨u, hu1, hu2, hu3, hu4⟩ := exists_weyl_apply_eq_flow q Ψ ρ hg' (e := 0 + 1) (by norm_num) _
    (extFlowQ_mem_weyl q g' Ψ ρ (negToExtExt_mem_weyl q Ψ ρ hw)) h1
    (extFlowQ_mem_degSpan q g' Ψ ρ (negToExtExt_mem_degSpan q Ψ ρ w)) (extFlowQ_extFlowQ q g' Ψ ρ _)
  rw [add_sub_cancel_right] at hu3
  obtain ⟨u, hu5, rfl⟩ := exists_negToExtExt_eq q Ψ ρ hu1 hu3
  have hz : w - u ∈ closedFlow q (fun i => g' i + c) Ψ ρ := by
    rw [closedFlow_add]
    exact (mem_closedFlow_iff_extFlowQ q g' Ψ ρ).mpr ⟨sub_mem hw hu5, by rw [map_sub, map_sub, hu4, sub_self]⟩
  have hzR : (w - u) - w ∈ rankLT ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (negFlowRank q ρ)
      (wordRank (fun x => flowRank I q (.inl x)) s + flowLetterRank q ρ j) := by
    rw [sub_sub_cancel_left]
    exact neg_mem ((negToExtExt_mem_flowRankLT q Ψ ρ).mp hu2)
  -- the components for the eigenvalues of the word
  have hE := iSup_eigenspace_flowLineEnergy q Ψ ρ (fun i => g' i + c)
  have hC := iSup_eigenspace_chargeExt q Ψ ρ
  set e₀ := wordDeg (flowLineDeg q (fun i => g' i + c) ρ) (weylList s j)
  set c₀ := ((weylList s j).map fun y => letterCharge K q ρ y.1).sum
  have hwE : w ∈ Module.End.eigenspace (flowLineEnergy q (fun i => g' i + c) Ψ ρ) (e₀ : K) :=
    Module.End.mem_eigenspace_iff.mpr (flowLineEnergy_word _ _)
  have hwC : w ∈ Module.End.eigenspace (chargeExt q Ψ ρ) (c₀ : K) :=
    Module.End.mem_eigenspace_iff.mpr (chargeExt_word q Ψ ρ _)
  -- the energy preserves the eigenspaces of the charge
  have hstab : ∀ x ∈ Module.End.eigenspace (chargeExt q Ψ ρ) (c₀ : K),
      flowLineEnergy q (fun i => g' i + c) Ψ ρ x ∈ Module.End.eigenspace (chargeExt q Ψ ρ) (c₀ : K) := fun x hx => by
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    have h2 := congrArg (fun T : Module.End K (NegExt q Ψ ρ) => T x)
      (flowLineEnergy_comp_chargeExt q Ψ ρ (fun i => g' i + c))
    simp only [mul_apply_eq_comp] at h2
    rw [← h2, hx, map_smul]
  refine ⟨eigenComp hE e₀ (eigenComp hC c₀ (w - u)), ?_, ?_, ?_, ?_⟩
  · exact eigenComp_mem hE (fun x hx => flowLineEnergy_mem_closedFlow hx)
      (eigenComp_mem hC (fun x hx => chargeExt_mem_closedFlow q Ψ ρ hx) hz c₀) e₀
  · have h2 : eigenComp hE e₀ (eigenComp hC c₀ (w - u)) - w = eigenComp hE e₀ (eigenComp hC c₀ ((w - u) - w)) := by
      simp only [map_sub, eigenComp_of_mem hC hwC, eigenComp_of_mem hE hwE]
    rw [h2]
    exact eigenComp_mem hE (fun x hx => flowLineEnergy_mem_rankLT q Ψ ρ _ hx)
      (eigenComp_mem hC (fun x hx => chargeExt_mem_rankLT q Ψ ρ hx) hzR c₀) e₀
  · exact Module.End.mem_eigenspace_iff.mp (eigenComp_mem_eigenspace hE e₀ _)
  · exact Module.End.mem_eigenspace_iff.mp (eigenComp_mem hE hstab (eigenComp_mem_eigenspace hC c₀ _) e₀)

end Lift

end W1Infinity.BRST.Hook
