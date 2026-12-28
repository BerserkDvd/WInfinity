module

public import W1Infinity.BRST.SpectralFlow.Twist.ClosedFree
public import W1Infinity.BRST.SpectralFlow.LeadingTerms.FlowLineEnergy
public import W1Infinity.BRST.LineOperators.Columns.ColumnEnergy
public import W1Infinity.BRST.LineOperators.LeadingTerms.ZeroModeCasimir

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The Weyl module of `𝔭` as a module induced from the cross words

Let `𝔭` be the subalgebra of `𝔤𝔩(M+n|L)` of the matrix units `E_rs` with `col r ≥ col s`, and `𝔩 ⊂ 𝔭` the column
algebra of the `E_rs` with `col r = col s`. The other matrix units of `𝔭`, the *cross* matrix units, span an ideal of
`𝔭`. By the theorem of Poincaré–Birkhoff–Witt the Weyl module `V_ρ(𝔭)` is induced from `Y = U(cross₋) ⊗ ρ`:

    V_ρ(𝔭) = Ind_{𝔩[t]}^{𝔩̂} Y,      Y = ⊕_w Y_w,

where `Y_w` is spanned by the words `c m_j` of cross letters of the mode weight `w` (the sum of the negatives of the
modes) applied to the letters. This file contains the filtration of `V_ρ(𝔭)` by the induced modules of `Y_{≤ w}` and the
triangular form of the operators that commute with the column algebra.

* `crossSpan w`: **the space `Y_w`**; `indSpan w`: **the induced module of `Y_{≤ w}`**, the span of the words in the
  currents of the columns applied to `Y_{≤ w}`. `weyl_le_iSup_indSpan`: the Weyl module is contained in the union of
  the spaces `indSpan W`.
* `op_mem_crossSpan`: **the nonnegative modes `Ê_z₍d₎` of the currents of `𝔭` map `Y_w` to `Y_{w-d}`**, because the
  cross matrix units span an ideal with the form zero. In particular the zero modes of the currents of the columns
  preserve `Y_w`, and their positive modes map `Y_w` to `indSpan (w - 1)`. `finiteDimensional_crossSpan`: `Y_w` is
  finite dimensional, if the basis of `ρ` is finite.
* `sugawara_sub_casimirOp_mem`: for currents of `𝔤𝔩(M|L)` and a subspace `N` that is stable under their modes, the
  Sugawara operator is `(2Ψ)⁻¹` times the Casimir operator of the zero modes modulo `N` on the vectors whose positive
  modes lie in `N`.
* `columnCasimirOp`: **the Casimir operator `C = ∑_c C_c + ∑_r s_r Ê_rr₍₀₎` of the column algebra**, with the integers
  `s_r = sideDim` of the columns. It commutes with the zero modes of the currents of the columns
  (`columnCasimirOp_zero`), and `exists_columnCasimirOp_factors`: on a finite dimensional subspace that is stable under
  these zero modes a product of factors `C - μ` with integers `μ` vanishes.
* `exists_prod_mem_indSpan_zero`: **the triangular structure.** Let the basis of `ρ` be finite, let `X` commute with the
  modes of the currents of the columns, and let `X y = Ψ⁻¹ C y + h(w) y` modulo `indSpan (w - 1)` for `y ∈ Y_w`. Then
  for every `v ∈ indSpan W` a product of factors `X - (Ψ⁻¹ μ + h(w))` with integers `μ` and `w ≥ 1` maps `v` to
  `indSpan 0`, the module induced from the letters.

*Proof of the triangular structure.* `X` commutes with the column algebra, so it acts on `u y` by `u X y`. On `Y_w`,
`X - Ψ⁻¹ C - h(w)` lowers the filtration, and `∏ (C - μ)` vanishes on the finite dimensional space `Y_w` (a composition
series: a highest weight vector of every column has an integral Casimir number, `exists_highest`, `casimir_int`). So
`∏ (X - Ψ⁻¹ μ - h(w))` maps `indSpan w` to `indSpan (w - 1)`, and one proceeds by induction on `w`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra

open Cohomology (Currents Form prod_sum_left)
open Cohomology.GlSuper (gl glInverse z)

variable {K : Type*} [Field K] [Algebra ℚ K] {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → Parity} {Ψ : K}
  {A : Type*} [AddCommGroup A] [Module K A] [VertexSuperAlgebra K A] {κ : Form (gl K p)} (X : Currents κ A)

/-- **The Sugawara operator and the Casimir operator modulo a stable subspace.** Let `N` be stable under all modes of
the currents, and let the positive modes map `x` into `N`. Then `L x - (2Ψ)⁻¹ C x` belongs to `N`, where `C` is the
Casimir operator of the zero modes. -/
theorem sugawara_sub_casimirOp_mem (h2 : (2 * Ψ)⁻¹ * (2 * Ψ) = 1) {N : Submodule K A}
    (hN : ∀ a (m : ℤ), ∀ u ∈ N, prod (𝕜 := K) m (X.X a) u ∈ N) {x : A}
    (hx : ∀ a (m : ℕ), prod (𝕜 := K) ((m : ℤ) + 1) (X.X a) x ∈ N) :
    X.L (glInverse K p h2) x - (2 * Ψ)⁻¹ • casimirOp X x ∈ N := by
  set Y := glInverse K p h2 with hY
  -- a normal ordered product of two currents: all terms except one contain a positive mode applied to `x`
  have h : ∀ a c, prod (𝕜 := K) 1 (prod (𝕜 := K) (-1) (X.X a) (X.X c)) x - glSign K p a c • z X c (z X a x) ∈
      N := fun a c => by
    rw [borcherds_normal_order (𝕜 := K) _ 1 (X.par a) (X.par c)]
    obtain ⟨M₁, h₁⟩ := truncation_nat (𝕜 := K) (X.X c) x 1
    obtain ⟨M₂, h₂⟩ := truncation_nat (𝕜 := K) (X.X a) x 0
    rw [finiteSum_eq_sum_range (N := max M₁ M₂ + 1) fun j hj => by
      have h3 := h₂ j (by omega)
      rw [zero_add] at h3
      rw [h₁ j (by omega), h3, map_zero, map_zero, smul_zero, add_zero], Finset.sum_range_succ', add_sub_assoc]
    refine add_mem (sum_mem fun j _ => add_mem (hN a _ _ ?_) (Submodule.smul_mem _ _ (hN c _ _ ?_))) ?_
    · have := hx c (j + 1)
      rwa [show ((j + 1 : ℕ) : ℤ) + 1 = 1 + ((j + 1 : ℕ) : ℤ) by ring] at this
    · exact hx a j
    have e : prod (𝕜 := K) (1 - 1 - ((0 : ℕ) : ℤ)) (X.X c) (prod (𝕜 := K) ((0 : ℕ) : ℤ) (X.X a) x) =
        z X c (z X a x) := by simp [z]
    rw [e]
    change _ + glSign K p a c • z X c (z X a x) - glSign K p a c • z X c (z X a x) ∈ _
    rw [add_sub_cancel_right]
    refine hN a _ _ ?_
    have := hx c 0
    rwa [show ((0 : ℕ) : ℤ) + 1 = 1 + ((0 : ℕ) : ℤ) by ring] at this
  -- the sum of the remaining terms is the Casimir operator
  have h1 : X.L Y x = ∑ a, ∑ c, Y.Y a c • prod (𝕜 := K) 1 (prod (𝕜 := K) (-1) (X.X a) (X.X c)) x := by
    simp only [Currents.L, Currents.Ω, prod_sum_left, map_smul, LinearMap.smul_apply]
  have h3 : ∑ a, ∑ c, Y.Y a c • glSign K p a c • z X c (z X a x) = (2 * Ψ)⁻¹ • casimirOp X x := by
    rw [casimirOp_apply, ← GlRep.sum_strForm (p := p) (2 * Ψ)⁻¹ fun a b => z X a (z X b x), Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    rw [smul_smul, Y.symm c a, show (gl K p).ε c a = glSign K p c a from rfl]
    congr 1
    change glSign K p c a * ((2 * Ψ)⁻¹ * strForm p c a) * glSign K p c a = (2 * Ψ)⁻¹ * strForm p c a
    linear_combination (2 * Ψ)⁻¹ * strForm p c a * glSign_mul_self (R := K) p c a
  rw [h1, ← h3, ← Finset.sum_sub_distrib]
  refine sum_mem fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact sum_mem fun c _ => by rw [← smul_sub]; exact Submodule.smul_mem _ _ (h a c)

end W1Infinity.BRST

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE

variable {K : Type*} [Field K] [Algebra ℚ K] {I J : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  (q : Fin n) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J)

-- `free_root_weyl` for the Weyl module of `𝔭`
example (hq : (q : ℕ) = 0) (α : ℕ) := (isRootFamily_negRoots p q Ψ hq α).free_root_weyl (ρ := negRep q Ψ ρ)
  (negOPE_isLie p q Ψ)

-- `free_root_weyl` for the reduced complex, in every ghost number
example [Finite J] (hq : (q : ℕ) = 0) (α : ℕ) (d : ℤ) := (isRootFamily_extRoots p q Ψ hq α).free_root_weyl_degSpan
  (ρ := extRep q Ψ ρ) (extOPE_isLie p q Ψ) (hookExactnessLetters q Ψ ρ).extend.degree (fun _ => rfl) d

/-- **A cross letter**: a creation mode `Ê_x₍ₘ₎`, `m < 0`, of a matrix unit `x = E_rs` of `𝔭` with `col r > col s`, so
`deg x < 0`. These are the matrix units of `𝔭` that do not belong to the column algebra. -/
def IsCrossLetter (y : Neg I q × ℤ) : Prop := deg q y.1.1 < 0 ∧ y.2 < 0

/-- **The mode weight of a word** `y₁₍₋ₖ₁₎ ⋯ y_r₍₋ₖᵣ₎`: the number `k₁ + ⋯ + k_r`. -/
def modeWeight (c : List (Neg I q × ℤ)) : ℤ := (c.map fun y => -y.2).sum

/-- **The cross words of the mode weight `w`**: the span of the vectors `c m_j`, where `c` is a word of cross letters
of mode weight `w` and `m_j` a letter. It is the part `Y_w` of `Y = U(cross₋) ⊗ ρ` of the mode weight `w`. -/
def crossSpan (w : ℤ) : Submodule K (NegExt q Ψ ρ) :=
  Submodule.span K {v | ∃ (c : List (Neg I q × ℤ)) (j : J), (∀ y ∈ c, IsCrossLetter q y) ∧ modeWeight q c = w ∧
    v = negWordOp q Ψ ρ c (letterVec (negRep q Ψ ρ) j)}

variable {q Ψ ρ}

omit [Algebra ℚ K] in
/-- The bracket of a matrix unit of `𝔭` with a cross matrix unit consists of cross matrix units. -/
theorem deg_neg_of_mem_support_lin {z y c : Neg I q} (hy : deg q y.1 < 0)
    (hc : c ∈ ((negOPE p q Ψ).lin z y).support) : deg q c.1 < 0 := by
  have hc' : c.1 ∈ (glBracket (R := K) (rowParity (n := n) p) z.1 y.1).support := by
    have h := Finsupp.mem_support_iff.mp hc
    rw [show (negOPE p q Ψ).lin z y = (glBracket (rowParity (n := n) p) z.1 y.1).subtypeDomain
      (fun x => deg q x ≤ 0) from rfl, Finsupp.subtypeDomain_apply] at h
    exact Finsupp.mem_support_iff.mpr h
  have := deg_of_mem_support p q hc'
  have := z.2
  omega

omit [Algebra ℚ K] in
/-- The constant terms of a matrix unit of `𝔭` with a cross matrix unit vanish. -/
theorem const_cross {z y : Neg I q} (hy : deg q y.1 < 0) (m k : ℤ) :
    ((negOPE p q Ψ).extend (negRep q Ψ ρ)).const (.inl z) (.inl y) m k = 0 := by
  have h1 : columnForm p q Ψ z.1 y.1 = 0 := by
    rw [columnForm, ite_eq_right]
    intro h
    omega
  simp only [LinearOPE.const]
  change (if m + k = -1 then (0 : K) else 0) + (if m + k = 0 then (m : K) * columnForm p q Ψ z.1 y.1 else 0) = 0
  rw [h1]
  simp


omit [Algebra ℚ K] in
/-- **Prepending a cross letter** to a word of `crossSpan w` raises the mode weight by `-m`. -/
theorem op_mem_crossSpan_of_cross {y : Neg I q × ℤ} (hy : IsCrossLetter q y) {w : ℤ} {v : NegExt q Ψ ρ}
    (hv : v ∈ crossSpan q Ψ ρ w) :
    Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl y.1) y.2 v ∈ crossSpan q Ψ ρ (w - y.2) := by
  refine (Submodule.span_le (p := (crossSpan q Ψ ρ (w - y.2)).comap
    (Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl y.1) y.2))).mpr ?_ hv
  rintro _ ⟨c, j, hc, rfl, rfl⟩
  refine Submodule.subset_span ⟨y :: c, j, List.forall_mem_cons.mpr ⟨hy, hc⟩, ?_, (negWordOp_cons Ψ ρ _ _ _).symm⟩
  simp only [modeWeight, List.map_cons, List.sum_cons]
  ring

/-- **The nonnegative modes of the currents of `𝔭` on the cross words**: they lower the mode weight by the mode. -/
theorem op_word_mem_crossSpan (j : J) : ∀ (c : List (Neg I q × ℤ)), (∀ y ∈ c, IsCrossLetter q y) →
    ∀ (z : Neg I q) (d : ℤ), 0 ≤ d →
      Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl z) d
        (negWordOp q Ψ ρ c (letterVec (negRep q Ψ ρ) j)) ∈ crossSpan q Ψ ρ (modeWeight q c - d)
  | [], _, z, d, hd => by
    rw [negWordOp_nil]
    rcases eq_or_lt_of_le hd with rfl | hd
    · rw [op_letterVec_zero, letterMap, Finsupp.linearCombination_apply]
      exact Submodule.finsuppSum_mem _ _ _ _ fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨[], i, by simp, by simp [modeWeight], by rw [negWordOp_nil]⟩)
    · rw [op_letterVec_pos _ _ _ (by omega)]
      exact zero_mem _
  | y :: c, hc, z, d, hd => by
    obtain ⟨hy, hc'⟩ := List.forall_mem_cons.mp hc
    have hw : modeWeight q (y :: c) - d = modeWeight q c - (d + y.2) := by
      simp only [modeWeight, List.map_cons, List.sum_cons]
      ring
    rw [negWordOp_cons, Voa.op_op, hw, const_cross hy.1, zero_smul, add_zero]
    refine add_mem (Submodule.smul_mem _ _ ?_) ?_
    · -- the mode passes the cross letter
      have h1 := op_mem_crossSpan_of_cross hy (op_word_mem_crossSpan j c hc' z d hd)
      rwa [show modeWeight q c - d - y.2 = modeWeight q c - (d + y.2) by ring] at h1
    · -- the terms of the bracket
      rw [extend_lin_inl_inl, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply]
      refine Submodule.finsuppSum_mem _ _ _ _ fun c'' hc'' => Submodule.smul_mem _ _ ?_
      have hdeg := deg_neg_of_mem_support_lin hy.1 (Finsupp.mem_support_iff.mpr hc'')
      by_cases hm : d + y.2 < 0
      · have h1 := op_mem_crossSpan_of_cross (y := (c'', d + y.2)) ⟨hdeg, hm⟩
          (Submodule.subset_span ⟨c, j, hc', rfl, rfl⟩ : negWordOp q Ψ ρ c (letterVec (negRep q Ψ ρ) j) ∈
            crossSpan q Ψ ρ (modeWeight q c))
        exact h1
      · exact op_word_mem_crossSpan j c hc' c'' (d + y.2) (by omega)

/-- **The nonnegative modes of the currents of `𝔭` lower the mode weight**: `Ê_z₍d₎` maps `crossSpan w` to
`crossSpan (w - d)`. -/
theorem op_mem_crossSpan (z : Neg I q) {d : ℤ} (hd : 0 ≤ d) {w : ℤ} {v : NegExt q Ψ ρ}
    (hv : v ∈ crossSpan q Ψ ρ w) :
    Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl z) d v ∈ crossSpan q Ψ ρ (w - d) := by
  refine (Submodule.span_le (p := (crossSpan q Ψ ρ (w - d)).comap
    (Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl z) d))).mpr ?_ hv
  rintro _ ⟨c, j, hc, rfl, rfl⟩
  exact op_word_mem_crossSpan j c hc z d hd


/-- The modes of a generator of the algebra with letters are the modes of the hatted current. -/
theorem op_inl_eq (x : Neg I q) (m : ℤ) (v : NegExt q Ψ ρ) :
    Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl x) m v =
      prod (𝕜 := K) m (negIncl q Ψ ρ (neg p q Ψ x.1.1 x.1.2)) v := by
  rw [negIncl_neg q Ψ ρ x.2, Voa.prod_gen]

omit [Algebra ℚ K] in
/-- **Operators that are diagonal on the words**: if `[A, Ê_x₍ₘ₎] = a(x, m) Ê_x₍ₘ₎` and `A m_j = b_j m_j`, then the
word `c m_j` is an eigenvector of `A` with the eigenvalue `b_j + ∑_{y ∈ c} a(y)`. -/
theorem negWordOp_eigen (A : Module.End K (NegExt q Ψ ρ)) (a : Neg I q × ℤ → K) (b : J → K)
    (hA : ∀ (x : Neg I q) (m : ℤ) (v : NegExt q Ψ ρ), A (Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl x) m v) =
      Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl x) m (A v) +
        a (x, m) • Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl x) m v)
    (hb : ∀ j, A (letterVec (negRep q Ψ ρ) j) = b j • letterVec (negRep q Ψ ρ) j) (j : J) :
    ∀ c : List (Neg I q × ℤ), A (negWordOp q Ψ ρ c (letterVec (negRep q Ψ ρ) j)) =
      (b j + (c.map a).sum) • negWordOp q Ψ ρ c (letterVec (negRep q Ψ ρ) j)
  | [] => by rw [negWordOp_nil, hb, List.map_nil, List.sum_nil, add_zero]
  | y :: c => by
    rw [negWordOp_cons, hA, negWordOp_eigen A a b hA hb j c, map_smul, List.map_cons, List.sum_cons, ← add_smul]
    congr 1
    ring

/-- **The energy on the cross words** is the mode weight plus the zero mode of `∑_r Γ_r Ê_rr`, `Γ_r = rowGap I g r`. -/
theorem flowLineEnergy_of_mem_crossSpan (g : Fin n → ℕ) {w : ℤ} {v : NegExt q Ψ ρ} (hv : v ∈ crossSpan q Ψ ρ w) :
    flowLineEnergy q g Ψ ρ v = (w : K) • v + diagOp (negIncl q Ψ ρ) (fun r => (rowGap I g r : K)) v := by
  refine (Submodule.span_le (p := LinearMap.eqLocus (flowLineEnergy q g Ψ ρ)
    ((w : K) • LinearMap.id + diagOp (negIncl q Ψ ρ) (fun r => (rowGap I g r : K))))).mpr ?_ hv
  rintro _ ⟨c, j, hc, rfl, rfl⟩
  change flowLineEnergy q g Ψ ρ _ = ((modeWeight q c : ℤ) : K) • _ + diagOp (negIncl q Ψ ρ) _ _
  rw [negWordOp_eigen (flowLineEnergy q g Ψ ρ) (fun y => ((rowGap I g y.1.1.1 - rowGap I g y.1.1.2 - y.2 : ℤ) : K))
      (fun j => (flowBlockWeight g ρ j : K)) (fun x m v => by rw [flowLineEnergy_inl, add_comm])
      (flowLineEnergy_letterVec q g Ψ ρ) j c,
    negWordOp_eigen (diagOp (negIncl q Ψ ρ) (fun r => (rowGap I g r : K)))
      (fun y => ((rowGap I g y.1.1.1 - rowGap I g y.1.1.2 : ℤ) : K)) (fun j => (flowBlockWeight g ρ j : K))
      (fun x m v => by
        simp only [op_inl_eq]
        rw [diagOp_neg]
        push_cast
        rfl)
      (fun j => by rw [diagOp_letterVec, flowBlockWeight_eq_sum]; push_cast; rfl) j c, LinearMap.id_apply,
    ← add_smul]
  congr 1
  have key : ∀ c : List (Neg I q × ℤ), (c.map fun y => ((rowGap I g y.1.1.1 - rowGap I g y.1.1.2 - y.2 : ℤ) : K)).sum =
      ((modeWeight q c : ℤ) : K) + (c.map fun y => ((rowGap I g y.1.1.1 - rowGap I g y.1.1.2 : ℤ) : K)).sum := by
    intro c
    induction c with
    | nil => simp [modeWeight]
    | cons y c ih =>
      simp only [modeWeight, List.map_cons, List.sum_cons, Int.cast_add] at ih ⊢
      rw [ih]
      push_cast
      ring
  rw [key]
  ring


variable (q Ψ ρ) in
/-- **The induced module of the cross words of mode weight at most `w`**: the span of the vectors `u y` with a word `u`
in the modes of the currents of the columns and `y` in `crossSpan w'`, `w' ≤ w`. It is the induced module
`Ind_{𝔩[t]}^{𝔩̂} Y_{≤ w}` of the column algebra `𝔩`. -/
def indSpan (w : ℤ) : Submodule K (NegExt q Ψ ρ) :=
  Submodule.span K {v | ∃ (u : List (Neg I q × ℤ)) (w' : ℤ) (y : NegExt q Ψ ρ), (∀ x ∈ u, deg q x.1.1 = 0) ∧
    w' ≤ w ∧ y ∈ crossSpan q Ψ ρ w' ∧ v = negWordOp q Ψ ρ u y}

omit [Algebra ℚ K] in
/-- The cross words belong to `indSpan`. -/
theorem crossSpan_le_indSpan (w : ℤ) : crossSpan q Ψ ρ w ≤ indSpan q Ψ ρ w := fun y hy =>
  Submodule.subset_span ⟨[], w, y, by simp, le_rfl, hy, (negWordOp_nil Ψ ρ y).symm⟩

omit [Algebra ℚ K] in
/-- The spaces `indSpan w` increase with `w`. -/
theorem indSpan_mono : Monotone (indSpan q Ψ ρ) := fun _ _ h => Submodule.span_mono
  fun _ ⟨u, w', y, hu, hw', hy, e⟩ => ⟨u, w', y, hu, hw'.trans h, hy, e⟩

omit [Algebra ℚ K] in
/-- The modes of the currents of the columns preserve `indSpan w`. -/
theorem op_mem_indSpan {x : Neg I q} (hx : deg q x.1 = 0) (m : ℤ) {w : ℤ} {v : NegExt q Ψ ρ}
    (hv : v ∈ indSpan q Ψ ρ w) :
    Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl x) m v ∈ indSpan q Ψ ρ w := by
  refine (Submodule.span_le (p := (indSpan q Ψ ρ w).comap
    (Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl x) m))).mpr ?_ hv
  rintro _ ⟨u, w', y, hu, hw', hy, rfl⟩
  exact Submodule.subset_span ⟨(x, m) :: u, w', y, List.forall_mem_cons.mpr ⟨hx, hu⟩, hw', hy,
    (negWordOp_cons Ψ ρ (x, m) u y).symm⟩

omit [Algebra ℚ K] in
/-- The words in the currents of the columns preserve `indSpan w`. -/
theorem negWordOp_mem_indSpan {u : List (Neg I q × ℤ)} (hu : ∀ x ∈ u, deg q x.1.1 = 0) {w : ℤ}
    {v : NegExt q Ψ ρ} (hv : v ∈ indSpan q Ψ ρ w) : negWordOp q Ψ ρ u v ∈ indSpan q Ψ ρ w := by
  induction u with
  | nil => rwa [negWordOp_nil]
  | cons x u ih =>
    obtain ⟨hx, hu'⟩ := List.forall_mem_cons.mp hu
    rw [negWordOp_cons]
    exact op_mem_indSpan (x := x.1) hx x.2 (ih hu')

/-- The positive modes of the currents of the columns map `crossSpan w` to `indSpan (w - 1)`. -/
theorem pos_op_mem_indSpan (x : Neg I q) {m : ℤ} (hm : 0 < m) {w : ℤ} {v : NegExt q Ψ ρ}
    (hv : v ∈ crossSpan q Ψ ρ w) :
    Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl x) m v ∈ indSpan q Ψ ρ (w - 1) :=
  indSpan_mono (by omega) (crossSpan_le_indSpan _ (op_mem_crossSpan x hm.le hv))

omit [Algebra ℚ K] in
/-- An operator that commutes with the modes of the currents of the columns preserves `indSpan w`, if it maps the cross
words of mode weight `w' ≤ w` into it. -/
theorem map_mem_indSpan (X : Module.End K (NegExt q Ψ ρ))
    (hX : ∀ x : Neg I q, deg q x.1 = 0 → ∀ (m : ℤ) (v : NegExt q Ψ ρ),
      X (Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl x) m v) =
        Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl x) m (X v))
    {w : ℤ} (h : ∀ w' ≤ w, ∀ y ∈ crossSpan q Ψ ρ w', X y ∈ indSpan q Ψ ρ w) {v : NegExt q Ψ ρ}
    (hv : v ∈ indSpan q Ψ ρ w) : X v ∈ indSpan q Ψ ρ w := by
  refine (Submodule.span_le (p := (indSpan q Ψ ρ w).comap X)).mpr ?_ hv
  rintro _ ⟨u, w', y, hu, hw', hy, rfl⟩
  have e : ∀ u : List (Neg I q × ℤ), (∀ x ∈ u, deg q x.1.1 = 0) →
      X (negWordOp q Ψ ρ u y) = negWordOp q Ψ ρ u (X y) := by
    intro u hu
    induction u with
    | nil => rw [negWordOp_nil, negWordOp_nil]
    | cons x u ih =>
      obtain ⟨hx, hu'⟩ := List.forall_mem_cons.mp hu
      rw [negWordOp_cons, negWordOp_cons, hX x.1 hx, ih hu']
  show X (negWordOp q Ψ ρ u y) ∈ indSpan q Ψ ρ w
  rw [e u hu]
  exact negWordOp_mem_indSpan hu (h w' hw' y hy)


/-! ### The Casimir operator of the column algebra -/

section ColumnCasimir

open Cohomology.GlSuper (z glInverse exists_highest casimir_int wtSpace mem_wtSpace)

variable {W : Type*} [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W] (f : VertexAlgHom K (NegAlgebra p q Ψ) W)

variable (q Ψ) in
/-- **The Casimir operator of the column algebra** `C = ∑_c C_c + ∑_r s_r Ê_rr₍₀₎`: the sum of the Casimir operators of
the zero modes of the currents of the columns and the zero mode of `∑_r s_r Ê_rr`, where `s_r` is the integer
`sideDim` of the column of `r`. -/
def columnCasimirOp : Module.End K W :=
  ∑ i, casimirOp (columnCurrents f i) + diagOp f (fun r => sideDim K p q (col q r))

/-- Zero modes of the currents of different columns supercommute. -/
theorem zero_comm_of_ne {r s t u : Row n I} (h1 : col q r = col q s) (h2 : col q t = col q u)
    (h : col q r ≠ col q t) (v : W) :
    prod (𝕜 := K) 0 (f (neg p q Ψ r s)) (prod (𝕜 := K) 0 (f (neg p q Ψ t u)) v) =
      Parity.koszulSign K (rowParity p r + rowParity p s) (rowParity p t + rowParity p u) •
        prod (𝕜 := K) 0 (f (neg p q Ψ t u)) (prod (𝕜 := K) 0 (f (neg p q Ψ r s)) v) := by
  have e := Cohomology.comm_two (map_neg_homog f r s) (map_neg_homog f t u)
    (fun j _ => columnCurrents_comm f h1 h2 h j) 0 0 v
  rw [show prod (𝕜 := K) 0 (f (neg p q Ψ r s)) (f (neg p q Ψ t u)) = 0 from
    columnCurrents_comm f h1 h2 h 0, map_zero, LinearMap.zero_apply, Int.cast_zero, zero_smul, add_zero,
    add_zero] at e
  exact e

/-- The Casimir operator of the zero modes of the currents of one column commutes with the zero modes of the currents of
all columns. -/
theorem casimirOp_column_zero (i : Fin n) {r s : Row n I} (hrs : col q r = col q s) (v : W) :
    casimirOp (columnCurrents f i) (prod (𝕜 := K) 0 (f (neg p q Ψ r s)) v) =
      prod (𝕜 := K) 0 (f (neg p q Ψ r s)) (casimirOp (columnCurrents f i) v) := by
  by_cases hi : col q r = i
  · -- the column of the matrix unit
    subst hi
    exact casimirOp_z (X := columnCurrents f (col q r)) (⟨r, rfl⟩, ⟨s, hrs.symm⟩) v
  · -- another column: the zero modes supercommute, and the signs cancel in the products of two
    rw [casimirOp_apply, casimirOp_apply, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [z, columnCurrents_X]
    have ha : col q a.1 = i := a.2
    have hb : col q b.1 = i := b.2
    rw [zero_comm_of_ne f (hb.trans ha.symm) hrs (fun e => hi (e.symm.trans hb)) v, map_smul, map_smul,
      zero_comm_of_ne f (ha.trans hb.symm) hrs (fun e => hi (e.symm.trans ha)), smul_smul (Parity.koszulSign K _ _),
      Parity.add_comm (rowParity p b.1), Parity.koszulSign_mul_self, one_smul]

/-- **The Casimir operator of the column algebra commutes with the zero modes of the currents of the columns.** -/
theorem columnCasimirOp_zero {r s : Row n I} (hrs : col q r = col q s) (v : W) :
    columnCasimirOp q Ψ f (prod (𝕜 := K) 0 (f (neg p q Ψ r s)) v) =
      prod (𝕜 := K) 0 (f (neg p q Ψ r s)) (columnCasimirOp q Ψ f v) := by
  rw [columnCasimirOp, LinearMap.add_apply, LinearMap.add_apply, map_add, diagOp_neg, hrs, sub_self, zero_smul,
    add_zero, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  exact congrArg (· + _) (Finset.sum_congr rfl fun i _ => casimirOp_column_zero f i hrs v)

/-- **An eigenvector with an integral eigenvalue.** Let the vertex superalgebra be spanned by weight vectors, and
let `P ≠ 0` be a finite dimensional subspace that is stable under the zero modes of the currents of the columns. Then
`P` contains an eigenvector of the Casimir operator of the column algebra with an integral eigenvalue. -/
theorem exists_columnCasimirOp_eigen (hwt : ⨆ l, rowWeight f l = ⊤) {P : Submodule K W} [FiniteDimensional K P]
    (h0 : P ≠ ⊥) (hz : ∀ r s, col q r = col q s → ∀ v ∈ P, prod (𝕜 := K) 0 (f (neg p q Ψ r s)) v ∈ P) :
    ∃ v ∈ P, v ≠ 0 ∧ ∃ μ : ℤ, columnCasimirOp q Ψ f v = (μ : K) • v := by
  -- the columns in a finite set `S`: a subspace on which their Casimir operators are integers
  have key : ∀ S : Finset (Fin n), ∃ P' ≤ P, P' ≠ ⊥ ∧
      (∀ r s, col q r = col q s → ∀ v ∈ P', prod (𝕜 := K) 0 (f (neg p q Ψ r s)) v ∈ P') ∧
        ∃ c : Fin n → ℤ, ∀ i ∈ S, ∀ v ∈ P', casimirOp (columnCurrents f i) v = (c i : K) • v := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨P, le_rfl, h0, hz, fun _ => 0, fun i hi => absurd hi (Finset.notMem_empty _)⟩
    | insert i S hi ih =>
      obtain ⟨P', hle, hne, hst, c, hc⟩ := ih
      have : FiniteDimensional K P' := Submodule.finiteDimensional_of_le hle
      -- a highest weight vector for the column `i`
      obtain ⟨ht, hinj⟩ : ∃ ht : Column I q i → ℤ, Function.Injective ht :=
        ⟨fun r => ((Fintype.equivFin _ r : ℕ) : ℤ),
          Nat.cast_injective.comp (Fin.val_injective.comp (Fintype.equivFin _).injective)⟩
      have hwt' : ⨆ l, wtSpace (columnCurrents f i) l = ⊤ := eq_top_iff.mpr <| hwt.ge.trans <|
        iSup_le fun l => le_iSup_of_le (fun r => l r.1) fun v hv =>
          (mem_wtSpace _).mpr fun r => (mem_rowWeight f).mp hv r.1
      obtain ⟨x, hx, hx0, ⟨l, hl⟩, hhw⟩ := exists_highest (columnCurrents f i) hwt' hne
        (fun a v hv => hst _ _ (a.1.2.trans a.2.2.symm) v hv) ht
      obtain ⟨d, hd⟩ := casimir_int (columnCurrents f i) hinj hl hhw
      rw [← casimirOp_apply] at hd
      -- the eigenspace is stable under the zero modes of all columns
      refine ⟨P' ⊓ LinearMap.ker (casimirOp (columnCurrents f i) - (d : K) • LinearMap.id), inf_le_left.trans hle,
        (Submodule.ne_bot_iff _).mpr ⟨x, ⟨hx, by simp [hd]⟩, hx0⟩, fun r s hrs v hv => ⟨hst r s hrs v hv.1, ?_⟩,
        Function.update c i d, fun j hj v hv => ?_⟩
      · have hv' : casimirOp (columnCurrents f i) v = (d : K) • v := by simpa [sub_eq_zero] using hv.2
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          casimirOp_column_zero f i hrs v, hv', map_smul, sub_self]
      · rcases Finset.mem_insert.mp hj with rfl | hj'
        · rw [Function.update_self]
          simpa [sub_eq_zero] using hv.2
        · rw [Function.update_of_ne (by rintro rfl; exact hi hj')]
          exact hc j hj' v hv.1
  obtain ⟨P', hle, hne, hst, c, hc⟩ := key Finset.univ
  -- a weight vector
  have h3 : ∃ l, P' ⊓ rowWeight f l ≠ ⊥ := by
    by_contra! h
    refine hne (le_bot_iff.mp ((le_iSup_inf_rowWeight f hwt fun r v hv => hst r r rfl v hv).trans ?_))
    exact iSup_le fun l => (h l).le
  obtain ⟨l, hl⟩ := h3
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hl
  choose s hs using exists_int_sideDim (K := K) (p := p) (q := q)
  refine ⟨v, hle hv.1, hv0, ∑ i, c i + ∑ r, s (col q r) * l r, ?_⟩
  rw [columnCasimirOp, LinearMap.add_apply, LinearMap.sum_apply, Finset.sum_congr rfl fun i hi => hc i hi v hv.1,
    ← Finset.sum_smul, diagOp_of_mem_rowWeight f _ hv.2, ← add_smul]
  simp only [hs]
  push_cast
  rfl

/-- **The generalized eigenvalues of the Casimir operator of the column algebra are integers.** Let the vertex
superalgebra be spanned by weight vectors, and let `P` be a finite dimensional subspace that is stable under the zero
modes of the currents of the columns. Then a product of factors `C - c` with integers `c` annihilates `P`. -/
theorem exists_columnCasimirOp_factors (hwt : ⨆ l, rowWeight f l = ⊤) (P : Submodule K W) [FiniteDimensional K P]
    (hP : ∀ r s, col q r = col q s → ∀ v ∈ P, prod (𝕜 := K) 0 (f (neg p q Ψ r s)) v ∈ P) :
    ∃ l : List ℤ, ∀ x ∈ P, (l.map fun c : ℤ => columnCasimirOp q Ψ f - (c : K) • 1).prod x = 0 := by
  -- induction on the dimension
  have key : ∀ d (P : Submodule K W), FiniteDimensional K P → Module.finrank K P ≤ d →
      (∀ r s, col q r = col q s → ∀ v ∈ P, prod (𝕜 := K) 0 (f (neg p q Ψ r s)) v ∈ P) →
      ∃ l : List ℤ, ∀ x ∈ P, (l.map fun c : ℤ => columnCasimirOp q Ψ f - (c : K) • 1).prod x = 0 := by
    intro d
    induction d with
    | zero =>
      intro P _ hd _
      refine ⟨[], fun x hx => ?_⟩
      rw [Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hd), Submodule.mem_bot] at hx
      rw [hx, map_zero]
    | succ d ih =>
      intro P _ hd hP
      by_cases h0 : P = ⊥
      · exact ⟨[], fun x hx => by rw [h0, Submodule.mem_bot] at hx; rw [hx, map_zero]⟩
      obtain ⟨y, hy, hy0, c, hc⟩ := exists_columnCasimirOp_eigen f hwt h0 hP
      set T : Module.End K W := columnCasimirOp q Ψ f - (c : K) • 1 with hT
      -- the image of `P` under `C - c` has a smaller dimension
      have h1 : Module.finrank K (P.map T) ≤ d := by
        have h2 := LinearMap.finrank_range_add_finrank_ker (T.domRestrict P)
        rw [LinearMap.range_domRestrict] at h2
        have h3 : 0 < Module.finrank K (LinearMap.ker (T.domRestrict P)) := by
          refine Submodule.one_le_finrank_iff.mpr ((Submodule.ne_bot_iff _).mpr ⟨⟨y, hy⟩, ?_, fun h => hy0 ?_⟩)
          · rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, hT, LinearMap.sub_apply, hc, LinearMap.smul_apply,
              one_apply_eq_self, sub_self]
          · exact congrArg Subtype.val h
        omega
      obtain ⟨l, hl⟩ := ih (P.map T) inferInstance h1 (by
        rintro r s hrs _ ⟨x, hx, rfl⟩
        refine ⟨prod (𝕜 := K) 0 (f (neg p q Ψ r s)) x, hP r s hrs x hx, ?_⟩
        simp only [hT, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, columnCasimirOp_zero f hrs,
          map_sub, map_smul])
      refine ⟨l ++ [c], fun x hx => ?_⟩
      rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, mul_apply_eq_comp]
      exact hl _ ⟨x, hx, rfl⟩
  exact key _ P inferInstance le_rfl hP

end ColumnCasimir


/-! ### The Sugawara operators of the columns on the cross words -/

section ColumnModes

/-- The hatted currents of degree zero are generators. -/
theorem prod_neg_eq_op {r s : Row n I} (h : deg q (r, s) ≤ 0) (m : ℤ) (v : NegExt q Ψ ρ) :
    prod (𝕜 := K) m (negIncl q Ψ ρ (neg p q Ψ r s)) v =
      Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl ⟨(r, s), h⟩) m v := by
  rw [negIncl_neg q Ψ ρ h, Voa.prod_gen]

/-- The zero mode of a diagonal current depends linearly on the coefficients. -/
theorem diagOp_add_smul (y₁ y₂ : Row n I → K) (a : K) (v : NegExt q Ψ ρ) :
    diagOp (negIncl q Ψ ρ) (fun r => y₁ r + a * y₂ r) v =
      diagOp (negIncl q Ψ ρ) y₁ v + a • diagOp (negIncl q Ψ ρ) y₂ v := by
  simp only [diagOp_apply, add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]

/-- On `crossSpan w` a column's Sugawara operator is `(2Ψ)⁻¹` times its Casimir operator, modulo `indSpan (w - 1)`. -/
theorem sugawara_column_sub_mem (h2 : (2 * Ψ)⁻¹ * (2 * Ψ) = 1) (i : Fin n) {w : ℤ} {y : NegExt q Ψ ρ}
    (hy : y ∈ crossSpan q Ψ ρ w) :
    (columnCurrents (negIncl q Ψ ρ) i).L (Cohomology.GlSuper.glInverse K (columnParity p q i) h2) y -
      (2 * Ψ)⁻¹ • casimirOp (columnCurrents (negIncl q Ψ ρ) i) y ∈ indSpan q Ψ ρ (w - 1) := by
  have hd : ∀ a : Column I q i × Column I q i, deg q (a.1.1, a.2.1) = 0 := fun a => by
    unfold deg; rw [a.1.2, a.2.2]; exact sub_self _
  refine sugawara_sub_casimirOp_mem _ h2 (fun a m u hu => ?_) (fun a m => ?_)
  · rw [columnCurrents_X, prod_neg_eq_op (h := (hd a).le)]
    exact op_mem_indSpan (x := ⟨(a.1.1, a.2.1), (hd a).le⟩) (hd a) m hu
  · rw [columnCurrents_X, prod_neg_eq_op (h := (hd a).le)]
    exact pos_op_mem_indSpan _ (by omega) hy

end ColumnModes

/-! ### Finite dimension -/

omit [Fintype I] [DecidableEq I] in
/-- The letters of a cross word have modes `-w ≤ m < 0`, and the length of the word is at most `w`. -/
theorem modeWeight_bounds : ∀ c : List (Neg I q × ℤ), (∀ y ∈ c, IsCrossLetter q y) →
    (c.length : ℤ) ≤ modeWeight q c ∧ ∀ y ∈ c, -y.2 ≤ modeWeight q c
  | [], _ => by simp [modeWeight]
  | y :: c, hc => by
    obtain ⟨hy, hc'⟩ := List.forall_mem_cons.mp hc
    obtain ⟨h1, h2⟩ := modeWeight_bounds c hc'
    have e : modeWeight q (y :: c) = -y.2 + modeWeight q c := by simp [modeWeight]
    have := hy.2
    refine ⟨by rw [e, List.length_cons]; push_cast; omega, fun y' hy' => ?_⟩
    rcases List.mem_cons.mp hy' with rfl | hy'
    · have := h1; omega
    · have := h2 y' hy'; omega

omit [DecidableEq I] in
/-- The cross words of a given mode weight form a finite set. -/
theorem finite_crossWords (w : ℤ) :
    {c : List (Neg I q × ℤ) | (∀ y ∈ c, IsCrossLetter q y) ∧ modeWeight q c = w}.Finite := by
  let B : Set (Neg I q × ℤ) := {y | -w ≤ y.2 ∧ y.2 < 0}
  have hB : B.Finite := (Set.finite_univ.prod (Set.finite_Ico (-w) 0)).subset fun y hy => ⟨trivial, hy.1, hy.2⟩
  have : Finite B := hB.to_subtype
  refine ((List.finite_length_le B w.toNat).image fun l => l.map Subtype.val).subset ?_
  rintro c ⟨hc, rfl⟩
  obtain ⟨h1, h2⟩ := modeWeight_bounds c hc
  have hmem : ∀ y ∈ c, y ∈ B := fun y hy => ⟨by have := h2 y hy; omega, (hc y hy).2⟩
  refine ⟨c.attach.map fun y => (⟨y.1, hmem y.1 y.2⟩ : B), ?_, ?_⟩
  · simp only [Set.mem_ofPred_eq, List.length_map, List.length_attach]
    omega
  · simp only [List.map_map]
    exact List.attach_map_subtype_val c

omit [Algebra ℚ K] in
/-- **The cross words of a given mode weight span a finite dimensional space**, if the basis of `ρ` is finite. -/
theorem finiteDimensional_crossSpan [Finite J] (w : ℤ) : FiniteDimensional K (crossSpan q Ψ ρ w) := by
  refine FiniteDimensional.span_of_finite K ?_
  refine (((finite_crossWords w).prod (Set.finite_univ (α := J))).image
    fun cj => negWordOp q Ψ ρ cj.1 (letterVec (negRep q Ψ ρ) cj.2)).subset ?_
  rintro _ ⟨c, j, hc, hw, rfl⟩
  exact ⟨(c, j), ⟨⟨hc, hw⟩, trivial⟩, rfl⟩


/-! ### The triangular structure -/

section Triangular

/-- The zero modes of the hatted currents preserve `crossSpan w`. -/
theorem zero_mem_crossSpan (r s : Row n I) {w : ℤ} {v : NegExt q Ψ ρ} (hv : v ∈ crossSpan q Ψ ρ w) :
    prod (𝕜 := K) 0 (negIncl q Ψ ρ (neg p q Ψ r s)) v ∈ crossSpan q Ψ ρ w := by
  by_cases h : deg q (r, s) ≤ 0
  · rw [prod_neg_eq_op h]
    simpa using op_mem_crossSpan (⟨(r, s), h⟩ : Neg I q) le_rfl hv
  · rw [show neg p q Ψ r s = 0 from dite_eq_right h, map_zero, map_zero, LinearMap.zero_apply]
    exact zero_mem _

/-- **The Casimir operator of the column algebra preserves `crossSpan w`.** -/
theorem columnCasimirOp_mem_crossSpan {w : ℤ} {v : NegExt q Ψ ρ} (hv : v ∈ crossSpan q Ψ ρ w) :
    columnCasimirOp q Ψ (negIncl q Ψ ρ) v ∈ crossSpan q Ψ ρ w := by
  rw [columnCasimirOp, LinearMap.add_apply, LinearMap.sum_apply, diagOp_apply]
  refine add_mem (sum_mem fun i _ => ?_) (sum_mem fun r _ => Submodule.smul_mem _ _ (zero_mem_crossSpan r r hv))
  rw [casimirOp_apply]
  exact sum_mem fun a _ => sum_mem fun b _ => Submodule.smul_mem _ _ (by
    simp only [Cohomology.GlSuper.z, columnCurrents_X]
    exact zero_mem_crossSpan _ _ (zero_mem_crossSpan _ _ hv))

omit [Algebra ℚ K] in
/-- Products of scalar multiples of operators. -/
private theorem prod_map_smul_apply {M : Type*} [AddCommGroup M] [Module K M] (a : K) (A : ℤ → Module.End K M) :
    ∀ (l : List ℤ) (v : M), (l.map fun μ => a • A μ).prod v = a ^ l.length • (l.map A).prod v
  | [], v => by simp
  | μ :: l, v => by
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, LinearMap.smul_apply, prod_map_smul_apply a A l v,
      map_smul, smul_smul, List.length_cons, pow_succ]

variable (X : Module.End K (NegExt q Ψ ρ))
  (hX : ∀ x : Neg I q, deg q x.1 = 0 → ∀ (m : ℤ) (v : NegExt q Ψ ρ),
    X (Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl x) m v) =
      Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl x) m (X v))
  (h : ℤ → K)
  (hXw : ∀ (w : ℤ), ∀ y ∈ crossSpan q Ψ ρ w,
    X y - (Ψ⁻¹ • columnCasimirOp q Ψ (negIncl q Ψ ρ) y + h w • y) ∈ indSpan q Ψ ρ (w - 1))
include hX hXw

/-- The operator preserves `indSpan w`. -/
theorem map_mem_indSpan_of_triangular {w : ℤ} {v : NegExt q Ψ ρ} (hv : v ∈ indSpan q Ψ ρ w) :
    X v ∈ indSpan q Ψ ρ w := by
  refine map_mem_indSpan X hX (fun w' hw' y hy => ?_) hv
  have h1 := add_mem (indSpan_mono (by omega : w' - 1 ≤ w) (hXw w' y hy))
    (add_mem (Submodule.smul_mem _ Ψ⁻¹ (indSpan_mono hw' (crossSpan_le_indSpan _ (columnCasimirOp_mem_crossSpan hy))))
      (Submodule.smul_mem _ (h w') (indSpan_mono hw' (crossSpan_le_indSpan _ hy))))
  rwa [sub_add_cancel] at h1

omit [Algebra ℚ K] hXw in
/-- The polynomials in the operator commute with the words in the currents of the columns. -/
theorem prod_negWordOp_comm (cs : List K) {u : List (Neg I q × ℤ)} (hu : ∀ x ∈ u, deg q x.1.1 = 0)
    (v : NegExt q Ψ ρ) : (cs.map fun c => X - c • (1 : Module.End K (NegExt q Ψ ρ))).prod (negWordOp q Ψ ρ u v) =
      negWordOp q Ψ ρ u ((cs.map fun c => X - c • (1 : Module.End K (NegExt q Ψ ρ))).prod v) := by
  induction cs generalizing v with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih, mul_apply_eq_comp]
    clear ih
    induction u with
    | nil => rfl
    | cons x u ih' =>
      obtain ⟨hx, hu'⟩ := List.forall_mem_cons.mp hu
      rw [negWordOp_cons, negWordOp_cons, ← ih' hu', LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, one_apply_eq_self, one_apply_eq_self, hX x.1 hx, map_sub, map_smul]

/-- The polynomials in the operator preserve `indSpan w`. -/
theorem prod_mem_indSpan_of_triangular (cs : List K) {w : ℤ} {v : NegExt q Ψ ρ} (hv : v ∈ indSpan q Ψ ρ w) :
    (cs.map fun c => X - c • (1 : Module.End K (NegExt q Ψ ρ))).prod v ∈ indSpan q Ψ ρ w := by
  induction cs generalizing v with
  | nil => simpa using hv
  | cons c cs ih =>
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self]
    exact sub_mem (map_mem_indSpan_of_triangular X hX h hXw (ih hv)) (Submodule.smul_mem _ _ (ih hv))

/-- **One step of the triangular structure.** If the basis of `ρ` is finite, there are integers `μ` such that the
product of the factors `X - (Ψ⁻¹ μ + h (w + 1))` maps `indSpan (w + 1)` to `indSpan w`. -/
theorem exists_prod_mem_indSpan_pred [Finite J] (w : ℤ) : ∃ l : List ℤ, ∀ v ∈ indSpan q Ψ ρ (w + 1),
    ((l.map fun μ : ℤ => Ψ⁻¹ * μ + h (w + 1)).map fun c => X - c • (1 : Module.End K (NegExt q Ψ ρ))).prod v ∈
      indSpan q Ψ ρ w := by
  have : FiniteDimensional K (crossSpan q Ψ ρ (w + 1)) := finiteDimensional_crossSpan (w + 1)
  obtain ⟨l, hl⟩ := exists_columnCasimirOp_factors (negIncl q Ψ ρ) (iSup_rowWeight_negIncl q Ψ ρ)
    (crossSpan q Ψ ρ (w + 1)) fun r s _ v hv => zero_mem_crossSpan r s hv
  refine ⟨l, fun v hv => ?_⟩
  let P : List ℤ → Module.End K (NegExt q Ψ ρ) := fun l' =>
    ((l'.map fun μ : ℤ => Ψ⁻¹ * μ + h (w + 1)).map fun c => X - c • (1 : Module.End K (NegExt q Ψ ρ))).prod
  let Q : List ℤ → Module.End K (NegExt q Ψ ρ) := fun l' =>
    (l'.map fun μ : ℤ => Ψ⁻¹ • (columnCasimirOp q Ψ (negIncl q Ψ ρ) - (μ : K) • (1 : Module.End K _))).prod
  -- on the cross words of the mode weight `w + 1` the factors are `Ψ⁻¹ (C - μ)` modulo `indSpan w`
  have key : ∀ (l' : List ℤ) (y : NegExt q Ψ ρ), y ∈ crossSpan q Ψ ρ (w + 1) →
      P l' y - Q l' y ∈ indSpan q Ψ ρ w ∧ Q l' y ∈ crossSpan q Ψ ρ (w + 1) := by
    intro l' y hy
    induction l' with
    | nil => simpa [P, Q] using hy
    | cons μ l' ih =>
      obtain ⟨h1, h2⟩ := ih
      have eP : P (μ :: l') y = X (P l' y) - (Ψ⁻¹ * μ + h (w + 1)) • P l' y := by
        simp only [P, List.map_cons, List.prod_cons, mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
          one_apply_eq_self]
      have eQ : Q (μ :: l') y = Ψ⁻¹ • (columnCasimirOp q Ψ (negIncl q Ψ ρ) (Q l' y) - (μ : K) • Q l' y) := by
        simp only [Q, List.map_cons, List.prod_cons, mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
          one_apply_eq_self]
      rw [eP, eQ]
      refine ⟨?_, Submodule.smul_mem _ _ (sub_mem (columnCasimirOp_mem_crossSpan h2) (Submodule.smul_mem _ _ h2))⟩
      have h3 := hXw (w + 1) (Q l' y) h2
      rw [add_sub_cancel_right] at h3
      have h4 := map_mem_indSpan_of_triangular X hX h hXw h1
      have h5 := add_mem (sub_mem h4 (Submodule.smul_mem _ (Ψ⁻¹ * μ + h (w + 1)) h1)) h3
      convert h5 using 1
      simp only [map_sub, smul_sub, smul_smul, add_smul]
      abel
  -- the generators of `indSpan (w + 1)`
  refine (Submodule.span_le (p := (indSpan q Ψ ρ w).comap (P l))).mpr ?_ hv
  rintro _ ⟨u, w', y, hu, hw', hy, rfl⟩
  show P l (negWordOp q Ψ ρ u y) ∈ indSpan q Ψ ρ w
  rw [show P l (negWordOp q Ψ ρ u y) = negWordOp q Ψ ρ u (P l y) from prod_negWordOp_comm X hX _ hu y]
  refine negWordOp_mem_indSpan hu ?_
  rcases eq_or_lt_of_le hw' with rfl | hw'
  · obtain ⟨h1, -⟩ := key l y hy
    have h2 : Q l y = 0 := by
      simp only [Q]
      rw [prod_map_smul_apply, hl y hy, smul_zero]
    rwa [h2, sub_zero] at h1
  · exact prod_mem_indSpan_of_triangular X hX h hXw _ (indSpan_mono (by omega) (crossSpan_le_indSpan _ hy))

/-- **The triangular structure.** Let the basis of `ρ` be finite. For every vector `v` of `indSpan W` there are pairs
`(μ, w)` of integers with `w ≥ 1` such that the product of the factors `X - (Ψ⁻¹ μ + h w)` maps `v` to `indSpan 0`. -/
theorem exists_prod_mem_indSpan_zero [Finite J] :
    ∀ W : ℕ, ∀ v ∈ indSpan q Ψ ρ W, ∃ ds : List (ℤ × ℤ), (∀ d ∈ ds, 1 ≤ d.2) ∧
      (ds.map fun d => X - (Ψ⁻¹ * d.1 + h d.2) • (1 : Module.End K (NegExt q Ψ ρ))).prod v ∈ indSpan q Ψ ρ 0
  | 0, v, hv => ⟨[], by simp, by simpa using hv⟩
  | W + 1, v, hv => by
    obtain ⟨l, hl⟩ := exists_prod_mem_indSpan_pred X hX h hXw W
    obtain ⟨ds, hds, h1⟩ := exists_prod_mem_indSpan_zero W _ (hl v (by exact_mod_cast hv))
    refine ⟨ds ++ l.map fun μ => (μ, (W : ℤ) + 1), fun d hd => ?_, ?_⟩
    · rcases List.mem_append.mp hd with hd | hd
      · exact hds d hd
      · obtain ⟨μ, -, rfl⟩ := List.mem_map.mp hd
        dsimp only
        omega
    · rw [List.map_append, List.prod_append, mul_apply_eq_comp, List.map_map]
      convert h1 using 3
      simp only [List.map_map, Function.comp_def]

end Triangular


/-! ### The spanning -/

section Spanning

omit [Algebra ℚ K] in
/-- The creation letters of the currents of the columns are closed under the brackets. -/
theorem isLetterSubalgebra_columnLetters :
    IsLetterSubalgebra (negOPE p q Ψ) {y : Neg I q × ℤ | y.2 < 0 ∧ deg q y.1.1 = 0} where
  neg x hx := hx.1
  lin x hx y hy c hc := by
    refine ⟨add_neg hx.1 hy.1, ?_⟩
    have hc' : c.1 ∈ (glBracket (R := K) (rowParity (n := n) p) x.1.1 y.1.1).support := by
      have h := Finsupp.mem_support_iff.mp hc
      rw [show (negOPE p q Ψ).lin x.1 y.1 = (glBracket (rowParity (n := n) p) x.1.1 y.1.1).subtypeDomain
        (fun z => deg q z ≤ 0) from rfl, Finsupp.subtypeDomain_apply] at h
      exact Finsupp.mem_support_iff.mpr h
    have := deg_of_mem_support p q hc'
    have := hx.2
    have := hy.2
    dsimp only
    omega

/-- **The Weyl module is contained in the union of the spaces `indSpan W`**: by the theorem of Poincaré–Birkhoff–Witt it
is spanned by the words `u c m_j` with a word `u` in the currents of the columns and a cross word `c`. -/
theorem weyl_le_iSup_indSpan : weyl (negRep q Ψ ρ) ≤ ⨆ W : ℕ, indSpan q Ψ ρ W := by
  obtain ⟨Wd, hW, hb⟩ := free_letters_weyl (ρ := negRep q Ψ ρ) (negOPE_isLie p q Ψ)
    (isLetterSubalgebra_columnLetters (K := K) (p := p) (q := q) (Ψ := Ψ))
  rw [← (hb WellOrderingRel).2, Submodule.span_le]
  rintro _ ⟨⟨⟨b, hb1, -⟩, ⟨⟨s, j⟩, hsj⟩⟩, rfl⟩
  dsimp only
  rw [word_weylList_eq_negWordOp, negWordOp_append]
  have hs : ∀ y ∈ s, IsCrossLetter q y := fun y hy => by
    obtain ⟨h1, h2⟩ := hW _ hsj y hy
    refine ⟨?_, h1⟩
    have := y.1.2
    have : deg q y.1.1 ≠ 0 := fun h => h2 ⟨h1, h⟩
    omega
  have h0 := (modeWeight_bounds s hs).1
  refine Submodule.mem_iSup_of_mem (modeWeight q s).toNat (Submodule.subset_span ⟨b, modeWeight q s,
    negWordOp q Ψ ρ s (letterVec (negRep q Ψ ρ) j), fun x hx => (hb1 x hx).2, by omega,
    Submodule.subset_span ⟨s, j, hs, rfl, rfl⟩, rfl⟩)

omit [Algebra ℚ K] in
/-- There are no cross words of negative mode weight. -/
theorem crossSpan_eq_bot {w : ℤ} (hw : w < 0) : crossSpan q Ψ ρ w = ⊥ := by
  rw [crossSpan, Submodule.span_eq_bot]
  rintro _ ⟨c, j, hc, rfl, rfl⟩
  have := (modeWeight_bounds c hc).1
  omega

omit [Algebra ℚ K] in
/-- `indSpan w = 0` for `w < 0`. -/
theorem indSpan_eq_bot {w : ℤ} (hw : w < 0) : indSpan q Ψ ρ w = ⊥ := by
  rw [indSpan, Submodule.span_eq_bot]
  rintro _ ⟨u, w', y, -, hw', hy, rfl⟩
  rw [crossSpan_eq_bot (by omega), Submodule.mem_bot] at hy
  rw [hy, map_zero]

/-- A vector of a sum of subspaces of eigenspaces for distinct eigenvalues `i` that is an eigenvector for the
eigenvalue `k` belongs to the subspace of `k`. -/
theorem mem_of_mem_iSup_eigenspace {M : Type*} [AddCommGroup M] [Module K M] {T : Module.End K M}
    {S : ℤ → Submodule K M} (hS : ∀ i, S i ≤ Module.End.eigenspace T (i : K)) {v : M} (hv : v ∈ ⨆ i, S i) {k : ℤ}
    (hk : v ∈ Module.End.eigenspace T (k : K)) : v ∈ S k := by
  have : CharZero K := algebraRat.charZero K
  classical
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp S v).mp hv
  have hind := (Module.End.eigenspaces_iSupIndep T).comp (Int.cast_injective (α := K))
  have hsplit : (f.sum fun _ x => x) = (f.erase k).sum (fun _ x => x) + f k := by
    conv_lhs => rw [← Finsupp.erase_add_single k f]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  have h2 : (f.erase k).sum (fun _ x => x) ∈ ⨆ (i : ℤ) (_ : i ≠ k), Module.End.eigenspace T (i : K) := by
    refine Submodule.finsuppSum_mem _ _ _ _ fun i hi => ?_
    have hik : i ≠ k := fun h => hi (by rw [h, Finsupp.erase_same])
    rw [Finsupp.erase_ne hik]
    exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hik (hS i (hf i)))
  have h1 : (f.erase k).sum (fun _ x => x) ∈ Module.End.eigenspace T (k : K) := by
    have := sub_mem hk (hS k (hf k))
    rwa [hsplit, add_sub_cancel_right] at this
  have h3 := (Submodule.disjoint_def.mp (hind k)) _ h1 h2
  rw [hsplit, h3, zero_add]
  exact hf k

end Spanning



end W1Infinity.BRST.Hook
