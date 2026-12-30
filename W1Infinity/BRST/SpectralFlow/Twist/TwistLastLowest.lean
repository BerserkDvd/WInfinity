module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistClosedRange
public import W1Infinity.BRST.SpectralFlow.Twist.TwistLastWords
public import W1Infinity.BRST.SpectralFlow.Twist.TwistLowestComponent

/-!
# The lowest component of a closed vector modulo the letters of the twist, for `n + 1` columns

Let `q = 0`, `g` a flow of `n + 1` columns with `IsFlowShape q g`, `α = g q`, and `ρ` a representation of `𝔤𝔩(M+n+1|L)`
of contravariant type with a letter split `pr : ρ → ρ₁ ⊗ ρ₂` for the last column and the other columns, `pr ≠ 0`. Let
`ρ`, `ρ₁`, `ρ₂` have finite bases. `A = closedFlow` is the space of the closed vectors in the affine algebra `V` of `𝔭`
with the letters of `ρ`; `π = lastBase : A → A₁ ⊗ A'` is the projection of the reductions to the last column and the
other columns, and `splitNeg : V → V₁ ⊗ V₂` the projection on the representatives. `R₊V` (`twistLetterRange`) and `R₊C`
(`twistComplexRange`) are the spans of the images of the letters `e_{u,m}` of the twist in `V` and in the BRST complex,
and `R₊A'` the span of the images of the operators `e_{u,m}` on the reduction of the other columns. The degree of a
letter `m_j` of `ρ` is `letterCol q ρ j`; `columnSpan k` is the Weyl module of the column algebra induced from the
letters of the degree `k`; `Q₀ = plainQ` is the BRST operator without the character.

* `exists_columnSpan_of_lastBase`: **the lowest component of a closed vector outside `R₊V`, for `n + 1` columns.** For
  irrational `Ψ` and a closed vector `x ∉ R₊V` whose projection `π(x)` lies in `A₁ ⊗ R₊A'`, there are a degree `k` above
  the lowest degree `k₀` of the letters and a vector `y ∈ columnSpan k` with `y ∉ R₊V` and `Q₀ y ∈ R₊C`.
* `splitNeg_functional_eq_zero_of_mem`: the projection maps `R₊V` into `V₁ ⊗ R₊V₂`.
* `eq_zero_of_pr_eq_zero_lowest`: **the projection `pr` of the letter split is injective on the letters of the lowest
  degree.**
* `mem_twistLetterRange_of_splitNeg_lowest`: **the case `k = k₀`**: if `splitNeg x ∈ V₁ ⊗ R₊V₂`, then the component of
  `x` of the lowest degree `k₀` lies in `R₊V`.

With `closedFlowClass_mem_iSup_towerE` (`TwistClosedRange`) and `mem_twistLetterRange_of_plainQ`
(`TwistPlainInjective`) the first statement gives `mem_iSup_towerE_of_lastBase`.

*Proof of `exists_columnSpan_of_lastBase`.* By `exists_lowest_twistComponent` (`TwistLowestComponent`), `k ≥ k₀`. If
`k = k₀`, then `x_k ∈ R₊V` by `mem_twistLetterRange_of_splitNeg_lowest` and `splitNeg_functional_eq_zero`
(`TwistLastWords`), which is excluded. So `k > k₀`, and the part `y` of `x_k` in `columnSpan k` has the properties,
since `x_k - y ∈ R₊V` and `Q₀` maps `R₊V` into `R₊C`.

*Proof of `eq_zero_of_pr_eq_zero_lowest`.* A combination `t ≠ 0` of the letters of the lowest degree is annihilated by
the matrix units of positive degree. The vectors `v` with `pr (E_{x₁} ⋯ E_{x_k} v) = 0` for all words in the matrix
units of degree `≤ 0` form a subspace that is stable under `𝔭`; it contains `t` if `pr t = 0`, since `pr` commutes with
the matrix units of the two groups and annihilates the others of degree `≤ 0` (`pr_op_eq_zero`). By the irreducibility
of `ρ` this subspace is `ρ` (`SatisfiesRelations.eq_top`), so `pr = 0`.

*Proof of `mem_twistLetterRange_of_splitNeg_lowest`.* Take an order `lt` of the creation letters of all columns in which
the letters of the twist come first (`exists_strictTotalOrder_first`), its restrictions `lt₁`, `lt₂` to the letters of
the two groups (inverse images), and the orders `pbwOrder` for the creation letters with them. The letters of
the twist of the other columns are those of all columns (`twistLetter_castSucc`), so in both orders a creation letter
before a letter of the twist is a letter of the twist. Expand `x_{k₀}` in the basis of the normal words. The words with
a letter of the twist lie in `R₊V` (`basis_mem_twistLetterRange_of_mem`). Every other word `u` with a nonzero
coordinate is a word `b m_j` with `b` in PBW order for `lt` (`exists_weylLetters_of_coord_ne_zero`), and since
`D x_{k₀} = k₀ x_{k₀}`, its degree is `k₀`: all letters of `b` have the degree zero and `letterCol j = k₀`
(`deg_eq_zero_of_eigen_eq`). Suppose such a coordinate is not zero, and let `t = ∑_{j'} c_{b m_{j'}} m_{j'}` be the
combination of the letters of the degree `k₀` with the coefficients of the words `b m_{j'}`. For a pair `(i₁, i₂)` let
`ψ` be the product of the coordinates at the normal words `b₁ m_{i₁}` of the last column and `b₂ m_{i₂}` of the other
columns, where `b₁`, `b₂` are the letters of `b` of the two groups; `b₂` has no letter of the twist, so `ψ` vanishes on
`V₁ ⊗ R₊V₂`. It is an eigenfunctional of the image of `D` under the projection (`splitNeg_diagOp`, `mul'_map_eigen`);
if its eigenvalue is `k₀`, then `ψ(splitNeg x_{k₀}) = ψ(splitNeg x) = 0`, and otherwise `ψ(splitNeg x_{k₀}) = 0` by the
degree. On the other hand, by the formula for the projection of the words (`exists_splitWordOp_letterVec`) and since
`b` is determined by `b₁` and `b₂` (`eq_of_filterMap_lastProj`), `ψ(splitNeg x_{k₀}) = ε · pr(t)_{(i₁, i₂)}` with a
number `ε ≠ 0`. So `pr(t) = 0`, hence `t = 0` (`eq_zero_of_pr_eq_zero_lowest`), and the coordinate vanishes after all.
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools VertexSuperAlgebra LinearOPE
open Module.End (eigenspace mem_eigenspace_iff)
open scoped TensorProduct

variable {K : Type u} [Field K] [Algebra ℚ K] {I I₀ J J₁ J₂ : Type} [Fintype I] [DecidableEq I] [Fintype I₀]
  [DecidableEq I₀] [IsEmpty I₀] {p : I → Parity} {p₀ : I₀ → Parity}

/-! ### The lowest component -/

section Lowest

variable {n : ℕ} {q : Fin n} (hq : (q : ℕ) = 0) {Ψ : K} {g : Fin (n + 1) → ℕ}
  {ρ : GlRep K (rowParity (n := n + 1) p) J} {ρ₁ : GlRep K (rowParity (n := 1) p₀) J₁}
  {ρ₂ : GlRep K (rowParity (n := n) p) J₂} {pr : (J →₀ K) →ₗ[K] (J₁ × J₂ →₀ K)}
  (h : (ColumnSplit.last p p₀ q).IsLetterSplit ρ ρ₁ ρ₂ pr) [Finite J] [Finite J₁] [Finite J₂]

omit [Fintype I₀] [Finite J] [Finite J₁] [Finite J₂] in
include h in
/-- **The projection of the letter split is injective on the letters of the lowest degree**, for `ρ` irreducible
and `pr ≠ 0`. A combination `t` of the letters of the lowest degree is annihilated by the matrix units of positive
degree, which lower the degree. If `t ≠ 0` and `pr t = 0`, the vectors that `pr` annihilates together with all their
images under the matrix units of `𝔭` form a subspace that is stable under `𝔭` and contains `t`; by the irreducibility
it is `ρ`, so `pr = 0`. -/
theorem eq_zero_of_pr_eq_zero_lowest {l : YoungDiagram} (hρ : ρ.IsContravariant l) (hpr : pr ≠ 0) {k₀ : ℤ}
    (hmin : ∀ j, k₀ ≤ letterCol q.castSucc ρ j) {t : J →₀ K} (ht : ∀ j ∈ t.support, letterCol q.castSucc ρ j = k₀)
    (h0 : pr t = 0) : t = 0 := by
  classical
  by_contra ht0
  -- the vectors whose images under all words in the matrix units of `𝔭` are annihilated by `pr`
  let T : Submodule K (J →₀ K) := ⨅ (l : List (Row (n + 1) I × Row (n + 1) I)) (_ : ∀ x ∈ l, deg q.castSucc x ≤ 0),
    LinearMap.ker (pr ∘ₗ (l.map ρ.op).prod)
  have hmemT : ∀ v, v ∈ T ↔ ∀ l : List (Row (n + 1) I × Row (n + 1) I), (∀ x ∈ l, deg q.castSucc x ≤ 0) →
      pr ((l.map ρ.op).prod v) = 0 := fun v => by
    simp only [T, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply]
  -- `t` is annihilated by the matrix units of positive degree
  have hpos : ∀ x : Row (n + 1) I × Row (n + 1) I, ¬ deg q.castSucc x ≤ 0 → ρ.op x t = 0 := fun x hx => by
    rw [← t.sum_single, map_finsuppSum]
    refine Finset.sum_eq_zero fun j hj => ?_
    change ρ.op x (Finsupp.single j (t j)) = 0
    rw [show Finsupp.single j (t j) = t j • Finsupp.single j (1 : K) by rw [Finsupp.smul_single, smul_eq_mul, mul_one],
      map_smul, op_pos_single_eq_zero hmin (ht j hj) ⟨x, not_le.mp hx⟩, smul_zero]
  have hT : T = ⊤ := by
    refine ρ.satisfies_op.eq_top hρ.1.family (fun x => deg q.castSucc x ≤ 0) (W := Submodule.span K {t})
      (fun x hx v hv => ?_) (fun x hx v hv => ?_) (fun v hv => ?_) ?_
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
      rw [map_smul, hpos x hx, smul_zero]
      exact zero_mem _
    · refine (hmemT _).mpr fun l hl => ?_
      have h1 := (hmemT v).mp hv (l ++ [x]) fun y hy => by
        rcases List.mem_append.mp hy with hy | hy
        · exact hl y hy
        · rw [List.mem_singleton.mp hy]; exact hx
      rwa [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, mul_apply_eq_comp] at h1
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
      refine (hmemT _).mpr fun l hl => ?_
      rw [map_smul, map_smul]
      refine smul_eq_zero_of_right _ ?_
      induction l with
      | nil => simpa using h0
      | cons x l ih =>
        rw [List.map_cons, List.prod_cons, mul_apply_eq_comp]
        exact pr_op_eq_zero h (hl x List.mem_cons_self) (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))
    · exact (Submodule.ne_bot_iff _).mpr ⟨t, Submodule.mem_span_singleton_self t, ht0⟩
  refine hpr (LinearMap.ext fun v => ?_)
  have h1 := (hmemT v).mp (hT ▸ Submodule.mem_top) [] (by simp)
  simpa using h1



omit [Finite J] [Finite J₁] [Finite J₂] in
/-- **The projection maps `R₊V` into `V₁ ⊗ R₊V₂`**: a functional on `V₁ ⊗ V₂` that vanishes on the vectors `a ⊗ e_j b`
vanishes on the projections of the vectors of `R₊V`. -/
theorem splitNeg_functional_eq_zero_of_mem (ψ : (NegExt (0 : Fin 1) Ψ ρ₁ ⊗[K] NegExt q Ψ ρ₂) →ₗ[K] K)
    (hψ : ∀ (j : Fin (twistData p q Ψ hq (g ∘ Fin.castSucc)).length) (a : NegExt (0 : Fin 1) Ψ ρ₁)
      (b : NegExt q Ψ ρ₂), ψ (a ⊗ₜ Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ₂)) (.inl (twistLetter hq Ψ j).1)
        (twistLetter hq Ψ j).2 b) = 0)
    {v : NegExt q.castSucc Ψ ρ} (hv : v ∈ twistLetterRange (castSucc_eq_zero hq) Ψ (g := g) ρ) :
    ψ (ColumnSplit.splitNeg Ψ h v) = 0 := by
  refine Submodule.iSup_induction _ (motive := fun v => ψ (ColumnSplit.splitNeg Ψ h v) = 0) hv ?_
    (by rw [map_zero, map_zero]) fun a b ha hb => by rw [map_add, map_add, ha, hb, add_zero]
  rintro j _ ⟨w, rfl⟩
  rw [← Voa.prod_gen, VertexAlgHom.map_prod, twistLetter_castSucc (p₀ := p₀) hq Ψ g j,
    splitNeg_gen_lastLetterInr h]
  set j' := j.cast (length_twistData_castSucc hq Ψ g)
  have heven : proj (𝕜 := K) Parity.even (Voa.gen ((negOPE p q Ψ).extend (negRep q Ψ ρ₂))
      (.inl (twistLetter hq Ψ j').1)) = Voa.gen ((negOPE p q Ψ).extend (negRep q Ψ ρ₂))
        (.inl (twistLetter hq Ψ j').1) := by
    have := Voa.gen_homog ((negOPE p q Ψ).extend (negRep q Ψ ρ₂)) (.inl (twistLetter hq Ψ j').1)
    rwa [show ((negOPE p q Ψ).extend (negRep q Ψ ρ₂)).par (.inl (twistLetter hq Ψ j').1) = Parity.even from
      par_twistLetter hq Ψ j'] at this
  have e : ψ ∘ₗ prod (𝕜 := K) (twistLetter hq Ψ j').2 ((vac (𝕜 := K) : NegExt (0 : Fin 1) Ψ ρ₁) ⊗ₜ
      Voa.gen ((negOPE p q Ψ).extend (negRep q Ψ ρ₂)) (.inl (twistLetter hq Ψ j').1)) = 0 :=
    TensorProduct.ext' fun a c => by
      rw [LinearMap.comp_apply, VertexAlgebraTools.tensor_prod_vac_left_even_tmul _ heven, Voa.prod_gen,
        LinearMap.zero_apply]
      exact hψ j' a c
  exact LinearMap.congr_fun e _

omit [Finite J₁] [Finite J₂] in
/-- **The case `k = k₀`: the projection to the last column is injective modulo `R₊` on the lowest degree.** Let `ρ` be
of contravariant type, `pr ≠ 0` the projection of the letter split, and `k₀` the lowest degree of the letters of `ρ`.
Let `x = ∑_i x_i` be a vector of the Weyl module of `𝔭` for `n + 1` columns, written as the sum of its components
`x_i` of the degree `i`, such that every linear functional on `V₁ ⊗ V₂` that vanishes on the vectors `a ⊗ e_j b`
vanishes on the projection `splitNeg x`, that is `splitNeg x ∈ V₁ ⊗ R₊V₂`. Then the component `x_{k₀}` lies in the
span `R₊V` of the images of the letters of the twist.

In the basis of the normal words for an order with the letters of the twist first, the normal words that contain a
letter of the twist lie in `R₊V`, and the others in the expansion of `x_{k₀}` are words `b m_j` in the currents of the
columns with `letterCol j = k₀`. The coordinates of `splitNeg` at the pairs of normal words of the two groups detect
their coefficients, up to nonzero factors, through `pr`, which is injective on the letters of the degree `k₀`. -/
theorem mem_twistLetterRange_of_splitNeg_lowest {l : YoungDiagram} (hρ : ρ.IsContravariant l) (hpr : pr ≠ 0)
    {k₀ : ℤ} (hmin : ∀ j, k₀ ≤ letterCol q.castSucc ρ j) {x : NegExt q.castSucc Ψ ρ}
    (hψ : ∀ ψ : (NegExt (0 : Fin 1) Ψ ρ₁ ⊗[K] NegExt q Ψ ρ₂) →ₗ[K] K,
      (∀ (j : Fin (twistData p q Ψ hq (g ∘ Fin.castSucc)).length) (a : NegExt (0 : Fin 1) Ψ ρ₁)
        (b : NegExt q Ψ ρ₂), ψ (a ⊗ₜ Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ₂)) (.inl (twistLetter hq Ψ j).1)
          (twistLetter hq Ψ j).2 b) = 0) → ψ (ColumnSplit.splitNeg Ψ h x) = 0)
    {f : ℤ →₀ NegExt q.castSucc Ψ ρ} (hf : ∀ i : ℤ, f i ∈ weyl (negRep q.castSucc Ψ ρ) ⊓
      eigenspace (diagOp (negIncl q.castSucc Ψ ρ) fun r => ((col q.castSucc r : ℕ) : K)) (i : K))
    (hfx : (f.sum fun _ y => y) = x) :
    f k₀ ∈ twistLetterRange (castSucc_eq_zero hq) Ψ (g := g) ρ := by
  classical
  have : CharZero K := algebraRat.charZero K
  have : Fintype J := Fintype.ofFinite J
  -- the order of the letters of all columns: the creation letters, among them the letters of the twist first
  obtain ⟨lt, hlt, hfirst⟩ :=
    exists_strictTotalOrder_first (Set.range (twistLetter (p := p) (castSucc_eq_zero hq) Ψ (g := g)))
  obtain ⟨γ, _, g₀, hg₀⟩ : ∃ (γ : Type) (_ : LinearOrder γ)
      (g₀ : LinearOPE.Letter (Neg I q.castSucc ⊕ J) → γ), Function.Injective g₀ :=
    ⟨_, WellOrderingRel.isWellOrder.linearOrder, id, Function.injective_id⟩
  let : LinearOrder (LinearOPE.Letter (Neg I q.castSucc ⊕ J)) := pbwOrder g₀ hg₀ {y | y.2 < 0} lt
  have : CreationFirst (Neg I q.castSucc ⊕ J) := creationFirst_pbwOrder g₀ hg₀ _ lt
  have hS : IsSplitOrder {y : Neg I q.castSucc × ℤ | y.2 < 0} lt g₀ :=
    isSplitOrder_pbwOrder g₀ hg₀ _ lt fun y hy => hy
  have h1 := eq_twistLetter_of_lt_pbwOrder_of_mem (castSucc_eq_zero hq) (J := J) hg₀ (B := {y | y.2 < 0})
    (fun j => twistLetter_neg (castSucc_eq_zero hq) Ψ j) (lt := lt) fun y _ j hy => hfirst y _ hy ⟨j, rfl⟩
  have hD : IsLie ((negOPE p q.castSucc Ψ).extend (negRep q.castSucc Ψ ρ)) :=
    (negOPE_isLie p q.castSucc Ψ).extend _
  -- the order of the letters of the other columns
  let lt₂ : Neg I q × ℤ → Neg I q × ℤ → Prop := fun y y' => lt (lastLetterInr p p₀ q y) (lastLetterInr p p₀ q y')
  have : IsStrictTotalOrder (Neg I q × ℤ) lt₂ := (lastLetterInr_injective q).isStrictTotalOrder_onFun lt
  obtain ⟨γ₂, _, g₂, hg₂⟩ : ∃ (γ : Type) (_ : LinearOrder γ)
      (g₂ : LinearOPE.Letter (Neg I q ⊕ J₂) → γ), Function.Injective g₂ :=
    ⟨_, WellOrderingRel.isWellOrder.linearOrder, id, Function.injective_id⟩
  let : LinearOrder (LinearOPE.Letter (Neg I q ⊕ J₂)) := pbwOrder g₂ hg₂ {y | y.2 < 0} lt₂
  have : CreationFirst (Neg I q ⊕ J₂) := creationFirst_pbwOrder g₂ hg₂ _ lt₂
  have hS₂ : IsSplitOrder {y : Neg I q × ℤ | y.2 < 0} lt₂ g₂ := isSplitOrder_pbwOrder g₂ hg₂ _ lt₂ fun y hy => hy
  have htw₂ : ∀ j₂ : Fin (twistData p q Ψ hq (g ∘ Fin.castSucc)).length, lastLetterInr p p₀ q
      (twistLetter hq Ψ j₂) = twistLetter (castSucc_eq_zero hq) Ψ (j₂.cast (length_twistData_castSucc hq Ψ g).symm) :=
    fun j₂ => by rw [twistLetter_castSucc (p₀ := p₀) hq Ψ g]; rfl
  have h1₂ := eq_twistLetter_of_lt_pbwOrder_of_mem hq (J := J₂) (g := g ∘ Fin.castSucc) hg₂ (B := {y | y.2 < 0})
    (fun j => twistLetter_neg hq Ψ j) (lt := lt₂) fun y _ j hy => by
      change lt _ _ at hy
      rw [htw₂] at hy
      obtain ⟨j', hj'⟩ := hfirst _ _ hy ⟨_, rfl⟩
      rw [twistLetter_castSucc (p₀ := p₀) hq Ψ g j'] at hj'
      exact ⟨_, lastLetterInr_injective q hj'⟩
  have hD₂ : IsLie ((negOPE p q Ψ).extend (negRep q Ψ ρ₂)) := (negOPE_isLie p q Ψ).extend _
  -- the order of the letters of the last column
  let lt₁ : Neg I₀ (0 : Fin 1) × ℤ → Neg I₀ (0 : Fin 1) × ℤ → Prop :=
    fun y y' => lt (lastLetterInl p p₀ q y) (lastLetterInl p p₀ q y')
  have : IsStrictTotalOrder (Neg I₀ (0 : Fin 1) × ℤ) lt₁ := (lastLetterInl_injective q).isStrictTotalOrder_onFun lt
  obtain ⟨γ₁, _, g₁, hg₁⟩ : ∃ (γ : Type) (_ : LinearOrder γ)
      (g₁ : LinearOPE.Letter (Neg I₀ (0 : Fin 1) ⊕ J₁) → γ), Function.Injective g₁ :=
    ⟨_, WellOrderingRel.isWellOrder.linearOrder, id, Function.injective_id⟩
  let : LinearOrder (LinearOPE.Letter (Neg I₀ (0 : Fin 1) ⊕ J₁)) := pbwOrder g₁ hg₁ {y | y.2 < 0} lt₁
  have : CreationFirst (Neg I₀ (0 : Fin 1) ⊕ J₁) := creationFirst_pbwOrder g₁ hg₁ _ lt₁
  have hS₁ : IsSplitOrder {y : Neg I₀ (0 : Fin 1) × ℤ | y.2 < 0} lt₁ g₁ :=
    isSplitOrder_pbwOrder g₁ hg₁ _ lt₁ fun y hy => hy
  have hD₁ : IsLie ((negOPE p₀ (0 : Fin 1) Ψ).extend (negRep (0 : Fin 1) Ψ ρ₁)) :=
    (negOPE_isLie p₀ (0 : Fin 1) Ψ).extend _
  -- the factors `ε ≠ 0` of the projections of the words of the degree zero
  have hεex : ∀ (b' : List (Neg I q.castSucc × ℤ)) (j₁ : J₁) (j₂ : J₂), ∃ ε : K,
      (∀ y ∈ b', deg q.castSucc y.1.1 = 0) → ε ≠ 0 ∧
        splitWordOp (Ψ := Ψ) h b' (letterVec (negRep (0 : Fin 1) Ψ ρ₁) j₁ ⊗ₜ letterVec (negRep q Ψ ρ₂) j₂) =
          ε • (negWordOp (0 : Fin 1) Ψ ρ₁ (b'.filterMap (lastProjInl p p₀ q)) (letterVec (negRep (0 : Fin 1) Ψ ρ₁) j₁)
            ⊗ₜ negWordOp q Ψ ρ₂ (b'.filterMap (lastProjInr p p₀ q)) (letterVec (negRep q Ψ ρ₂) j₂)) :=
    fun b' j₁ j₂ => by
      by_cases hb' : ∀ y ∈ b', deg q.castSucc y.1.1 = 0
      · obtain ⟨ε, hε, e⟩ := exists_splitWordOp_letterVec (Ψ := Ψ) h j₁ j₂ b' hb'
        exact ⟨ε, fun _ => ⟨hε, e⟩⟩
      · exact ⟨0, fun h' => absurd h' hb'⟩
  choose ε hε using hεex
  -- the component of the lowest degree
  set D := diagOp (negIncl q.castSucc Ψ ρ) fun r => ((col q.castSucc r : ℕ) : K) with hDdef
  set v := f k₀ with hvdef
  have hvW : v ∈ weyl (negRep q.castSucc Ψ ρ) := (hf k₀).1
  have hvE : D v = (k₀ : K) • v := mem_eigenspace_iff.mp (hf k₀).2
  -- (1) the normal words with a nonzero coordinate are words `b' m_j'` of the lowest degree
  have heig : ∀ u' : NormalWord hD, (basis hD).coord u' v ≠ 0 → ∃ (b' : List (Neg I q.castSucc × ℤ)) (j' : J)
      (hb' : ∀ y ∈ b', y.2 < 0) (hp' : IsPBWWord (negOPE p q.castSucc Ψ) lt b'), u' = weylWord hD hS hb' hp' j' ∧
        (∀ y ∈ b', deg q.castSucc y.1.1 = 0) ∧ letterCol q.castSucc ρ j' = k₀ := by
    intro u' hu'
    obtain ⟨b', j', e, hp'⟩ := exists_weylLetters_of_coord_ne_zero hD hS hvW hu'
    have hb' : ∀ y ∈ b', y.2 < 0 := fun y hy => by
      have hmem : LinearOPE.letter (.inl y.1) y.2 ∈ u'.1 := by
        rw [e]
        exact List.mem_append_left _ (List.mem_map_of_mem (f := fun y : Neg I q.castSucc × ℤ =>
          (LinearOPE.letter (.inl y.1) y.2 : LinearOPE.Letter (Neg I q.castSucc ⊕ J))) hy)
      exact u'.2.1 _ hmem
    have hu'w : u' = weylWord hD hS hb' hp' j' := Subtype.ext e
    refine ⟨b', j', hb', hp', hu'w, ?_⟩
    have hμ := diagOp_negWordOp_letterVec (q := q.castSucc) (Ψ := Ψ) (ρ := ρ)
      (fun r => ((col q.castSucc r : ℕ) : K)) b' j'
    rw [← basis_weylWord hD hS hb' hp' j', ← hu'w] at hμ
    have hc := coord_diagOp hD _ u' hμ v
    rw [← hDdef, hvE, map_smul, smul_eq_mul] at hc
    exact deg_eq_zero_of_eigen_eq hmin (mul_right_cancel₀ hu' hc).symm
  -- (2) every coordinate of `v` at a normal word without a letter of the twist vanishes
  have hcoord : ∀ u : NormalWord hD, (∀ j, LinearOPE.letter
      (.inl (twistLetter (p := p) (castSucc_eq_zero hq) Ψ (g := g) j).1)
      (twistLetter (p := p) (castSucc_eq_zero hq) Ψ (g := g) j).2 ∉ u.1) → (basis hD).coord u v = 0 := by
    intro u hu
    by_contra hne
    obtain ⟨b, j, hbneg, hp, rfl, hb0, hjk⟩ := heig u hne
    have hbtw : ∀ j', twistLetter (p := p) (castSucc_eq_zero hq) Ψ (g := g) j' ∉ b := fun j' hj' =>
      hu j' (List.mem_append_left _ (List.mem_map_of_mem (f := fun y : Neg I q.castSucc × ℤ =>
        (LinearOPE.letter (.inl y.1) y.2 : LinearOPE.Letter (Neg I q.castSucc ⊕ J))) hj'))
    set b₁ := b.filterMap (lastProjInl p p₀ q) with hb₁
    set b₂ := b.filterMap (lastProjInr p p₀ q) with hb₂
    have hb₁neg : ∀ y ∈ b₁, y.2 < 0 := fun y hy => by
      obtain ⟨y', hy', e⟩ := List.mem_filterMap.mp hy
      obtain rfl := eq_lastLetterInl_of_lastProjInl q e
      exact hbneg _ hy'
    have hb₂neg : ∀ y ∈ b₂, y.2 < 0 := fun y hy => by
      obtain ⟨y', hy', e⟩ := List.mem_filterMap.mp hy
      obtain rfl := eq_lastLetterInr_of_lastProjInr q e
      exact hbneg _ hy'
    have hp₁ := isPBWWord_filterMap_lastProjInl (p := p) (p₀ := p₀) q hp
    have hp₂ := isPBWWord_filterMap_lastProjInr (p := p) (p₀ := p₀) q hp
    have hb₂tw : ∀ (i₂ : J₂) (j₂ : Fin (twistData p q Ψ hq (g ∘ Fin.castSucc)).length),
        LinearOPE.letter (.inl (twistLetter hq Ψ j₂).1) (twistLetter hq Ψ j₂).2 ∉
          (weylWord hD₂ hS₂ hb₂neg hp₂ i₂).1 := by
      intro i₂ j₂ hmem
      rcases List.mem_append.mp hmem with hmem | hmem
      · obtain ⟨y, hy, e⟩ := List.mem_map.mp hmem
        have e' : y = twistLetter hq Ψ j₂ := letter_inl_injective (G := Neg I q) (J := J₂) e
        rw [e'] at hy
        obtain ⟨y', hy', e''⟩ := List.mem_filterMap.mp hy
        obtain rfl := eq_lastLetterInr_of_lastProjInr q e''
        exact hbtw _ (htw₂ j₂ ▸ hy')
      · have e1 := congrArg (fun z : LinearOPE.Letter (Neg I q ⊕ J₂) => (ofLex z).2) (List.mem_singleton.mp hmem)
        simp at e1
    -- the vector of the coordinates at the words `b m_j''`
    let t : J →₀ K := ∑ j'' : J, (basis hD).coord (weylWord hD hS hbneg hp j'') v • Finsupp.single j'' 1
    have ht : ∀ j'', t j'' = (basis hD).coord (weylWord hD hS hbneg hp j'') v := fun j'' => by
      simp only [t, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j'' (fun j _ hj => by rw [Finsupp.single_eq_of_ne (Ne.symm hj), mul_zero])
        (fun h => absurd (Finset.mem_univ j'') h), Finsupp.single_eq_same, mul_one]
    -- its image under `pr` vanishes
    have hpr0 : pr t = 0 := by
      ext ⟨i₁, i₂⟩
      rw [Finsupp.coe_zero, Pi.zero_apply]
      set u₁ := weylWord hD₁ hS₁ hb₁neg hp₁ i₁ with hu₁def
      set u₂ := weylWord hD₂ hS₂ hb₂neg hp₂ i₂ with hu₂def
      set ψ : (NegExt (0 : Fin 1) Ψ ρ₁ ⊗[K] NegExt q Ψ ρ₂) →ₗ[K] K :=
        LinearMap.mul' K K ∘ₗ TensorProduct.map ((basis hD₁).coord u₁) ((basis hD₂).coord u₂) with hψdef
      have hψtw : ∀ (j₂ : Fin (twistData p q Ψ hq (g ∘ Fin.castSucc)).length) (a : NegExt (0 : Fin 1) Ψ ρ₁)
          (c : NegExt q Ψ ρ₂), ψ (a ⊗ₜ Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ₂))
            (.inl (twistLetter hq Ψ j₂).1) (twistLetter hq Ψ j₂).2 c) = 0 := fun j₂ a c => by
        simp only [ψ, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply]
        rw [coord_eq_zero_of_mem_twistLetterRange hq Ψ ρ₂ hD₂ h1₂ u₂ (hb₂tw i₂)
          (Submodule.mem_iSup_of_mem j₂ ⟨c, rfl⟩), mul_zero]
      -- (a) the degree: `ψ (π v) = 0`
      have hΘv : ψ (ColumnSplit.splitNeg Ψ h v) = 0 := by
        obtain ⟨μ₁, hμ₁⟩ := exists_diagOp_basis hD₁
          (fun a => ((col q.castSucc ((ColumnSplit.last p p₀ q).rows (.inl a)) : ℕ) : K)) u₁
        obtain ⟨μ₂, hμ₂⟩ := exists_diagOp_basis hD₂
          (fun b => ((col q.castSucc ((ColumnSplit.last p p₀ q).rows (.inr b)) : ℕ) : K)) u₂
        have hΘD : ∀ w, ψ (ColumnSplit.splitNeg Ψ h (D w)) = (μ₁ + μ₂) * ψ (ColumnSplit.splitNeg Ψ h w) :=
          fun w => by
            rw [hDdef, splitNeg_diagOp h]
            exact mul'_map_eigen (coord_diagOp hD₁ _ u₁ hμ₁) (coord_diagOp hD₂ _ u₂ hμ₂) _
        have hcomp : ∀ i : ℤ, ((i : K) - (μ₁ + μ₂)) * ψ (ColumnSplit.splitNeg Ψ h (f i)) = 0 := fun i => by
          have e := hΘD (f i)
          rw [mem_eigenspace_iff.mp (hf i).2, map_smul, map_smul, smul_eq_mul] at e
          rw [sub_mul, e, sub_self]
        by_cases hμ : μ₁ + μ₂ = (k₀ : K)
        · have hx := hψ ψ hψtw
          rw [← hfx, map_finsuppSum, map_finsuppSum, Finsupp.sum, Finset.sum_eq_single k₀] at hx
          · exact hx
          · intro i _ hi
            have e := hcomp i
            rw [hμ] at e
            exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr (Int.cast_injective.ne hi))
          · intro hk
            rw [Finsupp.notMem_support_iff.mp hk, map_zero, map_zero]
        · exact (mul_eq_zero.mp (hcomp k₀)).resolve_left (sub_ne_zero.mpr (Ne.symm hμ))
      -- (b) the expansion in the basis: `ψ (π v) = ε (b, i₁, i₂) · pr(t)(i₁, i₂)`
      have hΘexp : ψ (ColumnSplit.splitNeg Ψ h v) = ε b i₁ i₂ * (pr t) (i₁, i₂) := by
        -- the functional `Θ' = ψ ∘ π - ε ∑_j'' pr(m_j'')(i₁, i₂) coord_{b m_j''}` vanishes on the support of `v`
        set Θ' : NegExt q.castSucc Ψ ρ →ₗ[K] K := ψ ∘ₗ (ColumnSplit.splitNeg Ψ h).toLinearMap -
          ε b i₁ i₂ • ∑ j'' : J, (pr (Finsupp.single j'' 1)) (i₁, i₂) •
            (basis hD).coord (weylWord hD hS hbneg hp j'') with hΘ'def
        have hΘ'e : ∀ w, Θ' w = ψ (ColumnSplit.splitNeg Ψ h w) - ε b i₁ i₂ * ∑ j'' : J,
            (pr (Finsupp.single j'' 1)) (i₁, i₂) * (basis hD).coord (weylWord hD hS hbneg hp j'') w := fun w => by
          simp only [hΘ'def, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
          rfl
        have hfree : ∀ (j'' : J) (j₀ : Fin (twistData p q.castSucc Ψ (castSucc_eq_zero hq) g).length),
            LinearOPE.letter (.inl (twistLetter (p := p) (castSucc_eq_zero hq) Ψ (g := g) j₀).1)
              (twistLetter (p := p) (castSucc_eq_zero hq) Ψ (g := g) j₀).2 ∉ (weylWord hD hS hbneg hp j'').1 := by
          intro j'' j₀ hmem
          rcases List.mem_append.mp hmem with hmem | hmem
          · obtain ⟨y, hy, e⟩ := List.mem_map.mp hmem
            exact hbtw j₀ (letter_inl_injective (G := Neg I q.castSucc) (J := J) e ▸ hy)
          · have e1 := congrArg (fun z : LinearOPE.Letter (Neg I q.castSucc ⊕ J) => (ofLex z).2)
              (List.mem_singleton.mp hmem)
            simp at e1
        have hΘ' : ∀ u' ∈ ((basis hD).repr v).support, Θ' (basis hD u') = 0 := by
          intro u' hu'
          have hu'0 : (basis hD).coord u' v ≠ 0 := Finsupp.mem_support_iff.mp hu'
          by_cases htw : ∃ j₀, LinearOPE.letter
              (.inl (twistLetter (p := p) (castSucc_eq_zero hq) Ψ (g := g) j₀).1)
              (twistLetter (p := p) (castSucc_eq_zero hq) Ψ (g := g) j₀).2 ∈ u'.1
          · obtain ⟨j₀, hj₀⟩ := htw
            have h0 : ψ (ColumnSplit.splitNeg Ψ h (basis hD u')) = 0 := splitNeg_functional_eq_zero_of_mem hq h ψ
              hψtw (basis_mem_twistLetterRange_of_mem (castSucc_eq_zero hq) hD h1 u' j₀ hj₀)
            have h0' : ∀ j'', (basis hD).coord (weylWord hD hS hbneg hp j'') (basis hD u') = 0 := fun j'' => by
              rw [Module.Basis.coord_apply, Module.Basis.repr_self]
              exact Finsupp.single_eq_of_ne fun e => hfree j'' j₀ (e ▸ hj₀)
            rw [hΘ'e, h0]
            simp only [h0', mul_zero, Finset.sum_const_zero, sub_zero]
          · obtain ⟨b', j', hb'neg, hp', rfl, hb'0, -⟩ := heig u' hu'0
            have hb'₁neg : ∀ y ∈ b'.filterMap (lastProjInl p p₀ q), y.2 < 0 := fun y hy => by
              obtain ⟨y', hy', e⟩ := List.mem_filterMap.mp hy
              obtain rfl := eq_lastLetterInl_of_lastProjInl q e
              exact hb'neg _ hy'
            have hb'₂neg : ∀ y ∈ b'.filterMap (lastProjInr p p₀ q), y.2 < 0 := fun y hy => by
              obtain ⟨y', hy', e⟩ := List.mem_filterMap.mp hy
              obtain rfl := eq_lastLetterInr_of_lastProjInr q e
              exact hb'neg _ hy'
            have hp'₁ := isPBWWord_filterMap_lastProjInl (p := p) (p₀ := p₀) q hp'
            have hp'₂ := isPBWWord_filterMap_lastProjInr (p := p) (p₀ := p₀) q hp'
            -- the projection of `b' m_j'`
            have hsplit : ColumnSplit.splitNeg Ψ h (basis hD (weylWord hD hS hb'neg hp' j')) =
                ∑ x ∈ (pr (Finsupp.single j' 1)).support, (pr (Finsupp.single j' 1)) x • ε b' x.1 x.2 •
                  (negWordOp (0 : Fin 1) Ψ ρ₁ (b'.filterMap (lastProjInl p p₀ q))
                    (letterVec (negRep (0 : Fin 1) Ψ ρ₁) x.1) ⊗ₜ
                  negWordOp q Ψ ρ₂ (b'.filterMap (lastProjInr p p₀ q)) (letterVec (negRep q Ψ ρ₂) x.2)) := by
              rw [basis_weylWord, splitNeg_negWordOp h, ← letterMap_single, ColumnSplit.splitNeg_letterMap]
              conv_lhs => rw [← Finsupp.sum_single (pr (Finsupp.single j' 1))]
              rw [Finsupp.sum, map_sum, map_sum]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [← Finsupp.smul_single_one, map_smul, map_smul, letterPair_single, (hε b' x.1 x.2 hb'0).2]
            -- the coordinates of the pairs of words
            have hψN : ∀ x : J₁ × J₂, ψ (negWordOp (0 : Fin 1) Ψ ρ₁ (b'.filterMap (lastProjInl p p₀ q))
                (letterVec (negRep (0 : Fin 1) Ψ ρ₁) x.1) ⊗ₜ negWordOp q Ψ ρ₂ (b'.filterMap (lastProjInr p p₀ q))
                  (letterVec (negRep q Ψ ρ₂) x.2)) =
                (if b'.filterMap (lastProjInl p p₀ q) = b₁ ∧ x.1 = i₁ then 1 else 0) *
                  (if b'.filterMap (lastProjInr p p₀ q) = b₂ ∧ x.2 = i₂ then 1 else 0) := fun x => by
              simp only [ψ, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply]
              rw [hu₁def, hu₂def, coord_weylWord hD₁ hS₁ hb₁neg hp₁ i₁ hb'₁neg hp'₁ x.1,
                coord_weylWord hD₂ hS₂ hb₂neg hp₂ i₂ hb'₂neg hp'₂ x.2]
            have hc2 : ∀ j'', (basis hD).coord (weylWord hD hS hbneg hp j'') (basis hD (weylWord hD hS hb'neg hp' j')) =
                if b' = b ∧ j' = j'' then 1 else 0 := fun j'' => by
              rw [basis_weylWord, coord_weylWord hD hS hbneg hp j'' hb'neg hp' j']
            rw [hΘ'e, hsplit, map_sum]
            simp only [map_smul, hψN, smul_eq_mul, hc2]
            by_cases hbb : b' = b
            · subst hbb
              rw [Finset.sum_eq_single (i₁, i₂)]
              · simp only [true_and, ite_true, mul_one, mul_ite, mul_zero, Finset.sum_ite_eq,
                  Finset.mem_univ, ite_true]
                simp only [← hb₁, ← hb₂, and_true, ite_true]
                ring
              · intro x _ hx
                have : ¬ (x.1 = i₁ ∧ x.2 = i₂) := fun e => hx (Prod.ext e.1 e.2)
                by_cases e1 : x.1 = i₁
                · simp [e1, show x.2 ≠ i₂ from fun e2 => this ⟨e1, e2⟩]
                · simp [e1]
              · intro hx
                rw [Finsupp.notMem_support_iff.mp hx, zero_mul]
            · have hne : ¬ (b'.filterMap (lastProjInl p p₀ q) = b₁ ∧ b'.filterMap (lastProjInr p p₀ q) = b₂) :=
                fun e => hbb (eq_of_filterMap_lastProj q hb'0 hb0 hp' hp e.1 e.2)
              have h1' : ∀ x : J₁ × J₂, (if b'.filterMap (lastProjInl p p₀ q) = b₁ ∧ x.1 = i₁ then (1 : K) else 0) *
                  (if b'.filterMap (lastProjInr p p₀ q) = b₂ ∧ x.2 = i₂ then 1 else 0) = 0 := fun x => by
                by_cases e1 : b'.filterMap (lastProjInl p p₀ q) = b₁
                · have e2 : b'.filterMap (lastProjInr p p₀ q) ≠ b₂ := fun e2 => hne ⟨e1, e2⟩
                  simp [e2]
                · simp [e1]
              simp only [h1', hbb, false_and, ite_false, mul_zero, Finset.sum_const_zero, sub_zero]
        have hΘ'v : Θ' v = 0 := by
          rw [← (basis hD).linearCombination_repr v, Finsupp.linearCombination_apply, map_finsuppSum]
          exact Finset.sum_eq_zero fun u' hu' => by
            dsimp only
            rw [map_smul, hΘ' u' hu', smul_zero]
        have hprt : (pr t) (i₁, i₂) = ∑ j'' : J, (pr (Finsupp.single j'' 1)) (i₁, i₂) *
            (basis hD).coord (weylWord hD hS hbneg hp j'') v := by
          simp only [t, map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, mul_comm]
        rw [hΘ'e, sub_eq_zero] at hΘ'v
        rw [hΘ'v, hprt]
      have hε0 := (hε b i₁ i₂ hb0).1
      rw [hΘexp] at hΘv
      exact (mul_eq_zero.mp hΘv).resolve_left hε0
    have ht0 := eq_zero_of_pr_eq_zero_lowest h hρ hpr hmin (t := t) (fun j'' hj'' => ?_) hpr0
    · exact hne (by rw [← ht, ht0, Finsupp.coe_zero, Pi.zero_apply])
    · have hc : (basis hD).coord (weylWord hD hS hbneg hp j'') v ≠ 0 := by
        rw [← ht]
        exact Finsupp.mem_support_iff.mp hj''
      obtain ⟨b', j', _, _, e, _, hk⟩ := heig _ hc
      have e' := weylLetters_injective (G := Neg I q.castSucc) (J := J) (a₁ := (b, j'')) (a₂ := (b', j'))
        (congrArg Subtype.val e)
      obtain ⟨-, rfl⟩ := Prod.mk.inj e'
      exact hk
  -- (3) `v` is a combination of normal words that contain a letter of the twist
  rw [← (basis hD).linearCombination_repr v, Finsupp.linearCombination_apply]
  refine Submodule.finsuppSum_mem _ _ _ _ fun u hu => ?_
  by_cases htw : ∃ j, LinearOPE.letter (.inl (twistLetter (p := p) (castSucc_eq_zero hq) Ψ (g := g) j).1)
      (twistLetter (p := p) (castSucc_eq_zero hq) Ψ (g := g) j).2 ∈ u.1
  · obtain ⟨j, hj⟩ := htw
    exact Submodule.smul_mem _ _ (basis_mem_twistLetterRange_of_mem (castSucc_eq_zero hq) hD h1 u j hj)
  · exact absurd (hcoord u (not_exists.mp htw)) hu


/-- **The lowest component of a closed vector outside `R₊V`.** Let `Ψ` be irrational, `g` a flow of `n + 1` columns with
`IsFlowShape`, `ρ` of contravariant type and `pr ≠ 0` the projection of the letter split. Let `x` be a closed vector
that does not lie in the span `R₊V` of the images of the letters of the twist, and whose projection `π(x)` to the last
column and the other columns lies in the sum of the images of the operators `1 ⊗ e_{u,m}` of the twist. Then there are
the lowest degree `k₀` of the letters of `ρ`, a degree `k > k₀`, and a vector `y` of the Weyl module `columnSpan k` of
the column algebra that does not lie in `R₊V`, whose image `Q₀ y` under the BRST operator without the character lies in
the span `R₊C` of the images of the letters of the twist in the complex. -/
theorem exists_columnSpan_of_lastBase (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) (hg : IsFlowShape q.castSucc g)
    {l : YoungDiagram} (hρ : ρ.IsContravariant l) (hpr : pr ≠ 0) {x : NegExt q.castSucc Ψ ρ}
    (hx : x ∈ closedFlow q.castSucc g Ψ ρ)
    (hπ : lastBase Ψ h hg (closedFlowClass q.castSucc g Ψ ρ ⟨x, hx⟩) ∈ ⨆ j, LinearMap.range (ModeLocalization.towerE
      ((twistData p q Ψ hq (g ∘ Fin.castSucc)).map (ModeLocalization.TwistDatum.inr (HookReduction p₀ (0 : Fin 1) Ψ)))
        ((flowBundled (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁).tensor (flowBundled q (g ∘ Fin.castSucc) Ψ ρ₂)) j))
    (hR : x ∉ twistLetterRange (castSucc_eq_zero hq) Ψ (g := g) ρ) :
    ∃ k₀ k : ℤ, (∃ j, letterCol q.castSucc ρ j = k₀) ∧ (∀ j, k₀ ≤ letterCol q.castSucc ρ j) ∧ k₀ < k ∧
      ∃ y ∈ columnSpan q.castSucc Ψ ρ k, y ∉ twistLetterRange (castSucc_eq_zero hq) Ψ (g := g) ρ ∧
        plainQ q.castSucc Ψ ρ (toComplexExt q.castSucc Ψ ρ y) ∈
          twistComplexRange (castSucc_eq_zero hq) Ψ (g := g) ρ := by
  classical
  -- the lowest degree `k₀` of the letters
  have : Nonempty J := by
    by_contra hJ
    rw [not_nonempty_iff] at hJ
    exact hpr (LinearMap.ext fun v => by rw [Subsingleton.elim v 0, map_zero, LinearMap.zero_apply])
  obtain ⟨j₀, hj₀⟩ := Finite.exists_min (letterCol q.castSucc ρ)
  -- the component `x_k` of the lowest degree `k` outside `R₊V`
  obtain ⟨k, f, hf, hfx, -, hk, hk₀k, hQ₀, y, hy, hyR⟩ :=
    exists_lowest_twistComponent (castSucc_eq_zero hq) hΨ hg hρ ⟨j₀, rfl⟩ hj₀ hx hR
  rcases eq_or_lt_of_le hk₀k with e | hlt
  · -- for `k = k₀` the projection to the last column shows `x_k ∈ R₊V`
    exact absurd (e ▸ mem_twistLetterRange_of_splitNeg_lowest hq h hρ hpr hj₀
      (fun ψ hψ => splitNeg_functional_eq_zero hq h hg hx hπ ψ hψ) hf hfx) hk
  · refine ⟨letterCol q.castSucc ρ j₀, k, ⟨j₀, rfl⟩, hj₀, hlt, y, hy, fun hyR' => hk ?_, ?_⟩
    · have h1 := add_mem hyR hyR'
      rwa [sub_add_cancel] at h1
    · have h1 := sub_mem hQ₀ (plainQ_mem_twistComplexRange (castSucc_eq_zero hq) hyR)
      rwa [map_sub, map_sub, sub_sub_cancel] at h1

end Lowest

end W1Infinity.BRST.Hook
