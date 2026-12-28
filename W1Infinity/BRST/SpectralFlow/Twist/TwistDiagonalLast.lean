module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistColumns
public import W1Infinity.BRST.SpectralFlow.Twist.TwistLastWords
public import W1Infinity.BRST.SpectralFlow.Twist.TwistLowest

/-!
# The projection of the lowest vector to the last column

Let `q = 0`, `g` a flow of `n + 1` columns with `IsFlowShape`, `α = g q`, and `ρ` a representation of `𝔤𝔩(M+n+1|L)` of
contravariant type, with a letter split `pr : ρ → ρ₁ ⊗ ρ₂` for the last column and the other columns, `pr ≠ 0`. Let
`π = lastBase : A → A₁ ⊗ A'` be the projection of the reduction `A` to the reductions of the last column and of the
other columns, and `R₊` the ideal of the polynomial algebra of the operators `e_{u,m}` of the twist. For a top vector
`t` the closed vector `∏_{a odd} ∏_{d ≤ α} Ê_{a,r₀}(-d) · t` is `lowestClosed t`; its class divided by all `e_{u,m}` is
the lowest vector `w₀[t]` of the module with the twist.

* `IsTwistTop.op_eq_zero_of_pos`: a top vector is annihilated by the matrix units of positive degree.
* `pr_ne_zero_of_isTwistTop`: **the projection `pr` of the letter split does not vanish on a top vector `t ≠ 0`.**
* `lastBase_lowestClosed_not_mem`: **the projection of the class of `lowestClosed t` does not lie in `A₁ ⊗ R₊A'`**, for
  every top vector `t ≠ 0`. Since this class does not lie in `R₊A` (`lowestClosed_not_mem`), this is the statement
  `mem_iSup_towerE_of_lastBase` for this single vector. It gives `T(π)(w₀[t]) ≠ 0`, which is what the theorem for the
  diagonal labels needs at the steps with at least two columns.

*Proof of `pr_ne_zero_of_isTwistTop`.* The kernel of `pr` is stable under the matrix units of degree `≤ 0`: those with
both rows in one group act on the two factors, and those with the first row in the last column and the second row in the
other columns are annihilated by `pr` (the conditions of `IsLetterSplit`). The other matrix units have a positive
degree, and they annihilate the top vector `t` (`IsTwistTop.op_eq_zero_of_pos`). If `pr t = 0`, the vectors whose images
under all words in the matrix units of degree `≤ 0` lie in the kernel of `pr` form a subspace that contains `t` and is
stable under these matrix units. Since `ρ` is irreducible, this subspace is all of `ρ` (`Satisfies.eq_top`), so
`pr = 0`.

*Proof of `lastBase_lowestClosed_not_mem`.* The letters `Ê_{a,r₀}(-d)` of the odd word lie in the first column, which
belongs to the other columns. So the projection `splitNeg` maps them to the letters `1 ⊗ Ê_{a,r₀}(-d)`, and it maps the
letter of `t` to the pair of letters of `pr(t)` (`ColumnSplit.splitNeg_letterMap`). Write
`pr(t) = ∑_{j₁} m_{j₁} ⊗ t''_{j₁}` with the basis vectors `m_{j₁}` of `ρ₁`. The projection of `lowestClosed t` is then
`∑_{j₁} ε_{j₁} m_{j₁} ⊗ lowestClosed t''_{j₁}`, where `ε_{j₁} = ±1` is the sign of the passage of the odd letters
through the letter `m_{j₁}`. Some `t''_{j₁}` is not zero (`pr_ne_zero_of_isTwistTop`). Then `lowestClosed t''_{j₁}` does
not lie in the span `R₊V'` of the images of the letters of the twist in the algebra `V'` of the other columns
(`lowestClosed_not_mem` for `n` columns). Let `φ` be a linear functional on `V'` that vanishes on `R₊V'` but not on
`lowestClosed t''_{j₁}`, and `ξ` the coordinate of the letter `m_{j₁}` on the algebra `V₁` of the last column. The
functional `ξ ⊗ φ` vanishes on the vectors `a ⊗ e_j b`, and its value on the projection of `lowestClosed t` is
`ε_{j₁} φ(lowestClosed t''_{j₁}) ≠ 0`. If the projection of the class lay in `A₁ ⊗ R₊A'`, this value would be zero: the
maps `v ↦ [v]` from the closed vectors to the reductions are isomorphisms (`closedFlowEquiv`), and they carry the
operators `e_j` to the letters of the twist (`towerE_closedFlowClass`).
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open scoped TensorProduct

variable {K : Type u} [Field K] [Algebra ℚ K] {I I₀ J J₁ J₂ : Type} [Fintype I] [DecidableEq I] [Fintype I₀]
  [DecidableEq I₀] [IsEmpty I₀] {p : I → Parity} {p₀ : I₀ → Parity}

/-! ### Top vectors and the projection of the letter split -/

section Top

variable {m : ℕ} {q' : Fin m} {ρ : GlRep K (rowParity (n := m) p) J}

omit [Algebra ℚ K] [Fintype I] in
/-- **A top vector is annihilated by the matrix units of positive degree**, if the rows of `I` belong to the first
column: these are the matrix units `E_{a r_c}` with `c > 0` and `E_{r_c r_d}` with `c < d`. -/
theorem IsTwistTop.op_eq_zero_of_pos (hq' : (q' : ℕ) = 0) {t : J →₀ K} (ht : IsTwistTop ρ t)
    {x : Row m I × Row m I} (hx : 0 < deg q' x) : ρ.op x t = 0 := by
  obtain ⟨r | a, s | b⟩ := x
  · exact ht.2 r s (by simpa [deg, col] using hx)
  · exact absurd hx (by simp [deg, col, hq'])
  · exact ht.1 a s
  · exact absurd hx (by simp [deg, col])

end Top

section Projection

variable {n : ℕ} {q : Fin n} {ρ : GlRep K (rowParity (n := n + 1) p) J} {ρ₁ : GlRep K (rowParity (n := 1) p₀) J₁}
  {ρ₂ : GlRep K (rowParity (n := n) p) J₂} {pr : (J →₀ K) →ₗ[K] (J₁ × J₂ →₀ K)}
  (h : (ColumnSplit.last p p₀ q).IsLetterSplit ρ ρ₁ ρ₂ pr)

omit [Algebra ℚ K] [Fintype I] [Fintype I₀] in
include h in
/-- **The projection of the letter split does not vanish on a top vector `t ≠ 0`.** Let the rows of `I` belong to the
first column, `ρ` be of contravariant type, and `pr ≠ 0`. The top vector is annihilated by the matrix units of positive
degree. If `pr t = 0`, the vectors whose images under all words in the matrix units of degree `≤ 0` are annihilated by
`pr` form a subspace that contains `t` and is stable under these matrix units; since `ρ` is irreducible, it is all of
`ρ` (`Satisfies.eq_top`), so `pr = 0`. -/
theorem pr_ne_zero_of_isTwistTop (hq : (q : ℕ) = 0) {l : YoungDiagram} (hρ : ρ.IsContravariant l) (hpr : pr ≠ 0)
    {t : J →₀ K} (ht : IsTwistTop ρ t) (h0 : t ≠ 0) : pr t ≠ 0 := by
  classical
  intro hpt
  -- the vectors whose images under all words in the matrix units of degree `≤ 0` are annihilated by `pr`
  let T : Submodule K (J →₀ K) := ⨅ (l : List (Row (n + 1) I × Row (n + 1) I)) (_ : ∀ x ∈ l, deg q.castSucc x ≤ 0),
    LinearMap.ker (pr ∘ₗ (l.map ρ.op).prod)
  have hmemT : ∀ v, v ∈ T ↔ ∀ l : List (Row (n + 1) I × Row (n + 1) I), (∀ x ∈ l, deg q.castSucc x ≤ 0) →
      pr ((l.map ρ.op).prod v) = 0 := fun v => by
    simp only [T, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply]
  have hT : T = ⊤ := by
    refine ρ.satisfies_op.eq_top hρ.1.family (fun x => deg q.castSucc x ≤ 0) (W := Submodule.span K {t})
      (fun x hx v hv => ?_) (fun x hx v hv => ?_) (fun v hv => ?_) ?_
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
      rw [map_smul, ht.op_eq_zero_of_pos (castSucc_eq_zero hq) (not_le.mp hx), smul_zero]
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
      | nil => simpa using hpt
      | cons x l ih =>
        rw [List.map_cons, List.prod_cons, mul_apply_eq_comp]
        exact pr_op_eq_zero h (hl x List.mem_cons_self)
          (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))
    · exact (Submodule.ne_bot_iff _).mpr ⟨t, Submodule.mem_span_singleton_self t, h0⟩
  refine hpr (LinearMap.ext fun v => ?_)
  have h1 := (hmemT v).mp (hT ▸ Submodule.mem_top) [] (by simp)
  simpa using h1

/-! ### The projection of the odd word -/

omit [DecidableEq I] [Fintype I₀] [DecidableEq I₀] in
/-- The odd word of all columns consists of the letters of the odd word of the first `n` columns. -/
private theorem oddRootWord_castSucc (hq : (q : ℕ) = 0) (α : ℕ) :
    oddRootWord (castSucc_eq_zero hq) p α = (oddRootWord hq p α).map (lastLetterInr p p₀ q) := by
  simp only [oddRootWord, List.map_flatMap, List.map_map]
  rfl

variable {Ψ : K}

include h in
/-- **The operator of a word of letters of the first `n` columns on a pure tensor `a ⊗ y`** with `a` of parity `r`: the
letters `1 ⊗ Ê_x` pass `a` with the Koszul signs, and act on `y`. -/
private theorem splitWordOp_lastLetterInr_tmul {r : Parity} {a : NegExt (0 : Fin 1) Ψ ρ₁}
    (ha : proj (𝕜 := K) r a = a) (y : NegExt q Ψ ρ₂) : ∀ b : List (Neg I q × ℤ),
      splitWordOp h (b.map (lastLetterInr p p₀ q)) (a ⊗ₜ y) =
        (b.map fun z => Parity.koszulSign K ((negOPE p q Ψ).par z.1) r).prod • (a ⊗ₜ negWordOp q Ψ ρ₂ b y)
  | [] => by
    rw [List.map_nil, List.map_nil, List.prod_nil, one_smul]
    rfl
  | z :: b => by
    have e : splitWordOp h ((z :: b).map (lastLetterInr p p₀ q)) (a ⊗ₜ y) = prod (𝕜 := K) z.2
        ((vac (𝕜 := K) : NegExt (0 : Fin 1) Ψ ρ₁) ⊗ₜ Voa.gen ((negOPE p q Ψ).extend (negRep q Ψ ρ₂)) (.inl z.1))
          (splitWordOp h (b.map (lastLetterInr p p₀ q)) (a ⊗ₜ y)) := by
      rw [List.map_cons, ← splitNeg_gen_lastLetterInr h z]
      rfl
    rw [e, splitWordOp_lastLetterInr_tmul ha y b, map_smul, CosetInvariants.tensor_prod_vac_left_homog_tmul _
      (Voa.gen_homog ((negOPE p q Ψ).extend (negRep q Ψ ρ₂)) (.inl z.1)) ha, smul_smul, List.map_cons,
      List.prod_cons, negWordOp_cons, Voa.prod_gen, mul_comm]
    rfl

end Projection

/-! ### The lowest vector -/

section Lowest

variable {n : ℕ} {q : Fin n} (hq : (q : ℕ) = 0) {Ψ : K} {g : Fin (n + 1) → ℕ}
  {ρ : GlRep K (rowParity (n := n + 1) p) J} {ρ₁ : GlRep K (rowParity (n := 1) p₀) J₁}
  {ρ₂ : GlRep K (rowParity (n := n) p) J₂} {pr : (J →₀ K) →ₗ[K] (J₁ × J₂ →₀ K)}
  (h : (ColumnSplit.last p p₀ q).IsLetterSplit ρ ρ₁ ρ₂ pr) [Finite J] [Finite J₁] [Finite J₂]

/-- **The projection of the lowest vector to the last column is not zero modulo the twist.** Let `g` be a flow of
`n + 1` columns with `IsFlowShape`, `ρ` of contravariant type and `pr ≠ 0` the projection of the letter split, and let
`t ≠ 0` be a top vector of `ρ`. Let all bases be finite. Then the projection `π` of the class of the closed vector
`lowestClosed t = ∏_{a odd} ∏_{d ≤ α} Ê_{a,r₀}(-d) · t` to the last column and the other columns does not lie in the sum
of the images of the operators `1 ⊗ e_{u,m}` of the twist. This is `mem_iSup_towerE_of_lastBase` for this vector. -/
theorem lastBase_lowestClosed_not_mem (hg : IsFlowShape q.castSucc g)
    {l : YoungDiagram} (hρ : ρ.IsContravariant l) (hpr : pr ≠ 0) {t : J →₀ K} (ht : IsTwistTop ρ t) (h0 : t ≠ 0) :
    lastBase Ψ h hg (closedFlowClass q.castSucc g Ψ ρ ⟨lowestClosed (castSucc_eq_zero hq) Ψ ρ (g q.castSucc) t,
        lowestClosed_mem (castSucc_eq_zero hq) Ψ ρ hg ht⟩) ∉
      ⨆ j, LinearMap.range (Twisting.towerE
        ((twistData p q Ψ hq (g ∘ Fin.castSucc)).map (Twisting.TwistDatum.inr (HookReduction p₀ (0 : Fin 1) Ψ)))
          ((flowBundled (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁).tensor (flowBundled q (g ∘ Fin.castSucc) Ψ ρ₂)) j) := by
  classical
  intro hmem
  -- a coordinate of `pr t` that is not zero
  obtain ⟨j₀, hj₀⟩ := Finsupp.ne_iff.mp (pr_ne_zero_of_isTwistTop h hq hρ hpr ht h0)
  -- the vector `t''` of `ρ₂` in the row `j₀.1` of `pr t`
  let C : (J₁ × J₂ →₀ K) →ₗ[K] (J₂ →₀ K) := Finsupp.lcomapDomain (Prod.mk j₀.1) (Prod.mk_right_injective j₀.1)
  have hC₁ : ∀ (j₂ : J₂) (c : K), C (Finsupp.single (j₀.1, j₂) c) = Finsupp.single j₂ c := fun j₂ c => by
    simp only [C, Finsupp.lcomapDomain_apply]
    exact Finsupp.comapDomain_single _ _ _ _
  have hC₀ : ∀ (j : J₁ × J₂) (c : K), j.1 ≠ j₀.1 → C (Finsupp.single j c) = 0 := fun j c hj => by
    ext j₂
    rw [Finsupp.lcomapDomain_apply, Finsupp.comapDomain_apply, Finsupp.zero_apply]
    exact Finsupp.single_eq_of_ne fun e => hj (by rw [← e])
  have ht'' : C (pr t) ≠ 0 := fun e => hj₀ (by
    have e1 := congrArg (fun u : J₂ →₀ K => u j₀.2) e
    simpa [C, Finsupp.lcomapDomain_apply, Finsupp.comapDomain_apply] using e1)
  -- a functional `φ` that vanishes on `R₊V₂` and not on `lowestClosed t''`
  obtain ⟨φ, hφ, hφR⟩ := Submodule.exists_le_ker_of_notMem
    (lowestClosed_not_mem hq Ψ ρ₂ (g := g ∘ Fin.castSucc) ht'')
  -- the coordinate `ξ` of the letter `m_{j₀.1}`
  obtain ⟨θ, hθ⟩ := LinearMap.exists_leftInverse_of_injective (letterMap (negRep (0 : Fin 1) Ψ ρ₁))
    (LinearMap.ker_eq_bot.mpr (letterMap_injective _ (negOPE_isLie p₀ (0 : Fin 1) Ψ)))
  let ξ := Finsupp.lapply j₀.1 ∘ₗ θ
  have hξ : ∀ j, ξ (letterVec (negRep (0 : Fin 1) Ψ ρ₁) j) = Finsupp.single j (1 : K) j₀.1 := fun j => by
    rw [← letterMap_single]
    change θ (letterMap _ (Finsupp.single j 1)) j₀.1 = _
    rw [← LinearMap.comp_apply, hθ, LinearMap.id_apply]
  let ψ := LinearMap.mul' K K ∘ₗ TensorProduct.map ξ φ
  -- `ψ` vanishes on the projection of `lowestClosed t`
  have h1 := splitNeg_functional_eq_zero hq h hg (lowestClosed_mem (castSucc_eq_zero hq) Ψ ρ hg ht) hmem ψ
    fun j a b => by
      have e : φ (Voa.op _ (.inl (twistLetter hq Ψ j).1) (twistLetter hq Ψ j).2 b) = 0 :=
        hφR (Submodule.mem_iSup_of_mem j (LinearMap.mem_range_self _ b))
      simp [ψ, e]
  -- the projection of `lowestClosed t` is `∑_{j₁} ε_{j₁} m_{j₁} ⊗ lowestClosed t''_{j₁}`, and `ψ` picks `j₁ = j₀.1`
  set W := oddRootWord hq p (g q.castSucc)
  set ε := (W.map fun z => Parity.koszulSign K ((negOPE p q Ψ).par z.1) (ρ₁.par j₀.1)).prod
  have hε : ε ≠ 0 := List.prod_ne_zero fun h0 => by
    obtain ⟨z, -, hz⟩ := List.mem_map.mp h0
    have e := Parity.koszulSign_mul_self K ((negOPE p q Ψ).par z.1) (ρ₁.par j₀.1)
    rw [hz, zero_mul] at e
    exact zero_ne_one e
  have e : ψ ∘ₗ splitWordOp h (W.map (lastLetterInr p p₀ q)) ∘ₗ letterPair (negRep (0 : Fin 1) Ψ ρ₁) (negRep q Ψ ρ₂) =
      ε • (φ ∘ₗ negWordOp q Ψ ρ₂ W ∘ₗ letterMap (negRep q Ψ ρ₂) ∘ₗ C) := by
    refine Finsupp.lhom_ext fun j c => ?_
    obtain ⟨j₁, j₂⟩ := j
    -- both sides are `c` times their values at the pair `m_{j₁} ⊗ m_{j₂}` of basis vectors
    rw [← Finsupp.smul_single_one (j₁, j₂) c, map_smul, map_smul]
    congr 1
    simp only [LinearMap.comp_apply, LinearMap.smul_apply]
    rw [letterPair_single, splitWordOp_lastLetterInr_tmul h (Voa.gen_homog _ (.inr j₁)), map_smul]
    simp only [ψ, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply, hξ, smul_eq_mul]
    by_cases h1 : j₁ = j₀.1
    · subst h1
      rw [Finsupp.single_eq_same, hC₁, letterMap_single, one_mul]
      rfl
    · rw [Finsupp.single_eq_of_ne (Ne.symm h1), hC₀ (j₁, j₂) 1 h1, map_zero, map_zero, map_zero, zero_mul,
        mul_zero, mul_zero]
  have h2 := LinearMap.congr_fun e (pr t)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h2
  rw [lowestClosed, oddRootWord_castSucc (p₀ := p₀) hq, splitNeg_negWordOp h,
    ColumnSplit.splitNeg_letterMap, h2, smul_eq_mul] at h1
  exact hφ ((mul_eq_zero.mp h1).resolve_left hε)

end Lowest

end W1Infinity.BRST.Hook
