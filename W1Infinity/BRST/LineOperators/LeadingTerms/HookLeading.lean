module

public import W1Infinity.BRST.LineOperators.LeadingTerms.HookLettersLeading
public import VertexAlgebraTools.WeylModules.LeadingParts
public import W1Infinity.BRST.LineOperators.LeadingTerms.LineSubstitution

/-!
# The leading part of the line spaces, `N = M + n`

Let `n ≥ 1`, and let `ρ` be a representation of `𝔤𝔩(M+n|L)` with a finite weight basis `m_j`. This file contains a
linear map `θ` from the affine algebra of `𝔭` with the letters `m_j` to `ρ ⊗ F`, where `F` is the free supercommutative
algebra of the letters `t_k₍₋ᵢ₎`, `x_a₍₋ᵢ₎`, `y_a₍₋ᵢ₎` (`LineFree K n p`). For irrational `Ψ` it is injective on the
closed vectors of the Weyl module that are singular for the currents of `𝔤𝔩(M|L)`.

* `hookPoly q Ψ ρ`: the leading part `Λ` of a vector. It is a polynomial in the letters `Ê_x₍₋ᵢ₎`, `x ∈ 𝔭`, that do not
  belong to `𝔤𝔩(M|L)`, and in the letters `m_j₍₋ᵢ₎`.
* `hookLeading q Ψ ρ`: **the map `θ`.** Take the terms of the leading part that contain exactly one letter `m_j`, in the
  mode `-1`, and replace `Ê_{k,0}` by `t_k`, `Ê_{a,0}` by `y_a`, `Ê_{n-1,a}` by `x_a`, and the other letters `Ê_x` by
  zero (`LineSubstitution`). It commutes with the zero modes of the currents of `𝔤𝔩(M|L)` (`hookLeading_zeroMode`).
* `mem_creationImage_of_hookLeading`: if `θ(v) = 0` for a closed vector `v` of the Weyl module, then `v` is a
  combination of vectors `X₍₋ᵢ₎u` with currents `X` of `𝔤𝔩(M|L)` and `i ≥ 1`. This holds for every `Ψ`.
* `isLeadingMap_hookLeading`: **for irrational `Ψ` the map `θ` is a leading map** in the sense of `HomWeights`: it is
  injective on the singular vectors of the space of the closed vectors, it commutes with the action of `𝔤𝔩(M|L)`, and it
  preserves the weights.

*Proof.* The leading part of a vector of the Weyl module is a combination of words
`Ê_{x₁}₍₋ᵢ₁₎ ⋯ Ê_{x_r}₍₋ᵢᵣ₎ m_j₍₋₁₎|0⟩` (`VertexAlgebraTools.WeylModules.LeadingParts`). On such polynomials consider
the map in the other direction, which replaces `t_k` by `∑_m Ê_{k+m,m}`, `y_a` by `Ê_{a,0}`, `x_a` by `Ê_{n-1,a}`, and
`m_j` by `m_j₍₋₁₎`. If one applies it after the substitution, the result is the substitution of the letters by the
projection `π` to the centralizer (`lettersProj`). So `θ(v) = 0` implies that this last substitution annihilates `Λ(v)`.
For a closed vector `v` it follows that `Λ(v) = 0` (`LeadingData.mem_blockZero_of_closed`, `letters_leadingData`), so
`v` is a combination of images of the creation modes of the currents of `𝔤𝔩(M|L)`. Their level `Ψ - 1` is irrational, so
a singular vector of this form is zero (`eq_zero_of_singular`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools VertexSuperAlgebra LinearOPE CosetBound
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K] {I J : Type*} [DecidableEq I] {n : ℕ} {p : I → Parity}

/-! ### The map in the other direction -/

section Back

variable [Fintype I] (q : Fin n) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J)

omit [Algebra ℚ K] in
/-- The parities of the hatted currents in the combination that belongs to a letter. -/
private theorem backLetter_par (g : Fin n ⊕ (I ⊕ I)) :
    ∀ y ∈ ((backLetter K q g).mapDomain (Sum.inl : Neg I q → Neg I q ⊕ J)).support,
      ((negOPE p q Ψ).extend (negRep q Ψ ρ)).par y = linePar n p g := by
  classical
  intro y hy
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hy)
  refine (backLetter_spec p q g z hz).1.trans ?_
  rcases g with k | a | a <;> rfl

/-- There is a linear map that replaces the letters `t_k`, `y_a`, `x_a` by the combinations `∑_m Ê_{k+m,m}`, `Ê_{a,0}`,
`Ê_{n-1,a}`. -/
private theorem exists_back : ∃ β : LineFree K n p →ₗ[K] LettersPoly q Ψ ρ, β (Voa.vac _) = Voa.vac _ ∧
    ∀ g m f, m < 0 → β (Voa.op _ g m f) = opl _ m ((backLetter K q g).mapDomain .inl) (β f) :=
  exists_freeLift _ (fun g g' l m _ _ v => opl_opl (backLetter_par q Ψ ρ g) (backLetter_par q Ψ ρ g') l m v) _

variable [Finite J]

/-- There is a linear map that replaces the letters by their images under the projection to the centralizer. -/
private theorem exists_proj : ∃ P : Module.End K (LettersPoly q Ψ ρ), P (Voa.vac _) = Voa.vac _ ∧
    ∀ a m s, m < 0 → P (Voa.op _ a m s) = opl _ m (lettersProj K I J q a) (P s) :=
  exists_freeLift _ (fun a b l m _ _ v => opl_opl ((letters_leadingData q Ψ ρ).π_par a)
    ((letters_leadingData q Ψ ρ).π_par b) l m v) _

/-- **The substitution determines the projection of the polynomial to the letters of the centralizer**, for the
combinations of words with one letter `m_j₍₋₁₎` at the end. -/
private theorem proj_eq_zero {P : Module.End K (LettersPoly q Ψ ρ)} (hP0 : P (Voa.vac _) = Voa.vac _)
    (hP : ∀ a m s, m < 0 → P (Voa.op _ a m s) = opl _ m (lettersProj K I J q a) (P s)) {s : LettersPoly q Ψ ρ}
    (hs : s ∈ letterWords (commOPE K ((negOPE p q Ψ).extend (negRep q Ψ ρ)).par))
    (h0 : (polySubst q Ψ ρ s).2 = 0) : P s = 0 := by
  obtain ⟨β, hβ0, hβ⟩ := exists_back q Ψ ρ
  -- the map in the other direction
  let ψ : (J →₀ K) ⊗[K] LineFree K n p →ₗ[K] LettersPoly q Ψ ρ :=
    TensorProduct.lift (Finsupp.linearCombination K fun j => Voa.op _ (.inr j) (-1) ∘ₗ β)
  have hψ : ∀ j c f, ψ (Finsupp.single j c ⊗ₜ f) = c • Voa.op _ (.inr j) (-1) (β f) := fun j c f => by
    rw [TensorProduct.lift.tmul, Finsupp.linearCombination_single]; rfl
  -- the images of the operators that belong to the hatted currents
  have h1 : ∀ (x : Neg I q) (m : ℤ), m < 0 → ∀ f, β (lineSubst K p x.1 m f) =
      opl _ m ((centralizerProj K q x).mapDomain .inl) (β f) := fun x m hm f => by
    unfold lineSubst centralizerProj
    rcases toFree x.1 with _ | g
    · change β 0 = opl _ m ((0 : Neg I q →₀ K).mapDomain Sum.inl) (β f)
      rw [Finsupp.mapDomain_zero, map_zero, map_zero, LinearMap.zero_apply]
    · exact hβ g m f hm
  have h2 : ∀ (x : Neg I q) (m : ℤ), m < 0 → ∀ z, ψ (tensorSubst ρ x.1 m z) =
      opl _ m ((centralizerProj K q x).mapDomain .inl) (ψ z) := fun x m hm z => by
    have hp := (letters_leadingData q Ψ ρ).π_par (.inl x)
    induction z using TensorProduct.inductionOn with
    | add z z' h h' => rw [map_add, map_add, h, h', map_add, map_add]
    | tmul u f =>
      induction u using Finsupp.induction_linear with
      | zero => simp only [TensorProduct.zero_tmul, map_zero]
      | add u u' h h' => simp only [TensorProduct.add_tmul, map_add, h, h']
      | single j c =>
        have h3 : Parity.koszulSign K (rowParity p x.1.1 + rowParity p x.1.2) (ρ.par j) *
            Parity.koszulSign K (ρ.par j) (rowParity p x.1.1 + rowParity p x.1.2) = 1 := by
          rw [Parity.koszulSign_comm K (ρ.par j)]; exact Parity.koszulSign_mul_self K _ _
        rw [tensorSubst_tmul, ρ.signOp_single, hψ, h1 x m hm, hψ, map_smul,
          op_opl (l := (centralizerProj K q x).mapDomain Sum.inl) (q := rowParity p x.1.1 + rowParity p x.1.2) hp,
          smul_smul]
        change (_ * c * Parity.koszulSign K (ρ.par j) _) • _ = _
        rw [mul_right_comm, h3, one_mul]
  -- the composition is the projection
  have h3 : ψ (polySubst q Ψ ρ s).2 = P s := by
    refine LinearMap.mem_eqLocus.mp (letterWords_le
      (S := LinearMap.eqLocus (ψ ∘ₗ LinearMap.snd K _ _ ∘ₗ polySubst q Ψ ρ) P) (fun j => ?_) (fun x m s hm hs => ?_) hs)
    · change ψ (polySubst q Ψ ρ (Voa.op _ (.inr j) (-1) (Voa.vac _))).2 = P (Voa.op _ (.inr j) (-1) (Voa.vac _))
      rw [polySubst_op _ _ _ _ (by norm_num), letterSubst_inr, ite_eq_left rfl, polySubst_vac, hψ, hβ0,
        hP _ _ _ (by norm_num), hP0, one_smul, opl_apply]
      change _ = Finsupp.linearCombination K _ (Finsupp.single (Sum.inr j : Neg I q ⊕ J) 1)
      rw [Finsupp.linearCombination_single, one_smul]
    · have hs' : ψ (polySubst q Ψ ρ s).2 = P s := hs
      change ψ (polySubst q Ψ ρ (Voa.op _ (.inl x) m s)).2 = P (Voa.op _ (.inl x) m s)
      rw [polySubst_op _ _ _ _ hm, letterSubst_inl, h2 x m hm, hs', hP _ _ _ hm]
      rfl
  rw [← h3, h0, map_zero]

end Back

/-! ### The leading map -/

section Leading

variable [Fintype I] (q : Fin n) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J)

/-- There is a leading part of the vectors of the affine algebra of `𝔭` with letters. -/
theorem exists_hookPoly : ∃ Λ : NegExt q Ψ ρ →ₗ[K] LettersPoly q Ψ ρ, IsLeading (lettersKind q) id Λ :=
  exists_leading ((negOPE_isLie p q Ψ).extend _) (commOPE_isLie _) (letters_blocks q Ψ ρ)

/-- **The leading part of the vectors of the affine algebra of `𝔭` with letters**, a polynomial in the letters `Ê_x₍₋ₘ₎`
that do not belong to `𝔤𝔩(M|L)`, and in the letters `m_j₍₋ₘ₎`. The kernel is the span of the images of the creation
modes of the currents of `𝔤𝔩(M|L)`. -/
def hookPoly : NegExt q Ψ ρ →ₗ[K] LettersPoly q Ψ ρ := (exists_hookPoly q Ψ ρ).choose

/-- The characterization of the leading part: it is the identity on the block words, and its kernel is the span of the
images of the creation modes of the block `0`. -/
theorem isLeading_hookPoly : IsLeading (lettersKind q) id (hookPoly q Ψ ρ) := (exists_hookPoly q Ψ ρ).choose_spec

/-- **The leading map for `N = M + n`**: take the terms of the leading part of a vector that contain exactly one letter
`m_j`, in the mode `-1`, and replace the letters `Ê_x` by the letters `t_i`, `y_a`, `x_a` or by zero, and the letter
`m_j` by the basis vector `m_j` of `ρ`. -/
def hookLeading : NegExt q Ψ ρ →ₗ[K] (J →₀ K) ⊗[K] LineFree K n p :=
  LinearMap.snd K _ _ ∘ₗ polySubst q Ψ ρ ∘ₗ hookPoly q Ψ ρ

/-- The value of the leading map: the second component of the substitution of the leading part. -/
theorem hookLeading_apply (v : NegExt q Ψ ρ) :
    hookLeading q Ψ ρ v = (polySubst q Ψ ρ (hookPoly q Ψ ρ v)).2 := rfl

/-- **The leading map commutes with the zero modes of the currents of `𝔤𝔩(M|L)`**, on all vectors of the affine algebra
of `𝔭` with letters. -/
theorem hookLeading_zeroMode (x : I × I) (v : NegExt q Ψ ρ) :
    hookLeading q Ψ ρ (prod (𝕜 := K) 0 ((hookExtCurrents q Ψ ρ).X x) v) =
      lineOp n (innerRep ρ) x (hookLeading q Ψ ρ v) := by
  let X : Neg I q := ⟨(.inr x.1, .inr x.2), (sub_self _).le⟩
  -- the action of the current on the polynomials is a derivation
  obtain ⟨T, hT0, hT⟩ := exists_derivation (par := ((negOPE p q Ψ).extend (negRep q Ψ ρ)).par)
    (((negOPE p q Ψ).extend (negRep q Ψ ρ)).lin (.inl X)) (((negOPE p q Ψ).extend (negRep q Ψ ρ)).par (.inl X))
    fun b c hc => ((negOPE p q Ψ).extend (negRep q Ψ ρ)).lin_par (.inl X) b c hc
  have h1 := (isLeading_hookPoly q Ψ ρ).zeroMode (letters_blocks q Ψ ρ) (a := .inl X)
    (show negKind q X = 0 from (negKind_eq_zero q).mpr ⟨rfl, rfl⟩) (by rintro (y | j) <;> rfl) hT0
    (fun b m v hm _ => hT b m v hm) v
  rw [hookExtCurrents_prod, hookLeading_apply, h1, polySubst_zeroMode (X := X) rfl hT0 hT]
  rfl

variable [Finite J]

/-- **If the leading map annihilates a closed vector of the Weyl module**, then this vector is a combination of images
of the creation modes of the currents of `𝔤𝔩(M|L)`. This holds for every level `Ψ`. -/
theorem mem_creationImage_of_hookLeading {v : NegExt q Ψ ρ} (hv : v ∈ closedWeyl q Ψ ρ) (h0 : hookLeading q Ψ ρ v = 0) :
    v ∈ creationImage (hookExtCurrents q Ψ ρ) := by
  have hΛ := isLeading_hookPoly q Ψ ρ
  obtain ⟨P, hP0, hP⟩ := exists_proj q Ψ ρ
  have h1 : P (hookPoly q Ψ ρ v) = 0 := proj_eq_zero q Ψ ρ hP0 hP
    (hΛ.apply_mem_letterWords (negOPE_isLie p q Ψ) (pow_pos (Nat.succ_pos n) 2).ne' (negKind_lt q) hv.1) h0
  -- the homomorphism to the algebra with ghosts
  let ι := (lettersInv q Ψ ρ).comp (negToExtExt q Ψ ρ)
  have hι : ∀ x, ι (Voa.gen _ x) = Voa.gen (lettersOPE q Ψ ρ) (.inl x) := fun x => by
    change lettersInv q Ψ ρ (negToExtExt q Ψ ρ (Voa.gen _ x)) = _
    rw [negToExtExt_gen, IsReindexing.hom_gen]
    rcases x with x | j <;> rfl
  have h2 : lettersDiff q Ψ ρ (ι v) = 0 := by
    change lettersInv q Ψ ρ (extExtDiff q Ψ ρ (lettersHom q Ψ ρ (lettersInv q Ψ ρ (negToExtExt q Ψ ρ v)))) = 0
    rw [IsReindexing.hom_symm_hom, (mem_closedWeyl_iff_extExtDiff q Ψ ρ).mp hv |>.2, map_zero]
  have h3 := (letters_leadingData q Ψ ρ).mem_blockZero_of_closed hι hΛ hP0 hP h2 h1
  refine Submodule.span_mono ?_ h3
  rintro _ ⟨x, m, u, hx, hm, rfl⟩
  obtain ⟨⟨⟨i | a, j | b⟩, hx'⟩, rfl, hy⟩ := lettersKind_eq_zero q hx
  · exact absurd ((negKind_eq_zero q).mp hy).1 (Nat.succ_ne_zero _)
  · exact absurd ((negKind_eq_zero q).mp hy).1 (Nat.succ_ne_zero _)
  · exact absurd ((negKind_eq_zero q).mp hy).2 (Nat.succ_ne_zero _)
  · exact ⟨(a, b), m, u, hm, (hookExtCurrents_prod (a, b) m u).symm⟩

/-- **The leading map for `N = M + n` is a leading map**, if `Ψ` is irrational: it is injective on the singular vectors
of the space of the closed vectors, it commutes with the action of `𝔤𝔩(M|L)`, and it preserves the weights. -/
theorem isLeadingMap_hookLeading (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) :
    IsLeadingMap (hookExtCurrents q Ψ ρ) (closedWeyl q Ψ ρ) (hookLineEnergy q Ψ ρ) (innerRep ρ) (blockWeight ρ)
      (hookLeading q Ψ ρ) where
  eq_zero _ hv hs h0 := eq_zero_of_singular (sub_one_irrational hΨ) (GeneralLinear.isSugawaraForm_glForm K p (Ψ - 1))
    (nonempty_hookExtGraded q Ψ ρ).some (mem_singularVectors.mp hs) (mem_creationImage_of_hookLeading q Ψ ρ hv h0)
  zeroMode v _ x := hookLeading_zeroMode q Ψ ρ x v
  energy v _ := by
    rw [hookLeading_apply, hookLineEnergy, (isLeading_hookPoly q Ψ ρ).degOp_apply _ (polyDeg_isDegree q Ψ ρ),
      polySubst_energy]
    rfl

end Leading

end W1Infinity.BRST.Hook
