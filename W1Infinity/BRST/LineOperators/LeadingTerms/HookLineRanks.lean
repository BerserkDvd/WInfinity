module

public import W1Infinity.BRST.LineOperators.LeadingTerms.HookLeading
public import W1Infinity.BRST.LineOperators.Spaces.HookWeyl
public import W1Infinity.BRST.LineOperators.LeadingTerms.LetterOperators
public import W1Infinity.BRST.LineOperators.LeadingTerms.WeylRanks

/-!
# Ranks for the leading map, `N = M + n`

Let `n ≥ 1`, and let `ρ` be a representation of `𝔤𝔩(M+n|L)` with a finite weight basis `m_j`. The leading map
`hookLeading q Ψ ρ` maps the vectors of the affine algebra of `𝔭` with the letters `m_j` to `ρ ⊗ F`, where `F` is the
free supercommutative algebra of the letters `t_k₍₋ᵢ₎`, `x_a₍₋ᵢ₎`, `y_a₍₋ᵢ₎`. A combination `b_g` of hatted currents
belongs to every letter `g` (`backLetter`, `letterCurr`):

      t_k ↦ ∑_m Ê_{k+m,m},      x_a ↦ Ê_{n-1,a},      y_a ↦ Ê_{a,0}.

This file contains bounds for ranks. They are needed for the construction of closed vectors with a given leading part.

* `lineRank q`: the ranks of the letters, which are the ranks of the hatted currents in the combinations `b_g`.
  `tensorRankLT K p r r' k`: the elements of `ρ ⊗ F` of rank smaller than `k`, for ranks `r` of the letters and ranks
  `r'` of the basis vectors `m_j`.
* `polySubst_backLetter`, `polySubst_mem_rankLT`: the substitution `polySubst` in the definition of the leading map
  maps the multiplication by `b_g₍ₘ₎` to the multiplication by `g₍ₘ₎`, and it does not raise the rank.
* `lead_backLetter`: the leading part of the differential vanishes on the combinations `b_g`.
* `extExtDiff_letterCurr`: **the rank of the differential `d b_g` is smaller than the rank of `g`.**
* `negExt_isRank`, `negToExtExt_mem_rankLT`: the ranks in the affine algebra of `𝔭` with letters, and the same ranks
  in the algebra that also contains the ghosts.

*Proof of* `lead_backLetter`. Let `δ` be the leading part of the differential, a linear map from the hatted currents
to the ghosts, and let `κ` be the homotopy `ghostHomotopy`. Then `δκ = 1`, and `κδ = 1 - π` on the hatted currents
that do not belong to `𝔤𝔩(M|L)`. Here `π` is the projection `centralizerProj` to the span of the combinations `b_g`.
So `δπ = δ - δκδ = 0`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open scoped TensorProduct

/-! ### Ranks on the tensor product with the algebra of the letters -/

section Tensor

variable {K : Type*} [Field K] [Algebra ℚ K] {I J : Type*} {n : ℕ} {p : I → Parity}

variable (K p) in
/-- **The elements of `ρ ⊗ F` of rank smaller than `k`**, where `F` is the algebra of the letters `t_k₍₋ᵢ₎`, `x_a₍₋ᵢ₎`,
`y_a₍₋ᵢ₎`: the span of the vectors `m_j ⊗ w` with a word `w` in the letters, such that the rank `r' j` of `m_j` plus
the sum of the ranks `r g` of the letters in `w` is smaller than `k`. -/
def tensorRankLT (r : Fin n ⊕ (I ⊕ I) → ℕ) (r' : J → ℕ) (k : ℕ) : Submodule K ((J →₀ K) ⊗[K] LineFree K n p) :=
  Submodule.span K {z | ∃ (j : J) (l : List ((Fin n ⊕ (I ⊕ I)) × ℤ)), (∀ x ∈ l, x.2 < 0) ∧ wordRank r l + r' j < k ∧
    z = Finsupp.single j 1 ⊗ₜ Voa.word (commOPE K (linePar n p)) l}

variable {r : Fin n ⊕ (I ⊕ I) → ℕ} {r' : J → ℕ}

/-- The spaces `tensorRankLT K p r r' k` increase with `k`. -/
theorem tensorRankLT_mono : Monotone (tensorRankLT K p r r') := fun _ _ hkl => Submodule.span_mono
  fun _ ⟨j, l, hl, h, e⟩ => ⟨j, l, hl, h.trans_le hkl, e⟩

/-- Every element of `ρ ⊗ F` has a rank smaller than `k` for some number `k`. -/
theorem exists_mem_tensorRankLT (r : Fin n ⊕ (I ⊕ I) → ℕ) (r' : J → ℕ) (z : (J →₀ K) ⊗[K] LineFree K n p) :
    ∃ k, z ∈ tensorRankLT K p r r' k := by
  have hadd : ∀ {z z' : (J →₀ K) ⊗[K] LineFree K n p}, (∃ k, z ∈ tensorRankLT K p r r' k) →
      (∃ k, z' ∈ tensorRankLT K p r r' k) → ∃ k, z + z' ∈ tensorRankLT K p r r' k := by
    rintro z z' ⟨k, h⟩ ⟨l, h'⟩
    exact ⟨max k l, add_mem (tensorRankLT_mono (le_max_left _ _) h) (tensorRankLT_mono (le_max_right _ _) h')⟩
  induction z using TensorProduct.inductionOn with
  | add z z' h h' => exact hadd h h'
  | tmul u f =>
    induction u using Finsupp.induction_linear with
    | zero => exact ⟨0, by rw [TensorProduct.zero_tmul]; exact zero_mem _⟩
    | add u v hu hv => rw [TensorProduct.add_tmul]; exact hadd hu hv
    | single j c =>
      have hf : f ∈ Submodule.span K {v | ∃ l : List ((Fin n ⊕ (I ⊕ I)) × ℤ), (∀ x ∈ l, x.2 < 0) ∧
          v = Voa.word (commOPE K (linePar n p)) l} := Voa.span_word (commOPE K (linePar n p)) ▸ Submodule.mem_top
      induction hf using Submodule.span_induction with
      | zero => exact ⟨0, by rw [TensorProduct.tmul_zero]; exact zero_mem _⟩
      | add f f' _ _ h h' => rw [TensorProduct.tmul_add]; exact hadd h h'
      | smul a f _ h => exact h.imp fun k hk => by rw [TensorProduct.tmul_smul]; exact Submodule.smul_mem _ a hk
      | mem f hf =>
        obtain ⟨l, hl, rfl⟩ := hf
        refine ⟨wordRank r l + r' j + 1, ?_⟩
        rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, ← TensorProduct.smul_tmul']
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, l, hl, Nat.lt_succ_self _, rfl⟩)

/-- If `f ∈ F` has a rank smaller than `k`, then `m_j ⊗ f` has a rank smaller than `r' j + k`. -/
private theorem single_tmul_mem_tensorRankLT (j : J) {k : ℕ} {f : LineFree K n p}
    (hf : f ∈ rankLT (commOPE K (linePar n p)) r k) :
    Finsupp.single j 1 ⊗ₜ[K] f ∈ tensorRankLT K p r r' (r' j + k) := by
  refine (Submodule.span_le (p := (tensorRankLT K p r r' (r' j + k)).comap
    (TensorProduct.mk K (J →₀ K) (LineFree K n p) (Finsupp.single j 1)))).mpr ?_ hf
  rintro _ ⟨l, hl, h, rfl⟩
  exact Submodule.subset_span ⟨j, l, hl, by omega, rfl⟩

variable [DecidableEq I] (τ : GlRep K p J)

/-- The multiplication by a letter `g₍ₘ₎` maps `m_j ⊗ f` to `(-1)^{|g||j|} m_j ⊗ g₍ₘ₎f`. -/
theorem letterOp_single (g : Fin n ⊕ (I ⊕ I)) (m : ℤ) (j : J) (f : LineFree K n p) :
    letterOp τ g m (Finsupp.single j 1 ⊗ₜ f) =
      Parity.koszulSign K (linePar n p g) (τ.par j) • (Finsupp.single j (1 : K) ⊗ₜ[K] Voa.op _ g m f) := by
  rw [letterOp_tmul, τ.signOp_single, mul_one, TensorProduct.smul_tmul', Finsupp.smul_single, smul_eq_mul, mul_one]

/-- **The multiplication by a letter** `g₍ₘ₎`, `m < 0`, raises the rank by the rank of the letter. -/
theorem letterOp_mem_tensorRankLT (g : Fin n ⊕ (I ⊕ I)) {m : ℤ} (hm : m < 0) {k : ℕ}
    {z : (J →₀ K) ⊗[K] LineFree K n p} (hz : z ∈ tensorRankLT K p r r' k) :
    letterOp τ g m z ∈ tensorRankLT K p r r' (r g + k) := by
  refine (Submodule.span_le (p := (tensorRankLT K p r r' (r g + k)).comap (letterOp τ g m))).mpr ?_ hz
  rintro _ ⟨j, l, hl, h, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, letterOp_single]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, (g, m) :: l, List.forall_mem_cons.mpr ⟨hm, hl⟩, ?_, rfl⟩)
  rw [wordRank_cons]
  dsimp only
  omega

end Tensor

namespace Hook

open CosetBound

/-! ### The substitution of the letters and the ranks -/

section Substitution

variable {K : Type*} [Field K] [Algebra ℚ K] {I J : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}

omit [Fintype I] [Algebra ℚ K] in
/-- The parity of a letter in the two lists of free fields. -/
private theorem hookFree_par (g : Fin n ⊕ (I ⊕ I)) : (hookFree K p n).par g = linePar n p g := by
  rcases g with k | a | a <;> rfl

/-- **The ranks of the letters** `t_k`, `x_a`, `y_a`: the letter `t_k` has the rank `2k + 1`, `x_a` the rank
`2(n - 1 - q) + 1`, and `y_a` the rank `2q + 1`. These are the ranks of the hatted currents `Ê_{k,0}`, `Ê_{n-1,a}` and
`Ê_{a,0}`. -/
def lineRank (q : Fin n) (g : Fin n ⊕ (I ⊕ I)) : ℕ := (1 - 2 * freeDeg q g).toNat

variable (q : Fin n)

omit [Fintype I] in
/-- If the substitution maps the hatted current `Ê_x` to the letter `g`, then `Ê_x` and `g` have the same rank. -/
private theorem negRank_of_toFree (p : I → Parity) {x : Neg I q} {g : Fin n ⊕ (I ⊕ I)} (h : toFree x.1 = some g) :
    negRank I q x = lineRank q g := by
  have h1 := negRank_eq x
  rw [(toFree_spec (K := ℚ) p q h).2] at h1
  rw [lineRank, ← h1, Int.toNat_natCast]

omit [Fintype I] [Algebra ℚ K] in
/-- All hatted currents in the combination that belongs to a letter `g` have the parity and the rank of `g`. -/
theorem backLetter_rank (p : I → Parity) (g : Fin n ⊕ (I ⊕ I)) : ∀ y ∈ (backLetter K q g).support,
    rowParity p y.1.1 + rowParity p y.1.2 = linePar n p g ∧ negRank I q y = lineRank q g := fun y hy => by
  obtain ⟨h1, h2⟩ := backLetter_spec (K := K) p q g y hy
  have h3 := negRank_eq y
  rw [h2] at h3
  exact ⟨h1.trans (hookFree_par g), by rw [lineRank, ← h3, Int.toNat_natCast]⟩

variable (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J)

omit [Fintype I] in
/-- The operators that belong to a hatted current: the multiplication by the letter that belongs to it, or zero. -/
private theorem subst_eq (x : Neg I q) (m : ℤ) (z : LineFree K n p × (J →₀ K) ⊗[K] LineFree K n p) :
    ((lineSubst K p x.1 m z.1, tensorSubst ρ x.1 m z.2) : LineFree K n p × (J →₀ K) ⊗[K] LineFree K n p) =
      (toFree x.1).elim 0 fun g => (Voa.op _ g m z.1, letterOp (innerRep ρ) g m z.2) := by
  rcases h : toFree x.1 with _ | g
  · have h1 : lineSubst K p x.1 m = 0 := by rw [lineSubst, h]; rfl
    have h2 : tensorSubst ρ x.1 m = 0 := by rw [tensorSubst, h1]; exact TensorProduct.map_zero_right _
    rw [h1, h2]; rfl
  · have h1 : lineSubst K p x.1 m = Voa.op _ g m := by rw [lineSubst, h]; rfl
    have h2 : rowParity p x.1.1 + rowParity p x.1.2 = linePar n p g :=
      ((toFree_spec (K := K) p q h).1).trans (hookFree_par g)
    rw [tensorSubst, h1, h2]; rfl

/-- **The substitution of the combination of hatted currents that belongs to a letter** `g` is the multiplication by the
letter: `polySubst` maps `b_g₍ₘ₎s`, where `b_g` is the combination `backLetter q g`, to `g₍ₘ₎` applied to the image of
`s`. -/
theorem polySubst_backLetter (g : Fin n ⊕ (I ⊕ I)) {m : ℤ} (hm : m < 0) (s : LettersPoly q Ψ ρ) :
    polySubst q Ψ ρ (opl _ m ((backLetter K q g).mapDomain .inl) s) =
      (Voa.op _ g m (polySubst q Ψ ρ s).1, letterOp (innerRep ρ) g m (polySubst q Ψ ρ s).2) := by
  rw [opl_apply, Finsupp.linearCombination_mapDomain, Finsupp.apply_linearCombination]
  refine Eq.trans ?_ (linComb_backLetter (K := K) (M := LineFree K n p × (J →₀ K) ⊗[K] LineFree K n p) q
    (fun g => (Voa.op _ g m (polySubst q Ψ ρ s).1, letterOp (innerRep ρ) g m (polySubst q Ψ ρ s).2)) g)
  refine congrArg (fun F => Finsupp.linearCombination K F (backLetter K q g)) (funext fun x => ?_)
  change polySubst q Ψ ρ (Voa.op _ (.inl x) m s) = _
  rw [polySubst_op _ _ _ _ hm, letterSubst_inl]
  exact subst_eq q ρ x m _

variable [Finite J]

/-- **The substitution of the letters does not raise the rank.** -/
theorem polySubst_mem_rankLT {k : ℕ} {s : LettersPoly q Ψ ρ}
    (hs : s ∈ rankLT (commOPE K ((negOPE p q Ψ).extend (negRep q Ψ ρ)).par)
      (Sum.elim (negRank I q) (letterRank q ρ)) k) :
    (polySubst q Ψ ρ s).1 ∈ rankLT (commOPE K (linePar n p)) (lineRank q) k ∧
      (polySubst q Ψ ρ s).2 ∈ tensorRankLT K p (lineRank q) (letterRank q ρ) k := by
  refine (Submodule.span_le (p := ((rankLT (commOPE K (linePar n p)) (lineRank q) k).prod
    (tensorRankLT K p (lineRank q) (letterRank q ρ) k)).comap (polySubst q Ψ ρ))).mpr ?_ hs
  rintro _ ⟨l, hl, hk, rfl⟩
  clear hs
  suffices h : (polySubst q Ψ ρ (Voa.word _ l)).1 ∈ rankLT (commOPE K (linePar n p)) (lineRank q)
      (wordRank (Sum.elim (negRank I q) (letterRank q ρ)) l + 1) ∧ (polySubst q Ψ ρ (Voa.word _ l)).2 ∈
        tensorRankLT K p (lineRank q) (letterRank q ρ) (wordRank (Sum.elim (negRank I q) (letterRank q ρ)) l + 1) from
    ⟨rankLT_mono hk h.1, tensorRankLT_mono hk h.2⟩
  clear hk
  induction l with
  | nil =>
    rw [Voa.word_nil, polySubst_vac]
    exact ⟨word_mem_rankLT (l := []) (by simp) (by simp), zero_mem _⟩
  | cons x l ih =>
    obtain ⟨hx, hl'⟩ := List.forall_mem_cons.mp hl
    obtain ⟨h1, h2⟩ := ih hl'
    obtain ⟨x | j, m⟩ := x
    · rw [Voa.word_cons, polySubst_op _ _ _ _ hx, letterSubst_inl, wordRank_cons, add_assoc, subst_eq q ρ x m]
      rcases h : toFree x.1 with _ | g
      · exact ⟨zero_mem _, zero_mem _⟩
      · rw [show Sum.elim (negRank I q) (letterRank q ρ) (Sum.inl x, m).1 = lineRank q g from
          negRank_of_toFree q p h]
        exact ⟨creation_mem_rankLT g hx h1, letterOp_mem_tensorRankLT _ g hx h2⟩
    · rw [Voa.word_cons, polySubst_op _ _ _ _ hx, letterSubst_inr, wordRank_cons, add_assoc]
      split_ifs
      · exact ⟨zero_mem _, single_tmul_mem_tensorRankLT j h1⟩
      · exact ⟨zero_mem _, zero_mem _⟩

end Substitution

/-! ### The differential and the ranks -/

section Differential

variable {K : Type*} [Field K] [Algebra ℚ K] {I J : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  (q : Fin n)

omit [Fintype I] [DecidableEq I] [Algebra ℚ K] in
/-- The hatted currents in the combination that belongs to a letter are not currents of `𝔤𝔩(M|L)`. -/
theorem backLetter_kind (g : Fin n ⊕ (I ⊕ I)) : ∀ y ∈ (backLetter K q g).support, negKind q y ≠ 0 := by
  suffices h : backLetter K q g ∈ Finsupp.supported K K {y : Neg I q | negKind q y ≠ 0} from
    fun y hy => (Finsupp.mem_supported K _).mp h hy
  rcases g with i | a | a
  · exact diagSum_mem q _ _ fun m hi hj _ h => Nat.succ_ne_zero _ ((negKind_eq_zero q).mp h).1
  · exact negL_mem q _ _ fun _ h => Nat.succ_ne_zero _ ((negKind_eq_zero q).mp h).1
  · exact negL_mem q _ _ fun _ h => Nat.succ_ne_zero _ ((negKind_eq_zero q).mp h).2

omit [Fintype I] [DecidableEq I] in
/-- For every letter there is a hatted current that is mapped to it by the substitution, and this is not a current of
`𝔤𝔩(M|L)`. -/
private theorem exists_toFree (g : Fin n ⊕ (I ⊕ I)) : ∃ x : Neg I q, toFree x.1 = some g ∧ negKind q x ≠ 0 := by
  have hn : 0 < n := by have := q.2; omega
  rcases g with i | a | a
  · refine ⟨⟨(.inl i, .inl ⟨0, hn⟩), ?_⟩, ite_eq_left rfl, fun h => Nat.succ_ne_zero _ ((negKind_eq_zero q).mp h).1⟩
    change ((0 : ℕ) : ℤ) - ((i : ℕ) : ℤ) ≤ 0
    omega
  · have h1 : n - 1 < n := by omega
    refine ⟨⟨(.inl ⟨n - 1, h1⟩, .inr a), deg_last h1 a⟩, ite_eq_left (by change n - 1 + 1 = n; omega), fun h =>
      Nat.succ_ne_zero _ ((negKind_eq_zero q).mp h).1⟩
  · exact ⟨⟨(.inr a, .inl ⟨0, hn⟩), deg_first hn a⟩, ite_eq_left rfl, fun h =>
      Nat.succ_ne_zero _ ((negKind_eq_zero q).mp h).2⟩

variable (K p) in
omit [DecidableEq I] [Algebra ℚ K] in
/-- **The leading part of the differential vanishes on the combinations** `∑_m Ê_{k+m,m}`, `Ê_{n-1,a}`, `Ê_{a,0}` of
hatted currents that belong to the letters `t_k`, `x_a`, `y_a`. These are currents of the centralizer of the nilpotent
element. -/
theorem lead_backLetter (g : Fin n ⊕ (I ⊕ I)) :
    Finsupp.linearCombination K (lead K p q) (backLetter K q g) = 0 := by
  obtain ⟨x, hx, hk⟩ := exists_toFree q g
  have h1 : centralizerProj K q x = backLetter K q g := by unfold centralizerProj; rw [hx]; rfl
  have h2 := congrArg (Finsupp.linearCombination K (lead K p q)) (homotopy_lead (K := K) p q hk)
  rw [map_sub, Finsupp.linearCombination_single, one_smul, h1, Finsupp.apply_linearCombination,
    show Finsupp.linearCombination K (lead K p q) ∘ (fun a : Pos I q => ghostHomotopy K p q a.1) =
      fun a => Finsupp.single a 1 from funext fun a => lead_ghostHomotopy p q a] at h2
  have h3 : Finsupp.linearCombination K (fun a : Pos I q => Finsupp.single a (1 : K)) (lead K p q x) =
      lead K p q x := (Finsupp.linearCombination_apply _ _).trans
        ((Finset.sum_congr rfl fun y _ => Finsupp.smul_single_one y _).trans (Finsupp.sum_single _))
  rw [h3] at h2
  exact (sub_eq_self.mp h2.symm)

variable (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J)

/-- **The combination of hatted currents that belongs to a letter**, as a vector of the affine algebra of `𝔭` with
letters: `∑_m Ê_{k+m,m}` for `t_k`, `Ê_{n-1,a}` for `x_a`, and `Ê_{a,0}` for `y_a`. -/
def letterCurr (g : Fin n ⊕ (I ⊕ I)) : NegExt q Ψ ρ :=
  Finsupp.linearCombination K (Voa.gen ((negOPE p q Ψ).extend (negRep q Ψ ρ))) ((backLetter K q g).mapDomain .inl)

/-- The combination of hatted currents is an element of the affine algebra of `𝔭`. -/
theorem letterCurr_eq (g : Fin n ⊕ (I ⊕ I)) : letterCurr q Ψ ρ g =
    negIncl q Ψ ρ (Finsupp.linearCombination K (Voa.gen (negOPE p q Ψ)) (backLetter K q g)) := by
  rw [letterCurr, Finsupp.linearCombination_mapDomain]
  refine Eq.trans ?_ (Finsupp.apply_linearCombination K (negIncl q Ψ ρ).toLinearMap (Voa.gen (negOPE p q Ψ)) _).symm
  exact congrArg (fun F => Finsupp.linearCombination K F (backLetter K q g))
    (funext fun x => (extendHom_gen (negRep q Ψ ρ) x).symm)

/-- The combination of hatted currents that belongs to a letter has the parity of the letter. -/
theorem letterCurr_homog (g : Fin n ⊕ (I ⊕ I)) :
    proj (𝕜 := K) (linePar n p g) (letterCurr q Ψ ρ g) = letterCurr q Ψ ρ g := by
  rw [letterCurr, Finsupp.linearCombination_mapDomain, Finsupp.apply_linearCombination, Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply]
  refine Finsupp.sum_congr fun x hx => congrArg (_ • ·) ?_
  have h := Voa.gen_homog ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl x)
  rw [← (backLetter_rank (K := K) q p g x hx).1]
  exact h

variable [Finite J]

/-- **The ranks of the hatted currents and of the letters** are compatible with the operator products. -/
theorem negExt_isRank :
    IsRank ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (Sum.elim (negRank I q) (letterRank q ρ)) := by
  have h : IsRank (negOPE p q Ψ) (negRank I q) :=
    { lin := fun x y z hz => by
        have h1 := Finsupp.mem_support_iff.mp hz
        have h2 := deg_of_mem_support (K := K) p q (x := x.1) (y := y.1) (c := z.1) (Finsupp.mem_support_iff.mpr h1)
        have hx := negRank_eq x
        have hy := negRank_eq y
        have hz := negRank_eq z
        omega
      const := fun x y _ => Nat.add_pos_left (Nat.succ_pos _) _ }
  refine h.extend (negRep q Ψ ρ) fun x j i hi => ?_
  have h1 := letterRank_act q ρ (x := x.1) hi
  have h2 := negRank_eq x
  have h3 := x.2
  omega

/-- **The homomorphism to the algebra with ghosts preserves the ranks**: a vector has a rank smaller than `k` if and
only if this is true for its image. -/
theorem negToExtExt_mem_rankLT {k : ℕ} {v : NegExt q Ψ ρ} :
    negToExtExt q Ψ ρ v ∈
        rankLT ((extOPE p q Ψ).extend (extRep q Ψ ρ)) (Sum.elim (extRank I q) (letterRank q ρ)) k ↔
      v ∈ rankLT ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (Sum.elim (negRank I q) (letterRank q ρ)) k := by
  have e : (fun a => Sum.elim (extRank I q) (letterRank q ρ) (Sum.map .inl id a : (Neg I q ⊕ Pos I q) ⊕ J)) =
      Sum.elim (negRank I q) (letterRank q ρ) := funext fun a => by rcases a with x | j <;> rfl
  have h := (hom_injective_of_symbol (ρ := Sum.elim (extRank I q) (letterRank q ρ))
    (j := (Sum.map .inl id : Neg I q ⊕ J → (Neg I q ⊕ Pos I q) ⊕ J)) ((extOPE_isLie p q Ψ).extend (extRep q Ψ ρ))
    ((negOPE_isLie p q Ψ).extend (negRep q Ψ ρ)) (hookExactnessLetters q Ψ ρ).extend.rank
    (Sum.inl_injective.sumMap Function.injective_id) (e ▸ negExt_isRank q Ψ ρ) (by rintro (x | j) <;> rfl)
    (f := negToExtExt q Ψ ρ) fun x => by rw [negToExtExt_gen, sub_self]; exact zero_mem _).2 k v
  rwa [e] at h

/-- **The differential of the combination of hatted currents that belongs to a letter** has a lower rank than the
letter. -/
theorem extExtDiff_letterCurr (g : Fin n ⊕ (I ⊕ I)) : extExtDiff q Ψ ρ (negToExtExt q Ψ ρ (letterCurr q Ψ ρ g)) ∈
    rankLT ((extOPE p q Ψ).extend (extRep q Ψ ρ)) (Sum.elim (extRank I q) (letterRank q ρ)) (lineRank q g) := by
  -- the generators that belong to the hatted currents and to the ghosts
  let E : Neg I q → ExtExt q Ψ ρ := fun x => extendHom (extRep q Ψ ρ) (Voa.gen _ (.inl x))
  let C : Pos I q → ExtExt q Ψ ρ := fun a => extendHom (extRep q Ψ ρ) (Voa.gen _ (.inr a))
  have h1 : negToExtExt q Ψ ρ (letterCurr q Ψ ρ g) = Finsupp.linearCombination K E (backLetter K q g) := by
    rw [letterCurr_eq, negToExtExt_negIncl]
    refine (congrArg _ (Finsupp.apply_linearCombination K (negToExt p q Ψ).toLinearMap
      (Voa.gen (negOPE p q Ψ)) _)).trans ((Finsupp.apply_linearCombination K
        (extendHom (extRep q Ψ ρ)).toLinearMap _ _).trans ?_)
    exact congrArg (fun F => Finsupp.linearCombination K F (backLetter K q g))
      (funext fun x => congrArg (extendHom (extRep q Ψ ρ)) (negToExt_gen p q Ψ x))
  -- the leading part of the differential vanishes
  have h2 : Finsupp.linearCombination K (fun x => Finsupp.linearCombination K C (lead K p q x)) (backLetter K q g) =
      0 := by
    have h := Finsupp.apply_linearCombination K (Finsupp.linearCombination K C) (lead K p q) (backLetter K q g)
    rw [lead_backLetter, map_zero] at h
    exact h.symm
  have h3 : extExtDiff q Ψ ρ (Finsupp.linearCombination K E (backLetter K q g)) = Finsupp.linearCombination K
      (fun x => extExtDiff q Ψ ρ (E x) - Finsupp.linearCombination K C (lead K p q x)) (backLetter K q g) := by
    rw [Finsupp.apply_linearCombination, ← sub_zero (Finsupp.linearCombination K _ _), ← h2]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, smul_sub, Finset.sum_sub_distrib, Function.comp_apply]
  rw [h1, h3, Finsupp.linearCombination_apply]
  refine Submodule.finsuppSum_mem _ _ _ _ fun x hx => Submodule.smul_mem _ _ ?_
  have h4 := extendHom_mem_rankLT (extRep q Ψ ρ) (letterRank q ρ) (extDiff_lead p q Ψ x)
  rw [map_sub, ← extExtDiff_extendHom, show extRank I q (.inl x) = lineRank q g from
    (backLetter_rank (K := K) q p g x (Finsupp.mem_support_iff.mpr hx)).2] at h4
  have h5 : extendHom (extRep q Ψ ρ) (Finsupp.linearCombination K (fun a => Voa.gen (extOPE p q Ψ) (.inr a))
      (lead K p q x)) = Finsupp.linearCombination K C (lead K p q x) :=
    Finsupp.apply_linearCombination K (extendHom (extRep q Ψ ρ)).toLinearMap _ _
  rwa [h5] at h4

end Differential

end Hook

end W1Infinity.BRST
