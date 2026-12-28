module

public import W1Infinity.BRST.Hook.HookHomotopy
public import W1Infinity.BRST.LineOperators.Spaces.HookDifferential
public import W1Infinity.BRST.LineOperators.LeadingTerms.RelabelGenerators

/-!
# The leading part of the differential with letters

Let `ρ` be a representation of `𝔤𝔩(M+n|L)` with a finite weight basis `m_j`. The affine algebra of `𝔭` with the letters
`m_j` is contained in the algebra of the hatted currents, the ghosts `c` and the letters, with the differential
`extExtDiff`. This file shows that one can apply the theorem on the leading parts of closed vectors (`ClosedLeading`) to
it. Without letters this is done in `Hook/HookHomotopy`.

* `lettersKind`, `letters_blocks`: the blocks of the generators. The block `0` consists of the currents of `𝔤𝔩(M|L)`,
  the other blocks of hatted currents are those of `Hook/HookBlocks`, and the letters form one more block, which comes
  last.
* `lettersOPE`: the operator products of the hatted currents, the letters and the ghosts, in this order. Up to the order
  of the generators this is the list of the algebra `ExtExt q Ψ ρ` (`isReindexing_lettersOPE`), so the two algebras are
  isomorphic (`lettersHom`, `lettersInv`). `lettersDiff` is the differential for these generators.
* `lettersProj`: the projection `π` of the generators. On the hatted currents it is the projection `centralizerProj` to
  the currents of the centralizer of the nilpotent element, and it is the identity on the letters.
* `letters_leadingData`: **all assumptions of the theorem on the leading parts of closed vectors are satisfied.**

*Proof.* The differential of a letter is `∑_a c^a₍₋₁₎(E_a m_j)`, and this has a lower rank than `m_j`. So the leading
part of the differential is zero on the letters, and the homotopy formula `κδ = 1 - π` holds on them with `π m_j = m_j`.
For the hatted currents and the ghosts everything follows from the case without letters.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE CosetBound

variable {K : Type*} [Field K] [Algebra ℚ K] {I J : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  (q : Fin n) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J)

/-! ### The names of the generators -/

variable (I J) in
/-- The bijection between the two lists of generators: the hatted currents, the letters and the ghosts, and the hatted
currents, the ghosts and the letters. -/
def ghostsLast : (Neg I q ⊕ J) ⊕ Pos I q ≃ (Neg I q ⊕ Pos I q) ⊕ J where
  toFun := Sum.elim (Sum.map .inl id) fun a => .inl (.inr a)
  invFun := Sum.elim (Sum.map .inl id) fun j => .inl (.inr j)
  left_inv := by rintro ((x | j) | a) <;> rfl
  right_inv := by rintro ((x | a) | j) <;> rfl

/-- **The operator products of the hatted currents, the letters and the ghosts**, in this order. -/
abbrev lettersOPE : LinearOPE K ((Neg I q ⊕ J) ⊕ Pos I q) :=
  relabel (ghostsLast I J q) ((extOPE p q Ψ).extend (extRep q Ψ ρ))

omit [Algebra ℚ K] in
/-- Up to the order of the generators this is the list of the algebra `ExtExt q Ψ ρ`. -/
theorem isReindexing_lettersOPE :
    IsReindexing (lettersOPE q Ψ ρ) ((extOPE p q Ψ).extend (extRep q Ψ ρ)) (ghostsLast I J q) :=
  isReindexing_relabel _ _

/-- The isomorphism from the algebra with the generators in the order hatted currents, letters, ghosts to
`ExtExt q Ψ ρ`. -/
abbrev lettersHom : VertexAlgHom K (lettersOPE q Ψ ρ).Voa (ExtExt q Ψ ρ) := (isReindexing_lettersOPE q Ψ ρ).hom

/-- The inverse of the isomorphism `lettersHom`. -/
abbrev lettersInv : VertexAlgHom K (ExtExt q Ψ ρ) (lettersOPE q Ψ ρ).Voa := (isReindexing_lettersOPE q Ψ ρ).symm.hom

/-! ### The blocks -/

section Blocks

omit [Fintype I] [DecidableEq I] in
/-- The numbers of the rows are at most `n`. -/
private theorem rowCode_le (r : Row n I) : rowCode r ≤ n := by
  rcases r with i | a
  · exact i.2
  · exact Nat.zero_le _

omit [Fintype I] [DecidableEq I] in
/-- The numbers of the blocks of the hatted currents are smaller than `(n + 1)²`. -/
theorem negKind_lt (x : Neg I q) : negKind q x < (n + 1) ^ 2 := by
  refine (Nat.pair_lt_max_add_one_sq _ _).trans_le ?_
  exact Nat.pow_le_pow_left (Nat.succ_le_succ (max_le (rowCode_le _) (rowCode_le _))) 2

/-- **The numbers of the blocks** of the hatted currents and of the letters: the hatted currents have the numbers
`negKind`, and the letters form the last block, with the number `(n + 1)²`. -/
def lettersKind : Neg I q ⊕ J → ℕ := Sum.elim (negKind q) fun _ => (n + 1) ^ 2

/-- The numbers of the blocks for the hatted currents, the letters and the ghosts: twice the number `lettersKind` for
the hatted currents and the letters. The ghosts form the block `1`. -/
def lettersExtKind : (Neg I q ⊕ J) ⊕ Pos I q → ℕ := Sum.elim (fun x => 2 * lettersKind q x) fun _ => 1

omit [Fintype I] [DecidableEq I] in
/-- A generator of the block `0` is not a letter: it is a hatted current of the block `0`, that is a current of
`𝔤𝔩(M|L)`. -/
theorem lettersKind_eq_zero {x : Neg I q ⊕ J} (h : lettersKind q x = 0) :
    ∃ y : Neg I q, x = .inl y ∧ negKind q y = 0 := by
  rcases x with y | j
  · exact ⟨y, rfl, h⟩
  · exact absurd h (pow_pos (Nat.succ_pos n) 2).ne'

omit [Algebra ℚ K] in
/-- **The blocks of the hatted currents and of the letters**: the brackets with the currents of `𝔤𝔩(M|L)` preserve the
blocks, and the brackets between two generators of one of the other blocks are multiples of the vacuum. -/
theorem letters_blocks : Blocks ((negOPE p q Ψ).extend (negRep q Ψ ρ))
    (commOPE K ((negOPE p q Ψ).extend (negRep q Ψ ρ)).par) (lettersKind q) id where
  bracket a b ha c hc := by
    obtain ⟨x, rfl, hx⟩ := lettersKind_eq_zero q ha
    rcases of_mem_support_extend_lin _ hc with ⟨x', y, h, rfl, z, hz, rfl⟩ | ⟨x', j, h, i, -, rfl⟩
    · obtain rfl := Sum.inl_injective h
      exact (negOPE_blocks p q Ψ).bracket x y hx z hz
    · rcases h with ⟨-, rfl⟩ | ⟨h, -⟩
      · rfl
      · exact absurd h Sum.inl_ne_inr
  abelian a b hab ha := by
    rcases a with x | j <;> rcases b with y | j'
    · exact (congrArg (Finsupp.mapDomain _) ((negOPE_blocks p q Ψ).abelian x y hab ha)).trans Finsupp.mapDomain_zero
    · exact absurd hab (negKind_lt q x).ne
    · exact absurd hab (negKind_lt q y).ne'
    · rfl
  free _ _ := rfl
  par _ _ := rfl
  neg _ h _ := h
  inj := Function.injective_id.injOn

omit [Algebra ℚ K] in
/-- **The blocks of the hatted currents, the letters and the ghosts** have the same properties. -/
theorem lettersOPE_blocks : Blocks (lettersOPE q Ψ ρ) (commOPE K (lettersOPE q Ψ ρ).par) (lettersExtKind q) id where
  bracket a b ha c hc := by
    have hc' := (isReindexing_lettersOPE q Ψ ρ).mem_support hc
    -- the first generator is a current of `𝔤𝔩(M|L)`
    rcases a with a | a
    · have h0 : lettersKind q a = 0 := by
        have h : 2 * lettersKind q a = 0 := ha
        omega
      obtain ⟨x, rfl, hx⟩ := lettersKind_eq_zero q h0
      rcases of_mem_support_extend_lin _ hc' with ⟨x', y, h, h', z, hz, h''⟩ | ⟨x', j, h, i, -, h''⟩
      · obtain rfl : Sum.inl x = x' := Sum.inl_injective h
        have h1 := (extOPE_blocks p q Ψ).bracket (.inl x) y (by change 2 * negKind q x = 0; rw [hx]) z hz
        obtain rfl := (Equiv.eq_symm_apply _).mpr h'
        obtain rfl := (Equiv.eq_symm_apply _).mpr h''
        rcases y with y | y <;> rcases z with z | z <;> exact h1
      · obtain rfl := (Equiv.eq_symm_apply _).mpr h''
        rcases h with ⟨-, h⟩ | ⟨h, -⟩
        · obtain rfl := (Equiv.eq_symm_apply _).mpr h; rfl
        · exact absurd h Sum.inl_ne_inr
    · exact absurd ha one_ne_zero
  abelian a b hab ha := by
    have h0 : ∀ l : (Neg I q ⊕ Pos I q) ⊕ J →₀ K, l = 0 → l.mapDomain (ghostsLast I J q).symm = 0 := fun l h => by
      rw [h, Finsupp.mapDomain_zero]
    let i₀ : Neg I q ⊕ Pos I q → (Neg I q ⊕ Pos I q) ⊕ J := .inl
    refine h0 _ ?_
    rcases a with (x | j) | a <;> rcases b with (y | j') | b
    · exact (congrArg (Finsupp.mapDomain i₀) ((extOPE_blocks p q Ψ).abelian (.inl x) (.inl y) hab ha)).trans
        Finsupp.mapDomain_zero
    · have h1 := negKind_lt q x
      have h2 : 2 * negKind q x = 2 * (n + 1) ^ 2 := hab
      omega
    · exact (congrArg (Finsupp.mapDomain i₀) ((extOPE_blocks p q Ψ).abelian (.inl x) (.inr b) hab ha)).trans
        Finsupp.mapDomain_zero
    · have h1 := negKind_lt q y
      have h2 : 2 * (n + 1) ^ 2 = 2 * negKind q y := hab
      omega
    · rfl
    · have h2 : 2 * (n + 1) ^ 2 = 1 := hab
      omega
    · exact (congrArg (Finsupp.mapDomain i₀) ((extOPE_blocks p q Ψ).abelian (.inr a) (.inl y) hab ha)).trans
        Finsupp.mapDomain_zero
    · have h2 : 1 = 2 * (n + 1) ^ 2 := hab
      omega
    · exact (congrArg (Finsupp.mapDomain i₀) ((extOPE_blocks p q Ψ).abelian (.inr a) (.inr b) hab ha)).trans
        Finsupp.mapDomain_zero
  free _ _ := rfl
  par _ _ := rfl
  neg _ h _ := h
  inj := Function.injective_id.injOn

end Blocks

/-! ### The differential and the homotopy -/

section Leading

variable [Finite J]

/-- **The differential** `d` on the algebra with the generators in the order hatted currents, letters, ghosts. It
corresponds to the differential `extExtDiff` of `ExtExt q Ψ ρ`. -/
def lettersDiff : Module.End K (lettersOPE q Ψ ρ).Voa :=
  (lettersInv q Ψ ρ).toLinearMap ∘ₗ extExtDiff q Ψ ρ ∘ₗ (lettersHom q Ψ ρ).toLinearMap

/-- The value of the differential. -/
theorem lettersDiff_apply (v : (lettersOPE q Ψ ρ).Voa) :
    lettersDiff q Ψ ρ v = lettersInv q Ψ ρ (extExtDiff q Ψ ρ (lettersHom q Ψ ρ v)) := rfl

/-- The differential of a generator. -/
theorem lettersDiff_gen (a : (Neg I q ⊕ J) ⊕ Pos I q) : lettersDiff q Ψ ρ (Voa.gen _ a) =
    lettersInv q Ψ ρ (extExtDiff q Ψ ρ (Voa.gen _ (ghostsLast I J q a))) := by
  rw [lettersDiff_apply, IsReindexing.hom_gen]

variable (p) in
/-- The leading part `δ` of the differential on the hatted currents and on the letters: it is `lead` on the hatted
currents, and zero on the letters. -/
def lettersLead : Neg I q ⊕ J → Pos I q →₀ K := Sum.elim (lead K p q) fun _ => 0

variable (J p) in
/-- The homotopy `κ` on the ghosts, with values in the combinations of the hatted currents (`ghostHomotopy`). -/
def lettersHomotopy (a : Pos I q) : Neg I q ⊕ J →₀ K := (ghostHomotopy K p q a.1).mapDomain .inl

variable (K I J) in
/-- **The projection** `π` of the generators: on the hatted currents it is the projection `centralizerProj` to the
currents of the centralizer of the nilpotent element, without those of `𝔤𝔩(M|L)`, and on the letters it is the
identity. -/
def lettersProj : Neg I q ⊕ J → Neg I q ⊕ J →₀ K :=
  Sum.elim (fun x => (centralizerProj K q x).mapDomain .inl) fun j => Finsupp.single (.inr j) 1

/-- The ranks of the hatted currents, of the letters and of the ghosts: `extRank` for the hatted currents and the
ghosts, and `letterRank` for the letters. -/
def lettersExtRank : (Neg I q ⊕ J) ⊕ Pos I q → ℕ := fun a =>
  Sum.elim (extRank I q) (letterRank q ρ) (ghostsLast I J q a)

omit [Fintype I] [DecidableEq I] [Algebra ℚ K] [Finite J] in
/-- An element of the support of a combination of hatted currents. -/
private theorem of_mem_mapDomain_inl {l : Neg I q →₀ K} {y : Neg I q ⊕ J} (h : y ∈ (l.mapDomain .inl).support) :
    ∃ z ∈ l.support, y = .inl z := by
  classical
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h)
  exact ⟨z, hz, rfl⟩

/-- The isomorphism with the algebra `ExtExt q Ψ ρ` preserves the rank. -/
private theorem lettersInv_mem_rankLT {k : ℕ} {v : ExtExt q Ψ ρ}
    (hv : v ∈ rankLT ((extOPE p q Ψ).extend (extRep q Ψ ρ)) (Sum.elim (extRank I q) (letterRank q ρ)) k) :
    lettersInv q Ψ ρ v ∈ rankLT (lettersOPE q Ψ ρ) (lettersExtRank q ρ) k :=
  (isReindexing_lettersOPE q Ψ ρ).hom_mem_rankLT_iff.mp (by rwa [IsReindexing.hom_symm_hom])

/-- The homomorphism from the algebra without letters does not raise the rank. -/
private theorem lettersInv_extendHom_mem {k : ℕ} {v : ExtAlgebra p q Ψ}
    (hv : v ∈ rankLT (extOPE p q Ψ) (extRank I q) k) :
    lettersInv q Ψ ρ (extendHom (extRep q Ψ ρ) v) ∈ rankLT (lettersOPE q Ψ ρ) (lettersExtRank q ρ) k :=
  lettersInv_mem_rankLT q Ψ ρ (extendHom_mem_rankLT _ (letterRank q ρ) hv)

/-- The differential of a letter has a lower rank than the letter. -/
private theorem lettersDiff_letter (j : J) : lettersDiff q Ψ ρ (Voa.gen _ (.inl (.inr j))) ∈
    rankLT (lettersOPE q Ψ ρ) (lettersExtRank q ρ) (letterRank q ρ j) := by
  rw [lettersDiff_gen]
  refine lettersInv_mem_rankLT q Ψ ρ ?_
  change extExtDiff q Ψ ρ (letterVec (extRep q Ψ ρ) j) ∈ _
  rw [← letterMap_single, extExtDiff_letterMap]
  refine sum_mem fun a _ => ?_
  rw [ρ.op_single, one_smul]
  exact c_letterMap_mem_rankLT q ρ (extRep q Ψ ρ) (extRank I q) (extRank_inr q a) j

/-- The leading part of the differential of a hatted current. -/
private theorem lettersDiff_lead {x : Neg I q} (hx : negKind q x ≠ 0) :
    lettersDiff q Ψ ρ (Voa.gen _ (.inl (.inl x))) -
      Finsupp.linearCombination K (fun a => Voa.gen (lettersOPE q Ψ ρ) (.inr a)) (lead K p q x) ∈
        rankLT (lettersOPE q Ψ ρ) (lettersExtRank q ρ) (extRank I q (.inl x)) := by
  have h1 := lettersInv_extendHom_mem q Ψ ρ ((hook_leadingData p q Ψ).d_lead x hx)
  rw [map_sub, map_sub, ← extExtDiff_extendHom, extendHom_gen] at h1
  rw [lettersDiff_gen]
  have h2 : lettersInv q Ψ ρ (extendHom (extRep q Ψ ρ)
      (Finsupp.linearCombination K (fun a => Voa.gen (extOPE p q Ψ) (.inr a)) (lead K p q x))) =
        Finsupp.linearCombination K (fun a => Voa.gen (lettersOPE q Ψ ρ) (.inr a)) (lead K p q x) := by
    rw [map_linComb (extendHom (extRep q Ψ ρ)), map_linComb (lettersInv q Ψ ρ)]
    refine congrArg (fun F => Finsupp.linearCombination K F (lead K p q x)) (funext fun a => ?_)
    rw [extendHom_gen, IsReindexing.hom_gen]
    rfl
  rwa [h2] at h1

omit [Fintype I] [DecidableEq I] [Algebra ℚ K] [Finite J] in
/-- The projection is an idempotent. -/
private theorem lettersProj_lettersProj (x : Neg I q ⊕ J) :
    Finsupp.linearCombination K (lettersProj K I J q) (lettersProj K I J q x) = lettersProj K I J q x := by
  rcases x with x | j
  · have h1 := congrArg (Finsupp.lmapDomain K K (Sum.inl : Neg I q → Neg I q ⊕ J)) (centralizerProj_proj (K := K) q x)
    rw [map_linComb (Finsupp.lmapDomain K K (Sum.inl : Neg I q → Neg I q ⊕ J))] at h1
    change Finsupp.linearCombination K (lettersProj K I J q) ((centralizerProj K q x).mapDomain .inl) = _
    rw [Finsupp.linearCombination_mapDomain]
    exact h1
  · exact (Finsupp.linearCombination_single K _ _).trans (one_smul K _)

variable (p) in
omit [DecidableEq I] [Algebra ℚ K] [Finite J] in
/-- **The homotopy formula** for the hatted currents that do not belong to `𝔤𝔩(M|L)`, and for the letters. -/
private theorem lettersHomotopy_lead {x : Neg I q ⊕ J} (hx : lettersKind q x ≠ 0) :
    Finsupp.linearCombination K (lettersHomotopy (K := K) J p q) (lettersLead p q x) =
      Finsupp.single x 1 - lettersProj K I J q x := by
  rcases x with x | j
  · have h1 := congrArg (Finsupp.lmapDomain K K (Sum.inl : Neg I q → Neg I q ⊕ J))
      (homotopy_lead (K := K) p q (x := x) hx)
    rw [map_linComb (Finsupp.lmapDomain K K (Sum.inl : Neg I q → Neg I q ⊕ J)), map_sub, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single] at h1
    exact h1
  · exact (map_zero _).trans (sub_self _).symm

/-- **The hypotheses of the theorem on the leading parts of closed vectors** hold for the affine algebra of `𝔭` with
finitely many letters. On these the leading part of the differential is zero, and the projection is the identity. -/
theorem letters_leadingData : LeadingData ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (lettersOPE q Ψ ρ) (lettersKind q)
    (lettersExtKind q) (lettersExtRank q ρ) (lettersDiff q Ψ ρ) (lettersLead p q) (lettersHomotopy J p q)
    (lettersProj K I J q) := by
  have h0 := hook_leadingData p q Ψ
  have hd := (isLetterDifferential_extExtDiff q Ψ ρ).isDerivation
  refine
    { par := by rintro (x | j) <;> rfl
      lie := (isReindexing_lettersOPE q Ψ ρ).isLie ((extOPE_isLie p q Ψ).extend _)
      rank := ?_
      blocks := lettersOPE_blocks q Ψ ρ
      kind_zero := fun x h => congrArg (2 * ·) h
      kind_ne := fun x h => mul_ne_zero two_ne_zero h
      kind_le := fun x y h => Nat.mul_le_mul_left 2 h
      kind_ghost := fun _ => one_ne_zero
      d_vac := ?_
      d_op := fun a m v => ?_
      d_rank := ?_
      d_zero := fun x hx => ?_
      d_lead := ?_
      δ_rank := ?_
      κ_par := fun a x hx => ?_
      κ_rank := fun a x hx => ?_
      π_par := ?_
      π_rank := ?_
      π_proj := ?_
      κδ := ?_ }
  · -- the ranks are compatible with the operator products
    refine (isReindexing_lettersOPE q Ψ ρ).isRank
      ((extOPE_isRank p q Ψ).extend (extRep q Ψ ρ) (r' := letterRank q ρ) ?_)
    rintro (x | a) j i hi
    · have h1 := letterRank_act q ρ (x := x.1) hi
      have h2 := extRank_inl q x
      omega
    · exact absurd hi (Finset.notMem_empty _)
  · -- the differential is an odd derivation
    rw [lettersDiff_apply, ← Voa.vac_eq, VertexAlgHom.map_vac]
    exact (congrArg _ hd.vac).trans (map_zero _)
  · rw [lettersDiff_apply, IsReindexing.hom_op, hd.op, map_add, map_smul, IsReindexing.hom_op,
      Equiv.symm_apply_apply, ← lettersDiff_apply, VertexAlgHom.map_prod, IsReindexing.symm_hom_hom, ← lettersDiff_gen]
    rfl
  · -- the differential does not raise the rank
    rintro ((x | j) | a)
    · rw [lettersDiff_gen]
      change lettersInv q Ψ ρ (extExtDiff q Ψ ρ (Voa.gen _ (.inl (.inl x)))) ∈ _
      rw [← extendHom_gen, extExtDiff_extendHom]
      exact lettersInv_extendHom_mem q Ψ ρ (h0.d_rank (.inl x))
    · exact rankLT_mono (Nat.le_succ _) (lettersDiff_letter q Ψ ρ j)
    · rw [lettersDiff_gen]
      change lettersInv q Ψ ρ (extExtDiff q Ψ ρ (Voa.gen _ (.inl (.inr a)))) ∈ _
      rw [← extendHom_gen, extExtDiff_extendHom]
      exact lettersInv_extendHom_mem q Ψ ρ (h0.d_rank (.inr a))
  · -- the currents of `𝔤𝔩(M|L)` are closed
    obtain ⟨y, rfl, hy⟩ := lettersKind_eq_zero q hx
    rw [lettersDiff_gen]
    change lettersInv q Ψ ρ (extExtDiff q Ψ ρ (Voa.gen _ (.inl (.inl y)))) = 0
    rw [← extendHom_gen, extExtDiff_extendHom, h0.d_zero y hy, map_zero, map_zero]
  · -- the leading part of the differential
    rintro (x | j) hx
    · exact lettersDiff_lead q Ψ ρ hx
    · change _ - Finsupp.linearCombination K _ (0 : Pos I q →₀ K) ∈ _
      rw [map_zero, sub_zero]
      exact lettersDiff_letter q Ψ ρ j
  · -- the leading part preserves the rank
    rintro (x | j) a ha
    · exact h0.δ_rank x a ha
    · exact absurd ha (Finset.notMem_empty _)
  · -- the homotopy is odd and preserves the rank
    obtain ⟨z, hz, rfl⟩ := of_mem_mapDomain_inl q hx
    exact h0.κ_par a z hz
  · obtain ⟨z, hz, rfl⟩ := of_mem_mapDomain_inl q hx
    exact h0.κ_rank a z hz
  · -- the projection preserves the parity and the rank
    rintro (x | j) y hy
    · obtain ⟨z, hz, rfl⟩ := of_mem_mapDomain_inl q hy
      exact h0.π_par x z hz
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hy)]
  · rintro (x | j) y hy
    · obtain ⟨z, hz, rfl⟩ := of_mem_mapDomain_inl q hy
      exact h0.π_rank x z hz
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hy)]
  · -- `π² = π` and `κδ = 1 - π`
    exact lettersProj_lettersProj q
  · exact fun x hx => lettersHomotopy_lead p q hx

end Leading

end W1Infinity.BRST.Hook
