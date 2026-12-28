module

public import W1Infinity.BRST.LineOperators.Spaces.HookComplexLetters

import W1Infinity.BRST.Representations.GlHighest
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Ring

/-!
# The differential on the hatted currents, the ghosts `c` and the letters

Let `ρ` be a representation of `𝔤𝔩(M+n|L)` with a finite weight basis `m_j`. In the BRST complex of the Drinfeld–Sokolov
reduction with the letters `m_j` (`ComplexExt q Ψ ρ`) the hatted currents `Ê_x`, `x ∈ 𝔭`, the ghosts `c^a`, `a ∈ 𝔪`, and
the letters generate a subalgebra without the ghosts `b_a`. This file describes it as a universal vertex superalgebra
with a differential. All statements hold for every level `Ψ`.

* `extRep`, `ExtExt q Ψ ρ`: the algebra `ExtAlgebra p q Ψ` of the hatted currents and the ghosts `c^a` with the letters
  of `ρ`. The hatted currents act on the letters by `ρ`, and the ghosts by zero.
* `extToComplexExt`: the homomorphism from `ExtExt` to `ComplexExt`. It is injective (`extToComplexExt_injective`).
* `extExtDiff`: **the differential on `ExtExt`**, the restriction of the BRST operator (`extToComplexExt_extExtDiff`).
  It is an odd derivation of all products (`extExtDiff_prod`) with the square zero (`extExtDiff_extExtDiff`). On the
  algebra without letters it is the differential `extDiff` (`extExtDiff_extendHom`), and
  `d m_j = ∑_{a ∈ 𝔪} c^a₍₋₁₎(E_a m_j)` (`extExtDiff_letterMap`). It is determined by these properties
  (`eq_extExtDiff`).
* `negToExtExt`: the homomorphism from the affine algebra of `𝔭` with letters to `ExtExt`. It is injective
  (`negToExtExt_injective`).
* `mem_closedWeyl_iff_extExtDiff`: **an element `v` of the Weyl module of `𝔭` is closed if and only if `dv = 0`.** In
  particular a vector `m` of the representation is closed if and only if `E_a m = 0` for all `a ∈ 𝔪`
  (`letterMap_mem_closedWeyl_iff`).

*Proof.* The BRST operator maps the images of the generators to the subalgebra, for the letters by the formula
`Q m_j = ∑_{a ∈ 𝔪} c^a₍₋₁₎(E_a m_j)` (`complexExtQ_letterMap`). The homomorphism `extToComplexExt` is injective by
the theorem on the elimination of generators for the algebras with letters (`EliminationData.Letters`). For this theorem
the letters need ranks. Let `d_j = ∑_r col(r) wt_j(r)`, where `wt_j` is the weight of `m_j` (`letterCol`). The matrix
unit `E_x` changes this number by `-deg x`. The rank of the letter `m_j` is `C + 2 d_j` with a constant `C`
(`letterRank`). Then `E_x` changes the rank by less than the rank of the current `E_x`, and `Q m_j` has a lower rank
than `m_j`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE CosetBound

variable {K : Type*} [Field K] [Algebra ℚ K] {I J : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  (q : Fin n) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J)

/-! ### The letters for the hatted currents and the ghosts `c` -/

/-- **The basis vectors of a representation of `𝔤𝔩(M+n|L)` as letters** for the algebra of the hatted currents and the
ghosts `c`. The hatted currents act on them by the representation, and the ghosts by zero. -/
def extRep : LetterRep (extOPE p q Ψ) J where
  par := ρ.par
  act := Sum.elim (fun x => ρ.act x.1) fun _ _ => 0
  act_par := by
    rintro (x | a) j i h
    · exact ρ.act_par x.1 j i h
    · exact absurd h (Finset.notMem_empty _)
  act_lin := by
    have e : ∀ j, (fun c => (Sum.elim (fun x : Neg I q => ρ.act x.1) (fun _ _ => 0) c : J → J →₀ K) j) =
        Sum.elim (fun x : Neg I q => ρ.act x.1 j) fun _ : Pos I q => 0 := fun j => by
      funext c; rcases c with c | c <;> rfl
    -- a combination of ghosts acts by zero
    have h : ∀ (v : Neg I q → J →₀ K) (l : Neg I q ⊕ Pos I q →₀ K), (∀ x, l (.inl x) = 0) →
        Finsupp.linearCombination K (Sum.elim v fun _ => 0) l = 0 := fun v l hl => by
      rw [Finsupp.linearCombination_apply]
      refine Finset.sum_eq_zero fun z _ => ?_
      rcases z with z | z
      · rw [hl]; exact zero_smul K _
      · exact smul_zero _
    rintro (x | a) (y | b) j
    · rw [e]
      exact (Finsupp.linearCombination_mapDomain K _ _).trans ((negRep q Ψ ρ).act_lin x y j)
    all_goals
      rw [e, h _ _ fun _ => rfl]
      simp [Finsupp.linearCombination_apply]

/-- **The algebra of the hatted currents and the ghosts `c` with the letters of `ρ`.** -/
abbrev ExtExt : Type _ := ((extOPE p q Ψ).extend (extRep q Ψ ρ)).Voa

/-- The generators of the algebra of the hatted currents and the ghosts `c` act on the letters by `ρ`, if they are
considered as elements of the complex with letters. -/
private theorem ext_letterVec (a : Neg I q ⊕ Pos I q) (j : J) (m : ℕ) : prod (𝕜 := K) (m : ℤ)
    (extendHom (complexRep q Ψ ρ) (extToComplexGen p q Ψ (Voa.gen _ a))) (letterVec (complexRep q Ψ ρ) j) =
      if m = 0 then letterMap (complexRep q Ψ ρ) ((extRep q Ψ ρ).act a j) else 0 := by
  have h : extendHom (complexRep q Ψ ρ) (extToComplexGen p q Ψ (Voa.gen _ a)) =
      complexIncl q Ψ ρ (Sum.elim (fun x : Neg I q => hat p q Ψ x.1) (hookGhosts p q Ψ).c a) :=
    congrArg (complexIncl q Ψ ρ) ((ext_hasOPE p q Ψ).lift_gen a)
  rw [h]
  rcases a with x | a
  · refine (hat_letterVec q Ψ ρ x.1 j m).trans ?_
    rcases m with _ | m
    · exact op_letterVec_zero _ _ j
    · rw [ite_eq_right (Nat.succ_ne_zero m)]; exact op_letterVec_pos _ _ j (by omega)
  · have h1 := ghosts_letterMap q Ψ ρ (.inl a) (Finsupp.single j 1) m
    rw [letterMap_single] at h1
    exact h1.trans ((ite_self _).symm.trans (congrArg (ite _ · _) (map_zero _).symm))

/-- The hatted currents `Ê_x`, `x ∈ 𝔭`, the ghosts `c` and the letters in the complex have the operator products of the
list with letters. -/
theorem extToComplexExt_hasOPE :
    HasOPE ((extOPE p q Ψ).extend (extRep q Ψ ρ)) (letterFam (complexRep q Ψ ρ) (extToComplexGen p q Ψ)) := by
  refine letterFam_hasOPE (ρ := complexRep q Ψ ρ) (ρ₁ := extRep q Ψ ρ) (f := extToComplexGen p q Ψ) rfl
    (fun a j => ext_letterVec q Ψ ρ a j 0) fun a j m hm => ?_
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
  exact (ext_letterVec q Ψ ρ a j m).trans (ite_eq_right (by omega))

/-- **The homomorphism to the complex with letters**: it maps the generators to the hatted currents and to the ghosts
`c`, and the letters to the letters. -/
def extToComplexExt : VertexAlgHom K (ExtExt q Ψ ρ) (ComplexExt q Ψ ρ) := (extToComplexExt_hasOPE q Ψ ρ).lift

/-- The homomorphism to the complex with letters is the identity on the letters. -/
theorem extToComplexExt_letterMap (v : J →₀ K) :
    extToComplexExt q Ψ ρ (letterMap (extRep q Ψ ρ) v) = letterMap (complexRep q Ψ ρ) v :=
  letterLift_letterMap (extToComplexExt_hasOPE q Ψ ρ) v

/-- The homomorphism to the complex with letters extends the homomorphism to the complex. -/
theorem extToComplexExt_extendHom (v : ExtAlgebra p q Ψ) :
    extToComplexExt q Ψ ρ (extendHom (extRep q Ψ ρ) v) = complexIncl q Ψ ρ (extToComplex p q Ψ v) :=
  letterLift_extendHom (extToComplexExt_hasOPE q Ψ ρ) v

/-- The homomorphism to the complex with letters commutes with the modes of the ghosts `c`. -/
theorem extToComplexExt_op_c (a : Pos I q) (m : ℤ) (v : ExtExt q Ψ ρ) :
    extToComplexExt q Ψ ρ (Voa.op _ (.inl (.inr a)) m v) =
      Voa.op _ (.inl (.inr (.inl a))) m (extToComplexExt q Ψ ρ v) := by
  rw [← Voa.prod_gen, ← Voa.prod_gen, VertexAlgHom.map_prod, ← extendHom_gen, extToComplexExt_extendHom,
    show extToComplex p q Ψ (Voa.gen _ (.inr a)) = (hookGhosts p q Ψ).φ (.inl a) from (ext_hasOPE p q Ψ).lift_gen _,
    complexIncl_ghost]

/-! ### The ranks of the letters -/

/-- **The number** `d_j = ∑_r col(r) wt_j(r)` for the basis vector `m_j`, where `wt_j` is its weight and the sum runs
over all rows `r`. -/
def letterCol (j : J) : ℤ := ∑ r, (col q r : ℤ) * ρ.wt j r

/-- The matrix unit `E_x` changes the number `d_j` of the basis vectors by `-deg x`, that is `E_rs` changes it by
`col r - col s`. -/
theorem letterCol_act {x : Row n I × Row n I} {i j : J} (h : i ∈ (ρ.act x j).support) :
    letterCol q ρ i = letterCol q ρ j - deg q x := by
  have : CharZero K := algebraRat.charZero K
  obtain ⟨a, b⟩ := x
  have h1 := ρ.wt_eq (Finsupp.mem_support_iff.mp h)
  unfold letterCol deg
  rw [Finset.sum_congr rfl fun r _ => by rw [h1 r, mul_sub, mul_add], Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp
  ring

section Rank

variable [Finite J]

omit [Algebra ℚ K] in
/-- There is a constant `C` such that the numbers `C + 2 d_j` are at least zero for all basis vectors `m_j`, because the
basis is finite. -/
theorem exists_letterCol_bound : ∃ C : ℤ, ∀ j, 0 ≤ C + 2 * letterCol q ρ j := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun j => -(2 * letterCol q ρ j)).bddAbove
  exact ⟨C, fun j => by have := hC ⟨j, rfl⟩; dsimp only at this; omega⟩

/-- **The rank of the letter** `m_j`: the natural number `C + 2 ∑_r col(r) wt_j(r)`, where `C` is a constant for which
all these numbers are at least zero (`exists_letterCol_bound`). -/
def letterRank (j : J) : ℕ := ((exists_letterCol_bound q ρ).choose + 2 * letterCol q ρ j).toNat

/-- The matrix unit `E_x` changes the rank of the letters by `-2 deg x`. -/
theorem letterRank_act {x : Row n I × Row n I} {i j : J} (h : i ∈ (ρ.act x j).support) :
    (letterRank q ρ i : ℤ) = letterRank q ρ j - 2 * deg q x := by
  have h1 := (exists_letterCol_bound q ρ).choose_spec
  have h2 := h1 i
  have h3 := h1 j
  have h4 := letterCol_act q ρ h
  unfold letterRank
  omega

omit [Algebra ℚ K] [Fintype I] [DecidableEq I] [Finite J] in
/-- The rank of a combination of letters. -/
private theorem letterMap_mem_rankLT {G : Type*} {D : LinearOPE K G} (τ : LetterRep D J) (r : G → ℕ) (r' : J → ℕ)
    {k : ℕ} {v : J →₀ K} (h : ∀ i ∈ v.support, r' i < k) :
    letterMap τ v ∈ rankLT (D.extend τ) (Sum.elim r r') k := by
  rw [letterMap, Finsupp.linearCombination_apply]
  exact sum_mem fun i hi => Submodule.smul_mem _ _ (word_mem_rankLT (D := D.extend τ) (ρ := Sum.elim r r')
    (l := [(Sum.inr i, -1)]) (by simp) (by simpa [wordRank] using h i hi))

/-- The rank of `c^a₍₋₁₎(E_a m_j)` is smaller than the rank of `m_j`. Here `c` is the generator that belongs to the
ghost `c^a`, and it has the rank `2 deg a - 1`. -/
theorem c_letterMap_mem_rankLT {G : Type*} {D : LinearOPE K G} (τ : LetterRep D J) (r : G → ℕ) {c : G} {a : Pos I q}
    (hc : (r c : ℤ) = 2 * deg q a.1 - 1) (j : J) : Voa.op (D.extend τ) (.inl c) (-1) (letterMap τ (ρ.act a.1 j)) ∈
      rankLT (D.extend τ) (Sum.elim r (letterRank q ρ)) (letterRank q ρ j) := by
  by_cases h0 : ρ.act a.1 j = 0
  · rw [h0, map_zero, map_zero]; exact zero_mem _
  · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr h0
    have h1 := letterRank_act q ρ hi
    have h2 := a.2
    refine rankLT_mono ?_ (creation_mem_rankLT (.inl c) (by norm_num : (-1 : ℤ) < 0)
      (letterMap_mem_rankLT τ r (letterRank q ρ) (k := letterRank q ρ i + 1) fun i' hi' => ?_))
    · change r c + (letterRank q ρ i + 1) ≤ letterRank q ρ j
      omega
    · have h3 := letterRank_act q ρ hi'
      omega

/-- **The data for the letters in the elimination of the ghosts `b_a` and of the currents `E_a`, `a ∈ 𝔪`.** The rank of
the letter `m_j` is `letterRank q ρ j`. -/
def hookLetters :
    (hookElimination p q Ψ).Letters (complexRep q Ψ ρ) (extRep q Ψ ρ) (complexExtQ q Ψ ρ) where
  hasOPE := extToComplexExt_hasOPE q Ψ ρ
  diff := isLetterDifferential_complexExtQ q Ψ ρ
  r' := letterRank q ρ
  rank := by
    rintro (x | a) j i h
    · have h1 := letterRank_act q ρ (x := x) h
      have h2 := deg_lt q x
      have h3 := q.2
      change letterRank q ρ i < (2 * (n - deg q x)).toNat + letterRank q ρ j
      omega
    · exact absurd h (Finset.notMem_empty _)
  rank₁ := by
    rintro (x | a) j i h
    · have h1 := letterRank_act q ρ (x := x.1) h
      have h2 := deg_lt q x.1
      have h3 := q.2
      change letterRank q ρ i < (2 * (n - deg q x.1)).toNat + letterRank q ρ j
      omega
    · exact absurd h (Finset.notMem_empty _)
  lower j := by
    rw [← letterMap_single, complexExtQ_letterMap]
    refine sum_mem fun a _ => ?_
    rw [ρ.op_single, one_smul]
    refine c_letterMap_mem_rankLT q ρ _ (complexRank q) (c := .inr (.inl a)) (a := a) ?_ j
    have h := a.2
    change (((2 * deg q a.1 - 1).toNat : ℕ) : ℤ) = _
    omega
  range j := by
    refine ⟨∑ a : Pos I q, Voa.op _ (.inl (.inr a)) (-1) (letterMap (extRep q Ψ ρ) (ρ.act a.1 j)), ?_⟩
    rw [← letterMap_single, complexExtQ_letterMap, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ρ.op_single, one_smul]
    exact ((extToComplexExt_op_c q Ψ ρ a (-1) _).trans (congrArg _ (extToComplexExt_letterMap q Ψ ρ _))).symm

/-- **The homomorphism to the complex with letters is injective.** -/
theorem extToComplexExt_injective : Function.Injective (extToComplexExt q Ψ ρ) := (hookLetters q Ψ ρ).hom_injective

/-! ### The differential -/

/-- **The differential** on the algebra of the hatted currents, the ghosts `c` and the letters: the restriction of the
BRST operator. -/
def extExtDiff : Module.End K (ExtExt q Ψ ρ) := (hookLetters q Ψ ρ).extend.restrict

/-- **The homomorphism to the complex with letters maps the differential to the BRST operator.** -/
theorem extToComplexExt_extExtDiff (v : ExtExt q Ψ ρ) :
    extToComplexExt q Ψ ρ (extExtDiff q Ψ ρ v) = complexExtQ q Ψ ρ (extToComplexExt q Ψ ρ v) :=
  (hookLetters q Ψ ρ).extend.apply_restrict v

/-- The differential is an odd derivation of all products that extends the differential of the algebra without letters
and preserves the Weyl module (`IsLetterDifferential`). -/
theorem isLetterDifferential_extExtDiff :
    IsLetterDifferential (extRep q Ψ ρ) (extDiff p q Ψ) (extExtDiff q Ψ ρ) :=
  (hookLetters q Ψ ρ).isLetterDifferential (extToComplexGen_extDiff p q Ψ) (extToComplexExt_extExtDiff q Ψ ρ)

/-- **The differential is an odd derivation**: `d(x₍ₘ₎v) = (dx)₍ₘ₎v + (-1)^{|x|} x₍ₘ₎dv`. -/
theorem extExtDiff_prod {r : Parity} {x : ExtExt q Ψ ρ} (hx : proj (𝕜 := K) r x = x) (m : ℤ) (v : ExtExt q Ψ ρ) :
    extExtDiff q Ψ ρ (prod (𝕜 := K) m x v) = prod (𝕜 := K) m (extExtDiff q Ψ ρ x) v +
      Parity.koszulSign K Parity.odd r • prod (𝕜 := K) m x (extExtDiff q Ψ ρ v) :=
  (isLetterDifferential_extExtDiff q Ψ ρ).deriv hx m v

/-- The square of the differential is zero. -/
theorem extExtDiff_extExtDiff (v : ExtExt q Ψ ρ) : extExtDiff q Ψ ρ (extExtDiff q Ψ ρ v) = 0 :=
  (isLetterDifferential_extExtDiff q Ψ ρ).sq v

/-- **On the algebra without letters** the differential is the differential `extDiff`. -/
theorem extExtDiff_extendHom (v : ExtAlgebra p q Ψ) :
    extExtDiff q Ψ ρ (extendHom (extRep q Ψ ρ) v) = extendHom (extRep q Ψ ρ) (extDiff p q Ψ v) :=
  (isLetterDifferential_extExtDiff q Ψ ρ).apply_extendHom v

/-- **The differential of the letters**: `d m = ∑_{a ∈ 𝔪} c^a₍₋₁₎(E_a m)`. -/
theorem extExtDiff_letterMap (v : J →₀ K) : extExtDiff q Ψ ρ (letterMap (extRep q Ψ ρ) v) =
    ∑ a : Pos I q, Voa.op _ (.inl (.inr a)) (-1) (letterMap (extRep q Ψ ρ) (ρ.op a.1 v)) :=
  extToComplexExt_injective q Ψ ρ <| by
    rw [extToComplexExt_extExtDiff, extToComplexExt_letterMap, complexExtQ_letterMap, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [extToComplexExt_op_c, extToComplexExt_letterMap]

/-- **The differential is determined by its values on the generators**: an odd derivation that has the values
`extDiff Ê_x`, `extDiff c^a` on the generators without letters and the values `∑_{a ∈ 𝔪} c^a₍₋₁₎(E_a m_j)` on the
letters is equal to `extExtDiff`. -/
theorem eq_extExtDiff {Q : Module.End K (ExtExt q Ψ ρ)}
    (hQ : IsDerivation ((extOPE p q Ψ).extend (extRep q Ψ ρ)) Parity.odd Q)
    (h₀ : ∀ a, Q (Voa.gen _ (.inl a)) = extendHom (extRep q Ψ ρ) (extDiff p q Ψ (Voa.gen _ a)))
    (h₁ : ∀ j, Q (letterVec (extRep q Ψ ρ) j) =
      ∑ a : Pos I q, Voa.op _ (.inl (.inr a)) (-1) (letterMap (extRep q Ψ ρ) (ρ.act a.1 j))) :
    Q = extExtDiff q Ψ ρ := by
  have h := (isLetterDifferential_extExtDiff q Ψ ρ).isDerivation
  have hg : ∀ x, Q (Voa.gen _ x) = extExtDiff q Ψ ρ (Voa.gen _ x) := by
    rintro (a | j)
    · rw [h₀, ← extExtDiff_extendHom, extendHom_gen]
    · have h2 := extExtDiff_letterMap q Ψ ρ (Finsupp.single j 1)
      simp only [letterMap_single, ρ.op_single, one_smul] at h2
      exact (h₁ j).trans h2.symm
  exact LinearMap.ext (Voa.linearMap_ext (hQ.vac.trans h.vac.symm) fun x m v _ hv => by rw [hQ.op, h.op, hg, hv])

end Rank

/-! ### The affine algebra of `𝔭` with letters -/

/-- The hatted currents and the letters in the algebra `ExtExt q Ψ ρ` have the operator products of the affine algebra
of `𝔭` with letters. -/
theorem negToExtExt_hasOPE :
    HasOPE ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (letterFam (extRep q Ψ ρ) (negToExt p q Ψ)) := by
  refine letterFam_hasOPE (ρ := extRep q Ψ ρ) (ρ₁ := negRep q Ψ ρ) (f := negToExt p q Ψ) rfl (fun x j => ?_)
    fun x j m hm => ?_
  · rw [negToExt_gen, extendHom_gen, Voa.prod_gen]; exact op_letterVec_zero _ _ j
  · rw [negToExt_gen, extendHom_gen, Voa.prod_gen]; exact op_letterVec_pos _ _ j hm

/-- **The homomorphism from the affine algebra of `𝔭` with letters** to the algebra of the hatted currents, the ghosts
`c` and the letters. -/
def negToExtExt : VertexAlgHom K (NegExt q Ψ ρ) (ExtExt q Ψ ρ) := (negToExtExt_hasOPE q Ψ ρ).lift

/-- The homomorphism maps the letters to the letters. -/
theorem negToExtExt_letterMap (v : J →₀ K) :
    negToExtExt q Ψ ρ (letterMap (negRep q Ψ ρ) v) = letterMap (extRep q Ψ ρ) v :=
  letterLift_letterMap (negToExtExt_hasOPE q Ψ ρ) v

/-- On the algebra without letters this is the homomorphism `negToExt`. -/
theorem negToExtExt_negIncl (v : NegAlgebra p q Ψ) :
    negToExtExt q Ψ ρ (negIncl q Ψ ρ v) = extendHom (extRep q Ψ ρ) (negToExt p q Ψ v) :=
  letterLift_extendHom (negToExtExt_hasOPE q Ψ ρ) v

/-- The homomorphism maps the generators to generators. -/
theorem negToExtExt_gen (x : Neg I q ⊕ J) :
    negToExtExt q Ψ ρ (Voa.gen _ x) = Voa.gen _ (Sum.map .inl id x : (Neg I q ⊕ Pos I q) ⊕ J) := by
  refine ((negToExtExt_hasOPE q Ψ ρ).lift_gen x).trans ?_
  rcases x with x | j
  · exact (congrArg _ (negToExt_gen p q Ψ x)).trans (extendHom_gen _ _)
  · rfl

/-- The homomorphism from the affine algebra of `𝔭` with letters is injective. -/
theorem negToExtExt_injective : Function.Injective (negToExtExt q Ψ ρ) :=
  (hom_injective_of_symbol (ρ := fun _ => 1) ((extOPE_isLie p q Ψ).extend _) ((negOPE_isLie p q Ψ).extend _)
    ⟨fun _ _ _ _ => Nat.lt_succ_self 1, fun _ _ _ => Nat.zero_lt_two⟩ (Sum.inl_injective.sumMap Function.injective_id)
    ⟨fun _ _ _ _ => Nat.lt_succ_self 1, fun _ _ _ => Nat.zero_lt_two⟩ (by rintro (x | j) <;> rfl) fun x => by
      rw [negToExtExt_gen, sub_self]
      exact zero_mem _).1

/-- The homomorphism `toComplexExt` from the affine algebra of `𝔭` with letters to the complex with letters is the
composition of `negToExtExt` and `extToComplexExt`. -/
theorem toComplexExt_eq (v : NegExt q Ψ ρ) :
    toComplexExt q Ψ ρ v = extToComplexExt q Ψ ρ (negToExtExt q Ψ ρ v) := by
  have h : toComplexExt q Ψ ρ = (extToComplexExt q Ψ ρ).comp (negToExtExt q Ψ ρ) := Voa.hom_ext fun x => by
    change _ = extToComplexExt q Ψ ρ (negToExtExt q Ψ ρ (Voa.gen _ x))
    rw [toComplexExt, HasOPE.lift_gen]
    rcases x with x | j
    · rw [← extendHom_gen]
      change _ = extToComplexExt q Ψ ρ (negToExtExt q Ψ ρ (negIncl q Ψ ρ _))
      rw [negToExtExt_negIncl, extToComplexExt_extendHom, ← toComplex_eq]
      rfl
    · have h1 := extToComplexExt_letterMap q Ψ ρ (Finsupp.single j 1)
      have h2 := negToExtExt_letterMap q Ψ ρ (Finsupp.single j 1)
      rw [letterMap_single, letterMap_single] at h1 h2
      rw [show Voa.gen _ (.inr j) = letterVec (negRep q Ψ ρ) j from rfl, h2, h1]
      rfl
  exact DFunLike.congr_fun h v

/-- **The homomorphism from the affine algebra of `𝔭` with letters to the complex with letters is injective.** -/
theorem toComplexExt_injective [Finite J] : Function.Injective (toComplexExt q Ψ ρ) := fun u v h =>
  negToExtExt_injective q Ψ ρ (extToComplexExt_injective q Ψ ρ (by rw [← toComplexExt_eq, ← toComplexExt_eq, h]))

/-- The elements of `closedWeyl`. -/
theorem mem_closedWeyl {v : NegExt q Ψ ρ} : v ∈ closedWeyl q Ψ ρ ↔
    v ∈ weyl (negRep q Ψ ρ) ∧ complexExtQ q Ψ ρ (toComplexExt q Ψ ρ v) = 0 := Iff.rfl

/-- **The closed vectors of the Weyl module of `𝔭`** are the elements `v` of the Weyl module with `dv = 0`, where `d` is
the differential on the algebra of the hatted currents, the ghosts `c` and the letters. -/
theorem mem_closedWeyl_iff_extExtDiff [Finite J] {v : NegExt q Ψ ρ} : v ∈ closedWeyl q Ψ ρ ↔
    v ∈ weyl (negRep q Ψ ρ) ∧ extExtDiff q Ψ ρ (negToExtExt q Ψ ρ v) = 0 := by
  rw [mem_closedWeyl, toComplexExt_eq, ← extToComplexExt_extExtDiff,
    map_eq_zero_iff _ (extToComplexExt_injective q Ψ ρ)]

/-- **Closed vectors in the representation**: a vector `m` of the representation, considered as an element of the Weyl
module of `𝔭`, is closed if and only if `E_a m = 0` for all `a ∈ 𝔪`. -/
theorem letterMap_mem_closedWeyl_iff {v : J →₀ K} :
    letterMap (negRep q Ψ ρ) v ∈ closedWeyl q Ψ ρ ↔ ∀ a : Pos I q, ρ.op a.1 v = 0 := by
  rw [mem_closedWeyl, toComplexExt_letterMap, complexExtQ_letterMap_eq_zero_iff]
  exact and_iff_right (letterMap_mem_weyl _ v)

end W1Infinity.BRST.Hook
