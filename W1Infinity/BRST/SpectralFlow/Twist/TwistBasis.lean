module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistEnergy

/-!
# The basis of the module with the twist, and its finite pieces

Let `Ψ` be irrational, `q = 0`, `g` a flow with `IsFlowShape q g`, `α = g q`, and `ρ` finite dimensional. By
the freeness of the closed vectors (`exists_closedFlow_basis_eigen`) in an order in which the inverted letters
`e_{u,m} = Ê_{u,r₀}(-m)`, `u` even, `1 ≤ m ≤ α`, come first (`exists_twistOrder`), the reduction `A` is free over the
polynomial algebra `K[e]` on the classes `[b · v_ω]`, `b` a word in PBW order in the other letters of `𝔟`. The twist of
a free module has the basis of the negative powers (`twistTowerBasis`), so `T(A)` has the basis

    e^{-K} · [b · v_ω],     K ∈ ℤ^r, K ≥ 1,

with `E(e^{-K} x) = E(x) + ∑_j K_j (α - m_j)` and `C(e^{-K} x) = C(x) - |K|`.

* `twistVector`: the vector `[e^{-K} x]` of `T(A)` for a closed vector `x`.
* `exists_twistOrder`: an order of the letters in which the letters of the twist come first, in the order of the list
  `twistData`; for it the words in PBW order in the letters of `𝔟` are the words `e^k b`.
* `exists_flowBasis_towerPow`: **`A` is free over `K[e]`** on joint eigenvectors of the energy and the charge, with
  bounds for the eigenvalues.
* `exists_twistBasis_eigen`: the basis of `T(A)` of joint eigenvectors, with the bound and the finiteness.
* `exists_twistFlowBasis`: **`T(A)` has a basis of joint eigenvectors of `E_T` and `C_T`** with integral eigenvalues,
  the vectors `e^{-K} [b · v_ω]`.
* `finiteDimensional_twistJointEigen`: **finiteness**: every joint eigenspace of `(E_T, C_T)` is finite
  dimensional.
* `exists_twistJointEigen_eq_bot`: **the bound**: there is a number `E₀` with `T(A)_{E,c} = 0` for
  `E < c + E₀`.

*Proof.* The operators `e_j` of the twist on `A` are the classes of the operators of the letters `Ê_{u,r₀}(-m)` on the
closed vectors (`towerE_closedFlowClass`, `towerPow_closedFlowClass`), and they commute (`commute_act_reductionRoot`).
The basis of the tower (`twistTowerBasis`) of the free module `A` consists of joint eigenvectors: `towerOp_towerDiv` for
the energy, and for the charge, a mode, which is its own extension along the tower. On the classes `[b · v_ω]` the
energy `E` and the charge `C` are the sums of the values on the letters of `b`, of the word `s` of `ω = (s, j)` and of
the letter `m_j`, plus the constant `α ∑_a (-1)^{|a|}` for the charge (`act_reductionCharge_closedFlowClass`). For every
creation letter `E - C ≥ -α` and `2E - C ≥ 1 - 2α`, and `E - C ≥ 0`, `2E - C ≥ 1` unless the letter is `Ê_{u,r₀}(-k)`
with `k ≤ α` (`letter_bounds`); in the words `b` these letters are odd, since the even ones are letters of the twist, so
they occur at most once (`exists_card_smallRoots`). The exponents add `∑_j K_j (P_j + 1) ≥ 0` to `E - C` and
`∑_j K_j (2P_j + 1)` to `2E - C`, where `P_j = α - m_j ≥ 0`. So `E - C` is bounded below, and for given `(E, C)` the
value of `2E - C` bounds the exponents, the number of the letters and their modes (`finite_letters`): finitely many
basis vectors have given eigenvalues, and every joint eigenspace lies in their span.
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

variable {K : Type u} [Field K] [Algebra ℚ K] {I J : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {q : Fin n} (hq : (q : ℕ) = 0) (Ψ : K) {g : Fin n → ℕ} (ρ : GlRep K (rowParity (n := n) p) J) [Finite J]
  (hg : IsFlowShape q g)

/-- **The vector `[e^{-K} x]` of `T(A)`** for a closed vector `x`: the vector of the tower with the denominators
`e_j^{K_j}` for the class `[x]`. -/
def twistVector (k : Fin (twistData p q Ψ hq g).length → ℕ) (x : closedFlow q g Ψ ρ) :
    (twistFlowModule q hq Ψ g ρ).carrier :=
  ModeLocalization.towerDiv (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) k (closedFlowClass q g Ψ ρ x)

/-! ### The letters of the twist -/

section Letters

variable (p q g) in
/-- **The pairs of the twist data**: the even indices `u ∈ I` and the numbers `1 ≤ m ≤ g q`, in the order of the list
`twistData`. -/
def twistPairs : List ({u : I // p u = Parity.even} × ℕ) :=
  (evenIndices p).flatMap fun u => (List.range (g q)).map fun i => (u, i + 1)

/-- The list of the twist data is the list of the data of the pairs. -/
theorem twistData_eq :
    twistData p q Ψ hq g = (twistPairs p q g).map fun um => rootDatum p q Ψ hq g um.1 um.2 := by
  rw [twistData, twistPairs, List.map_flatMap]
  congr 1
  funext u
  rw [List.map_map]
  rfl

/-- The numbers of the pairs and of the twist data agree. -/
theorem length_twistPairs : (twistPairs p q g).length = (twistData p q Ψ hq g).length := by
  rw [twistData_eq, List.length_map]

omit [DecidableEq I] in
/-- The pairs `(u, m)` of the twist data have `1 ≤ m ≤ g q`. -/
theorem mem_twistPairs {um : {u : I // p u = Parity.even} × ℕ} :
    um ∈ twistPairs p q g ↔ 1 ≤ um.2 ∧ um.2 ≤ g q := by
  obtain ⟨u, m⟩ := um
  simp only [twistPairs, evenIndices, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and, List.mem_map,
    List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨_, i, hi, rfl, rfl⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨u, m - 1, by omega, rfl, by omega⟩

omit [DecidableEq I] in
/-- The pairs of the twist data are pairwise different. -/
theorem nodup_twistPairs : (twistPairs p q g).Nodup := by
  rw [twistPairs, List.nodup_flatMap]
  refine ⟨fun u _ => List.nodup_range.map fun i i' h => by simpa using h, ?_⟩
  refine (Finset.nodup_toList _).imp fun {a b} hab => List.disjoint_left.mpr fun {x} hx hx' => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  obtain ⟨i', -, hi'⟩ := List.mem_map.mp hx'
  exact hab (congrArg Prod.fst hi').symm

/-- **The pair of the twist datum at a position** of the list. -/
def twistPair (j : Fin (twistData p q Ψ hq g).length) : {u : I // p u = Parity.even} × ℕ :=
  (twistPairs p q g).get (j.cast (length_twistPairs hq Ψ).symm)

/-- The twist datum at a position is the datum of its pair. -/
theorem twistData_get (j : Fin (twistData p q Ψ hq g).length) :
    (twistData p q Ψ hq g).get j = rootDatum p q Ψ hq g (twistPair hq Ψ j).1 (twistPair hq Ψ j).2 := by
  simp only [twistPair, List.get_eq_getElem, Fin.val_cast]
  rw [List.getElem_of_eq (twistData_eq hq Ψ), List.getElem_map]

/-- The pair of a twist datum has `1 ≤ m ≤ g q`. -/
theorem twistPair_bounds (j : Fin (twistData p q Ψ hq g).length) :
    1 ≤ (twistPair hq Ψ j).2 ∧ (twistPair hq Ψ j).2 ≤ g q :=
  mem_twistPairs.mp (List.get_mem _ _)

/-- **The letter of the twist datum at a position**: `Ê_{u,r₀}(-m)` for its pair `(u, m)`. -/
def twistLetter (j : Fin (twistData p q Ψ hq g).length) : Neg I q × ℤ :=
  (⟨(.inr (twistPair hq Ψ j).1.1, .inl q), (sub_self _).le⟩, -((twistPair hq Ψ j).2 : ℤ))

/-- The letters of the twist are creation operators. -/
theorem twistLetter_neg (j : Fin (twistData p q Ψ hq g).length) : (twistLetter hq Ψ j).2 < 0 := by
  have := (twistPair_bounds hq Ψ j).1
  simp only [twistLetter]
  omega

/-- The letters of the twist are pairwise different. -/
theorem twistLetter_injective : Function.Injective (twistLetter (p := p) hq Ψ (g := g)) := by
  intro j j' h
  have e1 : (Sum.inr (twistPair hq Ψ j).1.1 : Row n I) = Sum.inr (twistPair hq Ψ j').1.1 :=
    congrArg (fun y : Neg I q × ℤ => y.1.1.1) h
  have e2 : ((twistPair hq Ψ j).2 : ℤ) = (twistPair hq Ψ j').2 := by
    have e3 := congrArg (fun y : Neg I q × ℤ => y.2) h
    simp only [twistLetter, neg_inj] at e3
    exact e3
  have h1 : twistPair hq Ψ j = twistPair hq Ψ j' :=
    Prod.ext (Subtype.ext (Sum.inr.inj e1)) (by exact_mod_cast e2)
  have h2 := nodup_twistPairs.get_inj_iff.mp h1
  exact Fin.ext (by simpa using congrArg Fin.val h2)

/-- **Every letter `Ê_{u,r₀}(-m)` with even `u` and `1 ≤ m ≤ g q` is a letter of the twist.** -/
theorem exists_twistLetter_eq {u : I} (hu : p u = Parity.even) {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ g q) :
    ∃ j : Fin (twistData p q Ψ hq g).length,
      twistLetter hq Ψ j = (⟨(.inr u, .inl q), (sub_self _).le⟩, -(m : ℤ)) := by
  obtain ⟨j', hj'⟩ := List.mem_iff_get.mp ((mem_twistPairs (um := (⟨u, hu⟩, m))).mpr ⟨h1, h2⟩)
  refine ⟨j'.cast (length_twistPairs hq Ψ), ?_⟩
  have h3 : twistPair hq Ψ (j'.cast (length_twistPairs hq Ψ)) = (⟨u, hu⟩, m) := by
    rw [twistPair, ← hj']
    rfl
  rw [twistLetter, h3]

/-- The letters of the twist are letters of `𝔟`. -/
theorem twistLetter_mem (j : Fin (twistData p q Ψ hq g).length) : twistLetter hq Ψ j ∈ borelLetters q :=
  ⟨by have := (twistPair_bounds hq Ψ j).1; simp only [twistLetter]; omega, _, Or.inr rfl⟩

/-- The letters of the twist are even. -/
theorem par_twistLetter (j : Fin (twistData p q Ψ hq g).length) :
    (negOPE p q Ψ).par (twistLetter hq Ψ j).1 = Parity.even := by
  change p (twistPair hq Ψ j).1.1 + Parity.even = Parity.even
  rw [(twistPair hq Ψ j).1.2]
  rfl

omit [Finite J] in
/-- **The operator of a twist datum on the reduction**: `e = Ê_{u,r₀}₍g q - m₎` for the pair `(u, m)`. -/
theorem towerE_twistData (j : Fin (twistData p q Ψ hq g).length) :
    ModeLocalization.towerE (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) j = (flowModule q g Ψ ρ 0).act
      ((g q : ℤ) - (twistPair hq Ψ j).2) (reductionRoot p q Ψ hq (twistPair hq Ψ j).1.1) := by
  rw [ModeLocalization.towerE, twistData_get]
  rfl

omit [Finite J] in
include hq in
/-- The operator of a letter of `𝔟` preserves the closed vectors. -/
theorem op_mem_closedFlow {y : Neg I q × ℤ} (hy : y ∈ borelLetters q) {v : NegExt q Ψ ρ}
    (hv : v ∈ closedFlow q g Ψ ρ) : Voa.op _ (.inl y.1) y.2 v ∈ closedFlow q g Ψ ρ := by
  have h := negWordOp_mem_closedFlow q Ψ ρ hq (l := [y]) (fun x hx => (List.mem_singleton.mp hx) ▸ hy) hv
  simpa [negWordOp] using h

omit [Finite J] in
/-- **The operator of a twist datum on the classes of the closed vectors**: `e [x] = [Ê_{u,r₀}(-m) x]`. -/
theorem towerE_closedFlowClass (j : Fin (twistData p q Ψ hq g).length) (x : closedFlow q g Ψ ρ) :
    ModeLocalization.towerE (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) j (closedFlowClass q g Ψ ρ x) =
      closedFlowClass q g Ψ ρ ⟨Voa.op _ (.inl (twistLetter hq Ψ j).1) (twistLetter hq Ψ j).2 x.1,
        op_mem_closedFlow hq Ψ ρ (twistLetter_mem hq Ψ j) x.2⟩ := by
  rw [towerE_twistData]
  refine (closedFlowClass_act q g Ψ ρ ((g q : ℤ) - (twistPair hq Ψ j).2)
    ⟨rootCurr p q Ψ (twistPair hq Ψ j).1.1, rootCurr_mem p q Ψ hq _⟩ x).symm.trans ?_
  congr 1
  refine Subtype.ext ?_
  have hd : deg q ((.inr (twistPair hq Ψ j).1.1 : Row n I), (.inl q : Row n I)) ≤ 0 := (sub_self _).le
  rw [coe_closedFlowModule_act]
  change (flowAct q g Ψ ρ).act _ (neg p q Ψ (.inr (twistPair hq Ψ j).1.1) (.inl q)) x.1 = _
  rw [flowAct_neg q g Ψ ρ hd, negIncl_neg q Ψ ρ hd, Voa.prod_gen]
  have hrs : (Sum.inr (twistPair hq Ψ j).1.1 : Row n I) ≠ Sum.inl q := Sum.inr_ne_inl
  simp only [hrs, ite_false, ite_self, add_zero, twistLetter]
  congr 2
  simp only [rowFlow, Sum.elim_inr, Sum.elim_inl]
  ring

end Letters

/-! ### The words in the letters of the twist -/

section RootWords

/-- **The word `e^k`** in the letters of the twist, in the order of the list. -/
def rootWord (k : Fin (twistData p q Ψ hq g).length → ℕ) : List (Neg I q × ℤ) :=
  ((List.ofFn fun j => List.replicate (k j) j).flatten).map (twistLetter hq Ψ)

/-- The letters of the word `e^k` are letters of the twist. -/
theorem mem_rootWord {k : Fin (twistData p q Ψ hq g).length → ℕ} {y : Neg I q × ℤ} (hy : y ∈ rootWord hq Ψ k) :
    ∃ j : Fin (twistData p q Ψ hq g).length, twistLetter hq Ψ j = y := by
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hy
  exact ⟨j, rfl⟩

/-- The letter `e_j` occurs `k_j` times in the word `e^k`. -/
theorem count_rootWord (k : Fin (twistData p q Ψ hq g).length → ℕ) (j : Fin (twistData p q Ψ hq g).length) :
    (rootWord hq Ψ k).count (twistLetter hq Ψ j) = k j := by
  rw [rootWord, List.count_map_of_injective _ _ (twistLetter_injective hq Ψ), List.count_flatten, List.map_ofFn,
    List.sum_ofFn]
  simp only [Function.comp_def, List.count_replicate, beq_iff_eq]
  simp

/-- **The words `e^k ++ b` determine `k` and `b`**, if `b` contains no letter of the twist. -/
theorem rootWord_append_inj {k k' : Fin (twistData p q Ψ hq g).length → ℕ} {b b' : List (Neg I q × ℤ)}
    (hb : ∀ y ∈ b, y ∉ Set.range (twistLetter (p := p) hq Ψ (g := g)))
    (hb' : ∀ y ∈ b', y ∉ Set.range (twistLetter (p := p) hq Ψ (g := g)))
    (h : rootWord hq Ψ k ++ b = rootWord hq Ψ k' ++ b') : k = k' ∧ b = b' := by
  have hk : k = k' := funext fun j => by
    have h1 := congrArg (List.count (twistLetter hq Ψ j)) h
    rwa [List.count_append, List.count_append, count_rootWord, count_rootWord,
      List.count_eq_zero_of_not_mem fun hm => hb _ hm ⟨j, rfl⟩,
      List.count_eq_zero_of_not_mem fun hm => hb' _ hm ⟨j, rfl⟩, add_zero, add_zero] at h1
  subst hk
  exact ⟨rfl, List.append_cancel_left h⟩

/-- The monomial `e^k` is the product of the operators of a list of positions. -/
theorem towerPow_eq_prod {Ds : List (ModeLocalization.TwistDatum K (HookReduction p q Ψ))}
    {X : ModeLocalization.BundledSignedModule K (HookReduction p q Ψ)} (k : Fin Ds.length → ℕ) :
    ModeLocalization.towerPow Ds X k = (((List.ofFn fun j => List.replicate (k j) j).flatten).map
      (ModeLocalization.towerE Ds X)).prod := by
  rw [ModeLocalization.towerPow, List.map_flatten, List.prod_flatten, List.map_ofFn, List.map_ofFn]
  congr 1
  refine List.ofFn_inj.mpr (funext fun j => ?_)
  simp [List.map_replicate, List.prod_replicate]

omit [Finite J] in
/-- **The monomial `e^k` on the classes of the closed vectors**: `e^k [x] = [e^k x]`. -/
theorem towerPow_closedFlowClass (k : Fin (twistData p q Ψ hq g).length → ℕ) (x : closedFlow q g Ψ ρ) :
    ModeLocalization.towerPow (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) k (closedFlowClass q g Ψ ρ x) =
      closedFlowClass q g Ψ ρ ⟨negWordOp q Ψ ρ (rootWord hq Ψ k) x.1,
        negWordOp_mem_closedFlow q Ψ ρ hq (fun y hy => by
          obtain ⟨j, rfl⟩ := mem_rootWord hq Ψ hy
          exact twistLetter_mem hq Ψ j) x.2⟩ := by
  rw [towerPow_eq_prod]
  -- a general list of positions
  suffices h : ∀ (L : List (Fin (twistData p q Ψ hq g).length)) (x : closedFlow q g Ψ ρ),
      (L.map (ModeLocalization.towerE (twistData p q Ψ hq g) (flowBundled q g Ψ ρ))).prod (closedFlowClass q g Ψ ρ x) =
        closedFlowClass q g Ψ ρ ⟨negWordOp q Ψ ρ (L.map (twistLetter hq Ψ)) x.1,
          negWordOp_mem_closedFlow q Ψ ρ hq (fun y hy => by
            obtain ⟨j, -, rfl⟩ := List.mem_map.mp hy
            exact twistLetter_mem hq Ψ j) x.2⟩ from h _ x
  intro L
  induction L with
  | nil => intro x; rfl
  | cons j L ih =>
    intro x
    change ModeLocalization.towerE (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) j
      ((L.map (ModeLocalization.towerE (twistData p q Ψ hq g) (flowBundled q g Ψ ρ))).prod (closedFlowClass q g Ψ ρ x))
        = _
    rw [ih, towerE_closedFlowClass]
    rfl

end RootWords

/-! ### An order of the letters with the letters of the twist first -/

section Order

/-- **An order of the letters in which the letters of the twist come first**, in the order of the list. For this
order the words in the letters of `𝔟` in PBW order are the words `e^k b`, `b` a word in PBW order in the other letters
of `𝔟`. -/
theorem exists_twistOrder : ∃ (lt : Neg I q × ℤ → Neg I q × ℤ → Prop) (_ : IsStrictTotalOrder (Neg I q × ℤ) lt),
    ∀ b : List (Neg I q × ℤ), ((∀ y ∈ b, y ∈ borelLetters q) ∧ IsPBWWord (negOPE p q Ψ) lt b) ↔
      ∃ (k : Fin (twistData p q Ψ hq g).length → ℕ) (b' : List (Neg I q × ℤ)), b = rootWord hq Ψ k ++ b' ∧
        (∀ y ∈ b', y ∈ borelLetters q ∧ y ∉ Set.range (twistLetter (p := p) hq Ψ (g := g))) ∧
          IsPBWWord (negOPE p q Ψ) lt b' := by
  classical
  set eL := twistLetter (p := p) hq Ψ (g := g) with heL
  have he : Function.Injective eL := twistLetter_injective (p := p) hq Ψ (g := g)
  obtain ⟨γ, _, g₁, hg₁⟩ : ∃ (γ : Type) (_ : LinearOrder γ) (g₁ : Neg I q × ℤ → γ), Function.Injective g₁ :=
    ⟨Neg I q × ℤ, WellOrderingRel.isWellOrder.linearOrder, id, Function.injective_id⟩
  -- the position of a letter of the twist, and the length of the list for the other letters
  let idx : Neg I q × ℤ → ℕ := fun x =>
    ((Function.partialInv eL x).map Fin.val).getD (twistData p q Ψ hq g).length
  have hidx : ∀ i, idx (eL i) = i := fun i => by
    simp only [idx, Function.partialInv_left he, Option.map_some, Option.getD_some]
  have hidx' : ∀ y, y ∉ Set.range eL → idx y = (twistData p q Ψ hq g).length := fun y hy => by
    have h1 : ¬∃ a, eL a = y := hy
    simp [idx, Function.partialInv, h1]
  let o : LinearOrder (Neg I q × ℤ) := LinearOrder.lift' (fun x => toLex (idx x, g₁ x))
    (fun x y h => hg₁ (congrArg (fun z => (ofLex z).2) h))
  refine ⟨(· < ·), inferInstance, fun b => ?_⟩
  have hlt : ∀ i k, eL i < eL k ↔ i < k := fun i k => by
    change toLex (idx (eL i), g₁ (eL i)) < toLex (idx (eL k), g₁ (eL k)) ↔ i < k
    rw [Prod.Lex.toLex_lt_toLex, hidx, hidx, Fin.lt_def]
    constructor
    · rintro (h | ⟨h, h'⟩)
      · exact h
      · rw [show i = k from Fin.ext h] at h'
        exact absurd h' (lt_irrefl _)
    · exact Or.inl
  have hlt' : ∀ i y, y ∉ Set.range eL → eL i < y := fun i y hy => by
    change toLex (idx (eL i), g₁ (eL i)) < toLex (idx y, g₁ y)
    rw [Prod.Lex.toLex_lt_toLex, hidx, hidx' y hy]
    exact Or.inl i.2
  -- the words `e^k` are in PBW order
  have hpbw : ∀ k, IsPBWWord (negOPE p q Ψ) (· < ·) (rootWord hq Ψ k) := fun k => by
    rw [IsPBWWord, rootWord, List.pairwise_map, List.pairwise_flatten, List.pairwise_ofFn]
    refine ⟨fun l hl => ?_, fun i k' hik x hx y hy => ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
      exact List.pairwise_replicate.mpr (Or.inr (Or.inr ⟨rfl, par_twistLetter hq Ψ i⟩))
    · rw [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy]
      exact Or.inl ((hlt i k').mpr hik)
  constructor
  · rintro ⟨hb, hpb⟩
    have hpb' : IsPBWWord (negOPE p q Ψ) (· < ·) (b.filter fun y => decide (y ∉ Set.range eL)) :=
      List.Pairwise.sublist List.filter_sublist hpb
    refine ⟨fun i => b.count (eL i), b.filter fun y => decide (y ∉ Set.range eL), ?_, fun y hy =>
      ⟨hb y (List.mem_of_mem_filter hy), by simpa using (List.mem_filter.mp hy).2⟩, hpb'⟩
    refine List.Perm.eq_of_pairwise (fun x y _ _ h1 h2 => ?_) hpb
      (List.pairwise_append.mpr ⟨hpbw _, hpb', fun x hx y hy => ?_⟩) ?_
    · rcases h1 with h1 | ⟨h1, -⟩
      · rcases h2 with h2 | ⟨h2, -⟩
        · exact absurd (h1.trans h2) (lt_irrefl _)
        · exact h2.symm
      · exact h1
    · obtain ⟨i, rfl⟩ := mem_rootWord hq Ψ hx
      exact Or.inl (hlt' i y (by simpa using (List.mem_filter.mp hy).2))
    · rw [List.perm_iff_count]
      intro a
      rw [List.count_append]
      by_cases ha : a ∈ Set.range eL
      · obtain ⟨i, rfl⟩ := ha
        have h0 : (b.filter fun y => decide (y ∉ Set.range eL)).count (eL i) = 0 :=
          List.count_eq_zero_of_not_mem fun h => by simpa using (List.mem_filter.mp h).2
        rw [count_rootWord, h0, add_zero]
      · rw [List.count_eq_zero_of_not_mem fun h => ha (mem_rootWord hq Ψ h), zero_add,
          List.count_filter (by simpa using ha)]
  · rintro ⟨k, b', rfl, hb', hpb'⟩
    refine ⟨fun y hy => ?_, List.pairwise_append.mpr ⟨hpbw k, hpb', fun x hx y hy => ?_⟩⟩
    · rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨j, rfl⟩ := mem_rootWord hq Ψ hy
        exact twistLetter_mem hq Ψ j
      · exact (hb' y hy).1
    · obtain ⟨i, rfl⟩ := mem_rootWord hq Ψ hx
      exact Or.inl (hlt' i y (hb' y hy).2)

end Order

/-! ### The energy and the charge of the classes `[b · v_ω]` -/

section Eigen

omit [Finite J] in
/-- A word of operators applied to an eigenvector of the energy of the line weight is an eigenvector. -/
theorem flowLineEnergy_negWordOp {v : NegExt q Ψ ρ} {μ : ℤ} (hv : flowLineEnergy q g Ψ ρ v = (μ : K) • v) :
    ∀ l : List (Neg I q × ℤ), flowLineEnergy q g Ψ ρ (negWordOp q Ψ ρ l v) =
      ((μ + (l.map fun y => flowLineDeg q g ρ (.inl y.1) y.2).sum : ℤ) : K) • negWordOp q Ψ ρ l v
  | [] => by simpa [negWordOp] using hv
  | x :: l => by
    rw [negWordOp, List.map_cons, List.prod_cons, mul_apply_eq_comp, ← negWordOp, flowLineEnergy_op,
      flowLineEnergy_negWordOp hv l, map_smul, ← add_smul, List.map_cons, List.sum_cons]
    push_cast
    ring_nf

omit [Finite J] in
/-- A word of operators applied to an eigenvector of the charge is an eigenvector. -/
theorem chargeExt_negWordOp {v : NegExt q Ψ ρ} {μ : ℤ} (hv : chargeExt q Ψ ρ v = (μ : K) • v) :
    ∀ l : List (Neg I q × ℤ), chargeExt q Ψ ρ (negWordOp q Ψ ρ l v) =
      ((μ + (l.map fun y => letterCharge K q ρ (.inl y.1)).sum : ℤ) : K) • negWordOp q Ψ ρ l v
  | [] => by simpa [negWordOp] using hv
  | x :: l => by
    rw [negWordOp, List.map_cons, List.prod_cons, mul_apply_eq_comp, ← negWordOp, chargeExt_op,
      chargeExt_negWordOp hv l, map_smul, ← add_smul, List.map_cons, List.sum_cons]
    push_cast
    ring_nf

/-- The sign `(-1)^{|a|}` as an integer. -/
def parSign : Parity → ℤ
  | .even => 1
  | .odd => -1

omit [Algebra ℚ K] in
/-- The sign of a parity is the integer `parSign`. -/
theorem sgn_eq_parSign (x : Parity) : sgn K x = (parSign x : K) := by
  cases x
  · rw [sgn_even, parSign, Int.cast_one]
  · rw [sgn_odd, parSign, Int.cast_neg, Int.cast_one]

omit [Finite J] in
/-- **The charge of the reduction on the classes of the closed vectors**: the charge `J₍₀₎` of the closed vectors plus
the constant `g q ∑_a (-1)^{|a|}`. -/
theorem act_reductionCharge_closedFlowClass (x : closedFlow q g Ψ ρ) :
    (flowModule q g Ψ ρ 0).act 0 (reductionCharge p q Ψ) (closedFlowClass q g Ψ ρ x) =
      closedFlowClass q g Ψ ρ ⟨chargeExt q Ψ ρ x.1 + (((g q : ℤ) * ∑ a, parSign (p a) : ℤ) : K) • x.1,
        add_mem (chargeExt_mem_closedFlow q Ψ ρ x.2) (Submodule.smul_mem _ _ x.2)⟩ := by
  rw [reductionCharge, map_sum, LinearMap.sum_apply]
  refine (Finset.sum_congr rfl fun a _ => (closedFlowClass_act q g Ψ ρ 0
    ⟨innerCurr p q Ψ (a, a), innerCurr_mem p q Ψ (a, a)⟩ x).symm).trans ?_
  rw [← map_sum]
  congr 1
  refine Subtype.ext ?_
  rw [Submodule.coe_sum]
  have h1 : ∀ a : I, (((closedFlowModule q g Ψ ρ).act 0 ⟨innerCurr p q Ψ (a, a), innerCurr_mem p q Ψ (a, a)⟩ x :
      closedFlow q g Ψ ρ) : NegExt q Ψ ρ) = prod (𝕜 := K) 0 (negIncl q Ψ ρ (neg p q Ψ (.inr a) (.inr a))) x.1 +
        ((g q : K) * (parSign (p a) : K)) • x.1 := fun a => by
    rw [coe_closedFlowModule_act, flowAct_innerCurr, hookExtCurrents_prod, negIncl_neg q Ψ ρ (sub_self _).le,
      Voa.prod_gen, sgn_eq_parSign]
    simp
  simp only [h1, Finset.sum_add_distrib, chargeExt, LinearMap.sum_apply, ← Finset.sum_smul]
  congr 2
  push_cast
  rw [Finset.mul_sum]

end Eigen

/-! ### Bounds for the energy and the charge of the letters -/

section Bounds

omit [Algebra ℚ K] [Finite J] in
include hq hg in
/-- **Bounds for the energy `E` and the charge `C` of a creation letter**: `E - C ≥ -α` and `2E - C ≥ 1 - 2α`, where
`α = g q`; and `E - C ≥ 0`, `2E - C ≥ 1` unless the letter is `Ê_{u,r₀}(-k)` with `k ≤ α`. -/
theorem letter_bounds (y : Neg I q × ℤ) (hy : y.2 < 0) :
    (-(g q : ℤ) ≤ flowLineDeg q g ρ (.inl y.1) y.2 - letterCharge K q ρ (.inl y.1) ∧
      1 - 2 * (g q : ℤ) ≤ 2 * flowLineDeg q g ρ (.inl y.1) y.2 - letterCharge K q ρ (.inl y.1)) ∧
    (((∃ u : I, y.1.1 = (.inr u, .inl q)) → (g q : ℤ) < -y.2) →
      0 ≤ flowLineDeg q g ρ (.inl y.1) y.2 - letterCharge K q ρ (.inl y.1) ∧
        1 ≤ 2 * flowLineDeg q g ρ (.inl y.1) y.2 - letterCharge K q ρ (.inl y.1)) := by
  obtain ⟨⟨⟨r, s⟩, hx⟩, m⟩ := y
  dsimp only at hy ⊢
  rcases r with i | a <;> rcases s with j | b
  · -- `Ê_ij` with two rows of the block: `E ≥ -m`, `C = 0`
    have hji : j ≤ i := Fin.le_def.mpr (by change ((j : ℕ) : ℤ) - (i : ℕ) ≤ 0 at hx; omega)
    have h1 := hg.mono hji
    have h2 : (j : ℕ) ≤ i := hji
    have hE : flowLineDeg q g ρ (.inl ⟨(.inl i, .inl j), hx⟩) m = ((g i : ℤ) + i) - ((g j : ℤ) + j) - m := rfl
    have hC : letterCharge K q ρ (.inl ⟨(.inl i, .inl j), hx⟩) = 0 := by
      simp [letterCharge, genRowWt, GeneralLinear.diagWt]
    rw [hE, hC]
    exact ⟨⟨by omega, by omega⟩, fun _ => ⟨by omega, by omega⟩⟩
  · -- `Ê_{i b}`: `E ≥ α - m`, `C = -1`
    have h1 := hg.le i
    have hE : flowLineDeg q g ρ (.inl ⟨(.inl i, .inr b), hx⟩) m = ((g i : ℤ) + i) - 0 - m := rfl
    have hC : letterCharge K q ρ (.inl ⟨(.inl i, .inr b), hx⟩) = -1 := by
      simp [letterCharge, genRowWt, GeneralLinear.diagWt]
    rw [hE, hC]
    exact ⟨⟨by omega, by omega⟩, fun _ => ⟨by omega, by omega⟩⟩
  · -- `Ê_{a r₀}`: `E = -α - m`, `C = 1`
    have hj : q = j := Fin.ext (by change ((j : ℕ) : ℤ) - (q : ℕ) ≤ 0 at hx; omega)
    subst hj
    have hE : flowLineDeg q g ρ (.inl ⟨(.inr a, .inl q), hx⟩) m = 0 - ((g q : ℤ) + q) - m := rfl
    have hC : letterCharge K q ρ (.inl ⟨(.inr a, .inl q), hx⟩) = 1 := by
      simp [letterCharge, genRowWt, GeneralLinear.diagWt]
    rw [hE, hC, hq]
    refine ⟨⟨by omega, by omega⟩, fun h => ?_⟩
    have := h ⟨a, rfl⟩
    exact ⟨by omega, by omega⟩
  · -- the currents of `𝔤𝔩(M|L)`: `E = -m`, `C = 0`
    have hE : flowLineDeg q g ρ (.inl ⟨(.inr a, .inr b), hx⟩) m = 0 - 0 - m := rfl
    have hC : letterCharge K q ρ (.inl ⟨(.inr a, .inr b), hx⟩) = 0 := by
      simp [letterCharge, genRowWt, GeneralLinear.diagWt]
    rw [hE, hC]
    exact ⟨⟨by omega, by omega⟩, fun _ => ⟨by omega, by omega⟩⟩

omit [Algebra ℚ K] [Finite J] in
/-- **Finitely many creation letters have a bounded value of `2E - C`.** -/
theorem finite_letters (N : ℤ) : {y : Neg I q × ℤ | y.2 < 0 ∧
    2 * flowLineDeg q g ρ (.inl y.1) y.2 - letterCharge K q ρ (.inl y.1) ≤ N}.Finite := by
  obtain ⟨B, hB⟩ := (Set.finite_range fun x : Neg I q =>
    -(2 * (rowGap I g x.1.1 - rowGap I g x.1.2) - letterCharge K q ρ (.inl x))).bddAbove
  refine (Set.finite_univ.prod (Set.finite_Icc (-(N + B)) (-1))).subset fun y hy => ⟨Set.mem_univ _, ?_⟩
  obtain ⟨h1, h2⟩ := hy
  have h3 := hB (Set.mem_range_self y.1)
  have h4 : flowLineDeg q g ρ (.inl y.1) y.2 = rowGap I g y.1.1.1 - rowGap I g y.1.1.2 - y.2 := rfl
  rw [h4] at h2
  exact ⟨by omega, by omega⟩

omit [Fintype I] [DecidableEq I] [Algebra ℚ K] [Finite J] in
/-- The length of a word is at most the sum of the weights of its letters, if every weight is at least one. -/
private theorem length_le_sum {α : Type*} (f : α → ℤ) :
    ∀ l : List α, (∀ y ∈ l, 1 ≤ f y) → (l.length : ℤ) ≤ (l.map f).sum
  | [], _ => by simp
  | a :: l, h => by
    have h1 := h a List.mem_cons_self
    have h2 := length_le_sum f l fun y hy => h y (List.mem_cons_of_mem a hy)
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    push_cast
    omega

omit [Fintype I] [DecidableEq I] [Algebra ℚ K] [Finite J] in
/-- **Finitely many words of a bounded weight**: if every letter of a set has a weight at least one, and finitely many
letters have a bounded weight, then finitely many words in these letters have a bounded total weight. -/
private theorem finite_words {α : Type*} {S : Set α} {f : α → ℤ} (hf : ∀ y ∈ S, 1 ≤ f y)
    (hfin : ∀ N : ℤ, {y | y ∈ S ∧ f y ≤ N}.Finite) (N : ℤ) :
    {l : List α | (∀ y ∈ l, y ∈ S) ∧ (l.map f).sum ≤ N}.Finite := by
  have : Finite {y | y ∈ S ∧ f y ≤ N} := (hfin N).to_subtype
  refine ((List.finite_length_le {y | y ∈ S ∧ f y ≤ N} N.toNat).image (List.map Subtype.val)).subset ?_
  rintro l ⟨hl, hs⟩
  have hle : ∀ y ∈ l, f y ≤ (l.map f).sum := fun y hy =>
    List.single_le_sum (fun z hz => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
      exact (hf w (hl w hw)).trans' zero_le_one) _ (List.mem_map_of_mem hy)
  have hlen := length_le_sum f l fun y hy => hf y (hl y hy)
  refine ⟨l.pmap (fun y hy => ⟨y, hy⟩) fun y hy => ⟨hl y hy, (hle y hy).trans hs⟩, ?_, ?_⟩
  · change (l.pmap _ _).length ≤ N.toNat
    rw [List.length_pmap]
    omega
  · rw [List.map_pmap]
    exact List.pmap_eq_self.mpr fun _ _ => rfl

omit [Fintype I] [DecidableEq I] [Algebra ℚ K] [Finite J] in
/-- A sum of a constant over the elements with a property. -/
private theorem sum_map_ite {α : Type*} (P : α → Bool) (c : ℤ) :
    ∀ l : List α, (l.map fun y => if P y then c else 0).sum = c * (l.filter P).length
  | [] => by simp
  | a :: l => by
    rw [List.map_cons, List.sum_cons, sum_map_ite P c l, List.filter_cons]
    by_cases h : P a = true
    · simp only [h, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]
      ring
    · simp only [h, Bool.false_eq_true, ↓reduceIte, zero_add]

omit [Finite J] in
include hq in
/-- **The small roots of a word in PBW order**: in a word in PBW order in creation letters without the letters of the
twist, the letters `Ê_{u,r₀}(-k)` with `k ≤ α` are odd, so they occur at most once, and their number is bounded. -/
theorem exists_card_smallRoots : ∃ X : ℕ, ∀ (lt : Neg I q × ℤ → Neg I q × ℤ → Prop)
    [IsStrictTotalOrder (Neg I q × ℤ) lt] (l : List (Neg I q × ℤ)),
      (∀ y ∈ l, y.2 < 0 ∧ y ∉ Set.range (twistLetter (p := p) hq Ψ (g := g))) → IsPBWWord (negOPE p q Ψ) lt l →
        (l.filter fun y => decide ((∃ u : I, y.1.1 = (.inr u, .inl q)) ∧ -y.2 ≤ (g q : ℤ))).length ≤ X := by
  classical
  have hSm : {y : Neg I q × ℤ | (∃ u : I, y.1.1 = (.inr u, .inl q)) ∧ -y.2 ≤ (g q : ℤ) ∧ y.2 < 0}.Finite :=
    (Set.finite_univ.prod (Set.finite_Icc (-(g q : ℤ)) (-1))).subset fun y hy =>
      ⟨Set.mem_univ _, ⟨by have := hy.2.1; omega, by have := hy.2.2; omega⟩⟩
  refine ⟨hSm.toFinset.card, fun lt _ l hl hpb => ?_⟩
  set l' := l.filter fun y => decide ((∃ u : I, y.1.1 = (.inr u, .inl q)) ∧ -y.2 ≤ (g q : ℤ)) with hl'
  -- the small roots of the word are odd
  have hodd : ∀ y ∈ l', (negOPE p q Ψ).par y.1 = Parity.odd := by
    rintro ⟨⟨⟨r, s⟩, hx⟩, m⟩ hy
    obtain ⟨hyl, hy'⟩ := List.mem_filter.mp hy
    obtain ⟨⟨u, hu⟩, hk⟩ := of_decide_eq_true hy'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hu
    have hm := (hl _ hyl).1
    dsimp only at hm hk
    rcases hpu : p u with _ | _
    · obtain ⟨j, hj⟩ := exists_twistLetter_eq hq Ψ (g := g) hpu (m := (-m).toNat) (by omega) (by omega)
      refine absurd ⟨j, hj.trans (Prod.ext rfl ?_)⟩ (hl _ hyl).2
      change -(((-m).toNat : ℕ) : ℤ) = m
      rw [Int.toNat_of_nonneg (by omega), neg_neg]
    · change p u + Parity.even = Parity.odd
      rw [hpu]
      rfl
  -- so they occur at most once
  have hnd : l'.Nodup := by
    have hpb' : l'.Pairwise fun x y => lt x y ∨ (x = y ∧ (negOPE p q Ψ).par x.1 = Parity.even) :=
      List.Pairwise.sublist List.filter_sublist hpb
    refine hpb'.imp_of_mem fun {x y} hx _ h => ?_
    rintro rfl
    rcases h with h | ⟨-, h⟩
    · exact irrefl _ h
    · rw [hodd x hx] at h
      exact Parity.noConfusion h
  have hsub : l'.toFinset ⊆ hSm.toFinset := fun y hy => by
    rw [List.mem_toFinset] at hy
    obtain ⟨hyl, hy'⟩ := List.mem_filter.mp hy
    obtain ⟨hu, hk⟩ := of_decide_eq_true hy'
    exact (Set.Finite.mem_toFinset hSm).mpr ⟨hu, hk, (hl y hyl).1⟩
  calc l'.length = l'.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ hSm.toFinset.card := Finset.card_le_card hsub

end Bounds

omit [Fintype I] [DecidableEq I] [Algebra ℚ K] [Finite J] in
/-- The sum of the differences of two functions over a list. -/
private theorem sum_map_sub_eq {α : Type*} (f h : α → ℤ) :
    ∀ l : List α, (l.map fun y => f y - h y).sum = (l.map f).sum - (l.map h).sum
  | [] => by simp
  | a :: l => by
    simp only [List.map_cons, List.sum_cons, sum_map_sub_eq f h l]
    ring

omit [Fintype I] [DecidableEq I] [Algebra ℚ K] [Finite J] in
/-- The sum of `2 f - h` over a list. -/
private theorem sum_map_two_sub_eq {α : Type*} (f h : α → ℤ) :
    ∀ l : List α, (l.map fun y => 2 * f y - h y).sum = 2 * (l.map f).sum - (l.map h).sum
  | [] => by simp
  | a :: l => by
    simp only [List.map_cons, List.sum_cons, sum_map_two_sub_eq f h l]
    ring

/-! ### The basis of the reduction over the polynomials in the operators of the twist -/

section FlowBasis

/-- **The reduction `A` is free over the polynomials in the operators `e` of the twist**, on joint eigenvectors of
the energy and the charge (in the proof, the classes `[b · v_ω]` of the words `b` in PBW order in the letters of
`𝔟` other than the letters of the twist). The values of `E - C` and of `2E - C` on these vectors are bounded below,
and finitely many of them have a bounded value of `2E - C`. -/
theorem exists_flowBasis_towerPow (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) :
    ∃ (ι : Type) (b : ι → (flowBundled q g Ψ ρ).carrier) (dd cc : ι → ℤ),
      LinearIndependent K (fun kb : (Fin (twistData p q Ψ hq g).length → ℕ) × ι =>
        ModeLocalization.towerPow (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) kb.1 (b kb.2)) ∧
      Submodule.span K (Set.range fun kb : (Fin (twistData p q Ψ hq g).length → ℕ) × ι =>
        ModeLocalization.towerPow (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) kb.1 (b kb.2)) = ⊤ ∧
      (∀ i, flowEnergy Ψ ρ hg (b i) = (dd i : K) • b i) ∧
      (∀ i, (flowModule q g Ψ ρ 0).act 0 (reductionCharge p q Ψ) (b i) = (cc i : K) • b i) ∧
      (∃ E₁ : ℤ, ∀ i, E₁ ≤ dd i - cc i) ∧ (∃ E₂ : ℤ, ∀ i, E₂ ≤ 2 * dd i - cc i) ∧
      ∀ N : ℤ, {i | 2 * dd i - cc i ≤ N}.Finite := by
  classical
  obtain ⟨lt, hlt, hsplit⟩ := exists_twistOrder hq Ψ (p := p) (g := g)
  obtain ⟨Ω, v, hΩ, hv1, hvE, hvC, -, hbasis⟩ := exists_closedFlow_basis_eigen Ψ ρ hΨ hq hg
  obtain ⟨hli, hsp⟩ := hbasis lt
  -- the words in PBW order in the other letters of `𝔟`
  let P' := {l : List (Neg I q × ℤ) // (∀ y ∈ l, y ∈ borelLetters q ∧
    y ∉ Set.range (twistLetter (p := p) hq Ψ (g := g))) ∧ IsPBWWord (negOPE p q Ψ) lt l}
  let ψ : (Fin (twistData p q Ψ hq g).length → ℕ) × (P' × Ω) → {l : List (Neg I q × ℤ) //
      (∀ y ∈ l, y ∈ borelLetters q) ∧ IsPBWWord (negOPE p q Ψ) lt l} × Ω :=
    fun x => (⟨rootWord hq Ψ x.1 ++ x.2.1.1, (hsplit _).mpr ⟨x.1, x.2.1.1, rfl, x.2.1.2.1, x.2.1.2.2⟩⟩, x.2.2)
  have hψ : Function.Bijective ψ := by
    constructor
    · rintro ⟨k, b', ω⟩ ⟨k', b'', ω'⟩ h
      simp only [ψ, Prod.mk.injEq, Subtype.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      obtain ⟨rfl, h3⟩ := rootWord_append_inj hq Ψ (fun y hy => (b'.2.1 y hy).2)
        (fun y hy => (b''.2.1 y hy).2) h1
      obtain rfl : b' = b'' := Subtype.ext h3
      rfl
    · rintro ⟨⟨b, hb⟩, ω⟩
      obtain ⟨k, b', rfl, hb', hpb'⟩ := (hsplit b).mp hb
      exact ⟨(k, ⟨b', hb', hpb'⟩, ω), rfl⟩
  -- the basis of the closed vectors, of `A`, and its reindexing
  let B0 := (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hsp)
  let B1 := B0.map (LinearEquiv.ofBijective (closedFlowClass q g Ψ ρ) (hg.closedFlowClass_bijective q Ψ ρ))
  let B2 := B1.reindex (Equiv.ofBijective ψ hψ).symm
  let x : P' × Ω → closedFlow q g Ψ ρ := fun i => ⟨negWordOp q Ψ ρ i.1.1 (v i.2),
    negWordOp_mem_closedFlow q Ψ ρ hq (fun y hy => (i.1.2.1 y hy).1) (hv1 i.2)⟩
  have hB2 : ∀ kb : (Fin (twistData p q Ψ hq g).length → ℕ) × (P' × Ω), B2 kb =
      ModeLocalization.towerPow (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) kb.1 (closedFlowClass q g Ψ ρ (x kb.2)) :=
        by
    rintro ⟨k, i⟩
    rw [towerPow_closedFlowClass]
    simp only [B2, B1, B0, Module.Basis.reindex_apply, Equiv.symm_symm, Equiv.ofBijective_apply,
      Module.Basis.map_apply, LinearEquiv.ofBijective_apply]
    congr 1
    refine Subtype.ext ?_
    rw [LinearEquiv.coe_ofEq_apply, Module.Basis.span_apply]
    exact negWordOp_append Ψ ρ _ _ _
  have hfam : (fun kb : (Fin (twistData p q Ψ hq g).length → ℕ) × (P' × Ω) =>
      ModeLocalization.towerPow (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) kb.1 (closedFlowClass q g Ψ ρ (x kb.2))) =
        ⇑B2 := funext fun kb => (hB2 kb).symm
  -- the eigenvalues
  let κ : ℤ := (g q : ℤ) * ∑ a, parSign (p a)
  let dd : P' × Ω → ℤ := fun i => wordDeg (flowLineDeg q g ρ) (weylList i.2.1.1 i.2.1.2) +
    (i.1.1.map fun y => flowLineDeg q g ρ (.inl y.1) y.2).sum
  let cc : P' × Ω → ℤ := fun i => ((weylList i.2.1.1 i.2.1.2).map fun y => letterCharge K q ρ y.1).sum +
    (i.1.1.map fun y => letterCharge K q ρ (.inl y.1)).sum + κ
  refine ⟨P' × Ω, fun i => closedFlowClass q g Ψ ρ (x i), dd, cc, hfam ▸ B2.linearIndependent,
    by rw [hfam]; exact B2.span_eq, fun i => ?_, fun i => ?_, ?_⟩
  · -- the energy
    change flowEnergy Ψ ρ hg (closedFlowClass q g Ψ ρ (x i)) =
      ((dd i : ℤ) : K) • (closedFlowClass q g Ψ ρ (x i) : flowCohomology q g Ψ ρ 0)
    rw [flowEnergy_closedFlowClass]
    refine (congrArg (closedFlowClass q g Ψ ρ) (Subtype.ext ?_)).trans (map_smul _ _ _)
    exact flowLineEnergy_negWordOp Ψ ρ (hvE i.2) i.1.1
  · -- the charge
    change (flowModule q g Ψ ρ 0).act 0 (reductionCharge p q Ψ) (closedFlowClass q g Ψ ρ (x i)) =
      ((cc i : ℤ) : K) • (closedFlowClass q g Ψ ρ (x i) : flowCohomology q g Ψ ρ 0)
    rw [act_reductionCharge_closedFlowClass]
    refine (congrArg (closedFlowClass q g Ψ ρ) (Subtype.ext ?_)).trans (map_smul _ _ _)
    change chargeExt q Ψ ρ (negWordOp q Ψ ρ i.1.1 (v i.2)) + ((κ : ℤ) : K) • negWordOp q Ψ ρ i.1.1 (v i.2) =
      ((cc i : ℤ) : K) • negWordOp q Ψ ρ i.1.1 (v i.2)
    rw [chargeExt_negWordOp Ψ ρ (hvC i.2) i.1.1, ← add_smul]
    congr 1
    simp only [cc]
    push_cast
    ring
  -- the bounds
  obtain ⟨X, hX⟩ := exists_card_smallRoots hq Ψ (p := p) (g := g)
  obtain ⟨m₁, hm₁⟩ := (Set.finite_range fun j : J =>
    -(flowLineDeg q g ρ (.inr j) (-1) - letterCharge K q ρ (.inr j))).bddAbove
  obtain ⟨m₂, hm₂⟩ := (Set.finite_range fun j : J =>
    -(2 * flowLineDeg q g ρ (.inr j) (-1) - letterCharge K q ρ (.inr j))).bddAbove
  let E : Neg I q × ℤ → ℤ := fun y => flowLineDeg q g ρ (.inl y.1) y.2
  let C : Neg I q × ℤ → ℤ := fun y => letterCharge K q ρ (.inl y.1)
  let fp : Neg I q × ℤ → ℤ := fun y => max (2 * E y - C y) 1
  have hdd : ∀ i : P' × Ω, dd i = (i.2.1.1.map E).sum + flowLineDeg q g ρ (.inr i.2.1.2) (-1) +
      (i.1.1.map E).sum := fun i => by
    simp only [dd, E, wordDeg, weylList, List.map_append, List.map_map, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, Function.comp_def]
  have hcc : ∀ i : P' × Ω, cc i = (i.2.1.1.map C).sum + letterCharge K q ρ (.inr i.2.1.2) +
      (i.1.1.map C).sum + κ := fun i => by
    simp only [cc, C, weylList, List.map_append, List.map_map, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, Function.comp_def]
  -- the letters of the words `s`
  have hs_pt : ∀ ω : Ω, ∀ y ∈ ω.1.1, 0 ≤ E y - C y ∧ 1 ≤ 2 * E y - C y := fun ω y hy => by
    obtain ⟨h1, h2⟩ := hΩ ω.1 ω.2 y hy
    exact (letter_bounds hq ρ hg y h1).2 fun ⟨u, hu⟩ => absurd ⟨h1, u, Or.inr hu⟩ h2
  -- the letters of the words `b`
  let small : Neg I q × ℤ → Bool := fun y => decide ((∃ u : I, y.1.1 = (.inr u, .inl q)) ∧ -y.2 ≤ (g q : ℤ))
  have hα : (0 : ℤ) ≤ g q := Int.natCast_nonneg _
  have hb_pt : ∀ i : P' × Ω, ∀ y ∈ i.1.1, (if small y then -(g q : ℤ) else 0) ≤ E y - C y ∧
      fp y ≤ 2 * E y - C y + (if small y then 2 * (g q : ℤ) else 0) := fun i y hy => by
    have hneg := ((i.1.2.1 y hy).1).1
    obtain ⟨⟨h1, h2⟩, h3⟩ := letter_bounds hq ρ hg y hneg
    dsimp only [E, C, fp]
    by_cases hsm : small y = true
    · rw [ite_eq_left hsm, ite_eq_left hsm]
      exact ⟨h1, max_le (by omega) (by omega)⟩
    · rw [ite_eq_right hsm, ite_eq_right hsm, add_zero]
      obtain ⟨h4, h5⟩ := h3 fun hu => by
        by_contra h6
        exact hsm (decide_eq_true ⟨hu, by omega⟩)
      exact ⟨h4, max_le le_rfl h5⟩
  have hlen : ∀ i : P' × Ω, (((i.1.1.filter small).length : ℕ) : ℤ) ≤ X := fun i => by
    exact_mod_cast hX lt i.1.1 (fun y hy => ⟨((i.1.2.1 y hy).1).1, (i.1.2.1 y hy).2⟩) i.1.2.2
  have hb_low : ∀ i : P' × Ω, -((g q : ℤ) * X) ≤ (i.1.1.map E).sum - (i.1.1.map C).sum := fun i => by
    have h1 := List.sum_le_sum fun y hy => (hb_pt i y hy).1
    rw [sum_map_ite small, sum_map_sub_eq] at h1
    have h2 := hlen i
    nlinarith
  have hb_two : ∀ i : P' × Ω, (i.1.1.map fp).sum ≤ 2 * (i.1.1.map E).sum - (i.1.1.map C).sum +
      2 * (g q : ℤ) * X := fun i => by
    have h1 := List.sum_le_sum fun y hy => (hb_pt i y hy).2
    rw [List.sum_map_add, sum_map_ite small, sum_map_two_sub_eq] at h1
    have h2 := hlen i
    nlinarith
  have hs_low : ∀ ω : Ω, 0 ≤ (ω.1.1.map E).sum - (ω.1.1.map C).sum := fun ω => by
    rw [← sum_map_sub_eq]
    exact List.sum_nonneg fun z hz => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
      exact (hs_pt ω y hy).1
  have hs_two : ∀ ω : Ω, (ω.1.1.map fp).sum = 2 * (ω.1.1.map E).sum - (ω.1.1.map C).sum := fun ω => by
    rw [← sum_map_two_sub_eq]
    exact congrArg List.sum (List.map_congr_left fun y hy => max_eq_left (hs_pt ω y hy).2)
  have hfp : ∀ l : List (Neg I q × ℤ), 0 ≤ (l.map fp).sum := fun l => List.sum_nonneg fun z hz => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hz
    exact zero_le_one.trans (le_max_right _ _)
  have hj1 : ∀ j : J, -(flowLineDeg q g ρ (.inr j) (-1) - letterCharge K q ρ (.inr j)) ≤ m₁ := fun j =>
    hm₁ (Set.mem_range_self j)
  have hj2 : ∀ j : J, -(2 * flowLineDeg q g ρ (.inr j) (-1) - letterCharge K q ρ (.inr j)) ≤ m₂ := fun j =>
    hm₂ (Set.mem_range_self j)
  refine ⟨⟨-((g q : ℤ) * X) - m₁ - κ, fun i => ?_⟩, ⟨-(2 * (g q : ℤ) * X) - m₂ - κ, fun i => ?_⟩, fun N => ?_⟩
  · have := hb_low i
    have := hs_low i.2
    have := hj1 i.2.1.2
    rw [hdd, hcc]
    omega
  · have := hb_two i
    have := hs_two i.2
    have := hfp i.1.1
    have := hfp i.2.1.1
    have := hj2 i.2.1.2
    rw [hdd, hcc]
    omega
  · -- finitely many words of a bounded weight
    set N' := N + m₂ + 2 * (g q : ℤ) * X + κ with hN'
    have hF : {l : List (Neg I q × ℤ) | (∀ y ∈ l, y ∈ {y : Neg I q × ℤ | y.2 < 0}) ∧ (l.map fp).sum ≤ N'}.Finite :=
      finite_words (fun y _ => le_max_right _ _) (fun M => (finite_letters (g := g) ρ M).subset
        fun y hy => ⟨hy.1, (le_max_left _ _).trans hy.2⟩) N'
    have hinj : Set.InjOn (fun i : P' × Ω =>
        ((i.1.1, i.2.1) : List (Neg I q × ℤ) × (List (Neg I q × ℤ) × J))) Set.univ := by
      intro i _ j _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
    refine ((hF.prod (hF.prod Set.finite_univ)).preimage (hinj.mono (Set.subset_univ _))).subset
      fun i hi => ?_
    have h0 : 2 * dd i - cc i ≤ N := hi
    have := hb_two i
    have := hs_two i.2
    have := hfp i.1.1
    have := hfp i.2.1.1
    have := hj2 i.2.1.2
    rw [hdd, hcc] at h0
    have hb1 : (i.1.1.map fp).sum ≤ N' := by
      rw [hN']
      linarith
    have hs1 : (i.2.1.1.map fp).sum ≤ N' := by
      rw [hN']
      linarith
    exact ⟨⟨fun y hy => ((i.1.2.1 y hy).1).1, hb1⟩, ⟨fun y hy => (hΩ i.2.1 i.2.2 y hy).1, hs1⟩, Set.mem_univ _⟩

end FlowBasis

/-! ### The energy and the charge on the tower -/

section Tower

omit [Fintype I] [DecidableEq I] [Finite J] in
/-- **The extended operator on an eigenvector**: if `D x = μ x`, then `D(e^{-k} x) = (μ - ∑_j k_j c_j) e^{-k} x`. -/
theorem towerOp_towerDiv_of_eigenvector {V : Type*} [AddCommGroup V] [Module K V] [VertexSuperAlgebra K V]
    (Ds : List (ModeLocalization.TwistDatum K V)) (X : ModeLocalization.BundledSignedModule K V)
      (D : Module.End K X.carrier)
    (c : ModeLocalization.TwistDatum K V → K)
    (hD : ∀ d ∈ Ds, D * X.mod.act d.P d.u = X.mod.act d.P d.u * D + c d • X.mod.act d.P d.u)
    (k : Fin Ds.length → ℕ) {x : X.carrier} {μ : K} (hx : D x = μ • x) :
    ModeLocalization.towerOp Ds X D c hD (ModeLocalization.towerDiv Ds X k x) =
      (μ - ∑ j, (k j : K) * c (Ds.get j)) • ModeLocalization.towerDiv Ds X k x := by
  rw [ModeLocalization.towerOp_towerDiv, hx, ModeLocalization.towerDiv_smul, sub_smul]

end Tower

/-! ### The basis of `T(A)` -/

section Main

omit [Fintype I] [DecidableEq I] [Finite J] in
/-- **The joint eigenspaces for a basis of joint eigenvectors**: the joint eigenspace of `(D, C)` for `(d, c)` is
contained in the span of the basis vectors with these eigenvalues. -/
private theorem jointEigen_le_span {ι V : Type*} [AddCommGroup V] [Module K V] (B : Module.Basis ι K V)
    (D C : Module.End K V) (dd cc : ι → ℤ) (h : ∀ i, D (B i) = (dd i : K) • B i ∧ C (B i) = (cc i : K) • B i)
    (d c : ℤ) : jointEigen D C d c ≤ Submodule.span K (B '' {i | dd i = d ∧ cc i = c}) := by
  classical
  have : CharZero K := algebraRat.charZero K
  -- the coordinates of an operator that is diagonal in the basis
  have key : ∀ (T : Module.End K V) (ee : ι → ℤ), (∀ i, T (B i) = (ee i : K) • B i) → ∀ x i,
      B.repr (T x) i = (ee i : K) * B.repr x i := by
    intro T ee hT x i
    have h1 : (B.coord i).comp T = (ee i : K) • B.coord i := B.ext fun k => by
      rw [LinearMap.comp_apply, hT, map_smul, LinearMap.smul_apply, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, smul_eq_mul]
      split_ifs with hk
      · rw [hk]
      · rw [mul_zero, mul_zero]
    have h2 := LinearMap.congr_fun h1 x
    rwa [LinearMap.comp_apply, LinearMap.smul_apply, Module.Basis.coord_apply, Module.Basis.coord_apply,
      smul_eq_mul] at h2
  intro x hx
  obtain ⟨hxD, hxC⟩ := Submodule.mem_inf.mp hx
  rw [Module.End.mem_eigenspace_iff] at hxD hxC
  rw [← B.linearCombination_repr x, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, ⟨?_, ?_⟩, rfl⟩)
  · have h1 := key D dd (fun i => (h i).1) x i
    rw [hxD, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
    exact_mod_cast (mul_right_cancel₀ (Finsupp.mem_support_iff.mp hi) h1).symm
  · have h1 := key C cc (fun i => (h i).2) x i
    rw [hxC, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
    exact_mod_cast (mul_right_cancel₀ (Finsupp.mem_support_iff.mp hi) h1).symm

/-- **`T(A)` has a basis of joint eigenvectors of the energy and the charge** (in the proof, the vectors
`e^{-K} [b · v_ω]`); the energy minus the charge is bounded below on it, and finitely many basis vectors have given
eigenvalues. -/
theorem exists_twistBasis_eigen (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) :
    ∃ (ι : Type) (B : Module.Basis ι K (twistFlowModule q hq Ψ g ρ).carrier) (dd cc : ι → ℤ),
      (∀ i, twistEnergy hq Ψ ρ hg (B i) = (dd i : K) • B i ∧ twistCharge hq Ψ ρ (B i) = (cc i : K) • B i) ∧
      (∃ E₀ : ℤ, ∀ i, cc i + E₀ ≤ dd i) ∧ ∀ d c : ℤ, {i | dd i = d ∧ cc i = c}.Finite := by
  obtain ⟨ι, b, dd, cc, hb, hs, hbE, hbC, ⟨E₁, hE₁⟩, ⟨E₂, hE₂⟩, hfin⟩ := exists_flowBasis_towerPow hq Ψ ρ hg hΨ
  have hcomm : ∀ i j, Commute (ModeLocalization.towerE (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) i)
      (ModeLocalization.towerE (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) j) := fun i j => by
    rw [towerE_twistData, towerE_twistData]
    exact commute_act_reductionRoot p Ψ hq (flowModule q g Ψ ρ 0) (twistPair hq Ψ i).1.2 _ _
  let Pz : Fin (twistData p q Ψ hq g).length → ℤ := fun j => (g q : ℤ) - (twistPair hq Ψ j).2
  have hP : ∀ j, ((twistData p q Ψ hq g).get j).P = Pz j := fun j => by
    rw [twistData_get]
    rfl
  have hPz : ∀ j, 0 ≤ Pz j := fun j => by
    have := (twistPair_bounds hq Ψ j).2
    simp only [Pz]
    omega
  refine ⟨(Fin (twistData p q Ψ hq g).length → ℕ) × ι, ModeLocalization.twistTowerBasis hcomm hb hs,
    fun ki => dd ki.2 + ∑ j, ((ki.1 j + 1 : ℕ) : ℤ) * Pz j, fun ki => cc ki.2 - ∑ j, ((ki.1 j + 1 : ℕ) : ℤ),
    fun ki => ⟨?_, ?_⟩, ⟨E₁, fun ki => ?_⟩, fun d c => ?_⟩
  · -- the energy: `E(e^{-K} x) = E(x) + ∑_j K_j P_j`
    have h1 := towerOp_towerDiv_of_eigenvector (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) (flowEnergy Ψ ρ hg)
      (fun D => -(D.P : K)) (fun _ hD => flowEnergy_mul_twistDatum Ψ ρ hg hq hD) (ki.1 + 1) (hbE ki.2)
    have h2 := ModeLocalization.twistTowerBasis_apply hcomm hb hs ki
    have h3 : ((dd ki.2 : ℤ) : K) - ∑ j, (((ki.1 + 1) j : ℕ) : K) * -(((twistData p q Ψ hq g).get j).P : K) =
        ((dd ki.2 + ∑ j, ((ki.1 j + 1 : ℕ) : ℤ) * Pz j : ℤ) : K) := by
      simp only [hP, Pi.add_apply, Pi.one_apply, mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
      push_cast
      ring
    exact (congrArg (twistEnergy hq Ψ ρ hg) h2).trans (h1.trans ((congrArg (fun a : K => a •
      ModeLocalization.towerDiv (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) (ki.1 + 1) (b ki.2)) h3).trans
        (congrArg (fun y => ((dd ki.2 + ∑ j, ((ki.1 j + 1 : ℕ) : ℤ) * Pz j : ℤ) : K) • y) h2.symm)))
  · -- the charge: `C(e^{-K} x) = C(x) - |K|`
    have h1 := towerOp_towerDiv_of_eigenvector (twistData p q Ψ hq g) (flowBundled q g Ψ ρ)
      ((flowModule q g Ψ ρ 0).act 0 (reductionCharge p q Ψ)) (fun _ => 1)
      (fun _ hD => charge_mul_twistDatum hq Ψ ρ hD) (ki.1 + 1) (hbC ki.2)
    have h2 := ModeLocalization.twistTowerBasis_apply hcomm hb hs ki
    have h3 : ((cc ki.2 : ℤ) : K) - ∑ j, (((ki.1 + 1) j : ℕ) : K) * 1 =
        ((cc ki.2 - ∑ j, ((ki.1 j + 1 : ℕ) : ℤ) : ℤ) : K) := by
      simp only [Pi.add_apply, Pi.one_apply, mul_one]
      push_cast
      ring
    rw [twistCharge_eq_towerOp]
    exact (congrArg (ModeLocalization.towerOp (twistData p q Ψ hq g) (flowBundled q g Ψ ρ)
      ((flowModule q g Ψ ρ 0).act 0 (reductionCharge p q Ψ)) (fun _ => 1)
        (fun _ hD => charge_mul_twistDatum hq Ψ ρ hD)) h2).trans (h1.trans ((congrArg (fun a : K => a •
          ModeLocalization.towerDiv (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) (ki.1 + 1) (b ki.2)) h3).trans
            (congrArg (fun y => ((cc ki.2 - ∑ j, ((ki.1 j + 1 : ℕ) : ℤ) : ℤ) : K) • y) h2.symm)))
  · -- the bound: `E - C ≥ E₁`
    have h1 := hE₁ ki.2
    have h2 : 0 ≤ ∑ j, ((ki.1 j + 1 : ℕ) : ℤ) * Pz j + ∑ j, ((ki.1 j + 1 : ℕ) : ℤ) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_nonneg fun j _ => by
        have := hPz j
        positivity
    dsimp only
    linarith
  · -- the finiteness: `2E - C` bounds the exponents and the weight of `x`
    refine ((Set.Finite.pi fun _ => Set.finite_Iic (2 * d - c - E₂).toNat).prod (hfin (2 * d - c))).subset ?_
    rintro ⟨k, i⟩ ⟨hd, hc⟩
    dsimp only at hd hc
    have h1 := hE₂ i
    have hnn : ∀ j, 0 ≤ ((k j + 1 : ℕ) : ℤ) * (2 * Pz j + 1) := fun j => by
      have := hPz j
      positivity
    have hsum : ∑ j, ((k j + 1 : ℕ) : ℤ) * (2 * Pz j + 1) =
        2 * ∑ j, ((k j + 1 : ℕ) : ℤ) * Pz j + ∑ j, ((k j + 1 : ℕ) : ℤ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h0 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hnn j
    refine ⟨fun j _ => ?_, ?_⟩
    · have h2 : ((k j + 1 : ℕ) : ℤ) * (2 * Pz j + 1) ≤ ∑ j, ((k j + 1 : ℕ) : ℤ) * (2 * Pz j + 1) :=
        Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ j)
      have h3 : ((k j : ℕ) : ℤ) ≤ ((k j + 1 : ℕ) : ℤ) * (2 * Pz j + 1) := by
        have := hPz j
        push_cast
        nlinarith
      change k j ≤ (2 * d - c - E₂).toNat
      have h4 : ((k j : ℕ) : ℤ) ≤ 2 * d - c - E₂ := by linarith
      omega
    · change 2 * dd i - cc i ≤ 2 * d - c
      linarith

/-- **`T(A)` has a basis of joint eigenvectors of the energy and the charge** with integral eigenvalues (in the proof,
the vectors `e^{-K} [b · v_ω]`). -/
theorem exists_twistFlowBasis (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) :
    ∃ (ι : Type u) (B : Module.Basis ι K (twistFlowModule q hq Ψ g ρ).carrier), ∀ i, ∃ d c : ℤ,
      twistEnergy hq Ψ ρ hg (B i) = (d : K) • B i ∧ twistCharge hq Ψ ρ (B i) = (c : K) • B i := by
  obtain ⟨ι, B, dd, cc, hB, -, -⟩ := exists_twistBasis_eigen hq Ψ ρ hg hΨ
  refine ⟨ULift.{u} ι, B.reindex Equiv.ulift.symm, fun i => ⟨dd i.down, cc i.down, ?_⟩⟩
  rw [Module.Basis.reindex_apply, Equiv.symm_symm]
  exact hB i.down

/-- **The joint eigenspaces of the energy and the charge on `T(A)` are finite dimensional.** -/
theorem finiteDimensional_twistJointEigen (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) (d c : ℤ) :
    FiniteDimensional K (jointEigen (twistEnergy hq Ψ ρ hg) (twistCharge hq Ψ ρ) d c) := by
  obtain ⟨ι, B, dd, cc, hB, -, hfin⟩ := exists_twistBasis_eigen hq Ψ ρ hg hΨ
  have : FiniteDimensional K (Submodule.span K (B '' {i | dd i = d ∧ cc i = c})) :=
    FiniteDimensional.span_of_finite K ((hfin d c).image B)
  exact Submodule.finiteDimensional_of_le (jointEigen_le_span B _ _ dd cc hB d c)

/-- **The energy on `T(A)` is bounded below in every charge sector**, by the charge plus a
constant. -/
theorem exists_twistJointEigen_eq_bot (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) :
    ∃ E₀ : ℤ, ∀ d c : ℤ, d < c + E₀ → jointEigen (twistEnergy hq Ψ ρ hg) (twistCharge hq Ψ ρ) d c = ⊥ := by
  obtain ⟨ι, B, dd, cc, hB, ⟨E₀, hE₀⟩, -⟩ := exists_twistBasis_eigen hq Ψ ρ hg hΨ
  refine ⟨E₀, fun d c hdc => eq_bot_iff.mpr ((jointEigen_le_span B _ _ dd cc hB d c).trans ?_)⟩
  rw [Submodule.span_le]
  rintro _ ⟨i, ⟨hd, hc⟩, rfl⟩
  have := hE₀ i
  omega

end Main

end W1Infinity.BRST.Hook
