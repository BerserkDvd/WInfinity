module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistWords
public import VertexAlgebraTools.ModeLocalization.Coinvariants

/-!
# The coinvariants of the module with the twist: the hypotheses for a free module

Let `q = 0`, `g` a flow with `IsFlowShape q g`, `α = g q`, and `ρ` finite dimensional. Let `A` be the reduction with
the flow (`flowBundled`) and `T(A)` its twist at the modes `e_{u,m} = Ê_{u,r₀}(-m)`, `u ∈ I` even, `1 ≤ m ≤ α`. Let
`v_ω`, `ω ∈ Ω`, be closed vectors such that for every strict linear order of the letters the vectors `b · v_ω`, `b` a
word in PBW order in the letters of `𝔟 = 𝔤̂₋ ⋉ 𝔞`, form a basis of the closed vectors
(`exists_closedFlow_basis_eigen`). The reduction satisfies the hypotheses `IsCoinvFree` of
`VertexAlgebraTools.ModeLocalization.Coinvariants` for the twist data, so the classes of the vectors
`e^{-(K+1)} [a · v_ω]` form a basis of the coinvariants `T(A)/𝔤̂T(A)`.

* `Twisting.towerMap_towerOp`: the map of two towers intertwines the extensions of two operators that the map of the
  modules intertwines.
* `closedFlowIncl`, `closedFlowIncl_act`: **the map `[x] ↦ x`** from the reduction to the affine algebra of `𝔭` with the
  letters; it intertwines the modes of the class `[c]` of a closed vector `c` with the modes of `c` (`ClassRel`).
* `glCurr`, `glWord`, `closedFlowIncl_wordOp_glWord`: the words of the classes `[Ê_ab]₍₋ₖ₎` of the currents; they act
  on the classes as the words of the currents on the closed vectors. `wordOp_glWord_mem_span`: linear relations between
  the operators of such words carry over from the affine algebra of `𝔭` to the reduction.
* `glCreation`, `GlPBWWord`, `CoinvIdx`, `coinvVec`, `coinvNa`: the data of `IsCoinvFree`: the creation modes of the
  currents, the words in their letters in PBW order for `lt`, the classes `[a · v_ω]` for the words `a` in the letters
  of `𝔞` that are not inverted, and the span of the classes `e^k [a · v_ω]`.
* `isCoinvFree_flowBundled`: **the hypotheses `IsCoinvFree` for the reduction**.
* `twistCoinv_towerCreationSpan`: **the coinvariants**: the classes of the vectors `e^{-(K+1)} [a · v_ω]` modulo the
  span `towerCreationSpan` of the images of the creation modes of the currents are linearly independent and span.

*Proof of `isCoinvFree_flowBundled`.* Take the basis `b · v_ω` of the closed vectors for the order `coinvLt` with the
letters of the currents first, then the inverted letters, then the other letters of `𝔞`; its words in PBW order are the
words `u e^k a` (`exists_eq_append_rootWord`), so the vectors `u · e^k [a · v_ω]` form a basis of `A`
(`linearIndependent_wordOp_towerPow`, `span_wordOp_towerPow`). A creation mode of the currents times a word in PBW order
is a combination of nonempty words in PBW order with at most one more letter, by the straightening of the words of the
currents as operators on the affine algebra of `𝔭`, carried over to the reduction (`wordOp_cons_glWord_mem_span`). The
representatives of `coinvNa` are the vectors `e^k a · v_ω`; their span is stable under the letters of `𝔞`, since the
letters of `𝔞` supercommute (`negWordOp_mem_coinvNaRep`, `op_mem_coinvNaRep`). Finally `e_j u - u e_j` is, on these
vectors, a combination of words `u' a` with `u'` shorter than `u` and `a` a letter of `𝔞` (`negWordOp_cons_sub_mem`),
which lies in the step `|u| - 1` of the filtration by the number of letters (`towerE_wordOp_sub_mem`).
-/

@[expose] public section

noncomputable section

universe u

/-! ### Maps of towers and extended operators -/

namespace W1Infinity.BRST.Twisting

open VertexAlgebraTools ModeLocalization VertexSuperAlgebra

variable {K : Type*} [Field K] [Algebra ℚ K] {V W : Type*} [AddCommGroup V] [Module K V] [VertexSuperAlgebra K V]
  [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W] (R : V → W → Prop)

/-- **The map of two towers intertwines the extensions of two operators** `D` and `D'` along the towers, if the map of
the modules intertwines `D` and `D'`. The constants of the commutation relations of `D` and `D'` with the operators of
the data play no role. -/
theorem towerMap_towerOp : ∀ (Ds : List (TwistDatum K V)) (Ds' : List (TwistDatum K W))
    (X : BundledSignedModule K V) (Y : BundledSignedModule K W) (f : X.carrier →ₗ[K] Y.carrier)
    (hf : ∀ a b, R a b → ∀ (n : ℤ) v, f (X.mod.act n a v) = Y.mod.act n b (f v))
    (hD : List.Forall₂ (DatumRel R) Ds Ds') (D : Module.End K X.carrier) (D' : Module.End K Y.carrier)
    (c : TwistDatum K V → K) (c' : TwistDatum K W → K)
    (hDc : ∀ d ∈ Ds, D * X.mod.act d.P d.u = X.mod.act d.P d.u * D + c d • X.mod.act d.P d.u)
    (hDc' : ∀ d ∈ Ds', D' * Y.mod.act d.P d.u = Y.mod.act d.P d.u * D' + c' d • Y.mod.act d.P d.u),
    f ∘ₗ D = D' ∘ₗ f → ∀ w, towerMap R Ds Ds' X Y f hf hD (towerOp Ds X D c hDc w) =
      towerOp Ds' Y D' c' hDc' (towerMap R Ds Ds' X Y f hf hD w)
  | [], [], _, _, _, _, _, _, _, _, _, _, _, hfD, w => LinearMap.congr_fun hfD w
  | [], _ :: _, _, _, _, _, hD, _, _, _, _, _, _, _, _ => absurd hD (by simp)
  | _ :: _, [], _, _, _, _, hD, _, _, _, _, _, _, _, _ => absurd hD (by simp)
  | d :: Ds, d' :: Ds', X, Y, f, hf, hD, D, D', c, c', hDc, hDc', hfD, w =>
    -- one step: the map of the first twists intertwines the extensions of `D` and `D'` (`twMap_twAct`)
    towerMap_towerOp Ds Ds' (twistStep d X) (twistStep d' Y) _ _ (List.forall₂_cons.mp hD).2 _ _ c c' _ _
      (LinearMap.ext fun v => twMap_twAct f _ _ _ hfD v) w

end W1Infinity.BRST.Twisting

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

variable {K : Type u} [Field K] [Algebra ℚ K] {I J : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {q : Fin n}

/-! ### The inclusion of the closed vectors -/

section Inclusion

variable {g : Fin n → ℕ} (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J) [Finite J] (hg : IsFlowShape q g)

/-- **The map `[x] ↦ x`** from the reduction with the flow to the affine algebra of `𝔭` with the letters: the inverse
of the isomorphism `x ↦ [x]` of the closed vectors with the reduction, followed by the inclusion. -/
def closedFlowIncl : flowCohomology q g Ψ ρ 0 →ₗ[K] NegExt q Ψ ρ :=
  (closedFlow q g Ψ ρ).subtype ∘ₗ (closedFlowEquiv Ψ ρ hg).symm.toLinearMap

/-- The map `[x] ↦ x` on the class of a closed vector. -/
theorem closedFlowIncl_closedFlowClass (x : closedFlow q g Ψ ρ) :
    closedFlowIncl Ψ ρ hg (closedFlowClass q g Ψ ρ x) = x.1 := by
  rw [closedFlowIncl, LinearMap.comp_apply, LinearEquiv.coe_coe, ← closedFlowEquiv_apply Ψ ρ hg,
    LinearEquiv.symm_apply_apply]
  rfl

/-- The map `[x] ↦ x` is injective. -/
theorem closedFlowIncl_injective : Function.Injective (closedFlowIncl Ψ ρ hg) :=
  Subtype.val_injective.comp (closedFlowEquiv Ψ ρ hg).symm.injective

/-- The values of the map `[x] ↦ x` are closed vectors. -/
theorem closedFlowIncl_mem (v : flowCohomology q g Ψ ρ 0) : closedFlowIncl Ψ ρ hg v ∈ closedFlow q g Ψ ρ :=
  ((closedFlowEquiv Ψ ρ hg).symm v).2

variable (p q) in
/-- **The pairs of the inclusion of the closed vectors**: the class `[c]` of a closed vector `c` of the affine algebra
of `𝔭` and the vector `c`. -/
def ClassRel (a : HookReduction p q Ψ) (b : NegAlgebra p q Ψ) : Prop :=
  ∃ c : (hookClosed p q Ψ).carrier, hookClass p q Ψ c = a ∧ c.1 = b

/-- **The map `[x] ↦ x` intertwines the modes** of the pairs `([c], c)`. -/
theorem closedFlowIncl_act {a : HookReduction p q Ψ} {b : NegAlgebra p q Ψ} (hab : ClassRel p q Ψ a b) (m : ℤ)
    (v : flowCohomology q g Ψ ρ 0) :
    closedFlowIncl Ψ ρ hg ((flowModule q g Ψ ρ 0).act m a v) =
      (flowAct q g Ψ ρ).act m b (closedFlowIncl Ψ ρ hg v) := by
  obtain ⟨c, rfl, rfl⟩ := hab
  obtain ⟨x, rfl⟩ := (closedFlowEquiv Ψ ρ hg).surjective v
  rw [closedFlowEquiv_apply, ← closedFlowClass_act, closedFlowIncl_closedFlowClass, closedFlowIncl_closedFlowClass,
    coe_closedFlowModule_act]

end Inclusion

/-! ### Words of the currents on the reduction -/

section Words

variable {Ψ : K}

variable (p q Ψ) in
/-- **The class of the current of a letter**: `[Ê_ab]` in the reduction for a letter `Ê_ab` of the currents, and zero
for the other letters. -/
def glCurr (x : Neg I q) : HookReduction p q Ψ :=
  match x.1 with
  | (.inr a, .inr b) => reductionCurr p q Ψ (a, b)
  | _ => 0

/-- The class of the current of the letter `Ê_ab`. -/
theorem glCurr_of_eq {x : Neg I q} {a b : I} (h : x.1 = (.inr a, .inr b)) :
    glCurr p q Ψ x = reductionCurr p q Ψ (a, b) := by
  simp only [glCurr, h]

variable (p q Ψ) in
/-- **The word of the classes of the currents** of a word in the letters of the currents: the modes `[Ê_ab]₍₋ₖ₎`. -/
def glWord (u : List (Neg I q × ℤ)) : List (HookReduction p q Ψ × ℤ) := u.map fun y => (glCurr p q Ψ y.1, y.2)

end Words

section WordsAction

variable {g : Fin n → ℕ} (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J) [Finite J] (hg : IsFlowShape q g)

/-- **The words of the classes of the currents act on the reduction as the words of the currents** on the closed
vectors: `[x] ↦ x` maps `u · [x]` to `u · x`. -/
theorem closedFlowIncl_wordOp_glWord {u : List (Neg I q × ℤ)} (hu : ∀ y ∈ u, y ∈ glLetters q)
    (v : flowCohomology q g Ψ ρ 0) :
    closedFlowIncl Ψ ρ hg (ModeLocalization.wordOp (flowModule q g Ψ ρ 0) (glWord p q Ψ u) v) =
      negWordOp q Ψ ρ u (closedFlowIncl Ψ ρ hg v) := by
  induction u with
  | nil => rfl
  | cons y u ih =>
    obtain ⟨hy, hu'⟩ := List.forall_mem_cons.mp hu
    obtain ⟨hy0, a, b, hab⟩ := hy
    rw [glWord, List.map_cons, ModeLocalization.wordOp_cons, mul_apply_eq_comp, ← glWord, glCurr_of_eq hab,
      reductionCurr, closedFlowIncl_act Ψ ρ hg ⟨_, rfl, rfl⟩, ih hu', flowAct_innerCurr, hookExtCurrents_prod,
      ite_eq_right fun h => hy0.ne h.1, add_zero, negWordOp_cons_eq_mul, mul_apply_eq_comp]
    congr 2
    exact congrArg Sum.inl (Subtype.ext hab.symm)

include hg in
/-- **Linear relations between the operators of words of the currents carry over to the reduction**: if the operator
of a word `l` in the letters of the currents on the affine algebra of `𝔭` is a combination of the operators of the words
of a set `S`, then the same holds for the operators of the classes of the currents on the reduction. -/
theorem wordOp_glWord_mem_span {l : List (Neg I q × ℤ)} (hl : ∀ y ∈ l, y ∈ glLetters q)
    {S : Set (List (Neg I q × ℤ))} (h : negWordOp q Ψ ρ l ∈ Submodule.span K (negWordOp q Ψ ρ '' S))
    (hS : ∀ b ∈ S, ∀ y ∈ b, y ∈ glLetters q) :
    ModeLocalization.wordOp (flowModule q g Ψ ρ 0) (glWord p q Ψ l) ∈
      Submodule.span K ((fun b => ModeLocalization.wordOp (flowModule q g Ψ ρ 0) (glWord p q Ψ b)) '' S) := by
  obtain ⟨c, hc, hcl⟩ := (Finsupp.mem_span_image_iff_linearCombination K).mp h
  refine (Finsupp.mem_span_image_iff_linearCombination K).mpr
    ⟨c, hc, LinearMap.ext fun v => closedFlowIncl_injective Ψ ρ hg ?_⟩
  -- both sides after the map `[x] ↦ x`
  rw [closedFlowIncl_wordOp_glWord Ψ ρ hg hl, ← hcl, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    LinearMap.finsupp_sum_apply, LinearMap.finsupp_sum_apply, map_finsuppSum]
  refine Finsupp.sum_congr fun b hb => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, closedFlowIncl_wordOp_glWord Ψ ρ hg (hS b (hc hb))]

end WordsAction

/-! ### The hypotheses for the coinvariants of `T(A)` -/

section Coinv

variable (hq : (q : ℕ) = 0) {Ψ : K} {g : Fin n → ℕ} {ρ : GlRep K (rowParity (n := n) p) J}
  (Ω : Set (List (Neg I q × ℤ) × J)) (v : Ω → NegExt q Ψ ρ) (hvc : ∀ ω, v ω ∈ closedFlow q g Ψ ρ)
  (lt : Neg I q × ℤ → Neg I q × ℤ → Prop)

variable (p q Ψ) in
/-- **The creation modes of the currents of `𝔤𝔩(M|L)` on the reduction**: the pairs `([Ê_ab], m)`, `m < 0`. -/
def glCreation : Set (HookReduction p q Ψ × ℤ) :=
  {c | ∃ (x : I × I) (m : ℤ), m < 0 ∧ c = (reductionCurr p q Ψ x, m)}

variable (p q Ψ) in
/-- **The words in the letters of the currents in PBW order** for the order `lt`. -/
abbrev GlPBWWord : Type := {u : List (Neg I q × ℤ) // (∀ y ∈ u, y ∈ glLetters q) ∧ IsPBWWord (negOPE p q Ψ) lt u}

/-- The empty word in the letters of the currents. -/
def glPBWNil : GlPBWWord p q Ψ lt := ⟨[], fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil⟩

variable (p q g Ψ) in
/-- **The indices `(a, ω)` of the vectors `a · v_ω`**: the words `a` in the letters of `𝔞` that are not inverted, in PBW
order for `lt`, and the elements `ω ∈ Ω`. -/
abbrev CoinvIdx : Type :=
  {a : List (Neg I q × ℤ) // (∀ y ∈ a, y ∈ otherRootLetters (p := p) q g) ∧ IsPBWWord (negOPE p q Ψ) lt a} × Ω

/-- **The classes `[a · v_ω]`** in the reduction. -/
def coinvVec (i : CoinvIdx p q Ψ g Ω lt) : flowCohomology q g Ψ ρ 0 :=
  closedFlowClass q g Ψ ρ ⟨negWordOp q Ψ ρ i.1.1 (v i.2), negWordOp_mem_closedFlow q Ψ ρ hq
    (fun y hy => otherRootLetters_subset q g (i.1.2.1 y hy)) (hvc i.2)⟩

/-- **The span of the classes `e^k [a · v_ω]`** in the reduction. -/
def coinvNa : Submodule K (flowCohomology q g Ψ ρ 0) :=
  Submodule.span K (Set.range fun x : (Fin (twistData p q Ψ hq g).length → ℕ) × CoinvIdx p q Ψ g Ω lt =>
    ModeLocalization.towerPow (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) x.1 (coinvVec hq Ω v hvc lt x.2))

/-- **The span of the vectors `e^k a · v_ω`** of the affine algebra of `𝔭`, the representatives of `coinvNa`. -/
def coinvNaRep : Submodule K (NegExt q Ψ ρ) :=
  Submodule.span K (Set.range fun x : (Fin (twistData p q Ψ hq g).length → ℕ) × CoinvIdx p q Ψ g Ω lt =>
    negWordOp q Ψ ρ (rootWord hq Ψ x.1 ++ x.2.1.1) (v x.2.2))

variable [Finite J] (hg : IsFlowShape q g)

/-- The representative of the class `e^k [a · v_ω]` is `e^k a · v_ω`. -/
theorem closedFlowIncl_towerPow_coinvVec (k : Fin (twistData p q Ψ hq g).length → ℕ) (i : CoinvIdx p q Ψ g Ω lt) :
    closedFlowIncl Ψ ρ hg (ModeLocalization.towerPow (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) k
      (coinvVec hq Ω v hvc lt i)) = negWordOp q Ψ ρ (rootWord hq Ψ k ++ i.1.1) (v i.2) := by
  rw [coinvVec, towerPow_closedFlowClass, closedFlowIncl_closedFlowClass, negWordOp_append]

/-- The representatives of `coinvNa` are `coinvNaRep`. -/
theorem map_closedFlowIncl_coinvNa :
    (coinvNa hq Ω v hvc lt).map (closedFlowIncl Ψ ρ hg) = coinvNaRep (g := g) hq Ω v lt := by
  rw [coinvNa, Submodule.map_span, coinvNaRep]
  congr 1
  ext z
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, (closedFlowIncl_towerPow_coinvVec hq Ω v hvc lt hg x.1 x.2).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, ⟨x, rfl⟩, closedFlowIncl_towerPow_coinvVec hq Ω v hvc lt hg x.1 x.2⟩

/-- A class belongs to `coinvNa` if and only if its representative belongs to `coinvNaRep`. -/
theorem mem_coinvNa_iff {w : flowCohomology q g Ψ ρ 0} :
    w ∈ coinvNa hq Ω v hvc lt ↔ closedFlowIncl Ψ ρ hg w ∈ coinvNaRep (g := g) hq Ω v lt := by
  rw [← map_closedFlowIncl_coinvNa hq Ω v hvc lt hg]
  refine ⟨Submodule.mem_map_of_mem, fun h => ?_⟩
  obtain ⟨w', hw', e⟩ := Submodule.mem_map.mp h
  rwa [closedFlowIncl_injective Ψ ρ hg e] at hw'

omit [Finite J] in
include hvc in
/-- The vectors of `coinvNaRep` are closed. -/
theorem coinvNaRep_le_closedFlow : coinvNaRep (g := g) hq Ω v lt ≤ closedFlow q g Ψ ρ := by
  rw [coinvNaRep, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  refine negWordOp_mem_closedFlow q Ψ ρ hq (fun y hy => ?_) (hvc x.2.2)
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨j, rfl⟩ := mem_rootWord hq Ψ hy
    exact twistLetter_mem hq Ψ j
  · exact otherRootLetters_subset q g (x.2.1.2.1 y hy)

omit [Finite J] in
/-- **The words in the letters of `𝔞` applied to `v_ω` lie in `coinvNaRep`**: the letters of `𝔞` supercommute, so such
a word is a combination of the words `e^k a`. -/
theorem negWordOp_mem_coinvNaRep [IsStrictTotalOrder (Neg I q × ℤ) lt] {w : List (Neg I q × ℤ)}
    (hw : ∀ y ∈ w, y ∈ rootLetters q) (ω : Ω) : negWordOp q Ψ ρ w (v ω) ∈ coinvNaRep (g := g) hq Ω v lt := by
  have := isStrictTotalOrder_coinvLt (p := p) hq Ψ g lt
  have h := Submodule.mem_map_of_mem (f := LinearMap.applyₗ (R := K) (v ω))
    (negWordOp_mem_span_pbw_of q Ψ ρ (isLetterSubalgebra_rootLetters (p := p) (Ψ := Ψ)) rootLetters_subset
      (coinvLt (p := p) hq Ψ g lt) hw)
  rw [Submodule.map_span] at h
  refine (Submodule.span_le.mpr ?_) h
  rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
  obtain ⟨k, a, rfl, ha, hpa⟩ := exists_eq_rootWord_append hq lt hb.1 hb.2.1
  exact Submodule.subset_span ⟨(k, ⟨a, ha, hpa⟩, ω), rfl⟩

omit [Finite J] in
/-- **`coinvNaRep` is stable under the letters of `𝔞`.** -/
theorem op_mem_coinvNaRep [IsStrictTotalOrder (Neg I q × ℤ) lt] {e : Neg I q × ℤ} (he : e ∈ rootLetters q)
    {x : NegExt q Ψ ρ} (hx : x ∈ coinvNaRep (g := g) hq Ω v lt) :
    Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl e.1) e.2 x ∈ coinvNaRep (g := g) hq Ω v lt := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, rfl⟩ := hx
    rw [← mul_apply_eq_comp, ← negWordOp_cons_eq_mul]
    refine negWordOp_mem_coinvNaRep (g := g) hq Ω v lt (List.forall_mem_cons.mpr ⟨he, fun z hz => ?_⟩) y.2.2
    rcases List.mem_append.mp hz with hz | hz
    · obtain ⟨j, rfl⟩ := mem_rootWord hq Ψ hz
      exact twistLetter_mem_rootLetters hq Ψ g j
    · exact ⟨(y.2.1.2.1 z hz).1, (y.2.1.2.1 z hz).2.imp fun _ h => h.1⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | smul c x _ h => rw [map_smul]; exact Submodule.smul_mem _ c h

/-- The representative of `e_j w` is `Ê_{u,r₀}(-m) x` for the representative `x` of `w`. -/
theorem closedFlowIncl_towerE (j : Fin (twistData p q Ψ hq g).length) (w : flowCohomology q g Ψ ρ 0) :
    closedFlowIncl Ψ ρ hg (ModeLocalization.towerE (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) j w) =
      Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (twistLetter hq Ψ j).1) (twistLetter hq Ψ j).2
        (closedFlowIncl Ψ ρ hg w) := by
  obtain ⟨x, rfl⟩ := (closedFlowEquiv Ψ ρ hg).surjective w
  rw [closedFlowEquiv_apply, towerE_closedFlowClass, closedFlowIncl_closedFlowClass, closedFlowIncl_closedFlowClass]

include hg in
/-- **A word of the currents on a vector of `coinvNa`** lies in the step `s` of the filtration by the number of
letters, if it has at most `s` letters: it is a combination of words in PBW order. -/
theorem wordOp_glWord_mem_wordFiltration {u : List (Neg I q × ℤ)} (hu : ∀ y ∈ u, y ∈ glLetters q) {s : ℕ}
    (hs : u.length ≤ s) [IsStrictTotalOrder (Neg I q × ℤ) lt] {z : flowCohomology q g Ψ ρ 0}
    (hz : z ∈ coinvNa hq Ω v hvc lt) :
    ModeLocalization.wordOp (flowModule q g Ψ ρ 0) (glWord p q Ψ u) z ∈ ModeLocalization.wordFiltration
      (flowModule q g Ψ ρ 0)
      (fun u : GlPBWWord p q Ψ lt => glWord p q Ψ u.1) (coinvNa hq Ω v hvc lt) s := by
  have h := Submodule.mem_map_of_mem (f := LinearMap.applyₗ (R := K) z) (wordOp_glWord_mem_span Ψ ρ hg hu
    (negWordOp_mem_span_pbw_of q Ψ ρ (isLetterSubalgebra_glLetters (p := p) (Ψ := Ψ)) glLetters_subset lt hu)
    fun b hb => hb.1)
  rw [Submodule.map_span] at h
  refine (Submodule.span_le.mpr ?_) h
  rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨⟨b, hb.1, hb.2.1⟩, by simpa [glWord] using hb.2.2.1.trans hs, z, hz, rfl⟩

omit [Algebra ℚ K] [Finite J] in
/-- The sign of moving an even letter through a word is one. -/
theorem wordSign_of_even {e : Neg I q × ℤ} (he : (negOPE p q Ψ).par e.1 = Parity.even) (u : List (Neg I q × ℤ)) :
    wordSign p Ψ e u = 1 :=
  List.prod_eq_one fun x hx => by
    obtain ⟨X, -, rfl⟩ := List.mem_map.mp hx
    rw [he, Parity.koszulSign_even_left]

include hg in
/-- **The operators of the twist commute with the words of the currents on `coinvNa` up to fewer letters**:
`e_j (u · w) - u · (e_j w)` lies in the step `|u| - 1` of the filtration, since `[e_j, Ê_ab] ∈ 𝔞` and `[𝔞, 𝔤̂] ⊆ 𝔞`
(stated for the representatives). -/
theorem towerE_wordOp_sub_mem [IsStrictTotalOrder (Neg I q × ℤ) lt] (j : Fin (twistData p q Ψ hq g).length)
    (u : GlPBWWord p q Ψ lt) {w : flowCohomology q g Ψ ρ 0} (hw : w ∈ coinvNa hq Ω v hvc lt) :
    ∃ w' ∈ ModeLocalization.wordFiltration (flowModule q g Ψ ρ 0) (fun u : GlPBWWord p q Ψ lt => glWord p q Ψ u.1)
        (coinvNa hq Ω v hvc lt) ((glWord p q Ψ u.1).length - 1),
      closedFlowIncl Ψ ρ hg (ModeLocalization.towerE (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) j
          (ModeLocalization.wordOp (flowModule q g Ψ ρ 0) (glWord p q Ψ u.1) w)) -
        closedFlowIncl Ψ ρ hg (ModeLocalization.wordOp (flowModule q g Ψ ρ 0) (glWord p q Ψ u.1)
          (ModeLocalization.towerE (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) j w)) = closedFlowIncl Ψ ρ hg w' := by
  have hx := (mem_coinvNa_iff hq Ω v hvc lt hg).mp hw
  -- the commutator of the even letter `e_j` with the word, on the affine algebra of `𝔭`
  have hR := negWordOp_cons_sub_mem q Ψ ρ u.1 u.2.1 (twistLetter_mem_rootLetters hq Ψ g j)
  rw [wordSign_of_even (par_twistLetter hq Ψ j), one_smul] at hR
  -- every element of `rootLowerSpan` maps the representative of `w` to the representative of an element of the
  -- filtration
  have key : ∀ R ∈ rootLowerSpan q Ψ ρ u.1.length, ∃ w' ∈ ModeLocalization.wordFiltration (flowModule q g Ψ ρ 0)
      (fun u : GlPBWWord p q Ψ lt => glWord p q Ψ u.1) (coinvNa hq Ω v hvc lt) ((glWord p q Ψ u.1).length - 1),
        R (closedFlowIncl Ψ ρ hg w) = closedFlowIncl Ψ ρ hg w' := by
    intro R hR'
    induction hR' using Submodule.span_induction with
    | mem R hR' =>
      obtain ⟨u', a, hu', hs, ha, rfl⟩ := hR'
      have hax := op_mem_coinvNaRep hq Ω v lt ha hx
      refine ⟨ModeLocalization.wordOp (flowModule q g Ψ ρ 0) (glWord p q Ψ u')
        (closedFlowClass q g Ψ ρ ⟨_, coinvNaRep_le_closedFlow hq Ω v hvc lt hax⟩),
        wordOp_glWord_mem_wordFiltration hq Ω v hvc lt hg hu' (by simp [glWord]; omega)
          ((mem_coinvNa_iff hq Ω v hvc lt hg).mpr ?_), ?_⟩
      · rw [closedFlowIncl_closedFlowClass]
        exact hax
      · rw [closedFlowIncl_wordOp_glWord Ψ ρ hg hu', closedFlowIncl_closedFlowClass, negWordOp_append,
          negWordOp_cons_eq_mul, mul_apply_eq_comp]
        rfl
    | zero => exact ⟨0, zero_mem _, by rw [map_zero, LinearMap.zero_apply]⟩
    | add R R' _ _ h1 h2 =>
      obtain ⟨w₁, hw₁, e₁⟩ := h1
      obtain ⟨w₂, hw₂, e₂⟩ := h2
      exact ⟨w₁ + w₂, add_mem hw₁ hw₂, by rw [map_add, ← e₁, ← e₂, LinearMap.add_apply]⟩
    | smul c R _ h =>
      obtain ⟨w₁, hw₁, e₁⟩ := h
      exact ⟨c • w₁, Submodule.smul_mem _ c hw₁, by rw [map_smul, ← e₁, LinearMap.smul_apply]⟩
  obtain ⟨w', hw', e'⟩ := key _ hR
  refine ⟨w', hw', ?_⟩
  rw [← e', closedFlowIncl_towerE, closedFlowIncl_wordOp_glWord Ψ ρ hg u.2.1,
    closedFlowIncl_wordOp_glWord Ψ ρ hg u.2.1 (ModeLocalization.towerE (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) j
      w),
    closedFlowIncl_towerE, LinearMap.sub_apply, negWordOp_cons_eq_mul, negWordOp_append, mul_apply_eq_comp,
    negWordOp_cons_eq_mul, mul_apply_eq_comp]
  rfl

include hg in
/-- **A creation mode of the currents times a word in PBW order** is, as an operator on the reduction, a combination of
nonempty words in PBW order with at most one more letter. -/
theorem wordOp_cons_glWord_mem_span [IsStrictTotalOrder (Neg I q × ℤ) lt] {c : HookReduction p q Ψ × ℤ}
    (hc : c ∈ glCreation p q Ψ) (u : GlPBWWord p q Ψ lt) :
    ModeLocalization.wordOp (flowModule q g Ψ ρ 0) (c :: glWord p q Ψ u.1) ∈
      Submodule.span K (ModeLocalization.wordOp (flowModule q g Ψ ρ 0) ''
        ((fun u : GlPBWWord p q Ψ lt => glWord p q Ψ u.1) ''
          {u' | u' ≠ glPBWNil lt ∧ (glWord p q Ψ u'.1).length ≤ (glWord p q Ψ u.1).length + 1})) := by
  obtain ⟨x, m, hm, rfl⟩ := hc
  have hyc : ((⟨(.inr x.1, .inr x.2), (sub_self _).le⟩, m) : Neg I q × ℤ) ∈ glLetters q := ⟨hm, x.1, x.2, rfl⟩
  have hl := List.forall_mem_cons.mpr ⟨hyc, u.2.1⟩
  -- the word `Ê_ab(m) u` is a combination of words in PBW order
  have h := wordOp_glWord_mem_span Ψ ρ hg hl (negWordOp_mem_span_pbw_of q Ψ ρ
    (isLetterSubalgebra_glLetters (p := p) (Ψ := Ψ)) glLetters_subset lt hl) fun b hb => hb.1
  refine Submodule.span_mono ?_ h
  rintro _ ⟨b, hb, rfl⟩
  refine ⟨glWord p q Ψ b, ⟨⟨b, hb.1, hb.2.1⟩, ⟨fun h0 => ?_, ?_⟩, rfl⟩, rfl⟩
  · exact List.cons_ne_nil _ _ (hb.2.2.2 (congrArg Subtype.val h0))
  · simpa [glWord] using hb.2.2.1

variable [IsStrictTotalOrder (Neg I q × ℤ) lt]

/-- **The words `u e^k a` of the basis**: `(u, k, (a, ω)) ↦ (u e^k a, ω)`, a word in PBW order for the order of the
coinvariants. -/
def coinvWordMap (x : GlPBWWord p q Ψ lt × (Fin (twistData p q Ψ hq g).length → ℕ) × CoinvIdx p q Ψ g Ω lt) :
    {l : List (Neg I q × ℤ) // (∀ y ∈ l, y ∈ borelLetters q) ∧
      IsPBWWord (negOPE p q Ψ) (coinvLt (p := p) hq Ψ g lt) l} × Ω :=
  (⟨x.1.1 ++ rootWord hq Ψ x.2.1 ++ x.2.2.1.1, fun y hy => by
    rcases List.mem_append.mp hy with hy | hy
    · rcases List.mem_append.mp hy with hy | hy
      · exact glLetters_subset (x.1.2.1 y hy)
      · obtain ⟨j, rfl⟩ := mem_rootWord hq Ψ hy
        exact twistLetter_mem hq Ψ j
    · exact otherRootLetters_subset q g (x.2.2.1.2.1 y hy),
    isPBWWord_append_rootWord hq lt x.1.2.1 x.1.2.2 x.2.2.1.2.1 x.2.2.1.2.2 x.2.1⟩, x.2.2.2)

omit [Finite J] in
/-- The words `u e^k a` determine `(u, k, a)`. -/
theorem coinvWordMap_injective :
    Function.Injective (coinvWordMap (p := p) (Ψ := Ψ) (g := g) hq Ω lt) := by
  rintro ⟨u, k, a, ω⟩ ⟨u', k', a', ω'⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain ⟨e1, e2, e3⟩ := append_rootWord_inj hq u.2.1 u'.2.1 a.2.1 a'.2.1 (congrArg Subtype.val h1)
  have hω : ω = ω' := h2
  exact Prod.ext (Subtype.ext e1) (Prod.ext e2 (Prod.ext (Subtype.ext e3) hω))

omit [Finite J] in
/-- Every word in PBW order for the order of the coinvariants is a word `u e^k a`. -/
theorem coinvWordMap_surjective : Function.Surjective (coinvWordMap (p := p) (Ψ := Ψ) (g := g) hq Ω lt) := by
  rintro ⟨⟨b, hb, hpb⟩, ω⟩
  obtain ⟨u, k, a, rfl, hu, ha⟩ := exists_eq_append_rootWord hq lt hb hpb
  exact ⟨(⟨u, hu⟩, k, ⟨a, ha⟩, ω), rfl⟩

include hg in
/-- **The vectors `u · e^k [a · v_ω]` are the classes of the vectors `u e^k a · v_ω`.** -/
theorem wordOp_towerPow_coinvVec (x : GlPBWWord p q Ψ lt × (Fin (twistData p q Ψ hq g).length → ℕ) ×
      CoinvIdx p q Ψ g Ω lt) :
    ModeLocalization.wordOp (flowModule q g Ψ ρ 0) (glWord p q Ψ x.1.1)
        (ModeLocalization.towerPow (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) x.2.1 (coinvVec hq Ω v hvc lt x.2.2)) =
      closedFlowClass q g Ψ ρ ⟨negWordOp q Ψ ρ (coinvWordMap hq Ω lt x).1.1 (v (coinvWordMap hq Ω lt x).2),
        negWordOp_mem_closedFlow q Ψ ρ hq (coinvWordMap hq Ω lt x).1.2.1 (hvc _)⟩ := by
  refine closedFlowIncl_injective Ψ ρ hg ?_
  rw [closedFlowIncl_wordOp_glWord Ψ ρ hg x.1.2.1
    (ModeLocalization.towerPow (twistData p q Ψ hq g) (flowBundled q g Ψ ρ)
    x.2.1 (coinvVec hq Ω v hvc lt x.2.2)), closedFlowIncl_towerPow_coinvVec hq Ω v hvc lt hg,
    closedFlowIncl_closedFlowClass, ← negWordOp_append]
  simp only [coinvWordMap, List.append_assoc]

include hg in
/-- **The vectors `u · e^k [a · v_ω]` are linearly independent**, by the basis of the closed vectors for the order of
the coinvariants. -/
theorem linearIndependent_wordOp_towerPow
    (hb : ∀ (lt' : Neg I q × ℤ → Neg I q × ℤ → Prop) [IsStrictTotalOrder (Neg I q × ℤ) lt'],
      LinearIndependent K (fun bω : {l : List (Neg I q × ℤ) // (∀ y ∈ l, y ∈ borelLetters q) ∧
          IsPBWWord (negOPE p q Ψ) lt' l} × Ω => negWordOp q Ψ ρ bω.1.1 (v bω.2)) ∧
        Submodule.span K (Set.range fun bω : {l : List (Neg I q × ℤ) // (∀ y ∈ l, y ∈ borelLetters q) ∧
          IsPBWWord (negOPE p q Ψ) lt' l} × Ω => negWordOp q Ψ ρ bω.1.1 (v bω.2)) = closedFlow q g Ψ ρ) :
    LinearIndependent K fun x : GlPBWWord p q Ψ lt × (Fin (twistData p q Ψ hq g).length → ℕ) ×
        CoinvIdx p q Ψ g Ω lt =>
      ModeLocalization.wordOp (flowModule q g Ψ ρ 0) (glWord p q Ψ x.1.1)
        (ModeLocalization.towerPow (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) x.2.1 (coinvVec hq Ω v hvc lt x.2.2)) :=
          by
  have := isStrictTotalOrder_coinvLt (p := p) hq Ψ g lt
  obtain ⟨hli, -⟩ := hb (coinvLt (p := p) hq Ψ g lt)
  -- the basis vectors as closed vectors
  have hF := LinearIndependent.of_comp (closedFlow q g Ψ ρ).subtype (v := fun bω : {l : List (Neg I q × ℤ) //
      (∀ y ∈ l, y ∈ borelLetters q) ∧ IsPBWWord (negOPE p q Ψ) (coinvLt (p := p) hq Ψ g lt) l} × Ω =>
    (⟨negWordOp q Ψ ρ bω.1.1 (v bω.2), negWordOp_mem_closedFlow q Ψ ρ hq bω.1.2.1 (hvc bω.2)⟩ :
      closedFlow q g Ψ ρ)) hli
  have h1 := (hF.map' (closedFlowEquiv Ψ ρ hg).toLinearMap (closedFlowEquiv Ψ ρ hg).ker).comp _
    (coinvWordMap_injective hq Ω lt)
  convert h1 using 1
  funext x
  exact wordOp_towerPow_coinvVec hq Ω v hvc lt hg x

include hg in
/-- **The vectors `u · e^k [a · v_ω]` span the reduction.** -/
theorem span_wordOp_towerPow
    (hb : ∀ (lt' : Neg I q × ℤ → Neg I q × ℤ → Prop) [IsStrictTotalOrder (Neg I q × ℤ) lt'],
      LinearIndependent K (fun bω : {l : List (Neg I q × ℤ) // (∀ y ∈ l, y ∈ borelLetters q) ∧
          IsPBWWord (negOPE p q Ψ) lt' l} × Ω => negWordOp q Ψ ρ bω.1.1 (v bω.2)) ∧
        Submodule.span K (Set.range fun bω : {l : List (Neg I q × ℤ) // (∀ y ∈ l, y ∈ borelLetters q) ∧
          IsPBWWord (negOPE p q Ψ) lt' l} × Ω => negWordOp q Ψ ρ bω.1.1 (v bω.2)) = closedFlow q g Ψ ρ) :
    Submodule.span K (Set.range fun x : GlPBWWord p q Ψ lt × (Fin (twistData p q Ψ hq g).length → ℕ) ×
        CoinvIdx p q Ψ g Ω lt =>
      ModeLocalization.wordOp (flowModule q g Ψ ρ 0) (glWord p q Ψ x.1.1)
        (ModeLocalization.towerPow (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) x.2.1 (coinvVec hq Ω v hvc lt x.2.2))) =
      ⊤ := by
  have := isStrictTotalOrder_coinvLt (p := p) hq Ψ g lt
  obtain ⟨-, hsp⟩ := hb (coinvLt (p := p) hq Ψ g lt)
  set F : {l : List (Neg I q × ℤ) // (∀ y ∈ l, y ∈ borelLetters q) ∧
      IsPBWWord (negOPE p q Ψ) (coinvLt (p := p) hq Ψ g lt) l} × Ω → closedFlow q g Ψ ρ := fun bω =>
    ⟨negWordOp q Ψ ρ bω.1.1 (v bω.2), negWordOp_mem_closedFlow q Ψ ρ hq bω.1.2.1 (hvc bω.2)⟩ with hFdef
  -- the basis vectors span the closed vectors
  have hF : Submodule.span K (Set.range F) = ⊤ := by
    apply Submodule.map_injective_of_injective (closedFlow q g Ψ ρ).injective_subtype
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
    exact hsp
  have h2 : (Set.range fun x : GlPBWWord p q Ψ lt × (Fin (twistData p q Ψ hq g).length → ℕ) ×
        CoinvIdx p q Ψ g Ω lt =>
      ModeLocalization.wordOp (flowModule q g Ψ ρ 0) (glWord p q Ψ x.1.1)
        (ModeLocalization.towerPow (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) x.2.1 (coinvVec hq Ω v hvc lt x.2.2))) =
      Set.range (closedFlowClass q g Ψ ρ ∘ F) := by
    rw [← (coinvWordMap_surjective (p := p) (Ψ := Ψ) (g := g) hq Ω lt).range_comp]
    congr 1
    funext x
    exact wordOp_towerPow_coinvVec hq Ω v hvc lt hg x
  rw [h2, Set.range_comp, ← Submodule.map_span, hF, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (hg.closedFlowClass_bijective q Ψ ρ).2

include hg in
/-- **The hypotheses `IsCoinvFree` for the reduction with the twist data**, for the creation modes of the currents of
`𝔤𝔩(M|L)`, the words in their letters in PBW order for `lt`, and the classes `[a · v_ω]`. -/
theorem isCoinvFree_flowBundled
    (hb : ∀ (lt' : Neg I q × ℤ → Neg I q × ℤ → Prop) [IsStrictTotalOrder (Neg I q × ℤ) lt'],
      LinearIndependent K (fun bω : {l : List (Neg I q × ℤ) // (∀ y ∈ l, y ∈ borelLetters q) ∧
          IsPBWWord (negOPE p q Ψ) lt' l} × Ω => negWordOp q Ψ ρ bω.1.1 (v bω.2)) ∧
        Submodule.span K (Set.range fun bω : {l : List (Neg I q × ℤ) // (∀ y ∈ l, y ∈ borelLetters q) ∧
          IsPBWWord (negOPE p q Ψ) lt' l} × Ω => negWordOp q Ψ ρ bω.1.1 (v bω.2)) = closedFlow q g Ψ ρ) :
    ModeLocalization.IsCoinvFree (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) (glCreation p q Ψ) (coinvNa hq Ω v hvc lt)
      (fun u : GlPBWWord p q Ψ lt => glWord p q Ψ u.1) (glPBWNil lt) (coinvVec hq Ω v hvc lt) where
  letters u c hc := by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hy0, a, b, hab⟩ := u.2.1 y hy
    exact ⟨(a, b), y.2, hy0, by rw [glCurr_of_eq hab]⟩
  empty u := ⟨fun h => Subtype.ext (List.map_eq_nil_iff.mp h), fun h => by rw [h]; rfl⟩
  comm i j := by
    rw [towerE_twistData, towerE_twistData]
    exact commute_act_reductionRoot p Ψ hq (flowModule q g Ψ ρ 0) (twistPair hq Ψ i).1.2 _ _
  stable j w hw := (mem_coinvNa_iff hq Ω v hvc lt hg).mpr (by
    rw [closedFlowIncl_towerE hq hg j w]
    exact op_mem_coinvNaRep hq Ω v lt (twistLetter_mem_rootLetters hq Ψ g j) ((mem_coinvNa_iff hq Ω v hvc lt hg).mp hw))
  mem i := by
    have h : ModeLocalization.towerPow (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) 0 (coinvVec hq Ω v hvc lt i) ∈
        coinvNa hq Ω v hvc lt := Submodule.subset_span ⟨(0, i), rfl⟩
    convert h using 1
    rw [ModeLocalization.towerPow_zero]
    rfl
  span_na := rfl
  li := linearIndependent_wordOp_towerPow hq Ω v hvc lt hg hb
  span := span_wordOp_towerPow hq Ω v hvc lt hg hb
  creation c hc u := wordOp_cons_glWord_mem_span lt hg hc u
  filt j u w hw := by
    obtain ⟨w', hw', e⟩ := towerE_wordOp_sub_mem hq Ω v hvc lt hg j u hw
    -- the difference is the element `w'` of the filtration
    rw [← closedFlowIncl_injective Ψ ρ hg ((map_sub _ _ _).trans e)] at hw'
    exact hw'

include hg in
/-- **The coinvariants of `T(A)` for a basis of the closed vectors**, for the span `towerCreationSpan` of the creation
modes of the currents: the classes of the vectors `e^{-(K+1)} [a · v_ω]` are linearly independent and span. -/
theorem twistCoinv_towerCreationSpan
    (hb : ∀ (lt' : Neg I q × ℤ → Neg I q × ℤ → Prop) [IsStrictTotalOrder (Neg I q × ℤ) lt'],
      LinearIndependent K (fun bω : {l : List (Neg I q × ℤ) // (∀ y ∈ l, y ∈ borelLetters q) ∧
          IsPBWWord (negOPE p q Ψ) lt' l} × Ω => negWordOp q Ψ ρ bω.1.1 (v bω.2)) ∧
        Submodule.span K (Set.range fun bω : {l : List (Neg I q × ℤ) // (∀ y ∈ l, y ∈ borelLetters q) ∧
          IsPBWWord (negOPE p q Ψ) lt' l} × Ω => negWordOp q Ψ ρ bω.1.1 (v bω.2)) = closedFlow q g Ψ ρ) :
    LinearIndependent K (fun i : TwistIndex (p := p) g hq Ψ lt Ω =>
      Submodule.Quotient.mk (p := ModeLocalization.towerCreationSpan (twistData p q Ψ hq g) (flowBundled q g Ψ ρ)
        (glCreation p q Ψ)) (twistVector hq Ψ ρ (i.1 + 1) ⟨negWordOp q Ψ ρ i.2.1.1 (v i.2.2),
          negWordOp_mem_closedFlow q Ψ ρ hq (fun y hy => otherRootLetters_subset q g (i.2.1.2.1 y hy))
            (hvc i.2.2)⟩)) ∧
    Submodule.span K (Set.range fun i : TwistIndex (p := p) g hq Ψ lt Ω =>
      Submodule.Quotient.mk (p := ModeLocalization.towerCreationSpan (twistData p q Ψ hq g) (flowBundled q g Ψ ρ)
        (glCreation p q Ψ)) (twistVector hq Ψ ρ (i.1 + 1) ⟨negWordOp q Ψ ρ i.2.1.1 (v i.2.2),
          negWordOp_mem_closedFlow q Ψ ρ hq (fun y hy => otherRootLetters_subset q g (i.2.1.2.1 y hy))
            (hvc i.2.2)⟩)) = ⊤ :=
  ⟨(isCoinvFree_flowBundled hq Ω v hvc lt hg hb).linearIndependent_coinv,
    (isCoinvFree_flowBundled hq Ω v hvc lt hg hb).span_coinv⟩

end Coinv

end W1Infinity.BRST.Hook
