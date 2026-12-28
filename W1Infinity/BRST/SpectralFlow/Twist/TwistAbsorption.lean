module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistNegCoinv
public import W1Infinity.BRST.SpectralFlow.Twist.TwistDualLetters
public import W1Infinity.BRST.SpectralFlow.Twist.TwistLeadingEnergy
public import W1Infinity.BRST.SpectralFlow.Count.BiCount
public import W1Infinity.BRST.Representations.LocalDuality
public import W1Infinity.BRST.Twisting.CoinvBasis

/-!
# The leading map of the twist of the affine algebra of `𝔭`

Let `q = 0`, `g` a flow with `IsFlowShape q g`, `α = g q`, and `ρ` finite dimensional. Let `T(V)` be the twist of the
affine algebra `V` of `𝔭` with the letters (`twistNegModule`). This file constructs the leading map of `T(V)`: a linear
map `Θ` from `T(V)` to `ρ ⊗ F`, `F` the polynomials in the letters `biModes` of the two-sided table with `k = 0`, with
the properties that the twisted leading map of `T(A)` needs. The level `Ψ` is arbitrary.

* `absorptionMap`: **the map `Θ`.** The vectors `u · e^{-(K+1)} y_t` form a basis of `T(V)` (`isCoinvFree_negBundled`
  of `TwistNegCoinv`); `Θ` vanishes on those with `u ≠ 1`, and `Θ(e^{-(K+1)} y_t) = Λ_K θ(y_t)`, where
  `θ = flowLeading` and `Λ_K = dualTensor (dualExp K)` substitutes the dual letters (`TwistDualLetters`).
* `absorptionMap_negDiv_of_mem`: `Θ(e^{-(K+1)} y) = Λ_K θ(y)` for every `y` in the span `negNa` of the vectors
  `e^k y_t`. Here, and for the zero modes and the energy, the letters are ordered by blocks (`IsBlockOrder`).
* `absorptionMap_of_mem`, `absorptionMap_mem`: `Θ` vanishes on `𝔤̂T(V)`, and its values lie in `ρ ⊗ F`.
* `absorptionMap_act_zero`: **`Θ` transforms the zero modes of the currents of `𝔤𝔩(M|L)` into the action `lineOp`.**
* `absorptionMap_energy`: **`Θ` transforms the energy `E_T` into the weight of `ρ ⊗ F` plus
  `c₀' = (M - L) α(α - 1)/2`** (`twistShift`).
* `absorptionFamily`, `lineCharge`: the vectors `Θ(e^{-(K+1)} a v_ω)` of the basis property, for the indices `(K, a, ω)`
  of `TwistIndex`, and the charge `∑_a lineOp (a, a)` of `ρ ⊗ F`. The basis property of `Θ` (`absorptionMap_basis`) and
  the leading map of `T(V)` with all its properties (`exists_twistAbsorption`) are in `TwistAbsorptionBasis`.

*Proofs.*
1. The classes of the vectors `e^{-(K+1)} y_t` form a basis of the coinvariants `T(V)/𝔤̂T(V)` (`negCoinvBasis`, from
   `IsCoinvFree.linearIndependent_coinv` and `IsCoinvFree.span_coinv`), and `Θ` is defined on it. On the vectors
   `e^{-(K+1)} e^k y_t` the operator `e^k` lowers the exponents (`towerDiv_towerPow`), and `Λ_K` absorbs the free
   letters of the inverted letters (`dualTensor_root`); this gives the formula on `negNa`.
2. Zero modes. The commutator of an inverted letter `e_j` with `Ê_ab₍₀₎` is `-δ_{b u_j} Ê_{a,r₀}(-m_j)`, a letter of
   `𝔞` (`adOp_towerE_act_zero`), so the double commutators vanish and the Ore formula has two terms
   (`act_towerDiv_of_ad_ad`): `Ê_ab₍₀₎ e^{-(K+1)} y = e^{-(K+1)} Ê_ab₍₀₎ y - ∑_{j : u_j = b} (K_j + 1)
   e^{-(K+1+δ_j)} Ê_{a,r₀}(-m_j) y`. The zero modes and the letters of `𝔞` preserve `negNa` (`blockSpan`); the map `θ`
   is equivariant up to the constant `α (-1)^{|a|}` of the flow (`flowLeading_act_zero`) and multiplicative for the
   letters of `𝔞` on `negNa` (`flowLeading_op_of_mem_blockSpan`), and the identity `lineOp_comp_dualTensor` of the
   substitution matches the two sides. The vectors with `u ≠ 1` lie in `𝔤̂T(V)`, which the zero modes preserve
   (`act_zero_mem_negCreation`), so both sides vanish there.
3. Energy. `E_T e^{-(K+1)} y = e^{-(K+1)} E y + ∑_j (K_j + 1)(α - m_j) e^{-(K+1)} y` (`towerOp_towerDiv`); `E`
   preserves `negNa`, a span of words (`flowLineEnergy_mem_negNa`), `θ` maps `E` to the weight `flowFreeEnergy`
   (`flowLeading_energy`), `Λ_K` raises the weight by the degree of `B_K` (`modeEnergy_dualTensor`), and
   `∑_j (K_j + 1)(α - m_j)` is that degree plus `c₀'` (`sum_succ_mul_P`, from `sum_rootPairs_succ_mul`). `E_T`
   preserves `𝔤̂T(V)` (`negEnergy_mem_negCreation`).
4. Values. `θ` has values in the polynomials in the letters `flowModes` (`flowLeading_mem`), and `Λ_K` maps
   them into the table `biModes` (`dualTensor_mem_tensorIn`).
-/

@[expose] public section

noncomputable section

universe u w

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open scoped TensorProduct

variable {K : Type u} [Field K] [Algebra ℚ K] {I J : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {q : Fin n}


/-! ### Monomials of the twist data -/

section Monomials

variable {V : Type*} [AddCommGroup V] [Module K V] [VertexSuperAlgebra K V]

/-- **The monomial `e_j`** of a single exponent is the operator of the datum. -/
theorem towerPow_single (Ds : List (Twisting.TwistDatum K V)) (X : Twisting.BundledSignedModule.{w} K V)
    (hcomm : ∀ i j, Commute (Twisting.towerE Ds X i) (Twisting.towerE Ds X j)) (j : Fin Ds.length) :
    Twisting.towerPow Ds X (Pi.single j 1) = Twisting.towerE Ds X j := by
  have h := mul_ofFn_pow_prod (Twisting.towerE Ds X) hcomm j 0
  rw [zero_add] at h
  rw [Twisting.towerPow, ← h, show (List.ofFn fun i => Twisting.towerE Ds X i ^ (0 : Fin Ds.length → ℕ) i).prod = 1
    from Twisting.towerPow_zero Ds X, mul_one]

/-- **A denominator absorbs the operator of a datum**: `e^{-(k+1)}(e_j x) = e^{-(k+1-δ_j)} x`, which is zero for
`k_j = 0`. -/
theorem towerDiv_towerE (Ds : List (Twisting.TwistDatum K V)) (X : Twisting.BundledSignedModule.{w} K V)
    (hcomm : ∀ i j, Commute (Twisting.towerE Ds X i) (Twisting.towerE Ds X j)) (k : Fin Ds.length → ℕ)
    (j : Fin Ds.length) (x : X.carrier) : Twisting.towerDiv Ds X (k + 1) (Twisting.towerE Ds X j x) =
      if k j = 0 then 0 else Twisting.towerDiv Ds X ((k - Pi.single j 1) + 1) x := by
  rw [← towerPow_single Ds X hcomm j, Twisting.towerDiv_towerPow Ds X hcomm]
  have h0 : (Pi.single j 1 - (k + 1) : Fin Ds.length → ℕ) = 0 := funext fun i => by
    by_cases hi : i = j
    · subst hi; simp
    · simp [Pi.single_eq_of_ne hi]
  rw [h0, Twisting.towerPow_zero, one_apply_eq_self]
  split_ifs with hk
  · exact Twisting.towerDiv_eq_zero Ds X ⟨j, by simp [hk]⟩ x
  · congr 1
    funext i
    by_cases hi : i = j
    · subst hi; simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply, Pi.single_eq_same]; omega
    · simp [Pi.single_eq_of_ne hi]


omit [Algebra ℚ K] in
/-- The adjoint actions of two commuting operators commute. -/
theorem commute_adOp {M : Type*} [AddCommGroup M] [Module K M] {a b : Module.End K M} (h : Commute a b) :
    Commute (Twisting.adOp a) (Twisting.adOp b) := by
  refine LinearMap.ext fun T => ?_
  simp only [mul_apply_eq_comp, Twisting.adOp_apply]
  have e : a * b = b * a := h.eq
  have e1 : a * (b * T) = b * (a * T) := by rw [← mul_assoc, e, mul_assoc]
  have e2 : T * (b * a) = T * (a * b) := by rw [e]
  simp only [mul_sub, sub_mul, mul_assoc, e1, e2]
  abel

/-- **The iterated commutators of an operator with vanishing double commutators**: they vanish as soon as the sum of
the exponents is at least two. -/
theorem towerAd_apply_eq_zero (Ds : List (Twisting.TwistDatum K V)) (X : Twisting.BundledSignedModule.{w} K V)
    (hcomm : ∀ i j, Commute (Twisting.towerE Ds X i) (Twisting.towerE Ds X j)) {A : Module.End K X.carrier}
    (h2 : ∀ i j, Twisting.adOp (Twisting.towerE Ds X i) (Twisting.adOp (Twisting.towerE Ds X j) A) = 0)
    (I : Fin Ds.length → ℕ) (hI : 2 ≤ ∑ j, I j) : Twisting.towerAd Ds X I A = 0 := by
  have hc : ∀ i j, Commute (Twisting.adOp (Twisting.towerE Ds X i)) (Twisting.adOp (Twisting.towerE Ds X j)) :=
    fun i j => commute_adOp (hcomm i j)
  -- `I = I' + δ_a + δ_b`
  obtain ⟨a, ha⟩ : ∃ a, I a ≠ 0 := by
    by_contra h
    push Not at h
    simp [h] at hI
  have e1 : I = (I - Pi.single a 1) + Pi.single a 1 := funext fun t => by
    by_cases ht : t = a
    · subst ht; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
    · simp [Pi.single_eq_of_ne ht]
  have hs : ∑ j, (I - Pi.single a 1 : Fin Ds.length → ℕ) j + 1 = ∑ j, I j := by
    conv_rhs => rw [e1]
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, ite_true]
  obtain ⟨b, hb⟩ : ∃ b, (I - Pi.single a 1 : Fin Ds.length → ℕ) b ≠ 0 := by
    by_contra h
    push Not at h
    simp only [h, Finset.sum_const_zero, zero_add] at hs
    omega
  have e2 : I - Pi.single a 1 = (I - Pi.single a 1 - Pi.single b 1) + Pi.single b 1 := funext fun t => by
    by_cases ht : t = b
    · subst ht; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same] at hb ⊢; omega
    · simp [Pi.single_eq_of_ne ht]
  set I' := I - Pi.single a 1 - Pi.single b 1
  have e3 : Twisting.towerAd Ds X I = Twisting.adOp (Twisting.towerE Ds X a) *
      (Twisting.adOp (Twisting.towerE Ds X b) * Twisting.towerAd Ds X I') := by
    rw [Twisting.towerAd, Twisting.towerAd, mul_ofFn_pow_prod _ hc b I', ← e2, mul_ofFn_pow_prod _ hc a, ← e1]
  have hP : Commute (Twisting.adOp (Twisting.towerE Ds X a) * Twisting.adOp (Twisting.towerE Ds X b))
      (Twisting.towerAd Ds X I') := Commute.list_prod_right _ _ fun y hy => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
    exact ((hc a j).mul_left (hc b j)).pow_right _
  rw [e3, ← mul_assoc, hP.eq, mul_apply_eq_comp, mul_apply_eq_comp, h2, map_zero]


/-- The iterated commutator with a single exponent is the commutator with the operator of the datum. -/
theorem towerAd_single (Ds : List (Twisting.TwistDatum K V)) (X : Twisting.BundledSignedModule.{w} K V)
    (hcomm : ∀ i j, Commute (Twisting.towerE Ds X i) (Twisting.towerE Ds X j)) (j : Fin Ds.length) :
    Twisting.towerAd Ds X (Pi.single j 1) = Twisting.adOp (Twisting.towerE Ds X j) := by
  have h := mul_ofFn_pow_prod (fun i => Twisting.adOp (Twisting.towerE Ds X i))
    (fun a b => commute_adOp (hcomm a b)) j 0
  rw [zero_add] at h
  rw [Twisting.towerAd, ← h, show (List.ofFn fun i => Twisting.adOp (Twisting.towerE Ds X i) ^
    (0 : Fin Ds.length → ℕ) i).prod = 1 from Twisting.towerAd_zero Ds X, mul_one]

/-- **The Ore formula for an operator with vanishing double commutators**:
`a₍ₙ₎(e^{-k} x) = e^{-k}(a₍ₙ₎ x) + ∑_j k_j e^{-k-δ_j}([e_j, a₍ₙ₎] x)`. -/
theorem act_towerDiv_of_ad_ad (Ds : List (Twisting.TwistDatum K V)) (X : Twisting.BundledSignedModule.{w} K V)
    (hcomm : ∀ i j, Commute (Twisting.towerE Ds X i) (Twisting.towerE Ds X j)) (n : ℤ) (a : V)
    (h2 : ∀ i j, Twisting.adOp (Twisting.towerE Ds X i) (Twisting.adOp (Twisting.towerE Ds X j) (X.mod.act n a)) = 0)
    (k : Fin Ds.length → ℕ) (x : X.carrier) :
    (Twisting.twistTower Ds X).mod.act n a (Twisting.towerDiv Ds X k x) =
      Twisting.towerDiv Ds X k (X.mod.act n a x) + ∑ j, (k j : K) • Twisting.towerDiv Ds X (k + Pi.single j 1)
        (Twisting.adOp (Twisting.towerE Ds X j) (X.mod.act n a) x) := by
  classical
  rw [Twisting.twistTower_act_towerDiv_of_box Ds X n a 2 (fun I ⟨j, hj⟩ => towerAd_apply_eq_zero Ds X hcomm h2 I
    (hj.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)))) k x]
  set T : Finset (Fin Ds.length → ℕ) := insert 0 (Finset.univ.image fun j => Pi.single j 1)
  have hTS : T ⊆ Fintype.piFinset fun _ : Fin Ds.length => Finset.range 2 := by
    intro I hI
    rw [Fintype.mem_piFinset]
    intro i
    rcases Finset.mem_insert.mp hI with rfl | hI
    · simp
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hI
      by_cases hij : i = j
      · subst hij; simp
      · simp [Pi.single_eq_of_ne hij]
  -- the terms with at least two commutators vanish
  rw [← Finset.sum_subset hTS fun I hI hIT => ?_]
  · rw [Finset.sum_insert, Finset.sum_image]
    · congr 1
      · simp [Twisting.towerAd_zero]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [towerAd_single Ds X hcomm j]
        congr 1
        rw [Finset.prod_eq_single j (fun i _ hij => by simp [Pi.single_eq_of_ne hij])
          (fun h => absurd (Finset.mem_univ j) h)]
        simp
    · intro i _ j _ h
      have := congrFun h i
      by_contra hij
      simp [Pi.single_eq_of_ne hij] at this
    · intro h
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h
      have := congrFun hj j
      simp at this
  · -- an element of the box outside `T` has at least two exponents `1`
    have hI1 : ∀ i, I i < 2 := fun i => Finset.mem_range.mp (Fintype.mem_piFinset.mp hI i)
    have h2' : 2 ≤ ∑ i, I i := by
      by_contra hlt
      push Not at hlt
      obtain ⟨j, hj⟩ : ∃ j, I j ≠ 0 := by
        by_contra h
        push Not at h
        exact hIT (Finset.mem_insert.mpr (Or.inl (funext h)))
      refine hIT (Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, funext fun i => ?_⟩)))
      by_cases hij : i = j
      · subst hij
        have := hI1 i
        simp only [Pi.single_eq_same]
        omega
      · have h3 := Finset.add_le_sum (f := I) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i) (Finset.mem_univ j) hij
        rw [Pi.single_eq_of_ne hij]
        omega
    rw [towerAd_apply_eq_zero Ds X hcomm h2 I h2', LinearMap.zero_apply, ← Twisting.towerDivLin_apply, map_zero,
      smul_zero]
end Monomials

/-! ### The leading map on the block words -/

section Block

variable (hq : (q : ℕ) = 0) (Ψ : K) (g : Fin n → ℕ) (ρ : GlRep K (rowParity (n := n) p) J)

include hq in
/-- **The leading map of a letter of `𝔞` times a block word**: the free letter `y_a` times the leading map. -/
theorem flowLeading_op_of_mem_blockSpan {e : Neg I q × ℤ} (he : e ∈ rootLetters q) {v : NegExt q Ψ ρ}
    (hv : v ∈ blockSpan q Ψ ρ) :
    flowLeading q g Ψ ρ (Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl e.1) e.2 v) =
      flowTensorOp g (innerRep ρ) e.1.1 e.2 (flowLeading q g Ψ ρ v) := by
  rw [blockSpan] at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨l, hl, rfl⟩ := hv
    have hw : IsBlockWord (lettersKind q) (l.map fun x => ((ofLex x).2, (ofLex x).1)) := by
      refine ⟨fun x hx => ?_, ?_⟩
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact hl.1 y hy
      · rw [List.map_map]
        exact hl.2
    have hw' : IsBlockWord (lettersKind q) ((.inl e.1, e.2) :: l.map fun x => ((ofLex x).2, (ofLex x).1)) := by
      have hk1 : lettersKind q (.inl e.1 : Neg I q ⊕ J) = 1 := negKind_of_mem_rootLetters hq he
      refine ⟨List.forall_mem_cons.mpr ⟨⟨he.1, by rw [hk1]; exact one_ne_zero⟩, hw.1⟩, ?_⟩
      rw [List.map_cons, List.pairwise_cons]
      refine ⟨fun k hk => ?_, hw.2⟩
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hk
      rw [hk1]
      exact Nat.one_le_iff_ne_zero.mpr (hw.1 z hz).2
    have e1 : Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl e.1) e.2
        (Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (l.map fun x => ((ofLex x).2, (ofLex x).1))) =
        Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ))
          ((.inl e.1, e.2) :: l.map fun x => ((ofLex x).2, (ofLex x).1)) :=
      rfl
    rw [lword_eq_word, flowLeading_apply, flowLeading_apply, e1, (isLeading_hookPoly q Ψ ρ).word _ hw',
      (isLeading_hookPoly q Ψ ρ).word _ hw, List.map_cons, Voa.word_cons, id_eq, flowPoly_op _ _ _ _ _ he.1,
      flowLetter_inl]
  | zero => simp only [map_zero]
  | add v w _ _ h1 h2 => simp only [map_add, h1, h2]
  | smul c v _ h => simp only [map_smul, h]

end Block

/-! ### The leading map on the basis of the coinvariants -/

section Map

variable (hq : (q : ℕ) = 0) (Ψ : K) (g : Fin n → ℕ) (ρ : GlRep K (rowParity (n := n) p) J)
  (lt : Neg I q × ℤ → Neg I q × ℤ → Prop) [IsStrictTotalOrder (Neg I q × ℤ) lt]
  {γ : Type} [LinearOrder γ] (g₀ : Letter (Neg I q ⊕ J) → γ) (hg₀ : Function.Injective g₀)

/-- The list of the inverted letters and the list of the twist data have the same length. -/
theorem length_rootPairs : (rootPairs p (g q)).length = (negTwistData (p := p) q Ψ g).length := by
  rw [negTwistData_eq, List.length_map]
  rfl

/-- **The exponents of the dual letters** for exponents of the twist data. -/
abbrev dualExp (k : Fin (negTwistData (p := p) q Ψ g).length → ℕ) : Fin (rootPairs p (g q)).length → ℕ :=
  k ∘ Fin.cast (length_rootPairs Ψ g)

/-- **The span `𝔤̂T(V)`** as the span of the images of the creation modes of the currents in the tower. -/
abbrev negCreation : Submodule K (Twisting.twistTower (negTwistData q Ψ g) (negBundled q g Ψ ρ)).carrier :=
  Twisting.towerCreationSpan (negTwistData q Ψ g) (negBundled q g Ψ ρ) (negGlCreation p q Ψ)

/-- **The basis of the coinvariants `T(V)/𝔤̂T(V)`**: the classes of the vectors `e^{-(K+1)} y_t`. -/
def negCoinvBasis : Module.Basis ((Fin (negTwistData (p := p) q Ψ g).length → ℕ) × NegIdx hq Ψ g ρ lt g₀ hg₀) K
    ((Twisting.twistTower (negTwistData q Ψ g) (negBundled q g Ψ ρ)).carrier ⧸ negCreation Ψ g ρ) :=
  Module.Basis.mk (isCoinvFree_negBundled hq Ψ g ρ lt g₀ hg₀).linearIndependent_coinv
    (isCoinvFree_negBundled hq Ψ g ρ lt g₀ hg₀).span_coinv.ge

/-- **The value of the leading map on `e^{-(K+1)} v` for `v` in `negNa`** (`absorptionMap_negDiv_of_mem`): the
substitution `Λ_K` of the dual letters, applied to the leading map `flowLeading` of `v`. -/
def absorptionValue (k : Fin (negTwistData (p := p) q Ψ g).length → ℕ) (v : NegExt q Ψ ρ) :
    (J →₀ K) ⊗[K] LineFree K n p :=
  dualTensor K n p (g q) (dualExp Ψ g k) (flowLeading q g Ψ ρ v)

/-- **The leading map `Θ` of `T(V)`**: it vanishes on `𝔤̂T(V)` and maps the class of `e^{-(K+1)} y_t` to
`Λ_K (flowLeading y_t)`. -/
def absorptionMap :
    (Twisting.twistTower (negTwistData q Ψ g) (negBundled q g Ψ ρ)).carrier →ₗ[K] (J →₀ K) ⊗[K] LineFree K n p :=
  (negCoinvBasis hq Ψ g ρ lt g₀ hg₀).constr K
    (fun x => absorptionValue Ψ g ρ x.1 (negVec hq Ψ g ρ lt g₀ hg₀ x.2)) ∘ₗ (negCreation Ψ g ρ).mkQ

/-- **The leading map on the vectors `e^{-(K+1)} y_t`.** -/
theorem absorptionMap_towerDiv (k : Fin (negTwistData (p := p) q Ψ g).length → ℕ) (t : NegIdx hq Ψ g ρ lt g₀ hg₀) :
    absorptionMap hq Ψ g ρ lt g₀ hg₀ (Twisting.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ) (k + 1)
      (negVec hq Ψ g ρ lt g₀ hg₀ t)) = absorptionValue Ψ g ρ k (negVec hq Ψ g ρ lt g₀ hg₀ t) := by
  rw [absorptionMap, LinearMap.comp_apply, Submodule.mkQ_apply]
  have h := (negCoinvBasis hq Ψ g ρ lt g₀ hg₀).constr_basis K
    (fun x => absorptionValue Ψ g ρ x.1 (negVec hq Ψ g ρ lt g₀ hg₀ x.2)) (k, t)
  rw [negCoinvBasis, Module.Basis.mk_apply] at h
  exact h

/-- **The leading map vanishes on `𝔤̂T(V)`.** -/
theorem absorptionMap_of_mem {v : (Twisting.twistTower (negTwistData q Ψ g) (negBundled q g Ψ ρ)).carrier}
    (hv : v ∈ negCreation Ψ g ρ) : absorptionMap hq Ψ g ρ lt g₀ hg₀ v = 0 := by
  rw [absorptionMap, LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hv, map_zero]

/-- The pair of the twist datum at a position is the inverted letter at this position of `rootPairs`. -/
theorem twistPair_negCast (j : Fin (negTwistData (p := p) q Ψ g).length) :
    twistPair hq Ψ (negCast hq Ψ g j) = (rootPairs p (g q)).get (Fin.cast (length_rootPairs Ψ g).symm j) :=
  rfl

/-- **The free letter of an inverted letter**: the operator of `e_j` on `ρ ⊗ F` is the multiplication by `y_u₍₋ₘ₎`,
without a sign, since `u` is even. -/
theorem flowTensorOp_twistLetter (j : Fin (negTwistData (p := p) q Ψ g).length) :
    flowTensorOp g (innerRep ρ) (twistLetter hq Ψ (negCast hq Ψ g j)).1.1 (twistLetter hq Ψ (negCast hq Ψ g j)).2 =
      TensorProduct.map LinearMap.id (Voa.op (commOPE K (linePar n p))
        (.inr (.inr ((rootPairs p (g q)).get (Fin.cast (length_rootPairs Ψ g).symm j)).1.1))
        (-(((rootPairs p (g q)).get (Fin.cast (length_rootPairs Ψ g).symm j)).2 : ℤ))) := by
  have hm := (twistPair_bounds hq Ψ (negCast hq Ψ g j)).1
  rw [← twistPair_negCast hq Ψ g j]
  refine LinearMap.ext fun z => ?_
  rw [flowTensorOp_apply]
  have hf : flowFree g (twistLetter hq Ψ (negCast hq Ψ g j)).1.1 (twistLetter hq Ψ (negCast hq Ψ g j)).2 =
      some (.inr (.inr (twistPair hq Ψ (negCast hq Ψ g j)).1.1), -((twistPair hq Ψ (negCast hq Ψ g j)).2 : ℤ)) := by
    simp only [twistLetter, flowFree]
    rw [ite_eq_left ⟨by omega, hq⟩]
  rw [hf, Option.elim_some]
  have hs : (innerRep ρ).signOp (linePar n p (.inr (.inr (twistPair hq Ψ (negCast hq Ψ g j)).1.1))) =
      LinearMap.id := LinearMap.ext fun u => by
    rw [linePar_inr_inr, (twistPair hq Ψ (negCast hq Ψ g j)).1.2, GlRep.signOp_even]
    rfl
  rw [letterOp, hs]

/-- **The vectors `e^{-k} v` of `T(V)`**, as a linear map on `V`. -/
def negDiv (k : Fin (negTwistData (p := p) q Ψ g).length → ℕ) :
    NegExt q Ψ ρ →ₗ[K] (Twisting.twistTower (negTwistData q Ψ g) (negBundled q g Ψ ρ)).carrier :=
  Twisting.towerDivLin (negTwistData q Ψ g) (negBundled q g Ψ ρ) k

/-- **The monomials `e^k` on `V`.** -/
def negPow (k : Fin (negTwistData (p := p) q Ψ g).length → ℕ) : Module.End K (NegExt q Ψ ρ) :=
  Twisting.towerPow (negTwistData q Ψ g) (negBundled q g Ψ ρ) k

/-- The monomials `e^k` on the vectors `y_t` are the words `e^k a c`. -/
theorem negPow_negVec (k : Fin (negTwistData (p := p) q Ψ g).length → ℕ) (t : NegIdx hq Ψ g ρ lt g₀ hg₀) :
    negPow Ψ g ρ k (negVec hq Ψ g ρ lt g₀ hg₀ t) = negWordOp q Ψ ρ (rootWord hq Ψ (negExp hq Ψ g k) ++ t.1.1)
      (lword ((negOPE p q Ψ).extend (negRep q Ψ ρ)) t.2.1) :=
  towerPow_negVec hq Ψ g ρ lt g₀ hg₀ k t

/-- `negNa` is the span of the vectors `e^k y_t`. -/
theorem negNa_eq_span : negNa hq Ψ g ρ lt g₀ hg₀ = Submodule.span K (Set.range fun x :
    (Fin (negTwistData (p := p) q Ψ g).length → ℕ) × NegIdx hq Ψ g ρ lt g₀ hg₀ =>
      negPow Ψ g ρ x.1 (negVec hq Ψ g ρ lt g₀ hg₀ x.2)) :=
  (span_towerPow_negVec hq Ψ g ρ lt g₀ hg₀).symm

include hq in
/-- **The leading map on the vectors `e^{-(K+1)} x` with `x` in `negNa`**: it is the substitution `Λ_K` of the leading
map of `x`. For `x = e^k y_t` the denominator absorbs `e^k`, and the substitution absorbs the free letters of the
inverted letters. -/
theorem absorptionMap_negDiv_of_mem (hb : IsBlockOrder (I := I) J q g₀) {v : NegExt q Ψ ρ}
    (hv : v ∈ negNa hq Ψ g ρ lt g₀ hg₀) (k : Fin (negTwistData (p := p) q Ψ g).length → ℕ) :
    absorptionMap hq Ψ g ρ lt g₀ hg₀ (negDiv Ψ g ρ (k + 1) v) = absorptionValue Ψ g ρ k v := by
  have hcomm := commute_towerE_negTwistData hq Ψ g ρ
  -- the claim for the vectors `e^{k'} y_t`, by induction on `k'`
  have key : ∀ (k' : Fin (negTwistData (p := p) q Ψ g).length → ℕ) (t : NegIdx hq Ψ g ρ lt g₀ hg₀)
      (k : Fin (negTwistData (p := p) q Ψ g).length → ℕ),
      absorptionMap hq Ψ g ρ lt g₀ hg₀ (negDiv Ψ g ρ (k + 1) (negPow Ψ g ρ k' (negVec hq Ψ g ρ lt g₀ hg₀ t))) =
        absorptionValue Ψ g ρ k (negPow Ψ g ρ k' (negVec hq Ψ g ρ lt g₀ hg₀ t)) := by
    intro k' t
    induction k' using exponent_induction with
    | h0 =>
      intro k
      have e0 : negPow Ψ g ρ 0 (negVec hq Ψ g ρ lt g₀ hg₀ t) = negVec hq Ψ g ρ lt g₀ hg₀ t := by
        rw [negPow, Twisting.towerPow_zero]
        rfl
      rw [e0]
      exact absorptionMap_towerDiv hq Ψ g ρ lt g₀ hg₀ k t
    | hs k' j ih =>
      intro k
      set w := negPow Ψ g ρ k' (negVec hq Ψ g ρ lt g₀ hg₀ t)
      have hw : w ∈ negNa hq Ψ g ρ lt g₀ hg₀ := by
        rw [negNa_eq_span]
        exact Submodule.subset_span ⟨(k', t), rfl⟩
      set e := twistLetter hq Ψ (negCast hq Ψ g j)
      have e1 : negPow Ψ g ρ (k' + Pi.single j 1) (negVec hq Ψ g ρ lt g₀ hg₀ t) =
          Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl e.1) e.2 w := by
        have h1 := mul_ofFn_pow_prod (Twisting.towerE (negTwistData q Ψ g) (negBundled q g Ψ ρ)) hcomm j k'
        rw [towerE_negTwistData hq] at h1
        rw [negPow, Twisting.towerPow, ← h1]
        rfl
      -- the leading map of `e_j w` is the free letter of `e_j` times the leading map of `w`
      have e4 : flowLeading q g Ψ ρ (Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl e.1) e.2 w) =
          TensorProduct.map LinearMap.id (Voa.op (commOPE K (linePar n p))
            (.inr (.inr ((rootPairs p (g q)).get (Fin.cast (length_rootPairs Ψ g).symm j)).1.1))
            (-(((rootPairs p (g q)).get (Fin.cast (length_rootPairs Ψ g).symm j)).2 : ℤ))) (flowLeading q g Ψ ρ w) := by
        rw [← flowTensorOp_twistLetter hq Ψ g ρ j]
        exact flowLeading_op_of_mem_blockSpan hq Ψ g ρ (twistLetter_mem_rootLetters hq Ψ g _)
          (negNa_le_blockSpan hq Ψ g ρ lt g₀ hg₀ hb hw)
      -- the denominator absorbs `e_j`
      have e3 : negDiv Ψ g ρ (k + 1) (Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl e.1) e.2 w) =
          if k j = 0 then 0 else negDiv Ψ g ρ ((k - Pi.single j 1) + 1) w := by
        have h1 := towerDiv_towerE (negTwistData q Ψ g) (negBundled q g Ψ ρ) hcomm k j w
        rw [towerE_negTwistData hq] at h1
        exact h1
      rw [e1, e3, absorptionValue, e4, dualTensor_root]
      have e2 : dualExp Ψ g k (Fin.cast (length_rootPairs Ψ g).symm j) = k j := rfl
      rw [e2]
      split_ifs with hk
      · exact map_zero _
      · refine (ih (k - Pi.single j 1)).trans ?_
        rw [absorptionValue]
        congr 2
        funext i
        simp only [dualExp, Function.comp_apply, Pi.sub_apply]
        congr 1
        by_cases hi : i = Fin.cast (length_rootPairs Ψ g).symm j
        · subst hi
          simp
        · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne fun h => hi (by rw [← h]; rfl)]
  rw [negNa_eq_span] at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨x, rfl⟩ := hv
    exact key x.1 x.2 k
  | zero => rw [map_zero, map_zero, absorptionValue, map_zero, map_zero]
  | add v w _ _ h1 h2 =>
    rw [map_add, map_add, h1, h2, absorptionValue, absorptionValue, absorptionValue, map_add, map_add]
  | smul c v _ h =>
    rw [map_smul, map_smul, h, absorptionValue, absorptionValue, map_smul, map_smul]

/-! ### The zero modes of the currents -/

/-- **The commutator of an inverted letter with a zero mode of the currents**:
`[e_j, Ê_ab₍₀₎] = -δ_{b u_j} Ê_{a,r₀}₍P_j₎` on `V`, where `P_j = α - m_j` is the flowed mode of `e_j`. -/
theorem adOp_towerE_act_zero (j : Fin (negTwistData (p := p) q Ψ g).length) (x : I × I) :
    Twisting.adOp (Twisting.towerE (negTwistData q Ψ g) (negBundled q g Ψ ρ) j)
        ((negBundled q g Ψ ρ).mod.act 0 (innerCurr p q Ψ x)) =
      -(negBundled q g Ψ ρ).mod.act ((negTwistData (p := p) q Ψ g).get j).P
        (if x.2 = (twistPair hq Ψ (negCast hq Ψ g j)).1.1 then rootCurr p q Ψ x.1 else 0) := by
  refine LinearMap.ext fun v => ?_
  set um := twistPair hq Ψ (negCast hq Ψ g j)
  have hd := negTwistData_get hq Ψ g j
  have hX : proj (𝕜 := K) (rowParity p (Sum.inr x.1 : Row n I) + rowParity p (Sum.inr x.2 : Row n I))
      (innerCurr p q Ψ x) = innerCurr p q Ψ x := neg_homog (K := K) p q Ψ (.inr x.1) (.inr x.2)
  have he := proj_rootCurr (p := p) q Ψ um.1.2
  have hz := (negBundled q g Ψ ρ).mod.zero_act hX he ((g q : ℤ) - um.2) v
  rw [Parity.koszulSign_even_right, one_smul] at hz
  -- the simple pole of `Ê_ab` and `Ê_{u r₀}` is `δ_{bu} Ê_{a r₀}`
  have hp : prod (𝕜 := K) 0 (innerCurr p q Ψ x) (rootCurr p q Ψ um.1.1) =
      if x.2 = um.1.1 then rootCurr p q Ψ x.1 else 0 := by
    have h1 := neg_zero (K := K) p q Ψ (x := (.inr x.1, .inr x.2)) (y := (.inr um.1.1, .inl q))
      (sub_self _).le (sub_self _).le
    have h2 : ¬((Sum.inl q : Row n I) = Sum.inr x.1) := Sum.inl_ne_inr
    simp only [h2, ite_false, smul_zero, sub_zero, Sum.inr.injEq] at h1
    exact h1
  rw [Twisting.adOp_apply, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, Twisting.towerE, hd]
  change (negBundled q g Ψ ρ).mod.act ((g q : ℤ) - um.2) (rootCurr p q Ψ um.1.1)
      ((negBundled q g Ψ ρ).mod.act 0 (innerCurr p q Ψ x) v) -
    (negBundled q g Ψ ρ).mod.act 0 (innerCurr p q Ψ x)
      ((negBundled q g Ψ ρ).mod.act ((g q : ℤ) - um.2) (rootCurr p q Ψ um.1.1) v) = _
  rw [hz, hp]
  change _ = -(negBundled q g Ψ ρ).mod.act ((g q : ℤ) - um.2) (if x.2 = um.1.1 then rootCurr p q Ψ x.1 else 0) v
  abel

/-- The flowed mode `α - m` of the current `Ê_{a,r₀}` acts on `V` by the creation operator `Ê_{a,r₀}(-m)`. -/
theorem act_rootCurr (a : I) (m : ℕ) :
    (negBundled q g Ψ ρ).mod.act ((g q : ℤ) - m) (rootCurr p q Ψ a) =
      Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl ⟨(.inr a, .inl q), (sub_self _).le⟩) (-(m : ℤ)) := by
  refine LinearMap.ext fun (v : NegExt q Ψ ρ) => ?_
  have hd : deg q ((.inr a : Row n I), (.inl q : Row n I)) ≤ 0 := (sub_self _).le
  change (flowAct q g Ψ ρ).act ((g q : ℤ) - m) (neg p q Ψ (.inr a) (.inl q)) v = _
  rw [flowAct_neg q g Ψ ρ hd, negIncl_neg q Ψ ρ hd, Voa.prod_gen]
  have hrs : (Sum.inr a : Row n I) ≠ Sum.inl q := Sum.inr_ne_inl
  simp only [hrs, ite_false, ite_self, add_zero]
  congr 1
  simp only [rowFlow, Sum.elim_inr, Sum.elim_inl]
  exact congrArg _ (by ring)

include hq in
/-- **The double commutators of the inverted letters with a zero mode of the currents vanish**: the commutator is a
letter of `𝔞`, which commutes with the inverted letters. -/
theorem adOp_adOp_act_zero (x : I × I) (i j : Fin (negTwistData (p := p) q Ψ g).length) :
    Twisting.adOp (Twisting.towerE (negTwistData q Ψ g) (negBundled q g Ψ ρ) i)
      (Twisting.adOp (Twisting.towerE (negTwistData q Ψ g) (negBundled q g Ψ ρ) j)
        ((negBundled q g Ψ ρ).mod.act 0 (innerCurr p q Ψ x))) = 0 := by
  rw [adOp_towerE_act_zero hq, map_neg, neg_eq_zero, negTwistData_get hq Ψ g j]
  split_ifs with h
  · -- a letter of `𝔞` commutes with `e_i`
    change Twisting.adOp _ ((negBundled q g Ψ ρ).mod.act ((g q : ℤ) - (twistPair hq Ψ (negCast hq Ψ g j)).2)
      (rootCurr p q Ψ x.1)) = 0
    rw [Twisting.adOp_apply, sub_eq_zero]
    have hi := twistLetter_mem_rootLetters hq Ψ g (negCast hq Ψ g i)
    have hm := (twistPair_bounds hq Ψ (negCast hq Ψ g j)).1
    have hc := op_mul_op_of_neg q Ψ ρ (x := twistLetter hq Ψ (negCast hq Ψ g i))
      (y := (⟨(.inr x.1, .inl q), (sub_self _).le⟩, -((twistPair hq Ψ (negCast hq Ψ g j)).2 : ℤ))) hi.1 (by
        dsimp only; omega)
    rw [par_twistLetter, Parity.koszulSign_even_left, one_smul] at hc
    have h0 : (negOPE p q Ψ).lin (twistLetter hq Ψ (negCast hq Ψ g i)).1 ⟨(.inr x.1, .inl q), (sub_self _).le⟩ = 0 := by
      refine Finsupp.ext fun c => ?_
      by_contra hc'
      have h1 := mem_support_glBracket (mem_support_glBracket_of_mem (Finsupp.mem_support_iff.mpr hc'))
      simp only [twistLetter] at h1
      rcases h1 with ⟨h2, -⟩ | ⟨h2, -⟩ <;> simp at h2
    rw [h0, map_zero, add_zero] at hc
    rw [towerE_negTwistData hq, act_rootCurr]
    exact hc
  · rw [map_zero, map_zero]

/-- The leading map on the vectors `e^{-(K+1)} x` with `x` in `negNa`, for the vectors of the tower. -/
theorem absorptionMap_towerDiv_of_mem (hb : IsBlockOrder (I := I) J q g₀) {v : NegExt q Ψ ρ}
    (hv : v ∈ negNa hq Ψ g ρ lt g₀ hg₀) (k : Fin (negTwistData (p := p) q Ψ g).length → ℕ) :
    absorptionMap hq Ψ g ρ lt g₀ hg₀ (Twisting.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ) (k + 1) v) =
      absorptionValue Ψ g ρ k v :=
  absorptionMap_negDiv_of_mem hq Ψ g ρ lt g₀ hg₀ hb hv k

variable (K p q) in
/-- The constant of the flow in the zero mode of the current `Ê_ab`: `δ_ab α (-1)^{|a|}`. -/
abbrev flowConst (x : I × I) : K := if x.1 = x.2 then (g q : K) * sgn K (p x.1) else 0

/-- **The zero mode of a current on `V`**: the zero mode of the generator plus the constant of the flow. -/
theorem flowAct_zero_innerCurr (x : I × I) (w : NegExt q Ψ ρ) :
    (flowAct q g Ψ ρ).act 0 (innerCurr p q Ψ x) w =
      Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl ⟨(.inr x.1, .inr x.2), (sub_self _).le⟩) 0 w +
        flowConst K p q g x • w := by
  rw [flowAct_innerCurr, hookExtCurrents_prod, flowConst]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.2 h2
  · exact absurd ⟨rfl, h2⟩ h1
  · rw [zero_smul]

include hq in
/-- **The zero modes of the currents preserve `negNa`.** -/
theorem act_zero_mem_negNa (hb : IsBlockOrder (I := I) J q g₀) (x : I × I) {w : NegExt q Ψ ρ}
    (hw : w ∈ negNa hq Ψ g ρ lt g₀ hg₀) :
    (negBundled q g Ψ ρ).mod.act 0 (innerCurr p q Ψ x) w ∈ negNa hq Ψ g ρ lt g₀ hg₀ := by
  have hw' := negNa_le_blockSpan hq Ψ g ρ lt g₀ hg₀ hb hw
  refine blockSpan_le_negNa hq Ψ g ρ lt g₀ hg₀ hb ?_
  change (flowAct q g Ψ ρ).act 0 (innerCurr p q Ψ x) w ∈ _
  rw [flowAct_zero_innerCurr]
  exact add_mem (op_zero_mem_blockSpan Ψ ρ x hw') (Submodule.smul_mem _ _ hw')

/-- **The leading map and the zero mode of a current**: `θ(Ê_ab₍₀₎ w) = E_ab θ(w) + δ_ab α (-1)^{|a|} θ(w)`. -/
theorem flowLeading_act_zero (x : I × I) (w : NegExt q Ψ ρ) :
    flowLeading q g Ψ ρ ((negBundled q g Ψ ρ).mod.act 0 (innerCurr p q Ψ x) w) =
      lineOp n (innerRep ρ) x (flowLeading q g Ψ ρ w) + flowConst K p q g x • flowLeading q g Ψ ρ w := by
  change flowLeading q g Ψ ρ ((flowAct q g Ψ ρ).act 0 (innerCurr p q Ψ x) w) = _
  rw [flowAct_innerCurr, map_add, flowLeading_zeroMode, flowConst]
  split_ifs with h1 h2 h2
  · rw [map_smul]
  · exact absurd h1.2 h2
  · exact absurd ⟨rfl, h2⟩ h1
  · rw [map_zero, zero_smul]

/-- **The zero modes of the currents preserve `𝔤̂T(V)`**: `Ê_ab₍₀₎ Y₍ₘ₎ = ±Y₍ₘ₎ Ê_ab₍₀₎ + [Ê_ab, Y]₍ₘ₎`. -/
theorem act_zero_mem_negCreation (x : I × I)
    {v : (Twisting.twistTower (negTwistData q Ψ g) (negBundled q g Ψ ρ)).carrier} (hv : v ∈ negCreation Ψ g ρ) :
    (Twisting.twistTower (negTwistData q Ψ g) (negBundled q g Ψ ρ)).mod.act 0 (innerCurr p q Ψ x) v ∈
      negCreation Ψ g ρ := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨c, ⟨y, m, hm, rfl⟩, u, rfl⟩ := hv
    have hX : proj (𝕜 := K) (rowParity p (Sum.inr x.1 : Row n I) + rowParity p (Sum.inr x.2 : Row n I))
        (innerCurr p q Ψ x) = innerCurr p q Ψ x := neg_homog (K := K) p q Ψ (.inr x.1) (.inr x.2)
    have hY : proj (𝕜 := K) (rowParity p (Sum.inr y.1 : Row n I) + rowParity p (Sum.inr y.2 : Row n I))
        (innerCurr p q Ψ y) = innerCurr p q Ψ y := neg_homog (K := K) p q Ψ (.inr y.1) (.inr y.2)
    dsimp only
    rw [(Twisting.twistTower (negTwistData q Ψ g) (negBundled q g Ψ ρ)).mod.zero_act hX hY m u]
    refine add_mem ?_ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨y, m, hm, rfl⟩, _, rfl⟩))
    -- the bracket of two currents is a combination of currents
    have hz := (innerCurrents p q Ψ).zero x y
    change prod (𝕜 := K) 0 (innerCurr p q Ψ x) (innerCurr p q Ψ y) = ∑ l, _ • innerCurr p q Ψ l at hz
    rw [hz, map_sum, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun l _ => ?_
    rw [map_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨l, m, hm, rfl⟩, u, rfl⟩)
  | zero => rw [map_zero]; exact zero_mem _
  | add v w _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | smul c v _ h => rw [map_smul]; exact Submodule.smul_mem _ c h

omit [Fintype I] in
include hq in
/-- The free letter `y_a₍ₘ₎` of `Ê_{a,r₀}(m)` on `ρ ⊗ F` with the sign of `E_ab`, for even `b`. -/
theorem flowTensorOp_root_eq_rootTensor (x : I × I) (hx : p x.2 = Parity.even) {m : ℤ} (hm : m < 0) :
    flowTensorOp g (innerRep ρ) ((.inr x.1, .inl q) : Row n I × Row n I) m = rootTensor n (innerRep ρ) x m := by
  refine LinearMap.ext fun z => ?_
  have hf : flowFree g ((.inr x.1, .inl q) : Row n I × Row n I) m = some (.inr (.inr x.1), m) := by
    simp only [flowFree]
    rw [ite_eq_left ⟨hm, hq⟩]
  rw [flowTensorOp_apply, hf, Option.elim_some, letterOp, rootTensor, linePar_inr_inr, hx, Parity.add_even]

include hq in
/-- **The terms of the inverted letters in the zero mode**: the leading map of `e^{-(K+δ_j+1)}([e_j, Ê_ab₍₀₎] y)`. -/
theorem absorptionMap_adOp_term (hb : IsBlockOrder (I := I) J q g₀) (x : I × I)
    (k : Fin (negTwistData (p := p) q Ψ g).length → ℕ) (j : Fin (negTwistData (p := p) q Ψ g).length)
    {y : NegExt q Ψ ρ} (hy : y ∈ negNa hq Ψ g ρ lt g₀ hg₀) :
    absorptionMap hq Ψ g ρ lt g₀ hg₀ (Twisting.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ)
        ((k + Pi.single j 1) + 1) (Twisting.adOp (Twisting.towerE (negTwistData q Ψ g) (negBundled q g Ψ ρ) j)
          ((negBundled q g Ψ ρ).mod.act 0 (innerCurr p q Ψ x)) y)) =
      -(if x.2 = (twistPair hq Ψ (negCast hq Ψ g j)).1.1 then
        dualTensor K n p (g q) (dualExp Ψ g (k + Pi.single j 1))
          (rootTensor n (innerRep ρ) x (-((twistPair hq Ψ (negCast hq Ψ g j)).2 : ℤ)) (flowLeading q g Ψ ρ y))
        else 0) := by
  have hm := (twistPair_bounds hq Ψ (negCast hq Ψ g j)).1
  rw [adOp_towerE_act_zero hq]
  erw [LinearMap.neg_apply]
  rw [← Twisting.towerDivLin_apply, map_neg, Twisting.towerDivLin_apply, map_neg, negTwistData_get hq Ψ g j]
  congr 1
  split_ifs with h
  · change absorptionMap hq Ψ g ρ lt g₀ hg₀ (Twisting.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ) _
      ((negBundled q g Ψ ρ).mod.act ((g q : ℤ) - (twistPair hq Ψ (negCast hq Ψ g j)).2) (rootCurr p q Ψ x.1) y)) = _
    have hY : ((⟨(.inr x.1, .inl q), (sub_self _).le⟩, -((twistPair hq Ψ (negCast hq Ψ g j)).2 : ℤ)) :
        Neg I q × ℤ) ∈ rootLetters q := ⟨by dsimp only; omega, x.1, rfl⟩
    have h1 : Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl ⟨(.inr x.1, .inl q), (sub_self _).le⟩)
        (-((twistPair hq Ψ (negCast hq Ψ g j)).2 : ℤ)) y ∈ negNa hq Ψ g ρ lt g₀ hg₀ :=
      op_mem_negNa hq Ψ g ρ lt g₀ hg₀ hY hy
    have h2 : flowLeading q g Ψ ρ (Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ))
        (.inl ⟨(.inr x.1, .inl q), (sub_self _).le⟩) (-((twistPair hq Ψ (negCast hq Ψ g j)).2 : ℤ)) y) =
        flowTensorOp g (innerRep ρ) ((.inr x.1, .inl q) : Row n I × Row n I)
          (-((twistPair hq Ψ (negCast hq Ψ g j)).2 : ℤ)) (flowLeading q g Ψ ρ y) :=
      flowLeading_op_of_mem_blockSpan hq Ψ g ρ hY (negNa_le_blockSpan hq Ψ g ρ lt g₀ hg₀ hb hy)
    rw [act_rootCurr]
    refine (absorptionMap_towerDiv_of_mem hq Ψ g ρ lt g₀ hg₀ hb h1 (k + Pi.single j 1)).trans ?_
    rw [absorptionValue, h2,
      flowTensorOp_root_eq_rootTensor hq g ρ x (h ▸ (twistPair hq Ψ (negCast hq Ψ g j)).1.2) (by omega)]
  · rw [map_zero]
    erw [LinearMap.zero_apply]
    rw [← Twisting.towerDivLin_apply, map_zero, map_zero]

/-- The exponents of the dual letters for `k + δ_j`. -/
theorem dualExp_add_single (k : Fin (negTwistData (p := p) q Ψ g).length → ℕ)
    (j : Fin (negTwistData (p := p) q Ψ g).length) :
    dualExp Ψ g (k + Pi.single j 1) = dualExp Ψ g k + Pi.single (Fin.cast (length_rootPairs Ψ g).symm j) 1 := by
  funext i
  simp only [dualExp, Function.comp_apply, Pi.add_apply]
  congr 1
  by_cases hi : i = Fin.cast (length_rootPairs Ψ g).symm j
  · subst hi
    simp
  · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne fun h => hi (by rw [← h]; rfl)]

include hq in
/-- **The zero modes of the currents on the vectors `e^{-(K+1)} y`, `y ∈ negNa`**: the Ore formula gives
`Ê_ab₍₀₎ e^{-(K+1)} y = e^{-(K+1)} Ê_ab₍₀₎ y - ∑_{j : u_j = b} (K_j + 1) e^{-(K+1+δ_j)} Ê_{a,r₀}(-m_j) y`, and the
identity `lineOp_comp_dualTensor` of the substitution matches the two sides; the constant of the flow is the constant
`α (-1)^{|a|}` of the inverted letters. -/
theorem absorptionMap_act_zero_towerDiv (hb : IsBlockOrder (I := I) J q g₀) (x : I × I)
    (k : Fin (negTwistData (p := p) q Ψ g).length → ℕ) {y : NegExt q Ψ ρ} (hy : y ∈ negNa hq Ψ g ρ lt g₀ hg₀) :
    absorptionMap hq Ψ g ρ lt g₀ hg₀ ((Twisting.twistTower (negTwistData q Ψ g) (negBundled q g Ψ ρ)).mod.act 0
        (innerCurr p q Ψ x) (Twisting.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ) (k + 1) y)) =
      lineOp n (innerRep ρ) x (absorptionMap hq Ψ g ρ lt g₀ hg₀
        (Twisting.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ) (k + 1) y)) := by
  have hcomm := commute_towerE_negTwistData hq Ψ g ρ
  rw [act_towerDiv_of_ad_ad _ _ hcomm 0 (innerCurr p q Ψ x) (adOp_adOp_act_zero hq Ψ g ρ x) (k + 1) y, map_add,
    map_sum]
  have h0 := absorptionMap_towerDiv_of_mem hq Ψ g ρ lt g₀ hg₀ hb (act_zero_mem_negNa hq Ψ g ρ lt g₀ hg₀ hb x hy) k
  have h1 := absorptionMap_towerDiv_of_mem hq Ψ g ρ lt g₀ hg₀ hb hy k
  rw [h0, h1]
  -- the terms of the inverted letters
  have hs : ∀ j, absorptionMap hq Ψ g ρ lt g₀ hg₀ ((((k + 1) j : ℕ) : K) •
      Twisting.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ) (k + 1 + Pi.single j 1)
        (Twisting.adOp (Twisting.towerE (negTwistData q Ψ g) (negBundled q g Ψ ρ) j)
          ((negBundled q g Ψ ρ).mod.act 0 (innerCurr p q Ψ x)) y)) =
      ((k j : K) + 1) • -(if x.2 = (twistPair hq Ψ (negCast hq Ψ g j)).1.1 then
        dualTensor K n p (g q) (dualExp Ψ g (k + Pi.single j 1))
          (rootTensor n (innerRep ρ) x (-((twistPair hq Ψ (negCast hq Ψ g j)).2 : ℤ)) (flowLeading q g Ψ ρ y))
        else 0) := fun j => by
    rw [map_smul, show k + 1 + Pi.single j 1 = (k + Pi.single j 1) + 1 by abel,
      absorptionMap_adOp_term hq Ψ g ρ lt g₀ hg₀ hb x k j hy]
    congr 1
    simp [Pi.add_apply]
  rw [Finset.sum_congr rfl fun j _ => hs j]
  simp only [absorptionValue]
  rw [flowLeading_act_zero, map_add, map_smul]
  -- the identity of the substitution
  have hid := LinearMap.congr_fun (lineOp_comp_dualTensor (innerRep ρ) x (dualExp Ψ g k)) (flowLeading q g Ψ ρ y)
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply] at hid
  have hsum : ∑ j, ((k j : K) + 1) • -(if x.2 = (twistPair hq Ψ (negCast hq Ψ g j)).1.1 then
        dualTensor K n p (g q) (dualExp Ψ g (k + Pi.single j 1))
          (rootTensor n (innerRep ρ) x (-((twistPair hq Ψ (negCast hq Ψ g j)).2 : ℤ)) (flowLeading q g Ψ ρ y))
        else 0) =
      ∑ j', -((if ((rootPairs p (g q)).get j').1.1 = x.2 then ((dualExp Ψ g k j' : K) + 1) •
        (dualTensor K n p (g q) (dualExp Ψ g k + Pi.single j' 1) ∘ₗ
          rootTensor n (innerRep ρ) x (-(((rootPairs p (g q)).get j').2 : ℤ))) else 0) (flowLeading q g Ψ ρ y)) := by
    refine Fintype.sum_equiv (finCongr (length_rootPairs Ψ g).symm) _ _ fun j => ?_
    rw [finCongr_apply, ← twistPair_negCast hq Ψ g j, dualExp_add_single]
    have e2 : dualExp Ψ g k (Fin.cast (length_rootPairs Ψ g).symm j) = k j := rfl
    rw [e2]
    by_cases h : x.2 = (twistPair hq Ψ (negCast hq Ψ g j)).1.1
    · rw [ite_eq_left h, ite_eq_left h.symm, LinearMap.smul_apply, LinearMap.comp_apply]
      exact smul_neg (A := (J →₀ K) ⊗[K] LineFree K n p) ((k j : K) + 1) _
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
      erw [LinearMap.zero_apply]
      rw [smul_neg (A := (J →₀ K) ⊗[K] LineFree K n p), smul_zero (A := (J →₀ K) ⊗[K] LineFree K n p)]
  -- generic lemmas on `ρ ⊗ F` need their type: the instances of `F` are found only from it
  have key : ∀ {A B L : (J →₀ K) ⊗[K] LineFree K n p}
      {S : Fin (rootPairs p (g q)).length → (J →₀ K) ⊗[K] LineFree K n p},
      L + ∑ j, S j = A + B → A + B + ∑ j, -S j = L := fun {A B L S} h => by
    rw [Finset.sum_neg_distrib S, ← h]
    abel
  rw [LinearMap.sum_apply] at hid
  rw [hsum]
  exact key hid

include hq in
/-- **The leading map transforms the zero modes of the currents into `lineOp`.** On the basis `u · e^{-(K+1)} y_t`
of `T(V)`: for `u ≠ 1` both sides vanish, since the zero modes preserve `𝔤̂T(V)`; for `u = 1` this is
`absorptionMap_act_zero_towerDiv`. -/
theorem absorptionMap_act_zero (hb : IsBlockOrder (I := I) J q g₀) (x : I × I)
    (v : (Twisting.twistTower (negTwistData q Ψ g) (negBundled q g Ψ ρ)).carrier) :
    absorptionMap hq Ψ g ρ lt g₀ hg₀ ((Twisting.twistTower (negTwistData q Ψ g) (negBundled q g Ψ ρ)).mod.act 0
        (innerCurr p q Ψ x) v) = lineOp n (innerRep ρ) x (absorptionMap hq Ψ g ρ lt g₀ hg₀ v) := by
  have h := isCoinvFree_negBundled hq Ψ g ρ lt g₀ hg₀
  have hv : v ∈ Submodule.span K (Set.range fun z : GlPBWWord p q Ψ lt ×
      (Fin (negTwistData (p := p) q Ψ g).length → ℕ) × NegIdx hq Ψ g ρ lt g₀ hg₀ =>
        Twisting.wordOp (Twisting.twistTower (negTwistData q Ψ g) (negBundled q g Ψ ρ)).mod (negGlWord p q Ψ z.1.1)
          (Twisting.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ) (z.2.1 + 1)
            (negVec hq Ψ g ρ lt g₀ hg₀ z.2.2))) := h.span_ufirst ▸ trivial
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨z, rfl⟩ := hv
    by_cases hu : z.1 = glPBWNil lt
    · have e : negGlWord p q Ψ z.1.1 = [] := by rw [hu]; rfl
      dsimp only
      rw [e, Twisting.wordOp_nil, one_apply_eq_self]
      exact absorptionMap_act_zero_towerDiv hq Ψ g ρ lt g₀ hg₀ hb x z.2.1 (h.mem z.2.2)
    · have hmem : Twisting.wordOp (Twisting.twistTower (negTwistData q Ψ g) (negBundled q g Ψ ρ)).mod
          (negGlWord p q Ψ z.1.1) (Twisting.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ) (z.2.1 + 1)
            (negVec hq Ψ g ρ lt g₀ hg₀ z.2.2)) ∈ negCreation Ψ g ρ := by
        rw [negCreation, h.towerCreationSpan_eq]
        exact Submodule.subset_span ⟨z, hu, rfl⟩
      rw [absorptionMap_of_mem hq Ψ g ρ lt g₀ hg₀ (act_zero_mem_negCreation Ψ g ρ x hmem),
        absorptionMap_of_mem hq Ψ g ρ lt g₀ hg₀ hmem, map_zero]
  | zero => simp only [map_zero]
  | add v w _ _ h1 h2 => rw [map_add, map_add, h1, h2, map_add, map_add]
  | smul c v _ h1 => rw [map_smul, map_smul, h1, map_smul, map_smul]

/-! ### The energy -/

/-- **The words of letters are eigenvectors of the weight `E` of `V`.** -/
theorem flowLineEnergy_lword (c : List (Letter (Neg I q ⊕ J))) :
    ∃ d : K, flowLineEnergy q g Ψ ρ (lword ((negOPE p q Ψ).extend (negRep q Ψ ρ)) c) =
      d • lword ((negOPE p q Ψ).extend (negRep q Ψ ρ)) c := by
  induction c with
  | nil => exact ⟨0, by rw [zero_smul]; exact degOp_vac _⟩
  | cons x c ih =>
    obtain ⟨d, hd⟩ := ih
    refine ⟨((flowLineDeg q g ρ (ofLex x).2 (ofLex x).1 : ℤ) : K) + d, ?_⟩
    change flowLineEnergy q g Ψ ρ (lop (D := (negOPE p q Ψ).extend (negRep q Ψ ρ)) x (lword _ c)) =
      _ • lop (D := (negOPE p q Ψ).extend (negRep q Ψ ρ)) x (lword _ c)
    rw [lop, flowLineEnergy, degOp_op, ← flowLineEnergy, hd, map_smul, add_smul]

/-- **The weight `E` of `V` preserves `negNa`**, since it is spanned by words. -/
theorem flowLineEnergy_mem_negNa {y : NegExt q Ψ ρ} (hy : y ∈ negNa hq Ψ g ρ lt g₀ hg₀) :
    flowLineEnergy q g Ψ ρ y ∈ negNa hq Ψ g ρ lt g₀ hg₀ := by
  unfold negNa at hy ⊢
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, rfl⟩ := hy
    have hx := Submodule.subset_span (R := K) (Set.mem_range_self (f := fun x :
      (Fin (twistData p q Ψ hq g).length → ℕ) × NegIdx hq Ψ g ρ lt g₀ hg₀ =>
        negWordOp q Ψ ρ (rootWord hq Ψ x.1 ++ x.2.1.1) (lword ((negOPE p q Ψ).extend (negRep q Ψ ρ)) x.2.2.1)) x)
    dsimp only at hx ⊢
    rw [negWordOp_lword] at hx ⊢
    obtain ⟨d, hd⟩ := flowLineEnergy_lword Ψ g ρ
      ((rootWord hq Ψ x.1 ++ x.2.1.1).map (inlLetter J) ++ x.2.2.1)
    rw [hd]
    exact Submodule.smul_mem _ d hx
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | smul c y _ h1 => rw [map_smul]; exact Submodule.smul_mem _ c h1

include hq in
/-- **The shift of the weight by the inverted letters** on `e^{-(K+1)} y`: `∑_j (K_j + 1) P_j = dualBaseDeg K + c₀'`,
where `P_j = α - m_j` is the flowed mode of `e_j`. -/
theorem sum_succ_mul_P (k : Fin (negTwistData (p := p) q Ψ g).length → ℕ) :
    -(∑ j, (((k + 1) j : ℕ) : K) * -((((negTwistData (p := p) q Ψ g).get j).P : ℤ) : K)) =
      ((dualBaseDeg (n := n) p (g q) (dualExp Ψ g k) + twistShift p (g q) : ℤ) : K) := by
  rw [← sum_rootPairs_succ_mul (n := n) (dualExp Ψ g k), Int.cast_sum]
  simp only [mul_neg, Finset.sum_neg_distrib, neg_neg]
  refine Fintype.sum_equiv (finCongr (length_rootPairs Ψ g).symm) _ _ fun j => ?_
  rw [negTwistData_get hq Ψ g j, finCongr_apply, ← twistPair_negCast hq Ψ g j]
  change (((k j + 1 : ℕ)) : K) * (((((g q : ℕ) : ℤ) - ((twistPair hq Ψ (negCast hq Ψ g j)).2 : ℕ) : ℤ)) : K) = _
  push_cast
  rfl

omit [Fintype I] [DecidableEq I] in
/-- The weights `biFreeDeg` of the letters of the two-sided table with `k = 0` are the weights `dualTargetDeg` after the
substitution. -/
theorem biFreeDeg_eq_dualTargetDeg : biFreeDeg (n := n) (k := 0) I = dualTargetDeg I n := by
  funext a m
  rcases a with _ | _ | _ <;> rfl

omit [Fintype I] [DecidableEq I] in
/-- The weights `flowFreeDeg` of the free letters are the weights `dualSourceDeg` before the substitution. -/
theorem flowFreeDeg_eq_dualSourceDeg : flowFreeDeg I g q = dualSourceDeg n (g q) := by
  funext a m
  rcases a with _ | _ | _ <;> rfl

/-- **The energy `E_T` of `T(V)`** as an operator on the tower: the operator `twistNegEnergy`. -/
abbrev negEnergy : Module.End K (Twisting.twistTower (negTwistData q Ψ g) (negBundled q g Ψ ρ)).carrier :=
  Twisting.towerOp (negTwistData q Ψ g) (negBundled q g Ψ ρ) (flowLineEnergy q g Ψ ρ) (fun D => -(D.P : K))
    fun _ hD => flowLineEnergy_mul_negTwistDatum g Ψ ρ hq hD

/-- The operator `negEnergy` is the energy `twistNegEnergy` of `T(V)`. -/
theorem twistNegEnergy_eq : twistNegEnergy g Ψ ρ hq = negEnergy hq Ψ g ρ := rfl

include hq in
/-- **The leading map on `e^{-(K+1)} y` and the energy**: `Θ(E_T e^{-(K+1)} y) = E Θ(e^{-(K+1)} y) + c₀' Θ(e^{-(K+1)}
y)` for `y ∈ negNa`, where `E` is the weight of `ρ ⊗ F` with the weights `dualTargetDeg` of the letters. -/
theorem absorptionMap_energy_towerDiv (hb : IsBlockOrder (I := I) J q g₀) (hg : IsFlowShape q g)
    (k : Fin (negTwistData (p := p) q Ψ g).length → ℕ) {y : NegExt q Ψ ρ} (hy : y ∈ negNa hq Ψ g ρ lt g₀ hg₀) :
    absorptionMap hq Ψ g ρ lt g₀ hg₀ (negEnergy hq Ψ g ρ
        (Twisting.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ) (k + 1) y)) =
      modeEnergy n p (dualTargetDeg I n) (flowBlockWeight g ρ) (absorptionMap hq Ψ g ρ lt g₀ hg₀
        (Twisting.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ) (k + 1) y)) +
      ((twistShift p (g q) : ℤ) : K) • absorptionMap hq Ψ g ρ lt g₀ hg₀
        (Twisting.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ) (k + 1) y) := by
  have hE := Twisting.towerOp_towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ) (flowLineEnergy q g Ψ ρ)
    (fun D => -(D.P : K)) (fun _ hD => flowLineEnergy_mul_negTwistDatum g Ψ ρ hq hD) (k + 1) y
  have hE' : negEnergy hq Ψ g ρ (Twisting.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ) (k + 1) y) =
      Twisting.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ) (k + 1) (flowLineEnergy q g Ψ ρ y) -
        (∑ j, (((k + 1) j : ℕ) : K) * -((((negTwistData (p := p) q Ψ g).get j).P : ℤ) : K)) •
          Twisting.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ) (k + 1) y := hE
  rw [hE', map_sub, map_smul,
    absorptionMap_towerDiv_of_mem hq Ψ g ρ lt g₀ hg₀ hb (flowLineEnergy_mem_negNa hq Ψ g ρ lt g₀ hg₀ hy) k,
    absorptionMap_towerDiv_of_mem hq Ψ g ρ lt g₀ hg₀ hb hy k]
  simp only [absorptionValue]
  rw [flowLeading_energy _ _ _ hg, modeEnergy_dualTensor, flowFreeEnergy, flowFreeDeg_eq_dualSourceDeg]
  have hc := sum_succ_mul_P hq Ψ g (p := p) k
  -- generic lemmas on `ρ ⊗ F` need their arguments: the instances of `F` are found only from them
  have key : ∀ {X Y : (J →₀ K) ⊗[K] LineFree K n p} {S D C : K}, -S = D + C → X - S • Y = X + D • Y + C • Y :=
    fun {X Y S D C} h => by
      rw [add_assoc, ← add_smul D C Y, ← h, neg_smul S Y, sub_eq_add_neg X (S • Y)]
  refine key ?_
  rw [hc, Int.cast_add]

/-- **The weight `E` of `V` and the flowed modes of the currents**: `[E, Ê_ab₍ₘ₎] = -m Ê_ab₍ₘ₎`. -/
theorem flowLineEnergy_mul_act_innerCurr (x : I × I) (m : ℤ) :
    flowLineEnergy q g Ψ ρ * (flowAct q g Ψ ρ).act m (innerCurr p q Ψ x) =
      (flowAct q g Ψ ρ).act m (innerCurr p q Ψ x) * flowLineEnergy q g Ψ ρ +
        (-(m : K)) • (flowAct q g Ψ ρ).act m (innerCurr p q Ψ x) := by
  refine LinearMap.ext fun v => ?_
  rw [mul_apply_eq_comp, LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply]
  simp only [flowAct_innerCurr]
  rw [map_add, flowLineEnergy_prod]
  split_ifs with h
  · rw [h.1, map_smul, Int.cast_zero, _root_.neg_zero, zero_smul, zero_smul, sub_zero, add_zero]
  · rw [map_zero, add_zero, add_zero, add_zero, neg_smul, sub_eq_add_neg]

/-- **The energy `E_T` preserves `𝔤̂T(V)`**: `E_T X₍ₘ₎ = X₍ₘ₎ E_T - m X₍ₘ₎` on `T(V)`. -/
theorem negEnergy_mem_negCreation
    {v : (Twisting.twistTower (negTwistData q Ψ g) (negBundled q g Ψ ρ)).carrier} (hv : v ∈ negCreation Ψ g ρ) :
    negEnergy hq Ψ g ρ v ∈ negCreation Ψ g ρ := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨c, ⟨y, m, hm, rfl⟩, u, rfl⟩ := hv
    have h := Twisting.towerOp_comm_act (negTwistData q Ψ g) (negBundled q g Ψ ρ) (flowLineEnergy q g Ψ ρ)
      (fun D => -(D.P : K)) (fun _ hD => flowLineEnergy_mul_negTwistDatum g Ψ ρ hq hD)
      (flowLineEnergy_mul_act_innerCurr Ψ g ρ y m)
    have h' := LinearMap.congr_fun h u
    rw [mul_apply_eq_comp, LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply] at h'
    change negEnergy hq Ψ g ρ ((Twisting.twistTower (negTwistData q Ψ g) (negBundled q g Ψ ρ)).mod.act m
      (innerCurr p q Ψ y) u) ∈ _
    rw [h']
    exact add_mem (Submodule.subset_span ⟨_, ⟨y, m, hm, rfl⟩, _, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨y, m, hm, rfl⟩, _, rfl⟩))
  | zero => rw [map_zero]; exact zero_mem _
  | add v w _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | smul c v _ h1 => rw [map_smul]; exact Submodule.smul_mem _ c h1

include hq in
/-- **The leading map transforms the energy `E_T` into the weight of `ρ ⊗ F` plus `c₀'`.** On the basis
`u · e^{-(K+1)} y_t` of `T(V)`: for `u ≠ 1` both sides vanish, since `E_T` preserves `𝔤̂T(V)`; for `u = 1` this is
`absorptionMap_energy_towerDiv`. -/
theorem absorptionMap_energy (hb : IsBlockOrder (I := I) J q g₀) (hg : IsFlowShape q g)
    (v : (Twisting.twistTower (negTwistData q Ψ g) (negBundled q g Ψ ρ)).carrier) :
    absorptionMap hq Ψ g ρ lt g₀ hg₀ (negEnergy hq Ψ g ρ v) =
      modeEnergy n p (dualTargetDeg I n) (flowBlockWeight g ρ) (absorptionMap hq Ψ g ρ lt g₀ hg₀ v) +
        ((twistShift p (g q) : ℤ) : K) • absorptionMap hq Ψ g ρ lt g₀ hg₀ v := by
  have h := isCoinvFree_negBundled hq Ψ g ρ lt g₀ hg₀
  have hv : v ∈ Submodule.span K (Set.range fun z : GlPBWWord p q Ψ lt ×
      (Fin (negTwistData (p := p) q Ψ g).length → ℕ) × NegIdx hq Ψ g ρ lt g₀ hg₀ =>
        Twisting.wordOp (Twisting.twistTower (negTwistData q Ψ g) (negBundled q g Ψ ρ)).mod (negGlWord p q Ψ z.1.1)
          (Twisting.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ) (z.2.1 + 1)
            (negVec hq Ψ g ρ lt g₀ hg₀ z.2.2))) := h.span_ufirst ▸ trivial
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨z, rfl⟩ := hv
    by_cases hu : z.1 = glPBWNil lt
    · have e : negGlWord p q Ψ z.1.1 = [] := by rw [hu]; rfl
      dsimp only
      rw [e, Twisting.wordOp_nil, one_apply_eq_self]
      exact absorptionMap_energy_towerDiv hq Ψ g ρ lt g₀ hg₀ hb hg z.2.1 (h.mem z.2.2)
    · have hmem : Twisting.wordOp (Twisting.twistTower (negTwistData q Ψ g) (negBundled q g Ψ ρ)).mod
          (negGlWord p q Ψ z.1.1) (Twisting.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ) (z.2.1 + 1)
            (negVec hq Ψ g ρ lt g₀ hg₀ z.2.2)) ∈ negCreation Ψ g ρ := by
        rw [negCreation, h.towerCreationSpan_eq]
        exact Submodule.subset_span ⟨z, hu, rfl⟩
      rw [absorptionMap_of_mem hq Ψ g ρ lt g₀ hg₀ (negEnergy_mem_negCreation hq Ψ g ρ hmem),
        absorptionMap_of_mem hq Ψ g ρ lt g₀ hg₀ hmem, map_zero, smul_zero, add_zero]
  | zero => simp only [map_zero, smul_zero, add_zero]
  | add v w _ _ h1 h2 => rw [map_add, map_add, h1, h2, map_add, map_add, smul_add]; abel
  | smul c v _ h1 => rw [map_smul, map_smul, h1, map_smul, map_smul, smul_add, smul_comm]

/-! ### The values -/

/-- **The values of the leading map lie in `ρ ⊗ F`**, where `F` consists of the polynomials in the letters of the
two-sided table `biModes` with `k = 0`: the values on the basis are `Λ_K θ(y_t)`, the leading map `θ` has values in the
polynomials in the letters `flowModes`, and `Λ_K` maps them into the table. -/
theorem absorptionMap_mem (hg : IsFlowShape q g) (g' : Fin 0 → ℕ)
    (v : (Twisting.twistTower (negTwistData q Ψ g) (negBundled q g Ψ ρ)).carrier) :
    absorptionMap hq Ψ g ρ lt g₀ hg₀ v ∈ tensorIn (J →₀ K) (letterSpan (commOPE K (linePar n p))
      (biModes (k := 0) I g g')) := by
  have h : LinearMap.range ((negCoinvBasis hq Ψ g ρ lt g₀ hg₀).constr K
      (fun x => absorptionValue Ψ g ρ x.1 (negVec hq Ψ g ρ lt g₀ hg₀ x.2))) ≤
        tensorIn (J →₀ K) (letterSpan (commOPE K (linePar n p)) (biModes (k := 0) I g g')) := by
    rw [Module.Basis.constr_range, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact dualTensor_mem_tensorIn hg g' _ (flowLeading_mem _ _ _ hg _)
  exact h (LinearMap.mem_range_self _ _)

/-- **The vectors `Θ(e^{-(K+1)} a v_ω)` of the basis property**, for a family of vectors `v_ω`, `ω ∈ Ω`, of `V`: the
leading map of the vectors `e^{-(K+1)} a v_ω` of `T(V)`, indexed by the triples `(K, a, ω)` of `TwistIndex`, where `K`
runs over the exponents of the inverted letters and `a` over the words in PBW order for `lt'` in the letters of `𝔞`
that are not inverted. -/
def absorptionFamily {J' : Type} {Ω : Set (List (Neg I q × ℤ) × J')} (v : Ω → NegExt q Ψ ρ)
    (lt' : Neg I q × ℤ → Neg I q × ℤ → Prop) (i : TwistIndex (p := p) g hq Ψ lt' Ω) :
    (J →₀ K) ⊗[K] LineFree K n p :=
  absorptionMap hq Ψ g ρ lt g₀ hg₀ (Twisting.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ)
    ((i.1 + 1) ∘ Fin.cast (length_negTwistData q Ψ hq g)) (negWordOp q Ψ ρ i.2.1.1 (v i.2.2)))

end Map

variable (n) in
/-- **The charge of `τ ⊗ F`**: the sum `∑_{a ∈ I} lineOp (a, a)` of the actions of the diagonal matrix units of
`𝔤𝔩(M|L)` on `τ ⊗ F`, where `F` is the algebra of the letters. A letter `y_a` has the charge `1`, a letter `x_a` the
charge `-1`, a letter `t` the charge `0`. -/
def lineCharge (τ : GlRep K p J) : Module.End K ((J →₀ K) ⊗[K] LineFree K n p) := ∑ a : I, lineOp n τ (a, a)

end W1Infinity.BRST.Hook
