module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistAbsorption
public import W1Infinity.BRST.SpectralFlow.Twist.TwistAbsorptionRank

/-!
# The rank of the vectors `Θ(e^{-(K+1)} v)`

Let `q = 0`, `g` a flow with `IsFlowShape q g`, `α = g q`, `ρ` finite dimensional, and `Θ = absorptionMap` the leading
map of the twist `T(V)` of the affine algebra of `𝔭` with the letters, for an order of the letters by blocks. For an
exponent `K` of the inverted letters let `Θ_K v = Θ(e^{-(K+1)} v)` and `Λ_K θ(v) = absorptionValue K v`, the
substitution of the dual letters in the leading map `θ = flowLeading`. On the span `negNa` the two agree
(`absorptionMap_negDiv_of_mem`).

* `absorptionMap_negDiv_op_curr`: **the Ore formula** `Θ_K(X₍ₘ₎ y) + ∑_j (K_j + 1) Θ_{K+δ_j}([e_j, X₍ₘ₎] y) = 0` for a
  creation mode of a current `X = Ê_ab` of `𝔤𝔩(M|L)`.
* `absorptionValue_mem`: `Λ_K θ(v)` has a rank smaller than `N - |K| - N_odd` for every vector `v` of rank smaller than
  `N`, where `N_odd` is the number of the odd dual letters.
* `absorptionMap_negDiv_mem`: **`Θ_K v` has a rank smaller than `N - |K| - N_odd` for every vector `v` of rank
  smaller than `N`** (`absTensorLT`).

*Proof of `absorptionMap_negDiv_mem`.* By induction on the rank of a word, and for a given rank on the number of its
letters of `𝔤𝔩(M|L)`. A permutation of the letters changes a word by a sign and by vectors of lower rank
(`LinearOPE.word_sub_smul_mem_rankLT`), so the word can be sorted by blocks (`LinearOPE.exists_perm_block`). A sorted
word without letters of `𝔤𝔩(M|L)` is a block word, which lies in `negNa`, where `Θ_K = Λ_K θ`. For a sorted word
`X₍ₘ₎ w` with a current `X = Ê_ab` of `𝔤𝔩(M|L)` the Ore formula (`ModeLocalization.twistTower_act_towerDiv_of_adOp`)
applies, since `Θ` vanishes on `𝔤̂T(V)`. The commutator `[e_j, X₍ₘ₎]` is a combination of letters `Ê_{a,r₀}` of `𝔞` of
the same rank (`op_twistLetter_op`), so the words `[e_j, X₍ₘ₎] w` have the same rank, one letter of `𝔤𝔩(M|L)` less, and
the exponent `|K| + 1`, which lowers the bound by one more.
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools VertexSuperAlgebra LinearOPE
open scoped TensorProduct

/-- If `x + y = 0` and `y` lies in a subspace, then so does `x`. -/
theorem mem_of_add_eq_zero {K T : Type*} [Field K] [AddCommMonoid T] [Module K T] {S : Submodule K T} {x y : T}
    (h : x + y = 0) (hy : y ∈ S) : x ∈ S := by
  have e : x = (-1 : K) • y := by
    calc x = x + ((1 : K) + -1) • y := by rw [add_neg_cancel, zero_smul, add_zero]
      _ = (x + y) + (-1 : K) • y := by rw [add_smul, one_smul, add_assoc]
      _ = (-1 : K) • y := by rw [h, zero_add]
  rw [e]
  exact S.smul_mem _ hy

variable {K : Type u} [Field K] [Algebra ℚ K] {I J : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {q : Fin n}

/-! ### The commutators of the inverted letters with the creation letters -/

section Commutators

variable (hq : (q : ℕ) = 0) (Ψ : K) (g : Fin n → ℕ) (ρ : GlRep K (rowParity (n := n) p) J)

omit [Algebra ℚ K] in
/-- The bracket of `Ê_{u,r₀}` and a current `Ê_ab` of `𝔤𝔩(M|L)` is a multiple of `Ê_{a,r₀}`. -/
theorem mem_support_lin_root_curr {u : I} {x : I × I} {c : Neg I q}
    (hc : c ∈ ((negOPE p q Ψ).lin (⟨(.inr u, .inl q), (sub_self _).le⟩ : Neg I q)
      ⟨(.inr x.1, .inr x.2), (sub_self _).le⟩).support) : c.1 = (.inr x.1, .inl q) := by
  have hc' : c.1 ∈ (glBracket (R := K) (rowParity (n := n) p) (.inr u, .inl q) (.inr x.1, .inr x.2)).support := by
    have h := Finsupp.mem_support_iff.mp hc
    rw [show (negOPE p q Ψ).lin ⟨(.inr u, .inl q), (sub_self _).le⟩ ⟨(.inr x.1, .inr x.2), (sub_self _).le⟩ =
      (glBracket (rowParity (n := n) p) (.inr u, .inl q) (.inr x.1, .inr x.2)).subtypeDomain
        (fun z => deg q z ≤ 0) from rfl, Finsupp.subtypeDomain_apply] at h
    exact Finsupp.mem_support_iff.mpr h
  rcases mem_support_glBracket hc' with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact absurd h1 Sum.inl_ne_inr
  · exact h2

/-- **The commutation of an inverted letter with a creation letter** `Ê_y₍ₘ₎`, applied to a vector `v`:
`e_j Ê_y₍ₘ₎ v = Ê_y₍ₘ₎ e_j v + ∑_c [Ê_{u_j,r₀}, Ê_y]_c c₍ₘ₋ₘⱼ₎ v`. -/
theorem op_twistLetter_op (j : Fin (twistData p q Ψ hq g).length) (y : Neg I q × ℤ) (hy : y.2 < 0)
    (v : NegExt q Ψ ρ) :
    Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (twistLetter hq Ψ j).1) (twistLetter hq Ψ j).2
        (Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl y.1) y.2 v) =
      Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl y.1) y.2
          (Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (twistLetter hq Ψ j).1) (twistLetter hq Ψ j).2 v) +
        Finsupp.linearCombination K (fun c => Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl c)
          ((twistLetter hq Ψ j).2 + y.2) v) ((negOPE p q Ψ).lin (twistLetter hq Ψ j).1 y.1) := by
  have h := LinearMap.congr_fun (op_mul_op_of_neg q Ψ ρ (x := twistLetter hq Ψ j) (y := y)
    (twistLetter_mem hq Ψ j).1 hy) v
  rwa [par_twistLetter, Parity.koszulSign_even_left, one_smul, LinearMap.add_apply, mul_apply_eq_comp,
    mul_apply_eq_comp, linearCombination_apply_apply] at h

include hq in
/-- An inverted letter commutes with the letters `Ê_{a,r₀}` of `𝔞`. -/
theorem op_twistLetter_op_root (j : Fin (twistData p q Ψ hq g).length) {c : Neg I q} {a : I}
    (hc : c.1 = (.inr a, .inl q)) {m : ℤ} (hm : m < 0) (v : NegExt q Ψ ρ) :
    Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (twistLetter hq Ψ j).1) (twistLetter hq Ψ j).2
        (Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl c) m v) =
      Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl c) m
        (Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (twistLetter hq Ψ j).1) (twistLetter hq Ψ j).2 v) := by
  -- the bracket of two letters of `𝔞` vanishes
  have h0 : (negOPE p q Ψ).lin (twistLetter hq Ψ j).1 c = 0 := by
    refine Finsupp.ext fun d => ?_
    by_contra hd
    have h1 := mem_support_glBracket (mem_support_glBracket_of_mem (Finsupp.mem_support_iff.mpr hd))
    rw [hc] at h1
    simp only [twistLetter] at h1
    rcases h1 with ⟨h2, -⟩ | ⟨h2, -⟩ <;> simp at h2
  rw [op_twistLetter_op hq Ψ g ρ j (c, m) hm, h0, map_zero, add_zero]

end Commutators

/-! ### The Ore formula for the creation modes of the currents -/

section Ore

variable (hq : (q : ℕ) = 0) (Ψ : K) (g : Fin n → ℕ) (ρ : GlRep K (rowParity (n := n) p) J)
  (lt : Neg I q × ℤ → Neg I q × ℤ → Prop) [IsStrictTotalOrder (Neg I q × ℤ) lt]
  {γ : Type} [LinearOrder γ] (g₀ : Letter (Neg I q ⊕ J) → γ) (hg₀ : Function.Injective g₀)

/-- **The Ore formula for a creation mode of a current**:
`Θ_K(X₍ₘ₎ y) + ∑_j (K_j + 1) Θ_{K+δ_j}([e_j, X₍ₘ₎] y) = 0` for a current `X = Ê_ab` of `𝔤𝔩(M|L)` and `m < 0`, since
`Θ` vanishes on `X₍ₘ₎ e^{-(K+1)} y`; the commutator is the combination of the letters `c₍ₘ₋ₘⱼ₎` given by the bracket of
`Ê_{u_j,r₀}` and `Ê_ab`. -/
theorem absorptionMap_negDiv_op_curr (x : I × I) {m : ℤ} (hm : m < 0)
    (k : Fin (negTwistData (p := p) q Ψ g).length → ℕ) (y : NegExt q Ψ ρ) :
    absorptionMap hq Ψ g ρ lt g₀ hg₀ (negDiv Ψ g ρ (k + 1)
      (Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl ⟨(.inr x.1, .inr x.2), (sub_self _).le⟩) m y)) +
      ∑ j, ((k j : K) + 1) • absorptionMap hq Ψ g ρ lt g₀ hg₀ (negDiv Ψ g ρ ((k + Pi.single j 1) + 1)
        (Finsupp.linearCombination K (fun c => Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl c)
          ((twistLetter hq Ψ (negCast hq Ψ g j)).2 + m) y)
          ((negOPE p q Ψ).lin (twistLetter hq Ψ (negCast hq Ψ g j)).1
            ⟨(.inr x.1, .inr x.2), (sub_self _).le⟩))) = 0 := by
  have hact : (negBundled q g Ψ ρ).mod.act m (innerCurr p q Ψ x) =
      Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl ⟨(.inr x.1, .inr x.2), (sub_self _).le⟩) m := by
    refine LinearMap.ext fun (v : NegExt q Ψ ρ) => ?_
    change (flowAct q g Ψ ρ).act m (innerCurr p q Ψ x) v = _
    rw [flowAct_innerCurr, hookExtCurrents_prod, ite_eq_right fun h => hm.ne h.1, add_zero]
    rfl
  -- the commutators `[e_j, X₍ₘ₎]` on vectors
  have hadj : ∀ j (v : (negBundled q g Ψ ρ).carrier),
      ModeLocalization.adOp (ModeLocalization.towerE (negTwistData q Ψ g) (negBundled q g Ψ ρ) j)
        ((negBundled q g Ψ ρ).mod.act m (innerCurr p q Ψ x)) v =
      Finsupp.linearCombination K (fun c => Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl c)
        ((twistLetter hq Ψ (negCast hq Ψ g j)).2 + m) v)
        ((negOPE p q Ψ).lin (twistLetter hq Ψ (negCast hq Ψ g j)).1 ⟨(.inr x.1, .inr x.2), (sub_self _).le⟩) := by
    intro j v
    have h := op_twistLetter_op hq Ψ g ρ (negCast hq Ψ g j) (⟨(.inr x.1, .inr x.2), (sub_self _).le⟩, m) hm v
    rw [ModeLocalization.adOp_apply, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, towerE_negTwistData hq,
      hact]
    exact sub_eq_iff_eq_add'.mpr h
  -- the double commutators vanish
  have h2 : ∀ i j, ModeLocalization.adOp (ModeLocalization.towerE (negTwistData q Ψ g) (negBundled q g Ψ ρ) i)
      (ModeLocalization.adOp (ModeLocalization.towerE (negTwistData q Ψ g) (negBundled q g Ψ ρ) j)
        ((negBundled q g Ψ ρ).mod.act m (innerCurr p q Ψ x))) = 0 := by
    intro i j
    refine LinearMap.ext fun v => ?_
    rw [ModeLocalization.adOp_apply (ModeLocalization.towerE (negTwistData q Ψ g) (negBundled q g Ψ ρ) i),
      LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.zero_apply, hadj, hadj,
        towerE_negTwistData hq]
    have key : ∀ w : NegExt q Ψ ρ, Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ))
        (.inl (twistLetter hq Ψ (negCast hq Ψ g i)).1) (twistLetter hq Ψ (negCast hq Ψ g i)).2
        (Finsupp.linearCombination K (fun c => Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl c)
          ((twistLetter hq Ψ (negCast hq Ψ g j)).2 + m) w)
          ((negOPE p q Ψ).lin (twistLetter hq Ψ (negCast hq Ψ g j)).1 ⟨(.inr x.1, .inr x.2), (sub_self _).le⟩)) =
        Finsupp.linearCombination K (fun c => Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl c)
          ((twistLetter hq Ψ (negCast hq Ψ g j)).2 + m)
          (Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl (twistLetter hq Ψ (negCast hq Ψ g i)).1)
            (twistLetter hq Ψ (negCast hq Ψ g i)).2 w))
          ((negOPE p q Ψ).lin (twistLetter hq Ψ (negCast hq Ψ g j)).1 ⟨(.inr x.1, .inr x.2), (sub_self _).le⟩) := by
      intro w
      rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, map_finsuppSum]
      refine Finsupp.sum_congr fun c hc => ?_
      rw [map_smul, op_twistLetter_op_root hq Ψ g ρ (negCast hq Ψ g i)
        (mem_support_lin_root_curr (K := K) (p := p) Ψ hc) (add_neg (twistLetter_mem hq Ψ (negCast hq Ψ g j)).1 hm)]
    exact sub_eq_zero.mpr (key v)
  have hore := ModeLocalization.twistTower_act_towerDiv_of_adOp (negTwistData q Ψ g) (negBundled q g Ψ ρ) m
    (innerCurr p q Ψ x) h2 (k + 1) y
  -- `Θ` vanishes on `X₍ₘ₎ e^{-(K+1)} y`
  have h0 :
      absorptionMap hq Ψ g ρ lt g₀ hg₀ ((ModeLocalization.twistTower (negTwistData q Ψ g) (negBundled q g Ψ ρ)).mod.act
      m (innerCurr p q Ψ x) (ModeLocalization.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ) (k + 1) y)) = 0 :=
    absorptionMap_of_mem hq Ψ g ρ lt g₀ hg₀ (Submodule.subset_span ⟨(innerCurr p q Ψ x, m), ⟨x, m, hm, rfl⟩, _, rfl⟩)
  rw [hore, map_add, map_sum] at h0
  have e1 : negDiv Ψ g ρ (k + 1)
      (Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl ⟨(.inr x.1, .inr x.2), (sub_self _).le⟩) m y) =
      ModeLocalization.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ) (k + 1)
        ((negBundled q g Ψ ρ).mod.act m (innerCurr p q Ψ x) y) := by
    rw [hact]
    rfl
  have hsum : ∑ j, ((k j : K) + 1) • absorptionMap hq Ψ g ρ lt g₀ hg₀ (negDiv Ψ g ρ ((k + Pi.single j 1) + 1)
      (Finsupp.linearCombination K (fun c => Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl c)
        ((twistLetter hq Ψ (negCast hq Ψ g j)).2 + m) y)
        ((negOPE p q Ψ).lin (twistLetter hq Ψ (negCast hq Ψ g j)).1 ⟨(.inr x.1, .inr x.2), (sub_self _).le⟩))) =
      ∑ j, absorptionMap hq Ψ g ρ lt g₀ hg₀ ((((k + 1) j : ℕ) : K) • ModeLocalization.towerDiv (negTwistData q Ψ g)
        (negBundled q g Ψ ρ) (k + 1 + Pi.single j 1)
        (ModeLocalization.adOp (ModeLocalization.towerE (negTwistData q Ψ g) (negBundled q g Ψ ρ) j)
          ((negBundled q g Ψ ρ).mod.act m (innerCurr p q Ψ x)) y)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, hadj j y, add_right_comm]
    congr 1
    simp
  rw [hsum, e1]
  exact h0

end Ore

/-! ### The rank of the leading map -/

section Congruence

variable (hq : (q : ℕ) = 0) (Ψ : K) (g : Fin n → ℕ) (ρ : GlRep K (rowParity (n := n) p) J)
  (lt : Neg I q × ℤ → Neg I q × ℤ → Prop) [IsStrictTotalOrder (Neg I q × ℤ) lt]
  {γ : Type} [LinearOrder γ] (g₀ : Letter (Neg I q ⊕ J) → γ) (hg₀ : Function.Injective g₀)

/-- The exponents of the dual letters have the same sum as the exponents of the twist data. -/
theorem sum_dualExp (k : Fin (negTwistData (p := p) q Ψ g).length → ℕ) :
    ∑ j, (dualExp Ψ g k j : ℤ) = ∑ j, (k j : ℤ) :=
  Fintype.sum_equiv (finCongr (length_rootPairs Ψ g)) _ _ fun _ => rfl

include hq in
/-- **The substitution of the leading map lowers the rank by `|K| + N_odd`**: for a vector `v` of rank smaller than
`N`, `Λ_K θ(v)` has a rank smaller than `N - |K| - N_odd`. -/
theorem absorptionValue_mem (hg : Monotone g) [Finite J] {N : ℕ} {v : NegExt q Ψ ρ}
    (hv : v ∈ rankLT ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (negFlowRank q ρ) N)
    (k : Fin (negTwistData (p := p) q Ψ g).length → ℕ) :
    absorptionValue Ψ g ρ k v ∈ absTensorLT q g ρ (N - ∑ j, (k j : ℤ) - (oddDualWord n p (g q)).length) := by
  have h := dualTensor_mem_absTensorLT hq hg ρ (dualExp Ψ g k) (flowLeading_mem_flowRankLT q Ψ ρ (g := g) hv)
  rwa [sum_dualExp] at h

omit [Fintype I] [DecidableEq I] [Algebra ℚ K] in
/-- The sum of the exponents grows by one with an exponent `δ_j`. -/
theorem sum_add_single {r : ℕ} (k : Fin r → ℕ) (j : Fin r) :
    ∑ i, ((k + Pi.single j 1 : Fin r → ℕ) i : ℤ) = ∑ i, (k i : ℤ) + 1 := by
  simp only [Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single j (fun i _ hij => by simp [Pi.single_eq_of_ne hij]) (fun h => absurd (Finset.mem_univ j) h)]
  simp

omit [Fintype I] [DecidableEq I] in
/-- The rank of a current of `𝔤𝔩(M|L)` is `1`. -/
theorem flowRank_eq_one (hq : (q : ℕ) = 0) (r s : I) (h : deg q ((.inr r, .inr s) : Row n I × Row n I) ≤ 0) :
    flowRank I q (.inl ⟨(.inr r, .inr s), h⟩) = 1 := by
  simp only [flowRank, hq]

omit [Fintype I] [DecidableEq I] in
include hq in
/-- The rank of a letter `Ê_{a,r₀}` of `𝔞` is `1`. -/
theorem flowRank_root_eq_one {c : Neg I q} {a : I} (hc : c.1 = (.inr a, .inl q)) : flowRank I q (.inl c) = 1 := by
  obtain ⟨⟨r, s⟩, hrs⟩ := c
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hc
  simp only [flowRank, hq]
  rfl

/-- **The rank of `Θ_K v`**: for a vector `v` of rank smaller than `N`, `Θ_K v` has a rank smaller than
`N - |K| - N_odd`. -/
theorem absorptionMap_negDiv_mem (hb : IsBlockOrder (I := I) J q g₀) (hg : IsFlowShape q g) [Finite J]
    {N : ℕ} {v : NegExt q Ψ ρ} (hv : v ∈ rankLT ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (negFlowRank q ρ) N)
    (k : Fin (negTwistData (p := p) q Ψ g).length → ℕ) :
    absorptionMap hq Ψ g ρ lt g₀ hg₀ (negDiv Ψ g ρ (k + 1) v) ∈
      absTensorLT q g ρ (N - ∑ j, (k j : ℤ) - (oddDualWord n p (g q)).length) := by
  -- the statement for words, by induction on the rank and the number of letters of `𝔤𝔩(M|L)`
  have key : ∀ (N c : ℕ) (l : List ((Neg I q ⊕ J) × ℤ)), (∀ x ∈ l, x.2 < 0) →
      wordRank (negFlowRank q ρ) l = N → l.countP (fun x => decide (lettersKind q x.1 = 0)) = c →
      ∀ k, absorptionMap hq Ψ g ρ lt g₀ hg₀ (negDiv Ψ g ρ (k + 1)
        (Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ)) l)) ∈
          absTensorLT q g ρ (N + 1 - ∑ j, (k j : ℤ) - (oddDualWord n p (g q)).length) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ihN =>
    intro c
    induction c using Nat.strong_induction_on with
    | _ c ihc =>
    intro l hl hN hc k
    obtain ⟨l', hp, hl'⟩ := exists_perm_block (lettersKind q) hl
    obtain ⟨ε, -, he, -⟩ := word_sub_smul_mem_rankLT (isRank_negFlowRank q Ψ ρ) hp hl
    -- the terms of lower rank
    have hlow : absorptionMap hq Ψ g ρ lt g₀ hg₀ (negDiv Ψ g ρ (k + 1)
        (Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ)) l - ε • Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ)) l')) ∈
          absTensorLT q g ρ (N - ∑ j, (k j : ℤ) - (oddDualWord n p (g q)).length) := by
      rw [hN] at he
      refine (Submodule.span_le (p := (absTensorLT q g ρ (N - ∑ j, (k j : ℤ) -
        (oddDualWord n p (g q)).length)).comap (absorptionMap hq Ψ g ρ lt g₀ hg₀ ∘ₗ negDiv Ψ g ρ (k + 1)))).mpr ?_ he
      rintro _ ⟨l'', hl'', hr, rfl⟩
      exact absTensorLT_mono ρ (by omega) (ihN _ hr _ l'' hl'' rfl rfl k)
    have hl'neg : ∀ x ∈ l', x.2 < 0 := fun x hx => hl x (hp.mem_iff.mpr hx)
    have hN' : wordRank (negFlowRank q ρ) l' = N := by rw [← hN]; exact ((hp.map _).sum_eq).symm
    have hmain : absorptionMap hq Ψ g ρ lt g₀ hg₀ (negDiv Ψ g ρ (k + 1)
        (Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ)) l')) ∈
          absTensorLT q g ρ (N + 1 - ∑ j, (k j : ℤ) - (oddDualWord n p (g q)).length) := by
      rcases hl' with hblock | ⟨a₀, m, w, ha₀, hm, rfl⟩
      · -- a block word lies in `negNa`, where `Θ_K = Λ_K θ`
        have hmem : Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ)) l' ∈ negNa hq Ψ g ρ lt g₀ hg₀ := by
          refine blockSpan_le_negNa hq Ψ g ρ lt g₀ hg₀ hb (Submodule.subset_span
            ⟨l'.map fun x => LinearOPE.letter x.1 x.2, ⟨fun y hy => ?_, ?_⟩, word_eq_lword l'⟩)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
            exact hblock.1 x hx
          · rw [List.map_map]
            exact hblock.2
        rw [absorptionMap_negDiv_of_mem hq Ψ g ρ lt g₀ hg₀ hb hmem k]
        have h := absorptionValue_mem hq Ψ g ρ hg.mono (word_mem_rankLT (ρ := negFlowRank q ρ) hl'neg
          (Nat.lt_succ_of_le hN'.le)) k
        exact_mod_cast h
      · -- a word `X₍ₘ₎ w` with a current `X` of `𝔤𝔩(M|L)`
        obtain ⟨X, rfl, hX⟩ := lettersKind_eq_zero q ha₀
        obtain ⟨⟨r, s⟩, hrs⟩ := X
        obtain ⟨hr0, hs0⟩ := (CosetBound.negKind_eq_zero q).mp hX
        rcases r with i | a
        · exact absurd hr0 (Nat.succ_ne_zero _)
        rcases s with j | b
        · exact absurd hs0 (Nat.succ_ne_zero _)
        have hw : ∀ y ∈ w, y.2 < 0 := fun y hy => hl'neg y (List.mem_cons_of_mem _ hy)
        have hNw : wordRank (negFlowRank q ρ) w + 1 = N := by
          rw [← hN', wordRank_cons]
          change _ = flowRank I q (.inl ⟨(.inr a, .inr b), hrs⟩) + _
          rw [flowRank_eq_one hq a b hrs]
          omega
        have hcw : w.countP (fun x => decide (lettersKind q x.1 = 0)) + 1 = c := by
          rw [← hc, hp.countP_eq, List.countP_cons]
          simp only [ha₀, decide_true, ite_true]
        -- the Ore formula
        have hore := absorptionMap_negDiv_op_curr hq Ψ g ρ lt g₀ hg₀ (a, b) hm k
          (Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ)) w)
        set S := absTensorLT q g ρ (N + 1 - ∑ j, (k j : ℤ) - (oddDualWord n p (g q)).length)
        have hsum : ∑ j, ((k j : K) + 1) • absorptionMap hq Ψ g ρ lt g₀ hg₀ (negDiv Ψ g ρ ((k + Pi.single j 1) + 1)
            (Finsupp.linearCombination K (fun c => Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl c)
              ((twistLetter hq Ψ (negCast hq Ψ g j)).2 + m) (Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ)) w))
              ((negOPE p q Ψ).lin (twistLetter hq Ψ (negCast hq Ψ g j)).1
                ⟨(.inr (a, b).1, .inr (a, b).2), (sub_self _).le⟩))) ∈ S := by
          refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
          rw [Finsupp.linearCombination_apply, map_finsuppSum, map_finsuppSum]
          refine Submodule.finsuppSum_mem _ _ _ _ fun d hd => ?_
          rw [map_smul, map_smul]
          refine Submodule.smul_mem _ _ ?_
          have hd1 := mem_support_lin_root_curr (K := K) (p := p) Ψ (Finsupp.mem_support_iff.mpr hd)
          have hm' : (twistLetter hq Ψ (negCast hq Ψ g j)).2 + m < 0 :=
            add_neg (twistLetter_mem hq Ψ (negCast hq Ψ g j)).1 hm
          -- the word `c₍ₘ₋ₘⱼ₎ w` has the rank `N` and one letter of `𝔤𝔩(M|L)` less
          have hl2 : ∀ x ∈ (((.inl d, (twistLetter hq Ψ (negCast hq Ψ g j)).2 + m) :: w) :
              List ((Neg I q ⊕ J) × ℤ)), x.2 < 0 := List.forall_mem_cons.mpr ⟨hm', hw⟩
          have hN2 : wordRank (negFlowRank q ρ) ((.inl d, (twistLetter hq Ψ (negCast hq Ψ g j)).2 + m) :: w) = N := by
            rw [wordRank_cons]
            change flowRank I q (.inl d) + _ = N
            rw [flowRank_root_eq_one hq hd1]
            omega
          have hk2 : lettersKind q (.inl d : Neg I q ⊕ J) ≠ 0 := by
            change CosetBound.negKind q d ≠ 0
            rw [negKind_of_mem_rootLetters (y := (d, -1)) hq ⟨by norm_num, (a, b).1, hd1⟩]
            exact one_ne_zero
          have hc2 : (((.inl d, (twistLetter hq Ψ (negCast hq Ψ g j)).2 + m) :: w) :
              List ((Neg I q ⊕ J) × ℤ)).countP (fun x => decide (lettersKind q x.1 = 0)) = c - 1 := by
            rw [List.countP_cons]
            simp only [hk2, decide_false, Bool.false_eq_true, ite_false, add_zero]
            omega
          have h1 := ihc (c - 1) (by omega) _ hl2 hN2 hc2 (k + Pi.single j 1)
          rw [Voa.word_cons, sum_add_single] at h1
          exact absTensorLT_mono ρ (by omega) h1
        exact mem_of_add_eq_zero hore hsum
    have e : Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ)) l =
        ε • Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ)) l' +
        (Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ)) l -
          ε • Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ)) l') := by abel
    rw [e, map_add, map_add, map_smul, map_smul]
    exact add_mem (Submodule.smul_mem _ _ hmain) (absTensorLT_mono ρ (by omega) hlow)
  refine (Submodule.span_le (p := (absTensorLT q g ρ (N - ∑ j, (k j : ℤ) - (oddDualWord n p (g q)).length)).comap
    (absorptionMap hq Ψ g ρ lt g₀ hg₀ ∘ₗ negDiv Ψ g ρ (k + 1)))).mpr ?_ hv
  rintro _ ⟨l, hl, hr, rfl⟩
  exact absTensorLT_mono ρ (by omega) (key _ _ l hl rfl rfl k)

end Congruence

end W1Infinity.BRST.Hook
