module

public import W1Infinity.BRST.LineOperators.OddElement.OddReduction
public import W1Infinity.BRST.SpectralFlow.Reduction.FlowRelabel

/-!
# The reduction of the line spaces with a flow by an odd nilpotent element

Let `I` be a finite set of indices with parities `p`, and let `WithPairs I T` be the set `I` with additional pairs
`(i_t, o_t)`, `t ∈ T`, of an even index and an odd index. If `p` belongs to `𝔤𝔩(M|L)` and `T` has `k` elements, then the
larger set belongs to `𝔤𝔩(M+k|L+k)`. Let `ρ` and `σ` be representations of `𝔤𝔩(M+k+n|L+k)` and of `𝔤𝔩(M+k|L+k)` with
finite weight bases, for which all weights are at most zero, and let `ρ₋` and `σ₋` be their zero parts (`hookZeroPart`,
`innerZeroPart`). These are the representations of `𝔤𝔩(M+n|L)` and of `𝔤𝔩(M|L)` on the vectors whose weights are zero
for all additional indices.

Let `D` be the zero mode of the odd current `∑_t Ê_{i_t o_t}`. A vector `x` *reduces* to a vector `u` of the algebra for
the index set `I` if `x = f(u) + Dy` for some `y`, where `f` is the inclusion of the algebra for `I`
(`ReducesModExact`). The file `OddReduction` constructs with `D` a map between the line spaces of the Drinfeld–Sokolov
reduction. This file contains the same construction for the reduction with a flow `g`. The rows of `I` and the
additional rows have the flow zero, so the flow is the same for the two sets of indices.

* `mem_closedFlow_of_reduces`: **if a closed vector for the BRST operator with a flow reduces to `u`, then `u` is a
  closed vector** for the BRST operator with the same flow.
* `reduces_flowAct`: **the action with a flow is compatible with the reduction.** If `c` reduces to `c₀` and `v` reduces
  to `u`, then `c₍ₘ₎v` reduces to `c₀₍ₘ₎u`, for the modes in the modules with a flow (`flowAct`).
* `IsOddCharge.exists_act_eq`: the general form of the last statement, for modules over vertex superalgebras.
* `flowOddReduction hρ hσ`: **the linear map** `F` from `flowLine q g Ψ ρ σ` to `flowLine q g Ψ ρ₋ σ₋`. For a basis
  vector `s` of `σ₋` the vector `F(Φ)_s` is the only vector to which `Φ_s` reduces (`oddHomReduction`).
* `isHom_flowOddReduction_of_hookField`: **the map `F` is linear over `W_{1+∞}`**, which acts by homomorphisms to the
  two cosets that map `J`, `T`, `V` to the explicit fields `hookField`.

All statements hold for every number `Ψ` and for every function `g`.

*Proof.* Let `d` be the differential on the algebra of the hatted currents, the ghosts and the letters. The differential
with a flow is the sum of `d` and of the operators `c^{i,i+1}₍μ_i₎ - c^{i,i+1}₍₀₎` for the columns `i`. These ghosts
belong to old rows, so the operators are compatible with `f`, and `d f(u)` reduces to `du` (`reduces_extExtDiff`).
Therefore the differential with a flow of `f(u)` reduces to the one of `u`. It also anticommutes with `D`, because `D`
is the zero mode of a current of `𝔤𝔩(M+k|L+k)`. This implies the first statement as in the case without a flow.

For the second statement note that `D` is also the zero mode of the odd current in the module with a flow. The currents
`Ê_{i_t o_t}` have the charge zero, and they are not changed by the flow. So `D` is a derivation of the action with a
flow. The inclusion `f` is compatible with the actions, because the charges and the constants of the flows agree
(`map_flowAct`). Here one uses that the two sets of indices have the same superdimension. For `c ∈ W_{1+∞}` the image in
the coset for the larger set reduces to the one in the coset for `I` (`reduces_hookHom`). This gives the last statement.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

/-- **Reductions for modules.** Let the zero mode of the odd vector `d` of `V` have the square zero, and let it
annihilate the image of the homomorphism `f : V' → V`. Let `S` be a module over `V`, let `S'` be a module over `V'`, and
let `θ : S' → S` be a linear map with `θ(u₍ₘ₎w) = f(u)₍ₘ₎θ(w)`, such that `d₍₀₎` has the square zero on `S` and
annihilates the image of `θ`. If `x = f(u) + d₍₀₎x'` and `v = θ(w) + d₍₀₎z`, then `x₍ₘ₎v = θ(u₍ₘ₎w) + d₍₀₎y` for some
`y`. -/
theorem _root_.VertexAlgebraTools.IsOddCharge.exists_act_eq {K V V' M M' : Type*} [CommRing K] [Algebra ℚ K]
    [AddCommGroup V] [Module K V]
    [VertexSuperAlgebra K V] [AddCommGroup V'] [Module K V'] [VertexSuperAlgebra K V'] [AddCommGroup M] [Module K M]
    [AddCommGroup M'] [Module K M'] {f : VertexAlgHom K V' V} {d : V} (h : IsOddCharge f d)
    {S : VertexSuperModule K V M} {S' : VertexSuperModule K V' M'} {θ : M' →ₗ[K] M}
    (hθ : ∀ m u w, θ (S'.act m u w) = S.act m (f u) (θ w)) (hd : ∀ w, S.act 0 d (θ w) = 0)
    (hdd : ∀ y, S.act 0 d (S.act 0 d y) = 0) {x : V} {u : V'} (hx : ReducesModExact f d x u) (w : M') (z : M) (m : ℤ) :
    ∃ y, S.act m x (θ w + S.act 0 d z) = θ (S'.act m u w) + S.act 0 d y := by
  obtain ⟨x', rfl⟩ := hx
  obtain ⟨v, hv⟩ : ∃ v, v = θ w + S.act 0 d z := ⟨_, rfl⟩
  have hv0 : S.act 0 d v = 0 := by rw [hv, map_add, hd, hdd, add_zero]
  -- the products of an exact element of the algebra, and of an exact vector of the module, are exact
  have h1 : S.act m (prod (𝕜 := K) 0 d x') v = S.act 0 d (S.act m x' v) := by
    rw [S.odd_zero_act h.odd, hv0, map_zero, add_zero]
  have h2 : ∀ r, S.act m (proj (𝕜 := K) r (f u)) (S.act 0 d z) =
      S.act 0 d (Parity.koszulSign K Parity.odd r • S.act m (proj (𝕜 := K) r (f u)) z) := fun r => by
    rw [map_smul, S.zero_act h.odd (proj_self r (f u)), ← f.map_proj, h.apply_hom, map_zero, LinearMap.zero_apply,
      zero_add, smul_smul, Parity.koszulSign_mul_self, one_smul]
  obtain ⟨y, hy⟩ : ∃ y, S.act m (f u) (S.act 0 d z) = S.act 0 d y := ⟨_, by
    conv_lhs => rw [← proj_add (𝕜 := K) (f u)]
    rw [map_add, LinearMap.add_apply, h2, h2, ← map_add]⟩
  refine ⟨y + S.act m x' v, ?_⟩
  rw [← hv, map_add (S.act m), LinearMap.add_apply, h1, map_add (S.act 0 d), ← add_assoc, hθ, ← hy, ← map_add, ← hv]

namespace Hook

variable {K : Type*} [Field K] [Algebra ℚ K] {I T : Type*} [Fintype I] [Fintype T] [DecidableEq I] [DecidableEq T]
  {n : ℕ} {p : I → Parity} (q : Fin n) (g : Fin n → ℕ) (Ψ : K) {J J' : Type*}
  {ρ : GlRep K (rowParity (n := n) (pairsParity (T := T) p)) J}

/-! ### The differential with a flow -/

section Differential

variable [Finite J]

omit [Algebra ℚ K] [Fintype I] [Fintype T] [DecidableEq I] [DecidableEq T] in
/-- The character of `𝔪` vanishes on the matrix units with an additional row. -/
private theorem character_of_notMem_range {a : Pos (WithPairs I T) q}
    (ha : a ∉ Set.range (posMap (I := I) (T := T) q)) : character K a.1 = 0 := by
  obtain ⟨⟨i | b, j | c⟩, h⟩ := a
  · exact absurd ⟨⟨(.inl i, .inl j), h⟩, rfl⟩ ha
  all_goals rfl

/-- The differentials with a flow differ from the differentials without a flow by operators that are compatible with the
inclusion of the algebra for the index set `I`. -/
private theorem extFlowQ_sub_extExtIncl (u : ExtExt q Ψ (hookZeroPart ρ)) :
    extFlowQ q g Ψ ρ (extExtIncl q Ψ ρ u) - extExtDiff q Ψ ρ (extExtIncl q Ψ ρ u) =
      extExtIncl q Ψ ρ (extFlowQ q g Ψ (hookZeroPart ρ) u - extExtDiff q Ψ (hookZeroPart ρ) u) := by
  simp only [extFlowQ, LinearMap.add_apply, add_sub_cancel_left, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, map_sum, map_smul, map_sub]
  refine (Fintype.sum_of_injective (posMap q) (posMap_injective q) _ _ (fun a ha => ?_) fun a => ?_).symm
  · rw [character_of_notMem_range q ha, zero_smul]
  · have h1 : character K (posMap (T := T) q a).1 = character K a.1 := by obtain ⟨⟨i | b, j | c⟩, h⟩ := a <;> rfl
    have h2 : ghostShift g (posMap (T := T) q a) = ghostShift g a := by obtain ⟨⟨i | b, j | c⟩, h⟩ := a <;> rfl
    rw [h1, h2, IsSublist.hom_op, IsSublist.hom_op]
    rfl

/-- **The inclusion and the differential with a flow.** Let all weights of `ρ` be `≤ 0`. For every vector `u` of the
algebra of the hatted currents, the ghosts `c` and the letters for the index set `I` the differential with a flow of
`f(u)` reduces to the differential of `u` with the same flow. Here `f` is the inclusion in the algebra for the larger
index set. -/
private theorem reduces_extFlowQ (hw : ∀ j r, ρ.wt j r ≤ 0) (u : ExtExt q Ψ (hookZeroPart ρ)) :
    ReducesModExact (extExtIncl q Ψ ρ) (extendHom (extRep q Ψ ρ) (negToExt _ q Ψ (oddCurr T p q Ψ)))
      (extFlowQ q g Ψ ρ (extExtIncl q Ψ ρ u)) (extFlowQ q g Ψ (hookZeroPart ρ) u) := by
  have h := (reduces_extExtDiff q Ψ hw u).add (ReducesModExact.of_hom
    (extFlowQ q g Ψ (hookZeroPart ρ) u - extExtDiff q Ψ (hookZeroPart ρ) u))
  rwa [← extFlowQ_sub_extExtIncl, add_sub_cancel, add_sub_cancel] at h

/-- **The differential with a flow anticommutes with the odd derivation** `D`, the zero mode of the odd current. -/
private theorem extFlowQ_oddCurr (y : ExtExt q Ψ ρ) :
    extFlowQ q g Ψ ρ (prod (𝕜 := K) 0 (extendHom (extRep q Ψ ρ) (negToExt _ q Ψ (oddCurr T p q Ψ))) y) =
      prod (𝕜 := K) 0 (extendHom (extRep q Ψ ρ) (negToExt _ q Ψ (oddCurr T p q Ψ))) (-extFlowQ q g Ψ ρ y) := by
  have h1 : ∀ (t : T) (y : ExtExt q Ψ ρ), prod (𝕜 := K) 0 (extendHom (extRep q Ψ ρ)
      (negToExt _ q Ψ (innerCurr (pairsParity p) q Ψ (.inr (.inl t), .inr (.inr t))))) y =
        Voa.op _ (.inl (.inl ⟨(.inr (.inr (.inl t)), .inr (.inr (.inr t))), (sub_self _).le⟩)) 0 y := fun t y => by
    rw [innerCurr, neg_eq_gen (pairsParity p) q Ψ (z := (evenRow t, oddRow t)) (sub_self _).le, negToExt_gen,
      extendHom_gen, Voa.prod_gen]
  simp only [oddCurr, map_sum, LinearMap.sum_apply, h1]
  refine Finset.sum_congr rfl fun t _ => (extFlowQ_op_inner q Ψ ρ (.inr (.inl t)) (.inr (.inr t)) 0 y).trans ?_
  rw [show pairsParity p (.inr (.inl t)) + pairsParity p (.inr (.inr t)) = Parity.odd from rfl, sgn_odd, neg_one_smul,
    map_neg]

/-- **The closed vectors for the reduction with a flow reduce to closed vectors.** Let all weights of `ρ` be `≤ 0`, and
let `v = f(u) + Dy` be a closed vector of the Weyl module of `ρ` for the BRST operator with a flow. Then `u` is a closed
vector of the Weyl module of the zero part of `ρ` for the BRST operator with the same flow. -/
theorem mem_closedFlow_of_reduces (hw : ∀ j r, ρ.wt j r ≤ 0) {v : NegExt q Ψ ρ} {u : NegExt q Ψ (hookZeroPart ρ)}
    (hv : v ∈ closedFlow q g Ψ ρ) (hu : ReducesModExact (negExtIncl q Ψ ρ) (negIncl q Ψ ρ (oddCurr T p q Ψ)) v u) :
    u ∈ closedFlow q g Ψ (hookZeroPart ρ) := by
  rw [mem_closedFlow_iff_extFlowQ] at hv ⊢
  refine ⟨(negExt_isReduction p q Ψ hw).mem_weyl hv.1 hu, ?_⟩
  obtain ⟨y, hy⟩ := reduces_negToExtExt q Ψ hu
  -- the differential of `f(u)` is exact, and it reduces to the differential of `u`
  have h2 := hv.2
  rw [hy, map_add, extFlowQ_oddCurr, map_neg, add_neg_eq_zero] at h2
  exact (extExt_isReduction p q Ψ hw).unique (h2 ▸ reduces_extFlowQ q g Ψ hw _) (ReducesModExact.of_exact _)

end Differential

/-! ### The action of the affine algebra of `𝔭` with a flow -/

section Action

/-- **The inclusion of the algebra for the index set `I` is compatible with the flows**: `f(c₍ₘ₎u) = f(c)₍ₘ₎f(u)` for
the modes in the modules with the flow. -/
private theorem negExtIncl_flowAct (m : ℤ) (c : NegAlgebra p q Ψ) (u : NegExt q Ψ (hookZeroPart ρ)) :
    negExtIncl q Ψ ρ ((flowAct q g Ψ (hookZeroPart ρ)).act m c u) =
      (flowAct q g Ψ ρ).act m ((negOPE_isSublist (T := T) p q Ψ).hom c) (negExtIncl q Ψ ρ u) :=
  map_flowAct (i := negMap q) (θ := (negExtIncl q Ψ ρ).toLinearMap) oldRow_injective (rowParity_oldRow p)
    (col_oldRow q) (fun r => by rcases r with i | a <;> rfl) (sdim_pairsParity p) (fun _ => rfl)
    (fun x => (negOPE_isSublist p q Ψ).hom_gen x)
    (fun x m v => ((negExtIncl q Ψ ρ).map_prod _ _ v).trans (by
      rw [extendHom_gen, IsSublist.hom_gen, extendHom_gen]; rfl)) m c u

/-- **The zero mode of the odd current** is the same for the module with a flow and without a flow. -/
private theorem flowAct_oddCurr (v : NegExt q Ψ ρ) : (flowAct q g Ψ ρ).act 0 (oddCurr T p q Ψ) v =
    prod (𝕜 := K) 0 (negIncl q Ψ ρ (oddCurr T p q Ψ)) v := by
  rw [oddCurr, map_sum, map_sum, VertexAlgebraTools.prod_sum_left, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun t _ => (flowAct_innerCurr q g ρ _ 0 v).trans ?_
  rw [ite_eq_right fun h => Sum.inl_ne_inr (Sum.inr_injective h.2), add_zero]
  rfl

/-- **The action of the affine algebra of `𝔭` with a flow is compatible with the reduction.** Let all weights of `ρ` be
`≤ 0`. If `c` reduces to `c₀` and `v` reduces to `u`, then `c₍ₘ₎v` reduces to `c₀₍ₘ₎u`, for the modes in the modules
with a flow. -/
theorem reduces_flowAct (hw : ∀ j r, ρ.wt j r ≤ 0) {c : NegAlgebra (pairsParity (T := T) p) q Ψ}
    {c₀ : NegAlgebra p q Ψ} (hc : ReducesModExact (negOPE_isSublist (T := T) p q Ψ).hom (oddCurr T p q Ψ) c c₀)
    {v : NegExt q Ψ ρ} {u : NegExt q Ψ (hookZeroPart ρ)}
    (hv : ReducesModExact (negExtIncl q Ψ ρ) (negIncl q Ψ ρ (oddCurr T p q Ψ)) v u) (m : ℤ) :
    ReducesModExact (negExtIncl q Ψ ρ) (negIncl q Ψ ρ (oddCurr T p q Ψ)) ((flowAct q g Ψ ρ).act m c v)
      ((flowAct q g Ψ (hookZeroPart ρ)).act m c₀ u) := by
  have h := negExt_isReduction p q Ψ hw
  obtain ⟨z, rfl⟩ := hv
  obtain ⟨y, hy⟩ := (negAlgebra_isReduction (T := T) p q Ψ).toIsOddCharge.exists_act_eq
    (S := flowAct q g Ψ ρ) (S' := flowAct q g Ψ (hookZeroPart ρ)) (θ := (negExtIncl q Ψ ρ).toLinearMap)
    (negExtIncl_flowAct q g Ψ) (fun w => (flowAct_oddCurr q g Ψ _).trans (h.apply_hom w))
    (fun y => by rw [flowAct_oddCurr, flowAct_oddCurr, h.sq]) hc u z m
  rw [flowAct_oddCurr, flowAct_oddCurr] at hy
  exact ⟨y, hy⟩

end Action

/-! ### The line spaces -/

section Line

variable {q g Ψ} {σ : GlRep K (pairsParity (T := T) p) J'} (hρ : ∀ j r, ρ.wt j r ≤ 0) (hσ : ∀ j a, σ.wt j a ≤ 0)
  [Finite J]

/-- **The reduction of the line spaces with a flow by the odd nilpotent element** `∑_t E_{i_t o_t}`. Let all weights of
`ρ` and `σ` be at most zero. The map sends the homomorphism `Φ` to the family of the classes of the vectors `Φ_s` in the
cohomology of the odd derivation, where `s` runs over the basis vectors of `σ` whose weights are zero for all additional
indices. -/
def flowOddReduction : flowLine q g Ψ ρ σ →ₗ[K] flowLine q g Ψ (hookZeroPart ρ) (innerZeroPart σ) :=
  oddHomReduction hρ hσ fun _ hv _ hu => mem_closedFlow_of_reduces q g Ψ hρ hv hu

/-- **The vectors `Φ_s` reduce to the vectors `F(Φ)_s`**, where `F` is the reduction of the line spaces with a flow. -/
theorem reduces_flowOddReduction (Φ : flowLine q g Ψ ρ σ) (j : {j // σ.IsZeroAt (Equiv.refl (WithPairs I T)) j}) :
    ReducesModExact (negExtIncl q Ψ ρ) (negIncl q Ψ ρ (oddCurr T p q Ψ)) (Φ.1 j) ((flowOddReduction hρ hσ Φ).1 j) :=
  reduces_oddHomReduction hρ hσ _ Φ j

variable [Finite J']

/-- **The reduction of the line spaces with a flow is a homomorphism of modules.** Let `C` be an even vertex algebra
that maps to the two cosets by homomorphisms `f` and `f₀`, such that `f(c)` reduces to `f₀(c)` for all `c`. Then the
reduction is a homomorphism of modules over `C`. -/
theorem isHom_flowOddReduction {C : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C]
    (f : VertexAlgHom K C (hookCoset (pairsParity (T := T) p) q Ψ).carrier)
    (f₀ : VertexAlgHom K C (hookCoset p q Ψ).carrier)
    (h : ∀ c, ReducesModExact (negOPE_isSublist (T := T) p q Ψ).hom (oddCurr T p q Ψ) (f c).1 (f₀ c).1) :
    letI := flowLineAct q g ρ f σ
    letI := flowLineAct q g (hookZeroPart ρ) f₀ (innerZeroPart σ)
    VertexModule.IsHom K C (flowOddReduction (q := q) (g := g) (Ψ := Ψ) hρ hσ) := fun m c Φ =>
  Subtype.ext (funext fun j => (oddHomReduction_apply_eq_iff hρ hσ _ _ j _).mpr
    (reduces_flowAct q g Ψ hρ (h c) (reduces_flowOddReduction hρ hσ Φ j) m))

/-- **The reduction of the line spaces with a flow is linear over `W_{1+∞}`.** Let all weights of `ρ` and `σ` be at most
zero. The algebra `W_{1+∞}` acts on the two line spaces by homomorphisms `φ` and `φ₀` to the two cosets that map `J`,
`T`, `V` to the explicit fields `hookField`. -/
theorem isHom_flowOddReduction_of_hookField {ψ : K}
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset (pairsParity (T := T) p) q Ψ).carrier}
    {φ₀ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p q Ψ).carrier}
    (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField (pairsParity p) q Ψ i)
    (hφ₀ : ∀ i, (φ₀ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p q Ψ i) :
    letI := flowLineAct q g ρ φ σ
    letI := flowLineAct q g (hookZeroPart ρ) φ₀ (innerZeroPart σ)
    VertexModule.IsHom K (W1Inf K 1 (-Ψ) ψ) (flowOddReduction (q := q) (g := g) (Ψ := Ψ) hρ hσ) :=
  isHom_flowOddReduction hρ hσ φ φ₀ (reduces_hookHom hφ hφ₀)

end Line

end Hook

end W1Infinity.BRST
