module

public import W1Infinity.BRST.Representations.GlAddStr
public import W1Infinity.BRST.SpectralFlow.Reduction.FlowComplex

/-!
# The line spaces of the Drinfeld–Sokolov reduction with a flow

Let `Q^g` be the BRST operator of the Drinfeld–Sokolov reduction with the flow `g` (`flowQ` in `FlowOperators`), and let
`closedFlow q g Ψ ρ` be the space of the closed vectors of the Weyl module of `𝔭` for this operator. The line space
`flowLine q g Ψ ρ σ` consists of the homomorphisms from a representation `σ` of `𝔤𝔩(M|L)` to this space. This file
contains the action of the coset `hookCoset p q Ψ` on the line space. All statements hold for every `Ψ` and for
arbitrary natural numbers `g(i)`.

* `flowAct_mem_closedFlow`: **the closed vectors of the affine algebra of `𝔭` act on `closedFlow q g Ψ ρ`** by the modes
  of the module with the flow (`flowAct`).
* `flowAct_commute`: the modes of the even elements of the coset for the module with the flow commute with the currents
  of `𝔤𝔩(M|L)`.
* `flowLineAct`: **for a finite basis of `σ` the line space with a flow is a module over every even vertex algebra that
  maps to the coset.** For irrational `Ψ` one can take `W_{1+∞}`. An element acts on each component (`flowLineAct_act`).
* `mem_flowLine_addStr`: **the homomorphisms from the representation `σ ⊗ (-g(q) · str)` (`GlRep.addStr`) are the
  homomorphisms from `σ` for the action of the currents of `𝔤𝔩(M|L)` with the flow.** By `flowAct_innerCurr` the two
  actions of these currents differ by the constants `g(q) str(E_x)`.

*Proofs.* The operator `Q^g` is the zero mode of the BRST vector for the module `complexFlowAct` of `FlowComplex`. So it
is an odd derivation for this module, and the modes of a closed element of the complex map vectors `x` with `Q^g x = 0`
to such vectors. The homomorphism `toComplexExt` intertwines the modules `flowAct` and `complexFlowAct`, and this gives
`flowAct_mem_closedFlow`. For `flowAct_commute` consider the commutator formula for the module `flowAct`. The currents
commute with the elements of the coset, so their modes for the module with the flow commute. The modes of the currents
without a flow differ from these modes only by constants, which cancel in the commutator.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA VertexSuperAlgebra LinearOPE
open W1Infinity.Algebra hiding invFact
open Cohomology (VertexSuperModule)

namespace Hook

variable {K : Type*} [Field K] [Algebra ℚ K] {I J J' : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  (q : Fin n) (g : Fin n → ℕ) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J)

/-! ### The action of the reduction -/

/-- **The closed vectors of the affine algebra of `𝔭` act on the closed vectors of the Weyl module** for the reduction
with a flow: the modes of a closed vector for the module with a flow preserve the closed vectors of the Weyl module for
the BRST operator with the same flow. -/
theorem flowAct_mem_closedFlow {c : NegAlgebra p q Ψ} (hc : c ∈ (hookClosed p q Ψ).carrier) (m : ℤ) {v : NegExt q Ψ ρ}
    (hv : v ∈ closedFlow q g Ψ ρ) : (flowAct q g Ψ ρ).act m c v ∈ closedFlow q g Ψ ρ := by
  refine ⟨flowAct_mem_weyl q g Ψ ρ m c hv.1, ?_⟩
  have h0 : flowQ q g Ψ ρ (toComplexExt q Ψ ρ v) = 0 := hv.2
  change flowQ q g Ψ ρ (toComplexExt q Ψ ρ ((flowAct q g Ψ ρ).act m c v)) = 0
  rw [toComplexExt_flowAct, ← complexFlowAct_brst]
  exact (complexFlowAct q g Ψ ρ).zero_act_eq_zero (hookMatter p q Ψ).q_par ((mem_hookClosed p q Ψ).mp hc)
    ((complexFlowAct_brst q g Ψ ρ _).trans h0) m

/-- **The modes of the even elements of the coset for the module with a flow commute with the currents of `𝔤𝔩(M|L)`.**
-/
theorem flowAct_commute (c : (hookCoset p q Ψ).carrier) (hc : proj (𝕜 := K) .even c.1 = c.1) (x : I × I) (m k : ℤ)
    (v : NegExt q Ψ ρ) : prod (𝕜 := K) k ((hookExtCurrents q Ψ ρ).X x) ((flowAct q g Ψ ρ).act m c.1 v) =
      (flowAct q g Ψ ρ).act m c.1 (prod (𝕜 := K) k ((hookExtCurrents q Ψ ρ).X x) v) := by
  have h1 := (flowAct q g Ψ ρ).comm_formula ((innerCurr_hasOPE p q Ψ).homog x) hc v k m
  rw [Parity.koszulSign_even_right, one_smul, finiteSum_eq_zero fun j => by
    rw [mem_commutant.mp c.2.2 x j, map_zero, LinearMap.zero_apply, smul_zero], add_zero, flowAct_innerCurr,
    flowAct_innerCurr, map_add] at h1
  -- the constants cancel
  split_ifs at h1
  · rwa [map_smul, add_left_inj] at h1
  · rwa [map_zero, add_zero, add_zero] at h1

variable {Ψ} {C : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C]
  (f : VertexAlgHom K C (hookCoset p q Ψ).carrier) (σ : GlRep K p J')

/-- **The affine algebra of `𝔭` with the letters of `ρ` as a module over an even vertex algebra** `C` with a
homomorphism to the coset. An element `c` acts by the modes of its image in the coset for the module with a flow. -/
@[reducible] def flowCosetAct : VertexModule K C (NegExt q Ψ ρ) :=
  ((flowAct q g Ψ ρ).comap ((hookCoset p q Ψ).valHom.comp f)).toVertexModule

/-- **The line space with a flow is a module over every even vertex algebra that maps to the coset** `hookCoset p q Ψ`,
if the basis of `σ` is finite. An element `c` acts on every component of a homomorphism by the modes of its image in the
coset for the module with a flow. -/
@[reducible] def flowLineAct [Finite J'] : VertexModule K C (flowLine q g Ψ ρ σ) :=
  homActModule σ (flowCosetAct q g ρ f)
    (fun c x m n v => flowAct_commute q g Ψ ρ (f c) (congrArg Subtype.val (proj_even_hom f c)) x m n v)
    fun c m _ hv => flowAct_mem_closedFlow q g Ψ ρ (f c).2.1 m hv

/-- The components of the image of a homomorphism under the action. -/
theorem flowLineAct_act [Finite J'] (m : ℤ) (c : C) (Φ : flowLine q g Ψ ρ σ) (j : J') :
    ((flowLineAct q g ρ f σ).act m c Φ).1 j = (flowAct q g Ψ ρ).act m (f c).1 (Φ.1 j) := rfl

/-! ### Homomorphisms for the currents with a flow -/

/-- **The homomorphisms from `σ` for the action of the currents of `𝔤𝔩(M|L)` with the flow** are the elements of the
line space for the representation `σ ⊗ (-g(q) · str)`. So a family `Φ` of closed vectors belongs to this line space if
and only if for the module with the flow the zero modes of the currents act on `Φ` by `σ`, and the positive modes by
zero. -/
theorem mem_flowLine_addStr {Φ : J' → NegExt q Ψ ρ} : Φ ∈ flowLine q g Ψ ρ (σ.addStr (-(g q : ℤ))) ↔
    (∀ j, Φ j ∈ closedFlow q g Ψ ρ) ∧ ∀ (x : I × I) (k : ℕ) (j : J'),
      (flowAct q g Ψ ρ).act (k : ℤ) (innerCurr p q Ψ x) (Φ j) =
        if k = 0 then Finsupp.linearCombination K Φ (σ.act x j) else 0 := by
  refine and_congr_right fun _ => forall_congr' fun x => forall_congr' fun k => forall_congr' fun j => ?_
  rw [flowAct_innerCurr, GlRep.linComb_addStr]
  by_cases hk : k = 0
  · subst hk
    by_cases hx : x.1 = x.2
    · simp only [hx, Nat.cast_zero, ite_true, and_self, Int.cast_neg, Int.cast_natCast, neg_mul, neg_smul,
        ← sub_eq_add_neg]
      exact eq_sub_iff_add_eq
    · simp only [hx, Nat.cast_zero, ite_true, and_false, ite_false, add_zero]
  · simp only [hk, Nat.cast_eq_zero, false_and, ite_false, add_zero]

end Hook

end W1Infinity.BRST
