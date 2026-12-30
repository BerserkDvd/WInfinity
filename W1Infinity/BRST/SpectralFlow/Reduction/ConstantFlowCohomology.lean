module

public import W1Infinity.BRST.LineOperators.CornerFields
public import VertexAlgebraTools.MultiplicitySpaces.ModuleReductionCharacter
public import W1Infinity.BRST.SpectralFlow.Reduction.ConstantFlow
public import W1Infinity.BRST.SpectralFlow.Reduction.FlowLineCohomology

import Mathlib.Tactic.Abel

/-!
# The cohomology with three labels for flows that differ by a constant

Let `ρ` be a representation of `𝔤𝔩(M+n|L)` and let `μ` be a representation of `𝔤𝔩(M|L)`. Let `g` be a flow, that is, a
natural number `g(i)` for every row `i = 0, …, n-1` of the Jordan block. The cohomology with three labels is defined in
two steps (`FlowLineCohomology`). First one takes the Drinfeld–Sokolov reduction `A_g` of the Weyl module `V^Ψ_ρ` with
the flow `g` (`flowCohomology q g Ψ ρ 0`). Then one takes the BRST cohomology of `A_g ⊗ V^{1-Ψ}_μ ⊗ ghosts` relative to
`𝔤𝔩(M|L)`. In this file it is called `H(g, μ)`. The corner algebra and `W_{1+∞}` act on it.

Let `k` be a natural number, and let `g + k` be the flow with the numbers `g(i) + k`. This file shows that one can
replace the flow `g + k` by the flow `g`, if one replaces `μ` by the representation `μ ⊗ (k · str)`, in which a matrix
unit `E` acts by `μ(E) + k str(E)` (`GlRep.addStr`), and if one shifts the action of `W_{1+∞}` by a multiple of the
current `J`.

* `flowCohomologyAddEquiv`: the Drinfeld–Sokolov reductions `A_{g+k}` and `A_g` are the same space, because the
  constraints contain only the differences `g(i+1) - g(i)`.
* `isCurrentShift_flowCohomologyAddEquiv`: the currents of `𝔤𝔩(M|L)` act on `A_{g+k}` by the same operators as on `A_g`,
  up to the constants `k str(E_ab)` in the zero modes.
* `flowLineCohomologyAddEquiv`: **`H(g + k, μ)` is isomorphic to `H(g, μ ⊗ (k · str))`**, for every `Ψ` and in every
  ghost number.
* `isHom_flowLineCohomologyAddEquiv`: **the algebra `W_{1+∞}` acts on `H(g + k, μ)` like on `H(g, μ ⊗ (k · str))`, but
  shifted by the current `-kΨJ`.** Here `Ψ ≠ 0, 1`, and `W_{1+∞}` acts through a homomorphism to the coset that maps `J`
  to the field `J` of the coset. For the Cartan elements of the affine Yangian the shift is `ψ(u) ↦ ψ(u + kΨ)`.
* `isHom_flowLineCohomologyAddEquiv_corner`: the same statement for homomorphisms from `W_{1+∞}` to the corner algebra
  `hookBRSTH0 p q Ψ`, for irrational `Ψ`.

The numbers `g(i)`, the representations `ρ` and `μ` and the parameters of `W_{1+∞}` are arbitrary. It is not assumed
that the numbers `g(i)` increase (`IsFlow`) or that the representations have finite dimension.

*Proof.*

1. *The action of the affine algebra of `𝔭`.* It acts on the complex `V^Ψ_ρ ⊗ ghosts` through the currents `Ê_rs`, the
   sums of `E_rs` and of currents of the ghosts. The spectral flow of the complex changes the modes of the ghosts and of
   `E_rs`. The result for `Ê_rs` is again a spectral flow, `Ê_rs₍ₘ₎ ↦ Ê_rs₍ₘ₊f_r-f_s₎ + c_rs δ_{m,0}`, where
   `f_i = g(i)` for the rows of the block and `f_a = 0` otherwise. The constants `c_rs` can be calculated on the vacuum,
   and they are those of the flow of the affine algebra of `𝔭` (`complexFlowAct_comap`).
2. *Flows can be added.* So the action for the flow `g + k` is the flow by the constant `k` of the action for the flow
   `g`. By `ConstantFlow` this adds the constants `k str(E_ab)` to the zero modes of the currents of `𝔤𝔩(M|L)`, it does
   not change the other modes of these currents, and it shifts the action of the coset by the current `-kΨJ`. The BRST
   operators are the same.
3. *The character can be moved to `μ`.* The second step of the reduction contains only the sums of the currents of the
   two factors `A_{g+k}` and `V^{1-Ψ}_μ`. So one can add the constants `k str(E_ab)` to the currents of the second
   factor instead of the first one, and this replaces `μ` by `μ ⊗ (k · str)`
   (`VertexAlgebraTools.MultiplicitySpaces.ModuleReductionCharacter`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools VertexSuperAlgebra LinearOPE GeneratingFunctions W1Infinity.W1Inf
open GeneralLinear (gl)

variable {K : Type*} [Field K] [Algebra ℚ K] {I J J' : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  (q : Fin n) (g : Fin n → ℕ) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J)

/-! ### The complex -/

/-- The image of a generator of the affine algebra of `𝔭` in the BRST complex acts on the complex with a flow by a
shifted mode and by a constant. -/
private theorem exists_const (x : Neg I q) : ∃ c : K, ∀ (m : ℤ) (v : ComplexExt q Ψ ρ),
    (complexFlowAct q g Ψ ρ).act m (toComplex p q Ψ (Voa.gen _ x)) v =
      prod (𝕜 := K) (m + (rowFlow I g x.1.1 - rowFlow I g x.1.2))
        (complexIncl q Ψ ρ (toComplex p q Ψ (Voa.gen _ x))) v + if m = 0 then c • v else 0 := by
  have h1 : toComplex p q Ψ (Voa.gen _ x) = hookCurr p q Ψ x.1 + (hookGhosts p q Ψ).matrixCurrent
      ((gl K (rowParity (n := n) p)).par x.1) (DrinfeldSokolov.posMatrix (gl K (rowParity (n := n) p)) (deg q) x.1) :=
    (hat_hasOPE p q Ψ).lift_gen x
  refine ⟨(complexFlow p q g Ψ).const (.inl x.1) - Parity.koszulSign K ((gl K (rowParity (n := n) p)).par x.1)
    ((gl K (rowParity (n := n) p)).par x.1) * ∑ i :
      Pos I q, DrinfeldSokolov.posMatrix (gl K (rowParity (n := n) p)) (deg q) x.1
      i i * ((posLie K p q).s i * ghostShift g i), fun m v => ?_⟩
  rw [h1, map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, complexFlowAct_curr,
    complexFlowAct_matrixCurrent q g Ψ ρ _ (R := DrinfeldSokolov.posMatrix (gl K (rowParity (n := n) p)) (deg q) x.1)
      (d := rowFlow I g x.1.1 - rowFlow I g x.1.2) (fun i j h => ghostShift_of_ne_zero g h)]
  split_ifs
  · rw [sub_smul]; abel
  · abel

/-- **The affine algebra of `𝔭` acts on the complex with a flow by the spectral flow** of its action on the complex. -/
theorem complexFlowAct_comap : (complexFlowAct q g Ψ ρ).comap (toComplex p q Ψ) =
    (negFlow p q g Ψ).module ((VertexSuperModule.ofHom (complexIncl q Ψ ρ)).comap (toComplex p q Ψ)) := by
  refine VertexSuperModule.ext_of_gen fun x m v => ?_
  obtain ⟨c, hc⟩ := exists_const q g Ψ ρ x
  have h0 : vac (𝕜 := K) (V := ComplexExt q Ψ ρ) ≠ 0 := ((complexOPE_isLie p q Ψ).extend _).vac_ne_zero
  -- the constant can be calculated on the vacuum, which is the image of the vacuum of the affine algebra of `𝔭`
  have h1 : c = (negFlow p q g Ψ).const x := by
    have h2 := toComplexExt_flowAct q g Ψ ρ 0 (Voa.gen _ x) (vac (𝕜 := K))
    rw [VertexAlgHom.map_vac, hc, ite_eq_left rfl, flowAct, LinearOPE.SpectralFlow.module_gen, ite_eq_left rfl, map_add,
      map_smul, VertexAlgHom.map_vac] at h2
    have h3 : toComplexExt q Ψ ρ ((VertexSuperModule.ofHom (negIncl q Ψ ρ)).act (0 + (negFlow p q g Ψ).charge x)
        (Voa.gen _ x) (vac (𝕜 := K))) = prod (𝕜 := K) (0 + (rowFlow I g x.1.1 - rowFlow I g x.1.2))
          (complexIncl q Ψ ρ (toComplex p q Ψ (Voa.gen _ x))) (vac (𝕜 := K)) := by
      rw [VertexSuperModule.ofHom_act, VertexAlgHom.map_prod, VertexAlgHom.map_vac, toComplexExt_negIncl]
      rfl
    rw [h3, add_right_inj] at h2
    exact (smul_left_injective K h0 h2).symm
  rw [VertexSuperModule.comap_act, hc, LinearOPE.SpectralFlow.module_gen, h1]
  rfl

/-- The affine algebra of `𝔭` acts on the complex with the flow `g + k` by the flow by the constant `k` of the action
for the flow `g`. -/
private theorem complexFlowAct_add (k : ℕ) (m : ℤ) (c : NegAlgebra p q Ψ) (v : ComplexExt q Ψ ρ) :
    (complexFlowAct q (fun i => g i + k) Ψ ρ).act m (toComplex p q Ψ c) v =
      ((negFlow p q (fun _ => k) Ψ).module ((complexFlowAct q g Ψ ρ).comap (toComplex p q Ψ))).act m c v := by
  change ((complexFlowAct q (fun i => g i + k) Ψ ρ).comap (toComplex p q Ψ)).act m c v = _
  rw [complexFlowAct_comap, negFlow_module_add, ← complexFlowAct_comap]

/-! ### The Drinfeld–Sokolov reduction -/

/-- The cocycles do not change if a constant is added to the flow. -/
theorem flowCocycles_add (k : ℕ) (m : ℤ) :
    (flowComplex q (fun i => g i + k) Ψ ρ).cocycles ∅ m = (flowComplex q g Ψ ρ).cocycles ∅ m :=
  Submodule.ext fun x => by rw [mem_flowCocycles, mem_flowCocycles, flowQ_add]

/-- The coboundaries do not change if a constant is added to the flow. -/
theorem flowCoboundaries_add (k : ℕ) (m : ℤ) :
    (flowComplex q (fun i => g i + k) Ψ ρ).coboundaries ∅ m = (flowComplex q g Ψ ρ).coboundaries ∅ m :=
  Submodule.ext fun x => by rw [mem_flowCoboundaries, mem_flowCoboundaries, flowQ_add]

/-- **The Drinfeld–Sokolov reductions for the flows `g + k` and `g` are the same space.** The isomorphism maps the class
of a cocycle `x` to the class of `x`. -/
def flowCohomologyAddEquiv (k : ℕ) (m : ℤ) :
    flowCohomology q (fun i => g i + k) Ψ ρ m ≃ₗ[K] flowCohomology q g Ψ ρ m :=
  VertexAlgebraTools.subquotientEquiv LinearMap.id (fun _ hx => (flowCocycles_add q g Ψ ρ k m).le hx)
    (fun y hy => ⟨y, (flowCocycles_add q g Ψ ρ k m).ge hy, rfl⟩)
    fun x _ => (SetLike.ext_iff.mp (flowCoboundaries_add q g Ψ ρ k m) x)

/-- The isomorphism maps the class of a cocycle `x` to the class of `x`. -/
theorem flowCohomologyAddEquiv_cls (k : ℕ) (m : ℤ) (x : (flowComplex q (fun i => g i + k) Ψ ρ).cocycles ∅ m) :
    flowCohomologyAddEquiv q g Ψ ρ k m ((flowComplex q (fun i => g i + k) Ψ ρ).cls ∅ m x) =
      (flowComplex q g Ψ ρ).cls ∅ m ⟨x.1, (flowCocycles_add q g Ψ ρ k m).le x.2⟩ := rfl

/-- The action of the class of a closed vector `c` of the affine algebra of `𝔭` on the class of a cocycle. -/
theorem flowModule_act_hookClass (m l : ℤ) (c : (hookClosed p q Ψ).carrier)
    (x : (flowComplex q g Ψ ρ).cocycles ∅ m) :
    (flowModule q g Ψ ρ m).act l (hookClass p q Ψ c) ((flowComplex q g Ψ ρ).cls ∅ m x) = (flowComplex q g Ψ ρ).cls ∅ m
      ⟨(complexFlowAct q g Ψ ρ).act l (toComplex p q Ψ c.1) x.1,
        (flowComplex q g Ψ ρ).act_mem_cocycles (toComplex_mem_cocycles c.2) x.2 l⟩ := rfl

/-- The modes of the currents of `𝔤𝔩(M|L)` on the reductions for the flows `g + k` and `g`. -/
private theorem flowCohomologyAddEquiv_act_curr (k : ℕ) (x : I × I) (m : ℤ)
    (y : (flowComplex q (fun i => g i + k) Ψ ρ).cocycles ∅ 0) : flowCohomologyAddEquiv q g Ψ ρ k 0
      ((flowModule q (fun i => g i + k) Ψ ρ 0).act m (reductionCurr p q Ψ x)
        ((flowComplex q (fun i => g i + k) Ψ ρ).cls ∅ 0 y)) =
      (flowModule q g Ψ ρ 0).act m (reductionCurr p q Ψ x)
        ((flowComplex q g Ψ ρ).cls ∅ 0 ⟨y.1, (flowCocycles_add q g Ψ ρ k 0).le y.2⟩) +
      if m = 0 ∧ x.1 = x.2 then (((k : ℤ) : K) * sgn K (p x.1)) •
        (flowComplex q g Ψ ρ).cls ∅ 0 ⟨y.1, (flowCocycles_add q g Ψ ρ k 0).le y.2⟩ else 0 := by
  have h1 := (complexFlowAct_add q g Ψ ρ k m (innerCurr p q Ψ x) y.1).trans
    (negFlow_const_act_innerCurr q Ψ _ k x m y.1)
  rw [reductionCurr, flowModule_act_hookClass, flowModule_act_hookClass, flowCohomologyAddEquiv_cls]
  by_cases hx : m = 0 ∧ x.1 = x.2
  · rw [ite_eq_left hx] at h1 ⊢
    rw [Int.cast_natCast, ← map_smul, ← map_add]
    exact congrArg ((flowComplex q g Ψ ρ).cls ∅ 0) (Subtype.ext h1)
  · rw [ite_eq_right hx, add_zero] at h1 ⊢
    exact congrArg ((flowComplex q g Ψ ρ).cls ∅ 0) (Subtype.ext h1)

/-- The sign operator on the class of a cocycle. -/
private theorem flowSign_cls (x : (flowComplex q g Ψ ρ).cocycles ∅ 0) : ∃ h, (flowSign q g Ψ ρ 0).sign
    ((flowComplex q g Ψ ρ).cls ∅ 0 x) =
      (flowComplex q g Ψ ρ).cls ∅ 0 ⟨VertexAlgebraTools.signTwist (𝕜 := K) Parity.odd x.1, h⟩ :=
  ⟨_, (flowComplex q g Ψ ρ).signH_cls (flowComplexSign q g Ψ ρ) (fun _ => flowComplexSign_mem q g Ψ ρ)
    (num_flowComplexSign q g Ψ ρ) ∅ 0 x⟩

/-- The sign operators of the reductions for the flows `g + k` and `g` agree. -/
private theorem flowCohomologyAddEquiv_sign (k : ℕ) (c : flowCohomology q (fun i => g i + k) Ψ ρ 0) :
    flowCohomologyAddEquiv q g Ψ ρ k 0 ((flowSign q (fun i => g i + k) Ψ ρ 0).sign c) =
      (flowSign q g Ψ ρ 0).sign (flowCohomologyAddEquiv q g Ψ ρ k 0 c) := by
  obtain ⟨y, rfl⟩ := (flowComplex q (fun i => g i + k) Ψ ρ).cls_surjective ∅ 0 c
  obtain ⟨h1, h2⟩ := flowSign_cls q (fun i => g i + k) Ψ ρ y
  obtain ⟨h3, h4⟩ := flowSign_cls q g Ψ ρ ⟨y.1, (flowCocycles_add q g Ψ ρ k 0).le y.2⟩
  rw [h2, flowCohomologyAddEquiv_cls, flowCohomologyAddEquiv_cls, h4]

/-- **The currents of `𝔤𝔩(M|L)` on the reductions for the flows `g + k` and `g`** differ by the character `k · str`. -/
theorem isCurrentShift_flowCohomologyAddEquiv (k : ℕ) : IsCurrentShift (reductionCurrents p q Ψ)
    (flowSign q (fun i => g i + k) Ψ ρ 0) (flowSign q g Ψ ρ 0) k (flowCohomologyAddEquiv q g Ψ ρ k 0) where
  current x m c := by
    obtain ⟨y, rfl⟩ := (flowComplex q (fun i => g i + k) Ψ ρ).cls_surjective ∅ 0 c
    exact flowCohomologyAddEquiv_act_curr q g Ψ ρ k x m y
  sign := flowCohomologyAddEquiv_sign q g Ψ ρ k

/-! ### The cohomology with three labels -/

section Lines

/-- **The cohomologies with three labels for flows that differ by a constant.** For every `Ψ`, for arbitrary natural
numbers `g(j)` and `k`, for arbitrary representations `ρ` and `μ` and in every ghost number `i`, the cohomology for the
flow `g + k` and the representation `μ` is isomorphic to the cohomology for the flow `g` and the representation
`μ ⊗ (k · str)`. The isomorphism is induced by the map of the complexes that is the identity on the Drinfeld–Sokolov
reduction and on the ghosts, and that maps the Weyl module of `μ` to the Weyl module of `μ ⊗ (k · str)`
(`gaugeModuleShiftEquiv`). -/
def flowLineCohomologyAddEquiv (μ : GlRep K p J') (k : ℕ) (i : ℤ) :
    flowLineCohomology q (fun j => g j + k) Ψ ρ μ i ≃ₗ[K] flowLineCohomology q g Ψ ρ (μ.addStr k) i :=
  gaugeModuleShiftEquiv μ (isCurrentShift_flowCohomologyAddEquiv q g Ψ ρ k) i

variable {Ψ} {ε₁ ε₂ ψ : K} (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1) (φ : VertexAlgHom K (W1Inf K ε₁ ε₂ ψ) (hookCoset p q Ψ).carrier)
  (hJ : (φ (W1Inf.J ε₁ ε₂ ψ)).1 = hookField p q Ψ 0)
include h0 h1 hJ

/-- The action of `W_{1+∞}` on the reductions for the flows `g + k` and `g`. -/
private theorem flowCohomologyAddEquiv_act_hom (k : ℕ) (m : ℤ) (x : W1Inf K ε₁ ε₂ ψ)
    (c : flowCohomology q (fun i => g i + k) Ψ ρ 0) : flowCohomologyAddEquiv q g Ψ ρ k 0
      ((flowModule q (fun i => g i + k) Ψ ρ 0).act m ((cosetClass p q Ψ).comp φ x).1 c) =
        finiteSum fun l : ℕ => (flowModule q g Ψ ρ 0).act (m - l) ((cosetClass p q Ψ).comp φ
          (shiftCoeff (R := K) (-(k * Ψ) • W1Inf.J ε₁ ε₂ ψ) l x)).1 (flowCohomologyAddEquiv q g Ψ ρ k 0 c) := by
  obtain ⟨y, rfl⟩ := (flowComplex q (fun i => g i + k) Ψ ρ).cls_surjective ∅ 0 c
  have hc := ModuleShift.isCurrent_smul (-(k * Ψ)) (isCurrent_J ε₁ ε₂ ψ)
  have hz := ModuleShift.prod_zero_smul (-(k * Ψ)) (current_zero ε₁ ε₂ ψ)
  have hn := ModuleShift.exists_isKilledByModes_smul (-(k * Ψ)) (exists_isNil ε₁ ε₂ (ψ := ψ))
  obtain ⟨A, hA⟩ := ModuleShift.exists_shiftCoeff hc hz hn x
  have hy := (flowCocycles_add q g Ψ ρ k 0).le y.2
  -- the class of the image of an element `x` of `W_{1+∞}`
  have h2 : ∀ x, ((cosetClass p q Ψ).comp φ x).1 = hookClass p q Ψ ⟨(φ x).1, (φ x).2.1⟩ := fun _ => rfl
  let w : ℕ → (flowComplex q g Ψ ρ).cocycles ∅ 0 := fun l =>
    ⟨(complexFlowAct q g Ψ ρ).act (m - l) (toComplex p q Ψ
      (φ (shiftCoeff (R := K) (-(k * Ψ) • W1Inf.J ε₁ ε₂ ψ) l x)).1) y.1,
      (flowComplex q g Ψ ρ).act_mem_cocycles (toComplex_mem_cocycles (φ _).2.1) hy _⟩
  have h3 : ∀ l : ℕ, (flowModule q g Ψ ρ 0).act (m - l) ((cosetClass p q Ψ).comp φ
      (shiftCoeff (R := K) (-(k * Ψ) • W1Inf.J ε₁ ε₂ ψ) l x)).1 ((flowComplex q g Ψ ρ).cls ∅ 0 ⟨y.1, hy⟩) =
        (flowComplex q g Ψ ρ).cls ∅ 0 (w l) := fun l => by rw [h2, flowModule_act_hookClass]
  rw [h2, flowModule_act_hookClass, flowCohomologyAddEquiv_cls, flowCohomologyAddEquiv_cls, finiteSum_congr h3,
    finiteSum_eq_sum_range (N := A) fun l hl => ?_, ← map_sum]
  · refine congrArg ((flowComplex q g Ψ ρ).cls ∅ 0) (Subtype.ext ?_)
    refine (complexFlowAct_add q g Ψ ρ k m (φ x).1 y.1).trans ?_
    refine (negFlow_const_act_hom q h0 h1 φ hJ _ k m x y.1).trans ?_
    let S := (((complexFlowAct q g Ψ ρ).comap (toComplex p q Ψ)).comap ((hookCoset p q Ψ).valHom.comp φ)).toVertexModule
    exact (VertexModule.shift_act_eq_sum hc hz hn hA m y.1).trans
      (map_sum ((flowComplex q g Ψ ρ).cocycles ∅ 0).subtype w _).symm
  · rw [show w l = 0 from Subtype.ext ?_, map_zero]
    change (complexFlowAct q g Ψ ρ).act (m - l) (toComplex p q Ψ (φ _).1) y.1 = 0
    rw [hA l hl, map_zero]
    change (complexFlowAct q g Ψ ρ).act (m - l) (toComplex p q Ψ 0) y.1 = 0
    rw [map_zero, map_zero, LinearMap.zero_apply]

/-- **The action of `W_{1+∞}` on the cohomologies for flows that differ by a constant.** Let `Ψ ≠ 0, 1`, and let
`W_{1+∞}` act on the cohomologies through a homomorphism `φ` to the coset that maps `J` to the field `J` of the coset.
Then the isomorphism `flowLineCohomologyAddEquiv` is an isomorphism of modules from the cohomology for the flow `g + k`
and the representation `μ` to the cohomology for the flow `g` and the representation `μ ⊗ (k · str)`, where the action
on the second module is shifted by the current `-kΨJ` (`shiftModule`). This is the shift `ψ(u) ↦ ψ(u + kΨ)` of the
spectral parameter of the affine Yangian. For the parameters `(ε₁, ε₂, ε₃) = (1, -Ψ, Ψ-1)` it is `ψ(u) ↦ ψ(u - kε₂)`. -/
theorem isHom_flowLineCohomologyAddEquiv (μ : GlRep K p J') (k : ℕ) (i : ℤ) :
    letI := flowLineCohomologyAct (fun j => g j + k) ρ μ ((hookCosetHom p q Ψ Set.univ).comp φ) i
    letI := (letI := flowLineCohomologyAct g ρ (μ.addStr k) ((hookCosetHom p q Ψ Set.univ).comp φ) i
      shiftModule ε₁ ε₂ ψ (flowLineCohomology q g Ψ ρ (μ.addStr k) i) (-(k * Ψ)))
    VertexModule.IsHom K (W1Inf K ε₁ ε₂ ψ) (flowLineCohomologyAddEquiv q g Ψ ρ μ k i).toLinearMap :=
  isHom_gaugeModuleShiftEquiv μ (isCurrentShift_flowCohomologyAddEquiv q g Ψ ρ k)
    (ModuleShift.isCurrent_smul (-(k * Ψ)) (isCurrent_J ε₁ ε₂ ψ))
    (ModuleShift.prod_zero_smul (-(k * Ψ)) (current_zero ε₁ ε₂ ψ))
    (ModuleShift.exists_isKilledByModes_smul (-(k * Ψ)) (exists_isNil ε₁ ε₂ (ψ := ψ))) ((cosetClass p q Ψ).comp φ)
    (fun m x c => flowCohomologyAddEquiv_act_hom q g ρ h0 h1 φ hJ k m x c) i

end Lines

/-- **The action through the corner algebra, for irrational `Ψ`.** This is the statement of
`isHom_flowLineCohomologyAddEquiv` for a homomorphism `φ` from `W_{1+∞}` to the corner algebra `hookBRSTH0 p q Ψ` that
maps `J` to the field `J` of the corner algebra. For irrational `Ψ` the corner algebra is isomorphic to the coset, so
every such homomorphism comes from a homomorphism to the coset. -/
theorem isHom_flowLineCohomologyAddEquiv_corner {Ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) {ε₁ ε₂ ψ : K}
    {φ : VertexAlgHom K (W1Inf K ε₁ ε₂ ψ) (hookBRSTH0 p q Ψ)}
    (hφ : φ (W1Inf.J ε₁ ε₂ ψ) = hookBRSTField p q (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 0)
    (μ : GlRep K p J') (k : ℕ) (i : ℤ) :
    letI := flowLineCohomologyAct (fun j => g j + k) ρ μ φ i
    letI := (letI := flowLineCohomologyAct g ρ (μ.addStr k) φ i
      shiftModule ε₁ ε₂ ψ (flowLineCohomology q g Ψ ρ (μ.addStr k) i) (-(k * Ψ)))
    VertexModule.IsHom K (W1Inf K ε₁ ε₂ ψ) (flowLineCohomologyAddEquiv q g Ψ ρ μ k i).toLinearMap := by
  let e := hookCosetEquiv p q hΨ
  have h1 : φ = (hookCosetHom p q Ψ Set.univ).comp (e.symm.hom.comp φ) :=
    VertexAlgHom.ext fun a => (e.apply_symm_apply (φ a)).symm
  have h2 : (e.symm.hom.comp φ (W1Inf.J ε₁ ε₂ ψ)).1 = hookField p q Ψ 0 := by
    change (e.symm (φ (W1Inf.J ε₁ ε₂ ψ))).1 = _
    rw [hφ]
    exact congrArg Subtype.val (e.symm_apply_apply _)
  have h3 := isHom_flowLineCohomologyAddEquiv q g ρ (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ)
    (e.symm.hom.comp φ) h2 μ k i
  rwa [← h1] at h3

end W1Infinity.BRST.Hook
