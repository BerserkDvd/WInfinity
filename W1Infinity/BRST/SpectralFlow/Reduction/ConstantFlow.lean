module

public import VertexAlgebraTools.Modules.SpectralFlowByCurrent
public import W1Infinity.BRST.SpectralFlow.Reduction.FlowSpaces
public import W1Infinity.Yangian.Automorphisms.SpectralShift

import W1Infinity.BRST.Hook.ColumnStress
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Flows that differ by a constant

Let `g` be a flow of the Drinfeld–Sokolov reduction, that is, a natural number `g(i)` for every row `i = 0, …, n-1` of
the Jordan block, and let `k` be a natural number. This file compares the reduction with the flow `g` and with the flow
`g + k`, which consists of the numbers `g(i) + k`. The numbers `g(i)` are arbitrary. In the statements on the field `J`
we assume `Ψ ≠ 0, 1`.

* `flowQ_add`, `closedFlow_add`, `flowLine_add`: **the BRST operator, the closed vectors and the line spaces are the
  same for the two flows.** The constraints `E_{i,i+1}(z) = -z^{g(i+1)-g(i)}` contain only the differences of the
  numbers.
* `negFlow_generatedBy`: **the flow of the affine algebra of `𝔭` is the spectral flow by the current** `∑_s f_s Ê_ss`,
  where `f_s = g(s)` for the rows of the block and `f_a = 0` for `a ∈ I`. By `flowAct_add` the flow `g + k` is the flow
  by the current `k ∑_i Ê_ii` of the flow `g`, where the sum runs over the rows of the block.
* `flowCosetAct_add`, `isHom_flowLine_add`: **the action of `W_{1+∞}` changes by a spectral shift.** Let `W_{1+∞}` act
  through a homomorphism to the coset that maps `J` to the field `J` of the coset. On the line space with the flow
  `g + k` it acts like on the line space with the flow `g`, shifted by the current `-kΨJ` (`shiftModule`). For the
  generating function of the Cartan elements of the affine Yangian this is the shift `ψ(u) ↦ ψ(u + kΨ)`. The proof does
  not use the parameters of `W_{1+∞}`, so they are arbitrary in these statements. If they are
  `(ε₁, ε₂, ε₃) = (1, -Ψ, Ψ-1)`, as in the theorems for `Y_{L,M,N}[Ψ]` with `N > M`, then the shift is
  `ψ(u) ↦ ψ(u - kε₂)`.
* `negFlow_const_act_innerCurr`: the zero modes of the currents of `𝔤𝔩(M|L)` change by the character `k · str`.

The line space `flowLine q g Ψ ρ σ` consists of the homomorphisms from a representation `σ` of `𝔤𝔩(M|L)` to the closed
vectors of the Weyl module of `ρ`. The corresponding statement for the BRST cohomology is in `ConstantFlowCohomology`.

*Proof of the statement on `W_{1+∞}`.* The field `J` of the coset is (`hookField_zero_eq` in `Hook.ColumnStress`)

    J = -(1/Ψ) ∑_i Ê_ii + 1/(Ψ(Ψ-1)) ∑_{a ∈ I} Ê_aa.

So

    k ∑_i Ê_ii = -kΨJ + k/(Ψ-1) ∑_{a ∈ I} Ê_aa.

The elements of the coset commute with the second term on the right side. So the nonnegative modes of the current
`k ∑_i Ê_ii` act on the coset like those of `-kΨJ`, and `VertexAlgebraTools.Modules.SpectralFlowByCurrent` gives the
result. The currents `Ê_ia` and `Ê_ai` have the charges `k` and `-k`, so in the affine algebra of `𝔭` the flow is not a
shift by a current with a vanishing zero mode. The elements of the coset have the charge zero.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools VertexSuperAlgebra LinearOPE GeneratingFunctions W1Infinity.W1Inf

variable {K : Type*} [Field K] [Algebra ℚ K] {I J J' : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  (q : Fin n) (g : Fin n → ℕ) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J)

/-! ### The current of the flow -/

/-- The zero mode of `∑_s f_s Ê_ss` multiplies `Ê_rs` by `f_r - f_s`. -/
private theorem prod_zero_diag (f : Row n I → K) (x : Neg I q) :
    prod (𝕜 := K) 0 (∑ s, f s • neg p q Ψ s s) (Voa.gen (negOPE p q Ψ) x) =
      (f x.1.1 - f x.1.2) • Voa.gen (negOPE p q Ψ) x := by
  obtain ⟨⟨r, s⟩, hx⟩ := x
  rw [← neg_eq_gen p q Ψ hx, map_sum, LinearMap.sum_apply]
  have h : ∀ t : Row n I, prod (𝕜 := K) 0 (f t • neg p q Ψ t t) (neg p q Ψ r s) =
      (if t = r then f t • neg p q Ψ t s else 0) - if s = t then f t • neg p q Ψ r t else 0 := fun t => by
    rw [map_smul, LinearMap.smul_apply, neg_zero p q Ψ (x := (t, t)) (y := (r, s)) (sub_self _).le hx,
      Parity.add_self, Parity.koszulSign_even_left, one_smul, smul_sub, smul_ite, smul_ite, smul_zero]
  rw [Finset.sum_congr rfl fun t _ => h t, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq,
    ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _), sub_smul]

variable (p) in
/-- **The flow of the affine algebra of `𝔭` is the spectral flow by the current** `∑_s f_s Ê_ss`, where `f_s` is the
flow of the row `s` (`rowFlow`). -/
theorem negFlow_generatedBy :
    (negFlow p q g Ψ).GeneratedBy (∑ s : Row n I, (rowFlow I g s : K) • neg p q Ψ s s) where
  par := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h := neg_homog p q Ψ s s
    rw [Parity.add_self] at h
    rw [map_smul, h]
  zero x := by
    rw [prod_zero_diag]
    exact congrArg (· • _) (Int.cast_sub _ _).symm
  one x := by
    have h : ∀ s : Row n I, prod (𝕜 := K) 1 ((rowFlow I g s : K) • neg p q Ψ s s) (Voa.gen (negOPE p q Ψ) x) =
        ((rowFlow I g s : K) * columnForm p q Ψ x.1 (s, s)) • vac (𝕜 := K) := fun s => by
      have h1 := (negOPE_isLie p q Ψ).double_symm x ⟨(s, s), (sub_self _).le⟩
      rw [LinearOPE.sg, show (negOPE p q Ψ).par ⟨(s, s), (sub_self _).le⟩ = Parity.even from Parity.add_self _,
        Parity.koszulSign_even_right, one_mul] at h1
      rw [map_smul, LinearMap.smul_apply, neg_eq_gen p q Ψ (z := (s, s)) (sub_self _).le,
        (gen_hasOPE (negOPE p q Ψ)).one, h1, smul_smul]
      rfl
    rw [map_sum, LinearMap.sum_apply, Finset.sum_congr rfl fun s _ => h s, ← Finset.sum_smul]
    refine congrArg (· • _) ?_
    change _ = if x.1.1 = x.1.2 then _ else _
    split_ifs with hx
    · rfl
    · refine Finset.sum_eq_zero fun s _ => ?_
      rw [columnForm, form_diag_eq_zero hx, ite_self, mul_zero]
  ge_two x m hm := by
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [map_smul, LinearMap.smul_apply, neg_eq_gen p q Ψ (z := (s, s)) (sub_self _).le,
      (gen_hasOPE (negOPE p q Ψ)).ge_two _ _ _ hm, smul_zero]

/-! ### Sums of flows -/

section Sums

variable {M : Type*} [AddCommGroup M] [Module K M] (S : VertexSuperModule K (NegAlgebra p q Ψ) M)

omit [Fintype I] [DecidableEq I] in
/-- The flow of the rows is additive. -/
private theorem rowFlow_add (g' : Fin n → ℕ) (r : Row n I) :
    rowFlow I (fun i => g i + g' i) r = rowFlow I g r + rowFlow I g' r := by
  rcases r with i | a
  · exact Nat.cast_add _ _
  · rfl

/-- **Flows can be added**: the flow by `g + g'` of a module over the affine algebra of `𝔭` is the flow by `g'` of the
flow by `g`. -/
theorem negFlow_module_add (g' : Fin n → ℕ) :
    (negFlow p q (fun i => g i + g' i) Ψ).module S = (negFlow p q g' Ψ).module ((negFlow p q g Ψ).module S) := by
  refine VertexSuperModule.ext_of_gen fun x m v => ?_
  have h1 : (negFlow p q (fun i => g i + g' i) Ψ).charge x =
      (negFlow p q g' Ψ).charge x + (negFlow p q g Ψ).charge x := by
    change rowFlow I _ _ - rowFlow I _ _ = rowFlow I g' _ - rowFlow I g' _ + (rowFlow I g _ - rowFlow I g _)
    rw [rowFlow_add, rowFlow_add]
    ring
  have h2 : (negFlow p q (fun i => g i + g' i) Ψ).const x = (negFlow p q g Ψ).const x + (negFlow p q g' Ψ).const x := by
    change (if _ then _ else _) = (if _ then _ else _) + if _ then _ else _
    split_ifs
    · rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by rw [rowFlow_add, Int.cast_add, add_mul]
    · rw [add_zero]
  rw [LinearOPE.SpectralFlow.module_gen, LinearOPE.SpectralFlow.module_gen, LinearOPE.SpectralFlow.module_gen, h1, h2,
    ← add_assoc m, add_assoc (S.act _ _ _)]
  refine congrArg₂ (· + ·) rfl ?_
  -- a generator with a constant has the charge zero
  by_cases hx : x.1.1 = x.1.2
  · have h3 : (negFlow p q g' Ψ).charge x = 0 := by
      change rowFlow I g' _ - rowFlow I g' _ = 0
      rw [hx, sub_self]
    rw [h3, add_zero]
    split_ifs
    · rw [add_smul]
    · rw [add_zero]
  · have h3 : (negFlow p q g Ψ).const x = 0 := ite_eq_right hx
    rw [h3, zero_add, zero_smul, ite_self, zero_add]

/-- **Flows can be added**, for the affine algebra of `𝔭` with the letters of `ρ`: the action with the flow `g + g'` is
the flow by `g'` of the action with the flow `g`. -/
theorem flowAct_add (g' : Fin n → ℕ) :
    flowAct q (fun i => g i + g' i) Ψ ρ = (negFlow p q g' Ψ).module (flowAct q g Ψ ρ) :=
  negFlow_module_add q g Ψ (VertexSuperModule.ofHom (negIncl q Ψ ρ)) g'

/-- **The currents of `𝔤𝔩(M|L)` in the flow by the constant `k`**: the zero mode of `Ê_ab` changes by the number
`k str(E_ab)`, and the other modes do not change. -/
theorem negFlow_const_act_innerCurr (k : ℕ) (x : I × I) (m : ℤ) (v : M) :
    ((negFlow p q (fun _ => k) Ψ).module S).act m (innerCurr p q Ψ x) v = S.act m (innerCurr p q Ψ x) v +
      if m = 0 ∧ x.1 = x.2 then ((k : K) * sgn K (p x.1)) • v else 0 := by
  obtain ⟨a, b⟩ := x
  rw [innerCurr, neg_eq_gen p q Ψ (z := (.inr a, .inr b)) (sub_self _).le, LinearOPE.SpectralFlow.module_gen]
  refine congrArg₂ (· + ·) ?_ ?_
  · change S.act (m + (0 - 0)) _ v = _
    rw [sub_zero, add_zero]
  · rw [ite_and]
    refine if_congr Iff.rfl ?_ rfl
    by_cases h : a = b
    · subst h
      rw [ite_eq_left rfl]
      refine congrArg (· • v) ((negFlow_const_eq_rowConst p q (fun _ => k) Ψ (.inr a)).trans ?_)
      change sgn K (p a) * (_ * ((0 : ℤ) : K) + (k : K)) = _
      rw [Int.cast_zero, mul_zero, zero_add, mul_comm]
    · rw [ite_eq_right h]
      exact (congrArg (· • v) (ite_eq_right fun h' => h (Sum.inr_injective h'))).trans (zero_smul K v)

end Sums

/-! ### The reduction -/

/-- **The BRST operator of the reduction with a flow depends only on the differences of the numbers `g(i)`.** -/
theorem flowQ_add (k : ℕ) : flowQ q (fun i => g i + k) Ψ ρ = flowQ q g Ψ ρ := by
  rw [flowQ, flowQ, flowCharacterQ, flowCharacterQ]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨⟨r | r, s | s⟩, ha⟩ := a
  · have h : ghostShift (fun i => g i + k) (⟨(.inl r, .inl s), ha⟩ : Pos I q) =
        ghostShift g ⟨(.inl r, .inl s), ha⟩ := by
      change (((g s + k : ℕ) : ℤ) - ((g r + k : ℕ) : ℤ)) = ((g s : ℕ) : ℤ) - ((g r : ℕ) : ℤ)
      push_cast
      ring
    rw [h]
  all_goals
    change (0 : K) • _ = (0 : K) • _
    rw [zero_smul, zero_smul]

/-- **The closed vectors do not change** if a constant is added to the flow. -/
theorem closedFlow_add (k : ℕ) : closedFlow q (fun i => g i + k) Ψ ρ = closedFlow q g Ψ ρ := by
  rw [closedFlow, closedFlow, flowQ_add]

/-- **The line spaces do not change** if a constant is added to the flow. Only the action of the coset on these spaces
changes (`isHom_flowLine_add`). -/
theorem flowLine_add (k : ℕ) (σ : GlRep K p J') : flowLine q (fun i => g i + k) Ψ ρ σ = flowLine q g Ψ ρ σ := by
  rw [flowLine, flowLine, closedFlow_add]

/-! ### The action of `W_{1+∞}` -/

section Action

variable {Ψ} {ε₁ ε₂ ψ : K} (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1) (φ : VertexAlgHom K (W1Inf K ε₁ ε₂ ψ) (hookCoset p q Ψ).carrier)
  (hJ : (φ (W1Inf.J ε₁ ε₂ ψ)).1 = hookField p q Ψ 0)

include h0 h1 hJ

/-- The nonnegative modes of the current `k ∑_i Ê_ii` act on the image of `W_{1+∞}` in the coset like the modes of
`-kΨJ`, because the difference of the two currents is a multiple of the current `∑_{a ∈ I} Ê_aa` of `𝔤𝔩(M|L)`. -/
private theorem prod_flowCurrent_hom (k i : ℕ) (x : W1Inf K ε₁ ε₂ ψ) :
    prod (𝕜 := K) (i : ℤ) (∑ s : Row n I, (rowFlow I (fun _ : Fin n => k) s : K) • neg p q Ψ s s)
      ((hookCoset p q Ψ).valHom (φ x)) =
        (hookCoset p q Ψ).valHom (φ (prod (𝕜 := K) (i : ℤ) (-(k * Ψ) • W1Inf.J ε₁ ε₂ ψ) x)) := by
  -- the currents of `𝔤𝔩(M|L)` commute with the coset
  have h2 : prod (𝕜 := K) (i : ℤ) (∑ a, innerCurr p q Ψ (a, a)) ((hookCoset p q Ψ).valHom (φ x)) = 0 := by
    rw [map_sum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun a _ => mem_commutant.mp (φ x).2.2 (a, a) i
  have h3 : ∑ s : Row n I, (rowFlow I (fun _ : Fin n => k) s : K) • neg p q Ψ s s =
      (k : K) • ∑ i : Fin n, neg p q Ψ (.inl i) (.inl i) := by
    rw [Fintype.sum_sum_type, Finset.smul_sum, add_eq_left.mpr (Finset.sum_eq_zero fun a _ => ?_)]
    · exact Finset.sum_congr rfl fun i _ => congrArg (· • _) (Int.cast_natCast k)
    · exact (congrArg (· • _) Int.cast_zero).trans (zero_smul K _)
  rw [VertexAlgHom.map_prod, VertexAlgHom.map_prod, map_smul, map_smul]
  change _ = prod (𝕜 := K) (i : ℤ) (-(k * Ψ) • (φ (W1Inf.J ε₁ ε₂ ψ)).1) _
  rw [hJ, hookField_zero_eq p q h0 h1, h3]
  simp only [smul_add, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h2, smul_zero, add_zero, smul_smul]
  congr 1
  field_simp

/-- **The flow by a constant and the shift by the current `-kΨJ`**, for an arbitrary module over the affine algebra of
`𝔭` and `Ψ ≠ 0, 1`. Let `φ` be a homomorphism from `W_{1+∞}` to the coset that maps `J` to the field `J` of the coset.
In the flow of the module by the constant `k` the element `x` of `W_{1+∞}` acts by the modes of the shifted module. The
parameters `ε₁`, `ε₂`, `ψ` of `W_{1+∞}` are arbitrary. -/
theorem negFlow_const_act_hom {M : Type*} [AddCommGroup M] [Module K M] (S : VertexSuperModule K (NegAlgebra p q Ψ) M)
    (k : ℕ) (m : ℤ) (x : W1Inf K ε₁ ε₂ ψ) (v : M) : ((negFlow p q (fun _ => k) Ψ).module S).act m (φ x).1 v =
      (letI := (S.comap ((hookCoset p q Ψ).valHom.comp φ)).toVertexModule;
        shiftModule ε₁ ε₂ ψ M (-(k * Ψ))).act m x v :=
  (negFlow_generatedBy p q (fun _ => k) Ψ).module_act_hom S
    (ModuleShift.isCurrent_smul (-(k * Ψ)) (isCurrent_J ε₁ ε₂ ψ))
    (ModuleShift.prod_zero_smul (-(k * Ψ)) (current_zero ε₁ ε₂ ψ)) ((hookCoset p q Ψ).valHom.comp φ)
    (prod_flowCurrent_hom q h0 h1 φ hJ k)
    (ModuleShift.exists_isKilledByModes_smul (-(k * Ψ)) (exists_isNil ε₁ ε₂ (ψ := ψ))) m x v

/-- **Flows that differ by a constant, on the affine algebra of `𝔭` with letters.** Let `Ψ ≠ 0, 1`, and let `W_{1+∞}`
act through a homomorphism `φ` to the coset that maps `J` to the field `J` of the coset. The action for the flow `g + k`
is the action for the flow `g`, shifted by the current `-kΨJ`. -/
theorem flowCosetAct_add (k : ℕ) (m : ℤ) (x : W1Inf K ε₁ ε₂ ψ) (v : NegExt q Ψ ρ) :
    (flowCosetAct q (fun i => g i + k) ρ φ).act m x v =
      (letI := flowCosetAct q g ρ φ; shiftModule ε₁ ε₂ ψ (NegExt q Ψ ρ) (-(k * Ψ))).act m x v := by
  have h2 := negFlow_const_act_hom q h0 h1 φ hJ (flowAct q g Ψ ρ) k m x v
  rw [← flowAct_add] at h2
  exact h2

/-- **Flows that differ by a constant, on the line spaces.** Let `g(i)` and `k` be arbitrary natural numbers, let
`Ψ ≠ 0, 1`, let the basis of `σ` be finite, and let `W_{1+∞}` act on the line spaces with a flow through a homomorphism
`φ` to the coset that maps `J` to the field `J` of the coset. The line spaces for the flows `g + k` and `g` are the same
space, and the action for the flow `g + k` is the action for the flow `g`, shifted by the current `-kΨJ`. This is the
shift `ψ(u) ↦ ψ(u + kΨ)` of the spectral parameter of the affine Yangian. For the parameters `(1, -Ψ, Ψ-1)` of `W_{1+∞}`
it is `ψ(u) ↦ ψ(u - kε₂)`. -/
theorem isHom_flowLine_add (k : ℕ) (σ : GlRep K p J') [Finite J'] :
    letI := flowLineAct q (fun i => g i + k) ρ φ σ
    letI := (letI := flowLineAct q g ρ φ σ; shiftModule ε₁ ε₂ ψ (flowLine q g Ψ ρ σ) (-(k * Ψ)))
    VertexModule.IsHom K (W1Inf K ε₁ ε₂ ψ) (LinearEquiv.ofEq _ _ (flowLine_add q g Ψ ρ k σ)).toLinearMap := by
  intro m x Φ
  refine Subtype.ext (funext fun j => (flowCosetAct_add q g ρ h0 h1 φ hJ k m x (Φ.1 j)).trans ?_)
  -- the components of the shifted action
  let S := flowLineAct q g ρ φ σ
  have hc := ModuleShift.isCurrent_smul (-(k * Ψ)) (isCurrent_J ε₁ ε₂ ψ)
  have hz := ModuleShift.prod_zero_smul (-(k * Ψ)) (current_zero ε₁ ε₂ ψ)
  have hn := ModuleShift.exists_isKilledByModes_smul (-(k * Ψ)) (exists_isNil ε₁ ε₂ (ψ := ψ))
  let ev : flowLine q g Ψ ρ σ →ₗ[K] NegExt q Ψ ρ := LinearMap.proj j ∘ₗ Submodule.subtype _
  exact (map_finiteSum ev (ModuleShift.exists_act_shiftCoeff hc hz hn x m
    (LinearEquiv.ofEq _ _ (flowLine_add q g Ψ ρ k σ) Φ))).symm

end Action

end W1Infinity.BRST.Hook
