module

public import VertexAlgebraTools.GeneralLinear.IntegrableModules
public import W1Infinity.BRST.SpectralFlow.Reduction.FlowShape
public import W1Infinity.BRST.SpectralFlow.Twist.ClosedFree
public import W1Infinity.BRST.SpectralFlow.Twist.TwistModules

/-!
# The energy and the charge on the modules with the twist

The integrability of `T(A)` (`ModuleIntegrable.ofOperators`) uses two operators: the energy `E` and the charge `C`.

* `flowEnergy`: on `A = flowCohomology q g Ψ ρ 0` the energy is the operator `flowLineEnergy` of the closed vectors,
  transported along the isomorphism `v ↦ [v]` (for every flow with `IsFlowShape`).
* `flowEnergy_act_reductionCurr`, `flowEnergy_act_reductionRoot`: in the module with the flow `[E, X₍ₘ₎] = -m X₍ₘ₎`
  for the currents of `𝔤𝔩(M|L)`, and `[E, Ê_{u,r₀}₍ₖ₎] = -k Ê_{u,r₀}₍ₖ₎` for the roots (`q = 0`). For the flowed mode
  `k = g 0 - m` this is `[E, e] = (m - g 0) e` for the unflowed mode `e = Ê_{u,r₀}(-m)`.
* `act_reductionCurr_closedFlowClass`: if a closed vector `v` is an eigenvector of the zero mode of `Ê_aa`, then its
  class `[v]` is an eigenvector of the zero mode of `E_aa`, and the eigenvalue increases by the constant
  `(-1)^{|a|} g q` of the flow.
* `twistEnergy`: **the energy `E_T` on `T(A)`**, the extension of `flowEnergy` along the tower (`towerOp`).
  `twistCharge`: **the charge `C_T`**, the zero mode of `J = ∑_{a ∈ I} E_aa` on `T(A)`; it is a mode, so nothing is
  transported. `charge_mul_twistDatum`, `twistCharge_eq_towerOp`: `[C, e] = e` for the operator `e` of every twist
  datum, and `C_T` is the extension of the charge of `A` along the tower.
* `twistEnergy_act_reductionCurr`, `twistCharge_act_reductionCurr`: `[E_T, X₍ₘ₎] = -m X₍ₘ₎` and `[C_T, X₍ₘ₎] = 0` on
  `T(A)`, the inputs `hD` and `hC` of `ModuleIntegrable.ofOperators`.
* `iSup_jointEigen_flowEnergy`, `iSup_jointEigen_twistEnergy`: **`A` and `T(A)` are spanned by joint eigenvectors of
  the energy and the charge** with integral eigenvalues, for every `Ψ`.
* `iSup_moduleWtSpace_twistFlowModule`: **`T(A)` is spanned by weight vectors of the zero modes of the currents
  `E_ii`** with integral weights, for every `Ψ` and every flow.
* `prod_hat_hookCurr`, `prod_hat_c`, `prod_hat_b`: in the complex the zero mode of the hatted current `Ê_aa`, the
  image of the current `E_aa` of `𝔤𝔩(M|L)` (`toComplex_innerCurr_diag`), multiplies the currents and the ghosts by
  integers.
* `Twisting.iSup_jointEigen_towerOp`, `Twisting.iSup_iInf_eigenspace_twistTower`: the general statements for a tower
  of twists. If `X` is spanned by joint eigenvectors with integral eigenvalues, and the operators of the twist data
  change the eigenvalues by integers, then so is the tower.
* `twistLineWeight`: **the elements of the line weight `w`** of the line space with the twist: the homomorphisms all of
  whose components are eigenvectors of `E_T` for the eigenvalue `w`. `iSup_twistLineWeight`: **the line space with the
  twist is the sum of its line weights**, if the bases of `ρ` and `σ` are finite.
* `twistShift`: the number `c₀' = (M - L) α(α - 1)/2` in the formula `L₀ = h_Λ + w - w_Λ - c₀'` on the line weight
  `w` (`modeL_zero_twistLineWeight`). It is the shift between the line weights and the weights of the two-sided table
  (`biMaps`): for irrational `Ψ` the line weight `w` is isomorphic to the equivariant maps of the
  weight `w - c₀'` of the table (`nonempty_twistLineWeight_equiv_biMaps`).

*Proofs.* The relations on `A` are those of `flowLineEnergy` on the closed vectors (`flowLineEnergy_prod`,
`flowAct_innerCurr`, `flowAct_neg`). On `T(A)` they follow from `towerOp_comm_act`.

The joint eigenvectors on `A`, for a flow with `IsFlowShape`: the words in the creation operators span the Weyl module
of `𝔭`, and they are joint eigenvectors of `flowLineEnergy` and of the zero modes of the currents `Ê_aa`, `a ∈ I`, with
integral eigenvalues (`flowLineEnergy_word`, `prod_neg_word`). The closed vectors form a subspace that is stable under
these operators, so it is the sum of its intersections with the joint eigenspaces (`le_iSup_inf`). The map `v ↦ [v]`
is surjective. It maps an eigenvector of `flowLineEnergy` to an eigenvector of `E` with the same eigenvalue, and an
eigenvector of the zero mode of `Ê_aa` to an eigenvector of the zero mode of `E_aa` with the eigenvalue shifted by the
integer `(-1)^{|a|} g q` (`act_reductionCurr_closedFlowClass`). The charge is the sum of the zero modes of the `E_aa`.

The weights on `A` for an arbitrary flow, where closed representatives need not exist: the zero mode of `E_aa` maps
the class of a cocycle `x` of the complex `V^Ψ_ρ ⊗ ghosts` to the class of `Ê_aa(0) x`, with the zero mode for the
module with the flow. This zero mode is a derivation, because `Ê_aa` is even. It multiplies the currents `E_x`, the
ghosts `c^d` and `b_d` by the integers `w_a(x)`, `-w_a(d)` and `w_a(d)`, where `w_a(x)` is the weight of the matrix
unit `x` for the row `a`, and the letter `m_j` by its weight for the row `a` plus `(-1)^{|a|} g q`
(`toComplexExt_flowAct`). The modes of the generators for the module with the flow are their modes in the complex,
shifted, plus multiples of the identity. So the complex is spanned by joint eigenvectors with integral eigenvalues, and
so are the cocycles, which are stable under these zero modes.

The joint eigenvectors on `T(A)`: every vector of a twisted module is a class `[v/e^K]`, and `[v/e^K]` is a joint
eigenvector if `v` is one, because `[D, e] = k e` with an integer `k` for each of the operators
(`iSup_jointEigen_twAct`, `iSup_iInf_eigenspace_twAct`); this is applied step by step along the tower. For the
operator `e = Ê_{u,r₀}(-m)` of a twist datum the integers are `-(g 0 - m)` for the energy
(`flowEnergy_mul_twistDatum`), `1` for the charge (`charge_mul_twistDatum`), and `δ_iu` for the zero mode of `E_ii`
(`prod_reductionCurr_root`). The line weights: `E_T` maps homomorphisms from `σ` to homomorphisms, because
`[E_T, X₍ₘ₎] = -m X₍ₘ₎`, and the components of a homomorphism are sums of eigenvectors of `E_T`
(`le_iSup_eigenfamilies`).
-/

@[expose] public section

noncomputable section

universe u

/-! ### Joint eigenvectors along a tower of twists -/

namespace W1Infinity.BRST.Twisting

open VertexAlgebraTools ModeLocalization VertexSuperAlgebra

variable {K : Type*} [Field K] [Algebra ℚ K] {V : Type*} [AddCommGroup V] [Module K V] [VertexSuperAlgebra K V]

/-- **Joint eigenvectors along a tower.** Let `X` be spanned by joint eigenvectors of two operators `D` and `C` with
integral eigenvalues, and let `[D, e_d] = c_d e_d` and `[C, e_d] = c'_d e_d` with integers `c_d`, `c'_d` for every
datum `d` of the list. Then the tower is spanned by joint eigenvectors of the extensions of `D` and `C`, with integral
eigenvalues. -/
theorem iSup_jointEigen_towerOp : ∀ (Ds : List (TwistDatum K V)) (X : BundledSignedModule K V)
    (D C : Module.End K X.carrier) (c c' : TwistDatum K V → K)
    (hD : ∀ d ∈ Ds, D * X.mod.act d.P d.u = X.mod.act d.P d.u * D + c d • X.mod.act d.P d.u)
    (hC : ∀ d ∈ Ds, C * X.mod.act d.P d.u = X.mod.act d.P d.u * C + c' d • X.mod.act d.P d.u),
    (∀ d ∈ Ds, ∃ k l : ℤ, c d = k ∧ c' d = l) → ⨆ d : ℤ, ⨆ e : ℤ, jointEigen D C d e = ⊤ →
      ⨆ d : ℤ, ⨆ e : ℤ, jointEigen (towerOp Ds X D c hD) (towerOp Ds X C c' hC) d e = ⊤
  | [], _, _, _, _, _, _, _, _, h => h
  | d :: Ds, X, D, C, c, c', hD, hC, hint, h => by
    obtain ⟨k, l, hk, hl⟩ := hint d List.mem_cons_self
    have hD' := hD d List.mem_cons_self
    have hC' := hC d List.mem_cons_self
    rw [hk] at hD'
    rw [hl] at hC'
    -- the first step of the tower, then the rest of the tower
    exact iSup_jointEigen_towerOp Ds (twistStep d X) _ _ c c' _ _
      (fun d' hd' => hint d' (List.mem_cons_of_mem _ hd')) (iSup_jointEigen_twAct hD' hC' h)

/-- **Weights along a tower.** Let the zero modes of a family of vectors `a_i` be simultaneously diagonalizable on `X`
with integral eigenvalues, and let `[a_i₍₀₎, e_d] = k e_d` with an integer `k` for every `i` and every datum `d` of the
list. Then the zero modes are simultaneously diagonalizable on the tower, with integral eigenvalues. -/
theorem iSup_iInf_eigenspace_twistTower {ι : Type*} (a : ι → V) : ∀ (Ds : List (TwistDatum K V))
    (X : BundledSignedModule K V), (∀ d ∈ Ds, ∀ i, ∃ k : ℤ, X.mod.act 0 (a i) * X.mod.act d.P d.u =
      X.mod.act d.P d.u * X.mod.act 0 (a i) + (k : K) • X.mod.act d.P d.u) →
    ⨆ l : ι → ℤ, ⨅ i, Module.End.eigenspace (X.mod.act 0 (a i)) (l i : K) = ⊤ →
      ⨆ l : ι → ℤ, ⨅ i, Module.End.eigenspace ((twistTower Ds X).mod.act 0 (a i)) (l i : K) = ⊤
  | [], _, _, h => h
  | d :: Ds, X, hk, h => by
    choose k hk0 using hk d List.mem_cons_self
    -- the zero modes of the first step are the extensions of the zero modes of `X`
    have e : ∀ i, (twistStep d X).mod.act 0 (a i) =
        twAct (X.mod.act d.P d.u) ⟨X.mod.act 0 (a i), mem_adNil_of_comm_smul (hk0 i)⟩ := fun i =>
      twistModule_act X.mod d.even d.P d.nil 0 (a i)
    refine iSup_iInf_eigenspace_twistTower a Ds (twistStep d X) (fun d' hd' i => ?_) ?_
    · obtain ⟨k', hk'⟩ := hk d' (List.mem_cons_of_mem _ hd') i
      exact ⟨k', by rw [e i]; exact twAct_comm_act X.mod d.even d.P d.nil _ hk'⟩
    · simp only [e]
      exact iSup_iInf_eigenspace_twAct hk0 h

end W1Infinity.BRST.Twisting

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools VertexSuperAlgebra LinearOPE
open GeneralLinear (moduleWtSpace diagWt f_diag)
open ModeLocalization (TwistDatum towerOp)

/-! ### Joint eigenvectors on the closed vectors -/

section Closed

variable {K : Type*} [Field K] [Algebra ℚ K] {I J : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  (q : Fin n) (g : Fin n → ℕ) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J)

omit [Algebra ℚ K] in
/-- The sign of a parity is an integer. -/
private theorem exists_sgn_eq_intCast (x : Parity) : ∃ z : ℤ, sgn K x = (z : K) := by
  cases x
  · exact ⟨1, by rw [sgn_even, Int.cast_one]⟩
  · exact ⟨-1, by rw [sgn_odd, Int.cast_neg, Int.cast_one]⟩

/-- **The words are eigenvectors of the zero mode of `Ê_rr`**, with the sum of the weights of the letters for the row
`r`. -/
theorem prod_neg_word (r : Row n I) (l : List ((Neg I q ⊕ J) × ℤ)) :
    prod (𝕜 := K) 0 (negIncl q Ψ ρ (neg p q Ψ r r)) (Voa.word _ l) =
      (((l.map fun y => genRowWt K q ρ r y.1).sum : ℤ) : K) • Voa.word _ l := by
  induction l with
  | nil =>
    rw [Voa.word_nil, List.map_nil, List.sum_nil, Int.cast_zero, zero_smul, ← Voa.vac_eq, prod_vac_nonneg _ _ le_rfl]
  | cons y l ih =>
    rw [Voa.word_cons, prod_neg_op, ih, map_smul, ← add_smul, List.map_cons, List.sum_cons, Int.cast_add, add_comm]

/-- **The zero mode of `Ê_aa`, `a ∈ I`, preserves the closed vectors.** -/
theorem prod_neg_mem_closedFlow (a : I) {v : NegExt q Ψ ρ} (hv : v ∈ closedFlow q g Ψ ρ) :
    prod (𝕜 := K) 0 (negIncl q Ψ ρ (neg p q Ψ (.inr a) (.inr a))) v ∈ closedFlow q g Ψ ρ := by
  rw [negIncl_neg q Ψ ρ (sub_self _).le, Voa.prod_gen]
  exact op_curr_mem_closedFlow q Ψ ρ a a 0 hv

/-- The operators of the joint eigenvectors on the Weyl module of `𝔭`: `flowLineEnergy` for `none`, the zero mode of
`Ê_aa` for `some a`. -/
private def jointOp : Option I → Module.End K (NegExt q Ψ ρ) :=
  fun o => o.elim (flowLineEnergy q g Ψ ρ) fun a => prod (𝕜 := K) 0 (negIncl q Ψ ρ (neg p q Ψ (.inr a) (.inr a)))

/-- The eigenvalues of the joint eigenvectors: `d` for the energy, `l a` for the zero mode of `Ê_aa`. -/
private def jointVal (dl : ℤ × (I → ℤ)) : Option I → K := fun o => o.elim (dl.1 : K) fun a => (dl.2 a : K)

variable [Finite J] in
/-- **The closed vectors are sums of joint eigenvectors** of the energy of the line weight and of the zero modes of the
currents `Ê_aa`, `a ∈ I`, with integral eigenvalues. -/
private theorem closedFlow_le_iSup :
    closedFlow q g Ψ ρ ≤ ⨆ dl : ℤ × (I → ℤ), closedFlow q g Ψ ρ ⊓
      ⨅ o, Module.End.eigenspace (jointOp q g Ψ ρ o) (jointVal dl o) := by
  have : CharZero K := algebraRat.charZero K
  refine VertexAlgebraTools.le_iSup_inf (D := jointOp q g Ψ ρ) (μ := jointVal) ?_
    (fun dl x hx o => Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hx o)) ?_ ?_
  · -- the eigenvalues determine the pair
    intro dl dl' h
    exact Prod.ext (Int.cast_injective (congrFun h none)) (funext fun a => Int.cast_injective (congrFun h (some a)))
  · -- the words are joint eigenvectors, and they span
    rw [eq_top_iff, ← Voa.span_word, Submodule.span_le]
    rintro _ ⟨l, -, rfl⟩
    refine Submodule.mem_iSup_of_mem (wordDeg (flowLineDeg q g ρ) l,
      fun a => (l.map fun y => genRowWt K q ρ (.inr a) y.1).sum) ((Submodule.mem_iInf _).mpr fun o => ?_)
    rcases o with _ | a
    · exact Module.End.mem_eigenspace_iff.mpr (flowLineEnergy_word g l)
    · exact Module.End.mem_eigenspace_iff.mpr (prod_neg_word q Ψ ρ (.inr a) l)
  · rintro (_ | a) v hv
    · exact flowLineEnergy_mem_closedFlow hv
    · exact prod_neg_mem_closedFlow q g Ψ ρ a hv

omit [Fintype I] [DecidableEq I] [Algebra ℚ K] in
/-- **Sums of subspaces under a surjective map.** If a subspace `P` is the sum of its intersections with the subspaces
`S l`, and a surjective linear map `f` from `P` maps the vectors of `P ⊓ S l` into `T (φ l)`, then the target is the
sum of the subspaces `T k`. -/
private theorem iSup_eq_top_of_surjective {ι κ V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] {P : Submodule K V} {S : ι → Submodule K V} (hP : P ≤ ⨆ l, P ⊓ S l) {f : P →ₗ[K] W}
    (hf : Function.Surjective f) {T : κ → Submodule K W} (φ : ι → κ)
    (hT : ∀ l (v : P), (v : V) ∈ S l → f v ∈ T (φ l)) : ⨆ k, T k = ⊤ := by
  refine eq_top_iff.mpr fun w _ => ?_
  obtain ⟨v, rfl⟩ := hf w
  -- the summands of `v` lie in `P`, and their images in the subspaces `T k`
  obtain ⟨hv, h⟩ : ∃ hv : (v : V) ∈ P, f ⟨v, hv⟩ ∈ ⨆ k, T k := by
    refine Submodule.iSup_induction (fun l => P ⊓ S l) (motive := fun x => ∃ hx : x ∈ P, f ⟨x, hx⟩ ∈ ⨆ k, T k)
      (hP v.2) (fun l x hx => ⟨hx.1, Submodule.mem_iSup_of_mem (φ l) (hT l ⟨x, hx.1⟩ hx.2)⟩)
      ⟨P.zero_mem, by rw [show (⟨0, P.zero_mem⟩ : P) = 0 from rfl, map_zero]; exact zero_mem _⟩ ?_
    rintro x y ⟨hx, h1⟩ ⟨hy, h2⟩
    refine ⟨P.add_mem hx hy, ?_⟩
    rw [show (⟨x + y, P.add_mem hx hy⟩ : P) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl, map_add]
    exact add_mem h1 h2
  exact h

end Closed

/-! ### The weights of the currents `E_aa` on the reduction, for every flow -/

section Weights

variable {K : Type*} [Field K] [Algebra ℚ K] {I J : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  (q : Fin n) (g : Fin n → ℕ) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J)

variable (p) in
/-- The current `E_aa` of `𝔤𝔩(M|L)` in the affine algebra of `𝔭` is mapped to the hatted current `Ê_aa` of the
complex. -/
theorem toComplex_innerCurr_diag (a : I) : toComplex p q Ψ (innerCurr p q Ψ (a, a)) = hat p q Ψ (.inr a, .inr a) := by
  rw [show innerCurr p q Ψ (a, a) = _ from neg_eq_gen p q Ψ (z := (.inr a, .inr a)) (sub_self _).le, toComplex,
    HasOPE.lift_gen]

variable (p) in
/-- The hatted current `Ê_aa` is even. -/
theorem proj_hat_diag (a : I) :
    proj (𝕜 := K) Parity.even (hat p q Ψ (.inr a, .inr a)) = hat p q Ψ (.inr a, .inr a) := by
  have h := (hookData p q Ψ).hat_par (.inr a, .inr a)
  rwa [show (GeneralLinear.gl K (rowParity (n := n) p)).par (.inr a, .inr a) = Parity.even from
    Parity.add_self _] at h

variable (p) in
/-- **The zero mode of `Ê_aa` on the currents** of the complex: `E_x` is multiplied by the weight of `x` for the row
`a`. -/
theorem prod_hat_hookCurr (a : I) (x : Row n I × Row n I) :
    prod (𝕜 := K) 0 (hat p q Ψ (.inr a, .inr a)) (hookCurr p q Ψ x) =
      (diagWt (.inr a : Row n I) x : K) • hookCurr p q Ψ x := by
  -- the ghost part of `Ê_aa` commutes with the currents
  have h0 := (hookGhosts p q Ψ).matrixCurrent_eq_zero
    ((GeneralLinear.gl K (rowParity (n := n) p)).par (.inr a, .inr a))
    (DrinfeldSokolov.posMatrix (GeneralLinear.gl K (rowParity (n := n) p)) (deg q) (.inr a, .inr a))
    (fun d m => b_hookCurr p q Ψ d x m) (fun d m => c_hookCurr p q Ψ d x m) 0
  have h1 := ((hookData p q Ψ).Y).zero (.inr a, .inr a) x
  change prod (𝕜 := K) 0 (hookCurr p q Ψ (.inr a, .inr a) + _) (hookCurr p q Ψ x) = _
  rw [map_add, LinearMap.add_apply, show prod (𝕜 := K) 0 ((GeneralLinear.gl K (rowParity (n := n) p)).s
    (.inr a, .inr a) • ∑ i : Pos I q, ∑ j : Pos I q, (GeneralLinear.gl K (rowParity (n := n) p)).f (.inr a, .inr a)
      i.1 j.1 • (hookGhosts p q Ψ).E j i) (hookCurr p q Ψ x) = 0 from h0, add_zero]
  refine h1.trans ?_
  simp only [f_diag, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

variable (p) in
/-- **The zero mode of `Ê_aa` on the ghosts `c`**: `c^d` is multiplied by minus the weight of `d` for the row `a`. -/
theorem prod_hat_c (a : I) (d : Pos I q) :
    prod (𝕜 := K) 0 (hat p q Ψ (.inr a, .inr a)) ((hookGhosts p q Ψ).c d) =
      ((-diagWt (.inr a : Row n I) d.1 : ℤ) : K) • (hookGhosts p q Ψ).c d := by
  have h := (hookData p q Ψ).hat_c (.inr a, .inr a) d 0
  rw [Nat.cast_zero, ite_eq_left rfl] at h
  refine h.trans ?_
  rw [show (GeneralLinear.gl K (rowParity (n := n) p)).par (.inr a, .inr a) = Parity.even from
    Parity.add_self _, Parity.koszulSign_even_left, Finset.sum_eq_single d (fun i _ hi => by
      rw [f_diag, ite_eq_right fun h => hi (Subtype.ext h), zero_smul]) (by simp), f_diag, ite_eq_left rfl,
    neg_one_smul, Int.cast_neg, neg_smul]
  rfl

omit [Fintype I] [DecidableEq I] in
/-- Skew-symmetry of the zero mode, if the positive products vanish. -/
private theorem prod_zero_skew {W : Type*} [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W] {r t : Parity}
    {u v : W} (hu : proj (𝕜 := K) r u = u) (hv : proj (𝕜 := K) t v = v)
    (h : ∀ j : ℕ, 1 ≤ j → prod (𝕜 := K) (j : ℤ) u v = 0) :
    prod (𝕜 := K) 0 v u = -Parity.koszulSign K r t • prod (𝕜 := K) 0 u v := by
  rw [skew_symmetry (𝕜 := K) 0 hv hu, finiteSum_eq_single 0, Parity.koszulSign_comm K t r]
  · simp
  · intro j hj
    rw [show (0 : ℤ) + j = j from zero_add _, h j (Nat.one_le_iff_ne_zero.mpr hj), Function.iterate_fixed (map_zero _),
      smul_zero]

variable (p) in
/-- **The zero mode of `Ê_aa` on the ghosts `b`**: `b_d` is multiplied by the weight of `d` for the row `a`. -/
theorem prod_hat_b (a : I) (d : Pos I q) :
    prod (𝕜 := K) 0 (hat p q Ψ (.inr a, .inr a)) ((hookGhosts p q Ψ).b d) =
      (diagWt (.inr a : Row n I) d.1 : K) • (hookGhosts p q Ψ).b d := by
  have h := prod_zero_skew ((hookGhosts p q Ψ).b_par d) (proj_hat_diag p q Ψ a)
    (fun j hj => ((hookData p q Ψ).b_hat (.inr a, .inr a) d j).trans (ite_eq_right (by omega)))
  have h0 := (hookData p q Ψ).b_hat (.inr a, .inr a) d 0
  rw [Nat.cast_zero, ite_eq_left rfl] at h0
  refine h.trans ?_
  change -Parity.koszulSign K _ Parity.even • prod (𝕜 := K) 0 ((hookData p q Ψ).F.b d)
    ((hookData p q Ψ).hat (.inr a, .inr a)) = _
  rw [h0, Parity.koszulSign_even_right, neg_one_smul]
  -- `[E_d, E_aa] = -[E_aa, E_d]`, and `E_aa` is even
  have hs : ∀ l : Pos I q, (GeneralLinear.gl K (rowParity (n := n) p)).f d.1 (.inr a, .inr a) l.1 =
      -(if d = l then (diagWt (.inr a : Row n I) d.1 : K) else 0) := fun l => by
    rw [(GeneralLinear.gl K (rowParity (n := n) p)).skew, show (GeneralLinear.gl K
      (rowParity (n := n) p)).par (.inr a, .inr a) = Parity.even from Parity.add_self _,
      Parity.koszulSign_even_right, one_mul, f_diag]
    by_cases e : d = l
    · rw [ite_eq_left (congrArg Subtype.val e), ite_eq_left e]
    · rw [ite_eq_right fun h => e (Subtype.ext h), ite_eq_right e]
  simp only [hs, neg_smul, ite_smul, zero_smul, Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    neg_neg]
  rfl

/-- The sums of joint eigenvectors of the zero modes of the hatted currents `Ê_aa`, `a ∈ I`, for the module with the
flow, with integral eigenvalues. -/
private def flowWeights : Submodule K (ComplexExt q Ψ ρ) :=
  ⨆ l : I → ℤ, ⨅ a, Module.End.eigenspace ((complexFlowAct q g Ψ ρ).act 0 (hat p q Ψ (.inr a, .inr a))) (l a : K)

/-- The modes of a vector `u` of the complex on which the zero modes of the `Ê_aa` act by integers preserve the sums
of joint eigenvectors. -/
private theorem act_mem_flowWeights {u : HookComplex p q Ψ} (w : I → ℤ)
    (hu : ∀ a, prod (𝕜 := K) 0 (hat p q Ψ (.inr a, .inr a)) u = (w a : K) • u) (k : ℤ) {v : ComplexExt q Ψ ρ}
    (hv : v ∈ flowWeights q g Ψ ρ) : (complexFlowAct q g Ψ ρ).act k u v ∈ flowWeights q g Ψ ρ := by
  refine Submodule.iSup_induction _ (motive := fun v => (complexFlowAct q g Ψ ρ).act k u v ∈ flowWeights q g Ψ ρ) hv
    (fun l v hv => Submodule.mem_iSup_of_mem (l + w) ((Submodule.mem_iInf _).mpr fun a => ?_))
    (by rw [map_zero]; exact zero_mem _) fun x y hx hy => by rw [map_add]; exact add_mem hx hy
  -- the zero mode of the even vector `Ê_aa` is a derivation
  have h1 := Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hv a)
  refine Module.End.mem_eigenspace_iff.mpr ?_
  rw [(complexFlowAct q g Ψ ρ).even_zero_act (proj_hat_diag p q Ψ a), hu a, map_smul, LinearMap.smul_apply, h1,
    map_smul, ← add_smul, Pi.add_apply, Int.cast_add, add_comm]

/-- **The complex with letters is spanned by joint eigenvectors** of the zero modes of the hatted currents `Ê_aa`,
`a ∈ I`, for the module with the flow, with integral eigenvalues. -/
private theorem weyl_le_flowWeights : weyl (complexRep q Ψ ρ) ≤ flowWeights q g Ψ ρ := by
  choose s hs using fun a => exists_sgn_eq_intCast (K := K) (p a)
  refine weyl_le _ (fun j => ?_) fun x m v _ hv => ?_
  · -- the letters: the flow adds the constant `(-1)^{|a|} g q` to the weight
    refine Submodule.mem_iSup_of_mem (fun a => genRowWt K q ρ (.inr a) (.inr j) + g q * s a)
      ((Submodule.mem_iInf _).mpr fun a => Module.End.mem_eigenspace_iff.mpr ?_)
    have h1 := toComplexExt_flowAct q g Ψ ρ 0 (innerCurr p q Ψ (a, a)) (letterVec (negRep q Ψ ρ) j)
    have h2 : toComplexExt q Ψ ρ (letterVec (negRep q Ψ ρ) j) = letterVec (complexRep q Ψ ρ) j := by
      rw [← letterMap_single, ← letterMap_single, toComplexExt_letterMap]
    have h3 : prod (𝕜 := K) 0 ((hookExtCurrents q Ψ ρ).X (a, a)) (letterVec (negRep q Ψ ρ) j) =
        (genRowWt K q ρ (.inr a) (.inr j) : K) • letterVec (negRep q Ψ ρ) j := by
      have h4 := prod_neg_word q Ψ ρ (.inr a) [(.inr j, -1)]
      rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h4
      exact h4
    rw [flowAct_innerCurr, h3, toComplex_innerCurr_diag, h2, ite_eq_left ⟨rfl, rfl⟩, map_add, map_smul, map_smul,
      h2, ← add_smul] at h1
    rw [← h1, hs a]
    push_cast
    rfl
  · -- a generator: its mode in the complex is a shifted mode for the module with the flow, up to a multiple of the
    -- identity
    rcases x with x | d | d
    · have e : Voa.op _ (.inl (.inl x)) m v = (complexFlowAct q g Ψ ρ).act (m - (rowFlow I g x.1 - rowFlow I g x.2))
          (hookCurr p q Ψ x) v - if m - (rowFlow I g x.1 - rowFlow I g x.2) = 0 then
            (complexFlow p q g Ψ).const (.inl x) • v else 0 := by
        rw [complexFlowAct_curr, sub_add_cancel, complexIncl_hookCurr, Voa.prod_gen, add_sub_cancel_right]
      rw [e]
      refine sub_mem (act_mem_flowWeights q g Ψ ρ (fun a => diagWt (.inr a : Row n I) x)
        (fun a => prod_hat_hookCurr p q Ψ a x) _ hv) ?_
      split_ifs
      · exact Submodule.smul_mem _ _ hv
      · exact zero_mem _
    · have e : Voa.op _ (.inl (.inr (.inl d))) m v =
          (complexFlowAct q g Ψ ρ).act (m - ghostShift g d) ((hookGhosts p q Ψ).c d) v := by
        rw [complexFlowAct_c, sub_add_cancel, show (hookGhosts p q Ψ).c d = (hookGhosts p q Ψ).φ (.inl d) from rfl,
          complexIncl_ghost, Voa.prod_gen]
      rw [e]
      exact act_mem_flowWeights q g Ψ ρ (fun a => -diagWt (.inr a : Row n I) d.1) (fun a => prod_hat_c p q Ψ a d) _ hv
    · have e : Voa.op _ (.inl (.inr (.inr d))) m v =
          (complexFlowAct q g Ψ ρ).act (m + ghostShift g d) ((hookGhosts p q Ψ).b d) v := by
        rw [complexFlowAct_b, add_sub_cancel_right,
          show (hookGhosts p q Ψ).b d = (hookGhosts p q Ψ).φ (.inr d) from rfl, complexIncl_ghost, Voa.prod_gen]
      rw [e]
      exact act_mem_flowWeights q g Ψ ρ (fun a => diagWt (.inr a : Row n I) d.1) (fun a => prod_hat_b p q Ψ a d) _ hv

/-- **The reduction with the flow is spanned by the weight vectors of the zero modes of the currents `E_aa`**, with
integral weights, for every flow. -/
private theorem iSup_flowWeight : ⨆ l : I → ℤ,
    ⨅ a, Module.End.eigenspace ((flowModule q g Ψ ρ 0).act 0 (reductionCurr p q Ψ (a, a))) (l a : K) = ⊤ := by
  have : CharZero K := algebraRat.charZero K
  -- the cocycles are sums of joint eigenvectors of the zero modes of the `Ê_aa`
  have h1 : (flowComplex q g Ψ ρ).cocycles ∅ 0 ≤ ⨆ l : I → ℤ,
      ⨅ a, Module.End.eigenspace ((complexFlowAct q g Ψ ρ).act 0 (hat p q Ψ (.inr a, .inr a))) (l a : K) :=
    fun x hx => weyl_le_flowWeights q g Ψ ρ ((mem_flowCocycles q g Ψ ρ).mp hx).1
  have h2 : ∀ a, ∀ x ∈ (flowComplex q g Ψ ρ).cocycles ∅ 0,
      (complexFlowAct q g Ψ ρ).act 0 (hat p q Ψ (.inr a, .inr a)) x ∈ (flowComplex q g Ψ ρ).cocycles ∅ 0 :=
    fun a x hx => by
      have hu := toComplex_mem_cocycles (innerCurr_mem p q Ψ (a, a))
      rw [toComplex_innerCurr_diag] at hu
      exact (flowComplex q g Ψ ρ).act_mem_cocycles hu hx 0
  have hle : (flowComplex q g Ψ ρ).cocycles ∅ 0 ≤ ⨆ l : I → ℤ, (flowComplex q g Ψ ρ).cocycles ∅ 0 ⊓
      ⨅ a, Module.End.eigenspace ((complexFlowAct q g Ψ ρ).act 0 (hat p q Ψ (.inr a, .inr a))) (l a : K) :=
    VertexAlgebraTools.le_iSup_inf_of_le (D := fun a => (complexFlowAct q g Ψ ρ).act 0 (hat p q Ψ (.inr a, .inr a)))
      (μ := fun l a => (l a : K)) (S := fun l : I → ℤ => ⨅ a, Module.End.eigenspace
        ((complexFlowAct q g Ψ ρ).act 0 (hat p q Ψ (.inr a, .inr a))) (l a : K))
      (fun l l' h => funext fun a => Int.cast_injective (congrFun h a))
      (fun l x hx a => Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hx a)) h1 h2
  refine iSup_eq_top_of_surjective hle ((flowComplex q g Ψ ρ).cls_surjective ∅ 0) id fun l v hv =>
    (Submodule.mem_iInf _).mpr fun a => Module.End.mem_eigenspace_iff.mpr ?_
  -- the zero mode of `E_aa` on a class is the class of the zero mode of `Ê_aa`
  rw [reductionCurr, flowModule_act_hookClass, ← map_smul]
  refine congrArg _ (Subtype.ext ?_)
  change (complexFlowAct q g Ψ ρ).act 0 (toComplex p q Ψ (innerCurr p q Ψ (a, a))) v.1 = (l a : K) • v.1
  rw [toComplex_innerCurr_diag]
  exact Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hv a)

end Weights

section Reduction

variable {K : Type*} [Field K] [Algebra ℚ K] {I J : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  (q : Fin n) (g : Fin n → ℕ) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J) [Finite J]

/-- **The energy operator on the closed vectors**: the operator `flowLineEnergy` of the line weight with a flow. -/
def closedFlowEnergy : Module.End K (closedFlow q g Ψ ρ) :=
  (flowLineEnergy q g Ψ ρ).restrict fun _ hv => flowLineEnergy_mem_closedFlow hv

variable {q g} (hg : IsFlowShape q g)

/-- **The energy operator on the reduction with a flow**, in the ghost number zero: the energy of the closed vectors,
transported along the isomorphism `v ↦ [v]`. -/
def flowEnergy : Module.End K (flowCohomology q g Ψ ρ 0) :=
  (LinearEquiv.ofBijective (closedFlowClass q g Ψ ρ) (hg.closedFlowClass_bijective q Ψ ρ)).conj
    (closedFlowEnergy q g Ψ ρ)

/-- The energy of the class of a closed vector is the class of its energy. -/
theorem flowEnergy_closedFlowClass (v : closedFlow q g Ψ ρ) :
    flowEnergy Ψ ρ hg (closedFlowClass q g Ψ ρ v) = closedFlowClass q g Ψ ρ (closedFlowEnergy q g Ψ ρ v) := by
  rw [flowEnergy, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  congr 2
  exact (LinearEquiv.ofBijective (closedFlowClass q g Ψ ρ) _).symm_apply_apply v

/-- **The energy and the currents of `𝔤𝔩(M|L)`**: `[E, X₍ₘ₎] = -m X₍ₘ₎` on the reduction with the flow. -/
theorem flowEnergy_act_reductionCurr (x : I × I) (m : ℤ) (c : flowCohomology q g Ψ ρ 0) :
    flowEnergy Ψ ρ hg ((flowModule q g Ψ ρ 0).act m (reductionCurr p q Ψ x) c) =
      (flowModule q g Ψ ρ 0).act m (reductionCurr p q Ψ x) (flowEnergy Ψ ρ hg c) -
        (m : K) • (flowModule q g Ψ ρ 0).act m (reductionCurr p q Ψ x) c := by
  obtain ⟨v, rfl⟩ := (hg.closedFlowClass_bijective q Ψ ρ).2 c
  have h := closedFlowClass_act q g Ψ ρ m ⟨innerCurr p q Ψ x, innerCurr_mem p q Ψ x⟩
  rw [reductionCurr, ← h, flowEnergy_closedFlowClass, flowEnergy_closedFlowClass, ← h, ← map_smul, ← map_sub]
  congr 1
  refine Subtype.ext ?_
  -- on the closed vectors this is the commutator of `flowLineEnergy` with the unflowed mode
  change flowLineEnergy q g Ψ ρ ((flowAct q g Ψ ρ).act m (innerCurr p q Ψ x) v.1) =
    (flowAct q g Ψ ρ).act m (innerCurr p q Ψ x) (flowLineEnergy q g Ψ ρ v.1) -
      (m : K) • (flowAct q g Ψ ρ).act m (innerCurr p q Ψ x) v.1
  rw [flowAct_innerCurr, flowAct_innerCurr, map_add, flowLineEnergy_prod]
  split_ifs with h1
  · rw [h1.1, map_smul]
    simp
  · simp

/-- **The energy and the roots**, for the first column: `[E, Ê_{u,r₀}₍ₖ₎] = -k Ê_{u,r₀}₍ₖ₎` on the reduction with
the flow. For `k = g 0 - m` this is `[E, e] = (m - g 0) e`, where `e = Ê_{u,r₀}(-m)` is the unflowed mode. -/
theorem flowEnergy_act_reductionRoot (hq : (q : ℕ) = 0) (u : I) (k : ℤ) (c : flowCohomology q g Ψ ρ 0) :
    flowEnergy Ψ ρ hg ((flowModule q g Ψ ρ 0).act k (reductionRoot p q Ψ hq u) c) =
      (flowModule q g Ψ ρ 0).act k (reductionRoot p q Ψ hq u) (flowEnergy Ψ ρ hg c) -
        (k : K) • (flowModule q g Ψ ρ 0).act k (reductionRoot p q Ψ hq u) c := by
  obtain ⟨v, rfl⟩ := (hg.closedFlowClass_bijective q Ψ ρ).2 c
  have h := closedFlowClass_act q g Ψ ρ k ⟨rootCurr p q Ψ u, rootCurr_mem p q Ψ hq u⟩
  rw [reductionRoot, ← h, flowEnergy_closedFlowClass, flowEnergy_closedFlowClass, ← h, ← map_smul, ← map_sub]
  congr 1
  refine Subtype.ext ?_
  have hd : deg q ((.inr u : Row n I), (.inl q : Row n I)) ≤ 0 := by
    simp [deg, col, hq]
  change flowLineEnergy q g Ψ ρ ((flowAct q g Ψ ρ).act k (neg p q Ψ (.inr u) (.inl q)) v.1) =
    (flowAct q g Ψ ρ).act k (neg p q Ψ (.inr u) (.inl q)) (flowLineEnergy q g Ψ ρ v.1) -
      (k : K) • (flowAct q g Ψ ρ).act k (neg p q Ψ (.inr u) (.inl q)) v.1
  -- the root is a generator; its flowed mode `k` is the unflowed mode `k - g q`
  rw [flowAct_neg q g Ψ ρ hd, flowAct_neg q g Ψ ρ hd, negIncl_neg q Ψ ρ hd, Voa.prod_gen, Voa.prod_gen, map_add,
    flowLineEnergy_inl]
  have hrs : (Sum.inr u : Row n I) ≠ Sum.inl q := Sum.inr_ne_inl
  simp only [hrs, ite_false, ite_self, add_zero]
  have h3 : ((rowGap I g (.inr u) - rowGap I g (.inl q) - (k + (rowFlow I g (.inr u) - rowFlow I g (.inl q))) : ℤ)
      : K) = -(k : K) := by
    simp [rowGap, rowFlow, hq]
  rw [h3, map_zero, add_zero]
  module

omit [Finite J] in
/-- **The zero mode of `E_aa` on the class of a closed vector.** If `v` is an eigenvector of the zero mode of `Ê_aa`
with the eigenvalue `μ`, then the class `[v]` is an eigenvector of the zero mode of `E_aa` on the reduction with the
flow, with the eigenvalue `μ + (-1)^{|a|} g q`. -/
theorem act_reductionCurr_closedFlowClass (a : I) {v : closedFlow q g Ψ ρ} {μ : K}
    (hv : prod (𝕜 := K) 0 (negIncl q Ψ ρ (neg p q Ψ (.inr a) (.inr a))) v.1 = μ • v.1) :
    (flowModule q g Ψ ρ 0).act 0 (reductionCurr p q Ψ (a, a)) (closedFlowClass q g Ψ ρ v) =
      (μ + (g q : K) * sgn K (p a)) • closedFlowClass q g Ψ ρ v := by
  have h := closedFlowClass_act q g Ψ ρ 0 ⟨innerCurr p q Ψ (a, a), innerCurr_mem p q Ψ (a, a)⟩ v
  rw [reductionCurr, ← h, ← map_smul]
  congr 1
  refine Subtype.ext ?_
  have hv' : prod (𝕜 := K) 0 ((hookExtCurrents q Ψ ρ).X (a, a)) v.1 = μ • v.1 := by
    rw [negIncl_neg q Ψ ρ (sub_self _).le, Voa.prod_gen] at hv
    rw [hookExtCurrents_prod]
    exact hv
  -- the flow adds the constant `(-1)^{|a|} g q` to the zero mode
  rw [coe_closedFlowModule_act, flowAct_innerCurr, hv', Submodule.coe_smul, add_smul]
  simp

/-- **The reduction with the flow is spanned by joint eigenvectors** of the energy and of the zero modes of the
currents `E_aa`, `a ∈ I`, with integral eigenvalues. -/
private theorem iSup_flowEigen : ⨆ dl : ℤ × (I → ℤ), Module.End.eigenspace (flowEnergy Ψ ρ hg) (dl.1 : K) ⊓
    ⨅ a, Module.End.eigenspace ((flowModule q g Ψ ρ 0).act 0 (reductionCurr p q Ψ (a, a))) (dl.2 a : K) = ⊤ := by
  choose s hs using fun a => exists_sgn_eq_intCast (K := K) (p a)
  refine iSup_eq_top_of_surjective (closedFlow_le_iSup q g Ψ ρ) (hg.closedFlowClass_bijective q Ψ ρ).2
    (fun dl => (dl.1, fun a => dl.2 a + g q * s a)) fun dl v hv => Submodule.mem_inf.mpr ⟨?_, ?_⟩
  · -- the energy of the class is the class of the energy
    have h1 := Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hv none)
    refine Module.End.mem_eigenspace_iff.mpr ?_
    rw [flowEnergy_closedFlowClass, ← map_smul]
    exact congrArg _ (Subtype.ext h1)
  · -- the zero mode of `E_aa` adds the constant of the flow
    refine (Submodule.mem_iInf _).mpr fun a => Module.End.mem_eigenspace_iff.mpr ?_
    have h1 := Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hv (some a))
    rw [act_reductionCurr_closedFlowClass Ψ ρ a h1, hs a]
    push_cast
    rfl

/-- **The reduction with the flow is spanned by joint eigenvectors of the energy and the charge** with integral
eigenvalues. -/
theorem iSup_jointEigen_flowEnergy :
    ⨆ d : ℤ, ⨆ c : ℤ, VertexAlgebraTools.jointEigen (flowEnergy Ψ ρ hg)
      ((flowModule q g Ψ ρ 0).act 0 (reductionCharge p q Ψ)) d c = ⊤ := by
  refine eq_top_iff.mpr ((iSup_flowEigen Ψ ρ hg).ge.trans (iSup_le fun dl => ?_))
  refine le_trans ?_ (le_iSup_of_le dl.1 (le_iSup _ (∑ a, dl.2 a)))
  -- the charge is the sum of the zero modes of the `E_aa`
  refine inf_le_inf_left _ fun w hw => Module.End.mem_eigenspace_iff.mpr ?_
  rw [reductionCharge, map_sum, LinearMap.sum_apply, Int.cast_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun a _ => Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hw a)

variable (hq : (q : ℕ) = 0) {u : I} (hu : p u = Parity.even) (m : ℕ)

/-- The energy satisfies `[E, e] = (m - g 0) e` for the operator `e` of one step of the tower. -/
theorem flowEnergy_mul_root :
    flowEnergy Ψ ρ hg * (flowModule q g Ψ ρ 0).act ((g q : ℤ) - m) (reductionRoot p q Ψ hq u) =
    (flowModule q g Ψ ρ 0).act ((g q : ℤ) - m) (reductionRoot p q Ψ hq u) * flowEnergy Ψ ρ hg +
      (-(((g q : ℤ) - m : ℤ) : K)) • (flowModule q g Ψ ρ 0).act ((g q : ℤ) - m) (reductionRoot p q Ψ hq u) := by
  refine LinearMap.ext fun c => ?_
  rw [mul_apply_eq_comp, flowEnergy_act_reductionRoot Ψ ρ hg hq u, LinearMap.add_apply, mul_apply_eq_comp,
    LinearMap.smul_apply, neg_smul, sub_eq_add_neg]

/-- **The energy and a twist datum**: `[E, e_D] = -P e_D` for the operator `e_D = u₍P₎` of every datum of the list. -/
theorem flowEnergy_mul_twistDatum {D : TwistDatum K (HookReduction p q Ψ)} (hD : D ∈ twistData p q Ψ hq g) :
    flowEnergy Ψ ρ hg * (flowModule q g Ψ ρ 0).act D.P D.u =
      (flowModule q g Ψ ρ 0).act D.P D.u * flowEnergy Ψ ρ hg + (-(D.P : K)) • (flowModule q g Ψ ρ 0).act D.P D.u := by
  obtain ⟨u, m, -, -, rfl⟩ := mem_twistData p q Ψ hq g hD
  exact flowEnergy_mul_root Ψ ρ hg hq m

end Reduction

/-! ### The energy and the charge on the tower -/

section Tower

variable {K : Type*} [Field K] [Algebra ℚ K] {I J J' : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {q : Fin n} (hq : (q : ℕ) = 0) (Ψ : K) {g : Fin n → ℕ} (ρ : GlRep K (rowParity (n := n) p) J) [Finite J]
  (hg : IsFlowShape q g)

/-- **The energy `E_T` on `T(A)`**: the extension of `flowEnergy` along the tower of the twist data. -/
def twistEnergy : Module.End K (twistFlowModule q hq Ψ g ρ).carrier :=
  towerOp (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) (flowEnergy Ψ ρ hg) (fun D => -(D.P : K))
    fun _ hD => flowEnergy_mul_twistDatum Ψ ρ hg hq hD

/-- **The charge `C_T` on `T(A)`**: the zero mode of the charge vector `J = ∑_{a ∈ I} E_aa`. -/
def twistCharge : Module.End K (twistFlowModule q hq Ψ g ρ).carrier :=
  (twistFlowModule q hq Ψ g ρ).mod.act 0 (reductionCharge p q Ψ)

/-- **`[E_T, X₍ₘ₎] = -m X₍ₘ₎`** on `T(A)` for the currents of `𝔤𝔩(M|L)`. -/
theorem twistEnergy_act_reductionCurr (x : I × I) (m : ℤ) (v : (twistFlowModule q hq Ψ g ρ).carrier) :
    twistEnergy hq Ψ ρ hg ((twistFlowModule q hq Ψ g ρ).mod.act m (reductionCurr p q Ψ x) v) =
      (twistFlowModule q hq Ψ g ρ).mod.act m (reductionCurr p q Ψ x) (twistEnergy hq Ψ ρ hg v) -
        (m : K) • (twistFlowModule q hq Ψ g ρ).mod.act m (reductionCurr p q Ψ x) v := by
  -- the relation on `A`, as an identity of operators, holds along the tower
  have h : flowEnergy Ψ ρ hg * (flowModule q g Ψ ρ 0).act m (reductionCurr p q Ψ x) =
      (flowModule q g Ψ ρ 0).act m (reductionCurr p q Ψ x) * flowEnergy Ψ ρ hg +
        (-(m : K)) • (flowModule q g Ψ ρ 0).act m (reductionCurr p q Ψ x) := LinearMap.ext fun c => by
    rw [mul_apply_eq_comp, flowEnergy_act_reductionCurr, LinearMap.add_apply, mul_apply_eq_comp,
      LinearMap.smul_apply, neg_smul, sub_eq_add_neg]
  have h2 : twistEnergy hq Ψ ρ hg ((twistFlowModule q hq Ψ g ρ).mod.act m (reductionCurr p q Ψ x) v) =
      (twistFlowModule q hq Ψ g ρ).mod.act m (reductionCurr p q Ψ x) (twistEnergy hq Ψ ρ hg v) +
        (-(m : K)) • (twistFlowModule q hq Ψ g ρ).mod.act m (reductionCurr p q Ψ x) v :=
    LinearMap.congr_fun (ModeLocalization.towerOp_comm_act (twistData p q Ψ hq g) (flowBundled q g Ψ ρ)
      (flowEnergy Ψ ρ hg) _ (fun _ hD => flowEnergy_mul_twistDatum Ψ ρ hg hq hD) h) v
  rw [h2, neg_smul, ← sub_eq_add_neg]

omit [Finite J] in
/-- **`[C_T, X₍ₘ₎] = 0`** on `T(A)` for the currents of `𝔤𝔩(M|L)`. -/
theorem twistCharge_act_reductionCurr (x : I × I) (m : ℤ) (v : (twistFlowModule q hq Ψ g ρ).carrier) :
    twistCharge hq Ψ ρ ((twistFlowModule q hq Ψ g ρ).mod.act m (reductionCurr p q Ψ x) v) =
      (twistFlowModule q hq Ψ g ρ).mod.act m (reductionCurr p q Ψ x) (twistCharge hq Ψ ρ v) := by
  rw [twistCharge, act_reductionCharge p Ψ _ (prod_reductionCharge_curr p Ψ x), zero_smul, add_zero]

end Tower

/-! ### The charge along the tower -/

section Charge

variable {K : Type u} [Field K] [Algebra ℚ K] {I J : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {q : Fin n} (hq : (q : ℕ) = 0) (Ψ : K) {g : Fin n → ℕ} (ρ : GlRep K (rowParity (n := n) p) J)

omit [Fintype I] [DecidableEq I] in
/-- The extension of an operator along the tower depends only on the operator. -/
private theorem towerOp_congr {V : Type*} [AddCommGroup V] [Module K V] [VertexSuperAlgebra K V]
    (Ds : List (ModeLocalization.TwistDatum K V)) (X : ModeLocalization.BundledSignedModule K V)
      {D D' : Module.End K X.carrier}
    (h : D = D') (c : ModeLocalization.TwistDatum K V → K)
    (hD : ∀ d ∈ Ds, D * X.mod.act d.P d.u = X.mod.act d.P d.u * D + c d • X.mod.act d.P d.u)
    (hD' : ∀ d ∈ Ds, D' * X.mod.act d.P d.u = X.mod.act d.P d.u * D' + c d • X.mod.act d.P d.u) :
    ModeLocalization.towerOp Ds X D c hD = ModeLocalization.towerOp Ds X D' c hD' := by
  subst h
  rfl

omit [Fintype I] [DecidableEq I] in
/-- **A mode is its own extension along the tower**: if `[a₍ₙ₎, e_d] = c_d e_d` on `X` for every datum `d`, then the
extension of `a₍ₙ₎` along the tower is the mode `a₍ₙ₎` of the tower. -/
private theorem towerOp_act {V : Type*} [AddCommGroup V] [Module K V] [VertexSuperAlgebra K V] :
    ∀ (Ds : List (ModeLocalization.TwistDatum K V)) (X : ModeLocalization.BundledSignedModule K V) (n : ℤ) (a : V)
      (c : ModeLocalization.TwistDatum K V → K) (hD : ∀ d ∈ Ds, X.mod.act n a * X.mod.act d.P d.u =
        X.mod.act d.P d.u * X.mod.act n a + c d • X.mod.act d.P d.u),
      ModeLocalization.towerOp Ds X (X.mod.act n a) c hD = (ModeLocalization.twistTower Ds X).mod.act n a
  | [], _, _, _, _, _ => rfl
  | d :: Ds, X, n, a, c, hD => by
    have e : ModeLocalization.twAct (X.mod.act d.P d.u) ⟨X.mod.act n a, ModeLocalization.mem_adNil_of_comm_smul
        (hD d (List.mem_cons.mpr (Or.inl rfl)))⟩ = (ModeLocalization.twistStep d X).mod.act n a :=
      (ModeLocalization.twistModule_act X.mod d.even d.P d.nil n a).symm
    have hD' : ∀ d' ∈ Ds, (ModeLocalization.twistStep d X).mod.act n a * (ModeLocalization.twistStep d X).mod.act d'.P
        d'.u =
        (ModeLocalization.twistStep d X).mod.act d'.P d'.u * (ModeLocalization.twistStep d X).mod.act n a +
          c d' • (ModeLocalization.twistStep d X).mod.act d'.P d'.u := fun d' hd' => by
      rw [← e]
      exact ModeLocalization.twAct_comm_act X.mod d.even d.P d.nil _ (hD d' (List.mem_cons.mpr (Or.inr hd')))
    exact (towerOp_congr Ds (ModeLocalization.twistStep d X) e c _ hD').trans
      (towerOp_act Ds (ModeLocalization.twistStep d X) n a c hD')

/-- The charge satisfies `[J₍₀₎, e] = e` for the operator `e` of every twist datum. -/
theorem charge_mul_twistDatum {D : ModeLocalization.TwistDatum K (HookReduction p q Ψ)} (hD : D ∈ twistData p q Ψ hq g)
    :
    (flowModule q g Ψ ρ 0).act 0 (reductionCharge p q Ψ) * (flowModule q g Ψ ρ 0).act D.P D.u =
      (flowModule q g Ψ ρ 0).act D.P D.u * (flowModule q g Ψ ρ 0).act 0 (reductionCharge p q Ψ) +
        (1 : K) • (flowModule q g Ψ ρ 0).act D.P D.u := by
  obtain ⟨u, m, -, -, rfl⟩ := mem_twistData p q Ψ hq g hD
  refine LinearMap.ext fun v => ?_
  rw [mul_apply_eq_comp, LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply]
  exact act_reductionCharge p Ψ _ (prod_reductionCharge_root p Ψ hq u.1) _ v

/-- **The charge on `T(A)` is the extension of the charge of `A` along the tower.** -/
theorem twistCharge_eq_towerOp : twistCharge hq Ψ ρ = ModeLocalization.towerOp (twistData p q Ψ hq g)
    (flowBundled q g Ψ ρ) ((flowModule q g Ψ ρ 0).act 0 (reductionCharge p q Ψ)) (fun _ => 1)
      (fun _ hD => charge_mul_twistDatum hq Ψ ρ hD) :=
  (towerOp_act _ _ 0 _ _ _).symm

end Charge

/-! ### Joint eigenvectors on the tower -/

section TowerEigen

variable {K : Type*} [Field K] [Algebra ℚ K] {I J J' : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {q : Fin n} (hq : (q : ℕ) = 0) (Ψ : K) {g : Fin n → ℕ} (ρ : GlRep K (rowParity (n := n) p) J) [Finite J]
  (hg : IsFlowShape q g)

/-- **`T(A)` is spanned by joint eigenvectors of `E_T` and `C_T`** with integral eigenvalues. -/
theorem iSup_jointEigen_twistEnergy :
    ⨆ d : ℤ, ⨆ c : ℤ, jointEigen (twistEnergy hq Ψ ρ hg) (twistCharge hq Ψ ρ) d c = ⊤ := by
  rw [twistCharge_eq_towerOp hq Ψ ρ]
  -- along every step the energy changes by the integer `-P` and the charge by `1`
  exact Twisting.iSup_jointEigen_towerOp _ _ _ _ _ _ _ _ (fun D _ => ⟨-D.P, 1, by push_cast; rfl, by simp⟩)
    (iSup_jointEigen_flowEnergy Ψ ρ hg)

omit [Finite J] in
/-- **The zero mode of `E_ii` multiplies the class `Ê_{u,r₀}` by `δ_iu`.** -/
theorem prod_reductionCurr_root (i u : I) :
    prod (𝕜 := K) 0 (reductionCurr p q Ψ (i, i)) (reductionRoot p q Ψ hq u) =
      (GeneralLinear.diagWt (.inr i : Row n I) ((.inr u : Row n I), (.inl q : Row n I)) : K) •
        reductionRoot p q Ψ hq u := by
  rw [reductionCurr, reductionRoot, ← VertexAlgHom.map_prod, ← map_smul]
  congr 1
  apply Subtype.ext
  change prod (𝕜 := K) 0 (innerCurr p q Ψ (i, i)) (rootCurr p q Ψ u) = _ • rootCurr p q Ψ u
  rw [rootCurr, neg_eq_gen p q Ψ (z := (.inr u, .inl q)) (sub_self _).le, innerCurr_diag]

omit [Finite J] in
/-- **The weights of the zero modes of the currents `E_ii` on `T(A)` are integral**, and `T(A)` is spanned by the
weight vectors. This holds for every flow. -/
theorem iSup_moduleWtSpace_twistFlowModule :
    ⨆ l, moduleWtSpace (reductionCurrents p q Ψ) (twistFlowModule q hq Ψ g ρ).mod l = ⊤ := by
  have e : ∀ l, moduleWtSpace (reductionCurrents p q Ψ) (twistFlowModule q hq Ψ g ρ).mod l =
      ⨅ i, Module.End.eigenspace ((twistFlowModule q hq Ψ g ρ).mod.act 0 (reductionCurr p q Ψ (i, i))) (l i : K) :=
    fun l => by
      ext v
      simp only [moduleWtSpace, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, sub_eq_zero, Module.End.mem_eigenspace_iff]
      rfl
  simp only [e]
  refine Twisting.iSup_iInf_eigenspace_twistTower _ _ _ (fun D hD i => ?_) (iSup_flowWeight q g Ψ ρ)
  -- `[E_ii(0), e_{u,m}] = δ_iu e_{u,m}`, since the zero mode of an even vector is a derivation
  obtain ⟨u, m, -, -, rfl⟩ := mem_twistData p q Ψ hq g hD
  refine ⟨GeneralLinear.diagWt (.inr i : Row n I) ((.inr u.1 : Row n I), (.inl q : Row n I)), ?_⟩
  have hX : proj (𝕜 := K) Parity.even (reductionCurr p q Ψ (i, i)) = reductionCurr p q Ψ (i, i) := by
    have h := (reductionCurrents p q Ψ).par (i, i)
    rwa [show (GeneralLinear.gl K p).par (i, i) = Parity.even from Parity.add_self _] at h
  have key : ∀ v : flowCohomology q g Ψ ρ 0, (flowModule q g Ψ ρ 0).act 0 (reductionCurr p q Ψ (i, i))
      ((flowModule q g Ψ ρ 0).act ((g q : ℤ) - m) (reductionRoot p q Ψ hq u.1) v) =
        (flowModule q g Ψ ρ 0).act ((g q : ℤ) - m) (reductionRoot p q Ψ hq u.1)
          ((flowModule q g Ψ ρ 0).act 0 (reductionCurr p q Ψ (i, i)) v) +
        (GeneralLinear.diagWt (.inr i : Row n I) ((.inr u.1 : Row n I), (.inl q : Row n I)) : K) •
          (flowModule q g Ψ ρ 0).act ((g q : ℤ) - m) (reductionRoot p q Ψ hq u.1) v := fun v => by
    rw [(flowModule q g Ψ ρ 0).even_zero_act hX, prod_reductionCurr_root hq Ψ i u.1, map_smul, LinearMap.smul_apply,
      add_comm]
  refine LinearMap.ext fun v => ?_
  exact key v

/-! ### The line weights -/

/-- **The elements of the line weight `w`** of the line space with the twist: the homomorphisms `Φ` with
`E_T Φ_j = w Φ_j` for every component. -/
def twistLineWeight (σ : GlRep K p J') (w : ℤ) : Submodule K (twistLine q hq Ψ g ρ σ) where
  carrier := {Φ | ∀ j, twistEnergy hq Ψ ρ hg (Φ.1 j) = (w : K) • Φ.1 j}
  zero_mem' j := by simp
  add_mem' {Φ Φ'} h h' j := by
    simp only [Set.mem_ofPred_eq] at h h'
    simp [h j, h' j, smul_add]
  smul_mem' c Φ h j := by
    simp only [Set.mem_ofPred_eq] at h
    simp [h j, smul_comm c]

/-- **The line space with the twist is the sum of its line weights**, if the bases of `ρ` and `σ` are finite. -/
theorem iSup_twistLineWeight (σ : GlRep K p J') [Finite J'] : ⨆ w : ℤ, twistLineWeight hq Ψ ρ hg σ w = ⊤ := by
  have : CharZero K := algebraRat.charZero K
  -- every vector of `T(A)` is a sum of eigenvectors of `E_T`
  have hE : ∀ v : (twistFlowModule q hq Ψ g ρ).carrier,
      v ∈ ⨆ w : ℤ, Module.End.eigenspace (twistEnergy hq Ψ ρ hg) (w : K) := fun v => by
    have h2 : (⨆ d : ℤ, ⨆ c : ℤ, jointEigen (twistEnergy hq Ψ ρ hg) (twistCharge hq Ψ ρ) d c) ≤
        ⨆ w : ℤ, Module.End.eigenspace (twistEnergy hq Ψ ρ hg) (w : K) :=
      iSup_mono fun d => iSup_le fun c => inf_le_left
    exact h2 ((iSup_jointEigen_twistEnergy hq Ψ ρ hg).ge (Submodule.mem_top (x := v)))
  -- `E_T` maps homomorphisms to homomorphisms, since `[E_T, X₍ₘ₎] = -m X₍ₘ₎`
  have hS : ∀ Φ ∈ twistLine q hq Ψ g ρ σ, (twistEnergy hq Ψ ρ hg).compLeft J' Φ ∈ twistLine q hq Ψ g ρ σ :=
    fun Φ hΦ x m j => by
      have h1 : (twistFlowModule q hq Ψ g ρ).mod.act m (reductionCurr p q Ψ x) (Φ j) =
          if m = 0 then Finsupp.linearCombination K Φ (σ.act x j) else 0 := hΦ x m j
      change (twistFlowModule q hq Ψ g ρ).mod.act m (reductionCurr p q Ψ x) (twistEnergy hq Ψ ρ hg (Φ j)) = _
      rw [eq_add_of_sub_eq (twistEnergy_act_reductionCurr hq Ψ ρ hg x m (Φ j)).symm, h1]
      split_ifs with h
      · rw [h, Nat.cast_zero, Int.cast_zero, zero_smul, add_zero, Finsupp.linearCombination_apply,
          Finsupp.linearCombination_apply, map_finsuppSum]
        exact Finsupp.sum_congr fun i _ => map_smul _ _ _
      · rw [map_zero, smul_zero, add_zero]
  refine eq_top_iff.mpr fun Φ _ => ?_
  have h : twistLine q hq Ψ g ρ σ ≤ (⨆ w, twistLineWeight hq Ψ ρ hg σ w).map (twistLine q hq Ψ g ρ σ).subtype :=
    (le_iSup_eigenfamilies (S := twistLine q hq Ψ g ρ σ) (fun Φ _ j => hE (Φ j)) hS).trans <|
      iSup_le fun w Φ hΦ => ⟨⟨Φ, hΦ.1⟩, Submodule.mem_iSup_of_mem w fun j =>
        Module.End.mem_eigenspace_iff.mp (hΦ.2 j trivial), rfl⟩
  obtain ⟨Φ', hΦ', e⟩ := h Φ.2
  exact (Subtype.ext e : Φ' = Φ) ▸ hΦ'

end TowerEigen

/-! ### The shift of the weights -/

/-- **The number `c₀' = (M - L) α(α - 1)/2`.** On the line weight `w` of the line space with the twist, `L₀` is
`h_Λ + w - w_Λ - c₀'` (`modeL_zero_twistLineWeight`). It is the shift between the line weights and the weights of
the two-sided table (`biMaps`): for irrational `Ψ` the line weight `w` is isomorphic to the equivariant maps of the
weight `w - c₀'` of the table (`nonempty_twistLineWeight_equiv_biMaps`). -/
def twistShift {I : Type} [Fintype I] (p : I → Parity) (α : ℕ) : ℤ :=
  ((evenCount p : ℤ) - oddCount p) * ((α * (α - 1) / 2 : ℕ) : ℤ)

end W1Infinity.BRST.Hook
