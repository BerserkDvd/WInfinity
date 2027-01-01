module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistTight
public import W1Infinity.BRST.SpectralFlow.Twist.TwistCuts
public import W1Infinity.Boxes.Legs.LegTypeNontight

import W1Infinity.BRST.LineOperators.LineFamily
import W1Infinity.BRST.LineOperators.LineTheorem
import W1Infinity.BRST.SpectralFlow.Columns.FlowBoson
import W1Infinity.BRST.SpectralFlow.Twist.TwistDiagonalLast

/-!
# The diagonal labels through the lowest vectors

Let `Ψ` be irrational, `q = 0`, `g` a monotone flow of `n` columns, `ρ` of contravariant type `l` and `σ` of
contravariant type `m = innerPart l n 0`, the diagram `l` without its first `n` rows: these are the diagonal labels. For
them the line space with the twist contains an element `Φ ≠ 0` whose components are lowest vectors `w₀[t]` of top
vectors `t`, and on which `L₀` is the conformal weight `h_Λ` of the legs (`exists_lowestTwist_mem_twistLine`). The
criterion `IsBounded.isPlanePartitionModule_of_tensor` needs a homomorphism to the tensor product of a cut that does not
annihilate one such vector. So for the diagonal labels the map that removes the last column need not be injective: it
suffices that it does not annihilate `Φ`. This needs the injectivity of the projection `π : A → A₁ ⊗ A'` modulo the
ideal `R₊` of the operators `e_{u,m}` of the twist only for the classes of the vectors `lowestClosed t`
(`lastBase_lowestClosed_not_mem`), and not for all of `A` (`mem_iSup_towerE_of_lastBase`).

* `HasTensorHomNonzeroOn`: a homomorphism of modules of `W_{1+∞}` to a tensor product that does not annihilate the
  vectors with a given property.
* `Twisting.mem_iSup_range_of_towerDiv_one_eq_zero`: if `e^{-(1,…,1)} x = 0` in the tower of a free module, then `x`
  lies in the sum of the images of the operators `e_j`.
* `lastTwist_lowestTwist_ne_zero`: **the twist of the projection to the last column does not annihilate the lowest
  vector `w₀[t]`** of a top vector `t ≠ 0`.
* `twistColumnMapLast_ne_zero_of_lowestTwist`: **removing the last column does not annihilate a nonzero element of the
  line space whose components are lowest vectors.**
* `exists_twistLine_tensorHom_last`: removing the last column, for `n + 1 ≥ 2` columns, as in
  `exists_twistLine_embedsInTensor_last`, with a homomorphism that does not annihilate these elements in place of an
  embedding.
* `isPlanePartitionModule_twistLine_diag`: **the line space with the twist for the diagonal labels is the module
  of the plane partitions** with the legs `(ν, l, mᵗ)` that do not contain the box `(L, M, M + n)`.

*Proofs.* `Twisting.mem_iSup_range_of_towerDiv_one_eq_zero`: the coordinates of `e^{-(1,…,1)} x` at the basis vectors
`e^{-(1,…,1)} (b i)` of the tower are the coordinates of `x` at the vectors `b i` (`twistTowerBasis_repr_towerDiv`).

`lastTwist_lowestTwist_ne_zero`: `w₀[t] = e^{-(1,…,1)} [lowestClosed t]`, and the twist of the projection maps it to
`e'^{-(1,…,1)} π([lowestClosed t])` (`towerMap_towerDiv`), followed by an isomorphism. The module `A₁ ⊗ A'` is free over
the operators `1 ⊗ e_{u,m}` (`Twisting.free_inr`, `exists_flowBasis_towerPow`). So if the image vanished,
`π([lowestClosed t])` would lie in `A₁ ⊗ R₊A'`, which `lastBase_lowestClosed_not_mem` excludes.

`twistColumnMapLast_ne_zero_of_lowestTwist`: some component `Φ_j = w₀[t]` is not zero, so `t ≠ 0`. The family of the
image at `(i, j)` is `(R ∘ τ^{|j|} ⊗ 1)(θ(w₀[t]))` (`lastFamily_apply`), where `θ` is the twist of the projection, and
the sign operator `τ` and the representative map `R` are injective.

`exists_twistLine_tensorHom_last`: the construction of `exists_twistLine_embedsInTensor_last` (the representations of
contravariant type of the first row of `l` and of the other rows, the letter split, the homomorphisms from `W_{1+∞}` to
the cosets), with `isHom_twistColumnMapLast` and `twistColumnMapLast_ne_zero_of_lowestTwist`.

`isPlanePartitionModule_twistLine_diag`: induction on `n`, for all representations at the same time, as in
`isPlanePartitionModule_twistLine_of_lowest`, with the element `Φ` of `exists_lowestTwist_mem_twistLine` as the vector
of the lowest conformal weight (`modeL_zero_twistLineWeight`). For one column the map to the tensor product is injective
(`exists_twistLine_embedsInTensor_row`). For `n + 2` columns it is the map of `exists_twistLine_tensorHom_last`, and the
inner labels are diagonal again (`innerPart_innerPart`). The cut at `(0, 0, 1)` has no missing boxes
(`rowLen_le_of_diag`, `missingBoxes_flow_e₃_eq_empty`), and its box is tight (`isTight_add_firstOutside_flow`).
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity

open VertexAlgebraTools GeneratingFunctions W1Infinity.W1Inf
open VertexModule (IsHom)
open scoped TensorProduct

attribute [local instance] tensorModule

section Maps

variable {K : Type*} [Field K] [Algebra ℚ K] (ε₁ ε₂ κ ψ χ : K) (U A B : Type*) [AddCommGroup U] [Module K U]
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [VertexModule K (W1Inf K ε₁ ε₂ κ) U]
  [VertexModule K (W1Inf K ε₁ ε₂ ψ) A] [VertexModule K (W1Inf K ε₁ ε₂ χ) B]

/-- **Homomorphisms into tensor products that do not annihilate given vectors.** The level `κ` of `U` is the sum of
the levels `ψ` and `χ` of `A` and `B`, and there is a homomorphism of modules of `W_{1+∞}` from `U` to `A ⊗ B` that
does not annihilate the vectors of `U` with the property `P`. -/
def HasTensorHomNonzeroOn (P : U → Prop) : Prop :=
  ∃ (h : κ = ψ + χ) (g : U →ₗ[K] A ⊗[K] B),
    (letI := castModule ε₁ ε₂ h (A ⊗[K] B); IsHom K (W1Inf K ε₁ ε₂ κ) g) ∧ ∀ u, P u → g u ≠ 0

end Maps

end W1Infinity

namespace W1Infinity.BRST.Twisting

open VertexAlgebraTools ModeLocalization VertexSuperAlgebra

variable {K : Type*} [Field K] [Algebra ℚ K] {V : Type*} [AddCommGroup V] [Module K V] [VertexSuperAlgebra K V]

/-- **A vector of a free module whose quotient by all operators of the data vanishes lies in the sum of their
images.** Let `X` be free over the polynomials in the commuting operators `e_j` of the data. If `e^{-(1,…,1)} x = 0` in
the tower, then `x ∈ ∑_j e_j X`: the coordinates of `e^{-(1,…,1)} x` at the basis vectors `e^{-(1,…,1)} (b i)` of the
tower are the coordinates of `x` at the vectors `b i`. -/
theorem mem_iSup_range_of_towerDiv_one_eq_zero {Ds : List (TwistDatum K V)} {X : BundledSignedModule K V} {ι : Type*}
    {b : ι → X.carrier} (hc : ∀ i j, Commute (towerE Ds X i) (towerE Ds X j))
    (hb : LinearIndependent K fun kb : (Fin Ds.length → ℕ) × ι => towerPow Ds X kb.1 (b kb.2))
    (hs : Submodule.span K (Set.range fun kb : (Fin Ds.length → ℕ) × ι => towerPow Ds X kb.1 (b kb.2)) = ⊤)
    {x : X.carrier} (hx : towerDiv Ds X 1 x = 0) : x ∈ ⨆ j, LinearMap.range (towerE Ds X j) := by
  refine mem_iSup_range_of_repr hb hs hc fun i => ?_
  have h := twistTowerBasis_repr_towerDiv hc hb hs 0 0 i x
  rw [zero_add, hx, map_zero, Finsupp.zero_apply, ite_eq_left le_rfl] at h
  exact h.symm

end W1Infinity.BRST.Twisting

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools VertexSuperAlgebra LinearOPE GeneratingFunctions W1Infinity.W1Inf W1Infinity.Fock
open scoped TensorProduct

variable {K : Type u} [Field K] [Algebra ℚ K] {I I₀ J J₀ J₁ J₂ J' : Type} [Fintype I] [DecidableEq I] [Fintype I₀]
  [DecidableEq I₀] [IsEmpty I₀] {p : I → Parity} {p₀ : I₀ → Parity}

section Last

variable {n : ℕ} {q : Fin n} (hq : (q : ℕ) = 0) {Ψ : K} {g : Fin (n + 1) → ℕ}
  {ρ : GlRep K (rowParity (n := n + 1) p) J} {ρ₁ : GlRep K (rowParity (n := 1) p₀) J₁}
  {ρ₂ : GlRep K (rowParity (n := n) p) J₂} {pr : (J →₀ K) →ₗ[K] (J₁ × J₂ →₀ K)}
  (h : (ColumnSplit.last p p₀ q).IsLetterSplit ρ ρ₁ ρ₂ pr) [Finite J] [Finite J₁] [Finite J₂]
  (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) (hg : IsFlowShape q.castSucc g) {l : YoungDiagram}
  (hρ : ρ.IsContravariant l) (hpr : pr ≠ 0)
include hΨ hρ hpr

/-- **The twist of the projection to the last column does not annihilate the lowest vectors.** Let `Ψ` be irrational,
`g` a flow of `n + 1` columns with `IsFlowShape`, `ρ` of contravariant type and `pr ≠ 0` the projection of the letter
split, and let `t ≠ 0` be a top vector of `ρ`. Let all bases be finite. Then the twist `T(A) → A₁ ⊗ T(A')` of the
projection to the last column and the other columns does not annihilate the lowest vector `w₀[t]`. -/
theorem lastTwist_lowestTwist_ne_zero {t : J →₀ K} (ht : IsTwistTop ρ t) (h0 : t ≠ 0) :
    lastTwist Ψ h hq hg (lowestTwist (castSucc_eq_zero hq) Ψ ρ hg ht) ≠ 0 := by
  intro hz
  refine lastBase_lowestClosed_not_mem (Ψ := Ψ) hq h hg hρ hpr ht h0 ?_
  -- `A₁ ⊗ A'` is free over the operators `1 ⊗ e_{u,m}` of the twist
  obtain ⟨ι', b', -, -, hb', hs', -⟩ := exists_flowBasis_towerPow hq Ψ ρ₂ hg.castSucc hΨ
  set c := Module.Basis.ofVectorSpace K (flowCohomology (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁ 0)
  have hf := Twisting.free_inr (V := HookReduction p₀ (0 : Fin 1) Ψ)
    (X := flowBundled (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁) c hb' hs'
  have hc := Twisting.commute_towerE_inr (V := HookReduction p₀ (0 : Fin 1) Ψ) _
    (flowBundled (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁) _
    (commute_towerE_twistData (g := g ∘ Fin.castSucc) Ψ ρ₂ hq)
  refine Twisting.mem_iSup_range_of_towerDiv_one_eq_zero
    (Ds := (twistData p q Ψ hq (g ∘ Fin.castSucc)).map
      (ModeLocalization.TwistDatum.inr (HookReduction p₀ (0 : Fin 1) Ψ)))
    (X := (flowBundled (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁).tensor (flowBundled q (g ∘ Fin.castSucc) Ψ ρ₂))
    (b := fun ai : _ × ι' => (c ai.1 ⊗ₜ b' ai.2 :
      ((flowBundled (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁).tensor (flowBundled q (g ∘ Fin.castSucc) Ψ ρ₂)).carrier))
    hc hf.1 hf.2 ?_
  -- the twist of the projection maps `e^{-1} [x]` to `e'^{-1} π([x])`
  refine (ModeLocalization.towerMap_towerDiv (LastRel (p₀ := p₀) (Ψ := Ψ))
    (twistData p q.castSucc Ψ (castSucc_eq_zero hq) g)
    ((twistData p q Ψ hq (g ∘ Fin.castSucc)).map (ModeLocalization.TwistDatum.inr (HookReduction p₀ (0 : Fin 1) Ψ)))
    (flowBundled q.castSucc g Ψ ρ)
    ((flowBundled (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁).tensor (flowBundled q (g ∘ Fin.castSucc) Ψ ρ₂))
    (lastBase Ψ h hg) (fun _ _ hab m v => lastBase_act Ψ h hg hab m v) (forall₂_lastRel_twistData Ψ h hq) 1
    (closedFlowClass q.castSucc g Ψ ρ ⟨lowestClosed (castSucc_eq_zero hq) Ψ ρ (g q.castSucc) t,
      lowestClosed_mem (castSucc_eq_zero hq) Ψ ρ hg ht⟩)).symm.trans ?_
  refine (ModeLocalization.twistTensorEquiv (twistData p q Ψ hq (g ∘ Fin.castSucc))
    (flowBundled (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁) (flowBundled q (g ∘ Fin.castSucc) Ψ ρ₂)).injective ?_
  rw [map_zero]
  exact hz

variable (σ : GlRep K p J') (σ₀ : GlRep K p₀ J₀) [Finite J₀] [Finite J'] [Nonempty J₀]

/-- **Removing the last column does not annihilate the elements whose components are lowest vectors.** Let `Ψ` be
irrational, `g` a flow of `n + 1` columns with `IsFlowShape`, `ρ` of contravariant type and `pr ≠ 0` the projection of
the letter split. Let all bases be finite, and that of `σ₀` not empty. If the components of an element `Φ ≠ 0` of the
line space with the twist are lowest vectors `Φ_j = w₀[t_j]` of top vectors `t_j`, then the map of the line spaces that
removes the last column does not annihilate `Φ`. -/
theorem twistColumnMapLast_ne_zero_of_lowestTwist {Φ : twistLine q.castSucc (castSucc_eq_zero hq) Ψ g ρ σ}
    (hΦ : Φ ≠ 0) (hlow : ∀ j, ∃ (t : J →₀ K) (ht : IsTwistTop ρ t),
      Φ.1 j = lowestTwist (castSucc_eq_zero hq) Ψ ρ hg ht) :
    twistColumnMapLast hq Ψ h σ σ₀ Φ ≠ 0 := by
  -- a component `Φ_j = w₀[t]` that is not zero; then `t ≠ 0`
  obtain ⟨j, hj⟩ : ∃ j, Φ.1 j ≠ 0 := Function.ne_iff.mp fun e => hΦ (Subtype.ext e)
  obtain ⟨t, ht, hΦt⟩ := hlow j
  have ht0 : t ≠ 0 := by
    rintro rfl
    refine hj (hΦt.trans ?_)
    have e := lowestTwist_add_smul Ψ ρ (castSucc_eq_zero hq) hg ht ht ht 1 (by rw [one_smul, add_zero])
    rw [one_smul] at e
    exact add_left_cancel (e.symm.trans (add_zero _).symm)
  -- the component of the family of the image at `(i, j)` is `(R ∘ τ^{|j|} ⊗ 1)(θ(w₀[t]))`, and `θ(w₀[t]) ≠ 0`
  intro h0
  have h1 : lastFamily hq Ψ h σ hg Φ (Classical.arbitrary J₀, j) = 0 := by
    rw [← twistColumnMapLast_family hq Ψ h σ σ₀ hg Φ, h0, LinearMap.map_zero, LinearMap.map_zero]
    rfl
  rw [lastFamily_apply, hΦt] at h1
  have h2 : Function.Injective (lastRep Ψ ρ₁ (g (Fin.last n)) ∘ₗ
      (flowSign (0 : Fin 1) ![g (Fin.last n)] Ψ ρ₁ 0).pow (σ.par j)) :=
    (lastRep_injective ρ₁ (g (Fin.last n))).comp (sign_pow_injective _ _)
  exact lastTwist_lowestTwist_ne_zero hq h hΨ hg hρ hpr ht ht0
    ((injective_iff_map_eq_zero _).mp (Module.Flat.rTensor_preserves_injective_linearMap _ h2) _ h1)

end Last

/-! ### Removing the last column -/

section Embedding

variable {K : Type u} [Field K] [Algebra ℚ K] {I J J' : Type} [Fintype I] [DecidableEq I] {p : I → Parity} {Ψ : K}
  (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) {l : YoungDiagram}
include hΨ

/-- **Removing the last column, without the injectivity.** Let `Ψ` be irrational, `n ≥ 1`, `g` a flow of `n + 1`
columns with `IsFlowShape`, `ρ` a representation of `𝔤𝔩(M+n+1|L)` of contravariant type `l`, and `σ` a representation
of `𝔤𝔩(M|L)` with a finite basis. Then there is a homomorphism of modules of `W_{1+∞}` from the line space with the
twist to a tensor product `A ⊗ U'` that does not annihilate the nonzero elements whose components are lowest vectors
`w₀[t]` of top vectors `t`. Here, as in `exists_twistLine_embedsInTensor_last`, `A` is the irreducible module for the
box `(0, 0, 1)` and for the legs that consist of the column of the length `g_n` and of the first row of `l`, and `U'` is
the line space with the twist of `ρ₂`, `σ` for the flow `g_0, …, g_{n-1}`, for a representation `ρ₂` of `𝔤𝔩(M+n|L)` of
contravariant type `l` without the first row. -/
theorem exists_twistLine_tensorHom_last {n : ℕ} (hn : 0 < n) {g : Fin (n + 1) → ℕ}
    (hg : IsFlowShape ⟨0, Nat.succ_pos n⟩ g) {ρ : GlRep K (rowParity (n := n + 1) p) J} [Finite J]
    (hρ : ρ.IsContravariant l) (σ : GlRep K p J') [Finite J'] {ψ : K}
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p ⟨0, Nat.succ_pos n⟩ Ψ).carrier}
    (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p ⟨0, Nat.succ_pos n⟩ Ψ i) :
    ∃ (A : Type u) (_ : AddCommGroup A) (_ : Module K A)
      (_ : VertexModule K (W1Inf K 1 (-Ψ) (hookLevel (blockParity 0 0) 1 Ψ)) A),
      IsTightModule 1 (-Ψ) (hookLevel (blockParity 0 0) 1 Ψ)
        ![flowDiagram ![g (Fin.last n)], outerPart l 1 0, (⊥ : YoungDiagram).transpose] ![0, 0, 1] A ∧
      ∃ (d : ℕ) (ρ₂ : GlRep K (rowParity (n := n) p) (Fin d))
        (φ₂ : VertexAlgHom K (W1Inf K 1 (-Ψ) (hookLevel p n Ψ)) (hookCoset p ⟨0, hn⟩ Ψ).carrier),
        ρ₂.IsContravariant (innerPart l 1 0) ∧ (∀ i, (φ₂ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p ⟨0, hn⟩ Ψ i) ∧
          letI := twistLineAct ⟨0, Nat.succ_pos n⟩ rfl Ψ g ρ φ σ
          letI := twistLineAct ⟨0, hn⟩ rfl Ψ (g ∘ Fin.castSucc) ρ₂ φ₂ σ
          HasTensorHomNonzeroOn 1 (-Ψ) ψ (hookLevel (blockParity 0 0) 1 Ψ) (hookLevel p n Ψ)
            (twistLine ⟨0, Nat.succ_pos n⟩ rfl Ψ g ρ σ) A (twistLine ⟨0, hn⟩ rfl Ψ (g ∘ Fin.castSucc) ρ₂ σ)
            fun Φ => Φ ≠ 0 ∧ ∀ j, ∃ (t : J →₀ K) (ht : IsTwistTop ρ t), Φ.1 j = lowestTwist rfl Ψ ρ hg ht := by
  have : CharZero K := algebraRat.charZero K
  have : IsEmpty (Fin (0 + 0)) := inferInstanceAs (IsEmpty (Fin 0))
  have hε := linearIndependent_of_irrational hΨ
  let q : Fin n := ⟨0, hn⟩
  have hq : (q : ℕ) = 0 := rfl
  -- the representations of the two factors, and the projection of the letters
  have c₁ : evenCount (blockParity 0 0) + 1 = 1 := by
    rw [evenCount, Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty]
  have c₂ : oddCount (blockParity 0 0) = 0 := by
    rw [oddCount, Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty]
  have hρ₁ := isContravariant_contraRep K (p := rowParity (n := 1) (blockParity 0 0)) (l := outerPart l 1 0)
    (inHook_rowParity.mpr fun h => (mem_outerPart.mp h).2 ⟨le_rfl, le_rfl⟩)
  have hρ₂ := isContravariant_contraRep K (p := rowParity (n := n) p) (l := innerPart l 1 0)
    (inHook_iff.mpr fun h => hρ.notMem (by
      rw [(count_rowParity p _).1, (count_rowParity p _).2] at h ⊢
      exact mem_innerPart.mp h))
  obtain ⟨r, pr, hpr, h⟩ := (ColumnSplit.last p (blockParity 0 0) q).exists_isLetterSplit hρ (ρ₁ := _) (ρ₂ := _)
    (by rw [c₁, c₂]; exact hρ₁) (by rw [c₁, c₂]; exact hρ₂)
  have hσ₀ := (GlRep.isCovariant_trivialRep K (blockParity 0 0)).dual
  -- the homomorphisms from `W_{1+∞}` to the cosets; the level is the sum of the two levels
  obtain ⟨φ₁, hφ₁, -⟩ := exists_hookHom (blockParity 0 0) (0 : Fin 1) hΨ hε rfl
  obtain ⟨φ₂, hφ₂, -⟩ := exists_hookHom p q hΨ hε rfl
  obtain rfl : ψ = hookLevel (blockParity 0 0) 1 Ψ + hookLevel p n Ψ := by
    rw [← (ColumnSplit.last p (blockParity 0 0) q).hookLevel_add Ψ]
    exact level_eq_hookLevel hΨ hφ
  let := twistLineAct ⟨0, Nat.succ_pos n⟩ rfl Ψ g ρ φ σ
  let := flowLineAct (0 : Fin 1) ![g (Fin.last n)]
    (contraRep K (rowParity (n := 1) (blockParity 0 0)) (outerPart l 1 0)) φ₁
    (GlRep.trivialRep K (blockParity 0 0)).dual
  let := twistLineAct q hq Ψ (g ∘ Fin.castSucc) ((contraRep K (rowParity (n := n) p) (innerPart l 1 0)).shift r) φ₂ σ
  -- the first factor is one free boson; the map removes the last column and does not annihilate the lowest vectors
  have hM := isTightModule_flowLine_boson hΨ hφ₁ hρ₁ hσ₀ (h := g (Fin.last n))
  rw [hookBox_blockParity] at hM
  exact ⟨_, _, _, _, hM, _, _, φ₂, GlRep.isContravariant_shift.mpr hρ₂, hφ₂, rfl, _,
    isHom_twistColumnMapLast hq h σ _ hΨ hg rfl rfl hφ hφ₁ hφ₂,
    fun Φ hΦ => twistColumnMapLast_ne_zero_of_lowestTwist hq h hΨ hg hρ hpr σ _ hΦ.1 hΦ.2⟩

end Embedding

/-! ### The diagonal labels -/

section Diagonal

variable {K : Type u} [Field K] [Algebra ℚ K] {I J J' : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {Ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) (hn : 0 < n) {g : Fin n → ℕ} (hg : Monotone g) {l : YoungDiagram}
  {ρ : GlRep K (rowParity (n := n) p) J} (hρ : ρ.IsContravariant l) {σ : GlRep K p J'}
include hΨ hg hρ

/-- **The modules with the twist for the diagonal labels.** Let `Ψ` be irrational, `0 < n`, `g` a monotone flow of `n`
columns, `ρ` of contravariant type `l`, and `σ` with a finite basis of contravariant type `m = innerPart l n 0`, the
diagram `l` without its first `n` rows. Then the line space with the twist is the module of the plane partitions with
the legs `(ν, l, mᵗ)` that do not contain the box `(L, M, M + n)`, for tight boxes and for boxes that are not tight. -/
theorem isPlanePartitionModule_twistLine_diag [Finite J'] (hσ : σ.IsContravariant (innerPart l n 0)) {ψ : K}
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p ⟨0, hn⟩ Ψ).carrier}
    (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p ⟨0, hn⟩ Ψ i) :
    letI := twistLineAct ⟨0, hn⟩ rfl Ψ g ρ φ σ
    IsPlanePartitionModule 1 (-Ψ) ψ ![flowDiagram g, l, (innerPart l n 0).transpose] (hookBox p n)
      (twistLine ⟨0, hn⟩ rfl Ψ g ρ σ) := by
  have hε := linearIndependent_of_irrational hΨ
  induction n generalizing J l ψ with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ n ih =>
    have : CharZero K := algebraRat.charZero K
    have := hρ.finite
    have hg' : IsFlowShape ⟨0, hn⟩ g := ⟨hg, fun _ hi => congrArg g (Fin.ext (Nat.le_zero.mp hi))⟩
    have hB := isBounded_twistLine rfl hΨ hg' hρ hσ hφ
    -- the cut at the box `(0, 0, 1)` has no missing boxes, since `m_α ≤ l_n` for the diagonal labels
    have hmiss := missingBoxes_flow_e₃_eq_empty (l := l) (m := innerPart l (n + 1) 0) hn hg
      (rowLen_le_of_diag (M := 0) (N := n + 1) rfl _)
    have hNt := isTight_add_firstOutside_flow (p := p) (g := g) (m := innerPart l (n + 1) 0) (l := l)
    have hN : (![0, 0, 1] + hookBox p n : Box) = hookBox p (n + 1) :=
      box_add (Nat.zero_add _) (Nat.zero_add _) (by omega)
    have hi := innerLegs_flow_e₃ l (innerPart l (n + 1) 0) hg
    -- the lowest vector: a nonzero element of the line weight `w_Λ + c₀'` whose components are lowest vectors
    obtain ⟨Φ, hΦ0, hΦw, hΦt⟩ := exists_lowestTwist_mem_twistLine rfl Ψ ρ hg' hΨ hρ hσ
    let := twistLineAct ⟨0, hn⟩ rfl Ψ g ρ φ σ
    have hΦL : modeL 1 (-Ψ) ψ (twistLine ⟨0, hn⟩ rfl Ψ g ρ σ) 0 Φ =
        legsWeight 1 (-Ψ) ψ ![flowDiagram g, l, (innerPart l (n + 1) 0).transpose] • Φ := by
      refine (modeL_zero_twistLineWeight rfl hΨ hg' hρ hσ hφ hΦw).trans (congrArg (fun c : K => c • Φ) ?_)
      rw [add_sub_cancel_right, sub_self, Int.cast_zero, add_zero]
    cases n with
    | zero =>
      -- one column: the inner factor is the line space for `N = M`, and the embedding is injective
      obtain ⟨α, rfl⟩ : ∃ α, g = ![α] := ⟨g 0, funext fun i => by fin_cases i; rfl⟩
      obtain ⟨A, _, _, _, hA, d, ρ₂, φ₂, hρ₂, hφ₂, hκ, G, hG, hGi⟩ := exists_twistLine_embedsInTensor_row hΨ α hρ σ hφ
      let := matterLineAct ρ₂ σ φ₂
      have hM : IsTightModule 1 (-Ψ) (hookLevel (blockParity 0 0) 1 Ψ)
          (outerLegs ![flowDiagram ![α], l, (innerPart l (0 + 1) 0).transpose] ![0, 0, 1]) ![0, 0, 1] A := by
        rw [outerLegs_flow_e₃]
        exact hA
      have hP : IsPlanePartitionModule 1 (-Ψ) (-(sdim K p) / (Ψ * (Ψ - 1)))
          (innerLegs ![flowDiagram ![α], l, (innerPart l (0 + 1) 0).transpose] ![0, 0, 1]) (cosetBox p)
          (matterLine Ψ ρ₂ σ) := by
        rw [hi, Subsingleton.elim (![α] ∘ Fin.castSucc : Fin 0 → ℕ) 0, flowDiagram_zero]
        exact isPlanePartitionModule_matterLine hΨ hρ₂ hσ hφ₂
      exact hB.isPlanePartitionModule_of_tensor hε hκ hN hmiss hNt hM hP hG hΦL
        fun h0 => hΦ0 (hGi (h0.trans (map_zero G).symm))
    | succ n =>
      -- `n + 2` columns: the inner labels are diagonal, so the inner factor is a module of plane partitions by
      -- induction; the map does not annihilate the lowest vector
      obtain ⟨A, _, _, _, hA, d, ρ₂, φ₂, hρ₂, hφ₂, hκ, G, hG, hGΦ⟩ :=
        exists_twistLine_tensorHom_last hΨ (Nat.succ_pos n) hg' hρ σ hφ
      let := twistLineAct ⟨0, Nat.succ_pos n⟩ rfl Ψ (g ∘ Fin.castSucc) ρ₂ φ₂ σ
      have hM : IsTightModule 1 (-Ψ) (hookLevel (blockParity 0 0) 1 Ψ)
          (outerLegs ![flowDiagram g, l, (innerPart l (n + 1 + 1) 0).transpose] ![0, 0, 1]) ![0, 0, 1] A := by
        rw [outerLegs_flow_e₃]
        exact hA
      have e : innerPart (innerPart l 1 0) (n + 1) 0 = innerPart l (n + 1 + 1) 0 := by
        rw [innerPart_innerPart, Nat.add_comm 1 (n + 1)]
      have hP : IsPlanePartitionModule 1 (-Ψ) (hookLevel p (n + 1) Ψ)
          (innerLegs ![flowDiagram g, l, (innerPart l (n + 1 + 1) 0).transpose] ![0, 0, 1]) (hookBox p (n + 1))
          (twistLine ⟨0, Nat.succ_pos n⟩ rfl Ψ (g ∘ Fin.castSucc) ρ₂ σ) := by
        rw [hi, ← e]
        exact ih (Nat.succ_pos n) (hg.comp Fin.strictMono_castSucc.monotone) hρ₂ (e ▸ hσ) hφ₂
      exact hB.isPlanePartitionModule_of_tensor hε hκ hN hmiss hNt hM hP hG hΦL (hGΦ Φ ⟨hΦ0, hΦt⟩)

end Diagonal

end W1Infinity.BRST.Hook
