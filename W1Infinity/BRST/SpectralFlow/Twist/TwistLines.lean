module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistLeadingMap
public import W1Infinity.Boxes.Flow.FlowLegs

/-!
# The line spaces with the twist and the two-sided table

Let `Ψ` be irrational, `q = 0`, `g` a flow with `IsFlowShape q g`, `α = g q`, `ρ` of contravariant type `l`, and `σ` a
representation of `𝔤𝔩(M|L)`. The elements of the line weight `w` of the line space with the twist are the equivariant
maps of the weight `w - c₀'` of the two-sided table with `k = 0` (`biMaps`), `c₀' = (M - L) α(α - 1)/2`:

    U_w ≅ Maps(σ ⊗ (-α str), ρ ⊗ F_T)_w ≅ Maps(σ, ρ ⊗ F)_{w - c₀'}
        = biMaps (leftFlow ν n 0) (rightFlow ν n 0) ρ σ (w - c₀').

The supertrace `-α str` of the source cancels the factors `Ber^{-α}` of the local duality.

* `GlRep.rowZero`: a representation of `𝔤𝔩(I)` as a representation of `𝔤𝔩(Fin 0 ⊕ I)`, the source of `biMaps` for
  `k = 0`.
* `mem_twistSingular_iff`, `mem_twistSingular_of_mem_twistLine`, `act_zero_mem_twistSingular`: the singular vectors of
  `T(A)`; the components of the elements of the line space are singular, and the zero modes of the currents of
  `𝔤𝔩(M|L)` map singular vectors to singular vectors.
* `nonempty_twistLineWeight_equiv_weightMaps`: for a linear map `θ` on `T(A)` that transforms the zero modes of the
  currents into operators `O_x` and the energy `E_T` into `E' + c`, is injective on the singular vectors and maps them
  onto a subspace `P`, the line weight `w` is isomorphic to the equivariant maps of the weight `w - c` from `σ` to `P`.
* `biMaps_rowZero`: for `k = 0` the two-sided table consists of the equivariant maps of the given weight from `σ` to
  `ρ ⊗ F`.
* `nonempty_twistLineWeight_equiv_biMaps`: **the line weight `w` is isomorphic to the equivariant maps of the weight
  `w - c₀'`** of the two-sided table.
* `twistLineWeight_eq_bot`, `finiteDimensional_twistLineWeight`, `finrank_twistLineWeight_le`: **the bound by the plane
  partitions**, for `σ` of contravariant type `m`: there are no elements of a line weight below `w_Λ + c₀'`, the line
  weights are finite dimensional, and the dimension of the line weight `w_Λ + c₀' + d` is at most the number of the
  plane partitions with the legs `(ν, l, mᵗ)` without the box `(L, M, M + n)` and with `d` boxes outside of the legs.

*Proof.* The zero modes: by the commutator formula of the module, `[X₍ₘ₊₁₎, Y₍₀₎]` is the mode `m + 1` of the simple
pole `[X, Y]` plus `m + 1` times the mode `m` of the double pole, a multiple of the vacuum; the mode `m` of the vacuum
is zero for `m ≥ 0`.

The equivalence: let `θ` be the twisted leading map (`exists_twistFlowLeading`). An element `Φ` of the line
weight `w` corresponds to the linear map `u ↦ ∑_j u_j θ(Φ_j)`. It commutes with the matrix units of `𝔤𝔩(M|L)`, because
`θ` transforms the zero modes of the currents into the action on `ρ ⊗ F`, and it has the weight `w - c₀'`, because `θ`
transforms `E_T` into the energy of the table plus `c₀'`. The map is injective: the components `Φ_j` are singular, and
`θ` is injective on the singular vectors. It is surjective: for an equivariant map `f` let `Φ_j` be the singular vector
with `θ(Φ_j) = f(j)`. The vectors `X₍₀₎Φ_j - ∑_i σ(X)_{ij} Φ_i` and `E_TΦ_j - wΦ_j` are singular, since the zero modes
and `E_T` preserve the singular vectors, and `θ` maps them to zero; so they are zero. This is the argument of
`nonempty_homWeight_equiv`, for the module `T(A)` instead of a subspace of a vertex algebra. For `k = 0` there is no
right block, so the weights of the source vanish and `biMaps` consists of the equivariant maps of the weight `w - c₀'`
(`srcWeightMaps_const`).

The bounds are those of the two-sided table (`biMaps_eq_bot`, `finite_biMaps`, `finrank_biMaps_le`) for the diagram
`ν` of the flow: it has no cell on the diagonal `n` (`exitRow_flowDiagram`), so `k = 0`, and its weight of the legs is
`w_Λ` (`biLegsWeight_flowDiagram`).
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST

open VertexAlgebraTools VertexSuperAlgebra LinearOPE Hook

/-- **A representation of `𝔤𝔩(I)` as a representation of `𝔤𝔩(Fin 0 ⊕ I)`**, along the bijection `Fin 0 ⊕ I ≃ I`. -/
def _root_.VertexAlgebraTools.GlRep.rowZero {K : Type*} [CommRing K] {I : Type*} [DecidableEq I] {p : I → Parity}
    {J : Type*}
    (σ : GlRep K p J) : GlRep K (rowParity (n := 0) p) J :=
  σ.relabel (Equiv.emptySum (Fin 0) I) fun a => by
    rcases a with i | a
    · exact i.elim0
    · rfl

/-- A representation of contravariant type `m` has this type as a representation of `𝔤𝔩(Fin 0 ⊕ I)`. -/
theorem _root_.VertexAlgebraTools.GlRep.IsContravariant.rowZero {K : Type*} [Field K] {I : Type*} [DecidableEq I]
    {p : I → Parity} {J : Type*}
    {σ : GlRep K p J} {m : YoungDiagram} (h : σ.IsContravariant m) : σ.rowZero.IsContravariant m :=
  h.relabel _ _

namespace Hook

/-! ### The singular vectors of `T(A)` -/

section Singular

variable {K : Type u} [Field K] [Algebra ℚ K] {I J J' : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {q : Fin n} (hq : (q : ℕ) = 0) {Ψ : K} {g : Fin n → ℕ} (ρ : GlRep K (rowParity (n := n) p) J)

/-- **The singular vectors of `T(A)`** are the vectors annihilated by the modes `X₍ₘ₊₁₎`, `m ≥ 0`, of the currents of
`𝔤𝔩(M|L)`. -/
theorem mem_twistSingular_iff {v : (twistFlowModule q hq Ψ g ρ).carrier} : v ∈ twistSingular hq Ψ g ρ ↔
    ∀ (a : I × I) (m : ℕ), (twistFlowModule q hq Ψ g ρ).mod.act ((m : ℤ) + 1) (reductionCurr p q Ψ a) v = 0 := by
  simp only [twistSingular, Submodule.mem_iInf, LinearMap.mem_ker]

/-- **The components of an element of the line space are singular vectors**, since the positive modes of the currents
annihilate them. -/
theorem mem_twistSingular_of_mem_twistLine {σ : GlRep K p J'} {Φ : J' → (twistFlowModule q hq Ψ g ρ).carrier}
    (hΦ : Φ ∈ twistLine q hq Ψ g ρ σ) (j : J') : Φ j ∈ twistSingular hq Ψ g ρ := by
  refine (mem_twistSingular_iff hq ρ).mpr fun a m => ?_
  have h := hΦ a (m + 1) j
  rwa [ite_eq_right (Nat.succ_ne_zero m), Nat.cast_succ] at h

/-- **The zero modes of the currents of `𝔤𝔩(M|L)` map the singular vectors of `T(A)` to singular vectors.** The
commutator of `X₍ₘ₊₁₎` with `Y₍₀₎` is the mode `m + 1` of the current `[X, Y]` plus a multiple of the mode `m` of the
vacuum, which is zero for `m ≥ 0`. -/
theorem act_zero_mem_twistSingular (x : I × I) {v : (twistFlowModule q hq Ψ g ρ).carrier}
    (hv : v ∈ twistSingular hq Ψ g ρ) :
    (twistFlowModule q hq Ψ g ρ).mod.act 0 (reductionCurr p q Ψ x) v ∈ twistSingular hq Ψ g ρ := by
  have hv' : ∀ (a : I × I) (m : ℕ),
      (twistFlowModule q hq Ψ g ρ).mod.act ((m : ℤ) + 1) ((reductionCurrents p q Ψ).X a) v = 0 :=
    (mem_twistSingular_iff hq ρ).mp hv
  refine (mem_twistSingular_iff hq ρ).mpr fun b m => ?_
  change (twistFlowModule q hq Ψ g ρ).mod.act ((m : ℤ) + 1) ((reductionCurrents p q Ψ).X b)
    ((twistFlowModule q hq Ψ g ρ).mod.act 0 ((reductionCurrents p q Ψ).X x) v) = 0
  -- the commutator formula: only the simple and the double pole contribute
  rw [(twistFlowModule q hq Ψ g ρ).mod.comm_formula ((reductionCurrents p q Ψ).par b)
    ((reductionCurrents p q Ψ).par x), hv' b m, map_zero, smul_zero, zero_add]
  refine finiteSum_eq_zero fun j => ?_
  match j with
  | 0 =>
    simp only [Nat.cast_zero, (reductionCurrents p q Ψ).zero, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, add_zero, sub_zero, hv', smul_zero, Finset.sum_const_zero]
  | 1 =>
    rw [Nat.cast_one, (reductionCurrents p q Ψ).one, map_smul, LinearMap.smul_apply,
      (twistFlowModule q hq Ψ g ρ).mod.vac_ne _ _ (by omega), smul_zero, smul_zero]
  | j + 2 =>
    rw [(reductionCurrents p q Ψ).high b x (j + 2) (by omega), map_zero, LinearMap.zero_apply, smul_zero]

end Singular

/-! ### The line weights and the equivariant maps -/

section Equivalence

variable {K : Type u} [Field K] [Algebra ℚ K] {I J J' : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {q : Fin n} (hq : (q : ℕ) = 0) {Ψ : K} {g : Fin n → ℕ} (ρ : GlRep K (rowParity (n := n) p) J) [Finite J]
  (hg : IsFlowShape q g) {T : Type*} [AddCommGroup T] [Module K T] {O : I × I → Module.End K T}
  {E' : Module.End K T} {P : Submodule K T} {c : ℤ} {θ : (twistFlowModule q hq Ψ g ρ).carrier →ₗ[K] T}
  (hP : ∀ v, θ v ∈ P)
  (hO : ∀ x v, θ ((twistFlowModule q hq Ψ g ρ).mod.act 0 (reductionCurr p q Ψ x) v) = O x (θ v))
  (hE : ∀ v, θ (twistEnergy hq Ψ ρ hg v) = E' (θ v) + (c : K) • θ v)
  (h0 : ∀ v ∈ twistSingular hq Ψ g ρ, θ v = 0 → v = 0) (h1 : ∀ z ∈ P, ∃ v ∈ twistSingular hq Ψ g ρ, θ v = z)

include hP hO hE in
/-- The map `u ↦ ∑_j u_j θ(Φ_j)` of an element `Φ` of the line weight `w` is an equivariant map of the weight
`w - c`. -/
private theorem linearCombination_mem_weightMaps {σ : GlRep K p J'} {w : ℤ} (Φ : twistLineWeight hq Ψ ρ hg σ w) :
    Finsupp.linearCombination K (fun j => θ (Φ.1.1 j)) ∈ weightMaps O E' P σ (w - c) := by
  have h2 : (fun j => θ (Φ.1.1 j)) ∈ weightFamilies O E' σ (w - c) := by
    refine ⟨fun x j => ?_, fun j => ?_⟩
    · -- the zero modes act on the components by `σ`
      have h3 : (twistFlowModule q hq Ψ g ρ).mod.act 0 (reductionCurr p q Ψ x) (Φ.1.1 j) =
          Finsupp.linearCombination K Φ.1.1 (σ.act x j) := (Φ.1.2 x 0 j).trans (ite_eq_left rfl)
      change O x (θ (Φ.1.1 j)) = Finsupp.linearCombination K (fun j => θ (Φ.1.1 j)) (σ.act x j)
      rw [← hO, h3, map_linComb]
    · -- `θ` transforms `E_T` into `E' + c`
      change E' (θ (Φ.1.1 j)) = ((w - c : ℤ) : K) • θ (Φ.1.1 j)
      have h4 := hE (Φ.1.1 j)
      rw [Φ.2 j, map_smul] at h4
      rw [Int.cast_sub]
      exact (eq_sub_of_add_eq h4.symm).trans (sub_smul _ _ _).symm
  obtain ⟨h5, h6, -⟩ := mem_weightFamilies_iff.mp h2
  refine ⟨h5, h6, fun u => ?_⟩
  rw [Finsupp.linearCombination_apply]
  exact Submodule.finsuppSum_mem _ _ _ _ fun j _ => Submodule.smul_mem _ _ (hP _)

include hP hO hE in
/-- The linear map `Φ ↦ (u ↦ ∑_j u_j θ(Φ_j))` from the line weight `w` to the equivariant maps of the weight
`w - c`. -/
private def twistLineWeightMap (σ : GlRep K p J') (w : ℤ) :
    twistLineWeight hq Ψ ρ hg σ w →ₗ[K] weightMaps O E' P σ (w - c) :=
  LinearMap.codRestrict _ ((Finsupp.llift T K K J').toLinearMap ∘ₗ θ.compLeft J' ∘ₗ
    (twistLine q hq Ψ g ρ σ).subtype ∘ₗ (twistLineWeight hq Ψ ρ hg σ w).subtype)
      (linearCombination_mem_weightMaps hq ρ hg hP hO hE)

include hP hO hE in
/-- The values of the map on the basis vectors of `σ` are the vectors `θ(Φ_j)`. -/
private theorem twistLineWeightMap_single {σ : GlRep K p J'} {w : ℤ} (Φ : twistLineWeight hq Ψ ρ hg σ w) (j : J') :
    (twistLineWeightMap hq ρ hg hP hO hE σ w Φ).1 (Finsupp.single j 1) = θ (Φ.1.1 j) := by
  change Finsupp.linearCombination K (fun j => θ (Φ.1.1 j)) (Finsupp.single j 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

include hP hO hE h0 in
/-- The map `Φ ↦ (u ↦ ∑_j u_j θ(Φ_j))` is injective: the components are singular vectors, and `θ` is injective on
them. -/
private theorem twistLineWeightMap_injective (σ : GlRep K p J') (w : ℤ) :
    Function.Injective (twistLineWeightMap hq ρ hg hP hO hE σ w) := by
  refine (injective_iff_map_eq_zero _).mpr fun Φ hΦ => ?_
  have h5 : ∀ j, Φ.1.1 j = 0 := fun j => h0 _ (mem_twistSingular_of_mem_twistLine hq ρ Φ.1.2 j) (by
    rw [← twistLineWeightMap_single hq ρ hg hP hO hE Φ j, hΦ]
    rfl)
  exact Subtype.ext (Subtype.ext (funext h5))

omit [Finite J] in
include hO h0 in
/-- **Singular vectors with equivariant values form a homomorphism.** If `θ(v_j) = f(j)` for singular vectors `v_j` and
an equivariant map `f`, then `(v_j)` is an element of the line space. -/
private theorem mem_twistLine_of_singular {σ : GlRep K p J'} {f : (J' →₀ K) →ₗ[K] T}
    (hf : ∀ x u, f (σ.op x u) = O x (f u)) {v : J' → (twistFlowModule q hq Ψ g ρ).carrier}
    (hv1 : ∀ j, v j ∈ twistSingular hq Ψ g ρ) (hv2 : ∀ j, θ (v j) = f (Finsupp.single j 1)) :
    v ∈ twistLine q hq Ψ g ρ σ := fun x k j => by
  rcases k with _ | k
  · -- the difference of the two sides is a singular vector in the kernel of `θ`
    rw [ite_eq_left rfl]
    change (twistFlowModule q hq Ψ g ρ).mod.act 0 (reductionCurr p q Ψ x) (v j) = _
    have h5 : Finsupp.linearCombination K v (σ.act x j) ∈ twistSingular hq Ψ g ρ :=
      Submodule.finsuppSum_mem _ _ _ _ fun i _ => Submodule.smul_mem _ _ (hv1 i)
    refine sub_eq_zero.mp (h0 _ (sub_mem (act_zero_mem_twistSingular hq ρ x (hv1 j)) h5) ?_)
    rw [map_sub, hO, map_linComb, sub_eq_zero]
    simp only [hv2]
    -- `f` is the linear combination of its values on the basis vectors
    have h6 : Finsupp.linearCombination K (fun i => f (Finsupp.single i 1)) (σ.act x j) = f (σ.act x j) :=
      LinearMap.congr_fun (f := Finsupp.linearCombination K fun i => f (Finsupp.single i 1)) (g := f)
        (Finsupp.lhom_ext' fun i => LinearMap.ext_ring (by
          rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single,
            one_smul])) _
    rw [h6, ← hf, GlRep.op_single, one_smul]
  · rw [ite_eq_right (Nat.succ_ne_zero k), Nat.cast_succ]
    exact (mem_twistSingular_iff hq ρ).mp (hv1 j) x k

include hP hO hE h0 h1 in
/-- The map `Φ ↦ (u ↦ ∑_j u_j θ(Φ_j))` is surjective: for an equivariant map `f` the singular vectors `Φ_j` with
`θ(Φ_j) = f(j)` form an element of the line weight `w`. -/
private theorem twistLineWeightMap_surjective (σ : GlRep K p J') (w : ℤ) :
    Function.Surjective (twistLineWeightMap hq ρ hg hP hO hE σ w) := fun f => by
  have h2 : ∀ x u, f.1 (σ.op x u) = O x (f.1 u) := f.2.1
  have h3 : ∀ u, E' (f.1 u) = ((w - c : ℤ) : K) • f.1 u := f.2.2.1
  have h4 : ∀ u, f.1 u ∈ P := f.2.2.2
  choose v hv1 hv2 using fun j => h1 _ (h4 (Finsupp.single j 1))
  have hΦ := mem_twistLine_of_singular hq ρ hO h0 h2 hv1 hv2
  have hw : (⟨v, hΦ⟩ : twistLine q hq Ψ g ρ σ) ∈ twistLineWeight hq Ψ ρ hg σ w := fun j => by
    change twistEnergy hq Ψ ρ hg (v j) = (w : K) • v j
    -- the difference of the two sides is a singular vector in the kernel of `θ`
    refine sub_eq_zero.mp (h0 _ (sub_mem (twistEnergy_mem_twistSingular hq ρ hg (hv1 j))
      (Submodule.smul_mem _ _ (hv1 j))) ?_)
    rw [map_sub, hE, map_smul, hv2, h3, Int.cast_sub, ← add_smul, sub_add_cancel, sub_self]
  refine ⟨⟨⟨v, hΦ⟩, hw⟩, Subtype.ext (Finsupp.lhom_ext' fun j => LinearMap.ext_ring ?_)⟩
  change (twistLineWeightMap hq ρ hg hP hO hE σ w ⟨⟨v, hΦ⟩, hw⟩).1 (Finsupp.single j 1) = f.1 (Finsupp.single j 1)
  rw [twistLineWeightMap_single]
  exact hv2 j

include hP hO hE h0 h1 in
/-- **The elements of a line weight and the equivariant maps.** Let `θ` be a linear map from `T(A)` to a space `T`
with operators `O_x` for the matrix units and an operator `E'`, with values in the subspace `P`. Suppose that `θ`
transforms the zero modes of the currents of `𝔤𝔩(M|L)` into the operators `O_x` and the energy `E_T` into `E' + c`,
that it is injective on the singular vectors, and that every element of `P` is its value at a singular vector. Then the
elements of the line weight `w` correspond to the equivariant maps of the weight `w - c` from `σ` to `P`, by
`Φ ↦ (u ↦ ∑_j u_j θ(Φ_j))`. This is the analogue of `nonempty_homWeight_equiv` for the module `T(A)`. -/
theorem nonempty_twistLineWeight_equiv_weightMaps (σ : GlRep K p J') (w : ℤ) :
    Nonempty (twistLineWeight hq Ψ ρ hg σ w ≃ₗ[K] weightMaps O E' P σ (w - c)) :=
  ⟨LinearEquiv.ofBijective (twistLineWeightMap hq ρ hg hP hO hE σ w)
    ⟨twistLineWeightMap_injective hq ρ hg hP hO hE h0 σ w, twistLineWeightMap_surjective hq ρ hg hP hO hE h0 h1 σ w⟩⟩

end Equivalence

/-! ### The line weights and the two-sided table -/

variable {K : Type u} [Field K] [Algebra ℚ K] {I J J' : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {q : Fin n} (hq : (q : ℕ) = 0) {Ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) {g : Fin n → ℕ}
  (ρ : GlRep K (rowParity (n := n) p) J) [Finite J] (hg : IsFlowShape q g)

include hΨ

omit hΨ [Fintype I] [Finite J] in
/-- **For `k = 0` the equivariant maps of the two-sided table are the equivariant maps of the weight `w`** from `σ` to
`ρ ⊗ F`: the right block is empty, so the weights of the source vanish. -/
theorem biMaps_rowZero (σ : GlRep K p J') (w : ℤ) :
    biMaps (leftFlow (flowDiagram g) n 0) (rightFlow (flowDiagram g) n 0) ρ σ.rowZero w =
      weightMaps (lineOp (n + 0) (innerRep ρ))
        (modeEnergy (n + 0) p (biFreeDeg I) (flowBlockWeight (leftFlow (flowDiagram g) n 0) ρ))
        (tensorIn (J →₀ K) (letterSpan (commOPE K (linePar (n + 0) p))
          (biModes I (leftFlow (flowDiagram g) n 0) (rightFlow (flowDiagram g) n 0)))) σ w := by
  rw [biMaps, show srcBlockWeight (rightFlow (flowDiagram g) n 0) σ.rowZero = fun _ => 0 from
    funext fun j => by simp [srcBlockWeight], srcWeightMaps_const, Int.add_zero]
  rfl

/-- **The line weight `w` of the line space with the twist is the space of the equivariant maps of the weight
`w - c₀'` of the two-sided table**, `c₀' = (M - L) α(α - 1)/2`. An element `Φ` corresponds to the map
`u ↦ ∑_j u_j θ(Φ_j)`, where `θ` is the twisted leading map (`exists_twistFlowLeading`). -/
theorem nonempty_twistLineWeight_equiv_biMaps (σ : GlRep K p J') (w : ℤ) :
    Nonempty (twistLineWeight hq Ψ ρ hg σ w ≃ₗ[K]
      biMaps (leftFlow (flowDiagram g) n 0) (rightFlow (flowDiagram g) n 0) ρ σ.rowZero (w - twistShift p (g q))) := by
  obtain ⟨θ, hP, hO, hE, h0, h1⟩ := exists_twistFlowLeading hq ρ hΨ hg
  obtain ⟨e⟩ := nonempty_twistLineWeight_equiv_weightMaps (T := TensorProduct K (J →₀ K) (LineFree K (n + 0) p))
    hq ρ hg hP hO hE h0 h1 σ w
  exact ⟨e.trans (LinearEquiv.ofEq _ _ (biMaps_rowZero ρ σ (w - twistShift p (g q))).symm)⟩

variable {l m : YoungDiagram} (hρ : ρ.IsContravariant l) {σ : GlRep K p J'} (hσ : σ.IsContravariant m)
include hρ hσ

/-- **There are no elements of a line weight below the weight of the legs plus `c₀'`.** -/
theorem twistLineWeight_eq_bot {w : ℤ} (hw : w < flowLegsWeight g l m + twistShift p (g q)) :
    twistLineWeight hq Ψ ρ hg σ w = ⊥ := by
  have : CharZero K := algebraRat.charZero K
  have := hσ.finite
  obtain ⟨e⟩ := nonempty_twistLineWeight_equiv_biMaps hq hΨ ρ hg σ w
  -- the table has no equivariant maps of a weight below the weight of the legs
  have h1 := biMaps_eq_bot (exitRow_flowDiagram g) hρ hσ.rowZero (w := w - twistShift p (g q))
    (by rw [biLegsWeight_flowDiagram]; omega)
  refine (Submodule.eq_bot_iff _).mpr fun Φ hΦ => ?_
  have h2 : e ⟨Φ, hΦ⟩ = 0 := Subtype.ext ((Submodule.mem_bot K).mp (h1 ▸ (e ⟨Φ, hΦ⟩).2))
  exact congrArg Subtype.val (e.injective (h2.trans (map_zero e).symm))

/-- **The line weights are finite dimensional**, for `ρ` and `σ` of contravariant types. -/
theorem finiteDimensional_twistLineWeight (w : ℤ) : FiniteDimensional K (twistLineWeight hq Ψ ρ hg σ w) := by
  have : CharZero K := algebraRat.charZero K
  have := hσ.finite
  obtain ⟨e⟩ := nonempty_twistLineWeight_equiv_biMaps hq hΨ ρ hg σ w
  have := finite_biMaps (exitRow_flowDiagram g) hρ hσ.rowZero (w - twistShift p (g q))
  exact Module.Finite.equiv e.symm

/-- **The dimension of the line weight `w_Λ + c₀' + d` is at most the number of the plane partitions** with the legs
`(ν, l, mᵗ)`, `ν = flowDiagram g`, without the box `(L, M, M + n)` and with `d` boxes outside of the legs. -/
theorem finrank_twistLineWeight_le (d : ℕ) :
    Module.finrank K (twistLineWeight hq Ψ ρ hg σ (flowLegsWeight g l m + twistShift p (g q) + d)) ≤
      Nat.card {T : AvoidStates (legs ![flowDiagram g, l, m.transpose]) (hookBox p n) // T.1.size = d} := by
  have : CharZero K := algebraRat.charZero K
  have := hσ.finite
  obtain ⟨e⟩ := nonempty_twistLineWeight_equiv_biMaps hq hΨ ρ hg σ
    (flowLegsWeight g l m + twistShift p (g q) + d)
  -- the bound of the two-sided table for `k = 0`
  have h1 := finrank_biMaps_le (exitRow_flowDiagram g) hρ hσ.rowZero d
  rw [biLegsWeight_flowDiagram] at h1
  rw [e.finrank_eq, add_sub_right_comm, add_sub_cancel_right]
  refine h1.trans_eq ?_
  -- the box `(L, 0 + M, 0 + M + n)` of the table is `(L, M, M + n)`
  rw [hookBox, Nat.zero_add]

end Hook

end W1Infinity.BRST
