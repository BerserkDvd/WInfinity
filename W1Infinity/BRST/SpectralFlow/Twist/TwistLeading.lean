module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistBasis
public import W1Infinity.BRST.SpectralFlow.Twist.TwistCoinvFree
public import W1Infinity.BRST.SpectralFlow.Twist.TwistNeg
public import W1Infinity.BRST.SpectralFlow.Twist.TwistIntegrable
public import W1Infinity.BRST.SpectralFlow.Twist.TwistLineCohomology
public import W1Infinity.BRST.SpectralFlow.Count.BiCount
public import W1Infinity.BRST.Representations.LocalDuality
public import W1Infinity.BRST.Cohomology.SquareZero
public import W1Infinity.BRST.Twisting.CoinvBasis
public import W1Infinity.BRST.LineOperators.LeadingTerms.SingularIntegrable

/-!
# The leading terms of the modules with the twist

Let `Ψ` be irrational, `q = 0`, `g` a flow with `IsFlowShape q g`, `α = g q`, and `ρ` finite dimensional. The closed
vectors are described by their leading terms (`flowLeading`). On the twist `T(A)` of the reduction `A` there is
no rank induction (the rank of `e^{-K} w` is not bounded below), so the leading terms are obtained from the bases of
`A` and of `T(A)` by linear algebra. This file treats the side of `T(A)`; the twisted leading map is assembled in
`TwistLeadingMap` (`exists_twistLeadingMap`, `exists_twistFlowLeading`).

* `twistSingular`, `twistCreationSpan`: the singular vectors of `T(A)` for the currents of `𝔤𝔩(M|L)` (annihilated by
  the modes `X₍ₘ₎`, `m ≥ 1`), and the span `𝔤̂T(A)` of the vectors `X₍ₘ₎v`, `m < 0`.
* `isCompl_twistSingular`: **the singular decomposition** `T(A) = T(A)^sing ⊕ 𝔤̂T(A)`.
* `twistEnergy_mem_twistSingular`, `twistCharge_mem_twistSingular`: the energy `E_T` and the charge `C_T` preserve the
  singular vectors.
* `exists_twistCoinvBasis`: **the coinvariants of `T(A)`**: there is a family of joint eigenvectors of `E_T` and `C_T`
  whose classes form a basis of `T(A)/𝔤̂T(A)`.
* `exists_closedFlow_basis_freeWords`: a basis `b · v_ω` of the closed vectors (`exists_closedFlow_basis_eigen`) with
  the words `ω` given: all words in the free letters outside `𝔟` (`freeWords`).
* `exists_twistInclusion`: **the twist `τ : T(A) → T(V)` of the inclusion of the closed vectors** into the affine
  algebra `V` of `𝔭` with the letters. It commutes with the modes of the currents of `𝔤𝔩(M|L)` and with the energies,
  and maps `e^{-k} [x]` to `e^{-k} x`.
* `twistCreationSpan_eq_towerCreationSpan`: `𝔤̂T(A)` is the span of the images of the creation modes of the currents
  (`Twisting.towerCreationSpan`).
* `twistCoinv_basis`: **the coinvariants of `T(A)` for a basis of the closed vectors**: the classes of the vectors
  `e^{-(K+1)} [a · v_ω]` form a basis of `T(A)/𝔤̂T(A)`, where `a` runs over the words in the letters of `𝔞` that are
  not inverted.

*Proofs.* `isCompl_twistSingular`: `T(A)` is the subspace `0 × T(A)` of the square-zero extension
`HookReduction ⋉ T(A)`, built with the translation operator `T_N = ω₍₀₎` of `T(A)` (`twistTranslation`). The currents
of `𝔤𝔩(M|L)` act on the extension integrably (`integrableSquareZero`, from the grading of the reduction and from
`twistIntegrable`), and their modes act on `0 × T(A)` as on `T(A)` (`SquareZero.prod_inl_inr`). So the decomposition of
a stable subspace into a singular vector and a combination of vectors `X₍ₘ₎u`, `m < 0`
(`exists_singular_add_of_integrable`), and the vanishing of the singular vectors in the image of the creation modes
(`eq_zero_of_singular_of_integrable`) apply to `0 × T(A)`.

`exists_twistCoinvBasis`: `[E_T, X₍ₘ₎] = -m X₍ₘ₎` and `[C_T, X₍ₘ₎] = 0`, so `E_T` and `C_T` preserve the singular
vectors. `T(A)` is spanned by joint eigenvectors of `E_T` and `C_T`, so the singular vectors are spanned by the singular
joint eigenvectors (`le_iSup_inf`). A linearly independent subset of these that spans the singular vectors
(`exists_linearIndependent`) is a basis of the singular vectors, and the quotient map to `T(A)/𝔤̂T(A)` is an
isomorphism on the singular vectors, a complement of `𝔤̂T(A)`.

`exists_closedFlow_basis_freeWords`: the proof of `exists_closedFlow_basis_eigen`, with the set of the words named.

`exists_twistInclusion`: the map `[x] ↦ x` from the reduction to `V` (`closedFlowIncl`) intertwines the modes of
the class `[c]` of a closed vector `c` of the affine algebra of `𝔭` with the modes of `c` (`closedFlowIncl_act`); in
particular those of `reductionCurr x = [innerCurr x]` and of the data `[Ê_{u,r₀}]` and `Ê_{u,r₀}` of the two twists,
which correspond (`forall₂_classRel_twistData`). Its map of the towers is `τ` (`Twisting.towerMap` in `TowerMaps`); it
intertwines the modes (`towerMap_act`) and maps `e^{-k} [x]` to `e^{-k} x` (`towerMap_towerDiv`).
The two energies are the extensions along the towers of `flowEnergy` and of `flowLineEnergy`, which `[x] ↦ x`
intertwines (`closedFlowIncl_comp_flowEnergy`), so `τ` intertwines their extensions (`Twisting.towerMap_towerOp`).

`twistCoinv_basis`: the reduction satisfies the hypotheses `IsCoinvFree` of `CoinvBasis` for the twist data, with the
creation modes of the currents, the words in their letters in PBW order, and the classes `[a · v_ω]`
(`isCoinvFree_flowBundled` in `TwistCoinvFree`). The classes form a basis by `IsCoinvFree.linearIndependent_coinv` and
`IsCoinvFree.span_coinv`, since `towerCreationSpan` is `𝔤̂T(A)`.
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open Cohomology (SquareZero integrableSquareZero)
open scoped TensorProduct

variable {K : Type u} [Field K] [Algebra ℚ K] {I J : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {q : Fin n} (hq : (q : ℕ) = 0) (Ψ : K) (g : Fin n → ℕ) (ρ : GlRep K (rowParity (n := n) p) J) [Finite J]

/-- **The singular vectors of `T(A)`**: the vectors that are annihilated by the modes `X₍ₘ₎`, `m ≥ 1`, of the currents
of `𝔤𝔩(M|L)` of the reduction. -/
def twistSingular : Submodule K (twistFlowModule q hq Ψ g ρ).carrier :=
  ⨅ (a : I × I) (m : ℕ), LinearMap.ker ((twistFlowModule q hq Ψ g ρ).mod.act ((m : ℤ) + 1) (reductionCurr p q Ψ a))

/-- **The span of the vectors `X₍ₘ₎v`**, `m < 0`, of the currents of `𝔤𝔩(M|L)` in `T(A)`. -/
def twistCreationSpan : Submodule K (twistFlowModule q hq Ψ g ρ).carrier :=
  Submodule.span K {v | ∃ (a : I × I) (m : ℤ) (u : (twistFlowModule q hq Ψ g ρ).carrier), m < 0 ∧
    v = (twistFlowModule q hq Ψ g ρ).mod.act m (reductionCurr p q Ψ a) u}

variable {Ψ g} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) (hg : IsFlowShape q g)

/-! ### The square-zero extension -/

section SquareZeroExt

variable (g)

/-- The square-zero extension `HookReduction ⋉ T(A)`, with the translation operator `ω₍₀₎` of `T(A)`. -/
private abbrev singExt : Type u :=
  SquareZero (twistFlowModule q hq Ψ g ρ).mod (twistFlowModule q hq Ψ g ρ).sign (twistTranslation hq hΨ ρ)
    (twistTranslation_comm hq hΨ ρ)

/-- The currents of `𝔤𝔩(M|L)` in the square-zero extension. -/
private abbrev singExtCurrents :=
  (reductionCurrents p q Ψ).map (SquareZero.inl (twistFlowModule q hq Ψ g ρ).mod (twistFlowModule q hq Ψ g ρ).sign
    (twistTranslation hq hΨ ρ) (twistTranslation_comm hq hΨ ρ))

/-- The map `x ↦ (0, x)` from `T(A)` to the square-zero extension. -/
private abbrev singInr : (twistFlowModule q hq Ψ g ρ).carrier →ₗ[K] singExt hq g ρ hΨ :=
  SquareZero.inr (twistFlowModule q hq Ψ g ρ).mod (twistFlowModule q hq Ψ g ρ).sign (twistTranslation hq hΨ ρ)
    (twistTranslation_comm hq hΨ ρ)

omit [Finite J] in
/-- The modes of the currents act on `0 × T(A)` as on `T(A)`. -/
private theorem prod_singInr (a : I × I) (m : ℤ) (x : (twistFlowModule q hq Ψ g ρ).carrier) :
    prod (𝕜 := K) m ((singExtCurrents hq g ρ hΨ).X a) (singInr hq g ρ hΨ x) =
      singInr hq g ρ hΨ ((twistFlowModule q hq Ψ g ρ).mod.act m (reductionCurr p q Ψ a) x) :=
  SquareZero.prod_inl_inr _ _ _ _ m _ x

omit [Finite J] in
private theorem singInr_injective : Function.Injective (singInr hq g ρ hΨ) := fun _ _ h => congrArg Prod.snd h

omit [Finite J] in
/-- The singular vectors of `0 × T(A)` are those of `T(A)`. -/
private theorem mem_singularVectors_singInr {x : (twistFlowModule q hq Ψ g ρ).carrier} :
    singInr hq g ρ hΨ x ∈ singularVectors (singExtCurrents hq g ρ hΨ) ↔ x ∈ twistSingular hq Ψ g ρ := by
  rw [mem_singularVectors, twistSingular]
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, prod_singInr]
  refine forall_congr' fun a => forall_congr' fun m => ?_
  exact ⟨fun h => singInr_injective hq g ρ hΨ (h.trans (map_zero _).symm), fun h => by rw [h, map_zero]⟩

omit [Finite J] in
/-- The subspace `0 × T(A)` is stable under the modes of the currents. -/
private theorem stab_range_singInr (a : I × I) :
    (singExtCurrents hq g ρ hΨ).X a ∈ Cohomology.stab (LinearMap.range (singInr hq g ρ hΨ)) := by
  rintro m _ ⟨x, rfl⟩
  exact ⟨_, (prod_singInr hq g ρ hΨ a m x).symm⟩

omit [Finite J] in
/-- The span of the vectors `X₍ₘ₎u`, `m < 0`, `u ∈ 0 × T(A)`, is `0 × 𝔤̂T(A)`. -/
private theorem creationSpan_range_singInr :
    creationSpan (singExtCurrents hq g ρ hΨ) (LinearMap.range (singInr hq g ρ hΨ)) =
      (twistCreationSpan hq Ψ g ρ).map (singInr hq g ρ hΨ) := by
  refine le_antisymm (creationSpan_le fun a m hm _ ⟨x, hx⟩ => ?_) ?_
  · rw [← hx, prod_singInr]
    exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨a, m, x, hm, rfl⟩)
  · rw [twistCreationSpan, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨a, m, u, hm, rfl⟩, rfl⟩
    rw [← prod_singInr]
    exact prod_mem_creationSpan a hm ⟨u, rfl⟩

end SquareZeroExt

include hΨ hg

/-- **The singular decomposition**: `T(A)` is the direct sum of its singular vectors and of the span of the
vectors `X₍ₘ₎v`, `m < 0`. -/
theorem isCompl_twistSingular : IsCompl (twistSingular hq Ψ g ρ) (twistCreationSpan hq Ψ g ρ) := by
  have hs := Cohomology.GlSuper.isShift_glForm K p (Ψ - 1)
  -- the currents act integrably on the square-zero extension
  have hI := integrableSquareZero (reductionCurrents p q Ψ) (twistFlowModule q hq Ψ g ρ).sign
    (twistTranslation hq hΨ ρ) (twistTranslation_comm hq hΨ ρ) _ ((reductionGraded p q Ψ).integrable _)
    (twistIntegrable hq hΨ ρ hg)
  have hΨ' := sub_one_irrational hΨ
  constructor
  · -- a vector in both spaces is a singular vector in the image of the creation modes
    refine Submodule.disjoint_def.mpr fun x hx hx' => singInr_injective hq g ρ hΨ ?_
    rw [map_zero]
    refine eq_zero_of_singular_of_integrable hΨ' hs hI
      (mem_singularVectors.mp ((mem_singularVectors_singInr hq g ρ hΨ).mpr hx)) ?_
    refine creationSpan_le_creationImage (LinearMap.range (singInr hq g ρ hΨ)) ?_
    rw [creationSpan_range_singInr]
    exact Submodule.mem_map_of_mem hx'
  · -- the decomposition of the vectors of the stable subspace `0 × T(A)`
    refine codisjoint_iff.mpr (eq_top_iff.mpr fun x _ => ?_)
    obtain ⟨s, ⟨s', rfl⟩, hs', t, ht, he⟩ := exists_singular_add_of_integrable hΨ' hs hI
      (stab_range_singInr hq g ρ hΨ) (LinearMap.mem_range_self (singInr hq g ρ hΨ) x)
    rw [creationSpan_range_singInr] at ht
    obtain ⟨t', ht', rfl⟩ := ht
    rw [← map_add] at he
    rw [singInr_injective hq g ρ hΨ he]
    exact Submodule.add_mem_sup ((mem_singularVectors_singInr hq g ρ hΨ).mp hs') ht'

omit hΨ in
/-- **The energy `E_T` preserves the singular vectors**, since `[E_T, X₍ₘ₎] = -m X₍ₘ₎`. -/
theorem twistEnergy_mem_twistSingular {v : (twistFlowModule q hq Ψ g ρ).carrier} (hv : v ∈ twistSingular hq Ψ g ρ) :
    twistEnergy hq Ψ ρ hg v ∈ twistSingular hq Ψ g ρ := by
  simp only [twistSingular, Submodule.mem_iInf, LinearMap.mem_ker] at hv ⊢
  intro a m
  have h := twistEnergy_act_reductionCurr hq Ψ ρ hg a ((m : ℤ) + 1) v
  rw [hv a m, map_zero, eq_comm, sub_eq_zero] at h
  rw [h, smul_zero]

omit hΨ hg [Finite J] in
/-- **The charge `C_T` preserves the singular vectors**, since `[C_T, X₍ₘ₎] = 0`. -/
theorem twistCharge_mem_twistSingular {v : (twistFlowModule q hq Ψ g ρ).carrier} (hv : v ∈ twistSingular hq Ψ g ρ) :
    twistCharge hq Ψ ρ v ∈ twistSingular hq Ψ g ρ := by
  simp only [twistSingular, Submodule.mem_iInf, LinearMap.mem_ker] at hv ⊢
  intro a m
  rw [← twistCharge_act_reductionCurr hq Ψ ρ a ((m : ℤ) + 1) v, hv a m, map_zero]

/-- **The coinvariants of `T(A)` have a basis of joint eigenvectors**: there is a family of vectors of `T(A)` that are
joint eigenvectors of `E_T` and `C_T` with integral eigenvalues, whose classes form a basis of `T(A)/𝔤̂T(A)`. -/
theorem exists_twistCoinvBasis : ∃ (ι : Type u) (f : ι → (twistFlowModule q hq Ψ g ρ).carrier),
    (∀ i, ∃ d c : ℤ, twistEnergy hq Ψ ρ hg (f i) = (d : K) • f i ∧ twistCharge hq Ψ ρ (f i) = (c : K) • f i) ∧
      LinearIndependent K (fun i => Submodule.Quotient.mk (p := twistCreationSpan hq Ψ g ρ) (f i)) ∧
        Submodule.span K (Set.range fun i => Submodule.Quotient.mk (p := twistCreationSpan hq Ψ g ρ) (f i)) = ⊤ := by
  have : CharZero K := algebraRat.charZero K
  have hc := isCompl_twistSingular hq ρ hΨ hg
  set S := twistSingular hq Ψ g ρ
  set E := twistEnergy hq Ψ ρ hg
  set C := twistCharge hq Ψ ρ
  -- the singular vectors are the sum of their intersections with the joint eigenspaces
  have hle : S ≤ ⨆ l : ℤ × ℤ, S ⊓ Cohomology.GlSuper.jointEigen E C l.1 l.2 :=
    Cohomology.le_iSup_inf (D := fun b : Bool => if b then E else C)
      (μ := fun (l : ℤ × ℤ) (b : Bool) => if b then ((l.1 : ℤ) : K) else ((l.2 : ℤ) : K))
      (fun l l' h => Prod.ext (Int.cast_injective (congrFun h true)) (Int.cast_injective (congrFun h false)))
      (fun l x hx b => by
        cases b
        · exact Module.End.mem_eigenspace_iff.mp hx.2
        · exact Module.End.mem_eigenspace_iff.mp hx.1)
      (by rw [iSup_prod]; exact iSup_jointEigen_twistEnergy hq Ψ ρ hg)
      (fun b x hx => by
        cases b
        · exact twistCharge_mem_twistSingular hq ρ hx
        · exact twistEnergy_mem_twistSingular hq ρ hg hx)
  -- a linearly independent set of singular joint eigenvectors that spans the singular vectors
  let s : Set (twistFlowModule q hq Ψ g ρ).carrier :=
    {v | v ∈ S ∧ ∃ d c : ℤ, E v = (d : K) • v ∧ C v = (c : K) • v}
  have hspan : Submodule.span K s = S := by
    refine le_antisymm (Submodule.span_le.mpr fun v hv => hv.1) (hle.trans (iSup_le fun l x hx => ?_))
    exact Submodule.subset_span ⟨hx.1, l.1, l.2, Module.End.mem_eigenspace_iff.mp hx.2.1,
      Module.End.mem_eigenspace_iff.mp hx.2.2⟩
  obtain ⟨b, hbs, hbspan, hbli⟩ := exists_linearIndependent K s
  have hb : Submodule.span K (Set.range ((↑) : b → (twistFlowModule q hq Ψ g ρ).carrier)) = S := by
    rw [Subtype.range_coe, hbspan, hspan]
  refine ⟨b, (↑), fun i => (hbs i.2).2, ?_, ?_⟩
  · -- the quotient map is injective on the singular vectors
    exact hbli.map (f := (twistCreationSpan hq Ψ g ρ).mkQ) (by rw [hb, Submodule.ker_mkQ]; exact hc.disjoint)
  · -- the singular vectors and `𝔤̂T(A)` span `T(A)`
    have h1 : Submodule.span K (Set.range fun i : b => Submodule.Quotient.mk (p := twistCreationSpan hq Ψ g ρ)
        (i : (twistFlowModule q hq Ψ g ρ).carrier)) = S.map (twistCreationSpan hq Ψ g ρ).mkQ := by
      rw [← hb, Submodule.map_span, ← Set.range_comp]
      rfl
    rw [h1, Submodule.map_mkQ_eq_top]
    exact hc.symm.sup_eq_top

/-! ### The closed vectors indexed by the free words -/

include hq in
/-- **A basis of the closed vectors indexed by the free words.** Let `Ψ` be irrational, `q = 0` and `g` a flow with
`IsFlowShape`. There are a decomposition `g = g' + c` with `IsFlow g'`, an injective map `g₀` of the letters to a linear
order, and closed vectors `v_ω`, one for every word `ω = (s, j)` in the free letters outside `𝔟` in the order of `g₀`
(`freeWords`), that are eigenvectors of the energy and the charge with the eigenvalues of the word `s m_j₍₋₁₎|0⟩` and
differ from the word by a vector of smaller rank, such that for every strict linear order of the letters the vectors
`b · v_ω`, `b` a word in PBW order in the letters of `𝔟`, form a basis of the closed vectors. This is
`exists_closedFlow_basis_eigen` with the set of the words given. -/
theorem exists_closedFlow_basis_freeWords :
    ∃ (g' : Fin n → ℕ) (c : ℕ), IsFlow p q g' ∧ g = (fun i => g' i + c) ∧
      ∃ (γ : Type) (_ : LinearOrder γ) (g₀ : Letter (Neg I q ⊕ J) → γ), Function.Injective g₀ ∧
      ∃ v : freeWords K J p q Ψ g' g₀ → NegExt q Ψ ρ, (∀ ω, v ω ∈ closedFlow q g Ψ ρ) ∧
        (∀ ω, flowLineEnergy q g Ψ ρ (v ω) = (wordDeg (flowLineDeg q g ρ) (weylList ω.1.1 ω.1.2) : K) • v ω) ∧
        (∀ ω, chargeExt q Ψ ρ (v ω) =
          ((((weylList ω.1.1 ω.1.2).map fun y => letterCharge K q ρ y.1).sum : ℤ) : K) • v ω) ∧
        (∀ ω, v ω - Voa.word ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (weylList ω.1.1 ω.1.2) ∈
          rankLT ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (negFlowRank q ρ)
            (wordRank (fun x => flowRank I q (.inl x)) ω.1.1 + flowLetterRank q ρ ω.1.2)) ∧
        ∀ (lt : Neg I q × ℤ → Neg I q × ℤ → Prop) [IsStrictTotalOrder (Neg I q × ℤ) lt],
          LinearIndependent K (fun bω : {l : List (Neg I q × ℤ) // (∀ y ∈ l, y ∈ borelLetters q) ∧
              IsPBWWord (negOPE p q Ψ) lt l} × freeWords K J p q Ψ g' g₀ => negWordOp q Ψ ρ bω.1.1 (v bω.2)) ∧
            Submodule.span K (Set.range fun bω : {l : List (Neg I q × ℤ) // (∀ y ∈ l, y ∈ borelLetters q) ∧
              IsPBWWord (negOPE p q Ψ) lt l} × freeWords K J p q Ψ g' g₀ => negWordOp q Ψ ρ bω.1.1 (v bω.2)) =
              closedFlow q g Ψ ρ := by
  classical
  obtain ⟨g', c, hg', rfl⟩ := hg.exists_add (p := p)
  obtain ⟨γ, _, g₀, hg₀⟩ : ∃ (γ : Type) (_ : LinearOrder γ) (g₀ : Letter (Neg I q ⊕ J) → γ),
      Function.Injective g₀ :=
    ⟨Letter (Neg I q ⊕ J), WellOrderingRel.isWellOrder.linearOrder, id, Function.injective_id⟩
  refine ⟨g', c, hg', rfl, γ, inferInstance, g₀, hg₀, ?_⟩
  -- the closed lifts of the words in free letters
  have hlift := fun ω : freeWords K J p q Ψ g' g₀ =>
    exists_closed_lift Ψ ρ hg' c ω.1.2 ω.1.1 fun y hy => ⟨(ω.2.1 y hy).1, (ω.2.1 y hy).2.2⟩
  choose v hv1 hv2 hv3 hv4 using hlift
  have hΩ : ∀ ω ∈ freeWords K J p q Ψ g' g₀, (∀ y ∈ ω.1, y.2 < 0 ∧ y ∉ borelLetters q) ∧
      ω.1.IsChain (OutsideRel (negOPE p q Ψ) g₀) := fun ω hω =>
    ⟨fun y hy => ⟨(hω.1 y hy).1, (hω.1 y hy).2.1⟩, hω.2⟩
  refine ⟨v, hv1, hv3, hv4, hv2, fun lt _ => ⟨linearIndependent_negWordOp q Ψ ρ hg₀ hΩ hv2 lt, ?_⟩⟩
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨bω, rfl⟩
    exact negWordOp_mem_closedFlow q Ψ ρ hq bω.1.2.1 (hv1 bω.2)
  -- the vectors `b · v_ω` for all words `b` in the letters of `𝔟` span, and they are combinations of PBW words
  refine (closedFlow_le_span q Ψ ρ hΨ hq hg' c hv1 hv2 fun ω =>
    ⟨wordDeg (flowLineDeg q (fun i => g' i + c) ρ) (weylList ω.1.1 ω.1.2) +
      ((g' q + c : ℕ) : ℤ) * ((weylList ω.1.1 ω.1.2).map fun y => letterCharge K q ρ y.1).sum, ?_⟩).trans
        (Submodule.span_le.mpr ?_)
  · rw [gradingOp, LinearMap.add_apply, LinearMap.smul_apply, hv3, hv4, smul_smul, ← add_smul]
    congr 1
    push_cast
    ring
  · rintro _ ⟨lω, rfl⟩
    refine Submodule.span_mono ?_ (negWordOp_mem_span_pbw q Ψ ρ lt (v lω.2) lω.1.2)
    rintro _ ⟨b, rfl⟩
    exact ⟨(b, lω.2), rfl⟩

/-! ### The twist of the inclusion -/

section Inclusion

omit hΨ hg [Finite J] in
/-- **The twist data of the reduction and of the affine algebra of `𝔭` correspond**: `([Ê_{u,r₀}], g q - m)` and
`(Ê_{u,r₀}, g q - m)`. -/
theorem forall₂_classRel_twistData :
    List.Forall₂ (Twisting.DatumRel (ClassRel p q Ψ)) (twistData p q Ψ hq g) (negTwistData q Ψ g) := by
  rw [twistData, negTwistData]
  refine Twisting.forall₂_flatMap _ fun u _ => ?_
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact List.forall₂_same.mpr fun i _ => ⟨⟨⟨rootCurr p q Ψ u.1, rootCurr_mem p q Ψ hq u.1⟩, rfl, rfl⟩, rfl⟩

omit hΨ in
/-- **The map `[x] ↦ x` intertwines the energies** `flowEnergy` and `flowLineEnergy`. -/
theorem closedFlowIncl_comp_flowEnergy :
    closedFlowIncl Ψ ρ hg ∘ₗ flowEnergy Ψ ρ hg = flowLineEnergy q g Ψ ρ ∘ₗ closedFlowIncl Ψ ρ hg := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨x, rfl⟩ := (closedFlowEquiv Ψ ρ hg).surjective v
  rw [closedFlowEquiv_apply, LinearMap.comp_apply, LinearMap.comp_apply, flowEnergy_closedFlowClass,
    closedFlowIncl_closedFlowClass, closedFlowIncl_closedFlowClass]
  rfl

omit hΨ in
/-- **The twist of the inclusion of the closed vectors.** Let `q = 0` and `g` a flow with `IsFlowShape`. There is a
linear map `τ` from `T(A)` to the twist `T(V)` of the affine algebra of `𝔭` with the letters that

* transforms every mode of the currents of `𝔤𝔩(M|L)` of the reduction into the mode of the current `innerCurr` of the
  affine algebra of `𝔭`;
* transforms the energy `E_T` of `T(A)` into the energy `E_T` of `T(V)`;
* maps the vector `e^{-k} [x]` of a closed vector `x` to the vector `e^{-k} x` of `T(V)`.

It is the map of the towers (`Twisting.towerMap`) of the map `[x] ↦ x` (`closedFlowIncl`). -/
theorem exists_twistInclusion :
    ∃ τ : (twistFlowModule q hq Ψ g ρ).carrier →ₗ[K] (twistNegModule q g Ψ ρ).carrier,
      (∀ (x : I × I) (m : ℤ) v, τ ((twistFlowModule q hq Ψ g ρ).mod.act m (reductionCurr p q Ψ x) v) =
        (twistNegModule q g Ψ ρ).mod.act m (innerCurr p q Ψ x) (τ v)) ∧
      (∀ v, τ (twistEnergy hq Ψ ρ hg v) = twistNegEnergy g Ψ ρ hq (τ v)) ∧
      ∀ (k : Fin (twistData p q Ψ hq g).length → ℕ) (x : closedFlow q g Ψ ρ),
        τ (twistVector hq Ψ ρ k x) = Twisting.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ)
          (k ∘ Fin.cast (length_negTwistData q Ψ hq g)) x.1 := by
  refine ⟨Twisting.towerMap (ClassRel p q Ψ) (twistData p q Ψ hq g) (negTwistData q Ψ g) (flowBundled q g Ψ ρ)
    (negBundled q g Ψ ρ) (closedFlowIncl Ψ ρ hg) (fun _ _ hab m v => closedFlowIncl_act Ψ ρ hg hab m v)
    (forall₂_classRel_twistData hq), fun x m v => ?_, fun v => ?_, fun k x => ?_⟩
  · -- the currents are pairs `([Ê_ab], Ê_ab)`
    exact Twisting.towerMap_act _ _ _ _ _ _ _ _ _ _ ⟨⟨innerCurr p q Ψ x, innerCurr_mem p q Ψ x⟩, rfl, rfl⟩ m v
  · -- both energies are extensions along the towers of energies that `[x] ↦ x` intertwines
    exact Twisting.towerMap_towerOp _ _ _ _ _ _ _ _ _ _ _ _ _ _ (closedFlowIncl_comp_flowEnergy ρ hg) v
  · refine (Twisting.towerMap_towerDiv _ _ _ (flowBundled q g Ψ ρ) (negBundled q g Ψ ρ) _ _ _ k
      (closedFlowClass q g Ψ ρ x)).trans ?_
    exact congrArg (Twisting.towerDiv (negTwistData q Ψ g) (negBundled q g Ψ ρ)
      (k ∘ Fin.cast (length_negTwistData q Ψ hq g))) (closedFlowIncl_closedFlowClass Ψ ρ hg x)

end Inclusion

/-! ### The coinvariants -/

omit hΨ hg [Finite J] in
/-- **The span `𝔤̂T(A)` is the span of the images of the creation modes of the currents of `𝔤𝔩(M|L)`**
(`Twisting.towerCreationSpan` for the modes of `glCreation`). -/
theorem twistCreationSpan_eq_towerCreationSpan :
    twistCreationSpan hq Ψ g ρ =
      Twisting.towerCreationSpan (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) (glCreation p q Ψ) := by
  -- the two generating sets agree
  show Submodule.span K {v : (Twisting.twistTower (twistData p q Ψ hq g) (flowBundled q g Ψ ρ)).carrier |
      ∃ (a : I × I) (m : ℤ) (u : (Twisting.twistTower (twistData p q Ψ hq g) (flowBundled q g Ψ ρ)).carrier),
        m < 0 ∧ v = (Twisting.twistTower (twistData p q Ψ hq g) (flowBundled q g Ψ ρ)).mod.act m
          (reductionCurr p q Ψ a) u} = Submodule.span K _
  congr 1
  ext w
  constructor
  · rintro ⟨a, m, u, hm, rfl⟩
    exact ⟨(reductionCurr p q Ψ a, m), ⟨a, m, hm, rfl⟩, u, rfl⟩
  · rintro ⟨c, ⟨a, m, hm, rfl⟩, u, rfl⟩
    exact ⟨a, m, u, hm, rfl⟩

omit hΨ in
/-- **The coinvariants of `T(A)` for a basis of the closed vectors.** Let `q = 0` and `g` a flow with `IsFlowShape`. Let
`v_ω`, `ω ∈ Ω`, be closed vectors such that for every strict linear order of the letters the vectors `b · v_ω`, `b` a
word in PBW order in the letters of `𝔟`, form a basis of the closed vectors. Then for every strict linear order `lt` the
classes of the vectors `e^{-(K+1)} [a · v_ω]` form a basis of `T(A)/𝔤̂T(A)`, where `K` runs over the exponents of the
inverted letters and `a` over the words in PBW order for `lt` in the letters of `𝔞` that are not inverted
(`TwistIndex`).

The reduction satisfies the hypotheses `IsCoinvFree` for the twist data (`isCoinvFree_flowBundled`), and the classes
form a basis by `IsCoinvFree.linearIndependent_coinv` and `IsCoinvFree.span_coinv`. -/
theorem twistCoinv_basis (Ω : Set (List (Neg I q × ℤ) × J)) (v : Ω → NegExt q Ψ ρ)
    (hvc : ∀ ω, v ω ∈ closedFlow q g Ψ ρ)
    (hb : ∀ (lt : Neg I q × ℤ → Neg I q × ℤ → Prop) [IsStrictTotalOrder (Neg I q × ℤ) lt],
      LinearIndependent K (fun bω : {l : List (Neg I q × ℤ) // (∀ y ∈ l, y ∈ borelLetters q) ∧
          IsPBWWord (negOPE p q Ψ) lt l} × Ω => negWordOp q Ψ ρ bω.1.1 (v bω.2)) ∧
        Submodule.span K (Set.range fun bω : {l : List (Neg I q × ℤ) // (∀ y ∈ l, y ∈ borelLetters q) ∧
          IsPBWWord (negOPE p q Ψ) lt l} × Ω => negWordOp q Ψ ρ bω.1.1 (v bω.2)) = closedFlow q g Ψ ρ)
    (lt : Neg I q × ℤ → Neg I q × ℤ → Prop) [IsStrictTotalOrder (Neg I q × ℤ) lt] :
    LinearIndependent K (fun i : TwistIndex (p := p) g hq Ψ lt Ω =>
      Submodule.Quotient.mk (p := twistCreationSpan hq Ψ g ρ) (twistVector hq Ψ ρ (i.1 + 1)
        ⟨negWordOp q Ψ ρ i.2.1.1 (v i.2.2), negWordOp_mem_closedFlow q Ψ ρ hq
          (fun y hy => otherRootLetters_subset q g (i.2.1.2.1 y hy)) (hvc i.2.2)⟩)) ∧
    Submodule.span K (Set.range fun i : TwistIndex (p := p) g hq Ψ lt Ω =>
      Submodule.Quotient.mk (p := twistCreationSpan hq Ψ g ρ) (twistVector hq Ψ ρ (i.1 + 1)
        ⟨negWordOp q Ψ ρ i.2.1.1 (v i.2.2), negWordOp_mem_closedFlow q Ψ ρ hq
          (fun y hy => otherRootLetters_subset q g (i.2.1.2.1 y hy)) (hvc i.2.2)⟩)) = ⊤ := by
  have h := twistCoinv_towerCreationSpan hq Ω v hvc lt hg hb
  rwa [← twistCreationSpan_eq_towerCreationSpan hq ρ] at h

end W1Infinity.BRST.Hook
