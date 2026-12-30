module

public import VertexAlgebraTools.BRST.TensorCoefficients
public import VertexAlgebraTools.OperatorProducts.TensorEvaluations

/-!
# The invariants as families of vectors

Let `NA ⊆ A` be a module of the matter algebra with the currents `X`, and let `μ` be a finite dimensional representation
of `𝔤` with the basis `m_j`, on which the basis elements of `𝔤` act by `x_a m_j = ∑_i ρ(a)_ji m_i`. By the theorem in
`VertexAlgebraTools.BRST.Coefficients` the BRST cohomology with coefficients in `NA ⊗ V_μ` in the ghost number zero
is the space of the invariants in `NA ⊗ μ`. This file describes the invariants by their coordinates in the basis `m_j`.

* `invFamilies X NA ρ` is the space of the families of vectors `Φ_j ∈ NA` with

      X_a₍ₙ₎Φ_j = 0 for n ≥ 1,     X_a₍₀₎Φ_i + ∑_j ρ(a)_ji (-1)^{|a||Φ_j|} Φ_j = 0.

  Here `signTwist |a|` is the operator `v ↦ (-1)^{|a||v|}v`. Up to signs these families are the homomorphisms of
  representations of `𝔤` from the dual of `μ` to the space of the vectors of `NA` that are annihilated by the positive
  modes of the currents.
* `familyVec m Φ` is the vector `∑_j Φ_j ⊗ m_j ⊗ 1` of the BRST complex. It is an invariant if and only if `Φ` is an
  invariant family (`familyVec_mem_inv`), and `Φ ↦ ∑_j Φ_j ⊗ m_j ⊗ 1` is an isomorphism from `invFamilies` to the space
  of the invariants (`invFamiliesEquiv`).
* `prod_inl_familyVec`: the modes of the vectors `a ⊗ 1 ⊗ 1` with `a ∈ A` act on every vector of a family.

In the statements on the complex, `NA` contains the even and the odd parts of its elements, `μ` is the subspace `MU` of
a `LowestSpace`, and `m_j` is a basis of `MU` with `X'_a₍₀₎m_j = ∑_i ρ(a)_ji m_i` for the auxiliary currents `X'`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra LinearOPE
open scoped TensorProduct

/-- For linearly independent vectors `w_j` a vector `∑_j v_j ⊗ w_j` determines the vectors `v_j`. -/
theorem sum_tmul_injective {𝕜 V W : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]
    {J : Type*} [Fintype J] {w : J → W} (hw : LinearIndependent 𝕜 w) {v v' : J → V}
    (h : ∑ j, v j ⊗ₜ[𝕜] w j = ∑ j, v' j ⊗ₜ[𝕜] w j) : v = v' := by
  classical
  -- there are linear forms on `W` that are dual to the vectors `w_j`
  obtain ⟨P, hP⟩ := (Fintype.linearCombination 𝕜 w).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hw.fintypeLinearCombination_injective)
  have hPw : ∀ i, P (w i) = Pi.single i 1 := fun i => by
    have h1 := LinearMap.congr_fun hP (Pi.single i 1)
    rwa [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul] at h1
  funext i
  have h1 := congrArg ((TensorProduct.rid 𝕜 V).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id (LinearMap.proj i ∘ₗ P)) h
  simpa [hPw, Pi.single_apply] using h1

/-! ### Invariant families -/

section Families

variable {I 𝕜 : Type*} [Fintype I] [Field 𝕜] [Algebra ℚ 𝕜] {g : SuperLie I 𝕜} {κ₁ : InvariantForm g} {A : Type*}
  [AddCommGroup A]
  [Module 𝕜 A] [VertexSuperAlgebra 𝕜 A] {J : Type*} [Fintype J] (X : AffineCurrents κ₁ A) (NA : Submodule 𝕜 A)
  (ρ : I → J → J →₀ 𝕜)

/-- **The invariant families** of vectors `Φ_j ∈ NA`: the positive modes of the currents annihilate the vectors `Φ_j`,
and `X_a₍₀₎Φ_i + ∑_j ρ(a)_ji (-1)^{|a||Φ_j|} Φ_j = 0`. Here `ρ(a)_ji` are the coefficients in
`x_a m_j = ∑_i ρ(a)_ji m_i` for a representation of `𝔤` with the basis `m_j`. -/
def invFamilies : Submodule 𝕜 (J → A) where
  carrier := {Φ | (∀ j, Φ j ∈ NA) ∧ (∀ a j (n : ℕ), 1 ≤ n → prod (𝕜 := 𝕜) (n : ℤ) (X.X a) (Φ j) = 0) ∧
    ∀ a i, prod (𝕜 := 𝕜) 0 (X.X a) (Φ i) + ∑ j, ρ a j i • signTwist (𝕜 := 𝕜) (g.par a) (Φ j) = 0}
  zero_mem' := ⟨fun _ => zero_mem _, fun _ _ _ _ => map_zero _, fun a i => by simp⟩
  add_mem' := by
    rintro Φ Φ' ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩
    refine ⟨fun j => add_mem (h1 j) (k1 j), fun a j n hn => ?_, fun a i => ?_⟩
    · rw [Pi.add_apply, map_add, h2 a j n hn, k2 a j n hn, add_zero]
    · simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
      rw [add_add_add_comm, h3, k3, add_zero]
  smul_mem' := by
    rintro c Φ ⟨h1, h2, h3⟩
    refine ⟨fun j => NA.smul_mem c (h1 j), fun a j n hn => ?_, fun a i => ?_⟩
    · rw [Pi.smul_apply, map_smul, h2 a j n hn, smul_zero]
    · simp only [Pi.smul_apply, map_smul, smul_comm _ c, ← Finset.smul_sum]
      rw [← smul_add, h3, smul_zero]

variable {X NA ρ}

/-- The invariant families. -/
theorem mem_invFamilies {Φ : J → A} : Φ ∈ invFamilies X NA ρ ↔ (∀ j, Φ j ∈ NA) ∧
    (∀ a j (n : ℕ), 1 ≤ n → prod (𝕜 := 𝕜) (n : ℤ) (X.X a) (Φ j) = 0) ∧
      ∀ a i, prod (𝕜 := 𝕜) 0 (X.X a) (Φ i) + ∑ j, ρ a j i • signTwist (𝕜 := 𝕜) (g.par a) (Φ j) = 0 := Iff.rfl

end Families

/-! ### The vector of a family -/

variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [Field 𝕜] [Algebra ℚ 𝕜] {g : SuperLie I 𝕜} {κ₁ κ₂ : InvariantForm g}
  {A U : Type*} [AddCommGroup A] [Module 𝕜 A] [AddCommGroup U] [Module 𝕜 U] {J : Type*} [Fintype J]

variable (g) in
/-- **The vector `∑_j Φ_j ⊗ m_j ⊗ 1`** of the BRST complex that belongs to a family of vectors `Φ_j`. -/
def familyVec (m : J → U) : (J → A) →ₗ[𝕜] BRSTComplex g A U :=
  ∑ j, (TensorProduct.mk 𝕜 A _).flip (m j ⊗ₜ[𝕜] vac (𝕜 := 𝕜)) ∘ₗ LinearMap.proj j

/-- The value of `familyVec`. -/
theorem familyVec_apply (m : J → U) (Φ : J → A) :
    familyVec g m Φ = ∑ j, Φ j ⊗ₜ[𝕜] (m j ⊗ₜ[𝕜] vac (𝕜 := 𝕜)) := by
  rw [familyVec, LinearMap.sum_apply]; rfl

/-- If the vectors `m_j` are linearly independent, then the family is determined by the vector `∑_j Φ_j ⊗ m_j ⊗ 1`. -/
theorem familyVec_injective {m : J → U} (hm : LinearIndependent 𝕜 m) :
    Function.Injective (familyVec (A := A) g m) := fun Φ Φ' h => by
  rw [familyVec_apply, familyVec_apply] at h
  refine sum_tmul_injective (hm.map' ((TensorProduct.mk 𝕜 U _).flip (vac (𝕜 := 𝕜))) ?_) h
  -- `u ↦ u ⊗ 1` is injective
  have h1 : ∀ u : U, u ⊗ₜ[𝕜] vac (𝕜 := 𝕜) (V := FreePairs 𝕜 g.ghostPar) = 0 → u = 0 := fun u hu => by
    have h2 := sum_tmul_injective (J := Unit) (w := fun _ => vac (𝕜 := 𝕜) (V := FreePairs 𝕜 g.ghostPar))
      (v := fun _ => u) (v' := fun _ => 0) (LinearIndependent.of_subsingleton () (pairOPE_isLie g.ghostPar).vac_ne_zero)
        (by simpa using hu)
    exact congrFun h2 ()
  exact LinearMap.ker_eq_bot'.mpr h1

variable [VertexSuperAlgebra 𝕜 A] [VertexSuperAlgebra 𝕜 U]

/-- The modes of `a ⊗ 1 ⊗ 1` act on every vector of a family. -/
theorem prod_inl_familyVec (m : J → U) (n : ℤ) (a : A) (Φ : J → A) :
    prod (𝕜 := 𝕜) n (tensorInlHom a) (familyVec g m Φ) = familyVec g m fun j => prod (𝕜 := 𝕜) n a (Φ j) := by
  rw [familyVec_apply, familyVec_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ => tensor_prod_vac_right_tmul n a (Φ j) _

variable {X : AffineCurrents κ₁ A} {X' : AffineCurrents κ₂ U} {NA : Submodule 𝕜 A} {ρ : I → J → J →₀ 𝕜}

section Invariants

variable (h : ∀ a b, κ₁.B a b + κ₂.B a b = -g.killing a b) (Y : InverseForm (κ₁.sub κ₂)) (hNA : IsSuperSubspace NA)
  (hX : ∀ a, X.X a ∈ stab NA) (R : LowestSpace X' Y.neg) {m : J → U} (hm : LinearIndependent 𝕜 m)
  (hMU : R.MU = Submodule.span 𝕜 (Set.range m))

include hMU in
/-- The vectors of `NA ⊗ MU ⊗ 1` are the vectors `∑_j Φ_j ⊗ m_j ⊗ 1` with `Φ_j ∈ NA`. -/
private theorem mem_B_iff {v : BRSTComplex g A U} : v ∈ (tensorCoefficients h Y hNA hX R).B ↔
    ∃ Φ : J → A, (∀ j, Φ j ∈ NA) ∧ familyVec g m Φ = v := by
  classical
  constructor
  · intro hv
    let P : Submodule 𝕜 (J → A) := Submodule.pi Set.univ fun _ => NA
    suffices hle : (tensorCoefficients h Y hNA hX R).B ≤ P.map (familyVec g m) by
      obtain ⟨Φ, hΦ, rfl⟩ := hle hv
      exact ⟨Φ, fun j => hΦ j trivial, rfl⟩
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, ha, y, hy, rfl⟩
    refine (Submodule.span_le (p := (P.map (familyVec g m)).comap (TensorProduct.mk 𝕜 A _ a))).mpr ?_ hy
    rintro _ ⟨u, hu, w, hw, rfl⟩
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [hMU] at hu
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp hu
    refine ⟨fun j => (d * c j) • a, fun j _ => NA.smul_mem _ ha, ?_⟩
    rw [familyVec_apply]
    change _ = a ⊗ₜ[𝕜] ((∑ j, c j • m j) ⊗ₜ[𝕜] (d • vac (𝕜 := 𝕜)))
    rw [TensorProduct.sum_tmul, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [TensorProduct.smul_tmul_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul', mul_comm]
  · rintro ⟨Φ, hΦ, rfl⟩
    rw [familyVec_apply]
    refine sum_mem fun j _ => tmul_mem_tmulSpan (hΦ j) (tmul_mem_tmulSpan ?_ (Submodule.mem_span_singleton_self _))
    rw [hMU]
    exact Submodule.subset_span ⟨j, rfl⟩

variable (hρ : ∀ a j, prod (𝕜 := 𝕜) 0 (X'.X a) (m j) = Finsupp.linearCombination 𝕜 m (ρ a j))

omit [Fintype J] in
include hMU in
/-- The positive modes of the auxiliary currents annihilate the vectors `m_j`. -/
private theorem pos_basis (a : I) (j : J) (n : ℕ) (hn : 1 ≤ n) : prod (𝕜 := 𝕜) (n : ℤ) (X'.X a) (m j) = 0 :=
  R.pos a n hn _ (hMU ▸ Submodule.subset_span ⟨j, rfl⟩)

include hMU hρ in
/-- The total currents on the vector of a family. -/
private theorem prod_familyVec (a : I) (n : ℕ) (Φ : J → A) :
    prod (𝕜 := 𝕜) (n : ℤ) ((brstData X X' h).X₁.X a + (brstData X X' h).X₂.X a) (familyVec g m Φ) =
      familyVec g m fun i => prod (𝕜 := 𝕜) (n : ℤ) (X.X a) (Φ i) +
        if n = 0 then ∑ j, ρ a j i • signTwist (𝕜 := 𝕜) (g.par a) (Φ j) else 0 := by
  have h1 : ∀ j, prod (𝕜 := 𝕜) (n : ℤ) ((brstData X X' h).X₂.X a) (Φ j ⊗ₜ[𝕜] (m j ⊗ₜ[𝕜] vac (𝕜 := 𝕜))) =
      signTwist (𝕜 := 𝕜) (g.par a) (Φ j) ⊗ₜ[𝕜] (prod (𝕜 := 𝕜) (n : ℤ) (X'.X a) (m j) ⊗ₜ[𝕜] vac (𝕜 := 𝕜)) := fun j =>
    (prod_inr_tmul ((X'.map tensorInlHom).par a) n (Φ j) _).trans
      (congrArg _ (tensor_prod_vac_right_tmul (n : ℤ) (X'.X a) (m j) _))
  have h2 : prod (𝕜 := 𝕜) (n : ℤ) ((brstData X X' h).X₂.X a) (familyVec g m Φ) = familyVec g m fun i =>
      if n = 0 then ∑ j, ρ a j i • signTwist (𝕜 := 𝕜) (g.par a) (Φ j) else 0 := by
    rw [familyVec_apply, map_sum, Finset.sum_congr rfl fun j _ => h1 j]
    by_cases hn : n = 0
    · subst hn
      have hc : ∀ j, prod (𝕜 := 𝕜) ((0 : ℕ) : ℤ) (X'.X a) (m j) = ∑ i, ρ a j i • m i := fun j => by
        rw [Nat.cast_zero, hρ, Finsupp.linearCombination_apply]
        exact Finsupp.sum_fintype _ _ fun i => zero_smul 𝕜 (m i)
      simp only [hc, ite_true, familyVec_apply, TensorProduct.sum_tmul, TensorProduct.tmul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    · simp only [ite_eq_right hn]
      refine (Finset.sum_eq_zero fun j _ => ?_).trans (map_zero (familyVec g m)).symm
      rw [pos_basis Y R hMU a j n (Nat.one_le_iff_ne_zero.mpr hn), TensorProduct.zero_tmul, TensorProduct.tmul_zero]
  rw [map_add, LinearMap.add_apply, h2]
  exact (congrArg (· + _) (prod_inl_familyVec m n (X.X a) Φ)).trans (map_add (familyVec g m) _ _).symm

include hm hMU hρ in
/-- **The invariants in coordinates.** The vector `∑_j Φ_j ⊗ m_j ⊗ 1` is an invariant if and only if `Φ` is an invariant
family. -/
theorem familyVec_mem_inv {Φ : J → A} :
    familyVec g m Φ ∈ (tensorCoefficients h Y hNA hX R).inv ↔ Φ ∈ invFamilies X NA ρ := by
  have hinj := familyVec_injective (A := A) (g := g) hm
  have h0 : ∀ Ψ : J → A, familyVec g m Ψ = 0 ↔ ∀ i, Ψ i = 0 := fun Ψ =>
    (map_eq_zero_iff _ hinj).trans funext_iff
  rw [BRSTCoefficients.mem_inv, mem_invFamilies]
  refine and_congr ?_ ?_
  · rw [mem_B_iff h Y hNA hX R hMU]
    exact ⟨fun ⟨Ψ, hΨ, e⟩ => hinj e ▸ hΨ, fun hΦ => ⟨Φ, hΦ, rfl⟩⟩
  · simp only [prod_familyVec h Y R hMU hρ, h0]
    constructor
    · refine fun H => ⟨fun a j n hn => ?_, fun a i => ?_⟩
      · have h1 := H a n j
        rwa [ite_eq_right (by omega), add_zero] at h1
      · have h1 := H a 0 i
        rwa [ite_eq_left rfl, Nat.cast_zero] at h1
    · rintro ⟨H1, H2⟩ a n i
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [ite_eq_left rfl, Nat.cast_zero]; exact H2 a i
      · rw [ite_eq_right (by omega), add_zero]; exact H1 a i n hn

/-- **The isomorphism `Φ ↦ ∑_j Φ_j ⊗ m_j ⊗ 1`** from the space of the invariant families to the space of the
invariants. -/
def invFamiliesEquiv : invFamilies X NA ρ ≃ₗ[𝕜] (tensorCoefficients h Y hNA hX R).inv :=
  LinearEquiv.ofBijective ((familyVec g m).restrict fun _ hΦ => (familyVec_mem_inv h Y hNA hX R hm hMU hρ).mpr hΦ) <| by
    refine ⟨fun Φ Φ' e => Subtype.ext (familyVec_injective (g := g) hm (congrArg Subtype.val e)), fun v => ?_⟩
    obtain ⟨Φ, -, e⟩ := (mem_B_iff h Y hNA hX R hMU).mp v.2.1
    exact ⟨⟨Φ, (familyVec_mem_inv h Y hNA hX R hm hMU hρ).mp (e ▸ v.2)⟩, Subtype.ext e⟩

/-- The value of the isomorphism from the invariant families to the invariants. -/
@[simp] theorem coe_invFamiliesEquiv (Φ : invFamilies X NA ρ) :
    (invFamiliesEquiv h Y hNA hX R hm hMU hρ Φ : BRSTComplex g A U) = familyVec g m Φ.1 := rfl

end Invariants

end VertexAlgebraTools
