module

public import W1Infinity.BRST.LineOperators.Spaces.HomTensorOne
public import W1Infinity.BRST.LineOperators.Columns.MiuraFields
public import W1Infinity.BRST.LineOperators.Columns.MiuraWeyl
public import W1Infinity.Yangian.TensorAction

import W1Infinity.BRST.CornerQuotient
import W1Infinity.BRST.Hook.Miura
import W1Infinity.BRST.LineOperators.Columns.MiuraInjective
import Mathlib.Tactic.Ring

/-!
# Homomorphisms of line modules from a decomposition of the columns

Let `Ψ` be irrational, `ρ` an irreducible representation of `𝔤𝔩(M+n|L)` with a finite weight basis, and `σ` a
representation of `𝔤𝔩(M|L)` with a finite weight basis. The line space `hookLine q Ψ ρ σ` is the space of the
homomorphisms from `σ` to the closed vectors of the Weyl module of `𝔭`. It is a module over `W_{1+∞}`. Let the columns
be divided into two groups, and let `pr : ρ → ρ₁ ⊗ ρ₂` be a projection as in `ColumnSplit.IsLetterSplit`, `pr ≠ 0`. All
rows of `I` belong to the same group. For the other group the Lie superalgebra `𝔤𝔩(M|L)` is replaced by zero, and `σ` by
a one-dimensional space. So its line space is the space of the closed vectors.

* `exists_lineMap_right`, `exists_lineMap_left`: **there is an injective homomorphism of modules over `W_{1+∞}` from the
  line space of `ρ`, `σ` to the tensor product of the line spaces of the two groups.** On the tensor product `W_{1+∞}`
  acts through its coproduct. In the first theorem the rows of `I` belong to the second group of columns, and in the
  second theorem they belong to the first group.
* `splitNeg_coset`: let `W_{1+∞}` act by homomorphisms to the cosets that map `J`, `T`, `V` to the fields `hookField`.
  The projection `splitNeg` maps the image of an element of `W_{1+∞}` to the image of its coproduct.
* `splitNeg_currents_right`, `splitNeg_currents_left`: the projection maps the currents of `𝔤𝔩(M|L)` to the currents of
  `𝔤𝔩(M|L)` in the factor of the group that contains the rows of `I`.
* `eq_zero_of_splitNeg`: the projection is injective on the closed vectors.

*Proof.* The projection maps closed vectors to `closedWeyl ⊗ closedWeyl` (`MiuraWeyl`), and the currents of `𝔤𝔩(M|L)` to
the currents in one of the factors. So it maps a homomorphism `Φ` from `σ` to a homomorphism from `σ` to this tensor
product. By `HomTensorOne` the space of these homomorphisms is the tensor product of the two line spaces. The projection
does not annihilate all letters, so it is injective on the closed vectors by `eq_zero_of_map_closedWeyl`. For the action
of `W_{1+∞}` it is enough to consider `J`, `T`, `V`, and for these elements the statement is `map_hookField_eq_join`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE W1Inf W1Infinity.Fock
open W1Infinity.VOA.CosetInvariants
open Cohomology (tmulSpan)
open scoped TensorProduct

namespace Hook

variable {K : Type*} [Field K] [Algebra ℚ K] {I I₁ I₂ J J₁ J₂ : Type*} [Fintype I] [DecidableEq I] [Fintype I₁]
  [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] {n n₁ n₂ : ℕ} {p : I → Parity} {q : Fin n} {p₁ : I₁ → Parity}
  {q₁ : Fin n₁} {p₂ : I₂ → Parity} {q₂ : Fin n₂}

namespace ColumnSplit

variable {S : ColumnSplit p q p₁ q₁ p₂ q₂} {ρ : GlRep K (rowParity (n := n) p) J}
  {ρ₁ : GlRep K (rowParity (n := n₁) p₁) J₁} {ρ₂ : GlRep K (rowParity (n := n₂) p₂) J₂}
  {pr : (J →₀ K) →ₗ[K] (J₁ × J₂ →₀ K)}

/-! ### The action of `W_{1+∞}` -/

section Action

variable {Ψ ψ ψ₁ ψ₂ : K} (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1) (h : S.IsLetterSplit ρ ρ₁ ρ₂ pr)
  (hψ₁ : ψ₁ = hookLevel p₁ n₁ Ψ) (hψ₂ : ψ₂ = hookLevel p₂ n₂ Ψ)
  {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) (ψ₁ + ψ₂)) (hookCoset p q Ψ).carrier}
  {φ₁ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ₁) (hookCoset p₁ q₁ Ψ).carrier}
  {φ₂ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ₂) (hookCoset p₂ q₂ Ψ).carrier}
  (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p q Ψ i)
  (hφ₁ : ∀ i, (φ₁ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p₁ q₁ Ψ i)
  (hφ₂ : ∀ i, (φ₂ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p₂ q₂ Ψ i)
include h0 h1 hψ₁ hψ₂ hφ hφ₁ hφ₂

/-- **The projection to two groups of columns and the action of `W_{1+∞}`.** Let `W_{1+∞}` act by homomorphisms to the
cosets of the three algebras that map `J`, `T`, `V` to the fields `hookField`. The projection maps the image of an
element `c` of `W_{1+∞}` to the image of its coproduct. -/
theorem splitNeg_coset (c : W1Inf K 1 (-Ψ) (ψ₁ + ψ₂)) : splitNeg Ψ h (negIncl q Ψ ρ (φ c).1) =
    superTensorHom ((negIncl q₁ Ψ ρ₁).comp ((hookCoset p₁ q₁ Ψ).valHom.comp φ₁))
      ((negIncl q₂ Ψ ρ₂).comp ((hookCoset p₂ q₂ Ψ).valHom.comp φ₂)) (coprod 1 (-Ψ) ψ₁ ψ₂ c) := by
  have e : (splitNeg Ψ h).comp ((negIncl q Ψ ρ).comp ((hookCoset p q Ψ).valHom.comp φ)) =
      (superTensorHom ((negIncl q₁ Ψ ρ₁).comp ((hookCoset p₁ q₁ Ψ).valHom.comp φ₁))
        ((negIncl q₂ Ψ ρ₂).comp ((hookCoset p₂ q₂ Ψ).valHom.comp φ₂))).comp (coprod 1 (-Ψ) ψ₁ ψ₂) :=
    hom_ext_lowSpin fun i => by
      have hs : sigma₃ (1 : K) (-Ψ) = -(Ψ * (Ψ - 1)) := by unfold sigma₃ eps₃; ring
      refine Eq.trans ?_ (Miura.superTensorHom_coprod_lowSpin _ _ i).symm
      change splitNeg Ψ h (negIncl q Ψ ρ (φ _).1) = _
      rw [hφ, hs]
      refine (S.map_hookField_eq_join h0 h1 (f := (splitNeg Ψ h).comp (negIncl q Ψ ρ))
        (f₁ := (tensorInlHom (𝕜 := K)).comp (negIncl q₁ Ψ ρ₁)) (f₂ := (tensorInrHom (𝕜 := K)).comp (negIncl q₂ Ψ ρ₂))
        (splitNeg_neg_inl Ψ h) (splitNeg_neg_inr Ψ h) (fun a b => ?_) i).trans ?_
      · refine splitNeg_neg_eq_zero Ψ h fun h2 => ?_
        have h3 := (S.exists_inl_iff _).mp ⟨a, rfl⟩
        have h4 := (S.exists_inr_iff _).mp ⟨b, rfl⟩
        exact absurd (h2.mp h3) (not_le.mpr h4)
      · rw [← hψ₁, ← hψ₂]
        refine congrArg₂ (fun t t' => LevelLimit.join _ _ _ t t' i) (funext fun j => ?_) (funext fun j => ?_)
        · exact congrArg (fun v => tensorInlHom (𝕜 := K) (negIncl q₁ Ψ ρ₁ v)) (hφ₁ j).symm
        · exact congrArg (fun v => tensorInrHom (𝕜 := K) (negIncl q₂ Ψ ρ₂ v)) (hφ₂ j).symm
  exact DFunLike.congr_fun e c

end Action

/-! ### Injectivity -/

/-- **The projection is injective on the closed vectors**, if `Ψ` is irrational, `ρ` is irreducible, and the projection
`pr` of `ρ` is not zero. -/
theorem eq_zero_of_splitNeg [Finite J] {Ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) (hρ : ρ.IsIrreducible)
    (h : S.IsLetterSplit ρ ρ₁ ρ₂ pr) (hpr : pr ≠ 0) {v : NegExt q Ψ ρ} (hv : v ∈ closedWeyl q Ψ ρ)
    (h0 : splitNeg Ψ h v = 0) : v = 0 := by
  obtain ⟨u, hu⟩ : ∃ u, pr u ≠ 0 := by
    by_contra! h1
    exact hpr (LinearMap.ext h1)
  refine eq_zero_of_map_closedWeyl q ρ hΨ hρ (splitNeg Ψ h) (u := u) (fun h1 => hu ?_) hv h0
  rw [splitNeg_letterMap] at h1
  exact tmulMap_injective (letterMap_injective _ (negOPE_isLie p₁ q₁ Ψ)) (letterMap_injective _ (negOPE_isLie p₂ q₂ Ψ))
    (h1.trans (map_zero _).symm)

/-! ### One group has no rows of `I` -/

/-- For an empty index set the parity of every weight is even. -/
theorem weightParity_of_isEmpty {I₀ : Type*} [Fintype I₀] [IsEmpty I₀] {n₀ : ℕ} (p₀ : I₀ → Parity)
    (w : Row n₀ I₀ → ℤ) : GlRep.weightParity (rowParity (n := n₀) p₀) w = .even := by
  refine ite_eq_left ?_
  rw [Finset.sum_eq_zero fun i _ => ?_]
  · exact Even.zero
  · rcases i with i | a
    · rfl
    · exact isEmptyElim a

/-- For an empty index set all fields of the affine algebra of `𝔭` are even. So if all letters have the parity `r`, then
all elements of the Weyl module have the parity `r`. -/
theorem weyl_homog_of_isEmpty {I₀ J₀ : Type*} [Fintype I₀] [DecidableEq I₀] [IsEmpty I₀] {n₀ : ℕ}
    {p₀ : I₀ → Parity} (q₀ : Fin n₀) (Ψ : K) (ρ₀ : GlRep K (rowParity (n := n₀) p₀) J₀) {r : Parity}
    (hr : ∀ j, ρ₀.par j = r) {v : NegExt q₀ Ψ ρ₀} (hv : v ∈ weyl (negRep q₀ Ψ ρ₀)) : proj (𝕜 := K) r v = v := by
  have h1 : ∀ i : Row n₀ I₀, rowParity p₀ i = .even := fun i => by
    rcases i with i | a
    · rfl
    · exact isEmptyElim a
  refine weyl_le (negRep q₀ Ψ ρ₀) (S := LinearMap.eqLocus (proj (𝕜 := K) (V := NegExt q₀ Ψ ρ₀) r) LinearMap.id)
    (fun j => ?_) (fun x m v _ hv => ?_) hv
  · exact hr j ▸ Voa.gen_homog ((negOPE p₀ q₀ Ψ).extend (negRep q₀ Ψ ρ₀)) (.inr j)
  · have h2 := Voa.gen_homog ((negOPE p₀ q₀ Ψ).extend (negRep q₀ Ψ ρ₀)) (.inl x)
    have h3 : ((negOPE p₀ q₀ Ψ).extend (negRep q₀ Ψ ρ₀)).par (.inl x) = .even := by
      change rowParity p₀ _ + rowParity p₀ _ = _
      rw [h1, h1]
      rfl
    rw [h3] at h2
    have h4 := isHomog_prod (𝕜 := K) m h2 hv
    rw [Parity.even_add, Voa.prod_gen] at h4
    exact h4

section Right

variable [IsEmpty I₁] {S : ColumnSplit p q p₁ q₁ p q₂} (hS : ∀ a, S.inner (.inr a) = a)
  {ρ₂ : GlRep K (rowParity (n := n₂) p) J₂} (Ψ : K) (h : S.IsLetterSplit ρ ρ₁ ρ₂ pr) [Finite J] [Finite J₁] [Finite J₂]
  {J' J₁' : Type*} (σ : GlRep K p J') (σ₁ : GlRep K p₁ J₁')

include hS in
omit [IsEmpty I₁] [Finite J] [Finite J₁] [Finite J₂] in
/-- The projection maps the currents of `𝔤𝔩(M|L)` to the currents of `𝔤𝔩(M|L)` in the second factor. -/
theorem splitNeg_currents_right (x : I × I) : splitNeg Ψ h ((hookExtCurrents q Ψ ρ).X x) =
    ((hookExtCurrents q₂ Ψ ρ₂).map (tensorInrHom (𝕜 := K) (V := NegExt q₁ Ψ ρ₁))).X x := by
  have h1 := splitNeg_neg_inr Ψ h (.inr x.1) (.inr x.2)
  have h2 : ∀ a : I, S.rows (.inr (.inr a)) = .inr a := fun a => congrArg Sum.inr (hS a)
  rw [h2, h2] at h1
  exact h1

/-- **The map of the line spaces for the projection to two groups of columns**, if the first group contains no rows of
`I`: `Φ ↦ (j ↦ f(Φ_j))`, where `f` is the projection. The values are homomorphisms to the tensor product of the closed
vectors. -/
private def lineSplitRight : hookLine q Ψ ρ σ →ₗ[K]
    homSpace ((hookExtCurrents q₂ Ψ ρ₂).map (tensorInrHom (𝕜 := K) (V := NegExt q₁ Ψ ρ₁)))
      (tmulSpan (closedWeyl q₁ Ψ ρ₁) (closedWeyl q₂ Ψ ρ₂)) σ :=
  (LinearMap.pi fun j => (splitNeg Ψ h).toLinearMap ∘ₗ LinearMap.proj j ∘ₗ (hookLine q Ψ ρ σ).subtype).codRestrict _
    fun Φ => comp_mem_homSpace Φ.2 (splitNeg Ψ h).toLinearMap (fun x n v => by
      rw [← splitNeg_currents_right hS Ψ h]; exact ((splitNeg Ψ h).map_prod _ _ _).symm) fun _ hv =>
        splitNeg_mem_closedWeyl Ψ h hv

variable {Ψ} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) (hρ : ρ.IsIrreducible) (hρ₁ : ρ₁.IsBalanced) (hpr : pr ≠ 0)
  {ψ₁ ψ₂ : K} (hψ₁ : ψ₁ = hookLevel p₁ n₁ Ψ) (hψ₂ : ψ₂ = hookLevel p n₂ Ψ)
  {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) (ψ₁ + ψ₂)) (hookCoset p q Ψ).carrier}
  {φ₁ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ₁) (hookCoset p₁ q₁ Ψ).carrier}
  {φ₂ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ₂) (hookCoset p q₂ Ψ).carrier}
  (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p q Ψ i)
  (hφ₁ : ∀ i, (φ₁ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p₁ q₁ Ψ i)
  (hφ₂ : ∀ i, (φ₂ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p q₂ Ψ i) [Unique J₁'] [Finite J']
include hS h hΨ hρ hρ₁ hpr hψ₁ hψ₂ hφ hφ₁ hφ₂

/-- **The homomorphism of line modules**, if the first group of columns contains no rows of `I`. Then all rows of `I`
belong to the second group. The hypothesis `hS` says that they have the same names there. Let `Ψ` be irrational, let `ρ`
be an irreducible representation of `𝔤𝔩(M+n|L)`, and let `pr ≠ 0` be a projection from `ρ` to `ρ₁ ⊗ ρ₂` as in
`IsLetterSplit`. Let `ρ₁` be balanced. This means here that all basis vectors of `ρ₁` have the same parity, because all
rows of the first group are even. Let `σ` be a representation of `𝔤𝔩(M|L)`, and `σ₁` the representation of the zero Lie
superalgebra on a one-dimensional space. All bases are finite. Let `W_{1+∞}` act on the three line spaces by
homomorphisms `φ`, `φ₁`, `φ₂` to the cosets that map `J`, `T`, `V` to the fields `hookField`. The levels for `φ₁` and
`φ₂` are those of the two groups. Then there is an injective homomorphism of modules over `W_{1+∞}` from the line space
of `ρ`, `σ` to the tensor product of the line space of `ρ₁`, `σ₁` and of the line space of `ρ₂`, `σ`. -/
theorem exists_lineMap_right : letI := hookLineAct ρ φ σ
    letI := hookLineAct ρ₁ φ₁ σ₁
    letI := hookLineAct ρ₂ φ₂ σ
    letI := W1Inf.tensorModule 1 (-Ψ) ψ₁ ψ₂ (hookLine q₁ Ψ ρ₁ σ₁) (hookLine q₂ Ψ ρ₂ σ)
    ∃ g : hookLine q Ψ ρ σ →ₗ[K] hookLine q₁ Ψ ρ₁ σ₁ ⊗[K] hookLine q₂ Ψ ρ₂ σ, Function.Injective g ∧
      VertexModule.IsHom K (W1Inf K 1 (-Ψ) (ψ₁ + ψ₂)) (M' := hookLine q₁ Ψ ρ₁ σ₁ ⊗[K] hookLine q₂ Ψ ρ₂ σ) g := by
  obtain ⟨r, hr⟩ := hρ₁
  have hr' : ∀ v ∈ closedWeyl q₁ Ψ ρ₁, proj (𝕜 := K) r v = v := fun v hv =>
    weyl_homog_of_isEmpty q₁ Ψ ρ₁ (fun j => by rw [hr, weightParity_of_isEmpty, Parity.add_even]) hv.1
  refine ⟨(homTensorEquivRight hr').symm.toLinearMap ∘ₗ lineSplitRight hS Ψ h σ,
    (homTensorEquivRight hr').symm.injective.comp fun Φ Φ' e => ?_, ?_⟩
  · refine Subtype.ext (funext fun j => sub_eq_zero.mp (eq_zero_of_splitNeg hΨ hρ h hpr
      (sub_mem (Φ.2.1 j) (Φ'.2.1 j)) ?_))
    rw [map_sub, sub_eq_zero]
    exact congrFun (congrArg Subtype.val e) j
  · let := hookLineAct ρ φ σ
    exact isHom_homTensorEquivRight_symm_comp _ _ (negIncl_commute ρ₁ φ₁) (negIncl_commute ρ₂ φ₂)
      (fun c => negIncl_mem_stab q₁ Ψ ρ₁ (φ₁ c).2.1) (fun c => negIncl_mem_stab q₂ Ψ ρ₂ (φ₂ c).2.1)
      (W1Inf.coprod 1 (-Ψ) ψ₁ ψ₂) hr' (lineSplitRight hS Ψ h σ) fun m c Φ j => by
        rw [← splitNeg_coset (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) h hψ₁ hψ₂ hφ hφ₁ hφ₂]
        exact (splitNeg Ψ h).map_prod m _ _

end Right

/-! ### The second group has no rows of `I` -/

section Left

variable [IsEmpty I₂] {S : ColumnSplit p q p q₁ p₂ q₂} (hS : ∀ a, S.inner (.inl a) = a)
  {ρ₁ : GlRep K (rowParity (n := n₁) p) J₁} (Ψ : K) (h : S.IsLetterSplit ρ ρ₁ ρ₂ pr) [Finite J] [Finite J₁] [Finite J₂]
  {J' J₂' : Type*} (σ : GlRep K p J') (σ₂ : GlRep K p₂ J₂')

include hS in
omit [IsEmpty I₂] [Finite J] [Finite J₁] [Finite J₂] in
/-- The projection maps the currents of `𝔤𝔩(M|L)` to the currents of `𝔤𝔩(M|L)` in the first factor. -/
theorem splitNeg_currents_left (x : I × I) : splitNeg Ψ h ((hookExtCurrents q Ψ ρ).X x) =
    ((hookExtCurrents q₁ Ψ ρ₁).map (tensorInlHom (𝕜 := K) (W := NegExt q₂ Ψ ρ₂))).X x := by
  have h1 := splitNeg_neg_inl Ψ h (.inr x.1) (.inr x.2)
  have h2 : ∀ a : I, S.rows (.inl (.inr a)) = .inr a := fun a => congrArg Sum.inr (hS a)
  rw [h2, h2] at h1
  exact h1

/-- **The map of the line spaces for the projection to two groups of columns**, if the second group contains no rows of
`I`: `Φ ↦ (j ↦ f(Φ_j))`, where `f` is the projection. The values are homomorphisms to the tensor product of the closed
vectors. -/
private def lineSplitLeft : hookLine q Ψ ρ σ →ₗ[K]
    homSpace ((hookExtCurrents q₁ Ψ ρ₁).map (tensorInlHom (𝕜 := K) (W := NegExt q₂ Ψ ρ₂)))
      (tmulSpan (closedWeyl q₁ Ψ ρ₁) (closedWeyl q₂ Ψ ρ₂)) σ :=
  (LinearMap.pi fun j => (splitNeg Ψ h).toLinearMap ∘ₗ LinearMap.proj j ∘ₗ (hookLine q Ψ ρ σ).subtype).codRestrict _
    fun Φ => comp_mem_homSpace Φ.2 (splitNeg Ψ h).toLinearMap (fun x n v => by
      rw [← splitNeg_currents_left hS Ψ h]; exact ((splitNeg Ψ h).map_prod _ _ _).symm) fun _ hv =>
        splitNeg_mem_closedWeyl Ψ h hv

variable {Ψ} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) (hρ : ρ.IsIrreducible) (hpr : pr ≠ 0)
  {ψ₁ ψ₂ : K} (hψ₁ : ψ₁ = hookLevel p n₁ Ψ) (hψ₂ : ψ₂ = hookLevel p₂ n₂ Ψ)
  {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) (ψ₁ + ψ₂)) (hookCoset p q Ψ).carrier}
  {φ₁ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ₁) (hookCoset p q₁ Ψ).carrier}
  {φ₂ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ₂) (hookCoset p₂ q₂ Ψ).carrier}
  (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p q Ψ i)
  (hφ₁ : ∀ i, (φ₁ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p q₁ Ψ i)
  (hφ₂ : ∀ i, (φ₂ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p₂ q₂ Ψ i) [Unique J₂'] [Finite J']
include hS h hΨ hρ hpr hψ₁ hψ₂ hφ hφ₁ hφ₂

/-- **The homomorphism of line modules**, if the second group of columns contains no rows of `I`. The assumptions are
those of `exists_lineMap_right`, with the roles of the two groups exchanged, except that there is no condition on the
parities of the basis vectors of `ρ₁` and `ρ₂`. There is an injective homomorphism of modules over `W_{1+∞}` from the
line space of `ρ`, `σ` to the tensor product of the line space of `ρ₁`, `σ` and of the line space of `ρ₂`, `σ₂`. -/
theorem exists_lineMap_left : letI := hookLineAct ρ φ σ
    letI := hookLineAct ρ₁ φ₁ σ
    letI := hookLineAct ρ₂ φ₂ σ₂
    letI := W1Inf.tensorModule 1 (-Ψ) ψ₁ ψ₂ (hookLine q₁ Ψ ρ₁ σ) (hookLine q₂ Ψ ρ₂ σ₂)
    ∃ g : hookLine q Ψ ρ σ →ₗ[K] hookLine q₁ Ψ ρ₁ σ ⊗[K] hookLine q₂ Ψ ρ₂ σ₂, Function.Injective g ∧
      VertexModule.IsHom K (W1Inf K 1 (-Ψ) (ψ₁ + ψ₂)) (M' := hookLine q₁ Ψ ρ₁ σ ⊗[K] hookLine q₂ Ψ ρ₂ σ₂) g := by
  refine ⟨(homTensorEquivLeft _ _ _ _ σ σ₂).symm.toLinearMap ∘ₗ lineSplitLeft hS Ψ h σ,
    (homTensorEquivLeft _ _ _ _ σ σ₂).symm.injective.comp fun Φ Φ' e => ?_, ?_⟩
  · refine Subtype.ext (funext fun j => sub_eq_zero.mp (eq_zero_of_splitNeg hΨ hρ h hpr
      (sub_mem (Φ.2.1 j) (Φ'.2.1 j)) ?_))
    rw [map_sub, sub_eq_zero]
    exact congrFun (congrArg Subtype.val e) j
  · let := hookLineAct ρ φ σ
    exact isHom_homTensorEquivLeft_symm_comp _ _ (negIncl_commute ρ₁ φ₁) (negIncl_commute ρ₂ φ₂)
      (fun c => negIncl_mem_stab q₁ Ψ ρ₁ (φ₁ c).2.1) (fun c => negIncl_mem_stab q₂ Ψ ρ₂ (φ₂ c).2.1)
      (W1Inf.coprod 1 (-Ψ) ψ₁ ψ₂) (lineSplitLeft hS Ψ h σ) fun m c Φ j => by
        rw [← splitNeg_coset (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) h hψ₁ hψ₂ hφ hφ₁ hφ₂]
        exact (splitNeg Ψ h).map_prod m _ _

end Left

end ColumnSplit

end Hook

end W1Infinity.BRST
