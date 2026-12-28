module

public import W1Infinity.BRST.LineOperators.Spaces.HomTensorOne
public import W1Infinity.BRST.LineOperators.Relabel.MatterRelabel
public import W1Infinity.BRST.LineOperators.Blocks.RowLetters
public import W1Infinity.Yangian.TensorAction

import W1Infinity.BRST.Hook.Miura
import W1Infinity.BRST.LineOperators.OneIndex.BosonModules
import W1Infinity.BRST.LineOperators.Columns.ColumnMaps
import W1Infinity.BRST.LineOperators.Columns.MiuraInjective
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The embedding of the line spaces for `N = M + 1`

Let `Ψ` be irrational, let `ρ` be a representation of `𝔤𝔩(1+M|L)` of contravariant type `l`, and let `σ` be a
representation of `𝔤𝔩(M|L)`. The line space `hookLine 0 Ψ ρ σ` for one column consists of the homomorphisms from `σ` to
the Weyl module `V^Ψ_ρ`. This file reduces it to the line spaces for `N = M`.

* `exists_hookLine_row_of_isContravariant`: **there is an injective homomorphism of modules over `W_{1+∞}`**

      hookLine 0 Ψ ρ σ → hookLine 0 Ψ ρ₁ σ₀ ⊗ matterLine Ψ ρ₂ σ.

  The type of `ρ₁`, a representation of `𝔤𝔩(1)`, is the first row of `l`, and the type of `ρ₂`, a representation of
  `𝔤𝔩(M|L)`, is `l` without the first row. The first factor is the module of one free boson: here `M = L = 0`, and `σ₀`
  is the representation of the zero Lie superalgebra on a one-dimensional space. On the right side `W_{1+∞}` acts
  through the coproduct. The levels of the two factors are `1/Ψ` and `-(M-L)/(Ψ(Ψ-1))`, and the level on the left side
  is their sum.
* `exists_hookLine_row`: the same statement for irreducible representations `ρ`, `ρ₁`, `ρ₂` that belong together
  (`GlRep.IsBlockPair`). All representations in this file have finite bases.
* `exists_rowLift`: **the free field realization of the Weyl module.** There is a linear map `f` from the affine algebra
  with the letters of `ρ` to `RowExt Ψ ρ₁ ρ₂` with `f(a₍ₙ₎v) = r(a)₍ₙ₎f(v)`, where `r` is the free field realization
  `rowHom`. For irrational `Ψ` it is injective on the Weyl module.
* `rowHom_hookHom`: on the elements of the coset the realization `r` corresponds to the coproduct of `W_{1+∞}`.

*Proof.* The vectors of the energy zero in `rowModule Ψ ρ₁ ρ₂` form a module over `𝔤𝔩(1+M|L)`, and this module contains
a copy of `ρ`, by `exists_rowTop_mem` and `GlRep.IsBlockPair.exists_map`. By the universal property of the Weyl module
(`exists_letterLift`) this gives `f`. The kernel is a submodule, and it does not contain the letters. So `f` is
injective on the Weyl module, which is irreducible for irrational `Ψ`. For one column all vectors of the Weyl modules
are closed (`closedWeyl_one`). The realization `r` maps the currents of `𝔤𝔩(M|L)` to the total currents in the second
factor. So `Φ ↦ f ∘ Φ` maps the line space to the homomorphisms from `σ` to the tensor product of the Weyl module of
`ρ₁` and the matter module of `ρ₂`. By `homTensorEquivRight` the space of these homomorphisms is the tensor product of
the two line spaces.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open W1Infinity.VOA.CosetInvariants (tensorInlHom tensorInrHom)
open Cohomology (tmulSpan)
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K] {I I₀ J J₁ J₂ : Type*} [Fintype I] [DecidableEq I] [Fintype I₀]
  [DecidableEq I₀] [IsEmpty I₀] {p : I → Parity} {p₀ : I₀ → Parity} {Ψ : K}
  {ρ₁ : GlRep K (rowParity (n := 1) p₀) J₁} {ρ₂ : GlRep K p J₂} {ρ : GlRep K (rowParity (n := 1) p) J}

/-! ### The free field realization of the Weyl module -/

variable (Ψ ρ₁ ρ₂) in
/-- **The free field realization for one additional row, with letters.** Let `ρ`, `ρ₁`, `ρ₂` be representations of
`𝔤𝔩(1+M|L)`, `𝔤𝔩(1)`, `𝔤𝔩(M|L)` that belong together, and let `ρ₁` and `ρ₂` have finite bases. There is a linear map `f`
from the affine algebra with the letters of `ρ` to the tensor product of the affine algebra of `𝔤𝔩(1)` with the letters
of `ρ₁` and of the matter algebra with the letters of `ρ₂`, such that

* `f(a₍ₙ₎v) = r(a)₍ₙ₎f(v)` for all elements `a` of the affine algebra, where `r` is the free field realization;
* `f` maps the Weyl module of `ρ` to the tensor product of the Weyl module of `ρ₁` and the matter module of `ρ₂`;
* if `Ψ` is irrational and `ρ` has a finite basis, then `f` is injective on the Weyl module of `ρ`.

*Proof.* The lowest vectors of the module on the right side form a module over the zero modes of the currents. Its
nonzero submodules contain nonzero vectors of `ρ₁ ⊗ ρ₂`, so it contains a copy of `ρ`. By the universal property the
inclusion of `ρ` extends to `f`. The kernel of `f` in the Weyl module is a submodule, and the Weyl module is
irreducible. -/
theorem exists_rowLift [Finite J₁] [Finite J₂] (h : ρ.IsBlockPair (rowSplit I I₀) ρ₁ ρ₂) :
    ∃ f : NegExt (0 : Fin 1) Ψ ρ →ₗ[K] RowExt Ψ ρ₁ ρ₂,
      (∀ (a : NegAlgebra p (0 : Fin 1) Ψ) (n : ℤ) v,
        f (prod (𝕜 := K) n (negIncl (0 : Fin 1) Ψ ρ a) v) = prod (𝕜 := K) n (rowExtHom Ψ ρ₁ ρ₂ a) (f v)) ∧
      (∀ v ∈ weyl (negRep (0 : Fin 1) Ψ ρ), f v ∈ rowModule Ψ ρ₁ ρ₂) ∧
      (Finite J → (∀ q : ℚ, algebraMap ℚ K q ≠ Ψ) → ∀ v ∈ weyl (negRep (0 : Fin 1) Ψ ρ), f v = 0 → v = 0) := by
  have : CharZero K := algebraRat.charZero K
  -- the currents of `𝔤𝔩(1+M|L)`
  have hφ : HasOPE (glOPE (rowParity (n := 1) p) (Ψ - sdim K (rowParity (n := 1) p)) 1)
      fun x => rowExtHom Ψ ρ₁ ρ₂ (neg p (0 : Fin 1) Ψ x.1 x.2) := by
    refine (congrArg (HasOPE _) (funext fun x => ?_)).mp ((rowCurr_hasOPE p p₀ Ψ).map (rowIncl Ψ ρ₁ ρ₂))
    exact (rowExtHom_neg Ψ ρ₁ ρ₂ x.1 x.2).symm
  -- the copy of `ρ`
  obtain ⟨F, hF, h1, h2⟩ := h.exists_map hφ.satisfies_zeroMode (rowTop_injective Ψ ρ₁ ρ₂) rowTop_levi
    (fun a r u => rowTop_lower a r u) rowLowest_invariant (rowTop_mem Ψ ρ₁ ρ₂) fun S => exists_rowTop_mem
  have hg : ∀ x : Neg I (0 : Fin 1), Voa.gen (negOPE p (0 : Fin 1) Ψ) x = neg p (0 : Fin 1) Ψ x.1.1 x.1.2 := fun x =>
    (neg_eq_gen p (0 : Fin 1) Ψ x.2).symm
  -- the universal property
  obtain ⟨f, hf, hf'⟩ := exists_letterLift (rowExtHom Ψ ρ₁ ρ₂) (negRep (0 : Fin 1) Ψ ρ) (F := F)
    (fun x u => by rw [hg]; exact (h1 x.1 u).symm)
    fun x n u => by
      rw [hg]
      exact prod_rowLowest_eq_zero (m := 2) (by rw [rowEnergy_neg, Int.cast_ofNat]) (h2 u) (by omega)
  refine ⟨f, hf', fun v hv => ?_, fun _ hΨ v hv hv' => ?_⟩
  · -- the image of the Weyl module
    refine weyl_le (negRep (0 : Fin 1) Ψ ρ) (S := (rowModule Ψ ρ₁ ρ₂).comap f) (fun j => ?_) (fun a m v _ hv => ?_) hv
    · rw [Submodule.mem_comap, ← letterMap_single, hf]
      exact (mem_rowLowest.mp (h2 _)).1
    · rw [Submodule.mem_comap, ← Voa.prod_gen, ← extendHom_gen, hf']
      exact rowExtHom_mem_stab Ψ ρ₁ ρ₂ _ m _ hv
  · -- the kernel
    by_contra hv0
    obtain ⟨j⟩ := h.irreducible.1
    have h6 := weyl_le_of_mem_closedWeyl (0 : Fin 1) ρ hΨ h.irreducible (S := LinearMap.ker f)
      (fun r s m v (hv : f v = 0) => by rw [LinearMap.mem_ker, hf', hv, map_zero]) (LinearMap.mem_ker.mpr hv')
      (by rw [closedWeyl_one]; exact hv) hv0
    have h7 : f (letterVec (negRep (0 : Fin 1) Ψ ρ) j) = 0 := h6 (letterVec_mem_weyl _ j)
    rw [← letterMap_single, hf] at h7
    exact one_ne_zero (Finsupp.single_eq_zero.mp (hF (h7.trans (map_zero F).symm)))

/-! ### The action of `W_{1+∞}` -/

section Action

variable {ψ₁ ψ₂ : K} {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) (ψ₁ + ψ₂)) (hookCoset p (0 : Fin 1) Ψ).carrier}
  {φ₁ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ₁) (hookCoset p₀ (0 : Fin 1) Ψ).carrier}
  {φ₂ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ₂) (cornerCoset p Ψ).carrier}

/-- **The free field realization and the coproduct of `W_{1+∞}`.** Let `φ`, `φ₁`, `φ₂` be the homomorphisms from
`W_{1+∞}` to the cosets for `𝔤𝔩(1+M|L)`, for `𝔤𝔩(1)` and for the matter algebra of `𝔤𝔩(M|L)` that map `J`, `T`, `V` to
the explicit fields. Then the image of `φ(c)` in the free fields is `(φ₁ ⊗ φ₂)Δ(c)`, where `Δ` is the coproduct of
`W_{1+∞}`. -/
theorem rowHom_hookHom (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1)
    (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p (0 : Fin 1) Ψ i)
    (hφ₁ : ∀ i, (φ₁ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p₀ (0 : Fin 1) Ψ i) (hφ₂ : IsCosetHom φ₂)
    (hψ₁ : ψ₁ = hookLevel p₀ 1 Ψ) (hψ₂ : ψ₂ = -(sdim K p) / (Ψ * (Ψ - 1))) (c : W1Inf K 1 (-Ψ) (ψ₁ + ψ₂)) :
    rowHom p p₀ Ψ (φ c).1 = superTensorHom ((hookCoset p₀ (0 : Fin 1) Ψ).valHom.comp φ₁)
      ((cornerCoset p Ψ).valHom.comp φ₂) (W1Inf.coprod 1 (-Ψ) ψ₁ ψ₂ c) := by
  have hs : sigma₃ (1 : K) (-Ψ) = -(Ψ * (Ψ - 1)) := by unfold sigma₃ eps₃; ring
  have hl : ψ₁ = Ψ⁻¹ := by
    rw [hψ₁, hookLevel, sdim, Finset.univ_eq_empty, Finset.sum_empty, zero_div, sub_zero, Nat.cast_one, one_mul]
  refine DFunLike.congr_fun (W1Inf.hom_ext_lowSpin
    (f := (rowHom p p₀ Ψ).comp ((hookCoset p (0 : Fin 1) Ψ).valHom.comp φ))
    (g := (superTensorHom ((hookCoset p₀ (0 : Fin 1) Ψ).valHom.comp φ₁) ((cornerCoset p Ψ).valHom.comp φ₂)).comp
      (W1Inf.coprod 1 (-Ψ) ψ₁ ψ₂)) fun i => ?_) c
  refine Eq.trans ?_ (Miura.superTensorHom_coprod_lowSpin _ _ i).symm
  change rowHom p p₀ Ψ (φ _).1 = _
  rw [hφ, rowHom_hookField p p₀ Ψ h0 h1, hs, ← hl, ← hψ₂]
  refine congrArg₂ (fun t t' => LevelLimit.join _ _ _ t t' i) (funext fun j => ?_) (funext fun j => ?_)
  · exact congrArg _ (hφ₁ j).symm
  · fin_cases j
    · exact congrArg _ (congrArg Subtype.val hφ₂.1).symm
    · exact congrArg _ (congrArg Subtype.val hφ₂.2.1).symm
    · exact congrArg _ (congrArg Subtype.val hφ₂.2.2).symm

end Action

/-! ### The theorem for the line spaces -/

section Lines

variable {J' J₀ : Type*} {ψ₁ ψ₂ : K} {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) (ψ₁ + ψ₂)) (hookCoset p (0 : Fin 1) Ψ).carrier}
  {φ₁ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ₁) (hookCoset p₀ (0 : Fin 1) Ψ).carrier}
  {φ₂ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ₂) (cornerCoset p Ψ).carrier} [Finite J] [Finite J₁] [Finite J₂] [Finite J']
  [Unique J₀] (σ : GlRep K p J') (σ₀ : GlRep K p₀ J₀)

/-- **The embedding of the line spaces for `N = M + 1`.** Let `Ψ` be irrational. Let `ρ`, `ρ₁`, `ρ₂` be representations
of `𝔤𝔩(1+M|L)`, `𝔤𝔩(1)`, `𝔤𝔩(M|L)` that belong together, and let `σ` be a representation of `𝔤𝔩(M|L)`, all with finite
bases. Then there is an injective homomorphism of modules over `W_{1+∞}` from the line space of `(ρ, σ)` for `N = M + 1`
to the tensor product of the line space of `ρ₁` for `M = L = 0`, `N = 1`, which is the module of one free boson, and of
the line space of `(ρ₂, σ)` for `N = M`. Here `σ₀` is a representation of the zero Lie superalgebra on a one-dimensional
space. The algebra `W_{1+∞}` acts on the line spaces through the homomorphisms `φ`, `φ₁`, `φ₂` to the cosets that map
`J`, `T`, `V` to the explicit fields, and on the tensor product through its coproduct. -/
theorem exists_hookLine_row (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ) (h : ρ.IsBlockPair (rowSplit I I₀) ρ₁ ρ₂)
    (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p (0 : Fin 1) Ψ i)
    (hφ₁ : ∀ i, (φ₁ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p₀ (0 : Fin 1) Ψ i) (hφ₂ : IsCosetHom φ₂)
    (hψ₁ : ψ₁ = hookLevel p₀ 1 Ψ) (hψ₂ : ψ₂ = -(sdim K p) / (Ψ * (Ψ - 1))) :
    letI := hookLineAct ρ φ σ
    letI := hookLineAct ρ₁ φ₁ σ₀
    letI := matterLineAct ρ₂ σ φ₂
    letI := W1Inf.tensorModule 1 (-Ψ) ψ₁ ψ₂ (hookLine (0 : Fin 1) Ψ ρ₁ σ₀) (matterLine Ψ ρ₂ σ)
    ∃ g : hookLine (0 : Fin 1) Ψ ρ σ →ₗ[K] hookLine (0 : Fin 1) Ψ ρ₁ σ₀ ⊗[K] matterLine Ψ ρ₂ σ, Function.Injective g ∧
      VertexModule.IsHom K (W1Inf K 1 (-Ψ) (ψ₁ + ψ₂))
        (M' := hookLine (0 : Fin 1) Ψ ρ₁ σ₀ ⊗[K] matterLine Ψ ρ₂ σ) g := by
  have : CharZero K := algebraRat.charZero K
  let := hookLineAct ρ φ σ
  obtain ⟨f, hf, hfm, hf₀⟩ := exists_rowLift Ψ ρ₁ ρ₂ h
  -- all vectors of the Weyl module of `ρ₁` have the same parity
  obtain ⟨r, hr⟩ := h.irreducible₁.isBalanced
  have hr' : ∀ v ∈ closedWeyl (0 : Fin 1) Ψ ρ₁, proj (𝕜 := K) r v = v := fun v hv =>
    ColumnSplit.weyl_homog_of_isEmpty (0 : Fin 1) Ψ ρ₁ (fun j => by
      rw [hr, ColumnSplit.weightParity_of_isEmpty, Parity.add_even]) hv.1
  -- the map of the homomorphisms from `σ`
  let R : hookLine (0 : Fin 1) Ψ ρ σ →ₗ[K] homSpace ((matterExtCurrents Ψ ρ₂).map (tensorInrHom (𝕜 := K)
      (V := NegExt (0 : Fin 1) Ψ ρ₁))) (tmulSpan (closedWeyl (0 : Fin 1) Ψ ρ₁) (matterModule Ψ ρ₂)) σ :=
    (LinearMap.pi fun j => f ∘ₗ LinearMap.proj j ∘ₗ (hookLine (0 : Fin 1) Ψ ρ σ).subtype).codRestrict _ fun Φ =>
      comp_mem_homSpace Φ.2 f (fun x n v => by
        refine Eq.trans ?_ (hf (innerCurr p (0 : Fin 1) Ψ x) n v).symm
        rw [rowExtHom_innerCurr]
        rfl) fun v hv => by
          rw [closedWeyl_one] at hv ⊢
          exact hfm v hv
  have hR : Function.Injective R := (injective_iff_map_eq_zero _).mpr fun Φ hΦ => Subtype.ext (funext fun j =>
    hf₀ inferInstance hΨ _ (Φ.2.1 j).1 (congrFun (congrArg Subtype.val hΦ) j))
  refine ⟨(homTensorEquivRight hr').symm.toLinearMap ∘ₗ R, (homTensorEquivRight hr').symm.injective.comp hR,
    isHom_homTensorEquivRight_symm_comp _ _ (negIncl_commute ρ₁ φ₁) (matterIncl_commute ρ₂ φ₂)
      (fun c => negIncl_mem_stab (0 : Fin 1) Ψ ρ₁ (φ₁ c).2.1) (fun _ => matterIncl_mem_stab Ψ ρ₂ _)
      (W1Inf.coprod 1 (-Ψ) ψ₁ ψ₂) hr' R fun n a Φ j => ?_⟩
  refine (hf (φ a).1 n (Φ.1 j)).trans (congrArg (fun x => prod (𝕜 := K) n x (f (Φ.1 j))) ?_)
  change rowIncl Ψ ρ₁ ρ₂ (rowHom p p₀ Ψ (φ a).1) = _
  rw [rowHom_hookHom (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) hφ hφ₁ hφ₂ hψ₁ hψ₂]
  -- the composition of two tensor products of homomorphisms
  generalize W1Inf.coprod 1 (-Ψ) ψ₁ ψ₂ a = t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => rfl

/-- **The embedding of the line spaces for `N = M + 1`, for representations given by Young diagrams.** Let `ρ` have the
contravariant type `l`, let the type of `ρ₁` be the first row of `l`, and let the type of `ρ₂` be `l` without the first
row. Then for irrational `Ψ` there is an injective homomorphism of modules over `W_{1+∞}` from the line space of
`(ρ, σ)` for `N = M + 1` to the tensor product of the line space of `ρ₁` for `M = L = 0`, `N = 1`, and of the line space
of `(ρ₂, σ)` for `N = M`. The actions of `W_{1+∞}` are those of `exists_hookLine_row`. -/
theorem exists_hookLine_row_of_isContravariant (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ) {l : YoungDiagram}
    (hρ : ρ.IsContravariant l) (hρ₁ : ρ₁.IsContravariant (outerPart l 1 0)) (hρ₂ : ρ₂.IsContravariant (innerPart l 1 0))
    (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p (0 : Fin 1) Ψ i)
    (hφ₁ : ∀ i, (φ₁ (W1Inf.lowSpin 1 (-Ψ) _ i)).1 = hookField p₀ (0 : Fin 1) Ψ i) (hφ₂ : IsCosetHom φ₂)
    (hψ₁ : ψ₁ = hookLevel p₀ 1 Ψ) (hψ₂ : ψ₂ = -(sdim K p) / (Ψ * (Ψ - 1))) :
    letI := hookLineAct ρ φ σ
    letI := hookLineAct ρ₁ φ₁ σ₀
    letI := matterLineAct ρ₂ σ φ₂
    letI := W1Inf.tensorModule 1 (-Ψ) ψ₁ ψ₂ (hookLine (0 : Fin 1) Ψ ρ₁ σ₀) (matterLine Ψ ρ₂ σ)
    ∃ g : hookLine (0 : Fin 1) Ψ ρ σ →ₗ[K] hookLine (0 : Fin 1) Ψ ρ₁ σ₀ ⊗[K] matterLine Ψ ρ₂ σ, Function.Injective g ∧
      VertexModule.IsHom K (W1Inf K 1 (-Ψ) (ψ₁ + ψ₂))
        (M' := hookLine (0 : Fin 1) Ψ ρ₁ σ₀ ⊗[K] matterLine Ψ ρ₂ σ) g := by
  have : CharZero K := algebraRat.charZero K
  have c₁ : evenCount (rowParity (n := 1) p₀) = 1 := by
    rw [evenCount, Finset.card_filter, Fintype.sum_sum_type, Fin.sum_univ_one, Finset.sum_of_isEmpty]
    rfl
  have c₂ : oddCount (rowParity (n := 1) p₀) = 0 := by
    rw [oddCount, Finset.card_filter, Fintype.sum_sum_type, Fin.sum_univ_one, Finset.sum_of_isEmpty]
    rfl
  exact exists_hookLine_row σ σ₀ hΨ (hρ.isBlockPair rowSplit_par (by rwa [c₁, c₂]) (by rwa [c₁, c₂])) hφ hφ₁ hφ₂ hψ₁ hψ₂

end Lines

end W1Infinity.BRST.Hook
