module

public import W1Infinity.BRST.Representations.BlockTypes
public import W1Infinity.BRST.LineOperators.Spaces.HookSpaces
public import W1Infinity.BRST.LineOperators.Blocks.MatterModules
public import W1Infinity.BRST.LineOperators.Blocks.RowFields

import W1Infinity.BRST.Weyl.LettersElimination
import W1Infinity.BRST.LineOperators.Spaces.LineCohomology
import Mathlib.Tactic.Abel

/-!
# One additional row: the lowest vectors in the free fields

Let `ρ₁` be a representation of `𝔤𝔩(1)` and `ρ₂` a representation of `𝔤𝔩(M|L)`. This file contains the preparations for
the free field realization of the Weyl modules of `𝔤𝔩(1+M|L)` in `RowEmbedding`.

* `RowExt Ψ ρ₁ ρ₂`: the affine algebra of `𝔤𝔩(1)` with the letters of `ρ₁`, times the matter algebra of `𝔤𝔩(M|L)` with
  the letters of `ρ₂`. `rowModule Ψ ρ₁ ρ₂` is the tensor product of the Weyl module of `ρ₁` and the matter module of
  `ρ₂`.
* `rowExtHom`: the free field realization `rowHom` with values in this algebra. The currents of `𝔤𝔩(M|L)` are mapped to
  `1 ⊗ D_ab` with the total currents `D_ab` of the matter algebra (`rowExtHom_innerCurr`).
* `rowEnergy`: twice the conformal weight for which the currents and `y_a` have the weight one, and `x_a` and the
  letters of the representations the weight zero. The images of all currents of `𝔤𝔩(1+M|L)` have the weight one
  (`rowEnergy_neg`).
* `rowLowest`: the vectors of `rowModule` that have the energy zero. They are stable under the zero modes of the
  currents of `𝔤𝔩(1+M|L)` (`rowLowest_invariant`).
* `rowTop`: the copy of `ρ₁ ⊗ ρ₂` in `rowLowest`. The zero modes of the currents of `𝔤𝔩(1)` and `𝔤𝔩(M|L)` act on it by
  the two representations (`rowTop_levi`), and the zero modes of `E_ao` annihilate it (`rowTop_lower`).
* `exists_rowTop_mem`: **every nonzero subspace of `rowLowest` that is stable under the zero modes of the currents
  contains a nonzero vector of `ρ₁ ⊗ ρ₂`.**

*Proof of the last statement.* The lowest vectors are the polynomials in the letters `x_a₍₋₁₎` with coefficients in
`ρ₁ ⊗ ρ₂`. The current `E_ao` is mapped to `y_a`. Its zero mode is, up to a sign, the derivative with respect to
`x_a₍₋₁₎`. The other annihilation operators of the pairs vanish on the lowest vectors, because they lower the energy. So
a nonzero stable subspace contains a nonzero vector that is annihilated by all annihilation operators of the pairs. Such
a vector contains no letters `x_a`, `y_a`. Therefore it has the energy zero also if one gives the weight `1/2` to `x_a`
and `y_a`. For these weights the vectors of the energy zero are the combinations of the letters of `ρ₁ ⊗ ρ₂`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE OneCalc
open Cohomology (tmulSpan tmul_mem_tmulSpan stab tmul_mem_stab)
open Module.End (eigenspace mem_eigenspace_iff)
open scoped TensorProduct

/-! ### Weights of the free field realization -/

section Weights

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] {p : I → Parity} {Ψ : K} {W W' : Type*}
  [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W] [AddCommGroup W'] [Module K W'] [VertexSuperAlgebra K W']

/-- A homomorphism maps the currents `freeCurrent` that are formed with free fields to the currents that are formed with
the images of these fields. -/
theorem map_freeCurrent (f : VertexAlgHom K W W') (h : W) (A : I × I → W) (ψ : I ⊕ I → W) (x : Option I × Option I) :
    f (freeCurrent p Ψ h A ψ x) = freeCurrent p Ψ (f h) (fun x => f (A x)) (fun a => f (ψ a)) x := by
  rcases x with ⟨_ | a, _ | b⟩ <;>
    simp only [freeCurrent, map_add, map_sub, map_sum, map_smul, VertexAlgHom.map_prod, VertexAlgHom.map_T]

/-- **The weights of the free field realization.** Give the conformal weight one to `h`, `A_ab`, `y_a` and the weight
zero to `x_a`. Then all currents of `𝔤𝔩(1+M|L)` have the weight one. -/
theorem freeCurrent_mem {w : ℕ → Submodule K W} (hw : IsWeightFamily w) {h : W} {A : I × I → W} {ψ : I ⊕ I → W}
    (hh : h ∈ w 2) (hA : ∀ x, A x ∈ w 2) (hx : ∀ a, ψ (.inl a) ∈ w 0) (hy : ∀ a, ψ (.inr a) ∈ w 2)
    (x : Option I × Option I) : freeCurrent p Ψ h A ψ x ∈ w 2 := by
  have hs : ∀ {f : I → W}, (∀ i, f i ∈ w 2) → ∑ i, f i ∈ w 2 := fun h => Submodule.sum_mem _ fun i _ => h i
  rcases x with ⟨_ | a, _ | b⟩
  · exact sub_mem hh (hs fun b => hw.prod (hy b) (hx b) rfl)
  · refine sub_mem (sub_mem (sub_mem (hw.prod hh (hx b) rfl) (hs fun c => Submodule.smul_mem _ _
      (hw.prod (hA _) (hx c) rfl))) (hs fun c => hw.prod (hy c) (hw.prod (hx c) (hx b) rfl) rfl)) ?_
    exact Submodule.smul_mem _ _ (hw.T (hx b) rfl)
  · exact hy a
  · exact add_mem (hA _) (hw.prod (hy a) (hx b) rfl)

end Weights

variable {K : Type*} [Field K] [Algebra ℚ K] {I I₀ J J₁ J₂ : Type*} [Fintype I] [DecidableEq I] [Fintype I₀]
  [DecidableEq I₀] {p : I → Parity} {p₀ : I₀ → Parity} (Ψ : K) (ρ₁ : GlRep K (rowParity (n := 1) p₀) J₁)
  (ρ₂ : GlRep K p J₂)

/-! ### The algebra and the module -/

/-- **The affine algebra of `𝔤𝔩(1)` times the matter algebra of `𝔤𝔩(M|L)`, with letters.** -/
abbrev RowExt : Type _ := NegExt (0 : Fin 1) Ψ ρ₁ ⊗[K] MatterExt Ψ ρ₂

/-- The inclusion of the algebra without letters. -/
def rowIncl : VertexAlgHom K (NegAlgebra p₀ (0 : Fin 1) Ψ ⊗[K] Matter p Ψ) (RowExt Ψ ρ₁ ρ₂) :=
  superTensorHom (negIncl (0 : Fin 1) Ψ ρ₁) (matterIncl Ψ ρ₂)

/-- **The module for one additional row**: the tensor product of the Weyl module of `ρ₁` and the matter module of `ρ₂`.
-/
def rowModule : Submodule K (RowExt Ψ ρ₁ ρ₂) := tmulSpan (weyl (negRep (0 : Fin 1) Ψ ρ₁)) (matterModule Ψ ρ₂)

/-- The modes of the elements of the algebra without letters preserve this module. -/
private theorem rowIncl_mem_stab (u : NegAlgebra p₀ (0 : Fin 1) Ψ ⊗[K] Matter p Ψ) :
    rowIncl Ψ ρ₁ ρ₂ u ∈ stab (rowModule Ψ ρ₁ ρ₂) := by
  induction u using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | tmul u v =>
    exact tmul_mem_stab (fun q _ hv => proj_mem_weyl _ q hv)
      (matterModule_graded Ψ ρ₂) (fun n _ hv => prod_mem_weyl _ u n hv) (matterIncl_mem_stab Ψ ρ₂ v)

/-- The fields `x_a`, `y_a` in the algebra with letters. -/
private theorem rowIncl_pair (a : I ⊕ I) : rowIncl Ψ ρ₁ ρ₂ (vac (𝕜 := K) ⊗ₜ matterPair p Ψ a) =
    vac (𝕜 := K) ⊗ₜ[K] matterIncl Ψ ρ₂ (matterPair p Ψ a) := by
  change negIncl (0 : Fin 1) Ψ ρ₁ (vac (𝕜 := K)) ⊗ₜ[K] _ = _
  rw [VertexAlgHom.map_vac]
  rfl

/-! ### The energy -/

/-- The weights of the generators of the affine algebra of `𝔤𝔩(1)` with letters: the current has the conformal weight
one, and the letters have the weight zero. -/
def oneRowWeight : Weight ((negOPE p₀ (0 : Fin 1) Ψ).extend (negRep (0 : Fin 1) Ψ ρ₁)) :=
  (hookWeight p₀ (0 : Fin 1) Ψ).extend (negRep (0 : Fin 1) Ψ ρ₁) (fun _ => 0) fun a _ _ _ => by
    change 0 + 2 = 2 * (1 + (_ - _)) + 0
    rw [Subsingleton.elim (col (0 : Fin 1) a.1.1) (col (0 : Fin 1) a.1.2), Nat.sub_self]

omit [Algebra ℚ K] in
private theorem hookWeight_pos (x : Neg I₀ (0 : Fin 1)) : 0 < (hookWeight p₀ (0 : Fin 1) Ψ).wt x :=
  Nat.mul_pos Nat.zero_lt_two (Nat.add_pos_left Nat.one_pos _)

/-- The Weyl module of `ρ₁` is spanned by eigenvectors of the energy. -/
private theorem hasEnergies_oneRowWeight : HasEnergies (oneRowWeight Ψ ρ₁).energy (weyl (negRep (0 : Fin 1) Ψ ρ₁)) :=
  hasEnergies_weyl _ _ _ rfl (hookWeight_pos Ψ)

/-- The vectors of the energy zero in the Weyl module of `ρ₁` are the combinations of the letters. -/
private theorem exists_letterMap_eq_of_oneRowWeight {v : NegExt (0 : Fin 1) Ψ ρ₁}
    (hv : v ∈ weyl (negRep (0 : Fin 1) Ψ ρ₁)) (h0 : (oneRowWeight Ψ ρ₁).energy v = 0) :
    ∃ u, letterMap (negRep (0 : Fin 1) Ψ ρ₁) u = v := exists_letterMap_eq _ _ _ rfl (hookWeight_pos Ψ) hv h0

/-- **The energy for one additional row**: twice the conformal weight for which the currents and `y_a` have the weight
one, and `x_a` and the letters of the representations the weight zero. -/
def rowEnergy : Module.End K (RowExt Ψ ρ₁ ρ₂) :=
  tensorSum (oneRowWeight Ψ ρ₁).energy (matterEnergy Ψ ρ₂ (ghostWeight p))

/-- This operator is an energy operator. -/
theorem isEnergy_rowEnergy : IsEnergy (rowEnergy Ψ ρ₁ ρ₂) :=
  ((oneRowWeight Ψ ρ₁).isEnergy rfl).tensor (isEnergy_matterEnergy Ψ ρ₂ (ghostWeight p) rfl)

/-- The energy of a vector of the matter algebra of `𝔤𝔩(M|L)` with letters. -/
private theorem rowEnergy_inr (c : MatterExt Ψ ρ₂) : rowEnergy Ψ ρ₁ ρ₂ (vac (𝕜 := K) ⊗ₜ c) =
    vac (𝕜 := K) ⊗ₜ matterEnergy Ψ ρ₂ (ghostWeight p) c := by
  rw [rowEnergy, tensorSum_tmul, Voa.vac_eq, Weight.energy_vac, TensorProduct.zero_tmul, zero_add]

/-- The fields `x_a` have the energy zero. -/
private theorem rowEnergy_x (a : I) :
    rowEnergy Ψ ρ₁ ρ₂ (rowIncl Ψ ρ₁ ρ₂ (vac (𝕜 := K) ⊗ₜ matterPair p Ψ (.inl a))) = 0 := by
  rw [rowIncl_pair, rowEnergy_inr, matterEnergy_pair, show (ghostWeight (R := K) p).wt (.inl a) = 0 from rfl,
    Nat.cast_zero, zero_smul, TensorProduct.tmul_zero]

/-- The fields `y_a` have the energy two. -/
private theorem rowEnergy_y (a : I) : rowEnergy Ψ ρ₁ ρ₂ (rowIncl Ψ ρ₁ ρ₂ (vac (𝕜 := K) ⊗ₜ matterPair p Ψ (.inr a))) =
    (2 : K) • rowIncl Ψ ρ₁ ρ₂ (vac (𝕜 := K) ⊗ₜ matterPair p Ψ (.inr a)) := by
  rw [rowIncl_pair, rowEnergy_inr, matterEnergy_pair, show (ghostWeight (R := K) p).wt (.inr a) = 2 from rfl,
    Nat.cast_ofNat, TensorProduct.tmul_smul]

/-- The currents `A_ab` have the energy two. -/
private theorem rowEnergy_curr (x : I × I) : rowEnergy Ψ ρ₁ ρ₂ (rowIncl Ψ ρ₁ ρ₂ (vac (𝕜 := K) ⊗ₜ matterCurr p Ψ x)) =
    (2 : K) • rowIncl Ψ ρ₁ ρ₂ (vac (𝕜 := K) ⊗ₜ matterCurr p Ψ x) := by
  change rowEnergy Ψ ρ₁ ρ₂ (negIncl (0 : Fin 1) Ψ ρ₁ (vac (𝕜 := K)) ⊗ₜ matterIncl Ψ ρ₂ (matterCurr p Ψ x)) =
    (2 : K) • (negIncl (0 : Fin 1) Ψ ρ₁ (vac (𝕜 := K)) ⊗ₜ[K] matterIncl Ψ ρ₂ (matterCurr p Ψ x))
  rw [VertexAlgHom.map_vac, rowEnergy_inr, matterEnergy_curr, TensorProduct.tmul_smul]

/-- The current `h` has the energy two. -/
private theorem rowEnergy_h (r s : Row 1 I₀) :
    rowEnergy Ψ ρ₁ ρ₂ (rowIncl Ψ ρ₁ ρ₂ (neg p₀ (0 : Fin 1) Ψ r s ⊗ₜ vac (𝕜 := K))) =
      (2 : K) • rowIncl Ψ ρ₁ ρ₂ (neg p₀ (0 : Fin 1) Ψ r s ⊗ₜ vac (𝕜 := K)) := by
  have h : ((oneRowWeight Ψ ρ₁).wt (.inl ⟨(r, s), (deg_one_column (r, s)).le⟩) : K) = 2 := by
    change ((2 * (1 + (_ - _)) : ℕ) : K) = 2
    rw [Subsingleton.elim (col (0 : Fin 1) r) (col (0 : Fin 1) s), Nat.sub_self]
    norm_num
  rw [neg_eq_gen p₀ (0 : Fin 1) Ψ (deg_one_column (r, s)).le]
  change rowEnergy Ψ ρ₁ ρ₂ (extendHom _ (Voa.gen _ _) ⊗ₜ matterIncl Ψ ρ₂ (vac (𝕜 := K))) =
    (2 : K) • (extendHom _ (Voa.gen _ _) ⊗ₜ[K] matterIncl Ψ ρ₂ (vac (𝕜 := K)))
  rw [VertexAlgHom.map_vac, extendHom_gen, rowEnergy, tensorSum_tmul,
    (isEnergy_matterEnergy Ψ ρ₂ (ghostWeight p) rfl).map_vac, TensorProduct.tmul_zero, add_zero, Weight.energy_gen, h,
    TensorProduct.smul_tmul']

/-! ### The homomorphism -/

section Hom

variable [IsEmpty I₀]

/-- **The free field realization for one additional row**, as a homomorphism to the algebra with letters. -/
def rowExtHom : VertexAlgHom K (NegAlgebra p (0 : Fin 1) Ψ) (RowExt Ψ ρ₁ ρ₂) :=
  (rowIncl Ψ ρ₁ ρ₂).comp (rowHom p p₀ Ψ)

/-- The modes of its values preserve the module for one additional row. -/
theorem rowExtHom_mem_stab (a : NegAlgebra p (0 : Fin 1) Ψ) : rowExtHom Ψ ρ₁ ρ₂ a ∈ stab (rowModule Ψ ρ₁ ρ₂) :=
  rowIncl_mem_stab Ψ ρ₁ ρ₂ _

/-- The images of the currents. -/
theorem rowExtHom_neg (r s : Row 1 I) :
    rowExtHom Ψ ρ₁ ρ₂ (neg p (0 : Fin 1) Ψ r s) = rowIncl Ψ ρ₁ ρ₂ (rowCurr p p₀ Ψ (r, s)) :=
  congrArg (rowIncl Ψ ρ₁ ρ₂) (rowHom_neg p p₀ Ψ r s)

/-- The current `E_ao` is mapped to `y_a`. -/
private theorem rowExtHom_neg_inr_inl (a : I) (i : Fin 1) : rowExtHom Ψ ρ₁ ρ₂ (neg p (0 : Fin 1) Ψ (.inr a) (.inl i)) =
    rowIncl Ψ ρ₁ ρ₂ (vac (𝕜 := K) ⊗ₜ matterPair p Ψ (.inr a)) := rowExtHom_neg Ψ ρ₁ ρ₂ _ _

/-- **The currents `E_ab` of `𝔤𝔩(M|L)` are mapped to the total currents** of the matter algebra with letters. -/
theorem rowExtHom_innerCurr (x : I × I) : rowExtHom Ψ ρ₁ ρ₂ (innerCurr p (0 : Fin 1) Ψ x) =
    vac (𝕜 := K) ⊗ₜ (matterExtCurrents Ψ ρ₂).X x := by
  refine (congrArg (rowIncl Ψ ρ₁ ρ₂) (rowHom_innerCurr p p₀ Ψ x)).trans ?_
  change negIncl (0 : Fin 1) Ψ ρ₁ (vac (𝕜 := K)) ⊗ₜ[K] matterIncl Ψ ρ₂ (totalCurrent p Ψ x) = _
  rw [VertexAlgHom.map_vac]
  rfl

/-- **The currents of `𝔤𝔩(1+M|L)` have the energy two.** -/
theorem rowEnergy_neg (r s : Row 1 I) : rowEnergy Ψ ρ₁ ρ₂ (rowExtHom Ψ ρ₁ ρ₂ (neg p (0 : Fin 1) Ψ r s)) =
    (2 : K) • rowExtHom Ψ ρ₁ ρ₂ (neg p (0 : Fin 1) Ψ r s) := by
  have h2 : ∀ {v}, rowEnergy Ψ ρ₁ ρ₂ v = (2 : K) • v → v ∈ eigenspace (rowEnergy Ψ ρ₁ ρ₂) ((2 : ℕ) : K) := fun h =>
    mem_eigenspace_iff.mpr (by rw [h, Nat.cast_ofNat])
  have h := freeCurrent_mem (p := p) (Ψ := Ψ) (isEnergy_rowEnergy Ψ ρ₁ ρ₂).isWeightFamily
    (h2 (rowEnergy_h Ψ ρ₁ ρ₂ (.inl 0) (.inl 0))) (fun x => h2 (rowEnergy_curr Ψ ρ₁ ρ₂ x))
    (ψ := fun a => rowIncl Ψ ρ₁ ρ₂ (vac (𝕜 := K) ⊗ₜ matterPair p Ψ a))
    (fun a => mem_eigenspace_iff.mpr (by rw [rowEnergy_x, Nat.cast_zero, zero_smul]))
    (fun a => h2 (rowEnergy_y Ψ ρ₁ ρ₂ a)) (rowOption I r, rowOption I s)
  rw [← map_freeCurrent] at h
  rw [rowExtHom_neg]
  exact (mem_eigenspace_iff.mp h).trans (congrArg (· • _) (Nat.cast_ofNat (R := K)))

end Hom

/-! ### The copy of `ρ₁ ⊗ ρ₂` -/

/-- **The copy of `ρ₁ ⊗ ρ₂` in the module for one additional row**: the tensor products of the letters. -/
def rowTop : (J₁ × J₂ →₀ K) →ₗ[K] RowExt Ψ ρ₁ ρ₂ := tmulMap (letterMap (negRep (0 : Fin 1) Ψ ρ₁)) (matterLetter Ψ ρ₂)

/-- The embedding is injective. -/
theorem rowTop_injective : Function.Injective (rowTop Ψ ρ₁ ρ₂) :=
  tmulMap_injective (letterMap_injective _ (negOPE_isLie p₀ (0 : Fin 1) Ψ)) (matterLetter_injective Ψ ρ₂)

/-- The lowest vectors: the vectors of the module for one additional row that have the energy zero. -/
def rowLowest : Submodule K (RowExt Ψ ρ₁ ρ₂) := rowModule Ψ ρ₁ ρ₂ ⊓ LinearMap.ker (rowEnergy Ψ ρ₁ ρ₂)

variable {Ψ ρ₁ ρ₂} in
/-- A vector of the module for one additional row is a lowest vector if and only if its energy is zero. -/
theorem mem_rowLowest {t : RowExt Ψ ρ₁ ρ₂} :
    t ∈ rowLowest Ψ ρ₁ ρ₂ ↔ t ∈ rowModule Ψ ρ₁ ρ₂ ∧ rowEnergy Ψ ρ₁ ρ₂ t = 0 := Iff.rfl

/-- The values of the embedding are lowest vectors. -/
theorem rowTop_mem (u : J₁ × J₂ →₀ K) : rowTop Ψ ρ₁ ρ₂ u ∈ rowLowest Ψ ρ₁ ρ₂ := by
  induction u using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add u v hu hv => rw [map_add]; exact add_mem hu hv
  | single j c =>
    rw [show Finsupp.single j c = pair (Finsupp.single j.1 c) (Finsupp.single j.2 1) by rw [pair_single, mul_one],
      rowTop, tmulMap_pair]
    refine mem_rowLowest.mpr ⟨tmul_mem_tmulSpan (letterMap_mem_weyl _ _) (matterLetter_mem _ _ _), ?_⟩
    rw [rowEnergy, tensorSum_tmul, matterEnergy_matterLetter, TensorProduct.tmul_zero, add_zero]
    exact (congrArg (· ⊗ₜ[K] _) (energy_letterMap _ _ _ _)).trans (TensorProduct.zero_tmul _ _)

variable {Ψ ρ₁ ρ₂}

/-- **Modes that annihilate the lowest vectors.** Let `a` be a vector of the energy `m`. Then the modes `a₍ₙ₎` with
`2(n + 1) > m` annihilate all lowest vectors. -/
theorem prod_rowLowest_eq_zero {a t : RowExt Ψ ρ₁ ρ₂} {m : ℤ} (ha : rowEnergy Ψ ρ₁ ρ₂ a = (m : K) • a)
    (ht : t ∈ rowLowest Ψ ρ₁ ρ₂) {n : ℤ} (hn : m < 2 * (n + 1)) : prod (𝕜 := K) n a t = 0 :=
  (isEnergy_rowEnergy Ψ ρ₁ ρ₂).prod_eq_zero ha (b := 0) (by
    rw [Int.cast_zero, zero_smul]; exact (mem_rowLowest.mp ht).2) (by omega)

/-- The letters of a representation in the affine algebra of `𝔤𝔩(1)` are homogeneous. -/
private theorem letterMap_homog (j : J₁) :
    proj (𝕜 := K) (ρ₁.par j) (letterMap (negRep (0 : Fin 1) Ψ ρ₁) (Finsupp.single j 1)) =
      letterMap (negRep (0 : Fin 1) Ψ ρ₁) (Finsupp.single j 1) := by
  rw [letterMap_single]
  exact Voa.gen_homog ((negOPE p₀ (0 : Fin 1) Ψ).extend (negRep (0 : Fin 1) Ψ ρ₁)) (.inr j)

/-- The nonnegative modes of the pairs annihilate the copy of `ρ₁ ⊗ ρ₂`. -/
private theorem rowPair_rowTop (a : I ⊕ I) (n : ℕ) (u : J₁ × J₂ →₀ K) :
    prod (𝕜 := K) (n : ℤ) (rowIncl Ψ ρ₁ ρ₂ (vac (𝕜 := K) ⊗ₜ matterPair p Ψ a)) (rowTop Ψ ρ₁ ρ₂ u) = 0 := by
  have hb : proj (𝕜 := K) ((pairOPE K p).par a) (matterIncl Ψ ρ₂ (matterPair p Ψ a)) =
      matterIncl Ψ ρ₂ (matterPair p Ψ a) := by
    rw [← VertexAlgHom.map_proj]
    exact congrArg _ (((CosetInvariants.tensorInrHom (𝕜 := K) (V := VGl p Ψ) (W := Pairs K p)).map_proj _ _).symm.trans
      (congrArg _ ((gen_hasOPE (pairOPE K p)).homog a)))
  rw [rowIncl_pair]
  refine (prod_tmulMap_inr (ρ₁ := ρ₁) letterMap_homog hb (A := 0) (fun u => ?_) u).trans ?_
  · rw [matterPair_matterLetter, LinearMap.zero_apply, map_zero]
  · rw [mapPair, TensorProduct.map_zero_right, LinearMap.zero_comp, LinearMap.comp_zero, LinearMap.zero_apply, map_zero]

/-! ### The action of the zero modes on the copy of `ρ₁ ⊗ ρ₂` -/

variable [IsEmpty I₀]

variable (I I₀) in
/-- **The decomposition of the rows** of `𝔤𝔩(1+M|L)` into the additional row and the rows of `𝔤𝔩(M|L)`. -/
def rowSplit : Row 1 I ≃ Row 1 I₀ ⊕ I := (Equiv.sumEmpty (Fin 1) I₀).symm.sumCongr (Equiv.refl I)

omit [Fintype I] [DecidableEq I] [Fintype I₀] [DecidableEq I₀] in
/-- The decomposition respects the parities. -/
theorem rowSplit_par (r : Row 1 I) :
    rowParity (n := 1) p r = Sum.elim (rowParity (n := 1) p₀) p (rowSplit I I₀ r) := by rcases r with i | a <;> rfl

omit [Fintype I] [DecidableEq I] [Fintype I₀] [DecidableEq I₀] in
/-- The only row of `𝔤𝔩(1)` corresponds to the additional row. -/
private theorem rowSplit_symm_inl (r : Row 1 I₀) : (rowSplit I I₀).symm (.inl r) = .inl 0 := by
  rcases r with i | a
  · exact congrArg Sum.inl (Subsingleton.elim _ _)
  · exact isEmptyElim a

/-- **The zero modes of the currents of `𝔤𝔩(1)` and `𝔤𝔩(M|L)`** act on the copy of `ρ₁ ⊗ ρ₂` by the two representations.
-/
theorem rowTop_levi (x : (Row 1 I₀ × Row 1 I₀) ⊕ (I × I)) (u : J₁ × J₂ →₀ K) :
    prod (𝕜 := K) 0 (rowExtHom Ψ ρ₁ ρ₂ (neg p (0 : Fin 1) Ψ (leviUnit (rowSplit I I₀) x).1
      (leviUnit (rowSplit I I₀) x).2)) (rowTop Ψ ρ₁ ρ₂ u) = rowTop Ψ ρ₁ ρ₂ (ρ₁.outerOp ρ₂ x u) := by
  rcases x with ⟨r, s⟩ | ⟨a, b⟩
  · -- the current `h - ∑ y_b x_b`
    have hr : ∀ r : Row 1 I₀, r = .inl 0 := fun r => by
      rcases r with i | a
      · exact congrArg Sum.inl (Subsingleton.elim _ _)
      · exact isEmptyElim a
    have h1 : ∀ u, prod (𝕜 := K) 0 (negIncl (0 : Fin 1) Ψ ρ₁ (neg p₀ (0 : Fin 1) Ψ (.inl 0) (.inl 0)))
        (letterMap (negRep (0 : Fin 1) Ψ ρ₁) u) = letterMap (negRep (0 : Fin 1) Ψ ρ₁) (ρ₁.op (.inl 0, .inl 0) u) :=
      fun u => by
        rw [neg_eq_gen p₀ (0 : Fin 1) Ψ (deg_one_column (.inl 0, .inl 0)).le, extendHom_gen, Voa.prod_gen,
          op_letterMap_zero]
        rfl
    have hp := (((matter_hasOPE p Ψ).inr.map (CosetInvariants.tensorInrHom (𝕜 := K)
      (V := NegAlgebra p₀ (0 : Fin 1) Ψ))).map (rowIncl Ψ ρ₁ ρ₂)).homog
    have h2 : ∀ b, prod (𝕜 := K) 0 (prod (𝕜 := K) (-1) (rowIncl Ψ ρ₁ ρ₂ (vac (𝕜 := K) ⊗ₜ matterPair p Ψ (.inr b)))
        (rowIncl Ψ ρ₁ ρ₂ (vac (𝕜 := K) ⊗ₜ matterPair p Ψ (.inl b)))) (rowTop Ψ ρ₁ ρ₂ u) = 0 := fun b =>
      Cohomology.normal_of_killed (hp (.inr b)) (hp (.inl b)) (fun n => rowPair_rowTop _ n u)
        (fun n => rowPair_rowTop _ n u) 0
    rw [hr r, hr s]
    change prod (𝕜 := K) 0 (rowExtHom Ψ ρ₁ ρ₂ (neg p (0 : Fin 1) Ψ ((rowSplit I I₀).symm (.inl (.inl 0)))
      ((rowSplit I I₀).symm (.inl (.inl 0))))) _ = _
    rw [rowSplit_symm_inl, rowExtHom_neg]
    change prod (𝕜 := K) 0 (rowIncl Ψ ρ₁ ρ₂ (_ - ∑ b, _)) _ = _
    rw [map_sub, map_sum, map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply, Finset.sum_eq_zero fun b _ => by
      rw [VertexAlgHom.map_prod, h2], sub_zero]
    change prod (𝕜 := K) 0 (negIncl (0 : Fin 1) Ψ ρ₁ (neg p₀ (0 : Fin 1) Ψ (.inl 0) (.inl 0)) ⊗ₜ
      matterIncl Ψ ρ₂ (vac (𝕜 := K))) _ = _
    rw [VertexAlgHom.map_vac]
    exact prod_tmulMap_inl h1 u
  · -- the total currents of the matter algebra
    refine (congrArg (fun v => prod (𝕜 := K) 0 v _) (rowExtHom_innerCurr Ψ ρ₁ ρ₂ (a, b))).trans ?_
    exact prod_tmulMap_inr letterMap_homog ((matterExtCurrents Ψ ρ₂).par (a, b)) (total_matterLetter Ψ ρ₂ (a, b)) u

/-- The zero modes of the currents `E_ao`, `a ∈ I`, annihilate the copy of `ρ₁ ⊗ ρ₂`. -/
theorem rowTop_lower (a : I) (r : Row 1 I₀) (u : J₁ × J₂ →₀ K) :
    prod (𝕜 := K) 0 (rowExtHom Ψ ρ₁ ρ₂ (neg p (0 : Fin 1) Ψ ((rowSplit I I₀).symm (.inr a))
      ((rowSplit I I₀).symm (.inl r)))) (rowTop Ψ ρ₁ ρ₂ u) = 0 := by
  rw [rowSplit_symm_inl]
  refine (congrArg (fun v => prod (𝕜 := K) 0 v _) (rowExtHom_neg_inr_inl Ψ ρ₁ ρ₂ a 0)).trans ?_
  exact rowPair_rowTop (.inr a) 0 u

/-- The lowest vectors are stable under the zero modes of the currents. -/
theorem rowLowest_invariant : Invariant (fun x : Row 1 I × Row 1 I => prod (𝕜 := K) 0
    (rowExtHom Ψ ρ₁ ρ₂ (neg p (0 : Fin 1) Ψ x.1 x.2))) (rowLowest Ψ ρ₁ ρ₂) := fun x t ht => by
  refine mem_rowLowest.mpr ⟨rowExtHom_mem_stab Ψ ρ₁ ρ₂ _ 0 t (mem_rowLowest.mp ht).1, ?_⟩
  have h := (isEnergy_rowEnergy Ψ ρ₁ ρ₂).prod_eq (a := 2) (b := 0) (by
    rw [rowEnergy_neg, Int.cast_ofNat]) (y := t) (by
      rw [Int.cast_zero, zero_smul]; exact (mem_rowLowest.mp ht).2)
        (x := rowExtHom Ψ ρ₁ ρ₂ (neg p (0 : Fin 1) Ψ x.1 x.2)) 0
  exact h.trans (by norm_num)

omit [Fintype I] in
/-- A vector of `V ⊗ Sb` without letters `x`, `y` has the energy zero for all weights of the letters. -/
private theorem ghost_energy_eq_zero {V : Type*} [AddCommGroup V] [Module K V] {t : V ⊗[K] Pairs K p}
    (ht : tensorSum (0 : Module.End K V) (pairWeight p).energy t = 0) :
    tensorSum (0 : Module.End K V) (ghostWeight p).energy t = 0 := by
  have : CharZero K := algebraRat.charZero K
  have h := (hasEnergies_top iSup_eigenspace_zero).mem_tmulSpan_zero hasEnergies_pairWeight
    (by rw [Cohomology.tmulSpan_top]; exact Submodule.mem_top) ht
  rw [top_inf_eq, top_inf_eq, ker_pairWeight_energy] at h
  refine (Submodule.span_le (p := LinearMap.ker (tensorSum (0 : Module.End K V) (ghostWeight p).energy))).mpr ?_ h
  rintro _ ⟨v, -, w, hw, rfl⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  change tensorSum (0 : Module.End K V) (ghostWeight p).energy (v ⊗ₜ (c • vac (𝕜 := K))) = 0
  rw [tensorSum_tmul, LinearMap.zero_apply, TensorProduct.zero_tmul, zero_add, map_smul,
    ((ghostWeight p).isEnergy rfl).map_vac, smul_zero, TensorProduct.tmul_zero]

/-- **Every nonzero submodule of the space of the lowest vectors contains a nonzero vector of `ρ₁ ⊗ ρ₂`.** The zero
modes of the currents `E_ao` act on the lowest vectors, up to a sign, as derivatives with respect to the letters
`x_a₍₋₁₎`. -/
theorem exists_rowTop_mem {S : Submodule K (RowExt Ψ ρ₁ ρ₂)} (hS : S ≤ rowLowest Ψ ρ₁ ρ₂)
    (hinv : Invariant (fun x : Row 1 I × Row 1 I => prod (𝕜 := K) 0
      (rowExtHom Ψ ρ₁ ρ₂ (neg p (0 : Fin 1) Ψ x.1 x.2))) S)
    (h0 : S ≠ ⊥) : ∃ u, u ≠ 0 ∧ rowTop Ψ ρ₁ ρ₂ u ∈ S := by
  have : CharZero K := algebraRat.charZero K
  let ψ : I ⊕ I → RowExt Ψ ρ₁ ρ₂ := fun a => vac (𝕜 := K) ⊗ₜ (vac (𝕜 := K) ⊗ₜ Voa.gen (pairOPE K p) a)
  have hψ : ∀ a, rowIncl Ψ ρ₁ ρ₂ (vac (𝕜 := K) ⊗ₜ matterPair p Ψ a) = ψ a := fun a => by
    rw [rowIncl_pair, matterIncl_pair]
  have h₂ : HasOPE (pairOPE K p) fun a => vac (𝕜 := K) (V := ρ₂.Ext (Ψ - sdim K p) 1) ⊗ₜ[K] Voa.gen (pairOPE K p) a :=
    (gen_hasOPE (pairOPE K p)).map (CosetInvariants.tensorInrHom (𝕜 := K))
  have h : HasOPE (pairOPE K p) ψ := h₂.map (CosetInvariants.tensorInrHom (𝕜 := K))
  -- the energy of the pairs
  have hE : pairEnergy K p ψ = tensorSum (0 : Module.End K (NegExt (0 : Fin 1) Ψ ρ₁))
      (tensorSum (0 : Module.End K (ρ₂.Ext (Ψ - sdim K p) 1)) (pairWeight p).energy) := by
    rw [pairEnergy_inr h₂, pairEnergy_inr (gen_hasOPE (pairOPE K p)), pairEnergy_gen]
  -- the space `S` is stable under all annihilation operators of the pairs
  have hstab : ∀ a : (I ⊕ I) × ℕ, a ∈ Set.univ → ∀ t ∈ S, prod (𝕜 := K) (a.2 : ℤ) (ψ a.1) t ∈ S := by
    rintro ⟨a | a, n⟩ - t ht
    · rw [← hψ, prod_rowLowest_eq_zero (m := 0) (by rw [rowEnergy_x, Int.cast_zero, zero_smul]) (hS ht) (by omega)]
      exact zero_mem _
    · rcases n with _ | n
      · -- the zero mode of `y_a` is the zero mode of `E_ao`
        have h2 := hinv (.inr a, .inl 0) t ht
        dsimp only at h2
        rwa [rowExtHom_neg_inr_inl, hψ] at h2
      · rw [← hψ, prod_rowLowest_eq_zero (m := 2) (by rw [rowEnergy_y, Int.cast_ofNat]) (hS ht) (by push_cast; omega)]
        exact zero_mem _
  obtain ⟨t, ht, ht0, h1⟩ := exists_killed_pairs h (by
    rw [hE]
    exact iSup_eigenspace_tensorSum iSup_eigenspace_zero (iSup_eigenspace_tensorSum iSup_eigenspace_zero
      (pairWeight p).iSup_wtSpace)) Set.univ hstab h0
  -- the vector `t` contains no letters `x`, `y`
  have h2 := pairEnergy_eq_zero h fun a n => h1 (a, n) trivial
  rw [hE] at h2
  have h3 : tensorSum (0 : Module.End K (NegExt (0 : Fin 1) Ψ ρ₁))
      (tensorSum (0 : Module.End K (ρ₂.Ext (Ψ - sdim K p) 1)) (ghostWeight p).energy) t = 0 := by
    have h4 := (hasEnergies_top iSup_eigenspace_zero).mem_tmulSpan_zero (hasEnergies_top (iSup_eigenspace_tensorSum
      iSup_eigenspace_zero (pairWeight (R := K) p).iSup_wtSpace)) (by
        rw [Cohomology.tmulSpan_top]; exact Submodule.mem_top) h2
    refine (Submodule.span_le (p := LinearMap.ker (tensorSum (0 : Module.End K (NegExt (0 : Fin 1) Ψ ρ₁))
      (tensorSum (0 : Module.End K (ρ₂.Ext (Ψ - sdim K p) 1)) (ghostWeight p).energy)))).mpr ?_ h4
    rintro _ ⟨v, -, w, hw, rfl⟩
    change tensorSum _ _ (v ⊗ₜ w) = 0
    rw [tensorSum_tmul, LinearMap.zero_apply, TensorProduct.zero_tmul, zero_add, ghost_energy_eq_zero hw.2,
      TensorProduct.tmul_zero]
  -- so it has the energy zero for positive weights of the letters
  obtain ⟨h5, h6⟩ := mem_rowLowest.mp (hS ht)
  have h7 : tensorSum (oneRowWeight Ψ ρ₁).energy (matterEnergy Ψ ρ₂ (pairWeight p)) t = 0 := by
    have h8 : ∀ s : RowExt Ψ ρ₁ ρ₂, tensorSum (oneRowWeight Ψ ρ₁).energy (matterEnergy Ψ ρ₂ (pairWeight p)) s =
        rowEnergy Ψ ρ₁ ρ₂ s + tensorSum (0 : Module.End K (NegExt (0 : Fin 1) Ψ ρ₁))
          (tensorSum (0 : Module.End K (ρ₂.Ext (Ψ - sdim K p) 1)) (pairWeight p).energy) s -
          tensorSum (0 : Module.End K (NegExt (0 : Fin 1) Ψ ρ₁))
            (tensorSum (0 : Module.End K (ρ₂.Ext (Ψ - sdim K p) 1)) (ghostWeight p).energy) s := fun s => by
      have h9 : ∀ w : MatterExt Ψ ρ₂, matterEnergy Ψ ρ₂ (pairWeight p) w = matterEnergy Ψ ρ₂ (ghostWeight p) w +
          tensorSum (0 : Module.End K (ρ₂.Ext (Ψ - sdim K p) 1)) (pairWeight p).energy w -
            tensorSum (0 : Module.End K (ρ₂.Ext (Ψ - sdim K p) 1)) (ghostWeight p).energy w := fun w => by
        induction w using TensorProduct.inductionOn with
        | add x y hx hy => simp only [map_add, hx, hy]; abel
        | tmul x y =>
          simp only [matterEnergy, tensorEnergy_tmul, tensorSum_tmul, LinearMap.zero_apply, TensorProduct.zero_tmul]
          abel
      induction s using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, hx, hy]; abel
      | tmul x y =>
        simp only [rowEnergy, tensorSum_tmul, LinearMap.zero_apply, TensorProduct.zero_tmul, h9,
          TensorProduct.tmul_add, TensorProduct.tmul_sub]
        abel
    rw [h8, h6, h2, h3, add_zero, sub_zero]
  have h8 := (hasEnergies_oneRowWeight Ψ ρ₁).mem_tmulSpan_zero (hasEnergies_matterModule Ψ ρ₂ _) h5 h7
  obtain ⟨u, rfl⟩ := exists_tmulMap_eq (f := letterMap (negRep (0 : Fin 1) Ψ ρ₁)) (g := matterLetter Ψ ρ₂)
    (fun v (hv : v ∈ weyl (negRep (0 : Fin 1) Ψ ρ₁) ⊓ LinearMap.ker (oneRowWeight Ψ ρ₁).energy) =>
      exists_letterMap_eq_of_oneRowWeight Ψ ρ₁ hv.1 hv.2)
    (fun v (hv : v ∈ matterModule Ψ ρ₂ ⊓ LinearMap.ker (matterEnergy Ψ ρ₂ _)) => exists_matterLetter_eq hv.1 hv.2) h8
  exact ⟨u, fun hu => ht0 (by rw [hu, map_zero]), ht⟩

end W1Infinity.BRST.Hook
