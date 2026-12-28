module

public import W1Infinity.BRST.LineOperators.Blocks.EnergyOperators
public import W1Infinity.BRST.LineOperators.Spaces.MatterGraded

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Gradings of tensor products

Let `X₁` and `X₂` be the total currents of `𝔤𝔩(I₁)` and `𝔤𝔩(I₂)` in two matter algebras with letters `A₁` and `A₂`. This
file shows that the actions of the currents `X₁ ⊗ 1` and `1 ⊗ X₂` on `A₁ ⊗ A₂` are graded (`Cohomology.GlSuper.Graded`),
with the same weight spaces for both, if the algebras have finitely many letters. The field has characteristic zero.

* `gradedOfEnergy`: an energy operator with finite dimensional eigenspaces defines a grading, if the currents have the
  energy two and their diagonal zero modes are diagonalizable with integral eigenvalues.
* `finite_eigenspace_tensorSum`: the eigenspaces of `E₁ ⊗ 1 + 1 ⊗ E₂` are finite dimensional, if those of `E₁` and `E₂`
  are, and if `E₁` and `E₂` are diagonalizable with the eigenvalues `0, 1, 2, …`.
* `iSup_wtSpace_inl`, `iSup_wtSpace_inr`: if the diagonal zero modes of the currents `X` are diagonalizable with
  integral eigenvalues, then so are those of `X ⊗ 1` and `1 ⊗ X` on a tensor product.
* `gradedInl`, `gradedInr`: **the two gradings** of the tensor product of two matter algebras with letters. The weight
  spaces are the same (`gradedInl_gr`). They are the eigenspaces of `E₁ ⊗ 1 + 1 ⊗ E₂` for the operator
  `matterExtEnergy`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open Cohomology (Currents Form tmulSpan)
open Cohomology.GlSuper (gl Graded wtSpace mem_wtSpace)
open Module.End (eigenspace mem_eigenspace_iff)
open scoped TensorProduct

/-! ### Finite dimensional eigenspaces -/

section Finite

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The tensor product of two finite dimensional subspaces is finite dimensional. -/
theorem finite_tmulSpan (N : Submodule K V) (M : Submodule K W) [FiniteDimensional K N] [FiniteDimensional K M] :
    FiniteDimensional K (tmulSpan N M) :=
  Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (TensorProduct.map N.subtype M.subtype))
    (Submodule.span_le.mpr (by rintro _ ⟨v, hv, w, hw, rfl⟩; exact ⟨⟨v, hv⟩ ⊗ₜ ⟨w, hw⟩, rfl⟩))

variable [CharZero K] {E₁ : Module.End K V} {E₂ : Module.End K W}

/-- **The eigenspaces of `E₁ ⊗ 1 + 1 ⊗ E₂` are finite dimensional**, if those of `E₁` and `E₂` are, and if
`E₁` and `E₂` are diagonalizable with the eigenvalues `0, 1, 2, …`. -/
theorem finite_eigenspace_tensorSum (h₁ : ⨆ n : ℕ, eigenspace E₁ (n : K) = ⊤)
    (h₂ : ⨆ n : ℕ, eigenspace E₂ (n : K) = ⊤) (hf₁ : ∀ n : ℕ, FiniteDimensional K (eigenspace E₁ (n : K)))
    (hf₂ : ∀ n : ℕ, FiniteDimensional K (eigenspace E₂ (n : K))) (n : ℕ) :
    FiniteDimensional K (eigenspace (tensorSum E₁ E₂) (n : K)) := by
  let S₁ : ℕ → Submodule K V := fun k => eigenspace E₁ (k : K)
  let S₂ : ℕ → Submodule K W := fun k => eigenspace E₂ (k : K)
  let S : ℕ → Submodule K (V ⊗[K] W) := fun k => ⨆ (x : ℕ × ℕ) (_ : x.1 + x.2 = k), tmulSpan (S₁ x.1) (S₂ x.2)
  have hS : ∀ k, S k ≤ eigenspace (tensorSum E₁ E₂) (k : K) :=
    iSup_le_eigenspace (S₁ := S₁) (S₂ := S₂) (fun _ => le_rfl) fun _ => le_rfl
  have htop : ⨆ k, S k = ⊤ := eq_top_iff.mpr (by
    rw [← Cohomology.tmulSpan_top K V W]; exact tmulSpan_le_iSup (S₁ := S₁) (S₂ := S₂) h₁.ge h₂.ge)
  have h : eigenspace (tensorSum E₁ E₂) (n : K) = S n :=
    eigenspace_eq_of_iSup (μ := fun k : ℕ => (k : K)) Nat.cast_injective hS htop n
  have h3 : ∀ x : ℕ × ℕ, FiniteDimensional K (tmulSpan (S₁ x.1) (S₂ x.2)) := fun x => by
    have := hf₁ x.1
    have := hf₂ x.2
    exact finite_tmulSpan _ _
  have h4 : FiniteDimensional K ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).sup fun x : ℕ × ℕ =>
      tmulSpan (S₁ x.1) (S₂ x.2) : Submodule K (V ⊗[K] W)) := Submodule.finiteDimensional_finset_sup _ _
  rw [h]
  refine Submodule.finiteDimensional_of_le (iSup₂_le fun x hx => ?_ : _ ≤
    (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).sup fun x : ℕ × ℕ => tmulSpan (S₁ x.1) (S₂ x.2))
  refine Finset.le_sup (f := fun x : ℕ × ℕ => tmulSpan (S₁ x.1) (S₂ x.2)) (Finset.mem_product.mpr ⟨?_, ?_⟩) <;>
    exact Finset.mem_range.mpr (by omega)

end Finite

/-! ### Gradings from energy operators -/

section Graded

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {p : I → Parity} {A : Type*}
  [AddCommGroup A] [Module K A] [VertexSuperAlgebra K A] {κ : Form (gl K p)} {E : Module.End K A}

/-- **A grading from an energy operator** with finite dimensional eigenspaces. The currents have the energy two, and
their diagonal zero modes are diagonalizable with integral eigenvalues. -/
def gradedOfEnergy (hE : IsEnergy E) (hf : ∀ n : ℕ, FiniteDimensional K (eigenspace E (n : K))) (X : Currents κ A)
    (hX : ∀ a, E (X.X a) = (2 : K) • X.X a) (hwt : ⨆ l, wtSpace X l = ⊤) : Graded X where
  gr n := eigenspace E (n : K)
  fin := hf
  top := hE.top
  prod_mem d e n x y hx hy w hw := by
    have h := hE.prod_eq (a := d) (b := e) (by exact_mod_cast mem_eigenspace_iff.mp hx)
      (by exact_mod_cast mem_eigenspace_iff.mp hy) n
    rw [mem_eigenspace_iff, h, show ((d : ℤ) + e - 2 * (n + 1)) = (w : ℤ) by rw [hw]; ring, Int.cast_natCast]
  prod_zero d e n x y hx hy hn := hE.prod_eq_zero (a := d) (b := e) (by exact_mod_cast mem_eigenspace_iff.mp hx)
    (by exact_mod_cast mem_eigenspace_iff.mp hy) (by omega)
  curr a := mem_eigenspace_iff.mpr ((hX a).trans (by rw [Nat.cast_ofNat]))
  wt := hwt

end Graded

/-! ### Weights in a tensor product -/

section Weights

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {p : I → Parity} {A B : Type*}
  [AddCommGroup A] [Module K A] [VertexSuperAlgebra K A] [AddCommGroup B] [Module K B] [VertexSuperAlgebra K B]
  {κ : Form (gl K p)} {X : Currents κ A} (h : ⨆ l, wtSpace X l = ⊤)
include h

/-- If the weight vectors of the currents `X` span the first factor, then those of the currents `X ⊗ 1` span the tensor
product. -/
theorem iSup_wtSpace_inl : ⨆ l, wtSpace (X.map (CosetInvariants.tensorInlHom (𝕜 := K) (W := B))) l = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← Cohomology.tmulSpan_top K A B]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨v, -, w, -, rfl⟩
  have h1 : (⨆ l, wtSpace X l) ≤ (⨆ l, wtSpace (X.map (CosetInvariants.tensorInlHom (𝕜 := K) (W := B))) l).comap
      ((TensorProduct.mk K A B).flip w) := iSup_le fun l v hv => Submodule.mem_iSup_of_mem l ((mem_wtSpace _).mpr
    fun i => (CosetInvariants.tensor_prod_vac_right_tmul 0 (X.X (i, i)) v w).trans (by
      rw [show prod (𝕜 := K) 0 (X.X (i, i)) v = _ from (mem_wtSpace X).mp hv i, ← TensorProduct.smul_tmul']; rfl))
  rw [h] at h1
  exact h1 trivial

/-- If the weight vectors of the currents `X` span the second factor, then those of the currents `1 ⊗ X` span the tensor
product. -/
theorem iSup_wtSpace_inr : ⨆ l, wtSpace (X.map (CosetInvariants.tensorInrHom (𝕜 := K) (V := B))) l = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← Cohomology.tmulSpan_top K B A]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨w, -, v, -, rfl⟩
  have hp : ∀ i, proj (𝕜 := K) Parity.even (X.X (i, i)) = X.X (i, i) := fun i => by
    have h := X.par (i, i)
    rwa [show (gl K p).par (i, i) = Parity.even from Parity.add_self _] at h
  have h1 : (⨆ l, wtSpace X l) ≤ (⨆ l, wtSpace (X.map (CosetInvariants.tensorInrHom (𝕜 := K) (V := B))) l).comap
      (TensorProduct.mk K B A w) := iSup_le fun l v hv => Submodule.mem_iSup_of_mem l ((mem_wtSpace _).mpr
    fun i => (CosetInvariants.tensor_prod_vac_left_even_tmul 0 (hp i) w v).trans (by
      rw [show prod (𝕜 := K) 0 (X.X (i, i)) v = _ from (mem_wtSpace X).mp hv i, TensorProduct.tmul_smul]; rfl))
  rw [h] at h1
  exact h1 trivial

end Weights

/-! ### The matter algebras with letters -/

section Matter

variable {K : Type*} [Field K] [Algebra ℚ K] {I J : Type*} [Fintype I] [DecidableEq I] {p : I → Parity} (Ψ : K)
  (ρ : GlRep K p J)

/-- The energy in the matter algebra with letters, that is, twice the conformal weight for which the currents and the
letters have the weight one and the free pairs the weight `1/2`. All generators have positive weights. -/
def matterExtEnergy : Module.End K (MatterExt Ψ ρ) :=
  tensorSum (ρ.weight (Ψ - sdim K p) 1).energy (pairWeight p).energy

/-- This operator is an energy operator. -/
theorem isEnergy_matterExtEnergy : IsEnergy (matterExtEnergy Ψ ρ) :=
  ((ρ.weight _ _).isEnergy rfl).tensor ((pairWeight p).isEnergy rfl)

/-- Its eigenspaces are finite dimensional, if the representation has a finite basis. -/
theorem finite_matterExtEnergy [Finite J] (n : ℕ) :
    FiniteDimensional K (eigenspace (matterExtEnergy Ψ ρ) (n : K)) := by
  have : CharZero K := algebraRat.charZero K
  exact finite_eigenspace_tensorSum (ρ.weight _ _).iSup_wtSpace (pairWeight p).iSup_wtSpace
    (fun n => (ρ.weight (Ψ - sdim K p) 1).finite_wtSpace (by rintro (a | a) <;> exact Nat.zero_lt_two)
      Nat.zero_lt_two n)
    (fun n => (pairWeight (R := K) p).finite_wtSpace (fun _ => Nat.one_pos) Nat.zero_lt_two n) n

/-- The total currents have the energy two. -/
theorem matterExtEnergy_total (x : I × I) :
    matterExtEnergy Ψ ρ ((matterExtCurrents Ψ ρ).X x) = (2 : K) • (matterExtCurrents Ψ ρ).X x := by
  have hw := (isEnergy_matterExtEnergy Ψ ρ).isWeightFamily
  have h1 : ∀ x, matterIncl Ψ ρ (matterCurr p Ψ x) ∈ eigenspace (matterExtEnergy Ψ ρ) ((2 : ℕ) : K) := fun x => by
    refine mem_eigenspace_iff.mpr ?_
    change matterExtEnergy Ψ ρ (extendHom _ (Voa.gen _ x) ⊗ₜ vac (𝕜 := K)) =
      ((2 : ℕ) : K) • (extendHom _ (Voa.gen _ x) ⊗ₜ[K] vac (𝕜 := K))
    rw [extendHom_gen, matterExtEnergy, tensorSum_tmul, Weight.energy_gen, Voa.vac_eq, Weight.energy_vac,
      TensorProduct.tmul_zero, add_zero, TensorProduct.smul_tmul']
    rfl
  have h2 : ∀ a, matterIncl Ψ ρ (matterPair p Ψ a) ∈ eigenspace (matterExtEnergy Ψ ρ) ((1 : ℕ) : K) := fun a => by
    refine mem_eigenspace_iff.mpr ?_
    change matterExtEnergy Ψ ρ (extendHom _ (vac (𝕜 := K)) ⊗ₜ Voa.gen _ a) =
      ((1 : ℕ) : K) • (extendHom _ (vac (𝕜 := K)) ⊗ₜ[K] Voa.gen _ a)
    rw [VertexAlgHom.map_vac, matterExtEnergy, tensorSum_tmul, Voa.vac_eq, Weight.energy_vac, TensorProduct.zero_tmul,
      zero_add, Weight.energy_gen, TensorProduct.tmul_smul]
    rfl
  have h3 : (matterExtCurrents Ψ ρ).X x ∈ eigenspace (matterExtEnergy Ψ ρ) ((2 : ℕ) : K) := by
    change matterIncl Ψ ρ (totalCurrent p Ψ x) ∈ _
    rw [totalCurrent_eq, map_add, VertexAlgHom.map_prod]
    exact add_mem (h1 x) (hw.prod (h2 _) (h2 _) rfl)
  rw [mem_eigenspace_iff.mp h3, Nat.cast_ofNat]

variable {I₂ J₂ : Type*} [Fintype I₂] [DecidableEq I₂] {p₂ : I₂ → Parity} (ρ₂ : GlRep K p₂ J₂) [Finite J] [Finite J₂]

/-- The energy on the tensor product of two matter algebras with letters has finite dimensional eigenspaces, if the two
representations have finite bases. -/
theorem finite_twoEnergy (n : ℕ) :
    FiniteDimensional K (eigenspace (tensorSum (matterExtEnergy Ψ ρ) (matterExtEnergy Ψ ρ₂)) (n : K)) := by
  have : CharZero K := algebraRat.charZero K
  exact finite_eigenspace_tensorSum (isEnergy_matterExtEnergy Ψ ρ).top (isEnergy_matterExtEnergy Ψ ρ₂).top
    (finite_matterExtEnergy Ψ ρ) (finite_matterExtEnergy Ψ ρ₂) n

/-- **The action of the total currents of the first factor** on the tensor product of two matter algebras with letters
is graded, if the two representations have finite bases. -/
def gradedInl : Graded ((matterExtCurrents Ψ ρ).map (CosetInvariants.tensorInlHom (𝕜 := K) (W := MatterExt Ψ ρ₂))) :=
  gradedOfEnergy ((isEnergy_matterExtEnergy Ψ ρ).tensor (isEnergy_matterExtEnergy Ψ ρ₂)) (finite_twoEnergy Ψ ρ ρ₂) _
    (fun x => by
      change tensorSum _ _ ((matterExtCurrents Ψ ρ).X x ⊗ₜ vac (𝕜 := K)) =
        (2 : K) • ((matterExtCurrents Ψ ρ).X x ⊗ₜ[K] vac (𝕜 := K))
      rw [tensorSum_tmul, matterExtEnergy_total, (isEnergy_matterExtEnergy Ψ ρ₂).map_vac, TensorProduct.tmul_zero,
        add_zero, TensorProduct.smul_tmul']) (iSup_wtSpace_inl (matterExtGraded Ψ ρ).wt)

/-- **The action of the total currents of the second factor** on the tensor product of two matter algebras with letters
is graded, with the same weight spaces, if the two representations have finite bases. -/
def gradedInr : Graded ((matterExtCurrents Ψ ρ₂).map (CosetInvariants.tensorInrHom (𝕜 := K) (V := MatterExt Ψ ρ))) :=
  gradedOfEnergy ((isEnergy_matterExtEnergy Ψ ρ).tensor (isEnergy_matterExtEnergy Ψ ρ₂)) (finite_twoEnergy Ψ ρ ρ₂) _
    (fun x => by
      change tensorSum _ _ (vac (𝕜 := K) ⊗ₜ (matterExtCurrents Ψ ρ₂).X x) =
        (2 : K) • (vac (𝕜 := K) ⊗ₜ[K] (matterExtCurrents Ψ ρ₂).X x)
      rw [tensorSum_tmul, matterExtEnergy_total, (isEnergy_matterExtEnergy Ψ ρ).map_vac, TensorProduct.zero_tmul,
        zero_add, TensorProduct.tmul_smul]) (iSup_wtSpace_inr (matterExtGraded Ψ ρ₂).wt)

/-- The weight spaces of the two gradings are the same. -/
theorem gradedInl_gr : (gradedInl Ψ ρ ρ₂).gr = (gradedInr Ψ ρ ρ₂).gr := rfl

end Matter

end W1Infinity.BRST
