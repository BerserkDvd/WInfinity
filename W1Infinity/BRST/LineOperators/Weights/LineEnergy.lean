module

public import W1Infinity.BRST.LineOperators.Blocks.EnergyOperators
public import VertexAlgebraTools.MultiplicitySpaces.HomSpaces
public import W1Infinity.BRST.MatterStress
public import VertexAlgebraTools.MultiplicitySpaces.IrreducibleWeylModules

import VertexAlgebraTools.MultiplicitySpaces.HomSpaceMaps
import VertexAlgebraTools.OperatorProducts.VacuumFunctional
import Mathlib.Tactic.Module

/-!
# Energy operators for the matter modules

The vectors of the matter module `V^Ψ_ρ ⊗ Sb` have conformal weights. In this library the weights are the eigenvalues of
energy operators, in units of `1/2`: the energy is twice the conformal weight. This file contains the energy operators
for the two factors.

* `tensorEnergy w₁ w₂`: the energy operator `E₁ ⊗ 1 + 1 ⊗ E₂` on the tensor product of two vertex superalgebras with
  weights `w₁`, `w₂`. This is the operator `tensorSum` of `EnergyOperators`.
* `GlRep.weightAbove`: the weights on the affine algebra with the letters of a representation `ρ`, for which the letters
  have the weight zero. For irrational `Ψ` twice the Sugawara operator is the energy plus `c/Ψ` on the Weyl module, if
  the Casimir operator of `ρ` is the number `c` (`GlRep.two_sugawara_eq`). The zero mode of `∑_a E_aa` is a number on
  the Weyl module, if it is this number on `ρ` (`GlRep.sum_currents_zero`).
* `two_sugawara_homSpace`, `sum_homSpace_zero`: let `Φ` be a homomorphism from a representation `σ` to a module of
  currents. If the Casimir operator of `σ` is the number `c'`, then twice the Sugawara operator for the level `k` is
  `c'/k` on the vectors `Φ_j`. If all vectors of `σ` have the total charge `s`, then so have the vectors `Φ_j`.
* `pairStress`: the conformal vector `½ ∑ (∂y_a x_a - y_a ∂x_a)` of the free pairs. Its operator `ω₍₁₎` is the operator
  of the conformal weight for which all `y_a`, `x_a` have the weight `1/2` (`two_pairStress_one`). The conformal vector
  of the matter algebra is the sum of the Sugawara vector of the currents and of `pairStress` (`matterStress_eq_add`).
* `ghostWeight_energy`: the energy for the weights one of `y_a` and zero of `x_a` is the energy for the weights `1/2`
  plus the number of the `y_a` minus the number of the `x_a`. This number is the zero mode of `∑_a y_a x_a`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open VertexAlgebraTools VertexSuperAlgebra LinearOPE
open GeneralLinear (glForm glInverse two_mul_ne)
open scoped TensorProduct

/-! ### Tensor products -/

section Tensor

variable {K G₁ G₂ : Type*} [Field K] {D₁ : LinearOPE K G₁} {D₂ : LinearOPE K G₂} (w₁ : Weight D₁) (w₂ : Weight D₂)

/-- The energy operator commutes with the projections to the even and to the odd part. -/
theorem _root_.VertexAlgebraTools.LinearOPE.Weight.energy_proj [Algebra ℚ K] {G : Type*} {D : LinearOPE K G}
    (w : Weight D) (q : Parity)
    (v : D.Voa) : w.energy (proj (𝕜 := K) q v) = proj (𝕜 := K) q (w.energy v) := by
  have hv : v ∈ Submodule.span K {v | ∃ l : List (G × ℤ), (∀ x ∈ l, x.2 < 0) ∧ v = Voa.word D l} :=
    Voa.span_word D ▸ Submodule.mem_top
  induction hv using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul c x _ hx => simp only [map_smul, hx]
  | mem x hx =>
    obtain ⟨l, -, rfl⟩ := hx
    have h1 : proj (𝕜 := K) (Voa.wordPar D l) (Voa.word D l) = Voa.word D l := Voa.word_homog D l
    rw [w.energy_word, map_smul]
    by_cases h : q = Voa.wordPar D l
    · rw [h, h1, w.energy_word]
    · rw [proj_eq_zero_of_homog h h1, map_zero, smul_zero]

/-- **The energy operator on a tensor product**: `E₁ ⊗ 1 + 1 ⊗ E₂` for the energy operators of the two factors. -/
def tensorEnergy : Module.End K (D₁.Voa ⊗[K] D₂.Voa) := tensorSum w₁.energy w₂.energy

/-- The energy operator on a pure tensor. -/
theorem tensorEnergy_tmul (a : D₁.Voa) (b : D₂.Voa) :
    tensorEnergy w₁ w₂ (a ⊗ₜ b) = w₁.energy a ⊗ₜ b + a ⊗ₜ w₂.energy b := rfl

end Tensor

/-! ### The Weyl module -/

end W1Infinity.BRST

namespace VertexAlgebraTools.GlRep

open W1Infinity W1Infinity.BRST LinearOPE VertexSuperAlgebra

open GeneralLinear (glForm glInverse two_mul_ne)
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [DecidableEq I] {p : I → Parity} {J : Type*}
  (ρ : GlRep K p J)

/-- **The weights above the letters**: the currents have the conformal weight one (two units of `1/2`), and the letters
have the weight zero. -/
def weightAbove (α β : K) : Weight ((glOPE p α β).extend (ρ.letters α β)) :=
  (glWeight p α β).extend (ρ.letters α β) (fun _ => 0) fun _ _ _ _ => rfl

variable [Fintype I] {ρ} {Ψ : K}

omit [Algebra ℚ K] in
/-- The letters have the energy zero. -/
theorem weightAbove_top (v : J →₀ K) : (ρ.weightAbove (Ψ - sdim K p) 1).energy (ρ.top Ψ v) = 0 := by
  have h : (ρ.weightAbove (Ψ - sdim K p) 1).energy ∘ₗ ρ.top Ψ = 0 := Finsupp.lhom_ext fun j r => by
    rw [LinearMap.comp_apply, ← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, top,
      letterMap_single]
    change r • (ρ.weightAbove (Ψ - sdim K p) 1).energy (Voa.gen _ (.inr j)) = 0
    rw [Weight.energy_gen]
    change r • (((0 : ℕ) : K) • _) = 0
    rw [Nat.cast_zero, zero_smul, smul_zero]
  exact LinearMap.congr_fun h v

/-- On the Weyl module the weights with letters of the weight zero are smaller by one than the weights with letters of
the weight one. -/
private theorem weight_eq_weightAbove {v : ρ.Ext (Ψ - sdim K p) 1} (hv : v ∈ ρ.weylModule Ψ) :
    (ρ.weight (Ψ - sdim K p) 1).energy v = (ρ.weightAbove (Ψ - sdim K p) 1).energy v + (2 : K) • v := by
  refine LinearMap.mem_eqLocus.mp (weylModule_le (S := LinearMap.eqLocus (ρ.weight (Ψ - sdim K p) 1).energy
    ((ρ.weightAbove (Ψ - sdim K p) 1).energy + (2 : K) • LinearMap.id)) (fun v => ?_) (fun a m _ v hv => ?_) hv)
  · change (ρ.weight (Ψ - sdim K p) 1).energy (ρ.top Ψ v) =
      (ρ.weightAbove (Ψ - sdim K p) 1).energy (ρ.top Ψ v) + (2 : K) • ρ.top Ψ v
    rw [weightAbove_top, zero_add]
    have h : (ρ.weight (Ψ - sdim K p) 1).energy ∘ₗ ρ.top Ψ = (2 : K) • ρ.top Ψ := Finsupp.lhom_ext fun j r => by
      rw [LinearMap.comp_apply, LinearMap.smul_apply, ← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, map_smul,
        map_smul, top, letterMap_single, smul_comm]
      exact congrArg _ ((Weight.energy_gen _ (Sum.inr j)).trans
        (by rw [show (((ρ.weight (Ψ - sdim K p) 1).wt (Sum.inr j) : ℕ) : K) = 2 from Nat.cast_ofNat]))
    exact LinearMap.congr_fun h v
  · have hv' : (ρ.weight (Ψ - sdim K p) 1).energy v = (ρ.weightAbove (Ψ - sdim K p) 1).energy v + (2 : K) • v := hv
    change (ρ.weight (Ψ - sdim K p) 1).energy (prod (𝕜 := K) m _ v) =
      (ρ.weightAbove (Ψ - sdim K p) 1).energy (prod (𝕜 := K) m _ v) + (2 : K) • prod (𝕜 := K) m _ v
    rw [currents_prod, Weight.energy_op, Weight.energy_op, hv', map_add, map_smul, add_assoc]
    rfl

/-- **The Sugawara operator on a Weyl module** at irrational level: if the Casimir operator of the representation is the
number `c`, then `2L = E + c/Ψ`, where `E` is the energy operator for which the letters have the weight zero. -/
theorem two_sugawara_eq (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ) {c : K} (hc : ∀ v, ρ.casimir v = c • v)
    {v : ρ.Ext (Ψ - sdim K p) 1} (hv : v ∈ ρ.weylModule Ψ) :
    (2 : K) • (ρ.currents (Ψ - sdim K p) 1).L (glInverse K p (two_mul_ne hΨ)) v =
      (ρ.weightAbove (Ψ - sdim K p) 1).energy v + (c * Ψ⁻¹) • v := by
  rw [ρ.two_sugawara_weyl hΨ hc hv, weight_eq_weightAbove hv]
  module

/-- The total charge on a Weyl module: if all vectors of `ρ` have the total charge `n`, that is `∑_a w_a = n` for the
weights, then so have all vectors of the Weyl module. -/
theorem sum_currents_zero {n : ℤ} (hn : ∀ j, ∑ a, ρ.wt j a = n) {v : ρ.Ext (Ψ - sdim K p) 1}
    (hv : v ∈ ρ.weylModule Ψ) :
    ∑ a, prod (𝕜 := K) 0 ((ρ.currents (Ψ - sdim K p) 1).X (a, a)) v = (n : K) • v := by
  set X := ρ.currents (Ψ - sdim K p) 1
  have h1 : ∀ a, proj (𝕜 := K) Parity.even (X.X (a, a)) = X.X (a, a) := fun a => by
    have h := X.par (a, a)
    rwa [show (GeneralLinear.gl K p).par (a, a) = Parity.even from Parity.add_self _] at h
  let D : Module.End K (ρ.Ext (Ψ - sdim K p) 1) := ∑ a, prod (𝕜 := K) 0 (X.X (a, a))
  have hD : ∀ v, D v = ∑ a, prod (𝕜 := K) 0 (X.X (a, a)) v := fun v => LinearMap.sum_apply _ _ _
  rw [← hD]
  refine LinearMap.mem_eqLocus.mp (weylModule_le (S := LinearMap.eqLocus D ((n : K) • LinearMap.id)) (fun v => ?_)
    (fun b m _ v hv => ?_) hv)
  · change D _ = (n : K) • ρ.top Ψ v
    rw [hD, Finset.sum_congr rfl fun a _ => ρ.currents_zero_top Ψ (a, a) v, ← map_sum, ← map_smul]
    congr 1
    ext j
    rw [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, Finset.sum_congr rfl fun a _ => ρ.op_diag_apply a v j,
      ← Finset.sum_mul, ← hn j, Int.cast_sum]
  · have hv' : D v = (n : K) • v := hv
    change D (prod (𝕜 := K) m (X.X b) v) = (n : K) • prod (𝕜 := K) m (X.X b) v
    -- the total charge of a current is zero
    have h2 : ∑ a, (GeneralLinear.diagWt a b : K) = 0 := by
      simp [GeneralLinear.diagWt, Finset.sum_sub_distrib]
    rw [hD, Finset.sum_congr rfl fun a _ => VertexAlgebraTools.even_deriv (h1 a) m (X.X b) v, Finset.sum_add_distrib,
      ← map_sum, ← hD, hv', map_smul, Finset.sum_congr rfl fun a _ => by
        rw [X.diag a b, map_smul, LinearMap.smul_apply],
      ← Finset.sum_smul, h2, zero_smul, zero_add]

end VertexAlgebraTools.GlRep

namespace W1Infinity.BRST

open VertexAlgebraTools LinearOPE VertexSuperAlgebra

open GeneralLinear (glForm glInverse two_mul_ne)
open scoped TensorProduct

/-! ### Homomorphisms from a representation -/

section HomSpace

open GeneralLinear (gl matrixUnitZeroMode L_primary)

variable {K : Type*} [Field K] [Algebra ℚ K] {I J : Type*} [Fintype I] [DecidableEq I] {p : I → Parity}
  {κ : InvariantForm (gl K p)} {A : Type*} [AddCommGroup A] [Module K A] [VertexSuperAlgebra K A]
    {X : AffineCurrents κ A}
  {N : Submodule K A} {σ : GlRep K p J} {Φ : J → A} (hΦ : Φ ∈ homSpace X N σ)

include hΦ

/-- **The Sugawara operator on a homomorphism.** Let the Casimir operator of `σ` be the number `c'`, let `k ≠ 0`, and
let `Ω = 1/(2k) ∑ (-1)^{|b|} X_ab₍₋₁₎X_ba` be the Sugawara vector of the currents for the level `k`. Then
`2Ω₍₁₎Φ_j = (c'/k)Φ_j` for `Φ ∈ Hom_{𝔤[t]}(σ, N)`. -/
theorem two_sugawara_homSpace {k : K} (hk : k ≠ 0) {c' : K} (hc' : ∀ v, σ.casimir v = c' • v) (j : J) :
    (2 : K) • prod (𝕜 := K) 1 (X.Ω (levelInverse p hk)) (Φ j) = (c' * k⁻¹) • Φ j := by
  have : CharZero K := algebraRat.charZero K
  have h3 : Φ j = Finsupp.linearCombination K Φ (Finsupp.single j 1) := by
    rw [Finsupp.linearCombination_single, one_smul]
  have h4 : X.L (levelInverse p hk) (Φ j) =
      (2 * k)⁻¹ • ∑ i, ∑ l, sgn K (p l) • matrixUnitZeroMode X (i, l) (matrixUnitZeroMode X (l, i) (Φ j)) := by
    rw [L_primary X _ (fun a n => homSpace_pos hΦ a n j)]
    exact GlRep.sum_strForm (p := p) (2 * k)⁻¹ fun a b => matrixUnitZeroMode X a (matrixUnitZeroMode X b (Φ j))
  -- the zero modes act on the combinations of the vectors `Φ_j` by the representation `σ`
  have h5 : ∑ i, ∑ l, sgn K (p l) • matrixUnitZeroMode X (i, l) (matrixUnitZeroMode X (l, i) (Φ j)) = c' • Φ j := by
    rw [h3, ← map_smul, ← hc', GlRep.casimir_apply]
    simp only [matrixUnitZeroMode, map_sum, map_smul, (mem_homSpace_iff_linear.mp hΦ).2.1]
  change (2 : K) • X.L (levelInverse p hk) (Φ j) = _
  rw [h4, h5, mul_inv]
  module

/-- **The total charge of a homomorphism**: if all vectors of `σ` have the total charge `s`, then so have the vectors
`Φ_j` for the currents. -/
theorem sum_homSpace_zero {s : ℤ} (hs : ∀ j, ∑ a, σ.wt j a = s) (j : J) :
    ∑ a, prod (𝕜 := K) 0 (X.X (a, a)) (Φ j) = (s : K) • Φ j := by
  rw [Finset.sum_congr rfl fun a _ => homSpace_zero hΦ (a, a) j]
  simp only [σ.act_diag, Finsupp.linearCombination_single]
  rw [← Finset.sum_smul, ← hs j, Int.cast_sum]

end HomSpace

/-! ### The free pairs -/

section Pairs

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] (p : I → Parity)

/-- **The conformal vector of the free pairs**: `½ ∑ (∂y_a x_a - y_a ∂x_a)`. -/
def pairStress : FreePairs K p :=
  let y := fun a => Voa.gen (pairOPE K p) (.inr a)
  let x := fun a => Voa.gen (pairOPE K p) (.inl a)
  ratHalf K • ∑ a, (prod (𝕜 := K) (-1) (T (𝕜 := K) (y a)) (x a) - prod (𝕜 := K) (-1) (y a) (T (𝕜 := K) (x a)))

/-- The conformal vector of the free pairs is even. -/
theorem pairStress_even : proj (𝕜 := K) Parity.even (pairStress (K := K) p) = pairStress p := by
  have h := gen_hasOPE (pairOPE K p)
  have key : ∀ {q : Parity} {u v : FreePairs K p}, proj (𝕜 := K) q u = u → proj (𝕜 := K) q v = v →
      prod (𝕜 := K) (-1) u v ∈ LinearMap.eqLocus (proj (𝕜 := K) Parity.even) LinearMap.id := fun hu hv => by
    have := isHomog_prod (𝕜 := K) (-1) hu hv
    rwa [Parity.add_self] at this
  exact Submodule.smul_mem _ _ (sum_mem fun a _ => sub_mem
    (key (isHomog_T (h.homog (.inr a))) (h.homog (.inl a))) (key (h.homog (.inr a)) (isHomog_T (h.homog (.inl a)))))

/-- **The conformal vector of the matter algebra** is the sum of the Sugawara vector of the currents and of the
conformal vector of the free pairs. -/
theorem matterStress_eq_add (Ψ : K) : matterStress p Ψ =
    glStress p Ψ ⊗ₜ[K] vac (𝕜 := K) + vac (𝕜 := K) ⊗ₜ[K] pairStress p := by
  have h1 : tensorInlHom (𝕜 := K) (W := FreePairs K p) (glStress p Ψ) =
      (2 * Ψ)⁻¹ • casimirVector K p (matterCurr p Ψ) := by
    simp only [glStress, casimirVector, map_smul, map_sum, VertexAlgHom.map_prod]
    rfl
  have h2 : tensorInrHom (𝕜 := K) (V := VGl p Ψ) (pairStress p) = ratHalf K • ∑ a,
      (prod (𝕜 := K) (-1) (T (𝕜 := K) (matterPair p Ψ (.inr a))) (matterPair p Ψ (.inl a)) -
        prod (𝕜 := K) (-1) (matterPair p Ψ (.inr a)) (T (𝕜 := K) (matterPair p Ψ (.inl a)))) := by
    simp only [pairStress, map_smul, map_sum, map_sub, VertexAlgHom.map_prod, VertexAlgHom.map_T]
    rfl
  exact (congrArg₂ (· + ·) h1 h2).symm

/-- The map `b ↦ 1 ⊗ b` to the matter algebra is injective. -/
private theorem vac_tmul_injective (Ψ : K) {b b' : FreePairs K p}
    (h : vac (𝕜 := K) (V := VGl p Ψ) ⊗ₜ[K] b = vac (𝕜 := K) ⊗ₜ[K] b') : b = b' := by
  have h1 := congrArg (VertexAlgebraTools.prSnd (glOPE_isLie p (Ψ - sdim K p) 1)) h
  rwa [VertexAlgebraTools.prSnd_inr, VertexAlgebraTools.prSnd_inr] at h1

/-- **The operator `ω₍₁₎` for the conformal vector of the free pairs** is the operator of the conformal weight for which
all generators `y_a`, `x_a` have the weight `1/2`. -/
theorem two_pairStress_one (w : FreePairs K p) :
    (2 : K) • prod (𝕜 := K) 1 (pairStress p) w = (pairWeight p).energy w := by
  -- the products with the generators follow from the ones in the matter algebra
  have h : ∀ (n : ℕ) (b : FreePairs K p), prod (𝕜 := K) (n : ℤ) (matterStress p (1 : K)) (vac (𝕜 := K) ⊗ₜ[K] b) =
      vac (𝕜 := K) ⊗ₜ[K] prod (𝕜 := K) (n : ℤ) (pairStress p) b := fun n b => by
    rw [matterStress_eq_add, map_add, LinearMap.add_apply, tensor_prod_vac_right_tmul,
      prod_vac_nonneg _ _ (Int.natCast_nonneg n), TensorProduct.zero_tmul, zero_add,
      tensor_prod_vac_left_even_tmul _ (pairStress_even p)]
  refine two_oneMode_eq_energy (f := VertexAlgHom.id _) (pairStress_even p) (fun a => ?_) (pairWeight p) rfl
    (fun a => ?_) w
  · refine vac_tmul_injective p 1 ((h 0 _).symm.trans (((matterVirasoro p one_ne_zero).L_neg_one_eq_T _).trans ?_))
    exact T_vac_tmul _
  · refine vac_tmul_injective p 1 ?_
    have h1 := matterStress_one p (one_ne_zero (α := K)) (gen_mem_matterWt p 1 (.inr a))
    change (2 : K) • prod (𝕜 := K) ((1 : ℕ) : ℤ) _ (vac (𝕜 := K) ⊗ₜ[K] Voa.gen (pairOPE K p) a) = _ at h1
    rw [h] at h1
    rw [TensorProduct.tmul_smul, TensorProduct.tmul_smul]
    exact h1

/-- **Two gradings of the free pairs.** The energy for the weight one of `y_a` and zero of `x_a` is the energy for the
weights `1/2` plus the zero mode of the current `∑_a y_a x_a`, which counts the `y_a` minus the `x_a`. -/
theorem ghostWeight_energy (w : FreePairs K p) : (ghostWeight p).energy w = (pairWeight p).energy w +
    ∑ a, prod (𝕜 := K) 0 (bilinear K (Voa.gen (pairOPE K p)) (a, a)) w := by
  have h := gen_hasOPE (pairOPE K p)
  have h1 : ∀ a, proj (𝕜 := K) Parity.even (bilinear K (Voa.gen (pairOPE K p)) (a, a)) =
      bilinear K (Voa.gen (pairOPE K p)) (a, a) := fun a => by
    have h2 := bilinear_homog h (a, a)
    rwa [show p a + p a = Parity.even from Parity.add_self _] at h2
  let D : Module.End K (FreePairs K p) := ∑ a, prod (𝕜 := K) 0 (bilinear K (Voa.gen (pairOPE K p)) (a, a))
  have hD : ∀ w, D w = ∑ a, prod (𝕜 := K) 0 (bilinear K (Voa.gen (pairOPE K p)) (a, a)) w := fun w =>
    LinearMap.sum_apply _ _ _
  rw [← hD]
  -- the charges of the generators
  have hc : ∀ x, D (Voa.gen (pairOPE K p) x) =
      (((ghostWeight (R := K) p).wt x : K) - (pairWeight (R := K) p).wt x) • Voa.gen (pairOPE K p) x := fun x => by
    rw [hD]
    rcases x with b | b
    · refine (Finset.sum_congr rfl fun a _ => bilinear_x h (a, a) b 0).trans ((Finset.sum_eq_single b (fun a _ hab =>
        ite_eq_right (by tauto)) fun h => absurd (Finset.mem_univ _) h).trans ?_)
      simp [ghostWeight, pairWeight, Parity.add_self]
    · refine (Finset.sum_congr rfl fun a _ => bilinear_y h (a, a) b 0).trans ((Finset.sum_eq_single b (fun a _ hab =>
        ite_eq_right (by tauto)) fun h => absurd (Finset.mem_univ _) h).trans ?_)
      simp only [ghostWeight, pairWeight, Sum.elim_inr, and_self, ite_true]
      push_cast
      module
  refine Voa.linearMap_ext (f := (ghostWeight p).energy) (g := (pairWeight p).energy + D) ?_ (fun x m v _ hv => ?_) w
  · rw [LinearMap.add_apply, Weight.energy_vac, Weight.energy_vac, hD, zero_add]
    exact (Finset.sum_eq_zero fun a _ => prod_vac_nonneg _ _ le_rfl).symm
  · have hv' : (ghostWeight p).energy v = (pairWeight p).energy v + D v := hv
    have h2 : D (Voa.op _ x m v) = (((ghostWeight (R := K) p).wt x : K) - (pairWeight (R := K) p).wt x) •
        Voa.op _ x m v + Voa.op _ x m (D v) := by
      rw [← Voa.prod_gen, ← Voa.prod_gen, hD, Finset.sum_congr rfl fun a _ => VertexAlgebraTools.even_deriv (h1 a) m _
        v, Finset.sum_add_distrib, ← map_sum, ← hD, ← VertexAlgebraTools.prod_sum_left, ← hD, hc, map_smul,
          LinearMap.smul_apply]
    rw [LinearMap.add_apply, Weight.energy_op, Weight.energy_op, hv', h2, map_add]
    simp only [Weight.deg, show (ghostWeight (R := K) p).scale = 2 from rfl,
      show (pairWeight (R := K) p).scale = 2 from rfl]
    push_cast
    module

end Pairs

end W1Infinity.BRST
