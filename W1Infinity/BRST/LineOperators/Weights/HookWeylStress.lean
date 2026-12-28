module

public import W1Infinity.BRST.Hook.StressRepresentative
public import W1Infinity.BRST.LineOperators.Spaces.HookWeyl
public import W1Infinity.BRST.LineOperators.Weights.HookWeylWeight

import W1Infinity.BRST.Hook.StressWeight
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The conformal vector on the Drinfeld–Sokolov reduction of a Weyl module

Let `Ψ ≠ 0`. The BRST complex of the Drinfeld–Sokolov reduction has the conformal vector `ω` (`hookStress`), and the
reduction has the conformal vector `[ω]` (`reductionStress`). The class `[ω]` has a unique representative `T_W` in the
affine algebra of `𝔭`. It acts on the space `closedWeyl q Ψ ρ` of the closed vectors in the Weyl module of `𝔭`. If the
basis of `ρ` is finite, this space is the reduction of the Weyl module `V^Ψ_ρ`. This file determines `T_W₍₁₎` on it.

*Assumptions.* The Casimir operator `∑ (-1)^{|s|} E_rs E_sr` of `ρ` is a number `c`, and all basis vectors have the same
total charge `e = ∑_r wt_j(r)`. This is true for example if `ρ` is irreducible and has a finite basis. The conformal
weights on the algebra with letters are such that `Ê_rs` has the weight `1 + col r - col s` and the letter `m_j` the
weight `C₀/2 + ∑_r col(r) wt_j(r)`. The integer `C₀` is arbitrary, but these numbers must be at least zero. The
conformal weights are counted in units of `1/2`, so that the energy operator `E` has the eigenvalue `2h` on the vectors
of the weight `h`.

* `hookStress_one_letterMap`: the operator `ω₍₁₎` on the letters is `c/(2Ψ) - ∑_r x₀(r) E_rr`, where `x₀` is the matrix
  of the Dynkin grading (`dynkin`).
* `two_hookStress_one_weyl`: let `J = ∑_{a ∈ I} Ê_aa`. **On the Weyl module of `𝔭`**

      2ω₍₁₎ = E + (n - 1 - 2q) J₍₀₎ + c/Ψ - C₀ - (n - 1)e.

* `two_representative_one`: **if the basis of `ρ` is finite, the operator `2T_W₍₁₎` is given by the same formula on the
  closed vectors of the Weyl module.** An explicit formula for `T_W` is `representative_reductionStress`. The part of it
  that contains only currents `Ê_rs` with `col r = col s` is `columnStress p q Ψ` (`representative_eq_columnStress`).

*Proof.* Without letters the second formula is `two_hookStress_one`. Both sides have the same commutators with the modes
of the hatted currents, so it is enough to compare them on the letters. For the third formula let `v` be a closed
vector. In the complex the vectors `T_W` and `ω` differ by an exact vector `Qy`, and `(Qy)₍₁₎v = Q(y₍₁₎v)` because
`Qv = 0`. So the difference of the two sides of the formula is an element of the Weyl module of `𝔭` whose image in the
complex is exact. Such an element is zero (`eq_zero_of_toComplexExt_eq`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE

/-! ### The mode `ω₍₁₎` of a conformal vector on a larger algebra -/

/-- **The commutator of `ω₍₁₎` with a mode.** Let `ω` be a conformal vector of `V`, and let `f : V → W` be a
homomorphism. Then `[f(ω)₍₁₎, f(x)₍ₘ₎] = f(ω₍₁₎x)₍ₘ₎ - (m+1) f(x)₍ₘ₎` as operators on `W`. The vector `f(ω)` does not
have to be a conformal vector of `W`. -/
theorem one_prod_map {𝕜 V W : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [VertexSuperAlgebra 𝕜 V] [AddCommGroup W] [Module 𝕜 W] [VertexSuperAlgebra 𝕜 W] (v : VirasoroElement 𝕜 V)
    (f : VertexAlgHom 𝕜 V W) {r : Parity} {x : V} (hx : proj (𝕜 := 𝕜) r x = x) (m : ℤ) (y : W) :
    prod (𝕜 := 𝕜) 1 (f v.omega) (prod (𝕜 := 𝕜) m (f x) y) = prod (𝕜 := 𝕜) m (f (prod (𝕜 := 𝕜) 1 v.omega x)) y +
      prod (𝕜 := 𝕜) m (f x) (prod (𝕜 := 𝕜) 1 (f v.omega) y) - ((m : 𝕜) + 1) • prod (𝕜 := 𝕜) m (f x) y := by
  have h := borcherds_comm (𝕜 := 𝕜) y 1 m (by rw [← f.map_proj, v.omega_even] : proj (𝕜 := 𝕜) Parity.even _ = _)
    (by rw [← f.map_proj, hx] : proj (𝕜 := 𝕜) r (f x) = f x)
  rw [finiteSum_eq_sum_range (N := 2) fun j hj => by
    rw [show ((1 : ℤ) : 𝕜) = (((1 : ℕ) : ℤ) : 𝕜) by norm_num, genChoose_nat, Nat.choose_eq_zero_of_lt (by omega),
      Nat.cast_zero, zero_smul], Parity.koszulSign_even_left, one_smul, sub_eq_iff_eq_add] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
    genChoose_zero_right, genChoose_one_right, one_smul, sub_zero, ← f.map_prod, v.L_neg_one_eq_T, f.map_T, prod_T_left,
    Int.cast_one, add_sub_cancel_left] at h
  rw [h]
  push_cast
  module

namespace Hook

open Cohomology (GhostFields)
open Cohomology.GlSuper (glCurrents L_primary)
open W1Infinity.VOA.CosetInvariants (tensorInlHom)

variable {K : Type*} [Field K] [Algebra ℚ K] {I J : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  (q : Fin n) {Ψ : K} (ρ : GlRep K (rowParity (n := n) p) J)

/-! ### The conformal vector on the letters -/

variable (Ψ) in
/-- The zero modes of the hatted currents act on the letters by the representation. -/
theorem complexIncl_hat_letterMap (x : Row n I × Row n I) (v : J →₀ K) :
    prod (𝕜 := K) 0 (complexIncl q Ψ ρ (hat p q Ψ x)) (letterMap (complexRep q Ψ ρ) v) =
      letterMap (complexRep q Ψ ρ) (ρ.op x v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add u v hu hv => simp only [map_add, hu, hv]
  | single j c =>
    have h := (hat_letterVec q Ψ ρ x j 0).trans (op_letterVec_zero (complexRep q Ψ ρ) (Sum.inl x) j)
    rw [Nat.cast_zero, ← letterMap_single] at h
    rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, map_smul, map_smul, h, ρ.op_single,
      one_smul]
    rfl

/-- **The conformal vector of the complex on the letters**: `ω₍₁₎m = (1/(2Ψ) C - ∑_r x₀(r) E_rr) m`, where `C` is the
Casimir operator of the representation. -/
theorem hookStress_one_letterMap (h0 : Ψ ≠ 0) (v : J →₀ K) :
    prod (𝕜 := K) 1 (complexIncl q Ψ ρ (hookStress p q Ψ)) (letterMap (complexRep q Ψ ρ) v) =
      letterMap (complexRep q Ψ ρ) ((2 * Ψ)⁻¹ • ρ.casimir v - ∑ r, dynkin K r • ρ.op (r, r) v) := by
  set F := letterMap (complexRep q Ψ ρ) with hF
  -- the Sugawara vector
  let X := glCurrents ((hookCurr_hasOPE p q Ψ).map (complexIncl q Ψ ρ))
  have hX : ∀ x v, prod (𝕜 := K) 0 (X.X x) (F v) = F (ρ.op x v) := fun x v =>
    (complexIncl_hookCurr_letterMap q Ψ ρ x v 0).trans (ite_eq_left rfl)
  have h1 : prod (𝕜 := K) 1 (complexIncl q Ψ ρ (tensorInlHom (𝕜 := K) (glStress (rowParity (n := n) p) Ψ))) (F v) =
      (2 * Ψ)⁻¹ • F (ρ.casimir v) := by
    have h : complexIncl q Ψ ρ (tensorInlHom (𝕜 := K) (glStress (rowParity (n := n) p) Ψ)) =
        X.Ω (levelInverse _ h0) := by
      rw [Ω_levelInverse, glStress]
      simp only [casimirVector, map_smul, map_sum, VertexAlgHom.map_prod]
      rfl
    rw [h]
    refine (L_primary X (levelInverse _ h0) fun a m => ?_).trans ?_
    · refine (complexIncl_hookCurr_letterMap q Ψ ρ a v (m + 1)).trans (ite_eq_right (Nat.succ_ne_zero m))
    · refine (GlRep.sum_strForm (p := rowParity (n := n) p) (2 * Ψ)⁻¹ fun a b =>
        prod (𝕜 := K) 0 (X.X a) (prod (𝕜 := K) 0 (X.X b) (F v))).trans ?_
      simp only [hX, ρ.casimir_apply, map_sum, map_smul]
  -- the conformal vector of the ghosts
  have h2 : prod (𝕜 := K) 1 (complexIncl q Ψ ρ (hookGhosts p q Ψ).Ω) (F v) = 0 := by
    have h : complexIncl q Ψ ρ (hookGhosts p q Ψ).Ω = (complexExtGhosts q Ψ ρ).Ω := by
      simp only [GhostFields.Ω, map_neg, map_sum, VertexAlgHom.map_prod, VertexAlgHom.map_T]
      rfl
    rw [h]
    exact (complexExtGhosts q Ψ ρ).L_eq_zero (fun a m => ghosts_letterMap q Ψ ρ (.inr a) v m)
      fun a m => ghosts_letterMap q Ψ ρ (.inl a) v m
  -- the derivative of the current of `x₀`
  have h3 : prod (𝕜 := K) 1 (complexIncl q Ψ ρ (T (𝕜 := K) (gradingCurrent p q Ψ))) (F v) =
      -F (∑ r, dynkin K r • ρ.op (r, r) v) := by
    rw [VertexAlgHom.map_T, prod_T_left, Int.cast_one, neg_one_smul, sub_self, gradingCurrent, map_sum,
      Cohomology.prod_sum_left, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun r _ => ?_)
    rw [map_smul, map_smul, map_smul, LinearMap.smul_apply, complexIncl_hat_letterMap]
  rw [hookStress, map_add, map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, h1, h2, h3, map_sub,
    map_smul, add_zero, sub_eq_add_neg]

/-! ### The conformal vector on the Weyl module -/

variable (Ψ) in
/-- The zero modes of the currents of `𝔤𝔩(M|L)` act on the letters by the restriction of the representation `ρ`. -/
theorem hookExtCurrents_letterMap_zero (x : I × I) (v : J →₀ K) :
    prod (𝕜 := K) 0 ((hookExtCurrents q Ψ ρ).X x) (letterMap (negRep q Ψ ρ) v) =
      letterMap (negRep q Ψ ρ) (ρ.op (.inr x.1, .inr x.2) v) := by
  rw [hookExtCurrents_prod]; exact op_letterMap_zero _ _ v

section Weyl

variable (w : Weight ((negOPE p q Ψ).extend (negRep q Ψ ρ))) (hs : w.scale = 2)
  (hw : ∀ x, w.wt (.inl x) = (hookWeight p q Ψ).wt x)

/-- **The operator `E + (n - 1 - 2q) J₍₀₎ + κ`** on the affine algebra of `𝔭` with letters. Here `E` is the energy
operator, `J` is the sum of the currents of `E_aa`, `a ∈ I`, and `κ` is a number. -/
def weylStress (κ : K) : Module.End K (NegExt q Ψ ρ) :=
  w.energy + ((n : K) - 1 - 2 * (q : ℕ)) • ∑ a : I, prod (𝕜 := K) 0 ((hookExtCurrents q Ψ ρ).X (a, a)) +
    κ • LinearMap.id

/-- The value of the operator `weylStress`. -/
theorem weylStress_apply (κ : K) (v : NegExt q Ψ ρ) : weylStress q ρ w κ v = w.energy v +
    ((n : K) - 1 - 2 * (q : ℕ)) • ∑ a : I, prod (𝕜 := K) 0 ((hookExtCurrents q Ψ ρ).X (a, a)) v + κ • v := by
  simp only [weylStress, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.id_apply]

variable {q ρ} in
/-- The operator `weylStress` preserves the Weyl module. -/
theorem weylStress_mem_weyl (κ : K) {v : NegExt q Ψ ρ} (hv : v ∈ weyl (negRep q Ψ ρ)) :
    weylStress q ρ w κ v ∈ weyl (negRep q Ψ ρ) := by
  rw [weylStress_apply]
  exact add_mem (add_mem (w.energy_mem_weyl hv) (Submodule.smul_mem _ _ (sum_mem fun a _ => prod_mem_weyl _ _ 0 hv)))
    (Submodule.smul_mem _ _ hv)

variable {c : K} {e C₀ : ℤ} (hc : ∀ v, ρ.casimir v = c • v) (he : ∀ j, ∑ r, ρ.wt j r = e)
  (hC : ∀ j, (w.wt (.inr j) : ℤ) = C₀ + 2 * letterCol q ρ j)
include hs hw hc he hC

/-- **The conformal vector of the complex and the conformal weights on the Weyl module.** Let `Ψ ≠ 0`. Let the Casimir
operator of `ρ` be the number `c`, and let all basis vectors have the total charge `e`. Let `E` be the energy operator
for conformal weights such that `Ê_rs` has the weight `1 + col r - col s` and the letter `m_j` the weight
`C₀/2 + ∑_r col(r) wt_j(r)`, in units of `1/2`, and let `J = ∑_{a ∈ I} Ê_aa`. Then

    2ω₍₁₎v = Ev + (n - 1 - 2q) J₍₀₎v + (c/Ψ - C₀ - (n - 1)e) v

for all elements `v` of the Weyl module of `𝔭`, considered as elements of the complex. -/
theorem two_hookStress_one_weyl (h0 : Ψ ≠ 0) {v : NegExt q Ψ ρ} (hv : v ∈ weyl (negRep q Ψ ρ)) :
    (2 : K) • prod (𝕜 := K) 1 (complexIncl q Ψ ρ (hookStress p q Ψ)) (toComplexExt q Ψ ρ v) =
      toComplexExt q Ψ ρ (weylStress q ρ w (c * Ψ⁻¹ - C₀ - ((n : K) - 1) * e) v) := by
  have : CharZero K := algebraRat.charZero K
  set κ : K := c * Ψ⁻¹ - C₀ - ((n : K) - 1) * e with hκ
  set s : K := (n : K) - 1 - 2 * (q : ℕ) with hs'
  -- both sides are linear maps, and they agree on a subspace that is stable under the creation operators
  refine LinearMap.mem_eqLocus.mp (weyl_le _ (S := LinearMap.eqLocus
    ((2 : K) • (prod (𝕜 := K) 1 (complexIncl q Ψ ρ (hookStress p q Ψ)) ∘ₗ (toComplexExt q Ψ ρ).toLinearMap))
    ((toComplexExt q Ψ ρ).toLinearMap ∘ₗ weylStress q ρ w κ)) (fun j => ?_) (fun x m v _ hv => ?_) hv)
  · -- the letters
    have h1 : ∀ r, ρ.op (r, r) (Finsupp.single j 1) = ((ρ.wt j r : ℤ) : K) • Finsupp.single j 1 := fun r => by
      rw [ρ.op_single, one_smul, ρ.act_diag, Finsupp.smul_single_one]
    have h2 : toComplexExt q Ψ ρ (letterVec (negRep q Ψ ρ) j) = letterMap (complexRep q Ψ ρ) (Finsupp.single j 1) :=
      (letterLift_letterVec (toComplexExt_hasOPE q Ψ ρ) j).trans (letterMap_single _ j).symm
    have h3 : weylStress q ρ w κ (letterVec (negRep q Ψ ρ) j) =
        (((w.wt (.inr j) : ℕ) : K) + s * ∑ a : I, ((ρ.wt j (.inr a) : ℤ) : K) + κ) • letterVec (negRep q Ψ ρ) j := by
      have h4 : w.energy (letterVec (negRep q Ψ ρ) j) = ((w.wt (.inr j) : ℕ) : K) • letterVec (negRep q Ψ ρ) j :=
        w.energy_gen (.inr j)
      rw [weylStress_apply, h4, ← letterMap_single]
      simp only [hookExtCurrents_letterMap_zero, h1, map_smul]
      rw [← Finset.sum_smul]
      module
    change (2 : K) • prod (𝕜 := K) 1 (complexIncl q Ψ ρ (hookStress p q Ψ)) (toComplexExt q Ψ ρ (letterVec _ j)) =
      toComplexExt q Ψ ρ (weylStress q ρ w κ (letterVec _ j))
    rw [h3, map_smul, h2, hookStress_one_letterMap q ρ h0, hc]
    simp only [h1, smul_smul]
    rw [← Finset.sum_smul, ← sub_smul, map_smul, smul_smul]
    congr 1
    -- the sum of the eigenvalues of `2 x₀(r) E_rr`
    have h4 : 2 * ∑ r, dynkin K r * ((ρ.wt j r : ℤ) : K) = ((n : K) - 1) * e - 2 * (letterCol q ρ j : ℤ) -
        s * ∑ a : I, ((ρ.wt j (.inr a) : ℤ) : K) := by
      have h5 : ∀ r, 2 * (dynkin K r * ((ρ.wt j r : ℤ) : K)) = ((n : K) - 1) * ((ρ.wt j r : ℤ) : K) -
          2 * (((col q r : ℤ) * ρ.wt j r : ℤ) : K) -
            s * (Sum.elim (fun _ => 0) (fun _ => 1) r * ((ρ.wt j r : ℤ) : K)) := fun r => by
        rw [← mul_assoc, two_mul_dynkin q r]
        push_cast
        ring
      rw [Finset.mul_sum, Finset.sum_congr rfl fun r _ => h5 r, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Int.cast_sum, ← Int.cast_sum, he, letterCol,
        Fintype.sum_sum_type (fun r : Row n I => Sum.elim (fun _ => (0 : K)) (fun _ => 1) r * ((ρ.wt j r : ℤ) : K))]
      simp
    have h6 : ((w.wt (.inr j) : ℕ) : K) = C₀ + 2 * (letterCol q ρ j : ℤ) := by
      rw [← Int.cast_natCast, hC]; push_cast; ring
    have h7 : 2 * ((2 * Ψ)⁻¹ * c) = c * Ψ⁻¹ := by field_simp
    rw [h6, hκ]
    linear_combination h7 - h4
  · -- the commutators with the modes of the hatted currents
    set g := Voa.gen (negOPE p q Ψ) x with hg
    have hg' : proj (𝕜 := K) ((negOPE p q Ψ).par x) (toComplex p q Ψ g) = toComplex p q Ψ g := by
      rw [← VertexAlgHom.map_proj, hg, Voa.gen_homog]
    have hv' : (2 : K) • prod (𝕜 := K) 1 (complexIncl q Ψ ρ (hookStress p q Ψ)) (toComplexExt q Ψ ρ v) =
        toComplexExt q Ψ ρ (weylStress q ρ w κ v) := hv
    change (2 : K) • prod (𝕜 := K) 1 (complexIncl q Ψ ρ (hookStress p q Ψ))
      (toComplexExt q Ψ ρ (Voa.op _ (.inl x) m v)) = toComplexExt q Ψ ρ (weylStress q ρ w κ (Voa.op _ (.inl x) m v))
    have h1 : Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl x) m v = prod (𝕜 := K) m (negIncl q Ψ ρ g) v := by
      rw [← Voa.prod_gen, ← extendHom_gen]
    -- the operator `2ω₍₁₎` on the generator
    set D₀ : NegAlgebra p q Ψ := (hookWeight p q Ψ).energy g +
      s • prod (𝕜 := K) 0 (∑ a : I, innerCurr p q Ψ (a, a)) g with hD₀
    have h2 : (2 : K) • prod (𝕜 := K) 1 (hookStress p q Ψ) (toComplex p q Ψ g) = toComplex p q Ψ D₀ :=
      two_hookStress_one p q h0 g
    have h3 := one_prod_map (hookVirasoro p q h0) (complexIncl q Ψ ρ) hg' m (toComplexExt q Ψ ρ v)
    change prod (𝕜 := K) 1 (complexIncl q Ψ ρ (hookStress p q Ψ)) _ = prod (𝕜 := K) m (complexIncl q Ψ ρ
      (prod (𝕜 := K) 1 (hookStress p q Ψ) _)) _ + prod (𝕜 := K) m _ (prod (𝕜 := K) 1 (complexIncl q Ψ ρ
        (hookStress p q Ψ)) _) - _ at h3
    -- the operator on the right hand side on a product
    have h4 : weylStress q ρ w κ (prod (𝕜 := K) m (negIncl q Ψ ρ g) v) = prod (𝕜 := K) m (negIncl q Ψ ρ D₀) v +
        prod (𝕜 := K) m (negIncl q Ψ ρ g) (weylStress q ρ w κ v) -
          (2 * ((m : K) + 1)) • prod (𝕜 := K) m (negIncl q Ψ ρ g) v := by
      have hE : w.energy (negIncl q Ψ ρ g) = negIncl q Ψ ρ ((hookWeight p q Ψ).energy g) := by
        rw [hg, (hookWeight p q Ψ).energy_gen, map_smul, extendHom_gen, w.energy_gen, hw]
      have hX : ∀ a, proj (𝕜 := K) Parity.even ((hookExtCurrents q Ψ ρ).X (a, a)) =
          (hookExtCurrents q Ψ ρ).X (a, a) := fun a => by
        have h := (hookExtCurrents q Ψ ρ).par (a, a)
        rwa [show (Cohomology.GlSuper.gl K p).par (a, a) = Parity.even from Parity.add_self _] at h
      have hJ : negIncl q Ψ ρ (prod (𝕜 := K) 0 (∑ a : I, innerCurr p q Ψ (a, a)) g) =
          ∑ a : I, prod (𝕜 := K) 0 ((hookExtCurrents q Ψ ρ).X (a, a)) (negIncl q Ψ ρ g) := by
        rw [Cohomology.prod_sum_left, map_sum]
        exact Finset.sum_congr rfl fun a _ => VertexAlgHom.map_prod _ _ _ _
      rw [weylStress_apply, weylStress_apply, w.energy_prod, hE, hD₀, hs, map_add, map_smul, hJ,
        Finset.sum_congr rfl fun a _ => Cohomology.even_deriv (hX a) m (negIncl q Ψ ρ g) v, Finset.sum_add_distrib]
      simp only [map_add, map_smul, map_sum, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply]
      push_cast
      module
    rw [h1, h4, VertexAlgHom.map_prod, toComplexExt_negIncl, h3]
    simp only [map_sub, map_add, map_smul, VertexAlgHom.map_prod, toComplexExt_negIncl, ← hv', ← h2,
      LinearMap.smul_apply]
    module

/-- **The conformal vector of the reduction on the reduction of a Weyl module.** Let `T_W` be the representative of the
conformal vector `[ω]` of the Drinfeld–Sokolov reduction in the affine algebra of `𝔭`. Under the assumptions of
`two_hookStress_one_weyl`, and if the basis of `ρ` is finite,

    2T_W₍₁₎v = Ev + (n - 1 - 2q) J₍₀₎v + (c/Ψ - C₀ - (n - 1)e) v

for all closed vectors `v` of the Weyl module of `𝔭`. -/
theorem two_representative_one [Finite J] (h0 : Ψ ≠ 0) {v : NegExt q Ψ ρ} (hv : v ∈ closedWeyl q Ψ ρ) :
    (2 : K) • prod (𝕜 := K) 1 (negIncl q Ψ ρ (representative p q Ψ (reductionStress p q h0))) v = w.energy v +
      ((n : K) - 1 - 2 * (q : ℕ)) • ∑ a : I, prod (𝕜 := K) 0 ((hookExtCurrents q Ψ ρ).X (a, a)) v +
        (c * Ψ⁻¹ - C₀ - ((n : K) - 1) * e) • v := by
  -- in the complex the representative differs from `ω` by an exact vector `Qy`
  obtain ⟨u, hu⟩ := (hookClass_bijective p q Ψ).2 (reductionStress p q h0)
  rw [← hu, representative_hookClass]
  obtain ⟨y, -, -, hy⟩ := (hookMatter p q Ψ).mem_coboundaries.mp (((hookMatter p q Ψ).cohomologyClass_eq_zero ∅).mp
    ((map_sub ((hookMatter p q Ψ).cohomologyClass ∅) ⟨toComplex p q Ψ u.1, toComplex_mem_cocycles u.2⟩
      ⟨hookStress p q Ψ, hookStress_mem p q h0⟩).trans (sub_eq_zero.mpr hu)))
  have hy' : toComplex p q Ψ u.1 = hookStress p q Ψ + (hookMatter p q Ψ).Q y := by
    rw [hy]; exact (add_sub_cancel _ _).symm
  rw [← weylStress_apply, ← sub_eq_zero]
  refine eq_zero_of_toComplexExt_eq q Ψ ρ (sub_mem (Submodule.smul_mem _ _ (prod_mem_weyl _ _ 1 hv.1))
    (weylStress_mem_weyl w _ hv.1)) (y := (2 : K) • prod (𝕜 := K) 1 (complexIncl q Ψ ρ y) (toComplexExt q Ψ ρ v)) ?_
  -- `(Qy)₍₁₎v = Q(y₍₁₎v)`, because `Qv = 0`
  have h1 : complexExtQ q Ψ ρ (prod (𝕜 := K) 1 (complexIncl q Ψ ρ y) (toComplexExt q Ψ ρ v)) =
      prod (𝕜 := K) 1 (complexIncl q Ψ ρ ((hookMatter p q Ψ).Q y)) (toComplexExt q Ψ ρ v) := by
    rw [← complexExtQ_complexIncl]
    refine (Cohomology.odd_deriv (by rw [← VertexAlgHom.map_proj, (hookMatter p q Ψ).q_par]) 1 _ _).trans ?_
    rw [show prod (𝕜 := K) 0 (complexIncl q Ψ ρ (hookMatter p q Ψ).q) (toComplexExt q Ψ ρ v) = 0 from hv.2, map_zero,
      add_zero]
    rfl
  rw [map_sub, map_smul, VertexAlgHom.map_prod, toComplexExt_negIncl, hy', map_add, map_add, LinearMap.add_apply,
    smul_add, two_hookStress_one_weyl q ρ w hs hw hc he hC h0 hv.1, add_sub_cancel_left, map_smul, h1]

end Weyl

/-! ### The currents of the columns -/

section Column

variable (p Ψ) in
/-- **The part of the representative `T_W` that contains only currents `Ê_rs` with `col r = col s`**:

    1/(2Ψ) ∑_{col r = col s} (-1)^{|s|} Ê_rs Ê_sr + ∂ ∑_r (x₀(r) - s_r/(2Ψ)) Ê_rr.

The first term is the sum of the Sugawara vectors of the columns. The numbers `x₀(r)` are the entries of the matrix of
the Dynkin grading (`dynkin`), and the integers `s_r` depend only on the column of `r` (`sideDim`). -/
def columnStress : NegAlgebra p q Ψ := (2 * Ψ)⁻¹ • columnCasimir p q Ψ +
  T (𝕜 := K) (∑ r : Row n I, (dynkin K r - (2 * Ψ)⁻¹ * sideDim K p q (col q r)) • neg p q Ψ r r)

/-- **The representative of the conformal vector of the reduction** is `columnStress p q Ψ - (1/Ψ) ∑_i Ê_{i+1,i}`. -/
theorem representative_eq_columnStress (h0 : Ψ ≠ 0) : representative p q Ψ (reductionStress p q h0) =
    columnStress p q Ψ - Ψ⁻¹ • ∑ i ∈ Finset.range n, entC p q Ψ (i + 1) i := by
  rw [representative_reductionStress, columnStress]
  exact sub_add_eq_add_sub _ _ _

/-- **The mode `ω₍₁₎` of the vector `columnStress`** on a vertex superalgebra `W` with a homomorphism from the affine
algebra of `𝔭`: the sum of the Sugawara operators of the columns, minus `∑_r (x₀(r) - s_r/(2Ψ)) Ê_rr₍₀₎`. -/
theorem columnStress_one {W : Type*} [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W]
    (f : VertexAlgHom K (NegAlgebra p q Ψ) W) (v : W) : prod (𝕜 := K) 1 (f (columnStress p q Ψ)) v =
      prod (𝕜 := K) 1 (f ((2 * Ψ)⁻¹ • columnCasimir p q Ψ)) v -
        ∑ r : Row n I, (dynkin K r - (2 * Ψ)⁻¹ * sideDim K p q (col q r)) •
          prod (𝕜 := K) 0 (f (neg p q Ψ r r)) v := by
  rw [columnStress, map_add, map_add, LinearMap.add_apply, VertexAlgHom.map_T, prod_T_left, Int.cast_one, neg_one_smul,
    sub_self, map_sum, Cohomology.prod_sum_left, sub_eq_add_neg]
  exact congrArg (fun x => _ + -x) (Finset.sum_congr rfl fun r _ => by rw [map_smul, map_smul, LinearMap.smul_apply])

/-- **The currents of the columns on the closed vectors of the Weyl module.** Under the assumptions of
`two_hookStress_one_weyl` let the basis of `ρ` be finite, and let `ω` be the vector `columnStress p q Ψ`. Then

    2ω₍₁₎v = Ev + (n - 1 - 2q) J₍₀₎v + (c/Ψ - C₀ - (n - 1)e) v + (2/Ψ) ∑_i Ê_{i+1,i}₍₁₎v

for all closed vectors `v` of the Weyl module of `𝔭`. -/
theorem two_columnStress_one [Finite J] (w : Weight ((negOPE p q Ψ).extend (negRep q Ψ ρ))) (hs : w.scale = 2)
    (hw : ∀ x, w.wt (.inl x) = (hookWeight p q Ψ).wt x) {c : K} {e C₀ : ℤ} (hc : ∀ v, ρ.casimir v = c • v)
    (he : ∀ j, ∑ r, ρ.wt j r = e) (hC : ∀ j, (w.wt (.inr j) : ℤ) = C₀ + 2 * letterCol q ρ j) (h0 : Ψ ≠ 0)
    {v : NegExt q Ψ ρ} (hv : v ∈ closedWeyl q Ψ ρ) :
    (2 : K) • prod (𝕜 := K) 1 (negIncl q Ψ ρ (columnStress p q Ψ)) v = w.energy v +
      ((n : K) - 1 - 2 * (q : ℕ)) • ∑ a : I, prod (𝕜 := K) 0 ((hookExtCurrents q Ψ ρ).X (a, a)) v +
        (c * Ψ⁻¹ - C₀ - ((n : K) - 1) * e) • v +
          (2 * Ψ⁻¹) • ∑ i ∈ Finset.range n, prod (𝕜 := K) 1 (negIncl q Ψ ρ (entC p q Ψ (i + 1) i)) v := by
  have h := two_representative_one q ρ w hs hw hc he hC h0 hv
  rw [representative_eq_columnStress, map_sub, map_smul, map_sum, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, Cohomology.prod_sum_left, smul_sub, smul_smul, sub_eq_iff_eq_add] at h
  exact h

end Column

end Hook

end W1Infinity.BRST
