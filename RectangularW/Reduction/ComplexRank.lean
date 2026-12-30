module

public import RectangularW.Reduction.Basic
public import VertexAlgebraTools.OperatorProducts.TensorProducts
public import VertexAlgebraTools.LeadingTerms.Ranks

import RectangularW.Reduction.HatCharge
import VertexAlgebraTools.BRST.DrinfeldSokolovCharge
import VertexAlgebraTools.OperatorProducts.Unions
import Mathlib.Tactic.Ring

/-!
# The generators of the BRST complex and the leading part of the BRST operator

The BRST complex `C = V^Ψ(𝔤) ⊗ ghosts(𝔪)` of the Drinfeld–Sokolov reduction is the vertex superalgebra of the currents
`E_x` and of the ghosts `b_a`, `c^a`, whose operator products are linear (`complexOPE`, `complexHom`). It is the sum of
the subspaces of the vectors with the ghost numbers `m ∈ ℤ` (`iSup_ghostNumber`).

The generators have the rank

    ρ(E_x) = 2(L - deg x),      ρ(b_a) = 2(L - deg a),      ρ(c^a) = 2 deg a - 1      (`complexRank`).

The rank of a word in creation operators is the sum of the ranks of its letters, and `lowRank p L Ψ k` is the span of
the words of rank smaller than `k`. This file contains the leading terms of the hatted currents and of the BRST
operator. The base ring `𝕜` is a field that contains `ℚ`.

* `hat_sub_curr_mem`: `Ê_x = E_x` up to lower rank.
* `Q_b_sub_curr_mem`, `Q_c_mem`, `Q_curr_mem`: up to lower rank `Q b_a = E_a`, `Q c^a = 0` and `Q E_x = 0`. So the
  leading part of the BRST operator is linear in the generators.
* `Q_curr`: the exact formula for `Q E_x`.

*Proof.* The bracket adds the degrees. So the bilinears `b_j₍₋₁₎c^i` in `Ê_x` satisfy `deg j = deg x + deg i`, and
their rank is `ρ(E_x) - 1`. The vector `Q c^a` is a sum of terms `c^d₍₋₁₎c^e` with `deg d + deg e = deg a`. The vector
`Q E_x` is a sum of terms `c^a₍₋₁₎E_z` with `deg z = deg a + deg x` and of multiples of `∂c^a` with `deg a = -deg x`.
-/

@[expose] public section

noncomputable section

namespace RectangularW.Reduction

open VertexAlgebraTools VertexSuperAlgebra LinearOPE
open GeneralLinear (gl glForm glCurrents)
open Module.End (eigenspace mem_eigenspace_iff)

variable {I : Type*} [Fintype I] [DecidableEq I] {𝕜 : Type*} [Field 𝕜] [Algebra ℚ 𝕜] (p : I → Parity) (L : ℕ) (Ψ : 𝕜)

/-! ### The generators of the complex -/

/-- The operator products of the currents `E_x` and of the ghosts `c^a`, `b_a`, which generate the complex. -/
abbrev complexOPE : LinearOPE 𝕜 ((Row L I × Row L I) ⊕ (Pos L I ⊕ Pos L I)) :=
  (glOPE (rowParity p L) (Ψ - sdim 𝕜 (rowParity p L)) 1).sum (pairOPE 𝕜 (posLie 𝕜 p L).ghostPar)

omit [Algebra ℚ 𝕜] in
/-- The operator products of the currents and of the ghosts satisfy skew-symmetry and the Jacobi identity. -/
theorem complexOPE_isLie : IsLie (complexOPE p L Ψ) := (glOPE_isLie _ _ _).sum (pairOPE_isLie _)

/-- The homomorphism to the complex from the vertex superalgebra with the operator products `complexOPE`. It maps the
generators to the currents `E_x` and to the ghosts `c^a`, `b_a`. -/
abbrev complexHom : VertexAlgHom 𝕜 (complexOPE p L Ψ).Voa (RectComplex p L Ψ) := toTensor _ _

/-- The complex is isomorphic to the vertex superalgebra with the operator products `complexOPE`. -/
theorem complexHom_bijective : Function.Bijective (complexHom p L Ψ) := (tensorEquiv _ _).bijective

/-- The generators that correspond to the currents. -/
theorem complexHom_curr (x : Row L I × Row L I) : complexHom p L Ψ (Voa.gen _ (.inl x)) = rectCurr p L Ψ x :=
  toTensor_inl _ _ x

/-- The generators that correspond to the ghosts `c`. -/
theorem complexHom_c (a : Pos L I) : complexHom p L Ψ (Voa.gen _ (.inr (.inl a))) = (rectGhosts p L Ψ).c a :=
  toTensor_inr _ _ _

/-- The generators that correspond to the ghosts `b`. -/
theorem complexHom_b (a : Pos L I) : complexHom p L Ψ (Voa.gen _ (.inr (.inr a))) = (rectGhosts p L Ψ).b a :=
  toTensor_inr _ _ _

/-- **The complex is the sum of the subspaces of the vectors with the ghost numbers `m ∈ ℤ`.** -/
theorem iSup_ghostNumber : ⨆ m : ℤ, eigenspace (rectGhosts p L Ψ).num (m : 𝕜) = ⊤ := by
  set F := rectGhosts p L Ψ
  set S := ⨆ m : ℤ, eigenspace F.num (m : 𝕜)
  -- the modes of a vector of a given ghost number act on the sum of the eigenspaces
  have step : ∀ {u : RectComplex p L Ψ} (k : ℤ), F.num u = (k : 𝕜) • u → ∀ m : ℤ, ∀ v ∈ S,
      prod (𝕜 := 𝕜) m u v ∈ S := by
    intro u k hu m v hv
    have h1 : S ≤ S.comap (prod (𝕜 := 𝕜) m u) := iSup_le fun j v hv => Submodule.mem_iSup_of_mem (k + j) <| by
      rw [mem_eigenspace_iff] at hv ⊢
      rw [F.num_prod, hu, hv, map_smul, map_smul, LinearMap.smul_apply, ← add_smul, Int.cast_add]
    exact h1 hv
  have hT : S.comap (complexHom p L Ψ).toLinearMap = ⊤ := by
    refine Voa.eq_top_of_mem _ (Submodule.mem_iSup_of_mem 0 (mem_eigenspace_iff.mpr ?_)) fun a m v hv => ?_
    · rw [Int.cast_zero, zero_smul]
      exact (congrArg F.num (complexHom p L Ψ).map_vac).trans F.num_vac
    · change complexHom p L Ψ (Voa.op _ a m v) ∈ S
      rw [← Voa.prod_gen, VertexAlgHom.map_prod]
      rcases a with x | a | a
      · rw [complexHom_curr]
        refine step 0 ?_ m _ hv
        rw [Int.cast_zero, zero_smul]
        exact F.num_eq_zero (fun e m => b_rectCurr p L Ψ e x m) fun e m => c_rectCurr p L Ψ e x m
      · rw [complexHom_c]
        exact step 1 ((F.num_c a).trans (by rw [Int.cast_one, one_smul])) m _ hv
      · rw [complexHom_b]
        exact step (-1) ((F.num_b a).trans (by rw [Int.cast_neg, Int.cast_one, neg_smul, one_smul])) m _ hv
  refine eq_top_iff.mpr fun v _ => ?_
  obtain ⟨v, rfl⟩ := (complexHom_bijective p L Ψ).2 v
  exact (hT ▸ Submodule.mem_top : v ∈ S.comap (complexHom p L Ψ).toLinearMap)

/-! ### The rank -/

/-- **The rank of the generators**: `ρ(E_x) = 2(L - deg x)`, `ρ(b_a) = 2(L - deg a)` and `ρ(c^a) = 2 deg a - 1`. -/
def complexRank (L : ℕ) (I : Type*) : (Row L I × Row L I) ⊕ (Pos L I ⊕ Pos L I) → ℕ
  | .inl x => (2 * (L - deg x)).toNat
  | .inr (.inl a) => (2 * deg a.1 - 1).toNat
  | .inr (.inr a) => (2 * (L - deg a.1)).toNat

omit [Fintype I] [DecidableEq I] in
/-- The degrees are smaller than the number of columns. -/
theorem deg_lt {L : ℕ} (x : Row L I × Row L I) : deg x < L := by
  have := x.2.1.2
  unfold deg
  omega

omit [Fintype I] [DecidableEq I] in
/-- The rank of a current or of a ghost `b` is positive. -/
theorem complexRank_pos {L : ℕ} (x : Row L I × Row L I) : 0 < (2 * (L - deg x)).toNat := by
  have := deg_lt x
  omega

omit [Algebra ℚ 𝕜] in
/-- The function `complexRank` is a rank for the operator products of the generators. -/
theorem complexRank_isRank : IsRank (complexOPE p L Ψ) (complexRank L I) where
  lin a b c hc := by
    classical
    rcases a with x | a <;> rcases b with y | b <;> try exact absurd hc (Finset.notMem_empty _)
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
    have h := deg_of_mem_support p hz
    have hx := deg_lt x
    have hy := deg_lt y
    have hL := x.1.1.2
    simp only [complexRank]
    omega
  const a b h := by
    rcases a with x | a | a <;> rcases b with y | b | b <;>
      first
      | exact Nat.add_pos_left (complexRank_pos _) _
      | exact Nat.add_pos_right _ (complexRank_pos _)
      | exact absurd rfl (h.elim id id)

/-- The vectors of the complex of rank smaller than `k`. -/
def lowRank (k : ℕ) : Submodule 𝕜 (RectComplex p L Ψ) :=
  (rankLT (complexOPE p L Ψ) (complexRank L I) k).map (complexHom p L Ψ).toLinearMap

/-- A vector whose image in the complex has a rank smaller than `k` has itself a rank smaller than `k`. -/
theorem mem_rankLT_of_lowRank {k : ℕ} {x : (complexOPE p L Ψ).Voa} (h : complexHom p L Ψ x ∈ lowRank p L Ψ k) :
    x ∈ rankLT (complexOPE p L Ψ) (complexRank L I) k := by
  obtain ⟨y, hy, e⟩ := h
  exact (complexHom_bijective p L Ψ).1 e ▸ hy

private theorem lowRank_mono {k l : ℕ} (h : k ≤ l) : lowRank p L Ψ k ≤ lowRank p L Ψ l :=
  Submodule.map_mono (rankLT_mono h)

private theorem creation_mem (a) {m : ℤ} (hm : m < 0) {k : ℕ} {v : RectComplex p L Ψ} (hv : v ∈ lowRank p L Ψ k) :
    prod (𝕜 := 𝕜) m (complexHom p L Ψ (Voa.gen _ a)) v ∈ lowRank p L Ψ (complexRank L I a + k) := by
  obtain ⟨v, hv, rfl⟩ := hv
  refine ⟨Voa.op _ a m v, creation_mem_rankLT a hm hv, ?_⟩
  rw [← Voa.prod_gen]
  exact (complexHom p L Ψ).map_prod m _ v

private theorem vac_mem : vac (𝕜 := 𝕜) ∈ lowRank p L Ψ 1 :=
  ⟨vac (𝕜 := 𝕜), word_mem_rankLT (l := []) (by simp) Nat.zero_lt_one, (complexHom p L Ψ).map_vac⟩

/-- The rank of a product `a₍₋₁₎b` of two generators is the sum of their ranks. -/
private theorem prod_gen_mem (a b) :
    prod (𝕜 := 𝕜) (-1) (complexHom p L Ψ (Voa.gen _ a)) (complexHom p L Ψ (Voa.gen _ b)) ∈
      lowRank p L Ψ (complexRank L I a + (complexRank L I b + 1)) := by
  have h := creation_mem p L Ψ b (m := -1) (by norm_num) (vac_mem p L Ψ)
  rw [prod_vac_neg_one] at h
  exact creation_mem p L Ψ a (by norm_num) h

/-! ### The leading terms -/

/-- **The leading term of a hatted current**: `Ê_x = E_x` up to lower rank. -/
theorem hat_sub_curr_mem (x : Row L I × Row L I) :
    hat p L Ψ x - rectCurr p L Ψ x ∈ lowRank p L Ψ (complexRank L I (.inl x)) := by
  rw [hat, add_sub_cancel_left]
  refine Submodule.smul_mem _ _ (sum_mem fun i _ => sum_mem fun j _ => ?_)
  by_cases h : (gl 𝕜 (rowParity p L)).f x i.1 j.1 = 0
  · rw [h, zero_smul]; exact zero_mem _
  · refine Submodule.smul_mem _ _ ?_
    rw [GhostFields.E, ← complexHom_b, ← complexHom_c]
    refine lowRank_mono p L Ψ ?_ (prod_gen_mem p L Ψ _ _)
    have h1 := deg_of_ne_zero p h
    have h2 := deg_lt x
    have h3 := deg_lt j.1
    have h4 := i.2
    simp only [complexRank]
    omega

/-- **The leading term of `Q b_a`**: `Q b_a = E_a` up to lower rank. -/
theorem Q_b_sub_curr_mem (a : Pos L I) : (rectMatter p L Ψ).Q ((rectGhosts p L Ψ).b a) - rectCurr p L Ψ a.1 ∈
    lowRank p L Ψ (complexRank L I (.inr (.inr a))) := by
  have h : (rectMatter p L Ψ).tot a = hat p L Ψ a.1 + character 𝕜 p a.1 • vac (𝕜 := 𝕜) :=
    (rectData p L Ψ).tot_eq (rectMatter p L Ψ) (fun _ => rfl) a
  rw [(rectMatter p L Ψ).Q_b, h, add_comm, add_sub_assoc]
  refine add_mem (Submodule.smul_mem _ _ (lowRank_mono p L Ψ ?_ (vac_mem p L Ψ))) (hat_sub_curr_mem p L Ψ a.1)
  have h1 := deg_lt a.1
  simp only [complexRank]
  omega

/-- **The vector `Q c^a` has a lower rank than `c^a`.** -/
theorem Q_c_mem (a : Pos L I) :
    (rectMatter p L Ψ).Q ((rectGhosts p L Ψ).c a) ∈ lowRank p L Ψ (complexRank L I (.inr (.inl a))) := by
  rw [← ghostC_eq, Q_ghostC]
  refine neg_mem (sum_mem fun t _ => Submodule.smul_mem _ _ ?_)
  by_cases h1 : 0 < deg (a.1.1, t)
  · by_cases h2 : 0 < deg (t, a.1.2)
    · rw [ghostC, ghostC, dite_eq_left h1, dite_eq_left h2, ← complexHom_c, ← complexHom_c]
      refine lowRank_mono p L Ψ ?_ (prod_gen_mem p L Ψ _ _)
      have h3 : deg a.1 = deg (a.1.1, t) + deg (t, a.1.2) := by unfold deg; ring
      simp only [complexRank]
      omega
    · rw [ghostC_eq_zero p L Ψ h2, map_zero]; exact zero_mem _
  · rw [ghostC_eq_zero p L Ψ h1, map_zero, LinearMap.zero_apply]; exact zero_mem _

/-- **The BRST operator on the currents**: `Q E_x = ∑_a (∑_z f_ax^z c^a₍₋₁₎E_z + κ(a, x) ∂c^a)`, where `a` runs over the
matrix units of positive degree, `f` are the structure constants and `κ` is the form of the currents. -/
theorem Q_curr (x : Row L I × Row L I) : (rectMatter p L Ψ).Q (rectCurr p L Ψ x) =
    ∑ a : Pos L I, (∑ z, (gl 𝕜 (rowParity p L)).f a.1 x z •
        prod (𝕜 := 𝕜) (-1) ((rectGhosts p L Ψ).c a) (rectCurr p L Ψ z) +
      (glForm 𝕜 (rowParity p L) (Ψ - sdim 𝕜 (rowParity p L)) 1).B a.1 x •
        T (𝕜 := 𝕜) ((rectGhosts p L Ψ).c a)) := by
  let Y := glCurrents (rectCurr_hasOPE p L Ψ)
  -- the constants in the currents of `𝔪` do not contribute
  have hK : ∀ (a : Pos L I) (m : ℤ), 0 ≤ m → prod (𝕜 := 𝕜) m ((rectMatter p L Ψ).K a) (rectCurr p L Ψ x) =
      prod (𝕜 := 𝕜) m (rectCurr p L Ψ a.1) (rectCurr p L Ψ x) := fun a m hm => by
    change prod (𝕜 := 𝕜) m (rectCurr p L Ψ a.1 + character 𝕜 p a.1 • vac (𝕜 := 𝕜)) _ = _
    rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, vac_prod_ne _ _ (by omega), smul_zero, add_zero]
  rw [(rectMatter p L Ψ).Q_of_no_ghosts (fun a m => b_rectCurr p L Ψ a x m) (fun a m => c_rectCurr p L Ψ a x m)
    fun a m hm => (hK a m (Int.natCast_nonneg m)).trans (Y.high a.1 x m hm)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hK a 0 le_rfl, hK a 1 zero_le_one, show prod (𝕜 := 𝕜) 0 (rectCurr p L Ψ a.1) (rectCurr p L Ψ x) = _ from
    Y.zero a.1 x, show prod (𝕜 := 𝕜) 1 (rectCurr p L Ψ a.1) (rectCurr p L Ψ x) = _ from Y.one a.1 x, map_smul,
    prod_neg_two_vac, map_sum]
  simp only [map_smul]
  rfl

omit [Algebra ℚ 𝕜] in
/-- The form of the currents vanishes for two matrix units of the degrees `d > 0` and `d' ≠ -d`. -/
private theorem deg_of_form {a : Pos L I} {x : Row L I × Row L I}
    (h : (glForm 𝕜 (rowParity p L) (Ψ - sdim 𝕜 (rowParity p L)) 1).B a.1 x ≠ 0) : deg x = -deg a.1 := by
  by_contra h1
  refine h ?_
  change _ * strForm (rowParity p L) a.1 x + 1 * (strace (rowParity p L) a.1 * _) = 0
  rw [strForm_eq_zero p (by omega), strace_eq_zero p a.2.ne', zero_mul, mul_zero, mul_zero, add_zero]

/-- **The vector `Q E_x` has a lower rank than `E_x`.** -/
theorem Q_curr_mem (x : Row L I × Row L I) :
    (rectMatter p L Ψ).Q (rectCurr p L Ψ x) ∈ lowRank p L Ψ (complexRank L I (.inl x)) := by
  rw [Q_curr]
  have hx := deg_lt x
  refine sum_mem fun a _ => add_mem (sum_mem fun z _ => ?_) ?_
  · by_cases h : (gl 𝕜 (rowParity p L)).f a.1 x z = 0
    · rw [h, zero_smul]; exact zero_mem _
    · refine Submodule.smul_mem _ _ ?_
      rw [← complexHom_c, ← complexHom_curr]
      refine lowRank_mono p L Ψ ?_ (prod_gen_mem p L Ψ _ _)
      have h1 := deg_of_ne_zero p h
      have h2 := deg_lt z
      have h3 := a.2
      simp only [complexRank]
      omega
  · by_cases h : (glForm 𝕜 (rowParity p L) (Ψ - sdim 𝕜 (rowParity p L)) 1).B a.1 x = 0
    · rw [h, zero_smul]; exact zero_mem _
    · refine Submodule.smul_mem _ _ ?_
      rw [← prod_neg_two_vac, ← complexHom_c]
      refine lowRank_mono p L Ψ ?_ (creation_mem p L Ψ _ (by norm_num) (vac_mem p L Ψ))
      have h1 := deg_of_form p L Ψ h
      have h2 := deg_lt a.1
      have h3 := a.2
      simp only [complexRank]
      omega

end RectangularW.Reduction
