module

public import W1Infinity.BRST.Hook.HatCharge
public import VertexAlgebraTools.OperatorProducts.TensorProducts
public import VertexAlgebraTools.LeadingTerms.Ranks

import VertexAlgebraTools.BRST.DrinfeldSokolovCharge
import W1Infinity.BRST.LineSystems
import Mathlib.Tactic.Ring

/-!
# The generators of the BRST complex and the leading part of the BRST operator

The BRST complex `C = V^Ψ(𝔤𝔩(M+n|L)) ⊗ ghosts(𝔪)` of the Drinfeld–Sokolov reduction is the vertex superalgebra of the
currents `E_x` and of the ghosts `b_a`, `c^a`, whose operator products are linear (`complexOPE`, `complexHom`). It is
the sum of the subspaces of the vectors with the ghost numbers `m ∈ ℤ` (`iSup_ghostNumber`).

The generators have the rank

    ρ(E_x) = 2(n - deg x),      ρ(b_a) = 2(n - deg a),      ρ(c^a) = 2 deg a - 1      (`complexRank`).

The rank of a word in creation operators is the sum of the ranks of its letters, and `lowRank p q Ψ k` is the span of
the words of rank smaller than `k`. This file contains the leading terms of the hatted currents and of the BRST
operator.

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

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools VertexSuperAlgebra LinearOPE
open GeneralLinear (gl glForm glCurrents)
open Module.End (eigenspace mem_eigenspace_iff)

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (p : I → Parity)
  (q : Fin n) (Ψ : K)

/-! ### The generators of the complex -/

/-- The operator products of the currents `E_x` and of the ghosts `c^a`, `b_a`, which generate the complex. -/
abbrev complexOPE : LinearOPE K ((Row n I × Row n I) ⊕ (Pos I q ⊕ Pos I q)) :=
  (glOPE (rowParity p) (Ψ - sdim K (rowParity (n := n) p)) 1).sum (pairOPE K (posLie K p q).ghostPar)

omit [Algebra ℚ K] in
/-- These operator products satisfy skew-symmetry and the Jacobi identity. -/
theorem complexOPE_isLie : IsLie (complexOPE p q Ψ) := (glOPE_isLie _ _ _).sum (pairOPE_isLie _)

/-- The homomorphism from the vertex superalgebra of this list to the complex. -/
abbrev complexHom : VertexAlgHom K (complexOPE p q Ψ).Voa (HookComplex p q Ψ) := toTensor _ _

/-- The complex is isomorphic to the vertex superalgebra of the list. -/
theorem complexHom_bijective : Function.Bijective (complexHom p q Ψ) := (tensorEquiv _ _).bijective

/-- The generators that correspond to the currents. -/
theorem complexHom_curr (x : Row n I × Row n I) : complexHom p q Ψ (Voa.gen _ (.inl x)) = hookCurr p q Ψ x :=
  toTensor_inl _ _ x

/-- The generators that correspond to the ghosts `c`. -/
theorem complexHom_c (a : Pos I q) : complexHom p q Ψ (Voa.gen _ (.inr (.inl a))) = (hookGhosts p q Ψ).c a :=
  toTensor_inr _ _ _

/-- The generators that correspond to the ghosts `b`. -/
theorem complexHom_b (a : Pos I q) : complexHom p q Ψ (Voa.gen _ (.inr (.inr a))) = (hookGhosts p q Ψ).b a :=
  toTensor_inr _ _ _

/-- **The complex is the sum of the subspaces of the vectors with the ghost numbers `m ∈ ℤ`.** -/
theorem iSup_ghostNumber : ⨆ m : ℤ, eigenspace (hookGhosts p q Ψ).num (m : K) = ⊤ := by
  set F := hookGhosts p q Ψ
  set S := ⨆ m : ℤ, eigenspace F.num (m : K)
  -- the modes of a vector of a given ghost number act on the sum of the eigenspaces
  have step : ∀ {u : HookComplex p q Ψ} (k : ℤ), F.num u = (k : K) • u → ∀ m : ℤ, ∀ v ∈ S,
      prod (𝕜 := K) m u v ∈ S := by
    intro u k hu m v hv
    have h1 : S ≤ S.comap (prod (𝕜 := K) m u) := iSup_le fun j v hv => Submodule.mem_iSup_of_mem (k + j) <| by
      rw [mem_eigenspace_iff] at hv ⊢
      rw [F.num_prod, hu, hv, map_smul, map_smul, LinearMap.smul_apply, ← add_smul, Int.cast_add]
    exact h1 hv
  have hT : S.comap (complexHom p q Ψ).toLinearMap = ⊤ := by
    refine Voa.eq_top_of_mem _ (Submodule.mem_iSup_of_mem 0 (mem_eigenspace_iff.mpr ?_)) fun a m v hv => ?_
    · rw [Int.cast_zero, zero_smul]
      exact (congrArg F.num (complexHom p q Ψ).map_vac).trans F.num_vac
    · change complexHom p q Ψ (Voa.op _ a m v) ∈ S
      rw [← Voa.prod_gen, VertexAlgHom.map_prod]
      rcases a with x | a | a
      · rw [complexHom_curr]
        refine step 0 ?_ m _ hv
        rw [Int.cast_zero, zero_smul]
        exact F.num_eq_zero (fun e m => b_hookCurr p q Ψ e x m) fun e m => c_hookCurr p q Ψ e x m
      · rw [complexHom_c]
        exact step 1 ((F.num_c a).trans (by rw [Int.cast_one, one_smul])) m _ hv
      · rw [complexHom_b]
        exact step (-1) ((F.num_b a).trans (by rw [Int.cast_neg, Int.cast_one, neg_smul, one_smul])) m _ hv
  refine eq_top_iff.mpr fun v _ => ?_
  obtain ⟨v, rfl⟩ := (complexHom_bijective p q Ψ).2 v
  exact (hT ▸ Submodule.mem_top : v ∈ S.comap (complexHom p q Ψ).toLinearMap)

/-! ### The rank -/

/-- **The rank of the generators**: `ρ(E_x) = 2(n - deg x)`, `ρ(b_a) = 2(n - deg a)` and `ρ(c^a) = 2 deg a - 1`. -/
def complexRank : (Row n I × Row n I) ⊕ (Pos I q ⊕ Pos I q) → ℕ
  | .inl x => (2 * (n - deg q x)).toNat
  | .inr (.inl a) => (2 * deg q a.1 - 1).toNat
  | .inr (.inr a) => (2 * (n - deg q a.1)).toNat

omit [Fintype I] [DecidableEq I] in
/-- The degrees are smaller than the number of columns. -/
theorem deg_lt (x : Row n I × Row n I) : deg q x < n := by
  have := (col q x.2).2
  unfold deg
  omega

omit [Fintype I] [DecidableEq I] in
/-- The rank of a current or of a ghost `b` is positive. -/
theorem complexRank_pos (x : Row n I × Row n I) : 0 < (2 * (n - deg q x)).toNat := by
  have := deg_lt q x
  omega

omit [Algebra ℚ K] in
/-- The function `complexRank` is a rank for the operator products of the generators. -/
theorem complexRank_isRank : IsRank (complexOPE p q Ψ) (complexRank q) where
  lin a b c hc := by
    classical
    rcases a with x | a <;> rcases b with y | b <;> try exact absurd hc (Finset.notMem_empty _)
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
    have h := deg_of_mem_support p q hz
    have hx := deg_lt q x
    have hy := deg_lt q y
    have hn := (Nat.zero_le _).trans_lt q.2
    simp only [complexRank]
    omega
  const a b h := by
    rcases a with x | a | a <;> rcases b with y | b | b <;>
      first
      | exact Nat.add_pos_left (complexRank_pos q _) _
      | exact Nat.add_pos_right _ (complexRank_pos q _)
      | exact absurd rfl (h.elim id id)

/-- The vectors of the complex of rank smaller than `k`. -/
def lowRank (k : ℕ) : Submodule K (HookComplex p q Ψ) :=
  (rankLT (complexOPE p q Ψ) (complexRank q) k).map (complexHom p q Ψ).toLinearMap

/-- The ranks of a vector in the complex and in the vertex superalgebra of the list agree. -/
theorem mem_rankLT_of_lowRank {k : ℕ} {x : (complexOPE p q Ψ).Voa} (h : complexHom p q Ψ x ∈ lowRank p q Ψ k) :
    x ∈ rankLT (complexOPE p q Ψ) (complexRank q) k := by
  obtain ⟨y, hy, e⟩ := h
  exact (complexHom_bijective p q Ψ).1 e ▸ hy

private theorem lowRank_mono {k l : ℕ} (h : k ≤ l) : lowRank p q Ψ k ≤ lowRank p q Ψ l :=
  Submodule.map_mono (rankLT_mono h)

private theorem creation_mem (a) {m : ℤ} (hm : m < 0) {k : ℕ} {v : HookComplex p q Ψ} (hv : v ∈ lowRank p q Ψ k) :
    prod (𝕜 := K) m (complexHom p q Ψ (Voa.gen _ a)) v ∈ lowRank p q Ψ (complexRank q a + k) := by
  obtain ⟨v, hv, rfl⟩ := hv
  refine ⟨Voa.op _ a m v, creation_mem_rankLT a hm hv, ?_⟩
  rw [← Voa.prod_gen]
  exact (complexHom p q Ψ).map_prod m _ v

private theorem vac_mem : vac (𝕜 := K) ∈ lowRank p q Ψ 1 :=
  ⟨vac (𝕜 := K), word_mem_rankLT (l := []) (by simp) Nat.zero_lt_one, (complexHom p q Ψ).map_vac⟩

/-- A mode of a generator, applied to another one. -/
private theorem mode_mem (a b) {m : ℤ} (hm : m < 0) :
    prod (𝕜 := K) m (complexHom p q Ψ (Voa.gen _ a)) (complexHom p q Ψ (Voa.gen _ b)) ∈
      lowRank p q Ψ (complexRank q a + (complexRank q b + 1)) := by
  have h := creation_mem p q Ψ b (m := -1) (by norm_num) (vac_mem p q Ψ)
  rw [prod_vac_neg_one] at h
  exact creation_mem p q Ψ a hm h

/-! ### The leading terms -/

/-- **The leading term of a hatted current**: `Ê_x = E_x` up to lower rank. -/
theorem hat_sub_curr_mem (x : Row n I × Row n I) :
    hat p q Ψ x - hookCurr p q Ψ x ∈ lowRank p q Ψ (complexRank q (.inl x)) := by
  rw [hat, add_sub_cancel_left]
  refine Submodule.smul_mem _ _ (sum_mem fun i _ => sum_mem fun j _ => ?_)
  by_cases h : (gl K (rowParity (n := n) p)).f x i.1 j.1 = 0
  · rw [h, zero_smul]; exact zero_mem _
  · refine Submodule.smul_mem _ _ ?_
    rw [GhostFields.E, ← complexHom_b, ← complexHom_c]
    refine lowRank_mono p q Ψ ?_ (mode_mem p q Ψ _ _ (by norm_num))
    have h1 := deg_of_ne_zero p q h
    have h2 := deg_lt q x
    have h3 := deg_lt q j.1
    have h4 := i.2
    simp only [complexRank]
    omega

/-- **The leading term of `Q b_a`**: `Q b_a = E_a` up to lower rank. -/
theorem Q_b_sub_curr_mem (a : Pos I q) : (hookMatter p q Ψ).Q ((hookGhosts p q Ψ).b a) - hookCurr p q Ψ a.1 ∈
    lowRank p q Ψ (complexRank q (.inr (.inr a))) := by
  have h : (hookMatter p q Ψ).tot a = hat p q Ψ a.1 + character K a.1 • vac (𝕜 := K) :=
    (hookData p q Ψ).tot_eq (hookMatter p q Ψ) (fun _ => rfl) a
  rw [(hookMatter p q Ψ).Q_b, h, add_comm, add_sub_assoc]
  refine add_mem (Submodule.smul_mem _ _ (lowRank_mono p q Ψ ?_ (vac_mem p q Ψ))) (hat_sub_curr_mem p q Ψ a.1)
  have h1 := deg_lt q a.1
  simp only [complexRank]
  omega

/-- **The vector `Q c^a` has a lower rank than `c^a`.** -/
theorem Q_c_mem (a : Pos I q) :
    (hookMatter p q Ψ).Q ((hookGhosts p q Ψ).c a) ∈ lowRank p q Ψ (complexRank q (.inr (.inl a))) := by
  rw [← ghostC_eq, Q_ghostC]
  refine neg_mem (sum_mem fun t _ => Submodule.smul_mem _ _ ?_)
  by_cases h1 : 0 < deg q (a.1.1, t)
  · by_cases h2 : 0 < deg q (t, a.1.2)
    · rw [ghostC, ghostC, dite_eq_left h1, dite_eq_left h2, ← complexHom_c, ← complexHom_c]
      refine lowRank_mono p q Ψ ?_ (mode_mem p q Ψ _ _ (by norm_num))
      have h3 : deg q a.1 = deg q (a.1.1, t) + deg q (t, a.1.2) := by unfold deg; dsimp only; ring
      simp only [complexRank]
      omega
    · rw [show ghostC p q Ψ t a.1.2 = 0 from dite_eq_right h2, map_zero]; exact zero_mem _
  · rw [show ghostC p q Ψ a.1.1 t = 0 from dite_eq_right h1, map_zero, LinearMap.zero_apply]; exact zero_mem _

/-- **The BRST operator on the currents**: `Q E_x = ∑_a (∑_z f_ax^z c^a₍₋₁₎E_z + κ(a, x) ∂c^a)`, where `a` runs over the
matrix units of positive degree, `f` are the structure constants and `κ` is the form of the currents. -/
theorem Q_curr (x : Row n I × Row n I) : (hookMatter p q Ψ).Q (hookCurr p q Ψ x) =
    ∑ a : Pos I q, (∑ z, (gl K (rowParity (n := n) p)).f a.1 x z •
        prod (𝕜 := K) (-1) ((hookGhosts p q Ψ).c a) (hookCurr p q Ψ z) +
      (glForm K (rowParity (n := n) p) (Ψ - sdim K (rowParity (n := n) p)) 1).B a.1 x •
        T (𝕜 := K) ((hookGhosts p q Ψ).c a)) := by
  let Y := glCurrents (hookCurr_hasOPE p q Ψ)
  -- the constants in the currents of `𝔪` do not contribute
  have hK : ∀ (a : Pos I q) (m : ℤ), 0 ≤ m → prod (𝕜 := K) m ((hookMatter p q Ψ).K a) (hookCurr p q Ψ x) =
      prod (𝕜 := K) m (hookCurr p q Ψ a.1) (hookCurr p q Ψ x) := fun a m hm => by
    change prod (𝕜 := K) m (hookCurr p q Ψ a.1 + character K a.1 • vac (𝕜 := K)) _ = _
    rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, vac_prod_ne _ _ (by omega), smul_zero, add_zero]
  rw [(hookMatter p q Ψ).Q_of_no_ghosts (fun a m => b_hookCurr p q Ψ a x m) (fun a m => c_hookCurr p q Ψ a x m)
    fun a m hm => (hK a m (Int.natCast_nonneg m)).trans (Y.high a.1 x m hm)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hK a 0 le_rfl, hK a 1 zero_le_one, show prod (𝕜 := K) 0 (hookCurr p q Ψ a.1) (hookCurr p q Ψ x) = _ from
    Y.zero a.1 x, show prod (𝕜 := K) 1 (hookCurr p q Ψ a.1) (hookCurr p q Ψ x) = _ from Y.one a.1 x, map_smul,
    prod_neg_two_vac, map_sum]
  simp only [map_smul]
  rfl

omit [Algebra ℚ K] in
/-- The form of the currents vanishes for two matrix units of the degrees `d > 0` and `d' ≠ -d`. -/
private theorem deg_of_form {a : Pos I q} {x : Row n I × Row n I}
    (h : (glForm K (rowParity (n := n) p) (Ψ - sdim K (rowParity (n := n) p)) 1).B a.1 x ≠ 0) :
    deg q x = -deg q a.1 := by
  have h1 : (strace (rowParity (n := n) p) a.1 : K) = 0 := ite_eq_right fun h => by
    have h2 := a.2
    unfold deg at h2
    rw [h] at h2
    omega
  have h2 : a.1.2 = x.1 ∧ a.1.1 = x.2 := by
    by_contra h2
    refine h ?_
    change _ * strForm (rowParity (n := n) p) a.1 x + _ * (strace (rowParity (n := n) p) a.1 * _) = 0
    rw [h1, strForm, ite_eq_right h2]
    ring
  unfold deg
  rw [← h2.1, ← h2.2]
  ring

/-- **The vector `Q E_x` has a lower rank than `E_x`.** -/
theorem Q_curr_mem (x : Row n I × Row n I) :
    (hookMatter p q Ψ).Q (hookCurr p q Ψ x) ∈ lowRank p q Ψ (complexRank q (.inl x)) := by
  rw [Q_curr]
  have hx := deg_lt q x
  refine sum_mem fun a _ => add_mem (sum_mem fun z _ => ?_) ?_
  · by_cases h : (gl K (rowParity (n := n) p)).f a.1 x z = 0
    · rw [h, zero_smul]; exact zero_mem _
    · refine Submodule.smul_mem _ _ ?_
      rw [← complexHom_c, ← complexHom_curr]
      refine lowRank_mono p q Ψ ?_ (mode_mem p q Ψ _ _ (by norm_num))
      have h1 := deg_of_ne_zero p q h
      have h2 := deg_lt q z
      have h3 := a.2
      simp only [complexRank]
      omega
  · by_cases h : (glForm K (rowParity (n := n) p) (Ψ - sdim K (rowParity (n := n) p)) 1).B a.1 x = 0
    · rw [h, zero_smul]; exact zero_mem _
    · refine Submodule.smul_mem _ _ ?_
      rw [← prod_neg_two_vac, ← complexHom_c]
      refine lowRank_mono p q Ψ ?_ (creation_mem p q Ψ _ (by norm_num) (vac_mem p q Ψ))
      have h1 := deg_of_form p q Ψ h
      have h2 := deg_lt q a.1
      have h3 := a.2
      simp only [complexRank]
      omega

end W1Infinity.BRST.Hook
