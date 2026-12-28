module

public import W1Infinity.BRST.Representations.GlConstructions
public import W1Infinity.BRST.Representations.GlRep

import W1Infinity.BRST.GlLie
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Representations of `𝔤𝔩(M|L)` with a multiple of the supertrace

The supertrace of a bracket is zero. So for every integer `t` the map `E ↦ t str(E)` is a representation of `𝔤𝔩(M|L)` on
a space of dimension one, where `str(E_ab) = δ_ab (-1)^|a|` for the matrix units (`strace`). This file
contains the tensor products of representations with this one.

* `GlRep.addStr ρ t`: **the representation `ρ ⊗ (t · str)`.** Its space is the space of `ρ`, and a matrix unit `E` acts
  by `ρ(E) + t str(E)` (`GlRep.addStr_op`). The number `t` is an integer, because the weights of a representation
  (`GlRep`) are integers.
* `GlRep.addStr_zero`: for `t = 0` this is the representation `ρ`.
* `GlRep.dual_addStr`: the dual representation of `ρ ⊗ (t · str)` is `ρ* ⊗ (-t · str)`.
* `GlRep.IsHom.addStr`, `GlRep.addStr_tensor`: a homomorphism from `ρ` to `σ` is also a homomorphism from
  `ρ ⊗ (t · str)` to `σ ⊗ (t · str)`, and the identity map is a homomorphism from `(ρ ⊗ (t · str)) ⊗ σ` to
  `ρ ⊗ (σ ⊗ (t · str))`.
* `GlRep.isIrreducible_addStr`: the representation `ρ ⊗ (t · str)` is irreducible if and only if `ρ` is irreducible,
  because the two representations have the same invariant subspaces. So in characteristic zero the Casimir operator of
  `ρ ⊗ (t · str)` is an integer for irreducible `ρ` with a finite basis (`GlRep.IsIrreducible.exists_casimir_addStr`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.GlRep

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE

variable {K : Type*} [CommRing K] {I : Type*} [DecidableEq I] {p : I → Parity} {J J' : Type*}

/-! ### The representation -/

/-- The vector `t str(E_x) e_j`. -/
private theorem ite_single_eq (t : K) (x : I × I) (j : J) :
    (if x.1 = x.2 then Finsupp.single j (t * sgn K (p x.1)) else 0) = (t * strace p x) • Finsupp.single j 1 := by
  rw [strace]
  split_ifs
  · rw [Finsupp.smul_single_one]
  · rw [mul_zero, zero_smul]

/-- A family of vectors with multiples of the basis vectors added, applied to a combination. -/
private theorem linComb_add_single (A : J → J →₀ K) (c : K) (v : J →₀ K) :
    Finsupp.linearCombination K (fun j => A j + c • Finsupp.single j 1) v =
      Finsupp.linearCombination K A v + c • v := by
  rw [linComb_add, linComb_smul, Finsupp.linearCombination_apply K (v := fun j => Finsupp.single j 1)]
  simp only [Finsupp.smul_single_one, Finsupp.sum_single]

/-- **The representation `ρ ⊗ (t · str)`**: every matrix unit `E_x` acts by `ρ(E_x) + t str(E_x)` on the space of `ρ`,
for an integer `t`. -/
def addStr (ρ : GlRep K p J) (t : ℤ) : GlRep K p J where
  par := ρ.par
  act x j := ρ.act x j + if x.1 = x.2 then Finsupp.single j ((t : K) * sgn K (p x.1)) else 0
  act_par x j i hi := by
    classical
    rcases Finset.mem_union.mp (Finsupp.support_add hi) with h | h
    · exact ρ.act_par x j i h
    · split_ifs at h with hx
      · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h), hx, Parity.add_self, Parity.even_add]
      · exact absurd h (Finset.notMem_empty _)
  act_lin x y j := by
    -- the additional terms are multiples `c x` of the identity, and `c` vanishes on the bracket
    let c : I × I → K := fun x => t * strace p x
    have h1 : Finsupp.linearCombination K c (glBracket p x y) = 0 := by
      refine (map_linComb (LinearMap.mulLeft K (t : K)) (strace p) _).symm.trans ?_
      rw [strace_glBracket, map_zero]
    have h2 : Finsupp.linearCombination K (fun x => ρ.act x j + c x • Finsupp.single j 1) (glBracket p x y) =
        Finsupp.linearCombination K (fun x => ρ.act x j) (glBracket p x y) := by
      rw [linComb_add, add_eq_left]
      refine (map_linComb (LinearMap.toSpanSingleton K (J →₀ K) (Finsupp.single j 1)) c _).symm.trans ?_
      rw [h1, map_zero]
    -- the sign of the commutator is one, if one of the numbers `c x` and `c y` is not zero
    have h3 : c x = glSign K p x y * c x := by
      simp only [c, strace]; split_ifs with h
      · rw [glSign_of_eq p h, one_mul]
      · rw [mul_zero, mul_zero]
    have h4 : c y = glSign K p x y * c y := by
      simp only [c, strace]; split_ifs with h
      · rw [glSign_comm, glSign_of_eq p h, one_mul]
      · rw [mul_zero, mul_zero]
    simp only [ite_single_eq]
    refine h2.trans ?_
    change _ = Finsupp.linearCombination K (fun j => ρ.act x j + c x • Finsupp.single j 1)
      (ρ.act y j + c y • Finsupp.single j 1) - glSign K p x y •
        Finsupp.linearCombination K (fun j => ρ.act y j + c y • Finsupp.single j 1)
          (ρ.act x j + c x • Finsupp.single j 1)
    simp only [linComb_add_single, map_add, map_smul, Finsupp.linearCombination_single, one_smul]
    rw [ρ.act_lin, smul_add (glSign K p x y), smul_add (glSign K p x y), smul_smul (glSign K p x y),
      smul_smul (glSign K p x y), ← h3, ← h4]
    module
  wt j i := ρ.wt j i + t * (sgn ℤ (p i))
  act_diag i j := by
    rw [ite_eq_left rfl, ρ.act_diag, ← Finsupp.single_add]
    congr 1
    cases p i <;> simp [sgn_even, sgn_odd]

variable {ρ : GlRep K p J} {σ : GlRep K p J'}

variable (ρ) in
/-- The matrix units on the basis vectors `e_j` of the representation `ρ ⊗ (t · str)`:
`E_x e_j = ρ(E_x)e_j + t str(E_x) e_j`. -/
theorem addStr_act (t : ℤ) (x : I × I) (j : J) :
    (ρ.addStr t).act x j = ρ.act x j + ((t : K) * strace p x) • Finsupp.single j 1 :=
  congrArg (ρ.act x j + ·) (ite_single_eq _ x j)

variable (ρ) in
/-- **The matrix units on the representation `ρ ⊗ (t · str)`** act by `ρ(E_x) + t str(E_x)`. -/
theorem addStr_op (t : ℤ) (x : I × I) (v : J →₀ K) :
    (ρ.addStr t).op x v = ρ.op x v + ((t : K) * strace p x) • v := by
  rw [op, show (ρ.addStr t).act x = _ from funext (ρ.addStr_act t x), linComb_add_single]
  rfl

variable (ρ) in
/-- The action of a matrix unit on a basis vector `e_j` of `ρ ⊗ (t · str)`, where the basis vectors `e_i` are replaced
by arbitrary vectors `v_i` of a space. -/
theorem linComb_addStr {M : Type*} [AddCommGroup M] [Module K M] (t : ℤ) (x : I × I) (j : J) (v : J → M) :
    Finsupp.linearCombination K v ((ρ.addStr t).act x j) =
      Finsupp.linearCombination K v (ρ.act x j) + if x.1 = x.2 then ((t : K) * sgn K (p x.1)) • v j else 0 := by
  change Finsupp.linearCombination K v (ρ.act x j + _) = _
  rw [map_add]
  split_ifs
  · rw [Finsupp.linearCombination_single]
  · rw [map_zero]

variable (ρ) in
/-- The representation `ρ ⊗ (0 · str)` is `ρ`. -/
theorem addStr_zero : ρ.addStr 0 = ρ := by
  refine GlRep.ext rfl (funext fun x => funext fun j => ?_) (funext fun j => funext fun i => ?_)
  · change ρ.act x j + _ = _
    rw [Int.cast_zero, zero_mul, Finsupp.single_zero, ite_self, add_zero]
  · change ρ.wt j i + 0 * _ = _
    rw [zero_mul, add_zero]

/-- The sign operators do not change. -/
theorem addStr_signOp (t : ℤ) (q : Parity) (v : J →₀ K) : (ρ.addStr t).signOp q v = ρ.signOp q v := rfl

/-! ### Duals, homomorphisms and tensor products -/

variable (ρ) in
/-- **The dual of the representation** `ρ ⊗ (t · str)` is `ρ* ⊗ (-t · str)`. -/
theorem dual_addStr [Fintype J] (t : ℤ) : (ρ.addStr t).dual = ρ.dual.addStr (-t) := by
  classical
  refine GlRep.ext rfl (funext fun x => funext fun j => Finsupp.ext fun i => ?_)
    (funext fun j => funext fun i => ?_)
  · change -Parity.koszulSign K (p x.1 + p x.2) (ρ.par j) * (ρ.act x i + _) j = ((ρ.dualAct x j : J →₀ K) + _) i
    rw [Finsupp.add_apply, Finsupp.add_apply]
    change _ = -Parity.koszulSign K (p x.1 + p x.2) (ρ.par j) * ρ.act x i j + _
    split_ifs with h
    · -- the diagonal matrix units are even
      rw [h, Parity.add_self, Parity.koszulSign_even_left, Finsupp.single_apply, Finsupp.single_apply]
      by_cases e : i = j
      · rw [ite_eq_left e, ite_eq_left e.symm]; push_cast; ring
      · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]; ring
    · simp
  · change -(ρ.wt j i + t * _) = -ρ.wt j i + -t * _
    ring

/-- A homomorphism from `ρ` to `σ` is a homomorphism from `ρ ⊗ (t · str)` to `σ ⊗ (t · str)`. -/
theorem IsHom.addStr {f : (J →₀ K) →ₗ[K] (J' →₀ K)} (hf : ρ.IsHom σ f) (t : ℤ) :
    (ρ.addStr t).IsHom (σ.addStr t) f where
  map_op x v := by rw [addStr_op, addStr_op, map_add, map_smul, hf.map_op]
  map_sign := hf.map_sign

/-- The multiple of the supertrace can be added to the first or to the second factor of a tensor product. -/
theorem addStr_tensor (t : ℤ) : ((ρ.addStr t).tensor σ).IsHom (ρ.tensor (σ.addStr t)) LinearMap.id where
  map_op x v := by
    refine LinearMap.congr_fun (linearMap_ext_pair (f := ((ρ.addStr t).tensor σ).op x)
      (g := (ρ.tensor (σ.addStr t)).op x) fun u v => ?_) v
    rw [tensor_op, tensor_op, addStr_op, addStr_op, addStr_signOp, pair_add_left, pair_add_right, pair_smul_left,
      pair_smul_right, strace]
    split_ifs with h
    · -- the diagonal matrix units are even
      rw [h, Parity.add_self, signOp_even]
      abel
    · rw [mul_zero, zero_smul, zero_smul]
      abel
  map_sign v := rfl

/-! ### Irreducibility -/

/-- The representation `ρ ⊗ (t · str)` has the same invariant subspaces as `ρ`. -/
theorem isInvariant_addStr {t : ℤ} {S : Submodule K (J →₀ K)} : (ρ.addStr t).IsInvariant S ↔ ρ.IsInvariant S := by
  refine forall_congr' fun x => forall₂_congr fun v hv => ?_
  rw [addStr_op]
  exact Submodule.add_mem_iff_left _ (S.smul_mem _ hv)

/-- **The representation `ρ ⊗ (t · str)` is irreducible if and only if `ρ` is irreducible.** -/
theorem isIrreducible_addStr {t : ℤ} : (ρ.addStr t).IsIrreducible ↔ ρ.IsIrreducible :=
  and_congr Iff.rfl (forall_congr' fun _ => imp_congr isInvariant_addStr Iff.rfl)

/-- **For an irreducible representation `μ` with a finite basis the Casimir operator of `μ ⊗ (t · str)` is an integer.**
-/
theorem IsIrreducible.exists_casimir_addStr {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I]
    [DecidableEq I] {p : I → Parity} {J : Type*} [Finite J] {μ : GlRep K p J} (hμ : μ.IsIrreducible) (t : ℤ) :
    ∃ c : ℤ, ∀ v, (μ.addStr t).casimir v = (c : K) • v := (isIrreducible_addStr.mpr hμ).exists_casimir

end W1Infinity.BRST.GlRep
