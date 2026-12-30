module

public import VertexAlgebraTools.GeneralLinear.Definition
public import VertexAlgebraTools.Algebra.LocallyFiniteOperators
public import Mathlib.Algebra.CharP.Algebra

import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Currents of `𝔤𝔩(M|L)` at irrational level

Let `A` be a vertex superalgebra with currents of `𝔤𝔩(M|L)`. The action is integrable (`Integrable`) if `A` is the
union of an increasing sequence of finite dimensional subspaces that are stable under the zero modes and under the
Sugawara operator `L` and are lowered by the positive modes, and if the matrix units `E_ii` are diagonalizable with
integral eigenvalues. Let the level `Ψ` be irrational. Then:

* `locally_finite`: every vector is killed by a nonzero polynomial in `L`.
* `no_singular'`: a vector `v` that is annihilated by all positive modes of the currents and satisfies
  `2Lv = (m + c₀/Ψ)v` with integers `m ≠ 0` and `c₀` vanishes. The case `c₀ = 0` is `no_singular`. In `V^Ψ(𝔤𝔩(M|L))` the
  operator `L` is the conformal weight, so every singular vector is a multiple of the vacuum. In a Weyl module, which is
  induced from a representation on which the Casimir operator is the integer `c₀`, the operator `2L` is `c₀/Ψ` plus
  twice the degree. So the singular vectors are those of the degree zero.
* `no_negative'`: the operator `2L` has none of the eigenvalues `-(m + c₀/Ψ)` with integers `m ≥ 1` and `c₀`. The case
  `c₀ = 0` is `no_negative`: the operator `L` has none of the eigenvalues `-1/2, -1, -3/2, …`.

*Proof.* On vectors that are annihilated by the positive modes, `2ΨL` is the Casimir operator
`C = ∑ (-1)^{|j|} E_ij E_ji` of the zero modes (`L_primary`). The vectors in question form a nonzero subspace that is
stable under the zero modes, and one can restrict to a finite dimensional one. Fix an order of the indices. The
subspace contains a highest weight vector with integral weights (`exists_highest`). On a highest weight vector `C`
acts by an integer `c` (`casimir_int`, `exists_casimir_eigen`). So the subspace contains an eigenvector of `L` with the
eigenvalue `c/(2Ψ)` (`Integrable.exists_sugawara_eigen`). It follows that `c = mΨ + c₀`, and `Ψ` would be rational. For
the last statement let `2Lv = -(m + c₀/Ψ)v` with `m ≥ 1`. The positive modes lower the eigenvalue of `L` by integers, so
by induction along the sequence of subspaces they annihilate `v`, and `no_singular'` applies.

Complete reducibility of the representations is not used. For `M, L > 0` it does not hold.

*Sources.* For simple Lie algebras this argument is in T. Creutzig and A. R. Linshaw, arXiv:1407.8512, Lemma 6.6, and
for Lie superalgebras in T. Creutzig, V. Kovalchuk, A. R. Linshaw, A. Song and U. R. Suh,
arXiv:2604.20750, Proposition B.4 and Lemma C.4.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.GeneralLinear

open VertexSuperAlgebra
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {𝕜 : Type*} [Field 𝕜] [Algebra ℚ 𝕜] {p : ι → Parity}
  {A : Type*} [AddCommGroup A] [Module 𝕜 A] [VertexSuperAlgebra 𝕜 A] {κ : InvariantForm (gl 𝕜 p)}
    (X : AffineCurrents κ A)

/-! ### Zero modes and weights -/

/-- The zero mode of the current of a matrix unit. -/
def matrixUnitZeroMode (a : ι × ι) : Module.End 𝕜 A := prod (𝕜 := 𝕜) 0 (X.X a)

/-- The vectors of the weight `l`: for every index `i` the zero mode of `E_ii` acts by the integer `l i`. -/
def wtSpace (l : ι → ℤ) : Submodule 𝕜 A :=
    ⨅ i, LinearMap.ker (matrixUnitZeroMode X (i, i) - ((l i : ℤ) : 𝕜) • LinearMap.id)

/-- The vectors of the weight `l`. -/
theorem mem_wtSpace {l : ι → ℤ} {x : A} : x ∈ wtSpace X l ↔ ∀ i, matrixUnitZeroMode X (i, i) x = ((l i : ℤ) : 𝕜) • x :=
    by
  simp [wtSpace, Submodule.mem_iInf, sub_eq_zero]

/-- **Integrable actions of the currents**, with respect to an operator `L`, for example the Sugawara operator. The
vertex superalgebra is the union of an increasing sequence of finite dimensional subspaces `F w` that are stable under
the zero modes and under `L`, the positive modes map `F (w + 1)` to `F w` and annihilate `F 0`, and the weights are
integral. For a graded algebra with finite dimensional weight spaces one takes the sums of the first weight spaces
(`Graded.integrable`).

This is a condition on the zero modes and the positive modes only, that is, on the action of `𝔤[t]`. It is not the
notion of an integrable module of an affine Lie algebra, which restricts the levels. -/
structure Integrable (L : Module.End 𝕜 A) where
  /-- The increasing sequence of subspaces. -/
  F : ℕ → Submodule 𝕜 A
  /-- The sequence is increasing. -/
  mono : Monotone F
  /-- The subspaces are finite dimensional. -/
  fin : ∀ w, FiniteDimensional 𝕜 (F w)
  /-- The union of the subspaces is the whole algebra. -/
  exh : ⨆ w, F w = ⊤
  /-- The zero modes of the currents preserve the subspaces. -/
  zero : ∀ a w, ∀ x ∈ F w, prod (𝕜 := 𝕜) 0 (X.X a) x ∈ F w
  /-- The positive modes annihilate the first subspace. -/
  pos_zero : ∀ a (n : ℕ), ∀ x ∈ F 0, prod (𝕜 := 𝕜) ((n : ℤ) + 1) (X.X a) x = 0
  /-- The positive modes map every other subspace to the preceding one. -/
  pos : ∀ a (n w : ℕ), ∀ x ∈ F (w + 1), prod (𝕜 := 𝕜) ((n : ℤ) + 1) (X.X a) x ∈ F w
  /-- The operator `L` preserves the subspaces. -/
  L_mem : ∀ w, ∀ x ∈ F w, L x ∈ F w
  /-- The zero modes of the currents `E_ii` are diagonalizable with integral eigenvalues. -/
  wt : ⨆ l, wtSpace X l = ⊤

variable {X} in
/-- Every vector belongs to one of the subspaces of an integrable action. -/
theorem Integrable.exists_mem {L : Module.End 𝕜 A} (h : Integrable X L) (v : A) : ∃ w, v ∈ h.F w :=
  (Submodule.mem_iSup_of_directed _ h.mono.directed_le).mp (h.exh ▸ Submodule.mem_top)

/-- **The commutation relations of the zero modes** are those of the matrix units: the supercommutator is
`[E_ij, E_kl] = δ_jk E_il - (-1)^{(|i|+|j|)(|k|+|l|)} δ_il E_kj`. -/
theorem z_z (a b : ι × ι) (x : A) : matrixUnitZeroMode X a (matrixUnitZeroMode X b x) = glSign 𝕜 p a b •
    matrixUnitZeroMode X b (matrixUnitZeroMode X a x) +
    ((if a.2 = b.1 then matrixUnitZeroMode X (a.1, b.2) x else 0) - glSign 𝕜 p a b • if b.2 =
      a.1 then matrixUnitZeroMode X (b.1, a.2) x else 0) := by
  have h := comm_two (X.par a) (X.par b) (X.high a b) 0 0 x
  rw [X.zero, Int.cast_zero, zero_smul, add_zero, add_zero, prod_sum_left] at h
  refine h.trans (congrArg₂ (· + ·) rfl ?_)
  simp only [map_smul, LinearMap.smul_apply]
  exact sum_bracket 𝕜 p a b fun l => matrixUnitZeroMode X l x

/-- The zero mode of `E_rs` maps vectors of the weight `l` to vectors of the weight `l + ε_r - ε_s`. -/
private theorem z_mem_wt {l : ι → ℤ} {x : A} (hx : x ∈ wtSpace X l) (r s : ι) :
    matrixUnitZeroMode X (r, s) x ∈ wtSpace X fun i => l i + (if i = r then 1 else 0) - if i = s then 1 else 0 := by
  rw [mem_wtSpace] at hx ⊢
  intro i
  rw [z_z, glSign_of_eq p rfl, one_smul, one_smul, hx, map_smul]
  by_cases h1 : i = r <;> by_cases h2 : i = s
  · subst h1; subst h2; simp
  · subst h1
    simp only [ite_true, Ne.symm h2, h2, ite_false, sub_zero]
    push_cast; module
  · subst h2
    simp only [h1, ite_false, ite_true, zero_sub, add_zero]
    push_cast; module
  · simp only [h1, Ne.symm h2, h2, ite_false, sub_zero, add_zero]

variable {X} in
/-- The zero modes of the currents map singular vectors to singular vectors. -/
theorem _root_.VertexAlgebraTools.zero_singular (a : ι × ι) {x : A}
    (hx : ∀ b (n : ℕ), prod (𝕜 := 𝕜) ((n : ℤ) + 1) (X.X b) x = 0) (b : ι × ι) (n : ℕ) :
    prod (𝕜 := 𝕜) ((n : ℤ) + 1) (X.X b) (prod (𝕜 := 𝕜) 0 (X.X a) x) = 0 := by
  have h1 := comm_two (X.par b) (X.par a) (X.high b a) ((n : ℤ) + 1) 0 x
  rw [hx, map_zero, smul_zero, zero_add, X.zero, X.one, prod_sum_left, map_smul, LinearMap.smul_apply,
    vac_prod_ne _ _ (by omega), smul_zero, smul_zero, add_zero] at h1
  refine h1.trans (Finset.sum_eq_zero fun l _ => ?_)
  rw [map_smul, LinearMap.smul_apply, add_zero, hx, smul_zero]

/-! ### Highest weight vectors -/

/-- **A highest weight vector.** Let the space `A` be the sum of the weight spaces for integral weights, and let `P` be
a nonzero finite dimensional subspace that is stable under the zero modes. Then `P` contains a weight vector `x ≠ 0`
that is annihilated by the zero modes of `E_rs` with `ht s < ht r`, for a given function `ht` on the indices with
integral values. -/
theorem exists_highest (hwt : ⨆ l, wtSpace X l = ⊤) {P : Submodule 𝕜 A} [FiniteDimensional 𝕜 P] (hP0 : P ≠ ⊥)
    (hP : ∀ a, ∀ x ∈ P, matrixUnitZeroMode X a x ∈ P) (ht : ι → ℤ) :
    ∃ x ∈ P, x ≠ 0 ∧ (∃ l, x ∈ wtSpace X l) ∧ ∀ r s, ht s < ht r → matrixUnitZeroMode X (r, s) x = 0 := by
  have : CharZero 𝕜 := algebraRat.charZero 𝕜
  -- the operator `H = ∑ ht(i) E_ii` acts on vectors of the weight `l` by the integer `h l`
  let H : Module.End 𝕜 A := ∑ i, ((ht i : ℤ) : 𝕜) • matrixUnitZeroMode X (i, i)
  have hHP : ∀ x ∈ P, H x ∈ P := fun x hx => by
    simp only [H, LinearMap.sum_apply, LinearMap.smul_apply]
    exact P.sum_mem fun i _ => P.smul_mem _ (hP _ x hx)
  let h : (ι → ℤ) → ℤ := fun l => ∑ i, ht i * l i
  have hH : ∀ l, ∀ x ∈ wtSpace X l, H x = ((h l : ℤ) : 𝕜) • x := fun l x hx => by
    simp only [H, h, LinearMap.sum_apply, LinearMap.smul_apply, (mem_wtSpace X).mp hx, smul_smul, ← Finset.sum_smul]
    push_cast; rfl
  -- the set of the numbers `h l` for the weights of `P` is finite and not empty; take the largest one
  let S : Set ℤ := {n | ∃ l, h l = n ∧ ∃ x ∈ P, x ≠ 0 ∧ x ∈ wtSpace X l}
  have hSfin : S.Finite := by
    have hf := Module.End.finite_hasEigenvalue (H.restrict hHP)
    refine Set.Finite.of_finite_image (f := fun n : ℤ => (n : 𝕜)) (hf.subset ?_) Int.cast_injective.injOn
    rintro _ ⟨n, ⟨l, rfl, x, hx, hx0, hxl⟩, rfl⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := ⟨x, hx⟩) ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
    · exact Subtype.ext (hH l x hxl)
    · exact fun h => hx0 (congrArg Subtype.val h)
  have hSne : S.Nonempty := by
    by_contra hS
    refine hP0
      (eq_bot_iff.mpr
        ((le_iSup_inf (D := fun i => matrixUnitZeroMode X (i, i)) (μ := fun (l : ι → ℤ) i => ((l i : ℤ) : 𝕜))
      (fun l l' h => funext fun i => Int.cast_injective (congrFun h i)) (fun l x hx => (mem_wtSpace X).mp hx) hwt
      fun i => hP (i, i)).trans (iSup_le fun l x hx => ?_)))
    by_contra h0
    exact hS ⟨h l, l, rfl, x, hx.1, h0, hx.2⟩
  obtain ⟨n, ⟨l, hl, x, hx, hx0, hxl⟩, hmax⟩ := hSfin.exists_maximal hSne
  refine ⟨x, hx, hx0, ⟨l, hxl⟩, fun r s hrs => ?_⟩
  by_contra h0
  have h2 : h (fun i => l i + (if i = r then 1 else 0) - if i = s then 1 else 0) = n + (ht r - ht s) := by
    rw [← hl]
    simp only [h, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have h3 := hmax ⟨_, rfl, matrixUnitZeroMode X (r, s) x, hP _ x hx, h0, z_mem_wt X hxl r s⟩ (by rw [h2]; omega)
  rw [h2] at h3
  omega

/-- **On a highest weight vector the Casimir operator acts by an integer.** Let `x` be a vector of the integral weight
`l`, and let the zero modes of `E_rs` with `ht s < ht r` annihilate `x`. Here `ht` is an injective function on the
indices with integral values, so it defines an order of the indices. Then `∑ (-1)^{|j|} E_ij E_ji x = c x` with an
integer `c`. -/
theorem casimir_int {ht : ι → ℤ} (hinj : Function.Injective ht) {x : A} {l : ι → ℤ} (hx : x ∈ wtSpace X l)
    (hhw : ∀ r s, ht s < ht r → matrixUnitZeroMode X (r, s) x = 0) :
    ∃ c : ℤ, ∑ i, ∑ j, sgn 𝕜 (p j) • matrixUnitZeroMode X (i, j) (matrixUnitZeroMode X (j, i) x) = (c : 𝕜) • x := by
  have hmem : ∑ i, ∑ j, sgn 𝕜 (p j) • matrixUnitZeroMode X (i, j) (matrixUnitZeroMode X (j, i) x) ∈
    AddSubgroup.zmultiples x := by
    refine AddSubgroup.sum_mem _ fun i _ => AddSubgroup.sum_mem _ fun j _ => ?_
    have hz : ∀ c : ℤ, (c : 𝕜) • x ∈ AddSubgroup.zmultiples x := fun c =>
      ⟨c, by rw [Int.cast_smul_eq_zsmul]⟩
    have hσ : ∀ (q r : Parity) (y : A), y ∈ AddSubgroup.zmultiples x →
        Parity.koszulSign 𝕜 q r • y ∈ AddSubgroup.zmultiples x := fun q r y hy => by
      cases q <;> cases r <;> simpa using hy
    refine hσ _ _ _ ?_
    rcases lt_trichotomy (ht i) (ht j) with h | h | h
    · rw [hhw j i h, map_zero]; exact AddSubgroup.zero_mem _
    · obtain rfl := hinj h
      rw [(mem_wtSpace X).mp hx, map_smul, (mem_wtSpace X).mp hx, smul_smul]
      exact_mod_cast hz (l i * l i)
    · rw [z_z, hhw i j h, map_zero, smul_zero, zero_add, ite_eq_left rfl, ite_eq_left rfl, (mem_wtSpace X).mp hx,
        (mem_wtSpace X).mp hx]
      exact AddSubgroup.sub_mem _ (hz _) (hσ _ _ _ (hz _))
  obtain ⟨c, hc⟩ := hmem
  exact ⟨c, by rw [← hc, Int.cast_smul_eq_zsmul]⟩

/-- **An eigenvector of the Casimir operator.** Let the space `A` be the sum of the weight spaces for integral weights,
and let `P` be a nonzero finite dimensional subspace that is stable under the zero modes. Then `P` contains a weight
vector `x ≠ 0` with `∑ (-1)^{|j|} E_ij E_ji x = c x` for an integer `c`. -/
theorem exists_casimir_eigen (hwt : ⨆ l, wtSpace X l = ⊤) {P : Submodule 𝕜 A} [FiniteDimensional 𝕜 P] (hP0 : P ≠ ⊥)
    (hP : ∀ a, ∀ x ∈ P, matrixUnitZeroMode X a x ∈ P) : ∃ x ∈ P, x ≠ 0 ∧ (∃ l, x ∈ wtSpace X l) ∧
      ∃ c : ℤ, ∑ i, ∑ j, sgn 𝕜 (p j) • matrixUnitZeroMode X (i, j) (matrixUnitZeroMode X (j, i) x) = (c : 𝕜) • x := by
  obtain ⟨ht, hinj⟩ : ∃ ht : ι → ℤ, Function.Injective ht :=
    ⟨fun i => ((Fintype.equivFin ι i : ℕ) : ℤ),
      Nat.cast_injective.comp (Fin.val_injective.comp (Fintype.equivFin ι).injective)⟩
  obtain ⟨x, hx, hx0, ⟨l, hl⟩, hhw⟩ := exists_highest X hwt hP0 hP ht
  exact ⟨x, hx, hx0, ⟨l, hl⟩, casimir_int X hinj hl hhw⟩

/-- On vectors that are annihilated by the positive modes the Sugawara operator is the Casimir operator of the zero
modes. -/
theorem L_primary {κ' : InvariantForm (gl 𝕜 p)} (Y : InverseForm κ') {x : A}
    (hx : ∀ a (n : ℕ), prod (𝕜 := 𝕜) ((n : ℤ) + 1) (X.X a) x = 0) :
    X.L Y x = ∑ a, ∑ c, Y.Y a c • matrixUnitZeroMode X a (matrixUnitZeroMode X c x) := by
  have h : ∀ a c, prod (𝕜 := 𝕜) 1 (prod (𝕜 := 𝕜) (-1) (X.X a) (X.X c)) x = glSign 𝕜 p a c •
    matrixUnitZeroMode X c (matrixUnitZeroMode X a x) := by
    intro a c
    rw [borcherds_normal_order (𝕜 := 𝕜) _ 1 (X.par a) (X.par c), finiteSum_eq_single 0]
    · have h1 := hx c 0
      rw [Nat.cast_zero, zero_add] at h1
      rw [Nat.cast_zero, add_zero, h1, map_zero, zero_add, sub_self, sub_zero]; rfl
    · intro j hj
      rw [show (1 : ℤ) + j = (j : ℤ) + 1 by ring, hx c j, map_zero, zero_add,
        show (j : ℤ) = ((j - 1 : ℕ) : ℤ) + 1 by omega, hx a (j - 1), map_zero, smul_zero]
  simp only [AffineCurrents.L, AffineCurrents.Ω, prod_sum_left, map_smul, LinearMap.smul_apply, h, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  rw [Y.symm a c]
  congr 1
  rw [show (gl 𝕜 p).ε a c = glSign 𝕜 p c a from (gl 𝕜 p).ε_comm a c]; ring

variable {X} in
/-- **An eigenvector of the Sugawara operator.** Let the action of the currents be integrable, and let `S ≠ 0` be a
subspace that is stable under the zero modes and is annihilated by the positive modes. Then `S` contains a vector
`x ≠ 0` with `Lx = c/(2Ψ) x` for an integer `c`. Here `L` is the Sugawara operator for the inverse of the form
`2Ψ str(xy)`. -/
theorem Integrable.exists_sugawara_eigen {L : Module.End 𝕜 A} (h : Integrable X L) {S : Submodule 𝕜 A} (hS0 : S ≠ ⊥)
    (hz : ∀ a, ∀ x ∈ S, matrixUnitZeroMode X a x ∈ S) (hp : ∀ a (n : ℕ), ∀ x ∈ S,
      prod (𝕜 := 𝕜) ((n : ℤ) + 1) (X.X a) x = 0) {Ψ : 𝕜}
    (h2 : (2 * Ψ)⁻¹ * (2 * Ψ) = 1) :
    ∃ x ∈ S, x ≠ 0 ∧ ∃ c : ℤ, X.L (glInverse 𝕜 p h2) x = ((2 * Ψ)⁻¹ * c) • x := by
  obtain ⟨v, hv, hv0⟩ := S.ne_bot_iff.mp hS0
  obtain ⟨w, hw⟩ := h.exists_mem v
  have := h.fin w
  -- an eigenvector of the Casimir operator in a finite dimensional subspace
  obtain ⟨x, hx, hx0, -, c, hc⟩ := exists_casimir_eigen X h.wt (P := S ⊓ h.F w)
    ((Submodule.ne_bot_iff _).mpr ⟨v, ⟨hv, hw⟩, hv0⟩) fun a x hx => ⟨hz a x hx.1, h.zero a w x hx.2⟩
  refine ⟨x, hx.1, hx0, c, ?_⟩
  rw [L_primary X _ fun a n => hp a n x hx.1, mul_smul, ← hc]
  exact GlRep.sum_strForm (p := p) (2 * Ψ)⁻¹ fun a b => matrixUnitZeroMode X a (matrixUnitZeroMode X b x)

/-! ### Irrational level -/

section Irrational

/-- The Sugawara operator of an integrable action is locally finite: every vector is killed by a nonzero polynomial in
it. One can choose a polynomial whose zeros are eigenvalues of the operator. -/
theorem locally_finite {L : Module.End 𝕜 A} (h : Integrable X L) (v : A) : ∃ q : Polynomial 𝕜, q ≠ 0 ∧
    Polynomial.aeval L q v = 0 ∧ ∀ c, q.IsRoot c → ∃ u, u ≠ 0 ∧ L u = c • u := by
  obtain ⟨w, hw⟩ := h.exists_mem v
  have : FiniteDimensional 𝕜 (h.F w) := h.fin w
  let J : Module.End 𝕜 (h.F w) := L.restrict (h.L_mem w)
  refine ⟨minpoly 𝕜 J, minpoly.ne_zero (Algebra.IsIntegral.isIntegral J), ?_, fun c hc => ?_⟩
  · have h1 := aeval_intertwine (E := L) (J := J) (i := (h.F w).subtype) (fun _ => rfl) (minpoly 𝕜 J) ⟨v, hw⟩
    rw [minpoly.aeval, LinearMap.zero_apply, map_zero] at h1
    exact h1
  · obtain ⟨u, hu⟩ := (Module.End.hasEigenvalue_of_isRoot hc).exists_hasEigenvector
    exact ⟨u.1, fun h0 => hu.2 (Subtype.ext h0), congrArg Subtype.val hu.apply_eq_smul⟩

variable {Ψ : 𝕜} (hΨ : ∀ q : ℚ, algebraMap ℚ 𝕜 q ≠ Ψ)
include hΨ

/-- An irrational level is not zero, so `2Ψ` is invertible. -/
theorem two_mul_ne : (2 * Ψ)⁻¹ * (2 * Ψ) = 1 := by
  have : CharZero 𝕜 := algebraRat.charZero 𝕜
  exact inv_mul_cancel₀ (mul_ne_zero two_ne_zero fun h => hΨ 0 (by rw [map_zero, h]))

variable (h : Integrable X (X.L (glInverse 𝕜 p (two_mul_ne hΨ))))
  (hs : IsSugawaraForm κ (glForm 𝕜 p (2 * Ψ) 0))
include h hs

/-- **Singular vectors at irrational level.** Let `v` be annihilated by all positive modes of the currents, and let
`2Lv = (m + c₀/Ψ)v` for the Sugawara operator `L` and integers `m`, `c₀`. If `m ≠ 0`, then `v = 0`. -/
theorem no_singular' (m c₀ : ℤ) (hm : m ≠ 0) (v : A)
    (hv0 : ∀ a (n : ℕ), prod (𝕜 := 𝕜) ((n : ℤ) + 1) (X.X a) v = 0)
    (hv : (2 : 𝕜) • X.L (glInverse 𝕜 p (two_mul_ne hΨ)) v = ((m : 𝕜) + (c₀ : 𝕜) * Ψ⁻¹) • v) : v = 0 := by
  have : CharZero 𝕜 := algebraRat.charZero 𝕜
  set Y := glInverse 𝕜 p (two_mul_ne hΨ) with hY
  set μ : 𝕜 := (m : 𝕜) + (c₀ : 𝕜) * Ψ⁻¹ with hμ
  -- the space `S` of the vectors that have the two properties
  let S : Submodule 𝕜 A := (⨅ (a : ι × ι) (n : ℕ), LinearMap.ker (prod (𝕜 := 𝕜) ((n : ℤ) + 1) (X.X a))) ⊓
    LinearMap.ker ((2 : 𝕜) • X.L Y - μ • LinearMap.id)
  have hS : ∀ x, x ∈ S ↔ (∀ a (n : ℕ), prod (𝕜 := 𝕜) ((n : ℤ) + 1) (X.X a) x = 0) ∧ (2 : 𝕜) • X.L Y x = μ • x :=
    fun x => by simp [S, Submodule.mem_inf, Submodule.mem_iInf, sub_eq_zero]
  by_contra hne
  -- it is stable under the zero modes, so it contains an eigenvector of `L` with the eigenvalue `c/(2Ψ)`
  obtain ⟨x, hx, hx0, c, hL⟩ := h.exists_sugawara_eigen (S.ne_bot_iff.mpr ⟨v, (hS v).mpr ⟨hv0, hv⟩, hne⟩)
    (fun a x hx => by
      rw [hS] at hx ⊢
      refine ⟨zero_singular a hx.1, ?_⟩
      have h1 := X.L_X Y hs a 0 x
      rw [Int.cast_zero, zero_smul, sub_zero] at h1
      exact (congrArg _ h1).trans (by rw [← map_smul, hx.2, map_smul]; rfl))
    (fun a n x hx => ((hS x).mp hx).1 a n) (two_mul_ne hΨ)
  -- hence `c = mΨ + c₀`
  have h2 := ((hS x).mp hx).2
  rw [hL, smul_smul, ← sub_eq_zero, ← sub_smul] at h2
  have h3 := (smul_eq_zero.mp h2).resolve_right hx0
  have hΨ0 : Ψ ≠ 0 := fun h => hΨ 0 (by rw [map_zero, h])
  have hm0 : (m : 𝕜) ≠ 0 := Int.cast_ne_zero.mpr hm
  refine hΨ (((c - c₀ : ℤ) : ℚ) / m) ?_
  rw [map_div₀, map_intCast, map_intCast, div_eq_iff hm0]
  rw [hμ] at h3
  field_simp at h3
  push_cast
  linear_combination h3

/-- **There are no singular vectors at irrational level.** A vector `v` vanishes if it is annihilated by all positive
modes of the currents and if `2Lv = mv` for the Sugawara operator `L` and an integer `m ≠ 0`. -/
theorem no_singular (m : ℤ) (hm : m ≠ 0) (v : A) (hv0 : ∀ a (n : ℕ), prod (𝕜 := 𝕜) ((n : ℤ) + 1) (X.X a) v = 0)
    (hv : (2 : 𝕜) • X.L (glInverse 𝕜 p (two_mul_ne hΨ)) v = (m : 𝕜) • v) : v = 0 :=
  no_singular' X hΨ h hs m 0 hm v hv0 (by rw [hv, Int.cast_zero, zero_mul, add_zero])

/-- **At irrational level the operator `2L`, where `L` is the Sugawara operator, has none of the eigenvalues
`-(m + c₀/Ψ)` with integers `m ≥ 1` and `c₀`.** -/
theorem no_negative' (c₀ : ℤ) (m : ℕ) (hm : 1 ≤ m) (v : A)
    (hv : (2 : 𝕜) • X.L (glInverse 𝕜 p (two_mul_ne hΨ)) v + ((m : 𝕜) + (c₀ : 𝕜) * Ψ⁻¹) • v = 0) : v = 0 := by
  have key : ∀ (m : ℕ), 1 ≤ m → ∀ v, (∀ a (n : ℕ), prod (𝕜 := 𝕜) ((n : ℤ) + 1) (X.X a) v = 0) →
      (2 : 𝕜) • X.L (glInverse 𝕜 p (two_mul_ne hΨ)) v + ((m : 𝕜) + (c₀ : 𝕜) * Ψ⁻¹) • v = 0 → v = 0 :=
    fun m hm v h0 hv => no_singular' X hΨ h hs (-(m : ℤ)) (-c₀) (by omega) v h0
      (by rw [eq_neg_of_add_eq_zero_left hv]; push_cast; module)
  -- the positive modes annihilate `v`, by induction along the sequence of subspaces
  have hall : ∀ w m : ℕ, 1 ≤ m → ∀ v ∈ h.F w,
      (2 : 𝕜) • X.L (glInverse 𝕜 p (two_mul_ne hΨ)) v + ((m : 𝕜) + (c₀ : 𝕜) * Ψ⁻¹) • v = 0 → v = 0 := by
    intro w
    induction w with
    | zero => exact fun m hm v hv => key m hm v fun a n => h.pos_zero a n v hv
    | succ w ih =>
      refine fun m hm v hv hLv => key m hm v (fun a n => ?_) hLv
      refine ih (m + 2 * (n + 1)) (by omega) _ (h.pos a n w v hv) ?_
      rw [X.L_X _ hs a ((n : ℤ) + 1) v]
      have h1 := congrArg (prod (𝕜 := 𝕜) ((n : ℤ) + 1) (X.X a)) hLv
      rw [map_add, map_smul, map_smul, map_zero] at h1
      rw [← h1]; push_cast; module
  obtain ⟨w, hw⟩ := h.exists_mem v
  exact hall w m hm v hw hv

/-- **At irrational level the Sugawara operator has none of the eigenvalues `-m/2`, `m ≥ 1`.** -/
theorem no_negative (m : ℕ) (hm : 1 ≤ m) (v : A)
    (hv : (2 : 𝕜) • X.L (glInverse 𝕜 p (two_mul_ne hΨ)) v + (m : 𝕜) • v = 0) : v = 0 :=
  no_negative' X hΨ h hs 0 m hm v (by rw [Int.cast_zero, zero_mul, add_zero, hv])

end Irrational

end VertexAlgebraTools.GeneralLinear
