module

public import W1Infinity.BRST.LineOperators.Columns.ColumnEnergy
public import W1Infinity.BRST.LineOperators.Columns.PlainCharge

import W1Infinity.BRST.Representations.GlHighest
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Closed vectors generate the Weyl module of `𝔭`

Let `ρ` be an irreducible representation of `𝔤𝔩(M+n|L)` with a finite weight basis, and let `Ψ` be irrational. The
Drinfeld–Sokolov reduction of the Weyl module `V^Ψ_ρ` is the space `closedWeyl q Ψ ρ` of the closed vectors in the Weyl
module of the affine algebra of `𝔭`, the subalgebra of the matrix units of degree `≤ 0`.

* `weyl_le_of_mem_closedWeyl`: **every closed vector `v ≠ 0` generates the Weyl module of `𝔭`**: a subspace that is
  stable under the modes of all hatted currents `Ê_x`, `x ∈ 𝔭`, and contains `v` contains the Weyl module.
* `weyl_le_of_mem_of_raising`: the same statement for every vector `v ≠ 0` of the Weyl module that satisfies two
  equations. For closed vectors these are the equations in part (i) of the proof. The general form also applies to the
  closed vectors for the reduction with a spectral flow (`SpectralFlow/Columns/FlowMiura`).
* `eq_zero_of_map_closedWeyl`: **a homomorphism from the affine algebra of `𝔭` with letters to a vertex superalgebra
  that does not annihilate all letters is injective on the closed vectors.** This applies to the Miura map, which is the
  projection of `𝔭` to its columns, and to projections to groups of columns. See also S. Nakatsuka, arXiv:2005.10472.
* `exists_lowest_ne_zero`: **a closed vector `v ≠ 0` has a nonzero component of the lowest degree.** Here the degree of
  `Ê_rs` is `col r - col s`, the negative of the degree of `E_rs`. The degree of a letter is `∑_r col(r) wt(r)`, where
  `wt` is its weight, and the lowest degree is the smallest degree of the letters. The Miura map is the projection to
  this degree. So this is another form of the statement that the Miura map is injective on the closed vectors.

*Proof.* Let `D` be the zero mode of `∑_r col(r) Ê_rr`. Its eigenvalues are integers, and a stable subspace `S`
contains with `v` its components. Let `x` be the component of `v` with the lowest eigenvalue `k`.

(i) Let `c` be the Casimir number of `ρ`. The conformal vector of the reduction acts on the closed vectors by their
weights. With the explicit formula for this vector this says (`two_columnL_closedWeyl`)

    A v = (c/Ψ - 2) v + (2/Ψ) ∑_i (Ê_{i+1,i})₍₁₎ v,      A = 2L + (1/Ψ) ∑_r s_r Ê_rr₍₀₎ - E.

Here `L` is the Sugawara operator of the currents of the columns (`columnL`), the `s_r` are integers that depend only on
the column of `r`, and `E` is the energy that counts the modes (`loopWeight`), with the value `2` on the letters. The
operator `A` preserves the eigenvalues of `D`, and the modes of `Ê_{i+1,i}` raise them by one. So `Ax = (c/Ψ - 2)x`. In
the same way `Q₀x = 0`, where `Q₀` is the BRST operator without the character. The rest of the proof uses only these two
equations for `x`.

(ii) Both operators commute with the modes of the currents of the columns, up to signs. So the two equations hold on the
space of all vectors that one obtains from `x` with these modes. Among them there is a weight vector `z ≠ 0` that is
annihilated by the positive modes, with `2ΨLz = az` for an integer `a`. Then `Ez = (2 + a'/Ψ)z` with an integer `a'`.
Since `E` has integral eigenvalues and `Ψ` is irrational, `a' = 0`. So `z` has the energy `2`, that is, it is a
combination of letters, an element of `ρ`.

(iii) The equation `Q₀z = 0` says that `E_a z = 0` for all `a ∈ 𝔪`. Because `ρ` is irreducible, it is generated from `z`
by the operators of `𝔭`. So `S` contains all letters, and it contains the Weyl module.

`eq_zero_of_map_closedWeyl` follows with the kernel of the homomorphism as `S`, and `exists_lowest_ne_zero` with the sum
of the eigenspaces of `D` for all eigenvalues that are larger than the smallest degree of the letters.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open Module.End (eigenspace mem_eigenspace_iff)

/-! ### Lowest components -/

section Lowest

variable {K V V' : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

/-- A vector `v ≠ 0` in the sum of the subspaces `P i`, `i ∈ ℤ`, is the sum of a vector `x ≠ 0` in one of the subspaces
`P k` and of a vector in the sum of the subspaces `P i` with `i > k`. -/
private theorem exists_lowest_component {P : ℤ → Submodule K V} {v : V} (hv : v ∈ ⨆ i, P i) (h0 : v ≠ 0) :
    ∃ k, ∃ x ∈ P k, x ≠ 0 ∧ ∃ u ∈ ⨆ (i : ℤ) (_ : k < i), P i, v = x + u := by
  classical
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp P v).mp hv
  have hne : f.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    exact fun h => h0 (by rw [Finsupp.support_eq_empty.mp h, Finsupp.sum_zero_index])
  refine ⟨f.support.min' hne, f (f.support.min' hne), hf _, Finsupp.mem_support_iff.mp (Finset.min'_mem _ _),
    ∑ i ∈ f.support.erase (f.support.min' hne), f i, sum_mem fun i hi => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hi
    exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem (lt_of_le_of_ne (Finset.min'_le _ i h2) h1.symm)
      (hf i))
  · exact (Finset.add_sum_erase _ _ (Finset.min'_mem _ hne)).symm

/-- **Lowest components of an equation.** Let the linear map `A` map `P i` to `P' i`, and `B` map `P i` to `P' (i + 1)`,
where the sum of the subspaces `P' i` is direct. If `(A + B)(x + u) = 0` with `x ∈ P k` and `u` in the sum of the
subspaces `P i`, `i > k`, then `Ax = 0`. -/
private theorem eq_zero_of_lowest {P : ℤ → Submodule K V} {P' : ℤ → Submodule K V'} (hP' : iSupIndep P')
    {A B : V →ₗ[K] V'} (hA : ∀ i, ∀ x ∈ P i, A x ∈ P' i) (hB : ∀ i, ∀ x ∈ P i, B x ∈ P' (i + 1)) {k : ℤ} {x u : V}
    (hx : x ∈ P k) (hu : u ∈ ⨆ (i : ℤ) (_ : k < i), P i) (h : A (x + u) + B (x + u) = 0) : A x = 0 := by
  set T := ⨆ (i : ℤ) (_ : k < i), P' i
  have hle : ∀ i, k < i → P' i ≤ T := fun i hi => le_iSup₂_of_le i hi le_rfl
  have h1 : A u ∈ T := (iSup₂_le fun i hi y hy => hle i hi (hA i y hy) :
    ⨆ (i : ℤ) (_ : k < i), P i ≤ T.comap A) hu
  have h2 : B u ∈ T := (iSup₂_le fun i hi y hy => hle (i + 1) (by omega) (hB i y hy) :
    ⨆ (i : ℤ) (_ : k < i), P i ≤ T.comap B) hu
  have h3 : B x ∈ T := hle (k + 1) (by omega) (hB k x hx)
  have h4 : A x ∈ T := by
    have h5 : A x = -(A u + (B x + B u)) := by
      rw [map_add, map_add] at h
      linear_combination (norm := module) h
    rw [h5]
    exact neg_mem (add_mem h1 (add_mem h3 h2))
  have h5 : T ≤ ⨆ (j : ℤ) (_ : j ≠ k), P' j := iSup₂_le fun i hi => le_iSup₂_of_le i (by omega) le_rfl
  exact (Submodule.disjoint_def.mp (hP' k)) _ (hA k x hx) (h5 h4)

end Lowest

variable {K : Type*} [Field K] [Algebra ℚ K] {I J : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  (q : Fin n) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J)

/-! ### The conformal vector -/

/-- The operator `2L + (1/Ψ) ∑_r s_r Ê_rr₍₀₎ - E` for the Sugawara operator `L` of the columns and the energy `E` that
counts the modes. -/
private def stressOp : Module.End K (NegExt q Ψ ρ) := (2 : K) • columnL (negIncl q Ψ ρ) +
  Ψ⁻¹ • diagOp (negIncl q Ψ ρ) (fun r => sideDim K p q (col q r)) - (loopWeight q Ψ ρ).energy

variable {Ψ}

/-- The operator `stressOp` commutes with the modes of the currents of the columns. -/
private theorem stressOp_prod (h0 : Ψ ≠ 0) {r s : Row n I} (h : col q r = col q s) (m : ℤ) (v : NegExt q Ψ ρ) :
    stressOp q Ψ ρ (prod (𝕜 := K) m (negIncl q Ψ ρ (neg p q Ψ r s)) v) =
      prod (𝕜 := K) m (negIncl q Ψ ρ (neg p q Ψ r s)) (stressOp q Ψ ρ v) := by
  have : CharZero K := algebraRat.charZero K
  have h2 : (2 * Ψ)⁻¹ * (2 * Ψ) = 1 := inv_mul_cancel₀ (mul_ne_zero two_ne_zero h0)
  simp only [stressOp, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, map_sub, map_add, map_smul,
    columnL_neg _ h2 h, loopWeight_neg, diagOp_neg, h, sub_self, zero_smul, add_zero]
  module

/-- The zero modes of the diagonal currents commute with `stressOp`. -/
private theorem stressOp_diagOp (h0 : Ψ ≠ 0) (y : Row n I → K) (v : NegExt q Ψ ρ) :
    diagOp (negIncl q Ψ ρ) y (stressOp q Ψ ρ v) = stressOp q Ψ ρ (diagOp (negIncl q Ψ ρ) y v) := by
  rw [diagOp_apply, diagOp_apply, map_sum]
  exact Finset.sum_congr rfl fun r _ => by rw [map_smul, stressOp_prod q ρ h0 rfl]

/-- The zero mode of `∑_r col(r) Ê_rr` maps `∑_i Ê_{i+1,i}` to itself. -/
private theorem diag_entC (Ψ : K) : prod (𝕜 := K) 0 (∑ r, ((col q r : ℕ) : K) • neg p q Ψ r r)
    (∑ i ∈ Finset.range n, entC p q Ψ (i + 1) i) = (1 : K) • ∑ i ∈ Finset.range n, entC p q Ψ (i + 1) i := by
  rw [map_sum, one_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold entC
  split_ifs with h
  · rw [diag_neg]
    have h1 : (((col q (.inl ⟨i + 1, h.1⟩ : Row n I) : ℕ) : K)) - ((col q (.inl ⟨i, h.2⟩ : Row n I) : ℕ) : K) = 1 := by
      change (((i + 1 : ℕ) : K)) - (i : K) = 1
      push_cast; ring
    rw [h1, one_smul]
  · exact map_zero _

/-! ### The main theorem -/

variable {q ρ} in
/-- The eigenspaces of the zero mode of `∑_r col(r) Ê_rr` span the algebra with letters. -/
theorem iSup_eigenspace_col :
    ⨆ i : ℤ, eigenspace (diagOp (negIncl q Ψ ρ) fun r => ((col q r : ℕ) : K)) (i : K) = ⊤ := by
  refine eq_top_iff.mpr ((iSup_rowWeight_negIncl q Ψ ρ).ge.trans (iSup_le fun l => ?_))
  refine le_iSup_of_le (∑ r, (col q r : ℤ) * l r) fun v hv => mem_eigenspace_iff.mpr ?_
  rw [diagOp_of_mem_rowWeight _ _ hv]
  push_cast
  rfl

/-- **Vectors with the energy `2`.** Let `Ψ` be irrational, and let `P ≠ 0` be a finite dimensional subspace that is
stable under the zero modes of the currents of the columns and is annihilated by their positive modes. Suppose that
`stressOp` is multiplication by `c/Ψ - 2` on `P`, for an integer `c`. Then `P` contains a vector `z ≠ 0` with the
energy `2`, where the energy counts the modes. -/
private theorem exists_energy_eq_two (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) {c : ℤ}
    {P : Submodule K (NegExt q Ψ ρ)} [FiniteDimensional K P] (hne : P ≠ ⊥)
    (hz : ∀ r s, col q r = col q s → ∀ v ∈ P, prod (𝕜 := K) 0 (negIncl q Ψ ρ (neg p q Ψ r s)) v ∈ P)
    (hp : ∀ r s, col q r = col q s → ∀ (m : ℕ), ∀ v ∈ P,
      prod (𝕜 := K) ((m : ℤ) + 1) (negIncl q Ψ ρ (neg p q Ψ r s)) v = 0)
    (hκ : ∀ v ∈ P, stressOp q Ψ ρ v = ((c : K) * Ψ⁻¹ - 2) • v) :
    ∃ z ∈ P, z ≠ 0 ∧ (loopWeight q Ψ ρ).energy z = (2 : K) • z := by
  have : CharZero K := algebraRat.charZero K
  have h0 : Ψ ≠ 0 := fun h => hΨ 0 (by rw [map_zero, h])
  have h2 : (2 * Ψ)⁻¹ * (2 * Ψ) = 1 := inv_mul_cancel₀ (mul_ne_zero two_ne_zero h0)
  -- a weight vector on which the Casimir operators of the columns are integers
  obtain ⟨z, hz1, hz0, ⟨l, hl⟩, d, hd⟩ :=
    exists_column_highest (negIncl q Ψ ρ) h2 (iSup_rowWeight_negIncl q Ψ ρ) hne hz hp
  choose s hs using exists_int_sideDim (K := K) (p := p) q
  refine ⟨z, hz1, hz0, ?_⟩
  -- its energy is `2 + a/Ψ` for an integer `a`
  obtain ⟨a, ha⟩ : ∃ a : ℤ, (loopWeight q Ψ ρ).energy z = (2 + (a : K) * Ψ⁻¹) • z := by
    refine ⟨d + ∑ r, s (col q r) * l r - c, ?_⟩
    have h3 := hκ z hz1
    rw [stressOp, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, hd,
      diagOp_of_mem_rowWeight _ _ hl, sub_eq_iff_eq_add'] at h3
    rw [eq_sub_of_add_eq h3.symm, smul_smul, smul_smul, ← add_smul, ← sub_smul]
    congr 1
    simp only [hs]
    push_cast
    field_simp
    ring
  -- the energy is a natural number, and `Ψ` is irrational
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (N : K) = 2 + (a : K) * Ψ⁻¹ := by
    by_contra! h
    have h3 : z ∈ eigenspace (loopWeight q Ψ ρ).energy (2 + (a : K) * Ψ⁻¹) := mem_eigenspace_iff.mpr ha
    rw [(loopWeight q Ψ ρ).eigenspace_eq_bot h, Submodule.mem_bot] at h3
    exact hz0 h3
  have ha0 : a = 0 := by
    by_contra hne
    have h3 : ((N : K) - 2) * Ψ = a := by rw [hN]; field_simp; ring
    have h4 : (N : K) - 2 ≠ 0 := fun h => hne (by rw [h, zero_mul, eq_comm, Int.cast_eq_zero] at h3; exact h3)
    refine hΨ ((a : ℚ) / (N - 2)) ?_
    rw [map_div₀, map_intCast, map_sub, map_natCast, map_ofNat, ← h3, mul_div_cancel_left₀ _ h4]
  rw [ha, ha0, Int.cast_zero, zero_mul, add_zero]

variable [Finite J] (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) (hρ : ρ.IsIrreducible)
include hΨ hρ

/-- **Two equations for a vector that generates the Weyl module.** Let `Ψ` be irrational, let `ρ` be irreducible with a
finite basis, and let `S` be a subspace that is stable under the modes of all hatted currents `Ê_rs`, `col r ≥ col s`.
Let `B` be an operator on the algebra with letters that raises the eigenvalues of the zero mode of `∑_r col(r) Ê_rr` by
one, and let `B'` be an operator on the complex with letters with the same property for the grading operator of the
complex. Let `v ≠ 0` be an element of the Weyl module of `𝔭` with

    2Lv + (1/Ψ) ∑_r s_r Ê_rr₍₀₎v = Ev + (c/Ψ - 2)v + Bv,        Q₀v + B'v = 0

for an integer `c`, where `Q₀` is the BRST operator without the character. If `S` contains `v`, then `S` contains the
Weyl module.

For the closed vectors of the Drinfeld–Sokolov reduction this is true with the operators `B = (2/Ψ) ∑_i (Ê_{i+1,i})₍₁₎`
and `B' = ∑_i c^{i,i+1}₍₀₎`. The proof uses only the lowest component of `v`. It satisfies the equations without `B` and
`B'`. -/
theorem weyl_le_of_mem_of_raising {S : Submodule K (NegExt q Ψ ρ)}
    (hS : ∀ (r s : Row n I) (m : ℤ), ∀ v ∈ S, prod (𝕜 := K) m (negIncl q Ψ ρ (neg p q Ψ r s)) v ∈ S)
    {B : Module.End K (NegExt q Ψ ρ)} (hB : ∀ u, diagOp (negIncl q Ψ ρ) (fun r => ((col q r : ℕ) : K)) (B u) =
      B (diagOp (negIncl q Ψ ρ) (fun r => ((col q r : ℕ) : K)) u) + B u)
    {B' : Module.End K (ComplexExt q Ψ ρ)} (hB' : ∀ u, gradingMode q Ψ ρ (B' u) = B' (gradingMode q Ψ ρ u) + B' u)
    {c : ℤ} {v : NegExt q Ψ ρ} (hv : v ∈ S) (hw : v ∈ weyl (negRep q Ψ ρ)) (h0 : v ≠ 0)
    (hL : (2 : K) • columnL (negIncl q Ψ ρ) v +
        Ψ⁻¹ • diagOp (negIncl q Ψ ρ) (fun r => sideDim K p q (col q r)) v =
      (loopWeight q Ψ ρ).energy v + ((c : K) * Ψ⁻¹ - 2) • v + B v)
    (hQ : plainQ q Ψ ρ (toComplexExt q Ψ ρ v) + B' (toComplexExt q Ψ ρ v) = 0) : weyl (negRep q Ψ ρ) ≤ S := by
  have : CharZero K := algebraRat.charZero K
  have hΨ0 : Ψ ≠ 0 := fun h => hΨ 0 (by rw [map_zero, h])
  -- the grading by the columns
  set D := diagOp (negIncl q Ψ ρ) fun r => ((col q r : ℕ) : K) with hD
  let G : Submodule K (NegExt q Ψ ρ) := S ⊓ weyl (negRep q Ψ ρ)
  have hG : ∀ (r s : Row n I) (m : ℤ), ∀ v ∈ G, prod (𝕜 := K) m (negIncl q Ψ ρ (neg p q Ψ r s)) v ∈ G :=
    fun r s m v hv => ⟨hS r s m v hv.1, prod_mem_weyl _ _ m hv.2⟩
  let P : ℤ → Submodule K (NegExt q Ψ ρ) := fun i => G ⊓ eigenspace D (i : K)
  have hGP : G ≤ ⨆ i, P i := Cohomology.le_iSup_inf (D := fun _ : Unit => D) (μ := fun (i : ℤ) _ => (i : K))
    (fun i j h => Int.cast_injective (congrFun h ())) (fun i x hx _ => mem_eigenspace_iff.mp hx)
    iSup_eigenspace_col fun _ x hx => by
      rw [hD, diagOp_apply]
      exact sum_mem fun r _ => G.smul_mem _ (hG r r 0 x hx)
  -- the lowest component of `v`
  obtain ⟨k, x, hx, hx0, u, hu, rfl⟩ := exists_lowest_component (hGP ⟨hv, hw⟩) h0
  have hx1 : stressOp q Ψ ρ x = ((c : K) * Ψ⁻¹ - 2) • x := by
    refine sub_eq_zero.mp (eq_zero_of_lowest (P := P) (P' := fun i : ℤ => eigenspace D (i : K))
      ((Module.End.eigenspaces_iSupIndep D).comp Int.cast_injective)
      (A := stressOp q Ψ ρ - ((c : K) * Ψ⁻¹ - 2) • LinearMap.id) (B := -B)
      (fun i y hy => ?_) (fun i y hy => ?_) hx hu ?_)
    · have h1 := mem_eigenspace_iff.mp hy.2
      rw [mem_eigenspace_iff, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul, hD,
        stressOp_diagOp q ρ hΨ0, ← hD, h1, map_smul]
      module
    · have h1 := mem_eigenspace_iff.mp hy.2
      rw [mem_eigenspace_iff, LinearMap.neg_apply, map_neg, hB, h1, map_smul]
      push_cast
      module
    · rw [stressOp, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.neg_apply, hL]
      module
  have hx2 : plainQ q Ψ ρ (toComplexExt q Ψ ρ x) = 0 := by
    have hgr : ∀ (i : ℤ), ∀ y ∈ P i, gradingMode q Ψ ρ (toComplexExt q Ψ ρ y) = (i : K) • toComplexExt q Ψ ρ y :=
      fun i y hy => by rw [gradingMode_toComplexExt, ← hD, mem_eigenspace_iff.mp hy.2, map_smul]
    refine eq_zero_of_lowest (P := P) (P' := fun i : ℤ => eigenspace (gradingMode q Ψ ρ) (i : K))
      ((Module.End.eigenspaces_iSupIndep _).comp Int.cast_injective)
      (A := plainQ q Ψ ρ ∘ₗ (toComplexExt q Ψ ρ).toLinearMap) (B := B' ∘ₗ (toComplexExt q Ψ ρ).toLinearMap)
      (fun i y hy => mem_eigenspace_iff.mpr ?_) (fun i y hy => mem_eigenspace_iff.mpr ?_) hx hu hQ
    · change gradingMode q Ψ ρ (plainQ q Ψ ρ (toComplexExt q Ψ ρ y)) = (i : K) • plainQ q Ψ ρ (toComplexExt q Ψ ρ y)
      rw [gradingMode_plainQ, hgr i y hy, map_smul]
    · change gradingMode q Ψ ρ (B' (toComplexExt q Ψ ρ y)) = ((i + 1 : ℤ) : K) • B' (toComplexExt q Ψ ρ y)
      rw [hB', hgr i y hy, map_smul]
      push_cast
      module
  -- the space of the vectors with these properties is stable under the modes of the currents of the columns
  let R : Submodule K (NegExt q Ψ ρ) := G ⊓ (LinearMap.ker (stressOp q Ψ ρ - ((c : K) * Ψ⁻¹ - 2) • LinearMap.id) ⊓
    LinearMap.ker (plainQ q Ψ ρ ∘ₗ (toComplexExt q Ψ ρ).toLinearMap))
  have hR : ∀ y, y ∈ R ↔ y ∈ G ∧ stressOp q Ψ ρ y = ((c : K) * Ψ⁻¹ - 2) • y ∧
      plainQ q Ψ ρ (toComplexExt q Ψ ρ y) = 0 := fun y => by
    simp only [R, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero]
    rfl
  obtain ⟨P', hP'R, hfin, hP'0, hz, hp⟩ := exists_column_singular (negIncl q Ψ ρ) (loopF_finite q Ψ ρ)
    (loopF_mono q Ψ ρ) (iSup_loopF q Ψ ρ) (fun r s h w v => prod_zero_mem_loopF q Ψ ρ h)
    (fun r s h m v => prod_pos_loopF_zero q Ψ ρ h m) (fun r s h m w v => prod_pos_mem_loopF q Ψ ρ h m) (S := R)
    ((Submodule.ne_bot_iff _).mpr ⟨x, (hR x).mpr ⟨hx.1, hx1, hx2⟩, hx0⟩) fun r s h m y hy => by
      obtain ⟨h1, h2, h3⟩ := (hR y).mp hy
      refine (hR _).mpr ⟨hG r s m y h1, ?_, ?_⟩
      · rw [stressOp_prod q ρ hΨ0 h, h2, map_smul]
      · rw [VertexAlgHom.map_prod, toComplexExt_negIncl, plainQ_prod q Ψ ρ h, h3, map_zero, smul_zero]
  -- it contains a combination `m` of letters with `E_a m = 0` for all `a ∈ 𝔪`
  obtain ⟨z, hz1, hz0, hz2⟩ := exists_energy_eq_two q ρ hΨ hP'0 hz hp fun y hy => ((hR y).mp (hP'R hy)).2.1
  obtain ⟨⟨hzS, hzw⟩, -, hzQ⟩ := (hR z).mp (hP'R hz1)
  obtain ⟨m, rfl⟩ := exists_letterMap_of_loopWeight q Ψ ρ hzw hz2
  rw [toComplexExt_letterMap, plainQ_letterMap_eq_zero] at hzQ
  -- so it contains all letters
  have hT : S.comap (letterMap (negRep q Ψ ρ)) = ⊤ := by
    refine ρ.satisfies_op.eq_top hρ.family (fun x => deg q x ≤ 0) (W := Submodule.span K {m})
      (fun x hx y hy => ?_) (fun x hx y hy => ?_) (fun y hy => ?_)
      ((Submodule.ne_bot_iff _).mpr ⟨m, Submodule.mem_span_singleton_self m, fun h => hz0 (by rw [h, map_zero])⟩)
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [map_smul, hzQ ⟨x, not_le.mp hx⟩, smul_zero]
      exact zero_mem _
    · have h1 := prod_neg_letterMap q Ψ ρ (r := x.1) (s := x.2) hx 0 y
      rw [Nat.cast_zero, ite_eq_left rfl] at h1
      rw [Submodule.mem_comap]
      exact h1 ▸ hS x.1 x.2 0 _ hy
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [Submodule.mem_comap, map_smul]
      exact S.smul_mem c hzS
  refine weyl_le _ (fun j => ?_) fun x m v _ hv => ?_
  · rw [← letterMap_single]
    exact (hT ▸ Submodule.mem_top : Finsupp.single j 1 ∈ S.comap (letterMap (negRep q Ψ ρ)))
  · rw [← Voa.prod_gen, gen_inl]
    exact hS _ _ m v hv

/-- **Closed vectors generate the Weyl module.** Let `Ψ` be irrational, let `ρ` be irreducible with a finite basis, and
let `S` be a subspace that is stable under the modes of all hatted currents `Ê_rs`, `col r ≥ col s`. If `S` contains a
closed vector `v ≠ 0` of the Weyl module of `𝔭`, then it contains the Weyl module. -/
theorem weyl_le_of_mem_closedWeyl {S : Submodule K (NegExt q Ψ ρ)}
    (hS : ∀ (r s : Row n I) (m : ℤ), ∀ v ∈ S, prod (𝕜 := K) m (negIncl q Ψ ρ (neg p q Ψ r s)) v ∈ S)
    {v : NegExt q Ψ ρ} (hv : v ∈ S) (hc : v ∈ closedWeyl q Ψ ρ) (h0 : v ≠ 0) : weyl (negRep q Ψ ρ) ≤ S := by
  have : CharZero K := algebraRat.charZero K
  have hΨ0 : Ψ ≠ 0 := fun h => hΨ 0 (by rw [map_zero, h])
  obtain ⟨c, hcas⟩ := hρ.exists_casimir
  obtain ⟨e, he⟩ := hρ.exists_sum_wt
  refine weyl_le_of_mem_of_raising q ρ hΨ hρ hS (c := c) (B' := characterQ q Ψ ρ)
    (B := (2 * Ψ⁻¹) • prod (𝕜 := K) 1 (negIncl q Ψ ρ (∑ i ∈ Finset.range n, entC p q Ψ (i + 1) i))) (fun u => ?_)
    (gradingMode_character q Ψ ρ) hv hc.1 h0 (two_columnL_closedWeyl q ρ hΨ0 hcas he hc)
    ((complexExtQ_eq q Ψ ρ _).symm.trans hc.2)
  rw [LinearMap.smul_apply, map_smul, diagOp_prod _ _ (diag_entC q Ψ), one_smul, smul_add, LinearMap.smul_apply]

/-- **Homomorphisms are injective on the closed vectors.** Let `Ψ` be irrational, and let `ρ` be irreducible with a
finite basis. A homomorphism from the affine algebra of `𝔭` with letters to a vertex superalgebra that does not
annihilate all letters is injective on the space of the closed vectors of the Weyl module. -/
theorem eq_zero_of_map_closedWeyl {W : Type*} [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W]
    (f : VertexAlgHom K (NegExt q Ψ ρ) W) {u : J →₀ K} (hu : f (letterMap (negRep q Ψ ρ) u) ≠ 0) {v : NegExt q Ψ ρ}
    (hv : v ∈ closedWeyl q Ψ ρ) (h : f v = 0) : v = 0 := by
  by_contra h0
  refine hu ?_
  exact weyl_le_of_mem_closedWeyl q ρ hΨ hρ (S := LinearMap.ker f.toLinearMap) (fun r s m v hv => by
    have hv' : f v = 0 := hv
    change f _ = 0
    rw [VertexAlgHom.map_prod, hv', map_zero]) h hv h0 (letterMap_mem_weyl _ u)

/-! ### The component of the lowest degree -/

section Degree

omit [Finite J] hΨ hρ

/-- The sum of the eigenspaces for the degrees `i` with `i > k`, or with `i ≥ k`, is stable under the modes of the
hatted currents, because these modes do not lower the degree. -/
private theorem prod_neg_mem_iSup {R : ℤ → Prop} (hR : ∀ i j, R i → i ≤ j → R j) (r s : Row n I) (m : ℤ)
    {v : NegExt q Ψ ρ} (hv : v ∈ ⨆ (i : ℤ) (_ : R i),
      eigenspace (diagOp (negIncl q Ψ ρ) fun r => ((col q r : ℕ) : K)) (i : K)) :
    prod (𝕜 := K) m (negIncl q Ψ ρ (neg p q Ψ r s)) v ∈ ⨆ (i : ℤ) (_ : R i),
      eigenspace (diagOp (negIncl q Ψ ρ) fun r => ((col q r : ℕ) : K)) (i : K) := by
  by_cases hd : deg q (r, s) ≤ 0
  · refine (iSup₂_le fun i hi x hx => ?_ : _ ≤ (⨆ (i : ℤ) (_ : R i), eigenspace (diagOp (negIncl q Ψ ρ)
      fun r => ((col q r : ℕ) : K)) (i : K)).comap (prod (𝕜 := K) m (negIncl q Ψ ρ (neg p q Ψ r s)))) hv
    refine Submodule.mem_iSup_of_mem (i - deg q (r, s)) (Submodule.mem_iSup_of_mem (hR i _ hi (by omega))
      (mem_eigenspace_iff.mpr ?_))
    rw [diagOp_neg, mem_eigenspace_iff.mp hx, map_smul]
    unfold deg
    push_cast
    module
  · rw [neg, dite_eq_right hd, map_zero, map_zero, LinearMap.zero_apply]
    exact zero_mem _

end Degree

/-- **The component of the lowest degree of a closed vector is not zero.** Let `Ψ` be irrational, and let `ρ` be
irreducible with a finite basis. Let the current `Ê_rs` have the degree `col r - col s ≥ 0` and the letter `m_j` the
degree `∑_r col(r) wt_j(r)`. This degree is the eigenvalue of the zero mode of `∑_r col(r) Ê_rr`. Let `k` be the
smallest degree of the letters. Then every closed vector `v ≠ 0` has a component `x ≠ 0` of the degree `k`, and the
other components have a higher degree.

This is another form of the injectivity of the projection of `𝔭` to its columns on the closed vectors
(`eq_zero_of_map_closedWeyl`). For this projection maps all currents of a positive degree to zero, and the letters to
their classes in the quotient of `ρ` by the images of the matrix units `E_rs` with `col r > col s`. This quotient is the
part of `ρ` of the degree `k`. -/
theorem exists_lowest_ne_zero {k : ℤ} (hk : ∃ j, letterCol q ρ j = k) (hmin : ∀ j, k ≤ letterCol q ρ j)
    {v : NegExt q Ψ ρ} (hc : v ∈ closedWeyl q Ψ ρ) (h0 : v ≠ 0) :
    ∃ x ∈ weyl (negRep q Ψ ρ) ⊓ eigenspace (diagOp (negIncl q Ψ ρ) fun r => ((col q r : ℕ) : K)) (k : K), x ≠ 0 ∧
      ∃ u ∈ ⨆ (i : ℤ) (_ : k < i), eigenspace (diagOp (negIncl q Ψ ρ) fun r => ((col q r : ℕ) : K)) (i : K),
        v = x + u := by
  have : CharZero K := algebraRat.charZero K
  set D := diagOp (negIncl q Ψ ρ) fun r => ((col q r : ℕ) : K) with hD
  have hind := (Module.End.eigenspaces_iSupIndep D).comp (Int.cast_injective (α := K))
  -- the lowest component of `v`
  have hG : ∀ x ∈ weyl (negRep q Ψ ρ), D x ∈ weyl (negRep q Ψ ρ) := fun x hx => by
    rw [hD, diagOp_apply]
    exact sum_mem fun r _ => Submodule.smul_mem _ _ (prod_mem_weyl _ _ 0 hx)
  have hGP : weyl (negRep q Ψ ρ) ≤ ⨆ i : ℤ, weyl (negRep q Ψ ρ) ⊓ eigenspace D (i : K) :=
    Cohomology.le_iSup_inf (D := fun _ : Unit => D) (μ := fun (i : ℤ) _ => (i : K))
      (fun i j h => Int.cast_injective (congrFun h ())) (fun i x hx _ => mem_eigenspace_iff.mp hx)
      iSup_eigenspace_col fun _ x hx => hG x hx
  obtain ⟨k', x, hx, hx0, u, hu, rfl⟩ := exists_lowest_component (hGP hc.1) h0
  have hu' : u ∈ ⨆ (i : ℤ) (_ : k' < i), eigenspace D (i : K) :=
    (iSup₂_le fun i hi => le_iSup₂_of_le i hi inf_le_right :
      ⨆ (i : ℤ) (_ : k' < i), weyl (negRep q Ψ ρ) ⊓ eigenspace D (i : K) ≤ _) hu
  -- a letter of the degree `k` does not belong to the sum of the higher degrees
  have h1 : k' ≤ k := by
    by_contra! h
    obtain ⟨j, hj⟩ := hk
    have h2 : weyl (negRep q Ψ ρ) ≤ ⨆ (i : ℤ) (_ : k < i), eigenspace D (i : K) :=
      weyl_le_of_mem_closedWeyl q ρ hΨ hρ (fun r s m v hv => prod_neg_mem_iSup q ρ
        (fun i j hi hij => hi.trans_le hij) r s m hv) (add_mem (Submodule.mem_iSup_of_mem k'
          (Submodule.mem_iSup_of_mem h hx.2)) (IsConcreteLE.le_iff.mp (biSup_mono fun _ hi => h.trans hi) hu')) hc h0
    have h3 := letterVec_mem_eigenspace q ρ (Ψ := Ψ) j
    rw [hj] at h3
    have h4 := (Submodule.disjoint_def.mp (hind k)) _ h3
      (IsConcreteLE.le_iff.mp (biSup_mono fun _ (hi : k < _) => hi.ne') (h2 (letterVec_mem_weyl _ j)))
    rw [← letterMap_single, ← map_zero (letterMap (negRep q Ψ ρ))] at h4
    exact one_ne_zero (Finsupp.single_eq_zero.mp (letterMap_injective _ (negOPE_isLie p q Ψ) h4))
  -- the degrees in the Weyl module are not smaller than `k`
  have h2 : k ≤ k' := by
    by_contra! h
    have h3 : weyl (negRep q Ψ ρ) ≤ ⨆ (i : ℤ) (_ : k ≤ i), eigenspace D (i : K) :=
      weyl_le _ (fun j => Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem (hmin j)
        (letterVec_mem_eigenspace q ρ j))) fun x m v _ hv => by
          rw [← Voa.prod_gen, gen_inl]
          exact prod_neg_mem_iSup q ρ (fun i j hi hij => hi.trans hij) _ _ m hv
    exact hx0 ((Submodule.disjoint_def.mp (hind k')) _ hx.2
      (IsConcreteLE.le_iff.mp (biSup_mono fun _ (hi : k ≤ _) => (h.trans_le hi).ne') (h3 hx.1)))
  obtain rfl := le_antisymm h1 h2
  exact ⟨x, hx, hx0, u, hu', rfl⟩

end W1Infinity.BRST.Hook
