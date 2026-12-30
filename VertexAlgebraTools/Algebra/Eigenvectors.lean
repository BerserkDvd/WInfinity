module

public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Tactic.Ring

/-!
# Eigenvectors, stable subspaces, and linear independence from leading terms

Linear algebra for modules of any dimension.

Over a commutative ring:

* `mem_of_mem_iSup_of_le`: if `S i ⊆ P i` and the sum of the submodules `P i` is direct, then `(∑ⱼ S j) ∩ P i = S i`.
* `eq_zero_of_eigen`: a combination of eigenvectors of an operator, whose eigenvalues differ from `c` by units, is not
  an eigenvector with the eigenvalue `c`, unless it is zero. So over a `ℚ`-algebra the eigenspaces for different
  integers are independent (`iSupIndep_eigenspace`).
* `mem_of_mem_iSup_eigenspace`: over a `ℚ`-algebra let an operator act on subspaces `S 0, S 1, …` by the numbers
  `h, h + 1, …`. An eigenvector in the sum of these subspaces with the eigenvalue `h` lies in `S 0`, and there is none
  with an eigenvalue `h - k`, `k = 1, 2, …`.
* `linearIndependent_of_leading`: vectors are linearly independent if their leading terms in every degree are. An
  example is a unitriangular change of a linearly independent family (`linearIndependent_of_sub_mem`).

Over a field:

* `mem_of_sum_mem`: if a sum of joint eigenvectors of some operators, with different families of eigenvalues, lies in a
  subspace that is stable under the operators, then all its terms lie there. For one operator see also
  `mem_of_add_mem`. So joint eigenvectors with different eigenvalues are linearly independent
  (`linearIndepOn_of_eigenvalues`).
* `inf_iSup_le_iSup_inf`: therefore a stable subspace contains with every sum of joint eigenvectors its components.
  `le_iSup_inf_of_le` and `le_iSup_inf` are the cases in which all vectors of the subspace are such sums, and
  `le_iSup_inf_eigenspace` is the case of one operator with the eigenvalues `0, 1, 2, …`.
* `eigenspace_eq_of_iSup`, `eigenspace_eq_bot_of_iSup`: if eigenvectors with given eigenvalues span the space, they span
  the eigenspaces, and there are no other eigenvalues.
* `exists_dual`: the coordinate functionals of a linearly independent family extend to the whole space.
-/

@[expose] public section

/-! ### Eigenvectors over a commutative ring -/

namespace VertexAlgebraTools

/-- Let the sum of the submodules `P i` be direct, and let `S i ⊆ P i`. An element of the sum of the submodules `S i`
that belongs to `P i` for one index `i` belongs to `S i`. -/
theorem mem_of_mem_iSup_of_le {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V] {P S : ι → Submodule R V}
    (hP : iSupIndep P) (hS : ∀ i, S i ≤ P i) {x : V} (hx : x ∈ ⨆ i, S i) {i : ι} (hi : x ∈ P i) : x ∈ S i := by
  have h1 : ⨆ i, S i ≤ S i ⊔ ⨆ (j) (_ : j ≠ i), S j := iSup_le fun j => by
    by_cases e : j = i
    · exact e ▸ le_sup_left
    · exact (le_iSup₂ (f := fun j (_ : j ≠ i) => S j) j e).trans le_sup_right
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (h1 hx)
  have h2 : z ∈ P i := by have := sub_mem hi (hS i hy); rwa [add_sub_cancel_left] at this
  have h3 := (hP i).le_bot ⟨h2, (iSup₂_mono fun j _ => hS j) hz⟩
  rw [(Submodule.mem_bot R).mp h3, add_zero]
  exact hy

/-- If `v` is a combination of eigenvectors of `f` whose eigenvalues differ from `c` by units, then `f v = c v`
implies `v = 0`. -/
theorem eq_zero_of_eigen {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V] {f : V →ₗ[R] V} {s : Set V}
    {c : R} (hf : ∀ x ∈ s, ∃ a : R, IsUnit (c - a) ∧ f x = a • x) {v : V} (hvs : v ∈ Submodule.span R s)
    (hv : f v = c • v) : v = 0 := by
  -- a product of the operators `f - a` annihilates every vector
  have key : ∀ x ∈ Submodule.span R s, ∃ P : Polynomial R, IsUnit (P.eval c) ∧
      Polynomial.aeval (R := R) (A := Module.End R V) f P x = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, hc, hn⟩ := hf x hx
      refine ⟨Polynomial.X - Polynomial.C n, by simpa using hc, ?_⟩
      rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, LinearMap.sub_apply, hn, Module.algebraMap_end_apply,
        sub_self]
    | zero => exact ⟨1, by simp, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨P, hP, hx⟩ := hx
      obtain ⟨Q, hQ, hy⟩ := hy
      refine ⟨P * Q, by rw [Polynomial.eval_mul]; exact hP.mul hQ, ?_⟩
      rw [map_add, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hy, map_zero, add_zero, ← mul_apply_eq_comp,
        ← map_mul, mul_comm, map_mul, mul_apply_eq_comp, hx, map_zero]
    | smul r x _ hx =>
      obtain ⟨P, hP, hx⟩ := hx
      exact ⟨P, hP, by rw [map_smul, hx, smul_zero]⟩
  obtain ⟨P, hP, h0⟩ := key v hvs
  exact hP.smul_eq_zero.mp ((Module.End.aeval_apply_of_mem_apply_eq_smul hv).symm.trans h0)

end VertexAlgebraTools

namespace VertexAlgebraTools

/-- Over a commutative `ℚ`-algebra the eigenspaces of an operator for different integers are independent. -/
theorem iSupIndep_eigenspace {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]
    {f : Module.End R M} : iSupIndep fun n : ℤ => f.eigenspace (n : R) := by
  refine iSupIndep_def.mpr fun n => Submodule.disjoint_def.mpr fun x hx hx' => ?_
  let s : Set M := {y | ∃ m : ℤ, m ≠ n ∧ f y = (m : R) • y}
  have h1 : (⨆ (m : ℤ) (_ : m ≠ n), f.eigenspace (m : R)) ≤ Submodule.span R s := iSup₂_le fun m hm y hy =>
    Submodule.subset_span ⟨m, hm, Module.End.mem_eigenspace_iff.mp hy⟩
  refine VertexAlgebraTools.eq_zero_of_eigen ?_ (h1 hx') (Module.End.mem_eigenspace_iff.mp hx)
  -- the difference of two different integers is a unit
  rintro y ⟨m, hm, hy⟩
  have h2 : IsUnit ((n : ℚ) - m) := (sub_ne_zero.mpr (Int.cast_injective.ne hm.symm)).isUnit
  exact ⟨m, by simpa using h2.map (algebraMap ℚ R), hy⟩

/-! ### Linear independence from leading terms -/

/-- **Linear independence from leading terms.** Let the linear maps `f k` vanish on the vectors `v i` with `d i < k`. If
for every `k` the vectors `f k (v i)` with `d i = k` are linearly independent, then the vectors `v i` are linearly
independent. -/
theorem linearIndependent_of_leading {R κ V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {v : κ → V} (d : κ → ℕ) (f : ℕ → V →ₗ[R] W)
    (h0 : ∀ i k, d i < k → f k (v i) = 0) (h1 : ∀ k, LinearIndepOn R (fun i => f k (v i)) {i | d i = k}) :
    LinearIndependent R v := by
  classical
  refine linearIndependent_iff'.mpr fun s g hg => ?_
  by_contra! hne
  obtain ⟨i₁, h2, h3⟩ := hne
  -- a coefficient that is not zero, with the largest `d`
  obtain ⟨i₀, h4, hmax⟩ := (s.filter fun i => g i ≠ 0).exists_max_image d ⟨i₁, Finset.mem_filter.mpr ⟨h2, h3⟩⟩
  obtain ⟨h5, h6⟩ := Finset.mem_filter.mp h4
  refine h6 (linearIndepOn_iff'.mp (h1 (d i₀)) (s.filter fun i => d i = d i₀) g
    (fun i hi => (Finset.mem_filter.mp hi).2) ?_ i₀ (Finset.mem_filter.mpr ⟨h5, rfl⟩))
  have h7 := congrArg (f (d i₀)) hg
  rw [map_zero, map_sum] at h7
  rw [← h7, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i hi => ?_
  split_ifs with h
  · rw [map_smul]
  · by_cases h8 : g i = 0
    · rw [h8, zero_smul, map_zero]
    · rw [map_smul, h0 i _ (lt_of_le_of_ne (hmax i (Finset.mem_filter.mpr ⟨hi, h8⟩)) h), smul_zero]

/-- **A unitriangular change of a linearly independent family.** Let the vectors `w k` be linearly independent, and let
every `v k - w k` be a combination of vectors `w j` with `d j < d k`. Then the vectors `v k` are linearly
independent. -/
theorem linearIndependent_of_sub_mem {R M κ : Type*} [CommRing R] [AddCommGroup M] [Module R M] {v w : κ → M}
    (d : κ → ℕ) (hw : LinearIndependent R w) (h : ∀ k, v k - w k ∈ Submodule.span R (w '' {j | d j < d k})) :
    LinearIndependent R v := by
  classical
  -- the coordinates of the vectors in the family `w`
  choose l hl hl' using fun k => (Finsupp.mem_span_image_iff_linearCombination R).mp (h k)
  have h1 : v = Finsupp.linearCombination R w ∘ fun k => Finsupp.single k 1 + l k := funext fun k => by
    rw [Function.comp_apply, map_add, Finsupp.linearCombination_single, one_smul, hl', add_sub_cancel]
  rw [h1]
  refine LinearIndependent.map' ?_ _ (LinearMap.ker_eq_bot.mpr hw)
  -- the leading term consists of the coordinates of the largest degree
  let f (n : ℕ) := (Finsupp.supported R R _).subtype ∘ₗ Finsupp.restrictDom R R {j | d j = n}
  have hf (n : ℕ) (k : κ) (hk : d k ≤ n) : f n (Finsupp.single k 1 + l k) = f n (Finsupp.single k 1) := by
    rw [map_add, add_eq_left]
    refine (Finsupp.filter_eq_zero_iff _ _).mpr fun j hj => Finsupp.notMem_support_iff.mp fun h => ?_
    exact absurd ((Finsupp.mem_supported R _).mp (hl k) h) (hk.trans_eq (Eq.symm hj)).not_gt
  refine linearIndependent_of_leading d f (fun k n hk => (hf n k hk.le).trans
    (Finsupp.filter_single_of_neg _ hk.ne)) fun n => ?_
  refine ((Finsupp.linearIndependent_single_one R κ).linearIndepOn _).congr fun k hk => ?_
  exact ((hf n k (le_of_eq hk)).trans (Finsupp.filter_single_of_pos _ hk)).symm

end VertexAlgebraTools

namespace VertexAlgebraTools

/-- **Eigenvectors in a sum of eigenspaces.** Let `T` act on `S n` by the number `h + n`, `n = 0, 1, 2, …`. A vector of
`∑ₙ S n` with the eigenvalue `h - k`, `k ∈ ℕ`, belongs to `S 0`, and it vanishes for `k ≠ 0`. -/
theorem mem_of_mem_iSup_eigenspace {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]
    {T : Module.End R M} {h : R} {S : ℕ → Submodule R M} (hS : ∀ n, ∀ x ∈ S n, T x = (h + n) • x) {k : ℕ} {x : M}
    (hx : x ∈ ⨆ n, S n) (hk : T x = (h - k) • x) : x ∈ S 0 ∧ (k ≠ 0 → x = 0) := by
  -- the operator `T - h` has integral eigenvalues
  let S' : ℤ → Submodule R M := fun m => Int.casesOn m S fun _ => ⊥
  have hS' : ∀ m, S' m ≤ (T - h • 1).eigenspace (m : R) := by
    rintro (n | n) x hx
    · rw [Module.End.mem_eigenspace_iff, LinearMap.sub_apply, hS n x hx, LinearMap.smul_apply, one_apply_eq_self,
        ← sub_smul, add_sub_cancel_left, Int.ofNat_eq_natCast, Int.cast_natCast]
    · rw [(Submodule.mem_bot R).mp hx]; exact zero_mem _
  have key : x ∈ S' (-(k : ℤ)) := VertexAlgebraTools.mem_of_mem_iSup_of_le VertexAlgebraTools.iSupIndep_eigenspace hS'
    ((iSup_le fun n => le_iSup S' (n : ℤ) : ⨆ n, S n ≤ ⨆ m, S' m) hx) (by
      rw [Module.End.mem_eigenspace_iff, LinearMap.sub_apply, hk, LinearMap.smul_apply, one_apply_eq_self,
        ← sub_smul, sub_sub_cancel_left, Int.cast_neg, Int.cast_natCast])
  cases k with
  | zero => exact ⟨key, fun h0 => absurd rfl h0⟩
  | succ k =>
    have h0 : x = 0 := (Submodule.mem_bot R).mp key
    exact ⟨h0 ▸ zero_mem _, fun _ => h0⟩

end VertexAlgebraTools

/-! ### One operator over a field -/

namespace VertexAlgebraTools

open Module.End

variable {K M ι : Type*} [Field K] [AddCommGroup M] [Module K M] {L : Module.End K M} {μ : ι → K} {h : K} {u y : M}

/-- An eigenvector with the eigenvalue `h` that is a sum of eigenvectors with eigenvalues `μᵢ ≠ h` is zero. -/
theorem eq_zero_of_mem_iSup (hμ : ∀ i, μ i ≠ h) (hu : L u = h • u) (hu' : u ∈ ⨆ i, L.eigenspace (μ i)) : u = 0 :=
  Submodule.disjoint_def.mp (L.eigenspaces_iSupIndep h) u (mem_eigenspace_iff.mpr hu)
    ((iSup_le fun i => le_iSup₂_of_le (μ i) (hμ i) le_rfl : ⨆ i, L.eigenspace (μ i) ≤ _) hu')

/-- Let `Lu = hu`, and let `y` be a sum of eigenvectors with eigenvalues `μᵢ ≠ h`. If `u + y` lies in a subspace `N`
that is stable under `L`, then so does `u`. The reason is that the class of `u` in the quotient by `N` is the class of
`-y`, which is a sum of eigenvectors with the eigenvalues `μᵢ`. -/
theorem mem_of_add_mem (hμ : ∀ i, μ i ≠ h) {N : Submodule K M} (hN : ∀ x ∈ N, L x ∈ N) (hu : L u = h • u)
    (hy : y ∈ ⨆ i, L.eigenspace (μ i)) (huy : u + y ∈ N) : u ∈ N := by
  let L' : Module.End K (M ⧸ N) := N.mapQ N L hN
  have h1 : ⨆ i, L.eigenspace (μ i) ≤ (⨆ i, L'.eigenspace (μ i)).comap N.mkQ := iSup_le fun i x hx =>
    Submodule.mem_iSup_of_mem i (mem_eigenspace_iff.mpr (congrArg N.mkQ (mem_eigenspace_iff.mp hx)))
  have h2 : N.mkQ u = -N.mkQ y := eq_neg_of_add_eq_zero_left ((Submodule.Quotient.mk_eq_zero N).mpr huy)
  have h3 : N.mkQ u ∈ ⨆ i, L'.eigenspace (μ i) := h2 ▸ neg_mem (h1 hy)
  exact (Submodule.Quotient.mk_eq_zero N).mp (eq_zero_of_mem_iSup hμ (congrArg N.mkQ hu) h3)

end VertexAlgebraTools

namespace VertexAlgebraTools

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {f : Module.End K V} {ι : Type*} {μ : ι → K}
  {S : ι → Submodule K V}

/-- If eigenvectors with distinct eigenvalues `μ i` span, they span the eigenspaces. -/
theorem eigenspace_eq_of_iSup (hμ : Function.Injective μ) (hS : ∀ i, S i ≤ f.eigenspace (μ i))
    (htop : ⨆ i, S i = ⊤) (i : ι) : f.eigenspace (μ i) = S i :=
  (congrFun (((f.eigenspaces_iSupIndep.comp hμ).le_iff_eq_of_iSup_eq_top htop).mp hS) i).symm

/-- If eigenvectors with the eigenvalues `μ i` span, there are no other eigenvalues. -/
theorem eigenspace_eq_bot_of_iSup (hS : ∀ i, S i ≤ f.eigenspace (μ i)) (htop : ⨆ i, S i = ⊤) {c : K}
    (hc : ∀ i, μ i ≠ c) : f.eigenspace c = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun _ hx => VertexAlgebraTools.eq_zero_of_mem_iSup hc
    (Module.End.mem_eigenspace_iff.mp hx) (iSup_mono hS (htop ▸ Submodule.mem_top))

end VertexAlgebraTools

/-! ### Several operators over a field -/

namespace VertexAlgebraTools

variable {K M ι σ : Type*} [Field K] [AddCommGroup M] [Module K M] {D : ι → Module.End K M} {μ : σ → ι → K}
  {P : Submodule K M}

/-- Let the vectors `y l` be joint eigenvectors of the operators `D i` with pairwise different families of eigenvalues
`μ l`, and let `P` be a subspace that is stable under the `D i`. If the sum of the `y l` lies in `P`, then all `y l` lie
in `P`. -/
theorem mem_of_sum_mem (hP : ∀ i, ∀ x ∈ P, D i x ∈ P) {s : Finset σ} (hμ : Set.InjOn μ s) {y : σ → M}
    (hy : ∀ l ∈ s, ∀ i, D i (y l) = μ l i • y l) (h : ∑ l ∈ s, y l ∈ P) : ∀ l ∈ s, y l ∈ P := by
  classical
  induction s using Finset.induction_on generalizing y with
  | empty => exact fun l hl => absurd hl (Finset.notMem_empty l)
  | insert m s hm ih =>
    rw [Finset.coe_insert] at hμ
    have h1 : ∀ l ∈ s, y l ∈ P := fun l hl => by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp fun e : μ l = μ m => hm (hμ (.inr hl) (.inl rfl) e ▸ hl)
      -- the operator `D i - μ m i` removes the term with the index `m`
      have h2 : ∑ k ∈ s, (μ k i - μ m i) • y k = D i (∑ k ∈ insert m s, y k) - μ m i • ∑ k ∈ insert m s, y k := by
        rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert hm,
          hy m (Finset.mem_insert_self _ _), sub_self, zero_add]
        exact Finset.sum_congr rfl fun k hk => by rw [hy k (Finset.mem_insert_of_mem hk), sub_smul]
      have h3 := ih (hμ.mono (Set.subset_insert _ _))
        (fun k hk j => by rw [map_smul, hy k (Finset.mem_insert_of_mem hk), smul_comm])
        (h2 ▸ P.sub_mem (hP i _ h) (P.smul_mem _ h)) l hl
      exact (P.smul_mem_iff (sub_ne_zero.mpr hi)).mp h3
    rw [Finset.sum_insert hm] at h
    exact (Finset.forall_mem_insert _ _ _).mpr ⟨(P.add_mem_iff_left (P.sum_mem h1)).mp h, h1⟩

/-- Let the subspaces `S l` consist of joint eigenvectors of the operators `D i`, with different eigenvalues for
different `l`, and let `P` be a subspace that is stable under the operators `D i`. If a vector of `P` belongs to the sum
of the subspaces `S l`, then it belongs to the sum of the subspaces `P ∩ S l`, because its components belong to `P`. -/
theorem inf_iSup_le_iSup_inf (hμ : Function.Injective μ) {S : σ → Submodule K M}
    (hS : ∀ l, ∀ x ∈ S l, ∀ i, D i x = μ l i • x) (hP : ∀ i, ∀ x ∈ P, D i x ∈ P) :
    P ⊓ ⨆ l, S l ≤ ⨆ l, P ⊓ S l := by
  rintro x ⟨hx, hx'⟩
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp S x).mp hx'
  exact Submodule.sum_mem _ fun l hl => Submodule.mem_iSup_of_mem l
    ⟨mem_of_sum_mem hP hμ.injOn (fun k _ => hS k _ (hf k)) hx l hl, hf l⟩

end VertexAlgebraTools

namespace VertexAlgebraTools

variable {𝕜 W : Type*} [Field 𝕜] [AddCommGroup W] [Module 𝕜 W]

/-- Let the subspaces `S l` consist of joint eigenvectors of the operators `D i`, with different eigenvalues for
different `l`. If a subspace is contained in the sum of the subspaces `S l` and is stable under the operators `D i`,
then it is the sum of its intersections with the subspaces `S l`. -/
theorem le_iSup_inf_of_le {ι σ : Type*} {D : ι → Module.End 𝕜 W} {μ : σ → ι → 𝕜} (hμ : Function.Injective μ)
    {S : σ → Submodule 𝕜 W} (hS : ∀ l, ∀ x ∈ S l, ∀ i, D i x = μ l i • x) {P : Submodule 𝕜 W} (hle : P ≤ ⨆ l, S l)
    (hP : ∀ i, ∀ x ∈ P, D i x ∈ P) : P ≤ ⨆ l, P ⊓ S l :=
  (le_inf le_rfl hle).trans (VertexAlgebraTools.inf_iSup_le_iSup_inf hμ hS hP)

/-- If the whole space is the sum of subspaces `S l` of joint eigenvectors of the operators `D i`, with different
eigenvalues for different `l`, then a subspace that is stable under the operators `D i` is the sum of its
intersections with the subspaces `S l`. -/
theorem le_iSup_inf {ι σ : Type*} {D : ι → Module.End 𝕜 W} {μ : σ → ι → 𝕜} (hμ : Function.Injective μ)
    {S : σ → Submodule 𝕜 W} (hS : ∀ l, ∀ x ∈ S l, ∀ i, D i x = μ l i • x) (htop : ⨆ l, S l = ⊤) {P : Submodule 𝕜 W}
    (hP : ∀ i, ∀ x ∈ P, D i x ∈ P) : P ≤ ⨆ l, P ⊓ S l := le_iSup_inf_of_le hμ hS (htop ▸ le_top) hP

end VertexAlgebraTools

namespace VertexAlgebraTools

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] {Ψ : ℕ → Module.End K M}

/-- Let the `yᵢ` be joint eigenvectors of the `ψ_n` with pairwise different sequences of eigenvalues, and let `N` be a
subspace that is stable under the `ψ_n`. If a combination of the `yᵢ` lies in `N`, then all its terms lie in `N`. -/
theorem smul_mem_of_sum_mem {ι : Type*} {y : ι → M} {ξ : ι → ℕ → K} {s : Set ι}
    (hy : ∀ i ∈ s, ∀ n, Ψ n (y i) = ξ i n • y i) (hξ : Set.InjOn ξ s) {N : Submodule K M}
    (hN : ∀ n, ∀ x ∈ N, Ψ n x ∈ N) {t : Finset ι} (ht : (t : Set ι) ⊆ s) {g : ι → K} (h : ∑ i ∈ t, g i • y i ∈ N) :
    ∀ i ∈ t, g i • y i ∈ N :=
  VertexAlgebraTools.mem_of_sum_mem hN (hξ.mono ht) (fun i hi n => by rw [map_smul, hy i (ht hi), smul_comm]) h

/-- Joint eigenvectors `yᵢ ≠ 0` of the `ψ_n` with pairwise different sequences of eigenvalues are linearly
independent. -/
theorem linearIndepOn_of_eigenvalues {ι : Type*} {y : ι → M} {ξ : ι → ℕ → K} {s : Set ι} (h0 : ∀ i ∈ s, y i ≠ 0)
    (hy : ∀ i ∈ s, ∀ n, Ψ n (y i) = ξ i n • y i) (hξ : Set.InjOn ξ s) : LinearIndepOn K y s :=
  linearIndepOn_iff'.mpr fun t g ht h i hi => by
    have h1 := smul_mem_of_sum_mem hy hξ (N := ⊥) (by simp) ht ((Submodule.mem_bot K).mpr h) i hi
    exact (smul_eq_zero.mp ((Submodule.mem_bot K).mp h1)).resolve_right (h0 i (ht hi))

end VertexAlgebraTools

namespace VertexAlgebraTools

/-- A subspace that is stable under a diagonalizable operator `L` with the eigenvalues `0, 1, 2, …` is spanned by the
eigenvectors of `L` that it contains. -/
theorem le_iSup_inf_eigenspace {K N : Type*} [Field K] [AddCommGroup N] [Module K N] {L : Module.End K N}
    {S : Submodule K N} [CharZero K] (hL : ⨆ j : ℕ, L.eigenspace (j : K) = ⊤) (hS : ∀ z ∈ S, L z ∈ S) :
    S ≤ ⨆ j : ℕ, S ⊓ L.eigenspace (j : K) :=
  VertexAlgebraTools.le_iSup_inf (D := fun _ : Unit => L) (μ := fun (j : ℕ) _ => (j : K))
    (fun _ _ h => Nat.cast_injective (congrFun h ())) (fun _ _ hx _ => Module.End.mem_eigenspace_iff.mp hx) hL
    fun _ => hS

variable {K M ι : Type*} [Field K] [AddCommGroup M] [Module K M] {m : ι → M}

/-- For a linearly independent family `m_i` there is a linear functional with the value `1` on `m_i` and `0` on the
other vectors of the family. -/
theorem exists_dual [DecidableEq ι] (hm : LinearIndependent K m) (i : ι) :
    ∃ φ : M →ₗ[K] K, ∀ i', φ (m i') = if i' = i then 1 else 0 := by
  obtain ⟨g, hg⟩ := (Finsupp.linearCombination K m).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hm)
  refine ⟨Finsupp.lapply i ∘ₗ g, fun i' => ?_⟩
  have h := LinearMap.congr_fun hg (Finsupp.single i' 1)
  rw [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul, LinearMap.id_apply] at h
  rw [LinearMap.comp_apply, h, Finsupp.lapply_apply, Finsupp.single_apply]

end VertexAlgebraTools
