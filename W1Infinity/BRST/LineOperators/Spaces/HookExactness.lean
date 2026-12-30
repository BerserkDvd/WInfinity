module

public import W1Infinity.BRST.LineOperators.Spaces.HookData

import W1Infinity.BRST.Hook.ReductionCurrents

/-!
# Closed vectors with a given leading term

Let `ExtAlgebra p q Ψ` be the algebra of the hatted currents `Ê_x`, `x ∈ 𝔭`, and the ghosts `c^a`, `a ∈ 𝔪`, with its
differential `d`. The generators have the ranks `extRank`: a generator of the conformal weight `h` has the rank
`2h - 1`. The theorem `ext_exact` says that a closed vector of a nonzero ghost number is exact. This file contains the
version with ranks, and its consequence for the closed vectors of the affine algebra of `𝔭`. These form the
Drinfeld–Sokolov reduction (`hookClosed`). All statements hold for every level `Ψ`.

* `ext_exact_rankLT`: **let `v` be a closed vector of a nonzero ghost number whose rank is smaller than `k`. Then
  `v = du`, where the rank of `u` is smaller than `k`.**
* `exists_hookClosed_sub_mem`: let `x` be a vector of the affine algebra of `𝔭` such that the rank of `dx` is smaller
  than `k`. Then there is a closed vector `X` such that the rank of `X - x` is smaller than `k`.
* `exists_hookClosed_sub_mem_of_eigen`: if `x` has a conformal weight and integral charges for the currents `Ê_aa`,
  `a ∈ I`, then one can choose `X` with the same weight and the same charges.
* `exists_hookClosed_gen`: this applies to the generators `Ê_x` for which the leading part of the differential is zero
  (`lead`). Examples are the currents `Ê_{n-1,a}` and `Ê_{a,0}`, `a ∈ I`, in the last row and in the first column of the
  block (`lead_last`, `lead_first`). So there are closed vectors

      X_a = Ê_{n-1,a} + ⋯,      Y_a = Ê_{a,0} + ⋯

  of the conformal weights `n - q` and `1 + q`, where the other terms are combinations of words of the same weight, the
  same charges and of lower rank.

*Proof.* The first statement is the general theorem `exists_apply_eq_of_closed_rankLT`. For the second one let `u = dx`.
This is a closed vector of the ghost number one, so `u = dz` with a vector `z` of the ghost number zero whose rank is
smaller than `k`. The vectors of the ghost number zero are the vectors of the affine algebra of `𝔭`, and `X = x - z` is
closed. For the third statement one takes the component of `X` in the space of the vectors of the given weight and
charges. The spaces of the closed vectors and of the vectors of rank smaller than `k` contain with a vector all these
components (`exists_eigenvector_sub_mem`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

/-! ### Components of eigenvectors -/

section Eigen

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] {D : ι → Module.End K V} {T : Set V}
  (hD : ∀ i, ∀ t ∈ T, ∃ c : K, D i t = c • t)
include hD

/-- **Components of eigenvectors.** Let `D i` be finitely many operators, and let the space `V` be spanned by joint
eigenvectors. Let `A` and `B` be subspaces that are stable under the operators `D i`, and let `x` be a joint
eigenvector. If `X` is an element of `A` such that `X - x` belongs to `B`, then `A` also contains such an element that
is a joint eigenvector with the eigenvalues of `x`. -/
theorem exists_eigenvector_sub_mem [Finite ι] (hT : Submodule.span K T = ⊤) {A B : Submodule K V}
    (hA : ∀ i, ∀ v ∈ A, D i v ∈ A) (hB : ∀ i, ∀ v ∈ B, D i v ∈ B) {μ : ι → K} {x X : V} (hx : ∀ i, D i x = μ i • x)
    (hX : X ∈ A) (h : X - x ∈ B) : ∃ X' ∈ A, (∀ i, D i X' = μ i • X') ∧ X' - x ∈ B := by
  classical
  have := Fintype.ofFinite ι
  -- the operators commute, because they are diagonal on a spanning set
  have hcomm : ∀ i j v, D i (D j v) = D j (D i v) := fun i j v => by
    refine LinearMap.congr_fun (LinearMap.ext_on hT (f := D i ∘ₗ D j) (g := D j ∘ₗ D i) fun t ht => ?_) v
    obtain ⟨c, hc⟩ := hD i t ht
    obtain ⟨d, hd⟩ := hD j t ht
    simp only [LinearMap.comp_apply, hc, hd, map_smul]
    rw [smul_comm]
  have htop : ∀ i, ⨆ c, Module.End.eigenspace (D i) c = ⊤ := fun i => by
    rw [eq_top_iff, ← hT, Submodule.span_le]
    intro t ht
    obtain ⟨c, hc⟩ := hD i t ht
    exact Submodule.mem_iSup_of_mem c (Module.End.mem_eigenspace_iff.mpr hc)
  suffices H : ∀ s : Finset ι, ∃ X' ∈ A, (∀ i ∈ s, D i X' = μ i • X') ∧ X' - x ∈ B by
    obtain ⟨X', h1, h2, h3⟩ := H Finset.univ
    exact ⟨X', h1, fun i => h2 i (Finset.mem_univ i), h3⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨X, hX, fun i hi => absurd hi (Finset.notMem_empty i), h⟩
  | insert j s _ ih =>
    obtain ⟨Z, hZ, hZs, hZx⟩ := ih
    -- the joint eigenspace for the operators in `s`
    let E : Submodule K V := ⨅ i ∈ s, Module.End.eigenspace (D i) (μ i)
    have hE : ∀ v, v ∈ E ↔ ∀ i ∈ s, D i v = μ i • v := fun v => by
      simp only [E, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
    have hEj : ∀ v ∈ E, D j v ∈ E := fun v hv => (hE _).mpr fun i hi => by
      rw [hcomm, (hE v).mp hv i hi, map_smul]
    have key : ∀ P : Submodule K V, (∀ v ∈ P, D j v ∈ P) → P ⊓ E ≤ ⨆ c, P ⊓ E ⊓ Module.End.eigenspace (D j) c :=
      fun P hP =>
        VertexAlgebraTools.le_iSup_inf (D := fun _ : Unit => D j) (μ := fun c _ => c) (fun _ _ h => congrFun h ())
        (fun _ _ hx _ => Module.End.mem_eigenspace_iff.mp hx) (htop j) fun _ v hv => ⟨hP v hv.1, hEj v hv.2⟩
    have hxE : x ∈ E := (hE x).mpr fun i _ => hx i
    have hZE : Z ∈ E := (hE Z).mpr hZs
    obtain ⟨X', hX', y, hy, e⟩ := exists_component_add (Module.End.eigenspaces_iSupIndep (D j))
      (S₁ := fun c => A ⊓ E ⊓ Module.End.eigenspace (D j) c) (S₂ := fun c => B ⊓ E ⊓ Module.End.eigenspace (D j) c)
      (F := LinearMap.id) (Q := LinearMap.id) (fun _ _ hv => hv.2) (fun _ _ hv => hv.2) (key A (hA j) ⟨hZ, hZE⟩)
      (key B (hB j) ⟨neg_mem hZx, neg_mem (sub_mem hZE hxE)⟩) (i := μ j) (by
        change Z + -(Z - x) ∈ _
        rw [neg_sub, add_sub_cancel]
        exact Module.End.mem_eigenspace_iff.mpr (hx j))
    have e' : x = X' + y := by
      have e1 : Z + -(Z - x) = X' + y := e
      rwa [neg_sub, add_sub_cancel] at e1
    refine ⟨X', hX'.1.1, (Finset.forall_mem_insert _ _ _).mpr
      ⟨Module.End.mem_eigenspace_iff.mp hX'.2, (hE X').mp hX'.1.2⟩, ?_⟩
    rw [e', sub_add_cancel_left]
    exact neg_mem hy.1.1

end Eigen

/-! ### Exactness with ranks -/

/-- **Closed vectors of a degree different from zero are exact, with ranks**: if the rank of the closed vector `v` is
smaller than `k`, then `v = Qu`, where the rank of `u` is smaller than `k`. -/
theorem _root_.VertexAlgebraTools.LinearOPE.ExactnessData.exists_apply_eq_rankLT {K G : Type*} [Field K] [Algebra ℚ K]
    {D : LinearOPE K G}
    {Q₀ : Module.End K D.Voa} (X : ExactnessData D Q₀) {e : ℤ} (he : e ≠ 0) (k : ℕ) {v : D.Voa}
    (hk : v ∈ rankLT D X.r k) (hv : v ∈ degSpan D X.g e) (h0 : Q₀ v = 0) :
    ∃ u ∈ rankLT D X.r k, u ∈ degSpan D X.g (e - 1) ∧ Q₀ u = v :=
  exists_apply_eq_of_closed_rankLT X.lie X.rank X.der X.sq X.H X.lead_Q X.degree
    (fun _ _ hv => X.der.mem_degSpan X.degree X.degree_Q hv) X.degree_d X.degree_k X.n_one he k hk hv h0

namespace Hook

open CosetBound
open GeneralLinear (diagWt)

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {q : Fin n} {Ψ : K}

/-- **Closed vectors of a ghost number different from zero are exact, with ranks**, in the algebra of the hatted
currents and the ghosts `c`: if the rank of the closed vector `v` is smaller than `k`, then `v = du`, where the rank of
`u` is smaller than `k`. The rank of a generator of the conformal weight `h` is `2h - 1`. -/
theorem ext_exact_rankLT {m : ℤ} (hm : m ≠ 0) (k : ℕ) {v : ExtAlgebra p q Ψ} (hv : v ∈ extGhost p q Ψ m)
    (hk : v ∈ rankLT (extOPE p q Ψ) (extRank I q) k) (h : extDiff p q Ψ v = 0) :
    ∃ u ∈ extGhost p q Ψ (m - 1), u ∈ rankLT (extOPE p q Ψ) (extRank I q) k ∧ extDiff p q Ψ u = v := by
  obtain ⟨u, h1, h2, h3⟩ := (hookExactness p q Ψ).exists_apply_eq_rankLT hm k hk hv h
  exact ⟨u, h2, h1, h3⟩

variable (I q) in
omit [Fintype I] [DecidableEq I] in
/-- The rank of a generator of the affine algebra of `𝔭`: the rank of `Ê_rs` is `2(col r - col s) + 1`. -/
def negRank (x : Neg I q) : ℕ := extRank I q (.inl x)

omit [Fintype I] [DecidableEq I] in
/-- The rank of a generator of the affine algebra of `𝔭`, expressed by its degree. -/
theorem negRank_eq (x : Neg I q) : (negRank I q x : ℤ) = 1 - 2 * deg q x.1 := extRank_inl q x

/-- The inclusion of the affine algebra of `𝔭` preserves the ranks. -/
theorem negToExt_mem_rankLT {k : ℕ} {v : NegAlgebra p q Ψ} :
    negToExt p q Ψ v ∈ rankLT (extOPE p q Ψ) (extRank I q) k ↔ v ∈ rankLT (negOPE p q Ψ) (negRank I q) k :=
  (hom_injective_of_symbol (ρ := extRank I q) (j := .inl) (extOPE_isLie p q Ψ) (negOPE_isLie p q Ψ)
    (extOPE_isRank p q Ψ) Sum.inl_injective
    { lin := fun x y z hz => by
        have h1 := (negOPE p q Ψ).lin_par x y z hz
        have h := Finsupp.mem_support_iff.mp hz
        have h2 := deg_of_mem_support (K := K) p q (x := x.1) (y := y.1) (c := z.1) (Finsupp.mem_support_iff.mpr h)
        have hx := extRank_inl q x
        have hy := extRank_inl q y
        have hz := extRank_inl q z
        omega
      const := fun x y _ => Nat.add_pos_left (Nat.succ_pos _) _ }
    (fun _ => rfl) fun x => by rw [negToExt_gen, sub_self]; exact zero_mem _).2 k v

/-- **Closed vectors with a given leading term.** Let `x` be a vector of the affine algebra of `𝔭` such that the rank of
`dx` is smaller than `k`. Then there is a closed vector `X` such that the rank of `X - x` is smaller than `k`. -/
theorem exists_hookClosed_sub_mem {x : NegAlgebra p q Ψ} {k : ℕ}
    (hx : extDiff p q Ψ (negToExt p q Ψ x) ∈ rankLT (extOPE p q Ψ) (extRank I q) k) :
    ∃ X ∈ (hookClosed p q Ψ).carrier, X - x ∈ rankLT (negOPE p q Ψ) (negRank I q) k := by
  have h0 : negToExt p q Ψ x ∈ extGhost p q Ψ 0 := (range_negToExt p q Ψ).le ⟨x, rfl⟩
  obtain ⟨u, hu, huk, h⟩ := ext_exact_rankLT one_ne_zero k (by simpa using extDiff_mem_extGhost h0) hx
    (extDiff_extDiff p q Ψ _)
  rw [sub_self] at hu
  obtain ⟨z, rfl⟩ := (range_negToExt p q Ψ).ge hu
  refine ⟨x - z, (extDiff_negToExt p q Ψ).mp ?_, ?_⟩
  · rw [map_sub, map_sub, sub_eq_zero]; exact h.symm
  · rw [sub_sub_cancel_left]; exact neg_mem (negToExt_mem_rankLT.mp huk)

/-! ### Weights and charges -/

/-- The energy operator and the zero modes of the currents `Ê_aa`, `a ∈ I`, on the affine algebra of `𝔭`. -/
private def gradingOp (p : I → Parity) (q : Fin n) (Ψ : K) : Option I → Module.End K (NegAlgebra p q Ψ)
  | none => (hookWeight p q Ψ).energy
  | some a => prod (𝕜 := K) 0 (innerCurr p q Ψ (a, a))

/-- The words are eigenvectors of the energy operator and of the zero modes of the currents `Ê_aa`. -/
private theorem gradingOp_word (i : Option I) (l : List (Neg I q × ℤ)) : ∃ c : K,
    gradingOp p q Ψ i (Voa.word (negOPE p q Ψ) l) = c • Voa.word (negOPE p q Ψ) l := by
  rcases i with _ | a
  · exact ⟨_, (hookWeight p q Ψ).energy_word l⟩
  · refine ⟨((l.map fun x => diagWt (.inr a : Row n I) x.1.1).sum : ℤ), ?_⟩
    change prod (𝕜 := K) 0 (innerCurr p q Ψ (a, a)) _ = _
    have h0 : proj (𝕜 := K) Parity.even (innerCurr p q Ψ (a, a)) = innerCurr p q Ψ (a, a) := by
      have h := (innerCurr_hasOPE p q Ψ).homog (a, a)
      rwa [show (glOPE p (Ψ - 1 - sdim K p) 1).par (a, a) = Parity.even from Parity.add_self _] at h
    induction l with
    | nil => rw [Voa.word_nil, ← Voa.vac_eq, prod_vac_nonneg _ _ le_rfl]; simp
    | cons x l ih =>
      rw [Voa.word_cons, ← Voa.prod_gen, VertexAlgebraTools.even_deriv h0, ih, innerCurr_diag, map_smul,
        LinearMap.smul_apply, map_smul, ← add_smul, List.map_cons, List.sum_cons, Int.cast_add]

/-- **Closed vectors with a given leading term, a given weight and given charges.** Let `x` be a vector of the affine
algebra of `𝔭` of the conformal weight `w/2` that is an eigenvector of the zero modes of the currents `Ê_aa`, `a ∈ I`,
with the eigenvalues `χ a`. If the rank of `dx` is smaller than `k`, then there is a closed vector `X` with the same
weight and the same eigenvalues such that the rank of `X - x` is smaller than `k`. -/
theorem exists_hookClosed_sub_mem_of_eigen {x : NegAlgebra p q Ψ} {k w : ℕ} {χ : I → K}
    (hx : extDiff p q Ψ (negToExt p q Ψ x) ∈ rankLT (extOPE p q Ψ) (extRank I q) k)
    (hw : x ∈ (hookWeight p q Ψ).wtSpace w) (hχ : ∀ a, prod (𝕜 := K) 0 (innerCurr p q Ψ (a, a)) x = χ a • x) :
    ∃ X ∈ (hookClosed p q Ψ).carrier, X ∈ (hookWeight p q Ψ).wtSpace w ∧
      (∀ a, prod (𝕜 := K) 0 (innerCurr p q Ψ (a, a)) X = χ a • X) ∧
        X - x ∈ rankLT (negOPE p q Ψ) (negRank I q) k := by
  obtain ⟨X, hX, hXk⟩ := exists_hookClosed_sub_mem hx
  -- the two subspaces are stable under the energy operator and under the zero modes
  have hA : ∀ i, ∀ v ∈ (hookClosed p q Ψ).carrier, gradingOp p q Ψ i v ∈ (hookClosed p q Ψ).carrier := by
    rintro (_ | a) v hv
    · exact energy_mem_hookClosed hv
    · exact (hookClosed p q Ψ).prod_mem' 0 (innerCurr_mem p q Ψ (a, a)) hv
  have hB : ∀ i, ∀ v ∈ rankLT (negOPE p q Ψ) (negRank I q) k,
      gradingOp p q Ψ i v ∈ rankLT (negOPE p q Ψ) (negRank I q) k := fun i v hv => by
    refine (Submodule.span_le (p := (rankLT (negOPE p q Ψ) (negRank I q) k).comap (gradingOp p q Ψ i))).mpr ?_ hv
    rintro _ ⟨l, hl, hk, rfl⟩
    obtain ⟨c, hc⟩ := gradingOp_word (p := p) (q := q) (Ψ := Ψ) i l
    rw [SetLike.mem_coe, Submodule.mem_comap, hc]
    exact Submodule.smul_mem _ _ (word_mem_rankLT hl hk)
  have hx' : ∀ i, gradingOp p q Ψ i x = (i.elim (w : K) χ : K) • x := by
    rintro (_ | a)
    · exact (hookWeight p q Ψ).mem_wtSpace.mp hw
    · exact hχ a
  obtain ⟨X', h1, h2, h3⟩ := exists_eigenvector_sub_mem
    (T := {v | ∃ l : List (Neg I q × ℤ), (∀ x ∈ l, x.2 < 0) ∧ v = Voa.word (negOPE p q Ψ) l})
    (by rintro i _ ⟨l, -, rfl⟩; exact gradingOp_word i l) (Voa.span_word _) hA hB hx' hX hXk
  exact ⟨X', h1, (hookWeight p q Ψ).mem_wtSpace.mpr (h2 none), fun a => h2 (some a), h3⟩

/-- **Closed vectors whose leading term is a generator.** Let the leading part of the differential of the generator
`Ê_x` be zero. Then there is a closed vector `X` with the conformal weight and the charges of `Ê_x` such that the rank
of `X - Ê_x` is smaller than the rank of `Ê_x`. -/
theorem exists_hookClosed_gen (p : I → Parity) (Ψ : K) {x : Neg I q} (hx : lead K p q x = 0) :
    ∃ X ∈ (hookClosed p q Ψ).carrier, X ∈ (hookWeight p q Ψ).wtSpace ((hookWeight p q Ψ).wt x) ∧
      (∀ a, prod (𝕜 := K) 0 (innerCurr p q Ψ (a, a)) X = (diagWt (.inr a : Row n I) x.1 : K) • X) ∧
        X - Voa.gen (negOPE p q Ψ) x ∈ rankLT (negOPE p q Ψ) (negRank I q) (negRank I q x) := by
  refine exists_hookClosed_sub_mem_of_eigen ?_ ((hookWeight p q Ψ).mem_wtSpace.mpr ((hookWeight p q Ψ).energy_gen x))
    fun a => innerCurr_diag p q Ψ a x
  have h := extDiff_lead p q Ψ x
  rw [hx, map_zero, sub_zero] at h
  rw [negToExt_gen]
  exact h

omit [Fintype I] [DecidableEq I] in
/-- The matrix units `E_{n-1,a}`, `a ∈ I`, in the last row of the block belong to `𝔭`. -/
theorem deg_last (h : n - 1 < n) (a : I) : deg q ((.inl ⟨n - 1, h⟩ : Row n I), (.inr a : Row n I)) ≤ 0 := by
  have := q.2
  change ((q : ℕ) : ℤ) - ((n - 1 : ℕ) : ℤ) ≤ 0
  omega

omit [Fintype I] [DecidableEq I] in
/-- The matrix units `E_{a,0}`, `a ∈ I`, in the first column of the block belong to `𝔭`. -/
theorem deg_first (h : 0 < n) (a : I) : deg q ((.inr a : Row n I), (.inl ⟨0, h⟩ : Row n I)) ≤ 0 := by
  change ((0 : ℕ) : ℤ) - ((q : ℕ) : ℤ) ≤ 0
  omega

omit [DecidableEq I] [Algebra ℚ K] in
/-- The leading part of the differential of the currents `Ê_{n-1,a}`, `a ∈ I`, in the last row of the block is zero. -/
theorem lead_last (p : I → Parity) (h : n - 1 < n) (a : I) :
    lead K p q ⟨(.inl ⟨n - 1, h⟩, .inr a), deg_last h a⟩ = 0 := by
  rw [lead]
  dsimp only
  rw [sum_character_inl, dite_eq_right (by dsimp only; omega), smul_zero, (sum_character_inr _ a).2, sub_zero]

omit [DecidableEq I] [Algebra ℚ K] in
/-- The leading part of the differential of the currents `Ê_{a,0}`, `a ∈ I`, in the first column of the block is
zero. -/
theorem lead_first (p : I → Parity) (h : 0 < n) (a : I) :
    lead K p q ⟨(.inr a, .inl ⟨0, h⟩), deg_first h a⟩ = 0 := by
  rw [lead]
  dsimp only
  rw [(sum_character_inr _ a).1, smul_zero, sum_character_inl', ite_eq_right (lt_irrefl 0), sub_zero]

end Hook

end W1Infinity.BRST
