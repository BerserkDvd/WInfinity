module

public import VertexAlgebraTools.Representations.HighestVectors

import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Maps from irreducible families of operators

Let `e_x`, `x ∈ G`, be an irreducible family of operators on a space `V`, for example the matrix units in an irreducible
representation of `𝔤𝔩(I)`, and let `v ∈ V` be an extremal vector. This file constructs an injective map from `V` to a
space `V'` with operators `e'_x` that satisfy the same commutation relations.

* `SatisfiesRelations.exists_hom`: suppose that `v' ∈ V'` has the same properties as `v`, and that `v'` belongs to every
  nonzero invariant subspace of a given invariant subspace `T ∋ v'`. Then there is an injective linear map `f : V → T`
  with `f(e_x u) = e'_x f(u)` and `f(v) = v'`.
* `GlRep.IsLowest.exists_hom`: the case of an irreducible representation of `𝔤𝔩(I)` and of a lowest vector.

*Proof.* The smallest invariant subspace that contains `v'` is contained in `T`, and it is irreducible. So one can apply
the uniqueness theorem `SatisfiesRelations.exists_equiv`. This theorem needs a subspace that does not contain `v`,
contains the images of `v` under the matrix units `E_ab` with `a` before `b`, and is mapped to itself by them. For a
weight vector `v` this is the span of the eigenvectors of the operator `-∑ n(i) E_ii`, where `n(i)` is the position of
`i` in the order, whose eigenvalue is larger than the one of `v` by a positive integer. For `E_ab` raises the
eigenvalues by `n(b) - n(a)`. Here one uses that the field has characteristic zero.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open LinearOPE

/-! ### Families of operators -/

section Families

variable {K G V V' : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
  {c : G → G → K} {l : G → G → G →₀ K} {e : G → Module.End K V} {e' : G → Module.End K V'}

/-- **Maps from irreducible families.** Let `e` be an irreducible family of operators, and let `e'` be a family with the
same commutation relations. Some of the indices `x` are singled out (`low`). Let `v` and `v'` be eigenvectors of the
operators `e_x`, `e'_x` for all other indices, with the same eigenvalues. Let `N` be a subspace that does not contain
`v`, that contains the images of `v` under the operators `e_x` with an index in `low`, and that is mapped to itself by
these operators. Let `N'` be such a subspace for `v'` and the operators `e'_x`. Suppose that `v'` belongs to every
nonzero invariant subspace of the invariant subspace `T ∋ v'`. Then there is an injective linear map with values in `T`
that commutes with the operators and maps `v` to `v'`. -/
theorem SatisfiesRelations.exists_hom (he : SatisfiesRelations c l e) (he' : SatisfiesRelations c l e')
    (hirr : IrreducibleFamily e)
    (low : G → Prop) {χ : G → K} {v : V} {v' : V'} (hv : ∀ x, ¬low x → e x v = χ x • v)
    (hv' : ∀ x, ¬low x → e' x v' = χ x • v') {N : Submodule K V} {N' : Submodule K V'}
    (h1 : ∀ x, low x → e x v ∈ N) (h1' : ∀ x, low x → e' x v' ∈ N') (h2 : ∀ x, low x → ∀ n ∈ N, e x n ∈ N)
    (h2' : ∀ x, low x → ∀ n ∈ N', e' x n ∈ N') (hvN : v ∉ N) (hvN' : v' ∉ N') {T : Submodule K V'}
    (hT : IsInvariantUnder e' T) (hvT : v' ∈ T) (hcyc : ∀ S ≤ T, IsInvariantUnder e' S → S ≠ ⊥ → v' ∈ S) :
    ∃ f : V →ₗ[K] V', Function.Injective f ∧ (∀ x u, f (e x u) = e' x (f u)) ∧ f v = v' ∧ ∀ u, f u ∈ T := by
  -- the smallest invariant subspace that contains `v'` is irreducible
  let S := sInf {S : Submodule K V' | IsInvariantUnder e' S ∧ v' ∈ S}
  have hS : IsInvariantUnder e' S := fun x u hu => Submodule.mem_sInf.mpr fun U hU =>
    hU.1 x u (Submodule.mem_sInf.mp hu U hU)
  have hvS : v' ∈ S := Submodule.mem_sInf.mpr fun U hU => hU.2
  have hST : S ≤ T := sInf_le ⟨hT, hvT⟩
  let e'' : G → Module.End K S := fun x => (e' x).restrict (hS x)
  have he'' : SatisfiesRelations c l e'' := fun x y u => Subtype.ext <| by
    refine (he' x y u.1).trans ?_
    rw [Submodule.coe_add, Submodule.coe_smul, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
      Finsupp.sum, Finsupp.sum, Submodule.coe_sum]
    rfl
  have hirr' : IrreducibleFamily e'' := fun U hU => by
    by_cases hU0 : U = ⊥
    · exact Or.inl hU0
    · refine Or.inr (eq_top_iff.mpr fun u _ => ?_)
      have h3 : IsInvariantUnder e' (U.map S.subtype) := by
        rintro x _ ⟨w, hw, rfl⟩
        exact ⟨_, hU x w hw, rfl⟩
      have h4 : v' ∈ U.map S.subtype := hcyc _ ((Submodule.map_subtype_le S U).trans hST) h3 fun h5 =>
        hU0 (Submodule.map_injective_of_injective S.subtype_injective (h5.trans (Submodule.map_bot _).symm))
      obtain ⟨w, hw, h5⟩ := (sInf_le ⟨h3, h4⟩ : S ≤ U.map S.subtype) u.2
      rwa [← Subtype.ext h5]
  obtain ⟨f, hf, hfv⟩ := he.exists_equiv he'' hirr hirr' low (v' := ⟨v', hvS⟩) hv (fun x hx => Subtype.ext (hv' x hx))
    (N := N) (N' := N'.comap S.subtype) h1 h1' h2 (fun x hx n hn => h2' x hx n hn) hvN hvN'
  exact ⟨S.subtype ∘ₗ f.toLinearMap, S.subtype_injective.comp f.injective,
    fun x u => congrArg Subtype.val (hf x u), congrArg Subtype.val hfv, fun u => hST (f u).2⟩

end Families

/-! ### Representations of `𝔤𝔩(I)` -/

section Lowest

variable {K : Type*} [Field K] {I : Type*} [DecidableEq I] {p : I → Parity} {o : List I} {V : Type*} [AddCommGroup V]
  [Module K V] {e : I × I → Module.End K V} {w : I → ℤ} {v : V}

/-- The eigenvalues of the matrix units `E_ab`, `a` not before `b`, on a lowest vector: `E_aa` acts by the weight, and
the other ones annihilate the vector. -/
theorem lowest_eq_smul (ho : IsOrder o) (hw : ∀ i, e (i, i) v = (w i : K) • v)
    (hl : ∀ a b, o.idxOf b < o.idxOf a → e (a, b) v = 0) (x : I × I) (hx : ¬o.idxOf x.1 < o.idxOf x.2) :
    e x v = (if x.1 = x.2 then (w x.1 : K) else 0) • v := by
  obtain ⟨a, b⟩ := x
  by_cases h3 : a = b
  · subst h3; rw [hw, ite_eq_left rfl]
  · rw [hl a b ((ho.lt_or_lt h3).resolve_left hx), ite_eq_right h3, zero_smul]

/-- The operator `-∑ n(i) E_ii`, where `n(i)` is the position of `i` in the order `o`. -/
private def heightOp (o : List I) (e : I × I → Module.End K V) : Module.End K V :=
  -∑ i ∈ o.toFinset, (o.idxOf i : K) • e (i, i)

/-- The commutator of the operator `-∑ n(i) E_ii` with `E_ab` is `(n(b) - n(a)) E_ab`. -/
private theorem heightOp_comm (he : SatisfiesRelations (glSign K p) (glBracket p) e) (ho : IsOrder o) (a b : I) (u : V)
    :
    heightOp o e (e (a, b) u) = e (a, b) (heightOp o e u) + ((o.idxOf b : K) - o.idxOf a) • e (a, b) u := by
  have h1 : ∀ i, e (i, i) (e (a, b) u) = e (a, b) (e (i, i) u) +
      ((if i = a then (1 : K) else 0) - if i = b then 1 else 0) • e (a, b) u := fun i => by
    rw [he, glSign_of_eq p rfl, one_smul, linComb_glBracket, Parity.add_self, Parity.koszulSign_even_left, one_smul]
    congr 1
    by_cases h2 : i = a <;> by_cases h3 : i = b
    · subst h2; subst h3; simp
    · subst h2; simp [h3, Ne.symm h3]
    · subst h3; simp [h2]
    · simp [h2, h3, Ne.symm h3]
  simp only [heightOp, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply, h1, map_neg, map_sum, map_smul,
    smul_add, Finset.sum_add_distrib, smul_smul, ← Finset.sum_smul, mul_sub, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', List.mem_toFinset, ho.mem, ite_true]
  module

variable [CharZero K]

/-- **A subspace that does not contain a weight vector.** Let `v ≠ 0` be a weight vector for operators with the
commutation relations of the matrix units. There is a subspace that does not contain `v`, contains all `E_ab v` with `a`
before `b`, and is mapped to itself by these matrix units. -/
private theorem exists_notMem (he : SatisfiesRelations (glSign K p) (glBracket p) e) (ho : IsOrder o)
    (hw : ∀ i, e (i, i) v = (w i : K) • v) (h0 : v ≠ 0) : ∃ N : Submodule K V, v ∉ N ∧
      (∀ x : I × I, o.idxOf x.1 < o.idxOf x.2 → e x v ∈ N) ∧
        ∀ x : I × I, o.idxOf x.1 < o.idxOf x.2 → ∀ u ∈ N, e x u ∈ N := by
  -- the eigenvalue of `v`, and the eigenspaces for the larger eigenvalues
  set H := heightOp o e with hH
  let h : K := -∑ i ∈ o.toFinset, (o.idxOf i : K) * w i
  have hv : H v = h • v := by
    simp only [hH, h, heightOp, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply, hw, smul_smul, neg_smul,
      Finset.sum_smul]
  let N : Submodule K V := ⨆ m : ℕ, H.eigenspace (h + ((m + 1 : ℕ) : K))
  have hN : ∀ {u : V} {m : ℕ}, m ≠ 0 → H u = (h + (m : K)) • u → u ∈ N := fun {u m} hm hu => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    exact Submodule.mem_iSup_of_mem m (Module.End.mem_eigenspace_iff.mpr hu)
  have hraise : ∀ (x : I × I), o.idxOf x.1 < o.idxOf x.2 → ∀ {u : V} {m : ℕ}, H u = (h + (m : K)) • u → e x u ∈ N :=
    fun x hx {u m} hu => by
      refine hN (m := m + (o.idxOf x.2 - o.idxOf x.1)) (by omega) ?_
      rw [hH, heightOp_comm he ho, ← hH, hu, map_smul, ← add_smul, Nat.cast_add, Nat.cast_sub hx.le, add_assoc]
  refine ⟨N, fun h1 => h0 ?_, fun x hx => hraise x hx (m := 0) (by rw [hv, Nat.cast_zero, add_zero]),
    fun x hx u hu => ?_⟩
  · -- eigenvectors for different eigenvalues are linearly independent
    refine (Submodule.disjoint_def.mp (H.eigenspaces_iSupIndep h)) v (Module.End.mem_eigenspace_iff.mpr hv) ?_
    refine (iSup_le fun m => ?_ : N ≤ _) h1
    refine le_iSup₂_of_le (f := fun j (_ : j ≠ h) => H.eigenspace j) (h + ((m + 1 : ℕ) : K)) (fun e => ?_) le_rfl
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m) (add_eq_left.mp e)
  · refine (iSup_le fun m u hu => ?_ : N ≤ N.comap (e x)) hu
    exact hraise x hx (Module.End.mem_eigenspace_iff.mp hu)

variable {J : Type*} {ρ : GlRep K p J} {v : J →₀ K}

/-- **Maps from an irreducible representation of `𝔤𝔩(I)`.** Let `v` be a lowest vector of the irreducible representation
`ρ` for the order `o`, with the weight `w`. Let `e'` be operators on a space `V'` with the commutation relations of the
matrix units, and let `v' ≠ 0` be a vector in `V'` with the weight `w` that is annihilated by the matrix units `E_ab`
with `a` after `b`. Suppose that `v'` belongs to every nonzero invariant subspace of the invariant subspace `T ∋ v'`.
Then there is an injective equivariant linear map from `ρ` to `T` that maps `v` to `v'`. -/
theorem GlRep.IsLowest.exists_hom (hv : ρ.IsLowest o w v) (hρ : ρ.IsIrreducible) (ho : IsOrder o) {V' : Type*}
    [AddCommGroup V'] [Module K V'] {e' : I × I → Module.End K V'}
      (he' : SatisfiesRelations (glSign K p) (glBracket p) e')
    {v' : V'} (h0 : v' ≠ 0) (hw : ∀ i, e' (i, i) v' = (w i : K) • v')
    (hl : ∀ a b, o.idxOf b < o.idxOf a → e' (a, b) v' = 0) {T : Submodule K V'} (hT : IsInvariantUnder e' T)
      (hvT : v' ∈ T)
    (hcyc : ∀ S ≤ T, IsInvariantUnder e' S → S ≠ ⊥ → v' ∈ S) :
    ∃ f : (J →₀ K) →ₗ[K] V', Function.Injective f ∧ (∀ x u, f (ρ.op x u) = e' x (f u)) ∧ f v = v' ∧
      ∀ u, f u ∈ T := by
  obtain ⟨N, h1, h2, h3⟩ := exists_notMem ρ.satisfies_op ho hv.weight hv.ne_zero
  obtain ⟨N', h1', h2', h3'⟩ := exists_notMem he' ho hw h0
  exact ρ.satisfies_op.exists_hom he' hρ.family (fun x => o.idxOf x.1 < o.idxOf x.2)
    (lowest_eq_smul ho hv.weight fun a b hab => ho.pairwise_iff.mp hv.lower b a hab) (lowest_eq_smul ho hw hl)
    h2 h2' h3 h3' h1 h1' hT hvT hcyc

end Lowest

end VertexAlgebraTools
