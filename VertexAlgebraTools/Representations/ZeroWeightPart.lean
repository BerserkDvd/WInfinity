module

public import VertexAlgebraTools.Representations.Existence
public import VertexAlgebraTools.LeadingTerms.GeneratorHomotopies

import VertexAlgebraTools.Representations.BlockDiagonal
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The part of a representation with the weight zero for some of the indices

Let the index set of `𝔤𝔩(I)` be decomposed, `I = I₁ ⊔ I₂`, and let `ρ` be a representation of `𝔤𝔩(I)` with a weight
basis. The basis vectors whose weights are zero for all indices in `I₂` span a representation of `𝔤𝔩(I₁)`, the *zero
part* `ρ.zeroPart e hp`. The interesting case is that all weights of `ρ` are `≤ 0`. For example, the representations of
contravariant type have this property (`IsContravariant.wt_nonpos`).

* `act_inr_of_isZeroAt`: if all weights are `≤ 0`, then the matrix units `E_ab` with `a ∈ I₂` annihilate the zero part.
* `IsIrreducible.zeroPart`: if `ρ` is irreducible and all weights are `≤ 0`, then the zero part is irreducible or it has
  no basis vectors.
* `IsContravariant.zeroPart`: **if `ρ` has the contravariant type `l`, and if `l` belongs to the hook of `I₁`, then the
  zero part has the contravariant type `l`.**

Now let `I₂` consist of pairs of an even index `i_t` and an odd index `o_t`, `t ∈ T`. Let `x = ∑_t E_{i_t o_t}`. This is
an odd element of `𝔤𝔩(I)` with `x² = 0`.

* `pairHomotopy`: a homotopy for the differential `x` on `ρ` that eliminates the basis vectors that do not belong to the
  zero part. It is defined for all representations with weights `≤ 0`.
* `ker_pairOp`, `disjoint_range_pairOp`: **the cohomology of `x` on `ρ` is the zero part**, if all weights are `≤ 0`.
  That is, the kernel of `x` is the direct sum of the zero part and of the image of `x`.

*Proofs.* *Irreducibility.* Let `S ≠ 0` be an invariant subspace of the zero part. The matrix units `E_ab` with
`a ∈ I₁`, `b ∈ I₂` map every vector to vectors without a component in the zero part, and all other matrix units map `S`
to itself. So by the triangular decomposition (`SatisfiesRelations.eq_top`) the vectors whose component in the zero part
belongs to `S` are the whole space. *Type.* Take an order of `I` in which `I₂` comes last. Nothing is left of `l` after
the indices in `I₁`. So the lowest vector for this order has the weight zero for the indices in `I₂`. *Homotopy.* Let
`y = ∑_t E_{o_t i_t}`. Then `xy + yx = h` with `h = ∑_t (E_{i_t i_t} + E_{o_t o_t})`. The operator `h` commutes with `x`
and `y`. It multiplies a basis vector by the sum of its weights for the indices in `I₂`, and this number is zero only on
the zero part. So one can take `y/h` on the other basis vectors.

*Sources.* If `I₂` consists of the last odd indices, the zero part is given by the truncation functor of S.-J. Cheng,
W. Wang and R. B. Zhang, arXiv:math/0409016, Definition 3.4. The cohomology of `x` is the functor of M. Duflo and
V. Serganova, arXiv:math/0507198. For its values on covariant representations see T. Heidersdorf,
arXiv:1406.0444, Proposition 7.3.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.GlRep

open LinearOPE

/-! ### The zero part -/

section ZeroPart

variable {K : Type*} [Field K] [Algebra ℚ K] {I I₁ I₂ : Type*} [DecidableEq I] [DecidableEq I₁] {p : I → Parity}
  {p₁ : I₁ → Parity} {J : Type*} (ρ : GlRep K p J) (e : I₁ ⊕ I₂ ≃ I)

/-- The weights of the basis vector `j` for the indices in `I₂` are zero. -/
def IsZeroAt (j : J) : Prop := ∀ a, ρ.wt j (e (.inr a)) = 0

omit [DecidableEq I₁] in
/-- The matrix units of `𝔤𝔩(I₁)` do not change the weights for the indices in `I₂`. So they preserve the span of the
basis vectors for which these weights are zero. -/
theorem isZeroAt_of_act_ne_zero {x : I₁ × I₁} {j i : J} (hj : ρ.IsZeroAt e j)
    (h : ρ.act (e (.inl x.1), e (.inl x.2)) j i ≠ 0) : ρ.IsZeroAt e i := fun a => by
  have : CharZero K := algebraRat.charZero K
  have h1 := ρ.wt_eq h (e (.inr a))
  have h2 : ∀ r : I₁, e (.inr a) ≠ e (.inl r) := fun r h => Sum.inr_ne_inl (e.injective h)
  rwa [ite_eq_right (h2 _), ite_eq_right (h2 _), add_zero, sub_zero, hj a] at h1

/-- **The zero part**: the representation of `𝔤𝔩(I₁)` on the span of the basis vectors whose weights are zero for all
indices in `I₂`. The parities of these basis vectors and their weights for the indices in `I₁` are those in `ρ`. -/
def zeroPart (hp : ∀ i, p (e (.inl i)) = p₁ i) : GlRep K p₁ {j // ρ.IsZeroAt e j} :=
  ((ρ.restrict (e := e ∘ Sum.inl) (e.injective.comp Sum.inl_injective)).ofSet (P := ρ.IsZeroAt e)
    fun _ _ _ hj h => ρ.isZeroAt_of_act_ne_zero e hj h).changeParity fun a b => congrArg₂ _ (hp a) (hp b)

variable (hp : ∀ i, p (e (.inl i)) = p₁ i)

/-- **The inclusion of the zero part** commutes with the matrix units of `𝔤𝔩(I₁)`. -/
theorem setIncl_zeroPart_op (x : I₁ × I₁) (u : {j // ρ.IsZeroAt e j} →₀ K) :
    setIncl K _ ((ρ.zeroPart e hp).op x u) = ρ.op (e (.inl x.1), e (.inl x.2)) (setIncl K _ u) :=
  (isHom_setIncl (ρ.restrict (e := e ∘ Sum.inl) (e.injective.comp Sum.inl_injective)) (P := ρ.IsZeroAt e)
    fun _ _ _ hj h => ρ.isZeroAt_of_act_ne_zero e hj h).map_op x u

/-- The action of the matrix units on the basis vectors of the zero part. -/
theorem mapDomain_zeroPart_act (x : I₁ × I₁) (j : {j // ρ.IsZeroAt e j}) :
    ((ρ.zeroPart e hp).act x j).mapDomain Subtype.val = ρ.act (e (.inl x.1), e (.inl x.2)) j := by
  have h := ρ.setIncl_zeroPart_op e hp x (Finsupp.single j 1)
  rwa [op_single, one_smul, setIncl_single, op_single, one_smul] at h

omit [DecidableEq I₁] in
/-- **If all weights are `≤ 0`, then the matrix units `E_ab` with `a ∈ I₂` annihilate the zero part.** -/
theorem act_inr_of_isZeroAt (hw : ∀ j i, ρ.wt j i ≤ 0) {j : J} (hj : ρ.IsZeroAt e j) (a : I₂) (b : I) :
    ρ.act (e (.inr a), b) j = 0 := by
  have : CharZero K := algebraRat.charZero K
  by_cases hb : b = e (.inr a)
  · rw [hb, ρ.act_diag, hj a, Int.cast_zero, Finsupp.single_zero]
  · ext i
    by_contra h
    have h1 := ρ.wt_eq h (e (.inr a))
    have h2 := hw i (e (.inr a))
    rw [hj a, ite_eq_left rfl, ite_eq_right (Ne.symm hb)] at h1
    omega

variable {ρ e}

omit [DecidableEq I₁] in
/-- The matrix units `E_ab` with `a ∈ I₂` annihilate the vectors of the zero part, if all weights are `≤ 0`. -/
private theorem op_inr_setIncl (hw : ∀ j i, ρ.wt j i ≤ 0) (a : I₂) (b : I) (u : {j // ρ.IsZeroAt e j} →₀ K) :
    ρ.op (e (.inr a), b) (setIncl K _ u) = 0 := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
  | single j c => rw [setIncl_single, op_single, ρ.act_inr_of_isZeroAt e hw j.2, smul_zero]

/-- **The zero part of an irreducible representation is irreducible**, if all weights are `≤ 0` and if there is a basis
vector whose weights for the indices in `I₂` are zero. -/
theorem IsIrreducible.zeroPart (hρ : ρ.IsIrreducible) (hw : ∀ j i, ρ.wt j i ≤ 0) (h0 : ∃ j, ρ.IsZeroAt e j) :
    (ρ.zeroPart e hp).IsIrreducible := by
  classical
  have : CharZero K := algebraRat.charZero K
  obtain ⟨j₀, hj₀⟩ := h0
  refine ⟨⟨j₀, hj₀⟩, fun S hS => ?_⟩
  by_cases h0 : S = ⊥
  · exact Or.inl h0
  refine Or.inr ?_
  -- the vectors whose component in the zero part belongs to `S` are all vectors
  have h1 : S.comap (setProj K (ρ.IsZeroAt e)) = ⊤ := by
    refine ρ.satisfies_op.eq_top hρ.family (fun x => (∃ i, x.1 = e (.inl i)) ∧ ∃ a, x.2 = e (.inr a))
      (W := S.map (setIncl K (ρ.IsZeroAt e))) ?_ ?_ ?_ ?_
    · rintro ⟨r, s⟩ hx _ ⟨u, hu, rfl⟩
      obtain ⟨r, rfl⟩ := e.surjective r
      obtain ⟨s, rfl⟩ := e.surjective s
      rcases r with r | a
      · rcases s with s | b
        · exact ⟨_, hS (r, s) u hu, ρ.setIncl_zeroPart_op e hp (r, s) u⟩
        · exact absurd ⟨⟨r, rfl⟩, b, rfl⟩ hx
      · rw [op_inr_setIncl hw]
        exact zero_mem _
    · rintro ⟨r, s⟩ ⟨⟨i, rfl⟩, a, rfl⟩ v -
      -- the matrix unit lowers the weight for the index `a`
      have h2 : setProj K (ρ.IsZeroAt e) (ρ.op (e (.inl i), e (.inr a)) v) = 0 := by
        ext ⟨j, hj⟩
        by_contra h
        obtain ⟨k, -, hk⟩ := ρ.exists_of_op_apply_ne_zero h
        have h3 := ρ.wt_eq hk (e (.inr a))
        have h4 := hw k (e (.inr a))
        rw [hj a, ite_eq_right (fun h => Sum.inr_ne_inl (e.injective h)), ite_eq_left rfl] at h3
        omega
      rw [Submodule.mem_comap, h2]
      exact zero_mem _
    · rintro _ ⟨u, hu, rfl⟩
      rw [Submodule.mem_comap, setProj_setIncl]
      exact hu
    · refine fun h => h0 ((Submodule.eq_bot_iff S).mpr fun u hu => setIncl_injective ?_)
      rw [map_zero]
      exact (Submodule.mem_bot K).mp (h ▸ Submodule.mem_map_of_mem hu)
  refine eq_top_iff.mpr fun u _ => ?_
  have h2 : setIncl K (ρ.IsZeroAt e) u ∈ S.comap (setProj K (ρ.IsZeroAt e)) := h1 ▸ Submodule.mem_top
  rwa [Submodule.mem_comap, setProj_setIncl] at h2

end ZeroPart

/-! ### Representations of contravariant type -/

section Types

universe u

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type u} [DecidableEq I] [Fintype I] {p : I → Parity} {J : Type*}
  {ρ : GlRep K p J} {l : YoungDiagram}

/-- **The weights of a representation of contravariant type are not positive.** -/
theorem IsContravariant.wt_nonpos (h : ρ.IsContravariant l) (j : J) (i : I) : ρ.wt j i ≤ 0 := by
  have : CharZero K := algebraRat.charZero K
  exact neg_nonneg.mp ((isContravariant_iff.mp h).wt_nonneg j i)

variable {I₁ I₂ : Type*} [DecidableEq I₁] [Fintype I₁] [Fintype I₂] {p₁ : I₁ → Parity} {e : I₁ ⊕ I₂ ≃ I}
  (hp : ∀ i, p (e (.inl i)) = p₁ i)

/-- **The zero part of a representation of contravariant type `l`** has the contravariant type `l`, if the diagram `l`
belongs to the hook of the smaller index set. -/
theorem IsContravariant.zeroPart (h : ρ.IsContravariant l) (hl : InHook p₁ l) :
    (ρ.zeroPart e hp).IsContravariant l := by
  classical
  have : CharZero K := algebraRat.charZero K
  have hinj : Function.Injective (e ∘ Sum.inl : I₁ → I) := e.injective.comp Sum.inl_injective
  have hp' : p ∘ e ∘ Sum.inl = p₁ := funext hp
  -- an order in which the indices in `I₁` come first
  have ho₁ := isOrder_evenOdd p₁
  set o₁ := evenOdd p₁
  set o₂ : List I₂ := Finset.univ.toList
  have ho : IsOrder (o₁.map (e ∘ Sum.inl) ++ o₂.map (e ∘ Sum.inr)) :=
    isOrder_joinOrder e.symm ho₁ ⟨Finset.nodup_toList _, fun a => Finset.mem_toList.mpr (Finset.mem_univ a)⟩
  obtain ⟨-, v, hv⟩ := h.exists_isLowest ho
  -- nothing is left of the diagram after these indices
  have h1 : diagramRest p l (o₁.map (e ∘ Sum.inl)) = ⊥ := by
    rw [diagramRest_map, hp']
    exact (diagramRest_eq_bot_iff_inHook ho₁).mpr hl
  have h2 : ∀ a : I₂, diagramReading p l (o₁.map (e ∘ Sum.inl) ++ o₂.map (e ∘ Sum.inr)) (e (.inr a)) = 0 := fun a => by
    rw [diagramReading_append_right p (fun h => by
      obtain ⟨i, -, h⟩ := List.mem_map.mp h
      exact Sum.inl_ne_inr (e.injective h)), h1, diagramReading_bot]
  -- so the lowest vector belongs to the zero part
  have h3 : ∀ j, v j ≠ 0 → ρ.IsZeroAt e j := fun j hj a => by
    rw [hasWeight_iff.mp hv.weight j hj]
    exact (congrArg (fun n : ℕ => -(n : ℤ)) (h2 a)).trans neg_zero
  have h4 : setIncl K (ρ.IsZeroAt e) (setProj K (ρ.IsZeroAt e) v) = v :=
    setIncl_setProj fun j hj => by_contra fun h => hj (h3 j h)
  set u := setProj K (ρ.IsZeroAt e) v
  have hu : u ≠ 0 := fun h => hv.ne_zero (by rw [← h4, h, map_zero])
  obtain ⟨⟨j, hj⟩, -⟩ := Finsupp.ne_iff.mp hu
  refine ⟨h.1.zeroPart hp h.wt_nonpos ⟨j, hj⟩, o₁, ho₁, (diagramRest_eq_bot_iff_inHook ho₁).mpr hl, u, hu, fun i => ?_,
    ?_⟩
  · refine setIncl_injective ?_
    have h5 := (diagramReading_append_left p (List.mem_map.mpr ⟨i, ho₁.mem i, rfl⟩) l (o₂.map (e ∘ Sum.inr))).trans
      (diagramReading_map p hinj l o₁ i)
    rw [hp'] at h5
    rw [setIncl_zeroPart_op, h4, map_smul, h4, hv.weight]
    exact congrArg (fun n : ℕ => (((-(n : ℤ) : ℤ)) : K) • v) h5
  · have h5 := (List.pairwise_append.mp hv.lower).1
    rw [List.pairwise_map] at h5
    refine h5.imp fun {a b} h6 => setIncl_injective ?_
    rw [setIncl_zeroPart_op, h4, map_zero]
    exact h6

end Types

/-! ### The homotopy for pairs of indices -/

section Pairs

variable {K : Type*} [Field K] [Algebra ℚ K] {I I₁ T : Type*} [DecidableEq I] [Fintype T] {p : I → Parity} {J : Type*}
  (ρ : GlRep K p J) (e : I₁ ⊕ (T ⊕ T) ≃ I)

/-- The operator of the odd element `x = ∑_t E_{i_t o_t}`, where `i_t` and `o_t` are the indices that belong to the
first and to the second copy of `t`. -/
def pairOp : Module.End K (J →₀ K) := ∑ t : T, ρ.op (e (.inr (.inl t)), e (.inr (.inr t)))

/-- The operator of the odd element `y = ∑_t E_{o_t i_t}`. -/
def pairOp' : Module.End K (J →₀ K) := ∑ t : T, ρ.op (e (.inr (.inr t)), e (.inr (.inl t)))

/-- The sum of the weights of a basis vector for the additional indices `i_t` and `o_t`, `t ∈ T`. -/
def pairWeight (j : J) : ℤ := ∑ t : T, (ρ.wt j (e (.inr (.inl t))) + ρ.wt j (e (.inr (.inr t))))

omit [Algebra ℚ K] in
/-- The value of the operator of `x` on a basis vector. -/
theorem pairOp_single (j : J) (c : K) : ρ.pairOp e (Finsupp.single j c) =
    c • ∑ t : T, ρ.act (e (.inr (.inl t)), e (.inr (.inr t))) j := by
  rw [pairOp, LinearMap.sum_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun t _ => ρ.op_single _ _ _

variable {ρ e}

omit [Algebra ℚ K] in
/-- A basis vector that occurs in the image of the basis vector `j` under a sum of matrix units occurs in the image of
`j` under one of them. -/
private theorem exists_of_mem_sum {j c : J} {x : T → I × I}
    (h : c ∈ ((∑ t, ρ.op (x t)) (Finsupp.single j 1)).support) : ∃ t, c ∈ (ρ.act (x t) j).support := by
  by_contra hne
  refine Finsupp.mem_support_iff.mp h ?_
  rw [LinearMap.sum_apply, Finset.sum_apply']
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [op_single, one_smul]
  exact Finsupp.notMem_support_iff.mp fun h1 => hne ⟨t, h1⟩

/-- If all weights are `≤ 0`, the operator of `x` annihilates the zero part. -/
private theorem pairOp_setIncl (hw : ∀ j i, ρ.wt j i ≤ 0) (u : {j // ρ.IsZeroAt e j} →₀ K) :
    ρ.pairOp e (setIncl K _ u) = 0 := by
  rw [pairOp, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun t _ => op_inr_setIncl hw _ _ u

omit [Algebra ℚ K] in
/-- If all weights are `≤ 0`, then the sum of the weights of a basis vector for the additional indices is zero if and
only if the basis vector belongs to the zero part. -/
private theorem pairWeight_eq_zero_iff (hw : ∀ j i, ρ.wt j i ≤ 0) {j : J} : ρ.pairWeight e j = 0 ↔ ρ.IsZeroAt e j := by
  constructor
  · intro h
    have h1 := (Finset.sum_eq_zero_iff_of_nonpos fun t _ => add_nonpos (hw j _) (hw j _)).mp h
    rintro (t | t)
    · have h2 := h1 t (Finset.mem_univ t)
      have h3 := hw j (e (.inr (.inl t)))
      have h4 := hw j (e (.inr (.inr t)))
      omega
    · have h2 := h1 t (Finset.mem_univ t)
      have h3 := hw j (e (.inr (.inl t)))
      have h4 := hw j (e (.inr (.inr t)))
      omega
  · exact fun h => Finset.sum_eq_zero fun t _ => by rw [h, h, add_zero]

variable (h₀ : ∀ t, p (e (.inr (.inl t))) = Parity.even) (h₁ : ∀ t, p (e (.inr (.inr t))) = Parity.odd)
include h₀ h₁

/-- The square of the operator of `x` is zero, because the matrix units `E_{i_t o_t}` are odd and anticommute. -/
theorem pairOp_pairOp (v : J →₀ K) : ρ.pairOp e (ρ.pairOp e v) = 0 := by
  classical
  have : CharZero K := algebraRat.charZero K
  -- the matrix units anticommute
  have h1 : ∀ s t : T, ρ.op (e (.inr (.inl s)), e (.inr (.inr s))) (ρ.op (e (.inr (.inl t)), e (.inr (.inr t))) v) =
      -ρ.op (e (.inr (.inl t)), e (.inr (.inr t))) (ρ.op (e (.inr (.inl s)), e (.inr (.inr s))) v) := fun s t => by
    have h2 : ∀ s t : T, e (.inr (.inr s)) ≠ e (.inr (.inl t)) := fun s t h =>
      Sum.inr_ne_inl (Sum.inr_injective (e.injective h))
    rw [ρ.op_op, glSign]
    dsimp only
    rw [ite_eq_right (h2 s t), ite_eq_right (h2 t s), h₀, h₁, h₀, h₁, smul_zero, sub_zero, add_zero,
      show (Parity.even + Parity.odd : Parity) = Parity.odd from rfl, Parity.koszulSign_odd_odd, neg_one_smul]
  have h2 : ρ.pairOp e (ρ.pairOp e v) = -ρ.pairOp e (ρ.pairOp e v) := by
    simp only [pairOp, LinearMap.sum_apply, map_sum]
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun t _ => h1 _ _
  have h3 : (2 : K) • ρ.pairOp e (ρ.pairOp e v) = 0 := by
    rw [two_smul]
    nth_rw 1 [h2]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp h3).resolve_left two_ne_zero

omit [Algebra ℚ K] in
/-- The anticommutator of the operators of `x` and `y` multiplies a basis vector by the sum of its weights for the
additional indices. -/
private theorem pairOp_anticomm (j : J) : ρ.pairOp e (ρ.pairOp' e (Finsupp.single j 1)) +
    ρ.pairOp' e (ρ.pairOp e (Finsupp.single j 1)) = (ρ.pairWeight e j : K) • Finsupp.single j 1 := by
  classical
  have h1 : ∀ (s t : T) (v : J →₀ K),
      ρ.op (e (.inr (.inl s)), e (.inr (.inr s))) (ρ.op (e (.inr (.inr t)), e (.inr (.inl t))) v) +
        ρ.op (e (.inr (.inr t)), e (.inr (.inl t))) (ρ.op (e (.inr (.inl s)), e (.inr (.inr s))) v) =
      if s = t then ρ.op (e (.inr (.inl s)), e (.inr (.inl s))) v + ρ.op (e (.inr (.inr s)), e (.inr (.inr s))) v
        else 0 := fun s t v => by
    have h2 : (e (.inr (.inr s)) = e (.inr (.inr t))) = (s = t) := by
      rw [e.injective.eq_iff, Sum.inr_injective.eq_iff, Sum.inr_injective.eq_iff]
    have h3 : (e (.inr (.inl t)) = e (.inr (.inl s))) = (s = t) := by
      rw [e.injective.eq_iff, Sum.inr_injective.eq_iff, Sum.inl_injective.eq_iff]
      exact propext eq_comm
    rw [ρ.op_op, glSign]
    dsimp only
    rw [h₀, h₁, h₀, h₁, show (Parity.even + Parity.odd : Parity) = Parity.odd from rfl,
      show (Parity.odd + Parity.even : Parity) = Parity.odd from rfl, Parity.koszulSign_odd_odd, neg_one_smul,
      neg_one_smul]
    simp only [h2, h3]
    by_cases h : s = t
    · subst h
      simp only [ite_true]
      abel
    · simp only [ite_eq_right h, neg_zero, sub_zero, add_zero, neg_add_cancel]
  simp only [pairOp, pairOp', LinearMap.sum_apply, map_sum]
  rw [Finset.sum_comm (f := fun t s => ρ.op (e (.inr (.inl s)), e (.inr (.inr s)))
    (ρ.op (e (.inr (.inr t)), e (.inr (.inl t))) (Finsupp.single j 1))), ← Finset.sum_add_distrib, pairWeight,
    Int.cast_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun t _ => h1 s t _, Finset.sum_ite_eq,
    ite_eq_left (Finset.mem_univ s), op_single, op_single, act_diag, act_diag, one_smul, one_smul, Int.cast_add,
    add_smul, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one, mul_one]

omit h₀ h₁ in
/-- The operator of `x` preserves the sum of the weights for the additional indices. -/
private theorem pairWeight_of_mem {j c : J} (h : c ∈ (ρ.pairOp e (Finsupp.single j 1)).support) :
    ρ.pairWeight e c = ρ.pairWeight e j := by
  have : CharZero K := algebraRat.charZero K
  obtain ⟨t, ht⟩ := exists_of_mem_sum h
  have h1 := ρ.wt_eq (Finsupp.mem_support_iff.mp ht)
  have h2 : ∀ s, ρ.wt c (e (.inr (.inl s))) + ρ.wt c (e (.inr (.inr s))) =
      ρ.wt j (e (.inr (.inl s))) + ρ.wt j (e (.inr (.inr s))) := fun s => by
    have h3 : e (.inr (.inl s)) ≠ e (.inr (.inr t)) := fun h => Sum.inl_ne_inr (Sum.inr_injective (e.injective h))
    have h4 : e (.inr (.inr s)) ≠ e (.inr (.inl t)) := fun h => Sum.inr_ne_inl (Sum.inr_injective (e.injective h))
    rw [h1, h1, ite_eq_right h3, ite_eq_right h4]
    by_cases h : s = t
    · rw [h, ite_eq_left rfl, ite_eq_left rfl]
      ring
    · rw [ite_eq_right fun h5 => h (Sum.inl_injective (Sum.inr_injective (e.injective h5))),
        ite_eq_right fun h5 => h (Sum.inr_injective (Sum.inr_injective (e.injective h5)))]
      ring
  exact Finset.sum_congr rfl fun s _ => h2 s

/-- **The homotopy for the differential** `x` on a representation whose weights are `≤ 0`. It eliminates the basis
vectors that do not belong to the zero part. -/
def pairHomotopy (hw : ∀ j i, ρ.wt j i ≤ 0) : AddHomotopy K ρ.par fun j => ¬ρ.IsZeroAt e j :=
  have hd : ∀ v, Finsupp.linearCombination K (fun j => ρ.pairOp e (Finsupp.single j 1)) v = ρ.pairOp e v := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero]
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | single j c =>
      rw [Finsupp.linearCombination_single, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hn : ∀ j, letterAnticomm (fun j => ρ.pairOp e (Finsupp.single j 1))
      (fun j => (ρ.pairWeight e j : K)⁻¹ • ρ.pairOp' e (Finsupp.single j 1)) j =
        ((ρ.pairWeight e j : K)⁻¹ * ρ.pairWeight e j) • Finsupp.single j 1 := fun j => by
    have h1 : Finsupp.linearCombination K (fun j => (ρ.pairWeight e j : K)⁻¹ • ρ.pairOp' e (Finsupp.single j 1))
        (ρ.pairOp e (Finsupp.single j 1)) =
          (ρ.pairWeight e j : K)⁻¹ • ρ.pairOp' e (ρ.pairOp e (Finsupp.single j 1)) := by
      conv_rhs => rw [← Finsupp.sum_single (ρ.pairOp e (Finsupp.single j 1)), map_finsuppSum, Finsupp.smul_sum]
      rw [Finsupp.linearCombination_apply]
      refine Finsupp.sum_congr fun c hc => ?_
      rw [pairWeight_of_mem hc, smul_comm, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [letterAnticomm, h1, hd, map_smul, ← smul_add, pairOp_anticomm h₀ h₁, smul_smul]
  { d := fun j => ρ.pairOp e (Finsupp.single j 1)
    k := fun j => (ρ.pairWeight e j : K)⁻¹ • ρ.pairOp' e (Finsupp.single j 1)
    d_mem := fun j c hc => by
      obtain ⟨t, ht⟩ := exists_of_mem_sum hc
      rw [ρ.act_par _ _ c ht, h₀, h₁]
      cases ρ.par j <;> rfl
    k_mem := fun j c hc => by
      obtain ⟨t, ht⟩ := exists_of_mem_sum (Finsupp.support_smul hc)
      rw [ρ.act_par _ _ c ht, h₀, h₁]
      cases ρ.par j <;> rfl
    d_d := fun j => by rw [hd]; exact pairOp_pairOp h₀ h₁ _
    n_of := fun j hj => by
      have : CharZero K := algebraRat.charZero K
      rw [hn, inv_mul_cancel₀ (Int.cast_ne_zero.mpr fun h => hj ((pairWeight_eq_zero_iff hw).mp h)), one_smul]
    n_of_not := fun j hj => by
      rw [hn, (pairWeight_eq_zero_iff hw).mpr (not_not.mp hj), Int.cast_zero, mul_zero, zero_smul] }

/-- The differential of the homotopy is the operator of `x`. -/
theorem pairHomotopy_d (hw : ∀ j i, ρ.wt j i ≤ 0) (j : J) :
    (pairHomotopy (e := e) h₀ h₁ hw).d j = ρ.pairOp e (Finsupp.single j 1) := rfl

/-- The differential of the homotopy vanishes on the zero part. -/
theorem pairHomotopy_d_of_isZeroAt (hw : ∀ j i, ρ.wt j i ≤ 0) (j : {j // ρ.IsZeroAt e j}) :
    (pairHomotopy (e := e) h₀ h₁ hw).d j.1 = 0 := by
  have h := pairOp_setIncl hw (Finsupp.single j (1 : K))
  rwa [setIncl_single] at h

/-- Every vector is the sum of its component in the zero part and of its image under the anticommutator of the
differential and the homotopy. -/
private theorem anticomm_add (hw : ∀ j i, ρ.wt j i ≤ 0) (v : J →₀ K) :
    ρ.pairOp e (Finsupp.linearCombination K (pairHomotopy (e := e) h₀ h₁ hw).k v) +
      Finsupp.linearCombination K (pairHomotopy (e := e) h₀ h₁ hw).k (ρ.pairOp e v) +
        setIncl K _ (setProj K (ρ.IsZeroAt e) v) = v := by
  classical
  set H := pairHomotopy (e := e) h₀ h₁ hw
  have hd : ∀ v, Finsupp.linearCombination K H.d v = ρ.pairOp e v := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero]
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | single j c =>
      rw [Finsupp.linearCombination_single, pairHomotopy_d, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero, add_zero]
  | add u v hu hv =>
    conv_rhs => rw [← hu, ← hv]
    simp only [map_add]
    abel
  | single j c =>
    have h1 : ρ.pairOp e (Finsupp.linearCombination K H.k (Finsupp.single j c)) +
        Finsupp.linearCombination K H.k (ρ.pairOp e (Finsupp.single j c)) = c • letterAnticomm H.d H.k j := by
      rw [Finsupp.linearCombination_single, map_smul, ← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_smul,
        map_smul, ← pairHomotopy_d h₀ h₁ hw, ← hd, letterAnticomm, smul_eq_mul, mul_one, smul_add]
    rw [h1]
    by_cases hj : ρ.IsZeroAt e j
    · have h2 : setProj K (ρ.IsZeroAt e) (Finsupp.single j c) = Finsupp.single ⟨j, hj⟩ c := by
        rw [← setIncl_single ⟨j, hj⟩ c, setProj_setIncl]
      rw [H.n_of_not j (not_not.mpr hj), smul_zero, zero_add, h2, setIncl_single]
    · have h2 : setProj K (ρ.IsZeroAt e) (Finsupp.single j c) = 0 := by
        ext i
        rw [setProj_apply]
        exact Finsupp.single_eq_of_ne fun h => hj (h ▸ i.2)
      rw [H.n_of j hj, h2, map_zero, add_zero, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- **The cohomology of `x` on `ρ`, existence of representatives**: if all weights are `≤ 0`, then the kernel of `x` is
the sum of the zero part and of the image of `x`. -/
theorem ker_pairOp (hw : ∀ j i, ρ.wt j i ≤ 0) : LinearMap.ker (ρ.pairOp e) =
    LinearMap.range (setIncl K (ρ.IsZeroAt e)) ⊔ LinearMap.range (ρ.pairOp e) := by
  refine le_antisymm (fun v hv => ?_) (sup_le ?_ ?_)
  · have h := anticomm_add h₀ h₁ hw v
    rw [LinearMap.mem_ker.mp hv, map_zero, add_zero] at h
    rw [← h]
    exact add_mem (Submodule.mem_sup_right ⟨_, rfl⟩) (Submodule.mem_sup_left ⟨_, rfl⟩)
  · rintro _ ⟨u, rfl⟩
    exact pairOp_setIncl hw u
  · rintro _ ⟨u, rfl⟩
    exact pairOp_pairOp h₀ h₁ u

/-- **The cohomology of `x` on `ρ`, uniqueness of representatives**: if all weights are `≤ 0`, then the zero part and
the image of `x` have the intersection zero. -/
theorem disjoint_range_pairOp (hw : ∀ j i, ρ.wt j i ≤ 0) :
    Disjoint (LinearMap.range (setIncl K (ρ.IsZeroAt e))) (LinearMap.range (ρ.pairOp e)) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨u, rfl⟩ ⟨w, hw'⟩
  set H := pairHomotopy (e := e) h₀ h₁ hw
  -- `x w = x k x w`, because `x` annihilates the zero part
  have h1 := congrArg (ρ.pairOp e) (anticomm_add h₀ h₁ hw w)
  rw [map_add, map_add, pairOp_pairOp h₀ h₁, pairOp_setIncl hw, zero_add, add_zero] at h1
  -- so the component of `x w` in the zero part is zero
  have h2 := anticomm_add h₀ h₁ hw (ρ.pairOp e w)
  rw [h1, pairOp_pairOp h₀ h₁, map_zero, add_zero] at h2
  have h3 := (add_eq_left (a := ρ.pairOp e w)).mp h2
  rwa [hw', setProj_setIncl] at h3

end Pairs

end VertexAlgebraTools.GlRep
