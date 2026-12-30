module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

import Mathlib.LinearAlgebra.Prod

/-!
# Families of operators with commutation relations

Let `e_x`, `x ∈ G`, be operators on a vector space with commutation relations
`e_x e_y = c_xy e_y e_x + ∑_z (l_xy)_z e_z` (`SatisfiesRelations c l e`). The operators of a representation of a Lie
superalgebra are an example. Suppose that some of the indices `x` are called lowering.

* `SatisfiesRelations.exists_invariant_between`: let `W ⊆ T` be subspaces. If `W` is mapped to itself by all operators
  that are not lowering, and `T` by the lowering operators, then there is an invariant subspace between `W` and `T`. It
  is the smallest subspace that contains `W` and is mapped to itself by the lowering operators. This statement replaces
  the ordering of products of operators.
* `SatisfiesRelations.eq_top`: if the family is irreducible and `W ≠ 0`, then `T` is the whole space.
* `SatisfiesRelations.exists_equiv`: two irreducible families with the same relations are isomorphic, if they have
  vectors `v`, `v'` with the following two properties. They are eigenvectors with the same eigenvalues of all operators
  that are not lowering. They do not belong to certain subspaces `N`, `N'`, which contain the images of `v`, `v'` under
  the lowering operators and are mapped to themselves by the lowering operators.

*Proof of the last statement.* In the direct sum of the two spaces let `S` be the smallest subspace that contains the
vector `(v, v')` and is mapped to itself by the lowering operators. It is invariant, and it belongs to
`K(v, v') + N × N'`. So it does not contain `(0, v')` and `(v, 0)`. By irreducibility both projections of `S` are
bijective, and `S` is the graph of an isomorphism.

*Source.* This is the argument for irreducible representations with the same highest weight, see B. C. Hall, *An
Elementary Introduction to Groups and Representations*, arXiv:math-ph/0005032, Proposition 6.17, for `𝔰𝔩₃`. For
semisimple Lie algebras see also P. Etingof, *Lie groups and Lie algebras*, arXiv:2201.09397v8, Proposition 25.12.
-/

@[expose] public section

namespace VertexAlgebraTools

variable {K G V V' : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

/-- **Commutation relations**: `e_x e_y = c_xy e_y e_x + ∑_z (l_xy)_z e_z`. -/
def SatisfiesRelations (c : G → G → K) (l : G → G → G →₀ K) (e : G → Module.End K V) : Prop :=
  ∀ x y v, e x (e y v) = c x y • e y (e x v) + Finsupp.linearCombination K (fun z => e z v) (l x y)

/-- A subspace is invariant under a family of operators if all operators of the family map it to itself. -/
def IsInvariantUnder (e : G → Module.End K V) (S : Submodule K V) : Prop := ∀ x, ∀ v ∈ S, e x v ∈ S

/-- A family of operators is irreducible if zero and the whole space are the only invariant subspaces. (The space zero
is not excluded.) -/
def IrreducibleFamily (e : G → Module.End K V) : Prop := ∀ S : Submodule K V, IsInvariantUnder e S → S = ⊥ ∨ S = ⊤

variable {c : G → G → K} {l : G → G → G →₀ K} {e : G → Module.End K V} {e' : G → Module.End K V'}

/-- **Triangular decomposition.** Let `W ≤ T` be subspaces. If `W` is mapped to itself by the operators that are not
lowering, and `T` by the lowering operators, there is an invariant subspace between `W` and `T`. -/
theorem SatisfiesRelations.exists_invariant_between (he : SatisfiesRelations c l e) (low : G → Prop)
    {W T : Submodule K V}
    (hW : ∀ x, ¬low x → ∀ v ∈ W, e x v ∈ W) (hT : ∀ x, low x → ∀ v ∈ T, e x v ∈ T) (hWT : W ≤ T) :
    ∃ S, W ≤ S ∧ S ≤ T ∧ IsInvariantUnder e S := by
  -- the smallest subspace that contains `W` and is stable under the lowering operators
  let S := sInf {S : Submodule K V | W ≤ S ∧ ∀ x, low x → ∀ v ∈ S, e x v ∈ S}
  have hWS : W ≤ S := le_sInf fun U hU => hU.1
  have hlow : ∀ x, low x → ∀ v ∈ S, e x v ∈ S := fun x hx v hv =>
    Submodule.mem_sInf.mpr fun U hU => hU.2 x hx v (Submodule.mem_sInf.mp hv U hU)
  -- the vectors of `S` that all operators map to `S`
  let U : Submodule K V :=
    { carrier := {v | v ∈ S ∧ ∀ y, e y v ∈ S}
      add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1, fun y => by rw [map_add]; exact add_mem (ha.2 y) (hb.2 y)⟩
      zero_mem' := ⟨zero_mem _, fun y => by rw [map_zero]; exact zero_mem _⟩
      smul_mem' := fun a v hv => ⟨S.smul_mem a hv.1, fun y => by rw [map_smul]; exact S.smul_mem a (hv.2 y)⟩ }
  have hSU : S ≤ U := sInf_le ⟨fun w hw => ⟨hWS hw, fun y => by
    by_cases hy : low y
    · exact hlow y hy w (hWS hw)
    · exact hWS (hW y hy w hw)⟩, fun x hx v hv => ⟨hlow x hx v hv.1, fun y => by
    rw [he y x v, Finsupp.linearCombination_apply]
    exact add_mem (S.smul_mem _ (hlow x hx _ (hv.2 y))) (Submodule.finsuppSum_mem _ _ _ _ fun z _ =>
      S.smul_mem _ (hv.2 z))⟩⟩
  exact ⟨S, hWS, sInf_le ⟨hWT, hT⟩, fun x v hv => (hSU hv).2 x⟩

/-- For an irreducible family the subspace `T` in `SatisfiesRelations.exists_invariant_between` is the whole space, if
`W` is different from zero. -/
theorem SatisfiesRelations.eq_top (he : SatisfiesRelations c l e) (hirr : IrreducibleFamily e) (low : G → Prop)
    {W T : Submodule K V}
    (hW : ∀ x, ¬low x → ∀ v ∈ W, e x v ∈ W) (hT : ∀ x, low x → ∀ v ∈ T, e x v ∈ T) (hWT : W ≤ T) (h0 : W ≠ ⊥) :
    T = ⊤ := by
  obtain ⟨S, h1, h2, h3⟩ := he.exists_invariant_between low hW hT hWT
  rcases hirr S h3 with h | h
  · exact absurd (le_bot_iff.mp (h ▸ h1)) h0
  · exact top_le_iff.mp (h ▸ h2)

/-- If two families satisfy the same relations, then so does their direct sum. -/
private theorem SatisfiesRelations.prodMap (he : SatisfiesRelations c l e) (he' : SatisfiesRelations c l e') :
    SatisfiesRelations c l fun x => (e x).prodMap (e' x) := fun x y v => by
  refine Prod.ext ?_ ?_
  · refine (he x y v.1).trans ?_
    rw [Prod.fst_add, Prod.smul_fst, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum,
      Finsupp.sum, Prod.fst_sum]
    rfl
  · refine (he' x y v.2).trans ?_
    rw [Prod.snd_add, Prod.smul_snd, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum,
      Finsupp.sum, Prod.snd_sum]
    rfl

/-- One half of the proof of `SatisfiesRelations.exists_equiv`: let `S` be an invariant subspace of `V × V'` that
contains `(v, v')` and belongs to `K(v, v') + N × N'`, where `v ∉ N`, `v' ∉ N'`. Then the projection of `S` to `V` is
bijective.
-/
private theorem bijective_fst (hirr : IrreducibleFamily e) (hirr' : IrreducibleFamily e') {v : V} {v' : V'}
    {N : Submodule K V} {N' : Submodule K V'} (hvN : v ∉ N) (hvN' : v' ∉ N') {S : Submodule K (V × V')}
    (hS : IsInvariantUnder (fun x => (e x).prodMap (e' x)) S) (h1 : (v, v') ∈ S)
    (h2 : S ≤ Submodule.span K {(v, v')} ⊔ N.prod N') :
    Function.Bijective ((LinearMap.fst K V V').domRestrict S) := by
  have hv : v ≠ 0 := fun h => hvN (h ▸ zero_mem N)
  constructor
  · -- the kernel is an invariant subspace of `V'` that does not contain `v'`
    have h3 : S.comap (LinearMap.inr K V V') = ⊥ := by
      refine (hirr' _ fun x w hw => ?_).resolve_right fun h => ?_
      · have h4 := hS x _ hw
        simpa [Submodule.mem_comap] using h4
      · have h4 : (0, v') ∈ S := by
          have h5 : v' ∈ S.comap (LinearMap.inr K V V') := h ▸ Submodule.mem_top
          exact h5
        obtain ⟨a, ha, n, hn, h5⟩ := Submodule.mem_sup.mp (h2 h4)
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ha
        obtain ⟨h6, h7⟩ := Prod.ext_iff.mp h5
        change r • v + n.1 = 0 at h6
        change r • v' + n.2 = v' at h7
        by_cases hr : r = 0
        · rw [hr, zero_smul, zero_add] at h7
          exact hvN' (h7 ▸ (Submodule.mem_prod.mp hn).2)
        · refine hvN ?_
          have h8 : v = (-r⁻¹) • n.1 := by
            rw [eq_neg_of_add_eq_zero_right h6, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hr, one_smul]
          rw [h8]
          exact N.smul_mem _ (Submodule.mem_prod.mp hn).1
    refine (injective_iff_map_eq_zero _).mpr ?_
    rintro ⟨⟨a, b⟩, hab⟩ h
    change a = 0 at h
    subst h
    have h4 : b ∈ S.comap (LinearMap.inr K V V') := hab
    rw [h3, Submodule.mem_bot] at h4
    subst h4
    rfl
  · -- the image is an invariant subspace of `V` that contains `v ≠ 0`
    have h3 : S.map (LinearMap.fst K V V') = ⊤ := by
      refine (hirr _ ?_).resolve_left fun h => ?_
      · rintro x _ ⟨w, hw, rfl⟩
        exact ⟨_, hS x w hw, rfl⟩
      · have h4 : v ∈ S.map (LinearMap.fst K V V') := ⟨_, h1, rfl⟩
        rw [h, Submodule.mem_bot] at h4
        exact hv h4
    intro w
    obtain ⟨u, hu, rfl⟩ : w ∈ S.map (LinearMap.fst K V V') := h3 ▸ Submodule.mem_top
    exact ⟨⟨u, hu⟩, rfl⟩

/-- **Uniqueness of irreducible families.** Two irreducible families of operators with the same commutation relations
are isomorphic, if they have vectors `v`, `v'` that are eigenvectors with the same eigenvalues for the operators that
are not lowering, and that do not belong to subspaces `N`, `N'` which contain the images of `v`, `v'` under the
lowering operators and are mapped to themselves by the lowering operators. The isomorphism maps `v` to `v'`. -/
theorem SatisfiesRelations.exists_equiv (he : SatisfiesRelations c l e) (he' : SatisfiesRelations c l e')
    (hirr : IrreducibleFamily e)
    (hirr' : IrreducibleFamily e') (low : G → Prop) {χ : G → K} {v : V} {v' : V'} (hv : ∀ x, ¬low x → e x v = χ x • v)
    (hv' : ∀ x, ¬low x → e' x v' = χ x • v') {N : Submodule K V} {N' : Submodule K V'}
    (h1 : ∀ x, low x → e x v ∈ N) (h1' : ∀ x, low x → e' x v' ∈ N') (h2 : ∀ x, low x → ∀ n ∈ N, e x n ∈ N)
    (h2' : ∀ x, low x → ∀ n ∈ N', e' x n ∈ N') (hvN : v ∉ N) (hvN' : v' ∉ N') :
    ∃ f : V ≃ₗ[K] V', (∀ x u, f (e x u) = e' x (f u)) ∧ f v = v' := by
  obtain ⟨S, h3, h4, h5⟩ := (he.prodMap he').exists_invariant_between low (W := Submodule.span K {(v, v')})
    (T := Submodule.span K {(v, v')} ⊔ N.prod N')
    (fun x hx w hw => by
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw
      refine Submodule.mem_span_singleton.mpr ⟨r * χ x, ?_⟩
      rw [map_smul, LinearMap.prodMap_apply, hv x hx, hv' x hx, ← Prod.smul_mk, mul_smul])
    (fun x hx w hw => by
      obtain ⟨a, ha, n, hn, rfl⟩ := Submodule.mem_sup.mp hw
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ha
      obtain ⟨hn1, hn2⟩ := Submodule.mem_prod.mp hn
      refine Submodule.mem_sup_right ?_
      rw [map_add, map_smul]
      exact add_mem (Submodule.smul_mem _ r (Submodule.mem_prod.mpr ⟨h1 x hx, h1' x hx⟩))
        (Submodule.mem_prod.mpr ⟨h2 x hx _ hn1, h2' x hx _ hn2⟩))
    le_sup_left
  have h6 : (v, v') ∈ S := h3 (Submodule.mem_span_singleton_self _)
  have h7 := bijective_fst hirr hirr' hvN hvN' h5 h6 h4
  -- the second projection, by exchange of the factors
  let s := LinearEquiv.prodComm K V V'
  have h8 := bijective_fst (S := S.map (s : (V × V') →ₗ[K] V' × V)) hirr' hirr hvN' hvN (by
      rintro x _ ⟨w, hw, rfl⟩
      exact ⟨_, h5 x w hw, rfl⟩) ⟨_, h6, rfl⟩ (by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨a, ha, n, hn, rfl⟩ := Submodule.mem_sup.mp (h4 hw)
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ha
      rw [map_add]
      exact add_mem (Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨r, rfl⟩))
        (Submodule.mem_sup_right (Submodule.mem_prod.mpr (Submodule.mem_prod.mp hn).symm)))
  have h9 : Function.Bijective ((LinearMap.snd K V V').domRestrict S) := by
    constructor
    · intro a b hab
      have h10 := @h8.1 ⟨_, a.1, a.2, rfl⟩ ⟨_, b.1, b.2, rfl⟩ hab
      exact Subtype.ext (s.injective (congrArg Subtype.val h10))
    · intro w
      obtain ⟨⟨_, u, hu, rfl⟩, h10⟩ := h8.2 w
      exact ⟨⟨u, hu⟩, h10⟩
  let f₁ := LinearEquiv.ofBijective _ h7
  let f₂ := LinearEquiv.ofBijective _ h9
  have key : ∀ u : S, (f₁.symm.trans f₂) u.1.1 = u.1.2 := fun u => by
    have h10 : f₁ u = u.1.1 := rfl
    rw [← h10, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    rfl
  refine ⟨f₁.symm.trans f₂, fun x u => ?_, key ⟨_, h6⟩⟩
  obtain ⟨u, rfl⟩ := f₁.surjective u
  have h10 := key ⟨_, h5 x u.1 u.2⟩
  have h11 := key u
  change (f₁.symm.trans f₂) (e x u.1.1) = e' x ((f₁.symm.trans f₂) u.1.1)
  rw [h11]
  exact h10

end VertexAlgebraTools
