module

public import W1Infinity.BRST.Weyl.LettersHom
public import W1Infinity.BRST.SymbolsComplex

import Mathlib.Algebra.CharP.Algebra

/-!
# Elimination of generators for Weyl modules

The theorem `exists_eq_add_of_apply_mem_range` eliminates generators from a complex `Voa D` with a differential `Q₀`:
for a homomorphism `f : Voa D₁ → Voa D`, which is injective by `hom_injective_of_symbol`, every vector `x` for which
`Q₀x` belongs to the image of `f` is the sum of an element of the image and of an exact vector. In this file the theorem
is transferred to the Weyl modules `weyl ρ₁` and `weyl ρ` over `Voa D₁` and `Voa D`. The hypotheses on `D`, `D₁`, `f`
and `Q₀` are those of the theorem. Only the action on the letters `m_j` and the vectors `Q m_j` are additional input.

*Differentials.*

* `IsLetterDifferential ρ Q₀ Q`: the operator `Q` on `Voa (D.extend ρ)` is an odd derivation of all products with
  `Q² = 0`, it extends the operator `Q₀` on `Voa D`, and it maps the letters to the Weyl module. For example, `Q` can be
  the zero mode of an odd vector `q` of `Voa D` with `q₍₀₎q = 0`.
* `IsLetterDifferential.mem_weyl`: such an operator preserves the Weyl module.

*Elimination.*

* `EliminationData D D₁ f Q₀` contains the hypotheses of the theorem for `Voa D`. `EliminationData.Letters` contains the
  additional data for the letters, and `EliminationData.Letters.extend` shows that the hypotheses hold for the algebras
  with letters. In particular the homomorphism with letters is injective (`EliminationData.Letters.hom_injective`).
* `EliminationData.Letters.exists_weyl_eq_add`: **if `x` belongs to the Weyl module `weyl ρ` and `Qx` belongs to the
  image of the homomorphism, then `x` is the sum of the image of an element of `weyl ρ₁` and of a vector `Qy` with `y`
  in the Weyl module `weyl ρ`.**
* `EliminationData.restrict`: the differential on the smaller complex that corresponds to `Q₀` under the injective
  homomorphism `f`. With letters it is again a differential that extends the one without letters
  (`EliminationData.Letters.isLetterDifferential`).

*Proof.* The theorem holds for the algebras with letters. The operator `Q` and the homomorphism preserve the number of
letters. So for a vector `x` with one letter one can replace `u` and `y` in `x = f(u) + Qy` by their parts with one
letter (`exists_component_add`). The projections to the Weyl modules commute with `Q` and with the homomorphism
(`IsLetterDifferential.apply_weylProj`, `letterLift_weylProj`), and they are the identity on `x`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.LinearOPE

open W1Infinity.VOA VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

/-! ### Components -/

section Linear

variable {K V V₁ V₂ ι : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V₁] [Module K V₁]
  [AddCommGroup V₂] [Module K V₂]

/-- Let the sum of the subspaces `P i` be direct, and let `S i ⊆ P i`. An element of the sum of the spaces `S i` that
belongs to one of the spaces `P i` belongs to `S i`. -/
theorem mem_of_mem_iSup_of_le {P S : ι → Submodule K V} (hP : iSupIndep P) (hS : ∀ i, S i ≤ P i) {x : V}
    (hx : x ∈ ⨆ i, S i) {i : ι} (hi : x ∈ P i) : x ∈ S i := by
  have h1 : ⨆ i, S i ≤ S i ⊔ ⨆ (j) (_ : j ≠ i), S j := iSup_le fun j => by
    by_cases e : j = i
    · exact e ▸ le_sup_left
    · exact (le_iSup₂ (f := fun j (_ : j ≠ i) => S j) j e).trans le_sup_right
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (h1 hx)
  have h2 : z ∈ P i := by have := sub_mem hi (hS i hy); rwa [add_sub_cancel_left] at this
  have h3 := (hP i).le_bot ⟨h2, (iSup₂_mono fun j _ => hS j) hz⟩
  rw [(Submodule.mem_bot K).mp h3, add_zero]
  exact hy

/-- **Components.** Let the linear map `Q` map the subspaces `S i` to `P i`, where the sum of the subspaces `P i` is
direct, and let `y` belong to the sum of the subspaces `S i`. If `Qy` belongs to `P i`, then `Qy = Qy'` for an element
`y'` of `S i`. -/
theorem exists_component {P : ι → Submodule K V} (hP : iSupIndep P) {S : ι → Submodule K V₁} {Q : V₁ →ₗ[K] V}
    (hQ : ∀ i, ∀ v ∈ S i, Q v ∈ P i) {y : V₁} (hy : y ∈ ⨆ i, S i) {i : ι} (hx : Q y ∈ P i) :
    ∃ y' ∈ S i, Q y' = Q y := by
  have h : Q y ∈ (S i).map Q := by
    refine mem_of_mem_iSup_of_le hP (S := fun i => (S i).map Q) (fun i => ?_) ?_ hx
    · rintro _ ⟨v, hv, rfl⟩; exact hQ i v hv
    · rw [← Submodule.map_iSup]; exact ⟨y, hy, rfl⟩
  exact h

/-- **Components of a sum** `F u + Q y`. Let the linear maps `F` and `Q` map the subspaces `S₁ i` and `S₂ i` to `P i`,
where the sum of the subspaces `P i` is direct. If `F u + Q y` belongs to `P i`, then one can replace `u` and `y` by
elements of `S₁ i` and `S₂ i`. -/
theorem exists_component_add {P : ι → Submodule K V} (hP : iSupIndep P) {S₁ : ι → Submodule K V₁}
    {S₂ : ι → Submodule K V₂} {F : V₁ →ₗ[K] V} {Q : V₂ →ₗ[K] V} (hF : ∀ i, ∀ v ∈ S₁ i, F v ∈ P i)
    (hQ : ∀ i, ∀ v ∈ S₂ i, Q v ∈ P i) {u : V₁} {y : V₂} (hu : u ∈ ⨆ i, S₁ i) (hy : y ∈ ⨆ i, S₂ i) {i : ι}
    (hx : F u + Q y ∈ P i) : ∃ u' ∈ S₁ i, ∃ y' ∈ S₂ i, F u + Q y = F u' + Q y' := by
  obtain ⟨⟨u', y'⟩, ⟨hu', hy'⟩, e⟩ := exists_component hP (S := fun i => (S₁ i).prod (S₂ i)) (Q := F.coprod Q)
    (fun i v hv => add_mem (hF i _ hv.1) (hQ i _ hv.2)) (y := (u, y)) (by
      have h1 : (u, (0 : V₂)) ∈ ⨆ i, (S₁ i).prod (S₂ i) :=
        (iSup_le fun j v hv => Submodule.mem_iSup_of_mem j ⟨hv, zero_mem _⟩ :
          ⨆ i, S₁ i ≤ (⨆ i, (S₁ i).prod (S₂ i)).comap (LinearMap.inl K V₁ V₂)) hu
      have h2 : ((0 : V₁), y) ∈ ⨆ i, (S₁ i).prod (S₂ i) :=
        (iSup_le fun j v hv => Submodule.mem_iSup_of_mem j ⟨zero_mem _, hv⟩ :
          ⨆ i, S₂ i ≤ (⨆ i, (S₁ i).prod (S₂ i)).comap (LinearMap.inr K V₁ V₂)) hy
      have h := add_mem h1 h2
      rwa [Prod.mk_add_mk, add_zero, zero_add] at h) (i := i) hx
  exact ⟨u', hu', y', hy', e.symm⟩

end Linear

/-! ### Differentials with letters -/

section Differential

variable {K G J : Type*} [Field K] [Algebra ℚ K] {D : LinearOPE K G}

/-- **A differential on the algebra with letters** that extends the operator `Q₀` on `Voa D`: an odd derivation `Q` of
all products with `Q² = 0` that has the same values as `Q₀` on `Voa D` and maps the letters to the Weyl module. -/
structure IsLetterDifferential (ρ : LetterRep D J) (Q₀ : Module.End K D.Voa) (Q : Module.End K (D.extend ρ).Voa) :
    Prop where
  /-- The operator is an odd derivation of all products. -/
  deriv : ∀ {p : Parity} {x : (D.extend ρ).Voa}, proj (𝕜 := K) p x = x → ∀ (m : ℤ) (v : (D.extend ρ).Voa),
    Q (prod (𝕜 := K) m x v) = prod (𝕜 := K) m (Q x) v + Parity.koszulSign K Parity.odd p • prod (𝕜 := K) m x (Q v)
  /-- The square of the operator is zero. -/
  sq : ∀ v, Q (Q v) = 0
  /-- On `Voa D` the operator has the values of `Q₀`. -/
  apply_extendHom : ∀ v, Q (extendHom ρ v) = extendHom ρ (Q₀ v)
  /-- The letters are mapped to the Weyl module. -/
  letter_mem : ∀ j, Q (letterVec ρ j) ∈ weyl ρ

namespace IsLetterDifferential

variable {ρ : LetterRep D J} {Q₀ : Module.End K D.Voa} {Q : Module.End K (D.extend ρ).Voa}
  (hQ : IsLetterDifferential ρ Q₀ Q)
include hQ

/-- The differential is a derivation in the sense of `IsDerivation`. -/
theorem isDerivation : IsDerivation (D.extend ρ) Parity.odd Q where
  vac := by
    have h := hQ.deriv (proj_vac (𝕜 := K) (V := (D.extend ρ).Voa)) (-1) (vac (𝕜 := K))
    rw [vac_neg_one, prod_vac_neg_one, vac_neg_one, Parity.koszulSign_even_right, one_smul] at h
    exact (left_eq_add.mp h : Q (vac (𝕜 := K)) = 0)
  op a m v := by
    rw [← Voa.prod_gen, ← Voa.prod_gen]
    exact hQ.deriv (Voa.gen_homog _ a) m v

/-- The value on a generator of `D`. -/
theorem apply_gen (a : G) : Q (Voa.gen _ (.inl a)) = extendHom ρ (Q₀ (Voa.gen D a)) := by
  rw [← extendHom_gen, hQ.apply_extendHom]

/-- The differential commutes with the translation operator. -/
theorem commute_transl : Commute Q (Voa.transl (D.extend ρ)) := hQ.isDerivation.commute_transl

/-- The differential commutes with the shift. -/
theorem commute_letterShift : Commute Q (letterShift ρ) :=
  hQ.isDerivation.commute_letterShift (fun a => ⟨_, hQ.apply_gen a⟩) hQ.letter_mem

/-- The differential commutes with the projections to the Weyl module. -/
theorem apply_weylProj (k : ℕ) (v : (D.extend ρ).Voa) : Q (weylProj ρ k v) = weylProj ρ k (Q v) :=
  LinearMap.congr_fun (commute_weylProj hQ.commute_transl hQ.commute_letterShift k).eq v

/-- **The differential preserves the Weyl module.** -/
theorem mem_weyl {v : (D.extend ρ).Voa} (hv : v ∈ weyl ρ) : Q v ∈ weyl ρ := by
  refine (weyl_le ρ (S := weyl ρ ⊓ (weyl ρ).comap Q) (fun j => ⟨letterVec_mem_weyl ρ j, hQ.letter_mem j⟩)
    (fun a m v _ hv => ⟨op_mem_weyl ρ a m hv.1, ?_⟩) hv).2
  rw [SetLike.mem_coe, Submodule.mem_comap, hQ.isDerivation.op, hQ.apply_gen]
  exact add_mem (prod_mem_weyl ρ _ m hv.1) (Submodule.smul_mem _ _ (op_mem_weyl ρ a m hv.2))

/-- The differential preserves the number of letters. -/
theorem mem_letterPart {k : ℕ} {v : (D.extend ρ).Voa} (hv : v ∈ letterPart ρ k) : Q v ∈ letterPart ρ k := by
  have : CharZero K := algebraRat.charZero K
  refine (Submodule.span_le (p := (letterPart ρ k).comap Q)).mpr ?_ hv
  rintro _ ⟨l, rfl, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap]
  clear hv
  induction l with
  | nil => rw [Voa.word_nil, hQ.isDerivation.vac]; exact zero_mem _
  | cons x l ih =>
    have hl : Voa.word (D.extend ρ) l ∈ letterPart ρ (letterCount l) := Submodule.subset_span ⟨l, rfl, rfl⟩
    obtain ⟨a | j, m⟩ := x
    · rw [Voa.word_cons, hQ.isDerivation.op, hQ.apply_gen, letterCount_cons_inl]
      exact add_mem (prod_extendHom_mem_letterPart _ m hl) (Submodule.smul_mem _ _ (op_inl_mem_letterPart a m ih))
    · rw [Voa.word_cons, hQ.isDerivation.op, letterCount_cons_inr]
      refine add_mem ?_ (Submodule.smul_mem _ _ (op_inr_mem_letterPart j m ih))
      rw [Nat.add_comm]
      exact prod_mem_letterPart (weyl_le_oneLetter (hQ.letter_mem j)) hl m

end IsLetterDifferential

end Differential

/-! ### Elimination of generators -/

section Elimination

variable {K G G₁ J : Type*} [Field K] [Algebra ℚ K] {D : LinearOPE K G} {D₁ : LinearOPE K G₁}
  {f : VertexAlgHom K D₁.Voa D.Voa} {Q₀ : Module.End K D.Voa}

/-- **The hypotheses for the elimination of generators.** Up to vectors of lower rank the odd derivation `Q` of `Voa D`
is given on the generators by a linear map `d` with a homotopy, and the homomorphism `f : Voa D₁ → Voa D` maps the
generators to different generators `j(a)`. The anticommutator `n = dk + kd` is zero on the generators `j(a)` and one on
the other generators, and `Q` preserves the image of `f`. These are the hypotheses of the theorem
`exists_eq_add_of_apply_mem_range`. -/
structure EliminationData (D : LinearOPE K G) (D₁ : LinearOPE K G₁) (f : VertexAlgHom K D₁.Voa D.Voa)
    (Q : Module.End K D.Voa) where
  /-- The ranks of the generators of `D`. -/
  r : G → ℕ
  /-- The leading terms of the images of the generators of `D₁`. -/
  j : G₁ → G
  /-- The leading part of the differential, with a homotopy. -/
  H : LetterHomotopy K D.par r
  /-- The list `D` satisfies skew-symmetry and the Jacobi identity. -/
  lie : IsLie D
  /-- The list `D₁` satisfies skew-symmetry and the Jacobi identity. -/
  lie₁ : IsLie D₁
  /-- The ranks are compatible with the operator products of `D`. -/
  rank : IsRank D r
  /-- The ranks are compatible with the operator products of `D₁`. -/
  rank₁ : IsRank D₁ fun a => r (j a)
  /-- The leading terms of different generators are different. -/
  j_inj : Function.Injective j
  /-- The leading terms have the right parities. -/
  par : ∀ a, D.par (j a) = D₁.par a
  /-- The homomorphism maps a generator to its leading term, up to lower rank. -/
  lead : ∀ a, f (Voa.gen D₁ a) - Voa.gen D (j a) ∈ rankLT D r (r (j a))
  /-- The operator `Q` is an odd derivation. -/
  der : IsDerivation D Parity.odd Q
  /-- The square of `Q` is zero. -/
  sq : ∀ v, Q (Q v) = 0
  /-- The values of `Q` on the generators are given by `d`, up to lower rank. -/
  lead_Q : ∀ a, Q (Voa.gen D a) - Finsupp.linearCombination K (Voa.gen D) (H.d a) ∈ rankLT D r (r a)
  /-- The anticommutator `n = dk + kd` is zero on the generators `j(a)`. -/
  n_zero : ∀ a, H.n (j a) = 0
  /-- The anticommutator is the identity on the other generators. -/
  n_one : ∀ b, b ∉ Set.range j → H.n b = Finsupp.single b 1
  /-- The operator `Q` preserves the image of the homomorphism. -/
  range : ∀ v, ∃ w, Q (f v) = f w

namespace EliminationData

/-- The homomorphism is injective. -/
theorem injective (E : EliminationData D D₁ f Q₀) : Function.Injective f :=
  (hom_injective_of_symbol E.lie E.lie₁ E.rank E.j_inj E.rank₁ E.par E.lead).1

/-- **Elimination of generators**: if `Qx` belongs to the image of the homomorphism, then `x` is the sum of an element
of the image and of an exact vector. -/
theorem exists_eq_add (E : EliminationData D D₁ f Q₀) {x : D.Voa} (hx : ∃ w, Q₀ x = f w) : ∃ u y, x = f u + Q₀ y :=
  exists_eq_add_of_apply_mem_range E.lie E.lie₁ E.rank E.j_inj E.rank₁ E.par E.lead E.der E.sq E.H E.lead_Q E.n_zero
    E.n_one E.range hx

/-- **The differential on `Voa D₁`**: the operator that corresponds to `Q` under the injective homomorphism. -/
def restrict (E : EliminationData D D₁ f Q₀) : Module.End K D₁.Voa :=
  (LinearEquiv.ofInjective f.toLinearMap E.injective).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict _ (Q₀ ∘ₗ f.toLinearMap) fun v => (E.range v).imp fun _ h => h.symm

/-- The homomorphism maps the differential on `Voa D₁` to the differential on `Voa D`. -/
theorem apply_restrict (E : EliminationData D D₁ f Q₀) (v : D₁.Voa) : f (E.restrict v) = Q₀ (f v) :=
  congrArg Subtype.val ((LinearEquiv.ofInjective f.toLinearMap E.injective).apply_symm_apply _)

/-- **The additional data for the letters.** The fields of `D` and `D₁` act on the letters by the representations `ρ`
and `ρ₁`, and the homomorphism extends to the letters. The differential `Q` extends `Q₀`. The letters have ranks `r' j`
such that the action of a field raises them by less than the rank of the field, and the vectors `Q m_j` have a lower
rank than `m_j` and belong to the image of the homomorphism. -/
structure Letters (E : EliminationData D D₁ f Q₀) (ρ : LetterRep D J) (ρ₁ : LetterRep D₁ J)
    (Q : Module.End K (D.extend ρ).Voa) where
  /-- The homomorphism extends to the letters. -/
  hasOPE : HasOPE (D₁.extend ρ₁) (letterFam ρ f)
  /-- The differential extends `Q₀`. -/
  diff : IsLetterDifferential ρ Q₀ Q
  /-- The ranks of the letters. -/
  r' : J → ℕ
  /-- The action of the fields of `D` on the ranks. -/
  rank : ∀ a j i, i ∈ (ρ.act a j).support → r' i < E.r a + r' j
  /-- The action of the fields of `D₁` on the ranks. -/
  rank₁ : ∀ a j i, i ∈ (ρ₁.act a j).support → r' i < E.r (E.j a) + r' j
  /-- The vector `Q m_j` has a lower rank than the letter `m_j`. -/
  lower : ∀ j, Q (letterVec ρ j) ∈ rankLT (D.extend ρ) (Sum.elim E.r r') (r' j)
  /-- The vector `Q m_j` belongs to the image of the homomorphism. -/
  range : ∀ j, ∃ w, Q (letterVec ρ j) = letterLift hasOPE w

namespace Letters

variable {E : EliminationData D D₁ f Q₀} {ρ : LetterRep D J} {ρ₁ : LetterRep D₁ J} {Q : Module.End K (D.extend ρ).Voa}
  (L : E.Letters ρ ρ₁ Q)

/-- The homomorphism from the algebra with letters over `Voa D₁` to the algebra with letters over `Voa D`. -/
abbrev hom : VertexAlgHom K (D₁.extend ρ₁).Voa (D.extend ρ).Voa := letterLift L.hasOPE

include L in
/-- The two representations have the same parities. -/
theorem par_eq (i : J) : ρ₁.par i = ρ.par i := by
  by_contra h
  have h1 : proj (𝕜 := K) (ρ₁.par i) (letterVec ρ i) = letterVec ρ i := L.hasOPE.homog (.inr i)
  rw [proj_eq_zero_of_homog h (letterVec_homog ρ i)] at h1
  exact (linearIndependent_letterVec ρ E.lie).ne_zero i h1.symm

/-- The differential preserves the image of the homomorphism. -/
theorem range_hom (v : (D₁.extend ρ₁).Voa) : ∃ w, Q (L.hom v) = L.hom w := by
  let S : Submodule K (D₁.extend ρ₁).Voa :=
    (LinearMap.range L.hom.toLinearMap).comap (Q ∘ₗ L.hom.toLinearMap)
  have hS : S = ⊤ := by
    refine Voa.eq_top_of_mem _ ⟨0, ?_⟩ fun a m v hv => ?_
    · change L.hom 0 = Q (L.hom (vac (𝕜 := K)))
      rw [map_zero, VertexAlgHom.map_vac]; exact L.diff.isDerivation.vac.symm
    · obtain ⟨w, hw⟩ := hv
      have hw' : L.hom w = Q (L.hom v) := hw
      obtain ⟨z, hz⟩ : ∃ z, Q (L.hom (Voa.gen _ a)) = L.hom z := by
        rcases a with a | i
        · obtain ⟨w, hw⟩ := E.range (Voa.gen D₁ a)
          exact ⟨extendHom ρ₁ w, by
            rw [← extendHom_gen, letterLift_extendHom, L.diff.apply_extendHom, hw, letterLift_extendHom]⟩
        · obtain ⟨w, hw⟩ := L.range i
          exact ⟨w, by rw [← hw]; exact congrArg Q (letterLift_letterVec L.hasOPE i)⟩
      refine ⟨prod (𝕜 := K) m z v + Parity.koszulSign K Parity.odd ((D₁.extend ρ₁).par a) •
        prod (𝕜 := K) m (Voa.gen _ a) w, ?_⟩
      change L.hom _ = Q (L.hom (Voa.op _ a m v))
      rw [← Voa.prod_gen, VertexAlgHom.map_prod, L.diff.deriv (p := (D₁.extend ρ₁).par a)
        (by rw [← VertexAlgHom.map_proj, Voa.gen_homog]), hz, ← hw', map_add, map_smul, VertexAlgHom.map_prod,
        VertexAlgHom.map_prod]
  obtain ⟨w, hw⟩ := (hS ▸ Submodule.mem_top : v ∈ S)
  exact ⟨w, hw.symm⟩

/-- **The hypotheses hold for the algebras with letters.** -/
def extend : EliminationData (D.extend ρ) (D₁.extend ρ₁) L.hom Q where
  r := Sum.elim E.r L.r'
  j := Sum.map E.j id
  H := E.H.extend ρ.par L.r'
  lie := E.lie.extend ρ
  lie₁ := E.lie₁.extend ρ₁
  rank := E.rank.extend ρ L.rank
  rank₁ := by
    have e : (fun x => Sum.elim E.r L.r' (Sum.map E.j id x)) = Sum.elim (fun a => E.r (E.j a)) L.r' :=
      funext fun x => by cases x <;> rfl
    rw [e]; exact E.rank₁.extend ρ₁ L.rank₁
  j_inj := E.j_inj.sumMap Function.injective_id
  par := by
    rintro (a | i)
    · exact E.par a
    · exact (L.par_eq i).symm
  lead := by
    rintro (a | i)
    · have e : (Sum.map E.j id (.inl a) : G ⊕ J) = .inl (E.j a) := rfl
      rw [← extendHom_gen, letterLift_extendHom, e, ← extendHom_gen, ← map_sub]
      exact extendHom_mem_rankLT ρ L.r' (E.lead a)
    · rw [show L.hom (Voa.gen _ (.inr i)) = _ from letterLift_letterVec L.hasOPE i]
      exact (sub_self (letterVec ρ i)).symm ▸ zero_mem _
  der := L.diff.isDerivation
  sq := L.diff.sq
  lead_Q := by
    rintro (a | i)
    · rw [LetterHomotopy.extend_d_inl, L.diff.apply_gen, ← extendHom_linComb, ← map_sub]
      exact extendHom_mem_rankLT ρ L.r' (E.lead_Q a)
    · rw [LetterHomotopy.extend_d_inr, map_zero, sub_zero]; exact L.lower i
  n_zero := by
    rintro (a | i)
    · exact (E.H.extend_n_inl ρ.par L.r' (E.j a)).trans (by rw [E.n_zero, Finsupp.mapDomain_zero])
    · exact E.H.extend_n_inr ρ.par L.r' i
  n_one := by
    rintro (b | i) hb
    · have hb' : b ∉ Set.range E.j := fun ⟨a, ha⟩ => hb ⟨.inl a, congrArg Sum.inl ha⟩
      exact (E.H.extend_n_inl ρ.par L.r' b).trans (by rw [E.n_one b hb', Finsupp.mapDomain_single])
    · exact absurd ⟨.inr i, rfl⟩ hb
  range := L.range_hom

/-- The homomorphism with letters is injective. -/
theorem hom_injective : Function.Injective L.hom := L.extend.injective

/-- **The differential on the smaller algebra with letters.** Let `Q₁` be the differential on the algebra with letters
over `Voa D₁` that corresponds to `Q`, and let `Q₁₀` be the differential on `Voa D₁` that corresponds to `Q₀`. Then `Q₁`
is a differential with letters that extends `Q₁₀`. -/
theorem isLetterDifferential {Q₁₀ : Module.End K D₁.Voa} (h₀ : ∀ v, f (Q₁₀ v) = Q₀ (f v))
    {Q₁ : Module.End K (D₁.extend ρ₁).Voa} (h : ∀ v, L.hom (Q₁ v) = Q (L.hom v)) : IsLetterDifferential ρ₁ Q₁₀ Q₁ where
  deriv {p x} hx m v := L.hom_injective <| by
    rw [h, map_add, map_smul, VertexAlgHom.map_prod, VertexAlgHom.map_prod, VertexAlgHom.map_prod, h, h]
    exact L.diff.deriv (by rw [← VertexAlgHom.map_proj, hx]) m _
  sq v := L.hom_injective (by rw [h, h, L.diff.sq, map_zero])
  apply_extendHom v := L.hom_injective <| by
    rw [h, letterLift_extendHom, L.diff.apply_extendHom, ← h₀, letterLift_extendHom]
  letter_mem j := (letterLift_mem_weyl_iff L.hasOPE L.hom_injective).mp <| by
    rw [h, letterLift_letterVec]; exact L.diff.letter_mem j

/-- **Elimination of generators for the Weyl modules.** Let `x` be an element of the Weyl module `weyl ρ` such that `Qx`
belongs to the image of the homomorphism. Then `x` is the sum of the image of an element of the Weyl module `weyl ρ₁`
and of a vector `Qy` with `y ∈ weyl ρ`. -/
theorem exists_weyl_eq_add {x : (D.extend ρ).Voa} (hx : x ∈ weyl ρ) (h : ∃ w, Q x = L.hom w) :
    ∃ u ∈ weyl ρ₁, ∃ y ∈ weyl ρ, x = L.hom u + Q y := by
  have : CharZero K := algebraRat.charZero K
  obtain ⟨u, y, e⟩ := L.extend.exists_eq_add h
  -- the parts of `u` and `y` with one letter
  obtain ⟨u, hu, y, hy, e1⟩ := exists_component_add (iSupIndep_letterPart ρ) (S₁ := letterPart ρ₁) (S₂ := letterPart ρ)
    (F := L.hom.toLinearMap) (Q := Q) (fun _ _ => letterLift_mem_letterPart L.hasOPE) (fun _ _ => L.diff.mem_letterPart)
    (u := u) (y := y) (iSup_letterPart.ge Submodule.mem_top) (iSup_letterPart.ge Submodule.mem_top) (i := 1)
    (e ▸ weyl_le_oneLetter hx)
  have e2 : x = L.hom u + Q y := e.trans e1
  -- the projections to the Weyl modules
  obtain ⟨N₁, h₁⟩ := exists_weylProj_mem hu
  obtain ⟨N₂, h₂⟩ := exists_weylProj_mem hy
  refine ⟨weylProj ρ₁ (max N₁ N₂ + 1) u, h₁ _ (by omega), weylProj ρ (max N₁ N₂ + 1) y, h₂ _ (by omega), ?_⟩
  rw [letterLift_weylProj, L.diff.apply_weylProj, ← map_add, ← e2, weylProj_of_mem hx]

end Letters

end EliminationData

end Elimination

end W1Infinity.BRST.LinearOPE
