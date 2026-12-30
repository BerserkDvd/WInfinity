module

public import VertexAlgebraTools.Representations.Existence

/-!
# Polynomial representations of `𝔤𝔩(M|L)` are direct sums of representations of covariant type

* `GlRep.IsSumCovariant ρ t`: the representation `ρ` is the direct sum of representations of the covariant types
  `t k`, for a family `t` of Young diagrams. The isomorphism preserves the parity. If two highest vectors with the
  same weight are always proportional, the sum is indexed by a finite set of diagrams, so that no type is repeated
  (`IsSumCovariant.exists_finset`). `GlRep.IsSumContravariant ρ t` is the same notion for contravariant types.
* `GlRep.IsPolynomial`: `ρ` is a subrepresentation of a balanced representation with a finite basis, nonnegative weights
  and a positive rational form. This class contains the defining representation, its symmetric powers and all
  representations of covariant type. It is stable under subrepresentations, tensor products, and restriction to an
  index set from which only even indices are removed.
* `IsPolynomial.exists_isSumCovariant`: **every polynomial representation is a direct sum of finitely many
  representations of covariant types.** The field has characteristic zero.
* `GlRep.tensorPower ρ r`: the tensor power `ρ^(⊗ r)`. The tensor powers of the defining representation are
  polynomial. So **all subrepresentations and all invariant subspaces of the tensor powers of the defining
  representation are direct sums of representations of covariant types** (`tensorPower_exists_isSumCovariant`,
  `exists_isSumCovariant_of_isInvariant`).

*Proof.* A subrepresentation of a balanced representation with a finite basis and a positive rational form is a direct
sum of irreducible representations (`HasRationalForm.exists_decomposition`). Their weights are not negative, so they are
of covariant type by the classification (`IsIrreducible.exists_isCovariant`).

*Sources.* For the tensor powers of `V` this is due to A. Sergeev, Mat. Sb. 123 (1984) 422, and A. Berele and A. Regev,
Adv. Math. 64 (1987) 118; see S.-J. Cheng and W. Wang, arXiv:1001.0074, Theorem 3.3.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open LinearOPE

universe u v

namespace GlRep

/-! ### Direct sums of representations with given types -/

section Sums

variable {K : Type*} [Field K] {I : Type*} [DecidableEq I] {p : I → Parity} {J J' : Type*} {ρ : GlRep K p J}
  {σ : GlRep K p J'} {κ κ' : Type*}

variable (ρ) in
/-- **Direct sums of representations of covariant types.** The representation is equivalent to a direct sum of
representations `X_k` with finite bases, where `X_k` has the covariant type `t k`. -/
def IsSumCovariant (t : κ → YoungDiagram) : Prop :=
  ∃ (d : κ → ℕ) (X : ∀ k, GlRep K p (Fin (d k))), (∀ k, (X k).IsCovariant (t k)) ∧ ρ.Equivalent (sigma X)

variable (ρ) in
/-- **Direct sums of representations of contravariant types.** The representation is equivalent to a direct sum of
representations `X_k` with finite bases, where `X_k` has the contravariant type `t k`. -/
def IsSumContravariant (t : κ → YoungDiagram) : Prop :=
  ∃ (d : κ → ℕ) (X : ∀ k, GlRep K p (Fin (d k))), (∀ k, (X k).IsContravariant (t k)) ∧ ρ.Equivalent (sigma X)

/-- A representation that is equivalent to a direct sum of representations of the covariant types `t k` is such a direct
sum. -/
theorem IsSumCovariant.of_equivalent {t : κ → YoungDiagram} (h : σ.IsSumCovariant t) (e : ρ.Equivalent σ) :
    ρ.IsSumCovariant t := by
  obtain ⟨d, X, h1, h2⟩ := h
  exact ⟨d, X, h1, e.trans h2⟩

/-- A bijection of the index sets changes the family of the types of the summands accordingly. -/
theorem IsSumCovariant.comp_equiv {t : κ → YoungDiagram} (h : ρ.IsSumCovariant t) (e : κ' ≃ κ) :
    ρ.IsSumCovariant fun k => t (e k) := by
  obtain ⟨d, X, h1, h2⟩ := h
  exact ⟨fun k => d (e k), fun k => X (e k), fun k => h1 (e k), h2.trans (sigma_equivalent X e)⟩

/-- For every summand of a direct sum of representations of covariant types there is a subrepresentation of the same
covariant type. -/
theorem IsSumCovariant.exists_hom {t : κ → YoungDiagram} (h : ρ.IsSumCovariant t) (k : κ) :
    ∃ (d : ℕ) (X : GlRep K p (Fin d)) (f : (Fin d →₀ K) →ₗ[K] (J →₀ K)), X.IsCovariant (t k) ∧ X.IsHom ρ f ∧
      Function.Injective f := by
  obtain ⟨d, X, h1, g, hg⟩ := h
  refine ⟨d k, X k, g.symm.toLinearMap ∘ₗ sigmaIncl K (fun k => Fin (d k)) k, h1 k,
    hg.symm.comp (isHom_sigmaIncl X k), ?_⟩
  rw [LinearMap.coe_comp]
  exact g.symm.injective.comp (sigmaIncl_injective k)

/-- **Direct sums without repetition.** Let `ρ` be a direct sum of finitely many representations of covariant types. If
two highest vectors of `ρ` with the same weight, for one fixed order, are always proportional, then the types of the
summands are different. So the direct sum is indexed by a finite set `T` of diagrams, and the summand of `s ∈ T` has the
covariant type `s`. -/
theorem IsSumCovariant.exists_finset [CharZero K] {n : ℕ} {t : Fin n → YoungDiagram} (h : ρ.IsSumCovariant t)
    {o : List I} (ho : IsOrder o) (hmult : ∀ {w : I → ℤ} {u u' : J →₀ K}, ρ.IsHighest o w u → ρ.IsHighest o w u' →
      ∃ c : K, u' = c • u) : ∃ T : Finset YoungDiagram, ρ.IsSumCovariant fun s : T => (s : YoungDiagram) := by
  classical
  have hinj : Function.Injective t := by
    obtain ⟨d, X, h1, g, hg⟩ := h
    intro k k' hkk
    by_contra hne
    obtain ⟨-, x, hx⟩ := (h1 k).exists_isHighest ho
    obtain ⟨-, x', hx'⟩ := (h1 k').exists_isHighest ho
    rw [← hkk] at hx'
    have key : ∀ (k : Fin n) {x : Fin (d k) →₀ K} {w : I → ℤ}, (X k).IsHighest o w x →
        ρ.IsHighest o w (g.symm (sigmaIncl K _ k x)) := fun k x w hx => by
      have h2 := hx.map (isHom_sigmaIncl X k).map_op fun h =>
        hx.ne_zero ((map_eq_zero_iff _ (sigmaIncl_injective k)).mp h)
      exact h2.map (f := g.symm.toLinearMap) hg.symm.map_op fun h => h2.ne_zero (g.symm.map_eq_zero_iff.mp h)
    obtain ⟨c, hc⟩ := hmult (key k hx) (key k' hx')
    have h2 := congrArg (fun u => sigmaProj K (fun k => Fin (d k)) k' (g u)) hc
    simp only [map_smul, LinearEquiv.apply_symm_apply, sigmaProj_sigmaIncl, sigmaProj_sigmaIncl_of_ne hne,
      smul_zero] at h2
    exact hx'.ne_zero h2
  let e : {s // s ∈ Finset.univ.image t} ≃ Fin n :=
    (Equiv.ofBijective
      (fun k => (⟨t k, Finset.mem_image_of_mem t (Finset.mem_univ k)⟩ : {s // s ∈ Finset.univ.image t}))
      ⟨fun k k' h => hinj (congrArg Subtype.val h), fun ⟨s, hs⟩ => by
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hs
        exact ⟨k, rfl⟩⟩).symm
  refine ⟨Finset.univ.image t, ?_⟩
  convert h.comp_equiv e using 1
  funext s
  exact (congrArg Subtype.val (e.symm_apply_apply s)).symm

end Sums

/-! ### Polynomial representations -/

section Polynomial

variable {K : Type*} [Field K] [CharZero K] {I : Type u} [DecidableEq I] [Fintype I] {p : I → Parity} {J J' : Type*}
  {ρ : GlRep K p J} {σ : GlRep K p J'}

variable (ρ) in
/-- **Polynomial representations**: in this file a representation is called polynomial if it is a subrepresentation of a
balanced representation with a finite basis, nonnegative weights and a positive rational form. By
`IsPolynomial.exists_isSumCovariant` it is a direct sum of representations of covariant types. The definition includes
that the parity of a basis vector is determined by its weight, up to a constant. So the direct sum of the defining
representation and of the same representation with the opposite parities is not polynomial in this sense. -/
def IsPolynomial : Prop :=
  ∃ (L : Type u) (_ : Finite L) (τ : GlRep K p L) (f : (J →₀ K) →ₗ[K] (L →₀ K)), τ.HasRationalForm ∧ τ.IsBalanced ∧
    (∀ j i, 0 ≤ τ.wt j i) ∧ ρ.IsHom τ f ∧ Function.Injective f

omit [CharZero K] in
/-- A subrepresentation of a polynomial representation is polynomial. -/
theorem IsPolynomial.of_injective (h : σ.IsPolynomial) {f : (J →₀ K) →ₗ[K] (J' →₀ K)} (hf : ρ.IsHom σ f)
    (hi : Function.Injective f) : ρ.IsPolynomial := by
  obtain ⟨L, hL, τ, g, h1, h2, h3, h4, h5⟩ := h
  exact ⟨L, hL, τ, g ∘ₗ f, h1, h2, h3, h4.comp hf, h5.comp hi⟩

omit [CharZero K] in
/-- A representation that is equivalent to a polynomial one is polynomial. -/
theorem IsPolynomial.of_equivalent (h : σ.IsPolynomial) (e : ρ.Equivalent σ) : ρ.IsPolynomial := by
  obtain ⟨f, hf⟩ := e
  exact h.of_injective hf f.injective

/-- **Representations of covariant type are polynomial.** -/
theorem IsCovariant.isPolynomial {l : YoungDiagram} (h : ρ.IsCovariant l) : ρ.IsPolynomial := h.exists_embedding

/-- The tensor product of two polynomial representations is polynomial. -/
theorem IsPolynomial.tensor (hρ : ρ.IsPolynomial) (hσ : σ.IsPolynomial) : (ρ.tensor σ).IsPolynomial := by
  obtain ⟨L, _, τ, f, h1, h2, h3, h4, h5⟩ := hρ
  obtain ⟨L', _, τ', f', h1', h2', h3', h4', h5'⟩ := hσ
  exact ⟨L × L', inferInstance, τ.tensor τ', mapPair f f', h1.tensor h1', h2.tensor h2',
    fun j i => add_nonneg (h3 _ _) (h3' _ _), h4.tensor h4', mapPair_injective h5 h5'⟩

omit [CharZero K] in
/-- A balanced representation with a finite basis, nonnegative weights and a positive rational form is polynomial. -/
theorem isPolynomial_of_form {J : Type u} [Finite J] {ρ : GlRep K p J} (h1 : ρ.HasRationalForm) (h2 : ρ.IsBalanced)
    (h3 : ∀ j i, 0 ≤ ρ.wt j i) : ρ.IsPolynomial :=
  ⟨J, inferInstance, ρ, LinearMap.id, h1, h2, h3, ⟨fun _ _ => rfl, fun _ => rfl⟩, Function.injective_id⟩

/-- The symmetric powers of the defining representation are polynomial. -/
theorem isPolynomial_sym (b : ℕ) : (sym K p b).IsPolynomial :=
  isPolynomial_of_form (hasRationalForm_sym b) (isBalanced_sym b) fun m i => by
    rw [sym_wt]
    exact Int.natCast_nonneg _

variable (K p) in
omit [CharZero K] in
/-- The defining representation is polynomial. -/
theorem isPolynomial_vectorRep : (vectorRep K p).IsPolynomial := by
  refine isPolynomial_of_form hasRationalForm_vectorRep ⟨.even, fun a => ?_⟩ fun a i => ?_
  · change p a = _ + weightParity p fun i => if a = i then 1 else 0
    have h1 : (∑ i, if p i = .odd then (if a = i then (1 : ℤ) else 0) else 0) = if p a = .odd then 1 else 0 := by
      rw [Finset.sum_eq_single a (fun i _ hi => by simp [Ne.symm hi]) (by simp)]
      simp
    rw [weightParity, h1]
    cases p a <;> simp
  · change 0 ≤ (if a = i then (1 : ℤ) else 0)
    split_ifs <;> decide

omit [CharZero K] in
/-- The restriction of a polynomial representation to an index set from which only even indices are removed is
polynomial. -/
theorem IsPolynomial.restrict (h : ρ.IsPolynomial) {I' : Type u} [DecidableEq I'] [Fintype I'] {e : I' → I}
    (he : Function.Injective e) (hodd : ∀ i, p i = .odd → i ∈ Set.range e) : (ρ.restrict he).IsPolynomial := by
  obtain ⟨L, hL, τ, f, h1, h2, h3, h4, h5⟩ := h
  exact ⟨L, hL, τ.restrict he, f, h1.restrict he, h2.restrict he hodd, fun j i => h3 j (e i), h4.restrict he, h5⟩

/-- **Polynomial representations are direct sums of finitely many representations of covariant types.** -/
theorem IsPolynomial.exists_isSumCovariant (h : ρ.IsPolynomial) :
    ∃ (n : ℕ) (t : Fin n → YoungDiagram), ρ.IsSumCovariant t := by
  obtain ⟨L, _, τ, f, h1, h2, h3, h4, h5⟩ := h
  -- the image of `ρ` is a direct sum of irreducible representations
  obtain ⟨n, d, X, F, hX, hF, hi, hr⟩ :=
    h1.exists_decomposition h2 (isOrder_evenOdd p) (isInvariant_range h4.map_op)
  -- the isomorphism between the two representations with the same image
  let e₁ := LinearEquiv.ofInjective f h5
  let e₂ := LinearEquiv.ofInjective F hi
  let e := e₁.trans ((LinearEquiv.ofEq _ _ hr.symm).trans e₂.symm)
  have he : ∀ v, F (e v) = f v := fun v => by
    have h6 : e₂ (e v) = LinearEquiv.ofEq _ _ hr.symm (e₁ v) := e₂.apply_symm_apply _
    exact congrArg Subtype.val h6
  have he' : ρ.Equivalent (sigma X) := ⟨e, fun x v => hi (by
      rw [LinearEquiv.coe_coe, he, hF.map_op, he, h4.map_op]), fun v => hi (by
      rw [LinearEquiv.coe_coe, he, hF.map_sign, he, h4.map_sign])⟩
  -- the weights of the summands are nonnegative
  have hw : ∀ k j i, 0 ≤ (X k).wt j i := fun k j i => by
    have h6 : F (sigmaIncl K _ k (Finsupp.single j 1)) ≠ 0 := fun h7 => one_ne_zero (Finsupp.single_eq_zero.mp
      ((map_eq_zero_iff _ (sigmaIncl_injective k)).mp ((map_eq_zero_iff F hi).mp h7)))
    obtain ⟨l, hl⟩ := Finsupp.ne_iff.mp h6
    have h7 : τ.HasWeight ((X k).wt j) (F (sigmaIncl K _ k (Finsupp.single j 1))) :=
      ((hasWeight_single j 1).map (isHom_sigmaIncl X k).map_op).map hF.map_op
    rw [← hasWeight_iff.mp h7 l hl]
    exact h3 l i
  choose t ht using fun k => (hX k).exists_isCovariant (hw k)
  exact ⟨n, t, d, X, ht, he'⟩

omit [CharZero K] [Fintype I] in
/-- If the image of a homomorphism `f` belongs to the image of an injective homomorphism `g`, then `f` factors through
`g`. -/
private theorem exists_factor {J'' : Type*} {τ : GlRep K p J'} {X : GlRep K p J''}
    {f : (J'' →₀ K) →ₗ[K] (J' →₀ K)} {g : (J →₀ K) →ₗ[K] (J' →₀ K)} (hf : X.IsHom τ f) (hg : ρ.IsHom τ g)
    (hi : Function.Injective g) (h : LinearMap.range f ≤ LinearMap.range g) :
    ∃ f' : (J'' →₀ K) →ₗ[K] (J →₀ K), X.IsHom ρ f' ∧ ∀ u, g (f' u) = f u := by
  let e := LinearEquiv.ofInjective g hi
  let f' : (J'' →₀ K) →ₗ[K] (J →₀ K) := e.symm.toLinearMap ∘ₗ f.codRestrict (LinearMap.range g) fun u => h ⟨u, rfl⟩
  have h1 : ∀ u, g (f' u) = f u := fun u => congrArg Subtype.val (e.apply_symm_apply ⟨f u, h ⟨u, rfl⟩⟩)
  exact ⟨f', ⟨fun x u => hi (by rw [h1, hg.map_op, h1, hf.map_op]), fun u => hi (by
    rw [h1, hg.map_sign, h1, hf.map_sign])⟩, h1⟩

/-- **Invariant subspaces of polynomial representations** are the images of polynomial representations under injective
homomorphisms. -/
theorem IsPolynomial.exists_subrep (h : ρ.IsPolynomial) {S : Submodule K (J →₀ K)} (hS : ρ.IsInvariant S) :
    ∃ (n : ℕ) (X : GlRep K p (Fin n)) (f : (Fin n →₀ K) →ₗ[K] (J →₀ K)), X.IsPolynomial ∧ X.IsHom ρ f ∧
      Function.Injective f ∧ LinearMap.range f = S := by
  have hρ := h
  obtain ⟨L, _, τ, g, h1, h2, -, h3, h4⟩ := h
  obtain ⟨n, X, f, hf, hr, hfh, -⟩ := h2.exists_subrep (IsInvariant.map h3.map_op hS)
  obtain ⟨f', hf', h5⟩ := exists_factor hfh h3 h4 (hr ▸ LinearMap.map_le_range)
  have hi : Function.Injective f' := fun u u' h6 => hf (by rw [← h5, ← h5, h6])
  refine ⟨n, X, f', hρ.of_injective hf' hi, hf', hi, le_antisymm ?_ fun v hv => ?_⟩
  · rintro _ ⟨u, rfl⟩
    obtain ⟨v, hv, h6⟩ : f u ∈ S.map g := hr ▸ ⟨u, rfl⟩
    rwa [h4 (h6.trans (h5 u).symm)] at hv
  · obtain ⟨u, hu⟩ : g v ∈ LinearMap.range f := hr ▸ ⟨v, hv, rfl⟩
    exact ⟨u, h4 ((h5 u).trans hu)⟩

/-- **Highest vectors in polynomial representations.** If a polynomial representation has a highest vector whose weight
is the reading of `l`, where nothing of `l` is left after the last index, then it has a subrepresentation of covariant
type `l`. -/
theorem IsPolynomial.exists_subrep_of_isHighest (h : ρ.IsPolynomial) {o : List I} (ho : IsOrder o) {l : YoungDiagram}
    {v : J →₀ K} (hv : ρ.IsHighest o (fun i => diagramReading p l o i) v) (hl : diagramRest p l o = ⊥) :
    ∃ (n : ℕ) (X : GlRep K p (Fin n)) (f : (Fin n →₀ K) →ₗ[K] (J →₀ K)), X.IsCovariant l ∧ X.IsHom ρ f ∧
      Function.Injective f := by
  obtain ⟨L, _, τ, g, h1, h2, -, h3, h4⟩ := h
  have h5 := hv.map h3.map_op fun h => hv.ne_zero ((map_eq_zero_iff g h4).mp h)
  obtain ⟨n, X, f, hf, hr, hfh, -⟩ := h2.exists_subrep (τ.isInvariant_gen (g v))
  obtain ⟨x, hx⟩ : g v ∈ LinearMap.range f := hr ▸ τ.mem_gen _
  have hX : X.IsCovariant l := ⟨(isIrreducible_iff_range hfh.map_op hf).mpr (hr ▸ h1.isIrreducibleOn_gen ho h5), o, ho,
    hl, x, (hx ▸ h5).of_map hfh.map_op hf⟩
  -- the image of `X` belongs to the image of `ρ`
  obtain ⟨f', hf', h6⟩ := exists_factor hfh h3 h4 (hr ▸ τ.gen_le (isInvariant_range h3.map_op) ⟨v, rfl⟩)
  exact ⟨n, X, f', hX, hf', fun u u' h7 => hf (by rw [← h6, ← h6, h7])⟩

end Polynomial

/-! ### Tensor powers -/

section TensorPowers

/-- The basis of the tensor power with `r` factors: `(j_1, (j_2, (…, ())))`. -/
def TensorIndex (J : Type v) : ℕ → Type v
  | 0 => PUnit
  | r + 1 => J × TensorIndex J r

variable {K : Type*} [Field K] {I : Type u} [DecidableEq I] {p : I → Parity} {J J' : Type*}

/-- **The tensor power `ρ^(⊗ r)`.** For `r = 0` this is the trivial representation of dimension one. -/
def tensorPower (ρ : GlRep K p J) : (r : ℕ) → GlRep K p (TensorIndex J r)
  | 0 => zeroAction K p fun _ => .even
  | r + 1 => ρ.tensor (tensorPower ρ r)

variable [CharZero K] [Fintype I]

/-- The tensor powers of a polynomial representation are polynomial. -/
theorem IsPolynomial.tensorPower {ρ : GlRep K p J} (hρ : ρ.IsPolynomial) (r : ℕ) : (ρ.tensorPower r).IsPolynomial := by
  induction r with
  | zero =>
    -- the trivial representation on a basis in the universe of `I`
    let g : (TensorIndex J 0 →₀ K) ≃ₗ[K] (PUnit.{u + 1} →₀ K) := Finsupp.domLCongr ⟨fun _ => .unit, fun _ => .unit,
      fun _ => rfl, fun _ => rfl⟩
    refine ⟨PUnit, inferInstance, zeroAction K p fun _ => .even, g.toLinearMap,
      ⟨fun _ => 1, fun _ => one_pos, fun _ _ _ => ⟨0, Rat.cast_zero.symm⟩, fun _ _ _ _ => rfl⟩, ⟨.even, fun _ => ?_⟩,
      fun _ _ => le_rfl, ⟨fun x v => ?_, fun v => ?_⟩, g.injective⟩
    · change Parity.even = _ + weightParity p fun _ => 0
      simp [weightParity]
    · rw [GlRep.tensorPower, zeroAction_op, zeroAction_op, map_zero]
    · rw [GlRep.tensorPower, zeroAction_signOp, zeroAction_signOp]
  | succ r ih => exact hρ.tensor ih

/-- **Subrepresentations of the tensor powers of the defining representation** are direct sums of representations of
covariant types. -/
theorem tensorPower_exists_isSumCovariant (r : ℕ) {ρ : GlRep K p J}
    {f : (J →₀ K) →ₗ[K] (TensorIndex I r →₀ K)} (hf : ρ.IsHom ((vectorRep K p).tensorPower r) f)
    (hi : Function.Injective f) : ∃ (n : ℕ) (t : Fin n → YoungDiagram), ρ.IsSumCovariant t :=
  (((isPolynomial_vectorRep K p).tensorPower r).of_injective hf hi).exists_isSumCovariant

/-- **Invariant subspaces of the tensor powers of the defining representation** are direct sums of representations of
covariant types. -/
theorem exists_isSumCovariant_of_isInvariant {r : ℕ} {S : Submodule K (TensorIndex I r →₀ K)}
    (hS : ((vectorRep K p).tensorPower r).IsInvariant S) :
    ∃ (m : ℕ) (X : GlRep K p (Fin m)) (f : (Fin m →₀ K) →ₗ[K] (TensorIndex I r →₀ K)),
      X.IsHom ((vectorRep K p).tensorPower r) f ∧ Function.Injective f ∧ LinearMap.range f = S ∧
        ∃ (n : ℕ) (t : Fin n → YoungDiagram), X.IsSumCovariant t := by
  obtain ⟨m, X, f, hX, hf, hi, hr⟩ := ((isPolynomial_vectorRep K p).tensorPower r).exists_subrep hS
  exact ⟨m, X, f, hf, hi, hr, hX.exists_isSumCovariant⟩

end TensorPowers

end GlRep

end VertexAlgebraTools
