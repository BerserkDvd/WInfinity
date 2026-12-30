module

public import Mathlib.LinearAlgebra.Dimension.Finite
public import VertexAlgebraTools.Representations.OddReflections
public import VertexAlgebraTools.Representations.Supertranspose

/-!
# Homomorphisms, contravariant types, and bases of invariant subspaces

Let `ρ` and `σ` be representations of `𝔤𝔩(I)` over a field of characteristic zero.

* `GlRep.IsHom ρ σ f`: the linear map `f` commutes with the matrix units and preserves the parity.
  `GlRep.Equivalent ρ σ`: there is an isomorphism with these two properties.
* `isContravariant_iff`: a representation is of contravariant type `l` if and only if its twist by the supertranspose is
  of covariant type `l`. So the theorem on orders and readings holds for contravariant types
  (`IsContravariant.exists_isLowest`).
* `GlRep.IsBalanced`: the parity of a basis vector is the parity of the sum of its weights for the odd indices, up to a
  constant. Irreducible representations have this property (`IsIrreducible.isBalanced`). A linear map between balanced
  representations that commutes with the matrix units preserves the parity up to a constant sign
  (`map_signOp_of_balanced`).
* `IsIrreducible.exists_equivalent`: two irreducible representations with highest vectors of the same weight for one
  order are equivalent, up to a shift of the parities. So the covariant type determines the representation up to a shift
  of the parities (`IsCovariant.exists_equivalent`). Conversely, the covariant type is determined by the representation
  (`IsCovariant.unique`).
* `IsBalanced.exists_subrep`: an invariant subspace of a balanced representation with a finite basis is the image of a
  representation under an injective homomorphism.

*Proof of the last statement.* An invariant subspace is spanned by its weight vectors (`IsInvariant.span_weight`). One
chooses a basis of weight vectors. The matrix entries of the matrix units in this basis define a representation, and
the parities are determined by the weights (`ofWeights`).
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open LinearOPE

namespace GlRep

/-! ### Homomorphisms -/

section Homomorphisms

variable {K : Type*} [CommRing K] {I : Type*} [DecidableEq I] {p : I → Parity} {J J' J'' : Type*} {ρ : GlRep K p J}
  {σ : GlRep K p J'} {τ : GlRep K p J''}

variable (ρ σ) in
/-- **Homomorphisms**: linear maps that commute with the matrix units and preserve the parity. -/
structure IsHom (f : (J →₀ K) →ₗ[K] (J' →₀ K)) : Prop where
  /-- The map commutes with the matrix units. -/
  map_op : ∀ x v, f (ρ.op x v) = σ.op x (f v)
  /-- The map preserves the parity. -/
  map_sign : ∀ v, f (ρ.signOp .odd v) = σ.signOp .odd (f v)

variable (ρ σ) in
/-- **Equivalent representations**: there is an isomorphism that commutes with the matrix units and preserves the
parity. -/
def Equivalent : Prop := ∃ f : (J →₀ K) ≃ₗ[K] (J' →₀ K), ρ.IsHom σ f

/-- Homomorphisms commute with the sign operators for both parities. -/
theorem IsHom.map_signOp {f : (J →₀ K) →ₗ[K] (J' →₀ K)} (hf : ρ.IsHom σ f) (q : Parity) (v : J →₀ K) :
    f (ρ.signOp q v) = σ.signOp q (f v) := by
  cases q
  · rw [signOp_even, signOp_even]
  · exact hf.map_sign v

/-- The composition of two homomorphisms is a homomorphism. -/
theorem IsHom.comp {g : (J' →₀ K) →ₗ[K] (J'' →₀ K)} {f : (J →₀ K) →ₗ[K] (J' →₀ K)} (hg : σ.IsHom τ g)
    (hf : ρ.IsHom σ f) : ρ.IsHom τ (g ∘ₗ f) :=
  ⟨fun x v => by rw [LinearMap.comp_apply, hf.map_op, hg.map_op, LinearMap.comp_apply],
    fun v => by rw [LinearMap.comp_apply, hf.map_sign, hg.map_sign, LinearMap.comp_apply]⟩

/-- The inverse of a bijective homomorphism is a homomorphism. -/
theorem IsHom.symm {f : (J →₀ K) ≃ₗ[K] (J' →₀ K)} (hf : ρ.IsHom σ f) : σ.IsHom ρ (f.symm : (J' →₀ K) →ₗ[K] _) :=
  ⟨fun x v => f.injective (by
      have h := hf.map_op x (f.symm v)
      simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h ⊢
      exact h.symm),
    fun v => f.injective (by
      have h := hf.map_sign (f.symm v)
      simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h ⊢
      exact h.symm)⟩

/-- A homomorphism of two representations is a homomorphism if the parities of both are shifted by the same parity. -/
theorem IsHom.shift {f : (J →₀ K) →ₗ[K] (J' →₀ K)} (hf : ρ.IsHom σ f) (q : Parity) :
    (ρ.shift q).IsHom (σ.shift q) f :=
  ⟨hf.map_op, fun v => by rw [shift_signOp, shift_signOp, map_smul, hf.map_sign]⟩

/-- A homomorphism of representations of `𝔤𝔩(I)` is a homomorphism of the restricted representations of `𝔤𝔩(I')`. -/
theorem IsHom.restrict {I' : Type*} [DecidableEq I'] {e : I' → I} (he : Function.Injective e)
    {f : (J →₀ K) →ₗ[K] (J' →₀ K)} (hf : ρ.IsHom σ f) : (ρ.restrict he).IsHom (σ.restrict he) f :=
  ⟨fun x v => hf.map_op (e x.1, e x.2) v, hf.map_sign⟩

/-- Every representation is equivalent to itself. -/
theorem Equivalent.refl (ρ : GlRep K p J) : ρ.Equivalent ρ := ⟨LinearEquiv.refl K _, fun _ _ => rfl, fun _ => rfl⟩

/-- Equivalence is symmetric. -/
theorem Equivalent.symm (h : ρ.Equivalent σ) : σ.Equivalent ρ := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f.symm, hf.symm⟩

/-- Equivalence is transitive. -/
theorem Equivalent.trans (h : ρ.Equivalent σ) (h' : σ.Equivalent τ) : ρ.Equivalent τ := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  exact ⟨f.trans g, hg.comp hf⟩

/-- The image of an invariant subspace under a map that commutes with the matrix units is invariant. -/
theorem IsInvariant.map {f : (J →₀ K) →ₗ[K] (J' →₀ K)} (hf : ∀ x v, f (ρ.op x v) = σ.op x (f v))
    {S : Submodule K (J →₀ K)} (hS : ρ.IsInvariant S) : σ.IsInvariant (S.map f) := by
  rintro x _ ⟨v, hv, rfl⟩
  exact ⟨_, hS x v hv, hf x v⟩

/-- The image of a map that commutes with the matrix units is an invariant subspace. -/
theorem isInvariant_range {f : (J →₀ K) →ₗ[K] (J' →₀ K)} (hf : ∀ x v, f (ρ.op x v) = σ.op x (f v)) :
    σ.IsInvariant (LinearMap.range f) := by
  rintro x _ ⟨v, rfl⟩
  exact ⟨_, hf x v⟩

/-- The inverse image of an invariant subspace under a map that commutes with the matrix units is invariant. -/
theorem IsInvariant.comap {f : (J →₀ K) →ₗ[K] (J' →₀ K)} (hf : ∀ x v, f (ρ.op x v) = σ.op x (f v))
    {S : Submodule K (J' →₀ K)} (hS : σ.IsInvariant S) : ρ.IsInvariant (S.comap f) := fun x v hv => by
  rw [Submodule.mem_comap, hf]
  exact hS x _ hv

/-- A representation that is isomorphic to an irreducible one is irreducible. Here the isomorphism only has to commute
with the matrix units. -/
theorem IsIrreducible.of_equiv (hρ : ρ.IsIrreducible) (f : (J →₀ K) ≃ₗ[K] (J' →₀ K))
    (hf : ∀ x v, f (ρ.op x v) = σ.op x (f v)) [Nontrivial K] : σ.IsIrreducible := by
  constructor
  · by_contra h
    rw [not_nonempty_iff] at h
    obtain ⟨j⟩ := hρ.1
    have h1 : Finsupp.single j (1 : K) = 0 := f.injective (Subsingleton.elim _ _)
    exact one_ne_zero (Finsupp.single_eq_zero.mp h1)
  · intro S hS
    refine (hρ.2 _ (hS.comap (f := (f : (J →₀ K) →ₗ[K] (J' →₀ K))) hf)).imp (fun h => ?_) fun h => ?_
    · rw [Submodule.eq_bot_iff] at h ⊢
      intro v hv
      have h1 := h (f.symm v) (by rw [Submodule.mem_comap]; simpa using hv)
      rw [← f.apply_symm_apply v, h1, map_zero]
    · rw [Submodule.eq_top_iff'] at h ⊢
      intro v
      have h1 := h (f.symm v)
      rw [Submodule.mem_comap] at h1
      simpa using h1

end Homomorphisms

/-! ### Highest vectors, types and the twist -/

section Highest

variable {K : Type*} [Field K] {I : Type*} [DecidableEq I] {p : I → Parity} {J J' : Type*} {ρ : GlRep K p J}
  {σ : GlRep K p J'}

/-- The image of a highest vector under a map that commutes with the matrix units is a highest vector of the same
weight, if it is not zero. -/
theorem IsHighest.map {o : List I} {w : I → ℤ} {v : J →₀ K} (hv : ρ.IsHighest o w v)
    {f : (J →₀ K) →ₗ[K] (J' →₀ K)} (hf : ∀ x v, f (ρ.op x v) = σ.op x (f v)) (h0 : f v ≠ 0) :
    σ.IsHighest o w (f v) :=
  ⟨h0, hv.weight.map hf, hv.raise.imp fun {a b} h => by rw [← hf, h, map_zero]⟩

/-- A vector is a highest vector if its image under an injective map that commutes with the matrix units is a highest
vector. -/
theorem IsHighest.of_map {o : List I} {w : I → ℤ} {v : J →₀ K} {f : (J →₀ K) →ₗ[K] (J' →₀ K)}
    (hv : σ.IsHighest o w (f v)) (hf : ∀ x v, f (ρ.op x v) = σ.op x (f v)) (hi : Function.Injective f) :
    ρ.IsHighest o w v :=
  ⟨fun h => hv.ne_zero (by rw [h, map_zero]), fun i => hi (by rw [hf, hv.weight i, map_smul]),
    hv.raise.imp fun {a b} h => hi (by rw [hf, h, map_zero])⟩

/-- A representation that is isomorphic to one of covariant type `l` has the covariant type `l`. -/
theorem IsCovariant.of_equiv {l : YoungDiagram} (hρ : ρ.IsCovariant l) (f : (J →₀ K) ≃ₗ[K] (J' →₀ K))
    (hf : ∀ x v, f (ρ.op x v) = σ.op x (f v)) : σ.IsCovariant l := by
  obtain ⟨h1, o, ho, h2, v, hv⟩ := hρ
  exact ⟨h1.of_equiv f hf, o, ho, h2, f v, hv.map (f := (f : (J →₀ K) →ₗ[K] (J' →₀ K))) hf
    fun h => hv.ne_zero (f.map_eq_zero_iff.mp h)⟩

/-- A shift of the parities does not change the covariant type. -/
theorem isCovariant_shift {l : YoungDiagram} {q : Parity} : (ρ.shift q).IsCovariant l ↔ ρ.IsCovariant l :=
  ⟨fun ⟨h1, o, ho, h2, v, h3, h4, h5⟩ => ⟨h1, o, ho, h2, v, h3, h4, h5⟩,
    fun ⟨h1, o, ho, h2, v, h3, h4, h5⟩ => ⟨h1, o, ho, h2, v, h3, h4, h5⟩⟩

/-- A shift of the parities does not change the contravariant type. -/
theorem isContravariant_shift {l : YoungDiagram} {q : Parity} : (ρ.shift q).IsContravariant l ↔ ρ.IsContravariant l :=
  ⟨fun ⟨h1, o, ho, h2, v, h3, h4, h5⟩ => ⟨h1, o, ho, h2, v, h3, h4, h5⟩,
    fun ⟨h1, o, ho, h2, v, h3, h4, h5⟩ => ⟨h1, o, ho, h2, v, h3, h4, h5⟩⟩

/-- The highest vectors of the weight `w` of the twisted representation are the lowest vectors of the weight `-w` of the
representation, for the same order. -/
theorem isHighest_twist {o : List I} {w : I → ℤ} {v : J →₀ K} :
    ρ.twist.IsHighest o w v ↔ ρ.IsLowest o (fun i => -w i) v := by
  have h1 : ρ.twist.HasWeight w v ↔ ρ.HasWeight (fun i => -w i) v := by
    refine forall_congr' fun i => ?_
    rw [twist_op, Parity.add_self, Parity.koszulSign_even_right, neg_one_smul, neg_eq_iff_eq_neg, Int.cast_neg,
      neg_smul]
  exact ⟨fun h => ⟨h.ne_zero, h1.mp h.weight, h.raise.imp fun h => (ρ.twist_op_eq_zero_iff).mp h⟩,
    fun h => ⟨h.ne_zero, h1.mpr h.weight, h.lower.imp fun h => (ρ.twist_op_eq_zero_iff).mpr h⟩⟩

/-- **A representation has the contravariant type `l` if and only if its twist by the supertranspose has the covariant
type `l`.** -/
theorem isContravariant_iff {l : YoungDiagram} : ρ.IsContravariant l ↔ ρ.twist.IsCovariant l := by
  simp only [IsContravariant, IsCovariant, isHighest_twist, isIrreducible_twist]

/-- **Theorem on orders and readings, contravariant form.** A representation of contravariant type `l` has for every
order `o` of the indices a lowest vector whose weight is minus the reading of `l` along `o`, and nothing of `l` is left
after the last index. -/
theorem IsContravariant.exists_isLowest [CharZero K] {l : YoungDiagram} (h : ρ.IsContravariant l) {o : List I}
    (ho : IsOrder o) : diagramRest p l o = ⊥ ∧ ∃ v, ρ.IsLowest o (fun i => -(diagramReading p l o i : ℤ)) v := by
  obtain ⟨h1, v, hv⟩ := (isContravariant_iff.mp h).exists_isHighest ho
  exact ⟨h1, v, isHighest_twist.mp hv⟩

end Highest

/-! ### The parity of a weight, and balanced representations -/

section Balanced

variable {K : Type*} [Field K] [CharZero K] {I : Type*} [DecidableEq I] [Fintype I] {p : I → Parity} {J J' : Type*}

variable (p) in
omit [DecidableEq I] in
/-- The parity of the sum of the values of a weight at the odd indices. -/
def weightParity (w : I → ℤ) : Parity := if Even (∑ i, if p i = .odd then w i else 0) then .even else .odd

/-- The parity of the weight `w + ε_a - ε_b` differs from the parity of `w` by the parity `p a + p b` of the matrix unit
`E_ab`. -/
theorem weightParity_shift {w w' : I → ℤ} {a b : I}
    (h : ∀ c, w' c = w c + (if c = a then 1 else 0) - if c = b then 1 else 0) :
    weightParity p w' = p a + p b + weightParity p w := by
  have h1 : (∑ i, if p i = .odd then w' i else 0) = (∑ i, if p i = .odd then w i else 0) +
      (if p a = .odd then 1 else 0) - if p b = .odd then 1 else 0 := by
    have h2 : ∀ i, (if p i = .odd then w' i else 0) = (if p i = .odd then w i else 0) +
        (if i = a then if p a = .odd then 1 else 0 else 0) - if i = b then if p b = .odd then 1 else 0 else 0 := by
      intro i
      rw [h i]
      by_cases h3 : i = a <;> by_cases h4 : i = b
      · subst h3; subst h4; split_ifs <;> simp
      · subst h3; simp only [ite_true, ite_eq_right h4]; split_ifs <;> simp
      · subst h4; simp only [ite_true, ite_eq_right h3]; split_ifs <;> simp
      · simp only [ite_eq_right h3, ite_eq_right h4]; split_ifs <;> simp
    simp only [h2, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [weightParity, weightParity, h1]
  generalize (∑ i, if p i = .odd then w i else 0) = n
  generalize p a = x
  generalize p b = y
  by_cases hn : Even n <;> cases x <;> cases y <;> simp [hn, parity_simps]

variable {ρ : GlRep K p J} {σ : GlRep K p J'}

variable (ρ) in
/-- **Balanced representations.** The parity of every basis vector is the parity of the sum of its weights for the odd
indices plus a constant `q`. So vectors of the same weight have the same parity. -/
def IsBalanced : Prop := ∃ q, ∀ j, ρ.par j = q + weightParity p (ρ.wt j)

/-- **Irreducible representations are balanced.** The basis vectors whose parity is equal to the parity of their weight
span an invariant subspace. So this property holds for all basis vectors or for none. -/
theorem IsIrreducible.isBalanced (hρ : ρ.IsIrreducible) : ρ.IsBalanced := by
  let S : Submodule K (J →₀ K) :=
    { carrier := {v | ∀ j, ρ.par j ≠ weightParity p (ρ.wt j) → v j = 0}
      add_mem' := fun hu hv j hj => by rw [Finsupp.add_apply, hu j hj, hv j hj, add_zero]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c v hv j hj => by rw [Finsupp.smul_apply, hv j hj, smul_zero] }
  have h1 : ρ.IsInvariant S := by
    rintro ⟨a, b⟩ v hv j hj
    by_contra h2
    obtain ⟨k, hk, h3⟩ := ρ.exists_of_op_apply_ne_zero h2
    refine hk (hv k fun h4 => hj ?_)
    rw [ρ.act_par _ _ _ (Finsupp.mem_support_iff.mpr h3), weightParity_shift (ρ.wt_eq h3), h4]
  have h2 : ∀ x y : Parity, x ≠ y → x = .odd + y := fun x y h => by
    cases x <;> cases y
    · exact absurd rfl h
    · rfl
    · rfl
    · exact absurd rfl h
  rcases hρ.2 S h1 with h | h
  · refine ⟨.odd, fun j => h2 _ _ fun h3 => ?_⟩
    have h4 : Finsupp.single j (1 : K) ∈ S := fun k hk => by
      refine Finsupp.single_eq_of_ne ?_
      rintro rfl
      exact hk h3
    rw [h, Submodule.mem_bot, Finsupp.single_eq_zero] at h4
    exact one_ne_zero h4
  · refine ⟨.even, fun j => ?_⟩
    rw [Parity.even_add]
    by_contra h3
    have h4 : Finsupp.single j (1 : K) ∈ S := h ▸ Submodule.mem_top
    have h5 := h4 j h3
    rw [Finsupp.single_eq_same] at h5
    exact one_ne_zero h5

/-- **Maps between balanced representations** that commute with the matrix units commute with the parity operator up to
a constant sign: they preserve the parity, if the constants `q` and `q'` in the definition of balanced representations
are equal, and reverse it otherwise. -/
theorem map_signOp_of_balanced {q q' : Parity} (hρ : ∀ j, ρ.par j = q + weightParity p (ρ.wt j))
    (hσ : ∀ j, σ.par j = q' + weightParity p (σ.wt j)) {f : (J →₀ K) →ₗ[K] (J' →₀ K)}
    (hf : ∀ x v, f (ρ.op x v) = σ.op x (f v)) (v : J →₀ K) :
    f (ρ.signOp .odd v) = Parity.koszulSign K .odd (q + q') • σ.signOp .odd (f v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv, smul_add]
  | single j c =>
    have h1 : σ.HasWeight (ρ.wt j) (f (Finsupp.single j c)) := (hasWeight_single j c).map hf
    ext i
    rw [signOp_single, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, Finsupp.smul_apply, Finsupp.smul_apply,
      signOp_apply, smul_eq_mul, smul_eq_mul]
    by_cases h2 : f (Finsupp.single j c) i = 0
    · rw [h2, mul_zero, mul_zero, mul_zero]
    · rw [hρ j, hσ i, hasWeight_iff.mp h1 i h2]
      generalize weightParity p (ρ.wt j) = x
      cases q <;> cases q' <;> cases x <;> simp [Parity.koszulSign]

/-- **Uniqueness of irreducible representations, with parities.** Two irreducible representations with highest vectors
of the same weight for the same order are equivalent, up to a shift of the parities. -/
theorem IsIrreducible.exists_equivalent {o : List I} {w : I → ℤ} {v : J →₀ K} {v' : J' →₀ K} (hρ : ρ.IsIrreducible)
    (hσ : σ.IsIrreducible) (ho : IsOrder o) (hv : ρ.IsHighest o w v) (hv' : σ.IsHighest o w v') :
    ∃ q, ρ.Equivalent (σ.shift q) := by
  obtain ⟨f, hf, -⟩ := hρ.exists_equiv hσ ho hv hv'
  obtain ⟨q, hq⟩ := hρ.isBalanced
  obtain ⟨q', hq'⟩ := hσ.isBalanced
  refine ⟨q + q', f, hf, fun u => ?_⟩
  rw [shift_signOp]
  exact map_signOp_of_balanced hq hq' hf u

/-- Two representations of the same covariant type are equivalent, up to a shift of the parities. -/
theorem IsCovariant.exists_equivalent {l : YoungDiagram} (hρ : ρ.IsCovariant l) (hσ : σ.IsCovariant l) :
    ∃ q, ρ.Equivalent (σ.shift q) := by
  obtain ⟨h1, o, ho, -, v, hv⟩ := hρ
  obtain ⟨-, v', hv'⟩ := hσ.exists_isHighest ho
  exact h1.exists_equivalent hσ.1 ho hv hv'

omit [Fintype I] in
/-- The covariant type of a representation is unique. -/
theorem IsCovariant.unique {l m : YoungDiagram} (hl : ρ.IsCovariant l) (hm : ρ.IsCovariant m) : l = m := by
  obtain ⟨-, o, ho, h1, v, hv⟩ := hl
  obtain ⟨h2, v', hv'⟩ := hm.exists_isHighest ho
  refine eq_of_diagramReading_eq ho.nodup (fun i _ => ?_) h1 h2
  exact_mod_cast (congrFun (hv.unique hm.1 ho hv').1 i).symm

/-! ### Bases of invariant subspaces -/

/-- **A representation that is given by the action of the matrix units and by the weights.** The parity of a basis
vector is the parity of its weight plus a constant `q`. The matrix units have the right parities, because `E_ab` changes
the weight by `ε_a - ε_b`. -/
def ofWeights (q : Parity) (act : I × I → J → J →₀ K) (wt : J → I → ℤ)
    (act_lin : ∀ x y j, Finsupp.linearCombination K (fun c => act c j) (glBracket p x y) =
      Finsupp.linearCombination K (act x) (act y j) - glSign K p x y • Finsupp.linearCombination K (act y) (act x j))
    (act_diag : ∀ i j, act (i, i) j = Finsupp.single j (wt j i : K)) : GlRep K p J where
  par j := q + weightParity p (wt j)
  act := act
  act_par x j i hi := by
    rw [weightParity_shift (wt_eq_of_act_ne_zero act_lin act_diag (Finsupp.mem_support_iff.mp hi))]
    generalize weightParity p (wt j) = y
    generalize p x.1 = a
    generalize p x.2 = b
    cases q <;> cases a <;> cases b <;> cases y <;> rfl
  act_lin := act_lin
  wt := wt
  act_diag := act_diag

/-- An invariant subspace is spanned by the weight vectors that it contains. -/
theorem IsInvariant.span_weight {S : Submodule K (J →₀ K)} (hS : ρ.IsInvariant S) :
    Submodule.span K {v | v ∈ S ∧ ∃ w, ρ.HasWeight w v} = S := by
  classical
  refine le_antisymm (Submodule.span_le.mpr fun v hv => hv.1) fun v hv => ?_
  choose u hu h using fun w => ρ.exists_weight_part (fun i => hS (i, i)) w hv
  -- every vector is the sum of its components `u w`
  have h1 : v = ∑ w ∈ v.support.image ρ.wt, u w := by
    ext j
    rw [Finsupp.finsetSum_apply]
    by_cases hj : v j = 0
    · refine hj.trans (Finset.sum_eq_zero fun w _ => ?_).symm
      by_cases h2 : ρ.wt j = w
      · rw [((h w) j).1 h2, hj]
      · exact ((h w) j).2 h2
    · rw [Finset.sum_eq_single (ρ.wt j) (fun w _ hw => ((h w) j).2 (Ne.symm hw))
        fun h2 => absurd (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr hj)) h2]
      exact (((h _) j).1 rfl).symm
  rw [h1]
  refine sum_mem fun w _ => Submodule.subset_span ⟨hu w, w, hasWeight_iff.mpr fun j hj => ?_⟩
  by_contra h2
  exact hj (((h w) j).2 h2)

/-- Invariant subspaces of balanced representations are mapped to themselves by the sign operators. So they are the sums
of their even and odd parts. -/
theorem IsBalanced.signOp_mem (hρ : ρ.IsBalanced) {S : Submodule K (J →₀ K)} (hS : ρ.IsInvariant S) (q : Parity)
    {v : J →₀ K} (hv : v ∈ S) : ρ.signOp q v ∈ S := by
  obtain ⟨q₀, hq₀⟩ := hρ
  rw [← hS.span_weight] at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨hv, w, hw⟩ := hv
    have h1 : ρ.signOp q v = Parity.koszulSign K q (q₀ + weightParity p w) • v := by
      ext j
      rw [signOp_apply, Finsupp.smul_apply, smul_eq_mul]
      by_cases hj : v j = 0
      · rw [hj, mul_zero, mul_zero]
      · rw [hq₀, hasWeight_iff.mp hw j hj]
    rw [h1]
    exact S.smul_mem _ hv
  | zero => rw [map_zero]; exact zero_mem _
  | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
  | smul c v _ hv => rw [map_smul]; exact S.smul_mem c hv

/-- **Bases of invariant subspaces.** An invariant subspace of a balanced representation with a finite basis is the
image of a balanced representation with a finite basis under an injective homomorphism. -/
theorem IsBalanced.exists_subrep [Finite J] (hρ : ρ.IsBalanced) {S : Submodule K (J →₀ K)} (hS : ρ.IsInvariant S) :
    ∃ (n : ℕ) (σ : GlRep K p (Fin n)) (f : (Fin n →₀ K) →ₗ[K] (J →₀ K)), Function.Injective f ∧
      LinearMap.range f = S ∧ σ.IsHom ρ f ∧ σ.IsBalanced := by
  -- a basis `B` of `S` that consists of weight vectors
  obtain ⟨b, hb, h1, h2⟩ := exists_linearIndependent K {v | v ∈ S ∧ ∃ w, ρ.HasWeight w v}
  have : Finite b := h2.finite
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin b
  let B : Fin n → (J →₀ K) := fun j => e.symm j
  have hB : ∀ j, B j ∈ S ∧ ∃ w, ρ.HasWeight w (B j) := fun j => hb (e.symm j).2
  choose hBS wt hwt using hB
  let f : (Fin n →₀ K) →ₗ[K] (J →₀ K) := Finsupp.linearCombination K B
  have hf : Function.Injective f := h2.comp _ e.symm.injective
  have hr : LinearMap.range f = S := by
    rw [Finsupp.range_linearCombination, ← hS.span_weight, ← h1]
    congr 1
    ext v
    constructor
    · rintro ⟨j, rfl⟩
      exact (e.symm j).2
    · intro hv
      exact ⟨e ⟨v, hv⟩, by simp [B]⟩
  have hf1 : ∀ j c, f (Finsupp.single j c) = c • B j := fun j c => Finsupp.linearCombination_single K c j
  -- the coordinates of the images of the basis vectors
  have h3 : ∀ x j, ∃ u, f u = ρ.op x (B j) := fun x j => by
    have h4 : ρ.op x (B j) ∈ LinearMap.range f := hr ▸ hS x _ (hBS j)
    exact h4
  choose act hact using h3
  have hop : ∀ x u, f (Finsupp.linearCombination K (act x) u) = ρ.op x (f u) := fun x u => by
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | single j c => rw [Finsupp.linearCombination_single, map_smul, hact, hf1, map_smul]
  obtain ⟨q, hq⟩ := hρ
  let σ : GlRep K p (Fin n) := ofWeights q act wt (fun x y j => hf (by
      have h4 : f (Finsupp.linearCombination K (fun c => act c j) (glBracket p x y)) =
          Finsupp.linearCombination K (fun c => ρ.op c (B j)) (glBracket p x y) := by
        rw [map_linComb]
        simp only [hact]
      rw [map_sub, map_smul, hop, hop, hact, hact, h4, ρ.op_op', add_sub_cancel_left])) (fun i j => hf (by
      rw [hact, hwt j i, hf1]))
  exact ⟨n, σ, f, hf, hr, ⟨hop, fun u => by
    rw [map_signOp_of_balanced (ρ := σ) (σ := ρ) (q := q) (q' := q) (fun _ => rfl) hq hop, Parity.add_self,
      Parity.koszulSign_even_right, one_smul]⟩, q, fun _ => rfl⟩

end Balanced

end GlRep

end VertexAlgebraTools
