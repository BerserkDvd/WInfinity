module

public import VertexAlgebraTools.Representations.BranchingRule
public import VertexAlgebraTools.Representations.SchurLemma
public import VertexAlgebraTools.Representations.PieriRule

/-!
# The rules for representations of contravariant types

The twist by the supertranspose exchanges covariant and contravariant types (`isContravariant_iff`,
`isCovariant_iff`). It is compatible with tensor products (`twist_tensor`) and direct sums (`twist_sigma`), and the
twist of the twist is equivalent to the representation (`twist_twist_equivalent`). In this way the theorems on
representations of covariant types give those for contravariant types. `V` is the defining representation.

* `IsContravariant.tensor_sym`: **the Pieri rule** for `ρ ⊗ Sym^b(V^*)`, where `ρ` is of contravariant type `r`. The
  symmetric power `Sym^b(V^*)` is the twist of `Sym^b(V)`: its basis consists of the monomials in the supercommuting
  variables `e_a^*`, and `E_ab` is the derivation with `e_a^* ↦ -(-1)^(|a|(|a|+|b|)) e_b^*` that annihilates the other
  variables.
* `IsContravariant.restrict`: **the branching rule** from `𝔤𝔩(M+1|L)` to `𝔤𝔩(M|L)`. The additional diagonal matrix
  unit multiplies the summand of type `k` by `-(|r| - |k|)`.
* `IsContravariant.exists_fin_basis`: a representation of contravariant type is isomorphic to one whose basis vectors
  are numbered by `0, …, d - 1`.
* `dual_tensorPower_exists_isSumContravariant`: subrepresentations of the tensor powers of the dual `V^*` are direct
  sums of representations of contravariant types. In all four statements the field has characteristic zero.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open LinearOPE

universe u

namespace GlRep

/-! ### The twist -/

section Twist

variable {K : Type*} [Field K] {I : Type*} [DecidableEq I] {p : I → Parity} {J J' : Type*} {ρ : GlRep K p J}
  {σ : GlRep K p J'}

/-- The sign operators do not change by the twist. -/
theorem twist_signOp (q : Parity) (v : J →₀ K) : ρ.twist.signOp q v = ρ.signOp q v := rfl

/-- A linear map commutes with the twisted matrix units if it commutes with the matrix units. -/
theorem map_twist_op {f : (J →₀ K) →ₗ[K] (J' →₀ K)} (hf : ∀ x v, f (ρ.op x v) = σ.op x (f v)) (x : I × I)
    (v : J →₀ K) : f (ρ.twist.op x v) = σ.twist.op x (f v) := by
  rw [twist_op, twist_op, map_smul, hf]

/-- A homomorphism of representations is a homomorphism of the twisted representations. -/
theorem IsHom.twist {f : (J →₀ K) →ₗ[K] (J' →₀ K)} (hf : ρ.IsHom σ f) : ρ.twist.IsHom σ.twist f :=
  ⟨map_twist_op hf.map_op, hf.map_sign⟩

/-- Twists of equivalent representations are equivalent. -/
theorem Equivalent.twist (h : ρ.Equivalent σ) : ρ.twist.Equivalent σ.twist := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, hf.twist⟩

/-- The parity operator as an isomorphism of vector spaces. -/
def signEquiv (ρ : GlRep K p J) : (J →₀ K) ≃ₗ[K] (J →₀ K) :=
  LinearEquiv.ofLinearMap (ρ.signOp .odd) (ρ.signOp .odd) (LinearMap.ext (ρ.signOp_self .odd))
    (LinearMap.ext (ρ.signOp_self .odd))

/-- The parity operator is a homomorphism from the twist of the twist to the representation. -/
theorem isHom_signEquiv (ρ : GlRep K p J) : ρ.twist.twist.IsHom ρ ρ.signEquiv := by
  refine ⟨fun x v => ?_, fun v => rfl⟩
  change ρ.signOp .odd (ρ.twist.twist.op x v) = ρ.op x (ρ.signOp .odd v)
  rw [twist_twist_op, map_smul, op_signOp, Parity.koszulSign_comm]

/-- **The twist of the twist** is equivalent to the representation. The isomorphism is the parity operator. -/
theorem twist_twist_equivalent (ρ : GlRep K p J) : ρ.twist.twist.Equivalent ρ := ⟨ρ.signEquiv, ρ.isHom_signEquiv⟩

/-- **The twist of a tensor product** is the tensor product of the twists. The isomorphism is the identity. -/
theorem twist_tensor (ρ : GlRep K p J) (σ : GlRep K p J') :
    (ρ.tensor σ).twist.IsHom (ρ.twist.tensor σ.twist) LinearMap.id := by
  refine ⟨fun x => LinearMap.congr_fun (linearMap_ext_coordTensor (f := (ρ.tensor σ).twist.op x)
    (g := (ρ.twist.tensor σ.twist).op x) fun u v => ?_), fun _ => rfl⟩
  rw [twist_op, tensor_op, tensor_op, twist_op, twist_op, smul_add, coordTensor_smul_left, coordTensor_smul_right,
    twist_signOp]
  dsimp only
  rw [Parity.add_comm (p x.2)]

/-- **The twist of a direct sum** is the direct sum of the twists. The isomorphism is the identity. -/
theorem twist_sigma {κ : Type*} {J : κ → Type*} (X : ∀ k, GlRep K p (J k)) :
    (sigma X).twist.IsHom (sigma fun k => (X k).twist) LinearMap.id := by
  refine ⟨fun x => LinearMap.congr_fun (linearMap_ext_sigma (f := (sigma X).twist.op x)
    (g := (sigma fun k => (X k).twist).op x) fun k u => ?_), fun _ => rfl⟩
  rw [twist_op, ← (isHom_sigmaIncl X k).map_op, ← (isHom_sigmaIncl (fun k => (X k).twist) k).map_op, twist_op, map_smul]

/-- Two representations on the same space are equivalent if the identity is a homomorphism. -/
private theorem equivalent_of_id {ρ σ : GlRep K p J} (h : ρ.IsHom σ LinearMap.id) : ρ.Equivalent σ :=
  ⟨LinearEquiv.refl K _, h.map_op, h.map_sign⟩

/-- Equivalent representations have the same covariant types. -/
theorem Equivalent.isCovariant_iff {l : YoungDiagram} (h : ρ.Equivalent σ) : ρ.IsCovariant l ↔ σ.IsCovariant l := by
  obtain ⟨f, hf⟩ := h
  exact ⟨fun h => h.of_equiv f hf.map_op, fun h => h.of_equiv f.symm hf.symm.map_op⟩

/-- Equivalent representations have the same contravariant types. -/
theorem Equivalent.isContravariant_iff {l : YoungDiagram} (h : ρ.Equivalent σ) :
    ρ.IsContravariant l ↔ σ.IsContravariant l := by
  rw [GlRep.isContravariant_iff, GlRep.isContravariant_iff, h.twist.isCovariant_iff]

/-- **Numbering the basis vectors.** Every representation of contravariant type `l` is isomorphic to a representation of
the same type whose basis vectors are numbered by `0, …, d - 1`. -/
theorem IsContravariant.exists_fin_basis [CharZero K] [Fintype I] {l : YoungDiagram} (hρ : ρ.IsContravariant l) :
    ∃ (d : ℕ) (ρ' : GlRep K p (Fin d)) (g : (Fin d →₀ K) ≃ₗ[K] (J →₀ K)), ρ'.IsHom ρ g ∧ ρ'.IsContravariant l := by
  have := hρ.finite
  obtain ⟨d, ρ', f, hf, hr, hhom, -⟩ := hρ.1.isBalanced.exists_subrep (S := ⊤) fun _ _ _ => Submodule.mem_top
  let g := LinearEquiv.ofBijective f ⟨hf, LinearMap.range_eq_top.mp hr⟩
  have hg : ρ'.IsHom ρ g := hhom
  exact ⟨d, ρ', g, hg, (Equivalent.isContravariant_iff ⟨g, hg⟩).mpr hρ⟩

/-- **A representation has the covariant type `l` if and only if its twist by the supertranspose has the contravariant
type `l`.** -/
theorem isCovariant_iff {l : YoungDiagram} : ρ.IsCovariant l ↔ ρ.twist.IsContravariant l := by
  rw [isContravariant_iff, ρ.twist_twist_equivalent.isCovariant_iff]

/-- **A representation is a direct sum of representations of contravariant types if and only if its twist is a direct
sum of representations of the same covariant types.** -/
theorem isSumContravariant_iff {κ : Type*} {t : κ → YoungDiagram} :
    ρ.IsSumContravariant t ↔ ρ.twist.IsSumCovariant t := by
  constructor
  · rintro ⟨d, X, h1, h2⟩
    exact ⟨d, fun k => (X k).twist, fun k => isContravariant_iff.mp (h1 k),
      h2.twist.trans (equivalent_of_id (twist_sigma X))⟩
  · rintro ⟨d, X, h1, h2⟩
    exact ⟨d, fun k => (X k).twist, fun k => isCovariant_iff.mp (h1 k),
      ρ.twist_twist_equivalent.symm.trans (h2.twist.trans (equivalent_of_id (twist_sigma X)))⟩

/-- A representation that is equivalent to a direct sum of representations of the contravariant types `t k` is a direct
sum of representations of these types. -/
theorem IsSumContravariant.of_equivalent {κ : Type*} {t : κ → YoungDiagram} (h : σ.IsSumContravariant t)
    (e : ρ.Equivalent σ) : ρ.IsSumContravariant t := by
  obtain ⟨d, X, h1, h2⟩ := h
  exact ⟨d, X, h1, e.trans h2⟩

/-- Two representations of the same contravariant type are equivalent, up to a shift of the parities. -/
theorem IsContravariant.exists_equivalent [CharZero K] [Fintype I] {l : YoungDiagram} (hρ : ρ.IsContravariant l)
    (hσ : σ.IsContravariant l) : ∃ q, ρ.Equivalent (σ.shift q) := by
  obtain ⟨q, h⟩ := (isContravariant_iff.mp hρ).exists_equivalent (isContravariant_iff.mp hσ)
  exact ⟨q, ρ.twist_twist_equivalent.symm.trans (h.twist.trans (σ.shift q).twist_twist_equivalent)⟩

/-- The contravariant type of a representation is unique. -/
theorem IsContravariant.unique [CharZero K] {l m : YoungDiagram} (hl : ρ.IsContravariant l)
    (hm : ρ.IsContravariant m) : l = m := (isContravariant_iff.mp hl).unique (isContravariant_iff.mp hm)

end Twist

/-! ### The Pieri rule -/

section Pieri

variable {K : Type*} [Field K] [CharZero K] {I : Type u} [DecidableEq I] [Fintype I] {p : I → Parity} {J : Type*}
  {ρ : GlRep K p J} {r : YoungDiagram}

/-- **The Pieri rule for contravariant types.** Let `ρ` be a representation of contravariant type `r`. The tensor
product with the symmetric power `Sym^b(V^*)` of the dual of the defining representation is a direct sum of
representations of contravariant types `s`, without repetition. Every `s` arises from `r` by adding a horizontal strip
with `b` cells. -/
theorem IsContravariant.tensor_sym (hρ : ρ.IsContravariant r) (b : ℕ) :
    ∃ T : Finset YoungDiagram, (∀ s ∈ T, IsHorizontalStrip r s ∧ s.card = r.card + b) ∧
      (ρ.tensor (sym K p b).twist).IsSumContravariant fun s : T => (s : YoungDiagram) := by
  obtain ⟨T, h1, h2⟩ := (isContravariant_iff.mp hρ).tensor_sym b
  refine ⟨T, h1, isSumContravariant_iff.mpr (h2.of_equivalent ?_)⟩
  exact (equivalent_of_id (twist_tensor ρ (sym K p b).twist)).trans
    ((Equivalent.refl _).tensor (sym K p b).twist_twist_equivalent)

end Pieri

/-! ### The branching rule -/

section Branching

variable {K : Type*} [Field K] [CharZero K] {I I' : Type u} [DecidableEq I] [Fintype I] [DecidableEq I'] [Fintype I']
  {p : I → Parity} {J : Type*} {ρ : GlRep K p J} {e : I' → I} {z : I} {r : YoungDiagram}

omit [CharZero K] [Fintype I] [Fintype I'] in
/-- **Decompositions of a restriction and the twist.** An isomorphism of the restriction of the twist of `ρ` with a
direct sum of representations `X_k` gives an isomorphism of the restriction of `ρ` with the direct sum of the twists of
the `X_k`. If `E_zz` multiplies the summands by the numbers `c_k` in the first case, then it multiplies them by `-c_k`
in the second case. -/
private theorem isHom_restrict_of_twist {κ : Type*} {J' : κ → Type*} {X : ∀ k, GlRep K (p ∘ e) (J' k)}
    (he : Function.Injective e) {Φ : (J →₀ K) ≃ₗ[K] ((Σ k, J' k) →₀ K)} (h : (ρ.twist.restrict he).IsHom (sigma X) Φ)
    {c : κ → K} (hc : ∀ v s, Φ (ρ.twist.op (z, z) v) s = c s.1 * Φ v s) :
    (ρ.restrict he).IsHom (sigma fun k => (X k).twist) (ρ.signEquiv.trans Φ) ∧
      ∀ v s, (ρ.signEquiv.trans Φ) (ρ.op (z, z) v) s = -c s.1 * (ρ.signEquiv.trans Φ) v s := by
  -- the restriction of the twist is the twist of the restriction
  have h1 : (ρ.restrict he).twist.IsHom (sigma X) Φ := h
  have h2 := (twist_sigma X).comp (h1.twist.comp ((ρ.restrict he).isHom_signEquiv).symm)
  refine ⟨⟨fun x v => h2.map_op x v, fun v => h2.map_sign v⟩, fun v s => ?_⟩
  have h3 := hc (ρ.signOp .odd v) s
  rw [twist_op, op_signOp, Parity.add_self, Parity.koszulSign_even_right, Parity.koszulSign_even_right, one_smul,
    neg_one_smul, map_neg, Finsupp.neg_apply] at h3
  change Φ (ρ.signOp .odd (ρ.op (z, z) v)) s = _ * Φ (ρ.signOp .odd v) s
  rw [neg_mul, ← h3, neg_neg]

/-- **The branching rule for contravariant types.** Let the index set `I` consist of the image of `I'` and of one more
even index `z`, and let `ρ` be a representation of `𝔤𝔩(I)` of contravariant type `r`. The restriction to `𝔤𝔩(I')` is a
direct sum of representations `X_k` of contravariant types `k`, without repetition. Every `k` arises from `r` by
removing a horizontal strip, and the matrix unit `E_zz` multiplies `X_k` by minus the number `|r| - |k|` of the cells
of this strip. -/
theorem IsContravariant.restrict (hρ : ρ.IsContravariant r) (he : Function.Injective e)
    (hz : ∀ i, i ≠ z ↔ i ∈ Set.range e) (hpz : p z = .even) :
    ∃ T : Finset YoungDiagram, (∀ k ∈ T, IsHorizontalStrip k r) ∧ ∃ (d : T → ℕ)
      (X : ∀ k : T, GlRep K (p ∘ e) (Fin (d k))) (Φ : (J →₀ K) ≃ₗ[K] ((Σ k, Fin (d k)) →₀ K)),
        (∀ k, (X k).IsContravariant k) ∧ (ρ.restrict he).IsHom (sigma X) Φ ∧
          ∀ v s, Φ (ρ.op (z, z) v) s = -((r.card : K) - s.1.1.card) * Φ v s := by
  obtain ⟨T, h1, d, X, Φ, h2, h3, h4⟩ := (isContravariant_iff.mp hρ).restrict he hz hpz
  obtain ⟨h5, h6⟩ := isHom_restrict_of_twist he h3 (c := fun k : T => (r.card : K) - k.1.card) h4
  exact ⟨T, h1, d, fun k => (X k).twist, ρ.signEquiv.trans Φ, fun k => isCovariant_iff.mp (h2 k), h5, h6⟩

end Branching

/-! ### Tensor powers of the dual of the defining representation -/

section TensorPowers

variable {K : Type*} [Field K] {I : Type u} [DecidableEq I] {p : I → Parity} {J J' : Type*}

/-- Tensor powers of equivalent representations are equivalent. -/
theorem Equivalent.tensorPower {ρ : GlRep K p J} {σ : GlRep K p J} (h : ρ.Equivalent σ) (r : ℕ) :
    (ρ.tensorPower r).Equivalent (σ.tensorPower r) := by
  induction r with
  | zero => exact equivalent_of_id ⟨fun _ _ => rfl, fun _ => rfl⟩
  | succ r ih => exact h.tensor ih

/-- The twist of a tensor power is the tensor power of the twist. -/
theorem twist_tensorPower (ρ : GlRep K p J) (r : ℕ) : (ρ.tensorPower r).twist.Equivalent (ρ.twist.tensorPower r) := by
  induction r with
  | zero =>
    refine equivalent_of_id ⟨fun x v => ?_, fun _ => rfl⟩
    have h1 : ∀ (σ : GlRep K p J) x v, (σ.tensorPower 0).op x v = 0 := fun σ x v => linComb_eq_zero (fun _ => rfl) v
    rw [twist_op, h1, h1, smul_zero, map_zero]
  | succ r ih =>
    exact (equivalent_of_id (twist_tensor ρ (ρ.tensorPower r))).trans ((Equivalent.refl _).tensor ih)

variable (K p) in
/-- The dual of the defining representation is its twist by the supertranspose. -/
theorem dual_vectorRep [Fintype I] : (vectorRep K p).dual = (vectorRep K p).twist := by
  refine GlRep.ext rfl ?_ rfl
  funext x j
  ext i
  change -Parity.koszulSign K (p x.1 + p x.2) (p j) * (if x.2 = i then Finsupp.single x.1 1 else 0 : I →₀ K) j =
    -Parity.koszulSign K (p x.1) (p x.1 + p x.2) * (if x.1 = j then Finsupp.single x.2 1 else 0 : I →₀ K) i
  by_cases h1 : x.2 = i <;> by_cases h2 : x.1 = j
  · subst h1; subst h2
    rw [ite_eq_left rfl, ite_eq_left rfl, Finsupp.single_eq_same, Finsupp.single_eq_same, Parity.koszulSign_comm]
  · rw [ite_eq_left h1, ite_eq_right h2, Finsupp.single_eq_of_ne (Ne.symm h2)]
    simp
  · rw [ite_eq_right h1, ite_eq_left h2, Finsupp.single_eq_of_ne (Ne.symm h1)]
    simp
  · rw [ite_eq_right h1, ite_eq_right h2]
    simp

/-- **Subrepresentations of the tensor powers of the dual of the defining representation** are direct sums of
representations of contravariant types. -/
theorem dual_tensorPower_exists_isSumContravariant [CharZero K] [Fintype I] (r : ℕ) {ρ : GlRep K p J}
    {f : (J →₀ K) →ₗ[K] (TensorIndex I r →₀ K)} (hf : ρ.IsHom ((vectorRep K p).dual.tensorPower r) f)
    (hi : Function.Injective f) : ∃ (n : ℕ) (t : Fin n → YoungDiagram), ρ.IsSumContravariant t := by
  rw [dual_vectorRep] at hf
  have h1 : ((vectorRep K p).twist.tensorPower r).twist.Equivalent ((vectorRep K p).tensorPower r) :=
    (twist_tensorPower _ r).trans ((vectorRep K p).twist_twist_equivalent.tensorPower r)
  obtain ⟨n, t, ht⟩ := ((((isPolynomial_vectorRep K p).tensorPower r).of_equivalent h1).of_injective hf.twist
    hi).exists_isSumCovariant
  exact ⟨n, t, isSumContravariant_iff.mpr ht⟩

end TensorPowers

end GlRep

end VertexAlgebraTools
