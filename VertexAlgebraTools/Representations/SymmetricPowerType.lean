module

public import VertexAlgebraTools.Representations.PolynomialRepresentations
public import VertexAlgebraTools.Representations.TensorAssociativity

import VertexAlgebraTools.Representations.ContravariantTypes

/-!
# The type of the symmetric powers

* `isCovariant_sym`: in characteristic zero **the symmetric power `Sym^b(V)` of the defining representation is of
  covariant type `rowDiagram b`**, the Young diagram that consists of one row with `b` cells, if this diagram belongs to
  the hook. Otherwise there are no even indices and fewer than `b` odd ones, and `Sym^b(V)` is zero
  (`isEmpty_symIndex`).
* `isCovariant_trivialRep`: the trivial representation has the type of the empty diagram.
* `IsCovariant.tensor_row`, `IsContravariant.tensor_row`: the Pieri rule for the tensor product with an arbitrary
  representation of the type `rowDiagram b`, also in characteristic zero. `exists_dual_sym_tensor`: the same for the
  dual of `Sym^b(V)`, for every `b`.
* `zeroAction_tensor`: the tensor product with a one-dimensional representation on which all matrix units act by zero.

*Proof.* Let `T` be the trivial representation. Then `Sym^b(V)` is isomorphic to `T ⊗ Sym^b(V)`. By the Pieri rule this
is a direct sum, without repetition, of representations whose types arise from the empty diagram by adding a horizontal
strip with `b` cells. The only such diagram is one row. So there is at most one summand, and there is one because
`Sym^b(V)` is not zero.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open LinearOPE

universe u

/-! ### One row -/

section Diagrams

/-- **The Young diagram with one row of `b` cells.** -/
def rowDiagram (b : ℕ) : YoungDiagram where
  cells := {0} ×ˢ Finset.range b
  isLowerSet := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ ⟨h1, h2⟩ h
    dsimp only at h1 h2
    obtain ⟨h3, h4⟩ := Finset.mem_product.mp h
    rw [Finset.mem_singleton] at h3
    rw [Finset.mem_range] at h4
    dsimp only at h3 h4
    exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr (by dsimp only; omega),
      Finset.mem_range.mpr (by dsimp only; omega)⟩

/-- The cells of the diagram with one row. -/
theorem mem_rowDiagram {b i j : ℕ} : (i, j) ∈ rowDiagram b ↔ i = 0 ∧ j < b := by
  change (i, j) ∈ ({0} ×ˢ Finset.range b : Finset (ℕ × ℕ)) ↔ _
  rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_range]

/-- A horizontal strip that is added to the empty diagram is one row. -/
private theorem eq_rowDiagram {s : YoungDiagram} (h : IsHorizontalStrip ⊥ s) : s = rowDiagram s.card := by
  have h1 : ∀ i j, (i, j) ∈ s ↔ i = 0 ∧ j < s.rowLen 0 := fun i j => by
    constructor
    · intro hc
      have h2 := h.2 j
      have h3 := colLen_bot j
      have h4 := YoungDiagram.mem_iff_lt_colLen.mp hc
      have h5 : i = 0 := by omega
      subst h5
      exact ⟨rfl, YoungDiagram.mem_iff_lt_rowLen.mp hc⟩
    · rintro ⟨rfl, hj⟩
      exact YoungDiagram.mem_iff_lt_rowLen.mpr hj
  have h2 : s.card = s.rowLen 0 := by
    have h3 : s.cells = {0} ×ˢ Finset.range (s.rowLen 0) := by
      ext ⟨i, j⟩
      rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_range]
      exact h1 i j
    change s.cells.card = _
    rw [h3, Finset.card_product, Finset.card_singleton, Finset.card_range, one_mul]
  refine diagram_ext fun i j => ?_
  rw [h1, mem_rowDiagram, h2]

end Diagrams

namespace GlRep

variable {K : Type*} [Field K] [CharZero K] {I : Type u} [DecidableEq I] [Fintype I] {p : I → Parity} {J J' : Type*}
  {ρ : GlRep K p J} {σ : GlRep K p J'} {b : ℕ}

/-! ### The type of the symmetric powers -/

variable (K p) in
omit [CharZero K] in
/-- The trivial representation has the covariant type of the empty diagram. -/
theorem isCovariant_trivialRep : (trivialRep K p).IsCovariant ⊥ := by
  have ho := isOrder_evenOdd p
  refine ⟨⟨⟨()⟩, fun S _ => ?_⟩, evenOdd p, ho, (diagramRest_eq_bot_iff_inHook ho).mpr (YoungDiagram.notMem_bot _),
    Finsupp.single () 1, fun h => one_ne_zero (Finsupp.single_eq_zero.mp h), fun i => ?_,
    List.pairwise_of_forall fun a b => trivialRep_op K p _ _⟩
  · by_cases h : S = ⊥
    · exact Or.inl h
    · obtain ⟨v, hv, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
      refine Or.inr (Submodule.eq_top_iff'.mpr fun u => ?_)
      have h1 : v () ≠ 0 := fun h1 => h0 (Finsupp.ext fun j => h1)
      have h2 : u = (u () / v ()) • v := Finsupp.ext fun j => by
        rw [Finsupp.smul_apply, smul_eq_mul]
        exact (div_mul_cancel₀ _ h1).symm
      rw [h2]
      exact S.smul_mem _ hv
  · rw [trivialRep_op, diagramReading_bot]
    simp

omit [CharZero K] [Fintype I] in
/-- **The tensor product with a one-dimensional representation.** Let `τ` have one even basis vector, and let all matrix
units act on it by zero. Then `τ ⊗ σ` is equivalent to `σ`. -/
theorem zeroAction_tensor {U : Type*} [Unique U] (σ : GlRep K p J') :
    ((zeroAction K p fun _ : U => .even).tensor σ).Equivalent σ := by
  let τ : GlRep K p U := zeroAction K p fun _ => .even
  let g : (U × J' →₀ K) ≃ₗ[K] (J' →₀ K) := Finsupp.domLCongr (Equiv.uniqueProd J' U)
  have h1 : ∀ u v, g (coordTensor u v) = u default • v := fun u v => by
    ext j
    have h2 : g (coordTensor u v) j = coordTensor u v (default, j) := by
      change Finsupp.equivMapDomain (Equiv.uniqueProd J' U) _ _ = _
      rw [Finsupp.equivMapDomain_apply]
      rfl
    rw [h2, coordTensor_apply, Finsupp.smul_apply, smul_eq_mul]
  refine ⟨g, fun x => LinearMap.congr_fun (linearMap_ext_coordTensor (f := g.toLinearMap ∘ₗ (τ.tensor σ).op x)
    (g := σ.op x ∘ₗ g.toLinearMap) fun u v => ?_), LinearMap.congr_fun (linearMap_ext_coordTensor
      (f := g.toLinearMap ∘ₗ (τ.tensor σ).signOp .odd) (g := σ.signOp .odd ∘ₗ g.toLinearMap) fun u v => ?_)⟩
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [tensor_op, zeroAction_op, coordTensor_zero_left, zero_add, zeroAction_signOp, h1, h1, map_smul]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [tensor_signOp, zeroAction_signOp, h1, h1, map_smul]

/-- There are monomials of degree `b`, if the diagram with one row of `b` cells belongs to the hook. -/
private theorem nonempty_symIndex (h : InHook p (rowDiagram b)) : Nonempty (SymIndex p b) := by
  rw [InHook, mem_rowDiagram] at h
  by_cases h1 : evenCount p = 0
  · -- the product of `b` different odd variables
    have h2 : b ≤ (parList p .odd).length := by rw [length_parList_odd]; omega
    have h3 := isSymIndex_indicator (p := p) ((nodup_parList .odd).sublist (List.take_sublist b (parList p .odd)))
    rw [List.length_take, Nat.min_eq_left h2] at h3
    exact ⟨⟨_, h3⟩⟩
  · -- a power of an even variable
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h1)
    have ha' : p a = .even := (Finset.mem_filter.mp ha).2
    refine ⟨⟨Pi.single a b, fun i hi => ?_, ?_⟩⟩
    · have h2 : i ≠ a := fun h2 => by rw [h2, ha'] at hi; exact Parity.noConfusion hi
      rw [Pi.single_eq_of_ne h2]
      exact Nat.zero_le _
    · rw [Finset.sum_pi_single' a b Finset.univ, ite_eq_left (Finset.mem_univ a)]

omit [DecidableEq I] in
/-- There are no monomials of a degree larger than the number of the variables, if all variables are odd. -/
theorem isEmpty_symIndex_of_odd (hp : ∀ i, p i = .odd) (hb : Fintype.card I < b) : IsEmpty (SymIndex p b) :=
  ⟨fun m => by
    have h1 : ∑ i, m.1 i ≤ ∑ _i : I, 1 := Finset.sum_le_sum fun i _ => m.2.1 i (hp i)
    rw [m.2.2, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at h1
    omega⟩

omit [DecidableEq I] in
/-- There are no monomials of degree `b`, if the diagram with one row of `b` cells does not belong to the hook. -/
theorem isEmpty_symIndex (h : ¬InHook p (rowDiagram b)) : IsEmpty (SymIndex p b) := by
  rw [InHook, not_not, mem_rowDiagram] at h
  have h1 : ∀ i, p i = .odd := fun i => by
    cases h2 : p i
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h2⟩)
        (Finset.card_eq_zero.mp h.1 ▸ Finset.notMem_empty i)
    · rfl
  exact isEmpty_symIndex_of_odd h1
    ((congrArg Finset.card (Finset.filter_true_of_mem fun i _ => h1 i)).symm.trans_lt h.2)

/-- **The type of the symmetric powers.** The symmetric power `Sym^b(V)` of the defining representation has the
covariant type of the diagram with one row of `b` cells, if this diagram belongs to the hook. -/
theorem isCovariant_sym (h : InHook p (rowDiagram b)) : (sym K p b).IsCovariant (rowDiagram b) := by
  obtain ⟨T, hT, d, X, hX, hXY⟩ := (isCovariant_trivialRep K p).tensor_sym b
  have hT' : ∀ s ∈ T, s = rowDiagram b := fun s hs => by
    obtain ⟨h1, h2⟩ := hT s hs
    have h3 : (⊥ : YoungDiagram).card = 0 := rfl
    rw [eq_rowDiagram h1, h2, h3, zero_add]
  obtain ⟨F, hF⟩ := (zeroAction_tensor (U := Unit) (sym K p b)).symm.trans hXY
  -- there is a summand, because the space is not zero
  obtain ⟨m⟩ := nonempty_symIndex h
  obtain ⟨⟨k, j⟩, -⟩ := Finsupp.ne_iff.mp fun h1 : F (Finsupp.single m 1) = 0 =>
    one_ne_zero (Finsupp.single_eq_zero.mp (F.map_eq_zero_iff.mp h1))
  -- all summands are equal to this one
  have h1 : ∀ k' : T, k' = k := fun k' => Subtype.ext ((hT' _ k'.2).trans (hT' _ k.2).symm)
  have h2 : Function.Bijective (sigmaIncl K (fun k : T => Fin (d k)) k) := by
    refine ⟨sigmaIncl_injective k, fun u => ⟨sigmaProj K _ k u, ?_⟩⟩
    ext ⟨k', j'⟩
    obtain rfl := h1 k'
    rw [sigmaIncl_apply, sigmaProj_apply]
  have h3 := (hX k).of_equiv ((LinearEquiv.ofBijective _ h2).trans F.symm) fun x v => by
    change F.symm (sigmaIncl K _ k ((X k).op x v)) = (sym K p b).op x (F.symm (sigmaIncl K _ k v))
    rw [(isHom_sigmaIncl X k).map_op]
    exact hF.symm.map_op x _
  dsimp only at h3
  rwa [hT' _ k.2] at h3

/-! ### The Pieri rule for representations with the type of one row -/

section Pieri

omit [Fintype I] [CharZero K] in
/-- The parities of the summands of a direct sum can be shifted. -/
private theorem isSumCovariant_shift {κ : Type*} {t : κ → YoungDiagram} (h : ρ.IsSumCovariant t) (q : Parity) :
    (ρ.shift q).IsSumCovariant t := by
  obtain ⟨d, X, h1, f, hf⟩ := h
  refine ⟨d, fun k => (X k).shift q, fun k => isCovariant_shift.mpr (h1 k), f, hf.map_op, fun v => ?_⟩
  have h2 : ∀ u, (sigma fun k => (X k).shift q).signOp .odd u = Parity.koszulSign K .odd q • (sigma X).signOp .odd u :=
    shift_signOp (sigma X) q .odd
  rw [h2, shift_signOp, map_smul]
  exact congrArg _ (hf.map_sign v)

variable {r : YoungDiagram}

/-- **The Pieri rule for a representation with the covariant type of one row.** Let `ρ` be of covariant type `r`, and
`σ` of covariant type `rowDiagram b`. Then `ρ ⊗ σ` is a direct sum of representations of covariant types `s`, without
repetition, where every `s` arises from `r` by adding a horizontal strip with `b` cells. -/
theorem IsCovariant.tensor_row (hρ : ρ.IsCovariant r) (hσ : σ.IsCovariant (rowDiagram b)) :
    ∃ T : Finset YoungDiagram, (∀ s ∈ T, IsHorizontalStrip r s ∧ s.card = r.card + b) ∧
      (ρ.tensor σ).IsSumCovariant fun s : T => (s : YoungDiagram) := by
  obtain ⟨q, hq⟩ := hσ.exists_equivalent (isCovariant_sym hσ.inHook)
  obtain ⟨T, h1, h2⟩ := hρ.tensor_sym b
  refine ⟨T, h1, (isSumCovariant_shift h2 q).of_equivalent (((Equivalent.refl ρ).tensor hq).trans ?_)⟩
  have h3 : ρ.tensor ((sym K p b).shift q) = (ρ.tensor (sym K p b)).shift q :=
    GlRep.ext (funext fun j => (Parity.add_assoc _ _ _).symm) rfl rfl
  rw [h3]
  exact Equivalent.refl _

/-- **The Pieri rule for a representation with the contravariant type of one row.** Let `ρ` be of contravariant type
`r`, and `σ` of contravariant type `rowDiagram b`. Then `ρ ⊗ σ` is a direct sum of representations of contravariant
types `s`, without repetition, where every `s` arises from `r` by adding a horizontal strip with `b` cells. -/
theorem IsContravariant.tensor_row (hρ : ρ.IsContravariant r) (hσ : σ.IsContravariant (rowDiagram b)) :
    ∃ T : Finset YoungDiagram, (∀ s ∈ T, IsHorizontalStrip r s ∧ s.card = r.card + b) ∧
      (ρ.tensor σ).IsSumContravariant fun s : T => (s : YoungDiagram) := by
  obtain ⟨T, h1, h2⟩ := (isContravariant_iff.mp hρ).tensor_row (isContravariant_iff.mp hσ)
  exact ⟨T, h1, isSumContravariant_iff.mpr (h2.of_equivalent ⟨LinearEquiv.refl K _, (twist_tensor ρ σ).map_op,
    (twist_tensor ρ σ).map_sign⟩)⟩

omit [Fintype I] [CharZero K] in
/-- A representation with an empty basis is the direct sum of the empty family. -/
theorem isSumContravariant_empty [IsEmpty J] (ρ : GlRep K p J) :
    ρ.IsSumContravariant fun s : (∅ : Finset YoungDiagram) => (s : YoungDiagram) := by
  refine ⟨fun _ => 0, fun s => absurd s.2 (Finset.notMem_empty _), fun s => absurd s.2 (Finset.notMem_empty _), ?_⟩
  have : IsEmpty (Σ _ : {s : YoungDiagram // s ∈ (∅ : Finset YoungDiagram)}, Fin 0) := ⟨fun x => x.2.elim0⟩
  exact ⟨LinearEquiv.ofSubsingleton _ _, fun x v => Subsingleton.elim _ _, fun v => Subsingleton.elim _ _⟩

/-- **The Pieri rule for the dual of a symmetric power.** Let `σ` be a representation of contravariant type `r`. The
tensor product of the dual of `Sym^b(V)` with `σ` is a direct sum of representations of contravariant types `s`, without
repetition, where every `s` arises from `r` by adding a horizontal strip with `b` cells. -/
theorem exists_dual_sym_tensor (hσ : σ.IsContravariant r) (b : ℕ) [Fintype (SymIndex p b)] :
    ∃ T : Finset YoungDiagram, (∀ s ∈ T, IsHorizontalStrip r s ∧ s.card = r.card + b) ∧
      ((sym K p b).dual.tensor σ).IsSumContravariant fun s : T => (s : YoungDiagram) := by
  by_cases h : InHook p (rowDiagram b)
  · obtain ⟨T, h1, h2⟩ := hσ.tensor_row (isCovariant_sym (K := K) h).dual
    exact ⟨T, h1, h2.of_equivalent (tensor_comm _ _)⟩
  · -- both sides are zero
    have := isEmpty_symIndex h
    exact ⟨∅, fun s hs => absurd hs (Finset.notMem_empty s), isSumContravariant_empty _⟩

end Pieri

end GlRep

end VertexAlgebraTools
