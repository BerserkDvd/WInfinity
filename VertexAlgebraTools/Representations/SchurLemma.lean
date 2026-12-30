module

public import VertexAlgebraTools.Representations.Existence

/-!
# Duals of representations of covariant type, and Schur's lemma

* `IsCovariant.dual`: the dual of a representation of covariant type `l` with a finite basis is of contravariant type
  `l`. So there are representations of contravariant type `l` for all diagrams `l` in the hook
  (`exists_isContravariant`). The field has characteristic zero.
* `GlRep.homSubmodule ρ σ`: the space of the linear maps from `ρ` to `σ` that commute with the matrix units. **For two
  representations of the types `l` and `m`, both covariant or both contravariant, its dimension is one if `l = m`, and
  zero otherwise** (`IsCovariant.finrank_homSubmodule`, `IsContravariant.finrank_homSubmodule`).

*Proof of the second statement.* Two representations of the same type are isomorphic, and an endomorphism is the
multiplication with a number, because the highest vector is unique up to a factor. A homomorphism different from zero
maps the highest vector to a highest vector of the same weight, so the types are equal. The statement for contravariant
types is the one for covariant types, applied to the twists by the supertranspose.

*Source.* For `M = L` the highest weight of the dual is given in T. Heidersdorf, arXiv:1406.0444, Lemma 6.10.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open LinearOPE

universe u

namespace GlRep

/-! ### The dual of a representation of covariant type -/

section Dual

variable {K : Type*} [Field K] [CharZero K] {I : Type*} [DecidableEq I] {p : I → Parity} {J : Type*} [Fintype J]
  {ρ : GlRep K p J} {l : YoungDiagram}

/-- The dual of an irreducible representation with a finite basis is irreducible. -/
theorem IsIrreducible.dual [Fintype I] (hρ : ρ.IsIrreducible) : ρ.dual.IsIrreducible := by
  refine ⟨hρ.1, fun S hS => ?_⟩
  have hb : ρ.dual.IsBalanced := by
    obtain ⟨q, hq⟩ := hρ.isBalanced
    refine ⟨q, fun j => (hq j).trans (congrArg _ ?_)⟩
    change _ = weightParity p fun i => -ρ.wt j i
    have h1 : (∑ i, if p i = .odd then -ρ.wt j i else 0) = -∑ i, if p i = .odd then ρ.wt j i else 0 := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [weightParity, weightParity, h1]
    simp only [even_neg]
  -- the annihilator of an invariant subspace is invariant
  let T : Submodule K (J →₀ K) :=
    { carrier := {v | ∀ φ ∈ S, dot φ v = 0}
      add_mem' := fun hu hv φ hφ => by rw [dot_add_right, hu φ hφ, hv φ hφ, add_zero]
      zero_mem' := fun φ _ => dot_zero_right φ
      smul_mem' := fun c v hv φ hφ => by rw [dot_smul_right, hv φ hφ, mul_zero] }
  have hT : ρ.IsInvariant T := fun x v hv φ hφ => by
    have h1 : ρ.signOp (p x.1 + p x.2) φ ∈ S := hb.signOp_mem hS _ hφ
    have h2 := ρ.dual_op x (ρ.signOp (p x.1 + p x.2) φ) v
    rw [signOp_self, hv _ (hS x _ h1)] at h2
    exact neg_eq_zero.mp h2.symm
  rcases hρ.2 T hT with h | h
  · refine Or.inr (by_contra fun hne => ?_)
    -- a linear functional that vanishes on `S` is the pairing with a vector of `T`
    obtain ⟨f, hf, hf'⟩ := Submodule.exists_le_ker_of_lt_top S (lt_top_iff_ne_top.mpr hne)
    have h1 : ∀ φ : J →₀ K, dot φ (Finsupp.equivFunOnFinite.symm fun j => f (Finsupp.single j 1)) = f φ := fun φ => by
      conv_rhs => rw [← Finsupp.univ_sum_single φ, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change φ j * f (Finsupp.single j 1) = _
      rw [← smul_eq_mul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    have h2 : (Finsupp.equivFunOnFinite.symm fun j => f (Finsupp.single j 1)) ∈ T := fun φ hφ => by
      rw [h1]
      exact hf' hφ
    rw [h, Submodule.mem_bot] at h2
    refine hf (LinearMap.ext fun φ => ?_)
    rw [← h1, h2, dot_zero_right, LinearMap.zero_apply]
  · refine Or.inl ((Submodule.eq_bot_iff S).mpr fun φ hφ => ext_dot fun v => ?_)
    have h1 : v ∈ T := h ▸ Submodule.mem_top
    rw [h1 φ hφ, dot_zero_left]

/-- **The dual of a representation of covariant type `l` is of contravariant type `l`.** (The dual is defined for finite
bases.) The lowest vector is the coordinate function of a basis vector that occurs in the highest vector. -/
theorem IsCovariant.dual [Fintype I] (hρ : ρ.IsCovariant l) : ρ.dual.IsContravariant l := by
  obtain ⟨h1, o, ho, h2, v, hv⟩ := hρ
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hv.ne_zero
  refine ⟨h1.dual, o, ho, h2, Finsupp.single j 1, fun h => one_ne_zero (Finsupp.single_eq_zero.mp h),
    hasWeight_iff.mpr fun k hk => ?_, ho.pairwise_iff.mpr fun a b hab => ext_dot fun u => ?_⟩
  · have h3 : k = j := by
      by_contra h3
      exact hk (Finsupp.single_eq_of_ne h3)
    funext i
    rw [h3]
    change -ρ.wt j i = _
    rw [hasWeight_iff.mp hv.weight j hj]
  · rw [dual_op, signOp_single, dot_single_left, hv.op_apply_eq_zero h1 ho hj hab, mul_zero, neg_zero, dot_zero_left]

omit [Fintype J] in
variable (K) in
/-- **Existence of the representations of contravariant types.** For every Young diagram `l` in the hook there is a
representation of contravariant type `l` with a finite basis. -/
theorem exists_isContravariant {I : Type u} [DecidableEq I] [Fintype I] {p : I → Parity} {l : YoungDiagram}
    (hl : InHook p l) : ∃ (n : ℕ) (ρ : GlRep K p (Fin n)), ρ.IsContravariant l := by
  obtain ⟨n, ρ, hρ⟩ := exists_isCovariant K hl
  exact ⟨n, ρ.dual, hρ.dual⟩

end Dual

/-! ### Homomorphisms -/

section HomSpace

variable {K : Type*} [Field K] {I : Type*} [DecidableEq I] {p : I → Parity} {J J' : Type*}

/-- **The space of the linear maps from `ρ` to `σ` that commute with the matrix units.** There is no condition on the
parity. The space of the homomorphisms from a representation to a module of the currents is
`VertexAlgebraTools.homSpace`.
-/
def homSubmodule (ρ : GlRep K p J) (σ : GlRep K p J') : Submodule K ((J →₀ K) →ₗ[K] (J' →₀ K)) where
  carrier := {f | ∀ x v, f (ρ.op x v) = σ.op x (f v)}
  add_mem' hf hg x v := by rw [LinearMap.add_apply, LinearMap.add_apply, hf, hg, map_add]
  zero_mem' x v := by rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  smul_mem' c f hf x v := by rw [LinearMap.smul_apply, LinearMap.smul_apply, hf, map_smul]

/-- The maps that commute with the matrix units of the twisted representations are the maps that commute with the matrix
units. -/
theorem homSubmodule_twist (ρ : GlRep K p J) (σ : GlRep K p J') :
    GlRep.homSubmodule ρ.twist σ.twist = GlRep.homSubmodule ρ σ := by
  ext f
  constructor
  · rintro h ⟨a, b⟩ v
    have h1 := h (b, a) v
    rw [twist_op, twist_op, map_smul] at h1
    exact smul_right_injective _ (neg_ne_zero.mpr
      (left_ne_zero_of_mul_eq_one (Parity.koszulSign_mul_self K (p b) (p b + p a)))) h1
  · intro h x v
    rw [twist_op, twist_op, map_smul, h (x.2, x.1) v]

end HomSpace

/-! ### Schur's lemma -/

section Schur

variable {K : Type*} [Field K] [CharZero K] {I : Type u} [DecidableEq I] [Fintype I] {p : I → Parity} {J J' : Type*}
  {ρ : GlRep K p J} {σ : GlRep K p J'} {l m : YoungDiagram}

/-- Representations of contravariant type have a finite basis. -/
theorem IsContravariant.finite (hρ : ρ.IsContravariant l) : Finite J := (isContravariant_iff.mp hρ).finite

/-- **Schur's lemma for representations of covariant types**: the space of the linear maps between representations of
the covariant types `l` and `m` that commute with the matrix units has the dimension one if `l = m`, and zero
otherwise. -/
theorem IsCovariant.finrank_homSubmodule [DecidableEq YoungDiagram] (hρ : ρ.IsCovariant l) (hσ : σ.IsCovariant m) :
    Module.finrank K (GlRep.homSubmodule ρ σ) = if l = m then 1 else 0 := by
  have ho := isOrder_evenOdd p
  obtain ⟨h1, v, hv⟩ := hρ.exists_isHighest ho
  obtain ⟨h2, v', hv'⟩ := hσ.exists_isHighest ho
  split_ifs with hlm
  · subst hlm
    obtain ⟨g, hg, -⟩ := hρ.1.exists_equiv hσ.1 ho hv hv'
    -- the multiples of the isomorphism `g`
    let e : K →ₗ[K] GlRep.homSubmodule ρ σ := LinearMap.toSpanSingleton K _ ⟨g.toLinearMap, hg⟩
    have he : Function.Bijective e := by
      refine ⟨fun c c' h => ?_, fun ⟨f, hf⟩ => ?_⟩
      · have h3 : c • g v = c' • g v := LinearMap.congr_fun (congrArg Subtype.val h) v
        exact smul_left_injective K (fun h => hv.ne_zero (g.map_eq_zero_iff.mp h)) h3
      · obtain ⟨c, hc⟩ := hv.exists_eq_smul hρ.1 ho (f := g.symm.toLinearMap ∘ₗ f) fun x u => by
          refine g.injective ?_
          change g (g.symm (f (ρ.op x u))) = g (ρ.op x (g.symm (f u)))
          rw [g.apply_symm_apply, hg, g.apply_symm_apply, hf x u]
        refine ⟨c, Subtype.ext (LinearMap.ext fun u => ?_)⟩
        change c • g u = f u
        rw [← map_smul, ← hc]
        exact g.apply_symm_apply _
    rw [← (LinearEquiv.ofBijective e he).finrank_eq, Module.finrank_self]
  · have h3 : GlRep.homSubmodule ρ σ = ⊥ := (Submodule.eq_bot_iff _).mpr fun f hf => by
      by_contra h0
      have h4 : f v ≠ 0 := fun h4 => by
        have h5 : LinearMap.ker f = ⊤ := (hρ.1.2 _ fun x u hu => by
          rw [LinearMap.mem_ker] at hu ⊢
          rw [hf x u, hu, map_zero]).resolve_left fun h => hv.ne_zero (by
            rw [← Submodule.mem_bot K, ← h]; exact h4)
        exact h0 (LinearMap.ker_eq_top.mp h5)
      have h5 := (hv'.unique hσ.1 ho (hv.map hf h4)).1
      refine hlm (eq_of_diagramReading_eq ho.nodup (fun i _ => ?_) h1 h2)
      exact_mod_cast congrFun h5 i
    rw [h3, finrank_bot]

/-- **Schur's lemma for representations of contravariant types**: the space of the linear maps between representations
of the contravariant types `l` and `m` that commute with the matrix units has the dimension one if `l = m`, and zero
otherwise. -/
theorem IsContravariant.finrank_homSubmodule [DecidableEq YoungDiagram] (hρ : ρ.IsContravariant l)
    (hσ : σ.IsContravariant m) : Module.finrank K (GlRep.homSubmodule ρ σ) = if l = m then 1 else 0 := by
  rw [← homSubmodule_twist ρ σ]
  exact (isContravariant_iff.mp hρ).finrank_homSubmodule (isContravariant_iff.mp hσ)

end Schur

end GlRep

end VertexAlgebraTools
