module

public import W1Infinity.BRST.LineOperators.Count.EquivariantMaps
public import W1Infinity.BRST.LineOperators.Count.LineSteps

import W1Infinity.BRST.Representations.CasimirType
import W1Infinity.BRST.Representations.GlRelabel
import Mathlib.Tactic.Module

/-!
# Equivariant maps to the restriction of a representation of `𝔤𝔩(M+n|L)`

Let `ρ` be a representation of `𝔤𝔩(M+n|L)` of contravariant type `l`, and let `σ` be a representation of `𝔤𝔩(M|L)` of
contravariant type `m`. The indices of `𝔤𝔩(M+n|L)` are the images `ι a` of the indices of `𝔤𝔩(M|L)` and `n` additional
even indices `z i`. This file is about the spaces of the maps from `σ` to `ρ` that commute with `𝔤𝔩(M|L)`, and that have
a given weight, where the basis vector `j` of `ρ` has the weight `∑_i (n - 1 - i)(-wt_j(z i))`. These spaces have finite
dimensions, because `ρ` and `σ` have finite bases. The field has characteristic zero.

* `branchMaps z ι ρ σ w`: these spaces.
* `exists_branchStep`: **one additional index.** For `n + 1` in place of `n` the dimension for the weight `w` is at most
  a finite sum over different Young diagrams `ν` such that `l/ν` is a horizontal strip. The summand of `ν` is the
  dimension for a representation `ρ_ν` of `𝔤𝔩(M+n|L)` of contravariant type `ν` and for the weight `w - (|ν| - |m|)`.
* `finrank_branchMaps_zero`: for `n = 0` the dimension is at most one, and it is zero for `w ≠ 0` and for `l ≠ m`.

*Proof.* By the branching rule the restriction of `ρ` to the index set without the last additional index is a direct sum
of representations of different contravariant types `ν`, where `l/ν` is a horizontal strip. The last additional index
has the coefficient zero in the weight, and the other coefficients increase by one if `n` is replaced by `n + 1`. On the
image of `σ` in `ρ_ν` the sum of the numbers `-wt(z i)` over the first `n` additional indices is `|ν| - |m|`, because
the sum of all weights is `-|ν|` for `ρ_ν` and `-|m|` for `σ`. For `n = 0` the statement is Schur's lemma.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA LinearOPE GlRep

universe u

/-- The sum of all diagonal matrix units is the number `-|l|` on a representation of contravariant type `l`. -/
private theorem sum_op_contravariant {K : Type*} [Field K] [CharZero K] {R : Type*} [DecidableEq R] [Fintype R]
    {q : R → Parity} {J : Type*} {ρ : GlRep K q J} {l : YoungDiagram} (hρ : ρ.IsContravariant l) (v : J →₀ K) :
    ∑ r, ρ.op (r, r) v = -(l.card : K) • v := by
  ext j
  rw [Finsupp.finsetSum_apply, Finset.sum_congr rfl fun r _ => ρ.op_diag_apply r v j, ← Finset.sum_mul,
    ← Int.cast_sum, hρ.sum_wt, Finsupp.smul_apply, smul_eq_mul]
  push_cast
  rfl

/-! ### Maps to the restriction -/

section Branching

variable {K : Type*} [Field K] {I : Type*} [DecidableEq I] {n : ℕ} {R : Type u} [DecidableEq R]
  {q : R → Parity} {J J' : Type*}

/-- **The equivariant maps of the weight `w` from `σ` to the restriction of `ρ`** to `𝔤𝔩(M|L)`, where `ρ` is a
representation of `𝔤𝔩(M+n|L)`. The indices are the images `ι a` of the indices of `𝔤𝔩(M|L)` and the additional even
indices `z i`, `0 ≤ i < n`. A basis vector `j` of `ρ` has the weight `∑_i (n - 1 - i)(-wt_j(z i))`. -/
def branchMaps (z : Fin n → R) (ι : I → R) (ρ : GlRep K q J) (σ : GlRep K (q ∘ ι) J') (w : ℤ) :
    Submodule K ((J' →₀ K) →ₗ[K] (J →₀ K)) :=
  weightMaps (fun x => ρ.op (ι x.1, ι x.2)) (wtOp K (rowWeight z ρ)) ⊤ σ w

variable [CharZero K] [Fintype I] [Fintype R]

/-- **One more index.** Let `ρ` be a representation of `𝔤𝔩(M+n+1|L)` of contravariant type `l`, and `σ` a representation
of `𝔤𝔩(M|L)` of contravariant type `m`. The dimension of the space of the equivariant maps of the weight `w` from `σ` to
`ρ` is at most a finite sum over different Young diagrams `ν` such that `l/ν` is a horizontal strip. The summand of `ν`
is the dimension of the space of the equivariant maps of the weight `w - (|ν| - |m|)` from `σ` to a representation `ρ_ν`
of `𝔤𝔩(M+n|L)` of contravariant type `ν`. The index set of `𝔤𝔩(M+n|L)` consists of all indices except `z n`. -/
theorem exists_branchStep {z : Fin (n + 1) → R} {ι : I → R} (h : Function.Bijective (Sum.elim z ι))
    (hz : ∀ i, q (z i) = .even) {ρ : GlRep K q J} {l : YoungDiagram} (hρ : ρ.IsContravariant l)
    {σ : GlRep K (q ∘ ι) J'} {m : YoungDiagram} (hσ : σ.IsContravariant m) (w : ℤ) :
    ∃ (z' : Fin n → {r // r ≠ z (Fin.last n)}) (ι' : I → {r // r ≠ z (Fin.last n)}) (_ : ∀ a, (ι' a : R) = ι a)
      (_ : ∀ i, (z' i : R) = z i.castSucc) (_ : Function.Bijective (Sum.elim z' ι')) (T : Finset YoungDiagram)
      (d : T → ℕ) (X : ∀ k : T, GlRep K (q ∘ Subtype.val) (Fin (d k))), (∀ k ∈ T, IsHorizontalStrip k l) ∧
        (∀ k, (X k).IsContravariant k) ∧ Module.finrank K (branchMaps z ι ρ σ w) ≤
          ∑ k, Module.finrank K (weightMaps (fun x : I × I => (X k).op (ι' x.1, ι' x.2))
            (wtOp K (rowWeight z' (X k))) ⊤ σ (w - ((k : YoungDiagram).card - m.card))) := by
  have := hρ.finite
  have := hσ.finite
  have hzz : Function.Injective z := h.1.comp Sum.inl_injective
  have hzι : ∀ i a, z i ≠ ι a := fun i a e => Sum.inl_ne_inr (h.1 (a₁ := .inl i) (a₂ := .inr a) e)
  -- the indices of `𝔤𝔩(M+n|L)`
  let z' : Fin n → {r // r ≠ z (Fin.last n)} := fun i => ⟨z i.castSucc, fun e => (Fin.castSucc_lt_last i).ne (hzz e)⟩
  let ι' : I → {r // r ≠ z (Fin.last n)} := fun a => ⟨ι a, (hzι _ a).symm⟩
  have h' : Function.Bijective (Sum.elim z' ι') := by
    constructor
    · rintro (i | a) (i' | a') e
      · rw [Fin.castSucc_injective n (hzz (congrArg Subtype.val e))]
      · exact absurd (congrArg Subtype.val e) (hzι _ _)
      · exact absurd (congrArg Subtype.val e).symm (hzι _ _)
      · have h1 := h.1 (a₁ := .inr a) (a₂ := .inr a') (congrArg Subtype.val e)
        rw [Sum.inr_injective h1]
    · rintro ⟨r, hr⟩
      obtain ⟨i | a, rfl⟩ := h.2 r
      · obtain ⟨i, rfl⟩ | rfl := i.eq_castSucc_or_eq_last
        · exact ⟨.inl i, rfl⟩
        · exact absurd rfl hr
      · exact ⟨.inr a, rfl⟩
  -- the branching rule for the restriction of `ρ`, and the projections `g k` to its summands
  obtain ⟨T, hT, d, X, Φ, hX, hΦ, -⟩ := hρ.restrict (e := (Subtype.val : {r // r ≠ z (Fin.last n)} → R))
    Subtype.val_injective (z := z (Fin.last n)) (fun i => by simp) (hz _)
  let g : ∀ k, (J →₀ K) →ₗ[K] (Fin (d k) →₀ K) := fun k => sigmaProj K (fun k => Fin (d k)) k ∘ₗ Φ.toLinearMap
  have hg : ∀ k (x : {r // r ≠ z (Fin.last n)} × {r // r ≠ z (Fin.last n)}) v,
      g k (ρ.op (x.1, x.2) v) = (X k).op x (g k v) := fun k => ((isHom_sigmaProj X k).comp hΦ).map_op
  refine ⟨z', ι', fun a => rfl, fun i => rfl, h', T, d, X, hT, hX, ?_⟩
  -- for an equivariant map `f` the maps `g k ∘ f` are equivariant, and they determine `f`
  refine finrank_le_sum (fun k => LinearMap.compRight K (g k)) (fun k f hf => ?_) fun f _ hf => ?_
  · obtain ⟨h1, h2, -⟩ := hf
    have h1' : ∀ (x : I × I) u, f (σ.op x u) = ρ.op (ι x.1, ι x.2) (f u) := h1
    refine ⟨fun x u => ?_, fun u => ?_, fun u => Submodule.mem_top⟩
    · change g k (f (σ.op x u)) = (X k).op (ι' x.1, ι' x.2) (g k (f u))
      rw [h1', ← hg]
    · -- the weight of `g k ∘ f`
      change wtOp K (rowWeight z' (X k)) (g k (f u)) = _ • g k (f u)
      have h3 : g k (wtOp K (rowWeight z ρ) (f u)) = (w : K) • g k (f u) := by rw [h2 u, map_smul]
      -- the sum of the diagonal matrix units for the indices `z' i`
      have h4 : ∑ i, (X k).op (z' i, z' i) (g k (f u)) = -(((k : YoungDiagram).card : K) - m.card) • g k (f u) := by
        have h5 := sum_op_contravariant (hX k) (g k (f u))
        rw [← (Equiv.ofBijective _ h').sum_comp, Fintype.sum_sum_type] at h5
        have h6 : ∑ a, (X k).op (ι' a, ι' a) (g k (f u)) = -(m.card : K) • g k (f u) := by
          rw [Finset.sum_congr rfl fun a _ => (hg k (ι' a, ι' a) (f u)).symm, ← map_sum]
          have h7 : ∑ a, ρ.op (ι a, ι a) (f u) = f (∑ a, σ.op (a, a) u) := by
            rw [map_sum]
            exact Finset.sum_congr rfl fun a _ => (h1' (a, a) u).symm
          refine (congrArg (g k) h7).trans ?_
          rw [sum_op_contravariant hσ, map_smul, map_smul]
        have h7 : ∑ i, (X k).op (z' i, z' i) (g k (f u)) + ∑ a, (X k).op (ι' a, ι' a) (g k (f u)) = _ := h5
        rw [h6] at h7
        rw [eq_sub_of_add_eq h7]
        module
      rw [wtOp_rowWeight, map_sum, Fin.sum_univ_castSucc] at h3
      have h5 : ∀ i : Fin n, g k (-((((n + 1 : ℕ) : ℤ) - 1 - ((i.castSucc : Fin (n + 1)) : ℕ) : ℤ) : K) •
          ρ.op (z i.castSucc, z i.castSucc) (f u)) = -((((n : ℤ) - 1 - (i : ℕ) : ℤ)) : K) •
            (X k).op (z' i, z' i) (g k (f u)) - (X k).op (z' i, z' i) (g k (f u)) := fun i => by
        rw [map_smul, ← hg k (z' i, z' i), Fin.val_castSucc]
        push_cast
        module
      have h6 : g k (-((((n + 1 : ℕ) : ℤ) - 1 - ((Fin.last n : Fin (n + 1)) : ℕ) : ℤ) : K) •
          ρ.op (z (Fin.last n), z (Fin.last n)) (f u)) = 0 := by
        rw [map_smul, Fin.val_last]
        push_cast
        module
      rw [Finset.sum_congr rfl fun i _ => h5 i, h6, add_zero, Finset.sum_sub_distrib, ← wtOp_rowWeight, h4] at h3
      rw [eq_add_of_sub_eq h3]
      push_cast
      module
  · refine LinearMap.ext fun u => Φ.injective (Finsupp.ext fun ⟨k, j⟩ => ?_)
    have h1 : g k (f u) = 0 := LinearMap.congr_fun (hf k) u
    rw [LinearMap.zero_apply, map_zero]
    exact DFunLike.congr_fun h1 j

/-- **No additional index.** Let `ρ` and `σ` be representations of `𝔤𝔩(M|L)` of contravariant types `l` and `m`. The
space of the equivariant maps of the weight `w` from `σ` to `ρ` has at most the dimension one, and it is zero for
`w ≠ 0` and for `l ≠ m`. -/
theorem finrank_branchMaps_zero {z : Fin 0 → R} {ι : I → R} (h : Function.Bijective (Sum.elim z ι))
    {ρ : GlRep K q J} {l : YoungDiagram} (hρ : ρ.IsContravariant l) {σ : GlRep K (q ∘ ι) J'} {m : YoungDiagram}
    (hσ : σ.IsContravariant m) (w : ℤ) :
    Module.finrank K (branchMaps z ι ρ σ w) ≤ 1 ∧ (Module.finrank K (branchMaps z ι ρ σ w) ≠ 0 → w = 0 ∧ l = m) := by
  classical
  have := hρ.finite
  have := hσ.finite
  have hι : Function.Bijective ι := by
    refine ⟨h.1.comp Sum.inr_injective, fun r => ?_⟩
    obtain ⟨i | a, rfl⟩ := h.2 r
    · exact i.elim0
    · exact ⟨a, rfl⟩
  have h1 : Module.finrank K (branchMaps z ι ρ σ w) ≤ if m = l then 1 else 0 := by
    -- the map `ι` is a bijection, so the restriction of `ρ` has the contravariant type `l`
    rw [← hσ.finrank_homSpace (hρ.relabel (Equiv.ofBijective ι hι) fun _ => rfl)]
    exact Submodule.finrank_mono fun f hf => hf.1
  refine ⟨h1.trans (by split_ifs <;> simp), fun h2 => ⟨?_, ?_⟩⟩
  · by_contra hw
    refine h2 ?_
    have h3 : branchMaps z ι ρ σ w = ⊥ := (Submodule.eq_bot_iff _).mpr fun f hf => LinearMap.ext fun u => by
      have h4 := hf.2.1 u
      rw [wtOp_rowWeight, Finset.univ_eq_empty, Finset.sum_empty] at h4
      exact (smul_eq_zero.mp h4.symm).resolve_left (Int.cast_ne_zero.mpr hw)
    rw [h3, finrank_bot]
  · by_contra h3
    rw [ite_eq_right (Ne.symm h3)] at h1
    exact h2 (Nat.le_zero.mp h1)

end Branching

end W1Infinity.BRST
