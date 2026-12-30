module

public import VertexAlgebraTools.Modules.Insertions
public import VertexAlgebraTools.Algebra.LocallyFiniteSums

import Mathlib.Tactic.Abel

/-!
# Compositions of insertions at the same point

Let `O(z)` be an insertion between two modules `M` and `N`, in the sense of `VertexAlgebraTools.Modules.Insertions`, and
`O'(z)` an insertion between two other modules `M'` and `N'`. On the tensor products `M ⊗ M'` and `N ⊗ N'` the modes of
the currents act by `J ⊗ 1 + 1 ⊗ J`, and the operators `E_b` by their coproduct. This file is about the *composition* of
`O(z)` and `O'(z)` at the same point. It is an operator from `M ⊗ M'` to `N ⊗ N'` in which a function of `z`, a
derivative or a matrix that acts on `O(z)` from the right is the same as one that acts on `O'(z)` from the left. The
main example is a differential operator `O = ∑ₛ cₛ(z) ∂^{n-s}`, whose coefficients act on `M`, applied to a function
`O'(z)`, whose values act on `M'`.

**Theorem** (`isInsertion_of_isComposition`, and `isInsertion_fieldOp_of_isComposition` for operators that are given by
their coefficients). Suppose that every vector is annihilated by the modes `J_{i,n}` with large `n`. Then the
composition is an insertion between the tensor products. Its actions from the left are those of `O`, its actions from
the right are those of `O'`, and the kinetic terms and the potentials are added.

**Two points** (`current_map₂`, `eventually_charge_map₂`). Consider first the product `O(z) ⊗ O'(z')` at two independent
points. Write `left`, `right` for the actions on `O` and `left'`, `right'` for those on `O'`. The commutator with
`J_{i,n}` is `left i n - right' i n + (left' i n - right i n)`, and the commutator with `E_b` is the sum of the kinetic
terms, of the potentials and of

`∑_{m ≥ 0} ∑_s c_b(m, s) (J_{y,-m-p} (left x m) - (right' y (-m-p)) J_{x,m}`
`    + (1 ⊗ J_{y,-m-p}) (left' x m - right x m) + (left' y (-m-p) - right y (-m-p)) (J_{x,m} ⊗ 1))`,

all applied to `O(z) ⊗ O'(z')`, with `x = x(b,s)` and `y = y(b,s)`. A mode on the left side acts after the product, and
a mode on the right side before it. The action from the right on `O` and the action from the left on `O'` appear only in
the difference `left' - right`. If they agree, then the conditions for an insertion with the actions `left` and
`right'` remain.

**The same point.** The integral of the composition against a test function `t(z)` is formally the integral of
`O(z) ⊗ O'(z')` against `t(z) δ(z - z')`. This function is an infinite sum of products `f(z) g(z')`. On a given vector
only finitely many terms contribute, but their number depends on the vector. So a composition is defined as follows
(`IsComposition`): for finitely many vectors and for indices `n` that are bounded below there is a finite sum
`θ ∈ P ⊗ Q` of products of test functions that can be used in place of `t(z) δ(z - z')` (`IsCompositionKernel`). On `θ`
the actions `right` and `left'` agree. This notion contains only what the theorem needs. It does not fix the
normalization: a multiple of a composition is a composition too.

*Proof of the theorem.* The formulas for two points are applied to `θ`, where the terms with `left' - right` vanish. The
commutator with `E_b` contains the modes `J_{x,m}` for all `m ≥ 0`. For large `m` they annihilate the given vector. For
the other `m` all indices are bounded below, so one element `θ` is enough for all terms.

For the main example, a differential operator of finite order, the elements `θ` are constructed in
`VertexAlgebraTools.DifferentialOperators.FiniteOrder`.

For an operator `O` without action from the right and `O' = 1` the theorem is `IsInsertion.rTensor`. The base ring is an
arbitrary commutative ring. The statements are for even operators, there are no signs.

## Sources

D. Gaiotto and M. Rapčák, arXiv:2012.04118v1, (3.23), describe this composition for representations of the algebra of
M2 branes: the operators that act from the right on the first factor are those that act from the left on the second one,
and the modules are combined by the coproduct. For matrices of currents the composition is a step in the proof of
Theorem 16 in D. Gaiotto, M. Rapčák and Y. Zhou, arXiv:2309.16929v3, Section 8.2.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open Filter
open TensorProduct (map₂)
open scoped TensorProduct
open Finset (range)

/-! ### The product at two points -/

section Compositions

variable {R A B S : Type*} [CommRing R] {P Q T : Type*} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
  [AddCommGroup T] [Module R T] {M N M' N' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']

variable [Fintype S] {c : CoproductData R A B S} {ρ : ModeOperators R A B M} {ρ' : ModeOperators R A B N}
  {σ : ModeOperators R A B M'} {σ' : ModeOperators R A B N'} {τ : ModeOperators R A B (M ⊗[R] M')}
  {τ' : ModeOperators R A B (N ⊗[R] N')} {d : LineData R A B P} {d' : LineData R A B Q} {O : P →ₗ[R] M →ₗ[R] N}
  {O' : Q →ₗ[R] M' →ₗ[R] N'} (h : IsInsertion c ρ ρ' d O) (h' : IsInsertion c σ σ' d' O')
  (hτ : ActsByCoproduct c ρ σ τ) (hτ' : ActsByCoproduct c ρ' σ' τ')
include h h' hτ hτ'

/-- **The product at two points and the modes of the currents.** The commutator of `J_{i,n}` with `O(z) ⊗ O'(z')` is the
sum of the actions of both factors. -/
theorem current_map₂ (i : A) (n : ℤ) (θ : P ⊗[R] Q) (v : M) (w : M') :
    τ'.current i n (map₂ O O' θ (v ⊗ₜ w)) = map₂ O O' θ (τ.current i n (v ⊗ₜ w)) +
      (map₂ O O' ((d.left i n).rTensor Q θ) (v ⊗ₜ w) - map₂ O O' ((d'.right i n).lTensor P θ) (v ⊗ₜ w)) +
        (map₂ O O' ((d'.left i n).lTensor P θ) (v ⊗ₜ w) - map₂ O O' ((d.right i n).rTensor Q θ) (v ⊗ₜ w)) := by
  induction θ using TensorProduct.inductionOn with
  | add θ θ' hθ hθ' =>
    simp only [map_add, LinearMap.add_apply, hθ, hθ']
    abel
  | tmul f g =>
    simp only [hτ.current, hτ'.current, map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      TensorProduct.map₂_apply_tmul, TensorProduct.map_tmul, h.current, h'.current, TensorProduct.add_tmul,
      TensorProduct.sub_tmul, TensorProduct.tmul_add, TensorProduct.tmul_sub]
    abel

/-- **The product at two points and the operators `E_b`.** The commutator of `E_b` with `O(z) ⊗ O'(z')` contains the
kinetic terms and the potentials of both factors, and the products of the modes of the currents with the action from
the left on `O` and with the action from the right on `O'`. The last four terms contain the action from the left on
`O'` and the action from the right on `O`. They cancel if these two actions agree. -/
theorem eventually_charge_map₂ (b : B) (θ : P ⊗[R] Q) (v : M) (w : M') :
    ∀ᶠ k : ℕ in atTop, τ'.charge b (map₂ O O' θ (v ⊗ₜ w)) = map₂ O O' θ (τ.charge b (v ⊗ₜ w)) +
      map₂ O O' ((d.kinetic b).rTensor Q θ + (d'.kinetic b).lTensor P θ) (v ⊗ₜ w) + ∑ m ∈ range k,
        (map₂ O O' ((d.potential b m).rTensor Q θ + (d'.potential b m).lTensor P θ) (v ⊗ₜ w) +
          ∑ s, c.coeff b m s • (τ'.current (c.raise b s) (-(m : ℤ) - c.shift)
              (map₂ O O' ((d.left (c.lower b s) m).rTensor Q θ) (v ⊗ₜ w)) -
            map₂ O O' ((d'.right (c.raise b s) (-(m : ℤ) - c.shift)).lTensor P θ)
              (τ.current (c.lower b s) m (v ⊗ₜ w)) +
            (σ'.current (c.raise b s) (-(m : ℤ) - c.shift)).lTensor N
              (map₂ O O' ((d'.left (c.lower b s) m).lTensor P θ) (v ⊗ₜ w) -
                map₂ O O' ((d.right (c.lower b s) m).rTensor Q θ) (v ⊗ₜ w)) +
            (map₂ O O' ((d'.left (c.raise b s) (-(m : ℤ) - c.shift)).lTensor P θ)
                (ρ.current (c.lower b s) m v ⊗ₜ w) -
              map₂ O O' ((d.right (c.raise b s) (-(m : ℤ) - c.shift)).rTensor Q θ)
                (ρ.current (c.lower b s) m v ⊗ₜ w)))) := by
  induction θ using TensorProduct.inductionOn with
  | add θ θ' hθ hθ' =>
    filter_upwards [hθ, hθ'] with k hθ hθ'
    simp only [map_add, LinearMap.add_apply, hθ, hθ', smul_add, smul_sub, map_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    abel
  | tmul f g =>
    filter_upwards [h.charge b f v, h'.charge b g w, hτ.charge b v w, hτ'.charge b (O f v) (O' g w)] with k h1 h2 h3 h4
    rw [TensorProduct.map₂_apply_tmul, TensorProduct.map_tmul, h4, h1, h2, h3]
    simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.map₂_apply_tmul, TensorProduct.map_tmul,
      map_add, map_sum, map_smul, map_sub, hτ.current, hτ'.current, h.current, h'.current, TensorProduct.add_tmul,
      TensorProduct.tmul_add, TensorProduct.sub_tmul, TensorProduct.tmul_sub, TensorProduct.sum_tmul,
      TensorProduct.tmul_sum, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', LinearMap.add_apply, smul_add,
      smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    abel

omit h h' hτ hτ'

/-! ### The composition at the same point -/

/-- **A finite part of the composition.** Let `G` be an operator between the tensor products that depends on a point,
with the actions `e` on its test functions. The element `θ` of `P ⊗ Q` can be used in place of the function
`t(z) δ(z - z')`, on the vector `u` and for exponents `n ≥ n₀`: the operators `G t` and `O ⊗ O'`, applied to `θ`, have
the same values, also after the action of the data, and on `θ` the action from the right on `O` is the action from the
left on `O'`. -/
structure IsCompositionKernel (d : LineData R A B P) (d' : LineData R A B Q) (e : LineData R A B T)
    (O : P →ₗ[R] M →ₗ[R] N) (O' : Q →ₗ[R] M' →ₗ[R] N') (G : T →ₗ[R] M ⊗[R] M' →ₗ[R] N ⊗[R] N') (n₀ : ℤ) (t : T)
    (θ : P ⊗[R] Q) (u : M ⊗[R] M') : Prop where
  /-- The value of the composition. -/
  value : G t u = map₂ O O' θ u
  /-- The action from the left on the composition is the one on the first factor. -/
  left : ∀ i n, n₀ ≤ n → G (e.left i n t) u = map₂ O O' ((d.left i n).rTensor Q θ) u
  /-- The action from the right on the composition is the one on the second factor. -/
  right : ∀ i n, n₀ ≤ n → G (e.right i n t) u = map₂ O O' ((d'.right i n).lTensor P θ) u
  /-- The action from the right on the first factor is the action from the left on the second factor. -/
  middle : ∀ i n, n₀ ≤ n → map₂ O O' ((d.right i n).rTensor Q θ) u = map₂ O O' ((d'.left i n).lTensor P θ) u
  /-- The kinetic terms are added. -/
  kinetic : ∀ b, G (e.kinetic b t) u = map₂ O O' ((d.kinetic b).rTensor Q θ + (d'.kinetic b).lTensor P θ) u
  /-- The potentials are added. -/
  potential : ∀ b m, G (e.potential b m t) u =
    map₂ O O' ((d.potential b m).rTensor Q θ + (d'.potential b m).lTensor P θ) u

/-- **Compositions at the same point.** The operator `G` with the actions `e` is a composition of `O` and `O'`, for the
test function `t`: for finitely many vectors and for exponents that are bounded below there is a finite sum `θ` of
products of test functions that can be used in place of `t(z) δ(z - z')`. -/
def IsComposition (d : LineData R A B P) (d' : LineData R A B Q) (e : LineData R A B T) (O : P →ₗ[R] M →ₗ[R] N)
    (O' : Q →ₗ[R] M' →ₗ[R] N') (G : T →ₗ[R] M ⊗[R] M' →ₗ[R] N ⊗[R] N') (t : T) : Prop :=
  ∀ (X : Set M) (Y : Set M'), X.Finite → Y.Finite → ∀ n₀ : ℤ, ∃ θ : P ⊗[R] Q, ∀ v ∈ X, ∀ w ∈ Y,
    IsCompositionKernel d d' e O O' G n₀ t θ (v ⊗ₜ w)

variable {e : LineData R A B T} {G : T →ₗ[R] M ⊗[R] M' →ₗ[R] N ⊗[R] N'} {t : T}

include h h' hτ hτ'

namespace IsComposition

/-- The commutator of the composition with the modes of the currents. -/
theorem current (hG : IsComposition d d' e O O' G t) (i : A) (n : ℤ) (u : M ⊗[R] M') : τ'.current i n (G t u) =
    G t (τ.current i n u) + (G (e.left i n t) u - G (e.right i n t) u) := by
  induction u using TensorProduct.inductionOn with
  | add u u' hu hu' =>
    simp only [map_add, hu, hu']
    abel
  | tmul v w =>
    obtain ⟨θ, hθ⟩ := hG {v, ρ.current i n v} {w, σ.current i n w} (Set.toFinite _) (Set.toFinite _) n
    have hv := hθ v (Or.inl rfl) w (Or.inl rfl)
    rw [hv.value, hv.left i n le_rfl, hv.right i n le_rfl, current_map₂ h h' hτ hτ', hv.middle i n le_rfl, sub_self,
      add_zero, hτ.current, map_add, map_add, (hθ _ (Or.inr rfl) w (Or.inl rfl)).value,
      (hθ v (Or.inl rfl) _ (Or.inr rfl)).value]

/-- The commutator of the composition with the operators `E_b`. -/
theorem charge (hG : IsComposition d d' e O O' G t) (hρ : ∀ i, VertexAlgebraTools.Smooth (ρ.current i))
    (hσ : ∀ i, VertexAlgebraTools.Smooth (σ.current i)) (b : B) (u : M ⊗[R] M') : ∀ᶠ k :
      ℕ in atTop, τ'.charge b (G t u) =
      G t (τ.charge b u) + G (e.kinetic b t) u + ∑ m ∈ range k, (G (e.potential b m t) u +
        ∑ s, c.coeff b m s • (τ'.current (c.raise b s) (-(m : ℤ) - c.shift) (G (e.left (c.lower b s) m t) u) -
          G (e.right (c.raise b s) (-(m : ℤ) - c.shift) t) (τ.current (c.lower b s) m u))) := by
  induction u using TensorProduct.inductionOn with
  | add u u' hu hu' =>
    filter_upwards [hu, hu'] with k hu hu'
    simp only [map_add, hu, hu', smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    abel
  | tmul v w =>
    -- the modes with an index `≥ K` annihilate `v` and `w`
    choose K₁ hK₁ using fun s => hρ (c.lower b s) v
    choose K₂ hK₂ using fun s => hσ (c.lower b s) w
    let K : ℕ := Finset.univ.sup K₁ + Finset.univ.sup K₂
    have z₁ : ∀ s (m : ℕ), K ≤ m → ρ.current (c.lower b s) m v = 0 := fun s m hm => hK₁ s m (by
      have := Finset.le_sup (f := K₁) (Finset.mem_univ s); omega)
    have z₂ : ∀ s (m : ℕ), K ≤ m → σ.current (c.lower b s) m w = 0 := fun s m hm => hK₂ s m (by
      have := Finset.le_sup (f := K₂) (Finset.mem_univ s); omega)
    -- the finitely many vectors that occur in the first factor and in the second one
    obtain ⟨k₀, hk₀⟩ := (hτ.charge b v w).exists
    let J (s : S) (m : Fin (k₀ + K)) : M := ρ.current (c.lower b s) (m : ℕ) v
    let J' (s : S) (m : Fin (k₀ + K)) : M' := σ.current (c.lower b s) (m : ℕ) w
    let J'' (s : S) (m : Fin (k₀ + K)) : M' := σ.current (c.raise b s) (-((m : ℕ) : ℤ) - c.shift) w
    obtain ⟨θ, hθ⟩ := hG ({v, ρ.charge b v} ∪ Set.range fun p : S × Fin (k₀ + K) => J p.1 p.2)
      ({w, σ.charge b w} ∪ ((Set.range fun p : S × Fin (k₀ + K) => J' p.1 p.2) ∪
        Set.range fun p : S × Fin (k₀ + K) => J'' p.1 p.2)) (Set.toFinite _) (Set.toFinite _) (-(K : ℤ) - c.shift)
    have hv := hθ v (Or.inl (Or.inl rfl)) w (Or.inl (Or.inl rfl))
    have hE : G t (τ.charge b (v ⊗ₜ w)) = map₂ O O' θ (τ.charge b (v ⊗ₜ w)) := by
      rw [hk₀]
      simp only [map_add, map_sum, map_smul]
      rw [(hθ _ (Or.inl (Or.inr rfl)) w (Or.inl (Or.inl rfl))).value,
        (hθ v (Or.inl (Or.inl rfl)) _ (Or.inl (Or.inr rfl))).value]
      refine congrArg _ (Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun s _ => congrArg _ ?_)
      let m' : Fin (k₀ + K) := ⟨m, (Finset.mem_range.mp hm).trans_le (Nat.le_add_right _ _)⟩
      exact (hθ (J s m') (Or.inr ⟨(s, m'), rfl⟩) (J'' s m') (Or.inr (Or.inr ⟨(s, m'), rfl⟩))).value
    filter_upwards [eventually_charge_map₂ h h' hτ hτ' b θ v w] with k hk
    rw [hv.value, hk, hE, hv.kinetic]
    refine congrArg _ (Finset.sum_congr rfl fun m _ => ?_)
    rw [hv.potential]
    refine congrArg _ (Finset.sum_congr rfl fun s _ => congrArg _ ?_)
    have hm₀ : -(K : ℤ) - c.shift ≤ m := by omega
    rw [hv.left _ _ hm₀, hv.middle _ _ hm₀, sub_self, map_zero, add_zero, hτ.current]
    rcases lt_or_ge m K with hm | hm
    · have hm₁ : -(K : ℤ) - c.shift ≤ -(m : ℤ) - c.shift := by omega
      let m' : Fin (k₀ + K) := ⟨m, hm.trans_le (Nat.le_add_left _ _)⟩
      have hJ := hθ (J s m') (Or.inr ⟨(s, m'), rfl⟩) w (Or.inl (Or.inl rfl))
      have hJ' := hθ v (Or.inl (Or.inl rfl)) (J' s m') (Or.inr (Or.inl ⟨(s, m'), rfl⟩))
      rw [hJ.middle _ _ hm₁, sub_self, add_zero, map_add, map_add, hJ.right _ _ hm₁, hJ'.right _ _ hm₁]
    · rw [z₁ s m hm, z₂ s m hm]
      simp only [TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, add_zero, sub_zero]

end IsComposition

/-- **The composition of two insertions at the same point is an insertion** between the tensor products. Its actions
from the left are those of the first factor, and its actions from the right are those of the second factor. The modes
of the currents with large index have to annihilate every given vector. -/
theorem isInsertion_of_isComposition (hρ : ∀ i, VertexAlgebraTools.Smooth (ρ.current i))
    (hσ : ∀ i, VertexAlgebraTools.Smooth (σ.current i))
    (hG : ∀ t, IsComposition d d' e O O' G t) : IsInsertion c τ τ' e G where
  current i n t u := (hG t).current h h' hτ hτ' i n u
  charge b t u := (hG t).charge h h' hτ hτ' hρ hσ b u

/-- **The composition at the same point, for operators that are given by their coefficients.** It is enough to consider
the basis vectors of the space of test functions. -/
theorem isInsertion_fieldOp_of_isComposition {κ : Type*} {e : LineData R A B (κ →₀ R)}
    {γ : κ → M ⊗[R] M' →ₗ[R] N ⊗[R] N'} (hρ : ∀ i, VertexAlgebraTools.Smooth (ρ.current i))
    (hσ : ∀ i, VertexAlgebraTools.Smooth (σ.current i))
    (hG : ∀ y, IsComposition d d' e O O' (fieldOp γ) (Finsupp.single y 1)) : IsInsertion c τ τ' e (fieldOp γ) :=
  isInsertion_iff_single.mpr ⟨fun i n y u => (hG y).current h h' hτ hτ' i n u,
    fun b y u => (hG y).charge h h' hτ hτ' hρ hσ b u⟩

end Compositions

end VertexAlgebraTools
