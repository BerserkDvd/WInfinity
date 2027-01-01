module

public import W1Infinity.Yangian.Coproduct.Coproduct

/-!
# The mixed coproduct on vertex modules and particles

Gaiotto and Rapčák, arXiv:2012.04118, (2.43), put the nonnegative
current in the first factor. The same ordered sum can be evaluated on
a pure tensor or at a coefficient of a Laurent series. Each evaluation
uses only finitely many terms. The mixed action and the value on the
first creation operator determine any extension to the affine Yangian.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Coproduct

open VertexAlgebraTools Shifted GeneratingFunctions W1Infinity.W1Inf Filter
open scoped TensorProduct

universe v u

variable {R : Type u} [CommRing R] [Algebra ℚ R] {s p : R}
  {V U I : Type*} [AddCommGroup V] [Module R V] [AddCommGroup U] [Module R U]

/-- On a generating family of M2, the ordered interaction pairs the current
of index m with that of index −m−2. The cutoff may depend on the test. -/
structure IsMixed (ρ : M2 s p →ₐ[R] Module.End R V)
    (test : I → Module.End R V → U) (currentSum : ℕ → I → U)
    (freeEnergy : I → U) (interaction : ℕ → I → U) : Prop where
  vertical : ∀ n i, test i (ρ (M2.t s p 0 n)) = currentSum n i
  energy : ∀ i, ∀ᶠ k : ℕ in atTop, test i (ρ (M2.t s p 2 0)) =
    freeEnergy i + (2*p) • ∑ m ∈ Finset.range k, ((m : R)+1) • interaction m i

/-- Agreement on the two ordered formulas forces equality on every M2 word. -/
theorem IsMixed.unique {ρ τ : M2 s p →ₐ[R] Module.End R V}
    {test : I → Module.End R V → U} {J : ℕ → I → U} {E : I → U} {B : ℕ → I → U}
    (h : IsMixed ρ test J E B) (g : IsMixed τ test J E B)
    (sep : ∀ f f', (∀ i, test i f = test i f') → f = f') : ρ = τ := by
  apply M2.hom_ext_generators
  · exact fun n => sep _ _ fun i => (h.vertical n i).trans (g.vertical n i).symm
  refine sep _ _ fun i => ?_
  obtain ⟨k, h₁, h₂⟩ := ((h.energy i).and (g.energy i)).exists
  exact h₁.trans h₂.symm

/-- The chart at zero and the first creation operator generate the full algebra. -/
theorem extension_unique {F G : AffineYangian s p →ₐ[R] Module.End R V}
    (equal : F.comp (m2ToYangian s p) = G.comp (m2ToYangian s p))
    (first : F (AffineYangian.e s p 0) = G (AffineYangian.e s p 0)) : F = G := by
  have h : F.equalizer G = ⊤ := by
    apply eq_top_of_range_le _ first
    rintro _ ⟨x, rfl⟩
    exact DFunLike.congr_fun equal x
  exact AlgHom.ext fun y => show y ∈ F.equalizer G from h.ge Algebra.mem_top

variable {a b z w : R} (M : Weak.{v} a b z) (N : Weak.{v} a b w)

local notation "σ" => sigma₂ a b
local notation "p₃" => sigma₃ a b
local notation "D" => Module.End R (M.space ⊗[R] N.space)

/-- The mixed action on the Miura tensor product. -/
def mixed : M2 (σ) (p₃) →ₐ[R] D :=
  m2Action a b (z+w) (pair M N).space

/-- Evaluation of the Yangian coproduct on the origin chart. -/
theorem delta_mixed (x : M2 (σ) (p₃)) :
    (delta a b z w (m2ToYangian (σ) (p₃) x)).val (M, N) = mixed M N x := rfl

/-- The ordered formula on a pair of weak modules, at arbitrary levels. -/
theorem mixed_pair : IsMixed (mixed M N)
    (fun xy : M.space × N.space => fun f => f (xy.1 ⊗ₜ[R] xy.2))
    (fun n xy => modeJ a b z M.space n xy.1 ⊗ₜ[R] xy.2 + xy.1 ⊗ₜ[R] modeJ a b w N.space n xy.2)
    (fun xy => energyOp a b z M.space xy.1 ⊗ₜ[R] xy.2 + xy.1 ⊗ₜ[R] energyOp a b w N.space xy.2)
    (fun m xy => modeJ a b z M.space m xy.1 ⊗ₜ[R] modeJ a b w N.space (-(m:ℤ)-2) xy.2) where
  vertical n xy := by
    exact (LinearMap.congr_fun (m2Action_vertical a b (z+w) (pair M N).space n)
      (xy.1 ⊗ₜ[R] xy.2)).trans (modeJ_tmul a b z w xy.1 xy.2 n)
  energy xy := by
    obtain ⟨i, hi⟩ := cut_exists M xy.1
    obtain ⟨j, hj⟩ := cut_exists N xy.2
    filter_upwards [eventually_ge_atTop (max i j)] with k hk
    exact (LinearMap.congr_fun (m2Action_energy a b (z+w) (pair M N).space)
      (xy.1 ⊗ₜ[R] xy.2)).trans (energyOp_tmul a b z w
        (fun m hm => hi m (by omega)) (fun m hm => hj m (by omega)))

/-- The Yangian coproduct is the unique extension with primitive first creation operator. -/
theorem unique_mixed_extension :
    ∃! F : AffineYangian (σ) (p₃) →ₐ[R] D,
      F.comp (m2ToYangian (σ) (p₃)) = mixed M N ∧
      ∀ x y, F (AffineYangian.e _ _ 0) (x ⊗ₜ[R] y) =
        modeJ a b z M.space (-1) x ⊗ₜ[R] y + x ⊗ₜ[R] modeJ a b w N.space (-1) y := by
  have he (x : M.space) (y : N.space) :
      paired M N (AffineYangian.e _ _ 0) (x ⊗ₜ[R] y) =
        modeJ a b z M.space (-1) x ⊗ₜ[R] y + x ⊗ₜ[R] modeJ a b w N.space (-1) y := by
    have h := current_pair M N (.negSucc 0) x y
    rw [current, creation] at h
    exact h
  refine ⟨paired M N, ⟨rfl, he⟩, ?_⟩
  rintro F ⟨hF, hJ⟩
  exact extension_unique hF (TensorProduct.ext' fun x y => (hJ x y).trans (he x y).symm)

end W1Infinity.Yangian.Coproduct
