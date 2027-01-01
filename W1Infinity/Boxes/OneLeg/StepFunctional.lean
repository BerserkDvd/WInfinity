module

public import W1Infinity.Boxes.Counting.StateCount

/-!
# A component of a positive-index raising current

Compose the functional with `ψ₃` minus a scalar.
On polynomial translates of an eigenvector this inserts a factor
of X. The Cartan modes commute, so the functional test on all
indices then applies to this composition.
-/

@[expose] public section

namespace W1Infinity.Yangian

open VertexAlgebraTools GeneratingFunctions Polynomial

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K M : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  {a b : K} {E F Ψ : ℕ → Module.End K M} {χ η : ℕ → K} {x : M}
  {L : Submodule K M} {ξ : M →ₗ[K] K} {s : K}

/-- A transition other than the one at s is killed by a polynomial nonzero at s. -/
theorem avoid_transition (hY : Relations (sigma₂ a b) (sigma₃ a b) E F Ψ) (hσ : sigma₃ a b ≠ 0)
    (hx : ∀ n, Ψ n x = χ n • x) (hL : ∀ p, polyOp E (X*p) x ∈ L)
    (hξ : ∀ z ∈ L, ∀ n, ξ (Ψ n z) = η n * ξ z) (hs : η ≠ boxPsi a b χ {s}) :
    ∃ D : K[X], D.eval s ≠ 0 ∧ ∀ p, ξ (polyOp E (X*(D*p)) x) = 0 := by
  let T := Ψ 3 - (χ 3 + 2 * sigma₃ a b * χ 0) • (1 : Module.End K M)
  have ht (p) : T (polyOp E p x) = (6 : K) • polyOp E (X*p) x := (hY.polyOp_X_mul hx p).symm
  have htt (j : ℕ) (y : M) : T (Ψ j y) = Ψ j (T y) := by
    have h := hY.psipsi 3 j
    rw [Ring.lie_def, sub_eq_zero] at h
    simp only [T, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub, map_smul]
    exact congrArg (· - _) (LinearMap.congr_fun h y)
  have he : ∀ z ∈ L.comap T, ∀ n, (ξ.comp T) (Ψ n z) = η n * (ξ.comp T) z := by
    intro z hz n
    rw [LinearMap.comp_apply, htt, hξ _ hz, LinearMap.comp_apply]
  have hm (p) : polyOp E p x ∈ L.comap T := by
    rw [Submodule.mem_comap, ht]
    exact L.smul_mem _ (hL p)
  have hk (p) (h : (ξ.comp T) (polyOp E p x) = 0) : ξ (polyOp E (X*p) x) = 0 := by
    rw [LinearMap.comp_apply, ht, map_smul, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  rcases functional_polyOp hY hσ hx hm he with h | ⟨k, hk', hf⟩
  · exact ⟨1, by simp, fun p => hk _ (h _)⟩
  · have ne : s ≠ k := fun e => hs (e.symm ▸ hk')
    refine ⟨X-C k, by simp [sub_ne_zero.mpr ne], fun p => hk _ ?_⟩
    rw [hf]
    simp

end W1Infinity.Yangian
