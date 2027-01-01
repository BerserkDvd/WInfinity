module

public import W1Infinity.Yangian.Automorphisms.Reversal
public import VertexAlgebraTools.LinearAlgebra.CyclicPairing
import W1Infinity.Yangian.Triangular

/-!
# Contravariant pairing for a simple highest module

The highest matrix coefficient is unchanged by reversal.
The only triangular words it sees are pure Cartan words.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.AffineYangian

open VertexAlgebraTools

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] {s p : K}
  (ρ : AffineYangian s p →ₐ[K] Module.End K M) {v : M} {w : ℕ → K}
  (hw : ∀ j, ρ (psi s p j) v = w j • v)
  (hf : ∀ j, ρ (f s p j) v = 0) (l : Module.Dual K M)
  (he : ∀ j y, l (ρ (e s p j) y) = 0)

local notation "T" => reversal s p

include hw in
private theorem reverse_cartan (u : List ℕ) :
    ρ (T (u.map (psi s p)).prod) v = ρ (u.map (psi s p)).prod v ∧
      ρ (u.map (psi s p)).prod v = (u.map w).prod • v := by
  induction u with
  | nil => simp
  | cons i u ih =>
    simp only [List.map_cons, List.prod_cons, reversal_mul, reversal_psi, map_mul, mul_apply_eq_comp,
      hw, map_smul, ih.1, ih.2, mul_smul]
    exact ⟨smul_comm _ _ _, smul_comm _ _ _⟩

include hw hf he

/-- Highest matrix coefficients are invariant under the anti-involution. -/
theorem coefficient_reversal (x : AffineYangian s p) : l (ρ (T x) v) = l (ρ x v) := by
  have hx : x ∈ Submodule.span K (Relations.triangularWords (e s p) (f s p) (psi s p) 0 0) := by
    rw [span_triangularWords]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨u, c, r, rfl⟩ := hy
    simp only [Nat.add_zero]
    cases u with
    | cons j u =>
      rw [List.map_cons, List.prod_cons, mul_assoc, reversal_mul, reversal_e, map_mul, mul_apply_eq_comp,
        hf, map_zero, map_zero, map_mul, mul_apply_eq_comp, he]
    | nil =>
      rw [List.map_nil, List.prod_nil, one_mul]
      induction r using List.reverseRecOn with
      | nil =>
        rw [List.map_nil, List.prod_nil, mul_one, (reverse_cartan ρ hw c).1]
      | append_singleton r j _ =>
        rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, ← mul_assoc,
          reversal_mul, reversal_f, map_mul, mul_apply_eq_comp, he, map_mul, mul_apply_eq_comp, hf, map_zero, map_zero]
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | smul r x _ h => simp only [map_smul, LinearMap.smul_apply, h]

/-- A simple highest module with a normalized highest functional has a separating
symmetric pairing exchanging raising and lowering. -/
theorem highestPairing (hl : l v = 1)
    (hgen : ∀ x : M, x ≠ 0 → ∀ y : M, ∃ a, ρ a x = y) :
    Nonempty (CyclicPairing ρ (T) v) := by
  have hv : v ≠ 0 := fun h => zero_ne_one ((map_zero l).symm.trans (h ▸ hl))
  exact cyclicPairing_exists ρ (T) (reversal_mul s p) (reversal_reversal s p) (reversal_one s p)
    v l hl (coefficient_reversal ρ hw hf l he) (hgen v hv) (fun x hx => hgen x hx v)

end W1Infinity.Yangian.AffineYangian
