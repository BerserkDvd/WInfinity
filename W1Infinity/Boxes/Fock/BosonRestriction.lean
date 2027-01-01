module

public import W1Infinity.Boxes.Modules.GenericModules
public import W1Infinity.Yangian.Restriction.Restriction

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import W1Infinity.Boxes.Fock.BosonStep
import W1Infinity.Yangian.HighestWeight.Divisors

/-!
# Restriction of a product of bosons

The positions in the list are the positions in the full product. The
coproduct shifts the parameter of the next factor by the preceding level
times the cubic parameter. Pairwise distinct lattice cosets give simplicity
before restriction. If they also avoid the origin coset, the restriction
to the M2 algebra stays simple.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open VertexAlgebraTools GeneratingFunctions W1Infinity.W1Inf.RationalModules
open VertexModule (IsIrreducible)

universe u

variable {K : Type u} [Field K] [Algebra ℚ K]

/-- Form a product by appending one-boson factors, with the positions measured
in the product. No separation is required in the definition. -/
inductive BosonProduct (a b : K) :
    {z : K} → List (Fin 3 × K) → PointedModule a b z → Prop where
  | nil {z : K} {P : PointedModule a b z}
      (hP : IsIrreducible K (W1Inf K a b z) P.carrier) (h : HasZerosPoles (sigma₃ a b) P.psi []) :
      BosonProduct a b [] P
  | snoc {z c : K} {P : PointedModule a b z} {F : PointedModule a b c}
      {l : List (Fin 3 × K)} {i : Fin 3} {x : K} (prev : BosonProduct a b l P)
      (hF : IsIrreducible K (W1Inf K a b c) F.carrier)
      (h : HasZerosPoles (sigma₃ a b) F.psi
        [(x + sigma₃ a b * z + boxWeight a b (Pi.single i 1), x + sigma₃ a b * z)]) :
      BosonProduct a b (l ++ [(i, x)]) (P.tensor F)

variable {a b z : K} {l : List (Fin 3 × K)} {P : PointedModule a b z}

/-- Existence for any momenta, including resonant positions. -/
theorem exists_bosonProduct (hab : LinearIndependent ℚ ![a, b])
    (hz : sigma₃ a b * z + boxWeight a b (kinds l) = 0) :
    ∃ P : PointedModule a b z, BosonProduct a b l P := by
  have hs := sigma₃_ne_zero_of_independent hab
  induction l using List.reverseRecOn generalizing z with
  | nil =>
    obtain ⟨P, hP, hd⟩ := exists_pointedModule (ε₁ := a) (ε₂ := b) (ψ := z) hs (Z := 0) (Q := 0) rfl
      (by simpa [kinds_eq_sum, boxWeight] using hz)
    exact ⟨P, .nil hP (hasDivisor_coe_iff.mp hd)⟩
  | append_singleton l s ih =>
    obtain ⟨i, x⟩ := s
    obtain ⟨c, hc⟩ : ∃ c, sigma₃ a b * c + boxWeight a b (Pi.single i 1) = 0 :=
      ⟨-(boxWeight a b (Pi.single i 1) / sigma₃ a b), by rw [mul_neg, mul_div_cancel₀ _ hs, neg_add_cancel]⟩
    obtain ⟨z, rfl⟩ : ∃ w, z = w + c := ⟨z-c, (sub_add_cancel z c).symm⟩
    rw [show kinds (l ++ [(i, x)]) = kinds l + Pi.single i 1 by simp [kinds_eq_sum], boxWeight_add] at hz
    obtain ⟨P, hP⟩ := ih (z := z) (by linear_combination hz - hc)
    obtain ⟨F, hF, h, -, -⟩ := exists_boson hab hc (x + sigma₃ a b * z)
    exact ⟨P.tensor F, .snoc hP hF h⟩

/-- The zero and pole of a factor at its position in the product. -/
def bosonPair (a b : K) (s : Fin 3 × K) : K × K :=
  (s.2 + boxWeight a b (Pi.single s.1 1), s.2)

/-- The function of a product, without any genericity assumption. -/
theorem BosonProduct.function (h : BosonProduct a b l P) :
    HasZerosPoles (sigma₃ a b) P.psi (l.map (bosonPair a b)) := by
  induction h with
  | nil _ h => exact h
  | @snoc z c P F l i x _ _ h ih =>
    rw [PointedModule.psi_tensor, List.map_append]
    convert ih.mulSeq (h.shiftSeq (-(sigma₃ a b * z))) using 3
    rw [List.map_singleton, List.map_singleton, List.singleton_inj, Prod.ext_iff]
    unfold bosonPair
    constructor <;> ring

/-- A product in pairwise distinct cosets is irreducible as a vertex module. -/
theorem BosonProduct.irreducible (h : BosonProduct a b l P) (hab : LinearIndependent ℚ ![a, b])
    (hl : l.Pairwise fun s t => ∀ m n : ℤ, t.2 ≠ s.2 + (m*a + n*b)) :
    IsIrreducible K (W1Inf K a b z) P.carrier := by
  induction h with
  | nil hP _ => exact hP
  | @snoc z c P F l i x prev hF hd ih =>
    obtain ⟨hl, -, hs⟩ := List.pairwise_append.mp hl
    refine isIrreducible_tensor_boson hab (ih hl) prev.function.hasDivisor hF
      (i := i) (x := x) (by rw [add_right_comm]; exact hd.hasDivisor) ?_
    intro y hy m n e
    obtain ⟨t, ht, d, rfl⟩ : ∃ t ∈ l, ∃ d : Box, t.2 + boxWeight a b d = y := by
      simp only [List.map_map, Multiset.mem_add, Multiset.mem_coe, List.mem_map] at hy
      exact hy.elim (fun ⟨t, ht, h⟩ => ⟨t, ht, Pi.single t.1 1, h⟩)
        fun ⟨t, ht, h⟩ => ⟨t, ht, 0, by rw [boxWeight_zero, add_zero]; exact h⟩
    rw [boxWeight, eps₃] at e
    exact hs t ht (i, x) (List.mem_singleton_self _) (d 0 - d 2 - m) (d 1 - d 2 - n)
      (by push_cast; linear_combination -e)

/-- In distinct nonzero cosets every M2-stable subspace is zero or the whole tensor product. -/
theorem BosonProduct.simple_m2 (h : BosonProduct a b l P) (hab : LinearIndependent ℚ ![a, b])
    (hl : l.Pairwise fun s t => ∀ m n : ℤ, t.2 ≠ s.2 + (m*a + n*b))
    (h0 : ∀ s ∈ l, ∀ m n : ℤ, s.2 ≠ m*a + n*b) (N : Submodule K P.carrier)
    (hN : ∀ c, ∀ x ∈ N, m2Action a b z P.carrier c x ∈ N) : N = ⊥ ∨ N = ⊤ := by
  refine P.isHighestWeight.simple_m2_of_poles P.vector_ne_zero (h.irreducible hab hl)
    (sigma₃_ne_zero_of_independent hab) h.function ?_ N hN
  intro s hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
  exact h0 t ht

end W1Infinity.W1Inf
