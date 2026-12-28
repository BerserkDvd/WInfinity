module

public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import W1Infinity.Yangian.ZeroModes

import Mathlib.Data.Finsupp.Multiset
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# The dimension of the space of polynomials of bounded weight

Let `K` be a field. The space `W1Inf.weightLE K n` consists of the polynomials in `X₀, X₁, X₂, …` over `K` of weight at
most `n`, where `X_s` has the weight `s + 1`. The zero mode of a state of weight `n` in `W_{1+∞}` acts on highest weight
vectors by such a polynomial in the highest weights (`W1Inf.exists_zeroModePoly`).

* `finrank_weightLE`: the dimension of `W1Inf.weightLE K n` is the number of the Young diagrams with at most `n` boxes.
* `finite_weightLE`, `finite_youngDiagram_card_le`: the space is finite-dimensional, and there are finitely many Young
  diagrams with at most `n` boxes.

*Proof.* The monomials of weight at most `n` are a basis of the space. The monomial `X₀^{m₀} X₁^{m₁} X₂^{m₂} ⋯`
corresponds to the Young diagram with `m_s` rows of the length `s + 1`, for every `s` (`monomialDiagram`). The number of
its boxes is `∑ (s + 1) m_s`, the weight of the monomial (`card_monomialDiagram`). This is a bijection, because a Young
diagram is determined by the numbers of its rows of the lengths `1, 2, 3, …`, and these numbers are arbitrary.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

/-! ### Monomials and Young diagrams -/

/-- The weight of a monomial is the sum of the weights `s + 1` of its factors `X_s`. -/
theorem sum_map_toMultiset (m : ℕ →₀ ℕ) :
    ((Finsupp.toMultiset m).map (· + 1)).sum = Finsupp.weight (fun s : ℕ => s + 1) m := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, Multiset.map_add, Multiset.sum_add, hf, hg, map_add]
  | single s c => simp [Finsupp.toMultiset_single, Finsupp.weight_single, Multiset.map_nsmul, Multiset.sum_nsmul]

/-- The parts of a partition are positive. So subtracting one from every part and adding it again changes nothing. -/
theorem map_sub_one_add_one {n : ℕ} (p : Nat.Partition n) : (p.parts.map (· - 1)).map (· + 1) = p.parts := by
  rw [Multiset.map_map]
  exact (Multiset.map_congr rfl fun x hx => Nat.sub_add_cancel (p.parts_pos hx)).trans (Multiset.map_id _)

/-- The monomials of weight `n` correspond to the partitions of `n`: the monomial `X₀^{m₀} X₁^{m₁} X₂^{m₂} ⋯` to the
partition with `m_s` parts `s + 1`, for every `s`. -/
def monomialPartition (n : ℕ) : {m : ℕ →₀ ℕ // Finsupp.weight (fun s : ℕ => s + 1) m = n} ≃ Nat.Partition n where
  toFun m := ⟨(Finsupp.toMultiset m.1).map (· + 1), by simp +contextual, (sum_map_toMultiset m.1).trans m.2⟩
  invFun p := ⟨Multiset.toFinsupp (p.parts.map (· - 1)), by
    rw [← sum_map_toMultiset, Multiset.toFinsupp_toMultiset, map_sub_one_add_one, p.parts_sum]⟩
  left_inv m := Subtype.ext (by simp [Multiset.map_map])
  right_inv p := Nat.Partition.ext (by simp only [Multiset.toFinsupp_toMultiset, map_sub_one_add_one])

/-- **The monomials correspond to the Young diagrams**: the monomial `X₀^{m₀} X₁^{m₁} X₂^{m₂} ⋯` to the Young diagram
with `m_s` rows of the length `s + 1`, for every `s`. -/
def monomialDiagram : (ℕ →₀ ℕ) ≃ YoungDiagram :=
  Equiv.ofFiberEquiv fun n => (monomialPartition n).trans YoungDiagram.equivPartition.symm

/-- The number of the boxes of the Young diagram is the weight of the monomial. -/
theorem card_monomialDiagram (m : ℕ →₀ ℕ) : (monomialDiagram m).card = Finsupp.weight (fun s : ℕ => s + 1) m :=
  Equiv.ofFiberEquiv_map (g := YoungDiagram.card) _ m

/-- The monomials of weight at most `n` correspond to the Young diagrams with at most `n` boxes. -/
def monomialEquiv (n : ℕ) :
    {m : ℕ →₀ ℕ | Finsupp.weight (fun s : ℕ => s + 1) m ≤ n} ≃ {Λ : YoungDiagram // Λ.card ≤ n} :=
  monomialDiagram.subtypeEquiv fun m => by rw [card_monomialDiagram, Set.mem_ofPred_eq]

/-- There are finitely many Young diagrams with at most `n` boxes, because there are finitely many partitions of every
number. -/
instance finite_youngDiagram_card_le (n : ℕ) : Finite {Λ : YoungDiagram // Λ.card ≤ n} :=
  ((Set.finite_Iic n).preimage' (f := YoungDiagram.card) fun k _ =>
    have : Finite {Λ : YoungDiagram // Λ.card = k} := Finite.of_equiv _ YoungDiagram.equivPartition.symm
    Set.toFinite {Λ : YoungDiagram | Λ.card = k}).to_subtype

/-! ### The dimension -/

variable (K : Type*) [Field K] (n : ℕ)

/-- The space of the polynomials of weight at most `n` is finite-dimensional. -/
instance finite_weightLE : Module.Finite K (W1Inf.weightLE K n) :=
  have := Finite.of_equiv _ (monomialEquiv n).symm
  Module.Finite.of_basis (MvPolynomial.basisRestrictSupport K _)

/-- **The dimension of the space of the polynomials of weight at most `n`** is the number of the Young diagrams with at
most `n` boxes. -/
theorem finrank_weightLE : Module.finrank K (W1Inf.weightLE K n) = Nat.card {Λ : YoungDiagram // Λ.card ≤ n} :=
  (Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport K _)).trans (Nat.card_congr (monomialEquiv n))

end W1Infinity
