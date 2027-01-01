module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finset.NatAntidiagonal

/-!
# The generating function of a set with weights

Let every element `i` of a set `I` have a weight `u i ∈ ℕ`. `weightSeries u` is the power series whose coefficient at
`qⁿ` is the number of the elements of weight `n`. For pairs, with the sum of the two weights, the series are multiplied
if every weight occurs finitely often (`weightSeries_prod`).
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open PowerSeries

variable {I J : Type*} (u : I → ℕ) (v : J → ℕ)

/-- The generating function of the numbers of labels of each weight. The coefficient is zero if there are infinitely
many labels of this weight. -/
def weightSeries : PowerSeries ℤ := PowerSeries.mk fun n => (Nat.card {i // u i = n} : ℤ)

/-- Split a pair of total weight n according to its two weights. -/
def weightPairs (n : ℕ) :
    {x : I × J // u x.1 + v x.2 = n} ≃
      Σ s : Finset.HasAntidiagonal.antidiagonal n, {i // u i = s.val.1} × {j // v j = s.val.2} where
  toFun x := ⟨⟨(u x.val.1, v x.val.2), Finset.HasAntidiagonal.mem_antidiagonal.mpr x.property⟩,
    ⟨x.val.1, rfl⟩, ⟨x.val.2, rfl⟩⟩
  invFun x := ⟨(x.2.1.val, x.2.2.val), by
    dsimp only
    rw [x.2.1.property, x.2.2.property]
    exact Finset.HasAntidiagonal.mem_antidiagonal.mp x.1.property⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨⟨a, b⟩, h⟩, ⟨i, hi⟩, ⟨j, hj⟩⟩
    change u i = a at hi
    change v j = b at hj
    subst a b
    rfl

variable [∀ n, Finite {i // u i = n}] [∀ n, Finite {j // v j = n}]

/-- A fixed total degree has finitely many pairs of labels. -/
theorem finite_weightPairs (n : ℕ) : Finite {x : I × J // u x.1 + v x.2 = n} := by
  let _ (s : Finset.HasAntidiagonal.antidiagonal n) :
      Fintype ({i // u i = s.val.1} × {j // v j = s.val.2}) := Fintype.ofFinite _
  exact Finite.of_equiv _ (weightPairs u v n).symm

/-- Product rule for locally finite weight series. -/
theorem weightSeries_prod :
    weightSeries (fun x : I × J => u x.1 + v x.2) = weightSeries u * weightSeries v := by
  ext n
  rw [weightSeries, coeff_mk, coeff_mul, Nat.card_congr (weightPairs u v n), Nat.card_sigma]
  simp only [Nat.card_prod, Nat.cast_sum, Nat.cast_mul, weightSeries, coeff_mk]
  exact Finset.sum_coe_sort _ (fun s : ℕ × ℕ =>
    (Nat.card {i // u i = s.1} : ℤ) * (Nat.card {j // v j = s.2} : ℤ))

end VertexAlgebraTools
