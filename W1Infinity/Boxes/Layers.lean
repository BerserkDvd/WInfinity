module

public import W1Infinity.Boxes.BosonModules
public import W1Infinity.Character
public import W1Infinity.Truncation

/-!
# MacMahon's formulas for plane partitions

* `macMahon_planePartition`: `∑ q^|π| = ∏_{k ≥ 1} (1 - q^k)^{-k}`, where the sum is over all plane partitions.
* `layerSeries_mul_prod`: `∑ q^|π| = ∏_{k ≥ 1} (1 - q^k)^{-min(k,N)}`, where the sum is over the plane partitions with
  at most `N` layers.

These classical formulas are obtained here from representation theory. Both sides are characters: of `W_{1+∞}` in the
first case, and of the algebra `W_N` with its `U(1)` current in the second case. One basis consists of the states of
the plane partitions, the other one of the ordered monomials in the fields `u_s` and their derivatives
(`card_planePartition`, `card_layers`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open W1Inf

/-! ### Counting -/

/-- A plane partition does not contain the box `(0, 0, N)` if and only if it has at most `N` layers. -/
theorem PlanePartition.notMem_iff_layers {π : PlanePartition} {N : ℕ} :
    (![0, 0, N] : Box) ∉ π.boxes ↔ ∀ b ∈ π.boxes, b 2 < N := by
  refine ⟨fun h b hb => ?_, fun h hb => lt_irrefl N (h _ hb)⟩
  by_contra! h2
  exact h (π.isLowerSet (fun i => by fin_cases i <;> simp [h2]) hb)

/-- The character of `W_N` with its `U(1)` current, over any base ring `R ≠ 0` and for all units `ε₁`, `ε₂`: the rank of
the space of conformal weight `n` is the number of monomials of weight `n` in `u₁, …, u_N` and their derivatives. -/
theorem finrank_map_toFock {R : Type*} [CommRing R] [Algebra ℚ R] [Nontrivial R] (ε₁ ε₂ : Rˣ) (N n : ℕ) :
    Module.finrank R ((wt R (ε₁ : R) ε₂ (N * level₃ ε₁ ε₂) n).map (toFock ε₁ ε₂ N).toLinearMap) =
      Nat.card {m : WMonomial // wMonWeight m = n ∧ inFilt N m} := by
  have h2 : (wt R (ε₁ : R) ε₂ (N * level₃ ε₁ ε₂) n).map (toFock ε₁ ε₂ N).toLinearMap = Submodule.span R
      (Set.range fun m : {m : WMonomial // wMonWeight m = n ∧ inFilt N m} => toFock ε₁ ε₂ N (basis m.1)) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · rintro _ ⟨x, hx, rfl⟩
      change toFock ε₁ ε₂ N x ∈ _
      rw [eq_sum_basis x, map_sum]
      refine Submodule.sum_mem _ fun m hm => ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      by_cases hN : inFilt N m
      · exact Submodule.subset_span ⟨⟨m, by exact_mod_cast hx m (Finsupp.mem_support_iff.mp hm), hN⟩, rfl⟩
      · rw [toFock_basis_eq_zero ε₁ ε₂ N hN]
        exact zero_mem _
    · rintro _ ⟨m, rfl⟩
      exact ⟨basis m.1, basis_mem_wt_of_eq m.2.1, rfl⟩
  have h3 := (wN_linearIndependent ε₁ ε₂ N).comp (fun m : {m : WMonomial // wMonWeight m = n ∧ inFilt N m} =>
    (⟨m.1, m.2.2⟩ : {m : WMonomial // inFilt N m})) fun m m' h => Subtype.ext (congrArg (fun x => x.1) h)
  rw [h2]
  exact Module.finrank_eq_nat_card_basis (Module.Basis.span h3)

/-- The number of plane partitions with `n` boxes and at most `N` layers is the number of monomials of weight `n` in
the fields `u₁, …, u_N` and their derivatives: both numbers are the dimension of the space of weight `n` of the
algebra `W_N`. -/
theorem card_layers (N n : ℕ) : Nat.card {π : PlanePartition // π.size = n ∧ ∀ b ∈ π.boxes, b 2 < N} =
    Nat.card {m : WMonomial // wMonWeight m = n ∧ inFilt N m} := by
  obtain ⟨K, _, _, g, l, h⟩ := VacuumBasis.exists_algebraicIndependent
  have hε := VacuumBasis.linearIndependent_pair h
  have hσ : g * (-1 - g) * eps₃ g (-1 - g) ≠ 0 := sigma₃_ne_zero_of_independent hε
  obtain ⟨u₁, hu₁⟩ : IsUnit g := .mk0 _ (left_ne_zero_of_mul (left_ne_zero_of_mul hσ))
  obtain ⟨u₂, hu₂⟩ : IsUnit (-1 - g) := .mk0 _ (right_ne_zero_of_mul (left_ne_zero_of_mul hσ))
  replace hε : LinearIndependent ℚ ![(u₁ : K), u₂] := by rwa [hu₁, hu₂]
  refine Eq.trans ?_ ((finrank_map_of_ker_eq hε (ker_toBosons₃ u₁ u₂ hε N) n).symm.trans (finrank_map_toFock u₁ u₂ N n))
  exact Nat.card_congr (Equiv.subtypeEquivRight fun π => and_congr_right fun _ => PlanePartition.notMem_iff_layers.symm)

/-! ### Generating functions -/

section Generating

open PowerSeries

/-- The generating function of the plane partitions with at most `N` layers. -/
def layerSeries (N : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (Nat.card {π : PlanePartition // π.size = n ∧ ∀ b ∈ π.boxes, b 2 < N} : ℤ)

/-- **MacMahon's formula for plane partitions with at most `N` layers**: `∑ q^|π| = ∏_{k ≥ 1} (1 - q^k)^{-min(k,N)}`.
The identity is stated modulo `q^(M+1)`, with the product over `k ≤ M`. -/
theorem layerSeries_mul_prod (N : ℕ) {M d : ℕ} (hd : d ≤ M) :
    coeff d (layerSeries N * ∏ k ∈ Finset.range M, (1 - (X : PowerSeries ℤ) ^ (k + 1)) ^ min (k + 1) N) =
      if d = 0 then 1 else 0 := by
  classical
  -- the letters of `u₁, …, u_N` and their derivatives of weight at most `M`
  set F := (lettersUpTo M).filter fun p => p.1 < N
  have hprod : ∏ p ∈ F, (1 - (X : PowerSeries ℤ) ^ (p.1 + p.2 + 1)) =
      ∏ k ∈ Finset.range M, (1 - (X : PowerSeries ℤ) ^ (k + 1)) ^ min (k + 1) N := by
    rw [Finset.prod_filter, lettersUpTo, Finset.prod_biUnion]
    · -- the letters of weight `k + 1` are the pairs `(i, k - i)` with `i < min(k + 1, N)`
      refine Finset.prod_congr rfl fun k _ => ?_
      have hk : (Finset.range (k + 1)).filter (· < N) = Finset.range (min (k + 1) N) := by ext i; simp
      rw [Finset.Nat.prod_antidiagonal_eq_prod_range_succ_mk, ← Finset.prod_filter, hk,
        Finset.prod_congr rfl fun i hi => by rw [Nat.add_sub_of_le (by have := Finset.mem_range.mp hi; omega)],
        Finset.prod_const, Finset.card_range]
    · intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro p hi hj
      exact hij ((Finset.HasAntidiagonal.mem_antidiagonal.mp hi).symm.trans
        (Finset.HasAntidiagonal.mem_antidiagonal.mp hj))
  have hcount : ∀ e ≤ M, Nat.card {π : PlanePartition // π.size = e ∧ ∀ b ∈ π.boxes, b 2 < N} = countIn F e := by
    intro e he
    rw [card_layers]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun m => and_congr_right fun hm => ?_)
    refine ⟨fun h p hp => Finset.mem_filter.mpr ⟨mem_lettersUpTo.mpr ?_, h p hp⟩,
      fun h p hp => (Finset.mem_filter.mp (h hp)).2⟩
    have h1 := mem_support_wMonWeight_le hp
    have h2 : 1 * (p.1 + p.2 + 1) ≤ m p * (p.1 + p.2 + 1) :=
      Nat.mul_le_mul_right _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp))
    omega
  have h := congrArg (coeff d) (genIn_mul_prod F)
  rw [hprod, coeff_one] at h
  rw [← h, coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [layerSeries, genIn, coeff_mk, coeff_mk, hcount _ (by omega)]

/-- **MacMahon's formula**: `∑ q^|π| = ∏_{k ≥ 1} (1 - q^k)^{-k}`, where the sum is over all plane partitions. The
identity is stated modulo `q^(M+1)`, with the product over `k ≤ M`. -/
theorem macMahon_planePartition {M d : ℕ} (hd : d ≤ M) :
    coeff d ((PowerSeries.mk fun n => (Nat.card {π : PlanePartition // π.size = n} : ℤ)) *
      ∏ k ∈ Finset.range M, (1 - (X : PowerSeries ℤ) ^ (k + 1)) ^ (k + 1)) = if d = 0 then 1 else 0 := by
  have h : (PowerSeries.mk fun n => (Nat.card {π : PlanePartition // π.size = n} : ℤ)) = macMahon := by
    ext n
    rw [coeff_mk, macMahon, coeff_mk, card_planePartition]
  rw [h, macMahon_mul_prod hd]

end Generating

end W1Infinity
