module

public import VertexAlgebraTools.Algebra.Binomials

import VertexAlgebraTools.Algebra.SumsAndBinomials

/-!
# Arbitrary powers of unipotent operators on families of functions

Let `B` be a commutative ring. A formal sum `∑ₛ G_s ∏ᵢ ∂ᵢ^{λ-sᵢ}`, `s ∈ ℕⁿ`, with coefficients `G_s` in `B` is given by
the family `G`. Composition with a differential operator whose leading term is `∏ᵢ ∂ᵢ` acts on the families by an
operator `D` such that `D - 1` raises the total index `∑ᵢ sᵢ` (`RaisesTotalIndex`).

* `unipotentPow f D λ G`: **the power `D^λ`**, applied to the family `G`, for every element `λ` of a commutative
  `ℚ`-algebra. It is the binomial series `∑ₖ C(λ, k) (D - 1)ᵏ G`, which is a finite sum for every coefficient.
* `unipotentPow_natCast`: for a natural number `λ` this is the iterated operator, by the binomial theorem
  (`pow_apply_eq_sum`).
* `map_unipotentPow`: the powers are compatible with homomorphisms of the rings of functions and of the constants.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools


section Powers

variable {n : ℕ} {B : Type*} [CommRing B]

/-- The operator `N` on families raises the lowest total index: if `G_s = 0` for `∑ᵢ sᵢ < m`, then `(N G)_s = 0` for
`∑ᵢ sᵢ < m + 1`. -/
def RaisesTotalIndex (N : AddMonoid.End ((Fin n → ℕ) → B)) : Prop := ∀ (m : ℕ) (G : (Fin n → ℕ) → B),
  (∀ s, ∑ i, s i < m → G s = 0) → ∀ s, ∑ i, s i < m + 1 → N G s = 0

/-- The `k`-th power of an operator that raises the lowest total index raises it by `k`. -/
theorem RaisesTotalIndex.pow {N : AddMonoid.End ((Fin n → ℕ) → B)} (hN : RaisesTotalIndex N) (k : ℕ) {m : ℕ}
    {G : (Fin n → ℕ) → B} (hG : ∀ s, ∑ i, s i < m → G s = 0) : ∀ s, ∑ i, s i < m + k → (N ^ k) G s = 0 := by
  induction k with
  | zero => exact hG
  | succ k ih => rw [pow_succ']; exact hN _ _ ih

/-- The binomial theorem for the powers of an additive operator `D = 1 + (D - 1)`:
`Dᴺ x = ∑ₖ C(N, k) (D - 1)ᵏ x`. -/
theorem pow_apply_eq_sum {M : Type*} [AddCommGroup M] (D : AddMonoid.End M) (N : ℕ) (x : M) :
    (D ^ N) x = ∑ k ∈ Finset.range (N + 1), N.choose k • ((D - 1) ^ k) x := by
  conv_lhs => rw [← sub_add_cancel D 1, (Commute.one_right (D - 1)).add_pow]
  refine (map_sum (AddMonoidHom.eval x : (M →+ M) →+ M) _ _).trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [one_pow, mul_one]
  exact map_nsmul ((D - 1) ^ k) (N.choose k) x

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- **The power `D^λ` of a unipotent operator**, applied to a family `G`: the binomial series `∑ₖ C(λ, k) (D - 1)ᵏ G`.
If `D - 1` raises the total index, only the terms with `k ≤ ∑ᵢ sᵢ` contribute to the coefficient with the index `s`. -/
def unipotentPow (f : R →+* B) (D : AddMonoid.End ((Fin n → ℕ) → B)) (lam : R) (G : (Fin n → ℕ) → B)
    (s : Fin n → ℕ) : B :=
  ∑ k ∈ Finset.range (∑ i, s i + 1), f (genChoose lam k) * ((D - 1) ^ k) G s

/-- For a natural number the power is the iterated operator. -/
theorem unipotentPow_natCast (f : R →+* B) {D : AddMonoid.End ((Fin n → ℕ) → B)} (hD : RaisesTotalIndex (D - 1)) (N : ℕ)
    (G : (Fin n → ℕ) → B) : unipotentPow f D (N : R) G = (D ^ N) G := by
  classical
  funext s
  have h1 : (D ^ N) G s = ∑ k ∈ Finset.range (N + 1), N.choose k • ((D - 1) ^ k) G s := by
    rw [pow_apply_eq_sum, Finset.sum_apply]
    rfl
  have h2 : unipotentPow f D (N : R) G s =
      ∑ k ∈ Finset.range (∑ i, s i + 1), N.choose k • ((D - 1) ^ k) G s :=
    Finset.sum_congr rfl fun k _ => by rw [genChoose_natCast, map_natCast, nsmul_eq_mul]
  -- both sums can be extended to a common range
  rw [h1, h2, Finset.sum_subset (Finset.subset_union_left (s₂ := Finset.range (N + 1))) fun k _ hk => ?_,
    ← Finset.sum_subset (Finset.subset_union_right (s₁ := Finset.range (∑ i, s i + 1))) fun k _ hk => ?_]
  · rw [Nat.choose_eq_zero_of_lt (by simpa using hk), zero_smul]
  · rw [hD.pow k (m := 0) (fun _ h => absurd h (Nat.not_lt_zero _)) s (by simpa using hk), smul_zero]

/-- The powers are compatible with ring homomorphisms that intertwine the operators. -/
theorem map_unipotentPow {B' S : Type*} [CommRing B'] [CommRing S] [Algebra ℚ S] (h : B →+* B') (g : R →+* S)
    {f : R →+* B} {f' : S →+* B'} (hf : ∀ r, h (f r) = f' (g r)) {D : AddMonoid.End ((Fin n → ℕ) → B)}
    {D' : AddMonoid.End ((Fin n → ℕ) → B')} (hD : ∀ G s, h (D G s) = D' (fun s => h (G s)) s) (lam : R)
    (G : (Fin n → ℕ) → B) (s : Fin n → ℕ) :
    h (unipotentPow f D lam G s) = unipotentPow f' D' (g lam) (fun s => h (G s)) s := by
  have key : ∀ k : ℕ, (fun s => h (((D - 1) ^ k) G s)) = ((D' - 1) ^ k) fun s => h (G s) := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ']
      funext s
      change h (D (((D - 1) ^ k) G) s - ((D - 1) ^ k) G s) =
        D' (((D' - 1) ^ k) fun s => h (G s)) s - ((D' - 1) ^ k) (fun s => h (G s)) s
      rw [map_sub, hD, ← ih]
  rw [unipotentPow, map_sum, unipotentPow]
  exact Finset.sum_congr rfl fun k _ => by rw [map_mul, hf, map_genChoose, ← key]

end Powers

end VertexAlgebraTools
