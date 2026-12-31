module

public import RectangularW.Super.Miura.Operator

import Mathlib.Tactic.LinearCombination

/-!
# The operator products of the field of weight one for even and odd indices

Let `Uₛ = miura p α L s` be the coefficients of the matrix Miura operator with `L` factors, for the parities `p` of the
matrix indices. The products of `U₁` with all `Uₛ` are linear. With the sign
`σ(a,b,c) = (-1)^{|a||b| + |b||c| + |c||a|}` (`triSign`) they are

`U₁^{ab}₍₀₎ Uₛ^{cd} = σ(a,b,c) (δ_{cb} Uₛ^{ad} - δ_{ad} Uₛ^{cb})`   (`miura_one_prod_zero`),

`U₁^{ab}₍ₙ₊₁₎ U_{r+n+1}^{cd} = (-α)ⁿ [L - r]ₙ₊₁ (α σ(a,b,c) δ_{ad} U_r^{cb} + δ_{ab} U_r^{cd})`

(`miura_one_prod_succ`), where `[x]ₖ = x(x-1)⋯(x-k+1)`, and `U₁₍ₙ₎Uₛ = 0` for `n > s` (`miura_one_prod_of_lt`). So the
terms with `δ_{cb}` or `δ_{ad}` have the sign `σ(a,b,c)`, and the coefficients are those for even indices
(`RectangularW.Miura.CurrentProducts`). They do not depend on the numbers of even and odd indices.

*Proof.* The induction on `L` is the same as for even indices. The products of a current with a matrix `J U` are in
`cur_matrix_mul`. They give the products of the currents of the additional factor with the fields (`cur_miura_succ`).
Only the sum over `e` in the term `J_L Uₛ` of the recursion `miura_succ` needs
an argument. An operator `U₁^{ab}₍ₙ₎` that passes the factor `J_L^{ce}` gets the sign `(-1)^{(|a|+|b|)(|c|+|e|)}`, and
its product with the factor `Uₛ^{ed}` contains the sign `σ(a,b,e)`. The product of the two signs is `σ(a,b,c)`, which
does not depend on `e` (`koszulSign_mul_triSign`).

*Source.* Rapčák, arXiv:1910.00031, §4, equation (4.6), has the products for `s ≤ 3`, with the signs. (The second symbol
in the simple pole for `s = 1` is here `δ_{cb}`, as in equation (4.1) there.) His operator has the factors `κ∂ + J`, so
his fields are `(-1)ˢUₛ`.
-/

@[expose] public section

noncomputable section

namespace RectangularW.Super

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

/-- The commutator of the modes of two currents of the same copy:
`J^{ab}₍ₘ₎J^{cd}₍ₙ₎ - (-1)^{(|a|+|b|)(|c|+|d|)} J^{cd}₍ₙ₎J^{ab}₍ₘ₎ = σ(a,b,c) (δ_{cb} J^{ad}₍ₘ₊ₙ₎ - δ_{ad} J^{cb}₍ₘ₊ₙ₎)
+ m δ_{m+n,0} (α σ(a,b,c) δ_{cb} δ_{ad} + δ_{ab} δ_{cd})`. -/
theorem cur_comm {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] (p : I → Parity) (α : R) (i : ℕ)
    (a b c d : I) (m n : ℤ) (x : AffineCopies p α) :
    prod (𝕜 := R) m (cur p α i a b) (prod (𝕜 := R) n (cur p α i c d) x) =
      Parity.koszulSign R (p a + p b) (p c + p d) •
          prod (𝕜 := R) n (cur p α i c d) (prod (𝕜 := R) m (cur p α i a b) x) +
        triSign R p a b c •
          (dl R c b • prod (𝕜 := R) (m + n) (cur p α i a d) x - dl R a d • prod (𝕜 := R) (m + n) (cur p α i c b) x) +
        if m + n = 0 then ((m : R) * (α * (triSign R p a b c * (dl R c b * dl R a d)) + dl R a b * dl R c d)) • x
        else 0 := by
  have h := signedCurrent_comm (hasOPE_copy (gen_hasOPE (copies ℕ (currentOPE p α))) i) a b c d m n x
  rwa [one_mul] at h

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] (p : I → Parity) (α : R)

/-- **The products of a current with the matrix `J U`** of the same copy, for every matrix `U` of vectors: for `n ≥ 0`
`J^{ab}₍ₙ₎∑ₑ J^{ce}₍₋₁₎U^{ed} = ∑ₑ (-1)^{(|a|+|b|)(|c|+|e|)} J^{ce}₍₋₁₎(J^{ab}₍ₙ₎U^{ed})
+ σ(a,b,c) (δ_{cb} ∑ₑ J^{ae}₍ₙ₋₁₎U^{ed} - J^{cb}₍ₙ₋₁₎U^{ad}) + δ_{n,1} (α σ(a,b,c) δ_{cb} U^{ad} + δ_{ab} U^{cd})`. -/
theorem cur_matrix_mul (U : I → I → AffineCopies p α) (i n : ℕ) (a b c d : I) :
    prod (𝕜 := R) (n : ℤ) (cur p α i a b) (∑ e, prod (𝕜 := R) (-1) (cur p α i c e) (U e d)) =
      ∑ e, Parity.koszulSign R (p a + p b) (p c + p e) •
          prod (𝕜 := R) (-1) (cur p α i c e) (prod (𝕜 := R) (n : ℤ) (cur p α i a b) (U e d)) +
        triSign R p a b c • (dl R c b • ∑ e, prod (𝕜 := R) (n - 1 : ℤ) (cur p α i a e) (U e d) -
          prod (𝕜 := R) (n - 1 : ℤ) (cur p α i c b) (U a d)) +
        if n = 1 then (α * (triSign R p a b c * dl R c b)) • U a d + dl R a b • U c d else 0 := by
  have hJ : ∀ e : I, prod (𝕜 := R) (n : ℤ) (cur p α i a b) (prod (𝕜 := R) (-1) (cur p α i c e) (U e d)) =
      Parity.koszulSign R (p a + p b) (p c + p e) •
          prod (𝕜 := R) (-1) (cur p α i c e) (prod (𝕜 := R) (n : ℤ) (cur p α i a b) (U e d)) +
        triSign R p a b c • (dl R c b • prod (𝕜 := R) (n - 1 : ℤ) (cur p α i a e) (U e d) -
          dl R a e • prod (𝕜 := R) (n - 1 : ℤ) (cur p α i c b) (U e d)) +
        if n = 1 then (α * (triSign R p a b c * (dl R c b * dl R a e)) + dl R a b * dl R c e) • U e d
        else 0 := fun e => by
    rw [cur_comm, ← sub_eq_add_neg]
    congr 1
    by_cases h : n = 1
    · subst h
      rw [ite_eq_left (by norm_num), ite_eq_left rfl, Nat.cast_one, Int.cast_one, one_mul]
    · rw [ite_eq_right (by omega), ite_eq_right h]
  simp only [map_sum, hJ, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, sum_dl_smul]
  congr 1
  split_ifs
  · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, sum_dl_smul]
  · exact Finset.sum_const_zero

/-- All modes of `miura p α L s` commute with all modes of the currents of the copies `i ≥ L`, up to the sign for the
exchange of the two matrix entries. -/
theorem miura_cur_comm {L i : ℕ} (h : L ≤ i) (s : ℕ) (a b c d : I) (m n : ℤ) (v : AffineCopies p α) :
    prod (𝕜 := R) m (miura p α L s a b) (prod (𝕜 := R) n (cur p α i c d) v) =
      Parity.koszulSign R (p a + p b) (p c + p d) •
        prod (𝕜 := R) n (cur p α i c d) (prod (𝕜 := R) m (miura p α L s a b) v) := by
  rw [cur_miura_comm p α h, Parity.koszulSign_comm R (p c + p d), smul_smul, Parity.koszulSign_mul_self, one_smul]

/-- The modes `J_L^{ab}₍ₙ₎`, `n ≥ 0`, of the currents of the last factor on the fields `Uₛ₊₁` for `L + 1` factors. With
the fields `Uₛ` for `L` factors on the right side,
`J_L^{ab}₍ₙ₎Uₛ₊₁^{cd} = σ(a,b,c) (δ_{cb} ∑ₑ J_L^{ae}₍ₙ₋₁₎Uₛ^{ed} - J_L^{cb}₍ₙ₋₁₎Uₛ^{ad})
+ δ_{n,1} (α σ(a,b,c) δ_{cb} Uₛ^{ad} + δ_{ab} Uₛ^{cd})`. -/
theorem cur_miura_succ (L s n : ℕ) (a b c d : I) :
    prod (𝕜 := R) (n : ℤ) (cur p α L a b) (miura p α (L + 1) (s + 1) c d) =
      triSign R p a b c • (dl R c b • ∑ e, prod (𝕜 := R) (n - 1 : ℤ) (cur p α L a e) (miura p α L s e d) -
          prod (𝕜 := R) (n - 1 : ℤ) (cur p α L c b) (miura p α L s a d)) +
        if n = 1 then (α * (triSign R p a b c * dl R c b)) • miura p α L s a d + dl R a b • miura p α L s c d
        else 0 := by
  rw [miura_succ, map_sub, map_add, map_smul, cur_miura p α le_rfl, cur_matrix_mul,
    prod_T_right_of_killed (cur_miura p α le_rfl s a b c d), smul_zero, sub_zero, zero_add]
  simp only [cur_miura p α le_rfl, map_zero, smul_zero, Finset.sum_const_zero, zero_add]

/-- The modes `U₁₍ₙ₎`, `n ≥ 0`, on the fields `Uₛ₊₁` with one more factor of the Miura operator. -/
private theorem miura_one_prod_step (L s n : ℕ) (a b c d : I) :
    prod (𝕜 := R) (n : ℤ) (miura p α (L + 1) 1 a b) (miura p α (L + 1) (s + 1) c d) =
      prod (𝕜 := R) (n : ℤ) (miura p α L 1 a b) (miura p α L (s + 1) c d) +
        ∑ e, Parity.koszulSign R (p a + p b) (p c + p e) •
          prod (𝕜 := R) (-1) (cur p α L c e) (prod (𝕜 := R) (n : ℤ) (miura p α L 1 a b) (miura p α L s e d)) -
        α • T (𝕜 := R) (prod (𝕜 := R) (n : ℤ) (miura p α L 1 a b) (miura p α L s c d)) -
        (α * n) • prod (𝕜 := R) (n - 1 : ℤ) (miura p α L 1 a b) (miura p α L s c d) +
        triSign R p a b c • (dl R c b • ∑ e, prod (𝕜 := R) (n - 1 : ℤ) (cur p α L a e) (miura p α L s e d) -
          prod (𝕜 := R) (n - 1 : ℤ) (cur p α L c b) (miura p α L s a d)) +
        if n = 1 then (α * (triSign R p a b c * dl R c b)) • miura p α L s a d + dl R a b • miura p α L s c d
        else 0 := by
  rw [miura_one_succ_apply, map_add, LinearMap.add_apply, cur_miura_succ, miura_succ]
  simp only [map_add, map_sub, map_sum, map_smul, miura_cur_comm p α le_rfl, prod_T_right]
  module

/-- The zero modes of `U₁` act on the matrix indices of `Uₛ` by the adjoint action. -/
theorem miura_one_prod_zero (L s : ℕ) (a b c d : I) :
    prod (𝕜 := R) 0 (miura p α L 1 a b) (miura p α L s c d) =
      triSign R p a b c • (dl R c b • miura p α L s a d - dl R a d • miura p α L s c b) := by
  induction L generalizing s c d with
  | zero =>
    rw [miura_zero_succ, map_zero, LinearMap.zero_apply]
    rcases s with _ | s
    · rw [miura_zero, miura_zero, smul_comm, sub_self, smul_zero]
    · rw [miura_zero_succ, miura_zero_succ, smul_zero, smul_zero, sub_self, smul_zero]
  | succ L ih =>
    rcases s with _ | s
    · rw [miura_zero, miura_zero, miura_zero, map_smul, prod_vac_nonneg _ _ le_rfl, smul_zero, smul_comm, sub_self,
        smul_zero]
    · have h := miura_one_prod_step p α L s 0 a b c d
      simp only [Nat.cast_zero, ih, mul_zero, zero_smul, sub_zero, zero_sub, map_smul, smul_smul,
        koszulSign_mul_triSign] at h
      rw [h, ite_eq_right (by omega), miura_succ, miura_succ]
      simp only [map_sub, map_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, sum_dl_smul']
      module

/-- The product of `U₁` and `Uₛ` has no poles of order larger than `s + 1`. -/
theorem miura_one_prod_of_lt (L : ℕ) {s n : ℕ} (h : s < n) (a b c d : I) :
    prod (𝕜 := R) (n : ℤ) (miura p α L 1 a b) (miura p α L s c d) = 0 := by
  induction L generalizing s n c d with
  | zero => rw [miura_zero_succ, map_zero, LinearMap.zero_apply]
  | succ L ih =>
    rcases s with _ | s
    · rw [miura_zero, map_smul, prod_vac_nonneg _ _ (by omega), smul_zero]
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [miura_one_prod_step, ih h, ite_eq_right (by omega)]
      simp only [ih (by omega : s < n.succ), show ((n.succ : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring,
        ih (by omega : s < n), cur_miura p α le_rfl, map_zero, Finset.sum_const_zero, smul_zero, add_zero, sub_zero]

/-- The poles of order `n + 2` in the product of `U₁` and `U_{r+n+1}`. -/
theorem miura_one_prod_succ (L r n : ℕ) (a b c d : I) :
    prod (𝕜 := R) ((n + 1 : ℕ) : ℤ) (miura p α L 1 a b) (miura p α L (r + n + 1) c d) =
      ((-α) ^ n * descPoch ((L : R) - r) (n + 1)) •
        ((α * (triSign R p a b c * dl R a d)) • miura p α L r c b + dl R a b • miura p α L r c d) := by
  induction L generalizing r n c d with
  | zero =>
    rw [miura_zero_succ, map_zero, LinearMap.zero_apply]
    rcases r with _ | r
    · rw [Nat.cast_zero, sub_self, descPoch_succ_left, zero_mul, mul_zero, zero_smul]
    · rw [miura_zero_succ, miura_zero_succ, smul_zero, smul_zero, add_zero, smul_zero]
  | succ L ih =>
    -- the mode `n` of `U₁` and the double pole of the current
    have h1 : -((α * ((n + 1 : ℕ) : R)) • prod (𝕜 := R) (n : ℤ) (miura p α L 1 a b) (miura p α L (r + n) c d)) +
        (if n + 1 = 1 then (α * (triSign R p a b c * dl R c b)) • miura p α L (r + n) a d +
          dl R a b • miura p α L (r + n) c d else 0) =
        ((-α) ^ n * ((n + 1) * descPoch ((L : R) - r) n)) •
          ((α * (triSign R p a b c * dl R a d)) • miura p α L r c b + dl R a b • miura p α L r c d) := by
      rcases n with _ | n
      · rw [Nat.cast_zero, miura_one_prod_zero, ite_eq_left rfl, pow_zero, descPoch_zero]
        push_cast
        module
      · rw [← add_assoc, ih, ite_eq_right (by omega)]
        push_cast
        module
    -- the terms with the current `J_L` and with the derivative
    have h2 : ∑ e, Parity.koszulSign R (p a + p b) (p c + p e) • prod (𝕜 := R) (-1) (cur p α L c e)
          (prod (𝕜 := R) ((n + 1 : ℕ) : ℤ) (miura p α L 1 a b) (miura p α L (r + n) e d)) -
        α • T (𝕜 := R) (prod (𝕜 := R) ((n + 1 : ℕ) : ℤ) (miura p α L 1 a b) (miura p α L (r + n) c d)) =
        ((-α) ^ n * descPoch (((L + 1 : ℕ) : R) - r) (n + 1)) •
          ((α * (triSign R p a b c * dl R a d)) • (miura p α (L + 1) r c b - miura p α L r c b) +
            dl R a b • (miura p α (L + 1) r c d - miura p α L r c d)) := by
      rcases r with _ | r
      · simp only [miura_one_prod_of_lt p α L (by omega : 0 + n < n + 1), miura_zero, map_zero, smul_zero, sub_self,
          Finset.sum_const_zero, add_zero]
      · -- the sign of the exchange with the current changes `σ(a,b,e)` to `σ(a,b,c)`
        have hs : ∀ (e : I) (k : R) (x y : AffineCopies p α), Parity.koszulSign R (p a + p b) (p c + p e) •
            k • ((α * (triSign R p a b e * dl R a d)) • x + dl R a b • y) =
              k • ((α * (triSign R p a b c * dl R a d)) • x + dl R a b • y) := fun e k x y => by
          linear_combination (norm := module)
            (k * α * dl R a d) • koszulSign_mul_triSign (R := R) (p := p) a b c e • x +
              k • dl_mul_koszulSign (R := R) (p := p) a b (p c + p e) • y
        simp only [show r + 1 + n = r + n + 1 by omega, ih, miura_succ, map_smul, map_add, hs, Finset.sum_add_distrib,
          ← Finset.smul_sum]
        push_cast
        rw [add_sub_add_right_eq_sub]
        module
    have h3 : descPoch (((L + 1 : ℕ) : R) - r) (n + 1) =
        descPoch ((L : R) - r) (n + 1) + (n + 1) * descPoch ((L : R) - r) n := by
      rw [← descPoch_add_one_succ]; push_cast; congr 1; ring
    rw [miura_one_prod_step, ih, add_sub_assoc, h2, show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring]
    simp only [cur_miura p α le_rfl, Finset.sum_const_zero, smul_zero, sub_self, add_zero]
    rw [sub_eq_add_neg, add_assoc, h1, h3]
    module

end RectangularW.Super
