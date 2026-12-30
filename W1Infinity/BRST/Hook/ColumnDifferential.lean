module

public import W1Infinity.BRST.Hook.DifferentialCurrents

import Mathlib.Tactic.FieldSimp
import W1Infinity.BRST.Hook.ColumnTriples

/-!
# The BRST operator on the sum of the columns

The main part of the fields `J`, `T`, `V` is the sum of the triples of the single columns in the sense of the coproduct
(`columnsTriple`). It is formed with the currents `Ê_rs` for rows `r`, `s` in the same column.

* `complexTriple m` is the triple of the column `m`, formed with the hatted currents in the complex. For `m = q` it is
  the triple of the currents of `𝔤𝔩(M+1|L)` (`complexTriple_block`), and for `m ≠ q` that of a free boson
  (`complexTriple_boson`). `toComplex_columnsTriple`: the image of `columnsTriple` in the complex is the sum of these
  triples.
* `Q_sum_columns`: on the sum of the columns the BRST operator is a sum of zero modes of ghosts, `Q = ∑_j c^{j,j+1}₍₀₎`.
* `ghostB_complexTriple`: the zero mode of `c^{j,j+1}` annihilates the triples of all columns except for the columns
  `j` and `j + 1`.

*Proof of the second statement.* On the current `Ê_rs` of a column, `QÊ_rs` contains only the ghosts that come from
the character, and they are equal to `∑_j c^{j,j+1}₍₀₎Ê_rs` (`ghostB_currB`, `ghostB_currR`, `ghostB_currL`,
`ghostB_currA`). The operator `Q - ∑_j c^{j,j+1}₍₀₎` is the zero mode of an odd vector. So its kernel is a vertex
subalgebra. It contains the currents of the columns, hence also the sum of the triples.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook.Closed

open VertexAlgebraTools VertexSuperAlgebra LinearOPE LevelLimit

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (p : I → Parity)
  (q : Fin n) (Ψ : K)

local infixr:75 " ⊙ " => prod (𝕜 := K) (V := HookComplex p q Ψ) (-1)
local notation "Q" => MatterCurrents.Q (hookMatter p q Ψ)
local notation "E" => currB p q Ψ
local notation "R" => currR p q Ψ
local notation "L" => currL p q Ψ
local notation "A" => currA p q Ψ
local notation "C" => ghostB p q Ψ
local notation "CR" => ghostR p q Ψ
local notation "CL" => ghostL p q Ψ

/-! ### The triples of the columns in the complex -/

/-- The fields `J`, `T`, `V` of the column `m` in the complex. -/
def complexTriple : ℕ → Fin 3 → HookComplex p q Ψ := tripleOf p q Ψ (hatC p q Ψ)

/-- The currents of the column `q` in the complex. -/
def blockHat (x : Option I × Option I) : HookComplex p q Ψ := hatC p q Ψ (blockRow q x.1) (blockRow q x.2)

/-- The triple of the column `q`. -/
theorem complexTriple_block : complexTriple p q Ψ q = blockTriple p Ψ (blockHat p q Ψ) := ite_eq_left rfl

/-- The triple of a column `m ≠ q`. -/
theorem complexTriple_boson {m : ℕ} (hm : m ≠ q) : complexTriple p q Ψ m = boson Ψ (-Ψ⁻¹ • E m m) := by
  rw [complexTriple, tripleOf, ite_eq_right hm]
  split_ifs with h
  · rw [currB_eq p q Ψ h h]
  · rw [currB_eq_zero p q Ψ (Or.inr (not_lt.mp h))]

/-- The sum of the columns in the complex. -/
theorem toComplex_columnsTriple (m : ℕ) (k : Fin 3) : toComplex p q Ψ (columnsTriple p q Ψ m k) =
    joinAll (-(Ψ * (Ψ - 1))) (columnLevel p q Ψ) (complexTriple p q Ψ) m k := by
  simp only [map_columnsTriple, toComplex_neg, complexTriple]

/-! ### The zero modes of the ghosts on the currents of the columns -/

section Kernel

variable (j : ℕ)

omit [Fintype I] [DecidableEq I] in
/-- the matrix unit `E_{j,j+1}` has the degree one -/
private theorem deg_succ (hj : j + 1 < n) :
    0 < deg q ((.inl ⟨j, by omega⟩ : Row n I), (.inl ⟨j + 1, hj⟩ : Row n I)) := by
  change 0 < ((j + 1 : ℕ) : ℤ) - (j : ℕ); push_cast; omega

/-- The zero mode of `c^{j,j+1}` on the current `Ê_ii`: it is `c^{j,j+1}` for `i = j`, `-c^{j,j+1}` for `i = j + 1`, and
zero otherwise. -/
theorem ghostB_currB (i : ℕ) : prod (𝕜 := K) 0 (C j (j + 1)) (E i i) =
    (if j = i then C i (i + 1) else 0) - if j + 1 = i then C j i else 0 := by
  by_cases hj : j + 1 < n
  · by_cases hi : i < n
    · rw [ghostB_eq p q Ψ (by omega) hj, currB_eq p q Ψ hi hi,
        ghostC_hatC p q Ψ (sub_self _).le (deg_succ q j hj)]
      simp only [Sum.inl.injEq, Fin.mk.injEq, rowParity, Sum.elim_inl]
      rw [Parity.add_self, Parity.koszulSign_even_left, one_smul]
      change (1 : K) • _ = _
      rw [one_smul]
      congr 1
      · by_cases h : j = i
        · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, ghostB_eq p q Ψ hi hj]
        · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
      · by_cases h : j + 1 = i
        · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, ghostB_eq p q Ψ (by omega) hj]
        · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    · rw [currB_eq_zero p q Ψ (Or.inr (not_lt.mp hi)), map_zero, ghostB_eq_zero p q Ψ (Or.inr (by omega)),
        ghostB_eq_zero p q Ψ (Or.inr (by omega)), ite_self, ite_self, sub_zero]
  · have h0 : C j (j + 1) = 0 := ghostB_eq_zero p q Ψ (Or.inr (not_lt.mp hj))
    have h1 : (if j = i then C i (i + 1) else 0) = 0 := by
      split_ifs with h
      · rw [← h, h0]
      · rfl
    have h2 : (if j + 1 = i then C j i else 0) = 0 := by
      split_ifs with h
      · rw [← h, h0]
      · rfl
    rw [h0, h1, h2, map_zero, LinearMap.zero_apply, sub_zero]

/-- The zero mode of `c^{j,j+1}` on the current `Ê_qa`: it is `(-1)^{|a|} c^{a,q+1}` for `j = q` and zero otherwise. -/
private theorem ghostB_currR (a : I) : prod (𝕜 := K) 0 (C j (j + 1)) (R q a) =
    if j = q then sgn K (p a) • CL a (q + 1) else 0 := by
  have hd : deg q ((.inl ⟨q, q.2⟩ : Row n I), (.inr a : Row n I)) ≤ 0 := (sub_self ((q : ℕ) : ℤ)).le
  by_cases hj : j + 1 < n
  · rw [ghostB_eq p q Ψ (by omega) hj, currR_eq p q Ψ q.2 a, ghostC_hatC p q Ψ hd (deg_succ q j hj),
      ite_eq_right (c := (Sum.inr a : Row n I) = _) (by simp), smul_zero, sub_zero]
    simp only [Sum.inl.injEq, Fin.mk.injEq]
    by_cases h : j = q
    · subst h
      rw [ite_eq_left rfl, ite_eq_left rfl, ghostL_eq p q Ψ a hj]
      rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), smul_zero]
  · rw [ghostB_eq_zero p q Ψ (Or.inr (by omega)), map_zero, LinearMap.zero_apply]
    split_ifs with h
    · rw [ghostL_eq_zero p q Ψ a (by omega), smul_zero]
    · rfl

/-- The zero mode of `c^{j,j+1}` on the current `Ê_aq`: it is `-c^{q-1,a}` for `j + 1 = q` and zero otherwise. -/
private theorem ghostB_currL (a : I) : prod (𝕜 := K) 0 (C j (j + 1)) (L a q) = -if j + 1 = q then CR j a else 0 := by
  have hd : deg q ((.inr a : Row n I), (.inl ⟨q, q.2⟩ : Row n I)) ≤ 0 := (sub_self ((q : ℕ) : ℤ)).le
  by_cases hj : j + 1 < n
  · rw [ghostB_eq p q Ψ (by omega) hj, currL_eq p q Ψ a q.2, ghostC_hatC p q Ψ hd (deg_succ q j hj),
      ite_eq_right (c := (Sum.inr a : Row n I) = _) (by simp), zero_sub, smul_neg, smul_smul]
    simp only [Sum.inl.injEq, Fin.mk.injEq]
    congr 1
    by_cases h : j + 1 = q
    · rw [ite_eq_left h, ite_eq_left h.symm, ghostR_eq p q Ψ (by omega) a]
      change (sgn K (p a + Parity.even) * Parity.koszulSign K (p a + Parity.even) (Parity.even + p a)) • _ = _
      rw [Parity.add_even, Parity.even_add, sgn_eq, Parity.koszulSign_mul_self, one_smul]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), smul_zero]
  · rw [ghostB_eq_zero p q Ψ (Or.inr (by omega)), map_zero, LinearMap.zero_apply,
      ite_eq_right (by have := q.2; omega), _root_.neg_zero]

/-- The zero mode of `c^{j,j+1}` annihilates the currents of `𝔤𝔩(M|L)`. -/
private theorem ghostB_currA (a b : I) : prod (𝕜 := K) 0 (C j (j + 1)) (A a b) = 0 := by
  have hd : deg q ((.inr a : Row n I), (.inr b : Row n I)) ≤ 0 := (sub_self ((q : ℕ) : ℤ)).le
  by_cases hj : j + 1 < n
  · rw [ghostB_eq p q Ψ (by omega) hj, currA_eq, ghostC_hatC p q Ψ hd (deg_succ q j hj),
      ite_eq_right (c := (Sum.inr a : Row n I) = _) (by simp), ite_eq_right (c := (Sum.inr b : Row n I) = _) (by simp),
      smul_zero, sub_zero, smul_zero]
  · rw [ghostB_eq_zero p q Ψ (Or.inr (by omega)), map_zero, LinearMap.zero_apply]

end Kernel

/-! ### The BRST operator on the columns -/

section Columns

/-- a sum with one term, at the predecessor of `i` -/
private theorem sum_range_prev {W : Type*} [AddCommMonoid W] (F : ℕ → W) {i : ℕ} (hi : i ≤ n) :
    ∑ j ∈ Finset.range n, (if j + 1 = i then F j else 0) = prev F i := by
  cases i with
  | zero => exact Finset.sum_eq_zero fun j _ => ite_eq_right (Nat.succ_ne_zero j)
  | succ i =>
    rw [Finset.sum_eq_single i (fun j _ h => ite_eq_right fun e => h (Nat.succ_injective e)) fun h =>
      absurd (Finset.mem_range.mpr hi) h, ite_eq_left rfl]
    rfl

/-- The BRST operator on the diagonal currents of the block: `QÊ_ii = c^{i,i+1} - c^{i-1,i}`. -/
theorem Q_currB_diag {i : ℕ} (hi : i < n) : Q (E i i) = C i (i + 1) - prev (fun t => C t (t + 1)) i := by
  have h : ∀ a, CL a i ⊙ L a i = 0 ∧ CR i a ⊙ R i a = 0 := fun a => by
    rcases Nat.lt_or_ge (q : ℕ) i with h | h
    · rw [currL_eq_zero p q Ψ a h, ghostR_eq_zero p q Ψ a h.le, map_zero, map_zero, LinearMap.zero_apply]
      exact ⟨rfl, rfl⟩
    · rw [ghostL_eq_zero p q Ψ a (Or.inl h), map_zero, LinearMap.zero_apply]
      refine ⟨rfl, ?_⟩
      rcases h.eq_or_lt with h | h
      · rw [ghostR_eq_zero p q Ψ a h.ge, map_zero, LinearMap.zero_apply]
      · rw [currR_eq_zero p q Ψ a (Or.inl h), map_zero]
  have h1 := Q_currB p q Ψ (j := i) (k := 0) hi
  simp only [add_zero, Finset.range_zero, Finset.sum_empty, h, Finset.sum_const_zero,
    ghostB_eq_zero p q Ψ (i := i) (j := i) (Or.inl le_rfl), map_zero, smul_zero, sub_zero, zero_add] at h1
  rw [h1]
  cases i <;> rfl

/-- The BRST operator on the currents `Ê_qa`: `QÊ_qa = (-1)^{|a|} c^{a,q+1}`. -/
theorem Q_currR_diag (a : I) : Q (R q a) = sgn K (p a) • CL a (q + 1) := by
  have h1 := Q_currR p q Ψ (k := 0) q.2 a
  simpa only [add_zero, Finset.range_zero, Finset.sum_empty, ghostL_eq_zero p q Ψ _ (Or.inl le_rfl), map_zero,
    LinearMap.zero_apply, Finset.sum_const_zero, smul_zero, sub_zero, zero_add] using h1

/-- The BRST operator on the currents `Ê_aq`: `QÊ_aq = -c^{q-1,a}`. -/
theorem Q_currL_diag (a : I) : Q (L a q) = -prev (fun t => CR t a) q := by
  have h1 := Q_currL p q Ψ (j := q) (k := 0) rfl a
  simpa only [Finset.range_zero, Finset.sum_empty, ghostR_eq_zero p q Ψ _ le_rfl, map_zero,
    LinearMap.zero_apply, Finset.sum_const_zero, smul_zero, sub_zero, add_zero, zero_sub] using h1

/-- A property of all currents of the column `q` can be checked for the four kinds of currents `Ê_qq`, `Ê_qa`, `Ê_aq`,
`Ê_ab`. -/
private theorem blockHat_cases {P : HookComplex p q Ψ → Prop} (hB : P (E q q)) (hR : ∀ a, P (R q a))
    (hL : ∀ a, P (L a q)) (hA : ∀ a b, P (A a b)) (x : Option I × Option I) : P (blockHat p q Ψ x) := by
  obtain ⟨_ | a, _ | b⟩ := x
  · have h := hB; rwa [currB_eq p q Ψ q.2 q.2] at h
  · have h := hR b; rwa [currR_eq p q Ψ q.2] at h
  · have h := hL a; rwa [currL_eq p q Ψ a q.2] at h
  · have h := hA a b; rwa [currA_eq] at h

/-- A vertex subalgebra that contains the currents of a column contains the triple of the column. -/
private theorem complexTriple_mem (S : VertexSubalgebra K (HookComplex p q Ψ)) {m : ℕ} (hB : E m m ∈ S.carrier)
    (hF : m = q → ∀ x, blockHat p q Ψ x ∈ S.carrier) (k : Fin 3) : complexTriple p q Ψ m k ∈ S.carrier := by
  by_cases h : m = q
  · subst h
    rw [complexTriple_block]
    exact (isWeightFamily_carrier S).blockTriple (hF rfl) k
  · rw [complexTriple_boson p q Ψ h]
    exact (isWeightFamily_carrier S).boson (S.carrier.smul_mem _ hB) Ψ k

/-- The ghosts `c^{ij}` of the block are odd. -/
theorem ghostB_odd (i j : ℕ) : proj (𝕜 := K) Parity.odd (C i j) = C i j := by
  by_cases h : i < n ∧ j < n
  · rw [ghostB_eq p q Ψ h.1 h.2]
    exact ghostC_homog p q Ψ (.inl ⟨i, h.1⟩) (.inl ⟨j, h.2⟩)
  · rw [show C i j = 0 from dite_eq_right h, map_zero]

/-- **On the sum of the columns the BRST operator is a sum of zero modes of ghosts**: `Q = ∑_j c^{j,j+1}₍₀₎`. -/
theorem Q_sum_columns (k : Fin 3) {m : ℕ} (hm : m ≤ n) :
    Q (toComplex p q Ψ (columnsTriple p q Ψ m k)) =
      ∑ j ∈ Finset.range n, prod (𝕜 := K) 0 (C j (j + 1)) (toComplex p q Ψ (columnsTriple p q Ψ m k)) := by
  -- the difference is the zero mode of an odd vector, so its kernel is a vertex subalgebra
  let w := (hookMatter p q Ψ).q - ∑ j ∈ Finset.range n, C j (j + 1)
  have hw : proj (𝕜 := K) Parity.odd w = w := by
    rw [map_sub, map_sum, (hookMatter p q Ψ).q_par]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => ghostB_odd p q Ψ j (j + 1))
  let S : VertexSubalgebra K (HookComplex p q Ψ) := VertexAlgebraTools.zeroKer {w} fun u hu =>
    ⟨Parity.odd, by rw [Set.mem_singleton_iff.mp hu, hw]⟩
  have hS : ∀ {x}, x ∈ S.carrier ↔ Q x = ∑ j ∈ Finset.range n, prod (𝕜 := K) 0 (C j (j + 1)) x := fun {x} => by
    rw [VertexAlgebraTools.mem_zeroKer, ← sub_eq_zero, ← VertexAlgebraTools.prod_sum_left]
    refine ⟨fun h => ?_, fun h u hu => ?_⟩
    · have h1 := h w rfl
      rwa [map_sub, LinearMap.sub_apply] at h1
    · rw [Set.mem_singleton_iff.mp hu, map_sub, LinearMap.sub_apply]
      exact h
  have hB : ∀ i < n, E i i ∈ S.carrier := fun i hi => hS.mpr <| by
    rw [Q_currB_diag p q Ψ hi, Finset.sum_congr rfl fun j _ => ghostB_currB p q Ψ j i, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr hi), sum_range_prev (fun j => C j i) hi.le]
    cases i <;> rfl
  have hF : ∀ x, blockHat p q Ψ x ∈ S.carrier := by
    refine blockHat_cases p q Ψ (hB q q.2) (fun a => hS.mpr ?_) (fun a => hS.mpr ?_) fun a b => hS.mpr ?_
    · rw [Q_currR_diag, Finset.sum_congr rfl fun j _ => ghostB_currR p q Ψ j a, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_range.mpr q.2)]
    · rw [Q_currL_diag, Finset.sum_congr rfl fun j _ => ghostB_currL p q Ψ j a, Finset.sum_neg_distrib,
        sum_range_prev (fun j => CR j a) q.2.le]
    · rw [Q_currA, Finset.sum_congr rfl fun j _ => ghostB_currA p q Ψ j a b, Finset.sum_const_zero]
  have h := (isWeightFamily_carrier S).joinAll (s := -(Ψ * (Ψ - 1))) (ψ := columnLevel p q Ψ)
    (t := complexTriple p q Ψ) (m := m) (fun i hi k => complexTriple_mem p q Ψ S (hB i (by omega)) (fun _ => hF) k) k
  rw [← toComplex_columnsTriple] at h
  exact hS.mp h

/-- The zero mode of `c^{j,j+1}` annihilates the triples of the other columns. -/
theorem ghostB_complexTriple {j m : ℕ} (h : m ≠ j) (h' : m ≠ j + 1) (k : Fin 3) :
    prod (𝕜 := K) 0 (C j (j + 1)) (complexTriple p q Ψ m k) = 0 := by
  let S : VertexSubalgebra K (HookComplex p q Ψ) := VertexAlgebraTools.zeroKer {C j (j + 1)} fun u hu =>
    ⟨Parity.odd, by rw [Set.mem_singleton_iff.mp hu, ghostB_odd]⟩
  have hS : ∀ {x}, x ∈ S.carrier ↔ prod (𝕜 := K) 0 (C j (j + 1)) x = 0 := fun {x} => by
    rw [VertexAlgebraTools.mem_zeroKer]
    exact ⟨fun h => h _ rfl, fun h u hu => by rw [Set.mem_singleton_iff.mp hu]; exact h⟩
  have hB : E m m ∈ S.carrier := hS.mpr <| by
    rw [ghostB_currB, ite_eq_right h.symm, ite_eq_right h'.symm, sub_zero]
  refine hS.mp (complexTriple_mem p q Ψ S hB (fun e => ?_) k)
  subst e
  exact blockHat_cases p q Ψ hB (fun a => hS.mpr ((ghostB_currR p q Ψ j a).trans (ite_eq_right h.symm)))
    (fun a => hS.mpr ((ghostB_currL p q Ψ j a).trans (by rw [ite_eq_right h'.symm, _root_.neg_zero])))
    fun a b => hS.mpr (ghostB_currA p q Ψ j a b)

/-- For `Ψ ≠ 1` the zero mode of `c^{j,j+1}` on the field `J` of the column `m` is `-1/Ψ` times its value on `Ê_mm`. -/
theorem ghostB_complexTriple_zero (h1 : Ψ ≠ 1) (j m : ℕ) : prod (𝕜 := K) 0 (C j (j + 1)) (complexTriple p q Ψ m 0) =
    -Ψ⁻¹ • prod (𝕜 := K) 0 (C j (j + 1)) (E m m) := by
  by_cases h : m = q
  · subst h
    have h2 : Ψ - 1 ≠ 0 := sub_ne_zero.mpr h1
    have h3 : ∀ a, blockHat p q Ψ (some a, some a) = A a a := fun a => (currA_eq p q Ψ a a).symm
    have h4 : blockHat p q Ψ (none, none) = E q q := (currB_eq p q Ψ q.2 q.2).symm
    rw [complexTriple_block]
    change prod (𝕜 := K) 0 _ ((Ψ * (Ψ - 1))⁻¹ • oneJ' K Ψ _) = _
    simp only [oneJ', h3, h4, map_smul, map_sub, map_sum, ghostB_currA, Finset.sum_const_zero, zero_sub,
      smul_smul, ← neg_smul]
    congr 1
    by_cases h0 : Ψ = 0
    · rw [h0]; simp
    · field_simp
  · rw [complexTriple_boson p q Ψ h]
    exact map_smul _ _ _

/-- The field `J` of a column is even. -/
theorem complexTriple_even (m : ℕ) :
    proj (𝕜 := K) Parity.even (complexTriple p q Ψ m 0) = complexTriple p q Ψ m 0 := by
  have hr : ∀ r : Row n I, proj (𝕜 := K) Parity.even (hatC p q Ψ r r) = hatC p q Ψ r r := fun r => by
    have h := hatC_homog p q Ψ r r
    rwa [Parity.add_self] at h
  by_cases h : m = q
  · subst h
    rw [complexTriple_block]
    change proj (𝕜 := K) Parity.even ((Ψ * (Ψ - 1))⁻¹ • oneJ' K Ψ _) = (Ψ * (Ψ - 1))⁻¹ • oneJ' K Ψ _
    simp only [oneJ', map_smul, map_sub, map_sum, blockHat, hr]
  · rw [complexTriple_boson p q Ψ h]
    refine (map_smul _ _ _).trans (congrArg _ ?_)
    by_cases h1 : m < n
    · rw [currB_eq p q Ψ h1 h1, hr]
    · rw [currB_eq_zero p q Ψ (Or.inr (not_lt.mp h1)), map_zero]

end Columns

end W1Infinity.BRST.Hook.Closed
