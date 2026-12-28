module

public import W1Infinity.BRST.Hook.HookStress
public import W1Infinity.BRST.Hook.ReductionCurrents
public import W1Infinity.BRST.Cohomology.ShiftedStress
public import W1Infinity.LowSpin

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The central charge of the Drinfeld–Sokolov reduction

Let `Ψ ≠ 0`, and let `ω = hookStress p q Ψ` be the vector of `HookStress` in the BRST complex of the Drinfeld–Sokolov
reduction of `V^Ψ(𝔤𝔩(M+n|L))`. Let `d = M - L`.

* `hookVirasoro`: `ω` is a conformal vector of the complex. In particular `ω₍₀₎` is the translation operator. The
  central charge is

      c = d² + d(3n² - 1) + 2n³ - n - Ψ n(n² - 1) - (n + d)((n + d)² - 1)/Ψ.

* `reductionStress`, `reductionVirasoro`: the class `[ω]` is a conformal vector of the reduction
  `W = HookReduction p q Ψ`, with the same central charge.
* `reductionCurr_reductionStress`: the currents of `𝔤𝔩(M|L)` in `W` are primary fields of the weight one for `[ω]`.
* `reductionVirasoro_centralCharge_sub`: for `Ψ ≠ 1` the difference of `c` and the central charge of `V^{Ψ-1}(𝔤𝔩(M|L))`
  is the central charge of `W_{1+∞}` for `ε₁ = 1`, `ε₂ = -Ψ` and the level of the corner algebra `Y_{L,M,M+n}`.

*Proof.* The sum of the Sugawara vector and of the conformal vector of the ghosts is a conformal vector of a tensor
product, and `ω` is obtained from it by the shift with the derivative of the current `h = ∑_i ((n-1)/2 - i) Ê_ii`
(`exists_shifted`). The shift adds `12A - 12k` to the central charge, where `k = ∑_i ((n-1)/2 - i)² Ψ - d((n-1)/2 - q)²`
is the coefficient of the double pole of `h` with itself, and `A` is the supertrace of `ad x₀` on `𝔪`. The remaining
calculation consists of sums of the numbers `(n-1)/2 - i` and of their squares. The dependence on the column `q` drops
out. The statements on the reduction follow, because a cocycle is mapped to its class by a homomorphism.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open W1Infinity.VOA.CosetInvariants (tensorInlHom tensorInrHom tensorVirasoro)
open Cohomology (GhostFields ghostFields exists_shifted virasoroOfInjective virasoroOfSurjective)
open Cohomology.GlSuper (gl)

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (p : I → Parity)
  (q : Fin n) {Ψ : K}

/-! ### Sums over the block -/

section Sums

/-- `∑_{i<m} ((n-1)/2 - i) = m(n-m)/2`. -/
private theorem sum_range_dynkin (n m : ℕ) : ∑ i ∈ Finset.range m, (((n : K) - 1) / 2 - i) = m * (n - m) / 2 := by
  have : CharZero K := algebraRat.charZero K
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; field_simp; ring

/-- `∑_i ((n-1)/2 - i)² = n(n²-1)/12`. -/
private theorem sum_dynkin_sq : ∑ i : Fin n, (((n : K) - 1) / 2 - (i : ℕ)) ^ 2 = (n : K) * ((n : K) ^ 2 - 1) / 12 := by
  have : CharZero K := algebraRat.charZero K
  have h : ∀ (x : K) (m : ℕ), ∑ i ∈ Finset.range m, (x - i) ^ 2 =
      m * x ^ 2 - m * (m - 1) * x + m * (m - 1) * (2 * m - 1) / 6 := fun x m => by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; field_simp; ring
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (((n : K) - 1) / 2 - i) ^ 2), h]
  field_simp
  ring

/-- `∑_{i<q} ((n-1)/2 - i) - ∑_{i>q} ((n-1)/2 - i) = q(n-1-q) + (n-1)/2`. -/
private theorem sum_dynkin_side : ∑ i : Fin n, (((n : K) - 1) / 2 - (i : ℕ)) *
    ((if i < q then 1 else 0) - if q < i then 1 else 0) = (q : ℕ) * (n - 1 - (q : ℕ)) + (n - 1) / 2 := by
  have : CharZero K := algebraRat.charZero K
  have h : ∀ i : Fin n, (((n : K) - 1) / 2 - (i : ℕ)) * ((if i < q then 1 else 0) - if q < i then 1 else 0) =
      (if (i : ℕ) < q then ((n : K) - 1) / 2 - (i : ℕ) else 0) +
        (if (i : ℕ) < q + 1 then ((n : K) - 1) / 2 - (i : ℕ) else 0) - (((n : K) - 1) / 2 - (i : ℕ)) := fun i => by
    simp only [Fin.lt_def]
    split_ifs <;> first | omega | ring
  have hs : ∀ m ≤ n, ∑ i ∈ Finset.range n, (if i < m then ((n : K) - 1) / 2 - i else 0) = m * (n - m) / 2 :=
    fun m hm => by
      rw [← Finset.sum_filter, show (Finset.range n).filter (· < m) = Finset.range m by ext; simp; omega,
        sum_range_dynkin]
  have hq := q.2
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Fin.sum_univ_eq_sum_range (fun i : ℕ => if i < (q : ℕ) then ((n : K) - 1) / 2 - i else 0),
    Fin.sum_univ_eq_sum_range (fun i : ℕ => if i < (q : ℕ) + 1 then ((n : K) - 1) / 2 - i else 0),
    Fin.sum_univ_eq_sum_range (fun i : ℕ => ((n : K) - 1) / 2 - i), hs _ (by omega), hs _ (by omega), sum_range_dynkin]
  push_cast
  field_simp
  ring

end Sums

/-! ### The conformal vector -/

/-- **The vector `-∑ b_a ∂c^a` is a conformal vector** of the algebra of the ghosts of `𝔪`. The ghosts `b` have the
weight one and the ghosts `c` the weight zero. -/
def posGhostVirasoro : VirasoroElement K (Pairs K (posLie K p q).ghostPar) :=
  (ghostFields (posLie K p q)).virasoro (by
    refine zeroMode_eq_T (f := VertexAlgHom.id _) (ghostFields (posLie K p q)).Ω_even (fun a => ?_)
      Function.surjective_id
    rcases a with a | a
    · exact (ghostFields (posLie K p q)).Ω_c a 0
    · exact (ghostFields (posLie K p q)).Ω_b a 0)

omit [Algebra ℚ K] in
/-- The superdimension of `𝔪` is `n(n-1)/2 + (n-1)(M-L)`. -/
private theorem sum_posLie_s [CharZero K] : ∑ a : Pos I q, (posLie K p q).s a =
    (n : K) * (n - 1) / 2 + (n - 1) * sdim K p := by
  have h : ∀ r s : Row n I, (gl K (rowParity (n := n) p)).s (r, s) = sgn K (rowParity p r) * sgn K (rowParity p s) :=
    fun r s => (sgn_eq _).symm.trans (sgn_add _ _)
  have h1 : ∑ a : Pos I q, (posLie K p q).s a = ∑ r : Row n I, sgn K (rowParity p r) *
      (n - 1 - (col q r : ℕ) + if col q r < q then sdim K p else 0) := by
    refine (sum_ite_pos q fun l : Row n I × Row n I => (gl K (rowParity (n := n) p)).s l).trans ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← sum_after, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [h, mul_ite, mul_zero]
    refine if_congr ?_ rfl rfl
    unfold deg
    rw [Fin.lt_def]
    dsimp only
    omega
  have h2 : ∀ m : ℕ, ∑ i ∈ Finset.range m, ((n : K) - 1 - i) = m * (n - 1) - m * (m - 1) / 2 := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; field_simp; ring
  have h3 : ∑ i : Fin n, ((n : K) - 1 - (i : ℕ) + if i < q then sdim K p else 0) =
      n * (n - 1) / 2 + (q : ℕ) * sdim K p := by
    rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (fun i : ℕ => (n : K) - 1 - i), h2, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, show (Finset.univ.filter (· < q)) = Finset.Iio q by ext; simp, Fin.card_Iio]
    field_simp
    ring
  have h4 : ∑ a : I, sgn K (p a) * ((n : K) - 1 - (q : ℕ) + if q < q then sdim K p else 0) =
      sdim K p * (n - 1 - (q : ℕ)) := by
    rw [ite_eq_right (lt_irrefl q), add_zero, ← Finset.sum_mul]
    rfl
  rw [h1, Fintype.sum_sum_type]
  refine (congrArg₂ (· + ·) ((Finset.sum_congr rfl fun i _ => one_mul _).trans h3) h4).trans ?_
  ring

/-- The current of `x₀` is even. -/
private theorem gradingCurrent_even : proj (𝕜 := K) Parity.even (gradingCurrent p q Ψ) = gradingCurrent p q Ψ := by
  rw [gradingCurrent, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h := (hookData p q Ψ).hat_par (r, r)
  rw [show (gl K (rowParity (n := n) p)).par (r, r) = Parity.even from Parity.add_self _] at h
  rw [map_smul]
  exact congrArg _ h

/-- The products of the current of `x₀` with the unshifted conformal vector. -/
private theorem gradingCurrent_unshifted (h0 : Ψ ≠ 0) (m : ℕ) : prod (𝕜 := K) (m : ℤ) (gradingCurrent p q Ψ)
    (tensorInlHom (𝕜 := K) (glStress (rowParity (n := n) p) Ψ) + (hookGhosts p q Ψ).Ω) =
      if m = 1 then gradingCurrent p q Ψ else if m = 2 then
        -(∑ r, dynkin K r * posStr K p q (r, r)) • vac (𝕜 := K) else 0 := by
  rw [gradingCurrent, Cohomology.prod_sum_left]
  simp only [map_smul, LinearMap.smul_apply, hat_unshifted p q h0]
  by_cases h1 : m = 1
  · simp [h1]
  by_cases h2 : m = 2
  · simp only [h2, OfNat.ofNat_ne_one, ite_false, ite_true, neg_smul, smul_neg, smul_smul, Finset.sum_neg_distrib,
      ← Finset.sum_smul]
  · simp [h1, h2]

/-- The products of the current of `x₀` with itself. -/
private theorem gradingCurrent_self (m : ℕ) :
    prod (𝕜 := K) (m : ℤ) (gradingCurrent p q Ψ) (gradingCurrent p q Ψ) =
      if m = 1 then (∑ r, dynkin K r * ∑ s, dynkin K s * hatForm p q Ψ (r, r) (s, s)) • vac (𝕜 := K) else 0 := by
  conv_lhs => arg 1; arg 2; rw [gradingCurrent]
  rw [Cohomology.prod_sum_left]
  simp only [map_smul, LinearMap.smul_apply, hat_gradingCurrent, sub_self, zero_smul]
  by_cases h1 : m = 1
  · simp only [h1, one_ne_zero, ite_false, ite_true, smul_smul, ← Finset.sum_smul]
  · simp [h1]

/-- The number `A` in the product `ω'₍₂₎h = A|0⟩` of the unshifted conformal vector `ω'` and the current of `x₀`. -/
private theorem sum_dynkin_posStr [CharZero K] : ∑ r, dynkin K r * posStr K p q (r, r) =
    (n : K) * (n ^ 2 - 1) / 6 + sdim K p * ((q : ℕ) * (n - 1 - (q : ℕ)) + (n - 1) / 2) := by
  have h : ∀ i : Fin n, dynkin K (.inl i : Row n I) * posStr K p q (.inl i, .inl i) =
      2 * (((n : K) - 1) / 2 - (i : ℕ)) ^ 2 + sdim K p * ((((n : K) - 1) / 2 - (i : ℕ)) *
        ((if i < q then 1 else 0) - if q < i then 1 else 0)) := fun i => by
    rw [posStr_eq, ite_eq_left rfl, sideDim_eq]
    change _ * (1 * (n - 1 - 2 * (i : ℕ) + sdim K p * ((if i < q then 1 else 0) - if q < i then 1 else 0))) = _
    simp only [dynkin, Sum.elim_inl]
    field_simp
  rw [Fintype.sum_sum_type]
  simp only [h]
  simp only [dynkin, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_dynkin_sq, sum_dynkin_side]
  field_simp
  ring

/-- The number `k` in the product `h₍₁₎h = k|0⟩` of the current of `x₀` with itself. -/
private theorem sum_dynkin_hatForm [CharZero K] :
    ∑ r, dynkin K r * ∑ s, dynkin K s * hatForm p q Ψ (r, r) (s, s) =
      Ψ * (n * (n ^ 2 - 1) / 12) - sdim K p * ((n - 1) / 2 - (q : ℕ)) ^ 2 := by
  have h : ∀ i j : Fin n, hatForm p q Ψ (.inl i, .inl i) (.inl j, .inl j) =
      if i = j then Ψ - (if i = q then sdim K p else 0) else 0 := fun i j => by
    rw [hatForm_diag p q (.inl j) (.inl i) (.inl i) (sub_self _)]
    change (if i = j then _ else _) = _
    by_cases h1 : i = j
    · subst h1
      have h2 : (strForm (rowParity (n := n) p) (.inl i, .inl i) (.inl i, .inl i) : K) = 1 := ite_eq_left ⟨rfl, rfl⟩
      have h3 : (strace (rowParity (n := n) p) (.inl i, .inl i) : K) = 1 := ite_eq_left rfl
      rw [h2, h3, ite_eq_left rfl, ite_eq_left rfl]
      change (Ψ - if i = q then _ else _) * 1 + 1 * 1 = _
      split_ifs <;> ring
    · rw [ite_eq_right h1, ite_eq_right h1]
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, dynkin, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero, h,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h2 : ∀ i : Fin n, (((n : K) - 1) / 2 - (i : ℕ)) * ((((n : K) - 1) / 2 - (i : ℕ)) *
      (Ψ - if i = q then sdim K p else 0)) = Ψ * (((n : K) - 1) / 2 - (i : ℕ)) ^ 2 -
        if i = q then sdim K p * (((n : K) - 1) / 2 - (i : ℕ)) ^ 2 else 0 := fun i => by split_ifs <;> ring
  rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_dynkin_sq, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ _)]

/-- **The Drinfeld–Sokolov complex has the conformal vector** `hookStress p q Ψ` for `Ψ ≠ 0`. -/
private theorem exists_virasoro (h0 : Ψ ≠ 0) : ∃ v : VirasoroElement K (HookComplex p q Ψ),
    v.omega = hookStress p q Ψ ∧ v.centralCharge = sdim K p ^ 2 + sdim K p * (3 * n ^ 2 - 1) + 2 * n ^ 3 - n -
      Ψ * (n * (n ^ 2 - 1)) - (n + sdim K p) * ((n + sdim K p) ^ 2 - 1) / Ψ := by
  have : CharZero K := algebraRat.charZero K
  let u := tensorVirasoro (glVirasoro (rowParity (n := n) p) h0) (posGhostVirasoro (K := K) p q)
  have hu : u.omega = tensorInlHom (𝕜 := K) (glStress (rowParity (n := n) p) Ψ) + (hookGhosts p q Ψ).Ω := by
    rw [hookGhosts_Ω]; rfl
  obtain ⟨v, h1, h2⟩ := exists_shifted u (gradingCurrent_even p q) (A := ∑ r, dynkin K r * posStr K p q (r, r))
    (hu ▸ gradingCurrent_unshifted p q h0) (gradingCurrent_self p q)
  refine ⟨v, h1.trans (congrArg (· + _) hu), h2.trans ?_⟩
  have hd : sdim K (rowParity (n := n) p) = n + sdim K p := by
    rw [sdim, Fintype.sum_sum_type]
    refine congrArg (· + sdim K p) ((Finset.sum_congr rfl fun i _ => ?_).trans (by simp : ∑ _ : Fin n, (1 : K) = n))
    rfl
  have hc : u.centralCharge = (n + sdim K p) ^ 2 - (n + sdim K p) * ((n + sdim K p) ^ 2 - 1) / Ψ +
      -2 * (n * (n - 1) / 2 + (n - 1) * sdim K p) := by
    rw [← sum_posLie_s p q, ← hd]; rfl
  rw [hc, sum_dynkin_posStr, sum_dynkin_hatForm]
  field_simp
  ring

variable (h0 : Ψ ≠ 0)

/-- **The conformal vector of the Drinfeld–Sokolov complex** for `Ψ ≠ 0`. With `d = M - L` the central charge is
`d² + d(3n² - 1) + 2n³ - n - Ψ n(n² - 1) - (n + d)((n + d)² - 1)/Ψ`. -/
def hookVirasoro : VirasoroElement K (HookComplex p q Ψ) where
  omega := hookStress p q Ψ
  centralCharge := sdim K p ^ 2 + sdim K p * (3 * n ^ 2 - 1) + 2 * n ^ 3 - n - Ψ * (n * (n ^ 2 - 1)) -
    (n + sdim K p) * ((n + sdim K p) ^ 2 - 1) / Ψ
  omega_even := by obtain ⟨v, h, -⟩ := exists_virasoro p q h0; rw [← h]; exact v.omega_even
  L_neg_one_eq_T := by obtain ⟨v, h, -⟩ := exists_virasoro p q h0; rw [← h]; exact v.L_neg_one_eq_T
  omega_zero := by obtain ⟨v, h, -⟩ := exists_virasoro p q h0; rw [← h]; exact v.omega_zero
  omega_one := by obtain ⟨v, h, -⟩ := exists_virasoro p q h0; rw [← h]; exact v.omega_one
  omega_two := by obtain ⟨v, h, -⟩ := exists_virasoro p q h0; rw [← h]; exact v.omega_two
  omega_three := by obtain ⟨v, h, h'⟩ := exists_virasoro p q h0; rw [← h, ← h']; exact v.omega_three
  omega_ge_four := by obtain ⟨v, h, -⟩ := exists_virasoro p q h0; rw [← h]; exact v.omega_ge_four

/-! ### The conformal vector of the reduction -/

include h0 in
/-- The conformal vector of the complex is a cocycle of the ghost number zero. -/
theorem hookStress_mem : hookStress p q Ψ ∈ ((hookMatter p q Ψ).cocycleSubalgebra ∅).carrier :=
  (hookMatter p q Ψ).mem_cocycles.mpr ⟨(hookMatter p q Ψ).mem_Rel.mpr fun _ h => absurd h (Set.notMem_empty _),
    by rw [num_hookStress, Int.cast_zero, zero_smul], Q_hookStress p q h0⟩

/-- **The conformal vector of the Drinfeld–Sokolov reduction**: the class of `hookStress p q Ψ`. -/
def reductionStress : HookReduction p q Ψ :=
  (hookMatter p q Ψ).cohomologyClass ∅ ⟨hookStress p q Ψ, hookStress_mem p q h0⟩

/-- **The Drinfeld–Sokolov reduction has the conformal vector** `[ω]`, with the central charge of `ω`. The cocycles form
a vertex subalgebra of the complex that contains `ω`, and the reduction is a quotient of this subalgebra. -/
def reductionVirasoro : VirasoroElement K (HookReduction p q Ψ) :=
  virasoroOfSurjective ((hookMatter p q Ψ).cohomologyClass_surjective ∅)
    (virasoroOfInjective (f := ((hookMatter p q Ψ).cocycleSubalgebra ∅).valHom) Subtype.val_injective
      (hookVirasoro p q h0) (ω := ⟨hookStress p q Ψ, hookStress_mem p q h0⟩) rfl)

/-- The conformal vector of `reductionVirasoro` is the class `[ω]`. -/
theorem reductionVirasoro_omega : (reductionVirasoro p q h0).omega = reductionStress p q h0 := rfl

/-- **The currents of `𝔤𝔩(M|L)` in the reduction are primary fields of the weight one.** -/
theorem reductionCurr_reductionStress (x : I × I) (m : ℕ) :
    prod (𝕜 := K) (m : ℤ) (reductionCurr p q Ψ x) (reductionStress p q h0) =
      if m = 1 then reductionCurr p q Ψ x else 0 := by
  let c := (hookMatter p q Ψ).cohomologyClass ∅
  let y : ((hookMatter p q Ψ).cocycleSubalgebra ∅).carrier :=
    ⟨toComplex p q Ψ (innerCurr p q Ψ x), toComplex_mem_cocycles (innerCurr_mem p q Ψ x)⟩
  have h := inner_hookStress p q h0 x.1 x.2 m
  rw [show hat p q Ψ (.inr x.1, .inr x.2) = toComplex p q Ψ (innerCurr p q Ψ x) by
    rw [show innerCurr p q Ψ x = _ from neg_eq_gen p q Ψ (z := (.inr x.1, .inr x.2)) (sub_self _).le, toComplex,
      HasOPE.lift_gen]] at h
  change prod (𝕜 := K) (m : ℤ) (c y) (c ⟨hookStress p q Ψ, hookStress_mem p q h0⟩) = if m = 1 then c y else 0
  rw [← c.map_prod]
  split_ifs with hm
  · exact congrArg c (Subtype.ext (h.trans (ite_eq_left hm)))
  · exact (congrArg c (Subtype.ext (h.trans (ite_eq_right hm)))).trans (map_zero c)

/-- **The central charge of the commutant of `𝔤𝔩(M|L)` in the reduction**, that is the difference of the central charges
of the reduction and of `V^{Ψ-1}(𝔤𝔩(M|L))`, is the central charge of `W_{1+∞}` for the parameters `ε₁ = 1`, `ε₂ = -Ψ`
and the level `hookLevel p n Ψ`, for `Ψ ≠ 0, 1`. -/
theorem reductionVirasoro_centralCharge_sub (h1 : Ψ ≠ 1) : (reductionVirasoro p q h0).centralCharge -
    (glVirasoro p (sub_ne_zero.mpr h1)).centralCharge = centralCharge 1 (-Ψ) (hookLevel p n Ψ) := by
  have h2 := sub_ne_zero.mpr h1
  change sdim K p ^ 2 + sdim K p * (3 * n ^ 2 - 1) + 2 * n ^ 3 - n - Ψ * (n * (n ^ 2 - 1)) -
    (n + sdim K p) * ((n + sdim K p) ^ 2 - 1) / Ψ - (sdim K p ^ 2 - sdim K p * (sdim K p ^ 2 - 1) / (Ψ - 1)) = _
  unfold hookLevel W1Infinity.centralCharge sigma₂ sigma₃ eps₃
  field_simp
  ring

end W1Infinity.BRST.Hook
