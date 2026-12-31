module

public import VertexAlgebraTools.Correlators.Definition
public import VertexAlgebraTools.Series.InverseDifferences

import Mathlib.Tactic.Ring

/-!
# The insertion of a normally ordered product into a correlator

Let `ω` be a linear functional on a vertex superalgebra `V`, and let `X ∈ V` be a field such that `ω` vanishes on the
images of the creation modes `X₍₋₁₋ₘ₎`, `m ≥ 0` (`KillsCreation`). In a grading of CFT type this holds for the vacuum
functional and every `X` of positive weight. Then the contour integral that defines the normally ordered product
`X₍₋₁₎y` at the point `xᵢ` can be moved to the other points. If there are no odd vectors (`cor_insert`),

`⟨⋯ (X₍₋₁₎y)(xᵢ) ⋯⟩ = ∑_{j ≠ i} ∑_q (xᵢ - xⱼ)^(-q-1) ⟨⋯ y(xᵢ) ⋯ (X₍q₎bⱼ)(xⱼ) ⋯⟩ + ∑_q xᵢ^(-q-1) ⟨⋯ y(xᵢ) ⋯ X₍q₎v⟩`.

Here `v` is the vector at the origin. For the vacuum the last sum vanishes (`cor_insert_vac`). The identity holds in the
ring `Ser R n` of series in the region `|x₀| < |x₁| < ⋯`, over every commutative `ℚ`-algebra `R`.

If `ω` vanishes on the image of the zero mode `X₍₀₎`, the sum of the correlators with `X₍₀₎` acting at one point
vanishes (`cor_zero_mode`).

**Even and odd fields.** Let `X`, `y` and `bₖ` have the parities `r`, `s` and `πₖ`. The same identities hold with one
rule for the signs: a correlator with a mode of `X` at the point `xⱼ` is multiplied by the sign for passing this mode
from the left to the point `xⱼ`, which is `σⱼ(π) = ∏_{k > j} (-1)^{r πₖ}` (`passSign R r π j`). So

* `σᵢ(π) ⟨⋯ (X₍₋₁₎y)(xᵢ) ⋯⟩ = ∑_{j ≠ i} ∑_q (xᵢ - xⱼ)^(-q-1) σⱼ(π') ⟨⋯ y(xᵢ) ⋯ (X₍q₎bⱼ)(xⱼ) ⋯⟩` for vacuum correlators,
  where `π'` is `π` with the parity `s` of `y` at the point `xᵢ` (`cor_insert_vac_of_homogeneous`, and
  `cor_insert_of_homogeneous` for any vector at the origin);
* `∑ᵢ σᵢ(π) ⟨⋯ (X₍₀₎bᵢ)(xᵢ) ⋯⟩ = 0` (`cor_zero_mode_of_homogeneous`).

The correlator as a function of the field at one point is `correlatorAt`, and with the sign it is `superCorrelatorAt`.

The proofs move the modes of `X` past the other fields one after the other, by induction on the number of points.

*Source.* For a quasi-primary field `X` and `y = |0⟩` the identity `cor_insert_vac` is Theorem 3.1 of M. P. Tuite and
M. Welby, *General genus Zhu recursion for vertex operator algebras*, arXiv:1911.06596, with `f_ℓ = 0` there.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra Ser
open Function (update)
open Finset (range)

universe u v

variable {R : Type u} [CommRing R] {n : ℕ} [Algebra ℚ R] {V : Type v} [AddCommGroup V] [Module R V]
  [VertexSuperAlgebra R V] {ω : V →ₗ[R] R}

/-- `P n a b` is the product `a₍ₙ₎b`. -/
local notation "P" => prod (𝕜 := R) (V := V)

/-! ### The insertion identity -/

/-- A sum over pairs of natural numbers, ordered by their sum. -/
theorem sum_antidiagonal_range {M : Type*} [AddCommMonoid M] {G : ℕ → ℕ → M} {K L N : ℕ}
    (hK : ∀ k l, K ≤ k → G k l = 0) (hL : ∀ k l, L ≤ l → G k l = 0) (hN : K + L ≤ N) :
    ∑ q ∈ range N, ∑ k ∈ range (q + 1), G k (q - k) = ∑ k ∈ range K, ∑ l ∈ range L, G k l := by
  simp only [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k l => G k l)]
  rw [Finset.sum_sigma', ← Finset.sum_product']
  refine Finset.sum_bij_ne_zero (fun p _ _ => p.2) (fun p _ h => ?_) (fun p hp _ p' hp' _ h => ?_) (fun p hp _ => ?_)
    fun p _ _ => rfl
  · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨not_le.mp fun h' => h (hK _ _ h'), not_le.mp fun h' => h (hL _ _ h')⟩
  · rw [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hp hp'
    obtain ⟨q, p⟩ := p
    obtain ⟨q', p'⟩ := p'
    simp only at h hp hp'
    subst h
    obtain rfl : q = q' := hp.2.symm.trans hp'.2
    rfl
  · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    exact ⟨⟨p.1 + p.2, p⟩, by
      rw [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_range]
      exact ⟨by change p.1 + p.2 < N; omega, rfl⟩, by assumption, rfl⟩

/-- **The insertion identity for even and odd fields.** Let `X` and `y` have the parities `r` and `s`, and let the
fields `b j`, `j ≠ i`, have the parities `π j`. The modes `X₍q₎` with `q ≥ Q` annihilate these fields, and those with
`q ≥ Q'` annihilate the vector `v` at the origin. Every correlator is multiplied by the sign for passing the mode of `X`
from the left to the point at which it acts, or to the origin. For `j = i` the factor `dInv i j` is zero. -/
theorem cor_insert_of_homogeneous {X : V} (hX : KillsCreation ω X) {r : Parity} (hr : proj (𝕜 := R) r X = X) {y : V}
    {s : Parity} (hs : proj (𝕜 := R) s y = y) {Q : ℕ} : ∀ {n : ℕ} (b : Fin n → V) (π : Fin n → Parity) (i : Fin n)
    (_ : ∀ j ≠ i, proj (𝕜 := R) (π j) (b j) = b j) (_ : ∀ j ≠ i, ∀ q : ℕ, Q ≤ q → P q X (b j) = 0) (v : V) {Q' : ℕ}
    (_ : ∀ q : ℕ, Q' ≤ q → P q X v = 0),
    const R n (passSign R r π i) * cor ω (update b i (P (-1) X y)) v =
      ∑ j, ∑ q ∈ range Q, dInv i j ^ (q + 1) *
          (const R n (passSign R r (update π i s) j) * cor ω (update (update b i y) j (P q X (b j))) v) +
        ∑ q ∈ range Q', xinv i ^ (q + 1) *
          (const R n (Parity.koszulSign R r (∑ k, update π i s k)) * cor ω (update b i y) (P q X v))
  | 0, _, _, i, _, _, _, _, _ => i.elim0
  | n + 1, b, π, i, hπ, hQ, v, Q', hv => ext_head fun e => by
    rw [head_add, head_sum, const_succ, head_lift_mul, head_cor]
    simp only [head_sum]
    induction i using Fin.cases with
    | zero =>
      -- the product acts first: `X₍₋₁₎y` is expanded in the modes of `X` and `y`
      obtain ⟨M, hM⟩ := truncation (𝕜 := R) y v
      let L : ℕ := max Q' (e + 1 + M).toNat
      have hy : ∀ l : ℕ, L ≤ l → P (-1 - (e - l)) y v = 0 := fun l hl => hM _ (by
        have := le_trans (le_max_right _ _) hl
        omega)
      have h1 : P (-1 - e) (P (-1) X y) v = ∑ l ∈ range L, P (-1 - (l : ℤ)) X (P (-1 - (e - l)) y v) +
          ∑ l ∈ range L, Parity.koszulSign R r s • P (-1 - (e + (l + 1 : ℕ))) y (P l X v) := by
        rw [borcherds_normal_order v (-1 - e) hr hs, finiteSum_eq_sum_range (N := L), ← Finset.sum_add_distrib]
        · refine Finset.sum_congr rfl fun l _ => ?_
          rw [show -1 - e + (l : ℤ) = -1 - (e - l) by ring,
            show -1 - e - 1 - (l : ℤ) = -1 - (e + (l + 1 : ℕ)) by push_cast; ring]
        · intro l hl
          rw [show -1 - e + (l : ℤ) = -1 - (e - l) by ring, hy l hl, map_zero, hv l ((le_max_left _ _).trans hl),
            map_zero, smul_zero, add_zero]
      rw [Function.update_self, Fin.tail_update_zero, h1, map_add, mul_add, cor_sum, cor_sum, Finset.mul_sum,
        Finset.mul_sum]
      congr 1
      · -- the creation modes of `X` move to the other points
        rw [Fin.sum_univ_succ, Finset.sum_eq_zero (s := range Q) fun q _ => by
          rw [dInv_self, pow_succ, mul_zero, zero_mul, head_zero], zero_add, passSign_zero_eq_sum]
        simp only [cor_creation_mode_of_homogeneous hX hr (Fin.tail b) (Fin.tail π) (fun j => hπ _ (Fin.succ_ne_zero j))
          (fun j => hQ _ (Fin.succ_ne_zero j))]
        rw [Finset.sum_neg_distrib, Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        have h2 (l : ℤ) : head (const R (n + 1) (passSign R r (update π 0 s) j.succ) *
            cor ω (update (update b 0 y) j.succ (P q X (b j.succ))) v) l = const R n (passSign R r (Fin.tail π) j) *
              cor ω (update (Fin.tail b) j (P q X (b j.succ))) (P (-1 - l) y v) := by
          rw [const_succ, head_lift_mul, passSign_succ, head_cor, Fin.tail_update_succ, Fin.tail_update_zero,
            Fin.tail_update_zero, Function.update_of_ne (Fin.succ_ne_zero j).symm, Function.update_self]
        rw [head_dInv_zero_pow_mul j q _ e fun l hl => by rw [h2, hy l hl, map_zero, mul_zero],
          ← Finset.sum_neg_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [h2, show q + 1 + l = l + 1 + q by omega, show q + l = l + q by omega]
        push_cast
        change _ = (-1) ^ (q + 1) * (_ * _ * (_ * cor ω (update (Fin.tail b) j (P q X (Fin.tail b j))) _))
        rw [pow_succ]
        ring
      · refine (Finset.sum_subset (Finset.range_subset_range.mpr (le_max_left _ _)) fun l _ hl => ?_).symm.trans
          (Finset.sum_congr rfl fun l _ => ?_)
        · rw [hv l (not_lt.mp fun h => hl (Finset.mem_range.mpr h)), map_zero, smul_zero, map_zero, mul_zero]
        · rw [head_xinv_zero_pow_mul, const_succ, head_lift_mul, koszulSign_sum_succ, Function.update_self,
            passSign_update_of_le _ _ le_rfl, head_cor, Function.update_self, Fin.tail_update_zero, cor_smul, map_mul]
          ring
    | succ i =>
      -- the field at `x₀` acts first: the modes of `X` move past it
      let c : Fin n → V := update (Fin.tail b) i y
      let σ : Ser R n := const R n (passSign R r (update π i.succ s) 0)
      have hπ0 := hπ 0 (Fin.succ_ne_zero i).symm
      have hQ0 := hQ 0 (Fin.succ_ne_zero i).symm
      obtain ⟨L, hL⟩ : ∃ L : ℕ, ∀ k l : ℕ, L ≤ l → P (-1 - (e - l)) (P k X (b 0)) v = 0 := by
        choose M hM using fun k : ℕ => truncation (𝕜 := R) (P k X (b 0)) v
        refine ⟨(range Q).sup fun k => (e + 1 + M k).toNat, fun k l hl => ?_⟩
        by_cases hk : k < Q
        · have := (Finset.le_sup (f := fun k => (e + 1 + M k).toNat) (Finset.mem_range.mpr hk)).trans hl
          exact hM k _ (by omega)
        · rw [hQ0 k (not_lt.mp hk), map_zero, LinearMap.zero_apply]
      have hcomm (q : ℕ) : P q X (P (-1 - e) (b 0) v) = Parity.koszulSign R r (π 0) • P (-1 - e) (b 0) (P q X v) +
          ∑ k ∈ range (q + 1), (((q.choose k : ℕ) : ℤ) : R) • P (-1 - (e - (q - k : ℕ))) (P k X (b 0)) v := by
        have h := borcherds_comm (𝕜 := R) v q (-1 - e) hr hπ0
        rw [finiteSum_eq_sum_range (N := q + 1) fun k hk => by
          rw [Int.cast_natCast, genChoose_natCast, Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, zero_smul],
          sub_eq_iff_eq_add'] at h
        refine h.trans (congrArg _ (Finset.sum_congr rfl fun k hk => ?_))
        have hk' : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [Int.cast_natCast, genChoose_natCast, Int.cast_natCast,
          show (q : ℤ) + (-1 - e) - k = -1 - (e - (q - k : ℕ)) by push_cast [Nat.cast_sub hk']; ring]
      let N : ℕ := max (Q + L) Q'
      have hv' : ∀ q : ℕ, N ≤ q → P q X (P (-1 - e) (b 0) v) = 0 := fun q hq => by
        rw [hcomm, hv q ((le_max_right _ _).trans hq), map_zero, smul_zero, zero_add]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk' : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hq' := (le_max_left _ _).trans hq
        by_cases hkQ : k < Q
        · rw [hL k (q - k) (by omega), smul_zero]
        · rw [hQ0 k (not_lt.mp hkQ), map_zero, LinearMap.zero_apply, smul_zero]
      rw [passSign_succ, Fin.tail_update_succ, Function.update_of_ne (Fin.succ_ne_zero i).symm,
        cor_insert_of_homogeneous hX hr hs (Fin.tail b) (Fin.tail π) i (fun j hj => hπ _ ((Fin.succ_injective n).ne hj))
          (fun j hj => hQ _ ((Fin.succ_injective n).ne hj)) _ hv', Fin.sum_univ_succ, add_right_comm, add_comm]
      congr 1
      · -- the terms with the field at `x₀` and with the vector at the origin
        have hσ : const R n (Parity.koszulSign R r (∑ k, update (Fin.tail π) i s k)) = σ := by
          rw [← Fin.tail_update_succ, ← passSign_zero_eq_sum]
        have h0 (k : ℕ) (l : ℤ) : head (const R (n + 1) (passSign R r (update π i.succ s) 0) *
            cor ω (update (update b i.succ y) 0 (P k X (b 0))) v) l = σ * cor ω c (P (-1 - l) (P k X (b 0)) v) := by
          rw [const_succ, head_lift_mul, head_cor, Fin.tail_update_zero, Fin.tail_update_succ, Function.update_self]
        let G (k l : ℕ) : Ser R n := ((k + l).choose k : Ser R n) * xinv i ^ (k + 1 + l) *
          (σ * cor ω c (P (-1 - (e - l)) (P k X (b 0)) v))
        have h1 : ∑ q ∈ range Q, head (dInv i.succ 0 ^ (q + 1) * (const R (n + 1) (passSign R r (update π i.succ s) 0) *
            cor ω (update (update b i.succ y) 0 (P q X (b 0))) v)) e =
              ∑ q ∈ range N, ∑ k ∈ range (q + 1), G k (q - k) := by
          rw [sum_antidiagonal_range (K := Q) (L := L) (fun k l hk => ?_) (fun k l hl => ?_) (le_max_left _ _)]
          · refine Finset.sum_congr rfl fun k _ => ?_
            rw [head_dInv_pow_mul i k _ e fun l hl => by rw [h0, hL k l hl, map_zero, mul_zero]]
            exact Finset.sum_congr rfl fun l _ => by rw [h0]
          · change _ * _ * (σ * cor ω c _) = 0
            rw [hQ0 k hk, map_zero, LinearMap.zero_apply, map_zero, mul_zero, mul_zero]
          · change _ * _ * (σ * cor ω c _) = 0
            rw [hL k l hl, map_zero, mul_zero, mul_zero]
        have h2 : ∑ q ∈ range Q', head (xinv i.succ ^ (q + 1) *
            (const R (n + 1) (Parity.koszulSign R r (∑ k, update π i.succ s k)) *
              cor ω (update b i.succ y) (P q X v))) e = ∑ q ∈ range N, xinv i ^ (q + 1) *
                (σ * cor ω c (Parity.koszulSign R r (π 0) • P (-1 - e) (b 0) (P q X v))) := by
          refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_)
            (Finset.sum_subset (Finset.range_subset_range.mpr (le_max_right _ _)) fun q _ hq => ?_)
          · rw [head_succ_pow_mul, const_succ, head_lift_mul, koszulSign_sum_succ, head_cor, Fin.tail_update_succ,
              Function.update_of_ne (Fin.succ_ne_zero i).symm, Function.update_of_ne (Fin.succ_ne_zero i).symm,
              cor_smul, map_mul]
            ring
          · rw [hv q (not_lt.mp fun h => hq (Finset.mem_range.mpr h)), map_zero, smul_zero, map_zero, mul_zero,
              mul_zero]
        rw [h1, h2, hσ, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [hcomm, map_add, cor_sum, mul_add, mul_add, add_comm, Finset.mul_sum, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        change _ = ((k + (q - k)).choose k : Ser R n) * xinv i ^ (k + 1 + (q - k)) * _
        rw [cor_int_smul, Int.cast_natCast, show k + (q - k) = q by omega, show k + 1 + (q - k) = q + 1 by omega]
        ring
      · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun q _ => ?_
        rw [dInv_succ_succ, ← map_pow, head_lift_mul, const_succ, head_lift_mul, passSign_succ, head_cor,
          Fin.tail_update_succ, Fin.tail_update_succ, Fin.tail_update_succ,
          Function.update_of_ne (Fin.succ_ne_zero j).symm, Function.update_of_ne (Fin.succ_ne_zero i).symm]
        rfl

/-- **The insertion identity** in an algebra without odd vectors. The modes `X₍q₎` with `q ≥ Q` annihilate the fields
`b j`, and those with `q ≥ Q'` annihilate the vector `v` at the origin. For `j = i` the factor `dInv i j` is zero. -/
theorem cor_insert [AllEven R V] {X : V} (hX : KillsCreation ω X) (y : V) {Q : ℕ} {n : ℕ} (b : Fin n → V)
    (hQ : ∀ j, ∀ q : ℕ, Q ≤ q → P q X (b j) = 0) (i : Fin n) (v : V) {Q' : ℕ} (hv : ∀ q : ℕ, Q' ≤ q → P q X v = 0) :
    cor ω (update b i (P (-1) X y)) v =
      ∑ j, ∑ q ∈ range Q, dInv i j ^ (q + 1) * cor ω (update (update b i y) j (P q X (b j))) v +
        ∑ q ∈ range Q', xinv i ^ (q + 1) * cor ω (update b i y) (P q X v) := by
  simpa only [Parity.koszulSign_even_left, passSign_even_left, map_one, one_mul] using
    cor_insert_of_homogeneous hX (AllEven.proj_even_eq X) (AllEven.proj_even_eq y) b (fun _ => .even) i
      (fun _ _ => AllEven.proj_even_eq _) (fun j _ => hQ j) v hv

/-- **The insertion identity for vacuum correlators of even and odd fields.** Here `X` and `y` have the parities `r` and
`s`, and the fields `b j`, `j ≠ i`, have the parities `π j`. -/
theorem cor_insert_vac_of_homogeneous {X : V} (hX : KillsCreation ω X) {r : Parity} (hr : proj (𝕜 := R) r X = X) {y : V}
    {s : Parity} (hs : proj (𝕜 := R) s y = y) {Q : ℕ} (b : Fin n → V) (π : Fin n → Parity) (i : Fin n)
    (hπ : ∀ j ≠ i, proj (𝕜 := R) (π j) (b j) = b j) (hQ : ∀ j ≠ i, ∀ q : ℕ, Q ≤ q → P q X (b j) = 0) :
    const R n (passSign R r π i) * cor ω (update b i (P (-1) X y)) (vac (𝕜 := R)) =
      ∑ j, ∑ q ∈ range Q, dInv i j ^ (q + 1) * (const R n (passSign R r (update π i s) j) *
        cor ω (update (update b i y) j (P q X (b j))) (vac (𝕜 := R))) := by
  rw [cor_insert_of_homogeneous hX hr hs b π i hπ hQ (vac (𝕜 := R)) (Q' := 0) fun q _ =>
    prod_vac_nonneg _ _ (Int.natCast_nonneg q), Finset.sum_range_zero, add_zero]

/-- **The insertion identity for vacuum correlators** in an algebra without odd vectors. -/
theorem cor_insert_vac [AllEven R V] {X : V} (hX : KillsCreation ω X) (y : V) {Q : ℕ} (b : Fin n → V)
    (hQ : ∀ j, ∀ q : ℕ, Q ≤ q → P q X (b j) = 0) (i : Fin n) :
    cor ω (update b i (P (-1) X y)) (vac (𝕜 := R)) = ∑ j, ∑ q ∈ range Q,
      dInv i j ^ (q + 1) * cor ω (update (update b i y) j (P q X (b j))) (vac (𝕜 := R)) := by
  rw [cor_insert hX y b hQ i (vac (𝕜 := R)) (Q' := 0) fun q _ => prod_vac_nonneg _ _ (Int.natCast_nonneg q),
    Finset.sum_range_zero, add_zero]

/-! ### Zero modes -/

/-- The zero mode of an even or odd vector `X` acts on products of even and odd fields as a derivation, with the signs
for passing it from the left to the fields and to the vector at the origin. -/
theorem cor_comp_zero_mode_of_homogeneous {X : V} {r : Parity} (hr : proj (𝕜 := R) r X = X) : ∀ {n : ℕ} (b : Fin n → V)
    (π : Fin n → Parity) (_ : ∀ j, proj (𝕜 := R) (π j) (b j) = b j) (v : V), cor (ω ∘ₗ P 0 X) b v =
      ∑ i, const R n (passSign R r π i) * cor ω (update b i (P 0 X (b i))) v +
        const R n (Parity.koszulSign R r (∑ i, π i)) * cor ω b (P 0 X v)
  | 0, _, _, _, _ => by
    rw [Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_empty, zero_add, Parity.zero_eq_even,
      Parity.koszulSign_even_right, map_one, one_mul]
    rfl
  | n + 1, b, π, hπ, v => ext_head fun e => by
    rw [head_cor, cor_comp_zero_mode_of_homogeneous hr (Fin.tail b) (Fin.tail π) fun j => hπ j.succ,
      prod_zero_deriv _ _ hr (hπ 0), map_add, mul_add, head_add, const_succ, head_lift_mul, head_cor, head_sum,
      Fin.sum_univ_succ, const_succ, head_lift_mul, head_cor, Function.update_self, Fin.tail_update_zero,
      koszulSign_sum_succ, passSign_zero_eq_sum, cor_smul, map_mul, ← add_assoc]
    congr 1
    · rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [const_succ, head_lift_mul, passSign_succ, head_cor, Fin.tail_update_succ,
        Function.update_of_ne (Fin.succ_ne_zero j).symm]
      rfl
    · ring

/-- The zero mode of `X` acts as a derivation on products of fields, in an algebra without odd vectors. -/
theorem cor_zero_mode_aux [AllEven R V] (X : V) {n : ℕ} (b : Fin n → V) (v : V) :
    cor (ω ∘ₗ P 0 X) b v = ∑ i, cor ω (update b i (P 0 X (b i))) v + cor ω b (P 0 X v) := by
  simpa only [Parity.koszulSign_even_left, passSign_even_left, map_one, one_mul] using
    cor_comp_zero_mode_of_homogeneous (ω := ω) (AllEven.proj_even_eq (R := R) X) b (fun _ => .even)
      (fun _ => AllEven.proj_even_eq _) v

/-- **Invariance under a zero mode, for even and odd fields.** If `ω` vanishes on the image of the zero mode of `X`, the
sum over the points of the vacuum correlators with `X₍₀₎` acting at one point is zero. Every correlator is multiplied by
the sign for passing `X₍₀₎` from the left to this point. -/
theorem cor_zero_mode_of_homogeneous {X : V} (hX : ∀ v, ω (P 0 X v) = 0) {r : Parity} (hr : proj (𝕜 := R) r X = X)
    (b : Fin n → V) (π : Fin n → Parity) (hπ : ∀ j, proj (𝕜 := R) (π j) (b j) = b j) :
    ∑ i, const R n (passSign R r π i) * cor ω (update b i (P 0 X (b i))) (vac (𝕜 := R)) = 0 := by
  have h := cor_comp_zero_mode_of_homogeneous (ω := ω) hr b π hπ (vac (𝕜 := R))
  have h0 : ω ∘ₗ P 0 X = (0 : R) • ω := LinearMap.ext fun v => (hX v).trans (zero_smul R _).symm
  rw [h0, cor_smul_left, map_zero, zero_mul, prod_vac_nonneg _ _ le_rfl, map_zero, mul_zero, add_zero] at h
  exact h.symm

/-- **Invariance under a zero mode.** If `ω` vanishes on the image of the zero mode of `X`, the sum over the points of
the vacuum correlators with `X₍₀₎` acting at one point is zero, in an algebra without odd vectors. -/
theorem cor_zero_mode [AllEven R V] {X : V} (hX : ∀ v, ω (P 0 X v) = 0) (b : Fin n → V) :
    ∑ i, cor ω (update b i (P 0 X (b i))) (vac (𝕜 := R)) = 0 := by
  simpa only [passSign_even_left, map_one, one_mul] using
    cor_zero_mode_of_homogeneous hX (AllEven.proj_even_eq X) b (fun _ => .even) fun _ => AllEven.proj_even_eq _

section

/-! ### The correlator as a function of the field at one point -/

/-- The vacuum correlator as a function of the field at `xᵢ`. -/
def correlatorAt (ω : V →ₗ[R] R) (B : Fin n → V) (i : Fin n) : V →+ Ser R n where
  toFun y := cor ω (update B i y) (vac (𝕜 := R))
  map_zero' := cor_eq_zero ω _ i (Function.update_self _ _ _) _
  map_add' y z := cor_update_add ω B i y z _

/-- The correlator with the field `y` at `xᵢ`. -/
theorem correlatorAt_apply (B : Fin n → V) (i : Fin n) (y : V) :
    correlatorAt ω B i y = cor ω (update B i y) (vac (𝕜 := R)) := rfl

/-- The correlator is linear in the field at `xᵢ`. -/
theorem correlatorAt_smul (B : Fin n → V) (i : Fin n) (r : R) (y : V) :
    correlatorAt ω B i (r • y) = const R n r * correlatorAt ω B i y :=
  cor_update_smul ω B i r y _

/-- A derivative of the field at `xᵢ` is a derivative of the correlator. -/
theorem correlatorAt_T (B : Fin n → V) (i : Fin n) (y : V) :
    correlatorAt ω B i (T (𝕜 := R) y) = D i (correlatorAt ω B i y) :=
  cor_T ω B i y _

/-- **The vacuum correlator with the field `y` at `xᵢ`, multiplied by the sign for passing an operator of the parity `r`
from the left to the point `xᵢ`**, as a function of `y`. Here `y` is the result of such an operator that acts on the
field at `xᵢ`, and the fields have the parities `πₖ`. With this function the identities for even and odd fields have the
form of those for `correlatorAt`, for example `∑ᵢ superCorrelatorAt ω r π B i (X₍₀₎Bᵢ) = 0`. -/
def superCorrelatorAt (ω : V →ₗ[R] R) (r : Parity) (π : Fin n → Parity) (B : Fin n → V) (i : Fin n) : V →+ Ser R n :=
  (AddMonoidHom.mulLeft (const R n (passSign R r π i))).comp (correlatorAt ω B i)

variable (r : Parity) (π : Fin n → Parity) (B : Fin n → V) (i : Fin n)

/-- The correlator with the field `y` at `xᵢ`, multiplied by the sign. -/
theorem superCorrelatorAt_apply (y : V) : superCorrelatorAt ω r π B i y =
    const R n (passSign R r π i) * cor ω (update B i y) (vac (𝕜 := R)) := rfl

/-- For an even operator there is no sign. -/
@[simp] theorem superCorrelatorAt_even : superCorrelatorAt ω .even π B i = correlatorAt ω B i :=
  AddMonoidHom.ext fun y => by rw [superCorrelatorAt_apply, passSign_even_left, map_one, one_mul, correlatorAt_apply]

/-- The sign for an operator of the parity `r + r'` is the product of the signs for the two parities. -/
theorem superCorrelatorAt_add_parity (r' : Parity) (y : V) :
    superCorrelatorAt ω (r + r') π B i y = const R n (passSign R r π i) * superCorrelatorAt ω r' π B i y := by
  rw [superCorrelatorAt_apply, superCorrelatorAt_apply, passSign_add_left, map_mul, mul_assoc]

/-- The signed correlator is linear in the field at `xᵢ`. -/
theorem superCorrelatorAt_smul (c : R) (y : V) : superCorrelatorAt ω r π B i (c • y) = const R n c *
    superCorrelatorAt ω r π B i y := by
  rw [superCorrelatorAt_apply, superCorrelatorAt_apply, cor_update_smul, mul_left_comm]

/-- A derivative of the field at `xᵢ` is a derivative of the signed correlator. -/
theorem superCorrelatorAt_T (y : V) :
    superCorrelatorAt ω r π B i (T (𝕜 := R) y) = D i (superCorrelatorAt ω r π B i y) := by
  rw [superCorrelatorAt_apply, superCorrelatorAt_apply, cor_T, D_const_mul]

end

end VertexAlgebraTools
