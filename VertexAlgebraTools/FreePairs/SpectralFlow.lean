module

public import VertexAlgebraTools.Modules.SpectralFlow

import Mathlib.Algebra.CharP.Algebra

/-!
# Spectral flows of free fermions

Let `x_a`, `y_a` be free pairs with `x_a(z)y_b(w) ~ δ_ab/(z-w)`, and let `k_a` be integers. The spectral flow with the
charge `k_a` for `x_a` and `-k_a` for `y_a` (`pairFlow`) replaces the modes `x_a₍ₙ₎` by `x_a₍ₙ₊ₖ₎` and the modes
`y_a₍ₙ₎` by `y_a₍ₙ₋ₖ₎`, where `k = k_a`. For finitely many fermions the vacuum module is isomorphic to its flow.

* `exists_pairFlowEquiv`: **the flow of the fermions.** If there are finitely many pairs, and all `x_a`, `y_a` are odd,
  then for all integers `k_a` there is a bijective linear map `θ` on the algebra of the pairs with
  `θ(x_a₍ₙ₎v) = x_a₍ₙ₊ₖ₎θ(v)` and `θ(y_a₍ₙ₎v) = y_a₍ₙ₋ₖ₎θ(v)`, where `k = k_a`.

*Proof.* The compositions and the inverses of such maps are maps of the same kind. So the sequences `(k_a)` for which
`θ` exists form a group, and it is enough to consider the case in which one of the numbers `k_a` is one and the others
are zero. Let `x`, `y` be the pair with this index. The operators `x₍ₙ₊₁₎`, `y₍ₙ₋₁₎`, `n ≥ 0`, annihilate the vector
`y₍₋₁₎|0⟩`, because `y₍₋₁₎y₍₋₁₎ = 0` for an odd field, and the nonnegative modes of the other pairs annihilate it as
well. So the universal property of the vacuum module (`VertexSuperModule.exists_vacuumMap`) gives a map `θ` with
`θ|0⟩ = y₍₋₁₎|0⟩`. In the same way there is a map `θ'` for the opposite flow with `θ'|0⟩ = x₍₋₁₎|0⟩`. The compositions
`θθ'` and `θ'θ` commute with all modes and preserve the vacuum, because `x₍₀₎y₍₋₁₎|0⟩ = |0⟩` and `y₍₀₎x₍₋₁₎|0⟩ = |0⟩`.
So they are the identity.

If all charges are equal to `k ≥ 0`, then `θ|0⟩` is, up to a factor, the product of the creation operators `y_a₍₋ᵢ₎`,
`i = 1, …, k`, for all `a`, applied to the vacuum. For symplectic bosons there is no such map for `k > 0`: the vector
`θ|0⟩` would be annihilated by the creation operator `y_a₍₋₁₎`, which is injective.

*Source.* For charge one the isomorphism is, up to signs, the operator `Q_i` in equation (2.1.12) of Kac and van de
Leur, arXiv:hep-th/9308137.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra LinearOPE

/-! ### The flows of the free pairs -/

variable {I : Type*} [DecidableEq I]

/-- **The flows of the free pairs**: for integers `k_a` the field `x_a` has the charge `k_a`, and the field `y_a` has
the charge `-k_a`. All constants are zero. -/
def pairFlow {R : Type*} [CommRing R] (p : I → Parity) (k : I → ℤ) : (pairOPE R p).SpectralFlow where
  charge := Sum.elim k fun a => -k a
  const _ := 0
  lin _ _ _ h := absurd h (Finset.notMem_empty _)
  simple a b h := by
    rcases a with i | i <;> rcases b with j | j
    · exact absurd rfl h
    · obtain rfl : i = j := by_contra fun hij => h (ite_eq_right hij)
      exact add_neg_cancel _
    · obtain rfl : i = j := by_contra fun hij => h (ite_eq_right hij)
      exact neg_add_cancel _
    · exact absurd rfl h
  double _ _ h := absurd rfl h
  const_charge _ _ := rfl
  const_par _ _ := rfl
  const_lin a b _ := by
    change Finsupp.linearCombination R _ 0 = _ * (0 : R)
    rw [map_zero, mul_zero]

/-! ### Fermions -/

section Fermions

variable {K : Type*} [Field K] [Algebra ℚ K] {p : I → Parity}

/-- The square of a mode `a₍ₘ₎` of an odd field of the free pairs vanishes. -/
private theorem op_op_self (a : I ⊕ I) (ha : (pairOPE K p).par a = Parity.odd) (m : ℤ) (v : FreePairs K p) :
    Voa.op (pairOPE K p) a m (Voa.op (pairOPE K p) a m v) = 0 := by
  have : CharZero K := algebraRat.charZero K
  have h := Voa.op_op (pairOPE K p) a a m m v
  have h1 : (pairOPE K p).const a a m m = 0 := by
    have h2 : (pairOPE K p).simple a a = 0 := by rcases a with i | i <;> rfl
    rw [const, h2]
    simp [pairOPE]
  rw [ha, h1, zero_smul, add_zero, show (pairOPE K p).lin a a = 0 from rfl, map_zero, add_zero,
    show Parity.koszulSign K Parity.odd Parity.odd = -1 from rfl, neg_one_smul] at h
  have h3 : (2 : K) • Voa.op (pairOPE K p) a m (Voa.op (pairOPE K p) a m v) = 0 := by
    rw [two_smul]
    nth_rw 1 [h]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp h3).resolve_left two_ne_zero

/-- The vector `y_i₍₋₁₎|0⟩` is annihilated by the nonnegative modes of the flow for which `x_i` has the charge one, and
`x_i₍₋₁₎|0⟩` by those of the opposite flow. -/
private theorem flow_kill (hp : ∀ a, p a = Parity.odd) (i : I) (s : Bool) (a : I ⊕ I) {m : ℤ} (hm : 0 ≤ m) :
    Voa.op (pairOPE K p) a (m + (pairFlow (R := K) p (if s then Pi.single i 1 else -Pi.single i 1)).charge a)
      (Voa.gen (pairOPE K p) (if s then .inr i else .inl i)) = 0 := by
  have hO := gen_hasOPE (pairOPE K p)
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hm
  by_cases hai : a = (if s then .inr i else .inl i)
  · -- the field of the vector itself: its charge is `-1`
    have hc : (pairFlow (R := K) p (if s then Pi.single i 1 else -Pi.single i 1)).charge a = -1 := by
      cases s <;> simp [hai, pairFlow]
    rw [hc, ← hai]
    rcases m with _ | m
    · exact op_op_self a (by cases s <;> simp [hai, pairOPE, hp]) _ _
    · rw [show ((m + 1 : ℕ) : ℤ) + -1 = m by omega, ← Voa.prod_gen]
      cases s
      · rw [hai]; exact pair_xx hO i i m
      · rw [hai]; exact pair_yy hO i i m
  · -- the other fields have nonnegative charges
    obtain ⟨c, hc, hc'⟩ : ∃ c : ℕ, (pairFlow (R := K) p (if s then Pi.single i 1 else -Pi.single i 1)).charge a = c ∧
        (a = (if s then .inl i else .inr i) → c ≠ 0) := by
      rcases a with j | j <;> cases s <;> by_cases hij : j = i <;>
        simp_all [pairFlow, Pi.single_apply]
      all_goals first | exact ⟨0, rfl⟩ | exact ⟨1, rfl, one_ne_zero⟩
    rw [hc, ← Nat.cast_add, ← Voa.prod_gen]
    rcases a with j | j <;> cases s
    · exact pair_xx hO j i _
    · refine (pair_xy hO j i _).trans (ite_eq_right fun h => ?_)
      exact hc' (by rw [h.2]; rfl) (by omega)
    · refine (pair_yx hO j i _).trans (ite_eq_right fun h => ?_)
      exact hc' (by rw [h.2]; rfl) (by omega)
    · exact pair_yy hO j i _

/-- **The flow of the fermions.** Let `x_a`, `y_a` be finitely many pairs of odd fields, and let `k_a` be integers.
There is a bijective linear map `θ` on the algebra of the pairs with `θ(x_a₍ₙ₎v) = x_a₍ₙ₊ₖ₎θ(v)` and
`θ(y_a₍ₙ₎v) = y_a₍ₙ₋ₖ₎θ(v)`, where `k = k_a`. So the vacuum module is isomorphic to its flow with the charges `k_a`. -/
theorem exists_pairFlowEquiv [Finite I] (hp : ∀ a, p a = Parity.odd) (k : I → ℤ) :
    ∃ θ : FreePairs K p ≃ₗ[K] FreePairs K p, ∀ a (n : ℤ) v, θ (Voa.op (pairOPE K p) a n v) =
      Voa.op (pairOPE K p) a (n + (pairFlow (R := K) p k).charge a) (θ v) := by
  -- the group of the sequences `k` for which the statement holds
  let H : AddSubgroup (I → ℤ) :=
    { carrier := {k | ∃ θ : FreePairs K p ≃ₗ[K] FreePairs K p, ∀ a (n : ℤ) v, θ (Voa.op (pairOPE K p) a n v) =
        Voa.op (pairOPE K p) a (n + (pairFlow (R := K) p k).charge a) (θ v)}
      zero_mem' := ⟨LinearEquiv.refl K _, fun a n v => by
        have h : (pairFlow (R := K) p 0).charge a = 0 := by rcases a with i | i <;> simp [pairFlow]
        rw [h, add_zero]
        rfl⟩
      add_mem' := by
        rintro k k' ⟨θ, hθ⟩ ⟨θ', hθ'⟩
        refine ⟨θ'.trans θ, fun a n v => ?_⟩
        have h : (pairFlow (R := K) p (k + k')).charge a =
            (pairFlow (R := K) p k').charge a + (pairFlow (R := K) p k).charge a := by
          rcases a with i | i <;> simp [pairFlow, add_comm]
        change θ (θ' _) = _
        rw [hθ', hθ, h, add_assoc]
        rfl
      neg_mem' := by
        rintro k ⟨θ, hθ⟩
        refine ⟨θ.symm, fun a n v => θ.injective ?_⟩
        have h : (pairFlow (R := K) p (-k)).charge a = -(pairFlow (R := K) p k).charge a := by
          rcases a with i | i <;> simp [pairFlow]
        rw [hθ, h, θ.apply_symm_apply, θ.apply_symm_apply, neg_add_cancel_right] }
  -- the case in which one of the numbers is one and the others are zero; `s = true` is this flow, `s = false` the
  -- opposite flow, and `w s` is the image of the vacuum
  have hu : ∀ i, Pi.single i 1 ∈ H := fun i => by
    let k₁ : Bool → I → ℤ := fun s => if s then Pi.single i 1 else -Pi.single i 1
    let w : Bool → I ⊕ I := fun s => if s then .inr i else .inl i
    have h := fun s => ((pairFlow (R := K) p (k₁ s)).module
      (VertexSuperModule.adjoint K (FreePairs K p))).exists_vacuumMap (v₀ := Voa.gen (pairOPE K p) (w s)) fun a m hm =>
        by
        rw [LinearOPE.SpectralFlow.module_gen, show (pairFlow (R := K) p (k₁ s)).const a = 0 from rfl, zero_smul,
          ite_self, add_zero]
        exact (Voa.prod_gen _ _ _ _).trans (flow_kill hp i s a hm)
    choose θ hθ hθ' using h
    have hc : ∀ s a, (pairFlow (R := K) p (k₁ !s)).charge a = -(pairFlow (R := K) p (k₁ s)).charge a := by
      rintro (_ | _) (j | j) <;> simp [k₁, pairFlow]
    have hop : ∀ s a (n : ℤ) v, θ s (Voa.op (pairOPE K p) a n v) =
        Voa.op (pairOPE K p) a (n + (pairFlow (R := K) p (k₁ s)).charge a) (θ s v) := fun s a n v => by
      rw [hθ', LinearOPE.SpectralFlow.module_gen, show (pairFlow (R := K) p (k₁ s)).const a = 0 from rfl, zero_smul,
        ite_self, add_zero]
      exact Voa.prod_gen _ _ _ _
    -- the maps for the two signs are inverse to each other
    have hinv : ∀ s v, θ (!s) (θ s v) = v := fun s v => by
      refine Voa.linearMap_ext (f := θ (!s) ∘ₗ θ s) (g := LinearMap.id) ?_ (fun a m v _ hv => ?_) v
      · change θ (!s) (θ s (Voa.vac _)) = Voa.vac _
        have hO := gen_hasOPE (pairOPE K p)
        rw [hθ, Voa.gen, hop, hθ, ← Voa.prod_gen]
        cases s
        · have h1 := pair_xy hO i i 0
          rw [ite_eq_left ⟨rfl, rfl⟩] at h1
          refine Eq.trans ?_ h1
          congr 2
          simp [k₁, w, pairFlow]
        · have h1 := pair_yx hO i i 0
          rw [ite_eq_left ⟨rfl, rfl⟩, hp, sgn_odd, neg_neg, one_smul] at h1
          refine Eq.trans ?_ h1
          congr 2
          simp [k₁, w, pairFlow]
      · change θ (!s) (θ s _) = Voa.op _ a m v
        change θ (!s) (θ s v) = v at hv
        rw [hop, hop, hc, add_neg_cancel_right, hv]
    exact ⟨LinearEquiv.ofLinearMap (θ true) (θ false) (LinearMap.ext (hinv false)) (LinearMap.ext (hinv true)),
      fun a n v => hop true a n v⟩
  have := Fintype.ofFinite I
  have hk : k = ∑ i, k i • Pi.single i (1 : ℤ) := by
    refine (Finset.univ_sum_single k).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  exact hk ▸ sum_mem fun i _ => H.zsmul_mem (hu i) (k i)

end Fermions

end VertexAlgebraTools
