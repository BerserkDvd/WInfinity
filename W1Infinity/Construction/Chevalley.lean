module

public import W1Infinity.Construction.JetSystem
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.GroupTheory.Perm.Fin

/-!
# Symmetric jets as an intersection of adjacent-pair jet algebras
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Fock

open scoped TensorProduct
open W1Infinity.Algebra W1Infinity.VOA

section JetSpaceChevalley

/-- The discriminant-like base polynomial $D_{k, 0} \in \mathbb{Q}[x_0, \dots, x_{L-1}]$ for
adjacent pair `(k, k + 1)`:
$$D_{k, 0} = \prod_{j \notin \{k, k+1\}} (x_j^2 - (x_k + x_{k+1}) x_j + x_k x_{k+1}) \cdot
  \prod_{\substack{a < b \\ a, b \notin \{k, k+1\}}} (x_b - x_a).$$ -/
private def D0k_poly {L : ℕ} (k : ℕ) (hk : k + 1 < L) : MvPolynomial (Fin L) ℚ :=
  let k0 : Fin L := ⟨k, by omega⟩
  let k1 : Fin L := ⟨k + 1, hk⟩
  let Sk : Finset (Fin L) := (Finset.univ.erase k0).erase k1
  let s1 : MvPolynomial (Fin L) ℚ := MvPolynomial.X k0 + MvPolynomial.X k1
  let s2 : MvPolynomial (Fin L) ℚ := MvPolynomial.X k0 * MvPolynomial.X k1
  (∏ j ∈ Sk, (MvPolynomial.X j ^ 2 - s1 * MvPolynomial.X j + s2)) *
    (∏ p ∈ (Sk ×ˢ Sk).filter (fun p => p.1 < p.2), (MvPolynomial.X p.2 - MvPolynomial.X p.1))

private theorem D0k_poly_ne_zero {L k : ℕ} (hk : k + 1 < L) : D0k_poly k hk ≠ 0 := by
  let k0 : Fin L := ⟨k, by omega⟩
  let k1 : Fin L := ⟨k + 1, hk⟩
  let Sk : Finset (Fin L) := (Finset.univ.erase k0).erase k1
  change (∏ j ∈ Sk, (MvPolynomial.X j ^ 2 - (MvPolynomial.X k0 + MvPolynomial.X k1) * MvPolynomial.X j +
      MvPolynomial.X k0 * MvPolynomial.X k1)) *
    (∏ p ∈ (Sk ×ˢ Sk).filter (fun p => p.1 < p.2), (MvPolynomial.X p.2 - MvPolynomial.X p.1)) ≠ 0
  refine mul_ne_zero ?_ ?_
  · rw [Finset.prod_ne_zero_iff]; intro j hj
    simp only [Sk, Finset.mem_erase] at hj
    have hfac : (MvPolynomial.X j ^ 2 - (MvPolynomial.X k0 + MvPolynomial.X k1) * MvPolynomial.X j +
        MvPolynomial.X k0 * MvPolynomial.X k1 : MvPolynomial (Fin L) ℚ) =
        (MvPolynomial.X j - MvPolynomial.X k0) * (MvPolynomial.X j - MvPolynomial.X k1) := by ring
    rw [hfac]
    exact mul_ne_zero
      (fun h0 => hj.2.1 (MvPolynomial.X_injective (sub_eq_zero.mp h0)))
      (fun h0 => hj.1 (MvPolynomial.X_injective (sub_eq_zero.mp h0)))
  · rw [Finset.prod_ne_zero_iff]; intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    intro h0
    exact ne_of_lt hlt (MvPolynomial.X_injective (sub_eq_zero.mp h0)).symm

/-- **Permutation Hyperplane Cancellation for `D0k_poly 0 _ ^ d`**:
if for every `σ ∈ S_L` there is `Qσ` with `D0k_poly 0 _ ^ d * Qσ = (rename σ (D0k_poly 0 _)) ^ d * P`,
then `D0k_poly 0 _ ^ d ∣ P`. -/
private theorem D0k0_dvd_of_perm {L : ℕ} (hL : 2 ≤ L) (d : ℕ) (P : MvPolynomial (Fin L) ℚ)
    (hperm : ∀ σ : Equiv.Perm (Fin L),
      ∃ Qσ : MvPolynomial (Fin L) ℚ,
        D0k_poly 0 (by omega) ^ d * Qσ = (MvPolynomial.rename σ (D0k_poly 0 (by omega))) ^ d * P) :
    (D0k_poly 0 (by omega) ^ d) ∣ P := by
  let k0 : Fin L := ⟨0, by omega⟩
  let k1 : Fin L := ⟨1, by omega⟩
  have hk01 : k0 ≠ k1 := fun h => by have := congrArg Fin.val h; dsimp only [k0, k1] at this; omega
  let S0 : Finset (Fin L) := (Finset.univ.erase k0).erase k1
  let pairsA : List (Fin L × Fin L) := S0.toList.flatMap fun j => [(k0, j), (k1, j)]
  let pairsB : List (Fin L × Fin L) := ((S0 ×ˢ S0).filter (fun p => p.1 < p.2)).toList
  let pairs0 : List (Fin L × Fin L) := pairsA ++ pairsB
  have hpairs0_prod : (pairs0.map fun p => (MvPolynomial.X p.2 - MvPolynomial.X p.1 : MvPolynomial (Fin L) ℚ)).prod =
      D0k_poly 0 (by omega) := by
    have hA : (pairsA.map fun p => (MvPolynomial.X p.2 - MvPolynomial.X p.1 : MvPolynomial (Fin L) ℚ)).prod =
        ∏ j ∈ S0, (MvPolynomial.X j ^ 2 - (MvPolynomial.X k0 + MvPolynomial.X k1) * MvPolynomial.X j +
          MvPolynomial.X k0 * MvPolynomial.X k1) := by
      have hfm : ∀ xs : List (Fin L),
          ((xs.flatMap fun j => [(k0, j), (k1, j)]).map
            fun p => (MvPolynomial.X p.2 - MvPolynomial.X p.1 : MvPolynomial (Fin L) ℚ)).prod =
          (xs.map fun j => (MvPolynomial.X j - MvPolynomial.X k0 : MvPolynomial (Fin L) ℚ) *
            (MvPolynomial.X j - MvPolynomial.X k1)).prod := by
        intro xs; induction xs with
        | nil => simp
        | cons a tl ih => simp [List.flatMap_cons, ih, mul_assoc]
      rw [show pairsA = S0.toList.flatMap fun j => [(k0, j), (k1, j)] from rfl, hfm,
        ← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
      refine Finset.prod_congr rfl fun j _ => ?_
      ring
    have hB : (pairsB.map fun p => (MvPolynomial.X p.2 - MvPolynomial.X p.1 : MvPolynomial (Fin L) ℚ)).prod =
        ∏ p ∈ (S0 ×ˢ S0).filter (fun p => p.1 < p.2), (MvPolynomial.X p.2 - MvPolynomial.X p.1) := by
      dsimp only [pairsB]
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    dsimp only [pairs0]
    rw [List.map_append, List.prod_append, hA, hB]
    rfl
  have hpairs0_prop : ∀ p ∈ pairs0, p.1 ≠ p.2 ∧
      ¬ ((p.1 = k0 ∧ p.2 = k1) ∨ (p.1 = k1 ∧ p.2 = k0)) := by
    intro p hp
    rcases List.mem_append.mp hp with hpA | hpB
    · rcases List.mem_flatMap.mp hpA with ⟨j, hj, hpj⟩
      have hj' := Finset.mem_toList.mp hj
      simp only [S0, Finset.mem_erase] at hj'
      rcases List.mem_cons.mp hpj with rfl | hpj2
      · refine ⟨hj'.2.1.symm, ?_⟩
        rintro (⟨_, h2⟩ | ⟨h1, _⟩)
        · exact hj'.1 h2
        · dsimp only at h1; exact hk01 h1
      · have hpj3 := List.mem_singleton.mp hpj2; subst hpj3
        refine ⟨hj'.1.symm, ?_⟩
        rintro (⟨h1, _⟩ | ⟨_, h2⟩)
        · dsimp only at h1; exact hk01 h1.symm
        · exact hj'.2.1 h2
    · have hp' := Finset.mem_filter.mp (Finset.mem_toList.mp hpB)
      have h1 := (Finset.mem_product.mp hp'.1).1
      have h2 := (Finset.mem_product.mp hp'.1).2
      simp only [S0, Finset.mem_erase] at h1 h2
      refine ⟨ne_of_lt hp'.2, ?_⟩
      rintro (⟨ha, _⟩ | ⟨ha, _⟩)
      · exact h1.2.1 ha
      · exact h1.1 ha
  let pairsD : List (Fin L × Fin L) := (List.replicate d pairs0).flatten
  have hpairsD_prod : (pairsD.map fun p => (MvPolynomial.X p.2 - MvPolynomial.X p.1 : MvPolynomial (Fin L) ℚ)).prod =
      D0k_poly 0 (by omega) ^ d := by
    have hrep : ∀ n : ℕ, (((List.replicate n pairs0).flatten).map
        fun p => (MvPolynomial.X p.2 - MvPolynomial.X p.1 : MvPolynomial (Fin L) ℚ)).prod =
        ((pairs0.map fun p => (MvPolynomial.X p.2 - MvPolynomial.X p.1 : MvPolynomial (Fin L) ℚ)).prod) ^ n := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [List.replicate_succ, List.flatten_cons, List.map_append, List.prod_append, ih, pow_succ']
    rw [show pairsD = (List.replicate d pairs0).flatten from rfl, hrep, hpairs0_prod]
  rw [← hpairsD_prod]
  refine dvd_prod_sub_X_of_substVar_ne_zero pairsD P ?_ ?_
  · intro p hp
    rcases List.mem_flatten.mp hp with ⟨l, hl, hpl⟩
    rw [List.eq_of_mem_replicate hl] at hpl
    exact (hpairs0_prop p hpl).1
  · intro p hp
    rcases List.mem_flatten.mp hp with ⟨l, hl, hpl⟩
    rw [List.eq_of_mem_replicate hl] at hpl
    have hpne : p.1 ≠ p.2 := (hpairs0_prop p hpl).1
    let τ₁ : Equiv.Perm (Fin L) := Equiv.swap k0 p.1
    let τ₂ : Equiv.Perm (Fin L) := Equiv.swap (τ₁ k1) p.2
    let σ : Equiv.Perm (Fin L) := τ₂ * τ₁
    have hσ0 : σ k0 = p.1 := by
      change τ₂ (τ₁ k0) = p.1
      have h1 : τ₁ k0 = p.1 := Equiv.swap_apply_left k0 p.1
      rw [h1]
      have hne_a : p.1 ≠ τ₁ k1 := by rw [← h1]; exact fun h => hk01 (τ₁.injective h)
      exact Equiv.swap_apply_of_ne_of_ne hne_a hpne
    have hσ1 : σ k1 = p.2 := by
      change τ₂ (τ₁ k1) = p.2
      exact Equiv.swap_apply_left (τ₁ k1) p.2
    obtain ⟨Qσ, hQσ⟩ := hperm σ
    refine ⟨MvPolynomial.rename σ (D0k_poly 0 (by omega)) ^ d, Qσ, ?_, ?_⟩
    · rw [map_pow]
      refine pow_ne_zero d ?_
      rw [← hpairs0_prod, map_list_prod, map_list_prod]
      have hfac_ne : ∀ q : Fin L × Fin L,
          q.1 ≠ q.2 → ¬ ((q.1 = k0 ∧ q.2 = k1) ∨ (q.1 = k1 ∧ q.2 = k0)) →
          substVar p.2 p.1 (MvPolynomial.rename σ (MvPolynomial.X q.2 - MvPolynomial.X q.1)) ≠ 0 := by
        intro q hq1 hq2
        rw [map_sub, MvPolynomial.rename_X, MvPolynomial.rename_X, map_sub]
        simp only [substVar, MvPolynomial.aeval_X]
        intro h0
        have heq : (if σ q.2 = p.2 then (MvPolynomial.X p.1 : MvPolynomial (Fin L) ℚ) else MvPolynomial.X (σ q.2)) =
            (if σ q.1 = p.2 then MvPolynomial.X p.1 else MvPolynomial.X (σ q.1)) := sub_eq_zero.mp h0
        by_cases h2 : σ q.2 = p.2 <;> by_cases h1 : σ q.1 = p.2
        · exact hq1 (σ.injective (h1.trans h2.symm))
        · rw [ite_eq_left h2, ite_eq_right h1] at heq
          have hidx := MvPolynomial.X_injective heq
          exact hq2 (Or.inl ⟨σ.injective (hidx.symm.trans hσ0.symm), σ.injective (h2.trans hσ1.symm)⟩)
        · rw [ite_eq_right h2, ite_eq_left h1] at heq
          have hidx := MvPolynomial.X_injective heq
          exact hq2 (Or.inr ⟨σ.injective (h1.trans hσ1.symm), σ.injective (hidx.trans hσ0.symm)⟩)
        · rw [ite_eq_right h2, ite_eq_right h1] at heq
          exact hq1 (σ.injective (MvPolynomial.X_injective heq).symm)
      have hprod_ne : ∀ xs : List (Fin L × Fin L),
          (∀ q ∈ xs, q.1 ≠ q.2 ∧ ¬ ((q.1 = k0 ∧ q.2 = k1) ∨ (q.1 = k1 ∧ q.2 = k0))) →
          (((xs.map fun q => MvPolynomial.X q.2 - MvPolynomial.X q.1).map
            (MvPolynomial.rename σ)).map (substVar p.2 p.1)).prod ≠ 0 := by
        intro xs hxs
        induction xs with
        | nil => simp
        | cons q tl ih =>
          simp only [List.map_cons, List.prod_cons]
          have hq := hxs q List.mem_cons_self
          exact mul_ne_zero (hfac_ne q hq.1 hq.2) (ih fun r hr => hxs r (List.mem_cons_of_mem _ hr))
      exact hprod_ne pairs0 hpairs0_prop
    · rw [hpairsD_prod]; exact hQσ

private theorem cancel_finset_prod_subalg {ι : Type*} [DecidableEq ι] {σ : Type*}
    (S : Subalgebra ℚ (MvPolynomial σ ℚ)) (t : Finset ι) (f : ι → MvPolynomial σ ℚ)
    (hcf : ∀ x ∈ t, ∀ u, f x * u ∈ S → u ∈ S) :
    ∀ u, (∏ x ∈ t, f x) * u ∈ S → u ∈ S := by
  induction t using Finset.induction_on with
  | empty => intro u hu; simpa using hu
  | insert a s ha ihs =>
    intro u hu
    rw [Finset.prod_insert ha, mul_assoc] at hu
    exact ihs (fun x hx => hcf x (Finset.mem_insert_of_mem hx)) u
      (hcf a (Finset.mem_insert_self a s) _ hu)

/-- **Monic Factor Cancellation of `rename (·, 0) (D0k_poly k hk) ^ n` in `adjPairJetSubalg L k hk`**:
if `(rename (·, 0) (D0k_poly k hk)) ^ n * h ∈ adjPairJetSubalg L k hk`, then `h ∈ adjPairJetSubalg L k hk`. -/
private theorem cancel_D0k_adjPairJetSubalg {L k : ℕ} (hk : k + 1 < L) (n : ℕ)
    (h : MvPolynomial (Fin L × ℕ) ℚ)
    (hmul : (MvPolynomial.rename (fun i : Fin L => (i, 0)) (D0k_poly k hk)) ^ n * h ∈
      adjPairJetSubalg L k hk) :
    h ∈ adjPairJetSubalg L k hk := by
  let ren0 : MvPolynomial (Fin L) ℚ →ₐ[ℚ] MvPolynomial (Fin L × ℕ) ℚ :=
    MvPolynomial.rename (fun i : Fin L => (i, 0))
  let kk0 : Fin L := ⟨k, by omega⟩
  let kk1 : Fin L := ⟨k + 1, hk⟩
  let Sk : Finset (Fin L) := (Finset.univ.erase kk0).erase kk1
  let s1 : MvPolynomial (Fin L × ℕ) ℚ := MvPolynomial.X (kk0, 0) + MvPolynomial.X (kk1, 0)
  let s2 : MvPolynomial (Fin L × ℕ) ℚ := MvPolynomial.X (kk0, 0) * MvPolynomial.X (kk1, 0)
  have hs1_m : s1 ∈ adjPairJetSubalg L k hk :=
    ⟨MvPolynomial.X (kk0, 0), by simp [adjPairJetHom, s1, kk0, kk1]⟩
  have hs2_m : s2 ∈ adjPairJetSubalg L k hk :=
    ⟨MvPolynomial.X (kk1, 0), by simp [adjPairJetHom, s2, kk0, kk1]⟩
  have hX_m : ∀ j ∈ Sk, MvPolynomial.X (j, 0) ∈ adjPairJetSubalg L k hk := fun j hj => by
    simp only [Sk, Finset.mem_erase] at hj
    have hne0 : j.1 ≠ k := fun he => hj.2.1 (Fin.ext he)
    have hne1 : j.1 ≠ k + 1 := fun he => hj.1 (Fin.ext he)
    exact ⟨MvPolynomial.X (j, 0), by simp [adjPairJetHom, hne0, hne1]⟩
  have hcancel_quad : ∀ (j : Fin L), j ∈ Sk → ∀ u : MvPolynomial (Fin L × ℕ) ℚ,
      (MvPolynomial.X (j, 0) ^ 2 - s1 * MvPolynomial.X (j, 0) + s2) * u ∈ adjPairJetSubalg L k hk →
      u ∈ adjPairJetSubalg L k hk := by
    intro j hj u hu
    have hj' := hj; simp only [Sk, Finset.mem_erase] at hj'
    have hne0 : j.1 ≠ k := fun he => hj'.2.1 (Fin.ext he)
    have hne1 : j.1 ≠ k + 1 := fun he => hj'.1 (Fin.ext he)
    have hnot_s1 : (j, 0) ∉ s1.vars := fun hv => by
      have hv' := MvPolynomial.vars_add_subset _ _ hv
      rcases Finset.mem_union.mp hv' with h1 | h2
      · rw [MvPolynomial.vars_X, Finset.mem_singleton] at h1
        exact hj'.2.1 (Prod.mk.inj h1).1
      · rw [MvPolynomial.vars_X, Finset.mem_singleton] at h2
        exact hj'.1 (Prod.mk.inj h2).1
    have hnot_s2 : (j, 0) ∉ s2.vars := fun hv => by
      have hv' := MvPolynomial.vars_mul _ _ hv
      rcases Finset.mem_union.mp hv' with h1 | h2
      · rw [MvPolynomial.vars_X, Finset.mem_singleton] at h1
        exact hj'.2.1 (Prod.mk.inj h1).1
      · rw [MvPolynomial.vars_X, Finset.mem_singleton] at h2
        exact hj'.1 (Prod.mk.inj h2).1
    have hP_mon : (toPolyVar (j, 0) (MvPolynomial.X (j, 0) ^ 2 - s1 * MvPolynomial.X (j, 0) + s2)).Monic := by
      rw [map_add, map_sub, map_pow, map_mul,
        toPolyVar_eq_C_of_notMem_vars (j, 0) hnot_s1,
        toPolyVar_eq_C_of_notMem_vars (j, 0) hnot_s2]
      have hX : toPolyVar (j, 0) (MvPolynomial.X (j, 0)) = Polynomial.X := by simp [toPolyVar]
      rw [hX]
      have hdeg : (Polynomial.C s2 - Polynomial.C s1 * Polynomial.X).degree <
          (Polynomial.X ^ 2 : Polynomial (MvPolynomial (Fin L × ℕ) ℚ)).degree := by
        rw [Polynomial.degree_X_pow]
        refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
        · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
        · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le s1) (by decide)
      have heq : (Polynomial.X : Polynomial (MvPolynomial (Fin L × ℕ) ℚ)) ^ 2 -
          Polynomial.C s1 * Polynomial.X + Polynomial.C s2 =
          Polynomial.X ^ 2 + (Polynomial.C s2 - Polynomial.C s1 * Polynomial.X) := by ring
      rw [heq]
      exact (Polynomial.monic_X_pow 2).add_of_left hdeg
    have hP_mem : MvPolynomial.X (j, 0) ^ 2 - s1 * MvPolynomial.X (j, 0) + s2 ∈
        adjPairJetSubalg L k hk :=
      (adjPairJetSubalg L k hk).add_mem
        ((adjPairJetSubalg L k hk).sub_mem
          ((adjPairJetSubalg L k hk).pow_mem (hX_m j hj) 2)
          ((adjPairJetSubalg L k hk).mul_mem hs1_m (hX_m j hj))) hs2_m
    exact mem_subalg_of_monic_toPolyVar (j, 0) (adjPairJetSubalg L k hk) (hX_m j hj)
      (fun F hF => toPolyVar_coeff_mem_adjPairJetSubalg hk hne0 hne1 hF)
      hP_mon hP_mem hu
  have hcancel_lin : ∀ (a b : Fin L), a ∈ Sk → b ∈ Sk → a < b →
      ∀ u : MvPolynomial (Fin L × ℕ) ℚ,
      (MvPolynomial.X (b, 0) - MvPolynomial.X (a, 0)) * u ∈ adjPairJetSubalg L k hk →
      u ∈ adjPairJetSubalg L k hk := by
    intro a b ha hb hab u hu
    have hb' := hb; simp only [Sk, Finset.mem_erase] at hb'
    have hne0 : b.1 ≠ k := fun he => hb'.2.1 (Fin.ext he)
    have hne1 : b.1 ≠ k + 1 := fun he => hb'.1 (Fin.ext he)
    have hnot_a : (b, 0) ∉ (MvPolynomial.X (a, 0) : MvPolynomial (Fin L × ℕ) ℚ).vars := by
      rw [MvPolynomial.vars_X, Finset.mem_singleton]
      intro h0; exact (ne_of_lt hab) (Prod.mk.inj h0).1.symm
    have hP_mon : (toPolyVar (b, 0) (MvPolynomial.X (b, 0) - MvPolynomial.X (a, 0))).Monic := by
      rw [map_sub, toPolyVar_eq_C_of_notMem_vars (b, 0) hnot_a]
      have hX : toPolyVar (b, 0) (MvPolynomial.X (b, 0)) = Polynomial.X := by simp [toPolyVar]
      rw [hX]
      exact Polynomial.monic_X_sub_C _
    have hP_mem : MvPolynomial.X (b, 0) - MvPolynomial.X (a, 0) ∈ adjPairJetSubalg L k hk :=
      (adjPairJetSubalg L k hk).sub_mem (hX_m b hb) (hX_m a ha)
    exact mem_subalg_of_monic_toPolyVar (b, 0) (adjPairJetSubalg L k hk) (hX_m b hb)
      (fun F hF => toPolyVar_coeff_mem_adjPairJetSubalg hk hne0 hne1 hF)
      hP_mon hP_mem hu
  have hcancel_one : ∀ u : MvPolynomial (Fin L × ℕ) ℚ,
      ren0 (D0k_poly k hk) * u ∈ adjPairJetSubalg L k hk → u ∈ adjPairJetSubalg L k hk := by
    intro u hu
    have hren_D : ren0 (D0k_poly k hk) =
        (∏ j ∈ Sk, (MvPolynomial.X (j, 0) ^ 2 - s1 * MvPolynomial.X (j, 0) + s2)) *
          (∏ p ∈ (Sk ×ˢ Sk).filter (fun p => p.1 < p.2),
            (MvPolynomial.X (p.2, 0) - MvPolynomial.X (p.1, 0))) := by
      dsimp only [D0k_poly, ren0, s1, s2, kk0, kk1, Sk]
      rw [map_mul, map_prod, map_prod]
      congr 1
      · refine Finset.prod_congr rfl fun j _ => ?_
        simp [map_add, map_sub, map_pow, map_mul]
      · refine Finset.prod_congr rfl fun p _ => ?_
        simp [map_sub]
    rw [hren_D, mul_assoc] at hu
    have hafter_quad := cancel_finset_prod_subalg (adjPairJetSubalg L k hk) Sk
      (fun j => MvPolynomial.X (j, 0) ^ 2 - s1 * MvPolynomial.X (j, 0) + s2)
      hcancel_quad
      ((∏ p ∈ (Sk ×ˢ Sk).filter (fun p => p.1 < p.2),
        (MvPolynomial.X (p.2, 0) - MvPolynomial.X (p.1, 0))) * u) hu
    exact cancel_finset_prod_subalg (adjPairJetSubalg L k hk)
      ((Sk ×ˢ Sk).filter (fun p => p.1 < p.2))
      (fun p => MvPolynomial.X (p.2, 0) - MvPolynomial.X (p.1, 0))
      (fun p hp => by
        have hp' := Finset.mem_filter.mp hp
        have hprod := Finset.mem_product.mp hp'.1
        exact hcancel_lin p.1 p.2 hprod.1 hprod.2 hp'.2) u hafter_quad
  induction n with
  | zero => simpa using hmul
  | succ n ihn =>
    rw [pow_succ', mul_assoc] at hmul
    exact ihn (hcancel_one _ hmul)

/-- **Jet-Space Chevalley Theorem (`jet_space_chevalley`)**:
For every $L \ge 2$ and every $F \in \mathbb{Q}[\{X_{(i, r)}\}]$, if $F$ lies in every adjacent-pair
jet subalgebra $B_k$ ($0 \le k < L - 1$), then $F$ lies in the jet-space elementary symmetric
subalgebra $\mathbb{Q}[\{T_{\mathrm{poly}}^r e_{s+1}(X_{\bullet, 0})\}]$. -/
theorem jet_space_chevalley {L : ℕ} (hL : 2 ≤ L) (F : MvPolynomial (Fin L × ℕ) ℚ)
    (hF : ∀ (k : ℕ) (hk : k + 1 < L), F ∈ adjPairJetSubalg L k hk) :
    F ∈ jetEsymmSubalg L := by
  have hind : ∀ (R : ℕ) (G : MvPolynomial (Fin L × ℕ) ℚ),
      JetLt R G → (∀ (k : ℕ) (hk : k + 1 < L), G ∈ adjPairJetSubalg L k hk) →
      G ∈ jetEsymmSubalg L := by
    intro R
    induction R with
    | zero =>
      intro G hG _
      have hGC : G = MvPolynomial.C (G.coeff 0) := by
        ext m
        by_cases hm0 : m = 0
        · subst hm0; simp
        · rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hm0)]
          by_contra hne
          obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hm0
          have := hG v ((MvPolynomial.mem_vars_iff_mem_support v).mpr
            ⟨m, MvPolynomial.mem_support_iff.mpr hne, hv⟩)
          omega
      rw [hGC]; exact (jetEsymmSubalg L).algebraMap_mem (G.coeff 0)
    | succ R ih =>
      cases R with
      | zero =>
        -- Base case `JetLt 1 G`: `G = rename (·, 0) G₀` with `G₀` symmetric
        -- -> Fundamental Theorem of Symmetric Polynomials.
        intro G hG hG_adj
        let G₀ : MvPolynomial (Fin L) ℚ := MvPolynomial.aeval (fun p : Fin L × ℕ => MvPolynomial.X p.1) G
        have hG_eq : G = MvPolynomial.rename (fun i : Fin L => (i, 0)) G₀ := by
          let f : MvPolynomial (Fin L × ℕ) ℚ →ₐ[ℚ] MvPolynomial (Fin L × ℕ) ℚ :=
            (MvPolynomial.rename (fun i : Fin L => (i, 0))).comp
              (MvPolynomial.aeval fun p : Fin L × ℕ => MvPolynomial.X p.1)
          have hf : f G = G := by
            classical
            conv_lhs => rw [G.as_sum]
            conv_rhs => rw [G.as_sum]
            rw [map_sum]
            refine Finset.sum_congr rfl fun m hm => ?_
            rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
              Finsupp.prod, map_prod]
            congr 1
            refine Finset.prod_congr rfl fun v hv => ?_
            rw [map_pow]
            have hv0 : v.2 = 0 := by
              have := hG v ((MvPolynomial.mem_vars_iff_mem_support v).mpr ⟨m, hm, hv⟩); omega
            rcases v with ⟨i, r⟩; dsimp only at hv0; subst hv0; simp [f]
          exact hf.symm
        have hsymm : MvPolynomial.IsSymmetric G₀ := by
          intro σ
          have hperm := rename_perm_eq_of_forall_adjPair hG_adj σ
          have hren_inj : Function.Injective (MvPolynomial.rename (R := ℚ) (fun i : Fin L => (i, 0))) :=
            MvPolynomial.rename_injective _ (fun a b h => (Prod.mk.inj h).1)
          apply hren_inj
          rw [← hG_eq, ← hperm]
          conv_rhs => rw [hG_eq]
          rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename]; rfl
        obtain ⟨Q₀, hQ₀⟩ := MvPolynomial.esymmAlgHom_surjective (σ := Fin L) (n := L) ℚ (by simp) ⟨G₀, hsymm⟩
        refine ⟨MvPolynomial.rename (fun i : Fin L => (i, 0)) Q₀, ?_⟩
        have hcomp : jetEsymmHom L (MvPolynomial.rename (fun i : Fin L => (i, 0)) Q₀) =
            MvPolynomial.rename (fun i : Fin L => (i, 0))
              ((MvPolynomial.esymmAlgHom (Fin L) ℚ L Q₀).val) := by
          have h : (jetEsymmHom L).comp (MvPolynomial.rename (fun i : Fin L => (i, 0))) =
              (MvPolynomial.rename (fun i : Fin L => (i, 0))).comp
                ((Subalgebra.val _).comp (MvPolynomial.esymmAlgHom (Fin L) ℚ L)) := by
            apply MvPolynomial.algHom_ext; intro i
            simp [jetEsymmHom, MvPolynomial.esymmAlgHom]
          exact AlgHom.congr_fun h Q₀
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hcomp, hQ₀, ← hG_eq]
      | succ R' =>
        intro G hG hG_adj
        let R := R' + 1
        -- Step A: For EACH `k < L - 1`, lift `G = adjPairJetHom L k hk P_k` with `JetLt (R + 1) P_k`,
        -- and use `adjPair_solve_top_jet` to express `D_k^d * G` as a polynomial in `T^R e_{s+1}` with
        -- coefficients in `adjPairJetSubalg L k hk` of `JetLt R`.
        let ren0 : MvPolynomial (Fin L) ℚ →ₐ[ℚ] MvPolynomial (Fin L × ℕ) ℚ :=
          MvPolynomial.rename (fun i : Fin L => (i, 0))
        have hpoly_k : ∀ (k : ℕ) (hk : k + 1 < L),
            ∃ (d : ℕ) (Q : MvPolynomial (Fin L) (MvPolynomial (Fin L × ℕ) ℚ)),
              (∀ α, Q.coeff α ∈ adjPairJetSubalg L k hk ∧ JetLt R (Q.coeff α)) ∧
              (ren0 (D0k_poly k hk)) ^ d * G =
                MvPolynomial.aeval (fun s : Fin L =>
                  ((MultiHeisenbergVOA.T_poly (𝕜 := ℚ) L)^[R])
                    (ren0 (MvPolynomial.esymm (Fin L) ℚ (s.1 + 1)))) Q := by
          intro k hk
          rcases hG_adj k hk with ⟨Pk, hPk⟩
          have hPk_jet : JetLt (R + 1) Pk := (adjPairJetHom_inj_and_jetLt hk).2 (R + 1) Pk (hPk.symm ▸ hG)
          obtain ⟨Nk, Lrem, hNk_prop, hLrem_prop, hsolve⟩ := adjPair_solve_top_jet hk (R := R) (by omega)
          let sepTop : MvPolynomial (Fin L × ℕ) ℚ →ₐ[ℚ]
              MvPolynomial (Fin L) (MvPolynomial (Fin L × ℕ) ℚ) :=
            MvPolynomial.aeval fun p : Fin L × ℕ =>
              if p.2 = R then MvPolynomial.X p.1 else MvPolynomial.C (MvPolynomial.X p)
          let evalTop : MvPolynomial (Fin L) (MvPolynomial (Fin L × ℕ) ℚ) →ₐ[ℚ]
              MvPolynomial (Fin L × ℕ) ℚ :=
            (MvPolynomial.aeval (R := MvPolynomial (Fin L × ℕ) ℚ)
              (fun s : Fin L => MvPolynomial.X (s, R))).restrictScalars ℚ
          have heval_sep : evalTop (sepTop Pk) = Pk := by
            have h : evalTop.comp sepTop = AlgHom.id ℚ (MvPolynomial (Fin L × ℕ) ℚ) := by
              apply MvPolynomial.algHom_ext; rintro ⟨i, r⟩
              by_cases hr : r = R
              · subst hr; simp [evalTop, sepTop]
              · simp [evalTop, sepTop, hr]
            exact AlgHom.congr_fun h Pk
          have hsep_jet : ∀ α, JetLt R ((sepTop Pk).coeff α) := by
            classical
            intro α
            have hmon : ∀ (μ : (Fin L × ℕ) →₀ ℕ) (c : ℚ), (∀ v ∈ μ.support, v.2 < R + 1) →
                ∀ γ, JetLt R ((sepTop (MvPolynomial.monomial μ c)).coeff γ) := by
              intro μ c hμ
              induction μ using Finsupp.induction with
              | zero =>
                intro γ
                rw [MvPolynomial.monomial_zero', ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
                  IsScalarTower.algebraMap_apply ℚ (MvPolynomial (Fin L × ℕ) ℚ)
                    (MvPolynomial (Fin L) (MvPolynomial (Fin L × ℕ) ℚ)),
                  MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C]
                split_ifs
                · exact JetLt_C R c
                · exact JetLt_zero R
              | single_add a e ν ha he ihν =>
                intro γ
                have ha_lt : a.2 < R + 1 := hμ a (by
                  rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
                    Finsupp.notMem_support_iff.mp ha, add_zero]; exact he)
                have hν_lt : ∀ v ∈ ν.support, v.2 < R + 1 := fun v hv => hμ v (by
                  have hne : v ≠ a := fun h => ha (h ▸ hv)
                  rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne hne, zero_add]
                  exact Finsupp.mem_support_iff.mp hv)
                have hsp : MvPolynomial.monomial (Finsupp.single a e + ν) c =
                    (MvPolynomial.X a) ^ e * MvPolynomial.monomial ν c := by
                  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
                rw [hsp, map_mul, map_pow]
                by_cases haR : a.2 = R
                · simp only [sepTop, MvPolynomial.aeval_X, ite_eq_left haR,
                    MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul']
                  split_ifs
                  · rw [one_mul]; exact ihν hν_lt _
                  · exact JetLt_zero R
                · simp only [sepTop, MvPolynomial.aeval_X, ite_eq_right haR, ← map_pow,
                    MvPolynomial.coeff_C_mul]
                  have hXpow : JetLt R ((MvPolynomial.X a : MvPolynomial (Fin L × ℕ) ℚ) ^ e) := by
                    clear he hμ hsp
                    induction e with
                    | zero => simpa using JetLt_C R (1 : ℚ)
                    | succ e' ihe => rw [pow_succ]; exact JetLt_mul ihe (JetLt_X a.1 (by omega))
                  exact JetLt_mul hXpow (ihν hν_lt γ)
            rw [Pk.as_sum, map_sum, MvPolynomial.coeff_sum]
            exact JetLt_sum Pk.support _ fun m hm => hmon m (Pk.coeff m)
              (fun v hv => hPk_jet v ((MvPolynomial.mem_vars_iff_mem_support v).mpr ⟨m, hm, hv⟩)) α
          let d : ℕ := (sepTop Pk).totalDegree
          let Dk : MvPolynomial (Fin L × ℕ) ℚ := ren0 (D0k_poly k hk)
          have hDk_mem : Dk ∈ adjPairJetSubalg L k hk := by
            let k0 : Fin L := ⟨k, by omega⟩
            let k1 : Fin L := ⟨k + 1, hk⟩
            let Sk : Finset (Fin L) := (Finset.univ.erase k0).erase k1
            have hX_mem : ∀ j ∈ Sk, ren0 (MvPolynomial.X j) ∈ adjPairJetSubalg L k hk := fun j hj => by
              simp only [Sk, Finset.mem_erase] at hj
              have hne0 : j.1 ≠ k := fun h => hj.2.1 (Fin.ext h)
              have hne1 : j.1 ≠ k + 1 := fun h => hj.1 (Fin.ext h)
              exact ⟨MvPolynomial.X (j, 0), by simp [adjPairJetHom, ren0, hne0, hne1]⟩
            have hs1_m : ren0 (MvPolynomial.X k0 + MvPolynomial.X k1) ∈ adjPairJetSubalg L k hk :=
              ⟨MvPolynomial.X (k0, 0), by simp [adjPairJetHom, ren0, k0, k1]⟩
            have hs2_m : ren0 (MvPolynomial.X k0 * MvPolynomial.X k1) ∈ adjPairJetSubalg L k hk :=
              ⟨MvPolynomial.X (k1, 0), by simp [adjPairJetHom, ren0, k0, k1]⟩
            change ren0 (D0k_poly k hk) ∈ adjPairJetSubalg L k hk
            dsimp only [D0k_poly]
            rw [map_mul, map_prod, map_prod]
            refine (adjPairJetSubalg L k hk).mul_mem ((adjPairJetSubalg L k hk).prod_mem fun j hj => ?_)
              ((adjPairJetSubalg L k hk).prod_mem fun p hp => ?_)
            · rw [map_add, map_sub, map_pow, map_mul]
              exact (adjPairJetSubalg L k hk).add_mem
                ((adjPairJetSubalg L k hk).sub_mem ((adjPairJetSubalg L k hk).pow_mem (hX_mem j hj) 2)
                  ((adjPairJetSubalg L k hk).mul_mem hs1_m (hX_mem j hj))) hs2_m
            · rw [map_sub]
              have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
              exact (adjPairJetSubalg L k hk).sub_mem (hX_mem p.2 hp'.2) (hX_mem p.1 hp'.1)
          have hDk_jet : JetLt R Dk := JetLt_mono (by omega) (JetLt_rename_zero _)
          -- Build `Q : MvPolynomial (Fin L) (MvPolynomial (Fin L × ℕ) ℚ)` by homogenizing each monomial of `sepTop Pk`:
          let linExpr (a : Fin L) : MvPolynomial (Fin L) (MvPolynomial (Fin L × ℕ) ℚ) :=
            ∑ s : Fin L, MvPolynomial.C (Nk a s) * (MvPolynomial.X s - MvPolynomial.C (Lrem s))
          let Q : MvPolynomial (Fin L) (MvPolynomial (Fin L × ℕ) ℚ) :=
            ∑ β ∈ (sepTop Pk).support,
              MvPolynomial.C (Dk ^ (d - β.sum (fun _ e => e)) * adjPairJetHom L k hk ((sepTop Pk).coeff β)) *
                β.prod (fun a e => (linExpr a) ^ e)
          let SubQ : Subalgebra ℚ (MvPolynomial (Fin L) (MvPolynomial (Fin L × ℕ) ℚ)) :=
            { carrier := { f | ∀ α, f.coeff α ∈ adjPairJetSubalg L k hk ∧ JetLt R (f.coeff α) }
              mul_mem' := fun {f g} hf hg α => by
                rw [MvPolynomial.coeff_mul]
                refine ⟨(adjPairJetSubalg L k hk).sum_mem fun p _ =>
                    (adjPairJetSubalg L k hk).mul_mem (hf p.1).1 (hg p.2).1,
                  JetLt_sum _ _ fun p _ => JetLt_mul (hf p.1).2 (hg p.2).2⟩
              add_mem' := fun {f g} hf hg α => by
                have hadd : (f + g).coeff α = f.coeff α + g.coeff α := by
                  simp [AddMonoidAlgebra.coeff_add]
                rw [hadd]
                exact ⟨(adjPairJetSubalg L k hk).add_mem (hf α).1 (hg α).1, JetLt_add (hf α).2 (hg α).2⟩
              algebraMap_mem' := fun c α => by
                rw [IsScalarTower.algebraMap_apply ℚ (MvPolynomial (Fin L × ℕ) ℚ)
                    (MvPolynomial (Fin L) (MvPolynomial (Fin L × ℕ) ℚ)),
                  MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C]
                split_ifs
                · exact ⟨(adjPairJetSubalg L k hk).algebraMap_mem c, by
                    rw [MvPolynomial.algebraMap_eq]; exact JetLt_C R c⟩
                · exact ⟨(adjPairJetSubalg L k hk).zero_mem, JetLt_zero R⟩ }
          have hC_SubQ : ∀ p, p ∈ adjPairJetSubalg L k hk → JetLt R p → MvPolynomial.C p ∈ SubQ :=
            fun p hp1 hp2 α => by
              rw [MvPolynomial.coeff_C]; split_ifs
              · exact ⟨hp1, hp2⟩
              · exact ⟨(adjPairJetSubalg L k hk).zero_mem, JetLt_zero R⟩
          have hX_SubQ : ∀ s : Fin L, (MvPolynomial.X s : MvPolynomial (Fin L) (MvPolynomial (Fin L × ℕ) ℚ)) ∈ SubQ :=
            fun s α => by
              rw [MvPolynomial.coeff_X]; split_ifs
              · exact ⟨(adjPairJetSubalg L k hk).one_mem, by simpa using JetLt_C R (1 : ℚ)⟩
              · exact ⟨(adjPairJetSubalg L k hk).zero_mem, JetLt_zero R⟩
          have hQ_SubQ : Q ∈ SubQ := by
            refine SubQ.sum_mem fun β _ => SubQ.mul_mem (hC_SubQ _ ?_ ?_) ?_
            · exact (adjPairJetSubalg L k hk).mul_mem ((adjPairJetSubalg L k hk).pow_mem hDk_mem _)
                ⟨(sepTop Pk).coeff β, rfl⟩
            · have hpow_jet : ∀ n, JetLt R (Dk ^ n) := fun n => by
                induction n with
                | zero => simpa using JetLt_C R (1 : ℚ)
                | succ n ihn => rw [pow_succ]; exact JetLt_mul ihn hDk_jet
              exact JetLt_mul (hpow_jet _) (JetLt_adjPairJetHom hk (hsep_jet β))
            · rw [Finsupp.prod]
              refine SubQ.prod_mem fun a _ => SubQ.pow_mem (SubQ.sum_mem fun s _ =>
                SubQ.mul_mem (hC_SubQ _ (hNk_prop a s).1 (hNk_prop a s).2)
                  (SubQ.sub_mem (hX_SubQ s) (hC_SubQ _ (hLrem_prop s).1 (hLrem_prop s).2))) _
          refine ⟨d, Q, hQ_SubQ, ?_⟩
          -- Verify `Dk^d * G = aeval (T^R e_{s+1}) Q`.
          let evalE : MvPolynomial (Fin L) (MvPolynomial (Fin L × ℕ) ℚ) →ₐ[MvPolynomial (Fin L × ℕ) ℚ]
              MvPolynomial (Fin L × ℕ) ℚ :=
            MvPolynomial.aeval fun s : Fin L =>
              ((MultiHeisenbergVOA.T_poly (𝕜 := ℚ) L)^[R]) (ren0 (MvPolynomial.esymm (Fin L) ℚ (s.1 + 1)))
          have heval_lin : ∀ a : Fin L, evalE (linExpr a) = Dk * adjPairJetHom L k hk (MvPolynomial.X (a, R)) :=
            fun a => by
              simp only [linExpr, evalE, map_sum, map_mul, map_sub, MvPolynomial.aeval_C,
                MvPolynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply]
              exact (hsolve a).symm
          have hG_sum : G = ∑ β ∈ (sepTop Pk).support,
              adjPairJetHom L k hk ((sepTop Pk).coeff β) *
                β.prod (fun a e => (adjPairJetHom L k hk (MvPolynomial.X (a, R))) ^ e) := by
            conv_lhs => rw [← hPk, ← heval_sep, (sepTop Pk).as_sum]
            rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum, map_sum]
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [MvPolynomial.monomial_eq, map_mul, map_mul, Finsupp.prod, map_prod, map_prod]
            congr 1
            · simp [evalTop]
            · refine Finset.prod_congr rfl fun a _ => ?_
              rw [map_pow, map_pow]; simp [evalTop]
          rw [hG_sum, Finset.mul_sum]
          change _ = evalE Q
          simp only [Q, map_sum, map_mul]
          refine Finset.sum_congr rfl fun β hβ => ?_
          have hle : β.sum (fun _ e => e) ≤ d := Finset.le_sup (f := fun s => s.sum fun _ e => e) hβ
          have hC_evalE : ∀ u : MvPolynomial (Fin L × ℕ) ℚ, evalE (MvPolynomial.C u) = u := fun u => by
            simp [evalE]
          rw [hC_evalE, hC_evalE]
          have hprod : evalE (β.prod fun a e => linExpr a ^ e) =
              Dk ^ (β.sum fun _ e => e) * ∏ a ∈ β.support, (adjPairJetHom L k hk (MvPolynomial.X (a, R))) ^ β a := by
            rw [Finsupp.prod, map_prod]
            have h1 : ∀ a ∈ β.support, evalE (linExpr a ^ β a) =
                Dk ^ β a * (adjPairJetHom L k hk (MvPolynomial.X (a, R))) ^ β a := fun a _ => by
              rw [map_pow, heval_lin a, mul_pow]
            rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
          rw [hprod, Finsupp.prod]
          calc Dk ^ d * (adjPairJetHom L k hk ((sepTop Pk).coeff β) *
                ∏ a ∈ β.support, adjPairJetHom L k hk (MvPolynomial.X (a, R)) ^ β a)
              = (Dk ^ (d - β.sum fun _ e => e) * Dk ^ (β.sum fun _ e => e)) *
                  (adjPairJetHom L k hk ((sepTop Pk).coeff β) *
                    ∏ a ∈ β.support, adjPairJetHom L k hk (MvPolynomial.X (a, R)) ^ β a) := by
                rw [← pow_add, Nat.sub_add_cancel hle]
            _ = _ := by ring
        -- Step B: Apply `ψ` (from `JetIndependence.lean`'s Lagrange
        -- inversion) + $S_L$-symmetry to cancel all denominators of `c_α`.
        let K := FractionRing (MvPolynomial (Fin L) ℚ)
        let ι : MvPolynomial (Fin L) ℚ →+* K := algebraMap _ K
        have hι_inj : Function.Injective ι := IsFractionRing.injective _ _
        let A := MvPolynomial (Fin L × ℕ) K
        let embedK : MvPolynomial (Fin L × ℕ) ℚ →ₐ[ℚ] A :=
          MvPolynomial.aeval fun p : Fin L × ℕ =>
            if p.2 = 0 then MvPolynomial.C (ι (MvPolynomial.X p.1)) else MvPolynomial.X p
        -- Helper: split `(Fin L × ℕ)` into `(r > 0)` and `(r = 0)` so we read
        -- off exact `MvPolynomial (Fin L) ℚ` coefficients.
        let splitEquiv : (Fin L × ℕ) ≃ (Fin L × ℕ) ⊕ Fin L :=
          { toFun := fun p => match p.2 with | 0 => Sum.inr p.1 | r + 1 => Sum.inl (p.1, r)
            invFun := fun s => match s with | Sum.inr i => (i, 0) | Sum.inl p => (p.1, p.2 + 1)
            left_inv := fun ⟨i, r⟩ => by cases r <;> rfl
            right_inv := fun s => by rcases s with ⟨i, r⟩ | i <;> rfl }
        let e1 : MvPolynomial (Fin L × ℕ) ℚ ≃ₐ[ℚ]
            MvPolynomial (Fin L × ℕ) (MvPolynomial (Fin L) ℚ) :=
          (MvPolynomial.renameEquiv ℚ splitEquiv).trans (MvPolynomial.sumAlgEquiv ℚ _ _)
        let shiftR : MvPolynomial (Fin L × ℕ) K →ₐ[K] A :=
          MvPolynomial.rename (fun p : Fin L × ℕ => (p.1, p.2 + 1))
        have hshift_inj : Function.Injective shiftR :=
          MvPolynomial.rename_injective _ (fun a b hab =>
            Prod.ext (Prod.mk.inj hab).1 (Nat.succ.inj (Prod.mk.inj hab).2))
        have hfact : ∀ p : MvPolynomial (Fin L × ℕ) ℚ,
            embedK p = shiftR (MvPolynomial.map ι (e1 p)) := by
          let mapι : MvPolynomial (Fin L × ℕ) (MvPolynomial (Fin L) ℚ) →ₐ[ℚ]
              MvPolynomial (Fin L × ℕ) K :=
            MvPolynomial.mapAlgHom (R := ℚ) (IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin L) ℚ) K)
          let rhs : MvPolynomial (Fin L × ℕ) ℚ →ₐ[ℚ] A :=
            (shiftR.restrictScalars ℚ).comp (mapι.comp e1.toAlgHom)
          have heq : embedK = rhs := by
            apply MvPolynomial.algHom_ext; rintro ⟨i, r⟩
            cases r with
            | zero =>
              change embedK (MvPolynomial.X (i, 0)) =
                shiftR (MvPolynomial.map ι (MvPolynomial.sumAlgEquiv ℚ _ _
                  (MvPolynomial.rename splitEquiv (MvPolynomial.X (i, 0)))))
              rw [MvPolynomial.rename_X]
              change embedK (MvPolynomial.X (i, 0)) =
                shiftR (MvPolynomial.map ι (MvPolynomial.sumAlgEquiv ℚ _ _ (MvPolynomial.X (Sum.inr i))))
              rw [MvPolynomial.sumAlgEquiv_X_inr, MvPolynomial.map_C]
              simp [embedK, shiftR]
            | succ r' =>
              change embedK (MvPolynomial.X (i, r' + 1)) =
                shiftR (MvPolynomial.map ι (MvPolynomial.sumAlgEquiv ℚ _ _
                  (MvPolynomial.rename splitEquiv (MvPolynomial.X (i, r' + 1)))))
              rw [MvPolynomial.rename_X]
              change embedK (MvPolynomial.X (i, r' + 1)) =
                shiftR (MvPolynomial.map ι (MvPolynomial.sumAlgEquiv ℚ _ _ (MvPolynomial.X (Sum.inl (i, r')))))
              rw [MvPolynomial.sumAlgEquiv_X_inl, MvPolynomial.map_X]
              have hsh : shiftR (MvPolynomial.X (i, r')) = MvPolynomial.X (i, r' + 1) :=
                MvPolynomial.rename_X _ _
              rw [hsh]; simp [embedK]
          exact fun p => AlgHom.congr_fun heq p
        have hembedK_inj : Function.Injective embedK := fun p₁ p₂ h => by
          rw [hfact p₁, hfact p₂] at h
          exact e1.injective (MvPolynomial.map_injective ι hι_inj (hshift_inj h))
        have hemb_ren0 : ∀ q : MvPolynomial (Fin L) ℚ, embedK (ren0 q) = MvPolynomial.C (ι q) := by
          intro q
          induction q using MvPolynomial.induction_on with
          | C a =>
            rw [show ren0 (MvPolynomial.C a) = MvPolynomial.C a from MvPolynomial.rename_C _ a,
              ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
              IsScalarTower.algebraMap_apply ℚ K A, MvPolynomial.algebraMap_eq]
            congr 1
          | add f g hf hg => simp [map_add, hf, hg]
          | mul_X f i hf => simp [map_mul, ren0, MvPolynomial.rename_X, hf, embedK]
        -- Construct `ψ` exactly as in `JetIndependence.lean`:
        choose lower hlower_jet hlower_eq using fun s : Fin L =>
          T_poly_iter_rename_zero_top (MvPolynomial.esymm (Fin L) ℚ (s.1 + 1)) R (by omega)
        obtain ⟨invJ, hinvJ⟩ := lagrange_inv_jacobian L
        let ψ : MvPolynomial (Fin L × ℕ) ℚ →ₐ[ℚ] MvPolynomial (Fin L) A :=
          MvPolynomial.aeval fun p : Fin L × ℕ =>
            if p.2 < R then MvPolynomial.C (embedK (MvPolynomial.X p))
            else if p.2 = R then
              MvPolynomial.C (MvPolynomial.C (algebraMap ℚ K ((R.factorial : ℚ)⁻¹))) *
                ∑ m : Fin L, MvPolynomial.C (MvPolynomial.C (invJ p.1 m)) *
                  (MvPolynomial.X m - MvPolynomial.C (embedK (lower m)))
            else 0
        have hψ_lt : ∀ p : MvPolynomial (Fin L × ℕ) ℚ, JetLt R p →
            ψ p = MvPolynomial.C (embedK p) := by
          intro p hp
          classical
          conv_lhs => rw [p.as_sum]
          conv_rhs => rw [p.as_sum]
          rw [map_sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [MvPolynomial.monomial_eq, map_mul, map_mul, map_mul,
            ← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes,
            Finsupp.prod, map_prod, map_prod, map_prod]
          have hC : algebraMap ℚ (MvPolynomial (Fin L) A) (p.coeff m) =
              MvPolynomial.C (algebraMap ℚ A (p.coeff m)) := by
            rw [IsScalarTower.algebraMap_apply ℚ A (MvPolynomial (Fin L) A), MvPolynomial.algebraMap_eq]
          rw [hC]
          congr 1
          refine Finset.prod_congr rfl fun v hv => ?_
          rw [map_pow, map_pow, map_pow]
          have hvlt : v.2 < R := hp v ((MvPolynomial.mem_vars_iff_mem_support v).mpr ⟨m, hm, hv⟩)
          simp only [ψ, MvPolynomial.aeval_X, ite_eq_left hvlt]
        have hψ_top : ∀ s : Fin L,
            ψ (((MultiHeisenbergVOA.T_poly (𝕜 := ℚ) L)^[R])
              (ren0 (MvPolynomial.esymm (Fin L) ℚ (s.1 + 1)))) = MvPolynomial.X s := by
          intro s
          rw [hlower_eq s, map_add, map_smul, map_sum, hψ_lt (lower s) (hlower_jet s)]
          have hterm : ∀ i : Fin L,
              ψ ((MvPolynomial.rename fun j : Fin L => (j, 0))
                  (MvPolynomial.pderiv i (MvPolynomial.esymm (Fin L) ℚ (s.1 + 1))) *
                MvPolynomial.X (i, R)) =
              MvPolynomial.C (MvPolynomial.C (algebraMap ℚ K ((R.factorial : ℚ)⁻¹))) *
                ∑ m : Fin L,
                  MvPolynomial.C (MvPolynomial.C
                    (ι (MvPolynomial.pderiv i (MvPolynomial.esymm (Fin L) ℚ (s.1 + 1))) * invJ i m)) *
                    (MvPolynomial.X m - MvPolynomial.C (embedK (lower m))) := by
            intro i
            rw [map_mul, hψ_lt _ (JetLt_mono (by omega) (JetLt_rename_zero _)),
              show embedK ((MvPolynomial.rename fun j : Fin L => (j, 0))
                (MvPolynomial.pderiv i (MvPolynomial.esymm (Fin L) ℚ (s.1 + 1)))) =
                MvPolynomial.C (ι (MvPolynomial.pderiv i (MvPolynomial.esymm (Fin L) ℚ (s.1 + 1))))
                from hemb_ren0 _]
            simp only [ψ, MvPolynomial.aeval_X, lt_irrefl, ↓reduceIte, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            simp only [map_mul]; ring
          simp_rw [hterm]
          rw [← Finset.mul_sum, Finset.sum_comm]
          have hcollapse :
              (∑ m : Fin L, ∑ i : Fin L,
                MvPolynomial.C (MvPolynomial.C
                  (ι (MvPolynomial.pderiv i (MvPolynomial.esymm (Fin L) ℚ (s.1 + 1))) * invJ i m)) *
                  (MvPolynomial.X m - MvPolynomial.C (embedK (lower m)))) =
              MvPolynomial.X s - MvPolynomial.C (embedK (lower s)) := by
            rw [Finset.sum_eq_single s]
            · rw [← Finset.sum_mul, ← map_sum, ← map_sum, hinvJ s s, ite_eq_left rfl,
                map_one, map_one, one_mul]
            · intro m _ hms
              rw [← Finset.sum_mul, ← map_sum, ← map_sum, hinvJ s m, ite_eq_right hms.symm,
                map_zero, map_zero, zero_mul]
            · intro hs; exact absurd (Finset.mem_univ s) hs
          have hfact_C : algebraMap ℚ (MvPolynomial (Fin L) A) (R.factorial : ℚ) =
              MvPolynomial.C (MvPolynomial.C (algebraMap ℚ K (R.factorial : ℚ))) := by
            rw [IsScalarTower.algebraMap_apply ℚ A (MvPolynomial (Fin L) A),
              IsScalarTower.algebraMap_apply ℚ K A,
              MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq]
          rw [hcollapse, Algebra.smul_def, hfact_C,
            ← mul_assoc, ← map_mul, ← map_mul, ← map_mul,
            mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero R)),
            map_one, map_one, map_one, one_mul, sub_add_cancel]
        -- Helper: applying `ψ` to any `ren0 D * G = aeval (T^R e_{s+1}) Q` equation.
        have hψ_of_poly : ∀ (D : MvPolynomial (Fin L) ℚ)
            (Q : MvPolynomial (Fin L) (MvPolynomial (Fin L × ℕ) ℚ)),
            (∀ α, JetLt R (Q.coeff α)) →
            ren0 D * G =
              MvPolynomial.aeval (fun s : Fin L =>
                ((MultiHeisenbergVOA.T_poly (𝕜 := ℚ) L)^[R])
                  (ren0 (MvPolynomial.esymm (Fin L) ℚ (s.1 + 1)))) Q →
            ∀ α, MvPolynomial.C (ι D) * (ψ G).coeff α = embedK (Q.coeff α) := by
          intro D Q hQ_jet hQ_eq α
          have hψ_eq := congrArg ψ hQ_eq
          have hLHS : ψ (ren0 D * G) = MvPolynomial.C (MvPolynomial.C (ι D)) * ψ G := by
            rw [map_mul, hψ_lt _ (JetLt_mono (by omega) (JetLt_rename_zero _)), hemb_ren0]
          have hRHS : ψ (MvPolynomial.aeval (fun s : Fin L =>
                ((MultiHeisenbergVOA.T_poly (𝕜 := ℚ) L)^[R])
                  (ren0 (MvPolynomial.esymm (Fin L) ℚ (s.1 + 1)))) Q) =
              MvPolynomial.map embedK.toRingHom Q := by
            classical
            conv_lhs => rw [Q.as_sum]
            conv_rhs => rw [Q.as_sum]
            rw [map_sum, map_sum, map_sum]
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [MvPolynomial.monomial_eq, map_mul, map_mul, map_mul, MvPolynomial.aeval_C,
              Algebra.algebraMap_self, RingHom.id_apply, MvPolynomial.map_C,
              AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hψ_lt _ (hQ_jet β),
              Finsupp.prod, map_prod, map_prod, map_prod]
            congr 1
            refine Finset.prod_congr rfl fun s _ => ?_
            rw [map_pow, map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.map_X, hψ_top s]
          rw [hLHS, hRHS] at hψ_eq
          have hc := congrArg (fun f : MvPolynomial (Fin L) A => f.coeff α) hψ_eq
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map] at hc
          exact hc
        -- Apply `ψ` to `hpoly_k k hk`:
        have hψ_poly_k : ∀ (k : ℕ) (hk : k + 1 < L),
            ∃ (d : ℕ) (Q : MvPolynomial (Fin L) (MvPolynomial (Fin L × ℕ) ℚ)),
              (∀ α, Q.coeff α ∈ adjPairJetSubalg L k hk ∧ JetLt R (Q.coeff α)) ∧
              (∀ α, MvPolynomial.C (ι (D0k_poly k hk ^ d)) * (ψ G).coeff α = embedK (Q.coeff α)) := by
          intro k hk
          obtain ⟨d, Q, hQ_prop, hQ_eq⟩ := hpoly_k k hk
          refine ⟨d, Q, hQ_prop, hψ_of_poly (D0k_poly k hk ^ d) Q (fun α => (hQ_prop α).2) ?_⟩
          rwa [map_pow]
        -- Step C: Apply `rename σ` to `hpoly_k 0 _` BEFORE `ψ`, then cancel
        -- all hyperplane factors of `D0k_poly 0 _ ^ d0`.
        obtain ⟨d0, Q0, hQ0_prop, hQ0_eq⟩ := hpoly_k 0 (by omega)
        have hQ0_ψ : ∀ α, MvPolynomial.C (ι (D0k_poly 0 (by omega) ^ d0)) * (ψ G).coeff α =
            embedK (Q0.coeff α) :=
          hψ_of_poly (D0k_poly 0 (by omega) ^ d0) Q0 (fun α => (hQ0_prop α).2) (by rwa [map_pow])
        have hperm_esymm : ∀ (σ : Equiv.Perm (Fin L)) (s : Fin L),
            MvPolynomial.rename (fun p : Fin L × ℕ => (σ p.1, p.2))
              (((MultiHeisenbergVOA.T_poly (𝕜 := ℚ) L)^[R])
                (ren0 (MvPolynomial.esymm (Fin L) ℚ (s.1 + 1)))) =
            ((MultiHeisenbergVOA.T_poly (𝕜 := ℚ) L)^[R])
              (ren0 (MvPolynomial.esymm (Fin L) ℚ (s.1 + 1))) := by
          intro σ s
          rw [← T_poly_iter_rename]
          congr 1
          have hcomp : MvPolynomial.rename (fun p : Fin L × ℕ => (σ p.1, p.2))
              (ren0 (MvPolynomial.esymm (Fin L) ℚ (s.1 + 1))) =
              ren0 (MvPolynomial.rename σ (MvPolynomial.esymm (Fin L) ℚ (s.1 + 1))) := by
            dsimp only [ren0]; rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename]; rfl
          rw [hcomp, MvPolynomial.esymm_isSymmetric (Fin L) ℚ (s.1 + 1) σ]
        have hperm_Q0_eq : ∀ (σ : Equiv.Perm (Fin L)) (α : Fin L →₀ ℕ),
            ren0 (MvPolynomial.rename σ (D0k_poly 0 (by omega)) ^ d0) * Q0.coeff α =
              ren0 (D0k_poly 0 (by omega) ^ d0) *
                MvPolynomial.rename (fun p : Fin L × ℕ => (σ p.1, p.2)) (Q0.coeff α) := by
          intro σ α
          let renσ : MvPolynomial (Fin L × ℕ) ℚ →ₐ[ℚ] MvPolynomial (Fin L × ℕ) ℚ :=
            MvPolynomial.rename (fun p : Fin L × ℕ => (σ p.1, p.2))
          have hrenσ_ren0 : ∀ q : MvPolynomial (Fin L) ℚ, renσ (ren0 q) = ren0 (MvPolynomial.rename σ q) := by
            intro q; dsimp only [renσ, ren0]; rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename]; rfl
          have hrenσ_G : renσ G = G := rename_perm_eq_of_forall_adjPair hG_adj σ
          have hrenσ_jet : ∀ p : MvPolynomial (Fin L × ℕ) ℚ, JetLt R p → JetLt R (renσ p) := by
            intro p hp v hv
            have hv' := MvPolynomial.vars_rename _ p hv
            rcases Finset.mem_image.mp hv' with ⟨u, hu, rfl⟩
            exact hp u hu
          let Qσ : MvPolynomial (Fin L) (MvPolynomial (Fin L × ℕ) ℚ) :=
            MvPolynomial.map renσ.toRingHom Q0
          have hQσ_coeff : ∀ β, Qσ.coeff β = renσ (Q0.coeff β) := fun β =>
            MvPolynomial.coeff_map renσ.toRingHom Q0 β
          have hQσ_eq : ren0 (MvPolynomial.rename σ (D0k_poly 0 (by omega)) ^ d0) * G =
              MvPolynomial.aeval (fun s : Fin L =>
                ((MultiHeisenbergVOA.T_poly (𝕜 := ℚ) L)^[R])
                  (ren0 (MvPolynomial.esymm (Fin L) ℚ (s.1 + 1)))) Qσ := by
            have h1 := congrArg renσ hQ0_eq
            rw [map_mul, map_pow, hrenσ_ren0, hrenσ_G, ← map_pow] at h1
            refine h1.trans ?_
            classical
            conv_lhs => rw [Q0.as_sum]
            conv_rhs => rw [show Qσ = MvPolynomial.map renσ.toRingHom Q0 from rfl, Q0.as_sum]
            rw [map_sum, map_sum, map_sum, map_sum]
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [MvPolynomial.monomial_eq, map_mul, map_mul, map_mul, map_mul,
              MvPolynomial.map_C, MvPolynomial.aeval_C, MvPolynomial.aeval_C,
              Algebra.algebraMap_self, RingHom.id_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              Finsupp.prod, map_prod, map_prod, map_prod, map_prod]
            congr 1
            refine Finset.prod_congr rfl fun s _ => ?_
            rw [map_pow, map_pow, map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.map_X,
              MvPolynomial.aeval_X, hperm_esymm σ s]
          have hQσ_ψ := hψ_of_poly (MvPolynomial.rename σ (D0k_poly 0 (by omega)) ^ d0) Qσ
            (fun β => by rw [hQσ_coeff]; exact hrenσ_jet _ (hQ0_prop β).2) hQσ_eq α
          rw [hQσ_coeff] at hQσ_ψ
          apply hembedK_inj
          rw [map_mul (f := embedK), map_mul (f := embedK), hemb_ren0, hemb_ren0, ← hQ0_ψ α, ← hQσ_ψ]
          ring
        -- Properties of `e1`: `e1 (ren0 q) = C q`, `e1` maps `JetLt R` to support on `v.2 + 1 < R`, and converse.
        have he1_ren0 : ∀ q : MvPolynomial (Fin L) ℚ, e1 (ren0 q) = MvPolynomial.C q := by
          intro q
          induction q using MvPolynomial.induction_on with
          | C a =>
            rw [show ren0 (MvPolynomial.C a) = MvPolynomial.C a from MvPolynomial.rename_C _ a,
              ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
              IsScalarTower.algebraMap_apply ℚ (MvPolynomial (Fin L) ℚ)
                (MvPolynomial (Fin L × ℕ) (MvPolynomial (Fin L) ℚ)),
              MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq]
          | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
          | mul_X f i hf =>
            rw [map_mul, map_mul, map_mul, hf]
            congr 1
            rw [show ren0 (MvPolynomial.X i) = MvPolynomial.X (i, 0) from MvPolynomial.rename_X _ i]
            change MvPolynomial.sumAlgEquiv ℚ _ _ (MvPolynomial.rename splitEquiv (MvPolynomial.X (i, 0))) =
              MvPolynomial.C (MvPolynomial.X i)
            rw [MvPolynomial.rename_X]
            exact MvPolynomial.sumAlgEquiv_X_inr ℚ _ _ i
        have he1_X_succ : ∀ (i : Fin L) (r : ℕ), e1 (MvPolynomial.X (i, r + 1)) = MvPolynomial.X (i, r) := by
          intro i r
          change MvPolynomial.sumAlgEquiv ℚ _ _ (MvPolynomial.rename splitEquiv (MvPolynomial.X (i, r + 1))) =
            MvPolynomial.X (i, r)
          rw [MvPolynomial.rename_X]
          exact MvPolynomial.sumAlgEquiv_X_inl ℚ _ _ (i, r)
        have he1_jet : ∀ p : MvPolynomial (Fin L × ℕ) ℚ, JetLt R p →
            ∀ μ ∈ (e1 p).support, ∀ v ∈ μ.support, v.2 + 1 < R := by
          classical
          intro p hp
          have hmon : ∀ (m : (Fin L × ℕ) →₀ ℕ) (c : ℚ), (∀ u ∈ m.support, u.2 < R) →
              ∀ μ ∈ (e1 (MvPolynomial.monomial m c)).support, ∀ v ∈ μ.support, v.2 + 1 < R := by
            intro m c hm
            induction m using Finsupp.induction with
            | zero =>
              intro μ hμ v hv
              rw [MvPolynomial.monomial_zero', ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
                IsScalarTower.algebraMap_apply ℚ (MvPolynomial (Fin L) ℚ)
                  (MvPolynomial (Fin L × ℕ) (MvPolynomial (Fin L) ℚ)),
                MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq] at hμ
              have hμ0 : μ = 0 := by
                by_contra hne
                exact MvPolynomial.mem_support_iff.mp hμ (by rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hne)])
              subst hμ0; simp at hv
            | single_add a e ν ha he ihν =>
              have ha_lt : a.2 < R := hm a (by
                rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
                  Finsupp.notMem_support_iff.mp ha, add_zero]; exact he)
              have hν_lt : ∀ u ∈ ν.support, u.2 < R := fun u hu => hm u (by
                have hne : u ≠ a := fun h => ha (h ▸ hu)
                rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne hne, zero_add]
                exact Finsupp.mem_support_iff.mp hu)
              have hsp : MvPolynomial.monomial (Finsupp.single a e + ν) c =
                  (MvPolynomial.X a) ^ e * MvPolynomial.monomial ν c := by
                rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
              rw [hsp, map_mul, map_pow]
              rcases a with ⟨ai, ar⟩
              cases ar with
              | zero =>
                have hX0 : e1 (MvPolynomial.X (ai, 0)) = MvPolynomial.C (MvPolynomial.X ai) := by
                  simpa [ren0] using he1_ren0 (MvPolynomial.X ai)
                rw [hX0, ← map_pow]
                intro μ hμ v hv
                have hμ' : μ ∈ (e1 (MvPolynomial.monomial ν c)).support := by
                  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hμ
                  exact MvPolynomial.mem_support_iff.mpr fun h0 => hμ (by rw [h0, mul_zero])
                exact ihν hν_lt μ hμ' v hv
              | succ r' =>
                rw [he1_X_succ ai r', MvPolynomial.X_pow_eq_monomial]
                intro μ hμ v hv
                rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial_mul'] at hμ
                by_cases hle : Finsupp.single (ai, r') e ≤ μ
                · rw [ite_eq_left hle, one_mul] at hμ
                  have hμ' : μ - Finsupp.single (ai, r') e ∈ (e1 (MvPolynomial.monomial ν c)).support :=
                    MvPolynomial.mem_support_iff.mpr hμ
                  have hsplit : μ = Finsupp.single (ai, r') e + (μ - Finsupp.single (ai, r') e) :=
                    (add_tsub_cancel_of_le hle).symm
                  rw [hsplit] at hv
                  rcases Finset.mem_union.mp (Finsupp.support_add hv) with h1 | h2
                  · have hveq : v = (ai, r') := by
                      by_contra hne
                      exact Finsupp.mem_support_iff.mp h1 (Finsupp.single_eq_of_ne hne)
                    subst hveq; exact ha_lt
                  · exact ihν hν_lt _ hμ' v h2
                · rw [ite_eq_right hle] at hμ; exact absurd rfl hμ
          intro μ hμ v hv
          rw [p.as_sum, map_sum, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hμ
          obtain ⟨m, hm, hm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
          exact hmon m (p.coeff m)
            (fun u hu => hp u ((MvPolynomial.mem_vars_iff_mem_support u).mpr ⟨m, hm, hu⟩))
            μ (MvPolynomial.mem_support_iff.mpr hm_ne) v hv
        have he1_symm_jet : ∀ (μ : (Fin L × ℕ) →₀ ℕ) (q : MvPolynomial (Fin L) ℚ),
            (∀ v ∈ μ.support, v.2 + 1 < R) →
            JetLt R (e1.symm (MvPolynomial.monomial μ q)) := by
          intro μ q hμ
          rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
          have hCq : e1.symm (MvPolynomial.C q) = ren0 q := e1.injective (by simp [he1_ren0])
          rw [hCq]
          refine JetLt_mul (JetLt_mono (by omega) (JetLt_rename_zero q)) ?_
          have hprod_jet : ∀ (s : Finset (Fin L × ℕ)), (∀ v ∈ s, v.2 + 1 < R) →
              JetLt R (∏ v ∈ s, e1.symm (MvPolynomial.X v ^ μ v)) := by
            intro s hs
            classical
            induction s using Finset.induction_on with
            | empty => simpa using JetLt_C R (1 : ℚ)
            | insert a s ha ihs =>
              rw [Finset.prod_insert ha]
              have ha_lt : a.2 + 1 < R := hs a (Finset.mem_insert_self a s)
              have hX : e1.symm (MvPolynomial.X a) = MvPolynomial.X (a.1, a.2 + 1) :=
                e1.injective (by simp [he1_X_succ])
              rw [map_pow, hX]
              have hpow : ∀ n : ℕ, JetLt R ((MvPolynomial.X (a.1, a.2 + 1) : MvPolynomial (Fin L × ℕ) ℚ) ^ n) := by
                intro n; induction n with
                | zero => simpa using JetLt_C R (1 : ℚ)
                | succ n ihn => rw [pow_succ]; exact JetLt_mul ihn (JetLt_X a.1 ha_lt)
              exact JetLt_mul (hpow (μ a)) (ihs fun v hv => hs v (Finset.mem_insert_of_mem hv))
          exact hprod_jet μ.support hμ
        -- Divisibility of every `(e1 (Q0.coeff α)).coeff μ` by `D0k_poly 0 _ ^ d0`:
        have hdvd_Q0 : ∀ (α : Fin L →₀ ℕ) (μ : (Fin L × ℕ) →₀ ℕ),
            (D0k_poly 0 (by omega) ^ d0) ∣ (e1 (Q0.coeff α)).coeff μ := fun α μ =>
          D0k0_dvd_of_perm hL d0 ((e1 (Q0.coeff α)).coeff μ) fun σ =>
            ⟨(e1 (MvPolynomial.rename (fun q : Fin L × ℕ => (σ q.1, q.2)) (Q0.coeff α))).coeff μ, by
              have h1 := congrArg (fun f => (e1 f).coeff μ) (hperm_Q0_eq σ α)
              rw [map_mul, map_mul, he1_ren0, he1_ren0,
                MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul] at h1
              exact h1.symm⟩
        -- Construct the polynomial quotient `g α : MvPolynomial (Fin L × ℕ) ℚ` for every `α`.
        let g (α : Fin L →₀ ℕ) : MvPolynomial (Fin L × ℕ) ℚ :=
          e1.symm (∑ μ ∈ (e1 (Q0.coeff α)).support,
            MvPolynomial.monomial μ (Classical.choose (hdvd_Q0 α μ)))
        have hg_mul : ∀ α, ren0 (D0k_poly 0 (by omega) ^ d0) * g α = Q0.coeff α := by
          intro α
          apply e1.injective
          rw [map_mul, he1_ren0, AlgEquiv.apply_symm_apply, Finset.mul_sum]
          conv_rhs => rw [(e1 (Q0.coeff α)).as_sum]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [MvPolynomial.C_mul_monomial, ← Classical.choose_spec (hdvd_Q0 α μ)]
        have hg_emb : ∀ α, embedK (g α) = (ψ G).coeff α := by
          intro α
          have h1 := congrArg embedK (hg_mul α)
          rw [map_mul, hemb_ren0, ← hQ0_ψ α] at h1
          have hC_ne : (MvPolynomial.C (ι (D0k_poly 0 (by omega) ^ d0)) : A) ≠ 0 := by
            intro h0
            have := MvPolynomial.C_injective _ _ (h0.trans (map_zero _).symm)
            exact pow_ne_zero d0 (D0k_poly_ne_zero (by omega)) (hι_inj (this.trans (map_zero _).symm))
          exact mul_left_cancel₀ hC_ne h1
        have hg_jet : ∀ α, JetLt R (g α) := by
          intro α
          dsimp only [g]
          rw [map_sum]
          refine JetLt_sum _ _ fun μ hμ =>
            he1_symm_jet μ _ (he1_jet (Q0.coeff α) (hQ0_prop α).2 μ hμ)
        -- Step D: Cancel each monic factor of `ren0 (D0k k hk)` from `adjPairJetSubalg L k hk`.
        have hg_adj : ∀ α (k : ℕ) (hk : k + 1 < L), g α ∈ adjPairJetSubalg L k hk := by
          intro α k hk
          obtain ⟨dk, Qk, hQk_prop, hQk_ψ⟩ := hψ_poly_k k hk
          have hmul_k : ren0 (D0k_poly k hk) ^ dk * g α = Qk.coeff α := by
            apply hembedK_inj
            rw [map_mul (f := embedK), map_pow, hemb_ren0, ← map_pow, ← map_pow, hg_emb α, hQk_ψ α]
          exact cancel_D0k_adjPairJetSubalg hk dk (g α) (hmul_k.symm ▸ (hQk_prop α).1)
        -- By IH on jet order `< R`, every `g α ∈ jetEsymmSubalg L`.
        have hg_esymm : ∀ α, g α ∈ jetEsymmSubalg L := fun α =>
          ih (g α) (hg_jet α) (hg_adj α)
        -- Reconstruct `G` by cancelling `ren0 (D0k_poly 0 _ ^ d0) ≠ 0` from `hQ0_eq`.
        let G' : MvPolynomial (Fin L × ℕ) ℚ :=
          ∑ α ∈ Q0.support, g α *
            α.prod fun s e => (((MultiHeisenbergVOA.T_poly (𝕜 := ℚ) L)^[R])
              (ren0 (MvPolynomial.esymm (Fin L) ℚ (s.1 + 1)))) ^ e
        have hG'_eq : G = G' := by
          have hren_D0_ne : ren0 (D0k_poly 0 (by omega) ^ d0) ≠ 0 := by
            intro h0
            have hinj : Function.Injective ren0 :=
              MvPolynomial.rename_injective _ (fun a b hab => (Prod.mk.inj hab).1)
            exact pow_ne_zero d0 (D0k_poly_ne_zero (by omega)) (hinj (h0.trans (map_zero ren0).symm))
          apply mul_left_cancel₀ hren_D0_ne
          rw [map_pow, hQ0_eq]
          conv_lhs => rw [Q0.as_sum]
          rw [map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self,
            RingHom.id_apply, Finsupp.prod, map_prod, ← mul_assoc, ← map_pow, hg_mul α]
          congr 1
          refine Finset.prod_congr rfl fun s _ => ?_
          rw [map_pow, MvPolynomial.aeval_X]
        rw [hG'_eq]
        refine (jetEsymmSubalg L).sum_mem fun α _ =>
          (jetEsymmSubalg L).mul_mem (hg_esymm α)
            ((jetEsymmSubalg L).prod_mem fun s _ => (jetEsymmSubalg L).pow_mem ?_ (α s))
        exact ⟨MvPolynomial.X (s, R), by simp [jetEsymmHom, ren0]⟩
  let R := F.vars.sup Prod.snd + 1
  have hR : JetLt R F := fun v hv => Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hv)
  exact hind R F hR hF

end JetSpaceChevalley

end W1Infinity.Fock
