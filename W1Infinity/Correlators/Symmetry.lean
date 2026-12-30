module

public import W1Infinity.Correlators.Miura

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Correlators in different orders

The sphere correlators are invariant under simultaneous permutations of the points and the fields
(`W1Inf.sphereCor_perm`). Hence the correlators of the same fields in different orders are the expansions of one
rational function in different regions (`W1Inf.cor_tgen_perm`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools W1Infinity.Fock VertexSuperAlgebra

/-! ### Relabeling of families -/

section Relabel

variable {A : Type*} [CommRing A] {n : ℕ}

/-- The hafnian of a symmetric matrix does not depend on the labels of the points. -/
theorem haf_relabel {c : Fin n → Fin n → A} (hc : ∀ i j, c i j = c j i) (σ : Equiv.Perm (Fin n))
    (χ : Fin n → Bool) : haf (fun i j => c (σ i) (σ j)) (fun i => χ (σ i)) = haf c χ := by
  have hc' : ∀ i j, (fun i j => c (σ i) (σ j)) i j = (fun i j => c (σ i) (σ j)) j i := fun i j => hc _ _
  rw [haf_eq_sum hc, haf_eq_sum hc']
  obtain ⟨m, hm⟩ : ∃ m, (Finset.univ.filter fun i => χ i = true).card = m := ⟨_, rfl⟩
  induction m using Nat.strong_induction_on generalizing χ with
  | _ m ih =>
    by_cases h : ∀ i, χ i = false
    · rw [← haf_eq_sum hc, ← haf_eq_sum hc', haf_of_false _ h, haf_of_false _ fun i => h (σ i)]
    · push Not at h
      obtain ⟨a, ha⟩ := h
      have ha' : χ a = true := by simpa using ha
      have ha'' : (fun i => χ (σ i)) (σ.symm a) = true := by
        change χ (σ (σ.symm a)) = true
        rw [Equiv.apply_symm_apply]; exact ha'
      rw [sum_matchings_expand hc ha', sum_matchings_expand (χ := fun i => χ (σ i)) hc' ha'']
      refine Fintype.sum_equiv σ _ _ fun j => ?_
      have hj : (χ (σ j) = true ∧ j ≠ σ.symm a) ↔ (χ (σ j) = true ∧ σ j ≠ a) := by
        rw [ne_eq, ne_eq, Equiv.eq_symm_apply]
      by_cases h1 : χ (σ j) = true ∧ σ j ≠ a
      · rw [ite_eq_left h1, ite_eq_left (hj.mpr h1), Equiv.apply_symm_apply]
        congr 1
        have e : Function.update (Function.update (fun i => χ (σ i)) (σ.symm a) false) j false =
            fun i => Function.update (Function.update χ a false) (σ j) false (σ i) := by
          funext i
          by_cases h2 : i = j
          · subst h2; rw [Function.update_self, Function.update_self]
          · rw [Function.update_of_ne h2, Function.update_of_ne fun h3 => h2 (σ.injective h3)]
            by_cases h3 : i = σ.symm a
            · subst h3
              rw [Function.update_self, Equiv.apply_symm_apply, Function.update_self]
            · rw [Function.update_of_ne h3, Function.update_of_ne fun h4 => h3 ((Equiv.eq_symm_apply σ).mpr h4)]
        rw [e]
        refine ih _ ?_ _ rfl
        rw [← hm]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi => ?_, fun h3 => ?_⟩)
        · have h4 := (Finset.mem_filter.mp hi).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
          by_cases hij : i = σ j
          · rw [hij]; exact h1.1
          · rw [Function.update_of_ne hij] at h4
            by_cases hia : i = a
            · rw [hia]; exact ha'
            · rwa [Function.update_of_ne hia] at h4
        · have h4 : σ j ∈ Finset.univ.filter fun i =>
              Function.update (Function.update χ a false) (σ j) false i = true :=
            h3 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1⟩
          have h5 := (Finset.mem_filter.mp h4).2
          rw [Function.update_self] at h5
          exact Bool.false_ne_true h5
      · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 (hj.mp h2)]

/-- Relabeling of the indices of a family. -/
def relabel (σ : Equiv.Perm (Fin n)) (G : (Fin n → ℕ) → A) (s : Fin n → ℕ) : A := G fun i => s (σ.symm i)

omit [CommRing A] in
theorem relabel_apply_comp (σ : Equiv.Perm (Fin n)) (G : (Fin n → ℕ) → A) (s : Fin n → ℕ) :
    relabel σ G (fun i => s (σ i)) = G s := by
  unfold relabel
  congr 1
  funext i
  change s (σ (σ.symm i)) = s i
  rw [Equiv.apply_symm_apply]

theorem lowerAt_relabel (σ : Equiv.Perm (Fin n)) (i : Fin n) (G : (Fin n → ℕ) → A) :
    lowerAt i (relabel σ G) = relabel σ (lowerAt (σ i) G) := by
  funext s
  unfold relabel
  rw [lowerAt_apply, lowerAt_apply, Equiv.symm_apply_apply]
  split
  · rfl
  · congr 1
    funext j
    by_cases h : j = σ i
    · subst h; rw [Equiv.symm_apply_apply, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne h, Function.update_of_ne fun h' => h ((Equiv.symm_apply_eq σ).mp h')]

variable {der : Fin n → A →+ A} {q : A}

theorem stepAt_relabel (σ : Equiv.Perm (Fin n)) (χ : Fin n → Bool) (i : Fin n) (G : (Fin n → ℕ) → A) :
    firstOrderStepAt (fun i => der (σ i)) q (fun i => χ (σ i)) i (relabel σ G) =
      relabel σ (firstOrderStepAt der q χ (σ i) G) := by
  unfold firstOrderStepAt
  split
  · exact lowerAt_relabel σ i G
  · funext s
    rw [derivAt_apply, lowerAt_relabel]
    rfl

theorem steps_relabel (σ : Equiv.Perm (Fin n)) (χ : Fin n → Bool) (G : (Fin n → ℕ) → A) :
    ∀ l : List (Fin n), firstOrderSteps (fun i => der (σ i)) q (fun i => χ (σ i)) l (relabel σ G) =
      relabel σ (firstOrderSteps der q χ (l.map σ) G)
  | [] => rfl
  | i :: l => by rw [firstOrderSteps_cons, steps_relabel σ χ G l, stepAt_relabel, List.map_cons, firstOrderSteps_cons]

/-- Lowering two indices commutes. -/
theorem lowerAt_comm (i j : Fin n) (G : (Fin n → ℕ) → A) :
    lowerAt i (lowerAt j G) = lowerAt j (lowerAt i G) := by
  by_cases hij : i = j
  · rw [hij]
  · funext s
    rw [lowerAt_apply, lowerAt_apply, lowerAt_apply, lowerAt_apply, Function.update_of_ne (Ne.symm hij),
      Function.update_of_ne hij, Function.update_comm (Ne.symm hij)]
    by_cases h1 : s i = 0 <;> by_cases h2 : s j = 0 <;> simp [h1, h2]

variable (hder : ∀ i j a, der i (der j a) = der j (der i a)) (hq : ∀ i a, der i (q * a) = q * der i a)

theorem lowerAt_derivAt (i j : Fin n) (G : (Fin n → ℕ) → A) :
    lowerAt i (derivAt der q j G) = derivAt der q j (lowerAt i G) := by
  funext s
  rw [derivAt_apply, lowerAt_comm, lowerAt_apply, lowerAt_apply, lowerAt_apply]
  split
  · rw [map_zero, mul_zero, sub_zero]
  · rw [derivAt_apply]

include hder hq in
theorem stepAt_comm (χ : Fin n → Bool) (i j : Fin n) (G : (Fin n → ℕ) → A) :
    firstOrderStepAt der q χ i (firstOrderStepAt der q χ j G) =
      firstOrderStepAt der q χ j (firstOrderStepAt der q χ i G) := by
  unfold firstOrderStepAt
  by_cases h1 : χ i = true <;> by_cases h2 : χ j = true
  · rw [ite_eq_left h1, ite_eq_left h2]; exact lowerAt_comm i j G
  · rw [ite_eq_left h1, ite_eq_right h2]; exact lowerAt_derivAt i j G
  · rw [ite_eq_right h1, ite_eq_left h2]; exact (lowerAt_derivAt j i G).symm
  · rw [ite_eq_right h1, ite_eq_right h2]
    funext s
    rw [derivAt_apply, derivAt_apply, derivAt_apply, derivAt_apply, lowerAt_derivAt, lowerAt_derivAt,
      derivAt_apply, derivAt_apply, map_sub, map_sub, hq, hq, hder i j, lowerAt_comm i j]
    ring

include hder hq in
/-- If the `∂ᵢ` commute with each other and with multiplication by `q`, the order of the steps does not matter. -/
theorem steps_perm (χ : Fin n → Bool) (G : (Fin n → ℕ) → A) {l l' : List (Fin n)} (h : l.Perm l') :
    firstOrderSteps der q χ l G = firstOrderSteps der q χ l' G := by
  induction h with
  | nil => rfl
  | cons i _ ih => rw [firstOrderSteps_cons, firstOrderSteps_cons, ih]
  | swap i j l =>
      rw [firstOrderSteps_cons, firstOrderSteps_cons, firstOrderSteps_cons, firstOrderSteps_cons, stepAt_comm hder hq]
  | trans _ _ ih ih' => exact ih.trans ih'

include hder hq in
theorem wickOp_relabel (σ : Equiv.Perm (Fin n)) {c : Fin n → Fin n → A} (hc : ∀ i j, c i j = c j i) (p : A)
    (G : (Fin n → ℕ) → A) :
    wickOp (fun i => der (σ i)) (fun i j => c (σ i) (σ j)) p q (relabel σ G) =
      relabel σ (wickOp der c p q G) := by
  funext s
  change _ = wickOp der c p q G fun i => s (σ.symm i)
  rw [wickOp_apply, wickOp_apply]
  refine (Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl Bool)) _ _ fun χ => ?_).symm
  have e : (Equiv.arrowCongr σ.symm (Equiv.refl Bool)) χ = fun i => χ (σ i) := by
    funext i
    rfl
  have hc' : ∀ i j, (fun i j => -p * c i j) i j = (fun i j => -p * c i j) j i := fun i j => by
    change -p * c i j = -p * c j i
    rw [hc]
  have hl : ((List.finRange n).map σ).Perm (List.finRange n) := by
    refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map σ.injective) (List.nodup_finRange n)).mpr
      fun i => ⟨fun _ => List.mem_finRange i, fun _ => List.mem_map.mpr ⟨σ.symm i, List.mem_finRange _, ?_⟩⟩
    exact σ.apply_symm_apply i
  rw [e, haf_relabel hc' σ χ, steps_relabel, steps_perm hder hq χ G hl]
  rfl

include hder hq in
theorem nilPow_relabel (σ : Equiv.Perm (Fin n)) {c : Fin n → Fin n → A} (hc : ∀ i j, c i j = c j i) (p : A) :
    ∀ k : ℕ, nilPow (fun i => der (σ i)) (fun i j => c (σ i) (σ j)) p q k = relabel σ (nilPow der c p q k)
  | 0 => funext fun s => by
    change (if s = 0 then (1 : A) else 0) = if (fun i => s (σ.symm i)) = 0 then 1 else 0
    have h : s = 0 ↔ (fun i => s (σ.symm i)) = 0 := by
      constructor
      · rintro rfl; rfl
      · intro h
        funext i
        have h1 : s (σ.symm (σ i)) = 0 := congrFun h (σ i)
        rwa [Equiv.symm_apply_apply] at h1
    simp only [h]
  | k + 1 => by
    rw [nilPow, nilPow_relabel σ hc p k, wickOp_relabel hder hq σ hc p]
    rfl

include hder hq in
/-- If `c` is symmetric and the `∂ᵢ` commute with each other and with `q`, relabeling the points preserves `wickPow`. -/
theorem wickPow_relabel {R : Type*} [CommRing R] [Algebra ℚ R] (f : R →+* A) (σ : Equiv.Perm (Fin n))
    {c : Fin n → Fin n → A} (hc : ∀ i j, c i j = c j i) (p : A) (lam : R) (s : Fin n → ℕ) :
    wickPow f (fun i => der (σ i)) (fun i j => c (σ i) (σ j)) p q lam (fun i => s (σ i)) =
      wickPow f der c p q lam s := by
  unfold wickPow
  rw [Equiv.sum_comp σ s]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [nilPow_relabel hder hq σ hc p k, relabel_apply_comp]

end Relabel

/-! ### Sphere correlators -/

namespace W1Inf

universe u

variable {R : Type u} [CommRing R] [Algebra ℚ R] {n : ℕ}

/-- **The sphere correlators are symmetric** under simultaneous permutations of the points and the fields. The
automorphism `permAct σ` of the ring of rational functions maps `xᵢ` to `x_{σ i}`. -/
theorem sphereCor_perm (ε₁ ε₂ ψ : R) (σ : Equiv.Perm (Fin n)) (s : Fin n → ℕ) :
    ConfigRing.permAct σ (sphereCor ε₁ ε₂ ψ fun i => s (σ i)) = sphereCor ε₁ ε₂ ψ s := by
  let f : ConfigRing n R →+* ConfigRing n R := (ConfigRing.permAct (𝕜 := R) σ).toRingEquiv.toRingHom
  have hf : ∀ r : R, f (algebraMap R _ r) = algebraMap R _ (RingHom.id R r) := fun r =>
    (ConfigRing.permAct (𝕜 := R) σ).commutes r
  have h1 := map_wickPow f (der := ratDeriv) (der' := fun i => ratDeriv (σ i))
    (fun i a => ConfigRing.permAct_pderiv σ i a) (RingHom.id R) (algebraMap R (ConfigRing n R))
    (algebraMap R (ConfigRing n R)) hf (fun i j => ConfigRing.invDiff0 i j ^ 2)
    (algebraMap R _ (ε₁ * ε₂)) (algebraMap R _ (eps₃ ε₁ ε₂)) (lamOf ε₁ ε₂ ψ) (fun i => s (σ i))
  have hc : (fun i j : Fin n => f (ConfigRing.invDiff0 i j ^ 2)) =
      fun i j => (fun i j : Fin n => ConfigRing.invDiff0 (𝕜 := R) i j ^ 2) (σ i) (σ j) := by
    funext i j
    rw [map_pow]
    exact congrArg (· ^ 2) (ConfigRing.permAct_invDiff0 σ i j)
  rw [hf, hf, hc] at h1
  refine h1.trans ?_
  refine wickPow_relabel (fun i j a => ConfigRing.pderiv_comm i j a) (fun i a => ?_)
    (algebraMap R (ConfigRing n R)) σ (c := fun i j => ConfigRing.invDiff0 i j ^ 2) (fun i j => ?_) _ _ s
  · change ConfigRing.pderiv i (algebraMap R _ _ * a) = _ * ConfigRing.pderiv i a
    rw [← Algebra.smul_def, map_smul, Algebra.smul_def]
  · rw [ConfigRing.invDiff0_swap i j, neg_sq]

/-- **Correlators in different orders.** The correlator of the fields `tgen (s (σ 0)), tgen (s (σ 1)), …`, the first one
acting first, is the expansion in `|x₀| < |x₁| < ⋯` of the rational function `sphereCor s` with `x_{σ i}` replaced by
`xᵢ`. So the correlators of the same fields in all orders are expansions of one rational function. -/
theorem cor_tgen_perm (ε₁ ε₂ ψ : R) (σ : Equiv.Perm (Fin n)) (s : Fin n → ℕ) :
    cor (vacCoeff R ε₁ ε₂ ψ) (fun i => tgen ε₁ ε₂ ψ (s (σ i))) (vac (𝕜 := R)) =
      expand R n (ConfigRing.permAct σ⁻¹ (sphereCor ε₁ ε₂ ψ s)) := by
  rw [cor_tgen ε₁ ε₂ ψ fun i => s (σ i), ← sphereCor_perm ε₁ ε₂ ψ σ s, ← ConfigRing.permAct_mul,
    inv_mul_cancel, ConfigRing.permAct_one]

end W1Inf

end W1Infinity
