module

public import W1Infinity.Foundation.MultiHeisenberg
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Miura coefficients and their coproduct
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Fock

open scoped TensorProduct
open W1Infinity.Algebra W1Infinity.VOA

section MultiBosonVOA

namespace MultiHeisenbergVOA

variable {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] {L : ℕ} {κ : 𝕜}

/-- **Quantum Miura Generators $U^{(s)}_L \in \mathcal{H}_{\alpha+1}^{\otimes L}$**: the coefficients on the left in
$$\mathcal{L}^L_1(x) = \prod_{i=0}^{L-1} (\alpha \partial_x - J^{[i]}(x)) =
  \sum_{s=0}^L (-1)^s U^{(s)}_L(x) (\alpha \partial_x)^{L-s}.$$
In Gaiotto, Rapčák and Zhou, arXiv:2309.16929, (3.4), the coefficients $(-1)^s W^{(s)}$ stand on the right, so that
$U^{(s)} = \sum_j (-1)^j \binom{L-s+j}{j} \alpha^j \partial^j W^{(s-j)}$. The definition is by recursion in $L$:
- $U^{(0)}_L = |0\rangle$,
- $U^{(s)}_0 = 0$ for $s \ge 1$,
- $U^{(s)}_{L+1} = \tilde U^{(s)}_L + J^{[0]}_{(-1)} \tilde U^{(s-1)}_L - \alpha \, T \tilde U^{(s-1)}_L$ for $s \ge 1$,
  where $\tilde U = \mathrm{embedSucc}(U)$ has $J^{[i+1]}$ in the place of $J^{[i]}$. -/
def miuraU (α : 𝕜) : (L : ℕ) → ℕ → MultiHeisenbergVOA 𝕜 L (α + 1)
  | _, 0 => vac
  | 0, _ + 1 => 0
  | L + 1, s + 1 =>
    embedSucc (miuraU α L (s + 1)) +
      VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1) (J 0) (embedSucc (miuraU α L s)) -
      α • T (embedSucc (miuraU α L s))

@[simp] theorem miuraU_zero_spin (α : 𝕜) (L : ℕ) : miuraU α L 0 = vac := by
  cases L <;> rfl

@[simp] theorem miuraU_zero_rank (α : 𝕜) (s : ℕ) : miuraU α 0 (s + 1) = 0 := rfl

theorem miuraU_succ_succ (α : 𝕜) (L s : ℕ) :
    miuraU α (L + 1) (s + 1) =
      embedSucc (miuraU α L (s + 1)) +
        VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1) (J 0) (embedSucc (miuraU α L s)) -
        α • T (embedSucc (miuraU α L s)) := rfl

/-- Vanishing above rank: $U^{(s)}_L = 0$ for all $s > L$. -/
theorem miuraU_eq_zero_of_lt (α : 𝕜) : ∀ (L s : ℕ), L < s → miuraU α L s = 0
  | 0, s + 1, _ => rfl
  | L + 1, s + 1, h => by
    rw [miuraU_succ_succ, miuraU_eq_zero_of_lt α L (s + 1) (by omega)]
    by_cases hs : L < s
    · rw [miuraU_eq_zero_of_lt α L s hs]; simp
    · have hL : s = L := by omega
      -- `s = L` means `s + 1 = L + 1`, contradicting `L + 1 < s + 1`.
      omega

/-- Explicit $L = 1$ Miura generator: $U^{(1)}_1 = J^{[0]}$. -/
theorem miuraU_one_one (α : 𝕜) : miuraU α 1 1 = J 0 := by
  rw [miuraU_succ_succ, miuraU_zero_rank, miuraU_zero_spin]
  have hemb0 : embedSucc (κ := α + 1) (0 : MultiHeisenbergVOA 𝕜 0 (α + 1)) = 0 := by
    rw [embedSucc_apply, map_zero]
  have hembv : embedSucc (κ := α + 1) (vac : MultiHeisenbergVOA 𝕜 0 (α + 1)) = vac :=
    renameBosons_vac _
  rw [hemb0, hembv, zero_add (VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1) (J 0) vac),
    T_vac, smul_zero, sub_zero, prod_J]
  rfl

/-- Explicit $L = 2$ spin-1 Miura generator: $U^{(1)}_2 = J^{[0]} + J^{[1]}$. -/
theorem miuraU_two_one (α : 𝕜) : miuraU α 2 1 = J 0 + J 1 := by
  rw [miuraU_succ_succ, miuraU_one_one, miuraU_zero_spin]
  have hemb1 : embedSucc (κ := α + 1) (J (0 : Fin 1)) = J (1 : Fin 2) := renameBosons_J _ _
  have hembv : embedSucc (κ := α + 1) (vac : MultiHeisenbergVOA 𝕜 1 (α + 1)) = vac :=
    renameBosons_vac _
  rw [hemb1, hembv, T_vac, smul_zero, sub_zero, prod_J]
  change J 1 + J 0 = J 0 + J 1
  exact add_comm _ _

/-- Explicit $L = 2$ spin-2 Miura generator: $U^{(2)}_2 = J^{[0]}_{(-1)} J^{[1]} - \alpha T J^{[1]}$. -/
theorem miuraU_two_two (α : 𝕜) :
    miuraU α 2 2 =
      VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1) (J 0) (J 1) - α • T (J 1) := by
  rw [miuraU_succ_succ, miuraU_eq_zero_of_lt α 1 2 (by omega), miuraU_one_one]
  have hemb0 : embedSucc (κ := α + 1) (0 : MultiHeisenbergVOA 𝕜 1 (α + 1)) = 0 := by
    rw [embedSucc_apply, map_zero]
  have hemb1 : embedSucc (κ := α + 1) (J (0 : Fin 1)) = J (1 : Fin 2) := renameBosons_J _ _
  rw [hemb0, hemb1, zero_add]

/-- Explicit value of `miuraU α L s` at $\alpha = 0$: it is literally the elementary symmetric
polynomial $e_s(X_{(0,0)}, \dots, X_{(L-1,0)})$. -/
theorem miuraU_zero_alpha_val (L s : ℕ) :
    (miuraU (𝕜 := 𝕜) 0 L s).val =
      MvPolynomial.rename (fun i : Fin L => (i, 0)) (MvPolynomial.esymm (Fin L) 𝕜 s) := by
  induction L generalizing s with
  | zero =>
    cases s with
    | zero => simp [miuraU, vac_val, MvPolynomial.esymm_zero]
    | succ s =>
      simp only [miuraU_zero_rank, zero_val]
      symm
      have h0 : MvPolynomial.esymm (Fin 0) 𝕜 (s + 1) = 0 := by
        rw [MvPolynomial.esymm, Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty]
      rw [h0, map_zero]
  | succ L ih =>
    cases s with
    | zero => simp [miuraU, vac_val, MvPolynomial.esymm_zero]
    | succ s =>
      rw [miuraU_succ_succ, zero_smul, sub_zero, add_val, prod_J,
        show (-1 : ℤ) = -1 - ((0 : ℕ) : ℤ) by omega, aMode_neg_val,
        embedSucc_apply, embedSucc_apply, renameBosons_val, renameBosons_val, ih (s + 1), ih s]
      simp only [MvPolynomial.rename_rename]
      -- Elementary symmetric polynomial recursion on `Fin (L + 1)`:
      -- `esymm (Fin (L + 1)) (s + 1) = rename Fin.succ (esymm (Fin L) (s +
      -- 1)) + X 0 * rename Fin.succ (esymm (Fin L) s)`.
      have hesymm :
          MvPolynomial.esymm (Fin (L + 1)) 𝕜 (s + 1) =
            MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin L) 𝕜 (s + 1)) +
              MvPolynomial.X 0 * MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin L) 𝕜 s) := by
        rw [MvPolynomial.esymm, MvPolynomial.esymm, MvPolynomial.esymm, map_sum, map_sum,
          Finset.mul_sum]
        -- Partition `powersetCard (s + 1) (univ : Finset (Fin (L + 1)))` by whether `0 ∈ t`.
        let P := Finset.powersetCard (s + 1) (Finset.univ : Finset (Fin (L + 1)))
        rw [← Finset.sum_filter_add_sum_filter_not P (fun t => (0 : Fin (L + 1)) ∉ t)]
        congr 1
        · refine (Finset.sum_nbij (fun t : Finset (Fin L) => t.map ⟨Fin.succ, Fin.succ_injective L⟩)
            ?_ ?_ ?_ ?_).symm
          · intro t ht
            simp only [P, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
              true_and, Finset.card_map, Finset.mem_map, Function.Embedding.coeFn_mk] at ht ⊢
            refine ⟨ht, ?_⟩
            rintro ⟨x, _, hx⟩
            exact Fin.succ_ne_zero x hx
          · intro a _ b _ hab
            exact Finset.map_injective _ hab
          · intro t ht
            simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard,
              Finset.subset_univ, true_and] at ht
            let t' : Finset (Fin L) := t.preimage Fin.succ (fun _ _ _ _ h => Fin.succ_injective L h)
            have hmap : t'.map ⟨Fin.succ, Fin.succ_injective L⟩ = t := by
              ext x
              simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
              constructor
              · rintro ⟨y, hy, rfl⟩; exact Finset.mem_preimage.mp hy
              · intro hx
                cases x using Fin.cases with
                | zero => exact absurd hx ht.2
                | succ y => exact ⟨y, Finset.mem_preimage.mpr hx, rfl⟩
            refine ⟨t', ?_, hmap⟩
            simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and]
            rw [← Finset.card_map ⟨Fin.succ, Fin.succ_injective L⟩, hmap, ht.1]
          · intro t _
            rw [map_prod, Finset.prod_map]
            refine Finset.prod_congr rfl fun x _ => by simp
        · refine (Finset.sum_nbij (fun t : Finset (Fin L) =>
              insert 0 (t.map ⟨Fin.succ, Fin.succ_injective L⟩)) ?_ ?_ ?_ ?_).symm
          · intro t ht
            have h0not : (0 : Fin (L + 1)) ∉ t.map ⟨Fin.succ, Fin.succ_injective L⟩ := by
              simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
              intro x _; exact Fin.succ_ne_zero x
            simp only [P, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
              true_and, not_not, Finset.mem_insert, true_or, and_true,
              Finset.card_insert_of_notMem h0not, Finset.card_map] at ht ⊢
            omega
          · intro a _ b _ hab
            have h0a : (0 : Fin (L + 1)) ∉ a.map ⟨Fin.succ, Fin.succ_injective L⟩ := by
              simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
              intro x _; exact Fin.succ_ne_zero x
            have h0b : (0 : Fin (L + 1)) ∉ b.map ⟨Fin.succ, Fin.succ_injective L⟩ := by
              simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
              intro x _; exact Fin.succ_ne_zero x
            have herase := congrArg (fun u => u.erase 0) hab
            simp only [Finset.erase_insert h0a, Finset.erase_insert h0b] at herase
            exact Finset.map_injective _ herase
          · intro t ht
            simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard,
              Finset.subset_univ, true_and, not_not] at ht
            let t' : Finset (Fin L) :=
              (t.erase 0).preimage Fin.succ (fun _ _ _ _ h => Fin.succ_injective L h)
            have hmap : insert 0 (t'.map ⟨Fin.succ, Fin.succ_injective L⟩) = t := by
              ext x
              simp only [Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
              constructor
              · rintro (rfl | ⟨y, hy, rfl⟩)
                · exact ht.2
                · exact (Finset.mem_erase.mp (Finset.mem_preimage.mp hy)).2
              · intro hx
                cases x using Fin.cases with
                | zero => exact Or.inl rfl
                | succ y =>
                  exact Or.inr ⟨y, Finset.mem_preimage.mpr (Finset.mem_erase.mpr ⟨Fin.succ_ne_zero y, hx⟩), rfl⟩
            have h0not : (0 : Fin (L + 1)) ∉ t'.map ⟨Fin.succ, Fin.succ_injective L⟩ := by
              simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
              intro x _; exact Fin.succ_ne_zero x
            refine ⟨t', ?_, hmap⟩
            simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and]
            have hcard := congrArg Finset.card hmap
            rw [Finset.card_insert_of_notMem h0not, Finset.card_map, ht.1] at hcard
            omega
          · intro t _
            have h0not : (0 : Fin (L + 1)) ∉ t.map ⟨Fin.succ, Fin.succ_injective L⟩ := by
              simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
              intro x _; exact Fin.succ_ne_zero x
            rw [Finset.prod_insert h0not, Finset.prod_map, map_prod]
            congr 1
            refine Finset.prod_congr rfl fun x _ => by simp
      rw [hesymm, map_add, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_rename,
        MvPolynomial.rename_rename]
      rfl

/-- **Miura Coproduct Formula** in $\mathcal{H}_{\alpha+1}^{\otimes (L_1 + L_2)}$: for all $L_1, L_2, s$ and $\alpha$,
$$U^{(s)}_{L_1 + L_2} = \sum_{a + b + r = s} (-1)^r \binom{L_1 - a}{r} \alpha^r \,
  \mathrm{join}\bigl(U^{(a)}_{L_1} \otimes T^r U^{(b)}_{L_2}\bigr),$$
where $\mathrm{join}$ puts the two sets of bosons side by side. This is the coproduct of Procházka, arXiv:1411.7697,
§3.8, with $-J$ for $J$. If the coefficients stand on the right of the derivatives, as in Gaiotto, Rapčák and Zhou,
arXiv:2309.16929, (3.16), the terms are $\binom{L_2 - b}{r} \alpha^r \, T^r W^{(a)}_{L_1} \otimes W^{(b)}_{L_2}$. -/
theorem miuraU_coproduct_eq (α : 𝕜) (L₁ L₂ s : ℕ) :
    miuraU α (L₁ + L₂) s =
      ∑ a ∈ Finset.range (s + 1), ∑ r ∈ Finset.range (s - a + 1),
        ((-1 : 𝕜) ^ r * genChoose ((L₁ : 𝕜) - (a : 𝕜)) r * α ^ r) •
          joinLinear (κ := α + 1) L₁ L₂
            (miuraU α L₁ a ⊗ₜ[𝕜] ((T (L := L₂) (κ := α + 1))^[r]) (miuraU α L₂ (s - a - r))) := by
  -- Prove by induction on `L₁` using `Fin.add_comm` / `L₁ + 1 + L₂ = (L₁ + L₂) + 1`.
  induction L₁ generalizing s with
  | zero =>
    -- At `L₁ = 0`, `miuraU α 0 a = 0` for `a ≥ 1`, and `genChoose 0 r = 0` for `r ≥ 1`.
    rw [Finset.sum_eq_single 0]
    · rw [Nat.sub_zero, Finset.sum_eq_single 0]
      · apply MultiHeisenbergVOA.ext
        simp only [pow_zero, Nat.cast_zero, sub_zero, genChoose_zero_right, mul_one, one_smul,
          Function.iterate_zero_apply, Nat.sub_zero, miuraU_zero_spin, joinLinear_tmul,
          renameBosons_vac, vac_val, one_mul, renameBosons_val]
        have h0 : ∀ n (hn : n = L₂), (miuraU α n s).val =
            MvPolynomial.rename (fun p : Fin L₂ × ℕ => (Fin.cast hn.symm p.1, p.2))
              (miuraU α L₂ s).val := by
          intro n hn; subst hn
          have hid : (fun p : Fin n × ℕ => (Fin.cast rfl p.1, p.2)) = id := by
            funext ⟨i, r⟩; rfl
          rw [hid, MvPolynomial.rename_id, AlgHom.id_apply]
        rw [h0 (0 + L₂) (zero_add L₂)]
        apply congrArg (fun f => MvPolynomial.rename f (miuraU α L₂ s).val)
        funext ⟨i, r⟩; exact Prod.ext (Fin.ext (by simp)) rfl
      · intro r _ hr0
        cases r with
        | zero => exact absurd rfl hr0
        | succ r' =>
          simp only [Nat.cast_zero, sub_zero, genChoose_zero_succ, mul_zero, zero_mul, zero_smul]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ s)) h0
    · intro a _ ha0
      cases a with
      | zero => exact absurd rfl ha0
      | succ a' =>
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [miuraU_zero_rank, TensorProduct.zero_tmul, map_zero, smul_zero]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ s)) h0
  | succ L₁ ih =>
    -- Rewrite `(L₁ + 1) + L₂ = (L₁ + L₂) + 1` via `Nat.succ_add`.
    cases s with
    | zero =>
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, pow_zero,
        Nat.cast_zero, sub_zero, genChoose_zero_right, mul_one, one_smul,
        Function.iterate_zero_apply, miuraU_zero_spin]
      apply MultiHeisenbergVOA.ext
      simp only [joinLinear_tmul, renameBosons_vac, vac_val, mul_one]
    | succ s =>
      -- Step-by-step comparison in `MvPolynomial (Fin ((L₁ + 1) + L₂) × ℕ) 𝕜`.
      -- The equality `(L₁ + 1) + L₂ = (L₁ + L₂) + 1` (`Nat.succ_add`) does not hold by definition,
      -- so the indices of the bosons are renamed through `Fin.cast`.
      apply MultiHeisenbergVOA.ext
      have hLHS :
          (miuraU α (L₁ + 1 + L₂) (s + 1)).val =
            MvPolynomial.rename (fun p : Fin (L₁ + L₂) × ℕ =>
              (Fin.cast (Nat.succ_add L₁ L₂).symm (Fin.succ p.1), p.2))
                (miuraU α (L₁ + L₂) (s + 1)).val +
            MvPolynomial.X (Fin.cast (Nat.succ_add L₁ L₂).symm 0, 0) *
              MvPolynomial.rename (fun p : Fin (L₁ + L₂) × ℕ =>
                (Fin.cast (Nat.succ_add L₁ L₂).symm (Fin.succ p.1), p.2))
                  (miuraU α (L₁ + L₂) s).val -
            α • T_poly (L₁ + 1 + L₂)
              (MvPolynomial.rename (fun p : Fin (L₁ + L₂) × ℕ =>
                (Fin.cast (Nat.succ_add L₁ L₂).symm (Fin.succ p.1), p.2))
                  (miuraU α (L₁ + L₂) s).val) := by
        -- Transport `miuraU_succ_succ` across `Nat.succ_add L₁ L₂ : (L₁ + 1) + L₂ = (L₁ + L₂) + 1`.
        have hcast : ∀ (n m : ℕ) (h : n = m) (k : ℕ),
            (miuraU α n k).val =
              MvPolynomial.rename (fun p : Fin m × ℕ => (Fin.cast h.symm p.1, p.2))
                (miuraU α m k).val := by
          intro n m h k; subst h
          have hid : (fun p : Fin n × ℕ => (Fin.cast rfl p.1, p.2)) = id := by
            funext ⟨i, r⟩; rfl
          rw [hid, MvPolynomial.rename_id, AlgHom.id_apply]
        rw [hcast (L₁ + 1 + L₂) ((L₁ + L₂) + 1) (Nat.succ_add L₁ L₂) (s + 1),
          miuraU_succ_succ, sub_val, add_val, smul_val, prod_J,
          show (-1 : ℤ) = -1 - ((0 : ℕ) : ℤ) by omega, aMode_neg_val, T_val]
        simp_rw [embedSucc_apply, renameBosons_val, map_sub, map_add, map_mul, map_smul,
          MvPolynomial.rename_X, MvPolynomial.rename_rename]
        congr 1
        congr 1
        -- Show `rename (cast h.symm) (T_poly _ q) = T_poly _ (rename (cast h.symm) q)`.
        have hT := congrArg MultiHeisenbergVOA.val
          (renameBosons_T (κ := α + 1) (f := Fin.cast (Nat.succ_add L₁ L₂).symm)
            (embedSucc (miuraU α (L₁ + L₂) s)))
        simpa only [renameBosons_val, T_val, embedSucc_apply, MvPolynomial.rename_rename,
          Nat.succ_eq_add_one, Function.comp_def] using hT
      -- Now substitute the induction hypothesis `ih (s + 1)` and `ih s` into `hLHS`.
      rw [hLHS, ih (s + 1), ih s]
      -- Define shorthand maps for `u ⊗ v` pushed into `MvPolynomial (Fin (L₁ + 1 + L₂) × ℕ) 𝕜`.
      let embL (u : MultiHeisenbergVOA 𝕜 L₁ (α + 1)) : MvPolynomial (Fin (L₁ + 1 + L₂) × ℕ) 𝕜 :=
        MvPolynomial.rename (fun p : Fin L₁ × ℕ =>
          (Fin.castAdd L₂ (Fin.succ p.1), p.2)) u.val
      let embR (v : MultiHeisenbergVOA 𝕜 L₂ (α + 1)) : MvPolynomial (Fin (L₁ + 1 + L₂) × ℕ) 𝕜 :=
        MvPolynomial.rename (fun p : Fin L₂ × ℕ => (Fin.natAdd (L₁ + 1) p.1, p.2)) v.val
      have hjoin_push : ∀ (u : MultiHeisenbergVOA 𝕜 L₁ (α + 1)) (v : MultiHeisenbergVOA 𝕜 L₂ (α + 1)),
          MvPolynomial.rename (fun p : Fin (L₁ + L₂) × ℕ =>
              (Fin.cast (Nat.succ_add L₁ L₂).symm (Fin.succ p.1), p.2))
            (joinLinear (κ := α + 1) L₁ L₂ (u ⊗ₜ[𝕜] v)).val = embL u * embR v := by
        intro u v
        rw [joinLinear_tmul, renameBosons_val, renameBosons_val, map_mul,
          MvPolynomial.rename_rename, MvPolynomial.rename_rename]
        refine congrArg₂ (· * ·) ?_ ?_
        · apply congrArg (fun f => MvPolynomial.rename f u.val)
          funext ⟨i, k⟩; exact Prod.ext (Fin.ext (by simp)) rfl
        · apply congrArg (fun f => MvPolynomial.rename f v.val)
          funext ⟨j, k⟩; exact Prod.ext (Fin.ext (by simp; omega)) rfl
      have hX0 : Fin.cast (Nat.succ_add L₁ L₂).symm (0 : Fin ((L₁ + L₂) + 1)) =
          Fin.castAdd L₂ (0 : Fin (L₁ + 1)) := Fin.ext (by simp)
      rw [hX0]
      -- Simplify `val` of finite sums.
      have hsum_val : ∀ (t : Finset ℕ) (f : ℕ → MultiHeisenbergVOA 𝕜 (L₁ + L₂) (α + 1)),
          (∑ x ∈ t, f x).val = ∑ x ∈ t, (f x).val := fun t f =>
        map_sum (toPolyEquiv (L := L₁ + L₂) (κ := α + 1)) f t
      have hsum_val' : ∀ (t : Finset ℕ) (f : ℕ → MultiHeisenbergVOA 𝕜 (L₁ + 1 + L₂) (α + 1)),
          (∑ x ∈ t, f x).val = ∑ x ∈ t, (f x).val := fun t f =>
        map_sum (toPolyEquiv (L := L₁ + 1 + L₂) (κ := α + 1)) f t
      simp_rw [hsum_val, hsum_val', smul_val, map_sum, map_smul, hjoin_push]
      -- Compute `T_poly` on `embL u * embR v` using Leibniz rule.
      have hT_prod : ∀ (u : MultiHeisenbergVOA 𝕜 L₁ (α + 1)) (v : MultiHeisenbergVOA 𝕜 L₂ (α + 1)),
          T_poly (L₁ + 1 + L₂) (embL u * embR v) = embL (T u) * embR v + embL u * embR (T v) := by
        intro u v
        rw [T_poly_mul]
        have hTL := congrArg MultiHeisenbergVOA.val
          (renameBosons_T (κ := α + 1) (f := fun i : Fin L₁ => Fin.castAdd L₂ (Fin.succ i)) u)
        have hTR := congrArg MultiHeisenbergVOA.val
          (renameBosons_T (κ := α + 1) (f := Fin.natAdd (L₁ + 1)) v)
        simp only [renameBosons_val, T_val] at hTL hTR
        rw [← hTL, ← hTR]
        rfl
      simp_rw [hT_prod, Finset.mul_sum, Finset.smul_sum, smul_add, Finset.sum_add_distrib,
        mul_smul_comm, smul_smul]
      -- Now expand the RHS `miuraU α (L₁ + 1) a` using `miuraU_succ_succ` for `a ≥ 1`.
      have hRHS_expand :
          (∑ a ∈ Finset.range (s + 1 + 1), ∑ r ∈ Finset.range (s + 1 - a + 1),
            ((-1 : 𝕜) ^ r * genChoose (((L₁ + 1 : ℕ) : 𝕜) - (a : 𝕜)) r * α ^ r) •
              (joinLinear (κ := α + 1) (L₁ + 1) L₂
                (miuraU α (L₁ + 1) a ⊗ₜ[𝕜]
                  ((T (L := L₂) (κ := α + 1))^[r]) (miuraU α L₂ (s + 1 - a - r)))).val) =
          -- Split `a = 0` and `a = b + 1`:
          (∑ r ∈ Finset.range (s + 1 + 1),
            ((-1 : 𝕜) ^ r * genChoose (((L₁ + 1 : ℕ) : 𝕜)) r * α ^ r) •
              embR (((T (L := L₂) (κ := α + 1))^[r]) (miuraU α L₂ (s + 1 - r)))) +
          (∑ b ∈ Finset.range (s + 1), ∑ r ∈ Finset.range (s - b + 1),
            ((-1 : 𝕜) ^ r * genChoose ((L₁ : 𝕜) - (b : 𝕜)) r * α ^ r) •
              (embL (miuraU α L₁ (b + 1)) *
                embR (((T (L := L₂) (κ := α + 1))^[r]) (miuraU α L₂ (s - b - r))))) +
          (∑ b ∈ Finset.range (s + 1), ∑ r ∈ Finset.range (s - b + 1),
            ((-1 : 𝕜) ^ r * genChoose ((L₁ : 𝕜) - (b : 𝕜)) r * α ^ r) •
              (MvPolynomial.X (Fin.castAdd L₂ (0 : Fin (L₁ + 1)), 0) * embL (miuraU α L₁ b) *
                embR (((T (L := L₂) (κ := α + 1))^[r]) (miuraU α L₂ (s - b - r))))) -
          (∑ b ∈ Finset.range (s + 1), ∑ r ∈ Finset.range (s - b + 1),
            (α * ((-1 : 𝕜) ^ r * genChoose ((L₁ : 𝕜) - (b : 𝕜)) r * α ^ r)) •
              (embL (T (miuraU α L₁ b)) *
                embR (((T (L := L₂) (κ := α + 1))^[r]) (miuraU α L₂ (s - b - r))))) := by
        rw [Finset.sum_range_succ' (f := fun a => ∑ r ∈ Finset.range (s + 1 - a + 1),
          ((-1 : 𝕜) ^ r * genChoose (((L₁ + 1 : ℕ) : 𝕜) - (a : 𝕜)) r * α ^ r) •
            (joinLinear (κ := α + 1) (L₁ + 1) L₂
              (miuraU α (L₁ + 1) a ⊗ₜ[𝕜]
                ((T (L := L₂) (κ := α + 1))^[r]) (miuraU α L₂ (s + 1 - a - r)))).val)]
        have ha0 :
            (∑ r ∈ Finset.range (s + 1 - 0 + 1),
              ((-1 : 𝕜) ^ r * genChoose (((L₁ + 1 : ℕ) : 𝕜) - ((0 : ℕ) : 𝕜)) r * α ^ r) •
                (joinLinear (κ := α + 1) (L₁ + 1) L₂
                  (miuraU α (L₁ + 1) 0 ⊗ₜ[𝕜]
                    ((T (L := L₂) (κ := α + 1))^[r]) (miuraU α L₂ (s + 1 - 0 - r)))).val) =
            ∑ r ∈ Finset.range (s + 1 + 1),
              ((-1 : 𝕜) ^ r * genChoose (((L₁ + 1 : ℕ) : 𝕜)) r * α ^ r) •
                embR (((T (L := L₂) (κ := α + 1))^[r]) (miuraU α L₂ (s + 1 - r))) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [Nat.sub_zero, Nat.cast_zero, sub_zero, miuraU_zero_spin, joinLinear_tmul,
            renameBosons_vac, vac_val, one_mul, renameBosons_val]; rfl
        rw [ha0]
        have hsucc_term : ∀ (b r : ℕ),
            (joinLinear (κ := α + 1) (L₁ + 1) L₂
              (miuraU α (L₁ + 1) (b + 1) ⊗ₜ[𝕜]
                ((T (L := L₂) (κ := α + 1))^[r]) (miuraU α L₂ (s + 1 - (b + 1) - r)))).val =
            embL (miuraU α L₁ (b + 1)) *
              embR (((T (L := L₂) (κ := α + 1))^[r]) (miuraU α L₂ (s - b - r))) +
            MvPolynomial.X (Fin.castAdd L₂ (0 : Fin (L₁ + 1)), 0) * embL (miuraU α L₁ b) *
              embR (((T (L := L₂) (κ := α + 1))^[r]) (miuraU α L₂ (s - b - r))) -
            α • (embL (T (miuraU α L₁ b)) *
              embR (((T (L := L₂) (κ := α + 1))^[r]) (miuraU α L₂ (s - b - r)))) := by
          intro b r
          rw [joinLinear_tmul, miuraU_succ_succ, renameBosons_val, renameBosons_val,
            sub_val, add_val, smul_val, prod_J,
            show (-1 : ℤ) = -1 - ((0 : ℕ) : ℤ) by omega, aMode_neg_val, T_val]
          simp_rw [embedSucc_apply, renameBosons_val, map_sub, map_add, map_mul, map_smul,
            MvPolynomial.rename_X, MvPolynomial.rename_rename]
          have hTemb := congrArg MultiHeisenbergVOA.val
            (renameBosons_T (κ := α + 1) (f := Fin.succ) (miuraU α L₁ b))
          simp only [renameBosons_val, T_val] at hTemb
          rw [← hTemb, MvPolynomial.rename_rename]
          simp only [sub_mul, add_mul, smul_mul_assoc, Nat.add_sub_add_right]
          rfl
        have hchoose_shift : ∀ b : ℕ, (((L₁ + 1 : ℕ) : 𝕜) - ((b + 1 : ℕ) : 𝕜)) = (L₁ : 𝕜) - (b : 𝕜) := by
          intro b; push_cast; ring
        have hmul_a : ∀ c : 𝕜, c * α = α * c := fun c => mul_comm c α
        have hsplit :
            (∑ b ∈ Finset.range (s + 1), ∑ r ∈ Finset.range (s + 1 - (b + 1) + 1),
              ((-1 : 𝕜) ^ r * genChoose (((L₁ + 1 : ℕ) : 𝕜) - ((b + 1 : ℕ) : 𝕜)) r * α ^ r) •
                (joinLinear (κ := α + 1) (L₁ + 1) L₂
                  (miuraU α (L₁ + 1) (b + 1) ⊗ₜ[𝕜]
                    ((T (L := L₂) (κ := α + 1))^[r]) (miuraU α L₂ (s + 1 - (b + 1) - r)))).val) =
            (∑ b ∈ Finset.range (s + 1), ∑ r ∈ Finset.range (s - b + 1),
              ((-1 : 𝕜) ^ r * genChoose ((L₁ : 𝕜) - (b : 𝕜)) r * α ^ r) •
                (embL (miuraU α L₁ (b + 1)) *
                  embR (((T (L := L₂) (κ := α + 1))^[r]) (miuraU α L₂ (s - b - r))))) +
            (∑ b ∈ Finset.range (s + 1), ∑ r ∈ Finset.range (s - b + 1),
              ((-1 : 𝕜) ^ r * genChoose ((L₁ : 𝕜) - (b : 𝕜)) r * α ^ r) •
                (MvPolynomial.X (Fin.castAdd L₂ (0 : Fin (L₁ + 1)), 0) * embL (miuraU α L₁ b) *
                  embR (((T (L := L₂) (κ := α + 1))^[r]) (miuraU α L₂ (s - b - r))))) -
            (∑ b ∈ Finset.range (s + 1), ∑ r ∈ Finset.range (s - b + 1),
              (α * ((-1 : 𝕜) ^ r * genChoose ((L₁ : 𝕜) - (b : 𝕜)) r * α ^ r)) •
                (embL (T (miuraU α L₁ b)) *
                  embR (((T (L := L₂) (κ := α + 1))^[r]) (miuraU α L₂ (s - b - r))))) := by
          simp_rw [hsucc_term, Nat.add_sub_add_right, hchoose_shift, smul_sub, smul_add,
            Finset.sum_sub_distrib, Finset.sum_add_distrib, smul_smul, hmul_a]
        rw [hsplit]
        abel
      rw [hRHS_expand]
      -- Now match the 4 blocks on LHS and RHS.
      have hpascal : ∀ (x : 𝕜) (r : ℕ),
          genChoose x (r + 1) + genChoose x r = genChoose (x + 1) (r + 1) := fun x r => by
        have h := genChoose_add (𝕜 := 𝕜) x 1 (r + 1)
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero (fun k hk => by
          have hk' : k < r := by rw [Finset.mem_range] at hk; omega
          have hge : 2 ≤ r + 1 - k := by omega
          have h0 : genChoose (1 : 𝕜) (r + 1 - k) = 0 := by
            rw [show (1 : 𝕜) = ((1 : ℕ) : 𝕜) by simp, genChoose_natCast,
              Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
          rw [h0, mul_zero]), zero_add] at h
        simp only [Nat.add_sub_cancel_left, Nat.sub_self, genChoose_one_right,
          genChoose_zero_right, mul_one] at h
        rw [add_comm, ← h]
      -- Unified Pascal identity for any fixed `a ≤ s + 1`:
      have hlayer : ∀ (a : ℕ), a ≤ s + 1 →
          (∑ r ∈ Finset.range (s + 1 - a + 1),
            ((-1 : 𝕜) ^ r * genChoose ((L₁ : 𝕜) - (a : 𝕜)) r * α ^ r) •
              (embL (miuraU α L₁ a) *
                embR (((T (L := L₂) (κ := α + 1))^[r]) (miuraU α L₂ (s + 1 - a - r))))) -
          (if a ≤ s then
            ∑ r ∈ Finset.range (s - a + 1),
              (α * ((-1 : 𝕜) ^ r * genChoose ((L₁ : 𝕜) - (a : 𝕜)) r * α ^ r)) •
                (embL (miuraU α L₁ a) *
                  embR (T (((T (L := L₂) (κ := α + 1))^[r]) (miuraU α L₂ (s - a - r)))))
           else 0) =
          ∑ r ∈ Finset.range (s + 1 - a + 1),
            ((-1 : 𝕜) ^ r * genChoose ((L₁ : 𝕜) - (a : 𝕜) + 1) r * α ^ r) •
              (embL (miuraU α L₁ a) *
                embR (((T (L := L₂) (κ := α + 1))^[r]) (miuraU α L₂ (s + 1 - a - r)))) := by
        intro a ha
        by_cases has : a ≤ s
        · rw [ite_eq_left has]
          have hsub1 : s + 1 - a = (s - a) + 1 := by omega
          rw [hsub1, Finset.sum_range_succ' (f := fun r =>
              ((-1 : 𝕜) ^ r * genChoose ((L₁ : 𝕜) - (a : 𝕜)) r * α ^ r) •
                (embL (miuraU α L₁ a) *
                  embR (((T (L := L₂) (κ := α + 1))^[r]) (miuraU α L₂ (s - a + 1 - r))))),
            Finset.sum_range_succ' (f := fun r =>
              ((-1 : 𝕜) ^ r * genChoose ((L₁ : 𝕜) - (a : 𝕜) + 1) r * α ^ r) •
                (embL (miuraU α L₁ a) *
                  embR (((T (L := L₂) (κ := α + 1))^[r]) (miuraU α L₂ (s - a + 1 - r)))))]
          simp only [pow_zero, genChoose_zero_right, mul_one, one_smul]
          rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun r _ => ?_
          have hiter : T (((T (L := L₂) (κ := α + 1))^[r]) (miuraU α L₂ (s - a - r))) =
              ((T (L := L₂) (κ := α + 1))^[r + 1]) (miuraU α L₂ (s - a + 1 - (r + 1))) := by
            rw [Nat.add_sub_add_right, Function.iterate_succ_apply']
          rw [hiter, ← sub_smul]
          congr 1
          rw [← hpascal ((L₁ : 𝕜) - (a : 𝕜)) r, pow_succ, pow_succ]
          ring
        · have heq : a = s + 1 := by omega
          subst heq
          simp only [has, ↓reduceIte, sub_zero, Nat.sub_self, Nat.zero_add, Finset.range_one,
            Finset.sum_singleton, pow_zero, genChoose_zero_right, mul_one, one_smul]
      -- Split the `a`-sum on LHS using `hlayer`.
      have hLHS_collapse :
          (∑ a ∈ Finset.range (s + 1 + 1), ∑ r ∈ Finset.range (s + 1 - a + 1),
            ((-1 : 𝕜) ^ r * genChoose ((L₁ : 𝕜) - (a : 𝕜)) r * α ^ r) •
              (embL (miuraU α L₁ a) *
                embR (((T (L := L₂) (κ := α + 1))^[r]) (miuraU α L₂ (s + 1 - a - r))))) -
          (∑ a ∈ Finset.range (s + 1), ∑ r ∈ Finset.range (s - a + 1),
            (α * ((-1 : 𝕜) ^ r * genChoose ((L₁ : 𝕜) - (a : 𝕜)) r * α ^ r)) •
              (embL (miuraU α L₁ a) *
                embR (T (((T (L := L₂) (κ := α + 1))^[r]) (miuraU α L₂ (s - a - r)))))) =
          ∑ a ∈ Finset.range (s + 1 + 1), ∑ r ∈ Finset.range (s + 1 - a + 1),
            ((-1 : 𝕜) ^ r * genChoose ((L₁ : 𝕜) - (a : 𝕜) + 1) r * α ^ r) •
              (embL (miuraU α L₁ a) *
                embR (((T (L := L₂) (κ := α + 1))^[r]) (miuraU α L₂ (s + 1 - a - r)))) := by
        have hext :
            (∑ a ∈ Finset.range (s + 1), ∑ r ∈ Finset.range (s - a + 1),
              (α * ((-1 : 𝕜) ^ r * genChoose ((L₁ : 𝕜) - (a : 𝕜)) r * α ^ r)) •
                (embL (miuraU α L₁ a) *
                  embR (T (((T (L := L₂) (κ := α + 1))^[r]) (miuraU α L₂ (s - a - r)))))) =
            ∑ a ∈ Finset.range (s + 1 + 1),
              if a ≤ s then
                ∑ r ∈ Finset.range (s - a + 1),
                  (α * ((-1 : 𝕜) ^ r * genChoose ((L₁ : 𝕜) - (a : 𝕜)) r * α ^ r)) •
                    (embL (miuraU α L₁ a) *
                      embR (T (((T (L := L₂) (κ := α + 1))^[r]) (miuraU α L₂ (s - a - r)))))
              else 0 := by
          symm
          rw [Finset.sum_range_succ, ite_eq_right (by omega), add_zero]
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))]
        rw [hext, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a ha =>
          hlayer a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
      -- Split `a = 0` and `a = b + 1` in the collapsed sum.
      have hsplit_col :
          (∑ a ∈ Finset.range (s + 1 + 1), ∑ r ∈ Finset.range (s + 1 - a + 1),
            ((-1 : 𝕜) ^ r * genChoose ((L₁ : 𝕜) - (a : 𝕜) + 1) r * α ^ r) •
              (embL (miuraU α L₁ a) *
                embR (((T (L := L₂) (κ := α + 1))^[r]) (miuraU α L₂ (s + 1 - a - r))))) =
          (∑ r ∈ Finset.range (s + 1 + 1),
            ((-1 : 𝕜) ^ r * genChoose (((L₁ + 1 : ℕ) : 𝕜)) r * α ^ r) •
              embR (((T (L := L₂) (κ := α + 1))^[r]) (miuraU α L₂ (s + 1 - r)))) +
          (∑ b ∈ Finset.range (s + 1), ∑ r ∈ Finset.range (s - b + 1),
            ((-1 : 𝕜) ^ r * genChoose ((L₁ : 𝕜) - (b : 𝕜)) r * α ^ r) •
              (embL (miuraU α L₁ (b + 1)) *
                embR (((T (L := L₂) (κ := α + 1))^[r]) (miuraU α L₂ (s - b - r))))) := by
        rw [Finset.sum_range_succ' (f := fun a => ∑ r ∈ Finset.range (s + 1 - a + 1),
          ((-1 : 𝕜) ^ r * genChoose ((L₁ : 𝕜) - (a : 𝕜) + 1) r * α ^ r) •
            (embL (miuraU α L₁ a) *
              embR (((T (L := L₂) (κ := α + 1))^[r]) (miuraU α L₂ (s + 1 - a - r)))))]
        rw [add_comm (∑ k ∈ Finset.range (s + 1), _)]
        congr 1
        · refine Finset.sum_congr rfl fun r _ => ?_
          simp only [Nat.sub_zero, Nat.cast_zero, sub_zero, miuraU_zero_spin]
          have h1 : embL (vac (L := L₁) (κ := α + 1)) = 1 := by simp [embL, vac_val]
          rw [h1, one_mul, Nat.cast_succ]
        · refine Finset.sum_congr rfl fun b _ => ?_
          simp only [Nat.add_sub_add_right]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [show (L₁ : 𝕜) - ((b + 1 : ℕ) : 𝕜) + 1 = (L₁ : 𝕜) - (b : 𝕜) by push_cast; ring]
      -- Assemble all four blocks cleanly.
      have hrearr :
          ∀ A B C D : MvPolynomial (Fin (L₁ + 1 + L₂) × ℕ) 𝕜,
            A + B - (C + D) = (A - D) + B - C := fun _ _ _ _ => by abel
      have hgoal :
          (∑ a ∈ Finset.range (s + 1 + 1), ∑ r ∈ Finset.range (s + 1 - a + 1),
              ((-1 : 𝕜) ^ r * genChoose ((L₁ : 𝕜) - (a : 𝕜)) r * α ^ r) •
                (embL (miuraU α L₁ a) *
                  embR (((T (L := L₂) (κ := α + 1))^[r]) (miuraU α L₂ (s + 1 - a - r))))) +
            (∑ a ∈ Finset.range (s + 1), ∑ r ∈ Finset.range (s - a + 1),
              ((-1 : 𝕜) ^ r * genChoose ((L₁ : 𝕜) - (a : 𝕜)) r * α ^ r) •
                (MvPolynomial.X (Fin.castAdd L₂ (0 : Fin (L₁ + 1)), 0) * embL (miuraU α L₁ a) *
                  embR (((T (L := L₂) (κ := α + 1))^[r]) (miuraU α L₂ (s - a - r))))) -
            ((∑ a ∈ Finset.range (s + 1), ∑ r ∈ Finset.range (s - a + 1),
                (α * ((-1 : 𝕜) ^ r * genChoose ((L₁ : 𝕜) - (a : 𝕜)) r * α ^ r)) •
                  (embL (T (miuraU α L₁ a)) *
                    embR (((T (L := L₂) (κ := α + 1))^[r]) (miuraU α L₂ (s - a - r))))) +
              (∑ a ∈ Finset.range (s + 1), ∑ r ∈ Finset.range (s - a + 1),
                (α * ((-1 : 𝕜) ^ r * genChoose ((L₁ : 𝕜) - (a : 𝕜)) r * α ^ r)) •
                  (embL (miuraU α L₁ a) *
                    embR (T (((T (L := L₂) (κ := α + 1))^[r]) (miuraU α L₂ (s - a - r))))))) =
          (∑ r ∈ Finset.range (s + 1 + 1),
              ((-1 : 𝕜) ^ r * genChoose (((L₁ + 1 : ℕ) : 𝕜)) r * α ^ r) •
                embR (((T (L := L₂) (κ := α + 1))^[r]) (miuraU α L₂ (s + 1 - r)))) +
            (∑ b ∈ Finset.range (s + 1), ∑ r ∈ Finset.range (s - b + 1),
              ((-1 : 𝕜) ^ r * genChoose ((L₁ : 𝕜) - (b : 𝕜)) r * α ^ r) •
                (embL (miuraU α L₁ (b + 1)) *
                  embR (((T (L := L₂) (κ := α + 1))^[r]) (miuraU α L₂ (s - b - r))))) +
            (∑ b ∈ Finset.range (s + 1), ∑ r ∈ Finset.range (s - b + 1),
              ((-1 : 𝕜) ^ r * genChoose ((L₁ : 𝕜) - (b : 𝕜)) r * α ^ r) •
                (MvPolynomial.X (Fin.castAdd L₂ (0 : Fin (L₁ + 1)), 0) * embL (miuraU α L₁ b) *
                  embR (((T (L := L₂) (κ := α + 1))^[r]) (miuraU α L₂ (s - b - r))))) -
            (∑ b ∈ Finset.range (s + 1), ∑ r ∈ Finset.range (s - b + 1),
              (α * ((-1 : 𝕜) ^ r * genChoose ((L₁ : 𝕜) - (b : 𝕜)) r * α ^ r)) •
                (embL (T (miuraU α L₁ b)) *
                  embR (((T (L := L₂) (κ := α + 1))^[r]) (miuraU α L₂ (s - b - r))))) := by
        rw [hrearr, hLHS_collapse, hsplit_col]
      simp_rw [← mul_assoc (MvPolynomial.X (Fin.castAdd L₂ (0 : Fin (L₁ + 1)), 0))]
      exact hgoal

end MultiHeisenbergVOA

end MultiBosonVOA

end W1Infinity.Fock
