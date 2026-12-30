module

public import W1Infinity.Construction.PairJets
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The linear system for the highest jets of an adjacent pair

The notation is that of `W1Infinity.Construction.PairJets`: `T` is the derivation `T x_{i,r} = (r+1) x_{i,r+1}` on the
polynomials over `ℚ`, `x_i` is `x_{i,0}`, the jets of `q` are the polynomials `Tʳ q`, and `B_k` is the algebra generated
by the jets of `s₁ = x_k + x_{k+1}` and `s₂ = x_k x_{k+1}` and by the variables `x_{j,r}` with `j ≠ k, k + 1`. This file
expresses the generators `T^R s₁`, `T^R s₂` and `x_{j,R}` by the jets `T^R e_1, …, T^R e_L` of the elementary symmetric
polynomials.

* `T_poly_mem_adjPairJetSubalg`: `B_k` is closed under `T`.
* `adjPair_solve_top_jet`: let `k + 1 < L` and `R ≥ 1`, and let `j`, `a`, `b` run over the indices different from `k`
  and `k + 1` in the product

  `D_k = ∏_j (x_j - x_k)(x_j - x_{k+1}) ∏_{a<b} (x_b - x_a)`.

  Put `g_k = T^R s₁`, `g_{k+1} = T^R s₂`, and `g_i = x_{i,R}` for the other `i`. Then there are elements `N_{i,s}` and
  `M_s` of `B_k`, `1 ≤ s ≤ L`, which contain only variables `x_{i,r}` with `r < R`, such that
  `D_k g_i = ∑_s N_{i,s} (T^R e_s - M_s)` for all `i`.

The element `D_k` lies in `B_k`, because it is a polynomial in `s₁`, `s₂` and the `x_j`. This is the reason to solve for
the generators `g_i` and not for the variables `x_{i,R}`: the determinant of the second system has the additional factor
`x_{k+1} - x_k`, which does not lie in `B_k`.

In the proof `T^R e_s` is written as a linear combination of the `g_i` plus terms with variables `x_{i,r}`, `r < R`,
only. The matrix of this system has an inverse up to the factor `D_k`. It is constructed by interpolation at the points
`z = -x_j` and by division by the monic polynomial `∏_j (z + x_j)`, so that its entries lie in `B_k`
(`mem_of_monic_mul_mem`, `VertexAlgebraTools.Algebra.MonicDivision`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Fock

open VertexAlgebraTools

open scoped TensorProduct

section JetSpaceChevalley

/-- The Leibniz rule for the powers of the derivation `T` of polynomials over `ℚ`:
`Tʳ(p q) = ∑ⱼ C(r,j) (Tʲp)(T^{r-j}q)`, where the sum is over `0 ≤ j ≤ r`. -/
private theorem iter_T_poly_mul_Q {L : ℕ} (r : ℕ) (p q : MvPolynomial (Fin L × ℕ) ℚ) :
    ((FreeBosons.T_poly (𝕜 := ℚ) L)^[r]) (p * q) =
      ∑ j ∈ Finset.range (r + 1),
        ((Nat.choose r j : ℕ) : ℚ) •
          ((((FreeBosons.T_poly (𝕜 := ℚ) L)^[j]) p) *
            (((FreeBosons.T_poly (𝕜 := ℚ) L)^[r - j]) q)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    simp_rw [map_smul, FreeBosons.T_poly_mul, smul_add, Finset.sum_add_distrib]
    let term (k : ℕ) : MvPolynomial (Fin L × ℕ) ℚ :=
      (((FreeBosons.T_poly (𝕜 := ℚ) L)^[k]) p) *
        (((FreeBosons.T_poly (𝕜 := ℚ) L)^[r + 1 - k]) q)
    have hL1 : ∑ j ∈ Finset.range (r + 1), ((Nat.choose r j : ℕ) : ℚ) •
          (FreeBosons.T_poly L (((FreeBosons.T_poly L)^[j]) p) *
            ((FreeBosons.T_poly L)^[r - j]) q) =
        ∑ j ∈ Finset.range (r + 1), ((Nat.choose r j : ℕ) : ℚ) • term (j + 1) :=
      Finset.sum_congr rfl fun j _ => by
        simp only [term, Function.iterate_succ_apply', Nat.add_sub_add_right]
    have hL2 : ∑ j ∈ Finset.range (r + 1), ((Nat.choose r j : ℕ) : ℚ) •
          (((FreeBosons.T_poly L)^[j]) p *
            FreeBosons.T_poly L (((FreeBosons.T_poly L)^[r - j]) q)) =
        ∑ j ∈ Finset.range (r + 1), ((Nat.choose r j : ℕ) : ℚ) • term j :=
      Finset.sum_congr rfl fun j hj => by
        have hle : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsub : r + 1 - j = (r - j) + 1 := by omega
        simp only [term, hsub, Function.iterate_succ_apply']
    rw [hL1, hL2]
    change (∑ j ∈ Finset.range (r + 1), ((Nat.choose r j : ℕ) : ℚ) • term (j + 1)) +
        (∑ j ∈ Finset.range (r + 1), ((Nat.choose r j : ℕ) : ℚ) • term j) =
      ∑ j ∈ Finset.range (r + 1 + 1), ((Nat.choose (r + 1) j : ℕ) : ℚ) • term j
    rw [Finset.sum_range_succ (f := fun j => ((Nat.choose r j : ℕ) : ℚ) • term (j + 1)),
      Finset.sum_range_succ' (f := fun j => ((Nat.choose r j : ℕ) : ℚ) • term j),
      Finset.sum_range_succ' (f := fun j => ((Nat.choose (r + 1) j : ℕ) : ℚ) • term j),
      Finset.sum_range_succ (f := fun j => ((Nat.choose (r + 1) (j + 1) : ℕ) : ℚ) • term (j + 1))]
    have hmid : ∑ j ∈ Finset.range r, ((Nat.choose (r + 1) (j + 1) : ℕ) : ℚ) • term (j + 1) =
        (∑ j ∈ Finset.range r, ((Nat.choose r j : ℕ) : ℚ) • term (j + 1)) +
        (∑ j ∈ Finset.range r, ((Nat.choose r (j + 1) : ℕ) : ℚ) • term (j + 1)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [← add_smul, Nat.choose_succ_succ, Nat.cast_add]
    rw [hmid]
    simp only [Nat.choose_self, Nat.choose_zero_right]
    abel

/-- The algebra `B_k` (`adjPairJetSubalg L k hk`) is closed under the derivation `T`. -/
theorem T_poly_mem_adjPairJetSubalg {L k : ℕ} (hk : k + 1 < L)
    {F : MvPolynomial (Fin L × ℕ) ℚ} (hF : F ∈ adjPairJetSubalg L k hk) :
    FreeBosons.T_poly (𝕜 := ℚ) L F ∈ adjPairJetSubalg L k hk := by
  let S : Subalgebra ℚ (MvPolynomial (Fin L × ℕ) ℚ) :=
    { carrier := { G | G ∈ adjPairJetSubalg L k hk ∧
        FreeBosons.T_poly (𝕜 := ℚ) L G ∈ adjPairJetSubalg L k hk }
      mul_mem' := fun {G₁ G₂} h₁ h₂ =>
        ⟨(adjPairJetSubalg L k hk).mul_mem h₁.1 h₂.1, by
          rw [FreeBosons.T_poly_mul]
          exact (adjPairJetSubalg L k hk).add_mem
            ((adjPairJetSubalg L k hk).mul_mem h₁.2 h₂.1)
            ((adjPairJetSubalg L k hk).mul_mem h₁.1 h₂.2)⟩
      add_mem' := fun {G₁ G₂} h₁ h₂ =>
        ⟨(adjPairJetSubalg L k hk).add_mem h₁.1 h₂.1, by
          rw [map_add]; exact (adjPairJetSubalg L k hk).add_mem h₁.2 h₂.2⟩
      algebraMap_mem' := fun c =>
        ⟨(adjPairJetSubalg L k hk).algebraMap_mem c, by
          rw [MvPolynomial.algebraMap_eq, FreeBosons.T_poly_C]
          exact (adjPairJetSubalg L k hk).zero_mem⟩ }
  rcases hF with ⟨P, rfl⟩
  have hmem : adjPairJetHom L k hk P ∈ S := by
    induction P using MvPolynomial.induction_on with
    | C c => rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; exact S.algebraMap_mem c
    | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
    | mul_X p v hp =>
      rw [map_mul]
      refine S.mul_mem hp ⟨⟨MvPolynomial.X v, rfl⟩, ?_⟩
      rcases v with ⟨i, r⟩
      simp only [adjPairJetHom, MvPolynomial.aeval_X]
      split_ifs with h1 h2
      · refine ⟨MvPolynomial.X (i, r + 1), ?_⟩
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, adjPairJetHom, MvPolynomial.aeval_X,
          ite_eq_left h1, Function.iterate_succ_apply']
      · refine ⟨MvPolynomial.X (i, r + 1), ?_⟩
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, adjPairJetHom, MvPolynomial.aeval_X,
          ite_eq_right h1, ite_eq_left h2, Function.iterate_succ_apply']
      · rw [FreeBosons.T_poly_X]
        refine (adjPairJetSubalg L k hk).smul_mem ⟨MvPolynomial.X (i, r + 1), ?_⟩ _
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, adjPairJetHom, MvPolynomial.aeval_X,
          ite_eq_right h1, ite_eq_right h2]
  exact hmem.2

/-- The algebra `B_k` (`adjPairJetSubalg L k hk`) is closed under all powers of the derivation `T`. -/
theorem T_poly_iter_mem_adjPairJetSubalg {L k : ℕ} (hk : k + 1 < L) (r : ℕ)
    {F : MvPolynomial (Fin L × ℕ) ℚ} (hF : F ∈ adjPairJetSubalg L k hk) :
    ((FreeBosons.T_poly (𝕜 := ℚ) L)^[r]) F ∈ adjPairJetSubalg L k hk := by
  induction r with
  | zero => exact hF
  | succ r ih => rw [Function.iterate_succ_apply']; exact T_poly_mem_adjPairJetSubalg hk ih

/-- The elementary symmetric polynomial of degree `r` in the variables `x_j` with an index `j` in the set `S`: the sum
of all products of `r` different variables among them. -/
private def esymmOn {L : ℕ} (S : Finset (Fin L)) (r : ℕ) : MvPolynomial (Fin L) ℚ :=
  ∑ t ∈ S.powersetCard r, ∏ j ∈ t, MvPolynomial.X j

private theorem esymmOn_zero {L : ℕ} (S : Finset (Fin L)) : esymmOn S 0 = 1 := by
  simp [esymmOn]

private theorem esymmOn_univ {L : ℕ} (r : ℕ) :
    esymmOn (Finset.univ : Finset (Fin L)) r = MvPolynomial.esymm (Fin L) ℚ r := rfl

private theorem esymmOn_eq_zero_of_card_lt {L : ℕ} {S : Finset (Fin L)} {r : ℕ}
    (hr : S.card < r) : esymmOn S r = 0 := by
  simp [esymmOn, Finset.powersetCard_eq_empty.mpr hr]

private theorem esymmOn_insert {L : ℕ} {S : Finset (Fin L)} {a : Fin L} (ha : a ∉ S) (r : ℕ) :
    esymmOn (insert a S) (r + 1) = esymmOn S (r + 1) + MvPolynomial.X a * esymmOn S r := by
  unfold esymmOn
  rw [← Finset.sum_filter_add_sum_filter_not ((insert a S).powersetCard (r + 1)) (fun t => a ∉ t)]
  congr 1
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext t
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨ht, hc⟩, hna⟩
      exact ⟨fun x hx => (Finset.mem_insert.mp (ht hx)).resolve_left (fun h => hna (h ▸ hx)), hc⟩
    · rintro ⟨ht, hc⟩
      exact ⟨⟨Finset.Subset.trans ht (Finset.subset_insert a S), hc⟩, fun h => ha (ht h)⟩
  · rw [Finset.mul_sum]
    refine (Finset.sum_nbij (fun t => insert a t) ?_ ?_ ?_ ?_).symm
    · intro t ht
      rw [Finset.mem_powersetCard] at ht
      have hna : a ∉ t := fun h => ha (ht.1 h)
      simp only [Finset.mem_filter, Finset.mem_powersetCard, not_not,
        Finset.insert_subset_insert a ht.1, Finset.card_insert_of_notMem hna, ht.2,
        Finset.mem_insert_self, and_self]
    · intro u hu v hv huv
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hu hv
      have hu' : a ∉ u := fun h => ha (hu.1 h)
      have hv' : a ∉ v := fun h => ha (hv.1 h)
      have he := congrArg (fun s => s.erase a) huv
      simpa [Finset.erase_insert hu', Finset.erase_insert hv'] using he
    · intro t ht
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, not_not] at ht
      refine ⟨t.erase a, ?_, Finset.insert_erase ht.2⟩
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨fun x hx => (Finset.mem_insert.mp (ht.1.1 (Finset.mem_of_mem_erase hx))).resolve_left
          (Finset.ne_of_mem_erase hx), ?_⟩
      rw [Finset.card_erase_of_mem ht.2, ht.1.2]; omega
    · intro t ht
      rw [Finset.mem_powersetCard] at ht
      rw [Finset.prod_insert (fun h => ha (ht.1 h))]

/-- The elementary symmetric polynomials `e_s` in `x_0, …, x_{L-1}`, expressed by the elementary symmetric polynomials
`e'_s` in the variables different from `x_k` and `x_{k+1}`:

`e_{s+1} = e'_{s+1} + (x_k + x_{k+1}) e'_s + x_k x_{k+1} e'_{s-1}`,

where the last term is zero for `s = 0`. -/
private theorem esymm_split_pair {L k : ℕ} (hk : k + 1 < L) (s : ℕ) :
    let k0 : Fin L := ⟨k, by omega⟩
    let k1 : Fin L := ⟨k + 1, hk⟩
    let Sk : Finset (Fin L) := (Finset.univ.erase k0).erase k1
    MvPolynomial.esymm (Fin L) ℚ (s + 1) =
      esymmOn Sk (s + 1) +
        (MvPolynomial.X k0 + MvPolynomial.X k1) * esymmOn Sk s +
        (MvPolynomial.X k0 * MvPolynomial.X k1) * (if s = 0 then 0 else esymmOn Sk (s - 1)) := by
  intro k0 k1 Sk
  have hk01 : k0 ≠ k1 := fun h => by have := congrArg Fin.val h; dsimp only [k0, k1] at this; omega
  have huniv : (Finset.univ : Finset (Fin L)) = insert k0 (insert k1 Sk) := by
    ext x; simp only [Sk, Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, true_iff]
    by_cases h0 : x = k0
    · left; exact h0
    · by_cases h1 : x = k1
      · right; left; exact h1
      · right; right; exact ⟨h1, h0, trivial⟩
  have hk1_not : k1 ∉ Sk := Finset.notMem_erase k1 _
  have hk0_not : k0 ∉ insert k1 Sk := by
    simp only [Finset.mem_insert, Sk, Finset.mem_erase, not_or]
    exact ⟨hk01, fun h => h.2.1 rfl⟩
  rw [← esymmOn_univ, huniv]
  cases s with
  | zero =>
    rw [esymmOn_insert hk0_not 0, esymmOn_insert hk1_not 0, esymmOn_zero, esymmOn_zero]
    simp only [↓reduceIte, mul_zero, add_zero]
    ring
  | succ s' =>
    rw [esymmOn_insert hk0_not (s' + 1), esymmOn_insert hk1_not (s' + 1),
      esymmOn_insert hk1_not s']
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    ring

/-- A polynomial in the variables `x_j = x_{j,0}` that contains neither `x_k` nor `x_{k+1}` lies in the algebra `B_k`
(`adjPairJetSubalg L k hk`). -/
private theorem mem_adjPairJetSubalg_of_vars_subset {L k : ℕ} (hk : k + 1 < L)
    {p : MvPolynomial (Fin L) ℚ}
    (hp : ∀ j ∈ p.vars, j.1 ≠ k ∧ j.1 ≠ k + 1) :
    MvPolynomial.rename (fun i : Fin L => (i, 0)) p ∈ adjPairJetSubalg L k hk := by
  classical
  rw [p.as_sum, map_sum]
  refine (adjPairJetSubalg L k hk).sum_mem fun m hm => ?_
  rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  refine (adjPairJetSubalg L k hk).mul_mem ((adjPairJetSubalg L k hk).algebraMap_mem _) ?_
  rw [Finsupp.prod, map_prod]
  refine (adjPairJetSubalg L k hk).prod_mem fun j hj => ?_
  rw [map_pow, MvPolynomial.rename_X]
  refine (adjPairJetSubalg L k hk).pow_mem ?_ _
  have hjne := hp j ((MvPolynomial.mem_vars_iff_mem_support j).mpr ⟨m, hm, hj⟩)
  exact ⟨MvPolynomial.X (j, 0), by simp [adjPairJetHom, hjne.1, hjne.2]⟩

private theorem vars_esymmOn_subset {L : ℕ} (S : Finset (Fin L)) (r : ℕ) :
    (esymmOn S r).vars ⊆ S := by
  classical
  intro v hv
  rcases (MvPolynomial.mem_vars_iff_mem_support v).mp hv with ⟨m, hm, hvm⟩
  rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨t, ht, hmt⟩
  have hvt : v ∈ (∏ j ∈ t, (MvPolynomial.X j : MvPolynomial (Fin L) ℚ)).vars :=
    (MvPolynomial.mem_vars_iff_mem_support v).mpr ⟨m, hmt, hvm⟩
  have hsub : (∏ j ∈ t, (MvPolynomial.X j : MvPolynomial (Fin L) ℚ)).vars ⊆ t := by
    clear ht hmt hvt
    induction t using Finset.induction_on with
    | empty => simp
    | insert a u ha ih =>
      rw [Finset.prod_insert ha]
      intro x hx
      rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hx) with h1 | h2
      · rw [MvPolynomial.vars_X, Finset.mem_singleton] at h1
        exact h1 ▸ Finset.mem_insert_self a u
      · exact Finset.mem_insert_of_mem (ih h2)
  exact (Finset.mem_powersetCard.mp ht).1 (hsub hvt)

/-- The variables of the highest order in the jets of a polynomial `q` in the variables `x_j = x_{j,0}` that contains
neither `x_k` nor `x_{k+1}`: for `R ≥ 1`

`T^R q = R! ∑ⱼ (∂q/∂x_j) x_{j,R} + g`,

where the sum is over all `j ≠ k, k + 1`. The polynomial `g` lies in the algebra `B_k` and contains only variables
`x_{i,r}` with `r < R`. -/
private theorem T_poly_iter_rename_zero_top_Sk {L k : ℕ} (hk : k + 1 < L)
    (q : MvPolynomial (Fin L) ℚ) (hq : ∀ j ∈ q.vars, j.1 ≠ k ∧ j.1 ≠ k + 1)
    {R : ℕ} (hR : 1 ≤ R) :
    ∃ g : MvPolynomial (Fin L × ℕ) ℚ,
      JetLt R g ∧ g ∈ adjPairJetSubalg L k hk ∧
      ((FreeBosons.T_poly (𝕜 := ℚ) L)^[R]) (MvPolynomial.rename (fun i : Fin L => (i, 0)) q) =
        (R.factorial : ℚ) • (∑ j ∈ (Finset.univ.erase (⟨k, by omega⟩ : Fin L)).erase ⟨k + 1, hk⟩,
          MvPolynomial.rename (fun i : Fin L => (i, 0)) (MvPolynomial.pderiv j q) *
            MvPolynomial.X (j, R)) + g := by
  let k0 : Fin L := ⟨k, by omega⟩
  let k1 : Fin L := ⟨k + 1, hk⟩
  let Sk : Finset (Fin L) := (Finset.univ.erase k0).erase k1
  obtain ⟨g, hg_jet, hg_eq⟩ := T_poly_iter_rename_zero_top q R hR
  have hsum_Sk : (∑ j : Fin L, MvPolynomial.rename (fun i : Fin L => (i, 0)) (MvPolynomial.pderiv j q) *
        MvPolynomial.X (j, R)) =
      ∑ j ∈ Sk, MvPolynomial.rename (fun i : Fin L => (i, 0)) (MvPolynomial.pderiv j q) *
        MvPolynomial.X (j, R) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ Sk) fun j _ hnot => ?_
    have hj_not : j ∉ q.vars := fun hmem => by
      have hne := hq j hmem
      exact hnot (Finset.mem_erase.mpr ⟨fun h => hne.2 (congrArg Fin.val h),
        Finset.mem_erase.mpr ⟨fun h => hne.1 (congrArg Fin.val h), Finset.mem_univ j⟩⟩)
    rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars hj_not, map_zero, zero_mul]
  rw [hsum_Sk] at hg_eq
  have hg_mem : g ∈ adjPairJetSubalg L k hk := by
    have hLHS : ((FreeBosons.T_poly (𝕜 := ℚ) L)^[R])
        (MvPolynomial.rename (fun i : Fin L => (i, 0)) q) ∈ adjPairJetSubalg L k hk :=
      T_poly_iter_mem_adjPairJetSubalg hk R (mem_adjPairJetSubalg_of_vars_subset hk hq)
    have hRHS_lead : (R.factorial : ℚ) • (∑ j ∈ Sk,
        MvPolynomial.rename (fun i : Fin L => (i, 0)) (MvPolynomial.pderiv j q) *
          MvPolynomial.X (j, R)) ∈ adjPairJetSubalg L k hk := by
      refine (adjPairJetSubalg L k hk).smul_mem ((adjPairJetSubalg L k hk).sum_mem fun j hj => ?_) _
      have hjne : j.1 ≠ k ∧ j.1 ≠ k + 1 := by
        simp only [Sk, Finset.mem_erase] at hj
        exact ⟨fun h => hj.2.1 (Fin.ext h), fun h => hj.1 (Fin.ext h)⟩
      refine (adjPairJetSubalg L k hk).mul_mem ?_ ⟨MvPolynomial.X (j, R), by simp [adjPairJetHom, hjne.1, hjne.2]⟩
      refine mem_adjPairJetSubalg_of_vars_subset hk fun w hw => hq w ?_
      rcases (MvPolynomial.mem_vars_iff_mem_support w).mp hw with ⟨m, hm, hwm⟩
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
      have hq_ne : q.coeff (m + Finsupp.single j 1) ≠ 0 := fun h0 => by
        rw [h0, zero_mul] at hm; exact hm rfl
      refine (MvPolynomial.mem_vars_iff_mem_support w).mpr
        ⟨m + Finsupp.single j 1, MvPolynomial.mem_support_iff.mpr hq_ne, ?_⟩
      rw [Finsupp.mem_support_iff, Finsupp.add_apply]
      have hpos := Finsupp.mem_support_iff.mp hwm
      omega
    have hgeq : g = ((FreeBosons.T_poly (𝕜 := ℚ) L)^[R])
        (MvPolynomial.rename (fun i : Fin L => (i, 0)) q) -
        (R.factorial : ℚ) • (∑ j ∈ Sk,
          MvPolynomial.rename (fun i : Fin L => (i, 0)) (MvPolynomial.pderiv j q) *
            MvPolynomial.X (j, R)) := eq_sub_of_add_eq' hg_eq.symm
    rw [hgeq]
    exact (adjPairJetSubalg L k hk).sub_mem hLHS hRHS_lead
  exact ⟨g, hg_jet, hg_mem, hg_eq⟩

/-- **The linear system for the jets of the highest order.** Let `k + 1 < L` and `R ≥ 1`. Put `s₁ = x_k + x_{k+1}` and
`s₂ = x_k x_{k+1}`, where `x_i` is `x_{i,0}`, and

`D_k = ∏_j (x_j² - s₁ x_j + s₂) ∏_{a<b} (x_b - x_a)`,

where `j`, `a` and `b` run over the indices different from `k` and `k + 1`. The generators of order `R` of the
algebra `B_k` (`adjPairJetSubalg L k hk`) are `g_k = T^R s₁`, `g_{k+1} = T^R s₂`, and `g_i = x_{i,R}` for the other
`i`. In Lean `g_i` is the image of `x_{i,R}` under `adjPairJetHom L k hk`. There are elements `N_{i,s}` and `M_s` of
`B_k` (`N i s` and `Lrem s` in Lean, with `s` counted from zero), which contain only variables of order less than
`R`, such that

`D_k g_i = ∑_s N_{i,s} (T^R e_s - M_s)`

for every `i`. The sum is over `1 ≤ s ≤ L`, and the `e_s` are the elementary symmetric polynomials in
`x_0, …, x_{L-1}`. -/
theorem adjPair_solve_top_jet {L k : ℕ} (hk : k + 1 < L) {R : ℕ} (hR : 1 ≤ R) :
    let k0 : Fin L := ⟨k, by omega⟩
    let k1 : Fin L := ⟨k + 1, hk⟩
    let Sk : Finset (Fin L) := (Finset.univ.erase k0).erase k1
    let s1 : MvPolynomial (Fin L) ℚ := MvPolynomial.X k0 + MvPolynomial.X k1
    let s2 : MvPolynomial (Fin L) ℚ := MvPolynomial.X k0 * MvPolynomial.X k1
    let D0 : MvPolynomial (Fin L) ℚ :=
      (∏ j ∈ Sk, (MvPolynomial.X j ^ 2 - s1 * MvPolynomial.X j + s2)) *
        (∏ p ∈ (Sk ×ˢ Sk).filter (fun p => p.1 < p.2), (MvPolynomial.X p.2 - MvPolynomial.X p.1))
    ∃ (N : Fin L → Fin L → MvPolynomial (Fin L × ℕ) ℚ) (Lrem : Fin L → MvPolynomial (Fin L × ℕ) ℚ),
      (∀ a s, N a s ∈ adjPairJetSubalg L k hk ∧ JetLt R (N a s)) ∧
      (∀ s, Lrem s ∈ adjPairJetSubalg L k hk ∧ JetLt R (Lrem s)) ∧
      (∀ a : Fin L,
        MvPolynomial.rename (fun i : Fin L => (i, 0)) D0 * adjPairJetHom L k hk (MvPolynomial.X (a, R)) =
          ∑ s : Fin L, N a s *
            (((FreeBosons.T_poly (𝕜 := ℚ) L)^[R])
              (MvPolynomial.rename (fun i : Fin L => (i, 0)) (MvPolynomial.esymm (Fin L) ℚ (s.1 + 1))) -
              Lrem s)) := by
  intro k0 k1 Sk s1 s2 D0
  have hk01 : k0 ≠ k1 := fun h => by have := congrArg Fin.val h; dsimp only [k0, k1] at this; omega
  have hSk_ne : ∀ j ∈ Sk, j.1 ≠ k ∧ j.1 ≠ k + 1 := fun j hj => by
    simp only [Sk, Finset.mem_erase] at hj
    exact ⟨fun h => hj.2.1 (Fin.ext h), fun h => hj.1 (Fin.ext h)⟩
  have hSk_card : Sk.card = L - 2 := by
    have h1 : (Finset.univ.erase k0 : Finset (Fin L)).card = L - 1 := by
      simp [Finset.card_erase_of_mem (Finset.mem_univ k0)]
    have h2 : k1 ∈ (Finset.univ.erase k0 : Finset (Fin L)) :=
      Finset.mem_erase.mpr ⟨hk01.symm, Finset.mem_univ k1⟩
    rw [Finset.card_erase_of_mem h2, h1]; omega
  -- `B0` consists of the polynomials in the variables `x_i` that lie in `B_k` if `x_i` is read as `x_{i,0}`.
  let ren0 : MvPolynomial (Fin L) ℚ →ₐ[ℚ] MvPolynomial (Fin L × ℕ) ℚ :=
    MvPolynomial.rename (fun i : Fin L => (i, 0))
  let B0 : Subalgebra ℚ (MvPolynomial (Fin L) ℚ) :=
    (adjPairJetSubalg L k hk).comap ren0
  have hs1_B0 : s1 ∈ B0 := ⟨MvPolynomial.X (k0, 0), by simp [adjPairJetHom, ren0, s1, k0, k1]⟩
  have hs2_B0 : s2 ∈ B0 := ⟨MvPolynomial.X (k1, 0), by simp [adjPairJetHom, ren0, s2, k0, k1]⟩
  have hX_B0 : ∀ j ∈ Sk, MvPolynomial.X j ∈ B0 := fun j hj =>
    ⟨MvPolynomial.X (j, 0), by simp [adjPairJetHom, ren0, (hSk_ne j hj).1, (hSk_ne j hj).2]⟩
  have hD0_B0 : D0 ∈ B0 := by
    refine B0.mul_mem (B0.prod_mem fun j hj => ?_) (B0.prod_mem fun p hp => ?_)
    · exact B0.add_mem (B0.sub_mem (B0.pow_mem (hX_B0 j hj) 2) (B0.mul_mem hs1_B0 (hX_B0 j hj))) hs2_B0
    · have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      exact B0.sub_mem (hX_B0 p.2 hp'.2) (hX_B0 p.1 hp'.1)
  have hD0_ne : D0 ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · rw [Finset.prod_ne_zero_iff]; intro j hj
      have hfac : MvPolynomial.X j ^ 2 - s1 * MvPolynomial.X j + s2 =
          (MvPolynomial.X j - MvPolynomial.X k0) * (MvPolynomial.X j - MvPolynomial.X k1) := by
        dsimp only [s1, s2]; ring
      rw [hfac]
      refine mul_ne_zero (fun h0 => (hSk_ne j hj).1 (congrArg Fin.val (MvPolynomial.X_injective (sub_eq_zero.mp h0))))
        (fun h0 => (hSk_ne j hj).2 (congrArg Fin.val (MvPolynomial.X_injective (sub_eq_zero.mp h0))))
    · rw [Finset.prod_ne_zero_iff]; intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      intro h0
      exact ne_of_lt hlt (MvPolynomial.X_injective (sub_eq_zero.mp h0)).symm
  -- The matrix `Mk` of the linear system. Its column `a` consists of the coefficients of the polynomial `colPoly a`.
  let R0 := MvPolynomial (Fin L) ℚ
  let Ptilde : Polynomial R0 := ∏ j ∈ Sk, (Polynomial.X + Polynomial.C (MvPolynomial.X j))
  have hPtilde_mon : Ptilde.Monic :=
    Polynomial.monic_prod_of_monic Sk _ fun j _ => Polynomial.monic_X_add_C _
  have hPtilde_deg : Ptilde.natDegree = L - 2 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_add_C _]
    simp [hSk_card]
  have hPtilde_B0 : ∀ i, Ptilde.coeff i ∈ B0 := by
    let SP : Subalgebra ℚ (Polynomial R0) :=
      { carrier := { f | ∀ i, f.coeff i ∈ B0 }
        mul_mem' := fun {f g} hf hg i => by
          rw [Polynomial.coeff_mul]; exact B0.sum_mem fun p _ => B0.mul_mem (hf p.1) (hg p.2)
        add_mem' := fun {f g} hf hg i => by rw [Polynomial.coeff_add]; exact B0.add_mem (hf i) (hg i)
        algebraMap_mem' := fun c i => by
          rw [IsScalarTower.algebraMap_apply ℚ R0 (Polynomial R0), Polynomial.algebraMap_eq, Polynomial.coeff_C]
          split_ifs
          · exact B0.algebraMap_mem c
          · exact B0.zero_mem }
    have hmem : Ptilde ∈ SP := SP.prod_mem fun j hj =>
      SP.add_mem
        (fun i => by
          rw [Polynomial.coeff_X]
          split_ifs
          · exact B0.one_mem
          · exact B0.zero_mem)
        (fun i => by
          rw [Polynomial.coeff_C]
          split_ifs
          · exact hX_B0 j hj
          · exact B0.zero_mem)
    exact hmem
  let Qpair : Polynomial R0 := Polynomial.X ^ 2 + Polynomial.C s1 * Polynomial.X + Polynomial.C s2
  have hQpair_eq : Qpair =
      (Polynomial.X + Polynomial.C (MvPolynomial.X k0)) *
        (Polynomial.X + Polynomial.C (MvPolynomial.X k1)) := by
    dsimp only [Qpair, s1, s2]; simp only [map_add, map_mul]; ring
  let colPoly (a : Fin L) : Polynomial R0 :=
    if a = k0 then Polynomial.X * Ptilde
    else if a = k1 then Ptilde
    else Qpair * ∏ m ∈ Sk.erase a, (Polynomial.X + Polynomial.C (MvPolynomial.X m))
  have hcolPoly_Sk : ∀ j ∈ Sk,
      colPoly j = ∏ m ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (MvPolynomial.X m)) := by
    intro j hj
    have hne0 : j ≠ k0 := fun h => (hSk_ne j hj).1 (congrArg Fin.val h)
    have hne1 : j ≠ k1 := fun h => (hSk_ne j hj).2 (congrArg Fin.val h)
    simp only [colPoly, ite_eq_right hne0, ite_eq_right hne1, hQpair_eq]
    have hset : Finset.univ.erase j = insert k0 (insert k1 (Sk.erase j)) := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Sk]
      by_cases hx0 : x = k0
      · subst hx0; simp [hne0.symm]
      · by_cases hx1 : x = k1
        · subst hx1; simp [hne1.symm]
        · simp [hx0, hx1]
    have hk1_not : k1 ∉ Sk.erase j := fun h => Finset.notMem_erase k1 _ (Finset.mem_of_mem_erase h)
    have hk0_not : k0 ∉ insert k1 (Sk.erase j) := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hk01, fun h => Finset.notMem_erase k0 _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))⟩
    rw [hset, Finset.prod_insert hk0_not, Finset.prod_insert hk1_not, mul_assoc]
  let Mk : Matrix (Fin L) (Fin L) R0 := Matrix.of fun s a =>
    if a = k0 then esymmOn Sk s.1
    else if a = k1 then (if s.1 = 0 then 0 else esymmOn Sk (s.1 - 1))
    else MvPolynomial.pderiv a (MvPolynomial.esymm (Fin L) ℚ (s.1 + 1))
  have hcol_coeff : ∀ (s a : Fin L), (colPoly a).coeff (L - 1 - s.1) = Mk s a := by
    intro s a
    by_cases ha0 : a = k0
    · subst ha0
      simp only [colPoly, Mk, Matrix.of_apply, ↓reduceIte]
      by_cases hs : s.1 = L - 1
      · have hsub0 : L - 1 - s.1 = 0 := by omega
        rw [hsub0, Polynomial.coeff_X_mul_zero, esymmOn_eq_zero_of_card_lt (by omega)]
      · have hpos : L - 1 - s.1 = (L - 2 - s.1) + 1 := by omega
        rw [hpos, Polynomial.coeff_X_mul]
        have hc := coeff_prod_X_add_C Sk (fun j => (MvPolynomial.X j : R0)) s.1 (by omega)
        rwa [hSk_card] at hc
    · by_cases ha1 : a = k1
      · subst ha1
        simp only [colPoly, Mk, Matrix.of_apply, ite_eq_right ha0, ↓reduceIte]
        cases hs : s.1 with
        | zero =>
          simp only [Nat.sub_zero, ↓reduceIte]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        | succ s' =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          have hsub : L - 1 - (s' + 1) = L - 2 - s' := by omega
          rw [hsub]
          have hc := coeff_prod_X_add_C Sk (fun j => (MvPolynomial.X j : R0)) s' (by omega)
          rwa [hSk_card] at hc
      · have haSk : a ∈ Sk := Finset.mem_erase.mpr ⟨ha1, Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ a⟩⟩
        simp only [Mk, Matrix.of_apply, ite_eq_right ha0, ite_eq_right ha1]
        rw [hcolPoly_Sk a haSk]
        have hcard : (Finset.univ.erase a : Finset (Fin L)).card = L - 1 := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ a)]
        have hc := coeff_prod_X_add_C (Finset.univ.erase a) (fun j => (MvPolynomial.X j : R0)) s.1 (by omega)
        rw [hcard] at hc
        rw [hc, pderiv_esymm_eq a s.1]
  -- A matrix `Nk` over `B0` with `Mk * Nk = D0`. Its rows for `j ≠ k, k + 1` come from interpolation at `-x_j`.
  let qj (j : Fin L) : R0 :=
    (∏ m ∈ Sk.erase j, (MvPolynomial.X m ^ 2 - s1 * MvPolynomial.X m + s2)) *
      (∏ p ∈ ((Sk.erase j) ×ˢ (Sk.erase j)).filter (fun p => p.1 < p.2),
        (MvPolynomial.X p.2 - MvPolynomial.X p.1)) *
      ((-1 : ℚ) ^ (Sk.filter (fun a => a < j)).card) • (1 : R0)
  have hqj_B0 : ∀ j ∈ Sk, qj j ∈ B0 := fun j _ => by
    refine B0.mul_mem (B0.mul_mem (B0.prod_mem fun m hm => ?_) (B0.prod_mem fun p hp => ?_))
      (B0.smul_mem B0.one_mem _)
    · have hm' := Finset.mem_of_mem_erase hm
      exact B0.add_mem (B0.sub_mem (B0.pow_mem (hX_B0 m hm') 2) (B0.mul_mem hs1_B0 (hX_B0 m hm'))) hs2_B0
    · have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      exact B0.sub_mem (hX_B0 p.2 (Finset.mem_of_mem_erase hp'.2))
        (hX_B0 p.1 (Finset.mem_of_mem_erase hp'.1))
  have hqj_mul : ∀ j ∈ Sk, qj j * (colPoly j).eval (-MvPolynomial.X j) = D0 := by
    intro j hj
    have hne0 : j ≠ k0 := fun h => (hSk_ne j hj).1 (congrArg Fin.val h)
    have hne1 : j ≠ k1 := fun h => (hSk_ne j hj).2 (congrArg Fin.val h)
    have heval_col : (colPoly j).eval (-MvPolynomial.X j) =
        (MvPolynomial.X j ^ 2 - s1 * MvPolynomial.X j + s2) *
          ∏ m ∈ Sk.erase j, (MvPolynomial.X m - MvPolynomial.X j) := by
      simp only [colPoly, ite_eq_right hne0, ite_eq_right hne1, Polynomial.eval_mul,
        Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, Qpair]
      congr 1
      · ring
      · exact Finset.prod_congr rfl fun m _ => by ring
    rw [heval_col]
    -- The first product in `D0`, with the factor for `m = j` separated.
    have hquad : (∏ m ∈ Sk.erase j, (MvPolynomial.X m ^ 2 - s1 * MvPolynomial.X m + s2)) *
        (MvPolynomial.X j ^ 2 - s1 * MvPolynomial.X j + s2) =
        ∏ m ∈ Sk, (MvPolynomial.X m ^ 2 - s1 * MvPolynomial.X m + s2) := by
      rw [mul_comm, Finset.mul_prod_erase Sk
        (fun m => MvPolynomial.X m ^ 2 - s1 * MvPolynomial.X m + s2) hj]
    -- The second product in `D0`: the pairs `a < b` without `j`, those with `a = j`, and those with `b = j`.
    let P_all := (Sk ×ˢ Sk).filter (fun p => p.1 < p.2)
    let P_no := ((Sk.erase j) ×ˢ (Sk.erase j)).filter (fun p => p.1 < p.2)
    let P_hi := (Sk.filter (fun m => j < m)).image (fun m => (j, m))
    let P_lo := (Sk.filter (fun a => a < j)).image (fun a => (a, j))
    have hdisj1 : Disjoint P_no P_hi := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      rcases Finset.mem_image.mp hp2 with ⟨m, _, rfl⟩
      exact Finset.notMem_erase j Sk (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).1
    have hdisj2 : Disjoint (P_no ∪ P_hi) P_lo := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      rcases Finset.mem_image.mp hp2 with ⟨a, ha, rfl⟩
      rcases Finset.mem_union.mp hp1 with h1 | h2
      · exact Finset.notMem_erase j Sk (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2
      · rcases Finset.mem_image.mp h2 with ⟨m, hm, heq⟩
        have h1' : j = a := (Prod.mk.inj heq).1
        exact ne_of_lt (Finset.mem_filter.mp ha).2 h1'.symm
    have hunion : P_all = P_no ∪ P_hi ∪ P_lo := by
      ext ⟨a, b⟩
      simp only [P_all, P_no, P_hi, P_lo, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_erase, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb⟩, hab⟩
        by_cases haj : a = j
        · left; right; exact ⟨b, ⟨hb, haj ▸ hab⟩, haj.symm, rfl⟩
        · by_cases hbj : b = j
          · right; exact ⟨a, ⟨ha, hbj ▸ hab⟩, rfl, hbj.symm⟩
          · left; left; exact ⟨⟨⟨haj, ha⟩, ⟨hbj, hb⟩⟩, hab⟩
      · rintro ((⟨⟨⟨_, ha⟩, ⟨_, hb⟩⟩, hab⟩ | ⟨m, ⟨hm, hjm⟩, rfl, rfl⟩) | ⟨u, ⟨hu, huj⟩, rfl, rfl⟩)
        · exact ⟨⟨ha, hb⟩, hab⟩
        · exact ⟨⟨hj, hm⟩, hjm⟩
        · exact ⟨⟨hu, hj⟩, huj⟩
    have hvand : (∏ p ∈ P_no, (MvPolynomial.X p.2 - MvPolynomial.X p.1 : R0)) *
        (((-1 : ℚ) ^ (Sk.filter (fun a => a < j)).card) • (1 : R0)) *
        (∏ m ∈ Sk.erase j, (MvPolynomial.X m - MvPolynomial.X j : R0)) =
        ∏ p ∈ P_all, (MvPolynomial.X p.2 - MvPolynomial.X p.1 : R0) := by
      rw [hunion, Finset.prod_union hdisj2, Finset.prod_union hdisj1]
      have hhi : (∏ p ∈ P_hi, (MvPolynomial.X p.2 - MvPolynomial.X p.1 : R0)) =
          ∏ m ∈ Sk.filter (fun m => j < m), (MvPolynomial.X m - MvPolynomial.X j) := by
        rw [Finset.prod_image (fun x _ y _ h => (Prod.mk.inj h).2)]
      have hlo : (∏ p ∈ P_lo, (MvPolynomial.X p.2 - MvPolynomial.X p.1 : R0)) =
          (((-1 : ℚ) ^ (Sk.filter (fun a => a < j)).card) • (1 : R0)) *
            ∏ a ∈ Sk.filter (fun a => a < j), (MvPolynomial.X a - MvPolynomial.X j) := by
        rw [Finset.prod_image (fun x _ y _ h => (Prod.mk.inj h).1)]
        have hneg : ∀ a ∈ Sk.filter (fun a => a < j),
            (MvPolynomial.X j - MvPolynomial.X a : R0) =
              ((-1 : ℚ) • (1 : R0)) * (MvPolynomial.X a - MvPolynomial.X j) := fun a _ => by
          rw [neg_smul, one_smul]; ring
        rw [Finset.prod_congr rfl hneg, Finset.prod_mul_distrib, Finset.prod_const]
        congr 1
        have hpow : ∀ n : ℕ, ((-1 : ℚ) • (1 : R0)) ^ n = ((-1 : ℚ) ^ n) • (1 : R0) := fun n => by
          induction n with
          | zero => simp
          | succ n ihn => rw [pow_succ, pow_succ, ihn, smul_mul_smul_comm, mul_one]
        exact hpow _
      have herase_split : (∏ m ∈ Sk.erase j, (MvPolynomial.X m - MvPolynomial.X j : R0)) =
          (∏ m ∈ Sk.filter (fun m => j < m), (MvPolynomial.X m - MvPolynomial.X j)) *
            (∏ a ∈ Sk.filter (fun a => a < j), (MvPolynomial.X a - MvPolynomial.X j)) := by
        have hdisj : Disjoint (Sk.filter (fun m => j < m)) (Sk.filter (fun a => a < j)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          exact lt_asymm (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
        have hu : Sk.erase j = Sk.filter (fun m => j < m) ∪ Sk.filter (fun a => a < j) := by
          ext x; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro ⟨hxj, hxS⟩
            rcases lt_or_gt_of_ne hxj with hlt | hgt
            · right; exact ⟨hxS, hlt⟩
            · left; exact ⟨hxS, hgt⟩
          · rintro (⟨hxS, hgt⟩ | ⟨hxS, hlt⟩)
            · exact ⟨ne_of_gt hgt, hxS⟩
            · exact ⟨ne_of_lt hlt, hxS⟩
        rw [hu, Finset.prod_union hdisj]
      rw [hhi, hlo, herase_split]; ring
    dsimp only [qj, D0]
    calc (∏ m ∈ Sk.erase j, (MvPolynomial.X m ^ 2 - s1 * MvPolynomial.X m + s2)) *
          (∏ p ∈ P_no, (MvPolynomial.X p.2 - MvPolynomial.X p.1)) *
          (((-1 : ℚ) ^ (Sk.filter (fun a => a < j)).card) • (1 : R0)) *
          ((MvPolynomial.X j ^ 2 - s1 * MvPolynomial.X j + s2) *
            ∏ m ∈ Sk.erase j, (MvPolynomial.X m - MvPolynomial.X j))
        = ((∏ m ∈ Sk.erase j, (MvPolynomial.X m ^ 2 - s1 * MvPolynomial.X m + s2)) *
            (MvPolynomial.X j ^ 2 - s1 * MvPolynomial.X j + s2)) *
          ((∏ p ∈ P_no, (MvPolynomial.X p.2 - MvPolynomial.X p.1)) *
            (((-1 : ℚ) ^ (Sk.filter (fun a => a < j)).card) • (1 : R0)) *
            (∏ m ∈ Sk.erase j, (MvPolynomial.X m - MvPolynomial.X j))) := by ring
      _ = _ := by rw [hquad, hvand]
  -- The polynomial `Gm m` vanishes at the points `-x_j` with `j ≠ k, k + 1`. So it is divisible by `Ptilde`, with the
  -- quotient `Hm m`.
  let Gm (m : Fin L) : Polynomial R0 :=
    Polynomial.C D0 * Polynomial.X ^ (L - 1 - m.1) -
      ∑ j ∈ Sk, Polynomial.C (qj j * (-MvPolynomial.X j) ^ (L - 1 - m.1)) * colPoly j
  have hGm_eval : ∀ (m : Fin L) (j : Fin L), j ∈ Sk → (Gm m).eval (-MvPolynomial.X j) = 0 := by
    intro m j hj
    dsimp only [Gm]
    have hsum_eval :
        (∑ u ∈ Sk, Polynomial.C (qj u * (-MvPolynomial.X u) ^ (L - 1 - m.1)) * colPoly u).eval (-MvPolynomial.X j) =
        ∑ u ∈ Sk, (Polynomial.C (qj u * (-MvPolynomial.X u) ^ (L - 1 - m.1)) * colPoly u).eval (-MvPolynomial.X j) :=
      map_sum (Polynomial.evalRingHom (-MvPolynomial.X j)) _ Sk
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, hsum_eval]
    rw [Finset.sum_eq_single j]
    · rw [Polynomial.eval_mul, Polynomial.eval_C]
      calc D0 * (-MvPolynomial.X j) ^ (L - 1 - m.1) -
            qj j * (-MvPolynomial.X j) ^ (L - 1 - m.1) * (colPoly j).eval (-MvPolynomial.X j)
          = D0 * (-MvPolynomial.X j) ^ (L - 1 - m.1) -
            (qj j * (colPoly j).eval (-MvPolynomial.X j)) * (-MvPolynomial.X j) ^ (L - 1 - m.1) := by ring
        _ = 0 := by rw [hqj_mul j hj, sub_self]
    · intro u hu huj
      have h0 : (colPoly u).eval (-MvPolynomial.X j) = 0 := by
        rw [hcolPoly_Sk u hu, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨huj.symm, Finset.mem_univ j⟩) (by simp)
      rw [Polynomial.eval_mul, h0, mul_zero]
    · intro hnot; exact absurd hj hnot
  have hPtilde_dvd : ∀ m : Fin L, Ptilde ∣ Gm m := by
    intro m
    have hgen : ∀ (U : Finset (Fin L)) (f : Polynomial R0),
        (∀ j ∈ U, f.eval (-MvPolynomial.X j) = 0) →
        (∏ j ∈ U, (Polynomial.X + Polynomial.C (MvPolynomial.X j))) ∣ f := by
      intro U
      induction U using Finset.induction_on with
      | empty => intro f _; simp
      | insert a U ha ih =>
        intro f hf
        have hroot : Polynomial.IsRoot f (-MvPolynomial.X a) := hf a (Finset.mem_insert_self a U)
        obtain ⟨g, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
        rw [map_neg, sub_neg_eq_add, Finset.prod_insert ha]
        refine mul_dvd_mul_left _ (ih g fun j hj => ?_)
        have h0 := hf j (Finset.mem_insert_of_mem hj)
        rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          sub_neg_eq_add] at h0
        have hne : (-MvPolynomial.X j + MvPolynomial.X a : R0) ≠ 0 := by
          intro h
          have heq : MvPolynomial.X a = (MvPolynomial.X j : R0) := by
            calc MvPolynomial.X a = (-MvPolynomial.X j + MvPolynomial.X a) + MvPolynomial.X j := by ring
              _ = MvPolynomial.X j := by rw [h, zero_add]
          exact ha (MvPolynomial.X_injective heq ▸ hj)
        exact (mul_eq_zero.mp h0).resolve_left hne
    exact hgen Sk (Gm m) (hGm_eval m)
  let Hm (m : Fin L) : Polynomial R0 := Polynomial.divByMonic (Gm m) Ptilde
  have hHm_mul : ∀ m : Fin L, Ptilde * Hm m = Gm m := by
    intro m
    have hmod : Polynomial.modByMonic (Gm m) Ptilde = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd hPtilde_mon).mpr (hPtilde_dvd m)
    have hdiv := Polynomial.modByMonic_add_div (Gm m) Ptilde
    rw [hmod, zero_add] at hdiv
    exact hdiv
  have hGm_B0 : ∀ (m : Fin L) (i : ℕ), (Gm m).coeff i ∈ B0 := by
    intro m
    let SP : Subalgebra ℚ (Polynomial R0) :=
      { carrier := { f | ∀ i, f.coeff i ∈ B0 }
        mul_mem' := fun {f g} hf hg i => by
          rw [Polynomial.coeff_mul]; exact B0.sum_mem fun p _ => B0.mul_mem (hf p.1) (hg p.2)
        add_mem' := fun {f g} hf hg i => by rw [Polynomial.coeff_add]; exact B0.add_mem (hf i) (hg i)
        algebraMap_mem' := fun c i => by
          rw [IsScalarTower.algebraMap_apply ℚ R0 (Polynomial R0), Polynomial.algebraMap_eq, Polynomial.coeff_C]
          split_ifs
          · exact B0.algebraMap_mem c
          · exact B0.zero_mem }
    have hX_SP : (Polynomial.X : Polynomial R0) ∈ SP := fun i => by
      rw [Polynomial.coeff_X]
      split_ifs
      · exact B0.one_mem
      · exact B0.zero_mem
    have hC_SP : ∀ c ∈ B0, Polynomial.C c ∈ SP := fun c hc i => by
      rw [Polynomial.coeff_C]
      split_ifs
      · exact hc
      · exact B0.zero_mem
    have hQpair_SP : Qpair ∈ SP :=
      SP.add_mem (SP.add_mem (SP.pow_mem hX_SP 2) (SP.mul_mem (hC_SP s1 hs1_B0) hX_SP)) (hC_SP s2 hs2_B0)
    have hmem : Gm m ∈ SP := by
      refine SP.sub_mem (SP.mul_mem (hC_SP D0 hD0_B0) (SP.pow_mem hX_SP _))
        (SP.sum_mem fun j hj => SP.mul_mem
          (hC_SP _ (B0.mul_mem (hqj_B0 j hj) (B0.pow_mem (B0.neg_mem (hX_B0 j hj)) _))) ?_)
      have hne0 : j ≠ k0 := fun h => (hSk_ne j hj).1 (congrArg Fin.val h)
      have hne1 : j ≠ k1 := fun h => (hSk_ne j hj).2 (congrArg Fin.val h)
      simp only [colPoly, ite_eq_right hne0, ite_eq_right hne1]
      exact SP.mul_mem hQpair_SP (SP.prod_mem fun u hu =>
        SP.add_mem hX_SP (hC_SP _ (hX_B0 u (Finset.mem_of_mem_erase hu))))
    exact hmem
  have hHm_B0 : ∀ (m : Fin L) (i : ℕ), (Hm m).coeff i ∈ B0 := fun m =>
    mem_of_monic_mul_mem B0 hPtilde_mon hPtilde_B0 (fun i => by rw [hHm_mul m]; exact hGm_B0 m i)
  have hHm_deg : ∀ m : Fin L, (Hm m).natDegree ≤ 1 := by
    intro m
    by_cases hH0 : Hm m = 0
    · simp [hH0]
    · have hGm_deg : (Gm m).natDegree ≤ L - 1 := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
        · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by rw [Polynomial.natDegree_X_pow]; omega)
        · refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
          rw [Finset.fold_max_le]
          refine ⟨Nat.zero_le _, fun j hj => le_trans (Polynomial.natDegree_C_mul_le _ _) ?_⟩
          rw [hcolPoly_Sk j hj]
          have hterm : ∀ u ∈ Finset.univ.erase j,
              (Polynomial.X + Polynomial.C (MvPolynomial.X u : R0)).natDegree ≤ 1 :=
            fun u _ => le_trans (Polynomial.natDegree_add_le _ _) (max_le Polynomial.natDegree_X_le (by simp))
          calc (∏ u ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (MvPolynomial.X u : R0))).natDegree
              ≤ ∑ u ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (MvPolynomial.X u : R0)).natDegree :=
                Polynomial.natDegree_prod_le _ _
            _ ≤ ∑ _u ∈ Finset.univ.erase j, (1 : ℕ) :=
                Finset.sum_le_sum (f := fun u => (Polynomial.X + Polynomial.C (MvPolynomial.X u : R0)).natDegree) hterm
            _ = L - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
      have hmul_deg := Polynomial.natDegree_mul' (p := Ptilde) (q := Hm m) (by
        rw [hPtilde_mon.leadingCoeff, one_mul]; exact Polynomial.leadingCoeff_ne_zero.mpr hH0)
      rw [hHm_mul m, hPtilde_deg] at hmul_deg
      omega
  have hHm_lin : ∀ m : Fin L,
      Hm m = Polynomial.C ((Hm m).coeff 1) * Polynomial.X + Polynomial.C ((Hm m).coeff 0) := by
    intro m; refine AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_)
    change (Hm m).coeff i = (Polynomial.C ((Hm m).coeff 1) * Polynomial.X + Polynomial.C ((Hm m).coeff 0)).coeff i
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    rcases i with _ | _ | i'
    · simp
    · simp
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_zero]
      have hne1 : 1 ≠ i' + 2 := by omega
      rw [ite_eq_right hne1, mul_zero]
      have hdeg := hHm_deg m
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (show (Hm m).natDegree < i' + 2 by omega)
  let Nk : Matrix (Fin L) (Fin L) R0 := Matrix.of fun a m =>
    if a = k0 then (Hm m).coeff 1
    else if a = k1 then (Hm m).coeff 0
    else qj a * (-MvPolynomial.X a) ^ (L - 1 - m.1)
  have hNk_B0 : ∀ a m : Fin L, Nk a m ∈ B0 := by
    intro a m
    simp only [Nk, Matrix.of_apply]
    split_ifs with h1 h2
    · exact hHm_B0 m 1
    · exact hHm_B0 m 0
    · have haSk : a ∈ Sk := Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ a⟩⟩
      exact B0.mul_mem (hqj_B0 a haSk) (B0.pow_mem (B0.neg_mem (hX_B0 a haSk)) _)
  have hMN : Mk * Nk = D0 • (1 : Matrix (Fin L) (Fin L) R0) := by
    ext s m
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
    have hpoly_id : Polynomial.C D0 * Polynomial.X ^ (L - 1 - m.1) =
        ∑ a : Fin L, Polynomial.C (Nk a m) * colPoly a := by
      have huniv : (Finset.univ : Finset (Fin L)) = insert k0 (insert k1 Sk) := by
        ext x; simp only [Sk, Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, true_iff]
        by_cases h0 : x = k0
        · left; exact h0
        · by_cases h1 : x = k1
          · right; left; exact h1
          · right; right; exact ⟨h1, h0, trivial⟩
      have hk1_not : k1 ∉ Sk := Finset.notMem_erase k1 _
      have hk0_not : k0 ∉ insert k1 Sk := by
        simp only [Finset.mem_insert, Sk, Finset.mem_erase, not_or]
        exact ⟨hk01, fun h => h.2.1 rfl⟩
      rw [huniv, Finset.sum_insert hk0_not, Finset.sum_insert hk1_not]
      have hSk_sum : ∑ j ∈ Sk, Polynomial.C (Nk j m) * colPoly j =
          ∑ j ∈ Sk, Polynomial.C (qj j * (-MvPolynomial.X j) ^ (L - 1 - m.1)) * colPoly j :=
        Finset.sum_congr rfl fun j hj => by
          have hne0 : j ≠ k0 := fun h => (hSk_ne j hj).1 (congrArg Fin.val h)
          have hne1 : j ≠ k1 := fun h => (hSk_ne j hj).2 (congrArg Fin.val h)
          simp [Nk, hne0, hne1]
      rw [hSk_sum]
      have h01 : Polynomial.C (Nk k0 m) * colPoly k0 + Polynomial.C (Nk k1 m) * colPoly k1 =
          Ptilde * Hm m := by
        simp only [Nk, colPoly, Matrix.of_apply, ↓reduceIte, ite_eq_right hk01.symm]
        conv_rhs => rw [hHm_lin m]
        ring
      rw [← add_assoc, h01, hHm_mul m]
      dsimp only [Gm]; abel
    have hc := congrArg (fun f : Polynomial R0 => f.coeff (L - 1 - s.1)) hpoly_id
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc
    rw [show (∑ a : Fin L, Polynomial.C (Nk a m) * colPoly a).coeff (L - 1 - s.1) =
        ∑ a : Fin L, (Polynomial.C (Nk a m) * colPoly a).coeff (L - 1 - s.1)
        from map_sum (Polynomial.lcoeff R0 (L - 1 - s.1)) _ Finset.univ] at hc
    have hRHS : ∑ a : Fin L, (Polynomial.C (Nk a m) * colPoly a).coeff (L - 1 - s.1) =
        ∑ a : Fin L, Mk s a * Nk a m :=
      Finset.sum_congr rfl fun a _ => by rw [Polynomial.coeff_C_mul, hcol_coeff s a, mul_comm]
    rw [hRHS] at hc
    rw [← hc]
    have hiff : (L - 1 - s.1 = L - 1 - m.1) ↔ s = m :=
      ⟨fun h => Fin.ext (by omega), fun h => by subst h; rfl⟩
    by_cases hsm : s = m
    · rw [ite_eq_left hsm, ite_eq_left (hiff.mpr hsm), mul_one, smul_eq_mul, mul_one]
    · rw [ite_eq_right hsm, ite_eq_right (fun h => hsm (hiff.mp h)), mul_zero, smul_zero]
  -- Also `Nk * Mk = D0`: over a field a right inverse of a square matrix is a left inverse.
  have hNM : Nk * Mk = D0 • (1 : Matrix (Fin L) (Fin L) R0) := by
    let K := FractionRing R0
    let ι : R0 →+* K := algebraMap R0 K
    have hι_inj : Function.Injective ι := IsFractionRing.injective R0 K
    have hD0_K : ι D0 ≠ 0 := fun h0 => hD0_ne (hι_inj (h0.trans (map_zero ι).symm))
    let MkK : Matrix (Fin L) (Fin L) K := Mk.map ι
    let NkK : Matrix (Fin L) (Fin L) K := (ι D0)⁻¹ • (Nk.map ι)
    have h1 : MkK * NkK = 1 := by
      rw [Matrix.mul_smul, ← Matrix.map_mul, hMN]
      apply Matrix.ext; intro s m
      simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply]
      by_cases hsm : s = m
      · subst hsm; simp [inv_mul_cancel₀ hD0_K]
      · simp [hsm]
    have h2 : NkK * MkK = 1 := mul_eq_one_comm.mp h1
    apply Matrix.ext; intro a b
    apply hι_inj
    have h2ab := congrArg (fun M : Matrix (Fin L) (Fin L) K => ι D0 * M a b) h2
    simp only [NkK, MkK, Matrix.smul_mul, Matrix.smul_apply, ← Matrix.map_mul, Matrix.map_apply,
      Matrix.one_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hD0_K, one_mul] at h2ab
    rw [h2ab]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  -- The linear system: `T^R e_{s+1}` is the sum of the products `Mk s a * W a` and of a remainder `Lr` of lower order.
  let W (a : Fin L) : MvPolynomial (Fin L × ℕ) ℚ :=
    if a = k0 then ((FreeBosons.T_poly (𝕜 := ℚ) L)^[R]) (ren0 s1)
    else if a = k1 then ((FreeBosons.T_poly (𝕜 := ℚ) L)^[R]) (ren0 s2)
    else (R.factorial : ℚ) • MvPolynomial.X (a, R)
  have hexp : ∀ s : Fin L, ∃ Lr : MvPolynomial (Fin L × ℕ) ℚ,
      Lr ∈ adjPairJetSubalg L k hk ∧ JetLt R Lr ∧
      ((FreeBosons.T_poly (𝕜 := ℚ) L)^[R]) (ren0 (MvPolynomial.esymm (Fin L) ℚ (s.1 + 1))) =
        (∑ a : Fin L, ren0 (Mk s a) * W a) + Lr := by
    intro s
    have hvars_Sk : ∀ r : ℕ, ∀ j ∈ (esymmOn Sk r).vars, j.1 ≠ k ∧ j.1 ≠ k + 1 :=
      fun r j hj => hSk_ne j (vars_esymmOn_subset Sk r hj)
    obtain ⟨g0, hg0_jet, hg0_mem, hg0_eq⟩ := T_poly_iter_rename_zero_top_Sk hk (esymmOn Sk (s.1 + 1)) (hvars_Sk _) hR
    obtain ⟨g1, hg1_jet, hg1_mem, hg1_eq⟩ := T_poly_iter_rename_zero_top_Sk hk (esymmOn Sk s.1) (hvars_Sk _) hR
    let ePrev : R0 := if s.1 = 0 then 0 else esymmOn Sk (s.1 - 1)
    have hvars_ePrev : ∀ j ∈ ePrev.vars, j.1 ≠ k ∧ j.1 ≠ k + 1 := fun j hj => by
      dsimp only [ePrev] at hj; split_ifs at hj
      · simp at hj
      · exact hvars_Sk _ j hj
    obtain ⟨g2, hg2_jet, hg2_mem, hg2_eq⟩ := T_poly_iter_rename_zero_top_Sk hk ePrev hvars_ePrev hR
    -- The Leibniz rule for `T^R(A * B)`. The terms in which both factors are differentiated have lower order (`mid`).
    have hleib : ∀ (A B : MvPolynomial (Fin L × ℕ) ℚ),
        JetLt 1 A → JetLt 1 B → A ∈ adjPairJetSubalg L k hk → B ∈ adjPairJetSubalg L k hk →
        ∃ mid : MvPolynomial (Fin L × ℕ) ℚ,
          mid ∈ adjPairJetSubalg L k hk ∧ JetLt R mid ∧
          ((FreeBosons.T_poly (𝕜 := ℚ) L)^[R]) (A * B) =
            B * ((FreeBosons.T_poly (𝕜 := ℚ) L)^[R]) A +
            A * ((FreeBosons.T_poly (𝕜 := ℚ) L)^[R]) B + mid := by
      intro A B hAj hBj hAm hBm
      let mid := ∑ j ∈ (Finset.range R).erase 0,
        ((Nat.choose R j : ℕ) : ℚ) •
          ((((FreeBosons.T_poly (𝕜 := ℚ) L)^[j]) A) *
            (((FreeBosons.T_poly (𝕜 := ℚ) L)^[R - j]) B))
      refine ⟨mid, ?_, ?_, ?_⟩
      · exact (adjPairJetSubalg L k hk).sum_mem fun j _ =>
          (adjPairJetSubalg L k hk).smul_mem ((adjPairJetSubalg L k hk).mul_mem
            (T_poly_iter_mem_adjPairJetSubalg hk j hAm)
            (T_poly_iter_mem_adjPairJetSubalg hk (R - j) hBm)) _
      · refine JetLt_sum _ _ fun j hj => ?_
        have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
        have hjR : j < R := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
        exact JetLt_smul _ (JetLt_mul
          (JetLt_mono (by omega) (JetLt_T_poly_iter j hAj))
          (JetLt_mono (by omega) (JetLt_T_poly_iter (R - j) hBj)))
      · rw [iter_T_poly_mul_Q, Finset.sum_range_succ]
        have h0mem : (0 : ℕ) ∈ Finset.range R := Finset.mem_range.mpr (by omega)
        rw [← Finset.add_sum_erase _ _ h0mem]
        simp only [Nat.choose_self, Nat.choose_zero_right, Nat.sub_self, Nat.sub_zero,
          Nat.cast_one, one_smul, Function.iterate_zero_apply]
        dsimp only [mid]; ring
    obtain ⟨m1, hm1_mem, hm1_jet, hm1_eq⟩ := hleib (ren0 s1) (ren0 (esymmOn Sk s.1))
      (JetLt_rename_zero _) (JetLt_rename_zero _) hs1_B0
      (mem_adjPairJetSubalg_of_vars_subset hk (hvars_Sk _))
    obtain ⟨m2, hm2_mem, hm2_jet, hm2_eq⟩ := hleib (ren0 s2) (ren0 ePrev)
      (JetLt_rename_zero _) (JetLt_rename_zero _) hs2_B0
      (mem_adjPairJetSubalg_of_vars_subset hk hvars_ePrev)
    let Lr := g0 + ren0 s1 * g1 + m1 + ren0 s2 * g2 + m2
    refine ⟨Lr, ?_, ?_, ?_⟩
    · exact (adjPairJetSubalg L k hk).add_mem
        ((adjPairJetSubalg L k hk).add_mem
          ((adjPairJetSubalg L k hk).add_mem
            ((adjPairJetSubalg L k hk).add_mem hg0_mem ((adjPairJetSubalg L k hk).mul_mem hs1_B0 hg1_mem))
            hm1_mem)
          ((adjPairJetSubalg L k hk).mul_mem hs2_B0 hg2_mem))
        hm2_mem
    · exact JetLt_add (JetLt_add (JetLt_add (JetLt_add hg0_jet
        (JetLt_mul (JetLt_mono (by omega) (JetLt_rename_zero _)) hg1_jet)) hm1_jet)
        (JetLt_mul (JetLt_mono (by omega) (JetLt_rename_zero _)) hg2_jet)) hm2_jet
    · have hT_add : ∀ A B : MvPolynomial (Fin L × ℕ) ℚ,
          ((FreeBosons.T_poly (𝕜 := ℚ) L)^[R]) (A + B) =
            ((FreeBosons.T_poly (𝕜 := ℚ) L)^[R]) A +
            ((FreeBosons.T_poly (𝕜 := ℚ) L)^[R]) B := by
        intro A B
        have h : ∀ t, ((FreeBosons.T_poly (𝕜 := ℚ) L)^[t]) (A + B) =
            ((FreeBosons.T_poly (𝕜 := ℚ) L)^[t]) A +
            ((FreeBosons.T_poly (𝕜 := ℚ) L)^[t]) B := fun t => by
          induction t with
          | zero => rfl
          | succ t iht => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
              Function.iterate_succ_apply', iht, map_add]
        exact h R
      have hsplit := esymm_split_pair hk s.1
      rw [hsplit, map_add, map_add, map_mul, map_mul, hT_add, hT_add,
        hg0_eq, hm1_eq, hm2_eq, hg1_eq, hg2_eq]
      -- The derivatives of `e_{s+1}` with respect to the variables `x_j` with `j ≠ k, k + 1`.
      have hpderiv_split : ∀ j ∈ Sk,
          MvPolynomial.pderiv j (MvPolynomial.esymm (Fin L) ℚ (s.1 + 1)) =
            MvPolynomial.pderiv j (esymmOn Sk (s.1 + 1)) +
              s1 * MvPolynomial.pderiv j (esymmOn Sk s.1) +
              s2 * MvPolynomial.pderiv j ePrev := by
        intro j hj
        have hne0 : j ≠ k0 := fun h => (hSk_ne j hj).1 (congrArg Fin.val h)
        have hne1 : j ≠ k1 := fun h => (hSk_ne j hj).2 (congrArg Fin.val h)
        have hps1 : MvPolynomial.pderiv j s1 = 0 := by
          simp [s1, map_add, MvPolynomial.pderiv_X_of_ne hne0.symm, MvPolynomial.pderiv_X_of_ne hne1.symm]
        have hps2 : MvPolynomial.pderiv j s2 = 0 := by
          simp [s2, MvPolynomial.pderiv_X_of_ne hne0.symm, MvPolynomial.pderiv_X_of_ne hne1.symm]
        rw [hsplit, map_add, map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul,
          hps1, hps2, zero_mul, zero_mul, zero_add, zero_add]
      have huniv : (Finset.univ : Finset (Fin L)) = insert k0 (insert k1 Sk) := by
        ext x; simp only [Sk, Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, true_iff]
        by_cases h0 : x = k0
        · left; exact h0
        · by_cases h1 : x = k1
          · right; left; exact h1
          · right; right; exact ⟨h1, h0, trivial⟩
      have hk1_not : k1 ∉ Sk := Finset.notMem_erase k1 _
      have hk0_not : k0 ∉ insert k1 Sk := by
        simp only [Finset.mem_insert, Sk, Finset.mem_erase, not_or]
        exact ⟨hk01, fun h => h.2.1 rfl⟩
      have hSk_eq : ∑ j ∈ Sk, ren0 (Mk s j) * W j =
          (R.factorial : ℚ) • (∑ j ∈ Sk, ren0 (MvPolynomial.pderiv j (esymmOn Sk (s.1 + 1))) * MvPolynomial.X (j, R)) +
          ren0 s1 * ((R.factorial : ℚ)
            • (∑ j ∈ Sk, ren0 (MvPolynomial.pderiv j (esymmOn Sk s.1)) * MvPolynomial.X (j, R))) +
          ren0 s2 * ((R.factorial : ℚ) • (∑ j ∈ Sk, ren0 (MvPolynomial.pderiv j ePrev) * MvPolynomial.X (j, R))) := by
        rw [mul_smul_comm, mul_smul_comm, Finset.mul_sum, Finset.mul_sum,
          ← smul_add, ← smul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne0 : j ≠ k0 := fun h => (hSk_ne j hj).1 (congrArg Fin.val h)
        have hne1 : j ≠ k1 := fun h => (hSk_ne j hj).2 (congrArg Fin.val h)
        simp only [Mk, W, Matrix.of_apply, ite_eq_right hne0, ite_eq_right hne1]
        rw [hpderiv_split j hj, map_add, map_add, map_mul, map_mul, mul_smul_comm]
        congr 1; ring
      conv_rhs => rw [huniv, Finset.sum_insert hk0_not, Finset.sum_insert hk1_not, hSk_eq]
      simp only [Mk, W, Matrix.of_apply, ↓reduceIte, ite_eq_right hk01.symm]
      dsimp only [Lr, ePrev, ren0, Sk, k0, k1]
      ring
  choose Lrem hLrem_mem hLrem_jet hLrem_eq using hexp
  -- Multiply the system by `Nk`, and divide the rows for `a ≠ k, k + 1` by `R!`.
  let N (a s : Fin L) : MvPolynomial (Fin L × ℕ) ℚ :=
    if a = k0 ∨ a = k1 then ren0 (Nk a s)
    else ((R.factorial : ℚ)⁻¹) • ren0 (Nk a s)
  refine ⟨N, Lrem, ?_, fun s => ⟨hLrem_mem s, hLrem_jet s⟩, ?_⟩
  · intro a s
    dsimp only [N]
    split_ifs
    · exact ⟨hNk_B0 a s, JetLt_mono (by omega) (JetLt_rename_zero _)⟩
    · exact ⟨(adjPairJetSubalg L k hk).smul_mem (hNk_B0 a s) _,
        JetLt_smul _ (JetLt_mono (by omega) (JetLt_rename_zero _))⟩
  · intro a
    have hsum : ∑ s : Fin L, ren0 (Nk a s) *
          (((FreeBosons.T_poly (𝕜 := ℚ) L)^[R])
            (ren0 (MvPolynomial.esymm (Fin L) ℚ (s.1 + 1))) - Lrem s) =
        ren0 D0 * W a := by
      have hsub : ∀ s : Fin L,
          ((FreeBosons.T_poly (𝕜 := ℚ) L)^[R])
            (ren0 (MvPolynomial.esymm (Fin L) ℚ (s.1 + 1))) - Lrem s =
          ∑ b : Fin L, ren0 (Mk s b) * W b := fun s => (eq_sub_of_add_eq (hLrem_eq s).symm).symm
      simp_rw [hsub, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ b : Fin L, ∑ s : Fin L, ren0 (Nk a s) * (ren0 (Mk s b) * W b) =
          ren0 ((Nk * Mk) a b) * W b := fun b => by
        rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun s _ => by rw [map_mul, mul_assoc]
      simp_rw [hinner, hNM, Matrix.smul_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [hba.symm]
      · intro h; exact absurd (Finset.mem_univ a) h
    by_cases ha0 : a = k0
    · subst ha0
      have hW : W k0 = adjPairJetHom L k hk (MvPolynomial.X (k0, R)) := by
        simp [W, adjPairJetHom, ren0, s1, k0, k1]
      rw [← hW, ← hsum]
      exact Finset.sum_congr rfl fun s _ => by dsimp only [N, ren0]; simp
    · by_cases ha1 : a = k1
      · subst ha1
        have hW : W k1 = adjPairJetHom L k hk (MvPolynomial.X (k1, R)) := by
          simp [W, adjPairJetHom, ren0, s2, k0, k1, hk01.symm]
        rw [← hW, ← hsum]
        exact Finset.sum_congr rfl fun s _ => by dsimp only [N, ren0]; simp
      · have hne0 : a.1 ≠ k := fun h => ha0 (Fin.ext h)
        have hne1 : a.1 ≠ k + 1 := fun h => ha1 (Fin.ext h)
        have hW : W a = (R.factorial : ℚ) • adjPairJetHom L k hk (MvPolynomial.X (a, R)) := by
          simp [W, adjPairJetHom, ha0, ha1, hne0, hne1]
        have hinv : (R.factorial : ℚ)⁻¹ * (R.factorial : ℚ) = 1 :=
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero R))
        have hscaled := congrArg (((R.factorial : ℚ)⁻¹) • ·) hsum
        rw [hW, mul_smul_comm, smul_smul, hinv, one_smul, Finset.smul_sum] at hscaled
        rw [← hscaled]
        exact Finset.sum_congr rfl fun s _ => by
          dsimp only [N, ren0]; rw [ite_eq_right (not_or.mpr ⟨ha0, ha1⟩), smul_mul_assoc]

end JetSpaceChevalley

end W1Infinity.Fock
