module

public import RectangularW.Reduction.ExtRank
public import VertexAlgebraTools.LeadingTerms.Homotopies

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The homotopy for the leading part of the differential

The leading part `δ` of the BRST differential is a linear map from the span of the hatted currents `Ê_x`, `x ∈ 𝔭`, to
the span of the ghosts `c^a`, `a ∈ 𝔪` (`lead`). This file contains a homotopy `κ` for `δ`. For natural numbers `n`, `i`
and for `a, b ∈ I` write

    E^{ni}_{ab} = Ê_{(n,a),(i,b)}   (`negL`),        c^{in}_{ab} = c^{(i,b),(n,a)}   (`ghostL`).

The first letter is zero unless `i ≤ n < L`, and the second one is zero unless `i < n < L`. Then

    δ E^{ni}_{ab} = (-1)^{|b|} (c^{i,n+1}_{ab} - c^{i-1,n}_{ab}),

where the second term is absent for `i = 0`. The indices `a` and `b` do not change. So up to a sign this is the
calculation for one Jordan block of size `L`.

* `ghostHomotopy`: the map `κ` with

      κ c^{in}_{ab} = -(-1)^{|b|} ∑_{m ≥ 0} E^{n+m,i+1+m}_{ab},

  a sum along a diagonal (`diagSum`).
* `lead_ghostHomotopy`: `δκ = 1` on the ghosts.
* `homotopy_lead`: `κδ = 1 - π` on the hatted currents. Here `π` (`centralizerProj`) is the projection with

      π E^{n0}_{ab} = t^{(n+1)}_{ab},      π E^{ni}_{ab} = 0   for i ≥ 1,

  where `t^{(s+1)}_{ab} = ∑_{m ≥ 0} E^{s+m,m}_{ab}`.
* `lead_centralizerL`: `δ` annihilates the vectors `t^{(s+1)}_{ab}` (`centralizerL`). By the homotopy formula these
  vectors, for `s = 0, …, L-1` and `a, b ∈ I`, span the kernel of `δ`. They correspond to the matrices `f^s e_ab` with
  `e_ab = ∑_i E_{(i,a),(i,b)}`, which span the centralizer of the nilpotent matrix `f`.
* `extHomotopy`: the maps `δ` and `κ` on all generators of the algebra of the hatted currents and the ghosts `c`, in the
  form that is needed for the general theorems on differentials with a linear leading part (`LetterHomotopy`). The
  anticommutator `δκ + κδ` is one on the ghosts (`extHomotopy_n_inr`) and `1 - π` on the hatted currents
  (`extHomotopy_n_inl`). Here the base ring is a field.

*Proof.* In `δκ c^{in}_{ab}` the terms with neighbouring values of `m` cancel, and only the first term `c^{in}_{ab}` is
left. For `i ≥ 1` the two terms of `δ E^{ni}_{ab}` are mapped by `κ` to two sums along the same diagonal, and their
difference is the first term `E^{ni}_{ab}`. For `i = 0` there is only one sum, and `κδ E^{n0}_{ab}` is equal to
`-∑_{m ≥ 1} E^{n+m,m}_{ab}`.
-/

@[expose] public section

noncomputable section

namespace RectangularW.Reduction

open VertexAlgebraTools LinearOPE

variable {I : Type*}

section Letters

variable (𝕜 : Type*) [CommRing 𝕜] (p : I → Parity) (L : ℕ)

/-! ### Sums along diagonals -/

/-- The letter `E^{ni}_{ab} = Ê_{(n,a),(i,b)}`, where the columns `n` and `i` are natural numbers. It is zero unless
`i ≤ n < L`. -/
def negL (n i : ℕ) (a b : I) : Neg L I →₀ 𝕜 := if h : i ≤ n ∧ n < L then
  Finsupp.single ⟨((⟨n, h.2⟩, a), (⟨i, h.1.trans_lt h.2⟩, b)), sub_nonpos.mpr (Int.ofNat_le.mpr h.1)⟩ 1 else 0

/-- The sum `∑_{m ≥ 0} E^{n+m,i+m}_{ab}` along a diagonal. The terms with `n + m ≥ L` are zero. -/
def diagSum (n i : ℕ) (a b : I) : Neg L I →₀ 𝕜 := ∑ m ∈ Finset.range L, negL 𝕜 L (n + m) (i + m) a b

/-- The first term of a sum along a diagonal. -/
theorem diagSum_succ (n i : ℕ) (a b : I) :
    diagSum 𝕜 L n i a b = negL 𝕜 L n i a b + diagSum 𝕜 L (n + 1) (i + 1) a b := by
  have h := Finset.sum_range_succ (fun m => negL 𝕜 L (n + m) (i + m) a b) L
  rw [Finset.sum_range_succ', show negL 𝕜 L (n + L) (i + L) a b = 0 from dite_eq_right (by omega)] at h
  simp only [add_zero] at h
  rw [diagSum, ← h, add_comm]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun m _ => by rw [add_right_comm, add_right_comm i]; rfl)

/-- The sum along a diagonal is zero, if there is no column `n`. -/
theorem diagSum_eq_zero {n : ℕ} (hn : L ≤ n) (i : ℕ) (a b : I) : diagSum 𝕜 L n i a b = 0 :=
  Finset.sum_eq_zero fun _ _ => dite_eq_right (by omega)

/-- All letters in the sum along a diagonal have the parity `|a| + |b|` and the degree `i - n`. -/
theorem diagSum_mem (n i : ℕ) (a b : I) : ∀ y ∈ (diagSum 𝕜 L n i a b).support,
    p y.1.1.2 + p y.1.2.2 = p a + p b ∧ deg y.1 = (i : ℤ) - n := by
  suffices h : diagSum 𝕜 L n i a b ∈ Finsupp.supported 𝕜 𝕜
      {y : Neg L I | p y.1.1.2 + p y.1.2.2 = p a + p b ∧ deg y.1 = (i : ℤ) - n} from
    fun y hy => (Finsupp.mem_supported 𝕜 _).mp h hy
  refine Submodule.sum_mem _ fun m _ => ?_
  unfold negL
  split_ifs
  · refine Finsupp.single_mem_supported 𝕜 _ ⟨rfl, ?_⟩
    unfold deg
    push_cast
    ring
  · exact zero_mem _

/-! ### The homotopy -/

/-- **The homotopy** on the ghosts, `κ c^{in}_{ab} = -(-1)^{|b|} ∑_{m ≥ 0} E^{n+m,i+1+m}_{ab}`. -/
def ghostHomotopy (c : Pos L I) : Neg L I →₀ 𝕜 :=
  -(sgn 𝕜 (p c.1.1.2) • diagSum 𝕜 L c.1.2.1 (c.1.1.1 + 1) c.1.2.2 c.1.1.2)

/-- The homotopy maps the ghost `c^a` to currents with the parity of the matrix unit `a` and with the degree
`1 - deg a`. -/
theorem ghostHomotopy_mem (c : Pos L I) : ∀ y ∈ (ghostHomotopy 𝕜 p L c).support,
    p y.1.1.2 + p y.1.2.2 = p c.1.1.2 + p c.1.2.2 ∧ deg y.1 = 1 - deg c.1 := by
  intro y hy
  rw [ghostHomotopy, Finsupp.support_neg] at hy
  obtain ⟨h1, h2⟩ := diagSum_mem 𝕜 p L _ _ _ _ y (Finsupp.support_smul hy)
  exact ⟨h1.trans (Parity.add_comm _ _), h2.trans (by unfold deg; push_cast; ring)⟩

/-- The leading part of the differential on the letters:
`δ E^{n,i+1}_{ab} = (-1)^{|b|} (c^{i+1,n+1}_{ab} - c^{in}_{ab})` for `i < n`. -/
private theorem lead_negL {n i : ℕ} (h : i < n) (a b : I) :
    Finsupp.linearCombination 𝕜 (lead 𝕜 p L) (negL 𝕜 L n (i + 1) a b) =
      sgn 𝕜 (p b) • (ghostL 𝕜 L (i + 1) (n + 1) a b - ghostL 𝕜 L i n a b) := by
  unfold negL
  split_ifs with h1
  · rw [Finsupp.linearCombination_single, one_smul, lead, ite_eq_left (Nat.succ_pos i)]
    rfl
  · rw [map_zero, ghostL, ghostL, dite_eq_right (by omega), dite_eq_right (by omega), sub_zero, smul_zero]

/-- **The homotopy is a right inverse of the leading part of the differential**: `δκ = 1` on the ghosts. -/
theorem lead_ghostHomotopy (c : Pos L I) :
    Finsupp.linearCombination 𝕜 (lead 𝕜 p L) (ghostHomotopy 𝕜 p L c) = Finsupp.single c 1 := by
  obtain ⟨⟨⟨i, b⟩, ⟨n, a⟩⟩, h⟩ := c
  have hin : (i : ℕ) < n := Int.ofNat_lt.mp (sub_pos.mp h)
  have h1 : ∀ m, Finsupp.linearCombination 𝕜 (lead 𝕜 p L) (negL 𝕜 L (n + m) (i + 1 + m) a b) =
      sgn 𝕜 (p b) • (ghostL 𝕜 L (i + (m + 1)) (n + (m + 1)) a b - ghostL 𝕜 L (i + m) (n + m) a b) := fun m => by
    rw [add_right_comm, lead_negL 𝕜 p L (by omega)]
    rfl
  simp only [ghostHomotopy, diagSum, map_neg, map_smul, map_sum, h1]
  -- a telescoping sum
  rw [← Finset.smul_sum, Finset.sum_range_sub fun m => ghostL 𝕜 L (i + m) (n + m) a b, smul_smul, sgn_mul_self,
    one_smul, neg_sub, ghostL, dite_eq_left ⟨hin, n.2⟩, ghostL, dite_eq_right (by omega), sub_zero]
  rfl

/-- The homotopy on the letter `c^{in}_{ab}` for two natural numbers `i < n`. -/
private theorem ghostHomotopy_ghostL {i n : ℕ} (h : i < n) (a b : I) :
    Finsupp.linearCombination 𝕜 (ghostHomotopy 𝕜 p L) (ghostL 𝕜 L i n a b) =
      -(sgn 𝕜 (p b) • diagSum 𝕜 L n (i + 1) a b) := by
  unfold ghostL
  split_ifs with h1
  · rw [Finsupp.linearCombination_single, one_smul]
    rfl
  · rw [map_zero, diagSum_eq_zero 𝕜 L (by omega), smul_zero, neg_zero]

/-- **The vectors of the centralizer**: `centralizerL 𝕜 L (s, a, b)` is the sum
`t^{(s+1)}_{ab} = ∑_{m ≥ 0} E^{s+m,m}_{ab}`, which corresponds to the matrix `f^s e_ab`. It is zero for `s ≥ L`. -/
def centralizerL (i : ℕ × I × I) : Neg L I →₀ 𝕜 := diagSum 𝕜 L i.1 0 i.2.1 i.2.2

/-- **The projection `π`** to the span of the vectors `t^{(s)}_{ab}`: it maps `E^{n0}_{ab}` to `t^{(n+1)}_{ab}`, and
`E^{ni}_{ab}` to zero for `i ≥ 1`. -/
def centralizerProj (x : Neg L I) : Neg L I →₀ 𝕜 :=
  if (x.1.2.1 : ℕ) = 0 then centralizerL 𝕜 L (x.1.1.1, x.1.1.2, x.1.2.2) else 0

/-- **The homotopy formula** `κδ = 1 - π` on the hatted currents. -/
theorem homotopy_lead (x : Neg L I) : Finsupp.linearCombination 𝕜 (ghostHomotopy 𝕜 p L) (lead 𝕜 p L x) =
    Finsupp.single x 1 - centralizerProj 𝕜 L x := by
  obtain ⟨⟨⟨n, a⟩, ⟨i, b⟩⟩, h⟩ := x
  have hin : (i : ℕ) ≤ n := Int.ofNat_le.mp (sub_nonpos.mp h)
  have h1 : Finsupp.single (⟨((n, a), (i, b)), h⟩ : Neg L I) (1 : 𝕜) = negL 𝕜 L n i a b :=
    (dite_eq_left ⟨hin, n.2⟩ : negL 𝕜 L n i a b = _).symm
  have h2 : ∀ x : Neg L I →₀ 𝕜, sgn 𝕜 (p b) • sgn 𝕜 (p b) • x = x := fun x => by rw [smul_smul, sgn_mul_self, one_smul]
  rw [h1, lead, centralizerProj, centralizerL]
  dsimp only
  rw [map_smul, map_sub, ghostHomotopy_ghostL 𝕜 p L (by omega), apply_ite (Finsupp.linearCombination 𝕜 _), map_zero]
  by_cases hi : (i : ℕ) = 0
  · rw [ite_eq_right (by omega), ite_eq_left hi, sub_zero, smul_neg, h2, hi, diagSum_succ 𝕜 L n 0]
    abel
  · rw [ite_eq_left (by omega), ite_eq_right hi, ghostHomotopy_ghostL 𝕜 p L (by omega), Nat.sub_add_cancel (by omega),
      ← neg_add_eq_sub, smul_add, neg_neg, smul_neg, h2, h2, diagSum_succ 𝕜 L n i]
    abel

/-- `δκ = 1` on all combinations of ghosts. -/
private theorem lead_homotopy (l : Pos L I →₀ 𝕜) : Finsupp.linearCombination 𝕜 (lead 𝕜 p L)
    (Finsupp.linearCombination 𝕜 (ghostHomotopy 𝕜 p L) l) = l := by
  rw [map_linComb]
  simp only [lead_ghostHomotopy]
  rw [Finsupp.linearCombination_apply]
  exact (Finset.sum_congr rfl fun c _ => Finsupp.smul_single_one c _).trans l.sum_single

/-- **The vectors `t^{(s)}_{ab}` belong to the kernel of `δ`.** -/
theorem lead_centralizerL (i : ℕ × I × I) :
    Finsupp.linearCombination 𝕜 (lead 𝕜 p L) (centralizerL 𝕜 L i) = 0 := by
  obtain ⟨s, a, b⟩ := i
  by_cases h : s < L
  · -- apply `δ` to the homotopy formula for `E^{s0}_{ab}`
    let x : Neg L I := ⟨((⟨s, h⟩, a), (⟨0, by omega⟩, b)), by unfold deg; dsimp only; omega⟩
    have h1 := congrArg (Finsupp.linearCombination 𝕜 (lead 𝕜 p L)) (homotopy_lead 𝕜 p L x)
    rw [lead_homotopy, map_sub, Finsupp.linearCombination_single, one_smul] at h1
    exact sub_eq_self.mp h1.symm
  · rw [centralizerL, diagSum_eq_zero 𝕜 L (not_lt.mp h), map_zero]

/-! ### The two maps on all generators -/

/-- **The leading part `δ` of the differential** on all generators: it is `lead` on the hatted currents, and zero on the
ghosts `c`. -/
def letterD : Neg L I ⊕ Pos L I → (Neg L I ⊕ Pos L I →₀ 𝕜) :=
  Sum.elim (fun x => (lead 𝕜 p L x).mapDomain .inr) fun _ => 0

/-- **The homotopy `κ`** on all generators: it is `ghostHomotopy` on the ghosts `c`, and zero on the hatted currents. -/
def letterK : Neg L I ⊕ Pos L I → (Neg L I ⊕ Pos L I →₀ 𝕜) :=
  Sum.elim (fun _ => 0) fun c => (ghostHomotopy 𝕜 p L c).mapDomain .inl

private theorem letterD_inl (l : Neg L I →₀ 𝕜) : Finsupp.linearCombination 𝕜 (letterD 𝕜 p L) (l.mapDomain .inl) =
    (Finsupp.linearCombination 𝕜 (lead 𝕜 p L) l).mapDomain .inr := by
  rw [Finsupp.linearCombination_mapDomain]
  exact (map_linComb (Finsupp.lmapDomain 𝕜 𝕜 Sum.inr) _ _).symm

private theorem letterD_inr (l : Pos L I →₀ 𝕜) :
    Finsupp.linearCombination 𝕜 (letterD 𝕜 p L) (l.mapDomain .inr) = 0 := by
  rw [Finsupp.linearCombination_mapDomain]
  exact linComb_eq_zero (fun _ => rfl) l

private theorem letterK_inl (l : Neg L I →₀ 𝕜) :
    Finsupp.linearCombination 𝕜 (letterK 𝕜 p L) (l.mapDomain .inl) = 0 := by
  rw [Finsupp.linearCombination_mapDomain]
  exact linComb_eq_zero (fun _ => rfl) l

private theorem letterK_inr (l : Pos L I →₀ 𝕜) : Finsupp.linearCombination 𝕜 (letterK 𝕜 p L) (l.mapDomain .inr) =
    (Finsupp.linearCombination 𝕜 (ghostHomotopy 𝕜 p L) l).mapDomain .inl := by
  rw [Finsupp.linearCombination_mapDomain]
  exact (map_linComb (Finsupp.lmapDomain 𝕜 𝕜 Sum.inl) _ _).symm

end Letters

variable [Fintype I] [DecidableEq I] {𝕜 : Type*} [Field 𝕜] (p : I → Parity) (L : ℕ) (Ψ : 𝕜)

/-- **The leading part `δ` of the differential with the homotopy `κ`**, as a `LetterHomotopy`: `δ² = 0`, both maps are
odd and preserve the rank, and the anticommutator `n = δκ + κδ` is idempotent. -/
def extHomotopy : LetterHomotopy 𝕜 (extOPE p L Ψ).par (extRank L I) where
  d := letterD 𝕜 p L
  k := letterK 𝕜 p L
  d_mem x c hc := by
    classical
    rcases x with x | a
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
      exact ⟨congrArg (· + Parity.odd) (lead_mem 𝕜 p L x b hb).1, lead_rank 𝕜 p L x b hb⟩
    · exact absurd hc (Finset.notMem_empty _)
  k_mem x c hc := by
    classical
    rcases x with x | a
    · exact absurd hc (Finset.notMem_empty _)
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
      obtain ⟨h1, h2⟩ := ghostHomotopy_mem 𝕜 p L a y hy
      have h3 := extRank_inl y
      have h4 := extRank_inr a
      refine ⟨h1.trans ?_, by omega⟩
      change _ = p a.1.1.2 + p a.1.2.2 + Parity.odd + Parity.odd
      rw [Parity.add_assoc, Parity.add_self, Parity.add_even]
  d_d x := by
    rcases x with x | a
    · exact letterD_inr 𝕜 p L (lead 𝕜 p L x)
    · exact map_zero _
  idem := by
    refine letterAnticomm_idem ?_ ?_ ?_ ?_ <;> rintro (x | a)
    · exact letterD_inr 𝕜 p L (lead 𝕜 p L x)
    · exact map_zero _
    · exact map_zero _
    · exact letterK_inl 𝕜 p L (ghostHomotopy 𝕜 p L a)
    · rw [show letterD 𝕜 p L (.inl x) = (lead 𝕜 p L x).mapDomain .inr from rfl, letterK_inr, letterD_inl, lead_homotopy]
    · rw [show letterD 𝕜 p L (.inr a) = 0 from rfl, map_zero, map_zero]
    · rw [show letterK 𝕜 p L (.inl x) = 0 from rfl, map_zero, map_zero]
    · rw [show letterK 𝕜 p L (.inr a) = (ghostHomotopy 𝕜 p L a).mapDomain .inl from rfl, letterD_inl,
        lead_ghostHomotopy, letterK_inr, Finsupp.linearCombination_single, one_smul]

/-- The anticommutator `n = δκ + κδ` is one on the ghosts `c`. -/
theorem extHomotopy_n_inr (a : Pos L I) : (extHomotopy p L Ψ).n (.inr a) = Finsupp.single (.inr a) 1 := by
  change Finsupp.linearCombination 𝕜 (letterD 𝕜 p L) ((ghostHomotopy 𝕜 p L a).mapDomain .inl) +
    Finsupp.linearCombination 𝕜 (letterK 𝕜 p L) 0 = _
  rw [letterD_inl, lead_ghostHomotopy, map_zero, add_zero, Finsupp.mapDomain_single]

/-- The anticommutator `n = δκ + κδ` is `1 - π` on the hatted currents. -/
theorem extHomotopy_n_inl (x : Neg L I) : (extHomotopy p L Ψ).n (.inl x) =
    Finsupp.single (.inl x) 1 - (centralizerProj 𝕜 L x).mapDomain .inl := by
  change Finsupp.linearCombination 𝕜 (letterD 𝕜 p L) 0 +
    Finsupp.linearCombination 𝕜 (letterK 𝕜 p L) ((lead 𝕜 p L x).mapDomain .inr) = _
  rw [letterK_inr, homotopy_lead, map_zero, zero_add, ← Finsupp.mapDomain_single (f := Sum.inl)]
  exact map_sub (Finsupp.lmapDomain 𝕜 𝕜 Sum.inl) _ _

/-- **The leading part of the differential**: for every generator `x` the difference of `Qx` and of `δx` has a lower
rank than `x`. -/
theorem extDiff_letter [Algebra ℚ 𝕜] (x : Neg L I ⊕ Pos L I) : extDiff p L Ψ (Voa.gen (extOPE p L Ψ) x) -
    Finsupp.linearCombination 𝕜 (Voa.gen (extOPE p L Ψ)) ((extHomotopy p L Ψ).d x) ∈
      rankLT (extOPE p L Ψ) (extRank L I) (extRank L I x) := by
  rcases x with x | a
  · rw [show (extHomotopy p L Ψ).d (.inl x) = (lead 𝕜 p L x).mapDomain .inr from rfl,
      Finsupp.linearCombination_mapDomain]
    exact extDiff_lead p L Ψ x
  · rw [show (extHomotopy p L Ψ).d (.inr a) = 0 from rfl, map_zero, sub_zero]
    exact extDiff_extC_rank p L Ψ a

end RectangularW.Reduction
