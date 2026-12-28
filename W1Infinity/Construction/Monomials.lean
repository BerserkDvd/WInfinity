module

public import W1Infinity.Construction.Miura
public import Mathlib.Data.Nat.Pairing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ordered PBW monomials and the rank filtration
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Fock

open scoped TensorProduct
open W1Infinity.Algebra W1Infinity.VOA

/-! ### The PBW basis and the filtration $F_L \mathbf{W}$ (Gaiotto, Rapčák and Zhou, arXiv:2309.16929, Def. 4.2.1) -/

/-- A PBW monomial in the universal $\mathcal{W}_{1+\infty}$ generators $\{T^r U^{(s+1)} : s, r \in \mathbb{N}\}$.
The index `(s, r) : ℕ × ℕ` represents the generator $T^r U^{(s+1)}$ of spin $s + 1$ and conformal
weight $s + r + 1$. -/
abbrev WMonomial : Type := (ℕ × ℕ) →₀ ℕ

/-- Conformal weight of a PBW monomial: $\sum_{(s, r)} m(s, r) (s + r + 1)$. -/
def wMonWeight (m : WMonomial) : ℕ :=
  m.sum fun p k => k * (p.1 + p.2 + 1)

/-- Classical polynomial total degree of a PBW monomial: $\sum_{(s, r)} m(s, r) (s + 1)$. -/
def wMonPolyDeg (m : WMonomial) : ℕ :=
  m.sum fun p k => k * (p.1 + 1)

theorem wMonWeight_zero : wMonWeight 0 = 0 := by simp [wMonWeight]

theorem wMonPolyDeg_zero : wMonPolyDeg 0 = 0 := by simp [wMonPolyDeg]

theorem wMonWeight_single (s r k : ℕ) :
    wMonWeight (Finsupp.single (s, r) k) = k * (s + r + 1) := by
  simp [wMonWeight]

theorem wMonPolyDeg_single (s r k : ℕ) :
    wMonPolyDeg (Finsupp.single (s, r) k) = k * (s + 1) := by
  simp [wMonPolyDeg]

theorem wMonWeight_add (m₁ m₂ : WMonomial) :
    wMonWeight (m₁ + m₂) = wMonWeight m₁ + wMonWeight m₂ := by
  unfold wMonWeight
  rw [Finsupp.sum_add_index']
  · intro _; simp
  · intro _ _ _; ring

theorem wMonPolyDeg_add (m₁ m₂ : WMonomial) :
    wMonPolyDeg (m₁ + m₂) = wMonPolyDeg m₁ + wMonPolyDeg m₂ := by
  unfold wMonPolyDeg
  rw [Finsupp.sum_add_index']
  · intro _; simp
  · intro _ _ _; ring

theorem mem_support_wMonWeight_le {m : WMonomial} {p : ℕ × ℕ} (hp : p ∈ m.support) :
    m p * (p.1 + p.2 + 1) ≤ wMonWeight m :=
  Finset.single_le_sum (f := fun q => m q * (q.1 + q.2 + 1)) (fun _ _ => Nat.zero_le _) hp

theorem mem_support_fst_lt_wMonWeight {m : WMonomial} {p : ℕ × ℕ} (hp : p ∈ m.support) :
    p.1 < wMonWeight m := by
  have hpos : 1 ≤ m p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  have hle := mem_support_wMonWeight_le hp
  have h1 : 1 * (p.1 + p.2 + 1) ≤ m p * (p.1 + p.2 + 1) := Nat.mul_le_mul_right _ hpos
  omega

theorem mem_support_snd_lt_wMonWeight {m : WMonomial} {p : ℕ × ℕ} (hp : p ∈ m.support) :
    p.2 < wMonWeight m := by
  have hpos : 1 ≤ m p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  have hle := mem_support_wMonWeight_le hp
  have h1 : 1 * (p.1 + p.2 + 1) ≤ m p * (p.1 + p.2 + 1) := Nat.mul_le_mul_right _ hpos
  omega

theorem apply_le_wMonWeight (m : WMonomial) (p : ℕ × ℕ) : m p ≤ wMonWeight m := by
  by_cases hp : p ∈ m.support
  · have hle := mem_support_wMonWeight_le hp
    have h1 : m p * 1 ≤ m p * (p.1 + p.2 + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  · have h0 : m p = 0 := Finsupp.notMem_support_iff.mp hp
    omega

/-- The PBW monomials of conformal weight `w`, a finite basis of $\mathbf{W}_{-w}$ (Gaiotto–Rapčák–Zhou, Def. 4.2.1). -/
abbrev WMonomialOfWeight (w : ℕ) : Type := { m : WMonomial // wMonWeight m = w }

/-- Explicit injection of `WMonomialOfWeight w` into `Fin w × Fin w → Fin (w + 1)`. -/
private def encodeWMon (w : ℕ) (m : WMonomialOfWeight w) : Fin w × Fin w → Fin (w + 1) :=
  fun p => ⟨m.1 (p.1.1, p.2.1), by
    have h := apply_le_wMonWeight m.1 (p.1.1, p.2.1)
    rw [m.2] at h
    exact Nat.lt_succ_of_le h⟩

private theorem encodeWMon_injective (w : ℕ) : Function.Injective (encodeWMon w) := by
  intro ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ h
  apply Subtype.ext
  ext ⟨s, r⟩
  by_cases hs : s < w
  · by_cases hr : r < w
    · have hval := congrArg (fun f : Fin w × Fin w → Fin (w + 1) => (f (⟨s, hs⟩, ⟨r, hr⟩)).1) h
      simpa [encodeWMon] using hval
    · have h1 : (s, r) ∉ m₁.support := fun hp => hr (hm₁ ▸ mem_support_snd_lt_wMonWeight hp)
      have h2 : (s, r) ∉ m₂.support := fun hp => hr (hm₂ ▸ mem_support_snd_lt_wMonWeight hp)
      rw [Finsupp.notMem_support_iff.mp h1, Finsupp.notMem_support_iff.mp h2]
  · have h1 : (s, r) ∉ m₁.support := fun hp => hs (hm₁ ▸ mem_support_fst_lt_wMonWeight hp)
    have h2 : (s, r) ∉ m₂.support := fun hp => hs (hm₂ ▸ mem_support_fst_lt_wMonWeight hp)
    rw [Finsupp.notMem_support_iff.mp h1, Finsupp.notMem_support_iff.mp h2]

instance instFiniteWMonomialOfWeight (w : ℕ) : Finite (WMonomialOfWeight w) :=
  Finite.of_injective (encodeWMon w) (encodeWMon_injective w)

noncomputable instance instFintypeWMonomialOfWeight (w : ℕ) : Fintype (WMonomialOfWeight w) :=
  Fintype.ofFinite (WMonomialOfWeight w)

/-- The filtration $F_L \mathbf{W}$ (Gaiotto–Rapčák–Zhou, Def. 4.2.1): a PBW monomial lies in $F_L \mathbf{W}$
iff all its generators $T^r U^{(s+1)}$ have spin $s + 1 \le L$ (i.e. $s < L$). -/
def inFilt (L : ℕ) (m : WMonomial) : Prop :=
  ∀ p ∈ m.support, p.1 < L

/-- **Stabilization of the Filtration** ($\mathbf{W}_{\ge -L} \subset F_L \mathbf{W}$):
every PBW monomial of conformal weight `≤ L` lies in $F_L \mathbf{W}$. -/
theorem inFilt_of_weight_le {L : ℕ} {m : WMonomial} (h : wMonWeight m ≤ L) : inFilt L m :=
  fun _ hp => lt_of_lt_of_le (mem_support_fst_lt_wMonWeight hp) h

/-- Canonical deterministic ordered list of PBW generators (with multiplicity) for `m : WMonomial`,
sorted by `Nat.pair`. -/
def wMonList (m : WMonomial) : List (ℕ × ℕ) :=
  ((m.support.image (fun p => Nat.pair p.1 p.2)).sort (· ≤ ·)).flatMap
    (fun n => List.replicate (m (Nat.unpair n)) (Nat.unpair n))

theorem wMonList_zero : wMonList 0 = [] := by
  simp [wMonList]

theorem wMonList_single_one (p : ℕ × ℕ) : wMonList (Finsupp.single p 1) = [p] := by
  simp [wMonList, Nat.unpair_pair]

theorem prod_map_wMonList {M : Type*} [CommMonoid M] (m : WMonomial) (f : ℕ × ℕ → M) :
    ((wMonList m).map f).prod = m.prod fun p k => (f p) ^ k := by
  have hflat : ∀ (l : List ℕ) (g : ℕ → List M),
      (l.flatMap g).prod = (l.map fun x => (g x).prod).prod := by
    intro l g
    induction l with
    | nil => simp
    | cons a t ih => simp [List.flatMap_cons, List.prod_append, ih]
  unfold wMonList
  rw [List.map_flatMap, hflat]
  have hrep : ∀ n : ℕ, ((List.replicate (m (Nat.unpair n)) (Nat.unpair n)).map f).prod =
      (f (Nat.unpair n)) ^ (m (Nat.unpair n)) := by
    intro n
    rw [List.map_replicate, List.prod_replicate]
  simp only [hrep]
  have hsort : (List.map (fun x => f (Nat.unpair x) ^ m (Nat.unpair x))
      ((Finset.image (fun p : ℕ × ℕ => Nat.pair p.1 p.2) m.support).sort (· ≤ ·))).prod =
      ∏ x ∈ m.support.image (fun p : ℕ × ℕ => Nat.pair p.1 p.2),
        f (Nat.unpair x) ^ m (Nat.unpair x) := by
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.sort_eq]; rfl
  rw [hsort, Finset.prod_image]
  · rw [Finsupp.prod]
    refine Finset.prod_congr rfl fun p _ => by rw [Nat.unpair_pair]
  · intro a _ b _ hab
    have h := congrArg Nat.unpair hab
    simpa [Nat.unpair_pair] using h

theorem sum_map_wMonList (m : WMonomial) (f : ℕ × ℕ → ℕ) :
    ((wMonList m).map f).sum = m.sum fun p k => k * f p := by
  have hflat : ∀ (l : List ℕ) (g : ℕ → List ℕ),
      (l.flatMap g).sum = (l.map fun x => (g x).sum).sum := by
    intro l g
    induction l with
    | nil => simp
    | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]
  unfold wMonList
  rw [List.map_flatMap, hflat]
  have hrep : ∀ n : ℕ, ((List.replicate (m (Nat.unpair n)) (Nat.unpair n)).map f).sum =
      m (Nat.unpair n) * f (Nat.unpair n) := by
    intro n
    rw [List.map_replicate, List.sum_replicate, smul_eq_mul]
  simp only [hrep]
  have hsort : (List.map (fun x => m (Nat.unpair x) * f (Nat.unpair x))
      ((Finset.image (fun p : ℕ × ℕ => Nat.pair p.1 p.2) m.support).sort (· ≤ ·))).sum =
      ∑ x ∈ m.support.image (fun p : ℕ × ℕ => Nat.pair p.1 p.2),
        m (Nat.unpair x) * f (Nat.unpair x) := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq]; rfl
  rw [hsort, Finset.sum_image]
  · rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun p _ => by rw [Nat.unpair_pair]
  · intro a _ b _ hab
    have h := congrArg Nat.unpair hab
    simpa [Nat.unpair_pair] using h

/-- **Quantum Miura PBW Realization** `evalMiuraPBW α L m` in $\mathcal{H}_{\alpha+1}^{\otimes L}$:
normally-ordered product of $T^r U^{(s+1)}_L(\alpha)$ over `(s, r) ∈ wMonList m`. -/
def evalMiuraPBW {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] (α : 𝕜) (L : ℕ) (m : WMonomial) :
    MultiHeisenbergVOA 𝕜 L (α + 1) :=
  (wMonList m).foldr
    (fun p acc =>
      VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1)
        (((MultiHeisenbergVOA.T (L := L) (κ := α + 1))^[p.2])
          (MultiHeisenbergVOA.miuraU α L (p.1 + 1))) acc)
    MultiHeisenbergVOA.vac

theorem evalMiuraPBW_zero {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] (α : 𝕜) (L : ℕ) :
    evalMiuraPBW α L 0 = MultiHeisenbergVOA.vac := by
  simp [evalMiuraPBW, wMonList_zero]

theorem evalMiuraPBW_single_one {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] (α : 𝕜) (L s r : ℕ) :
    evalMiuraPBW α L (Finsupp.single (s, r) 1) =
      ((MultiHeisenbergVOA.T (L := L) (κ := α + 1))^[r])
        (MultiHeisenbergVOA.miuraU α L (s + 1)) := by
  simp only [evalMiuraPBW, wMonList_single_one, List.foldr_cons, List.foldr_nil]
  exact VertexSuperAlgebra.prod_vac_neg_one (𝕜 := 𝕜) _

end W1Infinity.Fock
