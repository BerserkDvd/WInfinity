module

public import W1Infinity.Construction.FixedRank
public import W1Infinity.Construction.Weight
public import W1Infinity.Construction.Interpolation.Alpha
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# PBW coordinates of a product at fixed rank
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Fock

open scoped TensorProduct
open W1Infinity.Algebra W1Infinity.VOA

section EventuallyRational

/-- Specialization of `MultiHeisenbergVOA.T` under `evalAlphaVOA α`. -/
theorem evalAlphaVOA_T (α : ℚ) {k : ℕ}
    (u : MultiHeisenbergVOA (Polynomial ℚ) k (Polynomial.X + 1)) :
    evalAlphaVOA α (MultiHeisenbergVOA.T u) = MultiHeisenbergVOA.T (evalAlphaVOA α u) := by
  apply MultiHeisenbergVOA.ext
  rw [evalAlphaVOA_val, MultiHeisenbergVOA.T_val, MultiHeisenbergVOA.T_val, evalAlphaVOA_val]
  rcases u with ⟨p⟩
  induction p using MvPolynomial.induction_on with
  | C a => simp [MultiHeisenbergVOA.T_poly_C]
  | add g h hg hh => simp [map_add, hg, hh]
  | mul_X g ir hg =>
    rcases ir with ⟨i, r⟩
    simp only [map_mul, MultiHeisenbergVOA.T_poly_mul, MultiHeisenbergVOA.T_poly_X,
      map_add, MvPolynomial.map_X, hg]
    congr 1
    rw [Algebra.smul_def, Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq,
      map_mul, MvPolynomial.map_C]
    simp

/-- Specialization of `MultiHeisenbergVOA.renameBosons` under `evalAlphaVOA α`. -/
theorem evalAlphaVOA_renameBosons (α : ℚ) {k₁ k₂ : ℕ} (f : Fin k₁ → Fin k₂)
    (u : MultiHeisenbergVOA (Polynomial ℚ) k₁ (Polynomial.X + 1)) :
    evalAlphaVOA α (MultiHeisenbergVOA.renameBosons f u) =
      MultiHeisenbergVOA.renameBosons f (evalAlphaVOA α u) := by
  apply MultiHeisenbergVOA.ext
  simp only [evalAlphaVOA_val, MultiHeisenbergVOA.renameBosons_val]
  rcases u with ⟨p⟩
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add g h hg hh => simp [map_add, hg, hh]
  | mul_X g ir hg => simp [map_mul, MvPolynomial.map_X, MvPolynomial.rename_X, hg]

/-- Specialization of `MultiHeisenbergVOA.miuraU Polynomial.X L s` under `evalAlphaVOA α`. -/
theorem evalAlphaVOA_miuraU (α : ℚ) (L s : ℕ) :
    evalAlphaVOA α (MultiHeisenbergVOA.miuraU Polynomial.X L s) =
      MultiHeisenbergVOA.miuraU α L s := by
  induction L generalizing s with
  | zero =>
    cases s with
    | zero => exact evalAlphaVOA_vac α
    | succ s => exact evalAlphaVOA_zero α
  | succ L ih =>
    cases s with
    | zero => exact evalAlphaVOA_vac α
    | succ s =>
      rw [MultiHeisenbergVOA.miuraU_succ_succ, MultiHeisenbergVOA.miuraU_succ_succ,
        evalAlphaVOA_sub, evalAlphaVOA_add, evalAlphaVOA_prod, evalAlphaVOA_smul,
        Polynomial.eval_X, evalAlphaVOA_T]
      have hemb : ∀ (u : MultiHeisenbergVOA (Polynomial ℚ) L (Polynomial.X + 1)),
          evalAlphaVOA α (MultiHeisenbergVOA.embedSucc u) =
            MultiHeisenbergVOA.embedSucc (evalAlphaVOA α u) := fun u => by
        rw [MultiHeisenbergVOA.embedSucc_apply, MultiHeisenbergVOA.embedSucc_apply]
        exact evalAlphaVOA_renameBosons α Fin.succ u
      have hJ : evalAlphaVOA α (MultiHeisenbergVOA.J (𝕜 := Polynomial ℚ) (L := L + 1)
          (κ := Polynomial.X + 1) 0) = MultiHeisenbergVOA.J 0 := by
        apply MultiHeisenbergVOA.ext; simp [MultiHeisenbergVOA.J_val]
      rw [hemb, hemb, hJ, ih (s + 1), ih s]

/-- Specialization of `evalMiuraPBW Polynomial.X L m` under `evalAlphaVOA α`. -/
theorem evalAlphaVOA_evalMiuraPBW (α : ℚ) (L : ℕ) (m : WMonomial) :
    evalAlphaVOA α (evalMiuraPBW Polynomial.X L m) = evalMiuraPBW α L m := by
  unfold evalMiuraPBW
  have hT_iter : ∀ (r : ℕ) (u : MultiHeisenbergVOA (Polynomial ℚ) L (Polynomial.X + 1)),
      evalAlphaVOA α (((MultiHeisenbergVOA.T (L := L) (κ := Polynomial.X + 1))^[r]) u) =
        ((MultiHeisenbergVOA.T (L := L) (κ := α + 1))^[r]) (evalAlphaVOA α u) := by
    intro r u
    induction r with
    | zero => rfl
    | succ r ihr => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', evalAlphaVOA_T, ihr]
  induction (wMonList m) with
  | nil => exact evalAlphaVOA_vac α
  | cons p tl ih =>
    simp only [List.foldr_cons]
    rw [evalAlphaVOA_prod, hT_iter, evalAlphaVOA_miuraU, ih]

/-- Homogeneity of PBW coordinates: if a `𝕜`-linear combination of `{evalMiuraPBW α L x.1}`
has exact conformal weight `w`, then every coordinate with `wMonWeight x.1 ≠ w` vanishes. -/
theorem coord_eq_zero_of_conformalWt_ne {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜]
    (α : 𝕜) (L w : ℕ) (s : Finset { m : WMonomial // inFilt L m })
    (c : { m : WMonomial // inFilt L m } → 𝕜)
    (hwt : ConformalWtEq w (∑ x ∈ s, c x • evalMiuraPBW α L x.1)) :
    ∀ x ∈ s, wMonWeight x.1 ≠ w → c x = 0 := by
  classical
  -- Show each weight-slice `w' ≠ w` sums to 0, then apply `evalMiuraPBW_linearIndependent_general`.
  intro x₀ hx₀ hne
  let w' := wMonWeight x₀.1
  let sw' := s.filter fun x => wMonWeight x.1 = w'
  have hsum_zero : ∑ x ∈ sw', c x • evalMiuraPBW α L x.1 = 0 := by
    apply MultiHeisenbergVOA.ext
    apply MvPolynomial.ext
    intro μ
    rw [MultiHeisenbergVOA.zero_val]; simp
    by_cases hμ : MultiHeisenbergVOA.monoWeight μ = w'
    · -- Every monomial in `s \ sw'` has weight ≠ `w'`, while the whole sum has weight `w ≠ w'`,
      -- so the `μ`-coefficient of the whole sum is `0`, and of `s \ sw'` is `0`.
      have htot0 : (∑ x ∈ s, c x • evalMiuraPBW α L x.1).val.coeff μ = 0 := by
        by_contra hnz
        have := hwt μ (MvPolynomial.mem_support_iff.mpr hnz)
        exact hne (by omega)
      have hrest0 : (∑ x ∈ s.filter (fun x => wMonWeight x.1 ≠ w'), c x • evalMiuraPBW α L x.1).val.coeff μ = 0 := by
        rw [show (∑ x ∈ s.filter (fun x => wMonWeight x.1 ≠ w'), c x • evalMiuraPBW α L x.1).val =
            ∑ x ∈ s.filter (fun x => wMonWeight x.1 ≠ w'), (c x • evalMiuraPBW α L x.1).val from
          map_sum (MultiHeisenbergVOA.toPolyEquiv (L := L) (κ := α + 1)) _ _,
          MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun x hx => ?_
        by_contra hnz
        have hmx := ConformalWtEq_smul (c x) (ConformalWtEq_evalMiuraPBW α L x.1) μ
          (MvPolynomial.mem_support_iff.mpr hnz)
        exact (Finset.mem_filter.mp hx).2 (hmx.symm.trans hμ)
      have hsplit : (∑ x ∈ s, c x • evalMiuraPBW α L x.1) =
          (∑ x ∈ sw', c x • evalMiuraPBW α L x.1) +
          (∑ x ∈ s.filter (fun x => wMonWeight x.1 ≠ w'), c x • evalMiuraPBW α L x.1) :=
        (Finset.sum_filter_add_sum_filter_not s (fun x => wMonWeight x.1 = w') _).symm
      rw [hsplit, MultiHeisenbergVOA.add_val, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        hrest0, add_zero] at htot0
      exact htot0
    · rw [show (∑ x ∈ sw', c x • evalMiuraPBW α L x.1).val =
          ∑ x ∈ sw', (c x • evalMiuraPBW α L x.1).val from
        map_sum (MultiHeisenbergVOA.toPolyEquiv (L := L) (κ := α + 1)) _ _,
        MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun x hx => ?_
      by_contra hnz
      have hmx := ConformalWtEq_smul (c x) (ConformalWtEq_evalMiuraPBW α L x.1) μ
        (MvPolynomial.mem_support_iff.mpr hnz)
      exact hμ (hmx.trans (Finset.mem_filter.mp hx).2)
  have hlin := linearIndependent_iff'.mp (evalMiuraPBW_linearIndependent_general α L)
  exact hlin sw' c hsum_zero x₀ (Finset.mem_filter.mpr ⟨hx₀, rfl⟩)

/-- Conformal weight of the `n`-th vertex product `(m₁)_{(n)} m₂` (when `n + 1 ≤ w₁ + w₂`). -/
abbrev prodWeight (n : ℤ) (m₁ m₂ : WMonomial) : ℕ :=
  Int.toNat ((wMonWeight m₁ : ℤ) + (wMonWeight m₂ : ℤ) - n - 1)

/-- Existence and uniqueness of PBW coordinates of weight `prodWeight n m₁ m₂` for `(m₁)_{(n)} m₂` in `wLSubalgebra α L`
if `n + 1 ≤ wMonWeight m₁ + wMonWeight m₂` and `L ≥ max (max (wMonWeight m₁) (wMonWeight m₂)) (prodWeight n m₁ m₂)`. -/
theorem exists_unique_wL_prod_coords {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜]
    (α : 𝕜) (L : ℕ) (n : ℤ) (m₁ m₂ : WMonomial)
    (hn : n + 1 ≤ (wMonWeight m₁ : ℤ) + (wMonWeight m₂ : ℤ))
    (hL₁ : wMonWeight m₁ ≤ L) (hL₂ : wMonWeight m₂ ≤ L)
    (hLw : prodWeight n m₁ m₂ ≤ L) :
    ∃! c : WMonomialOfWeight (prodWeight n m₁ m₂) → 𝕜,
      VertexSuperAlgebra.prod (𝕜 := 𝕜) n (evalMiuraPBW α L m₁) (evalMiuraPBW α L m₂) =
        ∑ m₃ : WMonomialOfWeight (prodWeight n m₁ m₂), c m₃ • evalMiuraPBW α L m₃.1 := by
  classical
  set w := prodWeight n m₁ m₂
  let ι : WMonomialOfWeight w → { m : WMonomial // inFilt L m } :=
    fun m₃ => ⟨m₃.1, inFilt_of_weight_le (m₃.2.symm ▸ hLw)⟩
  have hι_inj : Function.Injective ι :=
    fun a b h => Subtype.ext (congrArg (Subtype.val : { m : WMonomial // inFilt L m } → WMonomial) h)
  have hmem : VertexSuperAlgebra.prod (𝕜 := 𝕜) n (evalMiuraPBW α L m₁) (evalMiuraPBW α L m₂) ∈
      (wLSubalgebra α L).carrier :=
    (wLSubalgebra α L).prod_mem' n
      (evalMiuraPBW_mem_PBWSpan α L (inFilt_of_weight_le hL₁))
      (evalMiuraPBW_mem_PBWSpan α L (inFilt_of_weight_le hL₂))
  let B := wL_pbw_basis α L
  let repr_u := B.repr ⟨_, hmem⟩
  have hexpand : VertexSuperAlgebra.prod (𝕜 := 𝕜) n (evalMiuraPBW α L m₁) (evalMiuraPBW α L m₂) =
      ∑ x ∈ repr_u.support, repr_u x • evalMiuraPBW α L x.1 := by
    have h1 := congrArg Subtype.val (B.linearCombination_repr ⟨_, hmem⟩)
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum] at h1
    dsimp only at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Submodule.coe_smul_of_tower, wL_pbw_basis_apply]
  have hwt : ConformalWtEq w (∑ x ∈ repr_u.support, repr_u x • evalMiuraPBW α L x.1) := by
    rw [← hexpand]
    exact ConformalWtEq_prod (ConformalWtEq_evalMiuraPBW α L m₁)
      (ConformalWtEq_evalMiuraPBW α L m₂) hn
  have hkill := coord_eq_zero_of_conformalWt_ne α L w repr_u.support (fun x => repr_u x) hwt
  let c : WMonomialOfWeight w → 𝕜 := fun m₃ => repr_u (ι m₃)
  have hc_eq : VertexSuperAlgebra.prod (𝕜 := 𝕜) n (evalMiuraPBW α L m₁) (evalMiuraPBW α L m₂) =
      ∑ m₃ : WMonomialOfWeight w, c m₃ • evalMiuraPBW α L m₃.1 := by
    rw [hexpand]
    have hfilt : ∑ x ∈ repr_u.support, repr_u x • evalMiuraPBW α L x.1 =
        ∑ x ∈ repr_u.support.filter (fun x => wMonWeight x.1 = w), repr_u x • evalMiuraPBW α L x.1 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot => ?_
      have hne : wMonWeight x.1 ≠ w := fun heq => hnot (Finset.mem_filter.mpr ⟨hx, heq⟩)
      rw [hkill x hx hne, zero_smul]
    rw [hfilt]
    have himg : ∑ m₃ : WMonomialOfWeight w, c m₃ • evalMiuraPBW α L m₃.1 =
        ∑ x ∈ Finset.univ.image ι, repr_u x • evalMiuraPBW α L x.1 := by
      rw [Finset.sum_image (fun a _ b _ h => hι_inj h)]
    rw [himg]
    refine Finset.sum_subset ?_ ?_
    · intro x hx
      rw [Finset.mem_image]
      exact ⟨⟨x.1, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩
    · intro x hx hnot
      rcases Finset.mem_image.mp hx with ⟨m₃, _, rfl⟩
      have hnotSupp : ι m₃ ∉ repr_u.support := fun hmem_s =>
        hnot (Finset.mem_filter.mpr ⟨hmem_s, m₃.2⟩)
      rw [Finsupp.notMem_support_iff.mp hnotSupp, zero_smul]
  refine ⟨c, hc_eq, ?_⟩
  intro c' hc'
  have hdiff : ∑ m₃ : WMonomialOfWeight w, (c' m₃ - c m₃) • evalMiuraPBW α L m₃.1 = 0 := by
    have h1 : ∑ m₃ : WMonomialOfWeight w, c' m₃ • evalMiuraPBW α L m₃.1 =
        ∑ m₃ : WMonomialOfWeight w, c m₃ • evalMiuraPBW α L m₃.1 := hc'.symm.trans hc_eq
    simp_rw [sub_smul, Finset.sum_sub_distrib, h1, sub_self]
  let f : { m : WMonomial // inFilt L m } → 𝕜 :=
    fun x => if h : wMonWeight x.1 = w then c' ⟨x.1, h⟩ - c ⟨x.1, h⟩ else 0
  have hsum_img : ∑ x ∈ Finset.univ.image ι, f x • evalMiuraPBW α L x.1 = 0 := by
    rw [Finset.sum_image (fun a _ b _ h => hι_inj h)]
    refine (Finset.sum_congr rfl fun m₃ _ => ?_).trans hdiff
    dsimp only [f, ι]
    rw [dite_eq_left m₃.2]
  have hlin := linearIndependent_iff'.mp (evalMiuraPBW_linearIndependent_general α L)
  funext m₃
  have h0 := hlin (Finset.univ.image ι) f hsum_img (ι m₃) (Finset.mem_image_of_mem ι (Finset.mem_univ m₃))
  dsimp only [f, ι] at h0
  rw [dite_eq_left m₃.2] at h0
  exact sub_eq_zero.mp h0

/-- Canonical finite-`L` polynomial-in-`α` PBW structure constant $c^L_{m_1, m_2; n}^{m_3}(\alpha)
\in \mathbb{Q}[\alpha]$ in `wLSubalgebra Polynomial.X L`, defined to be `0` outside the valid
weight/rank range. -/
noncomputable def wLProdCoord (L : ℕ) (n : ℤ) (m₁ m₂ m₃ : WMonomial) : Polynomial ℚ :=
  if h : n + 1 ≤ (wMonWeight m₁ : ℤ) + (wMonWeight m₂ : ℤ) ∧
      wMonWeight m₁ ≤ L ∧ wMonWeight m₂ ≤ L ∧
      prodWeight n m₁ m₂ ≤ L ∧ wMonWeight m₃ = prodWeight n m₁ m₂ then
    Classical.choose (exists_unique_wL_prod_coords (𝕜 := Polynomial ℚ) Polynomial.X L n m₁ m₂
      h.1 h.2.1 h.2.2.1 h.2.2.2.1) ⟨m₃, h.2.2.2.2⟩
  else 0

/-- Exact PBW expansion of `(evalMiuraPBW X L m₁)_{(n)} (evalMiuraPBW X L m₂)` using `wLProdCoord`. -/
theorem evalMiuraPBW_prod_eq_sum_wLProdCoord (L : ℕ) (n : ℤ) (m₁ m₂ : WMonomial)
    (hn : n + 1 ≤ (wMonWeight m₁ : ℤ) + (wMonWeight m₂ : ℤ))
    (hL₁ : wMonWeight m₁ ≤ L) (hL₂ : wMonWeight m₂ ≤ L)
    (hLw : prodWeight n m₁ m₂ ≤ L) :
    VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) n
        (evalMiuraPBW (Polynomial.X : Polynomial ℚ) L m₁)
        (evalMiuraPBW (Polynomial.X : Polynomial ℚ) L m₂) =
      ∑ m₃ : WMonomialOfWeight (prodWeight n m₁ m₂),
        wLProdCoord L n m₁ m₂ m₃.1 • evalMiuraPBW (Polynomial.X : Polynomial ℚ) L m₃.1 := by
  have hspec := (Classical.choose_spec
    (exists_unique_wL_prod_coords (𝕜 := Polynomial ℚ) Polynomial.X L n m₁ m₂ hn hL₁ hL₂ hLw)).1
  rw [hspec]
  refine Finset.sum_congr rfl fun m₃ _ => ?_
  unfold wLProdCoord
  rw [dite_eq_left ⟨hn, hL₁, hL₂, hLw, m₃.2⟩]

/-- Specialized PBW expansion over `ℚ` at every `α : ℚ`. -/
theorem evalMiuraPBW_prod_eq_sum_wLProdCoord_Q (α : ℚ) (L : ℕ) (n : ℤ) (m₁ m₂ : WMonomial)
    (hn : n + 1 ≤ (wMonWeight m₁ : ℤ) + (wMonWeight m₂ : ℤ))
    (hL₁ : wMonWeight m₁ ≤ L) (hL₂ : wMonWeight m₂ ≤ L)
    (hLw : prodWeight n m₁ m₂ ≤ L) :
    VertexSuperAlgebra.prod (𝕜 := ℚ) n (evalMiuraPBW α L m₁) (evalMiuraPBW α L m₂) =
      ∑ m₃ : WMonomialOfWeight (prodWeight n m₁ m₂),
        (wLProdCoord L n m₁ m₂ m₃.1).eval α • evalMiuraPBW α L m₃.1 := by
  have h := congrArg (evalAlphaVOA α) (evalMiuraPBW_prod_eq_sum_wLProdCoord L n m₁ m₂ hn hL₁ hL₂ hLw)
  rw [evalAlphaVOA_prod, evalAlphaVOA_evalMiuraPBW, evalAlphaVOA_evalMiuraPBW, evalAlphaVOA_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun m₃ _ => ?_
  rw [evalAlphaVOA_smul, evalAlphaVOA_evalMiuraPBW]

theorem wLProdCoord_eq_zero_of_lt (L : ℕ) (n : ℤ) (m₁ m₂ m₃ : WMonomial)
    (hgt : (wMonWeight m₁ : ℤ) + (wMonWeight m₂ : ℤ) < n + 1) :
    wLProdCoord L n m₁ m₂ m₃ = 0 := by
  unfold wLProdCoord
  rw [dite_eq_right]
  intro h; omega

theorem wLProdCoord_eq_zero_of_weight_ne (L : ℕ) (n : ℤ) (m₁ m₂ m₃ : WMonomial)
    (hne : wMonWeight m₃ ≠ prodWeight n m₁ m₂) :
    wLProdCoord L n m₁ m₂ m₃ = 0 := by
  unfold wLProdCoord
  rw [dite_eq_right]
  intro h; exact hne h.2.2.2.2

end EventuallyRational

end W1Infinity.Fock
