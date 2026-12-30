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

Let `U_m` be the Miura monomials of `L` free bosons of level `α + 1` (`evalMiuraPBW`,
`W1Infinity.Construction.Monomials`), and write `|m|` for the conformal weight of `m`. This file expands the product
`(U_{m₁})₍ₙ₎U_{m₂}` in the `U_m`, for a fixed number `L` of bosons, the *rank*. The `U_m` are monomials of
Poincaré–Birkhoff–Witt (PBW) type, so the coefficients are called PBW coordinates. The weight of the product is
`w = |m₁| + |m₂| - n - 1` (`prodWeight n m₁ m₂`).

* `exists_unique_wL_prod_coords`: let `n + 1 ≤ |m₁| + |m₂|`, and let `L` be at least `|m₁|`, `|m₂|` and `w`. Then there
  are unique coefficients `c_m` with `(U_{m₁})₍ₙ₎U_{m₂} = ∑ c_m U_m`, where the sum is over all monomials `m` of weight
  `w`. This holds for every element `α` of a commutative `ℚ`-algebra.
* `wLProdCoord L n m₁ m₂ m` is this coefficient `c_m` for the case that `α` is a variable, a polynomial in `ℚ[α]`. It is
  defined as zero if one of the conditions fails or if the weight of `m` is not `w`.
* `evalMiuraPBW_prod_eq_sum_wLProdCoord_Q`: under the same conditions, the coefficients for a rational number `α` are
  the values of these polynomials at `α`.
* `coord_eq_zero_of_conformalWt_ne`: if a combination of Miura monomials with fields of spin at most `L` is homogeneous
  of weight `w`, only monomials of weight `w` have nonzero coefficients.

The proof uses that the span of the Miura monomials with fields of spin at most `L` is closed under products and that
these monomials are linearly independent (`W1Infinity.Construction.FixedRank`). A monomial of weight at most `L`
contains only such fields. For this reason `L` has to be large: if `L < w`, the field `U_w` of `L` bosons vanishes, and
the coefficients are not unique.

How the coefficients depend on `L` is the subject of `W1Infinity.Construction.Interpolation.Coordinates`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Fock

open VertexAlgebraTools

open scoped TensorProduct

section EventuallyRational

/-- The specialization at `α` (`evalAlphaVOA`) commutes with the translation operator: `(T u)(α) = T u(α)`. -/
theorem evalAlphaVOA_T (α : ℚ) {k : ℕ}
    (u : FreeBosons (Polynomial ℚ) k (Polynomial.X + 1)) :
    evalAlphaVOA α (FreeBosons.T u) = FreeBosons.T (evalAlphaVOA α u) := by
  apply FreeBosons.ext
  rw [evalAlphaVOA_val, FreeBosons.T_val, FreeBosons.T_val, evalAlphaVOA_val]
  rcases u with ⟨p⟩
  induction p using MvPolynomial.induction_on with
  | C a => simp [FreeBosons.T_poly_C]
  | add g h hg hh => simp [map_add, hg, hh]
  | mul_X g ir hg =>
    rcases ir with ⟨i, r⟩
    simp only [map_mul, FreeBosons.T_poly_mul, FreeBosons.T_poly_X,
      map_add, MvPolynomial.map_X, hg]
    congr 1
    rw [Algebra.smul_def, Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq,
      map_mul, MvPolynomial.map_C]
    simp

/-- The specialization at `α` (`evalAlphaVOA`) commutes with the renaming of the bosons by a map `f` of their indices
(`renameBosons f`). -/
theorem evalAlphaVOA_renameBosons (α : ℚ) {k₁ k₂ : ℕ} (f : Fin k₁ → Fin k₂)
    (u : FreeBosons (Polynomial ℚ) k₁ (Polynomial.X + 1)) :
    evalAlphaVOA α (FreeBosons.renameBosons f u) =
      FreeBosons.renameBosons f (evalAlphaVOA α u) := by
  apply FreeBosons.ext
  simp only [evalAlphaVOA_val, FreeBosons.renameBosons_val]
  rcases u with ⟨p⟩
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add g h hg hh => simp [map_add, hg, hh]
  | mul_X g ir hg => simp [map_mul, MvPolynomial.map_X, MvPolynomial.rename_X, hg]

/-- The specialization of the Miura field `U_s` of `L` bosons of level `X + 1`, for the parameter `X`, at a rational
number `α` is the Miura field `U_s` of `L` bosons of level `α + 1`. -/
theorem evalAlphaVOA_miuraU (α : ℚ) (L s : ℕ) :
    evalAlphaVOA α (FreeBosons.miuraU Polynomial.X L s) =
      FreeBosons.miuraU α L s := by
  induction L generalizing s with
  | zero =>
    cases s with
    | zero => exact evalAlphaVOA_vac α
    | succ s => exact evalAlphaVOA_zero α
  | succ L ih =>
    cases s with
    | zero => exact evalAlphaVOA_vac α
    | succ s =>
      rw [FreeBosons.miuraU_succ_succ, FreeBosons.miuraU_succ_succ,
        evalAlphaVOA_sub, evalAlphaVOA_add, evalAlphaVOA_prod, evalAlphaVOA_smul,
        Polynomial.eval_X, evalAlphaVOA_T]
      have hemb : ∀ (u : FreeBosons (Polynomial ℚ) L (Polynomial.X + 1)),
          evalAlphaVOA α (FreeBosons.embedSucc u) =
            FreeBosons.embedSucc (evalAlphaVOA α u) := fun u => by
        rw [FreeBosons.embedSucc_apply, FreeBosons.embedSucc_apply]
        exact evalAlphaVOA_renameBosons α Fin.succ u
      have hJ : evalAlphaVOA α (FreeBosons.J (𝕜 := Polynomial ℚ) (L := L + 1)
          (κ := Polynomial.X + 1) 0) = FreeBosons.J 0 := by
        apply FreeBosons.ext; simp [FreeBosons.J_val]
      rw [hemb, hemb, hJ, ih (s + 1), ih s]

/-- The specialization of the Miura monomial of `m` in `L` bosons of level `X + 1`, for the parameter `X`, at a rational
number `α` is the Miura monomial of `m` in `L` bosons of level `α + 1`. -/
theorem evalAlphaVOA_evalMiuraPBW (α : ℚ) (L : ℕ) (m : WMonomial) :
    evalAlphaVOA α (evalMiuraPBW Polynomial.X L m) = evalMiuraPBW α L m := by
  unfold evalMiuraPBW
  have hT_iter : ∀ (r : ℕ) (u : FreeBosons (Polynomial ℚ) L (Polynomial.X + 1)),
      evalAlphaVOA α (((FreeBosons.T (L := L) (κ := Polynomial.X + 1))^[r]) u) =
        ((FreeBosons.T (L := L) (κ := α + 1))^[r]) (evalAlphaVOA α u) := by
    intro r u
    induction r with
    | zero => rfl
    | succ r ihr => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', evalAlphaVOA_T, ihr]
  induction (wMonList m) with
  | nil => exact evalAlphaVOA_vac α
  | cons p tl ih =>
    simp only [List.foldr_cons]
    rw [evalAlphaVOA_prod, hT_iter, evalAlphaVOA_miuraU, ih]

/-- Let `∑ c_m U_m` be a linear combination of Miura monomials of `L` bosons of level `α + 1` that contain only fields
of spin at most `L`, where `α` is an element of a commutative `ℚ`-algebra. If it is homogeneous of conformal weight
`w`, then `c_m = 0` for all monomials `m` whose weight is not `w`. -/
theorem coord_eq_zero_of_conformalWt_ne {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜]
    (α : 𝕜) (L w : ℕ) (s : Finset { m : WMonomial // inFilt L m })
    (c : { m : WMonomial // inFilt L m } → 𝕜)
    (hwt : ConformalWtEq w (∑ x ∈ s, c x • evalMiuraPBW α L x.1)) :
    ∀ x ∈ s, wMonWeight x.1 ≠ w → c x = 0 := by
  classical
  -- The terms of a weight `w' ≠ w` add up to zero. Then the linear independence shows that their coefficients vanish.
  intro x₀ hx₀ hne
  let w' := wMonWeight x₀.1
  let sw' := s.filter fun x => wMonWeight x.1 = w'
  have hsum_zero : ∑ x ∈ sw', c x • evalMiuraPBW α L x.1 = 0 := by
    apply FreeBosons.ext
    apply MvPolynomial.ext
    intro μ
    rw [FreeBosons.zero_val]; simp
    by_cases hμ : FreeBosons.monoWeight μ = w'
    · -- Let `μ` have the weight `w'`. Its coefficient is zero in the whole sum, which has the weight `w ≠ w'`, and
      -- in the sum of the terms whose weight is not `w'`. So it is zero in the sum of the terms of weight `w'`.
      have htot0 : (∑ x ∈ s, c x • evalMiuraPBW α L x.1).val.coeff μ = 0 := by
        by_contra hnz
        have := hwt μ (MvPolynomial.mem_support_iff.mpr hnz)
        exact hne (by omega)
      have hrest0 : (∑ x ∈ s.filter (fun x => wMonWeight x.1 ≠ w'), c x • evalMiuraPBW α L x.1).val.coeff μ = 0 := by
        rw [show (∑ x ∈ s.filter (fun x => wMonWeight x.1 ≠ w'), c x • evalMiuraPBW α L x.1).val =
            ∑ x ∈ s.filter (fun x => wMonWeight x.1 ≠ w'), (c x • evalMiuraPBW α L x.1).val from
          map_sum (FreeBosons.toPolyEquiv (L := L) (κ := α + 1)) _ _,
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
      rw [hsplit, FreeBosons.add_val, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        hrest0, add_zero] at htot0
      exact htot0
    · rw [show (∑ x ∈ sw', c x • evalMiuraPBW α L x.1).val =
          ∑ x ∈ sw', (c x • evalMiuraPBW α L x.1).val from
        map_sum (FreeBosons.toPolyEquiv (L := L) (κ := α + 1)) _ _,
        MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun x hx => ?_
      by_contra hnz
      have hmx := ConformalWtEq_smul (c x) (ConformalWtEq_evalMiuraPBW α L x.1) μ
        (MvPolynomial.mem_support_iff.mpr hnz)
      exact hμ (hmx.trans (Finset.mem_filter.mp hx).2)
  have hlin := linearIndependent_iff'.mp (evalMiuraPBW_linearIndependent_general α L)
  exact hlin sw' c hsum_zero x₀ (Finset.mem_filter.mpr ⟨hx₀, rfl⟩)

/-- The conformal weight `|m₁| + |m₂| - n - 1` of the product `(m₁)₍ₙ₎m₂` of two monomials, where `|m|` is the weight of
`m`. If this number is negative, the value is `0` by definition. -/
abbrev prodWeight (n : ℤ) (m₁ m₂ : WMonomial) : ℕ :=
  Int.toNat ((wMonWeight m₁ : ℤ) + (wMonWeight m₂ : ℤ) - n - 1)

/-- **The coordinates of a product.** Let `U_m` be the Miura monomials of `L` bosons of level `α + 1`, where `α` is an
element of a commutative `ℚ`-algebra, and let `w = |m₁| + |m₂| - n - 1` be the weight of the product
`(U_{m₁})₍ₙ₎U_{m₂}`. If `w ≥ 0`, and `L` is at least `|m₁|`, `|m₂|` and `w`, then there are unique coefficients
`c_m` with `(U_{m₁})₍ₙ₎U_{m₂} = ∑ c_m U_m`, where the sum is over all monomials `m` of weight `w`. -/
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

/-- The coefficient of the Miura monomial of `m₃` in the product `(U_{m₁})₍ₙ₎U_{m₂}` of two Miura monomials of `L`
bosons of level `α + 1`, where `α` is a variable. It is a polynomial in `ℚ[α]`. It is defined as zero if one of the
conditions of `exists_unique_wL_prod_coords` fails, or if the weight of `m₃` is not the weight of the product
(`prodWeight n m₁ m₂`). -/
noncomputable def wLProdCoord (L : ℕ) (n : ℤ) (m₁ m₂ m₃ : WMonomial) : Polynomial ℚ :=
  if h : n + 1 ≤ (wMonWeight m₁ : ℤ) + (wMonWeight m₂ : ℤ) ∧
      wMonWeight m₁ ≤ L ∧ wMonWeight m₂ ≤ L ∧
      prodWeight n m₁ m₂ ≤ L ∧ wMonWeight m₃ = prodWeight n m₁ m₂ then
    Classical.choose (exists_unique_wL_prod_coords (𝕜 := Polynomial ℚ) Polynomial.X L n m₁ m₂
      h.1 h.2.1 h.2.2.1 h.2.2.2.1) ⟨m₃, h.2.2.2.2⟩
  else 0

/-- The product `(U_{m₁})₍ₙ₎U_{m₂}` of two Miura monomials of `L` bosons of level `α + 1`, where `α` is a variable, is
the sum of `wLProdCoord L n m₁ m₂ m₃` times `U_{m₃}` over the monomials `m₃` of weight `prodWeight n m₁ m₂`. The
conditions on `n` and `L` are those of `exists_unique_wL_prod_coords`. -/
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

/-- The product `(U_{m₁})₍ₙ₎U_{m₂}` of two Miura monomials of `L` bosons of level `α + 1` for a rational number `α`. The
coefficients of the monomials `U_{m₃}` of weight `prodWeight n m₁ m₂` are the values of the polynomials
`wLProdCoord L n m₁ m₂ m₃` at `α`. The conditions on `n` and `L` are those of `exists_unique_wL_prod_coords`. -/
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

/-- The coefficient `wLProdCoord L n m₁ m₂ m₃` is zero if the weight `|m₁| + |m₂| - n - 1` of the product is
negative. -/
theorem wLProdCoord_eq_zero_of_lt (L : ℕ) (n : ℤ) (m₁ m₂ m₃ : WMonomial)
    (hgt : (wMonWeight m₁ : ℤ) + (wMonWeight m₂ : ℤ) < n + 1) :
    wLProdCoord L n m₁ m₂ m₃ = 0 := by
  unfold wLProdCoord
  rw [dite_eq_right]
  intro h; omega

/-- The coefficient `wLProdCoord L n m₁ m₂ m₃` is zero if the weight of `m₃` is not the weight of the product
(`prodWeight n m₁ m₂`). -/
theorem wLProdCoord_eq_zero_of_weight_ne (L : ℕ) (n : ℤ) (m₁ m₂ m₃ : WMonomial)
    (hne : wMonWeight m₃ ≠ prodWeight n m₁ m₂) :
    wLProdCoord L n m₁ m₂ m₃ = 0 := by
  unfold wLProdCoord
  rw [dite_eq_right]
  intro h; exact hne h.2.2.2.2

end EventuallyRational

end W1Infinity.Fock
