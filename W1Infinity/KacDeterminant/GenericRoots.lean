module

public import W1Infinity.KacDeterminant.BoxClasses
public import W1Infinity.KacDeterminant.Polynomial
public import W1Infinity.Boxes.Ideals
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# The vacuum Kac determinant at generic `ε₁, ε₂`

Let `F` be an algebraic closure of the field `ℚ(ε₁, ε₂)` of rational functions. In `F` the parameters `ε₁`, `ε₂` are
linearly independent over `ℚ`, so the theorems of `W1Infinity.Boxes.Ideals` apply to `W_{1+∞}` over `F`, for every
level `ψ ∈ F`. This determines the roots of the vacuum Kac determinant `D_d` as a polynomial in `ψ`.

* `rad_inf_wt_ne_bot_iff_of_independent`: for `ε₁`, `ε₂` linearly independent over `ℚ`, `W_{1+∞}` has a null vector of
  weight `n` if and only if `σ₃ψ + h_b = 0` for a box `b` with a zero coordinate and `(b₁+1)(b₂+1)(b₃+1) ≤ n`.
* `paramHom_vacDet_eq_zero_iff_generic`: the roots of `D_d` in `F` are the numbers `-h_b/σ₃` for the boxes `b` with a
  zero coordinate and `(b₁+1)(b₂+1)(b₃+1) ≤ d`.
* `exists_sigma₃_pow_mul_vacDet`: **the splitting of the vacuum Kac determinant.** There is a finite multiset `S` of
  boxes with a zero coordinate and `(b₁+1)(b₂+1)(b₃+1) ≤ d`, which contains every such box, with
  `σ₃^{|S|} D_d = lc_ψ(D_d) ∏_{b ∈ S} (σ₃ψ + h_b)` in `ℚ[ε₁, ε₂, ψ]`.

*Proof.* A root `ψ₀` of `D_d` in `F` gives a null vector of weight `d` (`rad_inf_wt_eq_bot_iff_vacDet`). So `W_{1+∞}` is
not simple, and `σ₃ψ₀ + h_b = 0` for a box `b` (`isSimple_iff_forall_boxWeight`), which can be taken with a zero
coordinate. Then the null vectors are the ideal of `b` (`rad_eq_boxIdeal`), whose first vector has the weight
`(b₁+1)(b₂+1)(b₃+1)` (`boxIdeal_inf_wt_eq_bot`); so this number is at most `d`. Conversely, at `ψ₀ = -h_b/σ₃` the ideal
of `b` has vectors of every weight `n ≥ (b₁+1)(b₂+1)(b₃+1)` (`boxIdeal_inf_wt`). So all roots of `D_d` lie in the
field `ℚ(ε₁, ε₂)`, and `D_d` is the product of its leading coefficient and of the factors `ψ + h_b/σ₃` over the roots.
Multiplication by `σ₃^{|S|}` clears the denominators, and the identity holds in `ℚ[ε₁, ε₂, ψ]` because the map to `F`
is injective.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA VertexSuperAlgebra

/-! ### The generic point -/

/-- The field `ℚ(ε₁, ε₂)` of rational functions in `ε₁`, `ε₂`. -/
abbrev GenField : Type := FractionRing BiPar

/-- An algebraic closure of `ℚ(ε₁, ε₂)`. -/
abbrev GenClosure : Type := AlgebraicClosure GenField

/-- The parameter `ε₁` in the algebraic closure of `ℚ(ε₁, ε₂)`. -/
def genE₁ : GenClosure := algebraMap BiPar GenClosure BiPar.e₁

/-- The parameter `ε₂` in the algebraic closure of `ℚ(ε₁, ε₂)`. -/
def genE₂ : GenClosure := algebraMap BiPar GenClosure BiPar.e₂

/-- The map from `ℚ[ε₁, ε₂]` to the algebraic closure of `ℚ(ε₁, ε₂)` is injective. -/
theorem algebraMap_genClosure_injective : Function.Injective (algebraMap BiPar GenClosure) := by
  rw [IsScalarTower.algebraMap_eq BiPar GenField GenClosure, RingHom.coe_comp]
  exact (algebraMap GenField GenClosure).injective.comp (IsFractionRing.injective BiPar GenField)

/-- The map from `ℚ[ε₁, ε₂]` to the algebraic closure of `ℚ(ε₁, ε₂)` is the evaluation at `(ε₁, ε₂)`. -/
theorem biParHom_genE : biParHom genE₁ genE₂ = algebraMap BiPar GenClosure := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · -- ring homomorphisms out of `ℚ` are unique
    exact RingHom.congr_fun (Subsingleton.elim ((biParHom genE₁ genE₂).comp MvPolynomial.C)
      ((algebraMap BiPar GenClosure).comp MvPolynomial.C)) r
  · fin_cases i
    · simp [biParHom, genE₁, BiPar.e₁]
    · simp [biParHom, genE₂, BiPar.e₂]

/-- **The generic parameters are linearly independent over `ℚ`.** -/
theorem linearIndependent_genE : LinearIndependent ℚ ![genE₁, genE₂] := by
  have h := ((MvPolynomial.algebraicIndependent_X (Fin 2) ℚ).map'
    (f := IsScalarTower.toAlgHom ℚ BiPar GenClosure) algebraMap_genClosure_injective).linearIndependent
  convert h using 1
  funext i
  fin_cases i <;> rfl

namespace W1Inf

/-! ### Null vectors at linearly independent parameters -/

section Independent

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ : K} {ψ : K}

/-- **The weights of the null vectors at linearly independent parameters.** If `ε₁`, `ε₂` are linearly independent over
`ℚ`, then `W_{1+∞}` has a nonzero null vector of weight `n` if and only if `σ₃ψ + h_b = 0` for a box `b` with a zero
coordinate and `(b₁+1)(b₂+1)(b₃+1) ≤ n`. -/
theorem rad_inf_wt_ne_bot_iff_of_independent (hε : LinearIndependent ℚ ![ε₁, ε₂]) (n : ℕ) :
    rad (vacCoeff K ε₁ ε₂ ψ) ⊓ wt K ε₁ ε₂ ψ n ≠ ⊥ ↔
      ∃ b : Box, (∃ i, b i = 0) ∧ (b 0 + 1) * (b 1 + 1) * (b 2 + 1) ≤ n ∧
        sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b = 0 := by
  constructor
  · intro hne
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    -- the algebra is not simple, so the level is the weight of a box
    have hns : ¬ IsSimple K ε₁ ε₂ ψ := fun hs => hx0 ((isSimple_iff.mp hs) x hx.1)
    rw [isSimple_iff_forall_boxWeight hε] at hns
    push Not at hns
    obtain ⟨c, hc⟩ := hns
    obtain ⟨b, k, h0, rfl⟩ := Box.exists_zero_add c
    rw [boxWeight_add_const] at hc
    refine ⟨b, h0, ?_, hc⟩
    by_contra hlt
    push Not at hlt
    -- the null vectors are the ideal of `b`, which starts at the weight of the cuboid
    have hbot := boxIdeal_inf_wt_eq_bot hε (ψ := ψ) hlt
    rw [← rad_eq_boxIdeal hε hc h0] at hbot
    exact hne hbot
  · rintro ⟨b, h0, hvol, hb⟩
    rw [rad_eq_boxIdeal hε hb h0, boxIdeal_inf_wt]
    obtain ⟨π, hπ, hsize⟩ := PlanePartition.exists_mem_size_eq hvol
    intro hbot
    have hmem : boxState hε ψ π ∈ Submodule.span K (boxState hε ψ '' {π | b ∈ π.boxes ∧ π.size = n}) :=
      Submodule.subset_span ⟨π, ⟨hπ, hsize⟩, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact (boxBasis hε ψ).ne_zero π (by rw [boxBasis_apply]; exact hmem)

end Independent

/-! ### The roots of the vacuum Kac determinant -/

/-- **The roots of the vacuum Kac determinant at generic `ε₁, ε₂`.** In the algebraic closure of `ℚ(ε₁, ε₂)`, the
value of `D_d` at `ψ₀` is zero if and only if `σ₃ψ₀ + h_b = 0` for a box `b` with a zero coordinate and
`(b₁+1)(b₂+1)(b₃+1) ≤ d`. -/
theorem paramHom_vacDet_eq_zero_iff_generic (d : ℕ) (ψ₀ : GenClosure) :
    paramHom genE₁ genE₂ ψ₀ (vacDet d) = 0 ↔
      ∃ b : Box, (∃ i, b i = 0) ∧ (b 0 + 1) * (b 1 + 1) * (b 2 + 1) ≤ d ∧
        sigma₃ genE₁ genE₂ * ψ₀ + boxWeight genE₁ genE₂ b = 0 := by
  rw [← not_iff_not, ← Ne, ← rad_inf_wt_eq_bot_iff_vacDet, ← rad_inf_wt_ne_bot_iff_of_independent
    linearIndependent_genE, not_not]

/-- **The splitting of the vacuum Kac determinant.** There is a finite multiset `S` of boxes with a zero coordinate and
`(b₁+1)(b₂+1)(b₃+1) ≤ d`, which contains every such box, such that `σ₃^{|S|} D_d = lc_ψ(D_d) ∏_{b ∈ S} (σ₃ψ + h_b)`
in `ℚ[ε₁, ε₂, ψ]`. Here `lc_ψ(D_d)` is the leading coefficient of `D_d` as a polynomial in `ψ`. -/
theorem exists_sigma₃_pow_mul_vacDet (d : ℕ) : ∃ S : Multiset Box,
    (∀ b ∈ S, (∃ i, b i = 0) ∧ (b 0 + 1) * (b 1 + 1) * (b 2 + 1) ≤ d) ∧
    (∀ b : Box, (∃ i, b i = 0) → (b 0 + 1) * (b 1 + 1) * (b 2 + 1) ≤ d → b ∈ S) ∧
    sigma₃ Par.e₁ Par.e₂ ^ Multiset.card S * vacDet d =
      lcPsi (vacDet d) * (S.map fun b => sigma₃ Par.e₁ Par.e₂ * Par.ψ + boxWeight Par.e₁ Par.e₂ b).prod := by
  classical
  have hι := algebraMap_genClosure_injective
  set ι := algebraMap BiPar GenClosure with hιdef
  set P := vacDetPoly d with hPdef
  set Q := P.map ι with hQdef
  have hQ0 : Q ≠ 0 := (Polynomial.map_ne_zero_iff hι).mpr (vacDetPoly_ne_zero d)
  have hσ : sigma₃ genE₁ genE₂ ≠ 0 := sigma₃_ne_zero_of_independent linearIndependent_genE
  -- the values of `Q` are the values of `D_d`
  have hval : ∀ a : GenClosure, Q.eval a = paramHom genE₁ genE₂ a (vacDet d) := fun a => by
    rw [paramHom_eq_eval₂, biParHom_genE, hQdef, Polynomial.eval_map]
    rfl
  -- every root is the value `-h_b/σ₃` of a box
  have hroot : ∀ a ∈ Q.roots, ∃ b : Box, (∃ i, b i = 0) ∧ (b 0 + 1) * (b 1 + 1) * (b 2 + 1) ≤ d ∧
      sigma₃ genE₁ genE₂ * a + boxWeight genE₁ genE₂ b = 0 := fun a ha =>
    (paramHom_vacDet_eq_zero_iff_generic d a).mp ((hval a).symm.trans ((Polynomial.mem_roots hQ0).mp ha))
  choose! β hβ0 hβd hβ using hroot
  refine ⟨Q.roots.map β, fun b hb => ?_, fun b h0 hvol => ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
    exact ⟨hβ0 a ha, hβd a ha⟩
  · -- the value of `b` is a root, and its box is `b`
    have ha : sigma₃ genE₁ genE₂ * (-boxWeight genE₁ genE₂ b / sigma₃ genE₁ genE₂) +
        boxWeight genE₁ genE₂ b = 0 := by
      field_simp
      ring
    have haroot : -boxWeight genE₁ genE₂ b / sigma₃ genE₁ genE₂ ∈ Q.roots :=
      (Polynomial.mem_roots hQ0).mpr (by
        rw [Polynomial.IsRoot, hval]
        exact (paramHom_vacDet_eq_zero_iff_generic d _).mpr ⟨b, h0, hvol, ha⟩)
    refine Multiset.mem_map.mpr ⟨_, haroot, ?_⟩
    exact Box.eq_of_boxWeight_eq linearIndependent_genE (hβ0 _ haroot) h0
      (by linear_combination hβ _ haroot - ha)
  -- the identity, first in the algebraic closure
  generalize hS : Multiset.map β Q.roots = S
  have hσι : ι (sigma₃ BiPar.e₁ BiPar.e₂) = sigma₃ genE₁ genE₂ := map_sigma₃ ι _ _
  have hhι : ∀ b : Box, ι (boxWeight BiPar.e₁ BiPar.e₂ b) = boxWeight genE₁ genE₂ b := fun b =>
    map_boxWeight ι _ _ b
  have hcard : Multiset.card S = Multiset.card Q.roots := by rw [← hS, Multiset.card_map]
  have h1 : Polynomial.C (ι P.leadingCoeff) * (Q.roots.map fun a => Polynomial.X - Polynomial.C a).prod = Q := by
    rw [← Polynomial.leadingCoeff_map_of_injective hι]
    exact Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree
  -- each root `a` gives the factor `σ₃(X - a) = σ₃X + h_b`
  have h2 : (Q.roots.map fun a => Polynomial.C (sigma₃ genE₁ genE₂) * (Polynomial.X - Polynomial.C a)) =
      S.map fun b => Polynomial.C (sigma₃ genE₁ genE₂) * Polynomial.X +
        Polynomial.C (boxWeight genE₁ genE₂ b) := by
    rw [← hS, Multiset.map_map]
    refine Multiset.map_congr rfl fun a ha => ?_
    rw [Function.comp_apply, mul_sub, ← Polynomial.C_mul,
      show sigma₃ genE₁ genE₂ * a = -boxWeight genE₁ genE₂ (β a) by linear_combination hβ a ha,
      Polynomial.C_neg, sub_neg_eq_add]
  have e1 : (Q.roots.map fun a => Polynomial.C (sigma₃ genE₁ genE₂) * (Polynomial.X - Polynomial.C a)).prod =
      Polynomial.C (sigma₃ genE₁ genE₂) ^ Multiset.card Q.roots *
        (Q.roots.map fun a => Polynomial.X - Polynomial.C a).prod := by
    rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
  have h3 : Polynomial.C (sigma₃ genE₁ genE₂) ^ Multiset.card S * Q =
      Polynomial.C (ι P.leadingCoeff) * (S.map fun b => Polynomial.C (sigma₃ genE₁ genE₂) * Polynomial.X +
        Polynomial.C (boxWeight genE₁ genE₂ b)).prod := by
    calc Polynomial.C (sigma₃ genE₁ genE₂) ^ Multiset.card S * Q
        = Polynomial.C (sigma₃ genE₁ genE₂) ^ Multiset.card S * (Polynomial.C (ι P.leadingCoeff) *
            (Q.roots.map fun a => Polynomial.X - Polynomial.C a).prod) := by rw [h1]
      _ = Polynomial.C (ι P.leadingCoeff) * (Q.roots.map fun a =>
            Polynomial.C (sigma₃ genE₁ genE₂) * (Polynomial.X - Polynomial.C a)).prod := by rw [e1, hcard]; ring
      _ = _ := by rw [h2]
  -- then in `ℚ[ε₁, ε₂][ψ]`, and in `ℚ[ε₁, ε₂, ψ]`
  have hL : psiEquiv (sigma₃ Par.e₁ Par.e₂ ^ Multiset.card S * vacDet d) =
      Polynomial.C (sigma₃ BiPar.e₁ BiPar.e₂) ^ Multiset.card S * P := by
    rw [map_mul, map_pow, psiEquiv_sigma₃]
    rfl
  have hR : psiEquiv (lcPsi (vacDet d) *
      (S.map fun b => sigma₃ Par.e₁ Par.e₂ * Par.ψ + boxWeight Par.e₁ Par.e₂ b).prod) =
      Polynomial.C P.leadingCoeff * (S.map fun b => Polynomial.C (sigma₃ BiPar.e₁ BiPar.e₂) * Polynomial.X +
        Polynomial.C (boxWeight BiPar.e₁ BiPar.e₂ b)).prod := by
    rw [map_mul, map_multiset_prod, Multiset.map_map]
    congr 1
    · rw [lcPsi, AlgEquiv.apply_symm_apply]
      rfl
    · congr 1
      refine Multiset.map_congr rfl fun b _ => ?_
      rw [Function.comp_apply, map_add, map_mul, psiEquiv_sigma₃, psiEquiv_ψ, psiEquiv_boxWeight]
  refine psiEquiv.injective (hL.trans (Eq.trans ?_ hR.symm))
  refine Polynomial.map_injective ι hι ?_
  rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, hσι, ← hQdef, h3, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun b _ => ?_
  rw [Function.comp_apply, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    Polynomial.map_C, hσι, hhι]

end W1Inf

end W1Infinity
