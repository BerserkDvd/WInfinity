module

public import W1Infinity.Construction.Interpolation.Expressions
public import W1Infinity.Construction.Interpolation.Products
public import W1Infinity.Construction.Interpolation.Rigidity
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Basis.VectorSpace

import Mathlib.Tactic.Ring

/-!
# The structure constants of `W_{1+∞}` are polynomials: a proof by triangularity

Let `U_m = evalMiuraPBW α L m` be the Miura monomial of a PBW monomial `m` in `L` free bosons of level `α + 1`: the
ordered normal-ordered product of the derivatives `Tʳ U_{s+1}` of the Miura fields, one factor for every letter
`(s, r)` of `m`. Fix `n`, `m₁`, `m₂`, and let `w` be the weight of `(U_{m₁})₍ₙ₎U_{m₂}`. If `L` is at least the
weights of `m₁` and `m₂` and at least `w`, the product is a unique combination `∑ c_m U_m` of the Miura monomials of
weight `w`, with coefficients `c_m = wLProdCoord L n m₁ m₂ m` in `ℚ[α]`.

## Main statement

* `structure_constants_polynomial`: every coordinate `c_m` is a polynomial in `α` and in the number `L` of bosons:
  there is one `P ∈ ℚ[α, λ]` with `c_m = P(α, L)` for all these `L`. This is Proposition 4.4.3 of Gaiotto, Rapčák and
  Zhou (arXiv:2309.16929) at matrix rank one, for generators that differ from theirs by derivatives (see `miuraU`).

The proof uses neither the pairing with the dual vacuum module, nor rational functions of `L`, nor the coproduct
of `W_{1+∞}` and the cancellation of poles (§§4.2–4.4 there). It reads the coordinates off the coefficients of the
product at the monomials of the first `w` bosons, triangularly in the polynomial degree. Besides the definition of the
coordinates (the basis of Miura monomials of `W_L`, whose proof uses the coproduct formula of the Miura fields), it
rests on three results: the Miura monomials are values of ordered-index expressions, their components of top
polynomial degree are classical monomials, and the classical monomials are linearly independent.

## Proof

1. *The coefficients at the first `w` bosons are polynomials in `α` and `L`.* The Miura monomials and their products
   are values of ordered-index expressions (`pbwExpr`, `prodExpr`): sums over `i₀ < ⋯ < i_{k-1} < L` of a weight
   polynomial in `α`, `L` and the indices, times a monomial in the bosons `i₀, …, i_{k-1}`. Set the bosons of index
   `≥ w` to zero (`killBosons`). Only the tuples of indices below `w` remain; there are finitely many, and they do not
   depend on `L`. So a linear functional `g` of the polynomials in `w` bosons takes on the result the value of a
   polynomial `exprPoly w g E` at `(α, L)`, for every `L ≥ w` (`functional_killBosons_evalExpr`).
2. *The top component does not depend on `L`.* The homogeneous component of `U_m` of the largest polynomial degree
   `d(m) = ∑ m(s, r)(s + 1)` is the classical monomial `∏ (Tʳ e_{s+1})^{m(s, r)}` in the elementary symmetric
   polynomials `e_{s+1}` of the currents (`evalMiuraPBW_top_deg`). Setting the bosons `w, …, L - 1` to zero sends it
   to the classical monomial of `w` bosons (`killBosons_classicalPBW`): `e_s` of `L` variables becomes `e_s` of `w`
   variables, and `T` keeps the index of every boson.
3. *Dual functionals.* The classical monomials of weight `w` in `w` bosons are linearly independent
   (`classicalPBW_linearIndependent`). So there are linear functionals `φ m'`, one for every monomial `m'` of weight
   `w`, which see only the component of degree `d(m')`, with `φ m'` of the classical monomial of `m` equal to `1` if
   `m = m'` and to `0` otherwise (`exists_dual_classicalPBW`).
4. *A unitriangular matrix.* Let `G m m'` be the polynomial of step 1 for `φ m'` and `U_m`. If `d(m) < d(m')`, the
   component of `U_m` of degree `d(m')` vanishes, so `G m m' = 0`. If `d(m) = d(m')`, this component is the classical
   monomial, so `G m m' = δ_{m m'}`. These identities hold at all `α` and all `L ≥ w`, hence as identities of
   polynomials (`mvPoly2_eq_zero_of_eventually`). So `G` is block triangular with unit matrices on the diagonal, its
   determinant is `1` (`det_eq_one_of_blockUnitriangular`), and its inverse, the adjugate, has polynomial entries.
5. *Solving.* Applying `φ m'` to the product `∑ c_m U_m` gives `b_{m'} = ∑_m c_m G m m'` at `(α, L)`, where `b_{m'}` is
   the polynomial of step 1 for `φ m'` and the product. Hence `c = b · adj G`, a vector of polynomials.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Construction

open W1Infinity.Fock W1Infinity.VOA MvPolynomial

/-! ### Setting the bosons of index `≥ w` to zero -/

section Kill

variable {w L : ℕ} (h : w ≤ L)

/-- The bosons `0, …, w - 1` among the bosons `0, …, L - 1`: the variable `(i, r)` of `w` bosons is the variable
`(i, r)` of `L` bosons. -/
def bosonEmb : Fin w × ℕ → Fin L × ℕ := fun p => (Fin.castLE h p.1, p.2)

/-- Different variables of `w` bosons are different variables of `L` bosons. -/
theorem bosonEmb_injective : Function.Injective (bosonEmb h) := by
  intro p q hpq
  simp only [bosonEmb, Prod.mk.injEq] at hpq
  exact Prod.ext (Fin.castLE_injective h hpq.1) hpq.2

/-- A variable of a boson of index `≥ w` is not a variable of the first `w` bosons. -/
theorem notMem_range_bosonEmb {i : Fin L} (hi : w ≤ i.val) (r : ℕ) : (i, r) ∉ Set.range (bosonEmb h) := by
  rintro ⟨⟨j, s⟩, hj⟩
  simp only [bosonEmb, Prod.mk.injEq] at hj
  have := congrArg Fin.val hj.1
  rw [Fin.val_castLE] at this
  omega

/-- The polynomial in the first `w` bosons obtained by setting the variables of the bosons `w, …, L - 1` to zero. A
monomial in the first `w` bosons keeps its coefficient; the other monomials are removed. -/
abbrev killBosons : MvPolynomial (Fin L × ℕ) ℚ →ₐ[ℚ] MvPolynomial (Fin w × ℕ) ℚ :=
  killCompl (bosonEmb_injective h)

/-- The coefficient of a monomial `μ` in the first `w` bosons after the other bosons are set to zero is the
coefficient of `μ` before. -/
theorem coeff_killBosons (p : MvPolynomial (Fin L × ℕ) ℚ) (μ : Fin w × ℕ →₀ ℕ) :
    (killBosons h p).coeff μ = p.coeff (μ.mapDomain (bosonEmb h)) :=
  coeff_killCompl _

/-- A variable of one of the first `w` bosons is kept. -/
theorem killBosons_X_castLE (i : Fin w) (r : ℕ) :
    killBosons h (X (Fin.castLE h i, r)) = X (i, r) := by
  have e := killCompl_rename_app (bosonEmb_injective h) (X (R := ℚ) (i, r))
  rwa [rename_X] at e

/-- A variable of a boson of index `≥ w` is set to zero. -/
theorem killBosons_X_of_le {i : Fin L} (hi : w ≤ i.val) (r : ℕ) : killBosons h (X (i, r)) = 0 := by
  rw [killBosons, killCompl, aeval_X, dite_eq_right]
  exact notMem_range_bosonEmb h hi r

/-- Constants are kept. -/
theorem killBosons_C (c : ℚ) : killBosons h (C c) = C c := killCompl_C _ c

/-- Setting bosons to zero commutes with the translation `T`, which keeps the index of every boson. -/
theorem killBosons_T_poly (p : MvPolynomial (Fin L × ℕ) ℚ) :
    killBosons h (MultiHeisenbergVOA.T_poly L p) = MultiHeisenbergVOA.T_poly w (killBosons h p) := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [MultiHeisenbergVOA.T_poly_C, map_zero, killBosons_C, MultiHeisenbergVOA.T_poly_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p x hp =>
    rw [MultiHeisenbergVOA.T_poly_mul, map_add, map_mul, map_mul, hp, map_mul, MultiHeisenbergVOA.T_poly_mul]
    congr 2
    -- `T` sends a variable of the boson `i` to a multiple of another variable of the same boson
    obtain ⟨i, r⟩ := x
    by_cases hi : i.val < w
    · obtain ⟨j, rfl⟩ : ∃ j : Fin w, Fin.castLE h j = i := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
      rw [MultiHeisenbergVOA.T_poly_X, map_smul, killBosons_X_castLE, killBosons_X_castLE,
        MultiHeisenbergVOA.T_poly_X]
    · rw [MultiHeisenbergVOA.T_poly_X, map_smul, killBosons_X_of_le h (by omega),
        killBosons_X_of_le h (by omega), map_zero, smul_zero]

/-- Setting bosons to zero commutes with the powers of the translation `T`. -/
theorem killBosons_iterate_T_poly (k : ℕ) (p : MvPolynomial (Fin L × ℕ) ℚ) :
    killBosons h ((MultiHeisenbergVOA.T_poly L)^[k] p) = (MultiHeisenbergVOA.T_poly w)^[k] (killBosons h p) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', killBosons_T_poly, ih]

/-- Setting the bosons `w, …, L - 1` to zero in the elementary symmetric polynomial `e_s` of the currents `X (i, 0)`
of `L` bosons gives `e_s` of the currents `X (i, 0)` of the first `w` bosons. -/
theorem killBosons_esymm (s : ℕ) :
    killBosons h (rename (fun i : Fin L => (i, 0)) (esymm (Fin L) ℚ s)) =
      rename (fun i : Fin w => (i, 0)) (esymm (Fin w) ℚ s) := by
  classical
  let e : Fin w ↪ Fin L := Fin.castLEEmb h
  simp only [esymm, map_sum, map_prod, rename_X]
  -- the subsets of the first `w` bosons
  have hsub : Finset.powersetCard s (Finset.univ.map e) ⊆ Finset.powersetCard s Finset.univ :=
    Finset.powersetCard_mono (Finset.subset_univ _)
  rw [← Finset.sum_subset hsub, Finset.powersetCard_map, Finset.sum_map]
  · refine Finset.sum_congr rfl fun t _ => ?_
    change ∏ x ∈ t.map e, _ = _
    rw [Finset.prod_map]
    exact Finset.prod_congr rfl fun i _ => killBosons_X_castLE h i 0
  · -- a subset with a boson of index `≥ w` contributes zero
    intro t htu ht
    obtain ⟨i, hit, hi⟩ : ∃ i ∈ t, i ∉ Finset.univ.map e := by
      by_contra hall
      push Not at hall
      exact ht (Finset.mem_powersetCard.mpr ⟨hall, (Finset.mem_powersetCard.mp htu).2⟩)
    refine Finset.prod_eq_zero hit (killBosons_X_of_le h ?_ 0)
    by_contra hlt
    exact hi (Finset.mem_map.mpr ⟨⟨i.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)

/-- Setting the bosons `w, …, L - 1` to zero sends the classical monomial of `L` bosons to the classical monomial of
`w` bosons. -/
theorem killBosons_classicalPBW (m : WMonomial) :
    killBosons h (classicalPBW (𝕜 := ℚ) L m) = classicalPBW (𝕜 := ℚ) w m := by
  unfold classicalPBW
  rw [map_finsuppProd]
  refine Finsupp.prod_congr fun p _ => ?_
  rw [map_pow, killBosons_iterate_T_poly, killBosons_esymm]

/-- Renaming the variables of a monomial does not change its degree. -/
theorem monoDeg_mapDomain {σ τ : Type*} (f : σ → τ) (μ : σ →₀ ℕ) : monoDeg (μ.mapDomain f) = monoDeg μ := by
  unfold monoDeg
  exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)

/-- Setting bosons to zero commutes with taking the homogeneous component of a degree. -/
theorem killBosons_homogPart (d : ℕ) (p : MvPolynomial (Fin L × ℕ) ℚ) :
    killBosons h (homogPart d p) = homogPart d (killBosons h p) := by
  ext μ
  rw [coeff_killBosons, coeff_homogPart, coeff_homogPart, coeff_killBosons, monoDeg_mapDomain]

end Kill

/-! ### Ordered-index expressions with the bosons of index `≥ w` set to zero -/

/-- The substitution that keeps the variables `α` and `L` of a weight polynomial and replaces the index variables by
the indices `f 0, …, f (k - 1)` of the bosons. -/
def indexSubst {w k : ℕ} (f : Fin k → Fin w) (i : Fin (2 + k)) : MvPolynomial (Fin 2) ℚ :=
  if h0 : i.1 = 0 then X 0 else if h1 : i.1 = 1 then X 1 else C ((f ⟨i.1 - 2, by omega⟩).val : ℚ)

/-- The polynomial in `α` and `L` that a linear functional `g` of the polynomials in the first `w` bosons takes on
an ordered-index expression, after the bosons of index `≥ w` are set to zero (`functional_killBosons_evalExpr`). -/
def exprPoly (w : ℕ) (g : MvPolynomial (Fin w × ℕ) ℚ →ₗ[ℚ] ℚ) (E : PolyOrdExpr) : MvPolynomial (Fin 2) ℚ :=
  (E.map fun t => ∑ f ∈ OrderedTuples t.k w,
    g (monomial (embedShape f t.shape) 1) • aeval (indexSubst f) t.weight).sum

/-- The polynomial of the empty expression is zero. -/
theorem exprPoly_nil (w : ℕ) (g : MvPolynomial (Fin w × ℕ) ℚ →ₗ[ℚ] ℚ) : exprPoly w g [] = 0 := rfl

/-- The polynomial of an expression is the sum of the contributions of its terms. -/
theorem exprPoly_cons (w : ℕ) (g : MvPolynomial (Fin w × ℕ) ℚ →ₗ[ℚ] ℚ) (t : PolyOrdTerm) (E : PolyOrdExpr) :
    exprPoly w g (t :: E) = ∑ f ∈ OrderedTuples t.k w,
      g (monomial (embedShape f t.shape) 1) • aeval (indexSubst f) t.weight + exprPoly w g E := rfl

section Expressions

variable {w L : ℕ} (h : w ≤ L)

/-- The weight of an ordered-index term at a tuple of bosons among the first `w` is a polynomial in `α` and `L`. -/
theorem evalWeight_castLE {k : ℕ} (P : MvPolynomial (Fin (2 + k)) ℚ) (α : ℚ) (f : Fin k → Fin w) :
    evalWeight P α (Fin.castLE h ∘ f) = evalAL α L (aeval (indexSubst f) P) := by
  unfold evalWeight evalAL
  rw [comp_aeval_apply]
  congr 2
  funext i
  unfold weightEnv indexSubst
  by_cases h0 : i.1 = 0
  · simp [h0]
  · by_cases h1 : i.1 = 1
    · simp [h1]
    · simp [h0, h1, Fin.val_castLE]

/-- An ordered-index term, with the bosons of index `≥ w` set to zero: only the tuples of bosons among the first `w`
remain, and their coefficients are polynomials in `α` and `L`. -/
theorem killBosons_evalTerm (t : PolyOrdTerm) (α : ℚ) :
    killBosons h (evalTerm t α L).val = ∑ f ∈ OrderedTuples t.k w,
      monomial (embedShape f t.shape) (evalAL α L (aeval (indexSubst f) t.weight)) := by
  classical
  change killBosons h (∑ f ∈ OrderedTuples t.k L,
    monomial (embedShape f t.shape) (evalWeight t.weight α f)) = _
  rw [map_sum]
  let ι : (Fin t.k → Fin w) → (Fin t.k → Fin L) := fun f => Fin.castLE h ∘ f
  have hι : Function.Injective ι := fun f g hfg => funext fun a => Fin.castLE_injective h (congrFun hfg a)
  have hsub : (OrderedTuples t.k w).image ι ⊆ OrderedTuples t.k L := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
    exact mem_OrderedTuples.mpr ((Fin.strictMono_castLE h).comp (mem_OrderedTuples.mp hg))
  rw [← Finset.sum_subset hsub, Finset.sum_image fun f _ g _ hfg => hι hfg]
  · refine Finset.sum_congr rfl fun f _ => ?_
    rw [embedShape_comp, evalWeight_castLE]
    exact killCompl_monomial_mapDomain (bosonEmb_injective h)
  · -- a tuple with a boson of index `≥ w` contributes zero
    intro f hf hnot
    have hfm := mem_OrderedTuples.mp hf
    obtain ⟨a, ha⟩ : ∃ a, w ≤ (f a).val := by
      by_contra hall
      push Not at hall
      refine hnot (Finset.mem_image.mpr ⟨fun a => ⟨(f a).val, hall a⟩, ?_, funext fun a => Fin.ext rfl⟩)
      exact mem_OrderedTuples.mpr fun a b hab => Fin.mk_lt_mk.mpr (hfm hab)
    obtain ⟨r, hr⟩ := Finsupp.support_nonempty_iff.mpr (t.shape_ne a)
    refine killCompl_monomial_eq_zero_of_notMem_range (bosonEmb_injective h) _ (a := (f a, r)) ?_
      (notMem_range_bosonEmb h ha r)
    rw [Finsupp.mem_support_iff, embedShape_apply_of_inj hfm.injective]
    exact Finsupp.mem_support_iff.mp hr

/-- **The coefficients at the first `w` bosons are polynomials in `α` and `L`.** For an ordered-index expression
`E` and a linear functional `g` of the polynomials in the first `w` bosons, the value of `g` on the value of `E` in
`L` bosons, with the bosons of index `≥ w` set to zero, is the polynomial `exprPoly w g E` evaluated at `(α, L)`, for
every `L ≥ w`. -/
theorem functional_killBosons_evalExpr (g : MvPolynomial (Fin w × ℕ) ℚ →ₗ[ℚ] ℚ) (E : PolyOrdExpr) (α : ℚ) :
    g (killBosons h (evalExpr E α L).val) = evalAL α L (exprPoly w g E) := by
  induction E with
  | nil => rw [evalExpr_nil, MultiHeisenbergVOA.zero_val, map_zero, map_zero, exprPoly_nil, map_zero]
  | cons t E ih =>
    rw [evalExpr_cons, MultiHeisenbergVOA.add_val, map_add, map_add, ih, exprPoly_cons, map_add (evalAL α L)]
    congr 1
    rw [killBosons_evalTerm, map_sum, map_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul, smul_monomial, smul_eq_mul, mul_one]

end Expressions

/-! ### Dual functionals of the classical monomials -/

section Dual

/-- The homogeneous component of degree `d`, as a linear map. -/
def homogPartLin {σ : Type*} (d : ℕ) : MvPolynomial σ ℚ →ₗ[ℚ] MvPolynomial σ ℚ where
  toFun := homogPart d
  map_add' := homogPart_add d
  map_smul' := homogPart_smul d

/-- Taking the homogeneous component of a degree twice is the same as taking it once. -/
theorem homogPart_homogPart {σ : Type*} (d : ℕ) (p : MvPolynomial σ ℚ) :
    homogPart d (homogPart d p) = homogPart d p := by
  ext μ
  rw [coeff_homogPart, coeff_homogPart]
  split_ifs <;> rfl

/-- The homogeneous component of degree `d` of a homogeneous polynomial of another degree vanishes. -/
theorem homogPart_eq_zero_of_polyDegEq {σ : Type*} {d e : ℕ} (hde : d ≠ e) {p : MvPolynomial σ ℚ}
    (hp : PolyDegEq e p) : homogPart d p = 0 := by
  unfold homogPart
  rw [Finset.filter_false_of_mem fun μ hμ hd => hde (hd.symm.trans (hp μ hμ)), Finset.sum_empty]

/-- A monomial of weight `w` has all its spins at most `w`, so it lies in the filtration piece `F_w`. -/
def toInFilt (w : ℕ) (m : WMonomialOfWeight w) : {m : WMonomial // inFilt w m} :=
  ⟨m.1, inFilt_of_weight_le m.2.le⟩

/-- Different monomials stay different in the filtration piece. -/
theorem toInFilt_injective (w : ℕ) : Function.Injective (toInFilt w) := fun _ _ hab =>
  Subtype.ext (congrArg (Subtype.val : {m : WMonomial // inFilt w m} → WMonomial) hab)

/-- **Dual functionals of the classical monomials.** There are linear functionals `φ m`, one for every monomial `m`
of weight `w`, on the polynomials in `w` bosons, such that `φ m` depends only on the homogeneous component of degree
`d(m)`, and `φ m'` takes the value `1` on the classical monomial of `m` if `m = m'`, and `0` otherwise. -/
theorem exists_dual_classicalPBW (w : ℕ) :
    ∃ φ : WMonomialOfWeight w → MvPolynomial (Fin w × ℕ) ℚ →ₗ[ℚ] ℚ,
      (∀ m p, φ m (homogPart (wMonPolyDeg m.1) p) = φ m p) ∧
      ∀ m m', φ m' (classicalPBW (𝕜 := ℚ) w m.1) = if m = m' then 1 else 0 := by
  let v : WMonomialOfWeight w → MvPolynomial (Fin w × ℕ) ℚ := fun m => classicalPBW (𝕜 := ℚ) w m.1
  -- the classical monomials of weight `w` are linearly independent
  have hv : LinearIndependent ℚ v := (classicalPBW_linearIndependent w).comp (toInFilt w) (toInFilt_injective w)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination ℚ v)
    (LinearMap.ker_eq_bot.mpr hv.fintypeLinearCombination_injective)
  have hgv : ∀ m, g (v m) = Pi.single m 1 := fun m => by
    have e := congrArg (fun F => F (Pi.single m 1)) hg
    simp only [LinearMap.comp_apply, Fintype.linearCombination_apply, LinearMap.id_apply] at e
    rwa [Finset.sum_eq_single m (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul])
      (fun hm => absurd (Finset.mem_univ m) hm), Pi.single_eq_same, one_smul] at e
  refine ⟨fun m => (LinearMap.proj m).comp (g.comp (homogPartLin (wMonPolyDeg m.1))), fun m p => ?_,
    fun m m' => ?_⟩
  · simp only [LinearMap.comp_apply, homogPartLin, LinearMap.coe_mk, AddHom.coe_mk, homogPart_homogPart]
  · simp only [LinearMap.comp_apply, LinearMap.proj_apply, homogPartLin, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hd : wMonPolyDeg m.1 = wMonPolyDeg m'.1
    · rw [← hd, homogPart_eq_self_of_PolyDegEq (PolyDegEq_classicalPBW w m.1)]
      change g (v m) m' = _
      rw [hgv]
      by_cases hmm : m = m'
      · subst hmm
        rw [Pi.single_eq_same, ite_eq_left rfl]
      · rw [Pi.single_eq_of_ne (Ne.symm hmm), ite_eq_right hmm]
    · rw [homogPart_eq_zero_of_polyDegEq (Ne.symm hd) (PolyDegEq_classicalPBW w m.1), map_zero,
        Pi.zero_apply, ite_eq_right fun hmm => hd (by rw [hmm])]

end Dual

/-! ### Block unitriangular matrices -/

/-- A square matrix that is block lower triangular for a degree on its indices, with unit matrices as diagonal
blocks, has determinant `1`: `M i j = 0` if `deg i < deg j`, and `M i j = δ_{ij}` if `deg i = deg j`. -/
theorem det_eq_one_of_blockUnitriangular {ι S : Type*} [Fintype ι] [DecidableEq ι] [CommRing S]
    (deg : ι → ℕ) (M : Matrix ι ι S) (hlt : ∀ i j, deg i < deg j → M i j = 0)
    (heq : ∀ i j, deg i = deg j → M i j = if i = j then 1 else 0) : M.det = 1 := by
  rw [← Matrix.det_transpose]
  have hM : M.transpose.BlockTriangular deg := fun i j hij => hlt j i hij
  rw [hM.det]
  refine Finset.prod_eq_one fun a _ => ?_
  have hblock : M.transpose.toSquareBlock deg a = 1 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    rw [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.transpose_apply, heq j i (hj.trans hi.symm),
      Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij, Ne.symm hij]
  rw [hblock, Matrix.det_one]

/-! ### The structure constants -/

/-- The underlying polynomial of a finite sum of states of free bosons is the sum of the polynomials. -/
theorem val_finsetSum {L : ℕ} {κ : ℚ} {ι : Type*} (s : Finset ι) (f : ι → MultiHeisenbergVOA ℚ L κ) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val :=
  map_sum (MultiHeisenbergVOA.toPolyEquiv (L := L) (κ := κ)) f s

/-- **The structure constants of `W_{1+∞}` are polynomials in `α` and `L`** (the statement of Gaiotto, Rapčák and
Zhou, Proposition 4.4.3, at matrix rank one, proved by triangularity). For every `n` and all monomials `m₁`,
`m₂`, `m₃` there is a polynomial `P(α, λ)` such that, in `L` free bosons, the coefficient of the Miura monomial `U_{m₃}`
in the product `(U_{m₁})₍ₙ₎U_{m₂}` is `P(α, L)`, for every `L` at least the weights of `m₁`, `m₂` and of the
product. -/
theorem structure_constants_polynomial (n : ℤ) (m₁ m₂ m₃ : WMonomial) :
    ∃ P : MvPolynomial (Fin 2) ℚ,
      ∀ L : ℕ, max (max (wMonWeight m₁) (wMonWeight m₂)) (prodWeight n m₁ m₂) ≤ L →
        wLProdCoord L n m₁ m₂ m₃ = evalL L P := by
  classical
  by_cases hn : n + 1 ≤ (wMonWeight m₁ : ℤ) + (wMonWeight m₂ : ℤ)
  swap
  · exact ⟨0, fun L _ => by rw [wLProdCoord_eq_zero_of_lt L n m₁ m₂ m₃ (by omega), map_zero]⟩
  by_cases hw₃ : wMonWeight m₃ = prodWeight n m₁ m₂
  swap
  · exact ⟨0, fun L _ => by rw [wLProdCoord_eq_zero_of_weight_ne L n m₁ m₂ m₃ hw₃, map_zero]⟩
  set w := prodWeight n m₁ m₂
  obtain ⟨φ, hφh, hφc⟩ := exists_dual_classicalPBW w
  -- the values of the functionals on the Miura monomials and on the product, as polynomials in `α` and `L`
  let G : Matrix (WMonomialOfWeight w) (WMonomialOfWeight w) (MvPolynomial (Fin 2) ℚ) :=
    fun m m' => exprPoly w (φ m') (pbwExpr m.1)
  let b : WMonomialOfWeight w → MvPolynomial (Fin 2) ℚ :=
    fun m' => exprPoly w (φ m') (prodExpr n (pbwExpr m₁) (pbwExpr m₂))
  have hG : ∀ (L : ℕ) (hL : w ≤ L) (α : ℚ) m m', evalAL α L (G m m') =
      φ m' (killBosons hL (evalMiuraPBW α L m.1).val) := fun L hL α m m' => by
    rw [← functional_killBosons_evalExpr hL, evalExpr_pbwExpr]
  -- `G` is block lower unitriangular for the polynomial degree `d(m)`
  have hlt : ∀ m m', wMonPolyDeg m.1 < wMonPolyDeg m'.1 → G m m' = 0 := fun m m' hd =>
    mvPoly2_eq_zero_of_eventually (N₀ := w) fun L hL α => by
      rw [hG L hL α, ← hφh, ← killBosons_homogPart,
        homogPart_eq_zero_of_lt hd (evalMiuraPBW_top_deg α L m.1).1, map_zero, map_zero]
  have heq : ∀ m m', wMonPolyDeg m.1 = wMonPolyDeg m'.1 → G m m' = if m = m' then 1 else 0 :=
    fun m m' hd => by
      rw [← sub_eq_zero]
      refine mvPoly2_eq_zero_of_eventually (N₀ := w) fun L hL α => ?_
      rw [map_sub, hG L hL α, ← hφh, ← hd, ← killBosons_homogPart, (evalMiuraPBW_top_deg α L m.1).2.2,
        killBosons_classicalPBW, hφc]
      split_ifs <;> simp
  have hdet : G.det = 1 := det_eq_one_of_blockUnitriangular (fun m => wMonPolyDeg m.1) G hlt heq
  refine ⟨∑ m', b m' * G.adjugate m' ⟨m₃, hw₃⟩, fun L hL => ?_⟩
  have hL₁ : wMonWeight m₁ ≤ L := by omega
  have hL₂ : wMonWeight m₂ ≤ L := by omega
  have hLw : w ≤ L := by omega
  refine Polynomial.funext fun α => ?_
  rw [eval_evalL]
  -- the expansion of the product in the Miura monomials, seen by the functionals
  let c : WMonomialOfWeight w → ℚ := fun m => (wLProdCoord L n m₁ m₂ m.1).eval α
  have hexp := evalMiuraPBW_prod_eq_sum_wLProdCoord_Q α L n m₁ m₂ hn hL₁ hL₂ hLw
  have hb : ∀ m', evalAL α L (b m') = ∑ m, c m * evalAL α L (G m m') := fun m' => by
    have e := congrArg (fun x => φ m' (killBosons hLw x.val)) hexp
    rw [← evalExpr_pbwExpr m₁, ← evalExpr_pbwExpr m₂, ← evalExpr_prodExpr,
      functional_killBosons_evalExpr] at e
    refine e.trans ?_
    rw [val_finsetSum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MultiHeisenbergVOA.smul_val, map_smul, map_smul, smul_eq_mul, hG L hLw α m m']
  -- invert the unitriangular matrix
  let M := (evalAL α L).mapMatrix G
  have hM : M * (evalAL α L).mapMatrix G.adjugate = 1 := by
    rw [AlgHom.map_adjugate, Matrix.mul_adjugate, ← AlgHom.map_det, hdet, map_one, one_smul]
  have hcb : Matrix.vecMul c M = fun m' => evalAL α L (b m') := funext fun m' => by
    rw [hb m']
    rfl
  have hc : c = Matrix.vecMul (fun m' => evalAL α L (b m')) ((evalAL α L).mapMatrix G.adjugate) := by
    rw [← hcb, Matrix.vecMul_vecMul, hM, Matrix.vecMul_one]
  have e := congrFun hc ⟨m₃, hw₃⟩
  change (wLProdCoord L n m₁ m₂ m₃).eval α = _ at e
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun m' _ => ?_
  rw [map_mul]
  rfl

end W1Infinity.Construction
