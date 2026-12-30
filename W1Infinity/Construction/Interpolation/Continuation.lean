module

public import W1Infinity.Construction.Interpolation.Constants
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Specialization of products at all ranks and over all coefficient algebras

The structure constants `c_{m₃} = wInfStructConst n m₁ m₂ m₃ ∈ ℚ[α, λ]` of `W_{1+∞}` are defined by products of Miura
monomials in a large number of free bosons (`W1Infinity.Construction.Interpolation.Constants`). This file proves that
they describe these products for every number of bosons, the *rank*, and over every commutative `ℚ`-algebra.

* `evalMiuraPBW_prod_eq_sum_wInfStructConst_all_L`: let `α` be an element of a commutative `ℚ`-algebra. In `L` free
  bosons of level `α + 1`, for every natural number `L`, every integer `n` and all monomials `m₁`, `m₂`,

  `(U_{m₁})₍ₙ₎U_{m₂} = ∑ c_{m₃}(α, L) U_{m₃}`,

  where the sum is over the monomials `m₃` of weight `|m₁| + |m₂| - n - 1`, and `|m|` is the weight of `m`. The product
  is zero if `|m₁| + |m₂| < n + 1`.

For small `L` some of the `U_{m₃}` vanish, and the formula does not determine the coefficients.

The proof has two steps. The difference of both sides is the value of an ordered-index expression
(`W1Infinity.Construction.Interpolation.Expressions`), a sum over increasing tuples of bosons whose coefficients are
polynomials in `α`, `L` and the numbers of these bosons. So the coefficient of a given monomial in the bosons is a
polynomial in `L`, and the difference vanishes for all `L` if it vanishes for all large `L` (`evalExpr_eq_zero_all_L`).
This gives the formula for rational `α`, and then for a variable `α`.

The second step replaces the variable by an element `α` of an arbitrary commutative `ℚ`-algebra. This specialization,
`evalAlphaVOAK α`, preserves all products (`evalAlphaVOAK_prod`) and the Miura monomials (`evalAlphaVOAK_evalMiuraPBW`).
`eval2Param α lam` is the value of a polynomial in `ℚ[α, λ]` at two elements of such an algebra.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Fock

open VertexAlgebraTools

open scoped TensorProduct

section AllLContinuation

/-- The term with the same shapes as `t` whose polynomial is the one of `t`, multiplied by a polynomial `P` in `α` and
`L`. -/
def scaleTerm (P : MvPolynomial (Fin 2) ℚ) (t : PolyOrdTerm) : PolyOrdTerm where
  k := t.k
  shape := t.shape
  shape_ne := t.shape_ne
  weight := MvPolynomial.rename (fun i : Fin 2 => Fin.castAdd t.k i) P * t.weight

/-- The expression in which the polynomials of all terms of `E` are multiplied by a polynomial `P` in `α` and `L`. -/
def scaleExpr (P : MvPolynomial (Fin 2) ℚ) (E : PolyOrdExpr) : PolyOrdExpr :=
  E.map (scaleTerm P)

/-- A polynomial `P` in `α` and `L`, regarded as a polynomial in `α`, `L` and `k` indices, has the value `P(α, L)` at
every tuple of indices. -/
theorem evalWeight_rename_castAdd {k L : ℕ} (P : MvPolynomial (Fin 2) ℚ) (α : ℚ)
    (f : Fin k → Fin L) :
    evalWeight (MvPolynomial.rename (fun i : Fin 2 => Fin.castAdd k i) P) α f =
      evalAL α L P := by
  unfold evalWeight evalAL
  rw [MvPolynomial.aeval_rename]
  congr 1; congr 1
  funext i
  fin_cases i <;> simp [weightEnv]

/-- The value of the term `scaleTerm P t` is `P(α, L)` times the value of `t`. -/
theorem evalTerm_scaleTerm (P : MvPolynomial (Fin 2) ℚ) (t : PolyOrdTerm) (α : ℚ) (L : ℕ) :
    evalTerm (scaleTerm P t) α L = evalAL α L P • evalTerm t α L := by
  apply FreeBosons.ext
  change ∑ f ∈ OrderedTuples t.k L,
      MvPolynomial.monomial (embedShape f t.shape)
        (evalWeight (MvPolynomial.rename (fun i : Fin 2 => Fin.castAdd t.k i) P * t.weight) α f) =
    evalAL α L P • ∑ f ∈ OrderedTuples t.k L,
      MvPolynomial.monomial (embedShape f t.shape) (evalWeight t.weight α f)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  unfold evalWeight
  rw [map_mul]
  change MvPolynomial.monomial (embedShape f t.shape)
      (evalWeight (MvPolynomial.rename (fun i : Fin 2 => Fin.castAdd t.k i) P) α f *
        evalWeight t.weight α f) = _
  rw [evalWeight_rename_castAdd, MvPolynomial.smul_monomial, smul_eq_mul]
  rfl

/-- The value of the expression `scaleExpr P E` is `P(α, L)` times the value of `E`. -/
theorem evalExpr_scaleExpr (P : MvPolynomial (Fin 2) ℚ) (E : PolyOrdExpr) (α : ℚ) (L : ℕ) :
    evalExpr (scaleExpr P E) α L = evalAL α L P • evalExpr E α L := by
  induction E with
  | nil => simp [scaleExpr]
  | cons t tl ih =>
    unfold scaleExpr at ih ⊢
    simp only [List.map_cons, evalExpr_cons, smul_add]
    rw [evalTerm_scaleTerm, ih]

/-- **From large to small numbers of bosons.** If the value of an expression `E` is zero for all rational numbers `α`
and all natural numbers `L ≥ N₀`, for some `N₀`, then it is zero for all `α` and all natural numbers `L`. -/
theorem evalExpr_eq_zero_all_L {E : PolyOrdExpr} {N₀ : ℕ}
    (h : ∀ L : ℕ, N₀ ≤ L → ∀ α : ℚ, evalExpr E α L = 0) :
    ∀ (L : ℕ) (α : ℚ), evalExpr E α L = 0 := by
  classical
  intro L α
  apply FreeBosons.ext
  apply MvPolynomial.ext
  intro μ
  rw [FreeBosons.zero_val]
  change (evalExpr E α L).val.coeff μ = (0 : MvPolynomial (Fin L × ℕ) ℚ).coeff μ
  have hzero_coeff : ∀ {M : ℕ} (ν : Fin M × ℕ →₀ ℕ),
      (0 : MvPolynomial (Fin M × ℕ) ℚ).coeff ν = 0 := fun _ => rfl
  rw [hzero_coeff]
  -- Let `k₀` be the number of the bosons in `μ`, `f₀` the increasing tuple of these bosons, and `s₀` their shapes.
  let S : Finset (Fin L) := activeBosons μ
  let k₀ : ℕ := S.card
  let e : Fin k₀ ↪o Fin L := S.orderEmbOfFin rfl
  let f₀ : Fin k₀ → Fin L := fun a => e a
  have hf₀_sm : StrictMono f₀ := e.strictMono
  let s₀ : Fin k₀ → (ℕ →₀ ℕ) := fun a =>
    Finsupp.comapDomain (fun r : ℕ => (f₀ a, r)) μ (fun _ _ _ _ h => (Prod.mk.inj h).2)
  have hs₀_ne : ∀ a : Fin k₀, s₀ a ≠ 0 := by
    intro a h0
    have hmem : f₀ a ∈ S := S.orderEmbOfFin_mem rfl a
    rcases Finset.mem_image.mp hmem with ⟨⟨j, r⟩, hμ, hj⟩
    dsimp only at hj
    have hval : s₀ a r = 0 := by rw [h0]; rfl
    have hcom : s₀ a r = μ (f₀ a, r) := Finsupp.comapDomain_apply _ _ _ _
    rw [← hj] at hcom
    exact Finsupp.mem_support_iff.mp hμ (hcom.symm.trans hval)
  have hμ_eq : embedShape f₀ s₀ = μ := by
    ext ⟨j, r⟩
    by_cases hj : j ∈ S
    · have hmem_img : j ∈ Set.range f₀ := by
        have hrg : Set.range (⇑e) = (S : Set (Fin L)) := Finset.range_orderEmbOfFin S rfl
        rw [hrg]; exact hj
      rcases hmem_img with ⟨a, rfl⟩
      rw [embedShape_apply_of_inj hf₀_sm.injective]
      exact Finsupp.comapDomain_apply _ _ _ _
    · have hnot : ∀ a : Fin k₀, f₀ a ≠ j := fun a ha =>
        hj (ha ▸ S.orderEmbOfFin_mem rfl a)
      rw [embedShape_apply_of_notMem f₀ s₀ hnot r]
      symm
      by_contra hnz
      exact hj (Finset.mem_image.mpr ⟨(j, r), Finsupp.mem_support_iff.mpr hnz, rfl⟩)
  -- The polynomial `Q` in one variable `L'`: the sum over all terms of `E` with the shapes `s₀`. In the polynomial
  -- of such a term insert the number `α` and the indices of the bosons in `f₀`, and `L'` for the number of bosons.
  let termPoly (t : PolyOrdTerm) : Polynomial ℚ :=
    if hmatch : ∃ hk : t.k = k₀, ∀ a : Fin t.k, t.shape a = s₀ (Fin.cast hk a) then
      MvPolynomial.aeval (fun i : Fin (2 + t.k) =>
        if h0 : i.val = 0 then Polynomial.C α
        else if h1 : i.val = 1 then Polynomial.X
        else Polynomial.C ((f₀ ⟨i.val - 2, by have := hmatch.choose; omega⟩).val : ℚ)) t.weight
    else 0
  let Q : Polynomial ℚ := (E.map termPoly).sum
  -- For `L' ≥ L` the value `Q(L')` is the coefficient of the same monomial in the value of `E` for `L'` bosons.
  have hcoeff_eq : ∀ (L' : ℕ) (hLL' : L ≤ L'),
      (evalExpr E α L').val.coeff (embedShape (fun a : Fin k₀ => Fin.castLE hLL' (f₀ a)) s₀) =
        Q.eval (L' : ℚ) := by
    intro L' hLL'
    let f₀' : Fin k₀ → Fin L' := fun a => Fin.castLE hLL' (f₀ a)
    have hf₀'_sm : StrictMono f₀' := fun a b hab => hf₀_sm hab
    have hterm_eq : ∀ t : PolyOrdTerm,
        (evalTerm t α L').val.coeff (embedShape f₀' s₀) = (termPoly t).eval (L' : ℚ) := by
      intro t
      change (MvPolynomial.lcoeff ℚ (embedShape f₀' s₀))
        (∑ f ∈ OrderedTuples t.k L',
          MvPolynomial.monomial (embedShape f t.shape) (evalWeight t.weight α f)) = _
      rw [map_sum]
      dsimp only [termPoly]
      by_cases hmatch : ∃ hk : t.k = k₀, ∀ a : Fin t.k, t.shape a = s₀ (Fin.cast hk a)
      · rw [dite_eq_left hmatch]
        rcases hmatch with ⟨hk, hsh⟩
        let g₀ : Fin t.k → Fin L' := fun a => f₀' (Fin.cast hk a)
        have hg₀_mem : g₀ ∈ OrderedTuples t.k L' :=
          mem_OrderedTuples.mpr fun a b hab => hf₀'_sm hab
        rw [Finset.sum_eq_single g₀]
        · have hemb : embedShape g₀ t.shape = embedShape f₀' s₀ :=
            (embedShape_eq_iff (mem_OrderedTuples.mp hg₀_mem) hf₀'_sm t.shape_ne hs₀_ne).mpr
              ⟨hk, fun _ => rfl, hsh⟩
          change (MvPolynomial.monomial (embedShape g₀ t.shape) (evalWeight t.weight α g₀)).coeff
            (embedShape f₀' s₀) = _
          rw [hemb, MvPolynomial.coeff_monomial, ite_eq_left rfl]
          -- The value of the polynomial of `t` at `α`, `L'` and `g₀` is the value of `termPoly t` at `L'`.
          unfold evalWeight
          have heval_comp : ∀ P : MvPolynomial (Fin (2 + t.k)) ℚ,
              (MvPolynomial.aeval (fun i : Fin (2 + t.k) =>
                if h0 : i.val = 0 then Polynomial.C α
                else if h1 : i.val = 1 then Polynomial.X
                else Polynomial.C ((f₀ ⟨i.val - 2, by omega⟩).val : ℚ)) P).eval (L' : ℚ) =
              MvPolynomial.aeval (weightEnv (L := L') α g₀) P := by
            intro P
            induction P using MvPolynomial.induction_on with
            | C c => simp
            | add p q hp hq => rw [map_add, Polynomial.eval_add, map_add, hp, hq]
            | mul_X p i hp =>
              simp only [map_mul, Polynomial.eval_mul, hp, MvPolynomial.aeval_X]
              congr 1
              dsimp only [weightEnv]
              by_cases h0 : i.val = 0
              · rw [dite_eq_left h0, dite_eq_left h0, Polynomial.eval_C]
              · rw [dite_eq_right h0, dite_eq_right h0]
                by_cases h1 : i.val = 1
                · rw [dite_eq_left h1, dite_eq_left h1, Polynomial.eval_X]
                · rw [dite_eq_right h1, dite_eq_right h1, Polynomial.eval_C]
                  rfl
          exact (heval_comp t.weight).symm
        · intro f hf hfne
          change (MvPolynomial.monomial (embedShape f t.shape) (evalWeight t.weight α f)).coeff
            (embedShape f₀' s₀) = 0
          rw [MvPolynomial.coeff_monomial]
          have hne_emb : embedShape f t.shape ≠ embedShape f₀' s₀ := by
            intro heq
            rcases (embedShape_eq_iff (mem_OrderedTuples.mp hf) hf₀'_sm t.shape_ne hs₀_ne).mp heq with
              ⟨hk', hfeq, _⟩
            exact hfne (funext fun a => hfeq a)
          exact ite_eq_right hne_emb
        · intro hnot; exact absurd hg₀_mem hnot
      · rw [dite_eq_right hmatch, Polynomial.eval_zero]
        refine Finset.sum_eq_zero fun f hf => ?_
        change (MvPolynomial.monomial (embedShape f t.shape) (evalWeight t.weight α f)).coeff
          (embedShape f₀' s₀) = 0
        rw [MvPolynomial.coeff_monomial]
        have hne_emb : embedShape f t.shape ≠ embedShape f₀' s₀ := by
          intro heq
          rcases (embedShape_eq_iff (mem_OrderedTuples.mp hf) hf₀'_sm t.shape_ne hs₀_ne).mp heq with
            ⟨hk', _, hsh'⟩
          exact hmatch ⟨hk', hsh'⟩
        exact ite_eq_right hne_emb
    -- The sum over the terms of `E`.
    have hlist : ∀ l : PolyOrdExpr,
        (evalExpr l α L').val.coeff (embedShape f₀' s₀) =
          ((l.map termPoly).sum).eval (L' : ℚ) := by
      intro l
      induction l with
      | nil => simp [evalExpr]
      | cons t tl ih =>
        simp only [evalExpr_cons, FreeBosons.add_val, List.map_cons, List.sum_cons,
          Polynomial.eval_add]
        have hadd : ((evalTerm t α L').val + (evalExpr tl α L').val).coeff (embedShape f₀' s₀) =
            (evalTerm t α L').val.coeff (embedShape f₀' s₀) +
            (evalExpr tl α L').val.coeff (embedShape f₀' s₀) :=
          map_add (MvPolynomial.lcoeff ℚ (embedShape f₀' s₀)) _ _
        rw [hadd, hterm_eq t, ih]
    exact hlist E
  -- So `Q` vanishes at all `L' ≥ max N₀ L`, and hence `Q = 0`. Its value at `L' = L` is the coefficient of `μ`.
  have hQ0 : Q = 0 := by
    refine poly_eq_zero_of_eval_nat_eventually (N₀ := max N₀ L) fun L' hL' => ?_
    have hLL' : L ≤ L' := le_trans (le_max_right _ _) hL'
    rw [← hcoeff_eq L' hLL', h L' (le_trans (le_max_left _ _) hL') α,
      FreeBosons.zero_val, hzero_coeff]
  have hL_self := hcoeff_eq L (le_refl L)
  rw [hQ0, Polynomial.eval_zero] at hL_self
  have hcast : (fun a : Fin k₀ => Fin.castLE (le_refl L) (f₀ a)) = f₀ := by
    funext a; ext; rfl
  rw [hcast, hμ_eq] at hL_self
  exact hL_self

/-- The value of the polynomial `P(α, L) ∈ ℚ[α]` at a rational number `α` is the value of `P` at `(α, L)`. -/
theorem evalL_eval_eq_evalAL (α : ℚ) (L : ℕ) (P : MvPolynomial (Fin 2) ℚ) :
    (evalL L P).eval α = evalAL α L P := by
  induction P using MvPolynomial.induction_on with
  | C c => unfold evalL evalAL; simp
  | add p q hp hq => simp [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, map_mul, hp]
    fin_cases i <;> simp [evalL, evalAL]

/-- The products of Miura monomials for a rational number `α`: in `L` free bosons of level `α + 1`, for every natural
number `L`, every integer `n` and all monomials `m₁` and `m₂`

`(U_{m₁})₍ₙ₎U_{m₂} = ∑ c_{m₃}(α, L) U_{m₃}`,

where `c_{m₃} = wInfStructConst n m₁ m₂ m₃` are the structure constants of `W_{1+∞}`, and the sum is over the
monomials `m₃` of weight `|m₁| + |m₂| - n - 1`. The product is zero if `|m₁| + |m₂| < n + 1`. Here `|m|` is the
weight of `m`. For large `L` this is the definition of the structure constants, and `evalExpr_eq_zero_all_L` gives
the formula for all `L`. -/
theorem evalMiuraPBW_prod_eq_sum_wInfStructConst_all_L_Q (α : ℚ) (L : ℕ) (n : ℤ)
    (m₁ m₂ : WMonomial) :
    VertexSuperAlgebra.prod (𝕜 := ℚ) n (evalMiuraPBW α L m₁) (evalMiuraPBW α L m₂) =
      if n + 1 ≤ (wMonWeight m₁ : ℤ) + (wMonWeight m₂ : ℤ) then
        ∑ m₃ : WMonomialOfWeight (prodWeight n m₁ m₂),
          evalAL α L (wInfStructConst n m₁ m₂ m₃.1) • evalMiuraPBW α L m₃.1
      else 0 := by
  classical
  by_cases hn : n + 1 ≤ (wMonWeight m₁ : ℤ) + (wMonWeight m₂ : ℤ)
  · rw [ite_eq_left hn]
    let w := prodWeight n m₁ m₂
    let E : PolyOrdExpr :=
      prodExpr n (pbwExpr m₁) (pbwExpr m₂) ++
        ((Finset.univ : Finset (WMonomialOfWeight w)).toList).flatMap fun m₃ =>
          scaleExpr (-(wInfStructConst n m₁ m₂ m₃.1)) (pbwExpr m₃.1)
    have hevalE : ∀ (L' : ℕ) (α' : ℚ),
        evalExpr E α' L' =
          VertexSuperAlgebra.prod (𝕜 := ℚ) n (evalMiuraPBW α' L' m₁) (evalMiuraPBW α' L' m₂) -
            ∑ m₃ : WMonomialOfWeight w,
              evalAL α' L' (wInfStructConst n m₁ m₂ m₃.1) • evalMiuraPBW α' L' m₃.1 := by
      intro L' α'
      dsimp only [E]
      rw [evalExpr_append, evalExpr_prodExpr, evalExpr_pbwExpr, evalExpr_pbwExpr, evalExpr_flatMap]
      have hlist :
          (((Finset.univ : Finset (WMonomialOfWeight w)).toList).map fun m₃ =>
            evalExpr (scaleExpr (-(wInfStructConst n m₁ m₂ m₃.1)) (pbwExpr m₃.1)) α' L').sum =
          -(∑ m₃ : WMonomialOfWeight w,
            evalAL α' L' (wInfStructConst n m₁ m₂ m₃.1) • evalMiuraPBW α' L' m₃.1) := by
        simp_rw [evalExpr_scaleExpr, evalExpr_pbwExpr, map_neg, neg_smul]
        have hto : ∀ (s : Finset (WMonomialOfWeight w))
            (g : WMonomialOfWeight w → FreeBosons ℚ L' (α' + 1)),
            (s.toList.map g).sum = ∑ x ∈ s, g x := fun s g => by
          rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
        rw [hto, Finset.sum_neg_distrib]
      rw [hlist, sub_eq_add_neg]
    have hbig : ∀ L' : ℕ, max (max (wMonWeight m₁) (wMonWeight m₂)) w ≤ L' → ∀ α' : ℚ,
        evalExpr E α' L' = 0 := by
      intro L' hL' α'
      rw [hevalE L' α', sub_eq_zero]
      have hpoly := evalMiuraPBW_prod_eq_sum_wLProdCoord L' n m₁ m₂ hn
        (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL')
        (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL')
        (le_trans (le_max_right _ _) hL')
      have hq := congrArg (evalAlphaVOA α') hpoly
      rw [evalAlphaVOA_prod, evalAlphaVOA_evalMiuraPBW, evalAlphaVOA_evalMiuraPBW,
        evalAlphaVOA_sum] at hq
      rw [hq]
      refine Finset.sum_congr rfl fun m₃ _ => ?_
      rw [evalAlphaVOA_smul, evalAlphaVOA_evalMiuraPBW,
        wLProdCoord_eq_evalL_wInfStructConst L' n m₁ m₂ m₃.1 hL', evalL_eval_eq_evalAL]
    exact sub_eq_zero.mp ((hevalE L α).symm.trans (evalExpr_eq_zero_all_L hbig L α))
  · rw [ite_eq_right hn]
    exact prod_eq_zero_of_conformalWt_lt (ConformalWtEq_evalMiuraPBW α L m₁)
      (ConformalWtEq_evalMiuraPBW α L m₂) (by omega)

/-- The products of Miura monomials if `α` is a variable: the formula of
`evalMiuraPBW_prod_eq_sum_wInfStructConst_all_L_Q` holds over the polynomial ring `ℚ[α]` for every number `L` of
bosons of level `α + 1`. -/
theorem evalMiuraPBW_prod_eq_sum_wInfStructConst_all_L_poly (L : ℕ) (n : ℤ) (m₁ m₂ : WMonomial) :
    VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) n
        (evalMiuraPBW (Polynomial.X : Polynomial ℚ) L m₁)
        (evalMiuraPBW (Polynomial.X : Polynomial ℚ) L m₂) =
      if n + 1 ≤ (wMonWeight m₁ : ℤ) + (wMonWeight m₂ : ℤ) then
        ∑ m₃ : WMonomialOfWeight (prodWeight n m₁ m₂),
          evalL L (wInfStructConst n m₁ m₂ m₃.1) •
            evalMiuraPBW (Polynomial.X : Polynomial ℚ) L m₃.1
      else 0 := by
  apply FreeBosons.ext
  apply MvPolynomial.ext
  intro μ
  apply sub_eq_zero.mp
  refine poly_eq_zero_of_eval_nat_eventually (N₀ := 0) fun a _ => ?_
  rw [Polynomial.eval_sub, sub_eq_zero]
  have hQ := evalMiuraPBW_prod_eq_sum_wInfStructConst_all_L_Q (a : ℚ) L n m₁ m₂
  have hcoeff : ∀ v : FreeBosons (Polynomial ℚ) L (Polynomial.X + 1),
      (v.val.coeff μ).eval (a : ℚ) = (evalAlphaVOA (a : ℚ) v).val.coeff μ := fun v => by
    rw [evalAlphaVOA_val, MvPolynomial.coeff_map]; rfl
  rw [hcoeff, hcoeff, evalAlphaVOA_prod, evalAlphaVOA_evalMiuraPBW, evalAlphaVOA_evalMiuraPBW, hQ]
  by_cases hn : n + 1 ≤ (wMonWeight m₁ : ℤ) + (wMonWeight m₂ : ℤ)
  · rw [ite_eq_left hn, ite_eq_left hn, evalAlphaVOA_sum]
    have hsum :
        (∑ m₃ : WMonomialOfWeight (prodWeight n m₁ m₂),
          evalAL (a : ℚ) L (wInfStructConst n m₁ m₂ m₃.1) • evalMiuraPBW (a : ℚ) L m₃.1) =
        ∑ m₃ : WMonomialOfWeight (prodWeight n m₁ m₂),
          evalAlphaVOA (a : ℚ) (evalL L (wInfStructConst n m₁ m₂ m₃.1) •
            evalMiuraPBW (Polynomial.X : Polynomial ℚ) L m₃.1) := by
      refine Finset.sum_congr rfl fun m₃ _ => ?_
      rw [evalAlphaVOA_smul, evalAlphaVOA_evalMiuraPBW, evalL_eval_eq_evalAL]
    rw [hsum]
  · rw [ite_eq_right hn, ite_eq_right hn, evalAlphaVOA_zero]

/-- The specialization of a state `v` of `L` free bosons of level `X + 1` over the polynomial ring `ℚ[X]` at an element
`α` of a commutative `ℚ`-algebra `𝕜`: the state `v(α)` of `L` free bosons of level `α + 1` over `𝕜` with `X = α` in
all coefficients. -/
def evalAlphaVOAK {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] (α : 𝕜) {L : ℕ}
    (v : FreeBosons (Polynomial ℚ) L (Polynomial.X + 1)) :
    FreeBosons 𝕜 L (α + 1) :=
  ⟨MvPolynomial.map (Polynomial.aeval α).toRingHom v.val⟩

section AlphaBaseChangeK

variable {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜]

@[simp] theorem evalAlphaVOAK_val (α : 𝕜) {L : ℕ}
    (v : FreeBosons (Polynomial ℚ) L (Polynomial.X + 1)) :
    (evalAlphaVOAK α v).val = MvPolynomial.map (Polynomial.aeval α).toRingHom v.val := rfl

@[simp] theorem evalAlphaVOAK_zero (α : 𝕜) {L : ℕ} :
    evalAlphaVOAK α (0 : FreeBosons (Polynomial ℚ) L (Polynomial.X + 1)) = 0 := by
  apply FreeBosons.ext; simp

@[simp] theorem evalAlphaVOAK_add (α : 𝕜) {L : ℕ}
    (u v : FreeBosons (Polynomial ℚ) L (Polynomial.X + 1)) :
    evalAlphaVOAK α (u + v) = evalAlphaVOAK α u + evalAlphaVOAK α v := by
  apply FreeBosons.ext; simp [map_add]

@[simp] theorem evalAlphaVOAK_smul (α : 𝕜) {L : ℕ} (p : Polynomial ℚ)
    (u : FreeBosons (Polynomial ℚ) L (Polynomial.X + 1)) :
    evalAlphaVOAK α (p • u) = Polynomial.aeval α p • evalAlphaVOAK α u := by
  apply FreeBosons.ext
  rw [evalAlphaVOAK_val, FreeBosons.smul_val, FreeBosons.smul_val,
    Algebra.smul_def, Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq,
    map_mul, MvPolynomial.map_C]
  rfl

@[simp] theorem evalAlphaVOAK_vac (α : 𝕜) {L : ℕ} :
    evalAlphaVOAK α (FreeBosons.vac (𝕜 := Polynomial ℚ) (L := L) (κ := Polynomial.X + 1)) =
      FreeBosons.vac := by
  apply FreeBosons.ext; simp

theorem evalAlphaVOAK_sum {ι : Type*} (α : 𝕜) {L : ℕ} (s : Finset ι)
    (f : ι → FreeBosons (Polynomial ℚ) L (Polynomial.X + 1)) :
    evalAlphaVOAK α (∑ x ∈ s, f x) = ∑ x ∈ s, evalAlphaVOAK α (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => rw [Finset.sum_insert hat, Finset.sum_insert hat, evalAlphaVOAK_add, ih]

theorem evalAlphaVOAK_aMode (α : 𝕜) {L : ℕ} (i : Fin L) (m : ℤ)
    (v : FreeBosons (Polynomial ℚ) L (Polynomial.X + 1)) :
    evalAlphaVOAK α (FreeBosons.aMode i m v) =
      FreeBosons.aMode i m (evalAlphaVOAK α v) := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  apply FreeBosons.ext
  by_cases hmn : m < 0
  · let r := Int.toNat (-1 - m)
    have hmr : m = -1 - (r : ℤ) := by omega
    rw [hmr, evalAlphaVOAK_val, FreeBosons.aMode_neg_val, FreeBosons.aMode_neg_val,
      evalAlphaVOAK_val, map_mul, MvPolynomial.map_X]
  · let r := Int.toNat (m - 1)
    have hmr : m = (r : ℤ) + 1 := by omega
    rw [hmr, evalAlphaVOAK_val, FreeBosons.aMode_pos_val, FreeBosons.aMode_pos_val,
      evalAlphaVOAK_val, Algebra.smul_def, Algebra.smul_def, MvPolynomial.algebraMap_eq,
      MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.map_C]
    have hc : (Polynomial.aeval α).toRingHom (((r + 1 : ℕ) : Polynomial ℚ) * (Polynomial.X + 1)) =
        ((r + 1 : ℕ) : 𝕜) * (α + 1) := by
      simp
    rw [hc]
    congr 1
    rcases v with ⟨p⟩
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add g h hg hh => rw [map_add, map_add, map_add, map_add, hg, hh]
    | mul_X g js hg =>
      simp only [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply,
        map_add, MvPolynomial.map_X, hg]
      congr 1
      by_cases hjs : js = (i, r)
      · rw [ite_eq_left hjs, ite_eq_left hjs, map_one]
      · rw [ite_eq_right hjs, ite_eq_right hjs, map_zero]

/-- The specialization at an element `α` of a commutative `ℚ`-algebra preserves all products: `(u₍ₙ₎v)(α) = u(α)₍ₙ₎v(α)`
for all states `u` and `v` of `L` free bosons of level `X + 1` over `ℚ[X]` and all integers `n`. -/
theorem evalAlphaVOAK_prod (α : 𝕜) {L : ℕ} (n : ℤ)
    (u v : FreeBosons (Polynomial ℚ) L (Polynomial.X + 1)) :
    evalAlphaVOAK α (VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) n u v) =
      VertexSuperAlgebra.prod (𝕜 := 𝕜) n (evalAlphaVOAK α u) (evalAlphaVOAK α v) := by
  suffices hall : ∀ d : ℕ, ∀ (u : FreeBosons (Polynomial ℚ) L (Polynomial.X + 1)),
      PolyDegLe d u.val → ∀ (n : ℤ) (v : FreeBosons (Polynomial ℚ) L (Polynomial.X + 1)),
      evalAlphaVOAK α (VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) n u v) =
        VertexSuperAlgebra.prod (𝕜 := 𝕜) n (evalAlphaVOAK α u) (evalAlphaVOAK α v) by
    exact hall u.val.totalDegree u
      (fun _ hm => Finset.le_sup (f := fun s : (Fin L × ℕ) →₀ ℕ => s.sum fun _ e => e) hm) n v
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    have hmon : ∀ (μ : (Fin L × ℕ) →₀ ℕ) (p : Polynomial ℚ), monoDeg μ ≤ d →
        ∀ (n : ℤ) (v : FreeBosons (Polynomial ℚ) L (Polynomial.X + 1)),
        evalAlphaVOAK α (VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) n ⟨MvPolynomial.monomial μ p⟩ v) =
          VertexSuperAlgebra.prod (𝕜 := 𝕜) n (evalAlphaVOAK α ⟨MvPolynomial.monomial μ p⟩)
            (evalAlphaVOAK α v) := by
      intro μ p hμdeg n v
      by_cases hμ0 : μ = 0
      · subst hμ0
        have hEq : (⟨MvPolynomial.monomial (0 : (Fin L × ℕ) →₀ ℕ) p⟩ :
            FreeBosons (Polynomial ℚ) L (Polynomial.X + 1)) = p • FreeBosons.vac := by
          apply FreeBosons.ext
          rw [FreeBosons.smul_val, FreeBosons.vac_val, Algebra.smul_def,
            MvPolynomial.algebraMap_eq, mul_one, MvPolynomial.monomial_zero']
        rw [hEq, map_smul, LinearMap.smul_apply, evalAlphaVOAK_smul, evalAlphaVOAK_smul,
          evalAlphaVOAK_vac, map_smul, LinearMap.smul_apply,
          ← FreeBosons.vac_eq, ← FreeBosons.vac_eq]
        by_cases hn : n = -1
        · subst hn
          rw [VertexSuperAlgebra.vac_neg_one, VertexSuperAlgebra.vac_neg_one]
        · rw [VertexSuperAlgebra.vac_prod_ne n _ hn, VertexSuperAlgebra.vac_prod_ne n _ hn,
            evalAlphaVOAK_zero]
      · obtain ⟨jr, hjr⟩ := Finsupp.support_nonempty_iff.mpr hμ0
        have hpos : 0 < μ jr := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hjr)
        let μ' := μ - Finsupp.single jr 1
        have hμ_eq : μ = Finsupp.single jr 1 + μ' := by
          ext x
          simp only [Finsupp.add_apply, μ', Finsupp.tsub_apply]
          by_cases hx : x = jr
          · subst hx; rw [Finsupp.single_eq_same]; omega
          · rw [Finsupp.single_eq_of_ne hx]; omega
        have hμ'_deg : monoDeg μ' < d := by
          have hadd := monoDeg_add (Finsupp.single jr 1) μ'
          rw [← hμ_eq, monoDeg_single] at hadd; omega
        let w : FreeBosons (Polynomial ℚ) L (Polynomial.X + 1) := ⟨MvPolynomial.monomial μ' p⟩
        have hstep : (⟨MvPolynomial.monomial μ p⟩ : FreeBosons (Polynomial ℚ) L (Polynomial.X + 1)) =
            VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) (-1 - (jr.2 : ℤ))
              (FreeBosons.J jr.1) w := by
          rw [FreeBosons.prod_J]
          apply FreeBosons.ext
          rw [FreeBosons.aMode_neg_val]
          change MvPolynomial.monomial μ p = MvPolynomial.X jr * MvPolynomial.monomial μ' p
          rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, hμ_eq]
        have hstep_α : evalAlphaVOAK α ⟨MvPolynomial.monomial μ p⟩ =
            VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1 - (jr.2 : ℤ))
              (FreeBosons.J jr.1) (evalAlphaVOAK α w) := by
          rw [hstep, FreeBosons.prod_J, FreeBosons.prod_J, evalAlphaVOAK_aMode]
        rw [hstep_α]
        conv_lhs => rw [hstep]
        rw [VertexSuperAlgebra.borcherds_iterate (𝕜 := Polynomial ℚ) (p := Parity.even)
            (q := Parity.even) (a := FreeBosons.J jr.1) (b := w) (c := v)
            (-1 - (jr.2 : ℤ)) n (VertexAlgebra.proj_even_eq _) (VertexAlgebra.proj_even_eq _),
          VertexSuperAlgebra.borcherds_iterate (𝕜 := 𝕜) (p := Parity.even) (q := Parity.even)
            (a := FreeBosons.J jr.1) (b := evalAlphaVOAK α w) (c := evalAlphaVOAK α v)
            (-1 - (jr.2 : ℤ)) n (VertexAlgebra.proj_even_eq _) (VertexAlgebra.proj_even_eq _)]
        obtain ⟨N₁, hN₁⟩ := FreeBosons.aMode_trunc (jr.1) v
        obtain ⟨N₂, hN₂⟩ := VertexSuperAlgebra.truncation (𝕜 := Polynomial ℚ) w v
        obtain ⟨N₃, hN₃⟩ := FreeBosons.aMode_trunc (jr.1) (evalAlphaVOAK α v)
        obtain ⟨N₄, hN₄⟩ := VertexSuperAlgebra.truncation (𝕜 := 𝕜) (evalAlphaVOAK α w) (evalAlphaVOAK α v)
        let N : ℕ := max (max N₁ N₂) (max N₃ N₄) + Int.natAbs n + jr.2 + 2
        have hcut1 : ∀ j : ℕ, N ≤ j →
            ((-1 : Polynomial ℚ) ^ j * genChoose (-1 - (jr.2 : Polynomial ℚ)) j) •
              (VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) (-1 - (jr.2 : ℤ) - j)
                  (FreeBosons.J jr.1) (VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) (n + j) w v) -
                (intSign (Polynomial ℚ) (-1 - (jr.2 : ℤ)) * Parity.koszulSign (Polynomial ℚ) Parity.even Parity.even) •
                  VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) (n + (-1 - (jr.2 : ℤ)) - j) w
                    (VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) j (FreeBosons.J jr.1) v)) = 0 := by
          intro j hj
          have h1 : VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) (n + j) w v = 0 :=
            hN₂ (n + j) (by omega)
          have h2 : VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) j (FreeBosons.J jr.1) v = 0 := by
            rw [FreeBosons.prod_J]; exact hN₁ j (by omega)
          rw [h1, h2, map_zero, map_zero, smul_zero, sub_self, smul_zero]
        have hcut2 : ∀ j : ℕ, N ≤ j →
            ((-1 : 𝕜) ^ j * genChoose (-1 - (jr.2 : 𝕜)) j) •
              (VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1 - (jr.2 : ℤ) - j)
                  (FreeBosons.J jr.1)
                    (VertexSuperAlgebra.prod (𝕜 := 𝕜) (n + j) (evalAlphaVOAK α w) (evalAlphaVOAK α v)) -
                (intSign 𝕜 (-1 - (jr.2 : ℤ)) * Parity.koszulSign 𝕜 Parity.even Parity.even) •
                  VertexSuperAlgebra.prod (𝕜 := 𝕜) (n + (-1 - (jr.2 : ℤ)) - j) (evalAlphaVOAK α w)
                    (VertexSuperAlgebra.prod (𝕜 := 𝕜) j (FreeBosons.J jr.1) (evalAlphaVOAK α v))) = 0 := by
          intro j hj
          have h1 : VertexSuperAlgebra.prod (𝕜 := 𝕜) (n + j) (evalAlphaVOAK α w) (evalAlphaVOAK α v) = 0 :=
            hN₄ (n + j) (by omega)
          have h2 : VertexSuperAlgebra.prod (𝕜 := 𝕜) j (FreeBosons.J jr.1) (evalAlphaVOAK α v) = 0 := by
            rw [FreeBosons.prod_J]; exact hN₃ j (by omega)
          rw [h1, h2, map_zero, map_zero, smul_zero, sub_self, smul_zero]
        simp only [Int.cast_sub, Int.cast_neg, Int.cast_one, Int.cast_natCast]
        rw [finiteSum_eq_sum_range hcut1, finiteSum_eq_sum_range hcut2, evalAlphaVOAK_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hgen_eval : Polynomial.aeval α ((-1 : Polynomial ℚ) ^ j * genChoose (-1 - (jr.2 : Polynomial ℚ)) j) =
            (-1 : 𝕜) ^ j * genChoose (-1 - (jr.2 : 𝕜)) j := by
          rw [genChoose_eq_genChooseR, genChoose_eq_genChooseR, genChooseR, genChooseR,
            smul_eq_mul, smul_eq_mul, map_mul, map_pow, map_neg, map_one, map_mul]
          congr 1; congr 1
          · change Polynomial.aeval α (algebraMap ℚ _ (VertexAlgebraTools.invFact ℚ j)) =
              algebraMap ℚ _ (VertexAlgebraTools.invFact ℚ j)
            exact AlgHom.commutes _ _
          · change (Polynomial.aeval α).toRingHom (descPoch _ j) = _
            rw [descPoch_map]; simp
        have hsign_eval : Polynomial.aeval α
            (intSign (Polynomial ℚ) (-1 - (jr.2 : ℤ)) * Parity.koszulSign (Polynomial ℚ) Parity.even Parity.even) =
            intSign 𝕜 (-1 - (jr.2 : ℤ)) * Parity.koszulSign 𝕜 Parity.even Parity.even := by
          simp [intSign, Parity.koszulSign]
          split_ifs <;> simp
        have hw_le : PolyDegLe (monoDeg μ') w.val := fun ν hν => by
          have hne : ν = μ' := by
            by_contra h
            exact MvPolynomial.mem_support_iff.mp hν
              (by rw [MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm h)])
          subst hne; exact le_refl _
        rw [evalAlphaVOAK_smul, hgen_eval]
        congr 1
        have hsub : ∀ x y : FreeBosons (Polynomial ℚ) L (Polynomial.X + 1),
            evalAlphaVOAK α (x - y) = evalAlphaVOAK α x - evalAlphaVOAK α y := fun x y => by
          apply FreeBosons.ext; simp [map_sub]
        rw [hsub, FreeBosons.prod_J, FreeBosons.prod_J, evalAlphaVOAK_aMode,
          ih (monoDeg μ') hμ'_deg w hw_le (n + j) v, evalAlphaVOAK_smul, hsign_eval,
          ih (monoDeg μ') hμ'_deg w hw_le (n + (-1 - (jr.2 : ℤ)) - j) _,
          FreeBosons.prod_J, FreeBosons.prod_J, evalAlphaVOAK_aMode]
    intro u hu n v
    have hu_sum : u = ∑ μ ∈ u.val.support,
        (⟨MvPolynomial.monomial μ (u.val.coeff μ)⟩ : FreeBosons (Polynomial ℚ) L (Polynomial.X + 1)) := by
      apply FreeBosons.ext
      have hsum : (∑ μ ∈ u.val.support,
          (⟨MvPolynomial.monomial μ (u.val.coeff μ)⟩ :
            FreeBosons (Polynomial ℚ) L (Polynomial.X + 1))).val =
          ∑ μ ∈ u.val.support, MvPolynomial.monomial μ (u.val.coeff μ) :=
        map_sum (FreeBosons.toPolyEquiv (L := L) (κ := Polynomial.X + 1)) _ _
      rw [hsum]
      exact u.val.as_sum
    conv_lhs => rw [hu_sum]
    conv_rhs => rw [hu_sum]
    rw [map_sum, LinearMap.sum_apply, evalAlphaVOAK_sum, evalAlphaVOAK_sum, map_sum,
      LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun μ hμ => hmon μ (u.val.coeff μ) (hu μ hμ) n v

/-- The specialization at an element `α` of a commutative `ℚ`-algebra commutes with the translation operator:
`(T u)(α) = T u(α)`. -/
theorem evalAlphaVOAK_T (α : 𝕜) {L : ℕ}
    (u : FreeBosons (Polynomial ℚ) L (Polynomial.X + 1)) :
    evalAlphaVOAK α (FreeBosons.T u) = FreeBosons.T (evalAlphaVOAK α u) := by
  rw [← FreeBosons.T_eq, ← FreeBosons.T_eq,
    ← VertexSuperAlgebra.prod_neg_two_vac (𝕜 := Polynomial ℚ) u,
    ← VertexSuperAlgebra.prod_neg_two_vac (𝕜 := 𝕜) (evalAlphaVOAK α u),
    evalAlphaVOAK_prod, FreeBosons.vac_eq, FreeBosons.vac_eq, evalAlphaVOAK_vac]

theorem evalAlphaVOAK_T_iter (α : 𝕜) {L : ℕ} (r : ℕ)
    (u : FreeBosons (Polynomial ℚ) L (Polynomial.X + 1)) :
    evalAlphaVOAK α (((FreeBosons.T (L := L) (κ := Polynomial.X + 1))^[r]) u) =
      ((FreeBosons.T (L := L) (κ := α + 1))^[r]) (evalAlphaVOAK α u) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', evalAlphaVOAK_T, ih]

/-- The specialization of the Miura field `U_s` of `L` bosons of level `X + 1`, for the parameter `X`, at an element `α`
of a commutative `ℚ`-algebra is the Miura field `U_s` of `L` bosons of level `α + 1`. -/
theorem evalAlphaVOAK_miuraU (α : 𝕜) (L s : ℕ) :
    evalAlphaVOAK α (FreeBosons.miuraU (Polynomial.X : Polynomial ℚ) L s) =
      FreeBosons.miuraU α L s := by
  induction L generalizing s with
  | zero =>
    cases s with
    | zero => exact evalAlphaVOAK_vac α
    | succ s' => exact evalAlphaVOAK_zero α
  | succ L ih =>
    cases s with
    | zero => exact evalAlphaVOAK_vac α
    | succ s' =>
      have hsub : ∀ u v : FreeBosons (Polynomial ℚ) (L + 1) (Polynomial.X + 1),
          evalAlphaVOAK α (u - v) = evalAlphaVOAK α u - evalAlphaVOAK α v := fun u v => by
        apply FreeBosons.ext; simp [map_sub]
      have hJ : evalAlphaVOAK α (FreeBosons.J (0 : Fin (L + 1))) =
          FreeBosons.J (0 : Fin (L + 1)) := by
        rw [FreeBosons.J, FreeBosons.J, evalAlphaVOAK_aMode, evalAlphaVOAK_vac]
      have hren : ∀ (v : FreeBosons (Polynomial ℚ) L (Polynomial.X + 1)),
          evalAlphaVOAK α (FreeBosons.embedSucc v) =
            FreeBosons.embedSucc (evalAlphaVOAK α v) := by
        intro v
        apply FreeBosons.ext
        rcases v with ⟨p⟩
        change MvPolynomial.map (Polynomial.aeval α).toRingHom (MvPolynomial.rename _ p) =
          MvPolynomial.rename _ (MvPolynomial.map (Polynomial.aeval α).toRingHom p)
        induction p using MvPolynomial.induction_on with
        | C c => simp
        | add g h hg hh => rw [map_add, map_add, map_add, map_add, hg, hh]
        | mul_X g x hg =>
          rw [map_mul, map_mul, map_mul, map_mul, hg, MvPolynomial.rename_X, MvPolynomial.map_X,
            MvPolynomial.map_X, MvPolynomial.rename_X]
      rw [FreeBosons.miuraU_succ_succ, FreeBosons.miuraU_succ_succ,
        hsub, evalAlphaVOAK_add, evalAlphaVOAK_prod, hJ, evalAlphaVOAK_smul, Polynomial.aeval_X,
        evalAlphaVOAK_T, hren, hren, ih (s' + 1), ih s']

/-- The specialization of the Miura monomial of `m` in `L` bosons of level `X + 1`, for the parameter `X`, at an element
`α` of a commutative `ℚ`-algebra is the Miura monomial of `m` in `L` bosons of level `α + 1`. -/
theorem evalAlphaVOAK_evalMiuraPBW (α : 𝕜) (L : ℕ) (m : WMonomial) :
    evalAlphaVOAK α (evalMiuraPBW (Polynomial.X : Polynomial ℚ) L m) = evalMiuraPBW α L m := by
  unfold evalMiuraPBW
  induction (wMonList m) with
  | nil => exact evalAlphaVOAK_vac α
  | cons p tl ih =>
    simp only [List.foldr_cons]
    rw [evalAlphaVOAK_prod, evalAlphaVOAK_T_iter, evalAlphaVOAK_miuraU, ih]

/-- The value of a polynomial in `α` and `λ` with rational coefficients at two elements `α` and `lam` of a commutative
`ℚ`-algebra `R`, as a homomorphism of `ℚ`-algebras. In Lean the first variable is `X 0`, and the second one is
`X 1`. -/
def eval2Param {R : Type*} [CommRing R] [Algebra ℚ R] (α lam : R) :
    MvPolynomial (Fin 2) ℚ →ₐ[ℚ] R :=
  MvPolynomial.aeval fun i : Fin 2 => if i = 0 then α else lam

@[simp] theorem eval2Param_X0 {R : Type*} [CommRing R] [Algebra ℚ R] (α lam : R) :
    eval2Param α lam (MvPolynomial.X 0) = α := by simp [eval2Param]

@[simp] theorem eval2Param_X1 {R : Type*} [CommRing R] [Algebra ℚ R] (α lam : R) :
    eval2Param α lam (MvPolynomial.X 1) = lam := by simp [eval2Param]

/-- One can set `λ = L` in a polynomial `P(α, λ)` first and then insert an element of a commutative `ℚ`-algebra for `α`:
the result is the value of `P` at this element and `L`. -/
theorem aeval_evalL_eq_eval2Param (α : 𝕜) (L : ℕ) (P : MvPolynomial (Fin 2) ℚ) :
    Polynomial.aeval α (evalL L P) = eval2Param α (L : 𝕜) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have h1 : evalL L (MvPolynomial.C c) = Polynomial.C c := by unfold evalL; simp
    have h2 : eval2Param α (L : 𝕜) (MvPolynomial.C c) = algebraMap ℚ 𝕜 c := by
      unfold eval2Param; simp
    rw [h1, h2, Polynomial.aeval_C]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    fin_cases i
    · simp [evalL, eval2Param]
    · simp [evalL, eval2Param]

/-- **The products of Miura monomials for every number of bosons.** Let `α` be an element of a commutative `ℚ`-algebra.
In `L` free bosons of level `α + 1`, for every natural number `L`, every integer `n` and all monomials `m₁` and `m₂`

`(U_{m₁})₍ₙ₎U_{m₂} = ∑ c_{m₃}(α, L) U_{m₃}`,

where `c_{m₃} = wInfStructConst n m₁ m₂ m₃` are the structure constants of `W_{1+∞}`, and the sum is over the
monomials `m₃` of weight `|m₁| + |m₂| - n - 1`. The product is zero if `|m₁| + |m₂| < n + 1`. Here `|m|` is the
weight of `m`. The formula holds also for small `L`, when some of the monomials `U_{m₃}` are zero. -/
theorem evalMiuraPBW_prod_eq_sum_wInfStructConst_all_L (α : 𝕜) (L : ℕ) (n : ℤ)
    (m₁ m₂ : WMonomial) :
    VertexSuperAlgebra.prod (𝕜 := 𝕜) n (evalMiuraPBW α L m₁) (evalMiuraPBW α L m₂) =
      if n + 1 ≤ (wMonWeight m₁ : ℤ) + (wMonWeight m₂ : ℤ) then
        ∑ m₃ : WMonomialOfWeight (prodWeight n m₁ m₂),
          eval2Param α (L : 𝕜) (wInfStructConst n m₁ m₂ m₃.1) • evalMiuraPBW α L m₃.1
      else 0 := by
  have h := congrArg (evalAlphaVOAK α) (evalMiuraPBW_prod_eq_sum_wInfStructConst_all_L_poly L n m₁ m₂)
  rw [evalAlphaVOAK_prod, evalAlphaVOAK_evalMiuraPBW, evalAlphaVOAK_evalMiuraPBW] at h
  rw [h]
  by_cases hn : n + 1 ≤ (wMonWeight m₁ : ℤ) + (wMonWeight m₂ : ℤ)
  · rw [ite_eq_left hn, ite_eq_left hn, evalAlphaVOAK_sum]
    refine Finset.sum_congr rfl fun m₃ _ => ?_
    rw [evalAlphaVOAK_smul, evalAlphaVOAK_evalMiuraPBW, aeval_evalL_eq_eval2Param]
  · rw [ite_eq_right hn, ite_eq_right hn, evalAlphaVOAK_zero]

end AlphaBaseChangeK

end AllLContinuation

end W1Infinity.Fock
