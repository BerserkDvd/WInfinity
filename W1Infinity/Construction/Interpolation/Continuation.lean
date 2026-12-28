module

public import W1Infinity.Construction.Interpolation.Constants
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Specialization of products at all ranks and over all coefficient algebras
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Fock

open scoped TensorProduct
open W1Infinity.Algebra W1Infinity.VOA

section AllLContinuation

/-- Scale a `PolyOrdTerm` by a bivariate polynomial `P(α, L) : MvPolynomial (Fin 2) ℚ`. -/
def scaleTerm (P : MvPolynomial (Fin 2) ℚ) (t : PolyOrdTerm) : PolyOrdTerm where
  k := t.k
  shape := t.shape
  shape_ne := t.shape_ne
  weight := MvPolynomial.rename (fun i : Fin 2 => Fin.castAdd t.k i) P * t.weight

/-- Scale a `PolyOrdExpr` by a bivariate polynomial `P(α, L) : MvPolynomial (Fin 2) ℚ`. -/
def scaleExpr (P : MvPolynomial (Fin 2) ℚ) (E : PolyOrdExpr) : PolyOrdExpr :=
  E.map (scaleTerm P)

theorem evalWeight_rename_castAdd {k L : ℕ} (P : MvPolynomial (Fin 2) ℚ) (α : ℚ)
    (f : Fin k → Fin L) :
    evalWeight (MvPolynomial.rename (fun i : Fin 2 => Fin.castAdd k i) P) α f =
      evalAL α L P := by
  unfold evalWeight evalAL
  rw [MvPolynomial.aeval_rename]
  congr 1; congr 1
  funext i
  fin_cases i <;> simp [weightEnv]

theorem evalTerm_scaleTerm (P : MvPolynomial (Fin 2) ℚ) (t : PolyOrdTerm) (α : ℚ) (L : ℕ) :
    evalTerm (scaleTerm P t) α L = evalAL α L P • evalTerm t α L := by
  apply MultiHeisenbergVOA.ext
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

theorem evalExpr_scaleExpr (P : MvPolynomial (Fin 2) ℚ) (E : PolyOrdExpr) (α : ℚ) (L : ℕ) :
    evalExpr (scaleExpr P E) α L = evalAL α L P • evalExpr E α L := by
  induction E with
  | nil => simp [scaleExpr]
  | cons t tl ih =>
    unfold scaleExpr at ih ⊢
    simp only [List.map_cons, evalExpr_cons, smul_add]
    rw [evalTerm_scaleTerm, ih]

/-- **All-$L$ Polynomial Continuation for `PolyOrdExpr` (`evalExpr_eq_zero_all_L`)**:
if `evalExpr E α L = 0` for all sufficiently large `L ≥ N₀` and all `α : ℚ`, then
`evalExpr E α L = 0` for **every** `L : ℕ` and **every** `α : ℚ`. -/
theorem evalExpr_eq_zero_all_L {E : PolyOrdExpr} {N₀ : ℕ}
    (h : ∀ L : ℕ, N₀ ≤ L → ∀ α : ℚ, evalExpr E α L = 0) :
    ∀ (L : ℕ) (α : ℚ), evalExpr E α L = 0 := by
  classical
  intro L α
  apply MultiHeisenbergVOA.ext
  apply MvPolynomial.ext
  intro μ
  rw [MultiHeisenbergVOA.zero_val]
  change (evalExpr E α L).val.coeff μ = (0 : MvPolynomial (Fin L × ℕ) ℚ).coeff μ
  have hzero_coeff : ∀ {M : ℕ} (ν : Fin M × ℕ →₀ ℕ),
      (0 : MvPolynomial (Fin M × ℕ) ℚ).coeff ν = 0 := fun _ => rfl
  rw [hzero_coeff]
  -- Extract the canonical ordered active boson tuple `(k₀, f₀, s₀)` of `μ`.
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
  -- Build the univariate polynomial `Q(L') : Polynomial ℚ` matching `(evalExpr E α L').val.coeff μ'`
  -- for every `L' ≥ L`.
  let termPoly (t : PolyOrdTerm) : Polynomial ℚ :=
    if hmatch : ∃ hk : t.k = k₀, ∀ a : Fin t.k, t.shape a = s₀ (Fin.cast hk a) then
      MvPolynomial.aeval (fun i : Fin (2 + t.k) =>
        if h0 : i.val = 0 then Polynomial.C α
        else if h1 : i.val = 1 then Polynomial.X
        else Polynomial.C ((f₀ ⟨i.val - 2, by have := hmatch.choose; omega⟩).val : ℚ)) t.weight
    else 0
  let Q : Polynomial ℚ := (E.map termPoly).sum
  -- Prove that for every `L' ≥ L`, `(evalExpr E α L').val.coeff (embedShape f₀' s₀) = Q.eval (L' : ℚ)`.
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
          -- Show `evalWeight t.weight α g₀ = (aeval ... t.weight).eval (L' : ℚ)`.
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
    -- Sum over `t ∈ E`:
    have hlist : ∀ l : PolyOrdExpr,
        (evalExpr l α L').val.coeff (embedShape f₀' s₀) =
          ((l.map termPoly).sum).eval (L' : ℚ) := by
      intro l
      induction l with
      | nil => simp [evalExpr]
      | cons t tl ih =>
        simp only [evalExpr_cons, MultiHeisenbergVOA.add_val, List.map_cons, List.sum_cons,
          Polynomial.eval_add]
        have hadd : ((evalTerm t α L').val + (evalExpr tl α L').val).coeff (embedShape f₀' s₀) =
            (evalTerm t α L').val.coeff (embedShape f₀' s₀) +
            (evalExpr tl α L').val.coeff (embedShape f₀' s₀) :=
          map_add (MvPolynomial.lcoeff ℚ (embedShape f₀' s₀)) _ _
        rw [hadd, hterm_eq t, ih]
    exact hlist E
  -- Since `evalExpr E α L' = 0` for all `L' ≥ max N₀ L`, `Q = 0` identically.
  have hQ0 : Q = 0 := by
    refine poly_eq_zero_of_eval_nat_eventually (N₀ := max N₀ L) fun L' hL' => ?_
    have hLL' : L ≤ L' := le_trans (le_max_right _ _) hL'
    rw [← hcoeff_eq L' hLL', h L' (le_trans (le_max_left _ _) hL') α,
      MultiHeisenbergVOA.zero_val, hzero_coeff]
  have hL_self := hcoeff_eq L (le_refl L)
  rw [hQ0, Polynomial.eval_zero] at hL_self
  have hcast : (fun a : Fin k₀ => Fin.castLE (le_refl L) (f₀ a)) = f₀ := by
    funext a; ext; rfl
  rw [hcast, hμ_eq] at hL_self
  exact hL_self

theorem evalL_eval_eq_evalAL (α : ℚ) (L : ℕ) (P : MvPolynomial (Fin 2) ℚ) :
    (evalL L P).eval α = evalAL α L P := by
  induction P using MvPolynomial.induction_on with
  | C c => unfold evalL evalAL; simp
  | add p q hp hq => simp [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, map_mul, hp]
    fin_cases i <;> simp [evalL, evalAL]

/-- **All-$L$ Structure Constant Expansion over `ℚ`**:
for every `L : ℕ` (including small ranks `L = 0, 1, 2, ...`), every `α : ℚ`, every `n : ℤ`,
and every `m₁, m₂ : WMonomial`, the $n$-th vertex product of quantum Miura PBW monomials is
governed by the universal polynomial structure constants `wInfStructConst`. -/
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
            (g : WMonomialOfWeight w → MultiHeisenbergVOA ℚ L' (α' + 1)),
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

/-- **All-$L$ Structure Constant Expansion in `MultiHeisenbergVOA (Polynomial ℚ) L (X + 1)`**. -/
theorem evalMiuraPBW_prod_eq_sum_wInfStructConst_all_L_poly (L : ℕ) (n : ℤ) (m₁ m₂ : WMonomial) :
    VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) n
        (evalMiuraPBW (Polynomial.X : Polynomial ℚ) L m₁)
        (evalMiuraPBW (Polynomial.X : Polynomial ℚ) L m₂) =
      if n + 1 ≤ (wMonWeight m₁ : ℤ) + (wMonWeight m₂ : ℤ) then
        ∑ m₃ : WMonomialOfWeight (prodWeight n m₁ m₂),
          evalL L (wInfStructConst n m₁ m₂ m₃.1) •
            evalMiuraPBW (Polynomial.X : Polynomial ℚ) L m₃.1
      else 0 := by
  apply MultiHeisenbergVOA.ext
  apply MvPolynomial.ext
  intro μ
  apply sub_eq_zero.mp
  refine poly_eq_zero_of_eval_nat_eventually (N₀ := 0) fun a _ => ?_
  rw [Polynomial.eval_sub, sub_eq_zero]
  have hQ := evalMiuraPBW_prod_eq_sum_wInfStructConst_all_L_Q (a : ℚ) L n m₁ m₂
  have hcoeff : ∀ v : MultiHeisenbergVOA (Polynomial ℚ) L (Polynomial.X + 1),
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

/-- General base-change specialization from `MultiHeisenbergVOA (Polynomial ℚ) L (Polynomial.X + 1)`
to `MultiHeisenbergVOA 𝕜 L (α + 1)` for any commutative `ℚ`-algebra `𝕜` and any `α : 𝕜`. -/
def evalAlphaVOAK {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] (α : 𝕜) {L : ℕ}
    (v : MultiHeisenbergVOA (Polynomial ℚ) L (Polynomial.X + 1)) :
    MultiHeisenbergVOA 𝕜 L (α + 1) :=
  ⟨MvPolynomial.map (Polynomial.aeval α).toRingHom v.val⟩

section AlphaBaseChangeK

variable {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜]

@[simp] theorem evalAlphaVOAK_val (α : 𝕜) {L : ℕ}
    (v : MultiHeisenbergVOA (Polynomial ℚ) L (Polynomial.X + 1)) :
    (evalAlphaVOAK α v).val = MvPolynomial.map (Polynomial.aeval α).toRingHom v.val := rfl

@[simp] theorem evalAlphaVOAK_zero (α : 𝕜) {L : ℕ} :
    evalAlphaVOAK α (0 : MultiHeisenbergVOA (Polynomial ℚ) L (Polynomial.X + 1)) = 0 := by
  apply MultiHeisenbergVOA.ext; simp

@[simp] theorem evalAlphaVOAK_add (α : 𝕜) {L : ℕ}
    (u v : MultiHeisenbergVOA (Polynomial ℚ) L (Polynomial.X + 1)) :
    evalAlphaVOAK α (u + v) = evalAlphaVOAK α u + evalAlphaVOAK α v := by
  apply MultiHeisenbergVOA.ext; simp [map_add]

@[simp] theorem evalAlphaVOAK_smul (α : 𝕜) {L : ℕ} (p : Polynomial ℚ)
    (u : MultiHeisenbergVOA (Polynomial ℚ) L (Polynomial.X + 1)) :
    evalAlphaVOAK α (p • u) = Polynomial.aeval α p • evalAlphaVOAK α u := by
  apply MultiHeisenbergVOA.ext
  rw [evalAlphaVOAK_val, MultiHeisenbergVOA.smul_val, MultiHeisenbergVOA.smul_val,
    Algebra.smul_def, Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq,
    map_mul, MvPolynomial.map_C]
  rfl

@[simp] theorem evalAlphaVOAK_vac (α : 𝕜) {L : ℕ} :
    evalAlphaVOAK α (MultiHeisenbergVOA.vac (𝕜 := Polynomial ℚ) (L := L) (κ := Polynomial.X + 1)) =
      MultiHeisenbergVOA.vac := by
  apply MultiHeisenbergVOA.ext; simp

theorem evalAlphaVOAK_sum {ι : Type*} (α : 𝕜) {L : ℕ} (s : Finset ι)
    (f : ι → MultiHeisenbergVOA (Polynomial ℚ) L (Polynomial.X + 1)) :
    evalAlphaVOAK α (∑ x ∈ s, f x) = ∑ x ∈ s, evalAlphaVOAK α (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => rw [Finset.sum_insert hat, Finset.sum_insert hat, evalAlphaVOAK_add, ih]

theorem evalAlphaVOAK_aMode (α : 𝕜) {L : ℕ} (i : Fin L) (m : ℤ)
    (v : MultiHeisenbergVOA (Polynomial ℚ) L (Polynomial.X + 1)) :
    evalAlphaVOAK α (MultiHeisenbergVOA.aMode i m v) =
      MultiHeisenbergVOA.aMode i m (evalAlphaVOAK α v) := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  apply MultiHeisenbergVOA.ext
  by_cases hmn : m < 0
  · let r := Int.toNat (-1 - m)
    have hmr : m = -1 - (r : ℤ) := by omega
    rw [hmr, evalAlphaVOAK_val, MultiHeisenbergVOA.aMode_neg_val, MultiHeisenbergVOA.aMode_neg_val,
      evalAlphaVOAK_val, map_mul, MvPolynomial.map_X]
  · let r := Int.toNat (m - 1)
    have hmr : m = (r : ℤ) + 1 := by omega
    rw [hmr, evalAlphaVOAK_val, MultiHeisenbergVOA.aMode_pos_val, MultiHeisenbergVOA.aMode_pos_val,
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

theorem evalAlphaVOAK_prod (α : 𝕜) {L : ℕ} (n : ℤ)
    (u v : MultiHeisenbergVOA (Polynomial ℚ) L (Polynomial.X + 1)) :
    evalAlphaVOAK α (VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) n u v) =
      VertexSuperAlgebra.prod (𝕜 := 𝕜) n (evalAlphaVOAK α u) (evalAlphaVOAK α v) := by
  suffices hall : ∀ d : ℕ, ∀ (u : MultiHeisenbergVOA (Polynomial ℚ) L (Polynomial.X + 1)),
      PolyDegLe d u.val → ∀ (n : ℤ) (v : MultiHeisenbergVOA (Polynomial ℚ) L (Polynomial.X + 1)),
      evalAlphaVOAK α (VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) n u v) =
        VertexSuperAlgebra.prod (𝕜 := 𝕜) n (evalAlphaVOAK α u) (evalAlphaVOAK α v) by
    exact hall u.val.totalDegree u
      (fun _ hm => Finset.le_sup (f := fun s : (Fin L × ℕ) →₀ ℕ => s.sum fun _ e => e) hm) n v
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    have hmon : ∀ (μ : (Fin L × ℕ) →₀ ℕ) (p : Polynomial ℚ), monoDeg μ ≤ d →
        ∀ (n : ℤ) (v : MultiHeisenbergVOA (Polynomial ℚ) L (Polynomial.X + 1)),
        evalAlphaVOAK α (VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) n ⟨MvPolynomial.monomial μ p⟩ v) =
          VertexSuperAlgebra.prod (𝕜 := 𝕜) n (evalAlphaVOAK α ⟨MvPolynomial.monomial μ p⟩)
            (evalAlphaVOAK α v) := by
      intro μ p hμdeg n v
      by_cases hμ0 : μ = 0
      · subst hμ0
        have hEq : (⟨MvPolynomial.monomial (0 : (Fin L × ℕ) →₀ ℕ) p⟩ :
            MultiHeisenbergVOA (Polynomial ℚ) L (Polynomial.X + 1)) = p • MultiHeisenbergVOA.vac := by
          apply MultiHeisenbergVOA.ext
          rw [MultiHeisenbergVOA.smul_val, MultiHeisenbergVOA.vac_val, Algebra.smul_def,
            MvPolynomial.algebraMap_eq, mul_one, MvPolynomial.monomial_zero']
        rw [hEq, map_smul, LinearMap.smul_apply, evalAlphaVOAK_smul, evalAlphaVOAK_smul,
          evalAlphaVOAK_vac, map_smul, LinearMap.smul_apply,
          ← MultiHeisenbergVOA.vac_eq, ← MultiHeisenbergVOA.vac_eq]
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
        let w : MultiHeisenbergVOA (Polynomial ℚ) L (Polynomial.X + 1) := ⟨MvPolynomial.monomial μ' p⟩
        have hstep : (⟨MvPolynomial.monomial μ p⟩ : MultiHeisenbergVOA (Polynomial ℚ) L (Polynomial.X + 1)) =
            VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) (-1 - (jr.2 : ℤ))
              (MultiHeisenbergVOA.J jr.1) w := by
          rw [MultiHeisenbergVOA.prod_J]
          apply MultiHeisenbergVOA.ext
          rw [MultiHeisenbergVOA.aMode_neg_val]
          change MvPolynomial.monomial μ p = MvPolynomial.X jr * MvPolynomial.monomial μ' p
          rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, hμ_eq]
        have hstep_α : evalAlphaVOAK α ⟨MvPolynomial.monomial μ p⟩ =
            VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1 - (jr.2 : ℤ))
              (MultiHeisenbergVOA.J jr.1) (evalAlphaVOAK α w) := by
          rw [hstep, MultiHeisenbergVOA.prod_J, MultiHeisenbergVOA.prod_J, evalAlphaVOAK_aMode]
        rw [hstep_α]
        conv_lhs => rw [hstep]
        rw [VertexSuperAlgebra.borcherds_iterate (𝕜 := Polynomial ℚ) (p := Parity.even)
            (q := Parity.even) (a := MultiHeisenbergVOA.J jr.1) (b := w) (c := v)
            (-1 - (jr.2 : ℤ)) n (VertexAlgebra.proj_even_eq _) (VertexAlgebra.proj_even_eq _),
          VertexSuperAlgebra.borcherds_iterate (𝕜 := 𝕜) (p := Parity.even) (q := Parity.even)
            (a := MultiHeisenbergVOA.J jr.1) (b := evalAlphaVOAK α w) (c := evalAlphaVOAK α v)
            (-1 - (jr.2 : ℤ)) n (VertexAlgebra.proj_even_eq _) (VertexAlgebra.proj_even_eq _)]
        obtain ⟨N₁, hN₁⟩ := MultiHeisenbergVOA.aMode_trunc (jr.1) v
        obtain ⟨N₂, hN₂⟩ := VertexSuperAlgebra.truncation (𝕜 := Polynomial ℚ) w v
        obtain ⟨N₃, hN₃⟩ := MultiHeisenbergVOA.aMode_trunc (jr.1) (evalAlphaVOAK α v)
        obtain ⟨N₄, hN₄⟩ := VertexSuperAlgebra.truncation (𝕜 := 𝕜) (evalAlphaVOAK α w) (evalAlphaVOAK α v)
        let N : ℕ := max (max N₁ N₂) (max N₃ N₄) + Int.natAbs n + jr.2 + 2
        have hcut1 : ∀ j : ℕ, N ≤ j →
            ((-1 : Polynomial ℚ) ^ j * genChoose (-1 - (jr.2 : Polynomial ℚ)) j) •
              (VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) (-1 - (jr.2 : ℤ) - j)
                  (MultiHeisenbergVOA.J jr.1) (VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) (n + j) w v) -
                (intSign (Polynomial ℚ) (-1 - (jr.2 : ℤ)) * Parity.koszulSign (Polynomial ℚ) Parity.even Parity.even) •
                  VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) (n + (-1 - (jr.2 : ℤ)) - j) w
                    (VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) j (MultiHeisenbergVOA.J jr.1) v)) = 0 := by
          intro j hj
          have h1 : VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) (n + j) w v = 0 :=
            hN₂ (n + j) (by omega)
          have h2 : VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) j (MultiHeisenbergVOA.J jr.1) v = 0 := by
            rw [MultiHeisenbergVOA.prod_J]; exact hN₁ j (by omega)
          rw [h1, h2, map_zero, map_zero, smul_zero, sub_self, smul_zero]
        have hcut2 : ∀ j : ℕ, N ≤ j →
            ((-1 : 𝕜) ^ j * genChoose (-1 - (jr.2 : 𝕜)) j) •
              (VertexSuperAlgebra.prod (𝕜 := 𝕜) (-1 - (jr.2 : ℤ) - j)
                  (MultiHeisenbergVOA.J jr.1)
                    (VertexSuperAlgebra.prod (𝕜 := 𝕜) (n + j) (evalAlphaVOAK α w) (evalAlphaVOAK α v)) -
                (intSign 𝕜 (-1 - (jr.2 : ℤ)) * Parity.koszulSign 𝕜 Parity.even Parity.even) •
                  VertexSuperAlgebra.prod (𝕜 := 𝕜) (n + (-1 - (jr.2 : ℤ)) - j) (evalAlphaVOAK α w)
                    (VertexSuperAlgebra.prod (𝕜 := 𝕜) j (MultiHeisenbergVOA.J jr.1) (evalAlphaVOAK α v))) = 0 := by
          intro j hj
          have h1 : VertexSuperAlgebra.prod (𝕜 := 𝕜) (n + j) (evalAlphaVOAK α w) (evalAlphaVOAK α v) = 0 :=
            hN₄ (n + j) (by omega)
          have h2 : VertexSuperAlgebra.prod (𝕜 := 𝕜) j (MultiHeisenbergVOA.J jr.1) (evalAlphaVOAK α v) = 0 := by
            rw [MultiHeisenbergVOA.prod_J]; exact hN₃ j (by omega)
          rw [h1, h2, map_zero, map_zero, smul_zero, sub_self, smul_zero]
        simp only [Int.cast_sub, Int.cast_neg, Int.cast_one, Int.cast_natCast]
        rw [finiteSum_eq_sum_range hcut1, finiteSum_eq_sum_range hcut2, evalAlphaVOAK_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hgen_eval : Polynomial.aeval α ((-1 : Polynomial ℚ) ^ j * genChoose (-1 - (jr.2 : Polynomial ℚ)) j) =
            (-1 : 𝕜) ^ j * genChoose (-1 - (jr.2 : 𝕜)) j := by
          rw [genChoose_eq_genChooseR, genChoose_eq_genChooseR, genChooseR, genChooseR,
            smul_eq_mul, smul_eq_mul, map_mul, map_pow, map_neg, map_one, map_mul]
          congr 1; congr 1
          · change Polynomial.aeval α (algebraMap ℚ _ (Algebra.invFact ℚ j)) =
              algebraMap ℚ _ (Algebra.invFact ℚ j)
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
        have hsub : ∀ x y : MultiHeisenbergVOA (Polynomial ℚ) L (Polynomial.X + 1),
            evalAlphaVOAK α (x - y) = evalAlphaVOAK α x - evalAlphaVOAK α y := fun x y => by
          apply MultiHeisenbergVOA.ext; simp [map_sub]
        rw [hsub, MultiHeisenbergVOA.prod_J, MultiHeisenbergVOA.prod_J, evalAlphaVOAK_aMode,
          ih (monoDeg μ') hμ'_deg w hw_le (n + j) v, evalAlphaVOAK_smul, hsign_eval,
          ih (monoDeg μ') hμ'_deg w hw_le (n + (-1 - (jr.2 : ℤ)) - j) _,
          MultiHeisenbergVOA.prod_J, MultiHeisenbergVOA.prod_J, evalAlphaVOAK_aMode]
    intro u hu n v
    have hu_sum : u = ∑ μ ∈ u.val.support,
        (⟨MvPolynomial.monomial μ (u.val.coeff μ)⟩ : MultiHeisenbergVOA (Polynomial ℚ) L (Polynomial.X + 1)) := by
      apply MultiHeisenbergVOA.ext
      have hsum : (∑ μ ∈ u.val.support,
          (⟨MvPolynomial.monomial μ (u.val.coeff μ)⟩ :
            MultiHeisenbergVOA (Polynomial ℚ) L (Polynomial.X + 1))).val =
          ∑ μ ∈ u.val.support, MvPolynomial.monomial μ (u.val.coeff μ) :=
        map_sum (MultiHeisenbergVOA.toPolyEquiv (L := L) (κ := Polynomial.X + 1)) _ _
      rw [hsum]
      exact u.val.as_sum
    conv_lhs => rw [hu_sum]
    conv_rhs => rw [hu_sum]
    rw [map_sum, LinearMap.sum_apply, evalAlphaVOAK_sum, evalAlphaVOAK_sum, map_sum,
      LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun μ hμ => hmon μ (u.val.coeff μ) (hu μ hμ) n v

theorem evalAlphaVOAK_T (α : 𝕜) {L : ℕ}
    (u : MultiHeisenbergVOA (Polynomial ℚ) L (Polynomial.X + 1)) :
    evalAlphaVOAK α (MultiHeisenbergVOA.T u) = MultiHeisenbergVOA.T (evalAlphaVOAK α u) := by
  rw [← MultiHeisenbergVOA.T_eq, ← MultiHeisenbergVOA.T_eq,
    ← VertexSuperAlgebra.prod_neg_two_vac (𝕜 := Polynomial ℚ) u,
    ← VertexSuperAlgebra.prod_neg_two_vac (𝕜 := 𝕜) (evalAlphaVOAK α u),
    evalAlphaVOAK_prod, MultiHeisenbergVOA.vac_eq, MultiHeisenbergVOA.vac_eq, evalAlphaVOAK_vac]

theorem evalAlphaVOAK_T_iter (α : 𝕜) {L : ℕ} (r : ℕ)
    (u : MultiHeisenbergVOA (Polynomial ℚ) L (Polynomial.X + 1)) :
    evalAlphaVOAK α (((MultiHeisenbergVOA.T (L := L) (κ := Polynomial.X + 1))^[r]) u) =
      ((MultiHeisenbergVOA.T (L := L) (κ := α + 1))^[r]) (evalAlphaVOAK α u) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', evalAlphaVOAK_T, ih]

theorem evalAlphaVOAK_miuraU (α : 𝕜) (L s : ℕ) :
    evalAlphaVOAK α (MultiHeisenbergVOA.miuraU (Polynomial.X : Polynomial ℚ) L s) =
      MultiHeisenbergVOA.miuraU α L s := by
  induction L generalizing s with
  | zero =>
    cases s with
    | zero => exact evalAlphaVOAK_vac α
    | succ s' => exact evalAlphaVOAK_zero α
  | succ L ih =>
    cases s with
    | zero => exact evalAlphaVOAK_vac α
    | succ s' =>
      have hsub : ∀ u v : MultiHeisenbergVOA (Polynomial ℚ) (L + 1) (Polynomial.X + 1),
          evalAlphaVOAK α (u - v) = evalAlphaVOAK α u - evalAlphaVOAK α v := fun u v => by
        apply MultiHeisenbergVOA.ext; simp [map_sub]
      have hJ : evalAlphaVOAK α (MultiHeisenbergVOA.J (0 : Fin (L + 1))) =
          MultiHeisenbergVOA.J (0 : Fin (L + 1)) := by
        rw [MultiHeisenbergVOA.J, MultiHeisenbergVOA.J, evalAlphaVOAK_aMode, evalAlphaVOAK_vac]
      have hren : ∀ (v : MultiHeisenbergVOA (Polynomial ℚ) L (Polynomial.X + 1)),
          evalAlphaVOAK α (MultiHeisenbergVOA.embedSucc v) =
            MultiHeisenbergVOA.embedSucc (evalAlphaVOAK α v) := by
        intro v
        apply MultiHeisenbergVOA.ext
        rcases v with ⟨p⟩
        change MvPolynomial.map (Polynomial.aeval α).toRingHom (MvPolynomial.rename _ p) =
          MvPolynomial.rename _ (MvPolynomial.map (Polynomial.aeval α).toRingHom p)
        induction p using MvPolynomial.induction_on with
        | C c => simp
        | add g h hg hh => rw [map_add, map_add, map_add, map_add, hg, hh]
        | mul_X g x hg =>
          rw [map_mul, map_mul, map_mul, map_mul, hg, MvPolynomial.rename_X, MvPolynomial.map_X,
            MvPolynomial.map_X, MvPolynomial.rename_X]
      rw [MultiHeisenbergVOA.miuraU_succ_succ, MultiHeisenbergVOA.miuraU_succ_succ,
        hsub, evalAlphaVOAK_add, evalAlphaVOAK_prod, hJ, evalAlphaVOAK_smul, Polynomial.aeval_X,
        evalAlphaVOAK_T, hren, hren, ih (s' + 1), ih s']

theorem evalAlphaVOAK_evalMiuraPBW (α : 𝕜) (L : ℕ) (m : WMonomial) :
    evalAlphaVOAK α (evalMiuraPBW (Polynomial.X : Polynomial ℚ) L m) = evalMiuraPBW α L m := by
  unfold evalMiuraPBW
  induction (wMonList m) with
  | nil => exact evalAlphaVOAK_vac α
  | cons p tl ih =>
    simp only [List.foldr_cons]
    rw [evalAlphaVOAK_prod, evalAlphaVOAK_T_iter, evalAlphaVOAK_miuraU, ih]

/-- Evaluate a bivariate polynomial `P(α, λ) : MvPolynomial (Fin 2) ℚ` at `(α, lam) ∈ R × R`. -/
def eval2Param {R : Type*} [CommRing R] [Algebra ℚ R] (α lam : R) :
    MvPolynomial (Fin 2) ℚ →ₐ[ℚ] R :=
  MvPolynomial.aeval fun i : Fin 2 => if i = 0 then α else lam

@[simp] theorem eval2Param_X0 {R : Type*} [CommRing R] [Algebra ℚ R] (α lam : R) :
    eval2Param α lam (MvPolynomial.X 0) = α := by simp [eval2Param]

@[simp] theorem eval2Param_X1 {R : Type*} [CommRing R] [Algebra ℚ R] (α lam : R) :
    eval2Param α lam (MvPolynomial.X 1) = lam := by simp [eval2Param]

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

/-- **All-$L$, Arbitrary-Ring Structure Constant Expansion (`evalMiuraPBW_prod_eq_sum_wInfStructConst_all_L`)**:
for every commutative `ℚ`-algebra `𝕜`, every `α : 𝕜`, every `L : ℕ` (including `L = 0, 1, 2, ...`),
every `n : ℤ`, and every `m₁, m₂ : WMonomial`:
$$(\mathrm{evalMiuraPBW}(\alpha, L, m_1))_{(n)} (\mathrm{evalMiuraPBW}(\alpha, L, m_2))
  = \sum_{m_3} c_{m_1, m_2; n}^{m_3}(\alpha, L) \cdot \mathrm{evalMiuraPBW}(\alpha, L, m_3).$$ -/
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
