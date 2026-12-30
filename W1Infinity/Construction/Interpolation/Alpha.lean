module

public import W1Infinity.Construction.Symbols
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Specialization of boson states in the Miura parameter

The Miura fields of free bosons of level `α + 1` depend polynomially on `α`. So the bosons are also considered over the
polynomial ring `ℚ[X]`, with `X` in the place of `α`. This file specializes states of `k` free bosons of level `X + 1`
over `ℚ[X]` to states of `k` free bosons of level `α + 1` over `ℚ`, where `α` is a rational number.

* `evalAlphaVOA α` is this specialization: it sets `X = α` in the coefficients of a state.
* `evalAlphaVOA_prod`: it preserves all products, `(u₍ₙ₎v)(α) = u(α)₍ₙ₎v(α)` for every integer `n`.
* `evalAlphaVOA_aMode`: it commutes with the modes of the currents.
* `evalAlphaVOA_smul`: the product of a state with a polynomial `p` goes to the product with the number `p(α)`. The
  specialization is also additive and preserves the vacuum (`evalAlphaVOA_add`, `evalAlphaVOA_vac`).

So every identity between products of states over `ℚ[X]` holds at all rational values of `α`. The statement on products
is proved by induction on the polynomial degree of `u`. A monomial is a mode of a current applied to a shorter monomial,
and the coefficients of the associativity formula, a case of the Borcherds identity, are rational numbers, which the
specialization does not change.

`W1Infinity.Construction.Interpolation.Products` treats the translation `T` and the Miura fields. The specialization at
an element of an arbitrary commutative `ℚ`-algebra is `evalAlphaVOAK` in
`W1Infinity.Construction.Interpolation.Continuation`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Fock

open VertexAlgebraTools

open scoped TensorProduct

section AlphaBaseChange

/-- The specialization of a state `v` of `k` free bosons of level `X + 1` over the polynomial ring `ℚ[X]` at a rational
number `α`: the state `v(α)` of `k` free bosons of level `α + 1` over `ℚ` with `X = α` in all coefficients. -/
def evalAlphaVOA (α : ℚ) {k : ℕ}
    (v : FreeBosons (Polynomial ℚ) k (Polynomial.X + 1)) :
    FreeBosons ℚ k (α + 1) :=
  ⟨MvPolynomial.map (Polynomial.evalRingHom α) v.val⟩

@[simp] theorem evalAlphaVOA_val (α : ℚ) {k : ℕ}
    (v : FreeBosons (Polynomial ℚ) k (Polynomial.X + 1)) :
    (evalAlphaVOA α v).val = MvPolynomial.map (Polynomial.evalRingHom α) v.val := rfl

@[simp] theorem evalAlphaVOA_zero (α : ℚ) {k : ℕ} :
    evalAlphaVOA α (0 : FreeBosons (Polynomial ℚ) k (Polynomial.X + 1)) = 0 := by
  apply FreeBosons.ext; simp

/-- The specialization at `α` is additive: `(u + v)(α) = u(α) + v(α)`. -/
@[simp] theorem evalAlphaVOA_add (α : ℚ) {k : ℕ}
    (u v : FreeBosons (Polynomial ℚ) k (Polynomial.X + 1)) :
    evalAlphaVOA α (u + v) = evalAlphaVOA α u + evalAlphaVOA α v := by
  apply FreeBosons.ext; simp [map_add]

@[simp] theorem evalAlphaVOA_sub (α : ℚ) {k : ℕ}
    (u v : FreeBosons (Polynomial ℚ) k (Polynomial.X + 1)) :
    evalAlphaVOA α (u - v) = evalAlphaVOA α u - evalAlphaVOA α v := by
  apply FreeBosons.ext; simp [map_sub]

/-- The specialization at `α` of the product of a polynomial `p ∈ ℚ[X]` and a state `u` is the product of the number
`p(α)` and the state `u(α)`. -/
@[simp] theorem evalAlphaVOA_smul (α : ℚ) {k : ℕ} (p : Polynomial ℚ)
    (u : FreeBosons (Polynomial ℚ) k (Polynomial.X + 1)) :
    evalAlphaVOA α (p • u) = p.eval α • evalAlphaVOA α u := by
  apply FreeBosons.ext
  rw [evalAlphaVOA_val, FreeBosons.smul_val, FreeBosons.smul_val,
    Algebra.smul_def, Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq,
    map_mul, MvPolynomial.map_C]
  rfl

/-- The specialization at `α` takes the vacuum to the vacuum. -/
@[simp] theorem evalAlphaVOA_vac (α : ℚ) {k : ℕ} :
    evalAlphaVOA α (FreeBosons.vac (𝕜 := Polynomial ℚ) (L := k) (κ := Polynomial.X + 1)) =
      FreeBosons.vac := by
  apply FreeBosons.ext; simp

theorem evalAlphaVOA_sum {ι : Type*} (α : ℚ) {k : ℕ} (s : Finset ι)
    (f : ι → FreeBosons (Polynomial ℚ) k (Polynomial.X + 1)) :
    evalAlphaVOA α (∑ x ∈ s, f x) = ∑ x ∈ s, evalAlphaVOA α (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => rw [Finset.sum_insert hat, Finset.sum_insert hat, evalAlphaVOA_add, ih]

/-- The specialization at `α` commutes with the modes of the currents: `(Jᵢ₍ₘ₎v)(α) = Jᵢ₍ₘ₎(v(α))` for all integers `m`.
On the left side `Jᵢ₍ₘ₎` is the mode of a boson of level `X + 1`, and on the right side that of a boson of level
`α + 1`. -/
theorem evalAlphaVOA_aMode (α : ℚ) {k : ℕ} (i : Fin k) (m : ℤ)
    (v : FreeBosons (Polynomial ℚ) k (Polynomial.X + 1)) :
    evalAlphaVOA α (FreeBosons.aMode i m v) =
      FreeBosons.aMode i m (evalAlphaVOA α v) := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  apply FreeBosons.ext
  by_cases hmn : m < 0
  · let r := Int.toNat (-1 - m)
    have hmr : m = -1 - (r : ℤ) := by omega
    rw [hmr, evalAlphaVOA_val, FreeBosons.aMode_neg_val, FreeBosons.aMode_neg_val,
      evalAlphaVOA_val, map_mul, MvPolynomial.map_X]
  · let r := Int.toNat (m - 1)
    have hmr : m = (r : ℤ) + 1 := by omega
    rw [hmr, evalAlphaVOA_val, FreeBosons.aMode_pos_val, FreeBosons.aMode_pos_val,
      evalAlphaVOA_val, Algebra.smul_def, Algebra.smul_def, MvPolynomial.algebraMap_eq,
      MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.map_C]
    have hc : Polynomial.evalRingHom α (((r + 1 : ℕ) : Polynomial ℚ) * (Polynomial.X + 1)) =
        ((r + 1 : ℕ) : ℚ) * (α + 1) := by
      simp [Polynomial.evalRingHom]
    rw [hc]
    congr 1
    rcases v with ⟨p⟩
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add g h hg hh => simp [map_add, hg, hh]
    | mul_X g js hg =>
      simp only [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply,
        map_add, MvPolynomial.map_X, hg]
      congr 1
      by_cases hjs : js = (i, r)
      · rw [ite_eq_left hjs, ite_eq_left hjs, map_one]
      · rw [ite_eq_right hjs, ite_eq_right hjs, map_zero]

/-- The specialization at a rational number `α` preserves all products: `(u₍ₙ₎v)(α) = u(α)₍ₙ₎v(α)` for all states `u`
and `v` of `k` free bosons of level `X + 1` over `ℚ[X]` and all integers `n`. -/
theorem evalAlphaVOA_prod (α : ℚ) {k : ℕ} (n : ℤ)
    (u v : FreeBosons (Polynomial ℚ) k (Polynomial.X + 1)) :
    evalAlphaVOA α (VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) n u v) =
      VertexSuperAlgebra.prod (𝕜 := ℚ) n (evalAlphaVOA α u) (evalAlphaVOA α v) := by
  suffices hall : ∀ d : ℕ, ∀ (u : FreeBosons (Polynomial ℚ) k (Polynomial.X + 1)),
      PolyDegLe d u.val → ∀ (n : ℤ) (v : FreeBosons (Polynomial ℚ) k (Polynomial.X + 1)),
      evalAlphaVOA α (VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) n u v) =
        VertexSuperAlgebra.prod (𝕜 := ℚ) n (evalAlphaVOA α u) (evalAlphaVOA α v) by
    exact hall u.val.totalDegree u (fun _ hm => Finset.le_sup
      (f := fun s : (Fin k × ℕ) →₀ ℕ => s.sum fun _ e => e) hm) n v
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    have hmon : ∀ (μ : (Fin k × ℕ) →₀ ℕ) (p : Polynomial ℚ), monoDeg μ ≤ d →
        ∀ (n : ℤ) (v : FreeBosons (Polynomial ℚ) k (Polynomial.X + 1)),
        evalAlphaVOA α (VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) n ⟨MvPolynomial.monomial μ p⟩ v) =
          VertexSuperAlgebra.prod (𝕜 := ℚ) n (evalAlphaVOA α ⟨MvPolynomial.monomial μ p⟩) (evalAlphaVOA α v) := by
      intro μ p hμdeg n v
      by_cases hμ0 : μ = 0
      · subst hμ0
        have hC : (⟨MvPolynomial.monomial 0 p⟩ : FreeBosons (Polynomial ℚ) k (Polynomial.X + 1)) =
            p • VertexSuperAlgebra.vac (𝕜 := Polynomial ℚ) := by
          apply FreeBosons.ext
          rw [FreeBosons.smul_val, FreeBosons.vac_eq, FreeBosons.vac_val,
            MvPolynomial.monomial_zero', Algebra.smul_def, mul_one]; rfl
        rw [hC, map_smul, LinearMap.smul_apply, evalAlphaVOA_smul, evalAlphaVOA_smul,
          map_smul, LinearMap.smul_apply]
        have hvac : evalAlphaVOA α (VertexSuperAlgebra.vac (𝕜 := Polynomial ℚ) :
            FreeBosons (Polynomial ℚ) k (Polynomial.X + 1)) =
            VertexSuperAlgebra.vac (𝕜 := ℚ) := by
          rw [FreeBosons.vac_eq, FreeBosons.vac_eq]; exact evalAlphaVOA_vac α
        rw [hvac]
        by_cases hn1 : n = -1
        · subst hn1
          rw [VertexSuperAlgebra.vac_neg_one, VertexSuperAlgebra.vac_neg_one]
        · rw [VertexSuperAlgebra.vac_prod_ne n v hn1,
            VertexSuperAlgebra.vac_prod_ne n (evalAlphaVOA α v) hn1, evalAlphaVOA_zero]
      · obtain ⟨⟨i, r⟩, hir⟩ := Finsupp.support_nonempty_iff.mpr hμ0
        let ν : (Fin k × ℕ) →₀ ℕ := μ - Finsupp.single (i, r) 1
        have hμ_eq : μ = Finsupp.single (i, r) 1 + ν := by
          ext q
          by_cases hq : q = (i, r)
          · subst hq
            have hpos : 1 ≤ μ (i, r) := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hir))
            simp only [ν, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
          · simp only [ν, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hq,
              zero_add, tsub_zero]
        have hν_deg : monoDeg ν < d := by
          have := congrArg monoDeg hμ_eq
          rw [monoDeg_add, monoDeg_single] at this; omega
        let f : FreeBosons (Polynomial ℚ) k (Polynomial.X + 1) := ⟨MvPolynomial.monomial ν p⟩
        have hf_deg : PolyDegLe (monoDeg ν) f.val := fun m hm => by
          have hmeq : m = ν := by
            by_contra hne
            exact MvPolynomial.mem_support_iff.mp hm (by rw [MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm hne)])
          subst hmeq; exact le_refl _
        have hfac : (⟨MvPolynomial.monomial μ p⟩ : FreeBosons (Polynomial ℚ) k (Polynomial.X + 1)) =
            VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) (-1 - (r : ℤ)) (FreeBosons.J i) f := by
          apply FreeBosons.ext
          rw [FreeBosons.prod_J, FreeBosons.aMode_neg_val, hμ_eq,
            MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
        have hfac_eval : evalAlphaVOA α
          (⟨MvPolynomial.monomial μ p⟩ : FreeBosons (Polynomial ℚ) k (Polynomial.X + 1)) =
            VertexSuperAlgebra.prod (𝕜 := ℚ) (-1 - (r : ℤ)) (FreeBosons.J i) (evalAlphaVOA α f) := by
          rw [hfac, FreeBosons.prod_J, evalAlphaVOA_aMode, FreeBosons.prod_J]
        conv_lhs => rw [hfac]
        rw [hfac_eval]
        rw [VertexSuperAlgebra.borcherds_iterate (𝕜 := Polynomial ℚ) v (-1 - (r : ℤ)) n
              (VertexAlgebra.proj_even_eq _) (VertexAlgebra.proj_even_eq _),
            VertexSuperAlgebra.borcherds_iterate (𝕜 := ℚ) (evalAlphaVOA α v) (-1 - (r : ℤ)) n
              (VertexAlgebra.proj_even_eq _) (VertexAlgebra.proj_even_eq _)]
        obtain ⟨N₁, hN₁⟩ := VertexSuperAlgebra.truncation (𝕜 := Polynomial ℚ) f v
        obtain ⟨N₂, hN₂⟩ := FreeBosons.aMode_trunc (κ := Polynomial.X + 1) i v
        obtain ⟨N₃, hN₃⟩ := VertexSuperAlgebra.truncation (𝕜 := ℚ) (evalAlphaVOA α f) (evalAlphaVOA α v)
        obtain ⟨N₄, hN₄⟩ := FreeBosons.aMode_trunc (κ := α + 1) i (evalAlphaVOA α v)
        let M : ℕ := max (max (Int.toNat (max ((N₁ : ℤ) - n) 0)) N₂)
          (max (Int.toNat (max ((N₃ : ℤ) - n) 0)) N₄)
        have hM1 : ∀ j : ℕ, M ≤ j →
            ((-1 : Polynomial ℚ) ^ j * genChoose ((-1 - (r : ℤ) : ℤ) : Polynomial ℚ) j) •
              (VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) (-1 - (r : ℤ) - j) (FreeBosons.J i)
                  (VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) (n + j) f v) -
                (intSign (Polynomial ℚ) (-1 - (r : ℤ)) * Parity.koszulSign (Polynomial ℚ) Parity.even Parity.even) •
                  VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) (n + (-1 - (r : ℤ)) - j) f
                    (VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) j (FreeBosons.J i) v)) = 0 := by
          intro j hj
          rw [FreeBosons.prod_J, FreeBosons.prod_J,
            hN₁ (n + j) (by omega), map_zero, hN₂ j (by omega), map_zero, smul_zero, sub_self, smul_zero]
        have hM2 : ∀ j : ℕ, M ≤ j →
            ((-1 : ℚ) ^ j * genChoose ((-1 - (r : ℤ) : ℤ) : ℚ) j) •
              (VertexSuperAlgebra.prod (𝕜 := ℚ) (-1 - (r : ℤ) - j) (FreeBosons.J i)
                  (VertexSuperAlgebra.prod (𝕜 := ℚ) (n + j) (evalAlphaVOA α f) (evalAlphaVOA α v)) -
                (intSign ℚ (-1 - (r : ℤ)) * Parity.koszulSign ℚ Parity.even Parity.even) •
                  VertexSuperAlgebra.prod (𝕜 := ℚ) (n + (-1 - (r : ℤ)) - j) (evalAlphaVOA α f)
                    (VertexSuperAlgebra.prod (𝕜 := ℚ) j (FreeBosons.J i) (evalAlphaVOA α v))) = 0 := by
          intro j hj
          rw [FreeBosons.prod_J, FreeBosons.prod_J,
            hN₃ (n + j) (by omega), map_zero, hN₄ j (by omega), map_zero, smul_zero, sub_self, smul_zero]
        rw [finiteSum_eq_sum_range hM1, finiteSum_eq_sum_range hM2, evalAlphaVOA_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [evalAlphaVOA_smul, evalAlphaVOA_sub, evalAlphaVOA_smul]
        have hcoeff1 : (((-1 : Polynomial ℚ) ^ j * genChoose ((-1 - (r : ℤ) : ℤ) : Polynomial ℚ) j)).eval α =
            (-1 : ℚ) ^ j * genChoose ((-1 - (r : ℤ) : ℤ) : ℚ) j := by
          have hgc : (genChoose ((-1 - (r : ℤ) : ℤ) : Polynomial ℚ) j).eval α =
              genChoose ((-1 - (r : ℤ) : ℤ) : ℚ) j := by
            rw [genChoose_eq_genChooseR, genChoose_eq_genChooseR, genChooseR, genChooseR,
              smul_eq_mul, smul_eq_mul, ← Polynomial.coe_evalRingHom, map_mul, descPoch_map]
            congr 1
            · rw [show VertexAlgebraTools.invFact (Polynomial ℚ) j = Polynomial.C (VertexAlgebraTools.invFact ℚ j) by
                  unfold VertexAlgebraTools.invFact; rfl, Polynomial.coe_evalRingHom, Polynomial.eval_C]
            · simp [Polynomial.evalRingHom]
          rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one, hgc]
        have hcoeff2 : (intSign (Polynomial ℚ) (-1 - (r : ℤ)) *
              Parity.koszulSign (Polynomial ℚ) Parity.even Parity.even).eval α =
            intSign ℚ (-1 - (r : ℤ)) * Parity.koszulSign ℚ Parity.even Parity.even := by
          simp only [Parity.koszulSign_even_left, mul_one, intSign]
          split_ifs <;> simp
        rw [hcoeff1, hcoeff2]
        congr 1
        rw [FreeBosons.prod_J, FreeBosons.prod_J,
          FreeBosons.prod_J, FreeBosons.prod_J,
          evalAlphaVOA_aMode, ih (monoDeg ν) hν_deg f hf_deg (n + j) v,
          ih (monoDeg ν) hν_deg f hf_deg (n + (-1 - (r : ℤ)) - j) _, evalAlphaVOA_aMode]
    intro u hu n v
    have hu_sum : u = ∑ μ ∈ u.val.support,
        (⟨MvPolynomial.monomial μ (u.val.coeff μ)⟩ : FreeBosons (Polynomial ℚ) k (Polynomial.X + 1)) := by
      apply FreeBosons.ext
      have hval : (∑ μ ∈ u.val.support,
            (⟨MvPolynomial.monomial μ (u.val.coeff μ)⟩ : FreeBosons (Polynomial ℚ) k (Polynomial.X + 1))).val =
          ∑ μ ∈ u.val.support, MvPolynomial.monomial μ (u.val.coeff μ) :=
        map_sum (FreeBosons.toPolyEquiv (L := k) (κ := Polynomial.X + 1)) _ _
      rw [hval]; exact u.val.as_sum
    conv_lhs => rw [hu_sum]
    conv_rhs => rw [hu_sum]
    rw [map_sum, LinearMap.sum_apply, evalAlphaVOA_sum, evalAlphaVOA_sum, map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun μ hμ => hmon μ (u.val.coeff μ) (hu μ hμ) n v

end AlphaBaseChange

end W1Infinity.Fock
