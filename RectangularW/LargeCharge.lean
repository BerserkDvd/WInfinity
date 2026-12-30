module

public import RectangularW.Linear
public import RectangularW.Vacuum
public import VertexAlgebraTools.SimpleQuotients.NullVectors
public import Mathlib.Algebra.MvPolynomial.Derivation

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.Ring

/-!
# There are no null vectors for a large charge

Consider the algebra `MatW1Inf I R ε₁ ε₃ c` over the polynomial ring `R = ℚ[X]` at the point `ε₁ = 0`, `ε₃ = 1`,
`c = X²`. This is the limit of a large charge. A null vector is a vector `x` with `⟨0|b₍ₙ₎x⟩ = 0` for all vectors `b`
and all integers `n`.

**Theorem** (`MatW1Inf.eq_zero_of_mem_rad_polynomial`). At this point zero is the only null vector.

*Proof.* At `ε₁ = 0`, `ε₃ = 1` the commutator of two modes of the generators is a combination of modes with rational
coefficients, plus a rational multiple of `c`. Give the degree one to `X` and to all letters of the words. So `Xʲ`
times a word with `k` letters has the degree `j + k`. The modes `uₛ^{ab}₍ₘ₎` raise the degree by at most one. In the
leading order the creation modes, `m < 0`, are the variables of a polynomial ring over `ℚ`, and a mode with `m ≥ 0`
acts on it as a derivation that maps the variables to numbers, the contractions. This is Wick's theorem
(`annihilation_mem_symbolPairs`).

If `x` is a null vector, then so is every vector that arises from it by modes with `m ≥ 0`. So the constant terms of all
corresponding derivatives of its leading part `f` vanish. The contractions are not degenerate: for fixed `w` the
contraction of `uₛ^{ba}₍ₘ₎`, `m = s + w + 1`, with the letter `u_{w-k}^{ab}₍₋₁₋ₖ₎` is `(-1)ˢ s! (w-k)! C(m,k)`, and the
polynomials `C(m,k)` in `m`, for `0 ≤ k ≤ w`, are linearly independent. So all partial derivatives are combinations of
the derivations of the modes, and all coefficients of `f` vanish. But the leading part of a vector `x ≠ 0` is not zero.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra
open scoped Polynomial

/-- Let `v₀, …, v_{w-1}` be elements of an abelian group. If the sums `∑ₖ C(z,k) vₖ` lie in a subgroup for all integers
`z ≥ z₀`, then all `vₖ` lie in it. For the proof consider the differences of the sums for `z + 1` and `z`. -/
private theorem mem_of_sum_choose_mem {M : Type*} [AddCommGroup M] (S : AddSubgroup M) {w z₀ : ℕ} {v : ℕ → M}
    (h : ∀ z, z₀ ≤ z → ∑ k ∈ Finset.range w, z.choose k • v k ∈ S) : ∀ k < w, v k ∈ S := by
  induction w generalizing v with
  | zero => intro k hk; omega
  | succ w ih =>
    have h1 : ∀ k < w, v (k + 1) ∈ S := ih fun z hz => by
      have h2 := sub_mem (h (z + 1) (by omega)) (h z hz)
      rw [Finset.sum_range_succ', Finset.sum_range_succ', Nat.choose_zero_right, Nat.choose_zero_right,
        add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib] at h2
      refine (congrArg (· ∈ S) (Finset.sum_congr rfl fun k _ => ?_)).mp h2
      rw [Nat.choose_succ_succ', add_smul, add_sub_cancel_right]
    rintro (_ | k) hk
    · have h2 := h z₀ le_rfl
      rw [Finset.sum_range_succ', Nat.choose_zero_right, one_smul] at h2
      exact (add_mem_cancel_left (sum_mem fun k hk => nsmul_mem (h1 k (Finset.mem_range.mp hk)) _)).mp h2
    · exact h1 k (by omega)

/-! ### The leading part of a vector for a large charge -/

section Symbols

variable {V : Type*} [AddCommGroup V] [Module ℚ[X] V] [VertexAlgebra ℚ[X] V] {I : Type*} {u : ℕ → I → I → V}

/-- The product of the letters of a word, as a monomial in commuting variables. -/
def letterProd (l : List (MatLetter I)) : MvPolynomial (MatLetter I) ℚ := (l.map MvPolynomial.X).prod

variable (u) in
/-- **The vectors of degree at most `n` and their leading parts.** The variable `X` of the base ring `ℚ[X]` and all
letters have the degree one. The pairs `(x, f)` in this group are the sums of pairs of the following form: `x` is a
multiple `p w` of a word `w` with `k` letters, where `deg p + k ≤ n`, and `f` is the product of the letters of `w`,
multiplied by the coefficient of `X^(n-k)` in `p`. -/
def symbolPairs (n : ℕ) : AddSubgroup (V × MvPolynomial (MatLetter I) ℚ) :=
  AddSubgroup.closure {z | ∃ (p : ℚ[X]) (l : List (MatLetter I)), p.natDegree + l.length ≤ n ∧
    z = (p • modeWord ℚ[X] (matGen u) l, p.coeff (n - l.length) • letterProd l)}

variable {n : ℕ} {x : V} {f : MvPolynomial (MatLetter I) ℚ}

private theorem word_mem_symbolPairs {p : ℚ[X]} {l : List (MatLetter I)} (h : p.natDegree + l.length ≤ n) :
    (p • modeWord ℚ[X] (matGen u) l, p.coeff (n - l.length) • letterProd l) ∈ symbolPairs u n :=
  AddSubgroup.subset_closure ⟨p, l, h, rfl⟩

/-- An additive map maps all pairs into a subgroup if it does so for the multiples of the words. -/
private theorem map_symbolPairs {W : Type*} [AddCommGroup W] (S : AddSubgroup W)
    (F : V × MvPolynomial (MatLetter I) ℚ →+ W) (h : ∀ (p : ℚ[X]) (l : List (MatLetter I)), p.natDegree + l.length ≤ n →
      F (p • modeWord ℚ[X] (matGen u) l, p.coeff (n - l.length) • letterProd l) ∈ S)
    (hx : (x, f) ∈ symbolPairs u n) : F (x, f) ∈ S := by
  have h1 : symbolPairs u n ≤ S.comap F := (AddSubgroup.closure_le _).mpr (by
    rintro _ ⟨p, l, hl, rfl⟩
    exact h p l hl)
  exact h1 hx

/-- Multiplication by a polynomial of degree at most `k`. -/
private theorem smul_mem_symbolPairs {k : ℕ} {q : ℚ[X]} (hq : q.natDegree ≤ k) (h : (x, f) ∈ symbolPairs u n) :
    (q • x, q.coeff k • f) ∈ symbolPairs u (k + n) := by
  refine map_symbolPairs (symbolPairs u (k + n)) ((DistribSMul.toAddMonoidHom V q).prodMap
    (DistribSMul.toAddMonoidHom _ (q.coeff k))) (fun p l hl => ?_) h
  change (q • p • modeWord ℚ[X] (matGen u) l, q.coeff k • p.coeff (n - l.length) • letterProd l) ∈ _
  rw [smul_smul, smul_smul, ← Polynomial.coeff_mul_add_eq_of_natDegree_le hq (by omega),
    ← Nat.add_sub_assoc (by omega)]
  exact word_mem_symbolPairs (by have := Polynomial.natDegree_mul_le (p := q) (q := p); omega)

/-- A vector of degree at most `n` has the leading part zero in degree `n + 1`. -/
private theorem mem_symbolPairs_succ (h : (x, f) ∈ symbolPairs u n) : (x, 0) ∈ symbolPairs u (n + 1) := by
  refine map_symbolPairs (symbolPairs u (n + 1)) ((AddMonoidHom.id V).prodMap 0) (fun p l hl => ?_) h
  have h1 := word_mem_symbolPairs (u := u) (n := n + 1) (p := p) (l := l) (by omega)
  rwa [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_smul] at h1

/-- A creation mode multiplies the leading part by its letter. -/
private theorem creation_mem_symbolPairs (h : (x, f) ∈ symbolPairs u n) (p : MatLetter I) :
    (prod (𝕜 := ℚ[X]) (-1 - (p.2 : ℤ)) (matGen u p.1) x, MvPolynomial.X p * f) ∈ symbolPairs u (n + 1) := by
  refine map_symbolPairs (symbolPairs u (n + 1)) ((prod (𝕜 := ℚ[X]) (-1 - (p.2 : ℤ))
    (matGen u p.1)).toAddMonoidHom.prodMap (AddMonoidHom.mulLeft (MvPolynomial.X p))) (fun q l hl => ?_) h
  change (prod (𝕜 := ℚ[X]) _ _ (q • modeWord ℚ[X] (matGen u) l), MvPolynomial.X p * (q.coeff _ • letterProd l)) ∈ _
  have h1 := word_mem_symbolPairs (u := u) (n := n + 1) (p := q) (l := p :: l) (by rw [List.length_cons]; omega)
  rwa [List.length_cons, Nat.add_sub_add_right, modeWord_cons, letterProd, List.map_cons, List.prod_cons,
    ← mul_smul_comm, ← map_smul] at h1

/-- The vacuum expectation value of a vector of degree at most `n` has the coefficient `f(0)` at `Xⁿ`, where `f` is the
leading part of the vector. -/
private theorem coeff_of_mem_symbolPairs {ε : V →ₗ[ℚ[X]] ℚ[X]} (h1 : ε (vac (𝕜 := ℚ[X])) = 1)
    (h2 : ∀ (p : MatLetter I) (x : V), ε (prod (𝕜 := ℚ[X]) (-1 - (p.2 : ℤ)) (matGen u p.1) x) = 0)
    (h : (x, f) ∈ symbolPairs u n) : (ε x).coeff n = MvPolynomial.constantCoeff f := by
  let F : V × MvPolynomial (MatLetter I) ℚ →+ ℚ :=
    ((Polynomial.lcoeff ℚ n).toAddMonoidHom.comp ε.toAddMonoidHom).comp (AddMonoidHom.fst _ _) -
      (MvPolynomial.constantCoeff : _ →+* ℚ).toAddMonoidHom.comp (AddMonoidHom.snd _ _)
  refine sub_eq_zero.mp (AddSubgroup.mem_bot.mp (map_symbolPairs ⊥ F (fun p l hl => AddSubgroup.mem_bot.mpr ?_) h))
  change (ε (p • modeWord ℚ[X] (matGen u) l)).coeff n -
    MvPolynomial.constantCoeff (p.coeff (n - l.length) • letterProd l) = 0
  cases l with
  | nil => simp [h1, letterProd]
  | cons q l => simp [h2, letterProd]

/-! ### Wick's theorem in the leading order -/

variable [DecidableEq I]

/-- **The contraction** of the mode `uₛ^{ab}₍ₘ₎`, `m ≥ 0`, with the letter `((r, a', b'), k)`, which stands for the
creation mode `u_r^{a'b'}₍₋₁₋ₖ₎`: the coefficient of `c` in the commutator of these two modes for the parameters
`ε₁ = 0`, `ε₃ = 1`. It is `(-1)ˢ s! r! C(m,k) δ_{ab'} δ_{a'b}` for `m = s + r + 1 + k`, and zero otherwise. -/
def contraction (i : ℕ × I × I) (m : ℕ) (p : MatLetter I) : ℚ :=
  if m = i.1 + p.1.1 + 1 + p.2 then
    m.choose p.2 * ((-1) ^ i.1 * (i.1.factorial * p.1.1.factorial)) * (dl ℚ i.2.1 p.1.2.2 * dl ℚ p.1.2.1 i.2.2) else 0

/-- The derivation of the polynomial ring in the letters that maps every letter to its contraction with a mode. -/
def contractionDeriv (i : ℕ × I × I) (m : ℕ) :
    Derivation ℚ (MvPolynomial (MatLetter I) ℚ) (MvPolynomial (MatLetter I) ℚ) :=
  MvPolynomial.mkDerivation ℚ fun p => MvPolynomial.C (contraction i m p)

private theorem contractionDeriv_cons (i : ℕ × I × I) (m : ℕ) (p : MatLetter I) (l : List (MatLetter I)) :
    contractionDeriv i m (letterProd (p :: l)) =
      MvPolynomial.X p * contractionDeriv i m (letterProd l) + contraction i m p • letterProd l := by
  rw [letterProd, List.map_cons, List.prod_cons, Derivation.leibniz, contractionDeriv, MvPolynomial.mkDerivation_X,
    smul_eq_mul, smul_eq_mul, mul_comm _ (MvPolynomial.C _), MvPolynomial.C_mul']
  rfl

omit [VertexAlgebra ℚ[X] V] [DecidableEq I] in
private theorem int_smul_mem (S : AddSubgroup V) {r : ℚ[X]} (hr : r ∈ (Int.castRingHom ℚ[X]).range) {x : V}
    (hx : x ∈ S) : r • x ∈ S := by
  obtain ⟨z, rfl⟩ := hr
  rw [eq_intCast, Int.cast_smul_eq_zsmul]
  exact zsmul_mem hx z

/-- For `ε₃ = 1` the products of two generators without the term with the vacuum are combinations of derivatives of the
generators with integral coefficients. -/
private theorem linearProd_sub_mem {S : AddSubgroup V} (hT : ∀ x ∈ S, T (𝕜 := ℚ[X]) x ∈ S) (hu : ∀ s a b, u s a b ∈ S)
    (c : ℚ[X]) (s r t : ℕ) (a b a' b' : I) : linearProd 1 c u s r t a b a' b' -
      (dl ℚ[X] a b' * dl ℚ[X] a' b) • centralCoeff 1 c s r t • vac (𝕜 := ℚ[X]) ∈ S := by
  have hdl : ∀ a b : I, dl ℚ[X] a b ∈ (Int.castRingHom ℚ[X]).range := fun a b => by
    unfold dl; split_ifs; exacts [one_mem _, zero_mem _]
  have hS : ∀ m r a b, shiftPow (1 : ℚ[X]) u m r a b ∈ S := fun m r a b => sum_mem fun p _ =>
    int_smul_mem S (mul_mem (natCast_mem _ _) (pow_mem (neg_mem (one_mem _)) _)) (by
      induction p.1 with
      | zero => exact hu _ _ _
      | succ k ih => rw [Function.iterate_succ_apply']; exact hT _ ih)
  rw [linearProd, add_sub_cancel_right]
  exact sub_mem (int_smul_mem S (hdl _ _) (int_smul_mem S (mul_mem (pow_mem (neg_mem (one_mem _)) _)
    (natCast_mem _ _)) (hS _ _ _ _))) (int_smul_mem S (hdl _ _) (int_smul_mem S (mul_mem (pow_mem (one_mem _) _)
    (natCast_mem _ _)) (hu _ _ _)))

/-- The terms with the vacuum in the commutator of a mode with a creation mode. -/
private theorem sum_centralCoeff (i : ℕ × I × I) (m : ℕ) (p : MatLetter I) (w : V) :
    ∑ t ∈ Finset.range (m + 1), (m.choose t : ℚ[X]) • prod (𝕜 := ℚ[X]) (m + (-1 - (p.2 : ℤ)) - t)
      ((dl ℚ[X] i.2.1 p.1.2.2 * dl ℚ[X] p.1.2.1 i.2.2) • centralCoeff (1 : ℚ[X]) (Polynomial.X ^ 2) i.1 p.1.1 t •
        vac (𝕜 := ℚ[X])) w = (Polynomial.C (contraction i m p) * Polynomial.X ^ 2) • w := by
  have h0 : ∀ t, t ≠ i.1 + p.1.1 + 1 → (m.choose t : ℚ[X]) • prod (𝕜 := ℚ[X]) (m + (-1 - (p.2 : ℤ)) - t)
      ((dl ℚ[X] i.2.1 p.1.2.2 * dl ℚ[X] p.1.2.1 i.2.2) • centralCoeff (1 : ℚ[X]) (Polynomial.X ^ 2) i.1 p.1.1 t •
        vac (𝕜 := ℚ[X])) w = 0 := fun t ht => by
    rw [centralCoeff, ite_eq_right ht, zero_smul, smul_zero, map_zero, LinearMap.zero_apply, smul_zero]
  rw [contraction]
  split_ifs with hm
  · rw [Finset.sum_eq_single (i.1 + p.1.1 + 1) (fun t _ => h0 t) fun h => absurd (Finset.mem_range.mpr (by omega)) h,
      centralCoeff, ite_eq_left rfl, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      show (m : ℤ) + (-1 - (p.2 : ℤ)) - ((i.1 + p.1.1 + 1 : ℕ) : ℤ) = -1 by omega, vac_neg_one, hm,
      Nat.choose_symm_add, smul_smul, smul_smul]
    simp only [map_mul, map_dl, map_natCast, map_pow, map_neg, map_one]
    congr 1
    ring
  · rw [map_zero, zero_mul, zero_smul]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases ht : t = i.1 + p.1.1 + 1
    · rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, vac_prod_ne _ _ (by omega), smul_zero,
        smul_zero, smul_zero]
    · exact h0 t ht

/-- The action of a mode `uₛ^{ab}₍ₘ₎`, `m ≥ 0`, on a word. -/
private theorem annihilation_word (h : HasLinearProducts (1 : ℚ[X]) (Polynomial.X ^ 2) u) (i : ℕ × I × I) (m : ℕ)
    (l : List (MatLetter I)) : (prod (𝕜 := ℚ[X]) (m : ℤ) (matGen u i) (modeWord ℚ[X] (matGen u) l),
      contractionDeriv i m (letterProd l)) ∈ symbolPairs u (l.length + 1) := by
  induction l generalizing i m with
  | nil =>
    rw [modeWord_nil, prod_vac_nonneg _ _ (Int.natCast_nonneg m), letterProd, List.map_nil, List.prod_nil,
      Derivation.map_one_eq_zero]
    exact zero_mem _
  | cons p l ih =>
    -- the word is `p w` with the creation mode `p`
    set w := modeWord ℚ[X] (matGen u) l
    have hl : (w, letterProd l) ∈ symbolPairs u l.length := by
      simpa using word_mem_symbolPairs (u := u) (n := l.length) (p := 1) (l := l) (by simp)
    -- the vectors of lower degree, and the vectors `x` for which all `x₍q₎w` have lower degree
    let L : AddSubgroup V := (symbolPairs u (l.length + 2)).comap (AddMonoidHom.inl V _)
    let S : AddSubgroup V := ⨅ q : ℤ, L.comap ((prod (𝕜 := ℚ[X]) q).flip w).toAddMonoidHom
    have hS : ∀ x, x ∈ S ↔ ∀ q : ℤ, prod (𝕜 := ℚ[X]) q x w ∈ L := fun x => AddSubgroup.mem_iInf
    have hT : ∀ x ∈ S, T (𝕜 := ℚ[X]) x ∈ S := fun x hx => (hS _).mpr fun q => by
      rw [prod_T_left, ← Int.cast_neg]
      exact int_smul_mem L ⟨-q, rfl⟩ ((hS x).mp hx (q - 1))
    have hu : ∀ s a b, u s a b ∈ S := fun s a b => (hS _).mpr fun q => by
      rcases lt_or_ge q 0 with hq | hq
      · obtain ⟨r, rfl⟩ : ∃ r : ℕ, q = -1 - (r : ℤ) := ⟨(-1 - q).toNat, by omega⟩
        exact mem_symbolPairs_succ (creation_mem_symbolPairs hl ((s, a, b), r))
      · lift q to ℕ using hq
        exact mem_symbolPairs_succ (ih (s, a, b) q)
    -- up to vectors of lower degree, the commutator of the two modes is a multiple of the identity
    have h1 : ∑ t ∈ Finset.range (m + 1), (m.choose t : ℚ[X]) • prod (𝕜 := ℚ[X]) (m + (-1 - (p.2 : ℤ)) - t)
        (prod (𝕜 := ℚ[X]) (t : ℤ) (matGen u i) (matGen u p.1)) w -
          (Polynomial.C (contraction i m p) * Polynomial.X ^ 2) • w ∈ L := by
      rw [← sum_centralCoeff, ← Finset.sum_sub_distrib]
      refine sum_mem fun t _ => ?_
      rw [← smul_sub, ← LinearMap.sub_apply, ← map_sub, matGen, matGen, h]
      exact int_smul_mem L (natCast_mem _ _) ((hS _).mp (linearProd_sub_mem hT hu _ _ _ _ _ _ _ _) _)
    have h2 := smul_mem_symbolPairs (k := 2) (Polynomial.natDegree_C_mul_X_pow_le (contraction i m p) 2) hl
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl, Nat.add_comm 2] at h2
    have h3 := add_mem (creation_mem_symbolPairs (ih i m) p) (add_mem (show (_, 0) ∈ symbolPairs u _ from h1) h2)
    rwa [Prod.mk_add_mk, Prod.mk_add_mk, zero_add, sub_add_cancel, ← contractionDeriv_cons, ← comm_formula_nat] at h3

/-- **Wick's theorem in the leading order.** Let the products of the fields `uₛ^{ab}` be those of the generators for
`ε₁ = 0`, `ε₃ = 1`, `c = X²`. Then a mode `uₛ^{ab}₍ₘ₎`, `m ≥ 0`, maps vectors of degree at most `n` to vectors of
degree at most `n + 1`, and it acts on the leading parts as the derivation that maps every letter to its contraction
with the mode. -/
theorem annihilation_mem_symbolPairs (h : HasLinearProducts (1 : ℚ[X]) (Polynomial.X ^ 2) u) (i : ℕ × I × I) (m : ℕ)
    (hx : (x, f) ∈ symbolPairs u n) :
    (prod (𝕜 := ℚ[X]) (m : ℤ) (matGen u i) x, contractionDeriv i m f) ∈ symbolPairs u (n + 1) := by
  refine map_symbolPairs (symbolPairs u (n + 1)) ((prod (𝕜 := ℚ[X]) (m : ℤ) (matGen u i)).toAddMonoidHom.prodMap
    (contractionDeriv i m).toLinearMap.toAddMonoidHom) (fun p l hl => ?_) hx
  change (prod (𝕜 := ℚ[X]) _ _ (p • modeWord ℚ[X] (matGen u) l),
    contractionDeriv i m (p.coeff (n - l.length) • letterProd l)) ∈ _
  rw [map_smul, Derivation.map_smul, show n + 1 = n - l.length + (l.length + 1) by omega]
  exact smul_mem_symbolPairs (by omega) (annihilation_word h i m l)

end Symbols

/-! ### The contractions are not degenerate -/

section Nondegenerate

variable {I : Type*} [DecidableEq I]

/-- The derivation of the mode `uₛ^{ba}₍ₘ₎`, `m = s + w + 1`, in terms of the partial derivatives. -/
private theorem contractionDeriv_eq_sum (a b : I) (s w : ℕ) (f : MvPolynomial (MatLetter I) ℚ) :
    contractionDeriv (s, b, a) (s + w + 1) f = ((-1) ^ s * s.factorial : ℚ) • ∑ k ∈ Finset.range (w + 1),
      (s + w + 1).choose k • ((w - k).factorial : ℚ) • MvPolynomial.pderiv ((w - k, a, b), k) f := by
  have h : contractionDeriv (s, b, a) (s + w + 1) = ((-1) ^ s * s.factorial : ℚ) • ∑ k ∈ Finset.range (w + 1),
      (s + w + 1).choose k • ((w - k).factorial : ℚ) • MvPolynomial.pderiv ((w - k, a, b), k) := by
    refine MvPolynomial.derivation_ext fun ⟨⟨r, a', b'⟩, j⟩ => ?_
    rw [contractionDeriv, MvPolynomial.mkDerivation_X, contraction, smul_apply, ← Derivation.coeFn_coe,
      Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    change _ = _ • ∑ k ∈ _, (s + w + 1).choose k • ((w - k).factorial : ℚ) • MvPolynomial.pderiv _ (MvPolynomial.X _)
    dsimp only
    by_cases h : a' = a ∧ b' = b ∧ r + j = w
    · obtain ⟨rfl, rfl, rfl⟩ := h
      rw [Finset.sum_eq_single j (fun k _ hk => by
          rw [MvPolynomial.pderiv_X_of_ne (by simp [Ne.symm hk]), smul_zero, smul_zero])
        fun h => absurd (Finset.mem_range.mpr (by omega)) h, Nat.add_sub_cancel, MvPolynomial.pderiv_X_self,
        ite_eq_left (by omega), dl_self, dl_self, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_smul,
        ← MvPolynomial.C_eq_smul_one]
      congr 1
      ring
    · rw [Finset.sum_eq_zero fun k hk => ?_, smul_zero]
      · split_ifs with h1
        · have h2 : dl ℚ b b' * dl ℚ a' a = 0 := by
            by_cases ha : a' = a
            · rw [dl_ne fun hb => h ⟨ha, hb.symm, by omega⟩, zero_mul]
            · rw [dl_ne ha, mul_zero]
          rw [h2, mul_zero, map_zero]
        · exact map_zero _
      · rw [MvPolynomial.pderiv_X_of_ne, smul_zero, smul_zero]
        intro h1
        simp only [Prod.mk.injEq] at h1
        have := Finset.mem_range.mp hk
        exact h ⟨h1.1.2.1, h1.1.2.2, by omega⟩
  rw [h, smul_apply, ← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  rfl

variable {S : Submodule ℚ (MvPolynomial (MatLetter I) ℚ)} (hS : ∀ i m, ∀ f ∈ S, contractionDeriv i m f ∈ S)
include hS

/-- A space of polynomials that is stable under the derivations of all modes is stable under all partial derivatives. -/
private theorem pderiv_mem {f : MvPolynomial (MatLetter I) ℚ} (hf : f ∈ S) (p : MatLetter I) :
    MvPolynomial.pderiv p f ∈ S := by
  obtain ⟨⟨r, a, b⟩, j⟩ := p
  have h := mem_of_sum_choose_mem S.toAddSubgroup (w := r + j + 1) (z₀ := r + j + 1)
    (v := fun k => ((r + j - k).factorial : ℚ) • MvPolynomial.pderiv ((r + j - k, a, b), k) f) (fun z hz => by
      obtain ⟨s, rfl⟩ : ∃ s, z = s + (r + j) + 1 := ⟨z - (r + j) - 1, by omega⟩
      have h1 := hS (s, b, a) (s + (r + j) + 1) f hf
      rwa [contractionDeriv_eq_sum, Submodule.smul_mem_iff _ (mul_ne_zero (pow_ne_zero _ (by norm_num))
        (Nat.cast_ne_zero.mpr s.factorial_ne_zero))] at h1) j (by omega)
  rw [Nat.add_sub_cancel] at h
  exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.mpr r.factorial_ne_zero)).mp h

/-- If a space of polynomials is stable under the derivations of all modes, and if all its elements have the constant
term zero, then it is zero. -/
private theorem eq_zero_of_contractionDeriv (h0 : ∀ f ∈ S, MvPolynomial.constantCoeff f = 0)
    {f : MvPolynomial (MatLetter I) ℚ} (hf : f ∈ S) : f = 0 := by
  have h : ∀ (m : Multiset (MatLetter I)), ∀ f ∈ S, f.coeff (Multiset.toFinsupp m) = 0 := fun m => by
    induction m using Multiset.induction_on with
    | empty => exact h0
    | cons p m ih =>
      intro f hf
      have h1 := ih _ (pderiv_mem hS hf p)
      rw [MvPolynomial.coeff_pderiv] at h1
      rw [← Multiset.singleton_add, add_comm, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]
      exact (mul_eq_zero.mp h1).resolve_right (by positivity)
  refine MvPolynomial.ext _ _ fun n => ?_
  rw [← Finsupp.toMultiset_toFinsupp n]
  exact h _ f hf

end Nondegenerate

/-! ### Null vectors for a large charge -/

section LargeCharge

variable {V : Type*} [AddCommGroup V] [Module ℚ[X] V] [VertexAlgebra ℚ[X] V] {I : Type*} [DecidableEq I]
  {u : ℕ → I → I → V}

/-- The leading part of a null vector is zero. Here the null vectors belong to a functional `ε` with `ε(|0⟩) = 1` that
vanishes on the image of the creation modes. -/
private theorem symbol_eq_zero (h : HasLinearProducts (1 : ℚ[X]) (Polynomial.X ^ 2) u) {ε : V →ₗ[ℚ[X]] ℚ[X]}
    (h1 : ε (vac (𝕜 := ℚ[X])) = 1)
    (h2 : ∀ (p : MatLetter I) (x : V), ε (prod (𝕜 := ℚ[X]) (-1 - (p.2 : ℤ)) (matGen u p.1) x) = 0) {x : V}
    (hx : x ∈ rad ε) {n : ℕ} {f : MvPolynomial (MatLetter I) ℚ} (hf : (x, f) ∈ symbolPairs u n) : f = 0 := by
  -- the leading parts of all null vectors
  let S : Submodule ℚ (MvPolynomial (MatLetter I) ℚ) :=
    { carrier := {f | ∃ x ∈ rad ε, ∃ n, (x, f) ∈ symbolPairs u n}
      add_mem' := by
        rintro f g ⟨x, hx, n, hf⟩ ⟨y, hy, k, hg⟩
        have h3 := smul_mem_symbolPairs (Polynomial.natDegree_X_pow_le (R := ℚ) k) hf
        have h4 := smul_mem_symbolPairs (Polynomial.natDegree_X_pow_le (R := ℚ) n) hg
        rw [Polynomial.coeff_X_pow_self, one_smul] at h3 h4
        exact ⟨_, add_mem (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ hy), _,
          add_mem h3 (Nat.add_comm n k ▸ h4)⟩
      zero_mem' := ⟨0, zero_mem _, 0, zero_mem _⟩
      smul_mem' := by
        rintro q f ⟨x, hx, n, hf⟩
        have h3 := smul_mem_symbolPairs (Polynomial.natDegree_C q).le hf
        rw [Polynomial.coeff_C_zero] at h3
        exact ⟨_, Submodule.smul_mem _ _ hx, _, h3⟩ }
  refine eq_zero_of_contractionDeriv (S := S) ?_ ?_ ⟨x, hx, n, hf⟩
  · rintro i m f ⟨x, hx, n, hf⟩
    exact ⟨_, prod_mem_rad_left hx _ _, _, annihilation_mem_symbolPairs h i m hf⟩
  · rintro f ⟨x, hx, n, hf⟩
    rw [← coeff_of_mem_symbolPairs h1 h2 hf, apply_eq_zero_of_mem_rad hx, Polynomial.coeff_zero]

private theorem letterProd_ordered (m : MatMonomial I) :
    letterProd (ordered m) = MvPolynomial.monomial (Multiset.toFinsupp m) 1 := by
  have h : ∀ l : List (MatLetter I), letterProd l = MvPolynomial.monomial (Multiset.toFinsupp l) 1 := fun l => by
    induction l with
    | nil => rfl
    | cons p l ih =>
      rw [letterProd, List.map_cons, List.prod_cons, ← letterProd, ih, ← Multiset.cons_coe, ← Multiset.singleton_add,
        Multiset.toFinsupp_add, Multiset.toFinsupp_singleton, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
        one_mul]
  rw [h, coe_ordered]

variable [Fintype I] [Nontrivial I]

/-- **There are no null vectors for a large charge.** Over the polynomial ring `ℚ[X]` consider the algebra with the
parameters `ε₁ = 0`, `ε₃ = 1`, `c = X²`. Zero is its only null vector. -/
theorem MatW1Inf.eq_zero_of_mem_rad_polynomial {x : MatW1Inf I ℚ[X] 0 1 (Polynomial.X ^ 2)}
    (hx : x ∈ rad (vacExp I 0 1 (Polynomial.X ^ 2))) : x = 0 := by
  by_contra hne
  have h0 : x.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h => hne (MatW1Inf.ext h)
  -- a word of maximal degree in `x`, and the leading part of `x` in this degree
  obtain ⟨m₀, hm₀, hmax⟩ := x.coeff.support.exists_max_image (fun m => (x.coeff m).natDegree + (ordered m).length) h0
  set n := (x.coeff m₀).natDegree + (ordered m₀).length with hn
  have hf : (x, ∑ m ∈ x.coeff.support, (x.coeff m).coeff (n - (ordered m).length) • letterProd (ordered m)) ∈
      symbolPairs (gen 0 1 (Polynomial.X ^ 2 : ℚ[X])) n := by
    have h1 := sum_mem (S := symbolPairs (gen (I := I) 0 1 (Polynomial.X ^ 2 : ℚ[X])) n) (t := x.coeff.support)
      fun m hm => word_mem_symbolPairs (hmax m hm)
    rw [← prod_mk_sum] at h1
    refine (congrArg (fun y => (y, _) ∈ symbolPairs _ n) ?_).mp h1
    conv_rhs => rw [eq_sum_basis x]
    exact Finset.sum_congr rfl fun m _ => by rw [basis_eq_modeWord]
  have h1 := congrArg (MvPolynomial.lcoeff ℚ (Multiset.toFinsupp m₀))
    (symbol_eq_zero (gen_hasLinearProducts I 1 (Polynomial.X ^ 2)) vacExp_vac (fun p x => vacExp_gen _ _ _ _ _) hx hf)
  -- the coefficient of the word is the leading coefficient of a polynomial different from zero
  rw [map_zero, map_sum, Finset.sum_eq_single m₀ (fun m _ hm => ?_) fun h => absurd hm₀ h, map_smul, letterProd_ordered,
    MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial, ite_eq_left rfl, smul_eq_mul, mul_one, hn,
    Nat.add_sub_cancel, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_eq_zero] at h1
  · exact (Finsupp.mem_support_iff.mp hm₀) h1
  · rw [map_smul, letterProd_ordered, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial,
      ite_eq_right fun h => hm (Multiset.toFinsupp.injective h), smul_zero]

end LargeCharge

end RectangularW
