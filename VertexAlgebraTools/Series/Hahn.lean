module

public import VertexAlgebraTools.Series.PolynomialExpansion

import Mathlib.Tactic.Ring

/-!
# Iterated Laurent series as Hahn series

An iterated Laurent series in the region `|x₀| < |x₁| < ⋯` is a Hahn series for the lexicographic order on `ℤⁿ`, in
which the exponent of `x₀` is compared first (`Ser.toHahn`). The map is injective and commutes with multiplication by
polynomials in the coordinates (`Ser.toHahn_poly_mul`).

*Source.* For coefficients in a field the iterated Laurent series are the series with well-ordered support: G. Xin, *The
Ring of Malcev-Neumann Series and the Residue Theorem*, arXiv:math/0405133, Proposition 2-1.2. For a commutative ring of
coefficients see Proposition 3-1.14 there. Here only the injective map is constructed.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

namespace Ser

universe u

variable {R : Type u} [CommRing R]

/-! ### Coefficients -/

theorem coeff_zero : ∀ {n : ℕ} (e : Fin n → ℤ), coeff (0 : Ser R n) e = 0
  | 0, _ => rfl
  | n + 1, e => (congrArg (fun g : Ser R n => coeff g (Fin.tail e)) (head_zero (e 0))).trans
      (coeff_zero (Fin.tail e))

theorem coeff_add : ∀ {n : ℕ} (f g : Ser R n) (e : Fin n → ℤ), coeff (f + g) e = coeff f e + coeff g e
  | 0, _, _, _ => rfl
  | n + 1, f, g, e => by
    change coeff (head (f + g) (e 0)) _ = _
    rw [head_add, coeff_add]
    rfl

theorem coeff_const_mul : ∀ {n : ℕ} (r : R) (f : Ser R n) (e : Fin n → ℤ),
    coeff (const R n r * f) e = r * coeff f e
  | 0, _, _, _ => rfl
  | n + 1, r, f, e => by
    change coeff (head (const R (n + 1) r * f) (e 0)) _ = _
    rw [const_succ, head_lift_mul, coeff_const_mul]
    rfl

theorem coeff_one : ∀ {n : ℕ} (e : Fin n → ℤ), coeff (1 : Ser R n) e = if e = 0 then 1 else 0
  | 0, e => (ite_eq_left (Subsingleton.elim e 0)).symm
  | n + 1, e => by
    change coeff (head (1 : Ser R (n + 1)) (e 0)) (Fin.tail e) = _
    rw [← map_one (lift n), head_lift]
    by_cases h : e 0 = 0
    · rw [ite_eq_left h, coeff_one]
      have h1 : Fin.tail e = 0 ↔ e = 0 := by
        constructor
        · intro h1
          funext i
          induction i using Fin.cases with
          | zero => exact h
          | succ i => exact congrFun h1 i
        · rintro rfl; rfl
      simp only [h1]
    · rw [ite_eq_right h, coeff_zero, ite_eq_right fun h1 => h (congrFun h1 0)]

theorem head_x_zero_mul {n : ℕ} (f : Ser R (n + 1)) (e : ℤ) : head (x 0 * f) e = head f (e - 1) := by
  unfold head
  have h := HahnSeries.coeff_single_mul_add (R := Ser R n) (r := 1) (x := out n f) (a := e - 1) (b := 1)
  rw [sub_add_cancel, one_mul] at h
  rw [map_mul, x_zero, RingEquiv.apply_symm_apply]
  exact h

/-- Multiplication by a coordinate shifts the exponent. -/
theorem coeff_x_mul : ∀ {n : ℕ} (i : Fin n) (f : Ser R n) (e : Fin n → ℤ),
    coeff (x i * f) e = coeff f (e - Pi.single i 1)
  | 0, i, _, _ => i.elim0
  | n + 1, i, f, e => by
    change coeff (head (x i * f) (e 0)) (Fin.tail e) = coeff (head f _) (Fin.tail (e - Pi.single i 1))
    induction i using Fin.cases with
    | zero =>
      rw [head_x_zero_mul, Pi.sub_apply, Pi.single_eq_same]
      congr 1
      funext j
      change e j.succ = e j.succ - Pi.single (M := fun _ => ℤ) (0 : Fin (n + 1)) 1 j.succ
      rw [Pi.single_eq_of_ne (Fin.succ_ne_zero j), sub_zero]
    | succ i =>
      rw [x_succ, head_lift_mul, coeff_x_mul, Pi.sub_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm,
        sub_zero]
      congr 1
      funext j
      change e j.succ - Pi.single (M := fun _ => ℤ) i 1 j =
        e j.succ - Pi.single (M := fun _ => ℤ) i.succ 1 j.succ
      congr 1
      by_cases h : j = i
      · subst h; rw [Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun h' => h (Fin.succ_injective _ h')]

/-! ### Supports -/

private theorem wf_step {m : ℕ} (S : Set (Lex (Fin (m + 1) → ℤ))) (N : ℤ) (h0 : ∀ e ∈ S, N ≤ ofLex e 0)
    (h : ∀ a : ℤ, {e : Lex (Fin m → ℤ) | toLex (Fin.cons a (ofLex e) : Fin (m + 1) → ℤ) ∈ S}.IsWF) :
    S.IsWF := by
  have key := Set.WellFoundedOn.prod_lex_of_wellFoundedOn_fiber (s := S)
    (f := fun e : Lex (Fin (m + 1) → ℤ) => ofLex e 0)
    (g := fun e : Lex (Fin (m + 1) → ℤ) => (toLex (Fin.tail (ofLex e)) : Lex (Fin m → ℤ)))
    (rα := (· < ·)) (rβ := (· < ·)) ?_ ?_
  · refine Set.WellFoundedOn.mono' (fun a _ b _ hab => ?_) key
    obtain ⟨i, hi, hlt⟩ := hab
    change Prod.Lex _ _ _ _
    rw [Prod.lex_def]
    induction i using Fin.cases with
    | zero => exact Or.inl hlt
    | succ i =>
      exact Or.inr ⟨hi 0 (Fin.succ_pos i), i, fun j hj => hi j.succ (Fin.succ_lt_succ_iff.mpr hj), hlt⟩
  · have hb : BddBelow ((fun e : Lex (Fin (m + 1) → ℤ) => ofLex e 0) '' S) :=
      ⟨N, by rintro _ ⟨e, he, rfl⟩; exact h0 e he⟩
    exact Set.wellFoundedOn_image.mp hb.wellFoundedOn_lt
  · intro a
    have hmaps : ∀ e ∈ S ∩ (fun e : Lex (Fin (m + 1) → ℤ) => ofLex e 0) ⁻¹' {a},
        (toLex (Fin.tail (ofLex e)) : Lex (Fin m → ℤ)) ∈
          {e : Lex (Fin m → ℤ) | toLex (Fin.cons a (ofLex e) : Fin (m + 1) → ℤ) ∈ S} := by
      rintro e ⟨he, hea⟩
      have h1 : (Fin.cons a (Fin.tail (ofLex e)) : Fin (m + 1) → ℤ) = ofLex e := by
        rw [← (hea : ofLex e 0 = a), Fin.cons_self_tail]
      change toLex (Fin.cons a (Fin.tail (ofLex e)) : Fin (m + 1) → ℤ) ∈ S
      rw [h1]; exact he
    exact Set.wellFoundedOn_image.mp (Set.WellFoundedOn.subset (h a) (by
      rintro _ ⟨e, he, rfl⟩; exact hmaps e he))

theorem support_isWF : ∀ {n : ℕ} (f : Ser R n), {e : Lex (Fin n → ℤ) | coeff f (ofLex e) ≠ 0}.IsWF
  | 0, _ => (Set.toFinite _).isWF
  | n + 1, f => by
    obtain ⟨N, hN⟩ : ∃ N : ℤ, ∀ e < N, head f e = 0 :=
      ⟨(out n f).order, fun e he => HahnSeries.coeff_eq_zero_of_lt_order he⟩
    refine wf_step _ N (fun e he => ?_) fun a => support_isWF (head f a)
    by_contra hlt
    refine he ?_
    change coeff (head f (ofLex e 0)) _ = 0
    rw [hN _ (not_le.mp hlt)]
    exact coeff_zero _

/-! ### The comparison -/

variable {n : ℕ}

/-- The Hahn series with the same coefficients. -/
def toHahn : Ser R n →+ HahnSeries (Lex (Fin n → ℤ)) R where
  toFun f :=
    { coeff := fun e => coeff f (ofLex e)
      isPWO_support' := Set.isPWO_iff_isWF.mpr (support_isWF f) }
  map_zero' := HahnSeries.ext (funext fun e => coeff_zero (ofLex e))
  map_add' f g := HahnSeries.ext (funext fun e => coeff_add f g (ofLex e))

theorem toHahn_coeff (f : Ser R n) (e : Lex (Fin n → ℤ)) : (toHahn f).coeff e = coeff f (ofLex e) := rfl

/-- A Hahn series determines every coefficient of the iterated Laurent series. -/
theorem toHahn_injective : Function.Injective (toHahn (R := R) (n := n)) := fun _ _ h =>
  ext_coeff fun e => congrArg (fun H => H.coeff (toLex e)) h

/-- The coordinate `xᵢ` as a Hahn series. -/
def hahnVar (R : Type u) [CommRing R] (i : Fin n) : HahnSeries (Lex (Fin n → ℤ)) R :=
  HahnSeries.single (toLex (Pi.single i 1)) 1

theorem toHahn_x_mul (i : Fin n) (f : Ser R n) : toHahn (x i * f) = hahnVar R i * toHahn f := by
  refine HahnSeries.ext (funext fun e => ?_)
  rw [toHahn_coeff, coeff_x_mul]
  have h := HahnSeries.coeff_single_mul_add (R := R) (r := 1) (x := toHahn f)
    (a := e - toLex (Pi.single i 1)) (b := toLex (Pi.single i 1))
  rw [sub_add_cancel, one_mul] at h
  exact h.symm

theorem toHahn_const_mul (r : R) (f : Ser R n) : toHahn (const R n r * f) = HahnSeries.C r * toHahn f := by
  refine HahnSeries.ext (funext fun e => ?_)
  rw [toHahn_coeff, coeff_const_mul, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]
  rfl

theorem toHahn_one : toHahn (1 : Ser R n) = 1 := by
  refine HahnSeries.ext (funext fun e => ?_)
  rw [toHahn_coeff, coeff_one, HahnSeries.coeff_one]
  have h : ofLex e = 0 ↔ e = 0 := Iff.rfl
  by_cases h0 : e = 0
  · rw [ite_eq_left (h.mpr h0), ite_eq_left h0]
  · rw [ite_eq_right fun h' => h0 (h.mp h'), ite_eq_right h0]

/-- Polynomials as Hahn series. -/
def hahnPoly (R : Type u) [CommRing R] (n : ℕ) : MvPolynomial (Fin n) R →+* HahnSeries (Lex (Fin n → ℤ)) R :=
  MvPolynomial.eval₂Hom HahnSeries.C (hahnVar R)

/-- The map `toHahn` commutes with the multiplication by a polynomial `p` in the coordinates. On the left side `p` is
regarded as an iterated Laurent series (`polyExpand`), and on the right side as a Hahn series (`hahnPoly`). -/
theorem toHahn_poly_mul (p : MvPolynomial (Fin n) R) (f : Ser R n) :
    toHahn (polyExpand R n p * f) = hahnPoly R n p * toHahn f := by
  induction p using MvPolynomial.induction_on generalizing f with
  | C r =>
    rw [polyExpand_C, toHahn_const_mul]
    congr 1
    exact (MvPolynomial.eval₂Hom_C _ _ r).symm
  | add p q hp hq => rw [map_add, add_mul, map_add, hp, hq, map_add, add_mul]
  | mul_X p i hp =>
    rw [map_mul (polyExpand R n), polyExpand_X, mul_assoc, hp, toHahn_x_mul, map_mul (hahnPoly R n), mul_assoc]
    congr 2
    exact (MvPolynomial.eval₂Hom_X' _ _ i).symm

end Ser

end VertexAlgebraTools
