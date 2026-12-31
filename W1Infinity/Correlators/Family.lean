module

public import VertexAlgebraTools.Correlators.Hafnians
public import VertexAlgebraTools.Algebra.UnipotentPowers

import VertexAlgebraTools.Algebra.SumsAndBinomials

/-!
# Powers of the Miura operator of one boson

The vacuum expectation value of `n` Miura operators `p j(xᵢ) - q ∂ᵢ` of one boson `j` of level `-1/p` is the operator

`D = ∑ ∏_{(i,j)} (-p)/(xᵢ - xⱼ)² ∏ₖ (-q ∂ₖ)`,

summed over the sets of disjoint pairs `(i,j)`, with `k` running over the unpaired points. A family `G` of functions
indexed by `s ∈ ℕⁿ` stands for the pseudo-differential operator `∑ₛ Gₛ ∏ᵢ (-q ∂ᵢ)^{λ - sᵢ}`. Composition with
`D` on the left acts on the families by `wickOp`. This action is unipotent, so that `D^λ` makes sense for every
`λ` in a `ℚ`-algebra (`VertexAlgebraTools.Algebra.UnipotentPowers`): its coefficients are `wickPow λ`, polynomials in
`λ`.

Apart from `wickPow`, everything is defined over an arbitrary commutative ring with additive maps `∂ᵢ` and elements
`c i j`, which stand for the partial derivatives and for `1/(xᵢ - xⱼ)²`. No division by `q` is needed.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools

variable {A : Type*} [CommRing A] {n : ℕ}

/-! ### The operator -/

/-- **Composition with the Miura operator of one boson**: the sum over all sets of paired points of the
hafnian of `-p/(xᵢ - xⱼ)²` over the paired points times the derivatives `-q ∂ₖ` at the others. -/
def wickOp (der : Fin n → A →+ A) (c : Fin n → Fin n → A) (p q : A) :
    ((Fin n → ℕ) → A) →+ ((Fin n → ℕ) → A) where
  toFun G s := ∑ χ : Fin n → Bool, haf (fun i j => -p * c i j) χ * firstOrderSteps der q χ (List.finRange n) G s
  map_zero' := by
    funext s
    refine Finset.sum_eq_zero fun χ _ => ?_
    rw [map_zero, Pi.zero_apply, mul_zero]
  map_add' G H := by
    funext s
    simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem wickOp_apply (der : Fin n → A →+ A) (c : Fin n → Fin n → A) (p q : A) (G : (Fin n → ℕ) → A)
    (s : Fin n → ℕ) : wickOp der c p q G s =
      ∑ χ : Fin n → Bool, haf (fun i j => -p * c i j) χ * firstOrderSteps der q χ (List.finRange n) G s := rfl

/-! ### Unipotence -/

/-- The hafnian over the empty set of points is one. -/
theorem haf_false {n : ℕ} (c : Fin n → Fin n → A) : haf c (fun _ => false) = 1 := haf_of_false c fun _ => rfl

/-- The operator `wickOp - 1` raises the lowest total index. -/
theorem _root_.VertexAlgebraTools.VanishBelow.wickOp_sub {m : ℕ} {G : (Fin n → ℕ) → A} (hG : VanishBelow m G)
    (der : Fin n → A →+ A) (c : Fin n → Fin n → A) (p q : A) :
    VanishBelow (m + 1) (wickOp der c p q G - G) := fun s hs => by
  rw [Pi.sub_apply, wickOp_apply, Finset.sum_eq_single (fun _ => false), haf_false, one_mul,
    hG.firstOrderSteps_false der q hs, sub_self]
  · intro χ _ hχ
    obtain ⟨i, hi⟩ : ∃ i, χ i = true := by
      by_contra hne
      push Not at hne
      exact hχ (funext fun i => Bool.eq_false_iff.mpr (hne i))
    rw [hG.firstOrderSteps_of_true der q hi _ (List.mem_finRange i) s hs, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Powers -/

/-- The family of the operator `1`. -/
def unitFam : (Fin n → ℕ) → A := fun s => if s = 0 then 1 else 0

/-- The `k`-th power of `wickOp - 1`, applied to the unit family. -/
def nilPow (der : Fin n → A →+ A) (c : Fin n → Fin n → A) (p q : A) : ℕ → (Fin n → ℕ) → A
  | 0 => unitFam
  | k + 1 => wickOp der c p q (nilPow der c p q k) - nilPow der c p q k

/-- The `N`-fold composition of the Miura operator of one boson. -/
def wickIter (der : Fin n → A →+ A) (c : Fin n → Fin n → A) (p q : A) : ℕ → (Fin n → ℕ) → A
  | 0 => unitFam
  | N + 1 => wickOp der c p q (wickIter der c p q N)

/-- The families `wickIter` and `nilPow` are given by the powers of the operators `D = wickOp` and `D - 1`. -/
private theorem iter_eq_pow {D : AddMonoid.End ((Fin n → ℕ) → A)} {der : Fin n → A →+ A} {c : Fin n → Fin n → A}
    {p q : A} (h : ∀ G, wickOp der c p q G = D G) (N : ℕ) :
    wickIter der c p q N = (D ^ N) unitFam ∧ nilPow der c p q N = ((D - 1) ^ N) unitFam := by
  induction N with
  | zero => exact ⟨rfl, rfl⟩
  | succ N ih => rw [wickIter, nilPow, ih.1, ih.2, h, h, pow_succ', pow_succ']; exact ⟨rfl, rfl⟩

/-- The binomial expansion of the `N`-fold composition. -/
theorem wickIter_eq (der : Fin n → A →+ A) (c : Fin n → Fin n → A) (p q : A) (N : ℕ) :
    wickIter der c p q N = ∑ k ∈ Finset.range (N + 1), (N.choose k) • nilPow der c p q k := by
  let D : AddMonoid.End ((Fin n → ℕ) → A) := wickOp der c p q
  have h := iter_eq_pow (D := D) (der := der) (c := c) (p := p) (q := q) fun _ => rfl
  rw [(h N).1, pow_apply_eq_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [(h k).2]

/-- **The `λ`-th power of the Miura operator of one boson**, for every element `λ` of the base ring: the
binomial series of `(1 + (wickOp - 1))^λ`, which is a finite sum for each coefficient. -/
def wickPow {R : Type*} [CommRing R] [Algebra ℚ R] (f : R →+* A) (der : Fin n → A →+ A)
    (c : Fin n → Fin n → A) (p q : A) (lam : R) (s : Fin n → ℕ) : A :=
  ∑ k ∈ Finset.range (∑ i, s i + 1), f (genChoose lam k) * nilPow der c p q k s

/-- `wickPow` is the power of the unipotent operator `wickOp`, applied to the family of the operator `1`. -/
theorem wickPow_eq_unipotentPow {R : Type*} [CommRing R] [Algebra ℚ R] (f : R →+* A) (der : Fin n → A →+ A)
    (c : Fin n → Fin n → A) (p q : A) (lam : R) :
    wickPow f der c p q lam = unipotentPow f (wickOp der c p q) lam unitFam := by
  funext s
  simp only [wickPow, (iter_eq_pow (D := wickOp der c p q) (fun _ => rfl) _).2]
  rfl

/-- For natural numbers the power is the iterated composition. -/
theorem wickPow_natCast {R : Type*} [CommRing R] [Algebra ℚ R] (f : R →+* A) (der : Fin n → A →+ A)
    (c : Fin n → Fin n → A) (p q : A) (N : ℕ) :
    wickPow f der c p q (N : R) = wickIter der c p q N := by
  rw [wickPow_eq_unipotentPow, (iter_eq_pow (D := wickOp der c p q) (fun _ => rfl) N).1]
  exact unipotentPow_natCast f (fun _ _ h => VanishBelow.wickOp_sub h der c p q) N unitFam

/-! ### Functoriality -/

section Map

variable {B : Type*} [CommRing B] (f : A →+* B) {der : Fin n → A →+ A} {der' : Fin n → B →+ B}
  (hder : ∀ i a, f (der i a) = der' i (f a))

include hder in
theorem map_wickOp (c : Fin n → Fin n → A) (p q : A) (G : (Fin n → ℕ) → A) (s : Fin n → ℕ) :
    f (wickOp der c p q G s) =
      wickOp der' (fun i j => f (c i j)) (f p) (f q) (fun s => f (G s)) s := by
  rw [wickOp_apply, wickOp_apply, map_sum]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [map_mul, map_haf, map_firstOrderSteps f hder]
  simp only [map_mul, map_neg]

include hder in
/-- The powers of `wickOp - 1` are compatible with ring homomorphisms. -/
theorem map_nilPow (c : Fin n → Fin n → A) (p q : A) (k : ℕ) (s : Fin n → ℕ) :
    f (nilPow der c p q k s) = nilPow der' (fun i j => f (c i j)) (f p) (f q) k s := by
  induction k generalizing s with
  | zero => exact (apply_ite f _ _ _).trans (by rw [map_one, map_zero]; rfl)
  | succ k ih => rw [nilPow, nilPow, Pi.sub_apply, Pi.sub_apply, map_sub, map_wickOp f hder, funext ih, ih]

include hder in
/-- The powers are compatible with ring homomorphisms. -/
theorem map_wickPow {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (g : R →+* S)
    (a : R →+* A) (b : S →+* B) (hab : ∀ r, f (a r) = b (g r)) (c : Fin n → Fin n → A) (p q : A)
    (lam : R) (s : Fin n → ℕ) : f (wickPow a der c p q lam s) =
      wickPow b der' (fun i j => f (c i j)) (f p) (f q) (g lam) s := by
  unfold wickPow
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_nilPow f hder, hab, map_genChoose]

end Map

end W1Infinity
