module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import VertexAlgebraTools.IndexCalculus.Algorithm

import Mathlib.Tactic.Ring

/-!
# The calculus for operator products: values of polynomials, signs and deltas

The labels of the calculus (`VertexAlgebraTools.IndexCalculus.Algorithm`) stand for matrix indices. A choice `φ` of
values for all labels gives values to the polynomials (`ev`), to the signs (`signValue`) and to the products of
Kronecker deltas (`dlt`). This file proves that the operations of the algorithm on polynomials and signs have the
expected effect on these values.

A sign is described by a list of pairs of labels, and `signValue` gives the value of such a sign. This function is not
the sign `(-1)^p` of a parity `p`.
-/

@[expose] public section

namespace VertexAlgebraTools.IndexCalculus

/-! ### Polynomials -/

section Poly

variable {K : Type*} [CommRing K]

/-- The value of the monomial with the exponents `l`, where the variables from the number `i` on have the values
`val`. -/
def mon (val : ℕ → K) : ℕ → List ℕ → K
  | _, [] => 1
  | i, a :: l => val i ^ a * mon val (i + 1) l

/-- The value of a polynomial for given values of the variables. -/
def ev (val : ℕ → K) (p : Poly) : K := (p.map fun x => (x.1 : K) * mon val 0 x.2).sum

variable (val : ℕ → K)

/-- The empty list has the value zero. -/
@[simp] theorem ev_nil : ev val [] = 0 := rfl

/-- The value of a polynomial is the sum of the values of its monomials. -/
theorem ev_cons (x : ℤ × List ℕ) (p : Poly) : ev val (x :: p) = (x.1 : K) * mon val 0 x.2 + ev val p := by
  simp [ev]

/-- The value of `Poly.insert` is the sum of the two values. -/
private theorem ev_insert (c : ℤ) (e : List ℕ) (p : Poly) :
    ev val (Poly.insert c e p) = (c : K) * mon val 0 e + ev val p := by
  induction p with
  | nil =>
    unfold Poly.insert
    split_ifs with h
    · simp [h]
    · simp [ev_cons]
  | cons x p ih =>
    obtain ⟨c', e'⟩ := x
    unfold Poly.insert
    split_ifs with h1 h2 h3 h4
    · subst h1
      have h : (c : K) + c' = 0 := by exact_mod_cast congrArg (Int.cast : ℤ → K) h2
      rw [ev_cons, ← add_assoc, ← add_mul, h, zero_mul, zero_add]
    · subst h1
      rw [ev_cons, ev_cons]; push_cast; ring
    · simp [h4]
    · rw [ev_cons]
    · rw [ev_cons, ih, ev_cons]; ring

/-- The value of a sum. -/
theorem ev_add (p q : Poly) : ev val (Poly.add p q) = ev val p + ev val q := by
  induction p with
  | nil => simp [Poly.add]
  | cons x p ih =>
    rw [ev_cons, add_assoc, ← ih]
    exact ev_insert val _ _ _

/-- The value of a product of monomials. -/
private theorem mon_addExp : ∀ (i : ℕ) (l m : List ℕ), mon val i (addExp l m) = mon val i l * mon val i m
  | i, [], m => by simp [addExp, mon]
  | i, a :: l, [] => by simp [addExp, mon]
  | i, a :: l, b :: m => by
    simp only [addExp, mon]
    rw [mon_addExp (i + 1) l m, pow_add]; ring

/-- The value of the product of a monomial and a polynomial. -/
private theorem ev_mul1 (c : ℤ) (e : List ℕ) (q : Poly) :
    ev val (Poly.mul1 c e q) = (c : K) * mon val 0 e * ev val q := by
  induction q with
  | nil => simp [Poly.mul1]
  | cons x q ih =>
    have h : ev val (Poly.mul1 c e (x :: q)) = ((c * x.1 : ℤ) : K) * mon val 0 (addExp e x.2) +
        ev val (Poly.mul1 c e q) := ev_insert val _ _ _
    rw [h, ih, ev_cons, mon_addExp]; push_cast; ring

/-- The value of a product. -/
theorem ev_mul (p q : Poly) : ev val (Poly.mul p q) = ev val p * ev val q := by
  induction p with
  | nil => simp [Poly.mul]
  | cons x p ih =>
    have h : ev val (Poly.mul (x :: p) q) = ev val (Poly.mul1 x.1 x.2 q) + ev val (Poly.mul p q) := ev_add val _ _
    rw [h, ih, ev_mul1, ev_cons]; ring

/-- The value of a multiple. -/
theorem ev_smul (c : ℤ) (q : Poly) : ev val (Poly.smul c q) = (c : K) * ev val q := by
  unfold Poly.smul
  split_ifs with h
  · simp [h]
  · rw [ev_mul1]; simp [mon]

end Poly

/-! ### Labels, signs, deltas -/

/-- The possible values of a label: no index, the odd unit, or an index `i ∈ 𝕀`. -/
inductive Ix (𝕀 : Type*)
  | none
  | unit
  | idx (i : 𝕀)
  deriving DecidableEq

section Sign

variable {𝕀 : Type*} (pa : 𝕀 → Bool)

/-- The parity of the value of a label, where `pa` gives the parities of the indices (`true` means odd). -/
def Ix.par : Ix 𝕀 → Bool
  | .none => false
  | .unit => true
  | .idx i => pa i

variable (K : Type*) [CommRing K]

/-- The sign `(-1)^{|a||b|}` for a pair of labels. -/
def sg1 (φ : ℕ → Ix 𝕀) (x : ℕ × ℕ) : K := if (φ x.1).par pa && (φ x.2).par pa then -1 else 1

/-- The product of the signs of a list of pairs. -/
def signValue (φ : ℕ → Ix 𝕀) (L : List (ℕ × ℕ)) : K := (L.map (sg1 pa K φ)).prod

variable {K} {pa}

/-- The empty list has the sign `1`. -/
@[simp] theorem sgn_nil (φ : ℕ → Ix 𝕀) : signValue pa K φ [] = 1 := rfl

/-- The sign of a longer list. -/
@[simp] theorem sgn_cons (φ : ℕ → Ix 𝕀) (x : ℕ × ℕ) (L : List (ℕ × ℕ)) :
    signValue pa K φ (x :: L) = sg1 pa K φ x * signValue pa K φ L := by
  simp [signValue]

/-- The sign of two lists is the product of the signs. -/
theorem sgn_append (φ : ℕ → Ix 𝕀) (L M : List (ℕ × ℕ)) : signValue pa K φ (L ++ M) = signValue pa K φ L *
    signValue pa K φ M := by
  simp [signValue]

/-- The effect of a substitution of labels on a sign. -/
theorem sgn_subL (φ : ℕ → Ix 𝕀) (f : ℕ → ℕ) (L : List (ℕ × ℕ)) :
    signValue pa K φ (subL f L) = signValue pa K (φ ∘ f) L := by
  simp only [signValue, subL, List.map_map]; rfl

/-- The square of a sign is `1`. -/
private theorem sg1_mul_self (φ : ℕ → Ix 𝕀) (x : ℕ × ℕ) : sg1 pa K φ x * sg1 pa K φ x = 1 := by
  unfold sg1; split_ifs <;> simp

/-- `sgIns` multiplies the sign by the sign of the inserted pair. -/
private theorem sgn_sgIns (φ : ℕ → Ix 𝕀) (x : ℕ × ℕ) (L : List (ℕ × ℕ)) :
    signValue pa K φ (sgIns x L) = sg1 pa K φ x * signValue pa K φ L := by
  induction L with
  | nil => simp [sgIns]
  | cons y L ih =>
    unfold sgIns
    split_ifs with h1 h2
    · rw [h1, sgn_cons, ← mul_assoc, sg1_mul_self, one_mul]
    · rw [sgn_cons]
    · rw [sgn_cons, ih, sgn_cons]; ring

/-- `sgPair` does not change the sign. -/
private theorem sg1_sgPair {φ : ℕ → Ix 𝕀} (h1 : φ 1 = .unit) (x : ℕ × ℕ) : sg1 pa K φ (sgPair x) = sg1 pa K φ x := by
  unfold sgPair
  split_ifs with a b c
  · unfold sg1; rw [a, h1]; simp [Ix.par]
  · unfold sg1; rw [b, h1]; simp [Ix.par]
  · rfl
  · unfold sg1; rw [Bool.and_comm]

/-- The normal form of a sign has the same value. -/
theorem sgn_sgNorm {φ : ℕ → Ix 𝕀} (h0 : φ 0 = .none) (h1 : φ 1 = .unit) (L : List (ℕ × ℕ)) :
    signValue pa K φ (sgNorm L) = signValue pa K φ L := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have e : sgNorm (x :: L) = if x.1 = 0 ∨ x.2 = 0 then sgNorm L else sgIns (sgPair x) (sgNorm L) := rfl
    rw [e, sgn_cons]
    split_ifs with h
    · have : sg1 pa K φ x = 1 := by
        unfold sg1
        rcases h with h | h <;> rw [h, h0] <;> simp [Ix.par]
      rw [this, one_mul, ih]
    · rw [sgn_sgIns, sg1_sgPair h1, ih]

variable (K) in
/-- The product of the Kronecker deltas of a list of pairs. -/
def dlt [DecidableEq 𝕀] (φ : ℕ → Ix 𝕀) (L : List (ℕ × ℕ)) : K :=
  (L.map fun x => if φ x.1 = φ x.2 then (1 : K) else 0).prod

variable [DecidableEq 𝕀]

/-- The empty product is `1`. -/
@[simp] theorem dlt_nil (φ : ℕ → Ix 𝕀) : dlt K φ [] = 1 := rfl

/-- The product of the deltas of a longer list. -/
@[simp] theorem dlt_cons (φ : ℕ → Ix 𝕀) (x : ℕ × ℕ) (L : List (ℕ × ℕ)) :
    dlt K φ (x :: L) = (if φ x.1 = φ x.2 then (1 : K) else 0) * dlt K φ L := by simp [dlt]

/-- The product of the deltas of two lists. -/
theorem dlt_append (φ : ℕ → Ix 𝕀) (L M : List (ℕ × ℕ)) : dlt K φ (L ++ M) = dlt K φ L * dlt K φ M := by simp [dlt]

/-- The effect of a substitution of labels on a product of deltas. -/
theorem dlt_subL (φ : ℕ → Ix 𝕀) (f : ℕ → ℕ) (L : List (ℕ × ℕ)) : dlt K φ (subL f L) = dlt K (φ ∘ f) L := by
  simp only [dlt, subL, List.map_map]; rfl

/-- The sum of the parities of a list of labels. -/
def parOf (φ : ℕ → Ix 𝕀) (A : List ℕ) : Bool := A.foldr (fun a b => xor ((φ a).par pa) b) false

omit [DecidableEq 𝕀] in
/-- `sgMul A B` is the sign for the exchange of two objects with the parities `A` and `B`. -/
theorem sgn_sgMul (φ : ℕ → Ix 𝕀) (A B : List ℕ) :
    signValue pa K φ (sgMul A B) = if parOf (pa := pa) φ A && parOf (pa := pa) φ B then -1 else 1 := by
  have h1 : ∀ (a : ℕ) (B : List ℕ), signValue pa K φ (B.map fun b => (a, b)) =
      if (φ a).par pa && parOf (pa := pa) φ B then -1 else 1 := by
    intro a B
    induction B with
    | nil => simp [parOf]
    | cons b B ih =>
      rw [List.map_cons, sgn_cons, ih]
      have : parOf (pa := pa) φ (b :: B) = xor ((φ b).par pa) (parOf (pa := pa) φ B) := rfl
      rw [this]; unfold sg1
      cases (φ a).par pa <;> cases (φ b).par pa <;> cases parOf (pa := pa) φ B <;> simp
  induction A with
  | nil => simp [sgMul, parOf]
  | cons a A ih =>
    have e : sgMul (a :: A) B = (B.map fun b => (a, b)) ++ sgMul A B := by simp [sgMul]
    have e2 : parOf (pa := pa) φ (a :: A) = xor ((φ a).par pa) (parOf (pa := pa) φ A) := rfl
    rw [e, sgn_append, h1, ih, e2]
    cases (φ a).par pa <;> cases parOf (pa := pa) φ A <;> cases parOf (pa := pa) φ B <;> simp

/-! ### Values depend only on the labels that occur -/

omit [DecidableEq 𝕀] in
/-- The sign depends only on the values of the labels that occur in it. -/
theorem sgn_congr {φ ψ : ℕ → Ix 𝕀} {L : List (ℕ × ℕ)} (h : ∀ x ∈ L, φ x.1 = ψ x.1 ∧ φ x.2 = ψ x.2) :
    signValue pa K φ L = signValue pa K ψ L := by
  unfold signValue
  congr 1
  refine List.map_congr_left fun x hx => ?_
  unfold sg1; rw [(h x hx).1, (h x hx).2]

/-- The product of the deltas depends only on the values of the labels that occur in it. -/
theorem dlt_congr {φ ψ : ℕ → Ix 𝕀} {L : List (ℕ × ℕ)} (h : ∀ x ∈ L, φ x.1 = ψ x.1 ∧ φ x.2 = ψ x.2) :
    dlt K φ L = dlt K ψ L := by
  unfold dlt
  congr 1
  refine List.map_congr_left fun x hx => ?_
  rw [(h x hx).1, (h x hx).2]

end Sign

end VertexAlgebraTools.IndexCalculus
