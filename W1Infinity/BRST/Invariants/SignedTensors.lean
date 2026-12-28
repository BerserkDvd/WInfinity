module

public import W1Infinity.Foundation.VertexAlgebra
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Matrix.Mul
public import Mathlib.GroupTheory.Perm.Sign

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Products of supercommuting operators over multi-indices

Let `I` be a finite set of indices with parities `p`, and let `V` be the superspace with the basis vectors `e_a`,
`a ∈ I`. The tensors with `r` indices have a basis that is labelled by the multi-indices `a = (a_0, …, a_{r-1})`. This
file describes the action of `𝔤𝔩(V)` and of the permutations of the tensor factors. To avoid explicit signs, a basis
tensor is represented by the product

    `o_{r-1}(a_{r-1}) ⋯ o_1(a_1) o_0(a_0)`

of operators `o_i(a)` that commute up to the sign `(-1)^{|a||b|}`. All signs come from the exchange of such operators.

* `desc o a` is this product, and `asc o a` is the product in the opposite order.
* `unitAction K p c d r` is the matrix of the matrix unit `E_{cd}` on the tensors with `r` indices. If the
  supercommutator of an operator `E` with `o_i(e)` is `δ_{ed} o_i(c)`, its supercommutator with `desc o a` is given by
  this matrix (`mul_desc`). The same matrix describes the action on products of operators that transform like the dual
  basis (`asc_mul`).
* `exists_matrix`: for every permutation `σ` there is a matrix `Q` such that
  `o_{σ(r-1)}(a_{r-1}) ⋯ o_{σ(0)}(a_0) = ∑_b Q_{ba} o_{r-1}(b_{r-1}) ⋯ o_0(b_0)` for all operators that commute up to
  the signs. This is the signed permutation of the tensor factors. For the exchange of two neighbours the matrix is
  given by the sign `(-1)^{|a||b|}`, and these exchanges generate all permutations.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.SignedTensors

open W1Infinity.VOA

/-! ### Products over multi-indices -/

section Products

variable {I A : Type*} [Ring A]

/-- The product `o_{r-1}(a_{r-1}) ⋯ o_1(a_1) o_0(a_0)`, in descending order. -/
def desc : {r : ℕ} → (Fin r → I → A) → (Fin r → I) → A
  | 0, _, _ => 1
  | _ + 1, o, a => desc (fun i => o i.succ) (fun i => a i.succ) * o 0 (a 0)

/-- The product `o_0(a_0) o_1(a_1) ⋯ o_{r-1}(a_{r-1})`, in ascending order. -/
def asc : {r : ℕ} → (Fin r → I → A) → (Fin r → I) → A
  | 0, _, _ => 1
  | _ + 1, o, a => o 0 (a 0) * asc (fun i => o i.succ) (fun i => a i.succ)

/-- The factor with the index `0` is the last one in `desc`. -/
private theorem desc_succ {r : ℕ} (o : Fin (r + 1) → I → A) (a : Fin (r + 1) → I) :
    desc o a = desc (fun i => o i.succ) (fun i => a i.succ) * o 0 (a 0) := rfl

/-- The factor with the index `0` is the first one in `asc`. -/
theorem asc_succ {r : ℕ} (o : Fin (r + 1) → I → A) (a : Fin (r + 1) → I) :
    asc o a = o 0 (a 0) * asc (fun i => o i.succ) (fun i => a i.succ) := rfl

/-- The product `desc` for the multi-index `(a₀, a)`. -/
theorem desc_cons {r : ℕ} (o : Fin (r + 1) → I → A) (a₀ : I) (a : Fin r → I) :
    desc o (Fin.cons a₀ a) = desc (fun i => o i.succ) a * o 0 a₀ := rfl

/-- The product `asc` for the multi-index `(a₀, a)`. -/
theorem asc_cons {r : ℕ} (o : Fin (r + 1) → I → A) (a₀ : I) (a : Fin r → I) :
    asc o (Fin.cons a₀ a) = o 0 a₀ * asc (fun i => o i.succ) a := rfl

/-- A sum over the multi-indices with `r + 1` entries is a sum over the first entry and over the other entries. -/
theorem sum_cons {α M : Type*} [Fintype α] [AddCommMonoid M] {r : ℕ} (F : (Fin (r + 1) → α) → M) :
    ∑ a, F a = ∑ a₀, ∑ a : Fin r → α, F (Fin.cons a₀ a) := by
  rw [← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
  rfl

end Products

/-! ### Products applied to vectors -/

section Vectors

variable {K I V : Type*} [CommRing K] [AddCommGroup V] [Module K V] {k : ℕ} {o : Fin k → I → Module.End K V}

/-- A property of vectors that is preserved by all operators `o_i(a)` is preserved by the products `desc o a`. -/
theorem desc_induction {P : V → Prop} (h : ∀ i e w, P w → P (o i e w)) (a : Fin k → I) {v : V} (hv : P v) :
    P (desc o a v) := by
  induction k generalizing v with
  | zero => exact hv
  | succ k ih => exact ih (fun i => h i.succ) (fun i => a i.succ) (h 0 (a 0) v hv)

/-- A property of vectors that is preserved by all operators `o_i(a)` is preserved by the products `asc o a`. -/
theorem asc_induction {P : V → Prop} (h : ∀ i e w, P w → P (o i e w)) (a : Fin k → I) {v : V} (hv : P v) :
    P (asc o a v) := by
  induction k with
  | zero => exact hv
  | succ k ih => exact h 0 (a 0) _ (ih (fun i => h i.succ) fun i => a i.succ)

/-- If every operator `o_i(a)` changes the eigenvalue of `X` by `c`, the product `desc o a` of `k` operators changes
it by `k c`. -/
theorem desc_eigen {X : Module.End K V} {c z : K} (h : ∀ i e w, X (o i e w) = c • o i e w + o i e (X w))
    (a : Fin k → I) {v : V} (hv : X v = z • v) : X (desc o a v) = (z + k * c) • desc o a v := by
  induction k generalizing v z with
  | zero => simpa [desc] using hv
  | succ k ih =>
    have h1 := ih (fun i => h i.succ) (fun i => a i.succ) (z := z + c) (v := o 0 (a 0) v)
      (by rw [h, hv, map_smul, add_comm z, add_smul])
    rw [desc_succ, mul_apply_eq_comp, h1]
    congr 1
    push_cast
    ring

/-- If every operator `o_i(a)` changes the eigenvalue of `X` by `c`, the product `asc o a` of `k` operators changes it
by `k c`. -/
theorem asc_eigen {X : Module.End K V} {c z : K} (h : ∀ i e w, X (o i e w) = c • o i e w + o i e (X w))
    (a : Fin k → I) {v : V} (hv : X v = z • v) : X (asc o a v) = (z + k * c) • asc o a v := by
  induction k with
  | zero => simpa [asc] using hv
  | succ k ih =>
    rw [asc_succ, mul_apply_eq_comp, h, ih (fun i => h i.succ), map_smul, ← add_smul]
    congr 1
    push_cast
    ring

end Vectors

/-! ### The action of the matrix units on tensors -/

section Units

variable (K : Type*) {I : Type*} [CommRing K] [DecidableEq I] (p : I → Parity)

/-- The sign `(-1)^{q(|a_0| + |a_1| + ⋯)}`. -/
def sign {r : ℕ} (q : Parity) (a : Fin r → I) : K := ∏ i, Parity.koszulSign K q (p (a i))

variable {p} in
omit [DecidableEq I] in
/-- The square of a sign is one. -/
theorem sign_mul_self {r : ℕ} (q : Parity) (a : Fin r → I) : sign K p q a * sign K p q a = 1 := by
  rw [sign, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => Parity.koszulSign_mul_self K _ _

/-- The matrix of the matrix unit `E_{cd}` on the tensors with `r` indices. In the entry `(b, a)` one index `a_i = d` is
replaced by `b_i = c`, and there is the sign for moving `E_{cd}` past the factors `a_{r-1}, …, a_{i+1}`. -/
def unitAction (c d : I) : (r : ℕ) → Matrix (Fin r → I) (Fin r → I) K
  | 0 => 0
  | r + 1 => Matrix.of fun b a =>
      (if b 0 = a 0 then unitAction c d r (fun i => b i.succ) (fun i => a i.succ) else 0) +
        if b 0 = c ∧ a 0 = d ∧ (fun i : Fin r => b i.succ) = (fun i : Fin r => a i.succ) then
          sign K p (p c + p d) (fun i : Fin r => a i.succ) else 0

variable {K p} [Fintype I] {M : Type*} [AddCommGroup M] [Module K M] {c d : I} {r : ℕ}

omit [Fintype I] in
/-- The entries of the matrix of `E_{cd}` for the multi-indices `(b₀, b)` and `(a₀, a)`. -/
private theorem unitAction_cons (b₀ a₀ : I) (b a : Fin r → I) :
    unitAction K p c d (r + 1) (Fin.cons b₀ b) (Fin.cons a₀ a) = (if b₀ = a₀ then unitAction K p c d r b a else 0) +
      if b₀ = c ∧ a₀ = d ∧ b = a then sign K p (p c + p d) a else 0 := rfl

/-- The sum over the rows of the matrix of `E_{cd}`. -/
private theorem sum_unitAction_left (a₀ : I) (a : Fin r → I) (F : (Fin (r + 1) → I) → M) :
    ∑ b, unitAction K p c d (r + 1) b (Fin.cons a₀ a) • F b =
      ∑ b, unitAction K p c d r b a • F (Fin.cons a₀ b) +
        if a₀ = d then sign K p (p c + p d) a • F (Fin.cons c a) else 0 := by
  rw [sum_cons, Finset.sum_comm]
  simp only [unitAction_cons, add_smul, ite_smul, zero_smul, Finset.sum_add_distrib, ite_and]
  simp

/-- The sum over the columns of the matrix of `E_{cd}`. -/
private theorem sum_unitAction_right (b₀ : I) (b : Fin r → I) (F : (Fin (r + 1) → I) → M) :
    ∑ a, unitAction K p c d (r + 1) (Fin.cons b₀ b) a • F a =
      ∑ a, unitAction K p c d r b a • F (Fin.cons b₀ a) +
        if b₀ = c then sign K p (p c + p d) b • F (Fin.cons d b) else 0 := by
  rw [sum_cons, Finset.sum_comm]
  simp only [unitAction_cons, add_smul, ite_smul, zero_smul, Finset.sum_add_distrib, ite_and]
  simp

variable {A : Type*} [Ring A] [Algebra K A] {E : A}

/-- **The action on products.** If the supercommutator of `E` with `o_i(e)` is `δ_{ed} o_i(c)`, like the action of
`E_{cd}` on the basis vectors, its supercommutator with the products `desc o a` is given by the matrix of `E_{cd}`. -/
theorem mul_desc {o : Fin r → I → A} (h : ∀ i e, E * o i e =
      Parity.koszulSign K (p c + p d) (p e) • (o i e * E) + if e = d then o i c else 0) (a : Fin r → I) :
    E * desc o a = ∑ b, unitAction K p c d r b a • desc o b + sign K p (p c + p d) a • (desc o a * E) := by
  induction r with
  | zero => simp [desc, unitAction, sign]
  | succ r ih =>
    induction a using Fin.consCases with | _ a₀ a
    have e := ih (o := fun i => o i.succ) (fun i e => h i.succ e) a
    rw [sum_unitAction_left, desc_cons, ← mul_assoc, e, add_mul, Finset.sum_mul, smul_mul_assoc, mul_assoc, h 0 a₀,
      mul_add]
    simp only [desc_cons, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, mul_assoc, mul_ite, mul_zero, smul_ite,
      smul_zero, sign, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [mul_comm (Parity.koszulSign K _ _)]
    abel

/-- **The action on products of dual operators.** If the operators `o_i(e)` transform under `E` like the dual basis
vectors under `E_{cd}`, the same matrix describes the action of `E` on the products `asc o b`. -/
theorem asc_mul {o : Fin r → I → A} (h : ∀ i e, o i e * E =
      Parity.koszulSign K (p c + p d) (p e) • (E * o i e) + if e = c then o i d else 0) (b : Fin r → I) :
    asc o b * E = ∑ a, unitAction K p c d r b a • asc o a + sign K p (p c + p d) b • (E * asc o b) := by
  induction r with
  | zero => simp [asc, unitAction, sign]
  | succ r ih =>
    induction b using Fin.consCases with | _ b₀ b
    have e := ih (o := fun i => o i.succ) (fun i e => h i.succ e) b
    rw [sum_unitAction_right, asc_cons, mul_assoc, e, mul_add, Finset.mul_sum, mul_smul_comm, ← mul_assoc, h 0 b₀,
      add_mul]
    simp only [asc_cons, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, mul_assoc, ite_mul, zero_mul, smul_ite,
      smul_zero, sign, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [mul_comm (Parity.koszulSign K _ _)]
    abel

end Units

/-! ### Signed permutations -/

section Perm

variable (K : Type*) {I A : Type*} [CommRing K] [Ring A] [Algebra K A] (p : I → Parity)

/-- The operators `o_i(a)` commute up to the sign `(-1)^{|a||b|}`. -/
def Supercommute {S : Type*} (o : S → I → A) : Prop :=
  ∀ i j a b, o i a * o j b = Parity.koszulSign K (p a) (p b) • (o j b * o i a)

variable {K p}

/-- The exchange of two neighbours. -/
private theorem desc_swap {n : ℕ} (i : Fin n) {o : Fin (n + 1) → I → A} (h : Supercommute K p o) (a : Fin (n + 1) → I) :
    desc (fun j => o (Equiv.swap i.castSucc i.succ j)) a = Parity.koszulSign K (p (a i.castSucc)) (p (a i.succ)) •
      desc o (fun j => a (Equiv.swap i.castSucc i.succ j)) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      have e1 : ∀ j : Fin n, Equiv.swap (0 : Fin (n + 2)) 1 j.succ.succ = j.succ.succ := fun j =>
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun e => Fin.succ_ne_zero j (Fin.succ_injective _ e))
      simp only [desc_succ, Fin.castSucc_zero, Fin.succ_zero_eq_one, e1, Equiv.swap_apply_left, Equiv.swap_apply_right,
        mul_assoc]
      rw [h 0 1, mul_smul_comm, Parity.koszulSign_comm]
    | succ i =>
      have e1 : ∀ j : Fin (n + 1), Equiv.swap i.succ.castSucc i.succ.succ j.succ =
          (Equiv.swap i.castSucc i.succ j).succ := fun j => by
        rw [← Fin.succ_castSucc]
        exact ((Fin.succ_injective (n + 1)).map_swap _ _ _).symm
      have e2 : Equiv.swap i.succ.castSucc i.succ.succ 0 = 0 :=
        Equiv.swap_apply_of_ne_of_ne (by rw [← Fin.succ_castSucc]; exact (Fin.succ_ne_zero _).symm)
          (Fin.succ_ne_zero _).symm
      have e3 := ih i (o := fun j => o j.succ) (fun j k => h j.succ k.succ) (fun j => a j.succ)
      simp only [desc_succ, e1, e2] at e3 ⊢
      rw [e3, smul_mul_assoc]
      rfl

variable [Fintype I] [DecidableEq I]

/-- **Signed permutations.** For every permutation `σ` there is a matrix that expresses the products of the permuted
operators `o_{σ(i)}(a)` by the products of the operators `o_i(a)`. The matrix is the same for all operators that
commute up to the signs. -/
theorem exists_matrix {r : ℕ} (σ : Equiv.Perm (Fin r)) : ∃ Q : Matrix (Fin r → I) (Fin r → I) K,
    ∀ o : Fin r → I → A, Supercommute K p o → ∀ a, desc (fun j => o (σ j)) a = ∑ b, Q b a • desc o b := by
  have one : ∃ Q : Matrix (Fin r → I) (Fin r → I) K, ∀ o : Fin r → I → A, Supercommute K p o →
      ∀ a, desc (fun j => o ((1 : Equiv.Perm (Fin r)) j)) a = ∑ b, Q b a • desc o b :=
    ⟨1, fun o _ a => by simp [Matrix.one_apply]⟩
  cases r with
  | zero => rwa [Subsingleton.elim σ 1]
  | succ n =>
    -- the exchanges of neighbours generate all permutations
    have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
    induction hσ using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      refine ⟨Matrix.of fun b a => if b = (fun j => a (Equiv.swap i.castSucc i.succ j)) then
        Parity.koszulSign K (p (a i.castSucc)) (p (a i.succ)) else 0, fun o h a => ?_⟩
      simp [desc_swap i h a]
    | one => exact one
    | mul σ τ _ _ hσ hτ =>
      obtain ⟨P, hP⟩ := hσ
      obtain ⟨Q, hQ⟩ := hτ
      refine ⟨P * Q, fun o h a => ?_⟩
      have e := hQ (fun j => o (σ j)) (fun i j => h _ _) a
      simp only [Equiv.Perm.mul_apply]
      rw [e]
      simp only [hP o h, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by rw [mul_comm]

end Perm

end W1Infinity.BRST.SignedTensors
