module

public import W1Infinity.BRST.Invariants.SignedTensors

/-!
# Creation and annihilation operators for several copies of a superspace

Let `V` be the superspace with the basis `e_a`, `a ∈ I`, of parities `p`, and let `S` be a set of copies of `V`. An
element of `Oscillators K p S M` consists of creation operators `y_i(a)` and annihilation operators `d_i(a)` on a
module `M` over `K`, for `i ∈ S` and `a ∈ I`. Both have the parity of `a`. The supercommutator of `d_i(a)` and `y_j(b)`
is `δ_ij δ_ab`, and the other supercommutators vanish.

* `asc_desc`: for distinct copies the annihilation operators are dual to the creation operators. So the vectors
  `y_{i_{r-1}}(a_{r-1}) ⋯ y_{i_0}(a_0) v` are a model of the tensors with `r` indices, if `v` is annihilated by the
  `d_i(a)`.
* `Multilinear`: the vectors in which no copy occurs twice. A product of annihilation operators in which a copy is
  repeated vanishes on them (`Multilinear.asc_eq_zero`).
* `E a b = ∑_i y_i(a) d_i(b)` acts on the creation operators like the matrix unit `E_{ab}` on the basis of `V`.
* `normal a b` is the normally ordered product of the operators `y_i(a_j) d_i(b_j)`, `j = 0, …, k-1`, each summed over
  the copies. `normal_cons` expresses it by normally ordered products with fewer factors and one operator `E`. So all
  of them are polynomials in the operators `E a b`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.SignedTensors

open W1Infinity.VOA

/-- Creation operators `y_i(a)` and annihilation operators `d_i(a)`, both of the parity of `a`, for a set `S` of
copies. The supercommutator of `d_i(a)` and `y_j(b)` is `δ_ij δ_ab`, and the other supercommutators vanish. -/
structure Oscillators (K : Type*) {I : Type*} [CommRing K] [DecidableEq I] (p : I → Parity) (S : Type*) [DecidableEq S]
    (M : Type*) [AddCommGroup M] [Module K M] where
  /-- The creation operators. -/
  y : S → I → Module.End K M
  /-- The annihilation operators. -/
  d : S → I → Module.End K M
  y_y : Supercommute K p y
  d_d : Supercommute K p d
  d_y : ∀ i j a b, d i a * y j b = Parity.koszulSign K (p a) (p b) • (y j b * d i a) + if i = j ∧ a = b then 1 else 0

namespace Oscillators

variable {K I : Type*} [CommRing K] [DecidableEq I] {p : I → Parity} {S : Type*} [DecidableEq S] {M : Type*}
  [AddCommGroup M] [Module K M] (O : Oscillators K p S M)

/-- The operators for a subset of the copies. -/
def comap {S' : Type*} [DecidableEq S'] (i : S' → S) (hi : Function.Injective i) : Oscillators K p S' M where
  y j := O.y (i j)
  d j := O.d (i j)
  y_y j j' := O.y_y (i j) (i j')
  d_d j j' := O.d_d (i j) (i j')
  d_y j j' a b := by rw [O.d_y]; simp only [hi.eq_iff]

/-- Moving an annihilation operator past a creation operator. -/
private theorem d_y_apply (i j : S) (a b : I) (v : M) : O.d i a (O.y j b v) =
    Parity.koszulSign K (p a) (p b) • O.y j b (O.d i a v) + if i = j ∧ a = b then v else 0 := by
  have h := LinearMap.congr_fun (O.d_y i j a b) v
  rw [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp] at h
  rw [h]
  split_ifs <;> rfl

/-- Exchanging two annihilation operators. -/
private theorem d_d_apply (i j : S) (a b : I) (v : M) :
    O.d i a (O.d j b v) = Parity.koszulSign K (p a) (p b) • O.d j b (O.d i a v) :=
  LinearMap.congr_fun (O.d_d i j a b) v

/-! ### Annihilation operators on products of creation operators -/

/-- For distinct copies the products of annihilation operators are dual to the products of creation operators. -/
theorem asc_desc {k : ℕ} {i : Fin k → S} (hi : Function.Injective i) (a b : Fin k → I) {v : M}
    (hv : ∀ j e, O.d (i j) e v = 0) :
    asc (fun j => O.d (i j)) b (desc (fun j => O.y (i j)) a v) = if b = a then v else 0 := by
  induction k generalizing v with
  | zero => rw [ite_eq_left (Subsingleton.elim b a)]; rfl
  | succ k ih =>
    induction a using Fin.consCases with | _ a₀ a
    induction b using Fin.consCases with | _ b₀ b
    have hv' : ∀ (j : Fin k) (e : I), O.d (i j.succ) e (O.y (i 0) a₀ v) = 0 := fun j e => by
      rw [d_y_apply, hv, map_zero, smul_zero, ite_eq_right fun h => Fin.succ_ne_zero j (hi h.1), add_zero]
    rw [asc_cons, desc_cons, mul_apply_eq_comp, mul_apply_eq_comp,
      ih (i := fun j => i j.succ) (fun j j' h => Fin.succ_injective _ (hi h)) a b hv']
    simp only [Fin.cons_inj]
    by_cases h : b = a
    · rw [ite_eq_left h, d_y_apply, hv, map_zero, smul_zero, zero_add]
      simp only [true_and, h, and_true]
    · rw [ite_eq_right h, map_zero, ite_eq_right fun h' => h h'.2]

/-- No copy occurs twice in `v`: two annihilation operators of the same copy annihilate `v`. -/
def Multilinear (v : M) : Prop := ∀ j e e', O.d j e (O.d j e' v) = 0

variable {O}

/-- A creation operator of a copy that does not occur in a multilinear vector gives a multilinear vector. -/
private theorem Multilinear.y {v : M} (h : O.Multilinear v) {j : S} (hj : ∀ e, O.d j e v = 0) (a : I) :
    O.Multilinear (O.y j a v) := fun l e e' => by
  rw [d_y_apply, map_add, map_smul, d_y_apply, h l e e', map_zero, smul_zero, zero_add]
  by_cases hl : l = j
  · subst hl
    rw [hj]
    split_ifs <;> simp [hj]
  · simp [hl]

/-- Products of creation operators of distinct copies not occurring in a multilinear vector give multilinear vectors. -/
theorem Multilinear.desc {k : ℕ} {i : Fin k → S} (hi : Function.Injective i) (a : Fin k → I) {v : M}
    (h : O.Multilinear v) (hv : ∀ j e, O.d (i j) e v = 0) : O.Multilinear (desc (fun j => O.y (i j)) a v) := by
  induction k generalizing v with
  | zero => exact h
  | succ k ih =>
    refine ih (i := fun j => i j.succ) (fun j j' h => Fin.succ_injective _ (hi h)) (fun j => a j.succ)
      (h.y (hv 0) (a 0)) fun j e => ?_
    rw [d_y_apply, hv, map_zero, smul_zero, ite_eq_right fun h => Fin.succ_ne_zero j (hi h.1), add_zero]

/-- After annihilation operators for the copies `i_0, …, i_{k-1}` a multilinear vector contains none of these copies. -/
private theorem Multilinear.asc {k : ℕ} (i : Fin k → S) (b : Fin k → I) {v : M} (h : O.Multilinear v) :
    O.Multilinear (asc (fun j => O.d (i j)) b v) ∧ ∀ l e, O.d (i l) e (asc (fun j => O.d (i j)) b v) = 0 := by
  induction k with
  | zero => exact ⟨h, fun l => l.elim0⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (fun j => i j.succ) fun j => b j.succ
    refine ⟨fun j e e' => ?_, fun l e => ?_⟩
    · rw [asc_succ, mul_apply_eq_comp, d_d_apply O j (i 0), map_smul, d_d_apply O j (i 0), h1, map_zero, smul_zero,
        smul_zero]
    · rw [asc_succ, mul_apply_eq_comp]
      cases l using Fin.cases with
      | zero => exact h1 _ _ _
      | succ l => rw [d_d_apply, h2, map_zero, smul_zero]

/-- A product of annihilation operators in which a copy is repeated vanishes on the multilinear vectors. -/
theorem Multilinear.asc_eq_zero {k : ℕ} {i : Fin k → S} (hi : ¬Function.Injective i) (b : Fin k → I) {v : M}
    (h : O.Multilinear v) : SignedTensors.asc (fun j => O.d (i j)) b v = 0 := by
  induction k with
  | zero => exact absurd (fun j => j.elim0) hi
  | succ k ih =>
    rw [asc_succ, mul_apply_eq_comp]
    by_cases h1 : Function.Injective fun j : Fin k => i j.succ
    · obtain ⟨l, hl⟩ : ∃ l : Fin k, i l.succ = i 0 := by
        by_contra hne
        refine hi ?_
        rw [← Fin.cons_self_tail i, Fin.cons_injective_iff]
        exact ⟨fun ⟨l, hl⟩ => hne ⟨l, hl⟩, h1⟩
      rw [← hl]
      exact (h.asc (fun j => i j.succ) fun j => b j.succ).2 l _
    · rw [ih h1, map_zero]

/-! ### Normally ordered products -/

variable (O) [Fintype S]

/-- The operator `∑_i y_i(a) d_i(b)`. It acts like the matrix unit `E_{ab}` on each copy. -/
def E (a b : I) : Module.End K M := ∑ i, O.y i a * O.d i b

/-- The supercommutator of `E(c, d)` and `y_i(e)` is `δ_{ed} y_i(c)`. -/
theorem E_mul_y (c d : I) (i : S) (e : I) : O.E c d * O.y i e =
    Parity.koszulSign K (p c + p d) (p e) • (O.y i e * O.E c d) + if e = d then O.y i c else 0 := by
  have h : ∀ j, O.y j c * O.d j d * O.y i e =
      Parity.koszulSign K (p c + p d) (p e) • (O.y i e * (O.y j c * O.d j d)) +
        if j = i then (if e = d then O.y i c else 0) else 0 := fun j => by
    rw [mul_assoc, O.d_y, mul_add, mul_smul_comm, ← mul_assoc, O.y_y j i, smul_mul_assoc, smul_smul, mul_assoc,
      Parity.koszulSign_add_left, mul_comm (Parity.koszulSign K (p d) _)]
    congr 1
    by_cases h1 : j = i <;> by_cases h2 : e = d <;> simp [h1, h2, Ne.symm]
  simp only [E, Finset.sum_mul, h, Finset.sum_add_distrib, Finset.mul_sum, Finset.smul_sum, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- The operators `d_i(e)` transform under `E(c, d)` like the dual basis vectors. -/
private theorem d_mul_E (c d : I) (i : S) (e : I) : O.d i e * O.E c d =
    Parity.koszulSign K (p c + p d) (p e) • (O.E c d * O.d i e) + if e = c then O.d i d else 0 := by
  have h : ∀ j, O.d i e * (O.y j c * O.d j d) =
      Parity.koszulSign K (p c + p d) (p e) • (O.y j c * O.d j d * O.d i e) +
        if i = j then (if e = c then O.d i d else 0) else 0 := fun j => by
    rw [← mul_assoc, O.d_y, add_mul, smul_mul_assoc, mul_assoc, O.d_d i j, mul_smul_comm, smul_smul, ← mul_assoc,
      Parity.koszulSign_add_left, Parity.koszulSign_comm K (p e), Parity.koszulSign_comm K (p e)]
    congr 1
    by_cases h1 : i = j <;> by_cases h2 : e = c <;> simp [h1, h2]
  simp only [E, Finset.sum_mul, h, Finset.sum_add_distrib, Finset.mul_sum, Finset.smul_sum, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- The normally ordered product `∑ y_{i_{k-1}}(a_{k-1}) ⋯ y_{i_0}(a_0) d_{i_0}(b_0) ⋯ d_{i_{k-1}}(b_{k-1})`. The sum
runs over all copies `i_0, …, i_{k-1}`. -/
def normal {k : ℕ} (a b : Fin k → I) : Module.End K M :=
  ∑ i : Fin k → S, SignedTensors.desc (fun j => O.y (i j)) a * SignedTensors.asc (fun j => O.d (i j)) b

/-- The normally ordered product without factors is the identity. -/
theorem normal_zero (a b : Fin 0 → I) : O.normal a b = 1 := by
  simp [normal, SignedTensors.desc, SignedTensors.asc]

variable [Fintype I]

/-- **Normally ordered products are polynomials in the operators `E(a, b)`.** This is the recursion for the number of
factors: the operator `E(a₀, b₀)` in the middle of the product is moved to the right end. -/
theorem normal_cons {k : ℕ} (a₀ b₀ : I) (a b : Fin k → I) :
    O.normal (Fin.cons a₀ a : Fin (k + 1) → I) (Fin.cons b₀ b : Fin (k + 1) → I) = sign K p (p a₀ + p b₀) b •
      (O.normal a b * O.E a₀ b₀ - ∑ e, unitAction K p a₀ b₀ k b e • O.normal a e) := by
  have h : ∀ i : Fin k → S, O.E a₀ b₀ * SignedTensors.asc (fun j => O.d (i j)) b = sign K p (p a₀ + p b₀) b •
      (SignedTensors.asc (fun j => O.d (i j)) b * O.E a₀ b₀ -
        ∑ e, unitAction K p a₀ b₀ k b e • SignedTensors.asc (fun j => O.d (i j)) e) := fun i => by
    rw [asc_mul (fun j e => O.d_mul_E a₀ b₀ (i j) e) b, add_sub_cancel_left, smul_smul, sign_mul_self, one_smul]
  have h1 : O.normal (Fin.cons a₀ a : Fin (k + 1) → I) (Fin.cons b₀ b : Fin (k + 1) → I) = ∑ i : Fin k → S,
      SignedTensors.desc (fun j => O.y (i j)) a * (O.E a₀ b₀ * SignedTensors.asc (fun j => O.d (i j)) b) := by
    rw [normal, sum_cons, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [desc_cons, asc_cons, Fin.cons_zero, Fin.cons_succ, E, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [h1]
  simp only [h, mul_smul_comm, mul_sub, Finset.mul_sum, Finset.smul_sum, smul_sub, Finset.sum_sub_distrib, normal,
    Finset.sum_mul, mul_assoc]
  congr 1
  exact Finset.sum_comm

end Oscillators

end W1Infinity.BRST.SignedTensors
