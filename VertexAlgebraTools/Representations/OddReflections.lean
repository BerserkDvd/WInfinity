module

public import VertexAlgebraTools.Representations.HighestVectors
public import VertexAlgebraTools.Representations.DiagramReadings
import Mathlib.Tactic.Module

/-!
# Covariant and contravariant types, and highest vectors for different orders of the indices

Let `ρ` be an irreducible representation of `𝔤𝔩(I)` over a field of characteristic zero, and let `v` be a highest vector
with the weight `w` for an order of the indices in which `a` and `b` are neighbours, `a` before `b`. Then there is a
highest vector for the order in which `a` and `b` are exchanged.

* Let `a` and `b` have different parities. If `w_a + w_b ≠ 0`, then `E_ba v` is such a vector. Its weight is
  `w - ε_a + ε_b` (`IsHighest.swap_of_ne`). If `w_a + w_b = 0`, then `v` itself is a highest vector for the new order
  (`IsHighest.swap_of_ne'`). These are the odd reflections.
* Let `a` and `b` have the same parity. If the basis is finite, then `m = w_a - w_b` is a natural number
  (`IsHighest.le_of_eq`), `E_ba^m v` is such a vector, and `E_ba^(m+1) v = 0` (`IsHighest.swap_of_eq`). The weight is
  obtained by exchanging `w_a` and `w_b`.

*Types.* The reading of a Young diagram `l` along an order gives to an even index the length of the first row and
removes this row, and to an odd index the length of the first column and removes this column (`diagramReading` in
`Representations.DiagramReadings`). A representation is of *covariant type* `l` if it is irreducible and has for one
order a highest vector whose weight is the reading of `l`, where nothing of `l` is left after the last index
(`GlRep.IsCovariant`). It is of *contravariant type* `l` if it is irreducible and has for one order a lowest vector
whose weight is minus the reading (`GlRep.IsContravariant`).

The main theorem `IsCovariant.exists_isHighest` says that a representation of covariant type `l` has such a highest
vector for every order.

*Proof of the main theorem.* Two orders differ by a sequence of exchanges of neighbours `a`, `b`. For neighbours of the
same parity the exchange permutes the two values of the reading, which are the lengths of two consecutive rows or
columns. Let the parities be different, and let `l'` be the diagram that is left before the indices `a` and `b`. If `l'`
is empty, both values are zero for both orders, and `v` is a highest vector for the new order. Otherwise let `n_a` and
`n_b` be the lengths of the first row and the first column of `l'`, where the row belongs to the even index. The index
that comes first gets its number, and the other one gets its number minus one, because the first row and the first
column have one cell in common. So `w_a + w_b = n_a + n_b - 1` is not zero, and the exchange changes the reading by
`-ε_a + ε_b`, like the odd reflection.

*Sources.* Odd reflections: I. Penkov and V. Serganova, Indag. Math. 3 (1992) 419, Lemma 0.3; V. Kac and M. Wakimoto,
arXiv:math-ph/0006007, Lemma 1.4. The main theorem is Remark 6.14 of S.-J. Cheng, N. Lam and W. Wang, arXiv:0911.0129;
the proof is that of Theorem 3.14 in S.-J. Cheng and W. Wang, arXiv:1001.0074.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools


/-! ### Exchange of neighbours in lists -/

section Lists

variable {I : Type*}

/-- A relation holds for all pairs of the list `l₁, a, b, l₂` except possibly for the pair `(a, b)`. -/
private def Others (R : I → I → Prop) (l₁ : List I) (a b : I) (l₂ : List I) : Prop :=
  l₁.Pairwise R ∧ l₂.Pairwise R ∧ (∀ y ∈ l₂, R a y ∧ R b y) ∧ ∀ x ∈ l₁, R x a ∧ R x b ∧ ∀ y ∈ l₂, R x y

private theorem pairwise_iff_others {R : I → I → Prop} {l₁ l₂ : List I} {a b : I} :
    (l₁ ++ a :: b :: l₂).Pairwise R ↔ R a b ∧ Others R l₁ a b l₂ := by
  simp only [Others, List.pairwise_append, List.pairwise_cons, List.mem_cons, forall_eq_or_imp, forall_and]
  tauto

private theorem others_swap {R : I → I → Prop} {l₁ l₂ : List I} {a b : I} (h : Others R l₁ a b l₂) :
    Others R l₁ b a l₂ :=
  ⟨h.1, h.2.1, fun y hy => (h.2.2.1 y hy).symm, fun x hx =>
    ⟨(h.2.2.2 x hx).2.1, (h.2.2.2 x hx).1, (h.2.2.2 x hx).2.2⟩⟩

/-- A property of lists that is stable under exchanges of neighbours is stable under all permutations. -/
private theorem perm_induction {P : List I → Prop} (h : ∀ l₁ a b l₂, P (l₁ ++ a :: b :: l₂) → P (l₁ ++ b :: a :: l₂))
    {o o' : List I} (hp : o.Perm o') (ho : P o) : P o' := by
  have key : ∀ l₀, P (l₀ ++ o) → P (l₀ ++ o') := by
    clear ho
    induction hp with
    | nil => exact fun _ => id
    | cons x _ ih =>
      intro l₀ h1
      have h2 := ih (l₀ ++ [x])
      rw [List.append_assoc, List.append_assoc] at h2
      exact h2 h1
    | swap x y l => exact fun l₀ => h l₀ y x l
    | trans _ _ ih₁ ih₂ => exact fun l₀ h1 => ih₂ l₀ (ih₁ l₀ h1)
  exact key [] ho

/-- Two orders of the same index set are permutations of each other. -/
theorem IsOrder.perm {o o' : List I} (ho : IsOrder o) (ho' : IsOrder o') : o.Perm o' :=
  (List.perm_ext_iff_of_nodup ho.nodup ho'.nodup).mpr fun i => ⟨fun _ => ho'.mem i, fun _ => ho.mem i⟩

/-- If two neighbours in an order are exchanged, the result is an order. -/
theorem IsOrder.swap {l₁ l₂ : List I} {a b : I} (ho : IsOrder (l₁ ++ a :: b :: l₂)) :
    IsOrder (l₁ ++ b :: a :: l₂) := by
  have h : (l₁ ++ a :: b :: l₂).Perm (l₁ ++ b :: a :: l₂) := List.Perm.append_left _ (List.Perm.swap _ _ _)
  exact ⟨h.nodup_iff.mp ho.nodup, fun i => h.mem_iff.mp (ho.mem i)⟩

/-- Two neighbours in an order are different, and they do not occur elsewhere. -/
private theorem IsOrder.ne {l₁ l₂ : List I} {a b : I} (ho : IsOrder (l₁ ++ a :: b :: l₂)) :
    a ≠ b ∧ (∀ x ∈ l₁, x ≠ a ∧ x ≠ b) ∧ ∀ x ∈ l₂, x ≠ a ∧ x ≠ b := by
  have h := ho.nodup
  rw [List.nodup_append, List.nodup_cons, List.nodup_cons, List.mem_cons, not_or] at h
  obtain ⟨-, ⟨⟨h1, h2⟩, h3, -⟩, h4⟩ := h
  exact ⟨h1, fun x hx => ⟨h4 x hx a (by simp), h4 x hx b (by simp)⟩,
    fun x hx => ⟨fun e => h2 (e ▸ hx), fun e => h3 (e ▸ hx)⟩⟩

end Lists

namespace GlRep

variable {K : Type*} [Field K] {I : Type*} [DecidableEq I] {p : I → Parity} {J : Type*} {ρ : GlRep K p J}

/-! ### Exchange of neighbours -/

/-- A criterion for `E_xy E_ba v = 0`. -/
private theorem op_op_eq_zero {x y a b : I} {v : J →₀ K} (h1 : ρ.op (x, y) v = 0) (h2 : y = b → ρ.op (x, a) v = 0)
    (h3 : a = x → ρ.op (b, y) v = 0) : ρ.op (x, y) (ρ.op (b, a) v) = 0 := by
  rw [op_op, h1, map_zero, smul_zero, zero_add]
  dsimp only
  by_cases h4 : y = b <;> by_cases h5 : a = x
  · rw [ite_eq_left h4, ite_eq_left h5, h2 h4, h3 h5, smul_zero, sub_zero]
  · rw [ite_eq_left h4, ite_eq_right h5, h2 h4, smul_zero, sub_zero]
  · rw [ite_eq_right h4, ite_eq_left h5, h3 h5, smul_zero, sub_zero]
  · rw [ite_eq_right h4, ite_eq_right h5, smul_zero, sub_zero]

/-- If all pairs of the order except `(a, b)` annihilate `v`, then they annihilate `E_ba v`. -/
private theorem others_op {l₁ l₂ : List I} {a b : I} (ho : IsOrder (l₁ ++ a :: b :: l₂)) {v : J →₀ K}
    (h : Others (fun x y => ρ.op (x, y) v = 0) l₁ a b l₂) :
    Others (fun x y => ρ.op (x, y) (ρ.op (b, a) v) = 0) l₁ a b l₂ := by
  obtain ⟨hab, hl₁, hl₂⟩ := ho.ne
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, fun y hy => ⟨?_, ?_⟩, fun x hx => ⟨?_, ?_, fun y hy => ?_⟩⟩
  · refine h1.imp_of_mem fun {x y} hx hy h => op_op_eq_zero h (fun e => absurd e (hl₁ y hy).2)
      fun e => absurd e.symm (hl₁ x hx).1
  · refine h2.imp_of_mem fun {x y} hx hy h => op_op_eq_zero h (fun e => absurd e (hl₂ y hy).2)
      fun e => absurd e.symm (hl₂ x hx).1
  · exact op_op_eq_zero (h3 y hy).1 (fun e => absurd e (hl₂ y hy).2) fun _ => (h3 y hy).2
  · exact op_op_eq_zero (h3 y hy).2 (fun e => absurd e (hl₂ y hy).2) fun e => absurd e hab
  · exact op_op_eq_zero (h4 x hx).1 (fun e => absurd e hab) fun e => absurd e.symm (hl₁ x hx).1
  · exact op_op_eq_zero (h4 x hx).2.1 (fun _ => (h4 x hx).1) fun e => absurd e.symm (hl₁ x hx).1
  · exact op_op_eq_zero ((h4 x hx).2.2 y hy) (fun e => absurd e (hl₂ y hy).2) fun e => absurd e.symm (hl₁ x hx).1

variable (K) in
omit [DecidableEq I] in
/-- The sign for two odd matrix units is `-1`. -/
private theorem glSign_of_ne {a b c d : I} (h : p a ≠ p b) (h' : p c ≠ p d) : glSign K p (a, b) (c, d) = -1 := by
  unfold glSign
  dsimp only
  generalize p a = x at h ⊢
  generalize p b = y at h ⊢
  generalize p c = z at h' ⊢
  generalize p d = t at h' ⊢
  cases x <;> cases y <;> cases z <;> cases t <;> simp_all

variable [CharZero K]

/-- The square of an odd matrix unit `E_ba` is zero. -/
theorem op_op_self {a b : I} (h : p a ≠ p b) (v : J →₀ K) : ρ.op (b, a) (ρ.op (b, a) v) = 0 := by
  have hab : a ≠ b := fun e => h (e ▸ rfl)
  have h1 := ρ.op_op (b, a) (b, a) v
  dsimp only at h1
  rw [glSign_of_ne K h.symm h.symm, ite_eq_right hab, smul_zero, sub_zero, add_zero, neg_one_smul] at h1
  have h3 : (2 : K) • ρ.op (b, a) (ρ.op (b, a) v) = 0 := by
    rw [two_smul]
    nth_rw 1 [h1]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp h3).resolve_left two_ne_zero

variable {l₁ l₂ : List I} {a b : I} {w : I → ℤ} {v : J →₀ K}

/-- **Odd reflections.** Let `a`, `b` be neighbours of different parities, `a` before `b`, and `v` a highest vector of
the weight `w`. If `w_a + w_b ≠ 0`, then `E_ba v` is a highest vector of the weight `w - ε_a + ε_b` for the order in
which `a` and `b` are exchanged. -/
theorem IsHighest.swap_of_ne (hv : ρ.IsHighest (l₁ ++ a :: b :: l₂) w v) (ho : IsOrder (l₁ ++ a :: b :: l₂))
    (hab : p a ≠ p b) (hw : w a + w b ≠ 0) : ρ.IsHighest (l₁ ++ b :: a :: l₂)
      (fun c => w c + (if c = b then 1 else 0) - if c = a then 1 else 0) (ρ.op (b, a) v) := by
  obtain ⟨h1, h2⟩ := pairwise_iff_others.mp hv.raise
  -- `E_ab E_ba v = (E_aa + E_bb) v`
  have h3 : ρ.op (a, b) (ρ.op (b, a) v) = ((w a + w b : ℤ) : K) • v := by
    rw [op_op, h1, map_zero, smul_zero, zero_add, glSign_of_ne K hab hab.symm]
    simp only [ite_true]
    rw [hv.weight a, hv.weight b]
    push_cast
    module
  refine ⟨fun h => ?_, hv.weight.op fun c => rfl, pairwise_iff_others.mpr ⟨op_op_self hab v, others_swap
    (others_op ho h2)⟩⟩
  rw [h, map_zero] at h3
  exact smul_ne_zero (Int.cast_ne_zero.mpr hw) hv.ne_zero h3.symm

/-- **Odd reflections, the exceptional case.** Let `a`, `b` be neighbours of different parities, `a` before `b`, and `v`
a highest vector of the weight `w` of an irreducible representation. If `w_a + w_b = 0`, then `v` is also a highest
vector for the order in which `a` and `b` are exchanged. -/
theorem IsHighest.swap_of_ne' (hv : ρ.IsHighest (l₁ ++ a :: b :: l₂) w v) (hρ : ρ.IsIrreducible)
    (ho : IsOrder (l₁ ++ a :: b :: l₂)) (hab : p a ≠ p b) (hw : w a + w b = 0) :
    ρ.IsHighest (l₁ ++ b :: a :: l₂) w v := by
  obtain ⟨h1, h2⟩ := pairwise_iff_others.mp hv.raise
  refine ⟨hv.ne_zero, hv.weight, pairwise_iff_others.mpr ⟨?_, others_swap h2⟩⟩
  by_contra h0
  -- otherwise `E_ba v` is a highest vector for the old order, with a different weight
  have h3 : ρ.op (a, b) (ρ.op (b, a) v) = 0 := by
    have h5 : (w a : K) + w b = 0 := by exact_mod_cast hw
    rw [op_op, h1, map_zero, smul_zero, zero_add, glSign_of_ne K hab hab.symm]
    simp only [ite_true]
    rw [hv.weight a, hv.weight b, neg_one_smul, sub_neg_eq_add, ← add_smul, h5, zero_smul]
  have h4 : ρ.IsHighest (l₁ ++ a :: b :: l₂) (fun c => w c + (if c = b then 1 else 0) - if c = a then 1 else 0)
      (ρ.op (b, a) v) := ⟨h0, hv.weight.op fun c => rfl, pairwise_iff_others.mpr ⟨h3, others_op ho h2⟩⟩
  have h5 := congrFun (hv.unique hρ ho h4).1 a
  simp [ho.ne.1] at h5

/-- The vectors `E_ba^k v`, where `v` is a highest vector of the weight `w` and `a`, `b` are neighbours of the same
parity, `a` before `b`: all pairs of the order except `(a, b)` annihilate them, they have the weight
`w - k ε_a + k ε_b`, and `E_ab E_ba^(k+1) v = (k + 1)(w_a - w_b - k) E_ba^k v`. -/
private theorem pow_op (hv : ρ.IsHighest (l₁ ++ a :: b :: l₂) w v) (ho : IsOrder (l₁ ++ a :: b :: l₂))
    (hab : p a = p b) (k : ℕ) : Others (fun x y => ρ.op (x, y) ((ρ.op (b, a) ^ k) v) = 0) l₁ a b l₂ ∧
      ρ.HasWeight (fun c => w c + (if c = b then (k : ℤ) else 0) - if c = a then (k : ℤ) else 0)
        ((ρ.op (b, a) ^ k) v) ∧
      ρ.op (a, b) ((ρ.op (b, a) ^ (k + 1)) v) = ((k + 1) * (w a - w b - k) : K) • (ρ.op (b, a) ^ k) v := by
  have hne := ho.ne.1
  have h0 : glSign K p (a, b) (b, a) = 1 := by
    unfold glSign
    dsimp only
    rw [hab, Parity.add_self, Parity.koszulSign_even_left]
  have hs : ∀ n : ℕ, (ρ.op (b, a) ^ (n + 1)) v = ρ.op (b, a) ((ρ.op (b, a) ^ n) v) := fun n => by
    rw [pow_succ', mul_apply_eq_comp]
  obtain ⟨h1, h2⟩ := pairwise_iff_others.mp hv.raise
  induction k with
  | zero =>
    refine ⟨by simpa using h2, by simpa using hv.weight, ?_⟩
    rw [hs, pow_zero, one_apply_eq_self, op_op, h1, map_zero, smul_zero, zero_add, h0]
    simp only [ite_true]
    rw [hv.weight a, hv.weight b]
    push_cast
    module
  | succ k ih =>
    obtain ⟨h3, h4, h5⟩ := ih
    have h6 : ρ.HasWeight (fun c => w c + (if c = b then ((k + 1 : ℕ) : ℤ) else 0) -
        if c = a then ((k + 1 : ℕ) : ℤ) else 0) ((ρ.op (b, a) ^ (k + 1)) v) := by
      rw [hs]
      refine h4.op fun c => ?_
      split_ifs <;> push_cast <;> ring
    refine ⟨by rw [hs]; exact others_op ho h3, h6, ?_⟩
    rw [hs (k + 1), op_op, h5, h0]
    simp only [ite_true]
    rw [h6 a, h6 b, map_smul, ← hs]
    simp only [ite_true, ite_eq_right hne, ite_eq_right (Ne.symm hne)]
    push_cast
    module

/-- For neighbours `a`, `b` of the same parity the vector `E_ba^k v` is not zero, if `v` is a highest vector and
`w_a - w_b` is none of the numbers `0, …, k - 1`. -/
private theorem pow_op_ne_zero (hv : ρ.IsHighest (l₁ ++ a :: b :: l₂) w v) (ho : IsOrder (l₁ ++ a :: b :: l₂))
    (hab : p a = p b) (k : ℕ) (hk : ∀ n < k, w a - w b ≠ n) : (ρ.op (b, a) ^ k) v ≠ 0 := by
  induction k with
  | zero => simpa using hv.ne_zero
  | succ k ih =>
    intro h
    have h1 := (pow_op hv ho hab k).2.2
    rw [h, map_zero] at h1
    have h2 := (smul_eq_zero.mp h1.symm).resolve_right (ih fun n hn => hk n (Nat.lt_succ_of_lt hn))
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact Nat.cast_add_one_ne_zero k h3
    · exact hk k (Nat.lt_succ_self k) (by exact_mod_cast sub_eq_zero.mp h3)

/-- **Dominance.** If the basis is finite, the weight `w` of a highest vector satisfies `w_b ≤ w_a` for neighbours `a`,
`b` of the same parity, `a` before `b`. -/
theorem IsHighest.le_of_eq [Finite J] (hv : ρ.IsHighest (l₁ ++ a :: b :: l₂) w v)
    (ho : IsOrder (l₁ ++ a :: b :: l₂)) (hab : p a = p b) : w b ≤ w a := by
  by_contra h
  -- otherwise all powers `E_ba^k v` are different from zero, and there are infinitely many weights
  have h1 : ∀ k : ℕ, ∃ j, ρ.wt j = fun c => w c + (if c = b then (k : ℤ) else 0) - if c = a then (k : ℤ) else 0 :=
    fun k => by
      obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp (pow_op_ne_zero hv ho hab k fun n _ => by omega)
      exact ⟨j, hasWeight_iff.mp (pow_op hv ho hab k).2.1 j hj⟩
  choose f hf using h1
  refine not_injective_infinite_finite f fun k k' h2 => ?_
  have h3 := congrFun ((hf k).symm.trans ((congrArg ρ.wt h2).trans (hf k'))) a
  simp only [ite_true, ite_eq_right ho.ne.1] at h3
  omega

/-- **Highest vectors and exchange of neighbours of the same parity.** Let `a`, `b` be neighbours of the same parity,
`a` before `b`, and `v` a highest vector of the weight `w` of an irreducible representation, with `w_a = w_b + m`,
`m ≥ 0`. Then `E_ba^(m+1) v = 0`, and `E_ba^m v` is a highest vector of the weight `w - m ε_a + m ε_b` for the order in
which `a` and `b` are exchanged. -/
theorem IsHighest.swap_of_eq (hv : ρ.IsHighest (l₁ ++ a :: b :: l₂) w v) (hρ : ρ.IsIrreducible)
    (ho : IsOrder (l₁ ++ a :: b :: l₂)) (hab : p a = p b) {m : ℕ} (hm : w a = w b + m) :
    (ρ.op (b, a) ^ (m + 1)) v = 0 ∧ ρ.IsHighest (l₁ ++ b :: a :: l₂)
      (fun c => w c + (if c = b then (m : ℤ) else 0) - if c = a then (m : ℤ) else 0) ((ρ.op (b, a) ^ m) v) := by
  have hne := ho.ne.1
  have h1 : (ρ.op (b, a) ^ (m + 1)) v = 0 := by
    by_contra h0
    -- otherwise this is a highest vector for the old order, with a different weight
    obtain ⟨h2, h3, -⟩ := pow_op hv ho hab (m + 1)
    have h4 := (pow_op hv ho hab m).2.2
    have h5 : (w a : K) - w b - m = 0 := by rw [hm]; push_cast; ring
    rw [h5, mul_zero, zero_smul] at h4
    have h6 := congrFun (hv.unique hρ ho ⟨h0, h3, pairwise_iff_others.mpr ⟨h4, h2⟩⟩).1 a
    simp only [ite_true, ite_eq_right hne] at h6
    push_cast at h6
    omega
  obtain ⟨h2, h3, -⟩ := pow_op hv ho hab m
  refine ⟨h1, pow_op_ne_zero hv ho hab m (fun n hn => by omega), h3, pairwise_iff_others.mpr ⟨?_, others_swap h2⟩⟩
  rw [← mul_apply_eq_comp, ← pow_succ']
  exact h1

/-! ### Representations labelled by Young diagrams -/

omit [CharZero K]

variable (ρ) in
/-- **Representations of covariant type `l`**, for a Young diagram `l`: the representation is irreducible, and for one
order `o` of the indices it has a highest vector whose weight is the reading of `l` along `o`. Nothing of the diagram is
left after the last index. By `IsCovariant.exists_isHighest` this holds for every order. If all even indices come before
all odd indices, the values of the weight are the lengths of the first rows, for the even indices, and the numbers of
the cells of the columns below these rows, for the odd indices. Up to a shift of the parities, the representations of
covariant types are the irreducible subrepresentations of the tensor powers of the defining representation (see
`Representations.TensorPowers` and `tensorPower_exists_isSumCovariant`). -/
def IsCovariant (l : YoungDiagram) : Prop :=
  ρ.IsIrreducible ∧ ∃ o, IsOrder o ∧ diagramRest p l o = ⊥ ∧ ∃ v, ρ.IsHighest o (fun i => diagramReading p l o i) v

variable (ρ) in
/-- **Representations of contravariant type `l`**, for a Young diagram `l`: the representation is irreducible, and for
one order `o` of the indices it has a lowest vector whose weight is minus the reading of `l` along `o`. Nothing of the
diagram is left after the last index. By `IsContravariant.exists_isLowest` this holds for every order. Up to a shift of
the parities, these are the irreducible subrepresentations of the tensor powers of the dual of the defining
representation. -/
def IsContravariant (l : YoungDiagram) : Prop :=
  ρ.IsIrreducible ∧ ∃ o, IsOrder o ∧ diagramRest p l o = ⊥ ∧ ∃ v,
    ρ.IsLowest o (fun i => -(diagramReading p l o i : ℤ)) v

variable [CharZero K]

/-- The readings along two orders that differ by an exchange of the neighbours `a` and `b`: the values at `a` and `b`
are given by the diagram that is left before these indices, and the other values do not change. -/
private theorem reading_swap (ho : IsOrder (l₁ ++ a :: b :: l₂)) (l : YoungDiagram) :
    diagramReading p l (l₁ ++ a :: b :: l₂) a = firstLen (p a) (diagramRest p l l₁) ∧
    diagramReading p l (l₁ ++ a :: b :: l₂) b = firstLen (p b) (diagramStrip (p a) (diagramRest p l l₁)) ∧
    ∀ c, c ≠ a → c ≠ b → diagramReading p l (l₁ ++ a :: b :: l₂) c = diagramReading p l (l₁ ++ b :: a :: l₂) c := by
  obtain ⟨hab, hl₁, -⟩ := ho.ne
  have ha : a ∉ l₁ := fun h => (hl₁ a h).1 rfl
  have hb : b ∉ l₁ := fun h => (hl₁ b h).2 rfl
  refine ⟨by rw [diagramReading_append_right p ha, diagramReading_cons_self], by
    rw [diagramReading_append_right p hb, diagramReading_cons_of_ne p hab.symm, diagramReading_cons_self],
      fun c hca hcb => ?_⟩
  by_cases hc : c ∈ l₁
  · rw [diagramReading_append_left p hc, diagramReading_append_left p hc]
  · rw [diagramReading_append_right p hc, diagramReading_append_right p hc, diagramReading_cons_of_ne p hca,
      diagramReading_cons_of_ne p hcb, diagramReading_cons_of_ne p hcb, diagramReading_cons_of_ne p hca,
        diagramStrip_diagramStrip]

/-- **Theorem on orders and readings.** A representation of covariant type `l` has for every order `o` of the indices a
highest vector whose weight is the reading of `l` along `o`, and nothing of `l` is left after the last index. -/
theorem IsCovariant.exists_isHighest {l : YoungDiagram} (h : ρ.IsCovariant l) {o : List I} (ho : IsOrder o) :
    diagramRest p l o = ⊥ ∧ ∃ v, ρ.IsHighest o (fun i => diagramReading p l o i) v := by
  obtain ⟨hρ, o₀, ho₀, h0, h1⟩ := h
  refine ⟨by rw [← h0]; exact diagramRest_perm p (ho.perm ho₀) l, ?_⟩
  refine (perm_induction (P := fun o => IsOrder o ∧ ∃ v, ρ.IsHighest o (fun i => diagramReading p l o i) v) ?_
    (ho₀.perm ho)
    ⟨ho₀, h1⟩).2
  rintro l₁ a b l₂ ⟨ho, v, hv⟩
  refine ⟨ho.swap, ?_⟩
  have hne := ho.ne.1
  obtain ⟨h2, h3, h4⟩ := reading_swap (p := p) ho l
  obtain ⟨h5, h6, -⟩ := reading_swap (p := p) ho.swap l
  by_cases hab : p a = p b
  · -- neighbours of the same parity
    have h7 := firstLen_diagramStrip_le (p b) (diagramRest p l l₁)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h7
    rw [hab] at h2 h3 h6
    obtain ⟨-, h8⟩ := hv.swap_of_eq hρ ho hab (m := m) (by rw [h2, h3, hm]; push_cast; ring)
    refine ⟨_, h8.ne_zero, ?_, h8.raise⟩
    convert h8.weight using 1
    funext c
    by_cases hca : c = a
    · subst hca
      rw [h6, h2, ite_eq_right hne, ite_eq_left rfl]
      omega
    · by_cases hcb : c = b
      · subst hcb
        rw [h5, h3, ite_eq_right hca, ite_eq_left rfl]
        omega
      · rw [← h4 c hca hcb, ite_eq_right hca, ite_eq_right hcb, add_zero, sub_zero]
  · -- neighbours of different parities
    rw [firstLen_diagramStrip_of_ne hab] at h3
    rw [firstLen_diagramStrip_of_ne (Ne.symm hab)] at h6
    by_cases hl : diagramRest p l l₁ = ⊥
    · rw [hl, firstLen_eq_zero_iff.mpr rfl] at h2 h3 h5 h6
      have h8 := hv.swap_of_ne' hρ ho hab (by rw [h2, h3]; rfl)
      refine ⟨_, h8.ne_zero, ?_, h8.raise⟩
      convert h8.weight using 1
      funext c
      by_cases hca : c = a
      · subst hca
        rw [h6, h2]
      · by_cases hcb : c = b
        · subst hcb
          rw [h5, h3]
        · rw [← h4 c hca hcb]
    · have h7 : firstLen (p a) (diagramRest p l l₁) ≠ 0 := fun h => hl (firstLen_eq_zero_iff.mp h)
      have h7' : firstLen (p b) (diagramRest p l l₁) ≠ 0 := fun h => hl (firstLen_eq_zero_iff.mp h)
      have h8 := hv.swap_of_ne ho hab (by rw [h2, h3]; omega)
      refine ⟨_, h8.ne_zero, ?_, h8.raise⟩
      convert h8.weight using 1
      funext c
      by_cases hca : c = a
      · subst hca
        rw [h6, h2, ite_eq_right hne, ite_eq_left rfl]
        omega
      · by_cases hcb : c = b
        · subst hcb
          rw [h5, h3, ite_eq_right hca, ite_eq_left rfl]
          omega
        · rw [← h4 c hca hcb, ite_eq_right hca, ite_eq_right hcb, add_zero, sub_zero]

end GlRep

end VertexAlgebraTools
