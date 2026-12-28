module

public import W1Infinity.BRST.Cohomology.ModuleSigns
public import W1Infinity.VertexAlgebra.Basic

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Skew products and locality for the square-zero extension

Let a vertex superalgebra `V` act on a module `N` with sign operator `σ` and translation `T`.
Skew symmetry prescribes the products of elements of `N` with elements of `V` in terms of the module action.
The mixed locality relation `act_skewProd_locality` follows from weak associativity of that action.
The even part of an operator implementing translations still implements them (`ModuleSign.evenPart`).

*Proof.* Write `Θg(l) = ∑_{i ≥ 0} (-1)^{l+i+1}/i! T^i g(l + i)` for a sequence `g` of vectors of `N` that vanishes for
large indices (`skewSum`). For homogeneous `x` and `b` the product `x₍ₙ₎b` is `(-1)^{|x||b|} Θg(n)` with
`g(l) = b₍ₗ₎x` (`skewProd_of_homog`). The products of two elements of `N` vanish. The axioms other than locality follow
from this formula and from `[T, a₍ₙ₎] = -n a₍ₙ₋₁₎`: `T` applied to a skew sum is the skew sum of `Tg`
(`skewSum_apply_T`), and `Θ(Tg)(n) + Θ(l ↦ l g(l - 1))(n) = -n Θg(n - 1)` (`skewSum_T_left`).

Locality of two elements of `V`, on `V` and on `N`, is the Borcherds identity with the index `k` at least the order of
truncation (`act_locality`). For `a ∈ V` and `x ∈ N` the relation `[T, a₍ₖ₎] = -k a₍ₖ₋₁₎` moves `a₍ₖ₎` through the
powers of `T` (`act_pow`), so a mode of `a` acting on a skew sum is a combination of skew sums (`act_skewSum`); this is
the formula `e^{-wT}Y(a, z)e^{wT} = Y(a, z - w)`. After this step both terms of the locality relation are skew sums of
the two sides of the weak associativity of the module, the Borcherds identity with the first index `L` at least the
order of truncation of `a` on `x` (`act_weak_assoc`), and a Chu–Vandermonde identity (`weak_assoc_binom_sum`) collects
the coefficients (`mixed_locality_core`). The locality of `x` and `a` follows by exchanging the two vectors
(`locality_swap`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Cohomology

open W1Infinity.VOA VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

/-! ### Sums over triangles and finite ranges -/

section Sums

variable {M : Type*} [AddCommMonoid M]

/-- A sum over a range does not change if it is extended by terms that vanish. -/
private theorem sum_range_extend {f : ℕ → M} {a b : ℕ} (hab : a ≤ b) (h : ∀ j, a ≤ j → f j = 0) :
    ∑ j ∈ Finset.range b, f j = ∑ j ∈ Finset.range a, f j :=
  (Finset.sum_subset (Finset.range_mono hab) fun j _ hj => h j (by simpa using hj)).symm

/-- **A sum over a triangle** in two orders: the pairs `i ≤ s < n` are the pairs `(i, i + t)` with `t < n - i`. -/
private theorem sum_range_triangle (n : ℕ) (G : ℕ → ℕ → M) :
    ∑ s ∈ Finset.range n, ∑ i ∈ Finset.range (s + 1), G s i =
      ∑ i ∈ Finset.range n, ∑ t ∈ Finset.range (n - i), G (i + t) i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun i => ∑ t ∈ Finset.range (n + 1 - i), G (i + t) i),
      Nat.add_sub_cancel_left, Finset.sum_range_one, add_zero, Finset.sum_range_succ (G n), ← add_assoc,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < n := Finset.mem_range.mp hi
    rw [show n + 1 - i = n - i + 1 by omega, Finset.sum_range_succ, show i + (n - i) = n by omega]

end Sums

section Construction

variable {R V N : Type*} [Field R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]
  [AddCommGroup N] [Module R N] (S : VertexSuperModule R V N) (σ : ModuleSign S) (TN : Module.End R N)

/-- The parity projections of `N` defined by the sign operator: `x ↦ (x ± σx)/2`. -/
def signProj : Parity → (N →ₗ[R] N)
  | .even => (1 / 2 : R) • (LinearMap.id + σ.sign)
  | .odd => (1 / 2 : R) • (LinearMap.id - σ.sign)

/-- One term of the skew-symmetry operator, for the parities `p` of `x` and `q` of `b`. -/
def skewTerm (n : ℤ) (p q : Parity) (x : N) (b : V) : N :=
  Parity.koszulSign R p q • finiteSum (fun i : ℕ =>
    ((-1 : R) ^ ((n + i + 1).natAbs) * W1Infinity.Algebra.invFact R i) •
      (TN ^ i) (S.act (n + i) (proj (𝕜 := R) q b) (signProj S σ p x)))

/-! ### The parity projections -/

/-- The even projection is `x ↦ (x + σx)/2`. -/
theorem signProj_even_apply (x : N) : signProj S σ .even x = (1 / 2 : R) • (x + σ.sign x) := rfl

/-- The odd projection is `x ↦ (x - σx)/2`. -/
theorem signProj_odd_apply (x : N) : signProj S σ .odd x = (1 / 2 : R) • (x - σ.sign x) := rfl

/-- The two parity projections add up to the identity. -/
theorem signProj_add (x : N) : signProj S σ .even x + signProj S σ .odd x = x := by
  have : CharZero R := algebraRat.charZero R
  rw [signProj_even_apply, signProj_odd_apply]
  module

/-- The sign operator acts on the image of the parity projection for `p` by the sign `(-1)^p`. -/
theorem sign_signProj (p : Parity) (x : N) :
    σ.sign (signProj S σ p x) = Parity.koszulSign R p .odd • signProj S σ p x := by
  cases p
  · rw [signProj_even_apply, map_smul, map_add, σ.sign_sign, Parity.koszulSign_even_left, one_smul, add_comm]
  · rw [signProj_odd_apply, map_smul, map_sub, σ.sign_sign, Parity.koszulSign_odd_odd]
    module

/-- **The parity projections are orthogonal idempotents.** -/
theorem signProj_comp (p q : Parity) (x : N) :
    signProj S σ p (signProj S σ q x) = if p = q then signProj S σ p x else 0 := by
  have : CharZero R := algebraRat.charZero R
  cases p <;> cases q <;>
    simp only [signProj_even_apply, signProj_odd_apply, map_add, map_sub, map_smul, σ.sign_sign, ite_true,
      reduceCtorEq, ite_false] <;> module

/-- A vector `x` with `σx = (-1)^p x` is fixed by the parity projection for `p`. -/
theorem signProj_of_sign {p : Parity} {x : N} (h : σ.sign x = Parity.koszulSign R p .odd • x) :
    signProj S σ p x = x := by
  have : CharZero R := algebraRat.charZero R
  cases p
  · rw [signProj_even_apply, h, Parity.koszulSign_even_left, one_smul]
    module
  · rw [signProj_odd_apply, h, Parity.koszulSign_odd_odd]
    module

/-- A vector of the parity `q` is annihilated by the parity projection for `p ≠ q`. -/
theorem signProj_eq_zero {p q : Parity} (hpq : p ≠ q) {x : N} (hx : signProj S σ q x = x) :
    signProj S σ p x = 0 := by
  rw [← hx, signProj_comp, ite_eq_right hpq]

/-- The vector `σx` of a vector `x` of the parity `q` is `(-1)^q x`. -/
theorem sign_of_signProj {q : Parity} {x : N} (hx : signProj S σ q x = x) :
    σ.sign x = Parity.koszulSign R q .odd • x := by
  conv_lhs => rw [← hx]
  rw [sign_signProj, hx]

/-- **The modes of a homogeneous vector of `V` map homogeneous vectors of `N` to homogeneous vectors**: the parity of
`a₍ₙ₎y` is `|a| + |y|`. -/
theorem signProj_act {p q : Parity} {a : V} (ha : proj (𝕜 := R) p a = a) {y : N} (hy : signProj S σ q y = y)
    (n : ℤ) : signProj S σ (p + q) (S.act n a y) = S.act n a y := by
  refine signProj_of_sign S σ ?_
  rw [σ.sign_act n ha, sign_of_signProj S σ hy, map_smul, smul_smul, Parity.koszulSign_add_left]

/-- An operator that commutes with `σ` commutes with the parity projections. -/
theorem signProj_comm {f : Module.End R N} (hf : ∀ x, σ.sign (f x) = f (σ.sign x)) (p : Parity) (x : N) :
    signProj S σ p (f x) = f (signProj S σ p x) := by
  cases p
  · rw [signProj_even_apply, signProj_even_apply, hf, map_smul, map_add]
  · rw [signProj_odd_apply, signProj_odd_apply, hf, map_smul, map_sub]

/-! ### The even part of an operator -/

variable {S} in
/-- **The even part** `(f + σfσ)/2` of an operator `f` on the module. It commutes with the sign operator `σ`
(`ModuleSign.sign_evenPart`), and it is `f` if `f` commutes with `σ` (`ModuleSign.evenPart_eq_self`). -/
def ModuleSign.evenPart (f : Module.End R N) : Module.End R N := (1 / 2 : R) • (f + σ.sign ∘ₗ f ∘ₗ σ.sign)

variable {S} in
/-- The value of the even part of an operator. -/
theorem ModuleSign.evenPart_apply (f : Module.End R N) (x : N) :
    σ.evenPart f x = (1 / 2 : R) • (f x + σ.sign (f (σ.sign x))) := rfl

variable {S} in
/-- **The even part of an operator commutes with the sign operator.** -/
theorem ModuleSign.sign_evenPart (f : Module.End R N) (x : N) : σ.sign (σ.evenPart f x) = σ.evenPart f (σ.sign x) := by
  rw [σ.evenPart_apply, σ.evenPart_apply, map_smul, map_add, σ.sign_sign, σ.sign_sign, add_comm]

variable {S} in
/-- **The even part of an operator that commutes with the sign operator is the operator.** -/
theorem ModuleSign.evenPart_eq_self {f : Module.End R N} (hf : ∀ x, σ.sign (f x) = f (σ.sign x)) (x : N) :
    σ.evenPart f x = f x := by
  have : CharZero R := algebraRat.charZero R
  rw [σ.evenPart_apply, hf, σ.sign_sign]
  module

/-- **The even part has the same commutator with the modes**: if `[T_N, a₍ₙ₎] = -n a₍ₙ₋₁₎`, then the even part of
`T_N` has the same property. -/
theorem ModuleSign.evenPart_act
    (hT : ∀ (n : ℤ) (a : V) (x : N), TN (S.act n a x) = S.act n a (TN x) - (n : R) • S.act (n - 1) a x)
    (n : ℤ) (a : V) (x : N) :
    σ.evenPart TN (S.act n a x) = S.act n a (σ.evenPart TN x) - (n : R) • S.act (n - 1) a x := by
  have : CharZero R := algebraRat.charZero R
  -- for a homogeneous vector the signs of the two conjugations cancel
  have key : ∀ (p : Parity) (b : V), proj (𝕜 := R) p b = b →
      σ.evenPart TN (S.act n b x) = S.act n b (σ.evenPart TN x) - (n : R) • S.act (n - 1) b x := by
    intro p b hb
    simp only [σ.evenPart_apply, σ.sign_act n hb, σ.sign_act (n - 1) hb, map_smul, map_sub, map_add, hT,
      σ.sign_sign, smul_smul]
    cases p <;> simp only [Parity.koszulSign_even_left, Parity.koszulSign_odd_odd] <;> module
  rw [← proj_add (𝕜 := R) a]
  simp only [map_add, LinearMap.add_apply, key _ _ (proj_self (𝕜 := R) _ a)]
  module

/-! ### Skew sums -/

/-- **The skew sum** `Θg(l) = ∑_{i ≥ 0} (-1)^{l+i+1}/i! T^i g(l + i)` of a sequence `g` of vectors of `N`. For the
sequence `g(l) = b₍ₗ₎x` it is the skew-symmetry operator `x₍ₗ₎b`, up to the sign `(-1)^{|x||b|}`
(`skewProd_of_homog`). -/
def skewSum (g : ℤ → N) (l : ℤ) : N :=
  finiteSum fun i : ℕ => (intSign R (l + i + 1) * W1Infinity.Algebra.invFact R i) • (TN ^ i) (g (l + i))

omit [Algebra ℚ R] in
/-- The sign `(-1)^{|k|}` of an integer `k` is `intSign k`. -/
theorem neg_one_pow_natAbs (k : ℤ) : (-1 : R) ^ k.natAbs = intSign R k := by
  unfold intSign
  rcases Int.even_or_odd k with h | h
  · rw [ite_eq_left (Int.even_iff.mp h), (Int.natAbs_even.mpr h).neg_one_pow]
  · rw [ite_eq_right (by have := Int.odd_iff.mp h; omega), (Int.natAbs_odd.mpr h).neg_one_pow]

/-- **The terms of the skew-symmetry operator are skew sums.** -/
theorem skewTerm_eq (n : ℤ) (p q : Parity) (x : N) (b : V) :
    skewTerm S σ TN n p q x b =
      Parity.koszulSign R p q • skewSum TN (fun l => S.act l (proj (𝕜 := R) q b) (signProj S σ p x)) n := by
  rw [skewTerm, skewSum]
  congr 1
  exact finiteSum_congr fun i => by rw [neg_one_pow_natAbs]

variable {TN}

/-- A skew sum is a finite sum, over any range that reaches the vanishing of the sequence. -/
theorem skewSum_eq_sum {g : ℤ → N} {B : ℤ} (hg : ∀ l, B ≤ l → g l = 0) {l : ℤ} {M : ℕ} (hM : B ≤ l + M) :
    skewSum TN g l = ∑ i ∈ Finset.range M,
      (intSign R (l + i + 1) * W1Infinity.Algebra.invFact R i) • (TN ^ i) (g (l + i)) :=
  finiteSum_eq_sum_range fun i hi => by rw [hg _ (by omega), map_zero, smul_zero]

/-- A skew sum at the index `l` depends only on the values of the sequence at the indices `≥ l`. -/
theorem skewSum_congr {g h : ℤ → N} {l : ℤ} (hgh : ∀ l', l ≤ l' → g l' = h l') : skewSum TN g l = skewSum TN h l :=
  finiteSum_congr fun i => by rw [hgh _ (by omega)]

/-- A skew sum vanishes if the sequence vanishes from the index on. -/
theorem skewSum_eq_zero {g : ℤ → N} {l : ℤ} (hg : ∀ l', l ≤ l' → g l' = 0) : skewSum TN g l = 0 :=
  finiteSum_eq_zero fun i => by rw [hg _ (by omega), map_zero, smul_zero]

/-- Skew sums are additive in the sequence. -/
theorem skewSum_add {g h : ℤ → N} {B : ℤ} (hg : ∀ l, B ≤ l → g l = 0) (hh : ∀ l, B ≤ l → h l = 0) (l : ℤ) :
    skewSum TN (fun l' => g l' + h l') l = skewSum TN g l + skewSum TN h l := by
  have hM : B ≤ l + ((B - l).toNat : ℕ) := by omega
  rw [skewSum_eq_sum (fun l' hl' => by rw [hg l' hl', hh l' hl', add_zero]) hM, skewSum_eq_sum hg hM,
    skewSum_eq_sum hh hM, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [map_add, smul_add]

/-- Skew sums are homogeneous in the sequence. -/
theorem skewSum_smul {g : ℤ → N} {B : ℤ} (hg : ∀ l, B ≤ l → g l = 0) (c : R) (l : ℤ) :
    skewSum TN (fun l' => c • g l') l = c • skewSum TN g l := by
  have hM : B ≤ l + ((B - l).toNat : ℕ) := by omega
  rw [skewSum_eq_sum (fun l' hl' => by rw [hg l' hl', smul_zero]) hM, skewSum_eq_sum hg hM, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_comm]

/-- Skew sums commute with finite sums of sequences. -/
theorem skewSum_sum {ι : Type*} (s : Finset ι) {g : ι → ℤ → N} {B : ℤ} (hg : ∀ j ∈ s, ∀ l, B ≤ l → g j l = 0)
    (l : ℤ) : skewSum TN (fun l' => ∑ j ∈ s, g j l') l = ∑ j ∈ s, skewSum TN (g j) l := by
  have hM : B ≤ l + ((B - l).toNat : ℕ) := by omega
  rw [skewSum_eq_sum (fun l' hl' => Finset.sum_eq_zero fun j hj => hg j hj l' hl') hM,
    Finset.sum_congr rfl fun j hj => skewSum_eq_sum (hg j hj) hM, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by rw [map_sum, Finset.smul_sum]

/-- **Shifting the index of a skew sum** `Θ` (`skewSum`): `Θg(l + j) = (-1)^j Θ(g(· + j))(l)`. -/
theorem skewSum_shift {g : ℤ → N} {B : ℤ} (hg : ∀ l, B ≤ l → g l = 0) (l : ℤ) (j : ℕ) :
    skewSum TN g (l + j) = (-1 : R) ^ j • skewSum TN (fun l' => g (l' + j)) l := by
  have hM : B ≤ l + ((B - l).toNat : ℕ) := by omega
  rw [skewSum_eq_sum hg (l := l + j) (M := (B - l).toNat) (by omega),
    skewSum_eq_sum (B := B) (fun l' hl' => hg _ (by omega)) hM, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, show l + (j : ℤ) + (i : ℤ) + 1 = (j : ℤ) + (l + i + 1) by ring, intSign_add, intSign_natCast,
    show l + (j : ℤ) + (i : ℤ) = l + i + j by ring, mul_assoc]

/-- **The operator `T` acting on a skew sum** is the skew sum of the sequence `T g`. -/
theorem skewSum_apply_T {g : ℤ → N} {B : ℤ} (hg : ∀ l, B ≤ l → g l = 0) (l : ℤ) :
    TN (skewSum TN g l) = skewSum TN (fun l' => TN (g l')) l := by
  have hM : B ≤ l + ((B - l).toNat : ℕ) := by omega
  rw [skewSum_eq_sum hg hM, skewSum_eq_sum (fun l' hl' => by rw [hg l' hl', map_zero]) hM, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, ← mul_apply_eq_comp TN, ← pow_succ', pow_succ, mul_apply_eq_comp]

/-! ### The skew-symmetry operator -/

variable (TN)

/-- The sequence `l ↦ b₍ₗ₎x` vanishes for large `l`. -/
theorem exists_act_eq_zero (b : V) (x : N) : ∃ B : ℤ, ∀ l, B ≤ l → S.act l b x = 0 := by
  obtain ⟨K, hK⟩ := S.truncation b x
  exact ⟨K, hK⟩

/-- The skew sums of the sequences `l ↦ b₍ₗ₎x` are additive. -/
theorem skewSum_act_add (b b' : V) (x x' : N) (n : ℤ) :
    skewSum TN (fun l => S.act l b x + S.act l b' x') n =
      skewSum TN (fun l => S.act l b x) n + skewSum TN (fun l => S.act l b' x') n := by
  obtain ⟨B₁, h₁⟩ := exists_act_eq_zero S b x
  obtain ⟨B₂, h₂⟩ := exists_act_eq_zero S b' x'
  exact skewSum_add (B := max B₁ B₂) (fun l hl => h₁ l (le_of_max_le_left hl))
    (fun l hl => h₂ l (le_of_max_le_right hl)) n

/-- The skew sums of the sequences `l ↦ b₍ₗ₎x` are homogeneous. -/
theorem skewSum_act_smul (c : R) (b : V) (x : N) (n : ℤ) :
    skewSum TN (fun l => c • S.act l b x) n = c • skewSum TN (fun l => S.act l b x) n := by
  obtain ⟨B, h⟩ := exists_act_eq_zero S b x
  exact skewSum_smul h c n

/-- The terms of the skew-symmetry operator are additive in the vector of `V`. -/
theorem skewTerm_add_right (n : ℤ) (p q : Parity) (x : N) (b b' : V) :
    skewTerm S σ TN n p q x (b + b') = skewTerm S σ TN n p q x b + skewTerm S σ TN n p q x b' := by
  rw [skewTerm_eq, skewTerm_eq, skewTerm_eq, ← smul_add, ← skewSum_act_add]
  congr 2
  funext l
  rw [map_add, map_add, LinearMap.add_apply]

/-- The terms of the skew-symmetry operator are homogeneous in the vector of `V`. -/
theorem skewTerm_smul_right (n : ℤ) (p q : Parity) (x : N) (c : R) (b : V) :
    skewTerm S σ TN n p q x (c • b) = c • skewTerm S σ TN n p q x b := by
  rw [skewTerm_eq, skewTerm_eq, smul_comm c, ← skewSum_act_smul S TN c]
  congr 2
  funext l
  rw [map_smul, map_smul, LinearMap.smul_apply]

/-- The terms of the skew-symmetry operator are additive in the vector of `N`. -/
theorem skewTerm_add_left (n : ℤ) (p q : Parity) (x x' : N) (b : V) :
    skewTerm S σ TN n p q (x + x') b = skewTerm S σ TN n p q x b + skewTerm S σ TN n p q x' b := by
  rw [skewTerm_eq, skewTerm_eq, skewTerm_eq, ← smul_add, ← skewSum_act_add]
  congr 2
  funext l
  rw [map_add, map_add]

/-- The terms of the skew-symmetry operator are homogeneous in the vector of `N`. -/
theorem skewTerm_smul_left (n : ℤ) (p q : Parity) (c : R) (x : N) (b : V) :
    skewTerm S σ TN n p q (c • x) b = c • skewTerm S σ TN n p q x b := by
  rw [skewTerm_eq, skewTerm_eq, smul_comm c, ← skewSum_act_smul S TN c]
  congr 2
  funext l
  rw [map_smul, map_smul]

/-- The skew-symmetry operator `x₍ₙ₎b ∈ N` for `x ∈ N`, `b ∈ V`. -/
def skewProd (n : ℤ) : N →ₗ[R] V →ₗ[R] N where
  toFun x :=
    { toFun := fun b => skewTerm S σ TN n .even .even x b + skewTerm S σ TN n .even .odd x b +
        skewTerm S σ TN n .odd .even x b + skewTerm S σ TN n .odd .odd x b
      map_add' := fun b b' => by simp only [skewTerm_add_right]; abel
      map_smul' := fun c b => by simp only [skewTerm_smul_right, RingHom.id_apply, smul_add] }
  map_add' := fun x x' => LinearMap.ext fun b => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, skewTerm_add_left]; abel
  map_smul' := fun c x => LinearMap.ext fun b => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, skewTerm_smul_left, RingHom.id_apply, smul_add]

/-- The skew-symmetry operator is the sum of its four terms. -/
theorem skewProd_apply (n : ℤ) (x : N) (b : V) :
    skewProd S σ TN n x b = skewTerm S σ TN n .even .even x b + skewTerm S σ TN n .even .odd x b +
      skewTerm S σ TN n .odd .even x b + skewTerm S σ TN n .odd .odd x b := rfl

/-- **The skew-symmetry operator on homogeneous vectors**: `x₍ₙ₎b = (-1)^{|x||b|} Θ(l ↦ b₍ₗ₎x)(n)` with the skew sum
`Θ` (`skewSum`). -/
theorem skewProd_of_homog {q r : Parity} {x : N} (hx : signProj S σ q x = x) {b : V}
    (hb : proj (𝕜 := R) r b = b) (n : ℤ) :
    skewProd S σ TN n x b = Parity.koszulSign R q r • skewSum TN (fun l => S.act l b x) n := by
  have h : ∀ p p', skewTerm S σ TN n p p' x b =
      if p = q ∧ p' = r then Parity.koszulSign R q r • skewSum TN (fun l => S.act l b x) n else 0 := by
    intro p p'
    split_ifs with hpp
    · obtain ⟨rfl, rfl⟩ := hpp
      rw [skewTerm_eq, hb, hx]
    · rw [skewTerm_eq, skewSum_eq_zero (fun l' _ => ?_), smul_zero]
      rcases not_and_or.mp hpp with h | h
      · rw [signProj_eq_zero S σ h hx, map_zero]
      · rw [proj_eq_zero_of_homog h hb, map_zero, LinearMap.zero_apply]
  rw [skewProd_apply, h, h, h, h]
  cases q <;> cases r <;> simp

/-- The terms of the skew-symmetry operator vanish for large indices. -/
theorem exists_skewTerm_eq_zero (p q : Parity) (x : N) (b : V) :
    ∃ K : ℕ, ∀ n : ℤ, (K : ℤ) ≤ n → skewTerm S σ TN n p q x b = 0 := by
  obtain ⟨K, hK⟩ := S.truncation (proj (𝕜 := R) q b) (signProj S σ p x)
  exact ⟨K, fun n hn => by rw [skewTerm_eq, skewSum_eq_zero (fun l hl => hK l (by omega)), smul_zero]⟩

/-- **Truncation of the skew-symmetry operator**: `x₍ₙ₎b = 0` for large `n`. -/
theorem exists_skewProd_eq_zero (x : N) (b : V) : ∃ K : ℕ, ∀ n : ℤ, (K : ℤ) ≤ n → skewProd S σ TN n x b = 0 := by
  obtain ⟨K₁, h₁⟩ := exists_skewTerm_eq_zero S σ TN .even .even x b
  obtain ⟨K₂, h₂⟩ := exists_skewTerm_eq_zero S σ TN .even .odd x b
  obtain ⟨K₃, h₃⟩ := exists_skewTerm_eq_zero S σ TN .odd .even x b
  obtain ⟨K₄, h₄⟩ := exists_skewTerm_eq_zero S σ TN .odd .odd x b
  refine ⟨max (max K₁ K₂) (max K₃ K₄), fun n hn => ?_⟩
  rw [skewProd_apply, h₁ n (by omega), h₂ n (by omega), h₃ n (by omega), h₄ n (by omega)]
  simp

/-- The skew sum of the sequence `l ↦ |0⟩₍ₗ₎y` at the index `-1` is `y`. -/
theorem skewSum_vac (y : N) : skewSum TN (fun l => S.act l (vac (𝕜 := R)) y) (-1) = y := by
  rw [skewSum, finiteSum_eq_single 0 fun i hi => by rw [S.vac_ne _ _ (by omega), map_zero, smul_zero]]
  simp [S.vac_neg_one, W1Infinity.Algebra.invFact]

/-- **The vacuum on the right of the skew-symmetry operator**: `x₍₋₁₎|0⟩ = x`. -/
theorem skewProd_vac_neg_one (x : N) : skewProd S σ TN (-1) x (vac (𝕜 := R)) = x := by
  have h0 : ∀ p, skewTerm S σ TN (-1) p .odd x (vac (𝕜 := R)) = 0 := fun p => by
    rw [skewTerm_eq, proj_odd_vac, skewSum_eq_zero (fun l _ => by rw [map_zero, LinearMap.zero_apply]), smul_zero]
  have h1 : ∀ p, skewTerm S σ TN (-1) p .even x (vac (𝕜 := R)) = signProj S σ p x := fun p => by
    rw [skewTerm_eq, proj_vac, skewSum_vac, Parity.koszulSign_even_right, one_smul]
  rw [skewProd_apply, h0, h0, h1, h1, add_zero, add_zero, signProj_add]

/-- **The vacuum on the right of the skew-symmetry operator**: `x₍ₙ₎|0⟩ = 0` for `n ≥ 0`. -/
theorem skewProd_vac_nonneg {n : ℤ} (hn : 0 ≤ n) (x : N) : skewProd S σ TN n x (vac (𝕜 := R)) = 0 := by
  have h : ∀ p q, skewTerm S σ TN n p q x (vac (𝕜 := R)) = 0 := fun p q => by
    rw [skewTerm_eq, skewSum_eq_zero (fun l hl => ?_), smul_zero]
    cases q
    · rw [proj_vac, S.vac_ne _ _ (by omega)]
    · rw [proj_odd_vac, map_zero, LinearMap.zero_apply]
  rw [skewProd_apply, h, h, h, h]
  simp

variable {S TN}
variable (hT : ∀ (n : ℤ) (a : V) (x : N), TN (S.act n a x) = S.act n a (TN x) - (n : R) • S.act (n - 1) a x)

include hT in
/-- **Moving a mode past a power of `T`**: `a₍ₖ₎T^s v = ∑_{i ≤ s} C(s, i) k(k - 1)⋯(k - i + 1) T^{s-i} a₍ₖ₋ᵢ₎v`, for an
operator `T` with `[T, a₍ₖ₎] = -k a₍ₖ₋₁₎`. -/
theorem act_pow (k : ℤ) (a : V) (s : ℕ) (v : N) :
    S.act k a ((TN ^ s) v) = ∑ i ∈ Finset.range (s + 1),
      ((s.choose i : R) * (descPochhammer R i).eval (k : R)) • (TN ^ (s - i)) (S.act (k - i) a v) := by
  have hT' : ∀ (n : ℤ) (x : N), S.act n a (TN x) = TN (S.act n a x) + (n : R) • S.act (n - 1) a x :=
    fun n x => by rw [hT]; abel
  -- Pascal's rule for the coefficients
  have pascal : ∀ (s : ℕ) (d : ℕ → R) (A : ℕ → N),
      ∑ i ∈ Finset.range (s + 1), ((s.choose i : R) * d i) • A i +
        ∑ i ∈ Finset.range (s + 1), ((s.choose i : R) * d (i + 1)) • A (i + 1) =
      ∑ i ∈ Finset.range (s + 2), (((s + 1).choose i : R) * d i) • A i := by
    intro s d A
    have h1 : ∑ i ∈ Finset.range (s + 1), ((s.choose i : R) * d i) • A i =
        ∑ i ∈ Finset.range (s + 1), ((s.choose (i + 1) : R) * d (i + 1)) • A (i + 1) + d 0 • A 0 := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ (fun i => ((s.choose (i + 1) : R) * d (i + 1)) • A (i + 1)),
        Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_smul, add_zero, Nat.choose_zero_right, Nat.cast_one,
        one_mul]
    rw [h1, Finset.sum_range_succ' _ (s + 1), Nat.choose_zero_right, Nat.cast_one, one_mul]
    simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, add_smul, Finset.sum_add_distrib]
    abel
  induction s generalizing v with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, mul_apply_eq_comp, ih (TN v), ← pascal s (fun i => (descPochhammer R i).eval (k : R))
      (fun i => (TN ^ (s + 1 - i)) (S.act (k - i) a v)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [hT', map_add, map_smul, smul_add, smul_smul]
    congr 1
    · rw [show s + 1 - i = s - i + 1 by omega, pow_succ, mul_apply_eq_comp]
    · rw [show s + 1 - (i + 1) = s - i by omega, descPochhammer_succ_eval,
        show k - ((i + 1 : ℕ) : ℤ) = k - i - 1 by push_cast; ring]
      congr 1
      push_cast
      ring

include hT in
/-- `a₍ₖ₎T^s v/s! = ∑_{i ≤ s} C(k, i) T^{s-i} a₍ₖ₋ᵢ₎v/(s - i)!`. -/
theorem invFact_smul_act_pow (k : ℤ) (a : V) (s : ℕ) (v : N) :
    W1Infinity.Algebra.invFact R s • S.act k a ((TN ^ s) v) = ∑ i ∈ Finset.range (s + 1),
      (W1Infinity.Algebra.invFact R (s - i) * genChoose (k : R) i) • (TN ^ (s - i)) (S.act (k - i) a v) := by
  rw [act_pow hT, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [smul_smul, genChoose, ← mul_assoc, invFact_mul_choose R (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  congr 1
  ring

include hT in
/-- **A mode acting on a skew sum** `Θ` (`skewSum`) is a combination of skew sums:
`a₍ₖ₎Θg(l) = ∑ᵢ (-1)^i C(k, i) Θ(l' ↦ a₍ₖ₋ᵢ₎ g(l' + i))(l)`. This is `e^{-wT}Y(a, z)e^{wT} = Y(a, z - w)`. -/
theorem act_skewSum (k : ℤ) (a : V) {g : ℤ → N} {B : ℤ} (hg : ∀ l, B ≤ l → g l = 0) (l : ℤ) {M : ℕ}
    (hM : B ≤ l + M) :
    S.act k a (skewSum TN g l) = ∑ i ∈ Finset.range M,
      ((-1 : R) ^ i * genChoose (k : R) i) • skewSum TN (fun l' => S.act (k - i) a (g (l' + i))) l := by
  -- the terms of both sides, indexed by the power `t` of `T` and by `i`
  set F : ℕ → ℕ → N := fun t i => (intSign R (l + t + i + 1) * W1Infinity.Algebra.invFact R t *
    genChoose (k : R) i) • (TN ^ t) (S.act (k - i) a (g (l + t + i))) with hF
  have hF0 : ∀ t i, M ≤ t + i → F t i = 0 := fun t i h => by
    simp only [hF]
    rw [hg _ (by omega), map_zero, map_zero, smul_zero]
  have hL : S.act k a (skewSum TN g l) = ∑ s ∈ Finset.range M, ∑ i ∈ Finset.range (s + 1), F (s - i) i := by
    rw [skewSum_eq_sum hg hM, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, mul_smul, invFact_smul_act_pow hT, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [hF]
    rw [smul_smul, show l + ((s - i : ℕ) : ℤ) + (i : ℤ) = l + s by omega]
    congr 1
    ring
  have hR : ∀ i ∈ Finset.range M, ((-1 : R) ^ i * genChoose (k : R) i) •
      skewSum TN (fun l' => S.act (k - i) a (g (l' + i))) l = ∑ t ∈ Finset.range (M - i), F t i := by
    intro i _
    rw [skewSum_eq_sum (B := B) (fun l' hl' => by rw [hg _ (by omega), map_zero]) hM, Finset.smul_sum,
      ← sum_range_extend (Nat.sub_le M i) (fun t ht => hF0 t i (by omega))]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [hF]
    rw [smul_smul, show l + (t : ℤ) + (i : ℤ) + 1 = (l + t + 1) + i by ring, intSign_add (l + (t : ℤ) + 1) (i : ℤ),
      intSign_natCast]
    congr 1
    ring
  rw [hL, sum_range_triangle, Finset.sum_congr rfl hR]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => by rw [Nat.add_sub_cancel_left]

/-- `(i + 1) · 1/(i + 1)! = 1/i!`. -/
private theorem invFact_succ_mul' (i : ℕ) :
    W1Infinity.Algebra.invFact R (i + 1) * ((i + 1 : ℕ) : R) = W1Infinity.Algebra.invFact R i := by
  rw [mul_comm]
  exact W1Infinity.VOA.invFact_succ_mul i

/-- **The skew sums `Θ` (`skewSum`) and the translation**: `Θ(T g)(n) + Θ(l ↦ l g(l - 1))(n) = -n Θg(n - 1)`. -/
theorem skewSum_T_left {g : ℤ → N} {B : ℤ} (hg : ∀ l, B ≤ l → g l = 0) (n : ℤ) :
    skewSum TN (fun l => TN (g l)) n + skewSum TN (fun l => (l : R) • g (l - 1)) n =
      -(n : R) • skewSum TN g (n - 1) := by
  set M₁ := (B - n).toNat + 1 with hM₁
  rw [skewSum_eq_sum (fun l hl => by rw [hg l hl, map_zero]) (l := n) (M := M₁ + 1) (by omega),
    skewSum_eq_sum (B := B + 1) (fun l hl => by rw [hg (l - 1) (by omega), smul_zero]) (l := n) (M := M₁ + 1)
      (by omega),
    skewSum_eq_sum hg (l := n - 1) (M := M₁ + 1) (by omega)]
  -- the factor `n + i` of the second sum: the part `n` gives the right side
  have h2 : ∀ i ∈ Finset.range (M₁ + 1), (intSign R (n + i + 1) * W1Infinity.Algebra.invFact R i) •
      (TN ^ i) (((n + i : ℤ) : R) • g (n + i - 1)) =
      -(n : R) • ((intSign R (n - 1 + i + 1) * W1Infinity.Algebra.invFact R i) • (TN ^ i) (g (n - 1 + i))) +
        (intSign R (n + i + 1) * W1Infinity.Algebra.invFact R i * (i : R)) • (TN ^ i) (g (n + i - 1)) := by
    intro i _
    rw [map_smul, smul_smul, smul_smul, show n - 1 + (i : ℤ) + 1 = n + i by ring,
      show n - 1 + (i : ℤ) = n + i - 1 by ring, ← add_smul, show n + (i : ℤ) + 1 = (n + i) + 1 by ring,
      intSign_add (n + (i : ℤ)) 1, intSign_one]
    congr 1
    push_cast
    ring
  -- the part `i` cancels the first sum
  have h3 : ∑ i ∈ Finset.range (M₁ + 1), (intSign R (n + i + 1) * W1Infinity.Algebra.invFact R i * (i : R)) •
      (TN ^ i) (g (n + i - 1)) = -∑ i ∈ Finset.range (M₁ + 1),
        (intSign R (n + i + 1) * W1Infinity.Algebra.invFact R i) • (TN ^ i) (TN (g (n + i))) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_smul, add_zero]
    rw [Finset.sum_range_succ (fun i => (intSign R (n + i + 1) * W1Infinity.Algebra.invFact R i) •
        (TN ^ i) (TN (g (n + i)))) M₁, hg (n + M₁) (by omega), map_zero, map_zero, smul_zero, add_zero,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← neg_smul, pow_succ, mul_apply_eq_comp, show n + ((i + 1 : ℕ) : ℤ) - 1 = n + i by push_cast; ring,
      mul_assoc, invFact_succ_mul', show n + ((i + 1 : ℕ) : ℤ) + 1 = (n + i + 1) + 1 by push_cast; ring,
      intSign_add (n + (i : ℤ) + 1) 1, intSign_one]
    congr 1
    ring
  rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, h3, Finset.smul_sum]
  abel

include hT in
/-- The skew sums `Θ` (`skewSum`) of the sequences `l ↦ b₍ₗ₎(Tx)`: `Θ(b₍·₎Tx) = Θ(T b₍·₎x) + Θ(l ↦ l b₍ₗ₋₁₎x)`. -/
theorem skewSum_act_T_right (b : V) (x : N) (n : ℤ) :
    skewSum TN (fun l => S.act l b (TN x)) n =
      skewSum TN (fun l => TN (S.act l b x)) n + skewSum TN (fun l => (l : R) • S.act (l - 1) b x) n := by
  obtain ⟨B, h⟩ := exists_act_eq_zero S b x
  rw [← skewSum_add (B := B + 1) (fun l hl => by rw [h l (by omega), map_zero])
    (fun l hl => by rw [h (l - 1) (by omega), smul_zero])]
  exact skewSum_congr fun l _ => by rw [hT]; abel

/-- The skew sums `Θ` (`skewSum`) of the sequences `l ↦ (Tb)₍ₗ₎x`: `Θ((Tb)₍·₎x) = -Θ(l ↦ l b₍ₗ₋₁₎x)`. -/
theorem skewSum_act_T_left (b : V) (x : N) (n : ℤ) :
    skewSum TN (fun l => S.act l (T (𝕜 := R) b) x) n = -skewSum TN (fun l => (l : R) • S.act (l - 1) b x) n := by
  obtain ⟨B, h⟩ := exists_act_eq_zero S b x
  rw [← neg_one_smul R (skewSum TN _ n), ← skewSum_smul (B := B + 1) (fun l hl => by rw [h (l - 1) (by omega),
    smul_zero])]
  exact skewSum_congr fun l _ => by rw [S.act_T, neg_one_smul, neg_smul]

variable (hσ : ∀ x, σ.sign (TN x) = TN (σ.sign x))

include hT hσ in
/-- The terms of the skew-symmetry operator for `Tx`: `(Tx)₍ₙ₎b = -n x₍ₙ₋₁₎b`. -/
theorem skewTerm_T_left (n : ℤ) (p q : Parity) (x : N) (b : V) :
    skewTerm S σ TN n p q (TN x) b = -(n : R) • skewTerm S σ TN (n - 1) p q x b := by
  obtain ⟨B, h⟩ := exists_act_eq_zero S (proj (𝕜 := R) q b) (signProj S σ p x)
  rw [skewTerm_eq, skewTerm_eq, signProj_comm S σ hσ, skewSum_act_T_right hT, skewSum_T_left h, smul_comm]

include hT hσ in
/-- The skew-symmetry operator for `Tx`: `(Tx)₍ₙ₎b = -n x₍ₙ₋₁₎b`. -/
theorem skewProd_T_left (n : ℤ) (x : N) (b : V) :
    skewProd S σ TN n (TN x) b = -(n : R) • skewProd S σ TN (n - 1) x b := by
  simp only [skewProd_apply, skewTerm_T_left σ hT hσ, smul_add]

include hT hσ in
/-- The terms of the skew-symmetry operator and the translation: `T(x₍ₙ₎b) = (Tx)₍ₙ₎b + x₍ₙ₎(Tb)`. -/
theorem skewTerm_T (n : ℤ) (p q : Parity) (x : N) (b : V) :
    TN (skewTerm S σ TN n p q x b) = skewTerm S σ TN n p q (TN x) b + skewTerm S σ TN n p q x (T (𝕜 := R) b) := by
  obtain ⟨B, h⟩ := exists_act_eq_zero S (proj (𝕜 := R) q b) (signProj S σ p x)
  rw [skewTerm_eq, skewTerm_eq, skewTerm_eq, signProj_comm S σ hσ, proj_T, map_smul, skewSum_apply_T h,
    skewSum_act_T_right hT, skewSum_act_T_left, ← smul_add]
  congr 1
  abel

include hT hσ in
/-- **The translation is a derivation of the skew-symmetry operator**: `T(x₍ₙ₎b) = (Tx)₍ₙ₎b + x₍ₙ₎(Tb)`. -/
theorem skewProd_T (n : ℤ) (x : N) (b : V) :
    TN (skewProd S σ TN n x b) = skewProd S σ TN n (TN x) b + skewProd S σ TN n x (T (𝕜 := R) b) := by
  simp only [skewProd_apply, map_add, skewTerm_T σ hT hσ]
  abel

/-! ### Locality -/

omit hσ in
/-- **Locality of two vectors of `V` on a module**, from the Borcherds identity with the index `K` at least the order of
truncation of the products `a₍ₖ₎b`: `∑ⱼ (-1)^j C(K, j) (a₍m+K-j₎b₍n+j₎ - (-1)^{|a||b|} b₍n+j₎a₍m+K-j₎) = 0`. -/
theorem act_locality (S : VertexSuperModule R V N) {p q : Parity} {a b : V} (ha : proj (𝕜 := R) p a = a)
    (hb : proj (𝕜 := R) q b = b) {K : ℕ} (hK : ∀ k : ℤ, (K : ℤ) ≤ k → prod (𝕜 := R) k a b = 0) (m n : ℤ) (v : N) :
    ∑ j ∈ Finset.range (K + 1), ((-1 : R) ^ j * (K.choose j : R)) •
      (S.act (m + K - j) a (S.act (n + j) b v) -
        Parity.koszulSign R p q • S.act (n + j) b (S.act (m + K - j) a v)) = 0 := by
  have h := S.borcherds v m n (K : ℤ) ha hb
  rw [finiteSum_eq_zero fun j => by rw [hK _ (by omega), map_zero, LinearMap.zero_apply, smul_zero],
    finiteSum_eq_sum_range (N := K + 1) fun j hj => by
      rw [Int.cast_natCast, genChoose_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero,
        zero_smul]] at h
  simp only [smul_sub, Finset.sum_sub_distrib] at h
  -- the second sum, read backwards
  have hrev : ∑ j ∈ Finset.range (K + 1), ((-1 : R) ^ j * genChoose (((K : ℤ)) : R) j) •
      ((intSign R K * Parity.koszulSign R p q) • S.act (n + K - j) b (S.act (m + j) a v)) =
      ∑ j ∈ Finset.range (K + 1), ((-1 : R) ^ j * (K.choose j : R)) •
        (Parity.koszulSign R p q • S.act (n + j) b (S.act (m + K - j) a v)) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show K + 1 - 1 - j = K - j by omega, Int.cast_natCast, genChoose_natCast, Nat.choose_symm hjK, smul_smul,
      smul_smul, intSign_natCast, show n + (K : ℤ) - ((K - j : ℕ) : ℤ) = n + j by omega,
      show m + ((K - j : ℕ) : ℤ) = m + K - j by omega]
    congr 1
    have hpow : (-1 : R) ^ (K - j) * (-1 : R) ^ K = (-1 : R) ^ j := by
      rw [← pow_add, show K - j + K = j + 2 * (K - j) by omega, pow_add, pow_mul]
      norm_num
    linear_combination ((K.choose j : R) * Parity.koszulSign R p q) * hpow
  have hfirst : ∑ j ∈ Finset.range (K + 1), ((-1 : R) ^ j * genChoose (((K : ℤ)) : R) j) •
      S.act (m + K - j) a (S.act (n + j) b v) =
      ∑ j ∈ Finset.range (K + 1), ((-1 : R) ^ j * (K.choose j : R)) • S.act (m + K - j) a (S.act (n + j) b v) :=
    Finset.sum_congr rfl fun j _ => by rw [Int.cast_natCast, genChoose_natCast]
  rw [hrev, hfirst] at h
  simp only [smul_sub, Finset.sum_sub_distrib]
  exact h.symm

omit hσ in
/-- **Weak associativity of a module**: for `L` at least the order of truncation of `a` on `v`,
`∑ⱼ C(L, j) (a₍K+j₎c)₍L+N-j₎v = ∑ᵤ (-1)^u C(K, u) a₍L+K-u₎c₍N+u₎v`. -/
theorem act_weak_assoc (S : VertexSuperModule R V N) {p r : Parity} {a c : V} (ha : proj (𝕜 := R) p a = a)
    (hc : proj (𝕜 := R) r c = c) (v : N) {L : ℕ} (hL : ∀ k : ℤ, (L : ℤ) ≤ k → S.act k a v = 0) (K N' : ℤ) :
    ∑ j ∈ Finset.range (L + 1), (L.choose j : R) • S.act (L + N' - j) (prod (𝕜 := R) (K + j) a c) v =
      finiteSum fun u => ((-1 : R) ^ u * genChoose (K : R) u) • S.act (L + K - u) a (S.act (N' + u) c v) := by
  have h := S.borcherds v (L : ℤ) N' K ha hc
  rw [finiteSum_eq_sum_range (N := L + 1) fun j hj => by
    rw [Int.cast_natCast, genChoose_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_smul]] at h
  calc ∑ j ∈ Finset.range (L + 1), (L.choose j : R) • S.act (L + N' - j) (prod (𝕜 := R) (K + j) a c) v
      = ∑ j ∈ Finset.range (L + 1), genChoose (((L : ℤ)) : R) j •
          S.act (L + N' - j) (prod (𝕜 := R) (K + j) a c) v :=
        Finset.sum_congr rfl fun j _ => by rw [Int.cast_natCast, genChoose_natCast]
    _ = _ := h
    _ = _ := finiteSum_congr fun u => by rw [hL _ (by omega), map_zero, smul_zero, sub_zero]

omit hσ in
include hT in
/-- **The core of the locality of a vector of `V` and a vector of `N`**: for homogeneous `a`, `c` and `L` at least
the order of truncation of `a` on `y`,
`∑ⱼ (-1)^j C(L, j) (a₍ₘ₊L₋ⱼ₎ Θ(l ↦ c₍ₗ₎y)(n + j) - Θ(l ↦ (a₍ₘ₊L₋ⱼ₎c)₍ₗ₎y)(n + j)) = 0`, with the skew sums `Θ`
(`skewSum`). -/
theorem mixed_locality_core {p r : Parity} {a : V} (ha : proj (𝕜 := R) p a = a) {c : V}
    (hc : proj (𝕜 := R) r c = c) (y : N) {L : ℕ} (hL : ∀ k : ℤ, (L : ℤ) ≤ k → S.act k a y = 0) (m n : ℤ) :
    ∑ j ∈ Finset.range (L + 1), ((-1 : R) ^ j * (L.choose j : R)) •
      (S.act (m + L - j) a (skewSum TN (fun l => S.act l c y) (n + j)) -
        skewSum TN (fun l => S.act l (prod (𝕜 := R) (m + L - j) a c) y) (n + j)) = 0 := by
  obtain ⟨Bc, hBc⟩ := exists_act_eq_zero S c y
  set M := (Bc - n).toNat with hM
  obtain ⟨Bp, hBp⟩ : ∃ Bp : ℤ, ∀ j ∈ Finset.range (L + 1), ∀ l, Bp ≤ l →
      S.act l (prod (𝕜 := R) (m + L - j) a c) y = 0 := by
    choose f hf using fun j : ℕ => exists_act_eq_zero S (prod (𝕜 := R) (m + L - j) a c) y
    exact ⟨(Finset.range (L + 1)).sup' Finset.nonempty_range_add_one f, fun j hj l hl =>
      hf j l (le_trans (Finset.le_sup' f hj) hl)⟩
  -- the coefficients and the vectors of the first part
  set d : ℕ → ℕ → R := fun j i => (L.choose j : R) * ((-1 : R) ^ i * genChoose (((m + L - j : ℤ)) : R) i) with hd
  set H : ℤ → ℕ → N := fun l' u => S.act (m + L - u) a (S.act (l' + u) c y) with hH
  have hH0 : ∀ l', n ≤ l' → ∀ u, M ≤ u → H l' u = 0 := fun l' hl' u hu => by
    simp only [hH]
    rw [hBc _ (by omega), map_zero]
  have hHB : ∀ u, ∀ l', Bc ≤ l' → H l' u = 0 := fun u l' hl' => by
    simp only [hH]
    rw [hBc _ (by omega), map_zero]
  -- the first part is one skew sum
  have hA : ∑ j ∈ Finset.range (L + 1), ((-1 : R) ^ j * (L.choose j : R)) •
      S.act (m + L - j) a (skewSum TN (fun l => S.act l c y) (n + j)) =
      skewSum TN (fun l' => ∑ j ∈ Finset.range (L + 1), ∑ i ∈ Finset.range M, d j i • H l' (j + i)) n := by
    rw [skewSum_sum (Finset.range (L + 1)) (g := fun j l' => ∑ i ∈ Finset.range M, d j i • H l' (j + i)) (B := Bc)
      (fun j _ l' hl' => Finset.sum_eq_zero fun i _ => by rw [hHB _ l' hl', smul_zero]) n]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [skewSum_sum (Finset.range M) (g := fun i l' => d j i • H l' (j + i)) (B := Bc)
      (fun i _ l' hl' => by rw [hHB _ l' hl', smul_zero]) n,
      act_skewSum hT _ _ hBc (n + j) (M := M) (by omega), Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [skewSum_smul (B := Bc) (fun l' hl' => hHB (j + i) l' hl'),
      skewSum_shift (B := Bc) (fun l' hl' => by rw [hBc _ (by omega), map_zero]) n j, smul_smul, smul_smul]
    have hjj : (-1 : R) ^ j * (-1 : R) ^ j = 1 := by rw [← mul_pow]; norm_num
    have e : (fun l' => S.act (m + L - j - i) a (S.act (l' + j + i) c y)) = fun l' => H l' (j + i) := by
      funext l'
      simp only [hH]
      rw [show m + (L : ℤ) - (j : ℤ) - (i : ℤ) = m + L - ((j + i : ℕ) : ℤ) by push_cast; ring,
        show l' + (j : ℤ) + (i : ℤ) = l' + ((j + i : ℕ) : ℤ) by push_cast; ring]
    rw [e]
    congr 1
    simp only [hd]
    linear_combination ((L.choose j : R) * ((-1 : R) ^ i * genChoose (((m + L - j : ℤ)) : R) i)) * hjj
  -- the second part is one skew sum
  have hB : ∑ j ∈ Finset.range (L + 1), ((-1 : R) ^ j * (L.choose j : R)) •
      skewSum TN (fun l => S.act l (prod (𝕜 := R) (m + L - j) a c) y) (n + j) =
      skewSum TN (fun l' => ∑ j ∈ Finset.range (L + 1),
        (L.choose j : R) • S.act (l' + j) (prod (𝕜 := R) (m + L - j) a c) y) n := by
    rw [skewSum_sum (Finset.range (L + 1)) (g := fun j l' => (L.choose j : R) • S.act (l' + j)
      (prod (𝕜 := R) (m + L - j) a c) y) (B := Bp) (fun j hj l' hl' => by rw [hBp j hj _ (by omega), smul_zero]) n]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [skewSum_smul (B := Bp) (fun l' hl' => hBp j hj _ (by omega)),
      skewSum_shift (B := Bp) (fun l' hl' => hBp j hj l' hl') n j, smul_smul]
    congr 1
    have hjj : (-1 : R) ^ j * (-1 : R) ^ j = 1 := by rw [← mul_pow]; norm_num
    linear_combination (L.choose j : R) * hjj
  -- the two sequences agree from the index `n` on
  have hΦ : ∀ l', n ≤ l' → ∑ j ∈ Finset.range (L + 1), ∑ i ∈ Finset.range M, d j i • H l' (j + i) =
      ∑ j ∈ Finset.range (L + 1), (L.choose j : R) • S.act (l' + j) (prod (𝕜 := R) (m + L - j) a c) y := by
    intro l' hl'
    -- the right side is the weak associativity
    have hΓ : ∑ j ∈ Finset.range (L + 1), (L.choose j : R) • S.act (l' + j) (prod (𝕜 := R) (m + L - j) a c) y =
        ∑ u ∈ Finset.range M, ((-1 : R) ^ u * genChoose (m : R) u) • H l' u := by
      rw [← Finset.sum_range_reflect]
      have e : ∀ j ∈ Finset.range (L + 1), (L.choose (L + 1 - 1 - j) : R) •
          S.act (l' + ((L + 1 - 1 - j : ℕ) : ℤ)) (prod (𝕜 := R) (m + L - ((L + 1 - 1 - j : ℕ) : ℤ)) a c) y =
          (L.choose j : R) • S.act (L + l' - j) (prod (𝕜 := R) (m + j) a c) y := fun j hj => by
        have hjL : j ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [show L + 1 - 1 - j = L - j by omega, Nat.choose_symm hjL,
          show l' + ((L - j : ℕ) : ℤ) = L + l' - j by omega, show m + L - ((L - j : ℕ) : ℤ) = m + j by omega]
      rw [Finset.sum_congr rfl e, act_weak_assoc S ha hc y hL m l', finiteSum_eq_sum_range (N := M) fun u hu => by
        rw [hBc _ (by omega), map_zero, smul_zero]]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [hH]
      rw [show (L : ℤ) + m - u = m + L - u by ring]
    rw [hΓ]
    -- regroup the double sum along the diagonals `j + i = u`
    have h1 : ∀ j, ∑ i ∈ Finset.range M, d j i • H l' (j + i) = ∑ i ∈ Finset.range (M - j), d j i • H l' (j + i) :=
      fun j => sum_range_extend (Nat.sub_le M j) fun i hi => by rw [hH0 l' hl' _ (by omega), smul_zero]
    have h2 : ∑ j ∈ Finset.range (L + 1), ∑ i ∈ Finset.range (M - j), d j i • H l' (j + i) =
        ∑ j ∈ Finset.range M, ∑ i ∈ Finset.range (M - j), d j i • H l' (j + i) := by
      have hz : ∀ j, L + 1 ≤ j → ∑ i ∈ Finset.range (M - j), d j i • H l' (j + i) = 0 := fun j hj =>
        Finset.sum_eq_zero fun i _ => by
          simp only [hd]
          rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, zero_smul]
      have hz' : ∀ j, M ≤ j → ∑ i ∈ Finset.range (M - j), d j i • H l' (j + i) = 0 := fun j hj => by
        rw [Nat.sub_eq_zero_of_le hj, Finset.sum_range_zero]
      rw [← sum_range_extend (Nat.le_add_right (L + 1) M) hz, sum_range_extend (by omega : M ≤ L + 1 + M) hz']
    have h3 : ∑ j ∈ Finset.range M, ∑ i ∈ Finset.range (M - j), d j i • H l' (j + i) =
        ∑ j ∈ Finset.range M, ∑ t ∈ Finset.range (M - j),
          (fun u j => d j (u - j) • H l' (j + (u - j))) (j + t) j :=
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => by simp only [Nat.add_sub_cancel_left]
    simp only [h1]
    rw [h2, h3, ← sum_range_triangle M (fun u j => d j (u - j) • H l' (j + (u - j)))]
    refine Finset.sum_congr rfl fun u _ => ?_
    have e : ∀ j ∈ Finset.range (u + 1), d j (u - j) • H l' (j + (u - j)) = d j (u - j) • H l' u := fun j hj => by
      rw [show j + (u - j) = u by have := Finset.mem_range.mp hj; omega]
    -- the coefficient of `H l' u` is a Chu–Vandermonde sum
    rw [Finset.sum_congr rfl e, ← Finset.sum_smul, ← weak_assoc_binom_sum (𝕜 := R) (L : R) (m : R) u]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hd]
    rw [genChoose_natCast]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun j _ => smul_sub _ _ _, Finset.sum_sub_distrib, hA, hB, skewSum_congr hΦ, sub_self]

omit hσ in
include hT in
/-- **Locality of a vector of `V` and a vector of `N`**: for homogeneous `a ∈ V`, `y ∈ N` and `L` at least the order of
truncation of `a` on `y`, `∑ⱼ (-1)^j C(L, j) (a₍ₘ₊L₋ⱼ₎(y₍ₙ₊ⱼ₎c) - (-1)^{|a||y|} y₍ₙ₊ⱼ₎(a₍ₘ₊L₋ⱼ₎c)) = 0` for all
`c ∈ V`. -/
theorem act_skewProd_locality {p q : Parity} {a : V} (ha : proj (𝕜 := R) p a = a) {y : N}
    (hy : signProj S σ q y = y) {L : ℕ} (hL : ∀ k : ℤ, (L : ℤ) ≤ k → S.act k a y = 0) (m n : ℤ) (c : V) :
    ∑ j ∈ Finset.range (L + 1), ((-1 : R) ^ j * (L.choose j : R)) •
      (S.act (m + L - j) a (skewProd S σ TN (n + j) y c) -
        Parity.koszulSign R p q • skewProd S σ TN (n + j) y (prod (𝕜 := R) (m + L - j) a c)) = 0 := by
  -- for a homogeneous vector `c` this is the core statement, up to a sign
  have key : ∀ (r : Parity) (c : V), proj (𝕜 := R) r c = c → ∑ j ∈ Finset.range (L + 1),
      ((-1 : R) ^ j * (L.choose j : R)) • (S.act (m + L - j) a (skewProd S σ TN (n + j) y c) -
        Parity.koszulSign R p q • skewProd S σ TN (n + j) y (prod (𝕜 := R) (m + L - j) a c)) = 0 := by
    intro r c hc
    have hsign : Parity.koszulSign R p q * Parity.koszulSign R q (p + r) = Parity.koszulSign R q r := by
      cases p <;> cases q <;> cases r <;> simp
    calc _ = Parity.koszulSign R q r • ∑ j ∈ Finset.range (L + 1), ((-1 : R) ^ j * (L.choose j : R)) •
          (S.act (m + L - j) a (skewSum TN (fun l => S.act l c y) (n + j)) -
            skewSum TN (fun l => S.act l (prod (𝕜 := R) (m + L - j) a c) y) (n + j)) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [skewProd_of_homog S σ TN hy hc, skewProd_of_homog S σ TN hy (isHomog_prod _ ha hc), map_smul,
            smul_smul, hsign, ← smul_sub, smul_comm]
      _ = 0 := by rw [mixed_locality_core hT ha hc y hL m n, smul_zero]
  rw [← proj_add (𝕜 := R) c]
  calc _ = ∑ j ∈ Finset.range (L + 1), ((-1 : R) ^ j * (L.choose j : R)) •
        (S.act (m + L - j) a (skewProd S σ TN (n + j) y (proj (𝕜 := R) .even c)) - Parity.koszulSign R p q •
          skewProd S σ TN (n + j) y (prod (𝕜 := R) (m + L - j) a (proj (𝕜 := R) .even c))) +
      ∑ j ∈ Finset.range (L + 1), ((-1 : R) ^ j * (L.choose j : R)) •
        (S.act (m + L - j) a (skewProd S σ TN (n + j) y (proj (𝕜 := R) .odd c)) - Parity.koszulSign R p q •
          skewProd S σ TN (n + j) y (prod (𝕜 := R) (m + L - j) a (proj (𝕜 := R) .odd c))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [map_add]
        module
    _ = 0 := by rw [key _ _ (proj_self (𝕜 := R) _ c), key _ _ (proj_self (𝕜 := R) _ c), add_zero]

omit [Algebra ℚ R] in
/-- **Locality is symmetric**: the locality relation of order `K` with a sign `ε`, `ε² = 1`, for a pair of families of
operators gives the relation for the pair in the other order. -/
theorem locality_swap {M : Type*} [AddCommGroup M] [Module R M] (K : ℕ) {ε : R} (hε : ε * ε = 1)
    (A B : ℤ → ℤ → M) (h : ∀ m n : ℤ, ∑ j ∈ Finset.range (K + 1), ((-1 : R) ^ j * (K.choose j : R)) •
      (A (m + K - j) (n + j) - ε • B (n + j) (m + K - j)) = 0) (m n : ℤ) :
    ∑ j ∈ Finset.range (K + 1), ((-1 : R) ^ j * (K.choose j : R)) •
      (B (m + K - j) (n + j) - ε • A (n + j) (m + K - j)) = 0 := by
  have h' := congrArg (fun v => (-(ε * (-1 : R) ^ K)) • v) (h n m)
  simp only [smul_zero, Finset.smul_sum] at h'
  rw [← h', ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show K + 1 - 1 - j = K - j by omega, Nat.choose_symm hjK,
    show m + (K : ℤ) - ((K - j : ℕ) : ℤ) = m + j by omega, show n + ((K - j : ℕ) : ℤ) = n + K - j by omega]
  have hpow : (-1 : R) ^ K * (-1 : R) ^ j = (-1 : R) ^ (K - j) := by
    rw [← pow_add, show K + j = (K - j) + 2 * j by omega, pow_add, pow_mul]
    norm_num
  linear_combination (norm := module) hpow • (-((K.choose j : R) • B (m + j) (n + K - j)) +
      (ε * (K.choose j : R)) • A (n + K - j) (m + j)) -
    hε • (((-1 : R) ^ K * (-1 : R) ^ j * (K.choose j : R)) • B (m + j) (n + K - j))

end Construction

end W1Infinity.BRST.Cohomology
