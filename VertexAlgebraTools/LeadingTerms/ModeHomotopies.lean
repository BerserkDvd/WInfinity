module

public import VertexAlgebraTools.LeadingTerms.CreationOperators

import VertexAlgebraTools.OperatorProducts.ConformalWeights
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Homotopies for differentials that shift the modes

Let `S` be the algebra of the polynomials in the supercommuting creation operators `a₍ₘ₎`, `m < 0`, where `a` runs over
a set of generators with parities (`commOPE`). In this file an operator `a₍ₘ₎` is the pair `(a, m)`. Suppose that some
of the creation operators `x` have a *partner* `δ(x)`, which is a creation operator of the opposite parity. Different
operators have different partners, and the partners do not have partners (`ModePairing`). For example, the partner of
`a₍ₘ₎` can be `c₍ₘ₊ₛ₎` with a shift `s ≥ 0` that depends on `a`. If `m + s ≥ 0`, then `a₍ₘ₎` does not have a partner. An
operator is *paired* if it has a partner or if it is a partner (`IsPaired`).

* `exists_modeDerivation`: there is a derivation of `S` with given supercommutators with the creation operators.
* `ModePairing.exists_homotopy`: **let `ε_x` be numbers different from zero. There are odd derivations `d` and `κ` of
  `S` with `d(x) = ε_x δ(x)` and `κ(δ(x)) = ε_x⁻¹ x`, and zero on the other creation operators. They satisfy `d² = 0`,
  and `dκ + κd` multiplies a monomial by the number of its paired letters.** These properties are collected in the
  structure `IsPairHomotopy`.
* `IsPairHomotopy.exists_eq_of_closed`: over a field of characteristic zero let `W` be the span of a set of monomials
  that contain at least one paired letter. If `s ∈ W` and `ds = 0`, then `s = d(κu)` for an element `u` of `W`.

These are versions of the statements of the file `LeadingTerms.Homotopies` for derivations that change the modes.

*Proofs.* A derivation with given supercommutators is constructed as an operator on pairs `(v, dv)` of polynomials: the
creation operator `x` acts by `(v, w) ↦ (xv, [d, x]v ± xw)`. These operators supercommute, so they define a linear map
from `S` to the pairs (`exists_freeLift`). The formula for `dκ + κd` follows by induction on the number of the letters.
For the last statement let `N = dκ + κd`. It is invertible on `W`, because the monomials in `W` are eigenvectors with
eigenvalues different from zero. So `s = Nu` with `u ∈ W`. Then `N(du) = d(Nu) = 0`, and `du` is a sum of eigenvectors
of `N` with eigenvalues different from zero. So `du = 0` and `s = dκu + κdu = d(κu)`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.LinearOPE


variable {K G : Type*} [Field K]

/-! ### Derivations -/

/-- **Derivations with given commutators.** Let `X a m` be operators on the polynomials that supercommute with the
creation operators as operators of the parity `|a| + π`. Then there is a linear operator `D` with `D|0⟩ = 0` and
`D(a₍ₘ₎v) = (X a m)v + (-1)^{π|a|} a₍ₘ₎(Dv)` for all creation operators `a₍ₘ₎`. -/
theorem exists_modeDerivation {par : G → Parity} {π : Parity} (X : G → ℤ → Module.End K (commOPE K par).Voa)
    (hX : ∀ a b m n, m < 0 → n < 0 → ∀ v, X a m (Voa.op _ b n v) =
      Parity.koszulSign K (par a + π) (par b) • Voa.op _ b n (X a m v)) :
    ∃ D : Module.End K (commOPE K par).Voa, D (Voa.vac _) = 0 ∧ ∀ a m v, m < 0 →
      D (Voa.op _ a m v) = X a m v + Parity.koszulSign K π (par a) • Voa.op _ a m (D v) := by
  -- the operators on the pairs `(v, Dv)`
  let t : G → ℤ → Module.End K ((commOPE K par).Voa × (commOPE K par).Voa) := fun a m =>
    (Voa.op _ a m ∘ₗ LinearMap.fst K _ _).prod
      (X a m ∘ₗ LinearMap.fst K _ _ + Parity.koszulSign K π (par a) • Voa.op _ a m ∘ₗ LinearMap.snd K _ _)
  have ht : ∀ a m z, t a m z = (Voa.op _ a m z.1, X a m z.1 + Parity.koszulSign K π (par a) • Voa.op _ a m z.2) :=
    fun _ _ _ => rfl
  obtain ⟨Λ, h0, h1⟩ := exists_freeLift (par := par) t (fun a b m n hm hn z => by
    rw [ht, ht, ht, ht]
    dsimp only
    refine Prod.ext (comm_op_op a b m n z.1) ?_
    change _ = _ • _
    rw [map_add, map_add, map_smul, map_smul, hX a b m n hm hn, hX b a n m hn hm, comm_op_op a b m n z.2]
    have e1 : Parity.koszulSign K (par a + π) (par b) =
        Parity.koszulSign K (par a) (par b) * Parity.koszulSign K π (par b) := Parity.koszulSign_add_left _ _ _ _
    have e2 : Parity.koszulSign K π (par a) =
        Parity.koszulSign K (par a) (par b) * Parity.koszulSign K (par b + π) (par a) := by
      rw [Parity.koszulSign_add_left, Parity.koszulSign_comm K (par b), ← mul_assoc, Parity.koszulSign_mul_self,
        one_mul]
    simp only [smul_add, smul_smul]
    rw [e1, ← e2]
    module) (Voa.vac _, 0)
  have h2 : ∀ v, (Λ v).1 = v := fun v => Voa.linearMap_ext (f := LinearMap.fst K _ _ ∘ₗ Λ) (g := LinearMap.id)
    (congrArg Prod.fst h0) (fun a m v hm hv => by
      change (Λ (Voa.op _ a m v)).1 = Voa.op _ a m v
      rw [h1 a m v hm, ht]
      exact congrArg _ hv) v
  refine ⟨LinearMap.snd K _ _ ∘ₗ Λ, congrArg Prod.snd h0, fun a m v hm => ?_⟩
  change (Λ (Voa.op _ a m v)).2 = _
  rw [h1 a m v hm, ht, h2]
  rfl

/-! ### Pairs of creation operators -/

/-- **Pairs of creation operators.** The partial function `δ` assigns to some of the creation operators a partner, which
is a creation operator of the opposite parity. The partners do not have partners, and different operators have different
partners. -/
structure ModePairing (par : G → Parity) (δ : G × ℤ → Option (G × ℤ)) : Prop where
  /-- The partner of a creation operator is a creation operator. -/
  neg : ∀ x y, x.2 < 0 → δ x = some y → y.2 < 0
  /-- The partner has the opposite parity. -/
  par : ∀ x y, x.2 < 0 → δ x = some y → par y.1 = par x.1 + Parity.odd
  /-- The partners do not have partners. -/
  partner_none : ∀ x y, x.2 < 0 → δ x = some y → δ y = none
  /-- Different operators have different partners. -/
  inj : ∀ x x' y, x.2 < 0 → x'.2 < 0 → δ x = some y → δ x' = some y → x = x'

/-- An operator is **paired** if it has a partner, or if it is the partner of a creation operator. -/
def IsPaired (δ : G × ℤ → Option (G × ℤ)) (x : G × ℤ) : Prop :=
  (δ x).isSome ∨ ∃ z, z.2 < 0 ∧ δ z = some x

open Classical in
/-- The number of the paired letters of a word. -/
def pairedCount (δ : G × ℤ → Option (G × ℤ)) (l : List (G × ℤ)) : ℕ := l.countP fun x => IsPaired δ x

open Classical in
/-- The creation operator with the partner `y`, if there is one. -/
def pairingInv (δ : G × ℤ → Option (G × ℤ)) (y : G × ℤ) : Option (G × ℤ) :=
  if h : ∃ x, x.2 < 0 ∧ δ x = some y then some h.choose else none

/-- The operator `pairingInv δ y` is a creation operator with the partner `y`. -/
theorem of_pairingInv {δ : G × ℤ → Option (G × ℤ)} {x y : G × ℤ} (h : pairingInv δ y = some x) :
    x.2 < 0 ∧ δ x = some y := by
  unfold pairingInv at h
  split_ifs at h with h1
  obtain rfl := Option.some_injective _ h
  exact h1.choose_spec

/-- The creation operator with the partner `y` is unique. -/
theorem ModePairing.pairingInv_eq {par : G → Parity} {δ : G × ℤ → Option (G × ℤ)} (P : ModePairing par δ) {x y : G × ℤ}
    (hx : x.2 < 0) (h : δ x = some y) : pairingInv δ y = some x := by
  have h1 : ∃ x, x.2 < 0 ∧ δ x = some y := ⟨x, hx, h⟩
  rw [pairingInv, dite_eq_left h1]
  exact congrArg some (P.inj _ _ _ h1.choose_spec.1 hx h1.choose_spec.2 h)

/-! ### The homotopy -/

/-- **The differential and the homotopy that belong to pairs of creation operators.** The operators `d` and `κ` on the
polynomials are odd derivations with `d(x) = ε_x δ(x)` and `κ(δ(x)) = ε_x⁻¹ x`, and zero on the other creation
operators. The square of `d` is zero, and `dκ + κd` multiplies a monomial by the number of its paired letters. -/
structure IsPairHomotopy (par : G → Parity) (δ : G × ℤ → Option (G × ℤ)) (ε : G × ℤ → K)
    (d κ : Module.End K (commOPE K par).Voa) : Prop where
  /-- The differential annihilates the vacuum. -/
  d_vac : d (Voa.vac _) = 0
  /-- The homotopy annihilates the vacuum. -/
  κ_vac : κ (Voa.vac _) = 0
  /-- The commutators of the differential with the creation operators. -/
  d_op : ∀ a m v, m < 0 → d (Voa.op _ a m v) =
    ((δ (a, m)).elim 0 fun y => ε (a, m) • Voa.op _ y.1 y.2 v) + sgn K (par a) • Voa.op _ a m (d v)
  /-- The commutators of the homotopy with the creation operators. -/
  κ_op : ∀ a m v, m < 0 → κ (Voa.op _ a m v) =
    ((pairingInv δ (a, m)).elim 0 fun x => (ε x)⁻¹ • Voa.op _ x.1 x.2 v) + sgn K (par a) • Voa.op _ a m (κ v)
  /-- The square of the differential is zero. -/
  d_d : ∀ v, d (d v) = 0
  /-- The anticommutator multiplies a monomial by the number of its paired letters. -/
  word : ∀ l : List (G × ℤ), (∀ x ∈ l, x.2 < 0) →
    d (κ (Voa.word _ l)) + κ (d (Voa.word _ l)) = (pairedCount δ l : K) • Voa.word _ l

section Homotopy

variable {par : G → Parity} {δ : G × ℤ → Option (G × ℤ)}

/-- The odd derivations with the values `d(x) = ε_x δ(x)` and `κ(δ(x)) = ε_x⁻¹ x` exist. -/
private theorem ModePairing.exists_operators (P : ModePairing par δ) (ε : G × ℤ → K) :
    ∃ d κ : Module.End K (commOPE K par).Voa, d (Voa.vac _) = 0 ∧ κ (Voa.vac _) = 0 ∧
      (∀ a m v, m < 0 → d (Voa.op _ a m v) =
        ((δ (a, m)).elim 0 fun y => ε (a, m) • Voa.op _ y.1 y.2 v) + sgn K (par a) • Voa.op _ a m (d v)) ∧
      ∀ a m v, m < 0 → κ (Voa.op _ a m v) =
        ((pairingInv δ (a, m)).elim 0 fun x => (ε x)⁻¹ • Voa.op _ x.1 x.2 v) + sgn K (par a) • Voa.op _ a m (κ v) := by
  obtain ⟨d, h1, h2⟩ := exists_modeDerivation (K := K) (par := par) (π := Parity.odd)
    (fun a m => (δ (a, m)).elim 0 fun y => ε (a, m) • Voa.op (commOPE K par) y.1 y.2) fun a b m n hm _ v => by
      rcases h : δ (a, m) with _ | y
      · simp
      · simp only [Option.elim_some, LinearMap.smul_apply]
        rw [comm_op_op, P.par _ _ hm h, smul_comm, map_smul]
  obtain ⟨κ, h3, h4⟩ := exists_modeDerivation (K := K) (par := par) (π := Parity.odd)
    (fun a m => (pairingInv δ (a, m)).elim 0 fun x => (ε x)⁻¹ • Voa.op (commOPE K par) x.1 x.2) fun a b m n _ _ v => by
      rcases h : pairingInv δ (a, m) with _ | x
      · simp
      · obtain ⟨hx, h⟩ := of_pairingInv h
        have e : par x.1 = par a + Parity.odd := by
          rw [P.par _ _ hx h, Parity.add_assoc]; exact (Parity.add_even _).symm
        simp only [Option.elim_some, LinearMap.smul_apply]
        rw [comm_op_op, e, smul_comm, map_smul]
  refine ⟨d, κ, h1, h3, fun a m v hm => (h2 a m v hm).trans (congrArg (· + _) ?_),
    fun a m v hm => (h4 a m v hm).trans (congrArg (· + _) ?_)⟩
  · rcases δ (a, m) with _ | y <;> rfl
  · rcases pairingInv δ (a, m) with _ | y <;> rfl

/-- **The homotopy for pairs of creation operators.** Let `δ` be a pairing of the creation operators, and let `ε_x` be
numbers different from zero. Then there are odd derivations `d` and `κ` of the polynomials with `d(x) = ε_x δ(x)` and
`κ(δ(x)) = ε_x⁻¹ x`, and zero on the other creation operators. They satisfy `d² = 0`, and `dκ + κd` multiplies a
monomial by the number of its paired letters. -/
theorem ModePairing.exists_homotopy (P : ModePairing par δ) {ε : G × ℤ → K} (hε : ∀ x, ε x ≠ 0) :
    ∃ d κ : Module.End K (commOPE K par).Voa, IsPairHomotopy par δ ε d κ := by
  classical
  obtain ⟨d, κ, d0, k0, d1, k1⟩ := P.exists_operators ε
  -- the sign of a partner
  have hs : ∀ x y, x.2 < 0 → δ x = some y → sgn K (par y.1) = -sgn K (par x.1) := fun x y hx h => by
    rw [P.par _ _ hx h, sgn_add, sgn_odd, mul_neg_one]
  -- the commutators with a partner
  have d2 : ∀ x y v, x.2 < 0 → δ x = some y →
      d (Voa.op _ y.1 y.2 v) = -sgn K (par x.1) • Voa.op _ y.1 y.2 (d v) := fun x y v hx h => by
    rw [d1 _ _ _ (P.neg _ _ hx h), show δ (y.1, y.2) = none from P.partner_none _ _ hx h, hs _ _ hx h]
    exact zero_add _
  have k2 : ∀ x y v, x.2 < 0 → δ x = some y →
      κ (Voa.op _ y.1 y.2 v) = (ε x)⁻¹ • Voa.op _ x.1 x.2 v - sgn K (par x.1) • Voa.op _ y.1 y.2 (κ v) :=
    fun x y v hx h => by
      rw [k1 _ _ _ (P.neg _ _ hx h), show pairingInv δ (y.1, y.2) = some x from P.pairingInv_eq hx h, hs _ _ hx h,
        neg_smul, ← sub_eq_add_neg]
      rfl
  -- an operator with a partner is not a partner
  have k3 : ∀ x y v, x.2 < 0 → δ x = some y →
      κ (Voa.op _ x.1 x.2 v) = sgn K (par x.1) • Voa.op _ x.1 x.2 (κ v) := fun x y v hx h => by
    have h1 : pairingInv δ (x.1, x.2) = none := by
      rcases h2 : pairingInv δ (x.1, x.2) with _ | z
      · rfl
      · obtain ⟨hz, h3⟩ := of_pairingInv h2
        exact absurd ((P.partner_none _ _ hz h3).symm.trans h) (Option.some_ne_none _).symm
    rw [k1 _ _ _ hx, h1]
    exact zero_add _
  -- the commutator of `dκ + κd` with a creation operator
  have step : ∀ x v, x.2 < 0 → d (κ (Voa.op _ x.1 x.2 v)) + κ (d (Voa.op _ x.1 x.2 v)) =
      (if IsPaired δ x then Voa.op _ x.1 x.2 v else 0) + Voa.op _ x.1 x.2 (d (κ v) + κ (d v)) := fun x v hx => by
    have e := sgn_mul_self (R := K) (par x.1)
    rcases hy : δ x with _ | y
    · have hy' : ∀ v, d (Voa.op _ x.1 x.2 v) = sgn K (par x.1) • Voa.op _ x.1 x.2 (d v) := fun v => by
        rw [d1 _ _ _ hx, show δ (x.1, x.2) = none from hy]
        exact zero_add _
      rcases hz : pairingInv δ x with _ | z
      · -- an operator that is not paired
        have hz' : ∀ v, κ (Voa.op _ x.1 x.2 v) = sgn K (par x.1) • Voa.op _ x.1 x.2 (κ v) := fun v => by
          rw [k1 _ _ _ hx, show pairingInv δ (x.1, x.2) = none from hz]
          exact zero_add _
        have h : ¬IsPaired δ x := by
          rintro (h | ⟨z, h1, h2⟩)
          · rw [hy] at h; exact absurd h (by simp)
          · rw [P.pairingInv_eq h1 h2] at hz; exact absurd hz (Option.some_ne_none _)
        rw [ite_eq_right h, hy', hz', map_smul, map_smul, hy', hz', map_add]
        linear_combination (norm := module) e • (Voa.op _ x.1 x.2 (d (κ v)) + Voa.op _ x.1 x.2 (κ (d v)))
      · -- a partner
        obtain ⟨h1, h2⟩ := of_pairingInv hz
        have e1 := inv_mul_cancel₀ (hε z)
        have hp : IsPaired δ x := Or.inr ⟨z, h1, h2⟩
        rw [ite_eq_left hp, hy', map_smul, k2 _ _ _ h1 h2, k2 _ _ _ h1 h2, map_sub, map_smul,
          map_smul, hy', d1 _ _ _ h1, show δ (z.1, z.2) = some x from h2, hs _ _ h1 h2, map_add]
        rw [hs _ _ h1 h2] at e
        simp only [Option.elim_some]
        linear_combination (norm := module) e1 • Voa.op _ x.1 x.2 v +
          e • (Voa.op _ x.1 x.2 (d (κ v)) + Voa.op _ x.1 x.2 (κ (d v)))
    · -- an operator with a partner
      have e1 := mul_inv_cancel₀ (hε x)
      have hd : ∀ v, d (Voa.op _ x.1 x.2 v) = ε x • Voa.op _ y.1 y.2 v + sgn K (par x.1) • Voa.op _ x.1 x.2 (d v) :=
        fun v => by rw [d1 _ _ _ hx, show δ (x.1, x.2) = some y from hy]; rfl
      have hp : IsPaired δ x := Or.inl (by rw [hy]; rfl)
      rw [ite_eq_left hp, k3 _ _ _ hx hy, hd, map_smul, hd, map_add, map_smul, map_smul,
        k2 _ _ _ hx hy, k3 _ _ _ hx hy, map_add]
      linear_combination (norm := module) e1 • Voa.op _ x.1 x.2 v +
        e • (Voa.op _ x.1 x.2 (d (κ v)) + Voa.op _ x.1 x.2 (κ (d v)))
  refine ⟨d, κ, d0, k0, d1, k1, fun v => ?_, fun l => ?_⟩
  · -- the square of the differential commutes with the creation operators
    refine Voa.linearMap_ext (f := d ∘ₗ d) (g := 0) (by rw [LinearMap.comp_apply, d0, map_zero]; rfl)
      (fun a m v hm hv => ?_) v
    change d (d v) = 0 at hv
    change d (d (Voa.op _ a m v)) = 0
    rw [d1 _ _ _ hm, map_add, map_smul, d1 _ _ _ hm, hv, map_zero, smul_zero, add_zero]
    rcases hx : δ (a, m) with _ | y
    · simp
    · simp only [Option.elim_some, map_smul]
      rw [d2 _ _ _ hm hx]
      module
  · induction l with
    | nil => intro _; rw [Voa.word_nil, d0, k0, map_zero, map_zero, add_zero]; simp [pairedCount]
    | cons x l ih =>
      intro hl
      obtain ⟨hx, hl'⟩ := List.forall_mem_cons.mp hl
      have hc : pairedCount δ (x :: l) = pairedCount δ l + if IsPaired δ x then 1 else 0 := by
        rw [pairedCount, List.countP_cons]; simp [pairedCount]
      rw [Voa.word_cons, step x _ hx, ih hl', map_smul, hc, Nat.cast_add, add_smul, add_comm]
      by_cases h : IsPaired δ x <;> simp [h]

/-! ### Closed polynomials -/

/-- **Closed polynomials are exact, if every monomial contains a paired letter**, over a field of characteristic zero.
Let `W` be the span of a set of monomials that contain at least one paired letter. If `s` is an element of `W` with
`ds = 0`, then there is an element `u` of `W` with `d(κu) = s`. -/
theorem IsPairHomotopy.exists_eq_of_closed [CharZero K] {ε : G × ℤ → K} {d κ : Module.End K (commOPE K par).Voa}
    (h : IsPairHomotopy par δ ε d κ) {S : Set (List (G × ℤ))}
    (hS : ∀ l ∈ S, (∀ x ∈ l, x.2 < 0) ∧ 0 < pairedCount δ l) {W : Submodule K (commOPE K par).Voa}
    (hW : W = Submodule.span K {v | ∃ l ∈ S, v = Voa.word _ l}) {s : (commOPE K par).Voa} (hs : s ∈ W)
    (h0 : d s = 0) : ∃ u ∈ W, d (κ u) = s := by
  subst hW
  -- the operator `dκ + κd` is invertible on the space
  obtain ⟨u, hu, rfl⟩ : s ∈ (Submodule.span K {v | ∃ l ∈ S, v = Voa.word (commOPE K par) l}).map
      (d ∘ₗ κ + κ ∘ₗ d) := by
    refine (Submodule.span_le.mpr ?_) hs
    rintro _ ⟨l, hl, rfl⟩
    obtain ⟨h1, h2⟩ := hS l hl
    refine ⟨(pairedCount δ l : K)⁻¹ • Voa.word _ l, Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, hl, rfl⟩), ?_⟩
    rw [map_smul]
    change _ • (d (κ (Voa.word _ l)) + κ (d (Voa.word _ l))) = _
    rw [h.word l h1, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr h2.ne'), one_smul]
  have h0 : d (d (κ u) + κ (d u)) = 0 := h0
  refine ⟨u, hu, ?_⟩
  change d (κ u) = d (κ u) + κ (d u)
  -- the vector `du` is a sum of eigenvectors with positive eigenvalues, and `dκ + κd` annihilates it
  have h1 : d u ∈ Submodule.span K {v | ∃ i : ℕ, 0 < i ∧ d (κ v) + κ (d v) = (i : K) • v} := by
    refine (Submodule.span_le (p := (Submodule.span K _).comap d)).mpr ?_ hu
    rintro _ ⟨l, hl, rfl⟩
    obtain ⟨h1, h2⟩ := hS l hl
    refine Submodule.subset_span ⟨_, h2, ?_⟩
    rw [← map_smul, ← h.word l h1, map_add, h.d_d, map_zero, add_zero, h.d_d, zero_add]
  have h2 : d u = 0 := by
    refine eq_zero_of_eigen (f := d ∘ₗ κ + κ ∘ₗ d) (c := (0 : K)) ?_ h1 ?_
    · rintro v ⟨i, hi, hv⟩
      exact ⟨i, by rw [zero_sub]; exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hi.ne')).neg, hv⟩
    · change d (κ (d u)) + κ (d (d u)) = _
      rw [map_add, h.d_d, zero_add] at h0
      rw [h0, h.d_d, map_zero, add_zero, zero_smul]
  rw [h2, map_zero, add_zero]

end Homotopy

end VertexAlgebraTools.LinearOPE
