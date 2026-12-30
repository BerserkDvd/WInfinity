module

public import VertexAlgebraTools.Algebra.DiamondLemma
public import VertexAlgebraTools.OperatorProducts.UniversalAlgebra

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Straightening for Lie superalgebras

`LieData R X` is a Lie superalgebra with a homogeneous basis `X` and a central element that is set equal to one. For a
linear order on `X` the rules

`x y → (-1)^{|x||y|} y x + [x, y]` for `y < x`,  `x x → [x, x]/2` for odd `x`

are confluent (`LieData.confluent`). So a function on the ordered words, without repeated odd letters, extends to all
words such that it is compatible with the commutation relations at all places (`LieData.normal_pair`).

*Proof of the confluence.* Let `x ≥ y ≥ z` be three letters, such that both pairs can be reduced. One can continue both
reductions of the word `x y z` until the letters are in the opposite order. All intermediate words are smaller than
`x y z`. The two results agree by the Jacobi identity. If two of the letters are equal, they are odd, and one has to
divide by two. For `x = y = z` the Jacobi identity says that `3 [[x, x], x] = 0`.

*Source.* The method is the diamond lemma of Bergman, Adv. Math. 29 (1978), 178, Theorem 1.2.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools


/-- A Lie superalgebra with a homogeneous basis `X` and a central element, which is set equal to one. The bracket of
two basis elements is a pair: a linear combination of basis elements and a scalar. -/
structure LieData (R X : Type*) [CommRing R] where
  /-- The parity of a basis element. -/
  par : X → Parity
  /-- The bracket of two basis elements. -/
  br : X → X → (X →₀ R) × R
  /-- The bracket `[x, y]` has the parity `|x| + |y|`. -/
  par_br : ∀ x y c, c ∈ (br x y).1.support → par c = par x + par y
  /-- The bracket of an even and an odd element contains no multiple of the central element. -/
  par_const : ∀ x y, par x + par y = Parity.odd → (br x y).2 = 0
  /-- Skew-symmetry. -/
  skew : ∀ x y, br y x = -Parity.koszulSign R (par x) (par y) • br x y
  /-- The Jacobi identity `[[x,y],z] ± [[y,z],x] = ± [[x,z],y]`. -/
  jacobi : ∀ x y z, Finsupp.linearCombination R (fun c => br c z) (br x y).1 +
      (Parity.koszulSign R (par x) (par y) * Parity.koszulSign R (par x) (par z)) •
        Finsupp.linearCombination R (fun c => br c x) (br y z).1 =
      Parity.koszulSign R (par y) (par z) • Finsupp.linearCombination R (fun c => br c y) (br x z).1

namespace LieData

variable {R X : Type*} [CommRing R] (L : LieData R X)

/-- The sign `(-1)^{|x||y|}`. -/
def sg (x y : X) : R := Parity.koszulSign R (L.par x) (L.par y)

/-- The sign `(-1)^{|x||y|}` is symmetric. -/
private theorem sg_comm (x y : X) : L.sg x y = L.sg y x := Parity.koszulSign_comm _ _ _

/-- The square of the sign `(-1)^{|x||y|}` is one. -/
private theorem sg_mul_self (x y : X) : L.sg x y * L.sg x y = 1 := Parity.koszulSign_mul_self _ _ _

/-- The right adjoint action `v ↦ [v, z]`. -/
private def ad (z : X) : (X →₀ R) × R →ₗ[R] (X →₀ R) × R :=
  (Finsupp.linearCombination R fun c => L.br c z).comp (LinearMap.fst R _ _)

/-- An element of the Lie superalgebra as a combination of words of length one and of the empty word. -/
def shortWords : (X →₀ R) × R →ₗ[R] (List X →₀ R) :=
  (Finsupp.lmapDomain R R fun c => [c]).coprod (Finsupp.lsingle [])

section Order

variable [LinearOrder X]

/-- The number of inversions of a word. -/
def inversions : List X → ℕ
  | [] => 0
  | a :: w => inversions w + w.countP fun b => decide (b < a)

/-- The exchange of two neighbouring letters in the wrong order decreases the number of inversions. -/
private theorem inversions_swap (p q : List X) {a b : X} (h : b < a) :
    inversions (p ++ b :: a :: q) < inversions (p ++ a :: b :: q) := by
  induction p with
  | nil =>
    simp only [List.nil_append, inversions, List.countP_cons, decide_eq_true_eq, ite_eq_left h,
      ite_eq_right (not_lt.mpr h.le)]
    omega
  | cons i p ih =>
    simp only [List.cons_append, inversions, List.countP_append, List.countP_cons]
    omega

variable [Algebra ℚ R]

/-- The reduction of a pair of letters `x y`: it is `(-1)^{|x||y|} y x + [x, y]` for `x ≠ y`, and `[x, x]/2` for
`x = y`. -/
def reduct (x y : X) : List X →₀ R :=
  if x = y then ratHalf R • shortWords (L.br x x)
  else L.sg x y • Finsupp.single [y, x] 1 + shortWords (L.br x y)

/-- The words that occur in the reduction of a pair. -/
theorem mem_support_reduct {x y : X} {t : List X} (ht : t ∈ (L.reduct x y).support) :
    (t = [y, x] ∧ x ≠ y) ∨ (∃ c ∈ (L.br x y).1.support, t = [c]) ∨ (t = [] ∧ (L.br x y).2 ≠ 0) := by
  classical
  have short : ∀ v : (X →₀ R) × R, t ∈ (shortWords v).support →
      (∃ c ∈ v.1.support, t = [c]) ∨ (t = [] ∧ v.2 ≠ 0) := by
    intro v hv
    rcases Finset.mem_union.mp (Finsupp.support_add hv) with h1 | h1
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h1)
      exact Or.inl ⟨c, hc, rfl⟩
    · refine Or.inr ⟨Finset.mem_singleton.mp (Finsupp.support_single_subset h1), fun h2 => ?_⟩
      have h3 : t ∈ (Finsupp.single [] v.2 : List X →₀ R).support := h1
      rw [h2, Finsupp.single_zero] at h3
      exact absurd h3 (Finset.notMem_empty _)
  unfold reduct at ht
  split_ifs at ht with e
  · subst e
    exact Or.inr (short _ (Finsupp.support_smul ht))
  · rcases Finset.mem_union.mp (Finsupp.support_add ht) with h1 | h1
    · exact Or.inl ⟨Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul h1)), e⟩
    · exact Or.inr (short _ h1)

/-- The rules for straightening. A pair `x y` is reducible if `y < x`, or if `x = y` is odd. The rank of a word is the
pair of its length and of the number of its inversions. -/
def rules : RewritingRules R X where
  Red x y := y < x ∨ x = y ∧ L.par x = Parity.odd
  red := L.reduct
  rank w := toLex (w.length, inversions w)
  rank_lt p x y q t h ht := by
    have len : t.length ≤ 1 → toLex ((p ++ t ++ q).length, inversions (p ++ t ++ q)) <
        toLex ((p ++ x :: y :: q).length, inversions (p ++ x :: y :: q)) := fun h1 =>
      Prod.Lex.left _ _ (by simp only [List.length_append, List.length_cons]; omega)
    rcases L.mem_support_reduct ht with ⟨rfl, e⟩ | ⟨c, -, rfl⟩ | ⟨rfl, -⟩
    · have h4 := inversions_swap p q (h.resolve_right fun h4 => e h4.1)
      rw [show p ++ [y, x] ++ q = p ++ y :: x :: q by simp,
        show (p ++ y :: x :: q).length = (p ++ x :: y :: q).length by simp]
      exact Prod.Lex.right _ h4
    · exact len le_rfl
    · exact len (Nat.zero_le _)

/-- The exchange of two neighbouring letters in the wrong order decreases the rank. -/
theorem rank_swap (p q : List X) {x y : X} (h : y < x) :
    L.rules.rank (p ++ y :: x :: q) < L.rules.rank (p ++ x :: y :: q) := by
  change toLex _ < toLex _
  rw [show (p ++ y :: x :: q).length = (p ++ x :: y :: q).length by simp]
  exact Prod.Lex.right _ (inversions_swap p q h)

variable {M : Type*} [AddCommGroup M] [Module R M] (f : List X → M)

/-- The value of `f` at `p v q`, where `v` is an element of the Lie superalgebra: `∑ v(c) f(p c q) + v(1) f(p q)`. -/
def put (p q : List X) : (X →₀ R) × R →ₗ[R] M := (RewritingRules.ev f p q).comp shortWords

omit [LinearOrder X] [Algebra ℚ R] in
/-- The value of `put` as a sum of a linear and a constant term. -/
theorem put_apply (p q : List X) (v : (X →₀ R) × R) : put f p q v =
    Finsupp.linearCombination R (fun c => f (p ++ c :: q)) v.1 + v.2 • f (p ++ q) := by
  simp only [put, shortWords, RewritingRules.ev, LinearMap.comp_apply, LinearMap.coprod_apply, map_add,
    Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain, Finsupp.lsingle_apply,
    Finsupp.linearCombination_single, List.append_nil]
  congr 1
  refine congrArg (fun g => Finsupp.linearCombination R g v.1) (funext fun c => ?_)
  simp

/-- The value of the reduction of two different letters `xy`: the exchanged letters and the bracket. -/
theorem ev_red_ne (p q : List X) {x y : X} (h : x ≠ y) : RewritingRules.ev f p q (L.rules.red x y) =
    L.sg x y • f (p ++ y :: x :: q) + put f p q (L.br x y) := by
  change RewritingRules.ev f p q (L.reduct x y) = _
  unfold reduct
  rw [ite_eq_right h, map_add, map_smul]
  simp [RewritingRules.ev, put]

/-- The value of the reduction of a repeated odd letter: `xx = [x,x]/2`. -/
theorem ev_red_self (p q : List X) (x : X) :
    RewritingRules.ev f p q (L.rules.red x x) = ratHalf R • put f p q (L.br x x) := by
  change RewritingRules.ev f p q (L.reduct x x) = _
  unfold reduct
  rw [ite_eq_left rfl, map_smul]
  rfl

omit [LinearOrder X] in
/-- The bracket of an even letter with itself is zero. -/
private theorem br_self {x : X} (h : L.par x = Parity.even) : L.br x x = 0 := by
  have h1 : L.br x x = -L.br x x := by
    have h1 := L.skew x x
    rw [h, Parity.koszulSign_even_left] at h1
    refine h1.trans (Prod.ext ?_ ?_)
    · exact neg_one_smul R (L.br x x).1
    · exact neg_one_smul R (L.br x x).2
  have h2 : ratHalf R • (L.br x x + L.br x x) = L.br x x := by
    rw [smul_add, ← add_smul, ratHalf_add_ratHalf, one_smul]
  rw [← h2, add_eq_zero_iff_eq_neg.mpr h1, smul_zero]

variable {f}

/-- The commutation relation at a place, for functions that are good at all words of this length. -/
theorem pair {p q : List X} (x y : X) (h : ∀ w : List X, w.length = p.length + q.length + 2 → L.rules.Good f w) :
    f (p ++ x :: y :: q) = L.sg x y • f (p ++ y :: x :: q) + put f p q (L.br x y) := by
  rcases lt_trichotomy x y with e | e | e
  · have h1 := h (p ++ y :: x :: q) (by simp; omega) p y x q (Or.inl e) rfl
    rw [ev_red_ne L f p q e.ne'] at h1
    rw [h1, L.skew x y, map_smul, L.sg_comm y x, smul_add, smul_smul, smul_smul, L.sg_mul_self]
    have h2 : L.sg x y * -Parity.koszulSign R (L.par x) (L.par y) = -1 := by
      rw [mul_neg]; exact congrArg _ (L.sg_mul_self x y)
    rw [h2]
    module
  · subst e
    cases hp : L.par x with
    | even =>
      rw [L.br_self hp, map_zero, add_zero, sg, hp, Parity.koszulSign_even_left, one_smul]
    | odd =>
      have h1 := h (p ++ x :: x :: q) (by simp; omega) p x x q (Or.inr ⟨rfl, hp⟩) rfl
      rw [ev_red_self] at h1
      rw [sg, hp, Parity.koszulSign_odd_odd, neg_one_smul, eq_neg_add_iff_add_eq, h1, ← add_smul,
        ratHalf_add_ratHalf, one_smul]
  · have h1 := h (p ++ x :: y :: q) (by simp; omega) p x y q (Or.inl e) rfl
    rwa [ev_red_ne L f p q e.ne'] at h1

/-- Moving a letter past a homogeneous element. -/
private theorem move {p q : List X} (z : X) {v : (X →₀ R) × R} {π : Parity} (hv : ∀ c ∈ v.1.support, L.par c = π)
    (hc : π = Parity.odd → v.2 = 0)
    (h : ∀ w : List X, w.length = p.length + q.length + 2 → L.rules.Good f w) :
    put f p (z :: q) v =
      Parity.koszulSign R π (L.par z) • put f (p ++ [z]) q v + put f p q (L.ad z v) := by
  have h1 : Finsupp.linearCombination R (fun c => f (p ++ c :: z :: q)) v.1 =
      Parity.koszulSign R π (L.par z) • Finsupp.linearCombination R (fun c => f (p ++ [z] ++ c :: q)) v.1 +
        put f p q (L.ad z v) := by
    rw [ad, LinearMap.comp_apply, LinearMap.fst_apply, LinearOPE.map_linComb,
      ← LinearOPE.linComb_smul, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
      Finsupp.linearCombination_apply, ← Finsupp.sum_add]
    refine Finsupp.sum_congr fun c hc' => ?_
    rw [L.pair c z h, sg, hv c hc', smul_add, List.append_assoc, List.singleton_append]
  have h2 : v.2 • f (p ++ z :: q) = Parity.koszulSign R π (L.par z) • v.2 • f (p ++ [z] ++ q) := by
    rw [List.append_assoc, List.singleton_append]
    cases π with
    | even => rw [Parity.koszulSign_even_left, one_smul]
    | odd => rw [hc rfl, zero_smul, smul_zero]
  rw [put_apply, h1, h2, put_apply (R := R) f (p ++ [z]), smul_add]
  abel

/-- A letter `z` can be moved from the right to the left of a bracket `[x,y]`. -/
private theorem move_br {p q : List X} (x y z : X)
    (h : ∀ w : List X, w.length = p.length + q.length + 2 → L.rules.Good f w) :
    put f p (z :: q) (L.br x y) =
      (L.sg x z * L.sg y z) • put f (p ++ [z]) q (L.br x y) + put f p q (L.ad z (L.br x y)) := by
  rw [L.move z (L.par_br x y) (L.par_const x y) h, Parity.koszulSign_add_left]
  rfl

/-- **The rules are confluent**, by the Jacobi identity. -/
theorem confluent : L.rules.Confluent M := by
  intro f p q x y z hxy hyz ih
  -- all words of smaller length are good
  have short : ∀ w : List X, w.length = p.length + q.length + 2 → L.rules.Good f w := fun w hw =>
    ih w (Prod.Lex.left _ _ (by simp; omega))
  have mz := L.move_br x y z short
  have mx := L.move_br y z x short
  have my := L.move_br x z y short
  have jac := congrArg (put f p q) (L.jacobi x y z)
  rw [map_add, map_smul, map_smul] at jac
  change put f p q (L.ad z (L.br x y)) + (L.sg x y * L.sg x z) • put f p q (L.ad x (L.br y z)) =
    L.sg y z • put f p q (L.ad y (L.br x z)) at jac
  have good : ∀ {w : List X} (p' : List X) (u v : X) (q' : List X), L.rules.rank w <
      L.rules.rank (p ++ x :: y :: z :: q) → w = p' ++ u :: v :: q' → L.rules.Red u v →
      f w = RewritingRules.ev f p' q' (L.rules.red u v) := fun p' u v q' hw e hr => ih _ hw p' u v q' hr e
  have swap := fun (p' q' : List X) {u v : X} => L.rank_swap p' q' (x := u) (y := v)
  have ha := L.sg_mul_self x y
  have hb := L.sg_mul_self x z
  have hc := L.sg_mul_self y z
  have hh := ratHalf_add_ratHalf (R := R)
  have odd_self : ∀ u, L.par u = Parity.odd → L.sg u u = -1 := fun u hu => by
    rw [sg, hu, Parity.koszulSign_odd_odd]
  by_cases e1 : x = y <;> by_cases e2 : y = z
  · -- `x x x`
    subst e1; subst e2
    have hx := (hxy.resolve_left (lt_irrefl _)).2
    rw [odd_self x hx] at mz jac
    have h0 : put f p q (L.ad x (L.br x x)) = 0 := by
      have h3 : algebraMap ℚ R (1 / 3) * 3 = 1 := by
        rw [← map_ofNat (algebraMap ℚ R) 3, ← map_mul]; norm_num
      linear_combination (norm := module) algebraMap ℚ R (1 / 3) • jac - h3 • put f p q (L.ad x (L.br x x))
    rw [ev_red_self, ev_red_self, mz, h0]
    module
  · -- `x x z`
    subst e1
    have hx := (hxy.resolve_left (lt_irrefl _)).2
    have hz : z < x := hyz.resolve_right fun h => e2 h.1
    have s2 := swap (p ++ [x]) q hz
    have s3 := swap p (x :: q) hz
    simp only [List.append_assoc, List.singleton_append] at s2 s3
    have g3 := good p x z (x :: q) s2 rfl (Or.inl hz)
    have g4 := good (p ++ [z]) x x q (s3.trans s2) (by simp) (Or.inr ⟨rfl, hx⟩)
    rw [ev_red_ne L f _ _ hz.ne'] at g3
    rw [ev_red_self] at g4
    rw [odd_self x hx] at my jac
    rw [L.sg_comm z x] at my
    rw [ev_red_self, ev_red_ne L f _ _ hz.ne', List.append_assoc, List.singleton_append]
    linear_combination (norm := module) ratHalf R • mz - L.sg x z • g3 - (L.sg x z * L.sg x z) • g4 -
      L.sg x z • my + ratHalf R • jac + hb • put f (p ++ [x]) q (L.br x z) +
      hh • (L.sg x z • put f p q (L.ad x (L.br x z)))
  · -- `x y y`
    subst e2
    have hy := (hyz.resolve_left (lt_irrefl _)).2
    have hx : y < x := hxy.resolve_right fun h => e1 h.1
    have s1 := swap p (y :: q) hx
    have s2 := swap (p ++ [y]) q hx
    simp only [List.append_assoc, List.singleton_append] at s1 s2
    have g1 := good (p ++ [y]) x y q s1 (by simp) (Or.inl hx)
    have g2 := good p y y (x :: q) (s2.trans s1) rfl (Or.inr ⟨rfl, hy⟩)
    rw [ev_red_ne L f _ _ hx.ne', List.append_assoc, List.singleton_append] at g1
    rw [ev_red_self] at g2
    rw [odd_self y hy] at mz jac
    rw [L.sg_comm y x] at mx
    rw [ev_red_self, ev_red_ne L f _ _ hx.ne']
    linear_combination (norm := module) L.sg x y • g1 + (L.sg x y * L.sg x y) • g2 +
      (L.sg x y * L.sg x y * ratHalf R) • mx + mz + ratHalf R • jac +
      ha • (((L.sg x y * L.sg x y + 1) * ratHalf R) • put f (p ++ [x]) q (L.br y y)) -
      hh • put f p q (L.ad y (L.br x y))
  · have h1 : y < x := hxy.resolve_right fun h => e1 h.1
    have h2 : z < y := hyz.resolve_right fun h => e2 h.1
    have h3 := h2.trans h1
    have s1 := swap p (z :: q) h1
    have s2 := swap (p ++ [y]) q h3
    have s3 := swap (p ++ [x]) q h2
    have s4 := swap p (y :: q) h3
    simp only [List.append_assoc, List.singleton_append] at s1 s2 s3 s4
    have g1 := good (p ++ [y]) x z q s1 (by simp) (Or.inl h3)
    have g2 := good p y z (x :: q) (s2.trans s1) rfl (Or.inl h2)
    have g3 := good p x z (y :: q) s3 rfl (Or.inl h3)
    have g4 := good (p ++ [z]) x y q (s4.trans s3) (by simp) (Or.inl h1)
    rw [ev_red_ne L f _ _ h3.ne', List.append_assoc, List.singleton_append] at g1
    rw [ev_red_ne L f _ _ h2.ne'] at g2
    rw [ev_red_ne L f _ _ h3.ne'] at g3
    rw [ev_red_ne L f _ _ h1.ne', List.append_assoc, List.singleton_append] at g4
    rw [L.sg_comm y x, L.sg_comm z x] at mx
    rw [L.sg_comm z y] at my
    rw [ev_red_ne L f _ _ h1.ne', ev_red_ne L f _ _ h2.ne', List.append_assoc, List.singleton_append]
    linear_combination (norm := module) L.sg x y • g1 + (L.sg x y * L.sg x z) • g2 - L.sg y z • g3 -
      (L.sg y z * L.sg x z) • g4 + mz + (L.sg x y * L.sg x z) • mx - L.sg y z • my + jac +
      ha • ((L.sg x z * L.sg x z) • put f (p ++ [x]) q (L.br y z)) + hb • put f (p ++ [x]) q (L.br y z) -
      L.sg x y • (hc • put f (p ++ [y]) q (L.br x z))

/-- For the extension of a function from the ordered words the commutation relations hold at all places. -/
theorem normal_pair (f : List X → M) (p q : List X) (x y : X) :
    L.rules.normal f (p ++ x :: y :: q) = L.sg x y • L.rules.normal f (p ++ y :: x :: q) +
      put (L.rules.normal f) p q (L.br x y) :=
  L.pair x y fun w _ => L.rules.normal_good f L.confluent w

end Order

end LieData

end VertexAlgebraTools
