module

public import VertexAlgebraTools.Representations.SymmetricPowers
public import VertexAlgebraTools.Algebra.TensorCoordinates

import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The symmetric algebra of the defining representation of `𝔤𝔩(M|L)`

Let `e_r`, `r ∈ R`, be supercommuting variables with the parities `q`. The symmetric powers `Sym^b(V)` of
`Representations.SymmetricPowers` have the basis of the monomials `e^m` of degree `b`. This file puts all degrees
together, and it describes the polynomials by means of the multiplications with the variables. The field has
characteristic zero.

* `symAll K q`: **the symmetric algebra** `S = ⨁_b Sym^b(V)` as a representation of `𝔤𝔩(R)`. A basis vector is a pair of
  a degree `b` and of an exponent `m` of this degree. `symOne q` is the monomial `1`.
* `mulAll K q r`: **the multiplication with `e_r`** on `S`. The multiplications supercommute (`mulAll_mulAll`).
  `symAll_op_mulAll` is the relation `E_ab e_r = (-1)^((|a|+|b|)|r|) e_r E_ab + δ_br e_a`, and `symAll_op_one` says that
  the matrix units annihilate the monomial `1`. `symAll_signOp_mulAll` is the relation with the sign operators, and
  `wtOp_mulAll` the relation with the operator of the weight, if every variable `e_r` has an integral weight `κ r`.
* `evalOp q B`: **the value of a polynomial at supercommuting operators** `B_r`, `r ∈ R`, on a vector space. The
  monomial `e^m` is mapped to the ordered product of the powers `B_r^(m r)`. The value of `e_r u` is `B_r` times the
  value of `u` (`evalOp_mulAll`). An operator that commutes with the `B_r` up to signs commutes with the values up to
  signs (`mul_evalOp`).

*Proofs.* In `Representations.SymmetricPowers` the multiplications and the derivatives are defined on a larger space,
whose basis consists of all functions `m : R → ℕ`. A monomial in `S` is determined by its exponent, so `S` is a subspace
of the larger space (`allIncl`), and the relations on `S` follow from those on the larger space. For the value of a
polynomial one has to move the operator `B_r` to its place in the ordered product. This gives the sign in the definition
of the multiplication, and the square of `B_r` is zero if `r` is odd.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open LinearOPE

namespace GlRep

/-! ### Diagonal operators and signs -/

section Diagonal

variable {K : Type*} [Field K] {R : Type*} [Fintype R] [DecidableEq R] {q : R → Parity}

/-- The operator that multiplies the monomial with the exponent `m` by the number `c m`. -/
private def scaleOp (c : (R → ℕ) → K) : Module.End K ((R → ℕ) →₀ K) :=
  Finsupp.linearCombination K fun m => Finsupp.single m (c m)

omit [Fintype R] [DecidableEq R] in
private theorem scaleOp_single (c : (R → ℕ) → K) (m : R → ℕ) (x : K) :
    scaleOp c (Finsupp.single m x) = Finsupp.single m (x * c m) := by
  rw [scaleOp, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul]

/-- The exchange of a multiplication and a diagonal operator. -/
private theorem scaleOp_mulVar (c : (R → ℕ) → K) (r : R) (v : (R → ℕ) →₀ K) :
    scaleOp c (mulVar K q r v) = mulVar K q r (scaleOp (fun m => c (m + Pi.single r 1)) v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | single m x =>
    rw [mulVar_single, scaleOp_single, scaleOp_single, mulVar_single]
    congr 1
    ring

omit [DecidableEq R] in
/-- **The parity of a weight** whose entries are natural numbers `m i`: the sign `(-1)^(s|m|)` is the product of the
signs `(-1)^(s|i|)`, each to the power `m i`. -/
private theorem koszulSign_weightParity (s : Parity) (m : R → ℕ) :
    Parity.koszulSign K s (weightParity q fun i => (m i : ℤ)) = ∏ i, Parity.koszulSign K s (q i) ^ m i := by
  cases s
  · simp
  · have h1 : (∑ i, if q i = .odd then (m i : ℤ) else 0) = ((∑ i, if q i = .odd then m i else 0 : ℕ) : ℤ) := by
      push_cast
      rfl
    have h2 : ∀ i, Parity.koszulSign K .odd (q i) ^ m i = (-1) ^ (if q i = .odd then m i else 0) := fun i => by
      cases h : q i <;> simp
    rw [Finset.prod_congr rfl fun i _ => h2 i, Finset.prod_pow_eq_pow_sum, weightParity, h1]
    simp only [Int.even_natCast]
    split_ifs with h
    · rw [h.neg_one_pow, Parity.koszulSign_even_right]
    · rw [(Nat.not_even_iff_odd.mp h).neg_one_pow, Parity.koszulSign_odd_odd]

end Diagonal

/-! ### All symmetric powers -/

section SymAll

variable (K : Type*) [Field K] {R : Type*} [Fintype R] [DecidableEq R] (q : R → Parity)

omit [DecidableEq R] in
/-- The monomial `1`. -/
def symOne : Σ b, SymIndex q b := ⟨0, 0, fun _ _ => Nat.zero_le _, by simp⟩

omit [DecidableEq R] in
/-- A monomial is determined by its exponent. -/
private theorem exponent_injective : Function.Injective fun s : Σ b, SymIndex q b => s.2.1 := by
  rintro ⟨b, m, hm⟩ ⟨b', m', hm'⟩ (h : m = m')
  subst h
  obtain rfl : b = b' := hm.2.symm.trans hm'.2
  rfl

/-- The inclusion of the symmetric algebra in the space with the basis of all functions `R → ℕ`. -/
def allIncl : ((Σ b, SymIndex q b) →₀ K) →ₗ[K] ((R → ℕ) →₀ K) := Finsupp.lmapDomain K K fun s => s.2.1

omit [DecidableEq R] in
/-- The inclusion maps monomials to monomials. -/
theorem allIncl_single (s : Σ b, SymIndex q b) (c : K) :
    allIncl K q (Finsupp.single s c) = Finsupp.single s.2.1 c := Finsupp.mapDomain_single

omit [DecidableEq R] in
/-- The inclusion is injective. -/
theorem allIncl_injective : Function.Injective (allIncl K q) := Finsupp.mapDomain_injective (exponent_injective q)

/-- The multiplication with a variable on the larger space maps the symmetric algebra to itself. -/
private theorem exists_allIncl_eq_mulVar (r : R) (u : (Σ b, SymIndex q b) →₀ K) :
    ∃ v, allIncl K q v = mulVar K q r (allIncl K q u) := by
  induction u using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add u v hu hv =>
    obtain ⟨u', hu⟩ := hu
    obtain ⟨v', hv⟩ := hv
    exact ⟨u' + v', by simp only [map_add, hu, hv]⟩
  | single s c =>
    obtain ⟨b, m, hm⟩ := s
    rw [allIncl_single, mulVar_single]
    dsimp only
    by_cases h : upCoeff K (q r) (m r) = 0
    · exact ⟨0, by rw [h, mul_zero, mul_zero, Finsupp.single_zero, map_zero]⟩
    · exact ⟨Finsupp.single ⟨b + 1, _, hm.add (hm.eq_zero_of_upCoeff_ne_zero h)⟩ _, allIncl_single ..⟩

/-- **The multiplication with the variable `e_r`** on the symmetric algebra. -/
def mulAll (r : R) : Module.End K ((Σ b, SymIndex q b) →₀ K) :=
  (LinearEquiv.ofInjective (allIncl K q) (allIncl_injective K q)).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict _ (mulVar K q r ∘ₗ allIncl K q) (by exact exists_allIncl_eq_mulVar K q r)

/-- The multiplication with a variable in terms of all functions `R → ℕ`. -/
theorem allIncl_mulAll (r : R) (u : (Σ b, SymIndex q b) →₀ K) :
    allIncl K q (mulAll K q r u) = mulVar K q r (allIncl K q u) :=
  congrArg Subtype.val ((LinearEquiv.ofInjective (allIncl K q) (allIncl_injective K q)).apply_symm_apply _)

/-- The multiplications with two variables commute up to the sign. -/
theorem mulAll_mulAll (r r' : R) (u : (Σ b, SymIndex q b) →₀ K) : mulAll K q r (mulAll K q r' u) =
    Parity.koszulSign K (q r) (q r') • mulAll K q r' (mulAll K q r u) := by
  refine allIncl_injective K q ?_
  rw [map_smul, allIncl_mulAll, allIncl_mulAll, allIncl_mulAll, allIncl_mulAll, mulVar_mulVar]

omit [DecidableEq R] in
/-- A diagonal operator on the symmetric algebra in terms of the larger space. -/
private theorem allIncl_diag {c : (Σ b, SymIndex q b) → K} {c' : (R → ℕ) → K} (h : ∀ s, c s = c' s.2.1)
    (u : (Σ b, SymIndex q b) →₀ K) : allIncl K q (Finsupp.linearCombination K (fun s => Finsupp.single s (c s)) u) =
      scaleOp c' (allIncl K q u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | single s x =>
    rw [Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul, allIncl_single, allIncl_single,
      scaleOp_single, h]

/-- **The weight operator and the multiplications.** Let the variable `e_r` have the weight `κ r`. The commutator of the
operator that multiplies every monomial by its weight and of the multiplication with `e_r` is `κ r` times the latter. -/
theorem wtOp_mulAll (κ : R → ℤ) (r : R) (u : (Σ b, SymIndex q b) →₀ K) :
    wtOp K (fun s : Σ b, SymIndex q b => ∑ i, (s.2.1 i : ℤ) * κ i) (mulAll K q r u) =
      mulAll K q r (wtOp K (fun s => ∑ i, (s.2.1 i : ℤ) * κ i) u) + (κ r : K) • mulAll K q r u := by
  have h1 := allIncl_diag K q (c := fun s => ((∑ i, (s.2.1 i : ℤ) * κ i : ℤ) : K))
    (c' := fun m => ((∑ i, (m i : ℤ) * κ i : ℤ) : K)) fun _ => rfl
  refine allIncl_injective K q ?_
  rw [map_add, map_smul, allIncl_mulAll]
  refine (h1 _).trans ?_
  rw [allIncl_mulAll, scaleOp_mulVar]
  have h2 : ∀ v, scaleOp (fun m : R → ℕ => ((∑ i, ((m + Pi.single r 1 : R → ℕ) i : ℤ) * κ i : ℤ) : K)) v =
      scaleOp (fun m => ((∑ i, (m i : ℤ) * κ i : ℤ) : K)) v + (κ r : K) • v := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv, smul_add]; abel
    | single m x =>
      rw [scaleOp_single, scaleOp_single, Finsupp.smul_single, ← Finsupp.single_add, smul_eq_mul]
      have h3 : ∑ i, ((m + Pi.single r 1 : R → ℕ) i : ℤ) * κ i = ∑ i, (m i : ℤ) * κ i + κ r := by
        have h4 : ∀ i, ((m + Pi.single r 1 : R → ℕ) i : ℤ) * κ i = (m i : ℤ) * κ i + if i = r then κ i else 0 :=
          fun i => by
            rw [Pi.add_apply, Pi.single_apply]
            split_ifs <;> push_cast <;> ring
        rw [Finset.sum_congr rfl fun i _ => h4 i, Finset.sum_add_distrib, Finset.sum_ite_eq',
          ite_eq_left (Finset.mem_univ r)]
      rw [h3]
      congr 1
      push_cast
      ring
  rw [h2, map_add, map_smul]
  exact congrArg (mulVar K q r · + _) (h1 u).symm

variable [CharZero K]

/-- **The symmetric algebra** of the defining representation: the direct sum of all symmetric powers. -/
def symAll : GlRep K q (Σ b, SymIndex q b) := sigma fun b => sym K q b

/-- The sign `(-1)^(s|t|)` for a monomial `t` is the product of the signs for the variables. -/
private theorem koszulSign_symAll_par (s : Parity) (t : Σ b, SymIndex q b) :
    Parity.koszulSign K s ((symAll K q).par t) = ∏ i, Parity.koszulSign K s (q i) ^ t.2.1 i := by
  rw [← koszulSign_weightParity]
  refine congrArg (Parity.koszulSign K s) ((sym_par (K := K) t.2).trans (congrArg (weightParity q)
    (funext fun i => ?_)))
  exact sym_wt (K := K) t.2 i

/-- The matrix units in terms of all functions `R → ℕ`. -/
private theorem allIncl_op (x : R × R) (u : (Σ b, SymIndex q b) →₀ K) :
    allIncl K q ((symAll K q).op x u) = symOp K q x (allIncl K q u) := by
  have h0 : ∀ b v, allIncl K q (sigmaIncl K (fun b => SymIndex q b) b v) = setIncl K (IsSymIndex q b) v := fun b v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | single s c => rw [sigmaIncl_single, allIncl_single, setIncl_single]
  refine LinearMap.congr_fun (linearMap_ext_sigma (f := allIncl K q ∘ₗ (symAll K q).op x)
    (g := symOp K q x ∘ₗ allIncl K q) fun b v => ?_) u
  rw [LinearMap.comp_apply, LinearMap.comp_apply, symAll, ← (isHom_sigmaIncl (fun b => sym K q b) b).map_op, h0, h0,
    ← symAlg_op]
  exact (isHom_setIncl _ _).map_op x v

/-- **The commutation relation of the matrix units and the multiplications**:
`E_ab (e_r u) = (-1)^((|a|+|b|)|r|) e_r E_ab u + δ_br e_a u`. -/
theorem symAll_op_mulAll (a b r : R) (u : (Σ b, SymIndex q b) →₀ K) :
    (symAll K q).op (a, b) (mulAll K q r u) = Parity.koszulSign K (q a + q b) (q r) •
      mulAll K q r ((symAll K q).op (a, b) u) + if b = r then mulAll K q a u else 0 := by
  refine allIncl_injective K q ?_
  have h1 : allIncl K q (if b = r then mulAll K q a u else 0) =
      if b = r then mulVar K q a (allIncl K q u) else 0 := by
    split_ifs
    · exact allIncl_mulAll K q a u
    · exact map_zero _
  rw [map_add, map_smul, allIncl_op, allIncl_mulAll, allIncl_mulAll, allIncl_op, h1, symOp, LinearMap.comp_apply,
    LinearMap.comp_apply, derVar_mulVar, map_add, map_smul, mulVar_mulVar K q a r, smul_smul,
    Parity.koszulSign_add_left, mul_comm (Parity.koszulSign K (q a) (q r))]
  congr 1
  split_ifs
  · rfl
  · exact map_zero _

/-- The matrix units annihilate the polynomial `1`. -/
theorem symAll_op_one (x : R × R) : (symAll K q).op x (Finsupp.single (symOne q) 1) = 0 := by
  refine allIncl_injective K q ?_
  obtain ⟨a, b⟩ := x
  rw [allIncl_op, allIncl_single, map_zero, symOp_single]
  have h1 : downCoeff K (q b) ((symOne q).2.1 b) = 0 := by
    change downCoeff K (q b) 0 = 0
    cases q b <;> simp [downCoeff]
  rw [h1]
  simp

/-- **The sign operators and the multiplications**: the multiplication with `e_r` changes the parity of a polynomial by
the parity of `r`. -/
theorem symAll_signOp_mulAll (s : Parity) (r : R) (u : (Σ b, SymIndex q b) →₀ K) :
    (symAll K q).signOp s (mulAll K q r u) =
      Parity.koszulSign K s (q r) • mulAll K q r ((symAll K q).signOp s u) := by
  have h1 := allIncl_diag K q (c := fun t => Parity.koszulSign K s ((symAll K q).par t))
    (c' := fun m => ∏ i, Parity.koszulSign K s (q i) ^ m i) (koszulSign_symAll_par K q s)
  refine allIncl_injective K q ?_
  rw [map_smul, allIncl_mulAll]
  refine (h1 _).trans ?_
  rw [allIncl_mulAll, scaleOp_mulVar, ← map_smul]
  refine congrArg _ (Eq.trans ?_ (congrArg (_ • ·) (h1 u).symm))
  generalize allIncl K q u = v
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv, smul_add]
  | single m x =>
    rw [scaleOp_single, scaleOp_single, Finsupp.smul_single, smul_eq_mul]
    congr 1
    have h2 : ∀ i, Parity.koszulSign K s (q i) ^ (m + Pi.single r 1 : R → ℕ) i =
        Parity.koszulSign K s (q i) ^ m i * if i = r then Parity.koszulSign K s (q r) else 1 := fun i => by
      rw [Pi.add_apply, pow_add, Pi.single_apply]
      split_ifs with h
      · rw [h, pow_one]
      · rw [pow_zero]
    rw [Finset.prod_congr rfl fun i _ => h2 i, Finset.prod_mul_distrib, Finset.prod_ite_eq',
      ite_eq_left (Finset.mem_univ r)]
    ring

end SymAll

/-! ### Polynomials in supercommuting operators -/

section Evaluation

variable {K : Type*} [Field K] {R : Type*} [Fintype R] [DecidableEq R] {q : R → Parity} {V : Type*} [AddCommGroup V]
  [Module K V] (B : R → Module.End K V)

omit [DecidableEq R] in
/-- The product of the powers `B_r^(m r)` of operators, in the order of the index set that is used for the signs of the
symmetric algebra. -/
def monOp (m : R → ℕ) : Module.End K V := ((List.finRange (Fintype.card R)).map fun k =>
  B ((Fintype.equivFin R).symm k) ^ m ((Fintype.equivFin R).symm k)).prod

omit [Fintype R] [DecidableEq R] in
/-- An operator that commutes with the `B_r` up to signs commutes with a product of powers up to a sign. -/
private theorem mul_prod_map {A : Module.End K V} {ε : R → K} (hA : ∀ r, A * B r = ε r • (B r * A)) (m : R → ℕ)
    (L : List R) : A * (L.map fun k => B k ^ m k).prod =
      (L.map fun k => ε k ^ m k).prod • ((L.map fun k => B k ^ m k).prod * A) := by
  have h1 : ∀ r j, A * B r ^ j = ε r ^ j • (B r ^ j * A) := fun r j => by
    have h2 : SemiconjBy A (B r) (ε r • B r) := by rw [SemiconjBy, hA, smul_mul_assoc]
    rw [(h2.pow_right j).eq, smul_pow, smul_mul_assoc]
  induction L with
  | nil => simp
  | cons k L ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [← mul_assoc, h1, smul_mul_assoc, mul_assoc, ih, mul_smul_comm, smul_smul, mul_assoc]

omit [Fintype R] in
/-- The multiplication of an ordered product of powers with one of the operators from the left. -/
private theorem mul_prod_map_self {ε : R → R → K} (hB : ∀ r r', B r * B r' = ε r r' • (B r' * B r)) {e : R → ℕ}
    (m : R → ℕ) {L : List R} (hL : L.Pairwise fun a b => e a < e b) {r : R} (hr : r ∈ L) :
    B r * (L.map fun k => B k ^ m k).prod = (L.map fun k => if e k < e r then ε r k ^ m k else 1).prod •
      (L.map fun k => B k ^ (m + Pi.single r 1 : R → ℕ) k).prod := by
  induction L with
  | nil => simp at hr
  | cons k L ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hL
    simp only [List.map_cons, List.prod_cons]
    by_cases hk : r = k
    · subst hk
      have h3 : (L.map fun k => if e k < e r then ε r k ^ m k else 1) = L.map fun _ => 1 :=
        List.map_congr_left fun k hk => ite_eq_right (h1 k hk).not_gt
      have h4 : (L.map fun k => B k ^ (m + Pi.single r 1 : R → ℕ) k) = L.map fun k => B k ^ m k :=
        List.map_congr_left fun k hk => by
          rw [Pi.add_apply, Pi.single_eq_of_ne fun h => (h1 k hk).ne (by rw [h]), add_zero]
      rw [h3, h4, ite_eq_right (lt_irrefl _), Pi.add_apply, Pi.single_eq_same, pow_succ', mul_assoc]
      simp
    · have hr' : r ∈ L := (List.mem_cons.mp hr).resolve_left hk
      have h3 := mul_prod_map B (A := B r) (ε := ε r) (hB r) m [k]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h3
      rw [← mul_assoc, h3, smul_mul_assoc, mul_assoc, ih h2 hr', mul_smul_comm, smul_smul, ite_eq_left (h1 r hr'),
        Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hk), add_zero]

variable {B}

omit [DecidableEq R] in
/-- The product over the list of all indices in the given order. -/
private theorem prod_map_order {f : R → K} :
    ((List.finRange (Fintype.card R)).map fun k => f ((Fintype.equivFin R).symm k)).prod = ∏ r, f r := by
  rw [← Fin.prod_univ_def, Equiv.prod_comp (Fintype.equivFin R).symm f]

variable (hB : ∀ r r' v, B r (B r' v) = Parity.koszulSign K (q r) (q r') • B r' (B r v))
include hB

/-- The product of `B_r` and of an ordered product of powers. The sign is the one in the definition of the symmetric
algebra. -/
private theorem mul_monOp (r : R) (m : R → ℕ) :
    B r * monOp B m = moveSign K q r m • monOp B (m + Pi.single r 1) := by
  let L : List R := (List.finRange (Fintype.card R)).map (Fintype.equivFin R).symm
  have hB' : ∀ r r', B r * B r' = Parity.koszulSign K (q r) (q r') • (B r' * B r) := fun r r' => LinearMap.ext (hB r r')
  have h1 := mul_prod_map_self B hB' (e := fun r => (Fintype.equivFin R r : ℕ)) m (L := L) (r := r)
    (List.pairwise_map.mpr ((List.pairwise_lt_finRange _).imp fun h => by simpa using h))
    (List.mem_map.mpr ⟨Fintype.equivFin R r, List.mem_finRange _, Equiv.symm_apply_apply _ _⟩)
  simp only [L, List.map_map] at h1
  refine h1.trans (congrArg (· • _) ?_)
  exact prod_map_order (f := fun k => if (Fintype.equivFin R k : ℕ) < Fintype.equivFin R r then
    Parity.koszulSign K (q r) (q k) ^ m k else 1)

omit [DecidableEq R] in
/-- An ordered product of powers with an exponent `m r ≥ 2` for an odd index `r` is zero, because the square of `B_r` is
zero. -/
private theorem monOp_eq_zero [CharZero K] {r : R} (hr : q r = .odd) {m : R → ℕ} (hm : 2 ≤ m r) : monOp B m = 0 := by
  have h1 : B r ^ 2 = 0 := by
    refine LinearMap.ext fun v => ?_
    have h2 := hB r r v
    rw [hr, Parity.koszulSign_odd_odd, neg_one_smul] at h2
    rw [pow_two, mul_apply_eq_comp]
    have h3 : (2 : K) • B r (B r v) = 0 := by
      rw [two_smul]
      nth_rw 1 [h2]
      exact neg_add_cancel _
    exact (smul_eq_zero.mp h3).resolve_left two_ne_zero
  refine List.prod_eq_zero (List.mem_map.mpr ⟨Fintype.equivFin R r, List.mem_finRange _, ?_⟩)
  rw [Equiv.symm_apply_apply]
  exact pow_eq_zero_of_le hm h1

variable [CharZero K]

omit hB in
variable (B q) in
/-- **The value of a polynomial at supercommuting operators** `B_r`. The monomial with the exponent `m` is mapped to the
ordered product of the powers `B_r^(m r)`. -/
def evalOp : ((Σ b, SymIndex q b) →₀ K) →ₗ[K] Module.End K V := Finsupp.linearCombination K fun s => monOp B s.2.1

omit hB [DecidableEq R] [CharZero K] in
/-- The value of the polynomial `1` is the identity. -/
theorem evalOp_one : evalOp q B (Finsupp.single (symOne q) 1) = 1 := by
  rw [evalOp, Finsupp.linearCombination_single, one_smul, monOp]
  simp [symOne]

/-- **The value of the product of a variable and a polynomial**: let the operators `B_r` supercommute with the parities
`q r`. The value of `e_r u` is the product of `B_r` and of the value of `u`. -/
theorem evalOp_mulAll (r : R) (u : (Σ b, SymIndex q b) →₀ K) :
    evalOp q B (mulAll K q r u) = B r * evalOp q B u := by
  have h1 : ∀ u, evalOp q B u = Finsupp.linearCombination K (monOp B) (allIncl K q u) := fun u => by
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | single s c => rw [allIncl_single, evalOp, Finsupp.linearCombination_single, Finsupp.linearCombination_single]
  rw [h1, h1, allIncl_mulAll]
  generalize allIncl K q u = v
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv, mul_add]
  | single m c =>
    rw [mulVar_single, Finsupp.linearCombination_single, Finsupp.linearCombination_single, mul_smul_comm,
      mul_monOp hB, smul_smul, ← mul_assoc]
    by_cases h : upCoeff K (q r) (m r) = 1
    · rw [h, mul_one]
    · -- an odd variable that occurs already
      have h2 : q r = .odd ∧ ¬Even (m r) := by
        cases h3 : q r
        · exact absurd (by rw [h3]; rfl) h
        · refine ⟨rfl, fun h4 => h ?_⟩
          rw [h3, upCoeff, ite_eq_left h4]
      have h3 : monOp B (m + Pi.single r 1) = 0 := monOp_eq_zero hB h2.1 (by
        rw [Pi.add_apply, Pi.single_eq_same]
        have h4 : m r ≠ 0 := fun h4 => h2.2 (by rw [h4]; exact Even.zero)
        omega)
      rw [h3, smul_zero, smul_zero]

omit hB in
/-- **Operators that supercommute with the `B_r`.** Let `A B_r = (-1)^(s|r|) B_r A` hold for all `r`, with a parity `s`.
Then `A u(B) = u'(B) A` for every polynomial `u`, where `u(B)` is the value of `u`, and the polynomial `u'` is the image
of `u` under the sign operator for `s`. -/
theorem mul_evalOp {A : Module.End K V} {s : Parity}
    (hA : ∀ r v, A (B r v) = Parity.koszulSign K s (q r) • B r (A v)) (u : (Σ b, SymIndex q b) →₀ K) :
    A * evalOp q B u = evalOp q B ((symAll K q).signOp s u) * A := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv, mul_add, add_mul]
  | single t c =>
    have h1 := mul_prod_map B (A := A) (ε := fun r => Parity.koszulSign K s (q r)) (fun r => LinearMap.ext (hA r)) t.2.1
      ((List.finRange (Fintype.card R)).map (Fintype.equivFin R).symm)
    simp only [List.map_map] at h1
    rw [signOp_single, evalOp, Finsupp.linearCombination_single, Finsupp.linearCombination_single, mul_smul_comm,
      smul_mul_assoc, koszulSign_symAll_par]
    have h3 : A * monOp B t.2.1 = (∏ i, Parity.koszulSign K s (q i) ^ t.2.1 i) • (monOp B t.2.1 * A) := by
      refine h1.trans (congrArg (· • _) ?_)
      exact prod_map_order (f := fun i => Parity.koszulSign K s (q i) ^ t.2.1 i)
    rw [h3, smul_smul, mul_comm c]

end Evaluation

end GlRep

end VertexAlgebraTools
