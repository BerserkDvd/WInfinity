module

public import W1Infinity.VertexAlgebra.DecouplingBasis
public import W1Infinity.VertexAlgebra.FreeContent

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Algebras of type `W_{1+∞}` and the reduction by their current

`U1Primary R κ c a ω w` collects the operator products of a current `a` of level `κ`, a conformal vector
`ω` of central charge `c` for which `a` is primary, and a primary field `w` of weight three that commutes
with `a`. For invertible `κ` the vector `ω' = ω - aa/(2κ)` is a conformal vector of central charge `c - 1` in
the commutant of `a`, and `w` is primary for it (`U1Primary.primaryThree`).

If the ordered monomials in the derivatives of `a, ω', w, w₍₁₎w/4, …` form a basis, then the current
decouples (`U1Primary.exists_isNil`), and the monomials without `a` form a basis of the commutant.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]

variable (R) in
/-- The operator products of a current `a`, a conformal vector `ω` and a field `w` of weight three. -/
structure U1Primary (κ c : R) (a ω w : V) : Prop where
  current : IsCurrent (R := R) a κ
  /-- all fields are neutral -/
  a_zero : ∀ x : V, prod (𝕜 := R) 0 a x = 0
  /-- `ω` is a conformal vector of central charge `c` -/
  T_zero : ∀ x : V, prod (𝕜 := R) 0 ω x = T (𝕜 := R) x
  ω_one : prod (𝕜 := R) 1 ω ω = (2 : R) • ω
  ω_two : prod (𝕜 := R) 2 ω ω = 0
  ω_three : prod (𝕜 := R) 3 ω ω = (ratInv R 2 * c) • vac (𝕜 := R)
  ω_ge : ∀ n : ℕ, 4 ≤ n → prod (𝕜 := R) (n : ℤ) ω ω = 0
  /-- `a` is primary of weight one -/
  a_one : prod (𝕜 := R) 1 ω a = a
  a_ge : ∀ n : ℕ, 2 ≤ n → prod (𝕜 := R) (n : ℤ) ω a = 0
  /-- `w` is primary of weight three and commutes with `a` -/
  w_one : prod (𝕜 := R) 1 ω w = (3 : R) • w
  w_ge : ∀ n : ℕ, 2 ≤ n → prod (𝕜 := R) (n : ℤ) ω w = 0
  aw : ∀ n : ℕ, prod (𝕜 := R) (n : ℤ) a w = 0

namespace U1Primary

section Rescale

variable {κ c : R} {a ω w : V}

/-- Rescaling of the current. -/
theorem rescale (h : U1Primary R κ c a ω w) (s : R) : U1Primary R (s ^ 2 * κ) c (s • a) ω w where
  current := by
    refine ⟨?_, ?_, fun k hk => ?_⟩
    · rw [map_smul, map_smul, LinearMap.smul_apply, h.current.zero, smul_zero, smul_zero]
    · rw [map_smul, map_smul, LinearMap.smul_apply, h.current.one]; module
    · rw [map_smul, map_smul, LinearMap.smul_apply, h.current.ge_two k hk, smul_zero, smul_zero]
  a_zero x := by rw [map_smul, LinearMap.smul_apply, h.a_zero, smul_zero]
  T_zero := h.T_zero
  ω_one := h.ω_one
  ω_two := h.ω_two
  ω_three := h.ω_three
  ω_ge := h.ω_ge
  a_one := by rw [map_smul, h.a_one]
  a_ge n hn := by rw [map_smul, h.a_ge n hn, smul_zero]
  w_one := h.w_one
  w_ge := h.w_ge
  aw n := by rw [map_smul, LinearMap.smul_apply, h.aw n, smul_zero]

end Rescale

variable (κ : Rˣ) {c : R} {a ω w : V}

/-- The conformal vector `ω' = ω - aa/(2κ)` of the commutant. -/
def reduced (a ω : V) : V := ω - (ratInv R 2 * ((κ⁻¹ : Rˣ) : R)) • prod (𝕜 := R) (-1) a a

variable {κ}

/-- On the commutant the nonnegative modes of `ω'` and `ω` agree. -/
theorem reduced_prod (n : ℕ) {v : V} (hv : ∀ k : ℕ, prod (𝕜 := R) (k : ℤ) a v = 0) :
    prod (𝕜 := R) (n : ℤ) (reduced κ a ω) v = prod (𝕜 := R) (n : ℤ) ω v := by
  unfold reduced
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, normal_formula,
    finiteSum_eq_zero fun j => ?_, smul_zero, sub_zero]
  have e : (n : ℤ) + j = ((n + j : ℕ) : ℤ) := by push_cast; rfl
  rw [e, hv (n + j), hv j, map_zero, map_zero, add_zero]

variable (h : U1Primary R (κ : R) c a ω w)
include h

/-- `ω₍ₙ₎(aa) = a₍₋₁₎(ω₍ₙ₎a) + a₍ₙ₋₂₎a`. -/
theorem ω_sq (n : ℕ) : prod (𝕜 := R) (n : ℤ) ω (prod (𝕜 := R) (-1) a a) =
    prod (𝕜 := R) (-1) a (prod (𝕜 := R) (n : ℤ) ω a) + prod (𝕜 := R) ((n : ℤ) - 2) a a := by
  rw [comm_formula, finiteSum_eq_sum_range (N := 2) fun j hj => by
    rw [h.a_ge j hj, map_zero, LinearMap.zero_apply, smul_zero], Finset.sum_range_succ,
    Finset.sum_range_one, genChoose_zero_right, genChoose_one_right]
  have e0 : prod (𝕜 := R) ((0 : ℕ) : ℤ) ω a = T (𝕜 := R) a := h.T_zero a
  have e1 : prod (𝕜 := R) ((1 : ℕ) : ℤ) ω a = a := h.a_one
  have n1 : (n : ℤ) + -1 - ((0 : ℕ) : ℤ) - 1 = (n : ℤ) - 2 := by push_cast; ring
  have n2 : (n : ℤ) + -1 - ((1 : ℕ) : ℤ) = (n : ℤ) - 2 := by push_cast; ring
  rw [e0, e1, prod_T_left, n1, n2]
  push_cast
  module

/-- The modes of `a` on `ω`. -/
theorem a_ω (n : ℕ) : prod (𝕜 := R) (n : ℤ) a ω = if n = 1 then a else 0 := by
  rcases n with _ | n
  · rw [ite_eq_right (by omega)]; exact h.a_zero ω
  · rw [skew_sum (R := R) a ω ((n + 1 : ℕ) : ℤ) 1 fun s hs => ?_, Finset.sum_range_one, Nat.cast_zero,
      add_zero, add_zero, invFact_zero, mul_one, Function.iterate_zero_apply]
    · rcases n with _ | n
      · have e : prod (𝕜 := R) ((0 + 1 : ℕ) : ℤ) ω a = a := h.a_one
        rw [e, ite_eq_left rfl, intSign_eq_one (by decide), one_smul]
      · rw [h.a_ge _ (by omega), smul_zero, ite_eq_right (by omega)]
    · have e : ((n + 1 : ℕ) : ℤ) + s = ((n + 1 + s : ℕ) : ℤ) := by push_cast; ring
      rw [e, h.a_ge _ (by omega)]

/-- `ω'` commutes with `a`. -/
theorem a_reduced (n : ℕ) : prod (𝕜 := R) (n : ℤ) a (reduced κ a ω) = 0 := by
  unfold reduced
  rw [map_sub, map_smul, h.a_ω]
  rcases n with _ | _ | n
  · rw [ite_eq_right (by omega), Nat.cast_zero, h.a_zero, smul_zero, sub_zero]
  · have e : prod (𝕜 := R) ((0 + 1 : ℕ) : ℤ) a (prod (𝕜 := R) (-1) a a) = (2 * (κ : R)) • a :=
      h.current.one_sq
    have h2 := mul_ratInv R (n := 2) (by norm_num)
    have h3 : ((κ⁻¹ : Rˣ) : R) * κ = 1 := Units.inv_mul κ
    push_cast at h2
    rw [e, ite_eq_left (by omega), smul_smul]
    have e1 : ratInv R 2 * ((κ⁻¹ : Rˣ) : R) * (2 * (κ : R)) = 1 := by
      linear_combination (2 * ratInv R 2) * h3 + h2
    rw [e1, one_smul, sub_self]
  · have e : prod (𝕜 := R) ((n + 1 + 1 : ℕ) : ℤ) a (prod (𝕜 := R) (-1) a a) = 0 := by
      rw [h.current.comm_ne (by omega), h.current.ge_two _ (by omega), map_zero]
    rw [e, ite_eq_right (by omega), smul_zero, sub_zero]

/-- The vector `ω'` in the commutant. -/
def redCom : (commutantOf R a).carrier := ⟨reduced κ a ω, h.a_reduced⟩

/-- The field `w` in the commutant. -/
def wCom : (commutantOf R a).carrier := ⟨w, h.aw⟩

/-- **The reduced algebra.** In the commutant of `a` the vector `ω'` is conformal of central charge
`c - 1`, and `w` is primary of weight three. -/
theorem primaryThree : PrimaryThree R (c - 1) h.redCom h.wCom := by
  -- the modes of `ω` on `ω'`
  have hω : ∀ n : ℕ, prod (𝕜 := R) (n : ℤ) (reduced κ a ω) (reduced κ a ω) =
      prod (𝕜 := R) (n : ℤ) ω ω - (ratInv R 2 * ((κ⁻¹ : Rˣ) : R)) •
        prod (𝕜 := R) (n : ℤ) ω (prod (𝕜 := R) (-1) a a) := fun n => by
    rw [reduced_prod n h.a_reduced]
    conv_lhs => rw [reduced]
    rw [map_sub, map_smul]
  have h3 : ((κ⁻¹ : Rˣ) : R) * κ = 1 := Units.inv_mul κ
  refine ⟨fun x => ?_, ?_, ?_, ?_, fun n hn => ?_, ?_, fun n hn => ?_⟩
  · exact Subtype.ext ((reduced_prod 0 x.2).trans (h.T_zero x.1))
  · refine Subtype.ext ((hω 1).trans ?_)
    have e : prod (𝕜 := R) ((1 : ℕ) : ℤ) ω (prod (𝕜 := R) (-1) a a) =
        (2 : R) • prod (𝕜 := R) (-1) a a := by
      have e1 : prod (𝕜 := R) ((1 : ℕ) : ℤ) ω a = a := h.a_one
      have e2 : ((1 : ℕ) : ℤ) - 2 = -1 := by norm_num
      rw [h.ω_sq, e1, e2, two_smul]
    have e1 : prod (𝕜 := R) ((1 : ℕ) : ℤ) ω ω = (2 : R) • ω := h.ω_one
    rw [e, e1]
    change _ = (2 : R) • reduced κ a ω
    unfold reduced
    module
  · refine Subtype.ext ((hω 2).trans ?_)
    have e : prod (𝕜 := R) ((2 : ℕ) : ℤ) ω (prod (𝕜 := R) (-1) a a) = 0 := by
      have e2 : ((2 : ℕ) : ℤ) - 2 = 0 := by norm_num
      rw [h.ω_sq, h.a_ge 2 le_rfl, e2, h.a_zero, map_zero, add_zero]
    have e1 : prod (𝕜 := R) ((2 : ℕ) : ℤ) ω ω = 0 := h.ω_two
    rw [e, e1, smul_zero, sub_zero]; rfl
  · refine Subtype.ext ((hω 3).trans ?_)
    have e : prod (𝕜 := R) ((3 : ℕ) : ℤ) ω (prod (𝕜 := R) (-1) a a) = (κ : R) • vac (𝕜 := R) := by
      have e2 : ((3 : ℕ) : ℤ) - 2 = 1 := by norm_num
      rw [h.ω_sq, h.a_ge 3 (by omega), e2, h.current.one, map_zero, zero_add]
    have e1 : prod (𝕜 := R) ((3 : ℕ) : ℤ) ω ω = (ratInv R 2 * c) • vac (𝕜 := R) := h.ω_three
    rw [e, e1, smul_smul, ← sub_smul]
    change _ = (ratInv R 2 * (c - 1)) • vac (𝕜 := R)
    congr 1
    linear_combination (-ratInv R 2) * h3
  · refine Subtype.ext ((hω n).trans ?_)
    have e : prod (𝕜 := R) (n : ℤ) ω (prod (𝕜 := R) (-1) a a) = 0 := by
      have e2 : (n : ℤ) - 2 = ((n - 2 : ℕ) : ℤ) := by omega
      rw [h.ω_sq, h.a_ge n (by omega), e2, h.current.ge_two _ (by omega), map_zero,
        add_zero]
    rw [e, h.ω_ge n hn, smul_zero, sub_zero]; rfl
  · exact Subtype.ext ((reduced_prod 1 h.aw).trans h.w_one)
  · exact Subtype.ext ((reduced_prod n h.aw).trans (h.w_ge n hn))

/-! ### Free generation -/

omit h in
variable (κ a ω w) in
/-- The fields `a, ω', w, w₍₁₎w/4, …`. -/
def u1Gen : ℕ → V
  | 0 => a
  | s + 1 => spinGen R (reduced κ a ω) w s

theorem coe_spinGen (s : ℕ) :
    (spinGen R h.redCom h.wCom s).1 = spinGen R (reduced κ a ω) w s :=
  WInfinityOPE.hom_spinGen (commutantOf R a).valHom rfl rfl s

theorem u1Gen_eq : u1Gen κ a ω w = withCurrent a (spinGen R h.redCom h.wCom) :=
  funext fun s => by
    cases s with
    | zero => rfl
    | succ s => exact (h.coe_spinGen s).symm

omit h in
/-- The conformal weight of a word in `a, ω', w, …`. -/
def u1Wt (l : List (ℕ × ℕ)) : ℕ := (l.map fun x => x.1 + x.2 + 1).sum

theorem u1Gen_weight (s : ℕ) :
    prod (𝕜 := R) 1 ω (u1Gen κ a ω w s) = ((s : R) + 1) • u1Gen κ a ω w s := by
  cases s with
  | zero => rw [Nat.cast_zero, zero_add, one_smul]; exact h.a_one
  | succ s =>
    have h1 := congrArg Subtype.val (spinGen_weight h.primaryThree s)
    have h2 := reduced_prod (κ := κ) (a := a) (ω := ω) 1 (spinGen R h.redCom h.wCom s).2
    have h3 : prod (𝕜 := R) 1 ω (spinGen R h.redCom h.wCom s).1 =
        ((s : R) + 2) • (spinGen R h.redCom h.wCom s).1 := h2.symm.trans h1
    rw [h.coe_spinGen] at h3
    change prod (𝕜 := R) 1 ω (spinGen R (reduced κ a ω) w s) =
      (((s + 1 : ℕ) : R) + 1) • spinGen R (reduced κ a ω) w s
    rw [h3]
    congr 1
    push_cast
    ring

theorem u1Word_weight (l : List (ℕ × ℕ)) : prod (𝕜 := R) 1 ω (modeWord R (u1Gen κ a ω w) l) =
    (u1Wt l : R) • modeWord R (u1Gen κ a ω w) l := by
  induction l with
  | nil =>
    have e : u1Wt [] = 0 := rfl
    rw [modeWord_nil, e, Nat.cast_zero, zero_smul]; exact prod_vac_nonneg 1 ω (by omega)
  | cons x l ih =>
    have e : u1Wt (x :: l) = x.1 + x.2 + 1 + u1Wt l := by simp [u1Wt]
    rw [modeWord_cons, weight_prod h.T_zero (h.u1Gen_weight x.1) ih, e]
    congr 1
    push_cast
    ring

theorem annWord_weight (l : List ℕ) {d : ℤ} {v : V} (hv : prod (𝕜 := R) 1 ω v = (d : R) • v) :
    prod (𝕜 := R) 1 ω (annWord R a l v) =
      ((d - ((l.map fun n => n + 1).sum : ℕ) : ℤ) : R) • annWord R a l v := by
  induction l generalizing d v with
  | nil =>
    have e : d - ((([] : List ℕ).map fun n => n + 1).sum : ℕ) = d := by simp
    rw [e]; exact hv
  | cons n l ih =>
    have h1 : prod (𝕜 := R) 1 ω a = (1 : R) • a := by rw [h.a_one, one_smul]
    have h2 := weight_prod h.T_zero h1 hv ((n : ℤ) + 1)
    have e1 : (1 : R) + (d : R) - (((n : ℤ) + 1 : ℤ) : R) - 1 = ((d - (n + 1) : ℤ) : R) := by
      push_cast; ring
    rw [e1] at h2
    rw [annWord_cons, ih h2]
    congr 2
    rw [List.map_cons, List.sum_cons]
    push_cast
    ring

variable {β : Type*} {B : Module.Basis β R V} {L : β → List (ℕ × ℕ)}
  (hB : ∀ b, B b = derivWord R (u1Gen κ a ω w) (L b))
include hB

theorem basis_u1Weight (b : β) : prod (𝕜 := R) 1 ω (B b) = (u1Wt (L b) : R) • B b := by
  rw [hB, derivWord_eq, map_smul, h.u1Word_weight, smul_comm]

/-- The positive modes of the current are locally nilpotent: weights are not negative. -/
theorem exists_isNil (v : V) : ∃ N, IsNil R a N v := by
  have hb : ∀ b, IsNil R a (u1Wt (L b) + 1) (B b) := by
    intro b l hl
    have h1 := h.annWord_weight l (d := u1Wt (L b)) (v := B b) (by
      rw [h.basis_u1Weight hB, Int.cast_natCast])
    have h2 : l.length ≤ (l.map fun n => n + 1).sum := by
      clear hl h1
      induction l with
      | nil => simp
      | cons n l ih => rw [List.length_cons, List.map_cons, List.sum_cons]; omega
    refine B.repr.injective (Finsupp.ext fun b' => ?_)
    rw [map_zero, Finsupp.zero_apply]
    refine repr_eq_zero_of_eigen B (F := prod (𝕜 := R) 1 ω) (h.basis_u1Weight hB) h1 ?_
    have h3 := isUnit_intCast R (n := (u1Wt (L b') : ℤ) -
      ((u1Wt (L b) : ℤ) - ((l.map fun n => n + 1).sum : ℕ))) (by omega)
    rw [Int.cast_sub, Int.cast_natCast] at h3
    exact h3
  have hv : v ∈ Submodule.span R (Set.range B) := B.mem_span v
  induction hv using Submodule.span_induction with
  | zero => exact ⟨0, fun l _ => by
      have := annWord_smul (a := a) l (0 : R) (0 : V)
      rwa [smul_zero, zero_smul] at this⟩
  | mem v hv => obtain ⟨b, rfl⟩ := hv; exact ⟨_, hb b⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨M, hM⟩ := hy
    exact ⟨max N M, (hN.mono (le_max_left _ _)).add (hM.mono (le_max_right _ _))⟩
  | smul c x _ hx => obtain ⟨N, hN⟩ := hx; exact ⟨N, hN.smul c⟩

/-- The basis in terms of the fields of the commutant. -/
theorem basis_withCurrent (b : β) :
    B b = derivWord R (withCurrent a (spinGen R h.redCom h.wCom)) (L b) := by rw [hB, h.u1Gen_eq]

end U1Primary

end W1Infinity
