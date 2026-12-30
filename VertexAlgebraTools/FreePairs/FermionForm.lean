module

public import VertexAlgebraTools.OperatorProducts.VacuumFunctional
public import VertexAlgebraTools.OperatorProducts.AffineGlAndPairsBasis
public import Mathlib.LinearAlgebra.Dual.Defs

import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The form on the Fock space of free fermions

Let `ψ_j`, `χ_j`, `j ∈ J`, be free fermions, `ψ_i(z) χ_j(w) ~ δ_{ij}/(z - w)`, for an arbitrary set `J`. Their Fock
space `FreeFermions R J` has a bilinear form for which `ψ_j₍ₘ₎` and `χ_j₍₋₁₋ₘ₎` are adjoint.

* `fermionForm R J`: the form. The vacuum has the norm one, `⟨|0⟩, y⟩` is the vacuum expectation value of `y`
  (`fermionForm_vac`), and `⟨ψ_j₍ₘ₎x, y⟩ = ⟨x, χ_j₍₋₁₋ₘ₎y⟩`, `⟨χ_j₍ₘ₎x, y⟩ = ⟨x, ψ_j₍₋₁₋ₘ₎y⟩` (`fermionForm_op`).
* `fermionForm_pos`: over an ordered field the form is positive definite.

*The form.* Consider the operators `φ ↦ φ ∘ χ_j₍₋₁₋ₘ₎` and `φ ↦ φ ∘ ψ_j₍₋₁₋ₘ₎` on the dual space of the Fock space.
They satisfy the relations of the modes `ψ_j₍ₘ₎` and `χ_j₍ₘ₎`, and for `m ≥ 0` they annihilate the vacuum expectation
value. By the universal property of the Fock space there is a linear map from the Fock space to its dual space that maps
the vacuum to the vacuum expectation value and that is compatible with these operators. This is the form.

*Positivity.* Every vector is a combination of words in finitely many creation operators. Let `A` be one of them. The
vector is `v = x + Ay`, where `A` does not occur in `x` and `y`. The adjoint `A*` annihilates `x`, and `A*Ay = y`. So
`⟨v, v⟩ = ⟨x, x⟩ + ⟨y, y⟩`, and the statement follows by induction on the number of creation operators.

*Source.* Over `ℂ` this is the Hermitian form of Remark 7.3 of Kac and Radul, arXiv:hep-th/9512150.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra LinearOPE Voa

/-! ### The form -/

section Form

variable {R J : Type*} [CommRing R] [DecidableEq J]

variable (R J) in
/-- The operator products of the free fermions `χ_j = inl j` and `ψ_j = inr j`. -/
abbrev fermionOPE : LinearOPE R (J ⊕ J) := pairOPE R fun _ : J => Parity.odd

variable (R J) in
/-- The Fock space of the free fermions `ψ_j`, `χ_j`, `j ∈ J`. -/
abbrev FreeFermions : Type _ := (fermionOPE R J).Voa

private theorem fermionOPE_sign (a b : J ⊕ J) :
    Parity.koszulSign R ((fermionOPE R J).par a) ((fermionOPE R J).par b) = -1 := by
  rcases a with i | i <;> rcases b with j | j <;> exact Parity.koszulSign_odd_odd R

private theorem fermionOPE_const (a b : J ⊕ J) (m n : ℤ) :
    (fermionOPE R J).const a b m n = if a.swap = b ∧ m + n = -1 then (1 : R) else 0 := by
  have h1 : (fermionOPE R J).simple a b = if a.swap = b then (1 : R) else 0 := by
    rcases a with i | i <;> rcases b with j | j <;> simp [pairOPE, sgn_odd]
  rw [const, h1, show (fermionOPE R J).double a b = 0 from rfl, mul_zero, ite_self, add_zero]
  by_cases h : a.swap = b <;> simp [h]

/-- **The anticommutation relations**: `ψ_i₍ₘ₎χ_j₍ₙ₎ + χ_j₍ₙ₎ψ_i₍ₘ₎ = δ_{ij} δ_{m+n,-1}`, and all other pairs of modes
anticommute. The swap of `ψ_j` is `χ_j`. -/
theorem op_anticomm (a b : J ⊕ J) (m n : ℤ) (v : FreeFermions R J) :
    op _ a m (op _ b n v) = -op _ b n (op _ a m v) + (if a.swap = b ∧ m + n = -1 then (1 : R) else 0) • v := by
  rw [op_op, fermionOPE_sign, fermionOPE_const, neg_one_smul, show (fermionOPE R J).lin a b = 0 from rfl, map_zero,
    add_zero]

/-- The transposes of the modes `ψ_j₍₋₁₋ₘ₎`, `χ_j₍₋₁₋ₘ₎` satisfy the relations of the modes `χ_j₍ₘ₎`, `ψ_j₍ₘ₎`. -/
theorem satisfies_dualMap : ModeAlg.Satisfies (fermionOPE R J)
    fun a m => (op (fermionOPE R J) a.swap (-1 - m)).dualMap := fun a b m n => by
  refine LinearMap.ext fun φ => LinearMap.ext fun y => ?_
  have h := congrArg φ (op_anticomm b.swap a.swap (-1 - n) (-1 - m) y)
  have h1 : (b.swap.swap = a.swap ∧ -1 - n + (-1 - m) = -1) ↔ (a.swap = b ∧ m + n = -1) := by
    rw [Sum.swap_swap, eq_comm]
    exact and_congr_right fun _ => by omega
  simp only [h1, map_add, map_neg, map_smul] at h
  rw [fermionOPE_sign, fermionOPE_const, show (fermionOPE R J).lin a b = 0 from rfl, map_zero, add_zero]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp, LinearMap.dualMap_apply,
    Module.algebraMap_end_apply]
  rw [h]
  module

variable [Algebra ℚ R]

variable (R J) in
/-- **The vacuum expectation value** on the Fock space: the functional that is one on the vacuum and vanishes on the
image of the creation modes. -/
def fermionVacExp : FreeFermions R J →ₗ[R] R := voaVacExp (pairOPE_isLie _)

/-- The vacuum expectation value of the vacuum is one. -/
theorem fermionVacExp_vac : fermionVacExp R J (Voa.vac _) = 1 := voaVacExp_vac _

/-- The vacuum expectation value vanishes on the image of the creation modes. -/
theorem fermionVacExp_op (a : J ⊕ J) {m : ℤ} (hm : m < 0) (v : FreeFermions R J) : fermionVacExp R J (op _ a m v) = 0 :=
  voaVacExp_op _ a hm v

variable (R J) in
/-- **The form on the Fock space of free fermions.** The vacuum has the norm one, and `ψ_j₍ₘ₎` and `χ_j₍₋₁₋ₘ₎` are
adjoint. -/
def fermionForm : FreeFermions R J →ₗ[R] FreeFermions R J →ₗ[R] R :=
  orbitMap satisfies_dualMap (v₀ := fermionVacExp R J) fun _ _ hm =>
    LinearMap.ext fun v => fermionVacExp_op _ (by omega) v

/-- The form with the vacuum is the vacuum expectation value. -/
theorem fermionForm_vac (y : FreeFermions R J) : fermionForm R J (Voa.vac _) y = fermionVacExp R J y :=
  LinearMap.congr_fun (orbitMap_vac _ _) y

/-- **The adjoint modes**: `⟨ψ_j₍ₘ₎x, y⟩ = ⟨x, χ_j₍₋₁₋ₘ₎y⟩` and `⟨χ_j₍ₘ₎x, y⟩ = ⟨x, ψ_j₍₋₁₋ₘ₎y⟩`. -/
theorem fermionForm_op (a : J ⊕ J) (m : ℤ) (x y : FreeFermions R J) :
    fermionForm R J (op _ a m x) y = fermionForm R J x (op _ a.swap (-1 - m) y) :=
  LinearMap.congr_fun (orbitMap_op _ _ a m x) y

end Form

/-! ### Positivity -/

section Oscillators

variable {R J : Type*} [CommRing R] [DecidableEq J]

variable (R) in
/-- The creation operator `a₍₋₁₋ᵣ₎` for a pair `p = (a, r)`, where `a` is one of the fermions. -/
private def creation (p : (J ⊕ J) × ℕ) : Module.End R (FreeFermions R J) := op _ p.1 (-1 - (p.2 : ℤ))

variable (R) in
/-- The adjoint of the creation operator of `p`. -/
private def annihilation (p : (J ⊕ J) × ℕ) : Module.End R (FreeFermions R J) := op _ p.1.swap p.2

private theorem annihilation_creation (p q : (J ⊕ J) × ℕ) (v : FreeFermions R J) :
    annihilation R p (creation R q v) = -creation R q (annihilation R p v) + (if p = q then (1 : R) else 0) • v := by
  have h : (p.1.swap.swap = q.1 ∧ (p.2 : ℤ) + (-1 - (q.2 : ℤ)) = -1) ↔ p = q := by
    rw [Sum.swap_swap, Prod.ext_iff]
    exact and_congr_right fun _ => by omega
  rw [annihilation, creation, op_anticomm]
  simp only [h]

private theorem creation_creation (p q : (J ⊕ J) × ℕ) (v : FreeFermions R J) :
    creation R p (creation R q v) = -creation R q (creation R p v) := by
  rw [creation, creation, op_anticomm, ite_eq_right fun h => by have := h.2; omega, zero_smul, add_zero]

variable (R) in
/-- The span of the words in the creation operators of a finite set. -/
private def creationSpan (S : Finset ((J ⊕ J) × ℕ)) : Submodule R (FreeFermions R J) :=
  Submodule.span R {v | ∃ l : List ((J ⊕ J) × ℕ), (∀ q ∈ l, q ∈ S) ∧
    v = l.foldr (fun q v => creation R q v) (Voa.vac _)}

variable {S S' : Finset ((J ⊕ J) × ℕ)} {p : (J ⊕ J) × ℕ} {v : FreeFermions R J}

private theorem vac_mem_creationSpan : Voa.vac _ ∈ creationSpan (J := J) R S := Submodule.subset_span ⟨[], by simp, rfl⟩

private theorem creationSpan_mono (h : S ⊆ S') : creationSpan R S ≤ creationSpan R S' :=
  Submodule.span_mono fun _ ⟨l, hl, hv⟩ => ⟨l, fun q hq => h (hl q hq), hv⟩

private theorem creation_mem (hp : p ∈ S) (hv : v ∈ creationSpan R S) : creation R p v ∈ creationSpan R S := by
  have h : creationSpan R S ≤ (creationSpan R S).comap (creation R p) := Submodule.span_le.mpr (by
    rintro _ ⟨l, hl, rfl⟩
    exact Submodule.subset_span ⟨p :: l, List.forall_mem_cons.mpr ⟨hp, hl⟩, rfl⟩)
  exact h hv

/-- A subspace that contains the vacuum and is stable under the creation operators of `S` contains all words in them. -/
private theorem creationSpan_le {M : Submodule R (FreeFermions R J)} (h0 : Voa.vac _ ∈ M)
    (h : ∀ q ∈ S, ∀ v ∈ M, creation R q v ∈ M) : creationSpan R S ≤ M := Submodule.span_le.mpr (by
  rintro _ ⟨l, hl, rfl⟩
  induction l with
  | nil => exact h0
  | cons q l ih =>
    rw [List.forall_mem_cons] at hl
    exact h q hl.1 _ (ih hl.2))

/-- The adjoint of a creation operator annihilates the words in which the creation operator does not occur. -/
private theorem annihilation_eq_zero (hp : p ∉ S) (hv : v ∈ creationSpan R S) : annihilation R p v = 0 :=
  creationSpan_le (M := LinearMap.ker (annihilation R p)) (op_vac _ _ (Int.natCast_nonneg _)) (fun q hq v hv => by
    rw [LinearMap.mem_ker] at hv ⊢
    rw [annihilation_creation, hv, map_zero, neg_zero, zero_add, ite_eq_right fun h : p = q => hp (h ▸ hq),
      zero_smul]) hv

/-- Every vector is a combination of words in finitely many creation operators. -/
private theorem exists_mem_creationSpan (v : FreeFermions R J) : ∃ S, v ∈ creationSpan R S := by
  have hd : Directed (· ≤ ·) (creationSpan (J := J) R) := fun S S' =>
    ⟨S ∪ S', creationSpan_mono Finset.subset_union_left, creationSpan_mono Finset.subset_union_right⟩
  have h : ⨆ S, creationSpan (J := J) R S = ⊤ := eq_top_of_creation_mem _
    (Submodule.mem_iSup_of_mem ∅ vac_mem_creationSpan) fun a m v hm hv => by
      obtain ⟨S, hS⟩ := (Submodule.mem_iSup_of_directed _ hd).mp hv
      have h1 := creation_mem (Finset.mem_insert_self (a, (-1 - m).toNat) S)
        (creationSpan_mono (Finset.subset_insert _ _) hS)
      rw [creation, show -1 - (((-1 - m).toNat : ℕ) : ℤ) = m by omega] at h1
      exact Submodule.mem_iSup_of_mem _ h1
  exact (Submodule.mem_iSup_of_directed _ hd).mp (h ▸ Submodule.mem_top)

variable [Algebra ℚ R]

private theorem creation_self (p : (J ⊕ J) × ℕ) (v : FreeFermions R J) : creation R p (creation R p v) = 0 := by
  refine eq_zero_of_natCast_smul (R := R) (n := 2) two_ne_zero ?_
  rw [Nat.cast_ofNat, two_smul]
  nth_rewrite 1 [creation_creation]
  exact neg_add_cancel _

/-- A combination `v` of words in the creation operators of `S` and one more operator `A` is `x + Ay`, where `x` and `y`
are combinations of words in the creation operators of `S`. -/
private theorem exists_eq_add_creation (hv : v ∈ creationSpan R (insert p S)) :
    ∃ x ∈ creationSpan R S, ∃ y ∈ creationSpan R S, v = x + creation R p y := by
  have h : creationSpan R (insert p S) ≤ creationSpan R S ⊔ (creationSpan R S).map (creation R p) := by
    refine creationSpan_le (Submodule.mem_sup_left vac_mem_creationSpan) fun q hq v hv => ?_
    obtain ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hv
    rw [map_add]
    rcases Finset.mem_insert.mp hq with rfl | hq
    · rw [creation_self, add_zero]
      exact Submodule.mem_sup_right ⟨x, hx, rfl⟩
    · rw [creation_creation]
      exact add_mem (Submodule.mem_sup_left (creation_mem hq hx))
        (neg_mem (Submodule.mem_sup_right ⟨_, creation_mem hq hy, rfl⟩))
  obtain ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩ := Submodule.mem_sup.mp (h hv)
  exact ⟨x, hx, y, hy, rfl⟩

private theorem fermionForm_creation (p : (J ⊕ J) × ℕ) (x y : FreeFermions R J) :
    fermionForm R J (creation R p x) y = fermionForm R J x (annihilation R p y) := by
  rw [creation, fermionForm_op, annihilation, show (-1 : ℤ) - (-1 - (p.2 : ℤ)) = p.2 by ring]

private theorem fermionForm_annihilation (p : (J ⊕ J) × ℕ) (x y : FreeFermions R J) :
    fermionForm R J (annihilation R p x) y = fermionForm R J x (creation R p y) := by
  rw [annihilation, fermionForm_op, Sum.swap_swap, creation]

/-- **The form is positive definite** over an ordered field. -/
theorem fermionForm_pos {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [Algebra ℚ 𝕜]
    {v : FreeFermions 𝕜 J} (hv : v ≠ 0) : 0 < fermionForm 𝕜 J v v := by
  have h : ∀ S, ∀ v ∈ creationSpan 𝕜 S, 0 ≤ fermionForm 𝕜 J v v ∧ (fermionForm 𝕜 J v v = 0 → v = 0) := fun S => by
    induction S using Finset.induction_on with
    | empty =>
      intro v hv
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (creationSpan_le (Submodule.mem_span_singleton_self _)
        (fun q hq => absurd hq (Finset.notMem_empty q)) hv)
      have h1 : fermionForm 𝕜 J (a • Voa.vac _) (a • Voa.vac _) = a * a := by
        rw [map_smul, map_smul, LinearMap.smul_apply, fermionForm_vac, fermionVacExp_vac, smul_eq_mul, smul_eq_mul,
          mul_one]
      rw [h1]
      exact ⟨mul_self_nonneg a, fun h2 => by rw [mul_self_eq_zero.mp h2, zero_smul]⟩
    | insert p S hp ih =>
      intro v hv
      obtain ⟨x, hx, y, hy, rfl⟩ := exists_eq_add_creation hv
      have h1 : fermionForm 𝕜 J (x + creation 𝕜 p y) (x + creation 𝕜 p y) =
          fermionForm 𝕜 J x x + fermionForm 𝕜 J y y := by
        rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ← fermionForm_annihilation,
          fermionForm_creation, fermionForm_creation, annihilation_creation, annihilation_eq_zero hp hx,
          annihilation_eq_zero hp hy]
        simp
      obtain ⟨hx1, hx2⟩ := ih x hx
      obtain ⟨hy1, hy2⟩ := ih y hy
      rw [h1]
      refine ⟨add_nonneg hx1 hy1, fun h2 => ?_⟩
      obtain ⟨h3, h4⟩ := (add_eq_zero_iff_of_nonneg hx1 hy1).mp h2
      rw [hx2 h3, hy2 h4, map_zero, add_zero]
  obtain ⟨S, hS⟩ := exists_mem_creationSpan v
  exact lt_of_le_of_ne (h S v hS).1 fun h0 => hv ((h S v hS).2 h0.symm)

end Oscillators

end VertexAlgebraTools
