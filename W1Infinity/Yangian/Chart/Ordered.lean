module

public import W1Infinity.Yangian.Chart.ModeBound

/-!
# Ordered monomials span the algebras A, B and D

Only spanning by the identity together with the chosen traceless matrices
is needed. We allow any set with this property and any total order.

This file is a step in the proof of the basis theorem (`W1Infinity.Yangian.Basis.Descent`). It follows sections 2 and
6 of D. Gaiotto, M. Rapčák and Y. Zhou, arXiv:2309.16929, where the relations (A0)–(A5) and the algebras `A`, `B`, `D`
for matrices of size `K` are defined.
-/

@[expose] public section
noncomputable section
namespace W1Infinity.DoubleCurrent
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R : Type*} [CommRing R] {K : ℕ} {B : Type*} [Ring B] [Algebra R B]

namespace Ordered
open Weights
variable (S : Set (Mat R K)) (all : Prop)

/-- The allowed scalar and selected matrix labels. -/
def chosen : Slot R K → Prop
  | none => all
  | some X => X ∈ S ∨ (X = 1 ∧ ¬all)

/-- An allowed label with a pair of indices. -/
abbrev Letter := {g : Gen R K // chosen S all g.1}

/-- The selected label satisfies the chart restriction. -/
theorem permitted {s : Slot R K} (h : chosen S all s) : allowed all s := by
  cases s with
  | none => exact Or.inr h
  | some X => exact Or.inl rfl

/-- Mode family for the chosen labels. -/
def modes (c : R) (f : Modes R K B) : VertexAlgebraTools.Weighted (Letter S all) B :=
  ⟨fun g => c • f g.val, fun g => diag.wt g.val.2.1 g.val.2.2⟩

variable [Algebra ℚ R] {a b c r : R} {f : Modes R K B} (H : Satisfies a b f)
  (hS : Submodule.span R (insert 1 S) = ⊤)
include H hS

/-- The selected labels span all allowed generators. -/
theorem covers (c : R) (s : Slot R K) (hs : allowed all s) (n m : ℕ) :
    c • f (s, n, m) ∈ (modes S all c f).piece R (diag.wt n m) := by
  let U := (modes S all c f).piece R (diag.wt n m)
  have h (t : Slot R K) (ht : chosen S all t) : c • f (t, n, m) ∈ U :=
    (modes S all c f).mem R ⟨(t, n, m), ht⟩
  cases s with
  | none => exact h none (hs.resolve_left (by simp))
  | some X =>
    have hx : X ∈ Submodule.span R (insert 1 S) := by rw [hS]; exact Submodule.mem_top
    clear hs
    induction hx using Submodule.span_induction with
    | mem X hx =>
      rcases hx with rfl | hx
      · by_cases h' : all
        · rw [H.identity_mode, smul_comm]; exact U.smul_mem b (h none h')
        · exact h (some 1) (Or.inr ⟨rfl, h'⟩)
      · exact h (some X) (Or.inl hx)
    | zero =>
      have he := H (.smul n m 0 1)
      simp only [defect, zero_smul, sub_zero] at he
      rw [he, smul_zero]; exact zero_mem _
    | add X Y _ _ hx hy =>
      have he := H (.add n m X Y)
      simp only [defect, sub_eq_zero] at he
      rw [he, smul_add]; exact add_mem hx hy
    | smul d X _ hx =>
      have he := H (.smul n m d X)
      simp only [defect, sub_eq_zero] at he
      rw [he, smul_comm]; exact U.smul_mem d hx

/-- Selected words span the algebra. -/
theorem spanning (ha : a = c*r) (ord : Letter S all → Letter S all → Prop)
    [Std.Total ord] [IsTrans _ ord] :
    (modes S all c f).ordered R ord =
      (Algebra.adjoin R (Set.range (diag.family c f all).val)).toSubmodule := by
  have incl : ∀ k, diag.fil c f all k ≤ (modes S all c f).piece R k := by
    apply VertexAlgebraTools.Weighted.le_of_mem
    rintro ⟨⟨s, n, m⟩, hs⟩
    exact covers S all H hS c s hs n m
  have eq : Algebra.adjoin R (Set.range (modes S all c f).val) =
      Algebra.adjoin R (Set.range (diag.family c f all).val) := by
    apply le_antisymm
    · apply Algebra.adjoin_le
      rintro _ ⟨⟨g, hg⟩, rfl⟩
      exact Algebra.subset_adjoin ⟨⟨g, permitted S all hg⟩, rfl⟩
    · apply Algebra.adjoin_le
      rintro _ ⟨g, rfl⟩
      exact (modes S all c f).piece_le R _ (incl _ ((diag.family c f all).mem R g))
  rw [← eq]
  apply VertexAlgebraTools.Weighted.ordered_span
  · rintro ⟨⟨s, n, m⟩, _⟩
    change 0 ≤ diag.wt n m
    simp [diag, wt]; omega
  · rintro ⟨⟨s, n, m⟩, _⟩ ⟨⟨t, p, q⟩, ht⟩
    exact incl _ (diag.commutator all H ha s t (permitted S all ht) n m p q)

end Ordered

namespace A
open Weights Ordered
variable [Algebra ℚ R] (a b : R) (S : Set (Mat R K)) (hS : Submodule.span R (insert 1 S) = ⊤)
include hS

/-- Ordered chart words span the algebra. -/
theorem ordered_A (ord : Letter S True → Letter S True → Prop)
    [Std.Total ord] [IsTrans _ ord] :
    (modes S True 1 (gen K a b)).ordered R ord = ⊤ := by
  rw [spanning S True (satisfies K a b) hS (r := a) (one_mul a).symm]
  have he : Algebra.adjoin R (Set.range (diag.family 1 (gen K a b) True).val) = ⊤ := by
    apply all_modes
    intro g
    exact Algebra.subset_adjoin ⟨⟨g, Or.inr trivial⟩, one_smul R _⟩
  rw [he]; rfl
end A
end W1Infinity.DoubleCurrent
