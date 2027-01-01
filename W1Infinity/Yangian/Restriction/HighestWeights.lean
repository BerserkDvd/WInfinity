module

public import W1Infinity.Yangian.Shifted.Modes
public import W1Infinity.Yangian.Triangular
import VertexAlgebraTools.Algebra.Eigenvectors
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Ring

/-!
# Uniqueness of cyclic simple highest weight modules of the shifted algebra

Two nonzero highest vectors with the same Cartan sequence and simple cyclic spans
have the same annihilator left ideal. This determines the pointed cyclic module.
The proof compares their degree-zero projections using triangular spanning. No
independence or finite-dimensionality of the positive degree spaces is required.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted

open VertexAlgebraTools AffineYangian

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] {s p : K}

/-- The raising modes in the chart at zero. -/
def up (s p : K) (i : ℕ) : shifted s p :=
  ⟨e s p (i + 1), (shifted_le_iff.mp (le_refl (shifted s p))).1 i⟩

/-- The lowering modes in the chart at zero. -/
def down (s p : K) (i : ℕ) : shifted s p :=
  ⟨f s p i, (shifted_le_iff.mp (le_refl (shifted s p))).2.1 i⟩

/-- The Cartan modes of the chart, with the level included. -/
def cartan (s p : K) (i : ℕ) : shifted s p :=
  ⟨psi s p i, (shifted_le_iff.mp (le_refl (shifted s p))).2.2 i⟩

private theorem chart_span (x : shifted s p) :
    x ∈ Submodule.span K (Relations.triangularWords (up s p) (down s p) (cartan s p) 0 0) := by
  let L := (shifted s p).val.toLinearMap
  let T := Submodule.span K (Relations.triangularWords (up s p) (down s p) (cartan s p) 0 0)
  have h : Submodule.span K (Relations.triangularWords (e s p) (f s p) (psi s p) 1 0) ≤ T.map L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, v, w, rfl⟩
    refine ⟨_, Submodule.subset_span ⟨u, v, w, rfl⟩, ?_⟩
    simp [L, List.map_map, Function.comp_def, up, down, cartan]
  obtain ⟨y, hy, he⟩ := h ((relations s p).triangular_le 1 0 (show x.val ∈ shifted s p from x.property))
  exact (show y = x from Subtype.ext he) ▸ hy

variable {M : Type*} [AddCommGroup M] [Module K M]
  {ρ : (shifted s p) →ₐ[K] Module.End K M} {v : M} {w : ℕ → K}

/-- Highest vector with Cartan weights `w` and simple cyclic span. The last condition
says that each nonzero vector in the span generates it. -/
structure SimpleHighest (ρ : (shifted s p) →ₐ[K] Module.End K M) (w : ℕ → K) (v : M) : Prop where
  ne : v ≠ 0
  kill : ∀ j, ρ (down s p j) v = 0
  weight : ∀ j, ρ (cartan s p j) v = w j • v
  cyclic : ∀ x, ρ x v ≠ 0 → ∃ y, ρ y (ρ x v) = v

namespace SimpleHighest

private def higher (ρ : (shifted s p) →ₐ[K] Module.End K M) (w : ℕ → K) :=
  ⨆ n : ℕ, (ρ (cartan s p 2)).eigenspace (w 2 + ((n + 1 : ℕ) : K) * 2)

variable (h : SimpleHighest ρ w v)
include h

private theorem raiseWeight (u : List ℕ) :
    ρ (cartan s p 2) (ρ (u.map (up s p)).prod v) =
      (w 2 + (u.length : K) * 2) • ρ (u.map (up s p)).prod v := by
  induction u with
  | nil => simpa using h.weight 2
  | cons j u ih =>
    have e : ⁅cartan s p 2, up s p j⁆ = (2 : K) • up s p j := by
      apply Subtype.ext
      exact (relations s p).psi2_e (j + 1)
    rw [Ring.lie_def] at e
    have a := LinearMap.congr_fun (congrArg ρ e) (ρ (u.map (up s p)).prod v)
    rw [map_sub, map_mul, map_mul, map_smul, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      ih, map_smul, LinearMap.smul_apply] at a
    rw [List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp, List.length_cons, Nat.cast_succ,
      show w 2 + ((u.length : K) + 1) * 2 = 2 + (w 2 + (u.length : K) * 2) by ring, add_smul]
    exact sub_eq_iff_eq_add.mp a

private theorem topWord (u l r : List ℕ) :
    ρ ((u.map (up s p)).prod * ((l.map (cartan s p)).prod * (r.map (down s p)).prod)) v -
      (if r = [] ∧ u = [] then (l.map w).prod else 0) • v ∈ higher ρ w := by
  have weightList : ρ (l.map (cartan s p)).prod v = (l.map w).prod • v := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp, ih, map_smul, h.weight,
        List.map_cons, List.prod_cons, mul_smul, smul_comm]
  cases r with
  | cons i r =>
    have killList : ρ ((i :: r).map (down s p)).prod v = 0 := by
      induction r generalizing i with
      | nil => simpa using h.kill i
      | cons j r ih =>
        rw [List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp, ih, map_zero]
    rw [map_mul, mul_apply_eq_comp, map_mul, mul_apply_eq_comp, killList]
    simp
  | nil =>
    simp only [List.map_nil, List.prod_nil, mul_one, map_mul, mul_apply_eq_comp, weightList, map_smul]
    cases u with
    | nil => simp
    | cons i u =>
      rw [ite_eq_right (by simp), zero_smul, sub_zero]
      apply Submodule.smul_mem
      exact Submodule.mem_iSup_of_mem u.length (Module.End.mem_eigenspace_iff.mpr (h.raiseWeight (i :: u)))

private theorem scalar_eq [Algebra ℚ K] {c : K} (hc : c • v ∈ higher ρ w) : c = 0 := by
  have : CharZero K := algebraRat.charZero K
  have e := VertexAlgebraTools.eq_zero_of_mem_iSup
    (L := ρ (cartan s p 2)) (μ := fun n : ℕ => w 2 + ((n + 1 : ℕ) : K) * 2) (h := w 2)
    (fun n => add_ne_left.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) two_ne_zero))
    (by rw [map_smul, h.weight, smul_comm]) hc
  exact (smul_eq_zero.mp e).resolve_right h.ne

variable {N : Type*} [AddCommGroup N] [Module K N] {τ : (shifted s p) →ₐ[K] Module.End K N}
  {z : N} (k : SimpleHighest τ w z)
include k

private theorem common_scalar (x : shifted s p) :
    ∃ c : K, ρ x v - c • v ∈ higher ρ w ∧ τ x z - c • z ∈ higher τ w := by
  induction chart_span x using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨u, l, r, rfl⟩ := hy
    exact ⟨_, h.topWord u l r, k.topWord u l r⟩
  | zero => exact ⟨0, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨c, hc, hc'⟩ := ha
    obtain ⟨d, hd, hd'⟩ := hb
    refine ⟨c + d, ?_, ?_⟩
    · rw [map_add, LinearMap.add_apply, add_smul, add_sub_add_comm]
      exact add_mem hc hd
    · rw [map_add, LinearMap.add_apply, add_smul, add_sub_add_comm]
      exact add_mem hc' hd'
  | smul a b _ hb =>
    obtain ⟨c, hc, hc'⟩ := hb
    refine ⟨a * c, ?_, ?_⟩
    · rw [map_smul, LinearMap.smul_apply, mul_smul, ← smul_sub]
      exact Submodule.smul_mem _ _ hc
    · rw [map_smul, LinearMap.smul_apply, mul_smul, ← smul_sub]
      exact Submodule.smul_mem _ _ hc'

private theorem vanishes [Algebra ℚ K] (x : shifted s p) (hx : ρ x v = 0) : τ x z = 0 := by
  by_contra hn
  obtain ⟨y, hy⟩ := k.cyclic x hn
  obtain ⟨c, hc, hd⟩ := h.common_scalar k (y * x)
  rw [map_mul, mul_apply_eq_comp, hx, map_zero, zero_sub, neg_mem_iff] at hc
  rw [map_mul, mul_apply_eq_comp, hy, h.scalar_eq hc, zero_smul, sub_zero] at hd
  exact one_ne_zero (k.scalar_eq (show (1 : K) • z ∈ higher τ w by rwa [one_smul]))

/-- Equality of the annihilator ideals, hence uniqueness of the pointed cyclic module. -/
theorem annihilator_iff [Algebra ℚ K] (x : shifted s p) : ρ x v = 0 ↔ τ x z = 0 :=
  ⟨h.vanishes k x, k.vanishes h x⟩

end SimpleHighest

end W1Infinity.Yangian.Shifted
