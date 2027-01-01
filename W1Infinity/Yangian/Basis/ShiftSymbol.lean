module

public import W1Infinity.Yangian.Basis.Symbols
import Mathlib.Tactic.Module

/-!
# The symbol of the shift

Twice the shift and the raw mode with both indices two differ by products
of Cartan generators of total cost at most two.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.YangianCharts

open VertexAlgebraTools W1Infinity.DoubleCurrent W1Infinity.DoubleCurrent.Parameters
open W1Infinity.DoubleCurrent.LoopShift W1Infinity.DoubleCurrent.LoopShift.Central
open W1Infinity.Yangian W1Infinity.Yangian.AffineYangian W1Infinity.Yangian.Shifted
open W1Infinity.Yangian.Shifted.PBW

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "P" => Poly ℚ
local notation "a" => (MvPolynomial.X 0 : P)
local notation "b" => (MvPolynomial.X 1 : P)
local notation "s" => sigma₂ a b
local notation "p" => sigma₃ a b
local notation "Y" => AffineYangian (s) (p)

local notation "R" => Polynomial (P)
local notation "V" => fil ℚ 1 True

local notation "B" => Central.letters ℚ 1 True

local notation "g" => A.gen 1 a b
local notation "t" => m2Mode (s) (p)
local notation "z" => psi (s) (p)

/-- The projection of a filtration piece, before injectivity has been proved. -/
private def projected (d : ℤ) : Submodule (P) (Y) :=
  ((V d).restrictScalars (P)).map fromGluing.toLinearMap

private theorem bounded {n : ℕ} {m : ℤ} {x : Y} (h : Leads x n m) :
    x ∈ projected ((n : ℤ)+1) :=
  ⟨h.val, h.mem, h.image⟩

private theorem widen_projected {d e : ℤ} (h : d ≤ e) : projected d ≤ projected e :=
  Submodule.map_mono (show ((V d).restrictScalars (P)) ≤ (V e).restrictScalars (P) from
    fun _ hx => widen ℚ 1 h hx)

private theorem product {d e : ℤ} {x y : Y} (hx : x ∈ projected d) (hy : y ∈ projected e) :
    x*y ∈ projected (d+e) := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  exact ⟨u*v, (B).mul (R) hu hv, map_mul fromGluing _ _⟩

private theorem reverse_mem {D A : Type*} [Ring A] [AddCommGroup D] [Module A D]
    {U : Submodule A D} {x y : D} (h : x - y ∈ U) : y - x ∈ U := by
  rw [← neg_sub]
  exact neg_mem h

/-- The raw mode lifts its own symbol. -/
theorem leads_raw (n m : ℕ) : Leads (t n m) n m := by
  have h := positive_filtered ℚ 1 (scalar_error ℚ 1 n m)
  rw [map_sub] at h
  refine ⟨copy ℚ 1 false (g (none, n, m)), (fromGluing_copy false _).trans (chart_plus a b n m), ?_⟩
  exact reverse_mem h

private theorem level_mem : z 0 ∈ projected 0 := by
  refine ⟨-central ℚ 1, (V 0).neg_mem (central_fil ℚ 1 True), ?_⟩
  change fromGluing _ = _
  rw [map_neg fromGluing (central ℚ 1), fromGluing_central, neg_neg]

private theorem first_mem : z 1 ∈ projected 1 := bounded (leads_raw 0 0)

private theorem second_eq {D : Type*} [CommRing D] [Algebra ℚ D] (v w : D) :
    psi v w 2 = -((2:D) • m2Mode v w 1 1) - w • (psi v w 0 * psi v w 1) := by
  have hr : ratInv D 4 * 4 = 1 := by
    simpa [mul_comm] using mul_ratInv D (n := 4) (by decide)
  have he : (2:D) * ratInv D 4 * 2 = 1 := by convert hr using 1; ring
  rw [m2Mode_one_one, anti_psi_zero, smul_neg, neg_neg, smul_smul, smul_add, smul_smul,
    he, one_smul, smul_comm w (2:D), smul_smul, he, one_smul, add_sub_cancel_right]

private theorem second_mem : z 2 ∈ projected 2 := by
  rw [second_eq]
  exact sub_mem (neg_mem (Submodule.smul_mem _ _ (bounded (leads_raw 1 1))))
    (Submodule.smul_mem _ _ (widen_projected (by decide : (0:ℤ)+1 ≤ 2) (product level_mem first_mem)))

private theorem advance_eq {D : Type*} [CommRing D] [Algebra ℚ D] (v w : D) :
    advance v w - m2Mode v w 2 2 =
      -((2 * ratInv D 6 * w + algebraMap ℚ D (2/3) * w) • (psi v w 0 * psi v w 2)) -
      (algebraMap ℚ D (1/6) * w) • (psi v w 1 * psi v w 1) -
      (algebraMap ℚ D (1/3) * w ^ 2) • (psi v w 0 * psi v w 0 * psi v w 1) +
      (algebraMap ℚ D (1/6) * v) • psi v w 1 := by
  have hr : (2:D) * ratInv D 6 = algebraMap ℚ D (1/3) := by
    rw [ratInv, ← map_ofNat (algebraMap ℚ D) 2, ← map_mul]
    norm_num
  rw [advance, shiftElt, smul_smul, hr, m2Mode_two_two]
  module

private theorem combination {D E : Type*} [CommRing D] [AddCommGroup E] [Module D E]
    (N : Submodule D E) {x y u v : E} (r₁ r₂ r₃ r₄ : D)
    (hx : x ∈ N) (hy : y ∈ N) (hu : u ∈ N) (hv : v ∈ N) :
    -(r₁ • x) - r₂ • y - r₃ • u + r₄ • v ∈ N :=
  N.add_mem (N.sub_mem (N.sub_mem (N.neg_mem (N.smul_mem _ hx)) (N.smul_mem _ hy))
    (N.smul_mem _ hu)) (N.smul_mem _ hv)

private theorem advance_mem : advance (s) (p) - t 2 2 ∈ projected 2 := by
  rw [advance_eq]
  have h₀ := product level_mem level_mem
  have h₁ := product level_mem second_mem
  have h₂ := product first_mem first_mem
  have h₃ := widen_projected (by decide : (0:ℤ)+0+1 ≤ 2) (product h₀ first_mem)
  have h₄ := widen_projected (by decide : (1:ℤ) ≤ 2) first_mem
  exact combination (projected 2) (2 * ratInv (P) 6 * (p) + algebraMap ℚ (P) (2/3) * (p))
    (algebraMap ℚ (P) (1/6) * (p)) (algebraMap ℚ (P) (1/3) * (p)^2)
    (algebraMap ℚ (P) (1/6) * (s)) h₁ h₂ h₃ h₄

/-- The shift operator lifts the symbol with both indices two. -/
theorem leads_advance : Leads (advance (s) (p)) 2 2 := by
  obtain ⟨u, hu, he⟩ := advance_mem
  have v := leads_raw 2 2
  refine ⟨u+v.val, ?_, ?_⟩
  · change fromGluing u = _ at he
    rw [map_add fromGluing u v.val, he, v.image, sub_add_cancel]
  rw [add_sub_assoc u v.val _]
  exact (V 2).add_mem hu v.lower

end W1Infinity.YangianCharts
