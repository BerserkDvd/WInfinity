module

public import W1Infinity.Yangian.Basis.Comparison
import Mathlib.RingTheory.AlgebraTower
import Mathlib.Algebra.Polynomial.Basis

/-!
# Ordered triangular bases over the polynomial ring in the roots

Every change of a letter lowers cost by one in the signed filtration.
The ordered filtration expresses the resulting errors in the old basis,
even when the piece of that cost has infinite rank.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.YangianCharts

open VertexAlgebraTools W1Infinity.DoubleCurrent W1Infinity.DoubleCurrent.Parameters
open W1Infinity.DoubleCurrent.LoopShift W1Infinity.DoubleCurrent.LoopShift.Central
open GeneratingFunctions W1Infinity.Yangian W1Infinity.Yangian.AffineYangian W1Infinity.Yangian.Shifted
open W1Infinity.Yangian.Shifted.PBW

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "P" => Poly ℚ
local notation "a" => (MvPolynomial.X 0 : P)
local notation "b" => (MvPolynomial.X 1 : P)
local notation "s" => sigma₂ a b
local notation "p" => sigma₃ a b
local notation "Y" => AffineYangian (s) (p)
local notation "G" => Presented ℚ 1
local notation "R" => Polynomial (P)

local notation "T" => Central.mode ℚ 1 none

open W1Infinity.DoubleCurrent.Ordered W1Infinity.DoubleCurrent.PBW W1Infinity.DoubleCurrent.Weights

local notation "E" => (∅ : Set (Mat ℚ 1))
local notation "J" => ChosenMode ℚ 1 (constants (E)) True
local notation "C" => Central.chosenLetters ℚ 1 (constants (E)) True

variable (F : ℕ × ℤ → Y) (hF : ∀ i, Leads (F i) i.1 i.2)

include hF

variable (r : J → J → Prop) [Std.Antisymm r] [Std.Total r] [IsTrans _ r]

/-- The triangular basis over the central polynomial algebra. -/
theorem central_triangular_basis :
    ∃ v : Module.Basis (OrderedWord r) (R) (G), ∀ i, v i = (i.val.map (newLetter F hF)).prod := by
  obtain ⟨w, hw⟩ := central_basis r
  refine VertexAlgebraTools.triangular_basis (fun i : OrderedWord r => ((C).cost i.val).toNat)
    (fun i => (i.val.map (newLetter F hF)).prod) w ?_
  intro i
  rw [hw]
  have h := new_product_leads F hF i.val
  rw [Central.ordered_filtration ℚ 1 _ True (span_constants (E) one_basis.2) r] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨l, hl, hs, rfl⟩
  refine ⟨⟨l, hs⟩, ?_, hw _⟩
  change ((C).cost l).toNat < ((C).cost i.val).toNat
  have h₀ := nonneg_cost (C) (fun _ => add_nonneg (Nat.cast_nonneg _) zero_le_one) l
  omega

/-- Powers of the central generator and ordered triangular words give a basis. -/
theorem universal_symbol_basis (t : ℕ × ℤ → ℕ × ℤ → Prop)
    [Std.Antisymm t] [Std.Total t] [IsTrans _ t] :
    ∃ v : Module.Basis (ℕ × OrderedWord t) (P) (Y), ∀ i, v i = (-psi (s) (p) 0)^i.1 * (i.2.val.map F).prod := by
  let e := forgetSlot (ℕ × ℤ)
  let : Std.Antisymm (InvImage t e) := InvImage.antisymm e.injective
  obtain ⟨v, hv⟩ := central_triangular_basis F hF (InvImage t e)
  let w := ((Polynomial.basisMonomials (P)).smulTower v).map comparison.toLinearEquiv
  refine ⟨w.reindex (Equiv.prodCongr (Equiv.refl ℕ) (forgetWords e t)), fun i => ?_⟩
  simp only [Module.Basis.reindex_apply, w, Module.Basis.map_apply, AlgEquiv.toLinearEquiv_apply,
    Module.Basis.smulTower_apply, Polynomial.coe_basisMonomials, Polynomial.monomial_one_right_eq_X_pow,
    Algebra.smul_def, map_pow, central_X, hv]
  change fromGluing (central ℚ 1 ^ i.1 * ((i.2.val.map e.symm).map (newLetter F hF)).prod) = _
  rw [map_mul, map_pow, fromGluing_central, map_list_prod, List.map_map, List.map_map]
  congr 3
  funext j
  exact (hF j).image

omit hF in
/-- A loop mode is its own leading symbol. -/
theorem leads_loop (i : ℕ × ℤ) : Leads (loopMode (s) (p) i) i.1 i.2 := by
  refine ⟨T i.1 i.2, fromGluing_mode _ _, ?_⟩
  rw [sub_self (T i.1 i.2)]
  exact zero_mem _

omit hF in
/-- Signed words with arbitrary central powers form a basis over the root polynomial ring. -/
theorem universal_loop_basis (t : ℕ × ℤ → ℕ × ℤ → Prop)
    [Std.Antisymm t] [Std.Total t] [IsTrans _ t] :
    ∃ v : Module.Basis (ℕ × OrderedWord t) (P) (Y), ∀ i, v i = loopWord (s) (p) i :=
  universal_symbol_basis _ leads_loop t

end W1Infinity.YangianCharts
