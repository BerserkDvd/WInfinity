module

public import W1Infinity.Yangian.Basis.SymbolBasis
public import W1Infinity.Yangian.Cuts.TriangularCut
import Mathlib.RingTheory.AlgebraTower
import Mathlib.Algebra.Polynomial.Basis

/-!
# The unextended M2 algebra

The positive chart spans by direct straightening. For independence choose
the raw positive modes in the signed basis and cut the ordered word at zero.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.YangianCharts

open VertexAlgebraTools W1Infinity.DoubleCurrent W1Infinity.DoubleCurrent.Parameters
open W1Infinity.DoubleCurrent.LoopShift W1Infinity.DoubleCurrent.LoopShift.Central
open W1Infinity.DoubleCurrent.Ordered W1Infinity.DoubleCurrent.PBW W1Infinity.DoubleCurrent.Weights
open GeneratingFunctions W1Infinity.Yangian W1Infinity.Yangian.AffineYangian W1Infinity.Yangian.Shifted

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "P" => Poly ℚ
local notation "a" => (MvPolynomial.X 0 : P)
local notation "b" => (MvPolynomial.X 1 : P)
local notation "s" => sigma₂ a b
local notation "p" => sigma₃ a b
local notation "g" => A.gen 1 a b
local notation "E" => (∅ : Set (Mat ℚ 1))

local notation "M" => M2 (s) (p)
local notation "Y" => AffineYangian (s) (p)
local notation "φ" => m2ToYangian (s) (p)

variable (r : ℕ × ℕ → ℕ × ℕ → Prop) [Std.Antisymm r] [Std.Total r] [IsTrans _ r]

omit [Std.Antisymm r] in
/-- Straightening the M2 presentation needs only the commutator bound in one chart. -/
theorem m2_span :
    ⊤ ≤ Submodule.span (P) (Set.range (m2Word (s) (p) (r := r))) := by
  let e := forgetSlot (ℕ × ℕ)
  obtain ⟨F, onto, _, val⟩ := scalar_quotient a b
  intro x hx
  clear hx
  obtain ⟨y, rfl⟩ := onto x
  have hy := A.ordered_A a b (constants (E)) (span_constants (E) one_basis.2) (InvImage r e)
  have h : y ∈ (Ordered.modes (constants (E)) True 1 (g)).ordered (P) (InvImage r e) :=
    hy.symm ▸ Submodule.mem_top
  induction h using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  | mem _ hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    refine Submodule.subset_span ⟨⟨l.map e, List.pairwise_map.mpr hl⟩, ?_⟩
    rw [m2Word, VertexAlgebraTools.Weighted.word, map_list_prod, List.map_map]
    rw [List.map_map]
    congr 2
    funext i
    obtain ⟨⟨slot, n, m⟩, hs⟩ := i
    have e₀ := scalar_only slot hs
    subst slot
    change M2.t (s) (p) n m = F ((1:P) • g (none, n, m))
    rw [one_smul, val]

/-- Retain the original M2 modes on the nonnegative part of the alphabet. -/
private def rawFamily : ℕ × ℤ → Y
  | (n, .ofNat m) => m2Mode (s) (p) n m
  | (n, .negSucc m) => loopMode (s) (p) (n, .negSucc m)

private theorem leads_family (i : ℕ × ℤ) : Leads (rawFamily i) i.1 i.2 := by
  rcases i with ⟨n, m | m⟩
  · exact leads_raw n m
  exact leads_loop (n, .negSucc m)

private def chartIndex (i : OrderedWord r) : ℕ × OrderedWord (Shifted.PBW.block r) :=
  (0, Shifted.PBW.joinLists r (⟨[], by simp⟩, i))

omit [Std.Antisymm r] [Std.Total r] [IsTrans _ r] in
private theorem index_injective : Function.Injective (chartIndex r) := by
  intro i j e
  have h := Shifted.PBW.join_injective r (congrArg Prod.snd e)
  exact congrArg Prod.snd h

/-- In the signed basis with raw positive letters the chart map is inclusion of words. -/
private theorem chart_subfamily :
    ∃ v : Module.Basis (ℕ × OrderedWord (Shifted.PBW.block r)) (P) (Y),
      ∀ i, v (chartIndex r i) = φ (m2Word (s) (p) i) := by
  obtain ⟨v, hv⟩ := universal_symbol_basis rawFamily leads_family (Shifted.PBW.block r)
  refine ⟨v, fun i => ?_⟩
  rw [hv]
  simp only [chartIndex, Shifted.PBW.joinLists, pow_zero, one_mul, List.map_nil, List.nil_append,
    List.map_map, m2Word, map_list_prod, Function.comp_def, m2ToYangian_t]
  rfl

/-- Ordered monomials in the scalar presentation form a basis over the two root parameters. -/
theorem universal_m2_basis :
    ∃ w : Module.Basis (OrderedWord r) (P) (M), ∀ i, w i = m2Word (s) (p) i := by
  obtain ⟨v, hv⟩ := chart_subfamily r
  have independent : LinearIndependent (P) (m2Word (s) (p) (r := r)) := by
    apply LinearIndependent.of_comp (φ).toLinearMap
    rw [show (φ).toLinearMap ∘ m2Word (s) (p) (r := r) = v ∘ chartIndex r from
      funext fun i => (hv i).symm]
    exact v.linearIndependent.comp _ (index_injective r)
  exact ⟨Module.Basis.mk independent (m2_span r), fun i => Module.Basis.mk_apply _ _ i⟩

/-- A linear retraction, valid before extension to arbitrary coefficients. -/
theorem m2_retraction : ∃ f : Y →ₗ[P] M, ∀ x, f (φ x) = x := by
  classical
  obtain ⟨v, hv⟩ := chart_subfamily chartOrder
  obtain ⟨w, hw⟩ := universal_m2_basis chartOrder
  let f := v.constr (P) (Function.extend (chartIndex chartOrder) w (fun _ => 0))
  have hf : f.comp (φ).toLinearMap = LinearMap.id := by
    apply w.ext
    intro i
    change f (φ (w i)) = w i
    rw [hw i, ← hv i, show f (v _) = _ from v.constr_basis _ _ _, (index_injective _).extend_apply, hw i]
  exact ⟨f, fun x => DFunLike.congr_fun hf x⟩

end W1Infinity.YangianCharts
