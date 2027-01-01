module

public import W1Infinity.Degenerate.PlanePartitions.RouteDivisor
public import W1Infinity.Boxes.Induction.LegPrefix
import Mathlib.Tactic.Ring

/-!
# The two highest functions from the same boxes

At the level of the ordered stack the extra root of the ordinary
leg function cancels the final pole. For an arbitrary level, insert
a vacuum on the left. The two descriptions then have identical
reflected divisors.
-/

@[expose] public section

namespace W1Infinity

open VertexAlgebraTools BoxSet GeneratingFunctions W1Infinity.W1Inf W1Inf.RationalModules Yangian

namespace Degenerate.LegRoute

variable {K : Type*} [Field K] [Algebra ℚ K] {E : BosonParameters K}
  {Λ : Fin 3 → YoungDiagram} {N : Box} {A : Assignment} {L : List Assignment}

local notation "a" => E.e 0
local notation "b" => E.e 1
local notation "σ" => sigma₃ (a) (b)
local notation "z" => E.total (E.level A.kind) L

omit [Algebra ℚ K] in
/-- At the corner level the reflected zeros and poles are precisely the ordered Fock pairs. -/
theorem reflected (R : LegRoute Λ N (A :: L)) {P Z : Multiset Box} {w : ℕ → K}
    (hp : ((E.pairs 0 (A :: L)).map Prod.fst : Multiset K) = P.map (fun x => E.height N - E.height x))
    (hz : ((E.pairs 0 (A :: L)).map Prod.snd : Multiset K) = Z.map (fun x => E.height N - E.height x))
    (hw : HasZerosPoles (σ) w (E.pairs 0 (A :: L))) :
    ReflectedDivisor (σ) (z) (Z.map E.height) ((N ::ₘ P).map E.height) w := by
  have h := hw.hasDivisor
  rw [hp, hz] at h
  unfold ReflectedDivisor
  rw [show -((σ)*(z)) = E.height N from R.level E]
  simp only [Multiset.map_cons, Multiset.map_map, Function.comp_def, sub_self]
  exact hasDivisor_cons.mpr h

/-- The same route gives a divisor of the ordinary module with legs at every level. -/
theorem ordinary (hab : LinearIndependent ℚ ![a, b]) {P Z : Multiset Box}
    (hd : (legs Λ).HasBoxDivisor Z (N ::ₘ P)) (t : K) :
    GeneratingFunctions.HasDivisor (σ) (legsSeq (a) (b) t Λ)
      (-((σ)*t) ::ₘ Z.map E.height) ((N ::ₘ P).map E.height) := by
  have h := hd.hasDivisor hab
  rw [legsSeq_eq hab h]
  exact hasDivisor_divisorSeq (sigma₃_ne_zero_of_independent hab) _ h.card_eq

end Degenerate.LegRoute

end W1Infinity
