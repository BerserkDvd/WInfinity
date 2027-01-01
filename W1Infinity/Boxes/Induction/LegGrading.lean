module

public import W1Infinity.Boxes.Induction.OrbitDegree
public import W1Infinity.Boxes.Induction.HighestTransfer

/-!
# Changing the level preserves the graded orbit

The two maps from the M2 algebra have the same kernel. Since their
relative energies both come from the same commutator, the induced
isomorphism is homogeneous. Apply this to the two charge conjugates.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted

open VertexAlgebraTools VertexSuperAlgebra GeneratingFunctions W1Infinity.W1Inf
open VertexModule (IsIrreducible)

variable {K M N : Type*} [Field K] [Algebra ℚ K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] {a b z c : K}
  [VertexModule K (W1Inf K a b z) M] [VertexModule K (W1Inf K a b c) N]
  {v : M} {u : N} {ω η : ℕ → K} {h k : K}

local notation "B" => shifted (sigma₂ a b) (sigma₃ a b)
local notation "π" => yangianAction a b z M
local notation "ρ" => yangianAction a b c N

/-- Equal reflected divisors before incorporating the levels suffice. -/
theorem orbit_degree_equiv {P Z : Multiset K} (hσ : sigma₃ a b ≠ 0)
    (hM : IsIrreducible K (W1Inf K a b z) M) (hv : W1Inf.IsHighestWeight a b z M ω v) (hv0 : v ≠ 0)
    (hp : ReflectedDivisor (sigma₃ a b) z Z P (highestPsi a b z ω)) (hh : modeL a b z M 0 v = h • v)
    (hN : IsIrreducible K (W1Inf K a b c) N) (hu : W1Inf.IsHighestWeight a b c N η u) (hu0 : u ≠ 0)
    (hq : ReflectedDivisor (sigma₃ a b) c Z P (highestPsi a b c η)) (hk : modeL a b c N 0 u = k • u) :
    ∃ e : Induction.orbit (B) (π) v ≃ₗ[K] Induction.orbit (B) (ρ) u,
      (∀ x, e (translate a b z v x) = translate a b c u x) ∧
      ∀ y, e (orbitDegree a b z v h y) = orbitDegree a b c u k (e y) := by
  let f := translate a b z v
  let g := translate a b c u
  have he : LinearMap.ker f = LinearMap.ker g := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    exact ⟨fun hx => Subtype.ext (hv.transfer hσ hv0 hp hu hu0 hq hN x (congrArg Subtype.val hx)),
      fun hx => Subtype.ext (hu.transfer hσ hu0 hq hv hv0 hp hM x (congrArg Subtype.val hx))⟩
  have hf := translate_onto a b z v
  have hg := translate_onto a b c u
  let e := (f.quotKerEquivOfSurjective hf).symm.trans
    ((Submodule.quotEquivOfEq _ _ he).trans (g.quotKerEquivOfSurjective hg))
  have hfg (x) : e (translate a b z v x) = translate a b c u x := by
    have h1 : (f.quotKerEquivOfSurjective hf).symm (translate a b z v x) = Submodule.Quotient.mk x :=
      (LinearEquiv.symm_apply_eq _).mpr rfl
    simp only [e, LinearEquiv.trans_apply, h1, Submodule.quotEquivOfEq_mk]
    rfl
  refine ⟨e, hfg, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := hf y
  rw [degree_translate hh, hfg, hfg, degree_translate hk]

/-- The cyclic shifted space in the conjugate module. -/
abbrev legOrbit (a b z : K) [VertexModule K (W1Inf K a b z) M] (v : M) :=
  Induction.orbit (shifted (sigma₂ a b) (sigma₃ a b)) (conjugateAction a b z M) v

/-- Energy relative to the ground, on the cyclic shifted space. -/
def legDegree (a b z : K) [VertexModule K (W1Inf K a b z) M] (v : M) (h : K) :
    Module.End K (legOrbit a b z v) :=
  relativeDegree (2*h) (Induction.orbitAction (shifted (sigma₂ a b) (sigma₃ a b))
    (conjugateAction a b z M) v (degreeMode _ _))

/-- All three diagrams can be arbitrary and either level can be a corner. -/
theorem leg_degree_equiv (hab : LinearIndependent ℚ ![a, b]) {Λ : Fin 3 → YoungDiagram}
    (hM : IsIrreducible K (W1Inf K a b z) M) (hv : W1Inf.IsHighestWeight a b z M ω v) (hv0 : v ≠ 0)
    (hp : highestPsi a b z ω = legsSeq a b z Λ) (hh : modeL a b z M 0 v = h • v)
    (hN : IsIrreducible K (W1Inf K a b c) N) (hu : W1Inf.IsHighestWeight a b c N η u) (hu0 : u ≠ 0)
    (hq : highestPsi a b c η = legsSeq a b c Λ) (hk : modeL a b c N 0 u = k • u) :
    ∃ e : legOrbit a b z v ≃ₗ[K] legOrbit a b c u,
      ∀ y, e (legDegree a b z v h y) = legDegree a b c u k (e y) := by
  obtain ⟨_, hv', hp'⟩ := conjugate_legs_divisor hab hv hv0 hp
  obtain ⟨_, hu', hq'⟩ := conjugate_legs_divisor hab hu hu0 hq
  have hi := isIrreducible_dualModule_iff.mpr hM
  have hj := isIrreducible_dualModule_iff.mpr hN
  have hh' : (letI := dualModule a b z M; modeL a b z M 0) v = h • v := by rw [modeL_dualModule, hh]
  have hk' : (letI := dualModule a b c N; modeL a b c N 0) u = k • u := by rw [modeL_dualModule, hk]
  let := dualModule a b z M
  let := dualModule a b c N
  obtain ⟨e, _, he⟩ := orbit_degree_equiv (sigma₃_ne_zero_of_independent hab) hi hv' hv0 hp' hh' hj hu' hu0 hq' hk'
  exact ⟨e, he⟩

end W1Infinity.Yangian.Shifted
