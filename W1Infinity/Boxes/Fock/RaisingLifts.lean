module

public import W1Infinity.Boxes.Annihilators.LevelChange
public import W1Infinity.Yangian.InducedModules.InducedVacuum

/-!
# Homogeneous lifts of vacuum monomials

Choose a linear combination of words in the raising letters only for each
monomial of the vacuum. Its degree is the conformal weight of that monomial.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools GeneratingFunctions W1Infinity.Yangian Yangian.AffineYangian VertexSuperAlgebra W1Infinity.Fock

attribute [local instance] VertexModule.adjoint
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] [Algebra ℚ K]

namespace Yangian.Shifted

variable (s p : K)

local notation "Y" => AffineYangian s p
local notation "D" => psi s p 2

/-- Homogeneous words of length n in the raising generators in the regular representation. -/
def raisingPart (n : ℕ) : Submodule K (Y) :=
  raised (fun j => LinearMap.mulLeft K (e s p j)) 1 n

omit [Algebra ℚ K] in
/-- Charge of a homogeneous raising polynomial. -/
theorem raisingPart_charge (n : ℕ) (x : Y) (hx : x ∈ raisingPart s p n) :
    D*x - x*D = (2 * (n : K)) • x := by
  let T := LinearMap.mulLeft K (D) - LinearMap.mulRight K (D)
  have ht (n : ℕ) : raisingPart s p n ≤ LinearMap.ker (T - (2 * (n : K)) • LinearMap.id) := by
    induction n with
    | zero =>
      refine Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
      simp [T]
    | succ n ih =>
      apply raised_succ_le
      intro j y hy
      have h : D*y - y*D = (2 * (n : K)) • y := sub_eq_zero.mp (LinearMap.mem_ker.mp (ih hy))
      apply LinearMap.mem_ker.mpr
      apply sub_eq_zero.mpr
      change D * (e s p j * y) - e s p j * y * D = (2 * ((n+1 : ℕ) : K)) • (e s p j * y)
      change ⁅D, e s p j * y⁆ = _
      rw [lie_mul_eq, (relations s p).psi2_e, show ⁅D, y⁆ = _ from h, smul_mul_assoc,
        mul_smul_comm, ← add_smul, Nat.cast_succ, mul_add, mul_one, add_comm]
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (ht n hx))

end Yangian.Shifted

namespace W1Inf

open Yangian.Shifted

variable (a b z : K)

local notation "s" => sigma₂ a b
local notation "p" => sigma₃ a b
local notation "Y" => AffineYangian (s) (p)
local notation "W" => W1Inf K a b z
local notation "Ω" => (vac (𝕜 := K) : W)

/-- Each monomial has a lift using only raising operators, of the prescribed degree. -/
theorem exists_raisingLift (m : WMonomial) :
    ∃ x ∈ raisingPart (s) (p) (wMonWeight m), vacuumEvaluation a b z x = basis m := by
  have h (j : ℕ) (x : Y) :
      vacuumEvaluation a b z (LinearMap.mulLeft K (e (s) (p) j) x) =
        yangianE a b z (W) j (vacuumEvaluation a b z x) := by
    change yangianAction a b z (W) (e (s) (p) j * x) (Ω) = _
    rw [map_mul, mul_apply_eq_comp, yangianAction_e]
    rfl
  have he : vacuumEvaluation a b z 1 = Ω := by
    change yangianAction a b z (W) 1 (Ω) = _
    rw [map_one, one_apply_eq_self]
  have hmap := map_raised h 1 (wMonWeight m)
  rw [he, raised_vac] at hmap
  change basis m ∈ (raisingPart (s) (p) (wMonWeight m)).map (vacuumEvaluation a b z)
  rw [raisingPart, hmap]
  exact basis_mem_wt m

/-- A raising lift for each vacuum monomial. -/
def raisingLift (m : WMonomial) : Y := (exists_raisingLift a b z m).choose

/-- The chosen lift belongs to the required raising degree. -/
theorem raisingLift_mem (m : WMonomial) :
    raisingLift a b z m ∈ raisingPart (s) (p) (wMonWeight m) :=
  (exists_raisingLift a b z m).choose_spec.1

/-- The lift gives the original vacuum basis. -/
theorem raisingLift_apply (m : WMonomial) :
    vacuumEvaluation a b z (raisingLift a b z m) = basis m :=
  (exists_raisingLift a b z m).choose_spec.2

end W1Inf

end W1Infinity
