module

public import W1Infinity.Yangian.Symmetric.SymmetricSplit
public import W1Infinity.Yangian.Symmetric.SymmetricModes

/-!
# Pulling the low-mode formulas back from a split presentation

All numerical coefficients are rational and all parameters in these
formulas are symmetric. The locally finite correction can therefore
be compared term by term.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Sym

open VertexAlgebraTools VertexModule Yangian.AffineYangian

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] [Algebra R S]
  {s p : R} {a b : S} (z : R)
  (hs : algebraMap R S s = sigma₂ a b) (hp : algebraMap R S p = sigma₃ a b)

local notation "g" => algebraMap R S
local notation "W" => W1Sym R s p z
local notation "U" => W1Inf S a b (g z)
local notation "φ" => splitMap z hs hp
local notation "sp" => Yangian.AffineYangian.specialize (g) hs hp

attribute [local instance 100] LieRing.ofAssociativeRing

variable {M : Type*} [AddCommGroup M] [Module R M] [Module S M]
  [VertexModule R (W1Sym R s p z) M] [VertexModule S (W1Inf S a b (algebraMap R S z)) M]
  {ρ : Yangian.AffineYangian s p →ₐ[R] Module.End R M}

local notation "J" => current s p z M
local notation "L" => stressMode s p z M
local notation "V" => thirdMode s p z M
local notation "J'" => W1Inf.modeJ a b (g z) M
local notation "L'" => W1Inf.modeL a b (g z) M
local notation "V'" => W1Inf.modeV a b (g z) M
local notation "π" => W1Inf.yangianAction a b (g z) M

/-- Test compatibility on operators after extending scalars. -/
theorem corresponds_of_split
    (hc : ∀ (r : R) (v : M), r • v = g r • v)
    (ha : ∀ n c (v : M), act (R := R) n c v = act (R := S) n (φ c) v)
    (hy : ∀ y v, ρ y v = π (sp y) v) : Corresponds s p z ρ := by
  have hj (n v) : J n v = J' n v := by
    rw [current, ha, splitMap_low]
    rfl
  have hl (n v) : L n v = L' n v := by
    rw [stressMode, ha, splitMap_low]
    rfl
  have hv (n v) : V n v = V' n v := by
    rw [thirdMode, ha, splitMap_low]
    rfl
  have he (v : M) : energy s p z M v = W1Inf.yangianT a b (g z) M v := by
    simp only [energy, W1Inf.yangianT, Yangian.hamiltonian, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.sub_apply, Yangian.bilocal, VertexAlgebraTools.locSum_apply, mul_apply_eq_comp, hc, map_ratHalf, hp,
      map_mul, map_ratInv, map_add, map_natCast, map_one, hj, hl, hv]
  have h := W1Inf.currentModes a b (g z) M
  constructor
  · apply LinearMap.ext
    intro v
    rw [hy, specialize_e, W1Inf.yangianAction_e, hj]
    rfl
  · apply LinearMap.ext
    intro v
    rw [hy, specialize_f, W1Inf.yangianAction_f, LinearMap.neg_apply, hj]
    rfl
  · apply LinearMap.ext
    intro v
    rw [hy, specialize_e, W1Inf.yangianAction_e, W1Inf.yangianE_one, hl]
  · apply LinearMap.ext
    intro v
    rw [hy, specialize_f, W1Inf.yangianAction_f, W1Inf.yangianF_one, LinearMap.neg_apply,
      LinearMap.neg_apply, hl]
  · apply LinearMap.ext
    intro v
    rw [hy, specialize_psi, W1Inf.yangianAction_psi, W1Inf.yangianPsi_zero, LinearMap.smul_apply,
      LinearMap.smul_apply, hc]
    rfl
  · apply LinearMap.ext
    intro v
    rw [hy, specialize_psi, W1Inf.yangianAction_psi, W1Inf.yangianPsi_one, hj]
  · apply LinearMap.ext
    intro v
    rw [hy, specialize_psi, W1Inf.yangianAction_psi, W1Inf.yangianPsi_two, LinearMap.smul_apply,
      LinearMap.smul_apply, hc, map_ofNat, hl]
  · apply LinearMap.ext
    intro v
    simp only [hy, specialize_psi, W1Inf.yangianAction_psi, W1Inf.yangianPsi_three, LinearMap.smul_apply,
      LinearMap.add_apply, hc, map_ofNat, map_mul, hp, he, hl]
  · intro m n
    apply LinearMap.ext
    intro v
    simpa only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, hj, hl, LinearMap.smul_apply,
      hc, map_neg, map_intCast] using LinearMap.congr_fun (h.LJ m n) v
  · intro m
    apply LinearMap.ext
    intro v
    simpa only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, hj, hl, hv, LinearMap.smul_apply,
      hc, map_mul, map_ofNat, map_intCast, add_zero] using LinearMap.congr_fun (h.JV m 0) v
  · intro m
    apply LinearMap.ext
    intro v
    simpa only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, hj, hl, hv, LinearMap.smul_apply,
      hc, map_mul, map_ofNat, map_intCast, add_zero, Int.cast_zero, sub_zero, map_add, map_pow,
      map_sub, map_ratInv, hs, hp] using LinearMap.congr_fun (h.LV m 0) v

end W1Infinity.W1Sym
