module

public import W1Infinity.Degenerate.ParticlePair
public import VertexAlgebraTools.Algebra.PolynomialFamily

/-!
# Varying a single exponent

Multiplication by the corresponding variable intertwines successive
integer shifts of the exponent. The energy varies polynomially and the
current is fixed. This remains true after adjoining other variables.
A matrix coefficient vanishing at one exponent therefore vanishes at
infinitely many exponents and is zero identically.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Degenerate

open VertexAlgebraTools FormalCalculus Yangian.Particles Yangian.Shifted

universe u

variable {K : Type u} [Field K] [Algebra ℚ K] {s p : K}

/-- A family with a shift by one on a fixed vector space. -/
structure Exponent (s p : K) where
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module K carrier]
  energy : K → Module.End K carrier
  current : ℤ → Module.End K carrier
  action : ∀ t, IsCurrentAction s p 0 (energy t) current
  poly : PolynomialFamily energy
  shift : Module.End K carrier
  inj : Function.Injective shift
  shift_energy : ∀ t, energy t * shift = shift * energy (t+1)
  shift_current : ∀ n, Commute shift (current n)

attribute [instance] Exponent.addCommGroup Exponent.module

namespace Exponent

variable (F : Exponent s p)

/-- Fixing the exponent recovers an ordinary space of functions. -/
def atValue (t : K) : PointSpace s p where
  carrier := F.carrier
  energy := F.energy t
  current := F.current
  action := F.action t

/-- The action depends polynomially on the exponent. -/
theorem polynomial (d : M2 s p) : PolynomialFamily (fun t => (F.action t).m2.hom d) := by
  induction d using M2.generator_induction with
  | energy => simp only [IsM2Action.hom_energy]; exact F.poly
  | vertical n => simp only [IsM2Action.hom_vertical]; exact PolynomialFamily.const _
  | algebraMap r => simp only [AlgHom.commutes]; exact PolynomialFamily.const _
  | add a b ha hb => simp only [map_add]; exact ha.add hb
  | mul a b ha hb => simp only [map_mul]; exact ha.mul hb

/-- The shift intertwines exponents differing by one. -/
theorem intertwines (d : M2 s p) (t : K) :
    (F.action t).m2.hom d * F.shift = F.shift * (F.action (t+1)).m2.hom d := by
  induction d using M2.generator_induction with
  | energy => simp only [IsM2Action.hom_energy]; exact F.shift_energy t
  | vertical n => simp only [IsM2Action.hom_vertical]; exact (F.shift_current _).symm.eq
  | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes, Algebra.commutes]
  | add a b ha hb => rw [map_add, map_add, add_mul, mul_add, ha, hb]
  | mul a b ha hb => rw [map_mul, map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]

/-- An element of the algebra of M2 branes that acts by zero for one value of the exponent acts by zero for all
values. -/
theorem vanishes {d : M2 s p} {x : K} (h : (F.atValue x).hom d = 0) (y : K) : (F.atValue y).hom d = 0 := by
  have : CharZero K := algebraRat.charZero K
  have hi : Function.Injective (fun n : ℕ => x + n) := fun _ _ e => Nat.cast_injective (add_left_cancel e)
  refine (F.polynomial d).vanishes ((Set.infinite_range_of_injective hi).mono ?_) y
  rintro _ ⟨n, rfl⟩
  change (F.action (x + (n : K))).m2.hom d = 0
  induction n with
  | zero => rw [Nat.cast_zero, add_zero]; exact h
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc]
    apply LinearMap.ext
    intro v
    apply F.inj
    have e := LinearMap.congr_fun (F.intertwines d (x + n)) v
    rw [ih, zero_mul, LinearMap.zero_apply, mul_apply_eq_comp] at e
    rw [LinearMap.zero_apply, map_zero, e]

/-- Adding a particle with a fixed exponent preserves the varying family. -/
def add (ℓ : LineKind s p) (y : K) : Exponent s p where
  carrier := HahnSeries ℤ F.carrier
  energy t := particleEnergy ℓ.ε (p * ℓ.ε') y (F.energy t) F.current
  current := particleCurrent ℓ.ε' F.current
  action t := (F.action t).particle ℓ.inv ℓ.root y
  poly := ((F.poly.map (mapCoeffHom K F.carrier).toLinearMap).add
    (PolynomialFamily.const (ℓ.ε • (derivX y * derivX y)))).add
    (PolynomialFamily.const ((2 * (p * ℓ.ε')) • seriesOp (creation F.current 1)))
  shift := mapCoeff F.shift
  inj := fun f g e => HahnSeries.ext (funext fun i => F.inj
    (congrArg (fun h : HahnSeries ℤ F.carrier => h.coeff i) e))
  shift_energy t := by
    have hc := commute_particleEnergy ℓ.ε (p * ℓ.ε') y (Commute.zero_right F.shift) F.shift_current
    have hm := congrArg (mapCoeffHom K F.carrier) (F.shift_energy t)
    rw [map_mul, map_mul, mapCoeffHom_apply, mapCoeffHom_apply, mapCoeffHom_apply] at hm
    have hz : mapCoeff (0 : Module.End K F.carrier) = 0 := map_zero (mapCoeffHom K F.carrier)
    simp only [particleEnergy, addE, hz, zero_add, Commute, SemiconjBy] at hc
    simp only [particleEnergy, addE, add_assoc, add_mul, mul_add] at *
    rw [hm, hc]
  shift_current n := commute_particleCurrent _ (F.shift_current n)

variable {M : Type u} [AddCommGroup M] [Module K M]

omit [Algebra ℚ K] in
/-- The derivative depends polynomially on the exponent. -/
theorem deriv_poly : PolynomialFamily (fun t : K => (derivX t : Module.End K (HahnSeries ℤ M))) := by
  have e : (fun t : K => (derivX t : Module.End K (HahnSeries ℤ M))) =
      (fun t : K => derivX 0 + t^1 • mulX (-1)) := by
    funext t
    apply laurent_hom_ext
    intro f i
    simp only [coeff_derivX, LinearMap.add_apply, LinearMap.smul_apply, HahnSeries.coeff_add,
      HahnSeries.coeff_smul, coeff_mulX, pow_one, sub_neg_eq_add, add_zero, add_smul]
  rw [e]
  exact (PolynomialFamily.const _).add (PolynomialFamily.monomial _ _)

omit [Algebra ℚ K] in
/-- The derivative is compatible with translation of the exponent. -/
theorem deriv_shift (t : K) :
    (derivX t * mulX 1 : Module.End K (HahnSeries ℤ M)) = mulX 1 * derivX (t+1) := by
  apply laurent_hom_ext
  intro f i
  simp only [mul_apply_eq_comp, coeff_derivX, coeff_mulX, add_sub_cancel_right,
    sub_add_cancel, Int.cast_sub, Int.cast_one, sub_add_cancel, add_comm t, add_assoc]

/-- Vary the exponent of the last variable. -/
def vary (P : PointSpace s p) (ℓ : LineKind s p) : Exponent s p where
  carrier := HahnSeries ℤ P.carrier
  energy t := particleEnergy ℓ.ε (p * ℓ.ε') t P.energy P.current
  current := particleCurrent ℓ.ε' P.current
  action t := P.action.particle ℓ.inv ℓ.root t
  poly := by
    have hd := deriv_poly (K := K) (M := P.carrier)
    have h0 := PolynomialFamily.const (K := K) (mapCoeff P.energy)
    have hs := PolynomialFamily.const (K := K) ((2 * (p * ℓ.ε')) • seriesOp (creation P.current 1))
    exact (h0.add ((hd.mul hd).smul ℓ.ε)).add hs
  shift := mulX 1
  inj := by
    intro f g e
    apply HahnSeries.ext
    funext i
    simpa only [coeff_mulX, add_sub_cancel_right] using
      congrArg (fun h : HahnSeries ℤ P.carrier => h.coeff (i+1)) e
  shift_energy t := by
    have hD := deriv_shift (M := P.carrier) t
    have hE : mapCoeff P.energy * mulX 1 = mulX 1 * mapCoeff P.energy :=
      LinearMap.ext (mapCoeff_mulX P.energy 1)
    have hS : seriesOp (creation P.current 1) * mulX 1 = mulX 1 * seriesOp (creation P.current 1) :=
      LinearMap.ext (seriesOp_mulX _ 1)
    simp only [particleEnergy, addE, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hE, hS]
    rw [mul_assoc, hD, ← mul_assoc, hD, mul_assoc]
  shift_current n := by
    refine (show Commute (mulX 1) (mapCoeff (P.current n)) from rfl).add_right ?_
    refine Commute.smul_right ?_ _
    rw [Commute, SemiconjBy, mulX_mul, mulX_mul, add_comm]

end Exponent

end W1Infinity.Degenerate
