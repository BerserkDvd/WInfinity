module

public import W1Infinity.Foundation.Morphisms
public import W1Infinity.Foundation.Conformal
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Virasoro element of a commutant
-/

@[expose] public section

noncomputable section

open scoped TensorProduct BigOperators
open W1Infinity.Algebra

namespace W1Infinity.VOA.CosetInvariants

variable {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜]

/-- Image of a `VertexAlgHom` as a `VertexSubalgebra`. -/
def VertexAlgHom.rangeSubva {U V : Type*}
    [AddCommGroup U] [Module 𝕜 U] [VertexSuperAlgebra 𝕜 U]
    [AddCommGroup V] [Module 𝕜 V] [VertexSuperAlgebra 𝕜 V]
    (f : VertexAlgHom 𝕜 U V) : VertexSubalgebra 𝕜 V where
  carrier := LinearMap.range f.toLinearMap
  proj_mem' := by
    rintro p _ ⟨u, rfl⟩
    exact ⟨VertexSuperAlgebra.proj (𝕜 := 𝕜) p u, f.map_proj p u⟩
  vac_mem' := ⟨VertexSuperAlgebra.vac (𝕜 := 𝕜), f.map_vac⟩
  T_mem' := by
    rintro _ ⟨u, rfl⟩
    exact ⟨VertexSuperAlgebra.T (𝕜 := 𝕜) u, f.map_T u⟩
  prod_mem' := by
    rintro n _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨VertexSuperAlgebra.prod (𝕜 := 𝕜) n u v, f.map_prod n u v⟩

section GeneralGKO

variable {U V : Type*}
  [AddCommGroup U] [Module 𝕜 U] [VertexSuperAlgebra 𝕜 U]
  [AddCommGroup V] [Module 𝕜 V] [VertexSuperAlgebra 𝕜 V]

/-- **The coset construction of Goddard, Kent and Olive (`gkoCosetVirasoro`)**:
if `f : U → V` is a vertex algebra homomorphism, `virV` and `virU` are conformal vectors on `V`
and `U`, and the difference `ω_coset := virV.omega - f virU.omega` lies in the commutant
$\mathrm{Com}(f(U), V)$, then `ω_coset` is an exact `VirasoroElement` on the commutant subalgebra
with exact central charge `virV.centralCharge - virU.centralCharge`. -/
def gkoCosetVirasoro (f : VertexAlgHom 𝕜 U V)
    (virV : VirasoroElement 𝕜 V) (virU : VirasoroElement 𝕜 U)
    (hmem : virV.omega - f virU.omega ∈ commutantOfSubalgebra 𝕜 (VertexAlgHom.rangeSubva f)) :
    VirasoroElement 𝕜 (commutantOfSubalgebra 𝕜 (VertexAlgHom.rangeSubva f)).carrier :=
  let ωc : V := virV.omega - f virU.omega
  have hfω_even : VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even (f virU.omega) = f virU.omega := by
    rw [← f.map_proj, virU.omega_even]
  have hωc_even : VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even ωc = ωc := by
    simp only [ωc, map_sub, virV.omega_even, hfω_even]
  have hfω_prod_ωc : ∀ n : ℕ, VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) (f virU.omega) ωc = 0 :=
    fun n => hmem (f virU.omega) ⟨virU.omega, rfl⟩ n
  have hωc_prod_fω : ∀ n : ℕ, VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) ωc (f virU.omega) = 0 := by
    intro n
    have hsk := VertexSuperAlgebra.skew_symmetry (𝕜 := 𝕜) (n : ℤ) hωc_even hfω_even
    rw [Parity.koszulSign_even_left, one_smul] at hsk
    rw [hsk]
    apply finiteSum_eq_zero
    intro j
    rw [show (n : ℤ) + (j : ℤ) = ((n + j : ℕ) : ℤ) by omega, hfω_prod_ωc (n + j),
      Function.iterate_fixed (map_zero _), smul_zero]
  have hωc_self : ∀ n : ℕ,
      VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) ωc ωc =
        VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) virV.omega virV.omega -
          f (VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) virU.omega virU.omega) := by
    intro n
    have h1 : VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) ωc ωc =
        VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) virV.omega ωc := by
      change VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) (virV.omega - f virU.omega) ωc = _
      rw [map_sub (VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ)), LinearMap.sub_apply,
        hfω_prod_ωc n, sub_zero]
    have h2 : VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) virV.omega (f virU.omega) =
        f (VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) virU.omega virU.omega) := by
      have hsplit : virV.omega = ωc + f virU.omega := by simp [ωc]
      conv_lhs => rw [hsplit]
      rw [map_add (VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ)), LinearMap.add_apply,
        hωc_prod_fω n, zero_add, ← f.map_prod]
    rw [h1]
    change VertexSuperAlgebra.prod (𝕜 := 𝕜) (n : ℤ) virV.omega (virV.omega - f virU.omega) = _
    rw [map_sub, h2]
  { omega := ⟨ωc, hmem⟩
    centralCharge := virV.centralCharge - virU.centralCharge
    omega_even := Subtype.ext hωc_even
    L_neg_one_eq_T := fun a => by
      apply Subtype.ext
      change VertexSuperAlgebra.prod (𝕜 := 𝕜) 0 (virV.omega - f virU.omega) a.val =
        VertexSuperAlgebra.T (𝕜 := 𝕜) a.val
      have ha0 := a.property (f virU.omega) ⟨virU.omega, rfl⟩ 0
      rw [Nat.cast_zero] at ha0
      rw [map_sub (VertexSuperAlgebra.prod (𝕜 := 𝕜) 0), LinearMap.sub_apply,
        virV.L_neg_one_eq_T, ha0, sub_zero]
    omega_zero := by
      apply Subtype.ext
      change VertexSuperAlgebra.prod (𝕜 := 𝕜) 0 ωc ωc = VertexSuperAlgebra.T (𝕜 := 𝕜) ωc
      have h0 := hωc_self 0
      rw [Nat.cast_zero] at h0
      rw [h0, virV.omega_zero, virU.omega_zero, f.map_T, map_sub]
    omega_one := by
      apply Subtype.ext
      change VertexSuperAlgebra.prod (𝕜 := 𝕜) 1 ωc ωc = (2 : 𝕜) • ωc
      have h1 := hωc_self 1
      rw [Nat.cast_one] at h1
      rw [h1, virV.omega_one, virU.omega_one, map_smul, ← smul_sub]
    omega_two := by
      apply Subtype.ext
      change VertexSuperAlgebra.prod (𝕜 := 𝕜) 2 ωc ωc = 0
      have h2 := hωc_self 2
      rw [Nat.cast_ofNat] at h2
      rw [h2, virV.omega_two, virU.omega_two, map_zero, sub_self]
    omega_three := by
      apply Subtype.ext
      change VertexSuperAlgebra.prod (𝕜 := 𝕜) 3 ωc ωc =
        (algebraMap ℚ 𝕜 (1 / 2 : ℚ) * (virV.centralCharge - virU.centralCharge)) •
          VertexSuperAlgebra.vac (𝕜 := 𝕜)
      have h3 := hωc_self 3
      rw [Nat.cast_ofNat] at h3
      rw [h3, virV.omega_three, virU.omega_three, map_smul, f.map_vac, ← sub_smul]
      congr 1; ring
    omega_ge_four := fun n hn => by
      apply Subtype.ext
      let m : ℕ := Int.toNat n
      have hnm : n = (m : ℤ) := by omega
      change VertexSuperAlgebra.prod (𝕜 := 𝕜) n ωc ωc = 0
      rw [hnm, hωc_self m, virV.omega_ge_four (m : ℤ) (by omega),
        virU.omega_ge_four (m : ℤ) (by omega), map_zero, sub_self] }

end GeneralGKO

end W1Infinity.VOA.CosetInvariants
