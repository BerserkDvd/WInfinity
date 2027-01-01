module

public import VertexAlgebraTools.Algebra.LocallyFiniteSums
public import W1Infinity.Yangian.Relations

/-!
# The affine Yangian on a module

The presentation and the seed are in `W1Infinity.Yangian.Relations`. Here we describe operators on a module.

* `CurrentModes`: the commutators of the modes of the fields `J`, `T`, `V` of spins one, two, three;
* `hamiltonian`: the operator `t = (V₀ + σ₃ ∑ m J₋ₘJₘ - σ₃ψ L₀ + (σ₃/6) J₀²)/2`;
* `MiuraModes`: the commutators of `t` and `J₁` with the modes of the Miura fields `t_s`. What they say about the matrix
  elements of the Miura operator is collected in `LaxData` (`W1Infinity.Yangian.VertexModules.Lax`).

Here `a = -ε₃`, `b = ε₁ε₂`, `lam = λ₃ = -ε₁ε₂ψ`, so that `σ₃ = -ab` and `σ₃ψ = a·lam`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian

open VertexAlgebraTools
open Finset (range)

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Modes of the fields of spins one, two and three -/

section Modes

variable {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]

/-- The commutators of the conformal modes `J_n`, `L_n`, `V_n` of the fields `J`, `T`, `V` of `W_{1+∞}` on a module, as
far as they are used for the affine Yangian. The formula for `[L_m, L_n]` is required only for `m³ = m`, that is for
`m = -1, 0, 1`, where the central term `(c/12)(m³ - m)` vanishes. The commutator `[V_m, V_n]` is not needed. -/
structure CurrentModes (σ₂ σ₃ ψ : R) (J L V : ℤ → Module.End R M) : Prop where
  smooth : Smooth J
  JJ : ∀ m n : ℤ, ⁅J m, J n⁆ = if m + n = 0 then ((m : R) * ψ) • (1 : Module.End R M) else 0
  LJ : ∀ m n : ℤ, ⁅L m, J n⁆ = (-(n : R)) • J (m + n)
  LL : ∀ m n : ℤ, m ^ 3 = m → ⁅L m, L n⁆ = ((m : R) - n) • L (m + n)
  JV : ∀ m n : ℤ, ⁅J m, V n⁆ = (2 * (m : R)) • L (m + n)
  LV : ∀ m n : ℤ, ⁅L m, V n⁆ = (2 * (m : R) - n) • V (m + n) -
    (ratInv R 6 * ((m : R) ^ 3 - m) * (σ₂ + σ₃ ^ 2 * ψ ^ 2)) • J (m + n)

/-- `∑_{m ≥ 1} m J₋ₘ Jₘ`. -/
def bilocal (J : ℤ → Module.End R M) (h : Smooth J) : Module.End R M :=
  locSum (fun m : ℕ => ((m : R) + 1) • (J (-((m : ℤ) + 1)) * J (m + 1)))
    (h.isLocallyFinite_comp (fun m => (m : R) + 1) fun m => J (-((m : ℤ) + 1)))

/-- The operator `t = (V₀ + σ₃ ∑_{m ≥ 1} m J₋ₘJₘ - σ₃ψ L₀ + (σ₃/6) J₀²)/2`. The generator `ψ₃` is `6t + 2σ₃ψ L₀`. -/
def hamiltonian (σ₃ ψ : R) (J L V : ℤ → Module.End R M) (h : Smooth J) : Module.End R M :=
  ratHalf R • (V 0 + σ₃ • bilocal J h - (σ₃ * ψ) • L 0 + (ratInv R 6 * σ₃) • (J 0 * J 0))

end Modes

/-! ### Modes of the Miura fields -/

section Miura

variable {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]

/-- The commutators of the operator `t` and of `J₁` with the conformal modes `U s n = (t_s)ₙ` of the Miura fields `t_s`.
In the formulas `λ = lam`, and `[y]ₖ = y(y-1)⋯(y-k+1)` is the falling factorial. -/
structure MiuraModes (a b lam : R) (J : ℤ → Module.End R M) (t : Module.End R M) (U : ℕ → ℤ → Module.End R M) :
    Prop where
  smooth : Smooth J
  smooth_U : ∀ s, Smooth (U s)
  /-- `(t₀)ₙ = δ_{n,0}`, because `t₀ = 1`. -/
  zero : ∀ n : ℤ, U 0 n = if n = 0 then 1 else 0
  /-- `[J₁, (t_{s+1})ₙ] = -(λ-s) (t_s)ₙ₊₁`. -/
  lie_J_one : ∀ (s : ℕ) (n : ℤ), ⁅J 1, U (s + 1) n⁆ = (-(lam - s)) • U s (n + 1)
  /-- `[t, (t_s)ₙ] = -n (t_{s+1})ₙ + a n(s+(n-1)/2) (t_s)ₙ
  - b ∑_{m ≥ 1} m (J₋ₘ(t_s)ₙ₊ₘ - ∑_{k=0}^{s} C(-m,k) aᵏ [λ-s+k]ₖ (t_{s-k})ₙ₋ₘ Jₘ)`. -/
  lie_t : ∀ (s : ℕ) (n : ℤ) (v : M), ⁅t, U s n⁆ v =
    (-(n : R)) • U (s + 1) n v + (a * (n * (s + ratHalf R * (n - 1)))) • U s n v -
      b • finiteSum fun m : ℕ => ((m : R) + 1) • (J (-((m : ℤ) + 1)) (U s (n + (m + 1)) v) -
        ∑ k ∈ range (s + 1), (genChoose (-((m : R) + 1)) k * a ^ k * descPoch (lam - s + k) k) •
          U (s - k) (n - (m + 1)) (J (m + 1) v))

end Miura

end W1Infinity.Yangian
