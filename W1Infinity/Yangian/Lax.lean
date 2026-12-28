module

public import W1Infinity.Yangian.Basic
public import W1Infinity.Yangian.Substitution
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.LinearAlgebra.Finsupp.LSum

import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing

/-!
# Conserved quantities from the Lax equation

Let `a`, `b`, `λ` be scalars; in the application `a = -ε₃`, `b = ε₁ε₂`, `λ = -ε₁ε₂ψ`. Let `ρ k i j` be the coefficients
of `xᵏ`, `x = 1/u`, in the matrix elements of the Miura operator, `i, j ≥ 0`.
`LaxData` collects three properties: the Lax equation for their commutators with `t`, the relation between the matrix
elements in neighbouring rows and columns, and the commutators with `J₁`.

**Theorem** (`LaxData.conserved`). These imply `b [t, ψ_n] = 0` for all `n`, where `ψ_n = [ad(t)ⁿ J₋₁, -J₁]`.

The proof. The operators `ρᵏ(v wʲ) = ∑ᵢ (ρ k i j v) wⁱ` act on `M[w] = ℕ →₀ M` (`LaxData.op`). Their generating series
`ℛ = ∑ₖ ρᵏ xᵏ` starts with `1`, so it has an inverse `Q`. For one boson see Nazarov and Sklyanin, arXiv:1309.6464, §6.

1. The Lax equation reads `x[t, ℛ] = ℛP₊ - P₋ℛ`, hence `x[t, Q] = QP₋ - P₊Q`, where `P₊` does not lower the degree in
   `w` and `P₋` does not raise it. So the matrix elements `Q₀₀`, `Q₀₁` between the degrees `0` and `1` satisfy

       [t, Q₀₀] = 0,        x[t, Q₀₁] = (1 - aλx)Q₀₁ + bxQ₀₀J₋₁,

   and the series `ê = Q₀₀⁻¹Q₀₁` satisfies `x[t, ê] = (1 - aλx)ê + bxJ₋₁`.
2. For a series `f(x)` write `f'(x) = f(x/(1 - ax))` and `δf = (f' - f)/a` (`shiftSubst`, `shiftDeriv`). The other two
   properties say

       ℛ_{i+1,j+1} = (1 - aλx) ℛ_{ij}',        [J₁, ℛ_{i,j+1}] = δℛ_{ij} - λx ℛ_{ij}'.

   The second equation has no common factor `a`. Together they give the commutator of `ê` with `J₁` in terms of `Q₀₀`:

       (1 - aλx) Q₀₀ [J₁, ê] = δ(Q₀₀) + λx Q₀₀

   (`LaxData.lie_J_one_raising`). Since `t` commutes with the coefficients of `Q₀₀`, it commutes with `[J₁, ê]`.
3. By step 1 the coefficients of `ê` span a space that is closed under `ad(t)` and contains `bJ₋₁`, so it contains all
   `b ad(t)ⁿ J₋₁`. With step 2, `b ψ_n` commutes with `t`.

The following is not needed and not proved here: `ê = -b ∑ₙ yⁿ⁺¹ ad(t)ⁿJ₋₁` with `y = x/(1 - aλx)`, and the generating
function of the `ψ_n` is a ratio of two values of the conserved series,
`1 + σ₃ ∑ₙ ψ_n yⁿ⁺¹ = Q₀₀(x/(1 - ax)) / ((1 - aλx) Q₀₀(x))` with `σ₃ = -ab`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian

open W1Infinity.VOA

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Lax

/-! ### Inverses in an associative algebra -/

section Inverse

variable {B : Type*} [Ring B]

/-- The commutator with an inverse. -/
theorem commutator_inverse {T L Q : B} (h₁ : L * Q = 1) (h₂ : Q * L = 1) :
    T * Q - Q * T = -(Q * (T * L - L * T) * Q) := by
  have e : Q * (T * L - L * T) * Q = Q * T * (L * Q) - Q * L * (T * Q) := by noncomm_ring
  rw [e, h₁, h₂, mul_one, one_mul, neg_sub]

/-- The equation `x[T, L] = LP - P'L` gives `x[T, Q] = QP' - PQ` for the inverse `Q` of `L`. -/
theorem lax_inverse {x T L Q P P' : B} (hx : ∀ y, x * y = y * x) (h₁ : L * Q = 1) (h₂ : Q * L = 1)
    (h : x * (T * L - L * T) = L * P - P' * L) : x * (T * Q - Q * T) = Q * P' - P * Q := by
  have e₁ : x * (T * Q - Q * T) = -(Q * (x * (T * L - L * T)) * Q) := by
    rw [commutator_inverse h₁ h₂, mul_neg, ← mul_assoc, ← mul_assoc, hx Q, mul_assoc Q x]
  have e₂ : Q * (L * P - P' * L) * Q = Q * L * (P * Q) - Q * P' * (L * Q) := by noncomm_ring
  rw [e₁, h, e₂, h₁, h₂, mul_one, one_mul, neg_sub]

/-- If `T` commutes with a unit `u` and with `ue`, then it commutes with `e`. -/
theorem commute_of_mul_left {T u e : B} (hu : IsUnit u) (h : Commute T u) (h' : Commute T (u * e)) : Commute T e := by
  obtain ⟨u, rfl⟩ := hu
  simpa only [Units.inv_mul_cancel_left] using h.units_inv_right.mul_right h'

end Inverse

/-! ### The equation for `ê`

Here `x` and `u` are central, `i` is the inverse of `q₀₀`, and `ê = i q₀₁`. -/

section Raising

variable {B : Type*} [Ring B] {x u T m q₀₀ q₀₁ i : B}

/-- The equation for `ê = q₀₀⁻¹q₀₁`. -/
theorem raising_lax (hx : ∀ y, x * y = y * x) (hu : ∀ y, u * y = y * u) (h₁ : q₀₀ * i = 1) (h₂ : i * q₀₀ = 1)
    (h00 : Commute T q₀₀) (h01 : x * (T * q₀₁ - q₀₁ * T) = u * q₀₁ + x * (q₀₀ * m)) :
    x * (T * (i * q₀₁) - i * q₀₁ * T) = u * (i * q₀₁) + x * m := by
  have hi : T * i = i * T :=
    commute_of_mul_left ⟨⟨q₀₀, i, h₁, h₂⟩, rfl⟩ h00 (h₁ ▸ Commute.one_right T)
  have e : T * (i * q₀₁) - i * q₀₁ * T = i * (T * q₀₁ - q₀₁ * T) := by
    rw [← mul_assoc, hi]; noncomm_ring
  rw [e, ← mul_assoc, hx i, mul_assoc, h01, mul_add, ← mul_assoc, ← hu i, mul_assoc, ← mul_assoc i x, ← hx i,
    mul_assoc x, ← mul_assoc i q₀₀, h₂, one_mul]

end Raising

/-! ### The commutator with the current, in a ring -/

/-- The identity behind `lie_J_one_raising`, in a ring. Here `Q`, `Q'` are the inverses of `L`, `L'`, and `e` stands for
`ê`. The elements `V` and `W` lower and raise the degree, and `E` is the projection to the degree `0`. -/
theorem current_ring_identity {B : Type*} [Ring B] {L Q L' Q' dL dQ W V E e j u l : B} (hu : ∀ y, u * y = y * u)
    (hl : ∀ y, l * y = y * l) (h₁ : L * Q = 1) (h₂ : Q * L = 1) (h₁' : L' * Q' = 1) (h₂' : Q' * L' = 1)
    (hd : Q * dL * Q' = -dQ) (hVW : V * W = 1) (hWV : W * V = 1 - E) (hVE : V * E = 0) (hVe : V * e = e * V)
    (hjE : j * E = E * j) (hjW : j * W = W * j) (hE : E * (Q * W - Q * e) * E = 0) (hs : V * L * W = u * L')
    (hc : (j * L - L * j) * W = dL - l * L') :
    u * (E * Q * (j * e - e * j) * E) = E * dQ * E + l * (E * Q * E) := by
  -- the column `ζ`
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = Q * W - Q * e := ⟨_, rfl⟩
  rw [← hZ] at hE
  have hLZ : L * Z = W - e := by rw [hZ, mul_sub, ← mul_assoc, ← mul_assoc, h₁, one_mul, one_mul]
  have hW : Z * E = W * (V * (Z * E)) := by
    rw [← mul_assoc, hWV, sub_mul, one_mul, ← mul_assoc E, hE, sub_zero]
  have h3 : V * L * (Z * E) = E := by
    rw [mul_assoc, ← mul_assoc L, hLZ, sub_mul, mul_sub, ← mul_assoc, hVW, one_mul, ← mul_assoc, hVe, mul_assoc, hVE,
      mul_zero, sub_zero]
  have h4 : u * (V * (Z * E)) = Q' * E := by
    have h5 : u * (L' * (V * (Z * E))) = E := by rw [← mul_assoc, ← hs, mul_assoc (V * L), ← hW, h3]
    have h6 := congrArg (Q' * ·) h5
    rwa [← mul_assoc, ← hu, mul_assoc, ← mul_assoc Q', h₂', one_mul] at h6
  -- the commutator of `ζ` with `j`
  have h7 : j * Z - Z * j = -(Q * ((j * L - L * j) * Z)) - Q * (j * e - e * j) := by
    have h8 : L * (j * Z - Z * j) = -((j * L - L * j) * Z) - (j * e - e * j) := by
      have : L * (j * Z - Z * j) = -((j * L - L * j) * Z) + (j * (L * Z) - (L * Z) * j) := by noncomm_ring
      rw [this, hLZ, mul_sub, sub_mul, hjW]
      noncomm_ring
    have h9 := congrArg (Q * ·) h8
    rwa [← mul_assoc, h₂, one_mul, mul_sub, mul_neg] at h9
  have h10 : E * (j * Z - Z * j) * E = 0 := by
    have h : E * (j * Z - Z * j) * E = E * j * Z * E - E * Z * (j * E) := by noncomm_ring
    have h' : E * j * Z * E = 0 := by rw [← hjE, mul_assoc j, mul_assoc j, hE, mul_zero]
    rw [h, h', hjE, ← mul_assoc, hE, zero_mul, sub_zero]
  have h11 : E * Q * (j * e - e * j) * E = -(E * Q * (dL - l * L') * (V * (Z * E))) := by
    rw [h7] at h10
    have : E * (-(Q * ((j * L - L * j) * Z)) - Q * (j * e - e * j)) * E =
        -(E * Q * (j * L - L * j) * (Z * E)) - E * Q * (j * e - e * j) * E := by noncomm_ring
    rw [this, hW, ← mul_assoc _ W, mul_assoc (E * Q), hc] at h10
    exact (sub_eq_zero.mp h10).symm
  have h12 : u * (E * Q * (dL - l * L') * (V * (Z * E))) = E * Q * (dL - l * L') * (Q' * E) := by
    rw [← mul_assoc, hu, mul_assoc _ u, h4]
  have h13 : E * Q * (dL - l * L') * (Q' * E) = E * (Q * dL * Q') * E - l * (E * Q * (L' * Q') * E) := by
    have : E * Q * (dL - l * L') * (Q' * E) = E * (Q * dL * Q') * E - E * Q * (l * (L' * Q')) * E := by noncomm_ring
    rw [this, hl, ← mul_assoc (E * Q), mul_assoc _ l, hl E, ← mul_assoc _ E, ← hl]
  rw [h11, mul_neg, h12, h13, hd, h₁', mul_one]
  noncomm_ring

/-! ### Operators on `M[w]` given by matrices -/

section Matrix

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The coefficients of `s ∈ M[w]` vanish in large degrees. -/
theorem eventually_zero (s : ℕ →₀ M) : ∃ N, ∀ l, N ≤ l → s l = 0 := by
  obtain ⟨N, hN⟩ := s.support.exists_nat_subset_range
  exact ⟨N, fun l hl => Finsupp.notMem_support_iff.mp fun h => absurd (Finset.mem_range.mp (hN h)) (by omega)⟩

/-- A linear map on `M[w]` is determined by its values on the monomials `v wˡ`. -/
theorem map_eq_finiteSum {M' : Type*} [AddCommMonoid M'] [Module R M'] (F : (ℕ →₀ M) →ₗ[R] M') (s : ℕ →₀ M) :
    F s = finiteSum fun l => F (Finsupp.single l (s l)) := by
  obtain ⟨N, hN⟩ := eventually_zero s
  rw [finiteSum_eq_sum_range fun l hl => by rw [hN l hl, Finsupp.single_zero, map_zero], ← map_sum]
  congr 1
  ext i
  rw [Finset.sum_apply']
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with hi
  · rfl
  · exact hN i (by simpa using hi)

/-- The columns of a matrix of operators are locally finite. -/
def ColFin (B : ℕ → ℕ → Module.End R M) : Prop := ∀ (j : ℕ) (v : M), ∃ N, ∀ i, N ≤ i → B i j v = 0

/-- The operator `v wʲ ↦ ∑ᵢ (B i j v) wⁱ` on `M[w] = ℕ →₀ M` with the matrix elements `B i j`. -/
def matrixOp (B : ℕ → ℕ → Module.End R M) (h : ColFin B) : Module.End R (ℕ →₀ M) :=
  Finsupp.lsum ℕ fun j =>
    { toFun := fun v => Finsupp.ofSupportFinite (fun i => B i j v) (by
        obtain ⟨N, hN⟩ := h j v
        refine (Set.finite_lt_nat N).subset fun i hi => ?_
        by_contra hc
        exact hi (hN i (not_lt.mp hc)))
      map_add' := fun v w => Finsupp.ext fun i => map_add (B i j) v w
      map_smul' := fun c v => Finsupp.ext fun i => map_smul (B i j) c v }

/-- The matrix elements of `matrixOp B`. -/
theorem matrixOp_single (B : ℕ → ℕ → Module.End R M) (h : ColFin B) (i j : ℕ) (v : M) :
    matrixOp B h (Finsupp.single j v) i = B i j v := by
  rw [matrixOp, Finsupp.lsum_single]
  rfl

/-- The components of `matrixOp B s` are `∑ₗ B i l (s l)`. -/
theorem matrixOp_apply (B : ℕ → ℕ → Module.End R M) (h : ColFin B) (s : ℕ →₀ M) (i : ℕ) :
    matrixOp B h s i = finiteSum fun l => B i l (s l) := by
  have e := map_eq_finiteSum (Finsupp.lapply (R := R) i ∘ₗ matrixOp B h) s
  simp only [LinearMap.comp_apply, Finsupp.lapply_apply, matrixOp_single] at e
  exact e

end Matrix

/-! ### The operators in the Lax equation

In the notation of the introduction `P₊ = degreeOp + x upOp` and `P₋ = degreeOp + x downOp`. -/

section Operators

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

variable (R M) in
/-- The operator `v wʲ ↦ j v wʲ`. -/
def degreeOp : Module.End R (ℕ →₀ M) := Finsupp.lsum ℕ fun j => (j : R) • Finsupp.lsingle j

/-- The action on a monomial. -/
theorem degreeOp_single (j : ℕ) (v : M) : degreeOp R M (Finsupp.single j v) = (j : R) • Finsupp.single j v :=
  Finsupp.lsum_single _ _ _ _

/-- The components of `degreeOp s`. -/
theorem degreeOp_apply (s : ℕ →₀ M) (i : ℕ) : degreeOp R M s i = (i : R) • s i := by
  refine LinearMap.congr_fun (f := Finsupp.lapply i ∘ₗ degreeOp R M) (g := (i : R) • Finsupp.lapply i)
    (Finsupp.lhom_ext fun j v => ?_) s
  rw [LinearMap.comp_apply, degreeOp_single, map_smul, LinearMap.smul_apply]
  by_cases h : i = j
  · rw [h]
  · rw [Finsupp.lapply_apply, Finsupp.single_eq_of_ne h, smul_zero, smul_zero]

variable (R M) in
/-- The operator `v wʲ ↦ v wʲ⁻¹`, which annihilates the degree `0`. -/
def lowerOp : Module.End R (ℕ →₀ M) := Finsupp.lcomapDomain Nat.succ Nat.succ_injective

/-- The components of `lowerOp s`. -/
theorem lowerOp_apply (s : ℕ →₀ M) (i : ℕ) : lowerOp R M s i = s (i + 1) := rfl

/-- The action on the monomials of degree zero. -/
theorem lowerOp_single_zero (v : M) : lowerOp R M (Finsupp.single 0 v) = 0 := by
  ext i
  rw [lowerOp_apply, Finsupp.single_eq_of_ne (Nat.succ_ne_zero i), Finsupp.zero_apply]

/-- The action on the monomials of positive degree. -/
theorem lowerOp_single_succ (j : ℕ) (v : M) : lowerOp R M (Finsupp.single (j + 1) v) = Finsupp.single j v := by
  ext i
  rw [lowerOp_apply, Finsupp.single_apply, Finsupp.single_apply]
  simp only [Nat.add_right_cancel_iff]

/-- The matrix of `upOp`. -/
def upMatrix (c : ℕ → R) (b : R) (J : ℤ → Module.End R M) (i j : ℕ) : Module.End R M :=
  if i = j then (-c j) • 1 else if j < i then (b * ((i : R) - j)) • J ((i : ℤ) - j) else 0

/-- The columns of `upMatrix` are locally finite, because `J` is smooth. -/
theorem colFin_upMatrix (c : ℕ → R) (b : R) {J : ℤ → Module.End R M} (hJ : Smooth J) : ColFin (upMatrix c b J) :=
  fun j v => by
    obtain ⟨N, hN⟩ := hJ v
    refine ⟨j + N + 1, fun i hi => ?_⟩
    rw [upMatrix, ite_eq_right (by omega), ite_eq_left (by omega), LinearMap.smul_apply, hN _ (by omega), smul_zero]

/-- The operator `v wʲ ↦ -c(j) v wʲ + b ∑_{m ≥ 1} m (Jₘv) wʲ⁺ᵐ`. -/
def upOp (c : ℕ → R) (b : R) {J : ℤ → Module.End R M} (hJ : Smooth J) : Module.End R (ℕ →₀ M) :=
  matrixOp (upMatrix c b J) (colFin_upMatrix c b hJ)

/-- The matrix of `downOp`. -/
def downMatrix (c : ℕ → R) (b : R) (J : ℤ → Module.End R M) (i j : ℕ) : Module.End R M :=
  if i = j then (-c j) • 1 else if i < j then (b * ((j : R) - i)) • J ((i : ℤ) - j) else 0

/-- The columns of `downMatrix` are finite. -/
theorem colFin_downMatrix (c : ℕ → R) (b : R) (J : ℤ → Module.End R M) : ColFin (downMatrix c b J) := fun j v =>
  ⟨j + 1, fun i hi => by
    rw [downMatrix, ite_eq_right (by omega), ite_eq_right (by omega), LinearMap.zero_apply]⟩

/-- The operator `v wʲ ↦ -c(j) v wʲ + b ∑_{1 ≤ m ≤ j} m (J₋ₘv) wʲ⁻ᵐ`. -/
def downOp (c : ℕ → R) (b : R) (J : ℤ → Module.End R M) : Module.End R (ℕ →₀ M) :=
  matrixOp (downMatrix c b J) (colFin_downMatrix c b J)

variable {c : ℕ → R} {b : R} {J : ℤ → Module.End R M}

/-- The component of `upOp s` of degree `0`: the terms with `J` raise the degree. -/
theorem upOp_apply_zero (hJ : Smooth J) (s : ℕ →₀ M) : upOp c b hJ s 0 = (-c 0) • s 0 := by
  rw [upOp, matrixOp_apply, finiteSum_eq_single 0 fun l hl => by
    rw [upMatrix, ite_eq_right (Ne.symm hl), ite_eq_right (by omega), LinearMap.zero_apply], upMatrix, ite_eq_left rfl]
  rfl

/-- The value of a linear map `F` on `upOp (v wʲ)`. -/
theorem map_upOp_single {M' : Type*} [AddCommGroup M'] [Module R M'] (F : (ℕ →₀ M) →ₗ[R] M') (hJ : Smooth J) (j : ℕ)
    (v : M) : F (upOp c b hJ (Finsupp.single j v)) = (-c j) • F (Finsupp.single j v) +
      b • finiteSum fun m : ℕ => ((m : R) + 1) • F (Finsupp.single (j + (m + 1)) (J (m + 1) v)) := by
  obtain ⟨N, hN⟩ := hJ v
  rw [map_eq_finiteSum, finiteSum_split j]
  · congr 1
    · rw [upOp, matrixOp_single, upMatrix, ite_eq_left rfl, LinearMap.smul_apply, one_apply_eq_self,
        ← Finsupp.smul_single, map_smul]
    · rw [← finiteSum_smul b ⟨N, fun m hm => by rw [hN _ (by omega), Finsupp.single_zero, map_zero, smul_zero]⟩]
      refine finiteSum_congr fun m => ?_
      have e₁ : ((j + (m + 1) : ℕ) : ℤ) - j = m + 1 := by push_cast; ring
      have e₂ : ((j + (m + 1) : ℕ) : R) - j = m + 1 := by push_cast; ring
      rw [upOp, matrixOp_single, upMatrix, ite_eq_right (by omega), ite_eq_left (by omega), LinearMap.smul_apply,
        ← Finsupp.smul_single, map_smul, smul_smul, e₁, e₂]
  · intro l hl
    rw [upOp, matrixOp_single, upMatrix, ite_eq_right (by omega), ite_eq_right (by omega), LinearMap.zero_apply,
      Finsupp.single_zero, map_zero]
  · refine ⟨j + N + 1, fun l hl => ?_⟩
    rw [upOp, matrixOp_single, upMatrix, ite_eq_right (by omega), ite_eq_left (by omega), LinearMap.smul_apply,
      hN _ (by omega), smul_zero, Finsupp.single_zero, map_zero]

/-- `downOp` maps `v w⁰` to `-c(0) v w⁰`. -/
theorem downOp_single_zero (v : M) :
    downOp c b J (Finsupp.single 0 v) = Finsupp.single 0 ((-c 0) • v) := by
  ext i
  rw [downOp, matrixOp_single, downMatrix]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [ite_eq_left rfl, Finsupp.single_eq_same]
    rfl
  · rw [ite_eq_right hi.ne', ite_eq_right (by omega), Finsupp.single_eq_of_ne hi.ne', LinearMap.zero_apply]

/-- `downOp` maps `v w` to `-c(1) v w + b J₋₁v`. -/
theorem downOp_single_one (v : M) : downOp c b J (Finsupp.single 1 v) =
    Finsupp.single 1 ((-c 1) • v) + Finsupp.single 0 (b • J (-1) v) := by
  ext i
  rw [downOp, matrixOp_single, Finsupp.add_apply, downMatrix]
  match i with
  | 0 =>
    rw [ite_eq_right zero_ne_one, ite_eq_left one_pos, Finsupp.single_eq_same, Finsupp.single_eq_of_ne zero_ne_one,
      zero_add]
    simp
  | 1 =>
    rw [ite_eq_left rfl, Finsupp.single_eq_same, Finsupp.single_eq_of_ne one_ne_zero, add_zero]
    rfl
  | i + 2 =>
    rw [ite_eq_right (by omega), ite_eq_right (by omega), Finsupp.single_eq_of_ne (by omega),
      Finsupp.single_eq_of_ne (by omega), add_zero, LinearMap.zero_apply]

/-- The components of `downOp s`. -/
theorem downOp_apply (s : ℕ →₀ M) (i : ℕ) : downOp c b J s i =
    (-c i) • s i + b • finiteSum fun m : ℕ => ((m : R) + 1) • J (-((m : ℤ) + 1)) (s (i + (m + 1))) := by
  obtain ⟨N, hN⟩ := eventually_zero s
  rw [downOp, matrixOp_apply, finiteSum_split i]
  · congr 1
    · rw [downMatrix, ite_eq_left rfl, LinearMap.smul_apply, one_apply_eq_self]
    · rw [← finiteSum_smul b ⟨N, fun m hm => by rw [hN _ (by omega), map_zero, smul_zero]⟩]
      refine finiteSum_congr fun m => ?_
      have e₁ : (i : ℤ) - (i + (m + 1) : ℕ) = -((m : ℤ) + 1) := by push_cast; ring
      have e₂ : ((i + (m + 1) : ℕ) : R) - i = m + 1 := by push_cast; ring
      rw [downMatrix, ite_eq_right (by omega), ite_eq_left (by omega), LinearMap.smul_apply, smul_smul, e₁, e₂]
  · intro l hl
    rw [downMatrix, ite_eq_right (by omega), ite_eq_right (by omega), LinearMap.zero_apply]
  · exact ⟨N, fun l hl => by rw [hN l hl, map_zero]⟩

/-! #### Raising, projection and operators on the coefficients -/

variable (R M) in
/-- The operator `v wʲ ↦ v wʲ⁺¹`. -/
def raiseOp : Module.End R (ℕ →₀ M) := Finsupp.lmapDomain M R Nat.succ

variable (R M) in
/-- The projection to the degree `0`. -/
def zeroOp : Module.End R (ℕ →₀ M) := Finsupp.lsingle 0 ∘ₗ Finsupp.lapply 0

/-- The action on a monomial. -/
theorem raiseOp_single (j : ℕ) (v : M) : raiseOp R M (Finsupp.single j v) = Finsupp.single (j + 1) v :=
  Finsupp.mapDomain_single

/-- The projection takes the constant term. -/
theorem zeroOp_apply (s : ℕ →₀ M) : zeroOp R M s = Finsupp.single 0 (s 0) := rfl

/-- Raising and then lowering is the identity. -/
theorem lower_mul_raise : lowerOp R M * raiseOp R M = 1 := by
  refine Finsupp.lhom_ext fun j v => ?_
  rw [mul_apply_eq_comp, raiseOp_single, lowerOp_single_succ, one_apply_eq_self]

/-- Lowering and then raising removes the constant term. -/
theorem raise_mul_lower : raiseOp R M * lowerOp R M = 1 - zeroOp R M := by
  refine Finsupp.lhom_ext fun j v => ?_
  rw [mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, zeroOp_apply]
  cases j with
  | zero => rw [lowerOp_single_zero, map_zero, Finsupp.single_eq_same, sub_self]
  | succ j => rw [lowerOp_single_succ, raiseOp_single, Finsupp.single_eq_of_ne (Nat.succ_ne_zero j).symm,
      Finsupp.single_zero, sub_zero]

/-- Lowering annihilates the constant term. -/
theorem lower_mul_zero : lowerOp R M * zeroOp R M = 0 := by
  ext s i
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mul_apply_eq_comp, zeroOp_apply, lowerOp_single_zero]
  rfl

variable (R M) in
/-- The operator on `M[w]` with the coefficients `v wʲ ↦ (t v) wʲ`. -/
def diagHom : Module.End R M →+* Module.End R (ℕ →₀ M) where
  toFun t := Finsupp.mapRange.linearMap t
  map_one' := Finsupp.lhom_ext fun j v => by simp
  map_mul' t t' := Finsupp.lhom_ext fun j v => by simp
  map_zero' := Finsupp.lhom_ext fun j v => by simp
  map_add' t t' := Finsupp.lhom_ext fun j v => by simp

/-- The action on the coefficients. -/
theorem diagHom_apply (t : Module.End R M) (s : ℕ →₀ M) (i : ℕ) : diagHom R M t s i = t (s i) := rfl

/-- The action on a monomial. -/
theorem diag_single (t : Module.End R M) (j : ℕ) (v : M) :
    diagHom R M t (Finsupp.single j v) = Finsupp.single j (t v) := Finsupp.mapRange_single (hf := map_zero t)

/-- Operators on the coefficients commute with the lowering. -/
theorem lower_mul_diag (t : Module.End R M) : lowerOp R M * diagHom R M t = diagHom R M t * lowerOp R M := by
  refine Finsupp.lhom_ext fun j v => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, diag_single]
  cases j with
  | zero => rw [lowerOp_single_zero, lowerOp_single_zero, map_zero]
  | succ j => rw [lowerOp_single_succ, lowerOp_single_succ, diag_single]

/-- Operators on the coefficients commute with the raising. -/
theorem diag_mul_raise (t : Module.End R M) : diagHom R M t * raiseOp R M = raiseOp R M * diagHom R M t :=
  Finsupp.lhom_ext fun j v => by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, diag_single, raiseOp_single, raiseOp_single, diag_single]

/-- Operators on the coefficients commute with the projection. -/
theorem diag_mul_zero (t : Module.End R M) : diagHom R M t * zeroOp R M = zeroOp R M * diagHom R M t :=
  Finsupp.lhom_ext fun j v => by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, diag_single, zeroOp_apply, zeroOp_apply, diag_single]
    by_cases hj : j = 0
    · subst hj; rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne (Ne.symm hj), Finsupp.single_eq_of_ne (Ne.symm hj), map_zero]

end Operators

/-! ### Matrix elements of power series of operators on `M[w]` -/

section Series

open PowerSeries (C X coeff)

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The matrix element from `M wʲ` to `M wⁱ` of a power series of operators on `M[w]`. -/
def element (i j : ℕ) : PowerSeries (Module.End R (ℕ →₀ M)) →ₗ[R] PowerSeries (Module.End R M) where
  toFun B := PowerSeries.mk fun k => Finsupp.lapply i ∘ₗ coeff k B ∘ₗ Finsupp.lsingle j
  map_add' B D := by
    ext k v
    simp only [map_add, PowerSeries.coeff_mk, LinearMap.comp_apply, LinearMap.add_apply]
  map_smul' c B := by
    ext k v
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_smul, LinearMap.comp_apply, LinearMap.smul_apply, map_smul,
      RingHom.id_apply]

/-- The coefficients of a matrix element. -/
theorem coeff_element (i j k : ℕ) (B : PowerSeries (Module.End R (ℕ →₀ M))) (v : M) :
    coeff k (element i j B) v = coeff k B (Finsupp.single j v) i := by
  rw [element]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk, LinearMap.comp_apply, Finsupp.lsingle_apply,
    Finsupp.lapply_apply]

variable (i j : ℕ) (B : PowerSeries (Module.End R (ℕ →₀ M)))

/-- Matrix elements of the multiple by `x`. -/
theorem element_X_mul : element i j (X * B) = X * element i j B := by
  ext k v
  cases k with
  | zero => simp only [coeff_element, PowerSeries.coeff_zero_X_mul, LinearMap.zero_apply, Finsupp.zero_apply]
  | succ k => simp only [coeff_element, PowerSeries.coeff_succ_X_mul]

/-- Matrix elements of a product with an operator on the coefficients, from the left. -/
theorem element_diag_mul (t : Module.End R M) :
    element i j (C (diagHom R M t) * B) = C t * element i j B := by
  ext k v
  simp only [coeff_element, PowerSeries.coeff_C_mul, mul_apply_eq_comp, diagHom_apply]

/-- Matrix elements of a product with an operator on the coefficients, from the right. -/
theorem element_mul_diag_C (t : Module.End R M) :
    element i j (B * C (diagHom R M t)) = element i j B * C t := by
  ext k v
  simp only [coeff_element, PowerSeries.coeff_mul_C, mul_apply_eq_comp, diag_single]

/-- Matrix elements of a product with `degreeOp`, from the left. -/
theorem element_degree_mul : element i j (C (degreeOp R M) * B) = (i : R) • element i j B := by
  ext k v
  simp only [coeff_element, PowerSeries.coeff_C_mul, PowerSeries.coeff_smul, mul_apply_eq_comp, degreeOp_apply,
    LinearMap.smul_apply]

/-- Matrix elements of a product with `degreeOp`, from the right. -/
theorem element_mul_degree : element i j (B * C (degreeOp R M)) = (j : R) • element i j B := by
  ext k v
  simp only [coeff_element, PowerSeries.coeff_mul_C, PowerSeries.coeff_smul, mul_apply_eq_comp, degreeOp_single,
    LinearMap.smul_apply, map_smul, Finsupp.smul_apply]

/-- Matrix elements of a product with the lowering operator. -/
theorem element_lower_mul : element i j (C (lowerOp R M) * B) = element (i + 1) j B := by
  ext k v
  simp only [coeff_element, PowerSeries.coeff_C_mul, mul_apply_eq_comp, lowerOp_apply]

variable {c : ℕ → R} {b : R} {J : ℤ → Module.End R M}

/-- `upOp` acts on the row `0` by `-c(0)`, because its other terms raise the degree. -/
theorem element_zero_up_mul (hJ : Smooth J) : element 0 j (C (upOp c b hJ) * B) = (-c 0) • element 0 j B := by
  ext k v
  simp only [coeff_element, PowerSeries.coeff_C_mul, PowerSeries.coeff_smul, mul_apply_eq_comp, upOp_apply_zero hJ,
    LinearMap.smul_apply]

/-- `downOp` acts on the column `0` by `-c(0)`. -/
theorem element_mul_down_zero : element i 0 (B * C (downOp c b J)) = (-c 0) • element i 0 B := by
  ext k v
  simp only [coeff_element, PowerSeries.coeff_mul_C, PowerSeries.coeff_smul, mul_apply_eq_comp, downOp_single_zero,
    LinearMap.smul_apply, ← Finsupp.smul_single, map_smul, Finsupp.smul_apply]

/-- Matrix elements of a product with `downOp` from the right, in the column `1`. -/
theorem element_mul_down_one :
    element i 1 (B * C (downOp c b J)) = (-c 1) • element i 1 B + b • (element i 0 B * C (J (-1))) := by
  ext k v
  simp only [coeff_element, PowerSeries.coeff_mul_C, PowerSeries.coeff_smul, map_add, mul_apply_eq_comp,
    downOp_single_one, LinearMap.smul_apply, LinearMap.add_apply, ← Finsupp.smul_single, map_smul, Finsupp.smul_apply,
    Finsupp.add_apply]

/-- The factor `1 - rx` is central. -/
theorem commute_weight (r : R) (y : PowerSeries (Module.End R M)) : (1 - r • X) * y = y * (1 - r • X) := by
  rw [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, PowerSeries.X_mul]

/-- Two series of operators on `M[w]` with the same matrix elements are equal. -/
theorem ext_element {B D : PowerSeries (Module.End R (ℕ →₀ M))} (h : ∀ i j, element i j B = element i j D) : B = D := by
  ext1 k
  refine Finsupp.lhom_ext fun j v => Finsupp.ext fun i => ?_
  rw [← coeff_element, ← coeff_element, h]

/-- Matrix elements of a product with the raising operator. -/
theorem element_mul_raise (i j : ℕ) (B : PowerSeries (Module.End R (ℕ →₀ M))) :
    element i j (B * C (raiseOp R M)) = element i (j + 1) B := by
  ext k v
  simp only [coeff_element, PowerSeries.coeff_mul_C, mul_apply_eq_comp, raiseOp_single]

/-- Matrix elements of a product with a series of operators on the coefficients. -/
theorem element_mul_diag (i j : ℕ) (B : PowerSeries (Module.End R (ℕ →₀ M))) (f : PowerSeries (Module.End R M)) :
    element i j (B * PowerSeries.map (diagHom R M) f) = element i j B * f := by
  ext k v
  simp only [coeff_element, PowerSeries.coeff_mul, LinearMap.sum_apply, mul_apply_eq_comp, PowerSeries.coeff_map,
    diag_single, Finsupp.finsetSum_apply]

/-- The corner entry only depends on the part between the constant terms. -/
theorem element_zero_zero_zero (B : PowerSeries (Module.End R (ℕ →₀ M))) :
    element 0 0 (C (zeroOp R M) * B * C (zeroOp R M)) = element 0 0 B := by
  ext k v
  simp only [coeff_element, PowerSeries.coeff_mul_C, PowerSeries.coeff_C_mul, mul_apply_eq_comp, zeroOp_apply,
    Finsupp.single_eq_same]

/-- The part between the constant terms vanishes with the corner entry. -/
theorem zero_mul_mul_zero {B : PowerSeries (Module.End R (ℕ →₀ M))} (h : element 0 0 B = 0) :
    C (zeroOp R M) * B * C (zeroOp R M) = 0 := by
  ext1 k
  refine LinearMap.ext fun s => ?_
  simp only [PowerSeries.coeff_mul_C, PowerSeries.coeff_C_mul, mul_apply_eq_comp, zeroOp_apply, ← coeff_element, h,
    map_zero, LinearMap.zero_apply, Finsupp.single_zero]

/-- The matrix elements of a twisted series. -/
theorem element_twist (s : ℕ → PowerSeries R) (i j : ℕ)
    (B : PowerSeries (Module.End R (ℕ →₀ M))) : element i j (twist _ s B) = twist _ s (element i j B) := by
  ext k v
  rw [coeff_element, coeff_twist, coeff_twist, LinearMap.sum_apply, LinearMap.sum_apply, Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun n _ => by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, Finsupp.smul_apply, coeff_element]

/-- Matrix elements of the multiple by `rx`. -/
theorem element_smul_X_mul (r : R) (i j : ℕ) (B : PowerSeries (Module.End R (ℕ →₀ M))) :
    element i j ((r • X) * B) = (r • X) * element i j B := by
  rw [smul_mul_assoc, map_smul, element_X_mul, smul_mul_assoc]

/-- Matrix elements of the multiple by `1 - rx`. -/
theorem element_one_sub_mul (r : R) (i j : ℕ) (B : PowerSeries (Module.End R (ℕ →₀ M))) :
    element i j ((1 - r • X) * B) = (1 - r • X) * element i j B := by
  rw [sub_mul, sub_mul, one_mul, one_mul, map_sub, element_smul_X_mul]

end Series

/-! ### The recursion for the coefficients of `ê` -/

/-- Let `e₀ = 0` and `[t, e_k] = e_{k+1} - c e_k + δ_{k,0} b j`. If all `[z, e_k]` commute with `t`, then all
`b[z, ad(t)ⁿ j]` commute with `t`. -/
theorem conserved_of_recursion {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {b c : R} {t z j : A} {e : ℕ → A}
    (h0 : e 0 = 0) (h1 : ⁅t, e 0⁆ = e 1 - c • e 0 + b • j) (h2 : ∀ k, ⁅t, e (k + 1)⁆ = e (k + 2) - c • e (k + 1))
    (hz : ∀ k, ⁅t, ⁅z, e k⁆⁆ = 0) (n : ℕ) : b • ⁅t, ⁅z, eMode t j n⁆⁆ = 0 := by
  have ht : ∀ y ∈ Submodule.span R (Set.range e), ⁅t, y⁆ ∈ Submodule.span R (Set.range e) := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k, rfl⟩ := hy
      cases k with
      | zero => rw [h0, lie_zero]; exact Submodule.zero_mem _
      | succ k =>
        rw [h2]
        exact Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩)
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    | zero => rw [lie_zero]; exact Submodule.zero_mem _
    | add y y' _ _ h h' => rw [lie_add]; exact Submodule.add_mem _ h h'
    | smul r y _ h => rw [lie_smul]; exact Submodule.smul_mem _ _ h
  have hj : ∀ n, b • eMode t j n ∈ Submodule.span R (Set.range e) := fun n => by
    induction n with
    | zero =>
      have e₁ : b • eMode t j 0 = -e 1 := by
        rw [h0, lie_zero, smul_zero, sub_zero] at h1
        exact (neg_eq_of_add_eq_zero_right h1.symm).symm
      rw [e₁]
      exact Submodule.neg_mem _ (Submodule.subset_span ⟨_, rfl⟩)
    | succ n ih =>
      rw [eMode, ← lie_smul]
      exact ht _ ih
  have hc : ∀ y ∈ Submodule.span R (Set.range e), ⁅t, ⁅z, y⁆⁆ = 0 := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨k, rfl⟩ := hy; exact hz k
    | zero => rw [lie_zero, lie_zero]
    | add y y' _ _ h h' => rw [lie_add, lie_add, h, h', add_zero]
    | smul r y _ h => rw [lie_smul, lie_smul, h, smul_zero]
  have h := hc _ (hj n)
  rwa [lie_smul, lie_smul] at h

end Lax

open Lax

/-! ### The Lax equation as an identity of operators -/

section Data

variable {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]

/-- Coefficients `ρ k i j` of `xᵏ = u⁻ᵏ` in the matrix elements of the Miura operator with `i, j ≥ 0`: the Lax equation
for the commutator with `t`, the relation between neighbouring rows and columns, and the commutator with `J₁`. In the
last two fields `ρ_{ij}` is the series `∑ₖ (ρ k i j) xᵏ`, and `f'(x) = f(x/(1 - ax))`. -/
structure LaxData (a b lam : R) (J : ℤ → Module.End R M) (t : Module.End R M) (ρ : ℕ → ℕ → ℕ → Module.End R M) :
    Prop where
  smooth : Smooth J
  fin : ∀ (k j : ℕ) (v : M), ∃ N, ∀ i, N ≤ i → ρ k i j v = 0
  /-- The coefficient of `u⁰` is the identity matrix. -/
  one : ∀ i j, ρ 0 i j = if i = j then 1 else 0
  /-- The Lax equation: `[t, ρ k i j]` is `(j-i) ρ (k+1) i j - (aλ(j-i) + (a/2)(j(j-1) - i(i-1))) ρ k i j
  - b ∑_{m ≥ 1} m (J₋ₘ ρ k (i+m) j - ρ k i (j+m) Jₘ)`. -/
  lax : ∀ (k i j : ℕ) (v : M), ⁅t, ρ k i j⁆ v = ((j : R) - i) • ρ (k + 1) i j v -
    (a * lam * (j - i) + half R * a * (j * (j - 1) - i * (i - 1))) • ρ k i j v -
      b • finiteSum fun m : ℕ => ((m : R) + 1) • (J (-((m : ℤ) + 1)) (ρ k (i + (m + 1)) j v) -
        ρ k i (j + (m + 1)) (J (m + 1) v))
  /-- `ρ_{i+1,j+1} = (1 - aλx) ρ_{ij}'`. -/
  shift : ∀ i j, (PowerSeries.mk fun k => ρ k (i + 1) (j + 1)) =
    (1 - (a * lam) • PowerSeries.X) * shiftSubst _ a (PowerSeries.mk fun k => ρ k i j)
  /-- `[J₁, ρ_{i,j+1}] = (ρ_{ij}' - ρ_{ij})/a - λx ρ_{ij}'`. -/
  lie_J_one : ∀ i j, (PowerSeries.mk fun k => ⁅J 1, ρ k i (j + 1)⁆) =
    shiftDeriv _ a (PowerSeries.mk fun k => ρ k i j) -
      (lam • PowerSeries.X) * shiftSubst _ a (PowerSeries.mk fun k => ρ k i j)

end Data

section Operators

variable {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]

/-- The diagonal terms `aλj + (a/2)j(j-1)` of the Lax equation. -/
def Lax.weight (a lam : R) (j : ℕ) : R := a * lam * j + half R * a * (j * (j - 1))

/-- The weight of the degree `0` is zero. -/
theorem Lax.weight_zero (a lam : R) : weight a lam 0 = 0 := by
  rw [weight, Nat.cast_zero]; ring

/-- The weight of the degree `1` is `aλ`. -/
theorem Lax.weight_one (a lam : R) : weight a lam 1 = a * lam := by
  rw [weight, Nat.cast_one]; ring

variable {a b lam : R} {J : ℤ → Module.End R M} {t : Module.End R M} {ρ : ℕ → ℕ → ℕ → Module.End R M}

/-- The columns of the matrices `ρᵏ` are locally finite. -/
theorem LaxData.colFin (h : LaxData a b lam J t ρ) (k : ℕ) : ColFin (ρ k) := h.fin k

/-- The operator `ρᵏ(v wʲ) = ∑ᵢ (ρ k i j v) wⁱ` on `M[w]`. -/
def LaxData.op (h : LaxData a b lam J t ρ) (k : ℕ) : Module.End R (ℕ →₀ M) := matrixOp (ρ k) (h.colFin k)

/-- The matrix elements of `ρᵏ`. -/
theorem LaxData.op_single (h : LaxData a b lam J t ρ) (k i j : ℕ) (v : M) :
    h.op k (Finsupp.single j v) i = ρ k i j v := matrixOp_single _ _ i j v

/-- `ρ⁰ = 1`. -/
theorem LaxData.op_zero (h : LaxData a b lam J t ρ) : h.op 0 = 1 := by
  refine Finsupp.lhom_ext fun j v => Finsupp.ext fun i => ?_
  rw [h.op_single, h.one, one_apply_eq_self, Finsupp.single_apply]
  by_cases hij : i = j
  · rw [ite_eq_left hij, ite_eq_left hij.symm, one_apply_eq_self]
  · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij), LinearMap.zero_apply]

/-- The equation `LaxData.lax` as an identity of operators on `M[w]`. -/
theorem LaxData.lax_op (h : LaxData a b lam J t ρ) (k : ℕ) :
    diagHom R M t * h.op k - h.op k * diagHom R M t =
      h.op (k + 1) * degreeOp R M - degreeOp R M * h.op (k + 1) +
        (h.op k * upOp (weight a lam) b h.smooth - downOp (weight a lam) b J * h.op k) := by
  refine Finsupp.lhom_ext fun j v => Finsupp.ext fun i => ?_
  have hl := h.lax k i j v
  obtain ⟨N₁, h₁⟩ := h.smooth v
  obtain ⟨N₂, h₂⟩ := h.fin k j v
  rw [finiteSum_congr fun m => smul_sub ((m : R) + 1) _ _,
    finiteSum_sub ⟨N₂, fun m hm => by rw [h₂ _ (by omega), map_zero, smul_zero]⟩
      ⟨N₁, fun m hm => by rw [h₁ _ (by omega), map_zero, smul_zero]⟩,
    Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp] at hl
  have hu := map_upOp_single (c := weight a lam) (b := b) (Finsupp.lapply (R := R) i ∘ₗ h.op k) h.smooth j v
  simp only [LinearMap.comp_apply, Finsupp.lapply_apply, h.op_single] at hu
  simp only [LinearMap.sub_apply, LinearMap.add_apply, Finsupp.sub_apply, Finsupp.add_apply, mul_apply_eq_comp,
    diagHom_apply, diag_single, h.op_single, degreeOp_single, degreeOp_apply, map_smul, Finsupp.smul_apply,
    downOp_apply]
  rw [hl, hu, weight, weight]
  module

end Operators

/-! ### The generating series and its inverse -/

section Series

open PowerSeries (C X coeff constantCoeff)

variable {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]
  {a b lam : R} {J : ℤ → Module.End R M} {t : Module.End R M} {ρ : ℕ → ℕ → ℕ → Module.End R M}

/-- The series `ℛ = ∑ₖ ρᵏ xᵏ` of operators on `M[w]`. -/
def LaxData.series (h : LaxData a b lam J t ρ) : PowerSeries (Module.End R (ℕ →₀ M)) := PowerSeries.mk h.op

/-- The inverse `Q` of the series `ℛ`. -/
def LaxData.inverse (h : LaxData a b lam J t ρ) : PowerSeries (Module.End R (ℕ →₀ M)) :=
  PowerSeries.invOfUnit h.series 1

/-- `ℛ = 1 + O(x)`. -/
theorem LaxData.constantCoeff_series (h : LaxData a b lam J t ρ) :
    constantCoeff h.series = ((1 : (Module.End R (ℕ →₀ M))ˣ) : Module.End R (ℕ →₀ M)) := by
  rw [LaxData.series, PowerSeries.constantCoeff_mk, h.op_zero, Units.val_one]

/-- `ℛQ = 1`. -/
theorem LaxData.series_mul_inverse (h : LaxData a b lam J t ρ) : h.series * h.inverse = 1 :=
  PowerSeries.mul_invOfUnit _ _ h.constantCoeff_series

/-- `Qℛ = 1`. -/
theorem LaxData.inverse_mul_series (h : LaxData a b lam J t ρ) : h.inverse * h.series = 1 :=
  PowerSeries.invOfUnit_mul _ _ h.constantCoeff_series

/-- The Lax equation `x[t, ℛ] = ℛP₊ - P₋ℛ`. -/
theorem LaxData.lax_series (h : LaxData a b lam J t ρ) :
    X * (C (diagHom R M t) * h.series - h.series * C (diagHom R M t)) =
      h.series * (C (degreeOp R M) + X * C (upOp (weight a lam) b h.smooth)) -
        (C (degreeOp R M) + X * C (downOp (weight a lam) b J)) * h.series := by
  rw [mul_add, add_mul, ← mul_assoc h.series X, ← PowerSeries.X_mul, mul_assoc X, mul_assoc X]
  ext1 k
  cases k with
  | zero =>
    simp only [map_sub, map_add, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_C_mul,
      LaxData.series, PowerSeries.coeff_mk, h.op_zero, one_mul, mul_one, sub_self]
  | succ k =>
    simp only [map_sub, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_C_mul,
      LaxData.series, PowerSeries.coeff_mk]
    rw [h.lax_op k]
    abel

/-- The matrix elements `Q_{ij}` of the inverse of `ℛ`. -/
def LaxData.inverseElement (h : LaxData a b lam J t ρ) (i j : ℕ) : PowerSeries (Module.End R M) :=
  element i j h.inverse

/-- The Lax equation for the matrix elements of the inverse. -/
theorem LaxData.lax_element (h : LaxData a b lam J t ρ) (i j : ℕ) :
    X * (C t * h.inverseElement i j - h.inverseElement i j * C t) =
      (j : R) • h.inverseElement i j - (i : R) • h.inverseElement i j +
        X * (element i j (h.inverse * C (downOp (weight a lam) b J)) -
          element i j (C (upOp (weight a lam) b h.smooth) * h.inverse)) := by
  have e := congrArg (element i j)
    (lax_inverse (fun y => PowerSeries.X_mul) h.series_mul_inverse h.inverse_mul_series h.lax_series)
  rw [mul_add, add_mul, ← mul_assoc h.inverse X, ← PowerSeries.X_mul, mul_assoc X, mul_assoc X] at e
  simp only [map_sub, map_add, element_X_mul, element_diag_mul, element_mul_diag_C, element_mul_degree,
    element_degree_mul] at e
  rw [LaxData.inverseElement, e, mul_sub]
  abel

/-- `Q₀₀ = 1 + O(x)`. -/
theorem LaxData.constantCoeff_element (h : LaxData a b lam J t ρ) :
    constantCoeff (h.inverseElement 0 0) = ((1 : (Module.End R M)ˣ) : Module.End R M) := by
  ext v
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, LaxData.inverseElement, coeff_element,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, LaxData.inverse, PowerSeries.constantCoeff_invOfUnit, inv_one,
    Units.val_one, Units.val_one, one_apply_eq_self, one_apply_eq_self, Finsupp.single_eq_same]

/-! ### The matrix elements between the degrees `0` and `1` -/

/-- `[t, Q₀₀] = 0`. -/
theorem LaxData.lax_zero_zero (h : LaxData a b lam J t ρ) : Commute (C t) (h.inverseElement 0 0) := by
  refine sub_eq_zero.mp (PowerSeries.X_mul_cancel ?_)
  rw [h.lax_element, element_mul_down_zero, element_zero_up_mul _ _ h.smooth, weight_zero, neg_zero, zero_smul,
    sub_self, sub_self, zero_add]

/-- `x[t, Q₀₁] = (1 - aλx)Q₀₁ + bxQ₀₀J₋₁`. -/
theorem LaxData.lax_zero_one (h : LaxData a b lam J t ρ) :
    X * (C t * h.inverseElement 0 1 - h.inverseElement 0 1 * C t) =
      (1 - (a * lam) • X) * h.inverseElement 0 1 + X * (h.inverseElement 0 0 * (b • C (J (-1)))) := by
  rw [h.lax_element, element_mul_down_one, element_zero_up_mul _ _ h.smooth, weight_zero, weight_one,
    Nat.cast_zero, Nat.cast_one]
  simp only [LaxData.inverseElement, sub_mul, mul_sub, mul_add, one_mul, smul_mul_assoc, mul_smul_comm]
  module

/-! ### The series `ê` and the conserved quantities -/

/-- The series `ê = Q₀₀⁻¹Q₀₁`. -/
def LaxData.raising (h : LaxData a b lam J t ρ) : PowerSeries (Module.End R M) :=
  PowerSeries.invOfUnit (h.inverseElement 0 0) 1 * h.inverseElement 0 1

/-- The Lax equation for `ê`: `x[t, ê] = (1 - aλx)ê + bxJ₋₁`. -/
theorem LaxData.lax_raising (h : LaxData a b lam J t ρ) :
    X * (C t * h.raising - h.raising * C t) = (1 - (a * lam) • X) * h.raising + X * (b • C (J (-1))) :=
  raising_lax (fun _ => PowerSeries.X_mul) (commute_weight _) (PowerSeries.mul_invOfUnit _ _ h.constantCoeff_element)
    (PowerSeries.invOfUnit_mul _ _ h.constantCoeff_element) h.lax_zero_zero h.lax_zero_one

/-- The matrix elements of `ℛ`. -/
theorem LaxData.element_series (h : LaxData a b lam J t ρ) (i j : ℕ) :
    element i j h.series = PowerSeries.mk fun k => ρ k i j := by
  ext k v
  rw [coeff_element, LaxData.series, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  exact matrixOp_single _ _ i j v

/-- **The commutator of `ê` with `J₁`**: `(1 - aλx) Q₀₀ [J₁, ê] = (Q₀₀' - Q₀₀)/a + λx Q₀₀`. -/
theorem LaxData.lie_J_one_raising (h : LaxData a b lam J t ρ) :
    (1 - (a * lam) • X) * (h.inverseElement 0 0 * (C (J 1) * h.raising - h.raising * C (J 1))) =
      shiftDeriv _ a (h.inverseElement 0 0) + (lam • X) * h.inverseElement 0 0 := by
  have hC : ∀ x y : Module.End R (ℕ →₀ M), C x * C y = C (x * y) := fun x y => (map_mul _ _ _).symm
  have hX : ∀ (r : R) (y : PowerSeries (Module.End R (ℕ →₀ M))), (r • X) * y = y * (r • X) := fun r y => by
    rw [smul_mul_assoc, mul_smul_comm, PowerSeries.X_mul]
  have key := current_ring_identity (L := h.series) (Q := h.inverse) (L' := shiftSubst _ a h.series)
    (Q' := shiftSubst _ a h.inverse) (dL := shiftDeriv _ a h.series) (dQ := shiftDeriv _ a h.inverse)
    (W := C (raiseOp R M)) (V := C (lowerOp R M)) (E := C (zeroOp R M)) (e := PowerSeries.map (diagHom R M) h.raising)
    (j := C (diagHom R M (J 1))) (u := 1 - (a * lam) • X) (l := lam • X)
    (commute_weight _) (hX _)
    h.series_mul_inverse h.inverse_mul_series (shiftSubst_inverse a h.series_mul_inverse)
    (shiftSubst_inverse a h.inverse_mul_series) (shiftDeriv_inverse a h.series_mul_inverse h.inverse_mul_series)
    (by rw [hC, lower_mul_raise, map_one]) (by rw [hC, raise_mul_lower, map_sub, map_one])
    (by rw [hC, lower_mul_zero, map_zero])
    (by ext1 k; rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_map, lower_mul_diag])
    (by rw [hC, hC, diag_mul_zero]) (by rw [hC, hC, diag_mul_raise])
    (zero_mul_mul_zero (by
      rw [map_sub, element_mul_raise, element_mul_diag, LaxData.raising, ← mul_assoc]
      change h.inverseElement 0 1 - h.inverseElement 0 0 * _ * h.inverseElement 0 1 = 0
      rw [PowerSeries.mul_invOfUnit _ _ h.constantCoeff_element, one_mul, sub_self]))
    (ext_element fun i j => by
      rw [element_mul_raise, element_lower_mul, element_one_sub_mul, element_twist, h.element_series, h.element_series,
        h.shift])
    (ext_element fun i j => by
      rw [element_mul_raise, map_sub, map_sub, element_smul_X_mul, element_twist, element_twist, h.element_series,
        ← h.lie_J_one, element_diag_mul, element_mul_diag_C, h.element_series]
      ext1 k
      simp only [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_mk, Ring.lie_def])
  have hD : C (diagHom R M (J 1)) * PowerSeries.map (diagHom R M) h.raising -
      PowerSeries.map (diagHom R M) h.raising * C (diagHom R M (J 1)) =
      PowerSeries.map (diagHom R M) (C (J 1) * h.raising - h.raising * C (J 1)) := by
    rw [map_sub, map_mul, map_mul, PowerSeries.map_C]
  have e := congrArg (element 0 0) key
  rw [hD, mul_assoc (C (zeroOp R M)) h.inverse, element_one_sub_mul, element_zero_zero_zero, element_mul_diag, map_add,
    element_zero_zero_zero, element_twist, element_smul_X_mul, element_zero_zero_zero] at e
  exact e

/-- `[J₁, ê]` commutes with `t`: the right side of `LaxData.lie_J_one_raising` does, and `1 - aλx` and `Q₀₀` are units
that commute with `t`. -/
theorem LaxData.lie_J_one_raising_conserved (h : LaxData a b lam J t ρ) :
    Commute (C t) (C (J 1) * h.raising - h.raising * C (J 1)) := by
  have hX : ∀ r : R, Commute (C t) (r • X) := fun r => (PowerSeries.commute_X _).smul_right r
  have hQ : IsUnit (h.inverseElement 0 0) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [h.constantCoeff_element]; exact isUnit_one)
  refine commute_of_mul_left hQ h.lax_zero_zero (commute_of_mul_left (u := 1 - (a * lam) • X)
    (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)) ((Commute.one_right _).sub_right (hX _)) ?_)
  rw [h.lie_J_one_raising]
  exact (commute_twist _ h.lax_zero_zero).add_right ((hX _).mul_right h.lax_zero_zero)

/-- **The conserved quantities**: `b ψ_n` commutes with `t` for all `n`, where
`ψ_n = [ad(t)ⁿ J₋₁, -J₁]`. -/
theorem LaxData.conserved (h : LaxData a b lam J t ρ) (n : ℕ) :
    b • ⁅t, psiMode t (J (-1)) (-J 1) n⁆ = 0 := by
  have h0 : coeff 0 h.raising = 0 := by
    have e := congrArg (coeff 0) h.lax_raising
    rw [sub_mul, one_mul, smul_mul_assoc, map_add, map_sub, PowerSeries.coeff_smul] at e
    simp only [PowerSeries.coeff_zero_X_mul, smul_zero, sub_zero, add_zero] at e
    exact e.symm
  have h1 : ∀ k, ⁅t, coeff k h.raising⁆ =
      coeff (k + 1) h.raising - (a * lam) • coeff k h.raising + b • (if k = 0 then J (-1) else 0) := fun k => by
    have e := congrArg (coeff (k + 1)) h.lax_raising
    rw [sub_mul, one_mul, smul_mul_assoc, map_add, map_sub, PowerSeries.coeff_smul] at e
    simpa only [Ring.lie_def, PowerSeries.coeff_succ_X_mul, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C,
      PowerSeries.coeff_smul, PowerSeries.coeff_C] using e
  have hz : ∀ k, ⁅t, ⁅J 1, coeff k h.raising⁆⁆ = 0 := fun k => by
    have e := congrArg (coeff k) h.lie_J_one_raising_conserved.eq
    simp only [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C] at e
    rw [Ring.lie_def (J 1), Ring.lie_def, e, sub_self]
  have key := conserved_of_recursion (z := J 1) (j := J (-1)) (e := fun k => coeff k h.raising) h0
    ((h1 0).trans (by rw [ite_eq_left rfl])) (fun k => (h1 (k + 1)).trans (by
      rw [ite_eq_right (Nat.succ_ne_zero k), smul_zero, add_zero])) hz n
  rw [psiMode, lie_neg, lie_skew]
  exact key

end Series

end W1Infinity.Yangian
