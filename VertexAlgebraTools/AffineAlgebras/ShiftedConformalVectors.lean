module

public import VertexAlgebraTools.AffineAlgebras.ConformalVectors
public import VertexAlgebraTools.AffineAlgebras.GhostCurrents

import VertexAlgebraTools.Basic.EvenAlgebras
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Conformal vectors that are shifted by the derivative of a current

Let `ω` be a conformal vector of the central charge `c` in a vertex superalgebra, and let `h` be a current, that is an
even vector of the conformal weight one. Then `ω + ∂h` is a conformal vector, too. For this vector the conformal
weights of the fields are shifted by the eigenvalues of the zero mode of `h`: `(ω + ∂h)₍₁₎ = ω₍₁₎ - h₍₀₎`.

* `virasoroOfInjective`, `virasoroOfSurjective`: a vector whose image under an injective homomorphism is a conformal
  vector is a conformal vector, and so is the image of a conformal vector under a surjective homomorphism. The central
  charge does not change.
* `exists_shifted`: suppose that `h₍₁₎ω = h`, `h₍₂₎ω = -A|0⟩`, `h₍₁₎h = k|0⟩`, and that the other products `h₍ₙ₎ω` and
  `h₍ₙ₎h`, `n ≥ 0`, vanish. Then `ω + ∂h` is a conformal vector of the central charge `c + 12A - 12k`.
* `GhostFields.matrixCurrent_Ω`: the products of the ghost current of a matrix `R` with the conformal vector
  `Ω = -∑ b_a₍₋₁₎∂c^a` of the ghosts. The current is a field of the weight one, but in general it is not primary:
  `J_R₍₂₎Ω = -str(R)|0⟩`.

*Proof.* For `exists_shifted` one expands the products of `ω + ∂h` with itself with the rules for the modes of a
derivative. By skew-symmetry the numbers `A` in `h₍₂₎ω = -A|0⟩` and in `ω₍₂₎h = A|0⟩` agree. The products of the
bilinears `b_j₍₋₁₎c^i` with `Ω` follow from the fact that `b_j` is a primary field of the weight one.

*Sources.* For a primary field `h` the construction goes back to Chodos and Thorn, Nucl. Phys. B 72 (1974), 509; see
section 2.5.11 of Rosellen, arXiv:math/0607270, and section 6 of Dong and Mason, arXiv:math/0411526.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

/-! ### Conformal vectors and homomorphisms -/

section Homomorphisms

variable {𝕜 V W : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup V] [Module 𝕜 V] [VertexSuperAlgebra 𝕜 V]
  [AddCommGroup W] [Module 𝕜 W] [VertexSuperAlgebra 𝕜 W] {f : VertexAlgHom 𝕜 V W}

/-- **The preimage of a conformal vector.** If the image of `ω` under an injective homomorphism is a conformal vector,
then `ω` is a conformal vector with the same central charge. -/
def virasoroOfInjective (hf : Function.Injective f) (v : VirasoroElement 𝕜 W) {ω : V} (h : f ω = v.omega) :
    VirasoroElement 𝕜 V where
  omega := ω
  centralCharge := v.centralCharge
  omega_even := hf (by rw [f.map_proj, h, v.omega_even])
  L_neg_one_eq_T := fun a => hf (by rw [f.map_prod, f.map_T, h, v.L_neg_one_eq_T])
  omega_zero := hf (by rw [f.map_prod, f.map_T, h, v.omega_zero])
  omega_one := hf (by rw [f.map_prod, map_smul, h, v.omega_one])
  omega_two := hf (by rw [f.map_prod, map_zero, h, v.omega_two])
  omega_three := hf (by rw [f.map_prod, map_smul, f.map_vac, h, v.omega_three])
  omega_ge_four := fun n hn => hf (by rw [f.map_prod, map_zero, h, v.omega_ge_four n hn])

/-- **The image of a conformal vector** under a surjective homomorphism is a conformal vector with the same central
charge. -/
def virasoroOfSurjective (hf : Function.Surjective f) (v : VirasoroElement 𝕜 V) : VirasoroElement 𝕜 W where
  omega := f v.omega
  centralCharge := v.centralCharge
  omega_even := by rw [← f.map_proj, v.omega_even]
  L_neg_one_eq_T := fun a => by obtain ⟨b, rfl⟩ := hf a; rw [← f.map_prod, v.L_neg_one_eq_T, f.map_T]
  omega_zero := by rw [← f.map_prod, v.omega_zero, f.map_T]
  omega_one := by rw [← f.map_prod, v.omega_one, map_smul]
  omega_two := by rw [← f.map_prod, v.omega_two, map_zero]
  omega_three := by rw [← f.map_prod, v.omega_three, map_smul, f.map_vac]
  omega_ge_four := fun n hn => by rw [← f.map_prod, v.omega_ge_four n hn, map_zero]

end Homomorphisms

/-! ### Products with a conformal vector in the two orders -/

section Skew

variable {𝕜 V : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup V] [Module 𝕜 V] [VertexSuperAlgebra 𝕜 V] {q : Parity}
  {ω x : V} {c : 𝕜} (hω : proj (𝕜 := 𝕜) Parity.even ω = ω) (hx : proj (𝕜 := 𝕜) q x = x)

include hω hx

/-- The products `x₍ₙ₎ω` for a vector `x` with `ω₍₀₎x = ∂x`, `ω₍₁₎x = x`, `ω₍₂₎x = c|0⟩`. -/
private theorem prod_omega (h : ∀ n : ℕ, prod (𝕜 := 𝕜) (n : ℤ) ω x = if n = 0 then T (𝕜 := 𝕜) x else if n = 1 then x
      else if n = 2 then c • vac (𝕜 := 𝕜) else 0) (n : ℕ) :
    prod (𝕜 := 𝕜) (n : ℤ) x ω = if n = 1 then x else if n = 2 then -c • vac (𝕜 := 𝕜) else 0 := by
  rw [skew_symmetry (𝕜 := 𝕜) _ hx hω, Parity.koszulSign_even_right, one_smul, finiteSum_eq_sum_range (N := 3)
    fun j hj => by
      rw [← Nat.cast_add, h, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        Function.iterate_fixed (map_zero _), smul_zero]]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ← Nat.cast_add, h]
  rcases n with _ | _ | _ | n <;> simp [intSign, T_vac (𝕜 := 𝕜)]

/-- The products `ω₍ₙ₎x` for a vector `x` with `x₍₀₎ω = 0`, `x₍₁₎ω = x`, `x₍₂₎ω = -c|0⟩`. -/
private theorem omega_prod (h : ∀ n : ℕ, prod (𝕜 := 𝕜) (n : ℤ) x ω = if n = 1 then x else if n = 2 then
      -c • vac (𝕜 := 𝕜) else 0) (n : ℕ) : prod (𝕜 := 𝕜) (n : ℤ) ω x = if n = 0 then T (𝕜 := 𝕜) x else
        if n = 1 then x else if n = 2 then c • vac (𝕜 := 𝕜) else 0 := by
  rw [skew_symmetry (𝕜 := 𝕜) _ hω hx, Parity.koszulSign_even_left, one_smul, finiteSum_eq_sum_range (N := 3)
    fun j hj => by
      rw [← Nat.cast_add, h, ite_eq_right (by omega), ite_eq_right (by omega),
        Function.iterate_fixed (map_zero _), smul_zero]]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ← Nat.cast_add, h]
  rcases n with _ | _ | _ | n <;> simp [intSign, T_vac (𝕜 := 𝕜)]

end Skew

/-! ### The shifted conformal vector -/

section Shift

variable {𝕜 V : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup V] [Module 𝕜 V] [VertexSuperAlgebra 𝕜 V]
  (v : VirasoroElement 𝕜 V) {h : V} {A k : 𝕜} (hh : proj (𝕜 := 𝕜) Parity.even h = h)
  (h1 : ∀ n : ℕ, prod (𝕜 := 𝕜) (n : ℤ) h v.omega = if n = 1 then h else if n = 2 then -A • vac (𝕜 := 𝕜) else 0)
  (h2 : ∀ n : ℕ, prod (𝕜 := 𝕜) (n : ℤ) h h = if n = 1 then k • vac (𝕜 := 𝕜) else 0)

include hh h1 h2

/-- The products of the vector `ω + ∂h` with itself. -/
private theorem shifted_prod (n : ℕ) :
    prod (𝕜 := 𝕜) ((n + 1 : ℕ) : ℤ) (v.omega + T (𝕜 := 𝕜) h) (v.omega + T (𝕜 := 𝕜) h) =
      if n = 0 then (2 : 𝕜) • (v.omega + T (𝕜 := 𝕜) h) else if n = 2 then
        (algebraMap ℚ 𝕜 (1 / 2) * (v.centralCharge + 12 * A - 12 * k)) • vac (𝕜 := 𝕜) else 0 := by
  have h3 := omega_prod v.omega_even hh h1
  have key : prod (𝕜 := 𝕜) ((n + 1 : ℕ) : ℤ) (v.omega + T (𝕜 := 𝕜) h) (v.omega + T (𝕜 := 𝕜) h) =
      prod (𝕜 := 𝕜) ((n + 1 : ℕ) : ℤ) v.omega v.omega + (T (𝕜 := 𝕜) (prod (𝕜 := 𝕜) ((n + 1 : ℕ) : ℤ) v.omega h) +
        ((n + 1 : ℕ) : 𝕜) • prod (𝕜 := 𝕜) (n : ℤ) v.omega h) - ((n + 1 : ℕ) : 𝕜) • prod (𝕜 := 𝕜) (n : ℤ) h v.omega -
        ((n + 1 : ℕ) : 𝕜) • (T (𝕜 := 𝕜) (prod (𝕜 := 𝕜) (n : ℤ) h h) + (n : 𝕜) • prod (𝕜 := 𝕜) (n - 1 : ℤ) h h) := by
    have e : ((n + 1 : ℕ) : ℤ) - 1 = n := by push_cast; ring
    simp only [map_add, LinearMap.add_apply, prod_T_left, prod_T_right, e, map_smul]
    push_cast
    module
  rw [key, h3, h3, h1, h2]
  rcases n with _ | _ | _ | n
  · have h4 : prod (𝕜 := 𝕜) ((0 + 1 : ℕ) : ℤ) v.omega v.omega = (2 : 𝕜) • v.omega := v.omega_one
    rw [h4]
    simp
    module
  · have h4 : prod (𝕜 := 𝕜) ((0 + 1 + 1 : ℕ) : ℤ) v.omega v.omega = 0 := v.omega_two
    have h5 := h2 0
    rw [h4]
    simp at h5 ⊢
    simp [h5, T_vac (𝕜 := 𝕜)]
  · have h4 : prod (𝕜 := 𝕜) ((0 + 1 + 1 + 1 : ℕ) : ℤ) v.omega v.omega = _ := v.omega_three
    have h5 := h2 1
    rw [h4]
    simp at h5 ⊢
    have e : algebraMap ℚ 𝕜 2⁻¹ * 2 = 1 := by rw [← map_ofNat (algebraMap ℚ 𝕜) 2, ← map_mul]; norm_num
    simp only [h5]
    linear_combination (norm := module) -(congrArg (· • (6 * A - 6 * k) • vac (𝕜 := 𝕜) (V := V)) e)
  · have h4 : prod (𝕜 := 𝕜) ((n + 1 + 1 + 1 + 1 : ℕ) : ℤ) v.omega v.omega = 0 :=
      v.omega_ge_four _ (by push_cast; omega)
    have h5 := h2 (n + 2)
    rw [h4, show ((n + 1 + 1 + 1 : ℕ) : ℤ) - 1 = ((n + 2 : ℕ) : ℤ) by push_cast; ring, h5]
    simp

/-- **A shifted conformal vector.** Let `ω` be a conformal vector of the central charge `c`, and let `h` be an even
vector with `h₍₁₎ω = h` and `h₍₂₎ω = -A|0⟩`, for which all other products `h₍ₙ₎ω`, `n ≥ 0`, vanish. Suppose that
`h₍₁₎h = k|0⟩`, and that the other products `h₍ₙ₎h`, `n ≥ 0`, vanish. Then `ω + ∂h` is a conformal vector of the
central charge `c + 12A - 12k`. -/
theorem exists_shifted : ∃ v' : VirasoroElement 𝕜 V, v'.omega = v.omega + T (𝕜 := 𝕜) h ∧
    v'.centralCharge = v.centralCharge + 12 * A - 12 * k := by
  have hT : ∀ a, prod (𝕜 := 𝕜) 0 (v.omega + T (𝕜 := 𝕜) h) a = T (𝕜 := 𝕜) a := fun a => by
    rw [map_add, LinearMap.add_apply, v.L_neg_one_eq_T, prod_T_left, Int.cast_zero, neg_zero, zero_smul, add_zero]
  exact ⟨{ omega := v.omega + T (𝕜 := 𝕜) h
           centralCharge := v.centralCharge + 12 * A - 12 * k
           omega_even := by rw [map_add, v.omega_even, isHomog_T hh]
           L_neg_one_eq_T := hT
           omega_zero := hT _
           omega_one := shifted_prod v hh h1 h2 0
           omega_two := shifted_prod v hh h1 h2 1
           omega_three := shifted_prod v hh h1 h2 2
           omega_ge_four := fun n hn => by
             obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = ((m + 3 + 1 : ℕ) : ℤ) := ⟨(n - 4).toNat, by omega⟩
             exact (shifted_prod v hh h1 h2 (m + 3)).trans (by
               rw [ite_eq_right (by omega), ite_eq_right (by omega)]) }, rfl, rfl⟩

end Shift

/-! ### The ghost currents and the conformal vector of the ghosts -/

section Ghosts

variable {J 𝕜 W : Type*} [Fintype J] [DecidableEq J] [CommRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup W] [Module 𝕜 W]
  [VertexSuperAlgebra 𝕜 W] {g : SuperLie J 𝕜} (F : GhostFields g W)

/-- The products of a bilinear `b_j₍₋₁₎c^i` with the conformal vector `Ω` of the ghosts. -/
private theorem E_Ω (j i : J) (m : ℕ) : prod (𝕜 := 𝕜) (m : ℤ) (F.E j i) F.Ω =
    if m = 1 then F.E j i else if m = 2 then -(if j = i then g.s i else 0) • vac (𝕜 := 𝕜) else 0 := by
  refine prod_omega F.Ω_even (F.E_par j i) (fun n => ?_) m
  rw [GhostFields.E, prod_normal_primary F.Ω_even (F.b_par j) (F.b_Ω j), F.Ω_c]
  rcases n with _ | _ | n
  · rw [ite_eq_left rfl, ite_eq_left rfl, T_prod, prod_T_left]
    simp [add_comm]
  · simp
  · rw [show ((n + 1 + 1 : ℕ) : ℤ) - 2 = n by push_cast; ring, F.bc]
    by_cases h1 : j = i <;> by_cases h2 : n = 0 <;> simp [h1, h2]

/-- **The products of the ghost current of a matrix** `R` of the parity `r` with the conformal vector
`Ω = -∑ b_a₍₋₁₎∂c^a` of the ghosts: `J_R₍₁₎Ω = J_R`, `J_R₍₂₎Ω = -str(R)|0⟩`, and `J_R₍ₘ₎Ω = 0` for all other `m ≥ 0`.
Here `str(R)` is the sum `(-1)^r ∑_i (-1)^{|i|} R_i^i`. -/
theorem GhostFields.matrixCurrent_Ω (r : Parity) (R : J → J → 𝕜) (m : ℕ) :
    prod (𝕜 := 𝕜) (m : ℤ) (F.matrixCurrent r R) F.Ω = if m = 1 then F.matrixCurrent r R else if m = 2 then
      -(Parity.koszulSign 𝕜 r r * ∑ i, R i i * g.s i) • vac (𝕜 := 𝕜) else 0 := by
  simp only [GhostFields.matrixCurrent, map_smul, LinearMap.smul_apply, prod_sum_left, E_Ω]
  by_cases h1 : m = 1
  · simp [h1]
  by_cases h2 : m = 2
  · simp only [h2, ite_true, OfNat.ofNat_ne_one, ite_false, smul_smul, ← Finset.sum_smul]
    congr 1
    simp only [mul_neg, Finset.sum_neg_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · simp [h1, h2]

end Ghosts

end VertexAlgebraTools
