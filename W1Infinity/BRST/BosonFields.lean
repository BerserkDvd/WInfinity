module

public import W1Infinity.BRST.LineSystems
public import W1Infinity.Boxes.BosonModules
public import W1Infinity.VertexAlgebra.Generated

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The generators of `W_{1+∞}` in several bosons

Let `j_0, …, j_{n-1}` be commuting currents of the level `-1/(ε₁ε₂)`, that is, bosons of the third kind. There is a
homomorphism from `W_{1+∞}` of the level `-n/(ε₁ε₂)` to the algebra of these currents. The images of the generators
`u_1, u_2, …` are given by the expansion

    `(ε₃∂ - ε₁ε₂ j_0) ⋯ (ε₃∂ - ε₁ε₂ j_{n-1}) = ∑_s (-1)^s t_s (ε₃∂)^{n-s}`,   `t_0 = 1`,   `t_s = ε₁ε₂ u_s`.

This file writes them as fields `X_n(m) = u_{m+1}` in an arbitrary vertex superalgebra (`bosonFields`). They are defined
by the recursion

    `X_n(0) = j_0 + X_{n-1}(0)`,   `X_n(m+1) = X_{n-1}(m+1) + a j_0 X_{n-1}(m) - b ∂X_{n-1}(m)`,   `a = ε₁ε₂`, `b = ε₃`,

where `X_{n-1}` is formed with the currents `j_1, …, j_{n-1}`. The recursion makes sense over every base ring and for
all `a`, `b`.

* `bosonFields_eq_zero`: the fields `X_n(m)` with `m ≥ n` vanish.
* `map_bosonFields`, `bosonFields_smul`: the fields are compatible with homomorphisms, with a change of the base ring,
  and with a rescaling of the currents.
* `bosonFields_zero_one`: for `a = 0`, `b = 1` one has `X_n(m) = (-1)^m ∑_i C(i,m) ∂^m j_i`.
* `exists_bosonFields_hom`: the homomorphism from `W_{1+∞}` with the values `u_{m+1} ↦ X_n(m)`, for `ε₁`, `ε₂` linearly
  independent over `ℚ`. Its kernel contains the ideal of the box `(0, 0, n)`.

*Proof of* `exists_bosonFields_hom`. The realization of `W_{1+∞}` in the algebra of `n` free bosons is known. There the
images of the generators are defined by the same recursion (`toFock_gen`, `miura`), and the kernel is the ideal of the
box `(0, 0, n)` (`ker_toBosons₃`). The currents `j_i` define a homomorphism from the algebra of the free bosons to the
given algebra.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.LevelLimit

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE

/-! ### The recursion -/

section Fields

variable {R W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W]

/-- The images of the generators `u_{m+1}`, `m ≥ 0`, of `W_{1+∞}` in the algebra of the currents `j_0, …, j_{n-1}`, as a
recursion in `n`. The parameters are `a = ε₁ε₂` and `b = ε₃`. -/
def bosonFields (a b : R) : (n : ℕ) → (Fin n → W) → ℕ → W
  | 0, _, _ => 0
  | n + 1, j, 0 => j 0 + bosonFields a b n (fun i => j i.succ) 0
  | n + 1, j, m + 1 => bosonFields a b n (fun i => j i.succ) (m + 1) +
      a • prod (𝕜 := R) (-1) (j 0) (bosonFields a b n (fun i => j i.succ) m) -
        b • T (𝕜 := R) (bosonFields a b n (fun i => j i.succ) m)

/-- For `n` currents the fields that belong to the generators `u_{m+1}` with `m ≥ n` vanish. -/
theorem bosonFields_eq_zero (a b : R) : ∀ {n m : ℕ} (_ : n ≤ m) (j : Fin n → W), bosonFields a b n j m = 0
  | 0, _, _, _ => rfl
  | n + 1, m + 1, h, j => by
    rw [bosonFields, bosonFields_eq_zero a b (by omega), bosonFields_eq_zero a b (by omega), map_zero, map_zero,
      smul_zero, smul_zero, add_zero, sub_zero]

/-- The fields are compatible with homomorphisms and with a change of the base ring. -/
theorem map_bosonFields {S W' : Type*} [CommRing S] [Algebra ℚ S] [AddCommGroup W'] [Module S W']
    [VertexSuperAlgebra S W'] {σ : R →+* S} {Φ : W →ₛₗ[σ] W'} (hΦ : IsSemilinearHom Φ) (a b : R) :
    ∀ (n : ℕ) (j : Fin n → W) (m : ℕ),
      Φ (bosonFields a b n j m) = bosonFields (σ a) (σ b) n (fun i => Φ (j i)) m
  | 0, _, _ => map_zero Φ
  | n + 1, j, 0 => by rw [bosonFields, map_add, map_bosonFields hΦ a b n]; rfl
  | n + 1, j, m + 1 => by
    simp only [bosonFields, map_sub, map_add, map_smulₛₗ, hΦ.map_prod, hΦ.map_T, map_bosonFields hΦ a b n]

/-- Rescaling of the currents: a factor `c` in all currents can be absorbed in the parameter `a`. -/
theorem bosonFields_smul (a b c : R) : ∀ (n : ℕ) (j : Fin n → W) (m : ℕ),
    bosonFields a b n (fun i => c • j i) m = c • bosonFields (a * c) b n j m
  | 0, _, _ => (smul_zero c).symm
  | n + 1, j, 0 => by rw [bosonFields, bosonFields_smul a b c n, bosonFields, smul_add]
  | n + 1, j, m + 1 => by
    simp only [bosonFields, bosonFields_smul a b c n, map_smul, LinearMap.smul_apply]
    module

/-- For `a = 0`, `b = 1` the fields are linear in the currents: they are `(-1)^m ∑_i C(i,m) ∂^m j_i`. -/
theorem bosonFields_zero_one : ∀ (n : ℕ) (j : Fin n → W) (m : ℕ),
    bosonFields (0 : R) 1 n j m = (-1 : R) ^ m • ∑ i : Fin n, ((i : ℕ).choose m : R) • (T (𝕜 := R))^[m] (j i)
  | 0, _, _ => by rw [bosonFields, Finset.univ_eq_empty, Finset.sum_empty, smul_zero]
  | n + 1, j, 0 => by
    rw [bosonFields, bosonFields_zero_one n, Fin.sum_univ_succ]
    simp
  | n + 1, j, m + 1 => by
    rw [bosonFields, bosonFields_zero_one n, bosonFields_zero_one n, Fin.sum_univ_succ, zero_smul, add_zero, one_smul,
      Fin.val_zero, Nat.choose_zero_succ, Nat.cast_zero, zero_smul, zero_add, map_smul, map_sum]
    simp only [map_smul, ← Function.iterate_succ_apply' (T (𝕜 := R) (V := W)), Fin.val_succ, Nat.choose_succ_succ,
      Nat.cast_add, add_smul, Finset.sum_add_distrib]
    rw [pow_succ]
    module

end Fields

/-! ### The homomorphism -/

section Hom

open W1Inf W1Infinity.Fock

variable {F : Type*} [Field F] [Algebra ℚ F]

section Even

variable {A : Type*} [AddCommGroup A] [Module F A] [VertexAlgebra F A]

/-- Commuting currents `j_i` of the level `κ` in a vertex algebra define a homomorphism from the algebra of `n` free
bosons of this level. -/
private theorem exists_heisenberg_hom {n : ℕ} {κ : F} {j : Fin n → A} (hj : ∀ i i' (k : ℕ),
      prod (𝕜 := F) (k : ℤ) (j i) (j i') = (if k = 1 ∧ i = i' then κ else 0) • vac (𝕜 := F)) :
    ∃ G : VertexAlgHom F (MultiHeisenbergVOA F n κ) A, ∀ i, G (MultiHeisenbergVOA.J i) = j i := by
  have hp : PoleBound F (fun i => (MultiHeisenbergVOA.J (κ := κ) i, j i)) fun _ => 1 := by
    refine ⟨fun _ => Nat.one_pos, fun i i' k => ?_⟩
    have h : prod (𝕜 := F) (k : ℤ) (MultiHeisenbergVOA.J (κ := κ) i) (MultiHeisenbergVOA.J i') =
        (if k = 1 ∧ i = i' then κ else 0) • vac (𝕜 := F) := by
      rcases k with _ | _ | k
      · exact (MultiHeisenbergVOA.J_prod_zero i i').trans (by simp)
      · exact (MultiHeisenbergVOA.J_prod_one i i').trans (by simp)
      · exact (MultiHeisenbergVOA.J_prod_ge_two i i' (by push_cast; omega)).trans (by simp)
    rw [show prod (𝕜 := F) (k : ℤ) (MultiHeisenbergVOA.J (κ := κ) i, j i) (MultiHeisenbergVOA.J i', j i') =
      (if k = 1 ∧ i = i' then κ else 0) • vac (𝕜 := F) from Prod.ext h (hj i i' k)]
    exact Submodule.smul_mem _ _ vac_mem_wordSpan
  exact ⟨homOfPoles (bosonBasis n κ) letterList bosonBasis_apply exists_perm_letterList hp, homOfPoles_gen _ _ _ _ hp⟩

/-- A homomorphism from the algebra of `n` free bosons maps the fields `miura` to the fields `bosonFields`. -/
private theorem hom_miura {p q κ : F} (hκ : p * κ = -1) : ∀ {n : ℕ} (G : VertexAlgHom F (MultiHeisenbergVOA F n κ) A)
    (m : ℕ), G (miura p q κ n (m + 1)) = bosonFields p q n (fun i => G (MultiHeisenbergVOA.J i)) m
  | 0, G, _ => map_zero G
  | n + 1, G, m => by
    have ih : ∀ m, G (MultiHeisenbergVOA.embedSucc (miura p q κ n (m + 1))) =
        bosonFields p q n (fun i => G (MultiHeisenbergVOA.J i.succ)) m := fun m => by
      refine (hom_miura hκ (G.comp MultiHeisenbergVOA.embedSucc) m).trans ?_
      congr 1
      funext i
      rw [hom_comp_apply, MultiHeisenbergVOA.embedSucc_apply, MultiHeisenbergVOA.renameBosons_J]
    rw [miura_succ_succ, map_sub, map_add, map_smul, map_smul, G.map_prod, G.map_T, ih]
    rcases m with _ | m
    · rw [miura_zero, map_neg, map_smul, VertexAlgHom.map_vac, map_neg, map_smul, G.map_vac, map_neg, map_neg, map_smul,
        map_smul, T_vac, prod_neg_one_vac, bosonFields]
      linear_combination (norm := module) -hκ • G (MultiHeisenbergVOA.J 0)
    · rw [ih, bosonFields]

end Even

variable {W : Type*} [AddCommGroup W] [Module F W] [VertexSuperAlgebra F W] {ε₁ ε₂ : Fˣ}

omit [Algebra ℚ F] in
/-- The truncation condition `σ₃ψ + h_b = 0` for the box `(0, 0, n)` and the level `ψ = -n/(ε₁ε₂)`. -/
theorem sigma₃_mul_add_bosonBox (ε₁ ε₂ : Fˣ) (n : ℕ) :
    sigma₃ (ε₁ : F) ε₂ * (n * level₃ ε₁ ε₂) + boxWeight (ε₁ : F) ε₂ ![0, 0, n] = 0 := by
  simp only [boxWeight, Matrix.cons_val, Nat.cast_zero, zero_mul, zero_add]
  linear_combination (n : F) * sigma₃_level₃ ε₁ ε₂

/-- **Several bosons of the third kind.** Let `ε₁`, `ε₂` be linearly independent over `ℚ`. Then `n` commuting currents
`j_i` of the level `-1/(ε₁ε₂)` in a vertex superalgebra `W` define a homomorphism from `W_{1+∞}` with `ψ = -n/(ε₁ε₂)` to
the even part of `W`. It maps the generators to `bosonFields`. Its kernel contains the ideal of the box `(0, 0, n)`. -/
theorem exists_bosonFields_hom (hε : LinearIndependent ℚ ![(ε₁ : F), ε₂]) (n : ℕ) {j : Fin n → W}
    (hj : HasOPE (heisOPE fun _ => (level₃ ε₁ ε₂ : F)) j) {ψ : F} (hψ : ψ = n * level₃ ε₁ ε₂) :
    ∃ f : VertexAlgHom F (W1Inf F ε₁ ε₂ ψ) (evenPart F W).carrier,
      (∀ m, (f (gen (ε₁ : F) ε₂ _ m)).1 = bosonFields ((ε₁ : F) * ε₂) (eps₃ (ε₁ : F) ε₂) n j m) ∧
        boxIdeal hε ψ ![0, 0, n] ≤ LinearMap.ker f.toLinearMap := by
  subst hψ
  have hj₀ : ∀ i, j i ∈ (evenPart F W).carrier := fun i => mem_evenPart.mpr
    (proj_eq_zero_of_homog (q := .even) (by decide) (hj.homog i))
  obtain ⟨G, hG⟩ := exists_heisenberg_hom (κ := (level₃ ε₁ ε₂ : F))
    (j := fun i => (⟨j i, hj₀ i⟩ : (evenPart F W).carrier)) fun i i' k => Subtype.ext <| by
      change prod (𝕜 := F) (k : ℤ) (j i) (j i') = (if k = 1 ∧ i = i' then level₃ ε₁ ε₂ else 0) • vac (𝕜 := F)
      rcases k with _ | _ | k
      · exact (hj.zero i i').trans (by simp [heisOPE])
      · exact (hj.one i i').trans (by simp [heisOPE])
      · exact (hj.ge_two i i' _ (by push_cast; omega)).trans (by simp)
  refine ⟨G.comp (toBosons₃ ε₁ ε₂ n), fun m => ?_, ker_toBosons₃ ε₁ ε₂ hε n ▸ LinearMap.ker_le_ker_comp _ _⟩
  have h1 : G (toFock ε₁ ε₂ n (gen (ε₁ : F) ε₂ _ m)) = _ :=
    (congrArg G (toFock_gen ε₁ ε₂ n m)).trans (hom_miura (mul_level₃ ε₁ ε₂) G m)
  refine (congrArg Subtype.val h1).trans ?_
  refine (map_bosonFields (isSemilinearHom_of_hom (evenPart F W).valHom) _ _ n _ m).trans ?_
  simp only [hG]
  rfl

end Hom

end W1Infinity.BRST.LevelLimit
