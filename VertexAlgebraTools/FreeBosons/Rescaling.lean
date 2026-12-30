module

public import VertexAlgebraTools.FreeBosons.Definition
public import VertexAlgebraTools.Basic.Words

import Mathlib.Tactic.Ring

/-!
# Generation and rescaling of free bosons

The negative modes of the currents span the polynomial Fock space (`allWords_J`). They create vectors without a
component along the vacuum (`counit_create`). Rescaling all currents by `u` defines a homomorphism from level `κ` to
level `κ'` whenever `κ = u² κ'`. The scalar `u` can be a nonunit.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

variable {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] {L : ℕ}

/-- The `J_i` generate the Fock space. -/
theorem allWords_J (κ : 𝕜) :
    allWords 𝕜 (fun i : Fin L => FreeBosons.J (κ := κ) i) = ⊤ := by
  refine top_unique fun v _ => ?_
  rcases v with ⟨p⟩
  induction p using MvPolynomial.induction_on with
  | C c =>
    have h : (⟨MvPolynomial.C c⟩ : FreeBosons 𝕜 L κ) = c • vac (𝕜 := 𝕜) := by
      apply FreeBosons.ext
      rw [FreeBosons.smul_val, FreeBosons.vac_eq, FreeBosons.vac_val,
        Algebra.smul_def, mul_one]; rfl
    rw [h]; exact Submodule.smul_mem _ _ (vac_mem_allWords _)
  | add f g hf hg =>
    have h : (⟨f + g⟩ : FreeBosons 𝕜 L κ) = ⟨f⟩ + ⟨g⟩ := rfl
    rw [h]; exact add_mem (hf trivial) (hg trivial)
  | mul_X f p hf =>
    have h : (⟨f * MvPolynomial.X p⟩ : FreeBosons 𝕜 L κ) =
        prod (𝕜 := 𝕜) (-1 - (p.2 : ℤ)) (FreeBosons.J p.1) ⟨f⟩ := by
      apply FreeBosons.ext
      rw [FreeBosons.prod_J, FreeBosons.aMode_neg_val, mul_comm]
    rw [h]
    exact creation_mem_allWords (g := fun i : Fin L => FreeBosons.J (κ := κ) i) p.1 p.2
      (hf trivial)

/-- The creation operators of the currents create vectors without a component along the vacuum. -/
theorem counit_create {κ : 𝕜} (i : Fin L) (r : ℕ) (v : FreeBosons 𝕜 L κ) :
    FreeBosons.counit (prod (𝕜 := 𝕜) (-1 - (r : ℤ)) (FreeBosons.J i) v) = 0 := by
  rw [FreeBosons.prod_J, FreeBosons.counit_apply, FreeBosons.aMode_neg_val, map_mul,
    MvPolynomial.aeval_X, Pi.zero_apply, zero_mul]

/-- The substitution `X ↦ u X`. -/
def scalePoly (L : ℕ) (u : 𝕜) :
    MvPolynomial (Fin L × ℕ) 𝕜 →ₐ[𝕜] MvPolynomial (Fin L × ℕ) 𝕜 :=
  MvPolynomial.aeval fun p => MvPolynomial.C u * MvPolynomial.X p

omit [Algebra ℚ 𝕜] in
/-- Chain rule for a simultaneous rescaling of all generators. -/
theorem pderiv_scalePoly (u : 𝕜) (p : Fin L × ℕ) (f : MvPolynomial (Fin L × ℕ) 𝕜) :
    MvPolynomial.pderiv p (scalePoly L u f) =
      MvPolynomial.C u * scalePoly L u (MvPolynomial.pderiv p f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [scalePoly]
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg, mul_add]
  | mul_X f q hf =>
    rw [map_mul, MvPolynomial.pderiv_mul, hf, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul]
    have h1 : scalePoly L u (MvPolynomial.X q) = MvPolynomial.C u * MvPolynomial.X q := by
      simp [scalePoly]
    rw [h1, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X]
    by_cases hq : p = q
    · subst hq; simp only [Pi.single_eq_same, map_one]; ring
    · simp only [Pi.single_eq_of_ne (Ne.symm hq), map_zero]; ring

/-- The map `J_i ↦ u J_i` between Fock spaces of levels `κ` and `κ'`. -/
def scaleBoson (u κ κ' : 𝕜) : FreeBosons 𝕜 L κ →ₗ[𝕜] FreeBosons 𝕜 L κ' where
  toFun v := ⟨scalePoly L u v.val⟩
  map_add' v w := FreeBosons.ext (map_add _ v.val w.val)
  map_smul' c v := FreeBosons.ext (map_smul (scalePoly L u) c v.val)

omit [Algebra ℚ 𝕜] in
/-- On the underlying polynomial the map is simultaneous substitution. -/
@[simp] theorem scaleBoson_val (u κ κ' : 𝕜) (v : FreeBosons 𝕜 L κ) :
    (scaleBoson u κ κ' v).val = scalePoly L u v.val := rfl

variable {u κ κ' : 𝕜}

/-- Rescaling intertwines every mode when the levels satisfy the quadratic relation. -/
theorem scaleBoson_mode (hκ : κ = u ^ 2 * κ') (i : Fin L) (n : ℤ) (v : FreeBosons 𝕜 L κ) :
    scaleBoson u κ κ' (prod (𝕜 := 𝕜) n (FreeBosons.J i) v) =
      prod (𝕜 := 𝕜) n (u • FreeBosons.J i) (scaleBoson u κ κ' v) := by
  subst hκ
  rw [map_smul, LinearMap.smul_apply, FreeBosons.prod_J, FreeBosons.prod_J]
  apply FreeBosons.ext
  rcases lt_trichotomy n 0 with hn | hn | hn
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = -1 - (r : ℤ) := ⟨(-1 - n).toNat, by omega⟩
    rw [scaleBoson_val, FreeBosons.aMode_neg_val, map_mul, FreeBosons.smul_val,
      FreeBosons.aMode_neg_val, scaleBoson_val, MvPolynomial.smul_eq_C_mul]
    simp only [scalePoly, MvPolynomial.aeval_X]
    ring
  · subst hn
    simp
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = (r : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
    rw [scaleBoson_val, FreeBosons.aMode_pos_val, map_smul, FreeBosons.smul_val,
      FreeBosons.aMode_pos_val, scaleBoson_val, pderiv_scalePoly]
    simp only [MvPolynomial.smul_eq_C_mul, map_mul, map_pow]
    ring

/-- The quadratic relation makes the rescaling a vertex algebra homomorphism. -/
theorem scaleBoson_isVertexHom (hκ : κ = u ^ 2 * κ') :
    IsVertexHom (scaleBoson (L := L) u κ κ') :=
  isVertexHom_of_modes (allWords_J κ)
    (FreeBosons.ext (map_one (scalePoly L u))) (scaleBoson_mode hκ)

omit [Algebra ℚ 𝕜] in
/-- Rescaling commutes with the shift of indices that adds a boson on the left. -/
theorem scaleBoson_embedSucc_val (v : MvPolynomial (Fin L × ℕ) 𝕜) :
    scalePoly (L + 1) u (MvPolynomial.rename (fun p : Fin L × ℕ => (p.1.succ, p.2)) v) =
      MvPolynomial.rename (fun p : Fin L × ℕ => (p.1.succ, p.2)) (scalePoly L u v) := by
  have h : (scalePoly (L + 1) u).comp
      (MvPolynomial.rename (fun p : Fin L × ℕ => (p.1.succ, p.2))) =
      (MvPolynomial.rename (fun p : Fin L × ℕ => (p.1.succ, p.2))).comp (scalePoly L u) := by
    apply MvPolynomial.algHom_ext
    intro p
    simp [scalePoly]
  exact AlgHom.congr_fun h v

end VertexAlgebraTools
