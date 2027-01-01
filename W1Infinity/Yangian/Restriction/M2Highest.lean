module

public import W1Infinity.Yangian.Cuts.CentralPolynomial
public import W1Infinity.Yangian.Restriction.HighestDescent
import Mathlib.Algebra.Polynomial.Monomial

/-!
# Highest weights of the abstract M2 algebra

At a specified level z evaluate the polynomial variable at minus z. This
provides coordinates on M2 for the lowering operators and the Cartan modes.
There is no restriction on the positive-index weights. Their values determine
the annihilator of the highest vector, and conversely.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted

open VertexAlgebraTools AffineYangian Polynomial

section Evaluation

variable {R : Type*} [CommRing R] [Algebra ℚ R] {s p : R}

omit [Algebra ℚ R] in
/-- Evaluation of the central variable at minus the prescribed level. -/
def polynomialAt (s p z : R) : Polynomial (M2 s p) →ₐ[R] M2 s p where
  toRingHom := eval₂RingHom' (RingHom.id _) (algebraMap R _ (-z))
    (fun x => (show Commute _ x from Algebra.commutes _ _).symm)
  commutes' r := by
    rw [Polynomial.algebraMap_apply]
    exact eval₂_C _ _

variable (hi : Function.Bijective (centralEvaluation s p)) (z : R)

/-- Specialization of the shifted algebra to the M2 algebra at level z. -/
def atLevel : shifted s p →ₐ[R] M2 s p :=
  (polynomialAt s p z).comp (AlgEquiv.ofBijective _ hi).symm.toAlgHom

/-- Evaluating the central polynomial realizes the fixed level. -/
theorem atLevel_evaluation (q : Polynomial (M2 s p)) :
    atLevel hi z (centralEvaluation s p q) = polynomialAt s p z q := by
  let e := AlgEquiv.ofBijective _ hi
  change polynomialAt s p z (e.symm (e q)) = _
  rw [e.symm_apply_apply]

/-- Evaluation retracts the M2 inclusion. -/
@[simp] theorem atLevel_intoShifted (x : M2 s p) : atLevel hi z (intoShifted s p x) = x := by
  rw [← centralEvaluation_C, atLevel_evaluation]
  exact eval₂_C _ _

/-- The central variable acts by the negative of the level. -/
@[simp] theorem atLevel_centralLetter :
    atLevel hi z (centralLetter s p) = algebraMap R _ (-z) := by
  rw [← centralEvaluation_X, atLevel_evaluation]
  exact eval₂_X _ _

/-- Every representation at scalar level restricts through this specialization. -/
theorem atLevel_factor {D : Type*} [Ring D] [Algebra R D]
    (ρ : AffineYangian s p →ₐ[R] D) (hz : ρ (psi s p 0) = algebraMap R D z) :
    (ρ.comp (m2ToYangian s p)).comp (atLevel hi z) = ρ.comp (shifted s p).val := by
  let f := (ρ.comp (m2ToYangian s p)).comp (atLevel hi z)
  let g := ρ.comp (shifted s p).val
  have h : (f.comp (centralEvaluation s p)).toRingHom = (g.comp (centralEvaluation s p)).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro x
      change f (centralEvaluation s p (C x)) = g (centralEvaluation s p (C x))
      rw [centralEvaluation_C]
      change ρ (m2ToYangian s p (atLevel hi z (intoShifted s p x))) = ρ (m2ToYangian s p x)
      rw [atLevel_intoShifted]
    · change f (centralEvaluation s p X) = g (centralEvaluation s p X)
      rw [centralEvaluation_X]
      change ρ (m2ToYangian s p (atLevel hi z (centralLetter s p))) = ρ (-psi s p 0)
      rw [atLevel_centralLetter, AlgHom.commutes, AlgHom.commutes, map_neg, map_neg, hz]
  apply AlgHom.ext
  intro x
  obtain ⟨q, rfl⟩ := hi.2 x
  exact DFunLike.congr_fun h q

end Evaluation

universe u

variable {K : Type u} [Field K] [Algebra ℚ K] {s p : K}
  (hi : Function.Bijective (centralEvaluation s p)) (z : K)
  {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- Prepend the level to the list of positive-index weights. -/
def levelSequence (w : ℕ → K) : ℕ → K
  | 0 => z
  | j+1 => w j

/-- Highest weights of M2 in the coordinates at level z, indexed from one. -/
def M2Highest (π : M2 s p →ₐ[K] Module.End K M) (w : ℕ → K) (v : M) : Prop :=
  SimpleHighest (π.comp (atLevel hi z)) (levelSequence z w) v

/-- Every sequence of positive-index weights gives a simple cyclic M2 module. -/
theorem exists_m2Highest (w : ℕ → K) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module K V)
      (π : M2 s p →ₐ[K] Module.End K V) (v : V), M2Highest hi z π w v ∧
      ∀ x, π x v ≠ 0 → ∃ y, π y (π x v) = v := by
  obtain ⟨V, _, _, ρ, v, hz, h, ret⟩ := exists_simpleHighest_all s p (levelSequence z w)
  refine ⟨V, _, _, ρ.comp (m2ToYangian s p), v, ?_, fun x hx => ret _ hx⟩
  rw [M2Highest, atLevel_factor hi z ρ hz]
  exact h

variable {hi z} {π : M2 s p →ₐ[K] Module.End K M} {τ : M2 s p →ₐ[K] Module.End K N}
  {w w' : ℕ → K} {v : M} {v' : N}

/-- The cyclic span for the abstract algebra is simple. -/
theorem M2Highest.returns (h : M2Highest hi z π w v) (x : M2 s p) (hx : π x v ≠ 0) :
    ∃ y, π y (π x v) = v := by
  unfold M2Highest at h
  have he : (π.comp (atLevel hi z)) (intoShifted s p x) = π x := by simp
  obtain ⟨y, hy⟩ := h.cyclic (intoShifted s p x) (by rwa [he])
  rw [he] at hy
  exact ⟨atLevel hi z y, hy⟩

/-- Two pointed simple cyclic spans have the same annihilator exactly for equal weights. -/
theorem M2Highest.annihilator_iff (h : M2Highest hi z π w v) (k : M2Highest hi z τ w' v') :
    (∀ x, π x v = 0 ↔ τ x v' = 0) ↔ w = w' := by
  unfold M2Highest at h k
  constructor
  · intro eq
    funext j
    let x := atLevel hi z (cartan s p (j+1))
    have h₁ : π x v = w j • v := h.weight (j+1)
    have h₂ : τ x v' = w' j • v' := k.weight (j+1)
    have h₃ := eq (x - algebraMap K _ (w j))
    simp only [map_sub, map_smul, map_one, Algebra.algebraMap_eq_smul_one, LinearMap.sub_apply,
      LinearMap.smul_apply, one_apply_eq_self, h₁, h₂, sub_eq_zero] at h₃
    exact smul_left_injective K k.ne (h₃.mp trivial).symm
  · rintro rfl x
    simpa only [AlgHom.comp_apply, atLevel_intoShifted] using h.annihilator_iff k (intoShifted s p x)

end W1Infinity.Yangian.Shifted
