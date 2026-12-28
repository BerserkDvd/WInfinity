module

public import W1Infinity.Corner
public import W1Infinity.NullVectors
public import W1Infinity.Scaling
public import W1Infinity.Truncation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Isomorphisms between simple quotients

Over a field the null vectors of `W_{1+∞}` form the largest proper ideal, so every isomorphism between two algebras
`W_{1+∞}` descends to their simple quotients (`simpleQuotientEquiv`).

In the parametrization `(ε₁, ε₂, ε₃) = (-g, g+1, -1)`, `ψ = λ/(g(g+1))`, with `g ≠ 0, -1`, one has `λ = -ε₁ε₂ψ`. The
exchange of `ε₂` and `ε₃`, followed by the rescaling of the parameters by `-1/(1+g)`, which restores `ε₃ = -1`, becomes
the involution `(g, λ) ↦ (-g/(1+g), -λ/(1+g))` (`nonempty_equiv_neg_div_add_one`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

/-! ### Quotients by corresponding ideals -/

section General

variable {R V W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]
  [AddCommGroup W] [Module R W] [VertexAlgebra R W]

/-- An isomorphism descends to the quotients by corresponding ideals. -/
def VertexIdeal.quotEquiv (I : VertexIdeal R V) (J : VertexIdeal R W) (e : VertexAlgEquiv R V W)
    (h : ∀ x, x ∈ I.carrier ↔ e x ∈ J.carrier) : VertexAlgEquiv R I.Quotient J.Quotient where
  toLinearEquiv := Submodule.Quotient.equiv I.carrier J.carrier e.toLinearEquiv (by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (h x).mp hx
    · intro hy
      exact ⟨e.symm y, (h _).mpr (by rw [VertexAlgEquiv.apply_symm_apply]; exact hy),
        VertexAlgEquiv.apply_symm_apply e y⟩)
  map_vac' := congrArg J.proj e.map_vac'
  map_prod' n a b := by
    obtain ⟨x, rfl⟩ := I.proj_surjective a
    obtain ⟨y, rfl⟩ := I.proj_surjective b
    exact congrArg J.proj (e.map_prod' n x y)

theorem VertexIdeal.quotEquiv_quot (I : VertexIdeal R V) (J : VertexIdeal R W) (e : VertexAlgEquiv R V W)
    (h : ∀ x, x ∈ I.carrier ↔ e x ∈ J.carrier) (x : V) : I.quotEquiv J e h (I.quot x) = J.quot (e x) := rfl

/-- Composition of isomorphisms. -/
def VertexAlgEquiv.trans {U : Type*} [AddCommGroup U] [Module R U] [VertexAlgebra R U]
    (e : VertexAlgEquiv R V W) (f : VertexAlgEquiv R W U) : VertexAlgEquiv R V U where
  toLinearEquiv := e.toLinearEquiv.trans f.toLinearEquiv
  map_vac' := (congrArg f.toLinearEquiv e.map_vac').trans f.map_vac'
  map_prod' n a b := (congrArg f.toLinearEquiv (e.map_prod' n a b)).trans (f.map_prod' n _ _)

theorem VertexAlgEquiv.trans_apply {U : Type*} [AddCommGroup U] [Module R U] [VertexAlgebra R U]
    (e : VertexAlgEquiv R V W) (f : VertexAlgEquiv R W U) (x : V) : e.trans f x = f (e x) := rfl

end General

/-! ### Simple quotients -/

namespace W1Inf

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ ε₁' ε₂' ψ' : K}

theorem mem_rad_of_equiv (e : VertexAlgEquiv K (W1Inf K ε₁ ε₂ ψ) (W1Inf K ε₁' ε₂' ψ')) {x : W1Inf K ε₁ ε₂ ψ}
    (hx : e x ∈ rad (vacCoeff K ε₁' ε₂' ψ')) : x ∈ rad (vacCoeff K ε₁ ε₂ ψ) := by
  have hI : IsIdeal ((rad (vacCoeff K ε₁' ε₂' ψ')).comap e.hom.toLinearMap) := fun a n y hy => by
    change e.hom (prod (𝕜 := K) n a y) ∈ rad _
    rw [VertexAlgHom.map_prod]
    exact prod_mem_rad_left hy _ _
  refine hI.le_rad (fun h => ?_) hx
  have h1 : e.hom (vac (𝕜 := K)) ∈ rad (vacCoeff K ε₁' ε₂' ψ') := h
  rw [VertexAlgHom.map_vac] at h1
  exact vac_notMem_rad h1

/-- Isomorphisms preserve null vectors. -/
theorem mem_rad_iff_equiv (e : VertexAlgEquiv K (W1Inf K ε₁ ε₂ ψ) (W1Inf K ε₁' ε₂' ψ')) (x : W1Inf K ε₁ ε₂ ψ) :
    x ∈ rad (vacCoeff K ε₁ ε₂ ψ) ↔ e x ∈ rad (vacCoeff K ε₁' ε₂' ψ') :=
  ⟨fun hx => mem_rad_of_equiv e.symm (by rwa [VertexAlgEquiv.symm_apply_apply]), mem_rad_of_equiv e⟩

/-- **Isomorphisms between algebras `W_{1+∞}` descend to the simple quotients.** -/
def simpleQuotientEquiv (e : VertexAlgEquiv K (W1Inf K ε₁ ε₂ ψ) (W1Inf K ε₁' ε₂' ψ')) :
    VertexAlgEquiv K (SimpleQuotient K ε₁ ε₂ ψ) (SimpleQuotient K ε₁' ε₂' ψ') :=
  VertexIdeal.quotEquiv _ _ e (mem_rad_iff_equiv e)

theorem simpleQuotientEquiv_apply (e : VertexAlgEquiv K (W1Inf K ε₁ ε₂ ψ) (W1Inf K ε₁' ε₂' ψ'))
    (x : W1Inf K ε₁ ε₂ ψ) : simpleQuotientEquiv e (toSimpleQuotient K ε₁ ε₂ ψ x) =
      toSimpleQuotient K ε₁' ε₂' ψ' (e x) := rfl

section Generated

variable {W : Type*} [AddCommGroup W] [Module K W] [VertexAlgebra K W] {ω : W →ₗ[K] K} {t t' : ℕ → W}

/-- Two families of fields generate isomorphic algebras, up to null vectors for the functional `ω`. -/
def GenerateIsomorphic (ω : W →ₗ[K] K) (t t' : ℕ → W) : Prop :=
  ∃ (h : ∀ w, (ω.comp (generated K t).carrier.subtype) (T (𝕜 := K) w) = 0)
    (h' : ∀ w, (ω.comp (generated K t').carrier.subtype) (T (𝕜 := K) w) = 0),
    Nonempty (VertexAlgEquiv K (NullQuotient h) (NullQuotient h'))

/-- Families that generate simple quotients of isomorphic algebras `W_{1+∞}` generate isomorphic algebras. -/
theorem GeneratesSimpleQuotient.isomorphic (h : GeneratesSimpleQuotient ε₁ ε₂ ψ ω t)
    (h' : GeneratesSimpleQuotient ε₁' ε₂' ψ' ω t')
    (e : Nonempty (VertexAlgEquiv K (W1Inf K ε₁ ε₂ ψ) (W1Inf K ε₁' ε₂' ψ'))) : GenerateIsomorphic ω t t' := by
  obtain ⟨h₁, e₁, -⟩ := h
  obtain ⟨h₂, e₂, -⟩ := h'
  obtain ⟨e⟩ := e
  exact ⟨h₁, h₂, ⟨(e₁.symm.trans (simpleQuotientEquiv e)).trans e₂⟩⟩

end Generated

/-! ### Truncations -/

/-- For invertible `ε₁, ε₂` and `λ₃ = -ε₁ε₂ψ = N` the generators `u_s` with `s > N` are null vectors. -/
theorem gen_mem_rad_of_truncation {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₂ : Rˣ) {N s : ℕ} (hs : N ≤ s) :
    gen (ε₁ : R) ε₂ (N * level₃ ε₁ ε₂) s ∈ rad (vacCoeff R (ε₁ : R) ε₂ (N * level₃ ε₁ ε₂)) := fun b n => by
  rw [← counit_toFock, VertexAlgHom.map_prod, toFock_gen_eq_zero ε₁ ε₂ N hs, map_zero, map_zero]

/-- **If `ε₁, ε₂ ≠ 0` and `λ₃ = -ε₁ε₂ψ` is an integer `N ≥ 0`, the algebra `W_{1+∞}` is not simple.** -/
theorem not_isSimple_of_truncation (ε₁ ε₂ : Kˣ) (N : ℕ) : ¬ IsSimple K (ε₁ : K) ε₂ (N * level₃ ε₁ ε₂) :=
  fun h => by
    have h1 := isSimple_iff.mp h _ (gen_mem_rad_of_truncation ε₁ ε₂ (le_refl N))
    have h2 := congrArg (fun x => x.coeff (Finsupp.single (N, 0) 1)) h1
    rw [gen_eq_basis, coeff_basis, Finsupp.single_eq_same] at h2
    exact one_ne_zero h2

/-! ### Triality -/

/-- **Triality in the parametrization by `(g, λ)`.** The algebras `W_{1+∞}` at `(-g, g+1, λ/(g(g+1)))` for `(g, λ)`
and for `(-g/(1+g), -λ/(1+g))` are isomorphic. -/
theorem nonempty_equiv_neg_div_add_one {g : K} (hg : g ≠ 0) (hg1 : g + 1 ≠ 0) (lam : K) :
    Nonempty (VertexAlgEquiv K
      (W1Inf K (-(-g / (g + 1))) (-g / (g + 1) + 1) (-lam / (g + 1) / (-g / (g + 1) * (-g / (g + 1) + 1))))
      (W1Inf K (-g) (g + 1) (lam / (g * (g + 1))))) := by
  let u : Kˣ := Units.mk0 (-1 / (g + 1)) (div_ne_zero (neg_ne_zero.mpr one_ne_zero) hg1)
  have hu : (u : K) = -1 / (g + 1) := rfl
  have e0 : -g / (g + 1) + 1 = 1 / (g + 1) := by
    rw [div_add_one hg1]; congr 1; ring
  have h1 : -(-g / (g + 1)) = (u : K) * -g := by rw [hu]; ring
  have h2 : -g / (g + 1) + 1 = (u : K) * -1 := by rw [e0, hu]; ring
  have h3 : lam / (g * (g + 1)) =
      (u : K) ^ 2 * (-lam / (g + 1) / (-g / (g + 1) * (-g / (g + 1) + 1))) := by
    rw [e0, hu]; field_simp
  rw [h3]
  generalize -lam / (g + 1) / (-g / (g + 1) * (-g / (g + 1) + 1)) = χ
  rw [h1, h2]
  have hsum : ∑ i, (![-g, g + 1, -1] : Fin 3 → K) i = 0 := by
    rw [Fin.sum_univ_three]
    change -g + (g + 1) + -1 = 0
    ring
  exact ⟨(scaling (-g) (-1) χ u).trans (triality ![-g, g + 1, -1] hsum (Equiv.swap 1 2) ((u : K) ^ 2 * χ))⟩

end W1Inf

end W1Infinity
