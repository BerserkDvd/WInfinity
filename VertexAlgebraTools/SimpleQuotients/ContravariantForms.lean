module

public import VertexAlgebraTools.Constructions.SymmetricFields
public import VertexAlgebraTools.Constructions.Generators
public import VertexAlgebraTools.SimpleQuotients.NullVectors

import Mathlib.Tactic.Ring

/-!
# Fields whose modes have adjoints

Let `B` be a bilinear form on a vertex algebra. A vector `v` *has adjoint modes of spin `s`* (`HasAdjoint B v s`) if
`B(v₍ₙ₎x, y) = B(x, v₍₂ₛ₋₂₋ₙ₎y)` for all `n`, `x`, `y`. Up to the sign `(-1)^s`, which depends on the convention, this
is the rule for a quasi-primary vector `v` of weight `s` and an invariant bilinear form.

* `HasAdjoint.mul`: the normally ordered product of two commuting fields with adjoint modes has adjoint modes, and the
  spins are added.
* `form_eq_zero_of_mem_rad`: let `φ : V → W` be a homomorphism, `χ` a linear functional on `V`, and `B` a form on `W`
  with `B(|0⟩, φ(y)) = χ(y)`. If the images of generators of `V` have adjoint modes, then the images of the null vectors
  of `χ` are orthogonal to the image of `V`.
* `HasAdjoint.esymField`: the elementary symmetric polynomial of degree `s` in fields that commute with each other and
  have adjoint modes of spin one has adjoint modes of spin `s` (see `VertexAlgebraTools.Constructions.SymmetricFields`).

This file does not construct a form `B`.

*Sources.* I. B. Frenkel, Y.-Z. Huang and J. Lepowsky, *On axiomatic approaches to vertex operator algebras and
modules*, Mem. Amer. Math. Soc. 104, no. 494 (1993), sections 5.2 and 5.3. For a quasi-primary vector `v` of weight `s`
the adjoint of `v₍ₙ₎` in this sense is `(-1)^s v₍₂ₛ₋₂₋ₙ₎`, see (15) of M. P. Tuite and M. Welby, arXiv:1911.06596. The
sign is omitted here.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

/-! ### Adjoint modes -/

section Adjoint

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]
  {B : V →ₗ[R] V →ₗ[R] R} {v w : V} {s t : ℤ}

/-- The modes of `v` have adjoints for the form `B`: `B(v₍ₙ₎x, y) = B(x, v₍₂ₛ₋₂₋ₙ₎y)`. -/
def HasAdjoint (B : V →ₗ[R] V →ₗ[R] R) (v : V) (s : ℤ) : Prop :=
  ∀ (n : ℤ) (x y : V), B (prod (𝕜 := R) n v x) y = B x (prod (𝕜 := R) (2 * s - 2 - n) v y)

theorem HasAdjoint.vac (B : V →ₗ[R] V →ₗ[R] R) : HasAdjoint B (VertexSuperAlgebra.vac (𝕜 := R)) 0 :=
  fun n x y => by
    by_cases hn : n = -1
    · subst hn; rw [vac_neg_one]; norm_num [vac_neg_one]
    · rw [vac_prod_ne n x hn, vac_prod_ne _ y (by omega), map_zero, map_zero, LinearMap.zero_apply]

theorem HasAdjoint.zero (B : V →ₗ[R] V →ₗ[R] R) (s : ℤ) : HasAdjoint B 0 s := fun n x y => by
  rw [map_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero, map_zero, LinearMap.zero_apply]

theorem HasAdjoint.add (hv : HasAdjoint B v s) (hw : HasAdjoint B w s) : HasAdjoint B (v + w) s :=
  fun n x y => by
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, map_add, LinearMap.add_apply, hv, hw]

theorem HasAdjoint.smul (c : R) (hv : HasAdjoint B v s) : HasAdjoint B (c • v) s := fun n x y => by
  rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul, LinearMap.smul_apply, hv]

/-- **The normally ordered product of commuting fields with adjoint modes has adjoint modes.** -/
theorem HasAdjoint.mul (hv : HasAdjoint B v s) (hw : HasAdjoint B w t)
    (hc : ∀ k : ℕ, prod (𝕜 := R) (k : ℤ) v w = 0) :
    HasAdjoint B (prod (𝕜 := R) (-1) v w) (s + t) := fun n x y => by
  let f : ℤ → R := fun k => B x (prod (𝕜 := R) k v (prod (𝕜 := R) (2 * (s + t) - 2 - n - 1 - k) w y))
  obtain ⟨Mv, hMv⟩ := truncation (𝕜 := R) v y
  obtain ⟨Mw, hMw⟩ := truncation (𝕜 := R) w y
  have hA : ∀ k < 2 * (s + t) - 2 - n - 1 - Mw, f k = 0 := fun k hk => by
    change B x (prod (𝕜 := R) k v (prod (𝕜 := R) _ w y)) = 0
    rw [hMw _ (by omega), map_zero, map_zero]
  have hC : ∀ k, (Mv : ℤ) < k → f k = 0 := fun k hk => by
    change B x (prod (𝕜 := R) k v (prod (𝕜 := R) _ w y)) = 0
    rw [modes_comm hc, hMv _ hk.le, map_zero, map_zero]
  have e : ∀ {u u' : V} {a b a' b' : ℤ}, a = a' → b = b' →
      B x (prod (𝕜 := R) a u (prod (𝕜 := R) b u' y)) = B x (prod (𝕜 := R) a' u (prod (𝕜 := R) b' u' y)) := by
    rintro u u' a b _ _ rfl rfl; rfl
  -- eventual vanishing of the two halves
  have hf1 : ∀ a : ℤ, ∃ N : ℕ, ∀ j : ℕ, N ≤ j → f (a + j) = 0 := fun a =>
    ⟨(Mv - a).toNat + 1, fun j hj => hC _ (by omega)⟩
  have hf2 : ∀ a : ℤ, ∃ N : ℕ, ∀ j : ℕ, N ≤ j → f (a - 1 - j) = 0 := fun a =>
    ⟨(a - (2 * (s + t) - 2 - n - 1 - Mw)).toNat + 1, fun j hj => hA _ (by omega)⟩
  -- the left side, cut at `2s - 1`
  have hL : B (prod (𝕜 := R) n (prod (𝕜 := R) (-1) v w) x) y =
      finiteSum (fun j : ℕ => f (2 * s - 1 + j)) + finiteSum (fun j : ℕ => f (2 * s - 1 - 1 - j)) := by
    obtain ⟨Nv, hNv⟩ := truncation (𝕜 := R) v x
    obtain ⟨Nw, hNw⟩ := truncation (𝕜 := R) w x
    rw [normal_formula, ← LinearMap.flip_apply B, map_finiteSum_add (B.flip y)
      ⟨Nv + (Nw - n).toNat, fun j hj => by
        rw [hNw _ (by omega), hNv _ (by omega), map_zero, map_zero, add_zero]⟩,
      ← finiteSum_add (hf1 _) (hf2 _)]
    refine finiteSum_congr fun j => ?_
    rw [map_add, LinearMap.flip_apply, LinearMap.flip_apply, hv, hw, hw, hv]
    change _ = B x (prod (𝕜 := R) _ v (prod (𝕜 := R) _ w y)) + B x (prod (𝕜 := R) _ v (prod (𝕜 := R) _ w y))
    rw [modes_comm hc (2 * s - 1 + j)]
    exact congrArg₂ (· + ·) (e (by ring) (by ring)) (e (by ring) (by ring))
  -- the right side, cut at `0`
  have hR : B x (prod (𝕜 := R) (2 * (s + t) - 2 - n) (prod (𝕜 := R) (-1) v w) y) =
      finiteSum (fun j : ℕ => f (0 + j)) + finiteSum (fun j : ℕ => f (0 - 1 - j)) := by
    rw [normal_formula, map_finiteSum_add (B x)
      ⟨Mv + (Mw - (2 * (s + t) - 2 - n)).toNat, fun j hj => by
        rw [hMw _ (by omega), hMv _ (by omega), map_zero, map_zero, add_zero]⟩,
      ← finiteSum_add (hf1 _) (hf2 _)]
    refine finiteSum_congr fun j => ?_
    rw [map_add, add_comm]
    change _ = B x (prod (𝕜 := R) _ v (prod (𝕜 := R) _ w y)) + B x (prod (𝕜 := R) _ v (prod (𝕜 := R) _ w y))
    rw [modes_comm hc (0 + (j : ℤ))]
    exact congrArg₂ (· + ·) (e (by ring) (by ring)) (e (by ring) (by ring))
  rw [hL, hR]
  exact finiteSum_cut hA hC _ _

end Adjoint

/-! ### Null vectors and contravariant forms -/

section Null

variable {R V W ι : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]
  [AddCommGroup W] [Module R W] [VertexAlgebra R W]

/-- Let `φ : V → W` be a homomorphism and `B` a form on `W` with `B(|0⟩, φ y) = χ(y)`, and suppose that the images of
generators of `V` have adjoint modes. Then the images of null vectors are orthogonal to the image of `V`. -/
theorem form_eq_zero_of_mem_rad (φ : VertexAlgHom R V W) {B : W →ₗ[R] W →ₗ[R] R} {χ : V →ₗ[R] R}
    (hB : ∀ y, B (vac (𝕜 := R)) (φ y) = χ y) {g : ι → V} {s : ι → ℤ}
    (hg : vertexClosure R (Set.range g) = ⊤) (hs : ∀ i, HasAdjoint B (φ (g i)) (s i)) {y : V}
    (hy : y ∈ rad χ) (x : V) : B (φ x) (φ y) = 0 := by
  let M : Submodule R V :=
    { carrier := {x | ∀ y ∈ rad χ, B (φ x) (φ y) = 0}
      add_mem' := fun hx hx' y hy => by
        rw [map_add, map_add, LinearMap.add_apply, hx y hy, hx' y hy, add_zero]
      zero_mem' := fun y _ => by rw [map_zero, map_zero, LinearMap.zero_apply]
      smul_mem' := fun c x hx y hy => by
        rw [map_smul, map_smul, LinearMap.smul_apply, hx y hy, smul_zero] }
  have hM : vertexClosure R (Set.range g) ≤ M := by
    refine vertexClosure_le_of_modes (fun y hy => ?_) fun i n x hx y hy => ?_
    · rw [VertexAlgHom.map_vac, hB]; exact apply_eq_zero_of_mem_rad hy
    · rw [VertexAlgHom.map_prod, hs, ← VertexAlgHom.map_prod]
      exact hx _ (prod_mem_rad_left hy _ _)
  exact hM (hg ▸ Submodule.mem_top) y hy

end Null

/-! ### Elementary symmetric fields -/

section Esymm

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]

/-- Elementary symmetric polynomials in commuting fields of spin one have adjoint modes. -/
theorem HasAdjoint.esymField (p : R) {B : V →ₗ[R] V →ₗ[R] R} : ∀ {l : List V},
    (∀ a ∈ l, HasAdjoint B a 1) → l.Pairwise (fun a b => ∀ k : ℕ, prod (𝕜 := R) (k : ℤ) a b = 0) →
    ∀ s : ℕ, HasAdjoint B (VertexAlgebraTools.esymField p l s) s
  | l, _, _, 0 => by rw [esymField_zero, Nat.cast_zero]; exact HasAdjoint.vac B
  | [], _, _, _ + 1 => HasAdjoint.zero B _
  | a :: l, h, hc, s + 1 => by
    have hl := fun c hc => h c (List.mem_cons_of_mem a hc)
    obtain ⟨hc1, hc2⟩ := List.pairwise_cons.mp hc
    have h1 := ((h a List.mem_cons_self).mul (HasAdjoint.esymField p hl hc2 s)
      (esymField_mem_commutant p hc1 s)).smul p
    have h2 := HasAdjoint.esymField p hl hc2 (s + 1)
    have e : ((s + 1 : ℕ) : ℤ) = 1 + s := by push_cast; ring
    rw [e] at h2 ⊢
    exact h1.add h2

end Esymm

end VertexAlgebraTools
