module

public import W1Infinity.VertexAlgebra.Commutant
public import W1Infinity.Correlators.Reconstruction

import Mathlib.Tactic.Ring

/-!
# Fields whose modes have adjoints

Let `B` be a bilinear form on a vertex algebra. A vector `v` *has adjoint modes of spin `s`* if
`B(v₍ₙ₎x, y) = B(x, v₍₂ₛ₋₂₋ₙ₎y)` for all `n`, `x`, `y`. This is the rule for a primary field of weight `s` and a
contravariant form. The normally ordered product of two commuting fields with adjoint modes has adjoint modes
(`HasAdjoint.mul`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

/-! ### Sums over the integers -/

section Cut

variable {M : Type*} [AddCommGroup M] {f : ℤ → M}

private theorem cut_step {A C : ℤ} (hA : ∀ k < A, f k = 0) (hC : ∀ k, C < k → f k = 0) (a : ℤ) :
    finiteSum (fun j : ℕ => f (a + j)) + finiteSum (fun j : ℕ => f (a - 1 - j)) =
      finiteSum (fun j : ℕ => f (a + 1 + j)) + finiteSum (fun j : ℕ => f (a + 1 - 1 - j)) := by
  have h1 : finiteSum (fun j : ℕ => f (a + j)) = f a + finiteSum fun j : ℕ => f (a + 1 + j) := by
    have e1 : ∀ j : ℕ, (C - a).toNat + 1 ≤ j → f (a + 1 + j) = 0 := fun j hj => hC _ (by omega)
    have e2 : ∀ j : ℕ, (C - a).toNat + 1 + 1 ≤ j → f (a + j) = 0 := fun j hj => hC _ (by omega)
    rw [finiteSum_eq_sum_range e1, finiteSum_eq_sum_range e2, Finset.sum_range_succ', add_comm]
    congr 1
    · rw [Nat.cast_zero, add_zero]
    · refine Finset.sum_congr rfl fun j _ => ?_
      congr 1; push_cast; ring
  have h2 : finiteSum (fun j : ℕ => f (a + 1 - 1 - j)) = f a + finiteSum fun j : ℕ => f (a - 1 - j) := by
    have e1 : ∀ j : ℕ, (a - A).toNat + 1 ≤ j → f (a - 1 - j) = 0 := fun j hj => hA _ (by omega)
    have e2 : ∀ j : ℕ, (a - A).toNat + 1 + 1 ≤ j → f (a + 1 - 1 - j) = 0 := fun j hj => hA _ (by omega)
    rw [finiteSum_eq_sum_range e1, finiteSum_eq_sum_range e2, Finset.sum_range_succ', add_comm]
    congr 1
    · congr 1; push_cast; ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      congr 1; push_cast; ring
  rw [h1, h2]
  abel

/-- A finite sum over the integers may be cut at any point. -/
theorem finiteSum_cut {A C : ℤ} (hA : ∀ k < A, f k = 0) (hC : ∀ k, C < k → f k = 0) (a b : ℤ) :
    finiteSum (fun j : ℕ => f (a + j)) + finiteSum (fun j : ℕ => f (a - 1 - j)) =
      finiteSum (fun j : ℕ => f (b + j)) + finiteSum (fun j : ℕ => f (b - 1 - j)) := by
  have key : ∀ a : ℤ, finiteSum (fun j : ℕ => f (a + j)) + finiteSum (fun j : ℕ => f (a - 1 - j)) =
      finiteSum (fun j : ℕ => f (0 + j)) + finiteSum (fun j : ℕ => f (0 - 1 - j)) := fun a => by
    induction a using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [← ih]; exact (cut_step hA hC _).symm
    | pred i ih =>
      rw [← ih]
      have h := cut_step hA hC (-(i : ℤ) - 1)
      rw [sub_add_cancel] at h
      exact h
  rw [key a, key b]

end Cut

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

/-- The elementary symmetric polynomials in the fields of a list, with normally ordered products and a factor `p` for
each field. -/
def esymField (p : R) : List V → ℕ → V
  | _, 0 => vac (𝕜 := R)
  | [], _ + 1 => 0
  | a :: l, s + 1 => p • prod (𝕜 := R) (-1) a (esymField p l s) + esymField p l (s + 1)

theorem esymField_zero (p : R) (l : List V) : esymField p l 0 = vac (𝕜 := R) := by cases l <;> rfl

theorem esymField_mem_commutant (p : R) {a : V} : ∀ {l : List V},
    (∀ b ∈ l, ∀ k : ℕ, prod (𝕜 := R) (k : ℤ) a b = 0) → ∀ s, esymField p l s ∈ (commutantOf R a).carrier
  | l, _, 0 => by rw [esymField_zero]; exact (commutantOf R a).vac_mem'
  | [], _, _ + 1 => zero_mem _
  | b :: l, h, s + 1 => by
    have hl := fun c hc => h c (List.mem_cons_of_mem b hc)
    exact add_mem (Submodule.smul_mem _ _ ((commutantOf R a).prod_mem' _ (h b List.mem_cons_self)
      (esymField_mem_commutant p hl s))) (esymField_mem_commutant p hl (s + 1))

/-- Elementary symmetric polynomials in commuting fields of spin one have adjoint modes. -/
theorem HasAdjoint.esymField (p : R) {B : V →ₗ[R] V →ₗ[R] R} : ∀ {l : List V},
    (∀ a ∈ l, HasAdjoint B a 1) → l.Pairwise (fun a b => ∀ k : ℕ, prod (𝕜 := R) (k : ℤ) a b = 0) →
    ∀ s : ℕ, HasAdjoint B (W1Infinity.esymField p l s) s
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

theorem map_esymField {W : Type*} [AddCommGroup W] [Module R W] [VertexAlgebra R W] (φ : VertexAlgHom R V W)
    (p : R) : ∀ (l : List V) (s : ℕ), φ (esymField p l s) = esymField p (l.map φ) s
  | l, 0 => by rw [esymField_zero, esymField_zero, VertexAlgHom.map_vac]
  | [], _ + 1 => map_zero φ
  | a :: l, s + 1 => by
    rw [List.map_cons, esymField, esymField, map_add, map_smul, VertexAlgHom.map_prod, map_esymField φ p l,
      map_esymField φ p l]

end Esymm

end W1Infinity
