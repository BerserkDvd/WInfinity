module

public import W1Infinity.Correlators.Series
public import W1Infinity.VertexAlgebra.Tensor

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Correlators of vertex algebras

Let `ε : V → R` be a linear functional on a vertex algebra, `v ∈ V`, and `b₀, …, b_{n-1} ∈ V`. The correlator

`cor ε b v = ε(b_{n-1}(x_{n-1}) ⋯ b₁(x₁) b₀(x₀) v)`

is computed from the modes `b(x) = ∑ₘ b₍ₘ₎ x^{-m-1}`. It is an iterated Laurent series in the region
`|x₀| < |x₁| < ⋯`: the coefficient of `∏ xᵢ^{eᵢ}` is `ε(b_{n-1}₍₋₁₋ₑ₎ ⋯ b₀₍₋₁₋ₑ₎ v)` (`coeff_cor`).

Correlators are multilinear in the fields, a derivative of a field is a derivative of the correlator
(`cor_T`), homomorphisms preserve them (`cor_hom`), and correlators in a tensor product factorize
(`cor_tensor`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA VertexSuperAlgebra
open scoped TensorProduct
open Ser

universe u v w

variable {R : Type u} [CommRing R] [Algebra ℚ R]

section Definition

variable {V : Type v} [AddCommGroup V] [Module R V] [VertexAlgebra R V] (ε : V →ₗ[R] R)

/-- The correlator `ε(b_{n-1}(x_{n-1}) ⋯ b₀(x₀) v)`. -/
def cor : ∀ {n : ℕ}, (Fin n → V) → V →+ Ser R n
  | 0, _ => ε.toAddMonoidHom
  | n + 1, b =>
    { toFun := fun v => (out n).symm (HahnSeries.ofSuppBddBelow
        (fun e : ℤ => cor (Fin.tail b) (prod (𝕜 := R) (-1 - e) (b 0) v)) (by
          obtain ⟨M, hM⟩ := truncation (𝕜 := R) (b 0) v
          refine ⟨-(M : ℤ), fun e he => ?_⟩
          by_contra h
          exact he (by
            change cor (Fin.tail b) (prod (𝕜 := R) (-1 - e) (b 0) v) = 0
            rw [hM _ (by omega), map_zero])))
      map_zero' := ext_head fun e => by
        change cor (Fin.tail b) (prod (𝕜 := R) (-1 - e) (b 0) 0) = _
        rw [map_zero, map_zero, head_zero]
      map_add' := fun v w => ext_head fun e => by
        rw [head_add]
        change cor (Fin.tail b) (prod (𝕜 := R) (-1 - e) (b 0) (v + w)) = _
        rw [map_add, map_add]
        rfl }

theorem cor_zero (b : Fin 0 → V) (v : V) : cor ε b v = ε v := rfl

theorem head_cor {n : ℕ} (b : Fin (n + 1) → V) (v : V) (e : ℤ) :
    head (cor ε b v) e = cor ε (Fin.tail b) (prod (𝕜 := R) (-1 - e) (b 0) v) := rfl

/-- The product of modes `b_{n-1}₍ₘ₎ ⋯ b₀₍ₘ₎ v`. -/
def modes : ∀ {n : ℕ}, (Fin n → V) → (Fin n → ℤ) → V → V
  | 0, _, _, v => v
  | _ + 1, b, m, v => modes (Fin.tail b) (Fin.tail m) (prod (𝕜 := R) (m 0) (b 0) v)

/-- **The coefficients of a correlator are the matrix elements of products of modes.** -/
theorem coeff_cor : ∀ {n : ℕ} (b : Fin n → V) (v : V) (e : Fin n → ℤ),
    coeff (cor ε b v) e = ε (modes (R := R) b (fun i => -1 - e i) v)
  | 0, _, _, _ => rfl
  | _ + 1, b, v, e => coeff_cor (Fin.tail b) (prod (𝕜 := R) (-1 - e 0) (b 0) v) (Fin.tail e)

theorem cor_smul : ∀ {n : ℕ} (b : Fin n → V) (r : R) (v : V),
    cor ε b (r • v) = const R n r * cor ε b v
  | 0, _, r, v => map_smul ε r v
  | n + 1, b, r, v => ext_head fun e => by
    rw [const_succ, head_lift_mul, head_cor, head_cor, map_smul, cor_smul]

/-! ### Multilinearity -/

theorem cor_update_add : ∀ {n : ℕ} (b : Fin n → V) (i : Fin n) (y z : V) (v : V),
    cor ε (Function.update b i (y + z)) v =
      cor ε (Function.update b i y) v + cor ε (Function.update b i z) v
  | 0, _, i, _, _, _ => i.elim0
  | n + 1, b, i, y, z, v => ext_head fun e => by
    rw [head_add, head_cor, head_cor, head_cor]
    induction i using Fin.cases with
    | zero =>
      rw [Fin.tail_update_zero, Fin.tail_update_zero, Fin.tail_update_zero, Function.update_self,
        Function.update_self, Function.update_self, map_add, LinearMap.add_apply, map_add]
    | succ j =>
      rw [Fin.tail_update_succ, Fin.tail_update_succ, Fin.tail_update_succ,
        Function.update_of_ne (Fin.succ_ne_zero j).symm,
        Function.update_of_ne (Fin.succ_ne_zero j).symm,
        Function.update_of_ne (Fin.succ_ne_zero j).symm, cor_update_add]

theorem cor_update_smul : ∀ {n : ℕ} (b : Fin n → V) (i : Fin n) (r : R) (y : V) (v : V),
    cor ε (Function.update b i (r • y)) v = const R n r * cor ε (Function.update b i y) v
  | 0, _, i, _, _, _ => i.elim0
  | n + 1, b, i, r, y, v => ext_head fun e => by
    rw [const_succ, head_lift_mul, head_cor, head_cor]
    induction i using Fin.cases with
    | zero =>
      rw [Fin.tail_update_zero, Fin.tail_update_zero, Function.update_self, Function.update_self,
        map_smul, LinearMap.smul_apply, cor_smul]
    | succ j =>
      rw [Fin.tail_update_succ, Fin.tail_update_succ, Function.update_of_ne (Fin.succ_ne_zero j).symm,
        Function.update_of_ne (Fin.succ_ne_zero j).symm, cor_update_smul]

/-- **A derivative of a field is a derivative of the correlator.** -/
theorem cor_T : ∀ {n : ℕ} (b : Fin n → V) (i : Fin n) (y : V) (v : V),
    cor ε (Function.update b i (T (𝕜 := R) y)) v = D i (cor ε (Function.update b i y) v)
  | 0, _, i, _, _ => i.elim0
  | n + 1, b, i, y, v => ext_head fun e => by
    induction i using Fin.cases with
    | zero =>
      rw [head_D_zero, head_cor, head_cor, Fin.tail_update_zero, Fin.tail_update_zero,
        Function.update_self, Function.update_self, prod_T_left, cor_smul]
      have e1 : -1 - e - 1 = -1 - (e + 1) := by ring
      have e2 : const R n (-((-1 - e : ℤ) : R)) = ((e + 1 : ℤ) : Ser R n) := by
        rw [← map_intCast (const R n)]; congr 1; push_cast; ring
      rw [e1, e2]
    | succ j =>
      rw [head_D_succ, head_cor, head_cor, Fin.tail_update_succ, Fin.tail_update_succ,
        Function.update_of_ne (Fin.succ_ne_zero j).symm,
        Function.update_of_ne (Fin.succ_ne_zero j).symm, cor_T]

/-- An insertion of the vacuum at the innermost point has no effect. -/
theorem cor_vac_zero {n : ℕ} (b : Fin (n + 1) → V) (hb : b 0 = vac (𝕜 := R)) (v : V) :
    cor ε b v = lift n (cor ε (Fin.tail b) v) := ext_head fun e => by
  rw [head_cor, head_lift, hb]
  split
  · rename_i h; rw [h, sub_zero, vac_neg_one]
  · rename_i h; rw [vac_prod_ne _ _ (by omega), map_zero]

/-- The correlator of vacuum insertions. -/
theorem cor_vac : ∀ {n : ℕ} (v : V), cor ε (fun _ : Fin n => vac (𝕜 := R)) v = const R n (ε v)
  | 0, _ => rfl
  | n + 1, v => by
    rw [cor_vac_zero ε _ rfl, const_succ]
    exact congrArg _ (cor_vac v)

end Definition

/-! ### Homomorphisms -/

section Hom

universe u' v'

variable {S : Type u'} [CommRing S] [Algebra ℚ S] {f : R →+* S}
  {V : Type v} [AddCommGroup V] [Module R V] [VertexAlgebra R V]
  {W : Type v'} [AddCommGroup W] [Module S W] [VertexAlgebra S W]

/-- **Homomorphisms preserve correlators**, also if they change the base ring. -/
theorem map_cor {φ : V →ₛₗ[f] W} (hφ : IsVertexHom φ) {ε : V →ₗ[R] R} {ε' : W →ₗ[S] S}
    (hε : ∀ v, ε' (φ v) = f (ε v)) : ∀ {n : ℕ} (b : Fin n → V) (v : V),
    Ser.map f n (cor ε b v) = cor ε' (fun i => φ (b i)) (φ v)
  | 0, _, v => (hε v).symm
  | n + 1, b, v => ext_head fun e => by
    rw [head_map, head_cor, head_cor, map_cor hφ hε, hφ.map_prod]
    rfl

omit [Algebra ℚ R] in
theorem ser_map_id : ∀ {n : ℕ} (g : Ser R n), Ser.map (RingHom.id R) n g = g
  | 0, _ => rfl
  | n + 1, g => ext_head fun e => by rw [head_map, ser_map_id]

/-- Homomorphisms preserve correlators. -/
theorem cor_hom {U : Type v'} [AddCommGroup U] [Module R U] [VertexAlgebra R U]
    (φ : VertexAlgHom R V U) {ε : V →ₗ[R] R} {ε' : U →ₗ[R] R} (hε : ∀ v, ε' (φ v) = ε v) {n : ℕ}
    (b : Fin n → V) (v : V) : cor ε' (fun i => φ (b i)) (φ v) = cor ε b v := by
  have h := map_cor (isVertexHom_of_hom φ) (ε := ε) (ε' := ε') hε b v
  rw [ser_map_id] at h
  exact h.symm

end Hom

/-! ### Tensor products -/

section Tensor

universe v'

variable {V : Type v} [AddCommGroup V] [Module R V] [VertexAlgebra R V]
  {W : Type v'} [AddCommGroup W] [Module R W] [VertexAlgebra R W]
  {ε₁ : V →ₗ[R] R} {ε₂ : W →ₗ[R] R} {ε : V ⊗[R] W →ₗ[R] R}

/-- **Correlators in a tensor product factorize.** -/
theorem cor_tensor (hε : ∀ v w, ε (v ⊗ₜ w) = ε₁ v * ε₂ w) : ∀ {n : ℕ} (b : Fin n → V)
    (b' : Fin n → W) (v : V) (w : W),
    cor ε (fun i => b i ⊗ₜ[R] b' i) (v ⊗ₜ w) = cor ε₁ b v * cor ε₂ b' w
  | 0, _, _, v, w => hε v w
  | n + 1, b, b', v, w => ext_head fun e => by
    have ih := fun x y => cor_tensor hε (Fin.tail b) (Fin.tail b') x y
    obtain ⟨A, B, hA, hB⟩ := exists_bounds (R := R) (-1 - e) (b 0) v (b' 0) w
    have h1 : head (cor ε (fun i => b i ⊗ₜ[R] b' i) (v ⊗ₜ w)) e =
        ∑ r ∈ Finset.Icc A B, cor ε₁ (Fin.tail b) (prod (𝕜 := R) r (b 0) v) *
          cor ε₂ (Fin.tail b') (prod (𝕜 := R) (-1 - e - 1 - r) (b' 0) w) := by
      rw [head_cor, prod_tmul (-1 - e) (b 0) v (b' 0) w hA hB, map_sum]
      exact Finset.sum_congr rfl fun r _ => ih _ _
    have h2 : head (cor ε₁ b v * cor ε₂ b' w) e = ∑ i ∈ (Finset.Icc A B).image fun r => -1 - r,
        head (cor ε₁ b v) i * head (cor ε₂ b' w) (e - i) := by
      unfold head
      rw [map_mul]
      refine Laurent.coeff_mul_sum (A := Ser R n) _ _ _ _ fun i hi => ?_
      change cor ε₁ (Fin.tail b) (prod (𝕜 := R) (-1 - i) (b 0) v) *
        cor ε₂ (Fin.tail b') (prod (𝕜 := R) (-1 - (e - i)) (b' 0) w) = 0
      rw [← ih]
      have e1 : -1 - (e - i) = -1 - e - 1 - (-1 - i) := by ring
      have hr : -1 - i ∉ Finset.Icc A B := fun h => hi (Finset.mem_image.mpr ⟨-1 - i, h, by ring⟩)
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hr
      rw [e1]
      rcases hr with hr | hr
      · rw [hA _ hr, map_zero]
      · rw [hB _ hr, map_zero]
    rw [h1, h2, Finset.sum_image fun r _ s _ h => by omega]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [head_cor, head_cor]
    congr 3
    · ring_nf
    · ring_nf

end Tensor

end W1Infinity
